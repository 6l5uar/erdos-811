r"""
Phase 10 Builder: Exact Proof-Tree Certificate Generator for C_7 at m = 10.

Generates: research/v1_5/certs/c7_m10_rigorous_cert.json
Contains:
  - vc_covers_12bit: 32,768 exact 12-bit packed minimal bipartite vertex covers (A_mask << 6 | B_mask)
    for G x K_2 across all 2^15 6-vertex graphs, verified against vc_graph_k2.
  - antichain: minimal 8-tuple antichain (v0 >= v1 >= v2 >= v3, sum >= 18).
  - classes: all 812 canonical inclusion-maximal F_0 classes (tau >= 2, |F_0| >= 21),
    each paired with an explicit zero-search RefuteTree proving |F| >= 21 impossible.
  - Exact integer threshold constants (max_F=20, t0=1266, n0=12661, tau1_bound=288, tau1_t0=154).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import sys
import time
from collections import defaultdict

THIS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(THIS_DIR, ".."))
PROBES_DIR = os.path.join(V15_DIR, "probes")
CERTS_DIR = os.path.join(V15_DIR, "certs")
if PROBES_DIR not in sys.path:
    sys.path.insert(0, PROBES_DIR)

from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets
from probe_c7_m10_tau1_dual_exact import vc_graph_k2
from probe_c7_m10_global_dual_exact import canon_f0_s4_s6
from probe_c7_m10_complete_proof import prove_tau1_inline


class ProofTreeClassSolver:
    """Bitmask + vc_arr DPLL solver that emits an explicit zero-search RefuteTree."""

    def __init__(self, f0_indices, r_sets, r_masks, vc_arr, m=10, need=18, target_sz=21):
        assert f0_indices[0] == 0
        self.f0_indices = f0_indices
        self.nF = len(f0_indices)
        self.r_sets = r_sets
        self.r_masks = r_masks
        self.vc_arr = vc_arr
        self.m = m
        self.need = need
        self.target_sz = target_sz

        pairs6 = list(itertools.combinations(range(m - 4), 2))
        u0_masks = [
            sum(1 << i for i in X)
            for X in itertools.combinations(range(m), 3)
            if (sum(1 << i for i in X) & r_masks[0]) != 0
        ]
        u0_set = set(u0_masks)

        miss_mask = [0] * m
        for fi, ri in enumerate(f0_indices):
            Rm = r_masks[ri]
            for c in range(m):
                if not ((Rm >> c) & 1):
                    miss_mask[c] |= (1 << fi)
        self.miss_mask = miss_mask

        edge_triples = []
        init_gmask = [0] * (4 * self.nF)
        init_vc = [0] * (4 * self.nF)
        init_vc_sum = [0] * self.nF
        disj_count_u0 = [0] * self.nF

        for fi, ri in enumerate(f0_indices):
            R1 = r_sets[ri]
            Rm = r_masks[ri]
            disj_count_u0[fi] = sum(1 for Xm in u0_masks if (Xm & Rm) == 0)
            B1 = [v for v in range(m) if not ((Rm >> v) & 1)]
            for ci, c in enumerate(R1):
                gm = 0
                triples_c = []
                for e, (u, v) in enumerate(pairs6):
                    Xm = (1 << c) | (1 << B1[u]) | (1 << B1[v])
                    if Xm in u0_set:
                        gm |= (1 << e)
                        triples_c.append((e, Xm))
                edge_triples.append(triples_c)
                idx4 = (fi << 2) | ci
                init_gmask[idx4] = gm
                vv = vc_arr[gm]
                init_vc[idx4] = vv
                init_vc_sum[fi] += vv

        self.init_gmask = init_gmask
        self.init_vc = init_vc
        self.init_vc_sum = init_vc_sum
        self.disj_count_u0 = disj_count_u0

        keep = []
        for fi_a in range(self.nF):
            Ra_m = r_masks[f0_indices[fi_a]]
            row = []
            for fj in range(self.nF):
                ks = []
                base = fj << 2
                for ci in range(4):
                    km = 0
                    for e, Xm in edge_triples[base | ci]:
                        if (Xm & Ra_m) != 0:
                            km |= (1 << e)
                    ks.append(km)
                row.append((ks[0], ks[1], ks[2], ks[3]))
            keep.append(row)
        self.keep = keep

    def _apply_anchor(self, a, alive, gmask, vc_per_c, vc_sum):
        keep_a = self.keep[a]
        vc_arr = self.vc_arr
        m_iter = alive
        while m_iter:
            lsb = m_iter & -m_iter
            fj = lsb.bit_length() - 1
            m_iter ^= lsb
            if fj == a:
                continue
            k0, k1, k2, k3 = keep_a[fj]
            base = fj << 2
            s_delta = 0
            for ci_off, k in enumerate((k0, k1, k2, k3)):
                idx4 = base + ci_off
                gm = gmask[idx4]
                nm = gm & k
                if nm != gm:
                    gmask[idx4] = nm
                    nv = vc_arr[nm]
                    s_delta += nv - vc_per_c[idx4]
                    vc_per_c[idx4] = nv
            if s_delta:
                vc_sum[fj] += s_delta

    def _probe_candidate_leaf(self, cand, alive, anchors, gmask):
        """Return explicit leaf node proving `anchors | {cand}` fails immediately on `alive`, else None."""
        keep_c = self.keep[cand]
        vc_arr = self.vc_arr
        need = self.need

        # 1. Check all existing anchors
        m_anc = anchors
        while m_anc:
            lsb = m_anc & -m_anc
            a = lsb.bit_length() - 1
            m_anc ^= lsb
            k0, k1, k2, k3 = keep_c[a]
            base = a << 2
            s = (
                vc_arr[gmask[base] & k0]
                + vc_arr[gmask[base + 1] & k1]
                + vc_arr[gmask[base + 2] & k2]
                + vc_arr[gmask[base + 3] & k3]
            )
            if s < need:
                return ["UA", a]

        # 2. Check surviving elements in alive
        new_alive = 0
        m_iter = alive
        while m_iter:
            lsb = m_iter & -m_iter
            fj = lsb.bit_length() - 1
            m_iter ^= lsb
            if fj == cand or ((anchors >> fj) & 1):
                new_alive |= lsb
                continue
            k0, k1, k2, k3 = keep_c[fj]
            base = fj << 2
            s = (
                vc_arr[gmask[base] & k0]
                + vc_arr[gmask[base + 1] & k1]
                + vc_arr[gmask[base + 2] & k2]
                + vc_arr[gmask[base + 3] & k3]
            )
            if s >= need:
                new_alive |= lsb

        if new_alive.bit_count() < self.target_sz:
            return ["US"]
        miss_mask = self.miss_mask
        for c in range(self.m):
            if (miss_mask[c] & new_alive) == 0:
                return ["UC", c]
        return None

    def _dfs_build(self, alive, anchors, pending, gmask, vc_per_c, vc_sum):
        gmask = gmask[:]
        vc_per_c = vc_per_c[:]
        vc_sum = vc_sum[:]
        need = self.need
        target_sz = self.target_sz
        miss_mask = self.miss_mask
        m = self.m

        while pending:
            lsb = pending & -pending
            a = lsb.bit_length() - 1
            pending ^= lsb
            self._apply_anchor(a, alive, gmask, vc_per_c, vc_sum)

        # Check anchor vc_sum < need first
        m_anc = anchors
        while m_anc:
            lsb = m_anc & -m_anc
            a = lsb.bit_length() - 1
            m_anc ^= lsb
            if vc_sum[a] < need:
                return ["UA", a]

        # Filter alive -> alive_p
        alive_p = 0
        m_iter = alive
        while m_iter:
            lsb = m_iter & -m_iter
            fj = lsb.bit_length() - 1
            m_iter ^= lsb
            if vc_sum[fj] >= need:
                alive_p |= lsb

        n_alive = alive_p.bit_count()
        if n_alive < target_sz:
            return ["US"]

        for c in range(m):
            if (miss_mask[c] & alive_p) == 0:
                return ["UC", c]

        n_anc = anchors.bit_count()
        assert n_anc <= target_sz
        if n_anc == target_sz:
            for c in range(m):
                if (miss_mask[c] & anchors) == 0:
                    return ["U21C", c]
            raise RuntimeError("Unexpected GENUINE witness encountered in C7 m=10 builder!")

        # Single-step unit propagation FC (1 anchor at a time so n_anc never exceeds target_sz)
        for c in range(m):
            if (miss_mask[c] & anchors) == 0:
                mc = miss_mask[c] & alive_p
                if mc.bit_count() == 1:
                    fi = mc.bit_length() - 1
                    child = self._dfs_build(alive_p, anchors | mc, mc, gmask, vc_per_c, vc_sum)
                    return ["FC", c, fi, child]

        # Forced all FA when |alive_p| == 21
        if n_alive == target_sz and anchors != alive_p:
            diff = alive_p ^ anchors
            child = self._dfs_build(alive_p, alive_p, diff, gmask, vc_per_c, vc_sum)
            return ["FA", child]

        # 1-step failed-literal probing emitted as explicit ["SP", cand, leaf_in, rest] chain
        sp_chain = []
        cur_alive = alive_p
        if n_alive <= 48 or n_anc <= 8:
            undecided = alive_p ^ anchors
            m_u = undecided
            while m_u:
                lsb = m_u & -m_u
                cand = lsb.bit_length() - 1
                m_u ^= lsb
                leaf = self._probe_candidate_leaf(cand, cur_alive, anchors, gmask)
                if leaf is not None:
                    sp_chain.append((cand, leaf))
                    cur_alive ^= lsb

        if sp_chain:
            rest = self._dfs_build(cur_alive, anchors, 0, gmask, vc_per_c, vc_sum)
            node = rest
            for cand, leaf in reversed(sp_chain):
                node = ["SP", cand, leaf, node]
            return node

        # Branching: Case 1 (smallest unmissed color)
        best_c = -1
        best_mc = 0
        best_cnt = 10 ** 9
        for c in range(m):
            if (miss_mask[c] & anchors) == 0:
                mc = miss_mask[c] & cur_alive
                cnt = mc.bit_count()
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_c = c
                    best_mc = mc

        disj_u0 = self.disj_count_u0
        if best_c != -1:
            cands = []
            m_it = best_mc
            while m_it:
                lsb = m_it & -m_it
                cands.append(lsb.bit_length() - 1)
                m_it ^= lsb
            cands.sort(key=lambda fi: disj_u0[fi], reverse=True)
            children = []
            a_walk = cur_alive
            for fi in cands:
                bit = 1 << fi
                ch = self._dfs_build(a_walk, anchors | bit, bit, gmask, vc_per_c, vc_sum)
                children.append(ch)
                a_walk ^= bit
            return ["BC", best_c, cands, children]

        # Case 2: All colors already missed by anchors -> binary split on best candidate
        undecided = cur_alive ^ anchors
        best_fi = -1
        best_score = (-1, 0)
        m_it = undecided
        while m_it:
            lsb = m_it & -m_it
            fi = lsb.bit_length() - 1
            m_it ^= lsb
            score = (disj_u0[fi], -vc_sum[fi])
            if score > best_score:
                best_score = score
                best_fi = fi
        bit = 1 << best_fi
        ch_in = self._dfs_build(cur_alive, anchors | bit, bit, gmask, vc_per_c, vc_sum)
        ch_out = self._dfs_build(cur_alive ^ bit, anchors, 0, gmask, vc_per_c, vc_sum)
        return ["SP", best_fi, ch_in, ch_out]

    def build_tree(self):
        alive0 = (1 << self.nF) - 1
        anchors0 = 1
        return self._dfs_build(
            alive0, anchors0, 1, self.init_gmask, self.init_vc, self.init_vc_sum
        )


def count_tree_stats(node, op_counts):
    tag = node[0]
    op_counts[tag] += 1
    if tag in ("UA", "US", "UC", "U21C"):
        return 1
    if tag in ("FC", "FA"):
        return 1 + count_tree_stats(node[-1], op_counts)
    if tag == "SP":
        return 1 + count_tree_stats(node[2], op_counts) + count_tree_stats(node[3], op_counts)
    if tag == "BC":
        return 1 + sum(count_tree_stats(ch, op_counts) for ch in node[3])
    raise ValueError(f"Unknown node tag {tag}")


def main():
    t0 = time.time()
    print("[Phase 10 Builder: C_7 at m = 10 Rigorous Proof-Tree Certificate]", flush=True)

    # 1. Explicit 12-bit minimal bipartite vertex covers for all 32,768 6-vertex graphs
    pairs6 = list(itertools.combinations(range(6), 2))
    vc_covers_12bit = []
    vc_arr = []
    for msk in range(1 << 15):
        edges = [pairs6[e] for e in range(15) if (msk >> e) & 1]
        dir_edges = [(u, v) for u, v in edges] + [(v, u) for u, v in edges]
        A_set, B_set = min_bipartite_vc_sets([0, 1, 2, 3, 4, 5], dir_edges)
        A_m = sum(1 << u for u in A_set)
        B_m = sum(1 << v for v in B_set)
        for u, v in edges:
            assert ((A_m >> u) & 1) or ((B_m >> v) & 1)
            assert ((A_m >> v) & 1) or ((B_m >> u) & 1)
        sz = A_m.bit_count() + B_m.bit_count()
        assert sz == vc_graph_k2(edges, 6)
        vc_covers_12bit.append((A_m << 6) | B_m)
        vc_arr.append(sz)
    print(f"  [1/4] Verified 32,768 explicit 12-bit bipartite covers ({time.time()-t0:.2f}s)", flush=True)

    achieved_vals = sorted(set(vc_arr))
    minimal_by_v = {
        v: [msk for msk in range(1 << 15) if vc_arr[msk] >= v and not any(((msk >> e) & 1) and vc_arr[msk ^ (1 << e)] >= v for e in range(15))]
        for v in achieved_vals
    }
    pidx6 = {p: i for i, p in enumerate(pairs6)}
    s6_edge_perms = [[pidx6[tuple(sorted((p[u], p[v])))] for u, v in pairs6] for p in itertools.permutations(range(6))]

    def apply_perm(msk, emap):
        out = 0
        for e in range(15):
            if (msk >> e) & 1:
                out |= (1 << emap[e])
        return out

    ok1, info1 = prove_tau1_inline(minimal_by_v, achieved_vals, s6_edge_perms, apply_perm)
    assert ok1

    # 2. Global 8-tuple antichain -> 812 canonical inclusion-maximal classes
    valid_tuples = [
        (v0, v1, v2, v3)
        for v0 in achieved_vals for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
        if v0 >= v1 >= v2 >= v3 and v0 + v1 + v2 + v3 >= 18
    ]
    antichain = [
        list(t) for t in valid_tuples
        if not any((t2 != t and all(t2[k] <= t[k] for k in range(4))) for t2 in valid_tuples)
    ]

    def group_orbits(mask_list, perms):
        seen = set()
        orbs = []
        for msk in mask_list:
            if msk in seen:
                continue
            aut = []
            for emap in perms:
                im = apply_perm(msk, emap)
                seen.add(im)
                if im == msk:
                    aut.append(emap)
            orbs.append((msk, aut))
        return orbs

    r_sets = list(itertools.combinations(range(10), 4))
    r_idx_map = {R: i for i, R in enumerate(r_sets)}
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    ALL_210 = (1 << 210) - 1

    allow_edge = [[0] * 15 for _ in range(4)]
    for c in range(4):
        for e, (a0, b0) in enumerate(pairs6):
            Xm = (1 << c) | (1 << (a0 + 4)) | (1 << (b0 + 4))
            m210 = 0
            for ri, Rm in enumerate(r_masks):
                if (Xm & Rm) != 0:
                    m210 |= (1 << ri)
            allow_edge[c][e] = m210

    all_min_masks = {gm for v in achieved_vals for gm in minimal_by_v[v]}
    gmask_allow = []
    for c in range(4):
        d = {}
        for gm in all_min_masks:
            res = ALL_210
            for e in range(15):
                if (gm >> e) & 1:
                    res &= allow_edge[c][e]
            d[gm] = res
        gmask_allow.append(d)

    surviving_f0 = set()
    for v0, v1, v2, v3 in antichain:
        for m0, aut0 in group_orbits(minimal_by_v[v0], s6_edge_perms):
            a0 = gmask_allow[0][m0]
            for m1, aut01 in group_orbits(minimal_by_v[v1], aut0):
                a01 = a0 & gmask_allow[1][m1]
                if a01.bit_count() < 21:
                    continue
                seen2 = set()
                orbs2 = []
                for m2 in minimal_by_v[v2]:
                    if m2 not in seen2:
                        for emap in aut01:
                            seen2.add(apply_perm(m2, emap))
                        orbs2.append(m2)
                for m2 in orbs2:
                    a012 = a01 & gmask_allow[2][m2]
                    if a012.bit_count() < 21:
                        continue
                    for m3 in minimal_by_v[v3]:
                        f0 = a012 & gmask_allow[3][m3]
                        if f0.bit_count() >= 21:
                            surviving_f0.add(f0)

    by_sz_desc = sorted(surviving_f0, key=lambda m: m.bit_count(), reverse=True)
    maximal_f0 = []
    for m in by_sz_desc:
        if not any((m & big) == m for big in maximal_f0):
            maximal_f0.append(m)

    canon_map = {}
    for f0 in maximal_f0:
        idxs = [i for i in range(210) if (f0 >> i) & 1]
        cf = canon_f0_s4_s6(idxs, r_sets, r_idx_map)
        if cf not in canon_map:
            canon_map[cf] = idxs

    ordered = sorted(canon_map.values(), key=lambda x: (len(x), tuple(x)))
    assert len(surviving_f0) == 8580
    assert len(maximal_f0) == 1785
    assert len(ordered) == 812
    print(f"  [2/4] Antichain + canonicalization complete: 8580 -> 1785 -> 812 classes ({time.time()-t0:.2f}s)", flush=True)

    # 3. Generate explicit zero-search RefuteTrees for all 812 classes
    classes_out = []
    op_counts = defaultdict(int)
    total_tree_nodes = 0
    max_tree_nodes = (0, -1, 0)
    for idx_c, f0_idxs in enumerate(ordered):
        solver = ProofTreeClassSolver(f0_idxs, r_sets, r_masks, vc_arr, m=10, need=18, target_sz=21)
        tree = solver.build_tree()
        cnt = count_tree_stats(tree, op_counts)
        total_tree_nodes += cnt
        if cnt > max_tree_nodes[0]:
            max_tree_nodes = (cnt, idx_c, len(f0_idxs))
        classes_out.append({"id": idx_c, "f0": f0_idxs, "tree": tree})

    print(f"  [3/4] Built 812 refutation trees: total_nodes={total_tree_nodes}, max_nodes={max_tree_nodes}, ops={dict(sorted(op_counts.items()))} ({time.time()-t0:.2f}s)", flush=True)

    # Exact integer thresholds
    tau1_t0 = 4
    while 504 * (tau1_t0 - 1) * (tau1_t0 - 2) * (tau1_t0 - 3) <= 288 * (tau1_t0 ** 3) + 210 * 144 * (tau1_t0 ** 2):
        tau1_t0 += 1
    t0_val = 4
    while 504 * (t0_val - 1) * (t0_val - 2) * (t0_val - 3) <= 20 * 24 * (t0_val ** 3) + 190 * 144 * (t0_val ** 2):
        t0_val += 1

    cert = {
        "theorem": "C7_m10_rainbow",
        "graph": "C_7",
        "m": 10,
        "k": 7,
        "r": 4,
        "need": 18,
        "max_F": 20,
        "tau1_bound": 288,
        "tau1_t0": tau1_t0,
        "nonheavy_bound": 144,
        "t0": t0_val,
        "n0": 10 * t0_val + 1,
        "tau1_survivors_checked": info1,
        "antichain": antichain,
        "n_raw": len(surviving_f0),
        "n_maximal": len(maximal_f0),
        "n_canonical": len(ordered),
        "total_tree_nodes": total_tree_nodes,
        "max_tree_nodes": list(max_tree_nodes),
        "op_counts": dict(sorted(op_counts.items())),
        "vc_covers_12bit": vc_covers_12bit,
        "classes": classes_out,
    }

    os.makedirs(CERTS_DIR, exist_ok=True)
    out_path = os.path.join(CERTS_DIR, "c7_m10_rigorous_cert.json")
    raw_json = json.dumps(cert, separators=(",", ":"))
    cert["json_bytes"] = len(raw_json.encode("utf-8"))
    raw_json = json.dumps(cert, separators=(",", ":"))
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        f.write(raw_json)
    sz_bytes = os.path.getsize(out_path)
    print(f"  [4/4] Wrote {out_path} ({sz_bytes / 1024:.1f} KB, tau1_t0={tau1_t0}, t0={t0_val}, n0={10*t0_val+1}) in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
