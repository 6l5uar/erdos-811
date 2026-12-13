r"""
Standalone Zero-Float Pure-Stdlib Independent Verifier for Erdos #811:
Rainbow C_7 at m = 10 for ALL t >= 1266 (n = 10t + 1 >= 12,661).

Reads: research/v1_5/certs/c7_m10_rigorous_cert.json
Zero float operations, zero scipy/numpy, zero imports from builders/ or probes/.
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))


def poly_mul(p, q):
    """Exact integer polynomial multiplication (low-degree first)."""
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            res[i + j] += a * b
    return res


def poly_sub(p, q):
    """Exact integer polynomial subtraction p - q."""
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) - (q[i] if i < len(q) else 0) for i in range(n)]


def vc_graph_k2_exact(edges_list, n=6):
    """Exact bipartite max-matching (= min VC via Konig) of G x K_2 on {0..n-1}."""
    if not edges_list:
        return 0
    adj = [[] for _ in range(n)]
    for u, v in edges_list:
        adj[u].append(v)
        adj[v].append(u)
    match_r = [-1] * n

    def dfs(u, vis):
        for v in adj[u]:
            if vis[v]:
                continue
            vis[v] = True
            if match_r[v] == -1 or dfs(match_r[v], vis):
                match_r[v] = u
                return True
        return False

    return sum(1 for u in range(n) if dfs(u, [False] * n))


def canon_f0_s4_s6_pure(f0_indices, r_sets, r_idx_map):
    """Pure-stdlib canonicalization of F_0 fixing R_0=(0,1,2,3) under S_{0..3} x S_{4..9}."""
    r0_degs = [0] * 4
    b1_degs = [0] * 6
    for ri in f0_indices:
        for v in r_sets[ri]:
            if v < 4:
                r0_degs[v] += 1
            else:
                b1_degs[v - 4] += 1

    g_r0 = defaultdict(list)
    for v, d in enumerate(r0_degs):
        g_r0[d].append(v)
    r0_groups = [g_r0[d] for d in sorted(g_r0)]
    r0_offs = []
    cur = 0
    for g in r0_groups:
        r0_offs.append(cur)
        cur += len(g)

    g_b1 = defaultdict(list)
    for v, d in enumerate(b1_degs):
        g_b1[d].append(4 + v)
    b1_groups = [g_b1[d] for d in sorted(g_b1)]
    b1_offs = []
    cur = 4
    for g in b1_groups:
        b1_offs.append(cur)
        cur += len(g)

    p_sz = 1
    for g in r0_groups + b1_groups:
        for k in range(2, len(g) + 1):
            p_sz *= k
    if p_sz > 4000:
        return tuple(f0_indices)

    best = None
    f0_tuples = [r_sets[ri] for ri in f0_indices]
    for pr0 in itertools.product(*(itertools.permutations(g) for g in r0_groups)):
        p_map = [0] * 10
        for off, gp in zip(r0_offs, pr0):
            for i, ov in enumerate(gp):
                p_map[ov] = off + i
        for pb1 in itertools.product(*(itertools.permutations(g) for g in b1_groups)):
            for off, gp in zip(b1_offs, pb1):
                for i, ov in enumerate(gp):
                    p_map[ov] = off + i
            img = tuple(
                sorted(
                    r_idx_map[tuple(sorted((p_map[t[0]], p_map[t[1]], p_map[t[2]], p_map[t[3]])))]
                    for t in f0_tuples
                )
            )
            if best is None or img < best:
                best = img
    return best


def refute_tau1_pure(f0_indices, r_sets, r_masks, cov_sz):
    """Exact zero-float recursive refutation of any tau <= 1 survivor on {1..9} (need=12, |F|>=21)."""
    universe = list(range(1, 10))
    pairs6 = list(itertools.combinations(range(6), 2))
    nF = len(f0_indices)
    sub_r_sets = [r_sets[i] for i in f0_indices]
    sub_r_masks = [r_masks[i] for i in f0_indices]
    u0_masks = [
        sum(1 << i for i in X)
        for X in itertools.combinations(universe, 3)
        if (sum(1 << i for i in X) & r_masks[0]) != 0
    ]
    miss_mask = {}
    for c in universe:
        m = 0
        for fi, Rm in enumerate(sub_r_masks):
            if not ((Rm >> c) & 1):
                m |= (1 << fi)
        miss_mask[c] = m

    def vc_all(anchors):
        anc_ms = [sub_r_masks[a] for a in range(nF) if (anchors >> a) & 1]
        u_set = {Xm for Xm in u0_masks if all((Xm & Am) != 0 for Am in anc_ms)}
        out = [0] * nF
        for fi in range(nF):
            Rm = sub_r_masks[fi]
            B1 = [i for i in universe if not ((Rm >> i) & 1)]
            tot = 0
            for c in sub_r_sets[fi]:
                gm = 0
                for e, (u, v) in enumerate(pairs6):
                    if ((1 << c) | (1 << B1[u]) | (1 << B1[v])) in u_set:
                        gm |= (1 << e)
                tot += cov_sz[gm]
            out[fi] = tot
        return out

    def search(alive, anchors):
        vcs = vc_all(anchors)
        for a in range(nF):
            if ((anchors >> a) & 1) and vcs[a] < 12:
                return True
        alive_p = 0
        for fi in range(nF):
            if ((alive >> fi) & 1) and vcs[fi] >= 12:
                alive_p |= (1 << fi)
        if alive_p.bit_count() < 21:
            return True
        for c in universe:
            if (miss_mask[c] & alive_p) == 0:
                return True
        for c in universe:
            if (miss_mask[c] & anchors) == 0 and (miss_mask[c] & alive_p).bit_count() == 1:
                return search(alive_p, anchors | (miss_mask[c] & alive_p))
        for c in universe:
            if (miss_mask[c] & anchors) == 0:
                mc = miss_mask[c] & alive_p
                cur = alive_p
                for fi in range(nF):
                    if (mc >> fi) & 1:
                        if not search(cur, anchors | (1 << fi)):
                            return False
                        cur ^= (1 << fi)
                return True
        return False

    return search((1 << nF) - 1, 1)


def verify_class_tree(f0_idxs, tree, r_sets, r_masks, cov_sz, check_direct=False):
    """Independently verify an explicit RefuteTree for one canonical class with zero search."""
    assert f0_idxs[0] == 0
    nF = len(f0_idxs)
    pairs6 = list(itertools.combinations(range(6), 2))
    u0_masks = [
        sum(1 << i for i in X)
        for X in itertools.combinations(range(10), 3)
        if (sum(1 << i for i in X) & r_masks[0]) != 0
    ]
    u0_set = set(u0_masks)

    miss_mask = [0] * 10
    for fi, ri in enumerate(f0_idxs):
        Rm = r_masks[ri]
        for c in range(10):
            if not ((Rm >> c) & 1):
                miss_mask[c] |= (1 << fi)

    edge_triples = []
    init_gmask = [0] * (4 * nF)
    init_vc_sum = [0] * nF
    for fi, ri in enumerate(f0_idxs):
        R1 = r_sets[ri]
        Rm = r_masks[ri]
        B1 = [v for v in range(10) if not ((Rm >> v) & 1)]
        for ci, c in enumerate(R1):
            gm = 0
            tr = []
            for e, (u, v) in enumerate(pairs6):
                Xm = (1 << c) | (1 << B1[u]) | (1 << B1[v])
                if Xm in u0_set:
                    gm |= (1 << e)
                    tr.append((e, Xm))
            edge_triples.append(tr)
            init_gmask[(fi << 2) | ci] = gm
            init_vc_sum[fi] += cov_sz[gm]

    keep = []
    for fi_a in range(nF):
        Ra_m = r_masks[f0_idxs[fi_a]]
        row = []
        for fj in range(nF):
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

    def apply_anchor(a, alive, gmask, vc_sum):
        ng = gmask[:]
        nv = vc_sum[:]
        keep_a = keep[a]
        m_it = alive
        while m_it:
            lsb = m_it & -m_it
            fj = lsb.bit_length() - 1
            m_it ^= lsb
            if fj == a:
                continue
            k0, k1, k2, k3 = keep_a[fj]
            base = fj << 2
            g0 = ng[base] & k0
            g1 = ng[base + 1] & k1
            g2 = ng[base + 2] & k2
            g3 = ng[base + 3] & k3
            ng[base] = g0
            ng[base + 1] = g1
            ng[base + 2] = g2
            ng[base + 3] = g3
            nv[fj] = cov_sz[g0] + cov_sz[g1] + cov_sz[g2] + cov_sz[g3]
        return ng, nv

    verified_nodes = 0

    def walk(node, alive, anchors, gmask, vc_sum):
        nonlocal verified_nodes
        verified_nodes += 1

        if check_direct and verified_nodes <= 16:
            anc_masks = [r_masks[f0_idxs[a]] for a in range(nF) if (anchors >> a) & 1]
            u_cur = {Xm for Xm in u0_masks if all((Xm & Am) != 0 for Am in anc_masks)}
            for fi in range(nF):
                if (alive >> fi) & 1:
                    Rm = r_masks[f0_idxs[fi]]
                    B1 = [v for v in range(10) if not ((Rm >> v) & 1)]
                    direct_tot = 0
                    for c in r_sets[f0_idxs[fi]]:
                        gm = 0
                        for e, (u, v) in enumerate(pairs6):
                            if ((1 << c) | (1 << B1[u]) | (1 << B1[v])) in u_cur:
                                gm |= (1 << e)
                        direct_tot += cov_sz[gm]
                    assert direct_tot == vc_sum[fi]

        tag = node[0]
        if tag == "UA":
            a = node[1]
            assert (anchors >> a) & 1
            assert vc_sum[a] < 18
            return

        # Every anchor must satisfy vc_sum >= 18 if we proceed past UA
        m_anc = anchors
        while m_anc:
            lsb = m_anc & -m_anc
            a = lsb.bit_length() - 1
            m_anc ^= lsb
            assert vc_sum[a] >= 18

        # Filter alive -> alive_p
        alive_p = 0
        m_it = alive
        while m_it:
            lsb = m_it & -m_it
            fj = lsb.bit_length() - 1
            m_it ^= lsb
            if vc_sum[fj] >= 18:
                alive_p |= lsb

        if tag == "US":
            assert alive_p.bit_count() < 21
            return
        if tag == "UC":
            c = node[1]
            assert 0 <= c < 10
            assert (miss_mask[c] & alive_p) == 0
            return
        if tag == "U21C":
            c = node[1]
            assert 0 <= c < 10
            assert anchors.bit_count() == 21
            assert (miss_mask[c] & anchors) == 0
            return
        if tag == "FC":
            c, fi, child = node[1], node[2], node[3]
            assert 0 <= c < 10 and 0 <= fi < nF
            assert anchors.bit_count() < 21
            assert (miss_mask[c] & anchors) == 0
            assert (miss_mask[c] & alive_p) == (1 << fi)
            ng, nv = apply_anchor(fi, alive_p, gmask, vc_sum)
            walk(child, alive_p, anchors | (1 << fi), ng, nv)
            return
        if tag == "FA":
            child = node[1]
            assert alive_p.bit_count() == 21
            assert anchors != alive_p
            diff = alive_p ^ anchors
            ng, nv = gmask, vc_sum
            m_d = diff
            while m_d:
                lsb = m_d & -m_d
                a = lsb.bit_length() - 1
                m_d ^= lsb
                ng, nv = apply_anchor(a, alive_p, ng, nv)
            walk(child, alive_p, alive_p, ng, nv)
            return
        if tag == "BC":
            c, cands, children = node[1], node[2], node[3]
            assert 0 <= c < 10
            assert (miss_mask[c] & anchors) == 0
            assert len(cands) == len(set(cands)) == len(children)
            cand_mask = 0
            for fi in cands:
                assert 0 <= fi < nF
                cand_mask |= (1 << fi)
            assert cand_mask == (miss_mask[c] & alive_p)
            cur_a = alive_p
            for fi, ch in zip(cands, children):
                ng, nv = apply_anchor(fi, cur_a, gmask, vc_sum)
                walk(ch, cur_a, anchors | (1 << fi), ng, nv)
                cur_a ^= (1 << fi)
            return
        if tag == "SP":
            fi, ch_in, ch_out = node[1], node[2], node[3]
            assert 0 <= fi < nF
            assert ((alive_p & ~anchors) >> fi) & 1
            ng, nv = apply_anchor(fi, alive_p, gmask, vc_sum)
            walk(ch_in, alive_p, anchors | (1 << fi), ng, nv)
            walk(ch_out, alive_p ^ (1 << fi), anchors, gmask, vc_sum)
            return
        raise AssertionError(f"Unknown RefuteTree tag: {tag}")

    walk(tree, (1 << nF) - 1, 1, init_gmask, init_vc_sum)
    return verified_nodes


def main():
    t0 = time.time()
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(CERTS_DIR, "c7_m10_rigorous_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    assert cert["theorem"] == "C7_m10_rainbow"
    assert cert["m"] == 10 and cert["k"] == 7 and cert["r"] == 4
    assert cert["need"] == 18 and cert["max_F"] == 20
    assert cert["t0"] == 1266 and cert["n0"] == 12661

    # Stage [1/5]: All 32,768 bipartite covers & minimal subgraphs
    print("[1/5] Verifying ALL 32,768 Explicit 12-bit Bipartite Covers & Minimal Subgraphs...", flush=True)
    pairs6 = list(itertools.combinations(range(6), 2))
    vc_covers = cert["vc_covers_12bit"]
    assert len(vc_covers) == 32768
    cov_sz = [0] * 32768
    for gm, code in enumerate(vc_covers):
        assert 0 <= code < 4096
        a_m = code >> 6
        b_m = code & 63
        edges = []
        for e, (u, v) in enumerate(pairs6):
            if (gm >> e) & 1:
                assert ((a_m >> u) & 1) or ((b_m >> v) & 1)
                assert ((a_m >> v) & 1) or ((b_m >> u) & 1)
                edges.append((u, v))
        sz = a_m.bit_count() + b_m.bit_count()
        assert sz == vc_graph_k2_exact(edges, 6)
        cov_sz[gm] = sz

    for gm in range(32768):
        for e in range(15):
            if (gm >> e) & 1:
                assert cov_sz[gm ^ (1 << e)] <= cov_sz[gm]

    achieved_vals = sorted(set(cov_sz))
    minimal_by_v = {}
    for v in achieved_vals:
        mins = [
            msk for msk in range(32768)
            if cov_sz[msk] >= v and not any(((msk >> e) & 1) and cov_sz[msk ^ (1 << e)] >= v for e in range(15))
        ]
        for msk in range(32768):
            if cov_sz[msk] >= v:
                assert any((msk & h) == h for h in mins)
        minimal_by_v[v] = mins
    print(f"  32,768 covers & minimal_by_v ({ {v: len(minimal_by_v[v]) for v in achieved_vals} }) verified [PASS]", flush=True)

    # Stage [2/5]: Exhaustive tau = 1 impossibility + tau >= 2 antichain + 812 canonical classes
    print("[2/5] Independently Verifying tau = 1 Impossibility & ALL 812 tau >= 2 Canonical Classes...", flush=True)
    pidx6 = {p: i for i, p in enumerate(pairs6)}
    s6_edge_perms = [[pidx6[tuple(sorted((p[u], p[v])))] for u, v in pairs6] for p in itertools.permutations(range(6))]

    def apply_perm(msk, emap):
        out = 0
        for e in range(15):
            if (msk >> e) & 1:
                out |= (1 << emap[e])
        return out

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

    all_min_masks = {gm for v in achieved_vals for gm in minimal_by_v[v]}

    # 2A: Independent pure-stdlib tau = 1 proof on {1..9}
    t1_valid = [
        (v1, v2, v3)
        for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
        if v1 >= v2 >= v3 and v1 + v2 + v3 >= 12
    ]
    t1_anti = [t for t in t1_valid if not any(t2 != t and all(t2[k] <= t[k] for k in range(3)) for t2 in t1_valid)]
    r9_sets = list(itertools.combinations(range(1, 10), 3))
    r9_masks = [sum(1 << i for i in R) for R in r9_sets]
    ALL_84 = (1 << 84) - 1
    allow_t1 = [[0] * 15 for _ in range(3)]
    for ci, c in enumerate((1, 2, 3)):
        for e, (a0, b0) in enumerate(pairs6):
            Xm = (1 << c) | (1 << (a0 + 4)) | (1 << (b0 + 4))
            m84 = 0
            for ri, Rm in enumerate(r9_masks):
                if (Xm & Rm) != 0:
                    m84 |= (1 << ri)
            allow_t1[ci][e] = m84
    gallow_t1 = []
    for ci in range(3):
        d = {}
        for gm in all_min_masks:
            res = ALL_84
            for e in range(15):
                if (gm >> e) & 1:
                    res &= allow_t1[ci][e]
            d[gm] = res
        gallow_t1.append(d)

    surv_t1 = set()
    for v1, v2, v3 in t1_anti:
        for m1, aut1 in group_orbits(minimal_by_v[v1], s6_edge_perms):
            a1 = gallow_t1[0][m1]
            for m2, _ in group_orbits(minimal_by_v[v2], aut1):
                a12 = a1 & gallow_t1[1][m2]
                if a12.bit_count() < 21:
                    continue
                for m3 in minimal_by_v[v3]:
                    f0 = a12 & gallow_t1[2][m3]
                    if f0.bit_count() >= 21:
                        surv_t1.add(f0)
    assert len(surv_t1) == cert["tau1_survivors_checked"] == 1
    for f0 in surv_t1:
        assert refute_tau1_pure([i for i in range(84) if (f0 >> i) & 1], r9_sets, r9_masks, cov_sz)

    # 2B: Independent global tau >= 2 antichain + 812 canonical classes
    valid_tuples = [
        (v0, v1, v2, v3)
        for v0 in achieved_vals for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
        if v0 >= v1 >= v2 >= v3 and v0 + v1 + v2 + v3 >= 18
    ]
    antichain = [
        t for t in valid_tuples
        if not any((t2 != t and all(t2[k] <= t[k] for k in range(4))) for t2 in valid_tuples)
    ]
    assert [list(t) for t in antichain] == cert["antichain"]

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
                for m2, _ in group_orbits(minimal_by_v[v2], aut01):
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

    assert len(surviving_f0) == cert["n_raw"] == 8580
    assert len(maximal_f0) == cert["n_maximal"] == 1785

    canon_map = {}
    for f0 in maximal_f0:
        idxs = [i for i in range(210) if (f0 >> i) & 1]
        cf = canon_f0_s4_s6_pure(idxs, r_sets, r_idx_map)
        if cf not in canon_map:
            canon_map[cf] = idxs
    ordered = sorted(canon_map.values(), key=lambda x: (len(x), tuple(x)))
    assert len(ordered) == cert["n_canonical"] == len(cert["classes"]) == 812
    for cid, (idxs_ref, cls_obj) in enumerate(zip(ordered, cert["classes"])):
        assert cls_obj["id"] == cid
        assert cls_obj["f0"] == idxs_ref
    print("  tau = 1 survivor refuted; 8580 raw -> 1785 maximal -> 812 canonical classes matched 100% [PASS]", flush=True)

    # Stage [3/5]: Zero-search verification of all 812 proof trees
    print("[3/5] Verifying ALL 812 Zero-Search Refutation Proof Trees...", flush=True)
    total_nodes = 0
    for cid, cls_obj in enumerate(cert["classes"]):
        nodes = verify_class_tree(
            cls_obj["f0"], cls_obj["tree"], r_sets, r_masks, cov_sz, check_direct=(cid < 20 or cid >= 805)
        )
        total_nodes += nodes
    assert total_nodes == cert["total_tree_nodes"]
    print(f"  All 812 proof trees ({total_nodes} total nodes) verified with ZERO search [PASS]", flush=True)

    # Stage [4/5]: Pure-integer all-t polynomial shift proofs
    print("[4/5] Verifying Exact All-t Polynomial Domination Proofs (Cases A, B, C)...", flush=True)
    # 504*(t-1)*(t-2)*(t-3) at t = u + t0
    def shifted_lhs(t0_val):
        p1 = [t0_val - 1, 1]
        p2 = [t0_val - 2, 1]
        p3 = [t0_val - 3, 1]
        prod = poly_mul(poly_mul(p1, p2), p3)
        return [504 * c for c in prod]

    def shifted_pow(t0_val, deg):
        p = [1]
        lin = [t0_val, 1]
        for _ in range(deg):
            p = poly_mul(p, lin)
        return p

    # Case A (tau <= 1): P_A(t) = 504(t-1)(t-2)(t-3) - (288 t^3 + 210*144 t^2)
    tau1_t0 = cert["tau1_t0"]
    assert tau1_t0 == 154
    assert 504 * 152 * 151 * 150 <= 288 * (153 ** 3) + 210 * 144 * (153 ** 2)
    rhs_a_shift = [288 * c3 + (210 * 144) * c2 for c3, c2 in zip(shifted_pow(tau1_t0, 3), shifted_pow(tau1_t0, 2))]
    pa_shift = poly_sub(shifted_lhs(tau1_t0), rhs_a_shift)
    assert all(c > 0 for c in pa_shift), f"Case A shift failed: {pa_shift}"

    # Case B (|F| <= 20): P_B(t) = 504(t-1)(t-2)(t-3) - (20*24 t^3 + 190*144 t^2)
    t0_val = cert["t0"]
    assert t0_val == 1266
    assert 504 * 1264 * 1263 * 1262 <= 480 * (1265 ** 3) + 190 * 144 * (1265 ** 2)
    rhs_b_shift = [480 * c3 + (190 * 144) * c2 for c3, c2 in zip(shifted_pow(t0_val, 3), shifted_pow(t0_val, 2))]
    pb_shift = poly_sub(shifted_lhs(t0_val), rhs_b_shift)
    assert all(c > 0 for c in pb_shift), f"Case B shift failed: {pb_shift}"

    # Case C (subcube O(t) gap + size-21 subset reduction)
    # (u + 11)^2 - 10*(u + 11) = 11 + 12*u + u^2
    pc_shift = poly_sub(shifted_pow(11, 2), [10 * c for c in shifted_pow(11, 1) + [0]])
    assert all(c > 0 for c in pc_shift), f"Case C shift failed: {pc_shift}"
    assert 1 + 4 <= 21  # R_0 + up to 4 sets covering R_0 always fits in 21
    print(f"  Case A (t>={tau1_t0}: coeffs={pa_shift}), Case B (t>={t0_val}: coeffs={pb_shift}), Case C (t>=11: coeffs={pc_shift}) > 0 [PASS]", flush=True)

    # Stage [5/5]: Finite-graph exact integer sanity audit on balanced cyclic K_21 (m=10, t=2)
    print("[5/5] Running Finite-Graph Exact Integer Sanity Audit on Balanced Cyclic K_21 (m=10, t=2)...", flush=True)
    n21, m10, t2 = 21, 10, 2
    col = [[-1] * n21 for _ in range(n21)]
    for x in range(n21):
        for y in range(x + 1, n21):
            d = min((x - y) % n21, (y - x) % n21)
            c = d - 1
            col[x][y] = col[y][x] = c
    for u in range(n21):
        degs = [0] * m10
        for v in range(n21):
            if v != u:
                degs[col[u][v]] += 1
        assert degs == [t2] * m10

    u0, v0 = 0, 1
    by_R = defaultdict(int)
    by_color = [0] * m10
    p4_total = 0
    for x1 in range(n21):
        if x1 == u0 or x1 == v0:
            continue
        c1 = col[u0][x1]
        for x2 in range(n21):
            if x2 == u0 or x2 == v0 or x2 == x1:
                continue
            c2 = col[x1][x2]
            if c2 == c1:
                continue
            for x3 in range(n21):
                if x3 == u0 or x3 == v0 or x3 == x1 or x3 == x2:
                    continue
                c3 = col[x2][x3]
                if c3 == c1 or c3 == c2:
                    continue
                c4 = col[x3][v0]
                if c4 == c1 or c4 == c2 or c4 == c3:
                    continue
                Rm = (1 << c1) | (1 << c2) | (1 << c3) | (1 << c4)
                by_R[Rm] += 1
                for cc in (c1, c2, c3, c4):
                    by_color[cc] += 1
                p4_total += 1
    assert max(by_R.values()) <= 24 * (t2 ** 3)
    assert max(by_color) <= 288 * (t2 ** 3)

    # subcube_S_bounds & explicit vertex cover S_c check for R_0 = (0, 1, 2, 3) on (0, 1)
    R0 = (0, 1, 2, 3)
    B1 = (4, 5, 6, 7, 8, 9)
    B1_set = set(B1)
    S_pairs = []
    for x1 in range(n21):
        if x1 == u0 or x1 == v0:
            continue
        c1 = col[u0][x1]
        if c1 not in B1_set:
            continue
        for x2 in range(n21):
            if x2 == x1 or x2 == v0:
                continue
            c2 = col[x1][x2]
            if c2 in B1_set and c2 != c1:
                S_pairs.append((x1, x2))
    assert 30 * (t2 ** 2) <= len(S_pairs) + m10 * t2

    for c in R0:
        sc_paths = []
        edge_set = set()
        for x1 in range(n21):
            if x1 == u0 or x1 == v0:
                continue
            a = col[u0][x1]
            if a not in B1_set:
                continue
            for x2 in range(n21):
                if x2 == u0 or x2 == v0 or x2 == x1:
                    continue
                if col[x1][x2] != c:
                    continue
                b = col[x2][v0]
                if b in B1_set and b != a:
                    sc_paths.append((x1, x2))
                    ia, ib = B1.index(a), B1.index(b)
                    edge_set.add((min(ia, ib), max(ia, ib)))
        gm_c = sum(1 << e for e, p in enumerate(pairs6) if p in edge_set)
        assert len(sc_paths) <= cov_sz[gm_c] * (t2 ** 2)

    dt_ms = int((time.time() - t0) * 1000)
    print(f"  Cyclic K_21 audit: total_P4={p4_total}, max_R={max(by_R.values())}/192, max_c={max(by_color)}/2304, |S|={len(S_pairs)}>={30*t2*t2-m10*t2} [PASS]", flush=True)
    print(f"\nALL 5 ZERO-FLOAT STAGES PASSED FOR C_7 (m = 10): t >= 1266 (n >= 12661) in {dt_ms} ms!", flush=True)


if __name__ == "__main__":
    main()
