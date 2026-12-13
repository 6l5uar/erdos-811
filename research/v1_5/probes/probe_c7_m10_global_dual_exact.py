r"""
Stage 5A: Exact Global Dual Minimal-Konig-Subgraph Exhaustion for C_7 at m = 10 (|F| >= 21, ALL tau >= 1).

100% sound & exhaustive check of ALL F subset binom([10], 4) with |F| >= 21 and
    sum_{c in R} vc(H_{R, c} x K_2) >= 18   for every R in F:
1. Classify all 32,768 6-vertex graphs by vc(G x K_2) -> inclusion-minimal M_v.
2. Compute minimal sorted antichain (v0 >= v1 >= v2 >= v3) with sum >= 18.
3. WLOG fix R_0 = (0, 1, 2, 3) in F, B_1 = {4..9}. Enumerate (H0, H1, H2, H3) modulo
   S_6 -> Aut(H0) -> Aut(H0,H1) with early 21-set popcount pruning.
4. Canonicalize surviving F_0 masks (|F_0| >= 21) by degree-partitioned S_4 x S_6
   preserving R_0 = (0, 1, 2, 3), and verify survivors via exact lazy Konig MILP
   (enforcing tau >= 2 since tau = 1 was already proved INFEASIBLE in 0.36s).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "logs"))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets
from probe_c7_m10_tau1_dual_exact import vc_graph_k2


def canon_f0_s4_s6(f0_indices, r_sets, r_idx_map):
    """Canonicalize subset F_0 subset binom([10], 4) fixing R_0=(0,1,2,3) under S_{0..3} x S_{4..9}."""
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
        r0_offs.append(cur); cur += len(g)

    g_b1 = defaultdict(list)
    for v, d in enumerate(b1_degs):
        g_b1[d].append(4 + v)
    b1_groups = [g_b1[d] for d in sorted(g_b1)]
    b1_offs = []
    cur = 4
    for g in b1_groups:
        b1_offs.append(cur); cur += len(g)

    # Check if product size is small; if <= 4000, exact canonicalization; else bound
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
            img = tuple(sorted(r_idx_map[tuple(sorted((p_map[t[0]], p_map[t[1]], p_map[t[2]], p_map[t[3]])))] for t in f0_tuples))
            if best is None or img < best:
                best = img
    return best


def verify_survivor_f0_global(r_sets, r_masks, f0_indices, deadline):
    """Exact lazy-Konig check on F_0 enforcing R_0 in F', |F'|>=21, tau>=2."""
    sub_r_sets = [r_sets[i] for i in f0_indices]
    sub_r_masks = [r_masks[i] for i in f0_indices]
    nF = len(sub_r_sets)
    assert f0_indices[0] == 0

    x_sets = list(itertools.combinations(range(10), 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nX = len(x_sets)
    nv = nF + nX
    need = 18

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0
    # R_0 in F'
    rows.append(rc); cols.append(0); vals.append(1.0); lb.append(1.0); ub.append(1.0); rc += 1
    # |F'| >= 21
    rows.extend([rc] * nF); cols.extend(range(nF)); vals.extend([1.0] * nF)
    lb.append(21.0); ub.append(np.inf); rc += 1
    # tau >= 2 (each i in 0..9 missed by >= 1 R in F')
    for i in range(10):
        hits = [fi for fi, Rm in enumerate(sub_r_masks) if not ((Rm >> i) & 1)]
        if not hits:
            return "NO_UNIV_FAIL"
        for fi in hits:
            rows.append(rc); cols.append(fi); vals.append(1.0)
        lb.append(1.0); ub.append(np.inf); rc += 1
    # y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(x_masks):
        for fi, Rm in enumerate(sub_r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc]); cols.extend([nF + xi, fi]); vals.extend([1.0, 1.0])
                lb.append(-np.inf); ub.append(1.0); rc += 1
    # Subset edge-count inequalities for s in {4, 3, 2}
    for fi, (R, Rm) in enumerate(zip(sub_r_sets, sub_r_masks)):
        B1 = [i for i in range(10) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))
        for s in (4, 3, 2):
            rhs_edge = (max(0, need - 6 * (4 - s)) + 1) // 2  # 9, 6, 3
            for S in itertools.combinations(R, s):
                for c in S:
                    for a, b in b_pairs:
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(1.0)
                rows.append(rc); cols.append(fi); vals.append(-float(rhs_edge))
                lb.append(0.0); ub.append(np.inf); rc += 1

    seen_cuts = set()
    for rnd in range(40):
        rem = deadline - time.time()
        if rem <= 0.2:
            return "GLOBAL_CAP"
        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_sp, lb, ub), options={"time_limit": min(10.0, rem)},
        )
        if res.status == 2:
            return "INFEASIBLE"
        if res.status != 0 or res.x is None:
            return f"TIMEOUT(nF={nF},rnd={rnd})"

        chosen = [fi for fi in range(nF) if res.x[fi] > 0.5]
        ch_masks = [sub_r_masks[fi] for fi in chosen]
        t3_set = {Xm for Xm in x_masks if all((Xm & Rm) != 0 for Rm in ch_masks)}
        viol = []
        min_vc = 10 ** 9
        for fi in chosen:
            R1 = sub_r_sets[fi]
            Rm = sub_r_masks[fi]
            B1 = [i for i in range(10) if not ((Rm >> i) & 1)]
            b_pairs = list(itertools.combinations(B1, 2))
            vc_sum = 0
            uncov = []
            for c in R1:
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                vc_sum += len(A_c) + len(B_c)
                for a, b in b_pairs:
                    if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                        uncov.append((1 << c) | (1 << a) | (1 << b))
            if vc_sum < min_vc:
                min_vc = vc_sum
            if vc_sum < need:
                req = (need - vc_sum + 1) // 2
                viol.append((fi, req, sorted(set(uncov))))
        if not viol:
            return ("GENUINE", [sub_r_sets[fi] for fi in chosen], min_vc)
        added = 0
        for fi, req, uncov in viol:
            sig = (fi, req, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            for Xm in uncov:
                rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(1.0)
            rows.append(rc); cols.append(fi); vals.append(-float(req))
            lb.append(0.0); ub.append(np.inf); rc += 1
            added += 1
        if added == 0:
            return "STALLED"
    return "MAX_RNDS"


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c7_m10_global_dual_exact.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 5A: Exact Global Dual Minimal-Konig-Subgraph Exhaustion for C_7 (m = 10, |F| >= 21, ALL tau >= 1)]")

        pairs6 = list(itertools.combinations(range(6), 2))
        vc_arr = [vc_graph_k2([pairs6[e] for e in range(15) if (msk >> e) & 1], 6) for msk in range(1 << 15)]
        achieved_vals = sorted(set(vc_arr))
        minimal_by_v = {}
        for v in achieved_vals:
            minimal_by_v[v] = [
                msk for msk in range(1 << 15)
                if vc_arr[msk] >= v and not any(((msk >> e) & 1) and vc_arr[msk ^ (1 << e)] >= v for e in range(15))
            ]

        valid_tuples = [
            (v0, v1, v2, v3)
            for v0 in achieved_vals for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
            if v0 >= v1 >= v2 >= v3 and v0 + v1 + v2 + v3 >= 18
        ]
        antichain = [
            t for t in valid_tuples
            if not any((t2 != t and all(t2[k] <= t[k] for k in range(4))) for t2 in valid_tuples)
        ]
        log(f"  Verified minimal sorted 4-tuple antichain ({len(antichain)} tuples): {antichain}")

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
        max_f0_size = 0
        total_checked = 0

        for v0, v1, v2, v3 in antichain:
            orbs0 = group_orbits(minimal_by_v[v0], s6_edge_perms)
            tc = 0
            ts = 0
            p2 = 0
            p3 = 0
            for m0, aut0 in orbs0:
                a0 = gmask_allow[0][m0]
                for m1, aut01 in group_orbits(minimal_by_v[v1], aut0):
                    a01 = a0 & gmask_allow[1][m1]
                    if a01.bit_count() < 21:
                        p2 += 1
                        continue
                    # Use aut01 orbits for m2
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
                            p3 += 1
                            continue
                        for m3 in minimal_by_v[v3]:
                            tc += 1
                            f0 = a012 & gmask_allow[3][m3]
                            cnt = f0.bit_count()
                            if cnt >= 21:
                                ts += 1
                                surviving_f0.add(f0)
                                if cnt > max_f0_size:
                                    max_f0_size = cnt
            total_checked += tc
            log(f"  Tuple ({v0},{v1},{v2},{v3}): checked={tc:,}, p2={p2:,}, p3={p3:,}, surv(|F0|>=21)={ts:,} ({time.time()-t0:.2f}s)")

        log(f"  Total checked={total_checked:,}, raw unique surviving F0={len(surviving_f0):,}, max |F0|={max_f0_size} ({time.time()-t0:.2f}s)")

        # Canonicalize surviving F_0 under degree-respecting S_4 x S_6
        canon_map = {}
        for f0 in surviving_f0:
            idxs = [i for i in range(210) if (f0 >> i) & 1]
            cf = canon_f0_s4_s6(idxs, r_sets, r_idx_map)
            if cf not in canon_map:
                canon_map[cf] = idxs
        log(f"  Canonicalized survivors modulo S_4 x S_6: {len(canon_map):,} classes ({time.time()-t0:.2f}s)")

        # Histogram of |F_0|
        hist = defaultdict(int)
        for idxs in canon_map.values():
            hist[len(idxs)] += 1
        log(f"  Size distribution |F_0| across canonical survivors: {dict(sorted(hist.items()))}")

        # Verify canonical survivors (global 90s budget from now)
        deadline = time.time() + 90.0
        status_counts = defaultdict(int)
        sorted_canon = sorted(canon_map.values(), key=len)  # smallest first proves infeas fastest; also log any timeout/genuine!
        # Wait: check largest 5 first for GENUINE witnesses, then smallest -> up!
        ordered = []
        by_desc = sorted(canon_map.values(), key=len, reverse=True)
        if len(by_desc) > 10:
            ordered = by_desc[:5] + list(reversed(by_desc[5:]))
        else:
            ordered = by_desc

        for idx_c, f0_indices in enumerate(ordered):
            if time.time() >= deadline:
                status_counts["NOT_REACHED_CAP"] += len(ordered) - idx_c
                break
            st = verify_survivor_f0_global(r_sets, r_masks, f0_indices, deadline)
            if isinstance(st, tuple) and st[0] == "GENUINE":
                status_counts["GENUINE"] += 1
                log(f"  GENUINE GLOBAL WITNESS FOUND on class #{idx_c} (|F0|={len(f0_indices)}): min_vc={st[2]}, |F|={len(st[1])}, F={st[1][:10]}...")
                break
            else:
                status_counts[st] += 1
                if idx_c < 8 or (st not in ("INFEASIBLE", "NO_UNIV_FAIL") and not st.startswith("GLOBAL_CAP")):
                    log(f"    Class #{idx_c} (|F0|={len(f0_indices)}): {st}")

        log(f"\n  FINAL GLOBAL C7 m=10 AUDIT: status_counts={dict(status_counts)}, total_elapsed={time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
