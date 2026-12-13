r"""
Stage 8: Surgical Star-VC X-Ray on the 264 Maximal Classes (|F_0| >= 26) of C_7 at m = 10.

Combines:
  - Continuous v_{R, c} in [0, 6] variables (4 * nF <= 244 continuous vars),
  - Lean 6-star + 6-isolated cuts per (R, c) (ONLY <= 2,928 star/iso rows instead of 41k!),
  - Sound U(anchors) pruning + lazy exact Konig cuts,
to test the Top-10 largest stubborn classes (|F_0| = 42..61) first, and if fast,
sweep ALL 264 maximal classes of size >= 26 within a 90s budget.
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

from probe_c7_m10_global_330var import exact_family_min_vc
from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets
from probe_c7_m10_tau1_dual_exact import vc_graph_k2
from probe_c7_m10_global_dual_exact import canon_f0_s4_s6
from probe_c7_m10_complete_proof import prune_with_anchors


def verify_f0_star_vc(f_cur, anchor_indices, U_masks, r_sets, r_masks, time_cap=5.0):
    nF = len(f_cur)
    sub_r_sets = [r_sets[ri] for ri in f_cur]
    sub_r_masks = [r_masks[ri] for ri in f_cur]
    ri_to_fi = {ri: fi for fi, ri in enumerate(f_cur)}
    anchor_fis = {ri_to_fi[ai] for ai in anchor_indices}

    nX = len(U_masks)
    x_map = {Xm: xi for xi, Xm in enumerate(U_masks)}
    nV = 4 * nF
    nv = nF + nX + nV
    need = 18

    def v_idx(fi, k):
        return nF + nX + fi * 4 + k

    integrality = np.zeros(nv, dtype=int)
    integrality[: nF + nX] = 1
    var_lb = np.zeros(nv)
    var_ub = np.ones(nv)
    var_ub[nF + nX :] = 6.0

    for fi in anchor_fis:
        var_lb[fi] = 1.0
    for xi, Xm in enumerate(U_masks):
        if all((Xm & Rm) != 0 for Rm in sub_r_masks):
            var_lb[nF + xi] = 1.0

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0

    # |F'| >= 21
    rows.extend([rc] * nF); cols.extend(range(nF)); vals.extend([1.0] * nF)
    lb.append(21.0); ub.append(np.inf); rc += 1

    # tau >= 2
    for c in range(10):
        hits = [fi for fi, Rm in enumerate(sub_r_masks) if not ((Rm >> c) & 1)]
        if not hits:
            return "INFEASIBLE_NO_UNIV", 0, 0
        for fi in hits:
            rows.append(rc); cols.append(fi); vals.append(1.0)
        lb.append(1.0); ub.append(np.inf); rc += 1

    # y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(U_masks):
        if var_lb[nF + xi] > 0.5:
            continue
        for fi, Rm in enumerate(sub_r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc]); cols.extend([nF + xi, fi]); vals.extend([1.0, 1.0])
                lb.append(-np.inf); ub.append(1.0); rc += 1

    # Continuous v_{R, c} + 6 star cuts + 6 isolated-1 cuts per (R, c)
    for fi, (R1, Rm) in enumerate(zip(sub_r_sets, sub_r_masks)):
        B1 = [i for i in range(10) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))

        for k in range(4):
            rows.append(rc); cols.append(v_idx(fi, k)); vals.append(1.0)
        rows.append(rc); cols.append(fi); vals.append(-float(need))
        lb.append(0.0); ub.append(np.inf); rc += 1

        for k, c in enumerate(R1):
            vk = v_idx(fi, k)
            rows.extend([rc, rc]); cols.extend([vk, fi]); vals.extend([1.0, -6.0])
            lb.append(-np.inf); ub.append(0.0); rc += 1

            # v_{R,c} <= 2 * sum y_{c,a,b}
            rows.append(rc); cols.append(vk); vals.append(1.0)
            for a, b in b_pairs:
                Xm = (1 << c) | (1 << a) | (1 << b)
                if Xm in x_map:
                    rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(-2.0)
            lb.append(-np.inf); ub.append(0.0); rc += 1

            for u in B1:
                # 6 single-vertex star cuts
                rows.extend([rc, rc]); cols.extend([vk, fi]); vals.extend([1.0, -2.0])
                for a, b in b_pairs:
                    if u not in (a, b):
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        if Xm in x_map:
                            rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(-2.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

                # 6 isolated-vertex cuts
                rows.extend([rc, rc]); cols.extend([vk, fi]); vals.extend([1.0, -5.0])
                for b in B1:
                    if b != u:
                        Xm = (1 << c) | (1 << u) | (1 << b)
                        if Xm in x_map:
                            rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(-1.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

    t_start = time.time()
    seen_cuts = set()
    total_cuts = 0
    for rnd in range(1, 35):
        rem = time_cap - (time.time() - t_start)
        if rem <= 0.05:
            return "TIMEOUT", rnd - 1, total_cuts
        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=integrality, bounds=Bounds(var_lb, var_ub),
            constraints=LinearConstraint(A_sp, lb, ub), options={"time_limit": rem},
        )
        if res.status == 2:
            return "INFEASIBLE", rnd, total_cuts
        if res.status != 0 or res.x is None:
            return "TIMEOUT", rnd - 1, total_cuts

        chosen = [fi for fi in range(nF) if res.x[fi] > 0.5]
        ch_masks = [sub_r_masks[fi] for fi in chosen]
        t3_set = {Xm for Xm in U_masks if all((Xm & Rm) != 0 for Rm in ch_masks)}

        viol = []
        min_vc = 10 ** 9
        for fi in chosen:
            R1 = sub_r_sets[fi]
            Rm = sub_r_masks[fi]
            B1 = [i for i in range(10) if not ((Rm >> i) & 1)]
            b_pairs = list(itertools.combinations(B1, 2))
            vc_sum = 0
            for k, c in enumerate(R1):
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                actual_vc = len(A_c) + len(B_c)
                vc_sum += actual_vc
                if actual_vc + 1e-5 < float(res.x[v_idx(fi, k)]):
                    uncov = []
                    for a, b in b_pairs:
                        if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                            Xm = (1 << c) | (1 << a) | (1 << b)
                            if Xm in x_map:
                                uncov.append(Xm)
                    viol.append((fi, k, actual_vc, sorted(set(uncov))))
            if vc_sum < min_vc:
                min_vc = vc_sum

        if min_vc >= need:
            return ("GENUINE", [sub_r_sets[fi] for fi in chosen], min_vc), rnd, total_cuts

        added = 0
        for fi, k, actual_vc, uncov in viol:
            sig = (fi, k, actual_vc, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            rows.extend([rc, rc]); cols.extend([v_idx(fi, k), fi]); vals.extend([1.0, -float(actual_vc)])
            for Xm in uncov:
                rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(-2.0)
            lb.append(-np.inf); ub.append(0.0); rc += 1
            added += 1; total_cuts += 1
        if added == 0:
            return "STALLED", rnd, total_cuts
    return "MAX_RNDS", 34, total_cuts


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c7_m10_stubborn_xray.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 8: Surgical Star-VC X-Ray on Maximal Classes (|F_0| >= 26) of C_7 at m = 10]")

        pairs6 = list(itertools.combinations(range(6), 2))
        vc_arr = [vc_graph_k2([pairs6[e] for e in range(15) if (msk >> e) & 1], 6) for msk in range(1 << 15)]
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

        valid_tuples = [
            (v0, v1, v2, v3)
            for v0 in achieved_vals for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
            if v0 >= v1 >= v2 >= v3 and v0 + v1 + v2 + v3 >= 18
        ]
        antichain = [t for t in valid_tuples if not any((t2 != t and all(t2[k] <= t[k] for k in range(4))) for t2 in valid_tuples)]

        r_sets = list(itertools.combinations(range(10), 4))
        r_idx_map = {R: i for i, R in enumerate(r_sets)}
        r_masks = [sum(1 << i for i in R) for R in r_sets]
        all_x_masks = [sum(1 << i for i in X) for X in itertools.combinations(range(10), 3)]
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
        gmask_allow = [{gm: (lambda r=ALL_210: [r := r & allow_edge[c][e] for e in range(15) if (gm >> e) & 1] and r or r)() for gm in all_min_masks} for c in range(4)]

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

        ge26 = sorted([idxs for idxs in canon_map.values() if len(idxs) >= 26], key=len, reverse=True)
        log(f"  Generated {len(canon_map)} canonical maximal classes -> {len(ge26)} classes with |F_0| >= 26 ({time.time()-t0:.2f}s)")

        # Test #1: Top-10 largest stubborn classes (5.0s cap each)
        log("\n  [Test 1: Top-10 Largest Maximal Classes (|F_0| = 42..61, cap=5.0s each)]")
        genuine_found = None
        top10_stats = defaultdict(int)
        for rank, f0_idxs in enumerate(ge26[:10]):
            t_c = time.time()
            st, payload, _ = prune_with_anchors(f0_idxs, [0], r_sets, r_masks, all_x_masks)
            if st != "OK":
                top10_stats[st] += 1
                log(f"    Top #{rank} (|F_0|={len(f0_idxs)}): {st} ({time.time()-t_c:.2f}s)")
                continue
            f_cur, anchors, U_masks = payload
            res, rnds, cuts = verify_f0_star_vc(f_cur, anchors, U_masks, r_sets, r_masks, time_cap=5.0)
            if isinstance(res, tuple) and res[0] == "GENUINE":
                genuine_found = res
                top10_stats["GENUINE"] += 1
                mv_chk, _ = exact_family_min_vc(10, 4, [r_masks[r_sets.index(R)] for R in res[1]])
                log(f"    Top #{rank} (|F_0|={len(f0_idxs)}): GENUINE WITNESS! exact_min_vc={mv_chk}, |F|={len(res[1])}, F={res[1]}")
                break
            top10_stats[res] += 1
            log(f"    Top #{rank} (|F_0|={len(f0_idxs)}, pruned={len(f_cur)}, |U|={len(U_masks)}): {res} (rnds={rnds}, cuts={cuts}, {time.time()-t_c:.2f}s)")

        # Test #2: Sweep rest of ge26 (up to 90s total deadline) if none genuinely failed cleanly & top10 didn't all timeout
        rem_stats = defaultdict(int)
        if genuine_found is None and top10_stats["INFEASIBLE"] > 0:
            deadline = t0 + 90.0
            log(f"\n  [Test 2: Sweeping remaining {len(ge26)-10} classes (|F_0|>=26, ascending, cap=2.0s, deadline=90s)]")
            for idx_s, f0_idxs in enumerate(reversed(ge26[10:])):
                if time.time() >= deadline:
                    rem_stats["DEADLINE"] += len(ge26) - 10 - idx_s
                    break
                st, payload, _ = prune_with_anchors(f0_idxs, [0], r_sets, r_masks, all_x_masks)
                if st != "OK":
                    rem_stats[st] += 1
                    continue
                f_cur, anchors, U_masks = payload
                res, rnds, cuts = verify_f0_star_vc(f_cur, anchors, U_masks, r_sets, r_masks, time_cap=min(2.0, deadline - time.time()))
                if isinstance(res, tuple) and res[0] == "GENUINE":
                    genuine_found = res
                    rem_stats["GENUINE"] += 1
                    mv_chk, _ = exact_family_min_vc(10, 4, [r_masks[r_sets.index(R)] for R in res[1]])
                    log(f"    Sweep #{idx_s} (|F_0|={len(f0_idxs)}): GENUINE WITNESS! exact_min_vc={mv_chk}, |F|={len(res[1])}, F={res[1]}")
                    break
                rem_stats[res] += 1
                if (idx_s + 1) % 50 == 0:
                    log(f"      [Sweep {idx_s+1}/{len(ge26)-10}] ({time.time()-t0:.2f}s) stats={dict(rem_stats)}")
        else:
            log("\n  [Skipping Test 2 sweep because top-10 did not kill cleanly or witness found]")

        log(f"\n  FINAL STAGE 8 SUMMARY: top10={dict(top10_stats)}, rem={dict(rem_stats)}, elapsed={time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
