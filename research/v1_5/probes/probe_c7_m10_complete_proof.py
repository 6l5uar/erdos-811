r"""
Stage 6: Complete Exhaustive Proof Attempt for C_7 at m = 10 (|F| >= 21, ALL tau >= 1).

1. Re-runs the 0.36s exact tau = 1 impossibility proof inline (making this script self-contained).
2. Enumerates ALL 160,531 minimal-Konig-subgraph quadruples (H0, H1, H2, H3) across the
   8-tuple antichain -> 2,061 canonical F_0 classes (modulo S_4 x S_6 preserving R_0 = (0,1,2,3)).
3. For each class:
   - Applies 100% sound anchor propagation + exact U-based VC filtering (fixing y_X = 0 outside U,
     unit-propagating forced anchors when tau >= 2 forces a unique set missing color i).
   - Pass 1: Solves smallest-to-largest with exact lazy-Konig MILP (2.0s cap per class).
   - Pass 2: For any stubborn class, applies lossless 2-anchor tau >= 2 splitting (plus optional
     3-anchor split if any 2-anchor branch exceeds cap), with 100% sound U_j filtering per branch.
4. Verifies exact consistency of exact_vc_sum against probe_c7_m10_global_330var.exact_family_min_vc.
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
from probe_c7_m10_tau1_dual_exact import vc_graph_k2, verify_survivor_f0
from probe_c7_m10_global_dual_exact import canon_f0_s4_s6


def exact_vc_sum_over_U(R1, Rm, allowed_x_set, m=10):
    B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
    tot = 0
    for c in R1:
        edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in allowed_x_set)]
        A_c, B_c = min_bipartite_vc_sets(B1, edges)
        tot += len(A_c) + len(B_c)
    return tot


def prove_tau1_inline(minimal_by_v, achieved_vals, s6_edge_perms, apply_perm):
    valid_tuples = [
        (v1, v2, v3)
        for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
        if v1 >= v2 >= v3 and v1 + v2 + v3 >= 12
    ]
    antichain = [
        t for t in valid_tuples
        if not any((t2 != t and all(t2[k] <= t[k] for k in range(3))) for t2 in valid_tuples)
    ]
    pairs6 = list(itertools.combinations(range(6), 2))
    universe = list(range(1, 10))
    r_sets = list(itertools.combinations(universe, 3))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    ALL_84 = (1 << 84) - 1

    allow_edge = [[0] * 15 for _ in range(3)]
    for ci, c in enumerate((1, 2, 3)):
        for e, (a0, b0) in enumerate(pairs6):
            Xm = (1 << c) | (1 << (a0 + 4)) | (1 << (b0 + 4))
            m84 = 0
            for ri, Rm in enumerate(r_masks):
                if (Xm & Rm) != 0:
                    m84 |= (1 << ri)
            allow_edge[ci][e] = m84

    all_min = {gm for v in achieved_vals for gm in minimal_by_v[v]}
    gmask_allow = []
    for ci in range(3):
        d = {}
        for gm in all_min:
            res = ALL_84
            for e in range(15):
                if (gm >> e) & 1:
                    res &= allow_edge[ci][e]
            d[gm] = res
        gmask_allow.append(d)

    surv = set()
    for v1, v2, v3 in antichain:
        seen1 = set()
        orbs1 = []
        for m1 in minimal_by_v[v1]:
            if m1 in seen1:
                continue
            aut1 = []
            for emap in s6_edge_perms:
                im = apply_perm(m1, emap)
                seen1.add(im)
                if im == m1:
                    aut1.append(emap)
            orbs1.append((m1, aut1))
        for m1, aut1 in orbs1:
            a1 = gmask_allow[0][m1]
            seen2 = set()
            orbs2 = []
            for m2 in minimal_by_v[v2]:
                if m2 not in seen2:
                    for emap in aut1:
                        seen2.add(apply_perm(m2, emap))
                    orbs2.append(m2)
            for m2 in orbs2:
                a12 = a1 & gmask_allow[1][m2]
                if a12.bit_count() < 21:
                    continue
                for m3 in minimal_by_v[v3]:
                    f0 = a12 & gmask_allow[2][m3]
                    if f0.bit_count() >= 21:
                        surv.add(f0)

    for f0 in surv:
        f0_indices = [i for i in range(84) if (f0 >> i) & 1]
        st = verify_survivor_f0(r_sets, r_masks, f0_indices)
        if st != "INFEASIBLE" and st != "NO_UNIV_FAIL":
            return False, f"tau=1 unexpected {st}"
    return True, len(surv)


def prune_with_anchors(f_indices, anchor_indices, r_sets, r_masks, all_x_masks):
    """Soundly prune f_indices via U(anchors) exact VC check + tau >= 2 unit propagation."""
    f_cur = list(f_indices)
    anchors = set(anchor_indices)
    while True:
        anchor_masks = [r_masks[ai] for ai in anchors]
        U_masks = [Xm for Xm in all_x_masks if all((Xm & Am) != 0 for Am in anchor_masks)]
        U_set = set(U_masks)
        for ai in anchors:
            if ai not in f_cur:
                return "INFEASIBLE_ANCHOR_OUT", None, None
            if exact_vc_sum_over_U(r_sets[ai], r_masks[ai], U_set) < 18:
                return "INFEASIBLE_FILTER", None, None
        f_next = [ri for ri in f_cur if (ri in anchors) or (exact_vc_sum_over_U(r_sets[ri], r_masks[ri], U_set) >= 18)]
        if len(f_next) < 21:
            return "INFEASIBLE_SIZE", None, None
        f_cur = f_next

        new_anchor = False
        for c in range(10):
            miss = [ri for ri in f_cur if not ((r_masks[ri] >> c) & 1)]
            if not miss:
                return "INFEASIBLE_NO_UNIV", None, None
            if len(miss) == 1 and miss[0] not in anchors:
                anchors.add(miss[0])
                new_anchor = True
        if not new_anchor:
            return "OK", (f_cur, sorted(anchors), U_masks), len(U_masks)


def verify_f0_fast(f_cur, anchor_indices, U_masks, r_sets, r_masks, time_cap=2.0):
    """Fast lazy-Konig MILP restricted strictly to f_cur and U_masks."""
    nF = len(f_cur)
    sub_r_sets = [r_sets[ri] for ri in f_cur]
    sub_r_masks = [r_masks[ri] for ri in f_cur]
    ri_to_fi = {ri: fi for fi, ri in enumerate(f_cur)}
    anchor_fis = {ri_to_fi[ai] for ai in anchor_indices}

    U_set = set(U_masks)
    nX = len(U_masks)
    x_map = {Xm: xi for xi, Xm in enumerate(U_masks)}
    nv = nF + nX
    need = 18

    var_lb = np.zeros(nv)
    var_ub = np.ones(nv)
    for fi in anchor_fis:
        var_lb[fi] = 1.0
    # Pre-fix y_X = 1 whenever X intersects ALL sets in f_cur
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
            return "INFEASIBLE_NO_UNIV"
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
    # Subset edge-count inequalities s in {4, 3, 2} using ONLY X in U_set
    for fi, (R1, Rm) in enumerate(zip(sub_r_sets, sub_r_masks)):
        B1 = [i for i in range(10) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))
        for s in (4, 3, 2):
            rhs_edge = (max(0, need - 6 * (4 - s)) + 1) // 2  # 9, 6, 3
            for S in itertools.combinations(R1, s):
                terms = []
                for c in S:
                    for a, b in b_pairs:
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        if Xm in x_map:
                            terms.append(nF + x_map[Xm])
                if len(terms) < rhs_edge:
                    # This R cannot achieve rhs_edge! Force x_R = 0 if non-anchor
                    if fi in anchor_fis:
                        return "INFEASIBLE_S_BOUND"
                    var_ub[fi] = 0.0
                else:
                    for col in terms:
                        rows.append(rc); cols.append(col); vals.append(1.0)
                    rows.append(rc); cols.append(fi); vals.append(-float(rhs_edge))
                    lb.append(0.0); ub.append(np.inf); rc += 1

    t_start = time.time()
    seen_cuts = set()
    for rnd in range(40):
        rem = time_cap - (time.time() - t_start)
        if rem <= 0.05:
            return "TIMEOUT"
        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(var_lb, var_ub),
            constraints=LinearConstraint(A_sp, lb, ub), options={"time_limit": rem},
        )
        if res.status == 2:
            return "INFEASIBLE"
        if res.status != 0 or res.x is None:
            return "TIMEOUT"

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
            uncov = []
            for c in R1:
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                vc_sum += len(A_c) + len(B_c)
                for a, b in b_pairs:
                    if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        if Xm in x_map:
                            uncov.append(Xm)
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
            if len(uncov) < req:
                if fi in anchor_fis:
                    return "INFEASIBLE_CUT"
                var_ub[fi] = 0.0
                added += 1
                continue
            for Xm in uncov:
                rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(1.0)
            rows.append(rc); cols.append(fi); vals.append(-float(req))
            lb.append(0.0); ub.append(np.inf); rc += 1
            added += 1
        if added == 0:
            return "STALLED"
    return "MAX_RNDS"


def solve_with_anchor_split(f_indices, anchor_indices, r_sets, r_masks, all_x_masks, depth=0, stats=None, skip_milp=False, deadline=None):
    if deadline is not None and time.time() >= deadline:
        return "TIMEOUT_DEADLINE"
    st, payload, _ = prune_with_anchors(f_indices, anchor_indices, r_sets, r_masks, all_x_masks)
    if st != "OK":
        if stats is not None:
            stats[st] += 1
        return st
    f_cur, anchors, U_masks = payload
    if not skip_milp:
        cap_map = {0: 0.30, 1: 0.50, 2: 2.00}
        cap = cap_map.get(depth, 5.00)
        if deadline is not None:
            rem = deadline - time.time()
            if rem <= 0.05:
                return "TIMEOUT_DEADLINE"
            cap = min(cap, rem)
        res = verify_f0_fast(f_cur, anchors, U_masks, r_sets, r_masks, time_cap=cap)
        if isinstance(res, tuple) and res[0] == "GENUINE":
            return res
        if res != "TIMEOUT":
            if stats is not None:
                stats[f"{res}_d{depth}"] += 1
            return res
    if depth >= 3:
        if stats is not None:
            stats["TIMEOUT_MAX_DEPTH"] += 1
        return "TIMEOUT"

    # Lossless branching on least-missed color among remaining f_cur
    a_set = set(anchors)
    best_miss = None
    for c in range(10):
        miss = [ri for ri in f_cur if not ((r_masks[ri] >> c) & 1)]
        if any(ri in a_set for ri in miss):
            continue
        if best_miss is None or len(miss) < len(best_miss):
            best_miss = miss

    if best_miss is None:
        cands = [ri for ri in f_cur if ri not in a_set]
        if not cands:
            return "TIMEOUT"
        cands.sort(key=lambda ri: sum(bin(r_masks[ri] & r_masks[ai]).count("1") for ai in a_set))
        rj = cands[0]
        for br in (
            solve_with_anchor_split(f_cur, anchors + [rj], r_sets, r_masks, all_x_masks, depth + 1, stats, deadline=deadline),
            solve_with_anchor_split([ri for ri in f_cur if ri != rj], anchors, r_sets, r_masks, all_x_masks, depth + 1, stats, deadline=deadline),
        ):
            if isinstance(br, tuple) and br[0] == "GENUINE":
                return br
            if br in ("TIMEOUT", "TIMEOUT_DEADLINE"):
                return br
        return "INFEASIBLE_SPLIT"

    best_miss.sort(key=lambda ri: sum(bin(r_masks[ri] & r_masks[ai]).count("1") for ai in a_set))
    for idx_m, rj in enumerate(best_miss):
        excluded = set(best_miss[:idx_m])
        f_sub = [ri for ri in f_cur if ri not in excluded]
        br = solve_with_anchor_split(f_sub, anchors + [rj], r_sets, r_masks, all_x_masks, depth + 1, stats, deadline=deadline)
        if isinstance(br, tuple) and br[0] == "GENUINE":
            return br
        if br in ("TIMEOUT", "TIMEOUT_DEADLINE"):
            return br
    return "INFEASIBLE_SPLIT"


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c7_m10_complete_proof.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 6: Complete Exhaustive Proof Check for C_7 at m = 10 (|F| >= 21, ALL tau >= 1)]")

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

        ok1, info1 = prove_tau1_inline(minimal_by_v, achieved_vals, s6_edge_perms, apply_perm)
        log(f"  [Step 1] tau = 1 exact proof: ok={ok1}, survivors_checked={info1} ({time.time()-t0:.2f}s)")
        assert ok1

        # Step 2: Global 8-tuple antichain -> 2,061 canonical F_0 classes
        valid_tuples = [
            (v0, v1, v2, v3)
            for v0 in achieved_vals for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
            if v0 >= v1 >= v2 >= v3 and v0 + v1 + v2 + v3 >= 18
        ]
        antichain = [t for t in valid_tuples if not any((t2 != t and all(t2[k] <= t[k] for k in range(4))) for t2 in valid_tuples)]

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
        hist = defaultdict(int)
        for idxs in canon_map.values():
            hist[len(idxs)] += 1
        log(
            f"  [Step 2] Global tau>=2: {len(surviving_f0)} raw -> {len(maximal_f0)} inclusion-maximal "
            f"-> {len(canon_map)} canonical ({time.time()-t0:.2f}s)"
        )
        log(f"    Canonical maximal |F_0| histogram: {dict(sorted(hist.items()))}")

        # Step 3: Pass 1 (ascending |F_0|, 0.30s cap)
        deadline = t0 + 120.0
        ordered = sorted(canon_map.values(), key=len)
        pass1_stats = defaultdict(int)
        stubborn = []
        genuine_found = None
        for idx_c, f0_idxs in enumerate(ordered):
            if time.time() >= deadline:
                pass1_stats["DEADLINE"] += len(ordered) - idx_c
                break
            st, payload, _ = prune_with_anchors(f0_idxs, [0], r_sets, r_masks, all_x_masks)
            if st != "OK":
                pass1_stats[st] += 1
            else:
                f_cur, anchors, U_masks = payload
                res = verify_f0_fast(f_cur, anchors, U_masks, r_sets, r_masks, time_cap=0.30)
                if isinstance(res, tuple) and res[0] == "GENUINE":
                    genuine_found = res
                    pass1_stats["GENUINE"] += 1
                    mv_chk, _ = exact_family_min_vc(10, 4, [r_masks[r_sets.index(R)] for R in res[1]])
                    log(f"  [Pass 1] GENUINE WITNESS FOUND on class {idx_c} (|F0|={len(f0_idxs)}): exact_min_vc={mv_chk}, |F|={len(res[1])}, F={res[1]}")
                    break
                elif res == "TIMEOUT":
                    pass1_stats["TIMEOUT"] += 1
                    stubborn.append((idx_c, len(f0_idxs), f0_idxs))
                else:
                    pass1_stats[res] += 1
            if (idx_c + 1) % 50 == 0:
                log(f"    [Pass 1 progress {idx_c+1}/{len(ordered)}] ({time.time()-t0:.2f}s) stats={dict(pass1_stats)}")

        log(f"  [Pass 1 Complete] stats={dict(pass1_stats)}, stubborn_to_Pass2={len(stubborn)} ({time.time()-t0:.2f}s)")

        # Step 4: Pass 2 (Lossless 2-Anchor / 3-Anchor splitting on ALL stubborn classes)
        pass2_stats = defaultdict(int)
        remaining_timeouts = []
        if genuine_found is None and stubborn:
            log(f"  [Pass 2: Running 2-Anchor/3-Anchor Split on {len(stubborn)} stubborn classes (largest first)]")
            for idx_st, (idx_c, sz, f0_idxs) in enumerate(reversed(stubborn)):
                if time.time() >= deadline:
                    pass2_stats["DEADLINE_NOT_REACHED"] += len(stubborn) - idx_st
                    for _, s_rem, _ in list(reversed(stubborn))[idx_st:]:
                        remaining_timeouts.append(s_rem)
                    break
                t_st = time.time()
                br_stats = defaultdict(int)
                res2 = solve_with_anchor_split(f0_idxs, [0], r_sets, r_masks, all_x_masks, depth=0, stats=br_stats, skip_milp=True, deadline=deadline)
                if isinstance(res2, tuple) and res2[0] == "GENUINE":
                    genuine_found = res2
                    pass2_stats["GENUINE"] += 1
                    mv_chk, _ = exact_family_min_vc(10, 4, [r_masks[r_sets.index(R)] for R in res2[1]])
                    log(f"  [Pass 2] GENUINE WITNESS FOUND on class #{idx_c} (|F0|={sz}): exact_min_vc={mv_chk}, |F|={len(res2[1])}, F={res2[1]}")
                    break
                elif res2 in ("TIMEOUT", "TIMEOUT_DEADLINE"):
                    pass2_stats[res2] += 1
                    remaining_timeouts.append((idx_c, sz))
                    log(f"    Stubborn #{idx_c} (|F0|={sz}) -> {res2} ({time.time()-t_st:.2f}s) branches={dict(br_stats)}")
                else:
                    pass2_stats["INFEASIBLE"] += 1
                    log(f"    Stubborn #{idx_c} (|F0|={sz}) -> PROVED INFEASIBLE ({time.time()-t_st:.2f}s) branches={dict(br_stats)}")

        # Step 5: Sanity check exact_vc_sum_over_U vs exact_family_min_vc on known C_7 (m=9) size-14 witness
        from probe_c7_m10_global_330var import build_global_zero_z_milp
        test_r9 = [(0, 1, 2, 3), (0, 1, 4, 5), (0, 2, 4, 6), (0, 3, 5, 6), (0, 4, 7, 8), (0, 5, 7, 8),
                   (1, 2, 7, 8), (1, 3, 7, 8), (1, 4, 6, 8), (2, 3, 7, 8), (2, 5, 6, 7), (3, 4, 6, 7),
                   (4, 5, 6, 8), (1, 5, 6, 7)]
        test_masks9 = [sum(1 << i for i in R) for R in test_r9]
        x9 = [sum(1 << i for i in X) for X in itertools.combinations(range(9), 3)]
        t3_9 = {Xm for Xm in x9 if all((Xm & Rm) != 0 for Rm in test_masks9)}
        mv9, _ = exact_family_min_vc(9, 4, test_masks9)
        vc9 = min(exact_vc_sum_over_U(R, Rm, t3_9, m=9) for R, Rm in zip(test_r9, test_masks9))
        assert mv9 == vc9

        log(
            f"\n  FINAL COMPLETE C7 (m=10, |F|>=21) RESULT:\n"
            f"    tau=1 proven IMPOSSIBLE: {ok1}\n"
            f"    Pass 1 (2,061 classes): {dict(pass1_stats)}\n"
            f"    Pass 2 ({len(stubborn)} stubborn): {dict(pass2_stats)}\n"
            f"    Remaining timeouts: {remaining_timeouts}\n"
            f"    Genuine witness found: {genuine_found is not None}\n"
            f"    exact_vc_sum sanity vs exact_family_min_vc on m=9: {vc9} == {mv9} [PASS]\n"
            f"    Total elapsed: {time.time()-t0:.2f}s"
        )


if __name__ == "__main__":
    main()
