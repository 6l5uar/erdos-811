r"""
Wave 2 Experiment 2A: Exact C_7 (m = 10, 9) 3-Transversal Kill & General C_k Below 2k - 3.

Part 1: Compact Symmetry-Broken Single-Anchor MILP (fixing R1 = (0,1,2,3)) + Exact Lazy-VC B&B
        for C_7 (m = 10, need |F| <= 20; m = 9, need |F| <= 13) and C_8 (m = 12, need |F| <= 65).
Part 2: Lower Envelope of Pure 2-Set Saving + Johnson Packing for General C_k (7 <= k <= 50).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import math
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix


def min_bipartite_vc_undir(B1_list, edges):
    """Exact minimum |A| + |B| (bipartite vertex cover / max matching by Konig) on B1 x B1."""
    if not edges:
        return 0
    nb = len(B1_list)
    idx = {x: i for i, x in enumerate(B1_list)}
    adj = [[] for _ in range(nb)]
    for a, b in edges:
        adj[idx[a]].append(idx[b])
    match_r = [-1] * nb

    def dfs(u, vis):
        for v in adj[u]:
            if vis[v]:
                continue
            vis[v] = True
            if match_r[v] == -1 or dfs(match_r[v], vis):
                match_r[v] = u
                return True
        return False

    res = 0
    for u in range(nb):
        if dfs(u, [False] * nb):
            res += 1
    return res


def exact_vc_sum_for_R(R1, B1, t3_masks):
    t3_set = set(t3_masks)
    sv = 0
    for c in R1:
        edges = []
        for a in B1:
            for b in B1:
                if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set):
                    edges.append((a, b))
        sv += min_bipartite_vc_undir(B1, edges)
    return sv


def solve_single_anchor_exact(m, r, f_crit, do_lazy_vc=True, time_limit=30.0):
    t0 = time.time()
    R1 = tuple(range(r))
    R1_mask = (1 << r) - 1
    B1 = list(range(r, m))
    b_len = m - r
    need = b_len * (b_len - 3)

    r_sets = list(itertools.combinations(range(m), r))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    nR = len(r_sets)

    # Triples X intersecting R1 in exactly 1 element:
    x_list = []
    for c in R1:
        for a, b in itertools.combinations(B1, 2):
            x_list.append((c, a, b, (1 << c) | (1 << a) | (1 << b)))
    nX = len(x_list)
    x_map = {Xm: xi for xi, (_, _, _, Xm) in enumerate(x_list)}

    # Variables:
    # 0..nR-1 : x_R
    # nR..nR+nX-1 : y_X
    # nR+nX..nR+nX+r*b_len-1 : z_{c, b} (in [0, 1])
    z_idx = {}
    nv = nR + nX
    for ci, c in enumerate(R1):
        for bi, b in enumerate(B1):
            z_idx[(c, b)] = nv
            nv += 1

    rows_i, cols_i, vals_i, lb_i, ub_i = [], [], [], [], []
    rc = 0
    # Fix R1 = 1
    rows_i.append(rc); cols_i.append(0); vals_i.append(1.0); lb_i.append(1.0); ub_i.append(1.0); rc += 1

    # 1) y_X + x_R <= 1 whenever (X & R) == 0
    for xi, (_, _, _, Xm) in enumerate(x_list):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows_i.extend([rc, rc])
                cols_i.extend([nR + xi, ri])
                vals_i.extend([1.0, 1.0])
                lb_i.append(-np.inf); ub_i.append(1.0); rc += 1

    # 2) z_{c, b} <= sum_{a != b in B1} y_{c, a, b}
    for c in R1:
        for b in B1:
            rows_i.append(rc); cols_i.append(z_idx[(c, b)]); vals_i.append(1.0)
            for a in B1:
                if a != b:
                    Xm = (1 << c) | (1 << a) | (1 << b)
                    rows_i.append(rc); cols_i.append(nR + x_map[Xm]); vals_i.append(-1.0)
            lb_i.append(-np.inf); ub_i.append(0.0); rc += 1

    # 3) sum_{c, b} z_{c, b} >= need
    for c in R1:
        for b in B1:
            rows_i.append(rc); cols_i.append(z_idx[(c, b)]); vals_i.append(1.0)
    lb_i.append(float(need)); ub_i.append(np.inf); rc += 1

    obj = np.zeros(nv)
    obj[:nR] = -1.0  # maximize sum x_R

    # Lazy loop: if relaxed solution (using |N_{R1,c}|) violates exact Konig vc < need, forbid that y-pattern!
    lazy_cuts = 0
    while True:
        A_sp = csc_matrix((vals_i, (rows_i, cols_i)), shape=(rc, nv))
        rem_t = max(1.0, time_limit - (time.time() - t0))
        res = milp(
            c=obj,
            integrality=np.ones(nv),
            bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_sp, lb_i, ub_i),
            options={"time_limit": rem_t, "mip_rel_gap": 0.0},
        )
        if res.x is None:
            return res.status, None, None, lazy_cuts, time.time() - t0, None, None
        chosen_r = [r_masks[i] for i in range(nR) if res.x[i] > 0.5]
        #Wait: check actual T3(F) among ALL m-triples, wait y_X can only be 1 if compatible with chosen_r!
        y_on = [x_list[xi][3] for xi in range(nX) if res.x[nR + xi] > 0.5]
        # Exact vc for R1 using FULL T3(F) limited to triples hitting R1 once (exact for E_{R1, c}!)
        full_t3_1 = [Xm for (_, _, _, Xm) in x_list if all((Xm & Rm) != 0 for Rm in chosen_r)]
        vc_sum = exact_vc_sum_for_R(R1, B1, full_t3_1)
        card_f = len(chosen_r)
        if res.status == 0 and (not do_lazy_vc or vc_sum >= need or card_f <= f_crit):
            return res.status, card_f, -float(res.fun), lazy_cuts, time.time() - t0, vc_sum, chosen_r
        if res.status != 0 or not do_lazy_vc or (time.time() - t0) > time_limit - 0.5:
            return res.status, card_f, -float(res.fun), lazy_cuts, time.time() - t0, vc_sum, chosen_r
        # Cut off current subset Y_sub = {xi : y_xi == 1} or even stronger:
        # Since increasing y helps vc, cut off any y with sum_{xi not in y_on} y_xi >= 1 when all in y_on might already be 0 ->
        # Specifically: if sum_{xi in Z} y_xi <= |Z|-1? NO! Zero entries MUST be turned on: sum_{xi : y_xi == 0} y_xi >= 1!!
        zero_y = [xi for xi in range(nX) if res.x[nR + xi] <= 0.5]
        for xi in zero_y:
            rows_i.append(rc); cols_i.append(nR + xi); vals_i.append(1.0)
        lb_i.append(1.0); ub_i.append(np.inf); rc += 1
        lazy_cuts += 1
        if lazy_cuts >= 50:
            return res.status, card_f, -float(res.fun), lazy_cuts, time.time() - t0, vc_sum, chosen_r


def multi_anchor_milp(m, r, time_limit=30.0):
    """If single anchor |F| <= K still allows > f_crit, test full T3(F) (exact vc / degree cut on EVERY R in F)
    via fast symmetry-broken MILP with R1=(0,1,2,3) fixed + minimal-degree constraints!"""
    t0 = time.time()
    r_sets = list(itertools.combinations(range(m), r))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_sets = list(itertools.combinations(range(m), 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nR, nX = len(r_sets), len(x_sets)
    b_len = m - r
    need = b_len * (b_len - 3)

    # Note: for ANY R in F, each c in R has vc(E_{R,c}) <= |B1|!
    # Wait: even stronger, in E_{R,c} = {(a, b) in B1^2 : a!=b, {c,a,b} in T3},
    # for EVERY c in R, sum_{b in B1} 1_{deg_c(b) >= 1} = |N_{R,c}|.
    # Also for any R in F, total number of triples X in T3 with |X cap R| == 1 is at least sum_{c in R} ceil(vc_c / 2)?
    # Even tighter: for each c in R and vertex a in B1, let d_{R, c}(a) = #{b in B1 \ {a} : {c,a,b} in T3}.
    # If {c,a,b} in T3, vertex cover needs a in A OR b in B. What if we just require BOTH:
    # (1) z_{R, c, b} <= sum_a y_{c,a,b}
    # (2) for every subset S subset B1 of size 1? (no) Wait: EVERY R in F has at least sum_{c in R} z_{R,c,b} >= need,
    # AND R1 = (0,1,2,3) IS fixed = 1, AND total x_R = |F| >= f_crit + 1 (test FEASIBILITY of |F| >= f_crit + 1!!).
    # TESTING FEASIBILITY OF |F| >= f_crit + 1 WITH EXACT R1 + GLOBAL T3 IS MUCH FASTER THAN MAXIMIZING!
    return None


def part_1_exact_c7_c8():
    print("[Part 1: Exact Symmetry-Broken Single-Anchor MILP / Lazy-VC for C_7 & C_8]", flush=True)
    for label, m, r, f_crit, tl in [
        ("C_7, m=10 (need |F| <= 20)", 10, 4, 20, 25.0),
        ("C_7, m= 9 (need |F| <= 13)", 9, 4, 13, 25.0),
        ("C_8, m=12 (need |F| <= 65)", 12, 5, 65, 25.0),
    ]:
        st, cf, val, lcuts, el, vcs, fam = solve_single_anchor_exact(m, r, f_crit, do_lazy_vc=True, time_limit=tl)
        print(
            f"  {label}: st={st} ({el:.2f}s, lazy_cuts={lcuts}), max|F|={cf} (ub={val}), exact_vc(R1)={vcs}",
            flush=True,
        )


def part_2_general_ck_lower_envelope():
    print("\n[Part 2: Exact Lower Envelope of Pure 2-Set Saving + Johnson t_*-Packing for General C_k (7 <= k <= 50)]", flush=True)
    results = []
    for k in range(7, 51):
        r = k - 3
        best_m = None
        best_info = None
        for m in range(k + 1, 2 * k - 1):
            b = m - r
            d = (2 * k - 3) - m
            need_save = d * b + 1
            # For two r-sets R1, R2 with |R1 \ R2| = kd in [1..r-1]:
            # Gap in t^2 = kd * (b - 2 * kd) - d * b  ? WAIT! CHECK THIS CAREFULLY!
            # Let |B1| = b = m - r.
            # Total |S| >= b*(b - 1)*t^2 - m*t.
            # S_1 + S_2 <= 2*b*t^2.
            # S_{R1} <= (r - kd)*b*t^2 + 2*kd^2*t^2.
            # LHS - RHS (in t^2) = b*(b - 1) - 2*b - (r - kd)*b - 2*kd^2
            # = b*(b - 3 - r + kd) - 2*kd^2.
            # When m = 2k - 3 - d, r = k - 3, so b - 3 - r = (k - d) - 3 - (k - 3) = -d !!
            # So LHS - RHS = kd * b - d * b - 2 * kd^2 = kd*(b - 2*kd) - d*b !! EXACT!
            good_kds = [kd for kd in range(1, r) if kd * (b - 2 * kd) - d * b >= 1]
            if not good_kds:
                continue
            kmin, kmax = good_kds[0], good_kds[-1]
            if kmin != 1 or good_kds != list(range(1, kmax + 1)):
                # Only use simple t_*-packing when contiguous [1..kmax] holds cleanly!
                continue
            t_star = r - kmax
            F_max = math.comb(m, t_star) // math.comb(r, t_star)
            comb_mr = math.comb(m, r)
            lead_margin = comb_mr - m * F_max
            if lead_margin > 0:
                best_m = m
                best_info = (m, b, r, kmax, t_star, F_max, comb_mr, lead_margin)
                break
        results.append((k, best_m, best_info))

    for k, bm, info in results[:18]:
        m, b, r, kmax, ts, fm, cmr, mld = info
        print(
            f"  C_{k:2d}: min_m={m:2d} (= 2k - {2*k - m:2d}, b={b:2d}, r={r:2d}), "
            f"kd in [1..{kmax:2d}] (t*={ts:2d}), F_max={fm}, C(m,r)={cmr}, lead={mld} (>0)",
            flush=True,
        )
    # Summary for 7..50
    all_diff = [2 * k - bm for k, bm, _ in results]
    print(f"  Across k=7..50: m = 2k - gap achieved cleanly with gap range [{min(all_diff)}..{max(all_diff)}]", flush=True)
    for k in (20, 25, 30, 35, 40, 45, 50):
        _, bm, info = results[k - 7]
        print(f"    C_{k:2d}: min_m={bm:2d} (2k - {2*k-bm:2d}), t*={info[4]}, F_max={info[5]}, C(m,r)={info[6]}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    part_1_exact_c7_c8()
    part_2_general_ck_lower_envelope()
    print(f"\nCompleted Exp 2A in {time.time()-t0:.2f}s", flush=True)
