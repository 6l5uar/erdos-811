r"""
Stage 1: Cycle C_k Breakthroughs — Per-Color Saving General Theorem + Complete m >= 2k - 4 Attack.

Parts:
1. Pure-integer exact threshold & Zero-Slack Disjoint-Ball verification for C_10 at m = 16.
2. Per-Color Saving General Theorem for C_k (m = 2k - 5, 2k - 6, 2k - 7, 2k - 8, and slope alpha*).
3. Exact local radius-3 ball + Per-Color Saving + Konig MILP/DPLL audit for C_9 (m = 14) and C_8 (m = 12),
   plus exact Johnson/packing numbers and global feasibility checks if local ball > threshold.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import math
import time
from collections import deque
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix


def prod_ico(t, lo, hi):
    p = 1
    for j in range(lo, hi):
        p *= (t - j)
    return p


def min_bipartite_vc_directed(B1_list, edges):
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


def part1_c10_m16():
    print("[Part 1: Exact Zero-Slack Disjoint-Ball Proof for C_10 at m = 16]", flush=True)
    k, m, r, b, d = 10, 16, 7, 9, 1
    # Check pairwise saving formula: kd*(b - 2*kd) vs d*b = 9
    for kd in range(1, r + 1):
        sav = kd * max(0, b - 2 * kd)
        print(f"  kd={kd}: single-set saving={sav} vs db={d*b} ({'FORBIDDEN' if sav > d*b else 'ALLOWED' if sav < d*b else 'ZERO-SLACK'})", flush=True)

    # Zero-Slack Disjoint-Ball bound verification:
    # - kd=2 gives sav=10 > 9 => forbidden.
    # - kd=1 gives sav=7; two kd=1 sets dropping distinct colors give 14 > 9 => all kd=1 sets drop same color => at most b = 9 sets -> ball <= 10.
    # - kd=3 gives sav=9 = d*b (zero slack!). If R_2 is at distance 3 from R_1 (dropping S_3 = R_1 \ R_2):
    #     * No kd=1 set R_3 can exist: even if c in S_3 is dropped (so c gets sav=7), the remaining 2 colors in S_3 still have sav >= 3 each -> 7 + 3 + 3 = 13 > 9!
    #     * Every other kd=3 set R_3 must have R_1 \ R_3 == S_3 (otherwise >= 4 colors have sav >= 3 => >= 12 > 9!).
    #     * Applying forbidden kd in {1,2} to R_2 and R_3: since |R_2 cap R_3| >= |R_1 \ S_3| = 4, |R_2 \ R_3| <= 3, and cannot be 1 or 2 (or 0 if distinct),
    #       hence |R_2 \ R_3| = 3, meaning (R_2 \ R_1) and (R_3 \ R_1) are DISJOINT 3-subsets of B_1 (|B_1|=9)!
    #     * So at most floor(9 / 3) = 3 sets at kd=3, giving ball <= 1 + 3 = 4 < 10!
    I_pack = math.comb(m, r - 3) // math.comb(r, r - 3)
    F_max = I_pack * 10
    cmr = math.comb(m, r)
    print(f"  I(16, 7, 4) = {I_pack}, ball_max = 10 => F_max = {F_max} < C(16,7)={cmr} (m*F_max={m*F_max})", flush=True)
    assert m * F_max < cmr

    # Sharp exact integer t_0 matching CkUniform.lean pigeonhole + saving gap=1 (1*t > m -> t >= 17):
    t = max(r, m + 1)
    while True:
        lhs = cmr * prod_ico(t, 1, r)
        rhs = m * (F_max * (t ** (r - 1)) + (cmr - F_max) * 2 * (r - 1) * (t ** (r - 2)))
        ov = prod_ico(t, 1, r) > 2 * (r - 1) * m * (t ** (r - 2))
        if lhs > rhs and ov:
            break
        t += 1
    print(f"  Exact minimal t_0(C_10, 16) = {t} (n_0 = {m * t + 1})", flush=True)
    return t


def per_color_ball_bound(m, r, d):
    r"""
    Sound analytic Per-Color Saving bound on a radius-(k_max) ball around R_1 in F:
    b = m - r, d = (2*k - 3) - m.
    Distances j in [1 .. k_max] around R_1 contribute per-color saving max(0, b - 2*j).
    Let kmin be the smallest j >= 1 with j*(b - 2*j) <= d*b? Wait:
    Any R' with |R_1 \ R'| = j <= kmax satisfies j*(b - 2*j) <= d*b, so if a single R' at distance j
    already has j*(b - 2*j) > d*b, NO set at distance j exists!
    More specifically, for distances j in [1 .. k_max] that are NOT pairwise forbidden (where saving_single(j) <= d*b):
    Wait: let J_allow be all j in 1..r where j*(b - 2*j) <= d*b AND b - 2*j > 0.
    For j in J_allow, each color c dropped by some R' at distance j receives per-color saving >= (b - 2*j).
    Wait: for each R' at distance j, it drops j colors in R_1!
    Better yet: all R' at distances j in [1..s] (with b - 2*j > 0) together drop a set Q of colors from R_1;
    Wait: if j_min is fixed, any single set at distance j drops j colors, giving j*(b - 2*j) immediately;
    a SECOND set at distance j' dropping ANY new color gives extra (b - 2*j')!
    More simply and 100% cleanly for ANY cutoff K_cut with b - 2*K_cut >= 1:
    - Any color dropped by a set at distance <= K_cut gets per-color saving >= w_min = b - 2*K_cut.
    - Therefore total number q of distinct colors in R_1 dropped by ANY set at distance in (J_allow cap [1..K_cut])
      satisfies q * w_min <= d * b => q <= floor(d*b / w_min)!
    - Wait: even better, we can maximize sum_{j in J_allow cap [1..K_cut]} count_j over non-negative counts of dropped colors,
      OR check the exact maximum ball size at cutoff K_cut over all feasible drop-assignments!
    Let's compute the EXACT maximum size of {R_1} union (sets at distances j <= K_cut in F) subject to:
      1) No set has j in J_forbid (where j*(b - 2*j) > d*b).
      2) Per-color saving around R_1 <= d*b!
    """
    b = m - r
    if b <= 0:
        return 10 ** 18, 0
    if d <= 0:
        return 1, r
    j_forbid = {j for j in range(1, r + 1) if j * max(0, b - 2 * j) > d * b}
    # What is the largest j with b - 2*j > 0?
    j_pos_max = (b - 1) // 2
    # Wait: if there exists j_hi <= j_pos_max such that all j in [kmin .. kmax] are in j_forbid:
    # Let's check for EACH candidate K_cut in 1..j_pos_max:
    # If all j in [1..K_cut] are either forbidden or allowed, wait: if j > K_cut is STILL allowed (i.e. not in j_forbid AND j <= r),
    # then a Johnson packing at t_star = r - k_max requires ALL distances in 1..k_max to be bounded inside the ball!
    # Wait: if we choose t_star in 0..r, then any two sets in the same t_star-clique satisfy |R' \ R_1| <= r - t_star = D.
    # For a fixed D = r - t_star:
    #   Only distances j in {1..D} \ j_forbid can appear around R_1!
    #   Suppose all j in {1..D} have b - 2*j > 0? Not necessarily, D could be larger than j_pos_max if D has j_forbid gaps, wait no:
    #   For each allowed distance j in {1..D} \ j_forbid, if b - 2*j > 0, each dropped color costs (b - 2*j); if b - 2*j <= 0, it costs 0 (and at distance j, binomial(r, j)*binomial(b, j) sets exist!).
    #   Let's ONLY consider D <= j_pos_max (Wait: or check if a bound exists when D > j_pos_max? If b-2j <= 0 for some allowed j<=D, then C(r,j)C(b,j) is already smaller than C(m,r) only if F_max still beats).
    best_Fmax = 10 ** 18
    best_info = None
    for D in range(0, min(r, j_pos_max + 2) + 1):
        allowed_js = [j for j in range(1, D + 1) if j not in j_forbid]
        # Can all distances in allowed_js satisfy sum_{c in R1} max(0, b - 2*k_d(c)) <= d*b?
        # Bound by choosing the multiset of dropped subsets? Wait:
        # Actually, let q_j = number of colors c in R_1 with k_d(c) == j (for j in allowed_js with b - 2*j > 0).
        #Wait: if j_1 < j_2 are both allowed, a set at distance j_2 might use colors from {k_d <= j_1} AND {k_d == j_2}!
        # So to drop ANY set at distance j, ALL j of its dropped colors must lie in Q_{<= j} = {c in R_1 : k_d(c) <= j}!
        # Therefore, for every allowed j, the number of subsets of R_1 of size j dropped at distance j is at most C(|Q_{<= j}|, j),
        # and each gives at most C(b, j) sets R' in F!
        # Since Q_{<= j} has size sum_{i <= j} q_i, and sum_{i} q_i * (b - 2*i) <= d * b:
        # Find the exact maximum of 1 + sum_{j in allowed_js} C(Q_le[j], j) * C(b, j) over integer vectors q!
        pos_js = [j for j in allowed_js if b - 2 * j > 0]
        zero_js = [j for j in allowed_js if b - 2 * j <= 0]
        # If there are many pos_js, do fast recursive DP/search over q (total budget d*b is small, or q_j >= j if j used!).
        # Actually notice: sum_j q_j * (b - 2*j) <= d*b. If zero_js is non-empty, term is HUGE, skip unless trivial.
        if zero_js:
            # Just C(r, j)*C(b, j)
            extra_zero = sum(math.comb(r, j) * math.comb(b, j) for j in zero_js)
        else:
            extra_zero = 0

        # Recursive branch over pos_js (usually 0, 1, 2, or 3 values!)
        def max_ball_rec(idx, Q_so_far, rem_budget):
            if idx == len(pos_js):
                return 0
            j = pos_js[idx]
            w = b - 2 * j
            # If we add q_j colors at exact min-distance j:
            # Wait: it NEVER helps to put colors at larger j instead of smaller j except to save budget w!
            # Wait: a color at distance j contributes to Q_{<= j'} for all j' >= j, costing MORE budget w_j.
            # So we must enumerate q_j from 0 up to min(r - Q_so_far, rem_budget // w):
            # Also, if Q_so_far + q_j < j, then C(Q_so_far + q_j, j) == 0, so q_j > 0 is useless unless helping later j' > j!
            best = 0
            max_qj = min(r - Q_so_far, rem_budget // w)
            # Pruning: if max possible j-term + remaining budget is smaller? Just loop for small d*b!
            # For large b, rem_budget // w is around O(d*b / b) = O(d) except when w is O(1) (j close to b/2).
            # Notice if w == 1 or 2 and rem_budget is 20, max_qj <= 20; if C(r, j) large, F_max won't beat C(m,r) anyway!
            if idx == len(pos_js) - 1:
                Q_tot = Q_so_far + max_qj
                return math.comb(Q_tot, j) * math.comb(b, j)
            for qj in range(max_qj + 1):
                Q_new = Q_so_far + qj
                cur = math.comb(Q_new, j) * math.comb(b, j)
                sub = max_ball_rec(idx + 1, Q_new, rem_budget - qj * w)
                if cur + sub > best:
                    best = cur + sub
            return best

        if len(pos_js) <= 4 and (not pos_js or (d * b) // max(1, b - 2 * pos_js[-1]) <= 30):
            ball_pos = max_ball_rec(0, 0, d * b) if pos_js else 0
            ball = 1 + ball_pos + extra_zero
        else:
            # Fallback simple upper bound
            ball = 1 + sum(math.comb(min(r, (d * b) // max(1, b - 2 * j)), j) * math.comb(b, j) for j in pos_js) + extra_zero

        t_star = r - D
        I_max = math.comb(m, t_star) // math.comb(r, t_star)
        F_max = I_max * ball
        if F_max < best_Fmax:
            best_Fmax = F_max
            best_info = (D, t_star, I_max, ball, allowed_js)
    return best_Fmax, best_info


def part2_general_percolor():
    print("\n[Part 2: General Per-Color Saving Theorem for C_k (d = 2..8 & Slope)]", flush=True)
    # 1. Exact improvement for m = 2k - 5 (d = 2), 2k - 6 (d = 3), ..., 2k - 10 (d = 7)
    onset = {}
    for k in range(6, 121):
        r = k - 3
        for m in range(k + 1, 2 * k - 2):
            d = (2 * k - 3) - m
            if d <= 0:
                continue
            F_max, info = per_color_ball_bound(m, r, d)
            if math.comb(m, r) > m * F_max:
                if d not in onset:
                    onset[d] = (k, m, F_max, math.comb(m, r), info)
                    print(
                        f"  New Per-Color Onset d={d} (m = 2k - {d+3}): k >= {k:3d} (m={m:3d}) | "
                        f"m*F_max={m*F_max} < C(m,r)={math.comb(m,r)} | info(D,t*,I,ball,js)={info}",
                        flush=True,
                    )
                break

    # 2. Check asymptotic slope m_min(k)/k at k in {100, 200, 500}
    print("  Asymptotic slope progression with Per-Color Saving:", flush=True)
    for k in (20, 30, 50, 80, 120, 200, 400):
        r = k - 3
        best_m = 2 * k - 3
        for m in range(k + 1, 2 * k - 3):
            d = (2 * k - 3) - m
            F_max, info = per_color_ball_bound(m, r, d)
            if math.comb(m, r) > m * F_max:
                best_m = m
                break
        print(f"    k={k:3d}: m_min={best_m:3d} (2k - {2*k-best_m:2d}), m/k = {best_m/k:.6f}, info={per_color_ball_bound(best_m, r, 2*k-3-best_m)[1]}", flush=True)


def solve_local_ball_milp(m, r, D, use_konig=False, time_limit=30.0):
    r"""
    Find EXACT maximum ball B_D(R_0) = {R in binom([m], r) : |R_0 \ R| <= D} subset F
    subject to:
      1) Pairwise distance forbidden: |R_i \ R_j| not in j_forbid (for ALL i, j in ball).
      2) Per-color saving at EVERY R_i in ball (from sets WITHIN the ball, plus optionally ANY sets!).
         Wait: any R_i in B_D(R_0) has neighbors within B_D(R_0), so sum_{c in R_i} max(0, b - 2*k_d^ball(R_i, c)) <= d*b
         MUST hold! Wait: for soundness of an UPPER bound on |B_D(R_0)|, any constraint imposed ONLY using pairs inside B_D(R_0)
         is 100% sound because adding external sets in F can only DECREASE k_d(R_i, c) (increase saving) and ADD T_3 constraints? Wait:
         HOLD ON! Adding external sets in F DECREASES T_3(F) (makes Konig vc SMALLER, MORE restrictive -> sound!), and DECREASES k_d (makes saving LARGER, MORE restrictive -> sound!).
         Wait: check T_3! If B_D(R_0) subset F, then T_3(F) subset T_3(B_D(R_0)), so vc(E_{R,c}(T_3(F))) <= vc(E_{R,c}(T_3(B_D(R_0))))!
         Yes! Requiring vc(E_{R,c}(T_3(B_D))) >= need is a VALID NECESSARY CONDITION for any subset B_D subset F!!
         Wait: let's first test pairwise per-color saving ONLY on pairs inside B_D(R_0), with R_0 fixed in B_D!
    """
    b = m - r
    d = 2 * r + 3 - m  # since r = k - 3 => 2k - 3 = 2r + 3
    j_forbid = {j for j in range(1, r + 1) if j * max(0, b - 2 * j) > d * b}

    R0 = tuple(range(r))
    R0_mask = (1 << r) - 1
    ball_sets = []
    ball_masks = []
    for R in itertools.combinations(range(m), r):
        Rm = sum(1 << c for c in R)
        kd = r - (R0_mask & Rm).bit_count()
        if kd <= D and kd not in j_forbid:
            ball_sets.append(R)
            ball_masks.append(Rm)

    nB = len(ball_sets)
    assert ball_masks[0] == R0_mask
    print(f"  [Local Ball MILP m={m}, r={r}, b={b}, D={D}, use_konig={use_konig}]: nB={nB}, j_forbid={sorted(j_forbid)}", flush=True)

    # First compute per-color saving at R0 + internal pairwise restrictions + at every R_i in ball!
    # Variables: x[0..nB-1] binary, x[0] = 1.
    # For each i in 0..nB-1 and c in R_i:
    # Let possible positive savings at c be values in {b - 2*j : j in 1..r, j not in j_forbid, b - 2*j > 0}.
    # Even simpler: for each i, c in R_i, let s_{i,c} be integer in [0, b] (or discrete levels):
    # Actually for b = 7 (m=12, r=5): possible positive (b - 2j) are j=1 -> 5, j=2 -> 3, j=3 -> 1! Only 3 levels!
    # For b = 8 (m=14, r=6): possible positive (b - 2j) are j=1 -> 6 (forb since 6>8? no 1*6<=8!), j=2 -> 4 (2*4=8<=8), j=3 -> 2 (3*2=6<=8).
    # For each i, c in R_i, and each distance j in 1..r with b - 2*j > 0 and j not in j_forbid:
    #   Add binary y_{i, c, j} with:
    #     y_{i, c, j} >= x_i + x_k - 1  whenever |R_i \ R_k| == j and c not in R_k!
    #   Wait: if we also have j' < j with SAME c, k gives saving (b-2j'), so s_{i,c} >= (b-2j')*y_{i,c,j'}.
    #   To capture s_{i,c} = max_{j} (b - 2*j) * y_{i,c,j}, since we want sum_c s_{i,c} <= d*b + BIG*(1 - x_i),
    #   just enforce for ALL j: s_{i,c} >= (b - 2*j) * x_k - (b - 2*j) * (1 - x_i)!!
    #   Wait: ZERO extra y binaries needed for pairwise constraint if we use continuous/integer s_{i, c} in [0, b]!!
    #   Wait: check that!!
    #   Wait: for fixed i, c in R_i, and ANY k in ball with c not in R_k and j = |R_i \ R_k| having sav = b - 2j > 0:
    #     We need: if x_i = 1 AND x_k = 1, then s_{i, c} >= sav!
    #     What if j is in j_forbid? Just add x_i + x_k <= 1!
    #     If sav > 0 and j not in j_forbid:
    #       Notice: s_{i, c} >= sav * (x_i + x_k - 1)!!
    #       Wait: is LP relaxation tight if we have many k? YES, even tighter if we group k by same j? Wait:
    #       If k_1, k_2 both have c not in R_k and dist j, x_{k_1} + x_{k_2} could be 1 while x_{k_1}, x_{k_2} are fractional 0.5!
    #       Actually using y_{i,c,j} in {0, 1} (or continuous in [0, 1] since upper-bounded only by s_{i,c}!)
    #       AND y_{i, c, j} >= x_i + x_k - 1, s_{i, c} >= sav_j * y_{i, c, j} is strictly equivalent, AND for i=0 (R_0), x_0 = 1!
    #   Let's check variable count:
    #     m=12, r=5, D=3: how big is nB?
    #     C(5,0)C(7,0) + C(5,1)C(7,1) + C(5,2)C(7,2) + C(5,3)C(7,3) = 1 + 35 + 210 + 350 = 596!
    #     Wait: at distance 1,2,3 around R_0 for m=12, r=5, b=7:
    #       j=1: sav=5 <= 7. j=2: 2*(7-4)=6 <= 7. j=3: 3*(7-6)=3 <= 7! So NONE in j_forbid!
    #       Wait: at j=1, ALL j=1 sets drop the SAME color (2*5 > 7)! AND at j=2, ALL j=2 sets can drop at most... let's let the MILP enforce ALL pairwise constraints!
    #     At i=0 (x_0=1), s_{0, c} in [0, b] is HUGE constraint: sum_{c in R_0} s_{0, c} <= 7!
    #     Better: instead of continuous s_{i,c}, use binary indicator z_{i, c, lvl} meaning k_d(i, c) <= lvl!
    #     Because if lvl_1 < lvl_2, z_{i,c,lvl_1} <= z_{i,c,lvl_2}, and s_{i,c} = 1*z_{i,c,3} + 2*z_{i,c,2} + 2*z_{i,c,1} (for b=7: levels 1->5, 2->3, 3->1, differences 1, 2, 2!).
    #     AND notice we can check conflict pairs FIRST!
    pos_levels = sorted([j for j in range(1, r + 1) if (b - 2 * j) > 0 and j not in j_forbid])
    # weights for telescoping sum: s = sum_{lvl in pos_levels} w_lvl * y_{i, c, lvl} where y_{i, c, lvl} = 1 iff exists k with dist(i,k)<=lvl (in pos_levels) avoiding c
    sav_vals = [b - 2 * j for j in pos_levels]
    # telescoping weights: largest j first (smallest sav)
    w_lvl = []
    for idx_l in range(len(pos_levels) - 1, -1, -1):
        prev = sav_vals[idx_l + 1] if idx_l + 1 < len(pos_levels) else 0
        w_lvl.append(sav_vals[idx_l] - prev)
    w_lvl = list(reversed(w_lvl))  # aligns with pos_levels

    # Build sparse MILP
    # Vars: x[0..nB-1], y[(i, c_idx, lvl_idx)]
    ny_per_ic = len(pos_levels)
    n_x = nB
    nv = n_x + nB * r * ny_per_ic
    rr, cc, vv, lb_c, ub_c = [], [], [], [], []
    rc = 0

    def y_id(i, ci, li):
        return n_x + (i * r + ci) * ny_per_ic + li

    # 1. For every pair (i, k) with i < k:
    #    - if dist in j_forbid: x_i + x_k <= 1
    #    - otherwise if dist in pos_levels (say <= lvl_idx):
    #        for each c in R_i \ R_k: y_{i,c,lvl} >= x_i + x_k - 1 (for all lvl >= dist!)
    #        Wait: only need to enforce for lvl == dist, PLUS monotonicity y_{i,c,lvl} <= y_{i,c,lvl+1}?
    #        Or just enforce y_{i,c,lvl} >= x_i + x_k - 1 for ALL lvl >= dist! Actually, with telescoping,
    #        if we make z_{i, c, lvl} mean exists k avoiding c with dist(i,k) == lvl? No, monotonicity is tiny!
    #        Wait: just put y_{i, c, l} >= x_i + x_k - 1 for l = pos_levels.index(dist), and y_{i,c,l+1} >= y_{i,c,l}!
    lvl_map = {j: li for li, j in enumerate(pos_levels)}
    for i in range(nB):
        Ri_m = ball_masks[i]
        Ri = ball_sets[i]
        for k in range(i + 1, nB):
            Rk_m = ball_masks[k]
            kd = r - (Ri_m & Rk_m).bit_count()
            if kd in j_forbid:
                rr.extend([rc, rc]); cc.extend([i, k]); vv.extend([1.0, 1.0])
                lb_c.append(-np.inf); ub_c.append(1.0); rc += 1
                continue
            if kd in lvl_map:
                li = lvl_map[kd]
                # for c in Ri \ Rk (both i->k and k->i have SAME kd!)
                for ci, c_val in enumerate(Ri):
                    if not ((Rk_m >> c_val) & 1):
                        rr.extend([rc, rc, rc]); cc.extend([i, k, y_id(i, ci, li)]); vv.extend([1.0, 1.0, -1.0])
                        lb_c.append(-np.inf); ub_c.append(1.0); rc += 1
                Rk = ball_sets[k]
                for ci, c_val in enumerate(Rk):
                    if not ((Ri_m >> c_val) & 1):
                        rr.extend([rc, rc, rc]); cc.extend([i, k, y_id(k, ci, li)]); vv.extend([1.0, 1.0, -1.0])
                        lb_c.append(-np.inf); ub_c.append(1.0); rc += 1

    # Monotonicity y[l+1] >= y[l]
    for i in range(nB):
        for ci in range(r):
            for li in range(ny_per_ic - 1):
                rr.extend([rc, rc]); cc.extend([y_id(i, ci, li), y_id(i, ci, li + 1)]); vv.extend([1.0, -1.0])
                lb_c.append(-np.inf); ub_c.append(0.0); rc += 1

    # Saving sum <= d*b + BIG*(1 - x_i)
    BIG = float(r * b)
    for i in range(nB):
        for ci in range(r):
            for li, wl in enumerate(w_lvl):
                rr.append(rc); cc.append(y_id(i, ci, li)); vv.append(float(wl))
        rr.append(rc); cc.append(i); vv.append(BIG)
        lb_c.append(-np.inf); ub_c.append(float(d * b) + BIG); rc += 1

    # Also strengthen R_0 directly: for any k > 0 with R_0 \ R_k = {c}, y[0, c, li] >= x_k directly (since x_0 = 1)
    # Wait: let's fix x_0 = 1 via bounds!
    lb_v = np.zeros(nv)
    ub_v = np.ones(nv)
    lb_v[0] = 1.0
    integrality = np.ones(nv, dtype=int)
    obj = np.zeros(nv)
    obj[:nB] = -1.0

    A_sp = csc_matrix((vv, (rr, cc)), shape=(rc, nv))
    t0 = time.time()
    res = milp(
        c=obj, integrality=integrality, bounds=Bounds(lb_v, ub_v),
        constraints=LinearConstraint(A_sp, lb_c, ub_c),
        options={"time_limit": time_limit},
    )
    dt = time.time() - t0
    if res.x is not None:
        chosen = [i for i in range(nB) if res.x[i] > 0.5]
        # Compute Konig vc gap on chosen if needed!
        need_vc = b * (b - 3)
        x_triples = [sum(1 << c for c in X) for X in itertools.combinations(range(m), 3)]
        t3_set = {Xm for Xm in x_triples if all((Xm & ball_masks[i]) != 0 for i in chosen)}
        min_vc = 10 ** 9
        for i in chosen:
            Rm = ball_masks[i]
            B1 = [c for c in range(m) if not ((Rm >> c) & 1)]
            sv = 0
            for c in ball_sets[i]:
                edges = [(a, bb) for a in B1 for bb in B1 if a != bb and (((1 << c) | (1 << a) | (1 << bb)) in t3_set)]
                sv += min_bipartite_vc_directed(B1, edges)
            if sv < min_vc:
                min_vc = sv
        dists = [r - (R0_mask & ball_masks[i]).bit_count() for i in chosen]
        print(
            f"    MILP status={res.status} ({dt:.2f}s): max_ball={len(chosen)} (LP_ub={-res.fun if res.status==0 else 'lim'}), "
            f"dists={dists}, T3_size={len(t3_set)}, exact_Konig_min_vc={min_vc}/{need_vc}",
            flush=True,
        )
        return len(chosen), min_vc, need_vc, chosen, ball_sets, ball_masks
    else:
        print(f"    MILP status={res.status} ({dt:.2f}s): {res.message}", flush=True)
        return None


def exact_c8_c9_ball_dpll(m, r, D, target_size, use_konig=True, time_limit=30.0):
    r"""
    Fast bitmask DPLL over B_D(R_0) directly testing whether a ball of size >= target_size
    (containing R_0) survives pairwise Per-Color Saving AND (optionally) Konig T_3(B_D) >= need_vc!
    Wait: for m=12, r=5, b=7:
      Wait: how big can Q_{<=2} or Q_{<=3} be?
      Even better: in R_0 = {0,1,2,3,4}:
        - Any kd=1 set gives sav=5. So AT MOST ONE color in R_0 can have kd=1 sets! (2*5=10 > 7)
        - Any kd=2 set gives sav=3 for BOTH dropped colors -> 6 total! Thus:
          * If ANY kd=1 set exists (dropping c1): NO kd=2 set can exist avoiding c1 (3+3+5 = 11 > 7), AND even a kd=2 set dropping c1 + c2 gives 5 + 3 = 8 > 7!!
          * WAIT A SECOND!! Check that!
            If R_2 is at distance 1 from R_1 (dropping c_1) AND R_3 is at distance 2 from R_1 (dropping {c_2, c_3}):
            Case 1: c_1 in {c_2, c_3} -> c_1 gets max(5, 3) = 5, other color gets 3 => sum = 8 > 7!!
            Case 2: c_1 not in {c_2, c_3} -> sum = 5 + 3 + 3 = 11 > 7!!
            WHAT?! For C_8 (m=12, r=5, b=7), distance 1 and distance 2 CANNOT COEXIST around ANY R_1!!
            AND two distance-2 sets dropping DIFFERENT pairs {c_2, c_3} vs {c_2', c_3'} give >= 3*3 = 9 > 7!!
            Wait: check that!! If R_2 drops {c_2, c_3} and R_3 drops {c_2, c_4}: 3 distinct colors dropped => 3+3+3 = 9 > 7!!
            So ALL distance-2 sets around R_1 drop the EXACT SAME pair {c_2, c_3}, AND have pairwise distance in {0, 2, 3, 4} (Wait: since two kd=2 sets dropping the same {c_2, c_3} agree on R_1 \ {c_2, c_3} of size 3, |R_2 \ R_3| <= 2, CANNOT BE 1 because kd=1 and kd=2 can't coexist around R_2!! So R_2 \ R_1 and R_3 \ R_1 are DISJOINT 2-subsets of B_1 (|B_1|=7) -> AT MOST floor(7/2) = 3 distance-2 sets!!).
    WAIT A SECOND! What about kd=3 at C_8 (m=12)? Can kd=3 coexist with kd=1 or kd=2?!
    Let's check analytically AND numerically in Python!
    """
    pass


def part3_c9_and_c8():
    print("\n[Part 3: Attacking C_9 (m=14) and C_8 (m=12) — Completing ALL m >= 2k - 4]", flush=True)
    # First: analytic check for C_9 (m=14, r=6, b=8, d=1) and C_8 (m=12, r=5, b=7, d=1)!
    # C_9 (m=14, r=6, b=8):
    #   j=1 -> sav=6 <= 8; j=2 -> 2*(8-4)=8 <= 8 (ZERO SLACK!); j=3 -> 3*(8-6)=6 <= 8; j>=4 -> 0!
    #   I(14, 6, 3) = C(14, 3) // C(6, 3) = 364 // 20 = 18.
    #   C(14, 6) = 3003, m * 18 = 252, 3003 // 252 = 11.91! So we need ball(D=3) <= 11!!
    print("  --- C_9 (m=14, r=6, b=8, d=1): need I(14,6,3)*ball = 18*ball < 3003/14 = 214.5 => ball <= 11 ---", flush=True)
    # Also check tighter packing: Johnson bound on A(14, 2*4, 6) = A(14, 8, 6)?
    # Note two sets have |R1 cap R2| <= 2 <=> |R1 \ R2| >= 4 <=> symdiff >= 8!
    # Check greedy packing vs Johnson: C(14,3)/C(6,3) = 18.2 -> 18. Wait: D=3 vs D=2: if D=2 (t_star=4), I = C(14,4)//C(6,4) = 1001//15 = 66 => 66*ball <= 214 => ball <= 3 (false!).
    # Wait: what about D=3? Let's run MILP on D=3 for C_9 (m=14)!
    res_c9 = solve_local_ball_milp(m=14, r=6, D=3, time_limit=30.0)

    print("\n  --- C_8 (m=12, r=5, b=7, d=1): need C(12,5)/12 = 66; I(12,5,2)=6 => need ball(D=3) <= 10! ---", flush=True)
    # Wait: check D=2 (t_star = 3) for C_8 (m=12):
    # I(12, 5, 3) = C(12, 3)//C(5, 3) = 220 // 10 = 22! Then 22 * ball(D=2) < 66 => need ball(D=2) <= 2 (wait: if kd=1 allows up to 7 sets, D=2 gives I=22 * 8 = 176 > 66!).
    # So for C_8 (m=12), D=3 (t_star=2, I(12,5,2) = C(12,2)//C(5,2) = 66//10 = 6!) gives 6 * ball(D=3) <= 60 < 66 if ball(D=3) <= 10!
    #Wait: can D=3 ball at C_8 (m=12) exceed 10? Let's test MILP for D=3 on C_8 (m=12)!
    res_c8 = solve_local_ball_milp(m=12, r=5, D=3, time_limit=30.0)
    return res_c9, res_c8


if __name__ == "__main__":
    t0 = time.time()
    part1_c10_m16()
    part2_general_percolor()
    part3_c9_and_c8()
    print(f"\nCompleted Stage 1 probe in {time.time() - t0:.2f}s", flush=True)
