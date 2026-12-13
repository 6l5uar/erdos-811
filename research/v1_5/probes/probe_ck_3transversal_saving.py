r"""
Wave 1 Prong 2: C_k Breakthrough Beyond m = 2k - 2 via Johnson Packing & 3-Transversal Vertex-Cover Saving.

Part A: Pure-integer audit for C_k at m = 2k - 3 (ALL 7 <= k <= 50) using Johnson t_*-packing + 2-set saving.
Part B: Exact 3-transversal vertex-cover saving audit for C_7 (m = 10, 9, 8) and C_8 (m = 13, 12, 11),
        plus exact tau in {1, 2, 3} MILP/B&B upper bounds on max surviving |F|.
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


def prod_Ico(t, lo, hi):
    p = 1
    for j in range(lo, hi):
        p *= (t - j)
    return p


def part_a_general_2k_sub_3():
    print("[Part A: General C_k at m = 2k - 3 Pure-Integer Proof (7 <= k <= 50)]", flush=True)
    # Wait: for m = 2k - 3 and r = k - 3, take t_* = ceil((k - 5) / 2) = (k - 4) // 2.
    # Careful! Two r-sets R1, R2 with |R1 cap R2| >= t_* have:
    #   kd = r - |R1 cap R2| <= (k - 3) - (k - 4)//2 = ceil((k - 2) / 2) = (k - 1)//2.
    # For odd k (k = 2s + 1), kd <= s, so 2*kd <= k - 1 => kd*(k - 2*kd) >= kd >= 1!
    # Wait: what about EVEN k (k = 2s)? If t_* = (k - 4)//2 = s - 2, then r = 2s - 3, max kd = s - 1, 2*kd = k - 2 => kd*(k - 2*kd) >= 2*(s-1) >= 1!
    # Double check: when k = 2s: t_* = s - 2 = (k - 4)//2; r - t_* = s - 1; k - 2*(s - 1) = 2 > 0!
    # Wait: what is the saving inequality?
    # Let B1 = [m] \ R1, |B1| = m - r = (2k - 3) - (k - 3) = k!
    # Two disjoint sets of vertices from R1, R2 with |R1 \ R2| = kd:
    #   (4 - kd)? No! General C_k has (r - kd)*|B1|*t^2 + 2*kd^2*t^2 for S_R + (2*kd^2?)?
    # WAIT! Be exact on the general 2-set saving for C_k (k >= 7)!
    # Let S be good-on-B1 2-edge subwalks (u -> x1 -> x2) on B1 (colors distinct in B1):
    #   |B1| = k.
    #   S_1 = {c(x2, v) = a}, |S_1| <= k * t^2
    #   S_2 = {c(x2, v) = b}, |S_2| <= k * t^2
    #   S_{R1} = {c(x2, v) in R1}:
    #     split c(x2, v) in (R1 cap R2) -> at most (r - kd) * k * t^2  (since c(u,x1) in B1 has k choices, c(x2,v) in R1 cap R2 has r-kd choices!)
    #     and c(x2, v) in D12 = R1 \ R2: if c(u,x1) in B2, c(x1,x2) in B2, AND c(x2,v) in B2 (which holds since D12 subset B2!), we get a rainbow 3-path in B2 -> IMPOSSIBLE if |pathsUVR(..., R2)| > 2*(r-1)*r!*t^(r-2)!
    #     Wait: if NOT all three in B2, since c(x2, v) in D12 subset B2, at least one of c(u,x1) or c(x1,x2) must be in D21!
    #     Number of (x1, x2) with c(x2,v) in D12 and (c(u,x1) in D21 or c(x1,x2) in D21) <= 2 * kd * kd * t^2!
    #   Total: |S| <= (2*k + (r - kd)*k + 2*kd^2) * t^2!
    #   Whereas |S| >= |B1|*(|B1| - 1)*t^2 - m*t = k*(k - 1)*t^2 - m*t!
    #   Note 2*k + r*k = (2 + r)*k = (k - 1)*k !!
    #   So coefficient gap in t^2 is EXACTLY:
    #     [k*(k - 1)] - [2*k + (r - kd)*k + 2*kd^2] = kd * (k - 2*kd) !!
    # PURE GOLD! Exact identity: gap = kd * (k - 2*kd)!

    rows = []
    for k in range(7, 51):
        r = k - 3
        m = 2 * k - 3
        t_star = (k - 4) // 2  # ceil((k - 5) / 2)
        max_kd = r - t_star
        assert 1 <= max_kd
        min_save = min(kd * (k - 2 * kd) for kd in range(1, max_kd + 1))
        assert min_save >= 1, f"Saving failed for k={k}: {min_save}"
        # Johnson t_*-packing upper bound:
        F_max = math.comb(m, t_star) // math.comb(r, t_star)
        # Verify pigeonhole: binom(m, r) * 2*(r-1) * t^(r-2) + ... wait!
        # Lower bound on sum_{R} |pathsUVR(..., R)| / (n * m * t) >= comb(m, r) * r! / m * prod_{j=1}^{r-1} (t - j)
        # Actually from total rainbow r-paths >= n * prod_{j=0}^{r-1} (m-j)(t-j)
        # Divided by n * m * t: sum_R |pathsUVR(u,v,R)| >= comb(m, r) * (r! / m) * ... wait no:
        # prod_{j=0}^{r-1}(m-j) = comb(m, r) * r!, and dividing by m leaves comb(m-1, r-1) * (r-1)! * r / ... wait:
        # Just check exact integer pigeonhole condition WITHOUT losing anything:
        # Need sum_R > F_max * (r! * t^(r-1)) + (comb(m, r) - F_max) * (2*(r-1)*r!*t^(r-2))?
        # Wait: even stronger! Actually in C_7 (m=11), heavy is > 2*(r-1)*r!*t^(r-2), and total paths / (n*m*t) = comb(m, r) * (r! / m) * t * prod_{j=1}^{r-1}(t - j) ... wait no, t cancels with n*m*t!
        # Specifically: LB(u, v) = comb(m, r) * r! / m * prod_{j=1}^{r-1} (t - j)
        # Wait: F_max * r! * t^(r-1) + (comb(m, r) - F_max) * 2*(r-1)*r!*t^(r-2) < comb(m, r) * (r!/m) * prod_{j=1}^{r-1}(t-j) * t ??? NO, look at CkUniform lines 1136/1149:
        # Total LB = n * (comb(m,r) * r!) * t * prod_{j=1}^{r-1}(t-j).
        # Divide by n * m * t: sum_{R} |pathsUVR(u,v,R)| >= (comb(m, r) * r! / m) * prod_{j=1}^{r-1}(t - j).
        # Wait: we multiplied by m to keep integers:
        # LHS_int(t) = comb(m, r) * prod_{j=1}^{r-1}(t - j)
        # RHS_int(t) = m * (F_max * t^(r - 1) + (comb(m, r) - F_max) * 2 * (r - 1) * t^(r - 2))
        #WAIT! Compare t^(r-1) coeff: LHS has comb(m, r), RHS has m * F_max!
        # Wait: does comb(m, r) > m * F_max ??
        comb_mr = math.comb(m, r)
        margin_lead = comb_mr - m * F_max
        t0 = None
        if margin_lead > 0 and k <= 25:
            # Find smallest t where BOTH:
            # 1) LHS_int(t) > RHS_int(t)
            # 2) min_save * t > m (for saving contradiction: min_save * t^2 > m * t)
            t = max(r, m // min_save + 1)
            while True:
                lhs = comb_mr * prod_Ico(t, 1, r)
                rhs = m * (F_max * (t ** (r - 1)) + (comb_mr - F_max) * 2 * (r - 1) * (t ** (r - 2)))
                if lhs > rhs and min_save * t > m:
                    t0 = t
                    break
                t += 1
        rows.append((k, m, r, t_star, max_kd, min_save, comb_mr, F_max, margin_lead, t0))

    print("  Sample k=7..16 + summary up to k=50:", flush=True)
    all_lead_pos = all(row[8] > 0 for row in rows)
    for k, m, r, ts, mkd, ms, cmr, fm, mld, t0 in rows[:12]:
        print(
            f"    C_{k:2d} (m={m:2d}, r={r:2d}, t*={ts:2d}, max_kd={mkd:2d}): "
            f"min_save={ms:2d}, C(m,r)={cmr}, F_max={fm}, lead_margin={mld} (>0={mld>0}), t0={t0}",
            flush=True,
        )
    print(f"  ALL k in 7..50 have min_save >= 1 and C(m, r) - m*F_max > 0: {all_lead_pos}", flush=True)
    min_ratio = min(row[6] / (row[1] * row[7]) for row in rows)
    print(f"  Minimum ratio C(m,r)/(m*F_max) over k=7..50: {min_ratio:.4f}", flush=True)


def min_bipartite_vertex_cover_directed(B1_list, edges):
    """Exact minimum |A| + |B| (or vertex cover of bipartite graph with edges (a,b)) via Hopcroft-Karp / backtracking/MILP."""
    if not edges:
        return 0
    # Wait: E_{R1, c} = {(a, b) in B1^2 : a != b, {c, a, b} in T3}.
    # Wait: since {c, a, b} is UNORDERED, (a, b) in E iff (b, a) in E!
    # Wait: in (a, b) in B1^2 (directed pair x1->x2), a = c(u, x1), b = c(x1, x2), we forbid BOTH (a, b) and (b, a) when {c, a, b} in T3!
    #Wait check! For a bipartite cover (A subset left B1, B subset right B1), covering every (a, b) in E means
    # EVERY (a, b) in E satisfies a in A OR b in B!
    # Size of bad pairs covered is |A|*t^2 + |B|*t^2 = (|A| + |B|)*t^2!
    # By Konig's theorem, min(|A| + |B|) = maximum matching size in the bipartite graph!
    # Let's compute exact max matching in bipartite graph (left = B1_list, right = B1_list)!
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


def eval_family_vc(m, r, fam_masks, all_triples_masks):
    r"""Check if every R1 in fam fails contradiction, i.e., EVERY R1 has sum vc(E_{R1,c}) >= |B1|*(|B1|-3).
    Note: for |B1| = m - r, S_1, S_2, and S_{R1\cap...} need exact vc:
    Wait! Re-verify exact bound with 3-transversals:
      Good pairs in B1^2 satisfy a != b, and {a, b, d} not rainbow-avoided, meaning d != a, d != b, AND for each c in R1:
      Wait: if d = c(x2, v) = c in R1, and {c, a, b} is NOT in T3(F), then there EXISTS R2 in F disjoint from {c, a, b}!
      Then (a, b, c) are ALL disjoint from R2, giving a rainbow 3-path in B2 = [m] \ R2, contradiction!
      Therefore, EVERY surviving (x1, x2) in S with c(x2, v) = c in R1 MUST have {c, a, b} in T3(F)!
      For fixed c in R1, covering E_{R1, c} = {(a, b) in B1^2 : a != b, {c, a, b} in T3} by A_c x B1 union B1 x B_c
      bounds #{(x1, x2) in S : c(x2, v) = c} <= vc(E_{R1, c}) * t^2!
      Summing over c in R1 plus S_1 (|B1| t^2) plus S_2 (|B1| t^2):
      Total |S| <= (2*|B1| + sum_{c in R1} vc(E_{R1, c})) * t^2!
      Comparing with |S| >= |B1|*(|B1| - 1)*t^2 - m*t:
      Gap in t^2 = |B1|*(|B1| - 3) - sum_{c in R1} vc(E_{R1, c})!
    """
    b_len = m - r
    need = b_len * (b_len - 3)
    # Find T3(F): all 3-subsets X hitting every R in fam_masks
    t3 = [X for X in all_triples_masks if all((X & Rm) != 0 for Rm in fam_masks)]
    if not t3:
        return True, 0, need  # contradiction!
    t3_set = set(t3)
    min_sum_vc = 10 ** 9
    for Rm in fam_masks:
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        R1 = [i for i in range(m) if ((Rm >> i) & 1)]
        sv = 0
        for c in R1:
            edges = []
            for a in B1:
                for b in B1:
                    if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set):
                        edges.append((a, b))
            sv += min_bipartite_vertex_cover_directed(B1, edges)
        if sv < min_sum_vc:
            min_sum_vc = sv
        if sv < need:
            return True, sv, need
    return False, min_sum_vc, need


def max_surviving_family_milp(m, r, tau_req=None, time_limit=20.0):
    """Exact MILP formulation:
    Variables:
      x_R in {0, 1} for each R in binom([m], r)
      y_X in {0, 1} for each X in binom([m], 3)   (y_X = 1 iff X in T3(F))
      Wait: how to express 'for EVERY R in F, sum_{c in R} vc(E_{R, c}) >= need'?
      Notice vc(E_{R, c}) <= deg_{T3}(c in X subset {c} cup B1) / something?
      Even tighter valid linear upper bound on vc(E_{R, c}):
      1) Let N_{R, c} = {b in B1 : exists a in B1, {c, a, b} in T3}. Obviously vc(E_{R, c}) <= |N_{R, c}|!
         Wait: since {c, a, b} is symmetric in a, b, EVERY edge (a, b) has both endpoints in N_{R, c}, so vc(E_{R, c}) <= |N_{R, c}| (even better: if E_{R, c} has no isolated vertices in N, and no match > |N|)!
         Wait: can vc(E_{R, c}) be STRICTLY LESS than |N_{R, c}|? Yes! e.g., if E_{R, c} is a star centered at a_0 in B1, then |N_{R, c}| = |B1| while vc(E_{R, c}) = 2 (A={a_0}, B={a_0})!!
      2) Let's use the STAR upper bound too! If for a FIXED c, T3_c = { {a, b} in binom(B1, 2) : {c, a, b} in T3 }, notice vc(G_symmetric) <= 2 * alpha'(G) <= min(2 * vc_undirected(G), |V(G)|)!
         Even simpler: first solve the exact MILP with the RELAXED upper bound |N_{R, c}| (or sum_{c in R} z_{R, c}), and verify any MILP incumbent with EXACT vc(E_{R,c})!
         Wait: we can bound vc(E_{R, c}) EXACTLY inside a small candidate or add exact lazy-like cuts!
         Let's see how large comb(m, r) is first:
           C_7, m=10 -> r=4, comb(10, 4) = 210!
           C_7, m=9  -> r=4, comb(9, 4)  = 126!
           C_8, m=12 -> r=5, comb(12, 5) = 792!
         comb(10, 4) = 210 and comb(10, 3) = 120 are TINY! We can inspect directly!
    """
    r_sets = list(itertools.combinations(range(m), r))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_sets = list(itertools.combinations(range(m), 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    nR = len(r_sets)
    nX = len(x_sets)
    b_len = m - r
    need = b_len * (b_len - 3)

    # First check hitting pairs / tau constraints:
    # For fixed y (or joint x, y):
    #   y_X <= 1 - x_R whenever X cap R == empty!
    #   For each R in [nR] and c in R and b in B1:
    #     z_{R, c, b} <= sum_{a in B1 \ {b} : X={c,a,b}} y_X  (i.e. b has neighbor in T3_{R,c})
    #   And if x_R == 1: sum_{c in R} sum_{b in B1} z_{R, c, b} >= need  => need * x_R <= sum z_{R,c,b}
    # Let's index vars:
    # x: 0 .. nR-1
    # y: nR .. nR+nX-1
    # z_{R,c,b}: one for each (ri, c in R, b in B1) -> nR * r * (m - r) vars (for m=10,r=4: 210*24 = 5040 vars!)
    z_idx = {}
    nv = nR + nX
    for ri, Rm in enumerate(r_masks):
        R1 = [i for i in range(m) if (Rm >> i) & 1]
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        for c in R1:
            for b in B1:
                z_idx[(ri, c, b)] = nv
                nv += 1

    x_idx_map = {Xm: xi for xi, Xm in enumerate(x_masks)}

    rows_i, cols_i, vals_i, lb_i, ub_i = [], [], [], [], []
    rc = 0
    # 1) y_X + x_R <= 1 whenever (X & R) == 0
    for xi, Xm in enumerate(x_masks):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows_i.extend([rc, rc])
                cols_i.extend([nR + xi, ri])
                vals_i.extend([1.0, 1.0])
                lb_i.append(-np.inf)
                ub_i.append(1.0)
                rc += 1

    # 2) z_{R,c,b} - sum_{a in B1\{b}} y_{c,a,b} <= 0
    #    AND if sum z_{R,c,b} >= need * x_R
    for ri, Rm in enumerate(r_masks):
        R1 = [i for i in range(m) if (Rm >> i) & 1]
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        for c in R1:
            for b in B1:
                zi = z_idx[(ri, c, b)]
                rows_i.append(rc); cols_i.append(zi); vals_i.append(1.0)
                for a in B1:
                    if a != b:
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        rows_i.append(rc); cols_i.append(nR + x_idx_map[Xm]); vals_i.append(-1.0)
                lb_i.append(-np.inf); ub_i.append(0.0); rc += 1
        # need * x_R - sum z <= 0
        rows_i.append(rc); cols_i.append(ri); vals_i.append(float(need))
        for c in R1:
            for b in B1:
                rows_i.append(rc); cols_i.append(z_idx[(ri, c, b)]); vals_i.append(-1.0)
        lb_i.append(-np.inf); ub_i.append(0.0); rc += 1

    # Symmetry breaking / tau case filters:
    if tau_req == 1:
        # Force element 0 in all R in F
        for ri, Rm in enumerate(r_masks):
            if not (Rm & 1):
                rows_i.append(rc); cols_i.append(ri); vals_i.append(1.0)
                lb_i.append(0.0); ub_i.append(0.0); rc += 1
    elif tau_req == 2:
        # tau <= 2: force some pair (say {0, 1}) hits all R in F, AND no singleton hits all!
        for ri, Rm in enumerate(r_masks):
            if not (Rm & 3):
                rows_i.append(rc); cols_i.append(ri); vals_i.append(1.0)
                lb_i.append(0.0); ub_i.append(0.0); rc += 1
        # Force at least one R misses 0 and at least one R misses 1
        for elem in (0, 1):
            for ri, Rm in enumerate(r_masks):
                if not ((Rm >> elem) & 1):
                    rows_i.append(rc); cols_i.append(ri); vals_i.append(1.0)
            lb_i.append(1.0); ub_i.append(np.inf); rc += 1
    elif tau_req == 3:
        # Force tau >= 3: for every pair {u, v}, sum_{R missing {u,v}} x_R >= 1!
        for u, v in itertools.combinations(range(m), 2):
            pm = (1 << u) | (1 << v)
            for ri, Rm in enumerate(r_masks):
                if not (Rm & pm):
                    rows_i.append(rc); cols_i.append(ri); vals_i.append(1.0)
            lb_i.append(1.0); ub_i.append(np.inf); rc += 1

    from scipy.sparse import csc_matrix
    A_sp = csc_matrix((vals_i, (rows_i, cols_i)), shape=(rc, nv))
    obj = np.zeros(nv)
    obj[:nR] = -1.0  # maximize sum x_R
    res = milp(
        c=obj,
        integrality=np.ones(nv),
        bounds=Bounds(0.0, 1.0),
        constraints=LinearConstraint(A_sp, lb_i, ub_i),
        options={"time_limit": time_limit, "mip_rel_gap": 0.0},
    )
    if res.x is not None:
        chosen_r = [r_masks[i] for i in range(nR) if res.x[i] > 0.5]
        contra, min_vc, _ = eval_family_vc(m, r, chosen_r, x_masks)
        return res.status, len(chosen_r), -float(res.fun), contra, min_vc, need, chosen_r
    return res.status, None, None, None, None, need, []


def part_b_3transversal_audit():
    print("\n[Part B: 3-Transversal Vertex-Cover Saving Audit]", flush=True)
    # 1. Exact check on C_7 (m=10): need |F| < 21 (Wait: compute exact pigeonhole threshold for F_max at C_7 m=10!)
    # From earlier Phase 9: at m=10, r=4, 10! / (4! 6!)? comb(10, 4) = 210!
    # Total LB / (n*10*t) = 210 * 24 / 10 * (t-1)(t-2)(t-3) = 504 * (t-1)(t-2)(t-3).
    # Non-heavy max = 12 * 4! * t^2? No, 2*(r-1)*r!*t^2 = 6*24*t^2 = 144*t^2. Heavy max = 24*t^3.
    # For |F| <= K: RHS = K * 24 * t^3 + (210 - K) * 144 * t^2.
    # Need K * 24 < 504 => K < 21! So |F| <= 20 suffices!
    for label, m, r, f_crit in [
        ("C_7, m=10 (need |F| <= 20)", 10, 4, 20),
        ("C_7, m= 9 (need |F| <= 13)", 9, 4, 13),
        ("C_8, m=13 (need |F| <= 65)", 13, 5, 65),
        ("C_8, m=12 (need |F| <= 65)", 12, 5, 65),
    ]:
        print(f"\n  --- Target: {label} (m={m}, r={r}, |B1|={m-r}, need_vc={(m-r)*(m-r-3)}) ---", flush=True)
        # Check structured k-stars first
        r_sets = list(itertools.combinations(range(m), r))
        r_masks = [sum(1 << i for i in R) for R in r_sets]
        x_masks = [sum(1 << i for i in X) for X in itertools.combinations(range(m), 3)]
        for k_star in (1, 2, 3):
            star_m = (1 << k_star) - 1
            fam = [Rm for Rm in r_masks if (Rm & star_m) != 0]
            contra, min_vc, need = eval_family_vc(m, r, fam, x_masks)
            print(f"    Full {k_star}-star |F|={len(fam):3d}: contra={contra} (min_vc={min_vc} vs need={need})", flush=True)

        if m <= 10:
            for tau_req in (1, 2, 3):
                t0 = time.time()
                st, card_f, ub, contra, min_vc, need, fam = max_surviving_family_milp(m, r, tau_req=tau_req, time_limit=15.0)
                print(
                    f"    Exact Relaxed MILP (tau={tau_req}): st={st} ({time.time()-t0:.2f}s), "
                    f"best |F|={card_f}, ub={ub}, exact_contra={contra} (min_vc={min_vc}/{need})",
                    flush=True,
                )


if __name__ == "__main__":
    t0 = time.time()
    part_a_general_2k_sub_3()
    part_b_3transversal_audit()
    print(f"\nCompleted Prong 2 in {time.time()-t0:.2f}s", flush=True)
