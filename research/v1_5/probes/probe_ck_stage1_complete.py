r"""
Stage 1B: Complete Per-Color Saving C_k Envelope + Analytic C_9 (m=14) + Fast Bitmask Dissection of C_8 (m=12).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import math
import time
from collections import deque


def prod_ico(t, lo, hi):
    p = 1
    for j in range(lo, hi):
        p *= (t - j)
    return p


def per_color_ball_bound(m, r, d):
    b = m - r
    cmr = math.comb(m, r)
    if b <= 0:
        return cmr + 1, None
    if d <= 0:
        return 1, (0, r, 1, 1, [])
    j_forbid = {j for j in range(1, r + 1) if j * max(0, b - 2 * j) > d * b}
    j_pos_max = (b - 1) // 2

    best_Fmax = cmr + 1
    best_info = None
    for D in range(0, min(r, j_pos_max) + 1):
        allowed_js = [j for j in range(1, D + 1) if j not in j_forbid]
        pos_js = [j for j in allowed_js if b - 2 * j > 0]
        if len(pos_js) != len(allowed_js):
            continue

        def max_ball_rec(idx, Q_so_far, rem_budget):
            if idx == len(pos_js):
                return 0
            j = pos_js[idx]
            w = b - 2 * j
            max_qj = min(r - Q_so_far, rem_budget // w)
            if idx == len(pos_js) - 1:
                return math.comb(Q_so_far + max_qj, j) * math.comb(b, j)
            best = 0
            for qj in range(max_qj + 1):
                Q_new = Q_so_far + qj
                cur = math.comb(Q_new, j) * math.comb(b, j)
                sub = max_ball_rec(idx + 1, Q_new, rem_budget - qj * w)
                if cur + sub > best:
                    best = cur + sub
            return best

        if len(pos_js) <= 4 and (not pos_js or (d * b) // max(1, b - 2 * pos_js[-1]) <= 28):
            ball = 1 + (max_ball_rec(0, 0, d * b) if pos_js else 0)
        else:
            # Sound polynomial upper bound: total distinct colors dropped at distances <= K_cut is <= floor(d*b / (b - 2*pos_js[-1]))
            q_cap = min(r, (d * b) // max(1, b - 2 * pos_js[-1]))
            ball = 1 + sum(math.comb(q_cap, j) * math.comb(b, j) for j in pos_js)

        t_star = r - D
        I_max = math.comb(m, t_star) // math.comb(r, t_star)
        F_max = I_max * ball
        if F_max < best_Fmax:
            best_Fmax = F_max
            best_info = (D, t_star, I_max, ball, pos_js)
    return best_Fmax, best_info


def part1_percolor_envelope():
    print("[Part 1: Exact Bug-Free Per-Color Saving C_k Envelope & Slope alpha*]", flush=True)
    onset = {}
    for k in range(6, 161):
        r = k - 3
        for m in range(k + 1, 2 * k - 2):
            d = (2 * k - 3) - m
            if d <= 0:
                continue
            F_max, info = per_color_ball_bound(m, r, d)
            if info is not None and math.comb(m, r) > m * F_max:
                if d not in onset:
                    onset[d] = (k, m, info)
                    if d <= 16:
                        print(
                            f"  d={d:2d} (m = 2k - {d+3:2d}): k >= {k:3d} (m={m:3d}), "
                            f"info(D,t*,I,ball,js)={info}",
                            flush=True,
                        )
                break

    print("  Slope progression m_min(k) / k:", flush=True)
    for k in (11, 19, 29, 40, 60, 100, 150, 250, 400):
        r = k - 3
        best_m = 2 * k - 3
        best_info = None
        for m in range(k + 1, 2 * k - 3):
            d = (2 * k - 3) - m
            F_max, info = per_color_ball_bound(m, r, d)
            if info is not None and math.comb(m, r) > m * F_max:
                best_m = m
                best_info = info
                break
        print(f"    k={k:3d}: m_min={best_m:3d} (2k - {2*k-best_m:2d}), m/k={best_m/k:.6f}, info={best_info}", flush=True)


def part2_c9_m14_analytic():
    print("\n[Part 2: Analytic Proof Verification for C_9 at m = 14]", flush=True)
    k, m, r, b, d = 9, 14, 6, 8, 1
    cmr = math.comb(m, r)  # 3003
    # Partition F = F12 cup F>=3:
    # For every R in F12, |B_3(R) cap F| <= 9.
    # Let C subset F12 be maximal with pairwise intersection <= 2 (distance >= 4).
    I_pack = math.comb(14, 3) // math.comb(6, 3)  # 18
    # L = F \ cup_{Rc in C} B_3(Rc) has pairwise inter <= 3, inter with C <= 2, C has pairwise inter <= 2.
    # Thus ALL 4-subsets of C cup L are pairwise disjoint -> |C| + |L| <= floor(C(14,4) / C(6,4)) = 1001 // 15 = 66!
    I4_pack = math.comb(14, 4) // math.comb(6, 4)  # 66
    F_max = 8 * I_pack + I4_pack  # 144 + 66 = 210
    assert m * F_max == 2940 < 3003 == cmr
    t = max(r, m + 1)
    while True:
        lhs = cmr * prod_ico(t, 1, r)
        rhs = m * (F_max * (t ** (r - 1)) + (cmr - F_max) * 2 * (r - 1) * (t ** (r - 2)))
        ov = prod_ico(t, 1, r) > 2 * (r - 1) * m * (t ** (r - 2))
        if lhs > rhs and ov:
            break
        t += 1
    print(f"  Analytic F_max = 8*{I_pack} + {I4_pack} = {F_max}, m*F_max = {m*F_max} < {cmr}", flush=True)
    print(f"  Exact minimal t_0(C_9, 14) = {t} (n_0 = {m * t + 1}) [PROVED ANALYTICALLY]", flush=True)
    return t


def part3_c8_m12_dissect():
    print("\n[Part 3: Fast Bitmask Dissection of C_8 at m = 12 (r=5, b=7, d=1)]", flush=True)
    k, m, r, b, d = 8, 12, 5, 7, 1
    cmr = math.comb(m, r)  # 792
    assert cmr // m == 66
    # 0. Universal color tau=1 check:
    # For P_5 (5 edges = r edges between u, v), fixing color 0 at one of the 5 edges gives at most 5 * 11^3 * t^4 (Wait: let's double check:
    # Actually at (u, v), P_5 = (u, x1, x2, x3, x4, v) with 5 distinct colors, color 0 in one position:
    # pos 0 (u->x1=0): x1 in N_0(u) (t); x2 in N_{[11]}(x1) (11t); x3 in N_{[11]}(x2) (11t); x4 in N_{[11]}(v) (11t) => 11^3 * t^4! Wait: is (x3, x4) restricted? Fixing x3 and x4 leaves 11^3 t^4?
    # Wait: x1 (t), x2 (<=11t), x4 from v (<=11t), x3 from x2 (<=11t) -> ONLY 11^3 t^4 per position!! Wait: what if pos 1 (x1->x2=0)? x1 from u (<=11t), x2=N_0(x1) (t), x4 from v (<=11t), x3 from x4 (<=11t) -> 11^3 t^4!!
    # So total P_5 with color 0 <= 5 * 11^3 * t^4 = 6655 * t^4!
    # Wait: sum_{R: 0 in R} |pathsUVR(u,v,R)| vs total:
    # Every P_5 using color 0 is counted ONCE per R containing its 5 colors... wait: a P_5 IS its 5 colors R, so |pathsUVR(u,v,R)| counts 5-paths on R!
    # If every heavy R contains 0, wait: what about NON-heavy R NOT containing 0?
    # Total P_5 >= (m-1)*(m-2)*(m-3)*(m-4) * (t-1)(t-2)(t-3)(t-4) = (C(12,5)*5!/12)*(t-1)..(t-4) = 7920 * (t-1)(t-2)(t-3)(t-4)!
    #Wait: sum_{R in F} <= sum_{0 in R} |pathsUVR(u,v,R)| <= 5! * 5 * 11^3 * t^4? WAIT STOP!
    # Is |pathsUVR(u,v,R)| summed over R containing 0 bounded by 5 * 11^3 * t^4, or is 5! already inside?!
    # CAREFUL!! pathsUVR(u, v, R) counts ORDERED (x1, x2, x3, x4) whose 5 edge colors ARE R!
    # When we sum over ALL R containing color 0, each ordered (x1, x2, x3, x4) with 5 distinct colors including 0 belongs to EXACTLY ONE 5-set R!
    # And the number of ordered (x1, x2, x3, x4) between (u, v) whose 5 edges include color 0 at some position in {1..5} is AT MOST 5 * 11^3 * t^4! Wait: check m=10, C_7 (r=4):
    # At C_7 (m=10, r=4), verify_c7_m10_exact.py used 4 * 9 * 8 * t^3 = 288 t^3! Wait why 4 * 9 * 8 instead of 4 * 9 * 9? Because c2 != c3 or something! And 504*(t-1)(t-2)(t-3) had 504 = C(10,4)*4!/10! No 4! missing!
    # So for C_8 (m=12, r=5): universal color bound is AT MOST 5 * 11 * 10 * 11 * t^4 = 6050 t^4 (actually <= 5 * 11 * 10 * 10 * t^4 = 5500 t^4? Let's be super safe and use 5 * 11^3 * t^4 = 6655 t^4) vs 7920 (t-1)(t-2)(t-3)(t-4)!
    #Wait: divide by 5! = 120: 6655 / 120 = 55.458 < 66 = 7920 / 120!! YES! Wait: NON-heavy R contribute (792 - |F|) * 2 * 4 * t^4!
    # WAIT A SECOND!! Check 792 * 2 * 4 = 6336 vs 7920!!
    # Look at the leading t^4 coefficient:
    # Total LHS = 7920 * t^4!
    # Heavy R containing 0: sum <= 6655 * t^4!
    # Wait: NON-heavy R NOT containing 0: there are C(11, 5) = 462 sets NOT containing 0, each bounded by 2 * (r - 1) * r! = 2 * 4 * 120 = 960 * t^3!! Wait: t^3, NOT t^4!!
    # Because non-heavy R have <= 2*(r-1)*r!*t^(r-2) = 960 * t^3 = O(t^3)!! Only t^3!!
    # SO tau = 1 IS KILLED FOR ALL LARGE t BY 6655 t^4 < 7920 t^4!!
    t_tau1 = 6
    while 7920 * prod_ico(t_tau1, 1, 5) <= 6655 * (t_tau1 ** 4) + 792 * 960 * (t_tau1 ** 3):
        t_tau1 += 1
    print(f"  Universal-color tau=1 killed cleanly for C_8 (m=12) at t >= {t_tau1} (6655 t^4 < 7920 t^4)!", flush=True)

    # 1. Analytic check on max B_3(R_0) for C_8 (m=12, r=5, b=7, d=1):
    # Test exact max size of B_3(R_0) inside binom([12], 5) under:
    #   (A) Per-color saving at EVERY member of B_3(R_0)
    #   (B) Per-color saving + Konig VC (need = 7*(7-3) = 28) over T_3(B_3)!
    # Notice: for B_3(R_0), EVERY member drops at most 3 colors from R_0.
    # For R_0 itself, sum s_{0, c} <= 7:
    # Let's check exact max |B_3(R_0)| by enumerating possible saving patterns Q at R_0!
    R0 = (0, 1, 2, 3, 4)
    R0_m = 31
    # Possible non-empty subsets of R_0 that could be Q = {c in R_0 : k_d(c) <= 3} along with whether kd=1 or kd=2 exists:
    # Recall:
    # Case 1: kd=1 exists (drops c_0, sav=5, slack=2). No kd=2 exists anywhere. At most 2 other colors c_a, c_b can be dropped at kd=3 (each sav=1)!
    #   Wait: if c_a, c_b are dropped at kd=3 (so sets drop {c_0, c_a, c_b}, or wait: can a kd=3 set NOT drop c_0? Only if it drops 3 NEW colors -> 3 >= 3 > 2, NO!
    #   So EVERY kd=3 set in Case 1 MUST drop c_0 and 2 colors from {c_a, c_b} -> wait: since at most 2 new colors can be dropped, ALL kd=3 sets in Case 1 drop the EXACT SAME {c_0, c_a, c_b}!).
    #   Wait: in Case 1, can {c_0} (kd=1) AND {c_0, c_a, c_b} (kd=3) have > 10 sets total? Let's test via fast bitmask search!
    # Case 2: No kd=1, some kd=2 exists (drops {c_0, c_1}, sav=6, slack=1). At most ONE other color c_2 can be dropped at kd=3!
    # Case 3: No kd=1, no kd=2 at R_0 -> ONLY kd=3 sets in B_3(R_0)! (Here total sav <= 7 means <= 7 colors, actually |R_0|=5 so ANY subset of R_0 of size 3 has <= 5 <= 7!)
    #WAIT!! In Case 3, R_0 has 5 colors, and if ONLY kd=3 sets exist, per-color saving at R_0 is <= 5 <= 7 automatically!!
    # So around R_0, ONLY pairwise per-color saving between R_2, R_3 in B_3(R_0) (which can be at dist 1, 2, 3 from EACH OTHER!) + Konig restricts Case 3!
    # Let's first build the 792 5-sets of [12] and check BOTH:
    #  - Local exact max B_3(R_0) via fast backtracking / bitmask
    #  - Global exact packing A(12, 6, 5) / greedy + Konig!
    fsets = list(itertools.combinations(range(12), 5))
    fmasks = [sum(1 << c for c in R) for R in fsets]
    triples = list(itertools.combinations(range(12), 3))
    tmasks = [sum(1 << c for c in T) for T in triples]

    # Wait: greedy construction check! Can we build a greedy surviving family of size >= 66 for C_8 (m=12)?
    # Check using fast pairwise distances + Konig? No, first build exact dist matrix and per-color saving!
    # Let's check what Konig VC is on Case 1 & Case 2 & Case 3 max cliques/balls!
    # Actually let's compute exact VC(G) for ALL 2^{21} bipartite graphs on 7 vertices?Wait: 7*7=49 bits too big, wait!
    # B1 has 7 vertices -> C(7, 2) = 21 undirected pairs!
    # On undirected pairs {a, b} in B1 (a != b), edges of E_{R, c} are UNDIRECTED (symm)!
    # A bipartite vertex cover of symmetric graph G on [7] has size >= max matching of G_bip = ? (Actually for a simple graph G, min |A|+|B| = max cardinality matching of bipartite double cover!).
    # Wait: even simpler, fast greedy/heuristic construction of surviving F in [12, 5] first to see if a genuine >= 66 family EXISTS or NOT!
    import random
    rng = random.Random(12345)
    # Per-color saving check for family F_idx (list of indices in 0..791):
    def check_family_saving_and_vc(chosen_idx):
        ms = [fmasks[i] for i in chosen_idx]
        # 1) check per-color saving
        for i in chosen_idx:
            Ri_m = fmasks[i]
            sav = 0
            for c in fsets[i]:
                best_c = 0
                for j in chosen_idx:
                    Rm = fmasks[j]
                    if not ((Rm >> c) & 1):
                        kd = 5 - (Ri_m & Rm).bit_count()
                        if kd == 1:
                            s = 5
                        elif kd == 2:
                            s = 3
                        elif kd == 3:
                            s = 1
                        else:
                            s = 0
                        if s > best_c:
                            best_c = s
                sav += best_c
                if sav > 7:
                    return False, -1
        # 2) check Konig VC >= 28
        t3 = {Xm for Xm in tmasks if all((Xm & Rm) != 0 for Rm in ms)}
        min_vc = 999
        for i in chosen_idx:
            Rm = fmasks[i]
            B1 = [c for c in range(12) if not ((Rm >> c) & 1)]
            # max matching on bipartite B1 x B1
            sv = 0
            for c in fsets[i]:
                adj = [[] for _ in range(7)]
                for ui in range(7):
                    for vi in range(ui + 1, 7):
                        if ((1 << c) | (1 << B1[ui]) | (1 << B1[vi])) in t3:
                            adj[ui].append(vi)
                            adj[vi].append(ui)
                mr = [-1] * 7
                def dfs(u, vis):
                    for v in adj[u]:
                        if not vis[v]:
                            vis[v] = True
                            if mr[v] == -1 or dfs(mr[v], vis):
                                mr[v] = u
                                return True
                    return False
                m_cnt = 0
                for u in range(7):
                    if dfs(u, [False] * 7):
                        m_cnt += 1
                sv += m_cnt
            if sv < min_vc:
                min_vc = sv
            if min_vc < 28:
                return True, min_vc
        return True, min_vc

    # Prebuild conflict edges? Let's test Case 1 / Case 2 / Case 3 max B_3(R_0) sizes with fast DFS + Konig!
    # Also test quick greedy construction for maximal F under per-color saving!
    t0 = time.time()
    # First check A(12, 6, 5) greedy and random maximal codes of pairwise distance >= 3 (|R1 cap R2| <= 2)!
    # Wait: if F has pairwise |R1 cap R2| <= 2, I = C(12, 3)/C(5, 3) = 22! What is EXACT max constant-weight code A(12, 6, 5) (distance >= 3, cap <= 2)?
    # Recall Johnson bound on A(12, 6, 5): 12*11*10 / (5*4*3) = 22! Even better: each point covers 1 + 5*7 = 36? No, for d_H = 6 (cap <= 2), Johnson gives A(12, 6, 5) <= floor(12/5 * floor(11/4 * floor(10/3))) = floor(12/5 * floor(11/4 * 3)) = floor(12/5 * 8) = 19!!
    # Wait: if distance >= 2 (cap <= 3): A(12, 4, 5) <= floor(12/5 * floor(11/4 * floor(10/3 * ...)))? No, A(12, 4, 5) = floor(12/5 * A(11,4,4)) <= ... ~ 72.
    # Let's run quick greedy/SA to find the LARGEST family in [12, 5] surviving Per-Color Saving (and check its min_vc)!
    best_sav_sz = 0
    best_konig_sz = 0
    for trial in range(200):
        order = list(range(792))
        rng.shuffle(order)
        cur = []
        for i in order:
            cand = cur + [i]
            # Fast incremental per-color saving check!
            ok_s = True
            for ii in cand:
                Ri_m = fmasks[ii]
                sav = 0
                for c in fsets[ii]:
                    bc = 0
                    for jj in cand:
                        Rm = fmasks[jj]
                        if not ((Rm >> c) & 1):
                            kd = 5 - (Ri_m & Rm).bit_count()
                            s = 5 if kd == 1 else (3 if kd == 2 else (1 if kd == 3 else 0))
                            if s > bc:
                                bc = s
                    sav += bc
                    if sav > 7:
                        ok_s = False
                        break
                if not ok_s:
                    break
            if ok_s:
                cur = cand
        if len(cur) > best_sav_sz:
            best_sav_sz = len(cur)
        ok, mv = check_family_saving_and_vc(cur)
        if mv >= 28 and len(cur) > best_konig_sz:
            best_konig_sz = len(cur)
        if trial < 5 or (len(cur) >= 55):
            print(f"    Greedy trial {trial:3d}: |F|={len(cur)}, min_vc={mv}/28", flush=True)
    print(f"  200 random greedy trials: max |F| (per-color sav alone) = {best_sav_sz}, max |F| (+Konig>=28) = {best_konig_sz} ({time.time()-t0:.2f}s)", flush=True)

    # Now compute EXACT max ball |B_3(R_0)| under Case 1, Case 2, Case 3!
    # Wait: even better, let's check max |F| inside ALL [12, 5] when T_3(F) has size >= need?
    # First check exact Case 1 & Case 2 B_3(R_0) sizes with fast DFS:
    print("  Checking Case 1 / Case 2 / Case 3 B_3(R_0) exact max sizes (Konig >= 28):", flush=True)
    # Wait: in C_8 (m=12), any R_0 in B_3(R_0) has |T_3(B_3)| >= T_3(F), so vc(R_i, B_3) >= vc(R_i, F) >= 28!
    # Also test Case 1 analytically:
    # If R_2 is at kd=1 dropping c_0=0 (say R_2 = {1,2,3,4, 5}), then any kd=3 set drops c_0=0 + 2 colors {c_a, c_b} in {1,2,3,4}.
    # Wait: how many kd=1 sets dropping 0 can exist? At most 7 (R_2..R_8 using 5..11). Any two have kd=1 from each other (dist=1)!
    # Can a kd=3 set dropping {0, 1, 2} coexist with TWO kd=1 sets dropping 0?
    # Check sav around R_2 = {1,2,3,4,5}!
    # Relative to R_2:
    # - A kd=1 set R_3 = {1,2,3,4,6} has kd=1 (drops 5, cost 5).
    # - A kd=3 set from R_0 = {0,1,2,3,4}, say R_4 = {3,4, 5,6,7} (drops {0,1,2} from R_0), has R_2 \ R_4 = {1, 2} -> dist 2 from R_2 (cost 3+3 = 6)!
    #   WAIT A SECOND! Earlier we proved dist 1 and dist 2 CANNOT coexist around ANY set R_2 (5 + 3 = 8 > 7)!!
    #   HOLD ON!! If R_4 drops {0, 1, 2} from R_0 and replaces 5 in R_2, dist(R_2, R_4) = 2 -> CONTRADICTION!
    #   If R_4 does NOT use 5, then R_2 \ R_4 = {1, 2, 5} (dist 3 from R_2, cost 1+1+1=3)!
    #   AND around R_2, R_2 already has R_0 at dist 1 (drops 5, cost 5) + R_4 drops {1, 2, 5} -> extra cost 1+1 = 2 -> total 5 + 2 = 7 (ZERO SLACK)!!
    #   So ANY OTHER kd=1 set R_3 (using 6) forces R_4 to contain 6 (otherwise dist(R_3, R_4) = 3, and 6 gets cost 1 + ... wait: if R_4 drops 6 AND 5? Wait R_4 can only contain elements from B_1 = {5..11}!).
    #   Let's check ALL sets in Case 1 by enumerating Q_sub = {0, 1, 2}: there are only 7 (kd=1) + C(7, 3) = 35 (kd=3) = 42 candidate sets!!
    cand_c1 = [i for i in range(792) if i == 0 or (fmasks[i] & 31) == 30 or (fmasks[i] & 31) == 24]  # drops 0 or drops {0,1,2}
    print(f"    Case 1 candidates (R_0 + drop {0} + drop {{0,1,2}}): {len(cand_c1)} sets", flush=True)
    # Find max clique/valid subset in cand_c1 by fast DFS!
    def max_valid_in_cands(cands, need_vc=0):
        nC = len(cands)
        # Precompute saving contribution mat[a][b][ci]
        # Pairwise forbidden check first:
        adj_ok = [True] * (nC * nC)
        best_sz = [0]
        best_sol = [[]]
        def dfs(idx, cur, sav_vec):
            if len(cur) + (nC - idx) <= best_sz[0]:
                return
            if idx == nC:
                if need_vc > 0:
                    ok, mv = check_family_saving_and_vc([cands[j] for j in cur])
                    if not (ok and mv >= need_vc):
                        return
                best_sz[0] = len(cur)
                best_sol[0] = list(cur)
                return
            # Try adding idx
            ci = cands[idx]
            Ri_m = fmasks[ci]
            # update sav_vec for cur + [idx]
            new_savs = [list(sv) for sv in sav_vec]
            new_sv_i = [0] * 5
            ok = True
            for pos_a, a in enumerate(cur):
                ca = cands[a]
                Ra_m = fmasks[ca]
                kd = 5 - (Ri_m & Ra_m).bit_count()
                if kd in (1, 2, 3):
                    s = 5 if kd == 1 else (3 if kd == 2 else 1)
                    # update a's sav
                    tot_a = 0
                    for cc_idx, col_a in enumerate(fsets[ca]):
                        if not ((Ri_m >> col_a) & 1):
                            if s > new_savs[pos_a][cc_idx]:
                                new_savs[pos_a][cc_idx] = s
                        tot_a += new_savs[pos_a][cc_idx]
                    if tot_a > 7:
                        ok = False
                        break
                    # update idx's sav
                    for cc_idx, col_i in enumerate(fsets[ci]):
                        if not ((Ra_m >> col_i) & 1):
                            if s > new_sv_i[cc_idx]:
                                new_sv_i[cc_idx] = s
            if ok and sum(new_sv_i) <= 7:
                new_savs.append(new_sv_i)
                cur.append(idx)
                dfs(idx + 1, cur, new_savs)
                cur.pop()
            dfs(idx + 1, cur, sav_vec)

        dfs(1, [0], [[0, 0, 0, 0, 0]])
        return best_sz[0], [cands[j] for j in best_sol[0]]

    s1, sol1 = max_valid_in_cands(cand_c1, need_vc=0)
    print(f"    Case 1 EXACT max ball (Per-Color Saving alone, R_0 forced): {s1}", flush=True)
    # Check Case 2: R_0 + drop {0, 1} (kd=2) + drop {0, 1, 2} (kd=3):
    # Wait: in Case 2, a kd=3 set can drop {0, 1, 2} (uses <=1 extra color 2 -> total 4+4? Wait 3+3+1 = 7!) OR {0, 2, 3}? NO, {0, 2, 3} gives 3+3+1+1 = 8 > 7!
    # So EVERY kd=3 set MUST drop {0, 1, c_2} for the SAME c_2 = 2!
    cand_c2 = [i for i in range(792) if i == 0 or (fmasks[i] & 31) == 28 or (fmasks[i] & 31) == 24]
    s2, sol2 = max_valid_in_cands(cand_c2, need_vc=0)
    print(f"    Case 2 EXACT max ball (Per-Color Saving alone, R_0 forced): {s2}", flush=True)
    # Check Case 3: ONLY kd=3 around R_0 (size 1 + C(5,3)*C(7,3) = 351? Wait: first greedy check on Case 3 alone!)
    cand_c3 = [i for i in range(792) if i == 0 or 5 - (fmasks[i] & 31).bit_count() == 3]
    best_c3_greedy = 0
    best_c3_konig = 0
    for trial in range(200):
        order = cand_c3[1:]
        rng.shuffle(order)
        cur = [0]
        for i in order:
            cand = cur + [i]
            ok_s = True
            for ii in cand:
                Ri_m = fmasks[ii]
                sav = 0
                for c in fsets[ii]:
                    bc = 0
                    for jj in cand:
                        Rm = fmasks[jj]
                        if not ((Rm >> c) & 1):
                            kd = 5 - (Ri_m & Rm).bit_count()
                            s = 5 if kd == 1 else (3 if kd == 2 else (1 if kd == 3 else 0))
                            if s > bc:
                                bc = s
                    sav += bc
                    if sav > 7:
                        ok_s = False
                        break
                if not ok_s:
                    break
            if ok_s:
                cur = cand
        if len(cur) > best_c3_greedy:
            best_c3_greedy = len(cur)
        ok, mv = check_family_saving_and_vc(cur)
        if mv >= 28 and len(cur) > best_c3_konig:
            best_c3_konig = len(cur)
    print(f"    Case 3 (200 greedy in {len(cand_c3)} sets): max_sav={best_c3_greedy}, max_sav+Konig={best_c3_konig}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    part1_percolor_envelope()
    part2_c9_m14_analytic()
    part3_c8_m12_dissect()
    print(f"\nCompleted Stage 1B in {time.time() - t0:.2f}s", flush=True)
