r"""
Wave 3A: Compact Global Multi-Anchor MILP (Zero z Variables) & Hamming-Ball Johnson Lower Envelope.

Part A: 330-var global MILP on C_7 (m = 10, 9) and 1,012-var MILP on C_8 (m = 12):
  Only x_R in {0, 1} and y_X in {0, 1}.
  For every R in binom([m], r) and every S subset R of size s in {r, r-1, r-2} (plus r-3 if needed):
    sum_{c in S} sum_{{a,b} subset [m]\R} y_{c,a,b} >= ceil(max(0, need - b*(r - s)) / 2) * x_R.
  Tests BOTH exact maximization and pure feasibility of sum x_R >= f_crit + 1.
Part B: Johnson t_*-packing + Hamming-ball (|I \ R| < k_min) lower envelope for C_k (7 <= k <= 100).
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

    return sum(1 for u in range(nb) if dfs(u, [False] * nb))


def exact_family_min_vc(m, r, fam_masks):
    x_masks = [sum(1 << i for i in X) for X in itertools.combinations(range(m), 3)]
    t3_set = {Xm for Xm in x_masks if all((Xm & Rm) != 0 for Rm in fam_masks)}
    min_vc = 10 ** 9
    for Rm in fam_masks:
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        R1 = [i for i in range(m) if ((Rm >> i) & 1)]
        sv = 0
        for c in R1:
            edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
            sv += min_bipartite_vc_undir(B1, edges)
        if sv < min_vc:
            min_vc = sv
    return min_vc, len(t3_set)


def build_global_zero_z_milp(m, r):
    r_sets = list(itertools.combinations(range(m), r))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_sets = list(itertools.combinations(range(m), 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nR, nX = len(r_sets), len(x_sets)
    b_len = m - r
    need = b_len * (b_len - 3)
    nv = nR + nX

    rows_i, cols_i, vals_i, lb_i, ub_i = [], [], [], [], []
    rc = 0
    # Fix R0 = (0, 1, ..., r-1) in F
    rows_i.append(rc); cols_i.append(0); vals_i.append(1.0); lb_i.append(1.0); ub_i.append(1.0); rc += 1

    # 1) y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(x_masks):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows_i.extend([rc, rc])
                cols_i.extend([nR + xi, ri])
                vals_i.extend([1.0, 1.0])
                lb_i.append(-np.inf); ub_i.append(1.0); rc += 1

    # 2) Valid edge-count inequalities for EVERY R and EVERY S subset R of size s in {r, r-1, r-2, (r-3)}
    s_vals = [s for s in (r, r - 1, r - 2, r - 3) if s >= 1]
    for ri, (R, Rm) in enumerate(zip(r_sets, r_masks)):
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))
        for s in s_vals:
            rhs_edge = (max(0, need - b_len * (r - s)) + 1) // 2
            if rhs_edge <= 0:
                continue
            for S in itertools.combinations(R, s):
                # sum_{c in S, (a,b) in B1^2} y_{c,a,b} - rhs_edge * x_R >= 0
                for c in S:
                    for a, b in b_pairs:
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        rows_i.append(rc); cols_i.append(nR + x_map[Xm]); vals_i.append(1.0)
                rows_i.append(rc); cols_i.append(ri); vals_i.append(-float(rhs_edge))
                lb_i.append(0.0); ub_i.append(np.inf); rc += 1

    return r_sets, r_masks, x_masks, nR, nX, nv, need, rows_i, cols_i, vals_i, lb_i, ub_i


def part_a_global_milp():
    print("[Part A: Compact Global Multi-Anchor MILP (Zero z Variables)]", flush=True)
    for label, m, r, f_crit, tl_max, tl_feas in [
        ("C_7, m=10 (need |F| <= 20)", 10, 4, 20, 15.0, 20.0),
        ("C_7, m= 9 (need |F| <= 13)", 9, 4, 13, 15.0, 20.0),
        ("C_8, m=12 (need |F| <= 65)", 12, 5, 65, 15.0, 20.0),
    ]:
        t0 = time.time()
        r_sets, r_masks, x_masks, nR, nX, nv, need, rows_i, cols_i, vals_i, lb_i, ub_i = build_global_zero_z_milp(m, r)
        A_max = csc_matrix((vals_i, (rows_i, cols_i)), shape=(len(lb_i), nv))
        obj_max = np.zeros(nv)
        obj_max[:nR] = -1.0

        res_max = milp(
            c=obj_max, integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_max, lb_i, ub_i),
            options={"time_limit": tl_max, "mip_rel_gap": 0.0},
        )
        max_f = len([i for i in range(nR) if res_max.x[i] > 0.5]) if res_max.x is not None else None
        mv_max, nt3_max = exact_family_min_vc(m, r, [r_masks[i] for i in range(nR) if res_max.x[i] > 0.5]) if max_f else (None, None)
        print(
            f"\n  --- {label}: nv={nv} (nR={nR}, nX={nX}), rows={len(lb_i)}, need={need} ---\n"
            f"    Maximization ({tl_max:.0f}s): status={res_max.status}, best |F|={max_f}, exact_min_vc={mv_max} (|T3|={nt3_max})",
            flush=True,
        )

        # Direct feasibility check: sum x_R >= f_crit + 1 with zero objective (stops immediately at INFEASIBLE if proved!)
        r2 = list(rows_i) + [len(lb_i)] * nR
        c2 = list(cols_i) + list(range(nR))
        v2 = list(vals_i) + [1.0] * nR
        lb2 = list(lb_i) + [float(f_crit + 1)]
        ub2 = list(ub_i) + [np.inf]
        A_feas = csc_matrix((v2, (r2, c2)), shape=(len(lb2), nv))
        t1 = time.time()
        res_f = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_feas, lb2, ub2),
            options={"time_limit": tl_feas},
        )
        el_f = time.time() - t1
        if res_f.status == 0 and res_f.x is not None:
            fam_w = [r_masks[i] for i in range(nR) if res_f.x[i] > 0.5]
            mv_f, nt3_f = exact_family_min_vc(m, r, fam_w)
            print(
                f"    Feasibility (|F|>={f_crit+1}): FEASIBLE (st=0, {el_f:.2f}s)! "
                f"witness |F|={len(fam_w)}, exact_min_vc={mv_f}/{need} (|T3|={nt3_f})",
                flush=True,
            )
            if mv_f < need:
                print(f"      -> Relaxed witness FAILS exact Konig VC ({mv_f} < {need})!", flush=True)
            else:
                print(f"      -> GENUINE SURVIVING FAMILY of size {len(fam_w)} >= {f_crit+1}! Sample: {[r_sets[i] for i in range(nR) if res_f.x[i] > 0.5][:8]}", flush=True)
        else:
            print(f"    Feasibility (|F|>={f_crit+1}): status={res_f.status} ({el_f:.2f}s) [msg: {res_f.message}]", flush=True)


def part_b_johnson_hamming_envelope():
    print("\n[Part B: Johnson t_*-Packing + Hamming-Ball Lower Envelope for C_k (7 <= k <= 100)]", flush=True)
    # For m = 2k - 3 - d, r = k - 3, b = k - d:
    # Saving gap in t^2 for kd = |R1 \ R2| in [1..r-1] is kd*(b - 2*kd) - d*b.
    min_ms = {}
    onset_d = {}
    for k in range(7, 101):
        r = k - 3
        best_m = None
        best_meta = None
        for m in range(k + 1, 2 * k - 1):
            b = m - r
            d = (2 * k - 3) - m
            good_kds = [kd for kd in range(1, r) if kd * (b - 2 * kd) - d * b >= 1]
            if not good_kds:
                continue
            kmin, kmax = good_kds[0], good_kds[-1]
            if good_kds != list(range(kmin, kmax + 1)):
                continue
            t_star = r - kmax
            if t_star < 0:
                continue
            I_max = math.comb(m, t_star) // math.comb(r, t_star)
            ball = sum(math.comb(r, j) * math.comb(b, j) for j in range(kmin))
            F_max = I_max * ball
            comb_mr = math.comb(m, r)
            if comb_mr > m * F_max:
                best_m = m
                best_meta = (d, kmin, kmax, t_star, I_max, ball, F_max, comb_mr)
                if d not in onset_d:
                    onset_d[d] = (k, m, kmin, kmax, t_star, I_max, ball, F_max, comb_mr)
                break
        min_ms[k] = (best_m, best_meta)

    print("  First onset k_0(d) where m = 2k - 3 - d becomes provable by Johnson + Hamming ball:", flush=True)
    for d in sorted(onset_d):
        k, m, kmin, kmax, ts, im, bl, fm, cmr = onset_d[d]
        print(
            f"    gap d={d} (m = 2k - {3 + d}): onset k={k:3d}, m={m:3d} "
            f"[kd in {kmin}..{kmax}, t*={ts}, I_max={im}, ball={bl}, m*F_max/C(m,r)={m*fm/cmr:.4e}]",
            flush=True,
        )

    print("\n  Selected minimal m_min(k) across 7 <= k <= 100:", flush=True)
    show_ks = list(range(7, 31)) + [35, 40, 50, 60, 75, 90, 100]
    for k in show_ks:
        bm, meta = min_ms[k]
        d, kmin, kmax, ts, im, bl, fm, cmr = meta
        print(
            f"    C_{k:3d}: m_min={bm:3d} (= 2k - {2*k-bm:2d}, ratio m/k={bm/k:.4f}), "
            f"d={d}, kd in [{kmin}..{kmax}], t*={ts:2d}, m*F_max/C(m,r)={m*fm/cmr:.3e}",
            flush=True,
        )


if __name__ == "__main__":
    t0 = time.time()
    part_a_global_milp()
    part_b_johnson_hamming_envelope()
    print(f"\nCompleted Wave 3A in {time.time()-t0:.2f}s", flush=True)
