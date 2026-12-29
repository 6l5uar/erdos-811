#!/usr/bin/env python3
"""
Wave 6b Diagnostic (non-Tier-B): Bowtie (m=6) & M=0 — Tightest Non-K_4 Root #14
(0,1,2,2,1,0) Coupled 30-Orbit Trivial-Irrep 6v PSD Test in CLARABEL.

Root #14 = (0, 1, 2, 2, 1, 0) on edges (01,02,03,12,13,23) is a proper 3-edge-coloring
of K_4 with |Aut(#14)| = 24, 1,083 valid Bowtie-free M=0 5v flags, 30 Aut-orbits, and
the tightest 6v pair compatibility rate (65.54%) among all 18 M=0 K_4 roots.

Result summary: 21/465 zero orbit pairs, yet K4 [0.077456, 0.181854],
nonW33 [0.153864, 0.289199], and root14 [0.005146, 0.021097] match the uncoupled
baseline to 0.000000 (closing single 4v-root 6v extensions alongside rainbow K_4 507x507).

Requires numpy, scipy, cvxpy (CLARABEL). Time-boxed, OMP_NUM_THREADS=1.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys
import time
import itertools
import collections
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

DIAG_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_RESEARCH = os.path.dirname(os.path.dirname(DIAG_DIR))
sys.path.insert(0, REPO_RESEARCH)
sys.path.insert(0, DIAG_DIR)
import flag5_core as fc
import probe_bowtie_clarabel_profile as bcs
import probe_bowtie_m0_18roots_graphon as br


ROOT14 = (0, 1, 2, 2, 1, 0)  # proper 3-edge-coloring of K_4: (01,02,03,12,13,23)


def enumerate_root14_flags_and_orbits(m: int = 6):
    cmat = [[0] * 4 for _ in range(4)]
    for ei, (u, v) in enumerate(br.EDGES4):
        cmat[u][v] = cmat[v][u] = ROOT14[ei]

    bt_forb = []
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a1, a2 in itertools.combinations(others, 2):
            c1, c2, c3 = cmat[c][a1], cmat[c][a2], cmat[a1][a2]
            if c1 != c2 and c2 != c3 and c1 != c3:
                m3 = (1 << c1) | (1 << c2) | (1 << c3)
                b = [v for v in others if v not in (a1, a2)][0]
                cb = cmat[c][b]
                if not ((m3 >> cb) & 1):
                    bt_forb.append((c, b, m3 | (1 << cb)))
    bt_ctr4 = []
    for p1, p2 in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        ca, cb = cmat[p1[0]][p1[1]], cmat[p2[0]][p2[1]]
        if ca != cb:
            bt_ctr4.append((p1[0], p1[1], p2[0], p2[1], (1 << ca) | (1 << cb)))

    valid_flags = []
    for xs in itertools.product(range(m), repeat=4):
        ok = True
        for i in range(4):
            for j in range(i + 1, 4):
                if xs[i] == xs[j] == cmat[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        for c, b, m4 in bt_forb:
            xc, xb = xs[c], xs[b]
            if xc != xb and not ((m4 >> xc) & 1) and not ((m4 >> xb) & 1):
                ok = False
                break
        if not ok:
            continue
        for a1, a2, b1, b2, m2 in bt_ctr4:
            if ((m2 >> xs[a1]) & 1) or ((m2 >> xs[a2]) & 1) or ((m2 >> xs[b1]) & 1) or ((m2 >> xs[b2]) & 1):
                continue
            if len({xs[a1], xs[a2], xs[b1], xs[b2]}) == 4:
                ok = False
                break
        if ok:
            valid_flags.append(xs)

    def flag_canon(fl):
        best = None
        for p, emap in zip(br.PERMS4, br.PERM4_EMAP):
            cmap = {}
            ok = True
            for i in range(6):
                a, b = ROOT14[i], ROOT14[emap[i]]
                if a in cmap:
                    if cmap[a] != b:
                        ok = False
                        break
                else:
                    if b in cmap.values():
                        ok = False
                        break
                    cmap[a] = b
            if not ok:
                continue
            free_pool = [3, 4, 5]
            fi = 0
            fcmap = dict(cmap)
            nfl = [0] * 4
            for i in range(4):
                c = fl[i]
                nc = fcmap.get(c)
                if nc is None:
                    nc = free_pool[fi]
                    fi += 1
                    fcmap[c] = nc
                nfl[p[i]] = nc
            t = tuple(nfl)
            if best is None or t < best:
                best = t
        return best

    orb_dict = collections.defaultdict(list)
    for fi, fl in enumerate(valid_flags):
        orb_dict[flag_canon(fl)].append(fi)
    orb_keys = sorted(orb_dict.keys())
    orb_lists = [orb_dict[k] for k in orb_keys]
    flag_to_orb = [0] * len(valid_flags)
    for oi, idxs in enumerate(orb_lists):
        for fi in idxs:
            flag_to_orb[fi] = oi

    return valid_flags, orb_lists, flag_to_orb, cmat


def valid_6v_colors(f1, f2, cmat, no45_bt, grpB, grpC, m=6):
    all6 = (1 << m) - 1
    for c, a, b, m2 in no45_bt:
        x1, x2, y1, y2 = f1[c], f1[a], f2[c], f2[b]
        if ((m2 >> x1) & 1) or ((m2 >> x2) & 1) or ((m2 >> y1) & 1) or ((m2 >> y2) & 1):
            continue
        if len({x1, x2, y1, y2}) == 4:
            return 0
    forb = 0
    for k in range(4):
        if f1[k] == f2[k]:
            forb |= (1 << f1[k])
    if forb == all6:
        return 0
    for c, m3 in grpB:
        if f1[c] != f2[c] and not ((m3 >> f1[c]) & 1) and not ((m3 >> f2[c]) & 1):
            forb |= (all6 & ~(m3 | (1 << f1[c]) | (1 << f2[c])))
    if forb == all6:
        return 0
    for a, b, d, cab in grpC:
        u1, u2, u3, u4 = f1[a], f1[b], f1[d], f2[d]
        if u1 != cab and u2 != cab and u3 != cab and u4 != cab and len({u1, u2, u3, u4}) == 4:
            forb |= (all6 & ~((1 << cab) | (1 << u1) | (1 << u2) | (1 << u3) | (1 << u4)))
        v1, v2, v3, v4 = f2[a], f2[b], f2[d], f1[d]
        if v1 != cab and v2 != cab and v3 != cab and v4 != cab and len({v1, v2, v3, v4}) == 4:
            forb |= (all6 & ~((1 << cab) | (1 << v1) | (1 << v2) | (1 << v3) | (1 << v4)))
    return all6 & ~forb


def main():
    t0 = time.time()
    print("=== Wave 6b Diagnostic: Bowtie (m=6) & M=0 — Root #14 (0,1,2,2,1,0) Coupled 30x30 6v PSD ===")
    valid_flags, orb_lists, flag_to_orb, cmat = enumerate_root14_flags_and_orbits(6)
    nf = len(valid_flags)
    no = len(orb_lists)
    print(f"  Root #14: {nf} Bowtie-free M=0 5v flags, {no} Aut-orbits ({time.time()-t0:.2f}s)")

    no45_bt = []
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a, b in itertools.permutations(others, 2):
            if cmat[c][a] != cmat[c][b]:
                no45_bt.append((c, a, b, (1 << cmat[c][a]) | (1 << cmat[c][b])))
    grpB = []
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a, b in itertools.combinations(others, 2):
            c1, c2, c3 = cmat[c][a], cmat[c][b], cmat[a][b]
            if c1 != c2 and c2 != c3 and c1 != c3:
                grpB.append((c, (1 << c1) | (1 << c2) | (1 << c3)))
    grpC = [(a, b, d, cmat[a][b]) for a, b in itertools.combinations(range(4), 2) for d in range(4) if d != a and d != b]

    compat_cnt = np.zeros((no, no), dtype=np.int64)
    compat_c_sum = np.zeros((no, no), dtype=np.int64)
    pair_ok = np.zeros((no, no), dtype=bool)
    all_orbits = fc.enumerate_k5_orbits(6)
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, fc.TARGET_GRAPHS["Bowtie"])]
    N_T = len(bf_orbits)
    m0_mask = np.zeros(N_T, dtype=bool)
    K4_vec = np.zeros(N_T)
    W33_vec = np.zeros(N_T)
    for ti, col5 in enumerate(bf_orbits):
        m_cnt = sum(1 for e1, e2, e3 in br.bmd.TRI5_EDGES if col5[e1] == col5[e2] == col5[e3])
        m0_mask[ti] = (m_cnt == 0)
        K4_vec[ti] = 1.0 if fc.has_rainbow_subgraph(col5, fc.TARGET_GRAPHS["K4"]) else 0.0
        W33_vec[ti] = bcs.is_wcut_33(col5)
    m0_idx = np.where(m0_mask)[0]
    n_m0 = len(m0_idx)

    C_glue = np.zeros((no, n_m0), dtype=np.float64)
    flag_to_oi_dict = {valid_flags[fi]: flag_to_orb[fi] for fi in range(nf)}
    subs4 = [tuple(s) for s in itertools.combinations(range(5), 4)]
    for p_idx, ti in enumerate(m0_idx):
        col5 = bf_orbits[ti]
        c5 = [[0] * 5 for _ in range(5)]
        for ei, (u, v) in enumerate(fc.EDGES5):
            c5[u][v] = c5[v][u] = col5[ei]
        for s in subs4:
            v_ext = [x for x in range(5) if x not in s][0]
            sub_col = tuple(c5[s[u]][s[v]] for u, v in br.EDGES4)
            if br.canon_k4(sub_col) != ROOT14:
                continue
            for perm, emap in zip(br.PERMS4, br.PERM4_EMAP):
                cmap = {}
                ok = True
                for i in range(6):
                    a, b = sub_col[i], ROOT14[emap[i]]
                    if a in cmap:
                        if cmap[a] != b:
                            ok = False
                            break
                    else:
                        if b in cmap.values():
                            ok = False
                            break
                        cmap[a] = b
                if ok:
                    free_pool = [3, 4, 5]
                    fi = 0
                    fl = [0] * 4
                    for i in range(4):
                        cc = c5[s[i]][v_ext]
                        nc = cmap.get(cc)
                        if nc is None:
                            nc = free_pool[fi]
                            fi += 1
                            cmap[cc] = nc
                        fl[perm[i]] = nc
                    oi = flag_to_oi_dict[tuple(fl)]
                    C_glue[oi, p_idx] += 1.0 / 5.0
                    break
    rho14_vec = C_glue.sum(axis=0)

    t1 = time.time()
    n_compat_pairs = 0
    for oi in range(no):
        f1 = valid_flags[orb_lists[oi][0]]
        for oj in range(oi, no):
            tot_c = 0
            tot_p = 0
            for fj in orb_lists[oj]:
                f2 = valid_flags[fj]
                mask = valid_6v_colors(f1, f2, cmat, no45_bt, grpB, grpC)
                if mask:
                    tot_p += 1
                    tot_c += mask.bit_count()
            if tot_p > 0:
                pair_ok[oi, oj] = pair_ok[oj, oi] = True
                compat_cnt[oi, oj] = compat_cnt[oj, oi] = tot_p
                compat_c_sum[oi, oj] = compat_c_sum[oj, oi] = tot_c
                n_compat_pairs += 1
    zero_pairs = no * (no + 1) // 2 - n_compat_pairs
    print(f"  30x30 orbit pairs: {n_compat_pairs}/{no*(no+1)//2} compatible, {zero_pairs} ZERO pairs ({time.time()-t1:.2f}s)")
    deg_hist = collections.Counter(int(pair_ok[oi].sum()) for oi in range(no))
    print(f"  Orbit compatibility degree histogram (out of {no}): {sorted(deg_hist.items())}")

    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    red_data = {}
    s5_by_block = {}
    for bname in ("v1", "mono", "bi", "rain"):
        pair_mat, orbit_sizes, S5, _, _ = bcs.get_block_mats(model, bname)
        red_data[bname] = bcs.wedderburn_reduce_block(pair_mat, orbit_sizes, bname)
        s5_by_block[bname] = S5.astype(np.float64)
    A_eq, b_eq, _ = bcs.make_indep_eq(A_bal, m0_idx)

    def solve_problem(obj_vec_full, sense, couple_root14=False):
        p = cp.Variable(n_m0, nonneg=True)
        cons = [A_eq @ p == b_eq]
        for bname, rinfo in red_data.items():
            S_sub = s5_by_block[bname][m0_idx, :]
            for blk in rinfo["blocks"]:
                k = blk["k"]
                Map_mat = blk["B_cols"] @ S_sub.T
                Map_sp = sp.csc_matrix(np.where(np.abs(Map_mat) > 1e-14, Map_mat, 0.0))
                if k == 1:
                    cons.append((Map_sp @ p) >= 0)
                else:
                    M_expr = cp.reshape(Map_sp @ p, (k, k), order="C")
                    cons.append(0.5 * (M_expr + M_expr.T) >> 0)
        if couple_root14:
            X = cp.Variable((no, no), symmetric=True)
            cons.append(X >> 0)
            cons.append(X >= 0)
            for oi in range(no):
                for oj in range(oi, no):
                    if not pair_ok[oi, oj]:
                        cons.append(X[oi, oj] == 0)
            cons.append(cp.sum(X, axis=1) == C_glue @ p)
        if sense == "min":
            obj = cp.Minimize(obj_vec_full[m0_idx] @ p)
        else:
            obj = cp.Maximize(obj_vec_full[m0_idx] @ p)
        prob = cp.Problem(obj, cons)
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8, max_iter=200)
        return prob.status, prob.value

    rho14_full = np.zeros(N_T)
    rho14_full[m0_idx] = rho14_vec
    nonW33_vec = 1.0 - W33_vec

    print("\n--- Coupled (Flag5+PSD + Root #14 30x30 6v PSD) vs Uncoupled Baseline ---")
    for name, vec in [("K4", K4_vec), ("nonW33", nonW33_vec), ("root14", rho14_full)]:
        st_u_lo, v_u_lo = solve_problem(vec, "min", couple_root14=False)
        st_u_hi, v_u_hi = solve_problem(vec, "max", couple_root14=False)
        st_c_lo, v_c_lo = solve_problem(vec, "min", couple_root14=True)
        st_c_hi, v_c_hi = solve_problem(vec, "max", couple_root14=True)
        print(f"  {name:7s}: UNCOUPLED [{v_u_lo:.6f}, {v_u_hi:.6f}] ({st_u_lo}/{st_u_hi})")
        print(f"           COUPLED14 [{v_c_lo:.6f}, {v_c_hi:.6f}] ({st_c_lo}/{st_c_hi})")
    print(f"\nCompleted in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
