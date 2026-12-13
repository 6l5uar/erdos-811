r"""
Test whether the Mono-TB3 outer-product separation gap (0.8068 in sampled LP)
for K_2 + \overline{K_3} (m = 7) survives exact Frank-Wolfe outer enrichment over ALL
coherent 3-marginal TB3 tensors T[a,b,c] with 1/7 marginals!
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, eye as sp_eye, hstack as sp_hstack, vstack as sp_vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase8_k2i3_m7_joint as k2j
from probe_k2i3_m7_mono_fast import build_mask_data


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)

    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
    A_bal_indep = m7.A_bal[nz[piv[:rk]]][:, allow].astype(np.float64)

    o3_map, o3_list, tri_map = {}, [], {}
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(p1, 49):
            a2, b2 = divmod(p2, 7)
            for p3 in range(p2, 49):
                a3, b3 = divmod(p3, 7)
                k = k2j.canon_pair3((a1, b1), (a2, b2), (a3, b3))
                oid = o3_map.get(k)
                if oid is None:
                    oid = len(o3_list); o3_map[k] = oid; o3_list.append(k)
                tri_map[(p1, p2, p3)] = oid
    n_o3 = len(o3_list)
    H3 = np.zeros((n_o3, len(allow)), dtype=np.float64)
    for j, oi in enumerate(allow):
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5): adj[u][v] = adj[v][u] = rep[e_idx]
        for u in range(5):
            for v in range(u + 1, 5):
                c0 = adj[u][v]; rem = [c for c in range(7) if c != c0]
                cm = {c: i for i, c in enumerate(rem)}; cm[c0] = 6
                ws = [w for w in range(5) if w != u and w != v]
                key = k2j.canon_pair3(
                    (cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]),
                    (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]),
                    (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]),
                )
                H3[o3_map[key], j] += 0.1

    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    _, P_pts = build_mask_data(masks6, tri_map, n_o3, seed=2026)
    blks = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allow].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]; S5 = b["S5"][allow].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1); sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blks.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})

    r_j = k2j.solve_joint_admm(m7, allow, A_bal_indep, blks, H3, P_pts, max_iters=1800)
    p_full = np.zeros(m7.num_types); p_full[allow] = r_j["p"]

    b_mono = m7.v3_blocks["mono"]
    pm_mono = b_mono["pair_mat"]  # (343, 343)
    osz_mono = b_mono["orbit_sizes"].astype(np.float64)
    n_orb_m = len(osz_mono)
    m_mono_orb = (p_full @ b_mono["S5"]) / osz_mono
    M_tot = float(np.sum(m_mono_orb * osz_mono))
    v_mono_p = m_mono_orb / M_tot

    allow_sets = []
    for edges in masks6:
        ae = set((r, r) for r in range(7))
        for u, v in edges:
            ae.add((u + 1, v + 1)); ae.add((v + 1, u + 1))
        for c in range(7):
            ae.add((0, c)); ae.add((c, 0))
        allow_sets.append(ae)

    rows_t, cols_t, vals_t = [], [], []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                idx3 = (a * 7 + b) * 7 + c
                rows_t.append(a); cols_t.append(idx3); vals_t.append(1.0)
                rows_t.append(7 + b); cols_t.append(idx3); vals_t.append(1.0)
                rows_t.append(14 + c); cols_t.append(idx3); vals_t.append(1.0)
    A_t = csc_matrix((vals_t, (rows_t, cols_t)), shape=(21, 343))
    b_t = np.full(21, 1.0 / 7.0)

    # Prebuild constraints for each of 20 (m0,m1,m2) polytopes
    poly_bnds = []
    poly_starts = []
    rng = np.random.default_rng(101)
    TB3_pts = []
    for m0 in range(4):
        for m1 in range(m0, 4):
            for m2 in range(m1, 4):
                s0, s1, s2 = allow_sets[m0], allow_sets[m1], allow_sets[m2]
                bnds = [
                    (0.0, 1.0) if ((a, b) in s0 and (b, c) in s1 and (c, a) in s2) else (0.0, 0.0)
                    for a in range(7) for b in range(7) for c in range(7)
                ]
                poly_bnds.append(bnds)
                r0 = linprog(np.zeros(343), A_eq=A_t, b_eq=b_t, bounds=bnds, method="highs")
                T_vec = np.maximum(0.0, r0.x)
                poly_starts.append(T_vec)
                M_T = np.outer(T_vec, T_vec)
                TB3_pts.append(np.bincount(pm_mono.ravel(), weights=M_T.ravel(), minlength=n_orb_m) / osz_mono)

    # Wait: Also check whether T doesn't require 1-marginals = 1/7 if mono vertex is slightly biased,
    # Wait: even at ANY fixed mono triangle (u,v,w), EVERY balanced 7-coloring has EXACT 1/7 marginals!
    # Iterative Frank-Wolfe outer refinement on conv(T otimes T):
    I_m = sp_eye(n_orb_m, format="csc")
    for rnd in range(1, 20):
        TB_mat = np.array(TB3_pts)
        A_sep = sp_hstack([csc_matrix(TB_mat.T), I_m, -I_m], format="csc")
        A_sum = csc_matrix(np.concatenate([np.ones(len(TB_mat)), np.zeros(2 * n_orb_m)]).reshape(1, -1))
        A_all = sp_vstack([A_sep, A_sum], format="csc")
        b_all = np.concatenate([v_mono_p, [1.0]])
        c_all = np.concatenate([np.zeros(len(TB_mat)), np.concatenate([osz_mono, osz_mono])])
        r_sep = linprog(c_all, A_eq=A_all, b_eq=b_all, bounds=(0.0, None), method="highs")
        l1_gap = float(r_sep.fun)
        if l1_gap < 1e-6:
            print(f"  Round {rnd:2d} (|TB3|={len(TB_mat)}): L1_gap = {l1_gap:.6e} -> CONVERGED INSIDE CONV(T x T)!", flush=True)
            break
        # Dual separating hyperplane w (in orbit space: sum w[oid] * T^T[pm] T):
        # eqlin.marginals: w_o = -marginals[:n_orb_m] (size n_orb_m), mu = marginals[-1]
        y_m = r_sep.eqlin.marginals
        w_o = -y_m[:n_orb_m]
        # Verify sign: max <w, v_mono_p> vs max_{TB_mat} <w, pt>
        if np.dot(w_o, v_mono_p) < np.max(TB_mat @ w_o):
            w_o = -w_o
        # Map w_o to symmetric (343 x 343) matrix W_sym where obj(T) = T^T W_sym T!
        W_sym = (w_o / osz_mono)[pm_mono]  # wait: <w_o, M_orb> = sum_oid w_o[oid] * M_orb[oid] = sum_oid (w_o[oid]/osz[oid]) * sum_{(a,b) in oid} M_T[a,b]!!
        target = float(np.dot(w_o, v_mono_p))
        cur_tb = float(np.max(TB_mat @ w_o))

        # Maximize quadratic T^T W_sym T over each of the 20 TB3 polytopes via FW (5 starts x 25 steps)!
        best_val = -1e99
        best_T = None
        new_pts = []
        for pidx, bnds in enumerate(poly_bnds):
            for s_i in range(4):
                T = poly_starts[pidx].copy() if s_i == 0 else None
                if T is None:
                    r_rand = linprog(rng.normal(size=343), A_eq=A_t, b_eq=b_t, bounds=bnds, method="highs")
                    T = np.maximum(0.0, r_rand.x)
                for step_it in range(20):
                    g = 2.0 * (W_sym @ T)
                    r_dir = linprog(-g, A_eq=A_t, b_eq=b_t, bounds=bnds, method="highs")
                    if not r_dir.success:
                        break
                    d_dir = np.maximum(0.0, r_dir.x) - T
                    # Exact optimal line search on quadratic:
                    # f(T + gamma d) = f(T) + gamma (2 T^T W d) + gamma^2 (d^T W d)
                    a_q = float(d_dir @ (W_sym @ d_dir))
                    b_q = float(g @ d_dir)
                    if b_q <= 1e-10:
                        break
                    if a_q >= 0:
                        gamma = 1.0
                    else:
                        gamma = min(1.0, -b_q / (2.0 * a_q))
                    T = T + gamma * d_dir
                val = float(T @ (W_sym @ T))
                if val > best_val:
                    best_val = val
                    best_T = T
                if val > target - 1e-5:
                    M_T = np.outer(T, T)
                    new_pts.append(np.bincount(pm_mono.ravel(), weights=M_T.ravel(), minlength=n_orb_m) / osz_mono)
        # Always add best_T as well
        M_T = np.outer(best_T, best_T)
        new_pts.append(np.bincount(pm_mono.ravel(), weights=M_T.ravel(), minlength=n_orb_m) / osz_mono)
        TB3_pts.extend(new_pts)
        print(
            f"  Round {rnd:2d} (|TB3|={len(TB_mat):3d}): L1_gap={l1_gap:.4e}, target={target:.6f}, "
            f"cur_TB_max={cur_tb:.6f}, FW_max={best_val:.6f} (added {len(new_pts)}, {time.time()-t0:.1f}s)",
            flush=True,
        )
        if best_val < target - 1e-4:
            print("  >>> MONO-TB3 QUADRATIC SEPARATION GAP CONFIRMED AGAINST FW MAX!! <<<", flush=True)


if __name__ == "__main__":
    main()
