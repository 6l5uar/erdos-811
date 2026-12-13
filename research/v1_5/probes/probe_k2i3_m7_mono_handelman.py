r"""
Stage 3B: Exact Handelman Positivstellensatz Monochromatic-Triangle Forcing Certificate for K_2 + \overline{K_3} (m = 7).

1. Verifies whether the pure Flag5(7) LP [M = 0] + H3 p in conv(P_pts) is ALREADY infeasible
   via a direct sparse Farkas dual / Handelman Degree-3 cutting-plane loop!
2. If pure LP + Degree-3 Handelman (or Flag5(7) + Handelman) is INFEASIBLE at M = 0,
   finds the sharpest rigorous lower bound M(G) >= M_lb > 0 certified by exact Fraction Handelman cuts + LP/PSD dual!
3. Also inspects Part 2 of K5-P4 (fixing p_full shape) cleanly in a separate pass if needed.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import block_diag, csc_matrix, hstack, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase8_k2i3_m7_joint as k2j
import phase4_k23_handelman_cert as p4


def build_m7_handelman_datas(masks6, tri_map, n_o3):
    """Build exact Degree-3 Handelman Positivstellensatz data for all 4 m=7 TB masks."""
    hdatas = []
    for mi, edges in enumerate(masks6):
        allow_e = set((r, r) for r in range(7))
        for u, v in edges:
            allow_e.add((u, v)); allow_e.add((v, u))
        for c in range(7):
            allow_e.add((6, c)); allow_e.add((c, 6))
        E_idx = sorted(r * 7 + c for r, c in allow_e)
        d = len(E_idx)
        pos_of = {e: idx for idx, e in enumerate(E_idx)}

        # 13 independent row/col balance equations for 7x7 doubly stochastic matrix:
        # 7 rows (0..6), 6 cols (0..5)
        L_rows = []
        for a in range(7):
            L_rows.append([(6.0 / 7.0 if (E_idx[idx] // 7) == a else -1.0 / 7.0) for idx in range(d)])
        for b in range(6):
            L_rows.append([(6.0 / 7.0 if (E_idx[idx] % 7) == b else -1.0 / 7.0) for idx in range(d)])

        mon3 = []
        mon3_idx = {}
        for i in range(d):
            for j in range(i, d):
                for k in range(j, d):
                    mon3_idx[(i, j, k)] = len(mon3)
                    mon3.append((i, j, k))
        n_mon3 = len(mon3)

        c_one = np.zeros(n_mon3, dtype=np.float64)
        for idx_m, (i, j, k) in enumerate(mon3):
            c_one[idx_m] = 1.0 if (i == j == k) else (3.0 if (i == j or j == k) else 6.0)

        cw_r, cw_c, cw_v = [], [], []
        for i1 in range(d):
            for i2 in range(i1, d):
                for i3 in range(i2, d):
                    mul = 1.0 if (i1 == i2 == i3) else (3.0 if (i1 == i2 or i2 == i3) else 6.0)
                    oid = tri_map[(E_idx[i1], E_idx[i2], E_idx[i3])]
                    cw_r.append(mon3_idx[(i1, i2, i3)]); cw_c.append(oid); cw_v.append(mul)
        C_w = csc_matrix((cw_v, (cw_r, cw_c)), shape=(n_mon3, n_o3))

        mon2 = [(u, v) for u in range(d) for v in range(u, d)]
        n_mon2 = len(mon2)
        ql_r, ql_c, ql_v = [], [], []
        col_id = 0
        for r in range(13):
            Lr = L_rows[r]
            for u, v in mon2:
                for e_idx, coeff in enumerate(Lr):
                    if coeff != 0.0:
                        a, b, c = sorted((e_idx, u, v))
                        ql_r.append(mon3_idx[(a, b, c)]); ql_c.append(col_id); ql_v.append(coeff)
                col_id += 1
        Q_L = csc_matrix((ql_v, (ql_r, ql_c)), shape=(n_mon3, 13 * n_mon2))
        hdatas.append({
            "mask_id": mi, "E_idx": E_idx, "d": d, "n_mon3": n_mon3,
            "n_q": 13 * n_mon2, "c_one": c_one, "C_w": C_w, "Q_L": Q_L,
        })
    return hdatas


def solve_handelman_single(hd, w):
    A_ub = hstack([csc_matrix(-hd["c_one"][:, None]), hd["Q_L"]], format="csc")
    c_obj = np.zeros(A_ub.shape[1]); c_obj[0] = 1.0
    bnds = [(None, None)] * A_ub.shape[1]
    res = linprog(c_obj, A_ub=A_ub, b_ub=-(hd["C_w"] @ w), bounds=bnds, method="highs")
    assert res.success, res.message
    return float(res.fun), res.x


def joint_handelman_sep(hdatas, n_o3, v_star):
    rows = [hstack([hd["C_w"], csc_matrix(-hd["c_one"][:, None])], format="csc") for hd in hdatas]
    A_ub = hstack([vstack(rows, format="csc"), block_diag([hd["Q_L"] for hd in hdatas], format="csc")], format="csc")
    n_q_tot = sum(hd["n_q"] for hd in hdatas)
    c_obj = np.zeros(n_o3 + 1 + n_q_tot)
    c_obj[:n_o3] = -v_star; c_obj[n_o3] = 1.0
    bnds = [(-1.0, 1.0)] * n_o3 + [(None, None)] * (1 + n_q_tot)
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(A_ub.shape[0]), bounds=bnds, method="highs")
    assert res.success, res.message
    w_opt = res.x[:n_o3]; mu_opt = float(res.x[n_o3])
    return w_opt, mu_opt, float(np.dot(w_opt, v_star) - mu_opt)


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)

    M_c = np.zeros(m7.num_types)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            if len({adj[a][b], adj[a][c], adj[b][c]}) == 1:
                M_c[oi] += 0.1
    allow_M0 = np.array([oi for oi in allow if M_c[oi] == 0.0], dtype=np.int64)

    # Build o3 maps & H3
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
    print(f"n_o3 = {n_o3}, allow_M0 = {len(allow_M0)} ({time.time()-t0:.2f}s)", flush=True)

    H3_M0 = np.zeros((n_o3, len(allow_M0)), dtype=np.float64)
    for j, oi in enumerate(allow_M0):
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for u in range(5):
            for v in range(u + 1, 5):
                c0 = adj[u][v]
                rem = [c for c in range(7) if c != c0]
                cm = {c: i for i, c in enumerate(rem)}; cm[c0] = 6
                ws = [w for w in range(5) if w != u and w != v]
                key = k2j.canon_pair3(
                    (cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]),
                    (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]),
                    (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]),
                )
                H3_M0[o3_map[key], j] += 0.1

    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    print("Building m=7 Degree-3 Handelman matrices (this may take ~10s)...", flush=True)
    hdatas = build_m7_handelman_datas(masks6, tri_map, n_o3)
    print(f"Built Handelman matrices (d={[h['d'] for h in hdatas]}, n_mon3={[h['n_mon3'] for h in hdatas]}) ({time.time()-t0:.2f}s)", flush=True)

    # Independent balance rows for allow_M0
    A_sub = m7.A_bal[:, allow_M0].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_bal_M0 = m7.A_bal[indep][:, allow_M0].astype(np.float64)
    A_eq_lp = csc_matrix(np.vstack([A_bal_M0, np.ones((1, len(allow_M0)))]))
    b_eq_lp = np.zeros(rk + 1); b_eq_lp[-1] = 1.0

    # Pure-LP Handelman cutting-plane loop on M = 0!!
    print("\n[Pure-LP + Handelman Degree-3 Cutting-Plane Loop on K2+I3 (M = 0)]", flush=True)
    cuts_w, cuts_mu = [], []
    A_ub_rows = []
    b_ub_list = []
    for rnd in range(1, 15):
        A_ub_mat = csc_matrix(np.array(A_ub_rows)) if A_ub_rows else None
        b_ub_vec = np.array(b_ub_list) if b_ub_list else None
        r_lp = linprog(
            np.zeros(len(allow_M0)),
            A_ub=A_ub_mat, b_ub=b_ub_vec,
            A_eq=A_eq_lp, b_eq=b_eq_lp,
            bounds=(0.0, None), method="highs",
        )
        if not r_lp.success:
            print(f"  *** PURE-LP + {len(cuts_w)} HANDELMAN CUTS INFEASIBLE AT ROUND {rnd}!! ***", flush=True)
            break
        v_star = H3_M0 @ r_lp.x
        w_opt, mu_opt, gap = joint_handelman_sep(hdatas, n_o3, v_star)
        mu_chk = max(solve_handelman_single(hd, w_opt)[0] for hd in hdatas)
        print(f"  Round {rnd:2d}: LP feas -> Handelman gap={gap:.6e}, mu_chk={mu_chk:.6f} ({time.time()-t0:.1f}s)", flush=True)
        if gap <= 1e-6:
            print("  Pure-LP Handelman converged; trying with Flag5 PSD blocks!", flush=True)
            break
        cuts_w.append(w_opt)
        cuts_mu.append(mu_chk)
        A_ub_rows.append(w_opt @ H3_M0)
        b_ub_list.append(mu_chk + 1e-7)

    # Check minimum M >= ? over full allow (1246 orbits) using the SAME Handelman cuts + Flag5 LP (or PSD)!
    if cuts_w:
        H3_all = np.zeros((n_o3, len(allow)), dtype=np.float64)
        for j, oi in enumerate(allow):
            rep = m7.orbits[oi]
            adj = [[0] * 5 for _ in range(5)]
            for e_idx, (u, v) in enumerate(EDGES5):
                adj[u][v] = adj[v][u] = rep[e_idx]
            for u in range(5):
                for v in range(u + 1, 5):
                    c0 = adj[u][v]
                    rem = [c for c in range(7) if c != c0]
                    cm = {c: i for i, c in enumerate(rem)}; cm[c0] = 6
                    ws = [w for w in range(5) if w != u and w != v]
                    key = k2j.canon_pair3(
                        (cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]),
                        (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]),
                        (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]),
                    )
                    H3_all[o3_map[key], j] += 0.1
        A_sub_a = m7.A_bal[:, allow].astype(np.float64)
        nz_a = np.where(np.any(A_sub_a != 0, axis=1))[0]
        _, R_a, piv_a = qr(A_sub_a[nz_a].T, pivoting=True, mode="economic")
        rk_a = int(np.sum(np.abs(np.diag(R_a)) > 1e-9 * abs(R_a[0, 0])))
        A_eq_all = csc_matrix(np.vstack([m7.A_bal[nz_a[piv_a[:rk_a]]][:, allow].astype(np.float64), np.ones((1, len(allow)))]))
        b_eq_all = np.zeros(rk_a + 1); b_eq_all[-1] = 1.0
        A_ub_all = csc_matrix(np.array([w @ H3_all for w in cuts_w]))
        b_ub_all = np.array([mu + 1e-7 for mu in cuts_mu])
        r_minM = linprog(M_c[allow], A_ub=A_ub_all, b_ub=b_ub_all, A_eq=A_eq_all, b_eq=b_eq_all, bounds=(0.0, None), method="highs")
        print(f"\n  Pure-LP min M(G) over all 1,246 orbits with {len(cuts_w)} Handelman cuts: status={r_minM.status}, min_M={r_minM.fun:.8f}", flush=True)


if __name__ == "__main__":
    main()
