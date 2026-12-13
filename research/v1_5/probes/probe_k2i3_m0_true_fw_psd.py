r"""
Quick check: K2 + I3 (M = 0) with Flag5(7) PSD starting from LP-feasible FW-enriched P_cur.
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
from scipy.sparse import csc_matrix, eye as sp_eye, hstack, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase8_k2i3_m7_joint as k2j
from probe_k2i3_m7_mono_fast import build_mask_data, fw_max, eval_bernstein_max, handelman_single
from probe_k2i3_and_k5p4_stage3_final import indep_balance, make_blks


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow_k2 = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)
    M_c = np.zeros(m7.num_types)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            if len({adj[a][b], adj[a][c], adj[b][c]}) == 1:
                M_c[oi] += 0.1
    allow_M0 = np.array([oi for oi in allow_k2 if M_c[oi] == 0.0], dtype=np.int64)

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
    infos, P_cur = build_mask_data(masks6, tri_map, n_o3, seed=2026)
    A_bal_M0, _, _ = indep_balance(m7, allow_M0)
    blks_M0 = make_blks(m7, allow_M0, ("v1", "mono", "bi", "rain"))
    b_joint = np.zeros(A_bal_M0.shape[0] + 2 + n_o3)
    b_joint[A_bal_M0.shape[0]] = 1.0
    b_joint[A_bal_M0.shape[0] + 1] = 1.0
    rng = np.random.default_rng(777)

    # Phase A: Make P_cur LP-feasible via FW
    for it in range(5):
        A_eq_j = hstack([
            vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0)))), csc_matrix((1, len(allow_M0))), csc_matrix(H3_M0)], format="csc"),
            vstack([csc_matrix((A_bal_M0.shape[0], len(P_cur))), csc_matrix((1, len(P_cur))), csc_matrix(np.ones((1, len(P_cur)))), csc_matrix(-P_cur.T)], format="csc"),
        ], format="csc")
        if linprog(np.zeros(A_eq_j.shape[1]), A_eq=A_eq_j, b_eq=b_joint, bounds=(0.0, None), method="highs").success:
            print(f"  Phase A LP FEASIBLE at |P_cur|={len(P_cur)}", flush=True)
            break
        I_s = sp_eye(n_o3, format="csc")
        A_soft = hstack([
            A_eq_j,
            vstack([csc_matrix((A_bal_M0.shape[0] + 2, 2 * n_o3)), hstack([I_s, -I_s])], format="csc"),
        ], format="csc")
        r_soft = linprog(np.concatenate([np.zeros(A_eq_j.shape[1]), np.ones(2 * n_o3)]), A_eq=A_soft, b_eq=b_joint, bounds=(0.0, None), method="highs")
        w_raw = -r_soft.eqlin.marginals[-n_o3:]
        r_p = linprog(w_raw @ H3_M0, A_eq=vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0))))]), b_eq=b_joint[:A_bal_M0.shape[0] + 1], bounds=(0.0, None), method="highs")
        if r_p.fun < np.max(P_cur @ w_raw):
            w_raw = -w_raw
        new_pts = []
        for inf in infos:
            _, fpt = fw_max(inf, w_raw, n_restarts=30, rng=rng)
            W = fpt[inf["t_e1"]] * fpt[inf["t_e2"]] * fpt[inf["t_e3"]] * inf["t_mul"]
            new_pts.append(np.bincount(inf["t_oid"], weights=W, minlength=n_o3))
        P_cur = np.vstack([P_cur, np.array(new_pts)])

    # Phase B: Run Flag5(7) Joint ADMM on LP-feasible P_cur!
    for rnd in range(1, 5):
        r_j = k2j.solve_joint_admm(m7, allow_M0, A_bal_M0, blks_M0, H3_M0, P_cur, max_iters=1500)
        print(f"  Phase B Joint ADMM Round {rnd} (|P|={len(P_cur)}): status={r_j['status']} worst_eig={r_j['worst_eig']:.2e} dual_max={r_j.get('dual_max')}", flush=True)
        if r_j["status"] == "FEASIBLE":
            break
        elif r_j["status"] == "INFEASIBLE":
            w_m = r_j.get("w_master")
            mu_m = r_j.get("mu_master")
            if w_m is None:
                break
            fw_vals = []; new_pts = []
            for inf in infos:
                fv, fpt = fw_max(inf, w_m, n_restarts=30, rng=rng)
                fw_vals.append(fv)
                W = fpt[inf["t_e1"]] * fpt[inf["t_e2"]] * fpt[inf["t_e3"]] * inf["t_mul"]
                new_pts.append(np.bincount(inf["t_oid"], weights=W, minlength=n_o3))
            print(f"    FW max = {max(fw_vals):.6f} vs mu_m = {mu_m:.6f}", flush=True)
            if max(fw_vals) > mu_m + 1e-6:
                P_cur = np.vstack([P_cur, np.array(new_pts)])
            else:
                bern_max = max(eval_bernstein_max(inf, w_m) for inf in infos)
                hand_max = max(handelman_single(inf, w_m, n_o3) for inf in infos)
                print(f"    REAL PSD INFEASIBILITY CHECK: bern={bern_max:.6f}, hand={hand_max:.6f}, mu_m={mu_m:.6f}", flush=True)
                break


if __name__ == "__main__":
    main()
