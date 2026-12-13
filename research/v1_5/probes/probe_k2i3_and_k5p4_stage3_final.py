r"""
True FW-Oracle + Flag5(7) PSD Audit on K_2 + \overline{K_3} (M = 0) and K_5 - P_4 (X-Ray + v2).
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
from scipy.sparse import csc_matrix, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4
import phase8_k2i3_m7_joint as k2j
from probe_k2i3_m7_mono_fast import build_mask_data, fw_max, eval_bernstein_max, handelman_single


def indep_balance(m7, sub):
    A_sub = m7.A_bal[:, sub].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
    A_bal = m7.A_bal[nz[piv[:rk]]][:, sub].astype(np.float64)
    A_eq = np.vstack([A_bal, np.ones((1, len(sub)))])
    b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
    return A_bal, A_eq, b_eq


def make_blks(m7, sub, names):
    blks = []
    for bname in names:
        if bname == "v1":
            S5 = m7.S5_v1[sub].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]; S5 = b["S5"][sub].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blks.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})
    return blks


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    M_c = np.zeros(m7.num_types); B_c = np.zeros(m7.num_types); R_c = np.zeros(m7.num_types)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            ln = len({adj[a][b], adj[a][c], adj[b][c]})
            if ln == 1: M_c[oi] += 0.1
            elif ln == 2: B_c[oi] += 0.1
            else: R_c[oi] += 0.1

    # 1. K2+I3 (M=0) with iterative FW + Flag5(7) ADMM cutting-plane loop!
    print("[Part 1: K2 + I3 (M = 0) with Exact Iterative FW + Flag5(7) PSD]", flush=True)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow_k2 = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)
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
    infos, P_pts = build_mask_data(masks6, tri_map, n_o3, seed=202612)
    A_bal_M0, A_eq_M0, b_eq_M0 = indep_balance(m7, allow_M0)
    blks_M0 = make_blks(m7, allow_M0, ("v1", "mono", "bi", "rain"))

    # Add 50-dirichlet mixes per mask (using ALL B points, not <= 6!) so P_pts spans full convex hull!
    rng = np.random.default_rng(777)
    extra = []
    for inf in infos:
        B = inf["B"]
        for a in (0.1, 0.5, 1.0, 3.0):
            for _ in range(150):
                V = rng.dirichlet(np.full(len(B), a)) @ B
                W = V[inf["t_e1"]] * V[inf["t_e2"]] * V[inf["t_e3"]] * inf["t_mul"]
                extra.append(np.bincount(inf["t_oid"], weights=W, minlength=n_o3))
    P_cur = np.vstack([P_pts, np.array(extra)])
    print(f"  Enriched P_cur={P_cur.shape} ({time.time()-t0:.2f}s)", flush=True)

    # First check joint LP on enriched P_cur, then joint PSD ADMM!
    cuts_A, cuts_b = [], []
    for rnd in range(1, 6):
        r_j = k2j.solve_joint_admm(m7, allow_M0, A_bal_M0, blks_M0, H3_M0, P_cur, max_iters=1200)
        print(f"  Joint ADMM Round {rnd} (|P|={len(P_cur)}): status={r_j['status']} worst_eig={r_j['worst_eig']:.2e} dual_max={r_j.get('dual_max')}", flush=True)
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
            print(f"    FW max over true masks = {max(fw_vals):.6f} vs mu_master = {mu_m:.6f}", flush=True)
            if max(fw_vals) > mu_m + 1e-6:
                P_cur = np.vstack([P_cur, np.array(new_pts)])
            else:
                bern_max = max(eval_bernstein_max(inf, w_m) for inf in infos)
                hand_max = max(handelman_single(inf, w_m, n_o3) for inf in infos)
                print(f"    REAL INFEASIBILITY CHECK: bern={bern_max:.6f}, hand={hand_max:.6f}, mu_m={mu_m:.6f}", flush=True)
                break

    # 2. K_5 - P_4 (m = 7) X-Ray & +v2 block check
    print("\n[Part 2: K_5 - P_4 (m = 7) X-Ray & +v2 Block Check]", flush=True)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    allow_k5 = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)], dtype=np.int64)
    _, A_eq_k5, b_eq_k5 = indep_balance(m7, allow_k5)
    blks_k5 = make_blks(m7, allow_k5, ("v1", "mono", "bi", "rain"))
    r_k5 = p4.solve_admm_strict(m7, allow_k5, A_eq_k5, b_eq_k5, blks_k5, max_iters=1000)
    if r_k5["status"] == "FEASIBLE":
        p_full = r_k5["p"]; p_pos = p_full[allow_k5]
        print(f"  K5-P4 p*: M={np.dot(M_c, p_full):.5f}, B={np.dot(B_c, p_full):.5f}, R={np.dot(R_c, p_full):.5f}, active(>1e-4)={int(np.sum(p_pos>1e-4))}", flush=True)
        for ti in np.argsort(-p_pos)[:8]:
            oi = allow_k5[ti]
            print(f"    w={p_pos[ti]:.5f} M={M_c[oi]:.1f} B={B_c[oi]:.1f} R={R_c[oi]:.1f} orb={m7.orbits[oi]}", flush=True)
        for bname in ("v1", "mono", "bi", "rain"):
            Gm = m7.moment_matrix(bname, p_full)
            ev = np.linalg.eigvalsh(Gm)
            print(f"    Block {bname:4s} ({Gm.shape[0]:3d}): rank(>1e-5)={int(np.sum(ev > 1e-5)):3d}, top5={np.round(ev[-5:], 5)}", flush=True)

    k2j.build_v2_block(m7)
    blks_k5_v2 = make_blks(m7, allow_k5, ("v1", "v2", "mono", "bi", "rain"))
    r_k5_v2 = p4.solve_admm_strict(m7, allow_k5, A_eq_k5, b_eq_k5, blks_k5_v2, max_iters=1200)
    print(f"  K5-P4 (+v2): status={r_k5_v2['status']} worst_eig={r_k5_v2.get('worst_eig'):.2e} dual_max={r_k5_v2.get('dual_max')}", flush=True)


if __name__ == "__main__":
    main()
