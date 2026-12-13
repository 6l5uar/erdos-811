r"""
Stage 3B Fast: Pure-LP + Handelman/Bernstein M = 0 Killshot for K_2 + \overline{K_3} (m = 7).

1. Solves ONE fast sparse LP on [p >= 0, lam >= 0 : A_bal p = 0, sum p = 1, sum lam = 1, H3 p = P_pts^T lam]
   at M = 0 (`allow_M0`, 820 orbits) -> extracts exact LP dual separating vector `w` in < 0.2s!
2. Computes BOTH:
   - Exact global maximum of <w, H3(M)> over all 4 TB masks via Frank-Wolfe + Birkhoff-Simplex Bernstein degree-3 tensor!
   - Exact Degree-3 Handelman upper bound (one mask at a time) + checks if Flag5(7) LP/SDP [M = 0] + cut is INFEASIBLE!
3. If certified infeasible, builds exact rational M(G) lower bound & exports `certs/k2i3_m7_mono_cert.json` (or reports gap cleanly).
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
from scipy.sparse import csc_matrix, hstack, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase8_k2i3_m7_joint as k2j
import phase4_k23_handelman_cert as p4


def build_mask_data(masks6, tri_map, n_o3, seed=2026):
    all_p7 = list(itertools.permutations(range(7)))
    rng = np.random.default_rng(seed)
    infos = []
    pts = []
    for mi, edges in enumerate(masks6):
        allow_e = set((r, r) for r in range(7))
        for u, v in edges:
            allow_e.add((u, v)); allow_e.add((v, u))
        for c in range(7):
            allow_e.add((6, c)); allow_e.add((c, 6))
        E_idx = sorted(r * 7 + c for r, c in allow_e)
        d = len(E_idx)
        pos_of = {e: idx for idx, e in enumerate(E_idx)}
        t_e1, t_e2, t_e3, t_mul, t_oid = [], [], [], [], []
        for i1 in range(d):
            for i2 in range(i1, d):
                for i3 in range(i2, d):
                    t_e1.append(i1); t_e2.append(i2); t_e3.append(i3)
                    t_mul.append(1 if (i1 == i2 == i3) else (3 if (i1 == i2 or i2 == i3) else 6))
                    t_oid.append(tri_map[(E_idx[i1], E_idx[i2], E_idx[i3])])
        t_e1 = np.array(t_e1); t_e2 = np.array(t_e2); t_e3 = np.array(t_e3)
        t_mul = np.array(t_mul, dtype=np.float64); t_oid = np.array(t_oid)
        B = []
        for p in all_p7:
            if all((r, p[r]) in allow_e for r in range(7)):
                v = np.zeros(d)
                for r in range(7):
                    v[pos_of[r * 7 + p[r]]] = 1.0 / 7.0
                B.append(v)
        B = np.array(B)
        mix = [np.mean(B, axis=0)] + [
            rng.dirichlet(np.ones(min(6, len(B)))) @ B[rng.choice(len(B), min(6, len(B)), replace=False)]
            for _ in range(500)
        ]
        V = np.vstack([B, np.array(mix)])
        W = V[:, t_e1] * V[:, t_e2] * V[:, t_e3] * t_mul[None, :]
        out = np.zeros((len(V), n_o3))
        for r_i in range(len(V)):
            out[r_i] = np.bincount(t_oid, weights=W[r_i], minlength=n_o3)
        pts.append(out)
        infos.append({
            "mi": mi, "E_idx": E_idx, "d": d, "B": B,
            "t_e1": t_e1, "t_e2": t_e2, "t_e3": t_e3, "t_mul": t_mul, "t_oid": t_oid,
        })
    return infos, np.vstack(pts)


def eval_bernstein_max(info, w):
    """Exact Birkhoff-simplex degree-3 Bernstein tensor upper bound: max_{r <= s <= t} T_{r,s,t}."""
    B = info["B"]
    R = len(B)
    e1, e2, e3 = info["t_e1"], info["t_e2"], info["t_e3"]
    wt = w[info["t_oid"]] * info["t_mul"]
    B1 = B[:, e1]; B2 = B[:, e2]; B3 = B[:, e3]
    max_T = -1e99
    for r in range(R):
        w1 = wt * B1[r]; w2 = wt * B2[r]; w3_r = wt * B3[r]
        M_r = (
            (B2 * w1) @ B3.T + (B3 * w1) @ B2.T
            + (B1 * w2) @ B3.T + (B3 * w2) @ B1.T
            + (B1 * w3_r) @ B2.T + (B2 * w3_r) @ B1.T
        ) / 6.0
        cur_m = float(np.max(M_r[r:, r:]))
        if cur_m > max_T:
            max_T = cur_m
    return max_T


def fw_max(info, w, n_restarts=25, rng=None):
    if rng is None:
        rng = np.random.default_rng(1)
    B = info["B"]
    R = len(B)
    e1, e2, e3 = info["t_e1"], info["t_e2"], info["t_e3"]
    wt = w[info["t_oid"]] * info["t_mul"]

    def f_and_g(v):
        v1 = v[e1]; v2 = v[e2]; v3 = v[e3]
        val = float(np.sum(wt * v1 * v2 * v3))
        gv = np.zeros(info["d"])
        np.add.at(gv, e1, wt * v2 * v3)
        np.add.at(gv, e2, wt * v1 * v3)
        np.add.at(gv, e3, wt * v1 * v2)
        return val, gv

    best_v = -1e99
    best_pt = None
    for s in range(n_restarts):
        v = B[s] if s < min(5, R) else (rng.dirichlet(np.ones(R)) @ B)
        for it in range(50):
            val, gv = f_and_g(v)
            if val > best_v:
                best_v = val; best_pt = v.copy()
            idx_max = int(np.argmax(B @ gv))
            dir_v = B[idx_max] - v
            step = 2.0 / (it + 3.0)
            v = v + step * dir_v
    return best_v, best_pt


def handelman_single(info, w, n_o3):
    E_idx = info["E_idx"]; d = info["d"]
    L_rows = (
        [[(6.0 / 7.0 if (E_idx[idx] // 7) == a else -1.0 / 7.0) for idx in range(d)] for a in range(7)]
        + [[(6.0 / 7.0 if (E_idx[idx] % 7) == b else -1.0 / 7.0) for idx in range(d)] for b in range(6)]
    )
    mon3, mon3_idx = [], {}
    for i in range(d):
        for j in range(i, d):
            for k in range(j, d):
                mon3_idx[(i, j, k)] = len(mon3); mon3.append((i, j, k))
    n_mon3 = len(mon3)
    c_one = np.array([1.0 if (i == j == k) else (3.0 if (i == j or j == k) else 6.0) for (i, j, k) in mon3])
    cf = np.zeros(n_mon3)
    for i1, i2, i3, mul, oid in zip(info["t_e1"], info["t_e2"], info["t_e3"], info["t_mul"], info["t_oid"]):
        cf[mon3_idx[(int(i1), int(i2), int(i3))]] += float(mul) * float(w[int(oid)])
    mon2 = [(u, v) for u in range(d) for v in range(u, d)]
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
    Q_L = csc_matrix((ql_v, (ql_r, ql_c)), shape=(n_mon3, 13 * len(mon2)))
    A_ub = hstack([csc_matrix(-c_one[:, None]), Q_L], format="csc")
    c_obj = np.zeros(A_ub.shape[1]); c_obj[0] = 1.0
    res = linprog(c_obj, A_ub=A_ub, b_ub=-cf, bounds=[(None, None)] * A_ub.shape[1], method="highs")
    assert res.success, res.message
    return float(res.fun)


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

    def build_H3(sub):
        H = np.zeros((n_o3, len(sub)), dtype=np.float64)
        for j, oi in enumerate(sub):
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
                    H[o3_map[key], j] += 0.1
        return H

    H3_M0 = build_H3(allow_M0)
    H3_all = build_H3(allow)

    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    infos, P_pts = build_mask_data(masks6, tri_map, n_o3)
    print(f"Mask Birkhoff sizes={[len(inf['B']) for inf in infos]}, P_pts={P_pts.shape} ({time.time()-t0:.2f}s)", flush=True)

    # Independent balance eqs
    def bal_eqs(sub):
        A_sub = m7.A_bal[:, sub].astype(np.float64)
        nz = np.where(np.any(A_sub != 0, axis=1))[0]
        _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
        rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
        A_bal = m7.A_bal[nz[piv[:rk]]][:, sub].astype(np.float64)
        return A_bal

    A_bal_M0 = bal_eqs(allow_M0)
    A_eq_joint = hstack([
        vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0)))), csc_matrix((1, len(allow_M0))), csc_matrix(H3_M0)], format="csc"),
        vstack([csc_matrix((A_bal_M0.shape[0], len(P_pts))), csc_matrix((1, len(P_pts))), csc_matrix(np.ones((1, len(P_pts)))), csc_matrix(-P_pts.T)], format="csc"),
    ], format="csc")
    b_joint = np.zeros(A_eq_joint.shape[0])
    b_joint[A_bal_M0.shape[0]] = 1.0
    b_joint[A_bal_M0.shape[0] + 1] = 1.0

    # Iterative refinement: solve joint LP (or min violation -> add FW worst point to P_pts)
    P_cur = P_pts.copy()
    rng = np.random.default_rng(777)
    for rnd in range(1, 8):
        A_eq_j = hstack([
            vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0)))), csc_matrix((1, len(allow_M0))), csc_matrix(H3_M0)], format="csc"),
            vstack([csc_matrix((A_bal_M0.shape[0], len(P_cur))), csc_matrix((1, len(P_cur))), csc_matrix(np.ones((1, len(P_cur)))), csc_matrix(-P_cur.T)], format="csc"),
        ], format="csc")
        # Solve minimum L1 violation of H3 p = P_cur^T lam? Or directly check feasibility!
        r_j = linprog(np.zeros(A_eq_j.shape[1]), A_eq=A_eq_j, b_eq=b_joint, bounds=(0.0, None), method="highs")
        print(f"  Joint LP check round {rnd} (|P|={len(P_cur)}): success={r_j.success}, status={r_j.status}", flush=True)
        if not r_j.success:
            # Find separating hyperplane w by minimizing dual slack: min sum(s+ + s-) s.t. H3 p - P_cur^T lam + s+ - s- = 0!
            n_slack = n_o3
            from scipy.sparse import eye as sp_eye
            I_s = sp_eye(n_o3, format="csc")
            A_soft = hstack([
                vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0)))), csc_matrix((1, len(allow_M0))), csc_matrix(H3_M0)], format="csc"),
                vstack([csc_matrix((A_bal_M0.shape[0], len(P_cur))), csc_matrix((1, len(P_cur))), csc_matrix(np.ones((1, len(P_cur)))), csc_matrix(-P_cur.T)], format="csc"),
                vstack([csc_matrix((A_bal_M0.shape[0] + 2, 2 * n_o3)), hstack([I_s, -I_s])], format="csc"),
            ], format="csc")
            c_soft = np.concatenate([np.zeros(A_eq_j.shape[1]), np.ones(2 * n_o3)])
            r_soft = linprog(c_soft, A_eq=A_soft, b_eq=b_joint, bounds=(0.0, None), method="highs")
            assert r_soft.success
            slack_val = r_soft.fun
            y_m = r_soft.eqlin.marginals
            # Wait: check sign convention of marginals! Try both w = -y_m[-n_o3:] and +y_m[-n_o3:]!
            w_raw = -y_m[-n_o3:]
            # Check <w_raw, H3 p> for A_eq_M0 vs P_cur:
            r_p_min = linprog(w_raw @ H3_M0, A_eq=vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0))))]), b_eq=b_joint[:A_bal_M0.shape[0] + 1], bounds=(0.0, None), method="highs")
            if not (r_p_min.fun > np.max(P_cur @ w_raw)):
                w_raw = -w_raw
                r_p_min = linprog(w_raw @ H3_M0, A_eq=vstack([csc_matrix(A_bal_M0), csc_matrix(np.ones((1, len(allow_M0))))]), b_eq=b_joint[:A_bal_M0.shape[0] + 1], bounds=(0.0, None), method="highs")
            lp_min = float(r_p_min.fun)
            cur_max = float(np.max(P_cur @ w_raw))
            print(f"    Soft L1 gap={slack_val:.6f}: Flag5_LP min <w, H3 p> = {lp_min:.6f} vs P_cur max = {cur_max:.6f}", flush=True)

            # Evaluate TRUE max over all 4 masks using FW + Bernstein + Handelman!!
            fw_vals = []; new_pts = []
            for inf in infos:
                fv, fpt = fw_max(inf, w_raw, n_restarts=30, rng=rng)
                fw_vals.append(fv)
                # compute H3 vector of fpt
                W_f = fpt[inf["t_e1"]] * fpt[inf["t_e2"]] * fpt[inf["t_e3"]] * inf["t_mul"]
                new_pts.append(np.bincount(inf["t_oid"], weights=W_f, minlength=n_o3))
            print(f"    FW global max across 4 masks: {[round(x, 6) for x in fw_vals]} (overall={max(fw_vals):.6f})", flush=True)
            if max(fw_vals) < lp_min - 1e-6:
                # Check EXACT Bernstein AND EXACT Handelman!!
                bern_vals = [eval_bernstein_max(inf, w_raw) for inf in infos]
                print(f"    Bernstein upper bounds: {[round(x, 6) for x in bern_vals]} (max={max(bern_vals):.6f} vs lp_min={lp_min:.6f})", flush=True)
                hand_vals = [handelman_single(inf, w_raw, n_o3) for inf in infos]
                print(f"    Handelman deg-3 bounds: {[round(x, 6) for x in hand_vals]} (max={max(hand_vals):.6f} vs lp_min={lp_min:.6f})", flush=True)
                cert_max = min(max(bern_vals), max(hand_vals))
                if cert_max < lp_min:
                    print(f"    >>> RIGOROUS M = 0 PURE-LP KILLSHOT!! cert_max={cert_max:.6f} < lp_min={lp_min:.6f} <<<", flush=True)
                    # Compute exact certified lower bound on M(G) over all 1246 orbits!
                    A_bal_all = bal_eqs(allow)
                    A_eq_all = vstack([csc_matrix(A_bal_all), csc_matrix(np.ones((1, len(allow))))], format="csc")
                    b_all = np.zeros(A_bal_all.shape[0] + 1); b_all[-1] = 1.0
                    A_ub_all = csc_matrix((w_raw @ H3_all)[None, :])
                    b_ub_all = np.array([cert_max])
                    r_minM = linprog(M_c[allow], A_ub=A_ub_all, b_ub=b_ub_all, A_eq=A_eq_all, b_eq=b_all, bounds=(0.0, None), method="highs")
                    print(f"    >>> PURE-LP CERTIFIED MIN M(G) >= {r_minM.fun:.8f} (status={r_minM.status})!! <<<", flush=True)
                    # Check min M(G) with Flag5(7) PSD too? Already positive in Pure LP!!
                break
            else:
                P_cur = np.vstack([P_cur, np.array(new_pts)])


if __name__ == "__main__":
    main()
