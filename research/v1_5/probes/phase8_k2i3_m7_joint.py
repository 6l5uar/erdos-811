r"""
Phase 8 Script 2B (Tier 2A): One-Shot Joint (p, lam) Block-Diagonal ADMM for K2_join_I3 at m = 7.

Tests:
- Config 1: Flag5Model(7) blocks (v1, mono, bi, rain) + H3 p = P_pts^T lam
- Config 2 (if Config 1 is FEASIBLE): adds v2 (49x49 pair-centered symmetric PSD block, n_v2=22)

On INFEASIBLE: extracts exact dual master cut (w_master, mu_master) separating Flag5 from conv(TB)
and verifies single-cut INFEASIBLE via p4.solve_admm_strict. Saves k2i3_m7_master_cut.json.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import sys
import time
import numpy as np
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders")))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def canon_pair3(p1, p2, p3):
    best = None
    pts = (p1, p2, p3)
    for swap_uv in (False, True):
        q = tuple((b, a) for a, b in pts) if swap_uv else pts
        for perm in itertools.permutations(q):
            mp = {6: 6}
            nxt = 0
            seq = []
            for x, y in perm:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                if y not in mp:
                    mp[y] = nxt
                    nxt += 1
                seq.append(mp[x])
                seq.append(mp[y])
            t = tuple(seq)
            if best is None or t < best:
                best = t
    return best


def canon_v2_sym(a1, b1, a2, b2):
    best = None
    for sw in (False, True):
        q = ((b1, a1), (b2, a2)) if sw else ((a1, b1), (a2, b2))
        for p_ord in (q, (q[1], q[0])):
            mp = {0: 0}
            nxt = 1
            seq = []
            for x, y in p_ord:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                if y not in mp:
                    mp[y] = nxt
                    nxt += 1
                seq.append(mp[x])
                seq.append(mp[y])
            t = tuple(seq)
            if best is None or t < best:
                best = t
    return best


def build_v2_block(m7):
    v2_map = {}
    v2_pm = np.zeros((49, 49), dtype=np.int64)
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(49):
            a2, b2 = divmod(p2, 7)
            k = canon_v2_sym(a1, b1, a2, b2)
            if k not in v2_map:
                v2_map[k] = len(v2_map)
            v2_pm[p1, p2] = v2_map[k]
    n_v2 = len(v2_map)
    v2_osz = np.bincount(v2_pm.ravel(), minlength=n_v2).astype(np.float64)
    S5_v2 = np.zeros((m7.num_types, n_v2), dtype=np.float64)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for u in range(5):
            for v in range(u + 1, 5):
                c0 = adj[u][v]
                rem = [c for c in range(7) if c != c0]
                cm = {c: i + 1 for i, c in enumerate(rem)}
                cm[c0] = 0
                ws = [w for w in range(5) if w != u and w != v]
                for w1 in ws:
                    for w2 in ws:
                        if w1 == w2:
                            continue
                        oid = v2_map[canon_v2_sym(cm[adj[u][w1]], cm[adj[v][w1]], cm[adj[u][w2]], cm[adj[v][w2]])]
                        S5_v2[oi, oid] += 1.0 / 60.0
    m7.v3_blocks["v2"] = {"S5": S5_v2, "pair_mat": v2_pm, "orbit_sizes": v2_osz}
    return n_v2


def solve_joint_admm(m7, allow, A_bal_indep, blk_info, H3, P_pts, max_iters=1800):
    n_p = len(allow)
    n_l = len(P_pts)
    n_bal = len(A_bal_indep)
    n_o3 = H3.shape[0]

    # Build joint equality system:
    # rows 0..n_bal-1       : A_bal_indep @ p = 0
    # row  n_bal            : sum(p) = 1
    # row  n_bal+1          : sum(lam) = 1
    # rows n_bal+2..end     : H3 @ p - P_pts.T @ lam = 0
    A_p_raw = np.vstack([A_bal_indep, np.ones((1, n_p)), np.zeros((1, n_p)), H3])
    A_l_raw = np.vstack([np.zeros((n_bal + 1, n_l)), np.ones((1, n_l)), -P_pts.T])
    b_raw = np.zeros(A_p_raw.shape[0])
    b_raw[n_bal] = 1.0
    b_raw[n_bal + 1] = 1.0

    # Keep linearly independent rows via pivoted QR on [A_p_raw, A_l_raw].T (or full rank rows)
    rn = np.sqrt(np.sum(A_p_raw ** 2, axis=1) + np.sum(A_l_raw ** 2, axis=1))
    rn[rn == 0] = 1.0
    Ap_n = A_p_raw / rn[:, None]
    Al_n = A_l_raw / rn[:, None]
    b_n = b_raw / rn
    _, R_qr, piv = qr(np.hstack([Ap_n, Al_n]).T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-10 * dg[0]))
    indep = np.sort(piv[:rk])
    Ap_s = Ap_n[indep]
    Al_s = Al_n[indep]
    b_s = b_n[indep]

    rho_p, rho_m, alpha = 1.0, 1.0, 1.6
    H_p = rho_p * np.eye(n_p)
    for b in blk_info:
        H_p += rho_m * ((b["S5_sc"] / b["osizes"][None, :]) @ b["S5_sc"].T)
    Hp_cho = cho_factor(H_p)
    Hp_inv_ApT = cho_solve(Hp_cho, Ap_s.T)
    Schur = Ap_s @ Hp_inv_ApT + (1.0 / rho_p) * (Al_s @ Al_s.T) + 1e-13 * np.eye(len(indep))
    S_cho = cho_factor(Schur)

    # Sparse matrix for exact LP dual check (always over full A_p_raw, A_l_raw)
    A_joint_csc = hstack([csc_matrix(A_p_raw), csc_matrix(A_l_raw)], format="csc")

    p = np.full(n_p, 1.0 / n_p)
    lam = np.full(n_l, 1.0 / n_l)
    zp = p.copy()
    zl = lam.copy()
    u_zp = np.zeros(n_p)
    u_zl = np.zeros(n_l)
    X_orb = [np.zeros(b["n_orb"]) for b in blk_info]
    U_orb = [np.zeros(b["n_orb"]) for b in blk_info]

    best_eig = -1e9
    for it in range(1, max_iters + 1):
        rhs_p = rho_p * (zp - u_zp)
        for bi, b in enumerate(blk_info):
            rhs_p += rho_m * (b["S5_sc"] @ (X_orb[bi] - U_orb[bi]))
        rhs_l = rho_p * (zl - u_zl)
        vp = cho_solve(Hp_cho, rhs_p)
        vl = rhs_l / rho_p
        mu_eq = cho_solve(S_cho, Ap_s @ vp + Al_s @ vl - b_s)
        p = vp - Hp_inv_ApT @ mu_eq
        lam = vl - (1.0 / rho_p) * (Al_s.T @ mu_eq)

        ph = alpha * p + (1.0 - alpha) * zp
        zp = np.maximum(0.0, ph + u_zp)
        u_zp += ph - zp

        lh = alpha * lam + (1.0 - alpha) * zl
        zl = np.maximum(0.0, lh + u_zl)
        u_zl += lh - zl

        for bi, b in enumerate(blk_info):
            Mp = (p @ b["S5_sc"]) / b["osizes"]
            Mh = alpha * Mp + (1.0 - alpha) * X_orb[bi]
            ev, ec = np.linalg.eigh((Mh + U_orb[bi])[b["pair_mat"]])
            pos = ev > 0.0
            if np.any(pos):
                Xm = (ec[:, pos] * ev[pos][None, :]) @ ec[:, pos].T
                Xn = np.bincount(b["pair_mat_flat"], weights=Xm.ravel(), minlength=b["n_orb"]) / b["osizes"]
            else:
                Xn = np.zeros(b["n_orb"])
            X_orb[bi] = Xn
            U_orb[bi] += Mh - Xn

        if it % 300 == 0 or it == max_iters:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0:
                p_pos /= p_pos.sum()
            l_pos = np.maximum(0.0, lam)
            if l_pos.sum() > 0:
                l_pos /= l_pos.sum()
            bal_err = float(np.linalg.norm(A_bal_indep @ p_pos, np.inf))
            h3_err = float(np.linalg.norm(H3 @ p_pos - P_pts.T @ l_pos, np.inf))
            p_full = np.zeros(m7.num_types)
            p_full[allow] = p_pos
            worst_eig = min(float(np.linalg.eigvalsh(m7.moment_matrix(b["name"], p_full))[0]) for b in blk_info)
            best_eig = worst_eig
            if worst_eig >= -1e-6 and bal_err < 1e-6 and h3_err < 1e-5:
                return {"status": "FEASIBLE", "iters": it, "worst_eig": worst_eig, "bal_err": bal_err, "h3_err": h3_err, "p": p_pos, "lam": l_pos}

            s_psd = np.zeros(n_p)
            for bi, b in enumerate(blk_info):
                Ym = (-U_orb[bi])[b["pair_mat"]]
                ev, ec = np.linalg.eigh(Ym)
                pos = ev > 0.0
                if np.any(pos):
                    Yp = (ec[:, pos] * ev[pos][None, :]) @ ec[:, pos].T
                    Yo = np.bincount(b["pair_mat_flat"], weights=Yp.ravel(), minlength=b["n_orb"]) / b["osizes"]
                else:
                    Yo = np.zeros(b["n_orb"])
                s_psd += rho_m * (b["S5_sc"] @ Yo)

            sn = float(np.linalg.norm(s_psd, np.inf))
            if sn > 1e-7:
                c_lp = np.concatenate([-(s_psd / sn), np.zeros(n_l)])
                r_lp = linprog(c_lp, A_eq=A_joint_csc, b_eq=b_raw, bounds=(0.0, None), method="highs")
                dual_max = (-float(r_lp.fun)) if r_lp.success else -1e9
                print(f"    iter {it:4d}: worst_eig={worst_eig:.2e} bal={bal_err:.2e} h3={h3_err:.2e} dual_max={dual_max:.3e}", flush=True)
                if (not r_lp.success) or dual_max < -1e-6:
                    y_eq = r_lp.eqlin.marginals if r_lp.success else None
                    w_master = -y_eq[-n_o3:] if y_eq is not None else None
                    mu_master = float(np.max(P_pts @ w_master)) if w_master is not None else None
                    return {
                        "status": "INFEASIBLE", "iters": it, "worst_eig": worst_eig, "bal_err": bal_err, "h3_err": h3_err,
                        "dual_max": dual_max, "w_master": w_master, "mu_master": mu_master,
                    }
    return {"status": "MAX_ITERS", "iters": max_iters, "worst_eig": best_eig, "bal_err": bal_err, "h3_err": h3_err, "p": p_pos, "lam": l_pos}


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)
    print(f"Loaded Flag5Model(7): {m7.num_types} orbs, K2_join_I3-free={len(allow)} ({time.time()-t0:.2f}s)", flush=True)

    o3_map, o3_list, tri_map = {}, [], {}
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(p1, 49):
            a2, b2 = divmod(p2, 7)
            for p3 in range(p2, 49):
                a3, b3 = divmod(p3, 7)
                k = canon_pair3((a1, b1), (a2, b2), (a3, b3))
                oid = o3_map.get(k)
                if oid is None:
                    oid = len(o3_list); o3_map[k] = oid; o3_list.append(k)
                tri_map[(p1, p2, p3)] = oid
    n_o3 = len(o3_list)

    H3 = np.zeros((n_o3, len(allow)), dtype=np.float64)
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
                key = canon_pair3((cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]), (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]), (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]))
                H3[o3_map[key], j] += 0.1

    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    all_p7 = list(itertools.permutations(range(7)))
    rng = np.random.default_rng(2026)
    pts = []
    mask_slices = []
    cur = 0
    for mi, edges in enumerate(masks6):
        allow_e = set((r, r) for r in range(7))
        for u, v in edges:
            allow_e.add((u, v)); allow_e.add((v, u))
        for c in range(7):
            allow_e.add((6, c)); allow_e.add((c, 6))
        E_idx = sorted(r * 7 + c for r, c in allow_e)
        d = len(E_idx); pos_of = {e: idx for idx, e in enumerate(E_idx)}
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
            for _ in range(400)
        ]
        V = np.vstack([B, np.array(mix)])
        W = V[:, t_e1] * V[:, t_e2] * V[:, t_e3] * t_mul[None, :]
        out = np.zeros((len(V), n_o3))
        for r_i in range(len(V)):
            out[r_i] = np.bincount(t_oid, weights=W[r_i], minlength=n_o3)
        pts.append(out)
        mask_slices.append((mi, cur, cur + len(V)))
        cur += len(V)
    P_pts = np.vstack(pts)
    print(f"P_pts={P_pts.shape}, built in {time.time()-t0:.2f}s", flush=True)

    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_bal_indep = m7.A_bal[indep][:, allow].astype(np.float64)
    A_eq_flag = np.vstack([A_bal_indep, np.ones((1, len(allow)))])
    b_eq_flag = np.zeros(rk + 1); b_eq_flag[-1] = 1.0

    def make_blks(names):
        blks = []
        for bname in names:
            if bname == "v1":
                S5 = m7.S5_v1[allow].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
            else:
                b = m7.v3_blocks[bname]; S5 = b["S5"][allow].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
            gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
            sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
            blks.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})
        return blks

    for cfg_name, bnames in [("Config 1 (v1,mono,bi,rain)", ("v1", "mono", "bi", "rain")), ("Config 2 (+v2 sym)", ("v1", "v2", "mono", "bi", "rain"))]:
        if "v2" in bnames:
            build_v2_block(m7)
        print(f"\n[{cfg_name}] Running One-Shot Joint (p, lam) ADMM...", flush=True)
        blks = make_blks(bnames)
        res = solve_joint_admm(m7, allow, A_bal_indep, blks, H3, P_pts, max_iters=1800)
        print(f"  Result: status={res['status']} iters={res['iters']} worst_eig={res['worst_eig']:.2e} ({time.time()-t0:.1f}s)", flush=True)
        if res["status"] == "FEASIBLE":
            lam = res["lam"]
            mw = {mi: float(np.sum(lam[s:e])) for mi, s, e in mask_slices}
            p_sub = res["p"]
            M_v = B_v = R_v = 0.0
            for j, oi in enumerate(allow):
                w = float(p_sub[j])
                if w <= 1e-12: continue
                rep = m7.orbits[oi]
                adj = [[0]*5 for _ in range(5)]
                for e_idx, (u, v) in enumerate(EDGES5): adj[u][v] = adj[v][u] = rep[e_idx]
                for a, b, c in itertools.combinations(range(5), 3):
                    ln = len({adj[a][b], adj[a][c], adj[b][c]})
                    if ln == 1: M_v += w * 0.1
                    elif ln == 2: B_v += w * 0.1
                    else: R_v += w * 0.1
            print(f"  FEASIBLE stats: M={M_v:.5f}, B={B_v:.5f}, R={R_v:.5f}, mask_weights={mw}", flush=True)
        elif res["status"] == "INFEASIBLE":
            w_m = res["w_master"]
            mu_m = res["mu_master"]
            if w_m is not None:
                # Normalize w_m so max(|w_m|) == 1.0 and verify single-cut INFEASIBLE via p4.solve_admm_strict!
                scale = float(np.max(np.abs(w_m)))
                w_m = w_m / scale
                mu_m = mu_m / scale
                r_single = p4.solve_admm_strict(m7, allow, A_eq_flag, b_eq_flag, blks, cuts_A=(w_m @ H3)[None, :], cuts_b=np.array([mu_m]), max_iters=1500)
                print(f"  Single-cut check in p4.solve_admm_strict: status={r_single['status']} dual_max={r_single.get('dual_max',0):.3e} max_psd_over_cuts={r_single.get('max_psd_over_cuts')}", flush=True)
                out_path = os.path.join(SCRATCH_DIR, "k2i3_m7_master_cut.json")
                with open(out_path, "w", encoding="utf-8") as f:
                    json.dump({
                        "config": cfg_name, "blocks": list(bnames), "n_o3": n_o3,
                        "o3_list": [list(k) for k in o3_list],
                        "w_master": w_m.tolist(), "mu_master_emp": mu_m,
                        "single_cut_status": r_single["status"],
                    }, f)
                print(f"  Saved {out_path}!", flush=True)
            break


if __name__ == "__main__":
    main()
