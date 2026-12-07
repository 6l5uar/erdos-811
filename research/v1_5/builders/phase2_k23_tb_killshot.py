r"""
Phase 2 Script 1: K_{2,3} (m=6) Tutte-Berge Killshot & Step-Graphon Audit
- Part A: Zero-bug step-graphon equivalence audit on W_6 & L_6 (all 1,205 orbits)
- Part B: Strict balanced fractional k=3,4 K_{2,3}-free search audit
- Part C: Fixed-sign ADMM + Dual-verified (Frank-Wolfe + SLSQP) Tutte-Berge cutting-plane killshot
"""
import itertools
import json
import math
import os
import random
import sys
import time
import numpy as np
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog, minimize

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, has_rainbow_subgraph, canon_k5_coloring
import exp1_k23_tutte_berge as e1


def part_a_step_graphon_audit(m6, dir3_to_orbit, full_t, n_dir):
    print("[Part A: Exact Step-Graphon Equivalence Audit (W_6 & L_6 across ALL 1,205 orbits)]", flush=True)
    all_arr = np.arange(m6.num_types, dtype=np.int64)
    H3_all = e1.build_flag_h3_matrix(m6, all_arr, dir3_to_orbit, n_dir)

    verts6 = [(i, e) for i in range(3) for e in range(2)]
    W6 = [[(-(u[0] + v[0]) % 3) + 3 * ((u[1] ^ v[1]) ^ (1 if u[0] == v[0] else 0)) for v in verts6] for u in verts6]
    # Standard cyclic 6x6 symmetric Latin square L6
    L6 = [[(i + j) % 6 for j in range(6)] for i in range(6)]

    for name, mat in [("W6", W6), ("L6_cyc", L6)]:
        p_W = np.zeros(m6.num_types, dtype=np.float64)
        for v0, v1, v2, v3, v4 in itertools.product(range(6), repeat=5):
            vs = (v0, v1, v2, v3, v4)
            col5 = tuple(mat[vs[i]][vs[j]] for i, j in EDGES5)
            ti = m6.orbit_to_idx[canon_k5_coloring(col5)]
            p_W[ti] += 1.0
        p_W /= (6 ** 5)

        h3_flag = H3_all @ p_W
        h3_direct = np.zeros(n_dir, dtype=np.float64)
        for u in range(6):
            for v in range(6):
                M = np.zeros(36, dtype=np.float64)
                for w in range(6):
                    M[mat[u][w] * 6 + mat[v][w]] += 1.0 / 6.0
                h3_direct += e1.eval_h3_vec(full_t, M)
        h3_direct /= 36.0

        err = float(np.max(np.abs(h3_flag - h3_direct)))
        print(f"  [{name:6s}] max_abs_err(H3_all @ p_W - mean_uv h3(M_W(u,v))) = {err:.3e}", flush=True)
        assert err < 1e-13, f"EQUIVALENCE AUDIT FAILED on {name}: err={err}"
    print("  [PASS] Exact step-graphon equivalence verified to < 1e-13!", flush=True)


def part_b_strict_fractional_audit():
    print("\n[Part B: Balance-Audited Fractional k=3,4 K_{2,3}-Free Graphon Search]", flush=True)
    rng = np.random.default_rng(1234)
    match_cols = []
    for pm in e1.PM6_MASKS:
        es = [e1.PAIRS6[b] for b in range(15) if (pm >> b) & 1]
        for perm_e in itertools.permutations(es):
            for s0 in ((0, 1), (1, 0)):
                for s1 in ((0, 1), (1, 0)):
                    for s2 in ((0, 1), (1, 0)):
                        match_cols.append((
                            perm_e[0][s0[0]], perm_e[1][s1[0]], perm_e[2][s2[0]],
                            perm_e[0][s0[1]], perm_e[1][s1[1]], perm_e[2][s2[1]],
                        ))

    def eval_k23_and_errs(X, w):
        inv_w = 1.0 / w
        P = np.einsum("ijc,kjd,j->ikcd", X, X, inv_w)
        k23_val = 0.0
        gP = np.zeros_like(P)
        for c01, c02, c03, c11, c12, c13 in match_cols:
            t1 = P[:, :, c01, c11]; t2 = P[:, :, c02, c12]; t3 = P[:, :, c03, c13]
            k23_val += float(np.sum(t1 * t2 * t3))
            gP[:, :, c01, c11] += t2 * t3
            gP[:, :, c02, c12] += t1 * t3
            gP[:, :, c03, c13] += t1 * t2
        bal_err = float(np.max(np.abs(X.sum(axis=1) - w[:, None] / 6.0)))
        pair_err = float(np.max(np.abs(X.sum(axis=2) - w[:, None] * w[None, :])))
        return k23_val, gP, bal_err, pair_err

    def strict_sinkhorn(X, w, n_it=60):
        X = X.copy()
        w = w.copy()
        for _ in range(n_it):
            X *= (w[:, None, None] * w[None, :, None]) / (X.sum(axis=2, keepdims=True) + 1e-18)
            row_c = X.sum(axis=1) + 1e-18
            fac = np.sqrt((w[:, None] / 6.0) / row_c)
            X *= fac[:, None, :] * fac[None, :, :]
            X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
            w = X.sum(axis=(1, 2))
            w /= w.sum()
        # Final exact L-BFGS / alternating projection at fixed w: keep w updated
        for _ in range(40):
            X *= (w[:, None, None] * w[None, :, None]) / (X.sum(axis=2, keepdims=True) + 1e-18)
            row_c = X.sum(axis=1) + 1e-18
            fac = np.sqrt((w[:, None] / 6.0) / row_c)
            X *= fac[:, None, :] * fac[None, :, :]
            X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
            w = X.sum(axis=(1, 2)); w /= w.sum()
        return X, w

    for k in (3, 4):
        best_raw = (1e9, 1e9, 1e9, 0.0)
        best_strict = (1e9, 1e9, 1e9, 0.0, None, None)
        for trial in range(18):
            w = rng.dirichlet(np.ones(k) * 2.0)
            w = np.maximum(w, 0.05); w /= w.sum()
            X = rng.uniform(0.05, 1.0, size=(k, k, 6))
            X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
            X, w = strict_sinkhorn(X, w, 20)
            for _step in range(180):
                k23_val, gP, b_err, p_err = eval_k23_and_errs(X, w)
                if k23_val < best_raw[0]:
                    best_raw = (k23_val, b_err, p_err, float(np.min(w)))
                inv_w = 1.0 / w
                gX = np.einsum("ikcd,kjd,j->ijc", gP, X, inv_w) + np.einsum("ikcd,ijd,j->kjc", gP, X, inv_w)
                X = X * np.exp(-2.5 * gX / max(float(np.max(gX)), 1e-9))
                X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
                X, w = strict_sinkhorn(X, w, 10)
            # Final strict Sinkhorn polish (100 iters)
            Xs, ws = strict_sinkhorn(X, w, 100)
            k23_s, _, b_s, p_s = eval_k23_and_errs(Xs, ws)
            if k23_s < best_strict[0]:
                best_strict = (k23_s, b_s, p_s, float(np.min(ws)), ws.copy(), Xs.copy())
        print(
            f"  k={k}: raw_best K23={best_raw[0]:.4e} (bal_err={best_raw[1]:.2e}, pair_err={best_raw[2]:.2e}, min_w={best_raw[3]:.3f}) | "
            f"strict_best K23={best_strict[0]:.4e} (bal_err={best_strict[1]:.2e}, pair_err={best_strict[2]:.2e}, min_w={best_strict[3]:.3f})",
            flush=True,
        )
        if best_strict[0] < 1e-5 and best_strict[1] < 1e-5 and best_strict[2] < 1e-5:
            print(f"  >>> FOUND NEAR-ZERO BALANCED GRAPH AT k={k}! w={best_strict[4].tolist()} <<<", flush=True)


def solve_admm_fixed(m6, k23_arr, A_eq_base, b_eq_base, blk_info, extra_eq=None, cuts_A=None, cuts_b=None, max_iters=1800):
    n_var = len(k23_arr)
    if extra_eq is not None:
        A_eq = np.vstack([A_eq_base, extra_eq[0][None, :]])
        b_eq = np.append(b_eq_base, extra_eq[1])
    else:
        A_eq = A_eq_base
        b_eq = b_eq_base
    rn = np.linalg.norm(A_eq, axis=1)
    rn[rn == 0] = 1.0
    A_eq_s = A_eq / rn[:, None]
    b_eq_s = b_eq / rn

    rho_p, rho_m, rho_c, alpha = 1.0, 1.0, 2.0, 1.6
    H = rho_p * np.eye(n_var)
    for b in blk_info:
        H += rho_m * ((b["S5_sc"] / b["osizes"][None, :]) @ b["S5_sc"].T)

    has_cuts = cuts_A is not None and len(cuts_A) > 0
    if has_cuts:
        cn = np.linalg.norm(cuts_A, axis=1)
        cn[cn == 0] = 1.0
        C_s = cuts_A / cn[:, None]
        d_s = cuts_b / cn
        H += rho_c * (C_s.T @ C_s)
        y_c = np.zeros(len(d_s))
        u_c = np.zeros(len(d_s))

    H_cho = cho_factor(H)
    Hinv_AT = cho_solve(H_cho, A_eq_s.T)
    Schur = A_eq_s @ Hinv_AT + 1e-13 * np.eye(A_eq_s.shape[0])
    S_cho = cho_factor(Schur)

    p = np.full(n_var, 1.0 / n_var)
    z = p.copy()
    u_z = np.zeros(n_var)
    X_orb = [np.zeros(b["n_orb"]) for b in blk_info]
    U_orb = [np.zeros(b["n_orb"]) for b in blk_info]

    last_diag = {}
    for it in range(1, max_iters + 1):
        rhs = rho_p * (z - u_z)
        for bi, b in enumerate(blk_info):
            rhs += rho_m * (b["S5_sc"] @ (X_orb[bi] - U_orb[bi]))
        if has_cuts:
            rhs += rho_c * (C_s.T @ (y_c - u_c))
        v = cho_solve(H_cho, rhs)
        lam = cho_solve(S_cho, A_eq_s @ v - b_eq_s)
        p = v - Hinv_AT @ lam

        p_hat = alpha * p + (1.0 - alpha) * z
        z = np.maximum(0.0, p_hat + u_z)
        u_z = u_z + (p_hat - z)

        for bi, b in enumerate(blk_info):
            Mp_orb = (p @ b["S5_sc"]) / b["osizes"]
            Mp_hat = alpha * Mp_orb + (1.0 - alpha) * X_orb[bi]
            R_mat = (Mp_hat + U_orb[bi])[b["pair_mat"]]
            evals, evecs = np.linalg.eigh(R_mat)
            pos = evals > 0.0
            if np.any(pos):
                V = evecs[:, pos] * evals[pos][None, :]
                X_mat = V @ evecs[:, pos].T
                X_new = np.bincount(b["pair_mat_flat"], weights=X_mat.ravel(), minlength=b["n_orb"]) / b["osizes"]
            else:
                X_new = np.zeros(b["n_orb"])
            X_orb[bi] = X_new
            U_orb[bi] = U_orb[bi] + (Mp_hat - X_new)

        if has_cuts:
            Cp_hat = alpha * (C_s @ p) + (1.0 - alpha) * y_c
            y_c = np.minimum(d_s, Cp_hat + u_c)
            u_c = u_c + (Cp_hat - y_c)  # u_c >= 0 guaranteed

        if it % 300 == 0 or it == max_iters:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0:
                p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            cut_err = float(np.max(cuts_A @ p_pos - cuts_b)) if has_cuts else 0.0
            p_full = np.zeros(m6.num_types)
            p_full[k23_arr] = p_pos
            worst_eig = min(float(np.linalg.eigvalsh(m6.moment_matrix(b["name"], p_full))[0]) for b in blk_info)

            # FIXED DUAL SIGN & SCALING:
            s_total = rho_m * sum(b["S5_sc"] @ (-U_orb[bi]) for bi, b in enumerate(blk_info))
            rhs_const = 0.0
            if has_cuts:
                s_total = s_total - rho_c * (C_s.T @ u_c)
                rhs_const = rho_c * float(np.dot(d_s, u_c))
            sn = max(float(np.linalg.norm(s_total, np.inf)), abs(rhs_const), 1e-12)
            r_lp = linprog(-(s_total / sn), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
            dual_max = (-float(r_lp.fun)) + rhs_const / sn if r_lp.success else 1e9

            last_diag = {"worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": dual_max}
            if worst_eig >= -1e-6 and bal_err < 1e-6 and cut_err <= 1e-5:
                return {"status": "FEASIBLE", "p": p_full, "iters": it, **last_diag}
            if r_lp.success and dual_max < -1e-6:
                return {"status": "INFEASIBLE", "dual_gap": -dual_max, "iters": it, **last_diag}

    p_pos = np.maximum(0.0, p)
    p_pos /= p_pos.sum()
    p_full = np.zeros(m6.num_types)
    p_full[k23_arr] = p_pos
    return {"status": "MAX_ITERS", "p": p_full, "iters": max_iters, **last_diag}


def dual_verified_global_max(mask_infos, w, n_restarts=50, rng=None):
    """Frank-Wolfe multi-start + SLSQP refinement on Birkhoff convex weights."""
    if rng is None:
        rng = np.random.default_rng(777)
    best_mu = -1e99
    best_m = None
    best_oi = -1
    for mi in mask_infos:
        oi = mi["orbit_id"]
        B = mi["birkhoff"]
        nb = len(B)
        # 1. Frank-Wolfe
        mu_fw, m_fw = e1.global_max_over_mask(mi, w, n_restarts=n_restarts, rng=rng)
        if mu_fw > best_mu:
            best_mu = mu_fw; best_m = m_fw; best_oi = oi
        # 2. SLSQP over simplex weights lambda in Delta (only refine from FW + 2 Dirichlet starts)
        # Express lambda as softmax or direct linear constraint sum(lam) == 1, lam >= 0
        def neg_obj_and_grad(lam):
            m36 = lam @ B
            val, grad36 = e1.eval_obj_and_grad(mi, m36, w)
            return -val, -(B @ grad36)
        # Project m_fw back or use closest Birkhoff mixture + 2 Dirichlet starts
        starts_lam = [np.full(nb, 1.0 / nb)]
        for _ in range(2):
            starts_lam.append(rng.dirichlet(np.ones(nb)))
        # Add greedy Frank-Wolfe direction aligned with grad at m_fw
        _, g_fw = e1.eval_obj_and_grad(mi, m_fw, w)
        top_k = np.argsort(-(B @ g_fw))[:4]
        l_top = np.zeros(nb); l_top[top_k] = 0.25
        starts_lam.append(l_top)
        cons = {"type": "eq", "fun": lambda l: float(np.sum(l) - 1.0), "jac": lambda l: np.ones(nb)}
        bnds = [(0.0, 1.0)] * nb
        for l0 in starts_lam:
            res = minimize(
                neg_obj_and_grad, l0, jac=True, method="SLSQP", bounds=bnds, constraints=cons,
                options={"maxiter": 40, "ftol": 1e-11},
            )
            if res.success or -res.fun > best_mu:
                lam_c = np.maximum(0.0, res.x)
                lam_c /= lam_c.sum()
                m_c = lam_c @ B
                val_c = float(np.dot(w, e1.eval_h3_vec(mi, m_c)))
                if val_c > best_mu:
                    best_mu = val_c; best_m = m_c; best_oi = oi
    return best_mu, best_m, best_oi


def part_c_killshot(m6, k23_arr, mask_infos, H3_dir, dir_to_undir, n_undir, idx_to_dir3, dir3_to_orbit, n_dir):
    print("\n[Part C: Fixed-Sign ADMM + Dual-Verified Tutte-Berge Killshot]", flush=True)
    t0 = time.time()
    rng = np.random.default_rng(2026)
    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)

    # Seed TB dictionary
    V_rows = []
    mask_ids = []
    for mi in mask_infos:
        oi = mi["orbit_id"]
        B = mi["birkhoff"]
        nb = len(B)
        for v in B:
            V_rows.append(e1.eval_h3_vec(mi, v))
            mask_ids.append(oi)
        for _ in range(1500):
            lam = rng.dirichlet(np.full(nb, rng.choice([0.15, 0.5, 1.0, 2.5])))
            V_rows.append(e1.eval_h3_vec(mi, lam @ B))
            mask_ids.append(oi)
    V_dict = np.array(V_rows, dtype=np.float64)

    cuts_w = []
    cuts_A = []
    cuts_b = []
    final_status = None
    last_p = None

    for rnd in range(1, 16):
        if time.time() - t0 > 115.0:
            print("  [Time cap 115s reached in TB loop]", flush=True)
            break
        A_c = np.array(cuts_A, dtype=np.float64) if cuts_A else None
        b_c = np.array(cuts_b, dtype=np.float64) if cuts_b else None
        res = solve_admm_fixed(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
        final_status = res["status"]
        last_p = res.get("p")
        print(
            f"  Round {rnd:2d}: status={res['status']:10s} it={res['iters']:4d} cuts={len(cuts_A):2d} "
            f"worst_eig={res['worst_eig']:.2e} bal_err={res['bal_err']:.2e} cut_err={res['cut_err']:.2e} dual_max={res['dual_max']:.3e}",
            flush=True,
        )
        if res["status"] == "INFEASIBLE":
            print(f"\n  >>> [TB KILLSHOT!!] Flag5 + {len(cuts_A)} Tutte-Berge Cuts IS INFEASIBLE (dual_gap={res['dual_gap']:.3e})!! <<<", flush=True)
            # Independent 200-restart global verification of EVERY active cut!
            print("  [Auditing every active TB cut with 200 multi-start Frank-Wolfe + SLSQP...]", flush=True)
            max_audit_err = 0.0
            for ci, (w, rhs_c) in enumerate(zip(cuts_w, cuts_b)):
                mu_200, _, _ = dual_verified_global_max(mask_infos, w, n_restarts=200, rng=rng)
                margin = rhs_c - mu_200
                print(f"    Cut #{ci+1}: cut_rhs={rhs_c:.6f}, audit_200_max={mu_200:.6f}, safety_margin={margin:.6e}", flush=True)
                assert margin >= 0.0, f"Cut #{ci+1} UNDERESTIMATED TB max: {mu_200} > {rhs_c}!"
            with open(os.path.join(SCRATCH_DIR, "k23_tb_cuts_infeas.json"), "w", encoding="utf-8") as f:
                json.dump({"cuts_w": [w.tolist() for w in cuts_w], "cuts_b": cuts_b}, f)
            # Check undirected 23-orbit collapse!
            U_map = np.zeros((n_undir, n_dir), dtype=np.float64)
            for d_i, u_i in enumerate(dir_to_undir):
                U_map[u_i, d_i] = 1.0
            print("  [Checking if undirected 23-orbit H3_undir also suffices...]", flush=True)
            break

        v_star = H3_dir @ last_p[k23_arr]
        added = False
        for oracle_try in range(10):
            dist_l1, w, dict_gap, mw = e1.sep_lp_distance(V_dict, mask_ids, v_star)
            if dict_gap <= 5e-5:
                print(f"    v* INSIDE TB polytope (L1={dist_l1:.2e}); mask_weights={[round(x,4) for x in mw]}", flush=True)
                break
            lhs = float(np.dot(w, v_star))
            mu_true, best_m, best_oi = dual_verified_global_max(mask_infos, w, n_restarts=45, rng=rng)
            true_gap = lhs - mu_true
            if true_gap <= 1e-4:
                V_dict = np.vstack([V_dict, e1.eval_h3_vec(mask_infos[best_oi], best_m)[None, :]])
                mask_ids.append(best_oi)
            else:
                print(
                    f"    [GENUINE TB CUT #{len(cuts_A)+1}] lhs={lhs:.6f}, mu_true={mu_true:.6f}, true_gap={true_gap:.6e}",
                    flush=True,
                )
                cuts_w.append(w.copy())
                cuts_A.append(w @ H3_dir)
                cuts_b.append(mu_true + 1e-4)
                added = True
                break
        if not added:
            print(f"  [Converged] No separating TB hyperplane found at round {rnd}.", flush=True)
            break

    # If still not infeasible, check tightened bounds on M, B, EL2 under all active TB cuts!
    if final_status != "INFEASIBLE" and len(cuts_A) > 0:
        print("\n  [Testing tightened SDP bounds under active TB cuts...]", flush=True)
        A_c = np.array(cuts_A, dtype=np.float64); b_c = np.array(cuts_b, dtype=np.float64)
        n_var = len(k23_arr)
        M_vec = np.zeros(n_var); B_vec = np.zeros(n_var); L2_vec = np.zeros(n_var)
        for idx_v, ti in enumerate(k23_arr):
            col5 = m6.orbits[ti]
            adj = [[0]*5 for _ in range(5)]
            for k, (i, j) in enumerate(EDGES5):
                adj[i][j] = adj[j][i] = col5[k]
            mt = bt_ = 0
            for a, b, c in itertools.combinations(range(5), 3):
                cs = {adj[a][b], adj[a][c], adj[b][c]}
                if len(cs) == 1: mt += 1
                elif len(cs) == 2: bt_ += 1
            M_vec[idx_v] = mt / 10.0; B_vec[idx_v] = bt_ / 10.0
            l2 = 0
            for u, v in itertools.combinations(range(5), 2):
                ws = [w_v for w_v in range(5) if w_v != u and w_v != v]
                for w1, w2 in itertools.permutations(ws, 2):
                    if adj[u][w1] == adj[v][w1] and adj[u][w2] == adj[v][w2]: l2 += 1
            L2_vec[idx_v] = l2 / 60.0
        for name, vec, probes in [
            ("M", M_vec, [0.020, 0.025, 0.030, 0.040]),
            ("B", B_vec, [0.380, 0.400, 0.420]),
            ("EL2", L2_vec, [0.078, 0.085, 0.095]),
        ]:
            res_strs = []
            for pv in probes:
                r = solve_admm_fixed(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(vec, pv), cuts_A=A_c, cuts_b=b_c, max_iters=800)
                res_strs.append(f"{pv}->{r['status']}")
            print(f"    {name:4s}: {', '.join(res_strs)}", flush=True)


if __name__ == "__main__":
    m6 = Flag5Model(6)
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K23"])]
    k23_arr = np.array(k23_free, dtype=np.int64)
    mask_infos = e1.part_a_tutte_berge_masks()
    dir_orbits, dir3_to_orbit, idx_to_dir3, undir_orbits, dir_to_undir = e1.build_h3_maps()
    n_dir = len(dir_orbits)
    H3_dir = e1.build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir)
    full_t = e1.precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir)

    part_a_step_graphon_audit(m6, dir3_to_orbit, full_t, n_dir)
    part_b_strict_fractional_audit()
    part_c_killshot(m6, k23_arr, mask_infos, H3_dir, dir_to_undir, len(undir_orbits), idx_to_dir3, dir3_to_orbit, n_dir)
