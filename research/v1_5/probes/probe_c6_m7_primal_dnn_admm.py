r"""
Stage 10A: Primal LP vs. Primal DNN (X >=_PSD 0 and X >= 0) ADMM Probe for C_6 at m = 7.

Tests whether enforcing true PSD (X >=_PSD 0) in the doubly non-negative cone eliminates
the zero-escape optimal matrices found by the Stage 4A LP (or whether genuine X in DNN
with sym4_m7(X) = 0 still survive at large alpha).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, bmat, diags, eye
from scipy.sparse.linalg import splu

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
LOGS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "logs"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

import phase3_c6_m7_rigorous as p3
from probe_c6_m7_stability_and_fano import FastSym4M7, get_zero_perms_modulo_aut
from probe_c6_m7_zero_escape_geometry import perm_to_mat


def build_primal_system(ts_set, z_perms, p_star, ind_vec):
    """Build exact equality system M u = d for zero-escape doubly-stochastic X, plus objective c."""
    n_cells = 49
    pairs = [(i, j) for i in range(n_cells) for j in range(i, n_cells)]
    n_p = len(pairs)  # 1225
    pair_to_pid = {p: idx for idx, p in enumerate(pairs)}

    # Zero-cost (pid, c) indices
    zero_fc = []
    for pid, (i, j) in enumerate(pairs):
        a, ap = divmod(i, 7)
        b, bp = divmod(j, 7)
        for c in range(7):
            b1 = (a != c and c != bp and a != bp and tuple(sorted((a, c, bp))) not in ts_set)
            b2 = (b != c and c != ap and b != ap and tuple(sorted((b, c, ap))) not in ts_set)
            if not b1 and not b2:
                zero_fc.append((pid, i, j, c))
    n_f = len(zero_fc)

    # Independent R_eq (12 x 49): row sums 0..5 minus 1/7 sum, col sums 0..5 minus 1/7 sum
    R_eq = np.zeros((12, n_cells), dtype=np.float64)
    for a in range(6):
        for ap in range(7):
            R_eq[a, a * 7 + ap] = 1.0
    for ap in range(6):
        for a in range(7):
            R_eq[6 + ap, a * 7 + ap] = 1.0
    R_eq -= 1.0 / 7.0

    p_vecs = [perm_to_mat(p).ravel() for p in z_perms]
    star_idx = z_perms.index(p_star)
    other_vecs = [p_vecs[k] for k in range(len(z_perms)) if k != star_idx]
    n_other = len(other_vecs)
    D_mat = np.array([p_vecs[star_idx] - ov for ov in other_vecs], dtype=np.float64) if n_other > 0 else np.zeros((0, n_cells))
    n_s = n_other * n_cells

    off_f = n_p
    off_s = off_f + n_f
    n_vars = off_s + n_s

    rows, cols, vals, rhs = [], [], [], []
    rc = 0

    # 1. Normalization: 1^T X 1 = 49.0
    for pid, (i, j) in enumerate(pairs):
        rows.append(rc); cols.append(pid); vals.append(1.0 if i == j else 2.0)
    rhs.append(49.0)
    rc += 1

    # 2. Pair flow sums: sum_{c zero-cost} f_{pid, c} - (0.5 if i==j else 1.0) X_pid = 0
    for pid, (i, j) in enumerate(pairs):
        rows.append(rc + pid); cols.append(pid); vals.append(-0.5 if i == j else -1.0)
    for fid, (pid, i, j, c) in enumerate(zero_fc):
        rows.append(rc + pid); cols.append(off_f + fid); vals.append(1.0)
    rhs.extend([0.0] * n_p)
    rc += n_p

    # 3. Marginal balance (49 * 6 independent c in 0..5):
    # (2 f_{(i,i),c} or sum_{j!=i} f_{pid,c}) - (1/7) sum_j X_{i,j} = 0
    # Wait: index (i * 6 + c)
    for pid, (i, j) in enumerate(pairs):
        for c in range(6):
            if i == j:
                rows.append(rc + i * 6 + c); cols.append(pid); vals.append(-1.0 / 7.0)
            else:
                rows.append(rc + i * 6 + c); cols.append(pid); vals.append(-1.0 / 7.0)
                rows.append(rc + j * 6 + c); cols.append(pid); vals.append(-1.0 / 7.0)
    for fid, (pid, i, j, c) in enumerate(zero_fc):
        if c < 6:
            if i == j:
                rows.append(rc + i * 6 + c); cols.append(off_f + fid); vals.append(2.0)
            else:
                rows.append(rc + i * 6 + c); cols.append(off_f + fid); vals.append(1.0)
                rows.append(rc + j * 6 + c); cols.append(off_f + fid); vals.append(1.0)
    rhs.extend([0.0] * (n_cells * 6))
    rc += n_cells * 6

    # 4. Doubly stochastic R_eq X = 0 (for each r in 0..11, i in 0..48)
    for r in range(12):
        for i in range(n_cells):
            for j in range(n_cells):
                v = R_eq[r, j]
                if abs(v) > 1e-14:
                    pid = pair_to_pid[(i, j)] if i <= j else pair_to_pid[(j, i)]
                    rows.append(rc); cols.append(pid); vals.append(v)
            rc += 1
            rhs.append(0.0)

    # 5. D_mat X - s = 0 (for each k in 0..n_other-1, i in 0..48)
    for k in range(n_other):
        for i in range(n_cells):
            for j in range(n_cells):
                v = D_mat[k, j]
                if abs(v) > 1e-14:
                    pid = pair_to_pid[(i, j)] if i <= j else pair_to_pid[(j, i)]
                    rows.append(rc); cols.append(pid); vals.append(v)
            rows.append(rc); cols.append(off_s + k * n_cells + i); vals.append(-1.0)
            rc += 1
            rhs.append(0.0)

    M = csc_matrix((vals, (rows, cols)), shape=(rc, n_vars), dtype=np.float64)
    d = np.array(rhs, dtype=np.float64)

    # Objective to MAXIMIZE: val(X) = (1/7) * sum_i ind_vec[i] * (sum_j X_{i,j})
    c_max = np.zeros(n_vars, dtype=np.float64)
    for pid, (i, j) in enumerate(pairs):
        if i == j:
            c_max[pid] = float(ind_vec[i]) / 7.0
        else:
            c_max[pid] = float(ind_vec[i] + ind_vec[j]) / 7.0

    meta = {
        "pairs": pairs,
        "n_p": n_p,
        "n_f": n_f,
        "n_s": n_s,
        "n_vars": n_vars,
        "zero_fc": zero_fc,
        "D_mat": D_mat,
        "R_eq": R_eq,
        "off_f": off_f,
        "off_s": off_s,
    }
    return M, d, c_max, meta


def sanity_check_pstar(M, d, c_max, meta, p_star, ts_set, ind_vec):
    """Verify X = P* (P*)^T + exact zero-cost flow gives M u = d to < 1e-12."""
    P_mat = perm_to_mat(p_star)
    mv = P_mat.ravel()
    pairs = meta["pairs"]
    zero_fc = meta["zero_fc"]
    n_p = meta["n_p"]
    n_f = meta["n_f"]
    off_f = meta["off_f"]
    off_s = meta["off_s"]
    D_mat = meta["D_mat"]

    # Solve small LP on FastSym4M7 for exact f on P*
    fast_eval = FastSym4M7()
    obj_o = fast_eval.obj_for_orb(ts_set)
    rhs_f = []
    for i in range(49):
        mi = float(mv[i])
        for j in range(i, 49):
            mj = float(mv[j])
            rhs_f.append(0.5 * mi * mi if i == j else mi * mj)
    for i in range(49):
        rhs_f.extend([float(mv[i])] * 7)
    res_f = linprog(obj_o, A_eq=fast_eval.A_eq, b_eq=np.array(rhs_f), bounds=(0.0, None), method="highs")
    assert res_f.success and res_f.fun < 1e-9

    # Map fast_eval variables (all 1225*7) back to zero_fc
    full_to_pos = {}
    vid = 0
    for i in range(49):
        a, ap = divmod(i, 7)
        for j in range(i, 49):
            b, bp = divmod(j, 7)
            for c in range(7):
                full_to_pos[(i, j, c)] = vid
                vid += 1

    u = np.zeros(meta["n_vars"], dtype=np.float64)
    for pid, (i, j) in enumerate(pairs):
        u[pid] = float(mv[i] * mv[j])
    for fid, (pid, i, j, c) in enumerate(zero_fc):
        u[off_f + fid] = float(res_f.x[full_to_pos[(i, j, c)]])
    for k in range(D_mat.shape[0]):
        s_row = float(D_mat[k] @ mv) * mv
        u[off_s + k * 49 : off_s + (k + 1) * 49] = s_row

    eq_err = float(np.max(np.abs(M @ u - d)))
    min_u = float(np.min(u))
    val = float(c_max @ u)
    ref_val = float(np.dot(ind_vec, mv))
    assert eq_err < 1e-9, f"P* equality residual too large: {eq_err}"
    assert min_u >= -1e-9, f"P* negative entry: {min_u}"
    assert abs(val - ref_val) < 1e-9, f"P* val mismatch: {val} vs {ref_val}"
    return eq_err, val


def vec_to_mat(x_vec, pairs):
    X = np.zeros((49, 49), dtype=np.float64)
    for pid, (i, j) in enumerate(pairs):
        X[i, j] = X[j, i] = x_vec[pid]
    return X


def mat_to_vec(X, pairs):
    return np.array([X[i, j] for i, j in pairs], dtype=np.float64)


def solve_dnn_admm(M, d, c_max, meta, log, rho=2.0, max_iters=3000, time_cap=25.0):
    """2-block consensus ADMM for max c^T u s.t. M u = d, u >= 0, X(u) >=_PSD 0."""
    n_vars = meta["n_vars"]
    n_p = meta["n_p"]
    pairs = meta["pairs"]
    m_rows = M.shape[0]

    # Weight vector W_diag: x_ii -> 2*rho, x_ij (i<j) -> 3*rho, f/s -> rho
    k_psd = np.array([1.0 if i == j else 2.0 for i, j in pairs], dtype=np.float64)
    w_diag = np.full(n_vars, rho, dtype=np.float64)
    w_diag[:n_p] = rho * (1.0 + k_psd)

    KKT = bmat([
        [diags(w_diag, format="csc"), M.T],
        [M, -1e-10 * eye(m_rows, format="csc")],
    ], format="csc")
    t_fac0 = time.time()
    solve_kkt = splu(KKT).solve
    dt_fac = time.time() - t_fac0

    w = np.zeros(n_vars, dtype=np.float64)
    V = np.zeros((49, 49), dtype=np.float64)
    V_vec = np.zeros(n_p, dtype=np.float64)
    y_nn = np.zeros(n_vars, dtype=np.float64)
    Y_psd = np.zeros((49, 49), dtype=np.float64)
    Y_pvec = np.zeros(n_p, dtype=np.float64)
    u = np.zeros(n_vars, dtype=np.float64)

    t0 = time.time()
    last_stats = None
    for it in range(1, max_iters + 1):
        if time.time() - t0 >= time_cap:
            break
        rhs_u = c_max + rho * (w - y_nn)
        rhs_u[:n_p] += rho * k_psd * (V_vec - Y_pvec)
        rhs = np.concatenate([rhs_u, d])
        sol = solve_kkt(rhs)
        u = sol[:n_vars]

        # Block B projections
        w_prev = w
        V_prev_vec = V_vec
        w = np.maximum(u + y_nn, 0.0)
        X_u = vec_to_mat(u[:n_p], pairs)
        T = X_u + Y_psd
        evals, evecs = np.linalg.eigh(T)
        epos = np.maximum(evals, 0.0)
        V = (evecs * epos) @ evecs.T
        V = 0.5 * (V + V.T)
        V_vec = mat_to_vec(V, pairs)

        # Scaled dual updates
        r_nn = u - w
        r_psd = X_u - V
        y_nn += r_nn
        Y_psd += r_psd
        Y_pvec = mat_to_vec(Y_psd, pairs)

        if it % 500 == 0 or it == max_iters or (time.time() - t0 >= time_cap - 0.1):
            eq_res = float(np.linalg.norm(M @ u - d, ord=np.inf))
            nn_res = float(np.max(-u))
            p_res = float(np.linalg.norm(r_psd, ord="fro"))
            d_res = float(rho * (np.linalg.norm(w - w_prev) + np.linalg.norm(V_vec - V_prev_vec)))
            lam_x = float(np.linalg.eigvalsh(X_u)[0])
            val_u = float(c_max @ u)
            last_stats = (it, val_u, eq_res, nn_res, lam_x, p_res, d_res)
            log(
                f"    it={it:4d} ({time.time()-t0:5.2f}s): val={val_u:.6f}, "
                f"eq_inf={eq_res:.2e}, max(-u)={nn_res:.2e}, lam_min(X)={lam_x:.2e}, p_res={p_res:.2e}, d_res={d_res:.2e}"
            )
            if max(eq_res, max(0.0, nn_res), max(0.0, -lam_x), p_res, d_res) < 1e-5 and it >= 300:
                log(f"    -> CONVERGED (< 1e-5) at iter {it}!")
                break

    return dt_fac, last_stats, u


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c6_m7_primal_dnn_admm.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 10A: Primal LP vs. Primal DNN (X >=_PSD 0, X >= 0) ADMM for C_6 at m = 7]")
        orbs = p3.get_15_orbits_and_sols()
        I7_perm = (0, 1, 2, 3, 4, 5, 6)
        p14_alt = (0, 2, 1, 4, 3, 6, 5)
        ind_cross = np.zeros((7, 7), dtype=np.float64)
        for a in range(1, 7):
            for b in range(1, 7):
                if b != p14_alt[a]:
                    ind_cross[a, b] = 1.0

        ts8, ts7, ts14 = set(orbs[8][0]), set(orbs[7][0]), set(orbs[14][0])
        z8 = get_zero_perms_modulo_aut(ts8)
        z7 = get_zero_perms_modulo_aut(ts7)
        z14 = get_zero_perms_modulo_aut(ts14)

        configs = [
            ("Orb 8 | P*=I7 | ind=1-I7", ts8, z8, I7_perm, 1.0 - np.eye(7).ravel()),
            ("Orb 7 | P*=I7 | ind=1-I7", ts7, z7, I7_perm, 1.0 - np.eye(7).ravel()),
            ("Orb 14 (Fano) | P*=I7 | ind=1-I7", ts14, z14, I7_perm, 1.0 - np.eye(7).ravel()),
            ("Orb 14 (Fano) | P*=p14_alt | ind=1-P*", ts14, z14, p14_alt, 1.0 - perm_to_mat(p14_alt).ravel()),
            ("Orb 14 (Fano) | P*=p14_alt | ind_cross", ts14, z14, p14_alt, ind_cross.ravel()),
        ]

        summary = []
        for label, ts_set, zp, p_star, ind_v in configs:
            log(f"\n=== {label} ===")
            M, d, c_max, meta = build_primal_system(ts_set, zp, p_star, ind_v)
            eq_chk, val_chk = sanity_check_pstar(M, d, c_max, meta, p_star, ts_set, ind_v)
            log(f"  System: M={M.shape}, nnz={M.nnz}, n_f={meta['n_f']}, n_s={meta['n_s']}; P* sanity eq_err={eq_chk:.2e}, val={val_chk:.4f} [PASS]")

            # Step 2A: Primal LP (non-PSD X >= 0)
            t_lp0 = time.time()
            res_lp = linprog(
                -c_max, A_eq=M, b_eq=d, bounds=(0.0, None), method="highs-ipm", options={"time_limit": 15.0}
            )
            dt_lp = time.time() - t_lp0
            if res_lp.success:
                alpha_lp = float(-res_lp.fun)
                X_lp = vec_to_mat(res_lp.x[:meta["n_p"]], meta["pairs"])
                lmin_lp = float(np.linalg.eigvalsh(X_lp)[0])
                log(f"  [Step 2A LP] alpha_LP* = {alpha_lp:.6f}, lam_min(X_LP) = {lmin_lp:.3e} ({dt_lp:.2f}s)")
            else:
                alpha_lp = None
                lmin_lp = None
                log(f"  [Step 2A LP] FAILED ({dt_lp:.2f}s): {res_lp.message}")

            # Step 2B: Primal DNN ADMM (X >=_PSD 0 and X >= 0)
            dt_fac, last_stats, _ = solve_dnn_admm(M, d, c_max, meta, log, rho=2.0, max_iters=3000, time_cap=24.0)
            log(f"  [Step 2B ADMM] KKT splu factor={dt_fac:.3f}s, final={last_stats}")
            alpha_dnn = last_stats[1] if last_stats else None
            summary.append((label, alpha_lp, lmin_lp, alpha_dnn, last_stats))

        log("\n=== Stage 10A Summary (alpha_LP* vs alpha_DNN*) ===")
        for label, alp, llp, adnn, st in summary:
            log(f"  {label:40s} | alpha_LP*={alp:.6f} (lmin={llp:.2e}) | alpha_DNN*={adnn:.6f} (it={st[0]}, eq={st[2]:.1e}, min_u={-st[3]:.1e}, lmin={st[4]:.1e})")
        log(f"Completed Stage 10A in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
