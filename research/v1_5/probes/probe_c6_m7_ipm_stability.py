r"""
Stage 4A: Fast Interior-Point (highs-ipm) Max-c0 Stability LP for C_6 at m = 7.

Eliminates the dual-simplex stall seen in Stage 3A by using highs-ipm with a 15s per-LP cap,
and writes directly to the log file with explicit flushing.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
LOGS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "logs"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

import phase3_c6_m7_rigorous as p3
from probe_c6_m7_stability_and_fano import FastSym4M7, get_zero_perms_modulo_aut
from probe_c6_m7_zero_escape_geometry import make_fano_blowup_mats, perm_to_mat


def build_base_system(ts_set, z_perms, p_star):
    """Build the invariant LP matrix blocks (independent of ind_vec and alpha)."""
    n_cells = 49
    pairs = [(i, j) for i in range(n_cells) for j in range(i, n_cells)]
    n_p = len(pairs)  # 1225

    R_eq = np.zeros((13, n_cells), dtype=np.float64)
    for a in range(7):
        for ap in range(7):
            R_eq[a, a * 7 + ap] = 1.0
    for ap in range(6):
        for a in range(7):
            R_eq[7 + ap, a * 7 + ap] = 1.0
    R_eq -= 1.0 / 7.0

    p_vecs = [perm_to_mat(p).ravel() for p in z_perms]
    star_idx = z_perms.index(p_star)
    other_vecs = [p_vecs[k] for k in range(len(z_perms)) if k != star_idx]
    n_other = len(other_vecs)
    D_mat = np.array([p_vecs[star_idx] - ov for ov in other_vecs], dtype=np.float64) if n_other > 0 else np.zeros((0, n_cells))

    off_beta = n_p
    off_lam = off_beta + n_cells * 7
    off_mu = off_lam + 13 * n_cells
    idx_c0 = off_mu + n_other * n_cells
    n_vars = idx_c0 + 1

    rows, cols, vals, ub = [], [], [], []
    rc = 0
    for pid, (i, j) in enumerate(pairs):
        a, ap = divmod(i, 7)
        b, bp = divmod(j, 7)
        for c in range(7):
            b1 = 1.0 if (a != c and c != bp and a != bp and tuple(sorted((a, c, bp))) not in ts_set) else 0.0
            b2 = 1.0 if (b != c and c != ap and b != ap and tuple(sorted((b, c, ap))) not in ts_set) else 0.0
            bval = 2.0 * b1 if i == j else (b1 + b2)
            rows.append(rc); cols.append(pid); vals.append(1.0)
            if i == j:
                rows.append(rc); cols.append(off_beta + i * 7 + c); vals.append(2.0)
            else:
                rows.append(rc); cols.append(off_beta + i * 7 + c); vals.append(1.0)
                rows.append(rc); cols.append(off_beta + j * 7 + c); vals.append(1.0)
            ub.append(bval)
            rc += 1

    # Base S_{i,j} rows (without the c0 column yet)
    s_base_rows = []
    s_base_cols = []
    s_base_vals = []
    for pid, (i, j) in enumerate(pairs):
        s_base_rows.append(rc + pid); s_base_cols.append(pid); s_base_vals.append(-0.5)
        for c in range(7):
            if i == j:
                s_base_rows.append(rc + pid); s_base_cols.append(off_beta + i * 7 + c); s_base_vals.append(-1.0 / 7.0)
            else:
                s_base_rows.append(rc + pid); s_base_cols.append(off_beta + i * 7 + c); s_base_vals.append(-1.0 / 14.0)
                s_base_rows.append(rc + pid); s_base_cols.append(off_beta + j * 7 + c); s_base_vals.append(-1.0 / 14.0)
        for r in range(13):
            if i == j:
                if R_eq[r, i] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_lam + r * n_cells + i); s_base_vals.append(-2.0 * R_eq[r, i])
            else:
                if R_eq[r, j] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_lam + r * n_cells + i); s_base_vals.append(-R_eq[r, j])
                if R_eq[r, i] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_lam + r * n_cells + j); s_base_vals.append(-R_eq[r, i])
        for k in range(n_other):
            if i == j:
                if D_mat[k, i] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_mu + k * n_cells + i); s_base_vals.append(D_mat[k, i])
            else:
                if D_mat[k, j] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_mu + k * n_cells + i); s_base_vals.append(0.5 * D_mat[k, j])
                if D_mat[k, i] != 0.0:
                    s_base_rows.append(rc + pid); s_base_cols.append(off_mu + k * n_cells + j); s_base_vals.append(0.5 * D_mat[k, i])
    ub.extend([0.0] * n_p)
    total_rows = rc + n_p

    rows.extend(s_base_rows)
    cols.extend(s_base_cols)
    vals.extend(s_base_vals)

    bounds = [(-50.0, 50.0)] * off_mu + [(0.0, 50.0)] * (idx_c0 - off_mu) + [(0.0, 1.0)]
    return pairs, rc, total_rows, n_vars, idx_c0, D_mat, rows, cols, vals, ub, bounds


def solve_ipm_alpha(base, ind_vec, alpha, test_mats):
    pairs, s_start, total_rows, n_vars, idx_c0, D_mat, b_rows, b_cols, b_vals, b_ub, bounds = base
    n_other = D_mat.shape[0]
    rows = list(b_rows) + [s_start + pid for pid in range(len(pairs))]
    cols = list(b_cols) + [idx_c0] * len(pairs)
    vals = list(b_vals) + [((ind_vec[i] + ind_vec[j]) / 14.0 - alpha / 49.0) for i, j in pairs]

    A_sp = csc_matrix((vals, (rows, cols)), shape=(total_rows, n_vars))
    obj = np.zeros(n_vars, dtype=np.float64)
    obj[idx_c0] = -1.0
    t_lp = time.time()
    res = linprog(
        obj, A_ub=A_sp, b_ub=np.array(b_ub, dtype=np.float64),
        bounds=bounds, method="highs-ipm", options={"time_limit": 15.0},
    )
    dt_lp = time.time() - t_lp
    if not res.success:
        return None, None, dt_lp, res.message
    c0_val = float(-res.fun)
    max_viol = None
    if c0_val > 1e-6:
        max_viol = -1e9
        for _, M, escs in test_mats:
            mv = M.ravel()
            if n_other == 0 or np.min(D_mat @ mv) >= -1e-9:
                lb = c0_val * (float(np.dot(ind_vec, mv)) - alpha)
                viol = lb - escs
                if viol > max_viol:
                    max_viol = viol
    return c0_val, max_viol, dt_lp, "OK"


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c6_m7_ipm_stability.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 4A: Fast highs-ipm Max-c0 Stability LP for C_6 (m = 7)]")
        orbs = p3.get_15_orbits_and_sols()
        fast_eval = FastSym4M7()
        I7_perm = (0, 1, 2, 3, 4, 5, 6)

        M_diff, M_same_J, _ = make_fano_blowup_mats()
        rng = np.random.default_rng(7)
        raw_mats = [("I7", np.eye(7)), ("J/7", np.full((7, 7), 1.0 / 7.0)), ("M_diff", M_diff), ("M_same_J", M_same_J)]
        for si in range(10):
            A = rng.random((7, 7)) + 0.05
            for _ in range(30):
                A /= A.sum(axis=1, keepdims=True)
                A /= A.sum(axis=0, keepdims=True)
            raw_mats.append((f"Sink{si}", A))

        ts8, ts7, ts14 = set(orbs[8][0]), set(orbs[7][0]), set(orbs[14][0])
        z8 = get_zero_perms_modulo_aut(ts8)
        z7 = get_zero_perms_modulo_aut(ts7)
        z14 = get_zero_perms_modulo_aut(ts14)
        p7_alt = [p for p in z7 if p != I7_perm][0]
        p14_alt = (0, 2, 1, 4, 3, 6, 5)

        ind_cross = np.zeros((7, 7), dtype=np.float64)
        for a in range(1, 7):
            for b in range(1, 7):
                if b != p14_alt[a]:
                    ind_cross[a, b] = 1.0

        configs = [
            ("Orb 8 | P*=I7 | ind=1-I7", ts8, z8, I7_perm, 1.0 - np.eye(7).ravel(), [0.6, 1.0, 1.5, 2.5]),
            ("Orb 7 | P*=I7 | ind=1-I7", ts7, z7, I7_perm, 1.0 - np.eye(7).ravel(), [1.1, 1.5, 2.0]),
            ("Orb 7 | P*=p7_alt | ind=1-P*", ts7, z7, p7_alt, 1.0 - perm_to_mat(p7_alt).ravel(), [1.1, 1.5, 2.0]),
            ("Orb 14 (Fano) | P*=I7 | ind=1-I7", ts14, z14, I7_perm, 1.0 - np.eye(7).ravel(), [1.1, 1.5, 2.0]),
            ("Orb 14 (Fano) | P*=p14_alt | ind=1-P*", ts14, z14, p14_alt, 1.0 - perm_to_mat(p14_alt).ravel(), [1.55, 1.8, 2.2]),
            ("Orb 14 (Fano) | P*=p14_alt | ind_cross", ts14, z14, p14_alt, ind_cross.ravel(), [0.0, 0.2, 0.5]),
        ]

        for label, ts_set, zp, p_star, ind_v, alphas in configs:
            obj_o = fast_eval.obj_for_orb(ts_set)
            test_mats = [(nm, M, fast_eval.eval(obj_o, M)) for nm, M in raw_mats + [("P*", perm_to_mat(p_star))]]
            base = build_base_system(ts_set, zp, p_star)
            log(f"\n--- {label} ---")
            for al in alphas:
                c0_val, viol, dt_lp, msg = solve_ipm_alpha(base, ind_v, al, test_mats)
                if c0_val is None:
                    log(f"  alpha={al:5.2f} -> FAILED ({dt_lp:.2f}s): {msg}")
                else:
                    log(f"  alpha={al:5.2f} -> max c0 = {c0_val:.6f} (viol={viol if viol is not None else 'n/a'}, {dt_lp:.2f}s)")

        log(f"\nCompleted Stage 4A in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
