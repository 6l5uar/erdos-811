r"""
Stage 9B: True PSD + Non-Negative (S = P + N, P >=_PSD 0, N >= 0) Cutting-Plane Stability Probe for C_6 (m = 7).

Builds on probe_c6_m7_ipm_stability.py by relaxing entrywise copositivity (S >= 0) to
doubly non-negative duality S = P + N with P symmetric PSD and N >= 0, via outer-approximation
eigenvector cutting planes in highs-ipm.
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
from probe_c6_m7_ipm_stability import build_base_system


def run_psd_cutting_plane(base, ind_vec, alpha, test_mats, log, max_rounds=25, total_cap=28.0):
    """Run outer-approximation cutting-plane LP for max c0 subject to S = P + N, N >= 0, P >=_PSD 0."""
    pairs, s_start, base_total_rows, base_n_vars, idx_c0, D_mat, b_rows, b_cols, b_vals, b_ub, base_bounds = base
    n_cells = 49
    n_p = len(pairs)  # 1225
    off_P = base_n_vars
    total_vars = base_n_vars + n_p

    # Pair lookup map for fast matrix construction
    diag_pids = [pid for pid, (i, j) in enumerate(pairs) if i == j]
    off_pids = [(pid, i, j) for pid, (i, j) in enumerate(pairs) if i < j]

    rows = list(b_rows)
    cols = list(b_cols)
    vals = list(b_vals)
    ub = list(b_ub)

    # Add c0 column to S_pid rows AND P_pid (N_pid = S_pid - P_pid >= 0 <=> -S_pid + P_pid <= 0)
    for pid, (i, j) in enumerate(pairs):
        rc_s = s_start + pid
        rows.append(rc_s); cols.append(idx_c0); vals.append((ind_vec[i] + ind_vec[j]) / 14.0 - alpha / 49.0)
        rows.append(rc_s); cols.append(off_P + pid); vals.append(1.0)

    rc = base_total_rows
    # Trace bound sum_i P_{i,i} <= 200.0
    for pid in diag_pids:
        rows.append(rc); cols.append(off_P + pid); vals.append(1.0)
    ub.append(200.0)
    rc += 1

    # Sound 2x2 basis cuts: P_{ii} + P_{jj} +/- 2 P_{ij} >= 0
    diag_pid_of = {i: pid for pid, (i, j) in enumerate(pairs) if i == j}
    for pid, i, j in off_pids:
        pii = off_P + diag_pid_of[i]
        pjj = off_P + diag_pid_of[j]
        pij = off_P + pid
        # -(Pii + Pjj + 2*Pij) <= 0
        rows.extend([rc, rc, rc]); cols.extend([pii, pjj, pij]); vals.extend([-1.0, -1.0, -2.0])
        ub.append(0.0); rc += 1
        # -(Pii + Pjj - 2*Pij) <= 0
        rows.extend([rc, rc, rc]); cols.extend([pii, pjj, pij]); vals.extend([-1.0, -1.0, 2.0])
        ub.append(0.0); rc += 1

    bounds = list(base_bounds)
    for i, j in pairs:
        bounds.append((0.0, 50.0) if i == j else (-50.0, 50.0))

    obj = np.zeros(total_vars, dtype=np.float64)
    obj[idx_c0] = -1.0

    # Prepare S-reconstruction rows (everything in s_start + pid except P_{pid})
    s_only_rows, s_only_cols, s_only_vals = [], [], []
    for r, c, v in zip(rows, cols, vals):
        if s_start <= r < base_total_rows and c < off_P:
            s_only_rows.append(r - s_start)
            s_only_cols.append(c)
            s_only_vals.append(v)
    S_rec = csc_matrix((s_only_vals, (s_only_rows, s_only_cols)), shape=(n_p, off_P))

    t_cfg0 = time.time()
    best_status = "UNKNOWN"
    last_c0 = None
    last_lmin = None

    for rnd in range(max_rounds):
        rem = total_cap - (time.time() - t_cfg0)
        if rem <= 0.5:
            best_status = "BUDGET_CAP"
            break
        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, total_vars))
        t_lp = time.time()
        res = linprog(
            obj, A_ub=A_sp, b_ub=np.array(ub, dtype=np.float64),
            bounds=bounds, method="highs-ipm", options={"time_limit": min(10.0, rem)},
        )
        dt_lp = time.time() - t_lp
        if not res.success:
            best_status = f"LP_FAIL({res.message})"
            log(f"    rnd={rnd:2d}: LP FAILED ({dt_lp:.2f}s): {res.message}")
            break

        c0_val = float(-res.fun)
        last_c0 = c0_val
        p_vec = res.x[off_P:]
        P = np.zeros((n_cells, n_cells), dtype=np.float64)
        for pid, (i, j) in enumerate(pairs):
            P[i, j] = P[j, i] = float(p_vec[pid])
        trP = float(np.trace(P))
        evals, evecs = np.linalg.eigh(P)
        lmin = float(evals[0])
        last_lmin = lmin

        # Reconstruct S and N = S - P
        s_vec = -(S_rec @ res.x[:off_P])
        min_N = float(np.min(s_vec - p_vec))

        log(f"    rnd={rnd:2d}: max c0={c0_val:.6f}, lam_min(P)={lmin:.3e}, tr(P)={trP:.2f}, min(N)={min_N:.3e} ({dt_lp:.2f}s)")

        if c0_val <= 1e-6:
            best_status = "RIGOROUS_DNN_NO_GO"
            log(f"    -> RIGOROUS DNN* NO-GO (outer approximation gave max c0={c0_val:.6f} <= 1e-6)")
            return best_status, c0_val, lmin, None

        if lmin >= -1e-5:
            # Verify explicitly on all test_mats!
            n_other = D_mat.shape[0]
            max_viol = -1e9
            min_quad = 1e9
            for _, M, escs in test_mats:
                mv = M.ravel()
                q_p = float(mv @ P @ mv)
                if q_p < min_quad:
                    min_quad = q_p
                if n_other == 0 or np.min(D_mat @ mv) >= -1e-9:
                    lb = c0_val * (float(np.dot(ind_vec, mv)) - alpha)
                    viol = lb - escs
                    if viol > max_viol:
                        max_viol = viol
            best_status = "PSD_NN_CANDIDATE"
            log(
                f"    *** PSD+NN STABILITY CANDIDATE! c0={c0_val:.6f}, lam_min={lmin:.3e}, "
                f"min_M(m^T P m)={min_quad:.3e}, max_viol(test_mats)={max_viol:.3e} ***"
            )
            return best_status, c0_val, lmin, max_viol

        # Add up to 16 eigenvector cuts for negative eigenvalues
        neg_idxs = [k for k in range(n_cells) if evals[k] < -1e-6][:16]
        if not neg_idxs:
            best_status = "CONVERGED_EIG"
            break
        for k in neg_idxs:
            v = evecs[:, k]
            # -v^T P v <= 0
            for pid, (i, j) in enumerate(pairs):
                coeff = -(v[i] * v[i]) if i == j else -(2.0 * v[i] * v[j])
                if abs(coeff) > 1e-12:
                    rows.append(rc); cols.append(off_P + pid); vals.append(coeff)
            ub.append(0.0)
            rc += 1

    return best_status, last_c0, last_lmin, None


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c6_m7_psd_cutting_plane.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 9B: PSD + NN (S = P + N) Cutting-Plane Stability Probe for C_6 at m = 7]")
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
        p14_alt = (0, 2, 1, 4, 3, 6, 5)

        ind_cross = np.zeros((7, 7), dtype=np.float64)
        for a in range(1, 7):
            for b in range(1, 7):
                if b != p14_alt[a]:
                    ind_cross[a, b] = 1.0

        configs = [
            ("Orb 8 | P*=I7 | ind=1-I7", ts8, z8, I7_perm, 1.0 - np.eye(7).ravel(), [1.0, 1.5]),
            ("Orb 7 | P*=I7 | ind=1-I7", ts7, z7, I7_perm, 1.0 - np.eye(7).ravel(), [1.5]),
            ("Orb 14 (Fano) | P*=I7 | ind=1-I7", ts14, z14, I7_perm, 1.0 - np.eye(7).ravel(), [1.5]),
            ("Orb 14 (Fano) | P*=p14_alt | ind=1-P*", ts14, z14, p14_alt, 1.0 - perm_to_mat(p14_alt).ravel(), [1.55]),
            ("Orb 14 (Fano) | P*=p14_alt | ind_cross", ts14, z14, p14_alt, ind_cross.ravel(), [0.2]),
        ]

        summary = []
        global_deadline = t0 + 180.0
        for label, ts_set, zp, p_star, ind_v, alphas in configs:
            obj_o = fast_eval.obj_for_orb(ts_set)
            test_mats = [(nm, M, fast_eval.eval(obj_o, M)) for nm, M in raw_mats + [("P*", perm_to_mat(p_star))]]
            base = build_base_system(ts_set, zp, p_star)
            log(f"\n=== {label} ===")
            for al in alphas:
                rem_global = global_deadline - time.time()
                if rem_global <= 1.0:
                    log(f"  Global 180s budget reached; stopping.")
                    break
                log(f"  -- alpha = {al:.2f} --")
                st, c0, lmin, mviol = run_psd_cutting_plane(
                    base, ind_v, al, test_mats, log, max_rounds=25, total_cap=min(28.0, rem_global)
                )
                summary.append((label, al, st, c0, lmin, mviol))

        log("\n=== Stage 9B Summary ===")
        for label, al, st, c0, lmin, mviol in summary:
            log(f"  {label} | alpha={al:.2f} -> {st} (c0={c0}, lam_min={lmin}, max_viol={mviol})")
        log(f"Completed Stage 9B in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
