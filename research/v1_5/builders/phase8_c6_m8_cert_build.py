r"""
Phase 8 Script 1 (Tier 1): Build Complete Exact Rational (Pure-Fraction) Certificate for C_6 at m = 8.

Architecture:
1. Pairwise Fano Reduction:
   - tau(F) <= 2 already eliminated for t >= 17 (checked algebraically in Fraction).
   - 7 non-Fano tau=3 orbits from [7] embedded on [8] (+ isolated color 7):
     exact 192-var dual LP + exact finite-graph marginal-error bound -> explicit t_nonfano.
2. Universal Quadratic Stability Certificates (minimizing finite-graph Err_max):
   - g_star = 1 (covers all 7 nonzero F_2^3 translations by GL(3,2) symmetry):
     c0_1 = 1, tiny c1_1 = 1/2000 (with exact Fraction rounding -> S >= 0, dual_viol == 0).
   - g_star = 0 (identity translation I_8):
     c0_0 = 1, c1_0 = 102/100 (exact Fraction rounding -> S >= 0, dual_viol == 0).
3. Exact Finite-Threshold Deduction (Steps 3-5):
   - Computes exact Fraction bounds C_0, A_1, B_1, K(t), |G_a|(t), and smallest even t_0(C_6, 8)
     such that Steps 1-5 close cleanly with zero gaps.
Outputs: c6_m8_rigorous_cert.json in SCRATCH.
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

import phase3_c6_m7_rigorous as p3

DEN_CERT = 10**6


def fpair(q):
    q = Fraction(q)
    return [int(q.numerator), int(q.denominator)]


def allowed_f23(p, q):
    if p == q:
        return set(range(8))
    if p == 0 or q == 0:
        return {p, q}
    return {p, q, p ^ q}


def part_a_non_fano_certs():
    print("[Part A: Exact Non-Fano tau=3 Finite-Graph Dual Certificates]", flush=True)
    orbs7 = p3.get_15_orbits_and_sols()
    triple_rows = [(a * 8 + b, 64 + a * 8 + c, 128 + b * 8 + c) for a in range(8) for b in range(8) for c in range(8)]
    A_ub = np.zeros((512, 192), dtype=np.float64)
    for col_j, (r1, r2, r3) in enumerate(triple_rows):
        A_ub[col_j, r1] = 1.0
        A_ub[col_j, r2] = 1.0
        A_ub[col_j, r3] = 1.0

    non_fano_certs = []
    t_nonfano = 17
    for oi, (ts, _) in enumerate(orbs7):
        tau1 = any(all(v in t for t in ts) for v in range(7))
        tau2 = any(all((u in t or v in t) for t in ts) for u, v in itertools.combinations(range(7), 2))
        if tau1 or tau2:
            continue
        tset = set(ts)
        c_out = [1 if (len({a, b, c}) == 3 and tuple(sorted((a, b, c))) not in tset) else 0 for a in range(8) for b in range(8) for c in range(8)]
        res = linprog(-np.ones(192), A_ub=A_ub, b_ub=np.array(c_out, dtype=np.float64), bounds=(-10.0, 10.0), method="highs-ds")
        assert res.success
        if -float(res.fun) <= 1e-6:
            assert len(ts) == 7
            print(f"  SURVIVOR Orb {oi}: Fano on [7] + isolated color 7 (|F|={len(ts)})", flush=True)
            continue
        y_q = [Fraction(float(v)).limit_denominator(240) for v in res.x]
        max_viol = Fraction(0)
        for col_j, (r1, r2, r3) in enumerate(triple_rows):
            lhs = y_q[r1] + y_q[r2] + y_q[r3]
            if lhs - c_out[col_j] > max_viol:
                max_viol = lhs - c_out[col_j]
        if max_viol > 0:
            shift = max_viol / 3
            y_q = [yv - shift for yv in y_q]
        for col_j, (r1, r2, r3) in enumerate(triple_rows):
            assert y_q[r1] + y_q[r2] + y_q[r3] <= c_out[col_j]
        lb_t2 = sum(y_q)
        err_t = 3 * sum(yv for yv in y_q if yv > 0)
        # Esc(u, v) <= 4*56*t = 224*t covers ALL proper subsets F subset Orb_i too!
        rhs_t = 4 * 56
        t_req = 1
        while lb_t2 * t_req * t_req - err_t * t_req <= rhs_t * t_req:
            t_req += 1
        if t_req > t_nonfano:
            t_nonfano = t_req
        non_fano_certs.append({
            "orb_idx": oi,
            "triples": [list(t) for t in ts],
            "y": [fpair(v) for v in y_q],
            "lb_t2": fpair(lb_t2),
            "err_t": fpair(err_t),
            "rhs_t": rhs_t,
            "t_req": t_req,
        })
        print(f"  Orb {oi:2d} (|F|={len(ts):2d}): lb={lb_t2} t^2 - {err_t} t > {rhs_t} t  ==>  t >= {t_req}", flush=True)

    assert len(non_fano_certs) == 7
    return non_fano_certs, t_nonfano


def build_and_round_stability_cert(g_star, c0_q, c1_init_q):
    t0 = time.time()
    A_set = [[allowed_f23(p, q) for q in range(8)] for p in range(8)]
    pairs = [(i, j) for i in range(64) for j in range(i, 64)]
    pair_lookup = {p: k for k, p in enumerate(pairs)}
    n_p = len(pairs)

    R_eq = np.zeros((15, 64))
    for a in range(8):
        for ap in range(8):
            R_eq[a, a * 8 + ap] = 1.0
    for ap in range(7):
        for a in range(8):
            R_eq[8 + ap, a * 8 + ap] = 1.0
    R_eq -= 1.0 / 8.0

    P_vec = np.zeros((8, 64))
    for g in range(8):
        for a in range(8):
            P_vec[g, a * 8 + (a ^ g)] = 1.0

    other_g = [g for g in range(8) if g != g_star]
    D_mat = np.array([P_vec[g_star] - P_vec[g] for g in other_g])
    ind_out = 1.0 - P_vec[g_star]
    c0_flt = float(c0_q)
    c1_flt = float(c1_init_q)

    off_beta = n_p
    off_lam = off_beta + 512
    off_mu = off_lam + 960
    off_nu = off_mu + 448
    off_ap_diag = off_nu + 28
    off_bp = off_ap_diag + 64
    off_arow = off_bp + 512
    off_drow = off_arow + 512
    off_brow = off_drow + 8
    idx_E = off_brow + 8
    n_vars = idx_E + 1
    nu_pairs = [(k1, k2) for k1 in range(7) for k2 in range(k1, 7)]

    rows, cols, vals, ub = [], [], [], []
    rc = 0
    # Dual feasibility rows (strict margin 2e-5 so naive rounding stays <= b_val? Note: we also do exact alpha clamp!)
    for pid, (i, j) in enumerate(pairs):
        a, ap = divmod(i, 8)
        b, bp = divmod(j, 8)
        for c in range(8):
            bval = (0.0 if c in A_set[a][bp] else 1.0) + (0.0 if c in A_set[b][ap] else 1.0)
            rows.append(rc); cols.append(pid); vals.append(1.0)
            if i == j:
                rows.append(rc); cols.append(off_beta + i * 8 + c); vals.append(2.0)
            else:
                rows.append(rc); cols.append(off_beta + i * 8 + c); vals.append(1.0)
                rows.append(rc); cols.append(off_beta + j * 8 + c); vals.append(1.0)
            ub.append(bval - 2e-6)
            rc += 1

    # S_{i,j} >= 0 rows
    for pid, (i, j) in enumerate(pairs):
        rhs_ij = c0_flt * (ind_out[i] + ind_out[j]) / 16.0
        rows.append(rc); cols.append(pid); vals.append(-0.5)
        for c in range(8):
            if i == j:
                rows.append(rc); cols.append(off_beta + i * 8 + c); vals.append(-1.0 / 8.0)
            else:
                rows.append(rc); cols.append(off_beta + i * 8 + c); vals.append(-1.0 / 16.0)
                rows.append(rc); cols.append(off_beta + j * 8 + c); vals.append(-1.0 / 16.0)
        for r in range(15):
            if i == j:
                if R_eq[r, i] != 0.0:
                    rows.append(rc); cols.append(off_lam + r * 64 + i); vals.append(-2.0 * R_eq[r, i])
            else:
                if R_eq[r, j] != 0.0:
                    rows.append(rc); cols.append(off_lam + r * 64 + i); vals.append(-R_eq[r, j])
                if R_eq[r, i] != 0.0:
                    rows.append(rc); cols.append(off_lam + r * 64 + j); vals.append(-R_eq[r, i])
        for k in range(7):
            if i == j:
                if D_mat[k, i] != 0.0:
                    rows.append(rc); cols.append(off_mu + k * 64 + i); vals.append(D_mat[k, i])
            else:
                if D_mat[k, j] != 0.0:
                    rows.append(rc); cols.append(off_mu + k * 64 + i); vals.append(0.5 * D_mat[k, j])
                if D_mat[k, i] != 0.0:
                    rows.append(rc); cols.append(off_mu + k * 64 + j); vals.append(0.5 * D_mat[k, i])
        for np_id, (k1, k2) in enumerate(nu_pairs):
            cf = 0.5 * (D_mat[k1, i] * D_mat[k2, j] + D_mat[k1, j] * D_mat[k2, i])
            if cf != 0.0:
                rows.append(rc); cols.append(off_nu + np_id); vals.append(cf)
        ub.append((c1_flt / 64.0) - rhs_ij - 2e-6)
        rc += 1

    # Helper linear bounds to minimize exact worst-case Err_max
    for i in range(64):
        pid_ii = pair_lookup[(i, i)]
        rows.extend([rc, rc]); cols.extend([pid_ii, off_ap_diag + i]); vals.extend([1.0, -1.0]); ub.append(0.0); rc += 1
        r_i = i // 8
        rows.extend([rc, rc]); cols.extend([off_ap_diag + i, off_drow + r_i]); vals.extend([1.0, -1.0]); ub.append(0.0); rc += 1
    for i0 in range(64):
        for j in range(64):
            p = (i0, j) if i0 <= j else (j, i0)
            pid = pair_lookup[p]
            r_j = j // 8
            rows.extend([rc, rc]); cols.extend([pid, off_arow + i0 * 8 + r_j]); vals.extend([1.0, -1.0]); ub.append(0.0); rc += 1
    for i in range(64):
        for c in range(8):
            rows.extend([rc, rc]); cols.extend([off_beta + i * 8 + c, off_bp + i * 8 + c]); vals.extend([1.0, -1.0]); ub.append(0.0); rc += 1
    for r in range(8):
        for c in range(8):
            i = r * 8 + c
            rows.extend([rc, rc, rc]); cols.extend([off_bp + i * 8 + r, off_bp + i * 8 + c, off_brow + r]); vals.extend([1.0, 1.0, -1.0]); ub.append(0.0); rc += 1
    for i0 in range(64):
        for r in range(8):
            rows.append(rc); cols.append(off_arow + i0 * 8 + r); vals.append(1.0)
            rows.append(rc); cols.append(off_drow + r); vals.append(0.5)
            rows.append(rc); cols.append(off_brow + r); vals.append(1.0)
        rows.append(rc); cols.append(off_ap_diag + i0); vals.append(0.5)
        for c in range(8):
            rows.append(rc); cols.append(off_bp + i0 * 8 + c); vals.append(1.0)
        rows.append(rc); cols.append(idx_E); vals.append(-1.0); ub.append(0.0); rc += 1

    c_obj = np.zeros(n_vars)
    c_obj[idx_E] = 1.0
    bounds = (
        [(-20.0, 20.0)] * (n_p + 512)
        + [(-40.0, 40.0)] * 960
        + [(0.0, 40.0)] * (off_ap_diag - off_mu)
        + [(0.0, None)] * (n_vars - off_ap_diag)
    )
    res = linprog(c_obj, A_ub=csc_matrix((vals, (rows, cols)), shape=(rc, n_vars)), b_ub=np.array(ub), bounds=bounds, method="highs-ipm")
    assert res.success, f"LP failed for g_star={g_star}: {res.message}"

    # Round to clean exact Fractions with den = DEN_CERT
    x = res.x
    alpha_q = [Fraction(round(float(x[k]) * DEN_CERT), DEN_CERT) for k in range(n_p)]
    beta_q = [[Fraction(round(float(x[off_beta + i * 8 + c]) * DEN_CERT), DEN_CERT) for c in range(8)] for i in range(64)]
    lam_q = [[Fraction(round(float(x[off_lam + r * 64 + i]) * DEN_CERT), DEN_CERT) for i in range(64)] for r in range(15)]
    mu_q = [[max(Fraction(0), Fraction(round(float(x[off_mu + k * 64 + i]) * DEN_CERT), DEN_CERT)) for i in range(64)] for k in range(7)]
    nu_q = [max(Fraction(0), Fraction(round(float(x[off_nu + np_id]) * DEN_CERT), DEN_CERT)) for np_id in range(28)]

    # Exact dual feasibility clamp on alpha_q (if any (i,j,c) > b(i,j,c), decrement alpha_{ij})
    adj_cnt = 0
    for pid, (i, j) in enumerate(pairs):
        a, ap = divmod(i, 8)
        b, bp = divmod(j, 8)
        worst_v = Fraction(0)
        for c in range(8):
            bval = (0 if c in A_set[a][bp] else 1) + (0 if c in A_set[b][ap] else 1)
            lhs = alpha_q[pid] + beta_q[i][c] + beta_q[j][c]
            if lhs - bval > worst_v:
                worst_v = lhs - bval
        if worst_v > 0:
            alpha_q[pid] -= worst_v
            adj_cnt += 1

    # Exact S_{i,j} evaluation in Fraction & exact bump of c1_q so S_{i,j} >= 0 everywhere!
    alpha_mat = [[Fraction(0)] * 64 for _ in range(64)]
    for pid, (i, j) in enumerate(pairs):
        alpha_mat[i][j] = alpha_q[pid]
        alpha_mat[j][i] = alpha_q[pid]
    gamma_q = [sum(beta_q[i]) for i in range(64)]
    R_eq_q = [[Fraction(0)] * 64 for _ in range(15)]
    for a in range(8):
        for ap in range(8):
            R_eq_q[a][a * 8 + ap] = Fraction(1)
    for ap in range(7):
        for a in range(8):
            R_eq_q[8 + ap][a * 8 + ap] = Fraction(1)
    for r in range(15):
        for i in range(64):
            R_eq_q[r][i] -= Fraction(1, 8)
    D_mat_q = [[Fraction(int(round(D_mat[k, i]))) for i in range(64)] for k in range(7)]
    ind_out_q = [Fraction(int(round(ind_out[i]))) for i in range(64)]

    S_base = [[Fraction(0)] * 64 for _ in range(64)]
    min_S = Fraction(10**9)
    for i in range(64):
        for j in range(i, 64):
            s = Fraction(1, 2) * alpha_mat[i][j] + (gamma_q[i] + gamma_q[j]) * Fraction(1, 16)
            s += c1_init_q * Fraction(1, 64) - c0_q * (ind_out_q[i] + ind_out_q[j]) * Fraction(1, 16)
            s += sum(lam_q[r][i] * R_eq_q[r][j] + lam_q[r][j] * R_eq_q[r][i] for r in range(15))
            s -= Fraction(1, 2) * sum(mu_q[k][i] * D_mat_q[k][j] + mu_q[k][j] * D_mat_q[k][i] for k in range(7))
            for np_id, (k1, k2) in enumerate(nu_pairs):
                if nu_q[np_id] != 0:
                    s -= Fraction(1, 2) * nu_q[np_id] * (D_mat_q[k1][i] * D_mat_q[k2][j] + D_mat_q[k1][j] * D_mat_q[k2][i])
            S_base[i][j] = S_base[j][i] = s
            if s < min_S:
                min_S = s

    c1_exact = c1_init_q
    if min_S < 0:
        c1_exact = c1_init_q + 64 * (-min_S)
        min_S = Fraction(0)

    # Exact Fraction finite error bound Err_exact
    alpha_pos = [[max(Fraction(0), alpha_mat[i][j]) for j in range(64)] for i in range(64)]
    beta_pos = [[max(Fraction(0), beta_q[i][c]) for c in range(8)] for i in range(64)]
    diag_bound = Fraction(1, 2) * sum(max(alpha_pos[r * 8 + c][r * 8 + c] for c in range(8)) for r in range(8))
    deg_row = sum(max(beta_pos[r * 8 + c][r] + beta_pos[r * 8 + c][c] for c in range(8)) for r in range(8))
    err_exact = Fraction(0)
    for i0 in range(64):
        row_b = sum(max(alpha_pos[i0][r * 8 + c] for c in range(8)) for r in range(8)) + Fraction(1, 2) * alpha_pos[i0][i0]
        deg_i0 = sum(beta_pos[i0])
        val = row_b + diag_bound + deg_i0 + deg_row
        if val > err_exact:
            err_exact = val

    print(
        f"  g_star={g_star} (c0={c0_q}, c1_init={c1_init_q}): min_Err_LP={res.fun:.4f}, "
        f"alpha_adj={adj_cnt}, exact c1={float(c1_exact):.6f} ({c1_exact}), Err_exact={float(err_exact):.4f} ({time.time()-t0:.2f}s)",
        flush=True,
    )
    return {
        "g_star": g_star,
        "c0": fpair(c0_q),
        "c1": fpair(c1_exact),
        "err_exact": fpair(err_exact),
        "alpha": [fpair(v) for v in alpha_q],
        "beta": [[fpair(v) for v in row] for row in beta_q],
        "lam": [[fpair(v) for v in row] for row in lam_q],
        "mu": [[fpair(v) for v in row] for row in mu_q],
        "nu": [fpair(v) for v in nu_q],
    }


def compute_exact_t0(t_nonfano, cert1, cert0):
    print("\n[Part C: Exact Algebraic Deduction of t_0(C_6, 8)]", flush=True)
    c0_1 = Fraction(*cert1["c0"])
    c1_1 = Fraction(*cert1["c1"])
    err1 = Fraction(*cert1["err_exact"])
    c0_0 = Fraction(*cert0["c0"])
    c1_0 = Fraction(*cert0["c1"])
    err0 = Fraction(*cert0["err_exact"])

    # E_1(t) = A_1 * t + B_1
    A_1 = c1_1 / c0_1
    B_1 = (Fraction(196) + err1) / c0_1 + 1
    # Lower bound when g*(u, v) = 0: sum_a |N_a(u) cap N_a(v)| >= alpha_0 * t - C_0
    #Wait: t*(8 - p_0(m)) <= c1_0/c0_0 * t + (196 + err0)/c0_0. With N~ = N + 1_{i0},
    # sum_a |N_a(u) cap N_a(v)| >= sum_a N_{a,a} >= sum_a N~_{a,a} - 1 = t*p_0(m) - 1 >= (8 - c1_0/c0_0)*t - (196 + err0)/c0_0 - 1!
    alpha_0 = Fraction(8) - (c1_0 / c0_0)
    C_0 = (Fraction(196) + err0) / c0_0 + 1

    print(f"  A_1 = {float(A_1):.6f} ({A_1}), B_1 = {float(B_1):.4f}", flush=True)
    print(f"  alpha_0 = {float(alpha_0):.6f} ({alpha_0}), C_0 = {float(C_0):.4f}", flush=True)

    # Check every inequality on even t!
    def check_all(t):
        E1 = A_1 * t + B_1
        K = 2 * E1 + 1
        # Step 1: tau<=2 (t >= 17) & non-Fano tau=3
        c_step1 = (t >= 17) and (t >= t_nonfano)
        # Step 3a: S_0 != V\{u0}: (8t(t-1))/(alpha_0*t - C_0) < 8t  <=>  alpha_0*t - C_0 > t - 1
        c_3a = (alpha_0 * t - C_0) > (t - 1) and (alpha_0 * t - C_0) > 0
        # Step 3b: v in S_0 => g*(v, v_1) != 0: alpha_0*t - C_0 > (8 - alpha_0)*t + C_0 + E1
        c_3b = (alpha_0 * t - C_0) > ((8 - alpha_0) * t + C_0 + E1)
        # Step 3c: v in S_0 => tau == sigma_1: alpha_0*t - C_0 > 6*t + K
        c_3c = (alpha_0 * t - C_0) > (6 * t + K)
        # Step 4a: unique phi(a, b) via q.r >= 1 - (2K + 1)/t > 1/2
        c_4a = (2 * K + 1) * 2 < t
        # Step 4b: |S_0| > 8*(16K + 8) so S_0 intersects union G_a => x_0 exists
        lb_S0 = Fraction(8 * t * (t - 1) - (8 * t) * E1) / t  # crude lower bound: (8t(t-1) - |V\S0|*E1) >= |S0|*t => wait: exact S_0 >= ...
        # Exact double-counting clean-block bound:
        # |V_a \ G_a| <= K + 8*K + 1 = 9*K + 1 => Ga_lb = t - (9*K + 1)
        # sum_a |V_a \ G_a| <= 16*K + 8 => bad_nonG = 1 + 16*K + 8 = 16*K + 9
        Ga_lb = t - (9 * K + 1)
        c_4b = (8 * t - E1 > 0) and (Fraction(8 * t * (t - 1 - E1), 8 * t - E1) > 16 * K + 8)
        bad_nonG = 16 * K + 9
        c_5a = (t - bad_nonG >= 2)
        c_5b = (Ga_lb - 2 * K - 5 >= 1)
        return c_step1 and c_3a and c_3b and c_3c and c_4a and c_4b and c_5a and c_5b

    # Start near analytic estimate ~ 50,000, step down/up to find EXACT smallest even t_0!
    t_test = 2
    while not check_all(t_test):
        t_test += 2
    # Double-check t_test - 2 fails
    assert not check_all(t_test - 2)
    E1 = A_1 * t_test + B_1
    K = 2 * E1 + 1
    Ga_lb = t_test - (9 * K + 1)
    n0 = 8 * t_test + 1
    print(f"  EXACT smallest admissible (even) t_0(C_6, 8) = {t_test}  ==>  n_0 = {n0}", flush=True)
    print(f"  At t={t_test}: E_1={float(E1):.2f}, K={float(K):.2f}, |G_a|_min={float(Ga_lb):.2f}, |V\\G|_max={float(16*K+9):.2f}", flush=True)
    return t_test, n0, {
        "t_nonfano": t_nonfano,
        "A_1": fpair(A_1),
        "B_1": fpair(B_1),
        "alpha_0": fpair(alpha_0),
        "C_0": fpair(C_0),
        "t_0_even": t_test,
        "n_0": n0,
    }


def main():
    t0 = time.time()
    non_fano_certs, t_nonfano = part_a_non_fano_certs()
    print("\n[Part B: Universal Quadratic Stability Certificates (Exact Fraction)]", flush=True)
    cert1 = build_and_round_stability_cert(g_star=1, c0_q=Fraction(1), c1_init_q=Fraction(1, 2000))
    cert0 = build_and_round_stability_cert(g_star=0, c0_q=Fraction(1), c1_init_q=Fraction(102, 100))
    t0_val, n0_val, summary = compute_exact_t0(t_nonfano, cert1, cert0)

    os.makedirs(CERTS_DIR, exist_ok=True)
    out_path = os.path.join(CERTS_DIR, "c6_m8_rigorous_cert.json")
    payload = {
        "target": "C_6",
        "m": 8,
        "summary": summary,
        "non_fano_tau3_certs": non_fano_certs,
        "cert_g1": cert1,
        "cert_g0": cert0,
    }
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(payload, f)
    print(f"\nSaved {out_path} ({os.path.getsize(out_path)/1024:.1f} KB) in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
