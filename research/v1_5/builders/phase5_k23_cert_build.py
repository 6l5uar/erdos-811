r"""
Phase 5 Script 1: Build Complete Exact Rational (Pure-Fraction) Proof Certificate for K_{2,3} (m=6)
- Part A: Clean 2-decimal cut rounding, scaled Putinar SOS3 bounds, & subset selection
- Part B: Exact rational nullspace N_Q, L D L^T positive-definite SOS3 factors, & exact Fraction residual bounds
- Part C: Integer PSD eigenvectors, exact Fraction Farkas LP, explicit finite n_0(K_{2,3}, 6), & AG(2,5) sanity
Outputs: research/v1_5/certs/k23_m6_rigorous_cert.json
"""
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))

from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, has_rainbow_subgraph
import exp1_k23_tutte_berge as e1
import phase4_k23_handelman_cert as p4


def fpair(q):
    q = Fraction(q)
    return [int(q.numerator), int(q.denominator)]


def exact_rref_nullspace(A_int):
    """Exact Fraction RREF nullspace of m x d integer matrix A_int -> (N_Q, piv_cols, free_cols)."""
    m = len(A_int)
    d = len(A_int[0])
    M = [[Fraction(A_int[r][c]) for c in range(d)] for r in range(m)]
    piv_cols = []
    row = 0
    for col in range(d):
        if row >= m:
            break
        piv = None
        for r in range(row, m):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[row], M[piv] = M[piv], M[row]
        inv = Fraction(1) / M[row][col]
        M[row] = [v * inv for v in M[row]]
        for r in range(m):
            if r != row and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [M[r][c] - fac * M[row][c] for c in range(d)]
        piv_cols.append(col)
        row += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(d) if c not in piv_set]
    k = len(free_cols)
    N_Q = [[Fraction(0) for _ in range(k)] for _ in range(d)]
    for j, fc in enumerate(free_cols):
        N_Q[fc][j] = Fraction(1)
        for pr_idx, pc in enumerate(piv_cols):
            N_Q[pc][j] = -M[pr_idx][fc]
    # Verify A_int @ N_Q == 0 identically in Fraction
    for r in range(m):
        for j in range(k):
            assert sum(Fraction(A_int[r][c]) * N_Q[c][j] for c in range(d)) == 0
    return N_Q, piv_cols, free_cols


def solve_putinar_sos3_iso(mi, w_flt, iters=6000, rho=0.05):
    """High-precision scaled Putinar SOS3 ADMM in isotropic Birkhoff basis."""
    E = mi["allowed_36"]
    d = len(E)
    pos_of = {e: idx for idx, e in enumerate(E)}
    B6 = 6.0 * mi["birkhoff"][:, E]
    m0 = np.mean(B6, axis=0)
    A_lin = np.zeros((12, d))
    for idx, e in enumerate(E):
        A_lin[e // 6, idx] = 1.0
        A_lin[6 + (e % 6), idx] = 1.0
    _, s, Vt = np.linalg.svd(A_lin, full_matrices=True)
    N = Vt[int(np.sum(s > 1e-10)):].T
    k = N.shape[1]
    Xv = (B6 - m0[None, :]) @ N
    ev_c, ec_c = np.linalg.eigh((Xv.T @ Xv) / len(Xv))
    N_iso = N @ (ec_c * np.sqrt(np.maximum(ev_c, 1e-12))[None, :])
    P = np.hstack([m0[:, None], N_iso])
    kp1 = k + 1

    mon3 = []
    mon3_idx = {}
    for a in range(kp1):
        for b in range(a, kp1):
            for c in range(b, kp1):
                mon3_idx[(a, b, c)] = len(mon3)
                mon3.append((a, b, c))
    n_m3 = len(mon3)

    T_m = np.zeros((d, d, d))
    for p1, p2, p3, mul, oid in zip(mi["t_e1"], mi["t_e2"], mi["t_e3"], mi["t_mul"], mi["t_oid"]):
        val = w_flt[int(oid)] * float(mul) / 216.0
        if val != 0.0:
            T_m[pos_of[int(p1)], pos_of[int(p2)], pos_of[int(p3)]] += val
    T_z = np.einsum("ijl,ia,jb,lc->abc", T_m, P, P, P)
    f_coef = np.zeros(n_m3)
    idx_abc = np.zeros((kp1, kp1, kp1), dtype=np.int64)
    for a in range(kp1):
        for b in range(kp1):
            for c in range(kp1):
                ix = mon3_idx[tuple(sorted((a, b, c)))]
                idx_abc[a, b, c] = ix
                f_coef[ix] += T_z[a, b, c]

    PtP = P.T @ P
    Q_gram = np.zeros((n_m3, n_m3))
    for a in range(kp1):
        for b in range(kp1):
            for c in range(kp1):
                i1 = idx_abc[a, b, c]
                for cp in range(kp1):
                    Q_gram[i1, idx_abc[a, b, cp]] += PtP[c, cp]
    Q_cho = cho_factor(Q_gram[1:, 1:] + 1e-12 * np.eye(n_m3 - 1))
    q_col0 = Q_gram[1:, 0]

    y = np.zeros(n_m3)
    y[0] = 1.0
    X = np.zeros((d, kp1, kp1))
    U_d = np.zeros((d, kp1, kp1))
    flat_idx = idx_abc.ravel()
    for it in range(1, iters + 1):
        H = np.einsum("ec,eab->abc", P, X - U_d)
        adj = np.bincount(flat_idx, weights=H.ravel(), minlength=n_m3)
        y[1:] = cho_solve(Q_cho, (f_coef[1:] / rho) + adj[1:] - q_col0)
        My = np.einsum("ec,abc->eab", P, y[idx_abc])
        Mh = 1.6 * My - 0.6 * X
        W = 0.5 * (Mh + U_d + np.swapaxes(Mh + U_d, -1, -2))
        ev, ec = np.linalg.eigh(W)
        X = np.einsum("eij,ej,ekj->eik", ec, np.maximum(ev, 0.0), ec)
        U_d += Mh - X

    Z_raw = -rho * 0.5 * (U_d + np.swapaxes(U_d, -1, -2))
    ev, ec = np.linalg.eigh(Z_raw)
    Z_psd = np.einsum("eij,ej,ekj->eik", ec, np.maximum(ev, 0.0), ec)
    Az = np.bincount(flat_idx, weights=np.einsum("ec,eab->abc", P, Z_psd).ravel(), minlength=n_m3)
    rv = Az + f_coef
    return {
        "mu": float(rv[0]),
        "eq_err": float(np.linalg.norm(rv[1:], np.inf)),
        "Z_iso": Z_psd,
        "m0": m0,
        "N_iso": N_iso,
        "P_iso": P,
    }


def part_a_clean_cuts_and_subset(m6, k23_arr, A_eq, b_eq, blk_info, mask_infos, H3_dir):
    print("[Part A: Clean 2-Decimal Cut Rounding, High-Precision Putinar SOS3, & Subset Test]", flush=True)
    with open(os.path.join(SCRATCH_DIR, "k23_tb_cuts_infeas.json"), "r", encoding="utf-8") as f:
        cuts_raw = [np.array(w, dtype=np.float64) for w in json.load(f)["cuts_w"]]

    w_clean_ints = []
    w_clean_flts = []
    for ci, w_raw in enumerate(cuts_raw):
        w_int = [int(round(100.0 * float(x))) for x in w_raw]
        w_clean_ints.append(w_int)
        w_clean_flts.append(np.array(w_int, dtype=np.float64) / 100.0)

    # Start with Cut #3 (clean /100), which already gave single-cut strict infeasibility
    sos_results = {}
    mu_sos_max = {}
    for ci in (2,):
        per_mask = []
        for mi in mask_infos:
            it_try = 7000 if mi["orbit_id"] == 3 else 4000
            r = solve_putinar_sos3_iso(mi, w_clean_flts[ci], iters=it_try, rho=0.05)
            if r["eq_err"] > 1e-9:
                r = solve_putinar_sos3_iso(mi, w_clean_flts[ci], iters=10000, rho=0.05)
            per_mask.append(r)
        sos_results[ci] = per_mask
        mu_m = max(r["mu"] for r in per_mask)
        max_err = max(r["eq_err"] for r in per_mask)
        mu_sos_max[ci] = mu_m
        ms = " ".join(f"M{i}:{per_mask[i]['mu']:.6f}" for i in range(4))
        print(f"  Cut #{ci+1} (clean /100): {ms} | max_mu={mu_m:.6f}, max_eq_err={max_err:.2e}", flush=True)

    best_idx = [2]
    A_c = (w_clean_flts[2] @ H3_dir)[None, :]
    b_c = np.array([mu_sos_max[2] + 5e-5], dtype=np.float64)
    res = p4.solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
    print(f"  Subset cut3           : status={res['status']:10s} it={res['iters']:4d} dual_max={res.get('dual_max',0):.3e} max_psd_over_cuts={res.get('max_psd_over_cuts')}", flush=True)
    assert res["status"] == "INFEASIBLE" and isinstance(res.get("max_psd_over_cuts"), float)
    print(f"  >>> Selected cut subset: cut3 ([2]), max_psd_over_cuts={res['max_psd_over_cuts']:.6f} <<<", flush=True)
    return w_clean_ints, w_clean_flts, sos_results, best_idx


def build_exact_mask_bases(mask_infos):
    print("\n[Part B.1: Building Exact Rational Nullspaces & Box Bounds for All 4 Masks]", flush=True)
    bases = []
    for mi in mask_infos:
        E = mi["allowed_36"]
        d = len(E)
        R = len(mi["birkhoff"])
        # Exact rational Birkhoff vertices in 6*M coords (exact 0/1 ints!)
        B6_int = [[int(round(6.0 * float(mi["birkhoff"][r, e]))) for e in E] for r in range(R)]
        for row in B6_int:
            assert all(v in (0, 1) for v in row)
        m0_Q = [Fraction(sum(B6_int[r][idx] for r in range(R)), R) for idx in range(d)]

        A_int = [[0] * d for _ in range(12)]
        for idx, e in enumerate(E):
            A_int[e // 6][idx] = 1
            A_int[6 + (e % 6)][idx] = 1
        for row in A_int:
            assert sum(Fraction(row[idx]) * m0_Q[idx] for idx in range(d)) == Fraction(1)

        N_Q, piv_cols, free_cols = exact_rref_nullspace(A_int)
        k = len(free_cols)
        assert len(piv_cols) + k == d

        # Exact vertex coordinates x^(r) in Q^k = entries of (B6_int[r] - m0_Q) at free_cols
        box_Q = [Fraction(1)] + [Fraction(0)] * k
        for r in range(R):
            xr = [Fraction(B6_int[r][fc]) - m0_Q[fc] for fc in free_cols]
            # Verify m0_Q + N_Q @ xr == B6_int[r]
            for c in range(d):
                val = m0_Q[c] + sum(N_Q[c][j] * xr[j] for j in range(k))
                assert val == B6_int[r][c]
            for j in range(k):
                ax = abs(xr[j])
                if ax > box_Q[j + 1]:
                    box_Q[j + 1] = ax

        # P_Q matrix d x (k+1)
        P_Q = [[m0_Q[c]] + [N_Q[c][j] for j in range(k)] for c in range(d)]
        P_Q_flt = np.array([[float(v) for v in row] for row in P_Q], dtype=np.float64)
        print(f"  Mask {mi['orbit_id']}: d={d}, k={k}, R={R}, max_box={float(max(box_Q)):.4f}", flush=True)
        bases.append({
            "orbit_id": mi["orbit_id"],
            "E": E,
            "d": d,
            "k": k,
            "R": R,
            "m0_Q": m0_Q,
            "N_Q": N_Q,
            "piv_cols": piv_cols,
            "free_cols": free_cols,
            "box_Q": box_Q,
            "P_Q": P_Q,
            "P_Q_flt": P_Q_flt,
        })
    return bases


def certify_cut_ldl_exact(w_int, mask_infos, bases, sos_per_mask, den_ld=10**8, shift_eps=1e-9):
    """Build exact L_e D_e L_e^T > 0 certificate for one cut across all 4 masks."""
    w_Q = [Fraction(x, 100) for x in w_int]
    w_min_Q = min(w_Q)
    mask_certs = []
    mu_max_Q = None

    for mi, binfo, sr in zip(mask_infos, bases, sos_per_mask):
        d = binfo["d"]
        k = binfo["k"]
        kp1 = k + 1
        E = binfo["E"]
        pos_of = {e: idx for idx, e in enumerate(E)}

        # Compute congruence S such that P_iso @ S == P_Q
        N_iso = sr["N_iso"]
        N_Q_flt = binfo["P_Q_flt"][:, 1:]
        T_mat = np.linalg.solve(N_iso.T @ N_iso, N_iso.T @ N_Q_flt)
        S = np.zeros((kp1, kp1), dtype=np.float64)
        S[0, 0] = 1.0
        S[1:, 1:] = T_mat
        p_err = float(np.max(np.abs(sr["P_iso"] @ S - binfo["P_Q_flt"])))
        assert p_err < 1e-11, f"Basis congruence mismatch: {p_err}"

        # Monomials of deg 3 in z_0..z_k
        mon3 = []
        mon3_idx = {}
        for a in range(kp1):
            for b in range(a, kp1):
                for c in range(b, kp1):
                    mon3_idx[(a, b, c)] = len(mon3)
                    mon3.append((a, b, c))
        n_m3 = len(mon3)

        # Float congruence Q_e_flt = S^T Z_e^iso S + shift_eps * I -> exact L_e D_e L_e^T rounded to Fractions
        L_int_list = []  # lower off-diag entries scaled by den_ld (diag implicitly 1)
        D_int_list = []  # diag entries scaled by den_ld
        Q_Q_list = []

        Z_iso = sr["Z_iso"]
        for e in range(d):
            Qe_flt = S.T @ Z_iso[e] @ S
            Qe_flt = 0.5 * (Qe_flt + Qe_flt.T)
            ev, ec = np.linalg.eigh(Qe_flt)
            Qe_pd = (ec * np.maximum(ev, shift_eps)[None, :]) @ ec.T
            Qe_pd = 0.5 * (Qe_pd + Qe_pd.T)
            # Float LDL^T via scipy/cholesky: Qe_pd = C C^T, extract D_j = C[j,j]^2, L[:,j] = C[:,j]/C[j,j]
            C = np.linalg.cholesky(Qe_pd)
            diag_c = np.diag(C)
            D_flt = diag_c * diag_c
            L_flt = C / diag_c[None, :]
            # Round L (strictly lower triangular) and D (strictly positive) to integer / den_ld
            L_e = [[Fraction(0)] * kp1 for _ in range(kp1)]
            L_ints = []
            for r in range(kp1):
                L_e[r][r] = Fraction(1)
                for c in range(r):
                    iv = int(round(float(L_flt[r, c]) * den_ld))
                    L_e[r][c] = Fraction(iv, den_ld)
                    L_ints.append(iv)
            D_ints = [max(1, int(round(float(D_flt[r]) * den_ld))) for r in range(kp1)]
            D_e = [Fraction(iv, den_ld) for iv in D_ints]
            L_int_list.append(L_ints)
            D_int_list.append(D_ints)

            # Exact Q_e = L_e @ diag(D_e) @ L_e^T in Fraction!
            Qe_Q = [[Fraction(0)] * kp1 for _ in range(kp1)]
            for r in range(kp1):
                for c in range(r, kp1):
                    sval = sum(L_e[r][t] * D_e[t] * L_e[c][t] for t in range(min(r, c) + 1))
                    Qe_Q[r][c] = sval
                    Qe_Q[c][r] = sval
            Q_Q_list.append(Qe_Q)

        # Exact Fraction f_coef in z basis!
        # Since 6*M = P_Q z, f(M) = sum T_m[i,j,l] (1/216) (6M_i)(6M_j)(6M_l)
        T_m_Q = {}
        for p1, p2, p3, mul, oid in zip(mi["t_e1"], mi["t_e2"], mi["t_e3"], mi["t_mul"], mi["t_oid"]):
            val = w_Q[int(oid)] * Fraction(int(mul), 216)
            if val != 0:
                key = (pos_of[int(p1)], pos_of[int(p2)], pos_of[int(p3)])
                T_m_Q[key] = T_m_Q.get(key, Fraction(0)) + val

        # Contract step by step over sparse T_m_Q keys to keep exact Fraction computation super fast!
        P_Q = binfo["P_Q"]
        # First precompute T2[(i, j, c)] = sum_l T_m_Q[i,j,l] * P_Q[l, c]
        T2 = {}
        for (i, j, l), val in T_m_Q.items():
            row_l = P_Q[l]
            for c in range(kp1):
                if row_l[c] != 0:
                    T2[(i, j, c)] = T2.get((i, j, c), Fraction(0)) + val * row_l[c]
        T1 = {}
        for (i, b, c) in [(x, y, z) for x in range(d) for y in range(kp1) for z in range(kp1)]:
            pass
        # Sparse contraction on T2:
        T1 = {}
        for (i, j, c), val in T2.items():
            row_j = P_Q[j]
            for b in range(kp1):
                if row_j[b] != 0:
                    T1[(i, b, c)] = T1.get((i, b, c), Fraction(0)) + val * row_j[b]
        f_coef_Q = [Fraction(0)] * n_m3
        for (i, b, c), val in T1.items():
            row_i = P_Q[i]
            for a in range(kp1):
                if row_i[a] != 0:
                    f_coef_Q[mon3_idx[tuple(sorted((a, b, c)))]] += val * row_i[a]

        # Exact A^*(Q) in Fraction: sum_e sum_{a,b,c} P_Q[e, c] * Q_e[a, b] -> mon3_idx[sort(a,b,c)]
        Az_Q = [Fraction(0)] * n_m3
        for e in range(d):
            Qe = Q_Q_list[e]
            Pe = P_Q[e]
            for c in range(kp1):
                pec = Pe[c]
                if pec == 0:
                    continue
                for a in range(kp1):
                    # Diagonal a==b
                    qaa = Qe[a][a]
                    if qaa != 0:
                        Az_Q[mon3_idx[tuple(sorted((a, a, c)))]] += pec * qaa
                    for b in range(a + 1, kp1):
                        qab = Qe[a][b]
                        if qab != 0:
                            Az_Q[mon3_idx[tuple(sorted((a, b, c)))]] += 2 * pec * qab

        mu0_Q = Az_Q[0] + f_coef_Q[0]
        box_Q = binfo["box_Q"]
        eps_res_Q = Fraction(0)
        for m_idx in range(1, n_m3):
            r_val = Az_Q[m_idx] + f_coef_Q[m_idx]
            if r_val != 0:
                a, b, c = mon3[m_idx]
                eps_res_Q += abs(r_val) * box_Q[a] * box_Q[b] * box_Q[c]
        mu_mask_Q = mu0_Q + eps_res_Q
        assert float(eps_res_Q) < 2e-4, f"Residual too large on mask {binfo['orbit_id']}: {float(eps_res_Q)}"
        if mu_max_Q is None or mu_mask_Q > mu_max_Q:
            mu_max_Q = mu_mask_Q

        print(
            f"    Mask {binfo['orbit_id']}: p_err={p_err:.1e}, mu0={float(mu0_Q):.6f}, "
            f"eps_res={float(eps_res_Q):.2e} -> mu_cert={float(mu_mask_Q):.7f}",
            flush=True,
        )
        mask_certs.append({
            "orbit_id": binfo["orbit_id"],
            "den_ld": den_ld,
            "L_lower_ints": L_int_list,
            "D_ints": D_int_list,
            "mu0": fpair(mu0_Q),
            "eps_res": fpair(eps_res_Q),
            "mu_cert_mask": fpair(mu_mask_Q),
        })

    # Round mu_max_Q UP cleanly to nearest 1e-6 rational so JSON & LP stay ultra clean
    mu_up_num = math.ceil(float(mu_max_Q) * 10**6)
    mu_clean_Q = Fraction(mu_up_num, 10**6)
    if mu_clean_Q < mu_max_Q:
        mu_clean_Q = Fraction(mu_up_num + 1, 10**6)
    assert mu_clean_Q >= mu_max_Q
    return {
        "w_int_over_100": w_int,
        "w_min": fpair(w_min_Q),
        "mu_exact_max": fpair(mu_max_Q),
        "mu_cert": fpair(mu_clean_Q),
        "mask_certs": mask_certs,
    }


def part_c_flag5_exact_farkas(m6, k23_arr, A_eq, b_eq, blk_info, H3_dir_Q, cut_certs):
    print("\n[Part C: Exact Rational Flag5 + Tutte-Berge Farkas Certificate & Explicit n_0]", flush=True)
    H3_dir_flt = np.array([[float(v) for v in row] for row in H3_dir_Q], dtype=np.float64)
    A_c = np.zeros((len(cut_certs), len(k23_arr)), dtype=np.float64)
    b_c = np.zeros(len(cut_certs), dtype=np.float64)
    mu_Qs = []
    cut_rows_Q = []

    for ci, cc in enumerate(cut_certs):
        w_Q = [Fraction(x, 100) for x in cc["w_int_over_100"]]
        mu_Q = Fraction(cc["mu_cert"][0], cc["mu_cert"][1])
        mu_Qs.append(mu_Q)
        row_Q = [mu_Q - sum(w_Q[o] * H3_dir_Q[o][ti] for o in range(len(w_Q))) for ti in range(len(k23_arr))]
        cut_rows_Q.append(row_Q)
        # In ADMM, constraint is (w^T H3) p <= mu -> cuts_A @ p <= cuts_b
        w_flt = np.array(cc["w_int_over_100"], dtype=np.float64) / 100.0
        A_c[ci] = w_flt @ H3_dir_flt
        b_c[ci] = float(mu_Q)

    res = p4.solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
    print(
        f"  Strict ADMM at exact mu_cert: status={res['status']}, it={res['iters']}, "
        f"dual_max={res['dual_max']:.3e}, max_psd_over_cuts={res['max_psd_over_cuts']}",
        flush=True,
    )
    assert res["status"] == "INFEASIBLE", "Expected INFEASIBLE at certified mu_cert!"

    # Extract eigenpairs in float first, keep active ones via float LP, then exact Fraction cuts!
    cand_vecs = []
    t_ex = time.time()
    for b in blk_info:
        bname = b["name"]
        Yo_full = np.array(res["Y_orbs"][bname], dtype=np.float64) / b["sc"]
        # Yo_full ALREADY holds q_o = avg_{(i,j) in o} Yp[i,j], so avg_G(Yp) = Yo_full[pair_mat]!
        Ymat = Yo_full[b["pair_mat"]]
        Ymat = 0.5 * (Ymat + Ymat.T)
        ev, ec = np.linalg.eigh(Ymat)
        max_ev = float(ev[-1]) if len(ev) else 0.0
        if max_ev <= 1e-12:
            continue
        S5m = m6.S5_v1 if bname == "v1" else m6.v3_blocks[bname]["S5"]
        S5_k23 = S5m[k23_arr].astype(np.float64)
        for j in range(len(ev)):
            if ev[j] > 1e-7 * max_ev:
                v = ec[:, j]
                v_scale = 4000.0 / float(np.max(np.abs(v)))
                v_int = [int(round(float(val) * v_scale)) for val in v]
                g = math.gcd(*[abs(x) for x in v_int if x != 0])
                if g > 1:
                    v_int = [x // g for x in v_int]
                qo = m6.vector_to_q_orbits(bname, np.array(v_int, dtype=np.float64))
                s_flt = S5_k23 @ qo
                cand_vecs.append({
                    "block": bname,
                    "v_int": v_int,
                    "s5_flt": s_flt,
                })
    print(f"  Prepared {len(cand_vecs)} candidate integer PSD vectors ({time.time()-t_ex:.2f}s)", flush=True)

    # Solve fast float Farkas LP across ALL candidate integer PSD vectors first!
    n_bal = m6.num_bal
    n_cand = len(cand_vecs)
    n_cut = len(cut_certs)
    n_var_lp = n_bal + n_cand + n_cut + 1
    n_T = len(k23_arr)
    A_bal_sub = m6.A_bal[:, k23_arr].astype(np.float64)
    S5_cand = np.array([cv["s5_flt"] for cv in cand_vecs], dtype=np.float64)
    cand_sc = np.maximum(np.max(np.abs(S5_cand), axis=1), 1.0)
    S5_cand_scaled = S5_cand / cand_sc[:, None]
    Cut_mat = np.array([[float(x) for x in row] for row in cut_rows_Q], dtype=np.float64)

    A_ub = np.zeros((n_T, n_var_lp), dtype=np.float64)
    A_ub[:, :n_bal] = A_bal_sub.T
    A_ub[:, n_bal:n_bal + n_cand] = S5_cand_scaled.T
    A_ub[:, n_bal + n_cand:n_bal + n_cand + n_cut] = Cut_mat.T
    A_ub[:, -1] = 1.0
    A_eq_lp = np.zeros((1, n_var_lp), dtype=np.float64)
    A_eq_lp[0, n_bal + n_cand:n_bal + n_cand + n_cut] = 1.0
    c_obj = np.zeros(n_var_lp, dtype=np.float64)
    c_obj[-1] = -1.0
    bnds = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_cand + [(0.0, None)] * n_cut + [(None, None)]
    res_lp0 = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(n_T), A_eq=A_eq_lp, b_eq=np.array([1.0]), bounds=bnds, method="highs")
    assert res_lp0.success and float(res_lp0.x[-1]) > 1e-6, f"Float Farkas LP failed: {res_lp0.message}"
    delta_max = float(res_lp0.x[-1])
    print(f"  Float Farkas LP margin: Delta_max = {delta_max:.8f}", flush=True)

    # Keep all active PSD vectors (plus top weights) to build exact Fraction vectors cleanly
    lam0 = res_lp0.x[n_bal:n_bal + n_cand]
    active_ids = [idx for idx in range(n_cand) if lam0[idx] > 1e-12]
    # Also include exact cuts via vector_to_exact_cut for ONLY the active vectors (~30-150 vectors)!
    psd_cuts_meta = []
    t_ex2 = time.time()
    for idx in active_ids:
        cv = cand_vecs[idx]
        s5_f, d4_f, d3_f = m6.vector_to_exact_cut(cv["block"], cv["v_int"])
        psd_cuts_meta.append({
            "block": cv["block"],
            "v_int": cv["v_int"],
            "s5_Q": [s5_f[ti] for ti in k23_arr],
            "d4_Q": [d4_f[ti] for ti in k23_arr],
            "d3_Q": [d3_f[ti] for ti in k23_arr] if d3_f is not None else None,
        })
    print(f"  Computed exact Fraction cuts for {len(psd_cuts_meta)} active PSD vectors ({time.time()-t_ex2:.2f}s)", flush=True)

    n_psd = len(psd_cuts_meta)
    n_var_lp = n_bal + n_psd + n_cut + 1
    S5_mat = np.array([[float(x) for x in pm["s5_Q"]] for pm in psd_cuts_meta], dtype=np.float64)
    col_sc = np.maximum(np.max(np.abs(S5_mat), axis=1), 1.0)
    S5_scaled = S5_mat / col_sc[:, None]
    A_ub = np.zeros((n_T, n_var_lp), dtype=np.float64)
    A_ub[:, :n_bal] = A_bal_sub.T
    A_ub[:, n_bal:n_bal + n_psd] = S5_scaled.T
    A_ub[:, n_bal + n_psd:n_bal + n_psd + n_cut] = Cut_mat.T
    A_ub[:, -1] = 1.0
    A_eq_lp = np.zeros((1, n_var_lp), dtype=np.float64)
    A_eq_lp[0, n_bal + n_psd:n_bal + n_psd + n_cut] = 1.0
    c_obj = np.zeros(n_var_lp, dtype=np.float64)
    c_obj[-1] = -1.0
    bnds = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_psd + [(0.0, None)] * n_cut + [(None, None)]
    res_lp = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(n_T), A_eq=A_eq_lp, b_eq=np.array([1.0]), bounds=bnds, method="highs")
    assert res_lp.success and float(res_lp.x[-1]) > 1e-6, f"Exact Farkas LP failed: delta={res_lp.x[-1] if res_lp.success else None}"
    delta_max = float(res_lp.x[-1])
    print(f"  Exact-matrix LP margin: Delta_max = {delta_max:.8f}", flush=True)

    # Secondary LP: minimize L1 bound M_err = max_T err1[T] while keeping Delta >= 0.85 * delta_max!
    B_bal_sub = m6.B_bal[:, k23_arr].astype(np.float64)
    D4_mat = np.array([[float(x) for x in pm["d4_Q"]] for pm in psd_cuts_meta], dtype=np.float64)
    D4_scaled = D4_mat / col_sc[:, None]
    # Add scalar variable M1 >= 0 with: -y^T B + lam_sc^T D4_scaled - M1 <= 0
    n_v2 = n_var_lp + 1
    A_ub2 = np.zeros((2 * n_T, n_v2), dtype=np.float64)
    A_ub2[:n_T, :n_var_lp] = A_ub
    A_ub2[n_T:, :n_bal] = -B_bal_sub.T
    A_ub2[n_T:, n_bal:n_bal + n_psd] = D4_scaled.T
    A_ub2[n_T:, -1] = -1.0  # - M1 <= 0
    A_eq2 = np.zeros((1, n_v2), dtype=np.float64)
    A_eq2[0, n_bal + n_psd:n_bal + n_psd + n_cut] = 1.0
    c2 = np.zeros(n_v2, dtype=np.float64)
    c2[-1] = 1.0  # minimize M1
    bnds2 = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_psd + [(0.0, None)] * n_cut + [(0.85 * delta_max, None), (0.0, None)]
    res_lp2 = linprog(c2, A_ub=A_ub2, b_ub=np.zeros(2 * n_T), A_eq=A_eq2, b_eq=np.array([1.0]), bounds=bnds2, method="highs")
    x_best = res_lp2.x[:-1] if (res_lp2.success and res_lp2.x[n_var_lp - 1] > 0.8 * delta_max) else res_lp.x

    def round_sig_frac(val, sig=7):
        if abs(val) <= 1e-30:
            return Fraction(0)
        exp = int(math.floor(math.log10(abs(val))))
        shift = max(6, sig - 1 - exp)
        return Fraction(int(round(val * (10 ** shift))), 10 ** shift)

    y_Q = [round_sig_frac(float(v), sig=7) for v in x_best[:n_bal]]
    lam_Q = [round_sig_frac(max(0.0, float(v)) / float(col_sc[k]), sig=7) for k, v in enumerate(x_best[n_bal:n_bal + n_psd])]
    u_Q = [round_sig_frac(max(0.0, float(v)), sig=7) for v in x_best[n_bal + n_psd:n_bal + n_psd + n_cut]]
    # Ensure sum(u_Q) > 0
    assert sum(u_Q) > 0

    # Keep only nonzero coefficients to keep JSON & verifier super compact!
    nz_y = [(g, y_Q[g]) for g in range(n_bal) if y_Q[g] != 0]
    nz_psd = [(k, lam_Q[k]) for k in range(n_psd) if lam_Q[k] != 0]
    print(f"  Sparse exact multipliers: nz_bal={len(nz_y)}/{n_bal}, nz_psd={len(nz_psd)}/{n_psd}, u={u_Q}", flush=True)

    # Exact Fraction verification over all 1,205 K23-free orbits!
    coeff0_Q = []
    err1_Q = []
    err2_Q = []
    A_bal_int = m6.A_bal
    B_bal_int = m6.B_bal
    for idx_t, ti in enumerate(k23_arr):
        c0 = sum(yv * int(A_bal_int[g, ti]) for g, yv in nz_y)
        c0 += sum(lv * psd_cuts_meta[k]["s5_Q"][idx_t] for k, lv in nz_psd)
        c0 += sum(u_Q[c] * cut_rows_Q[c][idx_t] for c in range(n_cut))
        coeff0_Q.append(c0)

        e1_v = -sum(yv * int(B_bal_int[g, ti]) for g, yv in nz_y)
        e1_v += sum(lv * psd_cuts_meta[k]["d4_Q"][idx_t] for k, lv in nz_psd)
        err1_Q.append(e1_v)

        e2_v = Fraction(0)
        for k, lv in nz_psd:
            if psd_cuts_meta[k]["d3_Q"] is not None:
                e2_v += lv * psd_cuts_meta[k]["d3_Q"][idx_t]
        err2_Q.append(e2_v)

    max_c0 = max(coeff0_Q)
    assert max_c0 < 0, f"Exact Fraction coeff0 NOT strictly negative: max={float(max_c0)}"
    Delta_Q = -max_c0
    M_err1_Q = max(Fraction(0), max(err1_Q))
    M_err2_Q = max(Fraction(0), max(err2_Q))
    C_tb_Q = sum(u_Q[c] * (mu_Qs[c] - Fraction(cut_certs[c]["w_min"][0], cut_certs[c]["w_min"][1])) for c in range(n_cut))

    # Binary search / scan for smallest n_0 = 6*t + 1 (or general integer n_0 >= 6) such that total error < Delta_Q
    def error_at_n(n):
        t1 = M_err1_Q / (n - 4)
        t2 = M_err2_Q / ((n - 3) * (n - 4) // 2)
        delta_n = Fraction((n - 1) ** 3, (n - 2) * (n - 3) * (n - 4)) - 1
        return t1 + t2 + delta_n * C_tb_Q

    lo, hi = 6, 10**9
    while lo < hi:
        mid = (lo + hi) // 2
        if error_at_n(mid) < Delta_Q:
            hi = mid
        else:
            lo = mid + 1
    n0_all = lo
    # Also smallest n_0 congruent to 1 mod 6:
    n0_mod6 = n0_all if (n0_all % 6 == 1) else (n0_all + (7 - n0_all % 6) % 6)
    print(
        f"  [EXACT FRACTION FARKAS VERIFIED!!] Delta={float(Delta_Q):.8f}, "
        f"M_err1={float(M_err1_Q):.4f}, M_err2={float(M_err2_Q):.4f}, C_tb={float(C_tb_Q):.4f}",
        flush=True,
    )
    print(f"  EXPLICIT FINITE THRESHOLD: ALL balanced n >= {n0_all} (first n=6t+1: {n0_mod6}, t >= {(n0_mod6-1)//6})!", flush=True)

    return {
        "y_bal_nz": [{"row": int(g), "val": fpair(yv)} for g, yv in nz_y],
        "psd_cuts_nz": [
            {"block": psd_cuts_meta[k]["block"], "v_int": psd_cuts_meta[k]["v_int"], "lam": fpair(lv)}
            for k, lv in nz_psd
        ],
        "u_cuts": [fpair(uv) for uv in u_Q],
        "Delta": fpair(Delta_Q),
        "M_err1": fpair(M_err1_Q),
        "M_err2": fpair(M_err2_Q),
        "C_tb": fpair(C_tb_Q),
        "n0_all": int(n0_all),
        "n0_mod6": int(n0_mod6),
    }


def main():
    t_start = time.time()
    m6 = Flag5Model(6)
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K23"])]
    k23_arr = np.array(k23_free, dtype=np.int64)
    mask_infos = e1.part_a_tutte_berge_masks()
    dir_orbits, dir3_to_orbit, idx_to_dir3, undir_orbits, dir_to_undir = e1.build_h3_maps()
    n_dir = len(dir_orbits)
    H3_dir_flt = e1.build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir)
    e1.precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir)
    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)

    # Exact Fraction H3_dir matrix (n_dir x len(k23_arr))
    H3_dir_Q = [[Fraction(0) for _ in range(len(k23_arr))] for _ in range(n_dir)]
    for idx_v, ti in enumerate(k23_arr):
        col5 = m6.orbits[ti]
        adj = [[0] * 5 for _ in range(5)]
        for k, (i, j) in enumerate(EDGES5):
            adj[i][j] = adj[j][i] = col5[k]
        for u, v in itertools.combinations(range(5), 2):
            ws = [w for w in range(5) if w != u and w != v]
            ps = tuple(sorted(adj[u][w] * 6 + adj[v][w] for w in ws))
            H3_dir_Q[dir3_to_orbit[ps]][idx_v] += Fraction(1, 10)

    w_ints, w_flts, sos_res, best_idx = part_a_clean_cuts_and_subset(m6, k23_arr, A_eq, b_eq, blk_info, mask_infos, H3_dir_flt)
    bases = build_exact_mask_bases(mask_infos)

    print("\n[Part B.2: Exact Rational L D L^T SOS3 Certificates for Selected Cuts]", flush=True)
    cut_certs = []
    for ci in best_idx:
        print(f"  Certifying Clean Cut #{ci+1}:", flush=True)
        cc = certify_cut_ldl_exact(w_ints[ci], mask_infos, bases, sos_res[ci], den_ld=10**8, shift_eps=1e-9)
        cut_certs.append(cc)

    farkas_cert = part_c_flag5_exact_farkas(m6, k23_arr, A_eq, b_eq, blk_info, H3_dir_Q, cut_certs)

    cert_bundle = {
        "theorem": "No finite rainbow-K23-free balanced 6-coloring of K_n exists for n >= n0_all",
        "m": 6,
        "target": "K23",
        "n_k23_free_orbits": len(k23_arr),
        "tutte_berge_bases": [
            {
                "orbit_id": b["orbit_id"],
                "edges": mask_infos[b["orbit_id"]]["edges"],
                "allowed_36": b["E"],
                "piv_cols": b["piv_cols"],
                "free_cols": b["free_cols"],
                "m0_Q": [fpair(v) for v in b["m0_Q"]],
                "N_Q": [[fpair(v) for v in row] for row in b["N_Q"]],
                "box_Q": [fpair(v) for v in b["box_Q"]],
            }
            for b in bases
        ],
        "cut_certs": cut_certs,
        "farkas_cert": farkas_cert,
    }
    os.makedirs(CERTS_DIR, exist_ok=True)
    out_path = os.path.join(CERTS_DIR, "k23_m6_rigorous_cert.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert_bundle, f)
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"\nSaved complete pure-rational certificate to {out_path} ({sz_kb:.1f} KB) in {time.time()-t_start:.2f}s", flush=True)


if __name__ == "__main__":
    main()
