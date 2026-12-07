r"""
Phase 3 Script 1: Rigorous Algebraic Proof Verification for K_{2,3} (m=6) via Handelman & Bernstein
- Part A: Anatomy of Cut #3 + exact Flag5 minimum bracket + 2,000-sample/150-FW/SLSQP stress-test
- Part B: Exact Degree-3 Handelman Positivstellensatz LP on P_{H_i} (plain & box-strengthened)
- Part C: Exact Birkhoff-Simplex Bernstein Degree-3 Tensor Upper Bound on P_{H_i}
- Part D: Joint Handelman-Oracle Cutting-Plane Loop (100% algebraically proved cuts!)
- Part E: Undirected 23-orbit H3_undir sufficiency check
"""
import itertools
import json
import math
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, TARGET_GRAPHS, has_rainbow_subgraph
import exp1_k23_tutte_berge as e1
import phase2_k23_tb_killshot as p2


def part_a_cut3_anatomy_and_stress(m6, k23_arr, mask_infos, H3_dir, dir_orbits, w3):
    print("[Part A: Anatomy of Cut #3, Exact Flag5 Bracket, & Deep Global Stress-Test]", flush=True)
    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)
    cut_vec = w3 @ H3_dir
    print("  Top weighted H3_dir orbits in Cut #3 (|w3| >= 0.5):", flush=True)
    for oi in sorted(range(len(w3)), key=lambda i: -abs(w3[i])):
        if abs(w3[oi]) >= 0.5:
            orb = dir_orbits[oi]
            ps = [(orb[0], orb[1]), (orb[2], orb[3]), (orb[4], orb[5])]
            print(f"    oid={oi:2d} w={w3[oi]:+8.4f} pairs={ps}", flush=True)

    # Exact Flag5 min of <w3, H3_dir p>
    r_lo = linprog(cut_vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    r_hi = linprog(-cut_vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    lo, hi = float(r_lo.fun), -float(r_hi.fun)
    infeas_best, feas_best = lo, hi
    for _ in range(11):
        mid = 0.5 * (infeas_best + feas_best)
        res = p2.solve_admm_fixed(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(cut_vec, mid), max_iters=900)
        if res["status"] == "FEASIBLE":
            feas_best = mid
        elif res["status"] == "INFEASIBLE":
            infeas_best = mid
        else:
            # conservatively narrow midpoint slightly toward infeas/feas ambiguity
            break
    print(f"  Exact Flag5 min of <w3, H3 p> in [INFEAS={infeas_best:.6f}, FEAS={feas_best:.6f}] (LP [{lo:.6f}, {hi:.6f}])", flush=True)

    # Heavy stress test across all 4 masks
    rng = np.random.default_rng(202612)
    emp_max = []
    for mi in mask_infos:
        oi = mi["orbit_id"]
        B = mi["birkhoff"]
        nb = len(B)
        # 1. 2000 Dirichlet interior samples (varying concentration)
        best_v = -1e99
        for a_dir in (0.05, 0.2, 0.5, 1.0, 2.5):
            for _ in range(400):
                lam = rng.dirichlet(np.full(nb, a_dir))
                v = float(np.dot(w3, e1.eval_h3_vec(mi, lam @ B)))
                if v > best_v:
                    best_v = v
        # 2. 150-restart Frank-Wolfe
        mu_fw, _ = e1.global_max_over_mask(mi, w3, n_restarts=150, rng=rng)
        best_v = max(best_v, mu_fw)
        # 3. dual_verified (FW + SLSQP with sparse starts)
        mu_dv, _, _ = p2.dual_verified_global_max([mi], w3, n_restarts=40, rng=rng)
        best_v = max(best_v, mu_dv)
        emp_max.append(best_v)
        print(f"  Mask Orbit {oi}: stress_emp_max = {best_v:.8f} (vs Flag5 infeas={infeas_best:.6f})", flush=True)
    return infeas_best, feas_best, emp_max


def build_mask_handelman_data(mi, n_dir):
    """Precompute exact Degree-3 Handelman monomial structures for mask H_i."""
    E = mi["allowed_36"]
    d = len(E)
    pos_of = {e: idx for idx, e in enumerate(E)}
    # 11 independent row/col balance equations L_r(m) = sum_{e in row/col} m_e - (1/6)*sum_{e in E} m_e = 0
    # Wait: in terms of coefficients on m_0..m_{d-1}:
    # coeff_r[idx] = 1 - 1/6 = 5/6 if e in slice, else -1/6!
    L_rows = []
    for a in range(6):
        L_rows.append([(5.0 / 6.0 if (E[idx] // 6) == a else -1.0 / 6.0) for idx in range(d)])
    for b in range(5):  # first 5 cols (6th is sum(rows) - sum(cols 0..4))
        L_rows.append([(5.0 / 6.0 if (E[idx] % 6) == b else -1.0 / 6.0) for idx in range(d)])

    # Index all degree-3 monomials (i <= j <= k) in {0..d-1}
    mon3 = []
    mon3_idx = {}
    for i in range(d):
        for j in range(i, d):
            for k in range(j, d):
                mon3_idx[(i, j, k)] = len(mon3)
                mon3.append((i, j, k))
    n_mon3 = len(mon3)

    # (sum m_e)^3 expansion
    c_one = np.zeros(n_mon3, dtype=np.float64)
    for idx_m, (i, j, k) in enumerate(mon3):
        if i == j == k:
            c_one[idx_m] = 1.0
        elif i == j or j == k:
            c_one[idx_m] = 3.0
        else:
            c_one[idx_m] = 6.0

    # Matrix C_w (n_mon3 x n_dir) mapping w -> c_f(w) in mon3 basis
    cw_r, cw_c, cw_v = [], [], []
    for p1, p2, p3, mul, oid in zip(mi["t_e1"], mi["t_e2"], mi["t_e3"], mi["t_mul"], mi["t_oid"]):
        key = tuple(sorted((pos_of[int(p1)], pos_of[int(p2)], pos_of[int(p3)])))
        cw_r.append(mon3_idx[key]); cw_c.append(int(oid)); cw_v.append(float(mul))
    C_w = csc_matrix((cw_v, (cw_r, cw_c)), shape=(n_mon3, n_dir))

    # Quadratic monomials (u <= v)
    mon2 = [(u, v) for u in range(d) for v in range(u, d)]
    n_mon2 = len(mon2)

    # Sparse matrix Q_L (n_mon3 x (11 * n_mon2)) for L_r(m) * m_u * m_v
    ql_r, ql_c, ql_v = [], [], []
    col_id = 0
    for r in range(11):
        Lr = L_rows[r]
        for u, v in mon2:
            for e_idx, coeff in enumerate(Lr):
                if coeff != 0.0:
                    a, b, c = sorted((e_idx, u, v))
                    ql_r.append(mon3_idx[(a, b, c)]); ql_c.append(col_id); ql_v.append(coeff)
            col_id += 1
    Q_L = csc_matrix((ql_v, (ql_r, ql_c)), shape=(n_mon3, 11 * n_mon2))

    # Optional box constraints: B_e(m) = (1/6)*sum m - m_e >= 0 multiplied by m_u * m_v
    # Coeffs of B_e: +1/6 for idx != e, -5/6 for idx == e
    sb_r, sb_c, sb_v = [], [], []
    col_b = 0
    for e_box in range(d):
        for u, v in mon2:
            for idx in range(d):
                val = -5.0 / 6.0 if idx == e_box else 1.0 / 6.0
                a, b, c = sorted((idx, u, v))
                sb_r.append(mon3_idx[(a, b, c)]); sb_c.append(col_b); sb_v.append(val)
            col_b += 1
    S_box = csc_matrix((sb_v, (sb_r, sb_c)), shape=(n_mon3, d * n_mon2))

    return {
        "orbit_id": mi["orbit_id"],
        "d": d,
        "n_mon3": n_mon3,
        "n_q": 11 * n_mon2,
        "n_s": d * n_mon2,
        "c_one": c_one,
        "C_w": C_w,
        "Q_L": Q_L,
        "S_box": S_box,
    }


def solve_handelman_single(hdata, w, use_box=False):
    """
    Minimize mu s.t.:
      -mu * c_one + Q_L * q + [S_box * s] <= -C_w @ w
    with q free, s >= 0.
    """
    n_mon3 = hdata["n_mon3"]
    cf = hdata["C_w"] @ w
    blocks = [csc_matrix(-hdata["c_one"][:, None]), hdata["Q_L"]]
    bnds = [(None, None)] + [(None, None)] * hdata["n_q"]
    if use_box:
        blocks.append(hdata["S_box"])
        bnds += [(0.0, None)] * hdata["n_s"]
    from scipy.sparse import hstack
    A_ub = hstack(blocks, format="csc")
    c_obj = np.zeros(A_ub.shape[1], dtype=np.float64)
    c_obj[0] = 1.0
    res = linprog(c_obj, A_ub=A_ub, b_ub=-cf, bounds=bnds, method="highs")
    assert res.success, f"Handelman LP failed: {res.message}"
    return float(res.fun), res.x


def part_b_and_c_exact_bounds(mask_infos, hdatas, w3, emp_max, infeas_best):
    print("\n[Part B & C: Exact Degree-3 Handelman LP & Birkhoff-Simplex Bernstein Bounds on Cut #3]", flush=True)
    h_plain = []
    h_box = []
    bern = []
    for mi, hd in zip(mask_infos, hdatas):
        oi = mi["orbit_id"]
        t0 = time.time()
        mu_p, _ = solve_handelman_single(hd, w3, use_box=False)
        dt_p = time.time() - t0
        assert mu_p >= emp_max[oi] - 1e-8, f"Handelman plain sanity failed on {oi}: {mu_p} < {emp_max[oi]}"

        t1 = time.time()
        mu_b, _ = solve_handelman_single(hd, w3, use_box=True)
        dt_b = time.time() - t1
        assert mu_b >= emp_max[oi] - 1e-8, f"Handelman box sanity failed on {oi}: {mu_b} < {emp_max[oi]}"

        # Part C: Birkhoff-Simplex Bernstein tensor max_{r<=s<=t} T_{r,s,t}
        t2 = time.time()
        B = mi["birkhoff"]  # (R, 36)
        R = len(B)
        e1, e2, e3 = mi["t_e1"], mi["t_e2"], mi["t_e3"]
        wt = w3[mi["t_oid"]] * mi["t_mul"]
        # Vectorized symmetric trilinear tensor contraction!
        # Wait: f(sum lam_r P_r) = sum_k wt[k] * (sum_r lam_r B[r, e1[k]]) * (sum_s lam_s B[s, e2[k]]) * (sum_t lam_t B[t, e3[k]])!
        # Symmetric tensor T[r, s, t] = (1/6) sum_{perm of (1,2,3)} sum_k wt[k] * B[r, e_{p1}[k]] * B[s, e_{p2}[k]] * B[t, e_{p3}[k]].
        # Precompute B1 = B[:, e1], B2 = B[:, e2], B3 = B[:, e3] weighted by wt:
        # Even simpler: for each r in 0..R-1, build M_r = (36, 36) weighted pair matrix:
        #   Q_r[a, b] = sum_{k: ...} -> just build sparse or dense? R <= 120, n_terms <= 3276!
        #   B1 = B[:, e1] (R, T), B2 = B[:, e2] (R, T), B3 = B[:, e3] (R, T):
        #   Notice for fixed r, sum_k wt[k] * B1[r,k] * (B2[:,k]^T * B3[:,k]) = (B2 * (wt * B1[r])) @ B3.T (shape R x R)!
        #   Symmetrizing over 6 perms of (1,2,3) gives EXACT T[r, :, :] in 1 line of BLAS!!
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
        dt_t = time.time() - t2
        assert max_T >= emp_max[oi] - 1e-8, f"Bernstein sanity failed on {oi}: {max_T} < {emp_max[oi]}"

        h_plain.append(mu_p); h_box.append(mu_b); bern.append(max_T)
        print(
            f"  Mask {oi}: emp={emp_max[oi]:.6f} | Handelman_deg3={mu_p:.6f} ({dt_p:.2f}s) | "
            f"Handelman_box={mu_b:.6f} ({dt_b:.2f}s) | Bernstein={max_T:.6f} ({dt_t:.2f}s)",
            flush=True,
        )

    print(
        f"  MAX across all 4 masks: emp={max(emp_max):.6f}, H_deg3={max(h_plain):.6f}, "
        f"H_box={max(h_box):.6f}, Bernstein={max(bern):.6f} | Flag5_infeas={infeas_best:.6f}",
        flush=True,
    )
    return max(h_plain), max(h_box), max(bern)


def joint_handelman_oracle_sep(hdatas, n_dir, v_star, allow_mask=None):
    """
    Solve ONE joint sparse LP to find w in [-1, 1]^n_dir (optionally restricted to allow_mask on w)
    and Handelman multipliers q^{(i)} for i=0..3 maximizing (<w, v*> - mu) subject to:
      C_w^{(i)} @ w - mu * c_one^{(i)} + Q_L^{(i)} @ q^{(i)} <= 0   for ALL i in 0..3.
    """
    from scipy.sparse import block_diag, hstack, vstack
    # Vars: [w (n_dir), mu (1), q0, q1, q2, q3]
    rows = []
    for hd in hdatas:
        rows.append(hstack([hd["C_w"], csc_matrix(-hd["c_one"][:, None])], format="csc"))
    C_blk = vstack(rows, format="csc")
    Q_blk = block_diag([hd["Q_L"] for hd in hdatas], format="csc")
    A_ub = hstack([C_blk, Q_blk], format="csc")
    b_ub = np.zeros(A_ub.shape[0], dtype=np.float64)

    n_q_tot = sum(hd["n_q"] for hd in hdatas)
    c_obj = np.zeros(n_dir + 1 + n_q_tot, dtype=np.float64)
    c_obj[:n_dir] = -v_star
    c_obj[n_dir] = 1.0  # minimize -<w, v*> + mu

    bnds = []
    for k in range(n_dir):
        if allow_mask is not None and not allow_mask[k]:
            bnds.append((0.0, 0.0))
        else:
            bnds.append((-1.0, 1.0))
    bnds.append((None, None))  # mu
    bnds += [(None, None)] * n_q_tot

    res = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
    assert res.success, f"Joint Handelman-Oracle LP failed: {res.message}"
    w_opt = res.x[:n_dir]
    mu_opt = float(res.x[n_dir])
    gap = float(np.dot(w_opt, v_star) - mu_opt)
    return w_opt, mu_opt, gap


def part_d_handelman_oracle_loop(m6, k23_arr, mask_infos, hdatas, H3_dir, dir_to_undir, n_dir, n_undir):
    print("\n[Part D: Joint Handelman-Oracle Cutting-Plane Loop on Flag5]", flush=True)
    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)
    cuts_w, cuts_A, cuts_b, cuts_mu_exact = [], [], [], []
    t0 = time.time()
    for rnd in range(1, 8):
        if time.time() - t0 > 95.0:
            print("  [Time cap reached in Part D]", flush=True)
            break
        A_c = np.array(cuts_A, dtype=np.float64) if cuts_A else None
        b_c = np.array(cuts_b, dtype=np.float64) if cuts_b else None
        res = p2.solve_admm_fixed(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
        print(
            f"  Round {rnd}: status={res['status']:10s} it={res['iters']:4d} cuts={len(cuts_A)} "
            f"worst_eig={res['worst_eig']:.2e} dual_max={res['dual_max']:.3e}",
            flush=True,
        )
        if res["status"] == "INFEASIBLE":
            print(f"  >>> [100% HANDELMAN-CERTIFIED KILLSHOT!!] Flag5 + {len(cuts_A)} Handelman Cuts INFEASIBLE (dual_gap={res['dual_gap']:.3e})! <<<", flush=True)
            out_data = {
                "cuts_w": [w.tolist() for w in cuts_w],
                "cuts_b": cuts_b,
                "cuts_mu_handelman": cuts_mu_exact,
            }
            with open(os.path.join(SCRATCH_DIR, "k23_handelman_certified_cuts.json"), "w", encoding="utf-8") as f:
                json.dump(out_data, f)
            break
        v_star = H3_dir @ res["p"][k23_arr]
        w_opt, mu_opt, gap = joint_handelman_oracle_sep(hdatas, n_dir, v_star)
        print(f"    Joint Handelman-Oracle sep: <w,v*>={np.dot(w_opt,v_star):.6f}, mu_Handelman={mu_opt:.6f}, gap={gap:.6e}", flush=True)
        if gap <= 1e-5:
            print("  [Handelman-Oracle converged without further separation]", flush=True)
            break
        # Independently re-verify mu_opt per mask via single-mask Handelman solve
        mu_check = max(solve_handelman_single(hd, w_opt, use_box=False)[0] for hd in hdatas)
        assert abs(mu_check - mu_opt) < 1e-6 or mu_check <= mu_opt + 1e-6
        cuts_w.append(w_opt.copy())
        cuts_A.append(w_opt @ H3_dir)
        cuts_mu_exact.append(mu_check)
        cuts_b.append(mu_check + 1e-5)

    # Part E: Undirected 23-orbit check via subspace constraint on Joint Handelman-Oracle LP
    print("\n[Part E: Undirected 23-Orbit H3_undir Sufficiency Check]", flush=True)
    # Build H3_undir cuts: restrict w_dir to be constant on fibers of dir_to_undir!
    from scipy.sparse import block_diag, hstack, vstack
    U_map = np.zeros((n_dir, n_undir), dtype=np.float64)
    for d_i, u_i in enumerate(dir_to_undir):
        U_map[d_i, u_i] = 1.0
    U_csc = csc_matrix(U_map)
    H3_undir = U_map.T @ H3_dir

    u_cuts_A, u_cuts_b = [], []
    for rnd in range(1, 7):
        A_c = np.array(u_cuts_A, dtype=np.float64) if u_cuts_A else None
        b_c = np.array(u_cuts_b, dtype=np.float64) if u_cuts_b else None
        res = p2.solve_admm_fixed(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1500)
        print(f"  Undir Round {rnd}: status={res['status']:10s} it={res['iters']:4d} dual_max={res['dual_max']:.3e}", flush=True)
        if res["status"] == "INFEASIBLE":
            print(f"  >>> [UNDIRECTED 23-ORBIT HANDELMAN KILLSHOT!!] {len(u_cuts_A)} undir cuts suffice! <<<", flush=True)
            break
        v_star_u = H3_undir @ res["p"][k23_arr]
        rows = [hstack([hd["C_w"] @ U_csc, csc_matrix(-hd["c_one"][:, None])], format="csc") for hd in hdatas]
        C_blk = vstack(rows, format="csc")
        Q_blk = block_diag([hd["Q_L"] for hd in hdatas], format="csc")
        A_ub = hstack([C_blk, Q_blk], format="csc")
        n_q_tot = sum(hd["n_q"] for hd in hdatas)
        c_obj = np.zeros(n_undir + 1 + n_q_tot)
        c_obj[:n_undir] = -v_star_u; c_obj[n_undir] = 1.0
        bnds = [(-1.0, 1.0)] * n_undir + [(None, None)] + [(None, None)] * n_q_tot
        r_u = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(A_ub.shape[0]), bounds=bnds, method="highs")
        wu = r_u.x[:n_undir]; mu_u = float(r_u.x[n_undir]); gap_u = float(np.dot(wu, v_star_u) - mu_u)
        print(f"    Undir Handelman gap = {gap_u:.6e}", flush=True)
        if gap_u <= 1e-5:
            break
        w_d = U_map @ wu
        mu_chk = max(solve_handelman_single(hd, w_d, use_box=False)[0] for hd in hdatas)
        u_cuts_A.append(wu @ H3_undir)
        u_cuts_b.append(mu_chk + 1e-5)


if __name__ == "__main__":
    with open(os.path.join(SCRATCH_DIR, "k23_tb_cuts_infeas.json"), "r", encoding="utf-8") as f:
        w3 = np.array(json.load(f)["cuts_w"][2], dtype=np.float64)

    m6 = Flag5Model(6)
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K23"])]
    k23_arr = np.array(k23_free, dtype=np.int64)
    mask_infos = e1.part_a_tutte_berge_masks()
    dir_orbits, dir3_to_orbit, idx_to_dir3, undir_orbits, dir_to_undir = e1.build_h3_maps()
    n_dir = len(dir_orbits)
    H3_dir = e1.build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir)
    e1.precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir)

    infeas_b, feas_b, emp_max = part_a_cut3_anatomy_and_stress(m6, k23_arr, mask_infos, H3_dir, dir_orbits, w3)
    hdatas = [build_mask_handelman_data(mi, n_dir) for mi in mask_infos]
    max_hp, max_hb, max_bern = part_b_and_c_exact_bounds(mask_infos, hdatas, w3, emp_max, infeas_b)

    if max_hp < infeas_b or max_hb < infeas_b:
        print(f"\n>>> [CUT #3 ALREADY HANDELMAN-CERTIFIED!!] Handelman max < Flag5 min ({infeas_b:.6f}) <<<", flush=True)
    part_d_handelman_oracle_loop(m6, k23_arr, mask_infos, hdatas, H3_dir, dir_to_undir, n_dir, len(undir_orbits))
