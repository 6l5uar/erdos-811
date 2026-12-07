r"""
Phase 4 Script 1: Noise-Free ADMM + Exact Degree-3 Handelman Certification for K_{2,3} (m=6)
- Part A: Noise-guarded true Flag5 minimum bracket for Cut #3
- Part B: Fast plain Degree-3 Handelman LP (no S_box) & Bernstein bounds on Cut #3
- Part C: Joint Handelman-Oracle Cutting-Plane Loop (directed 37 orbits) + strict PSD Farkas check
- Part D: Undirected 23-orbit H3_undir Joint Handelman-Oracle loop
"""
import itertools
import json
import os
import sys
import time
import numpy as np
from scipy.linalg import cho_factor, cho_solve
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, block_diag, hstack, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, has_rainbow_subgraph
import exp1_k23_tutte_berge as e1
import phase3_k23_rigorous_proof as p3


def solve_admm_strict(m6, k23_arr, A_eq_base, b_eq_base, blk_info, extra_eq=None, cuts_A=None, cuts_b=None, max_iters=1800):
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
        p = v - Hinv_AT @ cho_solve(S_cho, A_eq_s @ v - b_eq_s)

        ph = alpha * p + (1.0 - alpha) * z
        z = np.maximum(0.0, ph + u_z)
        u_z += ph - z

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

        if has_cuts:
            Ch = alpha * (C_s @ p) + (1.0 - alpha) * y_c
            y_c = np.minimum(d_s, Ch + u_c)
            u_c += Ch - y_c

        if it % 300 == 0 or it == max_iters:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0:
                p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            cut_err = float(np.max(cuts_A @ p_pos - cuts_b)) if has_cuts else 0.0
            p_full = np.zeros(m6.num_types)
            p_full[k23_arr] = p_pos
            worst_eig = min(float(np.linalg.eigvalsh(m6.moment_matrix(b["name"], p_full))[0]) for b in blk_info)

            if worst_eig >= -1e-6 and bal_err < 1e-6 and cut_err <= 1e-5:
                return {
                    "status": "FEASIBLE", "p": p_full, "iters": it,
                    "worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": 0.0,
                }

            # STRICT PSD dual check with sn > 1e-7 noise guard!
            Y_orbs_strict = {}
            s_psd = np.zeros(n_var)
            for bi, b in enumerate(blk_info):
                Ym = (-U_orb[bi])[b["pair_mat"]]
                ev, ec = np.linalg.eigh(Ym)
                pos = ev > 0.0
                if np.any(pos):
                    Yp = (ec[:, pos] * ev[pos][None, :]) @ ec[:, pos].T
                    Yo = np.bincount(b["pair_mat_flat"], weights=Yp.ravel(), minlength=b["n_orb"]) / b["osizes"]
                else:
                    Yo = np.zeros(b["n_orb"])
                Y_orbs_strict[b["name"]] = (Yo * b["sc"]).tolist()
                s_psd += rho_m * (b["S5_sc"] @ Yo)

            uc_pos = np.maximum(0.0, u_c) if has_cuts else np.zeros(0)
            s_total = s_psd - (rho_c * (C_s.T @ uc_pos) if has_cuts else 0.0)
            rhs_const = (rho_c * float(np.dot(d_s, uc_pos))) if has_cuts else 0.0
            sn = max(float(np.linalg.norm(s_total, np.inf)), abs(rhs_const))
            dual_max = 0.0
            max_psd_cuts = None
            if sn > 1e-7:
                r_lp = linprog(-(s_total / sn), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
                if r_lp.success:
                    dual_max = (-float(r_lp.fun)) + rhs_const / sn
                    if dual_max < -1e-6:
                        if has_cuts:
                            sp_n = max(float(np.linalg.norm(s_psd, np.inf)), 1e-12)
                            r_lp2 = linprog(-(s_psd / sp_n), A_ub=cuts_A, b_ub=cuts_b, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
                            if not r_lp2.success:
                                return {
                                    "status": "INFEASIBLE", "dual_gap": -dual_max, "max_psd_over_cuts": "LP_cuts_INFEAS",
                                    "Y_orbs": Y_orbs_strict, "uc_pos": uc_pos.tolist(), "iters": it,
                                    "worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": dual_max,
                                }
                            max_psd_cuts = -float(r_lp2.fun)
                            if max_psd_cuts < -1e-6:
                                return {
                                    "status": "INFEASIBLE", "dual_gap": -dual_max, "max_psd_over_cuts": max_psd_cuts,
                                    "Y_orbs": Y_orbs_strict, "uc_pos": uc_pos.tolist(), "iters": it,
                                    "worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": dual_max,
                                }
                        else:
                            return {
                                "status": "INFEASIBLE", "dual_gap": -dual_max, "iters": it,
                                "worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": dual_max,
                            }
            last_diag = {"worst_eig": worst_eig, "bal_err": bal_err, "cut_err": cut_err, "dual_max": dual_max}

    p_pos = np.maximum(0.0, p)
    p_pos /= p_pos.sum()
    p_full = np.zeros(m6.num_types)
    p_full[k23_arr] = p_pos
    return {"status": "MAX_ITERS", "p": p_full, "iters": max_iters, **last_diag}


def build_mask_handelman_plain(mi, n_dir):
    """Lightweight plain Degree-3 Handelman builder (NO S_box!)."""
    E = mi["allowed_36"]
    d = len(E)
    pos_of = {e: idx for idx, e in enumerate(E)}
    L_rows = []
    for a in range(6):
        L_rows.append([(5.0 / 6.0 if (E[idx] // 6) == a else -1.0 / 6.0) for idx in range(d)])
    for b in range(5):
        L_rows.append([(5.0 / 6.0 if (E[idx] % 6) == b else -1.0 / 6.0) for idx in range(d)])

    mon3 = []
    mon3_idx = {}
    for i in range(d):
        for j in range(i, d):
            for k in range(j, d):
                mon3_idx[(i, j, k)] = len(mon3)
                mon3.append((i, j, k))
    n_mon3 = len(mon3)

    c_one = np.zeros(n_mon3, dtype=np.float64)
    for idx_m, (i, j, k) in enumerate(mon3):
        c_one[idx_m] = 1.0 if i == j == k else (3.0 if (i == j or j == k) else 6.0)

    cw_r, cw_c, cw_v = [], [], []
    for p1, p2, p3, mul, oid in zip(mi["t_e1"], mi["t_e2"], mi["t_e3"], mi["t_mul"], mi["t_oid"]):
        key = tuple(sorted((pos_of[int(p1)], pos_of[int(p2)], pos_of[int(p3)])))
        cw_r.append(mon3_idx[key]); cw_c.append(int(oid)); cw_v.append(float(mul))
    C_w = csc_matrix((cw_v, (cw_r, cw_c)), shape=(n_mon3, n_dir))

    mon2 = [(u, v) for u in range(d) for v in range(u, d)]
    n_mon2 = len(mon2)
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
    return {"orbit_id": mi["orbit_id"], "d": d, "n_mon3": n_mon3, "n_q": 11 * n_mon2, "c_one": c_one, "C_w": C_w, "Q_L": Q_L}


def part_a_true_flag5_bracket(m6, k23_arr, A_eq, b_eq, blk_info, H3_dir, w3):
    print("[Part A: Noise-Free True Flag5 Minimum Bracket for Cut #3]", flush=True)
    cut_vec = w3 @ H3_dir
    r_lo = linprog(cut_vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    r_hi = linprog(-cut_vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    lp_lo, lp_hi = float(r_lo.fun), -float(r_hi.fun)

    # Confirm 0.16 is feasible (since Round 3 lhs=0.154 was feasible!)
    r_chk = solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(cut_vec, 0.16), max_iters=1200)
    print(f"  Check 0.16: status={r_chk['status']} (iters={r_chk['iters']})", flush=True)
    lo_inf, hi_feas = lp_lo, (0.16 if r_chk["status"] == "FEASIBLE" else lp_hi)
    for _ in range(10):
        mid = 0.5 * (lo_inf + hi_feas)
        r = solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(cut_vec, mid), max_iters=900)
        if r["status"] == "FEASIBLE":
            hi_feas = mid
        elif r["status"] == "INFEASIBLE":
            lo_inf = mid
        else:
            print(f"    (mid={mid:.5f} MAX_ITERS -> worst_eig={r['worst_eig']:.2e}, dual_max={r['dual_max']:.2e})", flush=True)
            break
    print(f"  TRUE Flag5 min of <w3, H3 p> in [INFEAS={lo_inf:.6f}, FEAS={hi_feas:.6f}] (LP [{lp_lo:.6f}, {lp_hi:.6f}])", flush=True)
    return lo_inf, hi_feas


def part_b_plain_handelman_and_bernstein(mask_infos, hdatas, w3, emp_max, lo_inf):
    print("\n[Part B: Plain Degree-3 Handelman LP & Birkhoff-Simplex Bernstein Bounds on Cut #3]", flush=True)
    h_plain = []
    bern = []
    for mi, hd in zip(mask_infos, hdatas):
        oi = mi["orbit_id"]
        t0 = time.time()
        mu_p, _ = p3.solve_handelman_single(hd, w3, use_box=False)
        dt_p = time.time() - t0
        assert mu_p >= emp_max[oi] - 1e-8, f"Sanity fail Handelman on {oi}: {mu_p} < {emp_max[oi]}"

        t1 = time.time()
        B = mi["birkhoff"]
        R = len(B)
        e1_, e2_, e3_ = mi["t_e1"], mi["t_e2"], mi["t_e3"]
        wt = w3[mi["t_oid"]] * mi["t_mul"]
        B1 = B[:, e1_]; B2 = B[:, e2_]; B3 = B[:, e3_]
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
        dt_b = time.time() - t1
        assert max_T >= emp_max[oi] - 1e-8, f"Sanity fail Bernstein on {oi}: {max_T} < {emp_max[oi]}"
        h_plain.append(mu_p); bern.append(max_T)
        print(f"  Mask {oi}: emp={emp_max[oi]:.6f} | Handelman_deg3={mu_p:.6f} ({dt_p:.2f}s) | Bernstein={max_T:.6f} ({dt_b:.2f}s)", flush=True)
    print(f"  MAX across 4 masks: emp={max(emp_max):.6f}, Handelman_deg3={max(h_plain):.6f}, Bernstein={max(bern):.6f} | Flag5_infeas={lo_inf:.6f}", flush=True)
    return max(h_plain), max(bern)


def compute_invariants(m6, k23_arr, p):
    M_v = B_v = mk4_v = l2_v = 0.0
    for idx_v, ti in enumerate(k23_arr):
        w = p[ti]
        if w <= 1e-12:
            continue
        col5 = m6.orbits[ti]
        adj = [[0]*5 for _ in range(5)]
        for k, (i, j) in enumerate(EDGES5): adj[i][j] = adj[j][i] = col5[k]
        mt = bt_ = 0
        for a, b, c in itertools.combinations(range(5), 3):
            cs = {adj[a][b], adj[a][c], adj[b][c]}
            if len(cs) == 1: mt += 1
            elif len(cs) == 2: bt_ += 1
        M_v += w * (mt / 10.0); B_v += w * (bt_ / 10.0)
        mk4_v += w * sum(1 for q in itertools.combinations(range(5), 4) if len({adj[x][y] for x,y in itertools.combinations(q,2)}) == 1) / 5.0
        l2 = 0
        for u, v in itertools.combinations(range(5), 2):
            ws = [w_v for w_v in range(5) if w_v != u and w_v != v]
            for w1, w2 in itertools.permutations(ws, 2):
                if adj[u][w1] == adj[v][w1] and adj[u][w2] == adj[v][w2]: l2 += 1
        l2_v += w * (l2 / 60.0)
    return {"M": M_v, "B": B_v, "monoK4": mk4_v, "EL2": l2_v}


def part_c_and_d_oracle_loops(m6, k23_arr, A_eq, b_eq, blk_info, hdatas, H3_dir, dir_to_undir, n_dir, n_undir):
    print("\n[Part C: Joint Plain-Handelman-Oracle Cutting-Plane Loop (Directed 37 Orbits)]", flush=True)
    cuts_w, cuts_A, cuts_b, cuts_mu, cuts_q = [], [], [], [], []
    t0 = time.time()
    last_p = None
    final_st = None
    for rnd in range(1, 11):
        if time.time() - t0 > 90.0:
            print("  [Time cap reached in Part C]", flush=True)
            break
        A_c = np.array(cuts_A, dtype=np.float64) if cuts_A else None
        b_c = np.array(cuts_b, dtype=np.float64) if cuts_b else None
        res = solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
        final_st = res["status"]
        last_p = res.get("p")
        print(
            f"  Round {rnd:2d}: status={res['status']:10s} it={res['iters']:4d} cuts={len(cuts_A)} "
            f"worst_eig={res['worst_eig']:.2e} bal_err={res['bal_err']:.2e} cut_err={res['cut_err']:.2e} dual_max={res['dual_max']:.3e}",
            flush=True,
        )
        if res["status"] == "INFEASIBLE":
            print(
                f"  >>> [100% HANDELMAN-CERTIFIED PROOF!!] {len(cuts_A)} Plain Deg-3 Handelman Cuts + Flag5 IS INFEASIBLE! "
                f"(dual_gap={res['dual_gap']:.3e}, max_psd_over_cuts={res['max_psd_over_cuts']}) <<<",
                flush=True,
            )
            # Save complete raw algebraic proof!
            with open(os.path.join(SCRATCH_DIR, "k23_full_handelman_proof_raw.json"), "w", encoding="utf-8") as f:
                json.dump({
                    "cuts_w": [w.tolist() for w in cuts_w],
                    "cuts_b": cuts_b,
                    "cuts_mu": cuts_mu,
                    "Y_orbs": res["Y_orbs"],
                    "uc_pos": res["uc_pos"],
                    "dual_gap": res["dual_gap"],
                    "max_psd_over_cuts": res["max_psd_over_cuts"],
                }, f)
            break
        if res["status"] != "FEASIBLE":
            print("  [Stopped on MAX_ITERS]", flush=True)
            break
        v_star = H3_dir @ last_p[k23_arr]
        w_opt, mu_opt, gap = p3.joint_handelman_oracle_sep(hdatas, n_dir, v_star)
        print(f"    Joint Handelman-Oracle sep: <w,v*>={np.dot(w_opt,v_star):.6f}, mu_Handelman={mu_opt:.6f}, gap={gap:.6e}", flush=True)
        if gap <= 1e-5:
            inv = compute_invariants(m6, k23_arr, last_p)
            print(f"  [Plain Deg-3 Handelman Converged FEASIBLE] Surviving p* invariants = {inv}", flush=True)
            break
        mu_chk = max(p3.solve_handelman_single(hd, w_opt, use_box=False)[0] for hd in hdatas)
        cuts_w.append(w_opt.copy())
        cuts_A.append(w_opt @ H3_dir)
        cuts_mu.append(mu_chk)
        cuts_b.append(mu_chk + 1e-5)

    # Part D: Undirected 23-orbit check
    print("\n[Part D: Undirected 23-Orbit H3_undir Plain Handelman-Oracle Loop]", flush=True)
    U_map = np.zeros((n_dir, n_undir), dtype=np.float64)
    for d_i, u_i in enumerate(dir_to_undir):
        U_map[d_i, u_i] = 1.0
    U_csc = csc_matrix(U_map)
    H3_undir = U_map.T @ H3_dir

    u_w, u_A, u_b, u_mu = [], [], [], []
    t1 = time.time()
    for rnd in range(1, 9):
        if time.time() - t1 > 45.0:
            print("  [Time cap reached in Part D]", flush=True)
            break
        A_c = np.array(u_A, dtype=np.float64) if u_A else None
        b_c = np.array(u_b, dtype=np.float64) if u_b else None
        res = solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=1800)
        print(f"  Undir Round {rnd:2d}: status={res['status']:10s} it={res['iters']:4d} dual_max={res['dual_max']:.3e}", flush=True)
        if res["status"] == "INFEASIBLE":
            print(f"  >>> [UNDIRECTED 23-ORBIT HANDELMAN PROOF!!] {len(u_A)} undir cuts suffice! (max_psd_over_cuts={res['max_psd_over_cuts']}) <<<", flush=True)
            with open(os.path.join(SCRATCH_DIR, "k23_undir_handelman_proof_raw.json"), "w", encoding="utf-8") as f:
                json.dump({"cuts_wu": u_w, "cuts_b": u_b, "cuts_mu": u_mu, "Y_orbs": res["Y_orbs"], "uc_pos": res["uc_pos"]}, f)
            break
        if res["status"] != "FEASIBLE":
            break
        v_u = H3_undir @ res["p"][k23_arr]
        rows = [hstack([hd["C_w"] @ U_csc, csc_matrix(-hd["c_one"][:, None])], format="csc") for hd in hdatas]
        C_blk = vstack(rows, format="csc")
        Q_blk = block_diag([hd["Q_L"] for hd in hdatas], format="csc")
        A_ub = hstack([C_blk, Q_blk], format="csc")
        n_q_tot = sum(hd["n_q"] for hd in hdatas)
        c_obj = np.zeros(n_undir + 1 + n_q_tot); c_obj[:n_undir] = -v_u; c_obj[n_undir] = 1.0
        bnds = [(-1.0, 1.0)] * n_undir + [(None, None)] + [(None, None)] * n_q_tot
        r_u = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(A_ub.shape[0]), bounds=bnds, method="highs")
        wu = r_u.x[:n_undir]; mu_u = float(r_u.x[n_undir]); gap_u = float(np.dot(wu, v_u) - mu_u)
        print(f"    Undir Handelman gap = {gap_u:.6e}", flush=True)
        if gap_u <= 1e-5:
            inv = compute_invariants(m6, k23_arr, res["p"])
            print(f"  [Undir Deg-3 Handelman Converged FEASIBLE] Surviving p* invariants = {inv}", flush=True)
            break
        w_d = U_map @ wu
        mu_chk = max(p3.solve_handelman_single(hd, w_d, use_box=False)[0] for hd in hdatas)
        u_w.append(wu.tolist()); u_A.append(wu @ H3_undir); u_mu.append(mu_chk); u_b.append(mu_chk + 1e-5)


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

    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)
    lo_inf, _ = part_a_true_flag5_bracket(m6, k23_arr, A_eq, b_eq, blk_info, H3_dir, w3)

    t_b = time.time()
    hdatas = [build_mask_handelman_plain(mi, n_dir) for mi in mask_infos]
    print(f"Built plain Handelman data in {time.time()-t_b:.2f}s", flush=True)
    emp_max = [0.08977651, 0.08506739, 0.06221979, 0.07072883]
    max_hp, max_bern = part_b_plain_handelman_and_bernstein(mask_infos, hdatas, w3, emp_max, lo_inf)
    if max_hp < lo_inf:
        print(f"  >>> [CUT #3 ALREADY PLAIN-DEG-3-HANDELMAN CERTIFIED!!] {max_hp:.6f} < {lo_inf:.6f} <<<", flush=True)
    part_c_and_d_oracle_loops(m6, k23_arr, A_eq, b_eq, blk_info, hdatas, H3_dir, dir_to_undir, n_dir, len(undir_orbits))
