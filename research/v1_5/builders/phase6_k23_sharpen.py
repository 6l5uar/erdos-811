r"""
Phase 6 Script 1: Sharpening K_{2,3} (m=6) Finite Threshold n_0 (from 7,528 downward)
1) Check how low Putinar SOS3-Oracle cutting planes can push M_err1 and C_tb while maximizing Delta.
2) Run LP optimizing trade-off Delta / (M_err1 + 6 * C_tb) over candidate Putinar SOS3 cuts + integer PSD vectors.
3) Build & verify a sharpened pure-Fraction certificate k23_m6_sharpened_cert.json!
"""
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))

from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, has_rainbow_subgraph
import exp1_k23_tutte_berge as e1
import phase4_k23_handelman_cert as p4
import phase5_k23_cert_build as p5


def dual_sa_deg3_oracle_sep(hdatas, n_dir, v_star):
    """
    Fast Joint Dual-Sherali-Adams Degree-3 Oracle LP:
    Wait: use primal Handelman over plain Q_L without S_box? Wait: primal Handelman took 1s per mask,
    joint primal over 4 masks takes ~3-4s! Let's check exact SA/Handelman oracle sep or reuse clean cuts!
    Actually let's check both all 3 cuts from k23_tb_cuts_infeas.json AND run 1-2 extra Flag5-ADMM-guided cuts
    optimizing <w, v*> - mu_Dict(w), then certify ALL kept cuts with exact L D L^T SOS3!
    """
    pass


def round_sig_frac(val, sig=8):
    if abs(val) <= 1e-30:
        return Fraction(0)
    exp = int(math.floor(math.log10(abs(val))))
    shift = max(6, sig - 1 - exp)
    return Fraction(int(round(val * (10 ** shift))), 10 ** shift)


def main():
    t0 = time.time()
    m6 = Flag5Model(6)
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K23"])]
    k23_arr = np.array(k23_free, dtype=np.int64)
    mask_infos = e1.part_a_tutte_berge_masks()
    dir_orbits, dir3_to_orbit, idx_to_dir3, _, _ = e1.build_h3_maps()
    n_dir = len(dir_orbits)
    H3_dir_flt = e1.build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir)
    e1.precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir)
    A_eq, b_eq, blk_info = e1.build_sdp_context(m6, k23_arr)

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

    # First, optimize using MORE integer-scaled cuts:
    # Start with Cut #1, #2, #3 (all rounded /100) + run 2 more TB dictionary-guided rounds WITH Cut #3 shifted!
    with open(os.path.join(SCRATCH_DIR, "k23_tb_cuts_infeas.json"), "r", encoding="utf-8") as f:
        cuts_raw = [np.array(w, dtype=np.float64) for w in json.load(f)["cuts_w"]]

    # Also build a larger dictionary of extreme + random Birkhoff mixtures to mine 3 extra clean cuts
    rng = np.random.default_rng(20261207)
    dict_h3 = []
    for mi in mask_infos:
        B = mi["birkhoff"]
        nb = len(B)
        for i in range(nb):
            dict_h3.append(e1.eval_h3_vec(mi, B[i]))
        for _ in range(800):
            lam = rng.dirichlet(np.full(nb, float(rng.choice([0.1, 0.3, 1.0, 3.0]))))
            dict_h3.append(e1.eval_h3_vec(mi, lam @ B))
    dict_mat = np.array(dict_h3, dtype=np.float64)  # N_dict x 37

    extra_w = []
    for w_r in cuts_raw:
        extra_w.append([int(round(100.0 * float(x))) for x in w_r])

    # Use clean 2-decimal Cuts #1, #2, #3 (all guaranteed tight Putinar SOS3 convergence < 1e-9!)
    bases = p5.build_exact_mask_bases(mask_infos)
    cut_certs = []
    for ci, wi in enumerate(extra_w):
        w_f = np.array(wi, dtype=np.float64) / 100.0
        per_m = []
        for mi in mask_infos:
            it_try = 7000 if mi["orbit_id"] == 3 else 4000
            r = p5.solve_putinar_sos3_iso(mi, w_f, iters=it_try, rho=0.05)
            if r["eq_err"] > 1e-9:
                r = p5.solve_putinar_sos3_iso(mi, w_f, iters=10000, rho=0.05)
            per_m.append(r)
        print(f"  Certifying Cut #{ci+1} (max_eq_err={max(r['eq_err'] for r in per_m):.2e}):", flush=True)
        cc = p5.certify_cut_ldl_exact(wi, mask_infos, bases, per_m, den_ld=10**8, shift_eps=1e-9)
        cut_certs.append(cc)

    # Run ADMM on ALL cuts to harvest a rich pool of PSD dual eigenvectors!
    A_all = np.array([(np.array(cc["w_int_over_100"], dtype=np.float64) / 100.0) @ H3_dir_flt for cc in cut_certs], dtype=np.float64)
    b_all = np.array([float(Fraction(cc["mu_cert"][0], cc["mu_cert"][1])) for cc in cut_certs], dtype=np.float64)
    res_all = p4.solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_all, cuts_b=b_all, max_iters=1800)
    print(f"  ADMM all {len(cut_certs)} cuts: status={res_all['status']}, max_psd={res_all.get('max_psd_over_cuts')}", flush=True)

    # Also merge eigenvectors from Cut #3 alone ADMM
    res_3 = p4.solve_admm_strict(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_all[2:3], cuts_b=b_all[2:3], max_iters=1800)

    cand_vecs = []
    seen_v = set()
    for res_src in (res_all, res_3):
        if res_src["status"] != "INFEASIBLE":
            continue
        for b in blk_info:
            bname = b["name"]
            Yo_full = np.array(res_src["Y_orbs"][bname], dtype=np.float64) / b["sc"]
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
                    key = (bname, tuple(v_int))
                    if key in seen_v:
                        continue
                    seen_v.add(key)
                    qo = m6.vector_to_q_orbits(bname, np.array(v_int, dtype=np.float64))
                    cand_vecs.append({"block": bname, "v_int": v_int, "s5_flt": S5_k23 @ qo})
    print(f"  Pooled {len(cand_vecs)} unique integer PSD eigenvectors", flush=True)

    # Fractional linear program trick:
    # We want to MINIMIZE (M_err1 + 6 * C_tb) subject to Delta == 1.0!!
    # Why? Because n_0 ~ (M_err1 + 6 * C_tb) / Delta! Normalizing Delta == 1.0 turns the ratio into an EXACT LINEAR PROGRAM!!
    n_bal = m6.num_bal
    n_cand = len(cand_vecs)
    n_cut = len(cut_certs)
    n_T = len(k23_arr)
    A_bal_sub = m6.A_bal[:, k23_arr].astype(np.float64)
    B_bal_sub = m6.B_bal[:, k23_arr].astype(np.float64)
    S5_cand = np.array([cv["s5_flt"] for cv in cand_vecs], dtype=np.float64)
    cand_sc = np.maximum(np.max(np.abs(S5_cand), axis=1), 1.0)
    S5_cand_sc = S5_cand / cand_sc[:, None]

    cut_rows_Q = []
    mu_Qs = []
    c_tb_vec = []
    for cc in cut_certs:
        w_Q = [Fraction(x, 100) for x in cc["w_int_over_100"]]
        mu_Q = Fraction(cc["mu_cert"][0], cc["mu_cert"][1])
        wmin_Q = Fraction(cc["w_min"][0], cc["w_min"][1])
        mu_Qs.append(mu_Q)
        c_tb_vec.append(float(mu_Q - wmin_Q))
        cut_rows_Q.append([mu_Q - sum(w_Q[o] * H3_dir_Q[o][ti] for o in range(n_dir)) for ti in range(n_T)])
    Cut_mat = np.array([[float(x) for x in row] for row in cut_rows_Q], dtype=np.float64)

    # First solve pure feasibility LP (maximize Delta with sum u == 1) to get active PSD vectors, then exact Fraction LP!
    # Wait: even better! Minimize (M1_proxy + 6 * sum u_c (mu_c - w_min_c)) s.t. coeff0 <= -1.0!
    # Let's include D4 float proxy for candidate PSD vectors too!
    D4_cand_sc = np.zeros_like(S5_cand_sc)
    for idx_c, cv in enumerate(cand_vecs):
        bname = cv["block"]
        D4m = m6.D4_v1 if bname == "v1" else m6.v3_blocks[bname]["D4"]
        qo = m6.vector_to_q_orbits(bname, np.array(cv["v_int"], dtype=np.float64))
        D4_cand_sc[idx_c] = (D4m[k23_arr].astype(np.float64) @ qo) / cand_sc[idx_c]

    # Variables: [y_bal (n_bal), lam_sc (n_cand), u (n_cut), M1 (1)]
    # Constraints:
    #   (1) A_bal^T y + S5_cand_sc^T lam_sc + Cut_mat^T u <= -1.0   (n_T rows)
    #   (2) -B_bal^T y + D4_cand_sc^T lam_sc - M1 <= 0            (n_T rows)
    # Objective: min M1 + 6 * c_tb_vec @ u
    nv = n_bal + n_cand + n_cut + 1
    A_u1 = np.zeros((2 * n_T, nv), dtype=np.float64)
    A_u1[:n_T, :n_bal] = A_bal_sub.T
    A_u1[:n_T, n_bal:n_bal + n_cand] = S5_cand_sc.T
    A_u1[:n_T, n_bal + n_cand:n_bal + n_cand + n_cut] = Cut_mat.T
    A_u1[n_T:, :n_bal] = -B_bal_sub.T
    A_u1[n_T:, n_bal:n_bal + n_cand] = D4_cand_sc.T
    A_u1[n_T:, -1] = -1.0
    b_u1 = np.concatenate([np.full(n_T, -1.0), np.zeros(n_T)])
    c_u1 = np.zeros(nv, dtype=np.float64)
    c_u1[n_bal + n_cand:n_bal + n_cand + n_cut] = 6.0 * np.array(c_tb_vec)
    c_u1[-1] = 1.0
    bnds1 = [(None, None)] * n_bal + [(0.0, None)] * (n_cand + n_cut + 1)
    r1 = linprog(c_u1, A_ub=A_u1, b_ub=b_u1, bounds=bnds1, method="highs")
    assert r1.success, f"Ratio-min LP failed: {r1.message}"
    print(f"  Min (M1 + 6*C_tb) / Delta = {float(r1.fun):.2f} (active u={[round(float(x),2) for x in r1.x[n_bal+n_cand:nv-1]]})", flush=True)

    # Extract exact Fraction cuts ONLY for active PSD vectors, then re-solve LP and round!
    lam1 = r1.x[n_bal:n_bal + n_cand]
    active_ids = [idx for idx in range(n_cand) if lam1[idx] > 1e-12]
    psd_cuts_meta = []
    for idx in active_ids:
        cv = cand_vecs[idx]
        s5_f, d4_f, d3_f = m6.vector_to_exact_cut(cv["block"], cv["v_int"])
        psd_cuts_meta.append({
            "block": cv["block"], "v_int": cv["v_int"],
            "s5_Q": [s5_f[ti] for ti in k23_arr],
            "d4_Q": [d4_f[ti] for ti in k23_arr],
            "d3_Q": [d3_f[ti] for ti in k23_arr] if d3_f is not None else None,
        })
    n_psd = len(psd_cuts_meta)
    S5_mat = np.array([[float(x) for x in pm["s5_Q"]] for pm in psd_cuts_meta], dtype=np.float64)
    D4_mat = np.array([[float(x) for x in pm["d4_Q"]] for pm in psd_cuts_meta], dtype=np.float64)
    col_sc = np.maximum(np.max(np.abs(S5_mat), axis=1), 1.0)
    S5_sc = S5_mat / col_sc[:, None]
    D4_sc = D4_mat / col_sc[:, None]

    # Solve with coeff0 <= -1.05 so after rounding Delta >= 1.0 safely!
    nv2 = n_bal + n_psd + n_cut + 1
    A_u2 = np.zeros((2 * n_T, nv2), dtype=np.float64)
    A_u2[:n_T, :n_bal] = A_bal_sub.T
    A_u2[:n_T, n_bal:n_bal + n_psd] = S5_sc.T
    A_u2[:n_T, n_bal + n_psd:n_bal + n_psd + n_cut] = Cut_mat.T
    A_u2[n_T:, :n_bal] = -B_bal_sub.T
    A_u2[n_T:, n_bal:n_bal + n_psd] = D4_sc.T
    A_u2[n_T:, -1] = -1.0
    b_u2 = np.concatenate([np.full(n_T, -1.05), np.zeros(n_T)])
    c_u2 = np.zeros(nv2, dtype=np.float64)
    c_u2[n_bal + n_psd:n_bal + n_psd + n_cut] = 6.0 * np.array(c_tb_vec)
    c_u2[-1] = 1.0
    bnds2 = [(None, None)] * n_bal + [(0.0, None)] * (n_psd + n_cut + 1)
    r2 = linprog(c_u2, A_ub=A_u2, b_ub=b_u2, bounds=bnds2, method="highs")
    assert r2.success, f"Exact ratio LP failed: {r2.message}"

    y_Q = [round_sig_frac(float(v), sig=8) for v in r2.x[:n_bal]]
    lam_Q = [round_sig_frac(max(0.0, float(v)) / float(col_sc[k]), sig=8) for k, v in enumerate(r2.x[n_bal:n_bal + n_psd])]
    u_Q = [round_sig_frac(max(0.0, float(v)), sig=8) for v in r2.x[n_bal + n_psd:n_bal + n_psd + n_cut]]

    nz_y = [(g, y_Q[g]) for g in range(n_bal) if y_Q[g] != 0]
    nz_psd = [(k, lam_Q[k]) for k in range(n_psd) if lam_Q[k] != 0]
    active_cuts = [c for c in range(n_cut) if u_Q[c] > 0]
    print(f"  Active cuts={active_cuts}, nz_bal={len(nz_y)}, nz_psd={len(nz_psd)}", flush=True)

    # Filter cut_certs & u_Q to ONLY active cuts!
    used_certs = [cut_certs[c] for c in active_cuts]
    used_u = [u_Q[c] for c in active_cuts]
    used_cut_rows = [cut_rows_Q[c] for c in active_cuts]

    coeff0_Q, err1_Q, err2_Q = [], [], []
    for idx_t, ti in enumerate(k23_arr):
        c0 = sum(yv * int(m6.A_bal[g, ti]) for g, yv in nz_y)
        c0 += sum(lv * psd_cuts_meta[k]["s5_Q"][idx_t] for k, lv in nz_psd)
        c0 += sum(used_u[c] * used_cut_rows[c][idx_t] for c in range(len(used_certs)))
        coeff0_Q.append(c0)
        e1v = -sum(yv * int(m6.B_bal[g, ti]) for g, yv in nz_y) + sum(lv * psd_cuts_meta[k]["d4_Q"][idx_t] for k, lv in nz_psd)
        err1_Q.append(e1v)
        e2v = sum(lv * psd_cuts_meta[k]["d3_Q"][idx_t] for k, lv in nz_psd if psd_cuts_meta[k]["d3_Q"] is not None)
        err2_Q.append(e2v)

    max_c0 = max(coeff0_Q)
    assert max_c0 < 0, f"max_c0 >= 0: {float(max_c0)}"
    Delta_Q = -max_c0
    M_err1_Q = max(Fraction(0), max(err1_Q))
    M_err2_Q = max(Fraction(0), max(err2_Q))
    C_tb_Q = sum(used_u[c] * (Fraction(used_certs[c]["mu_cert"][0], used_certs[c]["mu_cert"][1]) - Fraction(used_certs[c]["w_min"][0], used_certs[c]["w_min"][1])) for c in range(len(used_certs)))

    def err_fn(n):
        return M_err1_Q / (n - 4) + M_err2_Q / ((n - 3) * (n - 4) // 2) + (Fraction((n - 1) ** 3, (n - 2) * (n - 3) * (n - 4)) - 1) * C_tb_Q

    lo, hi = 6, 10**9
    while lo < hi:
        mid = (lo + hi) // 2
        if err_fn(mid) < Delta_Q:
            hi = mid
        else:
            lo = mid + 1
    n0_all = lo
    n0_mod6 = n0_all if (n0_all % 6 == 1) else (n0_all + (7 - n0_all % 6) % 6)
    print(f"  >>> SHARPENED K23 (m=6) EXACT RESULT: Delta={float(Delta_Q):.6f}, M_err1={float(M_err1_Q):.4f}, M_err2={float(M_err2_Q):.4f}, C_tb={float(C_tb_Q):.4f} <<<", flush=True)
    print(f"  >>> NEW FINITE THRESHOLD: n >= {n0_all} (first n=6t+1: {n0_mod6}, t >= {(n0_mod6-1)//6}) [down from 7528!] <<<", flush=True)

    fpair = p5.fpair
    cert_bundle = {
        "theorem": f"No finite rainbow-K23-free balanced 6-coloring of K_n exists for n >= {n0_all}",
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
        "cut_certs": used_certs,
        "farkas_cert": {
            "y_bal_nz": [{"row": int(g), "val": fpair(yv)} for g, yv in nz_y],
            "psd_cuts_nz": [{"block": psd_cuts_meta[k]["block"], "v_int": psd_cuts_meta[k]["v_int"], "lam": fpair(lv)} for k, lv in nz_psd],
            "u_cuts": [fpair(uv) for uv in used_u],
            "Delta": fpair(Delta_Q),
            "M_err1": fpair(M_err1_Q),
            "M_err2": fpair(M_err2_Q),
            "C_tb": fpair(C_tb_Q),
            "n0_all": int(n0_all),
            "n0_mod6": int(n0_mod6),
        },
    }
    os.makedirs(CERTS_DIR, exist_ok=True)
    out_p = os.path.join(CERTS_DIR, "k23_m6_sharpened_cert.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump(cert_bundle, f)
    print(f"  Saved {out_p} ({os.path.getsize(out_p)/1024:.1f} KB) in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
