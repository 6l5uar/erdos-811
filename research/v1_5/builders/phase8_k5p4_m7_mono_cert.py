r"""
Phase 8 Script 7 (Tier 2C): Build Exact Rational Flag-5 Forcing Certificate for K5_minus_P4 (m = 7).

Proves via zero-float pure-Fraction arithmetic that EVERY rainbow-(K5_minus_P4)-free
balanced 7-coloring of K_n (for all n >= n_0) satisfies monochromatic triangle density
M(G) > thresh (thus Omega(n^3) monochromatic triangles!).

Outputs: research/v1_5/certs/k5p4_m7_mono_cert.json
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import math
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def fpair(q):
    q = Fraction(q)
    return [int(q.numerator), int(q.denominator)]


def round_sig_frac(val, sig=7):
    if abs(val) <= 1e-30:
        return Fraction(0)
    exp = int(math.floor(math.log10(abs(val))))
    shift = max(6, sig - 1 - exp)
    return Fraction(int(round(val * (10 ** shift))), 10 ** shift)


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)], dtype=np.int64)
    n_T = len(allow)
    print(f"Loaded Flag5Model(7): {n_T}/{m7.num_types} K5_minus_P4-free orbits ({time.time()-t0:.2f}s)", flush=True)

    # Exact integer mono triangle count per orbit (out of 10 triangles in K_5)
    mono_cnt_full = [0] * m7.num_types
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        mono_cnt_full[oi] = sum(
            1 for a, b, c in itertools.combinations(range(5), 3)
            if adj[a][b] == adj[a][c] == adj[b][c]
        )
    mono_frac_sub = np.array([mono_cnt_full[int(oi)] / 10.0 for oi in allow], dtype=np.float64)

    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_eq = np.vstack([m7.A_bal[indep][:, allow].astype(np.float64), np.ones((1, n_T))])
    b_eq = np.zeros(rk + 1)
    b_eq[-1] = 1.0

    blk_info = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allow].astype(np.float64)
            pm = m7.v1_pair_mat
            osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]
            S5 = b["S5"][allow].astype(np.float64)
            pm = b["pair_mat"]
            osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blk_info.append({
            "name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm,
            "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz),
        })

    # Try sharpest threshold descending to 1/10000 or 0
    thresh_candidates = [
        Fraction(1, 2500),
        Fraction(1, 3000),
        Fraction(1, 4000),
        Fraction(1, 5000),
        Fraction(1, 10000),
        Fraction(0),
    ]

    for thresh_Q in thresh_candidates:
        print(f"\n--- Trying M > {thresh_Q} ({float(thresh_Q):.6f}) ---", flush=True)
        res = p4.solve_admm_strict(
            m7, allow, A_eq, b_eq, blk_info,
            cuts_A=mono_frac_sub[None, :], cuts_b=np.array([float(thresh_Q)]),
            max_iters=900,
        )
        print(f"  ADMM status={res['status']}, it={res['iters']}, worst_eig={res['worst_eig']:.2e}, dual_max={res.get('dual_max', 0):.3e}", flush=True)
        if res["status"] != "INFEASIBLE":
            continue

        # Extract candidate integer PSD vectors from Y_orbs
        cand_vecs = []
        for b in blk_info:
            bname = b["name"]
            Yo_full = np.array(res["Y_orbs"][bname], dtype=np.float64) / b["sc"]
            Ymat = Yo_full[b["pair_mat"]]
            Ymat = 0.5 * (Ymat + Ymat.T)
            ev, ec = np.linalg.eigh(Ymat)
            max_ev = float(ev[-1]) if len(ev) else 0.0
            if max_ev <= 1e-12:
                continue
            S5m = m7.S5_v1 if bname == "v1" else m7.v3_blocks[bname]["S5"]
            S5_sub = S5m[allow].astype(np.float64)
            for j in range(len(ev)):
                if ev[j] > 1e-7 * max_ev:
                    v = ec[:, j]
                    v_scale = 4000.0 / float(np.max(np.abs(v)))
                    v_int = [int(round(float(val) * v_scale)) for val in v]
                    g = math.gcd(*[abs(x) for x in v_int if x != 0])
                    if g > 1:
                        v_int = [x // g for x in v_int]
                    qo = m7.vector_to_q_orbits(bname, np.array(v_int, dtype=np.float64))
                    cand_vecs.append({"block": bname, "v_int": v_int, "s5_flt": S5_sub @ qo})

        n_bal = m7.num_bal
        n_cand = len(cand_vecs)
        A_bal_sub = m7.A_bal[:, allow].astype(np.float64)
        S5_cand = np.array([cv["s5_flt"] for cv in cand_vecs], dtype=np.float64)
        cand_sc = np.maximum(np.max(np.abs(S5_cand), axis=1), 1.0)
        S5_cand_scaled = S5_cand / cand_sc[:, None]
        cut_row_flt = float(thresh_Q) - mono_frac_sub  # constraint is cut_row >= 0 -> -u_M * cut_row?
        # Wait! Constraint is mono_frac <= thresh  <=>  (thresh - mono_frac) >= 0!
        # Since p >= 0 has A_bal @ p = 0, S5_k @ p >= 0, (thresh - mono_frac) @ p >= 0:
        # Farkas dual finds y_bal, lam_k >= 0, u_M = 1 > 0 such that:
        # y_bal^T A_bal[:, o] + sum_k lam_k s5_k[o] + u_M * (thresh - mono_frac[o]) <= -Delta < 0 for ALL o!
        n_var_lp = n_bal + n_cand + 1
        A_ub = np.zeros((n_T, n_var_lp), dtype=np.float64)
        A_ub[:, :n_bal] = A_bal_sub.T
        A_ub[:, n_bal:n_bal + n_cand] = S5_cand_scaled.T
        A_ub[:, -1] = 1.0
        b_ub = -(cut_row_flt)  # ... + 1.0 * (thresh - mono_frac) + Delta <= 0  <=>  ... + Delta <= -(thresh - mono_frac)
        c_obj = np.zeros(n_var_lp); c_obj[-1] = -1.0
        bnds = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_cand + [(None, None)]
        r_lp0 = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
        if not r_lp0.success or float(r_lp0.x[-1]) <= 1e-7:
            print(f"  Float Farkas LP failed: delta={r_lp0.x[-1] if r_lp0.success else None}", flush=True)
            continue

        lam0 = r_lp0.x[n_bal:n_bal + n_cand]
        active_ids = [idx for idx in range(n_cand) if lam0[idx] > 1e-12]
        psd_cuts_meta = []
        for idx in active_ids:
            cv = cand_vecs[idx]
            s5_f, d4_f, d3_f = m7.vector_to_exact_cut(cv["block"], cv["v_int"])
            psd_cuts_meta.append({
                "block": cv["block"],
                "v_int": cv["v_int"],
                "s5_Q": [s5_f[int(oi)] for oi in allow],
                "d4_Q": [d4_f[int(oi)] for oi in allow],
                "d3_Q": [d3_f[int(oi)] for oi in allow] if d3_f is not None else None,
            })

        n_psd = len(psd_cuts_meta)
        n_var_ex = n_bal + n_psd + 1
        S5_mat = np.array([[float(x) for x in pm["s5_Q"]] for pm in psd_cuts_meta], dtype=np.float64)
        col_sc = np.maximum(np.max(np.abs(S5_mat), axis=1), 1.0)
        S5_scaled = S5_mat / col_sc[:, None]
        A_ub_ex = np.zeros((n_T, n_var_ex), dtype=np.float64)
        A_ub_ex[:, :n_bal] = A_bal_sub.T
        A_ub_ex[:, n_bal:n_bal + n_psd] = S5_scaled.T
        A_ub_ex[:, -1] = 1.0
        c_ex = np.zeros(n_var_ex); c_ex[-1] = -1.0
        bnds_ex = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_psd + [(None, None)]
        r_ex = linprog(c_ex, A_ub=A_ub_ex, b_ub=b_ub, bounds=bnds_ex, method="highs")
        if not r_ex.success or float(r_ex.x[-1]) <= 1e-7:
            print(f"  Exact-matrix LP failed: delta={r_ex.x[-1] if r_ex.success else None}", flush=True)
            continue
        delta_max = float(r_ex.x[-1])
        print(f"  Exact-matrix LP margin: Delta_max = {delta_max:.8f} ({n_psd} active PSD vectors)", flush=True)

        # Secondary LP minimizing M_err1 while keeping Delta >= 0.85 * delta_max
        B_bal_sub = m7.B_bal[:, allow].astype(np.float64)
        D4_scaled = np.array([[float(x) for x in pm["d4_Q"]] for pm in psd_cuts_meta], dtype=np.float64) / col_sc[:, None]
        n_v2 = n_var_ex + 1
        A_ub2 = np.zeros((2 * n_T, n_v2), dtype=np.float64)
        A_ub2[:n_T, :n_var_ex] = A_ub_ex
        A_ub2[n_T:, :n_bal] = -B_bal_sub.T
        A_ub2[n_T:, n_bal:n_bal + n_psd] = D4_scaled.T
        A_ub2[n_T:, -1] = -1.0
        b_ub2 = np.concatenate([b_ub, np.zeros(n_T)])
        c2 = np.zeros(n_v2); c2[-1] = 1.0
        bnds2 = [(-1e4, 1e4)] * n_bal + [(0.0, 1e4)] * n_psd + [(0.85 * delta_max, None), (0.0, None)]
        r_lp2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=bnds2, method="highs")
        x_best = r_lp2.x[:-1] if (r_lp2.success and r_lp2.x[n_var_ex - 1] > 0.8 * delta_max) else r_ex.x

        y_Q = [round_sig_frac(float(v), sig=7) for v in x_best[:n_bal]]
        lam_Q = [round_sig_frac(max(0.0, float(v)) / float(col_sc[k]), sig=7) for k, v in enumerate(x_best[n_bal:n_bal + n_psd])]
        nz_y = [(g, y_Q[g]) for g in range(n_bal) if y_Q[g] != 0]
        nz_psd = [(k, lam_Q[k]) for k in range(n_psd) if lam_Q[k] != 0]

        # Exact Fraction check over all 1,222 K5_minus_P4-free orbits!
        coeff0_Q = []
        err1_Q = []
        err2_Q = []
        A_bal_int = m7.A_bal
        B_bal_int = m7.B_bal
        for idx_t, oi in enumerate(allow):
            oi = int(oi)
            c0 = sum(yv * int(A_bal_int[g, oi]) for g, yv in nz_y)
            c0 += sum(lv * psd_cuts_meta[k]["s5_Q"][idx_t] for k, lv in nz_psd)
            c0 += (thresh_Q - Fraction(mono_cnt_full[oi], 10))
            coeff0_Q.append(c0)

            e1_v = -sum(yv * int(B_bal_int[g, oi]) for g, yv in nz_y)
            e1_v += sum(lv * psd_cuts_meta[k]["d4_Q"][idx_t] for k, lv in nz_psd)
            err1_Q.append(e1_v)

            e2_v = Fraction(0)
            for k, lv in nz_psd:
                if psd_cuts_meta[k]["d3_Q"] is not None:
                    e2_v += lv * psd_cuts_meta[k]["d3_Q"][idx_t]
            err2_Q.append(e2_v)

        max_c0 = max(coeff0_Q)
        if max_c0 >= 0:
            print(f"  Exact Fraction rounding failed max_c0={float(max_c0):.3e} >= 0, trying next threshold...", flush=True)
            continue

        Delta_Q = -max_c0
        M_err1_Q = max(Fraction(0), max(err1_Q))
        M_err2_Q = max(Fraction(0), max(err2_Q))

        # Verify finite threshold n_0 for M(G) > thresh_Q:
        # M(G) - thresh_Q >= Delta_Q - M_err1_Q / (n - 4) - M_err2_Q / ((n - 3)*(n - 4)//2)
        def rhs_err(n):
            return M_err1_Q / (n - 4) + M_err2_Q / ((n - 3) * (n - 4) // 2)

        lo, hi = 6, 10**9
        while lo < hi:
            mid = (lo + hi) // 2
            if rhs_err(mid) < Delta_Q:
                hi = mid
            else:
                lo = mid + 1
        n0_all = lo
        rem = n0_all % 7
        n0_mod7 = n0_all if rem == 1 else (n0_all + (8 - rem) % 7)
        t0_min = (n0_mod7 - 1) // 7

        print(f"  [PURE-FRACTION VERIFIED!!] M(G) > {thresh_Q} for ALL n >= {n0_all} (balanced K_{{7t+1}}: t >= {t0_min}, n >= {n0_mod7})", flush=True)
        print(f"    Delta={float(Delta_Q):.8e}, M_err1={float(M_err1_Q):.4f}, M_err2={float(M_err2_Q):.4f}", flush=True)

        cert = {
            "problem": "Erdos 811 K5_minus_P4 m=7 Monochromatic Triangle Forcing",
            "graph_edges": g_k5p4,
            "m": 7,
            "n_orbits": n_T,
            "thresh": fpair(thresh_Q),
            "u_M": [1, 1],
            "Delta": fpair(Delta_Q),
            "M_err1": fpair(M_err1_Q),
            "M_err2": fpair(M_err2_Q),
            "n0_all": int(n0_all),
            "n0_mod7": int(n0_mod7),
            "t0": int(t0_min),
            "y_bal_nz": [{"row": int(g), "val": fpair(yv)} for g, yv in nz_y],
            "psd_cuts_nz": [
                {"block": psd_cuts_meta[k]["block"], "v_int": psd_cuts_meta[k]["v_int"], "lam": fpair(lv)}
                for k, lv in nz_psd
            ],
        }
        os.makedirs(CERTS_DIR, exist_ok=True)
        out_path = os.path.join(CERTS_DIR, "k5p4_m7_mono_cert.json")
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(cert, f, indent=2)
        print(f"  Saved {out_path} ({os.path.getsize(out_path)/1024:.1f} KB) in {time.time()-t0:.2f}s!", flush=True)
        return

    raise RuntimeError("All thresholds failed exact Fraction verification for K5_minus_P4!")


if __name__ == "__main__":
    main()
