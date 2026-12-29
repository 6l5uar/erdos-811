#!/usr/bin/env python3
"""
Builder for Bowtie (m = 6) Exact Rational `rain`-Only PSD Stability Certificate.

Proves via Flag5 + 3 active `rain`-block PSD cuts that for every balanced 6-coloring
of K_{6t+1} (n = 6t + 1 >= n_0) avoiding rainbow Bowtie:
  1. Pure non-W33 (W33 == 0) is IMPOSSIBLE (every non-W33 Bowtie-free K5 orbit satisfies
     (n_0 - 4) * gap - e4 >= L > 0 with gap > 0).
  2. Quantitative stability lower bound:
       |W33(c)| / |U_5(n)| >= P / Q > 0
     for explicit positive integers P, Q valid uniformly for ALL n >= n_0!

Matches the exact JSON schema and integer scaling of research/cert_K4_minus_m5_rain_only.json
(with m = 6, `rain` cuts using canonical color ordering (0, 1, 2) on the rainbow triangle).

Single-threaded (OMP_NUM_THREADS=1).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys
import json
import math
import time
import itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_RESEARCH = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, REPO_RESEARCH)
import flag5_core as fc

CERT_PATH = os.path.abspath(os.path.join(HERE, "..", "certs", "cert_bowtie_nonW33_rain_psd.json"))


def is_wcut_33(col5) -> bool:
    """True (3,3) W_cut membership: bipartition (A, B) with <=3 internal and <=3 cross disjoint colors."""
    for mask in range(16):
        side = [0] + [(mask >> (i - 1)) & 1 for i in range(1, 5)]
        c_in, c_cross = set(), set()
        for idx, (u, v) in enumerate(fc.EDGES5):
            c = col5[idx]
            if side[u] == side[v]:
                c_in.add(c)
            else:
                c_cross.add(c)
        if len(c_in) <= 3 and len(c_cross) <= 3 and c_in.isdisjoint(c_cross):
            return True
    return False


def main():
    t0 = time.time()
    print("=== Building Bowtie (m = 6) Exact Rational rain-Only PSD Stability Certificate ===", flush=True)
    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    m6 = fc.Flag5Model(6, orbits=bf_orbits)
    N_T = m6.num_types
    n_bal = m6.num_bal

    non_w33 = [i for i, o in enumerate(bf_orbits) if not is_wcut_33(o)]
    w33_only = [i for i, o in enumerate(bf_orbits) if is_wcut_33(o)]
    print(f"  All orbits={len(all_orbits)}, Bowtie-free={N_T}, non-W33={len(non_w33)}, W33={len(w33_only)}, bal_rows={n_bal} ({time.time()-t0:.2f}s)", flush=True)

    res = m6.solve_sdp_cutting_plane(non_w33, blocks=("rain",), max_iters=30, verbose=True)
    assert res["status"] == "INFEASIBLE", f"Expected INFEASIBLE, got {res['status']}"
    cuts_meta = res["cuts_meta"]
    print(f"  Float SDP infeasible in {res['iters']} iter(s), {len(cuts_meta)} raw rain cuts, margin={res['margin']:.6e}", flush=True)

    A_sub = m6.A_bal[:, non_w33].astype(np.float64)
    B_sub = m6.B_bal[:, non_w33].astype(np.float64)
    A_w33 = m6.A_bal[:, w33_only].astype(np.float64)
    B_w33 = m6.B_bal[:, w33_only].astype(np.float64)
    n_non = len(non_w33)
    n_w33 = len(w33_only)

    # Try small quantization scales for the rain cut vectors v_int
    best_cert = None
    for q_scale in [2, 3, 4, 6, 8, 10, 12, 16, 20, 24, 32]:
        q_cuts = []
        S_cols = []
        seen_v = set()
        for bname, v in cuts_meta:
            assert bname == "rain"
            v_int = [int(round(float(x) * q_scale)) for x in v]
            g = 0
            for x in v_int:
                g = math.gcd(g, abs(x))
            if g == 0:
                continue
            if g > 1:
                v_int = [x // g for x in v_int]
            # Canonical sign: first nonzero entry positive
            for x in v_int:
                if x != 0:
                    if x < 0:
                        v_int = [-z for z in v_int]
                    break
            vt = tuple(v_int)
            if vt in seen_v:
                continue
            seen_v.add(vt)
            q_o = m6.vector_to_q_orbits("rain", np.array(v_int, dtype=np.float64))
            S5_mat = m6.v3_blocks["rain"]["S5"]
            s_vec = S5_mat[non_w33].astype(np.float64) @ q_o
            sc = float(np.max(np.abs(s_vec)))
            if sc < 1e-12:
                continue
            q_cuts.append((bname, v_int, sc))
            S_cols.append(s_vec / sc)

        if not q_cuts:
            continue
        n_cuts = len(q_cuts)
        S_mat = np.array(S_cols, dtype=np.float64)

        # Reweighted L1 sparse dual LP on non_w33:
        #   A_sub^T y - S_mat^T w >= 1,  w >= 0
        w_y = np.ones(n_bal)
        w_c = np.full(n_cuts, 10.0)
        feasible_q = False
        y_sol = w_sol = None
        for rd in range(4):
            c_obj = np.concatenate([w_y, w_y, w_c])
            A_ub = np.hstack([-A_sub.T, A_sub.T, S_mat.T])
            b_ub = -np.ones(n_non)
            lp = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
            if not lp.success:
                break
            feasible_q = True
            y_sol = lp.x[:n_bal] - lp.x[n_bal:2 * n_bal]
            w_sol = lp.x[2 * n_bal:]
            w_y = 1.0 / (np.abs(y_sol) + 1e-3)
            w_c = 10.0 / (w_sol + 1e-4)

        if not feasible_q:
            print(f"  q_scale={q_scale:2d}: not yet separating", flush=True)
            continue

        act_cuts = [k for k in range(n_cuts) if w_sol[k] > 1e-7]
        print(f"  q_scale={q_scale:2d}: FEASIBLE dual! active_cuts={len(act_cuts)}/{n_cuts}", flush=True)

        # Exact Fraction matrices for the active rain cuts
        exact_cuts_data = []
        S5_non_cols, D4_non_cols = [], []
        S5_w33_cols, D4_w33_cols = [], []
        for k in act_cuts:
            bname, v_int, sc = q_cuts[k]
            s5_f, d4_f, d3_f = m6.vector_to_exact_cut(bname, v_int)
            assert d3_f is None
            exact_cuts_data.append((bname, v_int, s5_f, d4_f))
            S5_non_cols.append([float(s5_f[ti]) for ti in non_w33])
            D4_non_cols.append([float(d4_f[ti]) for ti in non_w33])
            S5_w33_cols.append([float(s5_f[ti]) for ti in w33_only])
            D4_w33_cols.append([float(d4_f[ti]) for ti in w33_only])

        na_c = len(act_cuts)
        S5_non = np.array(S5_non_cols, dtype=np.float64)
        D4_non = np.array(D4_non_cols, dtype=np.float64)
        S5_w33 = np.array(S5_w33_cols, dtype=np.float64)
        D4_w33 = np.array(D4_w33_cols, dtype=np.float64)

        # Optimize balance weights y and cut weights w >= 0 for BOTH strong stability ratio rho
        # AND small n_0!
        # Minimize U_lead (where g_w33 = A_w33^T y - S5_w33^T w >= -U_lead) + alpha * M_err4
        # subject to A_non^T y - S5_non^T w >= 1, B_non^T y + D4_non^T w <= M_err4, w >= 0.
        # Try two profiles: balanced (good n0 & good rho) and stability-focused (best rho).
        # Try profiles optimizing rho AND keeping n0 tiny (including exact LP-weighted cut bound!)
        profiles = [
            ("bal_n0", 1.0, 0.01),
            ("bal_mid", 0.2, 1.0),
            ("stability", 0.02, 1.0),
        ]
        for pname, alpha_m, alpha_u in profiles:
            # vars: y+ (n_bal), y- (n_bal), w (na_c), M (1), U (1)
            c2 = np.zeros(2 * n_bal + na_c + 2)
            c2[:2 * n_bal] = 1e-4
            c2[2 * n_bal:2 * n_bal + na_c] = 1e-3
            c2[-2] = alpha_m
            c2[-1] = alpha_u
            A_ub2 = np.vstack([
                # -(A_non^T y - S5_non^T w) <= -1
                np.hstack([-A_sub.T, A_sub.T, S5_non.T, np.zeros((n_non, 2))]),
                # B_non^T y + D4_non^T w - M <= 0
                np.hstack([B_sub.T, -B_sub.T, D4_non.T, -np.ones((n_non, 1)), np.zeros((n_non, 1))]),
                # -(A_w33^T y - S5_w33^T w) - U <= 0  <=>  A_w33^T y - S5_w33^T w >= -U
                np.hstack([-A_w33.T, A_w33.T, S5_w33.T, np.zeros((n_w33, 1)), -np.ones((n_w33, 1))]),
            ])
            b_ub2 = np.concatenate([-np.ones(n_non), np.zeros(n_non), np.zeros(n_w33)])
            lp2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=(0, None), method="highs")
            if not lp2.success:
                continue
            y_opt = lp2.x[:n_bal] - lp2.x[n_bal:2 * n_bal]
            w_opt = lp2.x[2 * n_bal:2 * n_bal + na_c]

            for D in [24, 60, 120, 240, 600, 1000, 5000, 10000, 50000, 100000, 1000000]:
                y_int = [int(round(float(y_opt[g]) * D)) for g in range(n_bal)]
                w_int = [max(0, int(round(float(w_opt[j]) * D))) for j in range(na_c)]
                g_all = 0
                for v in y_int + w_int:
                    g_all = math.gcd(g_all, abs(v))
                if g_all == 0:
                    continue
                if g_all > 1:
                    y_int = [v // g_all for v in y_int]
                    w_int = [v // g_all for v in w_int]
                nz_y = [(g, y_int[g]) for g in range(n_bal) if y_int[g] != 0]
                nz_w = [(j, w_int[j]) for j in range(na_c) if w_int[j] > 0]
                if not nz_w:
                    continue

                # Exact Fraction verification on ALL non_w33 and w33_only orbits!
                # Check exact scale: in flag5_core, A_bal, B_bal, s5_f, d4_f are all Fraction.
                # Verify gap = A^T y - S5^T w, e4 = B^T y + D4^T w.
                ok = True
                gaps_non, e4_non = [], []
                for ti in non_w33:
                    gap = Fraction(0)
                    e4 = Fraction(0)
                    for g, yv in nz_y:
                        av = int(m6.A_bal[g, ti])
                        if av:
                            gap += yv * av
                        bv = int(m6.B_bal[g, ti])
                        if bv:
                            e4 += yv * bv
                    for j, wv in nz_w:
                        _, _, s5_f, d4_f = exact_cuts_data[j]
                        gap -= wv * s5_f[ti]
                        e4 += wv * d4_f[ti]
                    if gap <= 0:
                        ok = False
                        break
                    gaps_non.append(gap)
                    e4_non.append(e4)
                if not ok:
                    continue

                # Compute exact minimal n0 such that (n0 - 4) * gap > e4 for all non_w33
                n0_req = 5
                for gap, e4 in zip(gaps_non, e4_non):
                    if e4 >= 0:
                        # need x > e4 / gap => x >= floor(e4/gap) + 1
                        x_min = (e4 // gap) + 1
                        if x_min + 4 > n0_req:
                            n0_req = int(x_min + 4)
                t0_req = max(1, (n0_req - 1 + 5) // 6)
                n_at_t0 = 6 * t0_req + 1

                # Compute exact L_lead, L_const? Even simpler:
                # For every non_w33 orbit: (n - 4)*gap - e4 >= L_lead * (n - 4) - L_const
                # Wait: since (n0 - 4)*gap - e4 >= L0 > 0, we can divide by (n - 4) for ALL n >= n0:
                #   gap - e4/(n - 4) >= min_{ti in non_w33} (gap - max(e4, 0)/(n0 - 4))!
                # Check strict positivity for all n >= n0_req (since max(e4, 0) >= 0, -max(e4, 0)/(n-4) is increasing in n!):
                l_inf = min(gap - (e4 if e4 > 0 else Fraction(0)) / (n_at_t0 - 4) for gap, e4 in zip(gaps_non, e4_non))
                if l_inf <= 0:
                    # Wait: try n0_req + 1 (if needed)
                    continue

                # On W33 orbits: gap - e4/(n - 4) >= min(gap - max(e4, 0)/(n_at_t0 - 4)) = -u_sup
                gaps_w33, e4_w33 = [], []
                for ti in w33_only:
                    gap = Fraction(0)
                    e4 = Fraction(0)
                    for g, yv in nz_y:
                        av = int(m6.A_bal[g, ti])
                        if av:
                            gap += yv * av
                        bv = int(m6.B_bal[g, ti])
                        if bv:
                            e4 += yv * bv
                    for j, wv in nz_w:
                        _, _, s5_f, d4_f = exact_cuts_data[j]
                        gap -= wv * s5_f[ti]
                        e4 += wv * d4_f[ti]
                    gaps_w33.append(gap)
                    e4_w33.append(e4)

                w33_min = min(gap - (e4 if e4 > 0 else Fraction(0)) / (n_at_t0 - 4) for gap, e4 in zip(gaps_w33, e4_w33))
                assert w33_min < 0, "Unexpected: even W33 orbits strictly positive!"
                u_sup = -w33_min
                # For any Bowtie-free balanced 6-coloring with n >= n_at_t0:
                #   0 >= (1 - rho) * l_inf - rho * u_sup  =>  rho >= l_inf / (l_inf + u_sup)
                rho_exact = l_inf / (l_inf + u_sup)
                # Also compute clean rounded-down integer bound P/Q <= rho_exact with Q = 10000
                Q_nice = 10000
                P_nice = int((rho_exact * Q_nice).numerator // (rho_exact * Q_nice).denominator)
                if P_nice < 1:
                    continue
                print(
                    f"    [{pname:9s} q={q_scale:2d} D={D:7d}] "
                    f"bal={len(nz_y):3d}, cuts={len(nz_w)}, n0={n0_req} (t0={t0_req}), "
                    f"l_inf={float(l_inf):.4f}, u_sup={float(u_sup):.4f}, "
                    f"rho >= {float(rho_exact):.6f} ({P_nice}/{Q_nice})",
                    flush=True,
                )
                cand = {
                    "target": "Bowtie_nonW33",
                    "m": 6,
                    "blocks_used": ["rain"],
                    "profile": pname,
                    "n_all_orbits": len(all_orbits),
                    "n_bowtie_free": N_T,
                    "n_non_w33": n_non,
                    "n_w33": n_w33,
                    "q_scale": q_scale,
                    "num_bal_terms": len(nz_y),
                    "num_psd_cuts": len(nz_w),
                    "min_gap_non_w33": str(min(gaps_non)),
                    "n0": int(n0_req),
                    "t0": int(t0_req),
                    "n_at_t0": int(n_at_t0),
                    "l_inf_num": int(l_inf.numerator),
                    "l_inf_den": int(l_inf.denominator),
                    "u_sup_num": int(u_sup.numerator),
                    "u_sup_den": int(u_sup.denominator),
                    "rho_P": int(P_nice),
                    "rho_Q": int(Q_nice),
                    "rho_exact_str": f"{rho_exact.numerator}/{rho_exact.denominator}",
                    "y_l1": int(sum(abs(v) for _, v in nz_y)),
                    "w_sum": int(sum(v for _, v in nz_w)),
                    "gammas_sparse": [(int(g), list(m6.gammas[g]), int(yv)) for g, yv in nz_y],
                    "psd_cuts": [
                        {
                            "block": exact_cuts_data[j][0],
                            "weight": int(wv),
                            "v_int": exact_cuts_data[j][1],
                        }
                        for j, wv in nz_w
                    ],
                }
                if best_cert is None or (cand["rho_P"] > best_cert["rho_P"] and cand["t0"] <= 1000) or (
                    cand["rho_P"] == best_cert["rho_P"] and cand["t0"] < best_cert["t0"]
                ):
                    best_cert = cand
                break
        if best_cert is not None and best_cert["num_psd_cuts"] <= 4 and best_cert["q_scale"] >= 6:
            break

    assert best_cert is not None, "Failed to find exact rational Bowtie non-W33 rain-PSD certificate!"
    os.makedirs(os.path.dirname(CERT_PATH), exist_ok=True)
    with open(CERT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(best_cert, f, indent=2)
    print(f"\nSAVED BEST CERT: {CERT_PATH}")
    print(
        f"  q_scale={best_cert['q_scale']}, bal={best_cert['num_bal_terms']}, cuts={best_cert['num_psd_cuts']}, "
        f"n0={best_cert['n0']} (t0={best_cert['t0']}), rho >= {best_cert['rho_P']}/{best_cert['rho_Q']} "
        f"(elapsed {time.time()-t0:.1f}s)"
    )


if __name__ == "__main__":
    main()
