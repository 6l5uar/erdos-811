"""
Extract an exact integer/Fraction 5-vertex Flag Algebra certificate proving that
in m = 6, avoiding rainbow K_{2,3} AND monochromatic triangles (M = 0) is infeasible,
and derive an explicit quantitative asymptotic lower bound M / C(n, 3) >= c > 0!
"""
import itertools
import json
import math
import os
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog

from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, EDGE5_IDX, has_rainbow_subgraph
from flag5_admm import solve_flag5_admm

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))


def count_mono_triangles(col5):
    cnt = 0
    for i, j, k in itertools.combinations(range(5), 3):
        c1 = col5[EDGE5_IDX[(i, j)]]
        c2 = col5[EDGE5_IDX[(i, k)]]
        c3 = col5[EDGE5_IDX[(j, k)]]
        if c1 == c2 == c3:
            cnt += 1
    return cnt


def extract_k23_M0_cert():
    t0 = time.time()
    m6 = Flag5Model(6)
    k23_edges = TARGET_GRAPHS["K23"]
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, k23_edges)]
    mono_cnts = [count_mono_triangles(col5) for col5 in m6.orbits]
    allowed = [i for i in k23_free if mono_cnts[i] == 0]
    print(f"m=6: total={len(m6.orbits)}, K23-free={len(k23_free)}, K23-free & M=0={len(allowed)}", flush=True)

    # Probe minimal block subsets (mono is identically 0 on M=0 orbits)
    chosen_blocks = None
    chosen_res = None
    for blks in [("rain",), ("bi",), ("v1",), ("bi", "rain"), ("v1", "rain"), ("v1", "bi"), ("v1", "bi", "rain")]:
        res = solve_flag5_admm(m6, allowed, blocks=blks, max_iters=400, check_every=100, verbose=False)
        print(f"  blocks={str(blks):24s} -> {res['status']} (gap={res.get('dual_gap')})", flush=True)
        if res["status"] == "INFEASIBLE" and chosen_blocks is None:
            chosen_blocks = blks
            chosen_res = res

    if chosen_blocks is None:
        raise RuntimeError("Unexpectedly did not find infeasibility!")

    # Re-run chosen_blocks with verbose & up to 600 iters for crisp eigenvectors
    res = solve_flag5_admm(m6, allowed, blocks=chosen_blocks, max_iters=600, check_every=100, verbose=True)
    assert res["status"] == "INFEASIBLE"
    Y_mats = res["Y_mats"]

    cand_cuts = []
    for bname in chosen_blocks:
        evals, evecs, _ = Y_mats[bname]
        order = np.argsort(-evals)
        pos_order = [idx for idx in order if evals[idx] > 1e-6 * max(evals[order[0]], 1e-12)]
        print(f"  Block {bname:4s}: {len(pos_order)} significant pos evals (top={evals[order[0]]:.3e})", flush=True)
        for idx in pos_order[:120]:
            v = evecs[:, idx]
            v = v / max(np.max(np.abs(v)), 1e-12)
            cand_cuts.append((bname, v, float(evals[idx])))

    A_sub = m6.A_bal[:, allowed].astype(np.float64)
    B_sub = m6.B_bal[:, allowed].astype(np.float64)
    n_bal = m6.num_bal
    n_all = len(allowed)

    for q_scale in (4, 8, 16, 32, 64, 128):
        q_cuts = []
        S_cols = []
        for bname, v, ev in cand_cuts:
            v_int = [int(round(x * q_scale)) for x in v]
            g = 0
            for x in v_int:
                g = math.gcd(g, abs(x))
            if g == 0:
                continue
            if g > 1:
                v_int = [x // g for x in v_int]
            q_o = m6.vector_to_q_orbits(bname, np.array(v_int, dtype=np.float64))
            S5_mat = m6.S5_v1 if bname == "v1" else m6.v3_blocks[bname]["S5"]
            s_vec = S5_mat[allowed].astype(np.float64) @ q_o
            sc = float(np.max(np.abs(s_vec)))
            if sc < 1e-12:
                continue
            q_cuts.append((bname, v_int, sc))
            S_cols.append(s_vec / sc)

        n_cuts = len(q_cuts)
        if n_cuts == 0:
            continue
        S_mat = np.array(S_cols, dtype=np.float64)

        w_y = np.ones(n_bal)
        w_c = np.full(n_cuts, 5.0)
        y_sol = None
        w_sol = None
        feasible_q = False
        for rd in range(4):
            c_obj = np.concatenate([w_y, w_y, w_c])
            A_ub = np.hstack([-A_sub.T, A_sub.T, S_mat.T])
            b_ub = -np.ones(n_all)
            res_lp = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
            if not res_lp.success:
                break
            feasible_q = True
            y_sol = res_lp.x[:n_bal] - res_lp.x[n_bal:2 * n_bal]
            w_sol = res_lp.x[2 * n_bal:]
            w_y = 1.0 / (np.abs(y_sol) + 1e-3)
            w_c = 5.0 / (w_sol + 1e-4)

        if not feasible_q:
            print(f"  q_scale={q_scale:2d}: not yet separating", flush=True)
            continue

        act_cuts = [k for k in range(n_cuts) if w_sol[k] > 1e-7]
        act_bal = [g for g in range(n_bal) if abs(y_sol[g]) > 1e-7]
        print(f"  q_scale={q_scale:2d}: FEASIBLE dual! active_bal={len(act_bal)}, active_cuts={len(act_cuts)}", flush=True)

        exact_cuts_data = []
        D4_cols = []
        S5_exact_cols = []
        for k in act_cuts:
            bname, v_int, sc = q_cuts[k]
            s5_f, d4_f, d3_f = m6.vector_to_exact_cut(bname, v_int)
            exact_cuts_data.append((bname, v_int, s5_f, d4_f, d3_f))
            S5_exact_cols.append([float(s5_f[ti]) for ti in allowed])
            D4_cols.append([float(d4_f[ti]) for ti in allowed])

        S5_act = np.array(S5_exact_cols, dtype=np.float64)
        D4_act = np.array(D4_cols, dtype=np.float64)
        na_c = len(act_cuts)

        # Minimize n_0
        c2 = np.zeros(2 * n_bal + na_c + 1)
        c2[-1] = 1.0
        c2[:2 * n_bal] = 1e-4
        c2[2 * n_bal:2 * n_bal + na_c] = 1e-4
        A_ub2 = np.vstack([
            np.hstack([-A_sub.T, A_sub.T, S5_act.T, np.zeros((n_all, 1))]),
            np.hstack([B_sub.T, -B_sub.T, D4_act.T, -np.ones((n_all, 1))]),
        ])
        b_ub2 = np.concatenate([-np.ones(n_all), np.zeros(n_all)])
        res2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=[(0, None)] * (2 * n_bal + na_c + 1), method="highs")
        if res2.success:
            y_opt = res2.x[:n_bal] - res2.x[n_bal:2 * n_bal]
            w_opt = res2.x[2 * n_bal:2 * n_bal + na_c]
        else:
            y_opt = y_sol
            w_opt = np.array([w_sol[k] / q_cuts[k][2] for k in act_cuts])

        for D in [10, 24, 60, 120, 240, 1000, 10000, 100000, 1000000]:
            y_int = [int(round(y_opt[g] * D)) for g in range(n_bal)]
            w_int = [max(0, int(round(w_opt[j] * D))) for j in range(na_c)]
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

            min_gap = None
            ok = True
            gaps, err4s, err3s = [], [], []
            for ti in allowed:
                gap = Fraction(0)
                e4 = Fraction(0)
                e3 = Fraction(0)
                for g, yv in nz_y:
                    av = int(m6.A_bal[g, ti])
                    if av:
                        gap += yv * av
                    bv = int(m6.B_bal[g, ti])
                    if bv:
                        e4 += yv * bv
                for j, wv in nz_w:
                    _, _, s5_f, d4_f, d3_f = exact_cuts_data[j]
                    gap -= wv * s5_f[ti]
                    e4 += wv * d4_f[ti]
                    if d3_f is not None:
                        e3 += wv * d3_f[ti]
                if gap <= 0:
                    ok = False
                    break
                if min_gap is None or gap < min_gap:
                    min_gap = gap
                gaps.append(gap)
                err4s.append(e4)
                err3s.append(e3)

            if ok:
                # Exact n0 for M=0 infeasibility
                n0_req = 5
                for gap, e4, e3 in zip(gaps, err4s, err3s):
                    def qv(x):
                        return gap * x * (x + 1) - e4 * (x + 1) - 2 * e3
                    def dq(x):
                        return 2 * gap * x + gap - e4 >= 0
                    x = max(1, int(e4 // gap) + 1) if e4 > 0 else 1
                    while qv(x) <= 0 or not dq(x):
                        x = max(x + 1, x * 2) if qv(x) <= 0 else x + 1
                    while x > 1 and qv(x - 1) > 0 and dq(x - 1):
                        x -= 1
                    if x + 4 > n0_req:
                        n0_req = x + 4

                # Also compute exact quantitative asymptotic lower bound on M / C(n, 3) over ALL K23-free orbits!
                # We have sum_{T in K23-free} gap_T * N_T <= O(n^4), and gap_T >= min_gap on M(T)=0.
                # For M(T) >= 1, find beta = max_{M(T)>=1} max(0, min_gap - gap_T) / M(T).
                # Then min_gap * C(n, 5) <= beta * C(n-3, 2) * M_tot + O(n^4)
                # => M_tot / C(n, 3) >= min_gap / (10 * beta) - O(1/n)!
                max_beta = Fraction(0)
                for ti in k23_free:
                    mt = mono_cnts[ti]
                    if mt == 0:
                        continue
                    gap = Fraction(0)
                    for g, yv in nz_y:
                        av = int(m6.A_bal[g, ti])
                        if av:
                            gap += yv * av
                    for j, wv in nz_w:
                        _, _, s5_f, _, _ = exact_cuts_data[j]
                        gap -= wv * s5_f[ti]
                    deficit = min_gap - gap
                    if deficit > 0:
                        ratio = deficit / mt
                        if ratio > max_beta:
                            max_beta = ratio
                m_density_lb = min_gap / (10 * max_beta) if max_beta > 0 else None

                t0_req = max(1, math.ceil((n0_req - 1) / 6))
                cert = {
                    "target": "K23_M0",
                    "m": 6,
                    "blocks_used": sorted(set(exact_cuts_data[j][0] for j, _ in nz_w)),
                    "n_allowed": n_all,
                    "q_scale": q_scale,
                    "num_bal_terms": len(nz_y),
                    "num_psd_cuts": len(nz_w),
                    "min_gap": str(min_gap),
                    "min_gap_float": float(min_gap),
                    "n0": int(n0_req),
                    "t0": int(t0_req),
                    "max_beta_per_mono_tri": str(max_beta),
                    "mono_tri_density_lb": str(m_density_lb) if m_density_lb is not None else None,
                    "mono_tri_density_lb_float": float(m_density_lb) if m_density_lb is not None else None,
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
                out_path = os.path.join(RESEARCH_DIR, "cert_K23_m6_M0_sdp.json")
                with open(out_path, "w") as f:
                    json.dump(cert, f, indent=2)
                print(f"\n*** SAVED EXACT CERTIFICATE: {out_path} ***", flush=True)
                print(f"    blocks={cert['blocks_used']}, bal={len(nz_y)}, cuts={len(nz_w)}, min_gap={min_gap}", flush=True)
                print(f"    EXACT n0 (for M=0) = {n0_req} (t>={t0_req})", flush=True)
                print(f"    EXACT asymptotic M/C(n,3) >= {m_density_lb} (~ {float(m_density_lb):.6e}) | time={time.time()-t0:.1f}s", flush=True)
                return cert

    raise RuntimeError("Failed to round exact certificate!")


if __name__ == "__main__":
    extract_k23_M0_cert()
