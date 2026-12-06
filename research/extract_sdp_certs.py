"""
Extract ultra-compressed, 100% exact integer/Fraction Flag Algebra certificates
(with exact finite-graph bridge and exact n_0) for:
  - K4_minus (m=5)
  - C5 (m=5)

Also tests minimal block subsets (e.g., v1 only, rain only, bi+rain, etc.) to
find the smallest possible Lean-4-friendly certificate!
"""
import json
import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from flag5_core import Flag5Model, TARGET_GRAPHS, has_rainbow_subgraph
from flag5_admm import solve_flag5_admm


def extract_exact_sdp_certificate(model, target_name, blocks=("v1", "mono", "bi", "rain"), quant_scales=(4, 8, 16, 32, 64), max_eigs_per_block=25):
    t0 = time.time()
    edges = TARGET_GRAPHS[target_name]
    allowed = [i for i, col5 in enumerate(model.orbits) if not has_rainbow_subgraph(col5, edges)]
    n_all = len(allowed)
    print(f"\n================ EXACT SDP CERT: {target_name} (m={model.m}, blocks={blocks}) ================", flush=True)
    res = solve_flag5_admm(model, allowed, blocks=blocks, max_iters=600, check_every=50, verbose=True)
    if res["status"] != "INFEASIBLE":
        print(f"  Not infeasible with blocks={blocks}: {res['status']}", flush=True)
        return None

    # Collect candidate quantized integer rank-1 eigenvectors from Y_mats!
    Y_mats = res["Y_mats"]
    # For each block, pick top positive eigenvectors and quantize to integers at a scale S
    cand_cuts = []  # list of (block_name, v_int, s5_float_on_allowed)
    for bname in blocks:
        evals, evecs, _ = Y_mats[bname]
        # Sort descending by eigenvalue
        order = np.argsort(-evals)
        pos_order = [idx for idx in order if evals[idx] > 1e-6 * max(evals[order[0]], 1e-12)]
        print(f"  Block {bname:4s}: {len(pos_order)} significant pos evals (top={evals[order[0]]:.3e})", flush=True)
        S5_mat = model.S5_v1 if bname == "v1" else model.v3_blocks[bname]["S5"]
        S5_sub = S5_mat[allowed].astype(np.float64)
        for idx in pos_order[:max_eigs_per_block]:
            v = evecs[:, idx]
            v = v / max(np.max(np.abs(v)), 1e-12)
            # Quantize at several scales? Start with moderate scale (e.g. 12) so entries are tiny integers!
            # We'll try a few scales in the outer loop!
            cand_cuts.append((bname, v, float(evals[idx])))

    A_sub = model.A_bal[:, allowed].astype(np.float64)
    B_sub = model.B_bal[:, allowed].astype(np.float64)
    n_bal = model.num_bal

    best_exact = None
    for q_scale in quant_scales:
        # Quantize all candidate eigenvectors to integers in [-q_scale, q_scale]
        q_cuts = []
        S_cols = []
        for bname, v, ev in cand_cuts:
            v_int = [int(round(x * q_scale)) for x in v]
            # Reduce by gcd
            g = 0
            for x in v_int:
                g = math.gcd(g, abs(x))
            if g == 0:
                continue
            if g > 1:
                v_int = [x // g for x in v_int]
            q_o = model.vector_to_q_orbits(bname, np.array(v_int, dtype=np.float64))
            S5_mat = model.S5_v1 if bname == "v1" else model.v3_blocks[bname]["S5"]
            s_vec = S5_mat[allowed].astype(np.float64) @ q_o
            sc = float(np.max(np.abs(s_vec)))
            if sc < 1e-12:
                continue
            q_cuts.append((bname, v_int, sc))
            S_cols.append(s_vec / sc)

        n_cuts = len(q_cuts)
        if n_cuts == 0:
            continue
        S_mat = np.array(S_cols, dtype=np.float64)  # (n_cuts, n_all)

        # Solve sparse dual LP:
        #   find y = y+ - y- (n_bal), w >= 0 (n_cuts)
        #   s.t. A_sub^T (y+ - y-) - S_mat^T w >= 1   <=>  -A_sub^T y+ + A_sub^T y- + S_mat^T w <= -1
        #   minimize sum |y| + 10 * sum w  (heavily penalize number of PSD cuts via reweighted L1!)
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
            # Reweight for extreme sparsity (especially on PSD cuts!)
            w_y = 1.0 / (np.abs(y_sol) + 1e-3)
            w_c = 5.0 / (w_sol + 1e-4)

        if not feasible_q:
            print(f"  q_scale={q_scale:2d}: quantized cuts not yet separating, increasing scale...", flush=True)
            continue

        # Keep active cuts and balance rows
        act_cuts = [k for k in range(n_cuts) if w_sol[k] > 1e-7]
        act_bal = [g for g in range(n_bal) if abs(y_sol[g]) > 1e-7]
        print(f"  q_scale={q_scale:2d}: FEASIBLE dual! active_bal={len(act_bal)}, active_cuts={len(act_cuts)}", flush=True)

        # Compute EXACT Fraction S5, D4, D3 for ONLY the active cuts!
        exact_cuts_data = []
        D4_cols = []
        D3_cols = []
        S5_exact_cols = []
        for k in act_cuts:
            bname, v_int, sc = q_cuts[k]
            s5_f, d4_f, d3_f = model.vector_to_exact_cut(bname, v_int)
            exact_cuts_data.append((bname, v_int, s5_f, d4_f, d3_f))
            S5_exact_cols.append([float(s5_f[ti]) for ti in allowed])
            D4_cols.append([float(d4_f[ti]) for ti in allowed])
            D3_cols.append([float(d3_f[ti]) if d3_f is not None else 0.0 for ti in allowed])

        # Re-optimize on active set to minimize n_0 (max_T (B^T y + D4^T w) / (A^T y - S5^T w))!
        S5_act = np.array(S5_exact_cols, dtype=np.float64)   # (na_c, n_all)
        D4_act = np.array(D4_cols, dtype=np.float64)         # (na_c, n_all)
        na_c = len(act_cuts)
        # Allow ALL balance rows (or active balance rows) + active cuts, minimize M s.t.
        #   A^T y - S5_act^T w >= 1
        #   B^T y + D4_act^T w <= M
        c2 = np.zeros(2 * n_bal + na_c + 1)
        c2[-1] = 1.0
        c2[:2 * n_bal] = 1e-4
        c2[2 * n_bal:2 * n_bal + na_c] = 1e-4
        A_ub2 = np.vstack([
            np.hstack([-A_sub.T, A_sub.T, S5_act.T, np.zeros((n_all, 1))]),
            np.hstack([B_sub.T, -B_sub.T, D4_act.T, -np.ones((n_all, 1))]),
        ])
        b_ub2 = np.concatenate([-np.ones(n_all), np.zeros(n_all)])
        res2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=[(0, None)] * (2 * n_bal + na_c) + [(0, None)], method="highs")
        if res2.success:
            y_opt = res2.x[:n_bal] - res2.x[n_bal:2 * n_bal]
            w_opt = res2.x[2 * n_bal:2 * n_bal + na_c]
        else:
            y_opt = y_sol
            w_opt = np.array([w_sol[k] / q_cuts[k][2] for k in act_cuts])

        # Now ROUND y_opt and w_opt to EXACT RATIONALS (common integer scale D!) and verify 100% with Fractions!
        for D in [10, 24, 60, 120, 240, 1000, 10000, 100000, 1000000, 10000000]:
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

            # EXACT Fraction verification over ALL allowed K5 orbits!
            min_gap = None
            ok = True
            gaps = []
            err4s = []
            err3s = []
            for ti in allowed:
                gap = Fraction(0)
                e4 = Fraction(0)
                e3 = Fraction(0)
                for g, yv in nz_y:
                    av = int(model.A_bal[g, ti])
                    if av:
                        gap += yv * av
                    bv = int(model.B_bal[g, ti])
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
                # Compute EXACT smallest n0 >= 5 such that for ALL n >= n0 and ALL allowed T:
                #   gap[T] > err4[T] / (n - 4) + err3[T] / ((n - 3)(n - 4)/2)
                # Notice: if err3[T] >= 0 and err4[T] >= 0, RHS is strictly decreasing in n >= 5!
                # Check directly by binary search / exact formula for each T!
                n0_req = 5
                for gap, e4, e3 in zip(gaps, err4s, err3s):
                    # We need gap * (n - 3)(n - 4) > e4 * (n - 3) + 2 * e3 for ALL n >= n0!
                    # Let x = n - 4 >= 1, so n - 3 = x + 1:
                    #   gap * x * (x + 1) - e4 * (x + 1) - 2 * e3 > 0
                    #   gap * x^2 + (gap - e4) * x - (e4 + 2 * e3) > 0
                    # Since gap > 0, quadratic opens upward -> find largest root and take ceil!
                    a_q = float(gap)
                    b_q = float(gap - e4)
                    c_q = float(-(e4 + 2 * e3))
                    disc = b_q * b_q - 4 * a_q * c_q
                    if disc < 0:
                        x_min = 1
                    else:
                        x_root = (-b_q + math.sqrt(disc)) / (2 * a_q)
                        x_min = max(1, int(math.floor(x_root)) + 1)
                    # Exact Fraction verification that quadratic > 0 for x_min AND derivative > 0 for all x >= x_min!
                    def q_val(x):
                        return gap * x * (x + 1) - e4 * (x + 1) - 2 * e3
                    while q_val(x_min) <= 0 or (2 * gap * x_min + (gap - e4) < 0):
                        x_min += 1
                    # Also check x_min - 1 to ensure tightest
                    while x_min > 1 and q_val(x_min - 1) > 0 and (2 * gap * (x_min - 1) + (gap - e4) >= 0):
                        x_min -= 1
                    if x_min + 4 > n0_req:
                        n0_req = x_min + 4

                t0_req = max(1, math.ceil((n0_req - 1) / model.m))
                cert = {
                    "target": target_name,
                    "m": model.m,
                    "blocks_used": sorted(set(exact_cuts_data[j][0] for j, _ in nz_w)),
                    "n_allowed": n_all,
                    "q_scale": q_scale,
                    "num_bal_terms": len(nz_y),
                    "num_psd_cuts": len(nz_w),
                    "min_gap": str(min_gap),
                    "min_gap_float": float(min_gap),
                    "n0": int(n0_req),
                    "t0": int(t0_req),
                    "y_l1": int(sum(abs(v) for _, v in nz_y)),
                    "w_sum": int(sum(v for _, v in nz_w)),
                    "gammas_sparse": [(int(g), list(model.gammas[g]), int(yv)) for g, yv in nz_y],
                    "psd_cuts": [
                        {
                            "block": exact_cuts_data[j][0],
                            "weight": int(wv),
                            "v_int": exact_cuts_data[j][1],
                        }
                        for j, wv in nz_w
                    ],
                }
                print(f"  *** EXACT INTEGER CERTIFICATE VERIFIED! ***", flush=True)
                print(f"      q_scale={q_scale}, D={D}, bal_terms={len(nz_y)}, psd_cuts={len(nz_w)}, blocks={cert['blocks_used']}", flush=True)
                print(f"      min_gap={min_gap} ({float(min_gap):.4f}), n0={n0_req} (t>={t0_req}), time={time.time()-t0:.1f}s", flush=True)
                best_exact = cert
                break
        if best_exact is not None:
            break

    return best_exact


if __name__ == "__main__":
    m5 = Flag5Model(5)

    # First test minimal block subsets for K4_minus (m=5) and C5 (m=5)!
    for target in ["K4_minus", "C5"]:
        print(f"\n>>> Probing minimal block subsets for {target} (m=5) <<<", flush=True)
        allowed = [i for i, col5 in enumerate(m5.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS[target])]
        for blks in [("v1",), ("rain",), ("bi",), ("v1", "rain"), ("bi", "rain"), ("mono", "bi", "rain"), ("v1", "mono", "bi", "rain")]:
            r = solve_flag5_admm(m5, allowed, blocks=blks, max_iters=300, check_every=100, verbose=False)
            print(f"  {target:8s} blocks={str(blks):32s} -> {r['status']} (gap={r.get('dual_gap')})", flush=True)

    # Extract exact certificates!
    for target in ["K4_minus", "C5"]:
        # Try minimal blocks first, then full blocks to compare n_0 and cut count!
        cert_full = extract_exact_sdp_certificate(m5, target, blocks=("v1", "mono", "bi", "rain"))
        if cert_full is not None:
            p = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"cert_{target}_m5_sdp.json")
            with open(p, "w") as f:
                json.dump(cert_full, f, indent=2)
            print(f"  Saved {p}", flush=True)
