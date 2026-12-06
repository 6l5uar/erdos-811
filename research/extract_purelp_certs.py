"""
Extract minimal-L1 sparse exact rational/integer pure-LP certificates for:
  - House (m=6)
  - C5 (m=6)
  - C5 (m=7) [and check if a uniform formula works for m >= 6!]
  - House (m=7) [bonus check!]
And verify the EXACT finite-graph identity and compute exact n_0!
"""
import json
import math
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from flag5_core import Flag5Model, TARGET_GRAPHS, has_rainbow_subgraph, EDGES4


def solve_sparse_pure_lp(model, name, l1_reweight_rounds=3):
    edges = TARGET_GRAPHS[name]
    allowed = [i for i, col5 in enumerate(model.orbits) if not has_rainbow_subgraph(col5, edges)]
    A = model.A_bal[:, allowed].astype(np.float64)  # (num_bal, n_allowed)
    B = model.B_bal[:, allowed].astype(np.float64)
    n_bal, n_all = A.shape

    # Dual LP: find y in R^{n_bal} s.t. A^T y >= 1 (on all allowed types), minimizing sum_g w_g |y_g|
    # Split y = y+ - y-, y+, y- >= 0:
    #   min w^T (y+ + y-)  s.t.  -A^T y+ + A^T y- <= -1
    weights = np.ones(n_bal, dtype=np.float64)
    y_best = None
    for rd in range(l1_reweight_rounds):
        c = np.concatenate([weights, weights])
        A_ub = np.hstack([-A.T, A.T])
        b_ub = -np.ones(n_all, dtype=np.float64)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=(0, None), method="highs")
        if not res.success:
            return None
        y = res.x[:n_bal] - res.x[n_bal:]
        y_best = y
        # Reweighted L1 (Candes-Wakin-Boyd) to maximize sparsity!
        weights = 1.0 / (np.abs(y) + 1e-3)

    # Now polish on support: minimize sum |y| + small weight on max_T (B^T y) to shrink n_0 too!
    supp = np.where(np.abs(y_best) > 1e-7)[0]
    A_s = A[supp]
    B_s = B[supp]
    ns = len(supp)
    # Also try minimizing M where B_s^T y <= M and A_s^T y >= 1 (directly minimizes n_0 = 4 + M!)
    # Variables: y+ (ns), y- (ns), M (1)
    c2 = np.zeros(2 * ns + 1)
    c2[-1] = 1.0
    c2[:2 * ns] = 1e-4  # mild L1 tie-breaker
    # Constraints:
    #   -A_s^T (y+ - y-) <= -1
    #    B_s^T (y+ - y-) - M <= 0
    A_ub2 = np.vstack([
        np.hstack([-A_s.T, A_s.T, np.zeros((n_all, 1))]),
        np.hstack([B_s.T, -B_s.T, -np.ones((n_all, 1))]),
    ])
    b_ub2 = np.concatenate([-np.ones(n_all), np.zeros(n_all)])
    res2 = linprog(c2, A_ub=A_ub2, b_ub=b_ub2, bounds=[(0, None)] * (2 * ns) + [(None, None)], method="highs")
    if res2.success:
        y_s = res2.x[:ns] - res2.x[ns:2 * ns]
        y_opt = np.zeros(n_bal)
        y_opt[supp] = y_s
    else:
        y_opt = y_best

    # Also compute an UNRESTRICTED min-n0 solution (minimizing max_T (B^T y / A^T y) approx via B^T y <= M, A^T y >= 1)
    c3 = np.zeros(2 * n_bal + 1)
    c3[-1] = 1.0
    c3[:2 * n_bal] = 1e-5
    A_ub3 = np.vstack([
        np.hstack([-A.T, A.T, np.zeros((n_all, 1))]),
        np.hstack([B.T, -B.T, -np.ones((n_all, 1))]),
    ])
    b_ub3 = np.concatenate([-np.ones(n_all), np.zeros(n_all)])
    res3 = linprog(c3, A_ub=A_ub3, b_ub=b_ub3, bounds=[(0, None)] * (2 * n_bal) + [(None, None)], method="highs")
    y_min_n0 = (res3.x[:n_bal] - res3.x[n_bal:2 * n_bal]) if res3.success else y_opt

    def rationalize_and_verify(y_float, label):
        # Try scaling y_float to small integers!
        nz = np.where(np.abs(y_float) > 1e-7)[0]
        # Try denominators D in increasing order
        best_cert = None
        for D in [1, 2, 3, 4, 6, 10, 12, 20, 24, 30, 60, 100, 120, 240, 500, 1000, 10000, 100000, 1000000]:
            y_int = np.zeros(n_bal, dtype=np.int64)
            for idx in nz:
                y_int[idx] = int(round(y_float[idx] * D))
            # Exact integer check!
            g = 0
            for v in y_int:
                g = math.gcd(g, abs(int(v)))
            if g > 1:
                y_int //= g
            # Compute exact integer LHS = A_bal[:, allowed]^T @ y_int and RHS = B_bal[:, allowed]^T @ y_int
            lhs = model.A_bal[:, allowed].T @ y_int  # exact int64!
            min_lhs = int(np.min(lhs))
            if min_lhs > 0:
                rhs = model.B_bal[:, allowed].T @ y_int  # exact int64!
                # Exact finite threshold: for every allowed T, need lhs[T] - rhs[T]/(n-4) > 0
                # <=> n - 4 > rhs[T] / lhs[T]  (whenever rhs[T] > 0; if rhs[T] <= 0 holds for all n >= 5!)
                max_ratio = Fraction(0, 1)
                for ti in range(n_all):
                    r = Fraction(int(rhs[ti]), int(lhs[ti]))
                    if r > max_ratio:
                        max_ratio = r
                # n > 4 + max_ratio => n_0 = floor(4 + max_ratio) + 1
                n0 = 4 + (max_ratio.numerator // max_ratio.denominator) + 1
                # Also smallest admissible n = m*t + 1 >= n0
                t0 = max(1, math.ceil((n0 - 1) / model.m))
                supp_int = [(int(i), int(y_int[i])) for i in range(n_bal) if y_int[i] != 0]
                best_cert = {
                    "label": label,
                    "m": model.m,
                    "target": name,
                    "n_allowed": n_all,
                    "support_size": len(supp_int),
                    "min_gap": min_lhs,
                    "max_ratio": str(max_ratio),
                    "max_ratio_float": float(max_ratio),
                    "n0": int(n0),
                    "t0": int(t0),
                    "l1_norm": int(sum(abs(v) for _, v in supp_int)),
                    "y_sparse": supp_int,
                    "gammas_sparse": [(int(i), list(model.gammas[i]), int(v)) for i, v in supp_int],
                }
                break
        return best_cert

    c_sparse = rationalize_and_verify(y_opt, "sparse")
    c_min_n0 = rationalize_and_verify(y_min_n0, "min_n0")
    return c_sparse, c_min_n0


def describe_gamma(g):
    # g = (c01, c02, c03, c12, c13, c23, target_c) on root 0 and leaves 1,2,3
    return f"root0_edges=({g[0]},{g[1]},{g[2]}) tri123=({g[3]},{g[4]},{g[5]}) | target_c={g[6]}"


if __name__ == "__main__":
    m6 = Flag5Model(6)
    for target in ["House", "C5"]:
        print(f"\n================ SPARSE PURE-LP FOR {target} (m=6) ================")
        c_sp, c_n0 = solve_sparse_pure_lp(m6, target)
        for c in (c_sp, c_n0):
            if c is None:
                print("  FAILED to rationalize")
                continue
            print(f"  [{c['label']}] supp={c['support_size']}, min_gap={c['min_gap']}, L1={c['l1_norm']}, "
                  f"max(B/A)={c['max_ratio']} ({c['max_ratio_float']:.2f}), n0={c['n0']} (t>={c['t0']})")
            if c["support_size"] <= 20:
                for gi, g, val in c["gammas_sparse"]:
                    print(f"    y[{gi:3d}] = {val:+6d}  |  {describe_gamma(g)}")
        # Save both certificates
        out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"cert_{target}_m6_purelp.json")
        with open(out_path, "w") as f:
            json.dump({"sparse": c_sp, "min_n0": c_n0}, f, indent=2)
        print(f"  Saved {out_path}")

    # Test m=7 for C5 and House!
    print("\nBuilding Flag5Model(m=7) for C5 and House...")
    t0 = time.time()
    # Wait: for pure LP we don't even need v1/v3! Let's check how fast Flag5Model(7) is or just test balance only!
    from flag5_core import enumerate_k5_orbits, canon_rooted4_with_color, EDGE5_IDX
    from collections import defaultdict
    orbits7 = enumerate_k5_orbits(7)
    print(f"  m=7 K5 orbits: {len(orbits7)} in {time.time()-t0:.2f}s")
    # Build balance matrices only for m=7
    class BalOnly:
        def __init__(self, m, orbits):
            self.m = m
            self.orbits = orbits
            self.num_types = len(orbits)
            gamma_to_idx = {}
            gammas = []
            rows_A = defaultdict(lambda: defaultdict(int))
            rows_B = defaultdict(lambda: defaultdict(int))
            for t_idx, col5 in enumerate(orbits):
                for v4 in range(5):
                    rem = [v for v in range(5) if v != v4]
                    for r_pos in range(4):
                        v0 = rem[r_pos]
                        others = [v for v in rem if v != v0]
                        verts4 = [v0] + others
                        col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
                        deg_c = [0] * m
                        for u in others:
                            deg_c[col5[EDGE5_IDX[(v0, u)]]] += 1
                        c_edge = col5[EDGE5_IDX[(v0, v4)]]
                        for c in range(m):
                            g = canon_rooted4_with_color(col4, c)
                            gi = gamma_to_idx.get(g)
                            if gi is None:
                                gi = len(gammas)
                                gamma_to_idx[g] = gi
                                gammas.append(g)
                            a_val = (m if c_edge == c else 0) - 1
                            b_val = 3 - m * deg_c[c]
                            if a_val: rows_A[gi][t_idx] += a_val
                            if b_val: rows_B[gi][t_idx] += b_val
            self.gammas = gammas
            self.num_bal = len(gammas)
            self.A_bal = np.zeros((self.num_bal, self.num_types), dtype=np.int64)
            self.B_bal = np.zeros((self.num_bal, self.num_types), dtype=np.int64)
            for gi, d in rows_A.items():
                for ti, v in d.items(): self.A_bal[gi, ti] = v
            for gi, d in rows_B.items():
                for ti, v in d.items(): self.B_bal[gi, ti] = v

    m7 = BalOnly(7, orbits7)
    print(f"  m=7 balance built: bal={m7.num_bal}")
    for target in ["C5", "House", "K23"]:
        print(f"\n================ SPARSE PURE-LP FOR {target} (m=7) ================")
        res = solve_sparse_pure_lp(m7, target)
        if res is None:
            print(f"  {target} (m=7) is FEASIBLE at pure linear LP (needs PSD or not excluded by pure LP)")
        else:
            c_sp, c_n0 = res
            for c in (c_sp, c_n0):
                if c is None: continue
                print(f"  [{c['label']}] supp={c['support_size']}, min_gap={c['min_gap']}, L1={c['l1_norm']}, "
                      f"max(B/A)={c['max_ratio']} ({c['max_ratio_float']:.2f}), n0={c['n0']} (t>={c['t0']})")
                if c["support_size"] <= 20:
                    for gi, g, val in c["gammas_sparse"]:
                        print(f"    y[{gi:3d}] = {val:+6d}  |  {describe_gamma(g)}")
            out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), f"cert_{target}_m7_purelp.json")
            with open(out_path, "w") as f:
                json.dump({"sparse": c_sp, "min_n0": c_n0}, f, indent=2)
            print(f"  Saved {out_path}")
