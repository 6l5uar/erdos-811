r"""
Stage 3C: Pure-Binary 168-Var Exact Konig Solver for C_7 (m = 10, |F| >= 21) in Case tau = 1.

Drops all continuous v_{R, c} variables and all degree-ordering rows!
Since 0 in R for every R in F:
  - nR = binom(9, 3) = 84 variables x_{R'} (where R = {0} cup R'),
  - nX = binom(9, 3) = 84 variables y_X (triples in {1..9}),
  - vc(H_{R,0} x K_2) = 6 automatically, so remaining 3 colors need sum vc >= 12.
Adds lazy exact Konig cuts directly on (x_R, y_X).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets


def main():
    t0 = time.time()
    print("[Stage 3C: Pure-Binary 168-Var Exact Konig Solver for C_7 (m = 10, |F| >= 21, tau = 1)]", flush=True)
    universe = list(range(1, 10))
    r_sets = list(itertools.combinations(universe, 3))  # 84 3-subsets R' (so R = {0} cup R')
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_sets = list(itertools.combinations(universe, 3))  # 84 triples in {1..9}
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}

    nR, nX = len(r_sets), len(x_sets)  # 84, 84
    nv = nR + nX  # 168
    need_rem = 12  # total need=18 minus 6 from color 0

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0

    # Symmetry breaking: fix R'_0 = (1, 2, 3) (x_0 = 1), optional: test WITH x_0 = 1
    rows.append(rc); cols.append(0); vals.append(1.0); lb.append(1.0); ub.append(1.0); rc += 1

    # sum x_R >= 21
    rows.extend([rc] * nR); cols.extend(range(nR)); vals.extend([1.0] * nR)
    lb.append(21.0); ub.append(np.inf); rc += 1

    # Every i in 1..9 must be missed by at least one R' (no 2nd universal color)
    for i in universe:
        for ri, Rm in enumerate(r_masks):
            if not ((Rm >> i) & 1):
                rows.append(rc); cols.append(ri); vals.append(1.0)
        lb.append(1.0); ub.append(np.inf); rc += 1

    # y_X + x_{R'} <= 1 whenever X cap R' == empty
    for xi, Xm in enumerate(x_masks):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc]); cols.extend([nR + xi, ri]); vals.extend([1.0, 1.0])
                lb.append(-np.inf); ub.append(1.0); rc += 1

    # Subset edge-count inequalities for s in {3, 2} on R' (remaining need_rem = 12, b_len = 6)
    for ri, (Rp, Rm) in enumerate(zip(r_sets, r_masks)):
        B1 = [i for i in universe if not ((Rm >> i) & 1)]  # size 6
        b_pairs = list(itertools.combinations(B1, 2))
        for s in (3, 2):
            rhs_edge = (max(0, need_rem - 6 * (3 - s)) + 1) // 2  # 6 for s=3, 3 for s=2
            for S in itertools.combinations(Rp, s):
                for c in S:
                    for a, b in b_pairs:
                        Xm = (1 << c) | (1 << a) | (1 << b)
                        rows.append(rc); cols.append(nR + x_map[Xm]); vals.append(1.0)
                rows.append(rc); cols.append(ri); vals.append(-float(rhs_edge))
                lb.append(0.0); ub.append(np.inf); rc += 1

    print(f"  Model built: nv={nv} (nR={nR}, nX={nX}), base_rows={rc}", flush=True)

    seen_cuts = set()
    total_cuts = 0
    total_cap = 45.0
    round_cap = 15.0

    for rnd in range(1, 60):
        el = time.time() - t0
        if el >= total_cap:
            print(f"  TIMEOUT at round {rnd} ({el:.2f}s, cuts={total_cuts})", flush=True)
            return

        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_sp, lb, ub),
            options={"time_limit": min(round_cap, total_cap - el + 0.5)},
        )
        if res.status == 2:
            print(f"  INFEASIBLE at round {rnd} ({time.time()-t0:.2f}s, {total_cuts} Konig cuts) [PROVEN!]", flush=True)
            return
        if res.status != 0 or res.x is None:
            print(f"  TIMEOUT (status={res.status}, {time.time()-t0:.2f}s, {total_cuts} cuts): {res.message}", flush=True)
            return

        chosen_idx = [i for i in range(nR) if res.x[i] > 0.5]
        chosen_masks = [r_masks[i] for i in chosen_idx]
        t3_set = {Xm for Xm in x_masks if all((Xm & Rm) != 0 for Rm in chosen_masks)}

        violators = []
        min_vc = 10 ** 9
        for ri in chosen_idx:
            Rp = r_sets[ri]
            Rm = r_masks[ri]
            B1 = [i for i in universe if not ((Rm >> i) & 1)]
            b_pairs = list(itertools.combinations(B1, 2))
            vc_sum = 0
            uncov = []
            for c in Rp:
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                vc_sum += len(A_c) + len(B_c)
                for a, b in b_pairs:
                    if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                        uncov.append((1 << c) | (1 << a) | (1 << b))
            if vc_sum < min_vc:
                min_vc = vc_sum
            if vc_sum < need_rem:
                rhs_req = (need_rem - vc_sum + 1) // 2
                violators.append((ri, rhs_req, sorted(set(uncov))))

        if not violators:
            print(
                f"  GENUINE tau=1 WITNESS FOUND at round {rnd} ({time.time()-t0:.2f}s)! "
                f"|F|={len(chosen_idx)}, |T3_rem|={len(t3_set)}, min_vc={min_vc}/{need_rem}, F={[r_sets[i] for i in chosen_idx[:8]]}",
                flush=True,
            )
            return

        added = 0
        for ri, rhs_req, uncov in violators:
            sig = (ri, rhs_req, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            for Xm in uncov:
                rows.append(rc); cols.append(nR + x_map[Xm]); vals.append(1.0)
            rows.append(rc); cols.append(ri); vals.append(-float(rhs_req))
            lb.append(0.0); ub.append(np.inf); rc += 1
            added += 1; total_cuts += 1

        print(
            f"  Round {rnd:2d}: |F|={len(chosen_idx)}, |T3_rem|={len(t3_set)}, min_vc={min_vc}/{need_rem}, "
            f"viol={len(violators)}, added={added} (tot={total_cuts}, {time.time()-t0:.2f}s)",
            flush=True,
        )
        if added == 0:
            print("  No new cuts added.", flush=True)
            return


if __name__ == "__main__":
    main()
