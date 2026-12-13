r"""
Wave 4 Phase 4A: Fast Decisive tau-Split Konig Cutting-Plane Check on C_7 (m = 10, |F| >= 21).

Symmetry-broken cases (with R_0 = (0, 1, 2, 3) fixed in F):
  - Case tau=1: singleton 0 hits all R in F (WLOG since hitting singleton must lie in R_0).
  - Case tau=2a: pair {0, 1} hits all R in F, and tau >= 2 (each of 0, 1 missed by >=1 R).
  - Case tau=2b: pair {0, 4} hits all R in F, and tau >= 2 (each of 0, 4 missed by >=1 R).
  - Case tau>=3: every pair {u, v} in [10] is missed by >=1 R in F.
Adds ALL violating Konig cuts per round (time_limit=15s/round, 25s/case).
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

from probe_c7_m10_global_330var import build_global_zero_z_milp
from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets


def run_tau_case(case_name, extra_fn, total_cap=25.0, round_cap=15.0):
    m, r, f_crit = 10, 4, 20
    t0 = time.time()
    r_sets, r_masks, x_masks, nR, nX, nv, need, rows_i, cols_i, vals_i, lb_i, ub_i = build_global_zero_z_milp(m, r)
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}

    rows_i = list(rows_i)
    cols_i = list(cols_i)
    vals_i = list(vals_i)
    lb_i = list(lb_i)
    ub_i = list(ub_i)

    # |F| >= 21
    rc = len(lb_i)
    rows_i.extend([rc] * nR); cols_i.extend(range(nR)); vals_i.extend([1.0] * nR)
    lb_i.append(float(f_crit + 1)); ub_i.append(np.inf)

    extra_fn(r_masks, rows_i, cols_i, vals_i, lb_i, ub_i)

    seen_cuts = set()
    total_cuts = 0
    print(f"\n--- {case_name} (base rows={len(lb_i)}) ---", flush=True)
    for rnd in range(1, 50):
        el = time.time() - t0
        if el >= total_cap:
            print(f"  TIMEOUT (total cap {total_cap:.0f}s) at round {rnd}, cuts={total_cuts}", flush=True)
            return "TIMEOUT", total_cuts
        A_sp = csc_matrix((vals_i, (rows_i, cols_i)), shape=(len(lb_i), nv))
        res = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_sp, lb_i, ub_i),
            options={"time_limit": min(round_cap, total_cap - el + 0.5)},
        )
        if res.status == 2:
            print(f"  INFEASIBLE at round {rnd} ({time.time()-t0:.2f}s, {total_cuts} Konig cuts) [PROVEN!]", flush=True)
            return "INFEASIBLE", total_cuts
        if res.status != 0 or res.x is None:
            print(f"  TIMEOUT/UNKNOWN (status={res.status}, {time.time()-t0:.2f}s, {total_cuts} cuts): {res.message}", flush=True)
            return "TIMEOUT", total_cuts

        chosen_idx = [i for i in range(nR) if res.x[i] > 0.5]
        chosen_masks = [r_masks[i] for i in chosen_idx]
        t3_set = {Xm for Xm in x_masks if all((Xm & Rm) != 0 for Rm in chosen_masks)}

        violators = []
        min_vc = 10 ** 9
        for ri in chosen_idx:
            R1 = r_sets[ri]
            Rm = r_masks[ri]
            B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
            b_pairs = list(itertools.combinations(B1, 2))
            vc_sum = 0
            uncov = []
            for c in R1:
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                vc_sum += len(A_c) + len(B_c)
                for a, b in b_pairs:
                    if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                        uncov.append((1 << c) | (1 << a) | (1 << b))
            if vc_sum < min_vc:
                min_vc = vc_sum
            if vc_sum < need:
                rhs_req = (need - vc_sum + 1) // 2
                violators.append((ri, rhs_req, sorted(set(uncov))))

        if not violators:
            print(
                f"  GENUINE WITNESS FOUND at round {rnd} ({time.time()-t0:.2f}s)! "
                f"|F|={len(chosen_idx)}, |T3|={len(t3_set)}, min_vc={min_vc}/{need}, "
                f"sample={[r_sets[i] for i in chosen_idx[:8]]}",
                flush=True,
            )
            return "GENUINE", total_cuts

        added = 0
        for ri, rhs_req, uncov in violators:
            sig = (ri, rhs_req, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            rc_new = len(lb_i)
            for Xm in uncov:
                rows_i.append(rc_new); cols_i.append(nR + x_map[Xm]); vals_i.append(1.0)
            rows_i.append(rc_new); cols_i.append(ri); vals_i.append(-float(rhs_req))
            lb_i.append(0.0); ub_i.append(np.inf)
            added += 1
            total_cuts += 1

        print(
            f"  Round {rnd:2d}: |F|={len(chosen_idx)}, |T3|={len(t3_set)}, min_vc={min_vc}/{need}, "
            f"violators={len(violators)}, added={added} (tot={total_cuts}, {time.time()-t0:.2f}s)",
            flush=True,
        )
        if added == 0:
            print("  No new cuts added.", flush=True)
            return "STALLED", total_cuts
    return "MAX_ROUNDS", total_cuts


def add_tau1(r_masks, rows, cols, vals, lb, ub):
    for ri, Rm in enumerate(r_masks):
        if not (Rm & 1):
            rc = len(lb)
            rows.append(rc); cols.append(ri); vals.append(1.0); lb.append(0.0); ub.append(0.0)


def make_add_tau2(u, v):
    pm = (1 << u) | (1 << v)
    def fn(r_masks, rows, cols, vals, lb, ub):
        for ri, Rm in enumerate(r_masks):
            if not (Rm & pm):
                rc = len(lb)
                rows.append(rc); cols.append(ri); vals.append(1.0); lb.append(0.0); ub.append(0.0)
        for w in (u, v):
            rc = len(lb)
            for ri, Rm in enumerate(r_masks):
                if not ((Rm >> w) & 1):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb.append(1.0); ub.append(np.inf)
    return fn


def add_tau3(r_masks, rows, cols, vals, lb, ub):
    for u, v in itertools.combinations(range(10), 2):
        pm = (1 << u) | (1 << v)
        rc = len(lb)
        for ri, Rm in enumerate(r_masks):
            if not (Rm & pm):
                rows.append(rc); cols.append(ri); vals.append(1.0)
        lb.append(1.0); ub.append(np.inf)


def main():
    t0 = time.time()
    print("[Phase 4A: C_7 (m = 10, |F| >= 21) tau-Split Konig Cutting-Plane Audit]", flush=True)
    summary = {}
    for nm, fn in [
        ("tau=1 (star at 0)", add_tau1),
        ("tau=2a (pair {0,1} inside R0)", make_add_tau2(0, 1)),
        ("tau=2b (pair {0,4} crossing R0)", make_add_tau2(0, 4)),
        ("tau>=3 (no 2-hitting set)", add_tau3),
    ]:
        st, cuts = run_tau_case(nm, fn, total_cap=25.0, round_cap=15.0)
        summary[nm] = (st, cuts)
    print("\nSummary:", summary, f"elapsed={time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
