r"""
Stage 2C: Lean Lazy-VC Konig MILP for C_7 at m = 10 (|F| >= 21).

Fixes the 41,379-row bloat of Stage 1A by:
  1) Including ONLY active R sets in each tau-case (e.g., 84 R sets for tau=1, 140 for tau=2),
  2) Using minimal base inequalities (~2k-5k rows) for continuous v_{R, c} in [0, 6]:
       v_{R, c} <= 6 * x_R, sum_{c in R} v_{R, c} >= 18 * x_R, v_{R, c} <= 2 * sum y_{c,a,b},
     (and for tau=1, substituting v_{R, 0} = 6 * x_R directly!),
  3) Breaking symmetry via degree order d(i) >= d(i+1),
  4) Lazily adding exact Konig cuts v_{R,c} <= actual_vc * x_R + 2 * sum_{uncov} y_X ONLY
     when violated by an integer incumbent.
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


def run_lean_lazy_case(case_name, mode, total_cap=45.0, round_cap=15.0, f_min=21):
    m, r = 10, 4
    need = (m - r) * (m - r - 3)  # 18
    t0 = time.time()

    all_r = list(itertools.combinations(range(m), r))
    if mode == "tau1":
        r_sets = [R for R in all_r if 0 in R]
        # Eliminate c=0 (since 0 in all R => y_{0,a,b}=1 and v_{R,0} = 6*x_R)
        x_sets = [X for X in itertools.combinations(range(m), 3) if 0 not in X]
        c_list_fn = lambda R: [c for c in R if c != 0]
        r_need = 12
    elif mode == "tau2":
        r_sets = [R for R in all_r if (0 in R or 1 in R)]
        x_sets = list(itertools.combinations(range(m), 3))
        c_list_fn = lambda R: list(R)
        r_need = 18
    elif mode == "tau3":
        r_sets = all_r
        x_sets = list(itertools.combinations(range(m), 3))
        c_list_fn = lambda R: list(R)
        r_need = 18
    else:
        raise ValueError(mode)

    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nR, nX = len(r_sets), len(x_sets)
    rc_per_R = len(c_list_fn(r_sets[0]))
    nv = nR + nX + nR * rc_per_R

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0

    # sum x_R >= f_min
    rows.extend([rc] * nR); cols.extend(range(nR)); vals.extend([1.0] * nR)
    lb.append(float(f_min)); ub.append(np.inf); rc += 1

    # 1) y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(x_masks):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc]); cols.extend([nR + xi, ri]); vals.extend([1.0, 1.0])
                lb.append(-np.inf); ub.append(1.0); rc += 1

    # 2) Minimal continuous v_{R, c} coupling
    for ri, (R, Rm) in enumerate(zip(r_sets, r_masks)):
        clist = c_list_fn(R)
        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))
        for k, c in enumerate(clist):
            vk = nR + nX + ri * rc_per_R + k
            rows.extend([rc, rc]); cols.extend([vk, ri]); vals.extend([1.0, -6.0])
            lb.append(-np.inf); ub.append(0.0); rc += 1

            rows.append(rc); cols.append(vk); vals.append(1.0)
            for a, b in b_pairs:
                Xm = (1 << c) | (1 << a) | (1 << b)
                if Xm in x_map:
                    rows.append(rc); cols.append(nR + x_map[Xm]); vals.append(-2.0)
            lb.append(-np.inf); ub.append(0.0); rc += 1

        for k in range(len(clist)):
            rows.append(rc); cols.append(nR + nX + ri * rc_per_R + k); vals.append(1.0)
        rows.append(rc); cols.append(ri); vals.append(-float(r_need))
        lb.append(0.0); ub.append(np.inf); rc += 1

    # Mode-specific constraints & degree-ordering symmetry breaking
    deg_sets = [[ri for ri, Rm in enumerate(r_masks) if (Rm >> c) & 1] for c in range(m)]

    def add_deg_order(order_list):
        nonlocal rc
        for a, b in zip(order_list[:-1], order_list[1:]):
            sa, sb = set(deg_sets[a]), set(deg_sets[b])
            for ri in sa - sb:
                rows.append(rc); cols.append(ri); vals.append(1.0)
            for ri in sb - sa:
                rows.append(rc); cols.append(ri); vals.append(-1.0)
            lb.append(0.0); ub.append(np.inf); rc += 1

    if mode == "tau1":
        # Note also d(i) <= f_min - 1 for tau >= 1? Actually any color i in ALL R is impossible (2 colors -> vc=6+6=12 < 18)!
        # Better: for i in 1..9, d(i) <= sum_R x_R - 1! i.e. sum_{R not ni i} x_R >= 1!
        for i in range(1, m):
            for ri, Rm in enumerate(r_masks):
                if not ((Rm >> i) & 1):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb.append(1.0); ub.append(np.inf); rc += 1
        add_deg_order(list(range(1, m)))
    elif mode == "tau2":
        for i in (0, 1):
            for ri, Rm in enumerate(r_masks):
                if not ((Rm >> i) & 1):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb.append(1.0); ub.append(np.inf); rc += 1
        add_deg_order([0, 1])
        add_deg_order(list(range(2, m)))
    elif mode == "tau3":
        for u, v in itertools.combinations(range(m), 2):
            pm = (1 << u) | (1 << v)
            for ri, Rm in enumerate(r_masks):
                if not (Rm & pm):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb.append(1.0); ub.append(np.inf); rc += 1
        add_deg_order(list(range(m)))

    integrality = np.zeros(nv, dtype=int)
    integrality[: nR + nX] = 1
    var_lb = np.zeros(nv)
    var_ub = np.ones(nv)
    var_ub[nR + nX :] = 6.0

    print(f"\n=== {case_name} (nR={nR}, nX={nX}, nv={nv}, base_rows={rc}) ===", flush=True)

    seen_cuts = set()
    total_cuts = 0
    for rnd in range(1, 60):
        el = time.time() - t0
        if el >= total_cap:
            print(f"  TIMEOUT at round {rnd} ({el:.2f}s, cuts={total_cuts})", flush=True)
            return "TIMEOUT", total_cuts, el

        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=integrality, bounds=Bounds(var_lb, var_ub),
            constraints=LinearConstraint(A_sp, lb, ub),
            options={"time_limit": min(round_cap, total_cap - el + 0.5)},
        )
        if res.status == 2:
            dt = time.time() - t0
            print(f"  INFEASIBLE at round {rnd} ({dt:.2f}s, {total_cuts} lazy VC cuts) [PROVEN!]", flush=True)
            return "INFEASIBLE", total_cuts, dt
        if res.status != 0 or res.x is None:
            dt = time.time() - t0
            print(f"  TIMEOUT (status={res.status}, {dt:.2f}s, {total_cuts} cuts): {res.message}", flush=True)
            return "TIMEOUT", total_cuts, dt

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
            clist = c_list_fn(R1)
            vc_sum = 6 if mode == "tau1" else 0
            for k, c in enumerate(clist):
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                actual_vc = len(A_c) + len(B_c)
                vc_sum += actual_vc
                v_val = float(res.x[nR + nX + ri * rc_per_R + k])
                if actual_vc + 1e-5 < v_val:
                    uncov = []
                    for a, b in b_pairs:
                        if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                            uncov.append((1 << c) | (1 << a) | (1 << b))
                    violators.append((ri, k, actual_vc, sorted(set(uncov))))
            if vc_sum < min_vc:
                min_vc = vc_sum

        if min_vc >= need:
            dt = time.time() - t0
            print(
                f"  GENUINE WITNESS FOUND at round {rnd} ({dt:.2f}s)! |F|={len(chosen_idx)}, |T3|={len(t3_set)}, "
                f"min_vc={min_vc}/{need}, F={[r_sets[i] for i in chosen_idx]}",
                flush=True,
            )
            return "GENUINE", total_cuts, dt

        added = 0
        for ri, k, actual_vc, uncov in violators:
            sig = (ri, k, actual_vc, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            rows.extend([rc, rc])
            cols.extend([nR + nX + ri * rc_per_R + k, ri])
            vals.extend([1.0, -float(actual_vc)])
            for Xm in uncov:
                if Xm in x_map:
                    rows.append(rc); cols.append(nR + x_map[Xm]); vals.append(-2.0)
            lb.append(-np.inf); ub.append(0.0); rc += 1
            added += 1; total_cuts += 1

        print(
            f"  Round {rnd:2d}: |F|={len(chosen_idx)}, |T3|={len(t3_set)}, min_vc={min_vc}/{need}, "
            f"added={added} (tot={total_cuts}, {time.time()-t0:.2f}s)",
            flush=True,
        )
        if added == 0:
            print("  STALLED!", flush=True)
            return "STALLED", total_cuts, time.time() - t0

    return "MAX_ROUNDS", total_cuts, time.time() - t0


def main():
    t0 = time.time()
    print("[Stage 2C: Lean Lazy-VC Konig MILP for C_7 (m = 10, |F| >= 21)]", flush=True)
    summary = {}
    for nm, mode in [
        ("tau=1 (0 in all R)", "tau1"),
        ("tau=2 ({0,1} 2-hit)", "tau2"),
        ("tau>=3 (no 2-hit)", "tau3"),
    ]:
        st, cuts, dt = run_lean_lazy_case(nm, mode, total_cap=45.0, round_cap=15.0, f_min=21)
        summary[nm] = (st, cuts, round(dt, 2))
    print("\nSummary:", summary, f"total_elapsed={time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
