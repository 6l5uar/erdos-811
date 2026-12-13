r"""
Stage 1A: Tight LP-Root MILP for C_7 at m = 10 (|F| >= 21) via Continuous v_{R,c} Variables
and Degree-Ordered Symmetry Breaking across tau = 1, tau = 2, tau >= 3.

Compared to the 210+120 binary MILP in probe_c7_m10_konig_tau_split.py, adding continuous
variables v_{R,c} in [0, 6] representing vc(H_{R,c} x K_2) allows us to enforce:
  - sum_{c in R} v_{R,c} >= 18 * x_R
  - v_{R,c} <= 6 * x_R
  - v_{R,c} <= 2 * sum_{{a,b} in B1} y_{c,a,b}
  - v_{R,c} <= 2 * x_R + 2 * sum_{{a,b} in B1\{u}} y_{c,a,b}         (kills all stars)
  - v_{R,c} <= 4 * x_R + 2 * sum_{{a,b} in B1\{u,w}} y_{c,a,b}       (kills all double-stars)
  - v_{R,c} <= 5 * x_R + sum_{b in B1\{u}} y_{c,u,b}                 (isolated vertex bound)
  - v_{R,c} <= 4 * x_R + sum_{e touching {u,w}} y_{c,e}              (two isolated vertices bound)
plus lossless tau-split and degree-ordered symmetry breaking, with lazy exact Konig cuts.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets


def build_tight_vc_base(m=10, r=4):
    r_sets = list(itertools.combinations(range(m), r))
    r_masks = [sum(1 << i for i in R) for R in r_sets]
    x_sets = list(itertools.combinations(range(m), 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nR, nX = len(r_sets), len(x_sets)
    nV = nR * r
    nv = nR + nX + nV
    need = (m - r) * (m - r - 3)  # 6 * 3 = 18

    def v_idx(ri, k):
        return nR + nX + ri * r + k

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0

    # 1) y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(x_masks):
        for ri, Rm in enumerate(r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc])
                cols.extend([nR + xi, ri])
                vals.extend([1.0, 1.0])
                lb.append(-np.inf)
                ub.append(1.0)
                rc += 1

    # 2) v_{R,c} <= 6 * x_R and sum_{c in R} v_{R,c} >= need * x_R
    for ri, (R, Rm) in enumerate(zip(r_sets, r_masks)):
        for k in range(r):
            rows.extend([rc, rc])
            cols.extend([v_idx(ri, k), ri])
            vals.extend([1.0, -6.0])
            lb.append(-np.inf)
            ub.append(0.0)
            rc += 1

        for k in range(r):
            rows.append(rc)
            cols.append(v_idx(ri, k))
            vals.append(1.0)
        rows.append(rc)
        cols.append(ri)
        vals.append(-float(need))
        lb.append(0.0)
        ub.append(np.inf)
        rc += 1

        B1 = [i for i in range(m) if not ((Rm >> i) & 1)]
        b_pairs = list(itertools.combinations(B1, 2))
        b_triples_sub = {u: [p for p in b_pairs if u not in p] for u in B1}
        b_touch = {u: [p for p in b_pairs if u in p] for u in B1}

        for k, c in enumerate(R):
            vk = v_idx(ri, k)
            # v_{R,c} <= 2 * sum y_{c,a,b}
            rows.append(rc); cols.append(vk); vals.append(1.0)
            for a, b in b_pairs:
                rows.append(rc); cols.append(nR + x_map[(1 << c) | (1 << a) | (1 << b)]); vals.append(-2.0)
            lb.append(-np.inf); ub.append(0.0); rc += 1

            # Star cuts + isolated-1 cuts for each u in B1
            for u in B1:
                rows.extend([rc, rc]); cols.extend([vk, ri]); vals.extend([1.0, -2.0])
                for a, b in b_triples_sub[u]:
                    rows.append(rc); cols.append(nR + x_map[(1 << c) | (1 << a) | (1 << b)]); vals.append(-2.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

                rows.extend([rc, rc]); cols.extend([vk, ri]); vals.extend([1.0, -5.0])
                for a, b in b_touch[u]:
                    rows.append(rc); cols.append(nR + x_map[(1 << c) | (1 << a) | (1 << b)]); vals.append(-1.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

            # Double-star cuts + isolated-2 cuts for each {u, w} subset B1
            for u, w in itertools.combinations(B1, 2):
                rows.extend([rc, rc]); cols.extend([vk, ri]); vals.extend([1.0, -4.0])
                for a, b in b_pairs:
                    if u not in (a, b) and w not in (a, b):
                        rows.append(rc); cols.append(nR + x_map[(1 << c) | (1 << a) | (1 << b)]); vals.append(-2.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

                rows.extend([rc, rc]); cols.extend([vk, ri]); vals.extend([1.0, -4.0])
                for a, b in b_pairs:
                    if u in (a, b) or w in (a, b):
                        rows.append(rc); cols.append(nR + x_map[(1 << c) | (1 << a) | (1 << b)]); vals.append(-1.0)
                lb.append(-np.inf); ub.append(0.0); rc += 1

    # Degree lookup: deg_sets[c] = indices of R containing c
    deg_sets = [[ri for ri, Rm in enumerate(r_masks) if (Rm >> c) & 1] for c in range(m)]
    return r_sets, r_masks, x_masks, x_map, nR, nX, nv, need, deg_sets, rows, cols, vals, lb, ub


def add_deg_order(order_list, deg_sets, rows, cols, vals, lb, ub):
    for a, b in zip(order_list[:-1], order_list[1:]):
        rc = len(lb)
        sa = set(deg_sets[a])
        sb = set(deg_sets[b])
        for ri in sa - sb:
            rows.append(rc); cols.append(ri); vals.append(1.0)
        for ri in sb - sa:
            rows.append(rc); cols.append(ri); vals.append(-1.0)
        lb.append(0.0)
        ub.append(np.inf)


def run_case(case_name, mode, total_cap=45.0, round_cap=30.0, f_min=21):
    m, r = 10, 4
    t0 = time.time()
    (
        r_sets, r_masks, x_masks, x_map, nR, nX, nv, need, deg_sets,
        base_rows, base_cols, base_vals, base_lb, base_ub,
    ) = build_tight_vc_base(m, r)

    rows = list(base_rows)
    cols = list(base_cols)
    vals = list(base_vals)
    lb_c = list(base_lb)
    ub_c = list(base_ub)

    integrality = np.zeros(nv, dtype=int)
    integrality[: nR + nX] = 1
    var_lb = np.zeros(nv)
    var_ub = np.ones(nv)
    var_ub[nR + nX :] = 6.0

    # sum x_R >= f_min
    rc = len(lb_c)
    rows.extend([rc] * nR); cols.extend(range(nR)); vals.extend([1.0] * nR)
    lb_c.append(float(f_min)); ub_c.append(np.inf)

    if mode == "tau1":
        for ri, Rm in enumerate(r_masks):
            if not (Rm & 1):
                var_ub[ri] = 0.0
                var_ub[nR + nX + ri * r : nR + nX + (ri + 1) * r] = 0.0
        # For X containing 0, y_X can only be constrained to 1 if free; d(1) >= ... >= d(9)
        add_deg_order(list(range(1, 10)), deg_sets, rows, cols, vals, lb_c, ub_c)
    elif mode == "tau2":
        for ri, Rm in enumerate(r_masks):
            if not (Rm & 3):
                var_ub[ri] = 0.0
                var_ub[nR + nX + ri * r : nR + nX + (ri + 1) * r] = 0.0
        # tau >= 2: both color 0 and color 1 must be missed by at least one R
        for c in (0, 1):
            rc = len(lb_c)
            for ri, Rm in enumerate(r_masks):
                if (Rm & 3) and not ((Rm >> c) & 1):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb_c.append(1.0); ub_c.append(np.inf)
        add_deg_order([0, 1], deg_sets, rows, cols, vals, lb_c, ub_c)
        add_deg_order(list(range(2, 10)), deg_sets, rows, cols, vals, lb_c, ub_c)
    elif mode == "tau3":
        for u, v in itertools.combinations(range(10), 2):
            pm = (1 << u) | (1 << v)
            rc = len(lb_c)
            for ri, Rm in enumerate(r_masks):
                if not (Rm & pm):
                    rows.append(rc); cols.append(ri); vals.append(1.0)
            lb_c.append(1.0); ub_c.append(np.inf)
        add_deg_order(list(range(10)), deg_sets, rows, cols, vals, lb_c, ub_c)
    else:
        raise ValueError(mode)

    print(f"\n=== {case_name} (nv={nv}, rows={len(lb_c)}, f_min={f_min}) ===", flush=True)

    # Check LP root first
    A_lp = csc_matrix((vals, (rows, cols)), shape=(len(lb_c), nv))
    c_maxF = np.zeros(nv)
    c_maxF[:nR] = -1.0
    r_lp = milp(
        c=c_maxF, integrality=np.zeros(nv, dtype=int), bounds=Bounds(var_lb, var_ub),
        constraints=LinearConstraint(A_lp, lb_c, ub_c),
    )
    print(f"  Root LP max|F|: success={r_lp.success}, status={r_lp.status}, val={-r_lp.fun if r_lp.fun is not None else None}", flush=True)
    if r_lp.status == 2:
        print(f"  ROOT LP INFEASIBLE! Proven impossible for {case_name} in {time.time()-t0:.2f}s!", flush=True)
        return "INFEASIBLE_ROOT_LP", 0, time.time() - t0

    seen_cuts = set()
    total_cuts = 0
    for rnd in range(1, 50):
        el = time.time() - t0
        if el >= total_cap:
            print(f"  TIMEOUT at round {rnd} ({el:.2f}s, cuts={total_cuts})", flush=True)
            return "TIMEOUT", total_cuts, el

        A_sp = csc_matrix((vals, (rows, cols)), shape=(len(lb_c), nv))
        res = milp(
            c=np.zeros(nv),
            integrality=integrality,
            bounds=Bounds(var_lb, var_ub),
            constraints=LinearConstraint(A_sp, lb_c, ub_c),
            options={"time_limit": min(round_cap, total_cap - el + 0.5)},
        )
        if res.status == 2:
            dt = time.time() - t0
            print(f"  MILP INFEASIBLE at round {rnd} ({dt:.2f}s, cuts={total_cuts}) [PROVEN!]", flush=True)
            return "INFEASIBLE", total_cuts, dt
        if res.status != 0 or res.x is None:
            dt = time.time() - t0
            print(f"  MILP TIMEOUT/UNKNOWN (status={res.status}, {dt:.2f}s, cuts={total_cuts}): {res.message}", flush=True)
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
            vc_sum = 0
            for k, c in enumerate(R1):
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                actual_vc = len(A_c) + len(B_c)
                vc_sum += actual_vc
                v_val = float(res.x[nR + nX + ri * r + k])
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
            rc_new = len(lb_c)
            # v_{R,c} - actual_vc * x_R - 2 * sum_{uncov} y_X <= 0
            rows.extend([rc_new, rc_new])
            cols.extend([nR + nX + ri * r + k, ri])
            vals.extend([1.0, -float(actual_vc)])
            for Xm in uncov:
                rows.append(rc_new)
                cols.append(nR + x_map[Xm])
                vals.append(-2.0)
            lb_c.append(-np.inf)
            ub_c.append(0.0)
            added += 1
            total_cuts += 1

        print(
            f"  Round {rnd:2d}: |F|={len(chosen_idx)}, |T3|={len(t3_set)}, min_vc={min_vc}/{need}, "
            f"added={added} (tot={total_cuts}, {time.time()-t0:.2f}s)",
            flush=True,
        )
        if added == 0:
            print("  WARNING: min_vc < need yet no violated v_{R,c} cut added!", flush=True)
            return "STALLED", total_cuts, time.time() - t0

    return "MAX_ROUNDS", total_cuts, time.time() - t0


def main():
    t0 = time.time()
    print("[Stage 1A: Tight Continuous-VC Star/Double-Star MILP for C_7 (m = 10, |F| >= 21)]", flush=True)
    summary = {}
    for nm, mode in [
        ("tau=1 (0 in all R)", "tau1"),
        ("tau=2 ({0,1} 2-hit, d0>=d1)", "tau2"),
        ("tau>=3 (no 2-hitting set)", "tau3"),
    ]:
        st, cuts, dt = run_case(nm, mode, total_cap=45.0, round_cap=30.0, f_min=21)
        summary[nm] = (st, cuts, round(dt, 2))
    print("\nSummary:", summary, f"total_elapsed={time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
