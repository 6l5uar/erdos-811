r"""
Phase 2 Script 3: Exact Quadratic 36-Cell Edge-Neighborhood MILP (sum_c E_{i,j,c} == s_i * s_j)
- Part A: Test Class A and CORE7 (c0 = 0, 3) on K_13 (t=2) and K_25 (t=4) using sparse scipy.optimize.milp
- Part B: Minimal forbidden-triple dissection on K_13 (t=2, c0=3) + check t=3 (K_19) and t=6 (K_37)
"""
import itertools
import os
import sys
import time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csc_matrix

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
import verify_2k3_bowtie_breakthroughs as v2b

FA = sorted(v2b.FA)
FORB_FA = sorted(v2b.FORB_FA)
CORE7 = sorted(v2b.CORE7)


def solve_exact_quad_36cell_milp(forb_list, c0, t_val, time_limit=30.0, return_sol=False):
    forb_set = {tuple(sorted(x)) for x in forb_list}
    cells = [(a, b) for a in range(6) for b in range(6)]
    valid_p = [p for p, (a, b) in enumerate(cells) if tuple(sorted((c0, a, b))) not in forb_set]
    nv = len(valid_p)

    # Variable layout:
    #   s[0..nv-1]                  : integer in [0, t_val]
    #   z[i*t_val + k]              : binary (nv * t_val vars)  s[i] = sum_k z[i,k], z[i,k] >= z[i,k+1]
    #   q[pair_idx * t_val + k]     : continuous in [0, t_val] for i < j (nv*(nv-1)//2 * t_val vars)
    #   E[eidx]                     : integer in [0, t_val^2] for compatible (i <= j, c)
    n_pairs_lt = nv * (nv - 1) // 2
    pair_lt_idx = {}
    idx_counter = 0
    for i in range(nv):
        for j in range(i + 1, nv):
            pair_lt_idx[(i, j)] = idx_counter
            idx_counter += 1

    E_list = []
    tot_map = {(i, j): [] for i in range(nv) for j in range(i, nv)}
    deg_map = [[[] for _ in range(6)] for _ in range(nv)]
    for i in range(nv):
        a, b = cells[valid_p[i]]
        for j in range(i, nv):
            ap, bp = cells[valid_p[j]]
            for c in range(6):
                if tuple(sorted((a, ap, c))) not in forb_set and tuple(sorted((b, bp, c))) not in forb_set:
                    eidx = len(E_list)
                    E_list.append((i, j, c))
                    tot_map[(i, j)].append(eidx)
                    deg_map[i][c].append((eidx, 2 if i == j else 1))
                    if i != j:
                        deg_map[j][c].append((eidx, 1))

    nE = len(E_list)
    off_s = 0
    off_z = nv
    off_q = off_z + nv * t_val
    off_E = off_q + n_pairs_lt * t_val
    nvars = off_E + nE

    # Build sparse constraints via COO triplets (row, col, val)
    rows_idx, cols_idx, vals = [], [], []
    lbs, ubs = [], []
    rcnt = 0

    def add_con(terms, lb, ub):
        nonlocal rcnt
        for col, v in terms:
            rows_idx.append(rcnt); cols_idx.append(col); vals.append(float(v))
        lbs.append(float(lb)); ubs.append(float(ub))
        rcnt += 1

    # 1. Row and Col sums of s[a, b]
    for a in range(6):
        t_terms = [(off_s + i, 1) for i, pi in enumerate(valid_p) if cells[pi][0] == a]
        rhs = t_val - (1 if a == c0 else 0)
        add_con(t_terms, rhs, rhs)
    for b in range(6):
        t_terms = [(off_s + i, 1) for i, pi in enumerate(valid_p) if cells[pi][1] == b]
        rhs = t_val - (1 if b == c0 else 0)
        add_con(t_terms, rhs, rhs)

    # 2. z linkage & monotonicity: s[i] - sum_k z[i, k] == 0; z[i, k] - z[i, k+1] >= 0
    for i in range(nv):
        add_con([(off_s + i, 1)] + [(off_z + i * t_val + k, -1) for k in range(t_val)], 0, 0)
        for k in range(t_val - 1):
            add_con([(off_z + i * t_val + k, 1), (off_z + i * t_val + k + 1, -1)], 0, 1)

    # 3. McCormick linearization for q[(i,j), k] = z[i, k] * s[j] (i < j):
    #    q - t*z[i,k] <= 0
    #    q - s[j] <= 0
    #    q - s[j] - t*z[i,k] >= -t
    for i in range(nv):
        for j in range(i + 1, nv):
            pidx = pair_lt_idx[(i, j)]
            for k in range(t_val):
                qc = off_q + pidx * t_val + k
                zc = off_z + i * t_val + k
                sc = off_s + j
                add_con([(qc, 1), (zc, -t_val)], -np.inf, 0)
                add_con([(qc, 1), (sc, -1)], -np.inf, 0)
                add_con([(qc, 1), (sc, -1), (zc, -t_val)], -t_val, np.inf)

    # 4. Exact total edges between every cell pair (i <= j):
    #    If i < j: sum_c E[i,j,c] - sum_k q[(i,j), k] == 0
    #    If i == j: sum_c E[i,i,c] - sum_k k * z[i, k] == 0
    for i in range(nv):
        for j in range(i, nv):
            eidxs = tot_map[(i, j)]
            terms = [(off_E + eidx, 1) for eidx in eidxs]
            if i < j:
                pidx = pair_lt_idx[(i, j)]
                terms += [(off_q + pidx * t_val + k, -1) for k in range(t_val)]
            else:
                terms += [(off_z + i * t_val + k, -k) for k in range(t_val)]
            add_con(terms, 0, 0)

    # 5. Exact color degree conservation:
    #    sum_{j!=i} E[i,j,c] + 2*E[i,i,c] - (t - [c==a] - [c==b])*s[i] == 0
    for i, pi in enumerate(valid_p):
        a, b = cells[pi]
        for c in range(6):
            need = t_val - (1 if c == a else 0) - (1 if c == b else 0)
            terms = [(off_E + eidx, coeff) for eidx, coeff in deg_map[i][c]] + [(off_s + i, -need)]
            add_con(terms, 0, 0)

    A_csc = csc_matrix((vals, (rows_idx, cols_idx)), shape=(rcnt, nvars))
    integrality = np.zeros(nvars, dtype=int)
    integrality[off_s:off_z] = 1
    integrality[off_z:off_q] = 1
    integrality[off_E:] = 1
    ub_v = np.concatenate([
        np.full(nv, float(t_val)),
        np.ones(nv * t_val),
        np.full(n_pairs_lt * t_val, float(t_val)),
        np.full(nE, float(t_val * t_val)),
    ])
    bounds = Bounds(lb=np.zeros(nvars), ub=ub_v)
    t0 = time.time()
    res = milp(
        c=np.zeros(nvars),
        integrality=integrality,
        bounds=bounds,
        constraints=LinearConstraint(A_csc, np.array(lbs), np.array(ubs)),
        options={"time_limit": time_limit},
    )
    dt = time.time() - t0
    sol_s = None
    if res.success and return_sol:
        sol_s = {cells[valid_p[i]]: int(round(res.x[off_s + i])) for i in range(nv) if round(res.x[off_s + i]) > 0}
    return res.success, res.status, dt, nv, nE, sol_s


def part_a_main():
    print("[Part A: Exact Quadratic 36-Cell Edge-Neighborhood MILP (sum_c E == s_i * s_j)]", flush=True)
    for name, fl in [("ClassA", FORB_FA), ("CORE7", CORE7)]:
        for c0 in (0, 3):
            for t_val, label in [(2, "K_13"), (4, "K_25")]:
                tl = 10.0 if label == "K_13" else 16.0
                feas, st, dt, nv, nE, sol_s = solve_exact_quad_36cell_milp(fl, c0, t_val, time_limit=tl, return_sol=True)
                print(
                    f"  {name:6s} c0={c0} {label} (t={t_val}): cells={nv:2d}, E_vars={nE:4d} -> MILP_feas={str(feas):5s} (status={st}, {dt:.2f}s)",
                    flush=True,
                )
                if feas and label == "K_25":
                    # Verify sum_s = 23 and summarize nonzero cells
                    assert sum(sol_s.values()) == 6 * t_val - 1
                    print(f"    K_25 nonzero cells ({len(sol_s)} cells, sum={sum(sol_s.values())}): {sol_s}", flush=True)


def part_b_dissection():
    print("\n[Part B: Minimal Forbidden-Triple Dissection (c0=3, K_13) & Higher t Check on ClassA c0=3]", flush=True)
    extra3 = [(1, 2, 3), (0, 2, 4), (0, 1, 5)]
    for r in range(4):
        for comb in itertools.combinations(extra3, r):
            fl = CORE7 + list(comb)
            feas, st, dt, _, _, _ = solve_exact_quad_36cell_milp(fl, 3, 2, time_limit=8.0)
            print(f"  CORE7 + {list(comb)}: K_13 c0=3 MILP_feas={str(feas):5s} (st={st}, {dt:.2f}s)", flush=True)

    # Also test ClassA c0=3 at t=3 (K_19 parity check) and t=6 (K_37)
    for t_val, label in [(3, "K_19 (odd t=3)"), (6, "K_37 (even t=6)")]:
        feas, st, dt, nv, nE, _ = solve_exact_quad_36cell_milp(FORB_FA, 3, t_val, time_limit=14.0)
        print(f"  ClassA c0=3 {label:16s}: MILP_feas={str(feas):5s} (st={st}, {dt:.2f}s)", flush=True)


if __name__ == "__main__":
    part_a_main()
    part_b_dissection()
