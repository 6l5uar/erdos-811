r"""
Phase 6 Script 4: Class A ({2K_3, Bowtie} at m = 6) Even-t (K_25, t=4) Explicit Search & Obstruction
1) Re-run the exact 36-cell quadratic MILP at K_25 (t=4) for BOTH c0=0 and c0=3 to inspect the exact 10-cell solutions.
2) Build a full K_25 (25 vertices, 300 edges) balanced 6-coloring MILP/SA enforcing:
   - Exact Class A (FORB_FA) rainbow-triangle forbiddenness (or Bowtie-free / 2K3-free!), AND/OR
   - Test if ANY Class-A balanced 6-coloring of K_25 exists!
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
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import phase2_classA_exact_edge_milp as p2ca


def inspect_k25_cell_solutions():
    print("[Part A: Inspecting Exact 36-Cell K_25 (t=4) Class A & CORE7 Solutions]", flush=True)
    for name, fl in [("ClassA", p2ca.FORB_FA), ("CORE7", p2ca.CORE7)]:
        for c0 in (0, 3):
            ok, st, dt, nv, nE, sol = p2ca.solve_exact_quad_36cell_milp(fl, c0, 4, time_limit=30.0, return_sol=True)
            print(f"  {name:7s} c0={c0}: feas={ok} ({dt:.2f}s), n_active_cells={len(sol) if sol else None}", flush=True)
            if sol:
                print(f"    s_cells={sorted(sol.items())}", flush=True)


def k25_classA_full_milp(forb_list, time_limit=60.0):
    """
    Full 25-vertex MILP checking if a balanced 6-coloring of K_25 exists avoiding all triples in forb_list!
    Variables: x[e_idx * 6 + c] binary (300 * 6 = 1800 binaries).
    Break S_25 & S_6 symmetry strongly:
      Fix vertex 0's 24 incident edges directly: c(0, 1..4)=0, c(0, 5..8)=1, ..., c(0, 21..24)=5!
    """
    forb_set = {tuple(sorted(x)) for x in forb_list}
    n = 25
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    eidx = {e: i for i, e in enumerate(edges)}
    ne = len(edges)
    # 300 * 6 binary variables
    nvars = ne * 6
    rows, cols, vals, lbs, ubs = [], [], [], [], []
    rc = 0

    def add(terms, lb, ub):
        nonlocal rc
        for col, v in terms:
            rows.append(rc); cols.append(col); vals.append(float(v))
        lbs.append(float(lb)); ubs.append(float(ub))
        rc += 1

    # 1. Exactly 1 color per edge
    for ei in range(ne):
        add([(ei * 6 + c, 1) for c in range(6)], 1, 1)

    # 2. Balanced degree 4 per vertex & color
    for u in range(n):
        inc = [eidx[(min(u, v), max(u, v))] for v in range(n) if v != u]
        for c in range(6):
            add([(ei * 6 + c, 1) for ei in inc], 4, 4)

    # 3. Precompute allowed/forbidden 3-color tuples (all rainbow triangles must NOT be in forb_set)
    # List ALL forbidden ordered color triples (c_uv, c_uw, c_vw) with distinct colors!
    forb_ordered = []
    for a, b, c in itertools.permutations(range(6), 3):
        if tuple(sorted((a, b, c))) in forb_set:
            forb_ordered.append((a, b, c))

    # Symmetry breaking: fix vertex 0 edges!
    lb = np.zeros(nvars)
    ub = np.ones(nvars)
    for k in range(1, n):
        c_fix = (k - 1) // 4
        ei = eidx[(0, k)]
        for c in range(6):
            if c == c_fix:
                lb[ei * 6 + c] = 1.0
            else:
                ub[ei * 6 + c] = 0.0

    # For triangles incident to 0, we KNOW c(0,u) and c(0,v), so we filter directly into bounds or single constraints!
    # Wait: even simpler! Fix vtx 1..24 upper/lower bounds from 0-triangles BEFORE adding 3-vertex triangle cuts!
    for u in range(1, n):
        c0u = (u - 1) // 4
        for v in range(u + 1, n):
            c0v = (v - 1) // 4
            if c0u == c0v:
                continue
            ei = eidx[(u, v)]
            for c_uv in range(6):
                if c_uv != c0u and c_uv != c0v:
                    if tuple(sorted((c0u, c0v, c_uv))) in forb_set:
                        ub[ei * 6 + c_uv] = 0.0

    # Add forbidden-rainbow-triangle inequalities for triangles NOT containing 0:
    # C(24, 3) = 2024 triangles * |forb_ordered| (for ClassA: 10*6 = 60, for CORE7: 13*6 = 78 -> ~120k sparse constraints?
    # Wait: instead, for each triangle (u,v,w), a forbidden color set {a,b,c} in forb_set requires:
    # Actually 2024 * 60 = 121k rows is slightly big for Python loop, check subset or clique-like cuts!
    # Wait: let's count how fast adding 2024 * 60 is: 3*121k = 364k triplets -> takes 0.4s in Python, and HiGHS solves 1800 binary vars!)
    t0 = time.time()
    for u in range(1, n):
        for v in range(u + 1, n):
            euv = eidx[(u, v)]
            for w in range(v + 1, n):
                euw = eidx[(u, w)]
                evw = eidx[(v, w)]
                for a, b, c in forb_ordered:
                    if ub[euv * 6 + a] == 0 or ub[euw * 6 + b] == 0 or ub[evw * 6 + c] == 0:
                        continue
                    rows.append(rc); cols.append(euv * 6 + a); vals.append(1.0)
                    rows.append(rc); cols.append(euw * 6 + b); vals.append(1.0)
                    rows.append(rc); cols.append(evw * 6 + c); vals.append(1.0)
                    lbs.append(-np.inf); ubs.append(2.0)
                    rc += 1
    print(f"  Built K_25 MILP: vars={nvars}, rows={rc}, nnz={len(vals)} ({time.time()-t0:.2f}s)", flush=True)
    A = csc_matrix((vals, (rows, cols)), shape=(rc, nvars))
    t1 = time.time()
    res = milp(
        c=np.zeros(nvars),
        integrality=np.ones(nvars, dtype=int),
        bounds=Bounds(lb=lb, ub=ub),
        constraints=LinearConstraint(A, np.array(lbs), np.array(ubs)),
        options={"time_limit": time_limit},
    )
    print(f"  K_25 MILP result: success={res.success}, status={res.status} ({res.message}), time={time.time()-t1:.2f}s", flush=True)
    return res


def main():
    t0 = time.time()
    inspect_k25_cell_solutions()
    print("\n[Part B: Full K_25 (t=4) Class A Exact MILP Test]", flush=True)
    k25_classA_full_milp(p2ca.FORB_FA, time_limit=60.0)
    print(f"\nCompleted Phase 6 K25 Class A probe in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
