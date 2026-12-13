r"""
Wave 1 Prong 3: Surgical 3-Vertex Coupling & S_7 Birkhoff Probe on C_6 at m = 7.

Evaluates the 3 surviving tau = 3 intersecting 3-graphs on [7] from Probe 1C:
  - Orb 7:  |F|=10, degs=(6,6,6,6,2,2,2)
  - Orb 8:  |F|=10, degs=(5,5,5,5,5,5,0)
  - Orb 14: |F|= 7, degs=(3,3,3,3,3,3,3) (Fano)
1) Exhaustive S_7 evaluation (all 5,040 permutations) via sym4_m7 escape LP.
2) Convex Birkhoff mixture LP over ALL 5,040 permutations with uniform marginal constraint
   to test whether continuous convex combinations force strictly positive escape!
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)

import phase3_c6_m7_rigorous as p3


def sym4_m7(M, allowed_triples):
    """Exact 2-edge matrix escape LP on [7] for an intersecting 3-graph allowed_triples."""
    cells = [(a, ap, float(M[a, ap])) for a in range(7) for ap in range(7) if M[a, ap] > 1e-11]
    nc = len(cells)
    bad_obj = []
    pv_map = {}
    deg_v = [[[] for _ in range(7)] for _ in range(nc)]
    vid = 0
    for i in range(nc):
        a, ap, _ = cells[i]
        for j in range(i, nc):
            b, bp, _ = cells[j]
            pv = []
            for c in range(7):
                d1 = 1.0 if (a != c and c != bp and a != bp) else 0.0
                d2 = 1.0 if (b != c and c != ap and b != ap) else 0.0
                b1 = 1.0 if (d1 > 0 and tuple(sorted((a, c, bp))) not in allowed_triples) else 0.0
                b2 = 1.0 if (d2 > 0 and tuple(sorted((b, c, ap))) not in allowed_triples) else 0.0
                if i == j:
                    bad_obj.append(2.0 * b1)
                    deg_v[i][c].append((vid, 2.0))
                else:
                    bad_obj.append(b1 + b2)
                    deg_v[i][c].append((vid, 1.0))
                    deg_v[j][c].append((vid, 1.0))
                pv.append(vid)
                vid += 1
            pv_map[(i, j)] = pv
    rr, cc, vv, rhs = [], [], [], []
    rc = 0
    for i in range(nc):
        mi = cells[i][2]
        for j in range(i, nc):
            mj = cells[j][2]
            for v_id in pv_map[(i, j)]:
                rr.append(rc); cc.append(v_id); vv.append(1.0)
            rhs.append(0.5 * mi * mi if i == j else mi * mj)
            rc += 1
    for i in range(nc):
        mi = cells[i][2]
        for c in range(7):
            for v_id, cf in deg_v[i][c]:
                rr.append(rc); cc.append(v_id); vv.append(cf)
            rhs.append(mi)
            rc += 1
    A = csc_matrix((vv, (rr, cc)), shape=(rc, vid))
    r1 = linprog(np.array(bad_obj), A_eq=A, b_eq=np.array(rhs), bounds=(0.0, None), method="highs")
    if not r1.success:
        return None
    return float(r1.fun)


def aut_group_3graph(triples_set):
    aut = []
    for p in itertools.permutations(range(7)):
        if all(tuple(sorted((p[a], p[b], p[c]))) in triples_set for a, b, c in triples_set):
            aut.append(p)
    return aut


def main():
    t0 = time.time()
    print("[Wave 1 Prong 3: Surgical C_6 (m=7) S_7 Permutation & Birkhoff Probe]", flush=True)
    orbs = p3.get_15_orbits_and_sols()
    all_perms = list(itertools.permutations(range(7)))
    perm_to_idx = {p: i for i, p in enumerate(all_perms)}

    # Indices 7, 8, 14 match Probe 1C: check their degrees explicitly!
    for oi in (7, 8, 14):
        ts, mult = orbs[oi]
        ts_set = set(ts)
        degs = tuple(sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True))
        aut = aut_group_3graph(ts_set)
        aut_inv = []
        for q in aut:
            qi = [0] * 7
            for i in range(7):
                qi[q[i]] = i
            aut_inv.append(tuple(qi))
        print(f"\n--- Orbit {oi} (|F|={len(ts)}, degs={degs}, |Aut|={len(aut)}) ---", flush=True)

        # Group 5,040 perms modulo Aut conjugation p -> q o p o q^{-1}
        visited = bytearray(5040)
        reps = []
        rep_weights = []
        for idx_p, p in enumerate(all_perms):
            if visited[idx_p]:
                continue
            orb_sz = 0
            for q, qi in zip(aut, aut_inv):
                pc = tuple(q[p[qi[i]]] for i in range(7))
                pi_c = perm_to_idx[pc]
                if not visited[pi_c]:
                    visited[pi_c] = 1
                    orb_sz += 1
            reps.append(p)
            rep_weights.append(orb_sz)

        zero_count = 0
        zero_reps = []
        min_nz = 999.0
        min_nz_p = None
        max_esc = -1.0
        escs = []
        for p, w in zip(reps, rep_weights):
            M = np.zeros((7, 7))
            for i in range(7):
                M[i, p[i]] = 1.0
            e = sym4_m7(M, ts_set)
            escs.append(e)
            if e < 1e-6:
                zero_count += w
                zero_reps.append((p, w))
            else:
                if e < min_nz:
                    min_nz = e
                    min_nz_p = p
            if e > max_esc:
                max_esc = e

        print(f"  S_7 / Aut conjugation orbits: {len(reps)}", flush=True)
        print(f"  Zero-escape permutations in S_7: {zero_count}/5040", flush=True)
        for p, w in zero_reps[:10]:
            print(f"    zero rep (mult={w}): {p}", flush=True)
        print(f"  Min nonzero perm escape = {min_nz:.6f} (at {min_nz_p}), max = {max_esc:.6f}", flush=True)

        # Birkhoff convex-hull LP over conj-orbit symmetrized matrices (or full 5040 if |Aut| >= 1):
        # Wait: minimize sum w_r * esc(r) s.t. sum w_r = 1, sum w_r * M_avg(r) = (1/7)*J?
        #Wait! Even simpler: take the direct mixture of ALL 5,040 permutations M = sum_p lam_p P_p?
        # Wait: esc is CONVEX? No! min_esc(sum lam_p P_p) <= sum lam_p esc(P_p) is upper bound, NOT lower bound, EXCEPT each zero-perm individually might NOT form a uniform doubly-stochastic matrix!
        # Let's check BOTH:
        #   (1) Can the ZERO-escape permutations ALONE average to J/7? (Linear feasibility over zero_perms!)
        #   (2) What is min sum_p lam_p * esc(P_p) over Doubly Stochastic Birkhoff polytope (sum lam_p P_p = J/7)?
        zero_all = []
        for p, _ in zero_reps:
            for q, qi in zip(aut, aut_inv):
                pc = tuple(q[p[qi[i]]] for i in range(7))
                if pc not in zero_all:
                    zero_all.append(pc)
        if zero_all:
            # Check if uniform J/7 is in convex hull of zero_all
            Aeq = np.zeros((49 + 1, len(zero_all)))
            for idx_z, p in enumerate(zero_all):
                for i in range(7):
                    Aeq[i * 7 + p[i], idx_z] = 1.0
                Aeq[49, idx_z] = 1.0
            beq = np.full(50, 1.0 / 7.0)
            beq[49] = 1.0
            rz = linprog(np.zeros(len(zero_all)), A_eq=Aeq, b_eq=beq, bounds=(0.0, None), method="highs")
            print(f"  J/7 in convex hull of {len(zero_all)} zero-escape perms? {rz.success}", flush=True)
        else:
            print("  No zero-escape perms exist! Hull infeasible!", flush=True)

        # Also check min sum_{r} lam_r * esc(r) s.t. sum_r lam_r * sym_avg(M_r) = J/7 (exact Birkhoff LP modulo Aut):
        Aeq_b = np.zeros((49 + 1, len(reps)))
        obj_b = np.array(escs, dtype=np.float64)
        for ri, (p, w) in enumerate(zip(reps, rep_weights)):
            M_avg = np.zeros((7, 7))
            for q, qi in zip(aut, aut_inv):
                pc = tuple(q[p[qi[i]]] for i in range(7))
                for i in range(7):
                    M_avg[i, pc[i]] += 1.0 / len(aut)
            Aeq_b[:49, ri] = M_avg.ravel()
            Aeq_b[49, ri] = 1.0
        beq_b = np.full(50, 1.0 / 7.0)
        beq_b[49] = 1.0
        rb = linprog(obj_b, A_eq=Aeq_b, b_eq=beq_b, bounds=(0.0, None), method="highs")
        print(f"  Birkhoff LP min expected perm-escape for J/7 = {rb.fun:.6f} (success={rb.success})", flush=True)

    print(f"\nCompleted Prong 3 in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
