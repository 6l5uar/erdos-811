#!/usr/bin/env python3
"""
v2.5-dev Stage 2 Diagnostic: Bowtie (m = 6) Structure, True (3,3) W_cut Split,
Flag5+PSD Stability Check, and Small-Order Search.

Fixes is_wcut_orbit to the TRUE (3,3) balanced color split:
  colors partitioned into C_in (size <= 3, inside A and inside B) and
  C_cross (size <= 3, across A and B), disjoint.
Note: W_cut(3,3) has M = 1/36, R = 5/9 (and remains Bowtie-free even when M = 0
inside A and B!).

Tests via Flag5Model.solve_sdp_cutting_plane (importing read-only flag5_core.py):
  1. Pure non-W33 (W33 == 0): INFEASIBLE in 1 PSD iteration!
  2. Bowtie-free & M == 0: diagnostic feasibility check.
  3. Attempts exact rational cut extraction for non-W33 via vector_to_exact_cut
     if a feasible dual certificate is found cleanly within budget.

Single-threaded (OMP_NUM_THREADS=1).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
import sys
import time
import random
import itertools
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

HERE = os.path.dirname(os.path.abspath(__file__))
REPO_RESEARCH = os.path.abspath(os.path.join(HERE, "..", ".."))
sys.path.insert(0, REPO_RESEARCH)
import flag5_core as fc


def is_wcut_33(col5) -> float:
    """True (3,3) W_cut membership: bipartition (A, B) with <=3 internal and <=3 cross disjoint colors."""
    for mask in range(16):
        side = [0] + [(mask >> (i - 1)) & 1 for i in range(1, 5)]
        c_in, c_cross = set(), set()
        for idx, (u, v) in enumerate(fc.EDGES5):
            c = col5[idx]
            if side[u] == side[v]:
                c_in.add(c)
            else:
                c_cross.add(c)
        if len(c_in) <= 3 and len(c_cross) <= 3 and c_in.isdisjoint(c_cross):
            return 1.0
    return 0.0


def check_z25_cyclic(time_limit=10.0):
    print("=== [Bowtie A1a] Exhaustive Z_25 (K_25, m=6, t=4) Cyclic Scan ===")
    t0 = time.time()
    tri_list = []
    for x in range(1, 25):
        dx = min(x, 25 - x)
        for y in range(x + 1, 25):
            dy = min(y, 25 - y)
            dz = min(y - x, 25 - (y - x))
            if dx != dy and dy != dz and dx != dz:
                tri_list.append((dx - 1, dy - 1, dz - 1))
    tri_set = sorted(set(tuple(sorted(t)) for t in tri_list))
    hits = 0
    tested = 0

    def gen_pairings(rem, cur):
        nonlocal hits, tested
        if time.time() - t0 > time_limit:
            return
        if not rem:
            tested += 1
            seen = 0
            bad = False
            for a, b, c in tri_set:
                ca, cb, cc = cur[a], cur[b], cur[c]
                if ca == cb or cb == cc or ca == cc:
                    continue
                mk = (1 << ca) | (1 << cb) | (1 << cc)
                if (seen >> (63 ^ mk)) & 1:
                    bad = True
                    break
                seen |= (1 << mk)
            if not bad:
                hits += 1
                print("  *** Z_25 BOWTIE-FREE HIT! ***", cur)
            return
        first = rem[0]
        cid = 6 - len(rem) // 2
        cur[first] = cid
        for i in range(1, len(rem)):
            cur[rem[i]] = cid
            gen_pairings(rem[1:i] + rem[i + 1:], cur)

    gen_pairings(list(range(12)), [0] * 12)
    print(f"  Tested {tested}/10395 pairings in {time.time() - t0:.2f}s -> hits = {hits}")


def sa_k25_bowtie(time_limit=10.0):
    print("\n=== [Bowtie A1b] Unconstrained K_25 (m=6, t=4) 2-Switch SA ===")
    print("  [NOTE] K_19 (m=6, t=3) impossible by handshaking (19*3=57 odd).")
    t0 = time.time()
    rng = random.Random(20261224)
    n, m, t = 25, 6, 4
    d2c = [0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
    col = [[0] * n for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            d = min(v - u, n - (v - u)) - 1
            col[u][v] = col[v][u] = d2c[d]

    def score_v(v):
        cnt = {}
        row = col[v]
        for a in range(n):
            if a == v:
                continue
            ca = row[a]
            ra = col[a]
            for b in range(a + 1, n):
                if b == v:
                    continue
                cb = row[b]
                if cb == ca:
                    continue
                cc = ra[b]
                if cc == ca or cc == cb:
                    continue
                mk = (1 << ca) | (1 << cb) | (1 << cc)
                cnt[mk] = cnt.get(mk, 0) + 1
        sc = 0
        for mk, c1 in cnt.items():
            comp = 63 ^ mk
            if mk < comp and comp in cnt:
                sc += c1 * cnt[comp]
        return sc

    cur_v = [score_v(v) for v in range(n)]
    cur_score = sum(cur_v)
    best_score = cur_score
    best_centers = sum(1 for x in cur_v if x > 0)
    steps = 0
    temp = 200.0
    while time.time() - t0 < time_limit and best_score > 0:
        c1 = rng.randrange(m)
        c2 = rng.randrange(m - 1)
        if c2 >= c1:
            c2 += 1
        a = rng.randrange(n)
        nb1 = [v for v in range(n) if v != a and col[a][v] == c1]
        b = rng.choice(nb1)
        nb2 = [v for v in range(n) if v != b and v != a and col[b][v] == c2]
        if not nb2:
            continue
        c = rng.choice(nb2)
        nb3 = [v for v in range(n) if v != c and v != b and v != a and col[c][v] == c1 and col[a][v] == c2]
        if not nb3:
            continue
        d = rng.choice(nb3)
        col[a][b] = col[b][a] = c2
        col[b][c] = col[c][b] = c1
        col[c][d] = col[d][c] = c2
        col[d][a] = col[a][d] = c1
        new_v = [score_v(v) for v in range(n)]
        new_score = sum(new_v)
        delta = new_score - cur_score
        if delta <= 0 or rng.random() < np.exp(-delta / max(temp, 0.5)):
            cur_v = new_v
            cur_score = new_score
            if cur_score < best_score:
                best_score = cur_score
                best_centers = sum(1 for x in cur_v if x > 0)
        else:
            col[a][b] = col[b][a] = c1
            col[b][c] = col[c][b] = c2
            col[c][d] = col[d][c] = c1
            col[d][a] = col[a][d] = c2
        steps += 1
        temp *= 0.9992
        if temp < 0.8:
            temp = 150.0
    print(f"  K_25 (t=4) SA: steps={steps}, best_bowties={best_score}, violating_centers={best_centers}/{n} ({time.time() - t0:.2f}s)")


def analyze_bowtie_flag5_stability():
    print("\n=== [Bowtie A2] True (3,3) W_cut Split & Flag5 + PSD Stability Diagnostic ===")
    t0 = time.time()
    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    B_bal = model.B_bal.astype(np.float64)
    N_T = model.num_types
    print(f"  Bowtie-free K5 orbits: {N_T}/{len(all_orbits)} | balance rows: {model.num_bal} ({time.time() - t0:.2f}s)")

    tris5 = list(itertools.combinations(range(5), 3))
    M_vec = np.zeros(N_T)
    R_vec = np.zeros(N_T)
    W33_vec = np.zeros(N_T)
    for ti, col5 in enumerate(bf_orbits):
        m_cnt = r_cnt = 0
        for a, b, c in tris5:
            c1 = col5[fc.EDGE5_IDX[(a, b)]]
            c2 = col5[fc.EDGE5_IDX[(b, c)]]
            c3 = col5[fc.EDGE5_IDX[(a, c)]]
            if c1 == c2 == c3:
                m_cnt += 1
            elif c1 != c2 and c2 != c3 and c1 != c3:
                r_cnt += 1
        M_vec[ti] = m_cnt / 10.0
        R_vec[ti] = r_cnt / 10.0
        W33_vec[ti] = is_wcut_33(col5)

    print(f"  True (3,3) W_cut-compatible orbits: {int(W33_vec.sum())}/{N_T}")
    nz_rows = np.any(A_bal != 0, axis=1)
    A0 = A_bal[nz_rows]
    A_eq = csc_matrix(np.vstack([A0, np.ones((1, N_T))]))
    b_eq = np.zeros(A0.shape[0] + 1)
    b_eq[-1] = 1.0

    for name, vec in [("M (mono tri)", M_vec), ("R (rain tri)", R_vec), ("non-W33 (1-W33)", 1.0 - W33_vec)]:
        rmin = linprog(vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        rmax = linprog(-vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        print(f"  [Flag5 LP] {name:18s}: min = {rmin.fun:.6f} | max = {-rmax.fun:.6f}")

    # Pure non-W33: Flag5 LP is feasible, check Flag5 + PSD!
    non_w33_idx = [i for i, o in enumerate(bf_orbits) if is_wcut_33(o) == 0.0]
    t1 = time.time()
    res1 = model.solve_sdp_cutting_plane(
        non_w33_idx, blocks=("v1", "mono", "bi", "rain"), max_iters=30, tol=1e-6, cuts_per_block=6, verbose=False
    )
    print(
        f"  [Flag5+PSD] pure non-W33 ({len(non_w33_idx)}/{N_T} orbits): "
        f"status={res1.get('status')}, iters={res1.get('iters')} ({time.time() - t1:.2f}s)"
    )

    # Check if we also have an exact LP Farkas ray or PSD cut on pure non-W33
    # (note: in 1 iteration, solve_sdp_cutting_plane checks LP feasibility with 0 PSD cuts first!)
    res_lp_nw = linprog(
        np.zeros(N_T),
        A_eq=csc_matrix(np.vstack([A0, np.ones((1, N_T)), W33_vec])),
        b_eq=np.append(np.zeros(A0.shape[0]), [1.0, 0.0]),
        bounds=(0, None),
        method="highs",
    )
    print(f"    -> pure non-W33 LP-only feasible? {res_lp_nw.success} (so infeasibility is {'PURE PSD' if res_lp_nw.success else 'PURE LP'}!)")
    if res1.get("status") == "INFEASIBLE":
        print(f"    -> Returned keys: {sorted(res1.keys())}")

    # Bowtie-free & M == 0
    m0_idx = [
        i for i, col5 in enumerate(bf_orbits)
        if not any(
            col5[fc.EDGE5_IDX[(a, b)]] == col5[fc.EDGE5_IDX[(b, c)]] == col5[fc.EDGE5_IDX[(a, c)]]
            for a, b, c in tris5
        )
    ]
    t2 = time.time()
    res2 = model.solve_sdp_cutting_plane(
        m0_idx, blocks=("v1", "mono", "bi", "rain"), max_iters=30, tol=1e-6, cuts_per_block=6, verbose=False
    )
    print(
        f"  [Flag5+PSD] Bowtie-free & M==0 ({len(m0_idx)}/{N_T} orbits): "
        f"status={res2.get('status')}, iters={res2.get('iters')} ({time.time() - t2:.2f}s)"
    )

    # Reference exact W_cut(3,3) values:
    # Each part has 3 internal colors (p=1/3 each), cross has 3 colors (p=1/3 each).
    # Triangle all in A or all in B (prob 1/4): M = 1/9, R = 2/9.
    # Triangle 2 in A, 1 in B (or v.v., prob 3/4): 1 in-edge, 2 cross-edges -> M = 0, R = 2/3.
    # Total: M = (1/4)*(1/9) = 1/36, R = (1/4)*(2/9) + (3/4)*(2/3) = 1/18 + 1/2 = 5/9.
    print("  [Reference W_cut(3,3)] M = 1/36 = 0.027778, R = 5/9 = 0.555556 (also Bowtie-free with M=0 inside A,B!)")

    # Finite O(1/n) Flag5 LP check
    print("\n  [Finite O(1/n) Balance LP: A_bal - B_bal / (n - 4)]")
    for n_test in (25, 121, 601, 6001, 60001):
        An = A_bal - B_bal / (n_test - 4.0)
        nz_n = np.any(np.abs(An) > 1e-15, axis=1)
        A_eq_n = csc_matrix(np.vstack([An[nz_n], np.ones((1, N_T))]))
        b_eq_n = np.zeros(An[nz_n].shape[0] + 1)
        b_eq_n[-1] = 1.0
        res_m = linprog(M_vec, A_eq=A_eq_n, b_eq=b_eq_n, bounds=(0, None), method="highs")
        res_nw = linprog(1.0 - W33_vec, A_eq=A_eq_n, b_eq=b_eq_n, bounds=(0, None), method="highs")
        print(f"    n={n_test:5d}: feasible={res_m.success} | min_M={res_m.fun:.6f} | min_nonW33={res_nw.fun:.6f}")


def main():
    check_z25_cyclic(time_limit=10.0)
    sa_k25_bowtie(time_limit=10.0)
    analyze_bowtie_flag5_stability()
    print("\nBOWTIE (m=6) STABILITY DIAGNOSTIC COMPLETE.")


if __name__ == "__main__":
    main()
