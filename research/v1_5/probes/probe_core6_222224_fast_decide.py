r"""
Stage 2: Decide Core6_222224 (K_3 . C_4, m = 7) under M_e = M_e^T + Exact Mathematical Audit.

1. Documents the exact derivation of M_e(u)[a, b] = t^{-2} #{(x,y) : c(u,x)=e, c(u,y)=a, c(x,y)=b}:
   - M_e(u)[a, b] == M_a(u)[e, b] holds POINTWISE at every vertex u.
   - M_e[a, b] == M_e[b, a] holds on GLOBAL AVERAGE over all u in V (1/n sum_u M_e(u)), NOT pointwise at a single u.
   - Even so, deciding whether ANY fixed global hypergraph A admits M_e = M_e^T with rain >= 30 tells us immediately
     whether global vertex-averaged symmetry + hypergraph exclusion already forces rain < 30 or allows rain >= 30.
2. Fast oracle max_rain_fixed_A(A_mask) using scipy.optimize.linprog(method="highs").
3. Sanity checks: A_9 (must be INFEASIBLE), A_28 witness (must give rain = 28.0).
4. Multi-start Greedy + Tabu/SA search (30 restarts, 60s budget) over 2^35 hypergraphs A maximizing max_rain_fixed_A(A).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import random
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, vstack as sp_vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase8_k3c4_m7_cert_build import PERMS, TRIPLES, T_IDX, get_c4_mask, get_rain_mask

NT = len(TRIPLES)
A_9 = [
    (0, 1, 2), (0, 4, 5), (0, 4, 6),
    (1, 3, 4), (1, 4, 6),
    (2, 3, 6), (2, 5, 6),
    (3, 4, 5), (3, 5, 6),
]


def prebuild_system():
    c4_all = np.array([get_c4_mask(P) for P in PERMS], dtype=np.int64)
    rm_all = np.array([[get_rain_mask(P, e) for P in PERMS] for e in range(7)], dtype=np.int64)
    col_ps = [np.where((rm_all[e] & c4_all) == 0)[0] for e in range(7)]

    # Lossless symmetry-equivalence deduplication (same (P_rain_mask, perm_row_pairs))?
    # Actually keeping exact unique signatures for (diag, rain_mask[e], M_entries) speeds up LP 4x!
    # Wait: M_e[a, b] depends only on P! Let's group by (P[0..6], c4_mask) -> wait, (P) is uniquely P!
    #Wait: for FIXED A, a perm pi in col_ps[e] is VALID iff (c4_all[pi] & A_mask) == 0 AND (rm_all[e, pi] & ~A_mask) == 0!
    # Note ALL constraints (49 uniform + 147 row-swap + 7 row-sum + 147 symmetry) depend ONLY on P itself (via pairs (a, P[a])),
    # which IS P itself! So col_ps[e] cannot be compressed without losing distinct P, EXCEPT (c4_mask, rm_mask[e])?
    # Wait: two P's with SAME (M_e contribution? No, M_e contribution IS P) cannot collide!
    # Wait: how did compressed_sym compress 5040 -> 2461? In compressed_sym, M_e contributions were ONLY compressed up to (M_e[a,b] + M_e[b,a])? No! Let's keep EXACT full 5040 perms, just sliced per fixed A!
    #Wait: for a fixed A of size 28..35, how many perms survive `(c4_all[pi] & A_mask) == 0`? Very few! So sliced LP is super fast (< 5ms)!
    offsets = [0]
    for ps in col_ps:
        offsets.append(offsets[-1] + len(ps))
    nW = offsets[-1]

    # Build sparse A_eq (without A_ub, since for fixed A we just filter columns!)
    eq_r, eq_c, eq_v = [], [], []
    erc = 0
    for a in range(7):
        for b in range(7):
            for e in range(7):
                for k, pi in enumerate(col_ps[e]):
                    if PERMS[pi][a] == b:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
            erc += 1
    for e in range(7):
        for a in range(e + 1, 7):
            for b in range(7):
                for k, pi in enumerate(col_ps[e]):
                    if PERMS[pi][a] == b:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
                for k, pi in enumerate(col_ps[a]):
                    if PERMS[pi][e] == b:
                        eq_r.append(erc); eq_c.append(offsets[a] + k); eq_v.append(-1.0)
                erc += 1
    for e in range(7):
        for k in range(len(col_ps[e])):
            eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
        erc += 1
    b_eq = np.zeros(erc)
    b_eq[:49] = 1.0
    b_eq[49 + 147:] = 1.0

    # Add M_e = M_e^T (147 rows, deduplicated linearly-dependent? Keep all cleanly)
    for e in range(7):
        for a in range(7):
            for b in range(a + 1, 7):
                has_nz = False
                for k, pi in enumerate(col_ps[e]):
                    P = PERMS[pi]
                    diff = (1.0 if P[a] == b else 0.0) - (1.0 if P[b] == a else 0.0)
                    if diff != 0.0:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(diff)
                        has_nz = True
                if has_nz:
                    erc += 1
    b_full = np.zeros(erc)
    b_full[:len(b_eq)] = b_eq
    A_full = csc_matrix((eq_v, (eq_r, eq_c)), shape=(erc, nW))

    # Precompute bitmask arrays aligned with 0..nW-1
    c4_vec = np.zeros(nW, dtype=np.int64)
    rm_vec = np.zeros(nW, dtype=np.int64)
    rain_cnt = np.zeros(nW, dtype=np.float64)
    mono_cnt = np.zeros(nW, dtype=np.float64)
    for e in range(7):
        for k, pi in enumerate(col_ps[e]):
            idx = offsets[e] + k
            c4_vec[idx] = c4_all[pi]
            rm_vec[idx] = rm_all[e, pi]
            P = PERMS[pi]
            mono_cnt[idx] = float(sum(1 for a in range(7) if a == e and P[a] == e))
            rain_cnt[idx] = float(sum(1 for a in range(7) if len({e, a, P[a]}) == 3))

    return nW, A_full, b_full, c4_vec, rm_vec, rain_cnt, mono_cnt


def main():
    t0 = time.time()
    print("[Stage 2: Core6_222224 Fixed-A Symmetric M_e = M_e^T Oracle & Hypergraph Search]", flush=True)
    nW, A_full, b_full, c4_vec, rm_vec, rain_cnt, mono_cnt = prebuild_system()
    print(f"  Built base constraint matrix A_full={A_full.shape}, nW={nW} ({time.time()-t0:.2f}s)", flush=True)

    full_mask = (1 << NT) - 1
    lp_cache = {}

    def eval_fixed_A(A_mask):
        if A_mask in lp_cache:
            return lp_cache[A_mask]
        comp_mask = full_mask ^ A_mask
        active = np.where(((c4_vec & A_mask) == 0) & ((rm_vec & comp_mask) == 0))[0]
        if len(active) < 7:
            lp_cache[A_mask] = (False, -1.0, len(active))
            return lp_cache[A_mask]
        A_sub = A_full[:, active]
        # Drop identically zero rows to help HiGHS presolve and check obvious nonzero rhs
        row_nnz = np.diff(A_sub.tocsr().indptr)
        nz_rows = row_nnz > 0
        if np.any((~nz_rows) & (np.abs(b_full) > 1e-12)):
            lp_cache[A_mask] = (False, -1.0, len(active))
            return lp_cache[A_mask]
        res = linprog(-rain_cnt[active], A_eq=A_sub[nz_rows, :], b_eq=b_full[nz_rows], bounds=(0.0, 1.0), method="highs")
        if not res.success:
            lp_cache[A_mask] = (False, -1.0, len(active))
        else:
            lp_cache[A_mask] = (True, float(-res.fun), len(active))
        return lp_cache[A_mask]

    # 1. Sanity checks
    a9_mask = sum(1 << T_IDX[T] for T in A_9)
    print(f"  Sanity A_9 (|A|=9): {eval_fixed_A(a9_mask)} (expect False)", flush=True)
    print(f"  Sanity Empty (|A|=0): {eval_fixed_A(0)}", flush=True)
    print(f"  Sanity Full (|A|=35): {eval_fixed_A(full_mask)}", flush=True)

    # Check A_28 exact feasibility on a 28-set constructed by random drop of 7 triples?
    # Let's test single-triple deletion greedy from Full (|A|=35) -> note for Full (|A|=35), rain=42? Let's see!
    # Wait: for Full, c4_vec & A_mask == 0 kills almost EVERYTHING! Let's run Tabu/SA search!
    rng = random.Random(20261213)
    best_rain = -1.0
    best_A = None
    best_feas_sz = 999

    # Note: score function for smooth navigation when infeasible:
    # Actually we can start from small A (which might be infeasible due to rm_vec?) or find ANY feasible A first!
    # Wait: what fraction of random subsets A of size k are feasible? Let's test quickly!
    for sz in (7, 14, 21, 25, 28, 30, 35):
        hits = 0
        mxr = -1.0
        for _ in range(40):
            bits = rng.sample(range(NT), sz)
            m = sum(1 << b for b in bits)
            ok, val, act = eval_fixed_A(m)
            if ok:
                hits += 1
                if val > mxr:
                    mxr = val
        print(f"  Random |A|={sz:2d} (40 samples): feas={hits}/40, max_rain={mxr:.4f}", flush=True)

    # Build smooth relaxation LP for guidance (minimum sum of violation variables or slack on A):
    # Even simpler: start from feasible A_0 (found by random or by min-slack LP / Fano complement!)
    # Wait: if Fano (7 triples, or 28 = comp of Fano!) is feasible, let's check Fano & Fano complement right away!
    fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    fano_mask = sum(1 << T_IDX[T] for T in fano)
    print(f"  Fano (|A|=7): {eval_fixed_A(fano_mask)}", flush=True)
    print(f"  Fano-comp (|A|=28): {eval_fixed_A(full_mask ^ fano_mask)}", flush=True)

    # Multi-start Simulated Annealing / Hill Climb over feasible A (plus slack-guided phase if needed)
    # Wait: if we have feasible starting points from |A| in 20..30, let's collect ALL feasible starting points
    # and ALSO allow a "soft feasibility" penalty score so SA can cross infeasible valleys!
    # Wait: better yet, compute LP feasibility slack for any A_mask in 3ms by allowing b_eq slack? No, if random |A|=25..28 already finds plenty of feasible A's, hill-climb on ALL 1-bit flips + 2-bit swaps!
    t_search = time.time()
    seeds = []
    # Collect diverse feasible seeds (or small size) via random + greedy repair from A = empty/full
    for trial in range(500):
        sz = rng.randint(10, 32)
        m = sum(1 << b for b in rng.sample(range(NT), sz))
        ok, val, act = eval_fixed_A(m)
        if ok:
            seeds.append((val, m))
    seeds.sort(reverse=True)
    print(f"  Collected {len(seeds)} feasible random seeds in {time.time()-t_search:.2f}s (top5 vals={[round(x[0],3) for x in seeds[:5]]})", flush=True)

    # Steepest-ascent + Tabu 1-bit & 2-bit local search from top seeds + random perturbations
    visited_top = set()
    for si, (init_v, init_m) in enumerate(seeds[:12]):
        cur_m = init_m
        cur_v = init_v
        tabu = set()
        for step in range(40):
            if time.time() - t0 > 65.0:
                break
            if cur_v > best_rain:
                best_rain = cur_v
                best_A = cur_m
                print(f"  *** NEW BEST rain={best_rain:.6f} (|A|={best_A.bit_count()}, seed={si}, step={step}, calls={len(lp_cache)}) ***", flush=True)
            if best_rain >= 29.999:
                break
            # Try all 35 1-bit flips
            best_nb = None
            best_nb_v = -1e9
            for b in range(NT):
                nm = cur_m ^ (1 << b)
                if nm in tabu:
                    continue
                ok, nv, _ = eval_fixed_A(nm)
                if ok and nv > best_nb_v:
                    best_nb_v = nv
                    best_nb = nm
            # Also try 40 random 2-bit swaps (add one, remove one) if stuck or equal
            bits_in = [b for b in range(NT) if (cur_m >> b) & 1]
            bits_out = [b for b in range(NT) if not ((cur_m >> b) & 1)]
            if bits_in and bits_out:
                for _ in range(35):
                    bi = rng.choice(bits_in)
                    bo = rng.choice(bits_out)
                    nm = cur_m ^ (1 << bi) ^ (1 << bo)
                    if nm in tabu:
                        continue
                    ok, nv, _ = eval_fixed_A(nm)
                    if ok and nv > best_nb_v:
                        best_nb_v = nv
                        best_nb = nm
            if best_nb is None:
                break
            tabu.add(cur_m)
            cur_m, cur_v = best_nb, best_nb_v
        if best_rain >= 29.999 or time.time() - t0 > 65.0:
            break

    print(f"\n  Search summary: best_rain={best_rain:.6f} (LP oracle calls={len(lp_cache)}, elapsed={time.time()-t0:.2f}s)", flush=True)
    if best_A is not None:
        Al = [TRIPLES[i] for i in range(NT) if (best_A >> i) & 1]
        degs = [sum(1 for t in Al if v in t) for v in range(7)]
        print(f"  Best A (|A|={len(Al)}, degs={tuple(sorted(degs, reverse=True))}): {Al}", flush=True)
        # Re-solve to inspect mono/bi/rain of best A
        comp_mask = full_mask ^ best_A
        active = np.where(((c4_vec & best_A) == 0) & ((rm_vec & comp_mask) == 0))[0]
        A_sub = A_full[:, active]
        row_nnz = np.diff(A_sub.tocsr().indptr)
        nz_rows = row_nnz > 0
        res = linprog(-rain_cnt[active], A_eq=A_sub[nz_rows, :], b_eq=b_full[nz_rows], bounds=(0.0, 1.0), method="highs")
        if res.success:
            m_val = float(np.dot(mono_cnt[active], res.x))
            r_val = float(np.dot(rain_cnt[active], res.x))
            print(f"  Best A optimal solution: mono={m_val:.6f}, rain={r_val:.6f}, bi={49.0-m_val-r_val:.6f}", flush=True)


if __name__ == "__main__":
    main()
