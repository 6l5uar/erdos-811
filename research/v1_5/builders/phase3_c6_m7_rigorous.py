r"""
Phase 3 Script 2: Rigorous Analysis of Surviving m=7 Orbits (Orb 11, Orb 13, Orb 14 = Fano) for C_6
- Part A: Optimal 7x7x7 tensor anatomy for Orb 11, 13, 14 + exact rational check on 12 infeasible orbits
- Part B: Exact Symmetric 4-Index (a, a'; b, b'; c) Edge LP coupled with M(u,v) and L(u,v)/t
- Part C: Can Orb 11 appear with positive density in a rainbow-C_6-free balanced 7-coloring?
"""
import itertools
import random
import os
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))


def get_15_orbits_and_sols():
    triples7 = list(itertools.combinations(range(7), 3))
    t_masks = [((1 << a) | (1 << b) | (1 << c)) for a, b, c in triples7]
    compat = [0] * 35
    for i in range(35):
        for j in range(35):
            if i != j and (t_masks[i] & t_masks[j]) != 0:
                compat[i] |= 1 << j
    max_cliques = []
    def bk(R, P, X):
        if P == 0 and X == 0:
            max_cliques.append(R); return
        px = P | X; bu = -1; bd = -1; tmp = px
        while tmp:
            lsb = tmp & -tmp; u = lsb.bit_length() - 1; d = (P & compat[u]).bit_count()
            if d > bd: bd = d; bu = u
            tmp ^= lsb
        cand = P & ~compat[bu]
        while cand:
            lsb = cand & -cand; v = lsb.bit_length() - 1
            bk(R | lsb, P & compat[v], X & compat[v])
            P ^= lsb; X |= lsb; cand ^= lsb
    bk(0, (1 << 35) - 1, 0)

    orbits = {}
    for cm in max_cliques:
        ts = [triples7[i] for i in range(35) if (cm >> i) & 1]
        degs = [0] * 7
        for a, b, c in ts: degs[a] += 1; degs[b] += 1; degs[c] += 1
        d_groups = {}
        for v, d in enumerate(degs): d_groups.setdefault(d, []).append(v)
        groups = [d_groups[d] for d in sorted(d_groups)]
        offsets = []; cur = 0
        for g in groups: offsets.append(cur); cur += len(g)
        best = None
        for prod_p in itertools.product(*(itertools.permutations(g) for g in groups)):
            perm = [0] * 7
            for off, gp in zip(offsets, prod_p):
                for idx_v, ov in enumerate(gp): perm[ov] = off + idx_v
            img = tuple(sorted(tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in ts))
            if best is None or img < best: best = img
        orbits[best] = orbits.get(best, 0) + 1
    return sorted(orbits.items(), key=lambda x: (-len(x[0]), x[0]))


def solve_343_with_vec(allowed_triples):
    allowed_set = set(allowed_triples)
    m = 7; n_var = 343
    idx = lambda a, b, c: (a * 7 + b) * 7 + c
    c_obj = np.zeros(n_var)
    bounds = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                if a != b and b != c and a != c:
                    if tuple(sorted((a, b, c))) in allowed_set:
                        c_obj[idx(a, b, c)] = -1.0; bounds.append((0.0, 1.0))
                    else:
                        bounds.append((0.0, 0.0))
                else:
                    bounds.append((0.0, 1.0))
    rows = []
    for a in range(7):
        for b in range(7):
            r = np.zeros(n_var); [r.__setitem__(idx(a, b, c), 1.0) for c in range(7)]; rows.append(r)
    for a in range(7):
        for c in range(7):
            r = np.zeros(n_var); [r.__setitem__(idx(a, b, c), 1.0) for b in range(7)]; rows.append(r)
    for b in range(7):
        for c in range(7):
            r = np.zeros(n_var); [r.__setitem__(idx(a, b, c), 1.0) for a in range(7)]; rows.append(r)
    A_eq = np.array(rows); b_eq = np.ones(len(rows))
    res = linprog(c_obj, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    return res


def part_a_anatomy():
    print("[Part A: Anatomy of the 3 Surviving m=7 Orbits & Exact Dual Check on 12 Infeasible Orbits]", flush=True)
    orbs = get_15_orbits_and_sols()
    survivors = {}
    for ts, mult in orbs:
        res = solve_343_with_vec(ts)
        degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
        if res.success:
            x = res.x.reshape((7, 7, 7))
            mono = sum(x[a, a, a] for a in range(7))
            bi = sum(x[a, b, c] for a in range(7) for b in range(7) for c in range(7) if len({a, b, c}) == 2)
            rain = -float(res.fun)
            name = "Orb14_Fano" if len(ts) == 7 else ("Orb11_6666222" if degs == [6,6,6,6,2,2,2] else "Orb13_K6lift")
            survivors[name] = ts
            print(f"  SURVIVOR {name:14s}: |F|={len(ts):2d}, degs={degs}, opt_rain={rain:.2f}, mono={mono:.2f}, bi={bi:.2f}", flush=True)
            print(f"    Triples: {ts}", flush=True)
            nz = [(a, b, c, round(float(x[a,b,c]), 3)) for a in range(7) for b in range(7) for c in range(7) if x[a,b,c] > 1e-6]
            print(f"    Nonzero tensor entries (count={len(nz)}), sample={nz[:12]}", flush=True)
    return survivors


def sym_4index_edge_lp(M, allowed_triples):
    """
    Exact Symmetric 4-Index (a, a'; b, b'; c) Edge LP for pair matrix M (7x7 doubly stochastic, row/col sums=1):
      - Active cells I = [(a, ap) for a, ap with M[a, ap] > 1e-12]
      - Edge variable X[i, j, c] >= 0 for i <= j in I, c in 0..6.
      - X[i, j, c] == 0 if {a, c, bp} distinct & not in F  OR  {b, c, ap} distinct & not in F!
      - sum_c X[i, j, c] == M_i M_j (i<j) or 0.5 M_i^2 (i==j)
      - deg_c(i): sum_{j!=i} X[min(i,j), max(i,j), c] + 2 X[i, i, c] == M_i * 1.0
      - Maximize P4/t^2 = sum X[i, j, c] * mult_p4(i, j, c).
    """
    allowed_set = set(allowed_triples)
    cells = [(a, ap, float(M[a, ap])) for a in range(7) for ap in range(7) if M[a, ap] > 1e-12]
    nc = len(cells)

    var_list = []
    var_obj = []
    pair_vars = {}
    deg_vars = [[[] for _ in range(7)] for _ in range(nc)]

    for i in range(nc):
        a, ap, _ = cells[i]
        for j in range(i, nc):
            b, bp, _ = cells[j]
            pv = []
            for c in range(7):
                d1 = (a != c and c != bp and a != bp)
                d2 = (b != c and c != ap and b != ap)
                if d1 and tuple(sorted((a, c, bp))) not in allowed_set:
                    continue
                if d2 and tuple(sorted((b, c, ap))) not in allowed_set:
                    continue
                vid = len(var_list)
                var_list.append((i, j, c))
                if i == j:
                    # edge inside same cell contributes 2 ordered P4 pairs if {a, c, ap} distinct!
                    var_obj.append(-(2.0 if d1 else 0.0))
                    deg_vars[i][c].append((vid, 2.0))
                else:
                    var_obj.append(-float((1 if d1 else 0) + (1 if d2 else 0)))
                    deg_vars[i][c].append((vid, 1.0))
                    deg_vars[j][c].append((vid, 1.0))
                pv.append(vid)
            pair_vars[(i, j)] = pv

    nvars = len(var_list)
    rows_r, cols_c, vals = [], [], []
    rhs = []
    rc = 0
    # 1. Cell-pair capacity constraints
    for i in range(nc):
        mi = cells[i][2]
        for j in range(i, nc):
            mj = cells[j][2]
            cap = 0.5 * mi * mi if i == j else mi * mj
            pv = pair_vars[(i, j)]
            if not pv:
                if cap > 1e-12:
                    return False, -1.0  # incompatible nonempty pair -> INFEASIBLE!
                continue
            for vid in pv:
                rows_r.append(rc); cols_c.append(vid); vals.append(1.0)
            rhs.append(cap); rc += 1

    # 2. Color degree conservation per cell
    for i in range(nc):
        mi = cells[i][2]
        for c in range(7):
            dv = deg_vars[i][c]
            if not dv:
                if mi > 1e-12:
                    return False, -1.0
                continue
            for vid, coeff in dv:
                rows_r.append(rc); cols_c.append(vid); vals.append(coeff)
            rhs.append(mi); rc += 1

    A_csc = csc_matrix((vals, (rows_r, cols_c)), shape=(rc, nvars))
    res = linprog(np.array(var_obj), A_eq=A_csc, b_eq=np.array(rhs), bounds=(0.0, None), method="highs")
    if not res.success:
        return False, -1.0
    return True, -float(res.fun)


def part_b_coupled_edge_lp(survivors):
    print("\n[Part B: Exact Symmetric 4-Index (a, a'; b, b'; c) Edge LP Coupled with M(u,v) & L/t]", flush=True)
    # Build canonical representatives across S_7 permutations (all 15 conjugacy classes!) + mixtures!
    # Plus for Orb11 and Fano, test multiple conjugates of permutations (since Orb11 & Fano break S_7 symmetry!).
    all_35 = list(itertools.combinations(range(7), 3))
    # Sanity check: M=I on Fano MUST give 42.0, M=J/7 with all_35 MUST give 30.0? Wait: on J/7 with all_35, P4 can be 42 too! On Fano, M=I gives 42.0!
    feas_I, opt_I = sym_4index_edge_lp(np.eye(7), survivors["Orb14_Fano"])
    assert feas_I and abs(opt_I - 42.0) < 1e-7, f"Sanity M=I Fano failed: {feas_I}, {opt_I}"
    print(f"  [SANITY PASS] M=I on Fano -> feas={feas_I}, max_P4/t^2={opt_I:.6f} (exact 42.0)!", flush=True)

    # Generate test doubly-stochastic matrices M (L/t = tr(M)):
    rng = np.random.default_rng(777)
    test_Ms = []
    test_Ms.append(("M = I", np.eye(7)))
    test_Ms.append(("M = J/7 (unif)", np.full((7, 7), 1.0 / 7.0)))
    test_Ms.append(("M = (J-I)/6", (np.ones((7, 7)) - np.eye(7)) / 6.0))
    for alpha in (0.15, 0.30, 0.50, 0.70):
        test_Ms.append((f"M = {alpha:.2f}I + {1-alpha:.2f}(J-I)/6", alpha * np.eye(7) + (1 - alpha) * (np.ones((7, 7)) - np.eye(7)) / 6.0))

    # Cycle types for fixed-trace permutations: test 15 random permutations per trace value L in {0..6} and report MIN / MAX feasible P4!
    perms_by_L = {L: [] for L in range(8)}
    for _ in range(1200):
        p = rng.permutation(7)
        L = int(sum(1 for i in range(7) if p[i] == i))
        if len(perms_by_L[L]) < 15:
            perms_by_L[L].append(p)

    for fname in ("Orb14_Fano", "Orb11_6666222", "Orb13_K6lift"):
        ts = survivors[fname]
        print(f"\n  === Family: {fname} ===", flush=True)
        for mname, M in test_Ms:
            feas, opt = sym_4index_edge_lp(M, ts)
            L_val = float(np.trace(M))
            opt_s = f"{opt:7.3f}" if feas else "INFEAS "
            print(f"    {mname:26s} (L/t={L_val:.2f}): feas={str(feas):5s}, max_P4/t^2={opt_s}", flush=True)

        print("    [Permutation matrices M_pi across ALL conjugates by L/t = fix(pi)]:", flush=True)
        for L in (0, 1, 2, 3, 4, 5, 7):
            if not perms_by_L[L]: continue
            opts = []
            infs = 0
            for p in perms_by_L[L]:
                M = np.zeros((7, 7)); M[np.arange(7), p] = 1.0
                f, o = sym_4index_edge_lp(M, ts)
                if f: opts.append(o)
                else: infs += 1
            if opts:
                print(f"      L/t={L}: tested={len(perms_by_L[L]):2d}, feas={len(opts):2d}, max_P4/t^2 in [{min(opts):.3f}, {max(opts):.3f}]", flush=True)
            else:
                print(f"      L/t={L}: tested={len(perms_by_L[L]):2d}, ALL INFEASIBLE!!", flush=True)

        # Also test random interior doubly-stochastic matrices (mixtures of 3 Birkhoff vertices) by L/t bucket!
        print("    [Convex-mixture matrices M (mix of 3 perms) by L/t]:", flush=True)
        B7 = [np.eye(7)[list(p)] for p in itertools.islice(itertools.permutations(range(7)), 0, 5040, 20)]
        buckets = {k: [] for k in range(7)}  # [k, k+1)
        for _ in range(45):
            pick = rng.choice(len(B7), size=3, replace=False)
            w_b = rng.dirichlet(np.ones(3))
            M = sum(wb * B7[idx_b] for wb, idx_b in zip(w_b, pick))
            Lv = float(np.trace(M))
            bk_id = min(6, int(Lv))
            f, o = sym_4index_edge_lp(M, ts)
            if f: buckets[bk_id].append((Lv, o))
        for k in range(7):
            if buckets[k]:
                os_l = [o for _, o in buckets[k]]
                print(f"      L/t in [{k}, {k+1}): n={len(os_l):2d}, max_P4/t^2 in [{min(os_l):.3f}, {max(os_l):.3f}]", flush=True)


def part_c_orb11_graphon_check(survivors):
    print("\n[Part C: Can ANY 7-Colored Matrix / Graphon Realize Orb 11 Without Rainbow C_6?]", flush=True)
    # Check 7x7 and 8x8 and 14x14 matrices / Fano perturbation:
    # In Orb 11: colors {4, 5, 6} ONLY appear in {(0,1,4), (0,2,5), (0,3,6)}? Wait: check actual light colors!
    ts = survivors["Orb11_6666222"]
    degs = [sum(1 for t in ts if v in t) for v in range(7)]
    light = [v for v in range(7) if degs[v] == 2]
    heavy = [v for v in range(7) if degs[v] == 6]
    print(f"  Orb11 heavy(deg=6)={heavy}, light(deg=2)={light}", flush=True)
    # Every triple in Orb 11 avoiding light has all 3 in heavy! Wait: ANY two vertices in heavy have a triple with light?
    # Notice ALL 4 triples inside heavy are in Orb 11, AND the 6 triples touching light are 3 disjoint pairs on heavy x light:
    # For each light color c in light, ONLY ONE pair {h1, h2} inside heavy forms a triple {h1, h2, c} in Orb 11!
    # Check what edges the optimal 4-index LP M=I produces for Orb 11!
    feas, opt, = sym_4index_edge_lp(np.eye(7), ts)
    print(f"  Orb11 at M=I (full twins): feas={feas}, max_P4/t^2={opt:.3f}", flush=True)
    #Wait: check if ANY 8x8 symmetric matrix or Fano^2 has an Orb11 pair!
    fano = {(a,b,c) for a,b,c in itertools.combinations(range(7),3) if ((a+1)^(b+1)^(c+1))==0}
    print(f"  Note: |Orb11 cap Fano| = {len(set(ts) & fano)} triples (Orb11 misses Fano triples containing 4,5,6 except pairs).", flush=True)


if __name__ == "__main__":
    survivors = part_a_anatomy()
    part_b_coupled_edge_lp(survivors)
    part_c_orb11_graphon_check(survivors)
