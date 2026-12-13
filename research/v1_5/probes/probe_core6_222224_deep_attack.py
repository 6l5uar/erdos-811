r"""
Stage 1C: Deep Dissection of Core6_222224 (K_3 . C_4, m = 7): Root LPs, A_9 Incumbent Symmetry,
Global Vertex-Averaged M_e = M_e^T Constraint, & Finite Counterexample Search on K_15, K_22, K_29.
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
from scipy.sparse import csc_matrix, vstack as sp_vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase8_k3c4_m7_cert_build import PERMS, TRIPLES, T_IDX, get_c4_mask, get_rain_mask


A_9 = [
    (0, 1, 2), (0, 4, 5), (0, 4, 6),
    (1, 3, 4), (1, 4, 6),
    (2, 3, 6), (2, 5, 6),
    (3, 4, 5), (3, 5, 6),
]


def build_core6_222224_lp():
    nP = len(PERMS)
    NT = len(TRIPLES)
    c4_all = np.array([get_c4_mask(P) for P in PERMS], dtype=np.int64)
    rm_all = np.array([[get_rain_mask(P, e) for P in PERMS] for e in range(7)], dtype=np.int64)
    col_ps = [np.where((rm_all[e] & c4_all) == 0)[0] for e in range(7)]

    offsets = [0]
    for ps in col_ps:
        offsets.append(offsets[-1] + len(ps))
    nW = offsets[-1]
    nVars = nW + NT

    eq_r, eq_c, eq_v = [], [], []
    erc = 0
    # 1. 49 uniform equations
    for a in range(7):
        for b in range(7):
            for e in range(7):
                for k, pi in enumerate(col_ps[e]):
                    if PERMS[pi][a] == b:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
            erc += 1

    # 2. 147 row-swap symmetry equations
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

    # 3. 7 row-sum equations sum_P w_{e,P} == 1
    for e in range(7):
        for k in range(len(col_ps[e])):
            eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
        erc += 1

    b_eq = np.zeros(erc)
    b_eq[:49] = 1.0
    b_eq[49 + 147 :] = 1.0
    A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(erc, nVars))

    # Symmetry constraints M_e[a, b] == M_e[b, a] (averaged over all vertices u): 7 * 21 = 147 rows
    sym_r, sym_c, sym_v = [], [], []
    src = 0
    for e in range(7):
        for a in range(7):
            for b in range(a + 1, 7):
                has_nz = False
                for k, pi in enumerate(col_ps[e]):
                    P = PERMS[pi]
                    diff = (1.0 if P[a] == b else 0.0) - (1.0 if P[b] == a else 0.0)
                    if diff != 0.0:
                        sym_r.append(src); sym_c.append(offsets[e] + k); sym_v.append(diff)
                        has_nz = True
                if has_nz:
                    src += 1
    A_sym = csc_matrix((sym_v, (sym_r, sym_c)), shape=(src, nVars))

    # Hypergraph coupling
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    urc = 0
    for ti, T in enumerate(TRIPLES):
        xv = nW + ti
        for e in T:
            hit = [k for k, pi in enumerate(col_ps[e]) if (rm_all[e, pi] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xv); ub_v.append(-1.0)
                ub_b.append(0.0); urc += 1
        for e in range(7):
            hit = [k for k, pi in enumerate(col_ps[e]) if (c4_all[pi] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xv); ub_v.append(1.0)
                ub_b.append(1.0); urc += 1
    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(urc, nVars))
    b_ub = np.array(ub_b)

    c_mono = np.zeros(nVars)
    c_rain = np.zeros(nVars)
    for e in range(7):
        for k, pi in enumerate(col_ps[e]):
            P = PERMS[pi]
            mc = sum(1 for a in range(7) if e == a and P[a] == e)
            rc = sum(1 for a in range(7) if len({e, a, P[a]}) == 3)
            c_mono[offsets[e] + k] = float(mc)
            c_rain[offsets[e] + k] = float(rc)

    return col_ps, offsets, nW, NT, nVars, A_eq, b_eq, A_sym, A_ub, b_ub, c_mono, c_rain


def part_a_b_lp_and_symmetry():
    print("[Part A/B: Root LP & A_9 Dissection with Global M_e = M_e^T Symmetry]", flush=True)
    col_ps, offsets, nW, NT, nVars, A_eq, b_eq, A_sym, A_ub, b_ub, c_mono, c_rain = build_core6_222224_lp()
    A_eq_sym = sp_vstack([A_eq, A_sym], format="csc")
    b_eq_sym = np.concatenate([b_eq, np.zeros(A_sym.shape[0])])

    bounds_root = [(0.0, 1.0)] * nVars
    for label, Aeq, beq in [("Unsymmetric M_e", A_eq, b_eq), ("Symmetric M_e = M_e^T", A_eq_sym, b_eq_sym)]:
        r_mmin = linprog(c_mono, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_root, method="highs")
        r_mmax = linprog(-c_mono, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_root, method="highs")
        r_rmin = linprog(c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_root, method="highs")
        r_rmax = linprog(-c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_root, method="highs")
        print(
            f"  Root LP ({label}): feas={r_mmin.success}, "
            f"mono in [{r_mmin.fun:.4f}, {-r_mmax.fun:.4f}], "
            f"rain in [{r_rmin.fun:.4f}, {-r_rmax.fun:.4f}]",
            flush=True,
        )

    # Dissect A_9 specifically
    a9_set = {T_IDX[T] for T in A_9}
    bounds_a9 = [(0.0, 1.0)] * nW + [(1.0, 1.0) if ti in a9_set else (0.0, 0.0) for ti in range(NT)]
    for label, Aeq, beq in [("Unsymmetric M_e", A_eq, b_eq), ("Symmetric M_e = M_e^T", A_eq_sym, b_eq_sym)]:
        r_mmax = linprog(-c_mono, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_a9, method="highs")
        r_rmax = linprog(-c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_a9, method="highs")
        r_rmin = linprog(c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=Aeq, b_eq=beq, bounds=bounds_a9, method="highs")
        print(
            f"  Fixed A_9 ({label}): feas={r_rmax.success}, "
            f"max_mono={-r_mmax.fun if r_mmax.success else None}, "
            f"rain in [{r_rmin.fun if r_rmin.success else None}, {-r_rmax.fun if r_rmax.success else None}]",
            flush=True,
        )

    # Print exact M_e matrices and permutation support of A_9 max_rain (unsymmetric vs symmetric)
    r_show = linprog(-c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds_a9, method="highs")
    if r_show.success:
        M_mats = np.zeros((7, 7, 7))
        for e in range(7):
            nz = []
            for k, pi in enumerate(col_ps[e]):
                wk = float(r_show.x[offsets[e] + k])
                if wk > 1e-6:
                    nz.append((PERMS[pi], round(wk, 4)))
                    P = PERMS[pi]
                    for a in range(7):
                        M_mats[e, a, P[a]] += wk
            if e < 3:
                print(f"    A_9 max_rain e={e} support ({len(nz)} perms): {nz[:6]}", flush=True)
        # Check asymmetry of M_e[a,b] - M_e[b,a]
        max_asym = max(abs(M_mats[e, a, b] - M_mats[e, b, a]) for e in range(7) for a in range(7) for b in range(7))
        print(f"    A_9 unsym max_rain={-r_show.fun:.4f}, max |M_e[a,b]-M_e[b,a]| = {max_asym:.4f}", flush=True)

    # Also test MILP with M_e = M_e^T and rain >= 30 (and x_0 = 1)!
    integrality = np.zeros(nVars, dtype=int)
    integrality[nW:] = 1
    lb = np.zeros(nVars); lb[nW + 0] = 1.0
    ub = np.ones(nVars)

    A_sym_full = sp_vstack([A_eq_sym, A_ub], format="csc")
    lb_sym_full = np.concatenate([b_eq_sym, np.full(len(b_ub), -np.inf)])
    ub_sym_full = np.concatenate([b_eq_sym, b_ub])

    # Add rain >= 30 constraint row
    A_rain30 = sp_vstack([A_sym_full, csc_matrix(c_rain.reshape(1, -1))], format="csc")
    lb_rain30 = np.concatenate([lb_sym_full, [30.0]])
    ub_rain30 = np.concatenate([ub_sym_full, [np.inf]])

    # Test root LP with M_e = M_e^T + rain >= 30 + x_0 = 1
    r_lp30 = linprog(np.zeros(nVars), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_sym, b_eq=b_eq_sym, bounds=list(zip(lb, ub)), method="highs")
    r_milp_sym = milp(
        c=np.zeros(nVars), integrality=integrality, bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_sym_full, lb_sym_full, ub_sym_full),
        options={"time_limit": 15.0},
    )
    print(f"  MILP (M_e=M_e^T, x_0=1) feas: status={r_milp_sym.status}, msg={r_milp_sym.message}", flush=True)

    r_milp_r30 = milp(
        c=np.zeros(nVars), integrality=integrality, bounds=Bounds(lb, ub),
        constraints=LinearConstraint(A_rain30, lb_rain30, ub_rain30),
        options={"time_limit": 20.0},
    )
    if r_milp_r30.x is not None:
        xb = np.round(r_milp_r30.x[nW:]).astype(int)
        Al = [TRIPLES[ti] for ti in range(NT) if xb[ti]]
        print(f"  MILP (M_e=M_e^T, rain>=30, x_0=1) FEASIBLE: |A|={len(Al)}, A={Al[:8]}...", flush=True)
    else:
        print(f"  MILP (M_e=M_e^T, rain>=30, x_0=1): status={r_milp_r30.status} ({r_milp_r30.message})", flush=True)


def fast_count_core6_222224(adj_pair_bits, col, n):
    """Count (x,y,z) triangles with pairs to (a,b,c) forming Core6_222224 (K_3 . C_4)."""
    # K_3 = (x,y,z) all distinct colors c1,c2,c3; C_4 = (x - w1 - w2 - w3 - x)? No, K_3 . C_4 joins K_3=(x,y,z) and C_4=(x,a,b,c) sharing 1 vertex x!
    # Wait: degrees of Core6_222224 are (4,2,2,2,2,2): vertex x has degree 4 (two in K_3=(x,y,z), two in C_4=(x,a,b,c)).
    # 7 edges total! Colors must all be distinct!
    pass


def count_rainbow_k3dotc4(col, n):
    """Exact count of rainbow K_3 . C_4 in an m=7 coloring of K_n using bitmask 2-paths."""
    # Precompute for each vertex x and ordered pair (u, v) Wait: faster:
    # For each center x: find rainbow triangles (x, y, z) and rainbow 4-cycles (x, a, b, c).
    # Actually 2-edge rainbow paths from x: path2[x][b] stores list of (mask3_minus, mid_a) or bitmasks of (c(x,a), c(a,b))!
    # Wait: for n <= 29, 7 * 7 * 7 is tiny, let's build mask_c4[x] bitmask of 7-bit color sets of 4-cycles at x (up to multiplicity),
    # or just list all (c_mask_3, y, z) and (c_mask_4, a, b, c) disjoint!
    total = 0
    for x in range(n):
        # 2-paths x -> a -> b with distinct colors and b != x
        p2 = [[] for _ in range(n)]
        row_x = col[x]
        for a in range(n):
            if a == x:
                continue
            ca = row_x[a]
            row_a = col[a]
            for b in range(n):
                if b == x or b == a:
                    continue
                cb = row_a[b]
                if cb != ca:
                    p2[b].append((a, (1 << ca) | (1 << cb)))
        # Rainbow K_3 at x: {(1<<c1)|(1<<c2)|(1<<c3), y, z}
        tris = []
        for y in range(n):
            if y == x:
                continue
            cxy = row_x[y]
            for z in range(y + 1, n):
                if z == x:
                    continue
                cxz = row_x[z]
                cyz = col[y][z]
                if cxy != cxz and cxy != cyz and cxz != cyz:
                    tris.append(((1 << cxy) | (1 << cxz) | (1 << cyz), y, z))
        if not tris:
            continue
        # Rainbow C_4 at x: join p2[b] pairs (a1, m1) and (a2, m2) with a1 < a2 and disjoint color masks!
        c4s = []
        for b in range(n):
            if b == x or len(p2[b]) < 2:
                continue
            lst = p2[b]
            for i in range(len(lst)):
                a1, m1 = lst[i]
                for j in range(i + 1, len(lst)):
                    a2, m2 = lst[j]
                    if a1 != a2 and (m1 & m2) == 0:
                        c4s.append((m1 | m2, a1, b, a2))
        if not c4s:
            continue
        # Count disjoint pairs using complement color masks (only 35 possible 3-subsets)!
        tri_by_mask = {}
        for tm, y, z in tris:
            tri_by_mask.setdefault(tm, []).append((y, z))
        for cm, a1, b, a2 in c4s:
            comp = 127 ^ cm
            for y, z in tri_by_mask.get(comp, ()):
                if y not in (a1, b, a2) and z not in (a1, b, a2):
                    total += 1
    return total


def part_c_finite_search():
    print("\n[Part C: Finite Rainbow K_3 . C_4 Check (K_8 F_2^3, Cyclic K_15/K_29, Kempe SA)]", flush=True)
    # 1. K_8 F_2^3
    col8 = [[0] * 8 for _ in range(8)]
    for u in range(8):
        for v in range(u + 1, 8):
            col8[u][v] = col8[v][u] = (u ^ v) - 1
    print(f"  K_8 (F_2^3): rainbow K_3.C_4 count = {count_rainbow_k3dotc4(col8, 8)}", flush=True)

    # 2. Cyclic K_15 and K_29 balanced 7-colorings
    rng = np.random.default_rng(42)
    for n, trials in [(15, 250), (29, 80)]:
        half = (n - 1) // 2
        best = 10 ** 9
        for _ in range(trials):
            diffs = np.repeat(np.arange(7), half // 7)
            rng.shuffle(diffs)
            col = [[0] * n for _ in range(n)]
            for u in range(n):
                for d in range(1, half + 1):
                    v = (u + d) % n
                    c = int(diffs[d - 1])
                    col[u][v] = col[v][u] = c
            cnt = count_rainbow_k3dotc4(col, n)
            if cnt < best:
                best = cnt
            if best == 0:
                print(f"  FOUND ZERO K_3.C_4 CYCLIC K_{n}!! diffs={diffs.tolist()}", flush=True)
                break
        print(f"  Cyclic K_{n} ({trials} random balanced palettes): min K_3.C_4 = {best}", flush=True)

    # 3. Kempe-switch SA on K_15 (balanced t=2) for 8 seconds
    n = 15
    col = [[0] * n for _ in range(n)]
    # Start from balanced 7-coloring via 1-factorization-like cyclic palette
    diffs = [0, 1, 2, 3, 4, 5, 6]
    for u in range(n):
        for d in range(1, 8):
            v = (u + d) % n
            col[u][v] = col[v][u] = diffs[d - 1]
    cur = count_rainbow_k3dotc4(col, n)
    best = cur
    t_sa = time.time()
    steps = 0
    while time.time() - t_sa < 8.0 and best > 0:
        # 4-cycle swap (u1, v1, u2, v2): u1-v1 and u2-v2 have color c1; u1-v2 and u2-v1 have color c2
        u1, v1 = rng.integers(0, n, size=2)
        if u1 == v1:
            continue
        c1 = col[u1][v1]
        u2_cands = [x for x in range(n) if x != u1 and x != v1 and col[x][v1] != c1]
        if not u2_cands:
            continue
        u2 = int(rng.choice(u2_cands))
        c2 = col[u2][v1]
        v2_cands = [y for y in range(n) if y not in (u1, v1, u2) and col[u2][y] == c1 and col[u1][y] == c2]
        if not v2_cands:
            continue
        v2 = int(rng.choice(v2_cands))
        # Swap colors on 4-cycle
        col[u1][v1] = col[v1][u1] = c2
        col[u2][v2] = col[v2][u2] = c2
        col[u2][v1] = col[v1][u2] = c1
        col[u1][v2] = col[v2][u1] = c1
        nxt = count_rainbow_k3dotc4(col, n)
        steps += 1
        temp = max(0.5, 25.0 * (1.0 - (time.time() - t_sa) / 8.0))
        if nxt <= cur or rng.random() < np.exp(-(nxt - cur) / temp):
            cur = nxt
            if cur < best:
                best = cur
        else:
            col[u1][v1] = col[v1][u1] = c1
            col[u2][v2] = col[v2][u2] = c1
            col[u2][v1] = col[v1][u2] = c2
            col[u1][v2] = col[v2][u1] = c2
    print(f"  Kempe-switch SA on K_15 (8s, {steps} moves): min rainbow K_3.C_4 = {best}", flush=True)


def main():
    t0 = time.time()
    part_a_b_lp_and_symmetry()
    part_c_finite_search()
    print(f"\nCompleted Stage 1C in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
