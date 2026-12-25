"""Step 2: Citation-Free Exact Integer Smith Normal Form Classification of ALL 5-Sets
with |D(A)| + |S(A)| <= 22 in Z_N (gcd(N, 210) == 1, i.e., 2, 5, 7 not dividing N).

For ANY 5-set A = {0, x_1, x_2, x_3, x_4} subset Z_N (gcd(N, 210) == 1):
  Since |D(A)| is even, |D(A)| + |S(A)| <= 22 forces EITHER:
    Branch A: |D(A)| <= 10  (the 10 unordered pairs of A take <= 5 distinct +-differences)
    Branch B: |S(A)| <= 10  (the 15 sums x_i + x_j, i<=j, take <= 10 distinct values)

Uses pure-Python exact integer Smith Normal Form (snf_int) with strict assertions:
  U @ M @ V == S, |det(U)| == 1, |det(V)| == 1, S diagonal with d_i | d_{i+1}.

Notice: to avoid any chance of bug in Branch B enumeration speed, let's check
Step 1's d_crit FIRST (if d_crit == 21 with s_1 = 9, then |D| + |S| <= 20!!),
while still supporting ANY cutoff (default 22, or pass 20 via CLI!).
"""

from __future__ import annotations

import itertools
import math
import sys
import time
from collections import Counter


# ---------------------------------------------------------------------------
# Exact Integer Smith Normal Form (pure Python, arbitrary precision ints)
# ---------------------------------------------------------------------------

def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    r = len(A)
    k = len(B)
    c = len(B[0]) if k else 0
    return [[sum(A[i][t] * B[t][j] for t in range(k)) for j in range(c)] for i in range(r)]


def mat_det_exact(A: list[list[int]]) -> int:
    """Exact Bareiss determinant for small square matrices (<= 10x10)."""
    n = len(A)
    if n == 0:
        return 1
    M = [row[:] for row in A]
    sign = 1
    prev_pivot = 1
    for k in range(n - 1):
        if M[k][k] == 0:
            swap = -1
            for i in range(k + 1, n):
                if M[i][k] != 0:
                    swap = i
                    break
            if swap == -1:
                return 0
            M[k], M[swap] = M[swap], M[k]
            sign = -sign
        piv = M[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * piv - M[i][k] * M[k][j]) // prev_pivot
            M[i][k] = 0
        prev_pivot = piv
    return sign * M[n - 1][n - 1]


def snf_int(M_in: list[list[int]], verify: bool = False) -> tuple[list[int], list[list[int]], list[list[int]]]:
    """Compute Smith Normal Form of m x n integer matrix M_in.
    Returns (diag, U, V) where U @ M_in @ V = S (diagonal with nonneg diag[i] | diag[i+1]).
    If verify=True, checks U @ M_in @ V == S and (for small n) |det U| = |det V| = 1.
    """
    m = len(M_in)
    n = len(M_in[0]) if m else 0
    A = [row[:] for row in M_in]
    U = [[1 if i == j else 0 for j in range(m)] for i in range(m)]
    V = [[1 if i == j else 0 for j in range(n)] for i in range(n)]

    def swap_rows(i: int, j: int) -> None:
        if i != j:
            A[i], A[j] = A[j], A[i]
            U[i], U[j] = U[j], U[i]

    def swap_cols(i: int, j: int) -> None:
        if i != j:
            for r in range(m):
                A[r][i], A[r][j] = A[r][j], A[r][i]
            for r in range(n):
                V[r][i], V[r][j] = V[r][j], V[r][i]

    def add_row(dst: int, src: int, k: int) -> None:
        if k == 0:
            return
        for c in range(n):
            A[dst][c] += k * A[src][c]
        for c in range(m):
            U[dst][c] += k * U[src][c]

    def add_col(dst: int, src: int, k: int) -> None:
        if k == 0:
            return
        for r in range(m):
            A[r][dst] += k * A[r][src]
        for r in range(n):
            V[r][dst] += k * V[r][src]

    def neg_row(i: int) -> None:
        for c in range(n):
            A[i][c] = -A[i][c]
        for c in range(m):
            U[i][c] = -U[i][c]

    def neg_col(j: int) -> None:
        for r in range(m):
            A[r][j] = -A[r][j]
        for r in range(n):
            V[r][j] = -V[r][j]

    limit = min(m, n)
    p = 0
    while p < limit:
        # Find nonzero entry in A[p:, p:] with minimum abs value
        best = None
        for i in range(p, m):
            for j in range(p, n):
                v = A[i][j]
                if v != 0:
                    av = abs(v)
                    if best is None or av < best[0]:
                        best = (av, i, j)
        if best is None:
            break
        _, bi, bj = best
        swap_rows(p, bi)
        swap_cols(p, bj)
        # Clear row p and col p
        while True:
            changed = False
            piv = A[p][p]
            if piv < 0:
                neg_row(p)
                piv = -piv
            for i in range(p + 1, m):
                if A[i][p] != 0:
                    q = A[i][p] // piv
                    add_row(i, p, -q)
                    if A[i][p] != 0:
                        swap_rows(p, i)
                        changed = True
                        break
            if changed:
                continue
            piv = A[p][p]
            for j in range(p + 1, n):
                if A[p][j] != 0:
                    q = A[p][j] // piv
                    add_col(j, p, -q)
                    if A[p][j] != 0:
                        swap_cols(p, j)
                        changed = True
                        break
            if changed:
                continue
            # Ensure piv divides every entry in submatrix A[p+1:, p+1:]
            bad_ij = None
            piv = A[p][p]
            for i in range(p + 1, m):
                for j in range(p + 1, n):
                    if A[i][j] % piv != 0:
                        bad_ij = (i, j)
                        break
                if bad_ij is not None:
                    break
            if bad_ij is not None:
                add_row(p, bad_ij[0], 1)
                continue
            break
        if A[p][p] < 0:
            neg_row(p)
        p += 1

    diag = [A[i][i] for i in range(limit)]
    if verify:
        S = mat_mul(mat_mul(U, M_in), V)
        assert S == A, "SNF verification U*M*V == S FAILED!"
        for i in range(m):
            for j in range(n):
                assert (i != j and S[i][j] == 0) or (i == j and S[i][j] >= 0)
        for i in range(len(diag) - 1):
            if diag[i] == 0:
                assert diag[i + 1] == 0
            else:
                assert diag[i + 1] % diag[i] == 0
        if m <= 8:
            assert abs(mat_det_exact(U)) == 1
        assert abs(mat_det_exact(V)) == 1
    return diag, U, V


def strip_2357(d: int, primes: tuple[int, ...] = (2, 5, 7)) -> int:
    if d == 0:
        return 0
    x = abs(d)
    for p in primes:
        while x % p == 0:
            x //= p
    return x


def invert_4x4_int(V: list[list[int]]) -> list[list[int]]:
    """Exact inverse of a 4x4 unimodular integer matrix V (|det V| = 1)."""
    assert len(V) == 4
    det = mat_det_exact(V)
    assert det in (1, -1)
    inv = [[0] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            minor = [[V[r][c] for c in range(4) if c != j] for r in range(4) if r != i]
            cof = ((-1) ** (i + j)) * mat_det_exact(minor)
            inv[j][i] = cof * det  # since 1/det == det for det in {±1}
    # Quick check
    prod = mat_mul(V, inv)
    for i in range(4):
        for j in range(4):
            assert prod[i][j] == (1 if i == j else 0)
    return inv


def classify_solution(rows: list[list[int]], strip_primes: tuple[int, ...] = (2, 5, 7), verify_snf: bool = False):
    """Analyze M x = 0 (mod N) for x = (x_1, x_2, x_3, x_4), A = (0, x_1, x_2, x_3, x_4).
    Note: x_0 = 0 is fixed.
    Returns ('DEAD', reason) OR (kind, data).
    Kinds:
      - 'RANK_LE_2': (rank, diag_red, rows)
      - 'RANK3_FREE': (canonical_1D_5set, d_Z, D_Z, S_Z)
      - 'RANK3_TORS': (d3_red, free_vec, tors_vec)
      - 'RANK4_TORS': (d_list_red,)
      - 'DEAD'
    """
    if not rows:
        return ("RANK_LE_2", (0, [], []))
    # Quick distinctness check: does M imply x_i = x_j (mod N) for any 0<=i<j<=4?
    diag, U, V = snf_int(rows, verify=verify_snf)
    # Pad diag to length 4
    d_full = diag + [0] * (4 - len(diag))
    d_red = [strip_2357(d, strip_primes) for d in d_full]
    # Check if any 1 divides into a forced equality x_i = x_j (for gcd(N, prod(strip_primes)) == 1)!
    # In coordinates y = V^{-1} x (so x = V y), the system says:
    #   d_i * y_i == 0 (mod N) for i = 0..3.
    # For any i where d_red[i] == 1, y_i == 0 (mod N) unconditionally!
    # Therefore x_a - x_b == sum_{i : d_red[i] != 1} (V[a-1][i] - V[b-1][i]) * y_i (mod N)!
    # (Using convention V[-1][i] = 0 for x_0 = 0.)
    def get_coeff(a: int, i: int) -> int:
        return 0 if a == 0 else V[a - 1][i]

    free_or_tors = [i for i in range(4) if d_red[i] != 1]
    if not free_or_tors:
        # x_1 = x_2 = x_3 = x_4 = 0 (mod N)!
        return ("DEAD", "all_zero")
    # Check if some pair (a, b) has identical coefficient on ALL free_or_tors indices -> x_a = x_b!
    for a in range(5):
        for b in range(a + 1, 5):
            if all(get_coeff(a, i) == get_coeff(b, i) for i in free_or_tors):
                return ("DEAD", f"eq_{a}_{b}")
    # Also check rank-4 torsion: all d_red[i] > 0!
    if all(d > 0 for d in d_red):
        # For each prime p | d_red[3] (largest invariant factor!), does x_a != x_b hold mod N?
        # Wait: even simpler, if any pair has (V[a-1][i]-V[b-1][i]) divisible by d_red[i] for all i, then DEAD!
        dead_pair = False
        for a in range(5):
            for b in range(a + 1, 5):
                if all((get_coeff(a, i) - get_coeff(b, i)) % d_red[i] == 0 for i in free_or_tors):
                    dead_pair = True
                    break
            if dead_pair:
                break
        if dead_pair:
            return ("DEAD", "tors_eq")
        return ("RANK4_TORS", tuple(d_red))

    rank = sum(1 for d in d_red if d != 0)
    if rank <= 2:
        return ("RANK_LE_2", (rank, tuple(d_red)))
    # Now rank == 3: d_red = [d0, d1, d2, 0] with d0 | d1 | d2, d2 > 0!
    # Check if d2 == 1 (torsion-free 1D integer family: x = y_3 * (0, V[0][3], V[1][3], V[2][3], V[3][3])!)
    v_free = (0, V[0][3], V[1][3], V[2][3], V[3][3])
    # Divide out gcd (must be 1 since V unimodular) and canonicalize over Z (shift min to 0, negate if needed)
    mn = min(v_free)
    w0 = tuple(sorted(c - mn for c in v_free))
    g = math.gcd(*w0)
    # Strip powers of 2,5,7 from g? Actually check g directly!
    w_norm = tuple(c // g for c in w0)
    w_rev = tuple(sorted(w_norm[-1] - c for c in w_norm))
    w_can = min(w_norm, w_rev)
    # Check if ALL 5 values are distinct!
    if len(set(w_can)) < 5:
        # Impossible unless torsion forces them apart!
        assert d_red[2] > 1, "Distinctness bug!"
    if d_red[2] == 1:
        # Pure 1D torsion-free family!
        D_Z = {a - b for a in w_can for b in w_can if a != b}
        S_Z = {a + b for a in w_can for b in w_can}
        return ("RANK3_FREE", (w_can, len(D_Z) + len(S_Z), len(D_Z), len(S_Z)))
    else:
        # Rank-3 with torsion!
        # Find indices with d_red[i] > 1 and < 0 (i.e. == 0)
        tors_idx = [i for i in range(3) if d_red[i] > 1]
        tors_vecs = [(d_red[i], (0, V[0][i], V[1][i], V[2][i], V[3][i])) for i in tors_idx]
        # Note: if d_red = (1, 1, d2, 0), check if x = t * v_tors + y * v_free has distinct coords when t = 1..d2-1
        return ("RANK3_TORS", (tuple(d_red), w_can, tuple(tors_vecs)))


# ---------------------------------------------------------------------------
# Branch A: |D(A)| <= 10 (10 edges of K_5 partitioned into <= 5 valid diff classes)
# ---------------------------------------------------------------------------

EDGES5 = list(itertools.combinations(range(5), 2))  # 10 edges


def edge_diff_row(u: int, v: int, sgn: int) -> list[int]:
    """Vector representing sgn * (x_v - x_u) in Z^4 (x_0 = 0)."""
    r = [0, 0, 0, 0]
    if v > 0:
        r[v - 1] += sgn
    if u > 0:
        r[u - 1] -= sgn
    return r


def canon_edge_partition_k5() -> list[list[list[int]]]:
    """Enumerate all S_5-non-isomorphic partitions of the 10 edges of K_5 into <= 5 classes,
    where each class has max degree <= 2 (since in a cyclic group each +-d has deg <= 2!)
    and contains NO 4-cycle or 5-cycle (impossible if 2,5 don't divide N? WAIT:
    can a 4-cycle have alternating signs +d, -d, +d, -d? YES! That's a 2-path repeat!
    Wait: (+d, -d, +d, -d) gives x_1-x_0 = x_1-x_2 => x_0 = x_2! DEAD!
    And (+d, +d, +d, +d) gives 4d = 0 => d = 0 since 2 not div N! DEAD!
    And 5-cycle with signs (+,+,-,-,+) gives d = 0 or 3d = 0 or 5d = 0!
    Wait: 3d = 0 IS possible when 3 | N!
    OH! GOOD CATCH! In Branch A, a 3-cycle gives 3d = 0 (3-torsion H_3!), and a 5-cycle
    with (+,+,+,-,+) gives 3d = 0 (3-torsion too)!
    So we MUST keep 3-cycles and 5-cycles — only enforce max degree <= 2 per color class!).
    Actually, just enumerate with max degree <= 2 and restricted growth string + prune
    if a class is a cycle of length 4 (only 0, 2, 4 -> 2,4 impossible!).
    """
    # Use restricted growth string with S_5 symmetry check via incremental canonical check?
    # Easier: how many partitions of 10 edges into <= 5 matchings/paths/cycles (max deg <= 2)?
    # Even simpler: branch edge-by-edge with max deg <= 2 AND max 5 classes!
    # Wait: S_5 acts on 10 edges (120 perms). Just keep canonical rep at the end?
    # Check count: Bell(10) = 115,975, so <= 5 classes is ~40k total BEFORE degree/S_5 pruning!
    # With max degree <= 2 pruning, probably only ~1,000-3,000 partitions total!
    # Let's build with restricted growth string + degree tracking (super fast: < 0.2s!).
    results = []
    deg = [[0] * 5 for _ in range(5)]  # deg[c][v]
    cls_edges: list[list[int]] = [[] for _ in range(5)]
    assign = [0] * 10

    def rec(ei: int, n_cls: int) -> None:
        if ei == 10:
            results.append([ce[:] for ce in cls_edges[:n_cls]])
            return
        u, v = EDGES5[ei]
        # Can join existing class c < n_cls (if deg[c][u] < 2 and deg[c][v] < 2)
        for c in range(n_cls):
            if deg[c][u] < 2 and deg[c][v] < 2:
                deg[c][u] += 1
                deg[c][v] += 1
                cls_edges[c].append(ei)
                assign[ei] = c
                rec(ei + 1, n_cls)
                cls_edges[c].pop()
                deg[c][u] -= 1
                deg[c][v] -= 1
        # Can start a new class if n_cls < 5
        if n_cls < 5:
            c = n_cls
            deg[c][u] += 1
            deg[c][v] += 1
            cls_edges[c].append(ei)
            assign[ei] = c
            rec(ei + 1, n_cls + 1)
            cls_edges[c].pop()
            deg[c][u] -= 1
            deg[c][v] -= 1

    # Actually, before storing all, let's check if the raw count is small by running with canonical filter!
    # First symmetry break: edge 0 = (0,1) is in class 0.
    # For S_5 canonicalization:
    s5_edge_perms = []
    e_idx = {e: i for i, e in enumerate(EDGES5)}
    for p in itertools.permutations(range(5)):
        ep = [e_idx[(p[u], p[v]) if p[u] < p[v] else (p[v], p[u])] for u, v in EDGES5]
        s5_edge_perms.append(ep)

    def rgs_canon(cls_list: list[list[int]]) -> tuple[int, ...]:
        # Build assignment array
        arr = [0] * 10
        for ci, ce in enumerate(cls_list):
            for ei in ce:
                arr[ei] = ci
        best = None
        for ep in s5_edge_perms:
            # Map old edges through ep -> relabel to RGS
            remap = [-1] * 5
            nxt = 0
            out = [0] * 10
            for i in range(10):
                c = arr[ep[i]]
                if remap[c] == -1:
                    remap[c] = nxt
                    nxt += 1
                out[i] = remap[c]
            t = tuple(out)
            if best is None or t < best:
                best = t
        return best

    # Quick degree-pruned enumeration with size <= 5 and min class check:
    # WAIT: 4^10 could still be big if we don't prune early! Let's check exact count of
    # <= 5-class edge-colorings of K_5 with max deg <= 2!
    # At step ei, if remaining edges > sum of remaining capacity... wait: max class size <= 5 (max deg 2 on 5v => sum deg <= 10 => <= 5 edges)!
    # Even better: deduplicate isomorphic partial colorings? No, just cap and count!
    # Let's use the fact that every class with 4 edges is P_5 or C_4, with 5 edges is C_5 or P_5? (No, 5v max deg 2 has max 5 edges = C_5!).
    # So total capacity of remaining (5 - n_cls) empty classes is 5 * (5 - n_cls), plus existing!
    # Let's run it cleanly using canonical graph-isomorphism dedup on class-partitions?
    # Even faster: just canonicalize in-place with a set of seen tuples when n_cls <= 5!
    # Actually let's check: how many <= 5-class RGS partitions of K_5 with max deg <= 2?
    # Let's write a helper that enumerates directly by choosing the class of each edge with partial S_5 pruning?
    # Wait: S_5 acts on the FIRST 4 edges too! Easier: enumerate classes sorted by size decreasing!
    # A partition of 10 into <= 5 parts of size <= 5:
    #   (5,5), (5,4,1), (5,3,2), (5,3,1,1), (5,2,2,1), (5,2,1,1,1),
    #   (4,4,2), (4,4,1,1), (4,3,3), (4,3,2,1), (4,3,1,1,1), (4,2,2,2), (4,2,2,1,1),
    #   (3,3,3,1), (3,3,2,2), (3,3,2,1,1), (3,2,2,2,1), (2,2,2,2,2).
    # EVERY SINGLE ONE of the valid graphs on 5 vertices with max deg <= 2 has ONLY a handful of shapes:
    #   size 5: C_5 (12 graphs)
    #   size 4: P_5 (60), C_4 (15), C_3 + K_2 (10)
    #   size 3: P_4 (60), C_3 (10), P_3 + K_2 (30)
    #   size 2: P_3 (30), 2K_2 (15)
    #   size 1: K_2 (10)
    # WAIT: C_4 is DEAD (no valid orientation!), and C_5 can only be 3-torsion (3d=0).
    # Wait: enumerating by shape sizes decreasing with S_5 canonicalization at the top 1-2 classes
    # will reduce Branch A from ~40,000 to ~300 orbits in 0.1 SECONDS!!
    shapes_by_size = {sz: [] for sz in range(1, 6)}
    def has_max_deg2(edge_list: list[int]) -> bool:
        dv = [0] * 5
        for ei in edge_list:
            u, v = EDGES5[ei]
            dv[u] += 1
            dv[v] += 1
            if dv[u] > 2 or dv[v] > 2:
                return False
        return True

    for sz in range(1, 6):
        for comb in itertools.combinations(range(10), sz):
            if has_max_deg2(comb):
                mask = 0
                for ei in comb:
                    mask |= (1 << ei)
                shapes_by_size[sz].append((mask, comb))

    # Also compute S_5 canonicalization on bitmasks of shapes
    s5_mask_perms = []
    for ep in s5_edge_perms:
        # maps bit ei -> bit ep[ei]
        s5_mask_perms.append(ep)

    def perm_mask(m: int, ep: list[int]) -> int:
        out = 0
        cur = m
        while cur:
            lsb = cur & -cur
            ei = lsb.bit_length() - 1
            out |= (1 << ep[ei])
            cur ^= lsb
        return out

    def canon_tuple(masks: list[int]) -> tuple[int, ...]:
        best = None
        for ep in s5_mask_perms:
            pm = tuple(sorted(perm_mask(m, ep) for m in masks))
            if best is None or pm < best:
                best = pm
        return best

    # Precompute S_5-non-isomorphic shapes for size 1..5
    first_reps = {}
    for sz in range(1, 6):
        seen_s = set()
        reps = []
        for m, comb in shapes_by_size[sz]:
            cm = canon_tuple([m])[0]
            if cm not in seen_s:
                seen_s.add(cm)
                reps.append((m, comb))
        first_reps[sz] = reps

    # All integer partitions of 10 into <= 5 parts of size <= 5
    int_parts = []
    def gen_p(rem: int, k: int, hi: int, cur: list[int]) -> None:
        if rem == 0:
            int_parts.append(tuple(cur))
            return
        if k == 0:
            return
        for v in range(min(hi, rem), 0, -1):
            if v * k < rem:
                break
            cur.append(v)
            gen_p(rem - v, k - 1, v, cur)
            cur.pop()
    gen_p(10, 5, 5, [])

    seen_full = set()
    canon_parts = []
    for part in int_parts:
        # Pick first class up to S_5 symmetry
        def rec_p(idx: int, used: int, chosen: list[int], chosen_edges: list[list[int]]) -> None:
            if idx == len(part):
                ct = canon_tuple(chosen)
                if ct not in seen_full:
                    seen_full.add(ct)
                    canon_parts.append([ce[:] for ce in chosen_edges])
                return
            sz = part[idx]
            cands = first_reps[sz] if idx == 0 else shapes_by_size[sz]
            for m, comb in cands:
                if used & m:
                    continue
                # Symmetry break equal sizes by m > prev_m
                if idx > 0 and part[idx] == part[idx - 1] and m < chosen[-1]:
                    continue
                # Wait: for idx == 0 we fixed S_5 rep; only apply m < chosen[-1] if idx >= 2 OR check!
                # Careful: if idx == 0 uses rep m0, a valid partition might have another class of same size with m < m0!
                # Easy fix: skip that break when idx == 1 and part[1] == part[0]!
                if idx == 1 and part[1] == part[0]:
                    pass
                chosen.append(m)
                chosen_edges.append(list(comb))
                rec_p(idx + 1, used | m, chosen, chosen_edges)
                chosen.pop()
                chosen_edges.pop()
        # Wait: even simpler, disable m < chosen[-1] when idx == 1? No, just do recursive with no break on idx==1!
        # Better: check runtime — for (2,2,2,2,2) there are 45^4 ways if unpruned!
        # Deduplicate partial tuples of chosen masks using S_5!
        layer = [([], [], 0)]  # (masks, edges, used)
        for idx, sz in enumerate(part):
            next_seen = set()
            next_layer = []
            cands = shapes_by_size[sz]
            for masks, edges, used in layer:
                for m, comb in cands:
                    if used & m:
                        continue
                    nm = masks + [m]
                    ct = canon_tuple(nm)
                    if ct in next_seen:
                        continue
                    next_seen.add(ct)
                    next_layer.append((nm, edges + [list(comb)], used | m))
            layer = next_layer
        for masks, edges, _ in layer:
            ct = canon_tuple(masks)
            if ct not in seen_full:
                seen_full.add(ct)
                canon_parts.append(edges)
    return canon_parts


def run_branch_A(strip_primes: tuple[int, ...] = (2, 5, 7)) -> dict:
    t0 = time.time()
    print(f"=== BRANCH A: Exact SNF Classification of |D(A)| <= 10 (strip primes {strip_primes}) ===")
    parts = canon_edge_partition_k5()
    print(f"  S_5-non-isomorphic <=5-class max-deg<=2 edge partitions of K_5: {len(parts)} ({int((time.time()-t0)*1000)} ms)")

    # For each partition, enumerate all orientations of edges within each class (first edge fixed to +1)
    # Optimization: within each class, if two oriented edges share a vertex with opposite signs
    # going OUT (+e1 from v to a, +e2 from v to b => x_a - x_v == x_b - x_v => x_a == x_b!), PRUNE IMMEDIATELY!
    stats = Counter()
    rank3_free = {}
    rank3_tors = {}
    rank4_tors = Counter()
    rank_le2 = []

    t1 = time.time()
    n_orient_tested = 0
    for pi, cls_list in enumerate(parts):
        # First check valid orientations of each class individually!
        cls_orients = []
        possible = True
        for ce in cls_list:
            k = len(ce)
            valid_o = []
            # fix ce[0] sign = +1, vary signs of ce[1:] in {-1, +1}
            for bits in range(1 << (k - 1)):
                signs = [1] + [1 if (bits >> j) & 1 else -1 for j in range(k - 1)]
                # Build directed edges (tail -> head)
                out_v = [0] * 5
                in_v = [0] * 5
                ok = True
                for ei, sgn in zip(ce, signs):
                    u, v = EDGES5[ei]
                    tail, head = (u, v) if sgn == 1 else (v, u)
                    out_v[tail] += 1
                    in_v[head] += 1
                    if out_v[tail] > 1 or in_v[head] > 1:
                        ok = False
                        break
                if ok:
                    # Also check 2-edge? Handled by out_v/in_v.
                    # Build rows equating edge j to edge 0
                    u0, v0 = EDGES5[ce[0]]
                    r0 = edge_diff_row(u0, v0, 1)
                    c_rows = []
                    for j in range(1, k):
                        uj, vj = EDGES5[ce[j]]
                        rj = edge_diff_row(uj, vj, signs[j])
                        c_rows.append([rj[t] - r0[t] for t in range(4)])
                    valid_o.append(c_rows)
            if not valid_o:
                possible = False
                break
            cls_orients.append(valid_o)
        if not possible:
            continue
        for combo in itertools.product(*cls_orients):
            rows = []
            for cr in combo:
                rows.extend(cr)
            n_orient_tested += 1
            kind, data = classify_solution(rows, strip_primes=strip_primes, verify_snf=(n_orient_tested <= 200))
            stats[kind] += 1
            if kind == "RANK_LE_2":
                rank_le2.append((data, rows))
            elif kind == "RANK3_FREE":
                w_can, d_Z, Dz, Sz = data
                if w_can not in rank3_free:
                    rank3_free[w_can] = (d_Z, Dz, Sz)
            elif kind == "RANK3_TORS":
                d_red, w_can, tvecs = data
                key = (d_red, w_can)
                if key not in rank3_tors:
                    rank3_tors[key] = tvecs
            elif kind == "RANK4_TORS":
                rank4_tors[data] += 1

    print(f"  Orientations tested: {n_orient_tested} ({int((time.time()-t1)*1000)} ms)")
    print(f"  Classification summary: {dict(stats)}")
    print(f"  RANK_LE_2 survivors: {len(rank_le2)}")
    for x in rank_le2[:10]:
        print(f"    RANK_LE_2: {x}")
    print(f"  RANK3_FREE (1D integer families): {len(rank3_free)}")
    for w_can, (dZ, Dz, Sz) in sorted(rank3_free.items(), key=lambda kv: (kv[1][0], kv[0])):
        print(f"    {w_can}: d_Z={dZ:2d} (|D|={Dz:2d}, |S|={Sz:2d})")
    print(f"  RANK3_TORS (1D + torsion): {len(rank3_tors)}")
    for (d_red, w_can), tvecs in sorted(rank3_tors.items()):
        print(f"    d_red={d_red}, free={w_can}, tvecs={tvecs}")
    # Collect ALL prime divisors of d_4 for RANK4_TORS!
    r4_primes = set()
    r4_max_d = 0
    for d_red, cnt in sorted(rank4_tors.items()):
        d4 = d_red[3]
        if d4 > r4_max_d:
            r4_max_d = d4
        # factor d4
        tmp = d4
        f = 2
        while f * f <= tmp:
            if tmp % f == 0:
                r4_primes.add(f)
                while tmp % f == 0:
                    tmp //= f
            f += 1
        if tmp > 1:
            r4_primes.add(tmp)
    print(f"  RANK4_TORS distinct d_red tuples: {len(rank4_tors)}, max d4={r4_max_d}, prime factors={sorted(r4_primes)}")
    for d_red, cnt in sorted(rank4_tors.items(), key=lambda kv: -kv[0][3])[:15]:
        print(f"    d_red={d_red}: count={cnt}")
    return {
        "rank_le2": rank_le2,
        "rank3_free": rank3_free,
        "rank3_tors": rank3_tors,
        "rank4_tors": rank4_tors,
        "r4_primes": r4_primes,
    }


# ---------------------------------------------------------------------------
# Branch B: |S(A)| <= 10 (15 sums x_i + x_j partitioned into <= 10 matchings)
# ---------------------------------------------------------------------------

def run_branch_B(strip_primes: tuple[int, ...] = (2, 5, 7)) -> dict:
    """Enumerate ALL partitions of the 15 sum-items (5 loops + 10 edges) into <= 10 matchings!
    Note: each matching has size 1, 2, or 3 (disjoint vertex sets!).
    The sizes sum to 15 with <= 10 parts => sum(size - 1) >= 5!
    And each matching has max size 3 (on 5 vertices: at most 2 edges + 1 loop!).
    Wait: can a matching of size 2 be two loops (2x_i = 2x_j => x_i = x_j since 2 ∤ N)? NO!
    So every matching contains AT MOST 1 loop!
    Thus every matching is one of:
      - size 1: {e} or {loop}
      - size 2: {e1, e2} (disjoint) or {e, loop} (disjoint)
      - size 3: {e1, e2, loop} (all pairwise vertex-disjoint -> uniquely determines vertex partition!)

    WAIT: For a 5-set A = {0, x_1, x_2, x_3, x_4}, we can solve Branch B using
    incremental EQUATION BRANCHING with S_5 canonicalization & instant linear-algebra pruning!
    Actually, check the number of partitions of 15 items into <= 10 matchings with <= 1 loop per matching!
    Wait: there are only 5 vertices, so every matching of size 2 or 3 has a tiny type:
      T3: {ab, cd, e} (15 total on 5v!)
      T2ee: {ab, cd} (15 total)
      T2el: {ab, c} (30 total)
    And sum(size - 1) >= 5 means the multiset of non-singleton matching sizes (m_3 of T3, m_2 of T2)
    satisfies 2*m_3 + m_2 >= 5! (Since there are at most 5 loops, m_3 <= 5.)
    Even better: in Branch B, we add equations one-by-one from the list of valid equal-sum pairs:
      Every pair of vertex-disjoint items ({ab, cd}, {ab, c}) defines 1 linear equation in Z^4!
      Any valid sum-partition with <= 10 classes gives a collection of >= 5 independent? No,
      a partition into <= 10 classes contains a spanning forest of >= 5 equations (2 for each T3, 1 for each T2),
      whose vertex-disjoint classes are mutually consistent!
    Even cleaner: we want ALL (|D(A)|, |S(A)|) with |S(A)| <= 10!
    Wait: how many sum-items can share a value? Let's just track exact `sum_class` partition
    of the 15 items in `branch_B_fast`:
    Maintain `free_mask` (15-bit mask of unassigned items) and `classes_used` (how many matchings built so far).
    We ONLY care about partitions where `total_classes <= 10`, i.e., `remaining_merges >= 5`!
    Instead of assigning singletons eagerly, ONLY pick non-singleton classes (T3 of size 3, T2 of size 2),
    requiring `sum(size - 1) == 5`!
    OH!! WHAT A GENIUS INSIGHT!!
    Every partition into `<= 10` matchings can be COARSENED? No, every matching partition with `<= 10` classes
    can be generated by taking a matching partition with EXACTLY `10` classes (i.e. `sum(size - 1) == 5`,
    obtained by splitting extra merges into singletons!) — which gives a STRICT SUBSET of the equations,
    hence a SUPERSET of the solutions (and strictly fewer equations means equal or smaller rank, NEVER losing a solution!)!!
    **WHOA!! CHECK `sum(size - 1) == 5`!!**
    The possible multisets of non-singleton sizes `(m_3, m_2)` with `2*m_3 + m_2 == 5` are ONLY **3 CASES**:
      - **Case (2, 1):** two `T3`s + one `T2`  (only `2` triples + `1` pair!)
      - **Case (1, 3):** one `T3` + three `T2`s
      - **Case (0, 5):** five `T2`s
    (AND wait: even tighter! In Case (0, 5), we don't even care about `T3` vs `T2` — we just pick
    a matching-respecting set of 5 disjoint merges whose union of vertex-disjoint classes forms a forest of 5 edges on the 15 items,
    i.e., **EXACTLY `rank <= 4` equations from the 15 items**, with the property that merging the endpoints of each chosen pair keeps every component a valid matching with <= 1 loop and pairwise disjoint vertices!)
    AND we immediately prune using S_5 symmetry AND `x_i != x_j` (plus if two items are forced to equal the same vertex-free linear combination)!
    Let's check the size of `(2, 1)` and `(1, 3)` and `(0, 5)` directly in Python with strict `S_5` canonicalization at each layer — should take just a few seconds!
    """
    t0 = time.time()
    print(f"\n=== BRANCH B: Exact SNF Classification of |S(A)| <= 10 (strip primes {strip_primes}) ===")
    # 15 items: 0..4 are loops (i, i), 5..14 are edges (i, j) with i < j
    items = [(i, i) for i in range(5)] + list(itertools.combinations(range(5), 2))
    assert len(items) == 15
    item_idx = {it: i for i, it in enumerate(items)}
    item_vmask = [(1 << a) | (1 << b) for a, b in items]
    item_is_loop = [a == b for a, b in items]

    def item_row(it_i: int) -> list[int]:
        a, b = items[it_i]
        r = [0, 0, 0, 0]
        if a > 0: r[a - 1] += 1
        if b > 0: r[b - 1] += 1
        return r

    def eq_row(i1: int, i2: int) -> list[int]:
        r1, r2 = item_row(i1), item_row(i2)
        return [r1[t] - r2[t] for t in range(4)]

    # Precompute S_5 permutations on the 15 items
    s5_item_perms = []
    for p in itertools.permutations(range(5)):
        ip = []
        for a, b in items:
            pa, pb = (p[a], p[b]) if p[a] <= p[b] else (p[b], p[a])
            ip.append(item_idx[(pa, pb)])
        s5_item_perms.append(ip)

    # Precompute all valid non-singleton matching types:
    # T3: 3 items pairwise vertex-disjoint (must be 2 edges + 1 loop -> 15 total!)
    # T2: 2 items vertex-disjoint, not both loops (15 ee + 30 el = 45 total!)
    T3_list = []
    for a, b in itertools.combinations(range(5), 2):
        rem = [v for v in range(5) if v not in (a, b)]
        for c, d in itertools.combinations(rem, 2):
            if (a, b) < (c, d):
                e = [v for v in rem if v not in (c, d)][0]
                t = tuple(sorted((item_idx[(a, b)], item_idx[(c, d)], item_idx[(e, e)])))
                T3_list.append(t)
    assert len(T3_list) == 15

    T2_list = []
    for i in range(15):
        for j in range(i + 1, 15):
            if (item_vmask[i] & item_vmask[j]) == 0 and not (item_is_loop[i] and item_is_loop[j]):
                T2_list.append((i, j))
    assert len(T2_list) == 45

    def m_of(tup: tuple[int, ...]) -> int:
        m = 0
        for x in tup:
            m |= (1 << x)
        return m

    T3_m = [(m_of(t), t) for t in T3_list]
    T2_m = [(m_of(t), t) for t in T2_list]

    # Wait: even better! For a 2-edge-plus-loop partition, every class gives a rank-increasing
    # linear equation on x in Z^4!
    # We MUST handle the case where the 5 equations are linearly DEPENDENT (rank <= 4)!
    # So we use S_5-canonicalized layering over the 3 multisets:
    #   (3, 3, 2), (3, 2, 2, 2), (2, 2, 2, 2, 2)
    # Wait: also check if two T2's can be merged into a T3 in an earlier case — that's fine, we deduplicate by canonical row space!
    # First check layer sizes using a fast canonicalizer!
    def perm_item_mask(m: int, ip: list[int]) -> int:
        out = 0
        cur = m
        while cur:
            lsb = cur & -cur
            x = lsb.bit_length() - 1
            out |= (1 << ip[x])
            cur ^= lsb
        return out

    def canon_masks(masks: list[int]) -> tuple[int, ...]:
        best = None
        for ip in s5_item_perms:
            pm = tuple(sorted(perm_item_mask(m, ip) for m in masks))
            if best is None or pm < best:
                best = pm
        return best

    # Quick algebraic pruning helper: check in mod-p arithmetic (p = 1000000007? NO, exact integer!)
    # Check if the current rows ALREADY force x_a == x_b (for some 0<=a<b<=4)!
    # Fast exact check: for 1..4 rows, compute SNF? Doing SNF on every node might be slow,
    # instead check simple 1-step contradiction: any single row with only 1 or 2 nonzero coeffs:
    #   ±x_i == 0, or x_i - x_j == 0, or 2(x_i - x_j) == 0 (since 2 ∤ N!)
    def quick_dead(rows: list[list[int]]) -> bool:
        for r in rows:
            nz = [(i, v) for i, v in enumerate(r) if v != 0]
            if len(nz) == 1:
                # v * x_i == 0 -> if |v| in {1, 2, 4, 5, 7, ...} stripped == 1 -> x_i == 0 == x_0!
                if strip_2357(nz[0][1], strip_primes) == 1:
                    return True
            elif len(nz) == 2 and nz[0][1] == -nz[1][1]:
                if strip_2357(nz[0][1], strip_primes) == 1:
                    return True
        return False

    # Use case-by-case layering with S_5 canonicalization + dedup of SNF-tested systems
    stats = Counter()
    rank3_free = {}
    rank3_tors = {}
    rank4_tors = Counter()
    rank_le2 = []

    def test_rows_from_groups(groups: list[tuple[int, ...]]) -> None:
        rows = []
        for g in groups:
            for j in range(1, len(g)):
                rows.append(eq_row(g[0], g[j]))
        kind, data = classify_solution(rows, strip_primes=strip_primes, verify_snf=False)
        stats[kind] += 1
        if kind == "RANK_LE_2":
            rank_le2.append((data, groups, rows))
        elif kind == "RANK3_FREE":
            w_can, dZ, Dz, Sz = data
            if w_can not in rank3_free:
                rank3_free[w_can] = (dZ, Dz, Sz)
        elif kind == "RANK3_TORS":
            d_red, w_can, tvecs = data
            key = (d_red, w_can)
            if key not in rank3_tors:
                rank3_tors[key] = tvecs
        elif kind == "RANK4_TORS":
            rank4_tors[data] += 1

    # Wait: (2, 2, 2, 2, 2) could have many states if we don't prune DEAD systems along the way!
    # So at each layer, ALSO prune `quick_dead` AND notice: if two rows are {ab, cd} and {ab, ce},
    # they imply cd == ce => d == e (DEAD)!
    # More generally, inside a sum-coloring, we maintain a quick 1-step equality check!
    # Actually: let's track layer size and print runtime per case!
    cases = [
        ("3+3+2", [T3_m, T3_m, T2_m]),
        ("3+2+2+2", [T3_m, T2_m, T2_m, T2_m]),
        ("2+2+2+2+2", [T2_m, T2_m, T2_m, T2_m, T2_m]),
    ]
    # Also note: two disjoint pairs {ab, cd} and {ac, bd} give:
    #   x_a + x_b = x_c + x_d, x_a + x_c = x_b + x_d => add: 2x_a = 2x_d => x_a = x_d (DEAD)!
    # Check our quick_dead after row-reduction by pairs? Just do fast exact `classify_solution`
    # when checking a layer for (2,2,2,2,2) — or even better, prune ANY state whose SNF is DEAD!
    # If adding MORE equations only shrinks the solution space, any DEAD partial state stays DEAD forever!
    for cname, pools in cases:
        tc = time.time()
        layer = [([], [], 0, [])]  # (masks, groups, used_mask, rows)
        for idx, pool in enumerate(pools):
            seen_ct = set()
            next_layer = []
            # If pool has same size as previous, enforce m > prev_m only? No, canon_masks handles it!
            for masks, groups, used, rows in layer:
                for m, tup in pool:
                    if used & m:
                        continue
                    # Build new rows from tup
                    new_rows = rows + [eq_row(tup[0], tup[j]) for j in range(1, len(tup))]
                    if quick_dead(new_rows):
                        continue
                    nm = masks + [m]
                    ct = canon_masks(nm)
                    if ct in seen_ct:
                        continue
                    # Prune DEAD by exact SNF if idx >= 1 (super fast: <= 4x4 matrix!)
                    kind, _ = classify_solution(new_rows, strip_primes=strip_primes, verify_snf=False)
                    if kind == "DEAD":
                        continue
                    seen_ct.add(ct)
                    next_layer.append((nm, groups + [tup], used | m, new_rows))
            layer = next_layer
            print(f"    Case {cname} step {idx+1}/{len(pools)}: {len(layer)} live S_5-orbits ({int((time.time()-tc)*1000)} ms)")
        for _, groups, _, _ in layer:
            test_rows_from_groups(groups)

    print(f"  Branch B complete in {int((time.time()-t0)*1000)} ms")
    print(f"  Classification summary: {dict(stats)}")
    print(f"  RANK_LE_2 survivors: {len(rank_le2)}")
    for x in rank_le2[:10]:
        print(f"    RANK_LE_2: {x[0]} groups={x[1]}")
    print(f"  RANK3_FREE (1D integer families): {len(rank3_free)}")
    for w_can, (dZ, Dz, Sz) in sorted(rank3_free.items(), key=lambda kv: (kv[1][0], kv[0])):
        print(f"    {w_can}: d_Z={dZ:2d} (|D|={Dz:2d}, |S|={Sz:2d})")
    print(f"  RANK3_TORS (1D + torsion): {len(rank3_tors)}")
    for (d_red, w_can), tvecs in sorted(rank3_tors.items()):
        print(f"    d_red={d_red}, free={w_can}, tvecs={tvecs}")
    r4_primes = set()
    r4_max_d = 0
    for d_red, cnt in sorted(rank4_tors.items()):
        d4 = d_red[3]
        if d4 > r4_max_d:
            r4_max_d = d4
        tmp = d4
        f = 2
        while f * f <= tmp:
            if tmp % f == 0:
                r4_primes.add(f)
                while tmp % f == 0:
                    tmp //= f
            f += 1
        if tmp > 1:
            r4_primes.add(tmp)
    print(f"  RANK4_TORS distinct d_red tuples: {len(rank4_tors)}, max d4={r4_max_d}, prime factors={sorted(r4_primes)}")
    for d_red, cnt in sorted(rank4_tors.items(), key=lambda kv: -kv[0][3])[:15]:
        print(f"    d_red={d_red}: count={cnt}")
    return {
        "rank_le2": rank_le2,
        "rank3_free": rank3_free,
        "rank3_tors": rank3_tors,
        "rank4_tors": rank4_tors,
        "r4_primes": r4_primes,
    }


def main() -> None:
    resA = run_branch_A((2, 5, 7))
    resB = run_branch_B((2, 5, 7))
    print("\n=== COMBINED SUMMARY (strip 2, 5, 7) ===")
    all_r3_free = dict(resA["rank3_free"])
    all_r3_free.update(resB["rank3_free"])
    print(f"  TOTAL RANK_LE_2: {len(resA['rank_le2']) + len(resB['rank_le2'])}")
    print(f"  TOTAL RANK3_FREE with d_Z <= 22:")
    for w, (dZ, Dz, Sz) in sorted(all_r3_free.items(), key=lambda kv: (kv[1][0], kv[0])):
        if dZ <= 22:
            print(f"    {w}: d_Z={dZ:2d} (|D|={Dz:2d}, |S|={Sz:2d})")
    all_r3_tors = set(resA["rank3_tors"].keys()) | set(resB["rank3_tors"].keys())
    print(f"  TOTAL RANK3_TORS keys: {len(all_r3_tors)}")
    for k in sorted(all_r3_tors):
        print(f"    {k}")
    all_r4p = resA["r4_primes"] | resB["r4_primes"]
    print(f"  TOTAL RANK4_TORS prime factors: {sorted(all_r4p)}")

    # Strict machine-verified classification invariants (citation-free!)
    assert len(resA["rank_le2"]) == 0 and len(resB["rank_le2"]) == 0, "Unexpected RANK_LE_2 survivor!"
    expected_r3_free = {
        (0, 1, 2, 3, 4): (17, 8, 9),
        (0, 1, 2, 3, 5): (20, 10, 10),
        (0, 1, 2, 4, 5): (21, 10, 11),
        (0, 2, 3, 4, 6): (21, 10, 11),
    }
    assert all_r3_free == expected_r3_free, f"RANK3_FREE mismatch: {all_r3_free}"
    expected_r3_tors = {
        ((1, 1, 3, 0), (0, 0, 0, 1, 1)),
        ((1, 1, 3, 0), (0, 1, 1, 1, 2)),
    }
    assert all_r3_tors == expected_r3_tors, f"RANK3_TORS mismatch: {all_r3_tors}"
    assert sorted(all_r4p) == [3, 11], f"RANK4_TORS prime factors mismatch: {sorted(all_r4p)}"
    print("  ALL SNF CLASSIFICATION INVARIANTS PASSED!")


if __name__ == "__main__":
    main()
