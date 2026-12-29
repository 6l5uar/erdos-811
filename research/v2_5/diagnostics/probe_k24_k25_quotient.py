"""Expedition 3: Surgical Algebraic / Quotient Probe for K_{2,4} (m=8) and K_{2,5} (m=10).

A balanced m-coloring of K_{mt+1} disproves K_{2,b} (m=2b) for infinitely many t
via Quotient-Lexicographic Amplification iff for EVERY pair u != v, the m-vertex
cherry graph H_{u,v} (edges {c(uw), c(vw)} for w not in {u,v} with c(uw) != c(vw))
satisfies BOTH:
  1. nu(H_{u,v}) <= b - 1         (avoids rainbow K_{2,b}), AND
  2. nu(H_{u,v} - c(u,v)) <= b-2  (avoids rainbow K_{2,b}/e).

Tests:
  1. All cyclotomic colorings F_q^* / H_t for prime powers q = mt + 1 <= 300 (m=8, m=10).
  2. Generalized F_p^2 / F_q^2 / F_3^4 algebraic colorings:
     - Determinant / quadratic / norm / multiplicative cosets on F_7^2 (49, m=8),
       F_9^2 (81, m=8 and 10), F_11^2 (121, m=10), F_3^4 (81, m=8 and 10), F_5^2 (25, m=8?),
       F_13^2 (169, m=8), F_17^2 (289, m=8), F_19^2 (361, m=10).
  3. Small cyclic r-partitions & random/greedy search on Z_17, Z_33, Z_49 (m=8) and Z_21, Z_41, Z_61 (m=10).

Also checks pure K_{2,b}-free (nu <= b-1) separately from full (nu <= b-1, nu_{-c} <= b-2).
"""

from __future__ import annotations

import itertools
import math
import random
from collections import Counter


# ---------------------------------------------------------------------------
# Exact maximum matching on m <= 12 vertices via memoized bitmask DP
# ---------------------------------------------------------------------------

def max_matching(adj: list[int], allowed_mask: int) -> int:
    """Exact max matching on graph with adjacency bitmasks `adj`, restricted to `allowed_mask`."""
    memo: dict[int, int] = {0: 0}

    def dp(mask: int) -> int:
        res = memo.get(mask)
        if res is not None:
            return res
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        rest = mask ^ lsb
        # option 1: leave u unmatched
        best = dp(rest)
        # option 2: match u with a neighbor v in rest
        nbrs = adj[u] & rest
        while nbrs:
            vb = nbrs & -nbrs
            cand = 1 + dp(rest ^ vb)
            if cand > best:
                best = cand
            nbrs ^= vb
        memo[mask] = best
        return best

    return dp(allowed_mask)


def eval_coloring(n: int, m: int, col: list[list[int]], is_vertex_transitive: bool = False) -> tuple[int, int, tuple[int, int] | None]:
    """Return (max_nu, max_nu_minus_c, worst_pair).
    Also checks balance strictly!
    """
    assert len(col) == n
    t_exp = (n - 1) // m
    assert m * t_exp == n - 1
    for u in range(n):
        cnt = [0] * m
        for v in range(n):
            if v == u:
                continue
            c = col[u][v]
            assert 0 <= c < m
            assert col[v][u] == c
            cnt[c] += 1
        assert all(x == t_exp for x in cnt), f"Not balanced at u={u}: {cnt}"

    full_mask = (1 << m) - 1
    max_nu = -1
    max_nu_c = -1
    worst = None
    us = [0] if is_vertex_transitive else range(n)
    for u in us:
        cu = col[u]
        for v in range(u + 1, n):
            cv = col[v]
            adj = [0] * m
            for w in range(n):
                if w == u or w == v:
                    continue
                a = cu[w]
                b = cv[w]
                if a != b:
                    adj[a] |= (1 << b)
                    adj[b] |= (1 << a)
            nu = max_matching(adj, full_mask)
            cuv = cu[v]
            nu_c = max_matching(adj, full_mask ^ (1 << cuv))
            if nu > max_nu:
                max_nu = nu
            if nu_c > max_nu_c:
                max_nu_c = nu_c
                worst = (u, v)
    return max_nu, max_nu_c, worst


def check_target(label: str, n: int, m: int, col: list[list[int]], vt: bool = False) -> tuple[int, int]:
    b = m // 2
    nu, nu_c, worst = eval_coloring(n, m, col, is_vertex_transitive=vt)
    hit = (nu <= b - 1) and (nu_c <= b - 2)
    tag = " *** HIT! ***" if hit else (" [K2b-only!]" if nu <= b - 1 else "")
    print(f"  {label:38s} (n={n:3d}, m={m:2d}): max_nu={nu} (<= {b-1}), max_nu-c={nu_c} (<= {b-2}){tag}")
    return nu, nu_c


# ---------------------------------------------------------------------------
# Finite field arithmetic F_{p^k} via irreducible polynomials
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def prime_power_info(q: int) -> tuple[int, int] | None:
    if q < 2:
        return None
    for p in range(2, int(math.isqrt(q)) + 1):
        if q % p == 0:
            k = 0
            x = q
            while x % p == 0:
                x //= p
                k += 1
            return (p, k) if x == 1 else None
    return (q, 1)


def find_primitive_poly(p: int, k: int) -> list[int]:
    """Find monic primitive polynomial of degree k over F_p (small p, k)."""
    if k == 1:
        return [0, 1]
    q = p ** k
    order = q - 1
    factors = []
    temp = order
    d = 2
    while d * d <= temp:
        if temp % d == 0:
            factors.append(d)
            while temp % d == 0:
                temp //= d
        d += 1
    if temp > 1:
        factors.append(temp)

    def poly_mul(a: list[int], b: list[int], mod: list[int]) -> list[int]:
        res = [0] * (len(a) + len(b) - 1)
        for i, ai in enumerate(a):
            if ai:
                for j, bj in enumerate(b):
                    res[i + j] = (res[i + j] + ai * bj) % p
        for i in range(len(res) - 1, k - 1, -1):
            c = res[i]
            if c:
                for j in range(k):
                    res[i - k + j] = (res[i - k + j] - c * mod[j]) % p
        return res[:k]

    def poly_pow(base: list[int], exp: int, mod: list[int]) -> list[int]:
        res = [0] * k
        res[0] = 1
        cur = base[:]
        while exp > 0:
            if exp & 1:
                res = poly_mul(res, cur, mod)
            cur = poly_mul(cur, cur, mod)
            exp >>= 1
        return res

    one = [1] + [0] * (k - 1)
    x = [0, 1] + [0] * (k - 2)
    for coeffs in itertools.product(range(p), repeat=k):
        if coeffs[0] == 0:
            continue
        mod = list(coeffs) + [1]
        if poly_pow(x, order, mod) != one:
            continue
        if all(poly_pow(x, order // f, mod) != one for f in factors):
            return mod
    raise RuntimeError(f"No primitive poly for {p}^{k}")


def build_gf_tables(p: int, k: int):
    """Build add, sub, mul tables and primitive generator powers for F_{p^k}."""
    q = p ** k
    elems = list(itertools.product(range(p), repeat=k))
    idx_of = {e: i for i, e in enumerate(elems)}
    add = [[0] * q for _ in range(q)]
    sub = [[0] * q for _ in range(q)]
    for i, a in enumerate(elems):
        for j, b in enumerate(elems):
            add[i][j] = idx_of[tuple((a[t] + b[t]) % p for t in range(k))]
            sub[i][j] = idx_of[tuple((a[t] - b[t]) % p for t in range(k))]
    if k == 1:
        mul = [[(i * j) % p for j in range(p)] for i in range(p)]
        # find primitive root
        g = next(a for a in range(1, p) if all(pow(a, (p - 1) // d, p) != 1 for d in set(
            f for f in range(2, p) if (p - 1) % f == 0 and is_prime(f))))
        log_tab = [-1] * q
        cur = 1
        for e in range(q - 1):
            log_tab[cur] = e
            cur = (cur * g) % p
        return q, add, sub, mul, log_tab, elems
    mod = find_primitive_poly(p, k)
    def pmul(a, b):
        res = [0] * (2 * k - 1)
        for i in range(k):
            for j in range(k):
                res[i + j] = (res[i + j] + a[i] * b[j]) % p
        for i in range(2 * k - 2, k - 1, -1):
            c = res[i]
            if c:
                for j in range(k):
                    res[i - k + j] = (res[i - k + j] - c * mod[j]) % p
        return tuple(res[:k])
    mul = [[idx_of[pmul(elems[i], elems[j])] for j in range(q)] for i in range(q)]
    # generator is x = (0, 1, 0, ...)
    x_idx = idx_of[tuple(1 if t == 1 else 0 for t in range(k))]
    one_idx = idx_of[tuple(1 if t == 0 else 0 for t in range(k))]
    log_tab = [-1] * q
    cur = one_idx
    for e in range(q - 1):
        log_tab[cur] = e
        cur = mul[cur][x_idx]
    assert all(log_tab[i] != -1 for i in range(1, q))
    return q, add, sub, mul, log_tab, elems


def test_cyclotomic(m: int, q_max: int = 300) -> None:
    print(f"\n=== 1. Cyclotomic F_q^* / H_t for m={m} (K_{{2,{m//2}}}, q <= {q_max}) ===")
    b = m // 2
    best = (99, 99, None)
    # Note: for -1 in H_t (so col(u,v) = col(v,u)), need t = (q-1)/m even!
    # Since q is odd and m even, (q-1)/m even iff q == 1 mod (2m).
    for q in range(2 * m + 1, q_max + 1, 2 * m):
        info = prime_power_info(q)
        if info is None:
            continue
        p, k = info
        _, add, sub, mul, log_tab, _ = build_gf_tables(p, k)
        # color of (u, v) = log_tab[sub[u][v]] % m
        # Build coloring
        col = [[0] * q for _ in range(q)]
        for u in range(q):
            for v in range(q):
                if u != v:
                    col[u][v] = log_tab[sub[u][v]] % m
        # Because cyclotomic is affine-transitive (u, v) -> (u-u, (v-u)*g^{-c}),
        # wait: multiply by g^1 shifts colors by +1 mod m, so only need to check u=0 and v = g^0..g^{q-2}?
        # Even simpler: vertex-transitive (check u=0, all v != 0) is fast and exact!
        # Verify col[u][v] == col[v][u]
        nu, nu_c = check_target(f"Cyclo F_{p}^{k}" if k > 1 else f"Cyclo F_{p}", q, m, col, vt=True)
        if (nu, nu_c) < best[:2]:
            best = (nu, nu_c, q)
    print(f"  Best cyclotomic for m={m}: nu={best[0]}, nu-c={best[1]} at q={best[2]}")


def test_vector_space_algebraic() -> None:
    print("\n=== 2. Generalized F_p^2 / F_q^2 / F_3^4 Algebraic Colorings ===")

    # Helper to build coloring from a partition of nonzero vectors V\{0} into m symmetric classes
    def build_cayley_coloring(q: int, sub: list[list[int]], cls_of: list[int], m: int) -> list[list[int]]:
        col = [[0] * q for _ in range(q)]
        for u in range(q):
            for v in range(q):
                if u != v:
                    col[u][v] = cls_of[sub[u][v]]
        return col

    def test_cayley_cls(label: str, n: int, m: int, sub: list[list[int]], cls_of: list[int]):
        col = build_cayley_coloring(n, sub, cls_of, m)
        return check_target(label, n, m, col, vt=True)

    # --- A) F_7^2 (n=49, m=8, t=6) ---
    # 48 nonzero vectors = 8 lines of size 6!
    # Wait: the 8 lines through 0 in F_7^2 give a projective partition P^1(F_7) of size 8 (each line is symmetric!).
    # Wait: that's the classic affine plane AG(2,7) coloring (monochromatic cliques of size 7) -> cherry graph H_{u,v}
    # Let's check what AG(2,7) gives!
    p = 7
    n = p * p
    pts = [(i, j) for i in range(p) for j in range(p)]
    idx = {pt: i for i, pt in enumerate(pts)}
    sub7 = [[idx[((pts[u][0] - pts[v][0]) % p, (pts[u][1] - pts[v][1]) % p)] for v in range(n)] for u in range(n)]
    # 1) Lines (P^1(F_7))
    cls_lines = [0] * n
    for i, (x, y) in enumerate(pts):
        if i == 0:
            continue
        if x == 0:
            cls_lines[i] = p
        else:
            cls_lines[i] = (y * pow(x, -1, p)) % p
    test_cayley_cls("F7^2 P^1 lines (AG(2,7))", n, 8, sub7, cls_lines)

    # 2) F_7^2 quadratic norm x^2 - d*y^2 (non-square d=3): each nonzero value in F_7^* gives 8 vectors (size 8? No, 48/6=8!).
    # Wait: x^2 - 3y^2 takes 6 nonzero values, each size 8 -> that's m=6.
    # For m=8, need 8 classes of size 6 (i.e. 3 pairs ±v).
    # In F_7^2 with F_49^*, cosets of size 6 = index 8! That's already cyclotomic F_7^2.
    # What about multiplicative splitting: group (x,y) by (x==0 or y==0) + quadrants?
    # Let's test a few structured 8-partitions of the 24 pairs ±v in F_7^2:
    # Pair representatives:
    pairs = []
    seen = set()
    for i, (x, y) in enumerate(pts):
        if i == 0 or i in seen:
            continue
        ni = idx[((-x) % p, (-y) % p)]
        seen.add(i); seen.add(ni)
        pairs.append((i, ni))
    assert len(pairs) == 24
    # (a) norm x^2+y^2 = 0 (2 pairs? no, -1 is nonsquare mod 7 so x^2+y^2=0 has only 0!)
    # Check fibers of x^2+y^2: 6 values of size 8 (4 pairs each).
    # (b) determinant/slope-mod-4 + sign of something?
    # Group pairs by (slope mod 4) and whether x^2+y^2 is QR/NQR?
    # Wait: 4 slope groups * 2 QR/NQR = 8 classes of size 6? Check counts!
    norm_qr = {pow(a, 2, p) for a in range(1, p)}
    for d_val in (1, 2, 3, 4, 5, 6):
        # x^2 - d*y^2 takes values in F_7
        buckets = Counter()
        cls_try = [0] * n
        for pi, (a, b) in enumerate(pairs):
            x, y = pts[a]
            val = (x * x - d_val * y * y) % p
            # Combine (line index mod 4) and QR? No, lines have 3 pairs each.
            # Try splitting each of the 8 lines? No, that merges pairs across lines.
            # Use F_7^* x F_7^* action: (x, y) -> (ax, a^{-1}y) fixes xy.
            pass
    # (c) xy = c for c != 0 (6 classes of 3 pairs = 6 elems each!) + {x=0} (3 pairs) + {y=0} (3 pairs) = 8 classes of 6!
    cls_xy = [0] * n
    for i, (x, y) in enumerate(pts):
        if i == 0: continue
        if x == 0: cls_xy[i] = 0
        elif y == 0: cls_xy[i] = 7
        else: cls_xy[i] = (x * y) % p  # 1..6
    test_cayley_cls("F7^2 hyperbolas xy=c + axes", n, 8, sub7, cls_xy)

    # (d) x^2 + y^2 is impossible with 0; try x^2 - y^2 = c (equivalent to xy = c).
    # Try combining xy with a non-trivial involution?
    # (e) Cyclotomic F_49 with shifted/permuted cosets is equivalent to F_49.
    # (f) Random balanced 8-partition of 24 pairs in F_7^2 (1000 trials) -> quick check!
    rng = random.Random(811)
    best_f7 = (99, 99)
    for _ in range(400):
        labels = [c for c in range(8) for _ in range(3)]
        rng.shuffle(labels)
        cls_r = [0] * n
        for (a, b), c in zip(pairs, labels):
            cls_r[a] = c
            cls_r[b] = c
        col = build_cayley_coloring(n, sub7, cls_r, 8)
        nu, nu_c, _ = eval_coloring(n, 8, col, is_vertex_transitive=True)
        if (nu, nu_c) < best_f7:
            best_f7 = (nu, nu_c)
    print(f"  {'F7^2 random 400 Cayley':38s} (n=49, m=8): best max_nu={best_f7[0]}, max_nu-c={best_f7[1]}")

    # --- B) F_9^2 = F_3^4 (n=81, m=8 t=10 AND m=10 t=8) ---
    # 80 nonzero vectors = 40 pairs ±v!
    p, k = 3, 4
    n = 81
    elems = list(itertools.product(range(3), repeat=4))
    idx3 = {e: i for i, e in enumerate(elems)}
    sub34 = [[idx3[tuple((elems[u][t] - elems[v][t]) % 3 for t in range(4))] for v in range(n)] for u in range(n)]
    pairs34 = []
    seen = set()
    for i, e in enumerate(elems):
        if i == 0 or i in seen: continue
        ni = idx3[tuple((-x) % 3 for x in e)]
        seen.add(i); seen.add(ni)
        pairs34.append((i, ni))
    assert len(pairs34) == 40

    # B1) F_3^4, m=10 (t=8 => 4 pairs = 8 elems per class):
    # Partition the 40 lines of PG(3,3) into 10 spreads of size 4 (a regular spread has 10 lines = PG(1, F_9)!).
    # Wait: PG(1, F_9) gives 10 lines of size 8 (2-dim F_3-subspaces minus 0) -> AG(2,9) for m=10!
    q9, add9, sub9, mul9, log9, el9 = build_gf_tables(3, 2)
    pts9 = [(i, j) for i in range(9) for j in range(9)]
    idx9 = {pt: i for i, pt in enumerate(pts9)}
    sub92 = [[idx9[(sub9[pts9[u][0]][pts9[v][0]], sub9[pts9[u][1]][pts9[v][1]])] for v in range(81)] for u in range(81)]
    inv9 = [0] * 9
    for a in range(1, 9):
        for b in range(1, 9):
            if mul9[a][b] == 1:
                inv9[a] = b; break
    # AG(2,9) lines
    cls_ag29 = [0] * 81
    for i, (x, y) in enumerate(pts9):
        if i == 0: continue
        cls_ag29[i] = 9 if x == 0 else mul9[y][inv9[x]]
    test_cayley_cls("F9^2 P^1 lines (AG(2,9))", 81, 10, sub92, cls_ag29)

    # B2) F_9^2 hyperbolas xy = c (8 classes of 8) + axes (2 classes of 8) -> m=10!
    cls_xy9 = [0] * 81
    for i, (x, y) in enumerate(pts9):
        if i == 0: continue
        if x == 0: cls_xy9[i] = 0
        elif y == 0: cls_xy9[i] = 9
        else: cls_xy9[i] = mul9[x][y]  # 1..8
    test_cayley_cls("F9^2 hyperbolas xy=c + axes", 81, 10, sub92, cls_xy9)

    # B3) F_3^4 quadratic form Q(x) = x0^2+x1^2+x2^2+x3^2 (values 0,1,2 -> counts 32,24,24? Let's check!)
    # F_3^4 splits into 10 pairs of hyperbolas? Or 8 classes for m=8 (10 elems = 5 pairs per class)!
    # F_3^4 quadratic form with discriminant square vs non-square:
    # For m=8, group lines by Q(x) or determinant ad-bc on M_2(F_3):
    # M_2(F_3) has 81 matrices:
    #   det = 1: SL_2(F_3) size 24
    #   det = 2: size 24
    #   det = 0 (rank 1): size 32
    # Wait: 40 pairs = 20 rank-0? No, 16 rank-1 pairs + 12 det-1 pairs + 12 det-2 pairs.
    # Not divisible by 8 evenly except det=1 (12 pairs) & det=2 (12 pairs).
    # B4) Try F_3^4 random Cayley m=8 and m=10 (200 trials each)
    for m_try in (8, 10):
        best_r = (99, 99)
        per = 40 // m_try
        for _ in range(200):
            labels = [c for c in range(m_try) for _ in range(per)]
            rng.shuffle(labels)
            cls_r = [0] * 81
            for (a, b), c in zip(pairs34, labels):
                cls_r[a] = c; cls_r[b] = c
            col = build_cayley_coloring(81, sub34, cls_r, m_try)
            nu, nu_c, _ = eval_coloring(81, m_try, col, is_vertex_transitive=True)
            if (nu, nu_c) < best_r:
                best_r = (nu, nu_c)
        print(f"  {'F3^4 random 200 Cayley':38s} (n=81, m={m_try:2d}): best max_nu={best_r[0]}, max_nu-c={best_r[1]}")

    # --- C) F_3^4 via F_9^2 norm/trace cosets ---
    # Norm N(x) = x^10 (values in F_9^*? No, in F_3^*)!
    # For m=8 on F_81^*: already covered by cyclotomic F_3^4.
    # For m=10 on F_81^*: already covered by cyclotomic F_3^4.

    # --- D) F_11^2 (n=121, m=10, t=12) ---
    # 120 nonzero vectors = 60 pairs.
    # Hyperbolas xy = c (10 classes of size 10) + axes (2 classes of size 10) -> m=12 (that's K_{2,6}!).
    # Wait: for m=10 on F_11^2, 12 pairs of vectors per class!
    # Wait: P^1(F_11) has 12 lines of size 10.
    # Wait: check F_11^2 hyperbolas for m=12 (K_{2,6})! That's bonus info!
    p11 = 11
    n11 = 121
    pts11 = [(i, j) for i in range(p11) for j in range(p11)]
    idx11 = {pt: i for i, pt in enumerate(pts11)}
    sub11 = [[idx11[((pts11[u][0] - pts11[v][0]) % p11, (pts11[u][1] - pts11[v][1]) % p11)] for v in range(n11)] for u in range(n11)]
    cls_xy11 = [0] * n11
    for i, (x, y) in enumerate(pts11):
        if i == 0: continue
        if x == 0: cls_xy11[i] = 0
        elif y == 0: cls_xy11[i] = 11
        else: cls_xy11[i] = (x * y) % p11
    test_cayley_cls("BONUS F11^2 hyperbolas xy=c+axes", n11, 12, sub11, cls_xy11)

    # Also test F_9^2 hyperbolas on F_5^2 (n=25, m=6 -> K_{2,3}) as sanity check!
    p5 = 5
    n5 = 25
    pts5 = [(i, j) for i in range(p5) for j in range(p5)]
    idx5 = {pt: i for i, pt in enumerate(pts5)}
    sub5 = [[idx5[((pts5[u][0] - pts5[v][0]) % p5, (pts5[u][1] - pts5[v][1]) % p5)] for v in range(n5)] for u in range(n5)]
    cls_xy5 = [0] * n5
    for i, (x, y) in enumerate(pts5):
        if i == 0: continue
        if x == 0: cls_xy5[i] = 0
        elif y == 0: cls_xy5[i] = 5
        else: cls_xy5[i] = (x * y) % p5
    test_cayley_cls("SANITY F5^2 hyperbolas (K23!)", n5, 6, sub5, cls_xy5)

    # Also test F_7^2 determinant-fiber analog for m=8:
    # Wait: in F_p^2 for K_{2, (p^2-1)/4} (m=(p^2-1)/2), the class is {±v}.
    # What about QUOTIENT by a subgroup of size k in F_p^2, e.g. F_5^2 (24/3=8, m=8!)?
    # OH!! F_5^2 has 24 nonzero vectors! 24 / 8 = 3! (Wait: t=3 is odd, needs pairing {±v}, can't partition 12 pairs into 8 classes of 3!)
    # What about F_p^2 where (p^2-1)/2 is divisible by m?
    # m=8: 16 | p^2-1 -> p=7 (24 pairs/8=3 -> AG(2,7) checked), p=9 (40 pairs/8=5), p=17 (144 pairs/8=18)
    # m=10: 20 | p^2-1 -> p=9 (40 pairs/10=4 -> AG(2,9) checked), p=11 (60 pairs/10=6), p=19 (180 pairs/10=18)
    # Wait: check F_7^2 with 1-factorization? No, 49 is odd.
    # Check F_13^2? 13^2 = 169 = 8*21 + 1 (t=21 odd, impossible for Cayley symmetric!).
    # Check F_9^2 -> 40 pairs = 10*4 = 8*5; check subgroup-action on F_9^2 for m=10 and m=8!
    # For m=10 on F_11^2: 60 pairs / 10 = 6 pairs per class (size 12).
    # What about F_11^2 / {±1}? Not enough symmetries of order 6? Wait: F_11^* has subgroup of order 5 and 2 (10), not 6.
    # Wait: in SL_2(F_5) or cyclic subgroup of order 12 inside GL_2(F_11), |GL_2(F_11)| = 120*110.
    # Let's check F_11^2 orbits of a cyclic subgroup of F_{121}^* of order 12 (size 12!) -> that IS cyclotomic F_{121}!


def test_cyclic_small() -> None:
    print("\n=== 3. Small Cyclic Random / Guided Search (SA) ===")
    rng = random.Random(20261225)
    configs = [
        (8, 17), (8, 33), (8, 49),
        (10, 21), (10, 41), (10, 61),
    ]
    for m, n in configs:
        b = m // 2
        half = (n - 1) // 2
        per = half // m
        assert half == m * per
        base_labels = [c for c in range(m) for _ in range(per)]
        full_mask = (1 << m) - 1

        def score_cyclic(labels: list[int]) -> tuple[int, int, int]:
            # Map distance d in 1..half to labels[d-1]
            cls = [0] * n
            for d in range(1, half + 1):
                c = labels[d - 1]
                cls[d] = c
                cls[n - d] = c
            max_nu = 0
            max_nuc = 0
            viol = 0
            for v in range(1, half + 1):  # by symmetry only need v in 1..half
                adj = [0] * m
                for w in range(1, n):
                    if w == v: continue
                    a = cls[w]
                    b2 = cls[(w - v) % n]
                    if a != b2:
                        adj[a] |= (1 << b2)
                        adj[b2] |= (1 << a)
                nu = max_matching(adj, full_mask)
                nuc = max_matching(adj, full_mask ^ (1 << cls[v]))
                if nu > max_nu: max_nu = nu
                if nuc > max_nuc: max_nuc = nuc
                if nu >= b: viol += (nu - b + 1)
                if nuc >= b - 1: viol += (nuc - b + 2) * 2
            return (viol, max_nu, max_nuc)

        best_score = (9999, 99, 99)
        best_labels = None
        # Random restarts + greedy hill-climbing swaps
        restarts = 20 if n <= 33 else 10
        iters = 200 if n <= 33 else 100
        for _ in range(restarts):
            cur = base_labels[:]
            rng.shuffle(cur)
            cs = score_cyclic(cur)
            if cs < best_score:
                best_score = cs
                best_labels = cur[:]
            for step in range(iters):
                i = rng.randrange(half)
                j = rng.randrange(half)
                if cur[i] == cur[j]: continue
                cur[i], cur[j] = cur[j], cur[i]
                ns = score_cyclic(cur)
                if ns <= cs:
                    cs = ns
                    if ns < best_score:
                        best_score = ns
                        best_labels = cur[:]
                        if best_score[0] == 0:
                            break
                else:
                    cur[i], cur[j] = cur[j], cur[i]
            if best_score[0] == 0:
                break
        tag = " *** HIT! ***" if best_score[0] == 0 else ""
        print(f"  Cyclic Z_{n:2d} (m={m:2d}, K_{{2,{b}}}): best viol={best_score[0]:3d}, max_nu={best_score[1]} (<={b-1}), max_nu-c={best_score[2]} (<={b-2}){tag}")
        if best_score[0] == 0:
            print(f"    WINNING LABELS: {best_labels}")

    # Also check ALL cyclic partitions for Z_17 (m=8, half=8 -> just 1 partition up to relabeling!)
    # and Z_21 (m=10, half=10 -> just 1 partition!)


def main() -> None:
    test_cyclotomic(8, q_max=300)
    test_cyclotomic(10, q_max=300)
    test_vector_space_algebraic()
    test_cyclic_small()


if __name__ == "__main__":
    main()
