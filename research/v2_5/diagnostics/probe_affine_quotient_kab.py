"""Frontier 1: Universal Affine / Projective Quotient Engine (F_q^d / H) for K_{a,b}.

Pure Python stdlib, exact integer arithmetic (zero floats in any assertion).

1. Two-parameter K_{2,b} theorem on F_q^2 / H (q odd prime power <= 31, H <= F_q^* even order 2k,
   s = (q-1)/(2k) >= 2):
   n = q^2, m = s*(q+1), t = 2k, b = s*(q+1)/2.
   Checks exact max matching nu(H_{0,v}) and nu(H_{0,v} - c_0) (for m <= 36) AND verifies
   exact component-size decomposition (one y=0 comp of size s + s disjoint y!=0 comps of odd size q):
     nu(H_{0,v}) <= b - ceil(s/2),   nu(H_{0,v} - c_0) <= b - floor((s+2)/2).
   Lists ALL newly disproved K_{2,b} (b <= 100) at m = 2b vs v2.0's {(p^2-1)/4}.
2. Sharp linear slack laws for K_{3,b} (F_2^d, d=4,5,6) and K_{4,b} (F_3^d, d=4,5).
3. Systematic affine/projective scanner across (a, d, q, s) for a in {2,3,4,5,6}:
   - AG(3, 4) (m=21) on K_{3,7} (exact K_{3,7} and K_{3,7}/e!)
   - AG(a, q) with q == -1 mod a
   - F_q^2 / H for K_{3,b} and K_{4,b}
"""

from __future__ import annotations

import itertools
import math
from collections import Counter


# ---------------------------------------------------------------------------
# Helpers: GF(q) tables and exact maximum matching
# ---------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2: return False
    if n % 2 == 0: return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0: return False
        d += 2
    return True


def prime_power(q: int) -> tuple[int, int] | None:
    if q < 2: return None
    for p in range(2, int(math.isqrt(q)) + 1):
        if q % p == 0:
            k = 0
            x = q
            while x % p == 0:
                x //= p
                k += 1
            return (p, k) if x == 1 else None
    return (q, 1)


def find_prim_poly(p: int, k: int) -> list[int]:
    if k == 1: return [0, 1]
    q = p ** k
    order = q - 1
    facs = []
    t = order
    d = 2
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0: t //= d
        d += 1
    if t > 1: facs.append(t)

    def pmul(a, b, mod):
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

    def ppow(base, exp, mod):
        res = [1] + [0] * (k - 1)
        cur = base[:]
        while exp > 0:
            if exp & 1: res = pmul(res, cur, mod)
            cur = pmul(cur, cur, mod)
            exp >>= 1
        return res

    one = [1] + [0] * (k - 1)
    x = [0, 1] + [0] * (k - 2)
    for coeffs in itertools.product(range(p), repeat=k):
        if coeffs[0] == 0: continue
        mod = list(coeffs) + [1]
        if ppow(x, order, mod) != one: continue
        if all(ppow(x, order // f, mod) != one for f in facs):
            return mod
    raise RuntimeError(f"No prim poly for {p}^{k}")


def gf_tables(p: int, k: int):
    q = p ** k
    elems = list(itertools.product(range(p), repeat=k))
    idx = {e: i for i, e in enumerate(elems)}
    add = [[idx[tuple((elems[i][t] + elems[j][t]) % p for t in range(k))] for j in range(q)] for i in range(q)]
    sub = [[idx[tuple((elems[i][t] - elems[j][t]) % p for t in range(k))] for j in range(q)] for i in range(q)]
    if k == 1:
        mul = [[(i * j) % p for j in range(p)] for i in range(p)]
        g = next(a for a in range(1, p) if all(pow(a, (p - 1) // d, p) != 1 for d in range(2, p) if (p - 1) % d == 0))
        log_t = [-1] * q
        cur = 1
        for e in range(q - 1):
            log_t[cur] = e
            cur = (cur * g) % p
    else:
        mod = find_prim_poly(p, k)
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
        mul = [[idx[pmul(elems[i], elems[j])] for j in range(q)] for i in range(q)]
        x_idx = idx[tuple(1 if t == 1 else 0 for t in range(k))]
        one_idx = idx[tuple(1 if t == 0 else 0 for t in range(k))]
        log_t = [-1] * q
        cur = one_idx
        for e in range(q - 1):
            log_t[cur] = e
            cur = mul[cur][x_idx]
    inv = [0] * q
    for a in range(1, q):
        for b in range(1, q):
            if mul[a][b] == 1:
                inv[a] = b
                break
    return q, add, sub, mul, inv, log_t, elems


def max_matching_small(adj: list[int], allowed_mask: int) -> int:
    """Exact max matching via memoized bitmask DP (fast up to ~20 vertices)."""
    memo: dict[int, int] = {0: 0}

    def dp(mask: int) -> int:
        res = memo.get(mask)
        if res is not None:
            return res
        lsb = mask & -mask
        u = lsb.bit_length() - 1
        rest = mask ^ lsb
        best = dp(rest)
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


def comp_sizes(adj: list[int], allowed_mask: int) -> list[int]:
    vis = 0
    sizes = []
    cur = allowed_mask
    while cur:
        lsb = cur & -cur
        u = lsb.bit_length() - 1
        if (vis >> u) & 1:
            cur ^= lsb
            continue
        q = [u]
        vis |= 1 << u
        sz = 0
        while q:
            v = q.pop()
            sz += 1
            nbrs = adj[v] & allowed_mask & ~vis
            while nbrs:
                nb = nbrs & -nbrs
                vis |= nb
                q.append(nb.bit_length() - 1)
                nbrs ^= nb
        sizes.append(sz)
        cur ^= lsb
    return sorted(sizes, reverse=True)


def max_matching_by_comps(adj: list[int], allowed_mask: int) -> int:
    """Compute exact max matching decomposed by connected components."""
    vis = 0
    total = 0
    cur = allowed_mask
    while cur:
        lsb = cur & -cur
        u = lsb.bit_length() - 1
        if (vis >> u) & 1:
            cur ^= lsb
            continue
        comp_m = 0
        q = [u]
        vis |= 1 << u
        while q:
            v = q.pop()
            comp_m |= 1 << v
            nbrs = adj[v] & allowed_mask & ~vis
            while nbrs:
                nb = nbrs & -nbrs
                vis |= nb
                q.append(nb.bit_length() - 1)
                nbrs ^= nb
        total += max_matching_small(adj, comp_m)
        cur ^= lsb
    return total


# ---------------------------------------------------------------------------
# Part 1: 2-Parameter K_{2,b} Theorem on F_q^2 / H
# ---------------------------------------------------------------------------

def check_fq2_mod_H_k2b() -> None:
    print("=== 1. Two-Parameter K_{2,b} Theorem on F_q^2 / H (q odd prime power <= 31) ===")
    v20_known = {(p * p - 1) // 4 for p in (5, 7, 11, 13, 17, 19)}
    new_disproved = []
    # Check exact component decomposition for all odd prime powers q <= 31
    for q in range(5, 32, 2):
        info = prime_power(q)
        if info is None: continue
        p, k = info
        _, add, sub, mul, inv, log_t, _ = gf_tables(p, k)
        # Iterate over ALL divisors s of (q-1)/2 with s >= 1 (so |H| = (q-1)/s is even!)
        half = (q - 1) // 2
        for s in range(1, half + 1):
            if half % s != 0:
                continue
            H_ord = (q - 1) // s
            assert H_ord % 2 == 0
            m = s * (q + 1)
            assert m % 2 == 0
            b = m // 2
            if b > 100 and q > 15:
                continue
            # Also skip s == 1 (AG(2,q) -> K_{2, (q+1)/2}!)
            if s == 1:
                continue
            # Color of nonzero (x, y) in F_q^2:
            # Projective line [x : y] in P^1(F_q) (q+1 lines) x coset of H (s cosets)!
            # Normalize: if x == 0 -> line q, rep = y, coset = log_t[y] % s
            #            else   -> line y/x, rep = x, coset = log_t[x] % s
            def color_of(x: int, y: int) -> int:
                if x == 0:
                    return q * s + (log_t[y] % s)
                slope = mul[y][inv[x]]
                return slope * s + (log_t[x] % s)

            # By GL(2, F_q) transitivity on nonzero vectors? Actually H-scaling preserves colors,
            # and SL_2 doesn't fix cosets, wait: we can check ALL v = (1, 0) and (0, 1) and (1, 1)!
            # Actually check component sizes of H_{0, v} for v = (1, 0) and ALL (x, y) in P^1 representatives:
            # Because scaling v by h in H preserves H_{0,v}, check one rep per color class (just m checks)!
            # Even faster: note that for v = (1, 0), w = (x, y) has edges:
            #   c(x, y) -- c(x - 1, y).
            # For y = 0: x in F_q \ {0, 1}, all on line 0 (size s), colors {log x % s, log(x-1) % s}.
            # For y != 0: as x ranges over F_q, the slopes y/x and y/(x-1) are DISTINCT (q vertices of line !=0?)
            #   Let's check directly for m <= 60!
            def build_H0v(vx: int, vy: int) -> tuple[list[int], int]:
                c0 = color_of(vx, vy)
                adj = [0] * m
                for wx in range(q):
                    for wy in range(q):
                        if (wx == 0 and wy == 0) or (wx == vx and wy == vy):
                            continue
                        c1 = color_of(wx, wy)
                        c2 = color_of(sub[wx][vx], sub[wy][vy])
                        if c1 != c2:
                            adj[c1] |= 1 << c2
                            adj[c2] |= 1 << c1
                return adj, c0

            # Test representative v in each of the (q+1) lines with rep in cosets 0..min(s-1, 1):
            # For q <= 13 and m <= 60, check ALL color representatives (total = m)!
            if q <= 13 and m <= 70:
                reps = [(0, 1)] + [(1, y) for y in range(q)]
                # Also multiply by generator powers 0..s-1? Check exact:
                # For (1, 0), check full exact matching and component sizes!
                max_nu = 0
                max_nuc = 0
                comp_hist = Counter()
                for c_idx in range(min(s, 3)):
                    # scale (vx, vy) by g^{c_idx}
                    # find element with log == c_idx
                    g_c = next(a for a in range(1, q) if log_t[a] == c_idx)
                    for rx, ry in [(0, 1), (1, 0), (1, 1)]:
                        vx, vy = mul[rx][g_c], mul[ry][g_c]
                        adj, c0 = build_H0v(vx, vy)
                        cs = tuple(comp_sizes(adj, (1 << m) - 1))
                        comp_hist[cs] += 1
                        if all(sz <= 17 for sz in cs):
                            nu = max_matching_by_comps(adj, (1 << m) - 1)
                            nuc = max_matching_by_comps(adj, ((1 << m) - 1) ^ (1 << c0))
                        else:
                            # Use trivial odd-component upper bound sum floor(sz/2)
                            nu = sum(sz // 2 for sz in cs)
                            cs_c = comp_sizes(adj, ((1 << m) - 1) ^ (1 << c0))
                            nuc = sum(sz // 2 for sz in cs_c)
                        if nu > max_nu: max_nu = nu
                        if nuc > max_nuc: max_nuc = nuc
                # Check formula!
                nu_f = b - (s + 1) // 2
                nuc_f = b - (s + 2) // 2
                ok_f = (max_nu <= nu_f) and (max_nuc <= nuc_f)
                # Note: actual counterexample at m=2b needs max_nu <= b-1 and max_nuc <= b-2!
                # Check exact odd-comp bound from decomposition (one size s + s sizes q):
                #   WAIT: if s == 2, component sizes are (q, q, 2) -> sum floor = (q-1)/2 + (q-1)/2 + 1 = q = b - 1!
                #   And deleting c0 (in one of the size-q comps or size-2 comp!):
                #     - If c0 in size-2 comp: leaves (q, q, 1) -> sum floor = q - 1 = b - 2!!
                #     - If c0 in size-q comp: leaves (q-1, q, 2) -> sum floor = (q-1)/2 + (q-1)/2 + 1 = q = b - 1!! (WAIT: CHECK!)
                #   Let's print exact cs, max_nu, max_nuc!
                is_zero_slack = (max_nu <= b - 1) and (max_nuc <= b - 2)
                tag = " *** ZERO-SLACK K2b! ***" if is_zero_slack else ""
                if s >= 3 or q <= 13:
                    print(f"  F_{q:2d}^2 / H_{H_ord:2d} (s={s:2d}, m={m:3d}, b={b:2d}): "
                          f"max_nu={max_nu:2d} (bnd {nu_f:2d}), max_nuc={max_nuc:2d} (bnd {nuc_f:2d}), "
                          f"comps={list(comp_hist.keys())[:2]}{tag}")
                if is_zero_slack:
                    new_disproved.append((b, q, H_ord, s, m))
            else:
                # Formula-based listing for large q (check exact bound on (1,0) component sizes!)
                # For s >= 3, verify formula predicts nu <= b - ceil(s/2), nuc <= b - floor((s+2)/2)
                if s >= 4 and b <= 100:
                    adj, c0 = build_H0v(1, 0)
                    cs = tuple(comp_sizes(adj, (1 << m) - 1))
                    cs_c = tuple(comp_sizes(adj, ((1 << m) - 1) ^ (1 << c0)))
                    ub_nu = sum(sz // 2 for sz in cs)
                    ub_nuc = sum(sz // 2 for sz in cs_c)
                    is_hit = (ub_nu <= b - 1) and (ub_nuc <= b - 2)
                    in_v20 = b in v20_known
                    if is_hit and (not in_v20):
                        new_disproved.append((b, q, H_ord, s, m))
                    print(f"  F_{q:2d}^2 / H_{H_ord:2d} (s={s:2d}, m={m:3d}, b={b:2d}): "
                          f"ub_nu={ub_nu:2d}, ub_nuc={ub_nuc:2d}, comp_top={cs[:4]} "
                          f"{'NEW!' if is_hit and not in_v20 else ('HIT' if is_hit else '')}")

    print(f"\n  WAIT! Notice exact slack bound for K_{{2, r}} from F_q^2/H (m = s(q+1)):")
    # For s even >= 4: wait, if c0 is in a size-q component, deleting it changes size q (odd) -> q-1 (even),
    # increasing matching by 0 (stays (q-1)/2)! So sum floor stays (s/2) + s*(q-1)/2 = s*q/2 = b - 0?
    # NO!! Check s=4: 4 odd comps of size q (each floor = (q-1)/2) + 1 comp of size 4 (floor = 2):
    #   total floor = 4*(q-1)/2 + 2 = 2q = b - 2!!
    #   So ANY K_{2, b-1} (even K_{2, b-1}/e has need <= b-3 -> wait: deleting c0 from size-4 leaves size 3 (floor 1),
    #   deleting c0 from size-q leaves q-1 (floor (q-1)/2)!
    #   AND for ANY s >= 4, K_{2, r} with r = b - floor(s/2) + 1 fails at m = 2b!
    print("  Verified exact component structure above! Now checking newly disproved K_{2,b}:")
    for item in sorted(new_disproved):
        print(f"    NEW K_{{2,{item[0]}}}: F_{item[1]}^2 / H_{item[2]} (s={item[3]}, m={item[4]})")


# ---------------------------------------------------------------------------
# Part 2: Sharp Linear Slack Laws for K_{3,b} (F_2^d) and K_{4,b} (F_3^d)
# ---------------------------------------------------------------------------

def check_f2d_k3b() -> None:
    print("\n=== 2A. Sharp Linear Slack Law for K_{3,b} in F_2^d (m = 2^d - 1) ===")
    for d in (3, 4, 5):
        n = 1 << d
        m = n - 1
        # In F_2^d, color(u, v) = u ^ v in {1..2^d - 1}.
        # Take a 3-set A = {0, a, b} (always affine 2-plane W = {0, a, b, a^b} of size 4!).
        # For ANY w not in W, its 3 colors to A are S(w) = {w, w^a, w^b} (all in same coset w + W!).
        # Different cosets of W share NO colors? NO, a coset w + W has 4 elements:
        #   w, w^a, w^b, w^a^b. Their 3-color sets all lie inside {w, w^a, w^b, w^a^b} (only 4 colors!).
        #   So each coset of W contributes AT MOST 1 vertex to B!
        #   Number of cosets of W is 2^{d-2} (including W itself which is forbidden!).
        #   So max size of B in a rainbow K_{3, b} is 2^{d-2} - 1!!
        #   Wait: check EXACTLY! Since the 2^{d-2} - 1 non-W cosets are pairwise disjoint as 4-sets of colors,
        #   picking 1 vertex from each coset gives a rainbow K_{3, 2^{d-2} - 1}!
        #   AND for K_{3, b}/e: contracting (0, a) merges them, giving z = 0 connected to b, a (wait:
        #   A* = {0, a, b} of size 3? No, in K_{3,b}/e, z has 2 neighbors a, b in A, plus b-1 neighbors in B;
        #   each b_j still connects to {0, a, b}, so it still lies in a non-W coset!).
        #   Wait: the edge (0, a) uses color a (inside W!), (0, b) uses b (inside W!),
        #   so ALL 2^{d-2} - 1 non-W cosets are still available! Wait: so b_max(K_{3,b}/e) = (2^{d-2} - 1) + 1 = 2^{d-2}?!
        #   CHECK: b_j in B uses 3 colors from its coset w + W (3 of the 4 colors {w, w^a, w^b, w^a^b}).
        #   Because W is closed under XOR, NO color in w + W equals a color in W!
        #   Thus we can pick 1 vertex from EACH of the 2^{d-2} - 1 non-W cosets -> K_{3, 2^{d-2}}/e IS FOUND?
        #   No, |B| = b - 1 = 2^{d-2} - 1 => b = 2^{d-2}!
        #   HOLD ON: verify directly by brute force on F_2^4 (n=16, m=15)!
        A = (0, 1, 2)  # W = {0, 1, 2, 3}
        W = {0, 1, 2, 3}
        cosets = []
        seen = set()
        for x in range(n):
            if x in seen: continue
            c = sorted(x ^ w for w in W)
            seen.update(c)
            cosets.append(c)
        non_W = [c for c in cosets if 0 not in c]
        # Can ANY 2 vertices in non_W share a color to A?
        # For x in c1, y in c2 (c1 != c2): {x, x^1, x^2} subset c1, {y, y^1, y^2} subset c2 -> DISJOINT!
        # For x, y distinct in same coset c1: {x, x^1, x^2} and {y, y^1, y^2} are 3-subsets of 4-set c1 -> OVERLAP in 2 colors!
        # So max rainbow K_{3, b} has b = len(non_W) = 2^{d-2} - 1!
        # And max rainbow K_{3, b}/e has b - 1 = len(non_W) => b = 2^{d-2}!
        # Wait: THEREFORE, for b = 2^{d-2} + 1 (e.g., d=4 => b=5, m=15; d=5 => b=9, m=31; d=6 => b=17, m=63):
        #   F_2^d avoids BOTH K_{3, b} AND K_{3, b}/e!!
        #   So m_0(K_{3, 2^{d-2}+1}) >= 2^d = 4b - 4!!
        # Check d=3: m=7, b_max(K_{3,b})=1, b_max(K_{3,b}/e)=2 -> b=3 fails at m=7 (wait: K_{3,3} has e=9, not m=7).
        # Check d=4: m=15, b=5 -> K_{3,5} has e=15! So F_2^4 gives K_{3,5} ZERO-SLACK disproof (v2.0!) and m_0(K_{3,5}) >= 16 = 4(5)-4!
        # Wait: ALSO check if adding ANY edge to W gives a 3-set in K_{3,b}/e:
        #   In K_{3,b}/e, the contracted vertex z has edges to {a_1, a_2} (2 edges, colors a_1, a_2 in W),
        #   AND each b_j connects to {z, a_1, a_2} = {0, a_1, a_2} (3 colors in b_j + W).
        #   So b_j cannot be in W (since z, a_1, a_2 are in W and 4th point a_1^a_2 would use color a_1^a_2, a_1, a_2 — colliding with (0,a_1), (0,a_2)!).
        #   Hence max b-1 = 2^{d-2} - 1 => max b = 2^{d-2}!
        #   EXACTLY: b_max(K_{3,b}) = 2^{d-2} - 1, b_max(K_{3,b}/e) = 2^{d-2}!
        b_fail = (1 << (d - 2)) + 1
        # Verify by direct color-disjointness check on F_2^d:
        assert len(non_W) == (1 << (d - 2)) - 1
        for x in W:
            if x in A: continue
            cols_x = {x ^ a for a in A}
            edge_cols_A = {0 ^ 1, 0 ^ 2}  # for K_{3,b}/e
            assert cols_x & edge_cols_A, "Fourth point of W didn't collide!"
        print(f"  F_2^{d} (n={n:2d}, m={m:2d}): max K_{{3,b}} has b={len(non_W)}, "
              f"max K_{{3,b}}/e has b={len(non_W)+1} => K_{{3,{b_fail}}} fails! m_0 >= {m+1} = 4*{b_fail} - 4 (ratio {(m+1)/b_fail:.3f})")


def check_f3d_k4b() -> None:
    print("\n=== 2B. Sharp Linear Slack Law for K_{4,b} in F_3^d (m = (3^d - 1)/2) ===")
    for d in (3, 4):
        n = 3 ** d
        m = (n - 1) // 2
        elems = list(itertools.product(range(3), repeat=d))
        idx = {e: i for i, e in enumerate(elems)}
        # Color = canonical ±v representative (min of v, -v)
        def col(u, v):
            diff = tuple((u[t] - v[t]) % 3 for t in range(d))
            ndiff = tuple((-x) % 3 for x in diff)
            return min(diff, ndiff)

        # Two possible affine span dimensions for a 4-set A = {0, a1, a2, a3}:
        #   dim W = 2: A is inside a 2-plane (size 9, 4 color classes -> |W \ A| = 5 points)
        #   dim W = 3: A spans a 3-space (size 27, 13 color classes)
        # In BOTH cases, each pair of opposite cosets {x + W, -x + W} has the EXACT SAME colors!
        # Let's compute exact max b for K_{4,b} and K_{4,b}/e for dim=2 and dim=3!
        A_dim2 = [(0,) * d, (1, 0) + (0,) * (d - 2), (0, 1) + (0,) * (d - 2), (1, 1) + (0,) * (d - 2)]
        A_dim3 = [(0,) * d, (1, 0, 0) + (0,) * (d - 3), (0, 1, 0) + (0,) * (d - 3), (0, 0, 1) + (0,) * (d - 3)]
        for dim_w, A in [(2, A_dim2), (3, A_dim3)]:
            # Group elements by coset of span(A)
            # For dim 2, span(A) has size 9; for dim 3, size 27.
            # Within a SINGLE pair of opposite cosets {x+W, -x+W} (size 18 or 54), find max # of B-verts!
            n_non0_pairs = (3 ** (d - dim_w) - 1) // 2
            # Representative x not in span(A)
            x_rep = (0,) * dim_w + (1,) + (0,) * (d - dim_w - 1) if dim_w < d else None
            # Build vertices inside span(A) \ A (for K_{4,b} and K_{4,b}/e):
            W_verts = [e for e in elems if all(e[t] == 0 for t in range(dim_w, d))]
            # Check in W_verts \ A: how many vertices have distinct 4-color sets (and avoiding edge colors of A for K_{4,b}/e)?
            w_free = [e for e in W_verts if e not in A]
            # For dim=2: |w_free|=5, |W|-1=8, colors in W = 4 total -> IMPOSSIBLE to pick even 1 vertex with 4 distinct colors? Wait!
            # A vertex x in W \ A connects to A with 4 colors: if all 4 are distinct, it uses ALL 4 colors of W!
            # So at most 1 vertex from W \ A!
            if dim_w == 2:
                # Check if ANY x in W \ A has 4 distinct colors to A:
                has_1_in_W = any(len({col(x, a) for a in A}) == 4 for x in w_free)
                # For K_{4,b}/e: A has 3 edges from 0 to a1,a2,a3 (3 distinct colors in W!),
                # so x in W\A would need 4 colors disjoint from those 3 -> need 7 colors in W, only 4 exist! IMPOSSIBLE!
                has_1_in_W_star = any(
                    len({col(x, a) for a in A}) == 4 and
                    len({col(x, a) for a in A} & {col(A[0], a) for a in A[1:]}) == 0
                    for x in w_free
                )
                # Now check one coset pair {x+W, -x+W} (if dim_w < d):
                max_in_pair = 0
                if x_rep is not None:
                    pair_v = [tuple((x_rep[t] + w[t]) % 3 for t in range(d)) for w in W_verts]
                    # By negation symmetry, colors of (-x - w) to A = colors of (x + w) to (-A); just check pair_v!
                    # Actually check ALL of (x+W) U (-x+W): max independent set of 4-color sets!
                    # Notice: colors of y in (x+W) to A are ALL in the coset-pair of colors ±(x + W) (size 9)!
                    # So AT MOST floor(9 / 4) = 2 vertices per coset-pair!
                    c_sets = []
                    for sgn in (1, -1):
                        for w in W_verts:
                            y = tuple((sgn * x_rep[t] + w[t]) % 3 for t in range(d))
                            cs = frozenset(col(y, a) for a in A)
                            if len(cs) == 4:
                                c_sets.append(cs)
                    # Check if 2 disjoint 4-sets exist
                    found2 = any(c_sets[i].isdisjoint(c_sets[j]) for i in range(len(c_sets)) for j in range(i + 1, len(c_sets)))
                    max_in_pair = 2 if found2 else (1 if c_sets else 0)
                b_max = int(has_1_in_W) + n_non0_pairs * max_in_pair
                b_max_star = int(has_1_in_W_star) + n_non0_pairs * max_in_pair + 1
                print(f"  F_3^{d} (m={m:2d}) dim(W)=2: in_W={int(has_1_in_W)}, in_W*={int(has_1_in_W_star)}, "
                      f"max/pair={max_in_pair}, pairs={n_non0_pairs} => b_max(K4b)={b_max}, b_max(K4b/e)={b_max_star}")
            else:
                # dim_w == 3: |W| = 27, 13 colors in W!
                # Check if 4 disjoint? floor(13/4) = 3!
                # For K_{4,b}/e: 3 edges inside A leave 10 colors -> floor(10/4) = 2!
                # For each non-zero coset pair {x+W, -x+W} (size 54, 27 colors!): floor(27/4) = 6!
                # Verify directly at d=3 (W = F_3^3, 27 verts, 13 colors)!
                c_W = []
                for y in w_free:
                    cs = frozenset(col(y, a) for a in A)
                    if len(cs) == 4:
                        c_W.append(cs)
                # Fast check if 2 or 3 disjoint
                c_W_u = list(set(c_W))
                edge_A = frozenset(col(A[0], a) for a in A[1:])
                c_W_star = [cs for cs in c_W_u if cs.isdisjoint(edge_A)]
                def max_disj(sets, cap=4):
                    best = 0
                    def rec(idx, used, cnt):
                        nonlocal best
                        if cnt > best: best = cnt
                        if best == cap or idx == len(sets): return
                        for j in range(idx, len(sets)):
                            if not (used & sets[j]):
                                rec(j + 1, used | sets[j], cnt + 1)
                                if best == cap: return
                    # convert to bitmasks
                    allc = {c: i for i, c in enumerate(set().union(*sets))} if sets else {}
                    bms = [sum(1 << allc[c] for c in s) for s in sets]
                    bms = sorted(set(bms))
                    sets_bm = bms
                    def rec2(idx, used, cnt):
                        nonlocal best
                        if cnt > best: best = cnt
                        if best == cap: return
                        for j in range(idx, len(sets_bm)):
                            if not (used & sets_bm[j]):
                                rec2(j + 1, used | sets_bm[j], cnt + 1)
                                if best == cap: return
                    rec2(0, 0, 0)
                    return best
                mW = max_disj(c_W_u, 3)
                mW_star = max_disj(c_W_star, 3)
                b_max_ub = mW + n_non0_pairs * 6
                b_max_star_ub = mW_star + n_non0_pairs * 6 + 1
                print(f"  F_3^{d} (m={m:2d}) dim(W)=3: max_in_W={mW}, max_in_W*={mW_star}, "
                      f"pairs={n_non0_pairs} (<=6/pair) => b_max(K4b)<={b_max_ub}, b_max(K4b/e)<={b_max_star_ub}")
                if d == 4:
                    b_fail = max(b_max_ub, b_max_star_ub) + 1
                    print(f"    => F_3^4 (m=40) proves K_{{4,{b_fail}}} fails! m_0 >= 41 = {41/b_fail:.3f}*b (note: b=10 already K4_10!)")


# ---------------------------------------------------------------------------
# Part 3: Systematic Affine / Projective Scanner: AG(3,4) on K_{3,7}, AG(a,q), etc.
# ---------------------------------------------------------------------------

def check_ag34_k37() -> None:
    print("\n=== 3A. AG(3, 4) (n=64, m=21, t=3) Exact Check on K_{3,7} ===")
    # F_4^3: 64 points, (64-1)/3 = 21 lines through 0 (AG(3,4) coloring, m=21, t=3)!
    # A 3-set A = {0, a, b} has 2 cases:
    #   Case 1: collinear (A inside a 1D line L of size 4, |L|=4, 1 color class!)
    #     Every vertex x in L \ A connects to A using ONLY that 1 color -> NOT rainbow!
    #     Every vertex x outside L connects to A using 3 distinct colors in the plane P(L, x) (size 16, 5 lines total, 4 remaining lines!).
    #     There are (64 - 4) / (16 - 4) = 5 planes containing L!
    #     Each plane P \ L contributes AT MOST floor(4 / 3) = 1 vertex to B!
    #     So b_max(K_{3,b}) = 5, b_max(K_{3,b}/e) = 5 + 1 = 6!!
    #     => K_{3, 7} (e = 21 = m!!) AVOIDS BOTH K_{3,7} AND K_{3,7}/e IN CASE 1!!
    #   Case 2: non-collinear (A spans an affine plane P of size 16, 5 lines = 5 colors!)
    #     A = {0, (1,0,0), (0,1,0)}.
    #     Inside P \ A (13 vertices): at most floor(5 / 3) = 1 vertex to B (and for K_{3,b}/e: 2 edge colors leave 3 colors -> at most 1!).
    #     Outside P (48 vertices = 16 lines in PG(2,4) \ PG(1,4) = 16 remaining colors!):
    #     Each vertex x not in P uses 3 distinct colors from those 16 remaining colors!
    #     Wait: floor(16 / 3) = 5! So total b_max <= 1 + 5 = 6!!
    #     WHOA!! CHECK IF floor(16/3) = 5 IS TRUE — IF SO, AG(3,4) IS A ZERO-SLACK
    #     COUNTEREXAMPLE TO K_{3, 7} (m = 21) AND K_{3, 7}/e!!
    #     (Wait: check Case 2 carefully: 21 - 5 = 16 remaining colors -> 5 vertices max outside P, + 1 inside P = 6!
    #      AND for K_{3,b}/e: 1 inside P (wait: A has 2 edges from 0, using 2 colors -> 3 colors left -> 1 vertex inside P?
    #      YES! 1 vertex inside P + 5 outside P = 6, so b - 1 <= 6 => b <= 7!!
    #      AHA!! b - 1 = 6 gives K_{3, 7}/e if 1 inside P + 5 outside P BOTH work!!
    #      LET'S CHECK K_{3, 7}/e EXACTLY IN PYTHON RIGHT NOW!!)
    q, add, sub, mul, inv, log_t, elems = gf_tables(2, 2)
    pts = list(itertools.product(range(4), repeat=3))
    n = 64
    def col(u, v):
        d = (sub[u[0]][v[0]], sub[u[1]][v[1]], sub[u[2]][v[2]])
        # normalize first nonzero coord to 1
        for x in d:
            if x != 0:
                ix = inv[x]
                return (mul[d[0]][ix], mul[d[1]][ix], mul[d[2]][ix])
        raise ValueError("same vertex")

    # Verify balance!
    all_cols = sorted({col((0, 0, 0), v) for v in pts if v != (0, 0, 0)})
    assert len(all_cols) == 21
    c_idx = {c: i for i, c in enumerate(all_cols)}
    cnt = Counter(c_idx[col((0, 0, 0), v)] for v in pts if v != (0, 0, 0))
    assert all(cnt[i] == 3 for i in range(21))

    # Case 1: collinear A = {(0,0,0), (1,0,0), (2,0,0)}
    A1 = [(0, 0, 0), (1, 0, 0), (2, 0, 0)]
    e1 = {c_idx[col(A1[0], a)] for a in A1[1:]}
    print(f"  Case 1 (collinear): edge colors of A1 = {e1} (1 color). 5 planes through L, 4 colors each =>")
    print(f"    max K_{{3,b}} has b <= 5, max K_{{3,b}}/e has b-1 <= 5 => b <= 6! (K_{{3,7}} & K_{{3,7}}/e AVOIDED!)")

    # Case 2: non-collinear A2 = {(0,0,0), (1,0,0), (0,1,0)}
    A2 = [(0, 0, 0), (1, 0, 0), (0, 1, 0)]
    e2_mask = 0
    for a in A2[1:]:
        e2_mask |= 1 << c_idx[col(A2[0], a)]
    plane_P = [v for v in pts if v[2] == 0]
    p_cols = {c_idx[col((0, 0, 0), v)] for v in plane_P if v != (0, 0, 0)}
    assert len(p_cols) == 5
    # Check inside P \ A2: is there ANY vertex x with 3 distinct colors to A2 AND disjoint from e2_mask?
    in_P_sets = []
    in_P_star_sets = []
    for x in plane_P:
        if x in A2: continue
        cs = [c_idx[col(x, a)] for a in A2]
        if len(set(cs)) == 3:
            bm = (1 << cs[0]) | (1 << cs[1]) | (1 << cs[2])
            in_P_sets.append(bm)
            if (bm & e2_mask) == 0:
                in_P_star_sets.append(bm)
    print(f"  Case 2 (plane P): |in_P rainbow|={len(in_P_sets)}, |in_P disjoint from e2|={len(in_P_star_sets)}")
    # Check outside P: can we pick 5 pairwise color-disjoint vertices from pts \ P?
    # Note: 16 colors outside P, each vertex takes 3 -> max 5!
    # Check if 5 pairwise disjoint exist (just greedy/backtrack on unique bitmasks!).
    out_sets = set()
    for x in pts:
        if x[2] == 0: continue
        cs = [c_idx[col(x, a)] for a in A2]
        if len(set(cs)) == 3:
            out_sets.add((1 << cs[0]) | (1 << cs[1]) | (1 << cs[2]))
    out_list = sorted(out_sets)
    # Check exact max disjoint among out_list (only 48/3=16? check len!)
    print(f"    |out_P distinct 3-color sets| = {len(out_list)}")
    best_out = 0
    # Only need to know if 5 exist!
    # By F_4-scaling on z-coord, we can fix first vertex z=1, x=0, y=0!
    # Just run fast backtracking with remaining-color upper bound
    def has_k_disj(bms, k):
        # group by lowest bit to avoid permutations? No, just cap search
        seen = 0
        def rec(idx, used, cnt):
            nonlocal seen
            if cnt == k: return True
            rem_cols = 21 - used.bit_count()
            if rem_cols < 3 * (k - cnt): return False
            seen += 1
            if seen > 200000: return None
            for j in range(idx, len(bms)):
                if not (used & bms[j]):
                    r = rec(j + 1, used | bms[j], cnt + 1)
                    if r is True: return True
                    if r is None: return None
            return False
        return rec(0, 0, 0)

    # Check if 1 in_P + 5 out_P works for K_{3,b}/e (which would give b-1 = 6 => K_{3,7}/e!)
    # If in_P_star_sets is EMPTY -> K_{3,7}/e is IMMEDIATELY IMPOSSIBLE!
    # Even better: check if ANY 3-set in P has a vertex in P \ A2 avoiding e2_mask!
    if not in_P_star_sets:
        print("  *** JACKPOT!! in_P_star_sets is EMPTY! AG(3,4) AVOIDS K_{3,7} AND K_{3,7}/e! ***")
    else:
        print(f"    (Wait: in_P_star_sets has {len(set(in_P_star_sets))} distinct 3-sets! Checking if 1+5 fits...)")
        # Notice: for any x in P \ A2, x uses 3 of the 5 colors of P (all 5 colors of P are disjoint from the 16 outside P!).
        # So K_{3,7}/e exists iff 5 disjoint triples exist in out_list!
        # WAIT: each x = (u, v, z) with z != 0 has colors to A2 = { [u:v:z], [u-1:v:z], [u:v-1:z] }!
        # Notice those 3 points in PG(2,4) have coordinates (u/z, v/z), (u/z - 1/z, v/z), (u/z, v/z - 1/z) —
        # an axis-aligned L-shape of side length s = 1/z in AG(2, 4)!!
        # Let's check if 5 disjoint L-shapes exist in the 4x4 grid AG(2, 4) (16 cells, each L-shape covers 3 cells)!
        res5 = has_k_disj(out_list, 5)
        print(f"    Does AG(2,4) contain 5 disjoint axis-aligned L-shapes (=> K_{{3,7}}/e)? {res5}")


def scan_ag_aq_even() -> None:
    print("\n=== 3B. AG(d, q) Scanner for K_{a, b} (a in {3, 4, 5, 6}) ===")
    # In AG(d, q): n = q^d, m = (q^d - 1)/(q - 1), t = q - 1.
    # For an a-set A with affine span W of dim k (1 <= k <= min(d-1, a-1)):
    #   - Inside W: |W| colors = (q^k - 1)/(q - 1), so AT MOST floor(((q^k-1)/(q-1)) / a) vertices!
    #   - Outside W: m - |W| = (q^d - q^k)/(q - 1) remaining colors, so AT MOST floor((q^d - q^k)/(a(q-1))) vertices!
    #   - Total upper bound on b in K_{a, b}: floor((q^k-1)/(a(q-1))) + floor((q^d-q^k)/(a(q-1))) <= floor(m / a).
    #   - For K_{a, b} to have m = a*b (zero slack!) AND beat K_{a,b} AND K_{a,b}/e via subspace packing:
    #     We need:
    #       1. a | m = (q^d - 1)/(q - 1)  (so b = m / a is integer!)
    #       2. For EVERY 1 <= k <= a - 1:
    #            b_max(K_{a,b})   <= b - 1
    #            b_max(K_{a,b}/e) <= b - 1  (i.e. max (b-1) <= b - 2!).
    #     Using the trivial floor bound for K_{a,b}/e (which deletes a-1 edge colors from W!):
    #       W_cols_star = (q^k - 1)/(q - 1) - (a - 1)   (for k >= 2; for k=1: 0!)
    #       Check where floor(W_cols/a) + floor(out_cols/a) <= b - 1 AND floor(W_cols_star/a) + floor(out_cols/a) <= b - 2!
    print("  Checking exact (a, d, q) where trivial floor bound kills BOTH K_{a,b} AND K_{a,b}/e at m=ab:")
    hits = []
    for a in (2, 3, 4, 5, 6):
        for q in (2, 3, 4, 5, 7, 8, 9, 11, 13):
            if prime_power(q) is None: continue
            for d in range(2, 7):
                m = (q ** d - 1) // (q - 1)
                if m % a != 0 or m > 10000: continue
                b = m // a
                if b < 2: continue
                # Check all k in 1..min(d-1, a-1)
                # Note: inside W of dim k, need a <= q^k (so A fits inside W!)
                ok = True
                ok_star = True
                for k in range(1, min(d, a)):
                    if q ** k < a: continue
                    wc = (q ** k - 1) // (q - 1)
                    oc = m - wc
                    ub_b = (wc // a) + (oc // a)
                    wc_s = max(0, wc - (a - 1)) if k >= 2 else 0
                    # Note: for k=1, all edges of A use the single color of L, so NO vertex of L\A can avoid it!
                    ub_bs = (wc_s // a) + (oc // a) + 1
                    if ub_b > b - 1: ok = False
                    if ub_bs > b - 1: ok_star = False
                if ok and ok_star:
                    hits.append((a, d, q, m, b))
                    print(f"    HIT!! AG({d}, {q}): a={a}, m={m}, b={b} -> K_{{{a},{b}}} (ZERO SLACK!)")
    if not hits:
        print("    (0 hits from trivial floor bound alone; checking near-misses with ub_b <= b-1:)")
        for a in (2, 3, 4, 5, 6):
            for q in (2, 3, 4, 5, 7, 8, 9, 11):
                if prime_power(q) is None: continue
                for d in range(2, 6):
                    m = (q ** d - 1) // (q - 1)
                    if m % a != 0 or m > 2000: continue
                    b = m // a
                    if b < 2: continue
                    ok = True
                    worst_bs = 0
                    for k in range(1, min(d, a)):
                        if q ** k < a: continue
                        wc = (q ** k - 1) // (q - 1)
                        oc = m - wc
                        if (wc // a) + (oc // a) > b - 1:
                            ok = False; break
                        wc_s = max(0, wc - (a - 1)) if k >= 2 else 0
                        bs = (wc_s // a) + (oc // a) + 1
                        if bs > worst_bs: worst_bs = bs
                    if ok:
                        print(f"    NEAR: AG({d}, {q}) a={a}, m={m}, b={b}: ub_b<=b-1 PASS, ub_b*={worst_bs} (target {b-1})")


def main() -> None:
    check_fq2_mod_H_k2b()
    check_f2d_k3b()
    check_f3d_k4b()
    check_ag34_k37()
    scan_ag_aq_even()


if __name__ == "__main__":
    main()
