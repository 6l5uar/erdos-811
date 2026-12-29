#!/usr/bin/env python3
"""
Wave 7 Probe — Front C3 (Non-Abelian Cayley Groups for K_{2,4}, K_{2,5}, K_{3,3}):
  1. Frobenius group C_7 |> C_3 (order 21, m=10, t=2) for K_{2,5} (and K_{2,5}/e)
  2. Frobenius group C_19 |> C_3 (order 57, m=8, t=7) for K_{2,4} (and K_{2,4}/e)
  3. Frobenius group C_11 |> C_5 (order 55, m=9, t=6) for K_{3,3} (and K_{3,3}/e)
  4. Order-27 Heisenberg group (F_3^3 non-abelian) & Dihedral D_25 (order 50) checks.
All exact group arithmetic in pure Python, < 30s total.
"""

from __future__ import annotations

import itertools
import random


def make_frobenius(p: int, q: int, a: int):
    """Build Frobenius group G = C_p |> C_q where generator of C_q acts as x -> a*x (mod p).
    Elements: (x, y) in Z_p x Z_q.
    Multiplication: (x1, y1) * (x2, y2) = ((x1 + a^y1 * x2) % p, (y1 + y2) % q).
    Inverse: (x, y)^{-1} = ((-a^{-y} * x) % p, (-y) % q).
    """
    assert pow(a, q, p) == 1 and a % p != 1
    pows = [pow(a, y, p) for y in range(q)]
    elems = [(x, y) for x in range(p) for y in range(q)]
    idx = {e: i for i, e in enumerate(elems)}
    n = len(elems)
    inv = [0] * n
    mul = [[0] * n for _ in range(n)]
    diff = [[0] * n for _ in range(n)]  # u^{-1} * v
    for i, (x1, y1) in enumerate(elems):
        iy = (-y1) % q
        ix = (-pows[iy] * x1) % p
        inv[i] = idx[(ix, iy)]
        for j, (x2, y2) in enumerate(elems):
            mul[i][j] = idx[((x1 + pows[y1] * x2) % p, (y1 + y2) % q)]
    for i in range(n):
        ii = inv[i]
        for j in range(n):
            diff[i][j] = mul[ii][j]
    # Undirected edge classes: {g, g^{-1}} for g != id (0)
    pairs = []
    seen = set([0])
    for g in range(1, n):
        if g in seen:
            continue
        ig = inv[g]
        if ig == g:
            pairs.append((g,))
            seen.add(g)
        else:
            pairs.append((g, ig))
            seen.add(g)
            seen.add(ig)
    return n, mul, inv, diff, pairs, elems


def max_rainbow_K2b_and_star(col_of_g: list[int], n: int, diff: list[list[int]]):
    """For a Cayley edge-coloring col(u, v) = col_of_g[u^{-1} * v] (symmetric, col_of_g[0]=-1):
    By left-transitivity, every K_{2,b} maps to A = {0, v} for some v != 0!
    Check ALL v in 1..n-1:
      - K_{2,b}: vertices u not in {0, v} with col(0,u) != col(v,u) and all 2b colors distinct.
      - K_{2,b}/e: merged vertex w* = 0, remaining A = {v}, B = {u_1..u_{b-1}}
        with {col(0, v)} U {col(0, u_j), col(v, u_j)} all distinct!
    WAIT: Exact max b is hard if huge, so compute exact greedy/backtrack to test if b >= target!
    """
    pass


def has_rainbow_K2b(col_of_g: list[int], n: int, diff: list[list[int]], m: int, b: int, check_star: bool = False) -> bool:
    """Exact decision: does the Cayley coloring contain a rainbow K_{2,b} (or K_{2,b}/e if check_star)?"""
    for v in range(1, n):
        c0v = col_of_g[v]
        # Candidate pairs (c1, c2) of colors for u in V \ {0, v}
        # Notice multiple u can give the same unordered pair {c1, c2} — we only need to pick at most 1 u per pair!
        pair_set = set()
        for u in range(1, n):
            if u == v:
                continue
            c1 = col_of_g[u]
            c2 = col_of_g[diff[v][u]]
            if c1 == c2:
                continue
            if check_star and (c1 == c0v or c2 == c0v):
                continue
            p = (c1, c2) if c1 < c2 else (c2, c1)
            pair_set.add(p)
        target = b - 1 if check_star else b
        if len(pair_set) < target:
            continue
        # Fast matching check! Is there a matching of size >= target in the color graph on m vertices?
        adj = [0] * m
        for c1, c2 in pair_set:
            adj[c1] |= 1 << c2
            adj[c2] |= 1 << c1
        if check_star:
            # Colors already forbidden: c0v
            for c in range(m):
                adj[c] &= ~(1 << c0v)
            adj[c0v] = 0
        # Backtracking max matching (m <= 10 -> instant!)
        # Actually, greedily pick min-degree vertex or simple branch-and-bound:
        edges = list(pair_set)
        if check_star:
            edges = [(c1, c2) for c1, c2 in edges if c1 != c0v and c2 != c0v]
        if len(edges) < target:
            continue
        # Simple max matching using Blossom? For m <= 10, exact matching DP over bitmask (2^10 = 1024) is INSTANT!
        # Wait: exact max matching on m <= 10 via memoized recursion on used_mask:
        # Actually, iterate pairs (a, b) with bitmask of matched vertices!
        full = (1 << m) - 1
        found = False
        # Just use augmenting path matching (standard Kuhn? No, general graph -> exact bitmask DP on vertices!).
        # dp[mask] = True if `mask` has a perfect matching? Even faster:
        # Since target <= 5, just check combinations? Better: DFS matching on vertex order with pruning.
        deg = [adj[c].bit_count() for c in range(m)]
        avail = [c for c in range(m) if deg[c] > 0]
        if len(avail) < 2 * target:
            continue
        def dfs(idx: int, used: int, matched: int) -> bool:
            if matched >= target:
                return True
            if idx == len(avail):
                return False
            # remaining vertices upper bound
            rem_v = 0
            for j in range(idx, len(avail)):
                if not ((used >> avail[j]) & 1):
                    rem_v += 1
            if matched + rem_v // 2 < target:
                return False
            u = avail[idx]
            if (used >> u) & 1:
                return dfs(idx + 1, used, matched)
            # Option 1: match u with some free neighbor w > u
            nbrs = adj[u] & ~used
            while nbrs:
                lsb = nbrs & -nbrs
                w = lsb.bit_length() - 1
                if dfs(idx + 1, used | (1 << u) | lsb, matched + 1):
                    return True
                nbrs ^= lsb
            # Option 2: leave u unmatched
            return dfs(idx + 1, used, matched)
        if dfs(0, 0, 0):
            return True
    return False


def has_rainbow_K33(col_of_g: list[int], n: int, diff: list[list[int]], m: int) -> bool:
    """Exact decision: does the Cayley coloring contain a rainbow K_{3,3}?
    Fix A_0 = 0, try all pairs (A_1, A_2) with 1 <= A_1 < A_2 < n (C(54,2)=1431 for n=55).
    Wait: for each triple A = (0, A_1, A_2), find all B-vertices u with 3 distinct colors to A
    (using disjoint subsets of 3 colors from the m=9 colors!).
    """
    for a1 in range(1, n):
        for a2 in range(a1 + 1, n):
            # Collect all distinct 3-color masks of vertices u != 0, a1, a2
            masks = []
            seen_mk = 0
            seen_set = set()
            for u in range(1, n):
                if u == a1 or u == a2:
                    continue
                c0 = col_of_g[u]
                c1 = col_of_g[diff[a1][u]]
                if c1 == c0:
                    continue
                c2 = col_of_g[diff[a2][u]]
                if c2 == c0 or c2 == c1:
                    continue
                mk = (1 << c0) | (1 << c1) | (1 << c2)
                if mk not in seen_set:
                    seen_set.add(mk)
                    masks.append(mk)
            if len(masks) < 3:
                continue
            # Check for 3 pairwise disjoint masks (exact! m=9 so 3 disjoint 3-masks partition all 9 colors!)
            full = (1 << m) - 1
            for i in range(len(masks)):
                m1 = masks[i]
                for j in range(i + 1, len(masks)):
                    if m1 & masks[j]:
                        continue
                    m12 = m1 | masks[j]
                    if (full ^ m12) in seen_set:
                        return True
    return False


def probe_group(name: str, p: int, q: int, a: int, m: int, b: int, is_k33: bool = False, trials: int = 3000):
    n, mul, inv, diff, pairs, elems = make_frobenius(p, q, a)
    print(f"\n=== {name} (n={n}, m={m}, #inv-pairs={len(pairs)}, pairs sizes={sorted({len(x) for x in pairs})}) ===")
    # A balanced m-coloring assigns each color c in 0..m-1 total degree t = (n-1)/m!
    t = (n - 1) // m
    assert t * m == n - 1
    ones = [i for i, pr in enumerate(pairs) if len(pr) == 1]
    twos = [i for i, pr in enumerate(pairs) if len(pr) == 2]
    print(f"  t={t}, #singletons={len(ones)}, #size2={len(twos)}")
    if len(ones) == 0 and t % 2 != 0:
        print("  Impossible: odd t with no involutions!")
        return
    # Also check canonical automorphism-invariant colorings (if orbits of C_q or C_p fit!)
    # For C_p |> C_q, note that conjugation/left-mul by C_q permutes the pairs!
    # Check random balanced partitions of pairs into m colors of size t!
    rng = random.Random(20261229 + n + m)
    hits_H = 0
    hits_both = 0
    best_H = 0
    for tr in range(trials):
        col_of_g = [-1] * n
        # Assign random pairs of size 2 (each color gets t//2 of them; if t odd, 1 singleton each!)
        perm_twos = twos[:]
        rng.shuffle(perm_twos)
        perm_ones = ones[:]
        rng.shuffle(perm_ones)
        ok = True
        idx2 = 0
        idx1 = 0
        for c in range(m):
            need = t
            if need % 2 == 1:
                if idx1 >= len(perm_ones):
                    ok = False
                    break
                for g in pairs[perm_ones[idx1]]:
                    col_of_g[g] = c
                idx1 += 1
                need -= 1
            for _ in range(need // 2):
                if idx2 >= len(perm_twos):
                    ok = False
                    break
                for g in pairs[perm_twos[idx2]]:
                    col_of_g[g] = c
                idx2 += 1
        if not ok:
            print("  Cannot partition pairs evenly into colors of size t!")
            return
        if is_k33:
            if not has_rainbow_K33(col_of_g, n, diff, m):
                hits_H += 1
                print(f"  *** FOUND RAINBOW K_{{3,3}}-FREE CAYLEY COLORING on {name} at trial {tr}! ***")
                print("  col_of_g:", col_of_g)
                return
        else:
            if not has_rainbow_K2b(col_of_g, n, diff, m, b, check_star=False):
                hits_H += 1
                if not has_rainbow_K2b(col_of_g, n, diff, m, b, check_star=True):
                    hits_both += 1
                    print(f"  *** JACKPOT!! FOUND (K_{{2,{b}}}, K_{{2,{b}}}/e)-FREE CAYLEY COLORING on {name} at trial {tr}! ***")
                    print("  col_of_g:", col_of_g)
                    return
    print(f"  Done {trials} random trials: H-free={hits_H}, (H, H*)-free={hits_both}")


def main():
    # 1. C_7 |> C_3 (order 21, m=10, t=2) for K_{2,5}
    probe_group("Frob C_7 |> C_3", 7, 3, 2, m=10, b=5, trials=4000)
    # 2. C_19 |> C_3 (order 57, m=8, t=7) — odd t with 0 involutions -> impossible! Test order 17*3=51 (not 1 mod 8),
    #    test C_19 |> C_3 -> check if order 57 has involutions (no, odd order!).
    #    So test C_5 |> C_4 (20, no), C_17 |> C_4 (68, no), **C_11 |> C_5 (55, m=9, t=6)** for K_{3,3}!
    probe_group("Frob C_11 |> C_5", 11, 5, 3, m=9, b=3, is_k33=True, trials=2000)
    # 3. Also test **C_7 |> C_3** (order 21, m=10) for K_{2,4} (wait m=10 > 8, just diagnostic)
    # 4. **C_13 |> C_3** (order 39, m=19? no) -> **C_13 |> C_4** (52, no), **C_9? No, C_11 |> C_3? No, C_19 |> C_3 (57, m=8)** ->
    #    Wait: for m=8, t must be even (odd order group has NO involutions!), so n = 16k + 1:
    #      k=1: n=17 (prime, cyclic)
    #      k=2: n=33 (C_11 |> C_3? 3 | 10 no!)
    #      k=3: n=49 (non-abelian? no, p^2 abelian)
    #      k=4: n=65 (5 | 12 no!)
    #      k=5: n=81 (Heisenberg / extraspecial order 81, exponent 3! Wait: m=8, t=10 -> ALL pairs size 2, 40 pairs!)
    #      k=6: n=97 (prime)
    #      k=7: n=113 (prime)
    #      k=8: n=129 (C_43 |> C_3! 3 | 42 YES! m=8, t=16!)
    probe_group("Frob C_43 |> C_3", 43, 3, 6, m=8, b=4, trials=500)
    # 5. For K_{2,5} (m=10, t even => n = 20k + 1):
    #      k=1: n=21 (C_7 |> C_3 — tested above!)
    #      k=2: n=41 (prime)
    #      k=3: n=61 (prime)
    #      k=4: n=81 (m=10, t=8)
    #      k=5: n=101 (prime)
    #      k=6: n=121 (11^2)
    #      k=8: n=161 (C_23 |> C_7? 7 | 22 no!)
    #      k=10: n=201 (C_67 |> C_3! 3 | 66 YES! m=10, t=20!)
    # 6. Check **Heisenberg group of order 27** (exponent 3) — m=9? No, 26 not div by 9!
    #    Check **C_7 |> C_3** (order 21, m=10) **EXACT** deterministic structured colorings:
    #    Note C_7 |> C_3 has 10 pairs: 3 from C_7 (size 2), and 7 from cosets (size 2).
    #    Actually check **non-abelian order 81** (Heisenberg-like? Wait: Z_3^2 |> Z_9 or Z_3^3 |> Z_3) —
    #    In fact, check **Heisenberg mod 3 x Z_3** (order 81, exponent 3) for **K_{2,4} (m=8, t=10)**!
    print("\n=== Heisenberg_3 x C_3 (order 81, non-abelian exp 3, m=8, t=10) for K_{2,4} ===")
    elems = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 81
    inv = [0] * n
    diff = [[0] * n for _ in range(n)]
    for i, (a1, b1, c1, d1) in enumerate(elems):
        # Heis_3: (a,b,c)*(a',b',c') = (a+a', b+b', c+c'+a*b') mod 3
        ia, ib, ic, id_ = (-a1) % 3, (-b1) % 3, (-c1 + a1 * b1) % 3, (-d1) % 3
        inv[i] = idx[(ia, ib, ic, id_)]
        for j, (a2, b2, c2, d2) in enumerate(elems):
            diff[i][j] = idx[((ia + a2) % 3, (ib + b2) % 3, (ic + c2 + ia * b2) % 3, (id_ + d2) % 3)]
    pairs = []
    seen = {0}
    for g in range(1, n):
        if g in seen: continue
        ig = inv[g]
        pairs.append((g, ig))
        seen.add(g); seen.add(ig)
    assert len(pairs) == 40
    rng = random.Random(8181)
    hits_H = hits_both = 0
    for tr in range(1000):
        col = [-1] * n
        perm = pairs[:]
        rng.shuffle(perm)
        for c in range(8):
            for k in range(5):
                for g in perm[c * 5 + k]:
                    col[g] = c
        if not has_rainbow_K2b(col, n, diff, 8, 4, check_star=False):
            hits_H += 1
            if not has_rainbow_K2b(col, n, diff, 8, 4, check_star=True):
                hits_both += 1
                print(f"  *** JACKPOT on Heis_3 x C_3 at trial {tr}! ***")
                break
    print(f"  Done 1000 trials: H-free={hits_H}, (H, H*)-free={hits_both}")


if __name__ == "__main__":
    main()
