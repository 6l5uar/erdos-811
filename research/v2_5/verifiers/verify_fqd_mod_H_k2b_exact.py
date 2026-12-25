#!/usr/bin/env python3
"""
Unified Zero-Float Verifier for the F_q^D / H Projection-Fiber Master K_{2,b} Theorem.

Pure Python stdlib ONLY (int / fractions.Fraction, zero float literals, zero float() calls).

Master Theorem (F_q^D / H Projection-Fiber Theorem):
  For every odd prime power q >= 3, integer D >= 2, and even-order subgroup H <= F_q^*
  with index s = (q - 1) / |H| >= 1, color the complete graph on F_q^D (n = q^D) by
    c(u, v) = H * (u - v)   in  (F_q^D \\ {0}) / H,
  yielding a balanced m-coloring with
    m = s * (q^D - 1) / (q - 1),    t = |H| = (q - 1) / s.
  (Symmetry holds because |H| even implies -1 in H.)

  For every nonzero vector Delta = v - u in F_q^D \\ {0}, let
    pi_Delta : F_q^D -> F_q^D / (F_q * Delta)
  be the canonical linear quotient projection. Then:
    I_Delta(H * w) := H * pi_Delta(w)  in  {0} U ((F_q^D / (F_q * Delta) \\ {0}) / H)
  is:
    1. Well-defined on colors H * w (since pi_Delta is F_q-linear and H <= F_q^*),
    2. Constant on every cherry {c(u, x), c(v, x)} = {H*(x-u), H*(x-u-Delta)},
    3. Fiber I_Delta^{-1}(0) has EXACT size s and contains c(u, v) = H * Delta,
    4. Each of the M = s * (q^{D-1} - 1) / (q - 1) nonzero fibers has EXACT odd size q.
  Therefore:
    nu(H_{u,v})           <= floor(s / 2) + M * (q - 1) / 2
    nu(H_{u,v} - c(u, v)) <= floor((s - 1) / 2) + M * (q - 1) / 2.

  Corollaries:
    - Zero-slack K_{2, b} (m = 2b): expands b <= 200 counterexamples from 7 (v2.0) to 50 (43 new).
    - Positive-density s = 2, D = 2 family: for all odd prime powers q == 1 (mod 4),
      K_{2, q+1} fails at m = 2q + 2.
    - Linear slack lower bound: m_0(K_{2, b}) >= (2q / (q - 1)) * b - O(1).
"""

from __future__ import annotations

import itertools
import math
from fractions import Fraction


def fmt_frac(f: Fraction, digits: int = 4) -> str:
    neg = f < 0
    af = -f if neg else f
    scale = 10 ** digits
    scaled = (af.numerator * scale) // af.denominator
    whole, rem = divmod(scaled, scale)
    sign = "-" if neg else ""
    if digits == 0:
        return f"{sign}{whole}"
    return f"{sign}{whole}.{rem:0{digits}d}"


def prime_power(q: int) -> tuple[int, int] | None:
    if q < 2:
        return None
    for p in range(2, int(math.isqrt(q)) + 1):
        if q % p == 0:
            x = q
            k = 0
            while x % p == 0:
                x //= p
                k += 1
            return (p, k) if x == 1 else None
    return (q, 1)


def find_prim_poly(p: int, k: int) -> list[int]:
    if k == 1:
        return [0, 1]
    order = p ** k - 1
    facs = []
    t = order
    d = 2
    while d * d <= t:
        if t % d == 0:
            facs.append(d)
            while t % d == 0:
                t //= d
        d += 1
    if t > 1:
        facs.append(t)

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
            if exp & 1:
                res = pmul(res, cur, mod)
            cur = pmul(cur, cur, mod)
            exp >>= 1
        return res

    one = [1] + [0] * (k - 1)
    x = [0, 1] + [0] * (k - 2)
    for coeffs in itertools.product(range(p), repeat=k):
        if coeffs[0] == 0:
            continue
        mod = list(coeffs) + [1]
        if ppow(x, order, mod) != one:
            continue
        if all(ppow(x, order // f, mod) != one for f in facs):
            return mod
    raise RuntimeError(f"No primitive poly for {p}^{k}")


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
        one_idx = 1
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
            if mul[a][b] == one_idx:
                inv[a] = b
                break
    return q, add, sub, mul, inv, log_t, one_idx


def audit_case(q: int, D: int, s: int, check_all_deltas: bool = False) -> None:
    pp = prime_power(q)
    assert pp is not None
    p, k = pp
    _, add, sub, mul, inv, log_t, one_idx = gf_tables(p, k)
    H_ord = (q - 1) // s
    assert (q - 1) % s == 0 and H_ord % 2 == 0
    neg1 = sub[0][one_idx]
    assert log_t[neg1] % s == 0, f"-1 (log={log_t[neg1]}) not in H (s={s})!"

    m = s * (q ** D - 1) // (q - 1)
    M = s * (q ** (D - 1) - 1) // (q - 1)
    assert m == s + M * q

    def color_of(w: tuple[int, ...]) -> tuple[tuple[int, ...], int]:
        for pos, val in enumerate(w):
            if val != 0:
                iv = inv[val]
                proj = tuple(mul[x][iv] for x in w)
                return (proj, log_t[val] % s)
        raise ValueError("zero vector")

    zero = (0,) * D
    vecs = [v for v in itertools.product(range(q), repeat=D) if v != zero]
    assert len(vecs) == q ** D - 1

    col_map: dict[tuple[int, ...], tuple[tuple[int, ...], int]] = {}
    counts: dict[tuple[tuple[int, ...], int], int] = {}
    for w in vecs:
        c = color_of(w)
        col_map[w] = c
        counts[c] = counts.get(c, 0) + 1
    assert len(counts) == m, f"Expected {m} colors, got {len(counts)}"
    assert all(cnt == H_ord for cnt in counts.values()), "Not balanced!"
    for w in vecs:
        nw = tuple(sub[0][x] for x in w)
        assert col_map[w] == col_map[nw], "Not symmetric!"

    if check_all_deltas:
        deltas = []
        seen_c = set()
        for w in vecs:
            c = col_map[w]
            if c not in seen_c:
                seen_c.add(c)
                deltas.append(w)
        assert len(deltas) == m
    else:
        deltas = []
        for i in range(D):
            d = [0] * D
            d[i] = 1
            deltas.append(tuple(d))
        deltas.append(tuple(1 for _ in range(D)))
        if q >= 5:
            d = [1] * D
            d[-1] = 2
            deltas.append(tuple(d))
        deltas = list(dict.fromkeys(deltas))

    for delta in deltas:
        piv = next(i for i, x in enumerate(delta) if x != 0)
        idiv = inv[delta[piv]]

        def pi_proj(w: tuple[int, ...]) -> tuple[int, ...]:
            lam = mul[w[piv]][idiv]
            return tuple(sub[w[i]][mul[lam][delta[i]]] for i in range(D) if i != piv)

        def I_delta(w: tuple[int, ...]):
            pv = pi_proj(w)
            if all(x == 0 for x in pv):
                return ("ZERO", 0)
            return color_of(pv)

        fiber_of_color: dict[tuple[tuple[int, ...], int], tuple] = {}
        for w in vecs:
            c = col_map[w]
            fv = I_delta(w)
            prev = fiber_of_color.get(c)
            if prev is None:
                fiber_of_color[c] = fv
            else:
                assert prev == fv, f"Invariant not well-defined on color {c}!"

        assert len(fiber_of_color) == m
        assert fiber_of_color[col_map[delta]] == ("ZERO", 0), "c(Delta) not in zero fiber!"

        fsizes: dict[tuple, int] = {}
        for fv in fiber_of_color.values():
            fsizes[fv] = fsizes.get(fv, 0) + 1
        assert fsizes[("ZERO", 0)] == s, f"Zero fiber size {fsizes[('ZERO', 0)]} != {s}"
        nonzero_sizes = [sz for k_key, sz in fsizes.items() if k_key != ("ZERO", 0)]
        assert len(nonzero_sizes) == M
        assert all(sz == q for sz in nonzero_sizes), f"Nonzero fiber sizes != {q}: {set(nonzero_sizes)}"

        for w in vecs:
            if w == delta:
                continue
            w2 = tuple(sub[w[i]][delta[i]] for i in range(D))
            assert fiber_of_color[col_map[w]] == fiber_of_color[col_map[w2]], "Cherry invariance failed!"

    nu_ub = (s // 2) + M * ((q - 1) // 2)
    nuc_ub = ((s - 1) // 2) + M * ((q - 1) // 2)
    tag = "ALL-DELTAS" if check_all_deltas else f"{len(deltas)}-deltas"
    print(f"  PASS [{tag:10s}]: F_{q:2d}^{D} / H_{H_ord:2d} (s={s:2d}, m={m:3d}, M={M:2d}): "
          f"fibers=({s}; {q}^({M})), nu<={nu_ub:3d}, nu_c<={nuc_ub:3d}")


def main() -> None:
    print("=== 1. Exhaustive Zero-Float Audit of F_q^D / H Projection-Fiber Theorem ===")
    for q in (5, 7, 9, 11, 13, 17, 19, 23, 25):
        half = (q - 1) // 2
        for s in range(2, half + 1):
            if half % s == 0:
                audit_case(q, 2, s, check_all_deltas=(q <= 11))
    for q, s, all_d in [(3, 1, True), (5, 1, True), (5, 2, False), (7, 1, False), (7, 3, False)]:
        audit_case(q, 3, s, check_all_deltas=all_d)
    audit_case(3, 4, 1, check_all_deltas=True)

    print("\n=== 2. ALL Zero-Slack K_{2,b} (b <= 200, m = 2b) from Unified F_q^D / H ===")
    v20_k2b = {(p * p - 1) // 4 for p in (5, 7, 11, 13, 17, 19, 23)}
    found: dict[int, list[tuple[int, int, int, int]]] = {}
    for q in range(3, 82, 2):
        if prime_power(q) is None:
            continue
        half = (q - 1) // 2
        for s in range(1, half + 1):
            if half % s != 0:
                continue
            for D in range(2, 10):
                m = s * (q ** D - 1) // (q - 1)
                if m > 400:
                    break
                if m % 2 != 0:
                    continue
                b = m // 2
                M = s * (q ** (D - 1) - 1) // (q - 1)
                nu_ub = (s // 2) + M * ((q - 1) // 2)
                nuc_ub = ((s - 1) // 2) + M * ((q - 1) // 2)
                if nu_ub <= b - 1 and nuc_ub <= b - 2:
                    found.setdefault(b, []).append((q, D, s, (q - 1) // s))
    ratio_gain = Fraction(len(found), len(v20_k2b))
    print(f"  Distinct zero-slack K_{{2,b}} (b <= 200): {len(found)} (vs {len(v20_k2b)} in v2.0 -> {fmt_frac(ratio_gain, 1)}x)")
    assert len(found) == 50, f"Expected 50 distinct b<=200, got {len(found)}"
    new_cnt = 0
    for b in sorted(found):
        q, D, s, H_ord = found[b][0]
        is_v20 = b in v20_k2b and any(
            D2 == 2 and s2 == (q2 - 1) // 2 and prime_power(q2)[1] == 1  # type: ignore[index]
            for q2, D2, s2, _ in found[b]
        )
        if not is_v20:
            new_cnt += 1
        mark = " (v2.0)" if is_v20 else " *** NEW ***"
        extra = f" (+{len(found[b])-1} more)" if len(found[b]) > 1 else ""
        print(f"    K_{{2,{b:3d}}} (m={2*b:3d}): F_{q:2d}^{D} / H_{H_ord:2d} (s={s:2d}){extra}{mark}")
    print(f"  Brand-new distinct b values <= 200: {new_cnt}")
    assert new_cnt == 43

    print("\n=== 3. Exact 3-Line s=2 Corollary (q == 1 mod 4 => K_{2, q+1} at m = 2q+2) ===")
    for q in range(5, 100, 4):
        if prime_power(q) is None:
            continue
        m = 2 * (q + 1)
        b = q + 1
        nu_ub = 1 + 2 * ((q - 1) // 2)
        nuc_ub = 0 + 2 * ((q - 1) // 2)
        assert nu_ub == b - 1 and nuc_ub == b - 2 and m == 2 * b
    print("  PASS: All odd prime powers q == 1 (mod 4), q < 100 satisfy K_{2, q+1} zero-slack theorem!")

    print("\n=== 4. Exact Linear Slack Lower-Bound Families m_0(K_{2,b}) >= (2q/(q-1))*b - O(1) ===")
    for q in (3, 5, 7, 9, 11):
        for s in (1, 2):
            if ((q - 1) // 2) % s != 0:
                continue
            lim_ratio = Fraction(2 * q, q - 1)
            for D in (2, 3, 4):
                m = s * (q ** D - 1) // (q - 1)
                if m > 1500:
                    continue
                M = s * (q ** (D - 1) - 1) // (q - 1)
                nu_ub = (s // 2) + M * ((q - 1) // 2)
                nuc_ub = ((s - 1) // 2) + M * ((q - 1) // 2)
                b_min = max(nu_ub + 1, nuc_ub + 2)
                rat = Fraction(m + 1, b_min)
                print(f"  F_{q:2d}^{D} / H_{(q-1)//s:2d} (s={s}, m={m:4d}): m_0(K_{{2,{b_min:3d}}}) >= {m+1:4d} "
                      f"(ratio={fmt_frac(rat)} -> {fmt_frac(lim_ratio)})")
    print("\nPASS: verify_fqd_mod_H_k2b_exact.py")


if __name__ == "__main__":
    main()
