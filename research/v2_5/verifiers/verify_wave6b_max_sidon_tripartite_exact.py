#!/usr/bin/env python3
"""
Wave 6b Master Zero-Float Pure-Stdlib Verifier (Mathematically Hardened):
  1. Maximal-Sidon-Subset Stratification Theorem (L_tight(s) = 3 * C(s+1, 3))
     + Sound 3-Stratum Decomposition of s = a - 1:
         * Type 1 & Type 2 single equation (d = a(a-1) - 2): <= C(M,s) * 3 * C(s,2)
         * Type 3 single equation          (d = a(a-1) - 4): <= C(M,s) * 3 * C(s,3)
         * >= 2 formal equations (covers all d <= a(a-1) - 6): <= N_2eq(M, s)
     + Polygon 1-Factorization (r=3, V_bad=EMPTY)
     + Clique-Cover Occupancy (exact Left Riemann sum, L(t) = sum s_i/(1+s_i t))
     + Full Kneser Stabilizer Split (including inf in A and inf in B subgroups)
     -> Certifies BOTH H = K_{a,b} AND H* = K_{a,b}/e (assert TOTAL < 1):
          - ALL 10 odd K_{5,b} for b in {47, 49, 51, 53, 55, 57, 59, 61, 63, 65}
            (bridges to v2.5 K_{5,67+2k} -> ALL odd K_{5,b} for b >= 47!)
          - Odd K_{7,21} and K_{7,23}
            (bridges to v2.5 K_{7,23+2k} -> ALL odd K_{7,b} for b >= 21!)
          - Odd K_{9,15} (cross-check with 18x margin!)

  2. Polygon 1-Factorization Mixed P2_poly / 5-set P3_poly Bonferroni Theorem
     (exact integer arithmetic, zero exponentials, zero Riemann sums, zero fake edges!)
     -> Certifies complete tripartite disproofs (2-percolating, no H* needed):
          - K_{5,5,9} (m=115, r=3, M=345, N=346)
          - K_{5,7,7} (m=119, r=3, M=357, N=358)
          - K_{4,7,9} (m=127, r=3, M=381, N=382)
          - K_{4,7,7} (m=105, r=3, M=315, N=316) [cross-check]
          - K_{5,6,7} (m=107, r=3, M=321, N=322) [cross-check]

STRICT ZERO-FLOAT GUARANTEES:
  - Pure Python stdlib ONLY (fractions, itertools, math, random, time).
  - ZERO float literals, ZERO float() calls, ZERO math.log/math.exp/math.lgamma.
  - Every certified inequality is an exact Fraction < Fraction(1, 1) comparison.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Rational Arithmetic Primitives (ZERO floats anywhere!)
# ---------------------------------------------------------------------------

def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def ceil_frac(fr: Fraction, D: int) -> Fraction:
    return Fraction(ceil_div(fr.numerator * D, fr.denominator), D)


def fmt_frac(fr: Fraction, digits: int = 6) -> str:
    if fr < 0:
        return "-" + fmt_frac(-fr, digits)
    scale = 10 ** digits
    val = (fr.numerator * scale * 2 + fr.denominator) // (2 * fr.denominator)
    ip, fp = divmod(val, scale)
    return f"{ip}.{fp:0{digits}d}"


def exp_upper_frac(x: Fraction, D_pow: int = 18) -> Fraction:
    assert x >= 0
    if x == 0:
        return Fraction(1, 1)
    s = 0
    x0 = x
    quarter = Fraction(1, 4)
    while x0 > quarter:
        x0 = x0 / 2
        s += 1
    total = Fraction(1, 1)
    term = Fraction(1, 1)
    for k in range(1, 13):
        term = term * x0 / k
        total += term
    rem = (term * x0 / 13) * Fraction(14, 13)
    D = 10 ** D_pow
    y = ceil_frac(total + rem, D)
    for _ in range(s):
        y = ceil_frac(y * y, D)
    return y


def eval_f_cc(d: int, s_vec: tuple[int, ...], t: Fraction) -> Fraction:
    """Exact Clique-Cover Occupancy integrand:
      f(t) = 1 / (d * (1 - 1/Q(t)) / L(t) + 1 + t),
      Q(t) = prod (1 + s_i t),  L(t) = Q'(t)/Q(t) = sum s_i / (1 + s_i t).
    Strictly decreasing on [0, inf) with f(0) = 1.
    """
    if t == 0:
        return Fraction(1, 1)
    Q = Fraction(1, 1)
    L = Fraction(0, 1)
    for s in s_vec:
        if s > 0:
            st = s * t
            Q *= (1 + st)
            L += Fraction(s, 1) / (1 + st)
    g = (1 - Fraction(1, 1) / Q) / L
    return Fraction(1, 1) / (d * g + 1 + t)


def balanced_tuple(total: int, parts: int, cap: int) -> tuple[int, ...]:
    q, rem = divmod(total, parts)
    res = [q + (1 if i < rem else 0) for i in range(parts)]
    assert all(0 <= x <= cap for x in res), (total, parts, cap, res)
    return tuple(res)


_INT_CACHE: dict[tuple[int, tuple[int, ...], Fraction, int], Fraction] = {}
_DMONO_CHECKED: set[tuple[int, int, int, Fraction, int]] = set()


def cc_occ_int_upper(d: int, s_vec: tuple[int, ...], lam: Fraction, steps: int = 160) -> Fraction:
    key = (d, s_vec, lam, steps)
    hit = _INT_CACHE.get(key)
    if hit is not None:
        return hit
    if lam == 0:
        return Fraction(0, 1)
    D = 10 ** 12
    dt = lam / steps
    acc = Fraction(0, 1)
    prev_f: Fraction | None = None
    for j in range(steps):
        t = dt * j
        fv = eval_f_cc(d, s_vec, t)
        if prev_f is not None:
            assert fv < prev_f, f"f(t) not strictly decreasing at j={j}, t={t}"
        prev_f = fv
        acc += ceil_frac(fv * dt, D)
    _INT_CACHE[key] = acc
    return acc


def audit_d_mono(d_min: int, parts: int, cap: int, lam: Fraction, steps: int) -> None:
    key = (d_min, parts, cap, lam, steps)
    if key in _DMONO_CHECKED:
        return
    dt = lam / steps
    s_base = balanced_tuple(d_min, parts, cap)
    for j in range(steps):
        t = dt * j
        f_base = eval_f_cc(d_min, s_base, t)
        for d in range(d_min + 1, parts * cap + 1):
            f_d = eval_f_cc(d, balanced_tuple(d, parts, cap), t)
            assert f_d <= f_base, f"d-mono fail: parts={parts} d={d} > d_min={d_min} at t={t}"
    _DMONO_CHECKED.add(key)


def cc_occ_IS_upper(M: int, k: int, d_min: int, parts: int, cap: int, lam: Fraction, steps: int = 160) -> Fraction:
    s_base = balanced_tuple(d_min, parts, cap)
    I_int = cc_occ_int_upper(d_min, s_base, lam, steps)
    audit_d_mono(d_min, parts, cap, lam, steps)
    I_upper = exp_upper_frac(M * I_int)
    return I_upper / (lam ** k)


# ---------------------------------------------------------------------------
# Maximal-Sidon-Subset Lemma & Sound 5-Set Polygon Bonferroni Formulas
# ---------------------------------------------------------------------------

def L_tight(s: int) -> int:
    """For any s-element Sidon set S in Z_M (M odd),
    |{y in Z_M \\ S : S U {y} is not Sidon}| <= C(s,2) + s(s-1) + 3*C(s,3) = 3*C(s+1, 3).
    """
    return 3 * math.comb(s + 1, 3)


def formal_bad_equations(s: int) -> list[tuple[int, tuple[int, ...]]]:
    """All L_tight(s) = 3*C(s+1, 3) formal equations a_y * y = sum c_i * x_i (a_y in {1, 2})."""
    eqs: list[tuple[int, tuple[int, ...]]] = []
    # Type 1: 2*y = x_i + x_p  (C(s,2) equations; single collision drops |D| by 2)
    for i in range(s):
        for p in range(i + 1, s):
            v = [0] * s
            v[i] = 1
            v[p] = 1
            eqs.append((2, tuple(v)))
    # Type 2: y = 2*x_i - x_q  (s*(s-1) equations; single collision drops |D| by 2)
    for i in range(s):
        for q in range(s):
            if i == q:
                continue
            v = [0] * s
            v[i] = 2
            v[q] = -1
            eqs.append((1, tuple(v)))
    # Type 3: y = x_i + x_p - x_q  (3*C(s,3) equations; single collision drops |D| by 4!)
    for i in range(s):
        for p in range(i + 1, s):
            for q in range(s):
                if q == i or q == p:
                    continue
                v = [0] * s
                v[i] = 1
                v[p] = 1
                v[q] = -1
                eqs.append((1, tuple(v)))
    assert len(eqs) == L_tight(s)
    return eqs


_N2EQ_CACHE: dict[tuple[int, int], int] = {}


def N2eq_bound(M: int, s: int) -> int:
    """Exact integer upper bound on #{A in C(Z_M, s+1) : exists Sidon S subset A of size s
    such that y in A \\ S satisfies >= 2 distinct formal bad equations} (M odd).
    This strictly covers every A with max_sidon(A) = s and |D(A)\\{0}| <= s(s+1) - 6.
    """
    assert M % 2 == 1
    key = (M, s)
    hit = _N2EQ_CACHE.get(key)
    if hit is not None:
        return hit
    eqs = formal_bad_equations(s)
    n = len(eqs)
    sum_g = 0
    for i in range(n):
        a1, v1 = eqs[i]
        for j in range(i + 1, n):
            a2, v2 = eqs[j]
            v = [a2 * v1[k] - a1 * v2[k] for k in range(s)]
            nz = sorted(abs(c) for c in v if c != 0)
            if not nz:
                continue
            if nz in ([1, 1], [1, 1, 2], [1, 1, 1, 1]):
                continue
            if all(c % 2 == 0 for c in nz):
                nz_h = [c // 2 for c in nz]
                if nz_h in ([1, 1], [1, 1, 2], [1, 1, 1, 1]):
                    continue
                nz = nz_h
            sum_g += min(math.gcd(c, M) for c in nz)
    fact = math.factorial(s)
    res = ceil_div((M ** (s - 1)) * sum_g, fact)
    _N2EQ_CACHE[key] = res
    return res


def P2_poly(M: int, f0: int, d: int) -> int:
    """Exact Polygon 1-Factorization (M odd) Pair Bonferroni upper bound
    (valid whether or not c1 is in B_y, provided y != c1 and y avoids F0 - B_y).
    """
    if M < 2 * f0 + d:
        return M * M
    return (M - f0) * (M - 2 * f0 - d) + (f0 * f0 - f0) + d * f0


def P3_poly(M: int, f0: int, d: int) -> int:
    """Sound exact 5-set Polygon 1-Factorization (M odd) Triple Bonferroni upper bound.
    Uses ONLY the 5 real forbidden sets A1, A2(y), A3(z), S3a(y), S3b(z) (no fake edges!).
    """
    if M < 3 * f0 + 2 * d:
        return M * M * M
    P = P2_poly(M, f0, d)
    main = P * (M - 3 * f0 - 2 * d)
    Y_max = M - f0
    Z_max = M - f0
    grpA = (f0 * f0 - f0) * (Z_max + 2 * Y_max)
    grpB = d * f0 * (Z_max + 3 * Y_max)
    grpC = d * d * Y_max
    return main + grpA + grpB + grpC


# ---------------------------------------------------------------------------
# Unit Audits
# ---------------------------------------------------------------------------

def is_sidon(S: tuple[int, ...], M: int) -> bool:
    seen: set[int] = set()
    n = len(S)
    for i in range(n):
        for j in range(i + 1, n):
            d = (S[i] - S[j]) % M
            if d in seen or (M - d) in seen:
                return False
            seen.add(d)
    return True


def max_sidon_size(A: tuple[int, ...], M: int) -> int:
    for s in range(len(A), 1, -1):
        for sub in itertools.combinations(A, s):
            if is_sidon(sub, M):
                return s
    return 1


def satisfied_bad_eqs(S: tuple[int, ...], y: int, M: int, eqs: list[tuple[int, tuple[int, ...]]]) -> int:
    cnt = 0
    for ay, v in eqs:
        if (ay * y - sum(v[k] * S[k] for k in range(len(S)))) % M == 0:
            cnt += 1
    return cnt


def indep_poly_coeffs(adj: list[int]) -> list[int]:
    n = len(adj)
    coeffs = [0] * (n + 1)
    all_mask = (1 << n) - 1

    def rec(rem: int, size: int) -> None:
        if rem == 0:
            coeffs[size] += 1
            return
        best_v = -1
        best_d = -1
        cur = rem
        while cur:
            lsb = cur & -cur
            v = lsb.bit_length() - 1
            d = (adj[v] & rem).bit_count()
            if d > best_d:
                best_d = d
                best_v = v
            cur ^= lsb
        if best_d == 0:
            k = rem.bit_count()
            c = 1
            for j in range(k + 1):
                coeffs[size + j] += c
                c = c * (k - j) // (j + 1)
            return
        vbit = 1 << best_v
        rec(rem ^ vbit, size)
        rec(rem & ~adj[best_v] & ~vbit, size + 1)

    rec(all_mask, 0)
    return coeffs


def run_unit_audits() -> None:
    print("=== [A] Exact Unit Audits (Zero Floats) ===")
    # 1. exp_upper_frac
    e_up = exp_upper_frac(Fraction(1, 1))
    assert Fraction(27182818, 10 ** 7) < e_up < Fraction(27182819, 10 ** 7)
    e10_up = exp_upper_frac(Fraction(10, 1))
    assert Fraction(22026, 1) < e10_up < Fraction(22027, 1)
    print(f"  [PASS] exp_upper_frac(1) = {fmt_frac(e_up, 8)}, exp_upper_frac(10) = {fmt_frac(e10_up, 4)}")

    # 2. Polygon G_A clique cover (V_bad=EMPTY) & exact I(G_A, lam)
    cc_checks = 0
    for M, A_list in [
        (15, [[0, 1, 2, 3], [0, 1, 3, 7], [0, 3, 6, 9]]),
        (21, [[0, 1, 2, 3], [0, 1, 4, 6], [0, 7, 14, 1]]),
    ]:
        for A in A_list:
            D_nz = sorted({(x - y) % M for x in A for y in A if x != y})
            d = len(D_nz)
            adj = [0] * M
            for x in range(M):
                for df in D_nz:
                    adj[x] |= 1 << ((x + df) % M)
            covered: set[int] = set()
            for u in A:
                cl = {(u - v) % M for v in A if v != u}
                assert len(cl) == len(A) - 1
                for p in cl:
                    for q in cl:
                        if p != q:
                            assert (adj[p] >> q) & 1
                covered |= cl
            assert covered == set(D_nz)
            coeffs = indep_poly_coeffs(adj)
            for lam in (Fraction(1, 10), Fraction(1, 5)):
                I_exact = sum(c * (lam ** k) for k, c in enumerate(coeffs))
                I_bound = exp_upper_frac(M * cc_occ_int_upper(d, balanced_tuple(d, len(A), len(A) - 1), lam, steps=100))
                assert I_exact <= I_bound
                cc_checks += 1
    print(f"  [PASS] Polygon G_A clique cover & exact I(G_A, lam): {cc_checks}/{cc_checks}")

    # 3. Schur-concavity check on ALL partitions for (a=4, d=6..8) and (a=5, d=8..10)
    sc_checks = 0
    for a, cap, ds in [(4, 3, [6, 7, 8]), (5, 4, [8, 9, 10])]:
        for d in ds:
            profs: list[tuple[int, ...]] = []
            def gen(rem: int, left: int, mx: int, cur: list[int]) -> None:
                if left == 0:
                    if rem == 0:
                        profs.append(tuple(cur))
                    return
                for x in range(min(rem, mx), -1, -1):
                    cur.append(x)
                    gen(rem - x, left - 1, x, cur)
                    cur.pop()
            gen(d, a, cap, [])
            bal = balanced_tuple(d, a, cap)
            for t in (Fraction(1, 10), Fraction(3, 10), Fraction(1, 1), Fraction(2, 1)):
                fb = eval_f_cc(d, bal, t)
                for p in profs:
                    assert eval_f_cc(d, p, t) <= fb
                    sc_checks += 1
    print(f"  [PASS] Exact Fraction Schur-concavity (balanced_tuple max): {sc_checks}/{sc_checks}")

    # 4. Strengthened Maximal-Sidon-Subset & sound 3-stratum N_2eq exhaustive audits
    for M, a in [(15, 4), (17, 4), (21, 4), (15, 5)]:
        s_top = a - 1
        eqs_top = formal_bad_equations(s_top)
        cnt_s: dict[int, int] = {}
        cnt_ge2eq = 0
        cnt_d_sub2 = 0
        cnt_d_sub4_only1eq = 0
        for A in itertools.combinations(range(M), a):
            s = max_sidon_size(A, M)
            cnt_s[s] = cnt_s.get(s, 0) + 1
            d = len({(x - y) % M for x in A for y in A if x != y})
            assert d >= s * (s - 1)
            if s == s_top:
                has_ge2 = False
                for idx in range(a):
                    S = A[:idx] + A[idx + 1:]
                    if not is_sidon(S, M):
                        continue
                    y = A[idx]
                    neq = satisfied_bad_eqs(S, y, M, eqs_top)
                    assert neq >= 1
                    if d <= a * (a - 1) - 6:
                        assert neq >= 2, f"Single eq dropped |D|>=6 on M={M}, A={A}, S={S}, y={y}"
                    if neq >= 2:
                        has_ge2 = True
                if has_ge2:
                    cnt_ge2eq += 1
                elif d == a * (a - 1) - 2:
                    cnt_d_sub2 += 1
                elif d == a * (a - 1) - 4:
                    cnt_d_sub4_only1eq += 1
                else:
                    raise AssertionError(f"Unexpected 1-eq diff count d={d} on M={M}, A={A}")
        for s in range(2, a + 1):
            lt = L_tight(s)
            ub = math.comb(M, s) * (math.comb(lt, a - s) if a - s <= lt else 0)
            assert cnt_s.get(s, 0) <= ub
        assert cnt_ge2eq <= N2eq_bound(M, s_top)
        assert cnt_d_sub2 <= math.comb(M, s_top) * 3 * math.comb(s_top, 2)
        assert cnt_d_sub4_only1eq <= math.comb(M, s_top) * 3 * math.comb(s_top, 3)
    print("  [PASS] Strengthened Maximal-Sidon 3-stratum & N_2eq exhaustive audits on (M,a) in {(15,4),(17,4),(21,4),(15,5)}.")

    # 5. Polygon P2_poly (c1 in B_y and c1 not in B_y) & sound 5-set P3_poly brute-force audits
    rng = random.Random(20261227)
    p2_checks = 0
    p3_checks = 0
    for M in (15, 21, 25):
        for f0 in (2, 3, 4, 5):
            if 3 * f0 + 7 > M:
                continue
            for mode in ("AP", "RAND"):
                F0 = set(range(f0)) if mode == "AP" else set(rng.sample(range(M), f0))
                for d in (2, 3):
                    By = set(rng.sample(range(M), d))
                    c1_in = next(iter(By))
                    a1 = next(x for x in By if x != c1_in)
                    c1_out = rng.choice([v for v in range(M) if v not in By])
                    for c1 in (c1_in, c1_out):
                        cnt2 = 0
                        for y in range(M):
                            if y == c1 or y in By or any((y + b) % M in F0 for b in By):
                                continue
                            S1 = {(u - c1) % M for u in F0}
                            S2 = {(u - y) % M for u in F0}
                            S3 = {(b + y - c1) % M for b in By}
                            cnt2 += M - len(S1 | S2 | S3)
                        assert cnt2 <= P2_poly(M, f0, d)
                        p2_checks += 1
                    if d == 2:
                        Bz = {c1_in} | set(rng.sample([v for v in range(M) if v != a1 and v != c1_in], d - 1))
                        cnt3 = 0
                        for y in range(M):
                            if y == c1_in or y == a1 or any((y + b) % M in F0 for b in By):
                                continue
                            S1 = {(u - c1_in) % M for u in F0}
                            S2 = {(u - y) % M for u in F0}
                            S3 = {(b + y - c1_in) % M for b in By}
                            forb_z = S1 | S2 | S3 | {y, a1}
                            for z in range(M):
                                if z in forb_z or any((z + b) % M in F0 for b in Bz):
                                    continue
                                A1 = {(u - a1) % M for u in F0}
                                A2 = {(u - y) % M for u in F0}
                                A3 = {(u - z) % M for u in F0}
                                S3a = {(b + y - a1) % M for b in By}
                                S3b = {(b + z - a1) % M for b in Bz}
                                cnt3 += M - len(A1 | A2 | A3 | S3a | S3b)
                        assert cnt3 <= P3_poly(M, f0, d)
                        p3_checks += 1
    print(f"  [PASS] Polygon P2_poly ({p2_checks}/{p2_checks}) & sound 5-set P3_poly ({p3_checks}/{p3_checks}) brute-force audits.\n")


# ---------------------------------------------------------------------------
# Part 1: Maximal-Sidon-Subset + CC-Occupancy + Full Kneser Certifier (K_{a,b})
# ---------------------------------------------------------------------------

def pick_lam(a: int, d_s: int, is_star: bool) -> Fraction:
    """Clean exact rational lambda lookup near optimal for each (a, d_s)."""
    table: dict[tuple[int, int], Fraction] = {
        (4, 6): Fraction(11, 100),
        (4, 8): Fraction(13, 100),
        (4, 10): Fraction(4, 25),
        (4, 12): Fraction(17, 100),
        (5, 8): Fraction(3, 25),
        (5, 12): Fraction(3, 20),
        (5, 16): Fraction(17, 100),
        (5, 18): Fraction(9, 50),
        (5, 20): Fraction(19, 100),
        (6, 10): Fraction(1, 10),
        (6, 12): Fraction(1, 10),
        (6, 20): Fraction(3, 25),
        (6, 26): Fraction(13, 100),
        (6, 28): Fraction(7, 50),
        (6, 30): Fraction(7, 50),
        (7, 12): Fraction(17, 200),
        (7, 20): Fraction(1, 10),
        (7, 30): Fraction(3, 25),
        (7, 38): Fraction(13, 100),
        (7, 40): Fraction(7, 50),
        (7, 42): Fraction(7, 50),
        (8, 14): Fraction(7, 100),
        (8, 20): Fraction(2, 25),
        (8, 30): Fraction(9, 100),
        (8, 42): Fraction(1, 10),
        (8, 52): Fraction(11, 100),
        (8, 54): Fraction(3, 25),
        (8, 56): Fraction(3, 25),
        (9, 16): Fraction(13, 200),
        (9, 20): Fraction(7, 100),
        (9, 30): Fraction(2, 25),
        (9, 42): Fraction(9, 100),
        (9, 56): Fraction(1, 10),
        (9, 68): Fraction(11, 100),
        (9, 70): Fraction(11, 100),
        (9, 72): Fraction(11, 100),
    }
    base = table[(a, d_s)]
    return base - Fraction(1, 200) if is_star else base


def _max_sidon_kneser_sum(M: int, a_eff: int, bH: int, bHs: int, steps: int = 160) -> tuple[Fraction, Fraction]:
    d_min = 2 * (a_eff - 1)
    tot_H = Fraction(0, 1)
    tot_Hs = Fraction(0, 1)

    # h = 1 branch stratified by maximal Sidon subset size s = 2 .. a_eff,
    # with sound 3-stratum refinement on s = a_eff - 1 (a_eff >= 4):
    #   (1) single Type 1/2 equation -> d = a(a-1) - 2
    #   (2) single Type 3 equation   -> d = a(a-1) - 4
    #   (3) >= 2 formal equations    -> N2eq_bound(M, s), covering all d <= a(a-1) - 6
    for s in range(2, a_eff + 1):
        lt = L_tight(s)
        if a_eff - s > lt:
            continue
        d_s = max(d_min, s * (s - 1))
        if s == a_eff - 1 and a_eff >= 4:
            d_1c = a_eff * (a_eff - 1) - 2
            cA_1c = math.comb(M, s) * 3 * math.comb(s, 2)
            tot_H += cA_1c * cc_occ_IS_upper(M, bH, d_1c, a_eff, a_eff - 1, pick_lam(a_eff, d_1c, False), steps)
            tot_Hs += cA_1c * cc_occ_IS_upper(M, bHs, d_1c, a_eff, a_eff - 1, pick_lam(a_eff, d_1c, True), steps)

            d_2c = a_eff * (a_eff - 1) - 4
            cA_2c = math.comb(M, s) * 3 * math.comb(s, 3)
            tot_H += cA_2c * cc_occ_IS_upper(M, bH, d_2c, a_eff, a_eff - 1, pick_lam(a_eff, d_2c, False), steps)
            tot_Hs += cA_2c * cc_occ_IS_upper(M, bHs, d_2c, a_eff, a_eff - 1, pick_lam(a_eff, d_2c, True), steps)

            cA_ge2 = min(math.comb(M, s) * lt, N2eq_bound(M, s))
            tot_H += cA_ge2 * cc_occ_IS_upper(M, bH, d_s, a_eff, a_eff - 1, pick_lam(a_eff, d_s, False), steps)
            tot_Hs += cA_ge2 * cc_occ_IS_upper(M, bHs, d_s, a_eff, a_eff - 1, pick_lam(a_eff, d_s, True), steps)
        else:
            cA = min(math.comb(M, a_eff), math.comb(M, s) * math.comb(lt, a_eff - s))
            tot_H += cA * cc_occ_IS_upper(M, bH, d_s, a_eff, a_eff - 1, pick_lam(a_eff, d_s, False), steps)
            tot_Hs += cA * cc_occ_IS_upper(M, bHs, d_s, a_eff, a_eff - 1, pick_lam(a_eff, d_s, True), steps)

    # Full Kneser stabilizer split (h > 1, d < d_min)
    for h in range(2, M):
        if M % h != 0:
            continue
        q = M // h
        k_min = ceil_div(a_eff, h)
        for k in range(k_min, min(a_eff, q) + 1):
            d_k = h * min(q, 2 * k - 1) - 1
            if d_k >= d_min or d_k == M - 1:
                continue
            cA = math.comb(q, k) * math.comb(k * h, a_eff)
            cBH = (math.comb(q, bH) * (h ** bH)) if q >= bH else 0
            cBHs = (math.comb(q, bHs) * (h ** bHs)) if q >= bHs else 0
            tot_H += Fraction(cA * cBH, 1)
            tot_Hs += Fraction(cA * cBHs, 1)
    return tot_H, tot_Hs


def certify_Kab_max_sidon(a: int, b: int, r: int = 3, steps: int = 160) -> Fraction:
    m = a * b
    M = r * m
    assert M % 2 == 1
    aut_sym = 2 if a == b else 1
    prob_H = Fraction(r ** m, aut_sym * math.comb(M, m))
    prob_Hs = Fraction(a * m * (r ** (m - 1)), aut_sym * math.comb(M, m - 1))

    s1H, s1Hs = _max_sidon_kneser_sum(M, a, b, b - 1, steps)
    s2H, s2Hs = _max_sidon_kneser_sum(M, a - 1, b, b - 1, steps)
    s3H, s3Hs = _max_sidon_kneser_sum(M, a, b - 1, b - 2, steps)

    rH = (s1H + s2H + s3H) * prob_H
    rHs = (s1Hs + s2Hs + s3Hs) * prob_Hs
    total = rH + rHs
    assert total < Fraction(1, 1), f"FAIL K_{{{a},{b}}}: total={fmt_frac(total, 6)}"
    print(f"  [PASS] K_{{{a},{b:<2d}}} (m={m:3d}, r={r}, M={M:3d}, N={M+1:3d}): "
          f"H={fmt_frac(rH, 6)}, H*={fmt_frac(rHs, 6)}, TOTAL={fmt_frac(total, 6)} < 1")
    return total


# ---------------------------------------------------------------------------
# Part 2: Exact Integer Polygon Mixed P2_poly / 5-Set P3_poly Certifier (K_{a,b,c})
# ---------------------------------------------------------------------------

def aut_tripartite(a: int, b: int, c: int) -> int:
    aut = math.factorial(a) * math.factorial(b) * math.factorial(c)
    if a == b == c:
        aut *= 6
    elif a == b or b == c or a == c:
        aut *= 2
    return aut


def certify_Kabc_mixed_bonferroni(a: int, b: int, c: int, r: int = 3) -> Fraction:
    """100% pure-integer Fraction certification of K_{a,b,c} (2-percolating, no H*)
    using Polygon 1-Factorization (M=rm odd) + mixed 5-set P3_poly / P2_poly / 1-nbr.
    """
    m = a * b + b * c + a * c
    M = r * m
    assert M % 2 == 1
    v = a + b + c
    aut = aut_tripartite(a, b, c)

    # Exact 1-nbr tail (used for the tiny inf term, where A0 = inf)
    na, nb, nc = 1, 0, 0
    ep = 0
    inf_tail = 1
    for _ in range(1, v):
        opts = []
        if na < a: opts.append((na, "A", nb + nc))
        if nb < b: opts.append((nb, "B", na + nc))
        if nc < c: opts.append((nc, "C", na + nb))
        opts.sort(key=lambda x: (-x[2], x[0]))
        _, pt, deg = opts[0]
        inf_tail *= max(1, M - ep)
        ep += deg
        if pt == "A": na += 1
        elif pt == "B": nb += 1
        else: nc += 1

    # No-inf main term: best exact integer product across n_tri in 1..min(a,b,c)
    best_main: int | None = None
    best_tag = ""
    for n_tri in range(1, min(a, b, c) + 1):
        prod = M * (M - 1) * (M - 2)
        na = nb = nc = 1
        ep = 3
        for j in range(1, n_tri):
            prod *= P3_poly(M, ep, 2 * j)
            na += 1; nb += 1; nc += 1
            ep = na * nb + nb * nc + na * nc
        n_p = 0
        while True:
            cands = []
            if na < a and nb < b: cands.append((nb + nc, na + nc, "A", "B"))
            if na < a and nc < c: cands.append((nb + nc, na + nb, "A", "C"))
            if nb < b and nc < c: cands.append((na + nc, na + nb, "B", "C"))
            if not cands:
                break
            cands.sort(key=lambda x: (max(x[0], x[1]), min(x[0], x[1])), reverse=True)
            d1, d2, p1, p2 = cands[0]
            if d2 > d1:
                d1, d2, p1, p2 = d2, d1, p2, p1
            p2_val = P2_poly(M, ep, d1)
            one_val = (M - ep) * (M - ep - d1)
            if p2_val < one_val:
                prod *= p2_val
                n_p += 1
            else:
                prod *= one_val
            if p1 == "A": na += 1
            elif p1 == "B": nb += 1
            else: nc += 1
            if p2 == "A": na += 1
            elif p2 == "B": nb += 1
            else: nc += 1
            ep = na * nb + nb * nc + na * nc
        n_s = 0
        while na + nb + nc < v:
            opts = []
            if na < a: opts.append((na, "A", nb + nc))
            if nb < b: opts.append((nb, "B", na + nc))
            if nc < c: opts.append((nc, "C", na + nb))
            opts.sort(key=lambda x: (-x[2], x[0]))
            _, pt, deg = opts[0]
            prod *= max(1, M - ep)
            ep += deg
            if pt == "A": na += 1
            elif pt == "B": nb += 1
            else: nc += 1
            n_s += 1
        if best_main is None or prod < best_main:
            best_main = prod
            best_tag = f"{n_tri}T+{n_p}P+{n_s}S"

    assert best_main is not None
    # Total I_fac <= best_main + v * inf_tail (exact!)
    num = best_main + v * inf_tail
    total = Fraction(num * (r ** m), aut * math.comb(M, m))
    assert total < Fraction(1, 1), f"FAIL K_{{{a},{b},{c}}}: total={fmt_frac(total, 6)}"
    print(f"  [PASS] K_{{{a},{b},{c}}} (m={m:3d}, r={r}, M={M:3d}, N={M+1:3d}): "
          f"TOTAL={fmt_frac(total, 6)} < 1  [{best_tag}]")
    return total


def main() -> None:
    t0 = time.time()
    run_unit_audits()

    print("=== [B] Certified Odd Bicliques via Maximal-Sidon 3-Stratum + N_2eq (ZERO SNF, ZERO Citations) ===")
    print("  --- Odd K_{5,b}, b = 47..65 (bridges to v2.5 K_{5,67+2k} -> ALL odd b >= 47!) ---")
    for b in range(47, 67, 2):
        certify_Kab_max_sidon(5, b, r=3, steps=160)
    print("\n  --- Odd K_{7,b}, b = 21..23 (bridges to v2.5 K_{7,23+2k} -> ALL odd b >= 21!) ---")
    for b in (21, 23):
        certify_Kab_max_sidon(7, b, r=3, steps=160)
    print("\n  --- Odd K_{9,15} cross-check ---")
    certify_Kab_max_sidon(9, 15, r=3, steps=160)

    print("\n=== [C] Certified Complete Tripartite via Mixed P2_poly / 5-set P3_poly (Pure Integer!) ===")
    for a, b, c in [(5, 5, 9), (5, 7, 7), (4, 7, 9), (4, 7, 7), (5, 6, 7)]:
        certify_Kabc_mixed_bonferroni(a, b, c, r=3)

    print(f"\nALL CHECKS PASSED (ZERO FLOATS, PURE STDLIB) in {time.time() - t0:.1f}s.")


if __name__ == "__main__":
    main()
