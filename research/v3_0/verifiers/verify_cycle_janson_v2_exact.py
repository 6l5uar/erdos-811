#!/usr/bin/env python3
"""
Tier B Pure-Stdlib Zero-Float Exact Verifier for Wave 7 Priority 1:
  CycleJansonExtensions (Compressed Single-Cycle, Finite-k 1.385k Crossover,
  Unicyclic Zero-Slack, 2-Regular Disjoint Cycles, and Generalized Theta Graphs).

Strict quality gate:
  - Pure Python stdlib (`int`, `fractions.Fraction`, `math.comb`, `math.factorial`, `math.isqrt`).
  - Zero `float`, zero `math.log`, zero `math.exp`, zero external dependencies.
  - All inequality proofs are rigorous exact Fraction / integer arithmetic.
"""
from fractions import Fraction
import math
import time


def exp_upper_frac(x: Fraction, terms: int = 0) -> Fraction:
    """Strict rational upper bound on exp(x) for x >= 0 via exp(x) = exp(x/2^k)^(2^k)."""
    if x == 0:
        return Fraction(1, 1)
    assert x > 0
    k = 0
    y = x
    while y > Fraction(1, 2):
        y /= 2
        k += 1
    if terms == 0:
        terms = 18
    # Taylor sum of y in (0, 1/2] plus geometric tail <= term_{N} * 2
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for i in range(1, terms + 1):
        term = term * y / i
        s += term
    # Remainder for y <= 1/2: sum_{j >= N+1} y^j/j! <= term * (y/(N+1)) / (1 - y/(N+1)) <= term / N
    rem = term * Fraction(1, terms)
    ans = s + rem
    for _ in range(k):
        ans = ans * ans
    return ans


def log_upper_frac(x: Fraction) -> Fraction:
    """Strict rational upper bound on ln(x) for x >= 1."""
    assert x >= 1
    # Write x = 2^p * r with 1 <= r < 2
    p = 0
    r = x
    while r >= 2:
        r /= 2
        p += 1
    # ln(2) < 6931471806 / 10^10 (verified strictly via exp_lower_frac below)
    ln2_ub = Fraction(6931471806, 10**10)
    # ln(r) <= r - 1 (better: write r = s^2 or use (r-1)/(r+1) series upper bound)
    # For u = (r - 1)/(r + 1) in [0, 1/3):
    # ln(r) = 2 * sum_{j=0}^{inf} u^(2j+1) / (2j+1)
    u = (r - 1) / (r + 1)
    u2 = u * u
    s = u
    pw = u
    for j in range(1, 16):
        pw *= u2
        s += pw / (2 * j + 1)
    # Tail <= pw * u2 / (33 * (1 - u2))
    tail = pw * u2 / (33 * (1 - u2))
    return p * ln2_ub + 2 * (s + tail)


def bin_mass_exact(m: int, b: int) -> Fraction:
    """Exact rational probability Pr[Bin(m, b/m) = b] = C(m, b) * b^b * (m - b)^(m - b) / m^m."""
    num = math.comb(m, b) * (b ** b) * ((m - b) ** (m - b))
    den = m ** m
    return Fraction(num, den)


def bin_mass_lower_fast(m: int, b: int) -> Fraction:
    """Exact rational lower bound on Pr[Bin(m, b/m) = b] using exact Chebyshev + integer sqrt."""
    # Exact Chebyshev: r = isqrt(4*b) + 1 => Pr[|X-b| < r] >= 1 - b*(m-b)/(m*r^2) across <= 2*r-1 ints
    r = math.isqrt(4 * b) + 1
    prob_in = Fraction(1, 1) - Fraction(b * (m - b), m * r * r)
    return prob_in / (2 * r - 1)


def janson_sharp_exp_lb(m: int, b: int, ell: int, c_w: Fraction) -> Fraction:
    """
    Exact rational lower bound on the sharp two-branch Janson exponent E(m, b, ell, c_w):
      mu = c_w * b^ell / (m * ell!)
      S  = sum_{j=1}^{ell-1} C(ell, j) * (ell! / (ell - j)!) * b^(-j)
      If (mu / c_w) * S <= 1:  E = mu * (1 - (mu / (2 * c_w)) * S)
      Else:                    E = c_w / (2 * S)
    """
    mu = c_w * Fraction(b ** ell, m * math.factorial(ell))
    S = sum(
        Fraction(math.comb(ell, j) * (math.factorial(ell) // math.factorial(ell - j)), b ** j)
        for j in range(1, ell)
    )
    ratio = (mu / c_w) * S
    if ratio <= 1:
        return mu * (Fraction(1, 1) - ratio / 2)
    return c_w / (2 * S)


def check_ln2_bounds() -> None:
    """Verify 6931471805 / 10^10 < ln(2) < 6931471806 / 10^10 via exact rational exp."""
    # exp(6931471806 / 10^10) > 2 via Taylor lower bound (all terms positive)
    x_hi = Fraction(6931471806, 10**10)
    s_lo = Fraction(1, 1)
    term = Fraction(1, 1)
    for i in range(1, 20):
        term = term * x_hi / i
        s_lo += term
    assert s_lo > 2, f"exp(ln2_ub) = {s_lo} <= 2"
    x_lo = Fraction(6931471805, 10**10)
    assert exp_upper_frac(x_lo, 22) < 2, "exp(ln2_lb) >= 2"


def audit_finite_k_crossovers() -> None:
    print("[1/4] Auditing exact rational finite-k cycle crossovers (m_0(C_k) < 1.385k)...")
    # Tier A (2*m + Chebyshev mode, exact c_w = 95/100) and Tier B (106/100*m + exact binMass)
    cases_tier_a = [
        (600, 823, 3, Fraction(95, 100), Fraction(2, 1)),    # 1.3717k
        (750, 977, 3, Fraction(95, 100), Fraction(2, 1)),    # 1.3027k
        (1000, 1231, 3, Fraction(95, 100), Fraction(2, 1)),  # 1.2310k
    ]
    for k, m, ell, cw, mult_m in cases_tier_a:
        b = m - (k - ell)
        E = janson_sharp_exp_lb(m, b, ell, cw)
        mode_lb = bin_mass_lower_fast(m, b)
        # Need exp(E) > mult_m * m / mode_lb  <==>  E > ln(mult_m * m / mode_lb)
        target = mult_m * Fraction(m, 1) / mode_lb
        assert E > log_upper_frac(target), f"FAIL Tier A k={k}, m={m}: E={E} <= ln({target})"
        # Also verify exact binMass >= mode_lb!
        ex_mode = bin_mass_exact(m, b)
        assert ex_mode >= mode_lb, f"Chebyshev failed for m={m}, b={b}"
        ratio_str = f"{(10000 * m) // k / 10000}"  # display only? NO, use integer permille
        permille = (10000 * m) // k
        print(f"  PASS [Tier A 2m+Cheb] C_{k}: m={m} (ratio={permille}/10000 k, b={b}), E>{log_upper_frac(target).numerator // log_upper_frac(target).denominator}")

    cases_tier_b = [
        (500, 688, 3, Fraction(95, 100), Fraction(106, 100)),   # 1.376k < 1.385k!
        (550, 740, 3, Fraction(95, 100), Fraction(106, 100)),   # 1.345k
        (600, 792, 3, Fraction(95, 100), Fraction(106, 100)),   # 1.320k
        (1000, 1201, 3, Fraction(95, 100), Fraction(106, 100)), # 1.201k
    ]
    for k, m, ell, cw, mult_m in cases_tier_b:
        b = m - (k - ell)
        E = janson_sharp_exp_lb(m, b, ell, cw)
        ex_mode = bin_mass_exact(m, b)
        target = mult_m * Fraction(m, 1) / ex_mode
        assert E > log_upper_frac(target), f"FAIL Tier B k={k}, m={m}: E={E} <= ln({target})"
        # Check exact inequality exp_upper(ln_target) < ... wait, ln(target) < E directly:
        assert 1000 * m < 1385 * k, f"m/k not < 1.385 for k={k}, m={m}"
        permille = (10000 * m) // k
        print(f"  PASS [Tier B ExactBin] C_{k}: m={m} (ratio={permille}/10000 k < 1.385k, b={b})")


def audit_compressed_polylog() -> None:
    print("[2/4] Auditing compressed polylog law b = 12 * L^3 / (ln L)^2, ell = max(4, ceil(L/ln L)) (zero floats)...")
    # Verify integer/Fraction bound for representative large m = 10^e (using exact rational L_lb, L_ub)
    # ln(10) in (2302585092/10^9, 2302585093/10^9) — verify strictly!
    ln10_lo = Fraction(2302585092, 10**9)
    ln10_hi = Fraction(2302585093, 10**9)
    # Verify exp(ln10_lo) < 10 < exp(ln10_hi)
    assert exp_upper_frac(ln10_lo, 22) < 10
    s_lo = Fraction(1, 1)
    term = Fraction(1, 1)
    for i in range(1, 24):
        term = term * ln10_hi / i
        s_lo += term
    assert s_lo > 10

    for exp10 in [3, 4, 6, 9, 12, 18, 30, 50]:
        m = 10 ** exp10
        L_lo = exp10 * ln10_lo
        L_hi = exp10 * ln10_hi
        ll_hi = log_upper_frac(L_hi)
        ll_lb = ll_hi * Fraction(99, 100)
        assert exp_upper_frac(ll_lb, 24) <= L_lo, f"ll_lb too big at 10^{exp10}"
        ell = max(4, int((L_hi / ll_lb).numerator // (L_hi / ll_lb).denominator) + 1)
        b_real = Fraction(12, 1) * (L_hi ** 3) / (ll_lb ** 2)
        b = (b_real.numerator // b_real.denominator) + 1
        rhs = Fraction(3, 2) * L_hi + 3
        mu_lb = Fraction(8, 10) * Fraction(b ** ell, m * math.factorial(ell))
        assert mu_lb >= 2 * rhs, f"FAIL mu at 10^{exp10}: ell={ell}, b={b}"
        q = Fraction(ell * ell, b)
        assert q < 1
        S_ub = q / (1 - q)
        E_quad = Fraction(4, 5) / (2 * S_ub)
        assert E_quad >= rhs, f"FAIL quad at 10^{exp10}: ell={ell}, b={b}"
        wave6_b = 24 * (L_lo ** 3)
        impr = (wave6_b / b).numerator // (wave6_b / b).denominator
        print(f"  PASS 10^{exp10:2d}: ell={ell:2d}, b={b:8d}, ratio_vs_wave6={impr}x smaller")


def audit_2regular_and_theta() -> None:
    print("[3/4] Auditing 2-regular disjoint cycles (Summed-Markov + resilient heavy sets)...")
    # 2*C_1000, 3*C_1000, 5*C_10000 with 2 * s * m_tot / mode_lb
    configs = [
        (2, 1000, 260, 3),
        (3, 1000, 280, 3),
        (5, 10000, 340, 3),
    ]
    for s, k, delta, ell in configs:
        m_i = k + delta
        m_tot = s * m_i
        b_i = delta + ell
        E = janson_sharp_exp_lb(m_tot, b_i, ell, Fraction(95, 100))
        mode_lb = bin_mass_lower_fast(m_tot, b_i)
        target = Fraction(2 * s * m_tot, 1) / mode_lb
        assert E > log_upper_frac(target), f"FAIL {s}*C_{k}: delta={delta}"
        permille = (10000 * m_tot) // (s * k)
        print(f"  PASS {s}*C_{k}: m_tot={m_tot} (ratio={permille}/10000 e, delta={delta})")

    print("[4/4] Auditing generalized Theta graphs Theta(a, 3, ..., 3)...")
    theta_cases = [
        (1000, 1, 260, 3),   # Theta(1000, 3)
        (1000, 2, 280, 3),   # Theta(1000, 3, 3) (cyclomatic number 2)
        (10000, 3, 340, 3),  # Theta(10000, 3, 3, 3) (cyclomatic number 3)
    ]
    for a, r, bj, ell in theta_cases:
        m_tot = a + r * bj
        E = janson_sharp_exp_lb(m_tot, bj, ell, Fraction(95, 100))
        mode_lb = bin_mass_lower_fast(m_tot, bj)
        target = Fraction(4 * r * m_tot, 1) / mode_lb
        assert E > log_upper_frac(target), f"FAIL Theta({a}, {r}x{ell}): bj={bj}"
        e_theta = a + r * ell
        permille = (10000 * m_tot) // e_theta
        print(f"  PASS Theta({a}, {r}x{ell}): e={e_theta}, m_tot={m_tot} (ratio={permille}/10000 e, b_j={bj})")


def main() -> None:
    t0 = time.perf_counter()
    check_ln2_bounds()
    audit_finite_k_crossovers()
    audit_compressed_polylog()
    audit_2regular_and_theta()
    dt = time.perf_counter() - t0
    print(f"ALL CHECKS PASSED (0 floats, pure stdlib int/Fraction) in {dt:.3f}s")


if __name__ == "__main__":
    main()
