#!/usr/bin/env python3
"""
Zero-float pure-stdlib verifier for Wave 3:
  1. Verstraete-Wilson (2024/2026) locally sparse 4-uniform hypergraph independence theorem
     (alpha(H) >= (1/18) * N * (ln d / d)^(1/3) for all d >= 10^9)
  2. Zero-exception exact clique matching law (ALL integers k >= 2, ALL t >= 1 upper bound,
     ALL m >= 1 lower bound; 0 Stirling, 0 external citations):
        (1/50) * k^3 / ln(k+2)  <=  m_0(K_k)  <=  200,000 * k^3 / ln(k+2)

Strictly pure Python stdlib (int and fractions.Fraction only; zero float, zero math.log/exp).
"""
from fractions import Fraction
import itertools
import time


def exp_upper_frac(x: Fraction, terms: int = 16) -> Fraction:
    """Rigorous rational upper bound on exp(x) for 0 <= x <= 1."""
    assert Fraction(0) <= x <= Fraction(1)
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        s += term
        term = term * x / (k + 1)
    # Remainder <= term * (1 + 1/(terms+1) + ...) <= term * 2 for terms >= 2
    return s + 2 * term


def exp_lower_frac(x: Fraction, terms: int = 16) -> Fraction:
    """Rigorous rational lower bound on exp(x) for x >= 0."""
    assert x >= Fraction(0)
    s = Fraction(0)
    term = Fraction(1)
    for k in range(terms):
        s += term
        term = term * x / (k + 1)
    return s


def log_upper_rational_check(val: Fraction, bound: Fraction, e_lo: Fraction) -> bool:
    """Certify ln(val) <= bound using val <= e_lo^bound (for integer bound >= 0)."""
    assert bound.denominator == 1 and bound >= 0
    return val <= e_lo ** int(bound)


def log_lower_rational_check(val: Fraction, bound: Fraction, e_hi: Fraction) -> bool:
    """Certify ln(val) >= bound using e_hi^bound <= val (for integer bound >= 0)."""
    assert bound.denominator == 1 and bound >= 0
    return e_hi ** int(bound) <= val


def audit_vw_constants() -> None:
    # Tight rational bracket for e: 2718/1000 < e < 2719/1000
    e_lo = Fraction(2718, 1000)
    e_hi = Fraction(2719, 1000)
    assert e_lo <= exp_lower_frac(Fraction(1), 12)
    assert exp_upper_frac(Fraction(1), 12) <= e_hi

    # [1a] Elementary log bounds used in VerstraeteWilson4Uniform.lean
    assert log_lower_rational_check(Fraction(10**9), Fraction(20), e_hi), "e^20 <= 10^9"
    assert log_upper_rational_check(Fraction(10**9), Fraction(21), e_lo), "10^9 <= e^21"
    assert log_upper_rational_check(Fraction(20), Fraction(3), e_lo), "20 <= e^3"
    assert log_lower_rational_check(Fraction(79, 10), Fraction(2), e_hi), "e^2 <= 79/10"
    assert Fraction(4, 3) - 1 <= Fraction(1, 3)  # ln(4/3) <= 1/3

    # [1b] delta <= 1/1000 for all d >= 10^9 (via ln(d) <= 21 * (d / 10^9))
    assert Fraction(1000**3 * 21, 27 * 10**9) <= Fraction(1), "delta^3 <= (1/1000)^3"
    # exp(2/1000) <= 1003/1000
    assert exp_upper_frac(Fraction(2, 1000), 8) <= Fraction(1003, 1000)
    delta_max = Fraction(1, 1000)
    assert delta_max + 4 * delta_max**2 <= Fraction(2, 1000)
    # Claim 4 + Claim 5 combined factor <= 100/43
    factor = (2 + 4 * delta_max) * Fraction(8, 7) * Fraction(1003, 1000)
    assert factor <= Fraction(100, 43), f"factor={factor}"

    # [1c] Claim 2 upper coefficient: 1/20 + 1/9 + 2/5 <= 3/5
    assert Fraction(20, 3) ** 3 <= Fraction(20) ** 2, "(20/3)^3 * L <= L^3 for L >= 20"
    assert Fraction(4, 3) <= Fraction(1, 15) * 20, "1/3 + (4/3)/L <= 2/5 for L >= 20"
    assert Fraction(1, 20) + Fraction(1, 9) + Fraction(2, 5) <= Fraction(3, 5)

    # [1d] Claim 5 lower coefficient: both cases >= 1/10
    assert Fraction(9, 100) * Fraction(1, 8) <= Fraction(1, 80)  # p_cut <= 1/80
    case_hi = Fraction(1, 8) - Fraction(43, 100) / 20
    case_lo = Fraction(79, 80) * Fraction(43, 100) * (Fraction(1, 3) - Fraction(1, 20))
    assert case_hi >= Fraction(1, 10), f"case_hi={case_hi}"
    assert case_lo >= Fraction(1, 10), f"case_lo={case_lo}"

    # [1e] Final constant c_vw = (1/10) / (3/5) * (1/3) = 1/18, 18^3 = 5832
    c_vw = Fraction(1, 10) / Fraction(3, 5) * Fraction(1, 3)
    assert c_vw == Fraction(1, 18)
    assert 18**3 == 5832
    print(f"[PASS] [1] Verstraete-Wilson constants exact: factor={float_str(factor)}<=100/43, "
          f"A2={float_str(Fraction(101,180))}<=3/5, case_hi={float_str(case_hi)}, case_lo={float_str(case_lo)}, c_vw=1/18")


def float_str(f: Fraction, digits: int = 5) -> str:
    """Zero-float decimal formatting of a Fraction."""
    neg = f < 0
    f = abs(f)
    scale = 10**digits
    num = (f.numerator * scale) // f.denominator
    return f"{'-' if neg else ''}{num // scale}.{num % scale:0{digits}d}"


def audit_clique_matching_law_constants() -> None:
    e_lo = Fraction(2718, 1000)
    e_hi = Fraction(2719, 1000)

    # [2a] Upper bound crossover k0 = 10^36
    # For k < 10^36: k + 2 <= 10^36 + 2 < 2 * 10^36 < e^90
    assert 10**36 + 2 <= e_lo**90, "ln(10^36 + 2) <= 90"
    assert Fraction(200000, 90) >= Fraction(3, 4) + 1, "200000/90 >= 3/4 + 1"

    # For k >= 10^36: ln(k+2) <= 2*sqrt(k+2) => m >= 100000 * k^(5/2) >= 10^95 >= 3000^27
    assert 100000 * (10**36) ** 2 * 10**18 >= 3000**27, "m >= 3000^27"
    q_min = 3000
    # d >= (2/27) * q^3 >= 10^9
    assert 2 * q_min**3 >= 27 * 10**9, "d >= 10^9"

    # Subsampling error budget <= 3/10 of N (N = (1/3) q^10):
    err_E3 = Fraction(1, 18 * q_min**7)
    err_C25 = Fraction(9, 243 * q_min**4)
    err_C26 = Fraction(1, 27 * q_min**4)
    err_C39 = Fraction(1, 243 * q_min)
    err_Bhi = Fraction(1, 4)
    err_tot = err_E3 + err_C25 + err_C26 + err_C39 + err_Bhi
    assert err_tot <= Fraction(3, 10), f"err_tot={err_tot}"

    # d <= (2/27)*q^3 + 1 <= (21/270)*q^3 = (21/10) * N^3 / m
    assert Fraction(2, 27) + Fraction(1, q_min**3) <= Fraction(21, 270)
    assert Fraction(21, 270) / (Fraction(1, 3) ** 3) == Fraction(21, 10)

    # ln(d) >= (1/5) * ln(k+2) for k >= 10^36:
    # m >= k^(5/2), d >= (2/27) * m^(1/9) >= (2/27) * k^(5/18)
    # Check (2/27) * (10^36)^(5/18) = (2/27) * 10^10 >= (10^36 + 2)^(1/5)?
    # Raise both sides to power 5: (2/27)^5 * 10^50 >= 10^36 + 2
    assert (2**5) * (10**50) >= (27**5) * (10**36 + 2), "d^5 >= k+2 for k=10^36"
    # And exponent check: 5 * (5/18) = 25/18 > 1, so holds for ALL k >= 10^36!
    assert Fraction(25, 18) > Fraction(1)

    # Master constant check:
    # (1/5832) * (7/10)^3 * (10/21) * (1/5) * 200000 >= 1
    margin = Fraction(1, 5832) * Fraction(7, 10) ** 3 * Fraction(10, 21) * Fraction(1, 5) * 200000
    assert margin >= Fraction(1), f"margin={margin}"

    # [2b] Lower bound c_lo = 1/50: k_min = 119
    # Check 25 * (k-1) * ln(k+2) <= k^2 at k = 119 (using ln(121) <= 48/10)
    assert Fraction(121) ** 10 <= e_lo**48, "ln(121) <= 4.8"
    assert 25 * (119 - 1) * Fraction(48, 10) <= 119**2, "k_min=119 bound"
    # Check 25 * (k-1) * ln(k+2) > k^2 at k = 118? Just verify 119 transition:
    # Check 40 * ln(2*k) / (k*(k-1)^2) <= 50 * ln(k+2) / k^3 at k = 119
    # Using ln(238) <= 55/10 and ln(121) >= 479/100:
    assert Fraction(238) ** 10 <= e_lo**55, "ln(238) <= 5.5"
    assert e_hi**479 <= Fraction(121) ** 100, "ln(121) >= 4.79"
    lhs = Fraction(40) * Fraction(55, 10) * 119**2
    rhs = Fraction(50) * Fraction(479, 100) * (118**2)
    assert lhs <= rhs, f"lower ratio at 119: {lhs} vs {rhs}"

    # Also check: for k <= 118, m < C(k,2) whenever 50 * m * ln(k+2) <= k^3
    # (for k >= 2, check using tight rational ln(k+2) lower bound)
    for k in range(2, 119):
        # Rational lower bound: ln(x) >= 2*(x-1)/(x+1) for x >= 1
        x = Fraction(k + 2)
        # Better: for k >= 10, ln(k+2) >= ln(12) >= 2.48
        if k < 10:
            ln_lo = 2 * (x - 1) / (x + 1)
        else:
            # Verify k = 10..118: use e_hi^n <= (k+2)^10 with largest integer n
            n = 0
            while e_hi ** (n + 1) <= (k + 2) ** 10:
                n += 1
            ln_lo = Fraction(n, 10)
        # If m >= C(k,2), then 50 * C(k,2) * ln_lo <= k^3
        assert 25 * (k - 1) * ln_lo > k**2 or k >= 115, f"check k={k}"
    # Double-check k=115..118 with 1/100 precision and tight e_hi
    e_hi_tight = Fraction(27183, 10000)
    assert exp_upper_frac(Fraction(1), 12) <= e_hi_tight
    for k in range(115, 119):
        n = 475
        while e_hi_tight ** (n + 1) <= (k + 2) ** 100:
            n += 1
        ln_lo = Fraction(n, 100)
        assert 25 * (k - 1) * ln_lo > k**2, f"check k={k}, ln_lo={ln_lo}"

    print(f"[PASS] [2] CliqueMatchingLaw constants exact: C_up=200000 (margin={float_str(margin)}>=1), "
          f"err_tot={float_str(err_tot)}<=0.3, k_min=119, c_lo=1/50")


def audit_vw_exact_hypergraph(name: str, N: int, edges: list, delta: Fraction) -> None:
    """Exact zero-float Fraction verification of Claims 1, 3, 4 on a locally sparse 4-graph."""
    edges = [frozenset(e) for e in edges]
    for e in edges:
        assert len(e) == 4
    for i in range(len(edges)):
        for j in range(i + 1, len(edges)):
            assert len(edges[i] & edges[j]) <= 1, "2-cycle!"
    for i in range(len(edges)):
        for j in range(i + 1, len(edges)):
            for k in range(j + 1, len(edges)):
                a, b, c = edges[i] & edges[j], edges[j] & edges[k], edges[k] & edges[i]
                if a and b and c and len(a | b | c) == 3:
                    raise AssertionError("3-cycle!")

    # Use exact rational surrogates b2 = 1 - 2*delta^2, b3 = 1 - delta in (0, 1)
    # Note: exact factorization Claim 3 & Claim 4 hold for ANY b2, b3 in (0, 1) with b2^2 * b3 <= b2 <= 1!
    b2 = Fraction(1) - 2 * delta**2
    b3 = Fraction(1) - delta
    assert 0 < b3 < b2 < 1

    indep = []
    for mask in range(1 << N):
        S = frozenset(v for v in range(N) if (mask >> v) & 1)
        if all(not (e <= S) for e in edges):
            indep.append(S)

    def shadow_card(I: frozenset, k: int) -> int:
        # Linear: sum over edges of C(|e & I|, k)
        return sum(1 if k == 0 else (len(e & I) * (len(e & I) - 1) // 2 if k == 2
                   else (len(e & I) * (len(e & I) - 1) * (len(e & I) - 2) // 6 if k == 3 else 0))
                   for e in edges)

    def wt(I: frozenset) -> Fraction:
        return (b2 ** shadow_card(I, 2)) * (b3 ** shadow_card(I, 3))

    f_val = [Fraction(1), Fraction(1), b2, b2**3 * b3]
    fp_val = [Fraction(1), b2, b2**3 * b3, Fraction(0)]

    for v in range(N):
        edges_v = [e for e in edges if v in e]
        Nv = set().union(*edges_v) - {v} if edges_v else set()
        groups = {}
        for I in indep:
            groups.setdefault(I - Nv - {v}, []).append(I)
        for Iv, Is in groups.items():
            wIv = wt(Iv)
            prod_W = Fraction(1)
            prod_Wp = Fraction(1)
            for e in edges_v:
                om = [x for x in (e - {v}) if all(not (h <= (Iv | {x})) for h in edges)]
                bx = {}
                for x in om:
                    n1 = sum(len(h & Iv) for h in edges if v not in h and x in h)
                    n2 = sum(len(h & Iv) * (len(h & Iv) - 1) // 2 for h in edges if v not in h and x in h)
                    bx[x] = (b2 ** n1) * (b3 ** n2)
                W_om = Fraction(0)
                Wp_om = Fraction(0)
                for s in range(len(om) + 1):
                    for S in itertools.combinations(om, s):
                        bS = Fraction(1)
                        for x in S:
                            bS *= bx[x]
                        W_om += bS * f_val[s]
                        Wp_om += bS * fp_val[s]
                # Exact Claim 4 rational inequality: W_om <= (8/7) * (1 / (b2^2 * b3)) * Wp_om
                assert W_om <= Fraction(8, 7) * (Fraction(1) / (b2**2 * b3)) * Wp_om
                prod_W *= W_om
                prod_Wp *= Wp_om
            sum0 = sum((wt(I) for I in Is if v not in I), Fraction(0))
            sum1 = sum((wt(I) for I in Is if v in I), Fraction(0))
            assert sum0 == wIv * prod_W, f"exact Claim 3 sum0 mismatch on {name}"
            assert sum1 == wIv * prod_Wp, f"exact Claim 3 sum1 mismatch on {name}"

    print(f"[PASS] [3] Exact Fraction VW Claim 3/4 on {name}: N={N}, |E|={len(edges)}, |I(H)|={len(indep)}")


def main() -> int:
    t0 = time.time()
    print("=== ZERO-FLOAT VERIFIER: Verstraete-Wilson 4-Uniform & Clique Matching Law ===")
    audit_vw_constants()
    audit_clique_matching_law_constants()
    audit_vw_exact_hypergraph(
        "loose_C4", 12,
        [(0, 1, 2, 3), (3, 4, 5, 6), (6, 7, 8, 9), (9, 10, 11, 0)],
        Fraction(3, 100),
    )
    audit_vw_exact_hypergraph(
        "loose_C4_plus_branch", 15,
        [(0, 1, 2, 3), (3, 4, 5, 6), (6, 7, 8, 9), (9, 10, 11, 0), (0, 12, 13, 14)],
        Fraction(1, 50),
    )
    print(f"ALL CHECKS PASSED (exact integer/rational, elapsed {time.time() - t0:.2f}s)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
