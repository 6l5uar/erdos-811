#!/usr/bin/env python3
"""
Exact zero-float pure-stdlib Tier B verifier for `lean/Erdos811/SuperlinearBookPacking.lean`.

Verifies (using only `int`, `fractions.Fraction`, `math.comb`):
1. Master algebraic criterion `(b - 1)^(b - 1) * w_den^(b - 1) < 2 * b^(b + 1) * w_num^(b - 1)`
   across `b = 2..30`, together with the resulting slope `(2b + 1) * w_den / (w_den - w_num)`.
2. Universal all-`b` logarithmic saving `w* = b / (b + ln(2b^2))`: exact rational Taylor
   lower/upper brackets on `ln(2b^2)` confirming strict criterion feasibility for `b = 2..30`.
3. Sharp concrete instances:
   - `K_4^- = B_2` exact limiting slope `16/3 = 5.3333... r` (`p/q = 1601/300`, `534/100`, `161/30`).
   - `r B_3` at `w = 4/25`, slope `25/3 = 8.3333... r` (`-35.9%` vs `13 r`, beating Wave 1 `8.75 r`).
   - `r B_4` at `w = 6/25`, slope `225/19 = 11.8421... r` (beating Wave 1 Tier B `12.329 r`).
4. Polynomial tangent inequality `b * y0^(b-1) * y - (b-1) * y0^b <= y^b` on an exact rational grid.
5. Error budget scaling `book_error_bound_eps`: `1/(2K)` + `1/(2K)` = `1/K` precision across `K = 4, 8, 20, 100`.
"""

from fractions import Fraction
import math
import sys


def ln_rational_bracket(x: Fraction, terms: int = 80):
    """Exact rational lower/upper bracket on ln(x) for integer/rational x > 1 via
    ln(x) = 2 * sum_{j>=0} u^(2j+1) / (2j+1) with u = (x - 1) / (x + 1) in (0, 1)."""
    assert x > 1
    u = (x - 1) / (x + 1)
    u2 = u * u
    p = u
    lo = Fraction(0)
    for j in range(terms):
        lo += 2 * p / (2 * j + 1)
        p *= u2
    # Remainder <= 2 * p / ((2*terms + 1) * (1 - u^2))
    rem = 2 * p / ((2 * terms + 1) * (1 - u2))
    return lo, lo + rem


def check_master_criterion(b: int, w_num: int, w_den: int) -> bool:
    assert b >= 2 and 1 <= w_num < w_den
    lhs = (b - 1) ** (b - 1) * w_den ** (b - 1)
    rhs = 2 * b ** (b + 1) * w_num ** (b - 1)
    return lhs < rhs


def slope_frac(b: int, w_num: int, w_den: int) -> Fraction:
    return Fraction((2 * b + 1) * w_den, w_den - w_num)


def find_best_rational_w(b: int, den: int = 1000):
    lo, hi = 1, den - 1
    best = None
    while lo <= hi:
        mid = (lo + hi) // 2
        if check_master_criterion(b, mid, den):
            best = mid
            hi = mid - 1
        else:
            lo = mid + 1
    assert best is not None
    return best, den


def verify_tangent_inequality():
    checked = 0
    for b in (2, 3, 4, 5, 7, 10):
        for y0_num in (1, 2, 3, 5):
            y0 = Fraction(y0_num, 6)
            for y_num in range(0, 13):
                y = Fraction(y_num, 4)
                lhs = b * (y0 ** (b - 1)) * y - (b - 1) * (y0 ** b)
                rhs = y ** b
                assert lhs <= rhs, f"Tangent failed at b={b}, y0={y0}, y={y}"
                checked += 1
    return checked


def verify_all_b_log_saving():
    rows = []
    for b in range(2, 31):
        # Bracket ln(2 * b^2) cleanly by factoring into powers of 2 and residual in (1, 2)
        val = Fraction(2 * b * b)
        p2 = 0
        while val >= 2:
            val /= 2
            p2 += 1
        ln2_lo, ln2_hi = ln_rational_bracket(Fraction(2), terms=40)
        if val > 1:
            r_lo, r_hi = ln_rational_bracket(val, terms=40)
        else:
            r_lo, r_hi = Fraction(0), Fraction(0)
        L_lo = p2 * ln2_lo + r_lo
        L_hi = p2 * ln2_hi + r_hi
        assert L_lo > 0 and L_hi >= L_lo

        # Conservative rational w_star = b / (b + L_hi) <= b / (b + ln(2b^2))
        w_star_lo = Fraction(b) / (b + L_hi)
        assert 0 < w_star_lo < 1
        assert check_master_criterion(b, w_star_lo.numerator, w_star_lo.denominator), (
            f"All-b log saving failed at b={b}"
        )
        # Check algebraic identity: (1 + L/(b-1))^(b-1) <= exp(L) = 2b^2 implies strict criterion
        # via (1 + L/b)^(b-1) < (1 + L/(b-1))^(b-1) <= 2b^2.
        step_lhs = (1 + L_hi / b) ** (b - 1)
        step_mid = (1 + L_hi / (b - 1)) ** (b - 1)
        assert step_lhs < step_mid

        w_num, w_den = find_best_rational_w(b, den=1000)
        s_best = slope_frac(b, w_num, w_den)
        s_log = (2 * b + 1) * (1 + Fraction(b) / L_lo)
        assert s_best < s_log, f"Best slope not below log bound at b={b}"
        rows.append((b, w_num, w_den, s_best, s_log))
    return rows


def verify_sharp_instances():
    # 1. K_4^- = B_2 exact limiting slope 16/3
    for p, q in ((161, 30), (534, 100), (1601, 300), (16001, 3000)):
        assert 16 * q < 3 * p
        w_num = p - 5 * q
        w_den = p
        assert check_master_criterion(2, w_num, w_den)
        assert slope_frac(2, w_num, w_den) == Fraction(p, q)
    # Boundary sharpness: 16/3 itself has equality (w = 1/16)
    assert (2 - 1) ** 1 * 16 ** 1 == 2 * (2 ** 3) * (1 ** 1)

    # 2. r B_3 at w = 4/25 -> 25/3 = 8.3333...
    assert check_master_criterion(3, 4, 25)
    assert slope_frac(3, 4, 25) == Fraction(25, 3)
    assert Fraction(25, 3) < Fraction(35, 4)  # beats Wave 1's 8.75r
    assert Fraction(25, 3) < Fraction(13, 1)  # beats Paper IV's 13r

    # 3. r B_4 at w = 6/25 -> 225/19 = 11.8421...
    assert check_master_criterion(4, 6, 25)
    assert slope_frac(4, 6, 25) == Fraction(225, 19)
    assert Fraction(225, 19) < Fraction(12329, 1000)  # beats Wave 1 Tier B 12.329r

    # 4. Error budget split 1/(2K) + 1/(2K) = 1/K and hom coefficient (1 - 1/(2K)) - 1/(2K) = 1 - 1/K
    for K in (4, 8, 20, 100):
        err = Fraction(1, 2 * K) + Fraction(1, 2 * K)
        assert err == Fraction(1, K)
        assert (1 - Fraction(1, 2 * K)) - Fraction(1, 2 * K) == 1 - Fraction(1, K)
        # Check book_error_bound_eps factor cancellation: 3 * (1 / (12 * K)) = 1 / (4 * K)
        assert 3 * Fraction(1, 12 * K) == Fraction(1, 4 * K)
        assert 2 * Fraction(1, 4 * K) == Fraction(1, 2 * K)


def main():
    tang_cnt = verify_tangent_inequality()
    rows = verify_all_b_log_saving()
    verify_sharp_instances()
    b2_slope = rows[0][3]
    b3_slope = rows[1][3]
    b4_slope = rows[2][3]
    b30 = rows[-1]
    print("SUPERLINEAR BOOK PACKING EXACT VERIFIER: PASS")
    print(f"  tangent checks          : {tang_cnt}/{tang_cnt} PASS")
    print(f"  all-b log saving (2..30): {len(rows)}/{len(rows)} PASS")
    print(f"  b=2 K_4^- best/1000     : {b2_slope} (limit 16/3)")
    print(f"  b=3 B_3   cert (4/25)   : 25/3 (best/1000 = {b3_slope})")
    print(f"  b=4 B_4   cert (6/25)   : 225/19 (best/1000 = {b4_slope})")
    print(f"  b=30 B_30 best/1000     : w={b30[1]}/{b30[2]}, slope={b30[3]} < log={b30[4]}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
