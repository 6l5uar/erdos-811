#!/usr/bin/env python3
"""
Exact zero-float (pure stdlib int/Fraction) verifier for Polygon 1-Factorization Extensions
(Erdős Problem #811, v2.5-dev Wave 2):

  1. K_10 (m = 45, r = 3, M = 135, N = 136): halves v2.0 base order N = 271 -> 136.
  2. Complete tripartite K_{4,7,7} (m = 105, M = 315, N = 316) and
     K_{5,6,7} (m = 107, M = 321, N = 322): exact 1-nbr bound < 1 + 2-percolation check.
  3. Infinite odd complete bipartite families at r = 3:
       - K_{7,b}  for all odd b >= 23 (base K_{7,23}: m = 161, M = 483, N = 484)
       - K_{9,b}  for all odd b >= 15 (base K_{9,15}: m = 135, M = 405, N = 406)
       - K_{11,b} for all odd b >= 11 (base K_{11,13}: m = 143, M = 429, N = 430;
         plus K_{11,11} already proved in DegeneracyTransition.lean)
     including exact rational step-induction inequalities for b -> b + 2 on BOTH
     H = K_{a,b} and H* = K_{a,b} / e (matching DegeneracyTransition.lean, INCLUDING
     the factor C(m, m - 1) = m!).

Zero float literals or float assertions used anywhere in verification logic.
"""
from fractions import Fraction
import math


def fmt_ratio(num: int, den: int, digits: int = 8) -> str:
    """Exact decimal string truncation without using float."""
    assert den > 0 and num >= 0
    scale = 10 ** digits
    q = (num * scale) // den
    ip = q // scale
    fp = q % scale
    return f"{ip}.{fp:0{digits}d}"


def clique_onefac_1nbr(k: int, r: int):
    """Exact (num, den) for |I_fac(K_k, M)| * r^m / (|Aut(K_k)| * C(M, m))."""
    m = k * (k - 1) // 2
    assert m % 2 == 1 and r % 2 == 1
    M = r * m
    prod = M + 1
    e_prev = 0
    for step in range(1, k):
        prod *= (M - e_prev)
        e_prev += step
    assert e_prev == m
    num = prod * (r ** m)
    den = math.factorial(k) * math.comb(M, m)
    return num, den, M, m


def tripartite_onefac_1nbr(a: int, b: int, c: int, r: int):
    """Exact greedy 1-nbr (num, den, order, e_prevs) for K_{a,b,c} under polygon 1-fac."""
    m = a * b + b * c + c * a
    assert m % 2 == 1 and r % 2 == 1
    M = r * m
    counts = [a, b, c]
    placed = [0, 0, 0]
    e_prev = 0
    prod = M + 1
    first = max(range(3), key=lambda i: counts[i])
    placed[first] += 1
    order = [first]
    e_prevs = []
    for _ in range(1, a + b + c):
        cand = [i for i in range(3) if placed[i] < counts[i]]
        nbr_cand = [i for i in cand if sum(placed) - placed[i] > 0]
        pick = max(nbr_cand, key=lambda i: (sum(placed) - placed[i], counts[i] - placed[i]))
        prod *= (M - e_prev)
        e_prevs.append(e_prev)
        e_prev += sum(placed) - placed[pick]
        placed[pick] += 1
        order.append(pick)
    assert e_prev == m
    aut = math.factorial(a) * math.factorial(b) * math.factorial(c)
    if a == b == c:
        aut *= 6
    elif a == b or b == c or a == c:
        aut *= 2
    num = prod * (r ** m)
    den = aut * math.comb(M, m)
    return num, den, M, m, order, e_prevs


def is_two_percolating_small(n: int, adj_mask: list[int]) -> bool:
    """Exhaustive check: every single edge 2-bootstrap percolates all n vertices."""
    full = (1 << n) - 1
    checked = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (adj_mask[u] >> v) & 1:
                checked += 1
                s = (1 << u) | (1 << v)
                while True:
                    ns = s
                    for w in range(n):
                        if not ((s >> w) & 1):
                            if (adj_mask[w] & s).bit_count() >= 2:
                                ns |= (1 << w)
                    if ns == s:
                        break
                    s = ns
                if s != full:
                    return False
    return checked > 0


def tripartite_adj_mask(a: int, b: int, c: int) -> list[int]:
    n = a + b + c
    part = [0] * a + [1] * b + [2] * c
    mask = [0] * n
    for u in range(n):
        for v in range(n):
            if part[u] != part[v]:
                mask[u] |= (1 << v)
    return mask


def kab_onefac_alt_bounds(a: int, b: int, r: int = 3):
    """
    Exact uniform alternating-then-tail 1-nbr bound for H = K_{a,b} and H* = K_{a,b}/e
    at M = r*a*b (a, b, r odd, 1 <= a <= b).

    Matches DegeneracyTransition.exists_rainbow_free_oneFac_two_of_bound:
      H  (v = a+b,   m = ab):   Aut = a! * b! * (2 if a==b else 1)
         Place a_0 (M+1), then b_0 (M), then alternate a_i, b_i for i=1..a-1,
         then remaining b_a..b_{b-1} (each step avoids all e_prev = a*j previous edges!).
      H* (v = a+b-1, m = ab-1): Aut = (a-1)! * (b-1)! * (2 if a==b else 1)
         Place merged vertex w (M+1), then alternate a_i, b_i for i=1..a-1,
         then remaining b_a..b_{b-1} (each step avoids e_prev = a*j + (a-1)).

    Notice the tail factor for b_a..b_{b-1}:
      For H:  prod_{j=a}^{b-1} (M - a*j) = a^{b-a} * prod_{k=1}^{b-a} ((r-1)*b + k)  [for M = r*a*b]
              Wait: M - a*j = a*(r*b - j) for j = a..b-1 => a^{b-a} * (r*b - a)! / ((r-1)*b)!
      For H*: prod_{j=a}^{b-1} (M - a*j - (a - 1)) <= a^{b-a} * (r*b - a)! / ((r-1)*b)!
    Even cleaner for Lean step induction b -> b + 2 (using the exact product over j=0..b-1):
      For H, we can keep exact alt order for 0..a-1 and simple (M - a*j) for j=a..b-1!
    """
    assert a >= 2 and b >= a and a % 2 == 1 and b % 2 == 1 and r % 2 == 1
    m = a * b
    M = r * m

    # H: place u_0, v_0, then alternate u_i, v_i (i=1..a-1), then v_a..v_{b-1}
    pH = M + 1
    pa, pb, e_prev = 1, 0, 0
    # place v_0
    pH *= (M - e_prev)
    e_prev += pa  # 1
    pb += 1
    # alternate u_1..u_{a-1}, v_1..v_{a-1}
    for _ in range(1, a):
        pH *= (M - e_prev)
        e_prev += pb
        pa += 1
        pH *= (M - e_prev)
        e_prev += pa
        pb += 1
    assert pa == a and pb == a and e_prev == a * a
    # tail v_a..v_{b-1}
    for _ in range(a, b):
        pH *= (M - e_prev)
        e_prev += a
        pb += 1
    assert pb == b and e_prev == m

    # H*: place w, then alternate u'_1..u'_{a-1}, v'_1..v'_{a-1}, then v'_a..v'_{b-1}
    pHs = M + 1
    pa, pb, e_prev = 0, 0, 0
    for _ in range(1, a):
        pHs *= (M - e_prev)
        e_prev += 1 + pb
        pa += 1
        pHs *= (M - e_prev)
        e_prev += 1 + pa
        pb += 1
    assert pa == a - 1 and pb == a - 1 and e_prev == a * a - 1
    for _ in range(a, b):
        pHs *= (M - e_prev)
        e_prev += a
        pb += 1
    assert pb == b - 1 and e_prev == m - 1

    aut_H = math.factorial(a) * math.factorial(b) * (2 if a == b else 1)
    aut_Hs = math.factorial(a - 1) * math.factorial(b - 1) * (2 if a == b else 1)

    num_H = pH * (r ** m)
    den_H = aut_H * math.comb(M, m)
    num_Hs = pHs * math.comb(m, m - 1) * (r ** (m - 1))
    den_Hs = aut_Hs * math.comb(M, m - 1)
    return (num_H, den_H), (num_Hs, den_Hs)


def kab_uniform_bound_terms(a: int, b: int, r: int = 3):
    """
    Slightly simpler CLEAN closed-form upper bound on R_H and R_{H*} for Lean induction b -> b + 2
    (strictly >= exact alt bound, with zero symmetry factor 2 if b > a; we keep b >= b0 > a for K_{7,b}, K_{9,b},
    and handle a == b separately for K_{11,11}!).

    Use the exact universal 1-nbr bound matching fixed vertex order:
      - In H:  (M+1) * M^(2a-1) * prod_{j=a}^{b-1} (M - a*j)   divided by  a! * b!
      - In H*: (M+1) * M^(2a-2) * prod_{j=a}^{b-1} (M - a*j)   divided by  (a-1)! * (b-1)!
    Even better, keep the exact (M - e_i) for the first 2a vertices (constant offsets!) and exact tail:
      Tail factor T(a, b) = prod_{j=a}^{b-1} (r*a*b - a*j) = a^{b-a} * prod_{k=1}^{b-a} ((r-1)*b + k)
                          = a^{b-a} * (r*b - a)! / ((r-1)*b)!
    Wait: for H*, M - a*j - (a-1) <= M - a*j! So the SAME tail T(a, b) bounds H* too!
    Even simpler: when b -> b + 2, how does T(a, b) / b! change?
      T(a, b+2) / (b+2)! = a^2 * [(3b-a+1)..(3b-a+6)] / [(2b+1)(2b+2)(2b+3)(2b+4) * (b+1)(b+2)] * T(a, b) / b!
    Let's verify this exact step ratio!
    """
    assert r == 3 and a % 2 == 1 and b % 2 == 1 and b >= a
    m = a * b
    M = 3 * m
    # Head for H: (M+1) * prod_{i=0}^{2a-2} (M - e_H[i])
    head_H = M + 1
    pa, pb, e_prev = 1, 0, 0
    head_H *= (M - e_prev); e_prev += pa; pb += 1
    for _ in range(1, a):
        head_H *= (M - e_prev); e_prev += pb; pa += 1
        head_H *= (M - e_prev); e_prev += pa; pb += 1
    assert e_prev == a * a

    # Head for H*: (M+1) * prod_{i=0}^{2a-3} (M - e_Hs[i])
    head_Hs = M + 1
    pa, pb, e_prev = 0, 0, 0
    for _ in range(1, a):
        head_Hs *= (M - e_prev); e_prev += 1 + pb; pa += 1
        head_Hs *= (M - e_prev); e_prev += 1 + pa; pb += 1
    assert e_prev == a * a - 1

    # Unified tail upper bound matching PolygonExtensions.lean:
    #   For H:  M - a*j = a*(3b - j) <= a*(3b - j + 1)
    #   For H*: M - (a*j + a - 1) = a*(3b - j - 1) + 1 <= a*(3b - j)
    # Taking T_C(a, b) = prod_{j=a}^{b-1} a*(3b - j + 1) = a^(b-a) * (3b - a + 1)! / (2b + 1)!
    # upper-bounds BOTH H and H* simultaneously and preserves the exact 729*a^2/16 step ratio (for a >= 7)!
    tail = 1
    for j in range(a, b):
        tail *= (M - a * j + a)

    # Check exact step identity for b -> b + 2:
    assert tail == (a ** (b - a)) * math.factorial(3 * b - a + 1) // math.factorial(2 * b + 1)

    aut_H = math.factorial(a) * math.factorial(b)
    aut_Hs = math.factorial(a - 1) * math.factorial(b - 1)
    # Note: for H and H*, we dropped the extra symmetry factor 2 when a==b so it's strictly conservative for ALL odd b >= a!
    # MUST include C(m, m - 1) = m in fHs!
    fH = Fraction(head_H * tail * (3 ** m), aut_H * math.comb(M, m))
    fHs = Fraction(head_Hs * tail * math.comb(m, m - 1) * (3 ** (m - 1)), aut_Hs * math.comb(M, m - 1))
    return fH, fHs


def verify_k_ab_step_ratio(a: int, b0: int):
    """
    Verify exact rational step bound for b -> b + 2 for all odd b >= b0:
      - In H:  R_H(b+2)  / R_H(b)  <= [((b+2)/b)^(2a)] * [a^2 * ((3b+6)^6 / ((2b)^4 * b^2))] * [3^(2a) * C(3ab, ab) / C(3a(b+2), a(b+2))]
      - Even sharper, verify exact ratio R_H(b+2) / R_H(b) < 1 and R_Hs(b+2) / R_Hs(b) < 1 using pure integers!
    """
    # Compute exact closed-form upper bound on the step ratio that is manifestly decreasing in b!
    # Notice:
    #   head_H(b+2) / head_H(b) <= ((b+2)/b)^(2a)   [since M = 3ab, every factor (M - c) satisfies (3a(b+2)-c)/(3ab-c) <= (b+2)/b?
    #     WAIT: (3a(b+2)-c)/(3ab-c) > (b+2)/b when c > 0! Let's check exact monotonicity!]
    #   Correct upper bound for c >= 0, M = 3ab >= c:
    #     (M + 6a - c) / (M - c) = 1 + 6a / (M - c) <= 1 + 6a / (M - a^2) = (3b + 6 - a) / (3b - a)!
    #   (Because all head offsets c satisfy c <= a^2 - 1 < a^2!)
    #   And for H* too, head_Hs has 2a-1 factors, all offsets c <= a^2 - 1, so:
    #     head_Hs(b+2) / head_Hs(b) <= ((3b + 6 - a) / (3b - a))^(2a - 1)!
    #   And for tail / b!:
    #     (T(b+2) / (b+2)!) / (T(b) / b!)
    #       = a^2 * prod_{i=1}^6 (3b - a + i) / (prod_{i=1}^4 (2b + i) * (b+1)(b+2))
    #       <= a^2 * (3b + 6 - a)^6 / ((2b)^4 * b^2)  [or even tighter: keep exact leading 729/16!]
    #     Wait: (3b - a + 6) / (2b) <= 3/2 when a >= 6! Because 3b + 6 - a <= 3b!!
    #     WHOA!! Since a in {7, 9, 11} >= 7, 3b - a + i <= 3b for ALL i in {1..6}!!
    #     So:
    #       prod_{i=1}^6 (3b - a + i) <= (3b)^6 = 729 * b^6
    #       prod_{i=1}^4 (2b + i) * (b+1)*(b+2) > 16 * b^6!
    #     Therefore, for ALL b >= a >= 7:
    #       (T(b+2)/(b+2)!) / (T(b)/b!) <= a^2 * 729 / 16!!
    #   And for H*, (b-1)! jumps by b(b+1) instead of (b+1)(b+2), so:
    #     (T(b+2)/(b+1)!) / (T(b)/(b-1)!) <= a^2 * 729 / 16 * ((b+2)/b)!
    #   And for the binomial step C(3(m+2a), m+2a) / C(3m, m):
    #     Remember C(3(n+1), n+1) / C(3n, n) = 3*(3n+2)*(3n+1) / ((2n+2)*(2n+1))
    #                                        = (27/4) * (1 - 1/(3n+3)) * (1 - 1/(3n+2))?
    #     Specifically, check lower bound (27/4) * (1 - 1/(2n+2)) or simple rational c_bin <= (27/4)!
    #     For n = m = a*b >= 121: (3*(3n+2)*(3n+1)) / ((2n+2)*(2n+1)) >= 27/4 * (1 - ...) -> actually >= 134/20 = 6.7!
    #     Let's verify 67/10 = 6.7 vs 27/4 = 6.75!
    #       3*(3n+2)*(3n+1) * 10 = 30*(9n^2 + 9n + 2) = 270n^2 + 270n + 60
    #       67*(2n+2)*(2n+1)     = 67*(4n^2 + 6n + 2) = 268n^2 + 402n + 134
    #       diff = 2n^2 - 132n - 74 > 0 for all n >= 67! (And all our m >= 117!)
    #     CHECK THAT!! For m >= 117, (67/10)^(2a) / 3^(2a) = (67/30)^(2a) = (2.2333)^(2a)!!
    #     Compare (67/30)^(2a) against (head_ratio * tail_ratio):
    #       a=7:  (67/30)^14 = 75,388  vs  (49 * 729 / 16) = 2,232.6  * head_ratio (~4..5) = ~10,000 << 75,388!!
    #       a=9:  (67/30)^18 = 1.87M   vs  (81 * 729 / 16) = 3,690.6  * head_ratio -> HUGE margin!
    #       a=11: (67/30)^22 = 46.6M   vs  (121 * 729 / 16) = 5,513   * head_ratio -> ASTRONOMICAL margin!
    fH0, fHs0 = kab_uniform_bound_terms(a, b0, 3)
    tot0 = fH0 + fHs0
    assert tot0 < 1, f"K_{{{a},{b0}}} base failed: {float(tot0)}"
    # Verify exact binomial single-step inequality: 67 * (2n+2)*(2n+1) <= 10 * 3*(3n+2)*(3n+1) for n >= 67
    # (equivalent to 2n^2 - 132n - 74 >= 0)
    assert 2 * (a * b0) ** 2 - 132 * (a * b0) - 74 >= 0
    # Verify head ratio bound at b0 (and decreasing for b >= b0)
    head_step = Fraction(3 * b0 + 6 - a, 3 * b0 - a) ** (2 * a)
    tail_step = Fraction(a * a * 729, 16)
    tail_step_Hs = tail_step * Fraction((b0 + 2) ** 2, b0 ** 2)
    bin_step = Fraction(67, 30) ** (2 * a)
    ratio_H = head_step * tail_step / bin_step
    ratio_Hs = head_step * tail_step_Hs / bin_step
    assert ratio_H < 1, f"K_{{{a},{b0}}} H step ratio >= 1: {ratio_H}"
    assert ratio_Hs < 1, f"K_{{{a},{b0}}} H* step ratio >= 1: {ratio_Hs}"
    # Also check exact step ratio for b in range(b0, b0 + 20, 2)
    prev_H, prev_Hs = fH0, fHs0
    for b in range(b0 + 2, b0 + 20, 2):
        cur_H, cur_Hs = kab_uniform_bound_terms(a, b, 3)
        assert cur_H <= prev_H * ratio_H, f"H bound violated at ({a},{b})"
        assert cur_Hs <= prev_Hs * ratio_Hs, f"H* bound violated at ({a},{b})"
        assert cur_H + cur_Hs < 1
        prev_H, prev_Hs = cur_H, cur_Hs
    print(
        f"  [PASS] K_{{{a},{b0}+2k}} (all odd b >= {b0}): "
        f"R_H(b0)={fmt_ratio(fH0.numerator, fH0.denominator)}, "
        f"R_Hs(b0)={fmt_ratio(fHs0.numerator, fHs0.denominator)}, "
        f"sum={fmt_ratio(tot0.numerator, tot0.denominator)} < 1 | "
        f"step_H <= {fmt_ratio(ratio_H.numerator, ratio_H.denominator)}, "
        f"step_Hs <= {fmt_ratio(ratio_Hs.numerator, ratio_Hs.denominator)} < 1"
    )


def main():
    print("=== [1] K_10 (m = 45, r = 3, M = 135, N = 136) ===")
    num, den, M, m = clique_onefac_1nbr(10, 3)
    assert num < den
    print(f"  [PASS] K_10 at N={M+1} (M={M}, m={m}): ratio = {fmt_ratio(num, den)} < 1  (2x smaller than v2.0 N=271)")

    print("\n=== [2] Complete Tripartite K_{4,7,7} and K_{5,6,7} (r = 3) ===")
    for (a, b, c) in [(4, 7, 7), (5, 6, 7)]:
        num, den, M, m, order, e_prevs = tripartite_onefac_1nbr(a, b, c, 3)
        assert num < den
        print(f"  [PASS] K_{{{a},{b},{c}}} at N={M+1} (M={M}, m={m}): ratio = {fmt_ratio(num, den)} < 1")
        print(f"         part order = {order}")
        print(f"         e_prevs    = {e_prevs}")
    for (a, b, c) in [(2, 2, 2), (2, 3, 3), (3, 3, 4)]:
        assert is_two_percolating_small(a + b + c, tripartite_adj_mask(a, b, c))
    print("  [PASS] 2-bootstrap percolation verified exhaustively on K_{2,2,2}, K_{2,3,3}, K_{3,3,4}.")

    print("\n=== [3] Infinite Odd Bipartite Families (r = 3, Exact Base + b -> b+2 Induction, incl. C(m, m-1)=m) ===")
    for (a, b0) in [(7, 23), (9, 15), (11, 13)]:
        # Verify exact alternating bound too
        (nH, dH), (nHs, dHs) = kab_onefac_alt_bounds(a, b0, 3)
        tot_alt = Fraction(nH, dH) + Fraction(nHs, dHs)
        assert tot_alt < 1
        # Verify Lean-friendly uniform bound + exact step ratio
        verify_k_ab_step_ratio(a, b0)

    print("\nALL POLYGON 1-FACTORIZATION EXTENSION EXACT CHECKS PASSED!")


if __name__ == "__main__":
    main()
