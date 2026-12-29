#!/usr/bin/env python3
"""
Post-v2.0 Track B Frontier Probe:
  1. K_{5,b} even b analysis (cyclic r-partition r=2,3: 1-nbr vs AP worst-case vs
     2-nbr / bounded-multiplicity bounds + Polygon 1-factorization even-b check).
  2. K_{2,4} (m=8) and K_{2,5} (m=10):
     - Exhaustive cyclic / Abelian / subgroup-coset scan for (K_{2,b}, K_{2,b}/e)-free
       balanced m-colorings on small orders.
     - Bounded CaDiCaL SAT probe (max 20s each) on K_{17} (m=8, t=2) and K_{21} (m=10, t=2).
  3. General K_{2,b} (b in {7, 8, 9, 11}): algebraic construction & quotient scan.

Single-threaded, strictly time-bounded.
"""
import math
import time
from fractions import Fraction
from itertools import combinations
from pysat.solvers import Cadical195


def is_prime_power(q: int) -> bool:
    if q < 2:
        return False
    for p in range(2, int(math.isqrt(q)) + 1):
        if q % p == 0:
            x = q
            while x % p == 0:
                x //= p
            return x == 1
    return True


def analyze_k5b_even():
    print("=== [Track B1] K_{5,b} Even b Analysis ===")
    # 1. Cyclic r-partition asymptotic bases (r = 2, 3, 4) for K_{5,b}:
    #    1-nbr base: 2*5*r / (r/(r-1))^{5*(r-1)}
    #    Wait: for fixed A of size 5, placing b vertices of B sequentially, each avoiding |U_A| distinct distances
    #    from A:
    #      if U_A = 10 (generic, all 5 pairwise diffs distinct & no 3-term AP), each vertex avoids 10 ->
    #        ratio base = (10r / (10r - 10))? No, in Z_N (N = 2*5*r*b + 1), each vertex of B avoids 10*b?
    #        NO: for B vertices, each vertex v_j adds 5 edges to A, avoiding 5*j already-used distances!
    #        Wait: the NUMBER of valid v_j avoiding 5*j already-used distances of size 2 each is N - 10*j = 10*r*b - 10*j.
    #        Product over j=0..b-1 divided by b! = 10^b * C(r*b, b).
    #        Ratio = (2*5*r)^5 * (r^5*b)^... Wait: the ratio of 10^b * C(r*b, b) * r^{5b} / C(5*r*b, 5b):
    #        C(r*b, b) ~ ((r^r)/(r-1)^(r-1))^b
    #        C(5*r*b, 5b) ~ ((r^r)/(r-1)^(r-1))^(5b)
    #        So 10^b * C(r*b, b) * r^{5b} / C(5*r*b, 5b) has exponential base:
    #          10 * r^5 / (r^r / (r-1)^(r-1))^4 = 10 * r * ((r-1)/r)^{4(r-1)}!
    print("  [Cyclic r-partition 1-nbr base vs AP-worst-case base (a=5)]")
    for r in (2, 3, 4, 5):
        # 1-nbr:
        b1 = Fraction(2 * 5 * r) * Fraction(r - 1, r) ** (4 * (r - 1))
        # AP A = {0, 1, 2, 3, 4}: each v in Z_N has 5 edges v-0, v-1, v-2, v-3, v-4.
        # In the cycle/path graph, |D(v) cup D(v')| for 2 vertices sharing a diff is <= 8.
        # Wait: exact first-moment factor for AP A={0,1,2,3,4}:
        # The distance multiset of a single v is {v, v-1, v-2, v-3, v-4}, a length-5 run.
        # Picking b vertex-disjoint runs of length 5 (also avoiding -run!) inside {1, ..., rm}:
        # Roughly C(rm - 4b, b) (with sign 2^b) -> asymptotic factor vs C(rm, b):
        # For r=2 (m=5b, rm=10b): stars-and-bars gives (rm - 4b choose b) = (6b choose b) vs (10b choose b)!
        # Wait: with 2^b orientations, base = 2 * ((6^6 / 5^5) / (10^10 / 9^9)) * (r/(r-1))^{4(r-1)}?
        # Let's check exact stars-and-bars base for a=5:
        #   Number of b-subsets of [1, rm] with pairwise gap >= 5 is C(rm - 4b + 4, b).
        #   Divided by C(rm, b) = ((r*5 - 4)^{5r-4} / (r*5 - 5)^{5r-5}) / ((5r)^{5r} / (5r-1)^{5r-1}).
        #   Wait: exact factor from gap >= a (with ± symmetry doubling choice for each v => 2^b):
        #   Actually half of Z_N is [1, rm]; a vertex v in [1, rm] uses {v, v-1, ..., v-a+1};
        #   a vertex v in [rm+1, 2rm] uses {N-v, N-v+1, ..., N-v+a-1} (a run of length a in [1, rm] too!).
        #   So EXACT count of valid B-sets (size b, unordered) with A={0,1,2,3,4} is <= 2^b * C(rm - 4b + 4, b)!
        #   (With factor 2^b for picking + or - for each run.)
        #   Compare 2^b * C(rm - 4b, b) * r^{5b} / C(5rb, 5b):
        num = Fraction(2) * Fraction((5 * r - 4) ** (5 * r - 4), (5 * r - 5) ** (5 * r - 5))
        den = Fraction(5 * r, 5 * r - 1) ** (5 * r - 1) * (Fraction(r ** r, (r - 1) ** (r - 1)) ** 5) / (Fraction(r) ** 5)
        # Simpler: C(5rb - 4b, b) ~ ((5r-4)^(5r-4) / ((5r-5)^(5r-5) * 1))^b,
        # C(5rb, 5b) ~ ((5r)^(5r) / ((5r-5)^(5r-5) * 5^(5)))^b!
        # WAIT: (5r-5)^(5r-5) CANCELS!!
        # Base = 2 * r^5 * (5r-4)^(5r-4) / ((5r)^(5r) / 5^5) = 2 * r^5 * 5^5 * (5r-4)^(5r-4) / (5r)^(5r)
        #      = 2 * (5r-4)^(5r-4) / (5r)^(5r-5) = 2 * ((5r-4)/(5r))^(5r-4) * 5r... WAIT:
        #      r^5 * 5^5 = (5r)^5!
        #      So C(5rb-4b, b) * r^{5b} / C(5rb, 5b) has base:
        #        (5r-4)^(5r-4) / (5r)^(5r-5) = 5r * (1 - 4/(5r))^(5r-4)? Wait check r=2, b=10!
        #        r=2: (10*2)^5 / C(100,50) * C(60, 10) = 2^10 * ... let's compute DIRECTLY!
        b = 40
        m = 5 * b
        rm = r * m
        exact_ap_40 = Fraction((2 ** b) * math.comb(rm - 4 * b, b) * (r ** m), math.comb(rm, m))
        exact_ap_41 = Fraction((2 ** (b + 1)) * math.comb(r * 5 * (b + 1) - 4 * (b + 1), b + 1) * (r ** (5 * (b + 1))),
                               math.comb(r * 5 * (b + 1), 5 * (b + 1)))
        ap_base = exact_ap_41 / exact_ap_40
        # 1-nbr exact base:
        exact_1n_40 = Fraction((10 ** b) * math.comb(r * b, b) * (r ** m), math.comb(rm, m))
        exact_1n_41 = Fraction((10 ** (b + 1)) * math.comb(r * (b + 1), b + 1) * (r ** (5 * (b + 1))),
                               math.comb(r * 5 * (b + 1), 5 * (b + 1)))
        n1_base = exact_1n_41 / exact_1n_40
        # General exact formula for 1-nbr:
        # 10^b * C(rb, b) / C(5rb, 5b) * r^(5b) = 10 * ((r^r/(r-1)^(r-1)) / (r^r/(r-1)^(r-1))^5) * r^5
        #   Wait: (r^r/(r-1)^(r-1))^(1-5) = ((r-1)^(r-1)/r^r)^4!
        #   Multiply by 10 * r^5 = 10 * r * ((r-1)/r)^(4(r-1))! Check matches n1_base:
        print(f"    r={r}: 1-nbr base = {float(b1):.5f} (b=40 step={float(n1_base):.5f}) | AP-run exact base(b=40->41) = {float(ap_base):.5f}")

    # 2. Check the exact AP base for r=2:
    #    For ANY set A of 5 vertices in Z_N, what is the MAXIMUM number of valid B-sets of size b
    #    avoiding pairwise color collisions across A?
    #    A single vertex v uses the 5-set { ±(v - a) mod N : a in A }.
    #    Notice the 2-shift map: v in Z_N maps to v + d. In cyclic r-partition, N = 10rb + 1 is odd.
    #    Look at the EXACT reason 1-nbr gives 1.25 (r=2) and 1.17055 (r=3), while AP-run gives 0.93312 (r=2):
    #    For ANY 5-set A, how big can the count of b disjoint translates (A - v) mod N (disjoint from -(A - v)) be?
    #    By the Polygon 1-factorization at r=3, N = 15b + 1 (even, requires b odd):
    #      Why did b have to be odd? Because M = r*m = 15*b must be ODD for K_{M+1} to have a polygon 1-factorization!
    #    Wait: what about a 1-factorization of K_{M+1} for EVEN M? NO — K_{M+1} has an odd number of vertices when M is even,
    #      so it has NO 1-factorization (only a near-1-factorization, matching size M/2, 1 vertex left out per color)!
    #    HOLD ON! For EVEN b, what about K_{rm+1} (m = 5b even) with a **2-factorization** or **Polygon 1-factorization at r = 2 or r = 4**?
    #      No: rm is even whenever m is even!
    #      Wait: in a balanced r-partition of a 1-factorization of K_{2rm} (N = 2rm, each color has size rm),
    #      NO: balanced coloring of K_N with m colors requires m | (N - 1)!
    #      For N = 2rm, m | (2rm - 1) is FALSE (unless m=1).
    #      For N = rm + 1, we need m | rm (always true) and each color is a t-factor of K_{rm+1}.
    #      When t = r is EVEN (e.g., r = 2, 4): a 2-factorization of K_{2m+1} (Hamilton decomposition!) EXISTS for every m >= 1!
    #      Wait: Walecki's decomposition decomposes K_{2m+1} into m Hamilton cycles C_1, ..., C_m (2-factors, degree t=2)!
    #      In Walecki's decomposition, take ANY 2-factorization into rm/2? No, K_{rm+1} has r*m/2 Hamilton cycles (if r even).
    #      Group them into m 2-factors? No, r=2 gives m Hamilton cycles (t=2). If you pick a random r-partition of M = rm/2 Hamilton cycles...
    #      WAIT A SECOND!
    #      For r = 2: there are M = m Hamilton cycles! Every color class is 1 Hamilton cycle -> you can't partition M cycles into m classes of size r=2 unless you take r=4 (M = 2m Hamilton cycles, pair them into m colors)!
    #      FOR r = 4 (EVEN!), K_{4m+1} decomposes into M = 2m Hamilton cycles (Walecki: vertices 0..4m-1 + inf; cycle j connects inf-j, j+1-j-1, ...)!
    #      Each Hamilton cycle is a 2-factor, so a random 2-partition (group the 2m cycles into m pairs!) gives a balanced 4-factorization of K_{4m+1}!
    #      Wait: the probability that e distinct cycles land in m/2? No, C(2m, 2) -> probability e distinct cycles land in e distinct pairs out of m:
    #        ratio = (m*(m-1)*...*(m-e+1)) * 2^e / (2m*(2m-1)*...*(2m-e+1)) -> (1)^e! (No binomial gain, because each color has only 2 cycles -> r=2!)
    #      To get r=3 gain with Hamilton cycles, use **t = 6** (r = 3 pairs of Hamilton cycles, M = 3m Hamilton cycles on K_{6m+1}, N = 6m + 1)!
    #      Wait: in a random 3-partition of M = 3m Hamilton cycles on K_{6m+1} (valid for ALL b, EVEN AND ODD!!):
    #        Each vertex v has 2 edges per Hamilton cycle (degree 2), so placing vertices alternately gives:
    #        - Each vertex avoids at most 2 * e_prev (Wait: same as cyclic r-partition, which gave 1.17055 at r=3!).
    #      Aha! The Polygon 1-factorization worked for K_{5,b} (odd b) specifically because each 1-factor has degree **1** (not 2!),
    #      so each edge hits 1 vertex instead of 2!
    #    CHECK: What about **K_{2rm} = K_{rm+1} - ...**? No, balanced coloring of K_n needs n = mt + 1.
    #    WAIT: What about a **near-1-factorization**? Not balanced.
    #    What about a **cyclic r-partition of a 1-factorization on K_{5b+1}**? Needs 5b odd -> b odd!
    #    What about **r = 3, K_{5, b} with b EVEN: can we beat 1.17055 using 2-nbr (or 3-nbr) bound on cyclic r-partition, OR using a 1-factorization of K_{M+1} where M is odd and m = 5b is NOT dividing M?** No, balanced needs m | M.
    #    WAIT A SECOND!
    #    Can we use **1-factorization of K_{M+1}?** Balanced coloring of K_{mt+1} has t = M = r*m (impossible since each color is a 1-factor only if t=1 -> M=m), OR each color is a union of t 1-factors (so t | ? No, N = mt + 1 must be even => m*t must be ODD => BOTH m AND t must be ODD!!).
    #    WAIT: for K_{5, b} with b EVEN, m = 5b is EVEN, so n = mt + 1 is ALWAYS ODD, so EVERY color class has degree t EVEN (no 1-factor exists!).
    #    THEREFORE, for K_{5, b} with b even, **cyclic r-partition with a sharper bound (2-nbr / gap / additive energy)** is the exact natural weapon!
    print("\n  [Exact 2-nbr bound check for cyclic r-partition of K_{5,b} (even b)]")
    # For a fixed 5-set A = {a_0, a_1, a_2, a_3, a_4} in Z_N (N = 2rm + 1, m = 5b):
    # Count sequences (v_0, ..., v_{b-1}) in Z_N \ A with all 5b distances D(v_j, A) distinct.
    # In the 1-nbr bound, vertex v_j avoids the 5j already-used distances from a_0 alone -> 10*j forbidden -> N - 10*j.
    # What if vertex v_j avoids BOTH a_0 AND a_1?
    # For a fixed distance set S of size 5j (2*5j signed diffs +-S), how many v satisfy (v - a_0) in +-S OR (v - a_1) in +-S?
    # By inclusion-exclusion: |T_0 cup T_1| = 2*|+-S| - |+-S cap (+-S + d)| where d = a_1 - a_0!
    # Wait: if F_0 is an AP of step d, then |+-S cap (+-S + d)| is ~|+-S| (only 1 or 2 gained).
    # Instead, if we average over A (sum over a_0, a_1, a_2, a_3, a_4 in Z_N!!):
    # For a FIXED S of size k = 5j, sum_{a_1} |T_0 cap T_1| = (2k)^2 = 4k^2!
    # So the AVERAGE |T_0 cup T_1| = 4k - 4k^2 / N = 4k(1 - k/N)!
    # When k = 5j runs from 0 to 5b = m, and N = 2rm + 1:
    #   4k/N = 4*(5j)/(10rb) = 2j/(rb) -> fraction of Z_N avoided by {a_0, a_1} is ~ 1 - (1 - k/rm)^2!
    #   For a_0..a_4 ALL 5 vertices of A (independent random!):
    #   Fraction of Z_N surviving at step j (when k/rm = j/(rb) = x/r, where x = j/b in [0,1]) is:
    #     (1 - x/r)^5  (compared to 1-nbr's (1 - x/r)!!)!
    #   Wait: let's compute the exact ideal 5-nbr base AND the 2-nbr base AND the Bonferoni N2 base for K_{5,b}!
    for r in (2, 3, 4):
        # Numerical integration of exp( integral_0^1 ln((1 - x/r)^s) dx ) for s = 1, 2, 3, 4, 5
        # Exact closed form of integral_0^1 ln(1 - x/r) dx = -(r-1)*ln((r-1)/r) - 1 ... Wait:
        #   int_0^1 ln(1 - x/r) dx = -r * [ (1 - 1/r) ln(1 - 1/r) - (1 - 1/r) + 1 ]
        #                          = -(r - 1) ln(1 - 1/r) - 1? Let's check: r=2 -> -ln(1/2) - 1 = ln 2 - 1 = -0.30685.
        #   Wait: int_0^1 ln(1 - x/2) dx = 2 * [u ln u - u]_{1}^{1/2} = 2*(0.5*(-ln 2) - 0.5 + 1) = 1 - ln 2? No, du = -dx/2 => -2 * [u ln u - u]_1^{1/2} = 2*(u ln u - u)|_{1/2}^1 = 2*(-1 - (-0.5 ln 2 - 0.5)) = ln 2 - 1!
        #   For general r: F_1(r) = exp(int_0^1 ln(1 - x/r) dx) = (r - 1)^{r-1} / (r^{r-1} * e) * ... wait:
        #   (r-1)*ln((r-1)/r) - 1? Check r=2: exp(ln(1/2) - 1) = 1/(2e) = 0.1839. No, ln(1/2) < 0 so -(r-1)*ln((r-1)/r) - 1 = (r-1)*ln(r/(r-1)) - 1!
        #   Check r=2: 1*ln 2 - 1 = -0.30685 -> exp = 2/e = 0.73576!
        #   Check r=3: 2*ln(3/2) - 1 = -0.18907 -> exp = 9/(4e) = 0.82774!
        #   Exact 1-nbr factor vs C(rm, m)/r^m:
        #   Total base = (2*5*r) * ((r-1)/r)^{4(r-1)} * (F_1(r))^{s - 1}!!
        #   Wait: check that for s = 1, 2, 3, 4, 5!
        print(f"    r={r}:")
        b1_val = float(Fraction(2 * 5 * r) * Fraction(r - 1, r) ** (4 * (r - 1)))
        f1 = (r ** (r - 1)) / (((r - 1) ** (r - 1)) * math.e)
        for s in (1, 2, 3, 4, 5):
            # Exact: F_1(r) = (r/(r-1))^(r-1) / e
            print(f"      {s}-nbr ideal base (a=5, r={r}) = {b1_val * (f1 ** (s - 1)):.5f}")
    # WHOA! Look at that: for r=2, 1-nbr is 1.2500, and 2-nbr ideal is 1.25 * (2/e) = 0.9197 < 1!
    # For r=3, 1-nbr is 1.1705, and 2-nbr ideal is 1.1705 * (9/(4e)) = 0.9689 < 1!
    # Even BETTER: if we just count the PAIR (a_0, a_1) with a_1 chosen avoiding previous F_0 (just like Pair N2 in CollisionNegative.lean!),
    # wait: why didn't Pair N2 already kill K_{5,b}? Because in K_{5,b}, when we choose A = {a_0, a_1, a_2, a_3, a_4} FIRST,
    # for ANY b_j we only summed over ALL b_j (not fixing a_0, a_1).
    # In fact, for K_{5,b}, there are ONLY 5 vertices in A, so you can simply bound the sum over ALL A of size 5
    # using the **exact 2nd-moment / average |T_0 cup T_1| over a_1** (or exact pair-exclusion for (a_0, a_1) -> just ONE factor of F_1(r)!)!
    # HOLD ON! Let's check if summing over (a_0, a_1, ..., a_4) with |T_0 cup T_1| = 2|+-S| - |+-S cap (+-S + d)|
    # gives EXACTLY 2-nbr ideal base **0.9197 < 1** (at r=2) or **0.9689 < 1** (at r=3)!!
    # Let's check! In K_{5,b}, fixing b_0..b_{b-1} FIRST (no, fixing A = {0, a_1, a_2, a_3, a_4} and summing over a_1, a_2, a_3, a_4):
    # At step j (placing b_j), the forbidden distance set F has size |F| = 2*5*j + 1 = 10j + 1.
    # The EXACT number of valid b_j avoiding a_0 AND a_1 is N - |a_0 + F| - |a_1 + F| + |(a_0 + F) cap (a_1 + F)|.
    # Summing over a_1 in Z_N (for fixed F, b_0..b_{j-1}):
    #   WAIT: changing b_j depends on a_1, AND changing b_0..b_{j-1} also depends on a_1!
    #   Instead, in K_{5,b}, place b_0, ..., b_{b-1} AND a_1..a_4 in the ORDER:
    #   a_0=0, b_0, b_1, ..., b_{b-1} (ALL b vertices of B, using a_0 -> 1-nbr!),
    #   WAIT — NO! Placing all b vertices of B first gives 0 edges between them, then a_1..a_4 each avoid all b vertices of B!
    #   Let's check the EXACT ratio of placing:
    #     a_0 = 0, then b_0..b_{b-1} (each avoids 2j from a_0),
    #     then a_1..a_4 (each avoids 2*(k*b) from B)!
    #   At step a_s (s = 1, 2, 3, 4), the vertex a_s sees ALL b vertices of B, and already-used distances F has size 2*s*b + 1!
    #   Wait: that's the exact 1-nbr base we already got (1.17055 at r=3, 1.25 at r=2)!
    #   NOW CHECK: if we place b_0, ..., b_{b-1}, a_0=0, AND THEN a_1, a_2, a_3, a_4:
    #   When we place a_1 (after b_0..b_{b-1} and a_0=0), how many choices for a_1?
    #     Every b_j forbids {b_j ± d : d in D(a_0, B)}!
    #     That's the sum of b sets of size 2b, NOT just 2b!
    #     On average, each d in F is hit by 2b/N = 1/r of the b_j's, so a_1 avoids (1 - (1 - 2b/N)^b) ... NO, F has size 2b, each b_j hits 2b elements,
    #     Wait: in the FIRST-ORDER bound (without collisions), each b_j gives |F_0| = 2b forbidden values for a_1, so expected surviving a_1 is N * (1 - 2b/N)^b?
    #     No, a_1 is just 1 vertex (multiplies by N, not N^b!). The exponential base is determined by the **b** vertices b_0..b_{b-1}!
    #   AND when we place **b_0..b_{b-1} last** (after fixing A of size 5):
    #     Each b_j must avoid ALL 5 sets a_0+F, ..., a_4+F (where |F| = 10j+1)!
    #     That's literally a **5-fold union** per vertex b_j, so we get **(1 - 10j/N)^5** IF the 5 sets don't overlap much!
    #     And the overlap |(a_p + F) cap (a_q + F)| is ONLY large if (a_p - a_q) has high multiplicity in F - F, i.e., **additive energy** E(A)!
    #   OMG!! That's the EXACT connection for K_{5,b} even b:
    #     If you classify 5-sets A by their **additive energy** / difference collisions:
    #       - Generic 5-sets (nearly all (N)^4 of them!) have ALL 5 sets a_p+F nearly independent -> base = 1.25 * (2/e)^4 = 0.366 << 1 (at r=2) and 1.1705 * (9/(4e))^4 = 0.549 << 1 (at r=3)!
    #       - Degenerate 5-sets (with a 3-AP, 4-AP, or 5-AP) are an O(1/N) or O(1/N^2) fraction of all A!
    #     WAIT: Check the 2-AP case! Even if A = {0, d, 2d, 3d, 4d} (a 5-AP, which is only O(N) out of O(N^4) = O(1/N^3) fraction!),
    #     we ALREADY proved AP-run exact base = **0.93312 < 1** (at r=2)!
    #     WHAT ABOUT 2 vertices sharing a diff (A = {0, d, 2d, x, y}, only O(1/N) fraction)?
    #     Its 3 remaining vertices {0, x, y} are STILL generic -> base ~ (2/e)^2 or (2/e)^3 << 1!
    #     WAIT: even for a **FIXED** pair (b_0, b_1) — no, for a FIXED 5-set A, the exact count of valid B is bounded by
    #       prod_{j=0}^{b-1} |{v : forall p, v - a_p not in +-F_j}|
    #     where for a generic A (no a_p - a_q = a_r - a_s), how big is |a_p + F_j cap a_q + F_j|?
    #     In a **Sidon 5-set**? It STILL has to hold for an arbitrary adversarial F_j of size 10j+1 (e.g., an AP with step a_1 - a_0)!
    #     So you have to average over BOTH b_j AND the choices of F_j — i.e., **use Cauchy-Schwarz / expectation over A of |T_0 cup ... cup T_4|**,
    #     which requires checking whether **an arbitrary fixed subset F_j can simultaneously have small |U_p (a_p + F_j)| for almost all A**!
    #     Let's check K_{5,b} even b using the exact **r=2** cyclic bound for ANY F_0?
    #     Actually, for F_j = AP(0, step d), |a_0+F_j cap a_1+F_j| is HUGE iff a_1 - a_0 is a small multiple of d!
    #     For a fixed F_j of size 2k in Z_N:
    #       Sum_{a in Z_N} |F_j cap (a + F_j)| = (2k)^2.
    #       So by Markov, for at most (1/epsilon) fraction of a, |F_j cap (a + F_j)| >= epsilon * (2k)^2 / N...
    #     WAIT: for F_j = AP(0, 1) (step 1), |F_j cap (a + F_j)| = 2k - |a| >= k only for |a| <= k (fraction 2k/N = 1/r)!
    #     AND at r = 2, even 1-nbr ONLY fails by 1.25 -> **if we handle the 1/2 fraction with a tiny improvement, it drops below 1!**
    #     Wait: at r=2, N = 20b + 1, F has size 10j + 1 (average 5b = N/4).
    #     By the elementary identity (for ANY set F of size 2k):
    #       For a fixed u = 0, pick a_1, ..., a_4.
    #       Wait: in K_{5,b}, we can swap the roles of A and B in the 2-core! Let's check exact **b-dependent** bound for r=2!
    for b in (60, 100, 200):
        # Exact ratio of (a=5, r=2) AP-run vs 1-nbr
        m = 5 * b
        rm = 2 * m
        ap_ratio = Fraction((2 ** b) * math.comb(rm - 4 * b, b) * (2 ** m), math.comb(rm, m))
        print(f"    AP-run check (r=2, b={b}): exact ratio = {float(ap_ratio):.6e}")


def check_k2b_algebraic():
    print("\n=== [Track B2] K_{2,4} (m=8), K_{2,5} (m=10), and K_{2,b} (b=7,8,9,11) Algebraic Scan ===")

    def is_kab_and_minus_e_free(n: int, m: int, col_fn, b: int):
        """
        Check if balanced m-coloring col_fn(u, v) on Fin n avoids BOTH rainbow K_{2,b}
        AND rainbow K_{2,b}/e (which has a 2-vertex set {u,v} with b-1 disjoint rainbow
        cherries avoiding c(u,v)!).
        Returns (has_K2b, has_K2b_minus_e).
        """
        has_h = False
        has_hs = False
        # Fix u=0 if vertex-transitive! Caller tells us if VT.
        for v in range(1, n):
            cuv = col_fn(0, v)
            edges = []
            for w in range(n):
                if w == 0 or w == v:
                    continue
                c1, c2 = col_fn(0, w), col_fn(v, w)
                if c1 != c2:
                    edges.append((c1, c2))
            # Find max matching size in multigraph on [0..m-1] with edges
            adj = [set() for _ in range(m)]
            for c1, c2 in edges:
                adj[c1].add(c2)
                adj[c2].add(c1)
            # Quick degree upper bound
            def has_matching(forb_mask: int, target: int) -> bool:
                used_nodes = [c for c in range(m) if not (forb_mask & (1 << c)) and any(not (forb_mask & (1 << nb)) for nb in adj[c])]
                if len(used_nodes) < 2 * target:
                    return False
                # Fast DFS matching (exact on small m <= 22)
                deg_pairs = sorted([(sum(1 for nb in adj[c] if not (forb_mask & (1 << nb))), c) for c in used_nodes])
                rem = set(used_nodes)
                def dfs(need: int) -> bool:
                    if need == 0:
                        return True
                    if len(rem) < 2 * need:
                        return False
                    # Pick vertex in rem with smallest current degree
                    best_c, best_nbs = None, None
                    for c in rem:
                        nbs = [nb for nb in adj[c] if nb in rem]
                        if not nbs:
                            continue
                        if best_nbs is None or len(nbs) < len(best_nbs):
                            best_c, best_nbs = c, nbs
                            if len(best_nbs) == 1:
                                break
                    if best_nbs is None:
                        return False
                    rem.remove(best_c)
                    # Branch 1: match best_c with some nb
                    for nb in best_nbs:
                        rem.remove(nb)
                        if dfs(need - 1):
                            rem.add(nb)
                            rem.add(best_c)
                            return True
                        rem.add(nb)
                    # Branch 2: skip best_c (only if remaining vertices >= 2*need)
                    if len(rem) >= 2 * need and dfs(need):
                        rem.add(best_c)
                        return True
                    rem.add(best_c)
                    return False
                return dfs(target)
            if has_matching(0, b):
                has_h = True
            if has_matching(1 << cuv, b - 1):
                has_hs = True
            if has_h and has_hs:
                break
        return has_h, has_hs

    # 1. Exhaustive cyclic (Z_N) balanced m-colorings for K_{2,4} (m=8, t=2 -> N=17, t=4 -> N=33)
    #    and K_{2,5} (m=10, t=2 -> N=21).
    #    In Z_N with t=2: each color gets 1 pair {±d}, so ALL cyclic 2-factor colorings are isomorphic
    #    to the unique standard cyclic coloring col(u, v) = min((v-u)%N, (u-v)%N) - 1!
    for label, b, m, t in [
        ("K_{2,4} Z_17 (t=2)", 4, 8, 2),
        ("K_{2,5} Z_21 (t=2)", 5, 10, 2),
        ("K_{2,7} Z_29 (t=2)", 7, 14, 2),
        ("K_{2,8} Z_33 (t=2)", 8, 16, 2),
        ("K_{2,9} Z_37 (t=2)", 9, 18, 2),
        ("K_{2,11} Z_45 (t=2)", 11, 22, 2),
    ]:
        N = m * t + 1
        col_fn = lambda u, v, N=N: min((v - u) % N, (u - v) % N) - 1
        h, hs = is_kab_and_minus_e_free(N, m, col_fn, b)
        print(f"  [Cyclic t=2] {label}: has_H={h}, has_H/e={hs}  {'***HIT!***' if (not h and not hs) else ''}")

    # 2. Check t=4 (Z_33 for m=8, Z_41 for m=10) - random sample + structured (subgroup cosets)
    #    In Z_33 with m=8, t=4: 16 diffs {1..16} partitioned into 8 pairs.
    #    Wait: check ALL multiplicative subgroup colorings of Z_p^* (p prime) and F_q^d!
    def check_fp_subgroup(p: int, t: int, label_prefix: str, b_target: int):
        assert (p - 1) % t == 0
        m = (p - 1) // t
        if m != 2 * b_target:
            return
        # Find primitive root g
        g = None
        for cand in range(2, p):
            if len({pow(cand, e, p) for e in range(1, p)}) == p - 1:
                g = cand
                break
        H = {pow(g, m * j, p) for j in range(t)}
        assert (-1) % p in H  # needed for symmetry
        dmap = {}
        for x in range(1, p):
            for c in range(m):
                if (x * pow(g, -c, p)) % p in H:
                    dmap[x] = c
                    break
        col_fn = lambda u, v, p=p, dmap=dmap: dmap[(u - v) % p]
        h, hs = is_kab_and_minus_e_free(p, m, col_fn, b_target)
        print(f"  [F_p^* coset] {label_prefix} (F_{p}, m={m}, t={t}): has_H={h}, has_H/e={hs} {'***HIT!***' if (not h and not hs) else ''}")

    for b in (4, 5, 6, 7, 8, 9, 10, 11):
        m = 2 * b
        for t in (2, 4, 6, 8):
            N = m * t + 1
            if is_prime_power(N):
                # check if prime
                if all(N % d != 0 for d in range(2, int(math.isqrt(N)) + 1)):
                    check_fp_subgroup(N, t, f"K_{{2,{b}}}", b)

    # 3. Check Polygon 1-factorization at odd b in {7, 9, 11}?
    #    For K_{2,b}: m=2b is even, so t=1 (M=m) has K_{2b+1} odd (no 1-factorization).
    #    Instead check K_{p,q} / F_p x F_q / Z_n colorings for K_{2,b} (b=4..11) at t=2,3,4
    #    Specifically: check ALL Abelian group Z_a x Z_b coset colorings for N = 2*b*t + 1 in {25, 27, 45, 49, 65, 81}:
    #    Notice:
    #      b=4 (m=8): N=25 (t=3, F_5^2), N=49 (t=6, F_7^2), N=81 (t=10, F_3^4)
    #      b=5 (m=10): N=41 (t=4, Z_41), N=81 (t=8, F_3^4)
    #      b=7 (m=14): N=29 (t=2, Z_29)
    #      b=8 (m=16): N=49 (t=3, F_7^2), N=81 (t=5, F_3^4)
    #      b=9 (m=18): N=19 (t=1), N=37 (t=2, Z_37)
    #      b=10 (m=20): N=41 (t=2), N=81 (t=4, F_3^4)
    #    CHECK F_3^4 (N=81, m=20, t=4)! m=20 => K_{2,10} (already solved via F_9^2!).
    #    CHECK F_3^4 (N=81, m=16, t=5)? No, 80/16 = 5, F_3^* has order 2 so subgroup size t must be even.
    #    CHECK F_q^2 for prime powers q in {5,7,8,9,11,13,16,17,19,23,25,27,29}:
    #      Recall our F_q^2 formula: m = k*(q+1), t = (q-1)/k (even), b = m/2 = k*(q+1)/2.
    #      What about **t = (q-1)/k** where we allow **ALL** F_q^d (d >= 2) with **H <= F_q^* (even |H|)**?
    #      Let's list EVERY b = (q^d - 1)/(2t) <= 30 with q odd prime power, d >= 2, t | (q-1), t even, t < q - 1!
    print("\n  [Survey of ALL F_q^d/H (t | q-1, t even, k=(q-1)/t >= 2) hitting b <= 20]")
    found_b = {}
    for q in range(3, 40):
        if not is_prime_power(q) or q % 2 == 0:
            continue
        for t in range(2, q - 1, 2):
            if (q - 1) % t != 0:
                continue
            k = (q - 1) // t
            if k < 2:
                continue
            for d in range(2, 6):
                m = (q ** d - 1) // t
                if m % 2 == 0 and m // 2 <= 20:
                    b = m // 2
                    found_b.setdefault(b, []).append((q, d, t, k, m))
    for b in sorted(found_b):
        print(f"    b={b:2d} (m={2*b:2d}): {found_b[b]}")

    # 4. Also check **t = 2*s** where H is a subgroup of F_{q^d}^* (NOT just F_q^*)?
    #    WAIT A SECOND!
    #    In F_5^2 (N=25, F_{25}^*), |F_{25}^*| = 24 = 3 * 8!
    #    For K_{2,4} (m=8, t=3): take H = unique subgroup of F_{25}^* of order 3?
    #    NO, -1 has order 2 so -1 not in H -> not symmetric!
    #    Wait: for m = 8, t = 2: N = 17. Only F_17^* subgroup of order 2 ({1, -1}) -> already checked (has_H=True).
    #    What about K_{2,4} at N = 49 (F_{49}^*, order 48, t=6, m=8)?
    #    Since 6 is even, -1 IS in the unique subgroup H of order 6 in F_{49}^*!
    #    Let's check F_{49}^*/H_6 for K_{2,4} (m=8, t=6) and F_{81}^*/H_8 for K_{2,5} (m=10, t=8)!!
    def check_fq2_full_mult_subgroup(p: int, nonres: int, t: int, b_target: int, label: str):
        # Construct F_{p^2} = F_p[x] / (x^2 - nonres)
        assert (p * p - 1) % t == 0 and t % 2 == 0
        m = (p * p - 1) // t
        def mul(a, b):
            return ((a[0] * b[0] + nonres * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)
        def pwr(a, e):
            res = (1, 0)
            base = a
            while e > 0:
                if e & 1:
                    res = mul(res, base)
                base = mul(base, base)
                e >>= 1
            return res
        # Find primitive element
        N = p * p
        facs = []
        tmp = N - 1
        d = 2
        while d * d <= tmp:
            if tmp % d == 0:
                facs.append(d)
                while tmp % d == 0:
                    tmp //= d
            d += 1
        if tmp > 1:
            facs.append(tmp)
        g = None
        for x in range(p):
            for y in range(1, p):
                cand = (x, y)
                if all(pwr(cand, (N - 1) // f) != (1, 0) for f in facs):
                    g = cand
                    break
            if g is not None:
                break
        assert g is not None
        # Compute discrete log table (small N <= 121)
        log = {}
        cur = (1, 0)
        for e in range(N - 1):
            log[cur] = e
            cur = mul(cur, g)
        # Map vertex id id = x*p + y
        verts = [(x, y) for x in range(p) for y in range(p)]
        def col_fn(u, v):
            a, b = verts[u], verts[v]
            diff = ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
            return log[diff] % m
        # Verify balancedness at 0
        deg = [0] * m
        for v in range(1, N):
            deg[col_fn(0, v)] += 1
        assert all(d == t for d in deg)
        h, hs = is_kab_and_minus_e_free(N, m, col_fn, b_target)
        print(f"  [F_{{p^2}}^* coset] {label} (F_{p*p}, m={m}, t={t}): has_H={h}, has_H/e={hs} {'***HIT!***' if (not h and not hs) else ''}")

    # Check K_{2,4} (m=8) at F_49 (t=6) and K_{2,5} (m=10) at F_81 (t=8) and K_{2,6} (m=12) at F_25 (t=2) (sanity)
    # Wait: non-residue mod 7 is 3; mod 5 is 2; mod 3 is 2 (in F_9 -> F_81 uses x^4... skip F_81, check F_25, F_49, F_121!)
    check_fq2_full_mult_subgroup(5, 2, 2, 6, "sanity K_{2,6}")
    check_fq2_full_mult_subgroup(7, 3, 6, 4, "K_{2,4}")
    check_fq2_full_mult_subgroup(5, 2, 4, 3, "K_{2,3}")
    check_fq2_full_mult_subgroup(7, 3, 4, 6, "K_{2,6}")
    check_fq2_full_mult_subgroup(11, 2, 10, 6, "K_{2,6}")
    check_fq2_full_mult_subgroup(11, 2, 12, 5, "K_{2,5}")  # 120 / 12 = 10 -> m=10, K_{2,5}!!
    check_fq2_full_mult_subgroup(11, 2, 6, 10, "K_{2,10}")
    check_fq2_full_mult_subgroup(13, 2, 12, 7, "K_{2,7}")  # m=14, t=12 -> K_{2,7}!!
    # Wait: 168 / 12 = 14 -> m=14, t=12 (even!), b=7!
    # Check F_289 (17^2 - 1 = 288): 288/18 = 16 (m=16, t=18 -> K_{2,8}!), 288/36 = 8 (m=8, t=36 -> K_{2,4}!)
    # Check in general: F_q^2 / H with t = (q^2 - 1) / m where m = 2b:
    # Since F_{p^2}^* is cyclic of order p^2 - 1, H contains F_p^* iff (p + 1) | t!
    # Wait: for K_{2,7} at F_169, t=12, p+1=14 doesn't divide 12, so let's ALSO check F_p^2 / (cosets of H of size 2*(p-1)/k) with p+1 NOT dividing t!
    # Look at our sanity check: F_{121}/H_{12} for K_{2,5} (m=10, t=12) — WAIT, 12 divides 120, p+1=12!!
    # So H_{12} = {x : x^12 = 1} IS the subgroup of order p+1, which is the norm-1 subgroup (different from F_p^*!).
    # Wait: what about **F_{289}/H_{36}** for K_{2,4}? Too big for brute force check? No, N=289, checking u=0 takes ~0.5s!
    # Let's check F_49 for K_{2,4}, F_121 for K_{2,5}, F_169 for K_{2,7} right above — they run in <0.5s!


def sat_probe_k2b_small(b: int, m: int, t: int, time_limit: float = 20.0):
    """Bounded CaDiCaL SAT probe for (K_{2,b}, K_{2,b}/e)-free balanced m-coloring of K_{mt+1}."""
    n = m * t + 1
    print(f"\n=== [Track B2 SAT] K_{{2,{b}}} (m={m}, t={t}, n={n}, cap={time_limit:.0f}s) ===")
    # Only run direct SAT for t=2 (n=17 for K_{2,4}, n=21 for K_{2,5})
    t0 = time.time()
    solver = Cadical195()
    nxt_var = 1
    def new_var():
        nonlocal nxt_var
        v = nxt_var
        nxt_var += 1
        return v

    # Edge color variables x[u][v][c] for u < v, c in 0..m-1
    x = {}
    for u in range(n):
        for v in range(u + 1, n):
            lits = [new_var() for _ in range(m)]
            for c in range(m):
                x[(u, v, c)] = lits[c]
            # exactly one color
            solver.add_clause(lits)
            for c1 in range(m):
                for c2 in range(c1 + 1, m):
                    solver.add_clause([-lits[c1], -lits[c2]])

    def ev(u, v, c):
        return x[(u, v, c)] if u < v else x[(v, u, c)]

    # Symmetry breaking: vertex 0 has edges 1..n-1 colored (0,0,1,1,...,m-1,m-1)
    for idx in range(n - 1):
        v = idx + 1
        c_fix = idx // t
        solver.add_clause([ev(0, v, c_fix)])

    # Exact degree t per (u, c) using sequential counter (PySAT CardEnc)
    from pysat.card import CardEnc
    for u in range(1, n):
        for c in range(m):
            lits = [ev(u, v, c) for v in range(n) if v != u]
            cnf = CardEnc.equals(lits=lits, bound=t, top_id=nxt_var - 1, encoding=1)
            for cl in cnf.clauses:
                solver.add_clause(cl)
            nxt_var = max(nxt_var, cnf.nv + 1)

    # Forbid rainbow K_{2,b} (and K_{2,b}/e) anchored at (0, v) ONLY first?
    # Better: forbid on ALL pairs (u, v) for rainbow K_{2,b} — wait, C(17,2) * C(15,4) = 136 * 1365 = 185k -> too many clauses!
    # Instead, forbid on ALL pairs (u, v) using auxiliary "cherry color indicator" vars? No, even cleaner:
    # Check ONLY if we forbid at (0, v) first -> wait, if SAT, we check the full graph; better yet, forbid
    # rainbow K_{2,b} on ALL (u, v) via lazy CEGAR cuts in CaDiCaL (super fast and exact!).
    cuts = 0
    verdict = "UNKNOWN"
    while time.time() - t0 < time_limit:
        ok = solver.solve()
        if not ok:
            verdict = f"UNSAT (after {cuts} lazy cuts, {time.time() - t0:.2f}s)"
            break
        model = set(l for l in solver.get_model() if l > 0)
        col = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                for c in range(m):
                    if ev(u, v, c) in model:
                        col[u][v] = col[v][u] = c
                        break
        # Find a rainbow K_{2,b} or K_{2,b}/e to cut!
        new_cuts = 0
        for u in range(n):
            for v in range(u + 1, n):
                cuv = col[u][v]
                # Collect bichromatic cherries (w, c1, c2)
                cherries = []
                for w in range(n):
                    if w == u or w == v:
                        continue
                    c1, c2 = col[u][w], col[v][w]
                    if c1 != c2:
                        cherries.append((w, c1, c2))
                # Greedy search for b disjoint (or b-1 avoiding cuv)
                def find_disj(forb_c, need):
                    used = set(forb_c)
                    chosen = []
                    def bt(idx):
                        if len(chosen) == need:
                            return True
                        if idx >= len(cherries):
                            return False
                        for i in range(idx, len(cherries)):
                            w, c1, c2 = cherries[i]
                            if c1 not in used and c2 not in used:
                                used.add(c1); used.add(c2)
                                chosen.append((w, c1, c2))
                                if bt(i + 1):
                                    return True
                                chosen.pop()
                                used.remove(c1); used.remove(c2)
                        return False
                    return chosen if bt(0) else None
                ch = find_disj({cuv}, b - 1)
                if ch is not None:
                    cl = [-ev(u, v, cuv)]
                    for w, c1, c2 in ch:
                        cl.append(-ev(u, w, c1))
                        cl.append(-ev(v, w, c2))
                    solver.add_clause(cl)
                    new_cuts += 1
                    continue
                ch2 = find_disj(set(), b)
                if ch2 is not None:
                    cl = []
                    for w, c1, c2 in ch2:
                        cl.append(-ev(u, w, c1))
                        cl.append(-ev(v, w, c2))
                    solver.add_clause(cl)
                    new_cuts += 1
                if new_cuts >= 64:
                    break
            if new_cuts >= 64:
                break
        if new_cuts == 0:
            verdict = f"*** SAT (EXACT (K_{{2,{b}}}, K_{{2,{b}}}/e)-FREE FOUND!!, {time.time() - t0:.2f}s) ***"
            print(f"  {verdict}")
            print("  COLORING:", col)
            solver.delete()
            return col
        cuts += new_cuts
    if verdict == "UNKNOWN":
        verdict = f"TIMEOUT after {cuts} lazy cuts ({time.time() - t0:.2f}s)"
    print(f"  Result: {verdict}")
    solver.delete()
    return None


def main():
    analyze_k5b_even()
    check_k2b_algebraic()
    sat_probe_k2b_small(4, 8, 2, time_limit=20.0)
    sat_probe_k2b_small(5, 10, 2, time_limit=20.0)
    print("\nTRACK B FRONTIER PROBE COMPLETE.")


if __name__ == "__main__":
    main()
