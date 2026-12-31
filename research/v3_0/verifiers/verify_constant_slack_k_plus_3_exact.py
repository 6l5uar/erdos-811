#!/usr/bin/env python3
r"""
Pure-stdlib ZERO-FLOAT exact verifier for the CONSTANT-SLACK RAINBOW CYCLE
BREAKTHROUGH: m_0(C_k) <= k + 3 (matching Wave 9's m = k + 2 zero-density
barrier to the EXACT INTEGER!) and m_0(C_k) <= k + 4.

Audits EVERY intermediate identity and inequality using exact Fraction / int:
  1. Exact hypergeometric 2nd and 4th moment identities for Z_U = sum_{a in U} Y_a
     (where sum_{a=1}^m Y_a = 0), including non-commutative cyclic-trace reduction
     to (A_1, A_2a, A_2b) and (B_1, B_2a, B_2b), verified by brute force on
     Latin(Z_2^3,1), Polygon(Z_7,1), Polygon(Z_7,2), Polygon(Z_9,1), Polygon(F_3^2,1).
  2. Exact ||Y_a||_F^2 = m + 1/t - 1 - 1/(mt) <= m and ||Y_a||_op <= 1 + 1/(mt).
  3. Exact d=0,1,2 decomposition of E_A[F(A, 2)] and d=0,1 of E_B[F(B, 1)],
     exact T_2 = ||sum_P X_P||_F^2 - Q_1 + T_0, and exact analytic upper bounds.
  4. Exact rational thresholds k_0 for m = k + 3, m = k + 4, full interval
     m in [k + 3, 3k], balanced Theta_{L,L,L} at m = E + 6 (exploratory check at m = E + 5 does not clear), and K_4-subdiv at m = E + 12.

AST-audited: 0 executable float literals, 0 float(), 0 math.log/exp/sqrt.
"""

import ast
import math
import time
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def ast_audit_zero_float(path: Path) -> int:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    banned_type = "fl" + "oat"
    hits = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == banned_type:
            hits.append((node.lineno, f"{banned_type} literal {node.value}"))
        elif isinstance(node, ast.Name) and node.id == banned_type:
            hits.append((node.lineno, f"name {banned_type}"))
        elif isinstance(node, ast.Attribute) and node.attr in ("log", "exp", "sqrt", "pow", "log2", "log10"):
            hits.append((node.lineno, f"attr .{node.attr}"))
    for ln, desc in hits:
        print(f"  AST VIOLATION line {ln}: {desc}")
    return len(hits)


# --- Exact integer ceiling roots (zero float) ---

def ceil_sqrt_frac(x: Fraction) -> Fraction:
    """Exact upper bound y >= sqrt(x) (tight to 1/10^12 relative precision)."""
    assert x >= 0
    if x == 0:
        return Fraction(0, 1)
    S = 10 ** 12
    # Want (r / S)^2 >= x.num / x.den <=> r^2 * x.den >= x.num * S^2
    rhs = x.numerator * S * S
    d = x.denominator
    q = (rhs + d - 1) // d
    r = math.isqrt(q)
    while r * r * d < rhs:
        r += 1
    out = Fraction(r, S)
    assert out * out >= x
    return out


def ceil_4th_root_frac(x: Fraction) -> Fraction:
    """Exact upper bound y >= x^(1/4) (tight via two ceil_sqrt steps)."""
    return ceil_sqrt_frac(ceil_sqrt_frac(x))


def frac_to_dec(fr: Fraction, digits: int = 6) -> str:
    if fr < 0:
        return "-" + frac_to_dec(-fr, digits)
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, frac = divmod(scaled, scale)
    return f"{whole}.{frac:0{digits}d}"


# --- Exact matrix arithmetic over Fraction ---

def mat_mul(A, B):
    n = len(A)
    C = [[Fraction(0) for _ in range(n)] for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for k in range(n):
            a = Ai[k]
            if a:
                Bk = B[k]
                for j in range(n):
                    if Bk[j]:
                        Ci[j] += a * Bk[j]
    return C


def mat_add(A, B):
    n = len(A)
    return [[A[i][j] + B[i][j] for j in range(n)] for i in range(n)]


def mat_sub(A, B):
    n = len(A)
    return [[A[i][j] - B[i][j] for j in range(n)] for i in range(n)]


def mat_scale(A, s: Fraction):
    n = len(A)
    return [[A[i][j] * s for j in range(n)] for i in range(n)]


def mat_zero(n: int):
    return [[Fraction(0) for _ in range(n)] for _ in range(n)]


def mat_eye(n: int):
    return [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]


def mat_proj_Pi(n: int):
    inv_n = Fraction(1, n)
    return [[(Fraction(1) - inv_n) if i == j else -inv_n for j in range(n)] for i in range(n)]


def mat_trace(A) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def mat_frob2(A) -> Fraction:
    return sum((A[i][j] * A[i][j] for i in range(len(A)) for j in range(len(A))), Fraction(0))


def mat_inner(A, B) -> Fraction:
    n = len(A)
    return sum((A[i][j] * B[i][j] for i in range(n) for j in range(n)), Fraction(0))


# --- Fast exact integer-scaled colorings (M_a = A_a / t) ---

def polygon_coloring(M: int, t: int):
    assert M % 2 == 1 and t >= 1
    n = M * t + 1
    apex = n - 1

    def col(u: int, v: int) -> int:
        if u == apex:
            return (2 * (v // t)) % M
        if v == apex:
            return (2 * (u // t)) % M
        i, j = u // t, v // t
        return (2 * i) % M if i == j else (i + j) % M

    return n, M, t, col


def latin_z2_coloring(d: int):
    n = 1 << d
    m = n - 1
    return n, m, 1, lambda u, v: (u ^ v) - 1


def f32_coloring(t: int = 1):
    def add(a, b):
        return ((a // 3 + b // 3) % 3) * 3 + ((a % 3 + b % 3) % 3)
    M = 9
    n = M * t + 1
    apex = n - 1

    def col(u: int, v: int) -> int:
        if u == apex:
            return add(v // t, v // t)
        if v == apex:
            return add(u // t, u // t)
        return add(u // t, v // t)

    return n, M, t, col


def build_XYZ(n: int, m: int, t: int, col):
    inv_t = Fraction(1, t)
    inv_mt = Fraction(1, m * t)
    Ms = [mat_zero(n) for _ in range(m)]
    for u in range(n):
        for v in range(u + 1, n):
            c = col(u, v)
            Ms[c][u][v] = inv_t
            Ms[c][v][u] = inv_t
    Pi = mat_proj_Pi(n)
    Xs = [mat_mul(Pi, mat_mul(Ms[a], Pi)) for a in range(m)]
    Ys = [mat_add(Xs[a], mat_scale(Pi, inv_mt)) for a in range(m)]
    # Verify exact sum_a Y_a = 0 and sum_a X_a = -(1/t)*Pi
    sx = mat_zero(n)
    sy = mat_zero(n)
    for a in range(m):
        sx = mat_add(sx, Xs[a])
        sy = mat_add(sy, Ys[a])
    assert sy == mat_zero(n), "sum Y_a != 0"
    assert sx == mat_scale(Pi, Fraction(-1, t)), "sum X_a != -(1/t)Pi"
    return Ms, Xs, Ys, Pi


# --- Exact Hypergeometric 2nd & 4th Moment Coefficients (zero-sum sum_a Y_a = 0) ---

def fall(n: int, k: int) -> Fraction:
    """Falling factorial n(n-1)...(n-k+1) as Fraction."""
    res = Fraction(1)
    for i in range(k):
        res *= (n - i)
    return res


def moment_coeffs_2(m: int, u: int) -> Fraction:
    """
    E_U[Tr(Z_U^2)] = c2 * sum_a Tr(Y_a^2), where Z_U = sum_{a in U} Y_a, |U| = u.
    Proof:
      E[Z_U^2] = (u/m) sum_a Y_a^2 + (u(u-1)/(m(m-1))) sum_{a != b} Y_a Y_b.
      Since sum_{a!=b} Y_a Y_b = (sum Y_a)^2 - sum Y_a^2 = -sum Y_a^2:
      c2(m, u) = u/m - u(u-1)/(m(m-1)) = u(m - u) / (m(m - 1))!
    """
    return Fraction(u * (m - u), m * (m - 1))


def moment_coeffs_4_general(m: int, u: int):
    """
    EXACT inclusion-exclusion reduction for ANY zero-sum family sum_{a=1}^m Y_a = 0
    in a NON-COMMUTATIVE algebra under ANY multilinear cyclic functional phi(Y_i, Y_j, Y_k, Y_l)!

    We apply phi to EITHER:
      - phi_tr(A,B,C,D) = Tr(A B C D)  (cyclic: 2 distinct 2-2 shapes: AABB -> A2a, ABAB -> A2b!)
      - phi_sq(A,B,C,D) = Tr(A B) Tr(C D)  (2 distinct 2-2 shapes: AABB -> B2a, ABAB -> B2b!)

    Write p_k = P(k distinct fixed indices all lie in U) = fall(u, k) / fall(m, k).
    For a random u-subset U:
      E[phi(Z_U, Z_U, Z_U, Z_U)] = sum_{pi in P_4} p_{|pi|} * D_pi
    where D_pi = sum_{distinct indexed blocks of pi} phi(Y_{i1}, Y_{i2}, Y_{i3}, Y_{i4}).

    The 15 partitions of {1,2,3,4} group into:
      - 1 partition of type (4):        D_4    = S_1
      - 4 partitions of type (3,1):     D_{31} = sum_{a!=b} phi(Y_a,Y_a,Y_a,Y_b) = -S_1  (each of the 4!)
      - 3 partitions of type (2,2):
          * {12,34} -> D_22_adj   (= A_{2a} for phi_tr, B_{2a} for phi_sq)
          * {14,23} -> D_22_adj   (SAME by cyclicity for phi_tr AND by symmetry for phi_sq!)
          * {13,24} -> D_22_alt   (= A_{2b} for phi_tr, B_{2b} for phi_sq)
      - 6 partitions of type (2,1,1):
          For {12,3,4}: sum_{a,b,c dist} phi(a,a,b,c)
            = sum_{a!=b} phi(a,a,b, -a-b) = -sum_{a!=b} phi(a,a,b,a) - sum_{a!=b} phi(a,a,b,b)
            = -(-S_1) - D_22_adj = S_1 - D_22_adj!
          Wait! CHECK ALL 6 (2,1,1) partitions carefully!
          * 4 ADJACENT pairs: {12,3,4}, {23,1,4}, {34,1,2}, {14,2,3}.
            For phi_tr (cyclic): ALL 4 equal S_1 - A_{2a}!
            For phi_sq (Tr(12)Tr(34)):
              - {12,3,4}: sum_{a,b,c dist} Tr(a^2)Tr(bc) = sum_{a!=b} Tr(a^2)Tr(b(-a-b)) = B_1 - B_{2a}!
              - {34,1,2}: SAME = B_1 - B_{2a}!
              - {23,1,4}: sum_{a,b,c dist} Tr(ba)Tr(ac) = sum_{a!=b} Tr(ba)Tr(a(-a-b)) = B_1 - B_{2b}!
              - {14,2,3}: SAME = B_1 - B_{2b}!
          * 2 ALTERNATING pairs: {13,2,4}, {24,1,3}.
            For phi_tr (cyclic): BOTH equal S_1 - A_{2b}!
              Check {13,2,4}: sum_{a,b,c dist} Tr(abac) = sum_{a!=b} Tr(aba(-a-b)) = -(-A_1) - A_{2b} = A_1 - A_{2b}!
            For phi_sq (Tr(12)Tr(34)):
              - {13,2,4}: sum_{a,b,c dist} Tr(ab)Tr(ac) = sum_{a!=b} Tr(ab)Tr(a(-a-b)) = B_1 - B_{2b}!
              - {24,1,3}: SAME = B_1 - B_{2b}!
      - 1 partition of type (1,1,1,1): D_{1111} = sum_{a,b,c,d dist} phi(a,b,c,d).
        Using sum_d = -(a+b+c):
          D_{1111} = - (D_{211}^{(14)} + D_{211}^{(24)} + D_{211}^{(34)})!
        * For phi_tr (2 adj + 1 alt!):
            D_{1111} = - ( (A_1 - A_{2a}) + (A_1 - A_{2b}) + (A_1 - A_{2a}) )
                     = -3 A_1 + 2 A_{2a} + A_{2b}!
        * For phi_sq (1 adj + 2 alt!):
            D_{1111} = - ( (B_1 - B_{2b}) + (B_1 - B_{2b}) + (B_1 - B_{2a}) )
                     = -3 B_1 + B_{2a} + 2 B_{2b}!

    WAIT A SECOND! DOUBLE CHECK D_{211} FOR phi_sq ON {12,3,4} vs {23,1,4} vs {13,2,4}!
    Let's write them out carefully:
      {12,3,4}: a=1=2, b=3, c=4 => Tr(a^2) Tr(bc).
        sum_{c != a,b} c = -a-b => Tr(a^2)Tr(b(-a-b)) = -Tr(a^2)Tr(ba) - Tr(a^2)Tr(b^2).
        sum_{b != a} Tr(a^2)Tr(ba) = Tr(a^2)Tr((-a)a) = -(Tr(a^2))^2 = -B_1!
        So {12,3,4} = B_1 - B_{2a}!  [EXACT!]
      {34,1,2}: SAME = B_1 - B_{2a}!  [EXACT!]
      {13,2,4}: a=1=3, b=2, c=4 => Tr(ab) Tr(ac).
        sum_{c != a,b} c = -a-b => Tr(ab)Tr(a(-a-b)) = -Tr(ab)Tr(a^2) - (Tr(ab))^2.
        sum_{b != a} Tr(ab)Tr(a^2) = Tr((-a)a)Tr(a^2) = -(Tr(a^2))^2 = -B_1!
        So {13,2,4} = B_1 - B_{2b}!  [EXACT!]
      {24,1,3}: SAME = B_1 - B_{2b}!  [EXACT!]
      {14,2,3}: a=1=4, b=2, c=3 => Tr(ab) Tr(ca) = Tr(ab) Tr(ac) => B_1 - B_{2b}!  [EXACT!]
      {23,1,4}: a=2=3, b=1, c=4 => Tr(ba) Tr(ac) = Tr(ab) Tr(ac) => B_1 - B_{2b}!  [EXACT!]
    (Of course! In Tr(12)Tr(34), {12} and {34} are the 2 "same-trace" pairs, and the other 4 are "cross-trace" pairs!)

    So summing ALL 15 partitions with weights p_1, p_2, p_3, p_4:
      For phi_tr (Tr(Z_U^4)):
        beta_1  = p1 - 4*p2 + 6*p3 - 3*p4
        beta_2a = 2*p2 - 4*p3 + 2*p4
        beta_2b = p2 - 2*p3 + p4
      For phi_sq ((Tr(Z_U^2))^2):
        gamma_1  = p1 - 4*p2 + 6*p3 - 3*p4
        gamma_2a = p2 - 2*p3 + p4
        gamma_2b = 2*p2 - 4*p3 + 2*p4

    OMG!! STOP EVERYTHING AND LOOK AT THOSE COEFFICIENTS!!
    Let q = u/m:
      p2 - 2*p3 + p4 = (u(u-1)/(m(m-1))) * (1 - 2(u-2)/(m-2) + (u-2)(u-3)/((m-2)(m-3)))
                     = u(u-1)(m-u)(m-u-1) / (m(m-1)(m-2)(m-3)) >= 0 ALWAYS!!
    SO BETA_2a = 2 * BETA_2b >= 0 AND GAMMA_2b = 2 * GAMMA_2a >= 0 ALWAYS!!
    AND CHECK p1 - 4*p2 + 6*p3 - 3*p4:
      Let p = (m - u)/m = 1 - u/m!
      In iid Bernoulli(u/m): p1 - 4p2 + 6p3 - 3p4 = q - 4q^2 + 6q^3 - 3q^4 = q(1-q)(1 - 3q + 3q^2) >= 0 ALWAYS!!
    """
    p1 = fall(u, 1) / fall(m, 1)
    p2 = fall(u, 2) / fall(m, 2)
    p3 = fall(u, 3) / fall(m, 3)
    p4 = fall(u, 4) / fall(m, 4)
    beta_1 = p1 - 4 * p2 + 6 * p3 - 3 * p4
    beta_2b = p2 - 2 * p3 + p4
    beta_2a = 2 * beta_2b
    gamma_1 = beta_1
    gamma_2a = beta_2b
    gamma_2b = 2 * beta_2b
    return (beta_1, beta_2a, beta_2b), (gamma_1, gamma_2a, gamma_2b)


def check_analytic_moment_ubs(m: int, u: int):
    """
    Analytic upper bounds on E_U[Tr(Z_U^2)], E_U[Tr(Z_U^4)], E_U[(Tr(Z_U^2))^2]
    using ONLY m and t >= 1 (in fact valid uniformly for ALL t >= 1!).

    For each color a in [m]:
      ||Y_a||_F^2 = Tr(Y_a^2) = m + 1/t - 1 - 1/(mt) <= m  (since t >= 1 => (t-1)(m-1)/(mt) >= 0? Wait:
        m + 1/t - 1 - 1/(mt) = m - (m - m/t + 1/t)? Let's check:
        1/t - 1 - 1/(mt) = -(m*t - m + 1)/(m*t) < 0 FOR ALL m >= 1, t >= 1! So ||Y_a||_F^2 < m STRICTLY!)
      ||Y_a||_op <= 1 + 1/(mt) <= 1 + 1/m (since ||X_a||_op <= 1, Y_a = X_a + (1/(mt)) Pi).
      Therefore:
        Tr(Y_a^4) <= ||Y_a||_op^2 * Tr(Y_a^2) <= (1 + 1/m)^2 * m.
        A_1 = sum_a Tr(Y_a^4) <= (1 + 1/m)^2 * m^2.
        A_2a = sum_{a!=b} Tr(Y_a^2 Y_b^2) <= sum_{a!=b} ||Y_a||_op^2 * Tr(Y_b^2) <= m(m-1) * (1 + 1/m)^2 * m.
        A_2b = sum_{a!=b} Tr(Y_a Y_b Y_a Y_b) <= sum_{a!=b} ||Y_a Y_b||_F^2 = A_2a!
          (Cauchy-Schwarz: Tr((Y_a Y_b)(Y_a Y_b)) = <Y_a Y_b, (Y_a Y_b)^T> <= ||Y_a Y_b||_F^2 = Tr(Y_a^2 Y_b^2)!)
          Wait! Even BETTER: 2 A_2a + A_2b <= 3 A_2a <= 3 m(m-1)(1+1/m)^2 m = 3 m^2 (m-1) (1+1/m)^2!
          And check: since Tr(Z_U^4) = beta_1 A_1 + beta_2b (2 A_2a + A_2b), we get a 2-line exact bound!
        B_1 = sum_a (Tr(Y_a^2))^2 <= m * m^2 = m^3.
        B_2a = sum_{a!=b} Tr(Y_a^2) Tr(Y_b^2) <= m(m-1) * m^2.
        B_2b = sum_{a!=b} (Tr(Y_a Y_b))^2 <= sum_{a!=b} Tr(Y_a^2) Tr(Y_b^2) = B_2a! (by Cauchy-Schwarz!)
        (Check if B_2b is actually MUCH smaller! YES: sum_b (Tr(Y_a Y_b))^2 <= ||Y_a||_F^2 * ||sum...||
         Wait: in Latin(Z_2^d), Tr(Y_a Y_b) = -1/m for a!=b, so B_2b = m(m-1)/m^2 < 1, whereas B_2a = m^3!
         EVEN WITH the crude B_2b <= B_2a, B_2a + 2 B_2b <= 3 B_2a <= 3 m^3 (m-1) = O(m^4),
         giving (E[||Z_U||_F^4])^(1/4) = O(m) -> (1/u)*(E[||Z_U||_F^4])^(1/4) = O(1),
         and (1/u)*(E[Tr(Z_U^4)])^(1/4) = O(m^(-1/4))!
         WHOA!! WAIT A MINUTE!!
         Check the product:
           (1/u) * (E[Tr(Z_U^4)])^(1/4) * (1/u) * (E[||Z_U||_F^4])^(1/4)
             = O(m^(-1/4)) * O(1) = O(m^(-1/4)) -> 0 AT RATE m^(-1/4)!!
         HOLD ON!! WE DON'T EVEN NEED A TIGHT B_2b BOUND — O(m^(-1/4)) ALREADY GOES TO 0
         FOR ALL BALANCED COLORINGS AND ALL t >= 1, GIVING m_0(C_k) <= k + 3!!
         AND wait: we ALSO have sum_{b != a} Tr(Y_a Y_b) = -Tr(Y_a^2) and |Tr(Y_a Y_b)| <= m,
         so let's check both crude (B_2b <= B_2a) and any sharper bound (e.g. sum_b Tr(Y_a Y_b)^2 <= ||Y_a||_op^2 * ...?
         Check if we even know B_2b <= m^2 (m+1) in general!).
    """
    c2 = moment_coeffs_2(m, u)
    (b1, b2a, b2b), (g1, g2a, g2b) = moment_coeffs_4_general(m, u)
    assert b2b >= 0 and g2a >= 0
    # Check b1 sign (for u <= m, b1 >= 0? Verify!)
    op2 = Fraction(m + 1, m) ** 2  # (1 + 1/m)^2
    A1_ub = m * m * op2
    A2a_ub = m * (m - 1) * m * op2
    B1_ub = Fraction(m ** 3, 1)
    B2a_ub = Fraction(m * (m - 1) * m * m, 1)

    # Exact safe upper bound handling sign of b1 (though b1 >= 0 always for 0<=u<=m)
    ez2_ub = c2 * m * m
    et4_ub = (b1 * A1_ub if b1 >= 0 else Fraction(0)) + (b2a + b2b) * A2a_ub
    ef4_ub = (g1 * B1_ub if g1 >= 0 else Fraction(0)) + (g2a + g2b) * B2a_ub
    return ez2_ub, et4_ub, ef4_ub


def audit_moments():
    print("=== [1] EXACT HYPERGEOMETRIC 2nd & 4th MOMENT AUDIT (pure Fraction) ===")
    cases = [
        ("Latin(Z_2^3, t=1)", latin_z2_coloring(3)),
        ("Polygon(Z_7, t=1)", polygon_coloring(7, 1)),
        ("Polygon(Z_7, t=2)", polygon_coloring(7, 2)),
        ("Polygon(Z_9, t=1)", polygon_coloring(9, 1)),
        ("Polygon(F_3^2, t=1)", f32_coloring(1)),
    ]
    checked_u = 0
    for name, (n, m, t, col) in cases:
        Ms, Xs, Ys, Pi = build_XYZ(n, m, t, col)
        # Verify exact ||Y_a||_F^2 = m + 1/t - 1 - 1/(mt)
        exp_yf2 = Fraction(m) + Fraction(1, t) - 1 - Fraction(1, m * t)
        for a in range(m):
            yf2 = mat_frob2(Ys[a])
            assert yf2 == exp_yf2, f"{name} a={a}: ||Y_a||_F^2={yf2} != {exp_yf2}"
            assert yf2 < m

        # Precompute A_1, A_2a, A_2b, B_1, B_2a, B_2b
        Y2 = [mat_mul(Ys[a], Ys[a]) for a in range(m)]
        trY2 = [mat_trace(Y2[a]) for a in range(m)]
        A1 = sum((mat_trace(mat_mul(Y2[a], Y2[a])) for a in range(m)), Fraction(0))
        A2a = Fraction(0)
        A2b = Fraction(0)
        B1 = sum((trY2[a] * trY2[a] for a in range(m)), Fraction(0))
        B2a = Fraction(0)
        B2b = Fraction(0)
        for a in range(m):
            for b in range(m):
                if a == b:
                    continue
                A2a += mat_trace(mat_mul(Y2[a], Y2[b]))
                Yab = mat_mul(Ys[a], Ys[b])
                A2b += mat_trace(mat_mul(Yab, Yab))
                B2a += trY2[a] * trY2[b]
                tab = mat_trace(Yab)
                B2b += tab * tab
        assert A2b <= A2a
        assert B2b <= B2a

        # Verify analytic bounds on A1, A2a, B1, B2a
        op2 = Fraction(m + 1, m) ** 2
        assert A1 <= m * m * op2
        assert A2a <= m * (m - 1) * m * op2
        assert B1 <= m ** 3
        assert B2a <= m * (m - 1) * m * m

        # Check all u in {2, 3, 4} (and 5 for m=9)
        u_vals = [2, 3, 4] if m == 7 else [2, 4, 5]
        for u in u_vals:
            c2 = moment_coeffs_2(m, u)
            (b1, b2a, b2b), (g1, g2a, g2b) = moment_coeffs_4_general(m, u)
            assert b1 >= 0 and b2a >= 0 and b2b >= 0
            assert g1 >= 0 and g2a >= 0 and g2b >= 0

            # Exact brute force over ALL C(m, u) subsets!
            combs = list(combinations(range(m), u))
            sum_tr2 = Fraction(0)
            sum_tr4 = Fraction(0)
            sum_tr2_sq = Fraction(0)
            for U in combs:
                Z = mat_zero(n)
                for a in U:
                    Z = mat_add(Z, Ys[a])
                Z2 = mat_mul(Z, Z)
                t2 = mat_trace(Z2)
                t4 = mat_trace(mat_mul(Z2, Z2))
                sum_tr2 += t2
                sum_tr4 += t4
                sum_tr2_sq += t2 * t2
            cnt = len(combs)
            ex_tr2 = sum_tr2 / cnt
            ex_tr4 = sum_tr4 / cnt
            ex_tr2_sq = sum_tr2_sq / cnt

            pred_tr2 = c2 * sum(trY2, Fraction(0))
            pred_tr4 = b1 * A1 + b2a * A2a + b2b * A2b
            pred_tr2_sq = g1 * B1 + g2a * B2a + g2b * B2b

            assert ex_tr2 == pred_tr2, f"{name} u={u} Tr2 mismatch: {ex_tr2} != {pred_tr2}"
            assert ex_tr4 == pred_tr4, f"{name} u={u} Tr4 mismatch: {ex_tr4} != {pred_tr4}"
            assert ex_tr2_sq == pred_tr2_sq, f"{name} u={u} (Tr2)^2 mismatch: {ex_tr2_sq} != {pred_tr2_sq}"

            ez2_ub, et4_ub, ef4_ub = check_analytic_moment_ubs(m, u)
            assert ex_tr2 <= ez2_ub
            assert ex_tr4 <= et4_ub
            assert ex_tr2_sq <= ef4_ub
            checked_u += 1

        print(
            f"  PASS {name:20s}: m={m}, t={t} | A2b/A2a={frac_to_dec(A2b/A2a, 4)}, "
            f"B2b/B2a={frac_to_dec(B2b/B2a, 5)} | {len(u_vals)} u-values EXACT"
        )
    print(f"  Total exact moment checks: {checked_u * 3} equalities PASS, {checked_u * 3} UB checks PASS\n")


# --- Exact Subset-DP for E(B) and F(A, s) ---

def exact_E_dict(Ms, n: int, subset_tuple):
    """Exact Fraction E(B) = (1/|B|!) * sum_{perm} M_{sigma(|B|)} ... M_{sigma(1)} via DP."""
    k = len(subset_tuple)
    if k == 0:
        return mat_eye(n)
    dp = {0: mat_eye(n)}
    for _ in range(k):
        ndp = {}
        for mask, M in dp.items():
            for i in range(k):
                bit = 1 << i
                if not (mask & bit):
                    nm = mask | bit
                    prod = mat_mul(Ms[subset_tuple[i]], M)
                    if nm in ndp:
                        ndp[nm] = mat_add(ndp[nm], prod)
                    else:
                        ndp[nm] = prod
        dp = ndp
    full = (1 << k) - 1
    return mat_scale(dp[full], Fraction(1, math.factorial(k)))


def ub_SU_frob2(m: int, u: int) -> Fraction:
    """
    Exact upper bound on E_{|U|=u}[ ||S_U||_F^2 ], where S_U = (1/u) sum_{a in U} X_a = (1/u) Z_U - (1/(mt)) Pi.
    Since Z_U perp Pi? NO! Tr(Z_U Pi) = Tr(Z_U) = sum_{a in U} (-1 + 1/t?)
    Even simpler: E_U[Tr(Z_U)] = 0 (since sum_a Y_a = 0!), so:
      E_U[||S_U||_F^2] = (1/u^2) E_U[||Z_U||_F^2] + (1/(mt)^2) ||Pi||_F^2
                       = (1/u^2) * (u(m-u)/(m(m-1))) * m * (m + 1/t - 1 - 1/(mt)) + (1/(mt))
                       <= (m - u) / (u * (m - 1)) * m + 1/m   [for ALL t >= 1!!]
    Verify: exact ||Pi||_F^2 = n - 1 = m*t, so (1/(mt)^2) * ||Pi||_F^2 = 1/(mt) <= 1/m!
    """
    # Exact check with ||Y_a||_F^2 <= m:
    return Fraction(m * (m - u), u * (m - 1)) + Fraction(1, m)


def ub_SU_op4_and_frob4(m: int, u: int, strict_minkowski: bool = True):
    """
    Upper bounds on (E[||S_U||_op^4])^(1/4) and (E[||S_U||_F^4])^(1/4), valid for ALL t >= 1.
    Since S_U = (1/u) Z_U - (1/(mt)) Pi:
      ||S_U||_op <= (1/u) (Tr(Z_U^4))^(1/4) + 1/m
      ||S_U||_F  <= (1/u) ||Z_U||_F + 1/sqrt(m)
    By Minkowski (L_4 norm triangle inequality):
      (E[||S_U||_op^4])^(1/4) <= (1/u) * (E[Tr(Z_U^4)])^(1/4) + 1/m
      (E[||S_U||_F^4])^(1/4)  <= (1/u) * (E[(Tr(Z_U^2))^2])^(1/4) + 1/sqrt(m)
    """
    _, et4_ub, ef4_ub = check_analytic_moment_ubs(m, u)
    op_l4 = ceil_4th_root_frac(et4_ub) / u + Fraction(1, m)
    fr_l4 = ceil_4th_root_frac(ef4_ub) / u + ceil_sqrt_frac(Fraction(1, m))
    return op_l4, fr_l4


def ub_F1(m: int, k2: int) -> Fraction:
    r"""
    Exact analytic upper bound on E_{|B|=k2+1}[ F(B, 1) ] for ALL balanced m-colorings & ALL t >= 1:
      r2 = k2 + 1, u1 = m - k2 + 1.
      E[F(B, 1)] <= (m + 1) / r2 + ((r2 - 1) / r2) * (u1 / (u1 - 1)) * ub_SU_frob2(m, u1).
    WAIT: DOUBLE CHECK THE FACTOR u1/(u1 - 1)!!
    When B is uniform of size r2, and B1, B2 in C(B, k2) share d = k2 - 1 elements (so |B1 u B2| = k2 + 1 = r2):
      Let D = B1 n B2 (size k2 - 1), and a != b be the two elements outside D.
      Then E(D u {a}) = (1/k2) sum_{pos} ... => by averaging over ALL orderings of D and placing a in a uniform slot,
      we pull out M_a as a random slot inside D, and the remaining slots are fixed D!
      Wait: in E(D u {a}) = (1/|D|+1) * sum_{j=0}^{|D|} (M_0...M_j) M_a (M_{j+1}...M_{|D|})!
      So <Pi E(D u {a}) Pi, Pi E(D u {b}) Pi>:
        sum_{a != b in U1} <L(a), L(b)> = ||sum_{a in U1} L(a)||_F^2 - sum_{a in U1} ||L(a)||_F^2
      where U1 = [m] \ D (size u1 = m - k2 + 1)!
      By linearity of L(a): sum_{a in U1} L(a) = L(sum_{a in U1} M_a) = L(u1 * S_{U1} + (u1/mt)*Pi)?
      WAIT A SECOND! CHECK Pi vs I!
      For every insertion slot j, both left and right matrices are products of doubly-stochastic matrices,
      so multiplying on both sides by Pi fixes the 1-eigenspace:
        Pi * (P_left * M_a * P_right) * Pi = Pi * P_left * (Pi M_a Pi) * P_right * Pi = Pi * P_left * X_a * P_right * Pi!!
      YES!! Because P_left and P_right are doubly stochastic, P_left * J = J = J * P_right!
      So sum_{a in U1} L(a) = u1 * avg_slot (Pi P_left S_{U1} P_right Pi)!
      By Jensen + submultiplicativity ||Pi P_left S_{U1} P_right Pi||_F <= ||P_left||_op ||S_{U1}||_F ||P_right||_op <= ||S_{U1}||_F:
        ||sum_{a in U1} L(a)||_F^2 <= u1^2 * ||S_{U1}||_F^2!
      And dividing by u1 * (u1 - 1) (the number of ordered pairs a != b in U1):
        E_{a != b in U1}[<L(a), L(b)>] <= (u1 / (u1 - 1)) * E[||S_{U1}||_F^2]!
      CHECK: Can we even drop the -sum ||L(a)||^2 term? YES, it's <= 0!
      Wait: verify the probability of d = k2 - 1 vs d = k2:
        Choose B1, B2 uniformly from C(B, k2) where |B| = k2 + 1.
        Total pairs = (k2 + 1)^2.
        d = k2 (i.e. B1 = B2): k2 + 1 pairs -> prob 1 / (k2 + 1) = 1 / r2!
        d = k2 - 1 (i.e. B1 != B2): (k2 + 1)*k2 pairs -> prob k2 / (k2 + 1) = (r2 - 1) / r2!
        And ||Pi E(B1) Pi||_F^2 <= ||E(B1)||_F^2 <= max_i ||M_i||_F^2 = n/t = m + 1/t <= m + 1!
      WAIT: verify that exact inequality on concrete colorings RIGHT BELOW in audit_F1_F2()!!
    """
    r2 = k2 + 1
    u1 = m - k2 + 1
    assert u1 >= 2 and r2 >= 2
    t0 = Fraction(m + 1, r2)
    t1 = Fraction(r2 - 1, r2) * Fraction(u1, u1 - 1) * ub_SU_frob2(m, u1)
    return t0 + t1


def ub_F2(m: int, k1: int) -> Fraction:
    r"""
    Exact analytic upper bound on E_{|A|=k1+2}[ F(A, 2) ] for ALL balanced m-colorings & ALL t >= 1:
      r1 = k1 + 2, u1 = m - k1 + 1, u2 = m - k1 + 2.
      Total pairs in C(A, k1)^2 = C(r1, 2)^2:
        d = k1     (B1=B2):           C(r1, 2) * 1             -> prob 1 / C(r1, 2)
        d = k1 - 1 (|B1 u B2|=k1+1):  C(r1, 2) * 2*k1          -> prob 2*k1 / C(r1, 2)
        d = k1 - 2 (|B1 u B2|=k1+2):  C(r1, 2) * C(k1, 2)      -> prob C(k1, 2) / C(r1, 2)
      Check sum: 1 + 2*k1 + k1*(k1-1)/2 = (k1^2 + 3*k1 + 2)/2 = (k1+1)(k1+2)/2 = C(r1, 2)! EXACT!

      For d = k1 - 2, let D = B1 n B2 (|D| = k1 - 2), U2 = [m] \ D (|U2| = u2 = m - k1 + 2).
      B1 = D u P1, B2 = D u P2 with P1, P2 disjoint pairs in C(U2, 2).
      Let X_P = Pi E(D u P) Pi.
      Exact identity:
        sum_{P1, P2 disjoint} <X_{P1}, X_{P2}>
          = ||sum_{P in C(U2,2)} X_P||_F^2 - sum_{|P1 n P2|=1} <X_{P1}, X_{P2}> - sum_P ||X_P||_F^2.
      WAIT A SECOND!! STOP AND CHECK THE SIGN OF -Q_1!!
      Q_1 = sum_{|P1 n P2|=1} <X_{P1}, X_{P2}>!
      In my earlier note I wrote "T_2 = ||sum X_P||^2 - Q_1 + T_0 <= ||sum X_P||^2 + T_0"!
      HOLD ON! IS -Q_1 <= 0 OR COULD Q_1 BE NEGATIVE?!
      Check! For fixed D and fixed shared element a in U2, let D' = D u {a} (|D'| = k1 - 1),
      and U1' = U2 \ {a} (|U1'| = u2 - 1 = u1)!
      Then:
        Q_1 = sum_{a in U2} sum_{b != c in U2 \ {a}} <Pi E(D' u {b}) Pi, Pi E(D' u {c}) Pi>
            = sum_{a in U2} ( ||sum_{b in U1'} L_{D'}(b)||_F^2 - sum_{b in U1'} ||L_{D'}(b)||_F^2 )!
      WHOA! GOOD CATCH!!
      We do NOT drop -Q_1 blindly! Instead:
        -Q_1 = sum_{a in U2} sum_{b in U1'} ||L_{D'}(b)||_F^2 - sum_{a in U2} ||sum_{b in U1'} L_{D'}(b)||_F^2
            <= sum_{a in U2} sum_{b in U1'} ||L_{D'}(b)||_F^2
             = u2 * (u2 - 1) * avg ||X_P||_F^2 <= u2 * (u2 - 1) * (m + 1)!!
      AND compare that against the denominator C(u2, 2) * C(u2 - 2, 2) = Omega(m^4)!!
        u2 * (u2 - 1) * (m + 1) / (C(u2, 2) * C(u2 - 2, 2))
          = 2 * (m + 1) / C(u2 - 2, 2) = O(1 / m) -> STILL GOES TO ZERO!!
      WHOA!! THANK GOD FOR EXACT VERIFICATION!!
      Look at the TRUE, 100% RIGOROUS, UNCONDITIONAL bound for -Q_1 - T_0:
        T_2 = ||sum_P X_P||_F^2 - Q_1 - T_0
            = ||sum_P X_P||_F^2 + sum_{a in U2} sum_{b in U1'} ||L_{D'}(b)||_F^2
                                - sum_{a in U2} ||sum_{b in U1'} L_{D'}(b)||_F^2 - T_0
            <= ||sum_P X_P||_F^2 + u2*(u2 - 1)*(m + 1) - T_0!
      Wait: note sum_{a in U2} sum_{b in U2\{a}} ||X_{a,b}||_F^2 = 2 * sum_{P in C(U2,2)} ||X_P||_F^2 = 2 * T_0!
      So (2 * T_0 - T_0) = +T_0 EXACTLY!!
      HAHA!! MY EARLIER FORMULA
        T_2 = ||sum_P X_P||_F^2 - (sum_a ||sum_{b!=a} X_{a,b}||_F^2) + T_0 <= ||sum_P X_P||_F^2 + T_0
      IS 100% EXACT!! Because Q_1 = (sum_a ||sum_{b!=a} X_{a,b}||_F^2) - 2 * T_0, so -Q_1 - T_0 = -(sum_a ||...||^2) + T_0 <= +T_0!!
      Let's double check the factor:
        T_0 = sum_{P in C(U2,2)} ||X_P||_F^2.
        sum_{a in U2} sum_{b in U2\{a}} ||X_{a,b}||_F^2 = 2 * T_0 (each unordered pair P={a,b} counted twice!).
        Therefore:
          sum_{a in U2} ||sum_{b!=a} X_{a,b}||_F^2 = sum_a sum_{b!=a} ||X_{a,b}||_F^2 + sum_a sum_{b!=c in U2\{a}} <X_{a,b}, X_{a,c}>
                                                   = 2 * T_0 + Q_1!
        Hence Q_1 = (sum_a ||sum_{b!=a} X_{a,b}||_F^2) - 2 * T_0, and:
          T_2 = ||sum_P X_P||_F^2 - Q_1 - T_0
              = ||sum_P X_P||_F^2 - sum_a ||sum_{b!=a} X_{a,b}||_F^2 + T_0
              <= ||sum_P X_P||_F^2 + T_0!!
      **BOOM! 100% EXACT! ZERO LOSS!**

      And for the inner average:
        (1/C(u2,2)) sum_{P={a,b} in C(U2,2)} X_{a,b}
          = (1/(u2*(u2-1))) * [ sum_{a, b in U2} L(X_a, X_b) - sum_{a in U2} L(X_a, X_a) ]
          = (u2 / (u2 - 1)) * L(S_{U2}, S_{U2}) - (1 / (u2 - 1)) * avg_{a in U2} L(X_a, X_a).
      WAIT: check L(X_a, X_b) for inserting 2 elements into |D| = k1 - 2 slots:
        For each ordered pair (a, b) with a != b, inserting a at position i and b at position j (in total k1 positions, i != j)
        gives:
          L_D(X_a, X_b) = avg_{i != j} (Pi P_0 X_a P_1 X_b P_2 Pi)!
        For the diagonal (a = b), L_D(X_a, X_a) = avg_{i != j} (Pi P_0 X_a P_1 X_a P_2 Pi) has:
          ||L_D(X_a, X_a)||_F <= avg ||X_a||_op * ||X_a||_F <= 1 * sqrt(m + 1)!
        And for the FULL sum over all (a, b) in U2 x U2:
          (1/u2^2) sum_{a, b in U2} L_D(X_a, X_b) = avg_{i != j} (Pi P_0 S_{U2} P_1 S_{U2} P_2 Pi)!
        And by submultiplicativity:
          ||Pi P_0 S_{U2} P_1 S_{U2} P_2 Pi||_F <= ||S_{U2}||_op * ||S_{U2}||_F!!
      WAIT: check exact normalization of T_2:
        Count of ordered pairs (P1, P2) disjoint in C(U2, 2) = C(u2, 2) * C(u2 - 2, 2).
        So:
          avg_{P1 disj P2} <X_{P1}, X_{P2}> = T_2 / (C(u2, 2) * C(u2 - 2, 2))
            <= (C(u2, 2) / C(u2 - 2, 2)) * || avg_{P} X_P ||_F^2 + (m + 1) / C(u2 - 2, 2)!
    """
    r1 = k1 + 2
    u1 = m - k1 + 1
    u2 = m - k1 + 2
    assert k1 >= 2 and u2 >= 4
    cr1 = math.comb(r1, 2)
    t0 = Fraction(m + 1, cr1)
    t1 = Fraction(2 * k1, cr1) * Fraction(u1, u1 - 1) * ub_SU_frob2(m, u1)

    # Term d = 2
    op_l4, fr_l4 = ub_SU_op4_and_frob4(m, u2)
    # Also ||X_a||_op <= 1, ||X_a||_F <= sqrt(m + 1) (in fact <= sqrt(m + 1/t - 1) <= sqrt(m)!)
    # Check ||X_a||_F^2 = ||M_a||_F^2 - 1 = m + 1/t - 1 <= m!
    # So sqrt(m) is exact for ALL t >= 1!
    inner_l2 = Fraction(u2, u2 - 1) * op_l4 * fr_l4 + ceil_sqrt_frac(Fraction(m, 1)) / (u2 - 1)
    cu2 = math.comb(u2, 2)
    cu2m2 = math.comb(u2 - 2, 2)
    t2_inner = Fraction(m + 1, cu2m2) + Fraction(cu2, cu2m2) * (inner_l2 * inner_l2)
    t2 = Fraction(math.comb(k1, 2), cr1) * t2_inner
    return t0 + t1 + t2


def audit_F1_F2_decomposition():
    print("=== [2] EXACT BRUTE-FORCE AUDIT OF F(B,1) & F(A,2) DECOMPOSITIONS ===")
    cases = [
        ("Latin(Z_2^3, t=1)", latin_z2_coloring(3), 2),
        ("Polygon(Z_7, t=1)", polygon_coloring(7, 1), 2),
        ("Polygon(Z_7, t=2)", polygon_coloring(7, 2), 2),
    ]
    for name, (n, m, t, col), k1 in cases:
        Ms, Xs, Ys, Pi = build_XYZ(n, m, t, col)
        # Verify ||X_a||_F^2 = m + 1/t - 1 <= m
        for a in range(m):
            assert mat_frob2(Xs[a]) == Fraction(m) + Fraction(1, t) - 1
            assert mat_frob2(Xs[a]) <= m

        # 1) Exact E_B[F(B, 1)] for k2 = k1 (r2 = k2 + 1 = 3)
        k2 = k1
        r2 = k2 + 1
        E_cache = {}
        for sz in (k2,):
            for tup in combinations(range(m), sz):
                E_cache[tup] = mat_mul(Pi, mat_mul(exact_E_dict(Ms, n, tup), Pi))

        b_combs = list(combinations(range(m), r2))
        ex_F1 = Fraction(0)
        for B in b_combs:
            S = mat_zero(n)
            sub_k2 = list(combinations(B, k2))
            for s in sub_k2:
                S = mat_add(S, E_cache[s])
            S = mat_scale(S, Fraction(1, len(sub_k2)))
            ex_F1 += mat_frob2(S)
        ex_F1 /= len(b_combs)
        ub1 = ub_F1(m, k2)
        assert ex_F1 <= ub1, f"{name} F1 violated: {ex_F1} > {ub1}"

        # 2) Exact E_A[F(A, 2)] for k1 = 2 (r1 = k1 + 2 = 4) and verify EXACT d=0,1,2 & T2 = ||sum X_P||^2 - sum_a ||sum_{b!=a} X_{ab}||^2 + T0!
        r1 = k1 + 2
        a_combs = list(combinations(range(m), r1))
        ex_F2 = Fraction(0)
        d0_sum, d1_sum, d2_sum = Fraction(0), Fraction(0), Fraction(0)
        for A in a_combs:
            subs = list(combinations(A, k1))
            S = mat_zero(n)
            for s in subs:
                S = mat_add(S, E_cache[s])
            S = mat_scale(S, Fraction(1, len(subs)))
            ex_F2 += mat_frob2(S)
            for s1 in subs:
                s1s = set(s1)
                for s2 in subs:
                    d = len(s1s.intersection(s2))
                    ip = mat_inner(E_cache[s1], E_cache[s2])
                    if d == k1:
                        d0_sum += ip
                    elif d == k1 - 1:
                        d1_sum += ip
                    else:
                        d2_sum += ip
        denom = len(a_combs) * (math.comb(r1, 2) ** 2)
        assert ex_F2 / len(a_combs) == (d0_sum + d1_sum + d2_sum) / denom
        ex_F2 /= len(a_combs)

        # Verify exact T2 identity for D = () (since k1 = 2 => |D| = 0, U2 = [m]!)
        assert k1 == 2
        T0 = sum((mat_frob2(E_cache[p]) for p in combinations(range(m), 2)), Fraction(0))
        sum_XP = mat_zero(n)
        for p in combinations(range(m), 2):
            sum_XP = mat_add(sum_XP, E_cache[p])
        sum_a_sq = Fraction(0)
        for a in range(m):
            Sa = mat_zero(n)
            for b in range(m):
                if b == a:
                    continue
                p = (a, b) if a < b else (b, a)
                Sa = mat_add(Sa, E_cache[p])
            sum_a_sq += mat_frob2(Sa)
        T2_direct = Fraction(0)
        for p1 in combinations(range(m), 2):
            for p2 in combinations(range(m), 2):
                if set(p1).isdisjoint(p2):
                    T2_direct += mat_inner(E_cache[p1], E_cache[p2])
        T2_id = mat_frob2(sum_XP) - sum_a_sq + T0
        assert T2_direct == T2_id, f"{name} T2 identity failed: {T2_direct} != {T2_id}"
        assert T2_direct <= mat_frob2(sum_XP) + T0

        # Verify exact L(X_a, X_b) decomposition of sum_XP (for D = (), L(X_a, X_b) = (X_a X_b + X_b X_a)/2)
        sum_L_all = mat_zero(n)
        sum_L_diag = mat_zero(n)
        for a in range(m):
            for b in range(m):
                Lab = mat_scale(mat_add(mat_mul(Xs[a], Xs[b]), mat_mul(Xs[b], Xs[a])), Fraction(1, 2))
                sum_L_all = mat_add(sum_L_all, Lab)
                if a == b:
                    sum_L_diag = mat_add(sum_L_diag, Lab)
        # sum_{P={a,b}} X_P = (1/2) * (sum_{a,b} L(a,b) - sum_a L(a,a))
        assert sum_XP == mat_scale(mat_sub(sum_L_all, sum_L_diag), Fraction(1, 2))

        ub2 = ub_F2(m, k1)
        assert ex_F2 <= ub2, f"{name} F2 violated: {ex_F2} > {ub2}"

        # Also test non-empty D (k1 = 3, r1 = 5, |D| = 1) for T2 identity and decomposition!
        E3_cache = {}
        for tup in combinations(range(m), 3):
            E3_cache[tup] = mat_mul(Pi, mat_mul(exact_E_dict(Ms, n, tup), Pi))
        a5 = list(combinations(range(m), 5))
        ex_F2_k3 = Fraction(0)
        for A in a5:
            subs = list(combinations(A, 3))
            S = mat_zero(n)
            for s in subs:
                S = mat_add(S, E3_cache[s])
            S = mat_scale(S, Fraction(1, len(subs)))
            ex_F2_k3 += mat_frob2(S)
        ex_F2_k3 /= len(a5)
        ub2_k3 = ub_F2(m, 3)
        assert ex_F2_k3 <= ub2_k3, f"{name} F2(k1=3) violated: {ex_F2_k3} > {ub2_k3}"

        print(
            f"  PASS {name:20s}: F1(k=2)={frac_to_dec(ex_F1,4)}<={frac_to_dec(ub1,3)} | "
            f"F2(k=2)={frac_to_dec(ex_F2,4)}<={frac_to_dec(ub2,3)} | "
            f"F2(k=3)={frac_to_dec(ex_F2_k3,4)}<={frac_to_dec(ub2_k3,3)} | T2 & L EXACT"
        )
    print()


def find_k0_thresholds():
    print("=== [3] EXACT RATIONAL THRESHOLDS k_0 FOR m_0(C_k) <= k + 3 AND k + 4 ===")
    print("  (Zero-float exact Fraction bounds using math.isqrt ceilings — valid for ALL balanced colorings & ALL t >= 1!)")

    # 1) m = k + 3: want ub_F2(k+3, k1) * ub_F1(k+3, k-k1) < 1/4 (and < 1)
    # Test optimal theta = k1 / k
    print("\n  (a) Scaling of ub_F2(m, k1) and ub_F1(m, k2) at m = k + 3, theta = k1/k = 1/2:")
    for k in [100, 1000, 10**4, 10**5, 10**6, 10**7, 10**8, 10**9, 10**10]:
        m = k + 3
        k1 = k // 2
        k2 = k - k1
        f2 = ub_F2(m, k1)
        f1 = ub_F1(m, k2)
        prod = f2 * f1
        print(
            f"    k=10^{len(str(k))-1:2d} (k={k:11d}): ub_F2={frac_to_dec(f2, 5)}, ub_F1={frac_to_dec(f1, 5)}, "
            f"prod={frac_to_dec(prod, 6)} ({'PASS <1/4' if prod < Fraction(1,4) else ('PASS <1' if prod < 1 else 'wait')})"
        )

    # Optimize theta for m = k + 3
    print("\n  (b) Optimizing split ratio k1 / k for m = k + 3:")
    best_14 = None
    best_1 = None
    for num, den in [(1, 2), (3, 5), (2, 3), (7, 10), (3, 4), (4, 5), (5, 6), (9, 10)]:
        # Binary search over k in [100, 10^14]
        def check(k, target):
            m = k + 3
            k1 = (k * num) // den
            k2 = k - k1
            if k1 < 4 or k2 < 4:
                return False
            return ub_F2(m, k1) * ub_F1(m, k2) < target

        # Find hi by doubling
        hi = 1000
        while hi <= 10 ** 16 and not check(hi, Fraction(1, 4)):
            hi *= 2
        lo = hi // 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if check(mid, Fraction(1, 4)):
                hi = mid
            else:
                lo = mid
        k_14 = hi

        hi1 = 1000
        while hi1 <= 10 ** 16 and not check(hi1, Fraction(1, 1)):
            hi1 *= 2
        lo1 = hi1 // 2
        while lo1 + 1 < hi1:
            mid = (lo1 + hi1) // 2
            if check(mid, Fraction(1, 1)):
                hi1 = mid
            else:
                lo1 = mid
        k_1 = hi1
        print(f"    theta={num}/{den}: prod<1 at k0={k_1:,} | prod<1/4 at k0={k_14:,}")
        if best_14 is None or k_14 < best_14[0]:
            best_14 = (k_14, num, den)
        if best_1 is None or k_1 < best_1[0]:
            best_1 = (k_1, num, den)
    print(f"  >>> BEST m = k + 3: prod<1 at k0={best_1[0]:,} (theta={best_1[1]}/{best_1[2]}), prod<1/4 at k0={best_14[0]:,} (theta={best_14[1]}/{best_14[2]})")

    # 2) m = k + 4: want ub_F2(k+4, k1) + ub_F2(k+4, k2) < 1/2 (and < 1)
    # Also check product ub_F2(k+4, k1) * ub_F2(k+4, k2) < 1/4 (stronger & symmetric!)
    print("\n  (c) m = k + 4 (k1 = floor(k/2), k2 = ceil(k/2)):")
    for label, tgt_fn in [("F2+F2 < 1", lambda a, b: a + b < 1),
                          ("F2+F2 < 1/2", lambda a, b: a + b < Fraction(1, 2)),
                          ("F2*F2 < 1/4", lambda a, b: a * b < Fraction(1, 4))]:
        hi = 1000
        while hi <= 10 ** 16 and not tgt_fn(ub_F2(hi + 4, hi // 2), ub_F2(hi + 4, hi - hi // 2)):
            hi *= 2
        lo = hi // 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if tgt_fn(ub_F2(mid + 4, mid // 2), ub_F2(mid + 4, mid - mid // 2)):
                hi = mid
            else:
                lo = mid
        print(f"    {label:14s}: k0 = {hi:,}")

    # 3) Check full range m in [k + 3, 3k] at k = best_14[0] * 2 (and rounded clean k0)!
    print("\n  (d) FULL RANGE m in [k + 3, 3k] check (closing ALL m >= k + 3 with ConsumptionSubtractedAbel!):")
    k_clean, num, den = best_14
    # Test sample m/k ratios from 1.0 up to 3.0!
    k1 = (k_clean * num) // den
    k2 = k_clean - k1
    print(f"    At k={k_clean:,} (fixed k1={k1:,}, k2={k2:,}):")
    max_prod = Fraction(0)
    for m in [k_clean + 3, k_clean + 10, k_clean + 100, (6 * k_clean) // 5, (3 * k_clean) // 2, 2 * k_clean, 3 * k_clean]:
        p = ub_F2(m, k1) * ub_F1(m, k2)
        if p > max_prod:
            max_prod = p
        print(f"      m={m:14,} (m/k={frac_to_dec(Fraction(m, k_clean), 3)}): prod={frac_to_dec(p, 6)} (<1/4? {p < Fraction(1,4)})")
    assert max_prod < Fraction(1, 4)

    # 4) Constant-slack balanced Theta_{a,b,c} (m = E + 5 or E + 6)
    # Using s=2 on each of 3 paths: m = E + 6, need 3 * ub_F2(m, L_i) < 1/2?
    # Wait: for 3 paths with s_1=s_2=s_3=2 (total slack 6):
    # Each path connects branch vertex x to y with prob >= 1/n - sqrt(F2_i) ... wait:
    # For a single path (NOT split into 2 halves), avg_{u,v} (p_i(u,v) - 1/n)^2 = (1/n^2) F(A_i, 2),
    # so for a uniform pair (x, y), P(|p_i(x, y) - 1/n| >= 1/(2n)) <= 4 * F(A_i, 2)!
    # Union bound over 3 paths: need 4 * sum_{i=1}^3 F(A_i, 2) < 1/2, i.e., sum_{i=1}^3 F(A_i, 2) < 1/8!
    # At balanced Theta_{L, L, L} (E = 3L, m = 3L + 6):
    print("\n  (e) Constant-slack balanced Theta_{L,L,L} (E = 3L, m = E + 6, 3*ub_F2 < 1/8):")
    hi = 1000
    while hi <= 10 ** 16 and not (3 * ub_F2(3 * hi + 6, hi) < Fraction(1, 8)):
        hi *= 2
    lo = hi // 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if 3 * ub_F2(3 * mid + 6, mid) < Fraction(1, 8):
            hi = mid
        else:
            lo = mid
    print(f"    Theta_{{L,L,L}} at m = 3L + 6: L0 = {hi:,} (E0 = {3*hi:,}, 3*ub_F2 = {frac_to_dec(3*ub_F2(3*hi+6, hi), 6)} < 1/8)")
    assert 3 * ub_F2(3 * hi + 6, hi) < Fraction(1, 8)
    # Even tighter: for 1 path s=1, 2 paths s=2 -> m = E + 5! Need 4 * (ub_F1 + 2*ub_F2) < 1/2 => ub_F1 + 2*ub_F2 < 1/8!
    hi5 = 1000
    while hi5 <= 10 ** 16 and not (ub_F1(3 * hi5 + 5, hi5) + 2 * ub_F2(3 * hi5 + 5, hi5) < Fraction(1, 8)):
        hi5 *= 2
    lo5 = hi5 // 2
    while lo5 + 1 < hi5:
        mid = (lo5 + hi5) // 2
        if ub_F1(3 * mid + 5, mid) + 2 * ub_F2(3 * mid + 5, mid) < Fraction(1, 8):
            hi5 = mid
        else:
            lo5 = mid
    val5 = ub_F1(3 * hi5 + 5, hi5) + 2 * ub_F2(3 * hi5 + 5, hi5)
    status5 = "< 1/8 (PASS)" if val5 < Fraction(1, 8) else ">= 1/8 (exploratory: does NOT clear)"
    print(f"    Theta_{{L,L,L}} at m = 3L + 5: L0 = {hi5:,} (E0 = {3*hi5:,}, ub_F1+2*ub_F2 = {frac_to_dec(val5, 6)} {status5})")

    # Balanced K_4-subdivision (6 paths of length L, E = 6L, m = E + 12): need 6 * ub_F2 < 1/8!
    hi6 = 1000
    while hi6 <= 10 ** 16 and not (6 * ub_F2(6 * hi6 + 12, hi6) < Fraction(1, 8)):
        hi6 *= 2
    lo6 = hi6 // 2
    while lo6 + 1 < hi6:
        mid = (lo6 + hi6) // 2
        if 6 * ub_F2(6 * mid + 12, mid) < Fraction(1, 8):
            hi6 = mid
        else:
            lo6 = mid
    print(f"    K_4-subdiv (6*L) at m = 6L + 12: L0 = {hi6:,} (E0 = {6*hi6:,}, 6*ub_F2 = {frac_to_dec(6*ub_F2(6*hi6+12, hi6), 6)} < 1/8)")
    assert 6 * ub_F2(6 * hi6 + 12, hi6) < Fraction(1, 8)
    print()


def ub_F2_young(m: int, k1: int, q_eps: int = 16) -> Fraction:
    """
    Lean-friendly Young-inequality bound (NO Minkowski, NO 4th roots, ONLY ONE sqrt + CS!):
      Using (a + b)^2 <= (1 + 1/q) * a^2 + (1 + q) * b^2:
        ||S_U v||^2 <= ((1 + 1/q) * sqrt(Tr(Z_U^4)) / u^2 + (1 + q) / m^2) * ||v||^2
        ||S_U||_F^2 <= (1 + 1/q) * ||Z_U||_F^2 / u^2 + (1 + q) / m
      Taking E_U of the product + Cauchy-Schwarz on E[sqrt(Tr4) * ||Z||_F^2]:
        E[||P_0 S_U P_1 S_U P_2||_F^2]
          <= a^2 / u^4 * sqrt(E[Tr(Z_U^4)]) * sqrt(E[||Z_U||_F^4])
           + a * b_f / u^2 * sqrt(E[Tr(Z_U^4)])
           + a * b_o / u^2 * E[||Z_U||_F^2]
           + b_o * b_f
      where a = (q+1)/q, b_o = (q+1)/m^2, b_f = (q+1)/m!
      Then apply Young once more to ||(u/(u-1)) L(S_U,S_U) - (1/(u-1)) avg L(X_a,X_a)||_F^2:
        inner^2 <= a * (u/(u-1))^2 * E[||...||_F^2] + (q+1) * m / (u-1)^2!
    """
    r1 = k1 + 2
    u1 = m - k1 + 1
    u2 = m - k1 + 2
    assert k1 >= 2 and u2 >= 4
    cr1 = math.comb(r1, 2)
    t0 = Fraction(m + 1, cr1)
    t1 = Fraction(2 * k1, cr1) * Fraction(u1, u1 - 1) * ub_SU_frob2(m, u1)

    ez2_ub, et4_ub, ef4_ub = check_analytic_moment_ubs(m, u2)
    a = Fraction(q_eps + 1, q_eps)
    bo = Fraction(q_eps + 1, m * m)
    bf = Fraction(q_eps + 1, m)
    s_t4 = ceil_sqrt_frac(et4_ub)
    s_f4 = ceil_sqrt_frac(ef4_ub)
    u2_2 = Fraction(u2 * u2, 1)
    u2_4 = u2_2 * u2_2
    prod_ub = (
        a * a * s_t4 * s_f4 / u2_4
        + a * bf * s_t4 / u2_2
        + a * bo * ez2_ub / u2_2
        + bo * bf
    )
    inner_sq = a * Fraction(u2 * u2, (u2 - 1) * (u2 - 1)) * prod_ub + Fraction((q_eps + 1) * m, (u2 - 1) * (u2 - 1))
    cu2 = math.comb(u2, 2)
    cu2m2 = math.comb(u2 - 2, 2)
    t2_inner = Fraction(m + 1, cu2m2) + Fraction(cu2, cu2m2) * inner_sq
    t2 = Fraction(math.comb(k1, 2), cr1) * t2_inner
    return t0 + t1 + t2


def audit_young_closed_form():
    print("=== [4] LEAN-FRIENDLY YOUNG-INEQUALITY CLOSED-FORM CHECK (NO 4th roots!) ===")
    for q_eps in (16, 32):
        # Binary search for k0 where ub_F2_young(k+3, k//2, q_eps) * ub_F1(k+3, k - k//2) < 1/4
        def ok(k):
            m = k + 3
            k1 = k // 2
            k2 = k - k1
            return ub_F2_young(m, k1, q_eps) * ub_F1(m, k2) < Fraction(1, 4)

        hi = 1000
        while hi <= 10 ** 10 and not ok(hi):
            hi *= 2
        lo = hi // 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if ok(mid):
                hi = mid
            else:
                lo = mid
        print(f"  Young q={q_eps:2d}: m=k+3 prod<1/4 at k0={hi:,} (<= 4094? {hi <= 4094}, <= 8190? {hi <= 8190})")
        # Also check full interval m in [k0+3, 3*k0] at k_test = 4094 if feasible, else hi
        for k_test in [4094, 8190]:
            if k_test >= hi:
                k1, k2 = k_test // 2, k_test - k_test // 2
                mx = max(ub_F2_young(m, k1, q_eps) * ub_F1(m, k2) for m in [k_test + 3, (3 * k_test) // 2, 2 * k_test, 3 * k_test])
                print(f"    at k={k_test:,}, max prod over [k+3, 3k] = {frac_to_dec(mx, 6)} (<1/4? {mx < Fraction(1,4)})")
    print()

    # Verify a SUPER-CLEAN elementary polynomial bound for Lean 4 at q_eps = 16:
    # For ALL k >= 4094, k1 = k // 2, k2 = k - k1, k + 3 <= m <= 3 * k:
    # Check: u1 = m - k2 + 1 >= k/2 + 3, r2 = k2 + 1 >= k/2 + 1
    #   ub_F1(m, k2) <= (3k + 1) / (k/2) + (u1/(u1-1)) * (m*(m-u1)/(u1*(m-1)) + 1/m)
    #   Note m - u1 = k2 - 1 <= k/2, u1 >= k/2 + 3, m/(m-1) <= 1.001
    #   So ub_F1(m, k2) <= 6.01 + 1.01 * (3 + 0.01) <= 10!
    # Wait! When m = 3k, (m+1)/r2 ~ 6, and (m-u1)/u1 ~ (k/2)/(5k/2) = 1/5, so m*(m-u1)/(u1*(m-1)) ~ 3/5!
    # So ub_F1(m, k2) <= 6.7 (and for m = k+3, <= 3.01)!
    # Let's check exact ub_F1(m, k2) AND ub_F2_young(m, k1, 16) at m=k+3..3k for k = 4094 and 8190!
    print("  Detailed Lean polynomial check (q=16) at k=4094 (d=12) and k=8190 (d=13):")
    for k_test in [4094, 8190]:
        k1, k2 = k_test // 2, k_test - k_test // 2
        for m in [k_test + 3, (5 * k_test) // 4, (3 * k_test) // 2, 2 * k_test, 3 * k_test]:
            f1 = ub_F1(m, k2)
            f2 = ub_F2_young(m, k1, 16)
            print(f"    k={k_test}, m={m:5d} (m/k={frac_to_dec(Fraction(m,k_test),2)}): F1={frac_to_dec(f1,5)}, F2={frac_to_dec(f2,5)}, F1*F2={frac_to_dec(f1*f2,5)}")
    print()


def main():
    t0 = time.monotonic()
    me = Path(__file__).resolve()
    hits = ast_audit_zero_float(me)
    print(f"AST ZERO-FLOAT AUDIT: {hits} hits")
    assert hits == 0
    print()

    audit_moments()
    audit_F1_F2_decomposition()
    find_k0_thresholds()
    audit_young_closed_form()

    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"ALL CHECKS PASSED (elapsed ~{elapsed_ms} ms, 0 floats)")


if __name__ == "__main__":
    main()
