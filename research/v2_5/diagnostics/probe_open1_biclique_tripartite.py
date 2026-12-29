#!/usr/bin/env python3
"""
Expedition 1: Open Problems 1 & 3
  Part 1A: Complete Tripartite K_{a,b,c} (cyclic Z_{2rm+1} & Polygon 1-Factorization)
  Part 1B: Balanced Bicliques K_{a,a} (a=7,8,9,10) & small odd K_{5,b} (b<67)
  Part 1C: Sharp Strict-Dirac (v<34) & Dirac-Boundary Prism K_a □ K_2 (v<106)

Pure Python stdlib (math, fractions.Fraction, random). Zero external dependencies.
All floats are strictly for exploratory integral/ratio printouts; Bonferroni audits
are exact integer brute-force assertions on small odd M and N.
"""
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def desc_fact(n: int, k: int) -> int:
    p = 1
    for i in range(k):
        p *= (n - i)
    return p


def abs_dist(u: int, v: int, N: int) -> int:
    d = (u - v) % N
    return min(d, N - d)


def log_binom(n: int, k: int) -> float:
    return math.lgamma(n + 1) - math.lgamma(k + 1) - math.lgamma(n - k + 1)


def log_ratio_from_logI(log_I: float, log_aut: float, r: int, m: int, has_DN: bool = True) -> float:
    # has_DN=True: cyclic Z_{2rm+1} gives (I_0 / (2 * |Aut|)) * r^m / C(rm, m)
    # has_DN=False: polygon 1-factorization gives (I_fac / |Aut|) * r^m / C(rm, m)
    extra = -math.log(2.0) if has_DN else 0.0
    return log_I - log_aut + extra + m * math.log(r) - log_binom(r * m, m)


# ---------------------------------------------------------------------------
# Cyclic Z_{2rm+1} exact Bonferroni bounds (from verify_k666_collision_exact.py)
# ---------------------------------------------------------------------------

def N2_cyclic(N: int, f0: int, d: int, anchor_in_By: bool = True) -> int:
    if N < 2 * f0 + 2 * d:
        return N * N
    g3 = math.gcd(3, N)
    main = (N - f0) * (N - 2 * f0 - 2 * d)
    s12 = (f0 * f0 - 3 * f0 + 2) if anchor_in_By else (f0 * f0 - f0)
    s14 = d * (f0 - 1) if anchor_in_By else d * f0
    s23 = d * (f0 - 1) if anchor_in_By else d * f0
    s34 = g3 * d * d
    return main + s12 + s14 + s23 + s34


def N3_cyclic(N: int, f0: int, d: int) -> int:
    if N < 3 * f0 + 4 * d + 4:
        return N * N * N
    g3 = math.gcd(3, N)
    M = N - f0 - 2 * d
    P = N2_cyclic(N, f0, d, anchor_in_By=True)
    main = P * (N - 3 * f0 - 4 * d - 4)
    t_A1A2 = M * (f0 * f0 - 3 * f0 + 2)
    t_A1A3 = M * (f0 * f0 - f0)
    t_A2A3 = (N - f0) * (f0 * f0 - 3 * f0 + 2)
    t_A1S4 = M * d * (f0 - 1)
    t_A2S3 = M * d * (f0 - 1)
    t_A1S4p = M * d * f0
    t_A3S3p = M * d * f0
    t_A2S3p = (N - f0) * d * f0
    t_A2S4p = (N - f0) * d * f0
    t_A3S3 = (N - f0) * d * f0
    t_A3S4 = (N - f0) * d * f0
    t_S3S4 = M * g3 * d * d
    t_S3pS4p = M * g3 * d * d
    t_S_cross = 4 * (N - f0) * d * d
    t_S5A = 6 * (N - f0) * f0 + M * f0
    t_S5S = (6 + 3 * g3) * (N - f0) * d + 2 * d * M
    t_S5S5 = g3 * (N - f0) + g3 * M + (g3 - 1) * (N - f0)
    return (main + t_A1A2 + t_A1A3 + t_A2A3
            + t_A1S4 + t_A2S3 + t_A1S4p + t_A3S3p
            + t_A2S3p + t_A2S4p + t_A3S3 + t_A3S4
            + t_S3S4 + t_S3pS4p + t_S_cross
            + t_S5A + t_S5S + t_S5S5)


# ---------------------------------------------------------------------------
# Polygon 1-Factorization (M odd, N=M+1, c(i,j)=i+j mod M, c(i,inf)=2i mod M)
# Exact Bonferroni Pair P2 and Triple P3 Bounds + Brute-Force Audit!
# ---------------------------------------------------------------------------

def P2_poly(M: int, f0: int, d: int, c1_in_By: bool = True, exact_y_margin: bool = False) -> int:
    """
    Count valid (y, z) in Z_M^2 (avoiding inf) where:
      - F0 subset Z_M is arbitrary set of used colors, |F0| = f0.
      - B_y subset Z_M, |B_y| = d, c1 in Z_M (with c1 in B_y if c1_in_By).
      - y avoids B_y + {?}: specifically, for every b in B_y, y + b not in F0, i.e., y not in F0 - b;
        also y != b, and all y + b distinct (automatic).
      - Note y also avoids (F0 - c1) if c1_in_By (so y + c1 not in F0), and y != c1.
      - z avoids:
          S1 = F0 - c1      (size f0)   [so c1 + z not in F0]
          S2(y) = F0 - y    (size f0)   [so y + z not in F0]
          S3(y) = {b + y - c1 : b in B_y} (size d) [so c1 + z != b + y]
          Also z != c1, z != y, and z not in B_y (or we include z != b? Wait: c(z, c1)=c(b, c1) impossible;
          if z in B_y is forbidden as vertex collision, add d to forbidden set of z, OR keep simple!)
          Let's ALSO forbid z in B_y (and y in B_y) — in our graph z is a NEW vertex outside B_y!
          Wait: for vertex collision z = b (b in B_y):
            S4_vert = B_y (size d).
      Let's compute the exact Bonferroni bound for z avoiding:
        S1 = F0 - c1 (f0), S2 = F0 - y (f0), S3(y) = {b + y - c1 : b in B_y} (d),
        AND (if include_vcol) B_y (d) and {y} (1) and {c1} (1).
      Check intersections summed over valid y (<= Y_max = M - f0 - d if c1_in_By, or M - f0):
        1. S1 & S2: f0 - c1 = f0' - y <=> y - c1 = f0' - f0.
           If c1_in_By, then y + c1 not in F0... wait, that's y + c1, NOT y - c1!
           So for fixed (u1, u2) in F0 x F0, y = c1 + u2 - u1 gives 1 solution -> <= f0^2!
           (Wait: u1 = u2 gives y = c1, forbidden! So <= f0^2 - f0!)
        2. S1 & S3(y): u - c1 = b + y - c1 <=> y + b = u in F0!
           FORBIDDEN for EVERY b in B_y!! So S1 & S3(y) = 0!!
        3. S2 & S3(y): u - y = b + y - c1 <=> 2y = c1 + u - b.
           Since M is odd, 2 is invertible mod M! Unique y for each (u, b) -> <= d * f0!
        4. B_y & S1: b = u - c1 => independent of y, <= d * Y_max? Wait:
           we don't even need B_y separately because in the graph, for a fixed b in B_y,
           the vertex collision z = b is already handled by subtracting |B_y \ (S1 U S2 U S3)|
           — wait, simply counting |S1 U S2 U S3| and adding B_y separately costs d * Y_max,
           which equals simply replacing N - 2f0 - d by N - 2f0 - 2d + intersections!
           Actually for K_{a,b,c}, z ∈ A_k is NOT adjacent to B_y? Wait: in K_{a,b,c}, B_y = A_{<k} ∪ C_{<k},
           so z ∈ A_k avoiding A_{<k} ∪ C_{<k} is ALREADY subtracted as a vertex set of size <= |V_used|!
           Let's verify: |Z_M \ (V_used ∪ S1 ∪ S2 ∪ S3)| = M - |V_used| - |S1| - |S2| - |S3| + ...
           So let's keep S1, S2, S3 PLUS V_rem = {v in V_used : v not in ...} cleanly!
    """
    Y_max = M - (f0 + d if exact_y_margin else f0)
    if M < 2 * f0 + d:
        return M * M
    main = Y_max * (M - 2 * f0 - d)
    # Pairwise intersections of (S1, S2, S3) summed over valid y (with y != c1, y + b not in F0):
    s12 = f0 * f0 - f0      # u1 != u2 (since u1=u2 => y = c1)
    s13 = 0                 # y + b = u in F0 is forbidden!
    s23 = d * f0            # 2y = c1 + u - b (M odd -> unique y)
    return main + s12 + s13 + s23


def P2_poly_with_avoid(M: int, f0: int, d: int, v_avoid: int) -> int:
    """
    Same as P2_poly, where z ALSO avoids a fixed vertex set V_a of size v_avoid (with c1 in V_a,
    B_y subset V_a, and y not in V_a).
    Let's bound |(Z_M \ V_a) \ (S1 U S2 U S3)| by:
      (M - v_avoid) - |S1| - |S2| - |S3| + |S1∩S2| + |S1∩S3| + |S2∩S3|
      + |V_a ∩ S1| + |V_a ∩ S2| + |V_a ∩ S3|.
    Wait:
      - |V_a ∩ S1| <= v_avoid * f0 / ... no, just min(v_avoid, f0) per y! (Independent of y!)
      - Actually, if c1 is adjacent to EVERY v in V_a? No, for v != c1, c(c1, v) is in F0 (if edge in H),
        so v IS in S1 = F0 - c1!! That's HUGE: every neighbor of c1 in V_a is ALREADY in S1!
      - Let d_c1 = #{v in V_a : v ~ c1} (already in S1!), so |V_a \ S1| <= v_avoid - d_c1!
      - Simply put: |S1 U S2 U S3 U V_a| >= |S1| + |S2| + |S3| - |S1∩S2| - |S1∩S3| - |S2∩S3|.
      So `M - |S1 U S2 U S3 U V_a| <= M - 2f0 - d + s12 + s23` is ALWAYS valid even without V_a,
      and subtracting (v_avoid - d_c1) only helps when |V_a ∩ (S2 U S3)| is bounded!
    """
    return P2_poly(M, f0, d, c1_in_By=True, exact_y_margin=False)


def P3_poly(M: int, f0: int, d: int, v_extra: int = 0) -> int:
    """
    Polygon 1-Factorization (M odd) exact upper bound on valid triples (y, z, x) in Z_M^3:
      - y avoids F0 - b for all b in B_y (|B_y|=d, with c1, a1 in B_y, a1 != c1), and y != b.
      - z avoids F0 - b' for all b' in B_z (|B_z|=d, with c1 in B_z, a1 not in B_z),
        F0 - y, {b + y - c1 : b in B_y}, z != a1, z != y, z not in B_y, z not in B_z.
      - x avoids the 8 sets (NO 2y-b, NO 2z-b', NO 2y-z, NO 2z-y!!):
          A1 = F0 - a1                (f0)
          A2 = F0 - y                 (f0)
          A3 = F0 - z                 (f0)
          S3 = {b + y - a1 : b in B_y}   (d)
          S3'= {b'+ z - a1 : b' in B_z}  (d)
          e1 = {y + z - a1}           (1)   [c(a1,x) = c(y,z)]
          e2 = {a1 + z - y}           (1)   [c(y,x) = c(a1,z)]
          e3 = {a1 + y - z}           (1)   [c(z,x) = c(a1,y)]
        (Plus x != a1, y, z and B_y, B_z if desired; note since y, z, a1 are distinct and M odd,
         Bonferroni on these 8 sets ALWAYS gives a valid upper bound!)
    CHECK ALL C(8, 2) = 28 pairwise intersections summed over valid (y, z) in P2:
      Let Y_max = M - f0 - 1 (since y != a1 and y not in F0 - c1), and Z_max = M - f0 - 1 per y,
      and also for fixed z, y avoids F0 - c1 and y != z => Y_per_z <= M - f0 - 1.
      Actually use simple safe upper bound Y_max = M - f0, Z_max = M - f0 (and P = P2_poly(M, f0, d)):
      Group A (3 pairs among A1, A2, A3):
        A1 & A2: u1 - a1 = u2 - y  => y = a1 + u2 - u1 (u1 != u2 since y != a1), <= (f0^2 - f0) * Z_max
        A1 & A3: u1 - a1 = u3 - z  => z = a1 + u3 - u1 (u1 != u3 since z != a1), <= (f0^2 - f0) * Y_max
        A2 & A3: u2 - y  = u3 - z  => z = y + u3 - u2  (u2 != u3 since z != y),  <= (f0^2 - f0) * Y_max
      Group B (6 pairs among {A1,A2,A3} x {S3, S3'}):
        A1 & S3:  u - a1 = b + y - a1  <=> y + b = u in F0  -> EXACT 0!
        A1 & S3': u - a1 = b' + z - a1 <=> z + b'= u in F0  -> EXACT 0!
        A2 & S3:  u - y  = b + y - a1  <=> 2y = a1 + u - b  -> M odd, 1 sol y => <= d * f0 * Z_max
        A3 & S3:  u - z  = b + y - a1  <=> z = a1 + u - b - y -> 1 sol z per y => <= d * f0 * Y_max
        A2 & S3': u - y  = b' + z - a1 <=> z = a1 + u - b' - y -> 1 sol z per y => <= d * f0 * Y_max
        A3 & S3': u - z  = b' + z - a1 <=> 2z = a1 + u - b' -> M odd, 1 sol z => <= d * f0 * Y_max
      Group C (1 pair: S3 & S3'):
        b + y - a1 = b' + z - a1 <=> z = y + b - b' -> 1 sol z per y => <= d * d * Y_max
      Group D (9 pairs among {e1, e2, e3} x {A1, A2, A3}):
        e1 = y + z - a1:
          & A1: y + z = u in F0 (1 sol z per y)        -> <= f0 * Y_max
          & A2: 2y + z = a1 + u (1 sol z per y)        -> <= f0 * Y_max
          & A3: y + 2z = a1 + u (1 sol z per y)        -> <= f0 * Y_max
        e2 = a1 + z - y:
          & A1: 2a1 + z - y = u (1 sol z per y)        -> <= f0 * Y_max
          & A2: a1 + z = u in F0 (WAIT: a1 in B_y? No, z ~ a1? In K_{a,b,c}, z ∈ A_k NOT ~ a1! So 1 sol z) -> <= f0 * Y_max
          & A3: 2z = y + u - a1 (1 sol z per y)        -> <= f0 * Y_max
        e3 = a1 + y - z:
          & A1: 2a1 + y - z = u (1 sol z per y)        -> <= f0 * Y_max
          & A2: 2y = z + u - a1 (1 sol z per y)        -> <= f0 * Y_max
          & A3: a1 + y = u in F0 (FORBIDDEN! a1 in B_y!) -> EXACT 0!
        Total Group D: 8 * f0 * Y_max (using conservative Y_max for all, wait: check & A1/A2/A3 again!).
      Group E (6 pairs among {e1, e2, e3} x {S3, S3'}):
        e1 = y + z - a1:
          & S3:  z = b in B_y (FORBIDDEN! z not in B_y!) -> EXACT 0!
          & S3': y = b' in B_z (FORBIDDEN! y not in B_z!) -> EXACT 0!
        e2 = a1 + z - y:
          & S3:  2a1 + z - 2y = b (1 sol z per y) -> <= d * Y_max
          & S3': 2a1 - y = b' (1 sol y per b')    -> <= d * Z_max
        e3 = a1 + y - z:
          & S3:  2a1 - z = b (1 sol z per b)      -> <= d * Y_max
          & S3': 2a1 + y - 2z = b' (1 sol z per y)-> <= d * Y_max
        Total Group E: 3 * d * Y_max + d * Z_max.
      Group F (3 pairs among {e1, e2, e3}):
        e1 = e2: 2y = 2a1 <=> y = a1 (FORBIDDEN!) -> EXACT 0!
        e1 = e3: 2z = 2a1 <=> z = a1 (FORBIDDEN!) -> EXACT 0!
        e2 = e3: 2z = 2y  <=> z = y  (FORBIDDEN!) -> EXACT 0!
    """
    if M < 3 * f0 + 2 * d + 3:
        return M * M * M
    P = P2_poly(M, f0, d, c1_in_By=True)
    main = P * (M - 3 * f0 - 2 * d - 3)
    Y_max = M - f0
    Z_max = M - f0
    grpA = (f0 * f0 - f0) * (Z_max + 2 * Y_max)
    grpB = d * f0 * (Z_max + 3 * Y_max)
    grpC = d * d * Y_max
    grpD = 8 * f0 * Y_max
    grpE = d * (3 * Y_max + Z_max)
    return main + grpA + grpB + grpC + grpD + grpE


def audit_polygon_bonferroni():
    print("=== [0] Exact Integer Brute-Force Audit: Polygon 1-Factorization P2 & P3 ===")
    rng = random.Random(20261226)
    p2_checks = 0
    p3_checks = 0
    for M in (15, 21, 25):
        for f0 in (2, 3, 4, 5):
            if 3 * f0 + 2 * 2 + 3 > M:
                continue
            # Test adversarial AP F0 and random F0
            for mode in ("AP", "RAND1", "RAND2"):
                if mode == "AP":
                    F0 = set(range(f0))
                else:
                    F0 = set(rng.sample(range(M), f0))
                for d in (2, 3):
                    if M < 2 * f0 + d:
                        continue
                    By = set(rng.sample(range(M), d))
                    c1 = next(iter(By))
                    a1 = next(x for x in By if x != c1)
                    # Build Bz of size d containing c1 and NOT a1
                    pool_z = [v for v in range(M) if v != a1 and v != c1]
                    Bz = {c1} | set(rng.sample(pool_z, d - 1))

                    # Count valid (y, z) for P2
                    cnt2 = 0
                    for y in range(M):
                        if y in By or any((y + b) % M in F0 for b in By):
                            continue
                        S1 = {(u - c1) % M for u in F0}
                        S2 = {(u - y) % M for u in F0}
                        S3 = {(b + y - c1) % M for b in By}
                        forb = S1 | S2 | S3
                        cnt2 += M - len(forb)
                    ub2 = P2_poly(M, f0, d, c1_in_By=True)
                    assert cnt2 <= ub2, f"P2 FAIL M={M} f0={f0} d={d} mode={mode}: {cnt2} > {ub2}"
                    p2_checks += 1

                    # Count valid (y, z, x) for P3 (only d=2 to be fast)
                    if d == 2 and M >= 3 * f0 + 2 * d + 3:
                        cnt3 = 0
                        for y in range(M):
                            if y in By or y in Bz or any((y + b) % M in F0 for b in By):
                                continue
                            S1 = {(u - c1) % M for u in F0}
                            S2 = {(u - y) % M for u in F0}
                            S3 = {(b + y - c1) % M for b in By}
                            forb_z = S1 | S2 | S3 | By | Bz | {y, a1}
                            for z in range(M):
                                if z in forb_z or any((z + b) % M in F0 for b in Bz):
                                    continue
                                A1 = {(u - a1) % M for u in F0}
                                A2 = {(u - y) % M for u in F0}
                                A3 = {(u - z) % M for u in F0}
                                S3a = {(b + y - a1) % M for b in By}
                                S3b = {(b + z - a1) % M for b in Bz}
                                e1 = (y + z - a1) % M
                                e2 = (a1 + z - y) % M
                                e3 = (a1 + y - z) % M
                                forb_x = A1 | A2 | A3 | S3a | S3b | {e1, e2, e3}
                                cnt3 += M - len(forb_x)
                        ub3 = P3_poly(M, f0, d)
                        assert cnt3 <= ub3, f"P3 FAIL M={M} f0={f0} d={d} mode={mode}: {cnt3} > {ub3}"
                        p3_checks += 1
    print(f"  [PASS] P2_poly: {p2_checks}/{p2_checks} exact checks; P3_poly: {p3_checks}/{p3_checks} exact checks.\n")


# ---------------------------------------------------------------------------
# Clique-Cover Occupancy integral bound (exploratory float, tight upper bound)
# ---------------------------------------------------------------------------

def log_cc_occ_upper(d: int, s_vec: tuple[int, ...], lam: float, steps: int = 2000) -> float:
    """
    Upper bound on log(I(G, lam)) / n using exact Clique-Cover Occupancy Theorem:
      log(I(G, lam)) / n <= int_0^lam f(t) dt,
      f(t) = 1 / ( d * (1 - 1/Q(t)) / L(t) + (1 + t) ),
      Q(t) = prod (1 + s_i t),  L(t) = sum s_i t / (1 + s_i t).
    Note: f(t) is strictly decreasing on [0, inf), so LEFT Riemann sum is a STRICT upper bound!
    """
    if lam <= 0.0:
        return 0.0
    dt = lam / steps
    total = 0.0
    for j in range(steps):
        t = j * dt
        if t == 0.0:
            # lim_{t->0} (1 - 1/Q(t))/L(t) = 1, so f(0) = 1 / (d + 1)
            fval = 1.0 / (d + 1.0)
        else:
            logQ = 0.0
            L = 0.0
            for s in s_vec:
                if s > 0:
                    st = s * t
                    logQ += math.log1p(st)
                    L += st / (1.0 + st)
            one_minus_invQ = -math.expm1(-logQ)
            fval = 1.0 / (d * (one_minus_invQ / L) + 1.0 + t)
        total += fval * dt
    return total


def opt_cc_occ_bound_log_IS(n: int, k: int, d: int, s_vec: tuple[int, ...]) -> tuple[float, float]:
    """Return (min log upper bound on i_k(G), optimal lam) using i_k(G) <= I(G, lam) / lam^k."""
    # Golden-section / log-grid search over lam
    best = float("inf")
    best_lam = 0.0
    for e in range(-60, 41):
        lam = 10.0 ** (e / 10.0)
        val = n * log_cc_occ_upper(d, s_vec, lam, steps=600) - k * math.log(lam)
        if val < best:
            best = val
            best_lam = lam
    # Refine around best_lam
    lo = math.log(best_lam) - 0.5
    hi = math.log(best_lam) + 0.5
    for _ in range(25):
        m1 = lo + (hi - lo) * 0.382
        m2 = lo + (hi - lo) * 0.618
        v1 = n * log_cc_occ_upper(d, s_vec, math.exp(m1), steps=1000) - k * m1
        v2 = n * log_cc_occ_upper(d, s_vec, math.exp(m2), steps=1000) - k * m2
        if v1 < v2:
            hi = m2
            best, best_lam = v1, math.exp(m1)
        else:
            lo = m1
            best, best_lam = v2, math.exp(m2)
    return best, best_lam


def balanced_tuple(total: int, parts: int, cap: int) -> tuple[int, ...]:
    """Given parts cliques each of size <= cap summing to total, return the
    most-balanced (Schur-minimal) profile (worst case for Occupancy!)."""
    q, rem = divmod(total, parts)
    res = [q + (1 if i < rem else 0) for i in range(parts)]
    assert all(x <= cap for x in res), (total, parts, cap, res)
    return tuple(res)


def max_skew_tuple(total: int, parts: int, cap: int) -> tuple[int, ...]:
    """Wait: check which is WORST (largest f(t)): maximal skew (all cliques = cap)!
    Yes! By Schur concavity of log(1 + s t) / ... wait: smaller sum of log(1+st) => smaller Q => larger f(t),
    and log(1+st) is CONCAVE in s, so SKEWED (cap, cap, ..., rem, 0) MINIMIZES Q and MAXIMIZES f(t)!"""
    rem = total
    res = []
    for _ in range(parts):
        take = min(rem, cap)
        res.append(take)
        rem -= take
    assert rem == 0
    return tuple(res)


# ---------------------------------------------------------------------------
# Part 1A: Complete Tripartite K_{a,b,c}
# ---------------------------------------------------------------------------

def aut_tripartite(a: int, b: int, c: int) -> int:
    aut = math.factorial(a) * math.factorial(b) * math.factorial(c)
    if a == b == c:
        aut *= 6
    elif a == b or b == c or a == c:
        aut *= 2
    return aut


def part1A_tripartite():
    print("=== [1A] Complete Tripartite K_{a,b,c} ===")
    cases = [
        (3, 3, 3), (3, 4, 4), (3, 5, 5),
        (4, 4, 4), (4, 4, 5), (4, 5, 5), (4, 5, 6),
        (5, 5, 5), (5, 5, 6), (5, 6, 6),
    ]
    print(f"  {'Graph':9s} {'m':>3s} {'r':>2s} | {'Cyc 1-nbr':>10s} {'Cyc TriN3':>10s} | {'Poly 1nbr':>10s} {'Poly TriP3':>10s}")
    print("  " + "-" * 74)
    for a, b, c in cases:
        v = a + b + c
        m = a * b + b * c + a * c
        log_aut = math.lgamma(aut_tripartite(a, b, c) + 1) if False else math.log(aut_tripartite(a, b, c))
        # Use best r
        best_line = []
        for r in (2, 3, 4):
            N_cyc = 2 * r * m + 1
            # Cyclic 1-nbr alternating (anchor A0=0): place a, b, c cyclically in blocks of 3
            e_prev = 0
            na = nb = nc = 0
            na += 1  # anchor A0=0
            log_c1 = 0.0
            for step in range(1, v):
                # choose part with smallest placed count (still remaining)
                opts = []
                if na < a: opts.append((na, "A", nb + nc))
                if nb < b: opts.append((nb, "B", na + nc))
                if nc < c: opts.append((nc, "C", na + nb))
                opts.sort(key=lambda x: (-x[2], x[0]))
                _, pt, deg = opts[0]
                choices = max(1, 2 * r * m - 2 * e_prev)
                log_c1 += math.log(choices)
                e_prev += deg
                if pt == "A": na += 1
                elif pt == "B": nb += 1
                else: nc += 1
            rat_c1 = log_ratio_from_logI(log_c1, log_aut, r, m, has_DN=True)

            # Cyclic Tri-Block N3: place min(a,b,c) triangles first (block 0 exact (N-1)(N-5)),
            # then remaining vertices by 1-nbr (Wait: for k=1..min(a,b,c)-1, use N3(N, 2*e_prev+1, 2*k))
            k_tri = min(a, b, c)
            log_c3 = math.log((N_cyc - 1) * (N_cyc - 5))
            na = nb = nc = 1
            e_prev = 3
            for j in range(1, k_tri):
                # B_j adjacent to A_{<j}, C_{<j}: size 2j; A_j adjacent to B_{<j}, C_{<j}: size 2j
                # Wait: N3 requires anchor a1=A_0, c1=C_0 in B_y, c1 in B_z, a1 not in B_z -> exact match!
                f0 = 2 * e_prev + 1
                n3 = N3_cyclic(N_cyc, f0, 2 * j)
                log_c3 += math.log(n3)
                na += 1; nb += 1; nc += 1
                e_prev = na * nb + nb * nc + na * nc
            # Remaining vertices with 1-nbr
            while na + nb + nc < v:
                opts = []
                if na < a: opts.append((na, "A", nb + nc))
                if nb < b: opts.append((nb, "B", na + nc))
                if nc < c: opts.append((nc, "C", na + nb))
                opts.sort(key=lambda x: (-x[2], x[0]))
                _, pt, deg = opts[0]
                log_c3 += math.log(max(1, 2 * r * m - 2 * e_prev))
                e_prev += deg
                if pt == "A": na += 1
                elif pt == "B": nb += 1
                else: nc += 1
            rat_c3 = log_ratio_from_logI(log_c3, log_aut, r, m, has_DN=True)

            # Polygon 1-factorization (only when M = r*m is odd!)
            rat_p1 = float("inf")
            rat_p3 = float("inf")
            if (r * m) % 2 == 1:
                M = r * m
                N_p = M + 1
                # Anchor A0 anywhere in N_p (factor N_p!), then place remaining with (M - e_prev)
                # Note: if inf is NOT used, A0 has M choices; if inf is used, v choices to put inf (or simply multiply by N_p and bound rest by M - e_prev!)
                # Wait: exact check — every vertex placed in Z_M avoids e_prev colors, and inf can be placed at ANY one of the v positions (or simply M+1 choices for each!). Even cleaner: split into
                #   (a) inf not in H: M * prod_{step=1}^{v-1} (M - e_prev)
                #   (b) inf in H (placed first at one of v vertices): M choices for its neighbor, then M - e_prev...
                # Total <= (M + v) * prod_{step=1}^{v-1} (M - e_prev) — wait: for inf as A0, A0 has 1 choice, then B0 has M choices, then rest <= M - e_prev!
                # Even tighter: exact sum over whether inf is used:
                #   no inf: M * prod_{step=1}^{v-1} (M - e_prev)
                #   inf in part X (size s_X): s_X * 1 * prod_{step=1}^{v-1} (M - e_prev)
                # Wait: c(inf, u) = 2u mod M still gives 1-factorization, so after placing inf, every subsequent vertex STILL avoids e_prev colors in Z_M!
                # Wait: if we place inf at A0, then B0 avoids 0 colors (M choices), A1 avoids 0? No, for c(inf, B0)=2*B0 to avoid F0, B0 avoids |F0| colors (M - f0 choices because gcd(2, M)=1!).
                # YES! Because M is odd, gcd(2, M) = 1, so inf behaves identically to Z_M vertices for 1-nbr!
                # Total choices for A0 in Z_M∪{inf} is (M+1), and for step>=1 is (M - e_prev) (or M+1-e_prev? No, once inf is placed, remaining vertices are in Z_M so <= M - e_prev; if inf not yet placed, at most (M - e_prev) + 1 choices, which is a tiny factor (1 + 1/(M-e_prev))!).
                # Exact safe upper bound: place A0 at inf (v/N_p) -> <= v * prod_{1..v-1}(M-e_prev), plus no-inf -> M * prod_{1..v-1}(M-e_prev) => (M + v) * prod_{1..v-1}(M-e_prev)!
                e_prev = 0
                na = nb = nc = 1
                # Wait: order A0, B0, C0, ...
                log_p1_tail = 0.0
                na = nb = nc = 0; na = 1; e_prev = 0
                for step in range(1, v):
                    opts = []
                    if na < a: opts.append((na, "A", nb + nc))
                    if nb < b: opts.append((nb, "B", na + nc))
                    if nc < c: opts.append((nc, "C", na + nb))
                    opts.sort(key=lambda x: (-x[2], x[0]))
                    _, pt, deg = opts[0]
                    log_p1_tail += math.log(max(1, M - e_prev))
                    e_prev += deg
                    if pt == "A": na += 1
                    elif pt == "B": nb += 1
                    else: nc += 1
                rat_p1 = log_ratio_from_logI(math.log(M + v) + log_p1_tail, log_aut, r, m, has_DN=False)

                # Polygon Tri-Block P3 (only for no-inf main term; inf term has factor v/M * (1-nbr tail))
                # No-inf: A0 in Z_M (M), B0 in Z_M\{A0} (M-1), C0 avoids A0,B0,A0+B0-A0=B0,A0+B0-B0=A0... wait:
                # c(A0,C0)=A0+C0 != A0+B0 => C0!=B0; c(B0,C0)=B0+C0 != A0+B0 => C0!=A0; c(A0,C0)!=c(B0,C0) always!
                # So block 0 has M*(M-1)*(M-2)!!
                log_p3_noinf = math.log(M * (M - 1) * (M - 2))
                na = nb = nc = 1; e_prev = 3
                for j in range(1, k_tri):
                    log_p3_noinf += math.log(P3_poly(M, e_prev, 2 * j))
                    na += 1; nb += 1; nc += 1
                    e_prev = na * nb + nb * nc + na * nc
                while na + nb + nc < v:
                    opts = []
                    if na < a: opts.append((na, "A", nb + nc))
                    if nb < b: opts.append((nb, "B", na + nc))
                    if nc < c: opts.append((nc, "C", na + nb))
                    opts.sort(key=lambda x: (-x[2], x[0]))
                    _, pt, deg = opts[0]
                    log_p3_noinf += math.log(max(1, M - e_prev))
                    e_prev += deg
                    if pt == "A": na += 1
                    elif pt == "B": nb += 1
                    else: nc += 1
                # Add tiny inf term: v * exp(log_p1_tail)
                mx = max(log_p3_noinf, math.log(v) + log_p1_tail)
                log_p3 = mx + math.log(math.exp(log_p3_noinf - mx) + math.exp(math.log(v) + log_p1_tail - mx))
                rat_p3 = log_ratio_from_logI(log_p3, log_aut, r, m, has_DN=False)

            def fmt(lr):
                if lr == float("inf"):
                    return "   (even)"
                if lr > 20:
                    return f"  e^{lr:5.1f}"
                val = math.exp(lr)
                mark = "*" if val < 1.0 else " "
                return f"{val:9.5f}{mark}"

            print(f"  K{a},{b},{c:<3d} {m:3d} {r:2d} | {fmt(rat_c1)} {fmt(rat_c3)} | {fmt(rat_p1)} {fmt(rat_p3)}")
    print()

    # Check Polygon K_{5,5,5} with ADDITIVE C-SET bound + CC-occupancy!
    print("  --- Polygon 1-Factorization Additive C-set & CC-Occupancy Probe for K_{5,5,5}, K_{4,5,5}, K_{3,5,5} ---")
    for a, b, c in [(3, 5, 5), (5, 5, 5), (4, 5, 5)]:
        m = a * b + b * c + a * c
        for r in (3, 5):
            M = r * m
            if M % 2 == 0:
                continue
            log_aut = math.log(aut_tripartite(a, b, c))
            # Fix A (a verts) and B (b verts) in Z_M: at most C(M, a) * C(M, b) * a! * b! (actually M^a * M^b, or 1-nbr for A,B!)
            # For fixed A, B: every c in C \ {inf} must avoid (A + B) - (A U B) AND C is an IS of size c in Cay(Z_M, D(A U B)\{0})!
            # Wait: what is |D(A U B) \ {0}|? Wait: for A U B, each edge in C is c(u, x) = u + x (NOT difference u - x!).
            # Two vertices x, y in C have color collision c(u, x) = c(v, y) <=> x - y = v - u ∈ D(A U B) \ {0}!
            # YES!! So C is an independent set of size c in Cay(Z_M, D(A U B) \ {0})!
            # Wait: even MORE — c(u, x) for u in A U B must avoid the existing colors A + B (size <= a*b)!
            # So C is an IS of size c inside the remaining vertices Z_M \ ((A+B) - (A U B))!
            # First test 1-nbr for A, B then C(M - |(A+B)-(AUB)|, c) * c! — just using Cauchy-Davenport |A+B| >= a+b-1 (worst case)
            # AND also |D(A U B) \ {0}| >= 2*(a+b-1) with CC-occupancy!
            log_AB = math.log(M)
            na, nb = 1, 0
            ep = 0
            for _ in range(1, a + b):
                if nb < b and (na >= a or nb < na):
                    log_AB += math.log(M - ep); ep += na; nb += 1
                else:
                    log_AB += math.log(M - ep); ep += nb; na += 1
            # Test simple additive bound on C (no inf; inf gives tiny c/M factor)
            # Worst-case |D(A U B) \ {0}| = 2(a+b-1) (AP), worst-case forbidden set for each x in C is
            # union_{u in A U B} ((A+B) - u), size >= |A+B| + |A+B| - 1? No, at least |(A+B) - A| >= |A+B| + a - 1!
            # Check exact worst-case: if A = {0..a-1}, B = {0..b-1}? Disjoint! So A = {0..a-1}, B = {a..a+b-1}:
            # A+B = {a..2a+b-2} (size a+b-1), (A+B) - (A U B) = {-(a-1)..2a+b-2} (size 3a+2b-2)!
            forb_CD = 3 * a + 2 * b - 2
            log_C_CD = math.log(desc_fact(M - forb_CD, c))
            # Compare with exact 1-nbr for C: prod_{j=0}^{c-1} (M - a*b - j*(a+b))
            # Actually for K_{5,5,5}, M=225, c=5: 1-nbr gives 200*190*180*170*160 vs CD!
            # Wait: what is the TRUE typical |(A+B)-(A U B)|? ~ a*b*(a+b)!
            rng = random.Random(42)
            samples = []
            for _ in range(200):
                AB = rng.sample(range(M), a + b)
                A_s = AB[:a]; B_s = AB[a:]
                AB_sum = {(x + y) % M for x in A_s for y in B_s}
                forb_set = {(s - u) % M for s in AB_sum for u in AB}
                samples.append(len(forb_set))
            avg_forb = sum(samples) / len(samples)
            log_C_typ = math.log(desc_fact(max(c, M - int(avg_forb)), c))
            # Also check CC-occ on ALL of Z_M for C!
            # Wait: for A U B (size a+b), N(x) is covered by (a+b) cliques of size (a+b-1), wait: NO,
            # x and y share a color iff x + u = y + v (u, v in A U B). Fixing u, y = x + u - v (v in A U B\{u}) is a clique of size a+b-1!
            s_vec = max_skew_tuple(2 * (a + b - 1), a + b, a + b - 1)
            log_IS_C, lam_C = opt_cc_occ_bound_log_IS(M, c, 2 * (a + b - 1), s_vec)
            rat_CD = log_ratio_from_logI(log_AB + log_C_CD, log_aut, r, m, has_DN=False)
            rat_typ = log_ratio_from_logI(log_AB + log_C_typ, log_aut, r, m, has_DN=False)
            # Note: C is unordered in I_fac if we multiply by c!
            rat_cc = log_ratio_from_logI(log_AB + log_IS_C + math.log(math.factorial(c)), log_aut, r, m, has_DN=False)
            print(f"    K{a},{b},{c} r={r} M={M:3d}: CD_forb={forb_CD:3d} -> {math.exp(rat_CD):.4f} | "
                  f"typ_forb={avg_forb:5.1f} -> {math.exp(rat_typ):.4f} | CC(C,AP) -> {math.exp(rat_cc):.4f}")
    print()


# ---------------------------------------------------------------------------
# Part 1B: Balanced Bicliques K_{a,a} (a=7,8,9,10) & Small Odd K_{5,b}
# ---------------------------------------------------------------------------

def log_binom_poly_Hstar_from_H(a: int, b: int, M: int, log_I_B_H: float) -> float:
    """For K_{a,b}/e in Polygon 1-Factorization (r=3, M=3ab), given an upper bound
    log_I_B_H on #{B subset Z_M of size b independent in G_A}, what is H* = K_{a,b}/e?
    In H* = K_{a,b}/e (v = a+b-1, m-1 edges, aut = (a-1)!(b-1)! [times 2 if a==b]):
      the merged vertex w = (u0, v0) acts as a single vertex adjacent to ALL other a-1 + b-1 vertices!
      Coloring the remaining (a-1) of A and (b-1) of B:
        fix A' (size a-1) and w (so |A| = a, with w in A!), then B' (size b-1) is an IS of size b-1
        in G_{A} (with A' ∪ {w} of size a), AND the merged edge w-a_i / w-b_j all use distinct colors!
      Wait: in K_{a,b}/e, the merged vertex w is adjacent to ALL of A' (a-1 edges) AND ALL of B' (b-1 edges)!
      So w's edges to A' are fixed colors {w + x : x in A'}, and each y in B' must avoid:
        - D(A') (already in G_{A'}),
        - D({w}) -> w + y distinct from ALL w + x (automatic since y != x),
        - w + y distinct from x + y (automatic since w != x),
        - w + y distinct from w + x' (automatic),
        - x + y distinct from w + x' <=> y != w + x' - x!
      In other words, B' is an IS of size b-1 in G_{A' ∪ {w}} (Wait: YES! Because w IS a vertex of A = A' ∪ {w}!)
      AND B' avoids {w + x' - x : x, x' in A'} — wait: we can bound B' simply as an IS of size b-1 in G_{A}!
      AND wait: w also avoids F0 - A', i.e. w + x distinct from x1 + x2? No, A' is an independent set, so NO internal edges in A'!
      The ONLY constraint on (A', w) = A (size a) is that for each x in A', w + x are all distinct (automatic!) —
      WAIT: that means H* = K_{a,b}/e has |Aut(H*)| = (a-1)!(b-1)! (x2 if a=b),
      and I_fac(H*, N) <= C(M, a) * a * (b-1)! * (a-1)! * i_{b-1}(G_A)!
      Wait: check factor on H*:
      In H*, choosing labeled (A' [a-1], w [1], B' [b-1]) gives C(M, a) * a! choices for (A', w)
      times (b-1)! * i_{b-1}(G_A) choices for B'!
      Divide by |Aut(H*)| = (a-1)!(b-1)! (x2 if a=b):
        gives a * C(M, a) * i_{b-1}(G_A) (or (a/2) * ... if a=b)!
      And H* has m* = ab - 1 edges!
      Wait: ratio(H*) / ratio(H) is approximately:
        (a * i_{b-1} / i_b) * (C(M, m) / (r * C(M, m-1))) = (a * i_{b-1} / i_b) * (M - m + 1) / (r * m)
        ≈ (a * i_{b-1} / i_b) * (r-1)/r!
      AND since in the optimal lambda*, i_b ~ I/lam^b and i_{b-1} ~ I/lam^{b-1}, we get i_{b-1}/i_b ~ lam!
    """
    return 0.0


def part1B_bicliques():
    print("=== [1B] Balanced Bicliques K_{a,a} (a=7,8,9,10) & Small Odd K_{5,b} ===")
    print("  --- Polygon 1-Factorization (r=3, M=3ab) with Exact Clique-Cover Occupancy (V_bad = EMPTY!) ---")
    print("  Note: H = K_{a,b}, H* = K_{a,b}/e; showing WORST-CASE d=2(a-1) (AP) & full d=a(a-1) (Sidon)!")
    print(f"  {'Graph':9s} {'m':>3s} {'M':>4s} {'d':>3s} | {'H ratio':>10s} {'H* ratio':>10s} {'SUM':>10s} {'lam_H':>7s}")
    print("  " + "-" * 72)

    test_cases = [
        (9, 9), (7, 7),
        (5, 11), (5, 15), (5, 21), (5, 25), (5, 31), (5, 35),
        (5, 41), (5, 45), (5, 51), (5, 55), (5, 61), (5, 65),
    ]
    r = 3
    for a, b in test_cases:
        m = a * b
        M = r * m
        assert M % 2 == 1
        # Wait: exact upper bound on I_fac(H) / |Aut(H)| including infty:
        #   No-infty: C(M, a) * max_A i_b(G_A)  (Wait: if a==b, divide by 2!)
        #   infty in A: C(M, a-1) * max_{A0} i_b(G_{A0}) (tiny factor a/M)
        #   infty in B: C(M, a) * max_A i_{b-1}(G_A) (tiny factor b/M)
        # Even simpler: check the dominant No-infty term first, plus exact (1 + a/M + b/M) bound if close!
        aut_sym = 2 if a == b else 1
        for d in sorted({2 * (a - 1), min(a * (a - 1), 2 * (a - 1) + 2)}):
            s_vec = max_skew_tuple(d, a, a - 1)
            log_ib, lam_h = opt_cc_occ_bound_log_IS(M, b, d, s_vec)
            # H term (no infty): C(M, a) * i_b(G_A) / aut_sym
            log_H = log_binom(M, a) + log_ib - math.log(aut_sym)
            rat_H = log_ratio_from_logI(log_H, 0.0, r, m, has_DN=False)
            # H* term (m-1 edges, aut=(a-1)!(b-1)!*aut_sym):
            #   fix A (a verts) -> a * C(M, a) * i_{b-1}(G_A) / aut_sym
            log_ibm1, _ = opt_cc_occ_bound_log_IS(M, b - 1, d, s_vec)
            log_Hstar = math.log(a) + log_binom(M, a) + log_ibm1 - math.log(aut_sym)
            # Wait: for H*, edge count is m-1 (not m!), so prob is r^(m-1) / C(M, m-1)
            # Wait: actually choosing r-partition of M=rm into m bins of size r:
            # prob that (m-1) distinct 1-factors land in distinct bins is r^(m-1) * m / C(M, m-1) = r^(m-1) * C(m, m-1) / C(M, m-1)!
            # Check: (rm-r)...(rm-(m-2)r) / ((rm-1)...(rm-(m-2))) = m * r^(m-1) / C(M, m-1)!
            rat_Hs = log_Hstar + (m - 1) * math.log(r) + math.log(m) - log_binom(M, m - 1)
            # Wait: add note that ratio for H* also has a multiplier if we didn't divide out symmetry of w!
            # No, let's check: aut(K_{a,b}/e) = (a-1)!(b-1)! (x2 if a=b).
            # WAIT! In K_{a,b}/e, the merged vertex w connects to BOTH A' and B', so NO symmetry between w and A'!
            # Hence choosing A (size a) and designating which 1 of the a vertices is w gives a * C(M, a)!
            # WAIT: could a=b have symmetry between A' and B'? Yes, factor 2.
            # AND remember: B' (size b-1) must ALSO avoid the m-1 edges? No, all constraints are in G_A plus w ∈ A!
            val_H = math.exp(min(rat_H, 50))
            val_Hs = math.exp(min(rat_Hs, 50))
            s_val = val_H + val_Hs
            mark = "*" if s_val < 1.0 else " "
            lbl = f"K{a},{b}"
            print(f"  {lbl:9s} {m:3d} {M:4d} {d:3d} | {val_H:10.5f} {val_Hs:10.5f} {s_val:10.5f}{mark} {lam_h:7.4f}")

    # Check K_{a,a} EVEN (a=8, 10) on Cyclic Z_{2rm+1} with N2 and N3!
    print("\n  --- Cyclic Z_{2rm+1} (r=3) for K_{10,10}, K_{8,8}, K_{12,12} with N2 & N3 ---")
    for a in (8, 10, 12):
        m = a * a
        for r in (3, 4):
            N = 2 * r * m + 1
            # For H = K_{a,a}: quotient is H = K_{a,a} (aut = 2*(a!)^2) and H* = K_{a,a}/e (aut = 2*((a-1)!)^2, m* = m-1)
            # In Cyclic Z_N, anchor A0=0, place remaining (a-1) of A (wait: |A|=a, |B|=a, NO edges inside A!).
            # Use alternating order: A0=0, B0 (N-1), then for j=1..a-1: pair (A_j, B_j) using N2_cyclic(N, f0, d=j)!
            # Check: B_j is adjacent to A_0..A_{j-1} (size j), and A_j is adjacent to B_0..B_{j-1} (size j) AND B_j!
            # Wait: in N2_cyclic, y = B_j (adjacent to B_y = A_{<j}, |B_y|=j, anchor c1 = A_0 in B_y),
            # z = A_j (adjacent to y = B_j AND B_{<j}) — wait, N2 only checks z avoiding c1+F0, y+F0, {c1+b-y}, {2y-b},
            # so for A_j adjacent to B_{<j} (NOT A_{<j}), we need c1 = B_0 in B_y (NO! A_j ~ B_0, B_j !~ B_0!).
            # Better: pair (B_j, A_j) with c1 = B_0! Wait: in K_{a,a}, every edge goes between A and B.
            # So for ANY A_j in A, B_j in B:
            #   Pick y = A_j (adjacent to B_{<j}, size j), z = B_j (adjacent to A_{<j}, size j, AND y = A_j!).
            #   Wait: z avoids b+F0 for b in A_{<j} (NOT B_{<j}) -> S1 = c1+F0 for c1 in A_{<j}, S2 = y+F0,
            #   S3(y) = {c1 + b - y : b in B_{<j}}, S4(y) = {2y - b : b in B_{<j}}.
            #   Notice c1 in A_{<j} is NOT in B_y = B_{<j}, so anchor_in_By = False!
            #   EXACTLY matching N2_bound_H in verify_theory_of_811_exact.py!
            log_H = math.log(N - 1)  # B0 after A0=0
            e_prev = 1
            for j in range(1, a):
                f0 = 2 * e_prev + 1
                n2 = N2_cyclic(N, f0, j, anchor_in_By=False)
                log_H += math.log(n2)
                e_prev = (j + 1) * (j + 1)
            log_aut_H = math.log(2) + 2 * math.lgamma(a + 1)
            rat_H = log_ratio_from_logI(log_H, log_aut_H, r, m, has_DN=True)

            # For H* = K_{a,a}/e (v=2a-1, m-1 edges, aut = 2*((a-1)!)^2):
            # Place merged vertex w=0, then A1 (N-1), B1 (N-5), then pairs (A_j, B_j) for j=2..a-1!
            # In H*, w ~ ALL A' and ALL B', so w IS in B_y AND w IS in B_z! anchor_in_By = True!
            log_Hs = math.log((N - 1) * (N - 5))
            e_prev = 3  # w-A1, w-B1, A1-B1
            for j in range(2, a):
                f0 = 2 * e_prev + 1
                n2 = N2_cyclic(N, f0, j, anchor_in_By=True)
                log_Hs += math.log(n2)
                e_prev = (j + 1) * (j + 1) - 1
            log_aut_Hs = math.log(2) + 2 * math.lgamma(a)
            rat_Hs = log_Hs - log_aut_Hs - math.log(2) + (m - 1) * math.log(r) + math.log(m) - log_binom(r * m, m - 1)

            # Also check CC-Occupancy for K_{10,10} and K_{8,8} on Cyclic Z_N!
            # Wait: for fixed A (|A|=a, at most C(N, a) / 2 choices up to reflection? Wait: D_N gives N*C(N-1,a-1)/... = C(N,a)/(2N)!),
            # actually I_0(H) <= (a!) * C(N-1, a-1) * (a!) * max_A i_a(G_A)!
            # So I_0(H) / (2 * 2 * (a!)^2) <= C(N-1, a-1) * i_a(G_A) / 4!
            # In cyclic Z_N, N(x) in G_A is covered by a cliques of size 2a-1 (with V_bad <= 2a^2)!
            d_cyc = 2 * (a - 1) + (2 * a - 1)  # AP: |D(A)\{0}|=2(a-1), |S(A)|=2a-1
            s_vec_cyc = max_skew_tuple(d_cyc, a, 2 * a - 1)
            # No V_bad exact skip needed? Wait: V_bad has size <= a + a^2 + a^2 = 2a^2 + a, so (1+lam)^{V_bad}
            log_ia, lam_c = opt_cc_occ_bound_log_IS(N, a, d_cyc, s_vec_cyc)
            vbad = 2 * a * a + a
            log_H_cc = log_binom(N - 1, a - 1) + log_ia + vbad * math.log1p(lam_c) - math.log(2)
            rat_H_cc = log_ratio_from_logI(log_H_cc, 0.0, r, m, has_DN=True)

            # For H* with CC-Occ: fix w=0, A' (a-1 verts) -> C(N-1, a-1), then B' is IS of size a-1 in G_A (factor a/2 -> C(N-1,a-1)*a/2)
            # Wait: I_0(H*) / (2*(a-1)!^2) where w=0 is anchored -> (N-1 choose a-1) * i_{a-1}(G_A)!
            # (Plus w != 0 gives same by translation!) Wait: check symmetry: aut(H*) = 2*((a-1)!)^2.
            # Anchor w=0: labeled (A', B') has (a-1)! C(N-1,a-1) * (a-1)! i_{a-1}(G_A) choices!
            # Divide by 2*aut(H*) = 4*(a-1)!^2 -> C(N-1,a-1) * i_{a-1}(G_A) / 4? Wait: can we anchor w=0 AND divide by 2*(a-1)!^2?
            # Yes! Because D_N is free on H*, and every unlabeled copy of H* has a UNIQUE vertex w of degree 2a-2! So anchoring w=0 hits every unlabeled copy EXACTLY once!
            log_iam1, lam_cs = opt_cc_occ_bound_log_IS(N, a - 1, d_cyc, s_vec_cyc)
            log_Hs_cc = log_binom(N - 1, a - 1) + log_iam1 + vbad * math.log1p(lam_cs) - math.log(2)
            rat_Hs_cc = log_Hs_cc - math.log(2) + (m - 1) * math.log(r) + math.log(m) - log_binom(r * m, m - 1)

            vH = math.exp(min(rat_H, 50)); vHs = math.exp(min(rat_Hs, 50))
            vHc = math.exp(min(rat_H_cc, 50)); vHsc = math.exp(min(rat_Hs_cc, 50))
            print(f"  K{a},{a:<2d} r={r} N={N:4d} | N2: H={vH:8.4f} H*={vHs:8.4f} sum={vH+vHs:8.4f}{'*' if vH+vHs<1 else ' '} | "
                  f"CC: H={vHc:8.4f} H*={vHsc:8.4f} sum={vHc+vHsc:8.4f}{'*' if vHc+vHsc<1 else ' '}")
    print()


# ---------------------------------------------------------------------------
# Part 1C: Sharp Strict-Dirac (v < 34) & Dirac-Boundary Prism K_a □ K_2 (v < 106)
# ---------------------------------------------------------------------------

def part1C_dirac_and_prism():
    print("=== [1C] Open Problem 3: Strict-Dirac (v < 34) & Prism K_a □ K_2 (v < 106) ===")
    print("  --- Strict Dirac (delta > v/2, |Aut|=1, e_min = v*(floor(v/2)+1)/2) ---")
    for v in range(18, 36, 2):
        delta = v // 2 + 1
        m = (v * delta + 1) // 2
        # Greedy ordering maximizing e_prev at each step for worst-case graph with min degree delta:
        # At step i (0-indexed), v_i has >= max(1, delta - (v - 1 - i)) neighbors in {v_0..v_{i-1}}!
        # Wait: for i=0..v-1, start at v_0=0, e_prev=0; for i=1..v-1, deg_back >= max(1, i - (v - 1 - delta))!
        # Actually check sum of deg_back for worst-case: sum_{i=1}^{v-1} deg_back(i) = m_used.
        # In the ratio, we want MAX prod_{i=1}^{v-1} (2rm - 2*e_prev(i)), so we want MIN e_prev(i)!
        # Lower bound on cumulative edges on any subset S of size s:
        #   Wait: each vertex in S has >= delta neighbors in total, and at most v - s outside S,
        #   so each vertex in S has >= max(0, delta - (v - s)) neighbors inside S!
        #   Therefore e(S) >= ceil(s * max(0, delta - (v - s)) / 2)!
        #   AND for connected H, e(S) >= s - 1 (spanning tree order)!
        for r in (4, 5, 6):
            N = 2 * r * m + 1
            log_I0 = 0.0
            for i in range(1, v):
                e_lb = max(i - 1, (i * max(0, delta - (v - i)) + 1) // 2)
                log_I0 += math.log(2 * r * m - 2 * e_lb)
            rat = log_ratio_from_logI(log_I0, 0.0, r, m, has_DN=True)
            if rat < 2.0 or (v in (24, 26, 28, 30, 32, 34) and r == 5):
                print(f"    v={v:2d} delta={delta:2d} m={m:3d} r={r} N={N:4d}: ratio = {math.exp(rat):.6f}{'*' if rat<0 else ' '}")

    print("\n  --- Dirac-Boundary Prism K_a □ K_2 (v=2a, m=a^2, bottleneck quotient K_{a+1}) ---")
    print(f"  {'a':>3s} {'v=2a':>4s} {'m=a^2':>5s} {'r':>2s} {'N':>5s} | {'K_{a+1} 1nbr':>12s} {'K_{a+1} TriN3':>13s} {'Prism 1nbr':>11s}")
    print("  " + "-" * 72)
    for a in (20, 24, 26, 28, 30, 32, 35, 38, 40, 42, 45, 48, 50, 52, 53):
        m = a * a
        # Best r for K_{a+1} at m = a^2 (remember K_{a+1} has v=a+1, e=a(a+1)/2 < m!)
        best_r = None
        best_lr = 1e9
        best_row = None
        for r in (4, 5, 6, 7, 8, 9, 10):
            N = 2 * r * m + 1
            k = a + 1
            ek = k * (k - 1) // 2
            # 1-nbr for K_{a+1} (m_H = ek < m):
            # prob = r^ek * C(m, ek) / C(rm, ek)
            log_aut_k = math.lgamma(k + 1)
            log_k1 = 0.0
            for j in range(1, k):
                e_prev = j * (j - 1) // 2
                log_k1 += math.log(2 * r * m - 2 * e_prev)
            lr_k1 = log_k1 - log_aut_k - math.log(2) + ek * math.log(r) + log_binom(m, ek) - log_binom(r * m, ek)

            # Tri-block N3 for K_{a+1}!
            k_tri = k // 3
            log_k3 = math.log((N - 1) * (N - 5))
            placed = 3
            e_prev = 3
            for t in range(1, k_tri):
                f0 = 2 * e_prev + 1
                # In K_{a+1}, y adjacent to ALL placed (d = placed), z adjacent to ALL placed (d = placed) and y!
                # Check N3 anchor requirements: a1, c1 in B_y, c1 in B_z, a1 not in B_z?
                # Wait: in K_{a+1}, z IS adjacent to a1! So in N3 we just replace B_z by B_z \ {a1} (size placed - 1),
                # and notice z ALSO avoids a1 + F0! So safe upper bound uses d = placed - 1 (since B_z' = B_z \ {a1} has size placed - 1, and B_y' = B_y has size placed >= placed - 1)!
                n3 = N3_cyclic(N, f0, placed - 1)
                log_k3 += math.log(n3)
                placed += 3
                e_prev = placed * (placed - 1) // 2
            while placed < k:
                log_k3 += math.log(2 * r * m - 2 * e_prev)
                placed += 1
                e_prev = placed * (placed - 1) // 2
            lr_k3 = log_k3 - log_aut_k - math.log(2) + ek * math.log(r) + log_binom(m, ek) - log_binom(r * m, ek)

            # Also check 1-nbr for Prism K_a □ K_2 itself (aut = 2 * a!)
            log_aut_p = math.log(2) + math.lgamma(a + 1)
            log_p1 = 0.0
            ep = 0
            # Place K_a first, then matching copies!
            for j in range(1, a):
                log_p1 += math.log(2 * r * m - 2 * ep)
                ep += j
            for j in range(a):
                log_p1 += math.log(2 * r * m - 2 * ep)
                ep += j + 1
            lr_p1 = log_ratio_from_logI(log_p1, log_aut_p, r, m, has_DN=True)

            if min(lr_k1, lr_k3) < best_lr:
                best_lr = min(lr_k1, lr_k3)
                best_r = r
                best_row = (a, 2 * a, m, r, N, lr_k1, lr_k3, lr_p1)
        a_, v_, m_, r_, N_, lr1, lr3, lrp = best_row
        def f12(lr):
            if lr > 20: return f"e^{lr:8.1f}"
            x = math.exp(lr)
            return f"{x:11.6f}{'*' if x < 1 else ' '}"
        print(f"  {a_:3d} {v_:4d} {m_:5d} {r_:2d} {N_:5d} | {f12(lr1)} {f12(lr3)} {f12(lrp)}")


if __name__ == "__main__":
    audit_polygon_bonferroni()
    part1A_tripartite()
    part1B_bicliques()
    part1C_dirac_and_prism()
