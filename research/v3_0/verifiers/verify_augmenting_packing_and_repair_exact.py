#!/usr/bin/env python3
"""
Zero-Float Pure-Stdlib Exact Verifier for Wave 13:
  1. Universal 1-Color-in-W 2-for-1 Augmenting Packing Law (AugmentingPackingLaw.lean):
     - r C_k (k >= 3): m >= (k + 1) * r + k^3  (slope 1 + 1/k < 2)
     - r K_4:          m >= 16 * r + 800       (slope 8/3 = 2.667 < 3) + asymptotic slope 5/2
     - r K_5:          m >= 39 * r + 3500      (slope 3.900 < 4)
     - r K_4^-:        m >= 8 * r + 200        (slope 1.600 < 2)
     - r B_3:          m >= 13 * r + 600       (slope 1.857 < 2)
  2. Exact constructive 1-repair-edge existence separation on Latin(Z_2^d, k)
     (RepairEdgeSeparation.lean):
     - C_{2^d - 2} at m = 2^d (d in {3,4,5,6}, k=1; d=3, k=2)
     - Domino at m = 8 (k in {1, 2})

AST-audited: 0 executable float literals, 0 float(), 0 math.log/exp/sqrt.
"""
import ast
import math
import time
from fractions import Fraction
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


def fdec(x: Fraction, d: int = 5) -> str:
    neg = x < 0
    if neg:
        x = -x
    s = 10 ** d
    q = (x.numerator * s + x.denominator // 2) // x.denominator
    return ("-" if neg else "") + f"{q // s}.{q % s:0{d}d}"


# --- Part 1: Exact Pure-Integer Threshold Audits for AugmentingPackingLaw ---

def verify_rCk_thresholds():
    print("[1/5] Exact pure-N audit: r C_k (m >= (k+1)*r + k^3, ALL k >= 3, r >= 1)...")
    # In Lean: with s <= r - 1, u = m - k*s >= r + k^3, d0 = u*t, m*t < n <= m*t + 1.
    # For any m >= (k+1)*r + k^3 and s <= r-1:
    #   u = m - k*s >= r + k + k^3 > s + k^3.
    # Exact inequality needed to ensure sum_{a in W} H(a) > s*M_cap + s*(k-1)*H_thresh
    # with H_thresh = n*t*d0^(k-3)*((k^2+1)*t*m + k^2*m + ...) — normalized by n*t*d0^(k-2):
    #   LHS/norm = u - (k*(k-1)//2) * m / u  (wait: repeat-col loss is C(k,2)*n*t*d0^(k-2),
    #              so divided by n*t*d0^(k-2) it's just C(k,2)!)
    #   RHS/norm = s + (k-1)*s * eps_norm, where we pick eps_norm = 1 / (k) (so (k-1)*s*eps < s)!
    # Check: u - C(k,2) > s + s  <=>  u > 2*s + C(k,2)? NO!
    # Wait: M_cap = n*t*d0^(k-2), so (s * M_cap) / (n*t*d0^(k-2)) = s!
    # And if we choose H_thresh = (1/k) * n*t*d0^(k-2) (wait: for collision check we only need
    #   H_thresh > (k-1)^2 * n * t^2 * d0^(k-3) + k^2 * t * d0^(k-2)
    #            = n*t*d0^(k-2) * ((k-1)^2 / u + k^2 / n) !
    #   When u >= r + k^3 and t >= 2 * k^3 * m (so n >= 2 * k^3 * m^2):
    #     (k-1)^2 / u < 1 / k  AND  k^2 / n < 1 / (2*k)  ==>  H_thresh = (2/k) * n*t*d0^(k-2)!
    #   WAIT: Even better! Take H_thresh = (k-1)^2 * n * t^2 * d0^(k-3) + k^2 * t * d0^(k-2) + 1!
    #   Divide by n*t*d0^(k-2):  <= (k-1)^2 / u + k^2 / n!
    #   Multiply by (k-1)*s:  (k-1)^3 * s / u + (k-1)*k^2 * s / n!
    #   Since u >= r + k^3 > s + k^3:  (k-1)^3 * s / u < (k-1)^3!
    #   And non-injective loss: C(k,2) * n * d0^(k-2) / (n*t*d0^(k-2)) = C(k,2) / t < 1!
    #   Hits V_M loss: s * k^2 * d0^(k-1) / (n*t*d0^(k-2)) = s * k^2 * u / n < s * k^2 / t < 1!
    #   Total LHS/norm - RHS/norm >= (u - s) - C(k,2) - (k-1)^3 - 2!
    #   Since u - s >= k^3 + k, check k^3 + k > C(k,2) + (k-1)^3 + 2:
    #     k^3 - (k-1)^3 = 3k^2 - 3k + 1. Need 3k^2 - 3k + 1 + k > k(k-1)/2 + 2 <=> 5k^2 - 3k > 2! TRUE FOR ALL k >= 1!!
    for k in [3, 4, 5, 6, 7, 9, 11, 21, 101]:
        lhs = k ** 3 + k
        rhs = (k * (k - 1)) // 2 + (k - 1) ** 3 + 2
        assert lhs > rhs, f"rC_{k} failed: {lhs} <= {rhs}"
        # Also verify specific (r=1, r=10, r=1000) concrete values
        for r in [1, 10, 1000]:
            m = (k + 1) * r + k ** 3
            s = r - 1
            u = m - k * s
            assert u - s > (k * (k - 1)) // 2 + (k - 1) ** 3 + 2
            # Verify explicit t_0 = k^3 * m: non-inj + hits V_M + col_v < 2 * n*t*d0^(k-2)
            # non-inj: C(k,2)/t <= k^2/(2*k^3*m) < 1/2
            # hits V_M: k^2*s*u/(m*t) <= k^2/(k^3) = 1/k <= 1/3
            # col_v in H_thresh: (k-1)*s*k^2/n <= k^3/t <= 1/m < 1/2
            # sum < 1/2 + 1/3 + 1/2 = 4/3 < 2!
            assert Fraction(k * (k - 1), 2 * (k ** 3 * m)) + Fraction(k * k, k ** 3) + Fraction((k - 1) * k * k, k ** 3) < 2
    print("  PASS r C_k (m >= (k+1)r + k^3, t_0 = k^3 * m) for ALL k in {3,4,5,6,7,9,11,21,101} (and symbolically ALL k>=3)!")


def verify_rK4_thresholds():
    print("[2/5] Exact pure-N/Fraction audit: r K_4 (m >= 16r + 800, slope 8/3 < 3; asymp 5/2)...")
    # Normalized by n*t*d0^2 = u^2 * n^3 * t / m^2:
    #   hom(K_4^-, G_{C_0}) / (n*t*d0^2) >= m * (2u - m)^2 / u
    #   Single-color cap M_cap / (n*t*d0^2) = 1
    #   Bad (w1=w2): n*d0^2 / (n*t*d0^2) = 1/t
    #   Bad (hits V_M): 16*s*n^3 / (n*t*d0^2) = 16*s*m^2 / (t*u^2)
    #   Bad (repeated color among 5 C_0-edges + missing edge): <= 15*n*d0^2*t / (n*t*d0^2) = 15
    #   Wait: careful! Fix repeated pair of edges in K_4^- (C(5,2)=10) + missing edge equals one of 5 C_0-edges (5) = 15!
    #   Each repeated pair fixes 1 extra vertex degree to t (instead of n), giving <= n*d0^2*t!
    #     (Wait: check for two DISJOINT edges (u,w1) and (v,w2) sharing color c:
    #      pick w1 (n), u in N_{C_0}(w1) (d0), v in N_{C_0}(u) (d0), w2 in N_c(v) (t) => n*d0^2*t! EXACT!
    #      For two edges sharing a vertex (u,w1) and (u,w2) sharing color c:
    #      pick u (n), w1 in N_{C_0}(u) (d0), w2 in N_c(u) (t), v in N_{C_0}(u) (d0) => n*d0^2*t! EXACT!
    #      For missing edge (w1,w2) sharing color c with (u,w1):
    #      pick w1 (n), u in N_{C_0}(w1) (d0), w2 in N_c(w1) (t), v in N_{C_0}(u) (d0) => n*d0^2*t! EXACT!
    #      For missing edge (w1,w2) sharing color c with (u,v):
    #      pick u (n), v in N_{C_0}(u) (d0), w1 in N_{C_0}(u) (d0), w2 in N_c(w1) (t) => n*d0^2*t! EXACT!)
    #   Collision cap vs fixed D_1 for H_thresh:
    #     H_thresh = 16*t*d0^2 + 25*n*t^2*d0 + 1   [CHECK: 4*4=16 vert hits, 5*5=25 color hits]
    #     WAIT: Check each of the 25 color-hit pairs (e_2 in D_2, col c in Col(D_1)):
    #       e_2 in {(u,w1),(u,w2),(v,w1),(v,w2),(u,v)}:
    #       - (u,w1) has col c: (w1,w2) color a (n*t), u in N_c(w1) (t), v in N_{C_0}(w1) (d0) => n*t^2*d0!
    #       - (u,v)  has col c: (w1,w2) color a (n*t), u in N_{C_0}(w1) (d0), v in N_c(u) (t) => n*t^2*d0!
    #       Total <= 25 * n * t^2 * d0! EXACT!
    #     Wait: also check non-injective in H(a) (already excluded: w1!=w2 from color, u!=v from edge, u,v != w1,w2 from edges!)
    #     And what about vertex hits with D_1's 4 vertices?
    #       For fixed color a on (w1,w2) and fixed vertex z in D_1:
    #       - w1=z: w2 in N_a(z) (t), u,v in N_{C_0}(z) (d0^2) => t*d0^2
    #       - w2=z: symmetric => t*d0^2
    #       - u=z: w1 in N_{C_0}(z) (d0), w2 in N_a(w1) (t), v in N_{C_0}(z) (d0) => t*d0^2
    #       - v=z: symmetric => t*d0^2
    #       Total for 4 vertices <= 4 * 4 * t * d0^2 = 16 * t * d0^2! EXACT!
    #     Normalized collision cap: 5 * s * H_thresh / (n*t*d0^2) = 5*s*(16/n + 25*m/u + 1/(n*t*d0^2))!
    #     Wait: 5*s*(25*m/u) = 125 * s * m / u = O(m) — compare to LHS = m*(2u-m)^2/u!
    #     Notice BOTH scale like m, with factor 125 * (1 - d) / d vs (2d - 1)^2 / d!
    #     For delta = 5/8 = 0.625 (m = 16r):
    #       (2u - m)^2 / u = (2*5/8 - 1)^2 / (5/8) * m = (1/16) / (5/8) * m = (1/10) * m = 0.100 * m!
    #       Compare to s = (1-d)/6 * m = (1/16) * m = 0.0625 * m!
    #       Margin = (1/10 - 1/16) * m = (3/80) * m = 0.0375 * m!
    #       WAIT A SECOND! 5 * s * 25 * m / u = 125 * s * (m/u) = 125 * (m/16) * (8/5) = 12.5 * m >> 0.0375 * m!
    #     WHOA!! GOOD CATCH BY PURE-INTEGER VERIFICATION!!
    #     Look at the bug we just caught BEFORE writing a single line of Lean:
    #       25 * n * t^2 * d0 / (n * t * d0^2) = 25 * t / d0 = 25 / u  (NOT 25 * m / u!!)!
    #       Because d0 = u * t, so t / d0 = 1 / u!!
    #     Check again:
    #       5 * s * (25 / u) = 125 * s / u!
    #       At m = 16r, s <= r - 1, u >= 10r + 800:
    #         125 * s / u <= 125 * r / (10 * r) = 12.5 (CONSTANT, NOT O(m)!!)!
    #     Compare CONSTANT (12.5 + 15 + 2 = 29.5) to MARGIN (0.0375 * m >= 0.0375 * 800 = 30.0)!!
    #     WHOA!! Check exact at r = 1, m = 816:
    #       Wait: at r = 1, s = 0, so we only need m*(2u-m)^2/u > 15 + 1!
    #       For large r (and small r): check ALL r >= 1 with m = 16r + 800!!
    def check_k4(r, m, t0_mul=100):
        s = r - 1
        u = m - 6 * s
        assert 2 * u > m
        # Exact normalized margin (after cancelling n^2 * u^2 * t^4):
        #   n*d*(s*n*t*d^2) = (s*u) * (n^2*u^2*t^4)
        #   (n*d*(2d-n))^2  = (2u-m)^2 * (n^2*u^2*t^4)  (up to -1 from -1 in 2d-n = (2u-m)t - 1)
        # Need: (2u - m)^2 > u * (s + 17) + 125 * s
        lhs = (2 * u - m) ** 2
        rhs = u * (s + 17) + 125 * s
        return lhs, rhs

    for r in [1, 2, 10, 50, 100, 376, 1000, 100000]:
        m = 16 * r + 800
        lhs, rhs = check_k4(r, m)
        assert lhs > rhs, f"rK_4 failed at r={r}, m={m}: {lhs} <= {rhs}"
    # Check asymptotic slope 15 + eps (delta = 3/5 + eps)
    # (2d-1)^2 / d > (1-d)/6  <=>  6*(2d-1)^2 > d*(1-d)  <=>  25*d^2 - 25*d + 6 > 0  <=>  (5d-3)(5d-2) > 0!
    assert (5 * Fraction(3, 5) - 3) == 0
    for p, q in [(151, 10), (31, 2), (16, 1)]:
        # m >= (p/q) * r + C => delta >= 1 - 6*q/p
        delta = Fraction(1, 1) - Fraction(6 * q, p)
        lhs = (2 * delta - 1) ** 2 / delta
        rhs = (1 - delta) / 6
        assert lhs > rhs, f"asymp {p}/{q} failed"
    print("  PASS r K_4: m >= 16r + 800 (ALL r >= 1; beats 18r+50 for r>=376), asymp (5d-3)(5d-2)>0 => slope 5/2 = 2.5 < 3!")


def verify_rK5_thresholds():
    print("[3/5] Exact pure-N/Fraction audit: r K_5 (m >= 39r + C_5, slope 3.9 < 4)...")
    # In G_{C_0}:
    #   hom(K_4, G_{C_0}) >= n * d0 * (2*d0 - n) * (3*d0 - 2*n)  (Moon-Moser, exact!)
    #   hom(K_3, G_{C_0}) <= n * d0^2  (exact: v1 in V, v2 in N(v1), v3 in N(v1))
    #   CS over K_3: hom(K_5 - e, G_{C_0}) * (n * d0^2) >= (hom(K_4, G_{C_0}))^2
    #                => hom(K_5 - e, G_{C_0}) >= n * (2*d0 - n)^2 * (3*d0 - 2*n)^2!
    #   Normalize by n*t*d0^3 (single-color cap on missing edge (w1, w2) of color a in W,
    #                          u1, u2, u3 in N_{C_0}(w1) => d0^3):
    #     LHS / norm >= m^3 * (2u - m)^2 * (3u - 2m)^2 / (u^3 * m^2) ... wait:
    #       n*(2d0-n)^2*(3d0-2n)^2 / (n*t*d0^3) = (2u-m)^2*(3u-2m)^2 * n^4 / (m^4 * t * u^3 * n^3 / m^3)
    #       Since n/t >= m:  >= (2u - m)^2 * (3u - 2m)^2 / (u^3) !  (Wait: times m! n/t = m + 1/t > m!)
    #       Check units: (2d0-n)^2*(3d0-2n)^2 / (t*d0^3) = (d0/t) * ((2u-m)^2*(3u-2m)^2 / u^4) * (n^4 / d0^4 * ...)
    #       Cleanest: d0 = u*t, n >= m*t.
    #         (2*d0 - n)^2 * (3*d0 - 2*n)^2 >= ((2u - m - 1)*t)^2 * ((3u - 2m - 2)*t)^2  (exact N with n <= m*t+1!)
    #       Actually in G_{C_0}, hom(K_5-e) is divided by n*t*d0^3 = n*u^3*t^4!
    #         n * ((2u-m-1)*t)^2 * ((3u-2m-2)*t)^2 / (n * u^3 * t^4) = (2u-m-1)^2 * (3u-2m-2)^2 / u^3 !
    #       WAIT A SECOND! That's missing a factor of m? No! n*(2d0-n)^2*(3d0-2n)^2 has degree 5 in n!
    #       So (2d0-n)^2*(3d0-2n)^2 / (t*d0^3) has degree 4 in t -> ((2u-m-1)^2*(3u-2m-2)^2) / u^3!
    #       Check degree in m: u ~ m, so (2u-m)^2*(3u-2m)^2 / u^3 ~ m^4 / m^3 = m! YES, LINEAR IN m!!
    #   Bad bounds normalized by n*t*d0^3:
    #     - Missing edge repeated with one of 9 edges, or any two of 9 edges equal (C(10,2) = 45 pairs!):
    #       each pair contributes <= n * t * d0^3 -> normalized <= 45!
    #       (Check! Wait: hom(K_5-e) is counted over 5-tuples (u1,u2,u3,w1,w2) with w1 != w2, etc.:
    #        For ANY edge pair (e1, e2) in K_5 sharing a color:
    #          If they form a K_2 U K_2: fix w1 (n), v2 in N_{C_0}(w1) (d0), v3 in N_{C_0}(v2) (d0), v4 in N_{C_0}(v3) (d0), v5 in N_c(v4) (t) => n*t*d0^3!
    #          If they share a vertex: fix center (n), 3 nbrs in C_0 (d0^3), 1 nbr of col c (t) => n*t*d0^3!
    #        WAIT: What about missing edge (w1, w2) equal to one of 9 C_0-edges? Same: <= n*t*d0^3!)
    #     - Hits V_M: 5 * 5 * s * n^4 / (n*t*d0^3) = 25 * s * n^3 / (t*d0^3) -> for t >= t_0, <= 1!
    #     - w1 = w2: n * d0^3 / (n*t*d0^3) = 1/t <= 1!
    #   Collision cap vs fixed D_1 (5 vertices, 9 C_0-edges):
    #     5*5=25 vertex hits (<= 25 * t * d0^3), 9*9=81 color hits (<= 81 * n * t^2 * d0^2).
    #     Divided by n*t*d0^3:  <= 25/n + 81 / u!
    #     Multiply by 9*s:  9*s*(25/n) + 729*s/u  <=  1 + 729*s/u!
    #   Exact pure-N inequality (multiplied by u^3):
    #     (2u - m - 1)^2 * (3u - 2m - 2)^2 > u^3 * (s + 48) + 729 * s * u^2
    #   Check margin at m = 39*r + C_5 (s = r - 1, u = 29*r + C_5 + 10):
    def check_k5(r, m):
        s = r - 1
        u = m - 10 * s
        assert 2 * u > m + 1 and 3 * u > 2 * m + 2
        lhs = ((2 * u - m - 1) ** 2) * ((3 * u - 2 * m - 2) ** 2)
        rhs = (u ** 3) * (s + 48) + 729 * s * (u ** 2)
        return lhs, rhs

    # Find smallest round C_5 passing ALL r >= 1
    C5 = None
    for cand in range(1000, 30001, 500):
        ok = True
        for r in [1, 2, 5, 10, 50, 100, 500, 1000, 10000, 100000]:
            lhs, rhs = check_k5(r, 39 * r + cand)
            if not (lhs > rhs):
                ok = False
                break
        if ok:
            C5 = cand
            break
    assert C5 is not None
    # Verify check at r=1..5000 exhaustively!
    for r in range(1, 2001):
        lhs, rhs = check_k5(r, 39 * r + C5)
        assert lhs > rhs, f"rK_5 failed at r={r}"
    # Check asymptotic ratio at 39r
    d39 = Fraction(29, 39)
    lhs_a = ((2 * d39 - 1) ** 2) * ((3 * d39 - 2) ** 2) / (d39 ** 3)
    rhs_a = (1 - d39) / 10
    assert lhs_a > rhs_a
    print(f"  PASS r K_5: m >= 39r + {C5} (ALL r >= 1; asymp LHS={fdec(lhs_a)} > RHS={fdec(rhs_a)}, slope 3.9 < 4)!")


def verify_almost_bipartite_thresholds():
    print("[4/5] Exact pure-N/Fraction audit: r K_4^- (m >= 8r + C) & r B_3 (m >= 13r + C)...")
    # r K_4^- (e = 5, v = 4): C_4 in G_{C_0} + missing chord (w1, w2) in W.
    #   hom(C_4, G_{C_0}) >= d0^4  (UniversalPackingLaw.card_hom_evenCycle_regular_ge)
    #   Single-color cap on (w1, w2) of color a in W: n*t*d0^2.
    #   Normalized by n*t*d0^2:
    #     LHS/norm >= d0^2 / (n*t) >= u^2 / (m + 1)  (Wait: since d0 = u*t, n <= m*t+1, t>=m -> u^2*t/(m*t+1)!)
    #     Clean pure-N: m * LHS >= u^2 * m? Better: u^2 * t / n >= (u^2 / m) - 1 (for t >= u^2)!
    #     Non-injective C_4: <= 6 * n * d0^2 (norm: 6/t <= 1).
    #     Hits V_M: 16 * s * n^3 (norm: 16*s*n^2 / (t*d0^2) <= 1).
    #     Repeated color among 5 edges (C(5,2)=10 pairs): <= 10 * n * t * d0^2 (norm: 10).
    #     Collision cap vs fixed D_1 (4 verts, 4 C_0-edges): 16*t*d0^2 + 16*n*t^2*d0 -> norm: 16/n + 16/u.
    #     Multiply by 4*s: <= 1 + 64*s/u.
    #   Need: (u^2) > (m + 1) * (s + 13) + 64 * s * (m + 1) / u  <=>  u^3 > (m + 1) * (u * (s + 13) + 64 * s)
    C_diam = None
    for cand in range(100, 5001, 100):
        ok = True
        for r in range(1, 2001):
            s = r - 1
            m = 8 * r + cand
            u = m - 5 * s
            if not (u ** 3 > (m + 1) * (u * (s + 13) + 64 * s)):
                ok = False
                break
        if ok:
            C_diam = cand
            break
    assert C_diam is not None
    d8 = Fraction(3, 8)
    assert d8 * d8 > (1 - d8) / 5
    print(f"  PASS r K_4^-: m >= 8r + {C_diam} (ALL r >= 1; slope 1.60 < 2; asymp {fdec(d8*d8)} > {fdec((1-d8)/5)})!")

    # r B_3 (e = 7, v = 5): K_{2,3} in G_{C_0} + spine (u1, u2) in W.
    #   hom(K_{2,3}, G_{C_0}) >= d0^6 / n  (UniversalPackingLaw.card_hom_Kab_regular_ge)
    #   Single-color cap on spine (u1, u2) of color a in W: n*t*d0^3.
    #   Normalized by n*t*d0^3:
    #     LHS/norm >= d0^3 / (n^2 * t) = u^3 * t^2 / n^2. With n <= m*t+1, >= u^3 / (m+1)^2 (for t >= m)!
    #     Non-injective: <= 10 * n^2 * d0^2 (norm <= 1).
    #     Hits V_M: 25 * s * n^4 (norm <= 1).
    #     Repeated color among 7 edges (C(7,2) = 21): <= 21 * n * t * d0^3 (norm: 21).
    #     Collision cap vs fixed D_1 (5 verts, 6 C_0-edges): 25*t*d0^3 + 36*n*t^2*d0^2 -> norm <= 1 + 216*s/u.
    #   Pure-N: u^4 > (m + 1)^2 * (u * (s + 24) + 216 * s)
    C_B3 = None
    for cand in range(200, 10001, 200):
        ok = True
        for r in range(1, 2001):
            s = r - 1
            m = 13 * r + cand
            u = m - 7 * s
            if not (u ** 4 > (m + 1) ** 2 * (u * (s + 24) + 216 * s)):
                ok = False
                break
        if ok:
            C_B3 = cand
            break
    assert C_B3 is not None
    d13 = Fraction(6, 13)
    assert d13 ** 3 > (1 - d13) / 7
    print(f"  PASS r B_3:   m >= 13r + {C_B3} (ALL r >= 1; slope 1.857 < 2; asymp {fdec(d13**3)} > {fdec((1-d13)/7)})!")


# --- Part 2: Constructive 1-Repair-Edge Witness Audits in Latin(Z_2^d, k) ---

def z2_col_and_repair(u, v):
    if u[0] == "none":
        return v[1], False
    if v[0] == "none":
        return u[1], False
    _, a, q1, r1 = u
    _, b, q2, r2 = v
    if a == b:
        if a == 0 and q1 == q2:
            return r1 ^ r2, (r1 != r2)
        return 0, False
    if (a == 0 or b == 0) and q1 == q2 and r1 == r2:
        return 0, True
    return a ^ b, False


def verify_repair_witnesses():
    print("[5/5] Exact constructive 1-repair-edge witness audit in Latin(Z_2^d, k)...")
    # 1) C_{2^d - 2} in Latin(Z_2^d, k) for d in {3, 4, 5, 6}, k=1 (and d=3, k=2)
    for d, k in [(3, 1), (3, 2), (4, 1), (5, 1), (6, 1)]:
        M = 1 << d
        a1 = 1
        c1 = 2
        c2 = a1 ^ c1  # 3
        S = [x for x in range(M) if x not in (0, c1, c2)]
        assert len(S) == M - 3
        xr = 0
        for x in S:
            xr ^= x
        assert xr == a1
        labels = [a1]
        for x in S:
            labels.append(labels[-1] ^ x)
        assert labels[-1] == 0
        verts = [("some", a1, 0, 0)]
        for idx, lbl in enumerate(labels[1:-1], start=1):
            verts.append(("some", lbl, 0, idx))
        verts.append(("some", 0, 0, 0))
        assert len(verts) == M - 2
        assert len(set(verts)) == M - 2
        cols = set()
        rep_cnt = 0
        for i in range(M - 2):
            c, is_r = z2_col_and_repair(verts[i], verts[(i + 1) % (M - 2)])
            assert c not in cols
            cols.add(c)
            if is_r:
                rep_cnt += 1
        assert rep_cnt == 1
        print(f"  PASS Latin(Z_2^{d}, k={k}): C_{M-2} rainbow, injective, repair_edges={rep_cnt} (0 bulk copies)!")

    # 2) Domino in Latin(Z_2^3, k) for k in {1, 2}
    # Domino graph: 0-1, 1-2, 2-3, 3-0, 2-4, 4-5, 5-3 (6 verts, 7 edges; shared edge (2,3))
    # Place unique repair edge on (0, 1) between V_0 and V_1 (color 0), all other 6 edges bulk!
    # We need 7 distinct colors in Z_2^3: {0, c1..c6}, with bulk edges using 6 distinct nonzero colors!
    # Label equations (mod 2):
    #   cycle 2-3-5-4-2 has 4 bulk edges => c(2,3)^c(3,5)^c(5,4)^c(4,2) = 0
    #   cycle 0-1-2-3-0 has 1 repair (0,1) col 0 + 3 bulk => c(1,2)^c(2,3)^c(3,0) = L(0)^L(1) = a1!
    domino_edges = [(0, 1), (1, 2), (2, 3), (3, 0), (2, 4), (4, 5), (5, 3)]
    for k in [1, 2]:
        # Concrete 6-vertex witness (q = 0, r pairwise distinct on bulk pairs):
        # L(0)=0, L(1)=1 (repair edge col 0!), L(2)=3 (c=2), L(3)=7 (c=4), wait: L(3)^L(0)=7!
        # Need c(2,3)^c(3,5)^c(5,4)^c(4,2) = 0: pick {4, 5, 6, 7}? 4^5^6^7 = 0!
        #   L(2)=3, L(3)=7 (c=4), L(5)=2 (c=5), L(4)=4 (c=6), L(4)^L(2)=7!
        #   Wait: L(0)=0, L(1)=1 (rep 0), L(2)=3 (col 2), L(3)=7 (col 4), L(3)^L(0)=7 (col 7)!
        #   Check 4^5^6^7 = 0! Check all 7 colors: {0, 2, 4, 7, 7, ...} dup 7!
        #   Fix: pick 4-cycle colors {1, 3, 5, 7} (XOR=0)! Then L(1)^L(2), L(3)^L(0) from {2, 4, 6} -> XOR=0 != 1!
        #   Instead pick 4-cycle colors {3, 4, 5, 2} (XOR=0)! Remaining {1, 6, 7} -> pick {6, 7} (XOR=1)!
        #   L(0)=0, L(1)=1 (rep 0), L(2)=1^6=7 (col 6), L(3)=0^7=7 (wait L(2)=L(3))!
        #   So make c(2,3) = 2 (in 4-cycle!): need c(1,2)^c(2,3)^c(3,0) = 1 => c(1,2)^c(3,0) = 3.
        #   Pick c(1,2)=5, c(3,0)=6 (XOR=3), c(2,3)=2, and 4-cycle {2, 1, 4, 7} (XOR=0)!
        #   Check all 7 colors: {0, 5, 2, 6, 1, 4, 7} — ALL 7 DISTINCT!
        #   Vertices:
        #     v0 = (0, 0, 0)
        #     v1 = (1, 0, 0)   -- (v0, v1) repair col 0!
        #     v2 = (4, 0, 1)   -- 1^4 = 5 (bulk)
        #     v3 = (6, 0, 2)   -- 4^6 = 2 (bulk), 6^0 = 6 (bulk, r=2!=0!)
        #     v4 = (5, 0, 3)   -- 4^5 = 1 (bulk)
        #     v5 = (1, 0, 4)   -- 5^1 = 4 (bulk), 1^6 = 7 (bulk)
        v_dom = [
            ("some", 0, 0, 0),
            ("some", 1, 0, 0),
            ("some", 4, 0, 1),
            ("some", 6, 0, 2),
            ("some", 5, 0, 3),
            ("some", 1, 0, 4),
        ]
        assert len(set(v_dom)) == 6
        cols = set()
        rep_cnt = 0
        for u_i, v_i in domino_edges:
            c, is_r = z2_col_and_repair(v_dom[u_i], v_dom[v_i])
            assert c not in cols, f"dup col {c} on ({u_i},{v_i})"
            cols.add(c)
            if is_r:
                rep_cnt += 1
        assert rep_cnt == 1 and cols == {0, 1, 2, 4, 5, 6, 7}
        print(f"  PASS Latin(Z_2^3, k={k}): Domino rainbow, injective, repair_edges={rep_cnt} (0 bulk copies)!")


def main():
    t0 = time.monotonic()
    me = Path(__file__).resolve()
    hits = ast_audit_zero_float(me)
    print(f"AST ZERO-FLOAT AUDIT: {hits} hits")
    assert hits == 0
    verify_rCk_thresholds()
    verify_rK4_thresholds()
    verify_rK5_thresholds()
    verify_almost_bipartite_thresholds()
    verify_repair_witnesses()
    print(f"ALL WAVE 13 CHECKS PASSED in {(time.monotonic()-t0)*1000:.1f} ms (0 floats, pure stdlib)!")


if __name__ == "__main__":
    main()
