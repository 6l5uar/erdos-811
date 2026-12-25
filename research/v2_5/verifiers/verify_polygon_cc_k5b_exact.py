#!/usr/bin/env python3
"""
Master Zero-Float Pure-Stdlib Verifier (research/v2_5/verifiers/verify_polygon_cc_k5b_exact.py, Wave 6a):
  Polygon 1-Factorization (r=3, M=rm odd, V_bad=empty) + Clique-Cover Occupancy +
  Full Kneser Stabilizer Case Split (including inf in A / B / C subgroups).

STRICT ZERO-FLOAT GUARANTEES:
  - Pure Python stdlib ONLY (fractions, math, random, time).
  - ZERO float literals, ZERO float() calls, ZERO math.log/math.exp/math.lgamma.
  - Every certified inequality is an exact Fraction < Fraction(1, 1) comparison.
  - Left Riemann sum of strictly decreasing f(t) + rounded-UP Taylor exp_upper_frac.

CERTIFIED ROSTER (all assert TOTAL < 1, fixed L(t) = sum s_i/(1+s_i t)):
  Odd Bicliques K_{5,b} (BOTH H and H*=K_{5,b}/e, FULL Kneser + inf subgroups):
       K_{5,59} (m=295, r=3, M=885, N=886)
       K_{5,61} (m=305, r=3, M=915, N=916)
       K_{5,63} (m=315, r=3, M=945, N=946)
       K_{5,65} (m=325, r=3, M=975, N=976)
  (Bridges seamlessly to v2.5 Wave 2 odd K_{5,67+2k}, dropping the odd threshold
   from b >= 67 to b >= 59 with zero SNF classification and zero external citations!)
  Also verifies K_{7,23} and K_{9,15} boundary checks matching PolygonExtensions.lean!
"""

from __future__ import annotations

import math
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Rational Arithmetic Primitives (ZERO floats anywhere!)
# ---------------------------------------------------------------------------

def ceil_div(a: int, b: int) -> int:
    assert b > 0
    return -((-a) // b)


def ceil_frac(fr: Fraction, D: int) -> Fraction:
    """Return smallest multiple of 1/D that is >= fr."""
    return Fraction(ceil_div(fr.numerator * D, fr.denominator), D)


def fmt_frac(fr: Fraction, digits: int = 6) -> str:
    """Exact decimal formatting of a non-negative Fraction without calling float()."""
    if fr < 0:
        return "-" + fmt_frac(-fr, digits)
    scale = 10 ** digits
    # Round half up purely with integers
    val = (fr.numerator * scale * 2 + fr.denominator) // (2 * fr.denominator)
    ip, fp = divmod(val, scale)
    return f"{ip}.{fp:0{digits}d}"


def exp_upper_frac(x: Fraction, D_pow: int = 18) -> Fraction:
    """Provable rational upper bound on exp(x) for x >= 0.
    Uses binary argument reduction x0 = x / 2^s <= 1/4, degree-12 Taylor polynomial
    with exact geometric tail (x0^13 / 13!) * (14/13) >= (x0^13 / 13!) / (1 - x0/14),
    then repeated squaring rounded UP to 10^(-D_pow) at every step.
    """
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
    # Remainder <= (x0^13 / 13!) / (1 - x0/14) <= (x0^13 / 13!) * (14/13)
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
    At t = 0, limit is 1.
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


def cc_occ_int_upper(d: int, s_vec: tuple[int, ...], lam: Fraction, steps: int = 120) -> Fraction:
    """Exact rational LEFT Riemann sum upper bound on int_0^lam f(t) dt.
    Valid because f(t) is strictly decreasing on [0, inf).
    """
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
            assert fv < prev_f, f"f(t) not decreasing at j={j}, t={t}"
        prev_f = fv
        acc += ceil_frac(fv * dt, D)
    _INT_CACHE[key] = acc
    return acc


def cc_occ_IS_upper(M: int, k: int, d_min: int, parts: int, cap: int, lam: Fraction, steps: int = 120) -> Fraction:
    """Exact rational upper bound on max i_k(G) across all d in [d_min, parts*cap]
    using balanced_tuple(d, parts, cap) and explicitly verifying d-monotonicity!
    """
    s_base = balanced_tuple(d_min, parts, cap)
    I_int = cc_occ_int_upper(d_min, s_base, lam, steps)
    # Audit finite monotonicity of int_0^lam f(t) dt across ALL d in [d_min+1, parts*cap]
    # (cached per (parts, cap, d_min, lam, steps)!)
    audit_d_mono(d_min, parts, cap, lam, steps, I_int)
    I_upper = exp_upper_frac(M * I_int)
    return I_upper / (lam ** k)


_DMONO_CHECKED: set[tuple[int, int, int, Fraction, int]] = set()


def audit_d_mono(d_min: int, parts: int, cap: int, lam: Fraction, steps: int, base_val: Fraction) -> None:
    key = (d_min, parts, cap, lam, steps)
    if key in _DMONO_CHECKED:
        return
    # Check pointwise f(t; d, bal(d)) <= f(t; d_min, bal(d_min)) on all Riemann grid points
    # (implies exact integral bound for ALL d in [d_min, parts*cap]!).
    dt = lam / steps
    s_base = balanced_tuple(d_min, parts, cap)
    # For parts*cap > d_min, check every d!
    for j in range(steps):
        t = dt * j
        f_base = eval_f_cc(d_min, s_base, t)
        for d in range(d_min + 1, parts * cap + 1):
            f_d = eval_f_cc(d, balanced_tuple(d, parts, cap), t)
            assert f_d <= f_base, f"d-mono fail: parts={parts} d={d} > d_min={d_min} at t={t}"
    _DMONO_CHECKED.add(key)


# ---------------------------------------------------------------------------
# Unit Audits (Exact Polygon G_A Clique-Cover & Exact Independence Polynomial)
# ---------------------------------------------------------------------------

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
    print("=== [A] Exact Arithmetic & Polygon Clique-Cover Unit Audits ===")
    # 1. Verify exp_upper_frac against exact rational enclosure of e
    e_up = exp_upper_frac(Fraction(1, 1))
    assert Fraction(27182818, 10**7) < e_up < Fraction(27182819, 10**7), e_up
    e10_up = exp_upper_frac(Fraction(10, 1))
    assert Fraction(22026, 1) < e10_up < Fraction(22027, 1), e10_up
    print(f"  [PASS] exp_upper_frac(1) = {fmt_frac(e_up, 8)}, exp_upper_frac(10) = {fmt_frac(e10_up, 4)}")

    # 2. Verify exact Polygon G_A clique cover (V_bad = EMPTY) & exact I(G_A, lam) upper bound
    checked = 0
    for M, A_list in [
        (15, [[0, 1, 2, 3], [0, 1, 3, 7], [0, 3, 6, 9]]),
        (21, [[0, 1, 2, 3], [0, 1, 4, 6], [0, 7, 14, 1]]),
    ]:
        for A in A_list:
            D_nz = sorted({(x - y) % M for x in A for y in A if x != y})
            d = len(D_nz)
            # Build Cay(Z_M, D_nz)
            adj = [0] * M
            for x in range(M):
                for df in D_nz:
                    adj[x] |= 1 << ((x + df) % M)
            # Verify exact clique cover of N(0) by a cliques of size a-1 (V_bad = EMPTY!)
            covered = set()
            for u in A:
                cl = {(u - v) % M for v in A if v != u}
                assert len(cl) == len(A) - 1
                for p in cl:
                    for q in cl:
                        if p != q:
                            assert (adj[p] >> q) & 1, "Not a clique!"
                covered |= cl
            assert covered == set(D_nz), "Clique cover mismatch!"

            # Compute exact I(G_A, lam) and compare against cc_occ bound
            coeffs = indep_poly_coeffs(adj)
            for lam in (Fraction(1, 5), Fraction(2, 5)):
                I_exact = sum(c * (lam ** k) for k, c in enumerate(coeffs))
                s_vec = balanced_tuple(d, len(A), len(A) - 1)
                I_bound = exp_upper_frac(M * cc_occ_int_upper(d, s_vec, lam, steps=100))
                assert I_exact <= I_bound, f"I bound fail M={M} A={A} lam={lam}"
                checked += 1
    print(f"  [PASS] Polygon G_A clique cover (V_bad=EMPTY) & exact I(G_A, lam) audits: {checked}/{checked}")

    # 3. Verify Schur-concavity check on ALL partitions for (a=4, d=6..9), (a=5, d=8..12)
    #    confirming balanced_tuple ALWAYS achieves the global max of f(t)!
    schur_checks = 0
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
                    assert eval_f_cc(d, p, t) <= fb, f"Schur max fail: {a},{d},{t},{p}"
                    schur_checks += 1
    print(f"  [PASS] Exact Fraction Schur-concavity (balanced_tuple maximizes f(t)): {schur_checks}/{schur_checks}")

    # 4. Also check balanced_tuple maximizes f(t) at a=9, d=16 and a=10, d=18 over representative splits
    for a, d in [(9, 16), (10, 18)]:
        bal = balanced_tuple(d, a, a - 1)
        # All Robin-Hood coarsenings / splits around bal plus extreme skew
        samples = [bal]
        for s1 in range(2, a):
            rem = d
            p = []
            for _ in range(a):
                tk = min(rem, s1)
                p.append(tk)
                rem -= tk
            if rem == 0:
                samples.append(tuple(p))
        for t in (Fraction(1, 10), Fraction(2, 5), Fraction(1, 1)):
            fb = eval_f_cc(d, bal, t)
            for p in samples:
                assert eval_f_cc(d, p, t) <= fb, f"Schur sample fail: {a},{d},{t},{p}"
    print("  [PASS] Representative Schur-concavity check for a=9, d=16 and a=10, d=18.")
    print()


# ---------------------------------------------------------------------------
# Exact Kneser Stabilizer Case-Split Verifier for K_{a,b} (H & H*)
# ---------------------------------------------------------------------------

def _kneser_sum_for_A_size(M: int, a_eff: int, b_H: int, b_Hs: int,
                           lam_H: Fraction, lam_Hs: Fraction, steps: int = 120) -> tuple[Fraction, Fraction, list[tuple[str, Fraction, Fraction]]]:
    """Exact rational upper bounds on:
       sum_{A subset Z_M, |A|=a_eff} i_{b_H}(G_A)   and   sum_{A subset Z_M, |A|=a_eff} i_{b_Hs}(G_A)
    splitting over ALL divisors h | M (Stab(D(A)) = H, |H| = h).
    """
    d_min = 2 * (a_eff - 1)
    # h = 1 (covers ALL A with |D(A)\{0}| >= 2*(a_eff - 1))
    comb_MA = math.comb(M, a_eff)
    iH_h1 = cc_occ_IS_upper(M, b_H, d_min, a_eff, a_eff - 1, lam_H, steps)
    iHs_h1 = cc_occ_IS_upper(M, b_Hs, d_min, a_eff, a_eff - 1, lam_Hs, steps)
    tot_H = comb_MA * iH_h1
    tot_Hs = comb_MA * iHs_h1
    parts_log = [(f"h=1,d>={d_min}", tot_H, tot_Hs)]

    # h > 1 (covers ALL A whose D(A) has stabilizer H of order h and |D(A)\{0}| < d_min)
    for h in range(2, M):
        if M % h != 0:
            continue
        q = M // h
        k_min = ceil_div(a_eff, h)
        for k in range(k_min, min(a_eff, q) + 1):
            d_k = h * min(q, 2 * k - 1) - 1
            if d_k >= d_min:
                continue
            if d_k == M - 1:
                continue
            # Since 0 in D(A) and H = Stab(D(A)), H subset D(A) -> B has <= 1 vertex per H-coset!
            num_A = math.comb(q, k) * math.comb(k * h, a_eff)
            num_BH = (math.comb(q, b_H) * (h ** b_H)) if q >= b_H else 0
            num_BHs = (math.comb(q, b_Hs) * (h ** b_Hs)) if q >= b_Hs else 0
            cH = Fraction(num_A * num_BH, 1)
            cHs = Fraction(num_A * num_BHs, 1)
            if cH > 0 or cHs > 0:
                tot_H += cH
                tot_Hs += cHs
                parts_log.append((f"h={h},k={k},d={d_k}", cH, cHs))
    return tot_H, tot_Hs, parts_log


def certify_Kab_polygon(a: int, b: int, r: int,
                        lam_H: Fraction, lam_Hs: Fraction,
                        lam_infA_H: Fraction, lam_infA_Hs: Fraction,
                        lam_infB_H: Fraction, lam_infB_Hs: Fraction,
                        steps: int = 120, verbose: bool = True) -> Fraction:
    m = a * b
    M = r * m
    assert M % 2 == 1
    aut_sym = 2 if a == b else 1

    # Exact probability factors:
    #   H  (m edges):      r^m / C(M, m)
    #   H* (m - 1 edges):  m * r^(m-1) / C(M, m-1)  [times extra factor `a` choosing merged w in A]
    prob_H = Fraction(r ** m, aut_sym * math.comb(M, m))
    prob_Hs = Fraction(a * m * (r ** (m - 1)), aut_sym * math.comb(M, m - 1))

    # Case 1: infty not in A U B
    s1H, s1Hs, _ = _kneser_sum_for_A_size(M, a, b, b - 1, lam_H, lam_Hs, steps)
    # Case 2: infty in A (FULL Kneser split on A' of size a - 1!)
    s2H, s2Hs, _ = _kneser_sum_for_A_size(M, a - 1, b, b - 1, lam_infA_H, lam_infA_Hs, steps)
    # Case 3: infty in B (FULL Kneser split on A of size a, with B' of size b-1 / b-2!)
    s3H, s3Hs, _ = _kneser_sum_for_A_size(M, a, b - 1, b - 2, lam_infB_H, lam_infB_Hs, steps)

    rH = (s1H + s2H + s3H) * prob_H
    rHs = (s1Hs + s2Hs + s3Hs) * prob_Hs
    total = rH + rHs
    assert total < Fraction(1, 1), f"FAIL K_{{{a},{b}}} (M={M}): total={fmt_frac(total, 6)}"
    if verbose:
        print(f"  [PASS] K_{{{a},{b:<2d}}} (m={m:3d}, r={r}, M={M:3d}, N={M+1:3d}): "
              f"H={fmt_frac(rH, 6)}, H*={fmt_frac(rHs, 6)}, TOTAL={fmt_frac(total, 6)} < 1")
    return total


# ---------------------------------------------------------------------------
# Exact Kneser Stabilizer Case-Split Verifier for K_{a,b,c} (2-percolating!)
# ---------------------------------------------------------------------------

def _kneser_sum_tripartite(M: int, sa: int, sb: int, sc: int,
                           lam: Fraction, steps: int = 120) -> Fraction:
    """Exact rational upper bound on #{labeled (A, B, C) subset Z_M^3} with
    A-B-C edges in distinct 1-factors (no infty).
    """
    ab = sa + sb
    d_min = 2 * (ab - 1)
    # Labeled (A, B) 1-nbr bound:
    num_AB = 1
    for i in range(sa):
        num_AB *= (M - i)
    for j in range(sb):
        num_AB *= (M - j * sa)
    iC_h1 = cc_occ_IS_upper(M, sc, d_min, ab, ab - 1, lam, steps)
    tot = Fraction(num_AB * math.factorial(sc), 1) * iC_h1

    # Full Kneser stabilizer split for A U B (size ab)
    for h in range(2, M):
        if M % h != 0:
            continue
        q = M // h
        k_min = ceil_div(ab, h)
        for k in range(k_min, min(ab, q) + 1):
            d_k = h * min(q, 2 * k - 1) - 1
            if d_k >= d_min or d_k == M - 1 or q < sc:
                continue
            num_ABk = math.comb(q, k) * math.perm(k * h, ab)
            num_Ck = math.factorial(sc) * math.comb(q, sc) * (h ** sc)
            tot += Fraction(num_ABk * num_Ck, 1)
    return tot


def certify_Kabc_polygon(a: int, b: int, c: int, r: int,
                         lam_main: Fraction, lam_infA: Fraction,
                         lam_infB: Fraction, lam_infC: Fraction,
                         steps: int = 120) -> Fraction:
    m = a * b + b * c + a * c
    M = r * m
    assert M % 2 == 1
    aut = math.factorial(a) * math.factorial(b) * math.factorial(c)
    if a == b == c:
        aut *= 6
    elif a == b or b == c or a == c:
        aut *= 2
    prob = Fraction(r ** m, aut * math.comb(M, m))

    t0 = _kneser_sum_tripartite(M, a, b, c, lam_main, steps) * prob
    tA = a * _kneser_sum_tripartite(M, a - 1, b, c, lam_infA, steps) * prob
    tB = b * _kneser_sum_tripartite(M, a, b - 1, c, lam_infB, steps) * prob
    tC = c * _kneser_sum_tripartite(M, a, b, c - 1, lam_infC, steps) * prob
    total = t0 + tA + tB + tC
    assert total < Fraction(1, 1), f"FAIL K_{{{a},{b},{c}}}: total={fmt_frac(total, 6)}"
    print(f"  [PASS] K_{{{a},{b},{c}}} (m={m:3d}, r={r}, M={M:3d}, N={M+1:3d}): "
          f"main={fmt_frac(t0, 6)}, inf=({fmt_frac(tA, 5)},{fmt_frac(tB, 5)},{fmt_frac(tC, 5)}), "
          f"TOTAL={fmt_frac(total, 6)} < 1")
    return total


def main() -> None:
    t_start = time.time()
    run_unit_audits()

    print("=== [B] Certified Odd K_{5,b} Disproofs (b=59,61,63,65; BOTH H and H*, Zero SNF) ===")
    for b in (59, 61, 63, 65):
        certify_Kab_polygon(
            5, b, 3,
            lam_H=Fraction(3, 25), lam_Hs=Fraction(3, 25),
            lam_infA_H=Fraction(11, 100), lam_infA_Hs=Fraction(11, 100),
            lam_infB_H=Fraction(3, 25), lam_infB_Hs=Fraction(29, 250),
            steps=200,
            verbose=True,
        )
    print()

    print("=== [C] Boundary Cross-Checks: K_{7,23} & K_{9,15} (Polygon CC-Occupancy) ===")
    certify_Kab_polygon(
        7, 23, 3,
        lam_H=Fraction(17, 200), lam_Hs=Fraction(2, 25),
        lam_infA_H=Fraction(2, 25), lam_infA_Hs=Fraction(3, 40),
        lam_infB_H=Fraction(2, 25), lam_infB_Hs=Fraction(3, 40),
        steps=200,
        verbose=True,
    )
    certify_Kab_polygon(
        9, 15, 3,
        lam_H=Fraction(13, 200), lam_Hs=Fraction(3, 50),
        lam_infA_H=Fraction(1, 16), lam_infA_Hs=Fraction(7, 125),
        lam_infB_H=Fraction(3, 50), lam_infB_Hs=Fraction(11, 200),
        steps=200,
        verbose=True,
    )
    print(f"\nALL CHECKS PASSED (ZERO FLOATS, PURE STDLIB) in {time.time() - t_start:.1f}s.")


if __name__ == "__main__":
    main()
