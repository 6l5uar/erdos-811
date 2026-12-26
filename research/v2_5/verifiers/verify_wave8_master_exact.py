#!/usr/bin/env python3
"""
Wave 8 Master Zero-Float Pure-Stdlib Verifier (Mathematically Hardened)
=======================================================================
100% pure Python stdlib (fractions, math.comb/factorial/gcd/isqrt, itertools, time).
ZERO third-party imports, ZERO float literals, ZERO float() calls, ZERO math.log/math.exp/math.lgamma.
Every single certified theorem is verified via exact `Fraction < Fraction(1, 1)` assertions,
preceded by exhaustive brute-force unit audits on small odd M / N!

SOUNDNESS HARDENING APPLIED DURING PORT:
  1. Polygon 1-factorization has NO translation cancellation in `card_badParts_oneFac_le`.
     Every Polygon tripartite bound includes TRUE `M * ub(a,b,c)` plus place-infinity-last
     `M * (a*ub(a-1,b,c) + b*ub(a,b-1,c) + c*ub(a,b,c-1))`.
     Every Polygon prism bound includes `M * ub[a+1] + (a+1) * M * ub[a]` plus `BadRest`.
     (Draft targets K_{5,5,5}, K_{3,5,8}, K_{3,6,7}, K_{4,5,7}, K_{5,5,6}, K_{3,5,9}, K_{3,7,7},
     and Polygon prism a=45 fail once the true M factor is restored and are NOT claimed.)
  2. All restricted-domain Dawson-Sankoff bounds use ONLY pure integer-root p_r(s) (r=1..30)
     with C1 >= 0 strictly verified at every step (zero continuous alpha needed!).

CERTIFIED WAVE 8 BREAKTHROUGHS:
  [PART 1] Restricted-Domain (Z_M \\ V_0, Case A = 0!) + Pure Integer-Root Dawson-Sankoff
    - Brute-force unit audits on Polygon K_{2,2,1} (M=15, 21) and Cyclic K_4 (N=15, 21, 23).
    - Hardened Odd-m Complete Tripartite (Polygon r=3, TRUE M + place-inf-last):
        K_{5,5,7}, K_{3,6,9}, K_{4,5,9}, K_{5,5,8}, K_{3,7,9}, K_{4,7,7}, K_{5,6,7}.
    - NEW Even-m Complete Tripartite (Cyclic r=3, D_N cancels N):
        K_{4,7,8} (m=116, N=697), K_{5,6,8} (m=118, N=709), cross-check K_{6,6,6} (m=108, N=649).
    - Hardened Prisms (incl. BadRest):
        Cyclic a = 52 (v = 104, r = 6),
        Polygon odd a = 47 (v = 94, r = 5), a = 49 (v = 98, r = 5), a = 51 (v = 102, r = 7).

  [PART 2] Formal Generic-Degree Stratification N_extra(M, a, s) (ZERO SNF, ZERO Citations!)
    - Brute-force unit audits on (M, a) in {(15, 5), (17, 5)} for ALL s in {a-1, a-2}
      and ALL degree thresholds d_thresh.
    - Drops ALL odd K_{5,b} from b >= 47 (Wave 6b) -> **b >= 43** (bridges to b >= 59):
        K_{5,43}, K_{5,45}, K_{5,47}, K_{5,49}, K_{5,51}, K_{5,53}, K_{5,55}, K_{5,57} (BOTH H and H*!).
"""
from __future__ import annotations

import itertools
import math
import time
from fractions import Fraction


# ---------------------------------------------------------------------------
# Exact Rational Arithmetic Primitives (ZERO floats!)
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


def aut_tripartite(a: int, b: int, c: int) -> int:
    aut = math.factorial(a) * math.factorial(b) * math.factorial(c)
    if a == b == c:
        aut *= 6
    elif a == b or b == c or a == c:
        aut *= 2
    return aut


def exact_prob_rain_frac(m: int, r: int, e: int) -> Fraction:
    num = den = 1
    for i in range(e):
        num *= (m - i) * r
        den *= (r * m - i)
    return Fraction(num, den)


# ---------------------------------------------------------------------------
# PART 1: Pure Integer-Root Restricted-Domain Dawson-Sankoff
# ---------------------------------------------------------------------------

def pure_ds_restricted_frac(
    M_rem: int,
    k: int,
    f0: int,
    v0_h0_coeff: int,
    v0_sub_term: Fraction,
    pair_out_term: Fraction,
    ub_sub: Fraction,
    r_max: int = 30,
) -> Fraction:
    """Exact ZERO-FLOAT optimization over integer-root Dawson-Sankoff p_r(s) (r=1..r_max)
    on Z_M \\ V_0 (Case A = 0!), strictly requiring C1 >= 0!
    """
    best = Fraction(M_rem, 1) * ub_sub
    lin_drop = k * f0 - v0_h0_coeff
    if lin_drop <= 0:
        return best
    for r_i in range(1, r_max + 1):
        bmc = Fraction(2, r_i + 1)
        two_c = Fraction(2, r_i * (r_i + 1))
        c1 = Fraction(M_rem, 1) - bmc * lin_drop
        if c1 >= 0:
            val = c1 * ub_sub + bmc * v0_sub_term + two_c * pair_out_term
            if val < best:
                best = val
    return best


def audit_restricted_domain() -> None:
    print("=== [AUDIT 1] Restricted-Domain |S_i ∩ V_0|, pair_out, & Pure Integer-Root DS ===")
    for M in (15, 21):
        valid_no_A1 = sum(
            1 for B0 in range(1, M) for B1 in range(1, M)
            if B1 != B0 and (0 + B0) % M != (0 + B1) % M
        )
        valid_no_B0 = sum(
            1 for A1 in range(1, M) for B1 in range(1, M)
            if B1 != A1 and (0 + B1) % M != (A1 + B1) % M
        )
        sub_cnt = [0, valid_no_A1, valid_no_B0, valid_no_B0]
        adj = [{2, 3}, {2, 3}, {0, 1}, {0, 1}]
        tot_H0 = tot_H = 0
        sum_in_V0 = [0] * 4
        sum_pair_out = [0] * 6
        for A1 in range(1, M):
            for B0 in range(1, M):
                if B0 == A1:
                    continue
                for B1 in range(1, M):
                    if B1 == A1 or B1 == B0:
                        continue
                    F0 = {(0 + B0) % M, (0 + B1) % M, (A1 + B0) % M, (A1 + B1) % M}
                    if len(F0) < 4:
                        continue
                    tot_H0 += 1
                    pts = [0, A1, B0, B1]
                    pts_set = set(pts)
                    S = [{(f - u) % M for f in F0} for u in pts]
                    tot_H += sum(1 for x in range(M) if x not in pts_set and all(x not in Si for Si in S))
                    for i in range(4):
                        sum_in_V0[i] += len(S[i] & pts_set)
                    idx = 0
                    for i in range(4):
                        for j in range(i + 1, 4):
                            sum_pair_out[idx] += len((S[i] & S[j]) - pts_set)
                            idx += 1
        for i in range(4):
            d_i = len(adj[i])
            ub_v0 = (d_i + (1 if i == 0 else 0)) * tot_H0
            for w in range(4):
                if w == i or w in adj[i]:
                    continue
                if w != 0:
                    ub_v0 += (4 - len(adj[w])) * sub_cnt[w]
                else:
                    ub_v0 += (4 - d_i) * sub_cnt[i]
            if i != 0:
                ub_v0 += (4 - d_i) * sub_cnt[i]
            assert sum_in_V0[i] <= ub_v0
        subs_p = [valid_no_A1, valid_no_B0, valid_no_B0, valid_no_A1, valid_no_A1, valid_no_B0]
        for spo, sb in zip(sum_pair_out, subs_p):
            assert spo <= 6 * sb
        v0_h0_c = sum(len(adj[i]) + (1 if i == 0 else 0) for i in range(4))
        v0_sub = Fraction(
            sum((4 - len(adj[w])) * sub_cnt[w] if w != 0 else (4 - len(adj[i])) * sub_cnt[i]
                for i in range(4) for w in range(4) if w != i and w not in adj[i])
            + sum((4 - len(adj[i])) * sub_cnt[i] for i in range(1, 4)),
            1,
        )
        rhs = pure_ds_restricted_frac(M - 4, 4, 4, v0_h0_c, v0_sub, Fraction(sum(6 * sb for sb in subs_p), 1), Fraction(tot_H0, 1))
        assert Fraction(tot_H, 1) <= rhs
        print(f"  [PASS] Polygon K_{{2,2,1}} M={M}: exact={tot_H} <= DS_restr={fmt_frac(rhs, 1)}")

    for N in (15, 21, 23):
        gcd3 = 3 if N % 3 == 0 else 1
        valid_K2 = N - 1
        tot_H0 = tot_H = 0
        sum_pair_out = [0, 0, 0]
        for u1 in range(1, N):
            d01 = min(u1, N - u1)
            for u2 in range(1, N):
                if u2 == u1:
                    continue
                d02 = min(u2, N - u2)
                d12 = min((u2 - u1) % N, (u1 - u2) % N)
                if len({d01, d02, d12}) < 3:
                    continue
                tot_H0 += 1
                F0 = {0, d01, N - d01, d02, N - d02, d12, N - d12}
                pts = [0, u1, u2]
                pts_set = set(pts)
                S = [{(u + f) % N for f in F0} for u in pts]
                tot_H += sum(1 for x in range(N) if x not in pts_set and all(x not in Si for Si in S))
                for idx, (i, j) in enumerate(((0, 1), (0, 2), (1, 2))):
                    sum_pair_out[idx] += len((S[i] & S[j]) - pts_set)
        d_p, fsr = 2, 3
        pc = fsr * (fsr - 1) + d_p * N + 2 * d_p * fsr + (1 + gcd3) * d_p * d_p
        for spo in sum_pair_out:
            assert spo <= pc * valid_K2
        rhs = pure_ds_restricted_frac(N - 3, 3, 7, 9, Fraction(0, 1), Fraction(3 * pc * valid_K2, 1), Fraction(tot_H0, 1))
        assert Fraction(tot_H, 1) <= rhs
        print(f"  [PASS] Cyclic K_4 N={N}: exact={tot_H} <= DS_restr={fmt_frac(rhs, 1)}")
    print()


def certify_Kabc_polygon_ds_hardened(a: int, b: int, c: int, r: int = 3) -> Fraction:
    m = a * b + b * c + a * c
    M = r * m
    assert M % 2 == 1
    aut = aut_tripartite(a, b, c)
    prob_H = Fraction(r ** m, aut * math.comb(M, m))
    memo: dict[tuple[int, int, int], Fraction] = {}

    def get_ub(na: int, nb: int, nc: int) -> Fraction:
        key = (na, nb, nc)
        hit = memo.get(key)
        if hit is not None:
            return hit
        if na == 1 and nb == 0 and nc == 0:
            memo[key] = Fraction(1, 1)
            return Fraction(1, 1)
        f0_all = na * nb + nb * nc + na * nc
        best: Fraction | None = None
        choices = []
        if na >= 2:
            choices.append(("A", (na - 1, nb, nc), nb + nc))
        if nb >= 1:
            choices.append(("B", (na, nb - 1, nc), na + nc))
        if nc >= 1:
            choices.append(("C", (na, nb, nc - 1), na + nb))
        for pt, sub, k in choices:
            sa, sb, sc = sub
            v0 = sa + sb + sc
            f0 = f0_all - k
            ub_sub = get_ub(sa, sb, sc)
            cand_1 = Fraction(max(1, M - f0 if k >= 1 else M - v0), 1) * ub_sub
            if best is None or cand_1 < best:
                best = cand_1
            if k >= 2 and f0 >= 1:
                verts_H0: list[tuple[str, bool, int, tuple[int, int, int] | None]] = [("A", True, sb + sc, None)]
                for _ in range(sa - 1):
                    verts_H0.append(("A", False, sb + sc, (sa - 1, sb, sc)))
                for _ in range(sb):
                    verts_H0.append(("B", False, sa + sc, (sa, sb - 1, sc)))
                for _ in range(sc):
                    verts_H0.append(("C", False, sa + sb, (sa, sb, sc - 1)))
                nbr_idx = [idx for idx, v in enumerate(verts_H0) if v[0] != pt]
                v0_h0_c = 0
                v0_sub = Fraction(0, 1)
                for idx_i in nbr_idx:
                    pti, anchi, di, subi = verts_H0[idx_i]
                    v0_h0_c += di + (1 if anchi else 0)
                    for idx_w in range(v0):
                        ptw, anchw, dw, subw = verts_H0[idx_w]
                        if idx_w == idx_i:
                            if not anchi:
                                assert subi is not None
                                v0_sub += (f0 - di) * get_ub(*subi)
                        elif ptw == pti:
                            if not anchw:
                                assert subw is not None
                                v0_sub += (f0 - dw) * get_ub(*subw)
                            else:
                                assert subi is not None
                                v0_sub += (f0 - di) * get_ub(*subi)
                pair_out = Fraction(0, 1)
                for ii in range(k):
                    _, anchi, di, subi = verts_H0[nbr_idx[ii]]
                    for jj in range(ii + 1, k):
                        _, anchj, dj, subj = verts_H0[nbr_idx[jj]]
                        if anchi and anchj:
                            continue
                        if anchi:
                            d_p, s_p = dj, subj
                        elif anchj:
                            d_p, s_p = di, subi
                        elif di >= dj:
                            d_p, s_p = di, subi
                        else:
                            d_p, s_p = dj, subj
                        assert s_p is not None
                        pair_out += (f0 - d_p) * (f0 - 1) * get_ub(*s_p)
                cand_ds = pure_ds_restricted_frac(M - v0, k, f0, v0_h0_c, v0_sub, pair_out, ub_sub, r_max=30)
                if cand_ds < best:
                    best = cand_ds
        assert best is not None
        best_int = Fraction(ceil_div(best.numerator, best.denominator), 1)
        memo[key] = best_int
        return best_int

    ub0 = get_ub(a, b, c)
    inf_ds = M * (a * get_ub(a - 1, b, c) + b * get_ub(a, b - 1, c) + c * get_ub(a, b, c - 1))
    ratio = (M * ub0 + inf_ds) * prob_H
    assert ratio < Fraction(1, 1), f"FAIL Polygon DS K_{{{a},{b},{c}}}: {fmt_frac(ratio, 6)}"
    print(f"  [PASS] Polygon DS K_{{{a},{b},{c}}} (m={m:3d}, M={M:3d}, N={M+1:3d}): RATIO = {fmt_frac(ratio, 6)} < 1")
    return ratio


def certify_Kabc_cyclic_ds(a: int, b: int, c: int, r: int = 3) -> Fraction:
    m = a * b + b * c + a * c
    N = 2 * r * m + 1
    gcd3 = 3 if N % 3 == 0 else 1
    aut = aut_tripartite(a, b, c)
    prob_H = Fraction(r ** m, 2 * aut * math.comb(r * m, m))
    memo: dict[tuple[int, int, int], Fraction] = {}

    def get_ub(na: int, nb: int, nc: int) -> Fraction:
        key = (na, nb, nc)
        hit = memo.get(key)
        if hit is not None:
            return hit
        if na == 1 and nb == 0 and nc == 0:
            memo[key] = Fraction(1, 1)
            return Fraction(1, 1)
        f0_all = na * nb + nb * nc + na * nc
        best: Fraction | None = None
        choices = []
        if na >= 2:
            choices.append(("A", (na - 1, nb, nc), nb + nc))
        if nb >= 1:
            choices.append(("B", (na, nb - 1, nc), na + nc))
        if nc >= 1:
            choices.append(("C", (na, nb, nc - 1), na + nb))
        for pt, sub, k in choices:
            sa, sb, sc = sub
            v0 = sa + sb + sc
            f0 = f0_all - k
            f0_s = 2 * f0 + 1
            ub_sub = get_ub(sa, sb, sc)
            cand_1 = Fraction(max(1, N - f0_s if k >= 1 else N - v0), 1) * ub_sub
            if best is None or cand_1 < best:
                best = cand_1
            if k >= 2 and f0 >= 1:
                verts_H0: list[tuple[str, bool, int, tuple[int, int, int] | None]] = [("A", True, sb + sc, None)]
                for _ in range(sa - 1):
                    verts_H0.append(("A", False, sb + sc, (sa - 1, sb, sc)))
                for _ in range(sb):
                    verts_H0.append(("B", False, sa + sc, (sa, sb - 1, sc)))
                for _ in range(sc):
                    verts_H0.append(("C", False, sa + sb, (sa, sb, sc - 1)))
                nbr_idx = [idx for idx, v in enumerate(verts_H0) if v[0] != pt]
                pair_out = Fraction(0, 1)
                for ii in range(k):
                    _, anchi, di, subi = verts_H0[nbr_idx[ii]]
                    for jj in range(ii + 1, k):
                        _, anchj, dj, subj = verts_H0[nbr_idx[jj]]
                        if anchi and anchj:
                            continue
                        if anchi:
                            d_p, s_p = dj, subj
                        elif anchj:
                            d_p, s_p = di, subi
                        elif di >= dj:
                            d_p, s_p = di, subi
                        else:
                            d_p, s_p = dj, subj
                        assert s_p is not None
                        fsr = 2 * (f0 - d_p) + 1
                        pc = fsr * (fsr - 1) + d_p * N + 2 * d_p * fsr + (1 + gcd3) * d_p * d_p
                        pair_out += pc * get_ub(*s_p)
                cand_ds = pure_ds_restricted_frac(N - v0, k, f0_s, k * v0, Fraction(0, 1), pair_out, ub_sub, r_max=30)
                if cand_ds < best:
                    best = cand_ds
        assert best is not None
        best_int = Fraction(ceil_div(best.numerator, best.denominator), 1)
        memo[key] = best_int
        return best_int

    ratio = get_ub(a, b, c) * prob_H
    assert ratio < Fraction(1, 1), f"FAIL Cyclic DS K_{{{a},{b},{c}}}: {fmt_frac(ratio, 6)}"
    print(f"  [PASS] Cyclic  DS K_{{{a},{b},{c}}} (m={m:3d}, r={r}, N={N:3d}): RATIO = {fmt_frac(ratio, 6)} < 1")
    return ratio


def certify_prism_cyclic_ds_hardened(a: int, r: int) -> Fraction:
    m = a * a
    e = a * (a + 1) // 2
    N = 2 * r * m + 1
    gcd3 = 3 if N % 3 == 0 else 1
    prob = exact_prob_rain_frac(m, r, e)
    ub = [Fraction(0, 1)] * (a + 2)
    ub[1] = Fraction(1, 1)
    for k in range(2, a + 2):
        sub = k - 1
        f0 = sub * (sub - 1) // 2
        f0_s = 2 * f0 + 1
        best = Fraction(max(1, N - f0_s), 1) * ub[sub]
        if sub >= 2 and f0 >= 1:
            d_p = sub - 1
            f0_r = (sub - 1) * (sub - 2) // 2
            fsr = 2 * f0_r + 1
            pc = fsr * (fsr - 1) + d_p * N + 2 * d_p * fsr + (1 + gcd3) * d_p * d_p
            np = sub * (sub - 1) // 2
            cd = pure_ds_restricted_frac(N - sub, sub, f0_s, sub * sub, Fraction(0, 1), Fraction(np * pc, 1) * ub[sub - 1], ub[sub], r_max=30)
            if cd < best:
                best = cd
        ub[k] = Fraction(ceil_div(best.numerator, best.denominator), 1)
    ratio_K = Fraction(ub[a + 1], 2 * math.factorial(a + 1)) * prob
    ratio_rest = Fraction((m + 1) * ((2 * r * m) ** (2 * a - 1)) * (r ** m), 2 * math.comb(r * m, m))
    assert ratio_K + ratio_rest < Fraction(1, 1)
    print(f"  [PASS] Prism Cyc  DS a={a} (v={2*a}, r={r}, N={N}): K={fmt_frac(ratio_K, 6)}, Rest={fmt_frac(ratio_rest, 6)} < 1")
    return ratio_K + ratio_rest


def certify_prism_poly_ds_hardened(a: int, r: int) -> Fraction:
    m = a * a
    assert (r * m) % 2 == 1
    e = a * (a + 1) // 2
    M = r * m
    prob = exact_prob_rain_frac(m, r, e)
    ub = [Fraction(0, 1)] * (a + 2)
    ub[1] = Fraction(1, 1)
    for k in range(2, a + 2):
        sub = k - 1
        f0 = sub * (sub - 1) // 2
        best = Fraction(max(1, M - f0), 1) * ub[sub]
        if sub >= 2 and f0 >= 1:
            f0_r = (sub - 1) * (sub - 2) // 2
            np = sub * (sub - 1) // 2
            cd = pure_ds_restricted_frac(M - sub, sub, f0, sub * sub, Fraction(0, 1), Fraction(np * f0_r * (f0 - 1), 1) * ub[sub - 1], ub[sub], r_max=30)
            if cd < best:
                best = cd
        ub[k] = Fraction(ceil_div(best.numerator, best.denominator), 1)
    ratio_K = Fraction(M * ub[a + 1] + (a + 1) * M * ub[a], math.factorial(a + 1)) * prob
    rH_rest = Fraction((M + 1) ** (2 * a) * (r ** m), 2 * math.factorial(a) * math.comb(M, m))
    rHs_rest = Fraction(m * m * (M + 1) ** (2 * a - 1) * (r ** (m - 1)), math.factorial(a - 1) * math.comb(M, m - 1))
    ratio_rest = rH_rest + rHs_rest
    assert ratio_K + ratio_rest < Fraction(1, 1)
    print(f"  [PASS] Prism Poly DS a={a} (v={2*a}, r={r}, M={M}): K={fmt_frac(ratio_K, 6)}, Rest={fmt_frac(ratio_rest, 6)} < 1")
    return ratio_K + ratio_rest


# ---------------------------------------------------------------------------
# PART 2: Formal Generic-Degree Stratification N_extra(M, a, s) (ZERO SNF!)
# ---------------------------------------------------------------------------

def L_tight(s: int) -> int:
    return 3 * math.comb(s + 1, 3)


def formal_bad_equations(s: int) -> list[tuple[int, tuple[int, ...]]]:
    eqs: list[tuple[int, tuple[int, ...]]] = []
    for i in range(s):
        for p in range(i + 1, s):
            v = [0] * s
            v[i] = 1
            v[p] = 1
            eqs.append((2, tuple(v)))
    for i in range(s):
        for q in range(s):
            if i == q:
                continue
            v = [0] * s
            v[i] = 2
            v[q] = -1
            eqs.append((1, tuple(v)))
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


def canon_vec(v: tuple[int, ...]) -> tuple[int, ...]:
    for c in v:
        if c != 0:
            return v if c > 0 else tuple(-x for x in v)
    return v


def formal_generic_stratify(M: int, a: int, s: int) -> tuple[dict[int, int], int]:
    assert M % 2 == 1
    k_add = a - s
    assert 1 <= k_add <= 2
    eqs = formal_bad_equations(s)
    base_verts = [tuple(2 if j == i else 0 for j in range(s)) for i in range(s)]
    eq_verts = [tuple((2 // ay) * c for c in v) for ay, v in eqs]
    base_set = set(base_verts)
    base_diffs = [
        canon_vec(tuple(base_verts[i][t] - base_verts[j][t] for t in range(s)))
        for i in range(s) for j in range(i + 1, s)
    ]
    base_diff_set = set(base_diffs)

    def check_vec(w: tuple[int, ...]) -> int:
        nz = sorted(abs(c) for c in w if c != 0)
        if not nz:
            return 0
        while all(c % 2 == 0 for c in nz):
            nz = [c // 2 for c in nz]
        if nz in ([1, 1], [1, 1, 2], [1, 1, 1, 1]):
            return 0
        return min(math.gcd(c, M) for c in nz)

    gen_by_d: dict[int, int] = {}
    sum_g_acc = 0
    tuples_iter = ((i,) for i in range(len(eq_verts))) if k_add == 1 else itertools.combinations(range(len(eq_verts)), 2)
    for tup in tuples_iter:
        added = [eq_verts[i] for i in tup]
        if len(added) == 2 and added[0] == added[1]:
            continue
        if any(yv in base_set for yv in added):
            continue
        new_diffs: set[tuple[int, ...]] = set()
        bad = False
        for yv in added:
            for bv in base_verts:
                dv = canon_vec(tuple(yv[t] - bv[t] for t in range(s)))
                if all(c == 0 for c in dv):
                    bad = True
                    break
                if dv not in base_diff_set:
                    new_diffs.add(dv)
            if bad:
                break
        if bad:
            continue
        if len(added) == 2:
            dv = canon_vec(tuple(added[0][t] - added[1][t] for t in range(s)))
            if all(c == 0 for c in dv):
                continue
            if dv not in base_diff_set:
                new_diffs.add(dv)
        d_gen = 2 * (len(base_diff_set) + len(new_diffs))
        gen_by_d[d_gen] = gen_by_d.get(d_gen, 0) + 1
        nd_list = sorted(new_diffs)
        for w1 in nd_list:
            for w2 in base_diffs:
                sum_g_acc += check_vec(tuple(w1[t] - w2[t] for t in range(s)))
                sum_g_acc += check_vec(tuple(w1[t] + w2[t] for t in range(s)))
        for i in range(len(nd_list)):
            w1 = nd_list[i]
            for j in range(i + 1, len(nd_list)):
                w2 = nd_list[j]
                sum_g_acc += check_vec(tuple(w1[t] - w2[t] for t in range(s)))
                sum_g_acc += check_vec(tuple(w1[t] + w2[t] for t in range(s)))

    cMs = math.comb(M, s)
    gen_counts = {d: cnt * cMs for d, cnt in gen_by_d.items()}
    acc_count = ceil_div((M ** (s - 1)) * sum_g_acc, math.factorial(s))
    return gen_counts, acc_count


def is_sidon(S: tuple[int, ...], M: int) -> bool:
    seen: set[int] = set()
    for i in range(len(S)):
        for j in range(i + 1, len(S)):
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


def audit_formal_generic() -> None:
    print("=== [AUDIT 2] Formal Generic-Degree Stratification Brute-Force Audits ===")
    for M, a in ((15, 5), (17, 5)):
        hist: dict[tuple[int, int], int] = {}
        for A in itertools.combinations(range(M), a):
            s = max_sidon_size(A, M)
            d = len({(x - y) % M for x in A for y in A if x != y})
            hist[(s, d)] = hist.get((s, d), 0) + 1
        for s in (a - 1, a - 2):
            gc, ac = formal_generic_stratify(M, a, s)
            for d_th in range(s * (s - 1), a * (a - 1) + 1, 2):
                exact = sum(c for (ss, dd), c in hist.items() if ss == s and dd <= d_th)
                ub = ac + sum(c for dd, c in gc.items() if dd <= d_th)
                assert exact <= ub
            print(f"  [PASS] M={M}, a={a}, s={s}: all d_thresh exact <= UB!")
    print()


# ---------------------------------------------------------------------------
# Exact Clique-Cover Occupancy (Self-Contained, ZERO floats!)
# ---------------------------------------------------------------------------

def eval_f_cc(d: int, s_vec: tuple[int, ...], t: Fraction) -> Fraction:
    if t == 0:
        return Fraction(1, 1)
    Q = Fraction(1, 1)
    L = Fraction(0, 1)
    for s in s_vec:
        if s > 0:
            st = s * t
            Q *= (1 + st)
            L += Fraction(s, 1) / (1 + st)
    return Fraction(1, 1) / (d * ((1 - Fraction(1, 1) / Q) / L) + 1 + t)


def balanced_tuple(total: int, parts: int, cap: int) -> tuple[int, ...]:
    q, rem = divmod(total, parts)
    res = [q + (1 if i < rem else 0) for i in range(parts)]
    assert all(0 <= x <= cap for x in res)
    return tuple(res)


_CC_CACHE: dict[tuple[int, int, int, int, Fraction, int], Fraction] = {}


def cc_occ_IS_upper(M: int, k: int, d_min: int, parts: int, cap: int, lam: Fraction, steps: int = 160) -> Fraction:
    key = (M, d_min, parts, cap, lam, steps)
    I_upper = _CC_CACHE.get(key)
    if I_upper is None:
        s_base = balanced_tuple(d_min, parts, cap)
        D = 10 ** 12
        dt = lam / steps
        acc = Fraction(0, 1)
        prev_f: Fraction | None = None
        for j in range(steps):
            t = dt * j
            fv = eval_f_cc(d_min, s_base, t)
            if prev_f is not None:
                assert fv < prev_f
            prev_f = fv
            acc += ceil_frac(fv * dt, D)
            for d in range(d_min + 1, parts * cap + 1):
                assert eval_f_cc(d, balanced_tuple(d, parts, cap), t) <= fv
        I_upper = exp_upper_frac(M * acc)
        _CC_CACHE[key] = I_upper
    return I_upper / (lam ** k)


def pick_lam_fine(ae: int, d: int, is_star: bool) -> Fraction:
    table: dict[tuple[int, int], int] = {
        (4, 6): 110, (4, 8): 135, (4, 10): 160, (4, 12): 175,
        (5, 8): 120, (5, 10): 135, (5, 12): 150, (5, 14): 165, (5, 16): 175, (5, 18): 185, (5, 20): 190,
    }
    num = table[(ae, d)] - (5 if is_star else 0)
    return Fraction(num, 1000)


def certify_K5b_generic(b: int, r: int = 3, steps: int = 160) -> Fraction:
    a = 5
    m = a * b
    M = r * m
    assert M % 2 == 1
    prob_H = Fraction(r ** m, math.comb(M, m))
    prob_Hs = Fraction(a * m * (r ** (m - 1)), math.comb(M, m - 1))
    tot_H = tot_Hs = Fraction(0, 1)
    for ae, bH, bHs in ((a, b, b - 1), (a - 1, b, b - 1), (a, b - 1, b - 2)):
        d_min = 2 * (ae - 1)
        for s in range(2, ae + 1):
            lt = L_tight(s)
            if ae - s > lt:
                continue
            d_s = max(d_min, s * (s - 1))
            if ae - s in (1, 2) and ae >= 4 and s >= 2:
                gc, ac = formal_generic_stratify(M, ae, s)
                cA_acc = min(math.comb(M, s) * math.comb(lt, ae - s), ac)
                tot_H += cA_acc * cc_occ_IS_upper(M, bH, d_s, ae, ae - 1, pick_lam_fine(ae, d_s, False), steps)
                tot_Hs += cA_acc * cc_occ_IS_upper(M, bHs, d_s, ae, ae - 1, pick_lam_fine(ae, d_s, True), steps)
                for dg, cg in gc.items():
                    de = max(d_min, dg)
                    tot_H += cg * cc_occ_IS_upper(M, bH, de, ae, ae - 1, pick_lam_fine(ae, de, False), steps)
                    tot_Hs += cg * cc_occ_IS_upper(M, bHs, de, ae, ae - 1, pick_lam_fine(ae, de, True), steps)
            else:
                cA = min(math.comb(M, ae), math.comb(M, s) * math.comb(lt, ae - s))
                tot_H += cA * cc_occ_IS_upper(M, bH, d_s, ae, ae - 1, pick_lam_fine(ae, d_s, False), steps)
                tot_Hs += cA * cc_occ_IS_upper(M, bHs, d_s, ae, ae - 1, pick_lam_fine(ae, d_s, True), steps)
        for h in range(2, M):
            if M % h != 0:
                continue
            q = M // h
            for k in range(ceil_div(ae, h), min(ae, q) + 1):
                dk = h * min(q, 2 * k - 1) - 1
                if dk >= d_min or dk == M - 1:
                    continue
                cA = math.comb(q, k) * math.comb(k * h, ae)
                tot_H += Fraction(cA * (math.comb(q, bH) * (h ** bH) if q >= bH else 0), 1)
                tot_Hs += Fraction(cA * (math.comb(q, bHs) * (h ** bHs) if q >= bHs else 0), 1)
    rH = tot_H * prob_H
    rHs = tot_Hs * prob_Hs
    tot = rH + rHs
    assert tot < Fraction(1, 1), f"FAIL K_{{5,{b}}}: {fmt_frac(tot, 6)}"
    print(f"  [PASS] Odd K_{{5,{b}}} (m={m}, M={M}, N={M+1}): H={fmt_frac(rH, 6)}, Hs={fmt_frac(rHs, 6)}, TOTAL={fmt_frac(tot, 6)} < 1")
    return tot


def main() -> None:
    t0 = time.time()
    print("WAVE 8 MASTER ZERO-FLOAT PURE-STDLIB VERIFIER (HARDENED)")
    print("=" * 72)
    audit_restricted_domain()
    audit_formal_generic()

    print("=== [PART 1A] Hardened Polygon Pure-DS Odd-m Complete Tripartite (TRUE M + inf-last) ===")
    for a, b, c in [
        (5, 5, 7), (3, 6, 9), (4, 5, 9), (5, 5, 8), (3, 7, 9), (4, 7, 7), (5, 6, 7),
    ]:
        certify_Kabc_polygon_ds_hardened(a, b, c, r=3)

    print("\n=== [PART 1B] Cyclic Pure-DS Even-m Complete Tripartite (r=3, D_N cancels N) ===")
    for a, b, c in [(4, 7, 8), (5, 6, 8), (6, 6, 6)]:
        certify_Kabc_cyclic_ds(a, b, c, r=3)

    print("\n=== [PART 1C] Hardened Pure-DS Prisms (Incl. BadRest & TRUE M) ===")
    certify_prism_cyclic_ds_hardened(52, 6)
    certify_prism_poly_ds_hardened(47, 5)
    certify_prism_poly_ds_hardened(49, 5)
    certify_prism_poly_ds_hardened(51, 7)

    print("\n=== [PART 2] Formal Generic-Degree Stratification Odd K_{5,b} (b = 43..57, ZERO SNF!) ===")
    for b in range(43, 59, 2):
        certify_K5b_generic(b, 3, steps=160)

    print("=" * 72)
    print(f"ALL HARDENED WAVE 8 ZERO-FLOAT ASSERTIONS PASSED! (elapsed {time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
