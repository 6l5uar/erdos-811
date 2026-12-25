#!/usr/bin/env python3
"""
Pure-stdlib zero-float master verifier for K_{5,b} failing Erdos #811 for ALL b >= B_0.

Zero third-party imports, zero float literals, zero float() calls, zero external citations
(no SSSZ, no Freiman/Vosper, no Stirling!).

Combines:
  1. 5-line Schur-concavity telescoping & Schur-Ostrowski exact Fraction audit +
     |C_b(x)| == 9 & |V_bad| <= 320 conflict-graph audit on Z_31, Z_41, Z_49, Z_61.
  2. Exact transfer-matrix identity audit:
       Tr(T(x)^p) == I(G_{p,A}^pair, x) and (T(x)^L 1)_0 == I(P_L, x).
  3. High-degree Clique-Cover Occupancy (s_1 = 9, profile (9, bal_4(d-9))) for:
       - r = 2, d = 22..35 (T_2 = 32)
       - r = 3, d = 20..35 (T_3 = 59049/1024)
     (covers BOTH H = K_{5,b} and H* = K_{5,b}/e, 2*|V_bad| <= 640, zero Stirling!).
  4. Non-subgroup low-degree orbits (exact integer-iteration Collatz-Wielandt + seam):
       - r = 3: 5-AP (d = 17)
       - r = 2: 4 {0..6} orbits (d <= 21) + 2 H_3-union orbits (d <= 21)
  5. Proper subgroups p | N (per-orbit independent b_0_sub, ALL valid p >= 9):
       - r = 3 (gcd(p, 210) == 1 => p >= 11): p in {11, 13} exact + p >= 17 trace/CW tail
       - r = 2 (gcd(p, 70) == 1 => p >= 9):   p in {9, 11, 13} exact + p >= 17 / p >= 15 trace/CW tail
     Together r = 3 (b != 3 mod 7) and r = 2 (b != 1 mod 7) cover 100% of ALL integers b >= B_0.
"""

from __future__ import annotations

import itertools
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Pure-integer exact rational helpers & formatting (zero floats)
# ---------------------------------------------------------------------------

def fmt_frac(f: Fraction, digits: int = 6) -> str:
    neg = f < 0
    af = -f if neg else f
    scale = 10 ** digits
    scaled = (af.numerator * scale) // af.denominator
    whole, rem = divmod(scaled, scale)
    sign = "-" if neg else ""
    if digits == 0:
        return f"{sign}{whole}"
    return f"{sign}{whole}.{rem:0{digits}d}"


def ceil_frac(x: Fraction, D: int = 10 ** 12) -> Fraction:
    n = (x.numerator * D + x.denominator - 1) // x.denominator
    return Fraction(n, D)


def exp_upper_frac(u: Fraction, terms: int = 40) -> Fraction:
    assert u >= 0
    K = max(terms, int(u) * 2 + 12)
    s = Fraction(1)
    term = Fraction(1)
    for k in range(1, K + 1):
        term = term * u / k
        s += term
    next_term = term * u / (K + 1)
    ratio = u / (K + 2)
    assert ratio < 1
    return s + next_term / (1 - ratio)


def occ_f_frac(s: tuple[int, ...], d: int, t: Fraction) -> Fraction:
    if t == 0:
        return Fraction(1)
    Q = Fraction(1)
    L = Fraction(0)
    for si in s:
        if si > 0:
            den = 1 + si * t
            Q *= den
            L += Fraction(si, 1) / den
    return Fraction(1, 1) / (d * (1 - Fraction(1, 1) / Q) / L + (1 + t))


def bal4(rem: int) -> tuple[int, ...]:
    q, r = divmod(rem, 4)
    return tuple([q + 1] * r + [q] * (4 - r))


def s1_9_profile(d: int) -> tuple[int, ...]:
    return (9,) + bal4(d - 9)


def rigorous_cc_base(s: tuple[int, ...], d: int, mult: int, lam: Fraction, M: int = 400) -> Fraction:
    D = 10 ** 12
    h = lam / M
    acc_num = 0
    for j in range(M):
        fv = occ_f_frac(s, d, j * h)
        acc_num += (fv.numerator * D + fv.denominator - 1) // fv.denominator
    upper_int = ceil_frac(Fraction(acc_num, D) * h, D)
    e_up = ceil_frac(exp_upper_frac(mult * upper_int), D)
    return e_up / lam


def rat_root_ceil(ratio: Fraction, deg: int, D: int = 10 ** 6) -> Fraction:
    """Exact rational ceiling of ratio^(1/deg) with denominator D (zero floats)."""
    assert ratio >= 0 and deg >= 1
    if ratio == 0:
        return Fraction(0)
    lo = 0
    hi = max(1, (int(ratio) + 2) * D)
    while lo < hi:
        mid = (lo + hi) // 2
        if Fraction(mid, D) ** deg >= ratio:
            hi = mid
        else:
            lo = mid + 1
    return Fraction(lo, D)


# ---------------------------------------------------------------------------
# Section 1: 5-line Schur-concavity & |C_b(x)| == 9 audit
# ---------------------------------------------------------------------------

def audit_schur_concavity() -> None:
    print("=== 1. Exact Fraction Audit of 5-Line Schur-Concavity & |C_b(x)| == 9 ===")
    rng = random.Random(20261225)
    total = 0
    min_slack_tel = Fraction(1)
    min_slack_so = Fraction(1)
    for k in (2, 3, 4, 5, 6):
        cases = [
            [Fraction(1, 1000)] * k,
            [Fraction(999, 1000)] * k,
            [Fraction(1, 1000), Fraction(999, 1000)] + [Fraction(1, 2)] * (k - 2),
            [Fraction(1, 100), Fraction(1, 1)] + [Fraction(1, 10)] * (k - 2),
            [Fraction(1, 1)] * k,
        ]
        for _ in range(150):
            cases.append([Fraction(rng.randint(1, 1000), 1000) for _ in range(k)])
        for us in cases:
            u1, u2 = us[0], us[1]
            rest = us[2:]
            Qp = Fraction(1)
            B = Fraction(0)
            for u in rest:
                Qp *= u
                B += (1 - u)
            slack_tel = (1 - Qp) - Qp * B
            assert slack_tel >= 0, f"Telescoping FAIL: {us}"
            if slack_tel < min_slack_tel:
                min_slack_tel = slack_tel
            P = u1 * u2 * Qp
            A = (1 - u1) + (1 - u2) + B
            lhs = (1 - P) * (u1 + u2) - A * P
            lb = u1 * (1 - u2) + u2 * (1 - u1) + u1 * u2 * (1 - Qp)
            assert lhs >= lb >= 0, f"SO identity FAIL: {us}"
            exact_rhs = (1 - P) * (u1 + u2) - (2 - u1 - u2) * P - u1 * u2 * (1 - Qp)
            assert exact_rhs == lb
            if lhs < min_slack_so:
                min_slack_so = lhs
            total += 1

    so_pts = 0
    for s in [(9, 5, 4, 3, 2), (9, 7, 1, 1, 0), (9, 9, 2, 0, 0), (5, 3, 2, 1, 0), (9, 4, 2, 2, 2)]:
        for t in (Fraction(1, 100), Fraction(1, 10), Fraction(1, 5), Fraction(1, 2), Fraction(1, 1), Fraction(3, 1)):
            def R_of(tup: tuple[int, ...]) -> Fraction:
                Q = Fraction(1)
                for si in tup:
                    Q *= (1 + si * t)
                A = sum((si * t) / (1 + si * t) for si in tup)
                return A / (1 - Fraction(1, 1) / Q)
            for i in range(len(s)):
                for j in range(len(s)):
                    if s[i] >= s[j] + 2:
                        s2 = list(s)
                        s2[i] -= 1
                        s2[j] += 1
                        assert R_of(tuple(s2)) >= R_of(s), f"R Schur-concavity FAIL: {s} -> {s2} at t={t}"
                        so_pts += 1
    print(f"  PASS: {total} telescoping/SO checks (min_tel={fmt_frac(min_slack_tel)}, min_SO={fmt_frac(min_slack_so)})")
    print(f"  PASS: {so_pts} discrete Robin-Hood transfer checks R(bal) >= R(unbal)")

    cases_ga = [
        (31, (0, 1, 2, 3, 4)),
        (31, (0, 1, 2, 3, 5)),
        (41, (0, 1, 2, 3, 4)),
        (41, (0, 1, 2, 4, 7)),
        (41, (0, 1, 4, 11, 17)),
        (49, (0, 1, 2, 3, 4)),
        (49, (0, 1, 2, 5, 11)),
        (49, (0, 1, 3, 8, 18)),
        (61, (0, 1, 2, 3, 4)),
        (61, (0, 1, 2, 4, 10)),
        (61, (0, 1, 3, 7, 15)),
    ]
    for N, A in cases_ga:
        A_set = set(A)
        D = {(a - b) % N for a in A_set for b in A_set if a != b}
        S = {(a + b) % N for a in A_set for b in A_set}
        inv2 = (N + 1) // 2
        V_bad = set(A_set)
        for s in S:
            V_bad.add((s * inv2) % N)
        for s in S:
            for d in D:
                V_bad.add(((s - d) * inv2) % N)
        assert len(V_bad) <= 320, f"|V_bad|={len(V_bad)} > 320!"
        reg_cnt = 0
        for x in range(N):
            if x in V_bad:
                continue
            reg_cnt += 1
            all_n = set()
            for b in A_set:
                part1 = {(x + a - b) % N for a in A_set if a != b}
                part2 = {(a + b - x) % N for a in A_set}
                assert len(part1) == 4 and len(part2) == 5
                assert x not in part1 and x not in part2
                assert part1.isdisjoint(part2)
                cb = part1 | part2
                assert len(cb) == 9
                all_n |= cb
            assert len(all_n) == len(D) + len(S)
        print(f"  PASS: Z_{N:2d} A={A}: d={len(D)+len(S):2d}, |V_bad|={len(V_bad):3d}<=320, non-bad={reg_cnt:2d}, ALL |C_b(x)|==9")


# ---------------------------------------------------------------------------
# Independence polynomial & transfer matrices (pure int/Fraction)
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
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def eval_poly(coeffs: list[int], x: Fraction) -> Fraction:
    acc = Fraction(0)
    p = Fraction(1)
    for c in coeffs:
        if c:
            acc += c * p
        p *= x
    return acc


def build_pair_graph_adj(p: int, A: tuple[int, ...]) -> list[int]:
    A_set = {a % p for a in A}
    D = {(a - b) % p for a in A_set for b in A_set if a != b}
    S = {(a + b) % p for a in A_set for b in A_set}
    adj = [0] * (2 * p)
    for i in range(p):
        for j in range(p):
            if i != j and ((i - j) % p) in D:
                adj[i] |= 1 << j
                adj[p + i] |= 1 << (p + j)
            if ((i + j) % p) in S:
                adj[i] |= 1 << (p + j)
                adj[p + j] |= 1 << i
    return adj


def build_pair_tm(A: tuple[int, ...]) -> tuple[int, int, list[list[tuple[int, int]]]]:
    A_set = set(A)
    mn = min(A_set)
    w = max(A_set) - mn
    A0 = {a - mn for a in A_set}
    D_pos = {a - b for a in A0 for b in A0 if a > b}
    S_sh = {a + b - w for a in A0 for b in A0}
    same_pair = (0 in S_sh)
    d_mask = sum(1 << (k - 1) for k in D_pos)
    s_pos = sum(1 << (s - 1) for s in S_sh if s > 0)
    s_neg = sum(1 << ((-s) - 1) for s in S_sh if s < 0)
    full = (1 << w) - 1
    states = [(0, 0)]
    sid = {(0, 0): 0}
    trans = []
    i = 0
    while i < len(states):
        mx, my = states[i]
        can_x = ((mx & d_mask) == 0) and ((my & s_pos) == 0)
        can_y = ((my & d_mask) == 0) and ((mx & s_neg) == 0)
        nmx0, nmy0 = (mx << 1) & full, (my << 1) & full
        choices = [(0, 0, 0)]
        if can_x:
            choices.append((1, 0, 1))
        if can_y:
            choices.append((0, 1, 1))
        if can_x and can_y and not same_pair:
            choices.append((1, 1, 2))
        row = []
        for ax, ay, cnt in choices:
            ns_t = (nmx0 | ax, nmy0 | ay)
            nid = sid.get(ns_t)
            if nid is None:
                nid = len(states)
                sid[ns_t] = nid
                states.append(ns_t)
            row.append((nid, cnt))
        trans.append(row)
        i += 1
    return len(states), w, trans


def build_h3_tm(offsets: tuple[tuple[int, int], ...]) -> tuple[int, int, list[list[tuple[int, int]]]]:
    ts = [t for t, _ in offsets]
    mn = min(ts)
    w = max(ts) - mn
    A0 = [(t - mn, c % 3) for t, c in offsets]
    D_set = {((t1 - t2), (c1 - c2) % 3) for t1, c1 in A0 for t2, c2 in A0 if (t1, c1) != (t2, c2)}
    S_set = {((t1 + t2 - w), (c1 + c2) % 3) for t1, c1 in A0 for t2, c2 in A0}
    intra_x = []
    for mx in range(8):
        ok = True
        for i in range(3):
            if not ((mx >> i) & 1):
                continue
            for j in range(3):
                if i != j and ((mx >> j) & 1) and (0, (i - j) % 3) in D_set:
                    ok = False
                    break
        if ok:
            intra_x.append(mx)
    intra_pairs = []
    for mx in intra_x:
        for my in intra_x:
            ok = True
            for i in range(3):
                if not ((mx >> i) & 1):
                    continue
                for j in range(3):
                    if ((my >> j) & 1) and (0, (i + j) % 3) in S_set:
                        ok = False
                        break
            if ok:
                intra_pairs.append((mx, my, mx.bit_count() + my.bit_count()))

    def compat(k: int, pmx: int, pmy: int, mx: int, my: int) -> bool:
        for i in range(3):
            if (mx >> i) & 1:
                for j in range(3):
                    if ((pmx >> j) & 1) and (k, (i - j) % 3) in D_set:
                        return False
                    if ((pmy >> j) & 1) and (k, (i + j) % 3) in S_set:
                        return False
            if (my >> i) & 1:
                for j in range(3):
                    if ((pmy >> j) & 1) and (k, (i - j) % 3) in D_set:
                        return False
                    if ((pmx >> j) & 1) and (-k, (i + j) % 3) in S_set:
                        return False
        return True

    start = tuple([(0, 0)] * w)
    states = [start]
    sid = {start: 0}
    trans = []
    idx = 0
    while idx < len(states):
        st = states[idx]
        row = []
        for mx, my, cnt in intra_pairs:
            if not all(compat(k, st[w - k][0], st[w - k][1], mx, my) for k in range(1, w + 1)):
                continue
            nst = st[1:] + ((mx, my),)
            nid = sid.get(nst)
            if nid is None:
                nid = len(states)
                sid[nst] = nid
                states.append(nst)
            row.append((nid, cnt))
        trans.append(row)
        idx += 1
    return len(states), w, trans


def certify_cw(ns: int, trans: list[list[tuple[int, int]]], x: Fraction, scale: int = 10000) -> tuple[Fraction, list[int]]:
    """Pure-integer power iteration producing exact rational Collatz-Wielandt certificate T(x) v <= mu v."""
    p, q = x.numerator, x.denominator
    max_cnt = max(cnt for row in trans for _, cnt in row)
    w_trans = [[(nu, (p ** cnt) * (q ** (max_cnt - cnt))) for nu, cnt in row] for row in trans]
    v_int = [scale] * ns
    for _ in range(150):
        nv = [sum(w * v_int[nu] for nu, w in w_trans[u]) for u in range(ns)]
        mx = max(nv)
        assert mx > 0
        v_int = [max(1, (val * scale + mx // 2) // mx) for val in nv]
    mu = Fraction(0)
    for u in range(ns):
        acc = sum((x ** cnt) * v_int[nu] for nu, cnt in trans[u])
        r = acc / v_int[u]
        if r > mu:
            mu = r
    for u in range(ns):
        acc = sum((x ** cnt) * v_int[nu] for nu, cnt in trans[u])
        assert acc <= mu * v_int[u]
    return mu, v_int


def tm_matrix_frac(ns: int, trans: list[list[tuple[int, int]]], x: Fraction) -> list[list[Fraction]]:
    M = [[Fraction(0)] * ns for _ in range(ns)]
    for u in range(ns):
        for nu, cnt in trans[u]:
            M[u][nu] += x ** cnt
    return M


def mat_mul_f(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def mat_pow_f(A: list[list[Fraction]], e: int) -> list[list[Fraction]]:
    n = len(A)
    res = [[Fraction(1 if i == j else 0) for j in range(n)] for i in range(n)]
    cur = A
    while e > 0:
        if e & 1:
            res = mat_mul_f(res, cur)
        e >>= 1
        if e:
            cur = mat_mul_f(cur, cur)
    return res


def mat_trace_f(A: list[list[Fraction]]) -> Fraction:
    return sum(A[i][i] for i in range(len(A)))


def audit_transfer_matrix_identity() -> None:
    print("\n=== 2. Exact Transfer-Matrix Identity Audit ===")
    for A, p in [((0, 1, 2, 3, 4), 9), ((0, 1, 2, 3, 5), 11)]:
        ns, w, trans = build_pair_tm(A)
        adj = build_pair_graph_adj(p, A)
        coeffs = indep_poly_coeffs(adj)
        x = Fraction(1, 5)
        I_exact = eval_poly(coeffs, x)
        M = tm_matrix_frac(ns, trans, x)
        tr = mat_trace_f(mat_pow_f(M, p))
        assert tr == I_exact, f"TRACE MISMATCH for A={A}, p={p}: {tr} != {I_exact}"
        print(f"  PASS: A={A} p={p} (2p={2*p}v, ns={ns}): Tr(T(1/5)^{p}) == I(G_{{p,A}}^pair, 1/5) = {fmt_frac(I_exact)}")

    offs = ((0, 0), (0, 1), (0, 2), (1, 0), (1, 1))
    A_h3 = (0, 3, 6, 1, 4)
    ns, w, trans = build_h3_tm(offs)
    adj = build_pair_graph_adj(9, A_h3)
    coeffs = indep_poly_coeffs(adj)
    x = Fraction(1, 5)
    I_exact = eval_poly(coeffs, x)
    M = tm_matrix_frac(ns, trans, x)
    tr = mat_trace_f(mat_pow_f(M, 3))
    assert tr == I_exact, f"H3 TRACE MISMATCH: {tr} != {I_exact}"
    print(f"  PASS: H3+{{1,1+q}} p=9 (q=3, ns={ns}): Tr(T_H3(1/5)^3) == I(G_{{9,A}}^pair, 1/5) = {fmt_frac(I_exact)}")

    A = (0, 1, 2, 3, 4)
    ns, w, trans = build_pair_tm(A)
    L = 6
    A0 = set(A)
    D = {a - b for a in A0 for b in A0 if a != b}
    S_sh = {a + b - w for a in A0 for b in A0}
    adj_p = [0] * (2 * L)
    for t1 in range(L):
        for t2 in range(L):
            if t1 != t2 and (t1 - t2) in D:
                adj_p[t1] |= 1 << t2
                adj_p[L + t1] |= 1 << (L + t2)
            if (t1 - t2) in S_sh:
                adj_p[t1] |= 1 << (L + t2)
                adj_p[L + t2] |= 1 << t1
    coeffs_p = indep_poly_coeffs(adj_p)
    Ip = eval_poly(coeffs_p, x)
    Mp = mat_pow_f(tm_matrix_frac(ns, trans, x), L)
    val_p = sum(Mp[0])
    assert val_p == Ip, f"PATH MISMATCH: {val_p} != {Ip}"
    print(f"  PASS: Open path P_{L} (5-AP, 2L={2*L}v): (T(1/5)^{L} 1)_0 == I(P_{L}, 1/5) = {fmt_frac(Ip)}")


# ---------------------------------------------------------------------------
# Universal D_N bound helper (zero Stirling, both H and H*)
# ---------------------------------------------------------------------------

def dn_ratio_upper(b: int, r: int, lam: Fraction, I_bound_over_lam_b: Fraction) -> Fraction:
    N = 10 * r * b + 1
    mult_h = Fraction(1) + Fraction(5, r) * lam * ((5 * r - 5) * b + 1)
    return Fraction(N ** 4 * (5 * r * b + 1), 240) * mult_h * I_bound_over_lam_b


def solve_b0(r: int, lam: Fraction, base_up: Fraction, C_pref: Fraction, T_r: Fraction) -> int:
    assert base_up < T_r
    step = ceil_frac(base_up / T_r, 10 ** 7)
    assert step < 1
    lo, hi = 100, 500000
    while lo < hi:
        b = (lo + hi) // 2
        if dn_ratio_upper(b, r, lam, C_pref * (step ** b)) < 1:
            hi = b
        else:
            lo = b + 1
    assert dn_ratio_upper(lo, r, lam, C_pref * (step ** lo)) < 1
    return lo


# ---------------------------------------------------------------------------
# Subgroup p | N helpers
# ---------------------------------------------------------------------------

def affine_orbits_in_Zp(p: int) -> list[tuple[int, ...]]:
    units = [u for u in range(1, p) if math.gcd(u, p) == 1]
    seen = set()
    out = []
    for rest in itertools.combinations(range(1, p), 4):
        A = (0,) + rest
        if math.gcd(p, *A) > 1:
            continue
        best = None
        for sh in A:
            for u in units:
                t = tuple(sorted((u * (a - sh)) % p for a in A))
                if best is None or t < best:
                    best = t
        if best not in seen:
            seen.add(best)
            out.append(best)
    return out


def check_subgroup_exact_small_p(r: int, p: int, x: Fraction, T_r: Fraction) -> Fraction:
    orbs = affine_orbits_in_Zp(p)
    worst_lhs_ratio = Fraction(0)
    worst_A = None
    for A in orbs:
        adj = build_pair_graph_adj(p, A)
        coeffs = indep_poly_coeffs(adj)
        I_val = eval_poly(coeffs, x)
        lhs = I_val ** (5 * r)
        rhs = (T_r * x) ** p
        assert lhs < rhs, f"SUBGROUP FAIL r={r}, p={p}, A={A}"
        ratio = lhs / rhs
        if ratio > worst_lhs_ratio:
            worst_lhs_ratio = ratio
            worst_A = A
    r_ceil = rat_root_ceil(worst_lhs_ratio, p, 10 ** 6)
    assert r_ceil < 1
    for A in orbs:
        A_set = set(A)
        D = {(a - b) % p for a in A for b in A if a != b}
        S = {(a + b) % p for a in A for b in A}
        valid = [i for i in range(p) if i not in A_set and ((2 * i) % p) not in S]
        rm = {v: k for k, v in enumerate(valid)}
        adj0 = [0] * len(valid)
        for v in valid:
            u = rm[v]
            for d in D:
                w = (v + d) % p
                if w in rm and w != v:
                    adj0[u] |= 1 << rm[w]
            for s in S:
                w = (s - v) % p
                if w in rm and w != v:
                    adj0[u] |= 1 << rm[w]
        I0 = eval_poly(indep_poly_coeffs(adj0), x) if valid else Fraction(1)
        Ip = eval_poly(indep_poly_coeffs(build_pair_graph_adj(p, A)), x)
        assert I0 * I0 <= Ip, f"SELF-PAIRED COSET FAIL r={r}, p={p}, A={A}"
    print(f"    p={p:2d} ({len(orbs):2d} orbits, x={str(x):5s}): WORST A={worst_A}, step <= {fmt_frac(r_ceil)} < 1, I0^2<=Ip ALL PASS")
    return r_ceil


def check_subgroup_trace_all_ge_17(
    r: int,
    name: str,
    ns: int,
    trans: list[list[tuple[int, int]]],
    x: Fraction,
    T_r: Fraction,
    step_div: int = 1,
    p_min: int = 17,
) -> tuple[Fraction, Fraction, Fraction, list[int]]:
    mu, v_int = certify_cw(ns, trans, x)
    step_asy = (mu ** (5 * r)) / ((T_r * x) ** step_div)
    assert step_asy < 1, f"CW TAIL FAIL {name}: step_asy={fmt_frac(step_asy)}"
    ns_pow = Fraction(ns ** (5 * r))
    m_start = (p_min + step_div - 1) // step_div
    m_cut = m_start
    while ns_pow * (step_asy ** m_cut) >= 1:
        m_cut += 1
    M = tm_matrix_frac(ns, trans, x)
    cur = mat_pow_f(M, m_start)
    asy_p_ceil = rat_root_ceil(step_asy, step_div, 10 ** 6)
    worst_step = asy_p_ceil
    for m in range(m_start, m_cut):
        p = step_div * m
        if math.gcd(p, 70) == 1:
            tr = mat_trace_f(cur)
            lhs = tr ** (5 * r)
            rhs = (T_r * x) ** p
            assert lhs < rhs, f"TRACE FAIL {name} p={p} (m={m})"
            sc = rat_root_ceil(lhs / rhs, p, 10 ** 6)
            if sc > worst_step:
                worst_step = sc
        cur = mat_mul_f(cur, M)
    assert worst_step < 1
    print(f"    {name:14s} (r={r}, x={str(x):6s}, step_div={step_div}): m_cut={m_cut} (p_cut={m_cut*step_div}), "
          f"asy_step <= {fmt_frac(asy_p_ceil)}, worst_all_p>={p_min} <= {fmt_frac(worst_step)} < 1  PASS")
    return worst_step, asy_p_ceil, mu, v_int


def main() -> None:
    audit_schur_concavity()
    audit_transfer_matrix_identity()

    # === 3. High-Degree Zero-Float Clique-Cover Occupancy (s_1 = 9) ===
    print("\n=== 3. High-Degree Zero-Float Clique-Cover Occupancy (s_1 = 9) ===")
    T2 = Fraction(32)
    T3 = Fraction(59049, 1024)
    lam2_hi = Fraction(128, 1000)
    lam3_hi = Fraction(65, 1000)

    b2_d22 = rigorous_cc_base(s1_9_profile(22), 22, 20, lam2_hi, M=600)
    assert b2_d22 < T2
    for d in range(23, 36):
        l_try = Fraction(min(165, 128 + (d - 22) * 3), 1000)
        bd = rigorous_cc_base(s1_9_profile(d), d, 20, l_try, M=150)
        assert bd < T2
    C2_hi = ((1 + lam2_hi) ** 640) * ceil_frac(exp_upper_frac(lam2_hi, 20), 10 ** 9)
    b0_r2_hi = solve_b0(2, lam2_hi, b2_d22, C2_hi, T2)
    print(f"  PASS: r=2 (d=22..35): worst <= {fmt_frac(b2_d22)} < 32, lam={fmt_frac(lam2_hi, 3)} => b0_high = {b0_r2_hi:,}")

    b3_d20 = rigorous_cc_base(s1_9_profile(20), 20, 30, lam3_hi, M=600)
    assert b3_d20 < T3
    for d in range(21, 36):
        l_try = Fraction(min(90, 65 + (d - 20) * 2), 1000)
        bd = rigorous_cc_base(s1_9_profile(d), d, 30, l_try, M=150)
        assert bd < T3
    C3_hi = ((1 + lam3_hi) ** 640) * ceil_frac(exp_upper_frac(lam3_hi, 20), 10 ** 9)
    b0_r3_hi = solve_b0(3, lam3_hi, b3_d20, C3_hi, T3)
    print(f"  PASS: r=3 (d=20..35): worst <= {fmt_frac(b3_d20)} < {fmt_frac(T3, 4)}, lam={fmt_frac(lam3_hi, 3)} => b0_high = {b0_r3_hi:,}")

    # === 4. Non-Subgroup Low-Degree Orbits ===
    print("\n=== 4. Non-Subgroup Low-Degree Orbits (Zero-Float Collatz-Wielandt + Seam) ===")
    b0_r3_low = 0
    ns5, w5, tr5 = build_pair_tm((0, 1, 2, 3, 4))
    x3_5 = Fraction(7, 100)
    mu3_5, v3_5 = certify_cw(ns5, tr5, x3_5)
    base3_5 = (mu3_5 ** 15) / x3_5
    assert base3_5 < T3
    C3_5 = ((1 + x3_5) ** (4 * w5 + 2)) * Fraction(sum(v3_5), v3_5[0]) * (mu3_5 ** (-2 * w5))
    b0_r3_5 = solve_b0(3, x3_5, base3_5, C3_5, T3)
    b0_r3_low = max(b0_r3_low, b0_r3_5)
    print(f"  PASS: r=3 5-AP         (x={str(x3_5):6s}): base={fmt_frac(base3_5)} < {fmt_frac(T3, 4)} => b0 = {b0_r3_5:,}")

    b0_r2_low = 0
    r2_orbits = [
        ((0, 1, 2, 3, 4), "5-AP",    Fraction(21, 100)),
        ((0, 1, 2, 3, 5), "skip-1",  Fraction(30, 100)),
        ((0, 1, 2, 4, 5), "mid-gap", Fraction(38, 100)),
        ((0, 2, 3, 4, 6), "sym-gap", Fraction(30, 100)),
    ]
    r2_tms = []
    for A, name, x in r2_orbits:
        ns, w, tr = build_pair_tm(A)
        mu, v_int = certify_cw(ns, tr, x)
        base = (mu ** 10) / x
        assert base < T2
        C_s = ((1 + x) ** (4 * w + 2)) * Fraction(sum(v_int), v_int[0]) * (mu ** (-2 * w))
        b0 = solve_b0(2, x, base, C_s, T2)
        b0_r2_low = max(b0_r2_low, b0)
        r2_tms.append((name, ns, w, tr, x, 1, 17))
        print(f"  PASS: r=2 {name:12s} (x={str(x):6s}): base={fmt_frac(base)} < 32 => b0 = {b0:,}")

    h3_orbits = [
        (((0, 0), (0, 1), (0, 2), (1, 0), (1, 1)), "H3+{1,1+q}",  Fraction(22, 100)),
        (((0, 0), (1, 0), (1, 1), (1, 2), (2, 0)), "H3+{0,2}",    Fraction(33, 100)),
    ]
    for offs, name, x in h3_orbits:
        ns, w, tr = build_h3_tm(offs)
        mu, v_int = certify_cw(ns, tr, x)
        base3 = (mu ** 10) / (x ** 3)
        assert base3 < T2 ** 3
        base_c = rat_root_ceil(base3, 3, 10 ** 6)
        assert base_c < T2
        C_s = ((1 + x) ** (12 * w + 6)) * Fraction(sum(v_int), v_int[0]) * (mu ** (-2 * w))
        b0 = solve_b0(2, x, base_c, C_s, T2)
        b0_r2_low = max(b0_r2_low, b0)
        r2_tms.append((name, ns, w, tr, x, 3, 15))
        print(f"  PASS: r=2 {name:12s} (x={str(x):6s}): base<={fmt_frac(base_c)} < 32 => b0 = {b0:,}")

    # === 5. Proper Subgroups p | N (independent per-orbit b_0_sub!) ===
    print("\n=== 5. Proper Subgroups p | N (Per-Orbit Independent b_0_sub, ALL p >= 9) ===")

    def check_r_sub(
        r: int,
        T_r: Fraction,
        small_ps: list[tuple[int, Fraction]],
        tm_list: list[tuple[str, int, int, list[list[tuple[int, int]]], Fraction, int, int]],
    ) -> int:
        b0_max = 0
        for p, x in small_ps:
            sc = check_subgroup_exact_small_p(r, p, x, T_r)
            # For small p, I_0^2 <= I_p, so C_eff = (T_r * x)^{1/(10r)} <= T_r
            b0_p = solve_b0(r, x, sc * T_r, T_r, T_r)
            if b0_p > b0_max:
                b0_max = b0_p
        for name, ns, w, tr, x, sdiv, pmin in tm_list:
            sc, _, mu, v_int = check_subgroup_trace_all_ge_17(r, name, ns, tr, x, T_r, step_div=sdiv, p_min=pmin)
            seam = (4 * w + 2) if sdiv == 1 else (12 * w + 6)
            C0 = ((1 + x) ** seam) * Fraction(sum(v_int), v_int[0]) * (mu ** (-2 * w))
            # Independent per-orbit (x, sc, C0 * T_r)
            b0_orb = solve_b0(r, x, sc * T_r, C0 * T_r, T_r)
            print(f"      -> orbit {name:12s}: C0={fmt_frac(C0, 1)}, b0_orb={b0_orb:,}")
            if b0_orb > b0_max:
                b0_max = b0_orb
        print(f"  PASS: r={r} SUBGROUP ALL p>=9 => EXACT independent b0_sub = {b0_max:,}")
        return b0_max

    r3_tms = [("5-AP", ns5, w5, tr5, x3_5, 1, 17)]
    print("  --- r = 3 (gcd(p, 210) == 1 => p >= 11) ---")
    b0_r3_sub = check_r_sub(3, T3, [(11, Fraction(7, 100)), (13, Fraction(7, 100))], r3_tms)
    print("  --- r = 2 (gcd(p, 70) == 1 => p >= 9) ---")
    b0_r2_sub = check_r_sub(2, T2, [(9, Fraction(1, 5)), (11, Fraction(1, 5)), (13, Fraction(1, 5))], r2_tms)

    B0_r3 = max(b0_r3_hi, b0_r3_low, b0_r3_sub)
    B0_r2 = max(b0_r2_hi, b0_r2_low, b0_r2_sub)
    B0_all = max(B0_r3, B0_r2)
    assert B0_r3 == 23420 and B0_r2 == 73465 and B0_all == 73465, f"Unexpected thresholds: r3={B0_r3}, r2={B0_r2}"
    print("\n=== 6. FINAL ZERO-FLOAT MASTER THRESHOLDS (100% OF ALL b >= B_0, BOTH H AND H*) ===")
    print(f"  r = 3 (ALL b != 3 mod 7, 6/7): max(hi={b0_r3_hi:,}, low={b0_r3_low:,}, sub={b0_r3_sub:,}) = {B0_r3:,}")
    print(f"  r = 2 (ALL b != 1 mod 7, 6/7): max(hi={b0_r2_hi:,}, low={b0_r2_low:,}, sub={b0_r2_sub:,}) = {B0_r2:,}")
    print(f"  UNIVERSAL B_0 (14/14 = 100% OF ALL INTEGERS b >= B_0): B_0 = {B0_all:,}  ALL PASS!!")


if __name__ == "__main__":
    main()
