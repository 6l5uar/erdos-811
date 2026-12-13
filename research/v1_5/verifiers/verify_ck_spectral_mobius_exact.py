r"""
Standalone Zero-Float Pure-Stdlib Verifier for the Distinct-Block Spectral Mobius Theorem
and Universal Cycle / 2-Regular / Expander Theorems for Erdos Problem #811.

ZERO floating-point arithmetic (float never called), ZERO NumPy/SciPy,
ZERO imports from builders/ or probes/. Uses only Python stdlib (fractions.Fraction, math, itertools).

Five verified stages:
  1. Exact algebraic verification of the Distinct-Block Spectral Mobius identity and
     finite-t shifted Q_c expansion on actual balanced colorings (K_8 m=7, K_13 m=6, K_15 m=7).
  2. Exact integer-cleared finite-t_0 cycle resolution:
       - m = 2k - 5 for ALL 13 <= k <= 24 (bridging into CkUniform.lean for k >= 25)
       - m = 2k - 6 for ALL k >= 15: exact finite t_0 for 15 <= k <= 26 + exact pure-Fraction
         universal induction proving S_mult(2k-6, k) < (2k-6)_k for ALL k >= 26
       - Onsets for d = 2..8, m <= 1.5k at k = 30 (m = 45), k = 400 ratio < 141/100
       - Balanced-Cut SOS sharpening proving C_4 (m >= 6) and C_6 (m >= 10) spectrally.
  3. Exact pure-Fraction proof of the asymptotic slope c_* < 1385/1000 for ALL large k.
  4. Exact pure-integer verification of 2-regular & cycle-2-core graphs H = C_{k1} + ... + C_{kr}.
  5. Exact pure-Fraction expander stability bounds lambda_lb for open cycles C_6(6,7),
     C_7(7,8,9), ..., C_12(19), and asymptotic m = k threshold lambda < 1/2.
"""
from fractions import Fraction
import itertools
import math
import time


def _fmt_frac(fr, digits=6):
    neg = fr < 0
    fr = -fr if neg else fr
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, dec = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{dec:0{digits}d}"


def mat_mul_frac(A, B):
    n = len(A)
    C = [[Fraction(0, 1)] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for l in range(n):
            ail = Ai[l]
            if ail == 0:
                continue
            Bl = B[l]
            for j in range(n):
                if Bl[j] != 0:
                    Ci[j] += ail * Bl[j]
    return C


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def partitions_no_singletons(k):
    def gen(i, blocks):
        if i == k:
            if all(len(b) >= 2 for b in blocks):
                yield [tuple(b) for b in blocks]
            return
        for bi in range(len(blocks)):
            blocks[bi].append(i)
            yield from gen(i + 1, blocks)
            blocks[bi].pop()
        blocks.append([i])
        yield from gen(i + 1, blocks)
        blocks.pop()
    return list(gen(0, []))


def verify_stage1_exact_finite_identities():
    print("[1/5] Exact Algebraic Audit of Distinct-Block Spectral Mobius on K_8, K_13, K_15", flush=True)
    cases = []
    # K_8 (m=7, t=1) via F_2^3
    col8 = [[-1 if u == v else ((u ^ v) - 1) for v in range(8)] for u in range(8)]
    cases.append(("K_8 (F_2^3)", 7, 1, col8, (3, 4)))
    # Cyclic K_13 (m=6, t=2)
    col13 = [[-1 if u == v else ((min((v - u) % 13, (u - v) % 13) - 1) % 6) for v in range(13)] for u in range(13)]
    cases.append(("Cyclic K_13", 6, 2, col13, (3, 4)))
    # Cyclic K_15 (m=7, t=2)
    col15 = [[-1 if u == v else ((min((v - u) % 15, (u - v) % 15) - 1) % 7) for v in range(15)] for u in range(15)]
    cases.append(("Cyclic K_15", 7, 2, col15, (3,)))

    for label, m, t, col, ks in cases:
        n = m * t + 1
        inv_t = Fraction(1, t)
        inv_n = Fraction(1, n)
        inv_mt = Fraction(1, m * t)
        P_mats = []
        Q_mats = []
        for c in range(m):
            Pc = [[inv_t if col[i][j] == c else Fraction(0, 1) for j in range(n)] for i in range(n)]
            Qc = [[Pc[i][j] - inv_n + inv_mt * ((1 if i == j else 0) - inv_n) for j in range(n)] for i in range(n)]
            P_mats.append(Pc)
            Q_mats.append(Qc)

        # Check sum_c Q_c == 0 entrywise
        for i in range(n):
            for j in range(n):
                assert sum(Q_mats[c][i][j] for c in range(m)) == Fraction(0, 1)

        # Check Tr(Q_c^2) == (m - 1) * (1 + 1/(mt)) for EVERY c
        expected_tr2 = (m - 1) * (Fraction(1, 1) + inv_mt)
        for c in range(m):
            assert mat_trace(mat_mul_frac(Q_mats[c], Q_mats[c])) == expected_tr2

        # Check exact finite-t expansion and Distinct-Block Mobius identity for each k
        for k in ks:
            # Precompute S_r(Q) for r = 0..k
            S_Q = [Fraction(0, 1)] * (k + 1)
            S_Q[0] = Fraction(m * t, 1)
            # S_1(Q) = sum_c Tr(Q_c) = Tr(sum_c Q_c) = 0
            S_Q[1] = sum(mat_trace(Q_mats[c]) for c in range(m))
            assert S_Q[1] == Fraction(0, 1)

            for r in range(2, k + 1):
                tot_q = Fraction(0, 1)
                for tup in itertools.permutations(range(m), r):
                    M = Q_mats[tup[0]]
                    for pos in range(1, r):
                        M = mat_mul_frac(M, Q_mats[tup[pos]])
                    tot_q += mat_trace(M)
                S_Q[r] = tot_q

                # Verify Distinct-Block Mobius formula against tot_q!
                mob_sum = Fraction(0, 1)
                for pi in partitions_no_singletons(r):
                    b = len(pi)
                    c_pi = 1
                    for bl in pi:
                        s_j = len(bl)
                        c_pi *= ((-1) ** (s_j - 1)) * (s_j - 1)
                    ft = Fraction(0, 1)
                    for cols in itertools.permutations(range(m), b):
                        seq = [0] * r
                        for bi, bl in enumerate(pi):
                            for pos in bl:
                                seq[pos] = cols[bi]
                        M = Q_mats[seq[0]]
                        for pos in range(1, r):
                            M = mat_mul_frac(M, Q_mats[seq[pos]])
                        ft += mat_trace(M)
                    mob_sum += c_pi * ft
                assert tot_q == mob_sum, f"Mobius mismatch on {label} r={r}"

            # Check sum_{distinct} Tr(P_{c1}...P_{ck}) == (m)_k + sum_{r=0}^k C(k,r) (-1/(mt))^(k-r) (m-r)_{k-r} S_r(Q)
            sum_P = Fraction(0, 1)
            for tup in itertools.permutations(range(m), k):
                M = P_mats[tup[0]]
                for pos in range(1, k):
                    M = mat_mul_frac(M, P_mats[tup[pos]])
                sum_P += mat_trace(M)
            rhs_P = Fraction(math.perm(m, k), 1)
            for r in range(k + 1):
                rhs_P += math.comb(k, r) * ((-inv_mt) ** (k - r)) * math.perm(m - r, k - r) * S_Q[r]
            assert sum_P == rhs_P, f"Finite-t P/Q expansion mismatch on {label} k={k}"
        print(f"  {label}: sum Q_c=0, Tr(Q_c^2)={expected_tr2}, k={ks} Mobius + P/Q expansions 0-residual [PASS]", flush=True)


def build_distinct_block_dp(K):
    dp = [[0] * (K // 2 + 2) for _ in range(K + 1)]
    dp[0][0] = 1
    for k in range(2, K + 1):
        row = dp[k]
        for b in range(1, k // 2 + 1):
            tot = 0
            for j in range(2 * (b - 1), k - 1):
                tot += math.comb(k - 2, j) * dp[j][b - 1]
            row[b] = (k - 1) * tot

    # Cross-check against brute-force partition enumeration for k = 2..7
    for k in range(2, min(8, K + 1)):
        by_b = {}
        for pi in partitions_no_singletons(k):
            b = len(pi)
            w = 1
            for bl in pi:
                w *= len(bl) - 1
            by_b[b] = by_b.get(b, 0) + w
        for b in range(1, k // 2 + 1):
            assert dp[k][b] == by_b.get(b, 0), f"DP mismatch at k={k}, b={b}"
    return dp


def build_balanced_sos_dp(K):
    sos = [[0] * (K // 2 + 2) for _ in range(K + 1)]
    for ell in range(1, K // 2 + 1):
        M = [[0] * (ell + 1) for _ in range(ell + 1)]
        M[0][0] = 1
        for n in range(1, ell + 1):
            for b in range(1, n + 1):
                tot = 0
                for r in range(1, n - b + 2):
                    c_nr = math.comb(n, r)
                    tot += (c_nr * c_nr) * (2 * r - 1) * M[n - r][b - 1]
                M[n][b] = tot
        for b in range(1, ell + 1):
            assert M[ell][b] % math.factorial(b) == 0
            sos[2 * ell][b] = M[ell][b] // math.factorial(b)
    return sos


def S_mult_bound(dp, m, r, sos=None):
    if sos is None or r % 2 == 1:
        return (m - 1) * sum(math.perm(m, b) * dp[r][b] for b in range(1, r // 2 + 1))
    return (m - 1) * sum(
        math.perm(m, b) * (dp[r][b] - (sos[r][b] if (r - b) % 2 == 0 else 0))
        for b in range(1, r // 2 + 1)
    )


def exact_cycle_finite_t_ok(dp, k, m, t, sos=None):
    """Exact integer-cleared check: (m)_k * (mt)^(k-1) > RHS(k, m, t)."""
    mt = m * t
    lhs = math.perm(m, k) * (mt ** (k - 1))
    # r = 0 contribution + sum_{r=2}^k
    rhs = math.perm(m, k)
    for r in range(2, k + 1):
        sm = S_mult_bound(dp, m, r, sos=sos if r == k else None)
        rhs += math.comb(k, r) * math.perm(m - r, k - r) * sm * ((mt + 1) ** (r - 1))
    # Non-simple closed rainbow walk error
    rhs += math.perm(m, k) * math.comb(k, 2) * (m * m) * (mt ** (k - 3)) * (mt + 1)
    return lhs > rhs


def min_t_cycle_exact(dp, k, m, sos=None):
    assert S_mult_bound(dp, m, k, sos=sos) < math.perm(m, k)
    lo, hi = 1, 10 ** 9
    while lo < hi:
        mid = (lo + hi) // 2
        if exact_cycle_finite_t_ok(dp, k, m, mid, sos=sos):
            hi = mid
        else:
            lo = mid + 1
    if lo > 1:
        assert not exact_cycle_finite_t_ok(dp, k, m, lo - 1, sos=sos)
    assert exact_cycle_finite_t_ok(dp, k, m, lo, sos=sos)
    return lo


def verify_stage2_finite_cycles():
    print("\n[2/5] Exact Integer-Cleared Finite-t_0 Cycle Resolution (k <= 400)", flush=True)
    t0 = time.time()
    dp = build_distinct_block_dp(400)
    sos = build_balanced_sos_dp(20)

    # New m = 2k - 5 onset pushed from 19 down to 13, verified through k = 24 (CkUniform.lean covers k >= 25)!
    for k in range(13, 25):
        m = 2 * k - 5
        t_min = min_t_cycle_exact(dp, k, m)
        if k == 13:
            assert t_min == 8303
        elif k == 14:
            assert t_min == 4945
        if k <= 18:
            print(f"  C_{k:2d} (m={m:2d}, 2k-5): exact t_0 = {t_min:,d} (n_0 = {m*t_min+1:,d}) [PASS]", flush=True)
    print("  Verified exact finite t_0 at m = 2k - 5 for ALL 13 <= k <= 24 [PASS]", flush=True)

    # Complete m = 2k - 6 closure for ALL k >= 15:
    # (a) Explicit exact finite-t_0 verification for ALL 15 <= k <= 26
    t_15_24 = None
    t_26_46 = None
    for k in range(15, 27):
        m = 2 * k - 6
        t_min = min_t_cycle_exact(dp, k, m)
        if k == 15:
            assert t_min == 9878
            t_15_24 = t_min
        elif k == 26:
            t_26_46 = t_min
    assert min_t_cycle_exact(dp, 16, 25) == 155039
    # (b) Exact pure-Fraction universal induction for ALL k >= 26 at m = 2k - 6:
    #     Since 1 + F(x) = 2 + (x - 1) exp(x) has strictly non-negative Taylor coefficients,
    #     for any 0 < z < 1: S_mult(m, k) / (m)_k <= ((m - 1) / C(m, k)) * (U^m / z^k)
    #     where U = 2 + (z - 1) * exp_lb(z) > 2 + (z - 1) * exp(z) (since z - 1 < 0 and exp_lb(z) < exp(z)).
    z_ind = Fraction(1, 2)
    U_ind = 2 + (z_ind - 1) * exp_lb_fraction(z_ind, terms=22)
    assert U_ind > 0
    K0 = 26
    m0 = 2 * K0 - 6
    R_K0 = Fraction(m0 - 1, math.comb(m0, K0)) * (U_ind ** m0) / (z_ind ** K0)
    assert R_K0 < Fraction(1, 1)
    # Ratio R(k+1)/R(k) = ((k+1)*(k-5) / ((2k-7)*(2k-4))) * (U_ind^2 / z_ind) < 1
    # <=> (4 - A)*k^2 + (4*A - 22)*k + (28 + 5*A) > 0 for all k >= K0, where A = U_ind^2 / z_ind
    A_ind = (U_ind * U_ind) / z_ind
    c2_ind = 4 - A_ind
    c1_ind = 4 * A_ind - 22
    c0_ind = 28 + 5 * A_ind
    assert c2_ind > 0
    assert 2 * c2_ind * K0 + c1_ind > 0
    assert c2_ind * K0 * K0 + c1_ind * K0 + c0_ind > 0
    print(
        f"  Complete m = 2k - 6 for ALL k >= 15: exact finite t_0 for 15 <= k <= 26 "
        f"(C_15(24) t_0={t_15_24:,d}, C_26(46) t_0={t_26_46:,d}) + pure-Fraction induction "
        f"R(26)={_fmt_frac(R_K0, 4)} < 1, R(k+1)/R(k) < 1 for ALL k >= 26 [PASS]",
        flush=True,
    )

    # Verify onsets for d = 2..10 (m = 2k - 3 - d)
    onsets = {}
    for k in range(6, 120):
        for m in range(k + 1, 2 * k - 3):
            if S_mult_bound(dp, m, k) < math.perm(m, k):
                d = (2 * k - 3) - m
                if d not in onsets:
                    onsets[d] = (k, m)
    expected_onsets = {2: (13, 21), 3: (15, 24), 4: (16, 25), 5: (18, 28), 6: (20, 31), 7: (22, 34), 8: (23, 35)}
    for d, pair in expected_onsets.items():
        assert onsets[d] == pair, f"d={d} expected {pair}, got {onsets[d]}"
    t_30 = min_t_cycle_exact(dp, 30, 45)
    assert t_30 == 266308
    print(f"  Onsets verified d=2..8: { {d: onsets[d][0] for d in range(2, 9)} }; C_30(45) t_0={t_30:,d} [PASS]", flush=True)

    # k = 400 minimal m and ratio < 1.41
    lo, hi = 401, 800
    while lo < hi:
        mid = (lo + hi) // 2
        if S_mult_bound(dp, mid, 400) < math.perm(mid, 400):
            hi = mid
        else:
            lo = mid + 1
    assert lo < 564 and Fraction(lo, 400) < Fraction(141, 100)
    print(f"  Exact k=400 spectral threshold: m_min={lo} (ratio = {Fraction(lo, 400)} = {_fmt_frac(Fraction(lo, 400), 4)} < 1.41) [PASS]", flush=True)

    # Balanced-Cut SOS spectral proofs for C_4 (m >= 6) and C_6 (m >= 10)
    t_c4_6 = min_t_cycle_exact(dp, 4, 6, sos=sos)
    t_c6_10 = min_t_cycle_exact(dp, 6, 10, sos=sos)
    assert exact_cycle_finite_t_ok(dp, 4, 7, 100, sos=sos)
    assert exact_cycle_finite_t_ok(dp, 6, 11, 2000, sos=sos)
    print(f"  Balanced-Cut SOS spectral proofs: C_4(m=6) t_0={t_c4_6:,d}, C_6(m=10) t_0={t_c6_10:,d} [PASS] ({time.time()-t0:.2f}s)", flush=True)
    return dp


def exp_lb_fraction(z, terms=22):
    """
    Exact rigorous rational LOWER bound on exp(z) for z > 0 via truncated positive Taylor series:
      sum_{j=0}^{terms-1} z^j / j! < exp(z).
    Because 0 < z < 1 implies (z - 1) < 0, multiplying (z - 1) by a LOWER bound on exp(z)
    yields a STRICT UPPER bound on 1 + F(z) = 2 + (z - 1) * exp(z).
    """
    assert 0 < z < 1
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for j in range(1, terms):
        term = term * z / j
        s += term
    return s


def verify_stage3_asymptotic_slope():
    print("\n[3/5] Exact Pure-Fraction Proof of Asymptotic Slope c_* < 1385/1000", flush=True)
    z = Fraction(7075, 10000)
    e_lb = exp_lb_fraction(z, terms=24)
    # Since z - 1 < 0 and e_lb < exp(z), rhs_val = 2 + (z - 1) * e_lb > 2 + (z - 1) * exp(z) (strict upper bound!)
    rhs_val = 2 + (z - 1) * e_lb
    assert rhs_val > 0
    # Compare (2 + (z-1)*e_lb)^277 / z^200  <  277^277 / (77^77 * 200^200)
    lhs_pow = (rhs_val ** 277) / (z ** 200)
    rhs_pow = Fraction(277 ** 277, (77 ** 77) * (200 ** 200))
    assert lhs_pow < rhs_pow
    gap_pct = (Fraction(1, 1) - lhs_pow / rhs_pow) * 100
    print(f"  Verified in pure Fraction at c = 277/200 (1.385), z = 7075/10000: gap margin = {_fmt_frac(gap_pct, 4)}% [PASS]", flush=True)


def verify_stage4_2regular_and_core(dp):
    print("\n[4/5] Exact Pure-Integer 2-Regular Disjoint-Cycle Theorems", flush=True)
    targets = [
        ("2C_8 (e=16)", [8, 8], 32),
        ("2C_10 (e=20)", [10, 10], 37),
        ("2C_15 (e=30)", [15, 15], 51),
        ("C_10+C_20 (e=30)", [10, 20], 51),
        ("3C_10 (e=30)", [10, 10, 10], 60),
        ("2C_25 (e=50)", [25, 25], 79),
        ("2C_35 (e=70)", [35, 35], 107),
    ]
    for label, cycs, exp_m in targets:
        e = sum(cycs)
        r = len(cycs)
        found_m = None
        for m in range(e, 3 * e + 20):
            lhs = math.perm(m, e)
            rhs = 0
            for mask in range(1, 1 << r):
                sI = sum(cycs[i] for i in range(r) if (mask >> i) & 1)
                cntI = mask.bit_count()
                term_I = math.perm(m - sI, e - sI) * ((m - 1) ** cntI) * sum(math.perm(m, b) * dp[sI][b] for b in range(1, sI // 2 + 1))
                rhs += term_I
            if lhs > rhs:
                found_m = m
                break
        assert found_m == exp_m, f"{label}: expected m={exp_m}, got {found_m}"
        # Exact integer-cleared finite-t_0 check (multiplying by (mt)^e):
        def fin_2reg_ok(t_val):
            mt = exp_m * t_val
            lhs_fin = math.perm(exp_m, e) * (mt ** e)
            rhs_fin = 0
            # 1) Main r_i = k_i terms for I nonempty, bounded via Distinct-Block Mobius
            for mask in range(1, 1 << r):
                sI = sum(cycs[i] for i in range(r) if (mask >> i) & 1)
                cntI = mask.bit_count()
                term_I = math.perm(exp_m - sI, e - sI) * ((exp_m - 1) ** cntI) * sum(
                    math.perm(exp_m, b) * dp[sI][b] for b in range(1, sI // 2 + 1)
                )
                rhs_fin += term_I * ((mt + 1) ** (sI - cntI)) * (mt ** (e - sI + cntI))
            # 2) Lower-order (r_1..r_r) != (k_1..k_r) terms (with r_i != 1 since Tr(Q_c)==0):
            #    Multiply exact per-cycle bounds, taking max over tuples (r_i) not all k_i:
            #    Using exact loop over r_i in {0, 2..k_i} (skipping all-k_i):
            #    Note for a given (r_1..r_r), bound sum_{distinct e-tup} <= (exp_m)_e * prod_i factor(r_i),
            #    where factor(0) = mt, factor(r_i >= 2) = C(k_i, r_i)*(exp_m - 1)*(mt + 1)*(mt)^{r_i - 1}, factor(k_i) = (mt)^k_i if omitted?
            #    Wait: for fixed (r_1..r_r) != (k_1..k_r): some cycle has r_i < k_i! We actually take factor(k_i) for r_i=k_i cycles:
            #    |Tr(Q_{cyc})| <= (exp_m - 1)*(mt + 1)*(mt)^{k_i - 1} in (mt)^{k_i} units! Wait:
            #    In units of (mt)^{k_i}, original (1/(mt))^{k_i - r_i} * |Tr(Q_{r_i})| * (mt)^{k_i} is:
            #      r_i == 0 -> mt
            #      r_i >= 2 -> C(k_i, r_i) * (exp_m - 1) * (mt + 1) * (mt)^{r_i - 1}
            def cyc_err_prod(i_c, has_lt, prod_val):
                if i_c == r:
                    return prod_val if has_lt else 0
                ki = cycs[i_c]
                # Case r_i == 0
                tot_c = cyc_err_prod(i_c + 1, True, prod_val * mt)
                # Case 2 <= r_i <= ki
                for ri in range(2, ki + 1):
                    f_ri = math.comb(ki, ri) * (exp_m - 1) * (mt + 1) * (mt ** (ri - 1))
                    tot_c += cyc_err_prod(i_c + 1, has_lt or (ri < ki), prod_val * f_ri)
                return tot_c
            rhs_fin += math.perm(exp_m, e) * cyc_err_prod(0, False, 1)
            # 3) Non-simple / cross-cycle vertex collisions:
            #    Any collision fixes two vertices equal -> (mt+1)/t^2 for that component/pair, and <= (mt+1)/t for other cycles
            rhs_fin += math.perm(exp_m, e) * math.comb(e, 2) * (exp_m ** e) * (t_val ** (e - r - 1)) * ((mt + 1) ** r)
            return lhs_fin > rhs_fin

        t_test = 10 ** 12
        assert fin_2reg_ok(t_test), f"Finite t={t_test} failed for {label}"
        # Find sharp threshold via binary search
        lo_t, hi_t = 1, t_test
        while lo_t < hi_t:
            mid_t = (lo_t + hi_t) // 2
            if fin_2reg_ok(mid_t):
                hi_t = mid_t
            else:
                lo_t = mid_t + 1
        print(f"  {label:18s}: exact spectral threshold m >= {found_m:3d} (ratio={_fmt_frac(Fraction(found_m, e), 4)} e, exact finite t_0 = {lo_t:,d}) [PASS]", flush=True)


def verify_stage5_expander_stability(dp):
    print("\n[5/5] Exact Pure-Fraction Spectral-Gap / Expander Stability Theorems", flush=True)
    # For open cycles (k, m): S_mult(m, k) * lam^{k-2} < (m)_k forces rainbow C_k whenever max_c ||Q_c||_op <= lam
    expander_cases = [
        (6, 6), (6, 7),
        (7, 7), (7, 8), (7, 9),
        (8, 11), (9, 13), (10, 15), (11, 17), (12, 19),
    ]
    for k, m in expander_cases:
        lhs = math.perm(m, k)
        sm = S_mult_bound(dp, m, k)
        lo, hi = 1, 999
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if sm * (mid ** (k - 2)) < lhs * (1000 ** (k - 2)):
                lo = mid
            else:
                hi = mid - 1
        lam = Fraction(lo, 1000)
        assert Fraction(sm, 1) * (lam ** (k - 2)) < lhs
        assert Fraction(sm, 1) * (Fraction(lo + 1, 1000) ** (k - 2)) >= lhs
        print(f"  C_{k:2d} (m={m:2d}): operator norm ||Q_c||_op <= {_fmt_frac(lam, 3)} forces rainbow C_{k} (sharp at 1e-3) [PASS]", flush=True)

    # Asymptotic m = k expander bound at lambda = 1/2:
    # Need (1/2) * (2 + (z0 - 1) * exp_lb(z0)) / z0 < 1 at z0 = 885/1000
    # (strict upper bound on (2 + (z0 - 1) * exp(z0)) / z0 since z0 - 1 < 0 and exp_lb(z0) < exp(z0))
    z0 = Fraction(885, 1000)
    e0_lb = exp_lb_fraction(z0, terms=26)
    base_ub = (2 + (z0 - 1) * e0_lb) / z0
    assert base_ub * Fraction(1, 2) < Fraction(1, 1)
    max_lam_asymp = Fraction(1, 1) / base_ub
    print(f"  Asymptotic m = k expander threshold: lambda_*(k, k) >= {_fmt_frac(max_lam_asymp, 5)} > 1/2 [PASS]", flush=True)


def main():
    t0 = time.time()
    print("[Zero-Float Verifier: Distinct-Block Spectral Mobius Theorem (Erdos #811)]", flush=True)
    verify_stage1_exact_finite_identities()
    dp = verify_stage2_finite_cycles()
    verify_stage3_asymptotic_slope()
    verify_stage4_2regular_and_core(dp)
    verify_stage5_expander_stability(dp)
    print(f"\nALL 5 SPECTRAL MOBIUS STAGES PASSED (0 floats, 0 external solvers) in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
