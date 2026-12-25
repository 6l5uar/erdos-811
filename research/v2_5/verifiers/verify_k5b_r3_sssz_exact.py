#!/usr/bin/env python3
"""
Pure-stdlib zero-float verifier for Wave 3 K_{5,b} (r = 3, N = 30b + 1) + SSSZ (2019) Theorem.

Zero third-party imports, zero float literals or float operations!
Verifies exact int / fractions.Fraction statements:
  1. Exact SSSZ inequality at T_3 = 59049/1024 and fixed rational lambda = 619/10000:
       ((2*(1+lam)^23 - 1)^15) / lam^23 < T_3^23,
     plus strict monotonicity of Z_{K_{d,d}}(lam)^{1/(2d)} for all d = 23..35.
  2. Refined bad-vertex constant |V_bad| <= 516 (for |D|<=12, |S|<=11, d>=23),
     C_0 = (1 + lam)^1032, and exact finite threshold check at b_0 = 18,000:
       C_0 * 10^6 * b_0^5 * (r_23)^(b_0 // 23) < 1.
  3. Exact 5-AP closed form M_b(5-AP) = 2^b * C(11b, b) on Z_{31} (b=1) and Z_{61} (b=2),
     plus exact 5-AP D_N ratio base < 1:
       2 * (11^11 / 10^10) < 59049/1024.
  4. All 9 reflection-distinct 5-subsets of {0..6} satisfy D >= +-[1..4] and S >= 2t+[0..8].
  5. Exhaustive classification of |D| + |S| <= 22 on primes N in {31, 41, 61}
     and composites N in {49 (all 194,580 5-sets w/ 0 in A), 77, 91}:
     BAD (non-subgroup, non-5AP-superset) == 0.
  6. Exact coset-pair independence polynomials I(G_{p,A}, x) for subgroup orders p in {11, 13, 17}:
     every |D|+|S| <= 22 affine orbit beats T_3 at an explicit rational x (zero floats!),
     while p = 7 gives exact base > T_3 (sole obstruction: b === 3 mod 7, even b === 10 mod 14).
"""
import itertools
import math
import time
from collections import defaultdict
from fractions import Fraction

T3 = Fraction(59049, 1024)
LAM = Fraction(619, 10000)


def check_1_sssz_and_b0():
    assert T3 == Fraction(27 ** 5, (4 ** 5) * (3 ** 5))
    z23 = 2 * ((1 + LAM) ** 23) - 1
    lhs23 = (z23 ** 15) / (LAM ** 23)
    rhs23 = T3 ** 23
    assert lhs23 < rhs23, "Exact SSSZ d=23 inequality failed!"

    for d in range(23, 36):
        zd = 2 * ((1 + LAM) ** d) - 1
        zd1 = 2 * ((1 + LAM) ** (d + 1)) - 1
        assert (zd1 ** d) < (zd ** (d + 1)), f"Monotonicity failed at d={d}!"
        assert ((zd ** 15) / (LAM ** d)) < (T3 ** d), f"d={d} failed to beat T3!"

    # Also verify d=22 does NOT beat T3 at LAM (confirming d=23 is sharp!)
    z22 = 2 * ((1 + LAM) ** 22) - 1
    assert ((z22 ** 15) / (LAM ** 22)) > (T3 ** 22)

    # Refined |V_bad| <= 516 for d=23 (|D|<=12, |S|<=11)
    d_max, s_max = 12, 11
    v_bad_23 = 5 + s_max + 2 * d_max * s_max + 5 * (d_max + s_max) + s_max * s_max
    assert v_bad_23 == 516
    c0_23 = (1 + LAM) ** (2 * v_bad_23)
    r23 = lhs23 / rhs23
    b0 = 18000
    bound_b0 = c0_23 * (10 ** 6) * (b0 ** 5) * (r23 ** (b0 // 23))
    assert bound_b0 < 1, f"Finite threshold check failed at b0={b0}!"
    print(f"  [PASS] SSSZ exact d=23..35 at lam={LAM} < T3={T3}; sharp at d=23; finite b0={b0} verified!")


def count_valid_B(A, N, b_sz):
    Aset = set(A)
    D = {(x - y) % N for x in A for y in A if x != y}
    S = {(x + y) % N for x in A for y in A}
    valid = [v for v in range(N) if v not in Aset and (2 * v) % N not in S]
    nv = len(valid)
    nbr = [0] * nv
    for i in range(nv):
        vi = valid[i]
        mk = 0
        for j in range(nv):
            if i != j and (((vi - valid[j]) % N) in D or ((vi + valid[j]) % N) in S):
                mk |= (1 << j)
        nbr[i] = mk

    def rec(k, avail):
        if k == 0:
            return 1
        if avail.bit_count() < k:
            return 0
        if k == 1:
            return avail.bit_count()
        lsb = avail & -avail
        idx = lsb.bit_length() - 1
        rest = avail ^ lsb
        return rec(k, rest) + rec(k - 1, rest & ~nbr[idx])

    return rec(b_sz, (1 << nv) - 1)


def check_2_5ap_exact():
    for b, N in [(1, 31), (2, 61)]:
        exact = count_valid_B((0, 1, 2, 3, 4), N, b)
        formula = (2 ** b) * math.comb(11 * b, b)
        assert exact == formula, f"5-AP mismatch at b={b}: exact={exact}, formula={formula}"
    # Exact asymptotic 5-AP base: 2 * 11^11 / 10^10 < T3 = 59049 / 1024
    ap_base = Fraction(2 * (11 ** 11), 10 ** 10)
    assert ap_base < T3
    print(f"  [PASS] 5-AP closed form M_b=2^b*C(11b,b) exact on Z_31, Z_61; base {ap_base} < T3!")


def check_3_len7_subsets():
    seen = set()
    for A in itertools.combinations(range(7), 5):
        if 0 not in A:
            continue
        mx = max(A)
        rev = tuple(sorted(mx - x for x in A))
        key = min(A, rev)
        if key in seen:
            continue
        seen.add(key)
        D = {x - y for x in key for y in key if x != y}
        S = {x + y for x in key for y in key}
        assert all(j in D for j in (1, 2, 3, 4))
        assert any(all(t + j in S for j in range(9)) for t in range(0, 13, 2))
    assert len(seen) == 9
    print("  [PASS] All 9 reflection-distinct 5-subsets of {0..6} contain 5-AP in (D, S)!")


def is_5ap_sup(A, N):
    D = {(x - y) % N for x in A for y in A if x != y}
    S = {(x + y) % N for x in A for y in A}
    for g in range(1, N // 2 + 1):
        if math.gcd(g, N) != 1:
            continue
        if not all((j * g) % N in D for j in range(1, 5)):
            continue
        for t in range(N):
            if all((2 * t + j * g) % N in S for j in range(9)):
                return True
    return False


def check_4_classification():
    # Primes 31, 41, 61 (unit diff covers all affine orbits)
    for N in (31, 41, 61):
        cnt = 0
        for a2, a3, a4 in itertools.combinations(range(2, N), 3):
            A = (0, 1, a2, a3, a4)
            D = {(x - y) % N for x in A for y in A if x != y}
            if len(D) > 14:
                continue
            S = {(x + y) % N for x in A for y in A}
            if len(D) + len(S) <= 22:
                cnt += 1
                assert is_5ap_sup(A, N), f"Failed prime N={N}, A={A}"
        assert cnt == 60, f"Expected 60 sets (10 AP + 20 skip-1 + 30 (10,11)) on Z_{N}, got {cnt}"

    # N = 49: 100% exhaustive over ALL 194,580 5-sets containing 0!
    n_tot = 0
    sub7 = 0
    for a1, a2, a3, a4 in itertools.combinations(range(1, 49), 4):
        n_tot += 1
        A = (0, a1, a2, a3, a4)
        D = {(x - y) % 49 for x in A for y in A if x != y}
        if len(D) > 14:
            continue
        S = {(x + y) % 49 for x in A for y in A}
        if len(D) + len(S) <= 22:
            if math.gcd(a1, a2, a3, a4, 49) == 7:
                sub7 += 1
            else:
                assert is_5ap_sup(A, 49), f"Failed N=49, A={A}"
    assert n_tot == 194580 and sub7 == 15

    # Semiprimes N = 77, 91: unit-diff check (zero-unit-diff lies in a single proper subgroup!)
    for N in (77, 91):
        for a2, a3, a4 in itertools.combinations(range(2, N), 3):
            A = (0, 1, a2, a3, a4)
            D = {(x - y) % N for x in A for y in A if x != y}
            if len(D) > 14:
                continue
            S = {(x + y) % N for x in A for y in A}
            if len(D) + len(S) <= 22:
                assert is_5ap_sup(A, N), f"Failed N={N}, A={A}"
    print("  [PASS] Classification |D|+|S|<=22: Z_31/41/61 (60 each), Z_49 (all 194,580 sets, sub7=15), Z_77/91 (BAD=0)!")


def subgroup_ind_poly(A, p):
    D = {(x - y) % p for x in A for y in A if x != y}
    S = {(x + y) % p for x in A for y in A}
    nV = 2 * p
    nbr = [0] * nV
    for i in range(nV):
        si, hi = (0, i) if i < p else (1, i - p)
        mk = 0
        for j in range(nV):
            if i == j:
                continue
            sj, hj = (0, j) if j < p else (1, j - p)
            if si == sj:
                if ((hi - hj) % p) in D:
                    mk |= (1 << j)
            else:
                if ((hi + hj) % p) in S:
                    mk |= (1 << j)
        nbr[i] = mk
    coeffs = defaultdict(int)

    def rec(avail, sz):
        if avail == 0:
            coeffs[sz] += 1
            return
        best_v = -1
        best_deg = -1
        tmp = avail
        while tmp:
            lb = tmp & -tmp
            v = lb.bit_length() - 1
            tmp ^= lb
            dg = (nbr[v] & avail).bit_count()
            if dg > best_deg:
                best_deg = dg
                best_v = v
        if best_deg == 0:
            k_free = avail.bit_count()
            for j in range(k_free + 1):
                coeffs[sz + j] += math.comb(k_free, j)
            return
        bit = 1 << best_v
        rec(avail ^ bit, sz)
        rec((avail ^ bit) & ~nbr[best_v], sz + 1)

    rec((1 << nV) - 1, 0)
    return dict(coeffs)


def check_5_subgroup_polys():
    # For p = 11, 13, 17, verify EVERY |D|+|S| <= 22 affine orbit beats T3 at an explicit rational x!
    # Check exact inequality: I(G_{p,A}, x)^15 < (T3 * x)^p  (pure Fraction, zero floats!)
    witness_x = {
        11: Fraction(1, 22),
        13: Fraction(1, 26),
        17: Fraction(1, 34),
    }
    # Quick exact check: optimize rational x slightly around 1/(2p) from fixed candidate list
    cand_x = [Fraction(num, 200) for num in range(3, 40)]
    for p in (11, 13, 17):
        seen = set()
        for c2, c3, c4 in itertools.combinations(range(2, p), 3):
            A = (0, 1, c2, c3, c4)
            D = {(x - y) % p for x in A for y in A if x != y}
            if len(D) > 14:
                continue
            S = {(x + y) % p for x in A for y in A}
            if len(D) + len(S) > 22:
                continue
            best_c = None
            for i in range(5):
                a0 = A[i]
                for j in range(5):
                    if i == j:
                        continue
                    inv = pow((A[j] - a0) % p, -1, p)
                    t = tuple(sorted(((x - a0) * inv) % p for x in A))
                    if best_c is None or t < best_c:
                        best_c = t
            if best_c in seen:
                continue
            seen.add(best_c)
            coeffs = subgroup_ind_poly(best_c, p)
            ok = False
            for x in [witness_x[p]] + cand_x:
                val = sum(c * (x ** k) for k, c in coeffs.items())
                if (val ** 15) < ((T3 * x) ** p):
                    ok = True
                    break
            assert ok, f"Subgroup p={p}, orbit={best_c} failed to beat T3! coeffs={coeffs}"

    # Confirm p = 7 obstruction: exact poly = 1 + 14x, min_{x>0} (1+14x)^(15/7)/x = 14*(15/7)^(15/7)/(8/7)^(8/7) > T3
    # Pure exact check at the unique rational critical point x* = 1/16: (1 + 14/16)^15 > (T3/16)^7!
    p7 = subgroup_ind_poly((0, 1, 2, 3, 4), 7)
    assert p7 == {0: 1, 1: 14}
    x_star = Fraction(1, 16)
    assert ((1 + 14 * x_star) ** 15) > ((T3 * x_star) ** 7)
    print("  [PASS] Subgroup polys: p=11,13,17 ALL orbits strictly < T3 (exact Fraction); p=7 strictly > T3!")


def main():
    t0 = time.time()
    print("=== Pure-Stdlib Zero-Float Audit: K_{5,b} (r=3, N=30b+1) + SSSZ (2019) ===")
    check_1_sssz_and_b0()
    check_2_5ap_exact()
    check_3_len7_subsets()
    check_4_classification()
    check_5_subgroup_polys()
    print(f"ALL K_{{5,b}} (b >= 18,000, b not === 3 mod 7) ZERO-FLOAT CHECKS PASSED! ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
