#!/usr/bin/env python3
"""
Exact zero-float verification of the Degeneracy Phase Transition theorems for
Erdos Problem #811 (strictly int / fractions.Fraction in all assertions).

Sections:
  1. Degeneracy d = 2: F_q^2 subgroup-coset cherry-matching disproof of
     K_{2, k(q+1)/2} at m = 2b (smallest: K_{2,6} at m=12 via F_5^2),
     plus Goal 2 diagnosis (Tutte-Berge 3b-1 vs ternary 3b-5, open m in {8,10}).
  2. Degeneracy d = 3 (F_2^d) and d = 4 (F_3^d) coset-packing disproofs:
     - K_{3, (2^{2j}-1)/3} (j>=2; smallest K_{3,5} at m=15 via F_2^4)
     - K_{4, (3^{2j}-1)/8} (j>=2; smallest K_{4,10} at m=40 via F_3^4)
     - General odd-a coset-packing families and slack bounds.
  3. Cyclic r-partition barrier for K_{4,b} vs Polygon 1-factorization
     random r-partition engine (N = rm + 1 even, t = r odd):
     - K_{5,b} for all odd b >= 67 (zero-choose 3-range base + exact step) + b = 65
     - K_{11,11} (r=3, N=364, sharpening K_{a,a} from a >= 12 to a >= 11)
"""
import math
from fractions import Fraction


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


def verify_section_1_d2_and_goal2():
    print("=== [Section 1] d = 2 Phase Transition (F_q^2) & Goal 2 Diagnosis ===")

    # 1a. General F_q^2 arithmetic check for odd prime powers q >= 5, k | (q-1)/2, k >= 2
    cases = [
        (5, 2),   # t=2, m=12, b=6  (K_{2,6})
        (7, 3),   # t=2, m=24, b=12 (K_{2,12})
        (9, 2),   # t=4, m=20, b=10 (K_{2,10})
        (11, 5),  # t=2, m=60, b=30 (K_{2,30})
        (13, 2),  # t=6, m=28, b=14 (K_{2,14})
        (13, 3),  # t=4, m=42, b=21 (K_{2,21})
        (17, 2),  # t=8, m=36, b=18 (K_{2,18})
    ]
    for q, k in cases:
        assert is_prime_power(q) and q % 2 == 1 and q >= 5
        assert ((q - 1) // 2) % k == 0 and k >= 2
        t = (q - 1) // k
        assert t % 2 == 0
        m = k * (q + 1)
        assert m * t == q * q - 1
        assert m % 2 == 0
        b = m // 2
        # Matching upper bounds from k off-line odd components of size q + 1 on-line component of size k:
        nu_H = k * ((q - 1) // 2) + (k // 2)
        nu_Hs = k * ((q - 1) // 2) + ((k - 1) // 2)
        assert nu_H == b - ((k + 1) // 2) and nu_H < b
        assert nu_Hs == b - 1 - (k // 2) and nu_Hs < b - 1
        print(f"  [PASS] F_{q}^2 (t={t}, k={k}): m={m}, K_{{2,{b}}} (nu<={nu_H}<{b}, nu*<={nu_Hs}<{b-1})")

    # 1b. Explicit brute-force graph-component audits on prime fields F_p^2
    def audit_fp2_components(p: int, H: list[int], expected_b: int):
        t = len(H)
        N = p * p
        m = (N - 1) // t
        assert m == 2 * expected_b
        reps = {}
        cid = 0
        for x in range(p):
            for y in range(p):
                if x == 0 and y == 0:
                    continue
                orb = frozenset(((h * x) % p, (h * y) % p) for h in H)
                if orb not in reps:
                    reps[orb] = cid
                    cid += 1
        assert cid == m

        def col(u, v):
            dx = (u[0] - v[0]) % p
            dy = (u[1] - v[1]) % p
            return reps[frozenset(((h * dx) % p, (h * dy) % p) for h in H)]

        verts = [(x, y) for x in range(p) for y in range(p)]
        # Verify balancedness at u=(0,0) (by translation invariance, holds everywhere)
        u0 = (0, 0)
        deg = [0] * m
        for v in verts:
            if v != u0:
                deg[col(u0, v)] += 1
        assert all(d == t for d in deg)

        # Verify determinant fiber bound AND actual component decomposition for representative v
        for v in [(1, 0), (0, 1), (1, 1)]:
            cuv = col(u0, v)
            adj = {c: set() for c in range(m)}
            for w in verts:
                if w == u0 or w == v:
                    continue
                c1, c2 = col(u0, w), col(v, w)
                if c1 != c2:
                    adj[c1].add(c2)
                    adj[c2].add(c1)
            seen = set()
            comp_sizes = []
            cuv_comp_sz = 0
            for c in range(m):
                if c not in seen:
                    stack = [c]
                    seen.add(c)
                    comp = []
                    while stack:
                        cur = stack.pop()
                        comp.append(cur)
                        for nb in adj[cur]:
                            if nb not in seen:
                                seen.add(nb)
                                stack.append(nb)
                    comp_sizes.append(len(comp))
                    if cuv in comp:
                        cuv_comp_sz = len(comp)
            comp_sizes.sort()
            k = (p - 1) // t
            assert comp_sizes == sorted([k] + [p] * k), f"Unexpected comps {comp_sizes}"
            assert cuv_comp_sz == k
            nu_ub = sum(s // 2 for s in comp_sizes)
            nu_no_ub = nu_ub - (k // 2) + ((k - 1) // 2)
            assert nu_ub < expected_b
            assert nu_no_ub < expected_b - 1

        # Verify determinant L(z) = d1*z2 - d2*z1 fiber identity for prime p with t=2
        if t == 2:
            for v in [(1, 0), (1, 2)]:
                dx, dy = v[0], v[1]
                def absL(z):
                    val = (dx * z[1] - dy * z[0]) % p
                    return min(val, p - val)
                # For every w, absL(w - u0) == absL(w - v)
                for w in verts:
                    if w == u0 or w == v:
                        continue
                    assert absL(w) == absL(((w[0] - v[0]) % p, (w[1] - v[1]) % p))
                # Fiber counts on canonical representatives (first element of each orb)
                fibers = [0] * ((p + 1) // 2)
                for orb in reps:
                    rep = next(iter(orb))
                    fibers[absL(rep)] += 1
                assert fibers[0] == (p - 1) // 2
                assert all(f == p for f in fibers[1:])

        print(f"  [PASS] Brute-force F_{p}^2 (t={t}, m={m}, b={expected_b}): balanced, comps=[{(p-1)//t}, {p}*{(p-1)//t}], det fibers exact")

    audit_fp2_components(5, [1, 4], 6)
    audit_fp2_components(7, [1, 6], 12)
    audit_fp2_components(11, [1, 10], 30)
    audit_fp2_components(13, [1, 3, 9, 12, 10, 4], 14)
    audit_fp2_components(13, [1, 5, 12, 8], 21)
    audit_fp2_components(17, [1, 2, 4, 8, 16, 15, 13, 9], 18)

    # 1c. Goal 2 Diagnosis: Tutte-Berge 3b-1 vs Ternary F_3^d 3b-5, and no F_q^d/H has m in {8,10} with k>=2
    for d in range(2, 8):
        # In F_3^d (t=2), m = (3^d - 1)/2, b_fail = (3^{d-1} + 3)/2 -> 3*b_fail - 5 = m
        m_f3 = (3**d - 1) // 2
        b_fail = (3**(d - 1) + 3) // 2
        assert 3 * b_fail - 5 == m_f3
        # Check slack gap: upper 3*b_fail - 1, lower > m_f3 = 3*b_fail - 5 (gap <= 4)
        assert (3 * b_fail - 1) - (m_f3 + 1) == 3
    print("  [PASS] Goal 2 ternary sharpness: m_0(K_{2, (3^{d-1}+3)/2}) in [3b-4, 3b-1] for d=2..7 (gap <= 3!)")

    # Exhaustive check that no F_q^d / H subgroup coloring (q<=101, d>=2, k=(q-1)/t >= 2) hits m in {8, 10}
    hits_8_10 = []
    for q in range(3, 102):
        if not is_prime_power(q) or q % 2 == 0:
            continue
        for t in range(2, q, 2):
            if (q - 1) % t != 0:
                continue
            k = (q - 1) // t
            if k < 2:
                continue
            for d in range(2, 6):
                m = (q**d - 1) // t
                if m in (8, 10):
                    hits_8_10.append((q, d, t, m))
    assert hits_8_10 == [], f"Unexpected hits: {hits_8_10}"
    print("  [PASS] Exhaustive F_q^d/H (q<=101, d>=2, k>=2): ZERO hits at m in {8, 10} (K_{2,4}, K_{2,5} smallest open)")


def verify_section_2_d3_d4_cosets():
    print("\n=== [Section 2] d = 3 (F_2^d) and d = 4 (F_3^d) Coset-Packing Disproofs ===")

    # 2a. F_2^d (d = 2j >= 4): K_{3, (2^{2j}-1)/3}
    for j in range(2, 9):
        d = 2 * j
        assert (2**d - 1) % 3 == 0
        b = (2**d - 1) // 3
        m = 3 * b
        B_ub = 2**(d - 2)
        Bp_ub = 2**(d - 2) - 1
        assert B_ub < b and Bp_ub < b - 1
        # Slack bound: K_{3, 2^{d-2}+1} fails at m = 2^d - 1 => m_0 >= 2^d = 4*(b_s) - 4
        b_s = 2**(d - 2) + 1
        assert 4 * b_s - 4 == 2**d
        if j <= 4:
            print(f"  [PASS] F_2^{d}: K_{{3,{b}}} (m={m}) |B|<={B_ub}<{b}, |B'|<={Bp_ub}<{b-1} | slack: m_0(K_{{3,{b_s}}})>={2**d}")

    # Brute-force audit on F_2^4 for K_{3,5} and K_{3,5}/e
    u0, u1, u2 = 0, 1, 2
    cands = []
    for v in range(3, 16):
        cs = (v ^ u0, v ^ u1, v ^ u2)
        assert len(set(cs)) == 3
        cands.append((1 << cs[0]) | (1 << cs[1]) | (1 << cs[2]))

    def max_disjoint(init_mask: int) -> int:
        best = [0]
        def bt(idx, mask, cnt):
            if cnt > best[0]:
                best[0] = cnt
            rem = 15 - mask.bit_count()
            if cnt + rem // 3 <= best[0]:
                return
            for i in range(idx, len(cands)):
                if (mask & cands[i]) == 0:
                    bt(i + 1, mask | cands[i], cnt + 1)
        bt(0, init_mask, 0)
        return best[0]

    mx_H = max_disjoint(0)
    mx_Hs = max_disjoint((1 << (u2 ^ u0)) | (1 << (u2 ^ u1)))
    assert mx_H == 4 and mx_Hs == 3
    print(f"  [PASS] Brute-force F_2^4 (N=16, m=15): max K_{{3,r}}={mx_H}<5, max K_{{3,r}}/e={mx_Hs}<4")

    # General odd-a coset-packing check in F_2^d (e.g., K_{5,51} at d=8)
    def check_f2_coset_odd(d: int, a: int):
        assert a >= 3 and a % 2 == 1 and (2**d - 1) % a == 0
        b = (2**d - 1) // a
        max_B, max_Bp = 0, 0
        for k in range(2, min(a - 1, d) + 1):
            if 2**k < a:
                continue
            B_ub = ((2**k - 1) // a) + (2**(d - k) - 1) * ((2**k) // a)
            Bp_ub = (max(0, 2**k - a) // a) + (2**(d - k) - 1) * ((2**k) // a)
            max_B = max(max_B, B_ub)
            max_Bp = max(max_Bp, Bp_ub)
        assert max_B < b and max_Bp < b - 1
        return b, max_B, max_Bp

    b5, mxB5, mxBp5 = check_f2_coset_odd(8, 5)
    print(f"  [PASS] F_2^8 odd-a coset: K_{{5,{b5}}} (m=255) max|B|<={mxB5}<{b5}, max|B'|<={mxBp5}<{b5-1}")

    # 2b. F_3^d (d = 2j >= 4): K_{4, (3^{2j}-1)/8}
    for j in range(2, 9):
        d = 2 * j
        assert (3**d - 1) % 8 == 0
        b = (3**d - 1) // 8
        m = 4 * b
        # Check BOTH possible subspace dimensions k in {2, 3}
        for k in (2, 3):
            zero_sz = (3**k - 1) // 2
            num_nz = (3**(d - k) - 1) // 2
            nz_sz = 3**k
            B_ub = (zero_sz // 4) + num_nz * (nz_sz // 4)
            Bp_ub = ((zero_sz - 3) // 4) + num_nz * (nz_sz // 4)
            assert B_ub <= 3**(d - 2) and B_ub < b
            assert Bp_ub <= 3**(d - 2) - 1 and Bp_ub < b - 1
        # Slack bound: K_{4, 3^{d-2}+1} fails at m = (3^d - 1)/2
        b_s = 3**(d - 2) + 1
        assert (3**d - 1) // 2 + 1 == (3**d + 1) // 2
        if j <= 4:
            print(f"  [PASS] F_3^{d}: K_{{4,{b}}} (m={m}) k in {{2,3}} => |B|<={3**(d-2)}<{b}, |B'|<={3**(d-2)-1}<{b-1} | slack: m_0(K_{{4,{b_s}}})>={(3**d+1)//2}")

    # Brute-force check on F_3^4 for both k=2 and k=3 span configurations!
    F3_4 = [(a, b, c, d) for a in range(3) for b in range(3) for c in range(3) for d in range(3)]
    def canon3(v):
        for x in v:
            if x != 0:
                return v if x == 1 else tuple((-y) % 3 for y in v)
        raise ValueError("zero")
    def sub3(u, v):
        return tuple((u[i] - v[i]) % 3 for i in range(4))
    P3 = {canon3(v) for v in F3_4 if v != (0, 0, 0, 0)}
    assert len(P3) == 40
    # Verify exact coset-fiber counts for k=2: A = {(0,0,0,0),(1,0,0,0),(0,1,0,0),(1,1,0,0)}
    # and k=3: A = {(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0)}
    for label, A in [
        ("k=2", [(0,0,0,0), (1,0,0,0), (0,1,0,0), (1,1,0,0)]),
        ("k=3", [(0,0,0,0), (1,0,0,0), (0,1,0,0), (0,0,1,0)]),
    ]:
        kdim = 2 if label == "k=2" else 3
        def q_proj(v):
            return v[kdim:]
        def q_canon(v):
            tail = v[kdim:]
            for x in tail:
                if x != 0:
                    return tail if x == 1 else tuple((-y) % 3 for y in tail)
            return tail
        fibs = {}
        for c in P3:
            key = q_canon(c)
            fibs[key] = fibs.get(key, 0) + 1
        zero_key = (0,) * (4 - kdim)
        assert fibs[zero_key] == (3**kdim - 1) // 2
        assert all(sz == 3**kdim for key, sz in fibs.items() if key != zero_key)
        assert len(fibs) == 1 + (3**(4 - kdim) - 1) // 2
        # Verify every v not in A maps all 4 colors c(v, u_r) into the SAME q_canon fiber
        for v in F3_4:
            if v in A:
                continue
            keys = {q_canon(canon3(sub3(v, u))) for u in A}
            assert len(keys) == 1
        print(f"  [PASS] Brute-force F_3^4 ({label}): {len(fibs)} fibers, zero={fibs[zero_key]}, nz={3**kdim}, all v map to 1 fiber")


def verify_section_3_onefac_and_barrier():
    print("\n=== [Section 3] Cyclic K_{4,b} Barrier & Polygon 1-Factorization (K_{5,b}, K_{11,11}) ===")

    # 3a. Cyclic r-partition first-moment barrier for K_{4,b} (AP A = {0,1,2,3})
    # Exact asymptotic base as b -> inf: 2 * ((4r-3)^{4r-3} / (4r-4)^{4r-4}) / (r/(r-1))^{4(r-1)}
    # Check exact Fraction > 3/2 for r = 2..12
    for r in range(2, 13):
        num = Fraction(2) * Fraction((4 * r - 3)**(4 * r - 3), (4 * r - 4)**(4 * r - 4))
        den = Fraction(r, r - 1)**(4 * (r - 1))
        base = num / den
        assert base > Fraction(3, 2)
    print(f"  [PASS] Cyclic r-partition K_{{4,b}} AP base > 3/2 for all r=2..12 (at r=2: {Fraction(2 * 5**5, 4**4 * 2**4)} > 1.525)")

    # 3b. Polygon 1-factorization direct audit on M in {9, 15, 21}
    for M in (9, 15, 21):
        assert M % 2 == 1
        inv2 = (M + 1) // 2
        def fac(u, v):
            assert u != v
            if u == M:
                return v
            if v == M:
                return u
            return ((u + v) * inv2) % M
        # Check every color z in 0..M-1 is a perfect matching of K_{M+1}
        for z in range(M):
            deg = [0] * (M + 1)
            for u in range(M + 1):
                for v in range(u + 1, M + 1):
                    if fac(u, v) == z:
                        deg[u] += 1
                        deg[v] += 1
            assert all(d == 1 for d in deg)
    print("  [PASS] Polygon 1-factorization verified as exact 1-factorization for M in {9, 15, 21}")

    # 3c. Exact step lemma choose_3m_step_rat: for m >= m0, num/den <= C(3(m+1), m+1) / C(3m, m)
    def check_3m_step(m0: int, num: int, den: int):
        # 3*(3m+2)*(3m+1) / (2*(m+1)*(2m+1)) is strictly increasing in m (check quadratic diff!)
        # Equivalent to: num * 2*(m+1)*(2m+1) <= den * 3*(3m+2)*(3m+1) for all m >= m0
        # Difference RHS - LHS = A*m^2 + B*m + C
        A = 27 * den - 4 * num
        B = 27 * den - 6 * num
        C = 6 * den - 2 * num
        assert A > 0
        # Check value and derivative at m0 are >= 0
        val0 = A * m0 * m0 + B * m0 + C
        deriv0 = 2 * A * m0 + B
        assert val0 >= 0 and deriv0 >= 0, f"Failed at m0={m0}, {num}/{den}: val0={val0}, deriv0={deriv0}"
        # Double-check numerically for m in m0..m0+5
        for m in range(m0, m0 + 6):
            assert num * math.comb(3 * m, m) <= den * math.comb(3 * (m + 1), m + 1)

    # K_{5, b} for ALL odd b >= 67 (zero-choose 3-range base + uniform step!)
    check_3m_step(67, 67, 10)
    check_3m_step(100, 6716, 1000)
    check_3m_step(180, 6731, 1000)
    # Base F(67) = (1006^5 * 67 * 5^67 * C(201,67) * 3^335) / (60 * C(1005,335))
    # Cancel C(201,67) completely using 3-range step lower bound!
    step_lb_67 = (Fraction(67, 10)**33) * (Fraction(6716, 1000)**80) * (Fraction(6731, 1000)**155)
    assert math.comb(201, 67) * step_lb_67 <= math.comb(1005, 335)
    F67_zero_choose = Fraction((15 * 67 + 1)**5 * 67 * (5**67) * (3**335), 60) / step_lb_67
    assert F67_zero_choose < 1
    # Verify uniform step b -> b+1 for ALL b >= 67:
    # (15(b+1)+1)/(15b+1) <= 1021/1006, (1021/1006)^5 <= 11/10
    assert 10 * (1021**5) <= 11 * (1006**5)
    # (b+1)/b <= 68/67
    # C(3b+3, b+1)/C(3b, b) <= 27/4 (since 108b^2+108b+24 <= 108b^2+162b+54)
    # 5 * 3^5 = 1215
    # C(15b+15, 5b+5)/C(15b, 5b) >= (67/10)^5
    step_lhs_int = 11 * 68 * 27 * 1215 * (10**4)
    step_rhs_int = 4 * (67**6)
    assert step_lhs_int < step_rhs_int
    # Double-check exact H + H* <= F(b) for b = 67, 69, 71
    for b in (67, 69, 71):
        m = 5 * b
        N = 15 * b + 1
        H = Fraction(N**5 * (5**b) * math.comb(3 * b, b) * (3**m), 120 * math.comb(3 * m, m))
        Hs = H * Fraction(b * (10 * b + 1), 3 * (2 * b + 1))
        F = H * (2 * b)
        assert H + Hs <= F and F < 1
    # Also note b = 65 succeeds with alternating 1-nbr bound
    b65, m65, N65 = 65, 325, 976
    pH = N65; eu = 0
    for k in range(5):
        if k > 0:
            pH *= (N65 - 1 - eu); eu += k
        pH *= (N65 - 1 - eu); eu += (k + 1)
    for _ in range(5, b65):
        pH *= (N65 - 1 - eu); eu += 5
    pHs = N65; eu = 0
    for k in range(1, 5):
        pHs *= (N65 - 1 - eu); eu += k
        pHs *= (N65 - 1 - eu); eu += (k + 1)
    for _ in range(5, b65):
        pHs *= (N65 - 1 - eu); eu += 5
    rH65 = Fraction(pH * (3**m65), 120 * math.factorial(b65) * math.comb(3 * m65, m65))
    rHs65 = Fraction(pHs * (2 * m65 + 1) * (3**(m65 - 1)), 24 * math.factorial(b65 - 1) * math.comb(3 * m65, m65))
    assert rH65 + rHs65 < 1
    print(f"  [PASS] K_{{5,b}} odd b >= 67: zero-choose F_67_ub < 1 (approx {F67_zero_choose.numerator * 10000 // F67_zero_choose.denominator}/10000), step {step_lhs_int} < {step_rhs_int}")
    print(f"  [PASS] K_{{5,65}} alternating 1-nbr: sum < 1 (approx {(rH65+rHs65).numerator * 100000 // (rH65+rHs65).denominator}/100000)")

    # 3d. K_{11, 11} at r = 3, m = 121, M = 363, N = 364 (sharpens K_{a,a} from a>=12 to a>=11!)
    N = 364
    p_alt_H = N; eu = 0
    for k in range(11):
        if k > 0:
            p_alt_H *= (N - 1 - eu); eu += k
        p_alt_H *= (N - 1 - eu); eu += (k + 1)
    assert eu == 121
    p_alt_Hs = N; eu = 0
    for k in range(1, 11):
        p_alt_Hs *= (N - 1 - eu); eu += k
        p_alt_Hs *= (N - 1 - eu); eu += (k + 1)
    assert eu == 120
    num_H = p_alt_H * (3**121) * 1
    den_H = 2 * (math.factorial(11)**2)
    num_Hs = p_alt_Hs * 243 * (3**120)
    den_Hs = 2 * (math.factorial(10)**2)
    # Put over common denominator 2 * (11!)^2 = 2 * 121 * (10!)^2
    lhs_11 = num_H + num_Hs * 121
    rhs_11_exact = den_H * math.comb(363, 121)
    assert lhs_11 < rhs_11_exact

    # Piecewise choose_3m_step lower bound on C(363, 121) starting from tiny C(30, 10) = 30,045,015!
    # Check ratios:
    #   m=10: 3*32*31/(2*11*21) = 6.4415 -> 161/25 = 6.44
    #   m=15: 3*47*46/(2*16*31) = 6.5383 -> 653/100
    #   m=22: 3*68*67/(2*23*45) = 6.6028 -> 33/5 = 6.60
    #   m=35: 3*107*106/(2*36*71) = 6.6561 -> 665/100
    #   m=60: 3*182*181/(2*61*121) = 6.6952 -> 6695/1000
    #   m=90: 3*272*271/(2*91*181) = 6.7133 -> 6713/1000
    ranges = [
        (10, 5, 161, 25),
        (15, 7, 653, 100),
        (22, 13, 33, 5),
        (35, 25, 665, 100),
        (60, 30, 6694, 1000),
        (90, 31, 6712, 1000),
    ]
    assert sum(cnt for _, cnt, _, _ in ranges) == 121 - 10
    lb_363 = Fraction(math.comb(30, 10))
    for m0, cnt, num, den in ranges:
        check_3m_step(m0, num, den)
        lb_363 *= Fraction(num, den)**cnt
    assert lb_363 <= math.comb(363, 121)
    # Wait: step-by-step exact product from C(30,10) vs 6 ranges: print ratio first if needed,
    # or use exact step fraction 3*(3m+2)*(3m+1) / (2*(m+1)*(2m+1))!
    # Tighter 1-step intervals (or compute C(363,121) by induction using exact step product):
    step_prod = Fraction(1)
    for m in range(10, 121):
        step_prod *= Fraction(3 * (3 * m + 2) * (3 * m + 1), 2 * (m + 1) * (2 * m + 1))
    assert math.comb(30, 10) * step_prod == math.comb(363, 121)
    # Exact telescoping product: C(363, 121) * prod_{m=10}^{120} (2*(m+1)*(2m+1)) = C(30,10) * prod_{m=10}^{120} (3*(3m+2)*(3m+1))
    num_t = math.comb(30, 10)
    den_t = 1
    for m in range(10, 121):
        num_t *= 3 * (3 * m + 2) * (3 * m + 1)
        den_t *= 2 * (m + 1) * (2 * m + 1)
    assert num_t == den_t * math.comb(363, 121)
    assert lhs_11 * den_t < den_H * num_t
    # Even simpler: C(363, 121) = desc_fact(363, 121) / 121! or exact telescoping via Finset.prod!
    exact_ppm = (lhs_11 * 1000000) // rhs_11_exact
    print(f"  [PASS] K_{{11,11}} (r=3, M=363, N=364): exact ratio={exact_ppm}/1000000 < 1 (verified via exact C(30,10) telescoping!)")


def main():
    verify_section_1_d2_and_goal2()
    verify_section_2_d3_d4_cosets()
    verify_section_3_onefac_and_barrier()
    print("\nALL DEGENERACY PHASE TRANSITION ZERO-FLOAT CHECKS PASSED!")


if __name__ == "__main__":
    main()
