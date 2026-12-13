"""
Zero-Float Pure-Integer / Fraction Exact Verifier for:
  1. Uniform C_k Theorem for all k >= 6, m >= 2k - 2 (t >= 2(k-4)m + (k-4)(k-3)//2).
  2. Uniform C_k Johnson-Ball Theorems:
       - ALL k >= 7, m >= 2k - 3 (t >= 3(k-4)m + (k-4)(k-3))
       - ALL k >= 14, m >= 2k - 4 (t >= 4(k-4)m + (k-4)(k-3))
       - Sub-2k Johnson + Hamming-ball progression (d = 0..8 across 7 <= k <= 100)
  3. Sharpened C_7 at m = 11 (t_0 = 77, n_0 = 848 via 2-set saving).
  4. Finite-n cyclic balanced sanity checks on K_23 (m=11, t=2), K_25 (m=12, t=2), and K_27 (m=13, t=2).

ZERO floating-point arithmetic, ZERO external solver imports.
"""
import math
import time


def ck_overlap_satisfied(k, m, t):
    r = k - 3
    if t <= r - 1:
        return False
    lhs = 1
    for j in range(1, r):
        lhs *= (t - j)
    rhs = 2 * (r - 1) * m * (t ** (r - 2))
    return lhs > rhs


def ck_subcube_contradiction(k, m, t):
    B = m - k + 3
    if B <= 0 or m - 2 * k + 3 <= 0:
        return False
    return B * (m - 2 * k + 3) * t * t > m * t


def ck_closed_form_lb(k, m):
    return 2 * (k - 4) * m + ((k - 4) * (k - 3)) // 2


def verify_uniform_ck():
    print("[Stage 1: Uniform C_k (k >= 6, m >= 2k - 2) Pure-Integer Audit]", flush=True)
    for k in range(6, 11):
        items = []
        for m in range(2 * k - 2, 2 * k + 4):
            t = 1
            while not (ck_overlap_satisfied(k, m, t) and ck_subcube_contradiction(k, m, t)):
                t += 1
            t_cf = ck_closed_form_lb(k, m)
            assert ck_overlap_satisfied(k, m, t_cf)
            assert ck_subcube_contradiction(k, m, t_cf)
            items.append(f"m={m}:t0={t}(cf={t_cf})")
        print(f"  C_{k:2d}: " + ", ".join(items), flush=True)

    for k in range(6, 51):
        for m in range(2 * k - 2, 4 * k + 1):
            t_cf = ck_closed_form_lb(k, m)
            assert ck_overlap_satisfied(k, m, t_cf)
            assert ck_subcube_contradiction(k, m, t_cf)
    print("  Checked exact integer inequalities for all 6 <= k <= 50, 2k-2 <= m <= 4k [PASS]", flush=True)


def verify_johnson_ball_ck():
    print("\n[Stage 2: Johnson-Ball Uniform C_k (m >= 2k - 3, m >= 2k - 4, and Sub-2k Envelope)]", flush=True)
    # 1. Exact pure-integer audit for m = 2k - 3 (7 <= k <= 50), closed form 3*(k-4)*m + (k-4)*(k-3)
    for k in range(7, 51):
        r = k - 3
        m = 2 * k - 3
        kmax = (k - 1) // 2
        t_star = r - kmax
        for kd in range(1, kmax + 1):
            assert (2 + (r - kd)) * (m - r) + 2 * kd * kd < (m - r) * (m - r - 1)
        Fmax = math.comb(m, t_star) // math.comb(r, t_star)
        cmr = math.comb(m, r)
        assert 4 * m * Fmax <= cmr
        t_cf = 3 * (k - 4) * m + (k - 4) * (k - 3)
        lhs = cmr
        for j in range(1, r):
            lhs *= (t_cf - j)
        rhs = m * (Fmax * (t_cf ** (r - 1)) + cmr * (2 * (r - 1) * (t_cf ** (r - 2))))
        assert lhs > rhs and m < t_cf
    print("  Verified exact m = 2k - 3 (7 <= k <= 50, cf = 3(k-4)m + (k-4)(k-3)) [PASS]", flush=True)

    # 2. Exact pure-integer audit for m = 2k - 4 (14 <= k <= 50), closed form 4*(k-4)*m + (k-4)*(k-3)
    for k in range(14, 51):
        r = k - 3
        m = 2 * k - 4
        b = m - r
        kmax = (k - 4) // 2
        t_star = r - kmax
        for kd in range(2, kmax + 1):
            assert (2 + (r - kd)) * b + 2 * kd * kd < b * (b - 1)
        Fmax = (math.comb(m, t_star) // math.comb(r, t_star)) * (1 + r * b)
        cmr = math.comb(m, r)
        assert 2 * m * Fmax <= cmr
        t_cf = 4 * (k - 4) * m + (k - 4) * (k - 3)
        lhs = cmr
        for j in range(1, r):
            lhs *= (t_cf - j)
        rhs = m * (Fmax * (t_cf ** (r - 1)) + cmr * (2 * (r - 1) * (t_cf ** (r - 2))))
        assert lhs > rhs and m < t_cf
    print("  Verified exact m = 2k - 4 (14 <= k <= 50, cf = 4(k-4)m + (k-4)(k-3)) [PASS]", flush=True)

    # 3. Sub-2k envelope progression (d = 0..8 across 7 <= k <= 100) using exact integers
    onset_d = {}
    for k in range(7, 101):
        r = k - 3
        for m in range(k + 1, 2 * k - 1):
            b = m - r
            d = (2 * k - 3) - m
            good_kds = [kd for kd in range(1, r) if kd * (b - 2 * kd) - d * b >= 1]
            if not good_kds:
                continue
            kmin, kmax = good_kds[0], good_kds[-1]
            if good_kds != list(range(kmin, kmax + 1)):
                continue
            t_star = r - kmax
            if t_star < 0:
                continue
            I_max = math.comb(m, t_star) // math.comb(r, t_star)
            ball = sum(math.comb(r, j) * math.comb(b, j) for j in range(kmin))
            F_max = I_max * ball
            if math.comb(m, r) > m * F_max:
                if d not in onset_d:
                    onset_d[d] = (k, m)
                break
    assert onset_d == {0: (7, 11), 1: (14, 24), 2: (24, 43), 3: (36, 66), 4: (47, 87), 5: (57, 106), 6: (71, 133), 7: (82, 154), 8: (90, 169)}
    print(f"  Exact sub-2k onset table (d=0..8, 7<=k<=100): {onset_d} [PASS]", flush=True)


def verify_c7_m11():
    print("\n[Stage 3: Sharpened C_7 (m = 11) Exact 2-Set Saving Audit]", flush=True)
    # 2-set saving for any 1 <= k_d <= 3: k_d * (7 - 2*k_d) >= 3
    savings = {kd: kd * (7 - 2 * kd) for kd in (1, 2, 3)}
    assert min(savings.values()) == 3
    t = 1
    while True:
        c1 = (t >= 4) and ((t - 1) * (t - 2) * (t - 3) > 66 * t * t)
        c2 = (t >= 4) and (720 * (t - 1) * (t - 2) * (t - 3) > 48 * (t ** 3) + 47232 * (t ** 2))
        c3 = 3 * t * t > 11 * t
        if c1 and c2 and c3:
            break
        t += 1
    assert t == 77
    print(f"  Exact savings={savings}, minimal t_0(C_7, 11) = {t} (n_0 = {11 * t + 1}) [PASS]", flush=True)


def verify_finite_sanity():
    print("\n[Stage 4: Finite-n Cyclic Balanced Audits K_23 (m=11, t=2), K_25 (m=12, t=2), and K_27 (m=13, t=2)]", flush=True)
    for m, t, r_sz in ((11, 2, 4), (12, 2, 4), (13, 2, 5)):
        n = m * t + 1
        adj = [[-1] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                d = min((v - u) % n, (u - v) % n)
                c = (d - 1) % m
                adj[u][v] = adj[v][u] = c
        for u in range(n):
            cnts = [0] * m
            for v in range(n):
                if u != v:
                    cnts[adj[u][v]] += 1
            assert all(x == t for x in cnts)

        u, v = 0, 1
        R = set(range(r_sz))
        B = [x for x in range(m) if x not in R]
        lhs_W = bad_a = bad_b = bad_R = good_rain_B = 0
        for x1 in range(n):
            if x1 == u:
                continue
            a = adj[u][x1]
            if a not in R:
                for x2 in range(n):
                    if x2 == v or x2 == x1:
                        continue
                    b = adj[x1][x2]
                    if b not in R and b != a:
                        c = adj[x2][v]
                        lhs_W += 1
                        if c == a:
                            bad_a += 1
                        elif c == b:
                            bad_b += 1
                        elif c in R:
                            bad_R += 1
                        else:
                            good_rain_B += 1
        lb_W = len(B) * (len(B) - 1) * t * t - m * t
        assert lhs_W >= lb_W
        assert bad_a <= len(B) * t * t
        assert bad_b <= len(B) * t * t
        assert bad_R <= len(R) * len(B) * t * t
        assert lhs_W == bad_a + bad_b + bad_R + good_rain_B
        assert good_rain_B > 0
        print(f"  K_{n} (m={m}, t={t}): lhs_W={lhs_W} >= {lb_W}, good_rain_B={good_rain_B} > 0 [PASS]", flush=True)


def main():
    t0 = time.time()
    verify_uniform_ck()
    verify_johnson_ball_ck()
    verify_c7_m11()
    verify_finite_sanity()
    print(f"\nALL C_k / C_7 EXACT CHECKS PASSED in {time.time() - t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
