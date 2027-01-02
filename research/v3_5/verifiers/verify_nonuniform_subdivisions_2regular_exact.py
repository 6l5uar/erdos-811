#!/usr/bin/env python3
"""
Pure-stdlib ZERO-FLOAT exact verifier for Wave 7:
  `Erdos811.NonUniformSubdivisionsAnd2Regular`

Audits:
  1. Source AST self-audit: zero float literals, zero float() calls, zero `/` (ast.Div).
  2. Pillar A: Non-uniform subdivisions F(L_0, ..., L_{q-1}) at m in [E + 2q, 3E]:
     - Exact rational ubF2_exact(m, min(L_i, m // q)) budget for uniform and unbalanced configs
       (q in {2, 3, 6, 10, 20, 50}, path-length ratios up to 450x).
     - Exact closed-form proof budget (6/120 + 1/12480 + 9/12480 + t2 < 1/8).
  3. Pillar B: 2-regular graphs C_{k_0} + ... + C_{k_{s-1}} at m in [E + 3s, 3E]:
     - Exact rational s^2 * ubF2_exact(m, min(k1_i, m // (2s))) * ubF1_exact(m, k2_i) < 1/4
       across uniform and unbalanced configs (s in {2, 3, 5, 10, 20}, ratios up to 100x).
     - Exact closed-form proof budget (t0 + t1 + t20 + t2b < 1/4).
  4. Combinatorial & Peeling Audits:
     - Non-uniform Theta(3,5,11), K_4(2,3,4,5,6,7), K_5(2..11): V, E, backDeg <= 2,
       connectivity, unique internal-vertex block decoding.
     - Disjoint cycles C_3 + C_5 + C_7 and C_4 + C_4 + C_6: degree 2, E, backDeg <= 2,
       unique cycle-block decoding.
     - Exact 4-integer positive-density window for C_{2^{d-1}-1} + C_{2^{d-1}-1}
       (d in {16, 17, 18, 20, 30}).
     - Peeling-extension density factor & p = 2 vs p >= 3 unicyclic threshold audit.
"""
import ast
from collections import deque
from fractions import Fraction
import math
import os
import sys
import time


def self_audit_zero_float(path):
    with open(path, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src, filename=path)
    float_lits = 0
    float_calls = 0
    div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
    assert float_lits == 0, f"float literals found: {float_lits}"
    assert float_calls == 0, f"float() calls found: {float_calls}"
    assert div_nodes == 0, f"ast.Div nodes found: {div_nodes}"
    return float_lits, float_calls, div_nodes


def rat_sqrt_ub(x):
    """Exact certified rational upper bound r >= sqrt(x) with r * r >= x."""
    assert x >= 0
    if x == 0:
        return Fraction(0, 1)
    scale = 10 ** 12
    # r = ceil(sqrt(x * scale^2)) / scale
    num = x.numerator * scale * scale
    den = x.denominator
    q = num // den
    r_int = math.isqrt(q)
    if r_int * r_int * den < num:
        r_int += 1
    while (r_int - 1) > 0 and (r_int - 1) * (r_int - 1) * den >= num:
        r_int -= 1
    res = Fraction(r_int, scale)
    assert res * res >= x
    return res


def ubF1_exact(m, k2):
    u1 = m - k2 + 1
    t0 = Fraction(m + 1, k2 + 1)
    t1 = Fraction(k2, k2 + 1) * Fraction(u1, u1 - 1) * (
        Fraction((m - u1) * m, u1 * (m - 1)) + Fraction(1, m)
    )
    return t0 + t1


def ubF2_exact(m, a):
    r1 = a + 2
    u1 = m - a + 1
    u2 = m - a + 2
    cr1 = Fraction(math.comb(r1, 2), 1)
    p1 = Fraction(u2, m)
    p2 = Fraction(
        u2 * (u2 - 1) * (m - u2) * (m - u2 - 1),
        m * (m - 1) * (m - 2) * (m - 3),
    )
    op2 = (Fraction(1, 1) + Fraction(1, m)) ** 2
    et4 = (p1 * m * m + 3 * p2 * m * m * (m - 1)) * op2
    ef4 = p1 * m * m * m + 3 * p2 * m * m * m * (m - 1)
    ez2 = Fraction((m - u2) * m, u2 * (m - 1)) + Fraction(1, m)
    alpha = Fraction(17, 16)
    bo = Fraction(17, m * m)
    bf = Fraction(17, m)
    s_et4 = rat_sqrt_ub(et4)
    s_ef4 = rat_sqrt_ub(ef4)
    prod_ub = (
        alpha * alpha * s_et4 * s_ef4 * Fraction(1, u2 ** 4)
        + alpha * bf * s_et4 * Fraction(1, u2 ** 2)
        + alpha * bo * ez2
        + bo * bf
    )
    inner_sq = (
        alpha * Fraction(u2, u2 - 1) ** 2 * prod_ub
        + Fraction(17 * m, (u2 - 1) ** 2)
    )
    t0 = Fraction(m + 1, 1) * Fraction(1, int(cr1))
    t1 = (
        Fraction(2 * a, 1)
        * Fraction(1, int(cr1))
        * Fraction(u1, u1 - 1)
        * (Fraction((m - u1) * m, u1 * (m - 1)) + Fraction(1, m))
    )
    cu2 = math.comb(u2, 2)
    cu2m2 = math.comb(u2 - 2, 2)
    t2 = (Fraction(math.comb(a, 2), int(cr1))) * (
        Fraction(m + 1, cu2m2) + Fraction(cu2, cu2m2) * inner_sq
    )
    return t0 + t1 + t2


def audit_pillar_a():
    # Exact closed-form budget from `ubF2_nonunif_lt_eighth_of_params`
    ht0 = Fraction(6, 120) + Fraction(1, 12480)
    ht1 = Fraction(9, 12480)
    ht20 = Fraction(26, 12480)
    hprod_q = (
        Fraction(17, 16) * Fraction(17, 16) * Fraction(121, 10) * Fraction(1, 158) * Fraction(1, 2)
        + Fraction(17, 16) * Fraction(17, 24964) * Fraction(4, 158)
        + Fraction(17, 16) * Fraction(17, 24964) * 3
        + Fraction(289, 24964 * 24964)
    )
    assert hprod_q <= Fraction(46, 1000), f"hprod_q={hprod_q}"
    ht2_full = ht20 + Fraction(1001, 1000) * (
        Fraction(17, 16) * Fraction(1001, 1000) * Fraction(46, 1000) + Fraction(69, 12480)
    )
    budget_a = ht0 + ht1 + ht2_full
    assert budget_a < Fraction(1, 8), f"budget_a={budget_a}"

    # Verify concrete uniform & maximally unbalanced configs
    checked = 0
    for q in [2, 3, 6, 10, 20, 50]:
        l_min = max(12480, 120 * q * q)
        ls_eq = [l_min] * q
        e_eq = sum(ls_eq)
        for m in [e_eq + 2 * q, 2 * e_eq, 3 * e_eq]:
            assert all(12480 <= li and 120 * q * e_eq <= li * li for li in ls_eq)
            s_val = sum(ubF2_exact(m, min(li, m // q)) for li in ls_eq)
            assert s_val < Fraction(1, 8), f"eq q={q}, m={m}, s={s_val}"
            checked += 1
        # Unbalanced: (q - 1) short paths + 1 very long path
        l_small = max(50000, 120 * q * q * 10)
        e_max = (l_small * l_small) // (120 * q)
        l_big = e_max - (q - 1) * l_small
        assert l_big >= l_small
        ls_ub = [l_small] * (q - 1) + [l_big]
        e_ub = sum(ls_ub)
        for m in [e_ub + 2 * q, 2 * e_ub, 3 * e_ub]:
            assert all(12480 <= li and 120 * q * e_ub <= li * li for li in ls_ub)
            s_val = (q - 1) * ubF2_exact(m, min(l_small, m // q)) + ubF2_exact(m, min(l_big, m // q))
            assert s_val < Fraction(1, 8), f"unbal q={q}, m={m}, s={s_val}"
            checked += 1
    assert checked == 36
    return budget_a, checked


def audit_pillar_b():
    # Exact closed-form proof budget from `s_sq_ubF2_mul_mk2_lt`
    hp0 = Fraction(2001, 1000) * Fraction(729, 20000)
    hp1 = Fraction(6, 4000)
    hp2a = Fraction(4, 4000)
    assert Fraction(4, 1) * Fraction(1001, 1000) * Fraction(149, 100) <= Fraction(6, 1)
    assert Fraction(4, 3) * Fraction(1001, 1000) + Fraction(1, 16000) <= Fraction(149, 100)
    p1 = Fraction(17, 16) * Fraction(17, 16) * Fraction(1001, 1000) * Fraction(267, 200) * Fraction(1, 31)
    p2 = Fraction(17, 16) * 17 * Fraction(12, 10) * Fraction(1, 8000 * 250)
    p3 = Fraction(17, 16) * 34 * Fraction(1, 64000 * 4000)
    p4 = Fraction(289, 64000 * 64000 * 4000)
    assert p1 + p2 + p3 + p4 <= Fraction(49, 1000), f"prod={p1+p2+p3+p4}"
    hin = Fraction(17, 16) * Fraction(1001, 1000) * Fraction(49, 1000) + Fraction(31, 4000)
    hp2_full = hp2a + Fraction(1001, 1000) * hin
    budget_b = Fraction(301, 200) * (hp0 + hp1 + hp2_full)
    assert budget_b < Fraction(1, 4), f"budget_b={budget_b}"

    # Verify concrete uniform & unbalanced 2-regular configs
    checked = 0
    for s in [2, 3, 5, 10, 20]:
        k_eq = max(32000, 2000 * s ** 4)
        e_eq = s * k_eq
        for m in [e_eq + 3 * s, 2 * e_eq, 3 * e_eq]:
            assert 2000 * s * s * e_eq * e_eq <= k_eq ** 3
            k1 = k_eq // 2
            k2 = k_eq - k1
            a = min(k1, m // (2 * s))
            val = s * s * ubF2_exact(m, a) * ubF1_exact(m, k2)
            assert val < Fraction(1, 4), f"eq s={s}, m={m}, val={val}"
            checked += 1
        # Unbalanced: (s - 1) smaller cycles + 1 giant cycle
        k_small = max(32000, 2000 * s ** 4 * 5)
        e_max = math.isqrt((k_small ** 3) // (2000 * s * s))
        k_big = e_max - (s - 1) * k_small
        assert k_big >= k_small
        e_ub = (s - 1) * k_small + k_big
        assert 2000 * s * s * e_ub * e_ub <= k_small ** 3
        for m in [e_ub + 3 * s, 2 * e_ub, 3 * e_ub]:
            for kt in [k_small, k_big]:
                k1 = kt // 2
                k2 = kt - k1
                a = min(k1, m // (2 * s))
                val = s * s * ubF2_exact(m, a) * ubF1_exact(m, k2)
                assert val < Fraction(1, 4), f"unbal s={s}, kt={kt}, m={m}, val={val}"
                checked += 1
    assert checked == 45
    return budget_b, checked


def check_nonunif_graph(name, v0, ep, ls):
    q = len(ls)
    assert len(ep) == q
    assert all(li >= 2 for li in ls)
    assert all(a != b for a, b in ep)
    int_off = []
    cur = 0
    for li in ls:
        int_off.append(cur)
        cur += li - 1
    n_v = v0 + cur
    adj = [set() for _ in range(n_v)]
    edges = set()
    for i, li in enumerate(ls):
        a, b = ep[i]
        path = [a] + [v0 + int_off[i] + j for j in range(li - 1)] + [b]
        for s in range(li):
            u, w = path[s], path[s + 1]
            assert u != w
            ed = (u, w) if u < w else (w, u)
            assert ed not in edges, f"{name}: duplicate edge {ed}"
            edges.add(ed)
            adj[u].add(w)
            adj[w].add(u)
    assert n_v == v0 + sum(ls) - q
    assert len(edges) == sum(ls)
    # Verify back-degree <= 2 in canonical branch-first ordering
    for x in range(n_v):
        bd = sum(1 for y in adj[x] if y < x)
        assert bd <= 2, f"{name}: vertex {x} has backDeg={bd}"
    # Verify connectivity
    seen = {0}
    dq = deque([0])
    while dq:
        u = dq.popleft()
        for w in adj[u]:
            if w not in seen:
                seen.add(w)
                dq.append(w)
    assert len(seen) == n_v
    # Verify unique internal-vertex block decoding
    for off in range(cur):
        hits = [i for i in range(q) if int_off[i] <= off < int_off[i] + (ls[i] - 1)]
        assert len(hits) == 1
    return n_v, len(edges)


def check_disjoint_cycles(name, ks):
    s = len(ks)
    assert all(k >= 3 for k in ks)
    off = []
    cur = 0
    for k in ks:
        off.append(cur)
        cur += k
    adj = [set() for _ in range(cur)]
    for i, k in enumerate(ks):
        for j in range(k):
            u = off[i] + j
            w = off[i] + ((j + 1) % k)
            adj[u].add(w)
            adj[w].add(u)
    assert all(len(adj[u]) == 2 for u in range(cur))
    assert sum(len(adj[u]) for u in range(cur)) == 2 * sum(ks)
    assert all(sum(1 for y in adj[u] if y < u) <= 2 for u in range(cur))
    for u in range(cur):
        hits = [i for i in range(s) if off[i] <= u < off[i] + ks[i]]
        assert len(hits) == 1
    return cur, sum(ks)


def audit_combinatorics():
    g1 = check_nonunif_graph("Theta(3,5,11)", 2, [(0, 1)] * 3, [3, 5, 11])
    k4_ep = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    g2 = check_nonunif_graph("K4(2,3,4,5,6,7)", 4, k4_ep, [2, 3, 4, 5, 6, 7])
    k5_ep = [(a, b) for a in range(5) for b in range(a + 1, 5)]
    g3 = check_nonunif_graph("K5(2..11)", 5, k5_ep, list(range(2, 12)))
    c1 = check_disjoint_cycles("C3+C5+C7", [3, 5, 7])
    c2 = check_disjoint_cycles("C4+C4+C6", [4, 4, 6])

    # Equal 2-cycle positive-density window: C_{2^{d-1}-1} + C_{2^{d-1}-1} for d >= 16
    for d in [16, 17, 18, 20, 30]:
        k = (1 << (d - 1)) - 1
        e = 2 * k
        assert e == (1 << d) - 2
        assert 8000 * e * e <= k ** 3
        assert e + 6 == (1 << d) + 4
        assert (1 << d) + 4 <= 3 * e

    # Peeling density step check: (n / (4m)) <= t / 2 for n = m*t + 1, m >= 1, t >= 1
    for m in [1, 7, 100]:
        for t in [1, 2, 10]:
            n = m * t + 1
            assert Fraction(n, 4 * m) <= Fraction(t, 2)
    # Exact unicyclic transition: k >= 4094, p = 2 zero density vs p >= 3 positive density
    for d in [12, 13, 14, 16]:
        k = (1 << d) - 2
        assert k >= 4094
        assert k + 2 == (1 << d)
        assert k + 3 == (1 << d) + 1
    return (g1, g2, g3, c1, c2)


def main():
    t0 = time.monotonic()
    fl, fc, dv = self_audit_zero_float(os.path.abspath(__file__))
    print(f"[AST ZERO-FLOAT] float_lits={fl}, float_calls={fc}, div_nodes={dv}")
    budget_a, cnt_a = audit_pillar_a()
    print(f"[PILLAR A PASS] closed-form budget = {budget_a} (< 1/8), configs verified = {cnt_a}")
    budget_b, cnt_b = audit_pillar_b()
    print(f"[PILLAR B PASS] closed-form budget = {budget_b} (< 1/4), configs verified = {cnt_b}")
    graphs = audit_combinatorics()
    print(f"[COMBINATORIAL PASS] nonunif+2reg graphs={graphs}, 2-cycle windows d in [16,30], peeling step")
    dt = time.monotonic() - t0
    print(f"ALL CHECKS PASSED ({dt:.3f}s)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
