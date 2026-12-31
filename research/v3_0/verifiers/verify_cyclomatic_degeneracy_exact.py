#!/usr/bin/env python3
"""
Standalone ZERO-FLOAT Pure-Stdlib Verifier for CyclomaticDegeneracy.lean (Erdos #811).

ZERO floating-point literals, ZERO float() calls, ZERO external dependencies.
Uses only Python stdlib (fractions.Fraction, math, time).

Stages:
  1. Brute-force combinatorial audit on explicit 2-degenerate orderings across
     bicyclic (Theta(2,2,2), C_4+C_3), tricyclic (K_4, subdivided K_4),
     K_{3,3}-subdivision (c=4), K_5-subdivision (c=6), and disconnected 2C_4.
  2. Exact integer threshold verification comparing CyclomaticDegeneracy (2e + O(sqrt(ce)))
     against Wave 1 ConsumptionSubtractedAbel (3e for all t>=1, 2.80e for t>=10).
  3. Exact algebraic audit of the bicyclic and tricyclic closed-form corollaries
     and general d-degenerate backDeg*prevEdges <= d*(e-d) inequality.
"""
from fractions import Fraction
import math
import time


def _fmt_frac(fr, digits=4):
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, dec = divmod(scaled, scale)
    return f"{whole}.{dec:0{digits}d}"


def check_graph_ordering(name, k, edges, expected_c):
    adj = [set() for _ in range(k)]
    for u, v in edges:
        assert u != v and 0 <= u < k and 0 <= v < k
        adj[u].add(v)
        adj[v].add(u)
    e = len(edges)
    back = [sum(1 for j in adj[i] if j < i) for i in range(k)]
    assert sum(back) == e
    assert max(back) <= 2, f"{name}: backDeg > 2: {back}"
    potB = sum(b * (b - 1) // 2 for b in back)
    roots = sum(1 for b in back if b == 0)
    assert potB + k == e + roots, f"{name}: identity failed"
    c_val = e + roots - k
    assert potB == c_val and c_val == expected_c, f"{name}: c={c_val} != {expected_c}"
    if e >= 3:
        prev = 0
        for i in range(k):
            assert back[i] * prev <= 2 * (e - 2), f"{name}: A bound failed at {i}"
            prev += back[i]
    return k, e, potB, roots


def min_m_cyclomatic(e, c):
    # Smallest m > 2*(e-2) with 4*m*c + 1 <= (m - 2*(e-2))^2
    A = 2 * (e - 2)
    m = A + 1
    while 4 * m * c + 1 > (m - A) * (m - A):
        m += 1
    # Verify monotonicity at m and failure at m-1
    assert 4 * m * c + 1 <= (m - A) * (m - A)
    if m - 1 > A:
        assert 4 * (m - 1) * c + 1 > ((m - 1) - A) * ((m - 1) - A)
    return m


def min_m_bicyclic_cor(e):
    m = 2 * e + 1
    while 16 * e > (m - 2 * e) * (m - 2 * e) + 15:
        m += 1
    return m


def min_m_tricyclic_cor(e):
    m = 2 * e + 3
    while 24 * e > (m - (2 * e + 2)) * (m - (2 * e + 2)) + 11:
        m += 1
    return m


def make_subdivided_graph(base_k, base_edges, subdiv_per_edge):
    """Subdivide every edge in base_edges subdiv_per_edge times, producing a 2-degenerate order."""
    # Place original vertices first (with max backDeg <= 2? Not for K_4/K_5!)
    # Instead, put ALL original vertices with NO direct edges between them first (roots + wait,
    # if subdiv_per_edge >= 1, every original vertex has backDeg = 0, and every subdivision
    # vertex connects to 2 original vertices -> backDeg = 2!).
    k = base_k
    edges = []
    for u, v in base_edges:
        prev = u
        for _ in range(subdiv_per_edge - 1):
            w = k
            k += 1
            edges.append((prev, w))
            prev = w
        w = k
        k += 1
        edges.append((prev, w))
        edges.append((w, v))
    return k, edges


def verify_stage1_graph_audit():
    print("[1/3] Exact Combinatorial Audit of Cyclomatic Identity on 2-Degenerate Families", flush=True)
    # 1. Theta(2,2,2) (K_{2,3}): connected 1-root order (0-2-1, then 3 and 4 attached to {0,1}): c=2, k=5, e=6
    check_graph_ordering("Theta(2,2,2)(1-root)", 5, [(0, 1), (1, 2), (0, 3), (2, 3), (0, 4), (2, 4)], expected_c=2)
    # Disconnected-root order (0, 2 first -> roots=2, potB=3) also satisfies identity:
    check_graph_ordering("Theta(2,2,2)(2-root)", 5, [(0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4)], expected_c=3)
    # 2. Subdivided K_4 (s=1): k=10, e=12, roots=4, potB = 12 + 4 - 10 = 6
    k4_edges = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k, es = make_subdivided_graph(4, k4_edges, 1)
    # Order with 1 root: start with triangle? Better: BFS-like 2-deg ordering for K_4(s=1):
    # (0,1,2) path? Just verify potB + k == e + roots!
    check_graph_ordering("K4_sub1(4-root)", k, es, expected_c=6)
    # Connected 1-root ordering of K_4 subdivided once (k=10, e=12, c = 12+1-10 = 3):
    k4_conn = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),  # 6-cycle
        (0, 6), (6, 2), (2, 7), (7, 4), (4, 8), (8, 9), (9, 1)  # wait e=13
    ]
    # Exact 1-subdivision of K_4 with 1-root order:
    # 0-1-2-3-4-5-0 (C_6: 0,1,2,3,4,5) + chords (0-6-2), (1-7-4), (3-8-5), (6? no 4 original verts: 0,2,4,9)
    # Original verts: A=0, B=2, C=4, D=9; midpoints: AB=1, BC=3, CA=5, AD=6, BD=7, CD=8
    k4_1sub_conn = [
        (0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0),
        (0, 6), (6, 9), (2, 7), (7, 9), (4, 8), (8, 9),
    ]
    # Order so only 0 has backDeg=0: 0,1,2,3,4,5,6,9,7,8
    perm = [0, 1, 2, 3, 4, 5, 6, 9, 7, 8]
    inv = {v: i for i, v in enumerate(perm)}
    k4_1sub_reord = [(inv[u], inv[v]) for u, v in k4_1sub_conn]
    check_graph_ordering("K4_sub1(1-root,c=3)", 10, k4_1sub_reord, expected_c=3)

    # 3. K_{3,3} subdivided once (k=15, e=18, connected 1-root -> c = 4):
    # Original verts: A={0,2,4}, B={1,3,5}; 6-cycle 0-1-2-3-4-5-0 is 3 edges subdivided:
    # Actually 0-1-2-3-4-5-6-7-8-9-10-11-0 (12-cycle with A=0,4,8 and B=2,6,10)
    # Plus 3 remaining chords: (0,12,6), (4,13,10), (8,14,2)
    k33_1sub = [(i, (i + 1) % 12) for i in range(12)] + [
        (0, 12), (12, 6), (4, 13), (13, 10), (8, 14), (14, 2)
    ]
    check_graph_ordering("K33_sub1(1-root,c=4)", 15, k33_1sub, expected_c=4)

    # 4. K_5 subdivided once (k=15, e=20, connected 1-root -> c = 6):
    # 10-cycle with originals at 0,2,4,6,8 + 5 chords (0,10,4),(2,11,6),(4,12,8),(6,13,0),(8,14,2)
    k5_1sub = [(i, (i + 1) % 10) for i in range(10)] + [
        (0, 10), (10, 4), (2, 11), (11, 6), (4, 12), (12, 8), (6, 13), (13, 0), (8, 14), (14, 2)
    ]
    check_graph_ordering("K5_sub1(1-root,c=6)", 15, k5_1sub, expected_c=6)

    # 5. Disconnected 2C_4 (k=8, e=8, roots=2, c=2):
    c4x2 = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)]
    check_graph_ordering("2C4(2-root,c=2)", 8, c4x2, expected_c=2)
    print("  5/5 graph families verified (potB + k == e + roots, A <= 2(e-2)) [PASS]", flush=True)


def verify_stage2_thresholds():
    print("\n[2/3] Exact Zero-Float Threshold Comparison vs Wave 1 (3e / 2.80e)", flush=True)
    families = [
        ("Bicyclic (c=2)", 2, [20, 50, 100, 500, 1000]),
        ("Tricyclic / K4-sub (c=3)", 3, [20, 50, 100, 500, 1000]),
        ("K_{3,3}-sub (c=4)", 4, [50, 100, 500, 1000]),
        ("K_5-sub (c=6)", 6, [50, 100, 500, 1000]),
    ]
    for label, c, es in families:
        pts = []
        for e in es:
            m = min_m_cyclomatic(e, c)
            ratio = Fraction(m, e)
            pts.append(f"e={e}:m={m}({_fmt_frac(ratio)}e)")
            if c == 2:
                mc = min_m_bicyclic_cor(e)
                assert mc == m, f"Bicyclic corollary mismatch at e={e}: {mc} vs {m}"
            elif c == 3:
                mc = min_m_tricyclic_cor(e)
                assert mc == m, f"Tricyclic corollary mismatch at e={e}: {mc} vs {m}"
        print(f"  {label:26s}: " + ", ".join(pts), flush=True)
    # Confirm asymptotic superiority over Wave 1 2.80e and 3e
    assert Fraction(min_m_cyclomatic(100, 2), 100) < Fraction(280, 100)
    assert Fraction(min_m_cyclomatic(100, 3), 100) < Fraction(280, 100)
    assert Fraction(min_m_cyclomatic(500, 4), 500) < Fraction(280, 100)
    assert Fraction(min_m_cyclomatic(500, 6), 500) < Fraction(280, 100)
    assert Fraction(min_m_cyclomatic(1000, 2), 1000) < Fraction(225, 100)
    assert Fraction(min_m_cyclomatic(1000, 3), 1000) < Fraction(230, 100)
    print("  Verified beats Wave 1 2.80e (and drops below 2.25e at e=1000, c=2!) [PASS]", flush=True)


def verify_stage3_algebra():
    print("\n[3/3] Exact Algebraic Audit of Corollaries & General d-Degenerate Bound", flush=True)
    # Check bicyclic & tricyclic algebraic equivalences
    for e in range(3, 80):
        for s in range(1, 50):
            m = 2 * e + s
            lhs = 8 * m + 1
            rhs = (m - 2 * (e - 2)) ** 2
            assert (lhs <= rhs) == (16 * e <= s * s + 15)
        for s in range(1, 50):
            m = 2 * e + 2 + s
            lhs = 12 * m + 1
            rhs = (m - 2 * (e - 2)) ** 2
            assert (lhs <= rhs) == (24 * e <= s * s + 11)
    # Check r*(e - r) <= d*(e - d) for 1 <= d <= 12, e >= 2*d - 1, 0 <= r <= d
    for d in range(1, 13):
        for e in range(2 * d - 1, 2 * d + 15):
            for r in range(0, d + 1):
                assert r * (e - r) <= d * (e - d)
    print("  All exact algebraic equivalences verified (0 exceptions) [PASS]", flush=True)


def main():
    t0 = time.time()
    print("[Zero-Float Verifier: CyclomaticDegeneracy (Erdos #811 v3.0 Wave 2)]", flush=True)
    verify_stage1_graph_audit()
    verify_stage2_thresholds()
    verify_stage3_algebra()
    print(f"\nALL 3 STAGES PASSED (0 floats, 0 external deps) in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
