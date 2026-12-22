#!/usr/bin/env python3
"""
Exact zero-float verification for Erdős #811 Open Problem #3:
  1. Odd-order dihedral group D_N free-action lemma (|Stab| = 1 for Delta(H) >= 2).
  2. Exact closed-form Pair N_2(N, f0, d) and recursive Triple N_3(N, f0, d)
     inclusion-exclusion collision bounds (zero floats, Fractions only).
  3. Exhaustive brute-force unit audit on small odd N in {23, 25, 29, 31}
     using adversarial arithmetic-progression F_0 and random symmetric F_0.
  4. Exact rational proofs:
     - K_{6,6,6} (v=18, m=108, |Aut|=6*(6!)^3, r=3, N=649): ratio < 1
       -> 2-bootstrap percolation + lexicographic powers disprove K_{6,6,6}.
     - K_{10} (v=10, m=45, |Aut|=10!, r=3, N=271):
       pure 1-neighbor ratio < 1 AND triangular-block ratio < 1
       (sharpens erdos811.tex Thm 1.6(iii) from K_11 to K_10).
"""
from fractions import Fraction
import math
import random
import sys


def abs_dist(u: int, v: int, N: int) -> int:
    d = (u - v) % N
    return min(d, N - d)


def check_dihedral_free_action():
    """Brute-force sanity check that D_N acts freely on distinct-distance copies
    of graphs with Delta(H) >= 2 when N is odd."""
    print("=== [1] Odd-Order Dihedral D_N Free-Action Sanity Check ===")
    # K_3 (3 verts, 3 edges, Delta=2) and K_{2,2,2} (6 verts, 12 edges, Delta=4)
    k3_edges = [(0, 1), (0, 2), (1, 2)]
    for N in (11, 13, 15):
        # Sample up to 30 distinct-distance copies of K_3
        rng = random.Random(1000 + N)
        checked = 0
        for _ in range(200):
            verts = rng.sample(range(N), 3)
            dists = {abs_dist(verts[i], verts[j], N) for i, j in k3_edges}
            if len(dists) != 3:
                continue
            E = {frozenset((verts[i], verts[j])) for i, j in k3_edges}
            orb = set()
            for a in range(N):
                # translation x -> x + a
                orb.add(frozenset(frozenset(((x + a) % N for x in e)) for e in E))
                # reflection x -> a - x
                orb.add(frozenset(frozenset((((a - x) % N) for x in e)) for e in E))
            assert len(orb) == 2 * N, f"D_{N} orbit size {len(orb)} != {2*N}"
            checked += 1
            if checked >= 30:
                break
        assert checked == 30
        print(f"  N={N}: checked {checked} distinct-distance K_3 copies, ALL have |D_N-orbit| = {2*N}")

    # K_{2,2,2} on N=25 (or N=27): check 15 copies
    k222_edges = [(i, j) for i in range(6) for j in range(i + 1, 6) if i // 2 != j // 2]
    assert len(k222_edges) == 12
    for N in (27, 29):
        rng = random.Random(2000 + N)
        checked = 0
        for _ in range(50000):
            verts = rng.sample(range(N), 6)
            dists = {abs_dist(verts[i], verts[j], N) for i, j in k222_edges}
            if len(dists) != 12:
                continue
            E = {frozenset((verts[i], verts[j])) for i, j in k222_edges}
            orb = set()
            for a in range(N):
                orb.add(frozenset(frozenset(((x + a) % N for x in e)) for e in E))
                orb.add(frozenset(frozenset((((a - x) % N) for x in e)) for e in E))
            assert len(orb) == 2 * N, f"D_{N} orbit size {len(orb)} != {2*N}"
            checked += 1
            if checked >= 15:
                break
        assert checked == 15
        print(f"  N={N}: checked {checked} distinct-distance K_2,2,2 copies, ALL have |D_N-orbit| = {2*N}")
    print("  PASS: |Stab_{D_N}(H')| = 1 verified on all sampled copies.\n")


def N2_bound(N: int, f0: int, d: int) -> int:
    """
    Exact upper bound on valid pairs (y, z) in Z_N x Z_N where:
      - F0 subset Z_N is symmetric (-F0 = F0) with 0 in F0 and |F0| = f0,
      - B subset Z_N has |B| = d and anchor c1 in B,
      - y avoids c1 + F0 (so y - c1 not in F0; also y - b not in F0 for all b in B),
      - z avoids S1 = c1 + F0, S2 = y + F0,
                 S3(y) = {c1 + b - y : b in B},
                 S4(y) = {2y - b : b in B}.
    Requires N >= 2*f0 + 2*d (checked explicitly when computing main term).
    """
    assert N % 2 == 1 and d >= 1 and f0 >= 1
    assert N >= 2 * f0 + 2 * d, f"Need N={N} >= 2*f0+2*d={2*f0+2*d}"
    g3 = math.gcd(3, N)
    main = (N - f0) * (N - 2 * f0 - 2 * d)
    # Pairwise intersections summed over valid y:
    #   S1 & S2: <= f0^2 - 3*f0 + 2  (since y - c1 not in F0 excludes 0 and u=0 pairs)
    #   S1 & S3: 0 (since y - b not in F0)
    #   S2 & S4: 0 (since y - b not in F0)
    #   S1 & S4: <= d * (f0 - 1) (u = 0 in F0 forces y-c1 = b-y or y=c1, both forbidden)
    #   S2 & S3: <= d * (f0 - 1) (u = 0 in F0 forces 2y = c1 + b, same forbidden eq)
    #   S3 & S4: <= gcd(3, N) * d^2 (3y = c1 + b_i + b_j has at most gcd(3, N) solutions y)
    s12 = f0 * f0 - 3 * f0 + 2
    s14 = d * (f0 - 1)
    s23 = d * (f0 - 1)
    s34 = g3 * d * d
    return main + s12 + s14 + s23 + s34


def N3_bound(N: int, f0: int, d: int) -> int:
    """
    Exact recursive upper bound on valid triples (y, z, x) in Z_N^3 where:
      - F0 subset Z_N is symmetric with 0 in F0, |F0| = f0,
      - c1, a1 in Z_N are distinct anchors,
      - B_y subset Z_N has |B_y| = d with c1, a1 in B_y (or just a1 in B_y, c1 in B_y),
      - B_z subset Z_N has |B_z| = d with c1 in B_z and a1 not in B_z,
      - y avoids b + F0 for all b in B_y,
      - z avoids b + F0 for all b in B_z, and y + F0, and {c1 + b - y : b in B_y},
        and {2y - b : b in B_y}, and z != a1 (automatic if c1~a1 or explicitly enforced),
        and z not in B_y, y not in B_z (automatic since y avoids B_y+F0, z avoids B_z+F0),
      - x avoids the 11 sets:
          A1 = a1 + F0,  A2 = y + F0,  A3 = z + F0,
          S3(y)  = {a1 + b - y : b in B_y},
          S3'(z) = {a1 + b' - z : b' in B_z},
          S4(y)  = {2y - b : b in B_y},
          S4'(z) = {2z - b' : b' in B_z},
          e1 = {a1 + y - z}, e2 = {a1 + z - y}, e3 = {2y - z}, e4 = {2z - y}.
    (Note: in K_{6,6,6}, y=B_k, z=A_k, x=C_k, c1=C_0, a1=A_0:
     c1~y, a1~y, c1~z, y~z, x~a1, x~y, x~z; a1 and z are in part A so a1 not~z, z!=a1,
     a1 in B_y, c1 in B_y, c1 in B_z, a1 not in B_z, and ALL B_y, B_z vertices are distinct from y, z!)
    """
    assert N % 2 == 1 and d >= 1 and f0 >= 1
    assert N >= 3 * f0 + 4 * d + 4, f"Need N={N} >= 3*f0+4*d+4={3*f0+4*d+4}"
    g3 = math.gcd(3, N)
    M = N - f0 - 2 * d
    P = N2_bound(N, f0, d)
    main = P * (N - 3 * f0 - 4 * d - 4)

    # All C(11, 2) = 55 pairwise intersections summed over valid (y, z) in P:
    # A. Among {A1, A2, A3}:
    t_A1A2 = M * (f0 * f0 - 3 * f0 + 2)       # a1 ~ y, <= M valid z per y
    t_A1A3 = M * (f0 * f0 - f0)               # z != a1 (u1 != u3), <= M valid y per z
    t_A2A3 = (N - f0) * (f0 * f0 - 3 * f0 + 2)  # y ~ z, <= N - f0 valid y

    # B. Among {A1, A2, A3} x {S3, S3', S4, S4'} (12 pairs):
    #   A1 & S3(y)  = 0  (y - b in F0 impossible)
    #   A2 & S4(y)  = 0  (y - b in F0 impossible)
    #   A1 & S3'(z) = 0  (z - b' in F0 impossible)
    #   A3 & S4'(z) = 0  (z - b' in F0 impossible)
    t_A1S4 = M * d * (f0 - 1)    # u=0 forbidden since a1 in B_y (=> 2y = a1+b => y-a1 = b-y or y=a1)
    t_A2S3 = M * d * (f0 - 1)    # u=0 forbidden since a1 in B_y (same equation 2y = a1+b)
    t_A1S4p = M * d * f0         # for fixed b', u: 2z = a1 + b' + u determines z (1 sol), <= M valid y
    t_A3S3p = M * d * f0         # for fixed b', u: 2z = a1 + b' + u determines z (1 sol), <= M valid y
    t_A2S3p = (N - f0) * d * f0  # for fixed y, b', u: z = a1 + b' - y - u
    t_A2S4p = (N - f0) * d * f0  # for fixed y, b', u: 2z = y + b' + u
    t_A3S3 = (N - f0) * d * f0   # for fixed y, b, u: z = a1 + b - y - u
    t_A3S4 = (N - f0) * d * f0   # for fixed y, b, u: z = 2y - b - u

    # C. Among {S3, S3', S4, S4'} (6 pairs):
    t_S3S4 = M * g3 * d * d      # 3y = a1 + b1 + b2 (<= g3 sols in y), <= M valid z
    t_S3pS4p = M * g3 * d * d    # 3z = a1 + b1' + b2' (<= g3 sols in z), <= M valid y
    t_S_cross = 4 * (N - f0) * d * d  # for fixed y, b, b': unique z in each of 4 cross pairs

    # D. Among {e1, e2, e3, e4} x {A1, A2, A3} (12 pairs):
    #   e1 = a1 + y - z: A1 (0: y~z), A2 (<=> z in a1+F0 => f0*M), A3 (<=> 2z-y in a1+F0 => (N-f0)*f0)
    #   e2 = a1 + z - y: A1 (0: y~z), A2 (<=> 2y-z in a1+F0 => (N-f0)*f0), A3 (0: a1~y!)
    #   e3 = 2y - z:     A1 (<=> z in 2y-a1+F0 => (N-f0)*f0), A2 (0: y~z), A3 (<=> 2(y-z) in F0 => (N-f0)*f0)
    #   e4 = 2z - y:     A1 (<=> 2z in y+a1+F0 => (N-f0)*f0), A2 (<=> 2(z-y) in F0 => (N-f0)*f0), A3 (0: y~z)
    t_S5A = 6 * (N - f0) * f0 + M * f0

    # E. Among {e1, e2, e3, e4} x {S3, S4, S3', S4'} (16 pairs):
    #   e_i vs S3(y) (4): coeffs of z are -1, +1, -1, +2 (all 1 sol z per y, b) => 4*(N-f0)*d
    #   e_i vs S4(y) (4): coeffs of z are -1, +1, -1, +2, and e3=S4 <=> z=b in B_y:
    #       WAIT: is z in B_y impossible? z avoids B_z+F0, NOT necessarily B_y (though in K666 z in A, B_y in A U C, so z could equal b in B_y).
    #       Wait: in K666, z in A_k != b in A_{<k}, AND z != b in C_{<k}! Actually e3=2y-z=2y-b => z=b:
    #       for b in B_y, z = b means y - z = y - b (both edges (y, z) and (y, b) are in H, so distinct distances forbid z=b!)
    #       YES! z != b for ALL b in B_y (else delta(y-z) = delta(y-b), forbidden!).
    #       So e3 & S4(y) = 0! Thus S5 vs S4(y) <= 3*(N-f0)*d!
    #   e_i vs S3'(z) (4):
    #       e1 = S3': a1+y-z = a1+b'-z <=> y = b' (0! y avoids B_z+F0? Wait y != b' since if y = b' in B_z then z - y = z - b'!).
    #       Wait: z is adjacent to b' in B_z AND z is adjacent to y, so y = b' is impossible since y != b' (distinct vertices)!
    #       Wait: y and b' are both in V(H), and y is a NEW vertex outside B_z! So e1 & S3'(z) = 0!
    #       e2 = S3': 2z = y + b' => 1 sol z per y, b' => (N-f0)*d
    #       e3 = S3': 2y = a1 + b' => 1 sol y per b' => M*d
    #       e4 = S3': 3z = a1 + y + b' => <= g3 sols z per y, b' => g3*(N-f0)*d
    #   e_i vs S4'(z) (4):
    #       e1 = S4': 3z = a1 + y + b' => <= g3*(N-f0)*d
    #       e2 = S4': z = a1 + b' - y => (N-f0)*d
    #       e3 = S4': 3z = 2y + b' => <= g3*(N-f0)*d
    #       e4 = S4': y = b' (0! y is distinct from all b' in B_z!)
    #   Total S5 vs S3,S4,S3',S4': (4 + 3 + 1 + g3 + g3 + 1 + g3)*(N-f0)*d + M*d
    #                               = (9 + 3*g3)*(N-f0)*d + M*d!
    #   Wait: also check e2 = S3(y) <=> z = b (0! same distinct-distance reason: z != b for all b in B_y!)
    #   So S5 vs S3(y) <= 3*(N-f0)*d too!
    #   Check e4 = S4(y): 2z - y = 2y - b <=> 2z = 3y - b (1 sol z per y, b).
    #   Check e4 = S3(y): 2z - y = a1 + b - y <=> 2z = a1 + b (1 sol z per b, <= M*d? Wait: even stronger, 1 sol z per b and <= N-f0 y's => (N-f0)*d).
    #   Total: (3 + 3 + 1 + 1 + 3*g3)*(N-f0)*d + M*d = (8 + 3*g3)*(N-f0)*d + M*d!
    #   WAIT! Double-check e4=S3(y) gives 2z = a1+b, independent of y -> <= M*d!
    #   Let's check e1 = S3(y): a1+y-z = a1+b-y <=> z = 2y-b (FORBIDDEN! z avoids 2y-b!).
    #   Wait: e1 = a1+y-z = a1+b-y <=> z = 2y-b! YES, S4(y) = {2y-b} is forbidden for z!
    #   So e1 & S3(y) = 0!
    #   And e2 = S4(y): a1+z-y = 2y-b => z = 3y-a1-b (1 sol).
    #   Let's check e2 = S3(y): a1+z-y = a1+b-y <=> z = b (FORBIDDEN! z != b since b in B_y!).
    #   So e2 & S3(y) = 0!
    #   And e3 = S3(y): 2y-z = a1+b-y => z = 3y-a1-b (1 sol).
    #   And e4 = S3(y): 2z = a1+b (independent of y => <= M*d!).
    #   And e1 = S4(y): a1+y-z = 2y-b <=> z = a1+b-y (FORBIDDEN! z avoids S3(y) = {a1+b-y}? Wait: in Pair (y,z), anchor is c1, NOT a1! So in Pair, z avoids c1+b-y, NOT a1+b-y!).
    #   Careful! Do NOT assume z avoids a1+b-y unless a1=c1!
    #   So let's ONLY use conditions that hold for ALL valid (y, z) in P (with anchor c1 != a1, a1 in B_y, c1 in B_y, c1 in B_z, a1 not in B_z, z != b for b in B_y, y != b' for b' in B_z, z avoids {2y-b : b in B_y} and {c1+b-y : b in B_y})!
    #   Re-checking ALL 16 pairs strictly:
    #   S3(y) = {a1+b-y}:
    #     e1=a1+y-z => z=2y-b (0! since z avoids 2y-b for b in B_y!)
    #     e2=a1+z-y => z=b (0! since z != b for b in B_y!)
    #     e3=2y-z   => z=3y-a1-b (<= (N-f0)*d)
    #     e4=2z-y   => 2z=a1+b (<= M*d!)
    #   S4(y) = {2y-b}:
    #     e1=a1+y-z => z=a1+b-y (<= (N-f0)*d)
    #     e2=a1+z-y => z=3y-a1-b (<= (N-f0)*d)
    #     e3=2y-z   => z=b (0! since z != b for b in B_y!)
    #     e4=2z-y   => 2z=3y-b (<= (N-f0)*d)
    #   S3'(z) = {a1+b'-z}:
    #     e1=a1+y-z => y=b' (0! since y != b' for b' in B_z!)
    #     e2=a1+z-y => 2z=y+b' (<= (N-f0)*d)
    #     e3=2y-z   => 2y=a1+b' (<= M*d!)
    #     e4=2z-y   => 3z=a1+y+b' (<= g3*(N-f0)*d)
    #   S4'(z) = {2z-b'}:
    #     e1=a1+y-z => 3z=a1+y+b' (<= g3*(N-f0)*d)
    #     e2=a1+z-y => z=a1+b'-y (<= (N-f0)*d)
    #     e3=2y-z   => 3z=2y+b' (<= g3*(N-f0)*d)
    #     e4=2z-y   => y=b' (0! since y != b' for b' in B_z!)
    #   Check sum of ALL 16 pairs:
    #     (N-f0)*d coefficient: 1 (e3,S3) + 3 (e1,e2,e4,S4) + 1 (e2,S3') + g3 (e4,S3') + g3 (e1,S4') + 1 (e2,S4') + g3 (e3,S4')
    #                         = 6 + 3*g3!
    #     M*d coefficient:      1 (e4,S3) + 1 (e3,S3') = 2!
    t_S5S = (6 + 3 * g3) * (N - f0) * d + 2 * d * M

    # F. Internal collisions among {e1, e2, e3, e4} (6 pairs):
    #   e1 = e2 <=> 2y = 2z <=> y = z (0! since y ~ z)
    #   e1 = e3 <=> a1 = y (0! since a1 ~ y)
    #   e1 = e4 <=> 3z = a1 + 2y (<= g3 * (N - f0))
    #   e2 = e3 <=> 3y = a1 + 2z (<= g3 * M)
    #   e2 = e4 <=> z = a1 (0! since z != a1)
    #   e3 = e4 <=> 3y = 3z (0 if g3 == 1 since y != z; <= g3 * (N - f0) if g3 == 3, actually <= (g3 - 1) * (N - f0)!)
    t_S5S5 = g3 * (N - f0) + g3 * M + (g3 - 1) * (N - f0)

    return (
        main
        + t_A1A2 + t_A1A3 + t_A2A3
        + t_A1S4 + t_A2S3 + t_A1S4p + t_A3S3p
        + t_A2S3p + t_A2S4p + t_A3S3 + t_A3S4
        + t_S3S4 + t_S3pS4p + t_S_cross
        + t_S5A + t_S5S + t_S5S5
    )


def brute_force_audit():
    """Exhaustively enumerate Block 0, Pair (y,z), and Triple (y,z,x) on small odd N
    with BOTH adversarial AP F_0 = {-s..s} AND random symmetric F_0."""
    print("=== [2] Exhaustive Brute-Force Unit Audit (N in {23, 25, 29, 31}) ===")
    rng = random.Random(20261222)
    tests_pair = 0
    tests_triple = 0

    def make_F0_ap(N, s):
        return {k % N for k in range(-s, s + 1)}

    def make_F0_rand(N, s):
        pool = list(range(1, (N + 1) // 2))
        chosen = rng.sample(pool, s)
        F0 = {0}
        for d in chosen:
            F0.add(d)
            F0.add(N - d)
        return F0

    for N in (23, 25, 29, 31):
        # Block 0 exact check (when gcd(6, N) == 1)
        if math.gcd(6, N) == 1:
            b0 = 0
            for B0 in range(1, N):
                d1 = abs_dist(0, B0, N)
                for C0 in range(1, N):
                    if C0 == B0:
                        continue
                    d2 = abs_dist(0, C0, N)
                    d3 = abs_dist(B0, C0, N)
                    if d1 != d2 and d1 != d3 and d2 != d3:
                        b0 += 1
            assert b0 == (N - 1) * (N - 5), f"Block0 mismatch at N={N}: {b0}"
            print(f"  N={N}: Block 0 EXACT = {b0} = ({N}-1)({N}-5)")

        # Pair N_2 exhaustive check for AP and random F_0
        for s in (1, 2, 3):
            f0 = 2 * s + 1
            for d in (1, 2, 3):
                if N < 2 * f0 + 2 * d:
                    continue
                for kind, F0 in [("AP", make_F0_ap(N, s)), ("RAND", make_F0_rand(N, s))]:
                    assert len(F0) == f0
                    # Choose arbitrary B of size d, c1 in B
                    c1 = 0
                    B = {c1}
                    while len(B) < d:
                        cand = rng.randrange(N)
                        B.add(cand)
                    B_list = sorted(B)
                    # Exhaustive count of valid (y, z)
                    count = 0
                    for y in range(N):
                        if any((y - b) % N in F0 for b in B_list):
                            continue
                        S1 = {(c1 + u) % N for u in F0}
                        S2 = {(y + u) % N for u in F0}
                        S3 = {(c1 + b - y) % N for b in B_list}
                        S4 = {(2 * y - b) % N for b in B_list}
                        forb = S1 | S2 | S3 | S4
                        count += N - len(forb)
                    ub = N2_bound(N, f0, d)
                    assert count <= ub, f"PAIR FAIL N={N} f0={f0} d={d} {kind}: exact={count} > ub={ub}"
                    tests_pair += 1

        # Triple N_3 exhaustive check for AP and random F_0
        for s in (1, 2):
            f0 = 2 * s + 1
            for d in (2, 3):
                if N < 3 * f0 + 4 * d + 4:
                    continue
                for kind, F0 in [("AP", make_F0_ap(N, s)), ("RAND", make_F0_rand(N, s))]:
                    assert len(F0) == f0
                    # Pick distinct c1, a1, B_y (contains c1, a1), B_z (contains c1, not a1)
                    c1 = 0
                    a1 = rng.randrange(1, N)
                    By = {c1, a1}
                    while len(By) < d:
                        By.add(rng.randrange(N))
                    Bz = {c1}
                    while len(Bz) < d:
                        cand = rng.randrange(N)
                        if cand != a1:
                            Bz.add(cand)
                    By_list = sorted(By)
                    Bz_list = sorted(Bz)
                    # Exhaustive count of valid (y, z, x)
                    count = 0
                    for y in range(N):
                        if any((y - b) % N in F0 for b in By_list):
                            continue
                        A1 = {(a1 + u) % N for u in F0}
                        A2 = {(y + u) % N for u in F0}
                        S3y = {(a1 + b - y) % N for b in By_list}
                        S4y = {(2 * y - b) % N for b in By_list}
                        S3y_c1 = {(c1 + b - y) % N for b in By_list}
                        for z in range(N):
                            if z == a1:
                                continue
                            if any((z - b) % N in F0 for b in Bz_list):
                                continue
                            if (z - y) % N in F0:
                                continue
                            if z in S3y_c1 or z in S4y:
                                continue
                            if z in By or y in Bz:
                                continue
                            A3 = {(z + u) % N for u in F0}
                            S3z = {(a1 + b - z) % N for b in Bz_list}
                            S4z = {(2 * z - b) % N for b in Bz_list}
                            S5 = {
                                (a1 + y - z) % N,
                                (a1 + z - y) % N,
                                (2 * y - z) % N,
                                (2 * z - y) % N,
                            }
                            forb = A1 | A2 | A3 | S3y | S3z | S4y | S4z | S5
                            count += N - len(forb)
                    ub = N3_bound(N, f0, d)
                    assert count <= ub, f"TRIPLE FAIL N={N} f0={f0} d={d} {kind}: exact={count} > ub={ub}"
                    tests_triple += 1

    print(f"  PASS: {tests_pair} Pair checks + {tests_triple} Triple checks, 0 violations!\n")


def exact_proofs():
    print("=== [3] Exact Zero-Float Fraction Proofs ===")
    # 1) K_{6,6,6}: v=18, m=108, |Aut|=6*(6!)^3, r=3, N=649
    N = 649
    r = 3
    m = 108
    aut = 6 * (math.factorial(6) ** 3)
    num = (N - 1) * (N - 5)
    print(f"  K_{{6,6,6}} at N={N}, r={r}, m={m}, |Aut|={aut}:")
    print(f"    Block 0 (A0=0,B0,C0): {(N-1)*(N-5)}")
    for k in range(1, 6):
        f0 = 6 * k * k + 1
        d = 2 * k
        nk = N3_bound(N, f0, d)
        num *= nk
        print(f"    Block {k} (f0={f0:3d}, d={d:2d}): N3 = {nk}")
    lhs = num * (r ** m)
    rhs = 2 * aut * math.comb(r * m, m)
    ratio = Fraction(lhs, rhs)
    assert lhs < rhs, "K_{6,6,6} criterion FAILED!"
    margin = Fraction(1, 1) - ratio
    print(f"    LHS bit_length = {lhs.bit_length()}, RHS bit_length = {rhs.bit_length()}")
    print(f"    Exact ratio = {float(ratio):.10f} < 1  (margin = +{float(margin)*100:.4f}%)")
    print("    => Exists rainbow-K_{6,6,6}-free balanced 108-coloring of K_649!")
    print("    => Since K_{6,6,6} is 2-bootstrap percolating, K_{649^k} disproves K_{6,6,6}!\n")

    # 2) K_{10}: v=10, m=45, |Aut|=10!, r=3, N=271
    N10 = 271
    r10 = 3
    m10 = 45
    aut10 = math.factorial(10)
    rhs10 = 2 * aut10 * math.comb(r10 * m10, m10)

    # Pure 1-neighbor bound: k=1..9, v_k avoids v_0 + F_0 where f0 = k*(k-1)+1
    p_1nbr = 1
    for k in range(1, 10):
        f0 = k * (k - 1) + 1
        p_1nbr *= (N10 - f0)
    lhs_1nbr = p_1nbr * (r10 ** m10)
    ratio_1nbr = Fraction(lhs_1nbr, rhs10)
    assert lhs_1nbr < rhs10

    # 1-neighbor with Block 0: (N-1)*(N-5)*prod_{k=3..9}(N - (k*(k-1)+1))
    p_1nbr_b0 = (N10 - 1) * (N10 - 5)
    for k in range(3, 10):
        p_1nbr_b0 *= (N10 - (k * (k - 1) + 1))
    ratio_1nbr_b0 = Fraction(p_1nbr_b0 * (r10 ** m10), rhs10)
    assert p_1nbr_b0 * (r10 ** m10) < rhs10

    # Triangular-block decomposition (3 + 2 + 2 + 3)
    p_tri_3223 = (
        (N10 - 1) * (N10 - 5)
        * N2_bound(N10, 7, 3)
        * N2_bound(N10, 21, 5)
        * N3_bound(N10, 43, 7)
    )
    ratio_tri_3223 = Fraction(p_tri_3223 * (r10 ** m10), rhs10)
    assert p_tri_3223 * (r10 ** m10) < rhs10

    # Triangular-block decomposition (3 + 3 + 3 + 1)
    p_tri_3331 = (
        (N10 - 1) * (N10 - 5)
        * N3_bound(N10, 7, 3)
        * N3_bound(N10, 31, 6)
        * (N10 - 73)
    )
    ratio_tri_3331 = Fraction(p_tri_3331 * (r10 ** m10), rhs10)
    assert p_tri_3331 * (r10 ** m10) < rhs10

    print(f"  K_10 at N={N10}, r={r10}, m={m10}, |Aut|={aut10}:")
    print(f"    Pure 1-neighbor (k=1..9):  ratio = {float(ratio_1nbr):.10f} < 1")
    print(f"    Block0 + 1-nbr  (k=3..9):  ratio = {float(ratio_1nbr_b0):.10f} < 1")
    print(f"    Tri-block (3+2+2+3):       ratio = {float(ratio_tri_3223):.10f} < 1")
    print(f"    Tri-block (3+3+3+1):       ratio = {float(ratio_tri_3331):.10f} < 1")
    print("    => Sharpens erdos811.tex Thm 1.6(iii) from K_11 to K_10 (single-step cyclic).\n")


def main():
    check_dihedral_free_action()
    brute_force_audit()
    exact_proofs()
    print("ALL TRACK A.1 EXACT ZERO-FLOAT CHECKS PASSED!")


if __name__ == "__main__":
    main()
