r"""
Stage 1B: Zero-Escape Geometry of C_6 at m = 7 (Orb 7, Orb 8, Orb 14) & K_8 Blowup Endgame Audit.

Part A: Exact asymptotic K_8(F_2^3) blowup transition matrices for m = 7 and their sym4_m7 escapes
        against Orb 7, Orb 8, and Orb 14 (Fano).
Part B: Zero-escape boundary / stability radius along rays M(eps) = (1 - eps) * I_7 + eps * A,
        plus adversarial minimization of max_{P in Z_i} <M, P> among zero-escape matrices M.
Part C: 3-vertex cycle-type composition audit (Z_7 vs Z_7/Z_8/Z_14), non-Fano Fano-complement
        algebraic identity, and finite K_64 / K_120 (m = 7) non-Fano defect C_6 counts.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

import phase3_c6_m7_rigorous as p3
from probe_c6_m7_3vertex_coupling import sym4_m7
from probe_c6_m7_stability_and_fano import FastSym4M7, get_zero_perms_modulo_aut


def perm_to_mat(p):
    M = np.zeros((7, 7), dtype=np.float64)
    for i in range(7):
        M[i, p[i]] = 1.0
    return M


def cycle_type(p):
    vis = [False] * 7
    cs = []
    for i in range(7):
        if not vis[i]:
            c = 0
            x = i
            while not vis[x]:
                vis[x] = True
                x = p[x]
                c += 1
            cs.append(c)
    return tuple(sorted(cs))


def make_fano_blowup_mats():
    # Base F_2^3 on parts {0..7}: color(x, y) = (x ^ y) - 1 in 0..6, so d in 1..7 corresponds to color c0 = d - 1.
    # For u in P_x, v in P_y (x ^ y = d):
    #   6 other parts z != x, y give color(x, z) = a != c0 and color(z, y) = (x^z ^ y^z) - 1?
    #   Wait: (x^z) in 1..7 => z=x^c1, then (y^z) = (x^d)^(x^c1) = d^c1!
    #   Plus internal vertices z in P_x \ {u} (weight 1/8) and z in P_y \ {v} (weight 1/8).
    # Asymptotically (weight 1 per part, normalized by 1/8? Wait: 6 external parts + 1 internal P_x + 1 internal P_y = 8 parts,
    # and in K_8 blowup, weight of each color from u is 1/8? Yes! Sum of colors from u to each external part is 1,
    # Wait: total vertices = 8t, each color degree from u is t (1 internal? No, t-1 internal edges vs 7 external -> internal degree t/7!).
    # Exact balanced K_{7t+1} blowup with 8 equal parts of size 7r (so total = 56r, color degree 8r):
    #   - If internal balanced 7-coloring inside each part has each color degree r (roughly r-1 + 1),
    #     then to the 6 other external parts P_z: 7r weight on (a, b) with (a+1)^(b+1) = d -> 7/8!
    #     To internal P_x: u has r neighbors of EACH color b in [7], all connected to P_y in color c0 = d-1 -> weight 1/8 on row c0!
    #     To internal P_y: v has r neighbors of EACH color a in [7], all connected to P_x in color c0 = d-1 -> weight 1/8 on col c0!
    # Let's check row/col sum = 7/8 + 1/8 = 1.0! Exact!
    d = 1  # color c0 = 0
    c0 = 0
    M_diff = np.zeros((7, 7), dtype=np.float64)
    for a in range(7):
        if a == c0:
            continue
        b = ((a + 1) ^ d) - 1
        M_diff[a, b] += 7.0 / 8.0
        M_diff[a, c0] += 1.0 / 8.0
    for b in range(7):
        if b == c0:
            M_diff[c0, b] += 2.0 / 8.0
        else:
            M_diff[c0, b] += 1.0 / 8.0
    assert np.allclose(M_diff.sum(axis=0), 1.0)
    assert np.allclose(M_diff.sum(axis=1), 1.0)

    M_same_J = (7.0 / 8.0) * np.eye(7) + (1.0 / 8.0) * np.full((7, 7), 1.0 / 7.0)
    # Also recursive F_2^3 inside part (same permutation as I7 since P_{x'} -> P_{y'} agrees with XOR? Wait: inside P_x, 8 subparts give I7 on 7/8, leaving 1/8^2!):
    M_same_rec = (63.0 / 64.0) * np.eye(7) + (1.0 / 64.0) * np.full((7, 7), 1.0 / 7.0)
    return M_diff, M_same_J, M_same_rec


def max_perm_overlap(M, z_mats):
    return max(float(np.sum(M * P)) for P in z_mats)


def min_l1_dist(M, z_mats):
    return min(float(np.sum(np.abs(M - P))) for P in z_mats)


def bisect_zero_escape(fast_eval, obj_o, A, B, steps=12, tol=1e-7):
    """Find max eps in [0, 1] such that sym4_m7((1-eps)*A + eps*B) <= tol, assuming A has ~0 escape."""
    val1 = fast_eval.eval(obj_o, B)
    if val1 is not None and val1 <= tol:
        return 1.0, val1
    lo, hi = 0.0, 1.0
    for _ in range(steps):
        mid = 0.5 * (lo + hi)
        M = (1.0 - mid) * A + mid * B
        v = fast_eval.eval(obj_o, M)
        if v is not None and v <= tol:
            lo = mid
        else:
            hi = mid
    M_best = (1.0 - lo) * A + lo * B
    return lo, fast_eval.eval(obj_o, M_best)


def part_a_blowup_and_rays():
    orbs = p3.get_15_orbits_and_sols()
    fast_eval = FastSym4M7()
    rng = np.random.default_rng(2026)

    M_diff, M_same_J, M_same_rec = make_fano_blowup_mats()
    print("[Part A: Exact Asymptotic K_8 Blowup Matrices vs Orb 7, Orb 8, Orb 14]", flush=True)
    for oi in (7, 8, 14):
        ts_set = set(orbs[oi][0])
        obj_o = fast_eval.obj_for_orb(ts_set)
        print(
            f"  Orb {oi:2d}: M_diff={fast_eval.eval(obj_o, M_diff):.6f}, "
            f"M_same_J={fast_eval.eval(obj_o, M_same_J):.6f}, "
            f"M_same_rec={fast_eval.eval(obj_o, M_same_rec):.6f}",
            flush=True,
        )

    # Also test convex mix (1-w)*I7 + w*M_diff on Fano:
    fano_obj = fast_eval.obj_for_orb(set(orbs[14][0]))
    eps_diff, esc_diff = bisect_zero_escape(fast_eval, fano_obj, np.eye(7), M_diff, steps=14)
    print(f"  Ray I7 -> M_diff against Fano: max eps_zero = {eps_diff:.6f} (esc={esc_diff:.2e})", flush=True)

    print("\n[Part B: Zero-Escape Boundary / Stability Radius for Orb 7, Orb 8, Orb 14]", flush=True)
    sinkhorn_20 = []
    for _ in range(20):
        A = rng.random((7, 7)) + 0.02
        for _ in range(40):
            A /= A.sum(axis=1, keepdims=True)
            A /= A.sum(axis=0, keepdims=True)
        sinkhorn_20.append(A)

    test_perms = [
        ("swap(0,1)", (1, 0, 2, 3, 4, 5, 6)),
        ("3-cyc(012)", (1, 2, 0, 3, 4, 5, 6)),
        ("4-cyc(0123)", (1, 2, 3, 0, 4, 5, 6)),
        ("7-cyc", (1, 2, 3, 4, 5, 6, 0)),
        ("inv(1,2,2,2)", (0, 2, 1, 4, 3, 6, 5)),
        ("3,2,2", (1, 2, 0, 4, 3, 6, 5)),
    ]

    I7 = np.eye(7)
    J7 = np.full((7, 7), 1.0 / 7.0)
    orb_zero = {}

    for oi in (7, 8, 14):
        ts_set = set(orbs[oi][0])
        obj_o = fast_eval.obj_for_orb(ts_set)
        zp = get_zero_perms_modulo_aut(ts_set)
        orb_zero[oi] = zp
        z_mats = [perm_to_mat(p) for p in zp]
        ctypes = sorted({cycle_type(p) for p in zp})
        print(f"\n--- Orbit {oi} (|Z|={len(zp)}, cycle_types={ctypes}) ---", flush=True)

        worst_ov = 7.0
        worst_l1 = 0.0
        worst_desc = "I7"

        def record(desc, M):
            nonlocal worst_ov, worst_l1, worst_desc
            ov = max_perm_overlap(M, z_mats)
            l1 = min_l1_dist(M, z_mats)
            if ov < worst_ov:
                worst_ov = ov
                worst_l1 = l1
                worst_desc = f"{desc} (ov={ov:.4f}, l1={l1:.4f})"

        for name, tp in test_perms:
            eps, _ = bisect_zero_escape(fast_eval, obj_o, I7, perm_to_mat(tp), steps=12)
            M = (1.0 - eps) * I7 + eps * perm_to_mat(tp)
            ov = max_perm_overlap(M, z_mats)
            print(f"  Ray I7 -> {name:14s}: eps_zero={eps:.5f}, max_Z_overlap={ov:.4f}/7", flush=True)
            record(f"I7->{name}@{eps:.4f}", M)

        eps_j, _ = bisect_zero_escape(fast_eval, obj_o, I7, J7, steps=12)
        MJ = (1.0 - eps_j) * I7 + eps_j * J7
        print(f"  Ray I7 -> J/7           : eps_zero={eps_j:.5f}, max_Z_overlap={max_perm_overlap(MJ, z_mats):.4f}/7", flush=True)
        record(f"I7->J7@{eps_j:.4f}", MJ)

        # Rays from every distinct Z_i perm to J7 or other Z_i perms or Sinkhorn
        for si, S in enumerate(sinkhorn_20):
            eps_s, _ = bisect_zero_escape(fast_eval, obj_o, I7, S, steps=12)
            MS = (1.0 - eps_s) * I7 + eps_s * S
            record(f"I7->Sink{si}@{eps_s:.4f}", MS)

        if len(zp) >= 2:
            M_avg_Z = sum(z_mats) / len(z_mats)
            esc_avg = fast_eval.eval(obj_o, M_avg_Z)
            print(f"  Uniform avg of Z_{oi} (overlap={max_perm_overlap(M_avg_Z, z_mats):.4f}/7): sym4_m7 = {esc_avg:.6f}", flush=True)
            if len(zp) >= 2:
                # 50/50 blend of two Z perms and ray I7 -> avg_Z
                eps_az, _ = bisect_zero_escape(fast_eval, obj_o, I7, M_avg_Z, steps=12)
                Maz = (1.0 - eps_az) * I7 + eps_az * M_avg_Z
                print(f"  Ray I7 -> avg(Z_{oi})   : eps_zero={eps_az:.5f}, max_Z_overlap={max_perm_overlap(Maz, z_mats):.4f}/7", flush=True)
                record(f"I7->avgZ@{eps_az:.4f}", Maz)
                M50 = 0.5 * z_mats[0] + 0.5 * z_mats[1]
                print(f"  0.5*zp[0] + 0.5*zp[1]   : sym4_m7 = {fast_eval.eval(obj_o, M50):.6f}", flush=True)
                eps_z1, _ = bisect_zero_escape(fast_eval, obj_o, I7, z_mats[1], steps=12)
                Mz1 = (1.0 - eps_z1) * I7 + eps_z1 * z_mats[1]
                print(f"  Ray I7 -> zp[1]         : eps_zero={eps_z1:.5f}, max_Z_overlap={max_perm_overlap(Mz1, z_mats):.4f}/7", flush=True)
                record(f"I7->zp1@{eps_z1:.4f}", Mz1)

        # Random multi-ray shrinking from midpoint between I7 and J7 / Sinkhorn
        for trial in range(15):
            # Convex comb of I7 and a sparse permutation mixture
            k_p = rng.integers(2, 6)
            w = rng.dirichlet(np.ones(k_p))
            B = sum(wi * perm_to_mat(tuple(rng.permutation(7))) for wi, _ in zip(w, range(k_p)))
            eps_b, _ = bisect_zero_escape(fast_eval, obj_o, I7, B, steps=12)
            MB = (1.0 - eps_b) * I7 + eps_b * B
            record(f"RandPermMix{trial}@{eps_b:.4f}", MB)

        print(f"  --> LOWEST max_Z_overlap found with sym4_m7<=1e-7: {worst_ov:.4f}/7 ({worst_desc})", flush=True)

    return orbs, orb_zero, fast_eval


def part_c_endgame(orbs, orb_zero, fast_eval):
    print("\n[Part C: 3-Vertex Cycle Compatibility, Non-Fano Complement Identity, & K_8 Blowup Defect Audit]", flush=True)
    # 1. Check square of Z_7's (3,2,2) perm (3,1,1,1,1) against Orb 7, 8, 14
    p322 = (1, 2, 0, 4, 3, 6, 5)
    for oi in (7, 8, 14):
        ts_set = set(orbs[oi][0])
        obj_o = fast_eval.obj_for_orb(ts_set)
        # Check all permutations in Z_7 and squares of Z_7 against EVERY relabeling of Orb oi? Even simpler:
        # Check if Z_7 has elements outside Z_7's cycle types after squaring:
        zp7 = orb_zero[7]
        sqs = {tuple(p[p[i]] for i in range(7)) for p in zp7}
        sq_cts = {cycle_type(q) for q in sqs}
        # Minimum escape of (3,1,1,1,1) on Orb 7, 8, 14
        # Wait: relabeling of Orb oi changes conjugates; test ALL conjugates? Or test min sym4_m7 across S_7 perms of cycle type (3,1,1,1,1)!
        if oi == 7:
            print(f"  Squares of Z_7 perms: count={len(sqs)}, cycle_types={sorted(sq_cts)}", flush=True)
        min_sq_esc = 999.0
        for p in itertools.permutations(range(7)):
            if cycle_type(p) == (1, 1, 1, 1, 3):
                e = fast_eval.eval(obj_o, perm_to_mat(p))
                if e < min_sq_esc:
                    min_sq_esc = e
        print(f"  Min sym4_m7 across ALL 70 cycle-(1,1,1,1,3) perms on Orb {oi:2d} = {min_sq_esc:.6f}", flush=True)

    # 2. Algebraic complement identity for Fano on [7]
    fano_set = set(orbs[14][0])
    all_triples = list(itertools.combinations(range(7), 3))
    non_fano = [T for T in all_triples if T not in fano_set]
    counts = []
    for T in non_fano:
        comp = set(range(7)) - set(T)
        hits = [L for L in fano_set if set(L).issubset(comp)]
        counts.append(len(hits))
    print(
        f"  Fano algebraic lemma: {len(non_fano)}/35 non-Fano triples each have "
        f"{set(counts)} Fano line in [7]\\T (min={min(counts)}, max={max(counts)})!",
        flush=True,
    )

    # 3. Finite K_64 & K_120 audit: start from K_8 blowup (parts of size s in {8, 15})
    # Pick random balanced internal colorings inside part 0 (avoiding or breaking F_2^3), count rainbow C_6 using 1 internal edge in part 0!
    rng = np.random.default_rng(77)
    for part_sz in (8, 15):
        n = 8 * part_sz
        col = [[-1] * n for _ in range(n)]
        for u in range(n):
            pu, iu = divmod(u, part_sz)
            for v in range(u + 1, n):
                pv, iv = divmod(v, part_sz)
                if pu != pv:
                    c = (pu ^ pv) - 1
                else:
                    # Non-Fano internal coloring: cyclic (iv - iu) % 7
                    c = (iv - iu) % 7
                col[u][v] = col[v][u] = c
        # Sample rainbow C_6 containing internal edge (0, 1) of part 0 (so u=0, v=1 in part 0):
        # Also test non-Fano internal 3-path 0 -> x1 -> x2 inside part 0 with (c1, c2, c3) NOT a Fano line!
        found_c6 = 0
        sample_wit = None
        for x1 in range(1, part_sz):
            for x2 in range(part_sz):
                if x2 == 0 or x2 == x1:
                    continue
                c01 = col[0][x1]
                c12 = col[x1][x2]
                if c01 == c12:
                    continue
                # Check if we can extend 0->x1->x2 into a rainbow C_6 via external parts P_3..P_7!
                # Just count 1 representative per external part pattern
                rem_parts = [p for p in range(1, 8)]
                # Try completing 0 -> x1 -> x2 -> y3 -> y4 -> y5 -> 0 with y3 in P_p3, y4 in P_p4, y5 in P_p5
                for p3_p, p4_p, p5_p in itertools.permutations(rem_parts, 3):
                    # Colors from P_0 to P_{p3}, P_{p3} to P_{p4}, P_{p4} to P_{p5}, P_{p5} to P_0:
                    c23 = (0 ^ p3_p) - 1
                    c34 = (p3_p ^ p4_p) - 1
                    c45 = (p4_p ^ p5_p) - 1
                    c50 = (p5_p ^ 0) - 1
                    cs = (c01, c12, c23, c34, c45, c50)
                    if len(set(cs)) == 6:
                        # Any choice of (y3, y4, y5) in P_{p3} x P_{p4} x P_{p5} gives a valid rainbow C_6!
                        found_c6 += part_sz ** 3
                        if sample_wit is None:
                            sample_wit = (0, x1, x2, p3_p * part_sz, p4_p * part_sz, p5_p * part_sz, cs)
        print(
            f"  K_{n} (8 x {part_sz}, cyclic mod 7 inside P_0): rainbow C_6 via length-2 path in P_0 = {found_c6:,} "
            f"(sample={sample_wit})",
            flush=True,
        )


def main():
    t0 = time.time()
    orbs, orb_zero, fast_eval = part_a_blowup_and_rays()
    part_c_endgame(orbs, orb_zero, fast_eval)
    print(f"\nCompleted Stage 1B in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
