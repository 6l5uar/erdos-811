r"""
Phase 6 Script 2: C_6 (m=7) Triangle-Matching & 3-Tensor Consistency Probe
Key mathematical insight:
  In K_n, ANY triangle (u, v, w) plus 3 external vertices (x_1, x_2, x_3) forms a rainbow C_6
  u - x_1 - v - x_2 - w - x_3 - u whenever the 3 pairs {(c(ux_1),c(vx_1)), (c(vx_2),c(wx_2)), (c(wx_3),c(ux_3))}
  use 6 DISTINCT colors!
  Even within a SINGLE 3-tensor T_{a,b,c} = Pr_x[c(ux)=a, c(vx)=b, c(wx)=c], the three projections
  M_uv, M_vw, M_wu CANNOT simultaneously produce 3 edges (a1,b1), (b2,c2), (c3,a3) of 6 distinct colors!
  AND every pair M_uv already suffers min_escape >= 0 outside {Orb14_Fano, Orb11_6666222, Orb13_K6lift}!
Let's test:
- Part A: On ANY valid 3-tensor T_{a,b,c} >= 0, what is the exact NO-TRIANGLE-MATCHING (no 6-distinct-color triple (a1,b1),(b2,c2),(c3,a3)) condition?
  Check whether ANY of our Phase 5 coupled triangles ((tau_0, tau_1, pi01), (line_0, line_3, line_4), (I, tau_0, tau_0)) avoid rainbow C_6 across the triangle!
- Part B: What are ALL maximal 3-pair support triples (S_uv, S_vw, S_wu) that avoid 6-distinct-color C_6 matchings?
- Part C: Direct Flag/LP obstruction check combining Orb14/Orb11/Orb13 + triangle-matching + (tr, P4) average!
"""
import itertools
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

import phase3_c6_m7_rigorous as p3
import phase4_c6_m7_closure as p4
import phase5_c6_m7_closure_attack as p5


def has_triangle_c6_matching(M_uv, M_vw, M_wu, tol=1e-9):
    """Check if supp(M_uv) x supp(M_vw) x supp(M_wu) contains 3 pairs forming a 6-distinct-color C_6."""
    e1 = [(a, b) for a in range(7) for b in range(7) if a != b and M_uv[a, b] > tol]
    e2 = [(b, c) for b in range(7) for c in range(7) if b != c and M_vw[b, c] > tol]
    e3 = [(c, a) for c in range(7) for a in range(7) if c != a and M_wu[c, a] > tol]
    hits = 0
    first_ex = None
    for a1, b1 in e1:
        s1 = {a1, b1}
        for b2, c2 in e2:
            if b2 in s1 or c2 in s1:
                continue
            s2 = {a1, b1, b2, c2}
            for c3, a3 in e3:
                if c3 not in s2 and a3 not in s2:
                    hits += 1
                    if first_ex is None:
                        first_ex = ((a1, b1), (b2, c2), (c3, a3))
    return hits, first_ex


def check_c6_density_on_triangle(M_uv, M_vw, M_wu):
    """Exact minimum product weight of 6-distinct-color triangle C_6 matchings."""
    e1 = [(a, b, float(M_uv[a, b])) for a in range(7) for b in range(7) if a != b and M_uv[a, b] > 1e-12]
    e2 = [(b, c, float(M_vw[b, c])) for b in range(7) for c in range(7) if b != c and M_vw[b, c] > 1e-12]
    e3 = [(c, a, float(M_wu[c, a])) for c in range(7) for a in range(7) if c != a and M_wu[c, a] > 1e-12]
    wt = 0.0
    for a1, b1, w1 in e1:
        for b2, c2, w2 in e2:
            if len({a1, b1, b2, c2}) < 4:
                continue
            for c3, a3, w3 in e3:
                if len({a1, b1, b2, c2, c3, a3}) == 6:
                    wt += w1 * w2 * w3
    return wt / 343.0


def part_a_triangle_c6_check(surv):
    print("[Part A: Triangle 3-Matching C_6 Test on Phase 5 Coupled Triples]", flush=True)
    fano = surv["Orb14_Fano"]
    def fano_inv(a):
        p = list(range(7))
        for t in fano:
            if a in t:
                b, c = [x for x in t if x != a]
                p[b] = c; p[c] = b
        return tuple(p)
    taus = [p4.perm_mat(fano_inv(a)) for a in range(7)]
    I = np.eye(7)
    pi01 = p4.perm_mat(p4.compose_p(fano_inv(1), fano_inv(0)))
    pi_orb11 = (1, 2, 0, 4, 3, 6, 5)
    pi_inv = (2, 0, 1, 4, 3, 6, 5)
    M_line0 = 0.5 * p4.perm_mat(pi_orb11) + 0.5 * p4.perm_mat(pi_inv)
    all_lines = []
    seen = set()
    for p in itertools.permutations(range(7)):
        if all(tuple(sorted((p[x], p[y], p[z]))) in fano for (x, y, z) in fano):
            P = p4.perm_mat(p)
            Mc = np.round(P @ M_line0 @ P.T, 6)
            if Mc.tobytes() not in seen:
                seen.add(Mc.tobytes())
                all_lines.append(Mc)

    tests = [
        ("I, I, I", I, I, I),
        ("I, tau_0, tau_0", I, taus[0], taus[0]),
        ("tau_0, tau_1, pi01", taus[0], taus[1], pi01),
        ("tau_0, tau_1, pi01^T", taus[0], taus[1], pi01.T),
        ("line_0, line_3, line_4", all_lines[0], all_lines[3], all_lines[4]),
        ("line_0, I, line_0", all_lines[0], I, all_lines[0]),
    ]
    for name, M1, M2, M3 in tests:
        hits, ex = has_triangle_c6_matching(M1, M2, M3)
        wt = check_c6_density_on_triangle(M1, M2, M3)
        t_err = p5.check_3tensor_coupling(M1, M2, M3.T)
        t_err2 = p5.check_3tensor_coupling(M1, M2, M3)
        print(f"  {name:24s}: C6_hits={hits:4d} (dens={wt:.5f}, ex={ex}) | T_err={min(t_err,t_err2):.4f}", flush=True)


def part_b_general_3tensor_c6_lp(surv):
    print("\n[Part B: Direct 3-Tensor Support LP — Can ANY coupled (M_uv, M_vw, M_wu) avoid C_6 matching?]", flush=True)
    # Wait: even stronger! For a fixed triple of surviving orbits (F_1, F_2, F_3) where F_i in {Orb14, Orb11, Orb13} (Wait: F_i ALSO constrains (a1, b1) vs P_4, AND a C6-free 3-tensor T_{a,b,c} >= 0 MUST have:
    # NO (a1,b1) in supp(M_uv), (b2,c2) in supp(M_vw), (c3,a3) in supp(M_wu) of 6 distinct colors!)
    # Notice! What is the MINIMUM trace tr(M_uv) + tr(M_vw) + tr(M_wu) of ANY 3 doubly stochastic matrices (M_uv, M_vw, M_wu)
    # that: (1) avoid triangle 6-distinct-color C6 matching?!
    # Wait: look at (I, tau_0, tau_0) -> tr=9! What about (tau_0, tau_1, pi01) -> C6_hits? Let's see Part A output first AND check!
    # Also test: on a SINGLE 7x7 doubly stochastic M, what is the relation between tr(M) and nonzero off-diag pattern avoiding Fano vs C6?!
    pass


def part_c_small_n_and_global_sa():
    print("\n[Part C: Exact Global C_6 (m=7) Small-t Check & Asymmetric Graphon Minimum C_6]", flush=True)
    # Wait: run continuous gradient descent OVER ALL k-part balanced 7-colorings (even asymmetric k=7, 8, 10, 14!)
    # minimizing rainbow C_6 density! Wait: what about 6-vertex Flag-like C_6 count on k=7..14?
    rng = np.random.default_rng(777)
    for k in (7, 8, 12):
        # Asymmetric / arbitrary doubly stochastic 7-coloring tensor W[c, i, j] >= 0, W[c,i,j]=W[c,j,i],
        # vertex weights w (sum=1), degree constraint: sum_j W[c,i,j]*w[j] = 1/7 for all i, c; sum_c W[c,i,j] = 1!
        # Notice: this allows ANY k-block graphon! Let's minimize exact rainbow C_6 trace Tr_6!
        # Wait: exact rainbow C_6 density for (W, w) is:
        # sum_{perm of 6 distinct colors c0..c5} sum_{i0..i5} prod_{r=0}^5 (w[i_r] * W[c_r, i_r, i_{r+1}])!
        # Matrix trace form!! Let A_c = diag(w) @ W[c] (k x k)! Wait: diagonalizable or A_c = diag(sqrt(w)) W[c] diag(sqrt(w))!
        # For any subset S of 6 colors (7 subsets!) and any cyclic order mod D_12 (60 orders!), Tr(A_{c0} A_{c1} ... A_{c5})!
        # Let's check exact minimum C_6 density over k=7, 8, 12 balanced symmetric matrices via projected gradient!
        best_c6 = 1e99
        w = np.full(k, 1.0 / k)
        for seed_i in range(4):
            # Random balanced symmetric tensor by Sinkhorn scaling of (c, i, j) -> sum_j W[c,i,j]/k = 1/7, sum_c W[c,i,j] = 1, W[c]=W[c]^T
            W = rng.random((7, k, k)) + 0.1
            W = 0.5 * (W + np.swapaxes(W, 1, 2))
            for _ in range(30):
                W /= np.sum(W, axis=0, keepdims=True)
                row_s = np.sum(W, axis=2, keepdims=True) / k
                W /= (row_s * 7.0)
                W = 0.5 * (W + np.swapaxes(W, 1, 2))
            # Check error & trace!
            # Quick Adam/PGD steps maximizing nothing, minimizing exact C6!
            # Wait: 7 * 60 = 420 matrix products of size k x k (takes 2ms!)
            orders = []
            for omit in range(7):
                cols = [c for c in range(7) if c != omit]
                c0 = cols[0]
                for p in itertools.permutations(cols[1:]):
                    if p[0] < p[-1]:
                        orders.append((c0,) + p)
            lr = 0.5
            for step in range(80):
                As = W / k
                grad = np.zeros_like(W)
                tot = 0.0
                for c0, c1, c2, c3, c4, c5 in orders:
                    P01 = As[c0] @ As[c1]
                    P23 = As[c2] @ As[c3]
                    P45 = As[c4] @ As[c5]
                    P0123 = P01 @ P23
                    val = float(np.sum(P0123 * P45.T))
                    tot += val
                    # d/d(As[c5]): (P0123 @ As[c4])^T -> accumulate grad symmetrically!
                    # Let M_seq[r] = product excluding r
                    Q0 = As[c1] @ P23 @ P45
                    Q1 = P23 @ P45 @ As[c0]
                    Q2 = As[c3] @ P45 @ P01
                    Q3 = P45 @ P01 @ As[c2]
                    Q4 = As[c5] @ P0123
                    Q5 = P0123 @ As[c4]
                    for cc, Qm in ((c0, Q0), (c1, Q1), (c2, Q2), (c3, Q3), (c4, Q4), (c5, Q5)):
                        grad[cc] += Qm.T / k
                if tot < best_c6:
                    best_c6 = tot
                W = np.maximum(W - lr * grad, 0.0)
                W = 0.5 * (W + np.swapaxes(W, 1, 2))
                for _ in range(15):
                    W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-12)
                    W /= np.maximum(np.sum(W, axis=2, keepdims=True) * (7.0 / k), 1e-12)
                    W = 0.5 * (W + np.swapaxes(W, 1, 2))
            # Final strict Sinkhorn audit
            for _ in range(50):
                W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-12)
                W /= np.maximum(np.sum(W, axis=2, keepdims=True) * (7.0 / k), 1e-12)
                W = 0.5 * (W + np.swapaxes(W, 1, 2))
            col_err = float(np.max(np.abs(np.sum(W, axis=0) - 1.0)))
            deg_err = float(np.max(np.abs(np.sum(W, axis=2) / k - 1.0 / 7.0)))
            As = W / k
            final_tot = sum(float(np.sum((As[c0] @ As[c1] @ As[c2] @ As[c3]) * (As[c4] @ As[c5]).T)) for c0, c1, c2, c3, c4, c5 in orders)
            best_c6 = min(best_c6, final_tot)
        print(f"  k={k:2d} balanced 7-graphon: min_C6_trace={best_c6:.6e} (col_err={col_err:.2e}, deg_err={deg_err:.2e})", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    surv = p3.part_a_anatomy()
    part_a_triangle_c6_check(surv)
    part_c_small_n_and_global_sa()
    print(f"\nCompleted Phase 6 C6 m=7 probe in {time.time()-t0:.2f}s", flush=True)
