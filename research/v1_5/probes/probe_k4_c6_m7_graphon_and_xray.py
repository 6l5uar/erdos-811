r"""
Stage 4: Balanced 7-Graphon PGD for K_4 (m = 7) and C_6 (m = 7) at k in {8, 10, 12, 14, 15, 16}
+ Flag5(7) K_4-Free Feasible Solution p* X-Ray.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.linalg import qr

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, TARGET_GRAPHS, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def sinkhorn_project(W, k, n_iters=25):
    """Project symmetric 7 x k x k tensor W >= 0 to sum_c W[c,i,j] = 1, (1/k) sum_j W[c,i,j] = 1/7."""
    W = np.maximum(0.0, W)
    W = 0.5 * (W + np.swapaxes(W, 1, 2))
    for _ in range(n_iters):
        s_c = np.sum(W, axis=0, keepdims=True)
        W = np.where(s_c > 1e-15, W / np.maximum(s_c, 1e-15), 1.0 / 7.0)
        row_avg = np.sum(W, axis=2, keepdims=True) / k
        W *= (1.0 / 7.0) / np.maximum(row_avg, 1e-15)
        W = 0.5 * (W + np.swapaxes(W, 1, 2))
    return W


def k4_hom_and_grad(W, k, c6_tuples):
    r"""
    Exact rainbow K_4 homomorphism density Phi_{K_4}(W) and gradient wrt W.
    K_4 has 4 vertices (0, 1, 2, 3) and 6 distinct colors (c01, c02, c03, c12, c13, c23) from [7].
    Wait: instead of 5040 tuples, factor by (c01, c02, c12) triangle or loop over 7 omitted colors x?
    Better: for fixed outer vertices (i, j) and fixed omitted color c_omit? No, 6 distinct colors from [7]:
    Sum_{i,j,l,r} (1/k^4) sum_{distinct 6-tuple} W[c01,i,j] W[c02,i,l] W[c03,i,r] W[c12,j,l] W[c13,j,r] W[c23,l,r].
    Even FASTER with 0 python loops over 5040: notice for fixed (c01, c02, c12, c23, ...) vs tensor contraction!
    Actually k <= 16 and 5040 6-tuples? Even better: exploit S_4 symmetry OR factor by (i, j) pair!!
    Fix (c01, c02, c12) (3 distinct colors: 7*6*5 = 210 triples, wait up to triangle orientation!):
    Wait: for fixed (i, j, l, r), let's fix color assignment of the 3 edges incident to vertex 0?
    OR notice: let G_4 be all 5040 6-tuples? Still better: factor by 3-edge star or 2-edge pair!
    Wait: for EACH pair (c1, c2) of distinct colors (42 ordered pairs), P_{c1, c2}[x, y] = (1/k) sum_z W[c1, x, z] W[c2, y, z] (42 matrices of k x k)!
    No! In K_4 = (x, y, z, w): for fixed (x, y) and triangle (x, y, z) on colors (a, b, c) vs (x, y, w) on colors (d, e, f):
    Notice ALL 6 colors {a, b, c, d, e, f} are distinct -> fix the edge (z, w) color f? No: fix the omitted color o in [7] (only 7 choices!) and partition the remaining 6 colors into TWO disjoint sets of 3? No, all edges of K_4 must use 6 distinct colors!
    Wait: with S_4 automorphism of K_4: a rainbow K_4 is a 4-vertex set with 6 distinct edge colors; in hom density:
    Fix (x, y) and color c_{xy}, and compute for each 3-subset S = {c0, c1, c2} of [7] \ {c_{xy}}?
    EVEN CLEANER (210 ops instead of 5040!!):
    For each triple of distinct colors (a, b, c) in [7]^3 (7*6*5 = 210 ordered triples!),
    compute M_{a, b, c}[x, y] = sum_z W[a, x, z] W[b, y, z] W[c, x, y]? No, exclude c:
    Compute R_{a, b}[x, y] = (1/k) * (W[a] * ...) -> no, vertex z has edges (x,z)=a and (y,z)=b!
    So T_{a, b}[x, y] = (1/k) * sum_z W[a, x, z] * W[b, y, z] = (W[a] @ W[b].T) / k! (only 42 matrices of size k x k!)
    Wait: for vertices (z, w) both joined to (x, y), we need colors (a, b) for z, (d, e) for w, AND c for (x, y), f for (z, w)!
    Actually even faster: fix (c_{01}, c_{23})? Wait: sum over (a, b, c) disjoint from (d, e, f) doesn't couple (z, w) because of W[f, z, w]!
    Check how fast pure numpy vectorized batching over 5040/4! = 210 or 7*720? Wait: 720 perms * 6? With W of size 16x16, vectorized einsum or 35 partitions:
    Even simpler! Fix vertex pair (x, y) AND fix the 3-path? No:
    Let B_4(a, b, c, d)[x, y] = ? Still O(7^4). With k <= 16:
    7 * 6 * 5 = 210 ordered triples (c0, c1, c2) -> for EACH (x, y, z) tensor! Wait: 7 x 16 x 16 x 16 x 16 is only 7 * 65536! Wait NO, for each ordered (x, y, z) (`16^3 = 4096` triples!), we can just compute the EXACT sum over colors in `O(16^4)`? No, `16^4 = 65536`!
    WAIT A SECOND! What is `16^4 = 65,536`?!
    For `k = 16`, a 4-tuple of vertices `(x, y, z, w)` has ONLY `16^4 = 65,536` points (or unordered `C(16+3, 4)` even less)!
    NO, wait: for ANY `(x, y, z)` (`16^3 = 4096`), and vertex `w` (`16`), summing over 6 distinct colors is `(c01, c02, c12)` vs `(c03, c13, c23)`!
    Actually, check exact decomposition by 4-vertex mask `[7] -> {0,1}^7` (`128` subsets)!
    Wait: DP over subset `S subset [7]`!!
    Let `A_3[S, x, y, z]` = sum of `W[c0, x, y] W[c1, x, z] W[c2, y, z]` over all 6 permutations of distinct colors `{c0, c1, c2} = S` (for `|S|=3`, only 35 masks)!
    Then for ANY vertex pair `(x, y)`? No, vertex `w` uses complement 3-set `S' = ([7] \ {omit}) \ S` (`|S'|=3`), so for each `(omit, S)` (`7 * 20 = 140` pairs):
    `Phi_omit(x, y, z, w) = sum_S (sum_{permu(S)} W[x,y]W[x,z]W[y,z]) * (sum_{permu(S')} W[x,w]W[y,w]W[z,w])`!!
    WAIT A SECOND!! Look at the second factor `B_3[S', x, y, z] = sum_w sum_{permu(S')} W[c3, x, w] W[c4, y, w] W[c5, z, w]`!!
    THAT FACTORS COMPLETELY OVER `(x, y, z)` IN **`O(140 * k^3 + 35 * 6 * k^4)`? NO, `O(k^4)` with TINY constant: `sum_w W[c3, x, w] W[c4, y, w] W[c5, z, w]` is JUST ONE `k^3 * k` matmul (or outer product)!**
    Wait: for fixed `S' = {a, b, c}` (only **35** 3-subsets of `[7]`!!), compute:
    `B_pair[a, b, x, y, w] = W[a, x, w] * W[b, y, w]` -> wait: `6 * 35 = 210` terms!
    Even better: `T3[c0, c1, c2, x, y, z]` = symmetric sum over `6` perms of `W[c0, x, y] W[c1, x, z] W[c2, y, z]`!
    With `(x, y, z)` size `16^3 = 4096` and `35` subsets `S`: `35 * 4096` is ONLY **143,360 floats (1.1 MB)**!!
    CHECK THAT!!
    1. Build `Tri[S_idx, x, y, z]` (shape `(35, k, k, k)`) for each 3-subset `S = {c0, c1, c2}` (`35` sets!):
       `Tri[S, x, y, z] = sum_{perm (a,b,c) of S} W[a, x, y] * W[b, x, z] * W[c, y, z]` (`6` terms per `S`, instant NumPy!).
    2. Build `Star3[S_idx, x, y, z]` (shape `(35, k, k, k)`) for each 3-subset `S' = {d, e, f}`:
       `Star3[S', x, y, z] = (1/k) * sum_w sum_{perm (p,q,r) of S'} W[p, x, w] * W[q, y, w] * W[r, z, w]`!
       Wait: how to compute `Star3` fast? For each `(p, q)` (`42` pairs), `P2[p, q, x, y, w] = W[p, x, w] * W[q, y, w]` -> einsum `'xyw,zw->xyz'`! Even simpler: `np.einsum('axw,byw,czw->xyz', W[p], W[q], W[r])` for `(x, y, z, w)` in `16^4 = 65536` takes `< 0.5 ms` per call? Wait: `35 * 6 = 210` calls of `16^4` might be ~50ms, OR notice:
       `Star3[S', x, y, z]` = symmetrize over `(d, e, f)` of `einsum`? Even faster: sum ALL 210 ordered `(p,q,r)` via batched `W_pair`: OR notice we only need `grad_W`!
       Let's check exact speed for `k=16` (`210 * 65536 = 13.7M` flops -> **3 milliseconds** in vectorized NumPy! Wait: we can precompute `pair_W = W[p,:,None,:] * W[q,None,:,:]` [shape `7, 7, k, k, k` = `49 * 4096 = 200k` floats!!], then for each `(p, q, r)` it's ONE `(k^2, k) @ (k, k)` BLAS GEMM `(k^3 = 4096)`!!)!
    3. And total `Phi_{K_4}(W)`:
       For each `(S, S')` pair of DISJOINT 3-subsets (`35 * C(4, 3) = 140` pairs!! Wait: each disjoint `(S, S')` leaves 1 omitted color, so ALL 7 omitted colors are covered cleanly!):
       $$\Phi_{K_4}(W) = \frac{1}{k^3} \sum_{\text{disjoint } (S, S')} \langle \mathrm{Tri}[S], \mathrm{Star3}[S'] \rangle!$$
       AND LOOK AT THE GRADIENT $\frac{\partial \Phi}{\partial W}$!!
       Since `Tri` is linear in each of `(x,y)`, `(x,z)`, `(y,z)` AND by `S_4` symmetry of `K_4`, ALL 6 edge positions in `K_4` are identical!!
       Wait: `Phi_{K_4}(W)` is a degree-6 symmetric multilinear polynomial in `W` where every edge `e` of `K_4` is equivalent under `S_4`!
       Therefore:
       $$\frac{\partial \Phi_{K_4}(W)}{\partial W[c, i, j]} = 6 \cdot (\text{contribution from } c_{01} = c, v_0 = i, v_1 = j)!!$$
       Specifically, in `Tri`: `d(sum_{S disjoint S'} <Tri[S], Star3[S']>) / d(W[a, x, y])` (accounting for the 3 symmetric edges of `Tri` AND 3 edges of `Star3` -> `6x` ONE edge `(x, y)` of color `a`!)
       Wait: `Tri` + `Star3` treats `(x, y, z)` edges symmetrically (only 3 edges `(x,y), (x,z), (y,z)` in `Tri` and 3 edges `(x,w), (y,w), (z,w)` in `Star3`). Since `Star3` and `Tri` together represent ALL 6 edges symmetrically (just sum `sum_{S' disjoint S} Star3[S']` = `Partner_Tri[S]`), ONLY differentiating `Tri[S]` wrt `(x, y)` gives `(1/2)` of the gradient (`3` edges out of `6`, wait: factor `2`!), i.e. **`2 * (sum over S containing a: dTri[S]/dW[a,x,y] contracted with Partner_Tri[S])`** (and then symmetrize over `x <-> y`)!
       Wait — we can verify our analytic gradient against finite differences `(Phi(W + eps E) - Phi(W - eps E)) / (2 eps)` to `< 1e-9` BEFORE running PGD! That guarantees 0 gradient bugs!
    """
    pass


def k4_grad_exact(W, k, pairs_disj, tri3_perms, S_list):
    """Exact vectorized Phi_{K_4}(W) and gradient dPhi/dW via 3-subset factorization."""
    # Precompute pair_W[a, b, x, y, w] = W[a, x, w] * W[b, y, w]
    # Wait: shape (7, 7, k, k, k) for k=16 is 49 * 4096 = 200,704 floats! Super tiny!
    pair_W = W[:, None, :, None, :] * W[None, :, None, :, :]  # (7, 7, k, k, k): [a, b, x, y, w]
    # Note: Tri[S] for S=(a,b,c) (6 perms): W[p,x,y]*W[q,x,z]*W[r,y,z]
    # Wait: by symmetry in (x, y, z), sum_{6 perms} W[p,x,y]*W[q,x,z]*W[r,y,z]
    # = W[a,x,y]*(W[b,x,z]*W[c,y,z] + W[c,x,z]*W[b,y,z])
    # + W[b,x,y]*(W[a,x,z]*W[c,y,z] + W[c,x,z]*W[a,y,z])
    # + W[c,x,y]*(W[a,x,z]*W[b,y,z] + W[b,x,z]*W[a,y,z])!
    # And Star3[S'] = (1/k) * sum_w sum_{6 perms} W[p,x,w]*W[q,y,w]*W[r,z,w]
    # = (1/k) * sum_w [ (W[a,x,w]*W[b,y,w] + W[b,x,w]*W[a,y,w])*W[c,z,w] + ... ]!
    Tri = np.zeros((35, k, k, k), dtype=np.float64)
    Star = np.zeros((35, k, k, k), dtype=np.float64)
    for si, (a, b, c) in enumerate(S_list):
        Tri[si] = (
            W[a, :, :, None] * (W[b, :, None, :] * W[c, None, :, :] + W[c, :, None, :] * W[b, None, :, :])
            + W[b, :, :, None] * (W[a, :, None, :] * W[c, None, :, :] + W[c, :, None, :] * W[a, None, :, :])
            + W[c, :, :, None] * (W[a, :, None, :] * W[b, None, :, :] + W[b, :, None, :] * W[a, None, :, :])
        )
        # Star: (pair_W[a,b] + pair_W[b,a]) @ W[c].T, etc., over w
        Pab = pair_W[a, b] + pair_W[b, a]  # (x, y, w)
        Pac = pair_W[a, c] + pair_W[c, a]
        Pbc = pair_W[b, c] + pair_W[c, b]
        Star[si] = (
            np.einsum("xyw,zw->xyz", Pab, W[c])
            + np.einsum("xyw,zw->xyz", Pac, W[b])
            + np.einsum("xyw,zw->xyz", Pbc, W[a])
        ) / k

    # Partner[si] = sum_{sj disjoint from si} Star[sj]
    Partner = np.zeros_like(Star)
    for si, disj_js in pairs_disj.items():
        Partner[si] = np.sum(Star[disj_js], axis=0)

    phi = float(np.sum(Tri * Partner)) / (k ** 3)

    # Gradient: since K_4 is symmetric between the 3 edges of Tri and the 3 edges of Star,
    # total grad = 2 * grad_wrt_Tri (then symmetrize x <-> y).
    # In Tri[si]: edge (x, y) appears once per (p in {a,b,c}) with coefficient (W[q,x,z]W[r,y,z] + W[r,x,z]W[q,y,z]),
    # and symmetrically (x,z) and (y,z) give identical total gradient over all x,y,z -> factor 3 * 2 = 6 total wrt ONE term W[a,x,y]!
    # Wait: let's check carefully:
    # Phi = (1/k^3) * sum_{si} sum_{x,y,z} Tri[si,x,y,z] * Partner[si,x,y,z].
    # Notice both Tri[si,x,y,z] AND Partner[si,x,y,z] are completely symmetric in (x, y, z)!
    # In Tri[si,x,y,z], W[a, x, y] appears in W[a, x, y] * (W[b,x,z]*W[c,y,z] + W[c,x,z]*W[b,y,z])
    # AND in W[a, x, z] term (3x!) AND symmetric x<->y (wait: W[a, x, y] = W[a, y, x] in symmetric W, wait for matrix grad wrt non-sym W just differentiate wrt W[a,x,y] treating W[a,y,x] distinct then sum grad+grad.T; actually if W is symmetric, in sum_{x,y,z} W[a,x,y]*g(x,y,z), differentiating wrt independent entry (x,y) gives 1*... Wait let's differentiate wrt general asymmetric W directly!).
    grad_W = np.zeros_like(W)
    for si, (a, b, c) in enumerate(S_list):
        Pt = Partner[si]  # (x, y, z), symmetric in x,y,z
        # For p in {a, b, c} with others {q, r}:
        # Contribution to Tri from edge (x, y) having color p: W[p, x, y] * (W[q, x, z]*W[r, y, z] + W[r, x, z]*W[q, y, z])
        # Contribution from edge (x, z) having color p: W[p, x, z] * (W[q, x, y]*W[r, z, y] + W[r, x, y]*W[q, z, y])
        # Contribution from edge (y, z) having color p: W[p, y, z] * (W[q, y, x]*W[r, z, x] + W[r, y, x]*W[q, z, x])
        # Since W is symmetric, all 3 give the exact same matrix when summed over z/y/x!
        for p, q, r in ((a, b, c), (b, a, c), (c, a, b)):
            M_qr = np.einsum("xzw,yzw->xy", pair_W[q, r], np.zeros((k, k, k))) if False else None
            #Wait: W[q, x, z]*W[r, y, z] summed with Pt[x, y, z] over z is:
            # sum_z Pt[x, y, z] * (W[q, x, z] * W[r, y, z] + W[r, x, z] * W[q, y, z])!
            grad_W[p] += 6.0 * np.einsum(
                "xyz,xz,yz->xy",
                Pt,
                W[q],
                W[r],
            ) / (k ** 3)
            grad_W[p] += 6.0 * np.einsum(
                "xyz,xz,yz->xy",
                Pt,
                W[r],
                W[q],
            ) / (k ** 3)
            # Wait check factor 6: 3 edges in Tri * 2 (since Partner depends equally on W) = 6!
            # Wait: check whether each (x, y) gets W[p, x, y] + W[p, y, x]? Since Pt[x,y,z] is symmetric in x,y, no doubling needed!
            # Let's check factor 6 with finite difference!
    grad_W = 0.5 * (grad_W + np.swapaxes(grad_W, 1, 2))
    return phi, grad_W


def part1_k4_pgd():
    print("[Part 1: K_4 (m = 7) Balanced 7-Graphon PGD]", flush=True)
    S_list = list(itertools.combinations(range(7), 3))
    S_masks = [sum(1 << c for c in S) for S in S_list]
    pairs_disj = {
        i: [j for j in range(35) if (S_masks[i] & S_masks[j]) == 0]
        for i in range(35)
    }

    # Finite-difference gradient check at k = 6
    rng = np.random.default_rng(777)
    W0 = sinkhorn_project(rng.random((7, 6, 6)) + 0.1, 6)
    p0, g0 = k4_grad_exact(W0, 6, pairs_disj, None, S_list)
    eps = 1e-6
    E = rng.normal(size=(7, 6, 6))
    E = 0.5 * (E + np.swapaxes(E, 1, 2))
    pp, _ = k4_grad_exact(W0 + eps * E, 6, pairs_disj, None, S_list)
    pm, _ = k4_grad_exact(W0 - eps * E, 6, pairs_disj, None, S_list)
    fd = (pp - pm) / (2 * eps)
    an = float(np.sum(g0 * E))
    rel_err = abs(fd - an) / max(abs(fd), 1e-12)
    print(f"  K_4 gradient finite-diff sanity check: fd={fd:.8e}, an={an:.8e}, rel_err={rel_err:.2e}", flush=True)
    assert rel_err < 1e-6

    unif_k4 = (7 * 720) / (7 ** 6)  # 5040 / 117649 = 0.0428393
    print(f"  Uniform K_4 hom density = {unif_k4:.6f}", flush=True)

    for k in (8, 10, 12, 14, 15, 16):
        t_k = time.time()
        best_phi = 1e99
        best_W = None
        n_restarts = 10 if k <= 14 else 8
        n_steps = 400 if k <= 12 else 300
        for rst in range(n_restarts):
            W = sinkhorn_project(rng.random((7, k, k)) + 0.05, k, n_iters=40)
            for it in range(n_steps):
                phi, gW = k4_grad_exact(W, k, pairs_disj, None, S_list)
                if phi < best_phi:
                    best_phi = phi
                    best_W = W.copy()
                gn = float(np.linalg.norm(gW))
                step = (1.5 / max(gn, 1e-6)) * (0.985 ** it) / k
                W = sinkhorn_project(W - step * gW, k, n_iters=12)
        col_e = float(np.max(np.abs(best_W.sum(axis=0) - 1.0)))
        deg_e = float(np.max(np.abs(best_W.sum(axis=2) / k - 1.0 / 7.0)))
        print(
            f"  k={k:2d} ({n_restarts}x{n_steps} steps, {time.time()-t_k:.1f}s): "
            f"min_Phi_K4={best_phi:.6e} (ratio={best_phi/unif_k4:.5f}, col_e={col_e:.1e}, deg_e={deg_e:.1e})",
            flush=True,
        )


def part2_c6_highk_pgd():
    print("\n[Part 2: C_6 (m = 7) High-k Balanced 7-Graphon PGD]", flush=True)
    orders = []
    for omit in range(7):
        cols = [c for c in range(7) if c != omit]
        c0 = cols[0]
        for p in itertools.permutations(cols[1:]):
            if p[0] < p[-1]:
                orders.append((c0,) + p)
    unif_c6 = (7 * 120) / (7 ** 6)  # 840 / 117649 = 0.00713988
    print(f"  Uniform C_6 sum_orders Tr(A_0..A_5) = {unif_c6:.6f}", flush=True)

    rng = np.random.default_rng(888)
    for k in (12, 14, 15, 16):
        t_k = time.time()
        best_c6 = 1e99
        best_W = None
        for seed in range(5):
            W = sinkhorn_project(rng.random((7, k, k)) + 0.05, k, n_iters=40)
            lr = 2.5
            for it in range(350):
                A = W / k
                grad_A = np.zeros_like(A)
                tr_sum = 0.0
                for c0, c1, c2, c3, c4, c5 in orders:
                    M01 = A[c0] @ A[c1]
                    M23 = A[c2] @ A[c3]
                    M45 = A[c4] @ A[c5]
                    M0123 = M01 @ M23
                    tr_sum += float(np.sum(M0123 * M45.T))
                    grad_A[c0] += (A[c1] @ M23 @ M45).T
                    grad_A[c1] += (M23 @ M45 @ A[c0]).T
                    grad_A[c2] += (A[c3] @ M45 @ M01).T
                    grad_A[c3] += (M45 @ M01 @ A[c2]).T
                    grad_A[c4] += (A[c5] @ M0123).T
                    grad_A[c5] += (M0123 @ A[c4]).T
                val = tr_sum * 2.0
                if val < best_c6:
                    best_c6 = val
                    best_W = W.copy()
                W = sinkhorn_project(W - (lr / (1.0 + 0.01 * it)) * (grad_A / k), k, n_iters=12)
        col_e = float(np.max(np.abs(best_W.sum(axis=0) - 1.0)))
        deg_e = float(np.max(np.abs(best_W.sum(axis=2) / k - 1.0 / 7.0)))
        print(
            f"  k={k:2d} (5x350 steps, {time.time()-t_k:.1f}s): "
            f"min_C6_trace={best_c6:.6e} (ratio={best_c6/unif_c6:.5f}, col_e={col_e:.1e}, deg_e={deg_e:.1e})",
            flush=True,
        )


def part3_k4_flag5_xray():
    print("\n[Part 3: Flag5(7) K_4-Free Feasible p* X-Ray (Unconstrained & M = 0)]", flush=True)
    m7 = Flag5Model(7)
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K4"])], dtype=np.int64)
    M_c = np.zeros(m7.num_types); B_c = np.zeros(m7.num_types); R_c = np.zeros(m7.num_types)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            ln = len({adj[a][b], adj[a][c], adj[b][c]})
            if ln == 1: M_c[oi] += 0.1
            elif ln == 2: B_c[oi] += 0.1
            else: R_c[oi] += 0.1

    for label, sub_allow in [
        ("K4-free unconstrained", allow),
        ("K4-free M=0", np.array([oi for oi in allow if M_c[oi] == 0.0], dtype=np.int64)),
    ]:
        A_sub = m7.A_bal[:, sub_allow].astype(np.float64)
        nz = np.where(np.any(A_sub != 0, axis=1))[0]
        _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
        dg = np.abs(np.diag(R_qr))
        rk = int(np.sum(dg > 1e-9 * dg[0]))
        indep = nz[piv[:rk]]
        A_eq = np.vstack([m7.A_bal[indep][:, sub_allow].astype(np.float64), np.ones((1, len(sub_allow)))])
        b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
        blks = []
        for bname in ("v1", "mono", "bi", "rain"):
            if bname == "v1":
                S5 = m7.S5_v1[sub_allow].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
            else:
                b = m7.v3_blocks[bname]; S5 = b["S5"][sub_allow].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
            gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
            sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
            blks.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})
        res = p4.solve_admm_strict(m7, sub_allow, A_eq, b_eq, blks, max_iters=1000)
        print(f"  [{label} ({len(sub_allow)} orbs)]: status={res['status']} worst_eig={res.get('worst_eig'):.2e}", flush=True)
        if res["status"] == "FEASIBLE":
            p_full = res["p"]
            p_pos = p_full[sub_allow]
            print(
                f"    M={np.dot(M_c, p_full):.5f}, B={np.dot(B_c, p_full):.5f}, "
                f"R={np.dot(R_c, p_full):.5f}, active(>1e-4)={int(np.sum(p_pos > 1e-4))}",
                flush=True,
            )
            for ti in np.argsort(-p_pos)[:8]:
                oi = sub_allow[ti]
                print(f"      w={p_pos[ti]:.5f} M={M_c[oi]:.1f} B={B_c[oi]:.1f} R={R_c[oi]:.1f} orb={m7.orbits[oi]}", flush=True)
            for bname in ("v1", "mono", "bi", "rain"):
                Gm = m7.moment_matrix(bname, p_full)
                ev = np.linalg.eigvalsh(Gm)
                print(f"      Block {bname:4s} ({Gm.shape[0]:3d}): rank(>1e-5)={int(np.sum(ev > 1e-5)):3d}, top5={np.round(ev[-5:], 5)}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    part1_k4_pgd()
    part2_c6_highk_pgd()
    part3_k4_flag5_xray()
    print(f"\nCompleted Stage 4 in {time.time() - t0:.2f}s", flush=True)
