r"""
Stage 2B: Balanced 7-Graphon PGD for K_2 + \overline{K_3} & K_5 - P_4 (m = 7)
+ Coupled 3-Marginal TB3 Triangle-Attachment Separation Inside Flag5(7).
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
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase8_k2i3_m7_joint as k2j
from probe_k4_c6_m7_graphon_and_xray import sinkhorn_project


def k2i3_hom_and_grad(W, k, parts_by_c0):
    r"""
    Exact rainbow homomorphism density Phi_{K2+I3}(W) and gradient wrt symmetric W (7 x k x k).
    Edges: (0,1)=c0, (0,2)=a1, (1,2)=b1, (0,3)=a2, (1,3)=b2, (0,4)=a3, (1,4)=b3
    where {c0, a1, b1, a2, b2, a3, b3} is a permutation of [7].
    Let Q[a, b, x, y] = (1/k) * sum_z W[a, x, z] * W[b, y, z] = (W[a] @ W[b].T) / k.
    Actually even faster: by symmetry of the 3 leaves {2,3,4}, fix unordered 3-sets of ordered pairs
    {p1, p2, p3} partitioning [7] \ {c0} (only 120 ordered-pair-triples / 6? Wait: 6! / 3! = 120!)
    """
    Q = np.einsum("axz,byz->abxy", W, W) / k  # (7, 7, k, k)
    grad_Q = np.zeros_like(Q)
    grad_W = np.zeros_like(W)
    phi = 0.0
    inv_k2 = 1.0 / (k * k)

    for c0, triples_6 in enumerate(parts_by_c0):
        # triples_6: arrays a1,b1,a2,b2,a3,b3 of length 120 (all 6! / 3! unordered 3-sets of pairs -> mult=6 each)
        a1, b1, a2, b2, a3, b3 = triples_6
        Q1 = Q[a1, b1]  # (120, k, k)
        Q2 = Q[a2, b2]
        Q3 = Q[a3, b3]
        S_c0 = 6.0 * np.sum(Q1 * Q2 * Q3, axis=0)  # (k, k)
        Wc0 = W[c0]
        phi += float(np.sum(Wc0 * S_c0)) * inv_k2
        grad_W[c0] += S_c0 * inv_k2
        # Backprop through Q1, Q2, Q3: d(Wc0 * 6 * Q1 * Q2 * Q3) / dQ1 = 6 * inv_k2 * Wc0 * Q2 * Q3
        base = (6.0 * inv_k2) * Wc0[None, :, :]
        dQ1 = base * Q2 * Q3
        dQ2 = base * Q1 * Q3
        dQ3 = base * Q1 * Q2
        for idx in range(len(a1)):
            grad_Q[a1[idx], b1[idx]] += dQ1[idx]
            grad_Q[a2[idx], b2[idx]] += dQ2[idx]
            grad_Q[a3[idx], b3[idx]] += dQ3[idx]

    # Backprop Q[a, b, x, y] = (1/k) * sum_z W[a, x, z] * W[b, y, z]
    grad_W += np.einsum("abxy,byz->axz", grad_Q, W) / k
    grad_W += np.einsum("abxy,axz->byz", grad_Q, W) / k
    grad_W = 0.5 * (grad_W + np.swapaxes(grad_W, 1, 2))
    return phi, grad_W


def build_k2i3_parts():
    parts = []
    for c0 in range(7):
        rem = [c for c in range(7) if c != c0]
        lst = []
        for p in itertools.permutations(rem):
            p1, p2, p3 = (p[0], p[1]), (p[2], p[3]), (p[4], p[5])
            if p1 < p2 < p3:
                lst.append((p[0], p[1], p[2], p[3], p[4], p[5]))
        arr = np.array(lst, dtype=np.int64)
        assert len(arr) == 120
        parts.append((arr[:, 0], arr[:, 1], arr[:, 2], arr[:, 3], arr[:, 4], arr[:, 5]))
    return parts


def k5p4_hom_and_grad(W, k, all_7perms):
    r"""
    Exact rainbow homomorphism density Phi_{K5-P4}(W) and gradient wrt symmetric W (7 x k x k).
    Edges: (0,1), (0,2), (0,3), (1,2), (1,3), (2,4), (3,4).
    Note: fix pair (u, v) = (2, 3), vertex 4 gives Q[c24, c34, u, v].
    Fix edge (x, y) = (0, 1) of color c01:
      Sum_{u, v} W[c02, x, u] W[c12, y, u] W[c03, x, v] W[c13, y, v] Q[c24, c34, u, v]!
    Wait: for fixed c01 and fixed (c02, c12, c03, c13), notice:
      M_pair[c02, c12, x, y, u] = W[c02, x, u] * W[c12, y, u] (42 matrices of size k x k x k)!
      Wait: sum_{x, y} W[c01, x, y] * W[c02, x, u] * W[c12, y, u] * W[c03, x, v] * W[c13, y, v]
      Let's compute EXACT 5-vertex hom density cleanly in ~5ms for k<=12!
      Even faster: for fixed (u, v) and (c01, c02, c12, c03, c13):
      Look at R[c02, c12, c01, u, y] = sum_x W[c01, x, y] * W[c02, x, u] -> still 7^3.
      Actually group by (c24, c34) = (e4u, e4v) (only 42 ordered pairs!) and notice the other 5 colors are a 5-perm of [7] \ {e4u, e4v}!
      For k <= 12, k^2 = 144: compute `H4[S5_mask_or_pair, u, v]`?
      Look! Sum_{4} W[c24, u, z] W[c34, v, z] = Q[c24, c34, u, v].
      For a fixed 5-tuple of colors (c01, c02, c12, c03, c13) (only 7*6*5*4*3 = 2,520, or with S_2(0,1) x S_2(2,3) symmetry wait: even 2,520 batched is small? Wait: why loop 2,520?):
      DO 2-STEP FACTORIZATION:
      Step A: T[a, b, x, y, u] = W[a, x, u] * W[b, y, u]  (shape 7, 7, k, k, k -> for k=12: 49 * 1728 = 84k floats!).
      Wait: for fixed (c01) (7 choices) and (a, b) = (c02, c12), (c, d) = (c03, c13):
      Actually notice for FIXED (x, y) and c01, vertices u and v DECOUPLE COMPLETELY except through Q[c24, c34, u, v]!!
      HOLD ON! Factor at the (c24, c34) pair instead OR factor at (x, y):
      Wait: fix omitted pair of colors {c24, c34} (42 ordered pairs) -> remaining 5 colors:
      Wait: `sum_x sum_y W[c01, x, y] * ...` -> at `k=12`, `(x, y, u, v)` has `12^4 = 20,736`, too many to multiply 2520 times, whereas:
      Precompute `A3[c01, c02, c12, x, y, u] = W[c01, x, y] * W[c02, x, u] * W[c12, y, u]`? Shape `343 * 1728 = 592k`.
      Wait: why not sum over `(c03, c13)` and `(c24, c34)` FIRST?!
      Let `Q_s[S2, u, v] = Q[a, b, u, v] + Q[b, a, u, v]`? No, `(u, v)` is asymmetric unless we fix ordered `(a, b) = (c24, c34)` (`42` pairs), Wait: `(0, 1)` only cares which colors `{a, b}` were used on `4`!
      Wait: if we fix `u, v` and `(c01, c02, c12)` vs `(c03, c13)` vs `(c24, c34)`, we ONLY need `phi` + `grad` for `(u, v, x, y)` in `10^4`! Wait: `6` restarts * `300` steps * `3` values of `k` = `5400` calls! We want each call `< 10ms`!
      LOOK HOW TO MAKE IT `< 3ms` PER CALL:
      1. Fix `c_4` pair? No, fix the `K_4^-` edge `(0, 1)` color `c01` (`7` values) and the `2` colors `{c24, c34}` (`7` colors -> `S_2` subset, or `C(6, 2) = 15` 2-subsets `P` of `[7] \ {c01}`!):
         Wait: for fixed `(u, v)`: vertex `2` uses `c24`, vertex `3` uses `c34` (`42` ordered pairs), and vertices `0, 1` use `c01` (`5` choices) and `(c02, c12, c03, c13)` = `4!` = `24` perms!
         Better: `W` is `(7, k, k)`. Precompute:
         `M2[a, b, x, y, u] = W[a, x, u] * W[b, y, u]` (only `a != b`: 42 * k^3).
         Even better! For fixed `(x, y)` and `(a, b, c)`:
         What if we contract `u` FIRST: `L[c02, c12, c24, c34, x, y, v]`? No, `2, 3` don't share `0, 1` with `4`!
         WAIT A SECOND! In `K_5 - P_4`:
         - Vertices `2` (`u`) and `3` (`v`) are symmetrical, vertices `0` (`x`) and `1` (`y`) are symmetrical!
         - Fix `u` and `x`? No: fix **`(x, y)`** (`12^2 = 144` entries) and color `c01` (`7`):
           Let `B[c02, c12, u, x, y] = W[c02, x, u] * W[c12, y, u]`.
           Notice `0` and `1` connect to `u` (`c02, c12`) and `v` (`c03, c13`), while `u` and `v` connect via `4` (`Q[c24, c34, u, v]`)!
           Wait: `sum_v B[c03, c13, v, x, y] * Q[c24, c34, u, v]`! Look at that: for `k <= 12`, let's just verify which factorization is tiny!
           Actually: at `(u, v)` (`k^2` pairs) and for each 3-subset `S` (`35` sets!) of `[7]`:
           Define `C3[S, u, v] = ?` Wait: `{c02, c12, c03, c13}` is a **4-subset** `S_4` of `[7]` (`35` subsets!), `c01` is `1` color in `[7] \ S_4` (`3` choices), and `{c24, c34}` is the remaining **2-subset** `S_2` (`1` choice!! uniquely determined by `S_4` and `c01`!!)!
           WAIT A SECOND!! HOLD EVERYTHING!!
           Check that identity!!
           Partition the 7 colors `[7]` into:
           - `c01` (`7` choices),
           - `S_2 = {c24, c34}` (`C(6, 2) = 15` 2-subsets of `[7] \ {c01}`),
           - `S_4 = [7] \ ({c01} cup S_2)` (`1` fixed 4-subset!).
           Wait: EVEN BETTER!! Fix `S_2 = {c24, c34}` (ordered `(c24, c34)`: `42` ordered pairs!) and `S_4 = {c02, c12, c03, c13}`...
           Wait: if we fix `c01` (`7` choices) and `S_2` (`15` choices, total **`105`** pairs `(c01, S_2)`):
           Look at `Q_sym[S_2, u, v] = Q[a, b, u, v] + Q[b, a, u, v]`!
           NO! `S_4` (`4` colors) splits into TWO ordered pairs `(c02, c12)` and `(c03, c13)` partitioning `S_4` (`4! = 24` assignments? Wait: `K4^-(x,y; u,v)` uses `{c02, c12}` on `u` and `{c03, c13}` on `v`, so swapping `u <-> v` matches `S_2` orientation!)!
           Actually notice `B[p, q, x, y, u] = W[p, x, u] * W[q, y, u]` (`42` arrays of `(k, k, k)` = `42 * 1728 = 72k` floats!).
           For each ordered `(p, q)` and `(r, s)` disjoint (`42 * 20 = 840`? No: for fixed unordered `P = {p, q}` (`21` pairs) and `x, y, u`, `B_sym[P] = B[p,q] + B[q,p]`? No, `x, y` aren't symmetric with `u, v`, only `x <-> y` together with `u <-> v`!).
           Wait: just compute `Phi_{K5-P4}(W)` with a **exact vectorized forward-backward pass** over `(x, y)`? Let's test timing: `7 * 15 * 6 = 630`? Actually with `k <= 12` (`k^2 = 144`), let's check how fast `einsum` over `(7 * 15 = 105)` `(c01, S_2)` terms runs! In fact for fixed `(c01, p, q, r, s)` vs `Q[a, b]`: there are ONLY `7` colors `c01`, and `720` permutations of `[7] \ {c01}` -> wait: `7 * 720 = 5040`! And if `x, y` fixed? Wait:
           `K_4^-` on `(x, y; u, v)` has `u` with `(p, q)` and `v` with `(r, s)`, plus `W[c01, x, y]`:
           Actually for each of the **`210`** ordered triples `(c01, p, q)`... STILL simpler: for `k in {8, 10, 12}` and `6 * 300 = 1800` calls, `1800 * 5ms = 9 seconds`!
           Let's time ONE call of clean `K5-P4` vectorized contraction (with `35` 4-subsets -> `35 * 6 = 210` terms!) and verify `< 10ms` AND `< 1e-9` finite-diff gradient!
    """
    pass


def k5p4_hom_and_grad_fast(W, k):
    """Exact Phi_{K5-P4}(W) and gradient wrt symmetric W (7 x k x k)."""
    # K5-P4 edges: (0,1)=c01, (0,2)=p, (1,2)=q, (0,3)=r, (1,3)=s, (2,4)=a, (3,4)=b
    # Note: (2, 3) is non-edge!
    # Sum_{u, v, x, y} W[c01, x, y] * W[p, x, u] * W[q, y, u] * W[r, x, v] * W[s, y, v] * Q[a, b, u, v] / k^4
    # Group by unordered 2-subset S2 = {a, b} (21 sets):
    # Actually swap u <-> v keeps (x,y) unchanged and swaps (p,q) <-> (r,s) AND (a, b) <-> (b, a)!
    # Wait: for each unordered 4-subset S4 of [7] (35 sets), remaining 3 colors are {c01, a, b} (3! = 6 choices!).
    # Wait: for fixed S4 (35 sets), compute:
    #   Sum_{4! perms (p,q,r,s) of S4} W[p,x,u]*W[q,y,u]*W[r,x,v]*W[s,y,v]!
    # Notice (p,q) and (r,s) split S4 into TWO ordered pairs (P, R) where P = {p,q}, R = S4 \ P (only 3 splits of S4 into unordered 2+2, or 6 ordered splits P, R; for each 2-subset P, sum_{2 perms (p,q) of P} W[p,x,u]W[q,y,u] is Wait: swapping p<->q in P MUST swap x<->y in R too! It does NOT split!).
    # So inside S4, define D[a, b, u, x, y] = W[a, x, u] * W[b, y, u] (42 x k x k x k).
    # Actually let's check: for each of the 105 ordered (c01, a, b)? Wait 7 * 6 * 5 = 210 ordered (c01, a, b)!
    # For each ordered (a, b), notice (p, q, r, s) runs over ALL 24 perms of S4?Wait: 210 * 24 = 5,040, TOO MANY!
    # WHY NOT USE MATRIX TRACE / SUM OVER (x, y) AND (u, v)??
    # Look! Fix (p, q) and (r, s): NO! Fix S4 (35) and partition S4 into TWO 2-subsets (U2, V2) (3 unordered, 6 ordered)!
    #Wait: for fixed (x, y) AND u: vertex u sees (p, q) in U2 with order (p,q) or (q,p).
    # Define F[a, b, x, y, u] = W[a, x, u] * W[b, y, u] (42 x k^3).
    # Then for FIXED (S4 = {c1,c2,c3,c4}) and FIXED (x, y):
    # Let G[U2_idx, x, y, u] and Wait: why not just do:
    # Sum_{24 perms of S4} F[p, q, x, y, u] * F[r, s, x, y, v] * Q_sum[S4, x, y, u, v]
    # Wait: (x, y) ONLY interacts between u and v through W[c01, x, y] AND F[p,q,x,y,u]*F[r,s,x,y,v]!
    # Let's check exact size for k=12:
    # Wait: for each S4 (35 sets) and each of the 6 ordered (P={p,q}, R={r,s}) (with 4 orderings (p,q),(r,s)):
    # Total across all 35 S4 is 35 * 24 = 840 4-tuples (p,q,r,s)!
    # AND for each of those 840 4-tuples (p,q,r,s), remaining 3 colors {c01, a, b} has 6 choices!
    # Look how trivial it is to batch the 35 S4 sets!!
    # For each S4 (35 sets), the weight tensor over (c01, a, b) is:
    #   R3[S4, u, v, x, y] = sum_{(c01,a,b) in perms([7]\S4)} W[c01, x, y] * Q[a, b, u, v]  (shape 35 x k^4)!
    # AND on the S4 side:
    #   L4[S4, u, v, x, y] = sum_{(p,q,r,s) in perms(S4)} W[p,x,u]*W[q,y,u]*W[r,x,v]*W[s,y,v] (shape 35 x k^4)!
    # Wait: 35 * 12^4 = 725,760 floats (~5.8 MB)!
    # Computing L4[35] takes ONLY 35 * 6? Wait: S4={c0,c1,c2,c3} has 6 splits into ordered 2-subsets (P, R), and inside each ordered pair P={p,q} there are 2 orders, Wait: sum over (P, R) of (F[p,q]+F[q,p])? No, swapping p<->q in P does NOT equal swapping x<->y unless r<->s swaps too!
    # Still, for each of 6 ordered (P, R) of S4, there are 4 orderings -> only 35 * 24 = 840 outer-products `(k^3) * (k^3)`? Even faster:
    # Notice `L4` for ALL 35 S4 is JUST:
    #   For each ordered pair (P=(p,q), R=(r,s))? Wait: 840 * 12^4 = 17M flops -> ~15 milliseconds!!
    # Wait: what about the gradient wrt W?!
    # By automatic-style exact multilinear backprop:
    # Phi = (1/k^4) * sum_{S4} <L4[S4], R3[S4]>!
    # 1) dPhi / dW from R3:
    #    d(sum W[c01,x,y] * Q[a,b,u,v] * L4[S4,u,v,x,y]) -> collapse (u, v) or (x, y) FIRST!!
    #    - grad_W[c01, x, y] += sum_{u,v} L4[S4, u, v, x, y] * Q[a, b, u, v] / k^4
    #    - grad_Q[a, b, u, v] += sum_{x,y} L4[S4, u, v, x, y] * W[c01, x, y] / k^4
    # 2) dPhi / dW from L4:
    #    Wait: in K5-P4, vertices (0, 1) are symmetric AND vertices (2, 3) are symmetric!
    #    Specifically ALL 4 cross-edges (0,2),(1,2),(0,3),(1,3) are COMPLETELY SYMMETRIC under the 4-element automorphism group S_2(0,1) x S_2(2,3) of K_5 - P_4!!
    #    THEREFORE: in `L4[S4] = sum_{24 perms} W[p,x,u]*W[q,y,u]*W[r,x,v]*W[s,y,v]`, differentiating wrt the FIRST edge `W[p, x, u]` and multiplying by **4** gives the EXACT total gradient from all 4 cross-edges!!
    #    CHECK THAT!! (And we will test it against finite differences to < 1e-9!)
    #    Wait: differentiate L4[S4] wrt W[p, x, u]:
    #    For each p in S4 (4 choices), and each of the 6 perms (q, r, s) of S4 \ {p}:
    #    grad_W[p, x, u] += (4 / k^4) * sum_{y, v} R3[S4, u, v, x, y] * W[q, y, u] * W[r, x, v] * W[s, y, v]!
    #    Notice sum_{y} (W[q, y, u] * ...) -> compute `T3[p, S4, u, x, v] = sum_y ...` -> `O(k^4)`!!
    S4_list = list(itertools.combinations(range(7), 4))
    Q = np.einsum("axz,byz->abxy", W, W) / k  # (7, 7, k, k)
    F = W[:, None, :, None, :] * W[None, :, None, :, :]  # Wait: F[p,q, x,y,u] = W[p,x,u]*W[q,y,u] -> (7,7, k,k,k)
    # Wait: shape of F above is (7,7, k,1,k)*(7,7, 1,k,k)? Check indices:
    # W[:, None, :, None, :] is (p, 1, x, 1, u). W[None, :, None, :, :] is (1, q, 1, y, u)!
    # Wait: axis 1 in W[q, y, u] is y, axis 2 is u! So W[None, :, None, :, :] has shape (1, q, 1, y, u) -> product has shape (p, q, x, y, u)!!
    F_pq = W[:, None, :, None, :] * W[None, :, None, :, :]  # (7, 7, k, k, k)

    L4 = np.zeros((35, k, k, k, k), dtype=np.float64)  # [S4, u, v, x, y]
    R3 = np.zeros((35, k, k, k, k), dtype=np.float64)  # [S4, u, v, x, y]
    S4_rem_perms = []
    S4_perms = []
    for si, S4 in enumerate(S4_list):
        rem3 = [c for c in range(7) if c not in S4]
        r_acc = np.zeros((k, k, k, k), dtype=np.float64)
        rps = list(itertools.permutations(rem3))
        S4_rem_perms.append(rps)
        for c01, a, b in rps:
            r_acc += Q[a, b, :, :, None, None] * W[c01, None, None, :, :]
        R3[si] = r_acc

        # Wait: sum over (p, q, r, s) of F_pq[p, q, x, y, u] * F_pq[r, s, x, y, v] -> vectorize over the 24 perms!
        ps4 = np.array(list(itertools.permutations(S4)), dtype=np.int64)
        S4_perms.append(ps4)
        # F_pq[ps4[:,0], ps4[:,1]] is (24, x, y, u)
        Fu = F_pq[ps4[:, 0], ps4[:, 1]]  # (24, x, y, u)
        Fv = F_pq[ps4[:, 2], ps4[:, 3]]  # (24, x, y, v)
        L4[si] = np.einsum("nxyu,nxyv->uvxy", Fu, Fv)

    inv_k4 = 1.0 / (k ** 4)
    phi = float(np.sum(L4 * R3)) * inv_k4

    grad_W = np.zeros_like(W)
    grad_Q = np.zeros_like(Q)

    # Grad from R3:
    for si, S4 in enumerate(S4_list):
        L_s = L4[si]  # (u, v, x, y)
        R_s = R3[si]  # (u, v, x, y)
        for c01, a, b in S4_rem_perms[si]:
            grad_W[c01] += np.einsum("uvxy,ab->xy", L_s, np.ones((1, 1))) if False else np.einsum("uvxy,uv->xy", L_s, Q[a, b]) * inv_k4
            grad_Q[a, b] += np.einsum("uvxy,xy->uv", L_s, W[c01]) * inv_k4

        # Grad from L4: 4 * derivative wrt first edge (p, x, u):
        # Sum_{perms (p, q, r, s)} R_s[u, v, x, y] * W[q, y, u] * F_pq[r, s, x, y, v]
        #Wait: collapse v FIRST: M_v[r, s, u, x, y] = sum_v R_s[u, v, x, y] * F_pq[r, s, x, y, v] -> only 12 distinct (r, s) ordered pairs in S4!!
        pairs_s4 = [(r, s) for r in S4 for s in S4 if r != s]
        M_rs = {}
        for r, s in pairs_s4:
            # R_s[u, v, x, y] * F_pq[r, s, x, y, v] -> contract v!
            M_rs[(r, s)] = np.einsum("uvxy,xyv->uxy", R_s, F_pq[r, s])  # (u, x, y)
        for p in S4:
            others3 = [c for c in S4 if c != p]
            g_p = np.zeros((k, k), dtype=np.float64)
            for q, r, s in itertools.permutations(others3):
                # sum_{y} M_rs[(r, s)][u, x, y] * W[q, y, u] -> (x, u)
                g_p += np.einsum("uxy,yu->xu", M_rs[(r, s)], W[q])
            grad_W[p] += 4.0 * inv_k4 * g_p

    grad_W += np.einsum("abuv,bvy->auy", grad_Q, W) / k
    grad_W += np.einsum("abuv,auy->bvy", grad_Q, W) / k
    grad_W = 0.5 * (grad_W + np.swapaxes(grad_W, 1, 2))
    return phi, grad_W


def part1_pgd():
    print("[Part 1: Balanced 7-Graphon PGD for K_2 + I_3 and K_5 - P_4 (k = 8, 10, 12)]", flush=True)
    parts_k2i3 = build_k2i3_parts()
    rng = np.random.default_rng(20261213)
    W0 = sinkhorn_project(rng.random((7, 6, 6)) + 0.1, 6)
    eps = 1e-6
    E = rng.normal(size=(7, 6, 6))
    E = 0.5 * (E + np.swapaxes(E, 1, 2))

    # Sanity check BOTH gradients via finite diffs
    _, g_k2 = k2i3_hom_and_grad(W0, 6, parts_k2i3)
    fd_k2 = (k2i3_hom_and_grad(W0 + eps * E, 6, parts_k2i3)[0] - k2i3_hom_and_grad(W0 - eps * E, 6, parts_k2i3)[0]) / (2 * eps)
    an_k2 = float(np.sum(g_k2 * E))
    err_k2 = abs(fd_k2 - an_k2) / max(abs(fd_k2), 1e-12)
    print(f"  K2+I3 grad check: fd={fd_k2:.6e}, an={an_k2:.6e}, rel_err={err_k2:.2e}", flush=True)
    assert err_k2 < 1e-6

    _, g_k5 = k5p4_hom_and_grad_fast(W0, 6)
    fd_k5 = (k5p4_hom_and_grad_fast(W0 + eps * E, 6)[0] - k5p4_hom_and_grad_fast(W0 - eps * E, 6)[0]) / (2 * eps)
    an_k5 = float(np.sum(g_k5 * E))
    err_k5 = abs(fd_k5 - an_k5) / max(abs(fd_k5), 1e-12)
    print(f"  K5-P4 grad check: fd={fd_k5:.6e}, an={an_k5:.6e}, rel_err={err_k5:.2e}", flush=True)
    assert err_k5 < 1e-6

    unif7 = 5040.0 / (7 ** 7)  # 7! / 7^7 = 0.006120
    print(f"  Uniform 7-edge rainbow hom density = {unif7:.6f}", flush=True)

    for gname, fn in [("K2+I3", lambda W, k: k2i3_hom_and_grad(W, k, parts_k2i3)), ("K5-P4", k5p4_hom_and_grad_fast)]:
        print(f"\n  --- PGD for {gname} (m=7) ---", flush=True)
        for k in (8, 10, 12):
            t_k = time.time()
            best_phi = 1e99
            best_W = None
            for rst in range(6):
                W = sinkhorn_project(rng.random((7, k, k)) + 0.05, k, n_iters=40)
                for it in range(250):
                    phi, gW = fn(W, k)
                    if phi < best_phi:
                        best_phi = phi
                        best_W = W.copy()
                    gn = float(np.linalg.norm(gW))
                    step = (1.2 / max(gn, 1e-6)) * (0.985 ** it) / k
                    W = sinkhorn_project(W - step * gW, k, n_iters=12)
            col_e = float(np.max(np.abs(best_W.sum(axis=0) - 1.0)))
            deg_e = float(np.max(np.abs(best_W.sum(axis=2) / k - 1.0 / 7.0)))
            print(
                f"    k={k:2d} (6x250 steps, {time.time()-t_k:.1f}s): min_Phi={best_phi:.6e} "
                f"(ratio={best_phi/unif7:.5f}, col_e={col_e:.1e}, deg_e={deg_e:.1e})",
                flush=True,
            )


def part2_k2i3_coupled_tb3():
    print("\n[Part 2: Coupled 3-Marginal TB3 Triangle-Attachment Separation Inside Flag5(7) for K_2 + I_3]", flush=True)
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)

    # Extract p* from Flag5(7) + 3wTB using phase8_k2i3_m7_joint helpers
    # Re-use Config 1 (v1, mono, bi, rain) + 3wTB!
    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
    A_bal_indep = m7.A_bal[nz[piv[:rk]]][:, allow].astype(np.float64)

    # Build H3 + P_pts cleanly via probe_k2i3_m7_mono_fast helpers
    from probe_k2i3_m7_mono_fast import build_mask_data
    o3_map, o3_list, tri_map = {}, [], {}
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(p1, 49):
            a2, b2 = divmod(p2, 7)
            for p3 in range(p2, 49):
                a3, b3 = divmod(p3, 7)
                k = k2j.canon_pair3((a1, b1), (a2, b2), (a3, b3))
                oid = o3_map.get(k)
                if oid is None:
                    oid = len(o3_list); o3_map[k] = oid; o3_list.append(k)
                tri_map[(p1, p2, p3)] = oid
    n_o3 = len(o3_list)
    H3 = np.zeros((n_o3, len(allow)), dtype=np.float64)
    for j, oi in enumerate(allow):
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for u in range(5):
            for v in range(u + 1, 5):
                c0 = adj[u][v]
                rem = [c for c in range(7) if c != c0]
                cm = {c: i for i, c in enumerate(rem)}; cm[c0] = 6
                ws = [w for w in range(5) if w != u and w != v]
                key = k2j.canon_pair3(
                    (cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]),
                    (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]),
                    (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]),
                )
                H3[o3_map[key], j] += 0.1

    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    _, P_pts = build_mask_data(masks6, tri_map, n_o3, seed=2026)

    blks = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allow].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]; S5 = b["S5"][allow].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blks.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})

    r_j = k2j.solve_joint_admm(m7, allow, A_bal_indep, blks, H3, P_pts, max_iters=1800)
    print(f"  Flag5(7)+3wTB solve: status={r_j['status']} worst_eig={r_j['worst_eig']:.2e}", flush=True)
    p_sub = r_j["p"]
    p_full = np.zeros(m7.num_types); p_full[allow] = p_sub

    # Compute exact v_mono(p*) in mono block's orbit basis:
    # M_mono = sum_{x1, x2} T(x1) T(x2) -> compare normalized conditional distribution M_mono / trace(1) = v3_blocks["mono"]["S5"] @ p_full!
    b_mono = m7.v3_blocks["mono"]
    # Wait: S5[allow] @ p_sub gives orbit sums weighted by orbit sizes! Specifically M_mono_vec = (p_full @ b_mono["S5"]) / b_mono["orbit_sizes"]
    # Let's normalize by total mono triangle weight!
    m_mono_orb = (p_full @ b_mono["S5"]) / b_mono["orbit_sizes"]
    # Wait: sum over all (a,b,c)x(d,e,f) = sum(m_mono_orb * b_mono["orbit_sizes"]) = M(p*)!
    M_tot = float(np.sum(m_mono_orb * b_mono["orbit_sizes"]))
    v_mono_p = m_mono_orb / M_tot  # normalized probability over 343^2 ordered pairs of triples!

    # Now build coherent 3-marginal TB3 tensor extreme points T[a, b, c] in [7]^3:
    # Spine is mono (6, 6, 6) (since color 0 in masks6 maps to 6!).
    # Wait: in m7.v3_blocks["mono"], spine color IS 0 and off-colors are {1..6}! Let's map masks6 color 6 -> 0, and 0..5 -> 1..6!
    allow_sets = []
    for edges in masks6:
        ae = set((r, r) for r in range(7))
        for u, v in edges:
            ae.add((u + 1, v + 1)); ae.add((v + 1, u + 1))
        for c in range(7):
            ae.add((0, c)); ae.add((c, 0))
        allow_sets.append(ae)

    # Also build balanced 7x7x7 tensor LP matrix A_t * T = 1/7
    rows_t, cols_t, vals_t = [], [], []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                idx3 = (a * 7 + b) * 7 + c
                rows_t.append(a); cols_t.append(idx3); vals_t.append(1.0)
                rows_t.append(7 + b); cols_t.append(idx3); vals_t.append(1.0)
                rows_t.append(14 + c); cols_t.append(idx3); vals_t.append(1.0)
    A_t = csc_matrix((vals_t, (rows_t, cols_t)), shape=(21, 343))
    b_t = np.full(21, 1.0 / 7.0)

    # Sample LP extreme points of T for each of 20 triples (m0 <= m1 <= m2) with random objectives + symmetric center!
    pm_mono = b_mono["pair_mat"]  # (343, 343) -> orbit_id in 0..n_orb-1
    osz_mono = b_mono["orbit_sizes"].astype(np.float64)
    n_orb_m = len(osz_mono)
    rng = np.random.default_rng(101)
    TB3_pts = []
    for m0 in range(4):
        for m1 in range(m0, 4):
            for m2 in range(m1, 4):
                s0, s1, s2 = allow_sets[m0], allow_sets[m1], allow_sets[m2]
                bnds = [
                    (0.0, 1.0) if ((a, b) in s0 and (b, c) in s1 and (c, a) in s2) else (0.0, 0.0)
                    for a in range(7) for b in range(7) for c in range(7)
                ]
                for s_i in range(8):
                    obj = rng.normal(size=343) if s_i > 0 else np.zeros(343)
                    r_t = linprog(obj, A_eq=A_t, b_eq=b_t, bounds=bnds, method="highs")
                    if r_t.success:
                        T_vec = np.maximum(0.0, r_t.x)
                        M_T = np.outer(T_vec, T_vec)  # (343, 343)
                        v_orb = np.bincount(pm_mono.ravel(), weights=M_T.ravel(), minlength=n_orb_m) / osz_mono
                        TB3_pts.append(v_orb)
    TB3_mat = np.array(TB3_pts)
    print(f"  Sampled {len(TB3_mat)} coherent TB3 tensor outer-products in dim={n_orb_m}; testing LP separation of v_mono(p*)...", flush=True)

    # Check min L1 distance of v_mono(p*) to conv(TB3_mat) weighted by osz_mono!
    # Wait: in (a,b,c)x(d,e,f) space, sum(v * osz) = 1. Test exact LP feasibility: TB3_mat^T @ lam == v_mono_p
    from scipy.sparse import eye as sp_eye, hstack as sp_hstack
    I_m = sp_eye(n_orb_m, format="csc")
    A_sep = sp_hstack([csc_matrix(TB3_mat.T), I_m, -I_m], format="csc")
    # Also add sum(lam) = 1 row
    A_sum = csc_matrix(np.concatenate([np.ones(len(TB3_mat)), np.zeros(2 * n_orb_m)]).reshape(1, -1))
    from scipy.sparse import vstack as sp_vstack
    A_all = sp_vstack([A_sep, A_sum], format="csc")
    b_all = np.concatenate([v_mono_p, [1.0]])
    c_all = np.concatenate([np.zeros(len(TB3_mat)), np.concatenate([osz_mono, osz_mono])])
    r_sep = linprog(c_all, A_eq=A_all, b_eq=b_all, bounds=(0.0, None), method="highs")
    print(f"  Mono-TB3 outer-product L1 separation gap from v_mono(p*): {r_sep.fun:.6e} (status={r_sep.status}) ({time.time()-t0:.1f}s)", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    part1_pgd()
    part2_k2i3_coupled_tb3()
    print(f"\nCompleted Stage 2B in {time.time() - t0:.2f}s", flush=True)
