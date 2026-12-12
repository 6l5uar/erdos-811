r"""
Probe 1C: Unified X-Ray on Domino (Core6_222233b), C_6 (m=7), and Remaining e=7 Cores.

- Part A: Domino complementary-P_3 orbit census on 3-stochastic 7x7x7 tensors T[a,b,c].
- Part B: C_6 (m=7) complete intersecting 3-graph (all tau in {1,2,3}) (rain, mono, bi) census
          + k=7,8 balanced 7-graphon PGD anatomy.
- Part C: Balanced 7-graphon minimum rainbow density x-ray for
          Core6_222233a, Core6_222233b, Core6_222233c, C7_m7 on F_2^3, blowup, Star-Fano, k=7,8 PGD.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
for d in (SCRATCH_DIR, BUILDERS_DIR):
    if d not in sys.path:
        sys.path.insert(0, d)

import phase3_c6_m7_rigorous as p3


def tensor_lp(allowed_triples_set, obj_vec):
    """Maximize obj_vec . x over 3-stochastic 7x7x7 tensors x >= 0 supported on allowed_triples_set (for distinct triples)."""
    n_var = 343
    idx = lambda a, b, c: (a * 7 + b) * 7 + c
    bounds = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                if a != b and b != c and a != c:
                    if tuple(sorted((a, b, c))) in allowed_triples_set:
                        bounds.append((0.0, 1.0))
                    else:
                        bounds.append((0.0, 0.0))
                else:
                    bounds.append((0.0, 1.0))
    rows = []
    for a in range(7):
        for b in range(7):
            r = np.zeros(n_var)
            for c in range(7):
                r[idx(a, b, c)] = 1.0
            rows.append(r)
    for a in range(7):
        for c in range(7):
            r = np.zeros(n_var)
            for b in range(7):
                r[idx(a, b, c)] = 1.0
            rows.append(r)
    for b in range(7):
        for c in range(7):
            r = np.zeros(n_var)
            for a in range(7):
                r[idx(a, b, c)] = 1.0
            rows.append(r)
    A_eq = np.array(rows)
    b_eq = np.ones(len(rows))
    res = linprog(-obj_vec, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    return res


def build_tensor_objs():
    idx = lambda a, b, c: (a * 7 + b) * 7 + c
    v_rain = np.zeros(343)
    v_rain_noc0 = np.zeros(343)
    v_mono = np.zeros(343)
    v_bi = np.zeros(343)
    for a in range(7):
        for b in range(7):
            for c in range(7):
                k = idx(a, b, c)
                s = len({a, b, c})
                if s == 3:
                    v_rain[k] = 1.0
                    if 6 not in (a, b, c):
                        v_rain_noc0[k] = 1.0
                elif s == 1:
                    v_mono[k] = 1.0
                else:
                    v_bi[k] = 1.0
    return v_rain, v_rain_noc0, v_mono, v_bi


def part_a_domino_census():
    print("[Part A: Domino (Core6_222233b) Complementary-P3 Orbit Census (c0 = 6)]", flush=True)
    triples6 = list(itertools.combinations(range(6), 3))
    comp_pairs = []
    seen = set()
    for t in triples6:
        if t in seen:
            continue
        comp = tuple(x for x in range(6) if x not in t)
        seen.add(t)
        seen.add(comp)
        comp_pairs.append((t, comp))
    assert len(comp_pairs) == 10

    s6_perms = list(itertools.permutations(range(6)))
    t6_idx = {t: i for i, t in enumerate(triples6)}
    orbits = {}
    for mask in range(1 << 10):
        chosen = [comp_pairs[i][(mask >> i) & 1] for i in range(10)]
        best = None
        for p in s6_perms:
            img = tuple(sorted(tuple(sorted((p[a], p[b], p[c]))) for a, b, c in chosen))
            if best is None or img < best:
                best = img
        if best not in orbits:
            orbits[best] = [chosen, 1]
        else:
            orbits[best][1] += 1

    print(f"  Enumerated {len(orbits)} distinct S6-orbits from 1,024 complementary-P3 selections", flush=True)

    c0_triples = {tuple(sorted((a, b, 6))) for a, b in itertools.combinations(range(6), 2)}
    v_rain, v_rain_noc0, v_mono, v_bi = build_tensor_objs()

    sorted_orbs = sorted(orbits.items(), key=lambda kv: -kv[1][1])
    for oi, (canon, (chosen, mult)) in enumerate(sorted_orbs):
        allowed = c0_triples | set(chosen)
        r_maxr = tensor_lp(allowed, v_rain)
        if not r_maxr.success:
            print(f"  Orb{oi:2d} (mult={mult:3d}): INFEASIBLE", flush=True)
            continue
        r_noc0 = tensor_lp(allowed, v_rain_noc0)
        r_minm = tensor_lp(allowed, -v_mono)
        r_maxb = tensor_lp(allowed, v_bi)
        r_minr = tensor_lp(allowed, -v_rain)
        degs = tuple(sorted([sum(1 for t in chosen if v in t) for v in range(6)], reverse=True))
        print(
            f"  Orb{oi:2d} (mult={mult:3d}, degs6={degs}): "
            f"rain=[{r_minr.fun:.2f}, {-r_maxr.fun:.2f}], "
            f"max_noc0={-r_noc0.fun:.2f} (avg=17.14), "
            f"min_mono={r_minm.fun:.2f}, max_bi={-r_maxb.fun:.2f}",
            flush=True,
        )


def tau_3graph(triples):
    """Exact transversal number tau(H) on [7]."""
    masks = [((1 << a) | (1 << b) | (1 << c)) for a, b, c in triples]
    for k in range(1, 8):
        for sub in itertools.combinations(range(7), k):
            sm = 0
            for x in sub:
                sm |= (1 << x)
            if all((m & sm) != 0 for m in masks):
                return k
    return 7


def part_b_c6_m7_census():
    print("\n[Part B: C_6 (m=7) Complete Maximal Intersecting 3-Graph Census & 7-Graphon PGD]", flush=True)
    orbs = p3.get_15_orbits_and_sols()
    v_rain, _, v_mono, v_bi = build_tensor_objs()

    surv_vecs = []
    for oi, (ts, mult) in enumerate(orbs):
        tau = tau_3graph(ts)
        degs = tuple(sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True))
        r_maxr = tensor_lp(set(ts), v_rain)
        if not r_maxr.success:
            print(f"  Orb{oi:2d} (tau={tau}, |F|={len(ts):2d}, mult={mult:3d}, degs={degs}): INFEASIBLE", flush=True)
            continue
        r_minr = tensor_lp(set(ts), -v_rain)
        r_minm = tensor_lp(set(ts), -v_mono)
        r_maxm = tensor_lp(set(ts), v_mono)
        r_minb = tensor_lp(set(ts), -v_bi)
        r_maxb = tensor_lp(set(ts), v_bi)
        print(
            f"  Orb{oi:2d} (tau={tau}, |F|={len(ts):2d}, mult={mult:3d}, degs={degs}): FEASIBLE | "
            f"rain=[{r_minr.fun:.2f}, {-r_maxr.fun:.2f}], "
            f"mono=[{r_minm.fun:.2f}, {-r_maxm.fun:.2f}], "
            f"bi=[{r_minb.fun:.2f}, {-r_maxb.fun:.2f}]",
            flush=True,
        )
        # Collect sample extreme points (mono, bi, rain)
        for nm, obj in (("max_r", v_rain), ("min_r", -v_rain), ("min_m", -v_mono), ("max_m", v_mono), ("min_b", -v_bi), ("max_b", v_bi)):
            res = tensor_lp(set(ts), obj)
            x = res.x
            surv_vecs.append((oi, nm, float(v_mono @ x), float(v_bi @ x), float(v_rain @ x)))

    # 7-graphon PGD for C_6 at k=7 and k=8
    print("\n  [C_6 (m=7) Balanced 7-Graphon PGD (500 steps) & Tensor Anatomy]", flush=True)
    orders = []
    for omit in range(7):
        cols = [c for c in range(7) if c != omit]
        c0 = cols[0]
        for p in itertools.permutations(cols[1:]):
            if p[0] < p[-1]:
                orders.append((c0,) + p)
    rng = np.random.default_rng(777)
    for k in (7, 8):
        best_c6 = 1e99
        best_W = None
        for seed in range(6):
            W = rng.random((7, k, k)) + 0.05
            W = 0.5 * (W + np.swapaxes(W, 1, 2))
            for _ in range(40):
                W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-15)
                row_s = np.sum(W, axis=2, keepdims=True) / k
                W /= np.maximum(row_s * 7.0, 1e-15)
                W = 0.5 * (W + np.swapaxes(W, 1, 2))
            lr = 2.0
            for it in range(500):
                A = W / k
                # Compute gradient of sum_{ord} Tr(A_{c0}...A_{c5}) wrt A_c
                # Exact matrix chain product gradients!
                grad_A = np.zeros_like(A)
                tr_sum = 0.0
                for c0, c1, c2, c3, c4, c5 in orders:
                    M01 = A[c0] @ A[c1]
                    M23 = A[c2] @ A[c3]
                    M45 = A[c4] @ A[c5]
                    M0123 = M01 @ M23
                    tr_sum += float(np.sum(M0123 * M45.T))
                    # d Tr(A0 A1 A2 A3 A4 A5) / d A_r = (A_{r+1}..A_{r-1})^T
                    B0 = A[c1] @ M23 @ M45
                    B1 = M23 @ M45 @ A[c0]
                    B2 = A[c3] @ M45 @ M01
                    B3 = M45 @ M01 @ A[c2]
                    B4 = A[c5] @ M0123
                    B5 = M0123 @ A[c4]
                    grad_A[c0] += B0.T
                    grad_A[c1] += B1.T
                    grad_A[c2] += B2.T
                    grad_A[c3] += B3.T
                    grad_A[c4] += B4.T
                    grad_A[c5] += B5.T
                if tr_sum * 2.0 < best_c6:
                    best_c6 = tr_sum * 2.0
                    best_W = W.copy()
                # Step + project
                W = np.maximum(0.0, W - (lr / (1.0 + 0.01 * it)) * (grad_A / k))
                for _ in range(15):
                    W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-15)
                    row_s = np.sum(W, axis=2, keepdims=True) / k
                    W /= np.maximum(row_s * 7.0, 1e-15)
                    W = 0.5 * (W + np.swapaxes(W, 1, 2))
        col_err = float(np.max(np.abs(best_W.sum(axis=0) - 1.0)))
        deg_err = float(np.max(np.abs(best_W.sum(axis=2) / k - 1.0 / 7.0)))
        # Compute mono, bi, rain densities of best_W (averaged over triangles = / 7^0 -> sum_{u,v,w}/k^3 * 343 / 1)
        A = best_W / k
        mono_w = bi_w = rain_w = 0.0
        for c0 in range(7):
            mono_w += float(np.sum((A[c0] @ A[c0]) * A[c0]))
        for c0 in range(7):
            for c1 in range(7):
                if c0 == c1:
                    continue
                P01 = A[c0] @ A[c1]
                bi_w += 3.0 * float(np.sum(P01 * A[c0]))
                for c2 in range(7):
                    if c2 != c0 and c2 != c1:
                        rain_w += float(np.sum(P01 * A[c2]))
        print(f"    k={k:2d}: min_C6_trace={best_c6:.6e} (col_err={col_err:.2e}, deg_err={deg_err:.2e}) | "
              f"scale343(mono={mono_w*343:.2f}, bi={bi_w*343:.2f}, rain={rain_w*343:.2f})", flush=True)
        # Print color matrix pattern on k x k for largest weight entries of each color
        if k == 8:
            dom = np.argmax(best_W, axis=0)
            maxv = np.max(best_W, axis=0)
            print(f"    k=8 argmax color block pattern (min_max_entry={maxv.min():.3f}):\n{dom}", flush=True)


def exact_inj_count_k8(edges_g, vG, adj_k8):
    cnt = 0
    assign = [0] * vG
    def bt(iv, um, cm):
        nonlocal cnt
        if iv == vG:
            cnt += 1
            return
        for x in range(8):
            if (um >> x) & 1:
                continue
            ok = True
            nc = cm
            for prev in range(iv):
                if (prev, iv) in edges_g or (iv, prev) in edges_g:
                    c = adj_k8[assign[prev]][x]
                    if (nc >> c) & 1:
                        ok = False
                        break
                    nc |= (1 << c)
            if ok:
                assign[iv] = x
                bt(iv + 1, um | (1 << x), nc)
    bt(0, 0, 0)
    return cnt


def f23_tensor():
    r"""F_2^3 \ {0} on K_8 (colors 0..6 for XOR 1..7) + self-loop coloring option for blowups."""
    adj = [[-1] * 8 for _ in range(8)]
    for u in range(8):
        for v in range(8):
            if u != v:
                adj[u][v] = (u ^ v) - 1
    return adj


def eval_4_targets_hom(W, k):
    """
    Evaluate exact normalized homomorphism rainbow densities (1 / prod degs, or unordered/directed scaled to uniform = 1? No, raw hom prob P[c(e_i) all distinct] = sum_{all 7 distinct colors}!).
    Wait: raw hom density for 7 distinct colors in uniform random coloring is 7!/7^7 = 5040/823543 = 0.0061199!
    Let's return raw hom probability = sum_{distinct (c0..c6)} Pr_hom(edges match c0..c6).
    """
    A = W / k  # shape (7, k, k), sum_{i,j} A_c[i,j] = k / 7? Wait: W.sum(axis=2)/k = 1/7 => sum_j A[c,i,j] = 1/7 => sum_{i,j} A[c,i,j] = k/7!
    # Wait! To normalize vertices to probability 1/k each, vertex factor is 1/k per vertex, edge factor is W[c,i,j]!
    # That is: sum_{v_0..v_{V-1}} (1/k^V) prod_{(r,s) in E} W[c_{r,s}, v_r, v_s].
    # Equivalently, let B_c = W[c] / k (matrix),Wait: in path products, vertex weight 1/k per intermediate vertex is ALREADY in B_c = W[c]/k!
    # We only multiply ONE extra 1/k when closing endpoints {u, v} (not summing B without outer 1/k)!
    # Check: sum_{u,v} (1/k) * (W[c0]/k)[u,v] * ((W[c1]/k)@(W[c2]/k))[u,v]? Wait: sum_{u,v,w} W[c0,u,v]*W[c1,u,w]*W[c2,w,v]/k^3 = (1/k)*sum_{u,v} (W[c0]/k)[u,v] * ((W[c1]/k)@(W[c2]/k))[u,v]! NO:
    # (1/k^3) * sum_{u,v,w} W[c0,u,v]*W[c1,u,w]*W[c2,w,v] = sum_{u,v} (1/k) * (W[c0,u,v]/k) * sum_w (W[c1,u,w]/k * W[c2,w,v])! Look at the powers of k: B=W/k has 3 copies of 1/k for 3 edges, wait for V=6 vertices we need 1/k^6, and E=7 edges! So B=W/k has 1/k^7, multiply by k!Wait: best is to keep P_c = W[c] (entries in [0,1]), then multiply by 1/k^V at the end! Let's check for small k <= 16: float overflow never happens because entries <= k^7 <= 16^7!
    P = W
    inv_k6 = 1.0 / (k ** 6)
    inv_k7 = 1.0 / (k ** 7)
    # Precompute 2-edge and 3-edge path matrices P2[c1, c2] = P[c1] @ P[c2] (49 pairs)
    P2 = [[None] * 7 for _ in range(7)]
    for c1 in range(7):
        for c2 in range(7):
            if c1 != c2:
                P2[c1][c2] = P[c1] @ P[c2]

    # 1. Domino (Core6_222233b): sum_{u,v} P[c0,u,v] * P2[a,b]... wait P3(u,v) for u-w1-w2-v is P[a]@P[b]@P[c]!
    # Factor by pairing S of 3 distinct colors vs complement Sbar of 3 distinct colors in [7]\{c0}!
    # Actually: for fixed c0, sum_{S subset [7]\{c0}, |S|=3} (sum_{ord of S} P3[ord]) * (sum_{ord of Sbar} P3[ord])!
    # Wait: that reduces 7! = 5040 terms to 7 * 20 * 6 = 840 matrix mults? Wait: there are only 7*6*5 = 210 ordered triples P3[a,b,c] total!
    P3_sum_by_set = {}
    for s in itertools.combinations(range(7), 3):
        acc = np.zeros((k, k))
        for a, b, c in itertools.permutations(s):
            acc += P2[a][b] @ P[c]
        P3_sum_by_set[frozenset(s)] = acc

    P2_sum_by_pair = {}
    for s in itertools.combinations(range(7), 2):
        P2_sum_by_pair[frozenset(s)] = P2[s[0]][s[1]] + P2[s[1]][s[0]]

    # Domino (c0, S, Sbar): ordered (u, v) times? Let's keep directed sum over ALL 7-tuples (c0, a,b,c, d,e,f):
    domino = 0.0
    for c0 in range(7):
        rem6 = [x for x in range(7) if x != c0]
        acc_uv = np.zeros((k, k))
        for S in itertools.combinations(rem6, 3):
            Sbar = frozenset(rem6) - frozenset(S)
            acc_uv += P3_sum_by_set[frozenset(S)] * P3_sum_by_set[Sbar]
        domino += float(np.sum(P[c0] * acc_uv)) * inv_k6

    # Core6_222233a: edge (0,1)=c0, P2(0,1)=S2, P4(0,1)=S4!
    # Sum over partitions {c0} U S2 (size 2) U S4 (size 4):
    # Precompute P4_sum_by_set for size-4 subsets (35 subsets x 24 perms -> super fast: sum_{S2 subset S4} P2_sum[S2] @ P2_sum[S4\S2]!)
    P4_sum_by_set = {}
    for S4 in itertools.combinations(range(7), 4):
        acc = np.zeros((k, k))
        fs4 = frozenset(S4)
        for S2 in itertools.combinations(S4, 2):
            acc += P2_sum_by_pair[frozenset(S2)] @ P2_sum_by_pair[fs4 - frozenset(S2)]
        P4_sum_by_set[fs4] = acc

    c6_a = 0.0
    for c0 in range(7):
        rem6 = [x for x in range(7) if x != c0]
        acc_uv = np.zeros((k, k))
        for S2 in itertools.combinations(rem6, 2):
            S4 = frozenset(rem6) - frozenset(S2)
            acc_uv += P2_sum_by_pair[frozenset(S2)] * P4_sum_by_set[S4]
        c6_a += float(np.sum(P[c0] * acc_uv)) * inv_k6

    # Core6_222233c: vertices u=0, v=4 connected by 2 paths of len 2 (S2_a, S2_b) and 1 path of len 3 (S3)!
    c6_c = 0.0
    for S3 in itertools.combinations(range(7), 3):
        rem4 = [x for x in range(7) if x not in S3]
        acc_uv = np.zeros((k, k))
        for S2a in itertools.combinations(rem4, 2):
            S2b = frozenset(rem4) - frozenset(S2a)
            acc_uv += P2_sum_by_pair[frozenset(S2a)] * P2_sum_by_pair[S2b]
        c6_c += float(np.sum(P3_sum_by_set[frozenset(S3)] * acc_uv)) * inv_k6

    # C7_m7: Tr(P3[S3] @ P4[S4])!
    c7 = 0.0
    for S3 in itertools.combinations(range(7), 3):
        S4 = frozenset(range(7)) - frozenset(S3)
        c7 += float(np.sum(P3_sum_by_set[frozenset(S3)] * P4_sum_by_set[S4].T)) * inv_k7
    # Normalize each by uniform 7!/7^7 = 5040/823543 so uniform graphon = 1.000!
    unif = 5040.0 / (7.0 ** 7)
    return {
        "Core6_222233a": c6_a / unif,
        "Core6_222233b": domino / unif,
        "Core6_222233c": c6_c / unif,
        "C7_m7": c7 / unif,
    }


def part_c_4cores_xray():
    print("\n[Part C: Balanced 7-Graphon Rainbow Density X-Ray for 4 Remaining 6/7-Vertex Cores]", flush=True)
    # 1. K_8 exact F_2^3 injective counts
    adj8 = f23_tensor()
    cores = {
        "Core6_222233a": (6, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 5), (4, 5)]),
        "Core6_222233b": (6, [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5)]),
        "Core6_222233c": (6, [(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 5), (4, 5)]),
        "C7_m7":         (7, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (6, 0)]),
    }
    print("  [1] Exact F_2^3 on K_8 (injective) and iterated blowup W_fano (homomorphism / unif):", flush=True)
    W_fano_loop = np.zeros((7, 8, 8))
    for u in range(8):
        for v in range(8):
            if u != v:
                W_fano_loop[adj8[u][v], u, v] = 1.0
            else:
                # 1-level uniform self-loop inside vertex clusters = 1/7 per color
                W_fano_loop[:, u, u] = 1.0 / 7.0
    hom_blow = eval_4_targets_hom(W_fano_loop, 8)
    for name, (vG, ed) in cores.items():
        cnt8 = exact_inj_count_k8(set(ed), vG, adj8)
        print(f"    {name:15s}: K_8_F2^3_inj={cnt8:6d}, F2^3_blowup_ratio={hom_blow[name]:.5f}", flush=True)

    # 2. Star-Fano balanced 7-graphon on k=14?Wait: on k=8 blocks: vertex 0 has 1/7 weight, or equal-size 8-block? Wait Star-Fano in K_{7t+1} has |P0|=1, |Pa|=t (NOT equal weights)!
    # On unequal weights w = [1/7..1/7] has weight 0 for {u}, so its asymptotic blowup IS symmetric F_2^3_blowup; what about Star-Fano for finite t=1 is K_8!

    # 3. Quick PGD / random local search on k=7 and k=8 balanced 7-graphons (minimize each of the 4 independently via FD/SPSA or exact gradient?)
    # Use torch-free finite-diff? No! Wait: in k=7 or k=8, W has 7*28 = 196 or 252 symmetric variables; coordinate-free SPSA or random tangent directions on doubly-stochastic manifold? Even faster: exact autograd isn't there, so let's evaluate 300 random symmetric balanced tensors + Sinkhorn perturbation hill-climbing (100 random perturbations) per target!
    print("\n  [2] Balanced 7-Graphon Random + Local Perturbation Minimization (k=7, 8, ratio vs uniform):", flush=True)
    rng = np.random.default_rng(12345)
    def rand_bal_W(k, concentration=1.0):
        W = rng.gamma(concentration, 1.0, (7, k, k)) + 1e-4
        W = 0.5 * (W + np.swapaxes(W, 1, 2))
        for _ in range(35):
            W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-15)
            row_s = np.sum(W, axis=2, keepdims=True) / k
            W /= np.maximum(row_s * 7.0, 1e-15)
            W = 0.5 * (W + np.swapaxes(W, 1, 2))
        return W

    def proj_W(W, k):
        W = np.maximum(W, 0.0)
        W = 0.5 * (W + np.swapaxes(W, 1, 2))
        for _ in range(25):
            W /= np.maximum(np.sum(W, axis=0, keepdims=True), 1e-15)
            row_s = np.sum(W, axis=2, keepdims=True) / k
            W /= np.maximum(row_s * 7.0, 1e-15)
            W = 0.5 * (W + np.swapaxes(W, 1, 2))
        return W

    for k in (7, 8):
        bests = {name: (1e99, None) for name in cores}
        # Evaluate 120 sparse/concentrated random starts
        for s_i in range(120):
            conc = 0.15 if s_i % 3 == 0 else (0.5 if s_i % 3 == 1 else 2.0)
            W = rand_bal_W(k, conc)
            vals = eval_4_targets_hom(W, k)
            for name, val in vals.items():
                if val < bests[name][0]:
                    bests[name] = (val, W.copy())
        # Refine best of each target with 80 random Sinkhorn perturbations
        for name in cores:
            cur_v, cur_W = bests[name]
            for st in range(80):
                scale = 0.4 * (1.0 - st / 80.0) + 0.02
                noise = rng.normal(0.0, scale, cur_W.shape)
                cand_W = proj_W(cur_W + noise, k)
                v_c = eval_4_targets_hom(cand_W, k)[name]
                if v_c < cur_v:
                    cur_v, cur_W = v_c, cand_W
            col_e = float(np.max(np.abs(cur_W.sum(axis=0) - 1.0)))
            deg_e = float(np.max(np.abs(cur_W.sum(axis=2) / k - 1.0 / 7.0)))
            print(f"    k={k}: {name:15s} min_ratio={cur_v:.5f} (col_e={col_e:.1e}, deg_e={deg_e:.1e})", flush=True)


def main():
    t0 = time.time()
    part_a_domino_census()
    part_b_c6_m7_census()
    part_c_4cores_xray()
    print(f"\nCompleted Probe 1C in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
