r"""
Probe 1B: K5_minus_P4 (m = 7) Full Asymmetric Birkhoff Audit & Flag5 Cutting-Plane Test.

Fixes the diagonal+symmetric restriction of phase8_k5p4_probe.py by testing ALL
15 S_7 cycle-type permutation matrices, random convex combinations of permutations,
and random asymmetric Sinkhorn doubly stochastic matrices.
If separation survives, tests Flag5Model(7) + separating cuts via solve_admm_strict.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
BASE_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for d in (SCRATCH_DIR, BUILDERS_DIR, BASE_DIR):
    if d not in sys.path:
        sys.path.insert(0, d)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4
import phase8_k5p4_probe as p8k


def cycle_type_rep_perm(ct):
    p = list(range(7))
    cur = 0
    for L in ct:
        for i in range(L - 1):
            p[cur + i] = cur + i + 1
        p[cur + L - 1] = cur
        cur += L
    return p


def all_partitions_7():
    res = []
    def rec(rem, max_v, cur):
        if rem == 0:
            res.append(tuple(sorted(cur)))
            return
        for v in range(1, min(rem, max_v) + 1):
            rec(rem - v, v, cur + [v])
    rec(7, 7, [])
    return res


def perm_to_mat(p):
    M = np.zeros((7, 7))
    for i, j in enumerate(p):
        M[i, j] = 1.0
    return M


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)], dtype=np.int64)
    print(f"[Probe 1B: K5_minus_P4 (m=7) Full Asymmetric Birkhoff Audit ({len(allow)}/{m7.num_types} orbs)]", flush=True)

    A_eq, b_eq, blk = p8k.build_flag5_setup(m7, allow)
    res_base = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blk, max_iters=600)
    p_full = res_base["p"]
    p_sub = p_full[allow] if len(p_full) == m7.num_types else p_full
    print(f"  Base Flag5(7): status={res_base['status']}, worst_eig={res_base['worst_eig']:.2e}", flush=True)

    # Build canon_u2 map and H2K matrix identical to phase8_k5p4_probe.py
    def canon_u2(a1, b1, a2, b2):
        best = None
        for q in (((a1, b1), (a2, b2)), ((a2, b2), (a1, b1)), ((b1, a1), (b2, a2)), ((b2, a2), (b1, a1))):
            mp = {}
            nxt = 0
            seq = []
            for x, y in q:
                if x not in mp:
                    mp[x] = nxt
                    nxt += 1
                if y not in mp:
                    mp[y] = nxt
                    nxt += 1
                seq.append(mp[x])
                seq.append(mp[y])
            t = tuple(seq)
            if best is None or t < best:
                best = t
        return best

    u2_map = {}
    for a1 in range(7):
        for b1 in range(7):
            for a2 in range(7):
                for b2 in range(7):
                    k = canon_u2(a1, b1, a2, b2)
                    if k not in u2_map:
                        u2_map[k] = len(u2_map)
    n_u2 = len(u2_map)

    H2K = np.zeros((n_u2 + 1, len(allow)))
    for j, oi in enumerate(allow):
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for u, v in itertools.combinations(range(5), 2):
            ws = [w for w in range(5) if w != u and w != v]
            for x, y in itertools.combinations(ws, 2):
                oid = u2_map[canon_u2(adj[u][x], adj[v][x], adj[u][y], adj[v][y])]
                H2K[oid, j] += 1.0 / 30.0
                if len({adj[u][x], adj[u][y], adj[v][x], adj[v][y], adj[x][y]}) == 5:
                    H2K[n_u2, j] += 1.0 / 30.0

    pair_oid = np.zeros((49, 49), dtype=np.int64)
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(49):
            a2, b2 = divmod(p2, 7)
            pair_oid[p1, p2] = u2_map[canon_u2(a1, b1, a2, b2)]

    def eval_u2(M7):
        m = M7.ravel() / 7.0
        return np.bincount(pair_oid.ravel(), weights=np.outer(m, m).ravel(), minlength=n_u2)

    pts = []
    pt_labels = []

    def add_M(M, label):
        v_k4 = p8k.sym4_k5p4_k4m(M)
        if v_k4 is not None:
            vec = np.append(eval_u2(M), v_k4)
            pts.append(vec)
            pt_labels.append(label)
            vec0 = vec.copy()
            vec0[-1] = 0.0
            pts.append(vec0)
            pt_labels.append(label + "_zeroK4")
        return v_k4

    # 1. All 15 S_7 cycle-type permutations
    print("\n  [1] Auditing all 15 S_7 cycle-type permutation matrices:", flush=True)
    cts = all_partitions_7()
    for ct in cts:
        M = perm_to_mat(cycle_type_rep_perm(ct))
        vk = add_M(M, f"perm{ct}")
        print(f"    perm{str(ct):22s}: K4^-_wing = {vk:.6f}", flush=True)

    # 2. 150 random convex combinations of 2..5 random permutations (asymmetric!)
    rng = np.random.default_rng(20261213)
    for trial in range(150):
        k_p = int(rng.integers(2, 6))
        wts = rng.dirichlet(np.ones(k_p))
        M = np.zeros((7, 7))
        for wk in wts:
            M += wk * perm_to_mat(rng.permutation(7))
        add_M(M, f"conv{k_p}_{trial}")

    # 3. 150 random asymmetric directed doubly stochastic Sinkhorn matrices
    # Include guarantees for doubly stochastic existence by combining random perms + random directed support!
    for trial in range(150):
        k_p = int(rng.integers(1, 5))
        supp = np.zeros((7, 7))
        for _ in range(k_p):
            supp += perm_to_mat(rng.permutation(7))
        # Also sprinkle a few extra random directed entries
        extra = rng.integers(0, 8)
        for _ in range(extra):
            supp[rng.integers(7), rng.integers(7)] = 1.0
        supp = (supp > 0).astype(float)
        A = supp * (0.1 + rng.exponential(1.0, (7, 7)))
        for _ in range(60):
            A /= np.maximum(A.sum(1, keepdims=True), 1e-15)
            A /= np.maximum(A.sum(0, keepdims=True), 1e-15)
        if np.max(np.abs(A.sum(1) - 1.0)) <= 1e-6 and np.max(np.abs(A.sum(0) - 1.0)) <= 1e-6:
            add_M(A, f"asymSink_{trial}")

    # 4. Also symmetric structured masks from phase8_k5p4_probe.py
    edges21 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    sample_H = [
        [], [(0,1)], [(0,1),(2,3)], [(0,1),(2,3),(4,5)], [(0,1),(0,2),(1,2)],
        [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)],
        [(i,j) for i in range(4) for j in range(i+1,4)] + [(i,j) for i in range(4,7) for j in range(i+1,7)],
        [(i,j) for i in range(5) for j in range(i+1,5)] + [(5,6)],
        [(i,j) for i in range(6) for j in range(i+1,6)],
        edges21,
    ]
    for H_ed in sample_H:
        mask = np.eye(7)
        for u, v in H_ed:
            mask[u, v] = mask[v, u] = 1.0
        for trial in range(2):
            A = mask * (0.2 + rng.exponential(1.0, (7, 7))) if trial > 0 else mask.copy()
            for _ in range(40):
                A /= np.maximum(A.sum(1, keepdims=True), 1e-15)
                A /= np.maximum(A.sum(0, keepdims=True), 1e-15)
            if np.max(np.abs(A.sum(1) - 1.0)) <= 1e-5:
                add_M(A, f"symStruct_{len(H_ed)}_{trial}")

    P_pts = np.array(pts)
    hk_p = H2K @ p_sub
    print(f"\n  [2] Total valid (h2_u2, K4^-) points = {len(P_pts)}, hk_p[K4^-] = {hk_p[-1]:.6f}", flush=True)

    def separate(vec):
        A_ub = np.hstack([P_pts, -np.ones((len(P_pts), 1))])
        b_ub = np.zeros(len(P_pts))
        bnds = [(-1.0, 1.0)] * (n_u2 + 1) + [(None, None)]
        r_sep = linprog(np.concatenate([-vec, [1.0]]), A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
        gap = -float(r_sep.fun)
        w = r_sep.x[:n_u2 + 1]
        mu = float(r_sep.x[n_u2 + 1])
        return gap, w, mu

    gap, w, mu = separate(hk_p)
    print(f"  Full Birkhoff separation gap: {gap:.6e} (w[-1]={w[-1]:.4f}, w@hk_p={w@hk_p:.6f}, mu={mu:.6f})", flush=True)

    # Identify tightest points
    vals = P_pts @ w
    order = np.argsort(-vals)
    print("  Top 8 tightest points:", flush=True)
    for idx in order[:8]:
        print(f"    val={vals[idx]:.6f} (slack={mu - vals[idx]:.2e}) K4^-={P_pts[idx,-1]:.5f} label={pt_labels[idx]}", flush=True)

    if gap > 1e-4:
        print("\n  [3] Separation SURVIVES full asymmetric Birkhoff! Testing Flag5(7) cutting-plane loop...", flush=True)
        cuts_rows = []
        cuts_rhs = []
        cur_p = p_sub
        for rnd in range(1, 7):
            g_r, w_r, mu_r = separate(H2K @ cur_p)
            print(f"    Round {rnd}: gap={g_r:.6e}, w@hk={w_r @ (H2K @ cur_p):.6f} > mu={mu_r:.6f}", flush=True)
            if g_r <= 1e-5:
                print("    -> Current Flag5 point lies inside sampled Birkhoff hull!", flush=True)
                break
            cuts_rows.append(w_r @ H2K)
            cuts_rhs.append(mu_r + 1e-4)
            C_A = np.array(cuts_rows)
            C_b = np.array(cuts_rhs)
            res_c = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blk, cuts_A=C_A, cuts_b=C_b, max_iters=1200)
            print(f"    ADMM after {rnd} cuts: status={res_c['status']}, it={res_c['iters']}, worst_eig={res_c['worst_eig']:.2e}, cut_err={res_c.get('cut_err',0):.2e}, dual_max={res_c.get('dual_max',0):.3e}", flush=True)
            if res_c["status"] == "INFEASIBLE":
                print("    >>> FLAG5(7) + K4^- BIRKHOFF CUTS IS INFEASIBLE!! <<<", flush=True)
                break
            pf = res_c["p"]
            cur_p = pf[allow] if len(pf) == m7.num_types else pf
    else:
        print("\n  [3] Separation collapsed! Checking best matching perms/matrices.", flush=True)

    print(f"Completed Probe 1B in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
