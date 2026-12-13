r"""
Wave 1 Prong 1: Dual-Sided Attack on K_4 at m = 7.

Part A (Negative Base Hunt for 2-percolating balanced 7-colorings with zero rainbow K_4):
  1) Exact cyclic balanced 7-coloring on Z_15 (t=2)
  2) Cyclotomic coset balanced 7-colorings on F_p for p in {29, 43, 71, 113, 127, 197, 211}
  3) Random cyclic difference partitions on Z_29 (500 trials) and Z_43 (200 trials)
  4) Simulated annealing (SA) minimizing rainbow K_4 count on K_15 (t=2) and K_22 (t=3)

Part B (Positive Flag5(7) SDP on K_4-free orbits):
  Checks Flag5(7) feasibility (and M = 0 feasibility if base feasible) using Flag5Model(7)
  and solve_admm_strict from phase4_k23_handelman_cert.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import random
import sys
import time
import numpy as np
from scipy.linalg import qr

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def is_rainbow_k4(adj, a, b, c, d):
    c01 = adj[a][b]
    c02 = adj[a][c]
    if c02 == c01:
        return False
    c03 = adj[a][d]
    if c03 == c01 or c03 == c02:
        return False
    c12 = adj[b][c]
    if c12 == c01 or c12 == c02 or c12 == c03:
        return False
    c13 = adj[b][d]
    if c13 == c01 or c13 == c02 or c13 == c03 or c13 == c12:
        return False
    c23 = adj[c][d]
    return (c23 != c01 and c23 != c02 and c23 != c03 and c23 != c12 and c23 != c13)


def count_k4_cyclic_from_row0(row0, n, early_stop=False):
    """For a cyclic coloring of K_n where col(u, v) = row0[(v - u) % n], check K_4 anchored at vertex 0."""
    cnt = 0
    for a in range(1, n - 2):
        c0a = row0[a]
        for b in range(a + 1, n - 1):
            c0b = row0[b]
            if c0b == c0a:
                continue
            cab = row0[b - a]
            if cab == c0a or cab == c0b:
                continue
            for c in range(b + 1, n):
                c0c = row0[c]
                if c0c == c0a or c0c == c0b or c0c == cab:
                    continue
                cac = row0[c - a]
                if cac == c0a or cac == c0b or cac == cab or cac == c0c:
                    continue
                cbc = row0[c - b]
                if cbc != c0a and cbc != c0b and cbc != cab and cbc != c0c and cbc != cac:
                    cnt += 1
                    if early_stop:
                        return cnt
    return cnt


def prim_root(p):
    for g in range(2, p):
        s = set()
        x = 1
        for _ in range(p - 1):
            s.add(x)
            x = (x * g) % p
        if len(s) == p - 1:
            return g
    raise ValueError(p)


def sa_rainbow_k4(n, t, restarts=10, steps=12000, seed=42):
    rng = random.Random(seed)
    assert n == 7 * t + 1
    best_global = 10 ** 9
    best_deg_dev = 0
    for r in range(restarts):
        # Start from balanced cyclic coloring
        diffs = list(range(1, (n - 1) // 2 + 1))
        rng.shuffle(diffs)
        row0 = [0] * n
        for idx, d in enumerate(diffs):
            col = idx % 7
            row0[d] = col
            row0[n - d] = col
        adj = [[0] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                adj[u][v] = adj[v][u] = row0[(v - u) % n]

        def k4_count(a_mat):
            tot = 0
            for a, b, c, d in itertools.combinations(range(n), 4):
                if is_rainbow_k4(a_mat, a, b, c, d):
                    tot += 1
            return tot

        def k4_at_edge(a_mat, u, v):
            c_uv = a_mat[u][v]
            tot = 0
            for x in range(n):
                if x == u or x == v:
                    continue
                cux = a_mat[u][x]
                if cux == c_uv:
                    continue
                cvx = a_mat[v][x]
                if cvx == c_uv or cvx == cux:
                    continue
                for y in range(x + 1, n):
                    if y == u or y == v:
                        continue
                    cuy = a_mat[u][y]
                    if cuy == c_uv or cuy == cux or cuy == cvx:
                        continue
                    cvy = a_mat[v][y]
                    if cvy == c_uv or cvy == cux or cvy == cvx or cvy == cuy:
                        continue
                    cxy = a_mat[x][y]
                    if cxy != c_uv and cxy != cux and cxy != cvx and cxy != cuy and cxy != cvy:
                        tot += 1
            return tot

        cur = k4_count(adj)
        if cur < best_global:
            best_global = cur
        if cur == 0:
            return 0
        # Balance-preserving 4-cycle swap: pick u, v with c(u,v)=a and find w, z or swap at one vertex:
        # Actually vertex-degree-preserving 4-edge Kempe switch: pick u, v, w, z distinct with c(u,v)=a=c(w,z), c(u,w)=b=c(v,z), a!=b -> swap!
        # That preserves exact t degree of every color at every vertex!
        T_temp = 2.0
        for st in range(steps):
            u = rng.randrange(n)
            c1 = rng.randrange(7)
            c2 = rng.randrange(6)
            if c2 >= c1:
                c2 += 1
            nbrs1 = [v for v in range(n) if v != u and adj[u][v] == c1]
            nbrs2 = [w for w in range(n) if w != u and adj[u][w] == c2]
            if not nbrs1 or not nbrs2:
                continue
            v = rng.choice(nbrs1)
            w = rng.choice(nbrs2)
            # Find z != u,v,w s.t. adj[v][z] == c2 and adj[w][z] == c1
            # Or 3-cycle at u? Pick random edge-swap pair among 4-cycles:
            cands = [z for z in range(n) if z != u and z != v and z != w and adj[v][z] == c2 and adj[w][z] == c1]
            if not cands:
                # Try arbitrary 2-vertex color swap along a 4-cycle? Pick v' with adj[v][w] == c_vw...
                # Even better: pick random pair of edges (u, v) color c1 and (w, z) color c1 where adj[u][w]==c2 and adj[v][z]==c2!
                continue
            z = rng.choice(cands)
            before = (
                k4_at_edge(adj, u, v) + k4_at_edge(adj, w, z) +
                k4_at_edge(adj, u, w) + k4_at_edge(adj, v, z)
            )
            # Careful: K_4s containing BOTH changed edges in the 4-cycle {u,v,w,z} get double-counted, compute exact union or local change cleanly:
            # Simpler: count K_4 hitting >= 1 edge of {(u,v),(w,z),(u,w),(v,z)} via 4-subsets intersecting {u,v,w,z} >= 2? Wait just count exact subset!
            # Actually check all pairs (x, y) outside {u,v,w,z} + triples + {u,v,w,z} is exact and fast!
            # Let's compute exact local delta over 4-subsets touching >=2 vertices of Q={u,v,w,z}:
            Q = (u, v, w, z)
            Qset = {u, v, w, z}
            others = [x for x in range(n) if x not in Qset]
            def local_k4(a_m):
                s = 1 if is_rainbow_k4(a_m, u, v, w, z) else 0
                for a, b, c in itertools.combinations(Q, 3):
                    for x in others:
                        if is_rainbow_k4(a_m, a, b, c, x):
                            s += 1
                for e1, e2 in ((u, v), (w, z), (u, w), (v, z)):
                    for x, y in itertools.combinations(others, 2):
                        if is_rainbow_k4(a_m, e1, e2, x, y):
                            s += 1
                return s
            #Wait: {(u,v), x, y} touches Q in exactly {u, v} (not 3 of Q), so ALL THREE classes are disjoint! EXACT!
            b_loc = local_k4(adj)
            adj[u][v] = adj[v][u] = c2
            adj[w][z] = adj[z][w] = c2
            adj[u][w] = adj[w][u] = c1
            adj[v][z] = adj[z][v] = c1
            a_loc = local_k4(adj)
            delta = a_loc - b_loc
            if delta <= 0 or rng.random() < np.exp(-delta / max(T_temp, 0.05)):
                cur += delta
                if cur < best_global:
                    best_global = cur
                if cur == 0:
                    # Verify balancedness!
                    for vx in range(n):
                        cnts = [0] * 7
                        for vy in range(n):
                            if vy != vx:
                                cnts[adj[vx][vy]] += 1
                        assert cnts == [t] * 7
                    return 0
            else:
                adj[u][v] = adj[v][u] = c1
                adj[w][z] = adj[z][w] = c1
                adj[u][w] = adj[w][u] = c2
                adj[v][z] = adj[z][v] = c2
            T_temp *= 0.9996
    return best_global


def part_a_neg_hunt():
    print("[Part A: Negative Base Hunt for Rainbow-K_4-Free Balanced 7-Colorings]", flush=True)
    # 1) Z_15 (unique cyclic balanced 7-coloring)
    row15 = [0] * 15
    for d in range(1, 8):
        row15[d] = row15[15 - d] = d - 1
    k4_15 = count_k4_cyclic_from_row0(row15, 15, early_stop=False)
    print(f"  Z_15 (t=2) canonical cyclic: anchor-0 rainbow K_4 = {k4_15} (total = {15 * k4_15 // 4})", flush=True)

    # 2) Cyclotomic F_p (p = 1 mod 14)
    for p in (29, 43, 71, 113, 127, 197, 211):
        g = prim_root(p)
        rowp = [0] * p
        cur = 1
        for e in range(p - 1):
            rowp[cur] = e % 7
            cur = (cur * g) % p
        # verify symmetric
        assert all(rowp[d] == rowp[p - d] for d in range(1, p))
        early = (p > 71)
        c0 = count_k4_cyclic_from_row0(rowp, p, early_stop=early)
        print(f"  Cyclotomic F_{p:<3d} (t={(p-1)//7:2d}, g={g}): anchor-0 rainbow K_4 {'hit >=' if early else '='} {c0}", flush=True)

    # 3) Random cyclic difference partitions
    rng = random.Random(2026)
    for p, trials in ((29, 500), (43, 200)):
        t_val = (p - 1) // 7
        diffs = list(range(1, (p - 1) // 2 + 1))
        min_hit = 10 ** 9
        zero_cyc = 0
        for _ in range(trials):
            rng.shuffle(diffs)
            rowp = [0] * p
            for idx, d in enumerate(diffs):
                col = idx % 7
                rowp[d] = rowp[p - d] = col
            c0 = count_k4_cyclic_from_row0(rowp, p, early_stop=True)
            if c0 == 0:
                zero_cyc += 1
            if c0 < min_hit:
                min_hit = c0
        print(f"  Random cyclic Z_{p} ({trials} trials): zero-K_4 hits = {zero_cyc}", flush=True)

    # 4) SA on K_15 and K_22
    t1 = time.time()
    min15 = sa_rainbow_k4(15, 2, restarts=15, steps=8000, seed=101)
    print(f"  SA on K_15 (t=2, 15x8k Kempe switches, {time.time()-t1:.2f}s): min rainbow K_4 = {min15}", flush=True)
    t2 = time.time()
    min22 = sa_rainbow_k4(22, 3, restarts=8, steps=6000, seed=202)
    print(f"  SA on K_22 (t=3, 8x6k Kempe switches, {time.time()-t2:.2f}s): min rainbow K_4 = {min22}", flush=True)


def part_b_flag5_sdp():
    print("\n[Part B: Flag5(7) SDP on K_4-Free Orbits]", flush=True)
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k4 = list(itertools.combinations(range(4), 2))
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k4)], dtype=np.int64)
    n_T = len(allow)
    print(f"  Loaded Flag5Model(7): {n_T}/{m7.num_types} K_4-free orbits ({time.time()-t0:.2f}s)", flush=True)

    # Triangle densities M, B, R per orbit
    tri_type = np.zeros((n_T, 3), dtype=np.float64)
    for k_i, oi in enumerate(allow):
        rep = m7.orbits[int(oi)]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        m_c, b_c, r_c = 0, 0, 0
        for a, b, c in itertools.combinations(range(5), 3):
            s = {adj[a][b], adj[a][c], adj[b][c]}
            if len(s) == 1:
                m_c += 1
            elif len(s) == 2:
                b_c += 1
            else:
                r_c += 1
        tri_type[k_i] = [m_c / 10.0, b_c / 10.0, r_c / 10.0]

    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_eq = np.vstack([m7.A_bal[indep][:, allow].astype(np.float64), np.ones((1, n_T))])
    b_eq = np.zeros(rk + 1)
    b_eq[-1] = 1.0

    blk_info = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allow].astype(np.float64)
            pm = m7.v1_pair_mat
            osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]
            S5 = b["S5"][allow].astype(np.float64)
            pm = b["pair_mat"]
            osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blk_info.append({
            "name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm,
            "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz),
        })

    # 1) Base K_4-free feasibility
    res = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blk_info, max_iters=1500)
    print(f"  Base K_4-free Flag5(7) ADMM: status={res['status']}, it={res['iters']}, worst_eig={res['worst_eig']:.2e}, bal_err={res.get('bal_err', 0):.2e}, dual_max={res.get('dual_max', 0):.3e}", flush=True)
    if res["status"] == "FEASIBLE":
        p_sub = res["p"][allow]
        M, B, R = tri_type.T @ p_sub
        print(f"    Base feasible triangle densities: M={M:.6f}, B={B:.6f}, R={R:.6f}", flush=True)
        # 2) Test M = 0
        res_m0 = p4.solve_admm_strict(
            m7, allow, A_eq, b_eq, blk_info,
            cuts_A=tri_type[:, 0][None, :], cuts_b=np.array([0.0]), max_iters=1200,
        )
        print(f"  M = 0 cut on K_4-free: status={res_m0['status']}, it={res_m0['iters']}, worst_eig={res_m0['worst_eig']:.2e}, dual_max={res_m0.get('dual_max', 0):.3e}", flush=True)
        # 3) Try several M <= thr thresholds if M=0 infeasible
        if res_m0["status"] == "INFEASIBLE":
            for thr in (0.01, 0.005, 0.001):
                r_t = p4.solve_admm_strict(
                    m7, allow, A_eq, b_eq, blk_info,
                    cuts_A=tri_type[:, 0][None, :], cuts_b=np.array([thr]), max_iters=900,
                )
                print(f"  M <= {thr:.4f} cut: status={r_t['status']}, it={r_t['iters']}, dual_max={r_t.get('dual_max', 0):.3e}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    part_a_neg_hunt()
    part_b_flag5_sdp()
    print(f"\nCompleted Prong 1 in {time.time()-t0:.2f}s", flush=True)
