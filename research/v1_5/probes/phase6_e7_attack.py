r"""
Phase 6 Script 3: Attack on All 9 Unsettled Non-K4 Cores (+ K4) at e(G) = 7 (m = 7)
- Part A: Reconstruct all 9 non-K4 unsettled cores + K4; check SA rainbow counts on K_8 (t=1), K_15 (t=2), K_22 (t=3)
- Part B: Check Flag5Model(7) strict ADMM on K4, K2_join_I3, K5-P4_core, plus Tutte-Berge pair-matching cuts for K2_join_I3!
  Mathematical insight for K2_join_I3 (K_{2,3} + edge (u,v)):
    For pair (u,v) of color c0 = c(u,v), {u,v} extends to rainbow K2_join_I3 iff H(u,v) - {c0} has nu >= 3!
    Wait: look at the induced 6-vertex subgraph on [7] \ {c0}!! That has the EXACT SAME 4 maximal masks (nu <= 2 on 6 vertices)!!
"""
import itertools
import math
import os
import random
import sys
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders")))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph


def reconstruct_unsettled_cores():
    cores = [
        ("K4_m7", nx.complete_graph(4)),
        ("K2_join_I3", nx.Graph([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])),
        ("K5_minus_P4", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)])),
        ("C6_m7", nx.cycle_graph(6)),
        ("C7_m7", nx.cycle_graph(7)),
        ("K3_disj_C4", nx.Graph([(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 6), (5, 6)])),
        ("Core6_222224", nx.Graph([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (3, 5), (4, 5)])),
        ("Core6_222233a", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 5), (4, 5)])),
        ("Core6_222233b", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5)])),
        ("Core6_222233c", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 4), (2, 4), (3, 5), (4, 5)])),
    ]
    return cores


def build_balanced_random(n, m, rng):
    """Build random balanced m-coloring of K_n (n = m*t + 1) via cyclic (even t) or 1-factorization."""
    t = (n - 1) // m
    adj = [[-1] * n for _ in range(n)]
    if n % 2 == 1:
        assert t % 2 == 0
        step = t // 2
        diffs = list(range(1, (n - 1) // 2 + 1))
        assert len(diffs) == m * step
        rng.shuffle(diffs)
        for c in range(m):
            for d in diffs[c * step:(c + 1) * step]:
                for u in range(n):
                    v = (u + d) % n
                    adj[u][v] = adj[v][u] = c
    else:
        nm1 = n - 1
        factors = []
        for f in range(nm1):
            edges = [(f, nm1)]
            for k in range(1, n // 2):
                u = (f - k) % nm1
                v = (f + k) % nm1
                edges.append((u, v))
            factors.append(edges)
        assert len(factors) == m * t
        rng.shuffle(factors)
        for c in range(m):
            for f_edges in factors[c * t:(c + 1) * t]:
                for u, v in f_edges:
                    adj[u][v] = adj[v][u] = c
    for u in range(n):
        degs = [0] * m
        for v in range(n):
            if u != v:
                assert 0 <= adj[u][v] < m
                degs[adj[u][v]] += 1
        assert all(dg == t for dg in degs)
    return adj


def sa_min_rainbow(n, m, G, rng, steps=1500):
    """Fast 4-cycle Kempe swap SA minimizing rainbow copies of G in balanced m-coloring of K_n."""
    adj = build_balanced_random(n, m, rng)
    edges_G = list(G.edges())
    vG = G.number_of_nodes()
    eG = G.number_of_edges()

    def count_rainbow():
        # Count via injective maps of vG vertices (fast only on K_8 / K_15 for small checks!)
        cnt = 0
        # Use networkx or recursive backtracking over sorted vertices / edges
        e0_u, e0_v = edges_G[0]
        def bt(idx_v, used_mask, used_c):
            nonlocal cnt
            if idx_v == vG:
                cnt += 1
                return
            for x in range(n):
                if (used_mask >> x) & 1:
                    continue
                # Check all edges of G from idx_v to < idx_v
                ok = True
                new_c = used_c
                for prev in range(idx_v):
                    if G.has_edge(prev, idx_v):
                        c = adj[assign[prev]][x]
                        if (new_c >> c) & 1:
                            ok = False
                            break
                        new_c |= (1 << c)
                if ok:
                    assign[idx_v] = x
                    bt(idx_v + 1, used_mask | (1 << x), new_c)
        assign = [0] * vG
        bt(0, 0, 0)
        return cnt

    # For K_15, full vG=6,7 backtracking per step is slow; just evaluate sampled balanced + Kempe-relaxed K_8 & K_15!
    best = count_rainbow()
    cur = best
    if n == 8 and vG <= 7:
        for st in range(steps):
            # pick alternating 4-cycle u-a-v-b
            u, v = rng.sample(range(n), 2)
            a, b = rng.sample(range(n), 2)
            if len({u, v, a, b}) < 4:
                continue
            c1 = adj[u][a]
            c2 = adj[a][v]
            if c1 == c2 or adj[v][b] != c1 or adj[b][u] != c2:
                continue
            adj[u][a] = adj[a][u] = c2
            adj[a][v] = adj[v][a] = c1
            adj[v][b] = adj[b][v] = c2
            adj[b][u] = adj[u][b] = c1
            nc = count_rainbow()
            if nc <= cur or rng.random() < math.exp(-(nc - cur) / max(0.5, 5.0 * (1.0 - st / steps))):
                cur = nc
                if nc < best:
                    best = nc
                if best == 0:
                    return 0
            else:
                adj[u][a] = adj[a][u] = c1
                adj[a][v] = adj[v][a] = c2
                adj[v][b] = adj[b][v] = c1
                adj[b][u] = adj[u][b] = c2
    return best


def part_a_k8_probes(cores):
    print("[Part A: Balanced K_8 (t=1) & Random Circulant K_15/K_22 Rainbow Probe on All 10 Unsettled Cores]", flush=True)
    rng = random.Random(202612)
    for name, G in cores:
        # K_8 Kempe SA (3 restarts of 800 swaps if vG <= 7; K_8 has 8 vertices!)
        best_8 = min(sa_min_rainbow(8, 7, G, rng, steps=1200) for _ in range(3))
        # Also test 3 random balanced circulants on K_15
        best_15 = min(sa_min_rainbow(15, 7, G, rng, steps=0) for _ in range(3)) if G.number_of_nodes() <= 6 else "skip"
        print(f"  {name:15s} (v={G.number_of_nodes()}, e={G.number_of_edges()}): K_8_SA_min={best_8}, K_15_circ3_min={best_15}", flush=True)


def part_b_k2_join_i3_and_k5mp4():
    print("\n[Part B: Flag5Model(7) + 2-Vertex Tutte-Berge Cuts for 5-Vertex Cores K2_join_I3 & K5_minus_P4]", flush=True)
    m7 = Flag5Model(7)
    cores5 = [
        ("K4_m7", nx.complete_graph(4)),
        ("K2_join_I3", nx.Graph([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])),
        ("K5_minus_P4", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)])),
    ]
    for cname, G in cores5:
        gedges = list(G.edges())
        allowed = [i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, gedges)]
        res = m7.solve_sdp_cutting_plane(allowed, max_iters=60, tol=1e-6, verbose=False)
        print(f"  Flag5(7) direct on {cname:12s} ({len(allowed)}/{m7.num_types} orbs): status={res['status']}", flush=True)

    # Check K2_join_I3 Tutte-Berge pair density bound!
    # Wait: for pair (u,v) of color c0 = c(u,v), H(u,v) - {c0} is a 6-vertex graph on [7]\{c0} with nu <= 2!
    # Wait: how many NON-LOOP pairs avoid c0? Look at exact average of E_nl(u,v) at m=7: (7-1)*t = 6*t!
    # In H(u,v) on 7 vertices: deg_{G(u,v)}(c0) = 2t - 2, all other a != c0 have deg = 2t.
    # Let's run the exact 49-var LP maximizing E_nl(u,v) on [7] subject to H(u,v) - {c0} having nu <= 2 (4 S6-orbits)!
    import exp1_k23_tutte_berge as e1
    masks6 = e1.part_a_tutte_berge_masks()
    print("  [Tutte-Berge LP at m=7 for K2_join_I3: max E_nl(u,v)/t when H(u,v)-{c0} has nu <= 2]:", flush=True)
    for mi in masks6:
        # Add color c0=6! On 0..5 edges allowed are mi['allowed_36']; edges touching c0=6 (rows/cols with 6) are ALL allowed!
        # Variables: M[a, b] >= 0 (49 vars)
        # Constraints: row/col sums == 1 (1..5 -> 1/7 or in t-units: 1.0), M[a,b]==0 for a,b in 0..5 not in allowed_36!
        # Objective: max sum_{a != b} M[a,b] = 7 - sum_a M[a,a]
        c_obj = [-1.0 if a != b else 0.0 for a in range(7) for b in range(7)]
        aset = set(mi["allowed_36"])
        bnds = []
        for a in range(7):
            for b in range(7):
                if a < 6 and b < 6 and (a * 6 + b) not in aset:
                    bnds.append((0.0, 0.0))
                else:
                    bnds.append((0.0, 1.0))
        A_eq = []
        b_eq = []
        for a in range(7):
            row = [1.0 if i == a else 0.0 for i in range(7) for j in range(7)]
            A_eq.append(row); b_eq.append(1.0)
        for b in range(6):
            row = [1.0 if j == b else 0.0 for i in range(7) for j in range(7)]
            A_eq.append(row); b_eq.append(1.0)
        r_lp = linprog(c_obj, A_eq=np.array(A_eq), b_eq=np.array(b_eq), bounds=bnds, method="highs")
        max_enl = -float(r_lp.fun)  # in t-units: since sum M = 7t, wait: row sum=1 means total E_nl = sum_{a!=b} M = max 7, vs avg 6!
        print(f"    Mask {mi['orbit_id']} (c0=6): max_Enl/t = {max_enl:.4f} (vs m=7 avg 6.0000!)", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    cores = reconstruct_unsettled_cores()
    part_a_k8_probes(cores)
    part_b_k2_join_i3_and_k5mp4()
    print(f"\nCompleted Phase 6 e=7 probe in {time.time()-t0:.2f}s", flush=True)
