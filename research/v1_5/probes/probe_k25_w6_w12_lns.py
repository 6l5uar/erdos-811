r"""
Stage 1B: Unconstrained K_25 (t = 4) W_6 / W_{12}-Seeded Soft-Penalty WalkSAT/Tabu
+ Exact HiGHS MILP Large Neighborhood Search (LNS) for Class A ({2K_3, Bowtie}-free, m = 6).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import random
import sys
import time
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
if RESEARCH_DIR not in sys.path:
    sys.path.insert(0, RESEARCH_DIR)

from verify_2k3_bowtie_breakthroughs import FA, FORB_FA, CORE7, _solve_k13_forb
from probe_classA_k25_k37_equivariant import has_rainbow_sub_2k3_bowtie


def make_w6_blowup_k25(rng):
    """Exact 24-vertex 4-blowup of W_6 (0 FORB_FA among all 24 vertices!) + apex vertex 24."""
    verts = [(i, e) for i in range(3) for e in range(2)]
    M6 = [[(-(u[0] + v[0]) % 3) + 3 * ((u[1] ^ v[1]) ^ (1 if u[0] == v[0] else 0)) for v in verts] for u in verts]
    # Note: on K_6, M6[i][i] is valid (we can blow up diagonal blocks too!).
    # Each part has 4 vertices: i in 0..5 -> vertices 4*i .. 4*i+3.
    # For u in part i, v in part j, adj[u][v] = M6[i][j] (wait: every vertex in part i has 4 edges of M6[i][i] minus 1 self = 3 of M6[i][i], and 4 of each other color!).
    # Vertex 24 gets balanced edges to 24 vertices: 4 of each color 0..5 -> 24 = 4*6!
    #Wait: inside part i, a vertex u has 3 edges of M6[i][i] (needs 1 more from vertex 24!) and 4 edges of each other color (0 more from 24?! No, 3+1=4, total = 3 + 5*4 = 23!).
    # Wait: if vertex 24 connects to u in part i with M6[i][i], then part i (size 4) would give all 4 of vertex 24's edges color M6[i][i]... wait M6[0..2][i]=0, M6[3..5][i]=2? No: M6[i][i] = (-(2*i)%3) + 3*(1) in {3, 4, 5}! Only colors {3,4,5} appear on diagonal!
    # Wait: in a blowup of W_6, every vertex of part i has degree 3 inside part i, so it NEEDS color M6[i][i] to vertex 24 -> vertex 24 would need 8 edges of each of {3,4,5} and 0 of {0,1,2}!
    # Still a great near-balanced zero-FORB_FA start! Let's build BOTH the exact blowup (with balanced 24-connections swapped minimally) AND an exact balanced start!
    n = 25
    adj = [[-1] * n for _ in range(n)]
    for u in range(24):
        for v in range(u + 1, 24):
            adj[u][v] = adj[v][u] = M6[u // 4][v // 4]
    cols24 = [c for c in range(6) for _ in range(4)]
    rng.shuffle(cols24)
    for u in range(24):
        adj[24][u] = adj[u][24] = cols24[u]
    return adj


def make_w12_blowup_k25(rng):
    """Exact 12-vertex L-diag Class A solution doubled (12x2 = 24) + apex 24."""
    # Solve N=12 Class A using quick backtracking (takes < 0.05s) or reuse explicit W_{12}
    # Let's generate a 12-vertex Class A coloring via quick DFS matching N=12 (12=1+11? Wait: N=12 has degree 11, not 6t!):
    # In verify_2k3_bowtie_breakthroughs.py, N=12 had degree [2,2,2,2,2,1] -> 1 missing edge at each vertex (perfect matching = 12th color!).
    # Doubling 12 vertices (2 per part): each part has 2 vertices joined by the missing/L-diag color!
    # Let's build a quick DFS for N=12 Class A L-diag:
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in FORB_FA:
        for x, y, z in itertools.permutations((a, b, c)):
            forb_mask[x][y] |= 1 << z
    # Even faster: use W_6 on Z_3 x Z_2 with 2-fold blowup and 4-fold blowup; check if W_6(4x6) alone works first!
    # Let's also solve exact 12-vertex L-diag: row0 = [0,0,1,1,2,2,3,3,4,4,5] -> vertex i has L-diag missing partner i^1 or color 5!
    # Wait: just construct Z_{11} + inf or simple 2-blowup of W_6 rotated: W_6 has zero FORB_FA trivially!
    # What about 12-vertex L-diag from W_12? Let's write tiny 20-line N=12 solver in 0.05s!
    n12 = 12
    # Try coloring K_12 where deg <= [2,2,2,2,2,1] with 0 FORB_FA:
    adj12 = [[-1] * 12 for _ in range(12)]
    deg12 = [[0] * 6 for _ in range(12)]
    maxd = [2, 2, 2, 2, 2, 1]
    edges12 = [(u, v) for u in range(12) for v in range(u + 1, 12)]
    # Fix vertex 0..5 matching to make degree of color 5 = 1: (0,1), (2,3), (4,5), (6,7), (8,9), (10,11) all get color 5
    for i in range(0, 12, 2):
        adj12[i][i + 1] = adj12[i + 1][i] = 5
        deg12[i][5] += 1; deg12[i + 1][5] += 1
    rem_e = [(u, v) for (u, v) in edges12 if adj12[u][v] == -1]

    def bt(idx):
        if idx == len(rem_e):
            return True
        u, v = rem_e[idx]
        forbid = 0
        for w in range(12):
            if w != u and w != v and adj12[u][w] != -1 and adj12[v][w] != -1:
                forbid |= forb_mask[adj12[u][w]][adj12[v][w]]
        for c in range(5):
            if deg12[u][c] < 2 and deg12[v][c] < 2 and not ((forbid >> c) & 1):
                adj12[u][v] = adj12[v][u] = c
                deg12[u][c] += 1; deg12[v][c] += 1
                if bt(idx + 1):
                    return True
                deg12[u][c] -= 1; deg12[v][c] -= 1
                adj12[u][v] = adj12[v][u] = -1
        return False

    ok = bt(0)
    assert ok
    n = 25
    adj = [[-1] * n for _ in range(n)]
    for u in range(24):
        for v in range(u + 1, 24):
            iu, iv = u // 2, v // 2
            adj[u][v] = adj[v][u] = 5 if iu == iv else adj12[iu][iv]
    cols24 = [c for c in range(6) for _ in range(4)]
    rng.shuffle(cols24)
    for u in range(24):
        adj[24][u] = adj[u][24] = cols24[u]
    return adj


def make_random_balanced_k25(rng):
    """Exact 4-regular 6-factorization on K_25 via cyclic palette."""
    diffs = [c for c in range(6) for _ in range(2)]
    rng.shuffle(diffs)
    adj = [[-1] * 25 for _ in range(25)]
    for u in range(25):
        for d in range(1, 13):
            v = (u + d) % 25
            adj[u][v] = adj[v][u] = diffs[d - 1]
    return adj


def run_soft_sa_k25(init_adj, forb_list, rng, steps=18000, label="seed"):
    n = 25
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in forb_list:
        for x, y, z in itertools.permutations((a, b, c)):
            forb_mask[x][y] |= 1 << z

    adj = [row[:] for row in init_adj]
    deg = [[0] * 6 for _ in range(n)]
    for u in range(n):
        for v in range(n):
            if u != v:
                deg[u][adj[u][v]] += 1

    def count_forb_full():
        tot = 0
        for a in range(n):
            for b in range(a + 1, n):
                cab = adj[a][b]
                for c in range(b + 1, n):
                    if (forb_mask[cab][adj[a][c]] >> adj[b][c]) & 1:
                        tot += 1
        return tot

    cur_forb = count_forb_full()
    cur_bal = sum(abs(deg[u][c] - 4) for u in range(n) for c in range(6))

    best_forb_bal0 = 10 ** 9 if cur_bal > 0 else cur_forb
    best_pair = (cur_forb, cur_bal)
    best_adj_bal0 = [row[:] for row in adj] if cur_bal == 0 else None

    w_forb = 1.0
    w_bal = 3.0
    for st in range(1, steps + 1):
        u = rng.randrange(n)
        v = rng.randrange(n - 1)
        if v >= u:
            v += 1
        old_c = adj[u][v]
        new_c = rng.randrange(5)
        if new_c >= old_c:
            new_c += 1

        # O(n) exact delta for forb_count
        d_forb = 0
        row_u = adj[u]
        row_v = adj[v]
        fm_old = forb_mask[old_c]
        fm_new = forb_mask[new_c]
        for w in range(n):
            if w != u and w != v:
                cuw = row_u[w]
                cvw = row_v[w]
                d_forb += ((fm_new[cuw] >> cvw) & 1) - ((fm_old[cuw] >> cvw) & 1)

        d_bal = (
            abs(deg[u][old_c] - 1 - 4) - abs(deg[u][old_c] - 4)
            + abs(deg[u][new_c] + 1 - 4) - abs(deg[u][new_c] - 4)
            + abs(deg[v][old_c] - 1 - 4) - abs(deg[v][old_c] - 4)
            + abs(deg[v][new_c] + 1 - 4) - abs(deg[v][new_c] - 4)
        )

        temp = max(0.2, 4.0 * (1.0 - st / steps))
        dE = w_forb * d_forb + w_bal * d_bal
        if dE <= 0 or rng.random() < np.exp(-dE / temp):
            adj[u][v] = adj[v][u] = new_c
            deg[u][old_c] -= 1; deg[v][old_c] -= 1
            deg[u][new_c] += 1; deg[v][new_c] += 1
            cur_forb += d_forb
            cur_bal += d_bal
            if cur_bal == 0 and cur_forb < best_forb_bal0:
                best_forb_bal0 = cur_forb
                best_adj_bal0 = [row[:] for row in adj]
                if cur_forb == 0:
                    return 0, 0, best_adj_bal0
            if (cur_forb, cur_bal) < best_pair:
                best_pair = (cur_forb, cur_bal)
        if st % 500 == 0:
            # Dynamic weight adaptation to push balance to 0 cleanly
            if cur_bal > 0:
                w_bal = min(12.0, w_bal * 1.15)
            else:
                w_bal = max(2.5, w_bal * 0.95)
    return best_forb_bal0, best_pair, best_adj_bal0


def milp_lns_window(adj_init, free_verts, forb_list, time_limit=10.0):
    """Exact MILP minimizing FORB violations over edges touching free_verts, exact deg-4 balance on ALL vertices."""
    n = 25
    free_set = set(free_verts)
    free_edges = [(u, v) for u in range(n) for v in range(u + 1, n) if (u in free_set or v in free_set)]
    nF = len(free_edges)
    fe_idx = {e: i for i, e in enumerate(free_edges)}
    forb_set = {tuple(sorted(x)) for x in forb_list}

    # Precompute fixed degrees from frozen edges
    fixed_deg = [[0] * 6 for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            if (u, v) not in fe_idx:
                c = adj_init[u][v]
                fixed_deg[u][c] += 1
                fixed_deg[v][c] += 1

    # Triangles with >= 1 free edge:
    # - 1 free edge: directly penalizes forbidden color on that free edge (NO extra slack var needed!)
    # - 2 or 3 free edges: add continuous slack v_t >= 0 for each triangle-triple? Wait: count unique triangles with 2 or 3 free edges!
    tris_23 = []
    linear_cost = np.zeros(nF * 6, dtype=np.float64)
    fixed_viols = 0
    for a, b, c in itertools.combinations(range(n), 3):
        f_list = [e for e in ((a, b), (a, c), (b, c)) if e in fe_idx]
        if not f_list:
            t_c = tuple(sorted((adj_init[a][b], adj_init[a][c], adj_init[b][c])))
            if t_c in forb_set:
                fixed_viols += 1
        elif len(f_list) == 1:
            e = f_list[0]
            other = [adj_init[x][y] for (x, y) in ((a, b), (a, c), (b, c)) if (x, y) != e]
            if other[0] != other[1]:
                for col in range(6):
                    if col != other[0] and col != other[1]:
                        if tuple(sorted((col, other[0], other[1]))) in forb_set:
                            linear_cost[fe_idx[e] * 6 + col] += 1.0
        else:
            tris_23.append((a, b, c, f_list))

    # For each triangle in tris_23, allow slack s_tri >= 0? Actually only triangles with 2 or 3 free edges touching (free_verts):
    # Note if free_verts has size 8:
    # - 2 free edges: 1 frozen vertex x outside free_verts? Wait: any triangle (a,b,c) with >=2 free edges has >=1 vertex in free_verts!
    # Specifically: >=2 vertices in free_verts -> ALL edges free (3 free edges)!
    # Only 1 vertex in free_verts -> EXACTLY 2 free edges!
    # Count for |free_verts|=8: C(8,3) + C(8,2)*17 + 8*C(17,2) = 56 + 476 + 1088 = 1620 triangles! Wait: 60 perms * 1620 too big;
    # Use ONE integer/continuous penalty var s_tri >= 0 per triangle (1620 vars) with:
    #   for each forbidden (c1, c2, c3): x[e1,c1] + x[e2,c2] (+ x[e3,c3]) - s_tri <= rhs!
    # Wait: even 1620 * 60 = 97,200 rows -> prune only 1-vertex-in-free OR use |free_verts|=6 (C(6,3)+C(6,2)*19+6*C(19,2)=20+285+1026 = 1331)!
    # Actually for |free_verts|=7 (including 1 fixed outer triangle check), check ONLY triangles with >=2 vertices in free_verts? No, all 1620!
    # Let's shrink constraint count using 10 forbidden UNORDERED triples? Still 60 ordered triples. Let's pick |free_verts|=6 -> nF = 15 + 6*19 = 129 free edges (774 bin vars!).
    nV_bin = nF * 6
    nS = len(tris_23)
    nv = nV_bin + nS
    rr, cc, vv, lbs, ubs = [], [], [], [], []
    rc = 0
    for ei in range(nF):
        for col in range(6):
            rr.append(rc); cc.append(ei * 6 + col); vv.append(1.0)
        lbs.append(1.0); ubs.append(1.0); rc += 1
    for u in range(n):
        for col in range(6):
            req = 4 - fixed_deg[u][col]
            if req < 0:
                return None, None
            inc = [fe_idx[(min(u, v), max(u, v))] for v in range(n) if v != u and (min(u, v), max(u, v)) in fe_idx]
            for ei in inc:
                rr.append(rc); cc.append(ei * 6 + col); vv.append(1.0)
            lbs.append(float(req)); ubs.append(float(req)); rc += 1

    # Triangle violations (note: a vertex inside free_verts with 2 free edges has 1 frozen edge e_f!)
    for ti, (a, b, c, f_list) in enumerate(tris_23):
        s_col = nV_bin + ti
        es = [(a, b), (a, c), (b, c)]
        if len(f_list) == 2:
            e_froz = next(e for e in es if e not in fe_idx)
            cf = adj_init[e_froz[0]][e_froz[1]]
            e1, e2 = fe_idx[f_list[0]], fe_idx[f_list[1]]
            for fa, fb, fc in forb_set:
                if cf not in (fa, fb, fc):
                    continue
                rem = [x for x in (fa, fb, fc) if x != cf]
                for c1, c2 in ((rem[0], rem[1]), (rem[1], rem[0])):
                    rr.extend([rc, rc, rc]); cc.extend([e1 * 6 + c1, e2 * 6 + c2, s_col]); vv.extend([1.0, 1.0, -1.0])
                    lbs.append(-np.inf); ubs.append(1.0); rc += 1
        else:
            e1, e2, e3 = fe_idx[es[0]], fe_idx[es[1]], fe_idx[es[2]]
            for fa, fb, fc in forb_set:
                for c1, c2, c3 in itertools.permutations((fa, fb, fc)):
                    rr.extend([rc, rc, rc, rc]); cc.extend([e1 * 6 + c1, e2 * 6 + c2, e3 * 6 + c3, s_col]); vv.extend([1.0, 1.0, 1.0, -1.0])
                    lbs.append(-np.inf); ubs.append(2.0); rc += 1

    c_obj = np.zeros(nv)
    c_obj[:nV_bin] = linear_cost
    c_obj[nV_bin:] = 1.0
    integ = np.zeros(nv, dtype=int)
    integ[:nV_bin] = 1
    bnds_lb = np.zeros(nv)
    bnds_ub = np.concatenate([np.ones(nV_bin), np.full(nS, 10.0)])
    A_sp = csc_matrix((vv, (rr, cc)), shape=(rc, nv))
    res = milp(c=c_obj, integrality=integ, bounds=Bounds(bnds_lb, bnds_ub), constraints=LinearConstraint(A_sp, lbs, ubs), options={"time_limit": time_limit})
    if res.x is None:
        return None, None
    adj_out = [row[:] for row in adj_init]
    for ei, (u, v) in enumerate(free_edges):
        col = int(np.argmax(res.x[ei * 6 : ei * 6 + 6]))
        adj_out[u][v] = adj_out[v][u] = col
    return adj_out, fixed_viols + int(round(res.fun))


def main():
    t0 = time.time()
    rng = random.Random(20261213)
    print("[Stage 1B: Unconstrained K_25 W_6/W_{12} Soft-Penalty SA & Exact MILP-LNS]", flush=True)

    best_forb_overall = 10 ** 9
    best_adj_overall = None

    seeds = []
    for i in range(4):
        seeds.append((f"W6_blowup_{i}", make_w6_blowup_k25(rng)))
    for i in range(4):
        seeds.append((f"W12_blowup_{i}", make_w12_blowup_k25(rng)))
    for i in range(4):
        seeds.append((f"Random_cyclic_{i}", make_random_balanced_k25(rng)))

    print("\n[Engine 1: Soft-Penalty WalkSAT/SA on K_25 (FORB_FA)]", flush=True)
    for label, init_adj in seeds:
        bf, bp, badj = run_soft_sa_k25(init_adj, FORB_FA, rng, steps=18000, label=label)
        print(f"  {label:16s}: best_bal0_FORB={bf:4d}, best_pair(forb,bal)={bp}", flush=True)
        if bf < best_forb_overall and badj is not None:
            best_forb_overall = bf
            best_adj_overall = badj
        if bf == 0:
            res = has_rainbow_sub_2k3_bowtie(badj, 25)
            print(f"  *** ZERO FORB_FA ON K_25!! 2K3/Bowtie={res} ***", flush=True)
            with open(os.path.join(SCRATCH_DIR, "k25_sa_sat.json"), "w", encoding="utf-8") as f:
                json.dump({"label": label, "adj": badj}, f)
            return

    print(f"\n[Engine 2: Exact HiGHS MILP-LNS around best SA state (FORB={best_forb_overall})]", flush=True)
    cur_adj = best_adj_overall
    for win in range(6):
        if time.time() - t0 > 75.0:
            break
        free_vs = rng.sample(range(25), 6)
        new_adj, val = milp_lns_window(cur_adj, free_vs, FORB_FA, time_limit=8.0)
        print(f"  LNS window {win} (free={free_vs}): val={val}", flush=True)
        if new_adj is not None and val <= best_forb_overall:
            best_forb_overall = val
            cur_adj = new_adj
            if val == 0:
                res = has_rainbow_sub_2k3_bowtie(cur_adj, 25)
                print(f"  *** ZERO FORB_FA VIA LNS!! 2K3/Bowtie={res} ***", flush=True)
                return

    print(f"\nCompleted Stage 1B in {time.time() - t0:.2f}s (best bal=0 FORB_FA = {best_forb_overall})", flush=True)


if __name__ == "__main__":
    main()
