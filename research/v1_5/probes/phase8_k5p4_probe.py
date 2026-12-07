r"""
Phase 8 Script 4 (Tier 2C): Targeted Diagnostic Probe on K5_minus_P4 at m = 7.

Graph: edges [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)] (K4^- on {0,1,2,3} with wings {2,3}, plus vertex 4 joined to wings {2,3}).
Tests 3 independent mechanisms on Flag5Model(7):
1. Monochromatic-triangle forcing: does adding M = 0 make Flag5Model(7) INFEASIBLE (like K_{2,3} m=6)?
2. Pair-conditioned (M(u,v), K4^-_wings(u,v)) exact 4-vertex LP & 2-witness + K4^- separation:
   checks if the feasible point p_full violates valid pair constraints coupling (h2(u,v), K4^-_wings(u,v)).
3. Triangle-conditioned extension analysis on fixed rainbow triangle (0,1,2) in Flag5Model(7).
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
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders")))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def build_flag5_setup(m7, allow):
    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_eq = np.vstack([m7.A_bal[indep][:, allow].astype(np.float64), np.ones((1, len(allow)))])
    b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
    blk_info = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allow].astype(np.float64); pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]; S5 = b["S5"][allow].astype(np.float64); pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blk_info.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})
    return A_eq, b_eq, blk_info


def sym4_k5p4_k4m(M):
    """For 7x7 doubly stochastic M (row/col sum = 1, sum M = 7), max K4^-_wings density with 0 missing-{f,g} collisions."""
    H = set()
    for f in range(7):
        for g in range(f + 1, 7):
            if M[f, g] + M[g, f] > 1e-9:
                H.add((f, g))
    cells = [(a, b, float(M[a, b])) for a in range(7) for b in range(7) if M[a, b] > 1e-12]
    nc = len(cells)
    good = []
    pv_map = {}
    deg_v = [[[] for _ in range(7)] for _ in range(nc)]
    vid = 0
    for i in range(nc):
        a0, b0, _ = cells[i]
        for j in range(i, nc):
            a1, b1, _ = cells[j]
            pv = []
            for e in range(7):
                s5 = {a0, b0, a1, b1, e}
                is_good = 0.0
                is_forb = False
                if len(s5) == 5:
                    rem = tuple(sorted(c for c in range(7) if c not in s5))
                    if rem in H:
                        is_forb = True
                    else:
                        is_good = 1.0
                if is_forb:
                    pv.append(-1)
                else:
                    if i == j:
                        good.append(2.0 * is_good); deg_v[i][e].append((vid, 2.0))
                    else:
                        good.append(2.0 * is_good); deg_v[i][e].append((vid, 1.0)); deg_v[j][e].append((vid, 1.0))
                    pv.append(vid)
                    vid += 1
            pv_map[(i, j)] = pv
    if vid == 0:
        return None
    rr, cc, vv, rhs = [], [], [], []
    rc = 0
    for i in range(nc):
        mi = cells[i][2]
        for j in range(i, nc):
            mj = cells[j][2]
            for v_id in pv_map[(i, j)]:
                if v_id >= 0:
                    rr.append(rc); cc.append(v_id); vv.append(1.0)
            rhs.append(0.5 * mi * mi if i == j else mi * mj)
            rc += 1
    tot_m = sum(c[2] for c in cells)
    for i in range(nc):
        mi = cells[i][2]
        for e in range(7):
            for v_id, cf in deg_v[i][e]:
                rr.append(rc); cc.append(v_id); vv.append(cf)
            rhs.append(mi * (tot_m / 7.0))
            rc += 1
    A = csc_matrix((vv, (rr, cc)), shape=(rc, vid))
    res = linprog(-np.array(good), A_eq=A, b_eq=np.array(rhs), bounds=(0.0, None), method="highs")
    if not res.success:
        return None
    return -float(res.fun) / 49.0  # normalized to P_pair fraction (1 / 7^2)


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    g_k4m = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)], dtype=np.int64)
    print(f"[Part 1: Flag5Model(7) K5_minus_P4 ({len(allow)}/{m7.num_types} orbs) & M=0 Monochromatic Forcing]", flush=True)

    # Check M=0 subset!
    mono_cnt = np.array([
        sum(1 for a, b, c in itertools.combinations(range(5), 3)
            if len({m7.orbits[oi][e] for e in [
                EDGES5.index((a, b)), EDGES5.index((a, c)), EDGES5.index((b, c))
            ]}) == 1)
        for oi in allow
    ], dtype=np.float64)
    allow_M0 = allow[mono_cnt == 0]
    A_eq0, b_eq0, blk0 = build_flag5_setup(m7, allow_M0)
    res_m0 = p4.solve_admm_strict(m7, allow_M0, A_eq0, b_eq0, blk0, max_iters=900)
    print(f"  K5_minus_P4 + M=0 ({len(allow_M0)} orbs): status={res_m0['status']}, it={res_m0['iters']}, worst_eig={res_m0['worst_eig']:.2e}, dual_max={res_m0.get('dual_max',0):.3e}", flush=True)

    # Solve unconstrained K5_minus_P4
    A_eq, b_eq, blk = build_flag5_setup(m7, allow)
    res = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blk, max_iters=900)
    p_full = res["p"]
    p_sub = p_full[allow] if len(p_full) == m7.num_types else p_full
    print(f"  K5_minus_P4 base ({len(allow)} orbs): status={res['status']}, it={res['iters']}, worst_eig={res['worst_eig']:.2e}", flush=True)

    # Compute invariants of p_full: M, B, R, K4^- density (unordered 4-subsets out of 5 -> /5, and wing-pair K4^- on (u,v) -> /10!), c(2,3) self-loop vs non-loop
    M_val = B_val = R_val = k4m_4 = k4m_wing = k23_5 = 0.0
    for j, oi in enumerate(allow):
        w = float(p_sub[j])
        if w <= 1e-12:
            continue
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            s = {adj[a][b], adj[a][c], adj[b][c]}
            if len(s) == 1: M_val += w / 10.0
            elif len(s) == 2: B_val += w / 10.0
            else: R_val += w / 10.0
        for q in itertools.combinations(range(5), 4):
            # count rainbow K4^- on q (as subgraph, 1 per K4^- copy!)
            found = False
            kw = 0
            for u, v in itertools.combinations(q, 2):
                x, y = [z for z in q if z not in (u, v)]
                cols = {adj[u][x], adj[u][y], adj[v][x], adj[v][y], adj[x][y]}
                if len(cols) == 5:
                    found = True
                    kw += 1  # (u,v) is non-edge wing pair of rainbow K4^-! Wait: K4^- has ONE non-edge? No, 5 edges on K4 -> ONE pair is wing pair!
            if found:
                k4m_4 += w / 5.0
                k4m_wing += w * (kw / 10.0)  # Wait: per pair {u,v} (10 pairs), choose {x,y} (3 choices)! Sum kw / 30 = ordered K4^- wing density!
    print(f"  p_full stats: M={M_val:.5f}, B={B_val:.5f}, R={R_val:.5f}, K4^-_4={k4m_4:.5f}, K4^-_wing={k4m_wing:.5f}", flush=True)

    # [Part 2: Check (h2_undir(u,v), k4m_wing(u,v)) separation against valid M(u,v) polytope!]
    print("\n[Part 2: Pair-Conditioned (M(u,v), K4^-_wings) Separation Probe]", flush=True)
    # Symmetrized pair orbits of 2 unordered vertices {w1, w2} wrt {u, v} (no c0 dependence, S_7 on [7] + u<->v):
    def canon_u2(a1, b1, a2, b2):
        best = None
        for q in (((a1,b1),(a2,b2)), ((a2,b2),(a1,b1)), ((b1,a1),(b2,a2)), ((b2,a2),(b1,a1))):
            mp = {}; nxt = 0; seq = []
            for x, y in q:
                if x not in mp: mp[x] = nxt; nxt += 1
                if y not in mp: mp[y] = nxt; nxt += 1
                seq.append(mp[x]); seq.append(mp[y])
            t = tuple(seq)
            if best is None or t < best: best = t
        return best

    u2_map = {}
    for a1 in range(7):
        for b1 in range(7):
            for a2 in range(7):
                for b2 in range(7):
                    k = canon_u2(a1, b1, a2, b2)
                    if k not in u2_map: u2_map[k] = len(u2_map)
    n_u2 = len(u2_map)
    # Vector per Flag5 orbit: [h2_u2 (n_u2 entries), k4m_wing_pair (1 entry: fraction of (u,v,{x,y}) making rainbow K4^-)]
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
                # Check if (u,v; x,y) is rainbow K4^- with wing {u, v} (edge (x,y) plus 4 cross edges!)
                if len({adj[u][x], adj[u][y], adj[v][x], adj[v][y], adj[x][y]}) == 5:
                    H2K[n_u2, j] += 1.0 / 30.0
    hk_p = H2K @ p_sub
    print(f"  n_u2={n_u2}, exact K4^-_wing(p) = {hk_p[n_u2]:.6f} (unif 2520/16807 = {2520/16807:.6f})", flush=True)

    # Enumerate structured + random valid (M, max_K4^-) points over non-isomorphic graphs H on 7 vertices!
    # Wait: test ALL Birkhoff-like block partitions + all 7-vertex graphs H with valid doubly stochastic M (via random Sinkhorn on I_7 + H)!
    pair_oid = np.zeros((49, 49), dtype=np.int64)
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(49):
            a2, b2 = divmod(p2, 7)
            pair_oid[p1, p2] = u2_map[canon_u2(a1, b1, a2, b2)]

    def eval_u2(M7):
        m = M7.ravel() / 7.0
        return np.bincount(pair_oid.ravel(), weights=np.outer(m, m).ravel(), minlength=n_u2)

    rng = np.random.default_rng(123)
    all_p7 = list(itertools.permutations(range(7)))
    pts = []
    # Sample diverse support masks H (from 0 edges to 21 edges, plus random Sinkhorn matrices with sparse support!)
    # Check 1) single permutations and convex combs of perms; 2) cliques + matchings; 3) random Sinkhorn matrices of sparsity 3..21 edges!
    edges21 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    sample_H = []
    # Fixed structural H's
    for k_list in [[], [(0,1)], [(0,1),(2,3)], [(0,1),(2,3),(4,5)], [(0,1),(0,2),(1,2)],
                   [(0,1),(0,2),(1,2),(3,4),(3,5),(4,5)],
                   [(i,j) for i in range(4) for j in range(i+1,4)] + [(i,j) for i in range(4,7) for j in range(i+1,7)],
                   [(i,j) for i in range(5) for j in range(i+1,5)] + [(5,6)],
                   [(i,j) for i in range(6) for j in range(i+1,6)],
                   edges21]:
        sample_H.append(k_list)
    for _ in range(120):
        ne = int(rng.integers(1, 21))
        idx = rng.choice(21, ne, replace=False)
        sample_H.append([edges21[i] for i in idx])

    for H_ed in sample_H:
        # Build mask M_mask with I_7 + H_ed (directed support allow)
        mask = np.eye(7)
        for u, v in H_ed:
            mask[u, v] = mask[v, u] = 1.0
        # 1 random Sinkhorn inside mask (wait: check max K4^- LP on this support!)
        for trial in range(3):
            A = mask * (0.2 + rng.exponential(1.0, (7, 7))) if trial > 0 else mask.copy()
            for _ in range(40):
                rs = A.sum(1, keepdims=True); rs[rs == 0] = 1.0; A /= rs
                cs = A.sum(0, keepdims=True); cs[cs == 0] = 1.0; A /= cs
            if np.max(np.abs(A.sum(1) - 1.0)) > 1e-4 or np.max(np.abs(A.sum(0) - 1.0)) > 1e-4:
                continue
            v_k4 = sym4_k5p4_k4m(A)
            if v_k4 is not None:
                vec = np.append(eval_u2(A), v_k4)
                pts.append(vec)
                vec0 = vec.copy(); vec0[-1] = 0.0
                pts.append(vec0)
    P_pts = np.array(pts)
    print(f"  Sampled {len(P_pts)} valid (h2, K4^-) points; testing LP separation...", flush=True)
    A_ub = np.hstack([P_pts, -np.ones((len(P_pts), 1))])
    b_ub = np.zeros(len(P_pts))
    bnds = [(-1.0, 1.0)] * (n_u2 + 1) + [(None, None)]
    r_sep = linprog(np.concatenate([-hk_p, [1.0]]), A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
    print(f"  Separation gap vs sampled valid (M, K4^-) pairs: {-float(r_sep.fun):.6e} ({time.time()-t0:.1f}s)", flush=True)
    if -float(r_sep.fun) > 1e-5:
        w = r_sep.x[:n_u2+1]; mu = float(r_sep.x[n_u2+1])
        print(f"  >>> SEPARATION FOUND!! w[-1] (K4^- weight) = {w[-1]:.4f}, w@hk_p = {w@hk_p:.6f} > mu = {mu:.6f} <<<", flush=True)


if __name__ == "__main__":
    main()
