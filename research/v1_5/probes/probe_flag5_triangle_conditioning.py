r"""
Stage 3: Triangle-Tensor & M=0 / Degree-3 Conditioning Inside Flag5(7)
for K_2 + \overline{K_3} (m = 7) and K_5 - P_4 (m = 7).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import sys
import time
import numpy as np
from scipy.linalg import qr
from scipy.optimize import linprog

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
for p in (SCRATCH_DIR, BUILDERS_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4
import phase8_k2i3_m7_joint as k2j


def indep_balance(m7, allow):
    A_sub = m7.A_bal[:, allow].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_bal_indep = m7.A_bal[indep][:, allow].astype(np.float64)
    A_eq = np.vstack([A_bal_indep, np.ones((1, len(allow)))])
    b_eq = np.zeros(rk + 1)
    b_eq[-1] = 1.0
    return A_bal_indep, A_eq, b_eq


def make_blks(m7, allow, names):
    blks = []
    for bname in names:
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
        blks.append({
            "name": bname, "sc": sc, "S5_sc": S5 * sc,
            "pair_mat": pm, "pair_mat_flat": pm.ravel(),
            "osizes": osz, "n_orb": len(osz),
        })
    return blks


def tri_counts_per_orbit(m7):
    M_c = np.zeros(m7.num_types)
    B_c = np.zeros(m7.num_types)
    R_c = np.zeros(m7.num_types)
    for oi, rep in enumerate(m7.orbits):
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = rep[e_idx]
        for a, b, c in itertools.combinations(range(5), 3):
            ln = len({adj[a][b], adj[a][c], adj[b][c]})
            if ln == 1:
                M_c[oi] += 0.1
            elif ln == 2:
                B_c[oi] += 0.1
            else:
                R_c[oi] += 0.1
    return M_c, B_c, R_c


def build_h3_and_tb_pts(m7, allow, seed=2026):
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
    all_p7 = list(itertools.permutations(range(7)))
    rng = np.random.default_rng(seed)
    pts = []
    for edges in masks6:
        allow_e = set((r, r) for r in range(7))
        for u, v in edges:
            allow_e.add((u, v)); allow_e.add((v, u))
        for c in range(7):
            allow_e.add((6, c)); allow_e.add((c, 6))
        E_idx = sorted(r * 7 + c for r, c in allow_e)
        d = len(E_idx); pos_of = {e: idx for idx, e in enumerate(E_idx)}
        t_e1, t_e2, t_e3, t_mul, t_oid = [], [], [], [], []
        for i1 in range(d):
            for i2 in range(i1, d):
                for i3 in range(i2, d):
                    t_e1.append(i1); t_e2.append(i2); t_e3.append(i3)
                    t_mul.append(1 if (i1 == i2 == i3) else (3 if (i1 == i2 or i2 == i3) else 6))
                    t_oid.append(tri_map[(E_idx[i1], E_idx[i2], E_idx[i3])])
        t_e1 = np.array(t_e1); t_e2 = np.array(t_e2); t_e3 = np.array(t_e3)
        t_mul = np.array(t_mul, dtype=np.float64); t_oid = np.array(t_oid)
        B = []
        for p in all_p7:
            if all((r, p[r]) in allow_e for r in range(7)):
                v = np.zeros(d)
                for r in range(7):
                    v[pos_of[r * 7 + p[r]]] = 1.0 / 7.0
                B.append(v)
        B = np.array(B)
        mix = [np.mean(B, axis=0)] + [
            rng.dirichlet(np.ones(min(6, len(B)))) @ B[rng.choice(len(B), min(6, len(B)), replace=False)]
            for _ in range(300)
        ]
        V = np.vstack([B, np.array(mix)])
        W = V[:, t_e1] * V[:, t_e2] * V[:, t_e3] * t_mul[None, :]
        out = np.zeros((len(V), n_o3))
        for r_i in range(len(V)):
            out[r_i] = np.bincount(t_oid, weights=W[r_i], minlength=n_o3)
        pts.append(out)
    return H3, np.vstack(pts), masks6


def part1_k2i3_m0_and_mono_tb3(m7, M_c, B_c, R_c):
    print("[Part 1: K2 + I3 (m = 7) — M = 0 Test + Mono-TB3 Polytope & Solution X-Ray]", flush=True)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)
    allow_M0 = np.array([oi for oi in allow if M_c[oi] == 0.0], dtype=np.int64)
    print(f"  K2+I3-free orbits: {len(allow)}, M=0 subset: {len(allow_M0)}", flush=True)

    # 1A. Test M = 0 plain Flag5(7)
    _, A_eq_M0, b_eq_M0 = indep_balance(m7, allow_M0)
    blks_M0 = make_blks(m7, allow_M0, ("v1", "mono", "bi", "rain"))
    r_M0 = p4.solve_admm_strict(m7, allow_M0, A_eq_M0, b_eq_M0, blks_M0, max_iters=1800)
    print(f"  Flag5(7) [M = 0, plain]: status={r_M0['status']} iters={r_M0.get('iters')} worst_eig={r_M0.get('worst_eig')} dual_max={r_M0.get('dual_max')}", flush=True)

    # 1B. Test M = 0 with + 3wTB
    A_bal_M0, _, _ = indep_balance(m7, allow_M0)
    H3_M0, P_pts, masks6 = build_h3_and_tb_pts(m7, allow_M0)
    r_M0_tb = k2j.solve_joint_admm(m7, allow_M0, A_bal_M0, blks_M0, H3_M0, P_pts, max_iters=1800)
    print(f"  Flag5(7) [M = 0 + 3wTB]: status={r_M0_tb['status']} iters={r_M0_tb.get('iters')} worst_eig={r_M0_tb.get('worst_eig'):.2e} dual_max={r_M0_tb.get('dual_max')}", flush=True)

    # 1C. Coherent 3-marginal TB polytope feasibility for balanced 7x7x7 tensors T[a, b, c]
    # Test ALL 20 unordered triples (m0 <= m1 <= m2) from the 4 masks6:
    # For each edge-pair (u, v), (v, w), (w, u), color of spine is 0, so allowed off-diagonal pairs are masks6[mi]!
    # Plus diagonal colors 0..6 are allowed (since 0 is diagonal, wait: in masks6 for K2+I3, can (a, b) have a==0 or b==0 or a==b?
    # Yes! In build_h3_and_tb_pts, allow_e = diag union mask union row/col 6 (shifted to color 0 in [7], wait: 6 was c0=0!).)
    print("\n  [Coherent Balanced 3-Marginal TB Polytope (7x7x7 tensor T[a,b,c]) Across All 20 (m0,m1,m2) Triples]", flush=True)
    allow_sets = []
    for edges in masks6:
        ae = set((r, r) for r in range(7))
        for u, v in edges:
            ae.add((u, v)); ae.add((v, u))
        for c in range(7):
            ae.add((6, c)); ae.add((c, 6))
        allow_sets.append(ae)

    # Build equality matrix for 7x7x7 tensor sum_{b,c}=1/7, sum_{a,c}=1/7, sum_{a,b}=1/7
    nT3 = 343
    rows_t, cols_t, vals_t = [], [], []
    rc = 0
    for a in range(7):
        for b in range(7):
            for c in range(7):
                pass
    for a in range(7):
        for b in range(7):
            for c in range(7):
                rows_t.append(a); cols_t.append((a * 7 + b) * 7 + c); vals_t.append(1.0)
                rows_t.append(7 + b); cols_t.append((a * 7 + b) * 7 + c); vals_t.append(1.0)
                rows_t.append(14 + c); cols_t.append((a * 7 + b) * 7 + c); vals_t.append(1.0)
    from scipy.sparse import csc_matrix
    A_t = csc_matrix((vals_t, (rows_t, cols_t)), shape=(21, 343))
    b_t = np.full(21, 1.0 / 7.0)
    feas_triples = []
    for m0 in range(4):
        for m1 in range(m0, 4):
            for m2 in range(m1, 4):
                s0, s1, s2 = allow_sets[m0], allow_sets[m1], allow_sets[m2]
                bnds = [
                    (0.0, 1.0) if ((a, b) in s0 and (b, c) in s1 and (c, a) in s2) else (0.0, 0.0)
                    for a in range(7) for b in range(7) for c in range(7)
                ]
                res = linprog(np.zeros(343), A_eq=A_t, b_eq=b_t, bounds=bnds, method="highs")
                if res.success:
                    feas_triples.append((m0, m1, m2))
                print(f"    (m0,m1,m2)=({m0},{m1},{m2}): {'FEAS' if res.success else 'INFEAS'}", flush=True)

    # 1D. X-ray the Flag5(7)+3wTB feasible p* solution (from allow, all M >= 0):
    print("\n  [X-Raying Flag5(7)+3wTB Feasible Solution p* & Mono-K3 Neighborhood]", flush=True)
    A_bal, _, _ = indep_balance(m7, allow)
    H3, P_pts, _ = build_h3_and_tb_pts(m7, allow)
    blks = make_blks(m7, allow, ("v1", "mono", "bi", "rain"))
    r_feas = k2j.solve_joint_admm(m7, allow, A_bal, blks, H3, P_pts, max_iters=900)
    if r_feas["status"] == "FEASIBLE":
        p_pos = r_feas["p"]
        M_val = float(np.dot(M_c[allow], p_pos))
        B_val = float(np.dot(B_c[allow], p_pos))
        R_val = float(np.dot(R_c[allow], p_pos))
        print(f"  p* (M={M_val:.5f}, B={B_val:.5f}, R={R_val:.5f}), active orbits (>1e-4) = {int(np.sum(p_pos > 1e-4))}", flush=True)
        top_idx = np.argsort(-p_pos)[:10]
        for ti in top_idx:
            oi = allow[ti]
            print(f"    w={p_pos[ti]:.5f} M={M_c[oi]:.1f} B={B_c[oi]:.1f} R={R_c[oi]:.1f} orb={m7.orbits[oi]}", flush=True)
        # Inspect conditional mono-K3 2-attachment matrix (v3_blocks['mono'])
        p_full = np.zeros(m7.num_types)
        p_full[allow] = p_pos
        Gm_mono = m7.moment_matrix("mono", p_full)
        evals_m = np.linalg.eigvalsh(Gm_mono)
        print(f"  Mono Gram matrix (343x343): trace={np.trace(Gm_mono):.5f}, rank(>1e-5)={int(np.sum(evals_m > 1e-5))}, top5_eigs={np.round(evals_m[-5:], 6)}", flush=True)


def part2_k5p4_xray(m7, M_c, B_c, R_c):
    print("\n[Part 2: K_5 - P_4 (m = 7) — Solution X-Ray & Degree-3 H3 Separation Check]", flush=True)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)], dtype=np.int64)
    _, A_eq, b_eq = indep_balance(m7, allow)
    blks = make_blks(m7, allow, ("v1", "mono", "bi", "rain"))
    r_base = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blks, max_iters=900)
    print(f"  Base Flag5(7) K5-P4: status={r_base['status']} worst_eig={r_base.get('worst_eig'):.2e}", flush=True)
    if r_base["status"] == "FEASIBLE":
        p_full = r_base["p"]
        p_pos = p_full[allow]
        M_val = float(np.dot(M_c, p_full))
        B_val = float(np.dot(B_c, p_full))
        R_val = float(np.dot(R_c, p_full))
        print(f"  K5-P4 p*: M={M_val:.5f}, B={B_val:.5f}, R={R_val:.5f}, active(>1e-4)={int(np.sum(p_pos > 1e-4))}", flush=True)
        for ti in np.argsort(-p_pos)[:10]:
            oi = allow[ti]
            print(f"    w={p_pos[ti]:.5f} M={M_c[oi]:.1f} B={B_c[oi]:.1f} R={R_c[oi]:.1f} orb={m7.orbits[oi]}", flush=True)

        for bname in ("v1", "mono", "bi", "rain"):
            Gm = m7.moment_matrix(bname, p_full)
            ev = np.linalg.eigvalsh(Gm)
            print(f"    Block {bname:4s} ({Gm.shape[0]:3d}x{Gm.shape[0]:3d}): rank(>1e-5)={int(np.sum(ev > 1e-5)):3d}, top5={np.round(ev[-5:], 5)}", flush=True)

    # Also test K5-P4 WITH 3wTB masks? No, K5-P4 doesn't forbid K2+I3, it has 2 edges inside the 3-set!
    # Wait: test whether K5-P4 + v2 (49x49 pair-centered symmetric block!) kills M > 0 or narrows M!
    print("  Testing K5-P4 + v2 symmetric 49x49 block on Flag5(7)...", flush=True)
    k2j.build_v2_block(m7)
    blks_v2 = make_blks(m7, allow, ("v1", "v2", "mono", "bi", "rain"))
    r_v2 = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blks_v2, max_iters=1200)
    print(f"  K5-P4 (+v2): status={r_v2['status']} worst_eig={r_v2.get('worst_eig'):.2e} dual_max={r_v2.get('dual_max')}", flush=True)


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    M_c, B_c, R_c = tri_counts_per_orbit(m7)
    print(f"Loaded Flag5Model(7) ({m7.num_types} orbs) in {time.time()-t0:.2f}s\n", flush=True)
    part1_k2i3_m0_and_mono_tb3(m7, M_c, B_c, R_c)
    part2_k5p4_xray(m7, M_c, B_c, R_c)
    print(f"\nCompleted Stage 3 in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
