r"""
Phase 8 Script 2 (Tier 2A): Find 3-Witness Tutte-Berge Cuts Rendering K2_join_I3 (m = 7) INFEASIBLE on Flag5Model(7).

Runs rich Birkhoff+mixture sampling across the 4 maximal 7x7 Tutte-Berge masks (c0 = 6 free row/col)
and executes a fast [FULL] (119-orbit) cutting-plane loop against strict ADMM Flag5Model(7).
Saves winning cut vectors to k2i3_m7_tb_cuts_infeas.json in SCRATCH.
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
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders")))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))

from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph
import phase4_k23_handelman_cert as p4


def canon_pair3(p1, p2, p3):
    best = None
    pts = (p1, p2, p3)
    for swap_uv in (False, True):
        q = tuple((b, a) for a, b in pts) if swap_uv else pts
        for perm in itertools.permutations(q):
            mp = {6: 6}
            nxt = 0
            seq = []
            for x, y in perm:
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


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    g_k2i3 = [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]
    allow = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k2i3)], dtype=np.int64)
    print(f"Loaded Flag5Model(7): {m7.num_types} orbs, allow(K2_join_I3-free)={len(allow)} ({time.time()-t0:.2f}s)", flush=True)

    # Canonicalize ALL 20,825 unordered triples over 7x7 cells (even if absent from 1246 K2I3-free orbits -> wait: check full H3!)
    o3_map = {}
    o3_list = []
    tri_map = {}
    for p1 in range(49):
        a1, b1 = divmod(p1, 7)
        for p2 in range(p1, 49):
            a2, b2 = divmod(p2, 7)
            for p3 in range(p2, 49):
                a3, b3 = divmod(p3, 7)
                k = canon_pair3((a1, b1), (a2, b2), (a3, b3))
                oid = o3_map.get(k)
                if oid is None:
                    oid = len(o3_list)
                    o3_map[k] = oid
                    o3_list.append(k)
                tri_map[(p1, p2, p3)] = oid
    n_o3 = len(o3_list)
    print(f"Full 3-witness orbits on 7x7 (c0=6 fixed): n_o3={n_o3} ({time.time()-t0:.2f}s)", flush=True)

    # Exact H3 matrix (n_o3 x len(allow))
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
                cm = {c: i for i, c in enumerate(rem)}
                cm[c0] = 6
                ws = [w for w in range(5) if w != u and w != v]
                key = canon_pair3(
                    (cm[adj[u][ws[0]]], cm[adj[v][ws[0]]]),
                    (cm[adj[u][ws[1]]], cm[adj[v][ws[1]]]),
                    (cm[adj[u][ws[2]]], cm[adj[v][ws[2]]]),
                )
                H3[o3_map[key], j] += 1.0 / 10.0

    # Sample rich cloud across the 4 maximal Tutte-Berge masks
    masks6 = [
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (2, 3)],
        [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
        [(0, 1), (0, 5), (1, 5), (2, 3), (2, 4), (3, 4)],
    ]
    all_p7 = list(itertools.permutations(range(7)))
    rng = np.random.default_rng(2026)
    pts = []
    for mi, edges in enumerate(masks6):
        allow_e = set((r, r) for r in range(7))
        for u, v in edges:
            allow_e.add((u, v)); allow_e.add((v, u))
        for c in range(7):
            allow_e.add((6, c)); allow_e.add((c, 6))
        E_idx = sorted(r * 7 + c for r, c in allow_e)
        d = len(E_idx)
        pos_of = {e: idx for idx, e in enumerate(E_idx)}
        t_e1, t_e2, t_e3, t_mul, t_oid = [], [], [], [], []
        for i1 in range(d):
            p1 = E_idx[i1]
            for i2 in range(i1, d):
                p2 = E_idx[i2]
                for i3 in range(i2, d):
                    p3 = E_idx[i3]
                    t_e1.append(i1); t_e2.append(i2); t_e3.append(i3)
                    t_mul.append(1 if (i1 == i2 == i3) else (3 if (i1 == i2 or i2 == i3) else 6))
                    t_oid.append(tri_map[(p1, p2, p3)])
        t_e1 = np.array(t_e1); t_e2 = np.array(t_e2); t_e3 = np.array(t_e3)
        t_mul = np.array(t_mul, dtype=np.float64); t_oid = np.array(t_oid)
        bverts = []
        for p in all_p7:
            if all((r, p[r]) in allow_e for r in range(7)):
                v = np.zeros(d)
                for r in range(7):
                    v[pos_of[r * 7 + p[r]]] = 1.0 / 7.0
                bverts.append(v)
        B = np.array(bverts)

        def eval_batch(V):
            W = V[:, t_e1] * V[:, t_e2] * V[:, t_e3] * t_mul[None, :]
            out = np.zeros((len(V), n_o3))
            for r_i in range(len(V)):
                out[r_i] = np.bincount(t_oid, weights=W[r_i], minlength=n_o3)
            return out

        pts.append(eval_batch(B))
        mix = [np.mean(B, axis=0)]
        for k_cnt, reps in [(2, 1000), (3, 800), (5, 800), (10, 600), (20, 400)]:
            for _ in range(reps):
                idx = rng.choice(len(B), min(k_cnt, len(B)), replace=False)
                w = rng.dirichlet(np.ones(len(idx)))
                mix.append(w @ B[idx])
        pts.append(eval_batch(np.array(mix)))
        print(f"  Mask {mi}: d={d}, |B|={len(B)}, sampled={len(B)+len(mix)} pts", flush=True)
    P_pts = np.vstack(pts)
    print(f"Total P_pts shape = {P_pts.shape} ({time.time()-t0:.2f}s)", flush=True)

    # Setup Flag5Model(7) ADMM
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

    A_ub = np.hstack([P_pts, -np.ones((len(P_pts), 1))])
    b_ub = np.zeros(len(P_pts))
    bnds = [(-1.0, 1.0)] * n_o3 + [(None, None)]
    cuts_w, cuts_A, cuts_b, cuts_mu = [], [], [], []

    for rd in range(1, 16):
        cA = np.array(cuts_A) if cuts_A else None
        cb = np.array(cuts_b) if cuts_b else None
        res = p4.solve_admm_strict(m7, allow, A_eq, b_eq, blk_info, cuts_A=cA, cuts_b=cb, max_iters=1200)
        st, it, we, dm = res["status"], res["iters"], res["worst_eig"], res.get("dual_max", 0.0)
        print(f"  [FULL] Round {rd:2d} ({len(cuts_w):2d} cuts): status={st:10s} it={it:4d} worst_eig={we:.2e} dual_max={dm:.3e} ({time.time()-t0:.1f}s)", flush=True)
        if st == "INFEASIBLE":
            out_path = os.path.join(SCRATCH_DIR, "k2i3_m7_tb_cuts_infeas.json")
            with open(out_path, "w", encoding="utf-8") as f:
                json.dump({"n_o3": n_o3, "o3_list": [list(k) for k in o3_list], "cuts_w": [w.tolist() for w in cuts_w], "cuts_mu_emp": cuts_mu}, f)
            print(f">>> SAVED WINNING CUTS ({len(cuts_w)} cuts) TO {out_path} <<<", flush=True)
            break
        p_sub = res["p"][allow] if len(res["p"]) == m7.num_types else res["p"]
        h_p = H3 @ p_sub
        r_sep = linprog(np.concatenate([-h_p, [1.0]]), A_ub=A_ub, b_ub=b_ub, bounds=bnds, method="highs")
        gap = -float(r_sep.fun)
        print(f"    sep gap = {gap:.6e}", flush=True)
        if gap < 1e-5:
            print("  [SATURATED] sep gap < 1e-5 while FEASIBLE!", flush=True)
            break
        w_cut = r_sep.x[:n_o3]
        mu_cut = float(r_sep.x[n_o3])
        cuts_w.append(w_cut)
        cuts_A.append(w_cut @ H3)
        cuts_b.append(mu_cut)
        cuts_mu.append(mu_cut)


if __name__ == "__main__":
    main()
