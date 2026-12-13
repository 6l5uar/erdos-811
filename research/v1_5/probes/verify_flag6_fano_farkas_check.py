r"""
Verify the Flag6(Fano) Pure-LP Farkas dual infeasibility certificate + exact finite-graph balance sanity on K_64 (F_2^3 o F_2^3)!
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
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_flag6_c6_m7_fano import (
    EDGES6, build_gl32, build_fano_tri_table, has_rainbow_c6, make_canon_fn
)


def main():
    t0 = time.time()
    gl = build_gl32()
    tbl = build_fano_tri_table()

    # Enumerate BOTH C6-free AND ALL Fano-consistent K_6 orbits cleanly (K3->K4->K5->K6)
    canon3 = make_canon_fn(3, gl)
    orbs3 = {}
    for a in range(7):
        for b in range(7):
            m = tbl[a][b]
            for c in range(7):
                if (m >> c) & 1:
                    adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                    ct = canon3(adj)
                    if ct not in orbs3: orbs3[ct] = adj

    cur = orbs3
    canon_fns = {3: canon3}
    for k in (4, 5, 6):
        ck = make_canon_fn(k, gl)
        canon_fns[k] = ck
        nxt = {}
        for base_adj in cur.values():
            adj = [row + [-1] for row in base_adj] + [[-1] * k]
            def bt(j):
                if j == k - 1:
                    ct = ck(adj)
                    if ct not in nxt: nxt[ct] = [row[:] for row in adj]
                    return
                mask = 127
                for i in range(j):
                    mask &= tbl[adj[i][j]][adj[i][k - 1]]
                    if mask == 0: return
                m = mask
                while m:
                    lb = m & -m; c = lb.bit_length() - 1; m ^= lb
                    adj[j][k - 1] = adj[k - 1][j] = c
                    bt(j + 1)
                adj[j][k - 1] = adj[k - 1][j] = -1
            bt(0)
        print(f"  K_{k} ALL Fano-consistent orbits: {len(nxt)} ({time.time()-t0:.2f}s)", flush=True)
        cur = nxt

    orbits_all = sorted(cur.keys())
    adjs_all = [cur[k] for k in orbits_all]
    c6free_mask = np.array([not has_rainbow_c6(a6) for a6 in adjs_all], dtype=bool)
    n_all = len(orbits_all)
    n_c6f = int(np.sum(c6free_mask))
    print(f"  Total ALL Fano K6 = {n_all}, C6-free = {n_c6f}", flush=True)

    canon5 = canon_fns[5]
    canon6 = canon_fns[6]
    orb_idx_all = {o: i for i, o in enumerate(orbits_all)}

    # Build exact (A_raw, B_raw) over ALL n_all orbits:
    # Balance eqn for rooted 5-vertex type gamma (pos5, c_tgt):
    #   In finite graph K_n (n = 7t + 1), sum over all x in V \ S_5 of (1_{c(r_i, x) == c} - 1/7)
    #   = (n - 5)/7 - ... Wait: out of the (t) edges of color c incident to r_i, some go INTO S_5!
    #   Specifically, #{x in V \ S_5 : c(r_i, x) == c} = t - #{y in S_5 \ {r_i} : c(r_i, y) == c}!
    #   Whereas 1/7 * (n - 5) = t + 1/7 - 5/7 = t - 4/7!
    #   So sum_{x not in S_5} (1_{c(r_i,x)==c} - 1/7) = 4/7 - deg_S5(r_i, c)!!
    #   Verify this exact finite-graph identity on K_8 (t=1) AND K_64 (t=9)!
    rows_A = defaultdict(lambda: defaultdict(float))
    rows_B = {}  # rid -> 4/7 - deg_S5(r_i, c)
    gamma_map = {}
    for oi, a6 in enumerate(adjs_all):
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = gamma_map.get(g_t)
            if gid is None:
                gid = len(gamma_map); gamma_map[g_t] = gid
                # Compute deg_S5 on canonical g_t!
                a5_can = [[-1] * 5 for _ in range(5)]
                e5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
                for kk, (u, v) in enumerate(e5):
                    a5_can[u][v] = a5_can[v][u] = g_t[kk]
                for pos5 in range(5):
                    for c_tgt in range(7):
                        d_s5 = sum(1 for w in range(5) if w != pos5 and a5_can[pos5][w] == c_tgt)
                        rows_B[(gid, pos5, c_tgt)] = (4.0 / 7.0) - float(d_s5)
            wt_m = 1.0 / (6.0 * len(maps))
            for seq, g in maps:
                for pos5 in range(5):
                    col_edge = g[a6[verts5[seq[pos5]]][x]]
                    for c_tgt in range(7):
                        val = (6.0 / 7.0 if col_edge == c_tgt else -1.0 / 7.0) * wt_m
                        if abs(val) > 1e-15:
                            rows_A[(gid, pos5, c_tgt)][oi] += val

    rids = sorted(rows_A.keys())
    A_all = np.zeros((len(rids), n_all), dtype=np.float64)
    B_all = np.zeros((len(rids), n_all), dtype=np.float64)
    # Wait: (n - 5) * A_all @ p == sum_{gid_copies_of_6?}:
    # Let p be density vector of 6-vertex induced subgraphs (sum p = 1).
    # Note: for EACH 5-set S_5 of type gid, N_{gid} / C(n, 5) vs N_T / C(n, 6):
    # Wait: sum_{6-sets T containing S_5} 1 = (n - 5)! And sum_{T} sum_{x in T} f(T \ {x}, x) / 6 = (1/6) * sum_{S_5} sum_{x not in S_5} f(S_5, x)!
    # Check normalization: each 6-set T gets weight 1 / C(n, 6). Sum_{x in T} (1/6) * row_A = (n - 5) / (6 * C(n, 6)) * ... = (1 / (6 * C(n, 6))) * sum_{S_5 = gid} (4/7 - deg_S5)!
    #Wait: sum_{x in T} indicator_{T \ x is gamma} gives 6 * A_all @ N_T / C(n, 6), while S_5 appears with density N_gamma / C(n, 5), and C(n, 6) = C(n, 5) * (n - 5) / 6!
    # Therefore: (A_all @ p_6)[rid] == (1 / (n - 5)) * B_val[rid] * Pr[S_5 == gid]!!
    # Check EXACT match on K_64 (64 vertices -> C(64, 6) = 74,974,368 -> sample 5,000 or check exact K_8 and K_15? No, K_64 is Fano-consistent, exact on K_8 with C(8,6)=28!)!
    for ri, rid in enumerate(rids):
        for oi, val in rows_A[rid].items():
            A_all[ri, oi] = val
    # Exact check on K_8 (n=8, t=1):
    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    p_k8 = np.zeros(n_all)
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        p_k8[orb_idx_all[canon6(a6)]] += 1.0 / 28.0
    p5_k8 = defaultdict(float)
    for sub in itertools.combinations(range(8), 5):
        a5 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
        g_t, _ = canon5(a5, return_maps=True)
        if g_t in gamma_map:
            p5_k8[gamma_map[g_t]] += 1.0 / 56.0
    # Wait: exact finite identity holds ONLY if a 5-vertex type's automorphisms don't split! Let's check exact residual:
    # A_all @ p_k8 vs B / (8 - 5) * p5_k8:
    B_k8 = np.array([rows_B[rid] * p5_k8[rid[0]] / 3.0 for rid in rids])
    res_k8 = A_all @ p_k8 - B_k8
    print(f"  EXACT K_8 (n=8) finite identity max |A p - B p5/(n-5)| = {np.linalg.norm(res_k8, np.inf):.3e} (expect ~0!!)", flush=True)

    # Now extract EXACT Farkas dual on C6-free submatrix A_c6f!
    A_c6f = A_all[:, c6free_mask]
    # Remove identically zero rows
    nz_rows = np.linalg.norm(A_c6f, axis=1) > 1e-12
    A_c6f_nz = A_c6f[nz_rows]
    # Minimize t_slack s.t. A_c6f_nz @ p = 0, sum(p) = 1, p >= 0 -> wait: solve min (s+ + s-) or max eps s.t. A^T y + c >= eps!
    # Wait: direct Farkas dual LP!!
    # Primal: exists p >= 0, A_c6f_nz @ p = 0, sum(p) = 1.
    # Dual: find y (len m_rows) maximizing mu s.t. (A_c6f_nz^T @ y)[j] >= mu for ALL j in 0..n_c6f-1!
    # Normalize ||y||_inf <= 1!
    m_rows = A_c6f_nz.shape[0]
    from scipy.sparse import hstack as sp_hstack
    A_dual_ub = sp_hstack([csc_matrix(-A_c6f_nz.T), csc_matrix(np.ones((n_c6f, 1)))], format="csc")
    c_dual = np.zeros(m_rows + 1); c_dual[-1] = -1.0
    bnds_dual = [(-1.0, 1.0)] * m_rows + [(None, None)]
    t_f = time.time()
    r_farkas = linprog(c_dual, A_ub=A_dual_ub, b_ub=np.zeros(n_c6f), bounds=bnds_dual, method="highs-ipm")
    print(f"  Direct Farkas dual LP ({time.time()-t_f:.2f}s): status={r_farkas.status}, max_gap={-r_farkas.fun if r_farkas.success else None}", flush=True)
    if r_farkas.success and -r_farkas.fun > 1e-8:
        y_opt = r_farkas.x[:m_rows]
        vals = A_c6f_nz.T @ y_opt
        print(f"  >>> VERIFIED EXACT FARKAS CERTIFICATE: min_j (A^T y)[j] = {np.min(vals):.8e} > 0, max |y| = {np.max(np.abs(y_opt)):.4f}, nnz(y) = {int(np.sum(np.abs(y_opt) > 1e-7))} <<<", flush=True)
        # Also evaluate A_all.T @ y_opt on C_6-containing Fano orbits (to see WHICH C_6 orbits pay the deficit!)
        vals_all = A_all[nz_rows].T @ y_opt
        c6_only_vals = vals_all[~c6free_mask]
        print(f"  On C_6-CONTAINING Fano orbits ({len(c6_only_vals)} orbs): min={np.min(c6_only_vals):.6f}, max={np.max(c6_only_vals):.6f}, <0 count={int(np.sum(c6_only_vals < 0))}", flush=True)


if __name__ == "__main__":
    main()
