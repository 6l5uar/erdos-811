r"""
Step 1: Extend Flag6 Pure-LP / Farkas Engine to Orb14_Fano, Orb13_K6lift, and Orb11_6666222
for C_6 (m = 7), testing BOTH:
  - Part A: P_3-restricted Flag6 (forbidding non-F rainbow P_3's on all 3 orbits)
  - Part B: K_3-restricted Flag6 (forbidding non-F rainbow triangles on Orb13_K6lift and Orb11_6666222)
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
from scipy.sparse import csc_matrix, hstack as sp_hstack

PROBES_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(PROBES_DIR, ".."))
BUILDERS_DIR = os.path.join(V15_DIR, "builders")
for p in (PROBES_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase3_c6_m7_rigorous import get_15_orbits_and_sols, solve_343_with_vec
from probe_flag6_c6_m7_fano import has_rainbow_c6, make_canon_fn


def compute_aut_group(triples):
    tset = {tuple(sorted(t)) for t in triples}
    auts = []
    for p in itertools.permutations(range(7)):
        if {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in tset} == tset:
            auts.append(p)
    return auts


def build_tri_table_for_family(triples):
    """allowed_third[a][b] = bitmask of c in {0..6} s.t. (a,b,c) is mono, bi, or in triples."""
    tset = {tuple(sorted(t)) for t in triples}
    tbl = [[0] * 7 for _ in range(7)]
    for a in range(7):
        for b in range(7):
            if a == b:
                tbl[a][b] = 127
            else:
                mask = (1 << a) | (1 << b)
                for c in range(7):
                    if c != a and c != b and tuple(sorted((a, b, c))) in tset:
                        mask |= (1 << c)
                tbl[a][b] = mask
    return tbl


def check_all_p3_in_family(adj, tset):
    k = len(adj)
    for a, b, c, d in itertools.permutations(range(k), 4):
        if a < d:  # each P_3 counted once
            c1, c2, c3 = adj[a][b], adj[b][c], adj[c][d]
            if c1 != c2 and c2 != c3 and c1 != c3:
                if tuple(sorted((c1, c2, c3))) not in tset:
                    return False
    return True


def check_all_k3_in_family(adj, tset):
    k = len(adj)
    for a, b, c in itertools.combinations(range(k), 3):
        c1, c2, c3 = adj[a][b], adj[a][c], adj[b][c]
        if c1 != c2 and c2 != c3 and c1 != c3:
            if tuple(sorted((c1, c2, c3))) not in tset:
                return False
    return True


def run_flag6_family(name, triples, aut_group, mode, max_orbits=60000, time_cap=120.0):
    """
    mode in {"P3", "K3"}.
    """
    t0 = time.time()
    print(f"\n==================================================================", flush=True)
    print(f"[{name} | mode={mode}] |F|={len(triples)}, |Aut(F)|={len(aut_group)}", flush=True)
    tset = {tuple(sorted(t)) for t in triples}
    tbl = build_tri_table_for_family(triples)

    canon3 = make_canon_fn(3, aut_group)
    orbs3 = {}
    if mode == "P3":
        # K_3 has no P_3: enumerate all 7-colored K_3 orbits
        for a in range(7):
            for b in range(7):
                for c in range(7):
                    adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                    ct = canon3(adj)
                    if ct not in orbs3:
                        orbs3[ct] = adj
    else:
        for a in range(7):
            for b in range(7):
                m = tbl[a][b]
                for c in range(7):
                    if (m >> c) & 1:
                        adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                        ct = canon3(adj)
                        if ct not in orbs3:
                            orbs3[ct] = adj
    print(f"  K_3 orbits: {len(orbs3)} ({time.time()-t0:.2f}s)", flush=True)

    cur = orbs3
    canon_fns = {3: canon3}
    aborted = False
    for k in (4, 5, 6):
        if mode == "K3" and k == 6 and len(cur) > 3500:
            print(f"  K_5 = {len(cur)} > 3,500 threshold for K3 mode; stopping K_6 expansion.", flush=True)
            aborted = True
            break
        ck = make_canon_fn(k, aut_group)
        canon_fns[k] = ck
        nxt = {}
        timed_out = False
        capped = False
        for base_adj in cur.values():
            if time.time() - t0 > time_cap:
                timed_out = True
                break
            if len(nxt) >= max_orbits:
                capped = True
                break
            adj = [row + [-1] for row in base_adj] + [[-1] * k]

            def bt(j):
                nonlocal timed_out, capped
                if timed_out or capped:
                    return
                if j == k - 1:
                    if time.time() - t0 > time_cap:
                        timed_out = True
                        return
                    ct = ck(adj)
                    if ct not in nxt:
                        nxt[ct] = [row[:] for row in adj]
                        if len(nxt) >= max_orbits:
                            capped = True
                    return
                mask = 127
                if mode == "K3":
                    for i in range(j):
                        mask &= tbl[adj[i][j]][adj[i][k - 1]]
                        if mask == 0:
                            return
                else:
                    # 1. End edge at v = k - 1: u - w - j - v
                    for u in range(k - 1):
                        if u == j:
                            continue
                        for w in range(k - 1):
                            if w == j or w == u:
                                continue
                            mask &= tbl[adj[u][w]][adj[w][j]]
                            if mask == 0:
                                return
                    # 2. End edge at j: u - w - v - j (w < j, u != j, w)
                    # 3. Middle edge (j, v): u - j - v - w (w < j, u != j, w)
                    for w in range(j):
                        cwv = adj[w][k - 1]
                        for u in range(k - 1):
                            if u == j or u == w:
                                continue
                            mask &= tbl[adj[u][w]][cwv]
                            mask &= tbl[adj[u][j]][cwv]
                            if mask == 0:
                                return
                m = mask
                while m:
                    lb = m & -m
                    c = lb.bit_length() - 1
                    m ^= lb
                    adj[j][k - 1] = adj[k - 1][j] = c
                    bt(j + 1)
                    if timed_out or capped:
                        break
                adj[j][k - 1] = adj[k - 1][j] = -1

            bt(0)
            if timed_out or capped:
                break
        status_note = ""
        if timed_out:
            status_note = " [TIMEOUT]"
        elif capped:
            status_note = " [ORBIT CAP REACHED]"
        print(f"  K_{k} orbits: {len(nxt)}{status_note} ({time.time()-t0:.2f}s)", flush=True)
        cur = nxt
        if timed_out or capped:
            aborted = True
            break

    if aborted:
        return {"name": name, "mode": mode, "status": "ABORTED_ENUM"}

    orbits_all = sorted(cur.keys())
    adjs_all = [cur[o] for o in orbits_all]
    for a6 in adjs_all:
        if mode == "P3":
            assert check_all_p3_in_family(a6, tset)
        else:
            assert check_all_k3_in_family(a6, tset)
    c6free_mask = np.array([not has_rainbow_c6(a6) for a6 in adjs_all], dtype=bool)
    n_all = len(orbits_all)
    n_c6f = int(np.sum(c6free_mask))
    n_c6c = n_all - n_c6f
    print(f"  Verified all K_6 ({n_all}): C6-free={n_c6f}, C6-containing={n_c6c} ({time.time()-t0:.2f}s)", flush=True)

    # Build balance matrix A_all
    canon5 = canon_fns[5]
    rows_A = defaultdict(lambda: defaultdict(float))
    gamma_map = {}
    for oi, a6 in enumerate(adjs_all):
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = gamma_map.get(g_t)
            if gid is None:
                gid = len(gamma_map)
                gamma_map[g_t] = gid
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
    for ri, rid in enumerate(rids):
        for oi, val in rows_A[rid].items():
            A_all[ri, oi] = val

    A_c6f = A_all[:, c6free_mask]
    nz_rows = np.linalg.norm(A_c6f, axis=1) > 1e-12
    A_c6f_nz = A_c6f[nz_rows]
    m_rows = A_c6f_nz.shape[0]
    print(f"  Balance matrix A_c6f_nz shape = {A_c6f_nz.shape} ({time.time()-t0:.2f}s)", flush=True)

    # Direct Farkas dual LP: max mu s.t. (A^T y)[j] >= mu, ||y||_inf <= 1
    A_dual_ub = sp_hstack([csc_matrix(-A_c6f_nz.T), csc_matrix(np.ones((n_c6f, 1)))], format="csc")
    c_dual = np.zeros(m_rows + 1)
    c_dual[-1] = -1.0
    bnds_dual = [(-1.0, 1.0)] * m_rows + [(None, None)]
    t_lp = time.time()
    r_farkas = linprog(c_dual, A_ub=A_dual_ub, b_ub=np.zeros(n_c6f), bounds=bnds_dual, method="highs-ipm")
    dt_lp = time.time() - t_lp
    mu_val = -float(r_farkas.fun) if r_farkas.success else None
    print(f"  Direct Farkas dual LP ({dt_lp:.2f}s): status={r_farkas.status}, max_gap={mu_val}", flush=True)

    if r_farkas.success and mu_val is not None and mu_val > 1e-8:
        y_opt = r_farkas.x[:m_rows]
        vals_f = A_c6f_nz.T @ y_opt
        min_f = float(np.min(vals_f))
        nnz_y = int(np.sum(np.abs(y_opt) > 1e-7))
        vals_all = A_all[nz_rows].T @ y_opt
        c6_vals = vals_all[~c6free_mask]
        min_c6 = float(np.min(c6_vals)) if len(c6_vals) else 0.0
        max_c6 = float(np.max(c6_vals)) if len(c6_vals) else 0.0
        neg_c6 = int(np.sum(c6_vals < 0)) if len(c6_vals) else 0
        print(f"  >>> PURE-LP INFEASIBLE!! min_c6f={min_f:.8f}, nnz(y)={nnz_y}/{m_rows} <<<", flush=True)
        print(f"  On C6-containing ({n_c6c} orbs): min={min_c6:.6f}, max={max_c6:.6f}, <0 count={neg_c6}", flush=True)
        return {
            "name": name, "mode": mode, "status": "INFEASIBLE",
            "n_all": n_all, "n_c6f": n_c6f, "n_c6c": n_c6c,
            "mu": min_f, "nnz_y": nnz_y, "m_rows": m_rows,
            "min_c6": min_c6, "max_c6": max_c6, "neg_c6": neg_c6,
        }
    else:
        # Check primal LP feasibility
        A_eq = np.vstack([A_c6f_nz, np.ones((1, n_c6f))])
        b_eq = np.zeros(m_rows + 1)
        b_eq[-1] = 1.0
        r_p = linprog(np.zeros(n_c6f), A_eq=csc_matrix(A_eq), b_eq=b_eq, bounds=(0.0, None), method="highs-ipm")
        print(f"  Primal LP check: success={r_p.success} ({r_p.message})", flush=True)
        if r_p.success and r_p.x is not None:
            px = r_p.x
            supp = int(np.sum(px > 1e-6))
            print(f"  Primal support (>1e-6) = {supp}/{n_c6f}", flush=True)
            # Triangle color stats on primal p*
            M_v = B_v = R_v = 0.0
            for oi, w in enumerate(px):
                if w <= 1e-12:
                    continue
                a6 = adjs_all[np.flatnonzero(c6free_mask)[oi]]
                for u, v, wv in itertools.combinations(range(6), 3):
                    ln = len({a6[u][v], a6[u][wv], a6[v][wv]})
                    if ln == 1: M_v += w * 0.05
                    elif ln == 2: B_v += w * 0.05
                    else: R_v += w * 0.05
            print(f"  Primal p* K3 stats: M={M_v:.5f}, B={B_v:.5f}, R={R_v:.5f}", flush=True)
        return {"name": name, "mode": mode, "status": "PRIMAL_FEASIBLE" if r_p.success else "UNCERTAIN"}


def main():
    t0 = time.time()
    print("[Step 1: Extending Flag6 Pure-LP Engine to Orb14_Fano, Orb13_K6lift, Orb11_6666222]", flush=True)
    orbs = get_15_orbits_and_sols()
    survivors = {}
    for ts, _ in orbs:
        res = solve_343_with_vec(ts)
        if res.success:
            degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
            name = "Orb14_Fano" if len(ts) == 7 else ("Orb11_6666222" if degs == [6, 6, 6, 6, 2, 2, 2] else "Orb13_K6lift")
            survivors[name] = ts

    auts = {}
    for name in ("Orb14_Fano", "Orb13_K6lift", "Orb11_6666222"):
        ts = survivors[name]
        degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
        auts[name] = compute_aut_group(ts)
        print(f"  {name:14s}: |F|={len(ts):2d}, degs={degs}, |Aut(F)|={len(auts[name])}", flush=True)

    summary = []
    # Part A: P_3-restricted Flag6 on all 3 orbits
    for name in ("Orb14_Fano", "Orb13_K6lift", "Orb11_6666222"):
        r = run_flag6_family(name, survivors[name], auts[name], mode="P3", max_orbits=60000, time_cap=120.0)
        summary.append(r)

    # Part B: K_3-restricted Flag6 on Orb13_K6lift and Orb11_6666222
    for name in ("Orb13_K6lift", "Orb11_6666222"):
        r = run_flag6_family(name, survivors[name], auts[name], mode="K3", max_orbits=60000, time_cap=120.0)
        summary.append(r)

    print("\n=== Step 1 Summary ===", flush=True)
    for r in summary:
        print(f"  {r}", flush=True)
    print(f"Total elapsed: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
