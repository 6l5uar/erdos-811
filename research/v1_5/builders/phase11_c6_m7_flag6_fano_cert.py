r"""
Phase 11 Builder: Exact Rational/Integer Farkas Dual Certificates for 6-Vertex Flag6 C_6 (m = 7).

Builds and exports integer dual certificates to research/v1_5/certs/c6_m7_flag6_fano_cert.json:
  1. Main Theorem (Orb14_Fano, K3-restricted, 5,935 K6 orbits: 5,895 C6-free, 40 C6-containing):
     - y_stability : maximizes exact non-Fano defect tolerance delta_0
     - y_threshold : minimizes exact finite threshold n_0 = 7*t_0 + 1
  2. P3-Restricted Companion Theorems (0 C6-containing orbits):
     - P3_Orb14_Fano   (4,300 orbits)
     - P3_Orb13_K6lift (4,455 orbits)
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack as sp_hstack, vstack as sp_vstack

BUILDERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(BUILDERS_DIR, ".."))
PROBES_DIR = os.path.join(V15_DIR, "probes")
CERTS_DIR = os.path.join(V15_DIR, "certs")
for p in (BUILDERS_DIR, PROBES_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase3_c6_m7_rigorous import get_15_orbits_and_sols, solve_343_with_vec
from probe_flag6_c6_m7_fano import build_gl32, build_fano_tri_table, has_rainbow_c6, make_canon_fn
from probe_flag6_c6_m7_orb7_orb8 import compute_aut_group, build_tri_table_for_family


def enumerate_family_k5_k6(triples, aut_group, mode):
    tbl = build_tri_table_for_family(triples)
    canon3 = make_canon_fn(3, aut_group)
    orbs3 = {}
    if mode == "P3":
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

    cur = orbs3
    canon_fns = {3: canon3}
    orbs5 = None
    for k in (4, 5, 6):
        ck = make_canon_fn(k, aut_group)
        canon_fns[k] = ck
        nxt = {}
        for base_adj in cur.values():
            adj = [row + [-1] for row in base_adj] + [[-1] * k]

            def bt(j):
                if j == k - 1:
                    ct = ck(adj)
                    if ct not in nxt:
                        nxt[ct] = [row[:] for row in adj]
                    return
                mask = 127
                if mode == "K3":
                    for i in range(j):
                        mask &= tbl[adj[i][j]][adj[i][k - 1]]
                        if mask == 0:
                            return
                else:
                    for u in range(k - 1):
                        if u == j:
                            continue
                        for w in range(k - 1):
                            if w == j or w == u:
                                continue
                            mask &= tbl[adj[u][w]][adj[w][j]]
                            if mask == 0:
                                return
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
                adj[j][k - 1] = adj[k - 1][j] = -1

            bt(0)
        if k == 5:
            orbs5 = nxt
        cur = nxt

    EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]

    def tuple_to_adj5(g_t):
        a5 = [[-1] * 5 for _ in range(5)]
        for kk, (u, v) in enumerate(EDGES5):
            a5[u][v] = a5[v][u] = g_t[kk]
        return a5

    orbits6 = sorted(cur.keys())
    adjs6 = [cur[o] for o in orbits6]
    orbits5 = sorted(orbs5.keys())
    adjs5 = [tuple_to_adj5(o) for o in orbits5]
    return orbits5, adjs5, orbits6, adjs6, canon_fns[5], canon_fns[6]


def build_matrices(orbits5, adjs5, orbits6, adjs6, canon5):
    orb5_idx = {o: i for i, o in enumerate(orbits5)}
    n5 = len(orbits5)
    n6 = len(orbits6)
    c6free_mask = np.array([not has_rainbow_c6(a6) for a6 in adjs6], dtype=bool)

    # All (gid, pos5, c_tgt) canonical rows ordered deterministically
    rids = [(gid, pos5, c_tgt) for gid in range(n5) for pos5 in range(5) for c_tgt in range(7)]
    rid_to_row = {rid: ri for ri, rid in enumerate(rids)}
    n_rows = len(rids)

    # Precompute beta coefficients: 4/7 - deg_gamma(pos5, c_tgt)
    beta_mat = np.zeros((n5, n_rows), dtype=np.float64)
    for gid, a5 in enumerate(adjs5):
        for pos5 in range(5):
            for c_tgt in range(7):
                d_s5 = sum(1 for w in range(5) if w != pos5 and a5[pos5][w] == c_tgt)
                ri = rid_to_row[(gid, pos5, c_tgt)]
                beta_mat[gid, ri] = (4.0 / 7.0) - float(d_s5)

    # Precompute aut_maps on canonical K5s + W_canon linear maps
    id_seq5 = [0, 1, 2, 3, 4]
    id_col7 = (0, 1, 2, 3, 4, 5, 6)
    aut5_maps = []
    for gid, a5 in enumerate(adjs5):
        g_t, maps = canon5(a5, return_maps=True)
        assert g_t == orbits5[gid]
        assert (id_seq5, id_col7) in maps
        aut5_maps.append(maps)

    A_all = np.zeros((n_rows, n6), dtype=np.float64)
    for oi, a6 in enumerate(adjs6):
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = orb5_idx[g_t]
            wt_m = 1.0 / (6.0 * len(maps))
            for seq, g in maps:
                for pos5 in range(5):
                    col_edge = g[a6[verts5[seq[pos5]]][x]]
                    for c_tgt in range(7):
                        ri = rid_to_row[(gid, pos5, c_tgt)]
                        val = (6.0 / 7.0 if col_edge == c_tgt else -1.0 / 7.0) * wt_m
                        A_all[ri, oi] += val

    return rids, beta_mat, aut5_maps, A_all, c6free_mask


def round_and_eval(y_float, rids, orbits5, adjs5, aut5_maps, beta_mat, A_all, c6free_mask, target_denoms=(1000, 10000, 100000)):
    """Round y_float to smallest denominator D keeping strict positivity on all C6-free orbits."""
    A_c6f = A_all[:, c6free_mask]
    A_c6c = A_all[:, ~c6free_mask]

    best_pack = None
    for D in target_denoms:
        y_int = np.rint(y_float * D).astype(np.int64)
        vals_f = A_c6f.T @ y_int.astype(np.float64)
        min_f = float(np.min(vals_f))
        if min_f > 1e-6:
            # Verify exact with Fraction on W_canon and A^T y!
            y_frac = [Fraction(int(v), 1) for v in y_int]
            # Fast check via A_all rounded? Note A_all entries have denom dividing 6 * |maps| * 7
            # We do exact Fraction verification using exact precomputed integer counts in verifier;
            # here check float margin + exact beta_max & W_canon!
            n5 = len(orbits5)
            beta_max = Fraction(-10**18, 1)
            c_bad = Fraction(0, 1)
            f47 = Fraction(4, 7)
            f17 = Fraction(1, 7)
            for gid in range(n5):
                base = gid * 35
                # exact beta(gid)
                b_val = Fraction(0, 1)
                a5 = adjs5[gid]
                for pos5 in range(5):
                    for c_tgt in range(7):
                        d_s5 = sum(1 for w in range(5) if w != pos5 and a5[pos5][w] == c_tgt)
                        b_val += y_frac[base + pos5 * 7 + c_tgt] * (f47 - d_s5)
                if b_val > beta_max:
                    beta_max = b_val
                # exact W_canon[gid][p][c]
                maps = aut5_maps[gid]
                n_maps = len(maps)
                row_sums = [sum(y_frac[base + pos5 * 7 + c] for c in range(7)) * f17 for pos5 in range(5)]
                min_star = Fraction(0, 1)
                for p in range(5):
                    # W[p][c]
                    best_c = None
                    for c in range(7):
                        tot = Fraction(0, 1)
                        for tau, h in maps:
                            pos5 = tau.index(p)
                            tot += y_frac[base + pos5 * 7 + h[c]] - row_sums[pos5]
                        w_pc = tot / n_maps
                        if best_c is None or w_pc < best_c:
                            best_c = w_pc
                    min_star += best_c
                if -min_star > c_bad:
                    c_bad = -min_star

            entries = []
            for ri, iv in enumerate(y_int):
                if iv != 0:
                    gid, pos5, c_tgt = rids[ri]
                    entries.append([list(orbits5[gid]), pos5, c_tgt, int(iv)])

            min_c6c = float(np.min(A_c6c.T @ y_int.astype(np.float64))) if A_c6c.shape[1] > 0 else 0.0
            c_c6 = max(0.0, -min_c6c)
            mu_approx = min_f
            c_bad_f = float(c_bad)
            b_max_f = float(beta_max)
            n0_approx = 5 + b_max_f / mu_approx
            delta0_approx = mu_approx / (20.0 * (mu_approx + 0.5 * c_bad_f))
            asymp_c6 = mu_approx / (mu_approx + c_c6) if A_c6c.shape[1] > 0 else 1.0
            print(
                f"    D={D}: nnz={len(entries)}/{len(rids)}, mu~={mu_approx:.2f}, beta_max={b_max_f:.2f}, "
                f"n_0~={n0_approx:.1f}, C_c6~={c_c6:.2f}, C_bad={c_bad_f:.2f}, delta_0~={delta0_approx:.5f}, rho_c6~={asymp_c6:.5f}",
                flush=True,
            )
            best_pack = {
                "denom": D,
                "nnz": len(entries),
                "approx_mu": mu_approx,
                "approx_n0": n0_approx,
                "approx_delta0": delta0_approx,
                "approx_rho_c6": asymp_c6,
                "entries": entries,
            }
            break
    assert best_pack is not None, "Failed to find strictly positive integer rounding!"
    return best_pack


def solve_and_export_family(label, triples, aut_group, mode, include_threshold_lp=True):
    t0 = time.time()
    print(f"\n[Building Certificate: {label} (mode={mode})]", flush=True)
    orbits5, adjs5, orbits6, adjs6, canon5, _ = enumerate_family_k5_k6(triples, aut_group, mode)
    rids, beta_mat, aut5_maps, A_all, c6free_mask = build_matrices(orbits5, adjs5, orbits6, adjs6, canon5)

    A_c6f = A_all[:, c6free_mask]
    n_rows, n_c6f = A_c6f.shape
    n5 = len(orbits5)
    print(f"  K5={n5}, K6_all={len(orbits6)}, K6_c6free={n_c6f}, rows={n_rows} ({time.time()-t0:.2f}s)", flush=True)

    # LP1: Max-gap / stability: max mu s.t. A_c6f^T y >= mu * 1, ||y||_inf <= 1
    A_lp1 = sp_hstack([csc_matrix(-A_c6f.T), csc_matrix(np.ones((n_c6f, 1)))], format="csc")
    c_lp1 = np.zeros(n_rows + 1)
    c_lp1[-1] = -1.0
    bnds_lp1 = [(-1.0, 1.0)] * n_rows + [(None, None)]
    r1 = linprog(c_lp1, A_ub=A_lp1, b_ub=np.zeros(n_c6f), bounds=bnds_lp1, method="highs-ipm")
    assert r1.success and -r1.fun > 1e-6, f"LP1 failed for {label}: {r1.message}"
    y_lp1 = r1.x[:n_rows]
    print(f"  LP1 (max mu): mu={-r1.fun:.6f}", flush=True)
    certs = {"y_stability": round_and_eval(y_lp1, rids, orbits5, adjs5, aut5_maps, beta_mat, A_all, c6free_mask)}

    if include_threshold_lp:
        # LP2: Min B_cap s.t. A_c6f^T y >= 1, beta_mat @ y <= B_cap, ||y||_inf <= 100
        # Vars: [y (n_rows), B_cap (1)]
        row1 = sp_hstack([csc_matrix(-A_c6f.T), csc_matrix((n_c6f, 1))], format="csc")
        row2 = sp_hstack([csc_matrix(beta_mat), csc_matrix(-np.ones((n5, 1)))], format="csc")
        A_lp2 = sp_vstack([row1, row2], format="csc")
        b_lp2 = np.concatenate([-np.ones(n_c6f), np.zeros(n5)])
        c_lp2 = np.zeros(n_rows + 1)
        c_lp2[-1] = 1.0
        bnds_lp2 = [(-100.0, 100.0)] * n_rows + [(None, None)]
        r2 = linprog(c_lp2, A_ub=A_lp2, b_ub=b_lp2, bounds=bnds_lp2, method="highs-ipm")
        if r2.success:
            print(f"  LP2 (min B_cap with mu>=1): B_cap={r2.fun:.6f}", flush=True)
            y_lp2 = r2.x[:n_rows]
            certs["y_threshold"] = round_and_eval(y_lp2, rids, orbits5, adjs5, aut5_maps, beta_mat, A_all, c6free_mask, target_denoms=(100, 1000, 10000))
        else:
            print(f"  LP2 failed ({r2.message}); skipping y_threshold.", flush=True)

    return {
        "label": label,
        "mode": mode,
        "triples": [list(t) for t in triples],
        "n_k5": n5,
        "n_k6_all": len(orbits6),
        "n_k6_c6free": int(n_c6f),
        "n_k6_c6containing": int(len(orbits6) - n_c6f),
        "certificates": certs,
    }


def main():
    t0 = time.time()
    os.makedirs(CERTS_DIR, exist_ok=True)
    orbs = get_15_orbits_and_sols()
    survivors = {}
    for ts, _ in orbs:
        res = solve_343_with_vec(ts)
        if res.success:
            degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
            name = "Orb14_Fano" if len(ts) == 7 else ("Orb11_6666222" if degs == [6, 6, 6, 6, 2, 2, 2] else "Orb13_K6lift")
            survivors[name] = ts

    aut_fano = build_gl32()
    aut_k6lift = compute_aut_group(survivors["Orb13_K6lift"])

    data = {
        "description": "Exact integer Farkas dual certificates for 6-vertex Flag6 C_6 (m = 7) restricted families.",
        "families": [
            solve_and_export_family("K3_Orb14_Fano", survivors["Orb14_Fano"], aut_fano, "K3", include_threshold_lp=True),
            solve_and_export_family("P3_Orb14_Fano", survivors["Orb14_Fano"], aut_fano, "P3", include_threshold_lp=True),
            solve_and_export_family("P3_Orb13_K6lift", survivors["Orb13_K6lift"], aut_k6lift, "P3", include_threshold_lp=True),
        ],
    }

    out_path = os.path.join(CERTS_DIR, "c6_m7_flag6_fano_cert.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(data, f, separators=(",", ":"))
    sz_mb = os.path.getsize(out_path) / (1024 * 1024)
    print(f"\nExported {out_path} ({sz_mb:.2f} MB) in {time.time()-t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
