r"""
Phase 13 Builder: Complete 6/6 Single-3-Graph Flag6 C_6 (m = 7) Pure-LP Farkas Certificates.

Certifies the remaining THREE single-3-graph regimes (completing all 6/6 alongside
c6_m7_flag6_fano_cert.json):
  1. P3_Orb11_6666222 :   918 K5 orbs, 22,281 Aut(K5)-rows,   459,417 dedup C6-free K6 exts (0 C6-cont)
  2. K3_Orb13_K6lift  :   713 K5 orbs, 18,210 Aut(K5)-rows,   168,542 dedup C6-free + 18,631 C6-cont K6 exts
  3. K3_Orb11_6666222 : 2,110 K5 orbs, 55,096 Aut(K5)-rows, 1,027,691 dedup C6-free + 28,715 C6-cont K6 exts

Algorithm per family:
  1. Reconstruct canonical K5 orbits (adjs5 via tuple_to_adj5) and Aut(K5)-compressed rows
     using (tau.index(p), h[c]) invariance.
  2. Enumerate all Aut(K5)-deduped K6 extensions and build flat (N_ext, 30) int32 index
     table using (gid, x, star_4) grouping + e10-cached canon5.
  3. Run Cached Lazy Away-Step Frank-Wolfe on min 0.5 ||A_orb p||_2^2 with sparse
     active-set updates to locate and sharpen a global Farkas dual with large positive
     margin mu > 0 across ALL C6-free extensions.
  4. Rationalize y_orb to compact integers y_int (D = 25..50), verify strict global
     positivity in exact int64 arithmetic across ALL deduped C6-free extensions, and
     export to:
       research/v1_5/certs/c6_m7_flag6_all3_cert.json
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import math
import sys
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

BUILDERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(BUILDERS_DIR, ".."))
PROBES_DIR = os.path.join(V15_DIR, "probes")
CERTS_DIR = os.path.join(V15_DIR, "certs")
for p in (BUILDERS_DIR, PROBES_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase3_c6_m7_rigorous import get_15_orbits_and_sols, solve_343_with_vec
from probe_flag6_c6_m7_fano import make_canon_fn
from probe_flag6_c6_m7_orb7_orb8 import compute_aut_group, build_tri_table_for_family

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PERMS_C6 = [p for p in itertools.permutations((1, 2, 3, 4, 5)) if p[0] < p[4]]


def tuple_to_adj5(g_t):
    a5 = [[-1] * 5 for _ in range(5)]
    for kk, (u, v) in enumerate(EDGES5):
        a5[u][v] = a5[v][u] = g_t[kk]
    return a5


def has_rainbow_c6_fast(adj):
    a0 = adj[0]
    for p0, p1, p2, p3, p4 in PERMS_C6:
        c0 = a0[p0]
        c1 = adj[p0][p1]
        if c1 == c0:
            continue
        c2 = adj[p1][p2]
        if c2 == c0 or c2 == c1:
            continue
        c3 = adj[p2][p3]
        if c3 == c0 or c3 == c1 or c3 == c2:
            continue
        c4 = adj[p3][p4]
        if c4 == c0 or c4 == c1 or c4 == c2 or c4 == c3:
            continue
        c5 = adj[p4][0]
        if c5 != c0 and c5 != c1 and c5 != c2 and c5 != c3 and c5 != c4:
            return True
    return False


def enumerate_k5_and_rows(triples, aut_group, mode):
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
    for k in (4, 5):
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
                            mask &= tbl[adj[u][w]][cwv] & tbl[adj[u][j]][cwv]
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
        cur = nxt

    canon5 = canon_fns[5]
    orbits5 = sorted(cur.keys())
    adjs5 = [tuple_to_adj5(o) for o in orbits5]
    orb5_idx = {o: i for i, o in enumerate(orbits5)}
    n5 = len(orbits5)

    id_seq5 = [0, 1, 2, 3, 4]
    id_col7 = (0, 1, 2, 3, 4, 5, 6)
    aut5_maps = []
    rid_of = np.zeros((n5, 5, 7), dtype=np.int32)
    n_rows = 0
    for gid, a5 in enumerate(adjs5):
        g_t, maps = canon5(a5, return_maps=True)
        assert g_t == orbits5[gid]
        assert (id_seq5, id_col7) in maps
        aut5_maps.append(maps)
        rep_to_id = {}
        for p in range(5):
            for c in range(7):
                rep = min((tau.index(p), h[c]) for tau, h in maps)
                rid = rep_to_id.get(rep)
                if rid is None:
                    rid = n_rows
                    rep_to_id[rep] = rid
                    n_rows += 1
                rid_of[gid, p, c] = rid
        for p in range(5):
            for c in range(7):
                r0 = int(rid_of[gid, p, c])
                for tau, h in maps:
                    assert int(rid_of[gid, tau.index(p), h[c]]) == r0

    return tbl, orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows, canon5


def enumerate_dedup_extensions_and_build_index(tbl, adjs5, orb5_idx, aut5_maps, canon5, mode):
    """
    Enumerates all Aut(K5)-deduped extensions (gid, star), splits into C6-free and C6-containing,
    and builds exact int32 index arrays ext_c6f (N_f, 30) and ext_c6c (N_c, 30) where each entry
    is flat_id = (gid_x * 5 + p) * 7 + c_star_x(p) in [0, 35*n5).
    """
    t0 = time.time()
    n5 = len(adjs5)
    c6f_by_gid = [[] for _ in range(n5)]
    c6c_by_gid = [[] for _ in range(n5)]
    raw_c6f = 0
    raw_c6c = 0

    for gid, a5 in enumerate(adjs5):
        adj = [row + [-1] for row in a5] + [[-1] * 6]
        maps = aut5_maps[gid]
        if mode == "P3":
            fixed_m = [127] * 5
            for j in range(5):
                mm = 127
                for u in range(5):
                    if u == j:
                        continue
                    for w in range(5):
                        if w == j or w == u:
                            continue
                        mm &= tbl[a5[u][w]][a5[w][j]]
                fixed_m[j] = mm
        seen_stars = set()

        def bt6(j):
            nonlocal raw_c6f, raw_c6c
            if j == 5:
                star = (adj[0][5], adj[1][5], adj[2][5], adj[3][5], adj[4][5])
                if len(maps) == 1:
                    s_can = star
                else:
                    s_can = min(tuple(h[star[tau[p]]] for p in range(5)) for tau, h in maps)
                if s_can not in seen_stars:
                    seen_stars.add(s_can)
                    is_c6 = has_rainbow_c6_fast(adj)
                    if is_c6:
                        c6c_by_gid[gid].append(s_can)
                        raw_c6c += 1
                    else:
                        c6f_by_gid[gid].append(s_can)
                        raw_c6f += 1
                return
            if mode == "K3":
                mask = 127
                for i in range(j):
                    mask &= tbl[a5[i][j]][adj[i][5]]
                    if mask == 0:
                        return
            else:
                mask = fixed_m[j]
                if mask == 0:
                    return
                for w in range(j):
                    cwv = adj[w][5]
                    for u in range(5):
                        if u == j or u == w:
                            continue
                        mask &= tbl[a5[u][w]][cwv] & tbl[a5[u][j]][cwv]
                        if mask == 0:
                            return
            m = mask
            while m:
                lb = m & -m
                c = lb.bit_length() - 1
                m ^= lb
                adj[j][5] = adj[5][j] = c
                bt6(j + 1)
            adj[j][5] = adj[5][j] = -1

        bt6(0)

    t1 = time.time()
    n_c6f = sum(len(lst) for lst in c6f_by_gid)
    n_c6c = sum(len(lst) for lst in c6c_by_gid)
    print(f"  Enumerated dedup exts: C6-free={n_c6f:,d}, C6-cont={n_c6c:,d} ({t1 - t0:.2f}s)", flush=True)

    # Build (N, 30) int32 index arrays using (gid, x, star_4) grouping + e10 cache!
    canon5_cache = {}
    def get_canon5(a5):
        key = 0
        for u, v in EDGES5:
            key = key * 7 + a5[u][v]
        res = canon5_cache.get(key)
        if res is None:
            g_t, maps = canon5(a5, return_maps=True)
            seq0, g0 = maps[0]
            res = (orb5_idx[g_t], tuple(seq0), g0)
            canon5_cache[key] = res
        return res

    def build_idx_array(stars_by_gid, total_n):
        arr = np.empty((total_n, 30), dtype=np.int32)
        if total_n == 0:
            return arr
        # Assign global offsets per gid
        offsets = [0] * n5
        pos = 0
        for gid in range(n5):
            offsets[gid] = pos
            pos += len(stars_by_gid[gid])

        for gid in range(n5):
            stars = stars_by_gid[gid]
            if not stars:
                continue
            off = offsets[gid]
            a5 = adjs5[gid]
            # x = 5: already canonical gid!
            base5 = gid * 35
            for li, st in enumerate(stars):
                row = arr[off + li]
                row[25] = base5 + st[0]
                row[26] = base5 + 7 + st[1]
                row[27] = base5 + 14 + st[2]
                row[28] = base5 + 21 + st[3]
                row[29] = base5 + 28 + st[4]

            # x in 0..4: group by star_4!
            for x in range(5):
                verts4 = [v for v in range(5) if v != x]
                v0, v1, v2, v3 = verts4
                # Prebuild 4x4 sub-adjacency
                sub4 = [[a5[u][w] for w in verts4] for u in verts4]
                x_edges4 = (a5[v0][x], a5[v1][x], a5[v2][x], a5[v3][x])
                buckets = defaultdict(list)
                for li, st in enumerate(stars):
                    s4 = (st[v0], st[v1], st[v2], st[v3])
                    buckets[s4].append((off + li, st[x]))
                col_base = x * 5
                for s4, items in buckets.items():
                    c0, c1, c2, c3 = s4
                    a5_sub = [
                        [-1, sub4[0][1], sub4[0][2], sub4[0][3], c0],
                        [sub4[1][0], -1, sub4[1][2], sub4[1][3], c1],
                        [sub4[2][0], sub4[2][1], -1, sub4[2][3], c2],
                        [sub4[3][0], sub4[3][1], sub4[3][2], -1, c3],
                        [c0, c1, c2, c3, -1],
                    ]
                    gid_x, seq0, g0 = get_canon5(a5_sub)
                    gx35 = gid_x * 35
                    fixed_4 = [0] * 5
                    p5_pos = -1
                    for p in range(5):
                        sp = seq0[p]
                        if sp == 4:
                            p5_pos = p
                        else:
                            fixed_4[p] = gx35 + p * 7 + g0[x_edges4[sp]]
                    p5_base = gx35 + p5_pos * 7
                    f0, f1, f2, f3, f4 = fixed_4
                    for gi_row, sx in items:
                        row = arr[gi_row]
                        row[col_base] = f0
                        row[col_base + 1] = f1
                        row[col_base + 2] = f2
                        row[col_base + 3] = f3
                        row[col_base + 4] = f4
                        row[col_base + p5_pos] = p5_base + g0[sx]
        return arr

    ext_c6f = build_idx_array(c6f_by_gid, n_c6f)
    ext_c6c = build_idx_array(c6c_by_gid, n_c6c)
    print(f"  Built (N, 30) index tables ({len(canon5_cache):,d} unique e10 cached) in {time.time() - t1:.2f}s", flush=True)
    return ext_c6f, ext_c6c


def y_to_W_flat(y_orb, rid_of):
    """Map y_orb (n_rows,) -> W_flat (35*n5,) such that W_flat[ext_idx].sum(axis=1) == (A_orb^T y_orb)."""
    y3 = y_orb[rid_of]  # (n5, 5, 7)
    W3 = (7.0 * y3 - y3.sum(axis=2, keepdims=True)) / 42.0
    return W3.reshape(-1)


def sparse_col_A_orb(ext_row30, rid_of_2d):
    """Exact sparse column (uniq_rows, vals, norm2) of A_orb for one extension row of 30 flat indices."""
    gp = ext_row30 // 7
    ce = ext_row30 - gp * 7
    r_pos = rid_of_2d[gp, ce]
    r_neg = rid_of_2d[gp].reshape(-1)
    idx_all = np.concatenate([r_pos, r_neg])
    val_all = np.empty(240, dtype=np.float64)
    val_all[:30] = 7.0 / 42.0
    val_all[30:] = -1.0 / 42.0
    uniq, inv = np.unique(idx_all, return_inverse=True)
    vals = np.bincount(inv, weights=val_all)
    norm2 = float(np.dot(vals, vals))
    return uniq, vals, norm2


def solve_flag6_regime(label, triples, aut_group, mode, max_outer=180, fw_time_cap=110.0, sharpen_time=10.0):
    t0 = time.time()
    print(f"\n=====================================================================", flush=True)
    print(f"[Building Flag6 Cert: {label} (mode={mode}, |F|={len(triples)}, |Aut|={len(aut_group)})]", flush=True)
    tbl, orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows, canon5 = enumerate_k5_and_rows(triples, aut_group, mode)
    n5 = len(orbits5)
    print(f"  K5 orbits={n5}, Aut(K5)-compressed rows={n_rows} ({time.time() - t0:.2f}s)", flush=True)

    ext_c6f, ext_c6c = enumerate_dedup_extensions_and_build_index(tbl, adjs5, orb5_idx, aut5_maps, canon5, mode)
    n_c6f = ext_c6f.shape[0]
    n_c6c = ext_c6c.shape[0]
    rid_of_2d = rid_of.reshape(n5 * 5, 7)

    # Cached Lazy Away-Step Frank-Wolfe on min 0.5 ||A_orb p||_2^2 + margin sharpening!
    t_fw = time.time()
    sp_cache = {}

    def get_sp(idx):
        res = sp_cache.get(idx)
        if res is None:
            res = sparse_col_A_orb(ext_c6f[idx], rid_of_2d)
            sp_cache[idx] = res
        return res

    u0, v0, _ = get_sp(0)
    active_ids = [0]
    active_pos = {0: 0}
    weights = [1.0]
    r_vec = np.zeros(n_rows, dtype=np.float64)
    r_vec[u0] = v0

    y_best = None
    best_global_ratio = -1e9
    first_hit_time = None
    total_inner = 0
    cache_size = min(n_c6f, 4096)

    for outer in range(max_outer):
        elapsed = time.time() - t_fw
        if elapsed > fw_time_cap:
            break
        if first_hit_time is not None and (time.time() - first_hit_time) >= sharpen_time:
            break

        # Recompute r_vec cleanly every 10 outer rounds to eliminate any fp drift
        if outer > 0 and outer % 10 == 0:
            r_vec.fill(0.0)
            wsum = sum(weights)
            if wsum > 0:
                weights = [w / wsum for w in weights]
            for aid, w in zip(active_ids, weights):
                ua, va, _ = get_sp(aid)
                r_vec[ua] += w * va

        W_flat32 = y_to_W_flat(r_vec, rid_of).astype(np.float32)
        scores32 = W_flat32[ext_c6f].sum(axis=1)
        idx_min32 = int(np.argmin(scores32))
        s_min32 = float(scores32[idx_min32])
        n_viol = int(np.sum(scores32 <= 0.0))

        # Exact float64 global verification whenever near/above 0
        g_min_all = s_min32
        if s_min32 > -5e-4:
            W_flat64 = y_to_W_flat(r_vec, rid_of)
            scores64 = W_flat64[ext_c6f].sum(axis=1)
            idx_min64 = int(np.argmin(scores64))
            g_min_all = float(scores64[idx_min64])
            n_viol = int(np.sum(scores64 <= 0.0))
            scores_for_pool = scores64
        else:
            scores_for_pool = scores32

        r_norm2 = float(np.dot(r_vec, r_vec))
        mx_r = max(1e-12, float(np.max(np.abs(r_vec))))
        ratio_all = g_min_all / mx_r
        if ratio_all > best_global_ratio:
            best_global_ratio = ratio_all
            y_best = r_vec.copy()

        if outer % 5 == 0 or g_min_all > 0:
            print(
                f"    Lazy-FW out={outer:3d} (in={total_inner:5d}): ||r||={math.sqrt(max(0.0, r_norm2)):.6f}, "
                f"g_min={g_min_all:.6e}, ratio={ratio_all:.5e}, viol={n_viol:,d}/{n_c6f:,d}, |S|={len(active_ids)} ({time.time()-t_fw:.1f}s)",
                flush=True,
            )

        if g_min_all > 0:
            if first_hit_time is None:
                first_hit_time = time.time()
            if g_min_all >= 0.55 * r_norm2 or ratio_all >= 0.025:
                break

        # Build working cache of worst extensions
        if cache_size < n_c6f:
            cache_ids = np.argpartition(scores_for_pool, cache_size - 1)[:cache_size]
        else:
            cache_ids = np.arange(n_c6f, dtype=np.int64)
        ext_cache = np.ascontiguousarray(ext_c6f[cache_ids])

        # Inner Away-Step Frank-Wolfe on working cache
        target_frac = 0.08 if first_hit_time is None else 0.85
        for _ in range(300):
            W_flat = y_to_W_flat(r_vec, rid_of)
            c_scores = W_flat[ext_cache].sum(axis=1)
            loc_fw = int(np.argmin(c_scores))
            idx_fw = int(cache_ids[loc_fw])
            u_fw, v_fw, n2_fw = get_sp(idx_fw)
            g_min_c = float(np.dot(r_vec[u_fw], v_fw))
            r_norm2 = float(np.dot(r_vec, r_vec))

            if g_min_c > target_frac * r_norm2:
                break

            act_scores = W_flat[ext_c6f[active_ids]].sum(axis=1)
            pos_aw = int(np.argmax(act_scores))
            idx_aw = active_ids[pos_aw]
            u_aw, v_aw, n2_aw = get_sp(idx_aw)
            s_aw = float(np.dot(r_vec[u_aw], v_aw))

            gap_fw = r_norm2 - g_min_c
            gap_aw = s_aw - r_norm2
            if gap_fw <= 1e-14 and gap_aw <= 1e-14:
                break

            if gap_fw >= gap_aw or len(active_ids) == 1:
                dd = n2_fw - 2.0 * g_min_c + r_norm2
                gamma = min(1.0, max(0.0, gap_fw / dd)) if dd > 1e-18 else 0.0
                if gamma <= 0.0:
                    break
                r_vec *= (1.0 - gamma)
                r_vec[u_fw] += gamma * v_fw
                scale = 1.0 - gamma
                weights = [w * scale for w in weights]
                pos_existing = active_pos.get(idx_fw)
                if pos_existing is not None:
                    weights[pos_existing] += gamma
                else:
                    active_pos[idx_fw] = len(active_ids)
                    active_ids.append(idx_fw)
                    weights.append(gamma)
            else:
                w_aw = weights[pos_aw]
                gamma_max = w_aw / (1.0 - w_aw) if w_aw < 1.0 - 1e-15 else 1.0
                dd = r_norm2 - 2.0 * s_aw + n2_aw
                gamma = min(gamma_max, max(0.0, gap_aw / dd)) if dd > 1e-18 else 0.0
                if gamma <= 0.0:
                    break
                r_vec *= (1.0 + gamma)
                r_vec[u_aw] -= gamma * v_aw
                scale = 1.0 + gamma
                weights = [w * scale for w in weights]
                weights[pos_aw] -= gamma
                if weights[pos_aw] <= 1e-13:
                    # Swap-remove from active set in O(1)
                    last_id = active_ids[-1]
                    last_w = weights[-1]
                    active_ids[pos_aw] = last_id
                    weights[pos_aw] = last_w
                    active_pos[last_id] = pos_aw
                    active_ids.pop()
                    weights.pop()
                    del active_pos[idx_aw]
            total_inner += 1

    assert best_global_ratio > 0, f"Failed to find strictly positive global Farkas dual for {label} (best_global_ratio={best_global_ratio})!"

    # Phase 3: Exact integer rationalization & global int64 check!
    y_norm = y_best / max(1e-12, float(np.max(np.abs(y_best))))
    chosen = None
    for D in (25, 50, 100, 250, 500, 1000, 2500, 5000, 10000, 50000, 100000):
        y_int = np.rint(y_norm * D).astype(np.int64)
        y3_int = y_int[rid_of]  # (n5, 5, 7) int64
        W3_int = 7 * y3_int - y3_int.sum(axis=2, keepdims=True)
        W_flat_int = W3_int.reshape(-1)
        g_int = W_flat_int[ext_c6f].sum(axis=1)
        g_min_int = int(np.min(g_int))
        if g_min_int > 0:
            g_c6c_min = int(np.min(W_flat_int[ext_c6c].sum(axis=1))) if n_c6c > 0 else 0
            # Compute exact Fraction beta_max, c_bad, t_0, delta_0
            f47 = Fraction(4, 7)
            beta_max = None
            c_bad = Fraction(0, 1)
            for gid in range(n5):
                a5 = adjs5[gid]
                b_sum = Fraction(0, 1)
                for p in range(5):
                    for c in range(7):
                        yv = int(y3_int[gid, p, c])
                        if yv != 0:
                            d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                            b_sum += yv * (f47 - d_s5)
                if beta_max is None or b_sum > beta_max:
                    beta_max = b_sum
                min_star_num = sum(int(np.min(W3_int[gid, p])) for p in range(5))
                cand_bad = Fraction(-min_star_num, 7)
                if cand_bad > c_bad:
                    c_bad = cand_bad
            mu_ex = Fraction(g_min_int, 42)
            c_c6 = max(Fraction(0, 1), Fraction(-g_c6c_min, 42)) if n_c6c > 0 else Fraction(0, 1)
            ratio_bn = beta_max / mu_ex
            t0_ex = max(1, (math.floor(ratio_bn + 4) // 7) + 1)
            n0_ex = 7 * t0_ex + 1
            asymp_c6 = mu_ex / (mu_ex + c_c6) if n_c6c > 0 else Fraction(1, 1)
            bad_fac = Fraction(1, 2) if mode == "K3" else Fraction(1, 3)
            blow = 20 if mode == "K3" else 15
            delta0 = mu_ex / (blow * (mu_ex + bad_fac * c_bad))
            nnz = int(np.count_nonzero(y_int))
            print(
                f"  >>> [EXACT PASS] {label}: D={D}, nnz={nnz}/{n_rows}, g_min_int={g_min_int} (mu={float(mu_ex):.4f}), "
                f"beta_max={float(beta_max):.2f}, t_0={t0_ex} (n_0={n0_ex}), C_c6={float(c_c6):.2f}, "
                f"rho_c6={float(asymp_c6):.5f}, delta_0={float(delta0):.6f} ({time.time()-t0:.2f}s) <<<",
                flush=True,
            )
            chosen = {
                "label": label,
                "mode": mode,
                "triples": [list(t) for t in triples],
                "n_k5": n5,
                "n_rows": n_rows,
                "n_exts_c6free": n_c6f,
                "n_exts_c6containing": n_c6c,
                "denom": D,
                "g_min_int": g_min_int,
                "g_c6c_min_int": g_c6c_min,
                "y_orb_int": [int(v) for v in y_int],
            }
            break

    assert chosen is not None, f"Failed to rationalize integer dual for {label}!"
    return chosen


def main():
    t_start = time.time()
    os.makedirs(CERTS_DIR, exist_ok=True)
    orbs = get_15_orbits_and_sols()
    survivors = {}
    for ts, _ in orbs:
        res = solve_343_with_vec(ts)
        if res.success:
            degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
            name = "Orb14_Fano" if len(ts) == 7 else ("Orb11_6666222" if degs == [6, 6, 6, 6, 2, 2, 2] else "Orb13_K6lift")
            survivors[name] = ts

    aut_orb11 = compute_aut_group(survivors["Orb11_6666222"])
    aut_orb13 = compute_aut_group(survivors["Orb13_K6lift"])

    families = [
        solve_flag6_regime("P3_Orb11_6666222", survivors["Orb11_6666222"], aut_orb11, "P3"),
        solve_flag6_regime("K3_Orb13_K6lift", survivors["Orb13_K6lift"], aut_orb13, "K3"),
        solve_flag6_regime("K3_Orb11_6666222", survivors["Orb11_6666222"], aut_orb11, "K3"),
    ]

    data = {
        "description": "Exact Aut(K_5)-compressed integer Farkas dual certificates for all 3 remaining single-3-graph Flag6 C_6 (m = 7) regimes (completing 6/6 with c6_m7_flag6_fano_cert.json).",
        "families": families,
    }
    out_path = os.path.join(CERTS_DIR, "c6_m7_flag6_all3_cert.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(data, f, separators=(",", ":"))
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"\nExported {out_path} ({sz_kb:.1f} KB) in {time.time() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
