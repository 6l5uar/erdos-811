r"""
Phase 14 Builder: Unconditional Unrestricted Flag6 Pure-LP Certificate for C_6 (m = 7).

Proves UNCONDITIONALLY (with ZERO 3-graph or structural assumptions!) that every
balanced 7-coloring of K_{7t+1} with t >= 19 (n >= 134) contains a rainbow C_6
(with asymptotic rainbow-C_6 6-subset density >= 26/2813 ~= 0.9243%), and as
immediate arithmetic corollaries forces rainbow C_6 + pendant and C_6 + K_2
(settling 168/177 of the e(G) = 7 census, leaving only 9 open graphs).

Algorithm:
  1. Deterministically enumerate all 1,281 unrestricted K_5 orbits mod S_5 x S_7
     and all 30,408 Aut(K_5)-compressed rows using (tau.index(p), h[c]) invariance
     (treating all unused colors >= u_cols as equivalent under S_{7-u_cols}).
  2. Enumerate all 3,198,993 Aut(K_5)-deduped (4,133,046 unused-color-broken)
     C_6-free K_6 extensions via exact Hamiltonian-4-path pair-forbidding bitmask
     pruning and build the flat (3198993, 30) uint16 index table.
  3. Either load & strictly verify a cached integer dual (--from-cache <npy>) OR
     run Cached Lazy Away-Step Frank-Wolfe on min 0.5 ||A_orb p||_2^2 from scratch
     and rationalize to compact integers y_int (D = 50, range [-38, 50], nnz = 25,923).
  4. Audit g_min_int = +52 (0 violators across all 3,198,993 extensions), exact
     mu = 26/21, beta_max = 1110/7, c_bad = 929/7, sharp t_0 = 19 (n_0 = 134), and
     export to:
       research/v1_5/certs/c6_m7_unconditional_cert.json
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import argparse
import itertools
import json
import math
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np

BUILDERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(BUILDERS_DIR, ".."))
CERTS_DIR = os.path.join(V15_DIR, "certs")

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PERMS5 = list(itertools.permutations(range(5)))
MID3 = {
    (u, v): list(itertools.permutations([w for w in range(5) if w != u and w != v]))
    for u in range(5)
    for v in range(u + 1, 5)
}


def tuple_to_adj5(g_t):
    a5 = [[-1] * 5 for _ in range(5)]
    for kk, (u, v) in enumerate(EDGES5):
        a5[u][v] = a5[v][u] = g_t[kk]
    return a5


def canon_k_unres(adj, k):
    edges_k = [(i, j) for i in range(k) for j in range(i + 1, k)]
    best = None
    for perm in itertools.permutations(range(k)):
        mp = [-1] * 7
        nxt = 0
        cur = []
        for a, b in edges_k:
            c = adj[perm[a]][perm[b]]
            mc = mp[c]
            if mc == -1:
                mc = nxt
                mp[c] = nxt
                nxt += 1
            cur.append(mc)
        tp = tuple(cur)
        if best is None or tp < best:
            best = tp
    return best


def canon5_full(a5):
    best = None
    maps = []
    for perm in PERMS5:
        mp = [-1] * 7
        nxt = 0
        cur = []
        for a, b in EDGES5:
            c = a5[perm[a]][perm[b]]
            mc = mp[c]
            if mc == -1:
                mc = nxt
                mp[c] = nxt
                nxt += 1
            cur.append(mc)
        tp = tuple(cur)
        if best is None or tp < best:
            best = tp
            maps = [(perm, tuple(mp), nxt)]
        elif tp == best:
            maps.append((perm, tuple(mp), nxt))
    return best, maps


def enumerate_unrestricted_k5_and_rows():
    orbs3 = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                orbs3.setdefault(canon_k_unres(adj, 3), adj)
    cur = orbs3
    for k in (4, 5):
        nxt = {}
        for base in cur.values():
            used = max(max(row) for row in base) + 1
            adj = [row + [-1] for row in base] + [[-1] * k]

            def bt(j, umax):
                if j == k - 1:
                    ct = canon_k_unres(adj, k)
                    if ct not in nxt:
                        nxt[ct] = [row[:] for row in adj]
                    return
                for c in range(min(7, umax + 1)):
                    adj[j][k - 1] = adj[k - 1][j] = c
                    bt(j + 1, max(umax, c + 1))
                adj[j][k - 1] = adj[k - 1][j] = -1

            bt(0, used)
        cur = nxt

    orbits5 = sorted(cur.keys())
    adjs5 = [tuple_to_adj5(o) for o in orbits5]
    orb5_idx = {o: i for i, o in enumerate(orbits5)}
    n5 = len(orbits5)
    assert n5 == 1281

    aut5_maps = []
    rid_of = np.zeros((n5, 5, 7), dtype=np.int32)
    n_rows = 0
    for gid, a5 in enumerate(adjs5):
        gt, maps = canon5_full(a5)
        assert gt == orbits5[gid]
        aut5_maps.append(maps)
        u_cols = maps[0][2]
        rep_to_id = {}
        for p in range(5):
            for c in range(7):
                if c < u_cols:
                    rep = min((tau.index(p), mp[c]) for tau, mp, _ in maps)
                else:
                    rep = min((tau.index(p), u_cols) for tau, _, _ in maps)
                rid = rep_to_id.get(rep)
                if rid is None:
                    rid = n_rows
                    rep_to_id[rep] = rid
                    n_rows += 1
                rid_of[gid, p, c] = rid
        for p in range(5):
            for c in range(7):
                r0 = int(rid_of[gid, p, c])
                for tau, mp, _ in maps:
                    hc = mp[c] if c < u_cols else u_cols
                    assert int(rid_of[gid, tau.index(p), hc]) == r0

    assert n_rows == 30408
    return orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows


def build_pair_forb(a5):
    forb = [[[0] * 7 for _ in range(5)] for _ in range(5)]
    for u in range(5):
        for v in range(u + 1, 5):
            f_uv = forb[u][v]
            for w1, w2, w3 in MID3[(u, v)]:
                c0 = a5[u][w1]
                c1 = a5[w1][w2]
                if c1 == c0:
                    continue
                c2 = a5[w2][w3]
                if c2 == c0 or c2 == c1:
                    continue
                c3 = a5[w3][v]
                if c3 == c0 or c3 == c1 or c3 == c2:
                    continue
                avail = 127 ^ ((1 << c0) | (1 << c1) | (1 << c2) | (1 << c3))
                m = avail
                while m:
                    lb = m & -m
                    cu = lb.bit_length() - 1
                    m ^= lb
                    f_uv[cu] |= avail ^ lb
    return forb


def enumerate_c6free_exts_and_build_index(adjs5, orb5_idx, aut5_maps):
    t0 = time.time()
    n5 = len(adjs5)
    exts_by_gid = [[] for _ in range(n5)]
    total_ub = 0

    for gid, a5 in enumerate(adjs5):
        forb = build_pair_forb(a5)
        maps = aut5_maps[gid]
        u_cols = maps[0][2]
        f01, f02, f03, f04 = forb[0][1], forb[0][2], forb[0][3], forb[0][4]
        f12, f13, f14 = forb[1][2], forb[1][3], forb[1][4]
        f23, f24 = forb[2][3], forb[2][4]
        f34 = forb[3][4]
        single_aut = (len(maps) == 1)
        seen = None if single_aut else set()
        gid_exts = exts_by_gid[gid]
        lim0 = min(7, u_cols + 1)
        for c0 in range(lim0):
            u1 = u_cols + 1 if c0 == u_cols else u_cols
            lim1_mask = (1 << min(7, u1 + 1)) - 1
            m1 = (127 ^ f01[c0]) & lim1_mask
            f02_0, f03_0, f04_0 = f02[c0], f03[c0], f04[c0]
            t1m = m1
            while t1m:
                lb1 = t1m & -t1m
                c1 = lb1.bit_length() - 1
                t1m ^= lb1
                u2 = u1 + 1 if c1 == u1 else u1
                lim2_mask = (1 << min(7, u2 + 1)) - 1
                m2 = (127 ^ (f02_0 | f12[c1])) & lim2_mask
                f13_1, f14_1 = f03_0 | f13[c1], f04_0 | f14[c1]
                t2m = m2
                while t2m:
                    lb2 = t2m & -t2m
                    c2 = lb2.bit_length() - 1
                    t2m ^= lb2
                    u3 = u2 + 1 if c2 == u2 else u2
                    lim3_mask = (1 << min(7, u3 + 1)) - 1
                    m3 = (127 ^ (f13_1 | f23[c2])) & lim3_mask
                    f24_2 = f14_1 | f24[c2]
                    t3m = m3
                    while t3m:
                        lb3 = t3m & -t3m
                        c3 = lb3.bit_length() - 1
                        t3m ^= lb3
                        u4 = u3 + 1 if c3 == u3 else u3
                        lim4_mask = (1 << min(7, u4 + 1)) - 1
                        m4 = (127 ^ (f24_2 | f34[c3])) & lim4_mask
                        t4m = m4
                        while t4m:
                            lb4 = t4m & -t4m
                            c4 = lb4.bit_length() - 1
                            t4m ^= lb4
                            total_ub += 1
                            st = (c0, c1, c2, c3, c4)
                            if single_aut:
                                gid_exts.append(st)
                            else:
                                best_s = st
                                for tau, mp, _ in maps:
                                    nxt_u = u_cols
                                    umap = [-1, -1, -1, -1, -1, -1, -1]
                                    s0 = st[tau[0]]
                                    if s0 < u_cols:
                                        r0 = mp[s0]
                                    else:
                                        r0 = nxt_u
                                        umap[s0] = nxt_u
                                        nxt_u += 1
                                    if r0 > best_s[0]:
                                        continue
                                    s1 = st[tau[1]]
                                    if s1 < u_cols:
                                        r1 = mp[s1]
                                    else:
                                        r1 = umap[s1]
                                        if r1 == -1:
                                            r1 = nxt_u
                                            umap[s1] = nxt_u
                                            nxt_u += 1
                                    if r0 == best_s[0] and r1 > best_s[1]:
                                        continue
                                    s2 = st[tau[2]]
                                    if s2 < u_cols:
                                        r2 = mp[s2]
                                    else:
                                        r2 = umap[s2]
                                        if r2 == -1:
                                            r2 = nxt_u
                                            umap[s2] = nxt_u
                                            nxt_u += 1
                                    s3 = st[tau[3]]
                                    if s3 < u_cols:
                                        r3 = mp[s3]
                                    else:
                                        r3 = umap[s3]
                                        if r3 == -1:
                                            r3 = nxt_u
                                            umap[s3] = nxt_u
                                            nxt_u += 1
                                    s4 = st[tau[4]]
                                    if s4 < u_cols:
                                        r4 = mp[s4]
                                    else:
                                        r4 = umap[s4]
                                        if r4 == -1:
                                            r4 = nxt_u
                                            umap[s4] = nxt_u
                                            nxt_u += 1
                                    cand = (r0, r1, r2, r3, r4)
                                    if cand < best_s:
                                        best_s = cand
                                if best_s not in seen:
                                    seen.add(best_s)
                                    gid_exts.append(best_s)

    total_dedup = sum(len(lst) for lst in exts_by_gid)
    assert total_ub == 4133046, f"Unexpected ub count: {total_ub}"
    assert total_dedup == 3198993, f"Unexpected dedup count: {total_dedup}"
    t1 = time.time()
    print(f"  Enumerated C_6-free exts: ub={total_ub:,d}, dedup={total_dedup:,d} ({t1 - t0:.2f}s)", flush=True)

    arr = np.empty((total_dedup, 30), dtype=np.uint16)
    offsets = [0] * n5
    pos = 0
    for gid in range(n5):
        offsets[gid] = pos
        pos += len(exts_by_gid[gid])

    canon5_cache = {}
    for gid in range(n5):
        stars = exts_by_gid[gid]
        if not stars:
            continue
        off = offsets[gid]
        a5 = adjs5[gid]
        base5 = gid * 35
        for li, st in enumerate(stars):
            row = arr[off + li]
            row[25] = base5 + st[0]
            row[26] = base5 + 7 + st[1]
            row[27] = base5 + 14 + st[2]
            row[28] = base5 + 21 + st[3]
            row[29] = base5 + 28 + st[4]

        for x in range(5):
            verts4 = [v for v in range(5) if v != x]
            v0, v1, v2, v3 = verts4
            e01, e02, e03 = a5[v0][v1], a5[v0][v2], a5[v0][v3]
            e12, e13, e23 = a5[v1][v2], a5[v1][v3], a5[v2][v3]
            x_e = (a5[v0][x], a5[v1][x], a5[v2][x], a5[v3][x])
            buckets = defaultdict(list)
            for li, st in enumerate(stars):
                buckets[(st[v0], st[v1], st[v2], st[v3])].append((off + li, st[x]))
            mp0 = [-1] * 7
            nxt0 = 0
            fe = []
            for c in (e01, e02, e03, e12, e13, e23):
                mc = mp0[c]
                if mc == -1:
                    mc = nxt0
                    mp0[c] = nxt0
                    nxt0 += 1
                fe.append(mc)
            fe01, fe02, fe03, fe12, fe13, fe23 = fe
            col_base = x * 5
            for (c0, c1, c2, c3), items in buckets.items():
                mp = mp0[:]
                nxt = nxt0
                r04 = mp[c0]
                if r04 == -1:
                    r04 = nxt
                    mp[c0] = nxt
                    nxt += 1
                r14 = mp[c1]
                if r14 == -1:
                    r14 = nxt
                    mp[c1] = nxt
                    nxt += 1
                r24 = mp[c2]
                if r24 == -1:
                    r24 = nxt
                    mp[c2] = nxt
                    nxt += 1
                r34 = mp[c3]
                if r34 == -1:
                    r34 = nxt
                    mp[c3] = nxt
                    nxt += 1
                key = (((((((((fe01 * 7 + fe02) * 7 + fe03) * 7 + r04) * 7 + fe12) * 7 + fe13) * 7 + r14) * 7 + fe23) * 7 + r24) * 7 + r34)
                res = canon5_cache.get(key)
                if res is None:
                    a5_rel = [
                        [-1, fe01, fe02, fe03, r04],
                        [fe01, -1, fe12, fe13, r14],
                        [fe02, fe12, -1, fe23, r24],
                        [fe03, fe13, fe23, -1, r34],
                        [r04, r14, r24, r34, -1],
                    ]
                    gt_r, maps_r = canon5_full(a5_rel)
                    seq0_r, mp_r, uc_r = maps_r[0]
                    gx_r = orb5_idx[gt_r]
                    p5_pos_r = seq0_r.index(4)
                    res = (gx_r, seq0_r, mp_r, uc_r, p5_pos_r)
                    canon5_cache[key] = res
                gx_r, seq0_r, mp_r, uc_r, p5_pos_r = res
                gx35 = gx_r * 35
                fixed_4 = [0] * 5
                for p in range(5):
                    sp = seq0_r[p]
                    if sp != 4:
                        mc = mp[x_e[sp]]
                        cc = mp_r[mc] if mc != -1 else uc_r
                        fixed_4[p] = gx35 + p * 7 + cc
                p5_base = gx35 + p5_pos_r * 7
                p5_tbl = [p5_base + (mp_r[mp[c]] if mp[c] != -1 else uc_r) for c in range(7)]
                f0, f1, f2, f3, f4 = fixed_4
                for gi_row, sx in items:
                    row = arr[gi_row]
                    row[col_base] = f0
                    row[col_base + 1] = f1
                    row[col_base + 2] = f2
                    row[col_base + 3] = f3
                    row[col_base + 4] = f4
                    row[col_base + p5_pos_r] = p5_tbl[sx]

    print(f"  Built (3198993, 30) uint16 index table ({len(canon5_cache):,d} keys cached) in {time.time() - t1:.2f}s", flush=True)
    return arr, total_ub, total_dedup


def y_to_W_flat(y_orb, rid_of):
    y3 = y_orb[rid_of]
    W3 = (7.0 * y3 - y3.sum(axis=2, keepdims=True)) / 42.0
    return W3.reshape(-1)


def sparse_col_A_orb(ext_row30, rid_of_2d):
    ext32 = ext_row30.astype(np.int32)
    gp = ext32 // 7
    ce = ext32 - gp * 7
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


def solve_lazy_fw_from_scratch(ext_c6f, rid_of, n_rows, max_outer=400, fw_time_cap=115.0):
    t_fw = time.time()
    n5 = rid_of.shape[0]
    n_c6f = ext_c6f.shape[0]
    rid_of_2d = rid_of.reshape(n5 * 5, 7)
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
    best_ratio = -1e9
    first_hit = None
    cache_size = 8192

    for outer in range(max_outer):
        if time.time() - t_fw > fw_time_cap:
            break
        if first_hit is not None and (time.time() - first_hit) >= 15.0:
            break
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
        s_min32 = float(scores32.min())
        if s_min32 > -5e-4:
            W_flat64 = y_to_W_flat(r_vec, rid_of)
            scores = W_flat64[ext_c6f].sum(axis=1)
        else:
            scores = scores32
        g_min_all = float(scores.min())
        mx_r = max(1e-12, float(np.max(np.abs(r_vec))))
        ratio = g_min_all / mx_r
        if ratio > best_ratio:
            best_ratio = ratio
            y_best = r_vec.copy()
        if g_min_all > 0 and first_hit is None:
            first_hit = time.time()
            print(f"  [FW HIT] outer={outer}: g_min={g_min_all:.6e}, ratio={ratio:.5e} ({time.time()-t_fw:.1f}s)", flush=True)

        cache_ids = np.argpartition(scores, cache_size - 1)[:cache_size]
        ext_cache = np.ascontiguousarray(ext_c6f[cache_ids])
        target_frac = 0.08 if first_hit is None else 0.85
        for _ in range(300):
            W_flat = y_to_W_flat(r_vec, rid_of)
            loc_fw = int(np.argmin(W_flat[ext_cache].sum(axis=1)))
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
                pos_ex = active_pos.get(idx_fw)
                if pos_ex is not None:
                    weights[pos_ex] += gamma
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
                    last_id = active_ids[-1]
                    last_w = weights[-1]
                    active_ids[pos_aw] = last_id
                    weights[pos_aw] = last_w
                    active_pos[last_id] = pos_aw
                    active_ids.pop()
                    weights.pop()
                    del active_pos[idx_aw]

    assert best_ratio > 0, f"FW did not converge to positive margin within cap (best_ratio={best_ratio})"
    y_norm = y_best / float(np.max(np.abs(y_best)))
    for D in (50, 100, 250, 500, 1000, 5000):
        y_int = np.rint(y_norm * D).astype(np.int64)
        y3 = y_int[rid_of]
        W3 = 7 * y3 - y3.sum(axis=2, keepdims=True)
        g_min = int(W3.reshape(-1)[ext_c6f].sum(axis=1).min())
        if g_min > 0:
            return y_int, D
    raise RuntimeError("Failed to rationalize integer dual!")


def main():
    parser = argparse.ArgumentParser(description="Build unconditional Flag6 C_6 (m=7) exact integer certificate.")
    parser.add_argument("--from-cache", type=str, default=None, help="Path to cached int64 y_int .npy array to audit & export")
    args = parser.parse_args()

    t_start = time.time()
    os.makedirs(CERTS_DIR, exist_ok=True)
    print("[Phase 14: Building Unconditional Flag6 C_6 (m = 7) Pure-LP Certificate]", flush=True)

    orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows = enumerate_unrestricted_k5_and_rows()
    print(f"  Unrestricted K_5 orbits = {len(orbits5)}, Aut(K_5)-compressed rows = {n_rows} ({time.time()-t_start:.2f}s)", flush=True)

    ext_c6f, total_ub, total_dedup = enumerate_c6free_exts_and_build_index(adjs5, orb5_idx, aut5_maps)

    if args.from_cache:
        y_int = np.load(args.from_cache).astype(np.int64)
        assert y_int.shape == (n_rows,), f"Shape mismatch: {y_int.shape} vs ({n_rows},)"
        D = int(np.max(np.abs(y_int)))
    else:
        y_int, D = solve_lazy_fw_from_scratch(ext_c6f, rid_of, n_rows)

    # Exact int64 audit on freshly constructed rid_of & ext_c6f!
    y3 = y_int[rid_of]
    W3 = 7 * y3 - y3.sum(axis=2, keepdims=True)
    g_vals = W3.reshape(-1)[ext_c6f].sum(axis=1)
    g_min_int = int(g_vals.min())
    n_viol = int((g_vals <= 0).sum())
    assert n_viol == 0 and g_min_int > 0, f"Certificate failed audit: g_min={g_min_int}, viol={n_viol}"

    f47 = Fraction(4, 7)
    beta_max = None
    c_bad = Fraction(0, 1)
    for gid, a5 in enumerate(adjs5):
        b_sum = Fraction(0, 1)
        for p in range(5):
            for c in range(7):
                yv = int(y3[gid, p, c])
                if yv != 0:
                    d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                    b_sum += yv * (f47 - d_s5)
        if beta_max is None or b_sum > beta_max:
            beta_max = b_sum
        min_star_num = sum(int(W3[gid, p].min()) for p in range(5))
        cand_bad = Fraction(-min_star_num, 7)
        if cand_bad > c_bad:
            c_bad = cand_bad

    mu = Fraction(g_min_int, 42)
    t0_ex = max(1, (math.floor(beta_max / mu + 4) // 7) + 1)
    n0_ex = 7 * t0_ex + 1
    asymp_rho = mu / (mu + c_bad)
    nnz = int(np.count_nonzero(y_int))
    print(
        f"  [EXACT AUDIT PASS] D={D}, nnz={nnz}/{n_rows}, g_min_int={g_min_int} (mu={mu}), "
        f"beta_max={beta_max}, c_bad={c_bad}, t_0={t0_ex} (n_0={n0_ex}), asymp_rho={asymp_rho} ({float(asymp_rho)*100:.4f}%)",
        flush=True,
    )

    cert = {
        "description": "Unconditional unrestricted Flag6 pure-LP integer Farkas certificate for C_6 (m = 7) mod S_5 x S_7.",
        "m": 7,
        "n_k5": len(orbits5),
        "n_rows": n_rows,
        "n_exts_ub": total_ub,
        "n_exts_dedup": total_dedup,
        "denom": D,
        "nnz": nnz,
        "g_min_int": g_min_int,
        "beta_max_num": beta_max.numerator,
        "beta_max_den": beta_max.denominator,
        "c_bad_num": c_bad.numerator,
        "c_bad_den": c_bad.denominator,
        "t0_exact": t0_ex,
        "n0_exact": n0_ex,
        "y_orb_int": [int(v) for v in y_int],
    }
    out_path = os.path.join(CERTS_DIR, "c6_m7_unconditional_cert.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(cert, f, separators=(",", ":"))
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"Exported {out_path} ({sz_kb:.1f} KB) in {time.time() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
