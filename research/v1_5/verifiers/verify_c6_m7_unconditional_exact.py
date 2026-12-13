r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier for the
UNCONDITIONAL Unrestricted Flag6 Pure-LP Proof of C_6 (m = 7) and e(G) = 7 Corollaries
(C_6 + pendant, C_6 + K_2) in:
  research/v1_5/certs/c6_m7_unconditional_cert.json

Uses ONLY Python stdlib (int, fractions.Fraction, itertools, json, math, os, time, collections).
ZERO floating-point arithmetic in verification logic (float is NEVER called).

Five verified stages:
  1. Reconstruct all 1,281 unrestricted K_5 orbits mod S_5 x S_7, their full
     Aut(K_5) groups, and all 30,408 Aut(K_5)-compressed rows deterministically
     from scratch, auditing exact Burnside cycle-index counts (1,281 & 30,408)
     and full S_5 x S_7 invariance of both rid_of and W_canon_num.
  2. Audit the exact finite-graph balance identity (0 Fraction residual across
     ALL 30,408 rows AND exact scalar LHS == RHS) directly from adjacency matrices on:
       - K_8 (F_2^3, t = 1): LHS == RHS == 32/7
       - Cyclic K_15 (t = 2): LHS == RHS == -24512/7007
  3. Cross-check BOTH the exact Hamiltonian-4-path pair-forbidding bitmask pruner
     AND Stage 4's exact unused-color-broken + Aut(K_5)-deduped enumerator against
     exhaustive 7^5 = 16,807 brute-force has_rainbow_c6 across diverse gids spanning
     ALL u_cols in {1..7} (exact set equality + exact Aut x S_{7-u_cols} orbit expansion).
  4. Enumerate ALL 4,133,046 unused-color-broken / 3,198,993 Aut(K_5)-deduped
     C_6-free K_6 extensions and verify exact pure-integer g_int >= +52 (0 violators!),
     plus uncached 120-permutation full-Aut(K_5) Fraction direct audit on ALL
     global minimizer witnesses and diverse extensions across 0..1280.
  5. Verify exact Fraction mu = 26/21, beta_max = 1110/7, c_bad = 929/7, sharp
     threshold t_0 = 19 (n_0 = 134, fails at t = 18), finite-t_0 and asymptotic
     rainbow-C_6 density lower bounds (>= 26/2813 ~= 0.9243%), and exact arithmetic
     corollaries forcing rainbow C_6 + pendant and C_6 + K_2 for ALL t >= 19.
"""
from collections import defaultdict
from fractions import Fraction
import itertools
import json
import math
import os
import time

VERIFIERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(VERIFIERS_DIR, ".."))
CERT_PATH = os.path.join(V15_DIR, "certs", "c6_m7_unconditional_cert.json")

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PERMS5 = list(itertools.permutations(range(5)))
PERMS_C6 = [p for p in itertools.permutations((1, 2, 3, 4, 5)) if p[0] < p[4]]
MID3 = {
    (u, v): list(itertools.permutations([w for w in range(5) if w != u and w != v]))
    for u in range(5)
    for v in range(u + 1, 5)
}


def _fmt_frac(fr, digits=6):
    neg = fr < 0
    fr = -fr if neg else fr
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, dec = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{dec:0{digits}d}"


def tuple_to_adj5(g_t):
    a5 = [[-1] * 5 for _ in range(5)]
    for kk, (u, v) in enumerate(EDGES5):
        a5[u][v] = a5[v][u] = g_t[kk]
    return a5


def has_rainbow_c6(adj):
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


def build_pair_forb(a5):
    """
    Exact pair-forbidding bitmask table forb[u][v][c_u] (0 <= u < v <= 4):
    bit c_v is 1 iff (c_u, c_v) closes a rainbow C_6 with some rainbow
    Hamiltonian 4-path u - w1 - w2 - w3 - v inside a5.
    """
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


def burnside_counts_s5_s7():
    """Independent pure-integer Burnside cycle-index count of K_5 orbits and (K_5, p, c) rows mod S_5 x S_7."""
    def cycle_lens(perm):
        vis = [False] * len(perm)
        lens = []
        for i in range(len(perm)):
            if not vis[i]:
                c = 0
                x = i
                while not vis[x]:
                    vis[x] = True
                    x = perm[x]
                    c += 1
                lens.append(c)
        return tuple(lens)

    def int_parts(n, max_v=None):
        if max_v is None:
            max_v = n
        if n == 0:
            yield ()
            return
        for v in range(min(n, max_v), 0, -1):
            for rest in int_parts(n - v, v):
                yield (v,) + rest

    edge_idx = {e: i for i, e in enumerate(EDGES5)}
    s5_data = []
    for perm in PERMS5:
        ep = []
        for u, v in EDGES5:
            a, b = perm[u], perm[v]
            if a > b:
                a, b = b, a
            ep.append(edge_idx[(a, b)])
        s5_data.append((cycle_lens(ep), sum(1 for i in range(5) if perm[i] == i)))

    tot_k5 = 0
    tot_rows = 0
    fact7 = math.factorial(7)
    for cpart in int_parts(7):
        cnt = {}
        for x in cpart:
            cnt[x] = cnt.get(x, 0) + 1
        denom = 1
        for x, k in cnt.items():
            denom *= (x ** k) * math.factorial(k)
        csz = fact7 // denom
        fix_c = cpart.count(1)
        fc_len = [0] + [sum(d for d in cpart if L % d == 0) for L in range(1, 11)]
        for ecyc, fix_v in s5_data:
            ways = 1
            for L in ecyc:
                ways *= fc_len[L]
            tot_k5 += csz * ways
            tot_rows += csz * ways * fix_v * fix_c

    g_ord = math.factorial(5) * fact7
    assert tot_k5 % g_ord == 0 and tot_rows % g_ord == 0
    return tot_k5 // g_ord, tot_rows // g_ord


def stage1_reconstruct_k5_and_rows(y_orb_int):
    t0 = time.time()
    print("[1/5] Reconstructing Unrestricted K_5 Orbits mod S_5 x S_7 & Aut(K_5)-Compressed Rows", flush=True)
    b_n5, b_rows = burnside_counts_s5_s7()
    assert b_n5 == 1281 and b_rows == 30408, f"Burnside mismatch: {(b_n5, b_rows)}"
    orbs3 = {}
    for a in range(3):
        for b in range(3):
            for c in range(3):
                adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                orbs3.setdefault(canon_k_unres(adj, 3), adj)
    assert len(orbs3) == 3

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
    assert n5 == 1281, f"Expected 1281 K_5 orbits, got {n5}"

    aut5_maps = []
    rid_of = []
    n_rows = 0
    id_perm = (0, 1, 2, 3, 4)
    for gid, a5 in enumerate(adjs5):
        gt, maps = canon5_full(a5)
        assert gt == orbits5[gid]
        assert any(tau == id_perm for tau, _, _ in maps)
        aut5_maps.append(maps)
        u_cols = maps[0][2]
        rep_to_id = {}
        tbl_g = [[0] * 7 for _ in range(5)]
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
                tbl_g[p][c] = rid
        # Audit full S_5 x S_7 Aut(K_5) invariance of rid_of!
        for p in range(5):
            for c in range(7):
                r0 = tbl_g[p][c]
                for tau, mp, _ in maps:
                    hc = mp[c] if c < u_cols else u_cols
                    assert tbl_g[tau.index(p)][hc] == r0
        rid_of.append(tbl_g)

    assert n_rows == 30408, f"Expected 30408 compressed rows, got {n_rows}"
    assert len(y_orb_int) == n_rows

    # Build W_canon_num[gid][p][c] = 7 * y - sum y and exact Fraction beta[gid], c_bad
    W_canon_num = []
    beta = []
    f47 = Fraction(4, 7)
    c_bad = Fraction(0, 1)
    for gid, a5 in enumerate(adjs5):
        w_gid = []
        b_sum = Fraction(0, 1)
        min_star_num = 0
        u_cols = aut5_maps[gid][0][2]
        for p in range(5):
            y7 = [y_orb_int[rid_of[gid][p][c]] for c in range(7)]
            s7 = sum(y7)
            w7 = [7 * y7[c] - s7 for c in range(7)]
            w_gid.append(w7)
            min_star_num += min(w7)
            for c in range(7):
                yv = y7[c]
                if yv != 0:
                    d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                    b_sum += yv * (f47 - d_s5)
        # Audit Aut(K_5) invariance of W_canon_num (including unused colors >= u_cols)!
        for p in range(5):
            for c in range(7):
                w0 = w_gid[p][c]
                for tau, mp, _ in aut5_maps[gid]:
                    hc = mp[c] if c < u_cols else u_cols
                    assert w_gid[tau.index(p)][hc] == w0
            for c_u in range(u_cols + 1, 7):
                assert w_gid[p][c_u] == w_gid[p][u_cols]
        W_canon_num.append(w_gid)
        beta.append(b_sum)
        cand_bad = Fraction(-min_star_num, 7)
        if cand_bad > c_bad:
            c_bad = cand_bad

    print(
        f"  [PASS] Reconstructed {n5:,d} K_5 orbits, {n_rows:,d} Aut(K_5)-compressed rows, "
        f"and verified full S_5 x S_7 invariance ({time.time()-t0:.2f}s)",
        flush=True,
    )
    return orbits5, adjs5, orb5_idx, aut5_maps, rid_of, W_canon_num, beta, c_bad


def stage2_finite_graph_balance_audit(adjs5, orb5_idx, rid_of, W_canon_num, beta, y_orb_int):
    print("\n[2/5] Exact Finite-Graph Balance Identity Audit (K_8 F_2^3 & Cyclic K_15)", flush=True)
    n_rows = len(y_orb_int)
    c5_cache = {}

    def get_c5(a5):
        mp0 = [-1] * 7
        nxt0 = 0
        key = 0
        fe = []
        for u, v in EDGES5:
            c = a5[u][v]
            mc = mp0[c]
            if mc == -1:
                mc = nxt0
                mp0[c] = nxt0
                nxt0 += 1
            key = key * 7 + mc
            fe.append(mc)
        res = c5_cache.get(key)
        if res is None:
            a5r = [[-1] * 5 for _ in range(5)]
            for kk, (u, v) in enumerate(EDGES5):
                a5r[u][v] = a5r[v][u] = fe[kk]
            gt, maps = canon5_full(a5r)
            seq0, mp_r, uc_r = maps[0]
            res = (orb5_idx[gt], seq0, mp_r, uc_r)
            c5_cache[key] = res
        gx, seq0, mp_r, uc_r = res
        g_map = [mp_r[mp0[c]] if mp0[c] != -1 else uc_r for c in range(7)]
        return gx, seq0, g_map

    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    col15 = [[(min((v - u) % 15, (u - v) % 15) - 1) if u != v else -1 for v in range(15)] for u in range(15)]
    tests = [
        ("K_8 (F_2^3, t=1)", 8, 1, col8, Fraction(32, 7)),
        ("Cyclic K_15 (t=2)", 15, 2, col15, Fraction(-24512, 7007)),
    ]

    for label, n, t_val, col, expected_val in tests:
        t0 = time.time()
        # Verify coloring is balanced (every vertex has degree t_val in every color 0..6)
        for u in range(n):
            degs = [0] * 7
            for v in range(n):
                if v != u:
                    c = col[u][v]
                    assert 0 <= c < 7 and col[v][u] == c
                    degs[c] += 1
            assert degs == [t_val] * 7

        n_c6 = math.comb(n, 6)
        n_c5 = math.comb(n, 5)
        assert 42 * n_c6 == 7 * (n - 5) * n_c5

        lhs_r = [0] * n_rows
        lhs_y = 0
        for sub in itertools.combinations(range(n), 6):
            for xi in range(6):
                x = sub[xi]
                v5 = [sub[i] for i in range(6) if i != xi]
                a5 = [[col[v5[i]][v5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
                gx, seq0, g_map = get_c5(a5)
                wg = W_canon_num[gx]
                rg = rid_of[gx]
                for p in range(5):
                    ce = g_map[col[v5[seq0[p]]][x]]
                    lhs_y += wg[p][ce]
                    rp = rg[p]
                    lhs_r[rp[ce]] += 7
                    for c in range(7):
                        lhs_r[rp[c]] -= 1
        lhs_scalar = Fraction(lhs_y, 42 * n_c6)

        p5_cnt = [0] * len(adjs5)
        for sub in itertools.combinations(range(n), 5):
            a5 = [[col[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            gx, _, _ = get_c5(a5)
            p5_cnt[gx] += 1
        assert sum(p5_cnt) == n_c5

        rhs_scalar = Fraction(0, 1)
        rhs_r = [0] * n_rows
        for gid, cnt in enumerate(p5_cnt):
            if cnt == 0:
                continue
            rhs_scalar += Fraction(cnt, n_c5) * beta[gid] / (n - 5)
            a5 = adjs5[gid]
            rg = rid_of[gid]
            for p in range(5):
                rp = rg[p]
                for c in range(7):
                    d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                    rhs_r[rp[c]] += cnt * (4 - 7 * d_s5)

        assert lhs_r == rhs_r, f"Row-by-row balance mismatch on {label}"
        assert lhs_scalar == rhs_scalar == expected_val, (
            f"Scalar mismatch on {label}: LHS={lhs_scalar}, RHS={rhs_scalar}, expected={expected_val}"
        )
        print(
            f"  [PASS] {label:18s}: LHS == RHS == {lhs_scalar} ({_fmt_frac(lhs_scalar, 6)}), "
            f"0 Fraction residual across ALL {n_rows:,d} rows ({time.time()-t0:.2f}s)",
            flush=True,
        )


def enumerate_dedup_stars(a5, maps):
    """
    Exact unused-color-broken + Aut(K_5)-deduped C_6-free star enumerator for one K_5 orbit.
    Returns (gid_exts, n_ub) where gid_exts is the list of canonical star representatives
    mod Aut(K_5) x S_{7 - u_cols}, and n_ub is the unused-color-broken count before Aut dedup.
    """
    forb = build_pair_forb(a5)
    u_cols = maps[0][2]
    f01, f02, f03, f04 = forb[0][1], forb[0][2], forb[0][3], forb[0][4]
    f12, f13, f14 = forb[1][2], forb[1][3], forb[1][4]
    f23, f24 = forb[2][3], forb[2][4]
    f34 = forb[3][4]
    single_aut = (len(maps) == 1)
    seen = None if single_aut else set()
    gid_exts = []
    n_ub = 0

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
                        n_ub += 1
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
    return gid_exts, n_ub


def stage3_crosscheck_bitmask_pruner(adjs5, aut5_maps):
    t0 = time.time()
    print("\n[3/5] Exhaustive 7^5 = 16,807 Brute-Force Cross-Check of Bitmask Pruner & Aut x S_{7-u_cols} Dedup", flush=True)
    # Deterministically cover ALL u_cols in {1..7} (including max-|Aut| and min-|Aut| orbits) + diverse gids across 0..1280
    by_u = defaultdict(list)
    for gid, maps in enumerate(aut5_maps):
        by_u[maps[0][2]].append((len(maps), gid))
    assert sorted(by_u.keys()) == [1, 2, 3, 4, 5, 6, 7]
    test_gids = []
    for uc in range(1, 8):
        arr = sorted(by_u[uc], reverse=True)
        for g in (arr[0][1], arr[-1][1]):
            if g not in test_gids:
                test_gids.append(g)
    for g in (1, 17, 100, 333, 555, 777, 999, 1111, 1250, 1279, 1280):
        if g not in test_gids:
            test_gids.append(g)

    total_checked = 0
    for gid in test_gids:
        a5 = adjs5[gid]
        maps = aut5_maps[gid]
        u_cols = maps[0][2]
        forb = build_pair_forb(a5)
        f01, f02, f03, f04 = forb[0][1], forb[0][2], forb[0][3], forb[0][4]
        f12, f13, f14 = forb[1][2], forb[1][3], forb[1][4]
        f23, f24 = forb[2][3], forb[2][4]
        f34 = forb[3][4]
        s_fast = set()
        for c0 in range(7):
            m1 = 127 ^ f01[c0]
            f02_0, f03_0, f04_0 = f02[c0], f03[c0], f04[c0]
            t1m = m1
            while t1m:
                lb1 = t1m & -t1m
                c1 = lb1.bit_length() - 1
                t1m ^= lb1
                m2 = 127 ^ (f02_0 | f12[c1])
                f13_1, f14_1 = f03_0 | f13[c1], f04_0 | f14[c1]
                t2m = m2
                while t2m:
                    lb2 = t2m & -t2m
                    c2 = lb2.bit_length() - 1
                    t2m ^= lb2
                    m3 = 127 ^ (f13_1 | f23[c2])
                    f24_2 = f14_1 | f24[c2]
                    t3m = m3
                    while t3m:
                        lb3 = t3m & -t3m
                        c3 = lb3.bit_length() - 1
                        t3m ^= lb3
                        m4 = 127 ^ (f24_2 | f34[c3])
                        t4m = m4
                        while t4m:
                            lb4 = t4m & -t4m
                            c4 = lb4.bit_length() - 1
                            t4m ^= lb4
                            s_fast.add((c0, c1, c2, c3, c4))

        s_bf = set()
        adj = [row + [-1] for row in a5] + [[-1] * 6]
        for st in itertools.product(range(7), repeat=5):
            for i in range(5):
                adj[i][5] = adj[5][i] = st[i]
            if not has_rainbow_c6(adj):
                s_bf.add(st)

        assert s_fast == s_bf, f"Bitmask vs brute-force mismatch at gid={gid}: {len(s_fast)} vs {len(s_bf)}"

        # Audit Stage 4's EXACT unused-color-broken + early-exit Aut(K_5)-dedup enumerator via full orbit expansion!
        dedup_exts, _ = enumerate_dedup_stars(a5, maps)
        unused_perms = list(itertools.permutations(range(u_cols, 7)))
        expanded = set()
        for st in dedup_exts:
            for tau, mp, _ in maps:
                t0_i, t1_i, t2_i, t3_i, t4_i = tau
                s0, s1, s2, s3, s4 = st[t0_i], st[t1_i], st[t2_i], st[t3_i], st[t4_i]
                for up in unused_perms:
                    expanded.add((
                        mp[s0] if s0 < u_cols else up[s0 - u_cols],
                        mp[s1] if s1 < u_cols else up[s1 - u_cols],
                        mp[s2] if s2 < u_cols else up[s2 - u_cols],
                        mp[s3] if s3 < u_cols else up[s3 - u_cols],
                        mp[s4] if s4 < u_cols else up[s4 - u_cols],
                    ))
        assert expanded == s_bf, (
            f"Orbit expansion mismatch at gid={gid} (u_cols={u_cols}, |Aut|={len(maps)}): "
            f"expanded={len(expanded)} vs bf={len(s_bf)}"
        )
        total_checked += 16807

    print(
        f"  [PASS] Exact set equality & full Aut x S_{{7-u_cols}} orbit expansion on all {len(test_gids)} diverse gids "
        f"covering ALL u_cols in 1..7 ({total_checked:,d} stars exhaustively checked in {time.time()-t0:.2f}s)",
        flush=True,
    )


def direct_uncached_eval_ext(a5, star, orb5_idx, W_canon_num):
    """Independent uncached 120-permutation full-Aut(K_5) Fraction evaluator for one K_6 extension."""
    a6 = [row + [star[i]] for i, row in enumerate(a5)] + [list(star) + [-1]]
    assert not has_rainbow_c6(a6), "Witness must be C_6-free!"
    direct_frac = Fraction(0, 1)
    for x in range(6):
        verts5 = [v for v in range(6) if v != x]
        a5_d = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
        gt, maps = canon5_full(a5_d)
        gx = orb5_idx[gt]
        u_cols = maps[0][2]
        wg = W_canon_num[gx]
        tot_int = 0
        for seq, mp, _ in maps:
            for pos5 in range(5):
                raw_c = a6[verts5[seq[pos5]]][x]
                mc = mp[raw_c]
                ce = mc if mc != -1 else u_cols
                tot_int += wg[pos5][ce]
        direct_frac += Fraction(tot_int, 42 * len(maps))
    return direct_frac


def stage4_exhaustive_pure_int_verification(adjs5, orb5_idx, aut5_maps, W_canon_num, cert):
    t0 = time.time()
    print("\n[4/5] Exhaustive Pure-Integer Verification Across ALL 3,198,993 C_6-Free K_6 Extensions", flush=True)
    n5 = len(adjs5)
    canon5_cache = {}

    total_ub = 0
    total_dedup = 0
    violators = 0
    g_min = None
    min_witnesses = []
    spot_checked = 0
    gid_step = max(1, n5 // 64)

    for gid, a5 in enumerate(adjs5):
        gid_exts, n_ub = enumerate_dedup_stars(a5, aut5_maps[gid])
        total_ub += n_ub
        if not gid_exts:
            continue
        m_ext = len(gid_exts)
        total_dedup += m_ext

        # x = 5 contribution
        w0, w1, w2, w3, w4 = W_canon_num[gid]
        g_vals = [w0[st[0]] + w1[st[1]] + w2[st[2]] + w3[st[3]] + w4[st[4]] for st in gid_exts]

        # x = 0..4 contributions via (gid, x, star_4) buckets + first-appearance canon5 cache
        for x in range(5):
            verts4 = [v for v in range(5) if v != x]
            v0, v1, v2, v3 = verts4
            e01, e02, e03 = a5[v0][v1], a5[v0][v2], a5[v0][v3]
            e12, e13, e23 = a5[v1][v2], a5[v1][v3], a5[v2][v3]
            x_e = (a5[v0][x], a5[v1][x], a5[v2][x], a5[v3][x])
            buckets = defaultdict(list)
            for li, st in enumerate(gid_exts):
                buckets[(st[v0], st[v1], st[v2], st[v3])].append((li, st[x]))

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
                wg_x = W_canon_num[gx_r]
                base_sum = 0
                for p in range(5):
                    sp = seq0_r[p]
                    if sp != 4:
                        mc = mp[x_e[sp]]
                        cc = mp_r[mc] if mc != -1 else uc_r
                        base_sum += wg_x[p][cc]
                w_p5 = wg_x[p5_pos_r]
                w_p5_g = [base_sum + w_p5[mp_r[mp[c]] if mp[c] != -1 else uc_r] for c in range(7)]
                for li, sx in items:
                    g_vals[li] += w_p5_g[sx]

        # Independent uncached full-Aut(K_5) spot-audit across diverse gids
        if gid % gid_step == 0:
            for li in sorted({0, m_ext // 2, m_ext - 1}):
                st = gid_exts[li]
                d_val = direct_uncached_eval_ext(a5, st, orb5_idx, W_canon_num)
                assert d_val == Fraction(g_vals[li], 42), f"Direct mismatch at gid={gid} li={li}"
                spot_checked += 1

        # Track global minimum & witnesses
        for li, gv in enumerate(g_vals):
            if gv <= 0:
                violators += 1
            if g_min is None or gv < g_min:
                g_min = gv
                min_witnesses = [(gid, gid_exts[li], gv)]
            elif gv == g_min and len(min_witnesses) < 16:
                min_witnesses.append((gid, gid_exts[li], gv))

    # Direct uncached 120-perm full-Aut(K_5) audit on ALL global minimizer witnesses!
    for w_gid, w_st, w_gv in min_witnesses:
        d_val = direct_uncached_eval_ext(adjs5[w_gid], w_st, orb5_idx, W_canon_num)
        assert d_val == Fraction(w_gv, 42), f"Minimizer audit failed at gid={w_gid}"
        spot_checked += 1

    assert total_ub == int(cert["n_exts_ub"]) == 4133046
    assert total_dedup == int(cert["n_exts_dedup"]) == 3198993
    assert violators == 0, f"Found {violators} violators!"
    assert g_min == int(cert["g_min_int"]) and g_min > 0

    print(
        f"  [PASS] Enumerated & verified ALL {total_dedup:,d} Aut(K_5)-deduped ({total_ub:,d} unused-color-broken) "
        f"C_6-free K_6 extensions: g_min_int = +{g_min} (0 violators, {len(min_witnesses)} minimizers), "
        f"{len(canon5_cache):,d} e10 keys cached, {spot_checked} uncached 120-perm full-Aut direct audits [0 mismatches] "
        f"({time.time()-t0:.2f}s)",
        flush=True,
    )
    return g_min


def stage5_thresholds_and_corollaries(g_min, beta, c_bad, cert):
    print("\n[5/5] Exact Pure-Fraction Thresholds, Density Lower Bounds & e(G) = 7 Corollaries", flush=True)
    mu = Fraction(g_min, 42)
    beta_max = max(beta)
    assert beta_max == Fraction(int(cert["beta_max_num"]), int(cert["beta_max_den"]))
    assert c_bad == Fraction(int(cert["c_bad_num"]), int(cert["c_bad_den"]))

    # Exact sharp threshold: need beta_max / (7*t - 4) < mu  <=>  7*t - 4 > beta_max / mu
    ratio_bn = beta_max / mu
    t0_exact = max(1, (math.floor(ratio_bn + 4) // 7) + 1)
    n0_exact = 7 * t0_exact + 1
    assert t0_exact == int(cert["t0_exact"]) and t0_exact <= 19
    assert n0_exact == int(cert["n0_exact"])
    assert Fraction(beta_max, n0_exact - 5) < mu
    if t0_exact > 1:
        assert Fraction(beta_max, 7 * (t0_exact - 1) - 4) >= mu

    # Exact finite-t_0 and asymptotic rainbow-C_6 6-subset density lower bounds:
    # (1 - rho) * mu + rho * (-c_bad) <= beta_max / (n - 5)  =>  rho >= (mu - beta_max/(n-5)) / (mu + c_bad)
    mu_eff_t0 = mu - Fraction(beta_max, n0_exact - 5)
    assert mu_eff_t0 > 0
    rho_t0 = mu_eff_t0 / (mu + c_bad)
    rho_asymp = mu / (mu + c_bad)
    assert rho_t0 > 0 and rho_asymp > 0

    print(f"  mu        = {mu} = {_fmt_frac(mu, 6)}", flush=True)
    print(f"  beta_max  = {beta_max} = {_fmt_frac(beta_max, 6)}", flush=True)
    print(f"  c_bad     = {c_bad} = {_fmt_frac(c_bad, 6)}", flush=True)
    print(f"  beta/mu   = {ratio_bn} = {_fmt_frac(ratio_bn, 6)}", flush=True)
    print(
        f"  EXACT SHARP THRESHOLD: t_0 = {t0_exact} (n_0 = {n0_exact}); "
        f"strictly fails at t = {t0_exact - 1} (n = {7 * (t0_exact - 1) + 1})",
        flush=True,
    )
    print(
        f"  Rainbow-C_6 6-subset density: rho(t_0={t0_exact}) >= {rho_t0} ({_fmt_frac(rho_t0 * 100, 4)}%), "
        f"asymptotic rho >= {rho_asymp} ({_fmt_frac(rho_asymp * 100, 4)}%)",
        flush=True,
    )

    # Elementary exact arithmetic corollaries for e(G) = 7 at m = 7 (ALL t >= t_0):
    # Let U be the 6 vertices of a rainbow C_6, and c_7 be the unique 7th color unused on its 6 edges.
    # 1) C_6 + pendant: any v in U has exact color-c_7 degree t, with at most 5 neighbors in U \ {v}.
    #    Hence >= t - 5 color-c_7 edges leave U from v; strictly positive for all t >= t_0 since t_0 > 5.
    assert t0_exact > 5
    pendant_excess = t0_exact - 5
    assert pendant_excess >= 1

    # 2) C_6 + K_2 (vertex-disjoint edge of color c_7):
    #    Total color-c_7 edges = n * t / 2 = (7*t + 1) * t / 2 (always an integer).
    #    At most 6 * t color-c_7 edges touch U (sum of color-c_7 degrees of the 6 vertices in U).
    #    Disjoint color-c_7 edges >= (7*t + 1)*t/2 - 6*t = t * (7*t - 11) / 2.
    #    Since 7*t_0 - 11 > 0, strictly positive (and monotone increasing) for ALL t >= t_0!
    assert (n0_exact * t0_exact) % 2 == 0
    total_c7_edges_t0 = (n0_exact * t0_exact) // 2
    assert total_c7_edges_t0 > 6 * t0_exact
    assert 7 * t0_exact - 11 > 0
    disjoint_excess = total_c7_edges_t0 - 6 * t0_exact
    assert disjoint_excess == (t0_exact * (7 * t0_exact - 11)) // 2

    print(
        f"  [PASS] Corollary 1 (C_6 + pendant, e=7): t_0 = {t0_exact} > 5 "
        f"(>= {pendant_excess} external color-c_7 edges per C_6 vertex for all t >= {t0_exact})",
        flush=True,
    )
    print(
        f"  [PASS] Corollary 2 (C_6 + K_2,     e=7): n_0*t_0/2 = {total_c7_edges_t0} > 6*t_0 = {6*t0_exact} "
        f"(>= {disjoint_excess} disjoint color-c_7 edges at t_0, and t*(7t-11)/2 > 0 for all t >= {t0_exact})",
        flush=True,
    )


def main():
    t_start = time.time()
    print("[Zero-Float Exact Verifier: UNCONDITIONAL Flag6 Pure-LP Proof of C_6 (m = 7)]", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert int(cert["m"]) == 7
    y_orb_int = [int(v) for v in cert["y_orb_int"]]

    orbits5, adjs5, orb5_idx, aut5_maps, rid_of, W_canon_num, beta, c_bad = stage1_reconstruct_k5_and_rows(y_orb_int)
    stage2_finite_graph_balance_audit(adjs5, orb5_idx, rid_of, W_canon_num, beta, y_orb_int)
    stage3_crosscheck_bitmask_pruner(adjs5, aut5_maps)
    g_min = stage4_exhaustive_pure_int_verification(adjs5, orb5_idx, aut5_maps, W_canon_num, cert)
    stage5_thresholds_and_corollaries(g_min, beta, c_bad, cert)

    print(
        f"\nUNCONDITIONAL C_6 (m = 7) + e(G) = 7 COROLLARIES VERIFIED IN PURE INT/FRACTION (0 FLOATS) "
        f"IN {time.time() - t_start:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
