r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier for the
UNCONDITIONAL Unrestricted Flag6 Pure-LP Proof of Core6_222233a
(C_5 + K_3 sharing an edge, v = 6, e = 7) at m = 7 (Erdos Problem #811).

Uses ONLY Python stdlib (collections, fractions.Fraction, itertools, json, math, os, time).
ZERO floating-point literals and ZERO float() calls in verification logic.

Five verified stages:
  1. Reconstruct all 1,281 unrestricted K_5 orbits mod S_5 x S_7 & 30,408 Aut(K_5)-compressed
     rows, cross-checked against Burnside cycle-index enumeration, id_perm membership,
     and full S_5 x S_7 symmetry invariance of W_canon_num.
  2. Exact row-by-row finite-graph balance identity audit (0 Fraction residual across all
     30,408 rows) on both balanced 7-colorings K_8 (F_2^3, t=1) and Cyclic K_15 (t=2).
  3. Exhaustive 7^5 = 16,807 brute-force cross-check of the degree-2/degree-3 bitmask pruner
     and full Aut(K_5) x S_{7-u_cols} orbit expansion across 13 diverse gids covering ALL
     u_cols in 1..7.
  4. Exhaustive pure-integer verification across ALL 5,896,078 Aut(K_5)-deduped
     (7,507,531 unused-color-broken) Core6_222233a-free K_6 extensions: g_min_int = +282
     (0 violators), plus uncached 120-perm full-Aut(K_5) Fraction spot & minimizer audits.
  5. Exact pure-Fraction threshold t_0 = 20 (n_0 = 141, strictly fails at t = 19) and
     finite/asymptotic rainbow Core6_222233a density lower bounds.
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
CERT_JSON = os.path.join(V15_DIR, "certs", "core6_222233a_m7_unconditional_cert.json")

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PERMS5 = list(itertools.permutations(range(5)))

CORE6A_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (3, 5), (4, 5)]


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


def compile_core6a():
    seen6 = set()
    sub6 = []
    for p in itertools.permutations(range(6)):
        e_img = tuple(sorted((min(p[u], p[v]), max(p[u], p[v])) for u, v in CORE6A_EDGES))
        if e_img not in seen6:
            seen6.add(e_img)
            sub6.append(e_img)
    assert len(sub6) == 360

    patterns2 = []
    patterns3 = []
    seen2 = set()
    seen3 = set()
    for r in (0, 2, 3, 5):
        rem = [v for v in range(6) if v != r]
        pos = {v: i for i, v in enumerate(rem)}
        rem_e = []
        nb = []
        for u, v in CORE6A_EDGES:
            if u == r:
                nb.append(pos[v])
            elif v == r:
                nb.append(pos[u])
            else:
                rem_e.append((pos[u], pos[v]))
        d = len(nb)
        for p in PERMS5:
            e_img = tuple(sorted((min(p[a], p[b]), max(p[a], p[b])) for a, b in rem_e))
            nb_img = tuple(sorted(p[i] for i in nb))
            key = (e_img, nb_img)
            if d == 2:
                if key not in seen2:
                    seen2.add(key)
                    patterns2.append((e_img, nb_img))
            elif d == 3:
                if key not in seen3:
                    seen3.add(key)
                    patterns3.append((e_img, nb_img))
            else:
                raise AssertionError(d)
    return sub6, patterns2, patterns3


SUB6_TPLS, PAT2, PAT3 = compile_core6a()


def has_rainbow_core6a(adj6):
    for e_img in SUB6_TPLS:
        cm = 0
        ok = True
        for u, v in e_img:
            bit = 1 << adj6[u][v]
            if cm & bit:
                ok = False
                break
            cm |= bit
        if ok:
            return True
    return False


def build_forb23(a5):
    forb2 = [[[0] * 7 for _ in range(5)] for _ in range(5)]
    forb3 = [[[[[0] * 7 for _ in range(7)] for _ in range(5)] for _ in range(5)] for _ in range(5)]
    s2 = set()
    for e_img, nb in PAT2:
        cm = 0
        ok = True
        for u, v in e_img:
            bit = 1 << a5[u][v]
            if cm & bit:
                ok = False
                break
            cm |= bit
        if ok:
            s2.add((nb, cm))
    for (u, v), cm in s2:
        avail = 127 ^ cm
        fuv = forb2[u][v]
        m = avail
        while m:
            lb = m & -m
            cu = lb.bit_length() - 1
            m ^= lb
            fuv[cu] |= (avail ^ lb)

    s3 = set()
    for e_img, nb in PAT3:
        cm = 0
        ok = True
        for u, v in e_img:
            bit = 1 << a5[u][v]
            if cm & bit:
                ok = False
                break
            cm |= bit
        if ok:
            s3.add((nb, cm))
    for (u, v, w), cm in s3:
        avail = 127 ^ cm
        fuvw = forb3[u][v][w]
        m1 = avail
        while m1:
            lb1 = m1 & -m1
            cu = lb1.bit_length() - 1
            m1 ^= lb1
            av1 = avail ^ lb1
            f_cu = fuvw[cu]
            m2 = av1
            while m2:
                lb2 = m2 & -m2
                cv = lb2.bit_length() - 1
                m2 ^= lb2
                f_cu[cv] |= (av1 ^ lb2)
    return forb2, forb3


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


def enumerate_dedup_stars_core6a(a5, maps):
    forb2, forb3 = build_forb23(a5)
    u_cols = maps[0][2]
    f01, f02, f03, f04 = forb2[0][1], forb2[0][2], forb2[0][3], forb2[0][4]
    f12, f13, f14 = forb2[1][2], forb2[1][3], forb2[1][4]
    f23, f24 = forb2[2][3], forb2[2][4]
    f34 = forb2[3][4]

    t012, t013, t014 = forb3[0][1][2], forb3[0][1][3], forb3[0][1][4]
    t023, t024, t034 = forb3[0][2][3], forb3[0][2][4], forb3[0][3][4]
    t123, t124, t134 = forb3[1][2][3], forb3[1][2][4], forb3[1][3][4]
    t234 = forb3[2][3][4]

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
        t012_0, t013_0, t014_0 = t012[c0], t013[c0], t014[c0]
        t023_0, t024_0, t034_0 = t023[c0], t024[c0], t034[c0]
        t1m = m1
        while t1m:
            lb1 = t1m & -t1m
            c1 = lb1.bit_length() - 1
            t1m ^= lb1
            u2 = u1 + 1 if c1 == u1 else u1
            lim2_mask = (1 << min(7, u2 + 1)) - 1
            m2 = (127 ^ (f02_0 | f12[c1] | t012_0[c1])) & lim2_mask
            b3_1 = f03_0 | f13[c1] | t013_0[c1]
            b4_1 = f04_0 | f14[c1] | t014_0[c1]
            t123_1, t124_1, t134_1 = t123[c1], t124[c1], t134[c1]
            t2m = m2
            while t2m:
                lb2 = t2m & -t2m
                c2 = lb2.bit_length() - 1
                t2m ^= lb2
                u3 = u2 + 1 if c2 == u2 else u2
                lim3_mask = (1 << min(7, u3 + 1)) - 1
                m3 = (127 ^ (b3_1 | f23[c2] | t023_0[c2] | t123_1[c2])) & lim3_mask
                b4_2 = b4_1 | f24[c2] | t024_0[c2] | t124_1[c2]
                t234_2 = t234[c2]
                t3m = m3
                while t3m:
                    lb3 = t3m & -t3m
                    c3 = lb3.bit_length() - 1
                    t3m ^= lb3
                    u4 = u3 + 1 if c3 == u3 else u3
                    lim4_mask = (1 << min(7, u4 + 1)) - 1
                    m4 = (127 ^ (b4_2 | f34[c3] | t034_0[c3] | t134_1[c3] | t234_2[c3])) & lim4_mask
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


def direct_uncached_eval_ext(a5, star, orb5_idx, W_canon_num):
    a6 = [row + [star[i]] for i, row in enumerate(a5)] + [list(star) + [-1]]
    assert not has_rainbow_core6a(a6), "Witness must be Core6_222233a-free!"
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


def verify_balanced_graph_matrix(col, nv_g, m):
    assert (nv_g - 1) % m == 0
    t_val = (nv_g - 1) // m
    for u in range(nv_g):
        assert col[u][u] == -1
        degs = [0] * m
        for v in range(nv_g):
            if u == v:
                continue
            c = col[u][v]
            assert c == col[v][u] and 0 <= c < m
            degs[c] += 1
        assert degs == [t_val] * m


def main():
    t_all = time.time()
    print("[Zero-Float Exact Verifier: UNCONDITIONAL Flag6 Proof of Core6_222233a (m = 7)]", flush=True)
    with open(CERT_JSON, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["graph"] == "Core6_222233a"
    assert cert["edges"] == [list(e) for e in CORE6A_EDGES]
    assert int(cert["m"]) == 7 and int(cert["n_k5"]) == 1281 and int(cert["n_rows"]) == 30408
    y_orb_int = [int(v) for v in cert["y_orb_int"]]
    assert len(y_orb_int) == 30408
    assert sum(1 for v in y_orb_int if v != 0) == int(cert["nnz"])

    print("[1/5] Reconstructing 1,281 K_5 Orbits & 30,408 Aut(K_5)-Compressed Rows (Zero-Float)", flush=True)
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
    assert n5 == 1281

    id_perm5 = (0, 1, 2, 3, 4)
    aut5_maps = []
    rid_of = []
    n_rows = 0
    for gid, a5 in enumerate(adjs5):
        gt, maps = canon5_full(a5)
        assert gt == orbits5[gid]
        assert any(tau == id_perm5 for tau, _, _ in maps), f"Missing identity aut at gid={gid}"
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
        for p in range(5):
            for c in range(7):
                r0 = tbl_g[p][c]
                for tau, mp, _ in maps:
                    hc = mp[c] if c < u_cols else u_cols
                    assert tbl_g[tau.index(p)][hc] == r0
        rid_of.append(tbl_g)
    assert n_rows == 30408 and len(y_orb_int) == 30408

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
    print(f"  [PASS] Burnside-verified 1,281 orbits, 30,408 rows, full S_5 x S_7 invariance ({time.time()-t_all:.2f}s)", flush=True)

    print("\n[2/5] Exact Row-by-Row Balance Identity Audit (K_8 F_2^3 & Cyclic K_15)", flush=True)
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
        return gx, seq0, [mp_r[mp0[c]] if mp0[c] != -1 else uc_r for c in range(7)]

    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    col15 = [[(min((v - u) % 15, (u - v) % 15) - 1) if u != v else -1 for v in range(15)] for u in range(15)]
    for label, nv_g, col, exp_val in (("K_8 (F_2^3)", 8, col8, Fraction(128, 7)), ("Cyclic K_15", 15, col15, Fraction(-1984, 143))):
        verify_balanced_graph_matrix(col, nv_g, 7)
        n_c6 = math.comb(nv_g, 6)
        n_c5 = math.comb(nv_g, 5)
        lhs_r = [0] * n_rows
        lhs_y = 0
        for sub in itertools.combinations(range(nv_g), 6):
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
        lhs_sc = Fraction(lhs_y, 42 * n_c6)
        p5_cnt = [0] * n5
        for sub in itertools.combinations(range(nv_g), 5):
            a5 = [[col[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            gx, _, _ = get_c5(a5)
            p5_cnt[gx] += 1
        rhs_sc = Fraction(0, 1)
        rhs_r = [0] * n_rows
        for gid, cnt in enumerate(p5_cnt):
            if cnt == 0:
                continue
            rhs_sc += Fraction(cnt, n_c5) * beta[gid] / (nv_g - 5)
            a5 = adjs5[gid]
            rg = rid_of[gid]
            for p in range(5):
                rp = rg[p]
                for c in range(7):
                    d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                    rhs_r[rp[c]] += cnt * (4 - 7 * d_s5)
        assert lhs_r == rhs_r and lhs_sc == rhs_sc == exp_val
        print(f"  [PASS] {label:12s}: balanced, LHS == RHS == {lhs_sc}, 0 Fraction residual across ALL 30,408 rows", flush=True)

    print("\n[3/5] Exhaustive 7^5 = 16,807 Brute-Force Cross-Check & Full Aut x S_{7-u_cols} Orbit Expansion", flush=True)
    t3 = time.time()
    by_u = defaultdict(list)
    for gid, maps in enumerate(aut5_maps):
        by_u[maps[0][2]].append((len(maps), gid))
    test_gids = []
    for uc in range(1, 8):
        arr = sorted(by_u[uc], reverse=True)
        test_gids.append(arr[0][1])
        if arr[-1][1] != arr[0][1]:
            test_gids.append(arr[-1][1])
    assert len({aut5_maps[g][0][2] for g in test_gids}) == 7
    for gid in test_gids:
        a5 = adjs5[gid]
        maps = aut5_maps[gid]
        u_cols = maps[0][2]
        dedup_exts, _ = enumerate_dedup_stars_core6a(a5, maps)
        unused_perms = list(itertools.permutations(range(u_cols, 7)))
        expanded = set()
        for st in dedup_exts:
            for tau, mp, _ in maps:
                s0, s1, s2, s3, s4 = st[tau[0]], st[tau[1]], st[tau[2]], st[tau[3]], st[tau[4]]
                for up in unused_perms:
                    expanded.add((
                        mp[s0] if s0 < u_cols else up[s0 - u_cols],
                        mp[s1] if s1 < u_cols else up[s1 - u_cols],
                        mp[s2] if s2 < u_cols else up[s2 - u_cols],
                        mp[s3] if s3 < u_cols else up[s3 - u_cols],
                        mp[s4] if s4 < u_cols else up[s4 - u_cols],
                    ))
        s_bf = set()
        adj6 = [row + [-1] for row in a5] + [[-1] * 6]
        for st in itertools.product(range(7), repeat=5):
            for i in range(5):
                adj6[i][5] = adj6[5][i] = st[i]
            if not has_rainbow_core6a(adj6):
                s_bf.add(st)
        assert expanded == s_bf, f"Orbit expansion mismatch at gid={gid}: {len(expanded)} vs {len(s_bf)}"
    print(
        f"  [PASS] Exact set equality & full orbit expansion on ALL {len(test_gids)} diverse gids "
        f"covering ALL u_cols in 1..7 ({len(test_gids) * 16807:,d} stars checked in {time.time()-t3:.2f}s)",
        flush=True,
    )

    print("\n[4/5] Exhaustive Pure-Integer Verification Across ALL 5,896,078 Core6_222233a-Free K_6 Extensions", flush=True)
    t4 = time.time()
    canon5_cache = {}
    total_ub = 0
    total_dedup = 0
    violators = 0
    g_min = None
    min_witnesses = []
    spot_checked = 0
    gid_step = max(1, n5 // 40)

    for gid, a5 in enumerate(adjs5):
        gid_exts, n_ub = enumerate_dedup_stars_core6a(a5, aut5_maps[gid])
        total_ub += n_ub
        if not gid_exts:
            continue
        m_ext = len(gid_exts)
        total_dedup += m_ext
        w0, w1, w2, w3, w4 = W_canon_num[gid]
        g_vals = [w0[st[0]] + w1[st[1]] + w2[st[2]] + w3[st[3]] + w4[st[4]] for st in gid_exts]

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

        if gid % gid_step == 0:
            for li in sorted({0, m_ext // 2, m_ext - 1}):
                df = direct_uncached_eval_ext(a5, gid_exts[li], orb5_idx, W_canon_num)
                assert df == Fraction(g_vals[li], 42)
                spot_checked += 1

        local_min = min(g_vals)
        if local_min <= 0:
            violators += sum(1 for v in g_vals if v <= 0)
        if g_min is None or local_min < g_min:
            g_min = local_min
            min_witnesses = [(gid, gid_exts[i]) for i, v in enumerate(g_vals) if v == g_min][:8]
        elif local_min == g_min and len(min_witnesses) < 8:
            for i, v in enumerate(g_vals):
                if v == g_min:
                    min_witnesses.append((gid, gid_exts[i]))
                    if len(min_witnesses) >= 8:
                        break

    assert total_ub == int(cert["n_exts_ub"]) == 7507531
    assert total_dedup == int(cert["n_exts_dedup"]) == 5896078
    assert violators == 0 and g_min == int(cert["g_min_int"]) == 282
    for gid, st in min_witnesses:
        df = direct_uncached_eval_ext(adjs5[gid], st, orb5_idx, W_canon_num)
        assert df == Fraction(g_min, 42)
    print(
        f"  [PASS] Exhaustively audited ALL {total_ub:,d} ub / {total_dedup:,d} dedup extensions: "
        f"g_min_int = +{g_min}, violators = 0, {spot_checked} spot + {len(min_witnesses)} min witnesses uncached-verified ({time.time()-t4:.2f}s)",
        flush=True,
    )

    print("\n[5/5] Exact Threshold t_0 = 20 (n_0 = 141) & Density Bounds (Zero-Float)", flush=True)
    mu = Fraction(g_min, 42)
    beta_max = max(beta)
    t0_ex = int(cert["t0_exact"])
    n0_ex = int(cert["n0_exact"])
    assert t0_ex == 20 and n0_ex == 7 * t0_ex + 1 == 141
    assert mu == Fraction(47, 7)
    assert beta_max == Fraction(int(cert["beta_max_num"]), int(cert["beta_max_den"])) == Fraction(6313, 7)
    assert c_bad == Fraction(int(cert["c_bad_num"]), int(cert["c_bad_den"])) == Fraction(7978, 7)
    assert mu - beta_max / (7 * (t0_ex - 1) - 4) <= 0
    margin_t0 = mu - beta_max / (n0_ex - 5)
    assert margin_t0 > 0
    rho_t0 = margin_t0 / (mu + c_bad)
    rho_asymp = mu / (mu + c_bad)
    print(
        f"  [PASS] mu = {mu}, beta_max = {beta_max}, c_bad = {c_bad}\n"
        f"  [PASS] Sharp threshold: t = 19 fails ({mu - beta_max / (7 * 19 - 4)}), t_0 = {t0_ex} (n_0 = {n0_ex}) passes (margin = {margin_t0})\n"
        f"  [PASS] rho(t_0=20) >= {rho_t0} ({_fmt_frac(rho_t0 * 100, 5)}%), asymp rho >= {rho_asymp} ({_fmt_frac(rho_asymp * 100, 4)}%)\n"
        f"  ALL 5 ZERO-FLOAT STAGES PASSED FOR Core6_222233a (m = 7) IN {time.time()-t_all:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
