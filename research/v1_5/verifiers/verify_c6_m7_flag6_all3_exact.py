r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier for the Complete 6/6
Single-3-Graph Flag6 C_6 (m = 7) Pure-LP Farkas Certificates in:
  research/v1_5/certs/c6_m7_flag6_all3_cert.json

Completes all 6/6 single-3-graph Flag6 C_6 (m = 7) refutations alongside
verify_c6_m7_flag6_fano_exact.py (which certifies K3_Orb14_Fano, P3_Orb14_Fano, P3_Orb13_K6lift):
  1. P3_Orb11_6666222 :   918 K5 orbs, 22,281 Aut(K5)-rows,   459,417 dedup C6-free K6 exts
  2. K3_Orb13_K6lift  :   713 K5 orbs, 18,210 Aut(K5)-rows,   168,542 dedup C6-free + 18,631 C6-cont K6 exts
  3. K3_Orb11_6666222 : 2,110 K5 orbs, 55,096 Aut(K5)-rows, 1,027,691 dedup C6-free + 28,715 C6-cont K6 exts

Uses ONLY Python stdlib (int, fractions.Fraction, itertools, json, math, os, time, collections).
ZERO floating-point arithmetic in verification logic (float is NEVER called).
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
CERT_PATH = os.path.join(V15_DIR, "certs", "c6_m7_flag6_all3_cert.json")

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
PERMS_C6 = [p for p in itertools.permutations((1, 2, 3, 4, 5)) if p[0] < p[4]]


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


def build_fano_triples():
    triples = set()
    for a in range(7):
        for b in range(a + 1, 7):
            c = ((a + 1) ^ (b + 1)) - 1
            if c > b:
                triples.add((a, b, c))
    assert len(triples) == 7
    return sorted(triples)


def compute_aut_group(triples):
    tset = {tuple(sorted(t)) for t in triples}
    auts = []
    for p in itertools.permutations(range(7)):
        if {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in tset} == tset:
            auts.append(p)
    return auts


def build_tri_table(triples):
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
                        mask |= 1 << c
                tbl[a][b] = mask
    return tbl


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


def make_canon_fn(k, aut_group):
    edges_k = [(i, j) for i in range(k) for j in range(i + 1, k)]
    aut_min = {}
    for ms in itertools.combinations_with_replacement(range(7), k - 1):
        best = None
        bgs = []
        for g in aut_group:
            img = tuple(sorted(g[c] for c in ms))
            if best is None or img < best:
                best = img
                bgs = [g]
            elif img == best:
                bgs.append(g)
        aut_min[ms] = (best, bgs)

    def canon_k(adj, return_maps=False):
        best_star = None
        cand_vs = []
        for v in range(k):
            ms = tuple(sorted(adj[v][w] for w in range(k) if w != v))
            mm = aut_min[ms][0]
            if best_star is None or mm < best_star:
                best_star = mm
                cand_vs = [(v, ms)]
            elif mm == best_star:
                cand_vs.append((v, ms))
        best_t = None
        best_maps = []
        for v0, ms in cand_vs:
            others = [w for w in range(k) if w != v0]
            _, good_gs = aut_min[ms]
            for g in good_gs:
                mapped = sorted((g[adj[v0][w]], w) for w in others)
                groups = []
                i = 0
                while i < k - 1:
                    j = i
                    while j < k - 1 and mapped[j][0] == mapped[i][0]:
                        j += 1
                    groups.append([mapped[m][1] for m in range(i, j)])
                    i = j
                for prod_p in itertools.product(*(itertools.permutations(gp) for gp in groups)):
                    seq = [v0]
                    for gp in prod_p:
                        seq.extend(gp)
                    cur = tuple(g[adj[seq[a]][seq[b]]] for a, b in edges_k)
                    if best_t is None or cur < best_t:
                        best_t = cur
                        if return_maps:
                            best_maps = [(seq, g)]
                    elif return_maps and cur == best_t:
                        best_maps.append((seq, g))
        return (best_t, best_maps) if return_maps else best_t

    return canon_k


def enumerate_k5_and_rows(triples, aut_group, mode):
    tbl = build_tri_table(triples)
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
    rid_of = []
    n_rows = 0
    for gid, a5 in enumerate(adjs5):
        g_t, maps = canon5(a5, return_maps=True)
        assert g_t == orbits5[gid]
        assert (id_seq5, id_col7) in maps
        aut5_maps.append(maps)
        rep_to_id = {}
        tbl_gid = [[0] * 7 for _ in range(5)]
        for p in range(5):
            for c in range(7):
                rep = min((tau.index(p), h[c]) for tau, h in maps)
                rid = rep_to_id.get(rep)
                if rid is None:
                    rid = n_rows
                    rep_to_id[rep] = rid
                    n_rows += 1
                tbl_gid[p][c] = rid
        # Audit Aut(K_5) invariance of compressed rows using (tau.index(p), h[c])!
        for p in range(5):
            for c in range(7):
                r0 = tbl_gid[p][c]
                for tau, h in maps:
                    assert tbl_gid[tau.index(p)][h[c]] == r0
        rid_of.append(tbl_gid)

    return tbl, orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows, canon5


def verify_k8_compressed_balance_identity():
    """Verify Aut(K_5)-compressed balance identity with ZERO Fraction residual on K_8 (F_2^3)."""
    print("[0/3] Exact K_8 (F_2^3) Aut(K_5)-Compressed Balance Identity Audit", flush=True)
    fano = build_fano_triples()
    gl = compute_aut_group(fano)
    assert len(gl) == 168
    _, orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows, canon5 = enumerate_k5_and_rows(fano, gl, "K3")

    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    p5_k8 = [Fraction(0, 1)] * len(orbits5)
    for sub in itertools.combinations(range(8), 5):
        a5 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
        p5_k8[orb5_idx[canon5(a5)]] += Fraction(1, 56)
    assert sum(p5_k8) == Fraction(1, 1)

    # Accumulate compressed LHS directly over all 28 K_6 subgraphs of K_8 using single canonical map!
    lhs_r = [Fraction(0, 1)] * n_rows
    f67 = Fraction(6, 7)
    f17 = Fraction(1, 7)
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        assert not has_rainbow_c6(a6)
        w6 = Fraction(1, 28)
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = orb5_idx[g_t]
            seq0, g0 = maps[0]
            wt = w6 / 6
            for p in range(5):
                ce = g0[a6[verts5[seq0[p]]][x]]
                for c in range(7):
                    lhs_r[rid_of[gid][p][c]] += wt * (f67 if c == ce else -f17)

    # Exact RHS on compressed rows: sum_{(p, c) in row r} ((4/7 - d_s5(gid, p, c)) * p5_k8[gid]) / 3
    rhs_r = [Fraction(0, 1)] * n_rows
    f47 = Fraction(4, 7)
    for gid, a5 in enumerate(adjs5):
        p5_g = p5_k8[gid]
        if p5_g == 0:
            continue
        for p in range(5):
            for c in range(7):
                d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                rhs_r[rid_of[gid][p][c]] += ((f47 - d_s5) * p5_g) / 3

    for r in range(n_rows):
        assert lhs_r[r] == rhs_r[r], f"Compressed K_8 balance mismatch at row {r}: {lhs_r[r]} vs {rhs_r[r]}"
    print(f"  [PASS] K_8 (F_2^3) Aut(K_5)-compressed balance identity: 0 Fraction residual across all {n_rows} compressed rows!", flush=True)


def verify_family(fam, idx_num):
    t0 = time.time()
    label = fam["label"]
    mode = fam["mode"]
    triples = [tuple(t) for t in fam["triples"]]
    tset = {tuple(sorted(t)) for t in triples}
    print(f"\n[{idx_num}/3] Verifying {label} (mode={mode})", flush=True)

    # Independently audit the 3-graph family definition
    assert len(tset) == 10
    for t1, t2 in itertools.combinations(tset, 2):
        assert set(t1) & set(t2), "3-graph must be intersecting"
    degs = sorted([sum(1 for t in tset if v in t) for v in range(7)], reverse=True)
    aut_group = compute_aut_group(triples)
    if "Orb11_6666222" in label:
        assert degs == [6, 6, 6, 6, 2, 2, 2]
        assert len(aut_group) == 24
    elif "Orb13_K6lift" in label:
        assert degs == [5, 5, 5, 5, 5, 5, 0]
        assert len(aut_group) == 60
    else:
        raise AssertionError(f"Unknown family label: {label}")

    tbl, orbits5, adjs5, orb5_idx, aut5_maps, rid_of, n_rows, canon5 = enumerate_k5_and_rows(triples, aut_group, mode)
    n5 = len(orbits5)
    assert n5 == fam["n_k5"], f"K5 count mismatch: {n5} vs {fam['n_k5']}"
    assert n_rows == fam["n_rows"], f"Row count mismatch: {n_rows} vs {fam['n_rows']}"

    y_orb_int = [int(v) for v in fam["y_orb_int"]]
    assert len(y_orb_int) == n_rows

    # Compute exact integer W_canon_num[gid][p][c] = 7 * y[gid][p][c] - sum_{c'} y[gid][p][c']
    # and exact Fraction beta_max, c_bad
    W_canon_num = []
    f47 = Fraction(4, 7)
    beta_max = None
    c_bad = Fraction(0, 1)
    for gid in range(n5):
        a5 = adjs5[gid]
        w_gid = []
        b_sum = Fraction(0, 1)
        min_star_num = 0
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
        W_canon_num.append(w_gid)
        if beta_max is None or b_sum > beta_max:
            beta_max = b_sum
        cand_bad = Fraction(-min_star_num, 7)
        if cand_bad > c_bad:
            c_bad = cand_bad
        # Audit Aut(K_5) invariance of W_canon_num!
        for p in range(5):
            for c in range(7):
                w0 = w_gid[p][c]
                for tau, h in aut5_maps[gid]:
                    assert w_gid[tau.index(p)][h[c]] == w0

    # Enumerate ALL Aut(K_5)-deduped valid K_6 extensions grouped by gid
    t1 = time.time()
    exts_by_gid = [[] for _ in range(n5)]  # list of (star, is_c6)
    n_c6f = 0
    n_c6c = 0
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
        gid_exts = exts_by_gid[gid]

        def bt6(j):
            nonlocal n_c6f, n_c6c
            if j == 5:
                star = (adj[0][5], adj[1][5], adj[2][5], adj[3][5], adj[4][5])
                if len(maps) == 1:
                    s_can = star
                else:
                    s_can = min(tuple(h[star[tau[p]]] for p in range(5)) for tau, h in maps)
                if s_can not in seen_stars:
                    seen_stars.add(s_can)
                    is_c6 = has_rainbow_c6(adj)
                    gid_exts.append((s_can, is_c6))
                    if is_c6:
                        n_c6c += 1
                    else:
                        n_c6f += 1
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

    assert n_c6f == fam["n_exts_c6free"], f"C6-free ext count mismatch: {n_c6f} vs {fam['n_exts_c6free']}"
    assert n_c6c == fam["n_exts_c6containing"], f"C6-cont ext count mismatch: {n_c6c} vs {fam['n_exts_c6containing']}"
    t2 = time.time()

    # Exact pure-int evaluation of G_int(H) = 42 * (A^T y)[H] across ALL deduped extensions
    # using (gid, x, star_4) grouping + e10-cached canon5, PLUS direct uncached spot-check!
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

    g_min_c6f = None
    g_min_c6c = None
    min_c6f_wit = None
    min_c6c_wit = None
    violators = 0
    spot_checked = 0

    for gid in range(n5):
        gid_exts = exts_by_gid[gid]
        if not gid_exts:
            continue
        m_ext = len(gid_exts)
        a5 = adjs5[gid]
        wg_self = W_canon_num[gid]
        # Start with x = 5 contribution
        w0, w1, w2, w3, w4 = wg_self
        g_vals = [w0[st[0]] + w1[st[1]] + w2[st[2]] + w3[st[3]] + w4[st[4]] for st, _ in gid_exts]

        # Add x = 0..4 contributions via (gid, x, star_4) buckets!
        for x in range(5):
            verts4 = [v for v in range(5) if v != x]
            v0, v1, v2, v3 = verts4
            sub4 = [[a5[u][w] for w in verts4] for u in verts4]
            x_edges4 = (a5[v0][x], a5[v1][x], a5[v2][x], a5[v3][x])
            buckets = defaultdict(list)
            for li, (st, _) in enumerate(gid_exts):
                buckets[(st[v0], st[v1], st[v2], st[v3])].append((li, st[x]))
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
                wg_x = W_canon_num[gid_x]
                base_sum = 0
                p5_pos = -1
                for p in range(5):
                    sp = seq0[p]
                    if sp == 4:
                        p5_pos = p
                    else:
                        base_sum += wg_x[p][g0[x_edges4[sp]]]
                w_p5 = wg_x[p5_pos]
                w_p5_g0 = [base_sum + w_p5[g0[c]] for c in range(7)]
                for li, sx in items:
                    g_vals[li] += w_p5_g0[sx]

        # Audit direct uncached full-map formula on diverse gids spanning [0..n5-1]
        # plus the exact global minimizers (g_min_c6f and g_min_c6c)!
        def direct_eval_ext(a5_loc, st_loc):
            a6 = [row + [st_loc[i]] for i, row in enumerate(a5_loc)] + [list(st_loc) + [-1]]
            direct_frac = Fraction(0, 1)
            for x in range(6):
                verts5 = [v for v in range(6) if v != x]
                a5_d = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
                g_t, maps = canon5(a5_d, return_maps=True)
                gx = orb5_idx[g_t]
                tot_int = 0
                for seq, g in maps:
                    for pos5 in range(5):
                        ce = g[a6[verts5[seq[pos5]]][x]]
                        tot_int += W_canon_num[gx][pos5][ce]
                direct_frac += Fraction(tot_int, 42 * len(maps))
            return direct_frac

        gid_step = max(1, n5 // 200)
        if gid % gid_step == 0:
            for li in sorted({0, m_ext // 2}):
                st, _ = gid_exts[li]
                assert direct_eval_ext(a5, st) == Fraction(g_vals[li], 42), f"Direct vs fast mismatch at gid={gid} li={li}"
                spot_checked += 1

        # Track exact global minima (and their witnesses for direct uncached audit)
        for li, (st, is_c6) in enumerate(gid_exts):
            gv = g_vals[li]
            if is_c6:
                if g_min_c6c is None or gv < g_min_c6c:
                    g_min_c6c = gv
                    min_c6c_wit = (gid, st, gv)
            else:
                if gv <= 0:
                    violators += 1
                if g_min_c6f is None or gv < g_min_c6f:
                    g_min_c6f = gv
                    min_c6f_wit = (gid, st, gv)

    # Independently direct-audit the exact global minimizer witness(es)
    for wit in (min_c6f_wit, min_c6c_wit):
        if wit is not None:
            w_gid, w_st, w_gv = wit
            w_a5 = adjs5[w_gid]
            a6 = [row + [w_st[i]] for i, row in enumerate(w_a5)] + [list(w_st) + [-1]]
            direct_frac = Fraction(0, 1)
            for x in range(6):
                verts5 = [v for v in range(6) if v != x]
                a5_d = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
                g_t, maps = canon5(a5_d, return_maps=True)
                gx = orb5_idx[g_t]
                tot_int = 0
                for seq, g in maps:
                    for pos5 in range(5):
                        ce = g[a6[verts5[seq[pos5]]][x]]
                        tot_int += W_canon_num[gx][pos5][ce]
                direct_frac += Fraction(tot_int, 42 * len(maps))
            assert direct_frac == Fraction(w_gv, 42), f"Direct audit failed on minimizer gid={w_gid}"
            spot_checked += 1

    assert violators == 0, f"Found {violators} violators in {label}!"
    assert g_min_c6f == int(fam["g_min_int"]) and g_min_c6f > 0
    if n_c6c > 0:
        assert g_min_c6c == int(fam["g_c6c_min_int"])
    else:
        g_min_c6c = 0

    mu = Fraction(g_min_c6f, 42)
    c_c6 = max(Fraction(0, 1), Fraction(-g_min_c6c, 42)) if n_c6c > 0 else Fraction(0, 1)
    ratio_bn = beta_max / mu
    t0_exact = max(1, (math.floor(ratio_bn + 4) // 7) + 1)
    n0_exact = 7 * t0_exact + 1
    assert Fraction(beta_max, n0_exact - 5) < mu
    if t0_exact > 1:
        assert Fraction(beta_max, 7 * (t0_exact - 1) - 4) >= mu

    # Exact defect penalty factor on a bad K_6:
    # - K3 mode: a bad rainbow triangle (3 verts) is avoided by at most 3/6 = 1/2 of the 6 vertex deletions.
    # - P3 mode: a bad rainbow P_3 (4 verts) is avoided by at most 4/6 = 2/3 of the 6 vertex deletions.
    asymp_c6 = (mu / (mu + c_c6)) if n_c6c > 0 else Fraction(1, 1)
    bad_factor = Fraction(1, 2) if mode == "K3" else Fraction(2, 3)
    subset_blowup = 20 if mode == "K3" else 15
    delta_0 = mu / (subset_blowup * (mu + bad_factor * c_bad))
    beta_pos = max(Fraction(0, 1), beta_max)
    mu_eff_t0 = mu - Fraction(beta_pos, n0_exact - 5)
    assert mu_eff_t0 > 0
    delta_t0 = mu_eff_t0 / (subset_blowup * (mu + bad_factor * c_bad))

    if mode == "K3":
        rho_t0 = (mu_eff_t0 / (mu + c_c6)) if n_c6c > 0 else Fraction(1, 1)
        scope_str = (
            f"forces rainbow C_6 for ALL t>={t0_exact} (n>={n0_exact}, rho(t_0)>={_fmt_frac(rho_t0)}, "
            f"asymp rho>={_fmt_frac(asymp_c6)}); asymp tri-defect tol delta_0={_fmt_frac(delta_0)}"
        )
    else:
        if beta_pos == 0:
            scope_str = f"forces non-F rainbow P_3 (4-set frac >= {_fmt_frac(delta_0)}) for ALL t>={t0_exact} (n>={n0_exact})"
        else:
            scope_str = (
                f"forces non-F rainbow P_3 for ALL t>={t0_exact} (n>={n0_exact}, "
                f"4-set frac(t_0)>={_fmt_frac(delta_t0)}, asymp delta_0={_fmt_frac(delta_0)})"
            )
    print(
        f"  K5={n5}, rows={n_rows}, dedup C6-free={n_c6f:,d} (0 violators), C6-cont={n_c6c:,d} "
        f"(enum:{t2-t1:.2f}s, eval:{time.time()-t2:.2f}s, {len(canon5_cache):,d} e10 cached, {spot_checked} direct-audited)",
        flush=True,
    )
    print(
        f"  [PASS] {label}: g_min_int={g_min_c6f} (mu={_fmt_frac(mu)}), beta_max={_fmt_frac(beta_max, 2)}, "
        f"C_c6={_fmt_frac(c_c6, 4)}, C_bad={_fmt_frac(c_bad, 2)} | {scope_str} (total {time.time()-t0:.2f}s)",
        flush=True,
    )


def main():
    t_start = time.time()
    print("[Zero-Float Exact Verifier: Complete 6/6 Single-3-Graph Flag6 C_6 (m = 7) Remaining 3 Regimes]", flush=True)
    verify_k8_compressed_balance_identity()
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    assert len(data["families"]) == 3
    for i, fam in enumerate(data["families"], 1):
        verify_family(fam, i)
    print(f"\nALL 3 REMAINING FLAG6 C_6 (m = 7) REGIMES VERIFIED IN PURE INT/FRACTION (0 FLOATS) IN {time.time()-t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
