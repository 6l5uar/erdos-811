r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier for the
UNCONDITIONAL Flag6-LP intersect Flag5-v3-PSD Proof of Domino (C_4 union_e C_4,
v = 6, e = 7) at m = 7 in:
  research/v3_0/certs/domino_m7_exact_cert.json

Uses ONLY Python stdlib (collections, fractions, itertools, json, math, os, time).
ZERO floating-point arithmetic in verification logic (float is NEVER called; only
integer // and fractions.Fraction are used).

Five verified stages:
  1. Reconstruct all 1,281 unrestricted K_5 orbits mod S_5 x S_7, their full
     Aut(K_5) groups, and all 30,408 Aut(K_5)-compressed rows deterministically
     from scratch, auditing Burnside cycle-index counts (1,281 & 30,408) and full
     S_5 x S_7 invariance of both rid_of and W_canon_num.
  2. Reconstruct the exact Flag5 v3 pair-orbit tables for bi (931 orbits, |G_bi| = 240)
     and rain (981 orbits, |G_rain| = 144), and recompute w_scaled, s5_scaled, and d4_vec
     purely from the 64 raw integer rank-1 SOS vectors v_j in Z^{343} (checking exact
     orbit-divisibility % orbit_sizes[o] == 0 on every single orbit!).
  3. Cross-check the exact Domino (pat2 + pat3) bitmask pruner and unused-color-broken
     + Aut(K_5)-deduped enumerator against exhaustive 7^5 = 16,807 brute-force
     has_rainbow_domino across 8 diverse gids spanning ALL u_cols in {1..7}.
  4. Enumerate and verify ALL 6,457,636 Aut(K_5)-deduped (8,291,384 unused-color-broken)
     Domino-free K_6 extensions in pure Python int: assert g_min_int == +6,868,152 > 0
     (0 violators!), plus uncached 120-perm full-Aut(K_5) Fraction direct audits on ALL
     global minimizer witnesses and diverse extensions across gids 0..1280.
  5. Run 4 adversarial finite-graph exact Fraction identity audits on K_8 (F_2^3, t=1),
     K_8 (Poly Z_7, t=1), K_15 (Cyclic, t=2), and K_22 (Poly Z_21, t=3), verifying exact
     Flag6 balance (diff == 0), exact Flag5 v3-PSD diagonal identity (diff == 0 and
     every Q_W(r0,r1,r2) >= 0), and verify exact Fraction constants (mu, beta_max,
     d4_max, c_bad, sharp t_0 = 4,664, n_0 = 32,649, rho(t_0) > 0, rho_inf >= 0.001032%).
"""
from collections import defaultdict
from fractions import Fraction
import itertools
import json
import math
import os
import time

VERIFIERS_DIR = os.path.dirname(os.path.abspath(__file__))
V30_DIR = os.path.abspath(os.path.join(VERIFIERS_DIR, ".."))
CERT_PATH = os.path.join(V30_DIR, "certs", "domino_m7_exact_cert.json")

M = 7
EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
EDGE5_IDX = {}
for _idx, (_a, _b) in enumerate(EDGES5):
    EDGE5_IDX[(_a, _b)] = _idx
    EDGE5_IDX[(_b, _a)] = _idx
PERMS5 = list(itertools.permutations(range(5)))
TRIPLES60 = []
for _r0, _r1, _r2 in itertools.permutations(range(5), 3):
    _rem = [v for v in range(5) if v != _r0 and v != _r1 and v != _r2]
    TRIPLES60.append((_r0, _r1, _r2, _rem[0], _rem[1]))

DOMINO_EDGES = [(0, 1), (0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (3, 5)]
G_ORDER = {"bi": 2 * math.factorial(5), "rain": 6 * math.factorial(4)}
N_FIXED = {"bi": 2, "rain": 3}

V3_BI_PERMS = [(0, 1, 2), (0, 2, 1)]
_TRI_ECOL = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
V3_RAIN_SPECS = []
for _p in itertools.permutations(range(3)):
    _cmap = (_TRI_ECOL[(_p[0], _p[1])], _TRI_ECOL[(_p[0], _p[2])], _TRI_ECOL[(_p[1], _p[2])])
    _inv = [0, 0, 0]
    for _nc, _oc in enumerate(_cmap):
        _inv[_oc] = _nc
    V3_RAIN_SPECS.append((_p, tuple(_inv)))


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


def canon_k_unres(adj, k):
    edges_k = [(i, j) for i in range(k) for j in range(i + 1, k)]
    best = None
    for perm in itertools.permutations(range(k)):
        mp = [-1] * M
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
        mp = [-1] * M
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


def compile_domino():
    seen6 = set()
    sub6 = []
    for emb in itertools.permutations(range(6), 6):
        e_img = tuple(sorted((min(emb[u], emb[v]), max(emb[u], emb[v])) for u, v in DOMINO_EDGES))
        if e_img not in seen6:
            seen6.add(e_img)
            sub6.append(e_img)

    seen2, seen3 = set(), set()
    pat2, pat3 = [], []
    for r in range(6):
        rem_h = [u for u in range(6) if u != r]
        for emb in itertools.permutations(range(5), 5):
            mp = {rem_h[i]: emb[i] for i in range(5)}
            rem_e = []
            nb = []
            for u, v in DOMINO_EDGES:
                if u == r:
                    nb.append(mp[v])
                elif v == r:
                    nb.append(mp[u])
                else:
                    a, b = mp[u], mp[v]
                    rem_e.append((a, b) if a < b else (b, a))
            key = (tuple(sorted(rem_e)), tuple(sorted(nb)))
            d = len(key[1])
            if d == 2:
                if key not in seen2:
                    seen2.add(key)
                    pat2.append(key)
            elif d == 3:
                if key not in seen3:
                    seen3.add(key)
                    pat3.append(key)
            else:
                raise AssertionError(f"Unexpected Domino vertex degree {d}")
    return sub6, pat2, pat3


def build_domino_filters(a5, pat2, pat3):
    forb2 = [[[0] * M for _ in range(5)] for _ in range(5)]
    for rem_e, (u, v) in pat2:
        used = 0
        ok = True
        for a, b in rem_e:
            bit = 1 << a5[a][b]
            if used & bit:
                ok = False
                break
            used |= bit
        if not ok:
            continue
        avail = 127 ^ used
        f_uv = forb2[u][v]
        mm = avail
        while mm:
            lb = mm & -mm
            cu = lb.bit_length() - 1
            mm ^= lb
            f_uv[cu] |= avail ^ lb

    # Group degree-3 patterns by max vertex w in (u < v < w)
    # Deduplicate (u, v, w, used_mask) per a5!
    seen3 = set()
    p3_by_w = [[] for _ in range(5)]
    for rem_e, (u, v, w) in pat3:
        used = 0
        ok = True
        for a, b in rem_e:
            bit = 1 << a5[a][b]
            if used & bit:
                ok = False
                break
            used |= bit
        if not ok:
            continue
        key = (u, v, w, used)
        if key not in seen3:
            seen3.add(key)
            p3_by_w[w].append((u, v, used))
    return forb2, p3_by_w


def has_rainbow_domino(adj, sub6):
    for es in sub6:
        used = 0
        ok = True
        for a, b in es:
            bit = 1 << adj[a][b]
            if used & bit:
                ok = False
                break
            used |= bit
        if ok:
            return True
    return False


def burnside_counts_s5_s7():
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

    s5_data = []
    for perm in PERMS5:
        ep = []
        for u, v in EDGES5:
            a, b = perm[u], perm[v]
            if a > b:
                a, b = b, a
            ep.append(EDGE5_IDX[(a, b)])
        s5_data.append((cycle_lens(ep), sum(1 for i in range(5) if perm[i] == i)))

    tot_k5 = 0
    tot_rows = 0
    fact7 = math.factorial(M)
    for cpart in int_parts(M):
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
                for c in range(min(M, umax + 1)):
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
        tbl_g = [[0] * M for _ in range(5)]
        for p in range(5):
            for c in range(M):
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
            for c in range(M):
                r0 = tbl_g[p][c]
                for tau, mp, _ in maps:
                    hc = mp[c] if c < u_cols else u_cols
                    assert tbl_g[tau.index(p)][hc] == r0
        rid_of.append(tbl_g)

    assert n_rows == 30408 and len(y_orb_int) == n_rows

    W_canon_num = []
    beta_int = []
    for gid, a5 in enumerate(adjs5):
        w_gid = []
        b_acc = 0
        u_cols = aut5_maps[gid][0][2]
        for p in range(5):
            y7 = [y_orb_int[rid_of[gid][p][c]] for c in range(M)]
            s7 = sum(y7)
            w7 = [M * y7[c] - s7 for c in range(M)]
            w_gid.append(w7)
            for c in range(M):
                yv = y7[c]
                if yv != 0:
                    d_s5 = sum(1 for w in range(5) if w != p and a5[p][w] == c)
                    b_acc += (4 - M * d_s5) * yv
        for p in range(5):
            for c in range(M):
                w0 = w_gid[p][c]
                for tau, mp, _ in aut5_maps[gid]:
                    hc = mp[c] if c < u_cols else u_cols
                    assert w_gid[tau.index(p)][hc] == w0
            for c_u in range(u_cols + 1, M):
                assert w_gid[p][c_u] == w_gid[p][u_cols]
        W_canon_num.append(w_gid)
        beta_int.append(b_acc)

    print(
        f"  [PASS] Reconstructed {n5:,d} K_5 orbits, {n_rows:,d} Aut(K_5)-compressed rows, "
        f"and verified full S_5 x S_7 invariance ({time.time() - t0:.2f}s)",
        flush=True,
    )
    return orbits5, adjs5, orb5_idx, aut5_maps, rid_of, W_canon_num, beta_int


def canon_v3_pair(f1, f2, fam):
    best = None
    if fam == "bi":
        for p in V3_BI_PERMS:
            for swap in (False, True):
                a, b = (f2, f1) if swap else (f1, f2)
                mp = [-1] * 9
                mp[0] = 0
                mp[1] = 1
                nxt = 2
                out = [0] * 6
                vals = (a[p[0]], a[p[1]], a[p[2]], b[p[0]], b[p[1]], b[p[2]])
                for k in range(6):
                    v = vals[k]
                    mv = mp[v]
                    if mv == -1:
                        mv = nxt
                        mp[v] = mv
                        nxt += 1
                    out[k] = mv
                tp = tuple(out)
                if best is None or tp < best:
                    best = tp
    else:
        for p, inv_cmap in V3_RAIN_SPECS:
            for swap in (False, True):
                a, b = (f2, f1) if swap else (f1, f2)
                mp = [-1] * 9
                mp[0] = inv_cmap[0]
                mp[1] = inv_cmap[1]
                mp[2] = inv_cmap[2]
                nxt = 3
                out = [0] * 6
                vals = (a[p[0]], a[p[1]], a[p[2]], b[p[0]], b[p[1]], b[p[2]])
                for k in range(6):
                    v = vals[k]
                    mv = mp[v]
                    if mv == -1:
                        mv = nxt
                        mp[v] = mv
                        nxt += 1
                    out[k] = mv
                tp = tuple(out)
                if best is None or tp < best:
                    best = tp
    return best


def stage2_reconstruct_sos(orbits5, cert):
    t0 = time.time()
    print("\n[2/5] Reconstructing Flag5 v3 (bi + rain) Pair Orbits & G-Averaged Integer SOS Weights", flush=True)
    fams = list(cert["fams"])
    assert fams == ["bi", "rain"]
    L_lcm = int(cert["L_lcm"])
    assert L_lcm == math.lcm(G_ORDER["bi"], G_ORDER["rain"]) == 720
    D_v = int(cert["D_v"])
    dim = M * M * M
    flags = [(a, b, c) for a in range(M) for b in range(M) for c in range(M)]
    fidx = {f: i for i, f in enumerate(flags)}
    n5 = len(orbits5)

    s5_scaled = [0] * n5
    d4_scaled = [0] * n5
    fam_pair_mat = {}
    fam_w_scaled = {}
    total_terms = 0
    expected_orbs = {"bi": 931, "rain": 981}

    for fam in fams:
        n_fixed = N_FIXED[fam]
        g_ord = G_ORDER[fam]
        mult_g = L_lcm // g_ord
        pair_mat = [[0] * dim for _ in range(dim)]
        orb_to_idx = {}
        orb_sizes = []
        rgs_cache = {}
        orb_pairs = []

        for i in range(dim):
            a1, b1, c1 = flags[i]
            row_i = pair_mat[i]
            for j in range(i, dim):
                a2, b2, c2 = flags[j]
                mp = [-1] * (M + 1)
                for x in range(n_fixed):
                    mp[x] = x
                nxt = n_fixed
                out = [0] * 6
                for k, v in enumerate((a1, b1, c1, a2, b2, c2)):
                    mv = mp[v]
                    if mv == -1:
                        mv = nxt
                        mp[v] = mv
                        nxt += 1
                    out[k] = mv
                pk = tuple(out)
                oi = rgs_cache.get(pk)
                if oi is None:
                    ck = canon_v3_pair(pk[:3], pk[3:], fam)
                    oi = orb_to_idx.get(ck)
                    if oi is None:
                        oi = len(orb_sizes)
                        orb_to_idx[ck] = oi
                        orb_sizes.append(0)
                        orb_pairs.append([])
                    rgs_cache[pk] = oi
                row_i[j] = oi
                pair_mat[j][i] = oi
                if i == j:
                    orb_sizes[oi] += 1
                    orb_pairs[oi].append((i, i))
                else:
                    orb_sizes[oi] += 2
                    orb_pairs[oi].append((i, j))
                    orb_pairs[oi].append((j, i))

        n_orb = len(orb_sizes)
        assert n_orb == expected_orbs[fam], f"{fam} orbit count {n_orb} != {expected_orbs[fam]}"
        assert sum(orb_sizes) == dim * dim

        # Accumulate exact G-averaged orbit weights from raw integer vectors v_j in Z^{343}!
        terms = cert["sos_terms"][fam]
        w_fam_sc = [0] * n_orb
        for v_vec in terms:
            assert len(v_vec) == dim
            v_int = [int(x) for x in v_vec]
            for o in range(n_orb):
                s_ov = 0
                for r, c in orb_pairs[o]:
                    vr = v_int[r]
                    if vr != 0:
                        vc = v_int[c]
                        if vc != 0:
                            s_ov += vr * vc
                num = g_ord * s_ov
                os_o = orb_sizes[o]
                assert num % os_o == 0, f"Non-integral G-average ({fam} orbit {o})"
                w_fam_sc[o] += mult_g * (num // os_o)
            total_terms += 1

        # Accumulate S5 and D4_sym_2 into s5_scaled and d4_scaled
        for gid, col5 in enumerate(orbits5):
            acc_s = 0
            acc_d = 0
            for r0, r1, r2, v3, v4 in TRIPLES60:
                c01 = col5[EDGE5_IDX[(r0, r1)]]
                c02 = col5[EDGE5_IDX[(r0, r2)]]
                c12 = col5[EDGE5_IDX[(r1, r2)]]
                if fam == "bi":
                    if not ((c01 == c02 and c01 != c12) or (c01 == c12 and c01 != c02) or (c02 == c12 and c02 != c01)):
                        continue
                    if c01 == c02:
                        q0, q1, q2, cA, cB = r0, r1, r2, c01, c12
                    elif c01 == c12:
                        q0, q1, q2, cA, cB = r1, r0, r2, c01, c02
                    else:
                        q0, q1, q2, cA, cB = r2, r0, r1, c02, c01
                    r0, r1, r2 = q0, q1, q2
                    mp = [0] * M
                    nxt = 2
                    for x in range(M):
                        if x == cA:
                            mp[x] = 0
                        elif x == cB:
                            mp[x] = 1
                        else:
                            mp[x] = nxt
                            nxt += 1
                else:
                    if not (c01 != c02 and c01 != c12 and c02 != c12):
                        continue
                    mp = [0] * M
                    nxt = 3
                    for x in range(M):
                        if x == c01:
                            mp[x] = 0
                        elif x == c02:
                            mp[x] = 1
                        elif x == c12:
                            mp[x] = 2
                        else:
                            mp[x] = nxt
                            nxt += 1
                i1 = fidx[(mp[col5[EDGE5_IDX[(r0, v3)]]], mp[col5[EDGE5_IDX[(r1, v3)]]], mp[col5[EDGE5_IDX[(r2, v3)]]])]
                i2 = fidx[(mp[col5[EDGE5_IDX[(r0, v4)]]], mp[col5[EDGE5_IDX[(r1, v4)]]], mp[col5[EDGE5_IDX[(r2, v4)]]])]
                acc_s += w_fam_sc[pair_mat[i1][i2]]
                acc_d += w_fam_sc[pair_mat[i1][i1]] + w_fam_sc[pair_mat[i2][i2]]
            s5_scaled[gid] += acc_s
            d4_scaled[gid] += acc_d

        fam_pair_mat[fam] = pair_mat
        fam_w_scaled[fam] = w_fam_sc
        print(
            f"  [PASS] {fam:4s}: {n_orb:3d} pair orbits, {len(terms):2d} raw Z^343 SOS vectors -> exact G-avg weights verified",
            flush=True,
        )

    assert total_terms == int(cert["n_sos_terms"]) == 64
    d4_max = max(Fraction(0), max(Fraction(x, L_lcm * D_v * D_v) for x in d4_scaled))
    assert d4_max == Fraction(int(cert["d4_max_num"]), int(cert["d4_max_den"]))
    print(f"  [PASS] Total {total_terms} SOS terms reconstructed from scratch in pure int ({time.time() - t0:.2f}s)", flush=True)
    return fam_pair_mat, fam_w_scaled, s5_scaled, d4_scaled


def enumerate_dedup_stars_domino(a5, maps, pat2, pat3):
    forb2, p3_by_w = build_domino_filters(a5, pat2, pat3)
    u_cols = maps[0][2]
    f01, f02, f03, f04 = forb2[0][1], forb2[0][2], forb2[0][3], forb2[0][4]
    f12, f13, f14 = forb2[1][2], forb2[1][3], forb2[1][4]
    f23, f24 = forb2[2][3], forb2[2][4]
    f34 = forb2[3][4]
    p3_2 = p3_by_w[2]
    p3_3 = p3_by_w[3]
    p3_4 = p3_by_w[4]

    single_aut = (len(maps) == 1)
    seen = None if single_aut else set()
    gid_exts = []
    n_ub = 0

    lim0 = min(M, u_cols + 1)
    for c0 in range(lim0):
        u1 = u_cols + 1 if c0 == u_cols else u_cols
        lim1_mask = (1 << min(M, u1 + 1)) - 1
        m1 = (127 ^ f01[c0]) & lim1_mask
        f02_0, f03_0, f04_0 = f02[c0], f03[c0], f04[c0]
        b0 = 1 << c0
        t1m = m1
        while t1m:
            lb1 = t1m & -t1m
            c1 = lb1.bit_length() - 1
            t1m ^= lb1
            u2 = u1 + 1 if c1 == u1 else u1
            lim2_mask = (1 << min(M, u2 + 1)) - 1
            m2 = (127 ^ (f02_0 | f12[c1])) & lim2_mask
            b01 = b0 | lb1
            if c0 != c1 and p3_2:
                for _pu, _pv, used in p3_2:
                    if not (used & b01):
                        m2 &= (used | b01)
            if not m2:
                continue
            f13_1, f14_1 = f03_0 | f13[c1], f04_0 | f14[c1]
            c_arr_01 = (c0, c1)
            t2m = m2
            while t2m:
                lb2 = t2m & -t2m
                c2 = lb2.bit_length() - 1
                t2m ^= lb2
                u3 = u2 + 1 if c2 == u2 else u2
                lim3_mask = (1 << min(M, u3 + 1)) - 1
                m3 = (127 ^ (f13_1 | f23[c2])) & lim3_mask
                if p3_3:
                    c_arr = (c0, c1, c2)
                    b_arr = (b0, lb1, lb2)
                    for pu, pv, used in p3_3:
                        if c_arr[pu] != c_arr[pv]:
                            bm = b_arr[pu] | b_arr[pv]
                            if not (used & bm):
                                m3 &= (used | bm)
                if not m3:
                    continue
                f24_2 = f14_1 | f24[c2]
                t3m = m3
                while t3m:
                    lb3 = t3m & -t3m
                    c3 = lb3.bit_length() - 1
                    t3m ^= lb3
                    u4 = u3 + 1 if c3 == u3 else u3
                    lim4_mask = (1 << min(M, u4 + 1)) - 1
                    m4 = (127 ^ (f24_2 | f34[c3])) & lim4_mask
                    if p3_4:
                        c_arr4 = (c0, c1, c2, c3)
                        b_arr4 = (b0, lb1, lb2, lb3)
                        for pu, pv, used in p3_4:
                            if c_arr4[pu] != c_arr4[pv]:
                                bm = b_arr4[pu] | b_arr4[pv]
                                if not (used & bm):
                                    m4 &= (used | bm)
                    if not m4:
                        continue
                    t4m = m4
                    while t4m:
                        lb4 = t4m & -t4m
                        c4 = lb4.bit_length() - 1
                        t4m ^= lb4
                        n_ub += 1
                        if single_aut:
                            gid_exts.append((c0, c1, c2, c3, c4))
                        else:
                            st = (c0, c1, c2, c3, c4)
                            best = st
                            for tau, mp, _ in maps:
                                raw = (st[tau[0]], st[tau[1]], st[tau[2]], st[tau[3]], st[tau[4]])
                                rem = []
                                nu = u_cols
                                umap = None
                                for rc in raw:
                                    if rc < u_cols:
                                        rem.append(mp[rc])
                                    else:
                                        if umap is None:
                                            umap = {}
                                        mv = umap.get(rc)
                                        if mv is None:
                                            mv = nu
                                            umap[rc] = mv
                                            nu += 1
                                        rem.append(mv)
                                cand = tuple(rem)
                                if cand < best:
                                    best = cand
                            if best not in seen:
                                seen.add(best)
                                gid_exts.append(best)
    return gid_exts, n_ub


def stage3_crosscheck_pruner(adjs5, aut5_maps, sub6, pat2, pat3):
    t0 = time.time()
    print("\n[3/5] Cross-Checking Domino Pruner & Aut(K_5) Dedup vs Exhaustive 7^5 = 16,807 Brute-Force", flush=True)
    by_u = {}
    for gid, maps in enumerate(aut5_maps):
        uc = maps[0][2]
        if uc not in by_u:
            by_u[uc] = gid
    test_gids = [by_u[u] for u in sorted(by_u)]
    # Add one extra high-symmetry gid
    for gid, maps in enumerate(aut5_maps):
        if len(maps) >= 12 and gid not in test_gids:
            test_gids.append(gid)
            break

    for gid in test_gids:
        a5 = adjs5[gid]
        maps = aut5_maps[gid]
        u_cols = maps[0][2]
        # Exhaustive brute-force over all 7^5 = 16,807 stars
        bf_all = set()
        adj6 = [row + [-1] for row in a5] + [[-1] * 6]
        for st in itertools.product(range(M), repeat=5):
            for i in range(5):
                adj6[i][5] = adj6[5][i] = st[i]
            if not has_rainbow_domino(adj6, sub6):
                bf_all.add(st)

        # Canonicalize brute-force set mod Aut(K_5) x S_{7 - u_cols}
        bf_canon = set()
        for st in bf_all:
            best = None
            for tau, mp, _ in maps:
                raw = (st[tau[0]], st[tau[1]], st[tau[2]], st[tau[3]], st[tau[4]])
                rem = []
                nu = u_cols
                umap = {}
                for rc in raw:
                    if rc < u_cols:
                        rem.append(mp[rc])
                    else:
                        mv = umap.get(rc)
                        if mv is None:
                            mv = nu
                            umap[rc] = mv
                            nu += 1
                        rem.append(mv)
                cand = tuple(rem)
                if best is None or cand < best:
                    best = cand
            bf_canon.add(best)

        dd_list, _n_ub = enumerate_dedup_stars_domino(a5, maps, pat2, pat3)
        dd_set = set(dd_list)
        assert len(dd_set) == len(dd_list)
        assert dd_set == bf_canon, f"Pruner mismatch at gid={gid} (u={u_cols}): {len(dd_set)} vs {len(bf_canon)}"

        # Check exact orbit expansion covers bf_all
        expanded = set()
        unused_perms = list(itertools.permutations(range(u_cols, M)))
        for st in dd_list:
            for tau, mp, _ in maps:
                inv_mp = [0] * u_cols
                for oc in range(u_cols):
                    inv_mp[mp[oc]] = oc
                for up in unused_perms:
                    raw = [0] * 5
                    for pos in range(5):
                        rc = st[pos]
                        raw[tau[pos]] = inv_mp[rc] if rc < u_cols else up[rc - u_cols]
                    expanded.add(tuple(raw))
        assert expanded == bf_all, f"Orbit expansion mismatch at gid={gid}"
    print(f"  [PASS] {len(test_gids)}/{len(test_gids)} gids (ALL u_cols in 1..7) exact match vs 7^5 brute-force ({time.time() - t0:.2f}s)", flush=True)


def direct_uncached_eval_ext(a5, st, orb5_idx, W_scaled, s5_neg):
    adj6 = [row + [st[i]] for i, row in enumerate(a5)] + [list(st) + [-1]]
    total = 0
    for x in range(6):
        v5 = [i for i in range(6) if i != x]
        sub5 = [[adj6[v5[i]][v5[j]] for j in range(5)] for i in range(5)]
        gt, maps = canon5_full(sub5)
        seq0, mp, uc = maps[0]
        gx = orb5_idx[gt]
        wg = W_scaled[gx]
        for p in range(5):
            raw_c = adj6[v5[seq0[p]]][x]
            cc = mp[raw_c] if mp[raw_c] != -1 else uc
            total += wg[p][cc]
        total += s5_neg[gx]
    return total


def stage4_exhaustive_pure_int(adjs5, orb5_idx, aut5_maps, W_canon_num, s5_scaled, pat2, pat3, cert):
    t0 = time.time()
    print("\n[4/5] Pure-Integer Verification of ALL 6,457,636 Aut(K_5)-Deduped Domino-Free K_6 Extensions", flush=True)
    mult_y = int(cert["mult_y"])
    mult_s = int(cert["mult_s"])
    L_tot = int(cert["L_tot"])
    D_y = int(cert["D_y"])
    D_v = int(cert["D_v"])
    L_lcm = int(cert["L_lcm"])
    assert L_tot == math.lcm(42 * D_y, 6 * L_lcm * D_v * D_v)
    assert mult_y == L_tot // (42 * D_y)
    assert mult_s == L_tot // (6 * L_lcm * D_v * D_v)

    W_scaled = [[[mult_y * val for val in row] for row in wg] for wg in W_canon_num]
    s5_neg = [-mult_s * val for val in s5_scaled]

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
        gid_exts, n_ub = enumerate_dedup_stars_domino(a5, aut5_maps[gid], pat2, pat3)
        total_ub += n_ub
        if not gid_exts:
            continue
        m_ext = len(gid_exts)
        total_dedup += m_ext

        # x = 5 contribution (W_scaled + s5_neg)
        w0, w1, w2, w3, w4 = W_scaled[gid]
        sn_g = s5_neg[gid]
        g_vals = [w0[st[0]] + w1[st[1]] + w2[st[2]] + w3[st[3]] + w4[st[4]] + sn_g for st in gid_exts]

        # x = 0..4 contributions via (gid, x, star_4) buckets + first-appearance canon5 cache
        for x in range(5):
            v0, v1, v2, v3 = (v for v in range(5) if v != x)
            e01, e02, e03 = a5[v0][v1], a5[v0][v2], a5[v0][v3]
            e12, e13, e23 = a5[v1][v2], a5[v1][v3], a5[v2][v3]
            x_e = (a5[v0][x], a5[v1][x], a5[v2][x], a5[v3][x])
            buckets = defaultdict(list)
            for li, st in enumerate(gid_exts):
                buckets[(st[v0], st[v1], st[v2], st[v3])].append((li, st[x]))

            mp0 = [-1] * M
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
                    r04 = nxt; mp[c0] = nxt; nxt += 1
                r14 = mp[c1]
                if r14 == -1:
                    r14 = nxt; mp[c1] = nxt; nxt += 1
                r24 = mp[c2]
                if r24 == -1:
                    r24 = nxt; mp[c2] = nxt; nxt += 1
                r34 = mp[c3]
                if r34 == -1:
                    r34 = nxt; mp[c3] = nxt; nxt += 1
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
                wg_x = W_scaled[gx_r]
                base_sum = s5_neg[gx_r]
                for p in range(5):
                    sp = seq0_r[p]
                    if sp != 4:
                        mc = mp[x_e[sp]]
                        cc = mp_r[mc] if mc != -1 else uc_r
                        base_sum += wg_x[p][cc]
                w_p5 = wg_x[p5_pos_r]
                w_p5_g = [base_sum + w_p5[mp_r[mp[c]] if mp[c] != -1 else uc_r] for c in range(M)]
                for li, sx in items:
                    g_vals[li] += w_p5_g[sx]

        if gid % gid_step == 0:
            for li in sorted({0, m_ext // 2, m_ext - 1}):
                d_val = direct_uncached_eval_ext(a5, gid_exts[li], orb5_idx, W_scaled, s5_neg)
                assert d_val == g_vals[li], f"Direct mismatch at gid={gid} li={li}"
                spot_checked += 1

        for li, gv in enumerate(g_vals):
            if gv <= 0:
                violators += 1
            if g_min is None or gv < g_min:
                g_min = gv
                min_witnesses = [(gid, gid_exts[li], gv)]
            elif gv == g_min and len(min_witnesses) < 16:
                min_witnesses.append((gid, gid_exts[li], gv))

    for w_gid, w_st, w_gv in min_witnesses:
        d_val = direct_uncached_eval_ext(adjs5[w_gid], w_st, orb5_idx, W_scaled, s5_neg)
        assert d_val == w_gv, f"Minimizer audit failed at gid={w_gid}"
        spot_checked += 1

    assert total_ub == int(cert["n_exts_ub"]) == 8291384
    assert total_dedup == int(cert["n_exts_dedup"]) == 6457636
    assert violators == 0, f"Found {violators} violators!"
    assert g_min == int(cert["g_min_int"]) and g_min > 0

    print(
        f"  [PASS] Enumerated & verified ALL {total_dedup:,d} Aut(K_5)-deduped ({total_ub:,d} unused-color-broken) "
        f"Domino-free K_6 extensions: g_min_int = +{g_min:,d} (0 violators, {len(min_witnesses)} minimizers), "
        f"{len(canon5_cache):,d} e10 keys cached, {spot_checked} uncached 120-perm full-Aut direct audits [0 mismatches] "
        f"({time.time() - t0:.2f}s)",
        flush=True,
    )
    return g_min


def stage5_audits_and_thresholds(g_min, adjs5, orb5_idx, rid_of, W_canon_num, beta_int, fam_pair_mat, fam_w_scaled, s5_scaled, d4_scaled, cert):
    t0 = time.time()
    print("\n[5/5] Adversarial Finite-Graph Exact Fraction Audits & Sharp Thresholds", flush=True)
    D_y = int(cert["D_y"])
    D_v = int(cert["D_v"])
    L_lcm = int(cert["L_lcm"])
    L_tot = int(cert["L_tot"])
    fams = list(cert["fams"])

    mu = Fraction(g_min, L_tot)
    beta_vec = [Fraction(b, 7 * D_y) for b in beta_int]
    d4_vec = [Fraction(d, L_lcm * D_v * D_v) for d in d4_scaled]
    beta_max = max(Fraction(0), max(beta_vec))
    d4_max = max(Fraction(0), max(d4_vec))
    w_min_abs = min(0, min(val for wg in W_canon_num for row in wg for val in row))
    a_min_lb = Fraction(30 * w_min_abs, 42 * D_y)
    s_max_ub = max(Fraction(0), max(Fraction(x, L_lcm * D_v * D_v) for x in s5_scaled))
    c_bad = s_max_ub - a_min_lb

    assert mu == Fraction(int(cert["mu_num"]), int(cert["mu_den"]))
    assert beta_max == Fraction(int(cert["beta_max_num"]), int(cert["beta_max_den"]))
    assert d4_max == Fraction(int(cert["d4_max_num"]), int(cert["d4_max_den"]))
    assert c_bad == Fraction(int(cert["c_bad_num"]), int(cert["c_bad_den"]))

    # Verify sharp t_0 = 4,664 (n_0 = 32,649) and failure at t = 4,663!
    t0_exact = int(cert["t0_exact"])
    n0_exact = int(cert["n0_exact"])
    assert t0_exact == 4664 and n0_exact == 7 * t0_exact + 1 == 32649
    rhs_t0 = beta_max / (n0_exact - 5) + d4_max / (2 * (n0_exact - 4))
    rhs_prev = beta_max / (7 * (t0_exact - 1) - 4) + d4_max / (2 * (7 * (t0_exact - 1) - 3))
    assert rhs_t0 < mu and mu <= rhs_prev
    rho_t0 = (mu - rhs_t0) / (mu + c_bad)
    rho_asymp = mu / (mu + c_bad)
    assert rho_t0 == Fraction(int(cert["rho_t0_num"]), int(cert["rho_t0_den"])) and rho_t0 > 0
    assert rho_asymp == Fraction(int(cert["rho_asymp_num"]), int(cert["rho_asymp_den"])) and rho_asymp > 0

    # Adversarial exact Fraction identity audits on 4 balanced 7-colorings
    col8_f23 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    col8_poly = [[-1] * 8 for _ in range(8)]
    for i in range(7):
        for j in range(i + 1, 7):
            col8_poly[i][j] = col8_poly[j][i] = (i + j) % 7
        col8_poly[i][7] = col8_poly[7][i] = (2 * i) % 7
    col15_cyc = [[(min((v - u) % 15, (u - v) % 15) - 1) if u != v else -1 for v in range(15)] for u in range(15)]
    col22_poly = [[-1] * 22 for _ in range(22)]
    for i in range(21):
        for j in range(i + 1, 21):
            col22_poly[i][j] = col22_poly[j][i] = (i + j) % 7
        col22_poly[i][21] = col22_poly[21][i] = (2 * i) % 7

    c5_cache = {}
    def get_c5(a5):
        mp0 = [-1] * M
        nxt0 = 0
        key = 0
        fe = []
        for u, v in EDGES5:
            mc = mp0[a5[u][v]]
            if mc == -1:
                mc = nxt0; mp0[a5[u][v]] = nxt0; nxt0 += 1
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
        g_map = [mp_r[mp0[c]] if mp0[c] != -1 else uc_r for c in range(M)]
        return gx, seq0, g_map

    W_full_by_fam = {
        fam: [[fam_w_scaled[fam][fam_pair_mat[fam][r][c]] for c in range(M * M * M)] for r in range(M * M * M)]
        for fam in fams
    }

    audit_graphs = [
        ("K_8 (F_2^3, t=1)", 8, 1, col8_f23),
        ("K_8 (Poly Z_7, t=1)", 8, 1, col8_poly),
        ("K_15 (Cyclic, t=2)", 15, 2, col15_cyc),
        ("K_22 (Poly Z_21, t=3)", 22, 3, col22_poly),
    ]
    n5 = len(adjs5)
    for label, n, t_val, col in audit_graphs:
        for u in range(n):
            degs = [0] * M
            for v in range(n):
                if v != u:
                    c = col[u][v]
                    assert 0 <= c < M and col[v][u] == c
                    degs[c] += 1
            assert degs == [t_val] * M
        n_c6 = math.comb(n, 6)
        n_c5 = math.comb(n, 5)
        p5_cnt = [0] * n5
        for sub in itertools.combinations(range(n), 5):
            a5 = [[col[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            gx, _, _ = get_c5(a5)
            p5_cnt[gx] += 1
        assert sum(p5_cnt) == n_c5

        lhs_bal_int = 0
        for sub in itertools.combinations(range(n), 6):
            for xi in range(6):
                x = sub[xi]
                v5 = [sub[i] for i in range(6) if i != xi]
                a5 = [[col[v5[i]][v5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
                gx, seq0, g_map = get_c5(a5)
                wt = W_canon_num[gx]
                for p in range(5):
                    lhs_bal_int += wt[p][g_map[col[v5[seq0[p]]][x]]]
        lhs_bal = Fraction(lhs_bal_int, 42 * D_y * n_c6)
        rhs_bal = sum(Fraction(p5_cnt[gid], n_c5) * beta_vec[gid] / (n - 5) for gid in range(n5) if p5_cnt[gid])
        assert lhs_bal == rhs_bal

        lhs_s5 = Fraction(sum(p5_cnt[gid] * s5_scaled[gid] for gid in range(n5) if p5_cnt[gid]), L_lcm * D_v * D_v)
        lhs_d4 = sum(p5_cnt[gid] * d4_vec[gid] for gid in range(n5) if p5_cnt[gid])
        lhs_psd = lhs_s5 + lhs_d4 / (2 * (n - 4))

        rhs_psd_int = 0
        for r0, r1, r2 in itertools.permutations(range(n), 3):
            c01, c02, c12 = col[r0][r1], col[r0][r2], col[r1][r2]
            if (c01 == c02 or c01 == c12 or c02 == c12) and not (c01 == c02 == c12):
                fam = "bi"
                if c01 == c02:
                    q0, q1, q2, cA, cB = r0, r1, r2, c01, c12
                elif c01 == c12:
                    q0, q1, q2, cA, cB = r1, r0, r2, c01, c02
                else:
                    q0, q1, q2, cA, cB = r2, r0, r1, c02, c01
                r0, r1, r2 = q0, q1, q2
                mp = [0] * M
                nxt = 2
                for x in range(M):
                    if x == cA: mp[x] = 0
                    elif x == cB: mp[x] = 1
                    else: mp[x] = nxt; nxt += 1
            elif c01 != c02 and c01 != c12 and c02 != c12:
                fam = "rain"
                mp = [0] * M
                nxt = 3
                for x in range(M):
                    if x == c01: mp[x] = 0
                    elif x == c02: mp[x] = 1
                    elif x == c12: mp[x] = 2
                    else: mp[x] = nxt; nxt += 1
            else:
                continue
            cnt_f = defaultdict(int)
            for x in range(n):
                if x != r0 and x != r1 and x != r2:
                    cnt_f[(mp[col[r0][x]] * 7 + mp[col[r1][x]]) * 7 + mp[col[r2][x]]] += 1
            Wf = W_full_by_fam[fam]
            items = list(cnt_f.items())
            q_val = 0
            for f1, c1 in items:
                wf1 = Wf[f1]
                for f2, c2 in items:
                    q_val += c1 * c2 * wf1[f2]
            assert q_val >= 0
            rhs_psd_int += q_val
        rhs_psd = Fraction(rhs_psd_int, 2 * L_lcm * D_v * D_v)
        assert lhs_psd == rhs_psd and lhs_psd >= 0
        avg_comb = lhs_bal - lhs_s5 / n_c5
        bound_n = beta_max / (n - 5) + d4_max / (2 * (n - 4))
        assert avg_comb <= bound_n
        print(
            f"  [PASS] {label:22s}: bal diff=0, PSD diff=0 (>=0: {_fmt_frac(lhs_psd / n_c5, 6)}), "
            f"avg={_fmt_frac(avg_comb, 6)} <= rhs={_fmt_frac(bound_n, 6)}",
            flush=True,
        )

    print(f"\n  mu       = {mu} = {_fmt_frac(mu, 10)}", flush=True)
    print(f"  beta_max = {beta_max} = {_fmt_frac(beta_max, 8)}", flush=True)
    print(f"  d4_max   = {d4_max} = {_fmt_frac(d4_max, 8)}", flush=True)
    print(f"  c_bad    = {c_bad} = {_fmt_frac(c_bad, 6)}", flush=True)
    print(f"  EXACT SHARP THRESHOLD: t_0 = {t0_exact:,d} (n_0 = {n0_exact:,d}); strictly fails at t = {t0_exact - 1:,d}", flush=True)
    print(f"  Asymptotic rainbow-Domino 6-subset density: rho_inf >= {rho_asymp} ({_fmt_frac(rho_asymp * 100, 6)}%)", flush=True)
    print(f"  [PASS] Stage 5 complete ({time.time() - t0:.2f}s)", flush=True)


def main():
    t_start = time.time()
    print("[Zero-Float Exact Verifier: UNCONDITIONAL Flag6 + Flag5-v3-PSD Proof of Domino (m = 7)]", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert int(cert["m"]) == M
    assert cert["fams"] == ["bi", "rain"]
    y_orb_int = [int(v) for v in cert["y_orb_int"]]

    sub6, pat2, pat3 = compile_domino()
    orbits5, adjs5, orb5_idx, aut5_maps, rid_of, W_canon_num, beta_int = stage1_reconstruct_k5_and_rows(y_orb_int)
    fam_pair_mat, fam_w_scaled, s5_scaled, d4_scaled = stage2_reconstruct_sos(orbits5, cert)
    stage3_crosscheck_pruner(adjs5, aut5_maps, sub6, pat2, pat3)
    g_min = stage4_exhaustive_pure_int(adjs5, orb5_idx, aut5_maps, W_canon_num, s5_scaled, pat2, pat3, cert)
    stage5_audits_and_thresholds(
        g_min, adjs5, orb5_idx, rid_of, W_canon_num, beta_int,
        fam_pair_mat, fam_w_scaled, s5_scaled, d4_scaled, cert,
    )
    print(
        f"\nUNCONDITIONAL DOMINO (m = 7, e = 7) VERIFIED IN PURE INT/FRACTION (0 FLOATS, 0 THIRD-PARTY DEPS) "
        f"IN {time.time() - t_start:.2f}s!",
        flush=True,
    )


if __name__ == "__main__":
    main()
