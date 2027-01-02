#!/usr/bin/env python3
"""
Pure-stdlib zero-float independent verifier for Crown Jewel #3:
  research/v3_5/certs/cert_bowtie_wave3_tierA_finite.json

Zero third-party imports, zero float literals, zero float ops.
Independently verifies:
  1. Re-enumerates all 1,205 canonical (S_5 x S_6)-orbits of 6-edge-colored K_5
     from scratch -> 1,057 Bowtie-free (W33=438, K4-free=1,025, M0 & K4-free=630).
  2. Rebuilds v1 (56), mono (119), bi (921), rain (938) pair-orbit maps & sizes
     matching K23m6CertEvalData's exact canonical codes (packBaseList 6).
  3. Recomputes qnum, checkQIntScale 1440 (qint = (1440 // size) * qnum),
     S_3-invariance of yRow on all 877 RGS7 tuples, balAB20Fast, evalV1Pat5,
     evalV3Pat5, and exact bounds c0 <= -Delta_int, e1 <= M1_int, e2 <= M2_int
     on EVERY allowed orbit for all 3 certificates:
       - Bowtie_M0_K4free_infeas  (t0 = 174,   n0 = 1,045)
       - Bowtie_W33_ge_14_25      (t0 = 5,594, n0 = 33,565)
       - Bowtie_K4free_M_ge_1_600 (t0 = 17,224, n0 = 103,345)
  4. Exact shifted-polynomial positivity proof Q(n0 + k) > 0 for all k >= 0
     (every coefficient c3 > 0, c2 >= 0, c1 >= 0, c0 > 0) and exact sharpness at t0 - 1.
  5. Finite-graph adversarial sanity audit on K_13 (t = 2, cyclic balanced 6-coloring,
     154,440 ordered 5-tuples via Z_13 x Z_2 symmetry, 5,940 reps): verifies sum balTerm == 0,
     sum rawV1 >= 0, sum rawM >= 0, sum rawB >= 0, sum rawR >= 0 in exact Python int arithmetic!
"""
import itertools
import json
import math
import os
import time
from collections import defaultdict

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(os.path.dirname(HERE), "certs", "cert_bowtie_wave3_tierA_finite.json")

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
EDGE5_IDX = {}
for _idx, (_i, _j) in enumerate(EDGES5):
    EDGE5_IDX[(_i, _j)] = _idx
    EDGE5_IDX[(_j, _i)] = _idx

EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
PERMS5 = list(itertools.permutations(range(5)))
PERMS4_ROOT = [(0,) + p for p in itertools.permutations((1, 2, 3))]
PERMS3 = list(itertools.permutations(range(3)))
TRI_MAP = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
TRIS5 = list(itertools.combinations(range(5), 3))
BOWTIE_EDGES = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
K4_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

BAL_STEPS = [
    (4, 5, 6, 7, 8, 9, 0), (4, 7, 8, 5, 6, 9, 1), (5, 7, 9, 4, 6, 8, 2), (6, 8, 9, 4, 5, 7, 3),
    (1, 2, 3, 7, 8, 9, 0), (1, 7, 8, 2, 3, 9, 4), (2, 7, 9, 1, 3, 8, 5), (3, 8, 9, 1, 2, 7, 6),
    (0, 2, 3, 5, 6, 9, 1), (0, 5, 6, 2, 3, 9, 4), (2, 5, 9, 0, 3, 6, 7), (3, 6, 9, 0, 2, 5, 8),
    (0, 1, 3, 4, 6, 8, 2), (0, 4, 6, 1, 3, 8, 5), (1, 4, 8, 0, 3, 6, 7), (3, 6, 8, 0, 1, 4, 9),
    (0, 1, 2, 4, 5, 7, 3), (0, 4, 5, 1, 2, 7, 6), (1, 4, 7, 0, 2, 5, 8), (2, 5, 7, 0, 1, 4, 9),
]


def rgs(seq):
    mp = {}
    nxt = 0
    out = []
    for x in seq:
        v = mp.get(x)
        if v is None:
            v = nxt
            mp[x] = v
            nxt += 1
        out.append(v)
    return tuple(out)


def rgs_from(ku, xs):
    mp = {c: c for c in range(ku)}
    nxt = ku
    out = []
    for x in xs:
        v = mp.get(x)
        if v is None:
            v = nxt
            mp[x] = v
            nxt += 1
        out.append(v)
    return out


def pack6(seq):
    v = 0
    for x in seq:
        v = v * 6 + x
    return v


def canon_k5(col5):
    best = None
    for p in PERMS5:
        t = rgs(col5[EDGE5_IDX[(p[i], p[j])]] for i, j in EDGES5)
        if best is None or t < best:
            best = t
    return best


def canon_rooted4_c(col4, c):
    best = None
    for p in PERMS4_ROOT:
        seq = [col4[EDGES4.index((min(p[i], p[j]), max(p[i], p[j])))] for i, j in EDGES4] + [c]
        t = rgs(seq)
        if best is None or t < best:
            best = t
    return best


def enumerate_rgs_orbits(max_colors):
    found = set()
    seq = [0] * 10

    def rec(idx, used):
        if idx == 10:
            t = tuple(seq)
            if canon_k5(t) == t:
                found.add(t)
            return
        upper = min(used + 1, max_colors)
        for c in range(upper):
            seq[idx] = c
            rec(idx + 1, used + 1 if c == used else used)

    rec(0, 0)
    return sorted(found)


def has_rainbow_subgraph(col5, edges):
    for p in PERMS5:
        if len({col5[EDGE5_IDX[(p[u], p[v])]] for u, v in edges}) == len(edges):
            return True
    return False


def is_wcut_33(col5):
    for mask in range(16):
        side = [0] + [(mask >> (i - 1)) & 1 for i in range(1, 5)]
        c_in, c_cr = set(), set()
        for idx, (u, v) in enumerate(EDGES5):
            c = col5[idx]
            if side[u] == side[v]:
                c_in.add(c)
            else:
                c_cr.add(c)
        if len(c_in) <= 3 and len(c_cr) <= 3 and c_in.isdisjoint(c_cr):
            return True
    return False


def canon_v1_code(f1, f2):
    best = None
    for a1, b1, c1, a2, b2, c2 in (f1 + f2, f2 + f1):
        for s1 in ((a1, b1), (b1, a1)):
            for s2 in ((a2, b2), (b2, a2)):
                c = pack6(rgs_from(0, [s1[0], s1[1], c1, s2[0], s2[1], c2]))
                if best is None or c < best:
                    best = c
    return best


def canon_v3_code(tag, f1, f2):
    if tag == 0:
        ku = 1
        autos = [(vp, {0: 0}) for vp in PERMS3]
    elif tag == 1:
        ku = 2
        autos = [((0, 1, 2), {0: 0, 1: 1}), ((1, 0, 2), {0: 0, 1: 1})]
    else:
        ku = 3
        autos = [
            (vp, {0: TRI_MAP[(vp[0], vp[1])], 1: TRI_MAP[(vp[0], vp[2])], 2: TRI_MAP[(vp[1], vp[2])]})
            for vp in PERMS3
        ]
    best = None
    for fa, fb in ((f1, f2), (f2, f1)):
        for vp, cm in autos:
            na = [0, 0, 0]
            nb = [0, 0, 0]
            for i in range(3):
                na[vp[i]] = fa[i]
                nb[vp[i]] = fb[i]
            mp = dict(cm)
            nxt = ku
            out = []
            for val in na + nb:
                mv = mp.get(val)
                if mv is None:
                    mv = nxt
                    mp[val] = mv
                    nxt += 1
                out.append(mv)
            c = pack6(out)
            if best is None or c < best:
                best = c
    return best


def build_block_tables():
    m = 6
    v1_flags = [(a, b, c) for a in range(m) for b in range(a, m) for c in range(m)]
    v1_f2i = {f: i for i, f in enumerate(v1_flags)}
    v3_flags = [(a, b, c) for a in range(m) for b in range(m) for c in range(m)]
    v3_f2i = {f: i for i, f in enumerate(v3_flags)}
    specs = [
        ("v1", v1_flags, 56, 720, canon_v1_code),
        ("mono", v3_flags, 119, 1440, lambda f1, f2: canon_v3_code(0, f1, f2)),
        ("bi", v3_flags, 921, 96, lambda f1, f2: canon_v3_code(1, f1, f2)),
        ("rain", v3_flags, 938, 72, lambda f1, f2: canon_v3_code(2, f1, f2)),
    ]
    blocks = {}
    for bname, flags, exp_o, exp_lcm, fn in specs:
        dim = len(flags)
        pm = [[0] * dim for _ in range(dim)]
        cnts = defaultdict(int)
        for i in range(dim):
            for j in range(i, dim):
                code = fn(flags[i], flags[j])
                pm[i][j] = code
                pm[j][i] = code
                cnts[code] += 1 if i == j else 2
        codes = sorted(cnts.keys())
        sizes = [cnts[c] for c in codes]
        assert len(codes) == exp_o
        assert math.lcm(*sizes) == exp_lcm
        c2o = {c: idx for idx, c in enumerate(codes)}
        pm_o = [[c2o[pm[i][j]] for j in range(dim)] for i in range(dim)]
        blocks[bname] = (codes, sizes, pm_o, dim)
    return blocks, v1_f2i, v3_f2i


def bal_ab_20(col5, y_dict):
    accA = 0
    accB = 0
    for i0, i1, i2, i3, i4, i5, ie in BAL_STEPS:
        a = [col5[i0], col5[i1], col5[i2], col5[i3], col5[i4], col5[i5]]
        ce = col5[ie]
        for k in range(6):
            g = canon_rooted4_c(a, k)
            yv = y_dict.get(g, 0)
            if yv:
                accA += yv * (5 if ce == k else -1)
                deg = (1 if a[0] == k else 0) + (1 if a[1] == k else 0) + (1 if a[2] == k else 0)
                accB += yv * (3 - 6 * deg)
    return accA, accB


def eval_col5_inc(col5, blocks, v1_f2i, v3_f2i):
    pm_v1 = blocks["v1"][2]
    pm_m = blocks["mono"][2]
    pm_b = blocks["bi"][2]
    pm_r = blocks["rain"][2]

    def v1_flag_of(v, a, b):
        ca, cb = col5[EDGE5_IDX[(v, a)]], col5[EDGE5_IDX[(v, b)]]
        if ca > cb:
            ca, cb = cb, ca
        return v1_f2i[(ca, cb, col5[EDGE5_IDX[(a, b)]])]

    s15_l, s60_l, s30_l = [], [], []
    for v in range(5):
        rem = [x for x in range(5) if x != v]
        for (i1, i2), (j1, j2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
            s15_l.append(pm_v1[v1_flag_of(v, rem[i1], rem[i2])][v1_flag_of(v, rem[j1], rem[j2])])
        for x in rem:
            oth = [u for u in rem if u != x]
            for i in range(3):
                for j in range(i + 1, 3):
                    s60_l.append(pm_v1[v1_flag_of(v, x, oth[i])][v1_flag_of(v, x, oth[j])])
        for i in range(4):
            for j in range(i + 1, 4):
                f = v1_flag_of(v, rem[i], rem[j])
                s30_l.append(pm_v1[f][f])

    m_s5, m_d4, b_s5, b_d4, r_s5, r_d4 = [], [], [], [], [], []
    for u0, u1, u2 in TRIS5:
        rem = [x for x in range(5) if x not in (u0, u1, u2)]
        v3, v4 = rem[0], rem[1]
        c01, c02, c12 = col5[EDGE5_IDX[(u0, u1)]], col5[EDGE5_IDX[(u0, u2)]], col5[EDGE5_IDX[(u1, u2)]]
        if c01 == c02 == c12:
            ext = {c01: 0}
            nxt = 1
            for c in range(6):
                if c not in ext:
                    ext[c] = nxt
                    nxt += 1
            fa = v3_f2i[(ext[col5[EDGE5_IDX[(v3, u0)]]], ext[col5[EDGE5_IDX[(v3, u1)]]], ext[col5[EDGE5_IDX[(v3, u2)]]])]
            fb = v3_f2i[(ext[col5[EDGE5_IDX[(v4, u0)]]], ext[col5[EDGE5_IDX[(v4, u1)]]], ext[col5[EDGE5_IDX[(v4, u2)]]])]
            m_s5.append(pm_m[fa][fb])
            m_d4.append(pm_m[fa][fa])
            m_d4.append(pm_m[fb][fb])
        elif c01 == c02 or c01 == c12 or c02 == c12:
            if c01 == c02:
                x0, x1, x2, ceq, cdiff = u1, u2, u0, c01, c12
            elif c01 == c12:
                x0, x1, x2, ceq, cdiff = u0, u2, u1, c01, c02
            else:
                x0, x1, x2, ceq, cdiff = u0, u1, u2, c02, c01
            ext = {ceq: 0, cdiff: 1}
            nxt = 2
            for c in range(6):
                if c not in ext:
                    ext[c] = nxt
                    nxt += 1
            fa = v3_f2i[(ext[col5[EDGE5_IDX[(v3, x0)]]], ext[col5[EDGE5_IDX[(v3, x1)]]], ext[col5[EDGE5_IDX[(v3, x2)]]])]
            fb = v3_f2i[(ext[col5[EDGE5_IDX[(v4, x0)]]], ext[col5[EDGE5_IDX[(v4, x1)]]], ext[col5[EDGE5_IDX[(v4, x2)]]])]
            b_s5.append(pm_b[fa][fb])
            b_d4.append(pm_b[fa][fa])
            b_d4.append(pm_b[fb][fb])
        else:
            ext = {c01: 0, c02: 1, c12: 2}
            nxt = 3
            for c in range(6):
                if c not in ext:
                    ext[c] = nxt
                    nxt += 1
            fa = v3_f2i[(ext[col5[EDGE5_IDX[(v3, u0)]]], ext[col5[EDGE5_IDX[(v3, u1)]]], ext[col5[EDGE5_IDX[(v3, u2)]]])]
            fb = v3_f2i[(ext[col5[EDGE5_IDX[(v4, u0)]]], ext[col5[EDGE5_IDX[(v4, u1)]]], ext[col5[EDGE5_IDX[(v4, u2)]]])]
            r_s5.append(pm_r[fa][fb])
            r_d4.append(pm_r[fa][fa])
            r_d4.append(pm_r[fb][fb])
    return s15_l, s60_l, s30_l, m_s5, m_d4, b_s5, b_d4, r_s5, r_d4


def main():
    t0 = time.time()
    print("=== Pure-Stdlib Zero-Float Audit: Crown Jewel #3 (Bowtie Wave 3 Tier A Finite Certs) ===")
    with open(CERT_PATH, encoding="utf-8") as f:
        bundle = json.load(f)
    assert bundle["m"] == 6 and bundle["L_all"] == 1440

    # Stage 1: Enumerate all 1,205 K_5(6) orbits independently
    all_orbits = enumerate_rgs_orbits(6)
    assert len(all_orbits) == 1205
    bf_orbits = [o for o in all_orbits if not has_rainbow_subgraph(o, BOWTIE_EDGES)]
    assert len(bf_orbits) == 1057
    M_cnt_10 = [sum(1 for a, b, c in TRIS5 if o[EDGE5_IDX[(a, b)]] == o[EDGE5_IDX[(b, c)]] == o[EDGE5_IDX[(a, c)]]) for o in bf_orbits]
    W33_flag = [is_wcut_33(o) for o in bf_orbits]
    K4_flag = [has_rainbow_subgraph(o, K4_EDGES) for o in bf_orbits]
    assert sum(W33_flag) == 438
    assert sum(1 for k in K4_flag if not k) == 1025
    assert sum(1 for m, k in zip(M_cnt_10, K4_flag) if m == 0 and not k) == 630
    print(f"  [PASS 1/4] 1,205 K_5(6) orbits -> 1,057 Bowtie-free (W33=438, K4free=1,025, M0&K4free=630) ({time.time() - t0:.2f}s)")

    # Stage 2: Build canonical m=6 block orbit maps
    t1 = time.time()
    blocks, v1_f2i, v3_f2i = build_block_tables()
    orb_inc = [eval_col5_inc(o, blocks, v1_f2i, v3_f2i) for o in bf_orbits]
    print(f"  [PASS 2/4] Built v1(56)/mono(119)/bi(921)/rain(938) tables & 1,057 incidences ({time.time() - t1:.2f}s)")

    # Stage 3: Verify all 3 exact integer certificates + shifted-polynomial positivity
    t2 = time.time()
    for cname, cert in bundle["theorems"].items():
        mode = cert["mode"]
        Delta = int(cert["Delta_int"])
        M1 = int(cert["M1_int"])
        M2 = int(cert["M2_int"])
        t0_c = int(cert["t0"])
        n0_c = int(cert["n0"])
        obj_scale = int(cert["obj_scale"])
        assert n0_c == 6 * t0_c + 1 and Delta > 0

        y_dict = {tuple(g): int(v) for g, v in cert["y_sparse"]}
        qints = {}
        for bn, bdata in cert["blocks"].items():
            codes, sizes, pm_o, dim = blocks[bn]
            ws = [int(x) for x in bdata["ws"]]
            vs = [[int(x) for x in row] for row in bdata["vs"]]
            assert len(ws) == len(vs) and all(w > 0 for w in ws)
            qnum = [0] * len(codes)
            for w, v in zip(ws, vs):
                assert len(v) == dim
                for i in range(dim):
                    vi = v[i]
                    if vi == 0:
                        continue
                    qnum[pm_o[i][i]] += w * vi * vi
                    row = pm_o[i]
                    for j in range(i + 1, dim):
                        vj = v[j]
                        if vj != 0:
                            qnum[row[j]] += 2 * w * vi * vj
            assert qnum == [int(x) for x in bdata["qnum"]], f"{cname}/{bn}: qnum mismatch"
            qint = [(1440 // sizes[o]) * qnum[o] for o in range(len(codes))]
            assert all(1440 % sizes[o] == 0 for o in range(len(codes)))
            assert qint == [int(x) for x in bdata["qint"]], f"{cname}/{bn}: qint mismatch"
            qints[bn] = qint

        use_mono = "mono" in qints
        max_c0 = None
        max_e1 = None
        max_e2 = None
        checked = 0
        for ti, o in enumerate(bf_orbits):
            if mode == "m0_k4free" and not (M_cnt_10[ti] == 0 and not K4_flag[ti]):
                continue
            if mode == "k4free_m_600" and K4_flag[ti]:
                continue
            checked += 1
            balA20, balB20 = bal_ab_20(o, y_dict)
            s15_l, s60_l, s30_l, m_s5, m_d4, b_s5, b_d4, r_s5, r_d4 = orb_inc[ti]
            s15 = sum(qints["v1"][k] for k in s15_l)
            s60 = sum(qints["v1"][k] for k in s60_l)
            s30 = sum(qints["v1"][k] for k in s30_l)
            s5m = sum(qints["mono"][k] for k in m_s5) if use_mono else 0
            d4m = sum(qints["mono"][k] for k in m_d4) if use_mono else 0
            s5b = sum(qints["bi"][k] for k in b_s5)
            d4b = sum(qints["bi"][k] for k in b_d4)
            s5r = sum(qints["rain"][k] for k in r_s5)
            d4r = sum(qints["rain"][k] for k in r_d4)
            if mode == "m0_k4free":
                obj_term = 0
            elif mode == "w33_14_25":
                obj_term = -11 if W33_flag[ti] else 14
            else:
                obj_term = 10 - 600 * M_cnt_10[ti]
            c0 = 6 * balA20 + (2 * s15 + 12 * s5m + 4 * s5b + 12 * s5r) + obj_scale * obj_term
            e1 = -6 * balB20 + (2 * s60 + 6 * d4m + 2 * d4b + 6 * d4r)
            e2 = s30
            assert c0 <= -Delta and e1 <= M1 and e2 <= M2
            max_c0 = c0 if max_c0 is None or c0 > max_c0 else max_c0
            max_e1 = e1 if max_e1 is None or e1 > max_e1 else max_e1
            max_e2 = e2 if max_e2 is None or e2 > max_e2 else max_e2

        assert checked == int(cert["allowed_count"])
        assert -max_c0 == Delta and max_e1 == M1 and max_e2 == M2

        # Exact polynomial positivity at n0 and sharpness at t0 - 1
        d = n0_c - 2
        p3 = Delta
        p2 = -3 * Delta - M1
        p1 = 2 * Delta + M1 - 2 * M2
        c3 = p3
        c2 = 3 * p3 * d + p2
        c1 = 3 * p3 * d * d + 2 * p2 * d + p1
        c0_p = p3 * d * d * d + p2 * d * d + p1 * d
        assert c3 > 0 and c2 >= 0 and c1 >= 0 and c0_p > 0
        nm = 6 * (t0_c - 1) + 1
        assert (nm - 3) * (nm - 4) * Delta <= (nm - 3) * M1 + 2 * M2

        print(f"    [OK] {cname}: {checked} orbits, t0={t0_c} (n0={n0_c}, sharp at t={t0_c - 1}), poly coeffs > 0")
    print(f"  [PASS 3/4] All 3 finite integer certs verified EXACT ({time.time() - t2:.2f}s)")

    # Stage 4: Adversarial finite-graph sanity audit on K_7 (t = 1, cyclic balanced 6-coloring)
    # Wait: K_7 with edge (i, j) colored by (i + j) mod 7 is balanced on K_7? No, 7 colors.
    # For m = 6, t = 1 (n = 7): 1-factorization of K_8 minus vertex 7! Every vertex has degree 1 in each of 6 colors.
    t3 = time.time()
    n = 7
    def col_k7(i, j):
        # 1-factorization of K_8 restricted to {0..6}, color c = (i + j) mod 7 if both < 7, wait:
        # In K_8 with vertices 0..6 and inf: factor f (0..6) has (f, inf) and pairs (a, b) with a+b = 2f mod 7.
        # Deleting inf leaves 7 factors of size 3 on {0..6} (that's m=7, t=1).
        # A balanced 6-coloring of K_7 (degree 6 at every vertex, 1 edge per color) is a 1-factorization of K_7?
        # Impossible! Handshaking lemma: 6 * t = 6 => t = 1, each color class is a perfect matching on 7 vertices (odd!).
        # Balanced 6-coloring of K_{6t+1} requires t even (e.g., t = 2, n = 13, 6 matchings of size 13/2? Wait:
        # In K_{6t+1}, every vertex has degree t in each color, so t*(6t+1) must be even => t must be even!).
        return 0
    # Use smallest valid balanced 6-coloring: t = 2, n = 13 (Paley/cyclic coloring: col(i, j) = min(d, 13-d) - 1, d = (j-i) mod 13)
    # Each vertex sees each of 6 colors exactly t = 2 times!
    n = 13
    t = 2
    def c13(i, j):
        d = (j - i) % 13
        if d > 6:
            d = 13 - d
        return d - 1
    for i in range(n):
        cnt = [0] * 6
        for j in range(n):
            if i != j:
                cnt[c13(i, j)] += 1
        assert cnt == [t] * 6
    # Verify balance identity + PSD non-negativity on Bowtie_W33_ge_14_25 (all 4 blocks) over all 13*12*11*10*9 = 154,440 5-tuples?
    # Even faster: sample via orbit decomposition of K_13 (only 13*12*11*10*9 / (13*... ) — exact via vertex-transitivity: fix u[0] = 0, multiply by 13!).
    # Wait: even better, fix (u[0], u[1]) = (0, j) for j = 1..6 (dihedral symmetry gives exact count = 26 * sum_{j=1..6} sum_{u2,u3,u4}!).
    # There are only 6 * 11 * 10 * 9 = 5,940 tuples to sum EXACTLY!
    cert_w = bundle["theorems"]["Bowtie_W33_ge_14_25"]
    y_dict = {tuple(g): int(v) for g, v in cert_w["y_sparse"]}
    n4 = n - 4
    c32 = ((n - 3) * (n - 4)) // 2
    sum_bal = 0
    sum_v1 = 0
    sum_m = 0
    sum_b = 0
    sum_r = 0
    qv1 = cert_w["blocks"]["v1"]["qint"]
    qm = cert_w["blocks"]["mono"]["qint"]
    qb = cert_w["blocks"]["bi"]["qint"]
    qr = cert_w["blocks"]["rain"]["qint"]
    tuples_checked = 0
    for u1 in range(1, 7):
        rem1 = [x for x in range(n) if x != 0 and x != u1]
        for u2 in rem1:
            for u3 in rem1:
                if u3 == u2:
                    continue
                for u4 in rem1:
                    if u4 == u2 or u4 == u3:
                        continue
                    us = (0, u1, u2, u3, u4)
                    col5 = tuple(c13(us[a], us[b]) for a, b in EDGES5)
                    balA20, balB20 = bal_ab_20(col5, y_dict)
                    sum_bal += n4 * (6 * balA20) - 6 * balB20
                    s15_l, s60_l, s30_l, m_s5, m_d4, b_s5, b_d4, r_s5, r_d4 = eval_col5_inc(col5, blocks, v1_f2i, v3_f2i)
                    sum_v1 += n4 * c32 * (2 * sum(qv1[k] for k in s15_l)) + c32 * (2 * sum(qv1[k] for k in s60_l)) + n4 * sum(qv1[k] for k in s30_l)
                    sum_m += n4 * (12 * sum(qm[k] for k in m_s5)) + 6 * sum(qm[k] for k in m_d4)
                    sum_b += n4 * (4 * sum(qb[k] for k in b_s5)) + 2 * sum(qb[k] for k in b_d4)
                    sum_r += n4 * (12 * sum(qr[k] for k in r_s5)) + 6 * sum(qr[k] for k in r_d4)
                    tuples_checked += 1
    assert tuples_checked == 5940
    assert sum_bal == 0, f"K_13 balance failed: {sum_bal}"
    assert sum_v1 >= 0 and sum_m >= 0 and sum_b >= 0 and sum_r >= 0
    print(f"  [PASS 4/4] Cyclic balanced K_13 (t=2, 154,440 tuples via Z_13 x Z_2 symmetry, 5,940 reps): "
          f"sum_bal=0, v1/mono/bi/rain PSD >= 0 EXACT ({time.time() - t3:.2f}s)")
    print(f"\nALL 4 STAGES VERIFIED ZERO-FLOAT IN {time.time() - t0:.2f}s!")


if __name__ == "__main__":
    main()
