"""
100% Standalone, Zero-NumPy, Pure-Python Exact Integer/Fraction Independent Auditor
for all saved Erdős Problem #811 certificates in research/.

Re-enumerates all S_5 x S_m orbits of K_5 from scratch (independent of flag5_core.py),
reconstructs exact balance and PSD-cut tables using Python's exact int and fractions.Fraction,
and verifies every single allowed K_5 orbit inequality and exact finite threshold n_0!
"""
import itertools
import json
import math
import os
import time
from collections import defaultdict
from fractions import Fraction

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
E5_IDX = {}
for idx, (i, j) in enumerate(EDGES5):
    E5_IDX[(i, j)] = idx
    E5_IDX[(j, i)] = idx

EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
E4_IDX = {}
for idx, (i, j) in enumerate(EDGES4):
    E4_IDX[(i, j)] = idx
    E4_IDX[(j, i)] = idx

S5_EPERMS = [
    tuple(E5_IDX[(p[i], p[j])] for i, j in EDGES5)
    for p in itertools.permutations(range(5))
]
S3_R4_EPERMS = [
    tuple(E4_IDX[((0,) + p3)[i], ((0,) + p3)[j]] for i, j in EDGES4)
    for p3 in itertools.permutations([1, 2, 3])
]

TARGET_GRAPHS = {
    "K4_minus": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)],
    "C5":       [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],
    "House":    [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)],
    "K23":      [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],
}


def indep_mono_tri_count(col5):
    cnt = 0
    for i, j, k in itertools.combinations(range(5), 3):
        c1 = col5[E5_IDX[(i, j)]]
        c2 = col5[E5_IDX[(i, k)]]
        c3 = col5[E5_IDX[(j, k)]]
        if c1 == c2 == c3:
            cnt += 1
    return cnt


def indep_enumerate_orbits(m):
    seen = set()

    def gen(pos, max_c, cur):
        if pos == 10:
            best = tuple(cur)
            for pe in S5_EPERMS:
                mp = [-1] * m
                nxt = 0
                better = False
                worse = False
                out = [0] * 10
                for k in range(10):
                    c = cur[pe[k]]
                    v = mp[c]
                    if v == -1:
                        v = nxt
                        mp[c] = v
                        nxt += 1
                    if not better:
                        if v > best[k]:
                            worse = True
                            break
                        elif v < best[k]:
                            better = True
                    out[k] = v
                if better:
                    best = tuple(out)
            seen.add(best)
            return
        for c in range(max_c + 1):
            cur[pos] = c
            gen(pos + 1, max_c, cur)
        if max_c + 1 < m:
            cur[pos] = max_c + 1
            gen(pos + 1, max_c + 1, cur)

    cur = [0] * 10
    gen(1, 0, cur)
    return sorted(seen)


def indep_has_rainbow(col5, edges):
    nv = max(max(e) for e in edges) + 1
    ne = len(edges)
    if len(set(col5)) < ne:
        return False
    for perm in itertools.permutations(range(5), nv):
        seen = set()
        ok = True
        for u, v in edges:
            c = col5[E5_IDX[(perm[u], perm[v])]]
            if c in seen:
                ok = False
                break
            seen.add(c)
        if ok:
            return True
    return False


def canon_r4_c(col4, target_c):
    best = None
    for pe in S3_R4_EPERMS:
        mp = {}
        nxt = 0
        out = [0] * 7
        for k in range(6):
            c = col4[pe[k]]
            v = mp.get(c)
            if v is None:
                v = nxt
                mp[c] = v
                nxt += 1
            out[k] = v
        out[6] = mp.get(target_c, nxt)
        t = tuple(out)
        if best is None or t < best:
            best = t
    return best


def eval_balance_for_orbit(col5, m, y_by_gamma):
    """Exact integer (A_sum, B_sum) for a single K5 coloring col5 given dict {gamma_tuple: int_coeff}."""
    a_sum = 0
    b_sum = 0
    for v4 in range(5):
        rem = [v for v in range(5) if v != v4]
        for v0 in rem:
            others = [v for v in rem if v != v0]
            vs = [v0] + others
            col4 = tuple(col5[E5_IDX[(vs[i], vs[j])]] for i, j in EDGES4)
            deg_c = [0] * m
            for u in others:
                deg_c[col5[E5_IDX[(v0, u)]]] += 1
            c_edge = col5[E5_IDX[(v0, v4)]]
            for c in range(m):
                g = canon_r4_c(col4, c)
                yv = y_by_gamma.get(g, 0)
                if yv:
                    a_sum += yv * ((m if c_edge == c else 0) - 1)
                    b_sum += yv * (3 - m * deg_c[c])
    return a_sum, b_sum


def build_psd_q_exact(m, block_name, v_int):
    """
    Independently compute the EXACT Fraction matrix Q = avg_{g in G_block} (g v)(g v)^T
    by direct explicit group averaging over G_block (NOT using orbit canonicalization shortcuts!).
    This guarantees Q >= 0 literally by definition as an average of integer rank-1 squares!
    """
    if block_name == "v1":
        flags = [(a, b, c) for a in range(m) for b in range(a, m) for c in range(m)]
        f2i = {f: i for i, f in enumerate(flags)}
        dim = len(flags)
        assert len(v_int) == dim
        # Explicit S_m average!
        Q_num = [[0] * dim for _ in range(dim)]
        g_size = 0
        for pi in itertools.permutations(range(m)):
            g_size += 1
            gv = [0] * dim
            for idx, (a, b, c) in enumerate(flags):
                pa, pb, pc = pi[a], pi[b], pi[c]
                if pa > pb:
                    pa, pb = pb, pa
                gv[f2i[(pa, pb, pc)]] = v_int[idx]
            for i in range(dim):
                vi = gv[i]
                if vi == 0:
                    continue
                row = Q_num[i]
                for j in range(dim):
                    vj = gv[j]
                    if vj:
                        row[j] += vi * vj
        Q = [[Fraction(Q_num[i][j], g_size) for j in range(dim)] for i in range(dim)]
        return Q, f2i

    # v3 blocks: explicit average over G_sigma = vertex autos x color autos!
    flags = [(a, b, c) for a in range(m) for b in range(m) for c in range(m)]
    f2i = {f: i for i, f in enumerate(flags)}
    dim = len(flags)
    assert len(v_int) == dim

    if block_name == "mono":
        k_used = 1
        v_c_autos = [(vp, {0: 0}) for vp in itertools.permutations(range(3))]
    elif block_name == "bi":
        k_used = 2
        v_c_autos = [((0, 1, 2), {0: 0, 1: 1}), ((1, 0, 2), {0: 0, 1: 1})]
    elif block_name == "rain":
        k_used = 3
        tri_map = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
        v_c_autos = [
            (vp, {0: tri_map[(vp[0], vp[1])], 1: tri_map[(vp[0], vp[2])], 2: tri_map[(vp[1], vp[2])]})
            for vp in itertools.permutations(range(3))
        ]
    else:
        raise ValueError(block_name)

    rem_colors = list(range(k_used, m))
    Q_num = [[0] * dim for _ in range(dim)]
    g_size = 0
    for vp, cm in v_c_autos:
        for cp_rem in itertools.permutations(rem_colors):
            g_size += 1
            cmap = dict(cm)
            for orig, img in zip(rem_colors, cp_rem):
                cmap[orig] = img
            # g maps flag (a0, a1, a2) to flag where coord vp[i] gets cmap[a_i]
            gv = [0] * dim
            for idx, (a0, a1, a2) in enumerate(flags):
                val = v_int[idx]
                if val == 0:
                    continue
                nf = [0, 0, 0]
                nf[vp[0]] = cmap[a0]
                nf[vp[1]] = cmap[a1]
                nf[vp[2]] = cmap[a2]
                gv[f2i[(nf[0], nf[1], nf[2])]] = val
            for i in range(dim):
                vi = gv[i]
                if vi == 0:
                    continue
                row = Q_num[i]
                for j in range(dim):
                    vj = gv[j]
                    if vj:
                        row[j] += vi * vj
    Q = [[Fraction(Q_num[i][j], g_size) for j in range(dim)] for i in range(dim)]
    return Q, f2i


def eval_psd_for_orbit(col5, m, block_name, Q, f2i):
    """Evaluate exact (S5, D4, D3) for a single K5 coloring col5 and G-invariant Q."""
    if block_name == "v1":
        splits4 = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)),
                   ((2, 3), (0, 1)), ((1, 3), (0, 2)), ((1, 2), (0, 3))]

        def gfi(v0, x, y):
            a, b = col5[E5_IDX[(v0, x)]], col5[E5_IDX[(v0, y)]]
            if a > b:
                a, b = b, a
            return f2i[(a, b, col5[E5_IDX[(x, y)]])]

        s5 = Fraction(0)
        for v0 in range(5):
            rem = [v for v in range(5) if v != v0]
            for (i1, i2), (j1, j2) in splits4:
                s5 += Q[gfi(v0, rem[i1], rem[i2])][gfi(v0, rem[j1], rem[j2])]
        d4 = Fraction(0)
        for w in range(5):
            U = [v for v in range(5) if v != w]
            for v0 in U:
                rem3 = [v for v in U if v != v0]
                for zi in range(3):
                    z = rem3[zi]
                    x, y = rem3[(zi + 1) % 3], rem3[(zi + 2) % 3]
                    d4 += 2 * Q[gfi(v0, z, x)][gfi(v0, z, y)]
        d3 = Fraction(0)
        for R in itertools.combinations(range(5), 3):
            for idx in range(3):
                v0 = R[idx]
                x, y = R[(idx + 1) % 3], R[(idx + 2) % 3]
                f = gfi(v0, x, y)
                d3 += Q[f][f]
        return s5, d4, d3

    k_used = {"mono": 1, "bi": 2, "rain": 3}[block_name]

    def match(u0, u1, u2):
        c01 = col5[E5_IDX[(u0, u1)]]
        c02 = col5[E5_IDX[(u0, u2)]]
        c12 = col5[E5_IDX[(u1, u2)]]
        if block_name == "mono":
            return {c01: 0} if (c01 == c02 == c12) else None
        elif block_name == "bi":
            return {c02: 0, c01: 1} if (c02 == c12 and c01 != c02) else None
        else:
            return {c01: 0, c02: 1, c12: 2} if (c01 != c02 and c01 != c12 and c02 != c12) else None

    s5 = Fraction(0)
    for u0, u1, u2 in itertools.permutations(range(5), 3):
        cmap = match(u0, u1, u2)
        if cmap is None:
            continue
        ext = dict(cmap)
        nxt = k_used
        for c in range(m):
            if c not in ext:
                ext[c] = nxt
                nxt += 1
        x, y = [v for v in range(5) if v not in (u0, u1, u2)]
        fx = f2i[(ext[col5[E5_IDX[(x, u0)]]], ext[col5[E5_IDX[(x, u1)]]], ext[col5[E5_IDX[(x, u2)]]])]
        fy = f2i[(ext[col5[E5_IDX[(y, u0)]]], ext[col5[E5_IDX[(y, u1)]]], ext[col5[E5_IDX[(y, u2)]]])]
        s5 += 2 * Q[fx][fy]

    d4 = Fraction(0)
    for y in range(5):
        U = [v for v in range(5) if v != y]
        for u0, u1, u2 in itertools.permutations(U, 3):
            cmap = match(u0, u1, u2)
            if cmap is None:
                continue
            ext = dict(cmap)
            nxt = k_used
            for c in range(m):
                if c not in ext:
                    ext[c] = nxt
                    nxt += 1
            x = [v for v in U if v not in (u0, u1, u2)][0]
            fx = f2i[(ext[col5[E5_IDX[(x, u0)]]], ext[col5[E5_IDX[(x, u1)]]], ext[col5[E5_IDX[(x, u2)]]])]
            d4 += Q[fx][fx]
    return s5, d4, Fraction(0)


def audit_cert(cert_dict, orbits_cache, label):
    t0 = time.time()
    m = cert_dict["m"]
    target = cert_dict["target"]
    if m not in orbits_cache:
        orbits_cache[m] = indep_enumerate_orbits(m)
    orbits = orbits_cache[m]
    if target == "K23_M0":
        edges = TARGET_GRAPHS["K23"]
        k23_free = [col5 for col5 in orbits if not indep_has_rainbow(col5, edges)]
        allowed = [col5 for col5 in k23_free if indep_mono_tri_count(col5) == 0]
        assert len(k23_free) == 1100, f"Unexpected K2,3-free count: {len(k23_free)}"
        assert len(allowed) == 682 and len(k23_free) - len(allowed) == 418
    else:
        edges = TARGET_GRAPHS[target]
        k23_free = None
        allowed = [col5 for col5 in orbits if not indep_has_rainbow(col5, edges)]
    assert len(allowed) == cert_dict["n_allowed"], f"n_allowed mismatch: {len(allowed)} vs {cert_dict['n_allowed']}"

    y_by_gamma = {}
    for _, g_list, val in cert_dict["gammas_sparse"]:
        g_t = tuple(g_list)
        assert g_t not in y_by_gamma
        y_by_gamma[g_t] = int(val)

    # Pre-build exact PSD matrices Q by explicit group averaging!
    psd_cuts = cert_dict.get("psd_cuts", [])
    Q_list = []
    for cut in psd_cuts:
        w = int(cut["weight"])
        assert w > 0, f"Non-positive PSD weight {w}!"
        Q, f2i = build_psd_q_exact(m, cut["block"], cut["v_int"])
        Q_list.append((cut["block"], w, Q, f2i))

    min_gap = None
    n0_req = 5
    for col5 in allowed:
        a_sum, b_sum = eval_balance_for_orbit(col5, m, y_by_gamma)
        gap = Fraction(a_sum)
        e4 = Fraction(b_sum)
        e3 = Fraction(0)
        for bname, w, Q, f2i in Q_list:
            s5, d4, d3 = eval_psd_for_orbit(col5, m, bname, Q, f2i)
            gap -= w * s5
            e4 += w * d4
            e3 += w * d3
        assert gap > 0, f"AUDIT FAILED on {label}: gap={gap} <= 0 for orbit {col5}"
        if min_gap is None or gap < min_gap:
            min_gap = gap
        # Exact finite n_0 check: need gap*x*(x+1) - e4*(x+1) - 2*e3 > 0 for all x = n-4 >= n0-4
        # Exact rational check without floats!
        def qv(x):
            return gap * x * (x + 1) - e4 * (x + 1) - 2 * e3
        def dq_nonneg(x):
            # derivative at x: 2*gap*x + gap - e4 >= 0 ensures strictly increasing for all >= x
            return 2 * gap * x + gap - e4 >= 0
        # Start from upper bound estimate
        x = max(1, int(e4 // gap) + 1) if e4 > 0 else 1
        while qv(x) <= 0 or not dq_nonneg(x):
            x = max(x + 1, x * 2) if qv(x) <= 0 else x + 1
        # Tighten downwards
        while x > 1 and qv(x - 1) > 0 and dq_nonneg(x - 1):
            x -= 1
        if x + 4 > n0_req:
            n0_req = x + 4

    t0_req = max(1, (n0_req - 1 + m - 1) // m)
    # Note parity admissibility: n = mt + 1 has each color graph t-regular on n vertices, so n*t must be even.
    # When m is even, n = mt + 1 is odd, forcing t to be even!
    t0_adm = t0_req + 1 if (m % 2 == 0 and t0_req % 2 == 1) else t0_req
    extra = ""
    if target == "K23_M0":
        max_beta = Fraction(0)
        for col5 in k23_free:
            mt = indep_mono_tri_count(col5)
            if mt == 0:
                continue
            a_sum, _ = eval_balance_for_orbit(col5, m, y_by_gamma)
            gap = Fraction(a_sum)
            for bname, w, Q, f2i in Q_list:
                s5, _, _ = eval_psd_for_orbit(col5, m, bname, Q, f2i)
                gap -= w * s5
            deficit = min_gap - gap
            if deficit > 0:
                ratio = deficit / mt
                if ratio > max_beta:
                    max_beta = ratio
        lb = min_gap / (10 * max_beta)
        assert str(lb) == cert_dict["mono_tri_density_lb"], f"M-density LB mismatch: {lb} vs {cert_dict['mono_tri_density_lb']}"
        extra = f" | all K23-free={len(k23_free)} (M>0:{len(k23_free)-len(allowed)}), max_beta={max_beta}, M/C(n,3) >= {lb}"

    print(f"  [PASS] {label:36s} | m={m} allowed={len(allowed):4d} bal={len(y_by_gamma):3d} psd={len(Q_list):2d} | "
          f"min_gap={str(min_gap):>10s} | EXACT n0={n0_req:4d} (t>={t0_req:3d}, adm t>={t0_adm:3d}){extra} | {time.time()-t0:.2f}s", flush=True)
    assert n0_req == cert_dict["n0"], f"n0 mismatch: {n0_req} vs {cert_dict['n0']}"
    return True


if __name__ == "__main__":
    print("=== INDEPENDENT PURE-PYTHON EXACT FRACTION AUDIT OF ALL 14 SAVED CERTIFICATES ===", flush=True)
    cache = {}
    files = [
        ("cert_K4_minus_m5_rain_only.json", None),
        ("cert_K4_minus_m5_sdp.json", None),
        ("cert_C5_m5_sdp.json", None),
        ("cert_C5_m5_rain_only.json", None),
        ("cert_C5_m6_purelp.json", "min_n0"),
        ("cert_C5_m6_ultrapruned.json", None),
        ("cert_C5_m7_purelp.json", "min_n0"),
        ("cert_House_m6_purelp.json", "sparse"),
        ("cert_House_m6_purelp.json", "min_n0"),
        ("cert_House_m6_ultrapruned.json", None),
        ("cert_House_m7_purelp.json", "sparse"),
        ("cert_House_m8_purelp.json", None),
        ("cert_House_m9_purelp.json", None),
        ("cert_K23_m6_M0_sdp.json", None),
    ]
    for fname, subkey in files:
        path = os.path.join(RESEARCH_DIR, fname)
        with open(path) as f:
            data = json.load(f)
        cert = data[subkey] if subkey is not None else data
        lbl = f"{fname}" + (f"[{subkey}]" if subkey else "")
        audit_cert(cert, cache, lbl)
    print(f"\nALL {len(files)} CERTIFICATES PASSED 100% EXACT PURE-PYTHON FRACTION AUDIT!", flush=True)
