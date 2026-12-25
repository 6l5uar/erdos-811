#!/usr/bin/env python3
"""
Pure-stdlib zero-float verifier for Wave 3 Bowtie (m = 6) Flag5 + PSD certificates:
  research/v2_5/certs/cert_bowtie_w33_quantitative_and_m0.json

Zero third-party imports (no NumPy, no SciPy), zero float literals or float ops.
Independently:
  1. Enumerates all 1,205 canonical (S_5 x S_6)-orbits of 6-edge-colored K_5.
  2. Classifies Bowtie-free (1,057), W_cut(3,3) (438 / 619), M_cnt_10 (0..10), and K4-free.
  3. Builds pure-Python G_sigma pair-orbit maps & S5 integer incidence tables for
     all 4 blocks: v1 (126, 56 orbits), mono (216, 119), bi (216, 921), rain (216, 938).
  4. Verifies all 4 exact Farkas certificates using exact Fraction arithmetic:
       obj_term + A_bal^T y - sum_k w_k * (L_b * S5_cut_k) >= min_slack > 0   (w_k > 0)
     asserting exact equality with recorded min_slack_exact on EVERY allowed orbit:
       - Bowtie_W33_ge_14_25     : unconditional W_cut(3,3) >= 14/25 (= 0.56)
       - W33_and_M0_infeas       : W_cut(3,3) & M == 0 infeasible
       - Bowtie_M0_K4free_infeas : Bowtie-free & M == 0 & K4-free infeasible
       - Bowtie_K4free_M_ge_1_600: Bowtie-free & K4-free => M >= 1/600
"""
import itertools
import json
import math
import os
import time
from collections import defaultdict
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.abspath(os.path.join(HERE, "..", "certs", "cert_bowtie_w33_quantitative_and_m0.json"))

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
SPLITS4 = [
    ((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)),
    ((2, 3), (0, 1)), ((1, 3), (0, 2)), ((1, 2), (0, 3)),
]

BOWTIE_EDGES = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]
K4_EDGES = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]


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
        cs = {col5[EDGE5_IDX[(p[u], p[v])]] for u, v in edges}
        if len(cs) == len(edges):
            return True
    return False


def is_wcut_33(col5):
    for mask in range(16):
        side = [0] + [(mask >> (i - 1)) & 1 for i in range(1, 5)]
        c_in, c_cross = set(), set()
        for idx, (u, v) in enumerate(EDGES5):
            c = col5[idx]
            if side[u] == side[v]:
                c_in.add(c)
            else:
                c_cross.add(c)
        if len(c_in) <= 3 and len(c_cross) <= 3 and c_in.isdisjoint(c_cross):
            return True
    return False


def bal_a_on_orbit(col5, y_map):
    """Exact rational sum_g y_g * A_bal[g, col5] using canonical rooted-4+color keys."""
    acc = Fraction(0)
    for v4 in range(5):
        rem = [v for v in range(5) if v != v4]
        for v0 in rem:
            others = [v for v in rem if v != v0]
            verts4 = [v0] + others
            col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
            c_edge = col5[EDGE5_IDX[(v0, v4)]]
            for c in range(6):
                g = canon_rooted4_c(col4, c)
                yv = y_map.get(g)
                if yv is not None:
                    a_coeff = (6 if c == c_edge else 0) - 1
                    if a_coeff:
                        acc += yv * a_coeff
    return acc


def build_v1_tables(bf_orbits):
    m = 6
    flags = [(a, b, c) for a in range(m) for b in range(a, m) for c in range(m)]
    flag_to_idx = {f: i for i, f in enumerate(flags)}
    dim = len(flags)
    assert dim == 126

    def canon_v1_pair(f1, f2):
        best = None
        for a1, b1, c1, a2, b2, c2 in (f1 + f2, f2 + f1):
            for s1 in ((a1, b1), (b1, a1)):
                for s2 in ((a2, b2), (b2, a2)):
                    t = rgs((s1[0], s1[1], c1, s2[0], s2[1], c2))
                    if best is None or t < best:
                        best = t
        return best

    pair_orbit_id = {}
    pair_mat = [[0] * dim for _ in range(dim)]
    orbit_sizes = defaultdict(int)
    for i in range(dim):
        fi = flags[i]
        for j in range(i, dim):
            key = canon_v1_pair(fi, flags[j])
            oid = pair_orbit_id.get(key)
            if oid is None:
                oid = len(pair_orbit_id)
                pair_orbit_id[key] = oid
            pair_mat[i][j] = oid
            pair_mat[j][i] = oid
            orbit_sizes[oid] += 1 if i == j else 2

    n_o = len(pair_orbit_id)
    assert n_o == 56, f"Expected 56 v1 pair orbits, got {n_o}"
    osz = [orbit_sizes[o] for o in range(n_o)]
    L = 1
    for s in osz:
        L = math.lcm(L, s)

    s5_dicts = []
    for col5 in bf_orbits:
        d = defaultdict(int)
        for v0 in range(5):
            rem = [v for v in range(5) if v != v0]
            for (i1, i2), (j1, j2) in SPLITS4:
                a1, b1 = col5[EDGE5_IDX[(v0, rem[i1])]], col5[EDGE5_IDX[(v0, rem[i2])]]
                if a1 > b1:
                    a1, b1 = b1, a1
                f1 = flag_to_idx[(a1, b1, col5[EDGE5_IDX[(rem[i1], rem[i2])]])]
                a2, b2 = col5[EDGE5_IDX[(v0, rem[j1])]], col5[EDGE5_IDX[(v0, rem[j2])]]
                if a2 > b2:
                    a2, b2 = b2, a2
                f2 = flag_to_idx[(a2, b2, col5[EDGE5_IDX[(rem[j1], rem[j2])]])]
                d[pair_mat[f1][f2]] += 1
        s5_dicts.append(dict(d))

    return pair_mat, osz, L, s5_dicts


def build_v3_tables(bf_orbits, name):
    m = 6
    flags = [(a, b, c) for a in range(m) for b in range(m) for c in range(m)]
    flag_to_idx = {f: i for i, f in enumerate(flags)}
    dim = len(flags)
    assert dim == 216

    if name == "mono":
        k_used = 1
        v_c_autos = [(vp, {0: 0}) for vp in PERMS3]
        expected_o = 119
    elif name == "bi":
        k_used = 2
        v_c_autos = [((0, 1, 2), {0: 0, 1: 1}), ((1, 0, 2), {0: 0, 1: 1})]
        expected_o = 921
    else:
        assert name == "rain"
        k_used = 3
        v_c_autos = [
            (vp, {0: TRI_MAP[(vp[0], vp[1])], 1: TRI_MAP[(vp[0], vp[2])], 2: TRI_MAP[(vp[1], vp[2])]})
            for vp in PERMS3
        ]
        expected_o = 938

    def canon_v3_pair(f1, f2):
        best = None
        for fa, fb in ((f1, f2), (f2, f1)):
            for vp, cm in v_c_autos:
                na = [0, 0, 0]
                nb = [0, 0, 0]
                for i in range(3):
                    na[vp[i]] = fa[i]
                    nb[vp[i]] = fb[i]
                mp = dict(cm)
                nxt = k_used
                out = [0] * 6
                for k, val in enumerate(na + nb):
                    mv = mp.get(val)
                    if mv is None:
                        mv = nxt
                        mp[val] = mv
                        nxt += 1
                    out[k] = mv
                t = tuple(out)
                if best is None or t < best:
                    best = t
        return best

    pair_orbit_id = {}
    pair_mat = [[0] * dim for _ in range(dim)]
    orbit_sizes = defaultdict(int)
    for i in range(dim):
        fi = flags[i]
        for j in range(i, dim):
            key = canon_v3_pair(fi, flags[j])
            oid = pair_orbit_id.get(key)
            if oid is None:
                oid = len(pair_orbit_id)
                pair_orbit_id[key] = oid
            pair_mat[i][j] = oid
            pair_mat[j][i] = oid
            orbit_sizes[oid] += 1 if i == j else 2

    n_o = len(pair_orbit_id)
    assert n_o == expected_o, f"Expected {expected_o} {name} pair orbits, got {n_o}"
    osz = [orbit_sizes[o] for o in range(n_o)]
    L = 1
    for s in osz:
        L = math.lcm(L, s)

    perms5_3 = list(itertools.permutations(range(5), 3))
    s5_dicts = []
    for col5 in bf_orbits:
        d = defaultdict(int)
        for u0, u1, u2 in perms5_3:
            c01 = col5[EDGE5_IDX[(u0, u1)]]
            c02 = col5[EDGE5_IDX[(u0, u2)]]
            c12 = col5[EDGE5_IDX[(u1, u2)]]
            if name == "mono":
                if not (c01 == c02 == c12):
                    continue
                ext = {c01: 0}
            elif name == "bi":
                if not (c02 == c12 and c01 != c02):
                    continue
                ext = {c02: 0, c01: 1}
            else:
                if not (c01 != c02 and c01 != c12 and c02 != c12):
                    continue
                ext = {c01: 0, c02: 1, c12: 2}
            nxt = k_used
            for c in range(m):
                if c not in ext:
                    ext[c] = nxt
                    nxt += 1
            rem = [v for v in range(5) if v not in (u0, u1, u2)]
            x, y = rem[0], rem[1]
            fx = flag_to_idx[(ext[col5[EDGE5_IDX[(x, u0)]]], ext[col5[EDGE5_IDX[(x, u1)]]], ext[col5[EDGE5_IDX[(x, u2)]]])]
            fy = flag_to_idx[(ext[col5[EDGE5_IDX[(y, u0)]]], ext[col5[EDGE5_IDX[(y, u1)]]], ext[col5[EDGE5_IDX[(y, u2)]]])]
            d[pair_mat[fx][fy]] += 2
        s5_dicts.append(dict(d))

    return pair_mat, osz, L, s5_dicts


def main():
    t0 = time.time()
    print("=== Pure-Stdlib Zero-Float Audit: Wave 3 Bowtie (m=6) Flag5+PSD Bundle ===")
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        bundle = json.load(f)

    assert bundle["m"] == 6 and bundle["target"] == "Bowtie"
    all_orbits = enumerate_rgs_orbits(6)
    assert len(all_orbits) == 1205
    bf_orbits = [o for o in all_orbits if not has_rainbow_subgraph(o, BOWTIE_EDGES)]
    N_T = len(bf_orbits)
    assert N_T == 1057

    M_cnt_10 = []
    W33_flag = []
    K4_flag = []
    for col5 in bf_orbits:
        mc = 0
        for a, b, c in TRIS5:
            if col5[EDGE5_IDX[(a, b)]] == col5[EDGE5_IDX[(b, c)]] == col5[EDGE5_IDX[(a, c)]]:
                mc += 1
        M_cnt_10.append(mc)
        W33_flag.append(is_wcut_33(col5))
        K4_flag.append(has_rainbow_subgraph(col5, K4_EDGES))

    assert sum(1 for x in W33_flag if x) == 438
    assert sum(1 for x in W33_flag if not x) == 619
    print(f"  [PASS] Enumerated 1205 K5(6) orbits -> 1057 Bowtie-free (W33=438, non-W33=619) ({time.time()-t0:.2f}s)")

    # Build exact pure-Python tables for all 4 blocks
    t1 = time.time()
    block_data = {"v1": build_v1_tables(bf_orbits)}
    for bname in ("mono", "bi", "rain"):
        block_data[bname] = build_v3_tables(bf_orbits, bname)
    print(f"  [PASS] Built pure-Python pair-orbit & S5 tables for v1/mono/bi/rain ({time.time()-t1:.2f}s)")

    expected_allowed = {
        "Bowtie_W33_ge_14_25": list(range(N_T)),
        "W33_and_M0_infeas": [i for i in range(N_T) if W33_flag[i] and M_cnt_10[i] == 0],
        "Bowtie_M0_K4free_infeas": [i for i in range(N_T) if M_cnt_10[i] == 0 and not K4_flag[i]],
        "Bowtie_K4free_M_ge_1_600": [i for i in range(N_T) if not K4_flag[i]],
    }

    theorems = bundle["theorems"]
    assert set(theorems.keys()) == set(expected_allowed.keys())

    for cname, cert in theorems.items():
        tc = time.time()
        assert cert["m"] == 6 and cert["target"] == "Bowtie"
        allowed = cert["allowed_indices"]
        assert allowed == expected_allowed[cname], f"Allowed set mismatch for {cname}"
        for bname, (_, _, L, _) in block_data.items():
            assert int(cert["lcm_by_block"][bname]) == L

        mode = cert["mode"]
        if mode == "lower_bound_W33":
            cn, cd = cert["target_c"]
            target_c = Fraction(int(cn), int(cd))
            acc = {ti: Fraction(1 if W33_flag[ti] else 0, 1) - target_c for ti in allowed}
        elif mode == "lower_bound_M":
            cn, cd = cert["target_c"]
            target_c = Fraction(int(cn), int(cd))
            acc = {ti: Fraction(M_cnt_10[ti], 10) - target_c for ti in allowed}
        else:
            assert mode == "infeasible"
            acc = {ti: Fraction(0) for ti in allowed}

        y_map = {tuple(g): Fraction(int(yn), int(yd)) for g, yn, yd in cert["gammas_sparse"]}
        for ti in allowed:
            acc[ti] += bal_a_on_orbit(bf_orbits[ti], y_map)

        for cut in cert["cuts"]:
            bname = cut["block"]
            v_int = [int(x) for x in cut["v_int"]]
            wf = Fraction(int(cut["w_num"]), int(cut["w_den"]))
            assert wf > 0
            pm, osz, L, s5_dicts = block_data[bname]
            dim = len(v_int)
            assert dim == len(pm)
            n_o = len(osz)
            nums = [0] * n_o
            for i in range(dim):
                vi = v_int[i]
                if vi == 0:
                    continue
                nums[pm[i][i]] += vi * vi
                pm_i = pm[i]
                for j in range(i + 1, dim):
                    vj = v_int[j]
                    if vj != 0:
                        nums[pm_i[j]] += 2 * vi * vj
            q_nz = {o: nums[o] * (L // osz[o]) for o in range(n_o) if nums[o] != 0}
            for ti in allowed:
                s_val = 0
                d_ti = s5_dicts[ti]
                for o, q_i in q_nz.items():
                    c5 = d_ti.get(o)
                    if c5:
                        s_val += c5 * q_i
                if s_val:
                    acc[ti] -= wf * s_val

        min_sl = min(acc.values())
        assert min_sl > 0, f"FAILED {cname}: min_slack = {min_sl}"
        rec_sl = Fraction(int(cert["min_slack_exact"][0]), int(cert["min_slack_exact"][1]))
        assert min_sl == rec_sl, f"Slack mismatch in {cname}: got {min_sl}, expected {rec_sl}"
        print(
            f"  [PASS] {cname:26s}: {len(allowed):4d} orbits, {len(y_map):3d} bal keys, "
            f"{len(cert['cuts']):2d} PSD cuts, min_slack > 0 EXACT ({time.time()-tc:.2f}s)"
        )

    print(f"\nALL 4 WAVE 3 BOWTIE (m=6) ZERO-FLOAT CERTIFICATES VERIFIED! ({time.time()-t0:.2f}s)")


if __name__ == "__main__":
    main()
