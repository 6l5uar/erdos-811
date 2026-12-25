#!/usr/bin/env python3
"""
Independent pure-stdlib zero-float verifier for Wave 3b Lean 4 `rain`-only certificates:
  research/v2_5/certs/cert_bowtie_wave3_rain_lean.json

Zero third-party imports (no NumPy, no SciPy), zero float literals or float operations.
Independently:
  1. Enumerates all 1,205 canonical (S_5 x S_6)-orbits of 6-edge-colored K_5.
  2. Classifies Bowtie-free (1,057), W_cut(3,3) (438 / 619), and M = 0 (no mono triangle).
  3. Verifies BOTH exact 4-cut integer certificates in Lean `BowtieStability` scaling
     (`6 * A_bal_raw - s5_tot`, `6 * B_bal_raw + d4_tot`, matching `6 * balA20Fast - rainEvalPack6.1`):
       - `Bowtie_W33_ge_3_20`: 3 * gap6 - max(0, e4_6) >= 0 and gap6 >= 0
         on ALL 1,057 Bowtie-free orbits (proves 3 * |U5 n| <= 20 * |W33(c)| for ALL t >= 1!)
       - `W33_and_M0_infeas`:  gap6 > 0 and x0 * gap6 - e4_6 > 0
         on ALL 258 W33 & M=0 Bowtie-free orbits (for all t >= t0!)
"""
import itertools
import json
import os
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.abspath(os.path.join(HERE, "..", "certs", "cert_bowtie_wave3_rain_lean.json"))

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


def has_rainbow_bowtie(col5):
    for p in PERMS5:
        cs = {col5[EDGE5_IDX[(p[u], p[v])]] for u, v in BOWTIE_EDGES}
        if len(cs) == 6:
            return True
    return False


def has_mono_tri(col5):
    for a, b, c in TRIS5:
        if col5[EDGE5_IDX[(a, b)]] == col5[EDGE5_IDX[(b, c)]] == col5[EDGE5_IDX[(a, c)]]:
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


def rain_s5_d4_int_sum(col5, v_int):
    s5_tot = 0
    d4_tot = 0
    for u0, u1, u2 in TRIS5:
        c01 = col5[EDGE5_IDX[(u0, u1)]]
        c02 = col5[EDGE5_IDX[(u0, u2)]]
        c12 = col5[EDGE5_IDX[(u1, u2)]]
        if c01 == c02 or c01 == c12 or c02 == c12:
            continue
        rem_verts = [v for v in range(5) if v != u0 and v != u1 and v != u2]
        x, y = rem_verts[0], rem_verts[1]
        used = {c01, c02, c12}
        rem_cols = [c for c in range(6) if c not in used]
        for pu in PERMS3:
            v0, v1, v2 = (u0, u1, u2)[pu[0]], (u0, u1, u2)[pu[1]], (u0, u1, u2)[pu[2]]
            t01 = col5[EDGE5_IDX[(v0, v1)]]
            t02 = col5[EDGE5_IDX[(v0, v2)]]
            t12 = col5[EDGE5_IDX[(v1, v2)]]
            ex0, ex1, ex2 = col5[EDGE5_IDX[(x, v0)]], col5[EDGE5_IDX[(x, v1)]], col5[EDGE5_IDX[(x, v2)]]
            ey0, ey1, ey2 = col5[EDGE5_IDX[(y, v0)]], col5[EDGE5_IDX[(y, v1)]], col5[EDGE5_IDX[(y, v2)]]
            for pr in PERMS3:
                mp = {
                    t01: 0, t02: 1, t12: 2,
                    rem_cols[pr[0]]: 3, rem_cols[pr[1]]: 4, rem_cols[pr[2]]: 5,
                }
                ix = (mp[ex0] * 6 + mp[ex1]) * 6 + mp[ex2]
                iy = (mp[ey0] * 6 + mp[ey1]) * 6 + mp[ey2]
                vx = v_int[ix]
                vy = v_int[iy]
                s5_tot += 2 * vx * vy
                d4_tot += vx * vx + vy * vy
    return s5_tot, d4_tot


def bal_ab_on_orbit(col5, y_map):
    a_tot = 0
    b_tot = 0
    for v4 in range(5):
        rem = [v for v in range(5) if v != v4]
        for v0 in rem:
            others = [v for v in rem if v != v0]
            verts4 = [v0] + others
            col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
            deg_c = [0] * 6
            for u in others:
                deg_c[col5[EDGE5_IDX[(v0, u)]]] += 1
            c_edge = col5[EDGE5_IDX[(v0, v4)]]
            for c in range(6):
                g = canon_rooted4_c(col4, c)
                yv = y_map.get(g, 0)
                if yv == 0:
                    continue
                a_coeff = (6 if c == c_edge else 0) - 1
                b_coeff = 3 - 6 * deg_c[c]
                a_tot += yv * a_coeff
                b_tot += yv * b_coeff
    return a_tot, b_tot


def main():
    t0 = time.time()
    print("=== Independent Pure-Stdlib Zero-Float Audit: Wave 3b Bowtie rain-only Lean Certs ===")
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        bundle = json.load(f)

    assert bundle["m"] == 6 and bundle["blocks_used"] == ["rain"]
    all_orbits = enumerate_rgs_orbits(6)
    assert len(all_orbits) == 1205
    bf_orbits = [o for o in all_orbits if not has_rainbow_bowtie(o)]
    assert len(bf_orbits) == 1057
    w33_flags = [is_wcut_33(o) for o in bf_orbits]
    m0_flags = [not has_mono_tri(o) for o in bf_orbits]
    assert sum(w33_flags) == 438
    w33_m0_orbits = [o for o, w, m0 in zip(bf_orbits, w33_flags, m0_flags) if w and m0]
    assert len(w33_m0_orbits) == 258
    print(f"  [PASS] Enumerated 1205 K5(6) orbits: Bowtie-free=1057, W33=438, W33&M0=258")

    # Cert 1: Bowtie_W33_ge_3_20 (t0 = 1, n_at_t0 = 7, x0 = 3)
    c1 = bundle["Bowtie_W33_ge_3_20"]
    assert c1["rho_P"] == 3 and c1["rho_Q"] == 20 and c1["t0"] == 1 and c1["x0"] == 3
    S_obj = int(c1["S_obj"])
    assert S_obj > 0
    y1 = {tuple(g): int(yv) for _, g, yv in c1["gammas_sparse"]}
    cuts1 = [(int(c["weight"]), [int(x) for x in c["v_int"]]) for c in c1["psd_cuts"]]
    assert len(cuts1) == 4 and all(w > 0 and len(v) == 216 for w, v in cuts1)
    min_gap1 = None
    min_lhs1 = None
    for o, is_w in zip(bf_orbits, w33_flags):
        a, b = bal_ab_on_orbit(o, y1)
        s5_tot = d4_tot = 0
        for w, v in cuts1:
            s5, d4 = rain_s5_d4_int_sum(o, v)
            s5_tot += w * s5
            d4_tot += w * d4
        gap6 = 6 * a - s5_tot + S_obj * (17 if is_w else -3)
        e4_6 = 6 * b + d4_tot
        e4pos = e4_6 if e4_6 > 0 else 0
        lhs = 3 * gap6 - e4pos
        assert gap6 >= 0 and lhs >= 0, f"Cert 1 failed on {o}: gap6={gap6}, lhs={lhs}"
        min_gap1 = gap6 if min_gap1 is None else min(min_gap1, gap6)
        min_lhs1 = lhs if min_lhs1 is None else min(min_lhs1, lhs)
    assert min_gap1 == int(c1["min_gap36"]) and min_lhs1 == int(c1["min_3gap_sub_e4pos"])
    print(f"  [PASS] Bowtie_W33_ge_3_20: 1057 orbits, {len(y1)} bal, 4 rain cuts, S={S_obj}, t0=1, min_gap={min_gap1}, min(3*gap-e4pos)={min_lhs1}")

    # Cert 2: W33_and_M0_infeas (explicit t0, x0 = 6*t0 - 3)
    c2 = bundle["W33_and_M0_infeas"]
    t0_2 = int(c2["t0"])
    n_at_t0_2 = int(c2["n_at_t0"])
    x0_2 = int(c2["x0"])
    assert n_at_t0_2 == 6 * t0_2 + 1 and x0_2 == n_at_t0_2 - 4 and t0_2 >= 1
    y2 = {tuple(g): int(yv) for _, g, yv in c2["gammas_sparse"]}
    cuts2 = [(int(c["weight"]), [int(x) for x in c["v_int"]]) for c in c2["psd_cuts"]]
    assert len(cuts2) == 4 and all(w > 0 and len(v) == 216 for w, v in cuts2)
    min_gap2 = None
    min_val2 = None
    for o in w33_m0_orbits:
        a, b = bal_ab_on_orbit(o, y2)
        s5_tot = d4_tot = 0
        for w, v in cuts2:
            s5, d4 = rain_s5_d4_int_sum(o, v)
            s5_tot += w * s5
            d4_tot += w * d4
        gap6 = 6 * a - s5_tot
        e4_6 = 6 * b + d4_tot
        val = x0_2 * gap6 - e4_6
        assert gap6 > 0 and val > 0, f"Cert 2 failed on {o}: gap6={gap6}, val={val}"
        min_gap2 = gap6 if min_gap2 is None else min(min_gap2, gap6)
        min_val2 = val if min_val2 is None else min(min_val2, val)
    assert min_gap2 == int(c2["min_gap36"])
    print(f"  [PASS] W33_and_M0_infeas:   258 orbits, {len(y2)} bal, 4 rain cuts, t0={t0_2} (n_at_t0={n_at_t0_2}), min_gap={min_gap2}, min(x0*gap-e4)={min_val2}")
    print(f"\nALL WAVE 3b BOWTIE RAIN-ONLY LEAN CERTIFICATES PASSED! ({time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
