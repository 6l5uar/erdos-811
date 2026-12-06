"""
Independent pure-Python exact integer/Fraction auditor (ZERO NumPy, ZERO SciPy, ZERO floats)
for all 4 m=6 general 2K3-free -> Class A reduction certificates:
  1. cert_orbit1_4v_lp.json        (Orbit 1, mask 1023)
  2. cert_orbit6_4v_lp.json        (Orbit 6, mask 13119)
  3. cert_F9_4v_sdp.json           (F9 = F_A \\ {(0,1,2)}, mask 88662)
  4. cert_orbit13_5v_rain1cut.json (Orbit 13, mask 242467, 1 single rain-only PSD cut)
"""
import itertools
import json
import os
import time
from collections import defaultdict

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))

TRIS6 = list(itertools.combinations(range(6), 3))
EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
E4 = {e: k for k, e in enumerate(EDGES4)}
for (i, j), k in list(E4.items()):
    E4[(j, i)] = k
TRIS4 = list(itertools.combinations(range(4), 3))
S4_E = [tuple(E4[(p[i], p[j])] for i, j in EDGES4) for p in itertools.permutations(range(4))]

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
E5 = {e: k for k, e in enumerate(EDGES5)}
for (i, j), k in list(E5.items()):
    E5[(j, i)] = k
TRIS5 = list(itertools.combinations(range(5), 3))
S5_E = [tuple(E5[(p[i], p[j])] for i, j in EDGES5) for p in itertools.permutations(range(5))]


def audit_4v_cert(cert):
    t0 = time.time()
    pals = {tuple(t) for t in cert["allowed_palettes"]}
    use_aut = cert["use_aut"]
    D_bad = cert["D_bad"]
    assert isinstance(D_bad, int) and D_bad >= 0

    aut = [
        p
        for p in itertools.permutations(range(6))
        if all(tuple(sorted((p[a], p[b], p[c]))) in pals for a, b, c in pals)
    ] if use_aut else [tuple(range(6))]

    orb4_s4 = sorted({min(tuple(col[pe[k]] for k in range(6)) for pe in S4_E) for col in itertools.product(range(6), repeat=6)})
    if len(aut) == 1:
        orbs = orb4_s4
    else:
        orb_g = set()
        for col in orb4_s4:
            best = None
            for pe in S4_E:
                cv = [col[pe[k]] for k in range(6)]
                for a in aut:
                    t = tuple(a[x] for x in cv)
                    if best is None or t < best:
                        best = t
            orb_g.add(best)
        orbs = sorted(orb_g)
    assert len(orbs) == cert["n_orbs"]

    # Expand y_map over Aut x S2 once for O(1) balance lookup
    direct_y = {}
    for entry in cert["balance_terms"]:
        c01, c02, c12, tc = entry["gamma"]
        y = entry["y"]
        assert isinstance(y, int)
        for a in aut:
            a1, a2, a3, at = a[c01], a[c02], a[c12], a[tc]
            direct_y[(a1, a2, a3, at)] = y
            direct_y[(a2, a1, a3, at)] = y

    cuts = cert.get("psd_cuts", [])
    for cobj in cuts:
        assert cobj["w"] >= 0 and isinstance(cobj["w"], int)
        assert all(isinstance(v, int) for v in cobj["v"])
        assert len(cobj["v"]) == 36

    gok = None
    bok = None
    gbad = None
    bbad = None
    n_ok = 0
    n_bad = 0

    for col4 in orbs:
        is_ok = True
        for a, b, c in TRIS4:
            c1, c2, c3 = col4[E4[(a, b)]], col4[E4[(a, c)]], col4[E4[(b, c)]]
            if c1 != c2 and c1 != c3 and c2 != c3 and tuple(sorted((c1, c2, c3))) not in pals:
                is_ok = False
                break

        g_val = 0
        b_val = 0
        for p in itertools.permutations(range(4)):
            v0, v1, v2, v3 = p
            c01, c02, c12 = col4[E4[(v0, v1)]], col4[E4[(v0, v2)]], col4[E4[(v1, v2)]]
            c03 = col4[E4[(v0, v3)]]
            for c in range(6):
                yk = direct_y.get((c01, c02, c12, c), 0)
                if yk != 0:
                    av = (6 if c03 == c else 0) - 1
                    dc = (1 if c01 == c else 0) + (1 if c02 == c else 0)
                    bv = 2 - 6 * dc
                    g_val += yk * av
                    b_val += yk * bv

        # Exact PSD cut evaluation: -w*(S_{v2} S_{v3}) on g, +w*(sum_v S_v^2) on b
        if cuts:
            for cobj in cuts:
                r_target = cobj["root_color"]
                w = cobj["w"]
                vec = cobj["v"]
                q_sum = 0
                d_sum = 0
                for p in itertools.permutations(range(4)):
                    v0, v1, v2, v3 = p
                    c01 = col4[E4[(v0, v1)]]
                    c02, c12 = col4[E4[(v0, v2)]], col4[E4[(v1, v2)]]
                    c03, c13 = col4[E4[(v0, v3)]], col4[E4[(v1, v3)]]
                    for a in aut:
                        if a[c01] == r_target:
                            s2 = vec[a[c02] * 6 + a[c12]]
                            s3 = vec[a[c03] * 6 + a[c13]]
                            q_sum += s2 * s3
                            d_sum += s2 * s2
                g_val -= w * q_sum
                b_val += w * d_sum

        if is_ok:
            n_ok += 1
            gok = g_val if gok is None else min(gok, g_val)
            bok = b_val if bok is None else max(bok, b_val)
        else:
            n_bad += 1
            gbad = g_val if gbad is None else min(gbad, g_val)
            bbad = b_val if bbad is None else max(bbad, b_val)

    assert n_ok == cert["n_ok"] and n_bad == cert["n_bad"]
    assert gok > 0, f"gok <= 0: {gok}"
    n0_glob = next(n for n in range(5, 100000) if (n - 3) * gok - bok > 0)
    lin_coeff = -(D_bad + 3) * gok - bok + D_bad * gbad
    pert_fn = lambda n: (n - D_bad) * ((n - 3) * gok - bok) + D_bad * ((n - 3) * gbad - bbad)
    n0_pert = next(
        n for n in range(max(5, D_bad), 100000)
        if (n - 3) * gok - bok > 0 and pert_fn(n) > 0 and (2 * gok * n + lin_coeff) > 0
    )
    t_adm = (n0_pert - 1 + 5) // 6
    if t_adm % 2 == 1:
        t_adm += 1

    st = cert["stats"]
    assert gok == st["gok"] and bok == st["bok"] and gbad == st["gbad"] and bbad == st["bbad"]
    assert n0_glob == st["n0_global"] and n0_pert == st["n0_perturbed"] and t_adm == st["adm_t_min"]
    print(
        f"  [PASS] {cert['name']:32s} | orbs={len(orbs):4d} (ok={n_ok:3d}) | gok={gok:5d}, bok={bok:6d} | "
        f"global n>={n0_glob}, D={D_bad:3d} n>={n0_pert:4d} (adm t>={t_adm:3d}) | {time.time()-t0:.2f}s"
    )


def audit_orbit13_5v_cert(cert):
    t0 = time.time()
    pals = {tuple(t) for t in cert["allowed_palettes"]}
    aut_fb = [
        p
        for p in itertools.permutations(range(6))
        if all(tuple(sorted((p[a], p[b], p[c]))) in pals for a, b, c in pals)
    ]
    assert len(aut_fb) == 60

    right_cosets = []
    covered = set()
    for r in itertools.permutations(range(6)):
        if r not in covered:
            right_cosets.append(r)
            for a in aut_fb:
                covered.add(tuple(a[r[i]] for i in range(6)))

    # Pure-Python S5 x S6 RGS orbit enumeration (zero NumPy, zero 6^10 brute force)
    orb5_seen = set()
    def gen_rgs(pos, max_c, cur):
        if pos == 10:
            best = tuple(cur)
            for pe in S5_E:
                mp = [-1] * 6
                nxt = 0
                better = False
                out = [0] * 10
                for k in range(10):
                    c = cur[pe[k]]
                    m = mp[c]
                    if m == -1:
                        m = nxt
                        mp[c] = m
                        nxt += 1
                    if not better:
                        if m > best[k]:
                            break
                        elif m < best[k]:
                            better = True
                    out[k] = m
                if better:
                    best = tuple(out)
            orb5_seen.add(best)
            return
        for c in range(max_c + 1):
            cur[pos] = c
            gen_rgs(pos + 1, max_c, cur)
        if max_c + 1 < 6:
            cur[pos] = max_c + 1
            gen_rgs(pos + 1, max_c + 1, cur)

    cur = [0] * 10
    gen_rgs(1, 0, cur)
    orb5_s6 = sorted(orb5_seen)

    tri_e5 = [(E5[(i, j)], E5[(j, k)], E5[(i, k)]) for i, j, k in TRIS5]

    def is_allowed(col):
        for e1, e2, e3 in tri_e5:
            c1, c2, c3 = col[e1], col[e2], col[e3]
            if c1 != c2 and c2 != c3 and c1 != c3 and tuple(sorted((c1, c2, c3))) not in pals:
                return False
        return True

    orbs5 = set()
    for o in orb5_s6:
        for r in right_cosets:
            c2 = tuple(r[x] for x in o)
            if not is_allowed(c2):
                continue
            best = min(tuple(p[c2[pe[k]]] for k in range(10)) for p in aut_fb for pe in S5_E)
            orbs5.add(best)
    orbs5 = sorted(orbs5)
    assert len(orbs5) == cert["n_orbs"] == 551

    # Pre-expand balance map over Aut(FB) x S3_r4 for O(1) lookup
    s3_r4_e = [tuple(E4[(p[i], p[j])] for i, j in EDGES4) for p in itertools.permutations([0, 1, 2, 3]) if p[0] == 0]
    e4_in_e5 = [E5[(i, j)] for i in range(4) for j in range(i + 1, 4)]
    direct_y = {}
    for entry in cert["balance_terms"]:
        r4 = entry["rep_r4"]
        a_col = entry["rep_c"]
        y = entry["y"]
        assert isinstance(y, int)
        for pe in s3_r4_e:
            r4_p = [r4[pe[k]] for k in range(6)]
            for aut in aut_fb:
                direct_y[(tuple(aut[x] for x in r4_p), aut[a_col])] = y

    # Rain flags
    flags_rain = []
    flag_idx = {}
    for c03 in range(6):
        for c13 in range(6):
            for c23 in range(6):
                if all(len(set(t)) < 3 or tuple(sorted(t)) in pals for t in ((0, c03, c13), (1, c03, c23), (2, c13, c23))):
                    flag_idx[(c03, c13, c23)] = len(flags_rain)
                    flags_rain.append((c03, c13, c23))
    assert len(flags_rain) == cert["n_flags"] == 80

    face_to_p = {}
    for p in aut_fb:
        inv = [0] * 6
        for i, x in enumerate(p):
            inv[x] = i
        face_to_p[(inv[0], inv[1], inv[2])] = p

    assert len(cert["psd_cuts"]) == 1
    cut = cert["psd_cuts"][0]
    assert cut["block"] == "rain"
    w = cut["w"]
    vec = cut["v"]
    assert isinstance(w, int) and w > 0 and len(vec) == 80 and all(isinstance(x, int) for x in vec)

    e01, e02, e12 = E5[(0, 1)], E5[(0, 2)], E5[(1, 2)]
    e03, e13, e23 = E5[(0, 3)], E5[(1, 3)], E5[(2, 3)]
    e04, e14, e24 = E5[(0, 4)], E5[(1, 4)], E5[(2, 4)]

    min_g = None
    max_b = None
    min_n5 = None

    for col in orbs5:
        g_val = 0
        b_val = 0
        for pe in S5_E:
            r4 = tuple(col[pe[e]] for e in e4_in_e5)
            c04 = col[pe[e04]]
            c01, c02, c03 = r4[0], r4[1], r4[2]
            for a in range(6):
                yk = direct_y.get((r4, a), 0)
                if yk != 0:
                    av = (6 if c04 == a else 0) - 1
                    da = (1 if c01 == a else 0) + (1 if c02 == a else 0) + (1 if c03 == a else 0)
                    bv = 3 - 6 * da
                    g_val += yk * av
                    b_val += yk * bv
            t01, t02, t12 = col[pe[e01]], col[pe[e02]], col[pe[e12]]
            if t01 != t02 and t02 != t12 and t01 != t12:
                p = face_to_p[(t01, t02, t12)]
                s3 = vec[flag_idx[(p[col[pe[e03]]], p[col[pe[e13]]], p[col[pe[e23]]])]]
                s4 = vec[flag_idx[(p[col[pe[e04]]], p[col[pe[e14]]], p[col[pe[e24]]])]]
                g_val -= w * (s3 * s4)
                b_val += w * (s3 * s3)

        min_g = g_val if min_g is None else min(min_g, g_val)
        max_b = b_val if max_b is None else max(max_b, b_val)
        n5_val = g_val - b_val
        min_n5 = n5_val if min_n5 is None else min(min_n5, n5_val)

    st = cert["stats"]
    assert min_g > 0 and min_n5 > 0
    assert min_g == st["min_g"] and max_b == st["max_b"] and min_n5 == st["min_n5_gap"]
    print(
        f"  [PASS] {cert['name']:32s} | orbs= 551 (rain-1cut) | min_g={min_g:5d}, max_b={max_b:6d}, min_n5_gap={min_n5:5d} -> ALL n>=5 (t>=1) | {time.time()-t0:.2f}s"
    )


def main():
    print("=== INDEPENDENT PURE-PYTHON ZERO-FLOAT AUDIT OF CLASS A REDUCTION CERTIFICATES ===")
    for fn in ("cert_orbit1_4v_lp.json", "cert_orbit6_4v_lp.json", "cert_F9_4v_sdp.json"):
        with open(os.path.join(RESEARCH_DIR, fn), "r", encoding="utf-8") as f:
            audit_4v_cert(json.load(f))
    with open(os.path.join(RESEARCH_DIR, "cert_orbit13_5v_rain1cut.json"), "r", encoding="utf-8") as f:
        audit_orbit13_5v_cert(json.load(f))
    print("\nALL 4 CLASS A REDUCTION CERTIFICATES PASSED 100% ZERO-FLOAT AUDIT!")


if __name__ == "__main__":
    main()
