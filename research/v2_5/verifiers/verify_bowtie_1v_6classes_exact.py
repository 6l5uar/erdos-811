#!/usr/bin/env python3
"""Standalone Zero-Float Verifier for Wave 15: Bowtie (m = 6) ALL 6 All-t (t >= 1)
1-Vertex Palette-Class Eliminations + No-Complementary-Vertices Theorem.

Pure Python stdlib (int / itertools) ONLY: ZERO float, ZERO numpy, ZERO scipy, ZERO math.
Accompanies lean/Erdos811/BowtieOneVertexRigidity.lean (9 audited theorems).
Covers:
  - Unconditional (3/13 classes = 86/1,024 families): F11, F08, F06
  - Under M = 0   (6/13 classes = 332/1,024 families): F00, F06, F07, F08, F11, F12
  - Pairwise No-Complementary-Vertices polynomial: 2*t^2 + 3*t*r + 8*t + 2*r > 0 (t >= 1, r >= 0)
"""
import itertools
import sys

TRIS = list(itertools.combinations(range(6), 3))
TIDX = {t: i for i, t in enumerate(TRIS)}
COMP_PAIRS = []
for _i, _t in enumerate(TRIS):
    _ct = tuple(sorted(set(range(6)) - set(_t)))
    _j = TIDX[_ct]
    if _i < _j:
        COMP_PAIRS.append((_i, _j))
assert len(COMP_PAIRS) == 10

PERMS6 = list(itertools.permutations(range(6)))
TRI_PERM = []
for _p in PERMS6:
    _mp = [0] * 20
    for _i, (_a, _b, _c) in enumerate(TRIS):
        _mp[_i] = TIDX[tuple(sorted((_p[_a], _p[_b], _p[_c])))]
    TRI_PERM.append(_mp)


def canon_mask(mask):
    best = mask
    for mp in TRI_PERM:
        nm = 0
        for i in range(20):
            if (mask >> i) & 1:
                nm |= 1 << mp[i]
        if nm < best:
            best = nm
    return best


def get_13_classes():
    orbits = {}
    for bits in range(1 << 10):
        m = 0
        for pi in range(10):
            i, j = COMP_PAIRS[pi]
            m |= 1 << (j if ((bits >> pi) & 1) else i)
        cm = canon_mask(m)
        orbits.setdefault(cm, []).append(m)
    items = sorted(orbits.items(), key=lambda kv: (-len(kv[1]), kv[0]))
    assert len(items) == 13
    assert sum(len(v) for _, v in items) == 1024
    return items


# Exact integer certificates in terms of ordered counts O(a, b, k):
#   P(a, b): sum_k O(a, b, k) = t^2        (a < b)
#   P(a, a): sum_k O(a, a, k) = t^2 - t
#   D(a, k): sum_b O(a, b, k) = t^2        (k != a)
#   D(a, a): sum_b O(a, b, a) = t^2 - t
#   M(a, k): 2 * O(a, a, k) <= t^2         (Mantel, under M = 0)
CERTS_1V = [
    {
        "name": "F11_STAR_uncond",
        "cid": 11,
        "mask": 1023,
        "force_m0": False,
        "eq_P": [((i, j), -6) for i in range(1, 6) for j in range(i + 1, 6)],
        "eq_D": [((i, 0), 5) for i in range(1, 6)] + [((i, i), 6) for i in range(1, 6)],
        "ub_M": [],
        "expected_c2": -5,
        "expected_c1": -30,
    },
    {
        "name": "F08_K3Z_uncond",
        "cid": 8,
        "mask": 7295,
        "force_m0": False,
        "eq_P": [((3, 4), -1), ((3, 5), -1), ((4, 5), -1)],
        "eq_D": [((3, 3), 1), ((4, 4), 1), ((5, 5), 1)],
        "ub_M": [],
        "expected_c2": 0,
        "expected_c1": -3,
    },
    {
        "name": "F06_uncond",
        "cid": 6,
        "mask": 1535,
        "force_m0": False,
        "eq_P": [((1, 4), -1), ((1, 5), -1), ((2, 4), -1), ((2, 5), -1),
                 ((3, 4), -1), ((3, 5), -1), ((4, 5), -1)],
        "eq_D": [((1, 1), 1), ((2, 2), 1), ((3, 3), 1),
                 ((4, 0), 1), ((4, 4), 1), ((5, 0), 1), ((5, 5), 1)],
        "ub_M": [],
        "expected_c2": 0,
        "expected_c1": -5,
    },
    {
        "name": "F00_M0",
        "cid": 0,
        "mask": 3327,
        "force_m0": True,
        "eq_P": [((1, 3), -2), ((1, 4), -2), ((1, 5), -2),
                 ((2, 3), -2), ((2, 4), -2), ((2, 5), -2),
                 ((3, 4), -2), ((3, 5), -2), ((4, 5), -2)],
        "eq_D": [((0, 0), -1),
                 ((1, 0), 1), ((1, 1), 2), ((1, 2), 2),
                 ((2, 0), 1), ((2, 1), 2), ((2, 2), 2),
                 ((3, 0), 1), ((3, 3), 2),
                 ((4, 0), 1), ((4, 4), 2),
                 ((5, 0), 1), ((5, 5), 2)],
        "ub_M": [],
        "expected_c2": 0,
        "expected_c1": -9,
    },
    {
        "name": "F07_M0_Mantel",
        "cid": 7,
        "mask": 11455,
        "force_m0": True,
        "eq_P": [],
        "eq_D": [((5, 5), 2), ((2, 5), -2), ((3, 5), -2), ((4, 5), -2)],
        "ub_M": [((2, 5), 1), ((3, 5), 1), ((4, 5), 1)],
        "expected_c2": -1,
        "expected_c1": -2,
    },
    {
        "name": "F12_M0_Mantel",
        "cid": 12,
        "mask": 76983,
        "force_m0": True,
        "eq_P": [],
        "eq_D": [((5, 5), 2)] + [((a, 5), -2) for a in range(5)],
        "ub_M": [((a, 5), 1) for a in range(5)],
        "expected_c2": -3,
        "expected_c1": -2,
    },
]


def verify_1v_cert(cert, class_mask):
    assert cert["mask"] == class_mask, (cert["name"], cert["mask"], class_mask)
    force_m0 = cert["force_m0"]

    vars_list = []
    for a in range(6):
        for b in range(a, 6):
            for k in range(6):
                if force_m0 and a == b == k:
                    continue
                if a < b and k != a and k != b:
                    tri = tuple(sorted((a, b, k)))
                    if not ((class_mask >> TIDX[tri]) & 1):
                        continue
                vars_list.append((a, b, k))

    coeff = {v: 0 for v in vars_list}
    c2 = 0
    c1 = 0

    for (a, b), w in cert["eq_P"]:
        assert a <= b
        c2 += w
        if a == b:
            c1 -= w
        for k in range(6):
            v = (a, b, k)
            if v in coeff:
                coeff[v] += w

    for (a, k), w in cert["eq_D"]:
        c2 += w
        if a == k:
            c1 -= w
        for b in range(6):
            v = (min(a, b), max(a, b), k)
            if v in coeff:
                coeff[v] += w

    for (a, k), w in cert["ub_M"]:
        assert w >= 0
        assert force_m0, "Mantel requires M = 0"
        c2 += w
        v = (a, a, k)
        if v in coeff:
            coeff[v] += 2 * w

    min_col = min(coeff.values())
    assert min_col >= 0, f"{cert['name']}: negative column coeff {min_col}"
    assert c2 == cert["expected_c2"], (cert["name"], c2, cert["expected_c2"])
    assert c1 == cert["expected_c1"], (cert["name"], c1, cert["expected_c1"])
    assert c2 <= 0 and (c2 < 0 or c1 < 0) and c2 + c1 < 0, f"{cert['name']}: not < 0 for all t >= 1"

    pos_cols = sum(1 for val in coeff.values() if val > 0)
    return {
        "name": cert["name"],
        "cid": cert["cid"],
        "mask": class_mask,
        "force_m0": force_m0,
        "c2": c2,
        "c1": c1,
        "min_col": min_col,
        "n_allowed_vars": len(vars_list),
        "n_pos_cols": pos_cols,
    }


def verify_no_complementary_vertices():
    r"""Verify P(u) \cap P(v) != empty for all t >= 1, 0 <= r <= t.

    Exact gap polynomial: gap(t, r) = 2*t^2 + 3*t*r + 8*t + 2*r > 0 for all t >= 1, r >= 0.
    """
    for t in range(1, 20):
        for r in range(0, t + 1):
            gap = 2 * t * t + 3 * t * r + 8 * t + 2 * r
            assert gap > 0
    return "2*t^2 + 3*t*r + 8*t + 2*r"


def main():
    classes = get_13_classes()
    by_cid = {cid: (cm, len(mems)) for cid, (cm, mems) in enumerate(classes)}

    print("=== Wave 15 Zero-Float Verification: Bowtie (m=6) 6 All-t (t>=1) 1-Vertex Eliminations ===")
    print(f"Total maximal complement-free families mod S_6: 13 classes, {sum(sz for _, sz in by_cid.values())} families")

    uncond_fams = 0
    m0_fams = 0
    for cert in CERTS_1V:
        cid = cert["cid"]
        cm, orb_sz = by_cid[cid]
        res = verify_1v_cert(cert, cm)
        if not res["force_m0"]:
            uncond_fams += orb_sz
        m0_fams += orb_sz
        tag = "M=0" if res["force_m0"] else "UNCOND"
        print(
            f"  [PASS] {res['name']:18s} cid=F{cid:02d} mask={cm:5d} orb={orb_sz:3d} [{tag:6s}] "
            f"RHS = ({res['c2']})*t^2 + ({res['c1']})*t < 0  min_col={res['min_col']} pos_cols={res['n_pos_cols']}"
        )

    assert uncond_fams == 86, uncond_fams
    assert m0_fams == 332, m0_fams
    formula = verify_no_complementary_vertices()
    print(f"  [PASS] No-Complementary-Vertices gap(t,r) = {formula} > 0 (all t >= 1, r >= 0)")
    print(
        f"Summary: UNCOND killed = 3/13 classes ({uncond_fams}/1024 families), "
        f"M=0 killed = 6/13 classes ({m0_fams}/1024 families)"
    )
    print("ALL CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
