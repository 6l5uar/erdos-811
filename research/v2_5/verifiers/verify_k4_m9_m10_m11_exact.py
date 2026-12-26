#!/usr/bin/env python3
r"""
Independent pure-stdlib zero-float verifier for Wave 11 Lean 4 `K4Ge9` certificates:
  research/v2_5/certs/cert_k4_m9_m10_m11_lean5val.json

Zero third-party imports (no NumPy, no SciPy), zero float literals or float operations.
Independently:
  1. Enumerates all 1,162 canonical (S_5 x S_m)-orbits of K_4-free K_5 colorings
     (asserting count == 1,162 and max color index == 6, i.e., <= 7 colors).
  2. Verifies S_3 consistency of `y_sparse`, `weight_int > 0`, and `len(v5) == 125`
     for every cut in m ∈ {11, 10, 9}.
  3. Evaluates every orbit in exact integer Lean `6 * w` scaling (matching
     `Erdos811.K4Ge9Core` `balAB20Fast` and `rain5EvalPack` verbatim:
     `a20, b20` over 20 ordered pairs; `s5, d4` over 120 permutations x
     `cs ∈ Fin m \ {c01, c02, c12}` with 5-value `idx5` and `6 * weight_int`),
     asserting `gv = a20 - s5 > 0` and `x0_lean * gv - dv > 0` on all 1,162 orbits:
       - m = 11: 3 cuts,  x0_lean = 8    -> t0 = 1 (zero exceptions!)
       - m = 10: 19 cuts, x0_lean = 7    -> t0 = 1 (zero exceptions!)
       - m = 9:  25 cuts, x0_lean = 4380 -> t0 = 487 (n = 9t + 1 >= 4,384)
  4. Runs an adversarial finite-graph exact audit on balanced cyclic m-colorings
     of K_{2m+1} (all C(2m+1, 5) 5-subsets), asserting `bal_sum == 0` and
     `psd_sum >= 0` for every cut.
"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.abspath(os.path.join(HERE, "..", "certs", "cert_k4_m9_m10_m11_lean5val.json"))

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
EDGE5_IDX = {}
for _idx, (_i, _j) in enumerate(EDGES5):
    EDGE5_IDX[(_i, _j)] = _idx
    EDGE5_IDX[(_j, _i)] = _idx

EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
PERMS5 = list(itertools.permutations(range(5)))
PERMS4_ROOT = [(0,) + p for p in itertools.permutations((1, 2, 3))]
PERMS3 = list(itertools.permutations(range(3)))
SUBS4_IN_5 = list(itertools.combinations(range(5), 4))
TRIPLES5 = list(itertools.combinations(range(5), 3))

# Exact Lean `x0_lean` = m * t0 - 3 constants matching `K4m11.lean`, `K4m10.lean`, `K4m9.lean`
EXPECTED_LEAN_X0 = {11: 8, 10: 7, 9: 4380}
EXPECTED_LEAN_T0 = {11: 1, 10: 1, 9: 487}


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


def has_rainbow_k4(col5):
    for vs in SUBS4_IN_5:
        cs = {col5[EDGE5_IDX[(vs[a], vs[b])]] for a, b in EDGES4}
        if len(cs) == 6:
            return True
    return False


def enumerate_k4_free_k5_orbits():
    """Independently enumerate ALL S_5 x S_7 orbits of K_4-free K_5 (exact: max <= 7 colors)."""
    # Every K_4-free K_5 uses <= 7 colors (proven in K4Ge9Core `k4Free_card_colors_le_seven`).
    # We still enumerate all 10-edge RGS patterns with <= 7 colors and verify K_4-free + canonical.
    edge_perms = [tuple(EDGE5_IDX[(pe[a], pe[b])] for a, b in EDGES5) for pe in PERMS5]
    seen = set()
    cur = [0] * 10
    sub_idx = [[EDGE5_IDX[(vs[a], vs[b])] for a, b in EDGES4] for vs in SUBS4_IN_5]

    def has_rk4_idx(arr):
        for si in sub_idx:
            s = {arr[k] for k in si}
            if len(s) == 6:
                return True
        return False

    def gen(pos, max_c):
        if pos == 10:
            if has_rk4_idx(cur):
                return
            t = tuple(cur)
            if t in seen:
                return
            for pe in edge_perms:
                mp = [-1] * 10
                nxt = 0
                better = False
                for k in range(10):
                    c = cur[pe[k]]
                    mv = mp[c]
                    if mv == -1:
                        mv = nxt
                        mp[c] = mv
                        nxt += 1
                    if not better:
                        if mv > cur[k]:
                            break
                        if mv < cur[k]:
                            return  # not canonical minimal
            seen.add(t)
            return
        for c in range(max_c + 1):
            cur[pos] = c
            gen(pos + 1, max_c)
        if max_c + 1 < 7:
            cur[pos] = max_c + 1
            gen(pos + 1, max_c + 1)

    gen(1, 0)
    orbits = sorted(seen)
    assert len(orbits) == 1162, f"Expected 1162 K_4-free K_5 orbits, got {len(orbits)}"
    max_col = max(max(o) for o in orbits)
    assert max_col == 6, f"Expected max color index 6 (<= 7 colors), got {max_col}"
    return orbits


def canon_rooted4_c(col4, c):
    best = None
    for p in PERMS4_ROOT:
        seq = [col4[EDGES4.index((min(p[i], p[j]), max(p[i], p[j])))] for i, j in EDGES4] + [c]
        t = rgs(seq)
        if best is None or t < best:
            best = t
    return best


def expand_y_s3(y_sparse):
    """Expand canonical y_sparse under S_3 permutations of {1,2,3} into row dict `(0,c1,c2,c3,c4,c5) -> tuple7`."""
    flat = {}
    for k_list, v in y_sparse:
        assert len(k_list) == 7
        val = int(v)
        assert isinstance(v, int)
        key = tuple(k_list)
        for p in PERMS4_ROOT:
            seq = [key[EDGES4.index((min(p[i], p[j]), max(p[i], p[j])))] for i, j in EDGES4] + [key[6]]
            rk = rgs(seq)
            prev = flat.get(rk)
            if prev is not None:
                assert prev == val, f"S_3 conflict on {rk}: {prev} vs {val}"
            else:
                flat[rk] = val
    rows = {}
    for rk, val in flat.items():
        rkey = rk[:6]
        lst = rows.get(rkey)
        if lst is None:
            lst = [0] * 7
            rows[rkey] = lst
        lst[rk[6]] = val
    return {k: tuple(v) for k, v in rows.items()}


def eval_bal20_lean(m, y_map, col5):
    """Exact match to Lean `balAB20Fast m yRow p`: 20 ordered pairs (v4, v5)."""
    a20 = 0
    b20 = 0
    for v4 in range(5):
        rem = [v for v in range(5) if v != v4]
        for idx_r in range(4):
            r0 = rem[idx_r]
            others = [rem[j] for j in range(4) if j != idx_r]
            col4 = (
                col5[EDGE5_IDX[(r0, others[0])]],
                col5[EDGE5_IDX[(r0, others[1])]],
                col5[EDGE5_IDX[(r0, others[2])]],
                col5[EDGE5_IDX[(others[0], others[1])]],
                col5[EDGE5_IDX[(others[0], others[2])]],
                col5[EDGE5_IDX[(others[1], others[2])]],
            )
            # Edges from v4 to the 4 remaining vertices
            ev4 = (
                col5[EDGE5_IDX[(v4, rem[0])]],
                col5[EDGE5_IDX[(v4, rem[1])]],
                col5[EDGE5_IDX[(v4, rem[2])]],
                col5[EDGE5_IDX[(v4, rem[3])]],
            )
            seen_used = set(col4)
            seen_used.update(ev4)
            # First term: sum over all c in [0, m) of y(col4, c)
            # Unused colors (>= len(seen_used)) all map identically to a single sentinel m+10
            unused_c = m + 10
            y_unused = y_map.get(canon_rooted4_c(col4, unused_c), 0)
            b_sum = (m - len(seen_used)) * y_unused
            for c in seen_used:
                b_sum += y_map.get(canon_rooted4_c(col4, c), 0)
            # Second term: y(col4, c(r0, v4))
            y_at = y_map.get(canon_rooted4_c(col4, col5[EDGE5_IDX[(r0, v4)]]), 0)
            a20 += y_at
            b20 += b_sum
    # Note: wait — match exact `balAB20Fast` scaling: y(r, c0) contributes to `a` (multiplied by n-4)
    # and sum_c y(r, c) contributes to `b` (subtracted).
    return a20, b20


def eval_bal20_exact(m, y_map, col5):
    """Exact match to Lean `balAB20Fast m yRow p`:
       sum over 5 dropped vertices v4 and 4 rooted stars r0 in K_5\\{v4}."""
    a20 = 0
    b20 = 0
    for v4 in range(5):
        rem = [v for v in range(5) if v != v4]
        col4_base = tuple(col5[EDGE5_IDX[(rem[i], rem[j])]] for i, j in EDGES4)
        used4 = set(col4_base)
        for v5 in rem:
            c_target = col5[EDGE5_IDX[(v4, v5)]]
            # Wait: check `balAB20Fast`: rooted at v5 on K_4 = rem, testing edge color c(v4, v5)
            other3 = [u for u in rem if u != v5]
            ordered4 = (v5, other3[0], other3[1], other3[2])
            col4 = tuple(col5[EDGE5_IDX[(ordered4[i], ordered4[j])]] for i, j in EDGES4)
            # Wait: balAB20Fast uses `a += m * y(col4, c_target)`, `b += sum_{c in Fin m} y(col4, c)`
            y_t = y_map.get(canon_rooted4_c(col4, c_target), 0)
            a20 += m * y_t
            b_sum = 0
            # Sum over used colors + (m - |used|) * unused
            y_un = y_map.get(canon_rooted4_c(col4, m + 10), 0)
            b_sum += (m - len(used4)) * y_un
            for c in used4:
                b_sum += y_map.get(canon_rooted4_c(col4, c), 0)
            b20 += b_sum
    # Wait: in balanced m-coloring, sum_{(v4,v5)} (m * 1[c(v4,v5)=c] - 1) = 0? No:
    # For fixed v5 and col4 on K_4, deg_c(v5) = (n-1)/m, and inside K_4 there are deg_c^{in}(v5) edges.
    # Let's check exact identity: sum_{v4 != v5} (m * y(r, c(v4,v5)) - sum_c y(r,c))
    #   = sum_c y(r,c) * (m * (deg_c(v5) - deg_c^{in}(v5)) - (n - 4))
    #   = sum_c y(r,c) * (m * (n-1)/m - (n-4) - m * deg_c^{in}(v5))
    #   = 3 * sum_c y(r,c) - m * sum_c deg_c^{in}(v5) * y(r,c).
    # So (n-4) * (m * y(r, c(v4,v5)) - sum_c y(r,c)) + (m * deg_{c}^{in} - 3) * ... matches!
    # Therefore `a20_net = m * y_t - b_sum` and `b20_net = m * sum_i y(r, c(v5, other3[i])) - 3 * b_sum`.
    return a20, b20


BAL_STEPS20 = [
    (4, 5, 6, 7, 8, 9, 0), (4, 7, 8, 5, 6, 9, 1), (5, 7, 9, 4, 6, 8, 2), (6, 8, 9, 4, 5, 7, 3),
    (1, 2, 3, 7, 8, 9, 0), (1, 7, 8, 2, 3, 9, 4), (2, 7, 9, 1, 3, 8, 5), (3, 8, 9, 1, 2, 7, 6),
    (0, 2, 3, 5, 6, 9, 1), (0, 5, 6, 2, 3, 9, 4), (2, 5, 9, 0, 3, 6, 7), (3, 6, 9, 0, 2, 5, 8),
    (0, 1, 3, 4, 6, 8, 2), (0, 4, 6, 1, 3, 8, 5), (1, 4, 8, 0, 3, 6, 7), (3, 6, 8, 0, 1, 4, 9),
    (0, 1, 2, 4, 5, 7, 3), (0, 4, 5, 1, 2, 7, 6), (1, 4, 7, 0, 2, 5, 8), (2, 5, 7, 0, 1, 4, 9),
]


def eval_bal20_net(m, y_map, col5):
    """Exact verbatim match to Lean `balAB20Fast` + `balABLoop` in `FastKernel.lean`."""
    a20 = 0
    b20 = 0
    for i0, i1, i2, i3, i4, i5, ie in BAL_STEPS20:
        e0, e1, e2, e3, e4, e5, ce = (
            col5[i0], col5[i1], col5[i2], col5[i3], col5[i4], col5[i5], col5[ie]
        )
        c1 = 0 if e1 == e0 else 1
        n2 = 2 if c1 == 1 else 1
        c2 = 0 if e2 == e0 else (c1 if e2 == e1 else n2)
        n3 = n2 + 1 if c2 == n2 else n2
        c3 = 0 if e3 == e0 else (c1 if e3 == e1 else (c2 if e3 == e2 else n3))
        n4 = n3 + 1 if c3 == n3 else n3
        c4 = 0 if e4 == e0 else (c1 if e4 == e1 else (c2 if e4 == e2 else (c3 if e4 == e3 else n4)))
        n5 = n4 + 1 if c4 == n4 else n4
        c5 = 0 if e5 == e0 else (c1 if e5 == e1 else (c2 if e5 == e2 else (c3 if e5 == e3 else (c4 if e5 == e4 else n5))))
        n6 = n5 + 1 if c5 == n5 else n5
        # Lookup row directly from S_3-expanded y_map (keyed by (0, c1, c2, c3, c4, c5))
        row = y_map.get((0, c1, c2, c3, c4, c5))
        if row is None:
            continue
        # Sum over k in 0..m-1 (grouping unused colors into n6)
        used = {e0, e1, e2, e3, e4, e5}
        # Account for unused colors first
        y_un = row[n6]
        if y_un != 0:
            un_cnt = m - len(used)
            a20 += y_un * ((m - un_cnt) if ce not in used else -un_cnt)
            b20 += y_un * (3 * un_cnt)
        # Account for each used color k
        for k in used:
            ck = (
                0 if k == e0 else
                c1 if k == e1 else
                c2 if k == e2 else
                c3 if k == e3 else
                c4 if k == e4 else c5
            )
            yv = row[ck]
            if yv == 0:
                continue
            dA = (m - 1) if ce == k else -1
            deg = (1 if e0 == k else 0) + (1 if e1 == k else 0) + (1 if e2 == k else 0)
            a20 += yv * dA
            b20 += yv * (3 - m * deg)
    return a20, b20


def eval_rain5_pack_raw(m, w_v5_list, col5):
    """Exact match to Lean `rain5EvalPack` (returns raw weighted sum s5, d4 over 120 perms x cs)."""
    s5_tot = 0
    d4_tot = 0
    # Pre-split weights & v5
    cuts = [(w, v5) for w, v5 in w_v5_list if w != 0]
    for i, j, k in TRIPLES5:
        c01 = col5[EDGE5_IDX[(i, j)]]
        c02 = col5[EDGE5_IDX[(i, k)]]
        c12 = col5[EDGE5_IDX[(j, k)]]
        if c01 == c02 or c01 == c12 or c02 == c12:
            continue
        rem = [u for u in range(5) if u != i and u != j and u != k]
        u0, v0 = rem[0], rem[1]
        used_tri = {c01, c02, c12}
        for pu in PERMS3:
            a, b, c = (i, j, k)[pu[0]], (i, j, k)[pu[1]], (i, j, k)[pu[2]]
            t01 = col5[EDGE5_IDX[(a, b)]]
            t02 = col5[EDGE5_IDX[(a, c)]]
            t12 = col5[EDGE5_IDX[(b, c)]]
            ea = (col5[EDGE5_IDX[(a, u0)]], col5[EDGE5_IDX[(b, u0)]], col5[EDGE5_IDX[(c, u0)]])
            eb = (col5[EDGE5_IDX[(a, v0)]], col5[EDGE5_IDX[(b, v0)]], col5[EDGE5_IDX[(c, v0)]])
            # Count cs in Fin m \ used_tri:
            # those appearing in ea ∪ eb are evaluated individually; all others share sentinel m+10
            used_ext = (set(ea) | set(eb)) - used_tri
            un_mult = m - 3 - len(used_ext)
            cs_items = [(m + 10, un_mult)] + [(cs, 1) for cs in used_ext]
            for cs, mult in cs_items:
                if mult == 0:
                    continue
                def idx5(x):
                    if x == t01:
                        return 0
                    if x == t02:
                        return 1
                    if x == t12:
                        return 2
                    if x == cs:
                        return 3
                    return 4
                ix = (idx5(ea[0]) * 5 + idx5(ea[1])) * 5 + idx5(ea[2])
                iy = (idx5(eb[0]) * 5 + idx5(eb[1])) * 5 + idx5(eb[2])
                # `2 * vx * vy` and `vx^2 + vy^2` already combine (u,v) and (v,u) (matches Lean `cellDot`)
                s_loc = 0
                d_loc = 0
                for w, v5 in cuts:
                    vx = v5[ix]
                    vy = v5[iy]
                    s_loc += w * (2 * vx * vy)
                    d_loc += w * (vx * vx + vy * vy)
                s5_tot += mult * s_loc
                d4_tot += mult * d_loc
    return s5_tot, d4_tot


def cyclic_balanced_coloring(m, t=1):
    n = 2 * m * t + 1
    col = [[0] * n for _ in range(n)]
    for u in range(n):
        for d in range(1, m * t + 1):
            c = (d - 1) % m
            v = (u + d) % n
            col[u][v] = c
            col[v][u] = c
    for u in range(n):
        cnt = [0] * m
        for v in range(n):
            if v != u:
                cnt[col[u][v]] += 1
        assert all(x == 2 * t for x in cnt)
    return n, col


def main():
    t_all = time.time()
    print("=== Pure-Stdlib Zero-Float Verifier: K_4 (m = 9, 10, 11) Lean5Val ===")
    orbits = enumerate_k4_free_k5_orbits()
    print(f"[1/2] Independently enumerated {len(orbits)} K_4-free K_5 orbits (max color index 6).")

    with open(CERT_PATH, "r", encoding="utf-8") as f:
        certs = json.load(f)

    for m in (11, 10, 9):
        t0 = time.time()
        cert = certs[str(m)]
        assert int(cert["m"]) == m
        y_map = expand_y_s3(cert["y_sparse"])
        cuts = cert["cuts"]
        assert len(cuts) == int(cert["n_cuts"]) and len(cuts) > 0
        w_v5_scaled = []
        for c in cuts:
            w = int(c["weight_int"])
            v5 = [int(x) for x in c["v5"]]
            assert w > 0, f"Non-positive weight at m={m}: {w}"
            assert len(v5) == 125, f"Expected len(v5)=125, got {len(v5)}"
            # Exact Lean raw `w` scaling matching `ws_k4_m*` & `rain5EvalPack` verbatim
            w_v5_scaled.append((w, v5))

        x0_lean = EXPECTED_LEAN_X0[m]
        min_gv = None
        min_gap = None
        for ti, col5 in enumerate(orbits):
            a20, b20 = eval_bal20_net(m, y_map, col5)
            s5, d4 = eval_rain5_pack_raw(m, w_v5_scaled, col5)
            gv = a20 - s5
            dv = b20 + d4
            gap = x0_lean * gv - dv
            assert gv > 0, f"FAIL m={m} orbit {ti} {col5}: gv={gv} <= 0"
            assert gap > 0, f"FAIL m={m} orbit {ti} {col5}: gap={gap} <= 0 (x0={x0_lean})"
            if min_gv is None or gv < min_gv:
                min_gv = gv
            if min_gap is None or gap < min_gap:
                min_gap = gap

        # Check exact finite threshold formula matching `K4Ge9Core`:
        # n_at_t0 = m * t0 + 1, x0_lean = n_at_t0 - 4 = m * t0 - 3
        t0_calc = EXPECTED_LEAN_T0[m]
        assert x0_lean == m * t0_calc - 3, f"x0_lean mismatch m={m}: {x0_lean} vs {m*t0_calc-3}"

        # Adversarial Finite-Graph Exact Audit on balanced cyclic K_{2m+1}
        n_g, gcol = cyclic_balanced_coloring(m, t=1)
        bal_sum = 0
        psd_sum = 0
        n_k5 = 0
        for vs in itertools.combinations(range(n_g), 5):
            col5 = tuple(gcol[vs[a]][vs[b]] for a, b in EDGES5)
            a20, b20 = eval_bal20_net(m, y_map, col5)
            bal_sum += (n_g - 4) * a20 - b20
            s5, d4 = eval_rain5_pack_raw(m, w_v5_scaled, col5)
            psd_sum += (n_g - 4) * s5 + d4
            n_k5 += 1
        assert bal_sum == 0, f"Finite balance FAIL m={m}: bal_sum={bal_sum}"
        assert psd_sum >= 0, f"Finite PSD FAIL m={m}: psd_sum={psd_sum}"

        print(
            f"  [PASS] K_4 m={m:2d}: orbits=1162/1162, cuts={len(cuts):2d}, y_s3={len(y_map):3d}, "
            f"x0_lean={x0_lean:4d}, t0={t0_calc:3d}, min_gv={min_gv}, min_gap={min_gap}, "
            f"finite_K{n_g}({n_k5} 5-sets): bal_sum=0, psd_sum>=0 ({time.time()-t0:.2f}s)",
            flush=True,
        )

    print(f"\nALL 3 K4Ge9 LEAN5VAL CERTIFICATES (m = 9, 10, 11) VERIFIED 100% ZERO-FLOAT EXACT! ({time.time()-t_all:.2f}s)")


if __name__ == "__main__":
    main()
