r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY verifier for 6-Vertex Flag6 C_6 (m = 7)
restricted exact Farkas certificates in research/v1_5/certs/c6_m7_flag6_fano_cert.json.

Verifies independently from scratch using pure Python int / Fraction arithmetic:
  1. Fano triples (GL(3,2), |Aut|=168) and K6-lift triples (|F|=10, |Aut|=60).
  2. Complete K_3 -> K_4 -> K_5 -> K_6 canonical orbit enumeration for each family:
     - K3_Orb14_Fano   (5,935 K6 orbits: 5,895 C6-free, 40 C6-containing; 219 K5 orbits)
     - P3_Orb14_Fano   (4,300 K6 orbits: 4,300 C6-free, 0 C6-containing; 142 K5 orbits)
     - P3_Orb13_K6lift (4,455 K6 orbits: 4,455 C6-free, 0 C6-containing; 175 K5 orbits)
  3. Exact K_8 (F_2^3) finite-graph balance identity with ZERO Fraction residual across all rows.
  4. Exact equivalence of direct (A^T y)[j] and W_canon[gamma][p][c] on ALL K_6 orbits.
  5. Exact positive Farkas gap mu > 0 on all C6-free orbits, finite threshold n_0 = 7*t_0 + 1,
     asymptotic C_6 density lower bound, and quantitative defect stability delta_0.
"""
import itertools
import json
import math
import os
import sys
import time
from collections import defaultdict
from fractions import Fraction

VERIFIERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(VERIFIERS_DIR, ".."))
CERT_PATH = os.path.join(V15_DIR, "certs", "c6_m7_flag6_fano_cert.json")


def build_gl32():
    gl = []
    for b1 in range(1, 8):
        for b2 in range(1, 8):
            if b2 == b1:
                continue
            b12 = b1 ^ b2
            for b3 in range(1, 8):
                if b3 in (b1, b2, b12):
                    continue
                p = [0] * 7
                for mask in range(1, 8):
                    v = 0
                    if mask & 1:
                        v ^= b1
                    if mask & 2:
                        v ^= b2
                    if mask & 4:
                        v ^= b3
                    p[mask - 1] = v - 1
                gl.append(tuple(p))
    assert len(gl) == 168
    return gl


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
    for p in itertools.permutations((1, 2, 3, 4, 5)):
        if p[0] > p[4]:
            continue
        c0 = adj[0][p[0]]
        c1 = adj[p[0]][p[1]]
        if c1 == c0:
            continue
        c2 = adj[p[1]][p[2]]
        if c2 == c0 or c2 == c1:
            continue
        c3 = adj[p[2]][p[3]]
        if c3 == c0 or c3 == c1 or c3 == c2:
            continue
        c4 = adj[p[3]][p[4]]
        if c4 == c0 or c4 == c1 or c4 == c2 or c4 == c3:
            continue
        c5 = adj[p[4]][0]
        if c5 not in (c0, c1, c2, c3, c4):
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


def enumerate_family(triples, aut_group, mode):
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
    orbs5 = None
    for k in (4, 5, 6):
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
                            mask &= tbl[adj[u][w]][cwv]
                            mask &= tbl[adj[u][j]][cwv]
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
        if k == 5:
            orbs5 = nxt
        cur = nxt

    edges5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]

    def tuple_to_adj5(g_t):
        a5 = [[-1] * 5 for _ in range(5)]
        for kk, (u, v) in enumerate(edges5):
            a5[u][v] = a5[v][u] = g_t[kk]
        return a5

    orbits5 = sorted(orbs5.keys())
    adjs5 = [tuple_to_adj5(o) for o in orbits5]
    orbits6 = sorted(cur.keys())
    adjs6 = [cur[o] for o in orbits6]
    return orbits5, adjs5, orbits6, adjs6, canon_fns[5], canon_fns[6]


def verify_k8_exact_identity(orbits5, adjs5, orbits6, adjs6, canon5, canon6):
    orb5_idx = {o: i for i, o in enumerate(orbits5)}
    orb6_idx = {o: i for i, o in enumerate(orbits6)}
    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]

    p6_k8 = [Fraction(0, 1)] * len(orbits6)
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        assert not has_rainbow_c6(a6)
        p6_k8[orb6_idx[canon6(a6)]] += Fraction(1, 28)
    assert sum(p6_k8) == Fraction(1, 1)

    p5_k8 = [Fraction(0, 1)] * len(orbits5)
    for sub in itertools.combinations(range(8), 5):
        a5 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(5)] for i in range(5)]
        p5_k8[orb5_idx[canon5(a5)]] += Fraction(1, 56)
    assert sum(p5_k8) == Fraction(1, 1)

    # Accumulate (A_all @ p6_k8) directly on active K_8 6-orbits
    lhs = defaultdict(Fraction)
    f67 = Fraction(6, 7)
    f17 = Fraction(1, 7)
    for oi, w6 in enumerate(p6_k8):
        if w6 == 0:
            continue
        a6 = adjs6[oi]
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = orb5_idx[g_t]
            wt = w6 / (6 * len(maps))
            for seq, g in maps:
                for pos5 in range(5):
                    col_edge = g[a6[verts5[seq[pos5]]][x]]
                    for c_tgt in range(7):
                        lhs[(gid, pos5, c_tgt)] += wt * (f67 if col_edge == c_tgt else -f17)

    # Check exact Fraction(0, 1) match on EVERY (gid, pos5, c_tgt)
    f47 = Fraction(4, 7)
    checked = 0
    for gid, a5 in enumerate(adjs5):
        p5_g = p5_k8[gid]
        for pos5 in range(5):
            for c_tgt in range(7):
                d_s5 = sum(1 for w in range(5) if w != pos5 and a5[pos5][w] == c_tgt)
                rhs_val = ((f47 - d_s5) * p5_g) / 3
                assert lhs.get((gid, pos5, c_tgt), Fraction(0, 1)) == rhs_val
                checked += 1
    print(f"  [PASS] K_8 (F_2^3) exact finite-graph balance identity: 0 Fraction residual on all {checked} rows!", flush=True)


def _fmt_frac(fr, digits=6):
    neg = fr < 0
    fr = -fr if neg else fr
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, dec = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{dec:0{digits}d}"


def verify_family(fam):
    t0 = time.time()
    label = fam["label"]
    mode = fam["mode"]
    triples = [tuple(t) for t in fam["triples"]]
    tset = {tuple(sorted(t)) for t in triples}
    print(f"\n=== Verifying {label} (mode={mode}) ===", flush=True)

    # Independently check family definition
    if "Orb14_Fano" in label:
        fano = build_fano_triples()
        assert sorted(tset) == fano
        aut_group = build_gl32()
        assert aut_group == compute_aut_group(triples)
    elif "Orb13_K6lift" in label:
        assert len(tset) == 10
        for t1, t2 in itertools.combinations(tset, 2):
            assert set(t1) & set(t2), "Must be intersecting"
        degs = sorted([sum(1 for t in tset if v in t) for v in range(7)], reverse=True)
        assert degs == [5, 5, 5, 5, 5, 5, 0]
        aut_group = compute_aut_group(triples)
        assert len(aut_group) == 60
    else:
        raise AssertionError(f"Unknown family label: {label}")

    orbits5, adjs5, orbits6, adjs6, canon5, canon6 = enumerate_family(triples, aut_group, mode)
    assert len(orbits5) == fam["n_k5"], f"Expected {fam['n_k5']} K5 orbits, got {len(orbits5)}"
    assert len(orbits6) == fam["n_k6_all"], f"Expected {fam['n_k6_all']} K6 orbits, got {len(orbits6)}"

    c6_free = [not has_rainbow_c6(a6) for a6 in adjs6]
    n_c6f = sum(1 for x in c6_free if x)
    n_c6c = len(orbits6) - n_c6f
    assert n_c6f == fam["n_k6_c6free"]
    assert n_c6c == fam["n_k6_c6containing"]
    print(f"  Re-enumerated K5={len(orbits5)}, K6={len(orbits6)} (C6-free={n_c6f}, C6-cont={n_c6c}) in {time.time()-t0:.2f}s", flush=True)

    if label == "K3_Orb14_Fano":
        verify_k8_exact_identity(orbits5, adjs5, orbits6, adjs6, canon5, canon6)

    orb5_idx = {o: i for i, o in enumerate(orbits5)}
    n5 = len(orbits5)

    # Precompute canonical K5 automorphism maps & K6 -> (gid, x, maps) decomposition
    id_seq5 = [0, 1, 2, 3, 4]
    id_col7 = (0, 1, 2, 3, 4, 5, 6)
    aut5_maps = []
    for gid, a5 in enumerate(adjs5):
        g_t, maps = canon5(a5, return_maps=True)
        assert g_t == orbits5[gid]
        assert (id_seq5, id_col7) in maps
        aut5_maps.append(maps)

    k6_decomp = []
    for a6 in adjs6:
        lst = []
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = orb5_idx[g_t]
            seq0, g0 = maps[0]
            c_star = tuple(g0[a6[verts5[seq0[p]]][x]] for p in range(5))
            # Also store raw edge colors under all maps for independent direct check
            mapped_edges = [tuple(g[a6[verts5[seq[pos5]]][x]] for pos5 in range(5)) for seq, g in maps]
            lst.append((gid, c_star, mapped_edges))
        k6_decomp.append(lst)

    # Verify each dual certificate in exact Fraction
    # Exact defect penalty factor on a bad K_6:
    # - K3 mode: bad triangle (3 verts) avoided by at most 3/6 = 1/2 of the 6 vertex deletions.
    # - P3 mode: bad rainbow P_3 (4 verts) avoided by at most 4/6 = 2/3 of the 6 vertex deletions.
    f47 = Fraction(4, 7)
    bad_factor = Fraction(1, 2) if mode == "K3" else Fraction(2, 3)
    subset_blowup = 20 if mode == "K3" else 15

    for cert_name, cert in fam["certificates"].items():
        y = [[[0] * 7 for _ in range(5)] for _ in range(n5)]
        for gt_list, pos5, c_tgt, iv in cert["entries"]:
            gid = orb5_idx[tuple(gt_list)]
            y[gid][pos5][c_tgt] = int(iv)

        # Row sums 7 * y[gid][pos5][c] - sum_{c'} y[gid][pos5][c'] (pure int!)
        y_centered_num = [[[0] * 7 for _ in range(5)] for _ in range(n5)]
        for gid in range(n5):
            for pos5 in range(5):
                rs = sum(y[gid][pos5])
                for c in range(7):
                    y_centered_num[gid][pos5][c] = 7 * y[gid][pos5][c] - rs

        # Build exact W_canon[gid][p][c] as Fraction, and exact beta[gid] as Fraction
        W_canon = [[[Fraction(0, 1)] * 7 for _ in range(5)] for _ in range(n5)]
        beta = [Fraction(0, 1)] * n5
        c_bad = Fraction(0, 1)
        for gid in range(n5):
            a5 = adjs5[gid]
            b_sum = Fraction(0, 1)
            for pos5 in range(5):
                for c_tgt in range(7):
                    yv = y[gid][pos5][c_tgt]
                    if yv:
                        d_s5 = sum(1 for w in range(5) if w != pos5 and a5[pos5][w] == c_tgt)
                        b_sum += yv * (f47 - d_s5)
            beta[gid] = b_sum

            maps = aut5_maps[gid]
            denom = 7 * len(maps)
            yc = y_centered_num[gid]
            min_star = Fraction(0, 1)
            for p in range(5):
                best_c = None
                for c in range(7):
                    tot = 0
                    for tau, h in maps:
                        pos5 = tau.index(p)
                        tot += yc[pos5][h[c]]
                    w_pc = Fraction(tot, denom)
                    W_canon[gid][p][c] = w_pc
                    if best_c is None or w_pc < best_c:
                        best_c = w_pc
                min_star += best_c
            if -min_star > c_bad:
                c_bad = -min_star

        beta_max = max(beta)

        # Evaluate (A^T y)[oi] on ALL orbits via BOTH direct & W_canon formulas!
        mu = None
        min_c6c = Fraction(0, 1)
        has_c6c = False
        for oi, dlist in enumerate(k6_decomp):
            val_direct = Fraction(0, 1)
            val_wc = Fraction(0, 1)
            for gid, c_star, mapped_edges in dlist:
                yc = y_centered_num[gid]
                tot_int = 0
                for edge_tup in mapped_edges:
                    for pos5 in range(5):
                        tot_int += yc[pos5][edge_tup[pos5]]
                val_direct += Fraction(tot_int, 42 * len(mapped_edges))

                wg = W_canon[gid]
                s_wc = Fraction(0, 1)
                for p in range(5):
                    s_wc += wg[p][c_star[p]]
                val_wc += s_wc / 6

            assert val_direct == val_wc, f"Mismatch on orbit {oi}: {val_direct} vs {val_wc}"
            if c6_free[oi]:
                if mu is None or val_direct < mu:
                    mu = val_direct
            else:
                if not has_c6c or val_direct < min_c6c:
                    min_c6c = val_direct
                    has_c6c = True

        assert mu > 0, f"Certificate {label}/{cert_name} failed: mu = {mu}"
        c_c6 = max(Fraction(0, 1), -min_c6c) if has_c6c else Fraction(0, 1)
        # Need n - 5 > beta_max / mu, with n = 7t + 1 -> 7t - 4 > beta_max / mu -> t > (beta_max/mu + 4)/7
        ratio_bn = beta_max / mu
        t0_exact = (math.floor(ratio_bn + 4) // 7) + 1
        if t0_exact < 1:
            t0_exact = 1
        n0_exact = 7 * t0_exact + 1
        assert Fraction(beta_max, n0_exact - 5) < mu
        if t0_exact > 1:
            assert Fraction(beta_max, 7 * (t0_exact - 1) - 4) >= mu

        asymp_c6 = (mu / (mu + c_c6)) if has_c6c else Fraction(1, 1)
        delta_0 = mu / (subset_blowup * (mu + bad_factor * c_bad))
        beta_pos = max(Fraction(0, 1), beta_max)
        mu_eff_t0 = mu - Fraction(beta_pos, n0_exact - 5)
        assert mu_eff_t0 > 0
        delta_t0 = mu_eff_t0 / (subset_blowup * (mu + bad_factor * c_bad))

        if mode == "K3":
            rho_t0 = (mu_eff_t0 / (mu + c_c6)) if has_c6c else Fraction(1, 1)
            scope_str = (
                f"forces rainbow C_6 for t>={t0_exact} (n>={n0_exact}, rho(t_0)>={_fmt_frac(rho_t0)}, "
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
            f"  [PASS] {label}::{cert_name}: mu={_fmt_frac(mu)} ({mu}), "
            f"beta_max={_fmt_frac(beta_max, 2)}, C_c6={_fmt_frac(c_c6, 4)}, C_bad={_fmt_frac(c_bad, 2)} | {scope_str}",
            flush=True,
        )


def main():
    t_start = time.time()
    print("[Zero-Float Exact Verifier: 6-Vertex Flag6 C_6 (m = 7)]", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    for fam in data["families"]:
        verify_family(fam)
    print(f"\nALL FLAG6 C_6 (m = 7) EXACT CERTIFICATES VERIFIED IN PURE FRACTION IN {time.time()-t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
