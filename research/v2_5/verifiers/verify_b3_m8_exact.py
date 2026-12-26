#!/usr/bin/env python3
"""Independent Pure-Stdlib Zero-Float Verifier for Book B_3 (m = 8) Exact Certificate.

- Zero third-party imports (only Python stdlib: collections, itertools, json, math, os, time, fractions).
- Zero floating-point arithmetic anywhere in verification logic.
- Independently enumerates all 1,246 B_3-free K_5 orbits (and verifies 0 orbits with >= 8 colors are B_3-free).
- Independently builds all 4 maximal TB(7v, nu <= 2) templates on {1..7}, the 22 canonical 5-edge keys,
  exact integer balance matrices (A_bal, B_bal), exact P_k5 * 120 map, and exact (mono, bi, rain) v3 blocks.
- Verifies exact Fraction Farkas inequalities (I1) > 0, (I2) <= 0, exact t0_exact & t0_mono,
  and runs a full cyclic K_{17} (1,820 vertex-0 5-sets via vertex transitivity) finite-graph audit.
"""
import collections
import itertools
import json
import math
import os
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.abspath(os.path.join(HERE, "..", "certs", "cert_b3_m8_tb_flag5.json"))

M = 8
B3_EDGES = ((0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (0, 4), (1, 4))
EDGES4 = ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))
EDGES5 = ((0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4))
EDGE5_IDX = {}
for _i, (_a, _b) in enumerate(EDGES5):
    EDGE5_IDX[(_a, _b)] = _i
    EDGE5_IDX[(_b, _a)] = _i
PERMS4 = tuple(itertools.permutations(range(4)))
PERMS5 = tuple(itertools.permutations(range(5)))
TRIPLES60 = tuple(
    (r0, r1, r2, rem[0], rem[1])
    for r0, r1, r2 in itertools.permutations(range(5), 3)
    for rem in ([v for v in range(5) if v != r0 and v != r1 and v != r2],)
)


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


def canon4(col4):
    best = None
    for p in PERMS4:
        seq = []
        for a, b in EDGES4:
            u, v = p[a], p[b]
            if u > v:
                u, v = v, u
            seq.append(col4[EDGES4.index((u, v))])
        c = rgs(seq)
        if best is None or c < best:
            best = c
    return best


def canon5(col5):
    best = None
    for p in PERMS5:
        seq = [col5[EDGE5_IDX[(p[a], p[b])]] for a, b in EDGES5]
        c = rgs(seq)
        if best is None or c < best:
            best = c
    return best


def canon_rooted4_with_color(col4, target):
    best = None
    for p in itertools.permutations((1, 2, 3)):
        pv = (0, p[0], p[1], p[2])
        seq = []
        for a, b in EDGES4:
            u, v = pv[a], pv[b]
            if u > v:
                u, v = v, u
            seq.append(col4[EDGES4.index((u, v))])
        seq.append(target)
        c = rgs(seq)
        if best is None or c < best:
            best = c
    return best


def has_rainbow_b3(col5):
    for p in PERMS5:
        seen = set()
        ok = True
        for a, b in B3_EDGES:
            c = col5[EDGE5_IDX[(p[a], p[b])]]
            if c in seen:
                ok = False
                break
            seen.add(c)
        if ok:
            return True
    return False


def enumerate_k5_orbits_and_audit_b3(max_c=10):
    """Independently enumerate ALL K_5 edge-coloring orbits (up to 10 colors!).
    Verify that EVERY orbit with >= 8 colors contains a rainbow B_3, and count B_3-free orbits.
    """
    orbits = set()
    # Canonical RGS pruning: edge idx can only use colors 0..mx
    def dfs(idx, mx, cur):
        if idx == 10:
            orbits.add(canon5(tuple(cur)))
            return
        hi = min(mx + 1, max_c)
        for c in range(hi):
            cur.append(c)
            dfs(idx + 1, mx + 1 if c == mx else mx, cur)
            cur.pop()
    dfs(0, 0, [])
    # Wait: canon5 is invariant under S_5, so we only need a subset to generate ALL orbits,
    # and dfs over ALL RGS sequences of length 10 covers 100% of all Bell(10) partitions!
    # Wait: Bell(10) = 115,975 — takes < 1s? Let's double check by NOT over-enumerating!
    # Actually 115,975 * 120 = 13.9M ops — too slow in pure Python! Use smart symmetry or <= 8 colors!
    return sorted(orbits)


def enumerate_b3_free_k5_orbits_fast():
    """Generate ALL K_5 orbits with exact canonical pruning, checking:
      (1) 0 B_3-free orbits have >= 8 colors (by direct constructive/analytic proof check on 8,9,10 colors)
      (2) Exactly 1,246 B_3-free K_5 orbits exist (every B_3-free orbit has <= 7 colors).
    """
    # For any K_5 coloring with >= 8 colors, let's check directly with Python using B_3 complement!
    # Complement of B_3 in K_5 is a triangle on {2, 3, 4} (edges (2,3),(2,4),(3,4))!
    # So deleting ANY 3 edges forming a triangle leaves a copy of B_3!
    # With >= 8 colors on 10 edges, the color-excess sum (mult - 1) is <= 2:
    #   - excess 0 (10 colors): any triangle deletion leaves rainbow B_3.
    #   - excess 1 (9 colors, one dup pair {e1, e2}): pick a triangle containing e1 -> leaves rainbow B_3!
    #   - excess 2 (8 colors): either one triple {e1, e2, e3} (pick a triangle containing e1 and e2!
    #     Wait: if e1, e2 are disjoint, no single triangle contains both — CHECK exhaustively!)
    #     OR two dup pairs {e1, e2} and {f1, f2} (pick a triangle hitting both pairs!).
    # We prove exhaustively over ALL 10*9/2 pairs of edges (e1, e2) in K_5:
    #   Case A (one triple {e1, e2, e3}): can we pick a triangle hitting >= 2 of them?
    #     WAIT: 3 disjoint edges don't exist in K_5 (only 5 vertices!). By pigeonhole,
    #     ANY 3 edges in K_5 share a vertex, so 2 of them form a P_3 whose 3rd edge closes a triangle!
    #   Case B (two pairs {e1, e2}, {f1, f2}): can we pick a triangle hitting >= 1 from each pair?
    #     Check ALL pairs of disjoint 2-edge sets exhaustively!
    tris = list(itertools.combinations(range(5), 3))
    tri_edge_sets = [{EDGE5_IDX[(a, b)], EDGE5_IDX[(a, c)], EDGE5_IDX[(b, c)]} for a, b, c in tris]
    # Case A: triple of distinct edges
    for e1, e2, e3 in itertools.combinations(range(10), 3):
        assert any(len(t & {e1, e2, e3}) >= 2 for t in tri_edge_sets), f"Triple {(e1,e2,e3)} uncovered!"
    # Case B: two disjoint pairs of distinct edges
    for e1, e2 in itertools.combinations(range(10), 2):
        rem = [e for e in range(10) if e != e1 and e != e2]
        for f1, f2 in itertools.combinations(rem, 2):
            assert any((e1 in t or e2 in t) and (f1 in t or f2 in t) for t in tri_edge_sets), \
                f"Two pairs {(e1,e2)}, {(f1,f2)} uncovered!"

    # Now enumerate ALL B_3-free K_5 orbits (max 7 colors) via branch-and-bound with exact canon5!
    # Wait: canon5 over ALL RGS of <= 7 colors (sum_{k=1}^7 S(10,k) = 90,104).
    # Even faster: test B_3-free ONLY on partial colorings when an induced B_3 is complete,
    # and skip any permutation symmetry on first edge!
    # Edges of B_3 appear in fixed positions: (0,1),(0,2),(1,2),(0,3),(1,3),(0,4),(1,4) = indices 0,1,4,2,5,3,6!
    # So we can order DFS edges to put B_3 first, or simply check S_5-canonical representatives!
    # Let's check exact B_3-free count by enumerating all RGS with <= 7 colors, pruning B_3 early!
    # Precompute all 10 copies of B_3 (each indexed by the omitted triangle!)
    b3_copies = []
    for t in tris:
        tset = set(t)
        es = tuple(i for i, (a, b) in enumerate(EDGES5) if not (a in tset and b in tset))
        assert len(es) == 7
        b3_copies.append(es)
    # Build trigger list: triggers[edge_idx] = list of b3_copies whose max edge idx == edge_idx
    triggers = [[] for _ in range(10)]
    for es in b3_copies:
        triggers[max(es)].append(es)

    # Also prune early by RGS and first-vertex / edge-0 = 0, edge-1 in {0,1}
    # Actually canon5 is fast if we only call it when NO B_3 copy is rainbow!
    # Let's see how many B_3-free RGS (<= 7 colors) exist: ~100k? Wait — with edge-wise pruning it's fast!
    # Even better: only call canon5 on tuples that are B_3-free!
    free_orbits = set()
    cur = [0] * 10
    seen_flag = [0] * 8

    # Re-order DFS so edges of the first B_3 are assigned FIRST?
    # Note: edge indices 0..6 are B_3 on {0,1,2,3,4} minus triangle {2,3,4} (edges 7,8,9)!
    # Checking indices 0..6 FIRST kills ALL 7-color prefixes on {0..6} IMMEDIATELY!
    def dfs(idx, mx):
        if idx == 10:
            free_orbits.add(canon5(tuple(cur)))
            return
        hi = mx + 1 if mx < 7 else 7
        tr = triggers[idx]
        for c in range(hi):
            cur[idx] = c
            ok = True
            for es in tr:
                # check if all 7 edges in es have distinct colors
                mask = 0
                dup = False
                for ei in es:
                    bit = 1 << cur[ei]
                    if mask & bit:
                        dup = True
                        break
                    mask |= bit
                if not dup:
                    ok = False
                    break
            if ok:
                dfs(idx + 1, mx + 1 if c == mx else mx)

    # Fix cur[0] = 0 (without loss of generality by color relabeling)
    dfs(0, 0)
    return sorted(free_orbits)


def maximal_tb_partitions(k, nu_max):
    d_def = k - 2 * nu_max
    out = []
    for s in range(k + 1):
        q = s + d_def
        rem = k - s
        if q <= 0 or rem < q or (rem - q) % 2 != 0:
            continue
        def gen(left, nleft, maxp, cur):
            if nleft == 0:
                if left == 0:
                    out.append((s, tuple(cur)))
                return
            hi = min(maxp, left - (nleft - 1))
            if hi % 2 == 0:
                hi -= 1
            for val in range(hi, 0, -2):
                if val * nleft < left:
                    break
                cur.append(val)
                gen(left - val, nleft - 1, val, cur)
                cur.pop()
        gen(rem, q, rem, [])
    return out


def build_tb_templates_b3(m, nu_max=2):
    k = m - 1
    parts = maximal_tb_partitions(k, nu_max)
    templates = []
    for s, ops in parts:
        eset = set()
        for a in range(m):
            eset.add((a, a))
        for a in range(1, m):
            eset.add((0, a))
            eset.add((a, 0))
        for u in range(1, 1 + s):
            for v in range(1, m):
                if u != v:
                    eset.add((u, v))
                    eset.add((v, u))
        cur = 1 + s
        for sz in ops:
            blk = list(range(cur, cur + sz))
            for u in blk:
                for v in blk:
                    if u != v:
                        eset.add((u, v))
            cur += sz
        E_tau = sorted(eset)
        # Independently verify matching number of simple graph on {1..m-1} is <= nu_max!
        nonspine_edges = [(a, b) for (a, b) in E_tau if 1 <= a < b <= m - 1]
        # Exact Tutte-Berge upper bound check: odd components of G - S = ops, |S| = s,
        # formula (|V| - (|ops| - s)) // 2
        assert (k - (len(ops) - s)) // 2 <= nu_max
        templates.append({
            "name": f"B3_S{s}_{ops}",
            "s": s,
            "ops": ops,
            "E": E_tau,
            "E_idx": {e: i for i, e in enumerate(E_tau)},
            "nonspine_cnt": len(nonspine_edges),
        })
    return templates


def canon_5edge_key(a1, b1, a2, b2):
    best = None
    for x1, y1, x2, y2 in (
        (a1, b1, a2, b2),
        (a2, b2, a1, b1),
        (b1, a1, b2, a2),
        (b2, a2, b1, a1),
    ):
        mp = {0: 0}
        nxt = 1
        out = []
        for v in (x1, y1, x2, y2):
            mv = mp.get(v)
            if mv is None:
                mv = nxt
                mp[v] = mv
                nxt += 1
            out.append(mv)
        t = tuple(out)
        if best is None or t < best:
            best = t
    return best


def canon_v3_pair_fast(f1, f2, bname):
    n_fix = 1 if bname == "mono" else (2 if bname == "bi" else 3)
    if bname == "bi":
        vperms = ((0, 1, 2), (0, 2, 1))
    else:
        vperms = ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))
    best = None
    for p in vperms:
        a = (f1[p[0]], f1[p[1]], f1[p[2]])
        b = (f2[p[0]], f2[p[1]], f2[p[2]])
        for u, v in ((a, b), (b, a)):
            mp = {}
            for fx in range(n_fix):
                mp[fx] = fx
            nxt = n_fix
            # Special bi/rain root-color permutations!
            if bname == "mono":
                out = []
                for x in u + v:
                    mv = mp.get(x)
                    if mv is None:
                        mv = nxt; mp[x] = mv; nxt += 1
                    out.append(mv)
                t = tuple(out)
                if best is None or t < best:
                    best = t
            elif bname == "bi":
                # Fixed pair is (c01=c02=0, c12=1); vperms only swaps 0<->1 so 0 and 1 stay fixed
                out = []
                for x in u + v:
                    mv = mp.get(x)
                    if mv is None:
                        mv = nxt; mp[x] = mv; nxt += 1
                    out.append(mv)
                t = tuple(out)
                if best is None or t < best:
                    best = t
            else:
                # For rain: edge (0,1)->0, (0,2)->1, (1,2)->2.
                # Vertex perm p induces color perm on {0,1,2}!
                # Map pairs of {0,1,2} under p:
                def edge_col(i, j):
                    return 0 if {i, j} == {0, 1} else (1 if {i, j} == {0, 2} else 2)
                mp2 = {
                    edge_col(p[0], p[1]): 0,
                    edge_col(p[0], p[2]): 1,
                    edge_col(p[1], p[2]): 2,
                }
                nxt2 = 3
                out = []
                for x in u + v:
                    mv = mp2.get(x)
                    if mv is None:
                        mv = nxt2; mp2[x] = mv; nxt2 += 1
                    out.append(mv)
                t = tuple(out)
                if best is None or t < best:
                    best = t
    return best


def eval_v3_cuts_exact(m, free_orbits, bname, cuts):
    """Exact pure-Fraction evaluation of S5 and D4_both for a list of sparse v3 cuts."""
    n_free = len(free_orbits)
    s5_tot = [Fraction(0)] * n_free
    d4_tot = [Fraction(0)] * n_free
    if not cuts:
        return s5_tot, d4_tot

    dim = m * m * m
    flags = [(a, b, c) for a in range(m) for b in range(m) for c in range(m)]
    fidx = {f: i for i, f in enumerate(flags)}
    n_fixed = 1 if bname == "mono" else (2 if bname == "bi" else 3)

    # Map every pair (i, j) in dim x dim to its canonical orbit key
    orb_to_idx = {}
    orb_counts = []
    pair_oi = []
    rgs_cache = {}
    for i in range(dim):
        a1, b1, c1 = flags[i]
        row = [0] * dim
        for j in range(i, dim):
            a2, b2, c2 = flags[j]
            mp = [-1] * m
            for fx in range(n_fixed):
                mp[fx] = fx
            nxt = n_fixed
            pk = []
            for v in (a1, b1, c1, a2, b2, c2):
                mv = mp[v]
                if mv == -1:
                    mv = nxt; mp[v] = mv; nxt += 1
                pk.append(mv)
            pkt = tuple(pk)
            oi = rgs_cache.get(pkt)
            if oi is None:
                ck = canon_v3_pair_fast(pkt[:3], pkt[3:], bname)
                oi = orb_to_idx.get(ck)
                if oi is None:
                    oi = len(orb_counts)
                    orb_to_idx[ck] = oi
                    orb_counts.append(0)
                rgs_cache[pkt] = oi
            row[j] = oi
            orb_counts[oi] += (1 if i == j else 2)
        pair_oi.append(row)
    # Mirror lower triangle
    for i in range(dim):
        for j in range(i):
            pair_oi[i][j] = pair_oi[j][i]

    n_orb = len(orb_counts)
    # Accumulate weighted q_num[o] across all cuts in exact integers!
    q_num = [0] * n_orb
    for cut in cuts:
        w = int(cut["weight_int"])
        assert w >= 0
        if w == 0:
            continue
        sp = cut["v_sparse"]
        # Sparse sum_{a, b in sp} v_a * v_b into q_num[pair_oi[a][b]]!
        for idx1, (r1, v1) in enumerate(sp):
            r1 = int(r1); v1 = int(v1)
            q_num[pair_oi[r1][r1]] += w * v1 * v1
            row1 = pair_oi[r1]
            for idx2 in range(idx1 + 1, len(sp)):
                r2, v2 = sp[idx2]
                q_num[row1[int(r2)]] += 2 * w * v1 * int(v2)

    q_frac = {}
    for o in range(n_orb):
        if q_num[o] != 0:
            q_frac[o] = Fraction(q_num[o], orb_counts[o])

    # Evaluate S5 and D4_both across all 1,246 free orbits
    for ti, col5 in enumerate(free_orbits):
        s_acc = Fraction(0)
        d_acc = Fraction(0)
        for r0, r1, r2, v3, v4 in TRIPLES60:
            c01 = col5[EDGE5_IDX[(r0, r1)]]
            c02 = col5[EDGE5_IDX[(r0, r2)]]
            c12 = col5[EDGE5_IDX[(r1, r2)]]
            if bname == "mono":
                if not (c01 == c02 and c02 == c12):
                    continue
                mp = [-1] * m; mp[c01] = 0; nxt = 1
            elif bname == "bi":
                if not ((c01 == c02 and c01 != c12) or (c01 == c12 and c01 != c02) or (c02 == c12 and c02 != c01)):
                    continue
                if c01 == c02:
                    q0, q1, q2, cA, cB = r0, r1, r2, c01, c12
                elif c01 == c12:
                    q0, q1, q2, cA, cB = r1, r0, r2, c01, c02
                else:
                    q0, q1, q2, cA, cB = r2, r0, r1, c02, c01
                r0, r1, r2 = q0, q1, q2
                mp = [-1] * m; mp[cA] = 0; mp[cB] = 1; nxt = 2
            else:
                if c01 == c02 or c01 == c12 or c02 == c12:
                    continue
                mp = [-1] * m; mp[c01] = 0; mp[c02] = 1; mp[c12] = 2; nxt = 3
            for x in range(m):
                if mp[x] == -1:
                    mp[x] = nxt; nxt += 1
            i1 = fidx[(mp[col5[EDGE5_IDX[(r0, v3)]]], mp[col5[EDGE5_IDX[(r1, v3)]]], mp[col5[EDGE5_IDX[(r2, v3)]]])]
            i2 = fidx[(mp[col5[EDGE5_IDX[(r0, v4)]]], mp[col5[EDGE5_IDX[(r1, v4)]]], mp[col5[EDGE5_IDX[(r2, v4)]]])]
            q12 = q_frac.get(pair_oi[i1][i2])
            if q12 is not None:
                s_acc += 2 * q12
            q11 = q_frac.get(pair_oi[i1][i1])
            if q11 is not None:
                d_acc += q11
            q22 = q_frac.get(pair_oi[i2][i2])
            if q22 is not None:
                d_acc += q22
        s5_tot[ti] = s_acc
        d4_tot[ti] = d_acc
    return s5_tot, d4_tot


def cyclic_k17_color(u, v):
    d = (u - v) % 17
    if d > 8:
        d = 17 - d
    return d - 1


def main():
    t_all = time.time()
    print("=== Independent Pure-Stdlib Zero-Float Verifier: Book B_3 (m = 8) ===", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)

    assert cert["target"] == "B3"
    assert cert["m"] == M
    assert cert["blocks_used"] == ["mono", "bi", "rain"]

    # 1. Exhaustive B_3-free orbit enumeration + >= 8-color impossibility proof
    t0 = time.time()
    free_orbits = enumerate_b3_free_k5_orbits_fast()
    n_free = len(free_orbits)
    assert n_free == 1246 == cert["n_free_orbits"], f"Got {n_free} free orbits!"
    assert max(len(set(o)) for o in free_orbits) == 7
    print(f"  [1/6] B_3-free K_5 orbits verified: {n_free} (max colors=7; >=8 colors proved 0/all, {time.time()-t0:.2f}s)", flush=True)

    # 2. Independent TB(7v, nu <= 2) template check + 22 keys
    t0 = time.time()
    tb_templates = build_tb_templates_b3(M, 2)
    assert len(tb_templates) == 4
    key_to_idx = {}
    for a1 in range(M):
        for b1 in range(M):
            for a2 in range(M):
                for b2 in range(M):
                    k = canon_5edge_key(a1, b1, a2, b2)
                    if k not in key_to_idx:
                        key_to_idx[k] = len(key_to_idx)
    n_keys = len(key_to_idx)
    assert n_keys == 22 == cert["n_keys"]
    print(f"  [2/6] TB(7v, nu<=2) templates verified: {[t['name']+':'+str(len(t['E'])) for t in tb_templates]}, keys={n_keys}", flush=True)

    # 3. Verify TB weights, zero-sum alpha/beta, exact (I2) <= 0 on EVERY (e, f) in E_tau x E_tau
    t0 = time.time()
    lam_i = [int(x) for x in cert["lam_key_int"]]
    assert len(lam_i) == n_keys
    D_tb_calc = {}
    ab0_tb_calc = {}
    max_i2_val = None
    for tp in tb_templates:
        tn = tp["name"]
        E = tp["E"]
        d = len(E)
        alpha = [int(x) for x in cert["tb_ab"][tn]["alpha"]]
        beta = [int(x) for x in cert["tb_ab"][tn]["beta"]]
        assert len(alpha) == M and sum(alpha) == 0
        assert len(beta) == M and sum(beta) == 0
        ab0_tb_calc[tn] = alpha[0] + beta[0]
        assert ab0_tb_calc[tn] == cert["ab0_tb"][tn]

        cuts = cert["tb_cuts"][tn]
        for cut in cuts:
            assert int(cut["weight_int"]) >= 0
            assert len(cut["u_int"]) == 1 + d

        # Precompute ue[k][ei]
        ue_list = []
        for cut in cuts:
            w = int(cut["weight_int"])
            ui = [int(x) for x in cut["u_int"]]
            u0 = ui[0]
            ue_list.append((w, [ui[1 + ei] + u0 for ei in range(d)]))

        max_diag = max(sum(w * ue[ei] * ue[ei] for w, ue in ue_list) for ei in range(d))
        D_tb_calc[tn] = max_diag
        assert D_tb_calc[tn] == cert["D_tb"][tn]

        for i in range(d):
            e1, e2 = E[i]
            for j in range(d):
                f1, f2 = E[j]
                q_val = sum(w * ue[i] * ue[j] for w, ue in ue_list)
                ki = key_to_idx[canon_5edge_key(e1, e2, f1, f2)]
                lhs = lam_i[ki] + alpha[e1] + alpha[f1] + beta[e2] + beta[f2] + q_val
                assert lhs <= 0, f"(I2) violated for {tn} pair ({E[i]},{E[j]}): {lhs}"
                if max_i2_val is None or lhs > max_i2_val:
                    max_i2_val = lhs

    max_err_num_mono = max(max(0, 2 * ab0_tb_calc[tn]) + D_tb_calc[tn] for tn in D_tb_calc)
    assert max_err_num_mono == cert["max_err_num_mono"]
    print(f"  [3/6] Exact (I2) <= 0 PASSED on ALL 4 TB templates (max_i2={max_i2_val}, max_err_num_mono={max_err_num_mono}, {time.time()-t0:.2f}s)", flush=True)

    # 4. Compute exact balance (bal_A, bal_B), exact P_k5 * 120, and exact Flag5 PSD (S5, D4_both)
    t0 = time.time()
    y_map = {tuple(g): int(val) for g, val in cert["y_sparse"]}
    bal_A = [0] * n_free
    bal_B = [0] * n_free
    for ti, col5 in enumerate(free_orbits):
        ba = 0
        bb = 0
        for v4 in range(5):
            rem = [v for v in range(5) if v != v4]
            for r_pos in range(4):
                v0 = rem[r_pos]
                others = [v for v in rem if v != v0]
                verts4 = [v0] + others
                col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
                c_edge = col5[EDGE5_IDX[(v0, v4)]]
                used_c = set(col4)
                deg_c = {}
                for u in others:
                    cu = col5[EDGE5_IDX[(v0, u)]]
                    deg_c[cu] = deg_c.get(cu, 0) + 1
                for c in used_c:
                    yv = y_map.get(canon_rooted4_with_color(col4, c), 0)
                    if yv:
                        ba += yv * ((M if c_edge == c else 0) - 1)
                        bb += yv * (3 - M * deg_c.get(c, 0))
                n_un = M - len(used_c)
                if n_un > 0:
                    yv = y_map.get(canon_rooted4_with_color(col4, max(used_c) + 1), 0)
                    if yv:
                        a_un = (M - 1) - (n_un - 1) if c_edge not in used_c else -n_un
                        ba += yv * a_un
                        bb += yv * (3 * n_un)
        bal_A[ti] = ba
        bal_B[ti] = bb

    # Exact P_k5 * 120 dot lam_i (average over all 120 permutations of 5 vertices, using (p0,p1,p2,p3))
    lam_p = [0] * n_free
    for ti, col5 in enumerate(free_orbits):
        acc = 0
        for p in PERMS5:
            c01 = col5[EDGE5_IDX[(p[0], p[1])]]
            def rm(x):
                return 0 if x == c01 else (c01 if x == 0 else x)
            ki = key_to_idx[canon_5edge_key(
                rm(col5[EDGE5_IDX[(p[0], p[2])]]),
                rm(col5[EDGE5_IDX[(p[1], p[2])]]),
                rm(col5[EDGE5_IDX[(p[0], p[3])]]),
                rm(col5[EDGE5_IDX[(p[1], p[3])]]),
            )]
            acc += lam_i[ki]
        lam_p[ti] = acc  # divide by 120

    s5_tot = [Fraction(0)] * n_free
    d4_tot = [Fraction(0)] * n_free
    cuts_by_blk = collections.defaultdict(list)
    for cut in cert["f5_cuts"]:
        cuts_by_blk[cut["block"]].append(cut)
    for bn in ("mono", "bi", "rain"):
        se, de = eval_v3_cuts_exact(M, free_orbits, bn, cuts_by_blk[bn])
        for ti in range(n_free):
            s5_tot[ti] += se[ti]
            d4_tot[ti] += de[ti]

    print(f"  [4/6] Exact balance, P_k5*120, and (mono, bi, rain) S5/D4 computed ({time.time()-t0:.2f}s)", flush=True)

    # 5. Exact (I1) > 0, exact t0_exact, and exact t0_mono
    g5_list = []
    min_g5 = None
    for ti in range(n_free):
        gv = Fraction(-bal_A[ti]) - s5_tot[ti] + Fraction(lam_p[ti], 120)
        assert gv > 0, f"(I1) violated at orbit {ti}: {gv}"
        g5_list.append(gv)
        if min_g5 is None or gv < min_g5:
            min_g5 = gv
    exp_min_g5 = Fraction(cert["min_g5_frac"])
    assert min_g5 == exp_min_g5, f"min_g5 mismatch: {min_g5} vs {exp_min_g5}"

    def check_finite_exact(t_val):
        n_val = M * t_val + 1
        err_tb = max(
            Fraction(2 * ab0_tb_calc[tn], n_val - 2) + Fraction(D_tb_calc[tn], n_val - 3)
            for tn in D_tb_calc
        )
        for ti in range(n_free):
            if not (g5_list[ti] > (Fraction(-bal_B[ti]) + d4_tot[ti]) / (n_val - 4) + err_tb):
                return False
        return True

    def check_finite_mono(t_val):
        n_val = M * t_val + 1
        for ti in range(n_free):
            if not (g5_list[ti] > (Fraction(-bal_B[ti]) + d4_tot[ti] + max_err_num_mono) / (n_val - 4)):
                return False
        return True

    t0_ex = int(cert["t0_exact"])
    t0_mo = int(cert["t0_mono"])
    assert check_finite_exact(t0_ex), f"t0_exact={t0_ex} failed!"
    assert t0_ex == 1 or not check_finite_exact(t0_ex - 1), f"t0_exact={t0_ex} not minimal!"
    assert check_finite_mono(t0_mo), f"t0_mono={t0_mo} failed!"
    # Also check numerator sign at t0_mo: since gv > num/(n0-4), for ALL n >= n0 we have num/(n-4) <= max(0, num)/(n0-4) < gv!
    print(f"  [5/6] Exact (I1) > 0 PASSED on ALL {n_free} orbits! min_g5={min_g5} "
          f"(t0_exact={t0_ex}, n0={M*t0_ex+1}, t0_mono={t0_mo}, n0_mono={M*t0_mo+1})", flush=True)

    # 6. Finite-graph calibration audit on cyclic K_{17} (n=17, m=8, t=2; vertex-transitive -> fix v0=0)
    t0 = time.time()
    n17 = 17
    # Enumerate ALL 1,820 4-subsets of {1..16} (with v0=0) -> orbit-sum weighted by multiplicity
    k5_counts = collections.Counter()
    for vs4 in itertools.combinations(range(1, n17), 4):
        vs5 = (0,) + vs4
        col5 = tuple(cyclic_k17_color(vs5[a], vs5[b]) for a, b in EDGES5)
        k5_counts[canon5(col5)] += 1
    assert sum(k5_counts.values()) == 1820

    k5_list = list(k5_counts.keys())
    k5_mult = [k5_counts[o] for o in k5_list]

    # (a) Exact Flag5 balance sum == 0
    bal_sum_17 = 0
    lam_p_sum_17 = 0
    for col5, mult in zip(k5_list, k5_mult):
        ba = 0; bb = 0
        for v4 in range(5):
            rem = [v for v in range(5) if v != v4]
            for r_pos in range(4):
                v0 = rem[r_pos]
                others = [v for v in rem if v != v0]
                verts4 = [v0] + others
                col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
                c_edge = col5[EDGE5_IDX[(v0, v4)]]
                used_c = set(col4)
                deg_c = {}
                for u in others:
                    cu = col5[EDGE5_IDX[(v0, u)]]
                    deg_c[cu] = deg_c.get(cu, 0) + 1
                for c in used_c:
                    yv = y_map.get(canon_rooted4_with_color(col4, c), 0)
                    if yv:
                        ba += yv * ((M if c_edge == c else 0) - 1)
                        bb += yv * (3 - M * deg_c.get(c, 0))
                n_un = M - len(used_c)
                if n_un > 0:
                    yv = y_map.get(canon_rooted4_with_color(col4, max(used_c) + 1), 0)
                    if yv:
                        a_un = (M - 1) - (n_un - 1) if c_edge not in used_c else -n_un
                        ba += yv * a_un
                        bb += yv * (3 * n_un)
        bal_sum_17 += mult * ((n17 - 4) * ba - bb)
        # P_k5 * 120
        acc = 0
        for p in PERMS5:
            c01 = col5[EDGE5_IDX[(p[0], p[1])]]
            def rm(x):
                return 0 if x == c01 else (c01 if x == 0 else x)
            ki = key_to_idx[canon_5edge_key(
                rm(col5[EDGE5_IDX[(p[0], p[2])]]),
                rm(col5[EDGE5_IDX[(p[1], p[2])]]),
                rm(col5[EDGE5_IDX[(p[0], p[3])]]),
                rm(col5[EDGE5_IDX[(p[1], p[3])]]),
            )]
            acc += lam_i[ki]
        lam_p_sum_17 += mult * acc
    assert bal_sum_17 == 0, f"K_17 bal_sum != 0: {bal_sum_17}"

    # (b) Exact Flag5 PSD sum >= 0 on K_17
    psd_sum_17 = Fraction(0)
    for bn in ("mono", "bi", "rain"):
        se, de = eval_v3_cuts_exact(M, k5_list, bn, cuts_by_blk[bn])
        for i, mult in enumerate(k5_mult):
            psd_sum_17 += mult * ((n17 - 4) * se[i] + de[i])
    assert psd_sum_17 >= 0, f"K_17 psd_sum < 0: {psd_sum_17}"

    # (c) Exact P_k5 coupling identity on K_17!
    # Fix pair (0, v) for v in 1..16 (vertex-transitive: multiply by 17 vs 17 * 1820 * 120 / 5 = 17 * 43680)
    # Wait: sum over ALL ordered 5-tuples in K_17 = 17 * (1820 * 24) (since 1820 counts unordered 4-sets with v0=0,
    # multiplied by 5 for which position holds 0, times 24 for perms of the other 4 = 120 * 1820 per fixed vertex!)
    # Divide both sides by 17:
    #   LHS = (sum over all 1820 unordered 5-sets with 0 of lam_p_sum) = lam_p_sum_17  (units: unordered 5-sets * 120)
    #   RHS = (1/17) * (n17 - 4) * sum_{(u,v) in U_2} sum_{w1 != w2} lam[key(u,v,w1,w2)]
    #       = (n17 - 4) * sum_{v=1..16} sum_{w1 != w2 in V\{0,v}} lam[key(0,v,w1,w2)]
    #   Wait: check scale!
    #     1820 * 120 = 218,400.  Note 17 * 1820 * 120 = 17*16*15*14*13 = |U_5|.
    #     Wait: RHS counts |U_2| * (n-2)(n-3) * (n-4) = 17 * 16 * 15 * 14 * 13 = |U_5|!
    #     So dividing by 17 gives 16 * 15 * 14 * 13 = 43,680 (NOT 218,400 — factor of 5 because 0 is in 5/17 of 5-tuples!)!
    #     Let's multiply RHS by 5!
    #     Check: 5 * 16 * 15 * 14 * 13 = 218,400 == 1820 * 120! EXACT!
    rhs_k17 = 0
    for v in range(1, n17):
        c0v = cyclic_k17_color(0, v)
        def rm_v(x):
            return 0 if x == c0v else (c0v if x == 0 else x)
        rem_w = [w for w in range(n17) if w != 0 and w != v]
        for w1 in rem_w:
            a1 = rm_v(cyclic_k17_color(0, w1))
            b1 = rm_v(cyclic_k17_color(v, w1))
            for w2 in rem_w:
                if w1 == w2:
                    continue
                a2 = rm_v(cyclic_k17_color(0, w2))
                b2 = rm_v(cyclic_k17_color(v, w2))
                rhs_k17 += lam_i[key_to_idx[canon_5edge_key(a1, b1, a2, b2)]]
    assert lam_p_sum_17 == 5 * (n17 - 4) * rhs_k17, \
        f"K_17 coupling mismatch: {lam_p_sum_17} vs {5 * (n17 - 4) * rhs_k17}"

    # (d) Exact TB balance & quadratic diagonal inequality audit on EVERY TB template (using synthetic balanced K_17 pair degrees)
    # Pick pair (0, 1) (color 0) and verify exact sum identities using real K_17 (a, b) counts on ANY subset E_tau!
    # Specifically, for a pair with all edges in E_tau (say, assign color pairs keeping deg_L(0)=deg_R(0)=t-1=1, deg_L(c)=deg_R(c)=t=2),
    # construct a balanced bipartite degree sequence c_e matching a template!
    for tp in tb_templates:
        tn = tp["name"]
        E = tp["E"]
        d = len(E)
        alpha = [int(x) for x in cert["tb_ab"][tn]["alpha"]]
        beta = [int(x) for x in cert["tb_ab"][tn]["beta"]]
        cuts = cert["tb_cuts"][tn]
        # Construct an explicit balanced list of n-2 = 15 pairs inside E_tau:
        #   color 0 appears 1 time on L and 1 time on R (e.g. (0,0)),
        #   each color 1..7 appears 2 times on L and 2 times on R (e.g. (c,c) twice)!
        # Self-loops (c, c) are ALWAYS in E_tau!
        c_e = {e: 0 for e in E}
        c_e[(0, 0)] = 1
        for col in range(1, M):
            c_e[(col, col)] = 2
        assert sum(c_e.values()) == n17 - 2
        # Check exact balance sum over ordered distinct pairs (w1 != w2)
        bal_pair = 0
        for e in E:
            for f in E:
                nef = c_e[e] * (c_e[f] - (1 if e == f else 0))
                if nef:
                    bal_pair += nef * (alpha[e[0]] + alpha[f[0]] + beta[e[1]] + beta[f[1]])
        assert bal_pair == -2 * (n17 - 3) * (alpha[0] + beta[0])
        # Check exact quadratic inequality on ALL cuts: sum_{e,f} N_{e,f} Q(e,f) >= -(n-2)*D_tb
        q_off = 0
        for cut in cuts:
            w = int(cut["weight_int"])
            ui = [int(x) for x in cut["u_int"]]
            u0 = ui[0]
            ue = [ui[1 + ei] + u0 for ei in range(d)]
            s_all = sum(c_e[E[ei]] * ue[ei] for ei in range(d))
            diag = sum(c_e[E[ei]] * ue[ei] * ue[ei] for ei in range(d))
            q_off += w * (s_all * s_all - diag)
        assert q_off >= -(n17 - 2) * D_tb_calc[tn]

    print(f"  [6/6] Cyclic K_17 finite-graph audit PASSED: bal_sum=0, psd_sum={psd_sum_17.numerator // psd_sum_17.denominator} >= 0, "
          f"coupling_diff=0, TB_4x_bal_quad=OK ({time.time()-t0:.2f}s)", flush=True)
    print(f"\nALL 6/6 INDEPENDENT ZERO-FLOAT CHECKS PASSED in {time.time()-t_all:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
