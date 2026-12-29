#!/usr/bin/env python3
"""
Pure-stdlib ZERO-FLOAT Exact Verifier for Wave 7:
  K_{2,4} (m = 9) Tutte-Berge (3,3,3) Dichotomy & Exact K_{10} (t = 1) Extremal Rigidity!

Proves (0 floats, 0 external deps, pure int/itertools):
  1. Exhaustive audit of ALL 18 tight Tutte-Berge partitions for (m = 9, nu <= 3):
     - 17/18 satisfy singles >= s + 1 (forcing mono(u, v) >= t - 1);
     - ONLY S = empty, comps = (3, 3, 3) allows mono(u, v) < t - 1.
     - Divisibility audit: (t + 1) | (3r - 4) exclusion sets for r in {3, 4, 5}.
  2. Exact symmetry-reduced K_{10} (m = 9, t = 1) classification:
     - WLOG vertex 0 fixed, M_0 = {(0,1),(2,3),(4,5),(6,7),(8,9)}, B_4 = Aut(M_0) (order 384).
     - Exact count: 3,808 / 40,320 valid row-1 permutations with a C_3 in H_{0,1};
       exact 14 canonical B_4-orbit representatives.
     - max_bad = 0  => 0 solutions (19,822 nodes) [hasRainbow_K24_m9_t1]
     - max_bad = 8  => 0 solutions (565,373 nodes) [EVERY 1-fact of K_10 has >= 9 rainbow-K_{2,4} pairs!]
     - max_bad = 9  => exactly 2 labeled solutions, equivalent under swap(2<->3, c1<->c2),
                       both isomorphic to Polygon(F_3^2, 1) (unique apex, 36 good pairs all (1,2,3,3),
                       induced order-9 abelian group of exponent 3!).
"""
import itertools
import time


def gen_parts(rem, maxc):
    if rem == 0:
        yield ()
        return
    for c in range(min(rem, maxc), 0, -1):
        for rest in gen_parts(rem - c, c):
            yield (c,) + rest


def has_c3_adj(adj_bits):
    for a in range(9):
        na = adj_bits[a]
        if na.bit_count() != 2:
            continue
        b = (na & -na).bit_length() - 1
        na2 = na ^ (1 << b)
        c = (na2 & -na2).bit_length() - 1
        if (adj_bits[b] >> c) & 1:
            return True
    return False


def pair_has_c3(col, u, v):
    adj = [0] * 9
    ru, rv = col[u], col[v]
    for w in range(10):
        if w == u or w == v:
            continue
        a, b = ru[w], rv[w]
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return has_c3_adj(adj)


def row1_has_c3(perm):
    adj = [0] * 9
    for i in range(8):
        a, b = i + 1, perm[i]
        if a == b:
            return False
        adj[a] |= 1 << b
        adj[b] |= 1 << a
    return has_c3_adj(adj)


def build_b4_and_reps():
    b4 = []
    for p_ord in itertools.permutations(range(4)):
        for mask in range(16):
            g = [0] * 8
            for k in range(4):
                fl = (mask >> k) & 1
                g[2 * k] = 2 * p_ord[k] + fl
                g[2 * k + 1] = 2 * p_ord[k] + (1 - fl)
            b4.append(tuple(g))
    assert len(b4) == 384

    valid = 0
    reps = []
    for perm in itertools.permutations(range(1, 9)):
        if not row1_has_c3(perm):
            continue
        valid += 1
        is_min = True
        for g in b4:
            cand = [0] * 8
            for i in range(8):
                cand[g[i]] = g[perm[i] - 1] + 1
            if tuple(cand) < perm:
                is_min = False
                break
        if is_min:
            reps.append(perm)
    assert valid == 3808
    assert len(reps) == 14
    return valid, reps


def run_k10_dfs(reps, max_bad):
    total_nodes = 0
    sols = []
    for r1 in reps:
        col = [[-2] * 10 for _ in range(10)]
        used = [0] * 10
        for i in range(10):
            col[i][i] = -1
        for i in range(1, 10):
            c = i - 1
            col[0][i] = col[i][0] = c
            used[0] |= 1 << c
            used[i] |= 1 << c
        for k in range(1, 5):
            a, b = 2 * k, 2 * k + 1
            col[a][b] = col[b][a] = 0
            used[a] |= 1
            used[b] |= 1
        for i in range(8):
            v = i + 2
            c = r1[i]
            col[1][v] = col[v][1] = c
            used[1] |= 1 << c
            used[v] |= 1 << c

        def dfs(u, v, bad_so_far):
            nonlocal total_nodes
            total_nodes += 1
            if v >= 10:
                nb = bad_so_far
                for u0 in range(u):
                    if not pair_has_c3(col, u0, u):
                        nb += 1
                        if nb > max_bad:
                            return
                if u == 8:
                    for u0 in range(9):
                        if not pair_has_c3(col, u0, 9):
                            nb += 1
                            if nb > max_bad:
                                return
                    sols.append([row[:] for row in col])
                    return
                dfs(u + 1, u + 2, nb)
                return
            if col[u][v] != -2:
                dfs(u, v + 1, bad_so_far)
                return
            avail = 511 & ~(used[u] | used[v])
            while avail:
                lb = avail & -avail
                c = lb.bit_length() - 1
                avail ^= lb
                col[u][v] = col[v][u] = c
                used[u] |= lb
                used[v] |= lb
                ok = True
                rem_u = 511 & ~used[u]
                for w in range(v + 1, 10):
                    if col[u][w] == -2 and (rem_u & ~used[w]) == 0:
                        ok = False
                        break
                if ok:
                    dfs(u, v + 1, bad_so_far)
                col[u][v] = col[v][u] = -2
                used[u] ^= lb
                used[v] ^= lb

        dfs(2, 3, 0)
    return total_nodes, sols


def bad_pairs(col):
    out = []
    for u in range(10):
        for v in range(u + 1, 10):
            if not pair_has_c3(col, u, v):
                out.append((u, v))
    return out


def relabel(col, vp, cp):
    out = [[-1] * 10 for _ in range(10)]
    for i in range(10):
        for j in range(10):
            if i != j:
                out[vp[i]][vp[j]] = cp[col[i][j]]
    return out


def check_f32_structure(col):
    bp = bad_pairs(col)
    assert len(bp) == 9
    apex_set = set(range(10))
    for u, v in bp:
        apex_set &= {u, v}
    assert len(apex_set) == 1
    apex = next(iter(apex_set))

    # Every non-apex pair has H_{u,v} component sizes (1, 2, 3, 3)
    for u in range(10):
        for v in range(u + 1, 10):
            if apex in (u, v):
                continue
            adj = [set() for _ in range(9)]
            for w in range(10):
                if w == u or w == v:
                    continue
                a, b = col[u][w], col[v][w]
                adj[a].add(b)
                adj[b].add(a)
            vis = set()
            cs = []
            for c in range(9):
                if c in vis:
                    continue
                q = [c]
                vis.add(c)
                sz = 0
                while q:
                    x = q.pop()
                    sz += 1
                    for y in adj[x]:
                        if y not in vis:
                            vis.add(y)
                            q.append(y)
                cs.append(sz)
            assert tuple(sorted(cs)) == (1, 2, 3, 3)

    # Deleting apex leaves an elementary abelian group F_3^2 of exponent 3
    base_v = 0 if apex != 0 else 1
    id_c = col[base_v][apex]
    vs = [v for v in range(10) if v != apex]
    c_of_v = {v: (id_c if v == base_v else col[base_v][v]) for v in vs}
    v_of_c = {c: v for v, c in c_of_v.items()}
    assert len(v_of_c) == 9
    op = {}
    for c1 in range(9):
        for c2 in range(9):
            op[(c1, c2)] = col[apex][v_of_c[c1]] if c1 == c2 else col[v_of_c[c1]][v_of_c[c2]]
    assert all(op[(c, id_c)] == c and op[(id_c, c)] == c for c in range(9))
    assert all(op[(a, b)] == op[(b, a)] for a in range(9) for b in range(9))
    assert all(op[(op[(a, b)], c)] == op[(a, op[(b, c)])] for a in range(9) for b in range(9) for c in range(9))
    assert all(op[(op[(a, a)], a)] == id_c for a in range(9))
    return apex


def main():
    t0 = time.time()
    print("[Zero-Float Exact Verifier: Wave 7 — K_{2,4} (m=9) Rigidity & K_{10} Extremality]", flush=True)

    # 1. Tutte-Berge dichotomy check for m = 9, nu <= 3
    n_tight = 0
    non_mono_forced = []
    for s in range(0, 4):
        for comp in gen_parts(9 - s, 9 - s):
            if s + sum(c // 2 for c in comp) == 3:
                n_tight += 1
                singles = sum(1 for c in comp if c == 1)
                if singles <= s:
                    non_mono_forced.append((s, comp))
    assert n_tight == 18
    assert non_mono_forced == [(0, (3, 3, 3))], f"Unexpected: {non_mono_forced}"
    print("  [PASS] TB (m=9, nu<=3): 18 tight types; 17/18 force mono>=t-1; ONLY (s=0,(3,3,3)) exempt!", flush=True)

    # 2. Divisibility exclusions (t + 1) | (3r - 4)
    for r, expected in ((3, [4]), (4, [1, 3, 7]), (5, [10])):
        d = 3 * r - 4
        # t >= 1 with (t+1) | d
        ex = [t for t in range(1, d + 1) if d % (t + 1) == 0]
        assert ex == expected, f"r={r}: {ex} != {expected}"
    print("  [PASS] Divisibility (t+1)|(3r-4) exact exclusions: r=3:{4}, r=4:{1,3,7}, r=5:{10}", flush=True)

    # 3. Exact B_4 orbit reduction & K_{10} classification
    valid, reps = build_b4_and_reps()
    print(f"  [PASS] Row 1 symmetry reduction: valid={valid}/40320, B_4-orbit reps={len(reps)}", flush=True)

    n0, s0 = run_k10_dfs(reps, 0)
    assert len(s0) == 0 and n0 == 19822, f"max_bad=0: {len(s0)}, {n0}"
    print(f"  [PASS] K_10 max_bad=0: 0 solutions ({n0} nodes) => hasRainbow_K24_m9_t1!", flush=True)

    n8, s8 = run_k10_dfs(reps, 8)
    assert len(s8) == 0, f"max_bad=8: {len(s8)}"
    print(f"  [PASS] K_10 max_bad=8: 0 solutions ({n8} nodes) => EVERY K_10 1-fact has >= 9 bad pairs!", flush=True)

    n9, s9 = run_k10_dfs(reps, 9)
    assert len(s9) == 2, f"max_bad=9: {len(s9)}"
    vp = [0, 1, 3, 2, 4, 5, 6, 7, 8, 9]
    cp = [0, 2, 1, 3, 4, 5, 6, 7, 8]
    assert relabel(s9[0], vp, cp) == s9[1]
    apex = check_f32_structure(s9[0])
    print(
        f"  [PASS] K_10 max_bad=9: 2 labeled solutions ({n9} nodes), isomorphic under (2<->3, c1<->c2), "
        f"unique apex={apex}, 36 good pairs all (1,2,3,3), F_3^2 verified!",
        flush=True,
    )

    print(f"\nALL CHECKS PASSED (0 floats, 0 external deps) in {time.time() - t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
