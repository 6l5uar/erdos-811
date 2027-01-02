#!/usr/bin/env python3
"""
Pure-stdlib ZERO-FLOAT verifier for K_{2,4} (m = 9) Polygon(F_3^2) Rigidity:
  1. Polygon(F_3^2, s) (s = 1, 2, 3): exact balance, 9s apex bad pairs (nu = 4),
     0 bulk bad pairs, constructive apex rainbow K_{2,4}.
  2. Link C: exhaustive enumeration of all 2,240 (3,3,3) permutations in S_9 ->
     exact 3/3 normalized symmetric (3,3,3) 9 x 9 Latin squares, all associative,
     order-3, and explicitly isomorphic to F_3^2.
  3. Link D: single-valued & multi-valued affine rigidity + exhaustive audit of
     all 40,320 bijections phi : F_3^2 -> F_3^2 (phi(0) = 0) confirming 0 K_{2,4}-free
     +1 apex extensions (min max_nu = 4).
  4. All finite F_3^2 lemmas: 4-line concurrency (81/81), cross-coset 3-matching
     (all 3,888 cross-coset quadruples), lambda = 2 4-matching (all 9 shifts),
     cross-coset part existence (all 72 pairs), and L1-stability integer bounds.
  5. Tutte-Berge (m = 9, nu <= 3) exact classification (18 tight types), Type-T
     bin-packing equivalence, and K_19 (t = 2) Polygon(F_3^2, 2) cycle decomposition.
  0 float literals, 0 float() calls, 0 ast.Div nodes (self-audited via AST).
"""
import ast
import collections
import itertools
import pathlib
import sys
import time


def self_ast_audit(path: pathlib.Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    div_nodes = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Div):
            div_nodes += 1
    assert float_lits == 0, f"AST float literals = {float_lits}"
    assert float_calls == 0, f"AST float() calls = {float_calls}"
    assert div_nodes == 0, f"AST Div nodes = {div_nodes}"
    print(f"[AST ZERO-FLOAT] float_lits={float_lits}, float_calls={float_calls}, div_nodes={div_nodes} -> PASS")


def f32_add(a: int, b: int) -> int:
    return 3 * ((a // 3 + b // 3) % 3) + ((a % 3 + b % 3) % 3)


def f32_neg(a: int) -> int:
    return f32_add(a, a)


def f32_sub(a: int, b: int) -> int:
    return f32_add(a, f32_neg(b))


def f32_smul(c: int, a: int) -> int:
    if c == 0:
        return 0
    if c == 1:
        return a
    return f32_neg(a)


def f32_in_span(d: int, v: int) -> bool:
    return v == 0 or v == d or v == f32_neg(d)


def max_matching_9(adj_bits: list[int]) -> int:
    dp = [0] * 512
    for mask in range(1, 512):
        lb = mask & -mask
        u = lb.bit_length() - 1
        rem = mask ^ lb
        best = dp[rem]
        nb = adj_bits[u] & rem
        while nb:
            vb = nb & -nb
            cand = 1 + dp[rem ^ vb]
            if cand > best:
                best = cand
            nb ^= vb
        dp[mask] = best
    return dp[511]


def verify_polygon_f32_blowups() -> None:
    print("[1] Verifying Polygon(F_3^2, s) for s = 1, 2, 3:")
    for s in (1, 2, 3):
        n = 9 * s + 1
        def col(u: int, v: int, s: int = s) -> int:
            if u == 0:
                return f32_neg((v - 1) // s)
            if v == 0:
                return f32_neg((u - 1) // s)
            return f32_add((u - 1) // s, (v - 1) // s)
        # Exact balance check
        for u in range(n):
            cnt = [0] * 9
            for v in range(n):
                if v != u:
                    cnt[col(u, v)] += 1
            assert cnt == [s] * 9, f"Unbalanced at s={s}, u={u}: {cnt}"
        # Count bad pairs (nu >= 4) split into apex vs bulk
        apex_bad = 0
        bulk_bad = 0
        for u in range(n):
            for v in range(u + 1, n):
                ab = [0] * 9
                for w in range(n):
                    if w == u or w == v:
                        continue
                    a, b = col(u, w), col(v, w)
                    if a != b:
                        ab[a] |= 1 << b
                        ab[b] |= 1 << a
                nu = max_matching_9(ab)
                if nu >= 4:
                    if u == 0:
                        apex_bad += 1
                    else:
                        bulk_bad += 1
        assert apex_bad == 9 * s, f"s={s}: apex_bad={apex_bad}"
        assert bulk_bad == 0, f"s={s}: bulk_bad={bulk_bad}"
        # Verify constructive apex rainbow K_{2,4} witness: 0=apex, 1=(0,0), bot=[3,1,4,5]
        top0, top1 = 0, 1
        bots = [1 + 3 * s, 1 + 1 * s, 1 + 4 * s, 1 + 5 * s]
        verts = [top0, top1] + bots
        assert len(set(verts)) == 6
        edge_cols = []
        for b in bots:
            edge_cols.append(col(top0, b))
            edge_cols.append(col(top1, b))
        assert len(set(edge_cols)) == 8 and 0 not in edge_cols
        # At s = 2 (K_19), verify color-class cycle decomposition = [3, 4, 4, 4, 4]
        if s == 2:
            for c0 in range(9):
                vis = [False] * n
                cycs = []
                for start in range(n):
                    if vis[start]:
                        continue
                    cur = start
                    prev = -1
                    ln = 0
                    while not vis[cur]:
                        vis[cur] = True
                        ln += 1
                        for nxt in range(n):
                            if nxt != cur and nxt != prev and col(cur, nxt) == c0:
                                prev, cur = cur, nxt
                                break
                    cycs.append(ln)
                assert sorted(cycs) == [3, 4, 4, 4, 4], f"c={c0}: {cycs}"
        print(f"    s={s} (K_{n}): balanced, apex_bad={apex_bad}, bulk_bad={bulk_bad}, witness_cols={edge_cols} -> PASS")


def verify_link_c() -> None:
    print("[2] Verifying Link C (exhaustive 2,240 (3,3,3) permutations in S_9):")
    r0 = tuple(range(9))
    r1 = tuple(f32_add(1, j) for j in range(9))
    all_333: list[tuple[int, ...]] = []

    def gen_333(rem: set[int], cur: list[int]) -> None:
        if not rem:
            all_333.append(tuple(cur))
            return
        a = min(rem)
        rest = sorted(rem - {a})
        for b, c in itertools.combinations(rest, 2):
            cur[a], cur[b], cur[c] = b, c, a
            gen_333(rem - {a, b, c}, cur)
            cur[a], cur[b], cur[c] = c, a, b
            gen_333(rem - {a, b, c}, cur)

    gen_333(set(range(9)), [0] * 9)
    assert len(all_333) == 2240

    def trans_ok(ra: tuple[int, ...], rb: tuple[int, ...]) -> bool:
        pi = [0] * 9
        for k in range(9):
            pi[ra[k]] = rb[k]
        return all(pi[x] != x and pi[pi[x]] != x and pi[pi[pi[x]]] == x for x in range(9))

    sols: list[list[tuple[int, ...]]] = []

    def solve(rows: list[tuple[int, ...]]) -> None:
        r = len(rows)
        if r == 9:
            sols.append(list(rows))
            return
        for p in all_333:
            ok = True
            for c in range(r):
                if p[c] != rows[c][r]:
                    ok = False
                    break
            if not ok:
                continue
            for c in range(1, r):
                if not trans_ok(rows[c], p):
                    ok = False
                    break
            if not ok:
                continue
            rows.append(p)
            solve(rows)
            rows.pop()

    r2_cands = [p for p in all_333 if p[0] == 2 and p[1] == 0 and p[2] == 1 and trans_ok(r1, p)]
    assert len(r2_cands) == 10
    for p2 in r2_cands:
        solve([r0, r1, p2])
    assert len(sols) == 3, f"Expected 3 solutions, got {len(sols)}"
    for idx, T in enumerate(sols):
        assoc = all(T[T[x][y]][z] == T[x][T[y][z]] for x in range(9) for y in range(9) for z in range(9))
        ord3 = all(T[T[x][x]][x] == 0 for x in range(9))
        comm = all(T[x][y] == T[y][x] for x in range(9) for y in range(9))
        assert assoc and ord3 and comm
        # Verify explicit linkCEquiv isomorphism to f32Add
        k = T[3][3] - 6
        assert k in (0, 1, 2)
        e = lambda x, k=k: x if x < 6 else 6 + ((x - 6 + (3 - k)) % 3)
        assert all(e(T[i][j]) == f32_add(e(i), e(j)) for i in range(9) for j in range(9))
    print(f"    all_333={len(all_333)}, r2_cands={len(r2_cands)}, exact_sols={len(sols)} (3/3 assoc, ord3, F_3^2-iso) -> PASS")


def verify_link_d() -> None:
    print("[3] Verifying Link D (affine rigidity + all 40,320 apex bijections):")
    # Single-valued check via basis (1, 3): 9 pairs (c1, c2)
    valid_c = []
    for c1 in range(3):
        for c2 in range(3):
            f1, f3 = f32_smul(c1, 1), f32_smul(c2, 3)
            if f32_in_span(f32_sub(3, 1), f32_sub(f3, f1)):
                valid_c.append((c1, c2))
    assert valid_c == [(0, 0), (1, 1), (2, 2)]
    # Pin lemma: for all c in Fin 3, r in Fin 9, fr in Fin 9
    for c in range(3):
        for r in range(9):
            hits = []
            for fr in range(9):
                if (f32_in_span(r, fr) and
                    f32_in_span(f32_sub(r, 1), f32_sub(fr, f32_smul(c, 1))) and
                    f32_in_span(f32_sub(r, 3), f32_sub(fr, f32_smul(c, 3)))):
                    hits.append(fr)
            assert hits == [f32_smul(c, r)]
    # Exhaustive 40,320 bijections phi : F_3^2 -> F_3^2 (phi(0) = 0)
    ok_phis = []
    ok_balanced = 0
    best_bal_nu = 9
    for perm in itertools.permutations(range(1, 9)):
        phi = (0,) + perm
        mx = 0
        for z in range(9):
            adj = [0] * 9
            for w in range(9):
                if w == z:
                    continue
                a = phi[w]
                b = f32_add(z, w)
                if a != b:
                    adj[a] |= 1 << b
                    adj[b] |= 1 << a
            nu = max_matching_9(adj)
            if nu > mx:
                mx = nu
            if mx >= 4:
                break
        is_bal = all(phi[w] == f32_neg(w) for w in range(9))
        if mx <= 3:
            ok_phis.append(phi)
            if is_bal:
                ok_balanced += 1
        if is_bal and mx < best_bal_nu:
            best_bal_nu = mx
    # The ONLY 9 bijections with max_nu <= 3 are the 9 unbalanced lambda=1 translations phi(w) = a + w (w != 0)
    assert len(ok_phis) == 9 and ok_balanced == 0 and best_bal_nu == 4
    print(f"    Link D basis/pin exact, 40,320 apex bijections: unbal_nu3={len(ok_phis)}, bal_ok={ok_balanced}, bal_nu={best_bal_nu} -> PASS")


def f32_line_part(i: int, a: int) -> int:
    if i == 0:
        return a % 3
    if i == 1:
        return a // 3
    if i == 2:
        return (a // 3 + 2 * (a % 3)) % 3
    return (a // 3 + a % 3) % 3


def verify_finite_f32_lemmas() -> None:
    print("[4] Verifying all finite F_3^2 lemmas & L_1-stability integer bounds:")
    # 4a. 4-line concurrency (81/81)
    concurrent_cnt = 0
    for n in range(81):
        ks = [(n // (3 ** i)) % 3 for i in range(4)]
        covers = all(any(f32_line_part(i, a) == ks[i] for i in range(4)) for a in range(9))
        is_conc = any(all(f32_line_part(i, c0) == ks[i] for i in range(4)) for c0 in range(9))
        assert covers == is_conc
        if covers:
            concurrent_cnt += 1
    assert concurrent_cnt == 9
    # 4b. Cross-coset 3-matching (all 3,888 cross-coset quadruples)
    cross_cnt = 0
    for u in range(9):
        for v in range(9):
            if u == v:
                continue
            for k in range(9):
                for l in range(9):
                    if f32_in_span(f32_sub(v, u), f32_sub(l, k)):
                        continue
                    cross_cnt += 1
                    found = False
                    for r1, r2, r3 in itertools.combinations(range(9), 3):
                        cols = [k, l, f32_add(u, r1), f32_add(v, r1),
                                f32_add(u, r2), f32_add(v, r2), f32_add(u, r3), f32_add(v, r3)]
                        if len(set(cols)) == 8:
                            found = True
                            break
                    assert found, f"No 3-matching for u={u}, v={v}, k={k}, l={l}"
    assert cross_cnt == 9 * 8 * 9 * 6
    # 4c. lambda = 2 4-matching (all 9 shifts)
    for a in range(9):
        found = False
        for r1, r2, r3, r4 in itertools.combinations(range(9), 4):
            cols = [f32_sub(a, r1), r1, f32_sub(a, r2), r2, f32_sub(a, r3), r3, f32_sub(a, r4), r4]
            if len(set(cols)) == 8:
                found = True
                break
        assert found
    # 4d. Cross-coset part existence (all 72 pairs)
    for a0 in range(9):
        for d in range(1, 9):
            assert any(u != a0 and not f32_in_span(f32_sub(u, a0), d) for u in range(9))
    # 4e. Exact integer inequalities for L_1-stability at t = 50
    t = 50
    assert 100 * (t - t // 45000 - t // 100) >= 98 * t
    assert 100 * (98 * t // 100 - 1) > 45 * t
    assert 98 * t - 100 - 40 * t >= 56 * t
    assert 9 * 56 * t > 100 * t
    assert 56 * t > 100 + 2 * t
    assert 96 * t + 56 * t > 100 * t
    assert 56 * t > 300 + 2 * t
    print(f"    4-line conc={concurrent_cnt}/81, cross-coset={cross_cnt}/{cross_cnt}, lam2=9/9, L1-bounds(t>=50) -> PASS")


def verify_tutte_berge_m9() -> None:
    print("[5] Verifying Tutte-Berge (m=9, nu<=3) classification & Type-T bin-packing:")
    def int_parts(n: int, mx: int):
        if n == 0:
            yield ()
            return
        for k in range(min(n, mx), 0, -1):
            for rest in int_parts(n - k, k):
                yield (k,) + rest

    # Exact 18 tight types (s + sum floor(c_i/2) = 3, s + sum c_i = 9)
    tight = []
    low_mono = []
    for s in range(4):
        for p in int_parts(9 - s, 9 - s):
            if s + sum(c // 2 for c in p) == 3:
                tight.append((s, p))
                n1 = p.count(1)
                if n1 - s <= 1:
                    low_mono.append((s, p))
    assert len(tight) == 18, f"Expected 18 tight TB types, got {len(tight)}"
    assert low_mono == [(0, (5, 3, 1)), (0, (3, 3, 3)), (0, (3, 3, 2, 1)), (1, (3, 3, 1, 1))], f"Got {low_mono}"
    # Verify Type-T bin-packing equivalence on all partitions of 9 with parts <= 3
    for p in int_parts(9, 3):
        def pack(idx: int, b0: int, b1: int, b2: int) -> bool:
            if idx == len(p):
                return b0 == 3 and b1 == 3 and b2 == 3
            v = p[idx]
            return ((b0 + v <= 3 and pack(idx + 1, b0 + v, b1, b2)) or
                    (b1 + v <= 3 and pack(idx + 1, b0, b1 + v, b2)) or
                    (b2 + v <= 3 and pack(idx + 1, b0, b1, b2 + v)))
        assert pack(0, 0, 0, 0) == (p.count(3) + p.count(2) <= 3)
    # Odd partitions of 8 >= 3 -> unique (5, 3)
    odd8 = [p for p in int_parts(8, 7) if all(x >= 3 and x % 2 == 1 for x in p)]
    assert odd8 == [(5, 3)]
    print(f"    tight_TB9={len(tight)}, low_mono={low_mono}, odd8={odd8} -> PASS")


def main() -> None:
    t0 = time.monotonic()
    self_ast_audit(pathlib.Path(__file__))
    verify_polygon_f32_blowups()
    verify_link_c()
    verify_link_d()
    verify_finite_f32_lemmas()
    verify_tutte_berge_m9()
    dt = time.monotonic() - t0
    print(f"\nALL CHECKS PASSED (elapsed={dt:.3f}s)")


if __name__ == "__main__":
    main()
