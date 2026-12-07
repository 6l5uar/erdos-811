r"""
Front 4: Bonus High-Yield Triage (e(G) = 7 Map + Small K_4-Free 2-Percolating Negative Base Hunt)
- Part A: Exact 177-graph e(G) = 7 classification via v1.0.0 2-core theorems + m=7 Fano disproofs
- Part B: Exact K_4-free + IsTwoPercolating check (matching Negative.lean's exact definition!)
- Part C: Exact cyclic r-partition bounds + Cyclotomic & Cayley rainbow-free base search
"""
import itertools
import math
import random
import os
import sys
import time
from fractions import Fraction
import networkx as nx

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
import verify_2k3_bowtie_breakthroughs as v2b


def part_a_e7_triage():
    print("[Part A: Exact 177-Graph e(G) = 7 Classification Against v1.0.0]", flush=True)
    t0 = time.time()

    def dedup(graphs):
        buckets = {}
        out = []
        for G in graphs:
            key = (G.number_of_nodes(), G.number_of_edges(), tuple(sorted(d for _, d in G.degree())))
            cand = buckets.setdefault(key, [])
            if not any(nx.is_isomorphic(G, H) for H in cand):
                cand.append(G)
                out.append(G)
        return out

    levels = {1: [nx.Graph([(0, 1)])]}
    for m_e in range(2, 8):
        nxt = []
        for G in levels[m_e - 1]:
            nv = G.number_of_nodes()
            for u in range(nv):
                for v in range(u + 1, nv):
                    if not G.has_edge(u, v):
                        H = G.copy(); H.add_edge(u, v); nxt.append(H)
                H = G.copy(); H.add_edge(u, nv); nxt.append(H)
            H = G.copy(); H.add_edge(nv, nv + 1); nxt.append(H)
        levels[m_e] = dedup(nxt)
    assert len(levels[7]) == 177

    # Canonical 2-cores already proved POSITIVE for m = 7 in v1.0.0:
    # empty (forests), K_3 (3e), C_4 (4e), K_4^- (5e), C_5 (5e), House (6e), K_{2,3} (6e)
    known_pos_cores = [
        ("empty", nx.Graph()),
        ("K3", nx.complete_graph(3)),
        ("C4", nx.cycle_graph(4)),
        ("K4-", nx.Graph([(0,1),(0,2),(0,3),(1,2),(1,3)])),
        ("C5", nx.cycle_graph(5)),
        ("House", nx.Graph([(0,1),(1,2),(2,3),(3,0),(0,4),(1,4)])),
        ("K2,3", nx.complete_bipartite_graph(2, 3)),
    ]
    g2k3 = nx.Graph([(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)])
    gbow = nx.Graph([(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])
    gk4 = nx.complete_graph(4)
    gm = nx.algorithms.isomorphism.GraphMatcher

    counts = {}
    core_buckets = {}
    fano_neg = []
    k4_sub = []
    unsettled = []

    for idx, G in enumerate(levels[7]):
        C = nx.k_core(G, k=2)
        if C.number_of_edges() == 0:
            C = nx.Graph()
        # Check Fano K_64 negative (2K3 or Bowtie subgraph -> NO rainbow copy in (F2^3)^{o k})
        has_fano = gm(G, g2k3).subgraph_is_monomorphic() or gm(G, gbow).subgraph_is_monomorphic()
        if has_fano:
            fano_neg.append((idx, G))
            counts["NEG_FANO"] = counts.get("NEG_FANO", 0) + 1
            continue
        pos_name = None
        for cname, Cref in known_pos_cores:
            if C.number_of_edges() == Cref.number_of_edges() and C.number_of_nodes() == Cref.number_of_nodes() and nx.is_isomorphic(C, Cref):
                pos_name = cname
                break
        if pos_name is not None:
            counts[f"POS({pos_name})"] = counts.get(f"POS({pos_name})", 0) + 1
            continue
        has_k4 = gm(G, gk4).subgraph_is_monomorphic()
        if has_k4:
            k4_sub.append((idx, G, C))
            counts["OPEN_CONTAINS_K4"] = counts.get("OPEN_CONTAINS_K4", 0) + 1
        else:
            unsettled.append((idx, G, C))
            counts["UNSETTLED_NON_K4"] = counts.get("UNSETTLED_NON_K4", 0) + 1

    print(f"  177-graph e(G)=7 summary ({time.time()-t0:.2f}s):", flush=True)
    tot_pos = sum(v for k, v in counts.items() if k.startswith("POS"))
    for k, v in sorted(counts.items()):
        print(f"    {k:22s}: {v}", flush=True)
    print(f"  => AUTO-POSITIVE = {tot_pos}/177, AUTO-NEGATIVE(Fano) = {len(fano_neg)}/177, CONTAINS_K4(open at m=7) = {len(k4_sub)}, OTHER_UNSETTLED = {len(unsettled)}", flush=True)
    print("  [Details of CONTAINS_K4 (m=7)]:", flush=True)
    for idx, G, C in k4_sub:
        print(f"    idx={idx:3d}: v={G.number_of_nodes()}, degs={sorted(d for _, d in G.degree())}, core=({C.number_of_nodes()}v,{C.number_of_edges()}e), edges={sorted(G.edges())}", flush=True)
    print("  [Details of OTHER UNSETTLED (m=7, K4-free & non-Fano)]:", flush=True)
    # Group by 2-core isomorphism
    core_groups = []
    for idx, G, C in unsettled:
        placed = False
        for cg in core_groups:
            if nx.is_isomorphic(C, cg[0]):
                cg[1].append((idx, G))
                placed = True
                break
        if not placed:
            core_groups.append((C, [(idx, G)]))
    for C, items in core_groups:
        degs_c = sorted(d for _, d in C.degree())
        print(f"    Core (v={C.number_of_nodes()}, e={C.number_of_edges()}, degs={degs_c}, edges={sorted(C.edges())}): {len(items)} graph(s) -> {[sorted(d for _, d in g.degree()) for _, g in items]}", flush=True)


def is_two_percolating_exact(G):
    """Matches Negative.lean IsTwoPercolating: EVERY subset S of size >= 2 that is 2-closed equals V."""
    nodes = list(G.nodes())
    n = len(nodes)
    if n <= 2:
        return True
    # Sufficient & necessary condition: EVERY 2-element subset {a, b} (edge OR non-edge!) percolates to V!
    for a, b in itertools.combinations(nodes, 2):
        inf = {a, b}
        changed = True
        while changed:
            changed = False
            for w in nodes:
                if w not in inf and sum(1 for u in G.neighbors(w) if u in inf) >= 2:
                    inf.add(w)
                    changed = True
        if len(inf) < n:
            return False
    return True


def part_b_two_perc_census():
    print("\n[Part B: Exact K_4-Free + IsTwoPercolating Check (Matching Negative.lean)]", flush=True)
    k4 = nx.complete_graph(4)
    gm = nx.algorithms.isomorphism.GraphMatcher
    cands = [
        ("W4 = K_{1,2,2}", nx.complete_multipartite_graph(1, 2, 2)),
        ("K5^-", nx.Graph([(i, j) for i in range(5) for j in range(i+1, 5) if (i, j) != (3, 4)])),
        ("K_{1,2,3}", nx.complete_multipartite_graph(1, 2, 3)),
        ("K_{2,2,2}", nx.complete_multipartite_graph(2, 2, 2)),
        ("K_{1,3,3}", nx.complete_multipartite_graph(1, 3, 3)),
        ("K_{2,2,3}", nx.complete_multipartite_graph(2, 2, 3)),
        ("K_{2,3,3}", nx.complete_multipartite_graph(2, 3, 3)),
        ("K_{3,3,3}", nx.complete_multipartite_graph(3, 3, 3)),
    ]
    for name, G in cands:
        has_k4 = gm(G, k4).subgraph_is_monomorphic()
        perc_all = is_two_percolating_exact(G)
        aut = sum(1 for _ in gm(G, G).isomorphisms_iter())
        print(f"  {name:15s}: v={G.number_of_nodes():2d}, m={G.number_of_edges():2d}, K4_free={str(not has_k4):5s}, IsTwoPercolating={str(perc_all):5s}, |Aut|={aut}", flush=True)
    return cands


def count_aut(G):
    gm = nx.algorithms.isomorphism.GraphMatcher
    return sum(1 for _ in gm(G, G).isomorphisms_iter())


def has_rainbow_circ_fast(n, diff_col, G):
    """
    EXACT rainbow G detector on a circulant coloring of K_n (color(u,v) = diff_col[min((u-v)%n, (v-u)%n)]).
    Uses vertex transitivity: fix v_0 = 0 (highest-degree vertex of G).
    If multiplier symmetry preserves colors, caller can prune v_1 even further; here exact backtracking with v_0 = 0.
    """
    nodes = list(G.nodes())
    k = len(nodes)
    degs = sorted(range(k), key=lambda i: (-G.degree(nodes[i]), i))
    adj_prev = [[] for _ in range(k)]
    for step in range(k):
        v = degs[step]
        for p in range(step):
            w = degs[p]
            if G.has_edge(nodes[v], nodes[w]):
                adj_prev[step].append(p)
    # Build fast adjacency color table col[x][y]
    col_mat = [[-1] * n for _ in range(n)]
    for x in range(n):
        for y in range(x + 1, n):
            d = y - x
            if d > n - d:
                d = n - d
            c = diff_col[d]
            col_mat[x][y] = col_mat[y][x] = c

    assigned = [0] * k
    assigned[0] = 0

    def dfs(step, used_v_mask, used_c_mask):
        if step == k:
            return True
        ps = adj_prev[step]
        for x in range(1, n):
            if (used_v_mask >> x) & 1:
                continue
            cx = col_mat[x]
            nc = used_c_mask
            ok = True
            for p_idx in ps:
                c = cx[assigned[p_idx]]
                if (nc >> c) & 1:
                    ok = False
                    break
                nc |= 1 << c
            if ok:
                assigned[step] = x
                if dfs(step + 1, used_v_mask | (1 << x), nc):
                    return True
        return False

    return dfs(1, 1, 0)


def has_rainbow_cyclotomic_exact(p, m, diff_col, g_gen, G, verify_mode=False):
    """
    On F_p with cyclotomic coloring c(d) = (ind_g(d) % m), the multiplicative subgroup H0 = <g^m>
    preserves ALL edge colors, and acts transitively on each difference color class!
    So fixing v_0 = 0 AND picking v_1 (neighbor of v_0 in order!) ONLY from ONE representative per
    distinct color class {g^0, g^1, ..., g^{m-1}} is 100% EXACT whenever degs[1] is adjacent to degs[0]!
    """
    nodes = list(G.nodes())
    k = len(nodes)
    # Force order[0] = max-deg vertex, order[1] = a neighbor of order[0]
    v0 = max(range(k), key=lambda i: G.degree(nodes[i]))
    nbrs0 = [i for i in range(k) if G.has_edge(nodes[v0], nodes[i])]
    v1 = max(nbrs0, key=lambda i: G.degree(nodes[i]))
    rem = [i for i in range(k) if i != v0 and i != v1]
    rem.sort(key=lambda i: (-G.degree(nodes[i]), i))
    order = [v0, v1] + rem

    adj_prev = [[] for _ in range(k)]
    for step in range(k):
        v = order[step]
        for prev_i in range(step):
            w = order[prev_i]
            if G.has_edge(nodes[v], nodes[w]):
                adj_prev[step].append(prev_i)

    col_mat = [[-1] * p for _ in range(p)]
    for x in range(p):
        for y in range(x + 1, p):
            d = y - x
            if d > p - d: d = p - d
            c = diff_col[d]
            col_mat[x][y] = col_mat[y][x] = c

    assigned = [0] * k
    # Representatives of the m cosets of H0 = <g^m> (when 2m | p-1, each coset is closed under +/-!)
    coset_reps = [pow(g_gen, c, p) for c in range(m)]

    def dfs(step, used_v_mask, used_c_mask):
        if step == k:
            return True
        ps = adj_prev[step]
        cands = coset_reps if (step == 1 and not verify_mode) else range(1, p)
        for x in cands:
            if (used_v_mask >> x) & 1:
                continue
            cx = col_mat[x]
            nc = used_c_mask
            ok = True
            for p_idx in ps:
                c = cx[assigned[p_idx]]
                if (nc >> c) & 1:
                    ok = False
                    break
                nc |= 1 << c
            if ok:
                assigned[step] = x
                if dfs(step + 1, used_v_mask | (1 << x), nc):
                    return True
        return False

    return dfs(1, 1, 0)


def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0: return False
    return True


def prim_root(p):
    phi = p - 1
    facs = set()
    x = phi
    d = 2
    while d * d <= x:
        while x % d == 0:
            facs.add(d); x //= d
        d += 1
    if x > 1: facs.add(x)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError


def part_c_negative_hunt():
    print("\n[Part C: Exact Cyclic r-Partition Bounds + Cyclotomic & Cayley Negative Base Hunt]", flush=True)
    # 1. Exact cyclic r-partition ratios (closed-form |Aut| so K_{6,6,6}/K_{11} are instant!)
    def multipartite_aut(*parts):
        from collections import Counter
        cnt = Counter(parts)
        ans = 1
        for p in parts:
            ans *= math.factorial(p)
        for mult in cnt.values():
            ans *= math.factorial(mult)
        return ans

    targets = [
        ("W4=K_{1,2,2}", nx.complete_multipartite_graph(1, 2, 2), multipartite_aut(1, 2, 2)),
        ("K_{1,2,3}", nx.complete_multipartite_graph(1, 2, 3), multipartite_aut(1, 2, 3)),
        ("K_{2,2,2}", nx.complete_multipartite_graph(2, 2, 2), multipartite_aut(2, 2, 2)),
        ("K_{2,2,3}", nx.complete_multipartite_graph(2, 2, 3), multipartite_aut(2, 2, 3)),
        ("K_{2,3,3}", nx.complete_multipartite_graph(2, 3, 3), multipartite_aut(2, 3, 3)),
        ("K_{3,3,3}", nx.complete_multipartite_graph(3, 3, 3), multipartite_aut(3, 3, 3)),
        ("K_{4,4,4}", nx.complete_multipartite_graph(4, 4, 4), multipartite_aut(4, 4, 4)),
        ("K_{5,5,5}", nx.complete_multipartite_graph(5, 5, 5), multipartite_aut(5, 5, 5)),
        ("K_{6,6,6}", nx.complete_multipartite_graph(6, 6, 6), multipartite_aut(6, 6, 6)),
        ("K_8", nx.complete_graph(8), math.factorial(8)),
        ("K_9", nx.complete_graph(9), math.factorial(9)),
        ("K_10", nx.complete_graph(10), math.factorial(10)),
        ("K_11", nx.complete_graph(11), math.factorial(11)),
    ]
    for name, G, aut in targets:
        v = G.number_of_nodes()
        m = G.number_of_edges()
        if v <= 7:
            assert aut == count_aut(G)
        best_r = None
        best_ratio = None
        for r in range(1, 41):
            desc = 1
            for j in range(v - 1):
                desc *= (2 * r * m - j)
            ratio = Fraction(desc * (r ** m), aut * math.comb(r * m, m))
            if best_ratio is None or ratio < best_ratio:
                best_ratio = ratio
                best_r = r
        print(f"  {name:14s} (v={v:2d}, m={m:3d}, Aut={aut:12d}): min_r={best_r:2d} (N={2*best_r*m+1:4d}) -> E <= {float(best_ratio):.4e} ({'PASS <1' if best_ratio < 1 else 'fail'})", flush=True)

    # 2. Explicit prime-field cyclotomic balanced m-colorings
    print("\n  [Cyclotomic F_p (p = 1 mod 2m) Search for Zero-Rainbow K_4-Free Bases]", flush=True)
    hunt_list = [
        ("W4=K_{1,2,2}", nx.complete_multipartite_graph(1, 2, 2)),
        ("K_{1,2,3}", nx.complete_multipartite_graph(1, 2, 3)),
        ("K_{2,2,2}", nx.complete_multipartite_graph(2, 2, 2)),
        ("K_{2,2,3}", nx.complete_multipartite_graph(2, 2, 3)),
        ("K_{3,3,3}", nx.complete_multipartite_graph(3, 3, 3)),
    ]
    for name, G in hunt_list:
        t0 = time.time()
        m = G.number_of_edges()
        primes = []
        cand_p = 2 * m + 1
        while len(primes) < 8 and cand_p <= 450:
            if is_prime(cand_p):
                primes.append(cand_p)
            cand_p += 2 * m
        hits = []
        checked = 0
        for p in primes:
            if time.time() - t0 > 12.0:
                break
            g = prim_root(p)
            # Standard cyclotomic: d -> ind_g(d) % m
            diff_col = {}
            x = 1
            for e in range(p - 1):
                d = x if x <= p - x else p - x
                diff_col[d] = e % m
                x = (x * g) % p
            has_rb = has_rainbow_cyclotomic_exact(p, m, diff_col, g, G)
            if p <= 35:
                assert has_rb == has_rainbow_cyclotomic_exact(p, m, diff_col, g, G, verify_mode=True)
            checked += 1
            if not has_rb:
                hits.append(p)
                print(f"    >>> CYCLOTOMIC COUNTEREXAMPLE!! {name} avoids rainbow on K_{p} (F_{p}, m={m}, t={(p-1)//m})!! <<<", flush=True)
        print(f"  {name:14s} (m={m:2d}): checked {checked} primes {primes[:checked]} -> zero-rainbow hits = {hits} ({time.time()-t0:.2f}s)", flush=True)

    # 3. Random balanced Cayley search for W4 (m=8: N=17, 33, 49) and K_{2,2,2} (m=12: N=25, 49)
    print("\n  [Random Balanced Cayley Search for W4 (m=8) and K_{2,2,2} (m=12)]", flush=True)
    rng = random.Random(2026)
    for name, G, ns in [
        ("W4=K_{1,2,2}", nx.complete_multipartite_graph(1, 2, 2), [17, 33, 49]),
        ("K_{2,2,2}", nx.complete_multipartite_graph(2, 2, 2), [25, 49]),
    ]:
        m = G.number_of_edges()
        t0 = time.time()
        for n in ns:
            r = (n - 1) // (2 * m)
            hits = 0
            trials = 250 if n <= 25 else 80
            for _ in range(trials):
                if time.time() - t0 > 18.0:
                    break
                cols = [c for c in range(m) for _ in range(r)]
                rng.shuffle(cols)
                dc = {d: cols[d - 1] for d in range(1, r * m + 1)}
                if not has_rainbow_circ_fast(n, dc, G):
                    hits += 1
                    print(f"    >>> CAYLEY HIT!! {name} avoids rainbow in K_{n}: diff_col={dc} <<<", flush=True)
                    break
            print(f"    {name:14s} K_{n:2d} (r={r}): hits={hits}/{trials}", flush=True)


if __name__ == "__main__":
    part_a_e7_triage()
    part_b_two_perc_census()
    part_c_negative_hunt()
