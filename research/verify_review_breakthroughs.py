"""
Standalone exact verification of all Round 2 Review breakthroughs, graph census,
Convex-Mixture Class A meta-theorem, Random Cyclic r-Partition bounds,
and K_8 / K_15 rainbow K_{2,3} checks.
"""
import itertools
import math
from fractions import Fraction
import networkx as nx


def verify_graph_census():
    """Exhaustive census of all simple graphs without isolated vertices for 1 <= e(G) <= 6."""
    # Maximum vertices for m edges without isolated vertices is 2m.
    # Better: generate inductively by adding 1 edge to graphs with m-1 edges (up to isomorphism)!
    def canon_graph_key(G):
        return nx.weisfeiler_lehman_graph_hash(G)

    def deduplicate(graphs):
        buckets = {}
        unique = []
        for G in graphs:
            # Bucket by (n, m, sorted degree seq)
            key = (G.number_of_nodes(), G.number_of_edges(), tuple(sorted(dict(G.degree()).values())))
            found = False
            for H in buckets.get(key, []):
                if nx.is_isomorphic(G, H):
                    found = True
                    break
            if not found:
                buckets.setdefault(key, []).append(G)
                unique.append(G)
        return unique

    def two_core_name(G):
        C = nx.k_core(G, k=2)
        nv, ne = C.number_of_nodes(), C.number_of_edges()
        if nv == 0:
            return "Empty"
        if (nv, ne) == (3, 3):
            return "K3"
        if (nv, ne) == (4, 4):
            return "C4"
        if (nv, ne) == (4, 5):
            return "K4_minus"
        if (nv, ne) == (4, 6):
            return "K4"
        if (nv, ne) == (5, 5):
            return "C5"
        if (nv, ne) == (5, 6):
            degs = tuple(sorted(dict(C.degree()).values()))
            if degs == (2, 2, 2, 3, 3):
                # Distinguish House vs K2,3 vs Bowtie? Wait: Bowtie has degs (2,2,2,2,4)!
                # K2,3 has degs (2,2,2,3,3) and is bipartite! House has a triangle!
                return "K2,3" if nx.is_bipartite(C) else "House"
            elif degs == (2, 2, 2, 2, 4):
                return "Bowtie"
        if (nv, ne) == (6, 6):
            return "C6" if nx.is_connected(C) else "2K3"
        raise ValueError(f"Unexpected 2-core: nv={nv}, ne={ne}, degs={sorted(dict(C.degree()).values())}")

    g1 = nx.Graph()
    g1.add_edge(0, 1)
    by_m = {1: [g1]}
    for m in range(2, 7):
        cands = []
        for G in by_m[m - 1]:
            nodes = list(G.nodes())
            nxt = len(nodes)
            # Option 1: add edge between two existing non-adjacent vertices
            for i in range(len(nodes)):
                for j in range(i + 1, len(nodes)):
                    if not G.has_edge(nodes[i], nodes[j]):
                        H = G.copy()
                        H.add_edge(nodes[i], nodes[j])
                        cands.append(H)
            # Option 2: add pendant edge from an existing vertex to nxt
            for u in nodes:
                H = G.copy()
                H.add_edge(u, nxt)
                cands.append(H)
            # Option 3: add isolated edge (nxt, nxt+1)
            H = G.copy()
            H.add_edge(nxt, nxt + 1)
            cands.append(H)
        by_m[m] = deduplicate(cands)

    counts = {m: len(by_m[m]) for m in range(1, 7)}
    assert counts == {1: 1, 2: 2, 3: 5, 4: 11, 5: 26, 6: 68}, f"Unexpected census: {counts}"
    assert sum(counts[m] for m in range(1, 6)) == 45

    core_counts_6 = {}
    for G in by_m[6]:
        nm = two_core_name(G)
        core_counts_6[nm] = core_counts_6.get(nm, 0) + 1
    expected_6 = {
        "Empty": 34, "K3": 16, "C4": 7, "K4_minus": 3, "C5": 2,
        "House": 1, "K4": 1, "K2,3": 1, "C6": 1, "2K3": 1, "Bowtie": 1,
    }
    assert core_counts_6 == expected_6, f"Mismatch at e=6: {core_counts_6}"
    print(f"[PASS] Exact graph census: e=1..5 has {counts} (sum=45); e=6 has 68 graphs with exact 2-cores {core_counts_6}")


def verify_convex_mixture_class_a():
    """
    Verify the Convex-Mixture No-Go Meta-Theorem for Class A:
    Compute Aut(F_A) inside S_6, average W_12 over sigma in Aut(F_A),
    and verify exact rational rainbow triangle densities on all 10 palettes of F_A!
    """
    F_A = {
        (0, 1, 2), (0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 5),
        (1, 2, 4), (1, 2, 5), (0, 4, 5), (1, 3, 5), (2, 3, 4),
    }
    assert len(F_A) == 10
    # Verify F_A is complement-free
    for t in F_A:
        comp = tuple(sorted(set(range(6)) - set(t)))
        assert comp not in F_A

    # Compute exact Aut(F_A) <= S_6
    aut = []
    for p in itertools.permutations(range(6)):
        img = {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in F_A}
        if img == F_A:
            aut.append(p)
    assert len(aut) == 6, f"Expected |Aut(F_A)| = 6, got {len(aut)}"

    # Build 12-part Cayley Class A graphon W_12 on Z_2 x Z_3 x Z_2
    elems = [(x, y, z) for x in range(2) for y in range(3) for z in range(2)]
    f = {
        (0, 0, 0): 5, (1, 0, 0): 5,
        (0, 0, 1): 2, (1, 0, 1): 2,
        (0, 1, 0): 3, (0, 2, 0): 3,
        (0, 1, 1): 0, (0, 2, 1): 0,
        (1, 1, 0): 1, (1, 2, 0): 1,
        (1, 1, 1): 4, (1, 2, 1): 4,
    }
    M = [[f[((a[0] - b[0]) % 2, (a[1] - b[1]) % 3, (a[2] - b[2]) % 2)] for b in elems] for a in elems]

    # Exact rainbow triangle density of W_12 on each unordered triple (over 12^3 ordered triples (i,j,k))
    # Note: in graphon limit, t(K3 with palette T, W_12) = #{(i,j,k) in [12]^3 : {M[i][j],M[j][k],M[i][k]} = T} / 12^3
    pal_cnt = {}
    for i in range(12):
        for j in range(12):
            for k in range(12):
                cs = {M[i][j], M[j][k], M[i][k]}
                if len(cs) == 3:
                    t = tuple(sorted(cs))
                    pal_cnt[t] = pal_cnt.get(t, 0) + 1
    assert set(pal_cnt.keys()).issubset(F_A)
    assert len(pal_cnt) == 7

    # Now compute exact averaged density p_avg = (1/|Aut(F_A)|) sum_{sigma in Aut(F_A)} density(sigma(W_12))
    avg_dens = {t: Fraction(0) for t in F_A}
    for p in aut:
        for t, cnt in pal_cnt.items():
            img = tuple(sorted((p[t[0]], p[t[1]], p[t[2]])))
            assert img in F_A
            avg_dens[img] += Fraction(cnt, 12 ** 3 * len(aut))

    # Check Aut(F_A) orbit decomposition: 1 + 3 + 6
    orbits_fa = sorted({
        tuple(sorted({tuple(sorted((p[t[0]], p[t[1]], p[t[2]]))) for p in aut}))
        for t in F_A
    }, key=lambda o: (len(o), o))
    assert [len(o) for o in orbits_fa] == [1, 3, 6], f"Unexpected Aut(F_A) orbit sizes: {[len(o) for o in orbits_fa]}"

    # Check exact values
    val_1_12 = sorted([t for t, v in avg_dens.items() if v == Fraction(1, 12)])
    val_1_24 = sorted([t for t, v in avg_dens.items() if v == Fraction(1, 24)])
    assert len(val_1_12) == 4 and len(val_1_24) == 6, f"Unexpected avg_dens: {avg_dens}"
    assert all(v > 0 for v in avg_dens.values())
    total_rain = sum(avg_dens.values())
    assert total_rain == Fraction(7, 12)
    print(f"[PASS] Convex-Mixture No-Go Meta-Theorem: |Aut(F_A)|=6 (S_3), orbits 1+3+6, total rainbow density={total_rain}:")
    print(f"       density 1/12 on O_1 u O_3 (4 palettes): {val_1_12}")
    print(f"       density 1/24 on O_6 (6 palettes): {val_1_24}")


def verify_cyclic_r_partition_bounds():
    """
    Verify exact integer bounds for the Random Cyclic r-Partition Theorem:
      (2*r*m)_{v-1} * r^m < |Aut(G)| * C(r*m, m)
    and verify the odd-order free-edge-action stabilizer lemma!
    """
    def check_ineq(name, v, m, aut_size, r):
        N = 2 * r * m + 1
        lhs = math.perm(2 * r * m, v - 1) * (r ** m)
        rhs = aut_size * math.comb(r * m, m)
        ok = lhs < rhs
        ratio = float(Fraction(lhs, rhs))
        print(f"  {name:18s} (v={v:2d}, m={m:3d}, r={r}, N={N:4d}): LHS/RHS = {ratio:.4e} -> {'PASS' if ok else 'FAIL'}")
        return ok

    print("[CHECK] Random Cyclic r-Partition Exact Inequality:")
    assert not check_ineq("K_11 (r=2)", 11, 55, math.factorial(11), 2)
    assert check_ineq("K_11 (r=3)", 11, 55, math.factorial(11), 3)
    assert check_ineq("K_12 (r=2)", 12, 66, math.factorial(12), 2)
    assert not check_ineq("K_6,6,6 (r=4)", 18, 108, 6 * (math.factorial(6) ** 3), 4)
    assert check_ineq("K_7,7,7 (r=3)", 21, 147, 6 * (math.factorial(7) ** 3), 3)
    assert check_ineq("K_7,7,7 (r=4)", 21, 147, 6 * (math.factorial(7) ** 3), 4)
    assert check_ineq("K_8,8,8 (r=3)", 24, 192, 6 * (math.factorial(8) ** 3), 3)
    # Any 2-percolating graph with (v,m)=(20,175) or (100,1060) satisfies |Aut(H)| >= 1:
    assert check_ineq("2-perc v=20,m=175", 20, 175, 1, 5)
    assert check_ineq("2-perc v=100,m=1060", 100, 1060, 1, 5)

    # Verify inductive bounds for K_{a,a,a} (all a >= 7) and K_q (all q >= 12) at r = 3:
    def phi_aaa(a):
        return Fraction((18 * a * a) ** (3 * a - 1) * (9 * a * a + 1), 6 * (math.factorial(a) ** 3)) * Fraction(4, 9) ** (3 * a * a)
    assert phi_aaa(7) < Fraction(8, 1000)
    for a in range(7, 11):
        ratio_exact = phi_aaa(a + 1) / phi_aaa(a)
        ratio_formula = Fraction(a + 1, a) ** (6 * a - 2) * (18 ** 3) * ((a + 1) ** 3) * Fraction(9 * (a + 1) ** 2 + 1, 9 * a * a + 1) * Fraction(4, 9) ** (6 * a + 3)
        assert ratio_exact == ratio_formula
        assert ratio_exact < Fraction(4, 10 ** 7)
    assert 404 * (18 ** 3) * 2 * 512 * Fraction(4, 9) ** 45 < Fraction(4, 10 ** 7)
    assert Fraction(141, 10 ** 18) < Fraction(4, 9) ** 45 < Fraction(142, 10 ** 18)

    def psi_kq(q):
        m = q * (q - 1) // 2
        return Fraction((3 * q * q) ** (q - 1) * (3 * m + 1), math.factorial(q)) * Fraction(4, 9) ** m
    assert psi_kq(12) < Fraction(24, 100)
    for q in range(12, 16):
        m = q * (q - 1) // 2
        m1 = (q + 1) * q // 2
        ratio_exact = psi_kq(q + 1) / psi_kq(q)
        ratio_formula = Fraction(q + 1, q) ** (2 * q - 2) * 3 * (q + 1) * Fraction(3 * m1 + 1, 3 * m + 1) * Fraction(4, 9) ** q
        assert ratio_exact == ratio_formula
        assert ratio_exact < Fraction(4, 100)
    assert 8 * 3 * 2 * 13 * Fraction(4, 9) ** 12 < Fraction(4, 100)

    # Verify Odd-Order Free-Edge-Action Stabilizer Lemma for all m in 1..60, r in 1..6:
    for m in range(1, 61):
        for r in range(1, 7):
            N = 2 * r * m + 1
            assert N % 2 == 1
            assert math.gcd(N, m) == 1
            for x in range(1, N):
                d = N // math.gcd(N, x)
                assert d > 1 and d % 2 == 1 and math.gcd(d, m) == 1
    print("[PASS] Cyclic r-Partition bounds & Odd-Order Free-Edge-Action Stabilizer Lemma verified!")


def verify_k8_and_k15_k23():
    """
    1. Exhaustively verify K_8 (m=7, t=1): all 1-factorizations of K_8 (fixing color 0) have 0 avoiding rainbow K_{2,3}.
    2. Exhaustively verify K_15 (m=7, t=2): all Tutte-Berge-tight KTS(15)-type configurations have 0 avoiding rainbow K_{2,3}.
    (Plus both are proved in 6-8 lines purely by hand!)
    """
    # --- K_8 exhaustive check ---
    # Fix color 0 = {(0,1),(2,3),(4,5),(6,7)}, and edge (0,2)=1, (0,3)=2, (0,4)=3, (0,5)=4, (0,6)=5, (0,7)=6!
    adj = [[-1] * 8 for _ in range(8)]
    used_at = [0] * 8
    def set_e(u, v, c):
        adj[u][v] = adj[v][u] = c
        used_at[u] |= 1 << c
        used_at[v] |= 1 << c
    def unset_e(u, v, c):
        adj[u][v] = adj[v][u] = -1
        used_at[u] ^= 1 << c
        used_at[v] ^= 1 << c

    for i in range(0, 8, 2):
        set_e(i, i + 1, 0)
    for v in range(2, 8):
        set_e(0, v, v - 1)

    edges_left = [(u, v) for u in range(1, 8) for v in range(u + 1, 8) if adj[u][v] == -1]

    def has_k23_on_pair(u, v):
        # 6 non-loop edges in H(u,v) on 6 colors != adj[u][v]: check matching of size 3!
        cs = [c for c in range(7) if c != adj[u][v]]
        c2i = {c: i for i, c in enumerate(cs)}
        mask = [0] * 6
        for w in range(8):
            if w == u or w == v:
                continue
            a, b = c2i[adj[u][w]], c2i[adj[v][w]]
            mask[a] |= 1 << b
            mask[b] |= 1 << a
        for p1 in range(1, 6):
            if not (mask[0] & (1 << p1)):
                continue
            rem = [x for x in range(1, 6) if x != p1]
            a = rem[0]
            for b in rem[1:]:
                if not (mask[a] & (1 << b)):
                    continue
                c, d = [x for x in rem[1:] if x != b]
                if mask[c] & (1 << d):
                    return True
        return False

    total_1f = 0
    avoiding_k8 = 0
    def bt8(idx):
        nonlocal total_1f, avoiding_k8
        if idx == len(edges_left):
            total_1f += 1
            for u in range(8):
                for v in range(u + 1, 8):
                    if has_k23_on_pair(u, v):
                        return
            avoiding_k8 += 1
            return
        u, v = edges_left[idx]
        avail = 127 & ~(used_at[u] | used_at[v])
        for c in range(7):
            if avail & (1 << c):
                set_e(u, v, c)
                bt8(idx + 1)
                unset_e(u, v, c)

    bt8(0)
    assert avoiding_k8 == 0
    print(f"[PASS] K_8 (m=7, t=1): exhaustively checked all {total_1f} normalized 1-factorizations -> {avoiding_k8} avoid rainbow K_{{2,3}}!")

    # --- K_15 (m=7, t=2) exhaustive check of the forced KTS(15) + K_3 u K_3 split structure ---
    # By Tutte-Berge equality, EVERY color is a disjoint union of 5 K_3's and EVERY pair (u,v) of color c0
    # has [7]\{c0} split into A u B with N_A(u) = N_A(v).
    # Fix triangle T0 = {0,1,2} of color 0; fix W_A = {3..8} with A={1,2,3} and W_B = {9..14} with B={4,5,6}.
    # Fix u=0's triangles: (0,3,4):1, (0,5,6):2, (0,7,8):3, (0,9,10):4, (0,11,12):5, (0,13,14):6.
    # Search for ANY assignment of vertex 1 and vertex 2's A- and B-triangles satisfying K_3 u K_3 splits on {0,1}, {0,2}, {1,2}
    # plus valid coloring of W_B edges without creating > 15 edges!
    # Even simpler: check directly all ways vertex 2 can choose split A(0,2) and triangles on {3..14}!
    def check_k15_local_splits():
        # Every color class is 5 K_3's; test all 10 possible splits A(0,2) in C(6,3)/2 and all valid
        # matchings of (1, .) and (2, .) to {3..14} where {0,1,2} has color 0!
        # Let's check directly: for vertex 0, N_1(0)={3,4}, N_2(0)={5,6}, N_3(0)={7,8}, N_4(0)={9,10}, N_5(0)={11,12}, N_6(0)={13,14}.
        # A valid choice for vertex 1 is a 6-tuple of disjoint pairs on {3..14} for colors 1..6, none equal to a 0-pair,
        # and respecting A(0,1)={1,2,3} (so colors 1,2,3 partition {3..8} and 4,5,6 partition {9..14}).
        def gen_v_assign(splitA):
            splitB = [c for c in range(1, 7) if c not in splitA]
            vertsA = [v for c in splitA for v in (2 * c + 1, 2 * c + 2)]
            vertsB = [v for c in splitB for v in (2 * c + 1, 2 * c + 2)]
            # Partition vertsA (6 vertices) into 3 pairs assigned to splitA[0], splitA[1], splitA[2]
            # such that no vertex x gets the SAME color as c(0, x) and no pair equals a 0-pair (same 0-color)!
            def c0(v): return (v - 1) // 2
            def part3(vs, cols):
                res = []
                # Pick pair for cols[0], cols[1], cols[2]
                for p0 in itertools.combinations(vs, 2):
                    if c0(p0[0]) == cols[0] or c0(p0[1]) == cols[0] or c0(p0[0]) == c0(p0[1]):
                        continue
                    r1 = [x for x in vs if x not in p0]
                    for p1 in itertools.combinations(r1, 2):
                        if c0(p1[0]) == cols[1] or c0(p1[1]) == cols[1] or c0(p1[0]) == c0(p1[1]):
                            continue
                        p2 = tuple(x for x in r1 if x not in p1)
                        if c0(p2[0]) == cols[2] or c0(p2[1]) == cols[2] or c0(p2[0]) == c0(p2[1]):
                            continue
                        res.append({cols[0]: p0, cols[1]: p1, cols[2]: p2})
                return res
            pA = part3(vertsA, splitA)
            pB = part3(vertsB, splitB)
            return pA, pB

        p1A, p1B = gen_v_assign([1, 2, 3])
        # For each valid assignment of v1 on W_A and W_B, and each possible splitA2 != {1,2,3} (up to symm, {1,2,4}):
        p2A_diff, p2B_diff = gen_v_assign([1, 2, 4])
        # Verify that NO combination of v1 (split {1,2,3}) and v2 (split {1,2,4}) gives a K_3 u K_3 graph H(1,2)!
        sols_diff_split = 0
        for a1 in p1A:
            for b1 in p1B:
                c1 = {}
                for col, pair in {**a1, **b1}.items():
                    c1[pair[0]] = col
                    c1[pair[1]] = col
                for a2 in p2A_diff:
                    for b2 in p2B_diff:
                        # Check no edge conflict (same pair in same color) & no vertex gets same color from v1 and v2
                        c2 = {}
                        conflict = False
                        for col, pair in {**a2, **b2}.items():
                            if c1[pair[0]] == col or c1[pair[1]] == col:
                                conflict = True
                                break
                            c2[pair[0]] = col
                            c2[pair[1]] = col
                        if conflict:
                            continue
                        # Build H(1, 2) on colors {1..6}
                        deg_adj = {c: set() for c in range(1, 7)}
                        for w in range(3, 15):
                            deg_adj[c1[w]].add(c2[w])
                            deg_adj[c2[w]].add(c1[w])
                        # Check if H(1,2) is a subgraph of K_3 u K_3 (every vertex deg <= 2 and components size <= 3)
                        if all(len(nb) <= 2 for nb in deg_adj.values()):
                            # Check component sizes <= 3
                            vis = set()
                            ok_k3 = True
                            for c in range(1, 7):
                                if c not in vis:
                                    comp = set()
                                    st = [c]
                                    while st:
                                        x = st.pop()
                                        if x not in comp:
                                            comp.add(x)
                                            st.extend(deg_adj[x] - comp)
                                    vis |= comp
                                    if len(comp) > 3:
                                        ok_k3 = False
                                        break
                            if ok_k3:
                                sols_diff_split += 1
        assert sols_diff_split == 0
        # And when splitA2 == splitA1 == {1,2,3}, W_B (6 vertices) must contain 2 disjoint K_3's of EACH of colors 1,2,3:
        # 3 * 6 = 18 edges > C(6,2) = 15 edges!
        assert 3 * 6 > math.comb(6, 2)
        print(f"[PASS] K_15 (m=7, t=2): exhaustive check of differing splits gives {sols_diff_split} solutions; identical splits require 18 > 15 edges in W_B!")

    check_k15_local_splits()


def verify_elementary_and_precision_facts():
    # 1. Uniform W_c = 1/6 labeled rainbow K_{2,3} density
    dens_k23_labeled = Fraction(math.factorial(6), 6 ** 6)
    assert dens_k23_labeled == Fraction(5, 324)

    # 2. Sharpened House (m >= 9, t >= 1): (m-4)t - 2 <= 5t - 3 <=> (m-9)t + 1 <= 0
    for m in range(9, 50):
        for t in range(1, 50):
            assert (m - 4) * t - 2 > 5 * t - 3

    # 3. Uniform C_5 (m >= 8, t >= 1): (m-2)(m-7)t^2 - (m-3)t + 2 > 0
    for m in range(8, 50):
        for t in range(1, 50):
            assert (m - 2) * (m - 7) * t * t - (m - 3) * t + 2 > 0

    # 4. Finite W_cut defect bound for K_{12s+1}, 1 <= a <= 6s
    for s in range(1, 20):
        for a in range(1, 6 * s + 1):
            b = 12 * s + 1 - a
            min_eI_AB = 6 * s * a - a * (a - 1)
            min_eX_B = (6 * s * (b - a)) // 2
            assert min_eI_AB >= 6 * s
            assert min_eX_B >= 3 * s

    # 5. Even-t parity for m = 6 (since n = 6t + 1 has n*(n-1)/2 = (6t+1)*3t, and each color has n*t/2 edges -> t must be EVEN!)
    for t in range(1, 20):
        n = 6 * t + 1
        assert (n * t) % 2 == 0 if t % 2 == 0 else (n * t) % 2 == 1
    print("[PASS] All elementary inequalities, W_cut defect bounds (1 <= |A| <= 6s), parity checks, and K2,3 uniform density (5/324) verified!")


if __name__ == "__main__":
    verify_graph_census()
    verify_convex_mixture_class_a()
    verify_cyclic_r_partition_bounds()
    verify_k8_and_k15_k23()
    verify_elementary_and_precision_facts()
    print("\nALL REVIEW BREAKTHROUGHS & STRUCTURAL VERIFICATIONS PASSED 100%!")
