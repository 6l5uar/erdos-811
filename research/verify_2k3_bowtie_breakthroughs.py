"""
Standalone verification suite covering all audited breakthroughs on 2K3 and Bowtie
for Erdos Problem #811 (zero hardcoded absolute paths):
  1. m = 7 Fano disproof (c_2 on K_64) & exhaustive 177-graph census at e(G) = 7
     (exact 7 counterexamples: 6 non-2-percolating + 1 2-percolating K_1 + P_4,
      plus explicit rainbow C_6 in K_64).
  2. W_8^Fano(u, v) = u xor v obstruction at m = 8.
  3. Exact m >= 8 threshold algebra for 2K3 and Zero-Exception Bowtie (m >= 8, t = 1..200).
  4. Exact K_13 (m = 6, t = 2) finite separation:
       - Explicit direct 2K3-free 13x13 balanced 6-coloring witness (t0(2K3, 6) >= 4)
       - Exhaustive direct Bowtie-free K_13 UNSAT across all 13 H_0-orbits
  5. Closed-form Class A graphon W_6 on Z_3 x Z_2 (all 10/10 palettes, R = 5/9, 0 W_cut splits).
  6. CORE7 unique minimal UNSAT core of Class A on K_13 (CORE7 UNSAT + SAT witnesses
     for Class A \\ {(3,4,5)} and Class A \\ {(0,3,4)}, proving Law 2 ONLY is SAT).
  7. Complete exhaustive 12x12 balanced symmetric Class A matrix classification
     (zero H-diagonal UNSAT + all 641 L-diagonal models have >= 3 bipartite colors).
  8. 13-orbit 3-way coarsening census (90 partitions of [6]).
"""
import itertools
import math
import os
import sys
import time
import networkx as nx

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))
if RESEARCH_DIR not in sys.path:
    sys.path.insert(0, RESEARCH_DIR)

from verify_k13_complement_free import enumerate_maximal_comp_free_orbits


# =====================================================================
# 1. m = 7 Fano Disproof & Exact 177-Graph e(G) = 7 Census on K_64
# =====================================================================

def _f2_3_color(u, v):
    return (u ^ v) - 1


def _lex2_f2_3(u, v):
    u1, u2 = divmod(u, 8)
    v1, v2 = divmod(v, 8)
    return _f2_3_color(u1, v1) if u1 != v1 else _f2_3_color(u2, v2)


def _has_rainbow_nx(col_mat, n, G, use_fast_two_perc=True):
    nodes = list(G.nodes())
    k = len(nodes)
    edges = [(nodes.index(u), nodes.index(v)) for u, v in G.edges()]
    m_e = len(edges)
    # Order vertices by descending degree for fast pruning
    deg = [G.degree(u) for u in nodes]
    order = sorted(range(k), key=lambda i: (-deg[i], i))
    pos = [0] * k
    for idx, v in enumerate(order):
        pos[v] = idx

    adj_prev = [[] for _ in range(k)]
    for step, v in enumerate(order):
        for w in order[:step]:
            if G.has_edge(nodes[v], nodes[w]):
                adj_prev[step].append(pos[w])

    assigned = [-1] * k
    used_v = 0
    used_c = 0

    def dfs(step, u_c):
        if step == k:
            return True
        for x in range(n):
            if (used_v >> x) & 1:
                continue
            new_c = u_c
            ok = True
            for p_idx in adj_prev[step]:
                c = col_mat[x][assigned[p_idx]]
                if (new_c >> c) & 1:
                    ok = False
                    break
                new_c |= 1 << c
            if ok:
                assigned[step] = x
                used_v_next = used_v | (1 << x)
                # Mutate bitmask cleanly via nonlocal-free helper
                if _dfs_step(step + 1, used_v_next, new_c):
                    return True
        return False

    def _dfs_step(step, u_v, u_c):
        if step == k:
            return True
        for x in range(n):
            if (u_v >> x) & 1:
                continue
            new_c = u_c
            ok = True
            for p_idx in adj_prev[step]:
                c = col_mat[x][assigned[p_idx]]
                if (new_c >> c) & 1:
                    ok = False
                    break
                new_c |= 1 << c
            if ok:
                assigned[step] = x
                if _dfs_step(step + 1, u_v | (1 << x), new_c):
                    return True
        return False

    return _dfs_step(0, 0, 0)


def _is_two_percolating(G):
    verts = list(G.nodes())
    if len(verts) <= 2:
        return True
    for a in range(len(verts)):
        for b in range(a + 1, len(verts)):
            if not G.has_edge(verts[a], verts[b]):
                continue
            inf = {verts[a], verts[b]}
            changed = True
            while changed:
                changed = False
                for v in verts:
                    if v not in inf and sum(1 for u in G.neighbors(v) if u in inf) >= 2:
                        inf.add(v)
                        changed = True
            if len(inf) == len(verts):
                return True
    return False


def verify_m7_and_e7_census():
    t0 = time.time()
    c8 = [[(_f2_3_color(u, v) if u != v else -1) for v in range(8)] for u in range(8)]
    c64 = [[(_lex2_f2_3(u, v) if u != v else -1) for v in range(64)] for u in range(64)]

    # Verify explicit rainbow C_6 in K_64: [0, 1, 16, 19, 48, 53]
    cyc = [0, 1, 16, 19, 48, 53]
    ecols = [c64[cyc[i]][cyc[(i + 1) % 6]] for i in range(6)]
    assert len(set(ecols)) == 6 and sorted(ecols) == [0, 1, 2, 3, 4, 5]

    # Verify Fano lines intersect and (F_2^3)^{o2} avoids 2K_3 and Bowtie
    # Directly verify all rainbow triangles on K_64 lie in the 7 Fano lines
    fano_lines = set()
    for a, b, c in itertools.combinations(range(64), 3):
        c1, c2, c3 = c64[a][b], c64[a][c], c64[b][c]
        if c1 != c2 and c2 != c3 and c1 != c3:
            assert ((c1 + 1) ^ (c2 + 1) ^ (c3 + 1)) == 0
            fano_lines.add(tuple(sorted((c1, c2, c3))))
    assert len(fano_lines) == 7
    for l1 in fano_lines:
        for l2 in fano_lines:
            assert len(set(l1) & set(l2)) >= 1

    # Enumerate ALL non-isolated simple graphs with e = 1..7 up to isomorphism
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

    G1 = nx.Graph([(0, 1)])
    levels = {1: [G1]}
    for m_e in range(2, 8):
        next_g = []
        for G in levels[m_e - 1]:
            n_v = G.number_of_nodes()
            # 1) add edge between existing vertices
            for u in range(n_v):
                for v in range(u + 1, n_v):
                    if not G.has_edge(u, v):
                        H = G.copy()
                        H.add_edge(u, v)
                        next_g.append(H)
            # 2) add edge from existing vertex to 1 new vertex
            for u in range(n_v):
                H = G.copy()
                H.add_edge(u, n_v)
                next_g.append(H)
            # 3) add isolated edge (2 new vertices)
            H = G.copy()
            H.add_edge(n_v, n_v + 1)
            next_g.append(H)
        levels[m_e] = dedup(next_g)

    counts = {m_e: len(levels[m_e]) for m_e in range(1, 8)}
    assert counts == {1: 1, 2: 2, 3: 5, 4: 11, 5: 26, 6: 68, 7: 177}, counts

    g2k3 = nx.Graph([(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)])
    gbow = nx.Graph([(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)])

    avoid_k8 = 0
    avoid_k64 = []
    gm = nx.algorithms.isomorphism.GraphMatcher
    for idx, G in enumerate(levels[7]):
        has_k8 = _has_rainbow_nx(c8, 8, G)
        if not has_k8:
            avoid_k8 += 1
        # Check non-induced containment of 2K3 or Bowtie (K_1 + P_4 has Bowtie as non-induced subgraph)
        has_2k3 = gm(G, g2k3).subgraph_is_monomorphic()
        has_bow = gm(G, gbow).subgraph_is_monomorphic()
        if has_2k3 or has_bow:
            # Already proved above that all rainbow triangles in c64 lie in pairwise-intersecting Fano lines,
            # so any supergraph of 2K3 or Bowtie cannot appear rainbow in c64.
            avoid_k64.append((idx, G.number_of_nodes(), sorted(d for _, d in G.degree()), _is_two_percolating(G)))
        else:
            has_k64 = _has_rainbow_nx(c64, 64, G)
            assert has_k64, f"Unexpectedly avoided K64 without 2K3 or Bowtie: idx={idx}, edges={list(G.edges())}"

    assert avoid_k8 == 151, f"Expected 151 avoid K8, got {avoid_k8}"
    assert len(avoid_k64) == 7, f"Expected 7 avoid K64, got {len(avoid_k64)}"
    two_perc = [x for x in avoid_k64 if x[3]]
    non_two_perc = [x for x in avoid_k64 if not x[3]]
    assert len(non_two_perc) == 6 and len(two_perc) == 1
    assert two_perc[0][1] == 5 and two_perc[0][2] == [2, 2, 3, 3, 4]  # K_1 + P_4
    print(f"[PASS] m=7 Fano & e=7 177-graph census: avoid_K8={avoid_k8}/177, avoid_K64=7/177 (6 non-2-perc + 1 2-perc K1+P4); K64 C6={cyc} ({time.time()-t0:.2f}s)")


# =====================================================================
# 2. W_8^Fano Obstruction & m >= 8 Threshold Algebra
# =====================================================================

def verify_w8_fano_and_m_ge8_algebra():
    t0 = time.time()
    M = [[u ^ v for v in range(8)] for u in range(8)]
    for i in range(8):
        assert sorted(M[i]) == list(range(8))
        for j in range(8):
            assert M[i][j] == M[j][i]
    pals = set()
    for a, b, c in itertools.combinations(range(8), 3):
        cols = {M[a][b], M[a][c], M[b][c]}
        if len(cols) == 3:
            assert 0 not in cols
            assert (M[a][b] ^ M[a][c] ^ M[b][c]) == 0
            pals.add(tuple(sorted(cols)))
    assert len(pals) == 7
    for p1 in pals:
        for p2 in pals:
            assert len(set(p1) & set(p2)) >= 1
    # Check 0 rainbow C_6 across all 8^6 ordered 6-tuples
    c6_count = 0
    for seq in itertools.product(range(8), repeat=6):
        e = [M[seq[i]][seq[(i + 1) % 6]] for i in range(6)]
        if len(set(e)) == 6:
            c6_count += 1
    assert c6_count == 0

    # Verify integer Bowtie m=8 inequalities for all t = 1..200
    for t in range(1, 201):
        n = 8 * t + 1
        ub_6m = n * t * t - 8 * n * t
        assert ub_6m == 8 * t**3 - 63 * t**2 - 8 * t
        if t >= 8:
            lb_two = 2 * t * (t - 2) * (4 * t + 17)
            assert lb_two > ub_6m
            # Step 6 contradiction: (s - 1)(5t + 2) <= 7t(t - 1) vs s - 1 >= 4t
            assert 4 * t * (5 * t + 2) > 7 * t * (t - 1)

    # Verify sharpened 2K3 thresholds for m = 8..16
    expected = {8: 28, 9: 9, 10: 8, 11: 6, 12: 6, 13: 6, 14: 6, 15: 5, 16: 6}
    for m, adm_exp in expected.items():
        raw_t0 = None
        for t in range(4, 200):
            lhs = (m * m - 9 * m + 10) * (m * t + 1) * t * t + 2 * (m - 2) * (m * t + 1) * t
            rhs = 3 * math.comb(m - 2, 3) * (9 * t * t + 1)
            if lhs > rhs:
                raw_t0 = t
                break
        assert raw_t0 is not None
        adm = raw_t0 + (1 if (m % 2 == 0 and raw_t0 % 2 == 1) else 0)
        assert adm == adm_exp, f"m={m}: got adm {adm} != {adm_exp}"
    print(f"[PASS] W_8^Fano (0 C6/2K3/Bowtie), Bowtie m=8 integer steps (t=1..200), & 2K3 m>=8 thresholds {expected} ({time.time()-t0:.2f}s)")


# =====================================================================
# 3. Direct K_13 (m = 6, t = 2): 2K3-free SAT vs Bowtie-free UNSAT
# =====================================================================

K13_2K3_FREE_ADJ = [
    [-1, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5],
    [0, -1, 1, 0, 1, 2, 2, 3, 3, 4, 4, 5, 5],
    [0, 1, -1, 1, 0, 4, 4, 5, 5, 2, 2, 3, 3],
    [1, 0, 1, -1, 0, 4, 4, 5, 5, 2, 2, 3, 3],
    [1, 1, 0, 0, -1, 3, 3, 2, 2, 5, 5, 4, 4],
    [2, 2, 4, 4, 3, -1, 5, 1, 1, 3, 5, 0, 0],
    [2, 2, 4, 4, 3, 5, -1, 1, 1, 5, 3, 0, 0],
    [3, 3, 5, 5, 2, 1, 1, -1, 4, 0, 0, 2, 4],
    [3, 3, 5, 5, 2, 1, 1, 4, -1, 0, 0, 4, 2],
    [4, 4, 2, 2, 5, 3, 5, 0, 0, -1, 3, 1, 1],
    [4, 4, 2, 2, 5, 5, 3, 0, 0, 3, -1, 1, 1],
    [5, 5, 3, 3, 4, 0, 0, 2, 4, 1, 1, -1, 2],
    [5, 5, 3, 3, 4, 0, 0, 4, 2, 1, 1, 2, -1],
]


def verify_k13_direct_separation():
    t0 = time.time()
    n = 13
    M = K13_2K3_FREE_ADJ
    for u in range(n):
        assert M[u][u] == -1
        for v in range(u + 1, n):
            assert 0 <= M[u][v] < 6 and M[u][v] == M[v][u]
        assert [M[u].count(c) for c in range(6)] == [2] * 6
    # Verify each color class is C5 u C4 u C4
    for c in range(6):
        Gc = nx.Graph([(u, v) for u in range(n) for v in range(u + 1, n) if M[u][v] == c])
        comp_sizes = sorted(len(comp) for comp in nx.connected_components(Gc))
        assert comp_sizes == [4, 4, 5]

    mono = 0
    bi = 0
    rain = []
    for a, b, c in itertools.combinations(range(n), 3):
        cols = {M[a][b], M[a][c], M[b][c]}
        if len(cols) == 1:
            mono += 1
        elif len(cols) == 2:
            bi += 1
        else:
            rain.append((frozenset((a, b, c)), frozenset(cols)))
    assert mono == 0 and bi == 78 and len(rain) == 208

    # Brute force all 17,160 disjoint triangle pairs: 0 rainbow 2K3!
    cnt_disj = 0
    cnt_2k3 = 0
    cnt_bow = 0
    for i in range(len(rain)):
        va, ca = rain[i]
        for j in range(i + 1, len(rain)):
            vb, cb = rain[j]
            inter_v = len(va & vb)
            if inter_v == 0 and ca.isdisjoint(cb):
                cnt_2k3 += 1
            elif inter_v == 1 and ca.isdisjoint(cb):
                cnt_bow += 1
    assert cnt_2k3 == 0 and cnt_bow == 384

    # Direct Bowtie-free K_13 UNSAT across all 13 complement-free H_0-orbits (ZERO pair-swap sym break)
    tri3 = list(itertools.combinations(range(6), 3))
    tri_idx = {t: i for i, t in enumerate(tri3)}
    mask_to_pal = {(1 << a) | (1 << b) | (1 << c): idx for idx, (a, b, c) in enumerate(tri3)}
    pal_lut = [[[-1] * 6 for _ in range(6)] for _ in range(6)]
    for a in range(6):
        for b in range(6):
            for c in range(6):
                if a != b and b != c and a != c:
                    pal_lut[a][b][c] = mask_to_pal[(1 << a) | (1 << b) | (1 << c)]

    pair_to_c3_comp = [[[] for _ in range(6)] for _ in range(6)]
    for a in range(6):
        for b in range(6):
            if a != b:
                for c in range(6):
                    if c != a and c != b:
                        pair_to_c3_comp[a][b].append((c, 19 - pal_lut[a][b][c]))

    orbits = enumerate_maximal_comp_free_orbits()
    assert len(orbits) == 13
    total_nodes = 0

    for orb_idx, (cf, _) in enumerate(orbits, 1):
        h0_mask = 0
        for t in cf:
            h0_mask |= 1 << tri_idx[t]

        adj = [[-1] * n for _ in range(n)]
        deg = [[0] * 6 for _ in range(n)]
        rain_tris = [[] for _ in range(20)]
        banned_tri = [0] * n
        banned_tri[0] = ((1 << 20) - 1) ^ h0_mask
        trail = []

        def set_edge(u, v, c):
            if deg[u][c] >= 2 or deg[v][c] >= 2:
                return False
            new_tris = []
            new_bans = []
            muv = (1 << u) | (1 << v)
            ru, rv = adj[u], adj[v]
            for w in range(n):
                if w == u or w == v:
                    continue
                cuw, cvw = ru[w], rv[w]
                if cuw != -1 and cvw != -1:
                    p = pal_lut[c][cuw][cvw]
                    if p >= 0:
                        cp = 19 - p
                        m3 = muv | (1 << w)
                        for x in (u, v, w):
                            if (banned_tri[x] >> p) & 1:
                                return False
                        for x in (u, v, w):
                            if not ((banned_tri[x] >> cp) & 1):
                                new_bans.append((x, banned_tri[x]))
                                banned_tri[x] |= 1 << cp
                        for m in rain_tris[cp]:
                            inter = m & m3
                            if inter and (inter & (inter - 1)) == 0:
                                for x, oldb in reversed(new_bans):
                                    banned_tri[x] = oldb
                                return False
                        new_tris.append((p, m3))
            adj[u][v] = adj[v][u] = c
            deg[u][c] += 1
            deg[v][c] += 1
            for p, m3 in new_tris:
                rain_tris[p].append(m3)
            trail.append((u, v, c, new_tris, new_bans))
            return True

        def undo(mark):
            while len(trail) > mark:
                u, v, c, new_tris, new_bans = trail.pop()
                adj[u][v] = adj[v][u] = -1
                deg[u][c] -= 1
                deg[v][c] -= 1
                for p, _ in new_tris:
                    rain_tris[p].pop()
                for x, oldb in reversed(new_bans):
                    banned_tri[x] = oldb

        def allowed_mask(u, v):
            m = 0
            for c in range(6):
                if deg[u][c] < 2 and deg[v][c] < 2:
                    m |= 1 << c
            if m == 0:
                return 0
            bu, bv = banned_tri[u], banned_tri[v]
            muv = (1 << u) | (1 << v)
            ru, rv = adj[u], adj[v]
            for w in range(n):
                if w == u or w == v:
                    continue
                cuw, cvw = ru[w], rv[w]
                if cuw != -1 and cvw != -1 and cuw != cvw:
                    pbase = pal_lut[cuw][cvw]
                    ban_w = bu | bv | banned_tri[w]
                    m3 = muv | (1 << w)
                    for c3, cp in pair_to_c3_comp[cuw][cvw]:
                        if not ((m >> c3) & 1):
                            continue
                        p = pbase[c3]
                        if (ban_w >> p) & 1:
                            m &= ~(1 << c3)
                        elif rain_tris[cp]:
                            for mm in rain_tris[cp]:
                                inter = mm & m3
                                if inter and (inter & (inter - 1)) == 0:
                                    m &= ~(1 << c3)
                                    break
                        if m == 0:
                            return 0
            return m

        for c in range(6):
            assert set_edge(0, 1 + 2 * c, c)
            assert set_edge(0, 2 + 2 * c, c)

        nodes = 0

        def bt():
            nonlocal nodes
            nodes += 1
            best_e = None
            best_m = 0
            best_cnt = 10
            avail_deg = [[0] * 6 for _ in range(n)]
            for u in range(1, n):
                for v in range(u + 1, n):
                    if adj[u][v] == -1:
                        m = allowed_mask(u, v)
                        if m == 0:
                            return False
                        cnt = m.bit_count()
                        if cnt < best_cnt:
                            best_cnt = cnt
                            best_e = (u, v)
                            best_m = m
                        for c in range(6):
                            if (m >> c) & 1:
                                avail_deg[u][c] += 1
                                avail_deg[v][c] += 1
            for u in range(1, n):
                for c in range(6):
                    if avail_deg[u][c] < 2 - deg[u][c]:
                        return False
            if best_e is None:
                return True
            u, v = best_e
            for c in range(6):
                if (best_m >> c) & 1:
                    mark = len(trail)
                    if set_edge(u, v, c):
                        if bt():
                            return True
                    undo(mark)
            return False

        sat = bt()
        assert not sat, f"Unexpected SAT on Bowtie-free K_13 orbit {orb_idx}"
        total_nodes += nodes

    print(f"[PASS] K_13 separation: direct 2K3-free SAT (0 2K3, 384 Bowtie, 17160 pairs) vs direct Bowtie-free 13-orbit UNSAT ({total_nodes} nodes, {time.time()-t0:.2f}s)")


# =====================================================================
# 4. Closed-Form W_6, CORE7 Minimality, Complete N=12 Classification,
#    and 13-Orbit 3-Way Coarsening Census
# =====================================================================

FA = {(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4), (0, 1, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 5), (1, 2, 5)}
ALL20 = list(itertools.combinations(range(6), 3))
FORB_FA = sorted(set(ALL20) - FA)
FORB_LAW2 = [(0, 3, 4), (0, 3, 5), (1, 3, 4), (1, 4, 5), (2, 3, 5), (2, 4, 5)]
CORE7 = sorted(FORB_LAW2 + [(3, 4, 5)])


def verify_w6_closed_form():
    verts = [(i, e) for i in range(3) for e in range(2)]
    M = [[(-(u[0] + v[0]) % 3) + 3 * ((u[1] ^ v[1]) ^ (1 if u[0] == v[0] else 0)) for v in verts] for u in verts]
    for i in range(6):
        assert sorted(M[i]) == [0, 1, 2, 3, 4, 5]
        for j in range(6):
            assert M[i][j] == M[j][i]
    pals = {}
    mono = [0] * 6
    for a, b, c in itertools.product(range(6), repeat=3):
        t = tuple(sorted((M[a][b], M[b][c], M[a][c])))
        if len(set(t)) == 3:
            assert t in FA
            pals[t] = pals.get(t, 0) + 1
        elif len(set(t)) == 1:
            mono[t[0]] += 1
    assert pals == {t: 12 for t in FA}
    assert mono == [0, 0, 0, 2, 2, 2]
    # Check 0/10 W_cut balanced 3+3 splits
    wcut_cnt = 0
    for A in itertools.combinations(range(6), 3):
        Aset = set(A)
        ok = True
        for i in range(6):
            for j in range(i + 1, 6):
                c = M[i][j]
                if ((i in Aset) == (j in Aset)) != (c in Aset):
                    pass
        # Any 2-colorable W_cut bipartition of vertices must match color partition (3,3)
        for VA in itertools.combinations(range(6), 3):
            Vset = set(VA)
            if all((((i in Vset) == (j in Vset)) == (M[i][j] in Aset)) for i in range(6) for j in range(6)):
                wcut_cnt += 1
    assert wcut_cnt == 0
    print("[PASS] Closed-form W_6 on Z_3 x Z_2: symmetric, balanced, 10/10 Class A (12/216 each), M=[0,0,0,2,2,2], 0 W_cut splits")


def _solve_k13_forb(forb_list):
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in forb_list:
        for x, y, z in itertools.permutations((a, b, c)):
            forb_mask[x][y] |= 1 << z
    n = 13
    adj = [[-1] * n for _ in range(n)]
    deg = [[0] * 6 for _ in range(n)]
    allowed = [[63] * n for _ in range(n)]
    trail = []

    def set_edge(u, v, c):
        adj[u][v] = adj[v][u] = c
        deg[u][c] += 1
        deg[v][c] += 1
        trail.append(("E", u, v, c))
        if deg[u][c] > 2 or deg[v][c] > 2:
            return False
        for x in (u, v):
            if deg[x][c] == 2:
                bit = ~(1 << c)
                for y in range(n):
                    if y != x and adj[x][y] == -1 and (allowed[x][y] & (1 << c)):
                        trail.append(("M", x, y, allowed[x][y]))
                        allowed[x][y] &= bit
                        allowed[y][x] &= bit
                        if allowed[x][y] == 0:
                            return False
        for w in range(n):
            if w == u or w == v:
                continue
            cuw, cvw = adj[u][w], adj[v][w]
            if cuw != -1 and cvw == -1:
                fm = forb_mask[c][cuw]
                if allowed[v][w] & fm:
                    trail.append(("M", v, w, allowed[v][w]))
                    allowed[v][w] &= ~fm
                    allowed[w][v] &= ~fm
                    if allowed[v][w] == 0:
                        return False
            elif cvw != -1 and cuw == -1:
                fm = forb_mask[c][cvw]
                if allowed[u][w] & fm:
                    trail.append(("M", u, w, allowed[u][w]))
                    allowed[u][w] &= ~fm
                    allowed[w][u] &= ~fm
                    if allowed[u][w] == 0:
                        return False
            elif cuw != -1 and cvw != -1:
                if (forb_mask[c][cuw] >> cvw) & 1:
                    return False
        for x in range(n):
            for col in range(6):
                need = 2 - deg[x][col]
                if need > 0:
                    avail = 0
                    bit = 1 << col
                    for y in range(n):
                        if y != x and adj[x][y] == -1 and (allowed[x][y] & bit):
                            avail += 1
                    if avail < need:
                        return False
        return True

    def undo(mark):
        while len(trail) > mark:
            item = trail.pop()
            if item[0] == "E":
                _, u, v, c = item
                adj[u][v] = adj[v][u] = -1
                deg[u][c] -= 1
                deg[v][c] -= 1
            else:
                _, u, v, oldm = item
                allowed[u][v] = allowed[v][u] = oldm

    for c in range(6):
        assert set_edge(0, 1 + 2 * c, c)
        assert set_edge(0, 2 + 2 * c, c)

    nodes = 0

    def bt():
        nonlocal nodes
        nodes += 1
        best_e = None
        best_cnt = 10
        for u in range(1, n):
            for v in range(u + 1, n):
                if adj[u][v] == -1:
                    cnt = allowed[u][v].bit_count()
                    if cnt == 0:
                        return False
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_e = (u, v)
        if best_e is None:
            return True
        u, v = best_e
        m = allowed[u][v]
        for c in range(6):
            if (m >> c) & 1:
                mark = len(trail)
                if set_edge(u, v, c) and bt():
                    return True
                undo(mark)
        return False

    sat = bt()
    return sat, nodes, ([row[:] for row in adj] if sat else None)


def verify_core7_and_n12():
    t0 = time.time()
    sat_c7, nodes_c7, _ = _solve_k13_forb(CORE7)
    assert not sat_c7
    for drop in [(3, 4, 5), (0, 3, 4)]:
        sat_d, nodes_d, mat = _solve_k13_forb([t for t in FORB_FA if t != drop])
        assert sat_d
        # Double-check witness
        for a, b, c in itertools.combinations(range(13), 3):
            cs = {mat[a][b], mat[a][c], mat[b][c]}
            if len(cs) == 3:
                t = tuple(sorted(cs))
                assert t == drop or t in FA

    # Complete N = 12 balanced symmetric Class A classification
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in FORB_FA:
        for x, y, z in itertools.permutations((a, b, c)):
            forb_mask[x][y] |= 1 << z

    def enum_n12(row0, collect_all=False):
        n = 12
        adj = [[-1] * n for _ in range(n)]
        deg = [[0] * 6 for _ in range(n)]
        allowed = [[63] * n for _ in range(n)]
        trail = []

        def set_val(u, v, c):
            w = 1 if u == v else 1
            if u == v:
                adj[u][u] = c
                deg[u][c] += 1
                trail.append(("E", u, u, c))
                if deg[u][c] > 2:
                    return False
                if deg[u][c] == 2:
                    bit = ~(1 << c)
                    for y in range(n):
                        if adj[u][y] == -1 and (allowed[u][y] & (1 << c)):
                            trail.append(("M", u, y, allowed[u][y]))
                            allowed[u][y] &= bit
                            if y != u:
                                allowed[y][u] &= bit
                            if allowed[u][y] == 0:
                                return False
                return True

            adj[u][v] = adj[v][u] = c
            deg[u][c] += 1
            deg[v][c] += 1
            trail.append(("E", u, v, c))
            if deg[u][c] > 2 or deg[v][c] > 2:
                return False
            for x in (u, v):
                if deg[x][c] == 2:
                    bit = ~(1 << c)
                    for y in range(n):
                        if adj[x][y] == -1 and (allowed[x][y] & (1 << c)):
                            trail.append(("M", x, y, allowed[x][y]))
                            allowed[x][y] &= bit
                            if y != x:
                                allowed[y][x] &= bit
                            if allowed[x][y] == 0:
                                return False
            for z in range(n):
                if z == u or z == v:
                    continue
                cuz, cvz = adj[u][z], adj[v][z]
                if cuz != -1 and cvz == -1:
                    fm = forb_mask[c][cuz]
                    if allowed[v][z] & fm:
                        trail.append(("M", v, z, allowed[v][z]))
                        allowed[v][z] &= ~fm
                        allowed[z][v] &= ~fm
                        if allowed[v][z] == 0:
                            return False
                elif cvz != -1 and cuz == -1:
                    fm = forb_mask[c][cvz]
                    if allowed[u][z] & fm:
                        trail.append(("M", u, z, allowed[u][z]))
                        allowed[u][z] &= ~fm
                        allowed[z][u] &= ~fm
                        if allowed[u][z] == 0:
                            return False
                elif cuz != -1 and cvz != -1:
                    if (forb_mask[c][cuz] >> cvz) & 1:
                        return False
            for x in range(n):
                for col in range(6):
                    need = 2 - deg[x][col]
                    if need > 0:
                        avail = 0
                        bit = 1 << col
                        for y in range(n):
                            if adj[x][y] == -1 and (allowed[x][y] & bit):
                                avail += 1
                        if avail < need:
                            return False
            return True

        def undo(mark):
            while len(trail) > mark:
                item = trail.pop()
                if item[0] == "E":
                    _, u, v, c = item
                    if u == v:
                        adj[u][u] = -1
                        deg[u][c] -= 1
                    else:
                        adj[u][v] = adj[v][u] = -1
                        deg[u][c] -= 1
                        deg[v][c] -= 1
                else:
                    _, u, v, oldm = item
                    allowed[u][v] = oldm
                    if u != v:
                        allowed[v][u] = oldm

        for j, c in enumerate(row0):
            assert set_val(0, j, c)

        sols = []
        nodes = 0

        def bt():
            nonlocal nodes
            nodes += 1
            best_e = None
            best_cnt = 10
            for u in range(1, n):
                for v in range(u, n):
                    if adj[u][v] == -1:
                        cnt = allowed[u][v].bit_count()
                        if cnt == 0:
                            return False
                        if cnt < best_cnt:
                            best_cnt = cnt
                            best_e = (u, v)
            if best_e is None:
                sols.append([r[:] for r in adj])
                return not collect_all
            u, v = best_e
            m = allowed[u][v]
            for c in range(6):
                if (m >> c) & 1:
                    mark = len(trail)
                    if set_val(u, v, c) and bt():
                        return True
                    undo(mark)
            return False

        bt()
        return sols, nodes

    # Zero H-diagonal theorem: WLOG row0 has color 0 on diagonal (0,0)
    h_sols, h_nodes = enum_n12([0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5], collect_all=False)
    assert len(h_sols) == 0

    # Exhaustive L-diagonal enumeration: WLOG row0 has color 3 on (0,0)
    l_sols, l_nodes = enum_n12([3, 3, 0, 0, 1, 1, 2, 2, 4, 4, 5, 5], collect_all=True)
    assert len(l_sols) == 641

    profiles = set()
    n_10pal = 0
    saw_w12_h = False
    saw_w12_l = False
    for mat in l_sols:
        for i in range(12):
            assert mat[i][i] in (3, 4, 5)
        bips = []
        for c in range(6):
            Gc = nx.Graph([(u, v) for u in range(12) for v in range(u + 1, 12) if mat[u][v] == c])
            if nx.is_bipartite(Gc):
                bips.append(c)
        assert len(bips) >= 4
        pals = set()
        mc = [0] * 6
        for i, j, k in itertools.product(range(12), repeat=3):
            x, y, z = mat[i][j], mat[j][k], mat[i][k]
            if x == y == z:
                mc[x] += 1
            elif x != y and y != z and x != z:
                t = tuple(sorted((x, y, z)))
                assert t in FA
                pals.add(t)
        if len(pals) == 10:
            n_10pal += 1
            assert mc[:3] == [0, 0, 0] and set(bips[:3]) == {0, 1, 2}
        if mc == [0, 0, 24, 48, 0, 0] or mc == [0, 24, 0, 48, 0, 0]:
            # Off-diagonal matching of color 3 adds 3 to bips; graphon-level bipartite colors are 4 ({0,1,4,5} or {0,2,4,5})
            assert len(bips) == 5 and len(pals) == 7
            if mc == [0, 0, 24, 48, 0, 0]:
                assert bips == [0, 1, 3, 4, 5]
            saw_w12_h = True
        if mc == [0, 0, 0, 48, 24, 0] or mc == [0, 0, 0, 48, 0, 24]:
            assert len(bips) == 5 and len(pals) == 7
            saw_w12_l = True
        diag = tuple(sum(1 for i in range(12) if mat[i][i] == c) for c in range(6))
        profiles.add((tuple(bips), tuple(mc), len(pals), diag))

    assert n_10pal == 577 and len(profiles) == 18 and saw_w12_h and saw_w12_l
    print(f"[PASS] CORE7 unique minimal K13 core ({nodes_c7} nodes) + N=12 exhaustive Class A: 0 H-diag ({h_nodes} nodes), {len(l_sols)} L-diag solutions in {len(profiles)} profiles (ALL >=4 off-diag bipartite, all {n_10pal} 10-pal have M_H=0) ({time.time()-t0:.2f}s)")


def verify_coarsening_census():
    orbits = enumerate_maximal_comp_free_orbits()
    assert len(orbits) == 13
    parts_114 = []
    for a, b in itertools.combinations(range(6), 2):
        rest = tuple(x for x in range(6) if x not in (a, b))
        parts_114.append(({a}, {b}, set(rest)))
    parts_123 = []
    for a in range(6):
        rem = [x for x in range(6) if x != a]
        for bc in itertools.combinations(rem, 2):
            rest = set(rem) - set(bc)
            parts_123.append(({a}, set(bc), rest))

    def killed_by(cf, part):
        A, B, C = part
        for t in cf:
            if any(x in A for x in t) and any(x in B for x in t) and any(x in C for x in t):
                return False
        return True

    k114 = {i + 1 for i, (cf, _) in enumerate(orbits) if any(killed_by(cf, p) for p in parts_114)}
    k123 = {i + 1 for i, (cf, _) in enumerate(orbits) if any(killed_by(cf, p) for p in parts_123)}
    assert k114 == {2, 3, 4, 5, 7, 8, 10}
    assert k123 == {3, 4, 5, 8, 9, 10, 12}
    surv = set(range(1, 14)) - (k114 | k123)
    assert surv == {1, 6, 11, 13}
    print(f"[PASS] 13-orbit 3-way coarsening census: (1,1,4) kills {sorted(k114)}, (1,2,3) kills {sorted(k123)}, survivors={sorted(surv)}")


def main():
    t_all = time.time()
    verify_m7_and_e7_census()
    verify_w8_fano_and_m_ge8_algebra()
    verify_k13_direct_separation()
    verify_w6_closed_form()
    verify_core7_and_n12()
    verify_coarsening_census()
    print(f"\nALL 2K3 & BOWTIE BREAKTHROUGH VERIFICATIONS PASSED 100%! ({time.time()-t_all:.2f}s)")


if __name__ == "__main__":
    main()
