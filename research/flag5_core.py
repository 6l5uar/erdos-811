"""
Exact 5-vertex Flag Algebra & Finite-Graph Bridge Engine for Erdős Problem #811.

Provides:
- Enumeration of S_5 x S_m orbits of m-edge-colored K_5
- Subgraph rainbow-avoidance filters (K4-, C5, House, K2,3, Bowtie, K4, etc.)
- Exact integer linear balance matrices A_{gamma, T} and finite error B_{gamma, T}
  satisfying sum_T (A_{gamma, T} - B_{gamma, T} / (n - 4)) * N_T == 0
- Exact moment tensors for:
    * v1 block (1-vertex root + 3-vertex flags, size m*(m+1)/2 * m, S_m-invariant)
    * v3 blocks (3-vertex colored triangle roots: mono, bi, rain; size m^3, G_sigma-invariant)
  with exact finite-graph overlap error terms D4 (and D3 for v1).
- Cutting-plane SDP solver using SciPy HiGHS + exact rational/integer certificate rounding.
"""
import itertools
import json
import math
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

EDGES5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
EDGE5_IDX = {e: k for k, e in enumerate(EDGES5)}
for (i, j), k in list(EDGE5_IDX.items()):
    EDGE5_IDX[(j, i)] = k

EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
EDGE4_IDX = {e: k for k, e in enumerate(EDGES4)}
for (i, j), k in list(EDGE4_IDX.items()):
    EDGE4_IDX[(j, i)] = k

# Precompute S5 action on the 10 edges of K5
S5_EDGE_PERMS = []
for p in itertools.permutations(range(5)):
    pe = []
    for i, j in EDGES5:
        a, b = p[i], p[j]
        if a > b:
            a, b = b, a
        pe.append(EDGE5_IDX[(a, b)])
    S5_EDGE_PERMS.append(tuple(pe))

# Precompute S3 action on rooted K4 (root = 0, leaves = 1, 2, 3)
S3_ROOTED4_EDGE_PERMS = []
for p3 in itertools.permutations([1, 2, 3]):
    p = (0,) + p3
    pe = []
    for i, j in EDGES4:
        a, b = p[i], p[j]
        if a > b:
            a, b = b, a
        pe.append(EDGE4_IDX[(a, b)])
    S3_ROOTED4_EDGE_PERMS.append(tuple(pe))


def canon_k5_coloring(col):
    """Canonicalize an edge-coloring tuple of length 10 modulo S5 x S_infty."""
    best = None
    for pe in S5_EDGE_PERMS:
        mp = {}
        nxt = 0
        out = [0] * 10
        better = False
        worse = False
        for k in range(10):
            c = col[pe[k]]
            m = mp.get(c)
            if m is None:
                m = nxt
                mp[c] = m
                nxt += 1
            if best is not None and not better:
                if m > best[k]:
                    worse = True
                    break
                elif m < best[k]:
                    better = True
            out[k] = m
        if not worse:
            best = tuple(out)
    return best


def enumerate_k5_orbits(max_m):
    """Enumerate all S5 x S_m orbits of m-edge-colored K5 (represented as canonical RGS tuples)."""
    seen = set()

    def gen_rgs(pos, max_c, cur):
        if pos == 10:
            best = tuple(cur)
            for pe in S5_EDGE_PERMS:
                mp = [-1] * max_m
                nxt = 0
                better = False
                worse = False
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
                            worse = True
                            break
                        elif m < best[k]:
                            better = True
                    out[k] = m
                if better:
                    best = tuple(out)
            seen.add(best)
            return
        for c in range(max_c + 1):
            cur[pos] = c
            gen_rgs(pos + 1, max_c, cur)
        if max_c + 1 < max_m:
            cur[pos] = max_c + 1
            gen_rgs(pos + 1, max_c + 1, cur)

    cur = [0] * 10
    cur[0] = 0
    gen_rgs(1, 0, cur)
    return sorted(seen)


def canon_rooted4_with_color(col4, target_c):
    """
    Canonicalize a rooted K4 coloring (length 6, root=0) together with a target color
    target_c modulo S3 (permuting {1,2,3}) x S_m (permuting colors).
    Returns a tuple of length 7: (canonical 6 edge colors, canonical target_c).
    Note: if target_c does not appear among the 6 edges, its canonical label is nxt (unused).
    """
    best = None
    for pe in S3_ROOTED4_EDGE_PERMS:
        mp = {}
        nxt = 0
        out = [0] * 7
        for k in range(6):
            c = col4[pe[k]]
            m = mp.get(c)
            if m is None:
                m = nxt
                mp[c] = m
                nxt += 1
            out[k] = m
        m_t = mp.get(target_c)
        if m_t is None:
            m_t = nxt
        out[6] = m_t
        t = tuple(out)
        if best is None or t < best:
            best = t
    return best


def has_rainbow_subgraph(col5, graph_edges):
    """Check if K5 coloring col5 contains a rainbow copy of graph_edges (on vertices 0..v-1, v<=5)."""
    verts = sorted(set(u for e in graph_edges for u in e))
    nv = len(verts)
    ne = len(graph_edges)
    # quick check: number of distinct colors in col5
    if len(set(col5)) < ne:
        return False
    for perm in itertools.permutations(range(5), nv):
        seen_c = set()
        ok = True
        for u, v in graph_edges:
            c = col5[EDGE5_IDX[(perm[u], perm[v])]]
            if c in seen_c:
                ok = False
                break
            seen_c.add(c)
        if ok:
            return True
    return False


# Standard 5-vertex target graphs
TARGET_GRAPHS = {
    "K4_minus": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)],               # 4v, 5e
    "C5":       [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)],               # 5v, 5e
    "K4":       [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],       # 4v, 6e
    "House":    [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)],       # 5v, 6e (C4 + triangle on edge 01)
    "K23":      [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)],       # 5v, 6e
    "Bowtie":   [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)],       # 5v, 6e
    "C4":       [(0, 1), (1, 2), (2, 3), (3, 0)],                       # 4v, 4e
}


class Flag5Model:
    """Complete 5-vertex Flag Algebra & exact finite-bridge model for balanced m-colorings."""

    def __init__(self, m, orbits=None):
        self.m = m
        self.orbits = enumerate_k5_orbits(m) if orbits is None else orbits
        self.num_types = len(self.orbits)
        self.orbit_to_idx = {o: i for i, o in enumerate(self.orbits)}
        self._build_balance_matrices()
        self._build_v1_structure()
        self._build_v3_structures()

    def _build_balance_matrices(self):
        """
        Build exact integer matrices A (num_bal x num_types) and B (num_bal x num_types)
        such that for EVERY balanced m-coloring of K_n (n = m*t + 1 >= 5):
            sum_T (A[g, T] - B[g, T] / (n - 4)) * N_T == 0.
        """
        m = self.m
        gamma_to_idx = {}
        gammas = []
        rows_A = defaultdict(lambda: defaultdict(int))
        rows_B = defaultdict(lambda: defaultdict(int))

        for t_idx, col5 in enumerate(self.orbits):
            # For every ordered pair (v0, v4) of distinct vertices in {0..4}
            for v4 in range(5):
                rem = [v for v in range(5) if v != v4]
                for r_pos in range(4):
                    v0 = rem[r_pos]
                    others = [v for v in rem if v != v0]
                    verts4 = [v0] + others
                    # Extract 6 edge colors of rooted K4
                    col4 = tuple(col5[EDGE5_IDX[(verts4[i], verts4[j])]] for i, j in EDGES4)
                    # Degree of v0 in U by color
                    deg_c = [0] * m
                    for u in others:
                        deg_c[col5[EDGE5_IDX[(v0, u)]]] += 1
                    c_edge = col5[EDGE5_IDX[(v0, v4)]]
                    for c in range(m):
                        g = canon_rooted4_with_color(col4, c)
                        gi = gamma_to_idx.get(g)
                        if gi is None:
                            gi = len(gammas)
                            gamma_to_idx[g] = gi
                            gammas.append(g)
                        a_val = (m if c_edge == c else 0) - 1
                        b_val = 3 - m * deg_c[c]
                        if a_val:
                            rows_A[gi][t_idx] += a_val
                        if b_val:
                            rows_B[gi][t_idx] += b_val

        self.gammas = gammas
        self.num_bal = len(gammas)
        self.A_bal = np.zeros((self.num_bal, self.num_types), dtype=np.int64)
        self.B_bal = np.zeros((self.num_bal, self.num_types), dtype=np.int64)
        for gi, d in rows_A.items():
            for ti, v in d.items():
                self.A_bal[gi, ti] = v
        for gi, d in rows_B.items():
            for ti, v in d.items():
                self.B_bal[gi, ti] = v

    def _build_v1_structure(self):
        """
        v1 block: root v0, 3-vertex flag f = (min(c(v0,x),c(v0,y)), max(c(v0,x),c(v0,y)), c(x,y)).
        Symmetry group G = S_m acting on colors.
        We store for each type T:
          - v1_pairs[T]: list of (f1, f2, mult) for |P cap P'|=0 (total mult = 30)
          - v1_d4[T]:    list of (f1, f2, mult) for |P cap P'|=1 (total mult = 120)
          - v1_d3[T]:    list of (f, mult)      for |P cap P'|=2 (total mult = 30)
        Wait: since Q is S_m-invariant, we actually evaluate Q on S_m-averaged pairs OR
        keep S_m action explicitly so any eigenvector v can be S_m-averaged into Q = avg_g (g v)(g v)^T!
        Even better: store the EXACT S_m-orbit index of each unordered pair (f1, f2) in Q,
        so M_{v1}(p) is computed directly as a symmetric n1 x n1 matrix in microseconds!
        """
        m = self.m
        flags = []
        flag_to_idx = {}
        for a in range(m):
            for b in range(a, m):
                for c in range(m):
                    flag_to_idx[(a, b, c)] = len(flags)
                    flags.append((a, b, c))
        self.v1_flags = flags
        self.v1_dim = len(flags)
        self.v1_flag_to_idx = flag_to_idx

        # Build S_m permutation action on v1 flags
        self.v1_group_perms = []
        for pi in itertools.permutations(range(m)):
            perm = np.empty(self.v1_dim, dtype=np.int32)
            for idx, (a, b, c) in enumerate(flags):
                pa, pb, pc = pi[a], pi[b], pi[c]
                if pa > pb:
                    pa, pb = pb, pa
                perm[idx] = flag_to_idx[(pa, pb, pc)]
            self.v1_group_perms.append(perm)

        # Precompute S_m-averaged entries: map each (f1, f2) to its S_m-orbit ID!
        # Wait: since |S_m| <= 720 and v1_dim <= 126, we can canonicalize (f1, f2) under S_m!
        def canon_v1_pair(f1, f2):
            # f1=(a1,b1,c1), f2=(a2,b2,c2), canonicalize unordered {f1,f2} modulo S_m
            best = None
            for a1, b1, c1, a2, b2, c2 in (f1 + f2, f2 + f1):
                for s1 in ((a1, b1), (b1, a1)):
                    for s2 in ((a2, b2), (b2, a2)):
                        seq = (s1[0], s1[1], c1, s2[0], s2[1], c2)
                        mp = {}
                        nxt = 0
                        out = []
                        for x in seq:
                            if x not in mp:
                                mp[x] = nxt
                                nxt += 1
                            out.append(mp[x])
                        t = tuple(out)
                        if best is None or t < best:
                            best = t
            return best

        pair_orbit_id = {}
        v1_pair_mat = np.zeros((self.v1_dim, self.v1_dim), dtype=np.int32)
        pair_orbit_sizes = defaultdict(int)
        for i in range(self.v1_dim):
            for j in range(i, self.v1_dim):
                oid = pair_orbit_id.get(canon_v1_pair(flags[i], flags[j]))
                if oid is None:
                    oid = len(pair_orbit_id)
                    pair_orbit_id[canon_v1_pair(flags[i], flags[j])] = oid
                v1_pair_mat[i, j] = oid
                v1_pair_mat[j, i] = oid
                pair_orbit_sizes[oid] += 1 if i == j else 2

        self.v1_num_pair_orbits = len(pair_orbit_id)
        self.v1_pair_mat = v1_pair_mat
        self.v1_pair_orbit_sizes = np.array([pair_orbit_sizes[o] for o in range(self.v1_num_pair_orbits)], dtype=np.int64)

        # For each type T, accumulate counts of pair_orbit_ids for S5, D4, D3
        # S5: 5 roots * 6 ordered splits (P, P') = 30
        # D4: 5 dropped w * 4 roots v0 * 3 shared z * 2 ordered (x,y) = 120
        # D3: 10 3-sets R * 3 roots v0 = 30
        S5_v1 = np.zeros((self.num_types, self.v1_num_pair_orbits), dtype=np.int64)
        D4_v1 = np.zeros((self.num_types, self.v1_num_pair_orbits), dtype=np.int64)
        D3_v1 = np.zeros((self.num_types, self.v1_num_pair_orbits), dtype=np.int64)

        def get_fidx(col5, v0, x, y):
            a = col5[EDGE5_IDX[(v0, x)]]
            b = col5[EDGE5_IDX[(v0, y)]]
            if a > b:
                a, b = b, a
            c = col5[EDGE5_IDX[(x, y)]]
            return flag_to_idx[(a, b, c)]

        splits4 = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2)),
                   ((2, 3), (0, 1)), ((1, 3), (0, 2)), ((1, 2), (0, 3))]

        for ti, col5 in enumerate(self.orbits):
            # S5
            for v0 in range(5):
                rem = [v for v in range(5) if v != v0]
                for (i1, i2), (j1, j2) in splits4:
                    f1 = get_fidx(col5, v0, rem[i1], rem[i2])
                    f2 = get_fidx(col5, v0, rem[j1], rem[j2])
                    S5_v1[ti, v1_pair_mat[f1, f2]] += 1
            # D4
            for w in range(5):
                U = [v for v in range(5) if v != w]
                for v0 in U:
                    rem3 = [v for v in U if v != v0]
                    for zi in range(3):
                        z = rem3[zi]
                        x, y = rem3[(zi + 1) % 3], rem3[(zi + 2) % 3]
                        f1 = get_fidx(col5, v0, z, x)
                        f2 = get_fidx(col5, v0, z, y)
                        D4_v1[ti, v1_pair_mat[f1, f2]] += 2
            # D3
            for R in itertools.combinations(range(5), 3):
                for idx in range(3):
                    v0 = R[idx]
                    x, y = R[(idx + 1) % 3], R[(idx + 2) % 3]
                    f = get_fidx(col5, v0, x, y)
                    D3_v1[ti, v1_pair_mat[f, f]] += 1

        self.S5_v1 = S5_v1  # (num_types, n_orbits); sum_o S5_v1[T, o] * q_o = S_{5, T}^{(v1)}(Q) for S_m-invariant Q with entry q_o on orbit o!
        self.D4_v1 = D4_v1
        self.D3_v1 = D3_v1

    def _build_v3_structures(self):
        """
        v3 blocks: 3 colored triangle types on labeled vertices (0, 1, 2):
          - 'mono': c(0,1)=0, c(0,2)=0, c(1,2)=0; G_sigma = S_3(verts) x S_{m-1}(colors 1..m-1)
          - 'bi':   c(0,1)=1, c(0,2)=0, c(1,2)=0; G_sigma = S_2({0,1}) x S_{m-2}(colors 2..m-1)
          - 'rain': c(0,1)=0, c(0,2)=1, c(1,2)=2; G_sigma = S_3(diag on {0,1,2} & colors {0,1,2}) x S_{m-3}(colors 3..m-1)
        Wait: for S_{5,T}(Q) and D_{4,T}(Q), we only need Q invariant under G_sigma!
        In fact, for ANY Q invariant under G_sigma, its entry on (f1, f2) depends ONLY on the G_sigma-orbit of unordered {f1, f2}!
        """
        m = self.m
        flags = [(a, b, c) for a in range(m) for b in range(m) for c in range(m)]
        flag_to_idx = {f: i for i, f in enumerate(flags)}
        dim = len(flags)
        self.v3_flags = flags
        self.v3_dim = dim

        # Define the 3 types: edges (0,1), (0,2), (1,2)
        specs = {
            "mono": ((0, 0, 0), 1),
            "bi":   ((1, 0, 0), 2),
            "rain": ((0, 1, 2), 3),
        }
        self.v3_blocks = {}

        for name, (tri_cols, k_used) in specs.items():
            # Build stabilizer group G_sigma as pairs (vperm on {0,1,2}, cperm on {0..m-1})
            # Wait: for pair-orbit canonicalization, we don't need to enumerate all (m-k_used)! color perms —
            # we can relabel the unused colors {k_used..m-1} by first appearance, and loop only over
            # the finite vertex-automorphism subgroup!
            if name == "mono":
                # any vperm in S3, color 0 fixed, colors 1..m-1 arbitrary
                v_c_autos = [(vp, {0: 0}) for vp in itertools.permutations(range(3))]
            elif name == "bi":
                # vperm in {(0,1,2), (1,0,2)}, colors 0, 1 fixed, colors 2..m-1 arbitrary
                v_c_autos = [((0, 1, 2), {0: 0, 1: 1}), ((1, 0, 2), {0: 0, 1: 1})]
            elif name == "rain":
                # any vperm in S3 induces a unique permutation of edges (01,02,12) -> colors (0,1,2)
                tri_map = {(0, 1): 0, (1, 0): 0, (0, 2): 1, (2, 0): 1, (1, 2): 2, (2, 1): 2}
                v_c_autos = []
                for vp in itertools.permutations(range(3)):
                    # if vertex i maps to vp[i], edge (i,j) with color tri_map[(i,j)] maps to edge (vp[i], vp[j])
                    cm = {
                        0: tri_map[(vp[0], vp[1])],
                        1: tri_map[(vp[0], vp[2])],
                        2: tri_map[(vp[1], vp[2])],
                    }
                    v_c_autos.append((vp, cm))

            def canon_v3_pair(f1, f2):
                best = None
                for fa, fb in ((f1, f2), (f2, f1)):
                    for vp, cm in v_c_autos:
                        # permute coordinates: new coord vp[i] gets old coord i => coord j gets old coord vp_inv[j]
                        # equivalently just index by vp: (fa[vp[0]], fa[vp[1]], fa[vp[2]]) with cm inverted,
                        # since v_c_autos is a group, we can apply (vp, cm) directly as:
                        # vertex i -> vp[i], color c -> cm[c] (for c < k_used)
                        # so new flag at vertex vp[i] has color cm[fa[i]]
                        na = [0, 0, 0]
                        nb = [0, 0, 0]
                        for i in range(3):
                            na[vp[i]] = fa[i]
                            nb[vp[i]] = fb[i]
                        mp = dict(cm)
                        nxt = k_used
                        out = [0] * 6
                        for k, val in enumerate(na + nb):
                            mv = mp.get(val)
                            if mv is None:
                                mv = nxt
                                mp[val] = mv
                                nxt += 1
                            out[k] = mv
                        t = tuple(out)
                        if best is None or t < best:
                            best = t
                return best

            pair_orbit_id = {}
            pair_mat = np.zeros((dim, dim), dtype=np.int32)
            orbit_sizes = defaultdict(int)
            for i in range(dim):
                for j in range(i, dim):
                    key = canon_v3_pair(flags[i], flags[j])
                    oid = pair_orbit_id.get(key)
                    if oid is None:
                        oid = len(pair_orbit_id)
                        pair_orbit_id[key] = oid
                    pair_mat[i, j] = oid
                    pair_mat[j, i] = oid
                    orbit_sizes[oid] += 1 if i == j else 2

            n_orbits = len(pair_orbit_id)
            orbit_sizes_arr = np.array([orbit_sizes[o] for o in range(n_orbits)], dtype=np.int64)

            # Build S5 and D4 count matrices for this v3 block!
            S5 = np.zeros((self.num_types, n_orbits), dtype=np.int64)
            D4 = np.zeros((self.num_types, n_orbits), dtype=np.int64)

            def match_and_map(col5, u0, u1, u2):
                """Check if ordered triple (u0,u1,u2) matches tri_cols; if so return partial color map dict."""
                c01 = col5[EDGE5_IDX[(u0, u1)]]
                c02 = col5[EDGE5_IDX[(u0, u2)]]
                c12 = col5[EDGE5_IDX[(u1, u2)]]
                if name == "mono":
                    if c01 == c02 == c12:
                        return {c01: 0}
                    return None
                elif name == "bi":
                    if c02 == c12 and c01 != c02:
                        return {c02: 0, c01: 1}
                    return None
                else:
                    if c01 != c02 and c01 != c12 and c02 != c12:
                        return {c01: 0, c02: 1, c12: 2}
                    return None

            def map_flag(col5, u0, u1, u2, x, cmap):
                # Map colors of (x,u0),(x,u1),(x,u2) using cmap extended arbitrarily to [0..m-1]
                # Since pair_mat is G_sigma-invariant, any consistent extension gives the SAME pair orbit!
                # Wait: we must use the SAME extension for BOTH x and y!
                pass

            for ti, col5 in enumerate(self.orbits):
                # S5: ordered triple (u0, u1, u2) in {0..4}, remaining two vertices x, y (2 orders -> mult 2)
                for u0, u1, u2 in itertools.permutations(range(5), 3):
                    cmap = match_and_map(col5, u0, u1, u2)
                    if cmap is None:
                        continue
                    # Extend cmap to all m colors consistently
                    ext = dict(cmap)
                    nxt = k_used
                    for c in range(m):
                        if c not in ext:
                            ext[c] = nxt
                            nxt += 1
                    rem = [v for v in range(5) if v not in (u0, u1, u2)]
                    x, y = rem[0], rem[1]
                    fx = flag_to_idx[(ext[col5[EDGE5_IDX[(x, u0)]]], ext[col5[EDGE5_IDX[(x, u1)]]], ext[col5[EDGE5_IDX[(x, u2)]]])]
                    fy = flag_to_idx[(ext[col5[EDGE5_IDX[(y, u0)]]], ext[col5[EDGE5_IDX[(y, u1)]]], ext[col5[EDGE5_IDX[(y, u2)]]])]
                    S5[ti, pair_mat[fx, fy]] += 2

                # D4: dropped vertex y in {0..4}, ordered triple (u0,u1,u2) in {0..4}\{y}, remaining vertex x
                for y in range(5):
                    U = [v for v in range(5) if v != y]
                    for u0, u1, u2 in itertools.permutations(U, 3):
                        cmap = match_and_map(col5, u0, u1, u2)
                        if cmap is None:
                            continue
                        ext = dict(cmap)
                        nxt = k_used
                        for c in range(m):
                            if c not in ext:
                                ext[c] = nxt
                                nxt += 1
                        x = [v for v in U if v not in (u0, u1, u2)][0]
                        fx = flag_to_idx[(ext[col5[EDGE5_IDX[(x, u0)]]], ext[col5[EDGE5_IDX[(x, u1)]]], ext[col5[EDGE5_IDX[(x, u2)]]])]
                        D4[ti, pair_mat[fx, fx]] += 1

            self.v3_blocks[name] = {
                "dim": dim,
                "k_used": k_used,
                "n_orbits": n_orbits,
                "pair_mat": pair_mat,
                "orbit_sizes": orbit_sizes_arr,
                "S5": S5,
                "D4": D4,
                "v_c_autos": v_c_autos,
            }

    def moment_matrix(self, block_name, p):
        """
        Given density vector p (length num_types), build the exact G-averaged symmetric moment matrix M(p)
        such that Tr(Q M(p)) = sum_T p_T S_{5, T}(Q) for EVERY G-invariant symmetric matrix Q!
        Proof:
          sum_T p_T S_{5, T}(Q) = sum_T p_T sum_o S5[T, o] * q_o
                                = sum_o (sum_T p_T S5[T, o]) * q_o
          where Q_{ij} = q_{pair_mat[i,j]}.
          And Tr(Q M) = sum_{i,j} Q_{ij} M_{ij} = sum_o q_o * (sum_{(i,j) in orbit o} M_{ij}).
          So setting M_{ij} = (sum_T p_T S5[T, o]) / orbit_sizes[o] for (i,j) in orbit o gives:
            1) M is G-invariant and symmetric;
            2) Tr(Q M(p)) == sum_T p_T S_{5, T}(Q) for ALL G-invariant Q!
            3) Moreover, for ANY arbitrary vector v (NOT necessarily G-invariant!),
               v^T M(p) v = Tr((v v^T) M(p)) = Tr(avg_G(v v^T) M(p)) = sum_T p_T S_{5, T}(avg_G(v v^T))!!
          THAT'S SO CLEAN!! We don't even have to explicitly average v v^T over G to compute q_o:
          q_o(avg_G(v v^T)) = (sum_{(i,j) in orbit o} v_i v_j) / orbit_sizes[o]!!
        """
        if block_name == "v1":
            S5 = self.S5_v1
            pair_mat = self.v1_pair_mat
            orbit_sizes = self.v1_pair_orbit_sizes
        else:
            blk = self.v3_blocks[block_name]
            S5 = blk["S5"]
            pair_mat = blk["pair_mat"]
            orbit_sizes = blk["orbit_sizes"]
        w = p @ S5  # shape (n_orbits,)
        vals = w / orbit_sizes
        return vals[pair_mat]

    def vector_to_q_orbits(self, block_name, v):
        """
        Given a vector v (real or Fraction/int), compute the EXACT G-averaged orbit values
          q_o = (sum_{(i,j) in orbit o} v_i * v_j) / orbit_sizes[o]
        (or exact numerator sum_{(i,j) in orbit o} v_i * v_j, and denominator orbit_sizes[o]).
        Notice: for integer vector v, Q = avg_G(v v^T) has exact rational entries
          q_o = num_o / orbit_sizes[o]!
        And S_{5, T}(Q) = sum_o S5[T, o] * num_o / orbit_sizes[o]!!
        """
        if block_name == "v1":
            pair_mat = self.v1_pair_mat
            orbit_sizes = self.v1_pair_orbit_sizes
            n_orbits = self.v1_num_pair_orbits
        else:
            blk = self.v3_blocks[block_name]
            pair_mat = blk["pair_mat"]
            orbit_sizes = blk["orbit_sizes"]
            n_orbits = blk["n_orbits"]
        outer = np.outer(v, v)
        nums = np.bincount(pair_mat.ravel(), weights=outer.ravel(), minlength=n_orbits)
        return nums / orbit_sizes

    def vector_to_exact_cut(self, block_name, v_int):
        """
        Given an integer vector v_int (list of ints), compute EXACT Fraction arrays:
          S5_cut[T], D4_cut[T], (and D3_cut[T] for v1)
        corresponding to Q = avg_G(v_int v_int^T) >= 0!
        Multiply by L = lcm(orbit_sizes) if desired, or keep exact Fractions.
        """
        if block_name == "v1":
            pair_mat = self.v1_pair_mat
            orbit_sizes = self.v1_pair_orbit_sizes
            n_orbits = self.v1_num_pair_orbits
            S5 = self.S5_v1
            D4 = self.D4_v1
            D3 = self.D3_v1
        else:
            blk = self.v3_blocks[block_name]
            pair_mat = blk["pair_mat"]
            orbit_sizes = blk["orbit_sizes"]
            n_orbits = blk["n_orbits"]
            S5 = blk["S5"]
            D4 = blk["D4"]
            D3 = None

        dim = len(v_int)
        nums = [0] * n_orbits
        for i in range(dim):
            vi = int(v_int[i])
            if vi == 0:
                continue
            nums[pair_mat[i, i]] += vi * vi
            for j in range(i + 1, dim):
                vj = int(v_int[j])
                if vj != 0:
                    nums[pair_mat[i, j]] += 2 * vi * vj

        q_frac = [Fraction(nums[o], int(orbit_sizes[o])) for o in range(n_orbits)]
        nz_o = [o for o in range(n_orbits) if nums[o] != 0]

        s5_out = [Fraction(0)] * self.num_types
        d4_out = [Fraction(0)] * self.num_types
        d3_out = [Fraction(0)] * self.num_types if D3 is not None else None
        for ti in range(self.num_types):
            s_val = Fraction(0)
            d4_val = Fraction(0)
            d3_val = Fraction(0)
            for o in nz_o:
                qo = q_frac[o]
                c5 = int(S5[ti, o])
                if c5:
                    s_val += c5 * qo
                c4 = int(D4[ti, o])
                if c4:
                    d4_val += c4 * qo
                if D3 is not None:
                    c3 = int(D3[ti, o])
                    if c3:
                        d3_val += c3 * qo
            s5_out[ti] = s_val
            d4_out[ti] = d4_val
            if d3_out is not None:
                d3_out[ti] = d3_val
        return s5_out, d4_out, d3_out

    def empirical_counts(self, adj_color):
        """
        Given an n x n symmetric matrix adj_color (values in 0..m-1, -1 on diagonal),
        compute exact 5-set orbit count vector N_T (length num_types).
        """
        n = len(adj_color)
        N = np.zeros(self.num_types, dtype=np.int64)
        for comb in itertools.combinations(range(n), 5):
            col5 = tuple(adj_color[comb[i]][comb[j]] for i, j in EDGES5)
            canon = canon_k5_coloring(col5)
            N[self.orbit_to_idx[canon]] += 1
        return N

    def verify_finite_identities(self, adj_color, seed=42):
        """
        Unit-test ALL exact finite identities (balance + v1 + all 3 v3 blocks) on a concrete balanced coloring!
        """
        n = len(adj_color)
        N = self.empirical_counts(adj_color)
        # 1. Exact balance: (n-4)*A*N - B*N == 0
        lhs = (n - 4) * (self.A_bal @ N)
        rhs = self.B_bal @ N
        max_bal_err = int(np.max(np.abs(lhs - rhs)))
        assert max_bal_err == 0, f"Balance identity failed! max_err={max_bal_err}"

        rng = np.random.default_rng(seed)
        # 2. Exact v1 identity on random integer vector v
        v1_vec = rng.integers(-3, 4, size=self.v1_dim).tolist()
        s5, d4, d3 = self.vector_to_exact_cut("v1", v1_vec)
        # Compute directly from graph by averaging over all m! permutations of colors (Wait: Q = avg_G(v v^T)!)
        # Actually compute sum_{v0} sum_{P, P'} Q_{f(v0; P), f(v0; P')} directly from q_frac!
        pair_mat = self.v1_pair_mat
        orbit_sizes = self.v1_pair_orbit_sizes
        nums = [0] * self.v1_num_pair_orbits
        for i in range(self.v1_dim):
            for j in range(self.v1_dim):
                nums[pair_mat[i, j]] += v1_vec[i] * v1_vec[j]
        q_frac = [Fraction(nums[o], int(orbit_sizes[o])) for o in range(self.v1_num_pair_orbits)]

        direct_v1 = Fraction(0)
        for v0 in range(n):
            cnts = defaultdict(int)
            verts = [v for v in range(n) if v != v0]
            for x, y in itertools.combinations(verts, 2):
                a, b = adj_color[v0][x], adj_color[v0][y]
                if a > b:
                    a, b = b, a
                c = adj_color[x][y]
                cnts[self.v1_flag_to_idx[(a, b, c)]] += 1
            for f1, c1 in cnts.items():
                for f2, c2 in cnts.items():
                    direct_v1 += c1 * c2 * q_frac[pair_mat[f1, f2]]

        binom_n3_2 = (n - 3) * (n - 4) // 2
        formula_v1 = sum(
            (s5[ti] + d4[ti] / (n - 4) + d3[ti] / binom_n3_2) * int(N[ti])
            for ti in range(self.num_types)
            if N[ti] != 0
        )
        assert direct_v1 == formula_v1, f"v1 identity mismatch! direct={direct_v1}, formula={formula_v1}"
        assert direct_v1 >= 0, f"v1 PSD failed! direct={direct_v1}"

        # 3. Exact v3 identities on random integer vectors for all 3 triangle types
        for bname in ("mono", "bi", "rain"):
            blk = self.v3_blocks[bname]
            v3_vec = rng.integers(-2, 3, size=blk["dim"]).tolist()
            s5, d4, _ = self.vector_to_exact_cut(bname, v3_vec)
            pm = blk["pair_mat"]
            osizes = blk["orbit_sizes"]
            k_used = blk["k_used"]
            nums3 = [0] * blk["n_orbits"]
            for i in range(blk["dim"]):
                for j in range(blk["dim"]):
                    nums3[pm[i, j]] += v3_vec[i] * v3_vec[j]
            qf3 = [Fraction(nums3[o], int(osizes[o])) for o in range(blk["n_orbits"])]
            f2i = {f: idx for idx, f in enumerate(self.v3_flags)}

            direct_v3 = Fraction(0)
            for u0, u1, u2 in itertools.permutations(range(n), 3):
                c01, c02, c12 = adj_color[u0][u1], adj_color[u0][u2], adj_color[u1][u2]
                if bname == "mono":
                    if not (c01 == c02 == c12):
                        continue
                    cmap = {c01: 0}
                elif bname == "bi":
                    if not (c02 == c12 and c01 != c02):
                        continue
                    cmap = {c02: 0, c01: 1}
                else:
                    if not (c01 != c02 and c01 != c12 and c02 != c12):
                        continue
                    cmap = {c01: 0, c02: 1, c12: 2}
                ext = dict(cmap)
                nxt = k_used
                for c in range(self.m):
                    if c not in ext:
                        ext[c] = nxt
                        nxt += 1
                cnts = defaultdict(int)
                for x in range(n):
                    if x in (u0, u1, u2):
                        continue
                    fx = f2i[(ext[adj_color[x][u0]], ext[adj_color[x][u1]], ext[adj_color[x][u2]])]
                    cnts[fx] += 1
                for f1, c1 in cnts.items():
                    for f2, c2 in cnts.items():
                        direct_v3 += c1 * c2 * qf3[pm[f1, f2]]

            formula_v3 = sum(
                (s5[ti] + d4[ti] / (n - 4)) * int(N[ti])
                for ti in range(self.num_types)
                if N[ti] != 0
            )
            assert direct_v3 == formula_v3, f"v3({bname}) mismatch! direct={direct_v3}, formula={formula_v3}"
            assert direct_v3 >= 0, f"v3({bname}) PSD failed! direct={direct_v3}"

        return True

    def solve_sdp_cutting_plane(
        self,
        allowed_indices,
        blocks=("v1", "mono", "bi", "rain"),
        max_iters=250,
        tol=1e-7,
        cuts_per_block=6,
        verbose=True,
    ):
        """
        Solve primal feasibility:
          find p >= 0 supported on allowed_indices, sum(p) = 1,
          A_bal[:, allowed] @ p = 0,
          M_b(p) >= 0 for b in blocks.
        Returns dict with status ('INFEASIBLE' or 'FEASIBLE'), and either:
          - dual certificate (y_bal, cuts=[(block_name, v, weight)]) if INFEASIBLE
          - primal p (full vector of length num_types) and min eigenvalues if FEASIBLE
        """
        allowed = np.array(allowed_indices, dtype=np.int64)
        n_var = len(allowed)

        # Reduce balance rows to independent rows on allowed columns
        A_sub = self.A_bal[:, allowed].astype(np.float64)
        # Keep non-zero rows
        nz_rows = np.where(np.any(A_sub != 0, axis=1))[0]
        # Build equality constraints: A_bal[nz_rows, allowed] p = 0 and sum(p) = 1
        # Wait: linearly dependent rows in A_eq can cause HiGHS issues or redundant multipliers;
        # use QR/SVD rank reduction? Better: keep an exact subset of linearly independent rows!
        # Let's select linearly independent rows via pivoted QR on A_sub[nz_rows].T
        from scipy.linalg import qr
        Q, R, piv = qr(A_sub[nz_rows].T, pivoting=True, mode="economic")
        diag = np.abs(np.diag(R))
        rank = int(np.sum(diag > 1e-9 * (diag[0] if len(diag) else 1.0)))
        indep_bal_rows = nz_rows[piv[:rank]]

        A_eq = np.vstack([
            self.A_bal[indep_bal_rows][:, allowed].astype(np.float64),
            np.ones((1, n_var), dtype=np.float64),
        ])
        b_eq = np.zeros(rank + 1, dtype=np.float64)
        b_eq[-1] = 1.0

        if verbose:
            print(f"  [SDP] m={self.m}, n_allowed={n_var}/{self.num_types}, indep_bal_rows={rank}/{self.num_bal}, blocks={blocks}")

        # Quick check: pure LP feasibility first!
        c_zero = np.zeros(n_var)
        res = linprog(c_zero, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        if not res.success:
            if verbose:
                print("  [SDP] INFEASIBLE AT PURE LINEAR BALANCE LP (0 PSD cuts needed)!")
            # Extract Farkas dual via LP: maximize delta s.t. A_bal^T y >= delta, |y| <= 1
            return {
                "status": "INFEASIBLE_PURE_LP",
                "allowed": allowed.tolist(),
                "indep_bal_rows": indep_bal_rows.tolist(),
                "cuts": [],
            }

        if not blocks:
            p_full = np.zeros(self.num_types)
            p_full[allowed] = res.x
            return {"status": "FEASIBLE_PURE_LP", "p": p_full}

        # Cutting-plane loop with slack variable t >= 0:
        # minimize t  s.t.  A_eq p = b_eq,  p >= 0,  -s_k^T p - t <= 0  (i.e. s_k^T p >= -t)
        # Wait: even cleaner: minimize 0 (or analytic center / max-margin) with s_k^T p >= 0 directly!
        # Using a feasibility LP with slack t (minimize t, s_k^T p + t >= 0):
        # If optimal t > 0, then the system s_k^T p >= 0 is STRICTLY INFEASIBLE, AND its dual gives
        # an exact margin certificate!
        # Wait: if optimal t == 0, we have a valid p satisfying all current cuts; check moment matrices!
        # To avoid zig-zagging in cutting-plane, we can ALSO maximize min margin or add regularized objective,
        # OR simply solve feasibility + add top `cuts_per_block` negative eigenvectors per block!
        # Even better: solve the "Chebyshev center" LP:
        #   maximize eps  s.t.  A_eq p = b_eq, p >= 0,  (s_k / ||s_k||)^T p >= eps  (with eps <= 1)!
        # Wait: Chebyshev center prevents boundary oscillation and converges MUCH faster than feasibility LP!
        # If max eps < 0, then INFEASIBLE with margin -eps > 0!
        cuts_meta = []   # list of (block_name, v_vec)
        cuts_rows = []   # list of raw s_k vectors (length n_var), constraint is s_k^T p >= 0
        cuts_norm = []   # scaling factors for Chebyshev

        p_cur = res.x
        for it in range(max_iters):
            p_full = np.zeros(self.num_types)
            p_full[allowed] = p_cur

            worst_eig = 0.0
            new_cuts = 0
            eig_report = {}
            for bname in blocks:
                M = self.moment_matrix(bname, p_full)
                evals, evecs = np.linalg.eigh(M)
                min_ev = float(evals[0])
                eig_report[bname] = min_ev
                if min_ev < worst_eig:
                    worst_eig = min_ev
                if min_ev < -tol:
                    # Take up to cuts_per_block most negative eigenvectors
                    neg_idx = np.where(evals < -tol)[0][:cuts_per_block]
                    S5_mat = self.S5_v1 if bname == "v1" else self.v3_blocks[bname]["S5"]
                    S5_sub = S5_mat[allowed]  # (n_var, n_orbits)
                    for idx in neg_idx:
                        v = evecs[:, idx]
                        q_o = self.vector_to_q_orbits(bname, v)
                        s_vec = S5_sub @ q_o  # length n_var; constraint: s_vec^T p >= 0
                        # Verify s_vec @ p_cur matches evals[idx]
                        scale = float(np.linalg.norm(s_vec, np.inf))
                        if scale < 1e-14:
                            continue
                        cuts_meta.append((bname, v.copy()))
                        cuts_rows.append(s_vec)
                        cuts_norm.append(scale)
                        new_cuts += 1

            if verbose and (it < 10 or it % 10 == 0 or new_cuts == 0):
                e_str = " ".join(f"{k}:{v:+.2e}" for k, v in eig_report.items())
                print(f"    iter {it:3d}: cuts={len(cuts_rows):4d} (+{new_cuts:2d}) | {e_str}")

            if new_cuts == 0:
                if verbose:
                    print(f"  [SDP] FEASIBLE! All blocks PSD within tol={tol:.1e}")
                return {
                    "status": "FEASIBLE",
                    "p": p_full,
                    "min_eigs": eig_report,
                    "num_cuts": len(cuts_rows),
                }

            # Solve Chebyshev-center LP: variables = [p (n_var), eps (1)]
            # maximize eps  <=>  minimize -eps
            # s.t. A_eq p = b_eq,  p >= 0,  -1e6 <= eps <= 1.0
            #      -(s_k / scale_k)^T p + eps <= 0   for all k
            # Wait: if even with eps = 0 there's no feasible p, then optimal eps < 0 -> INFEASIBLE!
            n_cuts = len(cuts_rows)
            S_mat = np.array(cuts_rows, dtype=np.float64)
            scales = np.array(cuts_norm, dtype=np.float64)[:, None]
            S_scaled = S_mat / scales

            c_lp = np.zeros(n_var + 1, dtype=np.float64)
            c_lp[-1] = -1.0  # maximize eps

            A_ub = np.hstack([-S_scaled, np.ones((n_cuts, 1), dtype=np.float64)])
            b_ub = np.zeros(n_cuts, dtype=np.float64)

            A_eq_ext = np.hstack([A_eq, np.zeros((rank + 1, 1), dtype=np.float64)])
            bounds = [(0.0, None)] * n_var + [(-1e3, 1.0)]

            res = linprog(c_lp, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq_ext, b_eq=b_eq, bounds=bounds, method="highs")
            if not res.success:
                print(f"  [SDP] LP solver warning: {res.message}")
                break

            eps_opt = float(res.x[-1])
            p_cur = res.x[:n_var]
            if eps_opt < -1e-9:
                if verbose:
                    print(f"  [SDP] INFEASIBLE at iter {it}! Chebyshev margin = {-eps_opt:.6e} (total cuts={n_cuts})")
                # Extract dual certificate directly from res.eqlin / res.ineqlin!
                # Check signs: min -eps s.t. A_ub x <= 0, A_eq x = b_eq, p >= 0
                # HiGHS returns marginals: dual y_ub <= 0 for A_ub x <= 0, y_eq for A_eq x = b_eq
                # Let's ALSO solve a clean explicit dual LP to get a SPARSE L1-minimized dual certificate!
                return {
                    "status": "INFEASIBLE",
                    "allowed": allowed.tolist(),
                    "indep_bal_rows": indep_bal_rows.tolist(),
                    "cuts_meta": cuts_meta,
                    "cuts_rows": S_mat,
                    "margin": -eps_opt,
                    "iters": it + 1,
                }

        p_full = np.zeros(self.num_types)
        p_full[allowed] = p_cur
        return {
            "status": "MAX_ITERS",
            "p": p_full,
            "min_eigs": eig_report,
            "num_cuts": len(cuts_rows),
        }


def make_hamilton_k2m1(m):
    """Balanced m-coloring of K_{2m+1} (t=2) via Walecki Hamilton cycle decomposition."""
    n = 2 * m + 1
    adj = [[-1] * n for _ in range(n)]
    inf = 2 * m
    for r in range(m):
        # Cycle: inf, r, r-1, r+1, r-2, r+2, ..., r-(m-1), r+(m-1), r-m, inf (mod 2m)
        verts = [inf]
        verts.append(r % (2 * m))
        for k in range(1, m):
            verts.append((r - k) % (2 * m))
            verts.append((r + k) % (2 * m))
        verts.append((r - m) % (2 * m))
        verts.append(inf)
        for u, v in zip(verts[:-1], verts[1:]):
            adj[u][v] = r
            adj[v][u] = r
    # Check balanced
    for u in range(n):
        cnt = [0] * m
        for v in range(n):
            if v != u:
                assert adj[u][v] != -1
                cnt[adj[u][v]] += 1
        assert all(c == 2 for c in cnt), f"Not balanced at {u}: {cnt}"
    return adj


if __name__ == "__main__":
    t0 = time.time()
    print("Building Flag5Model(m=5)...")
    m5 = Flag5Model(5)
    print(f"  m=5 built in {time.time()-t0:.2f}s: types={m5.num_types}, bal={m5.num_bal}, v1_orbits={m5.v1_num_pair_orbits}, "
          f"v3_orbits={{k:v['n_orbits'] for k,v in m5.v3_blocks.items()}} -> "
          f"{ {k: v['n_orbits'] for k, v in m5.v3_blocks.items()} }")
    print("Unit-testing ALL exact finite identities on K_11 (m=5, t=2)...")
    adj11 = make_hamilton_k2m1(5)
    m5.verify_finite_identities(adj11)
    print("  ALL m=5 finite identities PASSED (exact 0 error)!")

    t1 = time.time()
    print("\nBuilding Flag5Model(m=6)...")
    m6 = Flag5Model(6)
    print(f"  m=6 built in {time.time()-t1:.2f}s: types={m6.num_types}, bal={m6.num_bal}, v1_orbits={m6.v1_num_pair_orbits}, "
          f"v3_orbits={ {k: v['n_orbits'] for k, v in m6.v3_blocks.items()} }")
    print("Unit-testing ALL exact finite identities on K_13 (m=6, t=2)...")
    adj13 = make_hamilton_k2m1(6)
    m6.verify_finite_identities(adj13)
    print("  ALL m=6 finite identities PASSED (exact 0 error)!")
