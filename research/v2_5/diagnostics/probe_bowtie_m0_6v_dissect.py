#!/usr/bin/env python3
"""Expedition 2: Dissecting the Flag5+PSD `Bowtie-free & M = 0` Feasible Point p*
& 6-Vertex Extendability + Rainbow-K4-Rooted 6-Vertex Obstruction Test.

Reuses Wedderburn-reduced CLARABEL setup from `bowtie_clarabel_sdp.py`.
Strictly inside scratch/, OMP_NUM_THREADS=1.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys
import time
import itertools
import collections
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

SCRATCH = r"C:\Users\exyno\.gemini\antigravity\brain\a42bbc6a-46a4-460d-ad8a-bdada2c1bc40\scratch"
REPO_RESEARCH = r"C:\Users\exyno\.gemini\antigravity\scratch\erdos-811\research"
sys.path.insert(0, REPO_RESEARCH)
sys.path.insert(0, SCRATCH)
import flag5_core as fc
import bowtie_clarabel_sdp as bcs


# ---------------------------------------------------------------------------
# Fast 6-vertex Bowtie-free & M=0 extendability checker
# ---------------------------------------------------------------------------

EDGES6 = list(itertools.combinations(range(6), 2))
EDGE6_IDX = {e: i for i, e in enumerate(EDGES6)}
# Precompute all bowtie subgraphs on 6 vertices:
# A bowtie has 5 vertices: center c, and two disjoint pairs (a1,a2), (b1,b2) sharing c.
# Edges: (c,a1),(c,a2),(a1,a2),(c,b1),(c,b2),(b1,b2).
BOWTIES6 = []
for c in range(6):
    others = [v for v in range(6) if v != c]
    for p1 in itertools.combinations(others, 2):
        rem = [v for v in others if v not in p1]
        for p2 in itertools.combinations(rem, 2):
            if p1 < p2:
                a1, a2 = p1
                b1, b2 = p2
                e_ids = [
                    EDGE6_IDX[tuple(sorted((c, a1)))],
                    EDGE6_IDX[tuple(sorted((c, a2)))],
                    EDGE6_IDX[tuple(sorted((a1, a2)))],
                    EDGE6_IDX[tuple(sorted((c, b1)))],
                    EDGE6_IDX[tuple(sorted((c, b2)))],
                    EDGE6_IDX[tuple(sorted((b1, b2)))],
                ]
                BOWTIES6.append(tuple(e_ids))
# Triangles on 6 vertices involving vertex 5
TRIS_WITH_5 = []
for a, b in itertools.combinations(range(5), 2):
    TRIS_WITH_5.append((
        EDGE6_IDX[(a, b)],
        EDGE6_IDX[(a, 5)],
        EDGE6_IDX[(b, 5)],
    ))

# Bowties on 6 vertices involving vertex 5
BOWTIES_WITH_5 = [bt for bt in BOWTIES6 if any(EDGES6[ei][1] == 5 for ei in bt)]
# Also bowties using BOTH vertex 4 and vertex 5 (for gluing 2 flags on root {0,1,2,3})
BOWTIES_WITH_45 = [bt for bt in BOWTIES6 if any(EDGES6[ei][1] == 4 or EDGES6[ei][0] == 4 for ei in bt)
                   and any(EDGES6[ei][1] == 5 for ei in bt)]

# Map from 5-vertex edge index (on 0..4) to 6-vertex edge index
E5_TO_E6 = [EDGE6_IDX[e] for e in fc.EDGES5]
# Edges from 5 to 0..4
E_NEW5 = [EDGE6_IDX[(i, 5)] for i in range(5)]

# Triangles on 0..4
TRIS5 = list(itertools.combinations(range(5), 3))
TRI5_EDGES = [(fc.EDGE5_IDX[(a, b)], fc.EDGE5_IDX[(b, c)], fc.EDGE5_IDX[(a, c)]) for a, b, c in TRIS5]


def count_6v_extensions(col5: tuple[int, ...], m: int = 6, stop_at_one: bool = False) -> int:
    """Count colorings of edges (0,5),(1,5),(2,5),(3,5),(4,5) in 0..m-1
    such that the resulting K_6 is M=0 (no monochromatic triangle) AND Bowtie-free.
    Note: col5 is already assumed M=0 and Bowtie-free on {0..4}.
    """
    # Build col6 adjacency matrix for quick lookup
    cmat = [[0] * 5 for _ in range(5)]
    for ei, (u, v) in enumerate(fc.EDGES5):
        cmat[u][v] = cmat[v][u] = col5[ei]

    # Forbidden colors for (i,5) due to mono triangles? Only depends on pairs (i,j).
    # Precompute forbidden pairs: for each (i, j) with i < j, c(i,5) = c(j,5) = c(i,j) is forbidden!
    # Also precompute bowties involving 5 in terms of (new_edges used, old_edge_colors_bitmask).
    # Actually classify each bowtie involving 5 by how many new edges it uses (2 or 4):
    # - 2 new edges: center is u in 0..4, 5 is a leaf of triangle (u, v, 5).
    #   Wait: the other triangle (u, a, b) is ENTIRELY in {0..4}! If it's NOT rainbow, this bowtie can NEVER be rainbow!
    #   If (u, a, b) IS rainbow with mask old_mask, then we just need c(v,5) != c(u,5) and both outside (old_mask | (1<<c(u,v))).
    # - 4 new edges: center is 5! Both triangles use 5: (5, a1, a2) and (5, b1, b2).
    #   Then we need c(a1,a2) != c(b1,b2), and the 4 new edges distinct and outside {c(a1,a2), c(b1,b2)}.
    bt_leaf = []  # (i, j, forbidden_mask) where (i,5) and (j,5) together with c(i,j) must NOT complete rainbow bowtie
    bt_ctr = []   # (a1, a2, b1, b2, forbidden_mask) where 5 is center
    for c in range(5):
        others = [v for v in range(5) if v != c]
        for a1, a2 in itertools.combinations(others, 2):
            c1, c2, c3 = cmat[c][a1], cmat[c][a2], cmat[a1][a2]
            if c1 != c2 and c2 != c3 and c1 != c3:
                mask3 = (1 << c1) | (1 << c2) | (1 << c3)
                rem = [v for v in others if v not in (a1, a2)]
                for v in rem:
                    cv = cmat[c][v]
                    if not ((mask3 >> cv) & 1):
                        # triangle (c, v, 5) completes rainbow bowtie iff c(c,5), c(v,5) distinct and outside mask4
                        bt_leaf.append((c, v, mask3 | (1 << cv)))
    # center = 5
    for a1, a2 in itertools.combinations(range(5), 2):
        rem = [v for v in range(5) if v not in (a1, a2)]
        for b1, b2 in itertools.combinations(rem, 2):
            if (a1, a2) < (b1, b2):
                ca, cb = cmat[a1][a2], cmat[b1][b2]
                if ca != cb:
                    bt_ctr.append((a1, a2, b1, b2, (1 << ca) | (1 << cb)))

    # Group constraints by max vertex index for pruning
    leaf_by_max = [[] for _ in range(5)]
    for i, j, msk in bt_leaf:
        a, b = (i, j) if i < j else (j, i)
        leaf_by_max[b].append((a, msk))
    ctr_by_max = [[] for _ in range(5)]
    for a1, a2, b1, b2, msk in bt_ctr:
        mx = max(a1, a2, b1, b2)
        ctr_by_max[mx].append((a1, a2, b1, b2, msk))

    chosen = [0] * 5
    cnt = 0

    def rec(v: int) -> bool:
        nonlocal cnt
        if v == 5:
            cnt += 1
            return stop_at_one
        # Check forbidden single colors (none) and pairs with u < v
        for col in range(m):
            ok = True
            # Mono triangle check with (u, w, 5) for u < w < v? No, (u, v, 5) for u < v!
            for u in range(v):
                if chosen[u] == col and cmat[u][v] == col:
                    ok = False
                    break
            if not ok:
                continue
            bit = 1 << col
            # Leaf bowtie check
            for u, msk in leaf_by_max[v]:
                if ((msk & bit) == 0) and ((msk & (1 << chosen[u])) == 0) and chosen[u] != col:
                    ok = False
                    break
            if not ok:
                continue
            chosen[v] = col
            # Center bowtie check (all 4 vertices <= v)
            for a1, a2, b1, b2, msk in ctr_by_max[v]:
                x1, x2, x3, x4 = chosen[a1], chosen[a2], chosen[b1], chosen[b2]
                bm = (1 << x1) | (1 << x2) | (1 << x3) | (1 << x4)
                if (bm & msk) == 0 and bm.bit_count() == 4:
                    ok = False
                    break
            if ok:
                if rec(v + 1):
                    return True
        return False

    rec(0)
    return cnt


def canonical_flag_on_k4(col6_e: tuple[int, ...]) -> tuple[int, ...]:
    """Return canonical edge colors (0,1,2,3,4,5) on K4? No, root is FIXED labeled rainbow K_4."""
    return col6_e


def rainbow_k4_rooted_analysis(m: int = 6):
    """Enumerate ALL valid Bowtie-free M=0 5-vertex flags on fixed rainbow K_4 root {0,1,2,3},
    build the 6-vertex gluing compatibility matrix (can F_i and F_j glue to a Bowtie-free M=0 K_6?),
    and test whether ANY nonzero symmetric PSD matrix M >= 0 supported on compatible pairs
    with nonnegative weights exists (wait: even better, check exact rank/feasibility and 6-vertex
    balance/no-mono constraints!).
    """
    print("\n=== [3] Rainbow-K_4-Rooted 6-Vertex Flag Algebra ===")
    # Fix root K_4 on {0,1,2,3} with colors 0..5:
    # edges (0,1):0, (0,2):1, (0,3):2, (1,2):3, (1,3):4, (2,3):5
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k4_col = {e: i for i, e in enumerate(k4_edges)}
    cmat4 = [[0] * 4 for _ in range(4)]
    for (u, v), c in k4_col.items():
        cmat4[u][v] = cmat4[v][u] = c

    # Wait: check a 5-vertex flag f = (c(0,4), c(1,4), c(2,4), c(3,4)) in {0..5}^4
    # Must have NO mono triangle and NO rainbow bowtie on {0,1,2,3,4}!
    # Actually, a rainbow K_4 ALREADY uses all 6 colors! So a bowtie on 5 vertices with 4 in {0,1,2,3}
    # has center c in {0,1,2,3}, one triangle (c, a, b) inside K_4 (always rainbow!),
    # and the other triangle (c, d, 4) where d is the remaining vertex in {0,1,2,3}.
    # For that bowtie to be rainbow, we need c(c,4) and c(d,4) to be distinct and match the 2 missing colors!
    # The 2 missing colors are EXACTLY {0..5} \ {c(c,a), c(c,b), c(a,b), c(c,d)}!
    valid_flags = []
    # Precompute all bowties on {0,1,2,3,4}:
    # Since |V|=5, a bowtie MUST use all 5 vertices!
    # Case 1: center = 4 -> impossible to be in a 4-vertex root? No, pairs (a1,a2),(b1,b2) partition {0,1,2,3}!
    #   Edges (a1,a2) and (b1,b2) have distinct colors (since K_4 is rainbow).
    #   So we need the 4 new edges to be the other 4 colors!
    # Case 2: center c in {0,1,2,3}, triangle (c,a1,a2) in K_4, triangle (c,d,4).
    #   Note: in a rainbow K_4, c(a1,a2) and c(c,d) are opposite edges! Let's just test all 6^4 = 1,296 directly!
    for f in itertools.product(range(m), repeat=4):
        # Build 5x5 color matrix
        ok = True
        # No mono triangle containing 4
        for a, b in itertools.combinations(range(4), 2):
            if f[a] == f[b] == cmat4[a][b]:
                ok = False
                break
        if not ok:
            continue
        # Check center = 4 bowties (all 3 matchings of {0,1,2,3}!)
        for (a1, a2), (b1, b2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
            used = {cmat4[a1][a2], cmat4[b1][b2], f[0], f[1], f[2], f[3]}
            if len(used) == 6:
                ok = False
                break
        if not ok:
            continue
        # Check center = c in {0,1,2,3} bowties
        for c in range(4):
            others = [v for v in range(4) if v != c]
            for d in others:
                a1, a2 = [v for v in others if v != d]
                used = {cmat4[c][a1], cmat4[c][a2], cmat4[a1][a2], cmat4[c][d], f[c], f[d]}
                if len(used) == 6:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            valid_flags.append(f)

    # Also classify valid flags by the number of distinct colors used on edges to 4, and orbits under S_4!
    print(f"  Valid Bowtie-free M=0 5-vertex flags on rainbow K_4: {len(valid_flags)} / {m**4}")
    hist_dist = collections.Counter(len(set(f)) for f in valid_flags)
    print(f"  Distinct-color histogram on (f0,f1,f2,f3): {dict(sorted(hist_dist.items()))}")

    # Notice: in a rainbow K_4 with opposite edge pairs (0,5), (1,4), (2,3):
    # (0,1)=0 <-> (2,3)=5
    # (0,2)=1 <-> (1,3)=4
    # (0,3)=2 <-> (1,2)=3
    # Let's check for each pair of valid flags (f, g), how many colors c_45 in {0..5}
    # give a valid Bowtie-free M=0 K_6!
    nF = len(valid_flags)
    compat_cnt = np.zeros((nF, nF), dtype=np.int32)
    compat_colors = {}

    # Precompute all bowties on 6 vertices that involve BOTH 4 and 5
    bt_45 = []
    for c in range(6):
        others = [v for v in range(6) if v != c]
        for p1 in itertools.combinations(others, 2):
            rem = [v for v in others if v not in p1]
            for p2 in itertools.combinations(rem, 2):
                if p1 < p2:
                    verts = (c, p1[0], p1[1], p2[0], p2[1])
                    if 4 in verts and 5 in verts:
                        bt_45.append((c, p1[0], p1[1], p2[0], p2[1]))
    print(f"  Total bowties on 6v using both 4 and 5: {len(bt_45)}")

    # Fast check using integer edge color table
    # Wait: if we do nF*nF*6, check size of nF first!
    if nF > 400:
        print("  Wait: nF is large, doing S_4 orbit compression check first.")
    # Classify flags by color-pattern relative to K_4 (actually wait: how many flags are there?)
    # Check pair compatibility count on a subset or all if fast
    # Build K_4 color matrix 6x6 helper
    def can_glue(f, g, c45):
        # Quick mono triangle check: (u, 4, 5) for u in 0..3
        for u in range(4):
            if f[u] == g[u] == c45:
                return False
        # Bowtie check: only bt_45 can be violated since f, g are individually Bowtie-free!
        # Build lookup
        for c, a1, a2, b1, b2 in bt_45:
            # Inline color lookup
            def gc(x, y):
                if x > y:
                    x, y = y, x
                if y < 4:
                    return cmat4[x][y]
                if y == 4:
                    return f[x]
                if x == 4:
                    return c45
                return g[x]
            m6 = ((1 << gc(c, a1)) | (1 << gc(c, a2)) | (1 << gc(a1, a2)) |
                  (1 << gc(c, b1)) | (1 << gc(c, b2)) | (1 << gc(b1, b2)))
            if m6 == 63:
                return False
        return True

    # Group valid_flags by S_4 symmetry (permute {0,1,2,3} and apply induced color permutation on {0..5})
    s4_perms = []
    for p in itertools.permutations(range(4)):
        cp_map = [0] * 6
        for (u, v), ci in k4_col.items():
            pu, pv = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
            cp_map[ci] = k4_col[(pu, pv)]
        inv_cp = [0] * 6
        for old_c, new_c in enumerate(cp_map):
            inv_cp[new_c] = old_c
        s4_perms.append((p, cp_map))

    def orb_rep(f):
        best = None
        for p, cp_map in s4_perms:
            # New vertex u corresponds to old vertex p[u], wait:
            # f_new[p[u]] = cp_map[f[u]]
            nf = [0] * 4
            for u in range(4):
                nf[p[u]] = cp_map[f[u]]
            t = tuple(nf)
            if best is None or t < best:
                best = t
        return best

    orbits = collections.defaultdict(list)
    for idx, f in enumerate(valid_flags):
        orbits[orb_rep(f)].append(idx)
    orb_list = sorted(orbits.keys())
    print(f"  S_4 orbits of valid 5v flags on rainbow K_4: {len(orb_list)}")
    for rep in orb_list:
        print(f"    rep={rep}  size={len(orbits[rep]):2d}  distinct={len(set(rep))}")

    # Now check which pairs of ORBITS (wait: actually check FULL valid_flags if nF <= 350, or sample)
    # Wait: even better, compute compatibility matrix on ALL valid_flags using bit-encoded lookup!
    t0 = time.time()
    # Precompute for each bowtie in bt_45 its 6 edges as (type, idx)
    # Wait: fast exact check using list of 6-tuples of bitmasks!
    # Also compute exact 5v-flag frequency inside the feasible p* from Expedition 2!
    # Wait: how many pairs are there? If nF <= 300, nF^2/2 <= 45k, 45k*6 = 270k -> super fast!
    if nF <= 350:
        for i in range(nF):
            fi = valid_flags[i]
            for j in range(i, nF):
                fj = valid_flags[j]
                cnt = 0
                for c45 in range(6):
                    if can_glue(fi, fj, c45):
                        cnt += 1
                compat_cnt[i, j] = compat_cnt[j, i] = cnt
        nz_pairs = int(np.sum(compat_cnt > 0))
        zero_diag = int(np.sum(np.diag(compat_cnt) == 0))
        print(f"  Compatibility matrix ({nF}x{nF}) built in {time.time()-t0:.2f}s: "
              f"nonzero={nz_pairs}/{nF*nF} ({100*nz_pairs/(nF*nF):.1f}%), zero_diag={zero_diag}")
        # Check which orbits have NO valid 6v gluing with ANY flag (dead flags)!
        dead_flags = np.where(compat_cnt.sum(axis=1) == 0)[0]
        print(f"  Dead 5v flags on rainbow K_4 (cannot glue to ANY valid flag): {len(dead_flags)}")
        # Check distribution of compat_cnt
        vals, cnts = np.unique(compat_cnt, return_counts=True)
        print(f"  compat_cnt distribution: {dict(zip(vals.tolist(), cnts.tolist()))}")
        return valid_flags, orb_list, orbits, compat_cnt
    return valid_flags, orb_list, orbits, None


def main():
    t_start = time.time()
    print("=== Expedition 2: Bowtie-free & M=0 Dissection + 6v/K4-Rooted Test ===")
    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    N_T = model.num_types
    print(f"Loaded Flag5Model: {N_T}/{len(all_orbits)} Bowtie-free orbits ({time.time()-t_start:.2f}s)")

    tris5 = list(itertools.combinations(range(5), 3))
    M_vec = np.zeros(N_T)
    R_vec = np.zeros(N_T)
    W33_vec = np.zeros(N_T)
    K4_vec = np.zeros(N_T)
    for ti, col5 in enumerate(bf_orbits):
        m_cnt = r_cnt = 0
        for a, b, c in tris5:
            c1 = col5[fc.EDGE5_IDX[(a, b)]]
            c2 = col5[fc.EDGE5_IDX[(b, c)]]
            c3 = col5[fc.EDGE5_IDX[(a, c)]]
            if c1 == c2 == c3:
                m_cnt += 1
            elif c1 != c2 and c2 != c3 and c1 != c3:
                r_cnt += 1
        M_vec[ti] = m_cnt / 10.0
        R_vec[ti] = r_cnt / 10.0
        W33_vec[ti] = bcs.is_wcut_33(col5)
        K4_vec[ti] = 1.0 if fc.has_rainbow_subgraph(col5, fc.TARGET_GRAPHS["K4"]) else 0.0

    m0_idx = np.where(M_vec == 0.0)[0]
    print(f"M==0 orbits: {len(m0_idx)}")

    # --- [1] 6-Vertex Extendability Test on ALL 655 M==0 Bowtie-free orbits ---
    print("\n--- [1] 6-Vertex Extendability Test (all 655 Bowtie-free M=0 orbits) ---")
    t0 = time.time()
    ext_counts = {}
    dead_m0 = []
    low_ext = []
    for ti in m0_idx:
        cnt = count_6v_extensions(bf_orbits[ti], m=6, stop_at_one=False)
        ext_counts[ti] = cnt
        if cnt == 0:
            dead_m0.append(ti)
        elif cnt <= 10:
            low_ext.append((cnt, ti))
    print(f"Checked all {len(m0_idx)} M=0 orbits in {time.time()-t0:.2f}s:")
    print(f"  DEAD (0 valid 6v extensions): {len(dead_m0)}")
    print(f"  Low (1..10 valid 6v ext):     {len(low_ext)}")
    vals = sorted(ext_counts.values())
    print(f"  ext_count min={vals[0]}, p5={vals[len(vals)//20]}, median={vals[len(vals)//2]}, max={vals[-1]}")
    for ti in dead_m0[:10]:
        print(f"    DEAD orbit idx={ti} W33={int(W33_vec[ti])} | {bcs.describe_orbit(bf_orbits[ti])}")

    # --- [2] Wedderburn-reduced CLARABEL solves on Bowtie-free & M=0 ---
    print("\n--- [2] CLARABEL Dissection of Bowtie-free & M=0 ---")
    red_data = {}
    s5_by_block = {}
    for bname in ("v1", "mono", "bi", "rain"):
        pair_mat, orbit_sizes, S5, D4, D3 = bcs.get_block_mats(model, bname)
        red_data[bname] = bcs.wedderburn_reduce_block(pair_mat, orbit_sizes, bname)
        s5_by_block[bname] = S5.astype(np.float64)

    def run_set(label, allowed_idx):
        print(f"\n  >> Subset '{label}' (n_var={len(allowed_idx)})")
        A_eq, b_eq, _ = bcs.make_indep_eq(A_bal, allowed_idx)
        for oname, vec, sense in [
            ("feas (min 0)", None, "min"),
            ("min K4", K4_vec, "min"),
            ("max K4", K4_vec, "max"),
            ("min nonW33", 1.0 - W33_vec, "min"),
            ("max nonW33", 1.0 - W33_vec, "max"),
        ]:
            rr = bcs.build_and_solve(A_eq, b_eq, allowed_idx, red_data, s5_by_block, objective_vec=vec, sense=sense)
            if rr["p"] is not None and "optimal" in rr["status"]:
                pf = np.zeros(N_T)
                pf[allowed_idx] = rr["p"]
                active = int(np.sum(pf > 1e-4))
                active_e3 = int(np.sum(pf > 1e-3))
                print(f"    {oname:14s}: {rr['status']:18s} val={rr['value'] if rr['value'] is not None else 0:.6f} "
                      f"K4={K4_vec@pf:.5f} nonW33={(1-W33_vec)@pf:.5f} R={R_vec@pf:.5f} "
                      f"active(>1e-4)={active} (>1e-3)={active_e3} ({rr['time']:.1f}s)")
                if oname in ("feas (min 0)", "min K4"):
                    top = np.argsort(-pf)[:20]
                    print(f"      Top-20 orbits ({oname}):")
                    for ti in top:
                        if pf[ti] < 1e-4:
                            break
                        ec = ext_counts.get(ti, -1)
                        print(f"        p={pf[ti]:.5f} ext6={ec:4d} W33={int(W33_vec[ti])} | {bcs.describe_orbit(bf_orbits[ti])}")
            else:
                print(f"    {oname:14s}: {rr['status']} ({rr['time']:.1f}s)")

    run_set("M==0 (655)", m0_idx)
    if dead_m0:
        dead_set = set(dead_m0)
        alive_idx = np.array([ti for ti in m0_idx if ti not in dead_set], dtype=np.int64)
        run_set(f"M==0 & 6v-extendable ({len(alive_idx)})", alive_idx)

    # --- [3] Rainbow-K_4-Rooted 6-Vertex Compatibility ---
    rainbow_k4_rooted_analysis(m=6)

    # Also test: what about EVERY orbit in bf_orbits that contains a rainbow K_4?
    # Build mapping from valid 5v flags on fixed rainbow K_4 -> orbit index in bf_orbits!
    k4_orbits = [ti for ti in m0_idx if K4_vec[ti] == 1.0]
    print(f"\n  M==0 orbits containing rainbow K_4: {len(k4_orbits)} (out of {len(m0_idx)})")
    # Also check how many colors are used in M==0 orbits with K_4=1: must be 6!
    # Also check dead orbits among K_4=1!
    dead_k4 = [ti for ti in dead_m0 if K4_vec[ti] == 1.0]
    print(f"  Dead M==0 orbits with K_4=1: {len(dead_k4)}")


if __name__ == "__main__":
    main()
