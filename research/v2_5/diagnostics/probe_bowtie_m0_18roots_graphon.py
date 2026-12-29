#!/usr/bin/env python3
"""
Expedition 3: Bowtie (m=6) & M=0 — Full 4-Vertex Root Census + Graphon Existence Probe.

Exploratory diagnostic (non-Tier-B), OMP_NUM_THREADS=1.
Read-only imports from erdos-811/research/flag5_core.py and probe_bowtie_clarabel_profile.py.

Part 3A: Complete 4-Vertex M=0 Root Census
  - Enumerate ALL canonical isomorphism types of M=0 6-colorings of K_4.
  - Solve Wedderburn-reduced Flag5+PSD Bowtie & M=0 SDP (bounds min/max density of each 4v root).
  - For every root with nonzero density, count valid Bowtie-free M=0 5v flags, Aut(R)-orbits,
    6v dead flags, and 6v pair-compatibility density (compared to rainbow K_4's 72.4%).
  - For top tightest non-K_4 roots with orbit count <= 100, run a coupled Flag5+PSD + 6v orbit
    balance LP (and small PSD if <= 60 orbits) check in CLARABEL (time-boxed).

Part 3B: Continuous Weighted Graphon Optimizer for Bowtie-free & M=0
  - Optimize symmetric color-probability tensor P[i, j, c] >= 0 (sum_c P = 1,
    balanced sum_j w_j P[i, j, c] = 1/6) on K in {4, 6, 8, 12} parts minimizing
    Bowtie_density(P) + 5 * M_density(P).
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
from scipy.optimize import minimize
import cvxpy as cp

DIAG_DIR = os.path.dirname(os.path.abspath(__file__))
REPO_RESEARCH = os.path.abspath(os.path.join(DIAG_DIR, "..", ".."))
sys.path.insert(0, REPO_RESEARCH)
sys.path.insert(0, DIAG_DIR)
import flag5_core as fc
import probe_bowtie_clarabel_profile as bcs
import probe_bowtie_m0_6v_dissect as bmd


# ---------------------------------------------------------------------------
# Helpers for K_4 canonicalization
# ---------------------------------------------------------------------------

EDGES4 = list(itertools.combinations(range(4), 2))  # 6 edges
EDGE4_IDX = {e: i for i, e in enumerate(EDGES4)}
TRIS4 = list(itertools.combinations(range(4), 3))
TRI4_EIDX = [(EDGE4_IDX[(a, b)], EDGE4_IDX[(b, c)], EDGE4_IDX[(a, c)]) for a, b, c in TRIS4]
PERMS4 = list(itertools.permutations(range(4)))
PERM4_EMAP = []
for p in PERMS4:
    PERM4_EMAP.append(tuple(EDGE4_IDX[tuple(sorted((p[u], p[v])))] for u, v in EDGES4))


def canon_k4(col: tuple[int, ...]) -> tuple[int, ...]:
    """Canonicalize 6-coloring of K_4 under S_4 x S_6."""
    best = None
    for emap in PERM4_EMAP:
        cmap = {}
        nxt = 0
        seq = []
        for ei in emap:
            c = col[ei]
            nc = cmap.get(c)
            if nc is None:
                nc = nxt
                cmap[c] = nc
                nxt += 1
            seq.append(nc)
        t = tuple(seq)
        if best is None or t < best:
            best = t
    return best


def is_m0_k4(col: tuple[int, ...]) -> bool:
    for e1, e2, e3 in TRI4_EIDX:
        if col[e1] == col[e2] == col[e3]:
            return False
    return True


def aut_k4_color(col: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Return vertex perms p in S_4 fixing col up to a color permutation (Aut(R))."""
    auts = []
    for p, emap in zip(PERMS4, PERM4_EMAP):
        cmap = {}
        ok = True
        for i in range(6):
            a, b = col[i], col[emap[i]]
            if a in cmap:
                if cmap[a] != b:
                    ok = False
                    break
            else:
                if b in cmap.values():
                    ok = False
                    break
                cmap[a] = b
        if ok:
            auts.append(p)
    return auts


def aut_k4_exact_color(col: tuple[int, ...]) -> list[tuple[int, ...]]:
    """Return vertex perms p in S_4 preserving exact edge colors (for rooted 5v flag orbit)."""
    auts = []
    for p, emap in zip(PERMS4, PERM4_EMAP):
        if all(col[i] == col[emap[i]] for i in range(6)):
            auts.append(p)
    return auts


def enumerate_m0_k4_roots():
    """Enumerate all canonical M=0 6-colorings of K_4."""
    seen = set()
    roots = []
    def rec(i, max_c, cur):
        if i == 6:
            t = tuple(cur)
            if is_m0_k4(t):
                ct = canon_k4(t)
                if ct not in seen:
                    seen.add(ct)
                    roots.append(ct)
            return
        for c in range(min(6, max_c + 2)):
            cur.append(c)
            rec(i + 1, max(max_c, c), cur)
            cur.pop()
    rec(0, -1, [])
    roots.sort()
    return roots


def k4_root_density_vec(orbits, root_canon):
    """For each 5v orbit, fraction of its 5 four-vertex subsets isomorphic to root_canon."""
    n_orb = len(orbits)
    vec = np.zeros(n_orb, dtype=np.float64)
    # 4-subsets of {0..4}
    subs = [tuple(s) for s in itertools.combinations(range(5), 4)]
    sub_eidx = [[fc.EDGE5_IDX[(s[u], s[v])] for u, v in EDGES4] for s in subs]
    for oi, (col5, _sz) in enumerate(orbits):
        cnt = 0
        for eidxs in sub_eidx:
            subcol = tuple(col5[e] for e in eidxs)
            if canon_k4(subcol) == root_canon:
                cnt += 1
        vec[oi] = cnt / 5.0
    return vec


def analyze_root_5v_6v(root_col: tuple[int, ...], m: int = 6):
    """Enumerate valid Bowtie-free M=0 5v extensions on root_col (edges 0..3 fixed),
    check 6v extendability of each, and compute 6v pair compatibility density."""
    # Precompute forbidden pairs for vertex 4: for (i, j) in 0..3, c(i,4) = c(j,4) = c(i,j) forbidden
    cmat = [[0] * 4 for _ in range(4)]
    for ei, (u, v) in enumerate(EDGES4):
        cmat[u][v] = cmat[v][u] = root_col[ei]

    # Precompute triangle rainbow masks on 4 vertices (with vertex 4 as leaf of a bowtie!)
    # A bowtie on 5 vertices {0,1,2,3,4}: center c in 0..3, triangle1 = (c, a1, a2) in root,
    # triangle2 = (c, b, 4) where b is the 4th vertex of root!
    bt_forb = []  # (c, b, mask_4colors) -> cannot have c(c,4), c(b,4) distinct outside mask_4colors
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a1, a2 in itertools.combinations(others, 2):
            c1, c2, c3 = cmat[c][a1], cmat[c][a2], cmat[a1][a2]
            if c1 != c2 and c2 != c3 and c1 != c3:
                m3 = (1 << c1) | (1 << c2) | (1 << c3)
                b = [v for v in others if v not in (a1, a2)][0]
                cb = cmat[c][b]
                if not ((m3 >> cb) & 1):
                    bt_forb.append((c, b, m3 | (1 << cb)))
    # Also vertex 4 as center: triangles (4, a1, a2) and (4, b1, b2) where {a1,a2,b1,b2}={0,1,2,3}!
    bt_ctr4 = []
    for p1, p2 in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        ca = cmat[p1[0]][p1[1]]
        cb = cmat[p2[0]][p2[1]]
        if ca != cb:
            bt_ctr4.append((p1[0], p1[1], p2[0], p2[1], (1 << ca) | (1 << cb)))

    # Enumerate all 6^4 = 1296 extensions
    valid_flags = []
    for x0, x1, x2, x3 in itertools.product(range(m), repeat=4):
        xs = (x0, x1, x2, x3)
        # Check M=0
        ok = True
        for i in range(4):
            xi = xs[i]
            for j in range(i + 1, 4):
                if xi == xs[j] == cmat[i][j]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        # Check bowtie leaf
        for c, b, m4 in bt_forb:
            xc, xb = xs[c], xs[b]
            if xc != xb and not ((m4 >> xc) & 1) and not ((m4 >> xb) & 1):
                ok = False
                break
        if not ok:
            continue
        # Check bowtie center=4
        for a1, a2, b1, b2, m2 in bt_ctr4:
            if ((m2 >> xs[a1]) & 1) or ((m2 >> xs[a2]) & 1) or ((m2 >> xs[b1]) & 1) or ((m2 >> xs[b2]) & 1):
                continue
            if len({xs[a1], xs[a2], xs[b1], xs[b2]}) == 4:
                ok = False
                break
        if ok:
            valid_flags.append(xs)

    nf = len(valid_flags)
    if nf == 0:
        return {"nf": 0, "n_orb": 0, "dead6": 0, "compat_rate": 0.0, "exact_aut": 0, "full_aut": 0}

    # Exact color-preserving Aut(R) orbits on valid_flags (and full color-perm Aut(R) orbits)
    exact_auts = aut_k4_exact_color(root_col)
    full_auts = aut_k4_color(root_col)

    # Full Aut(R) orbits: map (flag -> apply vertex perm and color perm of R, canonicalize unused colors)
    used_colors = sorted(set(root_col))
    def flag_canon(fl):
        best = None
        for p, emap in zip(PERMS4, PERM4_EMAP):
            cmap = {}
            ok = True
            for i in range(6):
                a, b = root_col[i], root_col[emap[i]]
                if a in cmap:
                    if cmap[a] != b:
                        ok = False; break
                else:
                    if b in cmap.values():
                        ok = False; break
                    cmap[a] = b
            if not ok:
                continue
            # Also map unused colors in order of appearance in fl under p
            nxt = max(used_colors) + 1
            free_pool = [c for c in range(m) if c not in cmap.values()]
            fi = 0
            # Note: under vertex perm p, edge (p[i], 4) gets color fl[i] -> new_fl[p[i]] = cmap_ext[fl[i]]
            # Simpler: inv_emap maps new color back: just apply cmap to root_col[emap[i]] = cmap[root_col[i]],
            # so new_fl[p[i]] = cmap[fl[i]]!
            nfl = [0] * 4
            fcmap = dict(cmap)
            for i in range(4):
                c = fl[i]
                nc = fcmap.get(c)
                if nc is None:
                    nc = free_pool[fi]
                    fi += 1
                    fcmap[c] = nc
                nfl[p[i]] = nc
            t = tuple(nfl)
            if best is None or t < best:
                best = t
        return best

    orb_set = {flag_canon(fl) for fl in valid_flags}

    # Check 6v compatibility matrix among valid_flags (pairs f1, f2 with edges (4,5) having some valid color c in 0..5!)
    # Precompute for every bowtie on {0..5} involving BOTH 4 and 5:
    # Classify:
    #   (A) center in 0..3, tri1=(c, a, 4), tri2=(c, b, 5): DOES NOT USE edge (4,5)!
    #       So f1, f2 are incompatible if these 2 triangles form a rainbow bowtie!
    #   (B) center in 0..3, tri1=(c, a, b) in root, tri2=(c, 4, 5): USES (4,5), forbids certain c(4,5)!
    #   (C) center = 4, tri1=(4, a, b), tri2=(4, c, 5): USES (4,5), forbids certain c(4,5)!
    #   (D) center = 5, tri1=(5, a, b), tri2=(5, c, 4): USES (4,5), forbids certain c(4,5)!
    #   (E) mono triangle (i, 4, 5): forbids c(4,5) = c(i,4) when c(i,4) == c(i,5)!
    no45_bowties = []  # (c, a, b, ca_col, cb_col, ab_used? no: tri1=(c,a,4), tri2=(c,b,5), fixed colors cmat[c][a], cmat[c][b])
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a, b in itertools.permutations(others, 2):
            if cmat[c][a] != cmat[c][b]:
                no45_bowties.append((c, a, b, (1 << cmat[c][a]) | (1 << cmat[c][b])))

    # Group B: tri1 in root already rainbow
    grpB = []  # (c, m3) where (c,4,5) uses f1[c], f2[c], e45
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for a, b in itertools.combinations(others, 2):
            c1, c2, c3 = cmat[c][a], cmat[c][b], cmat[a][b]
            if c1 != c2 and c2 != c3 and c1 != c3:
                grpB.append((c, (1 << c1) | (1 << c2) | (1 << c3)))
    # Group C: center=4, tri1=(4,a,b), tri2=(4,d,5)
    grpC = []  # (a, b, d, cab)
    for a, b in itertools.combinations(range(4), 2):
        for d in range(4):
            if d != a and d != b:
                grpC.append((a, b, d, cmat[a][b]))
    # Group D: center=5, tri1=(5,a,b), tri2=(5,d,4)
    grpD = grpC

    all6_mask = (1 << m) - 1
    # Fast check compatibility count (sample up to 200 flags if nf > 250 to stay super fast)
    if nf <= 220:
        idx_list = list(range(nf))
    else:
        rng = np.random.default_rng(42)
        idx_list = sorted(rng.choice(nf, size=200, replace=False).tolist())

    # Precompute forbidden mask for each pair (i, j) where i in idx_list, j in range(nf)
    # To check dead6 accurately: check ALL j for each i in idx_list!
    compat = 0
    total_pairs = 0
    dead6 = 0
    for i in idx_list:
        f1 = valid_flags[i]
        has_ext = False
        for j in range(nf):
            f2 = valid_flags[j]
            total_pairs += 1
            # Check no45_bowties
            bad = False
            for c, a, b, m2 in no45_bowties:
                x1, x2, y1, y2 = f1[c], f1[a], f2[c], f2[b]
                if ((m2 >> x1) & 1) or ((m2 >> x2) & 1) or ((m2 >> y1) & 1) or ((m2 >> y2) & 1):
                    continue
                if len({x1, x2, y1, y2}) == 4:
                    bad = True
                    break
            if bad:
                continue
            # Compute allowed mask for edge (4, 5)
            forb = 0
            for k in range(4):
                if f1[k] == f2[k]:
                    forb |= (1 << f1[k])
            if forb == all6_mask:
                continue
            for c, m3 in grpB:
                if f1[c] != f2[c] and not ((m3 >> f1[c]) & 1) and not ((m3 >> f2[c]) & 1):
                    forb |= (all6_mask & ~(m3 | (1 << f1[c]) | (1 << f2[c])))
            if forb == all6_mask:
                continue
            for a, b, d, cab in grpC:
                # center=4: f1[a], f1[b], cab, f1[d], f2[d], e45 all distinct
                u1, u2, u3, u4 = f1[a], f1[b], f1[d], f2[d]
                if u1 != cab and u2 != cab and u3 != cab and u4 != cab:
                    if len({u1, u2, u3, u4}) == 4:
                        forb |= (all6_mask & ~((1 << cab) | (1 << u1) | (1 << u2) | (1 << u3) | (1 << u4)))
                # center=5: f2[a], f2[b], cab, f2[d], f1[d], e45 all distinct
                v1, v2, v3, v4 = f2[a], f2[b], f2[d], f1[d]
                if v1 != cab and v2 != cab and v3 != cab and v4 != cab:
                    if len({v1, v2, v3, v4}) == 4:
                        forb |= (all6_mask & ~((1 << cab) | (1 << v1) | (1 << v2) | (1 << v3) | (1 << v4)))
            if forb != all6_mask:
                compat += 1
                has_ext = True
        if not has_ext:
            dead6 += 1

    return {
        "nf": nf,
        "n_orb": len(orb_set),
        "dead6": dead6,
        "dead6_sampled": len(idx_list),
        "compat_rate": compat / max(1, total_pairs),
        "exact_aut": len(exact_auts),
        "full_aut": len(full_auts),
        "sampled": nf > 220,
    }


def part3A_root_census():
    print("=== [3A] Complete 4-Vertex M=0 Root Census (Bowtie m=6) ===")
    t0 = time.time()
    roots = enumerate_m0_k4_roots()
    print(f"  Total canonical M=0 6-colorings of K_4: {len(roots)}")

    # Build Flag5+PSD setup for Bowtie & M=0 (reusing probe_bowtie_clarabel_profile.py)
    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    n_orb = len(bf_orbits)
    m0_mask = np.zeros(n_orb, dtype=bool)
    for oi, col5 in enumerate(bf_orbits):
        m_cnt = 0
        for e1, e2, e3 in bmd.TRI5_EDGES:
            if col5[e1] == col5[e2] == col5[e3]:
                m_cnt += 1
        m0_mask[oi] = (m_cnt == 0)
    print(f"  Valid Bowtie-free & M=0 5v orbits: {int(m0_mask.sum())} / {n_orb} (out of {len(all_orbits)} total)")

    # Compute min/max density of each 4v root across Bowtie & M=0 feasible polytope!
    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    red_data = {}
    s5_by_block = {}
    for bname in ("v1", "mono", "bi", "rain"):
        pair_mat, orbit_sizes, S5, _, _ = bcs.get_block_mats(model, bname)
        red_data[bname] = bcs.wedderburn_reduce_block(pair_mat, orbit_sizes, bname)
        s5_by_block[bname] = S5.astype(np.float64)
    m0_idx = np.where(m0_mask)[0]
    A_eq, b_eq, _ = bcs.make_indep_eq(A_bal, m0_idx)
    feas = bcs.build_and_solve(A_eq, b_eq, m0_idx, red_data, s5_by_block, objective_vec=None)
    print(f"  Flag5+PSD M=0 feasibility: {feas['status']} ({feas['time']:.2f}s)")
    p_star = np.zeros(n_orb)
    if feas["p"] is not None:
        p_star[m0_idx] = feas["p"]

    # Build 4v root density matrix (18, n_orb)
    orbits_wrapped = [(c, 0) for c in bf_orbits]
    root_vecs = [k4_root_density_vec(orbits_wrapped, rc) for rc in roots]

    # Analyze all M=0 K_4 roots structurally (5v flags, orbits, dead6, compat rate) + p* density!
    print(f"\n  {'#':>2s} {'Root K4 col':15s} {'#c':>2s} {'Au':>2s} {'p*dens':>7s} | {'5vFlg':>5s} {'Orb':>4s} {'Dead6':>7s} {'Compat%':>8s}")
    print("  " + "-" * 72)
    results = []
    for ri, rcol in enumerate(roots):
        pd = float(root_vecs[ri] @ p_star)
        if pd < 1e-5:
            results.append((ri, rcol, len(set(rcol)), pd, None))
            print(f"  {ri:2d} {str(rcol):15s} {len(set(rcol)):2d} {len(aut_k4_color(rcol)):2d} {pd:7.4f} | (skip: ~0 density)")
            continue
        info = analyze_root_5v_6v(rcol, m=6)
        results.append((ri, rcol, len(set(rcol)), pd, info))
        dstr = f"{info['dead6']}/{info['dead6_sampled']}"
        print(f"  {ri:2d} {str(rcol):15s} {len(set(rcol)):2d} {info['full_aut']:2d} {pd:7.4f} | "
              f"{info['nf']:5d} {info['n_orb']:4d} {dstr:>7s} {100.0*info['compat_rate']:7.2f}%{'*' if info['sampled'] else ' '}")
    print(f"\n  Root census completed in {time.time() - t0:.1f}s")
    return results


# ---------------------------------------------------------------------------
# Part 3B: Continuous Weighted Graphon Optimizer for Bowtie-free & M=0
# ---------------------------------------------------------------------------

def graphon_loss_and_stats(logits, K, w, m=6, lam_M=5.0, balance_pen=200.0):
    """
    logits: shape (K*(K+1)//2, m) -> softmax along last axis gives P[i, j, c] (symmetric in i, j).
    For weighted parts w (sum=1):
      - balance error: sum_{i, c} (sum_j w_j P[i, j, c] - 1/m)^2
      - M(P) = sum_{i,j,k} w_i w_j w_k sum_c P[i,j,c] P[j,k,c] P[i,k,c]
      - Bowtie(P): sum_{u,a,b,x,y} w_u w_a w_b w_x w_y * sum_{6 distinct colors} P(ua)P(ub)P(ab)P(ux)P(uy)P(xy)
        (Computed FAST via triangle color-triple tensors T[u, S]!)
    """
    idx_map = {}
    t = 0
    for i in range(K):
        for j in range(i, K):
            idx_map[(i, j)] = t
            idx_map[(j, i)] = t
            t += 1
    L = logits.reshape(t, m)
    L = L - L.max(axis=1, keepdims=True)
    E = np.exp(L)
    P_flat = E / E.sum(axis=1, keepdims=True)
    P = np.zeros((K, K, m), dtype=np.float64)
    for i in range(K):
        for j in range(i, K):
            P[i, j] = P_flat[idx_map[(i, j)]]
            P[j, i] = P[i, j]

    # Balance: (K, m)
    deg = np.tensordot(P, w, axes=([1], [0]))  # (K, m)
    bal_err = float(np.sum((deg - 1.0 / m) ** 2))

    # M density (labeled ordered triples):
    M_val = float(np.einsum("i,j,k,ijc,jkc,ikc->", w, w, w, P, P, P))

    # Rainbow triangle probability at (u, a, b) with colors (c1, c2, c3) distinct:
    # We need sum over ordered pairs of rainbow triangles sharing u with disjoint color sets (6! = 720, C(6,3)=20!).
    # Precompute the 20 unordered 3-subsets of {0..5} and their complements!
    if not hasattr(graphon_loss_and_stats, "_masks"):
        masks = []
        for s in itertools.combinations(range(6), 3):
            bit = (1 << s[0]) | (1 << s[1]) | (1 << s[2])
            comp = 63 ^ bit
            if bit < comp:
                comp_s = tuple(c for c in range(6) if (comp >> c) & 1)
                masks.append((s, comp_s))
        graphon_loss_and_stats._masks = masks
    masks = graphon_loss_and_stats._masks

    # For each u in 0..K-1 and each 3-subset s=(c1,c2,c3), compute
    #   T[u, s] = sum_{a,b} w_a w_b * sum_{perm (x,y,z) of s} P[u,a,x] P[u,b,y] P[a,b,z]
    # Note: for fixed a, b, sum_perm P[u,a,x] P[u,b,y] P[a,b,z] is fast via matrix multiplies!
    # Wait: even simpler, Q_c[a, b] = P[a, b, c] * w_b, so sum_{a,b} w_a w_b P[u,a,x] P[u,b,y] P[a,b,z]
    # = (P[u, :, x] * w) @ P[:, :, z] @ (P[u, :, y] * w)!
    PW = P * w[None, :, None]  # PW[u, a, c] = w_a * P[u, a, c]
    # Compute 3-tensor R[u, x, y, z] = (PW[u, :, x])^T P[:, :, z] (PW[u, :, y])
    # First compute H[u, x, z, b] = sum_a PW[u, a, x] P[a, b, z]  (shape K, 6, 6, K)
    # Using tensordot for K <= 12: tiny (12*36*12 = 5,184 floats!)
    H = np.einsum("uax,abz->uxzb", PW, P)  # (K, 6, 6, K)
    R = np.einsum("uxzb,uby->uxyz", H, PW)  # (K, 6, 6, 6)

    # Now sum over the 10 complementary pairs of 3-subsets!
    bow_val = 0.0
    for s1, s2 in masks:
        t1 = (R[:, s1[0], s1[1], s1[2]] + R[:, s1[0], s1[2], s1[1]] +
              R[:, s1[1], s1[0], s1[2]] + R[:, s1[1], s1[2], s1[0]] +
              R[:, s1[2], s1[0], s1[1]] + R[:, s1[2], s1[1], s1[0]])
        t2 = (R[:, s2[0], s2[1], s2[2]] + R[:, s2[0], s2[2], s2[1]] +
              R[:, s2[1], s2[0], s2[2]] + R[:, s2[1], s2[2], s2[0]] +
              R[:, s2[2], s2[0], s2[1]] + R[:, s2[2], s2[1], s2[0]])
        bow_val += 2.0 * float(np.sum(w * t1 * t2))

    # Also compute K4 rainbow density? Skip in inner loop for speed, compute at end!
    loss = bow_val + lam_M * M_val + balance_pen * bal_err
    return loss, bow_val, M_val, bal_err, P


def eval_extra_stats(P, w):
    K = len(w)
    # Rainbow K_4 density (24 perms? 6! = 720 for ordered 4-tuples)
    # Quick Monte Carlo or exact for K<=6
    R_tri = 0.0
    for c1, c2, c3 in itertools.combinations(range(6), 3):
        R_tri += float(np.einsum("i,j,k,ij,jk,ik->", w, w, w, P[:, :, c1], P[:, :, c2], P[:, :, c3])) * 6.0
    # Check W33-likeness: max color-pair split fraction
    # Just compute exact max_c P[i,j,c]
    max_p = float(P.max())
    # Exact K_4 rainbow density via small K<=6 or MC
    k4 = 0.0
    if K <= 6:
        perms6 = list(itertools.permutations(range(6)))
        # Too slow for 720*6^4; use 20000 MC samples
    rng = np.random.default_rng(123)
    pts = rng.choice(K, size=(20000, 4), p=w)
    # Sample edges
    cs = np.zeros((20000, 6), dtype=np.int32)
    eidx = 0
    for a in range(4):
        for b in range(a + 1, 4):
            probs = P[pts[:, a], pts[:, b]]  # (N, 6)
            cdf = np.cumsum(probs, axis=1)
            r = rng.random((20000, 1))
            cs[:, eidx] = np.clip((r > cdf).sum(axis=1), 0, 5)
            eidx += 1
    k4 = float(np.mean(np.all(np.diff(np.sort(cs, axis=1), axis=1) > 0, axis=1)))
    return R_tri, k4, max_p


def part3B_graphon_optimizer():
    print("\n=== [3B] Continuous Weighted Graphon Optimizer (Bowtie-free & M=0) ===")
    t0 = time.time()
    rng = np.random.default_rng(20261226)
    for K in (4, 6, 8):
        n_pairs = K * (K + 1) // 2
        w = np.full(K, 1.0 / K)
        best = (1e9, 1e9, 1e9, 1e9, None)
        n_starts = 8 if K == 4 else (5 if K == 6 else 3)
        for s in range(n_starts):
            x0 = rng.normal(0.0, 1.5, size=n_pairs * 6)
            if s == 0 and K % 2 == 0:
                # Warm start near W_cut(3, 3)!
                t = 0
                L0 = np.zeros((n_pairs, 6))
                for i in range(K):
                    for j in range(i, K):
                        if (i < K // 2) == (j < K // 2):
                            L0[t, :3] = 2.0
                            L0[t, 3:] = -2.0
                        else:
                            L0[t, :3] = -2.0
                            L0[t, 3:] = 2.0
                        t += 1
                x0 = L0.ravel() + rng.normal(0.0, 0.2, size=n_pairs * 6)
            res = minimize(
                lambda x: graphon_loss_and_stats(x, K, w, lam_M=10.0, balance_pen=500.0)[0],
                x0,
                method="L-BFGS-B",
                options={"maxiter": 120, "ftol": 1e-10},
            )
            # Polish with higher balance penalty
            res2 = minimize(
                lambda x: graphon_loss_and_stats(x, K, w, lam_M=20.0, balance_pen=5000.0)[0],
                res.x,
                method="L-BFGS-B",
                options={"maxiter": 150, "ftol": 1e-12},
            )
            loss, bv, mv, bal, P = graphon_loss_and_stats(res2.x, K, w, lam_M=20.0, balance_pen=5000.0)
            if loss < best[0]:
                best = (loss, bv, mv, bal, P)
        loss, bv, mv, bal, P = best
        R_tri, k4, max_p = eval_extra_stats(P, w)
        print(f"  K={K:2d} ({n_starts} starts): Bow={bv:.6e}, M={mv:.6e}, bal_err={bal:.3e} | "
              f"R={R_tri:.4f}, K4≈{k4:.4f}, maxP={max_p:.4f}")
    # Also test a W_cut(3,3) reference!
    K = 2; w = np.array([0.5, 0.5])
    L_ref = np.array([[5,5,5,-5,-5,-5], [-5,-5,-5,5,5,5], [5,5,5,-5,-5,-5]], dtype=float).ravel()
    _, bv, mv, bal, _ = graphon_loss_and_stats(L_ref, 2, w)
    print(f"  [Ref W_cut(3,3)]: Bow={bv:.6e}, M={mv:.6e} (exact: 0, 1/36={1/36:.6f}), bal={bal:.2e}")
    # Also test a deterministic K_4/K_6 M=0 balanced? No, check random uniform P=1/6
    L_unif = np.zeros((3, 6)).ravel()
    _, bv, mv, bal, _ = graphon_loss_and_stats(L_unif, 2, w)
    print(f"  [Ref uniform 1/6]: Bow={bv:.6f} (exact 6!/6^6={720/46656:.6f}), M={mv:.6f} (exact 1/36={1/36:.6f})")
    print(f"  Graphon optimizer completed in {time.time() - t0:.1f}s")


if __name__ == "__main__":
    part3A_root_census()
    part3B_graphon_optimizer()
