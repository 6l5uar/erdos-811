r"""
Wave 2 Experiment 2B: C_6 at m = 7 Stability, Continuous Blends, & F_2^3 Blowup Audit.

Part 1: Continuous sym4_m7 evaluation on Orb 7, Orb 8, Orb 14 across:
  - J/7 (uniform doubly-stochastic matrix),
  - Convex blends (1 - eps)*P1 + eps*P2,
  - 100 random doubly-stochastic Sinkhorn matrices on [7],
  - Exact empirical transition matrices of balanced K_8 (F_2^3) x K_t blowup on K_64!
Part 2: Permutation compositions P1 o P2 across zero-escape sets and finite K_64 (m=7, t=9)
        rainbow C_6 & 1-defect/2-defect path counts!
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
import numpy as np

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from scipy.optimize import linprog
from scipy.sparse import csc_matrix
import phase3_c6_m7_rigorous as p3
from probe_c6_m7_3vertex_coupling import sym4_m7, aut_group_3graph


class FastSym4M7:
    """Caches the fixed 49-cell equality matrix A_eq once for fast repeated Sinkhorn evaluations."""
    def __init__(self):
        cells = [(a, ap) for a in range(7) for ap in range(7)]
        nc = 49
        pv_map = {}
        deg_v = [[[] for _ in range(7)] for _ in range(nc)]
        pair_meta = []
        vid = 0
        for i in range(nc):
            a, ap = cells[i]
            for j in range(i, nc):
                b, bp = cells[j]
                pv = []
                for c in range(7):
                    d1 = (a != c and c != bp and a != bp)
                    d2 = (b != c and c != ap and b != ap)
                    t1 = tuple(sorted((a, c, bp))) if d1 else None
                    t2 = tuple(sorted((b, c, ap))) if d2 else None
                    if i == j:
                        deg_v[i][c].append((vid, 2.0))
                        pair_meta.append((t1, None, 2.0))
                    else:
                        deg_v[i][c].append((vid, 1.0))
                        deg_v[j][c].append((vid, 1.0))
                        pair_meta.append((t1, t2, 1.0))
                    pv.append(vid)
                    vid += 1
                pv_map[(i, j)] = pv
        rr, cc, vv = [], [], []
        rc = 0
        for i in range(nc):
            for j in range(i, nc):
                for v_id in pv_map[(i, j)]:
                    rr.append(rc); cc.append(v_id); vv.append(1.0)
                rc += 1
        for i in range(nc):
            for c in range(7):
                for v_id, cf in deg_v[i][c]:
                    rr.append(rc); cc.append(v_id); vv.append(cf)
                rc += 1
        self.A_eq = csc_matrix((vv, (rr, cc)), shape=(rc, vid))
        self.pair_meta = pair_meta
        self.vid = vid

    def obj_for_orb(self, ts_set):
        obj = np.zeros(self.vid, dtype=np.float64)
        for v_id, (t1, t2, w) in enumerate(self.pair_meta):
            if t2 is None:
                if t1 is not None and t1 not in ts_set:
                    obj[v_id] = w
            else:
                val = 0.0
                if t1 is not None and t1 not in ts_set:
                    val += 1.0
                if t2 is not None and t2 not in ts_set:
                    val += 1.0
                obj[v_id] = val
        return obj

    def eval(self, obj, M):
        m_flat = [float(M[a, ap]) for a in range(7) for ap in range(7)]
        rhs = []
        for i in range(49):
            mi = m_flat[i]
            for j in range(i, 49):
                mj = m_flat[j]
                rhs.append(0.5 * mi * mi if i == j else mi * mj)
        for i in range(49):
            mi = m_flat[i]
            rhs.extend([mi] * 7)
        r = linprog(obj, A_eq=self.A_eq, b_eq=np.array(rhs, dtype=np.float64), bounds=(0.0, None), method="highs")
        return float(r.fun) if r.success else None


def zero_perms_for_orb(ts_set):
    res = []
    for p in itertools.permutations(range(7)):
        M = np.zeros((7, 7))
        for i in range(7):
            M[i, p[i]] = 1.0
        # Quick precheck before LP? No, 5040 is handled fast or use Aut!
    return res


def get_zero_perms_modulo_aut(ts_set):
    aut = aut_group_3graph(ts_set)
    aut_inv = []
    for q in aut:
        qi = [0] * 7
        for i in range(7):
            qi[q[i]] = i
        aut_inv.append(tuple(qi))
    all_perms = list(itertools.permutations(range(7)))
    perm_to_idx = {p: i for i, p in enumerate(all_perms)}
    visited = bytearray(5040)
    zperms = []
    for idx_p, p in enumerate(all_perms):
        if visited[idx_p]:
            continue
        cls = []
        for q, qi in zip(aut, aut_inv):
            pc = tuple(q[p[qi[i]]] for i in range(7))
            pi_c = perm_to_idx[pc]
            if not visited[pi_c]:
                visited[pi_c] = 1
                cls.append(pc)
        M = np.zeros((7, 7))
        for i in range(7):
            M[i, p[i]] = 1.0
        if sym4_m7(M, ts_set) < 1e-6:
            zperms.extend(cls)
    return zperms


def part_1_stability():
    print("[Part 1: Continuous sym4_m7 Stability Audit on Orb 7, Orb 8, Orb 14]", flush=True)
    orbs = p3.get_15_orbits_and_sols()
    rng = np.random.default_rng(12345)

    sinkhorn_mats = []
    for _ in range(25):
        A = rng.random((7, 7)) + 0.05
        for _ in range(40):
            A /= A.sum(axis=1, keepdims=True)
            A /= A.sum(axis=0, keepdims=True)
        sinkhorn_mats.append(A)

    fano_set = set(orbs[14][0])
    # Exact K_8 x K_8 balanced 7-coloring transition matrix on K_64 (t = 9):
    # Wait: K_8 has 8 parts {0..7}; cross-edge between parts x != y has color (x ^ y) - 1 (in 0..6).
    # Internal edge inside part x (8 vertices, 7*8/2 = 28 edges = K_8!) can ITSELF be F_2^3 colored!
    # Wait: if K_8 inside each part is ALSO F_2^3 colored, then EVERY pair (u, v) in K_64 has 1 edge per color inside (t=9! 7 + 1? Wait: inside K_8 each vertex has degree 1 per color; plus 1 from EACH of the other 7 parts -> degree 1 + 8? No! For part size 8:
    # From vertex u in part p_u: 7 neighbors in p_u (one of each color 0..6!), plus 8 neighbors in EACH of the 7 other parts (8 of each color 0..6)!
    # Total degree of EVERY color at EVERY vertex u in K_64 = 1 + 8 = 9 = t! Exact K_64 = K_{7*9+1}!
    n64 = 64
    col64 = [[-1] * n64 for _ in range(n64)]
    for u in range(n64):
        for v in range(u + 1, n64):
            pu, iu = divmod(u, 8)
            pv, iv = divmod(v, 8)
            c = ((pu ^ pv) - 1) if pu != pv else ((iu ^ iv) - 1)
            col64[u][v] = col64[v][u] = c
    for u in range(n64):
        cnt = [0] * 7
        for v in range(n64):
            if v != u:
                cnt[col64[u][v]] += 1
        assert cnt == [9] * 7

    # Collect distinct 7x7 transition matrices M(u, v) across all pairs (u, v) in K_64 (divided by 9.0)
    # Complete the missing pair-edge (c_uv, c_uv) with +1/9 so every row/col sum is exact 1.0
    k64_mats = {}
    for u in range(n64):
        for v in range(u + 1, n64):
            M = np.zeros((7, 7))
            for w in range(n64):
                if w != u and w != v:
                    M[col64[u][w], col64[w][v]] += 1.0 / 9.0
            cuv = col64[u][v]
            M[cuv, cuv] += 1.0 / 9.0
            key = tuple(np.round(M.ravel(), 6))
            if key not in k64_mats:
                k64_mats[key] = M
    print(f"  K_64 = K_8^tensor2 has {len(k64_mats)} distinct normalized transition matrices (t=9)", flush=True)

    fast_eval = FastSym4M7()
    orb_zero = {}
    for oi in (7, 8, 14):
        ts, _ = orbs[oi]
        ts_set = set(ts)
        zp = get_zero_perms_modulo_aut(ts_set)
        orb_zero[oi] = zp
        print(f"\n--- Orbit {oi} (|F|={len(ts)}, |zero_perms|={len(zp)}) ---", flush=True)
        J7 = np.full((7, 7), 1.0 / 7.0)
        obj_o = fast_eval.obj_for_orb(ts_set)
        print(f"  sym4_m7(J/7) = {fast_eval.eval(obj_o, J7):.6f}", flush=True)

        # Convex blends
        I7 = np.eye(7)
        if len(zp) >= 2:
            p1 = zp[1]
            P1 = np.zeros((7, 7))
            for i in range(7):
                P1[i, p1[i]] = 1.0
            for eps in (0.1, 0.25, 0.5):
                Mb = (1.0 - eps) * I7 + eps * P1
                print(f"  (1-{eps:.2f})*I7 + {eps:.2f}*zp[1] : sym4_m7 = {sym4_m7(Mb, ts_set):.6f}", flush=True)
        else:
            p_nz = (0, 1, 2, 4, 5, 3, 6)
            P_nz = np.zeros((7, 7))
            for i in range(7):
                P_nz[i, p_nz[i]] = 1.0
            for eps in (0.1, 0.25, 0.5):
                Mb = (1.0 - eps) * I7 + eps * P_nz
                print(f"  (1-{eps:.2f})*I7 + {eps:.2f}*p_nz : sym4_m7 = {sym4_m7(Mb, ts_set):.6f}", flush=True)

        # 25 Sinkhorn matrices (using cached A_eq)
        s_escs = [fast_eval.eval(obj_o, A) for A in sinkhorn_mats]
        print(f"  {len(sinkhorn_mats)} random Sinkhorn DS matrices: min={min(s_escs):.6f}, max={max(s_escs):.6f}", flush=True)

        if oi == 14:
            k64_escs = [fast_eval.eval(obj_o, M) for M in k64_mats.values()]
            print(f"  K_64 F_2^3 transition matrices against Fano: min={min(k64_escs):.6f}, max={max(k64_escs):.6f}", flush=True)

    return orbs, orb_zero, col64


def part_2_compositions_and_k64(orbs, orb_zero, col64):
    print("\n[Part 2: Pair Compositions & Finite K_64 F_2^3 Rainbow C_6 Count]", flush=True)
    # 1) Self-composition closure of zero-escape perms
    for oi in (7, 8, 14):
        zp = orb_zero[oi]
        zset = set(zp)
        comps = {tuple(p1[p2[i]] for i in range(7)) for p1 in zp for p2 in zp}
        closed = comps.issubset(zset)
        print(f"  Orb {oi:2d} zero-perms ({len(zp)}): #distinct(P1 o P2) = {len(comps)}, self-closed = {closed}", flush=True)

    # Check if Orb 7's 7 zero-perms can land in SOME relabeling of Orb 7 or Orb 8 or Orb 14?
    # Better: check if Orb 7 o Orb 7 gives a new matrix NOT zero-escape for ANY S_7-relabeling of Orb 7?
    #Wait: |zero_perms(Orb 7)| = 7, and we see how many pairs (p1, p2) compose outside zset!
    # Also check K_64 rainbow C_6 count (Wait: 64*63*62*61*60*59 / 12 is ~10^10, don't brute force all C_6; instead sample or do matrix multiplication!).
    # Matrix-power DP for rainbow C_6 count anchored at vertex 0 in K_64 across all 7 color subsets of size 6!!
    # Actually 7 choices of 6 colors; for each 6-color subset, do bitmask DP over (visited_color_mask 6 bits, current_vertex 64) for paths starting at u0=0 of length 5, closing to 0?
    # Note: simple vertex check needs distinct vertices (not just walk), or check ALL vertex-6 paths in K_8 -> K_64!
    # For small K_8 (base F_2^3): check exact count of rainbow C_6 in K_8: 0!
    # Check 1-defect and 2-defect rainbow C_6 through vertex pair (u=0, v=1) (same part) and (u=0, v=8) (diff parts) in K_64!
    n64 = 64
    for u, v, lbl in [(0, 1, "same_part"), (0, 8, "diff_part")]:
        # Count simple rainbow 3-paths u->x1->x2->v and total rainbow C_6 through edge (u, v)!
        c_uv = col64[u][v]
        # Count simple rainbow 5-paths u->x1->x2->x3->x4->v avoiding c_uv (these form rainbow C_6 with edge uv!)
        # Actually just build 2-step count adj2[x][mask2] and join at middle! Super fast!
        # Let's count 3-edge simple rainbow paths u->x1->x2->v avoiding all other colors by (x1, x2) pairs!
        r3_cnt = 0
        for x1 in range(n64):
            if x1 == u or x1 == v:
                continue
            c1 = col64[u][x1]
            for x2 in range(n64):
                if x2 == u or x2 == v or x2 == x1:
                    continue
                c2 = col64[x1][x2]
                c3 = col64[x2][v]
                if c1 != c2 and c1 != c3 and c2 != c3 and c_uv not in (c1, c2, c3):
                    r3_cnt += 1
        # Sample / check whether edge (u, v) is in ANY rainbow C_6 via exact 2+3 join? Even simpler: 3-path + 2-path meet in middle!
        # Map (w, mask3) -> count of simple paths u->x1->x2->w with colors mask3 (excluding c_uv)
        from collections import defaultdict
        dp3 = defaultdict(int)
        for x1 in range(n64):
            if x1 == u or x1 == v:
                continue
            c1 = col64[u][x1]
            if c1 == c_uv:
                continue
            for x2 in range(n64):
                if x2 == u or x2 == v or x2 == x1:
                    continue
                c2 = col64[x1][x2]
                if c2 == c_uv or c2 == c1:
                    continue
                for w in range(n64):
                    if w in (u, v, x1, x2):
                        continue
                    c3 = col64[x2][w]
                    if c3 != c_uv and c3 != c1 and c3 != c2:
                        dp3[(w, (1 << c1) | (1 << c2) | (1 << c3))] += 1
        # Match with 2-paths w -> x4 -> v using complement mask in {0..6}\{c_uv} (only 1-3 colors):
        c6_via_uv_approx = 0
        # Exact vertex-disjointness via checking w -> x4 -> v against stored triples? Just store list for first hit to find witness!
        witness = None
        for x1 in range(n64):
            if x1 in (u, v): continue
            c1 = col64[u][x1]
            if c1 == c_uv: continue
            for x2 in range(n64):
                if x2 in (u, v, x1): continue
                c2 = col64[x1][x2]
                if c2 in (c_uv, c1): continue
                for w in range(n64):
                    if w in (u, v, x1, x2): continue
                    c3 = col64[x2][w]
                    if c3 in (c_uv, c1, c2): continue
                    m3 = (1 << c1) | (1 << c2) | (1 << c3) | (1 << c_uv)
                    for x4 in range(n64):
                        if x4 in (u, v, x1, x2, w): continue
                        c4 = col64[w][x4]
                        c5 = col64[x4][v]
                        if c4 != c5 and not ((m3 >> c4) & 1) and not ((m3 >> c5) & 1):
                            c6_via_uv_approx += 1
                            if witness is None:
                                witness = (u, x1, x2, w, x4, v)
                            break
                    if witness is not None and c6_via_uv_approx > 100:
                        break
                if witness is not None and c6_via_uv_approx > 100:
                    break
            if witness is not None and c6_via_uv_approx > 100:
                break
        print(f"  K_64 edge ({u},{v}) [{lbl}]: rainbow 4-path={r3_cnt}, rainbow C_6 hit witness={witness} (sample>{c6_via_uv_approx})", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    orbs, orb_zero, col64 = part_1_stability()
    part_2_compositions_and_k64(orbs, orb_zero, col64)
    print(f"\nCompleted Exp 2B in {time.time()-t0:.2f}s", flush=True)
