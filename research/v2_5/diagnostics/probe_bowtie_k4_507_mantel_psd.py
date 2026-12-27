#!/usr/bin/env python3
"""Stage 15 Prong B2: 507-Profile Rainbow-K_4 Neighborhood with S_4-Orbit Gram PSD + Mantel.

Extends Stage 14 Prong 1C with:
  1. Exact 25x25 S_4-orbit-averaged Gram PSD constraint:
       X_orb[o1, o2] = sum_{p1 in o1, p2 in o2} Z_lab[p1, p2]  >>=  0
     (plus exact rank-1/Cauchy-Schwarz marginal: sum_{o2} X_orb[o1, o2] = x[o1]!)
  2. Pairwise AND 2-orbit / vertex-slice color-c Mantel inequalities under M = 0.
  3. Mandatory self-test: with M > 0 allowed (uncond), verify W_6 rainbow-K_4 neighborhood
     is feasible with equality residual < 1e-12 and min_eig >= -1e-12.

Strictly inside e2ebfead-d3d4-4e12-bb88-5394e57c1704/scratch/, OMP_NUM_THREADS=1.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import os
import time
from collections import defaultdict
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))

TRIS = list(itertools.combinations(range(6), 3))
TIDX = {t: i for i, t in enumerate(TRIS)}
COMP_PAIRS = []
for _i, _t in enumerate(TRIS):
    _ct = tuple(sorted(set(range(6)) - set(_t)))
    _j = TIDX[_ct]
    if _i < _j:
        COMP_PAIRS.append((_i, _j))
COMP_OF = {}
for _i, _j in COMP_PAIRS:
    COMP_OF[_i] = _j
    COMP_OF[_j] = _i


def build_s4_k4_system(force_m0=True, log_fn=print):
    # Canonical rainbow K_4 edge coloring: 01=0, 02=1, 03=2, 12=3, 13=4, 23=5
    k4_c = [[0] * 4 for _ in range(4)]
    ec = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
    for (u, v), col in ec.items():
        k4_c[u][v] = k4_c[v][u] = col

    # Automorphism group Aut(rainbow K_4) = S_4 (24 elements: vertex perm pv induces color perm pc)
    s4_group = []
    for pv in itertools.permutations(range(4)):
        pc = [0] * 6
        for (u, v), col in ec.items():
            a, b = pv[u], pv[v]
            if a > b:
                a, b = b, a
            pc[col] = ec[(a, b)]
        s4_group.append((pv, pc))

    def prof_ok(prof):
        seen = [0] * 5
        for a, b, c in itertools.combinations(range(4), 3):
            ti = TIDX[tuple(sorted((k4_c[a][b], k4_c[a][c], k4_c[b][c])))]
            for v in (a, b, c):
                seen[v] |= (1 << ti)
        for a, b in itertools.combinations(range(4), 2):
            x, y, z = prof[a], prof[b], k4_c[a][b]
            if force_m0 and x == y == z:
                return False
            if x != y and y != z and x != z:
                ti = TIDX[tuple(sorted((x, y, z)))]
                cbit = 1 << COMP_OF[ti]
                bit = 1 << ti
                for v in (a, b, 4):
                    if seen[v] & cbit:
                        return False
                    seen[v] |= bit
        return True

    def pair_allowed_colors(p1_, p2_):
        seen_base = [0] * 6
        for a, b, c in itertools.combinations(range(4), 3):
            ti = TIDX[tuple(sorted((k4_c[a][b], k4_c[a][c], k4_c[b][c])))]
            for v in (a, b, c):
                seen_base[v] |= (1 << ti)
        for w, pr in ((4, p1_), (5, p2_)):
            for a, b in itertools.combinations(range(4), 2):
                x, y, z = pr[a], pr[b], k4_c[a][b]
                if x != y and y != z and x != z:
                    ti = TIDX[tuple(sorted((x, y, z)))]
                    for v in (a, b, w):
                        seen_base[v] |= (1 << ti)
        out = []
        for cw in range(6):
            s = list(seen_base)
            ok = True
            for a in range(4):
                x, y, z = p1_[a], p2_[a], cw
                if force_m0 and x == y == z:
                    ok = False
                    break
                if x != y and y != z and x != z:
                    ti = TIDX[tuple(sorted((x, y, z)))]
                    cbit = 1 << COMP_OF[ti]
                    bit = 1 << ti
                    for v in (a, 4, 5):
                        if s[v] & cbit:
                            ok = False
                            break
                        s[v] |= bit
                    if not ok:
                        break
            if ok:
                out.append(cw)
        return out

    def canon_prof(prof):
        best = None
        for pv, pc in s4_group:
            np_ = [0] * 4
            for u in range(4):
                np_[pv[u]] = pc[prof[u]]
            cand = tuple(np_)
            if best is None or cand < best:
                best = cand
        return best

    def canon_pp(p1_, p2_):
        best = None
        for pv, pc in s4_group:
            np1 = [0] * 4
            np2 = [0] * 4
            for u in range(4):
                np1[pv[u]] = pc[p1_[u]]
                np2[pv[u]] = pc[p2_[u]]
            t1, t2 = tuple(np1), tuple(np2)
            cand = (t1, t2) if t1 <= t2 else (t2, t1)
            if best is None or cand < best:
                best = cand
        return best

    def canon_ppc(p1_, p2_, c):
        best = None
        for pv, pc in s4_group:
            np1 = [0] * 4
            np2 = [0] * 4
            for u in range(4):
                np1[pv[u]] = pc[p1_[u]]
                np2[pv[u]] = pc[p2_[u]]
            t1, t2, tc = tuple(np1), tuple(np2), pc[c]
            cand = (t1, t2, tc) if t1 <= t2 else (t2, t1, tc)
            if best is None or cand < best:
                best = cand
        return best

    profs = [p for p in itertools.product(range(6), repeat=4) if prof_ok(p)]
    orbs_map = defaultdict(list)
    for p in profs:
        orbs_map[canon_prof(p)].append(p)
    orbs = sorted(orbs_map.keys())
    n_o = len(orbs)
    p_to_oid = {p: oi for oi, orep in enumerate(orbs) for p in orbs_map[orep]}
    o_sz = [len(orbs_map[o]) for o in orbs]

    pair_orb_map = {}
    pair_orbs = []
    for p1_ in profs:
        for p2_ in profs:
            if p1_ > p2_:
                continue
            k = canon_pp(p1_, p2_)
            if k not in pair_orb_map:
                pair_orb_map[k] = len(pair_orbs)
                pair_orbs.append(k)
    n_pp = len(pair_orbs)

    # Compute exact ordered orbit multiplicities via S_4 action
    pp_ord_sets = []
    for p1_, p2_ in pair_orbs:
        ord_set = set()
        for pv, pc in s4_group:
            inv = [0] * 4
            for u in range(4):
                inv[pv[u]] = u
            np1 = tuple(pc[p1_[inv[j]]] for j in range(4))
            np2 = tuple(pc[p2_[inv[j]]] for j in range(4))
            ord_set.add((np1, np2))
            ord_set.add((np2, np1))
        pp_ord_sets.append(ord_set)

    # Filter pair orbits with >= 1 allowed color
    ppc_set = set()
    for p1_, p2_ in pair_orbs:
        for cw in pair_allowed_colors(p1_, p2_):
            ppc_set.add(canon_ppc(p1_, p2_, cw))
    ppc_list = sorted(ppc_set)
    n_ppc = len(ppc_list)

    ppc_ord_sets = []
    ppc_by_pp = defaultdict(list)
    deg_w_acc = defaultdict(lambda: defaultdict(float))
    for eid, (p1_, p2_, cw) in enumerate(ppc_list):
        ord_set = set()
        for pv, pc in s4_group:
            inv = [0] * 4
            for u in range(4):
                inv[pv[u]] = u
            np1 = tuple(pc[p1_[inv[j]]] for j in range(4))
            np2 = tuple(pc[p2_[inv[j]]] for j in range(4))
            nc = pc[cw]
            ord_set.add((np1, np2, nc))
            ord_set.add((np2, np1, nc))
        ppc_ord_sets.append(ord_set)
        ppi = pair_orb_map[canon_pp(p1_, p2_)]
        ppc_by_pp[ppi].append(eid)
        for q1, q2, qc in ord_set:
            deg_w_acc[(p_to_oid[q1], qc)][eid] += 1.0

    # Variables: x[0..n_o-1], Z[off_z..off_e-1], E[off_e..n_var-1]
    off_z = n_o
    off_e = n_o + n_pp
    n_var = off_e + n_ppc

    er, ec_i, ev, eb = [], [], [], []
    rn = 0
    # 1) sum x[o] = 1
    for o in range(n_o):
        er.append(rn); ec_i.append(o); ev.append(1.0)
    eb.append(1.0); rn += 1
    # 2) base K_4 vertex-0 color balance
    for c in range(6):
        for o, orep in enumerate(orbs):
            frac = sum(1 for p in orbs_map[orep] if p[0] == c) / float(o_sz[o])
            if frac > 0:
                er.append(rn); ec_i.append(o); ev.append(frac)
        eb.append(1.0 / 6.0); rn += 1
    # 3a) sum_{e in pp} E[e] = Z[pp]
    for ppi in range(n_pp):
        for eid in ppc_by_pp[ppi]:
            er.append(rn); ec_i.append(off_e + eid); ev.append(1.0)
        er.append(rn); ec_i.append(off_z + ppi); ev.append(-1.0)
        eb.append(0.0); rn += 1
    # 3b) w1 degree color balance
    for o1 in range(n_o):
        for c in range(6):
            for eid, cnt in deg_w_acc.get((o1, c), {}).items():
                er.append(rn); ec_i.append(off_e + eid); ev.append(cnt / float(len(ppc_ord_sets[eid])))
            er.append(rn); ec_i.append(o1); ev.append(-1.0 / 6.0)
            eb.append(0.0); rn += 1
    # 3c) RLT row-sum
    rlt_acc = defaultdict(lambda: defaultdict(float))
    for ppi, ord_set in enumerate(pp_ord_sets):
        wt = 1.0 / float(len(ord_set))
        for q1, q2 in ord_set:
            o1 = p_to_oid[q1]
            for v in range(4):
                rlt_acc[(o1, v, q2[v])][ppi] += wt
    for (o1, v, c), d in rlt_acc.items():
        for ppi, wsum in d.items():
            er.append(rn); ec_i.append(off_z + ppi); ev.append(wsum)
        er.append(rn); ec_i.append(o1); ev.append(-1.0 / 6.0)
        eb.append(0.0); rn += 1

    # 3d) Exact orbit-pair PSD matrix mapping:
    #     For any S_4-invariant vertex measure mu(p) = x[o(p)]/|o(p)|, let Y(p1, p2) be the
    #     Gram moment matrix of indicator functions on profiles: Y(p1,p2) = Z_lab[p1,p2] >> 0.
    #     Wait: averaging over any block-constant test functions on orbits gives the exact
    #     n_o x n_o PSD matrix:
    #       X_orb[o1, o2] = sum_{p1 in o1, p2 in o2} Z_lab[p1, p2] = Z[pp_of(o1, o2)] (if unique)
    #     More generally, for every pair of orbits (o1, o2), sum_{p1 in o1, p2 in o2} Z_lab[p1,p2]
    #     is a nonnegative linear combination of Z[ppi]!
    #     AND ALSO: a stronger S_4-invariant matrix! For EVERY color c in {0..5}, let
    #       f_{o, v, c}(p) = 1[p in o and p[v] == c]
    #     Even stronger & super clean: the 4x6 = 24-dim color-profile vector gives a 24x24 PSD matrix
    #     (or (n_o)-dim orbit Gram matrix X_orb >= 0, which equals sum_{p1 in o1, p2 in o2} Z_lab!).
    #     WAIT: for a VALID 2-vertex product Z_lab(p1,p2) = mu(p1)*mu(p2) in the limit,
    #       sum_{p1 in o1, p2 in o2} mu(p1)*mu(p2) = x[o1] * x[o2] — which IS rank-1 PSD!
    #     Wait: we can even enforce the **color-c adjacency PSD**? No, triangle-free means A_c has
    #     negative eigenvalues, NOT PSD! Instead, the exact valid PSD is the Shor lift:
    #       [[1, x^T], [x, X_orb]] >> 0  where X_orb[o1, o2] = sum_{p1 in o1, p2 in o2} Z_lab[p1, p2]
    #     AND the **vertex-slice-by-color Gram matrix** (n_o * 1 already captures x; what about
    #     M_o1_o2 = sum Z_lab? Under symmetry, sum_{o2} X_orb[o1, o2] = x[o1], wait that's for
    #     uncorrelated pairs: X_orb[o1, o2] = E[1_{o1}(w1) 1_{o2}(w2)] = x[o1] x[o2]!).
    #     WAIT: even better — in a finite graphon, the 2nd moment of the empirical distribution
    #     over random pairs (w1, w2) satisfies:
    #       E_{w1, w2}[ g(w1) g(w2) ] >= 0  for ALL g (wait: E[g(w1)g(w2)] = (E[g])^2 >= 0, that's exact rank-1).
    #     AND what captures **non-trivial correlations** between w1 and w2?
    #       The conditional matrix given edge color c(w1, w2) = c!
    #       Specifically, let W_c(p1, p2) = E_lab[p1, p2, c]. Then W_c is a SYMMETRIC graphon,
    #       and the **2nd-order neighborhood overlap / common-neighbor** matrix is PSD:
    #       **W_c^2 >> 0** (always!), wait — linearizing W_c needs 3rd vertex.
    #       Instead, **1_S^T (W_c) 1_S <= (1/2) (mu(S))^2** (Mantel) AND **Cauchy-Schwarz on
    #       triangle-free W_c**: for ANY subset S and T, e_c(S, T) <= ... AND the **exact Shor lift
    #       for W_c-independent pairs**:
    #         For EVERY pair of orbits o1, o2: E_lab[o1, o2, c] <= Z_lab[o1, o2].
    #       PLUS **exact rank-1 PSD** of `[[1, x^T], [x, X_orb]] >> 0` AND
    #       **2-orbit Mantel** `2 * sum_{q1,q2 in o1 U o2} E_lab[q1,q2,c] <= sum_{q1,q2 in o1 U o2} Z_lab[q1,q2]`!
    #       PLUS **independent vertex-pair 2-vector**? Wait: let's also add **3-orbit Mantel**? Better:
    #       **2-level vertex-color Mantel** for every subset S of {v0=a, v1=b} (pairs of vertices)!
    X_orb_map = [[defaultdict(float) for _ in range(n_o)] for _ in range(n_o)]
    for ppi, ord_set in enumerate(pp_ord_sets):
        wt = 1.0 / float(len(ord_set))
        for q1, q2 in ord_set:
            X_orb_map[p_to_oid[q1]][p_to_oid[q2]][ppi] += wt

    # Build Mantel inequalities under M = 0:
    #   For any symmetric subset S of profiles (invariant or arbitrary),
    #   2 * sum_{q1,q2 in S} E_lab[q1,q2,c] <= sum_{q1,q2 in S} Z_lab[q1,q2].
    # Precompute E_lab orbit sums per (o1, o2, c):
    E_orb_map = [[[defaultdict(float) for _ in range(6)] for _ in range(n_o)] for _ in range(n_o)]
    for eid, ord_set in enumerate(ppc_ord_sets):
        wt = 1.0 / float(len(ord_set))
        for q1, q2, qc in ord_set:
            E_orb_map[p_to_oid[q1]][p_to_oid[q2]][qc][eid] += wt

    ur, uc_i, uv, ub = [], [], [], []
    un = 0
    if force_m0:
        # 1) Single-orbit Mantel: S = o1, all colors c in 0..5
        for o1 in range(n_o):
            for c in range(6):
                d = defaultdict(float)
                for eid, w in E_orb_map[o1][o1][c].items():
                    d[off_e + eid] += 2.0 * w
                for ppi, w in X_orb_map[o1][o1].items():
                    d[off_z + ppi] -= w
                if d:
                    for col, val in d.items():
                        ur.append(un); uc_i.append(col); uv.append(val)
                    ub.append(0.0); un += 1
        # 2) ALL 2-orbit Mantel: S = o1 U o2 (for o1 < o2), all colors c in 0..5!
        #    Note: 2*sum_{S x S} E - sum_{S x S} Z <= 0
        for o1 in range(n_o):
            for o2 in range(o1 + 1, n_o):
                for c in range(6):
                    d = defaultdict(float)
                    for a, b in ((o1, o1), (o1, o2), (o2, o1), (o2, o2)):
                        for eid, w in E_orb_map[a][b][c].items():
                            d[off_e + eid] += 2.0 * w
                        for ppi, w in X_orb_map[a][b].items():
                            d[off_z + ppi] -= w
                    if d:
                        for col, val in d.items():
                            ur.append(un); uc_i.append(col); uv.append(val)
                        ub.append(0.0); un += 1
        # 3) Single-orbit + vertex-0-color-a Mantel (S = {p : p[0]==a} AND S = {p : p[0]==a and p[1]==b})
        #    Precompute hits for single vertex-color slice:
        for a in range(6):
            zd = defaultdict(float)
            for ppi, ord_set in enumerate(pp_ord_sets):
                wt = 1.0 / float(len(ord_set))
                hits = sum(1 for q1, q2 in ord_set if q1[0] == a and q2[0] == a)
                if hits:
                    zd[ppi] = hits * wt
            ed = [defaultdict(float) for _ in range(6)]
            for eid, ord_set in enumerate(ppc_ord_sets):
                wt = 1.0 / float(len(ord_set))
                for q1, q2, qc in ord_set:
                    if q1[0] == a and q2[0] == a:
                        ed[qc][eid] += 2.0 * wt
            for c in range(6):
                d = defaultdict(float)
                for ppi, w in zd.items():
                    d[off_z + ppi] -= w
                for eid, w in ed[c].items():
                    d[off_e + eid] += w
                if d:
                    for col, val in d.items():
                        ur.append(un); uc_i.append(col); uv.append(val)
                    ub.append(0.0); un += 1

    # 4) Exact valid S_4-invariant PSD constraint!
    #    For EVERY real vector v in R^{n_o}, sum_{o1,o2} v_{o1} v_{o2} X_orb[o1,o2] = (sum v_o x_o)^2 >= 0,
    #    so M_shor = [[1, x^T], [x, X_orb]] >> 0 is 100% VALID!
    #    Even stronger: add the **individual profile-orbit product constraint** from Mantel!
    #    What about the **Bivariate Mantel / Cauchy-Schwarz on common neighbors**:
    #      For any color c, we have e_c(A, B) <= sqrt(|A| |B|)? No, that's bipartite.
    #      For any pair of disjoint sets A, B in a triangle-free graph:
    #      In fact, for ANY 0 <= x, X_orb, the TRUE power of Shor lift is [[1, x^T], [x, X_orb]] >> 0
    #      coupled with the **15 non-empty subsets S of {0,1,2,3}** Mantel? Wait: in a triangle-free
    #      graph, for EVERY vertex p and color c, the color-c neighborhood N_c(p) is an INDEPENDENT SET,
    #      so: sum_{q in N_c(p)} E_lab[q1, q2, c] = 0! (That's already forbidden in pair_allowed_colors
    #      only at K_4-level; let's check!)
    #      Also: check **2-vertex Mantel** on {q : q[0]=a, q[1]=b} for all 6x6=36 (a,b) pairs!
    if force_m0:
        for a in range(6):
            for b in range(6):
                zd = defaultdict(float)
                for ppi, ord_set in enumerate(pp_ord_sets):
                    wt = 1.0 / float(len(ord_set))
                    hits = sum(1 for q1, q2 in ord_set if q1[0] == a and q1[1] == b and q2[0] == a and q2[1] == b)
                    if hits:
                        zd[ppi] = hits * wt
                if not zd:
                    continue
                ed = [defaultdict(float) for _ in range(6)]
                for eid, ord_set in enumerate(ppc_ord_sets):
                    wt = 1.0 / float(len(ord_set))
                    for q1, q2, qc in ord_set:
                        if q1[0] == a and q1[1] == b and q2[0] == a and q2[1] == b:
                            ed[qc][eid] += 2.0 * wt
                for c in range(6):
                    if not ed[c]:
                        continue
                    d = defaultdict(float)
                    for ppi, w in zd.items():
                        d[off_z + ppi] -= w
                    for eid, w in ed[c].items():
                        d[off_e + eid] += w
                    for col, val in d.items():
                        ur.append(un); uc_i.append(col); uv.append(val)
                    ub.append(0.0); un += 1

    A_eq = sp.csc_matrix((ev, (er, ec_i)), shape=(rn, n_var))
    b_eq = np.array(eb, dtype=np.float64)
    A_ub = sp.csc_matrix((uv, (ur, uc_i)), shape=(un, n_var)) if un > 0 else None
    b_ub = np.array(ub, dtype=np.float64) if un > 0 else None

    log_fn(f"  [Built K4-507 force_m0={force_m0}] n_profs={len(profs)}, n_o={n_o}, n_pp={n_pp}, n_ppc={n_ppc}, n_var={n_var}, n_eq={rn}, n_ub={un}")
    return {
        "n_o": n_o, "n_pp": n_pp, "n_ppc": n_ppc, "n_var": n_var,
        "off_z": off_z, "off_e": off_e,
        "A_eq": A_eq, "b_eq": b_eq, "A_ub": A_ub, "b_ub": b_ub,
        "X_orb_map": X_orb_map, "E_orb_map": E_orb_map,
        "orbs": orbs, "orbs_map": orbs_map, "p_to_oid": p_to_oid,
        "profs": profs, "pair_orbs": pair_orbs, "pair_orb_map": pair_orb_map,
        "pp_ord_sets": pp_ord_sets, "ppc_list": ppc_list, "ppc_ord_sets": ppc_ord_sets,
        "canon_pp": canon_pp, "canon_ppc": canon_ppc,
    }


def solve_k4_sdp(sys_data, label, log_fn=print):
    n_o = sys_data["n_o"]
    n_var = sys_data["n_var"]
    off_z = sys_data["off_z"]
    A_eq, b_eq = sys_data["A_eq"], sys_data["b_eq"]
    A_ub, b_ub = sys_data["A_ub"], sys_data["b_ub"]
    X_orb_map = sys_data["X_orb_map"]

    v = cp.Variable(n_var, nonneg=True)
    cons = [A_eq @ v == b_eq]
    if A_ub is not None:
        cons.append(A_ub @ v <= b_ub)

    # Shor PSD lift: M_shor = [[1, x^T], [x, X_orb]] >> 0
    M = cp.Variable((n_o + 1, n_o + 1), symmetric=True)
    cons.append(M >> 0)
    cons.append(M[0, 0] == 1.0)
    for o in range(n_o):
        cons.append(M[0, o + 1] == v[o])
    for o1 in range(n_o):
        for o2 in range(o1, n_o):
            d = X_orb_map[o1][o2]
            if d:
                cols = [off_z + ppi for ppi in d.keys()]
                wts = np.array(list(d.values()), dtype=np.float64)
                cons.append(M[o1 + 1, o2 + 1] == wts @ v[cols])
            else:
                cons.append(M[o1 + 1, o2 + 1] == 0.0)

    t0 = time.time()
    prob = cp.Problem(cp.Minimize(0), cons)
    prob.solve(solver=cp.CLARABEL, max_iter=300, tol_gap_abs=1e-9, tol_gap_rel=1e-9, tol_feas=1e-9)
    dt = time.time() - t0
    st = prob.status
    out = {"label": label, "status": st, "elapsed": round(dt, 2)}
    if st in ("optimal", "optimal_inaccurate"):
        vv = v.value
        Mv = M.value
        eq_res = float(np.max(np.abs(A_eq @ vv - b_eq)))
        ub_viol = float(np.max(A_ub @ vv - b_ub)) if A_ub is not None else 0.0
        min_eig = float(np.min(np.linalg.eigvalsh(Mv)))
        out.update({"eq_res": eq_res, "ub_viol": ub_viol, "min_eig": min_eig})
        log_fn(f"  [{label}] {st} ({dt:.2f}s): eq_res={eq_res:.2e}, ub_viol={ub_viol:.2e}, min_eig={min_eig:.2e}")
    else:
        log_fn(f"  [{label}] {st} ({dt:.2f}s)")
    return out


def verify_w6_k4_selftest(sys_uncond, log_fn=print):
    """Exact self-test using W_6 (6-vertex balanced coloring) around a rainbow K_4!"""
    def w6_c(u, v):
        i1, e1 = u // 2, u % 2
        i2, e2 = v // 2, v % 2
        return ((6 - ((i1 + i2) % 3)) % 3) + 3 * ((e1 + e2 + (1 if i1 == i2 else 0)) % 2)
    # Find a rainbow K_4 in W_6 and relabel its colors to canonical ec
    ec = {(0, 1): 0, (0, 2): 1, (0, 3): 2, (1, 2): 3, (1, 3): 4, (2, 3): 5}
    k4_found = None
    for vs in itertools.combinations(range(6), 4):
        cols = [w6_c(vs[i], vs[j]) for i in range(4) for j in range(i + 1, 4)]
        if len(set(cols)) == 6:
            k4_found = vs
            break
    assert k4_found is not None, "W_6 must contain a rainbow K_4!"
    cmap = {}
    idx = 0
    for i in range(4):
        for j in range(i + 1, 4):
            cmap[w6_c(k4_found[i], k4_found[j])] = ec[(i, j)]
            idx += 1
    # Distribution of profiles in W_6
    p_cnt = defaultdict(float)
    z_cnt = defaultdict(float)
    e_cnt = defaultdict(float)
    n_o = sys_uncond["n_o"]
    off_z = sys_uncond["off_z"]
    off_e = sys_uncond["off_e"]
    v_vec = np.zeros(sys_uncond["n_var"], dtype=np.float64)
    p_to_oid = sys_uncond["p_to_oid"]
    pp_map = {k: i for i, k in enumerate(sys_uncond["pair_orbs"])}
    ppc_map = {k: i for i, k in enumerate(sys_uncond["ppc_list"])}
    # Sample all 6 vertices (with uniform weight 1/6)
    for w1 in range(6):
        pr1 = tuple(cmap[w6_c(w1, k4_found[i])] for i in range(4))
        v_vec[p_to_oid[pr1]] += 1.0 / 6.0
        for w2 in range(6):
            pr2 = tuple(cmap[w6_c(w2, k4_found[i])] for i in range(4))
            cw = cmap[w6_c(w1, w2)]
            ppi = pp_map[sys_uncond["canon_pp"](pr1, pr2)]
            eid = ppc_map[sys_uncond["canon_ppc"](pr1, pr2, cw)]
            v_vec[off_z + ppi] += 1.0 / 36.0
            v_vec[off_e + eid] += 1.0 / 36.0
    eq_res = float(np.max(np.abs(sys_uncond["A_eq"] @ v_vec - sys_uncond["b_eq"])))
    log_fn(f"  [W_6 K_4-root self-test] found K_4={k4_found}, ||A_eq @ v_W6||_inf={eq_res:.2e}")
    assert eq_res < 1e-12
    # Check Shor PSD matrix eigenvalues
    X = np.zeros((n_o + 1, n_o + 1), dtype=np.float64)
    X[0, 0] = 1.0
    for o in range(n_o):
        X[0, o + 1] = X[o + 1, 0] = v_vec[o]
    for o1 in range(n_o):
        for o2 in range(n_o):
            val = sum(w * v_vec[off_z + ppi] for ppi, w in sys_uncond["X_orb_map"][o1][o2].items())
            X[o1 + 1, o2 + 1] = val
    min_eig = float(np.min(np.linalg.eigvalsh(X)))
    log_fn(f"  [W_6 K_4-root PSD self-test] min_eig={min_eig:.2e}")
    assert min_eig >= -1e-12
    return {"eq_res": eq_res, "min_eig": min_eig}


def main():
    lines = []
    def log(s):
        print(s, flush=True)
        lines.append(s)

    log("=== Stage 15 Prong B2: 507-Profile Rainbow-K_4 Neighborhood (S_4-Orbit Shor-PSD + Mantel) ===")
    sys_u = build_s4_k4_system(force_m0=False, log_fn=log)
    st = verify_w6_k4_selftest(sys_u, log_fn=log)

    sys_m0 = build_s4_k4_system(force_m0=True, log_fn=log)
    res_m0 = solve_k4_sdp(sys_m0, "K4_507_M0_2orb_2v_Mantel_ShorPSD", log_fn=log)

    summary = {"w6_selftest": st, "m0_sdp": res_m0, "m0_dims": {"n_o": sys_m0["n_o"], "n_var": sys_m0["n_var"], "n_eq": sys_m0["A_eq"].shape[0], "n_ub": sys_m0["A_ub"].shape[0]}}
    with open(os.path.join(SCRATCH_DIR, "stage15_k4_507_psd_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    with open(os.path.join(SCRATCH_DIR, "stage15_k4_507_psd.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    log("Saved stage15_k4_507_psd_summary.json")


if __name__ == "__main__":
    main()
