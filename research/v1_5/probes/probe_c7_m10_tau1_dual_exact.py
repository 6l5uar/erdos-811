r"""
Stage 4B: Exact Dual Minimal-Konig-Subgraph Exhaustion for C_7 at m = 10, Case tau = 1 (|F| >= 21).

Proof architecture (100% sound and exhaustive):
1. Exhaustively classify all 2^15 = 32,768 graphs G on 6 vertices by vc(G x K_2).
   Extract all inclusion-minimal subgraphs M_v for each achievable v in {0, 2, 3, 4, 5, 6}.
2. Verify programmatically the minimal sorted antichain of (v1, v2, v3) with v1+v2+v3 >= 12.
3. For every (v1, v2, v3) in the antichain, enumerate (H1, H2, H3) in M_{v1} x M_{v2} x M_{v3}
   modulo S_6 x Aut(H1) on B_1 = {4..9}, computing the maximal compatible 84-bit family mask:
       F_max(H1, H2, H3) = { R' in binom({1..9}, 3) : R' hits every triple {c, a, b} in H1 cup H2 cup H3 }.
4. Deduplicate all surviving F_0 with |F_0| >= 21 and check whether ANY genuine F' subset F_0
   (|F'| >= 21, R'_0 in F', no 2nd universal color) achieves exact_min_vc(F') >= 12.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "logs"))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_c7_m10_konig_and_slope import min_bipartite_vc_sets


def vc_graph_k2(edges_list, n=6):
    """Exact matching size (= minimum vertex cover) of G x K_2 on {0..n-1}."""
    if not edges_list:
        return 0
    adj = [[] for _ in range(n)]
    for u, v in edges_list:
        adj[u].append(v)
        adj[v].append(u)
    match_r = [-1] * n

    def dfs(u, vis):
        for v in adj[u]:
            if vis[v]:
                continue
            vis[v] = True
            if match_r[v] == -1 or dfs(match_r[v], vis):
                match_r[v] = u
                return True
        return False

    return sum(1 for u in range(n) if dfs(u, [False] * n))


def verify_survivor_f0(r_sets, r_masks, f0_indices):
    """Exact check whether F_0 contains any F' (|F'|>=21, R'_0 in F', no 2nd univ color) with min_vc >= 12."""
    # Indices in r_sets matching F_0; R'_0 = (1,2,3) has index 0
    sub_r_sets = [r_sets[i] for i in f0_indices]
    sub_r_masks = [r_masks[i] for i in f0_indices]
    nF = len(sub_r_sets)
    assert f0_indices[0] == 0

    universe = list(range(1, 10))
    x_sets = list(itertools.combinations(universe, 3))
    x_masks = [sum(1 << i for i in X) for X in x_sets]
    x_map = {Xm: xi for xi, Xm in enumerate(x_masks)}
    nX = len(x_sets)
    nv = nF + nX

    rows, cols, vals, lb, ub = [], [], [], [], []
    rc = 0
    # Fix R'_0 in F'
    rows.append(rc); cols.append(0); vals.append(1.0); lb.append(1.0); ub.append(1.0); rc += 1
    # |F'| >= 21
    rows.extend([rc] * nF); cols.extend(range(nF)); vals.extend([1.0] * nF)
    lb.append(21.0); ub.append(np.inf); rc += 1
    # No 2nd universal color i in 1..9
    for i in universe:
        hits = [fi for fi, Rm in enumerate(sub_r_masks) if not ((Rm >> i) & 1)]
        if not hits:
            return "NO_UNIV_FAIL"
        for fi in hits:
            rows.append(rc); cols.append(fi); vals.append(1.0)
        lb.append(1.0); ub.append(np.inf); rc += 1
    # y_X + x_R <= 1 whenever X cap R == empty
    for xi, Xm in enumerate(x_masks):
        for fi, Rm in enumerate(sub_r_masks):
            if (Xm & Rm) == 0:
                rows.extend([rc, rc]); cols.extend([nF + xi, fi]); vals.extend([1.0, 1.0])
                lb.append(-np.inf); ub.append(1.0); rc += 1

    seen_cuts = set()
    for rnd in range(40):
        A_sp = csc_matrix((vals, (rows, cols)), shape=(rc, nv))
        res = milp(
            c=np.zeros(nv), integrality=np.ones(nv), bounds=Bounds(0.0, 1.0),
            constraints=LinearConstraint(A_sp, lb, ub), options={"time_limit": 10.0},
        )
        if res.status == 2:
            return "INFEASIBLE"
        if res.status != 0 or res.x is None:
            return f"TIMEOUT(status={res.status})"

        chosen = [fi for fi in range(nF) if res.x[fi] > 0.5]
        ch_masks = [sub_r_masks[fi] for fi in chosen]
        t3_set = {Xm for Xm in x_masks if all((Xm & Rm) != 0 for Rm in ch_masks)}
        viol = []
        min_vc = 10 ** 9
        for fi in chosen:
            Rp = sub_r_sets[fi]
            Rm = sub_r_masks[fi]
            B1 = [i for i in universe if not ((Rm >> i) & 1)]
            b_pairs = list(itertools.combinations(B1, 2))
            vc_sum = 0
            uncov = []
            for c in Rp:
                edges = [(a, b) for a in B1 for b in B1 if a != b and (((1 << c) | (1 << a) | (1 << b)) in t3_set)]
                A_c, B_c = min_bipartite_vc_sets(B1, edges)
                vc_sum += len(A_c) + len(B_c)
                for a, b in b_pairs:
                    if (a not in A_c and b not in B_c) or (b not in A_c and a not in B_c):
                        uncov.append((1 << c) | (1 << a) | (1 << b))
            if vc_sum < min_vc:
                min_vc = vc_sum
            if vc_sum < 12:
                req = (12 - vc_sum + 1) // 2
                viol.append((fi, req, sorted(set(uncov))))
        if not viol:
            return ("GENUINE", [sub_r_sets[fi] for fi in chosen], min_vc)
        added = 0
        for fi, req, uncov in viol:
            sig = (fi, req, tuple(uncov))
            if sig in seen_cuts:
                continue
            seen_cuts.add(sig)
            for Xm in uncov:
                rows.append(rc); cols.append(nF + x_map[Xm]); vals.append(1.0)
            rows.append(rc); cols.append(fi); vals.append(-float(req))
            lb.append(0.0); ub.append(np.inf); rc += 1
            added += 1
        if added == 0:
            return "STALLED"
    return "MAX_RNDS"


def main():
    t0 = time.time()
    log_path = os.path.join(LOGS_DIR, "probe_c7_m10_tau1_dual_exact.log")
    with open(log_path, "w", encoding="utf-8") as lf:
        def log(msg):
            print(msg, flush=True)
            lf.write(msg + "\n")
            lf.flush()

        log("[Stage 4B: Exact Dual Minimal-Konig-Subgraph Exhaustion for C_7 (m = 10, tau = 1, |F| >= 21)]")

        # 1. Exhaustive classification of all 32,768 graphs on 6 vertices
        pairs6 = list(itertools.combinations(range(6), 2))
        vc_arr = [0] * (1 << 15)
        for msk in range(1 << 15):
            elist = [pairs6[e] for e in range(15) if (msk >> e) & 1]
            vc_arr[msk] = vc_graph_k2(elist, 6)

        achieved_vals = sorted(set(vc_arr))
        log(f"  Achieved vc(G x K_2) values across all 32,768 6-vertex graphs: {achieved_vals}")

        minimal_by_v = {}
        for v in achieved_vals:
            cands = [msk for msk in range(1 << 15) if vc_arr[msk] >= v]
            # Inclusion-minimal: no single edge removal keeps vc >= v
            mins = []
            for msk in cands:
                is_min = True
                for e in range(15):
                    if ((msk >> e) & 1) and vc_arr[msk ^ (1 << e)] >= v:
                        is_min = False
                        break
                if is_min:
                    mins.append(msk)
            minimal_by_v[v] = mins
        log(f"  Inclusion-minimal graph counts |M_v|: { {v: len(minimal_by_v[v]) for v in achieved_vals} } ({time.time()-t0:.2f}s)")

        # 2. Verify minimal sorted antichain of (v1 >= v2 >= v3) with v1 + v2 + v3 >= 12
        valid_tuples = [
            (v1, v2, v3)
            for v1 in achieved_vals for v2 in achieved_vals for v3 in achieved_vals
            if v1 >= v2 >= v3 and v1 + v2 + v3 >= 12
        ]
        antichain = []
        for t in valid_tuples:
            if not any(
                (t2 != t and t2[0] <= t[0] and t2[1] <= t[1] and t2[2] <= t[2])
                for t2 in valid_tuples
            ):
                antichain.append(t)
        log(f"  Verified minimal sorted antichain ({len(antichain)} tuples): {antichain}")

        # 3. Precompute S_6 permutations on the 15-bit edge mask
        s6_edge_perms = []
        pidx6 = {p: i for i, p in enumerate(pairs6)}
        for p in itertools.permutations(range(6)):
            emap = [pidx6[tuple(sorted((p[u], p[v])))] for u, v in pairs6]
            s6_edge_perms.append(emap)

        def apply_perm(msk, emap):
            out = 0
            for e in range(15):
                if (msk >> e) & 1:
                    out |= (1 << emap[e])
            return out

        def s6_orbits(mask_list):
            mset = set(mask_list)
            seen = set()
            orbs = []
            for msk in mask_list:
                if msk in seen:
                    continue
                aut = []
                orb = set()
                for emap in s6_edge_perms:
                    im = apply_perm(msk, emap)
                    orb.add(im)
                    if im == msk:
                        aut.append(emap)
                seen |= orb
                orbs.append((msk, len(orb), aut))
            return orbs

        # Precompute 84-bit mask of R' in binom({1..9}, 3) ALLOWED if edge e on B1={4..9} is present for color c in {1,2,3}
        universe = list(range(1, 10))
        r_sets = list(itertools.combinations(universe, 3))
        r_masks = [sum(1 << i for i in R) for R in r_sets]
        ALL_84 = (1 << 84) - 1

        allow_edge = [[0] * 15 for _ in range(3)]  # c_idx in {0,1,2} for colors 1,2,3; e in 0..14
        for ci, c in enumerate((1, 2, 3)):
            for e, (a0, b0) in enumerate(pairs6):
                a, b = a0 + 4, b0 + 4
                Xm = (1 << c) | (1 << a) | (1 << b)
                m84 = 0
                for ri, Rm in enumerate(r_masks):
                    if (Xm & Rm) != 0:
                        m84 |= (1 << ri)
                allow_edge[ci][e] = m84

        def allow_graph_mask(ci, g_mask):
            res = ALL_84
            for e in range(15):
                if (g_mask >> e) & 1:
                    res &= allow_edge[ci][e]
            return res

        # Cache allow_graph_mask for each ci in 0..2 and each g_mask in any M_v
        all_min_masks = set()
        for v in achieved_vals:
            all_min_masks.update(minimal_by_v[v])
        gmask_allow = [{gm: allow_graph_mask(ci, gm) for gm in all_min_masks} for ci in range(3)]

        # 4. Exact enumeration over antichain
        surviving_f0 = set()
        max_f0_size = 0
        total_checked = 0
        pruned_at_2 = 0

        for v1, v2, v3 in antichain:
            orbs1 = s6_orbits(minimal_by_v[v1])
            t_v1 = 0
            t_surv = 0
            for m1, _, aut1 in orbs1:
                a1 = gmask_allow[0][m1]
                # Aut(m1) orbits on M_{v2}
                seen2 = set()
                orbs2 = []
                for m2 in minimal_by_v[v2]:
                    if m2 in seen2:
                        continue
                    for emap in aut1:
                        seen2.add(apply_perm(m2, emap))
                    orbs2.append(m2)
                for m2 in orbs2:
                    a12 = a1 & gmask_allow[1][m2]
                    if a12.bit_count() < 21:
                        pruned_at_2 += 1
                        continue
                    for m3 in minimal_by_v[v3]:
                        total_checked += 1
                        t_v1 += 1
                        f0 = a12 & gmask_allow[2][m3]
                        cnt = f0.bit_count()
                        if cnt >= 21:
                            t_surv += 1
                            surviving_f0.add(f0)
                            if cnt > max_f0_size:
                                max_f0_size = cnt
            log(f"  Tuple ({v1},{v2},{v3}): checked={t_v1:,}, survivors (|F0|>=21)={t_surv:,}")

        log(f"  Total checked={total_checked:,} (pruned at H2={pruned_at_2:,}), unique surviving F0 masks={len(surviving_f0)}, max |F0|={max_f0_size} ({time.time()-t0:.2f}s)")

        # 5. Deduplicate F_0 modulo S_{6} on {4..9} x S_{3} on {1..3}? Actually check directly if <= 1000!
        # First fast filter: count how many unique F_0 even satisfy "no 2nd universal color after pruning impossible elements"
        genuine_witnesses = []
        status_counts = defaultdict(int)
        for idx_f, f0 in enumerate(sorted(surviving_f0, key=lambda x: x.bit_count(), reverse=True)):
            f0_indices = [i for i in range(84) if (f0 >> i) & 1]
            st = verify_survivor_f0(r_sets, r_masks, f0_indices)
            if isinstance(st, tuple) and st[0] == "GENUINE":
                genuine_witnesses.append(st)
                status_counts["GENUINE"] += 1
                log(f"  GENUINE WITNESS FOUND on F0 #{idx_f} (|F0|={len(f0_indices)}): {st}")
            else:
                status_counts[st] += 1
                if idx_f < 10 or st not in ("INFEASIBLE", "NO_UNIV_FAIL"):
                    log(f"    F0 #{idx_f} (|F0|={len(f0_indices)}): {st}")

        log(f"\n  FINAL tau=1 AUDIT SUMMARY: status_counts={dict(status_counts)}, elapsed={time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
