r"""
Probe 1A: Core6_222224 (K_3 . C_4, m = 7) Single-Vertex Directed Birkhoff B&B / MILP.

At a fixed vertex u, M_e(u)[a, b] is the asymptotic normalized count of ordered (x, y)
with c(u, x) = e, c(u, y) = a, c(x, y) = b.
If A(u) is the set of triples T in binom([7], 3) with positive rainbow triangle weight at u,
then for every e in [7] and every P in supp(M_e(u)):
  - Any triple in RM_MASK[e, P] must be in A(u),
  - Any triple in C4_MASK[P] (rainbow C_4 on [7] \ T using z with c(u, z) = e) cannot be in A(u).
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
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix, vstack as sp_vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)

from phase8_k3c4_m7_cert_build import (
    CANON_SETS,
    PAIRS,
    PERMS,
    P_IDX,
    TRIPLES,
    T_IDX,
    ctype,
    get_c4_mask,
    get_rain_mask,
)

NT = len(TRIPLES)


def canon_triple_set(triples_list):
    """Canonicalize a small triple hypergraph under S_7 (by vertex degrees first)."""
    degs = [0] * 7
    for a, b, c in triples_list:
        degs[a] += 1
        degs[b] += 1
        degs[c] += 1
    d_groups = defaultdict(list)
    for v, d in enumerate(degs):
        d_groups[d].append(v)
    groups = [d_groups[d] for d in sorted(d_groups)]
    offsets = []
    cur = 0
    for g in groups:
        offsets.append(cur)
        cur += len(g)
    best = None
    for prod_p in itertools.product(*(itertools.permutations(g) for g in groups)):
        perm = [0] * 7
        for off, gp in zip(offsets, prod_p):
            for idx_v, ov in enumerate(gp):
                perm[ov] = off + idx_v
        img = tuple(sorted(tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in triples_list))
        if best is None or img < best:
            best = img
    return best, tuple(sorted(degs, reverse=True))


def main():
    t0 = time.time()
    nP = len(PERMS)
    print(f"[Probe 1A: Core6_222224 Single-Vertex Directed Birkhoff Model ({nP} perms)]", flush=True)

    c4_all = np.array([get_c4_mask(P) for P in PERMS], dtype=np.int64)
    rm_all = np.array([[get_rain_mask(P, e) for P in PERMS] for e in range(7)], dtype=np.int64)
    ct_all = [ctype(P) for P in PERMS]

    # Pre-filter by (RM[e, P] & C4[P]) == 0
    col_ps = []
    for e in range(7):
        ok = np.where((rm_all[e] & c4_all) == 0)[0]
        col_ps.append(ok)

    print("  Self-compatible directed perms per color e:", [len(ps) for ps in col_ps], flush=True)
    ct_counts = defaultdict(int)
    for pi in col_ps[0]:
        ct_counts[ct_all[pi]] += 1
    print("  Surviving cycle types for e=0:", dict(sorted(ct_counts.items())), flush=True)

    offsets = [0]
    for ps in col_ps:
        offsets.append(offsets[-1] + len(ps))
    nW = offsets[-1]
    nVars = nW + NT

    # Build sparse constraint system:
    # Mode A (max sum w): sum_P w_{e,P} <= 1 (7 rows), or == 1 for MILP
    eq_r, eq_c, eq_v = [], [], []
    erc = 0

    # 1. 49 uniform equations: sum_{e, P : P[a]==b} w_{e, P} == 1
    for a in range(7):
        for b in range(7):
            for e in range(7):
                for k, pi in enumerate(col_ps[e]):
                    if PERMS[pi][a] == b:
                        eq_r.append(erc)
                        eq_c.append(offsets[e] + k)
                        eq_v.append(1.0)
            erc += 1

    # 2. 147 row-swap symmetry equations: sum_{P: P[a]==b} w_{e,P} - sum_{P: P[e]==b} w_{a,P} == 0
    for e in range(7):
        for a in range(e + 1, 7):
            for b in range(7):
                for k, pi in enumerate(col_ps[e]):
                    if PERMS[pi][a] == b:
                        eq_r.append(erc)
                        eq_c.append(offsets[e] + k)
                        eq_v.append(1.0)
                for k, pi in enumerate(col_ps[a]):
                    if PERMS[pi][e] == b:
                        eq_r.append(erc)
                        eq_c.append(offsets[a] + k)
                        eq_v.append(-1.0)
                erc += 1

    n_uniform_sym = erc
    # Note: summing uniform equations over a gives sum_e sum_{P} w_{e,P} = 7;
    # let's add explicit sum_P w_{e,P} == 1 (or <= 1 for root max-sum check)
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    urc = 0
    for e in range(7):
        for k in range(len(col_ps[e])):
            ub_r.append(urc)
            ub_c.append(offsets[e] + k)
            ub_v.append(1.0)
        ub_b.append(1.0)
        urc += 1

    # Hypergraph coupling:
    # For each triple ti and e in T: sum_{P: (RM[e,P]>>ti)&1} w_{e,P} - x_{ti} <= 0
    # For each triple ti and e in [7]: sum_{P: (C4[P]>>ti)&1} w_{e,P} + x_{ti} <= 1
    for ti, T in enumerate(TRIPLES):
        xv = nW + ti
        for e in T:
            hit = [k for k, pi in enumerate(col_ps[e]) if (rm_all[e, pi] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc)
                    ub_c.append(offsets[e] + k)
                    ub_v.append(1.0)
                ub_r.append(urc)
                ub_c.append(xv)
                ub_v.append(-1.0)
                ub_b.append(0.0)
                urc += 1
        for e in range(7):
            hit = [k for k, pi in enumerate(col_ps[e]) if (c4_all[pi] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc)
                    ub_c.append(offsets[e] + k)
                    ub_v.append(1.0)
                ub_r.append(urc)
                ub_c.append(xv)
                ub_v.append(1.0)
                ub_b.append(1.0)
                urc += 1

    A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(n_uniform_sym, nVars))
    b_eq = np.zeros(n_uniform_sym)
    b_eq[:49] = 1.0

    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(urc, nVars))
    b_ub = np.array(ub_b)

    # Test 1: Root LP (relaxed x in [0, 1]) maximizing sum w
    c_root = np.zeros(nVars)
    c_root[:nW] = -1.0
    r_root = linprog(c_root, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    print(f"  Root LP (relaxed x in [0,1]): success={r_root.success}, max_sum_w={-r_root.fun if r_root.success else None:.6f} (elapsed {time.time()-t0:.2f}s)", flush=True)
    if r_root.success:
        x_root = r_root.x[nW:]
        print(f"  Root x range: min={x_root.min():.4f}, max={x_root.max():.4f}, sum={x_root.sum():.4f}", flush=True)

    # Add explicit equality sum_P w_{e,P} == 1 for exact MILP (which is already <=1 and sums to 7, wait: make it explicit!)
    eq2_r, eq2_c, eq2_v = list(eq_r), list(eq_c), list(eq_v)
    erc2 = n_uniform_sym
    for e in range(7):
        for k in range(len(col_ps[e])):
            eq2_r.append(erc2)
            eq2_c.append(offsets[e] + k)
            eq2_v.append(1.0)
        erc2 += 1
    A_eq2 = csc_matrix((eq2_v, (eq2_r, eq2_c)), shape=(erc2, nVars))
    b_eq2 = np.zeros(erc2)
    b_eq2[:49] = 1.0
    b_eq2[n_uniform_sym:] = 1.0

    # MILP over x in {0, 1}^35: first test |A| = 0, then |A| >= 1 with symmetry breaking
    # Wait: test ALL solutions via nogood cuts with symmetry breaking or full MILP min/max |A|!
    integrality = np.zeros(nVars, dtype=int)
    integrality[nW:] = 1
    lb = np.zeros(nVars)
    ub = np.ones(nVars)

    # Subcheck |A| = 0 (all x = 0):
    ub_0 = ub.copy()
    ub_0[nW:] = 0.0
    A_ub_hyper = A_ub[7:]
    b_ub_hyper = b_ub[7:]
    r_0 = linprog(np.zeros(nVars), A_ub=A_ub_hyper, b_ub=b_ub_hyper, A_eq=A_eq2, b_eq=b_eq2, bounds=list(zip(lb, ub_0)), method="highs")
    print(f"  |A|=0 LP feasibility: {r_0.success}", flush=True)

    # S_7 symmetry breaking for |A| >= 1: by S_7 transitivity on 3-subsets, fix triple 0 = (0, 1, 2) in A (x_0 = 1)!
    # Notice: fixing x_0 = 1 also lets us test root LP with x_0 = 1 AND shrinks MILP dramatically!
    lb_sym = lb.copy()
    lb_sym[nW + 0] = 1.0
    r_x0 = linprog(np.zeros(nVars), A_ub=A_ub_hyper, b_ub=b_ub_hyper, A_eq=A_eq2, b_eq=b_eq2, bounds=list(zip(lb_sym, ub)), method="highs")
    print(f"  Sym-broken root LP (x_{(0,1,2)}=1) feasibility: {r_x0.success}", flush=True)

    # General sym-broken MILP (with x_0 = 1, plus option to test if MILP solves in <= 45s):
    A_full = sp_vstack([A_eq2, A_ub_hyper], format="csc")
    lb_c = np.concatenate([b_eq2, np.full(urc - 7, -np.inf)])
    ub_c = np.concatenate([b_eq2, b_ub_hyper])
    constraints = LinearConstraint(A_full, lb_c, ub_c)

    c_minA = np.zeros(nVars)
    c_minA[nW:] = 1.0
    res_min = milp(c=c_minA, integrality=integrality, bounds=Bounds(lb_sym, ub), constraints=constraints, options={"time_limit": 25.0})
    print(f"  Sym-broken MILP (x_0=1) min |A|: success={res_min.success}, status={res_min.status}, val={res_min.fun}, elapsed={time.time()-t0:.2f}s", flush=True)

    if res_min.x is not None:
        x_bin0 = np.round(res_min.x[nW:]).astype(int)
        A0_list = [TRIPLES[ti] for ti in range(NT) if x_bin0[ti] == 1]
        c0_A, d0 = canon_triple_set(A0_list)
        m0 = [cname for cname, cset in CANON_SETS.items() if len(cset) == len(A0_list) and canon_triple_set(list(cset))[0] == c0_A]
        # Compute rainbow/mono/bi stats of this feasible single-vertex tensor!
        w_sol = res_min.x[:nW]
        # sum_{e, P} (diag(P) = mono?, Wait: in M_e(u), c(ux)=e, c(uy)=a, c(xy)=P[a]:
        # mono iff e==a and P[a]==e, bi iff |{e,a,P[a]}|==2, rain iff |{e,a,P[a]}|==3!)
        mono_s = bi_s = rain_s = 0.0
        for e in range(7):
            for k, pi in enumerate(col_ps[e]):
                wk = float(w_sol[offsets[e] + k])
                if wk <= 1e-12:
                    continue
                P = PERMS[pi]
                for a in range(7):
                    sz = len({e, a, P[a]})
                    if sz == 1: mono_s += wk
                    elif sz == 2: bi_s += wk
                    else: rain_s += wk
        print(f"  Incumbent A (|A|={len(A0_list)}): degs={d0}, k3c4_match={m0}, triples={A0_list}", flush=True)
        print(f"    Incumbent (mono, bi, rain) sum = ({mono_s:.4f}, {bi_s:.4f}, {rain_s:.4f}) (global avg=(1, 18, 30))", flush=True)

    # Also test exact upper/lower bounds on (rain, mono) for feasible binary x!
    # rain weight at vertex u = sum_{e, P} w_{e,P} * #{a: |{e,a,P[a]}|==3}!
    c_rain = np.zeros(nVars)
    c_mono = np.zeros(nVars)
    for e in range(7):
        for k, pi in enumerate(col_ps[e]):
            P = PERMS[pi]
            rc = sum(1 for a in range(7) if len({e, a, P[a]}) == 3)
            mc = sum(1 for a in range(7) if e == a and P[a] == e)
            c_rain[offsets[e] + k] = float(rc)
            c_mono[offsets[e] + k] = float(mc)
    r_max_rain = milp(c=-c_rain, integrality=integrality, bounds=Bounds(lb_sym, ub), constraints=constraints, options={"time_limit": 20.0})
    r_min_rain = milp(c=c_rain, integrality=integrality, bounds=Bounds(lb_sym, ub), constraints=constraints, options={"time_limit": 20.0})
    print(f"  Sym-broken MILP rain range: min={r_min_rain.fun}, max={-r_max_rain.fun if r_max_rain.fun is not None else None} (global avg=30.0)", flush=True)

    # If MILP timed out without deciding feasibility (status == 1 and fun is None), run quick DFS B&B (up to 400 nodes) forcing min |A| / branching on x closest to 0.5
    if not res_min.success and res_min.status == 1 and res_min.fun is None:
        print("  [Sym-broken MILP timed out -> running quick pure-LP DFS B&B check (max 250 nodes)]", flush=True)
        nodes = 0
        feas_found = []
        infeas_leaves = 0
        # Stack items: (A_mask, B_mask, depth)
        stack = [(1, 0, 0)]
        # Wait: use cycle-type / LP x_ti most fractional
        while stack and nodes < 250:
            Am, Bm, dep = stack.pop()
            nodes += 1
            lb_n = lb_sym.copy()
            ub_n = ub.copy()
            for ti in range(NT):
                if (Am >> ti) & 1:
                    lb_n[nW + ti] = 1.0
                elif (Bm >> ti) & 1:
                    ub_n[nW + ti] = 0.0
            # Zero out incompatible w vars directly via bounds
            for e in range(7):
                rm_e = rm_all[e, col_ps[e]]
                c4_e = c4_all[col_ps[e]]
                bad = ((rm_e & Bm) != 0) | ((c4_e & Am) != 0)
                idx_bad = np.where(bad)[0]
                if len(idx_bad):
                    ub_n[offsets[e] + idx_bad] = 0.0
            # Objective: maximize sum x or minimize frac; just 0 feasibility or max sum (x in free)
            free_ts = [ti for ti in range(NT) if not (((Am >> ti) & 1) or ((Bm >> ti) & 1))]
            r_nd = linprog(np.zeros(nVars), A_ub=A_ub_hyper, b_ub=b_ub_hyper, A_eq=A_eq2, b_eq=b_eq2, bounds=list(zip(lb_n, ub_n)), method="highs")
            if not r_nd.success:
                infeas_leaves += 1
                continue
            if not free_ts:
                feas_found.append(Am)
                continue
            xv = r_nd.x[nW:]
            fracs = [(abs(xv[ti] - 0.5), ti) for ti in free_ts if 1e-6 < xv[ti] < 1.0 - 1e-6]
            if not fracs:
                # integer-feasible!
                Am_full = Am
                for ti in free_ts:
                    if xv[ti] > 0.5:
                        Am_full |= (1 << ti)
                feas_found.append(Am_full)
                if len(feas_found) <= 3:
                    Al = [TRIPLES[ti] for ti in range(NT) if (Am_full >> ti) & 1]
                    print(f"    B&B integer leaf at node {nodes}: |A|={len(Al)}, triples={Al[:8]}...", flush=True)
                continue
            _, br_ti = min(fracs)
            stack.append((Am, Bm | (1 << br_ti), dep + 1))
            stack.append((Am | (1 << br_ti), Bm, dep + 1))
        print(f"  Quick B&B result: nodes={nodes}, remaining_stack={len(stack)}, infeas_leaves={infeas_leaves}, int_feas={len(feas_found)}", flush=True)

    # If feasible, enumerate canonical surviving orbits A_mask via S_7-orbit nogood cuts (up to 30 orbits)
    if res_min.success:
        print("\n  [Enumerating canonical S_7 surviving orbits A(u) via orbit nogood cuts]", flush=True)
        cur_A = A_full
        cur_lb = lb_c
        cur_ub = ub_c
        seen_canon = set()
        for step in range(30):
            cur_cons = LinearConstraint(cur_A, cur_lb, cur_ub)
            # Notice: when orbit nogoods are added covering ALL S_7 images, we still must search unconstrained lb..ub (since an unexplored canon orbit could avoid triple 0)!
            # Actually every non-empty orbit on [7] has an S_7 image containing triple 0 = (0,1,2)! So lb_sym (x_0 = 1) is ALWAYS lossless for |A| >= 1!!
            r_step = milp(c=c_minA, integrality=integrality, bounds=Bounds(lb_sym, ub), constraints=cur_cons, options={"time_limit": 30.0})
            if not r_step.success:
                print(f"  No more feasible A(u) after {step} canonical orbits! (total time {time.time()-t0:.2f}s)", flush=True)
                break
            x_bin = np.round(r_step.x[nW:]).astype(int)
            A_list = [TRIPLES[ti] for ti in range(NT) if x_bin[ti] == 1]
            canon_A, degs = canon_triple_set(A_list)
            match_name = None
            for cname, cset in CANON_SETS.items():
                if len(cset) == len(A_list):
                    c_canon, _ = canon_triple_set(list(cset))
                    if c_canon == canon_A:
                        match_name = cname
            print(f"    Orbit #{step}: |A|={len(A_list):2d}, degs={degs}, k3c4_match={match_name}, triples={A_list[:8]}{'...' if len(A_list)>8 else ''}", flush=True)
            seen_canon.add(canon_A)

            # Generate all distinct images in S_7 orbit of A_list and add sparse Hamming exclusion cuts
            orbit_masks = set()
            A_idx_list = [ti for ti in range(NT) if x_bin[ti] == 1]
            for P in PERMS:
                img_mask = 0
                for ti in A_idx_list:
                    a, b, c = TRIPLES[ti]
                    img_mask |= (1 << T_IDX[tuple(sorted((P[a], P[b], P[c])))])
                orbit_masks.add(img_mask)
            print(f"      (|S_7 orbit| = {len(orbit_masks)}, adding exact Hamming nogood cuts)", flush=True)
            ng_r, ng_c, ng_v, ng_lb = [], [], [], []
            for ri, msk in enumerate(orbit_masks):
                for ti in range(NT):
                    ng_r.append(ri)
                    ng_c.append(nW + ti)
                    ng_v.append(-1.0 if ((msk >> ti) & 1) else 1.0)
                ng_lb.append(1.0 - len(A_list))
            ng_mat = csc_matrix((ng_v, (ng_r, ng_c)), shape=(len(orbit_masks), nVars))
            cur_A = sp_vstack([cur_A, ng_mat], format="csc")
            cur_lb = np.concatenate([cur_lb, np.array(ng_lb)])
            cur_ub = np.concatenate([cur_ub, np.full(len(orbit_masks), np.inf)])

    print(f"Completed Probe 1A in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
