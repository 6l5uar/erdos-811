r"""
Stage 2B: Exact Lossless Equivalence-Class Compression for Core6_222224 (m = 7) under Global M_e = M_e^T.

By total symmetry of normalized triples (u, x, y) under S_3:
  M_e[a, b] = E_u[M_e(u)[a, b]] satisfies BOTH M_e[a, b] == M_a[e, b] AND M_e[a, b] == M_e[b, a].
Each permutation P and P^{-1} maps to the same equivalence class sig(P) = (diag, pair21, c4_mask),
which leaves get_rain_mask(P, e), get_c4_mask(P), c_mono, c_rain, and (P + P^T)/2 100% invariant!
This compresses 5,040 permutations per color down to ~10x fewer classes without ANY relaxation loss.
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
for p in (SCRATCH_DIR, BUILDERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from phase8_k3c4_m7_cert_build import CANON_SETS, PAIRS, PERMS, P_IDX, TRIPLES, T_IDX, get_c4_mask, get_rain_mask
from probe_core6_222224_vertex_birkhoff import canon_triple_set
from probe_core6_222224_deep_attack import A_9


def build_compressed_sym_classes():
    """Exact lossless quotient of S_7 permutations for symmetric M_e = M_e^T."""
    sig_groups = defaultdict(list)
    for pi, P in enumerate(PERMS):
        diag = tuple(1 if P[a] == a else 0 for a in range(7))
        pc = [0] * 21
        for a in range(7):
            b = P[a]
            if a != b:
                u, v = (a, b) if a < b else (b, a)
                pc[P_IDX[(u, v)]] += 1
        c4_m = get_c4_mask(P)
        rm_all_e = tuple(get_rain_mask(P, e) for e in range(7))
        # Include sig only; then verify rm_all_e is identical across the class!
        sig = (diag, tuple(pc), c4_m)
        sig_groups[sig].append((pi, P, rm_all_e))

    classes = []
    for sig, members in sig_groups.items():
        ref_rm = members[0][2]
        for _, _, rm_e in members[1:]:
            assert rm_e == ref_rm, f"Lossless assumption failed for sig={sig}"
        rep_pi, rep_P, _ = members[0]
        # Exact symmetrized matrix M_sym[a, b] = 0.5 * (1[P[a]==b] + 1[P[b]==a]) (identical for all members!)
        M_sym = np.zeros((7, 7), dtype=np.float64)
        for a in range(7):
            b = rep_P[a]
            M_sym[a, b] += 0.5
            M_sym[b, a] += 0.5
        classes.append({
            "rep_P": rep_P,
            "c4_mask": sig[2],
            "rm_masks": ref_rm,
            "M_sym": M_sym,
            "size": len(members),
        })
    return classes


def main():
    t0 = time.time()
    print("[Stage 2B: Compressed Lossless Symmetric M_e = M_e^T MILP for Core6_222224 (m = 7)]", flush=True)
    NT = len(TRIPLES)
    classes = build_compressed_sym_classes()
    print(f"  Compressed 5,040 perms into {len(classes)} exact lossless classes ({time.time()-t0:.2f}s)", flush=True)

    # Filter per color e by (RM[e] & C4) == 0
    col_cls = []
    for e in range(7):
        ok = [ci for ci, cls in enumerate(classes) if (cls["rm_masks"][e] & cls["c4_mask"]) == 0]
        col_cls.append(ok)
    print(f"  Surviving symmetric classes per color e: {[len(ok) for ok in col_cls]} (total w vars={sum(len(ok) for ok in col_cls)})", flush=True)

    offsets = [0]
    for ok in col_cls:
        offsets.append(offsets[-1] + len(ok))
    nW = offsets[-1]
    nVars = nW + NT

    eq_r, eq_c, eq_v = [], [], []
    erc = 0
    # 1. 49 uniform equations: sum_{e, cls} w_{e,cls} * M_sym[a, b] == 1
    for a in range(7):
        for b in range(7):
            for e in range(7):
                for k, ci in enumerate(col_cls[e]):
                    val = classes[ci]["M_sym"][a, b]
                    if val != 0.0:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(val)
            erc += 1

    # 2. 147 row-swap symmetry equations: M_e[a, b] == M_a[e, b] (for e < a, all b)
    for e in range(7):
        for a in range(e + 1, 7):
            for b in range(7):
                for k, ci in enumerate(col_cls[e]):
                    val = classes[ci]["M_sym"][a, b]
                    if val != 0.0:
                        eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(val)
                for k, ci in enumerate(col_cls[a]):
                    val = classes[ci]["M_sym"][e, b]
                    if val != 0.0:
                        eq_r.append(erc); eq_c.append(offsets[a] + k); eq_v.append(-val)
                erc += 1

    # 3. 7 row-sum equations sum_{cls} w_{e,cls} == 1
    for e in range(7):
        for k in range(len(col_cls[e])):
            eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(1.0)
        erc += 1

    b_eq = np.zeros(erc)
    b_eq[:49] = 1.0
    b_eq[49 + 147 :] = 1.0
    A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(erc, nVars))

    # Hypergraph coupling
    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    urc = 0
    for ti, T in enumerate(TRIPLES):
        xv = nW + ti
        for e in T:
            hit = [k for k, ci in enumerate(col_cls[e]) if (classes[ci]["rm_masks"][e] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xv); ub_v.append(-1.0)
                ub_b.append(0.0); urc += 1
        for e in range(7):
            hit = [k for k, ci in enumerate(col_cls[e]) if (classes[ci]["c4_mask"] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xv); ub_v.append(1.0)
                ub_b.append(1.0); urc += 1
    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(urc, nVars))
    b_ub = np.array(ub_b)

    c_mono = np.zeros(nVars)
    c_bi = np.zeros(nVars)
    c_rain = np.zeros(nVars)
    for e in range(7):
        for k, ci in enumerate(col_cls[e]):
            M = classes[ci]["M_sym"]
            mc = float(M[e, e])
            rc = sum(float(M[a, b]) for a in range(7) for b in range(7) if len({e, a, b}) == 3)
            bc = 7.0 - mc - rc
            c_mono[offsets[e] + k] = mc
            c_bi[offsets[e] + k] = bc
            c_rain[offsets[e] + k] = rc

    # Regression check 1: Root LP & Fixed A_9
    r_mmin = linprog(c_mono, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    r_mmax = linprog(-c_mono, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    r_rmin = linprog(c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    r_rmax = linprog(-c_rain, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, 1.0), method="highs")
    print(
        f"  Root LP check: feas={r_mmin.success}, mono in [{r_mmin.fun:.4f}, {-r_mmax.fun:.4f}], "
        f"rain in [{r_rmin.fun:.4f}, {-r_rmax.fun:.4f}]",
        flush=True,
    )
    a9_set = {T_IDX[T] for T in A_9}
    b_a9 = [(0.0, 1.0)] * nW + [(1.0, 1.0) if ti in a9_set else (0.0, 0.0) for ti in range(NT)]
    r_a9 = linprog(np.zeros(nVars), A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=b_a9, method="highs")
    print(f"  Fixed A_9 under compressed M_e=M_e^T: feas={r_a9.success} (expect False)", flush=True)

    # Full compressed MILP with x_0 = 1
    integrality = np.zeros(nVars, dtype=int)
    integrality[nW:] = 1
    lb = np.zeros(nVars)
    lb[nW + 0] = 1.0
    ub = np.ones(nVars)

    A_full = sp_vstack([A_eq, A_ub], format="csc")
    lb_c = np.concatenate([b_eq, np.full(urc, -np.inf)])
    ub_c = np.concatenate([b_eq, b_ub])

    # Run min |A|, max rain, and max mono MILPs
    for name, c_obj in [("min |A|", np.array([0.0]*nW + [1.0]*NT)), ("max rain", -c_rain), ("max mono", -c_mono)]:
        res = milp(c=c_obj, integrality=integrality, bounds=Bounds(lb, ub), constraints=LinearConstraint(A_full, lb_c, ub_c), options={"time_limit": 25.0})
        val = (res.fun if name == "min |A|" else (-res.fun if res.fun is not None else None))
        print(f"  MILP [{name}]: success={res.success}, status={res.status}, val={val} ({time.time()-t0:.2f}s)", flush=True)
        if res.x is not None:
            xb = np.round(res.x[nW:]).astype(int)
            Al = [TRIPLES[ti] for ti in range(NT) if xb[ti]]
            _, degs = canon_triple_set(Al)
            m_val = float(c_mono @ res.x)
            b_val = float(c_bi @ res.x)
            r_val = float(c_rain @ res.x)
            print(f"    Witness |A|={len(Al)}, degs={degs}, (mono,bi,rain)=({m_val:.4f},{b_val:.4f},{r_val:.4f}), triples={Al[:10]}...", flush=True)

    # Enumerate surviving S_7 orbits (with rain >= 29.999 if needed, or unconstrained) via nogood cuts
    print("\n  [Enumerating canonical S_7 surviving orbits under M_e = M_e^T (rain >= 29.9999)]", flush=True)
    A_r30 = sp_vstack([A_full, csc_matrix(c_rain.reshape(1, -1))], format="csc")
    lb_r30 = np.concatenate([lb_c, [29.9999]])
    ub_r30 = np.concatenate([ub_c, [np.inf]])

    c_minA = np.zeros(nVars); c_minA[nW:] = 1.0
    cur_A, cur_lb, cur_ub = A_r30, lb_r30, ub_r30
    for step in range(10):
        r_s = milp(c=c_minA, integrality=integrality, bounds=Bounds(lb, ub), constraints=LinearConstraint(cur_A, cur_lb, cur_ub), options={"time_limit": 15.0})
        if not r_s.success and r_s.status == 2:
            print(f"  PROVED INFEASIBLE (no more orbits with rain>=30) after {step} orbits! ({time.time()-t0:.2f}s)", flush=True)
            break
        if r_s.x is None:
            print(f"  MILP stopped at step {step} (status={r_s.status}): {r_s.message}", flush=True)
            break
        xb = np.round(r_s.x[nW:]).astype(int)
        Al = [TRIPLES[ti] for ti in range(NT) if xb[ti]]
        cA, degs = canon_triple_set(Al)
        m_val = float(c_mono @ r_s.x); b_val = float(c_bi @ r_s.x); r_val = float(c_rain @ r_s.x)
        print(f"    Orbit #{step}: |A|={len(Al)}, degs={degs}, (mono,bi,rain)=({m_val:.3f},{b_val:.3f},{r_val:.3f}), triples={Al[:8]}...", flush=True)

        A_idx = [ti for ti in range(NT) if xb[ti]]
        orbit_masks = set()
        for P in PERMS:
            msk = 0
            for ti in A_idx:
                a, b, c = TRIPLES[ti]
                msk |= (1 << T_IDX[tuple(sorted((P[a], P[b], P[c])))])
            orbit_masks.add(msk)
        ng_r, ng_c, ng_v, ng_lb = [], [], [], []
        for ri, msk in enumerate(orbit_masks):
            for ti in range(NT):
                ng_r.append(ri); ng_c.append(nW + ti); ng_v.append(-1.0 if ((msk >> ti) & 1) else 1.0)
            ng_lb.append(1.0 - len(Al))
        ng_mat = csc_matrix((ng_v, (ng_r, ng_c)), shape=(len(orbit_masks), nVars))
        cur_A = sp_vstack([cur_A, ng_mat], format="csc")
        cur_lb = np.concatenate([cur_lb, np.array(ng_lb)])
        cur_ub = np.concatenate([cur_ub, np.full(len(orbit_masks), np.inf)])

    print(f"\nCompleted Stage 2B in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
