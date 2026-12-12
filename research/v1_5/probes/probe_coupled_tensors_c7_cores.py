r"""
Phase 2A: Single-Pair Coupled-Tensor Killshot Probes on v1.5-dev.

- Part A: Core6_222233a (C5 + K3 on edge, m=7) coupled (M(u,v) [7x7], Q_{u,v} [7^4]) MILP.
- Part B: Core6_222233c (Theta(2,2,3), m=7) coupled (M(u,v) [Birkhoff], T_{u,v} [7^3]) MILP.
- Part C: C_7 (m=7) coupled (T_{u,v} [7^3], Q_{u,v} [7^4]) LP & MILP.
- Part D: Elementary cross-intersecting thresholds for C_7 at m >= 8.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)

from phase8_k3c4_m7_cert_build import PERMS, TRIPLES, get_c4_mask


def build_q4_stochastic_rows(m, col_offset):
    """Build equality rows for 4-stochastic m^4 tensor starting at col_offset."""
    rr, cc, vv = [], [], []
    erc = 0
    m2 = m * m
    m3 = m * m * m
    # sum over d
    for e in range(m):
        for f in range(m):
            for g in range(m):
                base = e * m2 + f * m + g
                for d in range(m):
                    rr.append(erc); cc.append(col_offset + d * m3 + base); vv.append(1.0)
                erc += 1
    # sum over e
    for d in range(m):
        for f in range(m):
            for g in range(m):
                base = d * m3 + f * m + g
                for e in range(m):
                    rr.append(erc); cc.append(col_offset + base + e * m2); vv.append(1.0)
                erc += 1
    # sum over f
    for d in range(m):
        for e in range(m):
            for g in range(m):
                base = d * m3 + e * m2 + g
                for f in range(m):
                    rr.append(erc); cc.append(col_offset + base + f * m); vv.append(1.0)
                erc += 1
    # sum over g
    for d in range(m):
        for e in range(m):
            for f in range(m):
                base = d * m3 + e * m2 + f * m
                for g in range(m):
                    rr.append(erc); cc.append(col_offset + base + g); vv.append(1.0)
                erc += 1
    return rr, cc, vv, erc


def build_t3_stochastic_rows(m, col_offset, row_offset=0):
    rr, cc, vv = [], [], []
    erc = row_offset
    m2 = m * m
    for a in range(m):
        for b in range(m):
            for c in range(m):
                rr.append(erc); cc.append(col_offset + a * m2 + b * m + c); vv.append(1.0)
            erc += 1
    for a in range(m):
        for c in range(m):
            for b in range(m):
                rr.append(erc); cc.append(col_offset + a * m2 + b * m + c); vv.append(1.0)
            erc += 1
    for b in range(m):
        for c in range(m):
            for a in range(m):
                rr.append(erc); cc.append(col_offset + a * m2 + b * m + c); vv.append(1.0)
            erc += 1
    return rr, cc, vv, erc


def solve_lp_and_milp(c_max, A_mat, lb_c, ub_c, integrality, lb_v, ub_v, time_limit=25.0, run_milp=True):
    """Maximize c_max . x over both relaxed LP and MILP."""
    # LP via linprog: split == and <=
    eq_mask = np.isfinite(lb_c) & np.isfinite(ub_c) & (np.abs(ub_c - lb_c) < 1e-12)
    ub_mask = ~eq_mask & np.isfinite(ub_c)
    lb_mask = ~eq_mask & ~ub_mask & np.isfinite(lb_c)
    A_eq = A_mat[eq_mask] if np.any(eq_mask) else None
    b_eq = ub_c[eq_mask] if np.any(eq_mask) else None
    ub_parts, b_parts = [], []
    if np.any(ub_mask):
        ub_parts.append(A_mat[ub_mask]); b_parts.append(ub_c[ub_mask])
    if np.any(lb_mask):
        ub_parts.append(-A_mat[lb_mask]); b_parts.append(-lb_c[lb_mask])
    from scipy.sparse import vstack as sp_v
    A_ub = sp_v(ub_parts, format="csc") if ub_parts else None
    b_ub = np.concatenate(b_parts) if b_parts else None

    r_lp = linprog(-c_max, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=list(zip(lb_v, ub_v)), method="highs")
    lp_val = -float(r_lp.fun) if r_lp.success else None

    if not run_milp:
        return lp_val, None, -1, None
    cons = LinearConstraint(A_mat, lb_c, ub_c)
    r_m = milp(c=-c_max, integrality=integrality, bounds=Bounds(lb_v, ub_v), constraints=cons, options={"time_limit": time_limit})
    m_val = -float(r_m.fun) if r_m.fun is not None else None
    return lp_val, m_val, r_m.status, r_m.x


def part_a_core6_222233a(t0):
    print("[Part A: Core6_222233a (C5 + K3 on edge, m=7) Coupled (M[7x7], Q[7^4]) MILP]", flush=True)
    m = 7
    nM = 49
    nQ = 7 ** 4  # 2401
    pairs6 = list(itertools.combinations(range(6), 2))  # 15 pairs
    nX = len(pairs6)
    nVars = nM + nQ + nX

    rr, cc, vv, lb_c, ub_c = [], [], [], [], []
    rc = 0
    # M doubly stochastic (14 eqs)
    for a in range(7):
        for b in range(7):
            rr.append(rc); cc.append(a * 7 + b); vv.append(1.0)
        lb_c.append(1.0); ub_c.append(1.0); rc += 1
    for b in range(7):
        for a in range(7):
            rr.append(rc); cc.append(a * 7 + b); vv.append(1.0)
        lb_c.append(1.0); ub_c.append(1.0); rc += 1

    # Q 4-stochastic (1372 eqs)
    qr, qc, qv, nq_eq = build_q4_stochastic_rows(7, nM)
    rr.extend([r + rc for r in qr]); cc.extend(qc); vv.extend(qv)
    lb_c.extend([1.0] * nq_eq); ub_c.extend([1.0] * nq_eq)
    rc += nq_eq

    # Coupling for each pair k = {a, b} in binom([6], 2):
    # M[a, b] - x_k <= 0, M[b, a] - x_k <= 0, sum_{perm of S4} Q[d,e,f,g] + 24*x_k <= 24
    for k, (a, b) in enumerate(pairs6):
        xk = nM + nQ + k
        rr.extend([rc, rc]); cc.extend([a * 7 + b, xk]); vv.extend([1.0, -1.0])
        lb_c.append(-np.inf); ub_c.append(0.0); rc += 1
        rr.extend([rc, rc]); cc.extend([b * 7 + a, xk]); vv.extend([1.0, -1.0])
        lb_c.append(-np.inf); ub_c.append(0.0); rc += 1
        s4 = [x for x in range(6) if x != a and x != b]
        for d, e, f, g in itertools.permutations(s4):
            rr.append(rc); cc.append(nM + ((d * 7 + e) * 7 + f) * 7 + g); vv.append(1.0)
        rr.append(rc); cc.append(xk); vv.append(24.0)
        lb_c.append(-np.inf); ub_c.append(24.0); rc += 1

    A_mat = csc_matrix((vv, (rr, cc)), shape=(rc, nVars))
    lb_c = np.array(lb_c); ub_c = np.array(ub_c)
    integrality = np.zeros(nVars, dtype=int); integrality[nM + nQ:] = 1
    lb_v = np.zeros(nVars); ub_v = np.ones(nVars)

    v_rainM = np.zeros(nVars)
    for a in range(6):
        for b in range(6):
            if a != b:
                v_rainM[a * 7 + b] = 1.0
    v_trM = np.zeros(nVars)
    for a in range(7):
        v_trM[a * 7 + a] = 1.0
    v_rainQ = np.zeros(nVars)
    v_rainQ_noc0 = np.zeros(nVars)
    for d in range(7):
        for e in range(7):
            for f in range(7):
                for g in range(7):
                    if len({d, e, f, g}) == 4:
                        qid = nM + ((d * 7 + e) * 7 + f) * 7 + g
                        v_rainQ[qid] = 1.0
                        if 6 not in (d, e, f, g):
                            v_rainQ_noc0[qid] = 1.0

    # Test single objectives + linear combos
    tests = [
        ("rain_tri(M)", v_rainM, 30.0 / 7.0, False),
        ("rain_4_all(Q)", v_rainQ, 120.0, True),
        ("rain_4_noc0(Q)", v_rainQ_noc0, 360.0 / 7.0, True),
        ("-tr(M)", -v_trM, -1.0, False),
    ]
    for alpha in (0, 5, 10, 20):
        for beta in (0, 5, 10):
            if alpha == 0 and beta == 0:
                continue
            obj = v_rainQ + alpha * v_rainM - beta * v_trM
            tgt_unif = 120.0 + alpha * (30.0 / 7.0) - beta * 1.0
            run_milp = (alpha, beta) in ((5, 0), (10, 5), (20, 10))
            tests.append((f"Q+{alpha}*rM-{beta}*tr", obj, tgt_unif, run_milp))

    for name, obj, tgt, do_m in tests:
        lp_v, m_v, st, _ = solve_lp_and_milp(obj, A_mat, lb_c, ub_c, integrality, lb_v, ub_v, time_limit=15.0, run_milp=do_m)
        lp_gap = (lp_v - tgt) if lp_v is not None else None
        m_gap = (m_v - tgt) if m_v is not None else None
        print(f"  {name:22s}: tgt={tgt:7.2f} | LP={lp_v:7.3f} (gap={lp_gap:+7.3f}) | MILP={str(round(m_v,3)) if m_v is not None else 'None':>7s} (gap={str(round(m_gap,3)) if m_gap is not None else 'None':>7s}, st={st})", flush=True)
    print(f"  [Part A elapsed {time.time()-t0:.1f}s]\n", flush=True)


def part_b_core6_222233c(t0):
    print("[Part B: Core6_222233c (Theta(2,2,3), m=7) Coupled (M[Birkhoff], T[7^3]) MILP]", flush=True)
    reps = {}
    for P in PERMS:
        fp = sum(1 for i in range(7) if P[i] == i)
        c4m = get_c4_mask(P)
        key = (fp, c4m)
        if key not in reps:
            reps[key] = len(reps)
    keys = sorted(reps.keys(), key=lambda k: reps[k])
    nW = len(keys)
    print(f"  Deduplicated 5,040 perms to {nW} unique (fp, c4_mask) classes", flush=True)

    nT = 343
    nX = 35
    nVars = nW + nT + nX
    rr, cc, vv, lb_c, ub_c = [], [], [], [], []
    rc = 0
    # sum w_r == 1
    for r in range(nW):
        rr.append(rc); cc.append(r); vv.append(1.0)
    lb_c.append(1.0); ub_c.append(1.0); rc += 1
    # T 3-stochastic
    tr, tc, tv, rc = build_t3_stochastic_rows(7, nW, rc)
    rr.extend(tr); cc.extend(tc); vv.extend(tv)
    n_t_eq = rc - 1
    lb_c.extend([1.0] * n_t_eq); ub_c.extend([1.0] * n_t_eq)

    # Coupling for each triple ti
    for ti, T in enumerate(TRIPLES):
        xt = nW + nT + ti
        # sum_{r: (c4m>>ti)&1} w_r + x_ti <= 1
        for r, (fp, c4m) in enumerate(keys):
            if (c4m >> ti) & 1:
                rr.append(rc); cc.append(r); vv.append(1.0)
        rr.append(rc); cc.append(xt); vv.append(1.0)
        lb_c.append(-np.inf); ub_c.append(1.0); rc += 1
        # sum_{perm of T} T[a,b,c] - 6 x_ti <= 0
        for a, b, c in itertools.permutations(T):
            rr.append(rc); cc.append(nW + (a * 7 + b) * 7 + c); vv.append(1.0)
        rr.append(rc); cc.append(xt); vv.append(-6.0)
        lb_c.append(-np.inf); ub_c.append(0.0); rc += 1

    A_mat = csc_matrix((vv, (rr, cc)), shape=(rc, nVars))
    lb_c = np.array(lb_c); ub_c = np.array(ub_c)
    integrality = np.zeros(nVars, dtype=int); integrality[nW + nT:] = 1
    lb_v = np.zeros(nVars); ub_v = np.ones(nVars)
    # Test |H_3| = 0? No, rain(T) >= 28 so |H_3| >= 5, S_7 symmetry allows x_0 = 1!
    lb_v[nW + nT + 0] = 1.0

    v_trM = np.zeros(nVars)
    for r, (fp, _) in enumerate(keys):
        v_trM[r] = float(fp)
    v_rainT = np.zeros(nVars)
    for a in range(7):
        for b in range(7):
            for c in range(7):
                if len({a, b, c}) == 3:
                    v_rainT[nW + (a * 7 + b) * 7 + c] = 1.0

    tests = [("-tr(M)", -v_trM, -1.0)]
    for alpha in (0, 2, 5, 10, 20):
        obj = v_rainT - alpha * v_trM
        tgt = 30.0 - alpha * 1.0
        tests.append((f"rT - {alpha}*trM", obj, tgt))

    for name, obj, tgt in tests:
        lp_v, m_v, st, _ = solve_lp_and_milp(obj, A_mat, lb_c, ub_c, integrality, lb_v, ub_v, time_limit=25.0)
        lp_gap = (lp_v - tgt) if lp_v is not None else None
        m_gap = (m_v - tgt) if m_v is not None else None
        print(f"  {name:18s}: tgt={tgt:6.1f} | LP={lp_v:7.3f} (gap={lp_gap:+7.3f}) | MILP={str(round(m_v,3)) if m_v is not None else 'None':>7s} (gap={str(round(m_gap,3)) if m_gap is not None else 'None':>7s}, st={st})", flush=True)
    print(f"  [Part B elapsed {time.time()-t0:.1f}s]\n", flush=True)


def part_c_c7_m7(t0):
    print("[Part C: C_7 (m=7) Coupled (T[7^3], Q[7^4]) LP & MILP]", flush=True)
    nT = 343
    nQ = 2401
    nX = 35
    nVars = nT + nQ + nX

    # First unrestricted min rain_4(Q)
    qr0, qc0, qv0, nq0 = build_q4_stochastic_rows(7, 0)
    AQ0 = csc_matrix((qv0, (qr0, qc0)), shape=(nq0, nQ))
    c_rQ0 = np.array([1.0 if len({d, e, f, g}) == 4 else 0.0 for d in range(7) for e in range(7) for f in range(7) for g in range(7)])
    r_minQ = linprog(c_rQ0, A_eq=AQ0, b_eq=np.ones(nq0), bounds=(0.0, 1.0), method="highs")
    print(f"  Unrestricted 4-stochastic 7^4 tensor: min rain_4(Q) = {r_minQ.fun:.4f} (avg = 120.0)", flush=True)

    rr, cc, vv, lb_c, ub_c = [], [], [], [], []
    rc = 0
    tr, tc, tv, rc = build_t3_stochastic_rows(7, 0, rc)
    rr.extend(tr); cc.extend(tc); vv.extend(tv)
    lb_c.extend([1.0] * rc); ub_c.extend([1.0] * rc)

    qr, qc, qv, nq_eq = build_q4_stochastic_rows(7, nT)
    rr.extend([r + rc for r in qr]); cc.extend(qc); vv.extend(qv)
    lb_c.extend([1.0] * nq_eq); ub_c.extend([1.0] * nq_eq); rc += nq_eq

    for ti, S in enumerate(TRIPLES):
        xt = nT + nQ + ti
        for a, b, c in itertools.permutations(S):
            rr.append(rc); cc.append((a * 7 + b) * 7 + c); vv.append(1.0)
        rr.append(rc); cc.append(xt); vv.append(-6.0)
        lb_c.append(-np.inf); ub_c.append(0.0); rc += 1
        Sbar = [x for x in range(7) if x not in S]
        for d, e, f, g in itertools.permutations(Sbar):
            rr.append(rc); cc.append(nT + ((d * 7 + e) * 7 + f) * 7 + g); vv.append(1.0)
        rr.append(rc); cc.append(xt); vv.append(24.0)
        lb_c.append(-np.inf); ub_c.append(24.0); rc += 1

    A_mat = csc_matrix((vv, (rr, cc)), shape=(rc, nVars))
    lb_c = np.array(lb_c); ub_c = np.array(ub_c)
    integrality = np.zeros(nVars, dtype=int); integrality[nT + nQ:] = 1
    lb_v = np.zeros(nVars); ub_v = np.ones(nVars)
    lb_v[nT + nQ + 0] = 1.0  # S_7 sym break: triple 0 in H_3

    v_rT = np.zeros(nVars)
    for a in range(7):
        for b in range(7):
            for c in range(7):
                if len({a, b, c}) == 3:
                    v_rT[(a * 7 + b) * 7 + c] = 1.0
    v_rQ = np.zeros(nVars)
    v_rQ[nT:nT + nQ] = c_rQ0

    tests = [("rain_4(Q) alone", v_rQ, 120.0, True)]
    for alpha in (0.1, 0.25, 0.5, 1.0):
        tests.append((f"rT + {alpha}*rQ", v_rT + alpha * v_rQ, 30.0 + 120.0 * alpha, alpha in (0.25, 1.0)))

    for name, obj, tgt, do_m in tests:
        lp_v, m_v, st, _ = solve_lp_and_milp(obj, A_mat, lb_c, ub_c, integrality, lb_v, ub_v, time_limit=15.0, run_milp=do_m)
        lp_gap = (lp_v - tgt) if lp_v is not None else None
        m_gap = (m_v - tgt) if m_v is not None else None
        print(f"  {name:18s}: tgt={tgt:6.1f} | LP={lp_v:7.3f} (gap={lp_gap:+7.3f}) | MILP={str(round(m_v,3)) if m_v is not None else 'None':>7s} (gap={str(round(m_gap,3)) if m_gap is not None else 'None':>7s}, st={st})", flush=True)
    print(f"  [Part C elapsed {time.time()-t0:.1f}s]\n", flush=True)


def part_d_c7_analytic_thresholds():
    print("[Part D: Elementary Analytic & Exact-LP Cross-Intersecting Thresholds for C_7 at m >= 7]", flush=True)
    print("  m | min_r3(m) | avg_r4(m) | min_r4_est | ub_hit3(12(m-1)^2) | ub_hit3(12m(m-3)?) | exact_LP_max_hit3", flush=True)
    for m in range(7, 21):
        min_r3 = m * (m - 3)
        avg_r4 = (m - 1) * (m - 2) * (m - 3)
        min_r4_est = m * m * m - 6 * m * m  # 6 equality diag pairs subtracted from m^3
        # Tight slice upper bound when every 4-set (d,e,f,g) meets S={0,1,2}:
        # Each of 4 coords c_i in S has sum_{(other 3)!=c_i, remaining 2 indices in [m]\{c_i}} <= 3 * (m-1)^2?
        # Wait: even simpler, fixing d=0 and forbidding g in {e, f, 0} doesn't restrict Q<=1 beyond sum_{e,f !=0} <= (m-1)^2!
        # Wait: subtract overlap?! If we only sum tuples hitting S EXACTLY once + >=2, union bound <= 12*(m-1)^2 holds unconditionally!
        ub_12m1sq = 12 * (m - 1) ** 2
        # Tighter partition by how many indices fall in S: count over d in S (sum_{e,f != d} = (m-1)^2),
        # WAIT: can we solve EXACT 4-stochastic LP hitting S={0,1,2} for m <= 11?
        lp_hit3 = None
        if m <= 8:
            nQ = m ** 4
            qr, qc, qv, nq = build_q4_stochastic_rows(m, 0)
            AQ = csc_matrix((qv, (qr, qc)), shape=(nq, nQ))
            c_hit = np.zeros(nQ)
            for d in range(m):
                for e in range(m):
                    for f in range(m):
                        for g in range(m):
                            if len({d, e, f, g}) == 4 and any(x < 3 for x in (d, e, f, g)):
                                c_hit[((d * m + e) * m + f) * m + g] = 1.0
            res = linprog(-c_hit, A_eq=AQ, b_eq=np.ones(nq), bounds=(0.0, 1.0), method="highs")
            if res.success:
                lp_hit3 = -float(res.fun)
        status_avg = " < avg_r4!!" if ub_12m1sq < avg_r4 else ""
        status_lp = (" < avg_r4!!" if (lp_hit3 is not None and lp_hit3 < avg_r4) else "")
        lp_str = f"{lp_hit3:8.2f}{status_lp}" if lp_hit3 is not None else "    skip"
        print(f" {m:2d} | {min_r3:9d} | {avg_r4:9d} | {min_r4_est:10d} | {ub_12m1sq:18d}{status_avg:11s} | {lp_str}", flush=True)


def main():
    t0 = time.time()
    part_a_core6_222233a(t0)
    part_b_core6_222233c(t0)
    part_c_c7_m7(t0)
    part_d_c7_analytic_thresholds()
    print(f"\nCompleted Phase 2A in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
