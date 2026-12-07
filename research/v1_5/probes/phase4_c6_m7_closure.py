r"""
Phase 4 Script 2: Global Closure Probe for C_6 (m=7)
- Part A: Exact pure-Fraction dual certificates proving min_escape >= 1 for ALL 12 infeasible m=7 orbits
- Part B: Convex-combination feasibility & 3-vertex group-closure products on Orb14_Fano, Orb11, Orb13
- Part C: Perturbation scaling of min_escape near I, tau_0 (Fano involution), and pi (Orb11)
"""
import itertools
import os
import sys
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

import phase3_c6_m7_rigorous as p3


def min_escape_sym4(M, allowed_triples):
    allowed_set = set(allowed_triples)
    cells = [(a, ap, float(M[a, ap])) for a in range(7) for ap in range(7) if M[a, ap] > 1e-12]
    nc = len(cells)
    var_obj = []; pair_vars = {}; deg_vars = [[[] for _ in range(7)] for _ in range(nc)]
    vid = 0
    for i in range(nc):
        a, ap, _ = cells[i]
        for j in range(i, nc):
            b, bp, _ = cells[j]
            pv = []
            for c in range(7):
                d1 = (a != c and c != bp and a != bp)
                d2 = (b != c and c != ap and b != ap)
                bad1 = 1.0 if (d1 and tuple(sorted((a, c, bp))) not in allowed_set) else 0.0
                bad2 = 1.0 if (d2 and tuple(sorted((b, c, ap))) not in allowed_set) else 0.0
                if i == j:
                    var_obj.append(2.0 * bad1)
                    deg_vars[i][c].append((vid, 2.0))
                else:
                    var_obj.append(bad1 + bad2)
                    deg_vars[i][c].append((vid, 1.0))
                    deg_vars[j][c].append((vid, 1.0))
                pv.append(vid); vid += 1
            pair_vars[(i, j)] = pv
    rr, cc, vv, rhs = [], [], [], []
    rc = 0
    for i in range(nc):
        mi = cells[i][2]
        for j in range(i, nc):
            mj = cells[j][2]
            cap = 0.5 * mi * mi if i == j else mi * mj
            for v_id in pair_vars[(i, j)]:
                rr.append(rc); cc.append(v_id); vv.append(1.0)
            rhs.append(cap); rc += 1
    for i in range(nc):
        mi = cells[i][2]
        for c in range(7):
            for v_id, cf in deg_vars[i][c]:
                rr.append(rc); cc.append(v_id); vv.append(cf)
            rhs.append(mi); rc += 1
    A = csc_matrix((vv, (rr, cc)), shape=(rc, vid))
    res = linprog(np.array(var_obj), A_eq=A, b_eq=np.array(rhs), bounds=(0.0, None), method="highs")
    assert res.success
    return float(res.fun)


def part_a_exact_fraction_infeas_duals():
    print("[Part A: Pure-Fraction Exact Dual Certificates for All 12 Infeasible m=7 Orbits]", flush=True)
    orbs = p3.get_15_orbits_and_sols()
    # Build 147 x 343 exact integer incidence matrix once
    # Rows: 0..48 (a,b), 49..97 (a,c), 98..146 (b,c)
    triple_rows = []
    for a in range(7):
        for b in range(7):
            for c in range(7):
                triple_rows.append((a * 7 + b, 49 + a * 7 + c, 98 + b * 7 + c))
    A_ub = np.zeros((343, 147), dtype=np.float64)
    for col_j, (r1, r2, r3) in enumerate(triple_rows):
        A_ub[col_j, r1] = 1.0; A_ub[col_j, r2] = 1.0; A_ub[col_j, r3] = 1.0

    infeas_cnt = 0
    for ts, _mult in orbs:
        tset = set(ts)
        c_out = [1 if (len({a, b, c}) == 3 and tuple(sorted((a, b, c))) not in tset) else 0 for a in range(7) for b in range(7) for c in range(7)]
        # Dual LP: max sum(y) s.t. A_ub @ y <= c_out, y in [-10, 10]
        res = linprog(-np.ones(147), A_ub=A_ub, b_ub=np.array(c_out, dtype=np.float64), bounds=(-10.0, 10.0), method="highs")
        assert res.success
        opt = -float(res.fun)
        if opt <= 1e-6:
            continue  # one of the 3 feasible survivors!
        infeas_cnt += 1
        y_frac = [Fraction(float(v)).limit_denominator(240) for v in res.x]
        # Exact shift to eliminate any rounding violation!
        max_viol = Fraction(0)
        for col_j, (r1, r2, r3) in enumerate(triple_rows):
            lhs = y_frac[r1] + y_frac[r2] + y_frac[r3]
            if lhs - c_out[col_j] > max_viol:
                max_viol = lhs - c_out[col_j]
        if max_viol > 0:
            shift = max_viol / 3
            y_frac = [yv - shift for yv in y_frac]
        # Independent exact verification
        for col_j, (r1, r2, r3) in enumerate(triple_rows):
            assert y_frac[r1] + y_frac[r2] + y_frac[r3] <= c_out[col_j]
        exact_lb = sum(y_frac)
        assert exact_lb >= 1
        degs = sorted([sum(1 for t in ts if v in t) for v in range(7)], reverse=True)
        print(f"  [PASS Fraction] |F|={len(ts):2d}, degs={degs} -> min_escape >= {exact_lb} ({float(exact_lb):.4f})", flush=True)
    assert infeas_cnt == 12
    print("  [ALL 12/12 INFEASIBLE m=7 ORBITS PURE-FRACTION CERTIFIED!]", flush=True)


def perm_mat(p):
    M = np.zeros((7, 7))
    M[np.arange(7), list(p)] = 1.0
    return M


def compose_p(p, q):
    return tuple(p[q[i]] for i in range(7))


def part_b_convex_and_products(survivors):
    print("\n[Part B: Convex-Combination & 3-Vertex Product Closure on Surviving Orbits]", flush=True)
    # Feasible permutations found in Phase 3:
    # Fano tau_0 = (0, 2, 1, 4, 3, 6, 5) (XOR with 0.. wait: in 1..7, XOR 3 is (1->2,2->1, 4->7...), wait: in 0-indexed: (0+1)^(2)=3 -> (0,2,1,4,3,6,5) matches XOR 3 on 0-indexed+1? 1^2=3, 2^2=0? Check Fano!)
    # Actually let's list ALL feasible permutations in Aut(Fano) / Fano directly:
    fano = set(survivors["Orb14_Fano"])
    fano_invs = []
    for x in range(1, 8):
        p = tuple(((i + 1) ^ x) - 1 for i in range(7) if False)  # x sends 0-indexed? Wait: XOR on 1..7 permutes 1..7 except fixing 0?
        # Look at (0, 2, 1, 4, 3, 6, 5): swaps (1,2), (3,4), (5,6), fixes 0! Those are the 3 Fano lines through 0: {0,1,2}, {0,3,4}, {0,5,6}!
        # So tau_a swaps every pair {b, c} forming a Fano line {a, b, c} with a!
    def fano_inv_at(a):
        p = list(range(7))
        for t in fano:
            if a in t:
                b, c = [x for x in t if x != a]
                p[b] = c; p[c] = b
        return tuple(p)

    taus = [fano_inv_at(a) for a in range(7)]
    assert taus[0] == (0, 2, 1, 4, 3, 6, 5)
    # Verify ALL 7 Fano involutions give 0 escape on Fano!
    for a in range(7):
        assert min_escape_sym4(perm_mat(taus[a]), survivors["Orb14_Fano"]) < 1e-12

    pi_orb11 = (1, 2, 0, 4, 3, 6, 5)
    pi_inv = (2, 0, 1, 4, 3, 6, 5)
    pi_sq = compose_p(pi_orb11, pi_orb11)  # (2, 0, 1, 3, 4, 5, 6)

    I = np.eye(7)
    tests = [
        ("0.5*I + 0.5*tau_0", 0.5 * I + 0.5 * perm_mat(taus[0])),
        ("0.5*tau_0 + 0.5*tau_1", 0.5 * perm_mat(taus[0]) + 0.5 * perm_mat(taus[1])),
        ("(I + tau_0 + tau_1)/3", (I + perm_mat(taus[0]) + perm_mat(taus[1])) / 3.0),
        ("0.5*I + 0.5*pi_orb11", 0.5 * I + 0.5 * perm_mat(pi_orb11)),
        ("0.5*pi + 0.5*pi_inv", 0.5 * perm_mat(pi_orb11) + 0.5 * perm_mat(pi_inv)),
        ("pi^2 = (2,0,1,3,4,5,6)", perm_mat(pi_sq)),
        ("pi * tau_0", perm_mat(compose_p(pi_orb11, taus[0]))),
        ("tau_0 * pi", perm_mat(compose_p(taus[0], pi_orb11))),
        ("pi * tau_3", perm_mat(compose_p(pi_orb11, taus[3]))),
        ("tau_0 * tau_1", perm_mat(compose_p(taus[0], taus[1]))),
        ("tau_0 * tau_3", perm_mat(compose_p(taus[0], taus[3]))),
    ]
    for label, M in tests:
        escs = {}
        for fn in ("Orb14_Fano", "Orb11_6666222", "Orb13_K6lift"):
            escs[fn] = round(min_escape_sym4(M, survivors[fn]), 5)
        print(f"  {label:24s} (L/t={np.trace(M):.2f}): Fano={escs['Orb14_Fano']:7.4f}, Orb11={escs['Orb11_6666222']:7.4f}, Orb13={escs['Orb13_K6lift']:7.4f}", flush=True)


def part_c_perturbation_scaling(survivors):
    print("\n[Part C: Escape Scaling Near I, tau_0, and pi_orb11]", flush=True)
    rng = np.random.default_rng(321)
    I = np.eye(7)
    J_off = (np.ones((7, 7)) - np.eye(7)) / 6.0
    tau0 = perm_mat((0, 2, 1, 4, 3, 6, 5))
    pi11 = perm_mat((1, 2, 0, 4, 3, 6, 5))

    for base_name, M0, fname in [
        ("I -> (J-I)/6", I, "Orb14_Fano"),
        ("tau0 -> (J-tau0)/6", tau0, "Orb14_Fano"),
        ("I -> (J-I)/6", I, "Orb11_6666222"),
        ("pi11 -> (J-pi11)/6", pi11, "Orb11_6666222"),
        ("I -> (J-I)/6", I, "Orb13_K6lift"),
    ]:
        M_other = (np.ones((7, 7)) - M0) / 6.0
        pts = []
        for eps in (0.01, 0.03, 0.1, 0.25):
            M = (1.0 - eps) * M0 + eps * M_other
            esc = min_escape_sym4(M, survivors[fname])
            pts.append((eps, round(esc, 6), round(esc / eps, 4)))
        print(f"  {fname:14s} [{base_name:18s}]: (eps, esc, esc/eps) = {pts}", flush=True)

    # Also test random elementary transpositions mixed with I: (1-eps)*I + eps*swap(a,b)
    print("  [Single-transposition perturbation (1-eps)*I + eps*P_{swap(0,1)}]:", flush=True)
    S01 = perm_mat((1, 0, 2, 3, 4, 5, 6))
    for fname in ("Orb14_Fano", "Orb11_6666222", "Orb13_K6lift"):
        pts = []
        for eps in (0.05, 0.2, 0.5, 1.0):
            M = (1.0 - eps) * I + eps * S01
            esc = min_escape_sym4(M, survivors[fname])
            pts.append((eps, round(esc, 5), round(esc / eps, 4)))
        print(f"    {fname:14s}: (eps, esc, esc/eps) = {pts}", flush=True)


if __name__ == "__main__":
    part_a_exact_fraction_infeas_duals()
    survivors = p3.part_a_anatomy()
    part_b_convex_and_products(survivors)
    part_c_perturbation_scaling(survivors)
