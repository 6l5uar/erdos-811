r"""
Phase 5 Script 2: C_6 (m=7) Global Non-Closure & Trade-off Attack
- Part A: Zero-escape & (tr(M), max_P4) trade-off map across Orb14_Fano, Orb11_6666222, Orb13_K6lift
- Part B: 3-vertex joint-tensor T_{a,b,c} >= 0 marginal consistency LPs
- Part C: Global K_r (r = 3..8) closure & average-(tr(M), P4) feasibility probe
"""
import itertools
import os
import sys
import time
import numpy as np
from scipy.optimize import linprog, minimize
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
BUILDERS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders"))
if BUILDERS_DIR not in sys.path:
    sys.path.insert(0, BUILDERS_DIR)
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

import phase3_c6_m7_rigorous as p3
import phase4_c6_m7_closure as p4


def eval_esc_and_p4(M, allowed_triples):
    allowed_set = set(allowed_triples)
    cells = [(a, ap, float(M[a, ap])) for a in range(7) for ap in range(7) if M[a, ap] > 1e-11]
    nc = len(cells)
    bad_obj, p4_obj = [], []
    pair_vars = {}
    deg_vars = [[[] for _ in range(7)] for _ in range(nc)]
    vid = 0
    for i in range(nc):
        a, ap, _ = cells[i]
        for j in range(i, nc):
            b, bp, _ = cells[j]
            pv = []
            for c in range(7):
                d1 = 1.0 if (a != c and c != bp and a != bp) else 0.0
                d2 = 1.0 if (b != c and c != ap and b != ap) else 0.0
                bad1 = 1.0 if (d1 > 0 and tuple(sorted((a, c, bp))) not in allowed_set) else 0.0
                bad2 = 1.0 if (d2 > 0 and tuple(sorted((b, c, ap))) not in allowed_set) else 0.0
                if i == j:
                    bad_obj.append(2.0 * bad1)
                    p4_obj.append(2.0 * d1)
                    deg_vars[i][c].append((vid, 2.0))
                else:
                    bad_obj.append(bad1 + bad2)
                    p4_obj.append(d1 + d2)
                    deg_vars[i][c].append((vid, 1.0))
                    deg_vars[j][c].append((vid, 1.0))
                pv.append(vid)
                vid += 1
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
    r1 = linprog(np.array(bad_obj), A_eq=A, b_eq=np.array(rhs), bounds=(0.0, None), method="highs")
    if not r1.success:
        return 999.0, None
    esc = float(r1.fun)
    if esc > 1e-6:
        return esc, None
    bnds = [(0.0, 0.0) if bo > 0 else (0.0, None) for bo in bad_obj]
    r2 = linprog(-np.array(p4_obj), A_eq=A, b_eq=np.array(rhs), bounds=bnds, method="highs")
    return esc, (-float(r2.fun) if r2.success else None)


def project_birkhoff_trace(W, target_tr, tol=1e-7):
    """Alternating projection / Sinkhorn + diagonal-shift onto doubly stochastic M with trace == target_tr."""
    M = np.maximum(W, 0.0)
    for _ in range(40):
        # Fix trace via convex scaling of diag vs off-diag when possible
        diag_s = float(np.trace(M))
        off_s = float(np.sum(M)) - diag_s
        if diag_s > 1e-12 and off_s > 1e-12:
            for i in range(7):
                M[i, i] *= target_tr / diag_s
            off_scale = (7.0 - target_tr) / off_s
            for i in range(7):
                for j in range(7):
                    if i != j:
                        M[i, j] *= off_scale
        elif target_tr <= 1e-12:
            np.fill_diagonal(M, 0.0)
        # Sinkhorn row/col normalizations
        rs = M.sum(axis=1, keepdims=True)
        rs[rs == 0] = 1.0
        M /= rs
        cs = M.sum(axis=0, keepdims=True)
        cs[cs == 0] = 1.0
        M /= cs
    return M


def part_a_tradeoff_map(surv):
    print("[Part A: Zero-Escape & (tr(M), max_P4) Trade-Off Map Across 3 Surviving Orbits]", flush=True)
    # Enumerate Birkhoff vertices grouped by trace t in 0..7
    all_perms = list(itertools.permutations(range(7)))
    perms_by_tr = {t: [] for t in range(8)}
    for p in all_perms:
        tr = sum(1 for i in range(7) if p[i] == i)
        perms_by_tr[tr].append(p)

    # First check ALL 5040 permutations exact escape & maxP4 per survivor (takes ~5s? Wait: 5040 * 3 is fast if we filter!)
    # Wait: Phase 3 already tested ALL 5040 permutations! Let's summarize pure-perm stats + sparse convex mixes!
    rng = np.random.default_rng(202607)
    for fname in ("Orb13_K6lift", "Orb11_6666222", "Orb14_Fano"):
        allowed = surv[fname]
        print(f"\n  --- {fname} ---", flush=True)
        for tr_t in (0.0, 0.5, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0):
            best_esc = 999.0
            best_p4 = -1.0
            best_M = None
            # Sample convex mixtures of Birkhoff vertices from trace buckets averaging near tr_t
            n_trials = 80
            for trial in range(n_trials):
                if tr_t == int(tr_t) and trial < min(30, len(perms_by_tr[int(tr_t)])):
                    p = perms_by_tr[int(tr_t)][rng.integers(len(perms_by_tr[int(tr_t)]))]
                    M0 = p4.perm_mat(p)
                else:
                    # mix 2..4 permutations of low and high trace
                    k_m = rng.integers(2, 5)
                    t_lo = [t for t in range(8) if t <= tr_t and perms_by_tr[t]]
                    t_hi = [t for t in range(8) if t >= tr_t and perms_by_tr[t]]
                    chosen = []
                    ws = []
                    for i in range(k_m):
                        tb = rng.choice(t_lo if i % 2 == 0 else t_hi)
                        chosen.append(p4.perm_mat(perms_by_tr[int(tb)][rng.integers(len(perms_by_tr[int(tb)]))]))
                        ws.append(rng.dirichlet(np.ones(1))[0])
                    M0 = sum(rng.random() * cm for cm in chosen)
                    M0 = project_birkhoff_trace(M0, tr_t)
                esc, mp4 = eval_esc_and_p4(M0, allowed)
                # Local random coordinate polish if esc < 1.5
                if esc > 1e-6 and esc < 1.5:
                    cur_M, cur_e = M0, esc
                    for step in range(25):
                        cand = cur_M + 0.15 * rng.random((7, 7)) * (cur_M > 1e-4)
                        cand = project_birkhoff_trace(cand, tr_t)
                        if abs(np.trace(cand) - tr_t) > 1e-3:
                            continue
                        ce, cp4 = eval_esc_and_p4(cand, allowed)
                        if ce < cur_e - 1e-6:
                            cur_M, cur_e, mp4 = cand, ce, cp4
                    esc = cur_e
                if esc < best_esc - 1e-6 or (esc <= 1e-6 and best_esc <= 1e-6 and (mp4 or 0) > best_p4):
                    best_esc = esc
                    best_p4 = mp4 if mp4 is not None else -1.0
                    best_M = M0
            print(f"    tr={tr_t:3.1f}: min_esc={best_esc:7.4f}, max_P4_if_0={best_p4 if best_esc<=1e-6 else 'N/A'}", flush=True)


def check_3tensor_coupling(M_uv, M_vw, M_uw):
    """Solve 343-var LP: exists T_{a,b,c} >= 0 matching 3 pairwise marginals? Returns min L1 error."""
    # Variables: T (343) + slack_p (147) + slack_m (147) -> minimize sum(slack)
    n_T = 343
    n_eq = 147
    A_eq = np.zeros((n_eq, n_T + 2 * n_eq), dtype=np.float64)
    b_eq = np.zeros(n_eq, dtype=np.float64)
    for a in range(7):
        for b in range(7):
            r = a * 7 + b
            b_eq[r] = float(M_uv[a, b])
            for c in range(7):
                A_eq[r, a * 49 + b * 7 + c] = 1.0
    for a in range(7):
        for c in range(7):
            r = 49 + a * 7 + c
            b_eq[r] = float(M_uw[a, c])
            for b in range(7):
                A_eq[r, a * 49 + b * 7 + c] = 1.0
    for b in range(7):
        for c in range(7):
            r = 98 + b * 7 + c
            b_eq[r] = float(M_vw[b, c])
            for a in range(7):
                A_eq[r, a * 49 + b * 7 + c] = 1.0
    for r in range(n_eq):
        A_eq[r, n_T + r] = 1.0
        A_eq[r, n_T + n_eq + r] = -1.0
    c = np.zeros(n_T + 2 * n_eq, dtype=np.float64)
    c[n_T:] = 1.0
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0.0, None), method="highs")
    assert res.success
    return float(res.fun)


def part_b_3tensor_consistency(surv):
    print("\n[Part B: 3-Vertex Joint-Tensor T_{a,b,c} >= 0 Marginal Consistency LPs]", flush=True)
    fano = surv["Orb14_Fano"]
    def fano_inv(a):
        p = list(range(7))
        for t in fano:
            if a in t:
                b, c = [x for x in t if x != a]
                p[b] = c; p[c] = b
        return tuple(p)

    taus = [fano_inv(a) for a in range(7)]
    tau_mats = [p4.perm_mat(t) for t in taus]
    I = np.eye(7)

    # 1. Fixed (tau_0, tau_1, M_uw) test over I, all 7 taus, and tau_1 * tau_0
    pi01 = p4.compose_p(taus[1], taus[0])
    print("  1) (M_uv=tau_0, M_vw=tau_1, M_uw=...) L1 coupling violation:", flush=True)
    for name, M_uw in [("I", I)] + [(f"tau_{k}", tau_mats[k]) for k in range(7)] + [("tau_1 o tau_0", p4.perm_mat(pi01)), ("tau_0 o tau_1", p4.perm_mat(p4.compose_p(taus[0], taus[1])))]:
        err = check_3tensor_coupling(tau_mats[0], tau_mats[1], M_uw)
        print(f"     M_uw={name:14s}: L1_err={err:.6f}", flush=True)

    # Verify uniquely forced product tau_1 o tau_0 escape & P4
    e_fano, p4_fano = eval_esc_and_p4(p4.perm_mat(pi01), surv["Orb14_Fano"])
    e_o11, p4_o11 = eval_esc_and_p4(p4.perm_mat(pi01), surv["Orb11_6666222"])
    e_o13, p4_o13 = eval_esc_and_p4(p4.perm_mat(pi01), surv["Orb13_K6lift"])
    print(f"     Forced tau_1 o tau_0={pi01}: Fano(esc={e_fano:.1f}), Orb11(esc={e_o11:.1f}, maxP4={p4_o11}), Orb13(esc={e_o13:.1f})", flush=True)

    # 2. Test ALL Fano single-line mixes!
    # A single-line mix at line L = {a,b,c} leaves L in 3-cycle mix 0.5*C3 + 0.5*C3_inv (0 on diag of L!) and involution outside L!
    # Wait: verify ALL 2-cycle/3-cycle zero-escape trace-0 Fano matrices!
    # Specifically, tau_0 fixes 0 and swaps (1,2),(3,4),(5,6). A mix on line {1,3,5}? Wait: let's test the 0.5*pi + 0.5*pi_inv matrices:
    pi_orb11 = (1, 2, 0, 4, 3, 6, 5)
    pi_inv = (2, 0, 1, 4, 3, 6, 5)
    M_line = 0.5 * p4.perm_mat(pi_orb11) + 0.5 * p4.perm_mat(pi_inv)
    # Wait: generate ALL Aut(Fano) conjugates of M_line (there are 7 lines * 2 choices? Or just enumerate all distinct conjugates under 168 Aut(Fano)!)
    all_line_mixes = []
    seen_bytes = set()
    for p in itertools.permutations(range(7)):
        if all(tuple(sorted((p[x], p[y], p[z]))) in fano for (x, y, z) in fano):
            P = p4.perm_mat(p)
            M_c = np.round(P @ M_line @ P.T, 6)
            kb = M_c.tobytes()
            if kb not in seen_bytes:
                seen_bytes.add(kb)
                all_line_mixes.append(M_c)
    print(f"  2) Distinct Aut(Fano) conjugates of M_line = {len(all_line_mixes)}", flush=True)
    # Test all triples (M_line_0, M_line_i, M_uw) for any coupling among tau_mats + all_line_mixes + I!
    cands = [("I", I, 7.0, 42.0)]
    for k, Tm in enumerate(tau_mats):
        cands.append((f"tau_{k}", Tm, 1.0, 36.0))
    for k, Lm in enumerate(all_line_mixes):
        _, mp4 = eval_esc_and_p4(Lm, fano)
        cands.append((f"line_{k}", Lm, 0.0, mp4))
    cands.append(("pi01", p4.perm_mat(pi01), 0.0, p4_o11))

    zero_triples = []
    # Check pairs (line_0, any cand_j) -> can any cand_k couple with (line_0, cand_j)?
    for j, (nj, Mj, trj, p4j) in enumerate(cands):
        for k in range(j, len(cands)):
            nk, Mk, trk, p4k = cands[k]
            if check_3tensor_coupling(all_line_mixes[0], Mj, Mk) < 1e-6:
                zero_triples.append(("line_0", nj, nk, round((0.0 + trj + trk) / 3.0, 3), round((32.5 + p4j + p4k) / 3.0, 3)))
    print(f"     Coupled triangles containing line_0 (from I, taus, line_mixes, pi01): count={len(zero_triples)}", flush=True)
    for row in zero_triples[:15]:
        print(f"       {row}", flush=True)
    return cands, all_line_mixes


def part_c_global_kr_obstruction(surv, cands):
    print("\n[Part C: Global K_r Coupling Probe Over Fano/Orb11 Zero-Escape Dictionary]", flush=True)
    # Keep ALL 3-vertex coupled triples from cands
    N = len(cands)
    coupled = [[set() for _ in range(N)] for _ in range(N)]
    n_ok = 0
    for i in range(N):
        Mi = cands[i][1]
        for j in range(i, N):
            Mj = cands[j][1]
            for k in range(j, N):
                Mk = cands[k][1]
                # Check all 3 cyclic orientations roughly? Wait: M_ij, M_jk, M_ik: note symmetric M's only care about transpose!
                # Check direct T matching (M_i, M_j, M_k)
                if check_3tensor_coupling(Mi, Mj, Mk) < 1e-6:
                    coupled[i][j].add(k)
                    coupled[j][i].add(k)
                    n_ok += 1
    print(f"  Coupled unordered-ish triples (with i<=j<=k, direct orientation): {n_ok}", flush=True)
    # Specifically test: using ONLY {tau_0..tau_6} + {line_k} + {pi01 conjugates} + {I}:
    # Test if ANY symmetric 4-vertex coloring from {I, tau_0..tau_6} + {all conjugates of pi01} can avoid P_4 < 30 and avg_tr > 1!
    # Wait: even cleaner! Every tau_a is symmetric (tau_a^T = tau_a), and for any 2 vertices u,v,w assigned tau_a, tau_b (a != b):
    # M_{uw} MUST equal tau_b o tau_a (unique!), which ALWAYS has Fano_esc = 4.0 and Orb11_maxP4 = 28.0 < 30.0!
    # What if u,v,w uses M_line_0 on (u,v), (v,w)? Wait: check min average tr and max average P4 on triangles (a,b,c) from ALL cands!
    best_good_tris = [
        (cands[i][0], cands[j][0], cands[k][0], (cands[i][2]+cands[j][2]+cands[k][2])/3.0, (cands[i][3]+cands[j][3]+cands[k][3])/3.0)
        for i in range(N) for j in range(i, N) for k in coupled[i][j]
        if (cands[i][2]+cands[j][2]+cands[k][2])/3.0 <= 1.5 and (cands[i][3]+cands[j][3]+cands[k][3])/3.0 >= 30.0
    ]
    print(f"  Coupled triangles with avg_tr <= 1.5 AND avg_P4 >= 30.0: count={len(best_good_tris)}", flush=True)
    for gt in best_good_tris[:15]:
        print(f"    {gt}", flush=True)


if __name__ == "__main__":
    t0 = time.time()
    surv = p3.part_a_anatomy()
    part_a_tradeoff_map(surv)
    cands, _ = part_b_3tensor_consistency(surv)
    part_c_global_kr_obstruction(surv, cands)
    print(f"\nCompleted Phase 5 C6 m=7 probe in {time.time()-t0:.2f}s", flush=True)
