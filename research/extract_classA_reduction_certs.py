"""
Generate exact zero-float integer certificates for the m=6 general 2K3-free -> Class A reduction:
  1. cert_orbit1_4v_lp.json        (Orbit 1, mask=1023, D_bad=120 -> n >= 433, adm t >= 72)
  2. cert_orbit6_4v_lp.json        (Orbit 6, mask=13119, D_bad=120 -> n >= 4287, adm t >= 716)
  3. cert_F9_4v_sdp.json           (F9 = F_A \\ {(0,1,2)}, mask=88662, D_bad=24 -> n >= 1084, adm t >= 182)
  4. cert_orbit13_5v_rain1cut.json (Orbit 13, mask=242467, 1 single rain-only PSD cut -> all n >= 5)

Uses SciPy/NumPy ONLY to search for dual witnesses and quantize them to integers.
All final mathematical claims are verified independently in pure Python int/Fraction
by audit_classA_reduction_certs.py (zero floats, zero NumPy).
"""
import itertools
import json
import math
import os
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog

import flag5_core as fc

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))

TRIS6 = list(itertools.combinations(range(6), 3))
EDGES4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
E4 = {e: k for k, e in enumerate(EDGES4)}
for (i, j), k in list(E4.items()):
    E4[(j, i)] = k
TRIS4 = list(itertools.combinations(range(4), 3))
S4_E = [tuple(E4[(p[i], p[j])] for i, j in EDGES4) for p in itertools.permutations(range(4))]


def canonical_6_mask(pals):
    best_mask = None
    best_pals = None
    for perm in itertools.permutations(range(6)):
        img = {tuple(sorted((perm[a], perm[b], perm[c]))) for a, b, c in pals}
        mask = sum((1 << i) for i, t in enumerate(TRIS6) if t in img)
        if best_mask is None or mask < best_mask:
            best_mask = mask
            best_pals = sorted(img)
    return best_mask, best_pals


def build_4v_system(pals, use_aut=False):
    aut = [
        p
        for p in itertools.permutations(range(6))
        if all(tuple(sorted((p[a], p[b], p[c]))) in pals for a, b, c in pals)
    ] if use_aut else [tuple(range(6))]

    orb4_s4 = sorted({min(tuple(col[pe[k]] for k in range(6)) for pe in S4_E) for col in itertools.product(range(6), repeat=6)})
    if len(aut) == 1:
        orbs = orb4_s4
    else:
        orb_g = set()
        for col in orb4_s4:
            best = None
            for pe in S4_E:
                cv = [col[pe[k]] for k in range(6)]
                for a in aut:
                    t = tuple(a[x] for x in cv)
                    if best is None or t < best:
                        best = t
            orb_g.add(best)
        orbs = sorted(orb_g)

    n_orbs = len(orbs)
    ok = np.ones(n_orbs, dtype=bool)
    for ti, col4 in enumerate(orbs):
        for a, b, c in TRIS4:
            c1, c2, c3 = col4[E4[(a, b)]], col4[E4[(a, c)]], col4[E4[(b, c)]]
            if c1 != c2 and c1 != c3 and c2 != c3 and tuple(sorted((c1, c2, c3))) not in pals:
                ok[ti] = False
                break

    gammas = []
    gidx = {}
    rA = defaultdict(lambda: defaultdict(int))
    rB = defaultdict(lambda: defaultdict(int))

    def canon_k3(c01, c02, c12, tc):
        if len(aut) == 1:
            return (min(c01, c02), max(c01, c02), c12, tc)
        best = None
        for a in aut:
            a1, a2, a3, at = a[c01], a[c02], a[c12], a[tc]
            t = (min(a1, a2), max(a1, a2), a3, at)
            if best is None or t < best:
                best = t
        return best

    for ti, col4 in enumerate(orbs):
        for p in itertools.permutations(range(4)):
            v0, v1, v2, v3 = p
            c01, c02, c12 = col4[E4[(v0, v1)]], col4[E4[(v0, v2)]], col4[E4[(v1, v2)]]
            c03 = col4[E4[(v0, v3)]]
            for c in range(6):
                g = canon_k3(c01, c02, c12, c)
                gi = gidx.get(g)
                if gi is None:
                    gi = len(gammas)
                    gidx[g] = gi
                    gammas.append(g)
                av = (6 if c03 == c else 0) - 1
                dc = (1 if c01 == c else 0) + (1 if c02 == c else 0)
                bv = 2 - 6 * dc
                if av:
                    rA[gi][ti] += av
                if bv:
                    rB[gi][ti] += bv

    n_bal = len(gammas)
    A = np.zeros((n_bal, n_orbs), dtype=np.int64)
    B = np.zeros((n_bal, n_orbs), dtype=np.int64)
    for gi, d in rA.items():
        for ti, val in d.items():
            A[gi, ti] = val
    for gi, d in rB.items():
        for ti, val in d.items():
            B[gi, ti] = val
    return aut, orbs, ok, gammas, A, B


def check_4v_bounds(g, b, ok, D_bad):
    gok = int(g[ok].min())
    bok = int(b[ok].max())
    assert gok > 0, f"Expected gok > 0, got {gok}"
    n0_glob = next(n for n in range(5, 100000) if (n - 3) * gok - bok > 0)
    gbad = int(g[~ok].min())
    bbad = int(b[~ok].max())

    def pert_lhs(n):
        return (n - D_bad) * ((n - 3) * gok - bok) + D_bad * ((n - 3) * gbad - bbad)

    # Check both strict positivity and positive slope of quadratic so it holds for ALL n >= n0_pert
    lin_coeff = -(D_bad + 3) * gok - bok + D_bad * gbad
    n0_pert = next(
        n for n in range(max(5, D_bad), 100000)
        if (n - 3) * gok - bok > 0 and pert_lhs(n) > 0 and (2 * gok * n + lin_coeff) > 0
    )
    t_adm = (n0_pert - 1 + 5) // 6
    if t_adm % 2 == 1:
        t_adm += 1
    return {
        "gok": gok,
        "bok": bok,
        "gbad": gbad,
        "bbad": bbad,
        "n0_global": n0_glob,
        "n0_perturbed": n0_pert,
        "adm_t_min": t_adm,
        "pert_lhs_at_n0": int(pert_lhs(n0_pert)),
        "slope_at_n0": int(2 * gok * n0_pert + lin_coeff),
    }


def extract_orbit_lp_cert(name, mask_expected, pals, D_bad, filename):
    t0 = time.time()
    mask, canon_pals = canonical_6_mask(pals)
    assert mask == mask_expected, f"Mask mismatch: {mask} != {mask_expected}"
    _, orbs, ok, gammas, A, B = build_4v_system(pals, use_aut=False)
    n_bal, n_orbs = A.shape

    # Minimize B_bad s.t. y^T A_ok >= 1, y^T A_bad + B_bad >= 0, (optional small y^T B_ok upper)
    c_obj = np.zeros(n_bal + 1)
    c_obj[n_bal] = 1.0
    G_ok = np.hstack([-A[:, ok].T, np.zeros((int(ok.sum()), 1))])
    G_bad = np.hstack([-A[:, ~ok].T, -np.ones((int((~ok).sum()), 1))])
    # Also softly keep B_ok <= 16 when possible by solving a second-stage refinement fixing B_bad near optimum
    res = linprog(c_obj, A_ub=np.vstack([G_ok, G_bad]), b_ub=np.concatenate([-np.ones(int(ok.sum())), np.zeros(int((~ok).sum()))]), bounds=[(None, None)] * n_bal + [(0, None)], method="highs")
    assert res.status == 0, f"LP failed for {name}: {res.message}"

    # Stage 2: slightly reduce sum |y| + 0.01*bok at 1.0005 * B_bad* so coefficients stay clean & sparse
    B_star = float(res.x[n_bal]) * 1.0005 + 1e-4
    # Variables: y+ (n_bal), y- (n_bal), bok_var (1)
    c2 = np.concatenate([np.full(2 * n_bal, 1e-4), [1.0]])
    A2_ok = np.hstack([-A[:, ok].T, A[:, ok].T, np.zeros((int(ok.sum()), 1))])
    b2_ok = -np.ones(int(ok.sum()))
    A2_bok = np.hstack([B[:, ok].T, -B[:, ok].T, -np.ones((int(ok.sum()), 1))])
    b2_bok = np.zeros(int(ok.sum()))
    A2_bad = np.hstack([-A[:, ~ok].T, A[:, ~ok].T, np.zeros((int((~ok).sum()), 1))])
    b2_bad = np.full(int((~ok).sum()), B_star)
    res2 = linprog(c2, A_ub=np.vstack([A2_ok, A2_bok, A2_bad]), b_ub=np.concatenate([b2_ok, b2_bok, b2_bad]), bounds=(0, None), method="highs")
    y_raw = (res2.x[:n_bal] - res2.x[n_bal:2 * n_bal]) if res2.status == 0 else res.x[:n_bal]

    # Pick tightest rounding scale
    best = None
    for scale in (100, 1000, 10000):
        yi = np.rint(y_raw * scale).astype(np.int64)
        g = yi @ A
        b = yi @ B
        if int(g[ok].min()) <= 0:
            continue
        stats = check_4v_bounds(g, b, ok, D_bad)
        cand = (stats["adm_t_min"], stats["n0_perturbed"], scale, yi, stats)
        if best is None or cand < best:
            best = cand

    assert best is not None
    _, _, scale, yi, stats = best
    # Reduce yi by common gcd
    g_gcd = 0
    for v in yi:
        g_gcd = math.gcd(g_gcd, abs(int(v)))
    if g_gcd > 1:
        yi = yi // g_gcd
        stats = check_4v_bounds(yi @ A, yi @ B, ok, D_bad)

    bal_entries = [{"gamma": list(gammas[i]), "y": int(yi[i])} for i in range(n_bal) if yi[i] != 0]
    cert = {
        "name": name,
        "type": "4v_pure_lp_perturbed",
        "mask": mask,
        "allowed_palettes": [list(t) for t in sorted(pals)],
        "canonical_palettes": [list(t) for t in canon_pals],
        "D_bad": D_bad,
        "use_aut": False,
        "n_orbs": int(n_orbs),
        "n_ok": int(ok.sum()),
        "n_bad": int((~ok).sum()),
        "balance_terms": bal_entries,
        "stats": stats,
    }
    out_path = os.path.join(RESEARCH_DIR, filename)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
    print(f"[GEN] {filename}: nnz_y={len(bal_entries)}/{n_bal}, n0_glob={stats['n0_global']}, n0_pert={stats['n0_perturbed']} (adm t>={stats['adm_t_min']}) in {time.time()-t0:.2f}s")


def extract_f9_4v_sdp_cert():
    t0 = time.time()
    FA = {(0,1,2),(0,4,5),(1,3,5),(2,3,4),(0,1,3),(0,2,3),(0,1,4),(1,2,4),(0,2,5),(1,2,5)}
    F9 = FA - {(0, 1, 2)}
    mask, canon_pals = canonical_6_mask(F9)
    assert mask == 88662

    aut, orbs, ok, gammas, A, B = build_4v_system(F9, use_aut=True)
    n_bal, n_orbs = A.shape

    Q_blk = [np.zeros((n_orbs, 36, 36), dtype=np.int64), np.zeros((n_orbs, 36, 36), dtype=np.int64)]
    D_blk = [np.zeros((n_orbs, 36), dtype=np.int64), np.zeros((n_orbs, 36), dtype=np.int64)]
    for ti, col4 in enumerate(orbs):
        for p in itertools.permutations(range(4)):
            v0, v1, v2, v3 = p
            c01 = col4[E4[(v0, v1)]]
            c02, c12 = col4[E4[(v0, v2)]], col4[E4[(v1, v2)]]
            c03, c13 = col4[E4[(v0, v3)]], col4[E4[(v1, v3)]]
            for a in aut:
                rc = a[c01]
                if rc in (0, 3):
                    bi = 0 if rc == 0 else 1
                    f2 = a[c02] * 6 + a[c12]
                    f3 = a[c03] * 6 + a[c13]
                    Q_blk[bi][ti, f2, f3] += 1
                    D_blk[bi][ti, f2] += 1

    D_bad = 24
    ok_idx = np.where(ok)[0]
    bad_idx = np.where(~ok)[0]
    n_ok = len(ok_idx)
    n_bad = len(bad_idx)

    # Primal perturbed cutting-plane loop (maximizing B_cont min, collecting integer eigenvectors in {-4..4}^36)
    cuts = []
    cut_keys = set()
    Q_rows = []
    D_rows = []

    def add_cut(bi, v_int):
        g = 0
        for x in v_int:
            g = math.gcd(g, abs(int(x)))
        if g == 0:
            return False
        if g > 1:
            v_int = [x // g for x in v_int]
        key = (bi, tuple(v_int))
        neg_key = (bi, tuple(-x for x in v_int))
        if key in cut_keys or neg_key in cut_keys:
            return False
        cut_keys.add(key)
        v = np.array(v_int, dtype=np.int64)
        q_row = np.einsum("i,nij,j->n", v, Q_blk[bi], v)
        d_row = np.einsum("ni,i->n", D_blk[bi], v * v)
        cuts.append((bi, v_int))
        Q_rows.append(q_row)
        D_rows.append(d_row)
        return True

    A_ok = A[:, ok_idx].astype(float)
    A_bad = A[:, bad_idx].astype(float)

    # Phase 1: Collect primal cutting-plane SDP cuts + dual perturbed cutting-plane cuts on D_bad = 24
    for it in range(18):
        K = len(Q_rows)
        if K == 0:
            res_p = linprog(
                np.zeros(n_ok),
                A_eq=np.vstack([A_ok, np.ones((1, n_ok))]),
                b_eq=np.concatenate([np.zeros(n_bal), [1.0]]),
                bounds=[(0, None)] * n_ok,
                method="highs",
            )
            p_ok = res_p.x
        else:
            Qm_ok = np.array(Q_rows, dtype=float)[:, ok_idx]
            res_p = linprog(
                np.zeros(n_ok),
                A_ub=-Qm_ok,
                b_ub=np.zeros(K),
                A_eq=np.vstack([A_ok, np.ones((1, n_ok))]),
                b_eq=np.concatenate([np.zeros(n_bal), [1.0]]),
                bounds=[(0, None)] * n_ok,
                method="highs",
            )
            if not res_p.success:
                break
            p_ok = res_p.x

        added = 0
        for bi in (0, 1):
            Mb = np.tensordot(p_ok, Q_blk[bi][ok_idx], axes=(0, 0)).astype(float)
            Mb = 0.5 * (Mb + Mb.T)
            evals, evecs = np.linalg.eigh(Mb)
            for k in range(3):
                if evals[k] < -1e-7:
                    vec = evecs[:, k]
                    v_int = [int(round(x)) for x in (vec / max(np.max(np.abs(vec)), 1e-12) * 4.0)]
                    qval = float(np.array(v_int, dtype=float) @ Mb @ np.array(v_int, dtype=float))
                    if qval < -1e-7:
                        if add_cut(bi, v_int):
                            added += 1
        if added == 0:
            break

    Qm = np.array(Q_rows, dtype=np.int64)
    Dm = np.array(D_rows, dtype=np.int64)
    K = len(cuts)

    # Phase 2: Dual perturbed LP minimizing D_bad * B_g + E_ok + 0.05 * E_bad (and extra cutting-plane pass on primal duals!)
    for _pass in range(2):
        K = len(cuts)
        Qm = np.array(Q_rows, dtype=np.int64)
        Dm = np.array(D_rows, dtype=np.int64)
        B_ok = B[:, ok_idx].astype(float)
        B_bad = B[:, bad_idx].astype(float)
        c_obj = np.zeros(n_bal + K + 3)
        c_obj[n_bal + K] = float(D_bad)
        c_obj[n_bal + K + 1] = 1.0
        c_obj[n_bal + K + 2] = 0.05
        Z_ok = np.zeros((n_ok, 1))
        Z_bad = np.zeros((n_bad, 1))
        O_ok = -np.ones((n_ok, 1))
        O_bad = -np.ones((n_bad, 1))
        Aub = np.vstack([
            np.hstack([-A_ok.T, Qm[:, ok_idx].T, Z_ok, Z_ok, Z_ok]),
            np.hstack([-A_bad.T, Qm[:, bad_idx].T, O_bad, Z_bad, Z_bad]),
            np.hstack([B_ok.T, Dm[:, ok_idx].T, Z_ok, O_ok, Z_ok]),
            np.hstack([B_bad.T, Dm[:, bad_idx].T, Z_bad, Z_bad, O_bad]),
        ])
        bub = np.concatenate([-np.ones(n_ok), np.zeros(n_bad + n_ok + n_bad)])
        bounds = [(None, None)] * n_bal + [(0, None)] * K + [(0, None), (None, None), (None, None)]
        res_d = linprog(c_obj, A_ub=Aub, b_ub=bub, bounds=bounds, method="highs")
        assert res_d.status == 0
        # Inspect dual slackness marginals to add any negative PSD eigenvector on primal perturbed solution
        if _pass == 0 and hasattr(res_d, "ineqlin") and res_d.ineqlin is not None:
            marg = -res_d.ineqlin.marginals
            p_all = np.zeros(n_orbs)
            p_all[ok_idx] = np.maximum(0.0, marg[:n_ok])
            p_all[bad_idx] = np.maximum(0.0, marg[n_ok:n_ok + n_bad])
            if p_all.sum() > 1e-12:
                for bi in (0, 1):
                    Mb = np.tensordot(p_all, Q_blk[bi], axes=(0, 0)).astype(float)
                    Mb = 0.5 * (Mb + Mb.T)
                    evals, evecs = np.linalg.eigh(Mb)
                    for k in range(4):
                        if evals[k] < -1e-7:
                            vec = evecs[:, k]
                            v_int = [int(round(x)) for x in (vec / max(np.max(np.abs(vec)), 1e-12) * 4.0)]
                            qval = float(np.array(v_int, dtype=float) @ Mb @ np.array(v_int, dtype=float))
                            if qval < -1e-7:
                                add_cut(bi, v_int)

    K = len(cuts)
    Qm = np.array(Q_rows, dtype=np.int64)
    Dm = np.array(D_rows, dtype=np.int64)

    best = None
    for scale in (1000, 10000, 100000):
        yi = np.rint(res_d.x[:n_bal] * scale).astype(np.int64)
        wi = np.maximum(0, np.rint(res_d.x[n_bal:n_bal + K] * scale).astype(np.int64))
        g_gcd = 0
        for v in yi:
            g_gcd = math.gcd(g_gcd, abs(int(v)))
        for v in wi:
            g_gcd = math.gcd(g_gcd, abs(int(v)))
        if g_gcd > 1:
            yi //= g_gcd
            wi //= g_gcd
        g = yi @ A - wi @ Qm
        b = yi @ B + wi @ Dm
        if int(g[ok].min()) <= 0:
            continue
        stats = check_4v_bounds(g, b, ok, D_bad)
        cand = (stats["adm_t_min"], stats["n0_perturbed"], scale, yi, wi, stats)
        if best is None or cand < best:
            best = cand

    assert best is not None
    _, _, scale, yi, wi, stats = best
    bal_entries = [{"gamma": list(gammas[i]), "y": int(yi[i])} for i in range(n_bal) if yi[i] != 0]
    cut_entries = [{"root_color": 0 if cuts[k][0] == 0 else 3, "w": int(wi[k]), "v": cuts[k][1]} for k in range(K) if wi[k] > 0]
    cert = {
        "name": "F9 = F_A \\ {(0,1,2)}",
        "type": "4v_sdp_perturbed",
        "mask": mask,
        "allowed_palettes": [list(t) for t in sorted(F9)],
        "canonical_palettes": [list(t) for t in canon_pals],
        "D_bad": D_bad,
        "use_aut": True,
        "n_orbs": int(n_orbs),
        "n_ok": int(n_ok),
        "n_bad": int(n_bad),
        "balance_terms": bal_entries,
        "psd_cuts": cut_entries,
        "stats": stats,
    }
    out_path = os.path.join(RESEARCH_DIR, "cert_F9_4v_sdp.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
    print(f"[GEN] cert_F9_4v_sdp.json: active_cuts={len(cut_entries)}/{K}, nnz_y={len(bal_entries)}/{n_bal}, n0_glob={stats['n0_global']}, n0_pert={stats['n0_perturbed']} (adm t>={stats['adm_t_min']}) in {time.time()-t0:.2f}s")


def extract_orbit13_5v_rain1cut_cert():
    t0 = time.time()
    allowed_pals = {TRIS6[i] for i in range(20) if (242467 >> i) & 1}
    mask, canon_pals = canonical_6_mask(allowed_pals)
    assert mask == 242467

    aut_fb = [
        p
        for p in itertools.permutations(range(6))
        if {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in allowed_pals} == allowed_pals
    ]
    assert len(aut_fb) == 60

    right_cosets = []
    covered = set()
    for r in itertools.permutations(range(6)):
        if r not in covered:
            right_cosets.append(r)
            for a in aut_fb:
                covered.add(tuple(a[r[i]] for i in range(6)))

    tris5 = [(i, j, k) for i in range(5) for j in range(i + 1, 5) for k in range(j + 1, 5)]
    tri_e5 = [(fc.EDGE5_IDX[(i, j)], fc.EDGE5_IDX[(j, k)], fc.EDGE5_IDX[(i, k)]) for i, j, k in tris5]

    def is_allowed(col):
        for e1, e2, e3 in tri_e5:
            c1, c2, c3 = col[e1], col[e2], col[e3]
            if c1 != c2 and c2 != c3 and c1 != c3 and tuple(sorted((c1, c2, c3))) not in allowed_pals:
                return False
        return True

    seen = set()
    orbs5 = []
    for o in fc.enumerate_k5_orbits(6):
        for r in right_cosets:
            c2 = tuple(r[x] for x in o)
            if not is_allowed(c2):
                continue
            best = min(tuple(p[c2[pe[k]]] for k in range(10)) for p in aut_fb for pe in fc.S5_EDGE_PERMS)
            if best not in seen:
                seen.add(best)
                orbs5.append(best)
    n_orbs = len(orbs5)
    assert n_orbs == 551

    e4_in_e5 = [fc.EDGE5_IDX[(i, j)] for i in range(4) for j in range(i + 1, 4)]

    def canon_r4a(r4, a):
        return min((tuple(p[r4[pe[k]]] for k in range(6)), p[a]) for p in aut_fb for pe in fc.S3_ROOTED4_EDGE_PERMS)

    bal_map = {}
    bal_reps = []
    r4_cache = {}
    A_rows = {}
    B_rows = {}
    for oi, col in enumerate(orbs5):
        for pe in fc.S5_EDGE_PERMS:
            r4 = tuple(col[pe[e]] for e in e4_in_e5)
            c04 = col[pe[fc.EDGE5_IDX[(0, 4)]]]
            c01, c02, c03 = r4[0], r4[1], r4[2]
            for a in range(6):
                ck = r4_cache.get((r4, a))
                if ck is None:
                    ck = canon_r4a(r4, a)
                    r4_cache[(r4, a)] = ck
                if ck not in bal_map:
                    bal_map[ck] = len(bal_reps)
                    bal_reps.append(ck)
                ri = bal_map[ck]
                if ri not in A_rows:
                    A_rows[ri] = np.zeros(n_orbs, dtype=np.int64)
                    B_rows[ri] = np.zeros(n_orbs, dtype=np.int64)
                A_rows[ri][oi] += (6 if c04 == a else 0) - 1
                da = (1 if c01 == a else 0) + (1 if c02 == a else 0) + (1 if c03 == a else 0)
                B_rows[ri][oi] += 3 - 6 * da
    n_bal = len(bal_reps)
    A_bal = np.array([A_rows[i] for i in range(n_bal)], dtype=np.int64)
    B_bal = np.array([B_rows[i] for i in range(n_bal)], dtype=np.int64)

    flags_rain = []
    flag_idx = {}
    for c03 in range(6):
        for c13 in range(6):
            for c23 in range(6):
                if all(len(set(t)) < 3 or tuple(sorted(t)) in allowed_pals for t in ((0, c03, c13), (1, c03, c23), (2, c13, c23))):
                    flag_idx[(c03, c13, c23)] = len(flags_rain)
                    flags_rain.append((c03, c13, c23))
    n_fl = len(flags_rain)
    assert n_fl == 80

    face_to_p = {}
    for p in aut_fb:
        inv = [0] * 6
        for i, x in enumerate(p):
            inv[x] = i
        face_to_p[(inv[0], inv[1], inv[2])] = p

    M_rain = np.zeros((n_fl, n_fl, n_orbs), dtype=np.int64)
    D_rain = np.zeros((n_fl, n_orbs), dtype=np.int64)
    e01, e02, e12 = fc.EDGE5_IDX[(0, 1)], fc.EDGE5_IDX[(0, 2)], fc.EDGE5_IDX[(1, 2)]
    e03, e13, e23 = fc.EDGE5_IDX[(0, 3)], fc.EDGE5_IDX[(1, 3)], fc.EDGE5_IDX[(2, 3)]
    e04, e14, e24 = fc.EDGE5_IDX[(0, 4)], fc.EDGE5_IDX[(1, 4)], fc.EDGE5_IDX[(2, 4)]
    for oi, col in enumerate(orbs5):
        for pe in fc.S5_EDGE_PERMS:
            a, b, c = col[pe[e01]], col[pe[e02]], col[pe[e12]]
            if a != b and b != c and a != c:
                p = face_to_p[(a, b, c)]
                f3 = flag_idx[(p[col[pe[e03]]], p[col[pe[e13]]], p[col[pe[e23]]])]
                f4 = flag_idx[(p[col[pe[e04]]], p[col[pe[e14]]], p[col[pe[e24]]])]
                M_rain[f3, f4, oi] += 1
                D_rain[f3, oi] += 1

    # Step 0 LP feasibility point gives a single separating rain eigenvector!
    Aeq = np.vstack([A_bal.astype(float), np.ones((1, n_orbs))])
    beq = np.concatenate([np.zeros(n_bal), [1.0]])
    res0 = linprog(np.zeros(n_orbs), A_eq=Aeq, b_eq=beq, bounds=(0, None), method="highs")
    assert res0.status == 0
    mat = np.tensordot(M_rain, res0.x, axes=([2], [0]))
    mat = 0.5 * (mat + mat.T)
    evals, evecs = np.linalg.eigh(mat)

    found = None
    for k in range(4):
        if evals[k] >= -1e-7:
            continue
        vec = evecs[:, k]
        vi = np.rint(vec / np.max(np.abs(vec)) * 2.0).astype(np.int64)
        Q1 = np.einsum("i,j,ijk->k", vi, vi, M_rain).reshape(1, -1)
        D1 = np.einsum("i,ik->k", vi * vi, D_rain).reshape(1, -1)
        # Require (n0-4)*g - b >= 1 and g >= 1 at n0=5
        A_ub = np.vstack([
            np.hstack([-((5 - 4) * A_bal - B_bal).T, ((5 - 4) * Q1 + D1).T]),
            np.hstack([-A_bal.T, Q1.T]),
        ])
        b_ub = -np.ones(2 * n_orbs)
        c_obj = np.concatenate([np.zeros(n_bal), [1.0]])
        r = linprog(c_obj, A_ub=A_ub, b_ub=b_ub, bounds=[(None, None)] * n_bal + [(0, None)], method="highs")
        if not r.success:
            continue
        for scale in (100, 1000, 10000):
            yi = np.rint(r.x[:n_bal] * scale).astype(np.int64)
            wi = max(0, int(round(r.x[n_bal] * scale)))
            g_gcd = wi
            for x in yi:
                g_gcd = math.gcd(g_gcd, abs(int(x)))
            if g_gcd > 1:
                yi //= g_gcd
                wi //= g_gcd
            gi = yi @ A_bal - wi * Q1[0]
            bi = yi @ B_bal + wi * D1[0]
            min_g = int(gi.min())
            max_b = int(bi.max())
            min_n5 = int((gi - bi).min())
            if min_g > 0 and min_n5 > 0:
                found = (scale, yi, wi, vi, min_g, max_b, min_n5)
                break
        if found is not None:
            break

    assert found is not None, "Failed to find 1-cut Orbit 13 certificate"
    scale, yi, wi, vi, min_g, max_b, min_n5 = found
    bal_entries = [{"rep_r4": list(bal_reps[i][0]), "rep_c": int(bal_reps[i][1]), "y": int(yi[i])} for i in range(n_bal) if yi[i] != 0]
    cert = {
        "name": "Orbit 13 (Icosahedron / RP^2)",
        "type": "5v_rain_only_1cut_sdp",
        "mask": mask,
        "allowed_palettes": [list(t) for t in sorted(allowed_pals)],
        "canonical_palettes": [list(t) for t in canon_pals],
        "n_orbs": int(n_orbs),
        "n_flags": int(n_fl),
        "balance_terms": bal_entries,
        "psd_cuts": [{"block": "rain", "root_triangle": [0, 1, 2], "w": int(wi), "v": [int(x) for x in vi]}],
        "stats": {
            "n0_global": 5,
            "adm_t_min": 2,
            "min_g": min_g,
            "max_b": max_b,
            "min_n5_gap": min_n5,
        },
    }
    out_path = os.path.join(RESEARCH_DIR, "cert_orbit13_5v_rain1cut.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
    print(f"[GEN] cert_orbit13_5v_rain1cut.json: active_cuts=1, w={wi}, entries in [-2,2], nnz_y={len(bal_entries)}/{n_bal}, min_g={min_g}, min_n5_gap={min_n5} -> ALL n>=5 in {time.time()-t0:.2f}s")


def main():
    orb1_pals = {TRIS6[i] for i in range(20) if (1023 >> i) & 1}
    orb6_pals = {TRIS6[i] for i in range(20) if (13119 >> i) & 1}
    extract_orbit_lp_cert("Orbit 1 (mask 1023)", 1023, orb1_pals, 120, "cert_orbit1_4v_lp.json")
    extract_orbit_lp_cert("Orbit 6 (mask 13119)", 13119, orb6_pals, 120, "cert_orbit6_4v_lp.json")
    extract_f9_4v_sdp_cert()
    extract_orbit13_5v_rain1cut_cert()


if __name__ == "__main__":
    main()
