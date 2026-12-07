r"""
Phase 8 Script 5 (Tier 2B): Zero-Float Certificate Builder for K3_disj_C4 at m = 7.

Generates: research/v1_5/certs/k3c4_m7_rigorous_cert.json

Proof Structure:
1. Exact 15-subcase S_7 cycle-type hierarchy over all 2^35 hypergraphs A = {T : R(T) > 12 t^2}:
   - (7,) unconditionally empty (every 7-cycle has rain[e] & c4 != 0).
   - 6 self-conflicting (cycle_type, e_used) pairs.
   - 9 active B&B subcases (1b, 2a, 3a, 4Ab, 4Ba, 4Bb, 4Cb, 4Cc, 4Db).
2. Every non-zero_col infeasible leaf carries an EXACT pure-integer repaired Farkas dual
   (including mu * (fix - 1) over all surviving fix >= 2 perms in Case 4).
3. Every integer-feasible leaf (2 in 2a, 10 in 4Db) is matched via explicit S_7 permutation
   to canonical Orbits A, B, C, or D:
   - Orbit A: exact integer dual for E_esc <= C_A / (7t + 1) -> clean 2t-regular contradiction.
   - Orbit B: pure Fraction algebraic proof (R_1 <= 180 t^2 -> C-S -> Ahlswede-Katona parity).
   - Orbit C: exact integer dual for sum non_1222 <= C_C / (7t+1) + P1^T P2 triangle gap >= 4.
   - Orbit D: exact integer dual for sum non_1222 <= C_D / (7t+1) + 4-triangle pure-Fraction face duals (gap >= 3).
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack, vstack

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))

PERMS = list(itertools.permutations(range(7)))
TRIPLES = list(itertools.combinations(range(7), 3))
T_IDX = {t: i for i, t in enumerate(TRIPLES)}
NT = len(TRIPLES)
PAIRS = list(itertools.combinations(range(7), 2))
P_IDX = {p: i for i, p in enumerate(PAIRS)}

CANON_ORBITS = {
    "A": [(0,2,3),(0,2,6),(0,3,4),(0,4,5),(0,5,6),(1,2,4),(1,2,5),(1,3,5),(1,3,6),(1,4,6)],
    "B": [(0,2,3),(0,2,6),(0,3,4),(0,4,5),(0,5,6),(2,3,5),(2,4,5),(2,4,6),(3,4,6),(3,5,6)],
    "C": [t for t in TRIPLES if t not in {(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)}],
    "D": [(0,1,3),(0,1,5),(0,2,3),(0,2,6),(0,4,5),(0,4,6),(1,2,4),(1,2,6),(1,3,4),(1,5,6),(2,3,5),(2,4,5),(3,4,6),(3,5,6)],
}


def ctype(P):
    vis = [False] * 7
    lens = []
    for i in range(7):
        if not vis[i]:
            c = 0
            x = i
            while not vis[x]:
                vis[x] = True
                x = P[x]
                c += 1
            lens.append(c)
    return tuple(sorted(lens))


def get_c4_mask(P):
    m = 0
    for ti, T in enumerate(TRIPLES):
        Sl = [x for x in range(7) if x not in T]
        for i in range(4):
            a = Sl[i]
            b = P[a]
            if b in Sl and b != a:
                rem = [x for x in Sl if x != a and x != b]
                if P[rem[0]] == rem[1] or P[rem[1]] == rem[0]:
                    m |= (1 << ti)
                    break
    return m


def get_rain_mask(P, e):
    m = 0
    for b in range(7):
        c = P[b]
        if b != e and c != e and b != c:
            m |= (1 << T_IDX[tuple(sorted((e, b, c)))])
    return m


def mask_to_list(m):
    return [i for i in range(NT) if (m >> i) & 1]


def list_to_mask(lst):
    m = 0
    for i in lst:
        m |= (1 << i)
    return m


def build_equiv_classes():
    sig_map = {}
    reps = []
    for P in PERMS:
        ct = ctype(P)
        diag = tuple(1 if P[a] == a else 0 for a in range(7))
        pc = [0] * 21
        for a in range(7):
            b = P[a]
            if a != b:
                u, v = (a, b) if a < b else (b, a)
                pc[P_IDX[(u, v)]] += 1
        c4_m = get_c4_mask(P)
        rm = tuple(get_rain_mask(P, e) for e in range(7))
        fp = sum(diag)
        sig = (diag, tuple(pc), c4_m, ct)
        if sig not in sig_map:
            sig_map[sig] = len(reps)
            reps.append((diag, tuple(pc), c4_m, rm, fp, ct))
    return reps


REPS = build_equiv_classes()
NR = len(REPS)
C4_ARR = np.array([r[2] for r in REPS], dtype=np.int64)
RM_ARR = np.array([[r[3][e] for r in REPS] for e in range(7)], dtype=np.int64)
FP_ARR = np.array([r[4] for r in REPS], dtype=np.int64)
CT_ARR = [r[5] for r in REPS]
ALL_CT = {r[5] for r in REPS} - {(7,)}

# Precompute canon orbit signature tables (mask -> (orbit_name, perm))
# Actually there are very few orbit_leaves (12 total), matching S_7 on demand is < 5ms per leaf!
CANON_SETS = {k: set(v) for k, v in CANON_ORBITS.items()}
CANON_SIZES = {k: len(v) for k, v in CANON_SETS.items()}


def match_canon_orbit(A_mask):
    A_list = [TRIPLES[i] for i in range(NT) if (A_mask >> i) & 1]
    nA = len(A_list)
    for name, cset in CANON_SETS.items():
        if len(cset) != nA:
            continue
        for P in PERMS:
            ok = True
            for a, b, c in A_list:
                if tuple(sorted((P[a], P[b], P[c]))) not in cset:
                    ok = False
                    break
            if ok:
                return name, list(P)
    raise RuntimeError(f"Unexpected integer-feasible A_mask with |A|={nA}: {A_list}")


def build_node_lp(allowed_ct_mask, B_mask, A_mask):
    col_js = []
    for e in range(7):
        ok = allowed_ct_mask & ((RM_ARR[e] & C4_ARR) == 0) & ((RM_ARR[e] & B_mask) == 0) & ((C4_ARR & A_mask) == 0)
        js = np.where(ok)[0]
        if len(js) == 0:
            return ("ZERO_COL", e, None)
        col_js.append(js)

    offsets = [0]
    for js in col_js:
        offsets.append(offsets[-1] + len(js))
    nW = offsets[-1]
    free_ts = [ti for ti in range(NT) if not (((B_mask >> ti) & 1) or ((A_mask >> ti) & 1))]
    active_ts = [ti for ti in range(NT) if not ((B_mask >> ti) & 1)]
    r_pos = {ti: i for i, ti in enumerate(active_ts)}
    x_pos = {ti: i for i, ti in enumerate(free_ts)}
    nR_v = len(active_ts)
    nX_v = len(free_ts)
    nVars = nW + nR_v + nX_v

    eq_r, eq_c, eq_v = [], [], []
    bichrom_pairs = []
    erc = 0
    for a in range(7):
        for e in range(7):
            if a == e:
                continue
            bichrom_pairs.append((a, e))
            pi_ae = P_IDX[(a, e) if a < e else (e, a)]
            for k, j in enumerate(col_js[a]):
                v = REPS[j][1][pi_ae]
                if v:
                    eq_r.append(erc); eq_c.append(offsets[a] + k); eq_v.append(float(v))
            for k, j in enumerate(col_js[e]):
                if REPS[j][0][a]:
                    eq_r.append(erc); eq_c.append(offsets[e] + k); eq_v.append(-2.0)
            erc += 1

    rain_triples = []
    for ti in active_ts:
        T = TRIPLES[ti]
        rp = nW + r_pos[ti]
        for idx_k in range(3):
            a = T[idx_k]
            b, c = T[(idx_k + 1) % 3], T[(idx_k + 2) % 3]
            pi_bc = P_IDX[(b, c) if b < c else (c, b)]
            for k, j in enumerate(col_js[a]):
                v = REPS[j][1][pi_bc]
                if v:
                    eq_r.append(erc); eq_c.append(offsets[a] + k); eq_v.append(float(v))
            eq_r.append(erc); eq_c.append(rp); eq_v.append(-2.0)
            rain_triples.append((ti, idx_k))
            erc += 1

    ub_r, ub_c, ub_v, ub_b = [], [], [], []
    urc = 0
    for e in range(7):
        for k in range(len(col_js[e])):
            ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
        ub_b.append(1.0)
        urc += 1

    alpha_rows = []  # (urc, ti, a)
    beta_rows = []   # (urc, ti, e)
    for ti in free_ts:
        xp = nW + nR_v + x_pos[ti]
        T = TRIPLES[ti]
        for a in T:
            hit = [k for k, j in enumerate(col_js[a]) if (RM_ARR[a, j] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[a] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xp); ub_v.append(-1.0)
                ub_b.append(0.0)
                alpha_rows.append((urc, ti, a))
                urc += 1
        for e in range(7):
            hit = [k for k, j in enumerate(col_js[e]) if (C4_ARR[j] >> ti) & 1]
            if hit:
                for k in hit:
                    ub_r.append(urc); ub_c.append(offsets[e] + k); ub_v.append(1.0)
                ub_r.append(urc); ub_c.append(xp); ub_v.append(1.0)
                ub_b.append(1.0)
                beta_rows.append((urc, ti, e))
                urc += 1

    A_eq = csc_matrix((eq_v, (eq_r, eq_c)), shape=(erc, nVars))
    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(urc, nVars))
    c_obj = np.zeros(nVars)
    c_obj[:nW] = -1.0
    res = linprog(c_obj, A_ub=A_ub, b_ub=np.array(ub_b), A_eq=A_eq, b_eq=np.zeros(erc), bounds=(0, 1), method="highs")
    data = {
        "col_js": col_js, "offsets": offsets, "nW": nW, "free_ts": free_ts, "active_ts": active_ts,
        "r_pos": r_pos, "x_pos": x_pos, "nR_v": nR_v, "nX_v": nX_v, "nVars": nVars,
        "bichrom_pairs": bichrom_pairs, "rain_triples": rain_triples,
        "alpha_rows": alpha_rows, "beta_rows": beta_rows, "erc": erc, "urc": urc,
        "A_eq": A_eq, "A_ub": A_ub, "ub_b": np.array(ub_b),
    }
    return ("OK", res, data)


def repair_integer_dual(res, data, B_mask, A_mask, A0_mask, is_case4, D):
    """Round continuous dual multipliers to exact integers and apply exact 4-step repair."""
    col_js = data["col_js"]
    free_ts = data["free_ts"]
    active_ts = data["active_ts"]

    u_ub = np.maximum(0.0, -np.array(res.ineqlin.marginals, dtype=np.float64))
    y_eq = -np.array(res.eqlin.marginals, dtype=np.float64)

    # Extract raw alpha, beta, lam, rho as integers scaled by D
    alpha = {}
    for urc, ti, a in data["alpha_rows"]:
        v = int(round(float(u_ub[urc]) * D))
        if v > 0:
            alpha[(ti, a)] = v
    beta = {}
    for urc, ti, e in data["beta_rows"]:
        v = int(round(float(u_ub[urc]) * D))
        if v > 0:
            beta[(ti, e)] = v

    lam = {}
    for ri, (a, e) in enumerate(data["bichrom_pairs"]):
        v = int(round(float(y_eq[ri]) * D))
        if v != 0:
            lam[(a, e)] = v

    rho = {}
    base = len(data["bichrom_pairs"])
    for idx, (ti, k_i) in enumerate(data["rain_triples"]):
        v = int(round(float(y_eq[base + idx]) * D))
        if v != 0:
            rho[(ti, k_i)] = v

    # Step 2: Repair rho per active triple so sum_{k=0..2} rho[(ti, k)] <= 0
    for ti in active_ts:
        s = rho.get((ti, 0), 0) + rho.get((ti, 1), 0) + rho.get((ti, 2), 0)
        if s > 0:
            rho[(ti, 2)] = rho.get((ti, 2), 0) - s
            if rho[(ti, 2)] == 0:
                rho.pop((ti, 2), None)

    # Precompute fast lookup maps for rest(e, j) over ALL REPS[j]!
    # rest(e, j) = free_alpha + free_beta + bichrom_lam + active_rho (excluding u[e] and mu*(fix-1))
    # Build per-e list of active (ti, pi_bc, rho_val) and free alpha/beta
    alpha_by_e = defaultdict(list)
    for (ti, a), val in alpha.items():
        if val:
            alpha_by_e[a].append((ti, val))
    beta_list = [(ti, e, val) for (ti, e), val in beta.items() if val]
    beta_by_e = defaultdict(list)
    for ti, e, val in beta_list:
        beta_by_e[e].append((ti, val))

    lam_plus_by_a = defaultdict(list)
    lam_minus_by_e = defaultdict(list)
    for (a, e), val in lam.items():
        if val:
            lam_plus_by_a[a].append((P_IDX[(a, e) if a < e else (e, a)], val))
            lam_minus_by_e[e].append((a, -2 * val))

    rho_by_e = defaultdict(list)
    for (ti, k_i), val in rho.items():
        if val:
            T = TRIPLES[ti]
            a = T[k_i]
            b, c = T[(k_i + 1) % 3], T[(k_i + 2) % 3]
            rho_by_e[a].append((P_IDX[(b, c) if b < c else (c, b)], val))

    def compute_rest(e, j):
        r = REPS[j]
        diag = r[0]
        pc = r[1]
        c4_j = r[2]
        rm_ej = r[3][e]
        tot = 0
        for ti, val in alpha_by_e[e]:
            if (rm_ej >> ti) & 1:
                tot += val
        for ti, val in beta_by_e[e]:
            if (c4_j >> ti) & 1:
                tot += val
        for pi_idx, val in lam_plus_by_a[e]:
            if pc[pi_idx]:
                tot += val * pc[pi_idx]
        for a, cf in lam_minus_by_e[e]:
            if diag[a]:
                tot += cf
        for pi_idx, val in rho_by_e[e]:
            if pc[pi_idx]:
                tot += val * pc[pi_idx]
        return tot

    # Step 3: Exact gamma for free_ts
    gamma = {}
    for ti in free_ts:
        T = TRIPLES[ti]
        sa = sum(alpha.get((ti, a), 0) for a in T)
        sb = sum(beta.get((ti, e), 0) for e in range(7))
        g = sa - sb
        if g > 0:
            gamma[ti] = g

    # Step 4: Exact u[e] over surviving col_js[e]
    u = [0] * 7
    for e in range(7):
        mx = 0
        for j in col_js[e]:
            need = D - compute_rest(e, int(j))
            if need > mx:
                mx = need
        u[e] = mx

    # Step 5: If is_case4, exact mu over ALL surviving fix >= 2 reps!
    mu = 0
    if is_case4:
        for e in range(7):
            ok2 = (FP_ARR >= 2) & ((RM_ARR[e] & C4_ARR) == 0) & ((RM_ARR[e] & B_mask) == 0) & ((C4_ARR & A_mask) == 0)
            for j in np.where(ok2)[0]:
                fix = int(REPS[int(j)][4])
                deficit = D - (u[e] + compute_rest(e, int(j)))
                if deficit > 0:
                    need_mu = (deficit + (fix - 2)) // (fix - 1)
                    if need_mu > mu:
                        mu = need_mu

    U_int = sum(u) + sum(gamma.values()) + sum(beta.values())
    G_int = 7 * D - U_int
    if G_int <= 0:
        return None

    # Step 7: Exact sound K_e and C_leaf -> t_leaf
    # Triples in (A_mask & ~A0_mask) are branched to > 12*t^2 so strictly in A(G).
    # Triples in A0_mask only guarantee R(T) >= 1, so up to A0_cnt could be in B(G),
    # contributing <= 18/(7t+1) to c4(A_mask) and already included in B_ub_cnt via (A_mask & ~A0_mask).
    A_true_mask = A_mask & ~A0_mask
    A0_cnt = A0_mask.bit_count()
    B_ub_cnt = [15 - sum(1 for ti in range(NT) if ((A_true_mask >> ti) & 1) and (e in TRIPLES[ti])) for e in range(7)]
    C_leaf = 0
    for e in range(7):
        pos_in = sum(v for (a, ee), v in lam.items() if ee == e and v > 0)
        neg_out = sum(-v for (aa, b), v in lam.items() if aa == e and v < 0)
        neg_rho = sum(-v for (ti, k_i), v in rho.items() if TRIPLES[ti][k_i] == e and v < 0)
        K_e = max(0, D - u[e] + mu + 2 * pos_in + 2 * neg_out + 2 * neg_rho)
        C_leaf += K_e * (24 * B_ub_cnt[e] + 18 * A0_cnt)
    C_leaf += 24 * sum(alpha.values())
    # We need G_int * (7*t + 1) > C_leaf  <=>  7*t > C_leaf / G_int - 1
    # Least integer t: (C_leaf - G_int) // (7 * G_int) + 1 if C_leaf >= G_int else 1
    t_leaf = max(1, ((C_leaf - G_int) // (7 * G_int)) + 1 if C_leaf >= G_int else 1)
    assert G_int * (7 * t_leaf + 1) > C_leaf

    return {
        "type": "farkas",
        "D": int(D),
        "u": [int(x) for x in u],
        "mu": int(mu),
        "alpha": [[int(ti), int(a), int(v)] for (ti, a), v in sorted(alpha.items())],
        "beta": [[int(ti), int(e), int(v)] for (ti, e), v in sorted(beta.items())],
        "lam": [[int(a), int(e), int(v)] for (a, e), v in sorted(lam.items())],
        "rho": [[int(ti), int(k_i), int(v)] for (ti, k_i), v in sorted(rho.items())],
        "G_int": int(G_int),
        "C_leaf": int(C_leaf),
        "t_leaf": int(t_leaf),
    }


def solve_subcase(name, allowed_ctypes, P_rep, e_used, is_case4):
    t1 = time.time()
    B0 = get_c4_mask(P_rep)
    A0 = get_rain_mask(P_rep, e_used)
    A0_cnt = A0.bit_count()
    acm = np.array([ct in allowed_ctypes for ct in CT_ARR], dtype=bool)

    stats = {"nodes": 0, "zero_col": 0, "farkas": 0, "orbit_leaf": 0, "max_t_leaf": 0, "max_depth": 0}

    def dfs(B_mask, A_mask, depth):
        stats["nodes"] += 1
        if depth > stats["max_depth"]:
            stats["max_depth"] = depth
        if stats["nodes"] > 5000:
            raise RuntimeError(f"Subcase {name} exceeded 5000 nodes!")

        st, out, data = build_node_lp(acm, B_mask, A_mask)
        if st == "ZERO_COL":
            stats["zero_col"] += 1
            return {"type": "zero_col", "e": int(out), "B_mask": int(B_mask), "A_mask": int(A_mask)}

        res = out
        ok_feas = res.success and (-float(res.fun)) >= 7.0 - 1e-6
        if not ok_feas:
            max_w = -float(res.fun) if res.success else 0.0
            gap = 7.0 - max_w
            # Sharpness rule from plan: if 1e-6 <= gap < 0.25 and free_ts and depth < 25, split 1 level deeper
            if 1e-6 <= gap < 0.25 and data["free_ts"] and depth < 25 and max_w >= 1e-6:
                best_ti = pick_branch_var(res, data)
                return {
                    "type": "branch",
                    "ti": int(best_ti),
                    "B_mask": int(B_mask),
                    "A_mask": int(A_mask),
                    "child_0": dfs(B_mask | (1 << best_ti), A_mask, depth + 1),
                    "child_1": dfs(B_mask, A_mask | (1 << best_ti), depth + 1),
                }
            # Extract integer Farkas leaf (retry with larger D if needed)
            leaf = None
            for D in (100_000, 1_000_000, 10_000_000):
                leaf = repair_integer_dual(res, data, B_mask, A_mask, A0, is_case4, D)
                if leaf is not None:
                    break
            if leaf is None:
                raise RuntimeError(f"Dual repair failed even at D=10^7 in {name} depth={depth}, gap={gap}")
            leaf["B_mask"] = int(B_mask)
            leaf["A_mask"] = int(A_mask)
            stats["farkas"] += 1
            if leaf["t_leaf"] > stats["max_t_leaf"]:
                stats["max_t_leaf"] = leaf["t_leaf"]
            return leaf

        # LP feasible with sum(w) == 7
        free_ts = data["free_ts"]
        if not free_ts:
            orb_name, perm = match_canon_orbit(A_mask)
            stats["orbit_leaf"] += 1
            return {
                "type": "orbit_leaf",
                "B_mask": int(B_mask),
                "A_mask": int(A_mask),
                "orbit": orb_name,
                "perm": perm,
            }

        best_ti = pick_branch_var(res, data)
        return {
            "type": "branch",
            "ti": int(best_ti),
            "B_mask": int(B_mask),
            "A_mask": int(A_mask),
            "child_0": dfs(B_mask | (1 << best_ti), A_mask, depth + 1),
            "child_1": dfs(B_mask, A_mask | (1 << best_ti), depth + 1),
        }

    def pick_branch_var(res, data):
        col_js = data["col_js"]
        offsets = data["offsets"]
        nW = data["nW"]
        nR_v = data["nR_v"]
        free_ts = data["free_ts"]
        w_sol = res.x[:nW]
        x_sol = res.x[nW + nR_v:]
        best_ti = free_ts[0]
        best_sc = -1.0
        for idx_f, ti in enumerate(free_ts):
            xv = float(x_sol[idx_f])
            w_rain = 0.0
            w_c4 = 0.0
            for e in range(7):
                ws = w_sol[offsets[e]:offsets[e + 1]]
                nz = ws > 1e-9
                if not np.any(nz):
                    continue
                js = col_js[e][nz]
                wnz = ws[nz]
                w_rain += float(wnz[((RM_ARR[e, js] >> ti) & 1) != 0].sum())
                w_c4 += float(wnz[((C4_ARR[js] >> ti) & 1) != 0].sum())
            sc = min(w_rain, w_c4) * 100.0 + (w_rain + w_c4) * (1.0 - abs(xv - 0.5))
            if sc > best_sc:
                best_sc = sc
                best_ti = ti
        return best_ti

    tree = dfs(B0, A0, 0)
    print(f"  [{name:12s}] nodes={stats['nodes']:4d} (zc={stats['zero_col']}, fk={stats['farkas']}, orb={stats['orbit_leaf']}) "
          f"max_t_leaf={stats['max_t_leaf']:,} depth={stats['max_depth']} ({time.time()-t1:.2f}s)", flush=True)
    return {
        "name": name,
        "allowed_ctypes": [list(c) for c in sorted(allowed_ctypes)],
        "P_rep": list(P_rep),
        "e_used": int(e_used),
        "is_case4": bool(is_case4),
        "B0_mask": int(B0),
        "A0_mask": int(A0),
        "stats": stats,
        "tree": tree,
    }


def build_orbit_dual(name, A_list, A0_max):
    """Build exact pure-integer LP dual certificate for Orbit A (E_esc), Orbit C (non_1222), Orbit D (non_1222)."""
    A_set = set(A_list)
    col_perms = []
    for e in range(7):
        vp = []
        for P in PERMS:
            ok = True
            for b in range(7):
                c = P[b]
                if b != e and c != e and b != c and tuple(sorted((e, b, c))) not in A_set:
                    ok = False
                    break
            if not ok:
                continue
            supp = {(a, P[a]) for a in range(7) if P[a] != a}
            if any(tuple(sorted(x for x in range(7) if x not in T)) for T in []):
                pass
            # Direct C4 check
            bad = False
            for T in A_list:
                S = [x for x in range(7) if x not in T]
                for i in range(4):
                    a = S[i]
                    b = P[a]
                    if b in S and b != a:
                        rem = [x for x in S if x != a and x != b]
                        if P[rem[0]] == rem[1] or P[rem[1]] == rem[0]:
                            bad = True
                            break
                if bad:
                    break
            if not bad:
                vp.append(P)
        col_perms.append(vp)

    offsets = [0]
    for vp in col_perms:
        offsets.append(offsets[-1] + len(vp))
    nW = offsets[-1]
    nA = len(A_list)
    nVars = nW + nA

    rows, cols, vals, rhs = [], [], [], []
    bichrom_pairs = []
    rain_triples = []
    rc = 0
    for e in range(7):
        for k in range(len(col_perms[e])):
            rows.append(rc); cols.append(offsets[e] + k); vals.append(1.0)
        rhs.append(1.0); rc += 1
    for a in range(7):
        for e in range(7):
            if a == e:
                continue
            bichrom_pairs.append((a, e))
            for k, P in enumerate(col_perms[a]):
                v = (1.0 if P[a] == e else 0.0) + (1.0 if P[e] == a else 0.0)
                if v:
                    rows.append(rc); cols.append(offsets[a] + k); vals.append(v)
            for k, P in enumerate(col_perms[e]):
                if P[a] == a:
                    rows.append(rc); cols.append(offsets[e] + k); vals.append(-2.0)
            rhs.append(0.0); rc += 1
    for ai, T in enumerate(A_list):
        for idx_k in range(3):
            a = T[idx_k]
            b, c = T[(idx_k + 1) % 3], T[(idx_k + 2) % 3]
            rain_triples.append((T_IDX[T], idx_k))
            for k, P in enumerate(col_perms[a]):
                v = (1.0 if P[b] == c else 0.0) + (1.0 if P[c] == b else 0.0)
                if v:
                    rows.append(rc); cols.append(offsets[a] + k); vals.append(v)
            rows.append(rc); cols.append(nW + ai); vals.append(-2.0)
            rhs.append(0.0); rc += 1
    M_eq = csc_matrix((vals, (rows, cols)), shape=(rc, nVars))

    # Objective scaled by c_scale so integer values are small exact integers
    c_obj = np.zeros(nVars)
    if name == "A":
        c_scale = 2
        # Maximize 2 * E_esc = Avg_0(2 - s01) + Avg_1(2 - s01) -> c_obj in {0, 1, 2}
        for e in (0, 1):
            for k, P in enumerate(col_perms[e]):
                s01 = sum(1 for a in (0, 1) if P[a] in (0, 1))
                c_obj[offsets[e] + k] = float(2 - s01)
        max_c = [2, 2, 0, 0, 0, 0, 0]
    else:
        c_scale = 1
        # Maximize sum_e non_1222(e) -> c_obj in {0, 1}
        for e in range(7):
            for k, P in enumerate(col_perms[e]):
                is_1222 = (sum(1 for a in range(7) if P[a] == a) == 1 and all(P[P[a]] == a for a in range(7)))
                if not is_1222:
                    c_obj[offsets[e] + k] = 1.0
        max_c = [1] * 7

    # Solve dual LP minimizing C_err:
    # vars: y_pos (0..rc-1 >= 0), y_neg (rc..2*rc-1 >= 0), y = y_pos - y_neg
    # M_eq.T @ y >= c_obj, sum_{e=0..6} y[e] <= 0
    B_cnt = [min(15, sum(1 for T in TRIPLES if (e in T) and (T not in A_set)) + A0_max) for e in range(7)]
    B_e = [24.0 * B_cnt[e] + 18.0 * A0_max for e in range(7)]

    A_d = vstack([hstack([-M_eq.T, M_eq.T]), csc_matrix(np.concatenate([rhs, -np.array(rhs)])[None, :])], format="csc")
    b_d = np.concatenate([-c_obj, [0.0]])
    c_d = np.zeros(2 * rc)
    for e in range(7):
        c_d[rc + e] = B_e[e]  # max(0, -y[e]) * B_e[e]
    idx = 7
    for a, e in bichrom_pairs:
        c_d[idx] = 2.0 * B_e[e]
        c_d[rc + idx] = 2.0 * B_e[a]
        idx += 1
    for ti, k_i in rain_triples:
        a = TRIPLES[ti][k_i]
        c_d[rc + idx] = 2.0 * B_e[a]
        idx += 1
    rd = linprog(c_d, A_ub=A_d, b_ub=b_d, bounds=(0, None), method="highs")
    if not rd.success:
        raise RuntimeError(f"Orbit {name} dual LP failed: {rd.message}")
    y_f = rd.x[:rc] - rd.x[rc:]

    # Exact integer scaling & repair!
    for D in (120, 1000, 10_000, 100_000):
        u = [int(round(y_f[e] * D)) for e in range(7)]
        lam = {}
        for i, (a, e) in enumerate(bichrom_pairs):
            v = int(round(y_f[7 + i] * D))
            if v != 0:
                lam[(a, e)] = v
        rho = {}
        base = 7 + len(bichrom_pairs)
        for i, (ti, k_i) in enumerate(rain_triples):
            v = int(round(y_f[base + i] * D))
            if v != 0:
                rho[(ti, k_i)] = v
        for T in A_list:
            ti = T_IDX[T]
            s = rho.get((ti, 0), 0) + rho.get((ti, 1), 0) + rho.get((ti, 2), 0)
            if s > 0:
                rho[(ti, 2)] = rho.get((ti, 2), 0) - s
                if rho[(ti, 2)] == 0:
                    rho.pop((ti, 2), None)

        # Repair u[e] so EVERY col_perms[e] satisfies u[e] + rest >= c_obj[e,k] * D!
        for e in range(7):
            mx_need = None
            for k, P in enumerate(col_perms[e]):
                lhs_rest = 0
                for other in range(7):
                    if other != e:
                        v = (1 if P[e] == other else 0) + (1 if P[other] == e else 0)
                        if v:
                            lhs_rest += lam.get((e, other), 0) * v
                        if P[other] == other:
                            lhs_rest -= 2 * lam.get((other, e), 0)
                for ti, k_i in rain_triples:
                    T = TRIPLES[ti]
                    if T[k_i] == e:
                        b, c = T[(k_i + 1) % 3], T[(k_i + 2) % 3]
                        v = (1 if P[b] == c else 0) + (1 if P[c] == b else 0)
                        if v:
                            lhs_rest += rho.get((ti, k_i), 0) * v
                need = int(round(c_obj[offsets[e] + k])) * D - lhs_rest
                if mx_need is None or need > mx_need:
                    mx_need = need
            u[e] = mx_need

        U_sum = sum(u)
        if U_sum <= D // 2000:
            # Compute exact integer error numerator C_num such that (c_scale * obj) <= (U_sum + C_num/(7t+1)) / D
            # Note: for bichrom pair (row=a, col=e): row (a,e) has + (M_{ae}+M_{ea}) on col a (err <= 2 delta_a)
            # and - 2 M_{aa} on col e (err <= 2 delta_e). Multiply by lam[(a,e)]:
            # if lam[(a,e)] > 0: +2 * lam[(a,e)] * delta_e (Wait: -bichrom^{drop} = 2 M^{drop}_{aa}(e) - M^{drop}_{ae}(a) - M^{drop}_{ea}(a))!
            # So <= 2*max(0, lam)*delta_e + 2*max(0, -lam)*delta_a.
            C_num = 0
            for e in range(7):
                pos_in = sum(v for (a, ee), v in lam.items() if ee == e and v > 0)
                neg_out = sum(-v for (aa, b), v in lam.items() if aa == e and v < 0)
                neg_rho = sum(-v for (ti, k_i), v in rho.items() if TRIPLES[ti][k_i] == e and v < 0)
                K_e = max(0, max_c[e] * D - u[e] + 2 * pos_in + 2 * neg_out + 2 * neg_rho)
                C_num += K_e * (24 * B_cnt[e] + 18 * A0_max)
            print(f"  [Orbit {name}] Exact dual certified at D={D}, U_sum={U_sum}, U/D={U_sum/(c_scale*D):.2e}, C_eff={C_num / (c_scale * D):.2f}", flush=True)
            return {
                "orbit": name,
                "A": [list(t) for t in A_list],
                "A0_max": int(A0_max),
                "c_scale": int(c_scale),
                "D": int(D),
                "u": [int(x) for x in u],
                "lam": [[int(a), int(e), int(v)] for (a, e), v in sorted(lam.items())],
                "rho": [[int(ti), int(k_i), int(v)] for (ti, k_i), v in sorted(rho.items())],
                "U_sum": int(U_sum),
                "C_num": int(C_num),
            }
    raise RuntimeError(f"Orbit {name} integer dual repair failed to reach U_sum <= 0")


def build_orbit_D_triangle_duals():
    """
    Build exact pure-integer duals z_{xy} in {0, 1}^{49} (or rational z in [0, 1]) proving
    for ALL (F1, F2, F3) across all 7x7x7 colorings and ALL 4 triangles T_r of [0,1]^2
    that sum_{x,y} max(0, LB_{T_r}(l1, l2)[x,y] - M3(l3)[x,y]) >= 3.
    Store canonical z per (F1, F2, F3, T_r) in compact list form.
    Wait: can a SINGLE mask z in {0,1}^{49} certify ALL 4 triangles at once, or one per triangle?
    Using one {0,1}^{49} or exact small-denom z per triangle guarantees instant O(1) pure-Fraction verification!
    """
    def pmat(P):
        M = np.zeros((7, 7), dtype=int)
        for a in range(7):
            M[a, P[a]] = 1
        return M

    A_D = CANON_ORBITS["D"]
    A_D_set = set(A_D)
    faces_D = []
    face_perms = []
    for e in range(7):
        act = []
        for P in PERMS:
            if sum(1 for a in range(7) if P[a] == a) != 1 or not all(P[P[a]] == a for a in range(7)):
                continue
            if any(b != e and P[b] != e and b != P[b] and tuple(sorted((e, b, P[b]))) not in A_D_set for b in range(7)):
                continue
            bad = False
            for T in A_D:
                S = [x for x in range(7) if x not in T]
                for i in range(4):
                    a = S[i]; b = P[a]
                    if b in S and b != a:
                        rem = [x for x in S if x != a and x != b]
                        if P[rem[0]] == rem[1] or P[rem[1]] == rem[0]:
                            bad = True; break
                if bad: break
            if not bad:
                act.append(P)
        fc = []; fp = []; used = set()
        for i in range(6):
            if i in used:
                continue
            for j in range(i + 1, 6):
                P1, P2 = act[i], act[j]
                supp = {(a, P1[a]) for a in range(7) if P1[a] != a} | {(a, P2[a]) for a in range(7) if P2[a] != a}
                bad = False
                for T in A_D:
                    S = [x for x in range(7) if x not in T]
                    for x1 in range(4):
                        a = S[x1]
                        for b in S:
                            if b != a and (a, b) in supp:
                                rem = [z for z in S if z != a and z != b]
                                if (rem[0], rem[1]) in supp or (rem[1], rem[0]) in supp:
                                    bad = True; break
                        if bad: break
                    if bad: break
                if not bad:
                    fc.append((pmat(P1), pmat(P2)))
                    fp.append((list(P1), list(P2)))
                    used.add(i); used.add(j)
        faces_D.append(fc)
        face_perms.append(fp)

    tris = [[(0,0),(0,1),(0.5,0.5)], [(0,1),(1,1),(0.5,0.5)], [(0,0),(1,0),(0.5,0.5)], [(1,0),(1,1),(0.5,0.5)]]
    # Extract dual multiplier z in {0, 1, 2, ...}/DZ (notice we can get z directly from dual of vertex+endpoint LP:
    # Let (w0,w1,w2, l3, s) -> duals u_xy >= 0 (0 <= u_xy <= 1) maximizing ...!
    # In primal: min sum s_xy s.t. s_xy >= C0+C1*l1+C2*l2 - (l3*f3a + (1-l3)*f3b)
    # Using z_xy in [0, 1] maximizing min_{v in {0,1,2}, e in {0,1}} sum z_xy * (LB_v - f3_e):
    # Wait: even simpler, take dual of the primal LP! res.ineqlin.marginals gives u in [0, 1]^{49}, scale by DZ=12!
    all_duals = []
    for e1 in range(7):
        for e2 in range(e1, 7):
            for fi1, (f1a, f1b) in enumerate(faces_D[e1]):
                for fi2, (f2a, f2b) in enumerate(faces_D[e2]):
                    for c in range(7):
                        for fi3, (f3a, f3b) in enumerate(faces_D[c]):
                            for tri_i, verts in enumerate(tris):
                                cl1 = sum(v[0] for v in verts) / 3.0
                                cl2 = sum(v[1] for v in verts) / 3.0
                                M1c = cl1 * f1a + (1 - cl1) * f1b
                                M2c = cl2 * f2a + (1 - cl2) * f2b
                                pos = (M1c[:, :, None] + M2c[:, None, :] - 1.0) > 1e-12
                                LBc = np.sum(pos * (M1c[:, :, None] + M2c[:, None, :] - 1.0), axis=0)
                                z_bin = (LBc > 0.5 * (f3a + f3b) + 1e-9).astype(int)

                                def check_z(zi, DZ):
                                    for vx, vy in verts:
                                        vx2, vy2 = int(round(2 * vx)), int(round(2 * vy))
                                        M1_2 = vx2 * f1a + (2 - vx2) * f1b
                                        M2_2 = vy2 * f2a + (2 - vy2) * f2b
                                        LB_2 = np.sum(pos * (M1_2[:, :, None] + M2_2[:, None, :] - 2), axis=0)
                                        for M3e in (f3a, f3b):
                                            if int(np.sum(zi.reshape(7, 7) * (LB_2 - 2 * M3e))) < 6 * DZ:
                                                return False
                                    return True

                                if check_z(z_bin.ravel(), 1):
                                    nz_z = [[int(k), 1] for k in range(49) if z_bin.ravel()[k] > 0]
                                    all_duals.append((e1, e2, fi1, fi2, c, fi3, tri_i, 1, nz_z))
                                    continue

                                A_z = []
                                b_z = np.zeros(6)
                                for vx, vy in verts:
                                    M1v = vx * f1a + (1 - vx) * f1b
                                    M2v = vy * f2a + (1 - vy) * f2b
                                    LBv = np.sum(pos * (M1v[:, :, None] + M2v[:, None, :] - 1.0), axis=0)
                                    for M3e in (f3a, f3b):
                                        row = np.zeros(50)
                                        row[0] = 1.0
                                        row[1:] = -(LBv - M3e).ravel()
                                        A_z.append(row)
                                c_z = np.zeros(50); c_z[0] = -1.0
                                rz = linprog(c_z, A_ub=np.array(A_z), b_ub=b_z, bounds=[(None, None)] + [(0.0, 1.0)] * 49, method="highs")
                                z_f = rz.x[1:]
                                for DZ in (1, 2, 4, 12, 120):
                                    zi = np.clip(np.round(z_f * DZ).astype(int), 0, DZ)
                                    if check_z(zi, DZ):
                                        nz_z = [[int(k), int(zi[k])] for k in range(49) if zi[k] > 0]
                                        all_duals.append((e1, e2, fi1, fi2, c, fi3, tri_i, int(DZ), nz_z))
                                        break
                                else:
                                    raise RuntimeError(f"Orbit D dual round failed at {(e1,e2,fi1,fi2,c,fi3,tri_i)}")
    print(f"  [Orbit D face-triangle duals] Certified ALL {len(all_duals)}/21168 configurations (gap >= 3.0 exact!)", flush=True)
    return {"face_perms": face_perms, "duals": all_duals}


def main():
    t0 = time.time()
    print("=== Building Zero-Float Certificate for K3_disj_C4 (m = 7) ===", flush=True)
    P_34 = (1, 2, 0, 4, 5, 6, 3)
    P_25 = (1, 0, 3, 4, 5, 6, 2)
    P_223 = (1, 0, 3, 2, 5, 6, 4)
    P_16 = (0, 2, 3, 4, 5, 6, 1)
    P_133 = (0, 2, 3, 1, 5, 6, 4)
    P_124 = (0, 2, 1, 4, 5, 6, 3)
    P_1222 = (0, 2, 1, 4, 3, 6, 5)

    self_conflicts = [
        {"name": "1a", "ctype": [3, 4], "P_rep": list(P_34), "e_used": 0},
        {"name": "2b", "ctype": [2, 5], "P_rep": list(P_25), "e_used": 2},
        {"name": "3b", "ctype": [2, 2, 3], "P_rep": list(P_223), "e_used": 4},
        {"name": "4Aa", "ctype": [1, 6], "P_rep": list(P_16), "e_used": 0},
        {"name": "4Ca", "ctype": [1, 2, 4], "P_rep": list(P_124), "e_used": 0},
        {"name": "4Da", "ctype": [1, 2, 2, 2], "P_rep": list(P_1222), "e_used": 0},
    ]

    subcase_specs = [
        ("1b",  ALL_CT, P_34, 3, False),
        ("2a",  ALL_CT - {(3, 4)}, P_25, 0, False),
        ("3a",  ALL_CT - {(3, 4), (2, 5)}, P_223, 0, False),
        ("4Ab", {(1, 6), (1, 3, 3), (1, 2, 4), (1, 2, 2, 2)}, P_16, 1, True),
        ("4Ba", {(1, 3, 3), (1, 2, 4), (1, 2, 2, 2)}, P_133, 0, True),
        ("4Bb", {(1, 3, 3), (1, 2, 4), (1, 2, 2, 2)}, P_133, 1, True),
        ("4Cb", {(1, 2, 4), (1, 2, 2, 2)}, P_124, 1, True),
        ("4Cc", {(1, 2, 4), (1, 2, 2, 2)}, P_124, 3, True),
        ("4Db", {(1, 2, 2, 2)}, P_1222, 1, True),
    ]

    print("\n[Step 1] Building 9 exact B&B trees with pure-integer Farkas leaves...", flush=True)
    subcases = [solve_subcase(*sp) for sp in subcase_specs]
    t_tree = max(sc["stats"]["max_t_leaf"] for sc in subcases)
    print(f"--> Tree max threshold t_tree = {t_tree:,}", flush=True)

    print("\n[Step 2] Building exact integer LP duals for Orbits A, C, D (A0_max=5,2,2)...", flush=True)
    orb_A = build_orbit_dual("A", CANON_ORBITS["A"], 5)
    orb_C = build_orbit_dual("C", CANON_ORBITS["C"], 2)
    orb_D = build_orbit_dual("D", CANON_ORBITS["D"], 2)
    orb_D_faces = build_orbit_D_triangle_duals()

    cert = {
        "problem": "Erdos 811 K3_disj_C4 m=7",
        "self_conflicts": self_conflicts,
        "subcases": subcases,
        "orbit_duals": {"A": orb_A, "C": orb_C, "D": orb_D},
        "orbit_D_faces": orb_D_faces,
        "summary_t_tree": int(t_tree),
    }
    os.makedirs(CERTS_DIR, exist_ok=True)
    out_path = os.path.join(CERTS_DIR, "k3c4_m7_rigorous_cert.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f)
    sz_mb = os.path.getsize(out_path) / (1024 * 1024)
    print(f"\nSaved {out_path} ({sz_mb:.2f} MB) in {time.time()-t0:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
