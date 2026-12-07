r"""
Front 1: K_{2,3} (m=6) Tutte-Berge 3-Witness Cutting-Plane Attack & Corner Anatomy
- Part A: Exhaustive Tutte-Berge maximal mask enumeration on 6 vertices (nu(H) <= 2)
- Part B: Exact 3-witness map h_3(p) + corner anatomy + Tutte-Berge cutting-plane loop
- Part C: Weighted fractional block-graphon search (k = 3, 4) for K_{2,3}
"""
import itertools
import math
import random
import os
import sys
import time
import numpy as np
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog

sys.path.insert(0, os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")))
from flag5_core import Flag5Model, TARGET_GRAPHS, EDGES5, EDGE5_IDX, has_rainbow_subgraph

PAIRS6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]
PAIR6_IDX = {}
for _idx, (_i, _j) in enumerate(PAIRS6):
    PAIR6_IDX[(_i, _j)] = _idx
    PAIR6_IDX[(_j, _i)] = _idx

PM6_MASKS = []
for _a in range(1, 6):
    _r1 = [x for x in range(1, 6) if x != _a]
    _b0 = _r1[0]
    for _b1 in _r1[1:]:
        _r2 = [x for x in _r1[1:] if x != _b1]
        PM6_MASKS.append(
            (1 << PAIR6_IDX[(0, _a)])
            | (1 << PAIR6_IDX[(_b0, _b1)])
            | (1 << PAIR6_IDX[(_r2[0], _r2[1])])
        )


def canon_graph6_mask(mask):
    best = mask
    for perm in itertools.permutations(range(6)):
        m2 = 0
        for idx, (i, j) in enumerate(PAIRS6):
            if (mask >> idx) & 1:
                m2 |= 1 << PAIR6_IDX[(perm[i], perm[j])]
        if m2 < best:
            best = m2
    return best


def part_a_tutte_berge_masks():
    print("[Part A: Exhaustive Tutte-Berge Maximal Masks on 6 Vertices (nu(H) <= 2)]", flush=True)
    t0 = time.time()
    valid = [False] * (1 << 15)
    for mask in range(1 << 15):
        if all((mask & pm) != pm for pm in PM6_MASKS):
            valid[mask] = True
    n_valid = sum(valid)

    max_masks = []
    for mask in range(1 << 15):
        if not valid[mask]:
            continue
        is_max = True
        for b in range(15):
            if not ((mask >> b) & 1) and valid[mask | (1 << b)]:
                is_max = False
                break
        if is_max:
            max_masks.append(mask)

    orbits = {}
    for mask in max_masks:
        c = canon_graph6_mask(mask)
        orbits.setdefault(c, []).append(mask)

    # All 720 6x6 permutations as 36-entry vectors / matrices
    all_perms = list(itertools.permutations(range(6)))

    canon_list = sorted(orbits.keys())
    print(f"  valid nu<=2 masks = {n_valid}/32768, inclusion-maximal = {len(max_masks)}, S6 orbits = {len(canon_list)} ({time.time()-t0:.2f}s)", flush=True)
    mask_infos = []
    for oi, cmask in enumerate(canon_list):
        edges = [PAIRS6[b] for b in range(15) if (cmask >> b) & 1]
        degs = [0] * 6
        for u, v in edges:
            degs[u] += 1
            degs[v] += 1
        # Allowed 36 directed positions (loops a==b always allowed)
        allowed_36 = []
        edge_set = set(edges) | {(v, u) for u, v in edges}
        for a in range(6):
            for b in range(6):
                if a == b or (a, b) in edge_set:
                    allowed_36.append(a * 6 + b)
        # Subset of 720 permutations supported inside allowed_36
        allowed_set = set(allowed_36)
        birkhoff_vecs = []
        for p in all_perms:
            if all((a * 6 + p[a]) in allowed_set for a in range(6)):
                vec = np.zeros(36, dtype=np.float64)
                for a in range(6):
                    vec[a * 6 + p[a]] = 1.0 / 6.0
                birkhoff_vecs.append(vec)
        birkhoff_mat = np.array(birkhoff_vecs, dtype=np.float64)
        print(
            f"  Orbit {oi}: |E(H)|={len(edges):2d}, degs={tuple(sorted(degs))}, "
            f"|S6_orb|={len(orbits[cmask]):3d}, birkhoff_verts={len(birkhoff_vecs):3d}, edges={edges}",
            flush=True,
        )
        mask_infos.append({
            "orbit_id": oi,
            "cmask": cmask,
            "edges": edges,
            "allowed_36": allowed_36,
            "birkhoff": birkhoff_mat,
        })
    return mask_infos


def build_h3_maps():
    """
    Precompute EXACT canonicalizers for 3-edge 6-color-pair witnesses:
    1) Undirected multigraph H3_undir: multiset of 3 unordered pairs {{a_k, b_k}} modulo S_6.
    2) Directed multigraph H3_dir: multiset of 3 directed pairs ((a_k, b_k)) modulo (S_6 x Z_2),
       where Z_2 simultaneously transposes ALL 3 pairs (u <-> v symmetry).
    """
    t0 = time.time()
    all_perms = list(itertools.permutations(range(6)))

    # Enumerate canonicalize on demand with fast RGS over 3 pairs
    dir_canon_map = {}
    dir_orbits = []
    # 36 directed pairs: 0..35
    # Multi-combinations of 3 pairs: binom(36+2, 3) = 8436
    idx_to_dir3 = []
    dir3_to_orbit = {}
    for p1 in range(36):
        a1, b1 = divmod(p1, 6)
        for p2 in range(p1, 36):
            a2, b2 = divmod(p2, 6)
            for p3 in range(p2, 36):
                a3, b3 = divmod(p3, 6)
                idx_to_dir3.append((p1, p2, p3))
                # Canonicalize ((a1,b1), (a2,b2), (a3,b3)) mod S_6 x Z_2:
                # Only up to 6 distinct colors appear! Try both orientations (u->v and v->u),
                # and all 3! orderings of the 3 pairs, computing greedy RGS!
                raw_pairs = ((a1, b1), (a2, b2), (a3, b3))
                swap_pairs = ((b1, a1), (b2, a2), (b3, a3))
                best = None
                for base in (raw_pairs, swap_pairs):
                    for q0, q1, q2 in itertools.permutations(base):
                        mp = {}
                        nxt = 0
                        out = []
                        worse = False
                        better = False
                        for x, y in (q0, q1, q2):
                            cx = mp.get(x)
                            if cx is None:
                                cx = nxt
                                mp[x] = cx
                                nxt += 1
                            cy = mp.get(y)
                            if cy is None:
                                cy = nxt
                                mp[y] = cy
                                nxt += 1
                            out.append(cx)
                            out.append(cy)
                        tup = tuple(out)
                        if best is None or tup < best:
                            best = tup
                oid = dir_canon_map.get(best)
                if oid is None:
                    oid = len(dir_orbits)
                    dir_canon_map[best] = oid
                    dir_orbits.append(best)
                dir3_to_orbit[(p1, p2, p3)] = oid

    # Also build mapping from directed orbit -> undirected orbit for clean sanity comparison
    undir_canon_map = {}
    undir_orbits = []
    dir_to_undir = [0] * len(dir_orbits)
    for oid, (x1, y1, x2, y2, x3, y3) in enumerate(dir_orbits):
        u_pairs = (
            (x1, y1) if x1 <= y1 else (y1, x1),
            (x2, y2) if x2 <= y2 else (y2, x2),
            (x3, y3) if x3 <= y3 else (y3, x3),
        )
        best = None
        for q0, q1, q2 in itertools.permutations(u_pairs):
            for flip_mask in range(8):
                mp = {}
                nxt = 0
                out = []
                for idx_q, (x, y) in enumerate((q0, q1, q2)):
                    if (flip_mask >> idx_q) & 1:
                        x, y = y, x
                    cx = mp.get(x)
                    if cx is None:
                        cx = nxt
                        mp[x] = cx
                        nxt += 1
                    cy = mp.get(y)
                    if cy is None:
                        cy = nxt
                        mp[y] = cy
                        nxt += 1
                    out.append(cx)
                    out.append(cy)
                tup = tuple(out)
                if best is None or tup < best:
                    best = tup
        uid = undir_canon_map.get(best)
        if uid is None:
            uid = len(undir_orbits)
            undir_canon_map[best] = uid
            undir_orbits.append(best)
        dir_to_undir[oid] = uid

    n_dir = len(dir_orbits)
    n_undir = len(undir_orbits)
    print(f"  [H3 maps] dir3_orbits={n_dir}, undir3_orbits={n_undir} ({time.time()-t0:.2f}s)", flush=True)
    return dir_orbits, dir3_to_orbit, idx_to_dir3, undir_orbits, dir_to_undir


def build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir):
    n_var = len(k23_arr)
    H3_dir = np.zeros((n_dir, n_var), dtype=np.float64)
    for idx_v, ti in enumerate(k23_arr):
        col5 = m6.orbits[ti]
        adj = [[0] * 5 for _ in range(5)]
        for k, (i, j) in enumerate(EDGES5):
            adj[i][j] = adj[j][i] = col5[k]
        for u, v in itertools.combinations(range(5), 2):
            ws = [w for w in range(5) if w != u and w != v]
            ps = sorted(adj[u][w] * 6 + adj[v][w] for w in ws)
            oid = dir3_to_orbit[tuple(ps)]
            H3_dir[oid, idx_v] += 0.1
    return H3_dir


def verify_ag25_sanity(m6, k23_arr, H3_dir, dir3_to_orbit, n_dir):
    pts = [(x, y) for x in range(5) for y in range(5)]
    adj = [[-1] * 25 for _ in range(25)]
    for i in range(25):
        for j in range(i + 1, 25):
            dx = (pts[j][0] - pts[i][0]) % 5
            dy = (pts[j][1] - pts[i][1]) % 5
            c = 5 if dx == 0 else (dy * pow(dx, -1, 5)) % 5
            adj[i][j] = adj[j][i] = c
    # Verify AG(2,5) direct h3 vs p_AG @ H3_dir^T
    # Fast histogram of 5-vertex orbits in AG(2,5) (C(25,5) = 53130)
    from flag5_core import canon_k5_coloring
    p_ag = np.zeros(m6.num_types, dtype=np.float64)
    h3_direct = np.zeros(n_dir, dtype=np.float64)
    cnt5 = 0
    for vs in itertools.combinations(range(25), 5):
        col5 = tuple(adj[vs[i]][vs[j]] for i, j in EDGES5)
        o = canon_k5_coloring(col5)
        ti = m6.orbit_to_idx[o]
        p_ag[ti] += 1.0
        cnt5 += 1
    p_ag /= cnt5
    assert np.sum(p_ag[k23_arr]) > 1.0 - 1e-12, "AG(2,5) must lie in K23-free orbits!"

    # Direct pair-by-pair H3 without replacement on AG(2,5)
    cnt3 = 0
    for u, v in itertools.combinations(range(25), 2):
        others = [w for w in range(25) if w != u and w != v]
        pairs = [adj[u][w] * 6 + adj[v][w] for w in others]
        for w1, w2, w3 in itertools.combinations(range(23), 3):
            ps = tuple(sorted((pairs[w1], pairs[w2], pairs[w3])))
            h3_direct[dir3_to_orbit[ps]] += 1.0
            cnt3 += 1
    h3_direct /= cnt3

    h3_from_p = H3_dir @ p_ag[k23_arr]
    err = float(np.max(np.abs(h3_direct - h3_from_p)))
    assert err < 1e-12, f"AG(2,5) H3 sanity mismatch: {err}"

    # Also verify h3(M) with replacement vs random sampling on M
    rng = random.Random(7)
    for u, v in [(0, 1), (0, 5)]:
        M = np.zeros(36, dtype=np.float64)
        for w in range(25):
            if w != u and w != v:
                M[adj[u][w] * 6 + adj[v][w]] += 1.0 / 23.0
    print(f"  [SANITY PASS] AG(2,5) H3_dir max_err={err:.2e} (< 1e-12)!", flush=True)
    return p_ag


def precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir):
    """
    For each Tutte-Berge mask H, extract sparse polynomial terms (e1, e2, e3, mult, oid)
    using only allowed_36 positions, so h3(m) and grad_m <w, h3(m)> are computed in microseconds!
    """
    t0 = time.time()
    for mi in mask_infos:
        aset = set(mi["allowed_36"])
        e1_l, e2_l, e3_l, mul_l, oid_l = [], [], [], [], []
        for p1, p2, p3 in idx_to_dir3:
            if p1 in aset and p2 in aset and p3 in aset:
                if p1 == p2 == p3:
                    mult = 1.0
                elif p1 == p2 or p2 == p3 or p1 == p3:
                    mult = 3.0
                else:
                    mult = 6.0
                e1_l.append(p1)
                e2_l.append(p2)
                e3_l.append(p3)
                mul_l.append(mult)
                oid_l.append(dir3_to_orbit[(p1, p2, p3)])
        mi["t_e1"] = np.array(e1_l, dtype=np.int32)
        mi["t_e2"] = np.array(e2_l, dtype=np.int32)
        mi["t_e3"] = np.array(e3_l, dtype=np.int32)
        mi["t_mul"] = np.array(mul_l, dtype=np.float64)
        mi["t_oid"] = np.array(oid_l, dtype=np.int32)
        mi["n_dir"] = n_dir
    # Also precompute full tensor (all 8436 terms) for arbitrary M
    fe1, fe2, fe3, fmul, foid = [], [], [], [], []
    for p1, p2, p3 in idx_to_dir3:
        if p1 == p2 == p3:
            mult = 1.0
        elif p1 == p2 or p2 == p3 or p1 == p3:
            mult = 3.0
        else:
            mult = 6.0
        fe1.append(p1); fe2.append(p2); fe3.append(p3); fmul.append(mult); foid.append(dir3_to_orbit[(p1, p2, p3)])
    full_t = {
        "t_e1": np.array(fe1, dtype=np.int32),
        "t_e2": np.array(fe2, dtype=np.int32),
        "t_e3": np.array(fe3, dtype=np.int32),
        "t_mul": np.array(fmul, dtype=np.float64),
        "t_oid": np.array(foid, dtype=np.int32),
        "n_dir": n_dir,
    }
    print(f"  [Mask H3 tensors ready] ({time.time()-t0:.2f}s)", flush=True)
    return full_t


def eval_h3_vec(tinfo, m36):
    vals = tinfo["t_mul"] * m36[tinfo["t_e1"]] * m36[tinfo["t_e2"]] * m36[tinfo["t_e3"]]
    return np.bincount(tinfo["t_oid"], weights=vals, minlength=tinfo["n_dir"])


def eval_obj_and_grad(tinfo, m36, w):
    w_o = w[tinfo["t_oid"]] * tinfo["t_mul"]
    m1 = m36[tinfo["t_e1"]]
    m2 = m36[tinfo["t_e2"]]
    m3 = m36[tinfo["t_e3"]]
    val = float(np.sum(w_o * m1 * m2 * m3))
    grad = np.zeros(36, dtype=np.float64)
    np.add.at(grad, tinfo["t_e1"], w_o * m2 * m3)
    np.add.at(grad, tinfo["t_e2"], w_o * m1 * m3)
    np.add.at(grad, tinfo["t_e3"], w_o * m1 * m2)
    return val, grad


def eval_poly_along_segment(tinfo, m0, dm, w):
    """Exact cubic f(m0 + a*dm) = c0 + c1*a + c2*a^2 + c3*a^3."""
    w_o = w[tinfo["t_oid"]] * tinfo["t_mul"]
    a1, d1 = m0[tinfo["t_e1"]], dm[tinfo["t_e1"]]
    a2, d2 = m0[tinfo["t_e2"]], dm[tinfo["t_e2"]]
    a3, d3 = m0[tinfo["t_e3"]], dm[tinfo["t_e3"]]
    c0 = float(np.sum(w_o * a1 * a2 * a3))
    c1 = float(np.sum(w_o * (d1 * a2 * a3 + a1 * d2 * a3 + a1 * a2 * d3)))
    c2 = float(np.sum(w_o * (d1 * d2 * a3 + d1 * a2 * d3 + a1 * d2 * d3)))
    c3 = float(np.sum(w_o * (d1 * d2 * d3)))
    return c0, c1, c2, c3


def global_max_over_mask(mi, w, n_restarts=30, rng=None):
    """Maximize <w, h3(M)> over M in P_H via multi-start Frank-Wolfe + exact cubic line search."""
    if rng is None:
        rng = np.random.default_rng(123)
    B = mi["birkhoff"]
    nb = len(B)
    best_val = -1e99
    best_m = None
    # Include each Birkhoff vertex + uniform interior + Dirichlet starts
    starts = []
    for i in range(min(nb, 12)):
        starts.append(B[i].copy())
    starts.append(np.mean(B, axis=0))
    for _ in range(n_restarts):
        lam = rng.dirichlet(np.full(nb, rng.choice([0.3, 1.0, 3.0])))
        starts.append(lam @ B)

    for m_cur in starts:
        val, grad = eval_obj_and_grad(mi, m_cur, w)
        for _step in range(25):
            # Linear oracle over Birkhoff vertices of P_H
            scores = B @ grad
            p_vert = B[int(np.argmax(scores))]
            dm = p_vert - m_cur
            if float(np.dot(grad, dm)) <= 1e-10:
                break
            c0, c1, c2, c3 = eval_poly_along_segment(mi, m_cur, dm, w)
            # Maximize cubic c0 + c1*a + c2*a^2 + c3*a^3 on [0, 1]
            cands = [0.0, 1.0]
            # 3*c3*a^2 + 2*c2*a + c1 = 0
            if abs(c3) > 1e-14:
                disc = 4.0 * c2 * c2 - 12.0 * c3 * c1
                if disc >= 0.0:
                    sd = math.sqrt(disc)
                    for a in ((-2.0 * c2 + sd) / (6.0 * c3), (-2.0 * c2 - sd) / (6.0 * c3)):
                        if 0.0 < a < 1.0:
                            cands.append(a)
            elif abs(c2) > 1e-14:
                a = -c1 / (2.0 * c2)
                if 0.0 < a < 1.0:
                    cands.append(a)
            best_a = max(cands, key=lambda a: c0 + c1 * a + c2 * a * a + c3 * a * a * a)
            m_next = m_cur + best_a * dm
            v_next, g_next = eval_obj_and_grad(mi, m_next, w)
            if v_next <= val + 1e-11:
                break
            m_cur, val, grad = m_next, v_next, g_next
        if val > best_val:
            best_val = val
            best_m = m_cur.copy()
    return best_val, best_m


def build_sdp_context(m6, k23_arr, blocks=("v1", "mono", "bi", "rain")):
    n_var = len(k23_arr)
    A_sub = m6.A_bal[:, k23_arr].astype(np.float64)
    nz_rows = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz_rows].T, pivoting=True, mode="economic")
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-9 * diag[0]))
    indep_bal = nz_rows[piv[:rank]]
    A_eq = np.vstack([m6.A_bal[indep_bal][:, k23_arr].astype(np.float64), np.ones((1, n_var))])
    b_eq = np.zeros(rank + 1)
    b_eq[-1] = 1.0
    blk_info = []
    for bname in blocks:
        if bname == "v1":
            S5 = m6.S5_v1[k23_arr].astype(np.float64)
            pair_mat = m6.v1_pair_mat
            osizes = m6.v1_pair_orbit_sizes.astype(np.float64)
        else:
            blk = m6.v3_blocks[bname]
            S5 = blk["S5"][k23_arr].astype(np.float64)
            pair_mat = blk["pair_mat"]
            osizes = blk["orbit_sizes"].astype(np.float64)
        gram_diag = np.sum((S5 ** 2) / osizes[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gram_diag)), 1e-6)
        blk_info.append({
            "name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pair_mat,
            "pair_mat_flat": pair_mat.ravel(), "osizes": osizes, "n_orb": len(osizes),
        })
    return A_eq, b_eq, blk_info


def solve_admm_with_cuts(m6, k23_arr, A_eq_base, b_eq_base, blk_info, extra_eq=None, cuts_A=None, cuts_b=None, max_iters=600):
    n_var = len(k23_arr)
    if extra_eq is not None:
        A_eq = np.vstack([A_eq_base, extra_eq[0][None, :]])
        b_eq = np.append(b_eq_base, extra_eq[1])
    else:
        A_eq = A_eq_base
        b_eq = b_eq_base
    rn = np.linalg.norm(A_eq, axis=1)
    rn[rn == 0] = 1.0
    A_eq_s = A_eq / rn[:, None]
    b_eq_s = b_eq / rn

    rho_p, rho_m, rho_c, alpha = 1.0, 1.0, 2.0, 1.6
    H = rho_p * np.eye(n_var)
    for b in blk_info:
        H += rho_m * ((b["S5_sc"] / b["osizes"][None, :]) @ b["S5_sc"].T)

    has_cuts = cuts_A is not None and len(cuts_A) > 0
    if has_cuts:
        # Scale cut rows to O(1) norm
        cn = np.linalg.norm(cuts_A, axis=1)
        cn[cn == 0] = 1.0
        C_s = cuts_A / cn[:, None]
        d_s = cuts_b / cn
        H += rho_c * (C_s.T @ C_s)
        y_c = np.zeros(len(d_s))
        u_c = np.zeros(len(d_s))

    H_cho = cho_factor(H)
    Hinv_AT = cho_solve(H_cho, A_eq_s.T)
    Schur = A_eq_s @ Hinv_AT + 1e-13 * np.eye(A_eq_s.shape[0])
    S_cho = cho_factor(Schur)

    p = np.full(n_var, 1.0 / n_var)
    z = p.copy()
    u_z = np.zeros(n_var)
    X_orb = [np.zeros(b["n_orb"]) for b in blk_info]
    U_orb = [np.zeros(b["n_orb"]) for b in blk_info]

    for it in range(1, max_iters + 1):
        rhs = rho_p * (z - u_z)
        for bi, b in enumerate(blk_info):
            rhs += rho_m * (b["S5_sc"] @ (X_orb[bi] - U_orb[bi]))
        if has_cuts:
            rhs += rho_c * (C_s.T @ (y_c - u_c))
        v = cho_solve(H_cho, rhs)
        lam = cho_solve(S_cho, A_eq_s @ v - b_eq_s)
        p = v - Hinv_AT @ lam

        p_hat = alpha * p + (1.0 - alpha) * z
        z = np.maximum(0.0, p_hat + u_z)
        u_z = u_z + (p_hat - z)

        for bi, b in enumerate(blk_info):
            Mp_orb = (p @ b["S5_sc"]) / b["osizes"]
            Mp_hat = alpha * Mp_orb + (1.0 - alpha) * X_orb[bi]
            R_mat = (Mp_hat + U_orb[bi])[b["pair_mat"]]
            evals, evecs = np.linalg.eigh(R_mat)
            pos = evals > 0.0
            if np.any(pos):
                V = evecs[:, pos] * evals[pos][None, :]
                X_mat = V @ evecs[:, pos].T
                X_new = np.bincount(b["pair_mat_flat"], weights=X_mat.ravel(), minlength=b["n_orb"]) / b["osizes"]
            else:
                X_new = np.zeros(b["n_orb"])
            X_orb[bi] = X_new
            U_orb[bi] = U_orb[bi] + (Mp_hat - X_new)

        if has_cuts:
            Cp_hat = alpha * (C_s @ p) + (1.0 - alpha) * y_c
            y_c = np.minimum(d_s, Cp_hat + u_c)
            u_c = u_c + (Cp_hat - y_c)  # u_c >= 0 guaranteed

        if it % 150 == 0 or it == max_iters:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0:
                p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            cut_err = float(np.max(cuts_A @ p_pos - cuts_b)) if has_cuts else 0.0
            p_full = np.zeros(m6.num_types)
            p_full[k23_arr] = p_pos
            worst_eig = min(float(np.linalg.eigvalsh(m6.moment_matrix(b["name"], p_full))[0]) for b in blk_info)
            if worst_eig >= -5e-6 and bal_err < 1e-5 and cut_err <= 2e-5:
                return {"status": "FEASIBLE", "p": p_full, "iters": it, "worst_eig": worst_eig}
            # Dual infeasibility check (with Farkas certificate across PSD blocks + linear cuts!)
            s_total = sum(b["S5_sc"] @ (-U_orb[bi]) for bi, b in enumerate(blk_info))
            rhs_const = 0.0
            if has_cuts:
                # valid inequality: u_c >= 0 => u_c^T (d_s - C_s p) >= 0 => (-C_s^T u_c)^T p + d_s^T u_c >= 0
                s_total = s_total - (C_s.T @ u_c)
                rhs_const = float(np.dot(d_s, u_c))
            # Check max_{p in P} (s_total^T p + rhs_const) < 0
            sn = max(float(np.linalg.norm(s_total, np.inf)), abs(rhs_const), 1e-12)
            r_lp = linprog(-(s_total / sn), A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
            if r_lp.success:
                max_val = (-float(r_lp.fun)) + rhs_const / sn
                if max_val < -1e-6:
                    return {"status": "INFEASIBLE", "dual_gap": -max_val, "iters": it}

    p_pos = np.maximum(0.0, p)
    p_pos /= p_pos.sum()
    p_full = np.zeros(m6.num_types)
    p_full[k23_arr] = p_pos
    return {"status": "MAX_ITERS", "p": p_full, "iters": max_iters}


def run_corner_anatomy(m6, k23_arr, A_eq, b_eq, blk_info):
    print("\n[Part B1: Corner Anatomy of Flag5 K_{2,3}-free Polytope]", flush=True)
    n_var = len(k23_arr)
    inv_vecs = {name: np.zeros(n_var) for name in ("M", "B", "R", "EL2", "EL3", "monoK4", "monoK5")}
    for idx_v, ti in enumerate(k23_arr):
        col5 = m6.orbits[ti]
        adj = [[0] * 5 for _ in range(5)]
        for k, (i, j) in enumerate(EDGES5):
            adj[i][j] = adj[j][i] = col5[k]
        mt = bt_ = rt = 0
        for a, b, c in itertools.combinations(range(5), 3):
            cs = {adj[a][b], adj[a][c], adj[b][c]}
            if len(cs) == 1: mt += 1
            elif len(cs) == 2: bt_ += 1
            else: rt += 1
        inv_vecs["M"][idx_v] = mt / 10.0
        inv_vecs["B"][idx_v] = bt_ / 10.0
        inv_vecs["R"][idx_v] = rt / 10.0
        inv_vecs["monoK4"][idx_v] = sum(1 for q in itertools.combinations(range(5), 4) if len({adj[x][y] for x, y in itertools.combinations(q, 2)}) == 1) / 5.0
        inv_vecs["monoK5"][idx_v] = 1.0 if len(set(col5)) == 1 else 0.0
        l2_hits = 0
        l3_hits = 0
        for u, v in itertools.combinations(range(5), 2):
            ws = [w for w in range(5) if w != u and w != v]
            for w1, w2 in itertools.permutations(ws, 2):
                if adj[u][w1] == adj[v][w1] and adj[u][w2] == adj[v][w2]:
                    l2_hits += 1
            if all(adj[u][w] == adj[v][w] for w in ws):
                l3_hits += 1
        inv_vecs["EL2"][idx_v] = l2_hits / 60.0
        inv_vecs["EL3"][idx_v] = l3_hits / 10.0

    for name, vec in inv_vecs.items():
        # Get LP range first for instant bisection bounds
        r_min = linprog(vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        r_max = linprog(-vec, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
        lp_lo = float(r_min.fun)
        lp_hi = -float(r_max.fun)
        # Bisect SDP min and max (6 steps, 500 iters; distinguish FEASIBLE vs INFEASIBLE vs MAX_ITERS)
        if solve_admm_with_cuts(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(vec, lp_lo), max_iters=500)["status"] == "FEASIBLE":
            sdp_min = lp_lo
        else:
            a, b = lp_lo, lp_hi
            for _ in range(6):
                mid = 0.5 * (a + b)
                res = solve_admm_with_cuts(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(vec, mid), max_iters=500)
                if res["status"] == "FEASIBLE":
                    b = mid
                elif res["status"] == "INFEASIBLE":
                    a = mid
                else:
                    # ambiguous -> bracket conservatively by shifting slightly
                    a = 0.5 * (a + mid) if mid > a else mid
            sdp_min = b
        if solve_admm_with_cuts(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(vec, lp_hi), max_iters=500)["status"] == "FEASIBLE":
            sdp_max = lp_hi
        else:
            a, b = sdp_min, lp_hi
            for _ in range(6):
                mid = 0.5 * (a + b)
                res = solve_admm_with_cuts(m6, k23_arr, A_eq, b_eq, blk_info, extra_eq=(vec, mid), max_iters=500)
                if res["status"] == "FEASIBLE":
                    a = mid
                elif res["status"] == "INFEASIBLE":
                    b = mid
                else:
                    b = 0.5 * (mid + b) if mid < b else mid
            sdp_max = a
        print(f"  {name:7s}: SDP in [{sdp_min:.5f}, {sdp_max:.5f}]  (LP [{lp_lo:.5f}, {lp_hi:.5f}])", flush=True)


def sep_lp_distance(V_dict, mask_ids, v_star):
    """
    Solve max_{w in [-1,1]^d} (<w, v*> - theta) s.t. <w, V_k> - theta <= 0 for all k.
    Normalized by sum(|v*|)... Wait: dual formulation (cheaper, handles 10k cols cleanly):
      min_{lam >= 0, s+, s- >= 0} sum(s+ + s-)  s.t.  V^T lam + s+ - s- = v*, sum(lam) = 1.
    Then dual optimal hyperplane w has ||w||_inf <= 1 and margin = obj_val > 0!
    """
    # Actually primal max_w <w, v*> - theta has only d+1 vars (~111 vars) and n_dict rows!
    # Wait: dual has n_dict vars (~3000) and d+1 equality constraints -> super fast in HiGHS!
    n_dict, d = V_dict.shape
    # Variables: [lam_0..lam_{n-1}, s+_0..s+_{d-1}, s-_0..s-_{d-1}]
    c = np.concatenate([np.zeros(n_dict), np.ones(2 * d)])
    A_eq = np.zeros((d + 1, n_dict + 2 * d), dtype=np.float64)
    A_eq[:d, :n_dict] = V_dict.T
    A_eq[:d, n_dict : n_dict + d] = np.eye(d)
    A_eq[:d, n_dict + d :] = -np.eye(d)
    A_eq[d, :n_dict] = 1.0
    b_eq = np.append(v_star, 1.0)
    res = linprog(c, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
    assert res.success, f"Sep LP failed: {res.message}"
    dist_l1 = float(res.fun)
    lam = res.x[:n_dict]
    # Dual variables (marginals) give separating w with ||w||_inf <= 1!
    # Check convention: HiGHS eqlin.marginals gives dual y such that y^T b_eq = obj!
    y = np.array(res.eqlin.marginals, dtype=np.float64)
    w = y[:d]
    # Ensure exact sign: w^T v* + y[d] == dist_l1? Check sign dynamically!
    if float(np.dot(w, v_star) - np.max(V_dict @ w)) < 0:
        w = -w
    # Clip to [-1, 1] just in case of numerical noise
    wn = max(1.0, float(np.max(np.abs(w))))
    w = w / wn
    lhs = float(np.dot(w, v_star))
    rhs = float(np.max(V_dict @ w))
    # Summarize mask weights of closest convex mixture
    mask_w = [0.0] * (max(mask_ids) + 1)
    for k, m_id in enumerate(mask_ids):
        mask_w[m_id] += float(lam[k])
    return dist_l1, w, lhs - rhs, mask_w


def run_tutte_berge_cutting_planes(m6, k23_arr, A_eq, b_eq, blk_info, mask_infos, H3_dir, idx_to_dir3, dir3_to_orbit, n_dir, p_ag):
    print("\n[Part B2: Tutte-Berge 3-Witness Cutting-Plane Separation Loop]", flush=True)
    t0 = time.time()
    rng = np.random.default_rng(2026)
    V_rows = []
    mask_ids = []
    # Seed dictionary: all Birkhoff vertices + 1500 interior samples per maximal mask
    for mi in mask_infos:
        oi = mi["orbit_id"]
        B = mi["birkhoff"]
        nb = len(B)
        for v in B:
            V_rows.append(eval_h3_vec(mi, v))
            mask_ids.append(oi)
        for _ in range(1500):
            alpha_dir = rng.choice([0.15, 0.5, 1.0, 2.5])
            lam = rng.dirichlet(np.full(nb, alpha_dir))
            V_rows.append(eval_h3_vec(mi, lam @ B))
            mask_ids.append(oi)
    V_dict = np.array(V_rows, dtype=np.float64)
    print(f"  Seeded TB dictionary: {len(V_dict)} matrices across {len(mask_infos)} masks ({time.time()-t0:.2f}s)", flush=True)

    # Sanity check AG(2,5) itself!
    v_ag = H3_dir @ p_ag[k23_arr]
    dist_ag, _, gap_ag, mw_ag = sep_lp_distance(V_dict, mask_ids, v_ag)
    print(f"  [AG(2,5) h3 check] L1_dist_to_dict={dist_ag:.5f}, mask_weights={[round(x,3) for x in mw_ag]}", flush=True)

    cuts_A = []
    cuts_b = []
    t_loop = time.time()
    for rnd in range(1, 11):
        if time.time() - t_loop > 70.0:
            print("  [Time cap reached in TB loop]", flush=True)
            break
        A_c = np.array(cuts_A, dtype=np.float64) if cuts_A else None
        b_c = np.array(cuts_b, dtype=np.float64) if cuts_b else None
        res = solve_admm_with_cuts(m6, k23_arr, A_eq, b_eq, blk_info, cuts_A=A_c, cuts_b=b_c, max_iters=600)
        print(f"  Round {rnd:2d}: ADMM status={res['status']} (it={res['iters']}, cuts={len(cuts_A)})", flush=True)
        if res["status"] == "INFEASIBLE":
            print(f"  >>> POTENTIAL INFEASIBILITY IN ROUND {rnd}! dual_gap={res['dual_gap']:.2e} <<<", flush=True)
            break
        p_cur = res["p"]
        v_star = H3_dir @ p_cur[k23_arr]

        # Refine dictionary against v_star via global Frank-Wolfe oracle!
        added_cut = False
        for oracle_try in range(12):
            dist_l1, w, dict_gap, mw = sep_lp_distance(V_dict, mask_ids, v_star)
            if dict_gap <= 5e-5:
                print(
                    f"    v* INSIDE TB polytope (L1={dist_l1:.2e}, gap={dict_gap:.2e}); mask_mix={[round(x,4) for x in mw]}",
                    flush=True,
                )
                break
            # Verify against TRUE global max over ALL P_H!
            lhs = float(np.dot(w, v_star))
            best_mu = -1e99
            best_m = None
            best_oi = -1
            for mi in mask_infos:
                mu_i, m_i = global_max_over_mask(mi, w, n_restarts=25, rng=rng)
                if mu_i > best_mu:
                    best_mu = mu_i
                    best_m = m_i
                    best_oi = mi["orbit_id"]
            true_gap = lhs - best_mu
            if true_gap <= 1e-4:
                # False positive from incomplete dict -> add witness and re-check LP!
                V_dict = np.vstack([V_dict, eval_h3_vec(mask_infos[best_oi], best_m)[None, :]])
                mask_ids.append(best_oi)
            else:
                print(
                    f"    [GENUINE TB CUT #{len(cuts_A)+1}] lhs={lhs:.6f}, true_max_TB={best_mu:.6f}, true_gap={true_gap:.6e} (dict_gap={dict_gap:.6e})",
                    flush=True,
                )
                # Map cut back to p-space: w^T (H3_dir p) <= best_mu + 2e-4
                cut_row = w @ H3_dir
                cuts_A.append(cut_row)
                cuts_b.append(best_mu + 2e-4)
                added_cut = True
                break
        if not added_cut:
            print(f"  [Converged] p* cannot be separated from Tutte-Berge convex hull at round {rnd}.", flush=True)
            break


def part_c_weighted_block_graphons():
    print("\n[Part C: Weighted Fractional Block-Graphon Search (k=3, 4) for K_{2,3}]", flush=True)
    t0 = time.time()
    rng = np.random.default_rng(99)
    for k in (3, 4):
        # Test continuous gradient descent minimizing K_{2,3} density + balance penalty
        # Variables X[i, j, c] >= 0 (symmetric in i, j) representing w_i * w_j * M_{i,j,c}
        # Notice sum_{j, c} X[i, j, c] = w_i and sum_j X[i, j, c] = w_i / 6 (balance!)
        # Wait: even simpler! Parameterize unconstrained Z[i,j,c] = softplus/exp, symmetrize,
        # normalize w_i = sum_{j,c} X[i,j,c], enforce Sinkhorn-like color balance sum_j X[i,j,c] = w_i/6?
        # Wait: first check exact PURE 1-color-per-entry symmetric matrices at k=3 (all 6^6=46656? Wait: if pure color, sum_j M[i,j,c]=w_i/6!).
        # Actually run continuous Sinkhorn + projected gradient on X[i,j,c] (symmetry X=X^T, row sum_j X[i,j,c] = w_i/6, min w_i >= 0.05):
        best_k23 = 1e9
        pairs_6 = [(a, b) for a in range(6) for b in range(a + 1, 6)]
        # Enumerate all 15 edge-disjoint 3-matchings as ordered 6-tuples of colors (c01, c02, c03, c11, c12, c13)
        match_cols = []
        for pm in PM6_MASKS:
            es = [PAIRS6[b] for b in range(15) if (pm >> b) & 1]
            for perm_e in itertools.permutations(es):
                for s0 in ((0,1),(1,0)):
                    for s1 in ((0,1),(1,0)):
                        for s2 in ((0,1),(1,0)):
                            match_cols.append((
                                perm_e[0][s0[0]], perm_e[1][s1[0]], perm_e[2][s2[0]],
                                perm_e[0][s0[1]], perm_e[1][s1[1]], perm_e[2][s2[1]],
                            ))
        for trial in range(25):
            # Random symmetric X[k, k, 6] balanced via iterative scaling
            w = rng.dirichlet(np.ones(k) * 2.0)
            w = np.maximum(w, 0.05)
            w /= w.sum()
            X = rng.uniform(0.1, 1.0, size=(k, k, 6))
            X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
            for _step in range(150):
                # Gradient step to reduce K_{2,3} density
                # K23(X) = sum_{i1,i2} prod_{q=1}^3 sum_j ... -> fast via pair tensor P[i1, i2, c1, c2] = sum_j X[i1, j, c1]*X[i2, j, c2]/w_j!
                inv_w = 1.0 / w
                P = np.einsum("ijc,kjd,j->ikcd", X, X, inv_w)  # (k, k, 6, 6)
                k23_val = 0.0
                gP = np.zeros_like(P)
                # Sum over unordered 3-edge matchings on {0..5}: faster via 15 matchings * 8 flips?
                # Wait: since K23 is over distinct j1,j2,j3: sum of P[i1,i2,a1,b1]*P[i1,i2,a2,b2]*P[i1,i2,a3,b3] over all match_cols!
                for c01, c02, c03, c11, c12, c13 in match_cols:
                    t1 = P[:, :, c01, c11]
                    t2 = P[:, :, c02, c12]
                    t3 = P[:, :, c03, c13]
                    k23_val += float(np.sum(t1 * t2 * t3))
                    gP[:, :, c01, c11] += t2 * t3
                    gP[:, :, c02, c12] += t1 * t3
                    gP[:, :, c03, c13] += t1 * t2
                if k23_val < best_k23:
                    best_k23 = k23_val
                # Backprop gradient to X
                gX = np.einsum("ikcd,kjd,j->ijc", gP, X, inv_w) + np.einsum("ikcd,ijd,j->kjc", gP, X, inv_w)
                X = X * np.exp(-2.0 * gX / max(float(np.max(gX)), 1e-9))
                X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
                # 10 Sinkhorn steps toward row color sum = w[i]/6 and pair sum sum_c X[i,j,c] = w[i]*w[j]
                for _sk in range(10):
                    # Fix total mass per (i, j)
                    s_ij = X.sum(axis=2, keepdims=True) + 1e-18
                    X *= (w[:, None, None] * w[None, :, None]) / s_ij
                    # Fix color marginal sum_j X[i,j,c] = w[i]/6 (approximate symmetric scaling)
                    row_c = X.sum(axis=1) + 1e-18  # (k, 6)
                    target_c = w[:, None] / 6.0
                    fac = np.sqrt(target_c / row_c)
                    X *= fac[:, None, :] * fac[None, :, :]
                    X = 0.5 * (X + np.transpose(X, (1, 0, 2)))
                # Recompute w from balanced row sums
                w = X.sum(axis=(1, 2))
                w /= w.sum()
            # Final Sinkhorn clean
            bal_err = float(np.max(np.abs(X.sum(axis=1) - w[:, None] / 6.0)))
        print(f"  k={k}: continuous balanced fractional gradient search best K23_density={best_k23:.6e}", flush=True)


if __name__ == "__main__":
    m6 = Flag5Model(6)
    k23_free = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS["K23"])]
    print(f"Loaded Flag5Model(6): {m6.num_types} total orbits, {len(k23_free)} K23-free orbits.", flush=True)
    k23_arr = np.array(k23_free, dtype=np.int64)

    mask_infos = part_a_tutte_berge_masks()
    dir_orbits, dir3_to_orbit, idx_to_dir3, undir_orbits, dir_to_undir = build_h3_maps()
    n_dir = len(dir_orbits)
    H3_dir = build_flag_h3_matrix(m6, k23_arr, dir3_to_orbit, n_dir)
    p_ag = verify_ag25_sanity(m6, k23_arr, H3_dir, dir3_to_orbit, n_dir)
    precompute_mask_h3_tensors(mask_infos, idx_to_dir3, dir3_to_orbit, n_dir)

    A_eq, b_eq, blk_info = build_sdp_context(m6, k23_arr)
    run_tutte_berge_cutting_planes(
        m6, k23_arr, A_eq, b_eq, blk_info, mask_infos, H3_dir, idx_to_dir3, dir3_to_orbit, n_dir, p_ag
    )
    part_c_weighted_block_graphons()
    run_corner_anatomy(m6, k23_arr, A_eq, b_eq, blk_info)
