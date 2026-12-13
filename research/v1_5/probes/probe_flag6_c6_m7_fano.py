r"""
Stage 2A: Exact 6-Vertex Flag6 Prototype for C_6 (m = 7) on Fano (Orb 14).

Uses fast canonical augmentation (K_3 -> K_4 -> K_5 -> K_6) modulo S_k x GL(3, 2)
to enumerate ALL Fano-consistent C_6-free 7-colored K_6 orbits cleanly,
checks K_8 (F_2^3) coverage, and (if N_6 <= 25,000) builds A_bal6 + Type-2 PSD ADMM SDP!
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
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog
from scipy.sparse import csc_matrix


EDGES6 = [(i, j) for i in range(6) for j in range(i + 1, 6)]


def build_gl32():
    r"""All 168 automorphisms of F_2^3 \ {0} mapped to permutations of {0..6} (vec = c + 1)."""
    gl = []
    for b1 in range(1, 8):
        for b2 in range(1, 8):
            if b2 == b1:
                continue
            b12 = b1 ^ b2
            for b3 in range(1, 8):
                if b3 in (b1, b2, b12):
                    continue
                p = [0] * 7
                for mask in range(1, 8):
                    v = 0
                    if mask & 1: v ^= b1
                    if mask & 2: v ^= b2
                    if mask & 4: v ^= b3
                    p[mask - 1] = v - 1
                gl.append(tuple(p))
    assert len(gl) == 168
    return gl


def build_fano_tri_table():
    """allowed_third[a][b] = bitmask of c in {0..6} s.t. (a,b,c) is mono, bi, or Fano rainbow."""
    tbl = [[0] * 7 for _ in range(7)]
    for a in range(7):
        for b in range(7):
            if a == b:
                tbl[a][b] = 127
            else:
                fano_c = ((a + 1) ^ (b + 1)) - 1
                tbl[a][b] = (1 << a) | (1 << b) | (1 << fano_c)
    return tbl


def has_rainbow_c6(adj):
    for p in itertools.permutations((1, 2, 3, 4, 5)):
        if p[0] > p[4]:
            continue
        c0 = adj[0][p[0]]
        c1 = adj[p[0]][p[1]]
        if c1 == c0: continue
        c2 = adj[p[1]][p[2]]
        if c2 == c0 or c2 == c1: continue
        c3 = adj[p[2]][p[3]]
        if c3 == c0 or c3 == c1 or c3 == c2: continue
        c4 = adj[p[3]][p[4]]
        if c4 == c0 or c4 == c1 or c4 == c2 or c4 == c3: continue
        c5 = adj[p[4]][0]
        if c5 not in (c0, c1, c2, c3, c4):
            return True
    return False


def make_canon_fn(k, gl):
    """Exact canonicalizer modulo S_k x GL(3, 2) using star-multiset pruning."""
    edges_k = [(i, j) for i in range(k) for j in range(i + 1, k)]
    gl_min = {}
    for ms in itertools.combinations_with_replacement(range(7), k - 1):
        best = None; bgs = []
        for g in gl:
            img = tuple(sorted(g[c] for c in ms))
            if best is None or img < best:
                best = img; bgs = [g]
            elif img == best:
                bgs.append(g)
        gl_min[ms] = (best, bgs)

    def canon_k(adj, return_maps=False):
        best_star = None; cand_vs = []
        for v in range(k):
            ms = tuple(sorted(adj[v][w] for w in range(k) if w != v))
            mm = gl_min[ms][0]
            if best_star is None or mm < best_star:
                best_star = mm; cand_vs = [(v, ms)]
            elif mm == best_star:
                cand_vs.append((v, ms))
        best_t = None
        best_maps = []
        for v0, ms in cand_vs:
            others = [w for w in range(k) if w != v0]
            _, good_gs = gl_min[ms]
            for g in good_gs:
                mapped = sorted((g[adj[v0][w]], w) for w in others)
                groups = []
                i = 0
                while i < k - 1:
                    j = i
                    while j < k - 1 and mapped[j][0] == mapped[i][0]:
                        j += 1
                    groups.append([mapped[m][1] for m in range(i, j)])
                    i = j
                for prod_p in itertools.product(*(itertools.permutations(gp) for gp in groups)):
                    seq = [v0]
                    for gp in prod_p: seq.extend(gp)
                    cur = tuple(g[adj[seq[a]][seq[b]]] for a, b in edges_k)
                    if best_t is None or cur < best_t:
                        best_t = cur
                        if return_maps: best_maps = [(seq, g)]
                    elif return_maps and cur == best_t:
                        best_maps.append((seq, g))
        return (best_t, best_maps) if return_maps else best_t

    return canon_k


def enumerate_fano_k6_orbits():
    t0 = time.time()
    gl = build_gl32()
    tbl = build_fano_tri_table()

    canon3 = make_canon_fn(3, gl)
    orbs3 = {}
    for a in range(7):
        for b in range(7):
            m = tbl[a][b]
            for c in range(7):
                if (m >> c) & 1:
                    adj = [[-1, a, b], [a, -1, c], [b, c, -1]]
                    ct = canon3(adj)
                    if ct not in orbs3:
                        orbs3[ct] = adj
    print(f"  K_3 Fano-consistent orbits: {len(orbs3)} ({time.time()-t0:.2f}s)", flush=True)

    cur_orbs = orbs3
    canon_fns = {3: canon3}
    for k in (4, 5, 6):
        ck = make_canon_fn(k, gl)
        canon_fns[k] = ck
        nxt_orbs = {}
        raw_cnt = 0
        for base_adj in cur_orbs.values():
            adj = [row + [-1] for row in base_adj] + [[-1] * k]
            def bt_ext(j):
                nonlocal raw_cnt
                if j == k - 1:
                    if k == 6 and has_rainbow_c6(adj):
                        return
                    raw_cnt += 1
                    ct = ck(adj)
                    if ct not in nxt_orbs:
                        nxt_orbs[ct] = [row[:] for row in adj]
                    return
                mask = 127
                for i in range(j):
                    mask &= tbl[adj[i][j]][adj[i][k - 1]]
                    if mask == 0:
                        return
                m = mask
                while m:
                    lb = m & -m
                    c = lb.bit_length() - 1
                    m ^= lb
                    adj[j][k - 1] = adj[k - 1][j] = c
                    bt_ext(j + 1)
                adj[j][k - 1] = adj[k - 1][j] = -1
            bt_ext(0)
        print(f"  K_{k} Fano-consistent {'C6-free ' if k==6 else ''}orbits: raw_ext={raw_cnt} -> {len(nxt_orbs)} orbits ({time.time()-t0:.2f}s)", flush=True)
        cur_orbs = nxt_orbs

    canon6 = canon_fns[6]
    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    k8_orbs = {}
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        assert not has_rainbow_c6(a6)
        ct = canon6(a6)
        assert ct in cur_orbs
        k8_orbs[ct] = k8_orbs.get(ct, 0) + 1
    print(f"  K_8 (F_2^3) induced K_6 sanity: 28/28 in C6-free orbits ({len(k8_orbs)} distinct orbits)", flush=True)

    return sorted(cur_orbs.keys()), [cur_orbs[k] for k in sorted(cur_orbs.keys())], canon6, canon_fns[5], gl


def run_flag6_fano_sdp(orbits, adjs, canon6, canon5, gl):
    t0 = time.time()
    n6 = len(orbits)
    orb_idx = {o: i for i, o in enumerate(orbits)}
    print(f"\n[Step 2: Exact Flag6(Fano) Balance Matrix & PSD Blocks (N_6 = {n6})]", flush=True)

    if n6 > 25000:
        print(f"  N_6 = {n6} > 25,000; stopping before SDP as per re-plan trigger.", flush=True)
        return

    rows_A = defaultdict(lambda: defaultdict(float))
    gamma_map = {}
    for oi, a6 in enumerate(adjs):
        for x in range(6):
            verts5 = [v for v in range(6) if v != x]
            a5 = [[a6[verts5[i]][verts5[j]] if i != j else -1 for j in range(5)] for i in range(5)]
            g_t, maps = canon5(a5, return_maps=True)
            gid = gamma_map.get(g_t)
            if gid is None:
                gid = len(gamma_map); gamma_map[g_t] = gid
            wt_m = 1.0 / (6.0 * len(maps))
            for seq, g in maps:
                for pos5 in range(5):
                    col_edge = g[a6[verts5[seq[pos5]]][x]]
                    for c_tgt in range(7):
                        rid = (gid, pos5, c_tgt)
                        val = (6.0 / 7.0 if col_edge == c_tgt else -1.0 / 7.0) * wt_m
                        if val != 0.0:
                            rows_A[rid][oi] += val

    row_list = []
    for rid, d_cols in rows_A.items():
        if any(abs(v) > 1e-12 for v in d_cols.values()):
            r_vec = np.zeros(n6, dtype=np.float64)
            for c_i, val in d_cols.items():
                r_vec[c_i] = val
            row_list.append(r_vec)
    A_raw = np.array(row_list)
    print(f"  5-vertex types={len(gamma_map)}, raw balance rows={A_raw.shape} ({time.time()-t0:.2f}s)", flush=True)

    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    p_k8 = np.zeros(n6, dtype=np.float64)
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        p_k8[orb_idx[canon6(a6)]] += 1.0 / 28.0
    print(f"  K_8 sanity ||A_raw @ p_k8||_inf = {np.linalg.norm(A_raw @ p_k8, np.inf):.6e}", flush=True)

    rn = np.linalg.norm(A_raw, axis=1)
    A_n = A_raw[rn > 1e-12] / rn[rn > 1e-12][:, None]
    _, R_qr, piv = qr(A_n.T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
    A_bal_indep = A_n[piv[:rk]]
    A_eq = np.vstack([A_bal_indep, np.ones((1, n6))])
    b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
    print(f"  Independent balance rank = {rk} (+1 norm = {rk+1}) ({time.time()-t0:.2f}s)", flush=True)

    r_lp = linprog(np.zeros(n6), A_eq=csc_matrix(A_eq), b_eq=b_eq, bounds=(0.0, None), method="highs")
    print(f"  Pure LP feasibility check: success={r_lp.success} ({r_lp.message})", flush=True)
    if not r_lp.success:
        print("  >>> PURE LP ALREADY INFEASIBLE FOR FLAG6(FANO)!! <<<", flush=True)
        return

    tbl = build_fano_tri_table()
    f4_unmod_map = {}; f4_unmod_list = []
    for c02 in range(7):
        m12 = tbl[0][c02]
        for c03 in range(7):
            m13 = tbl[0][c03]; m23_0 = tbl[c02][c03]
            for c12 in range(7):
                if not ((m12 >> c12) & 1): continue
                for c13 in range(7):
                    if not ((m13 >> c13) & 1): continue
                    m23 = m23_0 & tbl[c12][c13]
                    for c23 in range(7):
                        if (m23 >> c23) & 1:
                            t = (c02, c03, c12, c13, c23)
                            tsw = (c03, c02, c13, c12, c23)
                            ck = t if t <= tsw else tsw
                            if ck not in f4_unmod_map:
                                f4_unmod_map[ck] = len(f4_unmod_list); f4_unmod_list.append(ck)
    nU2 = len(f4_unmod_list)
    print(f"  Type-2 unmodded (S_2 only) flag dim = {nU2} ({time.time()-t0:.2f}s)", flush=True)

    g_to_0 = [[] for _ in range(7)]
    for g in gl:
        for c in range(7):
            if g[c] == 0:
                g_to_0[c].append(g)

    S6_t2_dicts = [defaultdict(float) for _ in range(n6)]
    active_t2_pairs = {}; active_t2_list = []
    wt = 1.0 / (30.0 * 6.0 * 24.0)
    for oi, a6 in enumerate(adjs):
        for u in range(6):
            for v in range(6):
                if u == v: continue
                gs = g_to_0[a6[u][v]]
                rem4 = [w for w in range(6) if w != u and w != v]
                for w1, w2 in itertools.combinations(rem4, 2):
                    w3, w4 = [w for w in rem4 if w != w1 and w != w2]
                    for g in gs:
                        t1 = (g[a6[u][w1]], g[a6[u][w2]], g[a6[v][w1]], g[a6[v][w2]], g[a6[w1][w2]])
                        t1s = (t1[1], t1[0], t1[3], t1[2], t1[4])
                        i1 = f4_unmod_map[t1 if t1 <= t1s else t1s]
                        t2 = (g[a6[u][w3]], g[a6[u][w4]], g[a6[v][w3]], g[a6[v][w4]], g[a6[w3][w4]])
                        t2s = (t2[1], t2[0], t2[3], t2[2], t2[4])
                        i2 = f4_unmod_map[t2 if t2 <= t2s else t2s]
                        a, b = (i1, i2) if i1 <= i2 else (i2, i1)
                        pid = active_t2_pairs.get((a, b))
                        if pid is None:
                            pid = len(active_t2_list); active_t2_pairs[(a, b)] = pid; active_t2_list.append((a, b))
                        S6_t2_dicts[oi][pid] += wt

    nP2 = len(active_t2_list)
    print(f"  Built Type-2 S6 map: {nP2} active pairs in ({nU2}x{nU2}) ({time.time()-t0:.2f}s)", flush=True)
    r_s, c_s, v_s = [], [], []
    for oi, dp in enumerate(S6_t2_dicts):
        for pid, val in dp.items():
            r_s.append(oi); c_s.append(pid); v_s.append(val)
    S6_t2 = csc_matrix((v_s, (r_s, c_s)), shape=(n6, nP2))
    mult_t2 = np.array([1.0 if a == b else 2.0 for a, b in active_t2_list], dtype=np.float64)
    p_a_idx = np.array([a for a, b in active_t2_list], dtype=np.int64)
    p_b_idx = np.array([b for a, b in active_t2_list], dtype=np.int64)

    m_k8_vec = S6_t2.T @ p_k8
    M_k8 = np.zeros((nU2, nU2))
    M_k8[p_a_idx, p_b_idx] = m_k8_vec; M_k8[p_b_idx, p_a_idx] = m_k8_vec
    print(f"  K_8 sanity Type-2 M_k8: trace={np.trace(M_k8):.5f}, min_eig={np.linalg.eigvalsh(M_k8)[0]:.3e}", flush=True)

    if n6 > 6500:
        print(f"  n6={n6} > 6,500; stopping before dense ADMM so we can inspect/plan!", flush=True)
        return

    gd = np.array((S6_t2.multiply(S6_t2)).multiply(mult_t2[None, :]).sum(axis=1)).ravel()
    sc = 1.0 / max(float(np.sqrt(np.mean(gd))), 1e-6)
    S6_sc = (S6_t2 * sc).toarray()
    rho_p, rho_m, alpha = 1.0, 1.0, 1.6
    H_p = rho_p * np.eye(n6) + rho_m * ((S6_sc * mult_t2[None, :]) @ S6_sc.T)
    Hp_cho = cho_factor(H_p)
    Hp_inv_AT = cho_solve(Hp_cho, A_eq.T)
    S_cho = cho_factor(A_eq @ Hp_inv_AT + 1e-13 * np.eye(A_eq.shape[0]))
    A_eq_csc = csc_matrix(A_eq)

    p = np.full(n6, 1.0 / n6); z = p.copy(); u_z = np.zeros(n6)
    X_v = np.zeros(nP2); U_v = np.zeros(nP2)

    for it in range(1, 1201):
        rhs = rho_p * (z - u_z) + rho_m * (S6_sc @ (mult_t2 * (X_v - U_v)))
        v = cho_solve(Hp_cho, rhs)
        p = v - Hp_inv_AT @ cho_solve(S_cho, A_eq @ v - b_eq)

        ph = alpha * p + (1.0 - alpha) * z
        z = np.maximum(0.0, ph + u_z); u_z += ph - z

        m_p = p @ S6_sc
        mh = alpha * m_p + (1.0 - alpha) * X_v
        W_mat = np.zeros((nU2, nU2))
        vals_w = mh + U_v
        W_mat[p_a_idx, p_b_idx] = vals_w; W_mat[p_b_idx, p_a_idx] = vals_w
        ev, ec = np.linalg.eigh(W_mat)
        pos = ev > 0.0
        if np.any(pos):
            Xp = (ec[:, pos] * ev[pos][None, :]) @ ec[:, pos].T
            Xn = Xp[p_a_idx, p_b_idx]
        else:
            Xn = np.zeros(nP2)
        X_v = Xn; U_v += mh - Xn

        if it % 200 == 0 or it == 1200:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0: p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            M_chk = np.zeros((nU2, nU2))
            mv = p_pos @ S6_sc
            M_chk[p_a_idx, p_b_idx] = mv; M_chk[p_b_idx, p_a_idx] = mv
            we = float(np.linalg.eigvalsh(M_chk)[0])

            Ym = np.zeros((nU2, nU2)); yv = -U_v
            Ym[p_a_idx, p_b_idx] = yv; Ym[p_b_idx, p_a_idx] = yv
            ey, ecy = np.linalg.eigh(Ym); posy = ey > 0.0
            if np.any(posy):
                Yp = (ecy[:, posy] * ey[posy][None, :]) @ ecy[:, posy].T
                s_psd = rho_m * (S6_sc @ (mult_t2 * Yp[p_a_idx, p_b_idx]))
            else:
                s_psd = np.zeros(n6)
            sn = float(np.linalg.norm(s_psd, np.inf))
            dual_max = 0.0
            if sn > 1e-8:
                rlp = linprog(-(s_psd / sn), A_eq=A_eq_csc, b_eq=b_eq, bounds=(0.0, None), method="highs")
                dual_max = (-float(rlp.fun)) if rlp.success else -1e9
            print(f"    iter {it:4d}: worst_eig={we:.2e} bal_err={bal_err:.2e} dual_max={dual_max:.3e} ({time.time()-t0:.1f}s)", flush=True)
            if we >= -1e-6 and bal_err < 1e-6:
                print("  Result: Flag6(Fano, Type-2) FEASIBLE! Inspecting p*...", flush=True)
                M_v = B_v = R_v = 0.0
                for oi, w in enumerate(p_pos):
                    if w <= 1e-12: continue
                    a6 = adjs[oi]
                    for x, y, z3 in itertools.combinations(range(6), 3):
                        ln = len({a6[x][y], a6[x][z3], a6[y][z3]})
                        if ln == 1: M_v += w * 0.05
                        elif ln == 2: B_v += w * 0.05
                        else: R_v += w * 0.05
                print(f"    p* triangle densities: M={M_v:.5f}, B={B_v:.5f}, R={R_v:.5f}, active(>1e-4)={int(np.sum(p_pos>1e-4))}", flush=True)
                break
            if sn > 1e-8 and dual_max < -1e-6:
                print(f"  >>> [BREAKTHROUGH!!] Flag6(Fano, Type-2) PROVED INFEASIBLE (dual_max={dual_max:.3e})!! <<<", flush=True)
                break


def main():
    t0 = time.time()
    print("[Stage 2A: 6-Vertex Flag6 Prototype for C_6 (m = 7) on Fano (Orb 14)]", flush=True)
    orbits, adjs, canon6, canon5, gl = enumerate_fano_k6_orbits()
    run_flag6_fano_sdp(orbits, adjs, canon6, canon5, gl)
    print(f"\nCompleted Stage 2A in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
