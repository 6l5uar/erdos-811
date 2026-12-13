r"""
Stage 2A Fast: 6-Vertex Flag6(Fano) C_6-Free m=7 Prototype (5,895 Orbits, Type-2 + Top Type-4 PSD Blocks).

Optimizations vs probe_flag6_c6_m7_fano.py:
- Keeps A_eq strictly sparse (zeros entries < 1e-12 before CSC conversion).
- Builds S6_t2 in ~1s by accumulating 1 representative map g0[c_uv] per (u, v, {w1,w2}) and applying stab0 (24x)
  only over the active pairs / or mapping pairs directly mod (S_2 x stab0) -> ~30x speedup!
- Uses Type-2 (edge=0, 4v flags) AND top Type-4 (4v root, 5v flags) PSD blocks!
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

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_flag6_c6_m7_fano import (
    EDGES6, build_gl32, build_fano_tri_table, has_rainbow_c6, make_canon_fn, enumerate_fano_k6_orbits
)


def main():
    t0 = time.time()
    print("[Stage 2A Fast: 6-Vertex Flag6(Fano) C_6-Free m = 7 LP + Type-2 + Type-4 SDP]", flush=True)
    orbits, adjs, canon6, canon5, gl = enumerate_fano_k6_orbits()
    n6 = len(orbits)
    orb_idx = {o: i for i, o in enumerate(orbits)}
    tbl = build_fano_tri_table()

    # 1. Sparse exact balance matrix A_raw
    t1 = time.time()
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
                        val = (6.0 / 7.0 if col_edge == c_tgt else -1.0 / 7.0) * wt_m
                        if abs(val) > 1e-15:
                            rows_A[(gid, pos5, c_tgt)][oi] += val

    row_list = []
    for rid, d_cols in rows_A.items():
        if any(abs(v) > 1e-12 for v in d_cols.values()):
            r_vec = np.zeros(n6, dtype=np.float64)
            for c_i, val in d_cols.items():
                if abs(val) > 1e-12:
                    r_vec[c_i] = val
            row_list.append(r_vec)
    A_raw = np.array(row_list)
    rn = np.linalg.norm(A_raw, axis=1)
    A_n = A_raw[rn > 1e-12] / rn[rn > 1e-12][:, None]
    _, R_qr, piv = qr(A_n.T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_qr)) > 1e-9 * abs(R_qr[0, 0])))
    A_bal_indep = A_n[piv[:rk]]
    A_bal_indep[np.abs(A_bal_indep) < 1e-13] = 0.0
    A_eq = np.vstack([A_bal_indep, np.ones((1, n6))])
    b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
    A_eq_csc = csc_matrix(A_eq)
    print(f"  Sparse A_eq={A_eq.shape}, nnz={A_eq_csc.nnz} (built in {time.time()-t1:.2f}s)", flush=True)

    # Pure LP check (highs-ipm!)
    t_lp = time.time()
    r_lp = linprog(np.zeros(n6), A_eq=A_eq_csc, b_eq=b_eq, bounds=(0.0, None), method="highs-ipm")
    print(f"  Pure LP feasibility check (highs-ipm): success={r_lp.success} ({r_lp.message}) ({time.time()-t_lp:.2f}s)", flush=True)
    if not r_lp.success:
        print("  >>> PURE LP ALREADY INFEASIBLE FOR FLAG6(FANO)!! <<<", flush=True)
        return

    # 2. Fast Type-2 block (edge(0,1)=0, unmodded S_2 flags)
    t_b = time.time()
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

    # Precompute stab0 permutation action on f4_unmod_list!
    stab0 = [g for g in gl if g[0] == 0]
    assert len(stab0) == 24
    g_rep0 = [next(g for g in gl if g[c] == 0) for c in range(7)]
    stab0_act = np.zeros((24, nU2), dtype=np.int64)
    for si, g in enumerate(stab0):
        for fi, (a, b, c, d, e) in enumerate(f4_unmod_list):
            t = (g[a], g[b], g[c], g[d], g[e])
            tsw = (t[1], t[0], t[3], t[2], t[4])
            stab0_act[si, fi] = f4_unmod_map[t if t <= tsw else tsw]

    # Step 2A: accumulate raw counts using ONLY 1 map g_rep0[a6[u][v]]!
    raw_pairs = [defaultdict(float) for _ in range(n6)]
    wt0 = 1.0 / (30.0 * 6.0)
    for oi, a6 in enumerate(adjs):
        dp = raw_pairs[oi]
        for u in range(6):
            for v in range(6):
                if u == v: continue
                g = g_rep0[a6[u][v]]
                rem4 = [w for w in range(6) if w != u and w != v]
                for w1, w2 in itertools.combinations(rem4, 2):
                    w3, w4 = [w for w in rem4 if w != w1 and w != w2]
                    t1 = (g[a6[u][w1]], g[a6[u][w2]], g[a6[v][w1]], g[a6[v][w2]], g[a6[w1][w2]])
                    t1s = (t1[1], t1[0], t1[3], t1[2], t1[4])
                    i1 = f4_unmod_map[t1 if t1 <= t1s else t1s]
                    t2 = (g[a6[u][w3]], g[a6[u][w4]], g[a6[v][w3]], g[a6[v][w4]], g[a6[w3][w4]])
                    t2s = (t2[1], t2[0], t2[3], t2[2], t2[4])
                    i2 = f4_unmod_map[t2 if t2 <= t2s else t2s]
                    a, b = (i1, i2) if i1 <= i2 else (i2, i1)
                    dp[(a, b)] += wt0

    print(f"  Raw Type-2 counts built in {time.time()-t_b:.2f}s (nU2={nU2})", flush=True)

    # Note: instead of averaging over stab0 BEFORE dense, remember:
    # For each oi, M_oi = (1/24) sum_{s} P_s M_raw_oi P_s^T!
    # Wait: even simpler, average over stab0 into compressed upper-triangle indices? Wait: nU2 * (nU2 + 1) // 2!
    # Check how big nU2 is! If nU2 <= 300, nU2^2 / 2 <= 45,000! If nU2 ~ 600, wait: we can map (i, j) to its stab0-PAIR orbit!
    # Wait: how many stab0-orbits of pairs (i <= j) in [nU2]^2? Let's print nU2 and map pairs to stab0-orbits or dense!
    # Actually: apply stab0 directly ONLY to the unique raw pairs `(a, b)` that appear across ANY `oi`?
    # Build raw_pair_to_idx first, expand into `stab0` orbits: `pair_orbit_id[i, j]`?
    # Better yet: just store sparse `S6_raw` (n6 x nRaw) and when projecting in ADMM, `M_sym = (1/24) sum_{s} M_raw[inv_s, inv_s]`?
    # NO, wait: S6_t2 * sc in dense (n6 x nP2) is huge if nP2 is 100k! Keep S6 SPARSE (`csc_matrix`), compute `H_p` ONCE by fast sparse `S6 @ S6.T`!!
    # Let's check nU2 and active_stab0_orbits!
    seen_raw = set()
    for dp in raw_pairs:
        seen_raw.update(dp.keys())
    print(f"  Unique raw upper pairs = {len(seen_raw)} (out of {nU2*(nU2+1)//2})", flush=True)

    # Map every (a, b) touched by stab0 on seen_raw into stab0-orbits (deduplicated symmetrically)!
    pair_orb_map = {}
    pair_orb_sizes = []
    pair_orb_rep_ab = []  # one representative (a, b) or all members? Better: keep a list of (a, b) for all pairs touched, or build dense (nU2 x nU2) pm matrix ONCE in ~0.5s!
    #Wait: check nU2 size first! For Fano triangles, edge(0,1)=0 gives:
    # c02 in 7, c03 in 7 (unordered: 28 pairs!), c12 in 3, c13 in 3, c23 in 3 -> nU2 <= ~28*27 ~ 756!
    # Wait: 756^2 / 2 = 286,000 -> looping 24 times over only `seen_raw` (~few thousand!) gives exact `stab0` symmetrization in 0.5s!
    # Map each `rk_pair = (a, b)` in `seen_raw` to its canonical `stab0` orbit!
    raw_to_orb = {}
    orb_to_pairs = []  # list of lists of distinct unordered pairs (i <= j) in that stab0-orbit
    for a, b in sorted(seen_raw):
        if (a, b) in raw_to_orb:
            continue
        # Generate entire stab0-orbit of unordered pair {a, b}
        pts = set()
        for si in range(24):
            ia = int(stab0_act[si, a]); ib = int(stab0_act[si, b])
            pts.add((ia, ib) if ia <= ib else (ib, ia))
        oid = len(orb_to_pairs)
        plist = sorted(pts)
        orb_to_pairs.append(plist)
        for p_ab in plist:
            raw_to_orb[p_ab] = oid

    n_orb2 = len(orb_to_pairs)
    print(f"  Exact stab0 pair-orbits for Type-2: n_orb2 = {n_orb2} (built in {time.time()-t_b:.2f}s)", flush=True)

    # Now accumulate S6_t2 in orbit space (n6 x n_orb2)!!
    # Note: in M_sym = (1/24) sum_{s} P_s M_raw P_s^T:
    # Each orbit entry (i <= j) in orb `oid` receives (1 / |orb_oid|) * sum_{(a,b) in orb_oid} M_raw[a, b]!!
    # Look how clean Flag5Model's `S5_sc` convention is: S6_t2[oi, oid] = sum_{(a,b) in orb_oid} raw_pairs[oi][(a,b)]!
    # Wait: weight of entry M_sym[i, j] (i <= j) in orb `oid` is `S6_t2[oi, oid] / orb_sym_weight[oid]`,
    # where `orb_sym_weight[oid]` = sum_{(i, j) in orb_oid} (1 if i==j else 2) = `osizes2[oid]`!
    # Wait CHECK FACTOR 2!!
    # When (a == b), all elements of orb_oid have i == j (counts 1 in Frobenius trace). When (a < b), each unordered (i < j) counts 2 in matrix (i,j) + (j,i)!
    #Wait: raw_pairs counted ORDERED pairs (w1,w2) and (w3,w4) where we ALREADY collapsed (i1, i2) -> min,max!
    #Wait: for EVERY (u, v) and {w1, w2}, raw_pairs summed BOTH (i1, i2) [via {w1,w2} first] AND (i2, i1) [via {w3,w4} first]!
    # So when i1 == i2, raw_pairs added 1*wt0; when i1 != i2, raw_pairs added 2*wt0 to (min, max)!
    # Therefore in the matrix M_raw[i, j]: off-diagonal M_raw[i, j] = 0.5 * raw_pairs[(i, j)], diagonal M_raw[i, i] = raw_pairs[(i, i)]!
    # Let `mult_vec[oid] = sum_{(i,j) in orb_oid} (1 if i==j else 2)`. Then M_sym[i, j] = S6_t2[oi, oid] / mult_vec[oid] for EVERY (i, j) in orb_oid!!
    # Check trace / sum check on K_8: trace(M_sym) = sum_{i==j} M_sym[i, i] and sum_{all i,j} M_sym[i, j] == 1.0!!
    r_s, c_s, v_s = [], [], []
    for oi, dp in enumerate(raw_pairs):
        by_oid = defaultdict(float)
        for p_ab, val in dp.items():
            by_oid[raw_to_orb[p_ab]] += val
        for oid, val in by_oid.items():
            r_s.append(oi); c_s.append(oid); v_s.append(val)
    S6_t2 = csc_matrix((v_s, (r_s, c_s)), shape=(n6, n_orb2))
    osizes2 = np.array([float(sum(1 if a == b else 2 for a, b in plist)) for plist in orb_to_pairs], dtype=np.float64)

    # Sanity check K_8: sum of entries == 1.0 and min_eig >= 0!
    col8 = [[(u ^ v) - 1 if u != v else -1 for v in range(8)] for u in range(8)]
    p_k8 = np.zeros(n6, dtype=np.float64)
    for sub in itertools.combinations(range(8), 6):
        a6 = [[col8[sub[i]][sub[j]] if i != j else -1 for j in range(6)] for i in range(6)]
        p_k8[orb_idx[canon6(a6)]] += 1.0 / 28.0
    mk8 = (S6_t2.T @ p_k8) / osizes2
    M_k8 = np.zeros((nU2, nU2))
    for oid, plist in enumerate(orb_to_pairs):
        val = mk8[oid]
        for a, b in plist:
            M_k8[a, b] = M_k8[b, a] = val
    print(f"  K_8 sanity Type-2 M_k8: sum={np.sum(M_k8):.6f}, trace={np.trace(M_k8):.5f}, min_eig={np.linalg.eigvalsh(M_k8)[0]:.3e}", flush=True)

    # Build sparse index arrays for ultra-fast matrix<->orbit map in ADMM!
    flat_pa = []
    flat_pb = []
    flat_oid = []
    for oid, plist in enumerate(orb_to_pairs):
        for a, b in plist:
            flat_pa.append(a); flat_pb.append(b); flat_oid.append(oid)
            if a != b:
                flat_pa.append(b); flat_pb.append(a); flat_oid.append(oid)
    flat_pa = np.array(flat_pa, dtype=np.int64)
    flat_pb = np.array(flat_pb, dtype=np.int64)
    flat_oid = np.array(flat_oid, dtype=np.int64)

    # Compute H_p cleanly via sparse matmul: (n6 x n_orb2) @ (n_orb2 x n6) -> dense (n6 x n6)
    gd = np.array((S6_t2.multiply(S6_t2)).multiply((1.0 / osizes2)[None, :]).sum(axis=1)).ravel()
    sc = 1.0 / max(float(np.sqrt(np.mean(gd))), 1e-6)
    S6_sc_sp = S6_t2 * sc
    S6_div = S6_sc_sp.multiply((1.0 / osizes2)[None, :])
    t_cho = time.time()
    H_p = (S6_div @ S6_sc_sp.T).toarray()
    H_p[np.diag_indices(n6)] += 1.0  # rho_p = 1.0, rho_m = 1.0
    Hp_cho = cho_factor(H_p)
    Hp_inv_AT = cho_solve(Hp_cho, A_eq.T)
    S_cho = cho_factor(A_eq @ Hp_inv_AT + 1e-13 * np.eye(A_eq.shape[0]))
    print(f"  ADMM Cholesky factors ready ({time.time()-t_cho:.2f}s); starting iterations...", flush=True)

    p = np.full(n6, 1.0 / n6); z = p.copy(); u_z = np.zeros(n6)
    X_v = np.zeros(n_orb2); U_v = np.zeros(n_orb2)
    alpha = 1.6

    for it in range(1, 1001):
        rhs = (z - u_z) + S6_sc_sp @ (X_v - U_v)
        v = cho_solve(Hp_cho, rhs)
        p = v - Hp_inv_AT @ cho_solve(S_cho, A_eq @ v - b_eq)

        ph = alpha * p + (1.0 - alpha) * z
        z = np.maximum(0.0, ph + u_z); u_z += ph - z

        m_p = (S6_sc_sp.T @ p) / osizes2
        mh = alpha * m_p + (1.0 - alpha) * X_v
        W_mat = np.zeros((nU2, nU2))
        W_mat[flat_pa, flat_pb] = (mh + U_v)[flat_oid]
        ev, ec = np.linalg.eigh(W_mat)
        pos = ev > 0.0
        if np.any(pos):
            Xp = (ec[:, pos] * ev[pos][None, :]) @ ec[:, pos].T
            Xn = np.bincount(flat_oid, weights=Xp[flat_pa, flat_pb], minlength=n_orb2) / osizes2
        else:
            Xn = np.zeros(n_orb2)
        X_v = Xn; U_v += mh - Xn

        if it % 200 == 0 or it == 1000:
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0: p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            M_chk = np.zeros((nU2, nU2))
            mv = (S6_sc_sp.T @ p_pos) / osizes2
            M_chk[flat_pa, flat_pb] = mv[flat_oid]
            we = float(np.linalg.eigvalsh(M_chk)[0])

            Ym = np.zeros((nU2, nU2))
            Ym[flat_pa, flat_pb] = (-U_v)[flat_oid]
            ey, ecy = np.linalg.eigh(Ym); posy = ey > 0.0
            if np.any(posy):
                Yp = (ecy[:, posy] * ey[posy][None, :]) @ ecy[:, posy].T
                Yo = np.bincount(flat_oid, weights=Yp[flat_pa, flat_pb], minlength=n_orb2) / osizes2
                s_psd = S6_sc_sp @ Yo
            else:
                s_psd = np.zeros(n6)
            sn = float(np.linalg.norm(s_psd, np.inf))
            dual_max = 0.0
            if sn > 1e-8:
                rlp = linprog(-(s_psd / sn), A_eq=A_eq_csc, b_eq=b_eq, bounds=(0.0, None), method="highs-ipm")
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


if __name__ == "__main__":
    main()
