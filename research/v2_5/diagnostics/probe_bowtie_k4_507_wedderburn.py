#!/usr/bin/env python3
"""Task 2: Full 507 x 507 S_4-Wedderburn-Reduced PSD Attack on Bowtie (m=6) & M=0.

Strictly inside scratch/, OMP_NUM_THREADS=1.
Uses `C:\\Users\\exyno\\.venvs\\erdos-solvers\\Scripts\\python.exe`.

Decomposes R^{507} into the 5 exact real orthogonal irreps of S_4:
  lambda in {1 (dim 1), 1' (dim 1), 2 (dim 2), 3 (dim 3), 3' (dim 3)}.
Compresses the 12,119 valid S_4 x Z_2 triple-orbits w into S_4 x Z_2 pair-orbits u = S_pair @ w
for the PSD blocks M_lambda(u) = U_lambda^T P(u) U_lambda >> 0.

Runs:
  - Stage A: Standalone 507x507 K_4-rooted 6v balance LP + ALL 5 Wedderburn PSD blocks.
             If INFEASIBLE => Bowtie-free & M=0 is KILLED!
  - Stage B: Coupled Flag5+PSD (655 orbits) + FULL 507x507 K_4-rooted 6v balance + ALL 5 PSD blocks!
             Solves feas (min 0), min/max K4_4, min/max nonW33.
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import sys
import time
import itertools
import collections
import numpy as np
import scipy.sparse as sp
import cvxpy as cp

SCRATCH = r"C:\Users\exyno\.gemini\antigravity\brain\a42bbc6a-46a4-460d-ad8a-bdada2c1bc40\scratch"
REPO_RESEARCH = r"C:\Users\exyno\.gemini\antigravity\scratch\erdos-811\research"
sys.path.insert(0, REPO_RESEARCH)
sys.path.insert(0, SCRATCH)


def perm_sign(p):
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv += 1
    return 1.0 if inv % 2 == 0 else -1.0


def perm_compose(p, q):
    """Composition (p o q)(i) = p[q[i]]."""
    return tuple(p[q[i]] for i in range(len(p)))


def build_s4_irreps(s4_list):
    """Construct exact real orthogonal matrix representations D^(lam) : S_4 -> O(d_lam)
    for all 5 irreps: 1(1), 1'(1), 2(2), 3(3), 3'(3).
    Verifies homomorphism D(pq) = D(p)D(q), orthogonality, and Schur orthogonality!
    """
    # Standard 3D irrep (3): act on {e_0, e_1, e_2, e_3} minus span(1,1,1,1)
    # Fixed orthonormal basis of {sum x_i = 0}:
    B3 = np.array([
        [1, -1, 0, 0],
        [1, 1, -2, 0],
        [1, 1, 1, -3],
    ], dtype=np.float64)
    B3[0] /= np.linalg.norm(B3[0])
    B3[1] /= np.linalg.norm(B3[1])
    B3[2] /= np.linalg.norm(B3[2])
    assert np.allclose(B3 @ B3.T, np.eye(3), atol=1e-14)

    # 2D irrep (2): factor through S_4 / V_4 ~ S_3!
    # Map each p in S_4 to the induced permutation on the 3 perfect matchings of {0,1,2,3}:
    #   m0 = {{0,1},{2,3}}, m1 = {{0,2},{1,3}}, m2 = {{0,3},{1,2}}.
    matchings = [
        frozenset([frozenset([0, 1]), frozenset([2, 3])]),
        frozenset([frozenset([0, 2]), frozenset([1, 3])]),
        frozenset([frozenset([0, 3]), frozenset([1, 2])]),
    ]
    m_idx = {m: i for i, m in enumerate(matchings)}
    B2 = np.array([
        [1, -1, 0],
        [1, 1, -2],
    ], dtype=np.float64)
    B2[0] /= np.linalg.norm(B2[0])
    B2[1] /= np.linalg.norm(B2[1])
    assert np.allclose(B2 @ B2.T, np.eye(2), atol=1e-14)

    irreps = {"1": {}, "1p": {}, "2": {}, "3": {}, "3p": {}}
    for p in s4_list:
        sgn = perm_sign(p)
        irreps["1"][p] = np.array([[1.0]])
        irreps["1p"][p] = np.array([[sgn]])
        # 4x4 permutation matrix P(p) with (P e_i) = e_{p[i]}
        P4 = np.zeros((4, 4))
        for i in range(4):
            P4[p[i], i] = 1.0
        D3 = B3 @ P4 @ B3.T
        irreps["3"][p] = D3
        irreps["3p"][p] = sgn * D3
        # 3x3 permutation matrix on matchings
        P3 = np.zeros((3, 3))
        for mi, mset in enumerate(matchings):
            pm = frozenset(frozenset(p[x] for x in pair) for pair in mset)
            P3[m_idx[pm], mi] = 1.0
        irreps["2"][p] = B2 @ P3 @ B2.T

    # Strictly verify homomorphism and orthogonality!
    dims = {"1": 1, "1p": 1, "2": 2, "3": 3, "3p": 3}
    for name, Dmap in irreps.items():
        d = dims[name]
        for p in s4_list:
            Dp = Dmap[p]
            assert np.allclose(Dp.T @ Dp, np.eye(d), atol=1e-13), f"{name} not orthogonal"
            for q in s4_list:
                pq = perm_compose(p, q)
                assert np.allclose(Dmap[pq], Dp @ Dmap[q], atol=1e-13), f"{name} not hom"
    # Verify Schur orthogonality sum_g D_11(g) D_11(g) == 24/d
    for name, Dmap in irreps.items():
        d = dims[name]
        s = sum(Dmap[p][0, 0] ** 2 for p in s4_list)
        assert abs(s - 24.0 / d) < 1e-12
    return irreps, dims


def main():
    t_start = time.time()
    print("=== Task 2: Full 507x507 S_4-Wedderburn PSD Attack on Bowtie (m=6) & M=0 ===")

    # 1. Enumerate the 507 valid Bowtie-free M=0 5v flags on rainbow K_4
    m = 6
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    k4_col = {e: i for i, e in enumerate(k4_edges)}
    cmat4 = [[0] * 4 for _ in range(4)]
    for (u, v), c in k4_col.items():
        cmat4[u][v] = cmat4[v][u] = c

    valid_flags = []
    for f in itertools.product(range(m), repeat=4):
        ok = True
        for a, b in itertools.combinations(range(4), 2):
            if f[a] == f[b] == cmat4[a][b]:
                ok = False; break
        if not ok: continue
        for (a1, a2), (b1, b2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
            if len({cmat4[a1][a2], cmat4[b1][b2], f[0], f[1], f[2], f[3]}) == 6:
                ok = False; break
        if not ok: continue
        for c in range(4):
            others = [v for v in range(4) if v != c]
            for d in others:
                a1, a2 = [v for v in others if v != d]
                if len({cmat4[c][a1], cmat4[c][a2], cmat4[a1][a2], cmat4[c][d], f[c], f[d]}) == 6:
                    ok = False; break
            if not ok: break
        if ok:
            valid_flags.append(f)
    nF = len(valid_flags)
    flag_to_idx = {f: i for i, f in enumerate(valid_flags)}
    print(f"Valid 5v flags on rainbow K_4: {nF}")

    # 2. S_4 action and exact irrep decomposition of R^{507}
    s4_list = list(itertools.permutations(range(4)))
    irreps, dims = build_s4_irreps(s4_list)
    print("S_4 real orthogonal irreps verified (hom + orthogonality + Schur).")

    s4_perms = []
    s4_act = np.zeros((24, nF), dtype=np.int32)
    s4_cact = np.zeros((24, 6), dtype=np.int32)
    for pi, p in enumerate(s4_list):
        cp_map = [0] * 6
        for (u, v), ci in k4_col.items():
            pu, pv = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
            cp_map[ci] = k4_col[(pu, pv)]
        s4_perms.append((p, cp_map))
        s4_cact[pi] = cp_map
        for i, f in enumerate(valid_flags):
            nf = [0] * 4
            for u in range(4):
                nf[p[u]] = cp_map[f[u]]
            s4_act[pi, i] = flag_to_idx[tuple(nf)]

    # Verify left action: R(pq) = R(p) R(q) where (R(p) e_i) = e_{p.i}
    p_idx = {p: i for i, p in enumerate(s4_list)}
    for p in s4_list[:6]:
        for q in s4_list[:6]:
            pq = perm_compose(p, q)
            assert np.array_equal(s4_act[p_idx[pq]], s4_act[p_idx[p], s4_act[p_idx[q]]])

    # Build isotypic projectors P_{lam, 11} = (d/24) sum_g D_{11}(g) R(g)
    # Note: R(g) is real orthogonal permutation matrix: (R(g))[act[g, i], i] = 1
    U_blocks = {}
    total_dim = 0
    for name in ("1", "1p", "2", "3", "3p"):
        d = dims[name]
        P_proj = np.zeros((nF, nF), dtype=np.float64)
        for pi, p in enumerate(s4_list):
            coeff = irreps[name][p][0, 0]
            if abs(coeff) > 1e-15:
                act_p = s4_act[pi]
                P_proj[act_p, np.arange(nF)] += coeff
        P_proj *= (d / 24.0)
        # P_{lam, 11} is symmetric idempotent!
        sym_err = np.max(np.abs(P_proj - P_proj.T))
        idem_err = np.max(np.abs(P_proj @ P_proj - P_proj))
        assert sym_err < 1e-12 and idem_err < 1e-12, f"{name}: sym={sym_err}, idem={idem_err}"
        evals, evecs = np.linalg.eigh(P_proj)
        assert np.all((np.abs(evals) < 1e-11) | (np.abs(evals - 1.0) < 1e-11)), f"{name}: non-0/1 eig"
        keep = np.where(evals > 0.5)[0]
        U_lam = evecs[:, keep]
        U_blocks[name] = (d, U_lam)
        total_dim += d * U_lam.shape[1]
        print(f"  Irrep {name:2s} (d={d}): k={U_lam.shape[1]:2d} (d*k={d*U_lam.shape[1]:3d}), sym_err={sym_err:.1e}, idem_err={idem_err:.1e}")
    assert total_dim == nF, f"total_dim {total_dim} != {nF}"

    # 3. Build 507x507 valid_mask (Bowtie-free M=0 6v gluings)
    t1 = time.time()
    bt_45 = []
    for c in range(6):
        others = [v for v in range(6) if v != c]
        for p1 in itertools.combinations(others, 2):
            rem = [v for v in others if v not in p1]
            for p2 in itertools.combinations(rem, 2):
                if p1 < p2:
                    verts = (c, p1[0], p1[1], p2[0], p2[1])
                    if 4 in verts and 5 in verts:
                        a1, a2 = p1; b1, b2 = p2
                        es = [tuple(sorted(e)) for e in [(c, a1), (c, a2), (a1, a2), (c, b1), (c, b2), (b1, b2)]]
                        k4m = 0; f_list = []; g_list = []; has45 = False
                        for x, y in es:
                            if y < 4: k4m |= (1 << cmat4[x][y])
                            elif y == 4: f_list.append(x)
                            elif x == 4: has45 = True
                            else: g_list.append(x)
                        bt_45.append((k4m, tuple(f_list), tuple(g_list), has45))
    bt_all = [(k4m, fl, gl) for k4m, fl, gl, h in bt_45 if not h]
    bt_one = [(k4m, fl, gl) for k4m, fl, gl, h in bt_45 if h]
    f_arr = np.array(valid_flags, dtype=np.int32)
    bt_forbid = np.zeros((nF, nF), dtype=np.int32)
    for u in range(4):
        for c in range(6):
            idx_u = np.where(f_arr[:, u] == c)[0]
            if len(idx_u):
                bt_forbid[np.ix_(idx_u, idx_u)] |= (1 << c)
    for k4m, fl, gl in bt_all:
        f_ok = np.ones(nF, dtype=bool); fm = np.full(nF, k4m, dtype=np.int32)
        for u in fl:
            bit = 1 << f_arr[:, u]; f_ok &= ((fm & bit) == 0); fm |= bit
        g_ok = np.ones(nF, dtype=bool); gm = np.full(nF, k4m, dtype=np.int32)
        for u in gl:
            bit = 1 << f_arr[:, u]; g_ok &= ((gm & bit) == 0); gm |= bit
        fi = np.where(f_ok)[0]; gi = np.where(g_ok)[0]
        if len(fi) and len(gi):
            disj = ((fm[fi] ^ k4m)[:, None] & (gm[gi] ^ k4m)[None, :]) == 0
            ii, jj = np.where(disj)
            bt_forbid[fi[ii], gi[jj]] |= 63
    for k4m, fl, gl in bt_one:
        f_ok = np.ones(nF, dtype=bool); fm = np.full(nF, k4m, dtype=np.int32)
        for u in fl:
            bit = 1 << f_arr[:, u]; f_ok &= ((fm & bit) == 0); fm |= bit
        g_ok = np.ones(nF, dtype=bool); gm = np.full(nF, k4m, dtype=np.int32)
        for u in gl:
            bit = 1 << f_arr[:, u]; g_ok &= ((gm & bit) == 0); gm |= bit
        fi = np.where(f_ok)[0]; gi = np.where(g_ok)[0]
        if len(fi) and len(gi):
            fe = (fm[fi] ^ k4m)[:, None]; ge = (gm[gi] ^ k4m)[None, :]
            disj = (fe & ge) == 0
            miss = 63 ^ (k4m | fe | ge)
            ii, jj = np.where(disj)
            bt_forbid[fi[ii], gi[jj]] |= miss[ii, jj]
    valid_mask = 63 ^ bt_forbid
    assert np.array_equal(valid_mask, valid_mask.T)

    # 4. S_4 flag orbits, S_4 x Z_2 PAIR-orbits u, and S_4 x Z_2 TRIPLE-orbits w!
    flag_orb = np.zeros(nF, dtype=np.int32)
    rep_to_oid = {}
    orb_reps = []
    orb_map = collections.defaultdict(list)
    for i in range(nF):
        rep = int(np.min(s4_act[:, i]))
        if rep not in rep_to_oid:
            rep_to_oid[rep] = len(orb_reps)
            orb_reps.append(rep)
        oid = rep_to_oid[rep]
        flag_orb[i] = oid
        orb_map[oid].append(i)
    nO = len(orb_reps)

    # Enumerate valid pair-orbits (i, j) under S_4 x Z_2
    pair_orb_id = {}
    pair_orb_rep = []
    for o1 in range(nO):
        i = orb_map[o1][0]
        for j in range(nF):
            if valid_mask[i, j] == 0:
                continue
            a1 = s4_act[:, i]; a2 = s4_act[:, j]
            best = None
            for k in range(24):
                x, y = int(a1[k]), int(a2[k])
                t = (x, y) if x <= y else (y, x)
                if best is None or t < best:
                    best = t
            if best not in pair_orb_id:
                pair_orb_id[best] = len(pair_orb_rep)
                pair_orb_rep.append(best)
    nPO = len(pair_orb_rep)

    # Enumerate valid triple-orbits (i, j, c) under S_4 x Z_2 AND map each to its pair-orbit!
    triple_orb_id = {}
    triple_orb_rep = []
    triple_to_pair = []
    for o1 in range(nO):
        i = orb_map[o1][0]
        for j in range(nF):
            vm = int(valid_mask[i, j])
            if vm == 0: continue
            a1 = s4_act[:, i]; a2 = s4_act[:, j]
            best_p = None
            for k in range(24):
                x, y = int(a1[k]), int(a2[k])
                t = (x, y) if x <= y else (y, x)
                if best_p is None or t < best_p: best_p = t
            pid = pair_orb_id[best_p]
            for c in range(6):
                if not ((vm >> c) & 1): continue
                ac = s4_cact[:, c]
                best = None
                for k in range(24):
                    x, y, z = int(a1[k]), int(a2[k]), int(ac[k])
                    t = (x, y, z) if x <= y else (y, x, z)
                    if best is None or t < best: best = t
                if best not in triple_orb_id:
                    triple_orb_id[best] = len(triple_orb_rep)
                    triple_orb_rep.append(best)
                    triple_to_pair.append(pid)
    nTO = len(triple_orb_rep)
    print(f"Orbits built in {time.time()-t1:.2f}s: nO={nO}, nPO={nPO} pair-orbits, nTO={nTO} triple-orbits")

    # Build sparse matrices:
    #   S_pair (nPO, nTO): u[pid] = sum_{(x,y) in pid, z} P(x, y, z)
    #   (Actually let w[tid] = probability of a single ordered triple (x,y,z) in orbit tid,
    #    and u[pid] = probability of a single ordered pair (x,y) in pair-orbit pid!
    #    Even simpler: w[tid] = TOTAL prob of orbit tid? Wait: if P(x,y) = sum_z P(x,y,z),
    #    let w[tid] be prob per ORDERED triple in tid, and u[pid] be prob per ORDERED pair in pid!
    #    Then u[pid] = (1/size_ord(pid)) * sum_{tid->pid} size_ord(tid) * w[tid]!)
    t2 = time.time()
    pair_entries = []  # for each pid, list of unique ordered (x, y)
    pair_sizes = np.zeros(nPO, dtype=np.float64)
    for pid, (i0, j0) in enumerate(pair_orb_rep):
        seen_p = set()
        for k in range(24):
            x, y = int(s4_act[k, i0]), int(s4_act[k, j0])
            seen_p.add((x, y))
            seen_p.add((y, x))
        pair_entries.append(list(seen_p))
        pair_sizes[pid] = len(seen_p)

    # S_pair_map: u[pid] = sum_{tid -> pid} (size_ord(tid) / size_ord(pid)) * w[tid]
    fc_orb_id = {}
    fc_orbs = []
    for o1 in range(nO):
        i = orb_map[o1][0]
        for c in range(6):
            a1 = s4_act[:, i]; ac = s4_cact[:, c]
            best = min((int(a1[k]), int(ac[k])) for k in range(24))
            if best not in fc_orb_id:
                fc_orb_id[best] = len(fc_orbs)
                fc_orbs.append(best)
    nFC = len(fc_orbs)

    eq_map = collections.defaultdict(float)
    marg_map = collections.defaultdict(float)
    sizes_ord = np.zeros(nTO, dtype=np.float64)
    sp_r, sp_c, sp_v = [], [], []
    for tid, (i0, j0, c0) in enumerate(triple_orb_rep):
        seen_ord = set()
        for k in range(24):
            x, y, z = int(s4_act[k, i0]), int(s4_act[k, j0]), int(s4_cact[k, c0])
            seen_ord.add((x, y, z))
            seen_ord.add((y, x, z))
        sz = float(len(seen_ord))
        sizes_ord[tid] = sz
        pid = triple_to_pair[tid]
        sp_r.append(pid); sp_c.append(tid); sp_v.append(sz / pair_sizes[pid])
        for x, y, z in seen_ord:
            ax = s4_act[:, x]; az = s4_cact[:, z]
            fcrep = min((int(ax[k]), int(az[k])) for k in range(24))
            eq_map[(fc_orb_id[fcrep], tid)] += 1.0
            for zp in range(6):
                azp = s4_cact[:, zp]
                fcrep_p = min((int(ax[k]), int(azp[k])) for k in range(24))
                eq_map[(fc_orb_id[fcrep_p], tid)] -= 1.0 / 6.0
            marg_map[(flag_orb[x], tid)] += 1.0

    S_pair = sp.csc_matrix((sp_v, (sp_r, sp_c)), shape=(nPO, nTO), dtype=np.float64)
    A_fc = sp.lil_matrix((nFC, nTO), dtype=np.float64)
    for (ri, ci), val in eq_map.items():
        if abs(val) > 1e-12: A_fc[ri, ci] = val
    A_fc = A_fc.tocsc()
    M_w = sp.lil_matrix((nO, nTO), dtype=np.float64)
    for (ri, ci), val in marg_map.items():
        M_w[ri, ci] = val
    M_w = M_w.tocsc()

    # Build dense-to-sparse basis maps B_lam[pid] = vec(U_lam^T E_{pid} U_lam)
    # where E_{pid} has 1 on each ordered (x, y) in pair_entries[pid]!
    # Trick for huge speed: compute U_lam[xs] and U_lam[ys] vectorized!
    # Wait: for each pair (x, y) in pair_entries[pid], U_lam[x, :].T @ U_lam[y, :] is k x k!
    # Summing over all (x, y) in pair_entries[pid] = U_lam[xs].T @ U_lam[ys]!
    # Even faster: we only need the UPPER triangle (k*(k+1)/2 entries)! No, full (k*k) is easy for cp.reshape.
    # Let's check memory: max k = ~60 -> k*k = 3600, nPO ~ 4000 -> dense 3600*4000 = 14M floats (~112MB) -> OK,
    # Wait: build ONE block at a time and check nnz! Also verify exact spectral equivalence on a random u!
    print(f"Building 5 irrep PSD basis maps (nPO={nPO})...")
    rng = np.random.default_rng(20261225)
    u_test = rng.uniform(0.1, 1.0, size=nPO)
    P_full_test = np.zeros((nF, nF), dtype=np.float64)
    for pid, ent in enumerate(pair_entries):
        xs = [x for x, _ in ent]
        ys = [y for _, y in ent]
        P_full_test[xs, ys] = u_test[pid]
    assert np.allclose(P_full_test, P_full_test.T, atol=1e-14)
    full_evals = np.linalg.eigvalsh(P_full_test)

    # Verify via U_lam^T P_full_test U_lam!
    rep_evals = []
    block_maps = {}
    for name in ("1", "1p", "2", "3", "3p"):
        d, U_lam = U_blocks[name]
        k = U_lam.shape[1]
        M_test = U_lam.T @ P_full_test @ U_lam
        M_test = 0.5 * (M_test + M_test.T)
        ev = np.linalg.eigvalsh(M_test)
        for _ in range(d):
            rep_evals.extend(ev.tolist())
        # Build (k*k, nPO) map: use symmetrized basis? Only compute if using SDP
        rows_b = np.zeros((k * k, nPO), dtype=np.float64)
        for pid, ent in enumerate(pair_entries):
            xs = [x for x, _ in ent]
            ys = [y for _, y in ent]
            mat = U_lam[xs].T @ U_lam[ys]
            mat = 0.5 * (mat + mat.T)
            rows_b[:, pid] = mat.reshape(-1)
        # Verify linear map matches M_test
        assert np.allclose(rows_b @ u_test, M_test.reshape(-1), atol=1e-12)
        block_maps[name] = (k, d, sp.csc_matrix(np.where(np.abs(rows_b) > 1e-14, rows_b, 0.0)))
        print(f"  Block {name:2s}: k={k:2d} (d={d}), map nnz={block_maps[name][2].nnz}")
    rep_evals = np.sort(np.array(rep_evals))
    spec_err = float(np.max(np.abs(full_evals - rep_evals)))
    print(f"  SELF-CHECK: max |spec(507x507) - union d*spec(blocks)| = {spec_err:.2e}  ({time.time()-t2:.2f}s)")
    assert spec_err < 1e-11

    # --- Stage A: Standalone 507x507 K_4-rooted 6v balance + ALL 5 Wedderburn PSD blocks ---
    print("\n=== STAGE A: Standalone 507x507 K_4-Rooted 6v (Balance + 5 Wedderburn PSD Blocks) ===")
    w = cp.Variable(nTO, nonneg=True)
    u = cp.Variable(nPO, nonneg=True)
    cons_a = [A_fc @ w == 0, sizes_ord @ w == 1.0, u == S_pair @ w]
    for name in ("1", "1p", "2", "3", "3p"):
        k, d, B_sp = block_maps[name]
        M_expr = cp.reshape(B_sp @ u, (k, k), order="C")
        cons_a.append(0.5 * (M_expr + M_expr.T) >> 0)
    prob_a = cp.Problem(cp.Minimize(0), cons_a)
    t3 = time.time()
    prob_a.solve(solver=cp.CLARABEL, tol_gap_abs=1e-8, tol_gap_rel=1e-8, tol_feas=1e-8, max_iter=200)
    print(f"  STAGE A status = {prob_a.status} ({time.time()-t3:.2f}s)")
    if "infeasible" in prob_a.status:
        print("  *** MASSIVE BREAKTHROUGH!! BOWTIE-FREE & M=0 IS DEAD BY 507x507 K_4-ROOTED 6v!! ***")
        return

    # --- Stage B: Coupled Flag5+PSD + FULL 507x507 K_4-rooted 6v! ---
    print("\n=== STAGE B: Coupled Flag5+PSD (655 orbits) + FULL 507x507 K_4-Rooted 6v ===")
    import flag5_core as fc
    import bowtie_clarabel_sdp as bcs
    all_orbits = fc.enumerate_k5_orbits(6)
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, fc.TARGET_GRAPHS["Bowtie"])]
    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    N_T = model.num_types

    tris5 = list(itertools.combinations(range(5), 3))
    M_vec = np.zeros(N_T)
    W33_vec = np.zeros(N_T)
    for ti, col5 in enumerate(bf_orbits):
        m_cnt = sum(1 for a, b, c in tris5
                    if col5[fc.EDGE5_IDX[(a, b)]] == col5[fc.EDGE5_IDX[(b, c)]] == col5[fc.EDGE5_IDX[(a, c)]])
        M_vec[ti] = m_cnt / 10.0
        W33_vec[ti] = bcs.is_wcut_33(col5)

    m0_idx = np.where(M_vec == 0.0)[0]
    m0_pos = {ti: i for i, ti in enumerate(m0_idx)}
    n_p = len(m0_idx)

    red_data = {}
    s5_by_block = {}
    for bname in ("v1", "mono", "bi", "rain"):
        pair_mat, orbit_sizes, S5, _, _ = bcs.get_block_mats(model, bname)
        red_data[bname] = bcs.wedderburn_reduce_block(pair_mat, orbit_sizes, bname)
        s5_by_block[bname] = S5.astype(np.float64)

    k4_sub_counts = np.zeros((n_p, nO), dtype=np.float64)
    k4_density_vec = np.zeros(N_T, dtype=np.float64)
    for ti, col5 in enumerate(bf_orbits):
        if M_vec[ti] != 0.0: continue
        cmat5 = [[0] * 5 for _ in range(5)]
        for ei, (x, y) in enumerate(fc.EDGES5):
            cmat5[x][y] = cmat5[y][x] = col5[ei]
        n_rk4 = 0
        for drop in range(5):
            verts4 = [v for v in range(5) if v != drop]
            cols4 = [cmat5[verts4[a]][verts4[b]] for a, b in k4_edges]
            if len(set(cols4)) == 6:
                n_rk4 += 1
                cmap = {c: ci for ci, c in enumerate(cols4)}
                f = tuple(cmap[cmat5[verts4[a]][drop]] for a in range(4))
                oid = flag_orb[flag_to_idx[f]]
                k4_sub_counts[m0_pos[ti], oid] += 1.0
        k4_density_vec[ti] = n_rk4 / 5.0

    C_p = sp.csc_matrix(k4_sub_counts.T / 5.0)
    A_eq, b_eq, _ = bcs.make_indep_eq(A_bal, m0_idx)

    # Note: in Stage B, compare strictly against Uncoupled: K4_4 in [0.01820, 0.04794], nonW33 in [0.15386, 0.28920]
    for label, obj_vec, sense in [
        ("feas (min 0)", None, "min"),
        ("min K4_4", k4_density_vec, "min"),
        ("max K4_4", k4_density_vec, "max"),
        ("min nonW33", 1.0 - W33_vec, "min"),
        ("max nonW33", 1.0 - W33_vec, "max"),
    ]:
        p = cp.Variable(n_p, nonneg=True)
        w = cp.Variable(nTO, nonneg=True)
        u = cp.Variable(nPO, nonneg=True)
        cons = [A_eq @ p == b_eq, A_fc @ w == 0, M_w @ w == C_p @ p, u == S_pair @ w]
        for bname, rinfo in red_data.items():
            S_sub = s5_by_block[bname][m0_idx, :]
            for bi, blk in enumerate(rinfo["blocks"]):
                k = blk["k"]
                Map_mat = blk["B_cols"] @ S_sub.T
                Map_sp = sp.csc_matrix(np.where(np.abs(Map_mat) > 1e-14, Map_mat, 0.0))
                if k == 1:
                    cons.append((Map_sp @ p) >= 0)
                else:
                    M_expr = cp.reshape(Map_sp @ p, (k, k), order="C")
                    cons.append(0.5 * (M_expr + M_expr.T) >> 0)
        for name in ("1", "1p", "2", "3", "3p"):
            k, d, B_sp = block_maps[name]
            M_expr = cp.reshape(B_sp @ u, (k, k), order="C")
            cons.append(0.5 * (M_expr + M_expr.T) >> 0)
        obj = cp.Minimize(0) if obj_vec is None else (cp.Minimize(obj_vec[m0_idx] @ p) if sense == "min" else cp.Maximize(obj_vec[m0_idx] @ p))
        prob = cp.Problem(obj, cons)
        tb = time.time()
        prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-7, tol_gap_rel=1e-7, tol_feas=1e-7, max_iter=150)
        dt = time.time() - tb
        if p.value is not None and "optimal" in prob.status:
            pf = np.zeros(N_T); pf[m0_idx] = p.value
            print(f"  {label:14s}: {prob.status:18s} val={prob.value if prob.value is not None else 0:.6f} "
                  f"K4_4={k4_density_vec@pf:.5f} nonW33={(1-W33_vec)@pf:.5f} ({dt:.1f}s)")
        else:
            print(f"  {label:14s}: {prob.status} ({dt:.1f}s)")


if __name__ == "__main__":
    main()
