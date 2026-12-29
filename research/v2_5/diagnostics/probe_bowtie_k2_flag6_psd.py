#!/usr/bin/env python3
"""Stage 19: K_2-Rooted TRUE Flag6-PSD (Exact S_2 x S_5 Wedderburn Decomposition)
+ Ghost Solution Anatomy + Combined Flag6 ??Flag5-PSD ??K_2-Flag6-PSD Cutting-Plane Attack!

Key Schur-Lemma identity for the G = S_2 x S_5 Reynolds average M_K2(x):
  U_rho^T M_K2(x) U_rho = (1/d_rho) sum_{t=1}^{d_rho} (U_rho^{(t)})^T M_raw(x) U_rho^{(t)}
And for any negative eigenvector v of block rho, letting w_t = U_rho^{(t)} v:
  a_6[oi] = (1/d_rho) sum_{(f1,f2,m) in pairs(oi)} m * sum_{t=1}^{d_rho} w_t[f1] * w_t[f2].
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import struct
import sys
import time
import numpy as np
import scipy.sparse as sp
import highspy

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__)); DATA_DIR = os.environ.get("BOWTIE_FLAG6_DATA_DIR", SCRATCH_DIR)
VERIF_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "verifiers"))
sys.path.insert(0, VERIF_DIR)
import verify_bowtie_wave3_exact as w3


def load_flag6_bin(path):
    with open(path, "rb") as f:
        nr, nc, nnz = struct.unpack("<IIQ", f.read(16))
        hm = np.frombuffer(f.read(nc), dtype=np.uint8).copy()
        hk = np.frombuffer(f.read(nc), dtype=np.uint8).copy()
        hp = f.read(1)[0]
        p6 = np.frombuffer(f.read(nc * 8), dtype=np.float64).copy() if hp else None
        dt = np.dtype([("r", "<u4"), ("c", "<u4"), ("v", "<i4")])
        tr = np.frombuffer(f.read(nnz * 12), dtype=dt).copy()
    A = sp.csc_matrix((tr["v"].astype(np.float64), (tr["r"], tr["c"])), shape=(nr, nc))
    return nr, nc, nnz, hm, hk, p6, A


def load_proj5_bin(path):
    with open(path, "rb") as f:
        n5, n6, nnz = struct.unpack("<IIQ", f.read(16))
        k5_keys = np.frombuffer(f.read(n5 * 8), dtype="<u8").copy()
        dt = np.dtype([("k5", "<u4"), ("k6", "<u4"), ("m", "u1")])
        tr = np.frombuffer(f.read(nnz * 9), dtype=dt).copy()
    P = sp.csc_matrix((tr["m"].astype(np.float64) / 6.0, (tr["k5"], tr["k6"])), shape=(n5, n6))
    return n5, n6, nnz, k5_keys, P


def load_k2_bin(path):
    with open(path, "rb") as f:
        D, nG, n_orbs, nnz = struct.unpack("<IIIQ", f.read(20))
        hk = np.frombuffer(f.read(n_orbs), dtype=np.uint8).copy()
        g_sw = np.frombuffer(f.read(nG), dtype=np.uint8).copy()
        g_col = np.frombuffer(f.read(nG * 6), dtype=np.uint8).copy().reshape((nG, 6))
        g_perm = np.frombuffer(f.read(nG * D * 2), dtype="<u2").copy().reshape((nG, D))
        dt = np.dtype([("oi", "<u4"), ("f1", "<u2"), ("f2", "<u2"), ("m", "u1")])
        tr = np.frombuffer(f.read(nnz * 9), dtype=dt).copy()
    return D, nG, n_orbs, nnz, hk, g_sw, g_col, g_perm, tr


def perm_sign(p):
    inv = 0
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]:
                inv += 1
    return -1.0 if (inv % 2) else 1.0


def build_s2_s5_irreps(g_sw, g_col):
    """Build exact orthogonal matrix representations for ALL 14 irreps of G = S_2 x S_5 (order 240)."""
    nG = len(g_sw)
    assert nG == 240
    # Orthonormal basis Q (5 x 4) of 1^perp subset R^5
    Q, _ = np.linalg.qr(np.array([
        [1, -1, 0, 0, 0],
        [1, 1, -2, 0, 0],
        [1, 1, 1, -3, 0],
        [1, 1, 1, 1, -4],
    ], dtype=np.float64).T)
    assert Q.shape == (5, 4)

    # Basis of Sym^2(R^4) -> 10-dim -> extract 5-dim irrep (3,2) via exact S_5 projector!
    def s5_mat_41(pi5):
        P = np.zeros((5, 5), dtype=np.float64)
        for i in range(5):
            P[pi5[i], i] = 1.0
        return Q.T @ P @ Q

    def s5_mat_311(M4):
        # Wedge^2(R^4), 6-dim
        pairs = [(i, j) for i in range(4) for j in range(i + 1, 4)]
        W = np.zeros((6, 6), dtype=np.float64)
        for c, (k, l) in enumerate(pairs):
            for r, (i, j) in enumerate(pairs):
                W[r, c] = M4[i, k] * M4[j, l] - M4[i, l] * M4[j, k]
        return W

    # Build Sym^2(R^4) matrices using orthonormal basis of symmetric 4x4 matrices (10-dim)
    sym_basis = []
    for i in range(4):
        E = np.zeros((4, 4))
        E[i, i] = 1.0
        sym_basis.append(E)
    for i in range(4):
        for j in range(i + 1, 4):
            E = np.zeros((4, 4))
            E[i, j] = E[j, i] = 1.0 / np.sqrt(2.0)
            sym_basis.append(E)

    def sym2_mat(M4):
        S = np.zeros((10, 10), dtype=np.float64)
        for c, Bc in enumerate(sym_basis):
            T = M4 @ Bc @ M4.T
            for r, Br in enumerate(sym_basis):
                S[r, c] = np.sum(Br * T)
        return S

    # Extract exact 5-dim (3,2) subspace of Sym^2(4,1) = (5) + (4,1) + (3,2)
    # Character of (3,2) on S_5: id->5, (12)->1, (123)->-1, (12)(34)->1, (1234)->-1, (12345)->0, (12)(345)->1
    def cyc_type_s5(pi5):
        seen = [False] * 5
        lens = []
        for i in range(5):
            if seen[i]: continue
            c = 0; x = i
            while not seen[x]:
                seen[x] = True; x = pi5[x]; c += 1
            lens.append(c)
        return tuple(sorted(lens, reverse=True))

    chi_32 = {(1,1,1,1,1): 5, (2,1,1,1): 1, (3,1,1): -1, (2,2,1): 1, (4,1): -1, (5,): 0, (3,2): 1}
    # Verify chi_32 on S_5: sum chi^2 / 120 == 1
    s5_perms = list(itertools.permutations(range(5)))
    assert abs(sum(chi_32[cyc_type_s5(p)] ** 2 for p in s5_perms) / 120.0 - 1.0) < 1e-12
    Proj32 = np.zeros((10, 10), dtype=np.float64)
    for p in s5_perms:
        Proj32 += chi_32[cyc_type_s5(p)] * sym2_mat(s5_mat_41(p))
    Proj32 *= (5.0 / 120.0)
    Proj32 = 0.5 * (Proj32 + Proj32.T)
    ev, ec = np.linalg.eigh(Proj32)
    idx5 = np.where(ev > 0.5)[0]
    assert len(idx5) == 5 and np.max(np.abs(ev[np.where(ev <= 0.5)[0]])) < 1e-10
    B32 = ec[:, idx5]  # 10 x 5

    # Build S_5 irrep dicts mapped by tuple(pi5)
    s5_irreps = {}
    for name, d in (("(5)", 1), ("(1^5)", 1), ("(4,1)", 4), ("(2,1^3)", 4),
                    ("(3,1,1)", 6), ("(3,2)", 5), ("(2,2,1)", 5)):
        s5_irreps[name] = {}
    for p in s5_perms:
        sgn = perm_sign(p)
        M4 = s5_mat_41(p)
        M6 = s5_mat_311(M4)
        M5 = B32.T @ sym2_mat(M4) @ B32
        s5_irreps["(5)"][p] = np.array([[1.0]])
        s5_irreps["(1^5)"][p] = np.array([[sgn]])
        s5_irreps["(4,1)"][p] = M4
        s5_irreps["(2,1^3)"][p] = sgn * M4
        s5_irreps["(3,1,1)"][p] = M6
        s5_irreps["(3,2)"][p] = M5
        s5_irreps["(2,2,1)"][p] = sgn * M5

    # Build all 14 irreps of S_2 x S_5 indexed by gid in 0..239
    irreps = []
    for s2_sgn, s2_lbl in ((1.0, "+"), (-1.0, "-")):
        for name in ("(5)", "(1^5)", "(4,1)", "(2,1^3)", "(3,1,1)", "(3,2)", "(2,2,1)"):
            mats = []
            for gid in range(nG):
                pi5 = tuple(int(g_col[gid, i]) - 1 for i in range(1, 6))
                sw_fac = s2_sgn if g_sw[gid] else 1.0
                mats.append(sw_fac * s5_irreps[name][pi5])
            mats_arr = np.stack(mats, axis=0)  # (240, d, d)
            irreps.append((f"{s2_lbl}_{name}", mats_arr.shape[1], mats_arr))

    # Mandatory self-tests: sum d^2 == 240, orthogonality, homomorphism, Schur orthogonality
    assert sum(d * d for _, d, _ in irreps) == 240
    # Build group multiplication table via (sw, col_map)
    g_key = {(int(g_sw[i]), tuple(int(x) for x in g_col[i])): i for i in range(nG)}
    rng = np.random.default_rng(0)
    for name, d, M in irreps:
        # Orthogonality
        err_o = max(float(np.max(np.abs(M[g].T @ M[g] - np.eye(d)))) for g in range(0, 240, 7))
        assert err_o < 1e-12, (name, err_o)
        # Homomorphism on 40 random pairs
        for _ in range(40):
            a, b = int(rng.integers(240)), int(rng.integers(240))
            sw_c = int(g_sw[a]) ^ int(g_sw[b])
            col_c = tuple(int(g_col[a, g_col[b, x]]) for x in range(6))
            c = g_key[(sw_c, col_c)]
            err_h = float(np.max(np.abs(M[c] - M[a] @ M[b])))
            assert err_h < 1e-12, (name, err_h)
    # Schur character orthogonality
    chis = [np.trace(M, axis1=1, axis2=2) for _, _, M in irreps]
    for i in range(14):
        for j in range(i, 14):
            ip = float(np.dot(chis[i], chis[j]) / 240.0)
            exp = 1.0 if i == j else 0.0
            assert abs(ip - exp) < 1e-12, (i, j, ip)
    return irreps


def build_wedderburn_bases(D, g_perm, irreps):
    """Build exact orthonormal partner bases U_rho^{(0..d_rho-1)} (each D x k_rho) for all 14 irreps.
    Exploits exact G-orbit block-diagonalization of E_{00} (blocks <= 240 -> ~0.2s total!)."""
    nG = g_perm.shape[0]
    # Partition flags 0..D-1 into G-orbits
    seen = np.zeros(D, dtype=bool)
    orbits = []
    for i in range(D):
        if seen[i]:
            continue
        orb = sorted(set(int(x) for x in g_perm[:, i]))
        for x in orb:
            seen[x] = True
        orbits.append(np.array(orb, dtype=np.int32))
    # Map each global flag index to local index within its orbit
    loc_pos = np.empty(D, dtype=np.int32)
    for orb in orbits:
        loc_pos[orb] = np.arange(len(orb), dtype=np.int32)

    blocks = []
    tot_dim = 0
    for name, d, M in irreps:
        inv_s = d / float(nG)
        nz_g = [g for g in range(nG) if abs(M[g, 0, 0]) >= 1e-15]
        # Block-diagonal eigh on each G-orbit
        u_cols = []
        for orb in orbits:
            m_sz = len(orb)
            E_loc = np.zeros((m_sz, m_sz), dtype=np.float64)
            loc_arange = np.arange(m_sz, dtype=np.int32)
            for g in nz_g:
                c = M[g, 0, 0]
                gp_loc = loc_pos[g_perm[g, orb]]
                E_loc[gp_loc, loc_arange] += c
            E_loc *= inv_s
            E_loc = 0.5 * (E_loc + E_loc.T)
            ev, ec = np.linalg.eigh(E_loc)
            idx = np.where(ev > 0.5)[0]
            other = ev[np.where(ev <= 0.5)[0]]
            assert len(other) == 0 or float(np.max(np.abs(other))) < 1e-9, (name, np.max(np.abs(other)))
            if len(idx) > 0:
                assert float(np.max(np.abs(ev[idx] - 1.0))) < 1e-9, (name, ev[idx])
                U_blk = np.zeros((D, len(idx)), dtype=np.float64)
                U_blk[orb, :] = ec[:, idx]
                u_cols.append(U_blk)
        if not u_cols:
            continue
        U0 = np.hstack(u_cols)  # D x k
        k = U0.shape[1]
        partners = []
        for t in range(d):
            Ut = np.zeros((D, k), dtype=np.float64)
            for g in range(nG):
                c = M[g, t, 0]
                if abs(c) < 1e-15:
                    continue
                Ut[g_perm[g], :] += c * U0
            Ut *= inv_s
            err_on = float(np.max(np.abs(Ut.T @ Ut - np.eye(k))))
            assert err_on < 1e-9, (name, t, err_on)
            partners.append(Ut)
        blocks.append({"name": name, "d": d, "k": k, "partners": partners})
        tot_dim += d * k
    assert tot_dim == D, f"Wedderburn dim sum {tot_dim} != {D}"
    return blocks


def eval_mraw(D, tr, x_vec):
    """Build exact D x D symmetric matrix M_raw(x) = sum_{(oi,f1,f2,m)} x[oi]*m * E_{f1,f2}."""
    w = x_vec[tr["oi"]] * tr["m"].astype(np.float64)
    idx = tr["f1"].astype(np.int64) * D + tr["f2"].astype(np.int64)
    M = np.bincount(idx, weights=w, minlength=D * D).reshape((D, D))
    return 0.5 * (M + M.T)


def eval_k2_blocks(D, blocks, tr, x_vec, max_cuts_per_block=4, tol=-1e-5):
    M_raw = eval_mraw(D, tr, x_vec)
    min_eigs = {}
    cuts = []
    # Pre-extract arrays for vectorized cut evaluation
    tr_oi = tr["oi"]
    tr_f1 = tr["f1"]
    tr_f2 = tr["f2"]
    tr_m = tr["m"].astype(np.float64)
    n_orbs = len(x_vec)

    for blk in blocks:
        d = blk["d"]
        partners = blk["partners"]
        k = blk["k"]
        B = np.zeros((k, k), dtype=np.float64)
        for Ut in partners:
            B += Ut.T @ (M_raw @ Ut)
        B *= (1.0 / d)
        B = 0.5 * (B + B.T)
        ev, ec = np.linalg.eigh(B)
        min_eigs[blk["name"]] = float(ev[0])
        neg = np.where(ev < tol)[0]
        for idx in neg[:max_cuts_per_block]:
            v = ec[:, idx]
            # Exact cut vector a_6[oi] = (1/d) sum_t w_t^T M_raw(e_oi) w_t
            pair_w = np.zeros(len(tr_oi), dtype=np.float64)
            for Ut in partners:
                wt = Ut @ v
                pair_w += wt[tr_f1] * wt[tr_f2]
            pair_w *= (tr_m / d)
            a6 = np.bincount(tr_oi, weights=pair_w, minlength=n_orbs)
            viol = float(a6 @ x_vec)
            assert abs(viol - float(ev[idx])) < 1e-9, (blk["name"], viol, ev[idx])
            cuts.append((float(ev[idx]), blk["name"], a6))
    return min_eigs, cuts


def build_flag5_ops(k5_keys):
    all_orbits = w3.enumerate_rgs_orbits(6)
    bf_orbits = [o for o in all_orbits if not w3.has_rainbow_subgraph(o, w3.BOWTIE_EDGES)]
    bf_to_idx = {o: i for i, o in enumerate(bf_orbits)}
    def unpack_k5(key):
        out = [0] * 10
        x = int(key)
        for i in range(9, -1, -1):
            out[i] = x & 7; x >>= 3
        return tuple(out)
    k5_bf_idx = [bf_to_idx[unpack_k5(k)] for k in k5_keys]
    ops = {}
    for bname in ("v1", "bi", "rain"):
        bd = w3.build_v1_tables(bf_orbits) if bname == "v1" else w3.build_v3_tables(bf_orbits, bname)
        pm, osz, L, s5_dicts = bd
        pm_arr = np.array(pm, dtype=np.int32)
        osz_arr = np.array(osz, dtype=np.float64)
        n_o = len(osz)
        rows, cols, vals = [], [], []
        for k, bfi in enumerate(k5_bf_idx):
            for o, cnt in s5_dicts[bfi].items():
                rows.append(o); cols.append(k); vals.append(cnt / osz_arr[o])
        S5 = sp.csc_matrix((vals, (rows, cols)), shape=(n_o, len(k5_bf_idx)))
        ops[bname] = {"pair_mat": pm_arr, "pair_flat": pm_arr.ravel(), "n_o": n_o, "S5": S5}
    w33_k5 = np.array([1.0 if w3.is_wcut_33(bf_orbits[i]) else 0.0 for i in k5_bf_idx])
    k4_k5 = np.array([1.0 if w3.has_rainbow_subgraph(bf_orbits[i], w3.K4_EDGES) else 0.0 for i in k5_bf_idx])
    return bf_orbits, k5_bf_idx, ops, w33_k5, k4_k5


def eval_flag5_blocks(ops, p5, max_cuts_per_block=4, tol=-1e-5):
    min_eigs = {}
    cuts = []
    for bn, op in ops.items():
        y = op["S5"] @ p5
        M = y[op["pair_mat"]]
        ev, ec = np.linalg.eigh(M)
        min_eigs[bn] = float(ev[0])
        neg = np.where(ev < tol)[0]
        for idx in neg[:max_cuts_per_block]:
            v = ec[:, idx]
            q = np.bincount(op["pair_flat"], weights=np.outer(v, v).ravel(), minlength=op["n_o"])
            a5 = op["S5"].T @ q
            assert abs(float(a5 @ p5) - float(ev[idx])) < 1e-10
            cuts.append((float(ev[idx]), bn, a5))
    return min_eigs, cuts


def main():
    lines = []
    def log(s):
        print(s, flush=True)
        lines.append(s)
    t_all = time.time()
    log("=== Stage 19: K_2-Rooted TRUE Flag6-PSD (S_2 x S_5 Wedderburn) + Ghost Anatomy ===")

    # 1. Load W_6 self-test data and build S_2 x S_5 irreps + verify EVERYTHING!
    t0 = time.time()
    _, nc_w, _, _, _, p6_w, _ = load_flag6_bin(os.path.join(DATA_DIR, "w6_flag6_bal.bin"))
    D_w, nG_w, n_w, nnz_w, hk_w, g_sw, g_col, g_perm_w, tr_w = load_k2_bin(os.path.join(DATA_DIR, "w6_k2_flag6.bin"))
    assert n_w == nc_w == 34 and nG_w == 240
    irreps = build_s2_s5_irreps(g_sw, g_col)
    log(f"  [Self-Test S_2xS_5] All 14 irreps passed orthogonality, homomorphism & Schur! ({time.time()-t0:.2f}s)")

    # Quick W_6 full-Reynolds vs Wedderburn block-diagonalization check!
    # Wait: D_w=3996 eigh takes ~5s, so build Wedderburn for W_6 too? Let's verify exact Schur identity
    # on W_6 using a random test vector + checking ALL 14 blocks of W_6 are PSD >= -1e-12!
    t1 = time.time()
    blocks_w = build_wedderburn_bases(D_w, g_perm_w, irreps)
    log(f"  [Self-Test W_6 Wedderburn] D={D_w}, blocks={[(b['name'], b['d'], b['k']) for b in blocks_w]} ({time.time()-t1:.2f}s)")
    # Verify Reynolds average == Wedderburn formula on W_6!
    Mraw_w = eval_mraw(D_w, tr_w, p6_w)
    Mrey_w = np.zeros((D_w, D_w), dtype=np.float64)
    for g in range(240):
        gp = g_perm_w[g]
        Mrey_w[np.ix_(gp, gp)] += Mraw_w
    Mrey_w /= 240.0
    max_schur_err = 0.0
    min_w_blk = 1.0
    for blk in blocks_w:
        U0 = blk["partners"][0]
        B_direct = U0.T @ (Mrey_w @ U0)
        B_fast = np.zeros((blk["k"], blk["k"]))
        for Ut in blk["partners"]:
            B_fast += Ut.T @ (Mraw_w @ Ut)
        B_fast /= blk["d"]
        max_schur_err = max(max_schur_err, float(np.max(np.abs(B_direct - B_fast))))
        ev = float(np.linalg.eigvalsh(0.5 * (B_fast + B_fast.T))[0])
        min_w_blk = min(min_w_blk, ev)
    log(f"  [Self-Test W_6 Schur+PSD] max_Schur_err={max_schur_err:.2e}, min_eig_W6={min_w_blk:.2e}")
    assert max_schur_err < 1e-11 and min_w_blk >= -1e-11
    # Verify cut identity on W_6
    _, _ = eval_k2_blocks(D_w, blocks_w, tr_w, p6_w, max_cuts_per_block=0, tol=-1.0)
    # Test one explicit random v on block 0
    b0 = blocks_w[0]
    vt = np.random.default_rng(7).standard_normal(b0["k"])
    pair_w = sum((Ut @ vt)[tr_w["f1"]] * (Ut @ vt)[tr_w["f2"]] for Ut in b0["partners"]) * (tr_w["m"] / b0["d"])
    a_t = np.bincount(tr_w["oi"], weights=pair_w, minlength=n_w)
    B0_t = sum(Ut.T @ (Mraw_w @ Ut) for Ut in b0["partners"]) / b0["d"]
    cut_err = abs(float(a_t @ p6_w) - float(vt @ B0_t @ vt))
    log(f"  [Self-Test W_6 Cut-Identity] err={cut_err:.2e}")
    assert cut_err < 1e-11
    del blocks_w, Mraw_w, Mrey_w

    # 2. Load M=0 TRUE Flag6 + Proj5 + K_2-Flag6!
    t2 = time.time()
    nr6, n6, nnz6, hm6, hk6, _, A_bal6 = load_flag6_bin(os.path.join(DATA_DIR, "m0_flag6_bal.bin"))
    n5, n6_p, nnz_p, k5_keys, P65 = load_proj5_bin(os.path.join(DATA_DIR, "m0_flag6_proj5.bin"))
    D, nG, n_k2, nnz_k2, hk_k2, g_sw2, g_col2, g_perm, tr = load_k2_bin(os.path.join(DATA_DIR, "m0_k2_flag6.bin"))
    assert n6 == n6_p == n_k2 == 207352 and int(hm6.sum()) == 0
    assert np.array_equal(hk6, hk_k2), "hk mismatch between bal and k2_flag6!"
    assert np.array_equal(g_sw, g_sw2) and np.array_equal(g_col, g_col2)
    log(f"  [Loaded M=0 K2-Flag6] D={D}, n6={n6:,}, nnz_k2={nnz_k2:,}, hk aligned ({time.time()-t2:.2f}s)")

    t3 = time.time()
    blocks = build_wedderburn_bases(D, g_perm, irreps)
    blk_info = [(b["name"], b["d"], b["k"]) for b in blocks]
    log(f"  [Built M=0 Wedderburn] {len(blocks)} blocks, max_k={max(b['k'] for b in blocks)}: {blk_info} ({time.time()-t3:.2f}s)")

    bf_orbits, k5_bf_idx, ops5, w33_k5, k4_k5 = build_flag5_ops(k5_keys)
    A_bal6_csr = A_bal6.tocsr()
    P65_csr = P65.tocsr()
    P65_T = P65.T.tocsr()
    ones_row = sp.csr_matrix(np.ones((1, n6), dtype=np.float64))
    A_eq = sp.vstack([A_bal6_csr, ones_row], format="csr")
    A_eq_ip, A_eq_ix, A_eq_dt = A_eq.indptr.astype(np.int32), A_eq.indices.astype(np.int32), A_eq.data
    rhs_eq = np.zeros(nr6 + 1, dtype=np.float64); rhs_eq[nr6] = 1.0
    lb0 = np.zeros(n6, dtype=np.float64); ub1 = np.ones(n6, dtype=np.float64)

    def solve_lp(cut_rows, time_limit=180.0):
        hh = highspy.Highs()
        hh.setOptionValue("output_flag", False)
        hh.setOptionValue("threads", 1)
        hh.setOptionValue("parallel", "off")
        hh.setOptionValue("solver", "pdlp")
        hh.setOptionValue("presolve", "on")
        hh.setOptionValue("time_limit", float(time_limit))
        hh.addVars(n6, lb0, ub1)
        hh.addRows(nr6 + 1, rhs_eq, rhs_eq, A_eq.nnz, A_eq_ip, A_eq_ix, A_eq_dt)
        if cut_rows:
            C = sp.vstack(cut_rows, format="csr")
            hh.addRows(C.shape[0], np.zeros(C.shape[0]), np.full(C.shape[0], 1e30),
                       C.nnz, C.indptr.astype(np.int32), C.indices.astype(np.int32), C.data)
        ts = time.time()
        hh.run()
        dt = time.time() - ts
        st = str(hh.getModelStatus())
        if "Optimal" in st:
            xv = np.maximum(np.array(hh.getSolution().col_value, dtype=np.float64), 0.0)
            xv /= xv.sum()
            eq_r = float(np.max(np.abs(A_bal6_csr @ xv)))
            cmin = float(np.min(sp.vstack(cut_rows, format="csr") @ xv)) if cut_rows else 0.0
            return st, xv, eq_r, cmin, dt
        return st, None, None, None, dt

    # 3. Combined TRUE Flag6 + Flag5-PSD + K_2-Flag6-PSD Cutting-Plane Attack!
    # Round 1 (0 cuts) ALSO gives x_0 for immediate K_2-Flag6-PSD spectrum check & ghost anatomy!
    log("\n--- Combined TRUE Flag6 + Flag5-PSD + K_2-Flag6-PSD Attack (M = 0) ---")
    cut_rows = []
    summary = {
        "selftest_w6": {"max_schur_err": max_schur_err, "min_eig_w6": min_w_blk, "cut_err": cut_err},
        "m0_k2_blocks": blk_info,
        "rounds": [],
        "outcome": "MAX_ROUNDS",
    }

    for rnd in range(1, 13):
        st, x, eq_r, cmin, dt = solve_lp(cut_rows, time_limit=200.0)
        if x is None:
            log(f"  [R{rnd:02d}] n_cuts={len(cut_rows):3d} -> {st} ({dt:.1f}s)!!")
            summary["rounds"].append({"round": rnd, "n_cuts": len(cut_rows), "status": st, "elapsed": round(dt, 2)})
            if "Infeasible" in st:
                summary["outcome"] = "INFEASIBLE"
                # Save cuts for rigorous certification!
                np.savez(os.path.join(SCRATCH_DIR, "stage19_infeas_cuts.npz"),
                         cuts=sp.vstack(cut_rows, format="csr").toarray() if len(cut_rows) <= 10 else np.array([]))
                sp.save_npz(os.path.join(SCRATCH_DIR, "stage19_infeas_cuts_csr.npz"), sp.vstack(cut_rows, format="csr"))
            else:
                summary["outcome"] = st
            break

        p5 = P65_csr @ x
        k4_5 = float(k4_k5 @ p5)
        w33_d = float(w33_k5 @ p5)
        k4_6 = float(hk6 @ x)
        e5, cuts5 = eval_flag5_blocks(ops5, p5, max_cuts_per_block=4, tol=-1e-5)
        e6, cuts6 = eval_k2_blocks(D, blocks, tr, x, max_cuts_per_block=3, tol=-1e-5)
        min5 = min(e5.values())
        min6 = min(e6.values())
        worst6_name = min(e6, key=e6.get)
        worst5_name = min(e5, key=e5.get)

        # Print top 10 K_5 orbits on Round 1 and last/best round
        if rnd == 1:
            top_idx = np.argsort(-p5)[:10]
            log(f"  [Anatomy R01 x_0] K4_5={k4_5:.5f}, W33={w33_d:.5f}, K4_6={k4_6:.5f}, supp5={int((p5>1e-6).sum())}/655, supp6={int((x>1e-9).sum())}/{n6}")
            top_list = []
            for ti in top_idx:
                orb = bf_orbits[k5_bf_idx[ti]]
                top_list.append({"p": round(float(p5[ti]), 5), "w33": int(w33_k5[ti]), "k4": int(k4_k5[ti]), "orb": list(orb)})
            log("  [R01 K2-Flag6 min_eig per irrep]: " + ", ".join(f"{k}:{v:.2e}" for k, v in sorted(e6.items(), key=lambda kv: kv[1])[:6]))
            summary["r01_top_k5"] = top_list

        # Pick top 6 most-violated cuts from Flag5 + top 10 from K_2-Flag6
        cuts5.sort(key=lambda t: t[0])
        cuts6.sort(key=lambda t: t[0])
        added = 0
        for ev, bn, a5 in cuts5[:6]:
            cut_rows.append(sp.csr_matrix((P65_T @ a5).reshape(1, -1)))
            added += 1
        for ev, bn, a6 in cuts6[:10]:
            cut_rows.append(sp.csr_matrix(a6.reshape(1, -1)))
            added += 1

        log(f"  [R{rnd:02d}] c={len(cut_rows)-added:3d} ({dt:5.1f}s) eq={eq_r:.1e} cm={cmin:.1e} | "
            f"K4_5={k4_5:.4f} W33={w33_d:.4f} K4_6={k4_6:.4f} | "
            f"min5={min5:.2e}({worst5_name}) min6={min6:.2e}({worst6_name}) | +{added} cuts")
        summary["rounds"].append({
            "round": rnd, "n_cuts": len(cut_rows) - added, "elapsed": round(dt, 2),
            "eq_res": eq_r, "cut_min": cmin, "K4_5": round(k4_5, 6), "W33": round(w33_d, 6),
            "K4_6": round(k4_6, 6), "min5": min5, "worst5": worst5_name, "min6": min6, "worst6": worst6_name,
            "e5": {k: round(v, 7) for k, v in e5.items()},
            "e6": {k: round(v, 7) for k, v in e6.items()},
            "added": added,
        })
        if min5 >= -1e-5 and min6 >= -1e-5:
            summary["outcome"] = "CONVERGED_FEASIBLE"
            top_idx = np.argsort(-p5)[:12]
            summary["final_top_k5"] = [
                {"p": round(float(p5[ti]), 5), "w33": int(w33_k5[ti]), "k4": int(k4_k5[ti]), "orb": list(bf_orbits[k5_bf_idx[ti]])}
                for ti in top_idx
            ]
            np.savez(os.path.join(SCRATCH_DIR, "stage19_converged.npz"), x=x, p5=p5)
            break
        # Save intermediate checkpoint
        with open(os.path.join(SCRATCH_DIR, "stage19_k2_flag6_psd_summary.json"), "w", encoding="utf-8") as f:
            json.dump(summary, f, indent=2)
        with open(os.path.join(SCRATCH_DIR, "stage19_k2_flag6_psd.log"), "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")

    with open(os.path.join(SCRATCH_DIR, "stage19_k2_flag6_psd_summary.json"), "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    with open(os.path.join(SCRATCH_DIR, "stage19_k2_flag6_psd.log"), "w", encoding="utf-8") as f:
        f.write("\n".join(lines) + "\n")
    log(f"\nALL DONE ({time.time()-t_all:.1f}s). Outcome={summary['outcome']}")


if __name__ == "__main__":
    main()
