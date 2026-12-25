#!/usr/bin/env python3
r"""
Track 1: Bowtie (m = 6) Wedderburn-Reduced CVXPY + CLARABEL Flag5+PSD Solver.

Strictly inside scratch/, OMP_NUM_THREADS=1.
Read-only import of flag5_core.py from erdos-811\research.

Tests:
  1A: Feasibility of Bowtie-free & M == 0 (655 orbits)
  1B: Full 1,057-orbit extremal profile (min/max M, max non-W33, min/max R, min/max K4)
      + inspect top-weight non-W33 orbits if max non-W33 > 1e-5
  1C: Sub-regime checks: (Bowtie-free & M==0 & K4-free), (W33 & M==0),
      (Bowtie-free & K4-free: min M, max non-W33)
  1D: Finite-n Flag5+PSD at n in {13, 25, 37, 61, 121}
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import sys
import json
import time
import itertools
import collections
import numpy as np
import scipy.sparse as sp
from scipy.linalg import qr
import cvxpy as cp

REPO_RESEARCH = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
sys.path.insert(0, REPO_RESEARCH)
import flag5_core as fc


def is_wcut_33(col5) -> float:
    for mask in range(16):
        side = [0] + [(mask >> (i - 1)) & 1 for i in range(1, 5)]
        c_in, c_cross = set(), set()
        for idx, (u, v) in enumerate(fc.EDGES5):
            c = col5[idx]
            if side[u] == side[v]:
                c_in.add(c)
            else:
                c_cross.add(c)
        if len(c_in) <= 3 and len(c_cross) <= 3 and c_in.isdisjoint(c_cross):
            return 1.0
    return 0.0


def wedderburn_reduce_block(pair_mat, orbit_sizes, block_name, seed=20261225):
    """
    Self-verifying numerical Wedderburn block-diagonalization of the real symmetric
    commutant algebra spanned by {E_o : o = 0..n_orbits-1}, where
      (E_o)_{ij} = 1 / orbit_sizes[o]  if pair_mat[i, j] == o else 0.

    Returns dict with:
      - blocks: list of dicts {'k': k_lam, 'd': d_lam, 'U_rep': (dim, k_lam), 'B': (k_lam, k_lam, n_orbits)}
      - Also precomputed linear map matrices for CVXPY: for each block, flattened upper/full vec map
    """
    dim = pair_mat.shape[0]
    n_orbits = len(orbit_sizes)
    rng = np.random.default_rng(seed)

    # Precompute E_o via flat index lookups
    def make_mat(weights):
        vals = weights / orbit_sizes
        return vals[pair_mat]

    g1 = rng.standard_normal(n_orbits)
    g2 = rng.standard_normal(n_orbits)
    g3 = rng.standard_normal(n_orbits)
    R1 = make_mat(g1)
    R2 = make_mat(g2)
    R3 = make_mat(g3)

    evals, evecs = np.linalg.eigh(R1)
    # Cluster eigenvalues within 1e-8
    clusters = []
    cur = [0]
    for i in range(1, dim):
        if abs(evals[i] - evals[cur[-1]]) < 1e-8 * max(1.0, abs(evals[cur[-1]])):
            cur.append(i)
        else:
            clusters.append(cur)
            cur = [i]
    clusters.append(cur)

    # Build basis U_i for each eigenspace cluster
    U_cl = [evecs[:, cl] for cl in clusters]
    n_cl = len(clusters)
    # Connectivity graph via ||U_i^T R2 U_j||_F > 1e-6
    adj = [[] for _ in range(n_cl)]
    R2_U = [R2 @ U_cl[j] for j in range(n_cl)]
    for i in range(n_cl):
        UiT = U_cl[i].T
        for j in range(i + 1, n_cl):
            norm = np.linalg.norm(UiT @ R2_U[j], ord="fro")
            if norm > 1e-6:
                adj[i].append(j)
                adj[j].append(i)

    # Connected components = isotypic components
    visited = [False] * n_cl
    iso_comps = []
    for i in range(n_cl):
        if visited[i]:
            continue
        comp = []
        q = collections.deque([i])
        visited[i] = True
        while q:
            u = q.popleft()
            comp.append(u)
            for v in adj[u]:
                if not visited[v]:
                    visited[v] = True
                    q.append(v)
        iso_comps.append(comp)

    # Within each isotypic component, pick unit vector in first cluster & propagate via BFS
    blocks = []
    for comp in iso_comps:
        dims_in = [U_cl[c].shape[1] for c in comp]
        d_lam = dims_in[0]
        if not all(dd == d_lam for dd in dims_in):
            raise RuntimeError(f"[{block_name}] Inconsistent cluster multiplicities in isotypic comp: {dims_in}")
        k_lam = len(comp)
        # Map cluster id -> rep vector
        reps = {}
        c0 = comp[0]
        reps[c0] = U_cl[c0][:, 0].copy()
        reps[c0] /= np.linalg.norm(reps[c0])
        q = collections.deque([c0])
        while q:
            a = q.popleft()
            ua = reps[a]
            for b in adj[a]:
                if b in reps:
                    continue
                proj = U_cl[b] @ (U_cl[b].T @ (R2 @ ua))
                nrm = np.linalg.norm(proj)
                if nrm < 1e-6:
                    proj = U_cl[b] @ (U_cl[b].T @ (R3 @ ua))
                    nrm = np.linalg.norm(proj)
                if nrm < 1e-6:
                    raise RuntimeError(f"[{block_name}] BFS propagation failed between clusters {a} and {b}")
                reps[b] = proj / nrm
                q.append(b)
        U_rep = np.column_stack([reps[c] for c in comp])  # (dim, k_lam)
        # Check orthonormality
        orth_err = np.max(np.abs(U_rep.T @ U_rep - np.eye(k_lam)))
        if orth_err > 1e-10:
            raise RuntimeError(f"[{block_name}] U_rep not orthonormal: {orth_err:.2e}")

        # Build reduced basis B_mat of shape (k_lam * k_lam, n_orbits)
        # M_red = reshape(B_mat @ w, (k_lam, k_lam))
        B_cols = np.zeros((k_lam * k_lam, n_orbits), dtype=np.float64)
        for o in range(n_orbits):
            rows, cols = np.where(pair_mat == o)
            inv_s = 1.0 / orbit_sizes[o]
            # sum_{(r,c) in o} U_rep[r, :]^T U_rep[c, :] * inv_s
            Bo = (U_rep[rows].T @ U_rep[cols]) * inv_s
            # Symmetrize numerically
            Bo = 0.5 * (Bo + Bo.T)
            B_cols[:, o] = Bo.ravel()

        blocks.append({
            "k": k_lam,
            "d": d_lam,
            "U_rep": U_rep,
            "B_cols": B_cols,
            "B_sparse": sp.csc_matrix(B_cols),
        })

    # Mandatory self-check on independent Gaussian matrix R_test
    total_dim = sum(b["k"] * b["d"] for b in blocks)
    if total_dim != dim:
        raise RuntimeError(f"[{block_name}] Dimension mismatch: {total_dim} != {dim}")

    g_test = rng.standard_normal(n_orbits)
    R_test = make_mat(g_test)
    ev_full = np.linalg.eigvalsh(R_test)
    ev_red = []
    for b in blocks:
        M_b = (b["B_cols"] @ g_test).reshape((b["k"], b["k"]))
        M_b = 0.5 * (M_b + M_b.T)
        ev_b = np.linalg.eigvalsh(M_b)
        for _ in range(b["d"]):
            ev_red.extend(ev_b.tolist())
    ev_red = np.sort(np.array(ev_red))
    max_err = float(np.max(np.abs(ev_full - ev_red)))
    rel_err = max_err / max(1.0, float(np.max(np.abs(ev_full))))

    # Also verify a random PSD check for R_test2: trace(M_b) consistency
    summary = [(b["k"], b["d"]) for b in sorted(blocks, key=lambda x: (-x["k"], -x["d"]))]
    print(f"  Wedderburn [{block_name:4s}]: dim={dim:3d}, n_orbits={n_orbits:3d}, n_blocks={len(blocks):2d}, "
          f"blocks(k,d)={summary}, eig_err={max_err:.2e} (rel={rel_err:.2e})")
    if rel_err > 1e-9:
        raise RuntimeError(f"[{block_name}] Wedderburn eigenvalue check FAILED: rel_err={rel_err:.2e}")

    # Verify symmetry of each B_o and check linear independence? Not needed, just store
    return {
        "dim": dim,
        "n_orbits": n_orbits,
        "blocks": blocks,
        "max_eig_err": max_err,
        "rel_eig_err": rel_err,
    }


def get_block_mats(model, bname):
    if bname == "v1":
        return model.v1_pair_mat, model.v1_pair_orbit_sizes, model.S5_v1, model.D4_v1, model.D3_v1
    blk = model.v3_blocks[bname]
    return blk["pair_mat"], blk["orbit_sizes"], blk["S5"], blk["D4"], None


def build_and_solve(
    A_eq,
    b_eq,
    allowed_idx,
    red_data,
    s_eff_by_block,
    objective_vec=None,
    sense="min",
    verbose_solver=False,
    solver_opts=None,
):
    """
    Solve CVXPY + CLARABEL problem:
      p >= 0 (len = len(allowed_idx)), A_eq @ p == b_eq,
      for each bname, each Wedderburn block b: M_b(p) >> 0
      where w = S_eff[bname][allowed_idx].T @ p
      and vec(M_b) = B_sparse @ w.
    """
    n_var = len(allowed_idx)
    p = cp.Variable(n_var, nonneg=True)
    cons = [A_eq @ p == b_eq]
    psd_cons = []
    psd_meta = []

    for bname, rinfo in red_data.items():
        S_sub = s_eff_by_block[bname][allowed_idx, :]  # (n_var, n_orbits)
        for bi, blk in enumerate(rinfo["blocks"]):
            k = blk["k"]
            # Pre-multiply B_sparse @ S_sub.T -> (k*k, n_var) dense/sparse map directly from p!
            # Avoids intermediate variable and makes CLARABEL super clean.
            Map_mat = blk["B_cols"] @ S_sub.T  # (k*k, n_var)
            # Drop numerical zeros to keep sparse
            Map_sp = sp.csc_matrix(np.where(np.abs(Map_mat) > 1e-14, Map_mat, 0.0))
            if k == 1:
                # Scalar nonnegativity constraint! Much faster than 1x1 PSD
                c = (Map_sp @ p) >= 0
                cons.append(c)
                psd_cons.append(c)
                psd_meta.append((bname, bi, 1))
            else:
                M_expr = cp.reshape(Map_sp @ p, (k, k), order="C")
                M_sym = 0.5 * (M_expr + M_expr.T)
                c = M_sym >> 0
                cons.append(c)
                psd_cons.append(c)
                psd_meta.append((bname, bi, k))

    if objective_vec is None:
        obj = cp.Minimize(0)
    elif sense == "min":
        obj = cp.Minimize(objective_vec[allowed_idx] @ p)
    else:
        obj = cp.Maximize(objective_vec[allowed_idx] @ p)

    prob = cp.Problem(obj, cons)
    opts = dict(
        tol_gap_abs=1e-9,
        tol_gap_rel=1e-9,
        tol_feas=1e-9,
        max_iter=200,
    )
    if solver_opts:
        opts.update(solver_opts)
    t0 = time.time()
    try:
        prob.solve(solver=cp.CLARABEL, verbose=verbose_solver, **opts)
    except Exception as e:
        return {"status": f"ERROR:{type(e).__name__}:{e}", "time": time.time() - t0, "value": None, "p": None}
    dt = time.time() - t0
    return {
        "status": prob.status,
        "value": prob.value,
        "p": p.value.copy() if p.value is not None else None,
        "time": dt,
        "dual_eq": cons[0].dual_value.copy() if cons[0].dual_value is not None else None,
        "psd_duals": [c.dual_value.copy() if c.dual_value is not None else None for c in psd_cons],
        "psd_meta": psd_meta,
    }


def make_indep_eq(A_raw, allowed_idx):
    A_sub = A_raw[:, allowed_idx].astype(np.float64)
    nz_rows = np.where(np.any(np.abs(A_sub) > 1e-12, axis=1))[0]
    if len(nz_rows) == 0:
        A_eq = np.ones((1, len(allowed_idx)), dtype=np.float64)
        b_eq = np.array([1.0], dtype=np.float64)
        return A_eq, b_eq, np.array([], dtype=np.int64)
    _, Rmat, piv = qr(A_sub[nz_rows].T, pivoting=True, mode="economic")
    diag = np.abs(np.diag(Rmat))
    rank = int(np.sum(diag > 1e-9 * (diag[0] if len(diag) else 1.0)))
    indep_rows = nz_rows[piv[:rank]]
    A_eq = np.vstack([A_sub[indep_rows], np.ones((1, len(allowed_idx)), dtype=np.float64)])
    b_eq = np.zeros(rank + 1, dtype=np.float64)
    b_eq[-1] = 1.0
    return A_eq, b_eq, indep_rows


def check_full_min_eig(model, p_full, s_eff_by_block):
    out = {}
    for bname, S_eff in s_eff_by_block.items():
        pair_mat, orbit_sizes, _, _, _ = get_block_mats(model, bname)
        w = p_full @ S_eff
        M = (w / orbit_sizes)[pair_mat]
        M = 0.5 * (M + M.T)
        out[bname] = float(np.linalg.eigvalsh(M)[0])
    return out


def describe_orbit(col5):
    tris5 = list(itertools.combinations(range(5), 3))
    m_c = r_c = 0
    for a, b, c in tris5:
        c1 = col5[fc.EDGE5_IDX[(a, b)]]
        c2 = col5[fc.EDGE5_IDX[(b, c)]]
        c3 = col5[fc.EDGE5_IDX[(a, c)]]
        if c1 == c2 == c3:
            m_c += 1
        elif c1 != c2 and c2 != c3 and c1 != c3:
            r_c += 1
    k4 = fc.has_rainbow_subgraph(col5, fc.TARGET_GRAPHS["K4"])
    c_hist = collections.Counter(col5)
    n_cols = len(c_hist)
    return f"cols={n_cols} hist={sorted(c_hist.values(), reverse=True)} M={m_c}/10 R={r_c}/10 K4={int(k4)} e={col5}"


def main():
    t_start = time.time()
    print("=== Bowtie (m=6) Wedderburn-Reduced CLARABEL Flag5+PSD Solver ===")
    all_orbits = fc.enumerate_k5_orbits(6)
    bt_edges = fc.TARGET_GRAPHS["Bowtie"]
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, bt_edges)]
    model = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = model.A_bal.astype(np.float64)
    B_bal = model.B_bal.astype(np.float64)
    N_T = model.num_types
    print(f"Loaded Flag5Model: {N_T}/{len(all_orbits)} Bowtie-free orbits, {model.num_bal} bal rows ({time.time()-t_start:.2f}s)")

    tris5 = list(itertools.combinations(range(5), 3))
    M_vec = np.zeros(N_T)
    R_vec = np.zeros(N_T)
    W33_vec = np.zeros(N_T)
    K4_vec = np.zeros(N_T)
    for ti, col5 in enumerate(bf_orbits):
        m_cnt = r_cnt = 0
        for a, b, c in tris5:
            c1 = col5[fc.EDGE5_IDX[(a, b)]]
            c2 = col5[fc.EDGE5_IDX[(b, c)]]
            c3 = col5[fc.EDGE5_IDX[(a, c)]]
            if c1 == c2 == c3:
                m_cnt += 1
            elif c1 != c2 and c2 != c3 and c1 != c3:
                r_cnt += 1
        M_vec[ti] = m_cnt / 10.0
        R_vec[ti] = r_cnt / 10.0
        W33_vec[ti] = is_wcut_33(col5)
        K4_vec[ti] = 1.0 if fc.has_rainbow_subgraph(col5, fc.TARGET_GRAPHS["K4"]) else 0.0

    # Wedderburn reduction for all 4 blocks
    print("\n--- [0] Wedderburn Block-Diagonalization ---")
    red_data = {}
    s5_by_block = {}
    for bname in ("v1", "mono", "bi", "rain"):
        pair_mat, orbit_sizes, S5, D4, D3 = get_block_mats(model, bname)
        red_data[bname] = wedderburn_reduce_block(pair_mat, orbit_sizes, bname)
        s5_by_block[bname] = S5.astype(np.float64)

    all_idx = np.arange(N_T, dtype=np.int64)
    w_idx = np.where(W33_vec == 1.0)[0]
    nw_idx = np.where(W33_vec == 0.0)[0]
    m0_idx = np.where(M_vec == 0.0)[0]
    nok4_idx = np.where(K4_vec == 0.0)[0]
    m0_nok4_idx = np.where((M_vec == 0.0) & (K4_vec == 0.0))[0]
    w_m0_idx = np.where((W33_vec == 1.0) & (M_vec == 0.0))[0]

    results = {}

    # 1A: Headline target — Bowtie-free & M == 0
    print("\n--- [1A] HEADLINE: Bowtie-free & M == 0 (limit SDP) ---")
    A_eq, b_eq, _ = make_indep_eq(A_bal, m0_idx)
    print(f"  n_var={len(m0_idx)}, A_eq={A_eq.shape}")
    r1a = build_and_solve(A_eq, b_eq, m0_idx, red_data, s5_by_block, objective_vec=None)
    print(f"  status={r1a['status']}  time={r1a['time']:.2f}s")
    results["1A_M0"] = r1a["status"]
    if r1a["p"] is not None and "optimal" in r1a["status"]:
        p_full = np.zeros(N_T)
        p_full[m0_idx] = r1a["p"]
        evs = check_full_min_eig(model, p_full, s5_by_block)
        bal_err = float(np.max(np.abs(A_bal @ p_full)))
        print(f"  FEASIBLE! M={M_vec@p_full:.6f}, R={R_vec@p_full:.6f}, nonW33={(1-W33_vec)@p_full:.6f}, "
              f"K4={K4_vec@p_full:.6f}, bal_err={bal_err:.2e}, min_eigs={evs}")
        top = np.argsort(-p_full)[:15]
        print("  Top-15 orbits in M==0 feasible point:")
        for ti in top:
            if p_full[ti] < 1e-5:
                break
            print(f"    p={p_full[ti]:.5f} W33={int(W33_vec[ti])} | {describe_orbit(bf_orbits[ti])}")

    # 1B: Full 1,057-orbit extremal profile
    print("\n--- [1B] Full 1,057-orbit Extremal Profile (limit SDP) ---")
    A_eq_all, b_eq_all, _ = make_indep_eq(A_bal, all_idx)
    print(f"  n_var={len(all_idx)}, A_eq={A_eq_all.shape}")
    print(f"  Reference W_cut(3,3): M={1/36:.6f}, R={5/9:.6f}, nonW33=0.000000")
    for label, vec, sense in [
        ("min M", M_vec, "min"),
        ("max M", M_vec, "max"),
        ("max non-W33", 1.0 - W33_vec, "max"),
        ("min R", R_vec, "min"),
        ("max R", R_vec, "max"),
        ("min K4", K4_vec, "min"),
        ("max K4", K4_vec, "max"),
    ]:
        rr = build_and_solve(A_eq_all, b_eq_all, all_idx, red_data, s5_by_block, objective_vec=vec, sense=sense)
        extra = ""
        if rr["p"] is not None and "optimal" in rr["status"]:
            p_full = rr["p"]
            evs = check_full_min_eig(model, p_full, s5_by_block)
            worst_ev = min(evs.values())
            extra = (f" | M={M_vec@p_full:.6f} R={R_vec@p_full:.6f} "
                     f"nonW33={(1-W33_vec)@p_full:.6f} K4={K4_vec@p_full:.6f} worst_ev={worst_ev:+.2e}")
        print(f"  {label:14s}: {rr['status']:18s} val={str(round(rr['value'], 7)) if rr['value'] is not None else 'None':12s} "
              f"({rr['time']:.2f}s){extra}")
        results[f"1B_{label}"] = {"status": rr["status"], "value": float(rr["value"]) if rr["value"] is not None else None}
        if label == "max non-W33" and rr["p"] is not None and "optimal" in rr["status"] and rr["value"] > 1e-5:
            p_full = rr["p"]
            nw_top = sorted([(p_full[i], i) for i in nw_idx], reverse=True)[:12]
            print("  Top-12 non-W33 orbits at max non-W33:")
            for wt, ti in nw_top:
                if wt < 1e-5:
                    break
                print(f"    p={wt:.5f} | {describe_orbit(bf_orbits[ti])}")

    # 1C: Sub-regime checks
    print("\n--- [1C] Sub-regime Checks (limit SDP) ---")
    for label, idxs, vec, sense in [
        ("Bowtie-free & M==0 & K4-free", m0_nok4_idx, None, "min"),
        ("W33 & M==0", w_m0_idx, None, "min"),
        ("Bowtie-free & K4-free: min M", nok4_idx, M_vec, "min"),
        ("Bowtie-free & K4-free: max non-W33", nok4_idx, 1.0 - W33_vec, "max"),
        ("Pure non-W33", nw_idx, None, "min"),
    ]:
        Ae, be, _ = make_indep_eq(A_bal, idxs)
        rr = build_and_solve(Ae, be, idxs, red_data, s5_by_block, objective_vec=vec, sense=sense)
        extra = ""
        if rr["p"] is not None and "optimal" in rr["status"]:
            pf = np.zeros(N_T)
            pf[idxs] = rr["p"]
            extra = f" | M={M_vec@pf:.6f} R={R_vec@pf:.6f} nonW33={(1-W33_vec)@pf:.6f} K4={K4_vec@pf:.6f}"
        vstr = f"{rr['value']:.7f}" if rr["value"] is not None else "None"
        print(f"  {label:36s}: {rr['status']:18s} val={vstr:11s} ({rr['time']:.2f}s){extra}")
        results[f"1C_{label}"] = {"status": rr["status"], "value": float(rr["value"]) if rr["value"] is not None else None}

    # 1D: Finite-n Flag5+PSD
    print("\n--- [1D] Finite-n Flag5+PSD (n in 13, 25, 37, 61, 121) ---")
    for n_test in (13, 25, 37, 61, 121):
        An = (n_test - 4.0) * A_bal - B_bal
        binom_n3_2 = (n_test - 3) * (n_test - 4) / 2.0
        s_eff_n = {}
        for bname in ("v1", "mono", "bi", "rain"):
            _, _, S5, D4, D3 = get_block_mats(model, bname)
            Se = S5.astype(np.float64) + D4.astype(np.float64) / (n_test - 4.0)
            if D3 is not None:
                Se = Se + D3.astype(np.float64) / binom_n3_2
            s_eff_n[bname] = Se

        Ae_all, be_all, _ = make_indep_eq(An, all_idx)
        r_m = build_and_solve(Ae_all, be_all, all_idx, red_data, s_eff_n, objective_vec=M_vec, sense="min")
        r_nw = build_and_solve(Ae_all, be_all, all_idx, red_data, s_eff_n, objective_vec=1.0 - W33_vec, sense="max")
        Ae_m0, be_m0, _ = make_indep_eq(An, m0_idx)
        r_m0 = build_and_solve(Ae_m0, be_m0, m0_idx, red_data, s_eff_n, objective_vec=None)

        vm = f"{r_m['value']:.6f}" if r_m["value"] is not None else "None"
        vnw = f"{r_nw['value']:.6f}" if r_nw["value"] is not None else "None"
        print(f"  n={n_test:3d}: min_M={vm} ({r_m['status']}, {r_m['time']:.1f}s) | "
              f"max_nonW33={vnw} ({r_nw['status']}, {r_nw['time']:.1f}s) | "
              f"M==0: {r_m0['status']} ({r_m0['time']:.1f}s)")
        results[f"1D_n{n_test}"] = {
            "min_M": {"status": r_m["status"], "value": float(r_m["value"]) if r_m["value"] is not None else None},
            "max_nonW33": {"status": r_nw["status"], "value": float(r_nw["value"]) if r_nw["value"] is not None else None},
            "M0_feas": r_m0["status"],
        }

    out_path = os.path.join(os.path.dirname(__file__), "bowtie_clarabel_summary.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2)
    print(f"\nSaved summary -> {out_path} (total elapsed: {time.time()-t_start:.2f}s)")


if __name__ == "__main__":
    main()
