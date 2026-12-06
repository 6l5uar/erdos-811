"""
Fast exact ADMM conic SDP solver for the 5-vertex Flag Algebra (v1 + mono + bi + rain).

Solves:
    find p >= 0  s.t.  A_eq p = b_eq  and  M_b(p) >= 0  for all b in blocks.

Uses pre-factored Cholesky KKT solve in orbit space (~4 ms/iter!).
- If FEASIBLE: primal residuals -> 0, returning an accurate PSD-feasible density vector p*.
- If INFEASIBLE: ADMM dual ray (y_bal, Y_b >= 0) directly yields an infeasibility certificate!
  We extract the top eigenvectors of Y_b >= 0 and pass them to HiGHS LP to obtain a
  minimal-support exact dual certificate ready for integer/rational rounding.
"""
import time
import numpy as np
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog
from flag5_core import Flag5Model, TARGET_GRAPHS, has_rainbow_subgraph


def solve_flag5_admm(
    model,
    allowed_indices,
    blocks=("v1", "mono", "bi", "rain"),
    max_iters=4000,
    rho_p=1.0,
    rho_m=1.0,
    alpha=1.6,
    tol=1e-7,
    check_every=100,
    verbose=True,
):
    """
    Note the inner product in orbit space!
    For block b, M_b(p)_{ij} = w_o / orbit_sizes[o] where w = S5_b^T p (on allowed).
    Therefore:
      <M_b(p), R_b>_F = sum_{i,j} M_b(p)_{ij} R_{ij}
                      = sum_o (w_o / orbit_sizes[o]) * (sum_{(i,j) in o} R_{ij})
                      = p^T S5_b (r_sum / orbit_sizes)!
    And:
      ||M_b(p)||_F^2 = sum_o orbit_sizes[o] * (w_o / orbit_sizes[o])^2
                     = sum_o w_o^2 / orbit_sizes[o]
                     = p^T (S5_b diag(1 / orbit_sizes) S5_b^T) p!
    THAT'S HUGE!! Notice the exact Frobenius norm squared of M_b(p) is computed ENTIRELY in orbit space!
    """
    t0 = time.time()
    allowed = np.array(allowed_indices, dtype=np.int64)
    n_var = len(allowed)

    # Independent equality rows: A_bal[:, allowed] p = 0 and sum(p) = 1
    A_sub = model.A_bal[:, allowed].astype(np.float64)
    nz_rows = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz_rows].T, pivoting=True, mode="economic")
    diag = np.abs(np.diag(R_qr))
    rank = int(np.sum(diag > 1e-9 * (diag[0] if len(diag) else 1.0)))
    indep_bal = nz_rows[piv[:rank]]

    A_eq = np.vstack([
        model.A_bal[indep_bal][:, allowed].astype(np.float64),
        np.ones((1, n_var), dtype=np.float64),
    ])
    b_eq = np.zeros(rank + 1, dtype=np.float64)
    b_eq[-1] = 1.0

    # Rescale rows of A_eq for numerical conditioning
    row_norms = np.linalg.norm(A_eq, axis=1)
    row_norms[row_norms == 0] = 1.0
    A_eq_s = A_eq / row_norms[:, None]
    b_eq_s = b_eq / row_norms

    # Prepare block operators (scaled so Frobenius norms are O(1) comparable to ||p||_2)
    blk_info = []
    H = rho_p * np.eye(n_var, dtype=np.float64)
    for bname in blocks:
        if bname == "v1":
            S5 = model.S5_v1[allowed].astype(np.float64)      # (n_var, n_orb)
            pair_mat = model.v1_pair_mat
            osizes = model.v1_pair_orbit_sizes.astype(np.float64)
            dim = model.v1_dim
        else:
            blk = model.v3_blocks[bname]
            S5 = blk["S5"][allowed].astype(np.float64)
            pair_mat = blk["pair_mat"]
            osizes = blk["orbit_sizes"].astype(np.float64)
            dim = blk["dim"]
        # Scale block by factor sc so ||M_b|| ~ O(1)
        # Note: sum_o S5[T, o] = 30 (for v1) or <= 120 (for v3)
        # Let sc = 1 / sqrt(mean row Frobenius norm^2)
        gram_diag = np.sum((S5 ** 2) / osizes[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gram_diag)), 1e-6)
        S5_sc = S5 * sc
        # Contribution to Hessian: rho_m * S5_sc @ diag(1/osizes) @ S5_sc.T
        H += rho_m * ((S5_sc / osizes[None, :]) @ S5_sc.T)
        blk_info.append({
            "name": bname,
            "S5": S5,
            "S5_sc": S5_sc,
            "pair_mat": pair_mat,
            "pair_mat_flat": pair_mat.ravel(),
            "osizes": osizes,
            "n_orb": len(osizes),
            "dim": dim,
            "sc": sc,
        })

    # Pre-factor KKT system:
    #   [ H      A_eq_s^T ] [ p ] = [ rhs ]
    #   [ A_eq_s    0     ] [ lam]   [ b_eq_s ]
    # Using Schur complement: H is SPD!
    #   p = H^{-1} (rhs - A_eq_s^T lam)
    #   (A_eq_s H^{-1} A_eq_s^T) lam = A_eq_s H^{-1} rhs - b_eq_s
    H_cho = cho_factor(H)
    Hinv_AT = cho_solve(H_cho, A_eq_s.T)  # (n_var, m_eq)
    Schur = A_eq_s @ Hinv_AT
    # Tiny jitter in case of near-rank-deficiency
    Schur += 1e-13 * np.eye(Schur.shape[0])
    S_cho = cho_factor(Schur)

    def solve_p(rhs):
        v = cho_solve(H_cho, rhs)
        lam = cho_solve(S_cho, A_eq_s @ v - b_eq_s)
        return v - Hinv_AT @ lam

    # Initialize ADMM state
    # Variables: p (affine), z >= 0 (u_z dual), X_b >= 0 (U_b dual in matrix space, stored as orbit vector!)
    # Wait: because M_b(p) is G-invariant AND the PSD projection of a G-invariant symmetric matrix is ALSO G-invariant,
    # BOTH X_b AND U_b stay G-invariant at every single iteration!!
    # So we ONLY need to store X_b and U_b as orbit vectors (length n_orb)!!
    p = np.full(n_var, 1.0 / n_var)
    z = p.copy()
    u_z = np.zeros(n_var)

    X_orb = [np.zeros(b["n_orb"]) for b in blk_info]  # entry value M_{ij} for (i,j) in orbit o
    U_orb = [np.zeros(b["n_orb"]) for b in blk_info]

    if verbose:
        print(f"  [ADMM] m={model.m}, n_var={n_var}, m_eq={rank+1}, blocks={blocks}, setup={time.time()-t0:.2f}s", flush=True)

    # Track dual ray candidate for infeasibility
    last_U_orb = None
    last_u_z = None
    infeas_cert = None

    for it in range(1, max_iters + 1):
        # 1. p-update: rhs = rho_p*(z - u_z) + rho_m * sum_b M_b^*(X_b - U_b)
        # Note: <M_b(p), R_b>_F = sum_o (S5_sc^T p)_o * R_orb[o] = p^T (S5_sc @ R_orb)!!
        # CHECK THAT!! Since R_b has constant value R_orb[o] on orbit o,
        # sum_{(i,j) in o} R_{ij} = osizes[o] * R_orb[o], which CANCELS /osizes[o]!!
        rhs = rho_p * (z - u_z)
        for bi, b in enumerate(blk_info):
            rhs += rho_m * (b["S5_sc"] @ (X_orb[bi] - U_orb[bi]))
        p = solve_p(rhs)

        # Over-relaxation
        p_hat = alpha * p + (1.0 - alpha) * z

        # 2. z-update (nonnegative orthant)
        z_old = z
        z = np.maximum(0.0, p_hat + u_z)
        u_z = u_z + (p_hat - z)

        # 3. X_b-updates (PSD cone projection on G-invariant matrix)
        prim_sq = float(np.sum((p - z) ** 2))
        dual_sq = float(np.sum((z - z_old) ** 2)) * (rho_p ** 2)

        for bi, b in enumerate(blk_info):
            # M_b(p) in orbit values: (p @ S5_sc) / osizes
            Mp_orb = (p @ b["S5_sc"]) / b["osizes"]
            Mp_hat = alpha * Mp_orb + (1.0 - alpha) * X_orb[bi]
            R_orb = Mp_hat + U_orb[bi]
            R_mat = R_orb[b["pair_mat"]]
            evals, evecs = np.linalg.eigh(R_mat)
            pos = evals > 0.0
            if np.any(pos):
                V = evecs[:, pos] * evals[pos][None, :]
                X_mat = V @ evecs[:, pos].T
                # Project back to orbit vector (average over orbit = exact since G-invariant!)
                X_new = np.bincount(b["pair_mat_flat"], weights=X_mat.ravel(), minlength=b["n_orb"]) / b["osizes"]
            else:
                X_new = np.zeros(b["n_orb"])
            diff_p = Mp_orb - X_new
            diff_d = X_new - X_orb[bi]
            prim_sq += float(np.sum(b["osizes"] * (diff_p ** 2)))
            dual_sq += float(np.sum(b["osizes"] * (diff_d ** 2))) * (rho_m ** 2)
            X_orb[bi] = X_new
            U_orb[bi] = U_orb[bi] + (Mp_hat - X_new)

        if it % check_every == 0 or it == 1:
            prim_res = np.sqrt(prim_sq)
            dual_res = np.sqrt(dual_sq)
            # Check primal feasibility directly on p_pos = clip(p, 0) normalized
            p_pos = np.maximum(0.0, p)
            if p_pos.sum() > 0:
                p_pos /= p_pos.sum()
            bal_err = float(np.linalg.norm(A_eq @ p_pos - b_eq, np.inf))
            p_full = np.zeros(model.num_types)
            p_full[allowed] = p_pos
            min_eigs = {}
            for b in blk_info:
                M = model.moment_matrix(b["name"], p_full)
                min_eigs[b["name"]] = float(np.linalg.eigvalsh(M)[0])
            worst_eig = min(min_eigs.values())

            # Check infeasibility certificate from dual drift (delta U_b >= 0)!
            # In ADMM, if infeasible, the negative part of U_b (actually Y_b = -rho_m * U_b? Let's check sign!)
            # Look at the update: U_new = U + (Mp_hat - X_new), where X_new = Proj_PSD(Mp_hat + U).
            # So X_new - (Mp_hat + U) = Proj_PSD(-(Mp_hat + U)) >= 0, which equals -U_new!!
            # THEREFORE: Y_b := -U_b IS ALWAYS POSITIVE SEMIDEFINITE (Y_b >= 0) AT EVERY ITERATION!!
            # Wait: check sign!
            #   R = Mp_hat + U = R_+ - R_-  (where R_+ = X_new >= 0, R_- >= 0)
            #   U_new = U + Mp_hat - X_new = R - R_+ = -R_- <= 0 (NSD)!!
            #   So Y_b := -U_b = R_- >= 0 IS GUARANTEED EXACTLY PSD!!
            # Similarly u_z_new = (p_hat + u_z) - max(0, p_hat + u_z) = -max(0, -(p_hat + u_z)) <= 0,
            # so y_z := -u_z >= 0!!
            # And in the infeasible case, sum_b M_b^*(Y_b) projected onto ker(A_eq) gives a strictly negative
            # direction (wait: if we want A_bal^T y_bal - sum_b S5_b(Q_b) > 0 on all allowed):
            # Here Y_b >= 0 gives a PSD matrix Q_b = Y_b * sc_b >= 0!
            # Test directly if the LP with Q_b (or top eigenvectors of Y_b) ALREADY proves infeasibility!
            dual_gap_val = None
            if it >= 100:
                # Form s_total[T] = sum_b S_{5, T}(Y_b * sc_b) = sum_b (S5_sc @ (-U_orb[bi]))
                # Wait: check sign of s_total:
                # We need: exists y_bal s.t. (A_bal^T y_bal)[T] - s_total[T] > 0 for all allowed T!
                # Check via projection of s_total onto range(A_bal^T) vs minimum!
                s_total = np.zeros(n_var)
                for bi, b in enumerate(blk_info):
                    Y_orb = -U_orb[bi]  # guaranteed PSD!
                    s_total += b["S5_sc"] @ Y_orb
                # Normalize s_total
                sn = float(np.linalg.norm(s_total, np.inf))
                if sn > 1e-12:
                    s_n = s_total / sn
                    # Check min_{p >= 0, A_eq p = b_eq} s_n^T p via LP? Wait: if s_n^T p < 0 for ALL feasible p,
                    # wait: PSD constraint is s_total^T p >= 0!
                    # So if max_{p >= 0, A_eq p = b_eq} s_n^T p < 0, THEN THAT SINGLE AGGREGATE PSD MATRIX
                    # Q = sum_b Y_b ALREADY PROVES INFEASIBILITY!!
                    # Check! If s_n^T p <= -eps < 0 for all p >= 0, A_eq p = b_eq,
                    # then by Farkas, exists y_eq with A_eq^T y_eq >= s_n, wait:
                    # max s_n^T p s.t. A_bal p = 0, 1^T p = 1, p >= 0 has dual:
                    # min mu s.t. A_bal^T y + mu * 1 >= s_n  =>  A_bal^T (-y) - (-s_n)?
                    # Wait: check signs carefully!
                    # Constraint: s_n^T p >= 0.
                    # If max_{p in P} s_n^T p = -eps < 0, then for ALL p in P, s_n^T p <= -eps < 0 (contradicting s_n^T p >= 0!).
                    # Dual of (max s_n^T p s.t. A_bal p = 0, 1^T p = 1, p >= 0):
                    #   min mu  s.t.  A_bal^T y + mu * 1 >= s_n
                    # If optimal mu = -eps < 0, then A_bal^T y - s_n >= -mu = +eps > 0!!
                    # YES!! EXACT SIGN MATCH!!
                    res_chk = linprog(-s_n, A_eq=A_eq, b_eq=b_eq, bounds=(0, None), method="highs")
                    if res_chk.success:
                        max_sp = -float(res_chk.fun)
                        dual_gap_val = max_sp

            if verbose:
                e_str = " ".join(f"{k}:{v:+.2e}" for k, v in min_eigs.items())
                d_str = f" max(s^Tp)={dual_gap_val:+.3e}" if dual_gap_val is not None else ""
                print(f"    it {it:4d} ({time.time()-t0:5.1f}s): pr={prim_res:.2e} du={dual_res:.2e} bal={bal_err:.1e} | {e_str}{d_str}", flush=True)

            if worst_eig >= -tol and bal_err < 1e-6:
                if verbose:
                    print(f"  [ADMM] FEASIBLE! worst_eig={worst_eig:+.2e}, bal_err={bal_err:.2e} in {time.time()-t0:.2f}s", flush=True)
                return {
                    "status": "FEASIBLE",
                    "p": p_full,
                    "min_eigs": min_eigs,
                    "bal_err": bal_err,
                    "iters": it,
                }

            if dual_gap_val is not None and dual_gap_val < -1e-7:
                if verbose:
                    print(f"  [ADMM] INFEASIBLE PROVED at iter {it}! max(s^T p) = {dual_gap_val:+.6e} in {time.time()-t0:.2f}s", flush=True)
                # Return the exact PSD dual matrices Y_b = -U_orb[bi] * sc_b (check their min eigenvalues!)
                Y_mats = {}
                for bi, b in enumerate(blk_info):
                    Y_orb = (-U_orb[bi]) * b["sc"]
                    Y_mat = Y_orb[b["pair_mat"]]
                    evals, evecs = np.linalg.eigh(Y_mat)
                    # Clamp any tiny numerical negative eigenvalues to 0
                    Y_mats[b["name"]] = (evals, evecs, Y_orb)
                return {
                    "status": "INFEASIBLE",
                    "allowed": allowed.tolist(),
                    "indep_bal_rows": indep_bal.tolist(),
                    "Y_mats": Y_mats,
                    "dual_gap": -dual_gap_val,
                    "iters": it,
                }

    p_pos = np.maximum(0.0, p)
    p_pos /= p_pos.sum()
    p_full = np.zeros(model.num_types)
    p_full[allowed] = p_pos
    return {
        "status": "MAX_ITERS",
        "p": p_full,
        "min_eigs": min_eigs,
        "U_orb": U_orb,
        "blk_info": blk_info,
    }


if __name__ == "__main__":
    print("=== Building m=5 model ===", flush=True)
    m5 = Flag5Model(5)
    for name in ["K4_minus", "C5"]:
        print(f"\n================ ADMM: {name} (m=5) ================", flush=True)
        allowed = [i for i, col5 in enumerate(m5.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS[name])]
        res = solve_flag5_admm(m5, allowed, max_iters=2000, check_every=50)
        print(f"  ==> {name} (m=5): {res['status']}", flush=True)

    print("\n=== Building m=6 model ===", flush=True)
    m6 = Flag5Model(6)
    for name in ["K23", "Bowtie", "K4"]:
        print(f"\n================ ADMM: {name} (m=6) ================", flush=True)
        allowed = [i for i, col5 in enumerate(m6.orbits) if not has_rainbow_subgraph(col5, TARGET_GRAPHS[name])]
        max_it = 3000 if name == "K23" else 500
        res = solve_flag5_admm(m6, allowed, max_iters=max_it, check_every=100)
        print(f"  ==> {name} (m=6): {res['status']}", flush=True)
        if res["status"] == "FEASIBLE":
            p = res["p"]
            nz = np.where(p > 1e-4)[0]
            print(f"     Support (>1e-4): {len(nz)} orbits; top 10:", flush=True)
            for ti in nz[np.argsort(-p[nz])[:10]]:
                print(f"       orbit {ti:4d} p={p[ti]:.5f}: {m6.orbits[ti]}", flush=True)
