#!/usr/bin/env python3
"""
Builder for Wave 3b Lean 4 `rain`-only exact integer certificates:
  research/v2_5/certs/cert_bowtie_wave3_rain_lean.json

Generates two 4-cut exact integer `rain`-only certificates in the EXACT
scaling used by `lean/Erdos811/BowtieStability.lean`:
  - `balA120 = 6 * balA20Fast = 36 * A_bal_raw`
  - `balB120 = 6 * balB20Fast = 36 * B_bal_raw`
  - `rainEvalPack6 = (s5_int, d4_int)` (where `m6.vector_to_exact_cut` = `s5_int/36, d4_int/36`)

Certificates:
  1. `Bowtie_W33_ge_3_20` (all 1,057 Bowtie-free orbits, 4 positive `rain` cuts, t0 = 1, n_at_t0 = 7):
       gap6 = 6 * A_bal_raw - s5_tot + s_obj * (17 if W33 else -3)
       e4_6 = 6 * B_bal_raw + d4_tot
       3 * gap6 - max(0, e4_6) >= 0   on EVERY Bowtie-free orbit!
     (Implies 3 * |U5 n| <= 20 * |W33(c)| for ALL t >= 1, zero exceptions!)

  2. `W33_and_M0_infeas` (258 W33 & M=0 Bowtie-free orbits, 4 positive `rain` cuts, explicit t0):
       gap6 = 6 * A_bal_raw - s5_tot > 0
       x0 * gap6 - e4_6 > 0           on EVERY W33 & M=0 orbit (x0 = 6*t0 + 1 - 4)!

Single-threaded (OMP_NUM_THREADS=1).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"
import sys
import json
import math
import time
import itertools
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
V25_DIR = os.path.abspath(os.path.join(HERE, ".."))
REPO_RESEARCH = os.path.abspath(os.path.join(V25_DIR, ".."))
sys.path.insert(0, REPO_RESEARCH)
sys.path.insert(0, os.path.join(V25_DIR, "diagnostics"))
import flag5_core as fc
import probe_bowtie_clarabel_profile as pb

OUT_PATH = os.path.join(V25_DIR, "certs", "cert_bowtie_wave3_rain_lean.json")


def has_mono_tri(col5) -> bool:
    for a, b, c in itertools.combinations(range(5), 3):
        if col5[fc.EDGE5_IDX[(a, b)]] == col5[fc.EDGE5_IDX[(b, c)]] == col5[fc.EDGE5_IDX[(a, c)]]:
            return True
    return False


def quantize_vec(v, q_scale):
    vn = v / np.max(np.abs(v))
    vi = [int(round(float(x) * q_scale)) for x in vn]
    g = 0
    for x in vi:
        g = math.gcd(g, abs(x))
    if g == 0:
        return None
    if g > 1:
        vi = [x // g for x in vi]
    for x in vi:
        if x != 0:
            if x < 0:
                vi = [-z for z in vi]
            break
    return vi


def extract_rain_dual_vs(m6, red_rain, S5_rain_f, A_bal, allowed_idx, obj_vec=None):
    n_var = len(allowed_idx)
    A_eq, b_eq, _ = pb.make_indep_eq(A_bal, allowed_idx)
    p = cp.Variable(n_var, nonneg=True)
    cons = [A_eq @ p == b_eq]
    psd_cons = []
    S_sub = S5_rain_f[allowed_idx, :]
    if obj_vec is None:
        eps = cp.Variable()
        for blk in red_rain["blocks"]:
            k = blk["k"]
            Map_mat = blk["B_cols"] @ S_sub.T
            Map_sp = sp.csc_matrix(np.where(np.abs(Map_mat) > 1e-14, Map_mat, 0.0))
            if k == 1:
                c = (Map_sp @ p) >= eps
            else:
                M_expr = cp.reshape(Map_sp @ p, (k, k), order="C")
                c = (0.5 * (M_expr + M_expr.T) - eps * np.eye(k)) >> 0
            cons.append(c)
            psd_cons.append((c, blk))
        prob = cp.Problem(cp.Maximize(eps), cons)
    else:
        for blk in red_rain["blocks"]:
            k = blk["k"]
            Map_mat = blk["B_cols"] @ S_sub.T
            Map_sp = sp.csc_matrix(np.where(np.abs(Map_mat) > 1e-14, Map_mat, 0.0))
            if k == 1:
                c = (Map_sp @ p) >= 0
            else:
                M_expr = cp.reshape(Map_sp @ p, (k, k), order="C")
                c = 0.5 * (M_expr + M_expr.T) >> 0
            cons.append(c)
            psd_cons.append((c, blk))
        prob = cp.Problem(cp.Minimize(obj_vec[allowed_idx] @ p), cons)
    prob.solve(solver=cp.CLARABEL, tol_gap_abs=1e-10, tol_gap_rel=1e-10, tol_feas=1e-10, max_iter=300)
    raw = []
    for c, blk in psd_cons:
        dv = c.dual_value
        if dv is None:
            continue
        k = blk["k"]
        U = blk["U_rep"]
        if k == 1:
            val = float(np.squeeze(dv))
            if val > 1e-7:
                raw.append((val, U[:, 0]))
        else:
            ev, evec = np.linalg.eigh(0.5 * (dv + dv.T))
            for lam, u_k in zip(ev, evec.T):
                if lam > 1e-7:
                    vf = U @ u_k
                    vf = vf / np.max(np.abs(vf))
                    raw.append((float(lam), vf))
    raw.sort(key=lambda x: -x[0])
    return prob.status, prob.value, raw


def build_cert_w33_3_20(m6, bf_orbits, W33_vec, A_bal, B_bal, red_rain, S5_rain_f):
    print("\n=== Building Cert 1: Bowtie_W33_ge_3_20 (4 rain cuts, t0 = 1) ===", flush=True)
    N_T, n_bal = m6.num_types, m6.num_bal
    idx_all = np.arange(N_T)
    st, val, raw_vs = extract_rain_dual_vs(m6, red_rain, S5_rain_f, A_bal, idx_all, obj_vec=W33_vec)
    print(f"  CLARABEL status={st}, min_W33={val:.6f}, raw_vs={len(raw_vs)}", flush=True)

    obj_int = np.array([17 if W33_vec[i] > 0.5 else -3 for i in range(N_T)], dtype=np.float64)
    # Use q=8 (exact 4-cut M=0 at 3/20 already confirmed!)
    for q_scale in [8, 6, 10, 12]:
        cands, cols, seen = [], [], set()
        for _, v in raw_vs:
            vi = quantize_vec(v, q_scale)
            if vi is None:
                continue
            vt = tuple(vi)
            if vt in seen:
                continue
            seen.add(vt)
            q_o = m6.vector_to_q_orbits("rain", np.array(vi, dtype=np.float64))
            sv = S5_rain_f @ q_o
            sc = float(np.max(np.abs(sv)))
            if sc > 1e-12:
                cands.append(vi)
                cols.append(sv / sc)
        if len(cands) < 4:
            continue

        def max_w33_lb(idxs):
            Sm = np.array([cols[k] for k in idxs])
            na = len(idxs)
            lp = linprog(
                np.concatenate([np.zeros(2 * n_bal + na), [-1.0]]),
                A_ub=np.hstack([-A_bal.T, A_bal.T, Sm.T, np.ones((N_T, 1))]),
                b_ub=W33_vec.copy(),
                bounds=[(0, None)] * (2 * n_bal + na) + [(None, None)],
                method="highs",
            )
            return (-lp.fun if lp.success else None), (lp.x[2 * n_bal:2 * n_bal + na] if lp.success else None)

        lb_all, w_full = max_w33_lb(list(range(len(cands))))
        if lb_all is None or lb_all < 0.155:
            continue
        chosen = []
        for step in range(4):
            best_k, best_lb = None, -1.0
            pool = [k for k in range(len(cands)) if k not in chosen]
            if len(pool) > 25:
                pool = sorted(pool, key=lambda k: -w_full[k])[:25]
            for k in pool:
                lb, _ = max_w33_lb(chosen + [k])
                if lb is not None and lb > best_lb:
                    best_lb = lb
                    best_k = k
            chosen.append(best_k)
        print(f"  q={q_scale}: greedy 4-cut max_W33_lb={best_lb:.6f}", flush=True)
        if best_lb < 0.151:
            continue

        exact4 = [m6.vector_to_exact_cut("rain", cands[k]) for k in chosen]
        S5_4 = np.array([[float(s5[ti]) for ti in idx_all] for s5, _, _ in exact4])
        D4_4 = np.array([[float(d4[ti]) for ti in idx_all] for _, d4, _ in exact4])
        # Minimize M_err4 (keep t0=1!) subject to:
        #   s * (obj_int / 20) + A_bal^T y - S5_4^T w >= 1,  B_bal^T y + D4_4^T w <= M_err4
        # Equivalently with s_20 = s / 20 (so in 36-scaled integer coords, S_W33 = s_20_int * 36/20 -> work in 20*A_bal!):
        #   s_int * obj_int + 20 * (A_bal^T y - S5_4^T w) >= 20
        # Use direct 36-scaled variable y' = 36*y, w' = w (since 36*A_bal - S5_int = 36*(A_bal - S5_exact))!
        # Simpler: solve LP in raw (y, w, s_raw) where s_raw multiplies obj_int directly:
        #   36 * A_bal^T y - S5_int^T w + s_raw * obj_int >= 1
        #   36 * B_bal^T y + D4_int^T w <= M_err4
        S5_int = np.array([[int((s5[ti] * 6)) for ti in idx_all] for s5, _, _ in exact4], dtype=np.float64)
        D4_int = np.array([[int((d4[ti] * 6)) for ti in idx_all] for _, d4, _ in exact4], dtype=np.float64)
        A6 = 6.0 * A_bal
        B6 = 6.0 * B_bal
        # Confirm exact integers!
        for j in range(4):
            s5_f, d4_f, _ = exact4[j]
            for ti in idx_all:
                assert (s5_f[ti] * 6).denominator == 1
                assert (d4_f[ti] * 6).denominator == 1

        # Minimize slack violation at x=3 (n=7, t=1!) directly:
        #   3 * (6*A^T y - S5_int^T w + s_raw*obj_int) - e4_pos >= 1, e4_pos >= 0, e4_pos >= 6*B^T y + D4_int^T w
        # vars: y+ (n_bal), y- (n_bal), w (4), s_raw (1), e4pos (N_T)
        c_lp = np.concatenate([np.full(2 * n_bal, 1e-3), np.full(4, 1e-2), [1e-4], np.zeros(N_T)])
        # Better: minimize |y|_1 + 10*sum(w) subject to 3*gap - e4pos >= 300 (big integer margin for clean rounding!)
        A_ub = np.vstack([
            # -3*A6^T (y+ - y-) + 3*S5_int^T w - 3*obj_int*s_raw + e4pos <= -300
            np.hstack([-3.0 * A6.T, 3.0 * A6.T, 3.0 * S5_int.T, (-3.0 * obj_int).reshape(-1, 1), np.eye(N_T)]),
            # B6^T (y+ - y-) + D4_int^T w - e4pos <= 0
            np.hstack([B6.T, -B6.T, D4_int.T, np.zeros((N_T, 1)), -np.eye(N_T)]),
        ])
        b_ub = np.concatenate([np.full(N_T, -300.0), np.zeros(N_T)])
        bounds = [(0, None)] * (2 * n_bal) + [(1.0, None)] * 4 + [(1.0, None)] + [(0, None)] * N_T
        lp = linprog(c_lp, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        if not lp.success:
            print(f"  q={q_scale}: t0=1 LP failed", flush=True)
            continue
        yo = lp.x[:n_bal] - lp.x[n_bal:2 * n_bal]
        wo = lp.x[2 * n_bal:2 * n_bal + 4]
        so = lp.x[2 * n_bal + 4]

        for D in [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096]:
            yi = [int(round(float(yo[g]) * D)) for g in range(n_bal)]
            wi = [max(1, int(round(float(wo[j]) * D))) for j in range(4)]
            si = max(1, int(round(float(so) * D)))
            g_all = math.gcd(si, math.gcd(*wi, *[abs(v) for v in yi]))
            if g_all > 1:
                yi = [v // g_all for v in yi]
                wi = [v // g_all for v in wi]
                si //= g_all
            nz_y = [(g, yi[g]) for g in range(n_bal) if yi[g] != 0]

            ok = True
            min_lhs = None
            min_gap = None
            for ti in range(N_T):
                a_raw = 0
                b_raw = 0
                for g, yv in nz_y:
                    av = int(m6.A_bal[g, ti])
                    bv = int(m6.B_bal[g, ti])
                    if av:
                        a_raw += yv * av
                    if bv:
                        b_raw += yv * bv
                s5_tot = 0
                d4_tot = 0
                for j in range(4):
                    s5_f, d4_f, _ = exact4[j]
                    s5_tot += wi[j] * int(s5_f[ti] * 6)
                    d4_tot += wi[j] * int(d4_f[ti] * 6)
                gap6 = 6 * a_raw - s5_tot + si * (17 if W33_vec[ti] > 0.5 else -3)
                e4_6 = 6 * b_raw + d4_tot
                e4pos = e4_6 if e4_6 > 0 else 0
                lhs = 3 * gap6 - e4pos
                if lhs < 0 or gap6 < 0:
                    ok = False
                    break
                if min_lhs is None or lhs < min_lhs:
                    min_lhs = lhs
                if min_gap is None or gap6 < min_gap:
                    min_gap = gap6
            if ok:
                print(
                    f"  [PASS] Cert 1 (q={q_scale}, D={D}): bal={len(nz_y)}, cuts=4, S={si}, "
                    f"t0=1 (n_at_t0=7), min_gap={min_gap}, min(3*gap-e4pos)={min_lhs}, "
                    f"ws={wi}, max|v|={max(max(abs(x) for x in cands[k]) for k in chosen)}",
                    flush=True,
                )
                return {
                    "target": "Bowtie_W33_ge_3_20",
                    "m": 6,
                    "blocks_used": ["rain"],
                    "rho_P": 3,
                    "rho_Q": 20,
                    "S_obj": int(si),
                    "t0": 1,
                    "n_at_t0": 7,
                    "x0": 3,
                    "n_bowtie_free": int(N_T),
                    "num_bal_terms": len(nz_y),
                    "num_psd_cuts": 4,
                    "min_gap36": int(min_gap),
                    "min_3gap_sub_e4pos": int(min_lhs),
                    "gammas_sparse": [(int(g), list(m6.gammas[g]), int(yv)) for g, yv in nz_y],
                    "psd_cuts": [
                        {"block": "rain", "weight": int(wi[j]), "v_int": cands[chosen[j]]}
                        for j in range(4)
                    ],
                }
    raise RuntimeError("Failed to round Cert 1 (Bowtie_W33_ge_3_20, 4 cuts, t0=1)!")


def build_cert_w33_m0(m6, bf_orbits, W33_vec, M0_mask, A_bal, B_bal, red_rain, S5_rain_f):
    print("\n=== Building Cert 2: W33_and_M0_infeas (4 rain cuts, minimal t0) ===", flush=True)
    n_bal = m6.num_bal
    w33_m0 = np.where((W33_vec == 1.0) & M0_mask)[0]
    n_al = len(w33_m0)
    st, val, raw_vs = extract_rain_dual_vs(m6, red_rain, S5_rain_f, A_bal, w33_m0, obj_vec=None)
    print(f"  CLARABEL status={st}, max_eps={val:.6f}, raw_vs={len(raw_vs)}", flush=True)

    best = None
    for q_scale in [6, 4, 8, 2]:
        cands, s5s, d4s, exacts, seen = [], [], [], [], set()
        for _, v in raw_vs:
            vi = quantize_vec(v, q_scale)
            if vi is None:
                continue
            vt = tuple(vi)
            if vt in seen:
                continue
            seen.add(vt)
            s5_f, d4_f, _ = m6.vector_to_exact_cut("rain", vi)
            cands.append(vi)
            exacts.append((s5_f, d4_f))
            s5s.append([int(s5_f[ti] * 6) for ti in w33_m0])
            d4s.append([int(d4_f[ti] * 6) for ti in w33_m0])
        if len(cands) < 4:
            continue
        S5m = np.array(s5s, dtype=np.float64)
        D4m = np.array(d4s, dtype=np.float64)
        A6 = 6.0 * A_bal[:, w33_m0]
        B6 = 6.0 * B_bal[:, w33_m0]
        nc = len(cands)
        # Solve full M_err4 minimization over all nc cuts to pick best 4 cuts
        c_full = np.concatenate([np.full(2 * n_bal, 1e-6), np.full(nc, 1e-5), [1.0]])
        lp_full = linprog(
            c_full,
            A_ub=np.vstack([
                np.hstack([-A6.T, A6.T, S5m.T, np.zeros((n_al, 1))]),
                np.hstack([B6.T, -B6.T, D4m.T, -np.ones((n_al, 1))]),
            ]),
            b_ub=np.concatenate([-np.ones(n_al), np.zeros(n_al)]),
            bounds=(0, None),
            method="highs",
        )
        if not lp_full.success:
            continue
        ws_full = lp_full.x[2 * n_bal:2 * n_bal + nc]
        top4 = sorted(range(nc), key=lambda i: -ws_full[i])[:4]

        S5_4 = S5m[top4]
        D4_4 = D4m[top4]
        c4 = np.concatenate([np.full(2 * n_bal, 1e-6), np.full(4, 1e-5), [1.0]])
        lp4 = linprog(
            c4,
            A_ub=np.vstack([
                np.hstack([-A6.T, A6.T, S5_4.T, np.zeros((n_al, 1))]),
                np.hstack([B6.T, -B6.T, D4_4.T, -np.ones((n_al, 1))]),
            ]),
            b_ub=np.concatenate([-np.ones(n_al), np.zeros(n_al)]),
            bounds=[(0, None)] * (2 * n_bal) + [(1e-3, None)] * 4 + [(0, None)],
            method="highs",
        )
        if not lp4.success:
            print(f"  q={q_scale}: top-4 LP failed", flush=True)
            continue
        yo = lp4.x[:n_bal] - lp4.x[n_bal:2 * n_bal]
        wo = lp4.x[2 * n_bal:2 * n_bal + 4]

        for D in [10, 50, 200, 1000, 5000, 20000, 100000]:
            yi = [int(round(float(yo[g]) * D)) for g in range(n_bal)]
            wi = [max(1, int(round(float(wo[j]) * D))) for j in range(4)]
            g_all = math.gcd(*wi, *[abs(v) for v in yi])
            if g_all > 1:
                yi = [v // g_all for v in yi]
                wi = [v // g_all for v in wi]
            nz_y = [(g, yi[g]) for g in range(n_bal) if yi[g] != 0]

            ok = True
            n0_req = 5
            min_gap = None
            for ti in w33_m0:
                a_raw = 0
                b_raw = 0
                for g, yv in nz_y:
                    av = int(m6.A_bal[g, ti])
                    bv = int(m6.B_bal[g, ti])
                    if av:
                        a_raw += yv * av
                    if bv:
                        b_raw += yv * bv
                s5_tot = 0
                d4_tot = 0
                for j, ci in enumerate(top4):
                    s5_f, d4_f = exacts[ci]
                    s5_tot += wi[j] * int(s5_f[ti] * 6)
                    d4_tot += wi[j] * int(d4_f[ti] * 6)
                gap6 = 6 * a_raw - s5_tot
                e4_6 = 6 * b_raw + d4_tot
                if gap6 <= 0:
                    ok = False
                    break
                if min_gap is None or gap6 < min_gap:
                    min_gap = gap6
                if e4_6 >= 0:
                    x_min = (e4_6 // gap6) + 1
                    if x_min + 4 > n0_req:
                        n0_req = int(x_min + 4)
            if ok:
                t0_req = max(1, (n0_req - 1 + 5) // 6)
                n_at_t0 = 6 * t0_req + 1
                x0 = n_at_t0 - 4
                print(
                    f"  [PASS] Cert 2 (q={q_scale}, D={D}): bal={len(nz_y)}, cuts=4, "
                    f"n0={n0_req}, t0={t0_req} (n_at_t0={n_at_t0}, x0={x0}), min_gap={min_gap}, "
                    f"ws={wi}, max|v|={max(max(abs(x) for x in cands[ci]) for ci in top4)}",
                    flush=True,
                )
                cand = {
                    "target": "W33_and_M0_infeas",
                    "m": 6,
                    "blocks_used": ["rain"],
                    "n_allowed": int(n_al),
                    "n0": int(n0_req),
                    "t0": int(t0_req),
                    "n_at_t0": int(n_at_t0),
                    "x0": int(x0),
                    "num_bal_terms": len(nz_y),
                    "num_psd_cuts": 4,
                    "min_gap36": int(min_gap),
                    "gammas_sparse": [(int(g), list(m6.gammas[g]), int(yv)) for g, yv in nz_y],
                    "psd_cuts": [
                        {"block": "rain", "weight": int(wi[j]), "v_int": cands[top4[j]]}
                        for j in range(4)
                    ],
                }
                if best is None or cand["t0"] < best["t0"]:
                    best = cand
                break
    if best is None:
        raise RuntimeError("Failed to round Cert 2 (W33_and_M0_infeas, 4 cuts)!")
    return best


def main():
    t0 = time.time()
    print("=== Building Wave 3b Lean 4 rain-only Exact Integer Certificates ===", flush=True)
    all_orbits = fc.enumerate_k5_orbits(6)
    bf_orbits = [o for o in all_orbits if not fc.has_rainbow_subgraph(o, fc.TARGET_GRAPHS["Bowtie"])]
    m6 = fc.Flag5Model(6, orbits=bf_orbits)
    A_bal = m6.A_bal.astype(np.float64)
    B_bal = m6.B_bal.astype(np.float64)
    W33_vec = np.array([pb.is_wcut_33(o) for o in bf_orbits])
    M0_mask = np.array([not has_mono_tri(o) for o in bf_orbits])
    pm, osz, S5_rain, _, _ = pb.get_block_mats(m6, "rain")
    red_rain = pb.wedderburn_reduce_block(pm, osz, "rain")
    S5_rain_f = S5_rain.astype(np.float64)

    c1 = build_cert_w33_3_20(m6, bf_orbits, W33_vec, A_bal, B_bal, red_rain, S5_rain_f)
    c2 = build_cert_w33_m0(m6, bf_orbits, W33_vec, M0_mask, A_bal, B_bal, red_rain, S5_rain_f)

    bundle = {
        "schema": "erdos811.bowtie_wave3_rain_lean.v1",
        "m": 6,
        "target": "Bowtie",
        "blocks_used": ["rain"],
        "Bowtie_W33_ge_3_20": c1,
        "W33_and_M0_infeas": c2,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w", encoding="utf-8", newline="\n") as f:
        json.dump(bundle, f, indent=2)
    print(f"\nSAVED {OUT_PATH} in {time.time() - t0:.1f}s")
    print(f"  Cert 1 (W33 >= 3/20): bal={c1['num_bal_terms']}, cuts=4, t0={c1['t0']}, S={c1['S_obj']}")
    print(f"  Cert 2 (W33 & M=0):   bal={c2['num_bal_terms']}, cuts=4, t0={c2['t0']} (n_at_t0={c2['n_at_t0']})")


if __name__ == "__main__":
    main()
