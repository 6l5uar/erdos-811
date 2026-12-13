r"""
Phase 12 Builder: Zero-Float Spectral Mobius + Zero-Sum + MultiDeg PSD Certificates
for Erdos Problem #811.

Generates compact exact integer/rational rank-1 SOS certificates in
  research/v1_5/certs/ck_sos_exact_cert.json
covering 18 cycle thresholds — COMPLETELY CLOSING m >= 2k - 6 for ALL k >= 7
(combined with verify_ck_spectral_mobius_exact.py for k >= 15, where C_15(24) is
settled by Distinct-Block Spectral Mobius), PLUS k+1 for C_7(8), C_8(9) and
2k - 7 for C_9(11):
  - C_5  (m = 6)
  - C_6  (m = 9)
  - C_7  (m = 9, 8)
  - C_8  (m = 11, 10, 9)
  - C_9  (m = 13, 12, 11)
  - C_10 (m = 15, 14)
  - C_11 (m = 17, 16)
  - C_12 (m = 19, 18)
  - C_13 (m = 20)
  - C_14 (m = 22)
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import math
import time
from collections import defaultdict
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix, csc_matrix

BUILDERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(BUILDERS_DIR, ".."))
CERTS_DIR = os.path.join(V15_DIR, "certs")


def canon_trace_word(w):
    d = len(w)
    best = None
    for seq in (w, w[::-1]):
        for shift in range(d):
            rot = seq[shift:] + seq[:shift]
            mp = {}
            nxt = 0
            cand = []
            for x in rot:
                v = mp.get(x)
                if v is None:
                    v = nxt
                    mp[x] = nxt
                    nxt += 1
                cand.append(v)
            t = tuple(cand)
            if best is None or t < best:
                best = t
    return best


def canon_word_relabeled(w):
    mp = {}
    nxt = 0
    out = []
    for x in w:
        v = mp.get(x)
        if v is None:
            v = nxt
            mp[x] = nxt
            nxt += 1
        out.append(v)
    return tuple(out)


def mobius_coeff_of_pattern(p):
    cnt = defaultdict(int)
    for x in p:
        cnt[x] += 1
    if any(v < 2 for v in cnt.values()):
        return 0
    k = len(p)
    orbs = set()
    for seq in (p, p[::-1]):
        for shift in range(k):
            orbs.add(canon_word_relabeled(seq[shift:] + seq[:shift]))
    n_orb = len(orbs)
    c_prod = 1
    for s in cnt.values():
        c_prod *= ((-1) ** (s - 1)) * (s - 1)
    return n_orb * c_prod


def build_distinct_block_dp(K):
    dp = [[0] * (K // 2 + 2) for _ in range(K + 1)]
    dp[0][0] = 1
    for k in range(2, K + 1):
        for b in range(1, k // 2 + 1):
            tot = 0
            for j in range(2 * (b - 1), k - 1):
                tot += math.comb(k - 2, j) * dp[j][b - 1]
            dp[k][b] = (k - 1) * tot
    return dp


DP = build_distinct_block_dp(30)


def S_mult_bound(m, k):
    return (m - 1) * sum(math.perm(m, b) * DP[k][b] for b in range(1, k // 2 + 1))


def eliminate_singletons(pat, m, cache):
    res = cache.get(pat)
    if res is not None:
        return res
    cnt = defaultdict(int)
    for x in pat:
        cnt[x] += 1
    single_pos = None
    for pos, x in enumerate(pat):
        if cnt[x] == 1:
            single_pos = pos
            break
    if single_pos is None:
        res = {pat: 1}
        cache[pat] = res
        return res
    if len(pat) == 1:
        res = {}
        cache[pat] = res
        return res
    u = canon_word_relabeled(pat[single_pos + 1:] + pat[:single_pos])
    b_u = len(set(u))
    assert b_u < m
    out = defaultdict(int)
    for j in range(b_u):
        sub_pat = canon_trace_word(u + (j,))
        sub_map = eliminate_singletons(sub_pat, m, cache)
        for sp, sv in sub_map.items():
            out[sp] -= sv
    res = {k: v for k, v in out.items() if v != 0}
    cache[pat] = res
    return res


def make_group_from_spec(B, gspec):
    """
    Deterministic subgroup specification serializable to JSON:
      - {"type": "id"}: trivial group on {0..B-1}
      - {"type": "S_tail", "fixed": f}: permutations fixing 0..f-1, permuting f..B-1 (char=+1)
      - {"type": "S_tail_swap01", "fixed": f, "sign": +1|-1}: S_{B-f} on f..B-1 x Z_2 swapping 0<->1
      - {"type": "Z2xZ2", "s1": +1|-1, "s2": +1|-1}: Z_2(0<->1) x Z_2(2<->3) on B=4
    """
    gt = gspec["type"]
    if gt == "id":
        return [tuple(range(B))], [1]
    elif gt == "S_tail":
        f = gspec["fixed"]
        pref = tuple(range(f))
        perms = [pref + tp for tp in itertools.permutations(range(f, B))]
        return perms, [1] * len(perms)
    elif gt == "S_tail_swap01":
        f = gspec["fixed"]
        sgn = gspec["sign"]
        p_id = tuple(range(f))
        p_sw = (1, 0) + tuple(range(2, f))
        perms, chars = [], []
        for tp in itertools.permutations(range(f, B)):
            perms.append(p_id + tp); chars.append(1)
            perms.append(p_sw + tp); chars.append(sgn)
        return perms, chars
    elif gt == "Z2xZ2":
        assert B == 4
        s1, s2 = gspec["s1"], gspec["s2"]
        return [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)], [1, s1, s2, s1 * s2]
    else:
        raise ValueError(f"Unknown group spec: {gspec}")


def build_block_exact_int(m, B, reps, perms, chars, op_type, elim_cache, pat_cache=None):
    """
    Build exact integer pattern maps at eps=0 for block M_s(T):
    returns pat_to_ij: dict[pat -> dict[(i, j) -> int]].
    """
    r = len(reps)
    if pat_cache is None:
        pat_cache = {}
    def get_canon(w):
        res = pat_cache.get(w)
        if res is None:
            res = canon_trace_word(w)
            pat_cache[w] = res
        return res

    ff = [math.perm(m - b, B - b) if b <= B else 0 for b in range(B + 1)]
    revs = [w[::-1] for w in reps]
    trans = [[tuple(p[x] for x in w) for p in perms] for w in reps]
    pat_to_ij = defaultdict(dict)

    for i in range(r):
        wi_rev = revs[i]
        for j in range(i, r):
            raw_acc = defaultdict(int)
            tj = trans[j]
            for pi_idx, wj_p in enumerate(tj):
                ch = chars[pi_idx]
                if op_type == "I":
                    ww = wi_rev + wj_p
                    raw_acc[get_canon(ww)] += ch * ff[len(set(ww))]
                elif op_type == "I+Q":
                    ww0 = wi_rev + wj_p
                    raw_acc[get_canon(ww0)] += ch * ff[len(set(ww0))]
                    ww1 = wi_rev + (0,) + wj_p
                    raw_acc[get_canon(ww1)] += ch * ff[len(set(ww1))]
                elif op_type == "I-Q":
                    ww0 = wi_rev + wj_p
                    raw_acc[get_canon(ww0)] += ch * ff[len(set(ww0))]
                    ww1 = wi_rev + (0,) + wj_p
                    raw_acc[get_canon(ww1)] -= ch * ff[len(set(ww1))]
                elif op_type == "I-Q2":
                    ww0 = wi_rev + wj_p
                    raw_acc[get_canon(ww0)] += ch * ff[len(set(ww0))]
                    ww2 = wi_rev + (0, 0) + wj_p
                    raw_acc[get_canon(ww2)] -= ch * ff[len(set(ww2))]
            ns_acc = defaultdict(int)
            for p_raw, coeff in raw_acc.items():
                if coeff == 0:
                    continue
                for sp, sv in eliminate_singletons(p_raw, m, elim_cache).items():
                    ns_acc[sp] += coeff * sv
            for sp, val in ns_acc.items():
                if val != 0:
                    pat_to_ij[sp][(i, j)] = val
    return pat_to_ij


def build_block_pair_ipq_imq_exact_int(m, B, reps, perms, chars, elim_cache, pat_cache):
    """Build exact integer pattern maps simultaneously for paired I+Q and I-Q blocks."""
    r = len(reps)
    def get_canon(w):
        res = pat_cache.get(w)
        if res is None:
            res = canon_trace_word(w)
            pat_cache[w] = res
        return res

    ff = [math.perm(m - b, B - b) if b <= B else 0 for b in range(B + 1)]
    revs = [w[::-1] for w in reps]
    trans = [[tuple(p[x] for x in w) for p in perms] for w in reps]
    pm_p = defaultdict(dict)
    pm_m = defaultdict(dict)

    for i in range(r):
        wi_rev = revs[i]
        for j in range(i, r):
            raw0 = defaultdict(int)
            raw1 = defaultdict(int)
            tj = trans[j]
            for pi_idx, wj_p in enumerate(tj):
                ch = chars[pi_idx]
                ww0 = wi_rev + wj_p
                raw0[get_canon(ww0)] += ch * ff[len(set(ww0))]
                ww1 = wi_rev + (0,) + wj_p
                raw1[get_canon(ww1)] += ch * ff[len(set(ww1))]
            ns0 = defaultdict(int)
            for p_raw, coeff in raw0.items():
                if coeff == 0:
                    continue
                for sp, sv in eliminate_singletons(p_raw, m, elim_cache).items():
                    ns0[sp] += coeff * sv
            ns1 = defaultdict(int)
            for p_raw, coeff in raw1.items():
                if coeff == 0:
                    continue
                for sp, sv in eliminate_singletons(p_raw, m, elim_cache).items():
                    ns1[sp] += coeff * sv
            for sp in set(ns0.keys()) | set(ns1.keys()):
                v0 = ns0.get(sp, 0)
                v1 = ns1.get(sp, 0)
                vp = v0 + v1
                vm = v0 - v1
                if vp != 0:
                    pm_p[sp][(i, j)] = vp
                if vm != 0:
                    pm_m[sp][(i, j)] = vm
    return pm_p, pm_m


def solve_and_build_cert_pdhg(
    k, m, blocks_cfg, n_iters=900, theta=1.0, time_limit=110.0,
    rel_tol_grid=(1e-3, 1e-4, 1e-5, 0.0), v_scales=(120, 250, 500), target_tol=0.02
):
    """
    Pock-Chambolle diagonally-preconditioned PDHG SDP solver + exact zero-float
    rank-1 integer eigenvector rationalization for large MultiDeg PSD blocks.
    """
    t0 = time.time()
    elim_cache = {}
    pat_cache = {}
    block_maps = [None] * len(blocks_cfg)
    active_pats = set()

    # Detect consecutive (I+Q, I-Q) pairs with identical (B, gspec, reps) to halve build time
    i_b = 0
    while i_b < len(blocks_cfg):
        bcfg = blocks_cfg[i_b]
        if (
            i_b + 1 < len(blocks_cfg)
            and bcfg["op_type"] == "I+Q"
            and blocks_cfg[i_b + 1]["op_type"] == "I-Q"
            and bcfg["B"] == blocks_cfg[i_b + 1]["B"]
            and bcfg["gspec"] == blocks_cfg[i_b + 1]["gspec"]
            and bcfg["reps"] == blocks_cfg[i_b + 1]["reps"]
        ):
            perms, chars = make_group_from_spec(bcfg["B"], bcfg["gspec"])
            pm_p, pm_m = build_block_pair_ipq_imq_exact_int(
                m, bcfg["B"], bcfg["reps"], perms, chars, elim_cache, pat_cache
            )
            active_pats.update(pm_p.keys())
            active_pats.update(pm_m.keys())
            block_maps[i_b] = (bcfg, len(bcfg["reps"]), pm_p)
            block_maps[i_b + 1] = (blocks_cfg[i_b + 1], len(bcfg["reps"]), pm_m)
            i_b += 2
        else:
            perms, chars = make_group_from_spec(bcfg["B"], bcfg["gspec"])
            pm = build_block_exact_int(
                m, bcfg["B"], bcfg["reps"], perms, chars, bcfg["op_type"], elim_cache, pat_cache
            )
            active_pats.update(pm.keys())
            block_maps[i_b] = (bcfg, len(bcfg["reps"]), pm)
            i_b += 1

    pats = sorted(active_pats)
    pat_idx = {p: i for i, p in enumerate(pats)}
    n_p = len(pats)
    m_fall_k_int = math.perm(m, k)
    m_fall_k = float(m_fall_k_int)
    idx_00 = pat_idx.get((0, 0), -1)

    w_p = np.zeros(n_p, dtype=np.float64)
    gamma = np.zeros(n_p, dtype=np.float64)
    gamma_map = {}
    active_sm_sum = 0
    for i, p in enumerate(pats):
        if p == (0, 0):
            w_p[i] = float(m * (m - 1)) / m_fall_k
        else:
            w_p[i] = float(math.perm(m, len(set(p))) * (m - 1)) / m_fall_k
        if len(p) == k:
            mc = mobius_coeff_of_pattern(p)
            if mc != 0:
                gamma[i] = float(-mc)
                gamma_map[p] = -mc
                active_sm_sum += abs(mc) * math.perm(m, len(set(p))) * (m - 1)
    rem_ub = S_mult_bound(m, k) - active_sm_sum
    assert rem_ub >= 0
    rem_ratio = float(rem_ub) / m_fall_k
    g_hat = w_p * gamma

    M_mats = []
    row_l1 = np.zeros(n_p, dtype=np.float64)
    col_max_l1 = []
    for bcfg, r, pm in block_maps:
        rows, cols, vals = [], [], []
        for pat, d_ij in pm.items():
            pi = pat_idx[pat]
            wp = w_p[pi]
            for (i, j), val in d_ij.items():
                v = wp * float(val)
                rows.append(pi)
                cols.append(i * r + j)
                vals.append(v)
                if i != j:
                    rows.append(pi)
                    cols.append(j * r + i)
                    vals.append(v)
        M = coo_matrix((vals, (rows, cols)), shape=(n_p, r * r)).tocsr()
        M_abs = np.abs(M)
        row_l1 += np.asarray(M_abs.sum(axis=1)).ravel()
        col_l1 = np.asarray(M_abs.sum(axis=0)).ravel()
        col_max_l1.append(max(1e-12, float(col_l1.max())))
        M_mats.append((r, M, M.T.tocsr()))

    tau_s = [0.98 * theta / cmax for cmax in col_max_l1]
    sigma_p = 0.98 / (theta * np.maximum(row_l1, 1e-12))

    # Spectral-norm boost via 10 power iterations on Sigma^{1/2} K Tau^{1/2}
    sqrt_sig = np.sqrt(sigma_p)
    sqrt_tau = [math.sqrt(ts) for ts in tau_s]
    u = np.ones(n_p, dtype=np.float64)
    u /= np.linalg.norm(u)
    op_est = 1.0
    for _ in range(10):
        su = sqrt_sig * u
        vs = [st * (M_T @ su) for st, (_, _, M_T) in zip(sqrt_tau, M_mats)]
        nv = math.sqrt(sum(float(np.dot(v, v)) for v in vs))
        if nv < 1e-15:
            break
        w = np.zeros(n_p, dtype=np.float64)
        for st, (_, M, _), v in zip(sqrt_tau, M_mats, vs):
            w += M @ (st * (v / nv))
        w *= sqrt_sig
        op_est = float(np.linalg.norm(w))
        if op_est > 0:
            u = w / op_est
    boost = 0.92 / max(1e-6, op_est)
    tau_s = [ts * boost for ts in tau_s]
    sigma_p = sigma_p * boost

    Xs = [np.zeros((r, r), dtype=np.float64) for r, _, _ in M_mats]
    X_bars = [np.zeros((r, r), dtype=np.float64) for r, _, _ in M_mats]
    T = np.zeros(n_p, dtype=np.float64)
    if idx_00 >= 0:
        T[idx_00] = 1.0

    best_ratio = 999.0
    best_Xs = None
    for it in range(1, n_iters + 1):
        if time.time() - t0 > time_limit:
            if best_Xs is None:
                ax = g_hat.copy()
                for s, (r, M, M_T) in enumerate(M_mats):
                    ax += M @ Xs[s].reshape(-1)
                val = rem_ratio + float(np.sum(np.abs(ax)))
                if idx_00 >= 0:
                    val += ax[idx_00] - abs(ax[idx_00])
                best_ratio = val
                best_Xs = [X.copy() for X in Xs]
            break
        for s, (r, M, M_T) in enumerate(M_mats):
            G = (M_T @ T).reshape(r, r)
            Y = Xs[s] - tau_s[s] * G
            Y = 0.5 * (Y + Y.T)
            evals, evecs = np.linalg.eigh(Y)
            pos = evals > 0.0
            if np.any(pos):
                ev_p = evecs[:, pos]
                X_new = (ev_p * evals[pos]) @ ev_p.T
            else:
                X_new = np.zeros((r, r), dtype=np.float64)
            X_bars[s] = 2.0 * X_new - Xs[s]
            Xs[s] = X_new

        ax_bar = g_hat.copy()
        for s, (r, M, M_T) in enumerate(M_mats):
            ax_bar += M @ X_bars[s].reshape(-1)
        T = np.clip(T + sigma_p * ax_bar, -1.0, 1.0)
        if idx_00 >= 0:
            T[idx_00] = 1.0

        if it % 50 == 0 or it == n_iters:
            ax = g_hat.copy()
            for s, (r, M, M_T) in enumerate(M_mats):
                ax += M @ Xs[s].reshape(-1)
            val = rem_ratio + float(np.sum(np.abs(ax)))
            if idx_00 >= 0:
                val += ax[idx_00] - abs(ax[idx_00])
            if val < best_ratio:
                best_ratio = val
                best_Xs = [X.copy() for X in Xs]

    assert best_Xs is not None and best_ratio < 0.995, (
        f"PDHG failed on C_{k}({m}): best_ratio={best_ratio:.6f}"
    )

    # Eigendecompose best_Xs and rationalize directly into exact integer rank-1 SOS terms!
    eig_list = []  # (s_idx, lam, vec)
    max_lam = 0.0
    for s_idx, X in enumerate(best_Xs):
        evals, evecs = np.linalg.eigh(0.5 * (X + X.T))
        for ei in range(len(evals) - 1, -1, -1):
            lam = float(evals[ei])
            if lam > 1e-15:
                eig_list.append((s_idx, lam, evecs[:, ei]))
                if lam > max_lam:
                    max_lam = lam
    assert max_lam > 0.0

    best_exact = None
    for rel_tol in rel_tol_grid:
        kept = [(s_idx, lam, v) for s_idx, lam, v in eig_list if lam >= rel_tol * max_lam]
        if not kept:
            continue
        for vs in v_scales:
            int_terms_raw = []  # (s_idx, w_float, v_int_list)
            for s_idx, lam, v in kept:
                mx = float(np.max(np.abs(v)))
                if mx < 1e-15:
                    continue
                v_int = np.rint((v / mx) * vs).astype(np.int64)
                nz_v = [abs(int(x)) for x in v_int if x != 0]
                if not nz_v:
                    continue
                g_v = nz_v[0]
                for x in nz_v[1:]:
                    g_v = math.gcd(g_v, x)
                v_int = v_int // g_v
                scale_v = (mx / float(vs)) * float(g_v)
                w_fl = lam * scale_v * scale_v
                if w_fl > 0.0:
                    int_terms_raw.append((s_idx, w_fl, [int(x) for x in v_int]))
            if not int_terms_raw:
                continue
            max_w = max(w for _, w, _ in int_terms_raw)
            # Test compact exact integer denominator precisions
            for prec in (10**4, 10**6, 10**8):
                e10 = max(0, int(math.ceil(math.log10(prec / max_w))))
                D_den = 10 ** e10
                d_ints = [max(0, int(round(w * D_den))) for _, w, _ in int_terms_raw]

                # Accumulate exact integer Gram matrix per block -> fast exact ub0_num!
                gram_by_block = [defaultdict(int) for _ in range(len(block_maps))]
                for (s_idx, _, v_int), di in zip(int_terms_raw, d_ints):
                    if di == 0:
                        continue
                    gb = gram_by_block[s_idx]
                    nz = [(idx, val) for idx, val in enumerate(v_int) if val != 0]
                    nn = len(nz)
                    for a in range(nn):
                        ia, va = nz[a]
                        gb[(ia, ia)] += di * va * va
                        for b in range(a + 1, nn):
                            ib, vb = nz[b]
                            gb[(ia, ib)] += 2 * di * va * vb

                alpha0_num = defaultdict(int)
                for p, gp in gamma_map.items():
                    alpha0_num[p] += gp * D_den
                for s_idx, (_, _, pm) in enumerate(block_maps):
                    gb = gram_by_block[s_idx]
                    if not gb:
                        continue
                    for pat, d_ij in pm.items():
                        s_int = 0
                        for ij, val in d_ij.items():
                            gw = gb.get(ij)
                            if gw:
                                s_int += gw * val
                        if s_int != 0:
                            alpha0_num[pat] += s_int

                ub0_num = rem_ub * D_den
                for pat, anum in alpha0_num.items():
                    if anum == 0:
                        continue
                    if pat == (0, 0):
                        ub0_num += anum * m * (m - 1)
                    else:
                        ub0_num += abs(anum) * math.perm(m, len(set(pat))) * (m - 1)

                if ub0_num < m_fall_k_int * D_den:
                    ratio_ex = Fraction(ub0_num, m_fall_k_int * D_den)
                    if best_exact is None or ratio_ex < best_exact[0]:
                        g_all = D_den
                        for di in d_ints:
                            if di > 0:
                                g_all = math.gcd(g_all, di)
                        D_den_red = D_den // g_all
                        terms = []
                        for (s_idx, _, v_int), di in zip(int_terms_raw, d_ints):
                            if di > 0:
                                v_sparse = [[idx, val] for idx, val in enumerate(v_int) if val != 0]
                                terms.append({
                                    "block_idx": s_idx,
                                    "weight_num": di // g_all,
                                    "v_sparse": v_sparse,
                                })
                        best_exact = (ratio_ex, D_den_red, terms)
                    if float(ratio_ex) <= best_ratio + target_tol:
                        break
            if best_exact is not None and float(best_exact[0]) <= best_ratio + target_tol:
                break
        if best_exact is not None and float(best_exact[0]) <= best_ratio + target_tol:
            break

    assert best_exact is not None, f"Failed to rationalize PDHG solution for C_{k}({m}) (float={best_ratio:.6f})"
    ratio_ex, D_den_red, terms = best_exact
    dt = time.time() - t0
    print(
        f"  [OK-PDHG] C_{k:2d}(m={m:2d}): float={best_ratio:.6f} -> EXACT={float(ratio_ex):.6f} "
        f"(rank1_terms={len(terms)}, D_den={D_den_red}, {dt:.2f}s)",
        flush=True,
    )

    used_blocks = sorted({t["block_idx"] for t in terms})
    b_remap = {old_i: new_i for new_i, old_i in enumerate(used_blocks)}
    blocks_out = []
    for old_i in used_blocks:
        bcfg = blocks_cfg[old_i]
        blocks_out.append({
            "name": bcfg["name"],
            "B": bcfg["B"],
            "op_type": bcfg["op_type"],
            "gspec": bcfg["gspec"],
            "reps": [list(w) for w in bcfg["reps"]],
        })
    for t in terms:
        t["block_idx"] = b_remap[t["block_idx"]]

    return {
        "k": k,
        "m": m,
        "exact_ratio_num": ratio_ex.numerator,
        "exact_ratio_den": ratio_ex.denominator,
        "weight_den": D_den_red,
        "blocks": blocks_out,
        "terms": terms,
    }


def solve_and_build_cert(k, m, blocks_cfg, target_ratio=0.95, max_iters=80, time_limit=35.0, v_scale=250):
    """
    blocks_cfg: list of dict {"name", "B", "reps", "gspec", "op_type"}
    Returns JSON-ready dict for (k, m) with verified exact Fraction ratio < 1.
    """
    t0 = time.time()
    elim_cache = {}
    block_maps = []
    active_pats = set()
    for bcfg in blocks_cfg:
        perms, chars = make_group_from_spec(bcfg["B"], bcfg["gspec"])
        pm = build_block_exact_int(m, bcfg["B"], bcfg["reps"], perms, chars, bcfg["op_type"], elim_cache)
        active_pats.update(pm.keys())
        block_maps.append((bcfg, len(bcfg["reps"]), pm))

    pats = sorted(active_pats)
    pat_idx = {p: i for i, p in enumerate(pats)}
    n_p = len(pats)

    c_obj = np.zeros(n_p)
    gamma_map = {}
    active_sm_sum = 0
    for i, p in enumerate(pats):
        if len(p) == k:
            mc = mobius_coeff_of_pattern(p)
            if mc != 0:
                c_obj[i] = float(mc)
                gamma_map[p] = -mc  # coeff in -S_k(Q)
                active_sm_sum += abs(mc) * math.perm(m, len(set(p))) * (m - 1)
    total_sm = S_mult_bound(m, k)
    rem_ub = total_sm - active_sm_sum
    assert rem_ub >= 0

    bounds = []
    for p in pats:
        if p == (0, 0):
            v = float(m * (m - 1))
            bounds.append((v, v))
        else:
            ub = float(math.perm(m, len(set(p))) * (m - 1))
            bounds.append((-ub, ub))

    # Build fast tensor representation
    use_dense = (n_p <= 600 and max(r for _, r, _ in block_maps) <= 120)
    block_tensors = []
    for bcfg, r, pm in block_maps:
        if use_dense:
            arr = np.zeros((n_p, r, r), dtype=np.float64)
            for pat, d_ij in pm.items():
                pi = pat_idx[pat]
                for (i, j), val in d_ij.items():
                    arr[pi, i, j] = float(val)
                    if i != j:
                        arr[pi, j, i] = float(val)
            block_tensors.append((bcfg, r, pm, arr))
        else:
            entries = [(pat_idx[pat], [(i, j, float(val)) for (i, j), val in d_ij.items()]) for pat, d_ij in pm.items()]
            block_tensors.append((bcfg, r, pm, entries))

    m_fall_k = float(math.perm(m, k))

    # Cutting-plane loop
    cuts_vec = []   # (s_idx, v_vec)
    ub_rows, ub_cols, ub_vals = [], [], []
    n_cuts = 0

    def eval_cut_sparse(s_idx, v):
        _, r, pm, aux = block_tensors[s_idx]
        cols, vals = [], []
        if use_dense:
            row = (aux @ v) @ v
            nz = np.flatnonzero(np.abs(row) > 1e-13)
            return nz.tolist(), (-row[nz]).tolist()
        else:
            for pi, ij_list in aux:
                s_val = 0.0
                for i, j, val in ij_list:
                    s_val += (val * v[i] * v[i]) if i == j else (2.0 * val * v[i] * v[j])
                if abs(s_val) > 1e-13:
                    cols.append(pi); vals.append(-s_val)
            return cols, vals

    def add_cut(s_idx, v):
        nonlocal n_cuts
        cols, vals = eval_cut_sparse(s_idx, v)
        if cols:
            ub_rows.extend([n_cuts] * len(cols))
            ub_cols.extend(cols)
            ub_vals.extend(vals)
            cuts_vec.append((s_idx, v.copy()))
            n_cuts += 1

    # Seed diagonal cuts
    for s_idx, (_, r, _, _) in enumerate(block_tensors):
        for i in range(r):
            v = np.zeros(r); v[i] = 1.0
            add_cut(s_idx, v)

    lp_method = "highs-ds" if n_p <= 1500 else "highs-ipm"
    best_res = None
    best_ratio = 999.0
    for it in range(max_iters):
        if time.time() - t0 > time_limit and best_ratio < 0.99:
            break
        A_ub = csc_matrix((ub_vals, (ub_rows, ub_cols)), shape=(n_cuts, n_p))
        res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(n_cuts), bounds=bounds, method=lp_method)
        if not res.success:
            alt = "highs-ipm" if lp_method == "highs-ds" else "highs-ds"
            res = linprog(c_obj, A_ub=A_ub, b_ub=np.zeros(n_cuts), bounds=bounds, method=alt)
        assert res.success, f"LP failed on C_{k}({m}) iter {it}: {res.message}"
        T_val = res.x
        ratio = (-res.fun + rem_ub) / m_fall_k
        best_ratio = ratio
        best_res = res

        # Early stop if well below target_ratio AND converged enough
        worst_eig = 0.0
        added = 0
        for s_idx, (_, r, _, aux) in enumerate(block_tensors):
            if use_dense:
                M = np.tensordot(T_val, aux, axes=(0, 0))
            else:
                M = np.zeros((r, r))
                for pi, ij_list in aux:
                    tv = T_val[pi]
                    if tv == 0.0:
                        continue
                    for i, j, val in ij_list:
                        M[i, j] += tv * val
                        if i != j:
                            M[j, i] += tv * val
            evals, evecs = np.linalg.eigh(M)
            scale = max(1.0, float(np.max(np.abs(evals))))
            cnt_b = 0
            for ei in range(r):
                if evals[ei] < -1e-6 * scale:
                    if evals[ei] / scale < worst_eig:
                        worst_eig = evals[ei] / scale
                    add_cut(s_idx, evecs[:, ei])
                    added += 1; cnt_b += 1
                    if cnt_b >= 10:
                        break
        if added == 0:
            break
        if ratio < target_ratio and it >= 8:
            break

    # Extract active cuts from best_res dual marginals!
    margs = -best_res.ineqlin.marginals  # >= 0
    active_ids = [ci for ci in range(len(margs)) if margs[ci] > 1e-12]
    assert len(active_ids) > 0, f"No active cuts on C_{k}({m})!"

    # Rationalize active vectors v_ell -> integer vectors v_int, then re-solve ONE compact LP!
    best_exact = None
    for vs in (v_scale, v_scale * 4, v_scale * 16):
        int_cuts = []
        r_rows, r_cols, r_vals = [], [], []
        for new_ci, old_ci in enumerate(active_ids):
            s_idx, v = cuts_vec[old_ci]
            mx = float(np.max(np.abs(v)))
            if mx < 1e-15:
                continue
            v_int = np.rint((v / mx) * vs).astype(np.int64)
            # divide by gcd
            nz_v = [abs(int(x)) for x in v_int if x != 0]
            if not nz_v:
                continue
            g_v = nz_v[0]
            for x in nz_v[1:]:
                g_v = math.gcd(g_v, x)
            v_int = v_int // g_v
            cols, vals = eval_cut_sparse(s_idx, v_int.astype(np.float64))
            if cols:
                idx_row = len(int_cuts)
                r_rows.extend([idx_row] * len(cols))
                r_cols.extend(cols)
                r_vals.extend(vals)
                int_cuts.append((s_idx, [int(x) for x in v_int]))

        A_ub_r = csc_matrix((r_vals, (r_rows, r_cols)), shape=(len(int_cuts), n_p))
        res_r = linprog(c_obj, A_ub=A_ub_r, b_ub=np.zeros(len(int_cuts)), bounds=bounds, method=lp_method)
        if not res_r.success:
            res_r = linprog(c_obj, A_ub=A_ub_r, b_ub=np.zeros(len(int_cuts)), bounds=bounds, method="highs-ipm")
        if not res_r.success:
            continue
        ratio_r = (-res_r.fun + rem_ub) / m_fall_k
        if ratio_r >= 0.999:
            continue

        # Extract dual weights d_ell >= 0 on int_cuts and rationalize!
        d_raw = -res_r.ineqlin.marginals
        nz_d = [(ci, float(d_raw[ci])) for ci in range(len(int_cuts)) if d_raw[ci] > 1e-15]
        if not nz_d:
            continue
        max_d = max(w for _, w in nz_d)

        # Precompute EXACT integer pattern contribution of each active integer cut!
        cut_exact_pats = []
        for ci, _ in nz_d:
            s_idx, v_int = int_cuts[ci]
            _, r, pm, _ = block_tensors[s_idx]
            p_acc = {}
            for pat, d_ij in pm.items():
                s_int = 0
                for (i, j), val in d_ij.items():
                    vi, vj = v_int[i], v_int[j]
                    if vi == 0 or vj == 0:
                        continue
                    s_int += (val * vi * vi) if i == j else (2 * val * vi * vj)
                if s_int != 0:
                    p_acc[pat] = s_int
            cut_exact_pats.append((ci, p_acc))

        # Try exact integer rationalizations of d_raw with increasing precision
        for prec in (10**4, 10**6, 10**8, 10**10):
            # Target scale S so max_d * S = prec; pick exact integer D_den = round(prec / max_d) if prec/max_d >= 1
            # Better: represent d_ell as Fraction(num_ell, den_common) using Fraction(w).limit_denominator!
            # Even cleaner: let scale_rat = Fraction(prec, 1) / Fraction(max_d).limit_denominator(10**12)
            # Choose integer D_num / D_den -> actually just scale by exact power of 2 or 10!
            # Find smallest integer e10 such that max_d * (10**e10) >= prec:
            e10 = max(0, int(math.ceil(math.log10(prec / max_d))))
            D_den = 10 ** e10
            d_ints = [max(0, int(round(w * D_den))) for _, w in nz_d]
            # Exact integer evaluation of UB(0) * D_den!
            alpha0_num = defaultdict(int)
            for p, gp in gamma_map.items():
                alpha0_num[p] += gp * D_den
            for (ci, p_acc), di in zip(cut_exact_pats, d_ints):
                if di == 0:
                    continue
                for pat, sval in p_acc.items():
                    alpha0_num[pat] += di * sval
            ub0_num = rem_ub * D_den
            for pat, anum in alpha0_num.items():
                if anum == 0:
                    continue
                if pat == (0, 0):
                    ub0_num += anum * m * (m - 1)
                else:
                    ub0_num += abs(anum) * math.perm(m, len(set(pat))) * (m - 1)
            if ub0_num < math.perm(m, k) * D_den:
                ratio_ex = Fraction(ub0_num, math.perm(m, k) * D_den)
                # Simplify common gcd of (D_den, all nonzero d_ints)
                g_all = D_den
                for di in d_ints:
                    if di > 0:
                        g_all = math.gcd(g_all, di)
                D_den_red = D_den // g_all
                terms = []
                for (ci, _), di in zip(nz_d, d_ints):
                    if di > 0:
                        s_idx, v_int = int_cuts[ci]
                        # store sparse v_int as list of [idx, val]
                        v_sparse = [[idx, val] for idx, val in enumerate(v_int) if val != 0]
                        terms.append({
                            "block_idx": s_idx,
                            "weight_num": di // g_all,
                            "v_sparse": v_sparse,
                        })
                best_exact = (ratio_ex, D_den_red, terms)
                break
        if best_exact is not None:
            break

    assert best_exact is not None, f"Failed to rationalize C_{k}({m}) (float ratio={best_ratio:.6f})!"
    ratio_ex, D_den_red, terms = best_exact
    dt = time.time() - t0
    print(
        f"  [OK] C_{k:2d}(m={m:2d}): float={best_ratio:.6f} -> EXACT={float(ratio_ex):.6f} "
        f"(rank1_terms={len(terms)}, D_den={D_den_red}, {dt:.2f}s)",
        flush=True,
    )

    # Prune unused blocks and remap block_idx
    used_blocks = sorted({t["block_idx"] for t in terms})
    b_remap = {old_i: new_i for new_i, old_i in enumerate(used_blocks)}
    blocks_out = []
    for old_i in used_blocks:
        bcfg = blocks_cfg[old_i]
        blocks_out.append({
            "name": bcfg["name"],
            "B": bcfg["B"],
            "op_type": bcfg["op_type"],
            "gspec": bcfg["gspec"],
            "reps": [list(w) for w in bcfg["reps"]],
        })
    for t in terms:
        t["block_idx"] = b_remap[t["block_idx"]]

    return {
        "k": k,
        "m": m,
        "exact_ratio_num": ratio_ex.numerator,
        "exact_ratio_den": ratio_ex.denominator,
        "weight_den": D_den_red,
        "blocks": blocks_out,
        "terms": terms,
    }


def orbit_reps(words, perms):
    seen = set()
    reps = []
    for w in words:
        if w in seen:
            continue
        for p in perms:
            seen.add(tuple(p[x] for x in w))
        reps.append(w)
    return reps


def build_z2z2_cfgs(words, op_type, pref):
    z2z2 = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
    out = []
    for s1 in (1, -1):
        for s2 in (1, -1):
            ch = [1, s1, s2, s1 * s2]
            seen = set()
            reps = []
            for w in words:
                if w in seen:
                    continue
                for p in z2z2:
                    seen.add(tuple(p[x] for x in w))
                if sum(c for p, c in zip(z2z2, ch) if tuple(p[x] for x in w) == w) != 0:
                    reps.append(w)
            out.append({
                "name": f"{pref}_{s1}_{s2}",
                "B": 4,
                "op_type": op_type,
                "gspec": {"type": "Z2xZ2", "s1": s1, "s2": s2},
                "reps": reps,
            })
    return out


def main():
    t_start = time.time()
    os.makedirs(CERTS_DIR, exist_ok=True)
    cases = []

    print("[Phase 12: Building Exact Zero-Float Spectral Mobius + MultiDeg PSD Certificates]", flush=True)

    # 1. C_5 (m=6)
    w3_2 = list(itertools.product(range(3), repeat=2))
    cases.append(solve_and_build_cert(5, 6, [
        {"name": "IpQ", "B": 3, "op_type": "I+Q", "gspec": {"type": "id"}, "reps": w3_2},
        {"name": "ImQ", "B": 3, "op_type": "I-Q", "gspec": {"type": "id"}, "reps": w3_2},
    ], target_ratio=0.88, max_iters=40, time_limit=15.0))

    # 2. C_6 (m=9)
    w3_3 = list(itertools.product(range(3), repeat=3))
    cases.append(solve_and_build_cert(6, 9, [
        {"name": "I", "B": 3, "op_type": "I", "gspec": {"type": "id"}, "reps": w3_3},
    ], target_ratio=0.63, max_iters=30, time_limit=15.0))

    # 3. C_7 (m=9, 8) MultiDeg B=3
    w3_12 = list(itertools.product(range(3), repeat=1)) + w3_2
    w3_123 = w3_12 + w3_3
    c7_blocks = [
        {"name": "I", "B": 3, "op_type": "I", "gspec": {"type": "id"}, "reps": w3_123},
        {"name": "IpQ", "B": 3, "op_type": "I+Q", "gspec": {"type": "id"}, "reps": w3_123},
        {"name": "ImQ", "B": 3, "op_type": "I-Q", "gspec": {"type": "id"}, "reps": w3_123},
        {"name": "ImQ2", "B": 3, "op_type": "I-Q2", "gspec": {"type": "id"}, "reps": w3_12},
    ]
    cases.append(solve_and_build_cert(7, 9, c7_blocks, target_ratio=0.335, max_iters=80, time_limit=20.0))
    cases.append(solve_and_build_cert(7, 8, c7_blocks, target_ratio=0.750, max_iters=80, time_limit=20.0))

    # 4. C_8 (m=11, 10, 9) pure deg-8 B=4 Z2xZ2
    w4_4 = list(itertools.product(range(4), repeat=4))
    c8_blocks = build_z2z2_cfgs(w4_4, "I", "I8")
    cases.append(solve_and_build_cert(8, 11, c8_blocks, target_ratio=0.095, max_iters=80, time_limit=25.0))
    cases.append(solve_and_build_cert(8, 10, c8_blocks, target_ratio=0.195, max_iters=80, time_limit=25.0))
    cases.append(solve_and_build_cert(8, 9, c8_blocks, target_ratio=0.500, max_iters=80, time_limit=25.0))

    # 5. C_9 (m=13, 12) B=4 S_3(fix0) I+-Q
    p4_f0, _ = make_group_from_spec(4, {"type": "S_tail", "fixed": 1})
    reps9 = orbit_reps(w4_4, p4_f0)
    c9_blocks = [
        {"name": "IpQ_s3", "B": 4, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps9},
        {"name": "ImQ_s3", "B": 4, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps9},
    ]
    cases.append(solve_and_build_cert(9, 13, c9_blocks, target_ratio=0.400, max_iters=80, time_limit=25.0))
    cases.append(solve_and_build_cert(9, 12, c9_blocks, target_ratio=0.775, max_iters=80, time_limit=25.0))

    # 6. C_10 (m=15) B=5 S_3(fix01) swap-even/odd
    all5_5 = [w for w in itertools.product(range(5), repeat=5) if len(set(w)) >= 4]
    p5_ev, _ = make_group_from_spec(5, {"type": "S_tail_swap01", "fixed": 2, "sign": 1})
    p5_s3, _ = make_group_from_spec(5, {"type": "S_tail", "fixed": 2})
    reps10_ev = orbit_reps(all5_5, p5_ev)
    reps10_od = [
        w for w in reps10_ev
        if tuple((1 if x == 0 else (0 if x == 1 else x)) for x in w) not in {tuple(p[x] for x in w) for p in p5_s3}
    ]
    c10_blocks = [
        {"name": "I_ev", "B": 5, "op_type": "I", "gspec": {"type": "S_tail_swap01", "fixed": 2, "sign": 1}, "reps": reps10_ev},
        {"name": "I_od", "B": 5, "op_type": "I", "gspec": {"type": "S_tail_swap01", "fixed": 2, "sign": -1}, "reps": reps10_od},
    ]
    cases.append(solve_and_build_cert(10, 15, c10_blocks, target_ratio=0.680, max_iters=40, time_limit=35.0))

    # 7. C_11 (m=17) B=5 S_4(fix0) 55x55 I+-Q
    p5_f0, _ = make_group_from_spec(5, {"type": "S_tail", "fixed": 1})
    reps11 = orbit_reps(all5_5, p5_f0)
    c11_blocks = [
        {"name": "IpQ_55", "B": 5, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps11},
        {"name": "ImQ_55", "B": 5, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps11},
    ]
    cases.append(solve_and_build_cert(11, 17, c11_blocks, target_ratio=0.730, max_iters=30, time_limit=35.0))

    # 8. C_12 (m=19) B=6 S_6-sym 16 + S_5(fix0) I-Q^2 6
    w12_I = [(0, 1, 2, 3, 4, 5)]
    for i in range(6):
        for j in range(i + 1, 6):
            w = [0] * 6; rem = [1, 2, 3, 4]; idx = 0
            for p in range(6):
                if p != i and p != j:
                    w[p] = rem[idx]; idx += 1
            w12_I.append(tuple(w))
    w12_Q2 = [(1, 2, 3, 4, 5)]
    for i in range(5):
        w = [0] * 5; rem = [1, 2, 3, 4]; idx = 0
        for p in range(5):
            if p != i:
                w[p] = rem[idx]; idx += 1
        w12_Q2.append(tuple(w))
    c12_blocks = [
        {"name": "I_S6_16", "B": 6, "op_type": "I", "gspec": {"type": "S_tail", "fixed": 0}, "reps": w12_I},
        {"name": "Q2_S5_6", "B": 6, "op_type": "I-Q2", "gspec": {"type": "S_tail", "fixed": 1}, "reps": w12_Q2},
    ]
    cases.append(solve_and_build_cert(12, 19, c12_blocks, target_ratio=0.620, max_iters=25, time_limit=40.0))

    # 9. C_14 (m=22) B=6 S_6-sym ALL-21
    w14 = []
    for i in range(7):
        for j in range(i + 1, 7):
            w = [0] * 7; rem = [1, 2, 3, 4, 5]; idx = 0
            for p in range(7):
                if p != i and p != j:
                    w[p] = rem[idx]; idx += 1
            w14.append(tuple(w))
    c14_blocks = [
        {"name": "I_S6_21", "B": 6, "op_type": "I", "gspec": {"type": "S_tail", "fixed": 0}, "reps": w14},
    ]
    cases.append(solve_and_build_cert(14, 22, c14_blocks, target_ratio=0.896, max_iters=20, time_limit=45.0))

    # 10. C_9 (m=11, 2k-7!) B=4 Z2xZ2 I (w1..4) + S_tail(2) I+-Q (w1..4) + S_tail(2) I-Q2 (w1..3)
    w4_123 = []
    for L in (1, 2, 3):
        w4_123.extend(itertools.product(range(4), repeat=L))
    w4_1234 = w4_123 + list(itertools.product(range(4), repeat=4))
    p4_s2, _ = make_group_from_spec(4, {"type": "S_tail", "fixed": 2})
    r4_185 = orbit_reps(w4_1234, p4_s2)
    r4_49 = orbit_reps(w4_123, p4_s2)
    c9_11_blocks = build_z2z2_cfgs(w4_1234, "I", "I_z2") + [
        {"name": "IpQ_S2_185", "B": 4, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 2}, "reps": r4_185},
        {"name": "ImQ_S2_185", "B": 4, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 2}, "reps": r4_185},
        {"name": "Q2_S2_49", "B": 4, "op_type": "I-Q2", "gspec": {"type": "S_tail", "fixed": 2}, "reps": r4_49},
    ]
    cases.append(solve_and_build_cert_pdhg(9, 11, c9_11_blocks, n_iters=1000, theta=1.0, time_limit=60.0))

    # 11. C_10 (m=14, 2k-6) B=5 S_tail_swap01(2) b45 + S_tail(1) b345 + Q2_S4_1234
    w5_b345 = [w for w in itertools.product(range(5), repeat=5) if len(set(w)) >= 3]
    w5_1234 = []
    for L in (1, 2, 3, 4):
        w5_1234.extend(itertools.product(range(5), repeat=L))
    r_s4_345 = orbit_reps(w5_b345, p5_f0)
    r_s3_45 = orbit_reps(all5_5, p5_s3)
    r_q2_1234 = orbit_reps(w5_1234, p5_f0)
    c10_14_blocks = [
        {"name": "I_ev_b45", "B": 5, "op_type": "I", "gspec": {"type": "S_tail_swap01", "fixed": 2, "sign": 1}, "reps": reps10_ev},
        {"name": "I_od_b45", "B": 5, "op_type": "I", "gspec": {"type": "S_tail_swap01", "fixed": 2, "sign": -1}, "reps": reps10_od},
        {"name": "I_S4_b345", "B": 5, "op_type": "I", "gspec": {"type": "S_tail", "fixed": 1}, "reps": r_s4_345},
        {"name": "Q2_S4_1234", "B": 5, "op_type": "I-Q2", "gspec": {"type": "S_tail", "fixed": 1}, "reps": r_q2_1234},
    ]
    cases.append(solve_and_build_cert_pdhg(10, 14, c10_14_blocks, n_iters=900, theta=1.0, time_limit=60.0))

    # 12. C_11 (m=16, 2k-6) B=5 S_tail(1) b345 I+-Q + S_tail(2) b45 I+-Q + Q2_S4_1234
    c11_16_blocks = [
        {"name": "IpQ_S4_b345", "B": 5, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": r_s4_345},
        {"name": "ImQ_S4_b345", "B": 5, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": r_s4_345},
        {"name": "IpQ_S3_b45", "B": 5, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 2}, "reps": r_s3_45},
        {"name": "ImQ_S3_b45", "B": 5, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 2}, "reps": r_s3_45},
        {"name": "Q2_S4_1234", "B": 5, "op_type": "I-Q2", "gspec": {"type": "S_tail", "fixed": 1}, "reps": r_q2_1234},
    ]
    cases.append(solve_and_build_cert_pdhg(11, 16, c11_16_blocks, n_iters=900, theta=1.0, time_limit=95.0))

    # 13. C_12 (m=18, 2k-6) B=6 S_tail(1) I_S5_96 (b>=5) + Q2_S5_56 (b>=4)
    p6_s5, _ = make_group_from_spec(6, {"type": "S_tail", "fixed": 1})
    w6_6_b5 = [w for w in itertools.product(range(6), repeat=6) if len(set(w)) >= 5]
    w6_5_b4 = [w for w in itertools.product(range(6), repeat=5) if len(set(w)) >= 4]
    reps6_96 = orbit_reps(w6_6_b5, p6_s5)
    reps6_56 = orbit_reps(w6_5_b4, p6_s5)
    c12_18_blocks = [
        {"name": "I_S5_96", "B": 6, "op_type": "I", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps6_96},
        {"name": "Q2_S5_56", "B": 6, "op_type": "I-Q2", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps6_56},
    ]
    cases.append(solve_and_build_cert_pdhg(12, 18, c12_18_blocks, n_iters=700, theta=1.0, time_limit=90.0))

    # 14. C_13 (m=20, 2k-6) B=6 S_tail(1) IpQ_S5_96 + ImQ_S5_96 (b>=5)
    c13_20_blocks = [
        {"name": "IpQ_S5_96", "B": 6, "op_type": "I+Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps6_96},
        {"name": "ImQ_S5_96", "B": 6, "op_type": "I-Q", "gspec": {"type": "S_tail", "fixed": 1}, "reps": reps6_96},
    ]
    cases.append(solve_and_build_cert_pdhg(13, 20, c13_20_blocks, n_iters=800, theta=1.0, time_limit=115.0))

    # Sort cases cleanly by (k, -m)
    cases.sort(key=lambda c: (c["k"], -c["m"]))

    out_data = {
        "description": "Zero-float rank-1 Spectral Mobius + Zero-Sum + MultiDeg PSD certificates for 18 cycle thresholds across C_5..C_14 (closing m >= 2k - 6 for ALL k >= 7 + C_9(11)).",
        "cases": cases,
    }
    out_path = os.path.join(CERTS_DIR, "ck_sos_exact_cert.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out_data, f, separators=(",", ":"))
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"\nExported {len(cases)} exact certificates to {out_path} ({sz_kb:.1f} KB) in {time.time() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
