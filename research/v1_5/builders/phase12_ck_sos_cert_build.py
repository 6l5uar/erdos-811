r"""
Phase 12 Builder: Zero-Float Spectral Mobius + Zero-Sum + MultiDeg PSD Certificates
for Erdos Problem #811.

Generates compact exact integer/rational rank-1 SOS certificates in
  research/v1_5/certs/ck_sos_exact_cert.json
covering 13 cycle thresholds (closing m >= 2k - 5 for ALL k >= 7 when combined with
verify_ck_spectral_mobius_exact.py for k >= 13, plus k+1 for C_7(8), C_8(9) and
2k-6 for C_8(10), C_9(12), C_14(22)):
  - C_5 (m = 6)
  - C_6 (m = 9)
  - C_7 (m = 9, 8)
  - C_8 (m = 11, 10, 9)
  - C_9 (m = 13, 12)
  - C_10 (m = 15)
  - C_11 (m = 17)
  - C_12 (m = 19)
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
from scipy.sparse import csc_matrix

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


def build_block_exact_int(m, B, reps, perms, chars, op_type, elim_cache):
    """
    Build exact integer pattern maps at eps=0 for block M_s(T):
    returns pat_to_ij: dict[pat -> dict[(i, j) -> int]].
    """
    r = len(reps)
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

    out_data = {
        "description": "Zero-float rank-1 Spectral Mobius + Zero-Sum + MultiDeg PSD certificates for C_5..C_14.",
        "cases": cases,
    }
    out_path = os.path.join(CERTS_DIR, "ck_sos_exact_cert.json")
    with open(out_path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(out_data, f, separators=(",", ":"))
    sz_kb = os.path.getsize(out_path) / 1024.0
    print(f"\nExported {len(cases)} exact certificates to {out_path} ({sz_kb:.1f} KB) in {time.time() - t_start:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
