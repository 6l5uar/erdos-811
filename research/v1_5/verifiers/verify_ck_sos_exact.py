r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier for the
Spectral Mobius + Zero-Sum + MultiDeg PSD Cycle Theorems & Commuting-Diagonal
Spectral Barriers (Erdos Problem #811).

Uses ONLY Python stdlib (fractions.Fraction, itertools, json, math, os, time, collections).
ZERO floating-point arithmetic in verification logic (float is NEVER called).

Three verified stages:
  1. Exact finite-graph Fraction audit on K_8 (F_2^3), Cyclic K_13, Cyclic K_15:
     - sum_c Q_c = 0, Tr(Q_c) = 0, Tr(Q_c^2) = (m-1)(1 + 1/(mt)).
     - Exact Fraction LDL^T PSD verification of (1-eps)I + Q_c >= 0, (1+eps)I - Q_c >= 0,
       and (1-eps^2)I + 2*eps*Q_c - Q_c^2 >= 0 for EVERY color c.
     - Exact 0-residual test of singleton elimination and symmetrized trace expansion.
  2. Exact pure-Fraction Universal Commuting-Diagonal Spectral Barrier:
     - C_5(5) >= 16/9, C_6(8) >= 1, C_7(7) >= 81/32, C_8(8) >= 567/625 (< 1),
       C_9(9) >= 2048/625, C_11(11) >= 15625/3888, C_12(12) >= 171875/117649,
       and ALL k == 2 (mod 4) at m = k + 2 (>= 1).
  3. Exact zero-float verification of all 18 rank-1 PSD certificates in
     research/v1_5/certs/ck_sos_exact_cert.json (C_5(6), C_6(9), C_7(9,8), C_8(11,10,9),
     C_9(13,12,11), C_10(15,14), C_11(17,16), C_12(19,18), C_13(20), C_14(22)),
     including exact monotone finite-t_0 bounds n_0 = m * t_0 + 1 closing m >= 2k - 6
     for ALL k >= 7 (combined with verify_ck_spectral_mobius_exact.py for k >= 15).
"""
from collections import defaultdict
from fractions import Fraction
import itertools
import json
import math
import os
import time

VERIFIERS_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(VERIFIERS_DIR, ".."))
CERT_PATH = os.path.join(V15_DIR, "certs", "ck_sos_exact_cert.json")


def _fmt_frac(fr, digits=6):
    neg = fr < 0
    fr = -fr if neg else fr
    scale = 10 ** digits
    scaled = (fr.numerator * scale + fr.denominator // 2) // fr.denominator
    whole, dec = divmod(scaled, scale)
    return f"{'-' if neg else ''}{whole}.{dec:0{digits}d}"


def mat_mul_frac(A, B):
    n = len(A)
    C = [[Fraction(0, 1)] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        Ci = C[i]
        for l in range(n):
            ail = Ai[l]
            if ail == 0:
                continue
            Bl = B[l]
            for j in range(n):
                if Bl[j] != 0:
                    Ci[j] += ail * Bl[j]
    return C


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def is_psd_exact_frac(M):
    """Exact pure-Fraction LDL^T / Gaussian elimination PSD check for symmetric matrix M."""
    n = len(M)
    A = [row[:] for row in M]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False
        if piv == 0:
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    return False
            continue
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik == 0:
                continue
            fac = aik / piv
            for j in range(i, n):
                A[i][j] -= fac * A[k][j]
                A[j][i] = A[i][j]
    return True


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


DP = build_distinct_block_dp(20)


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
    assert b_u < m, f"Cannot eliminate singleton with b_u={b_u} >= m={m}"
    out = defaultdict(int)
    for j in range(b_u):
        sub_pat = canon_trace_word(u + (j,))
        sub_map = eliminate_singletons(sub_pat, m, cache)
        for sp, sv in sub_map.items():
            out[sp] -= sv
    res = {k: v for k, v in out.items() if v != 0}
    cache[pat] = res
    return res


def make_and_audit_group(B, gspec, op_type):
    assert B >= 1
    gt = gspec["type"]
    gens = []
    if gt == "id":
        perms, chars = [tuple(range(B))], [1]
    elif gt == "S_tail":
        f = int(gspec["fixed"])
        assert 0 <= f <= B, f"Invalid S_tail fixed={f} for B={B}"
        pref = tuple(range(f))
        perms = [pref + tp for tp in itertools.permutations(range(f, B))]
        chars = [1] * len(perms)
        for a in range(f, B - 1):
            g = list(range(B))
            g[a], g[a + 1] = g[a + 1], g[a]
            gens.append((tuple(g), 1))
    elif gt == "S_tail_swap01":
        f = int(gspec["fixed"])
        sgn = int(gspec["sign"])
        assert 2 <= f <= B and sgn in (1, -1)
        p_id = tuple(range(f))
        p_sw = (1, 0) + tuple(range(2, f))
        perms, chars = [], []
        for tp in itertools.permutations(range(f, B)):
            perms.append(p_id + tp); chars.append(1)
            perms.append(p_sw + tp); chars.append(sgn)
        gens.append(((1, 0) + tuple(range(2, B)), sgn))
        for a in range(f, B - 1):
            g = list(range(B))
            g[a], g[a + 1] = g[a + 1], g[a]
            gens.append((tuple(g), 1))
    elif gt == "Z2xZ2":
        assert B == 4
        s1, s2 = int(gspec["s1"]), int(gspec["s2"])
        assert s1 in (1, -1) and s2 in (1, -1)
        perms = [(0, 1, 2, 3), (1, 0, 2, 3), (0, 1, 3, 2), (1, 0, 3, 2)]
        chars = [1, s1, s2, s1 * s2]
        gens = [((1, 0, 2, 3), s1), ((0, 1, 3, 2), s2)]
    else:
        raise AssertionError(f"Unknown gspec: {gspec}")

    # Independently audit that (perms, chars) is a valid subgroup + homomorphism fixing 0 if op_type != "I"
    pmap = {p: c for p, c in zip(perms, chars)}
    assert len(pmap) == len(perms)
    assert tuple(range(B)) in pmap and pmap[tuple(range(B))] == 1
    for p, c in zip(perms, chars):
        assert len(p) == B and sorted(p) == list(range(B))
        assert c in (1, -1)
        if op_type != "I":
            assert p[0] == 0, f"Permutation {p} does not fix 0 for op_type={op_type}"
    # Check full Cayley table when |H| <= 24, and exact generator-closure + inverse + homomorphism for ALL |H|!
    if len(perms) <= 24:
        for p1, c1 in zip(perms, chars):
            for p2, c2 in zip(perms, chars):
                comp = tuple(p1[p2[x]] for x in range(B))
                assert comp in pmap and pmap[comp] == c1 * c2
    else:
        assert len(gens) > 0
        # Verify every generator is in H, generates ALL of H via BFS, and acts homomorphically on ALL p in H!
        reached = {tuple(range(B)): 1}
        queue = [tuple(range(B))]
        for gp, gc in gens:
            assert gp in pmap and pmap[gp] == gc
        while queue:
            cur = queue.pop()
            cc = reached[cur]
            for gp, gc in gens:
                nxt = tuple(gp[cur[x]] for x in range(B))
                assert nxt in pmap and pmap[nxt] == gc * cc
                if nxt not in reached:
                    reached[nxt] = gc * cc
                    queue.append(nxt)
        assert len(reached) == len(perms)
    return perms, chars


def verify_stage1_finite_operators():
    print("[1/3] Exact Finite-Graph PSD & Symmetrized-Trace Audit (K_8, K_13, K_15)", flush=True)
    cases = [
        ("K_8 (F_2^3)", 7, 1, [[-1 if u == v else ((u ^ v) - 1) for v in range(8)] for u in range(8)]),
        ("Cyclic K_13", 6, 2, [[-1 if u == v else ((min((v - u) % 13, (u - v) % 13) - 1) % 6) for v in range(13)] for u in range(13)]),
        ("Cyclic K_15", 7, 2, [[-1 if u == v else ((min((v - u) % 15, (u - v) % 15) - 1) % 7) for v in range(15)] for u in range(15)]),
    ]
    for label, m, t, col in cases:
        n = m * t + 1
        eps = Fraction(1, m * t)
        inv_t = Fraction(1, t)
        inv_n = Fraction(1, n)
        Q_mats = []
        for c in range(m):
            Pc = [[inv_t if col[i][j] == c else Fraction(0, 1) for j in range(n)] for i in range(n)]
            Qc = [[Pc[i][j] - inv_n + eps * ((1 if i == j else 0) - inv_n) for j in range(n)] for i in range(n)]
            Q_mats.append(Qc)

        # Verify sum Q_c = 0, Tr(Q_c) = 0, Tr(Q_c^2) = (m-1)(1+eps), and ALL THREE PSD operators!
        for i in range(n):
            for j in range(n):
                assert sum(Q_mats[c][i][j] for c in range(m)) == Fraction(0, 1)
        exp_tr2 = (m - 1) * (1 + eps)
        for c in range(m):
            Qc = Q_mats[c]
            assert mat_trace(Qc) == Fraction(0, 1)
            Qc2 = mat_mul_frac(Qc, Qc)
            assert mat_trace(Qc2) == exp_tr2
            # M_+ = (1 - eps) I + Q_c >= 0
            Mp = [[(1 - eps if i == j else Fraction(0, 1)) + Qc[i][j] for j in range(n)] for i in range(n)]
            assert is_psd_exact_frac(Mp), f"M_+ failed PSD on {label} c={c}"
            # M_- = (1 + eps) I - Q_c >= 0
            Mm = [[(1 + eps if i == j else Fraction(0, 1)) - Qc[i][j] for j in range(n)] for i in range(n)]
            assert is_psd_exact_frac(Mm), f"M_- failed PSD on {label} c={c}"
            # M_+- = (1 - eps^2) I + 2*eps*Q_c - Q_c^2 >= 0
            Mpm = [[(1 - eps * eps if i == j else Fraction(0, 1)) + 2 * eps * Qc[i][j] - Qc2[i][j] for j in range(n)] for i in range(n)]
            assert is_psd_exact_frac(Mpm), f"M_+- failed PSD on {label} c={c}"

        # On K_8, also audit exact trace expansion of a non-trivial I-Q^2 symmetrized SOS >= 0!
        if m == 7 and t == 1:
            # Test Y = Q_{c0} Q_{c1} - 2 Q_{c1} Q_{c2} with K = M_+-(c0) on B=3
            B = 3
            reps = [(0, 1), (1, 2)]
            v = [1, -2]
            direct_val = Fraction(0, 1)
            for c0, c1, c2 in itertools.permutations(range(m), B):
                cs = (c0, c1, c2)
                Y = [[Fraction(0, 1)] * n for _ in range(n)]
                for vi, w in zip(v, reps):
                    W = mat_mul_frac(Q_mats[cs[w[0]]], Q_mats[cs[w[1]]])
                    for i in range(n):
                        for j in range(n):
                            Y[i][j] += vi * W[i][j]
                Qc0 = Q_mats[c0]
                Qc0_2 = mat_mul_frac(Qc0, Qc0)
                K = [[(1 - eps * eps if i == j else Fraction(0, 1)) + 2 * eps * Qc0[i][j] - Qc0_2[i][j] for j in range(n)] for i in range(n)]
                Yt = [[Y[j][i] for j in range(n)] for i in range(n)]
                direct_val += mat_trace(mat_mul_frac(mat_mul_frac(Yt, K), Y))
            assert direct_val >= 0

            # Now expand via our pattern + singleton elimination algebra and verify 0 residual!
            elim_cache = {}
            poly_ns = defaultdict(lambda: [0, 0, 0])
            ff = [math.perm(m - b, B - b) for b in range(B + 1)]
            for i in range(2):
                for j in range(2):
                    vivj = v[i] * v[j]
                    w0 = reps[i][::-1] + reps[j]
                    w1 = reps[i][::-1] + (0,) + reps[j]
                    w2 = reps[i][::-1] + (0, 0) + reps[j]
                    for w_raw, deg_e, mult in ((w0, 0, 1), (w2, 0, -1), (w1, 1, 2), (w0, 2, -1)):
                        p_c = canon_trace_word(w_raw)
                        c_ff = vivj * mult * ff[len(set(w_raw))]
                        for sp, sv in eliminate_singletons(p_c, m, elim_cache).items():
                            poly_ns[sp][deg_e] += c_ff * sv
            # Evaluate T_sp directly on K_8
            alg_val = Fraction(0, 1)
            for sp, (c0_i, c1_i, c2_i) in poly_ns.items():
                coeff_e = Fraction(c0_i, 1) + Fraction(c1_i, 1) * eps + Fraction(c2_i, 1) * eps * eps
                if coeff_e == 0:
                    continue
                b_sp = len(set(sp))
                T_sp = Fraction(0, 1)
                for tup in itertools.permutations(range(m), b_sp):
                    M = Q_mats[tup[sp[0]]]
                    for pos in range(1, len(sp)):
                        M = mat_mul_frac(M, Q_mats[tup[sp[pos]]])
                    T_sp += mat_trace(M)
                alg_val += coeff_e * T_sp
            assert alg_val == direct_val, f"Expansion mismatch: {alg_val} != {direct_val}"
        print(f"  {label}: sum Q_c=0, Tr(Q_c^2)={exp_tr2}, all 3 PSD operators M_+, M_-, M_+- exact LDL^T [PASS]", flush=True)


def elem_sym_poly_frac(xs, k):
    dp = [Fraction(0, 1)] * (k + 1)
    dp[0] = Fraction(1, 1)
    for x in xs:
        for j in range(k, 0, -1):
            dp[j] += dp[j - 1] * x
    return dp[k]


def verify_stage2_diagonal_barriers():
    print("\n[2/3] Exact Pure-Fraction Universal Commuting-Diagonal Spectral Barriers", flush=True)
    # Each witness x in [-1, 1]^m with sum x = 0 gives lower bound -m(m-1) e_k(x) / (||x||_2^2 * C(m, k))
    witnesses = [
        (5, 5, [Fraction(1, 1)] * 2 + [Fraction(-2, 3)] * 3, Fraction(16, 9)),
        (6, 8, [Fraction(1, 1)] * 4 + [Fraction(-1, 1)] * 4, Fraction(1, 1)),
        (7, 7, [Fraction(3, 4)] * 4 + [Fraction(-1, 1)] * 3, Fraction(81, 32)),
        (8, 8, [Fraction(1, 1)] * 3 + [Fraction(-3, 5)] * 5, Fraction(567, 625)),
        (9, 9, [Fraction(1, 1)] * 4 + [Fraction(-4, 5)] * 5, Fraction(2048, 625)),
        (11, 11, [Fraction(5, 6)] * 6 + [Fraction(-1, 1)] * 5, Fraction(15625, 3888)),
        (12, 12, [Fraction(5, 7)] * 7 + [Fraction(-1, 1)] * 5, Fraction(171875, 117649)),
    ]
    for k, m, xs, expected in witnesses:
        assert len(xs) == m
        assert sum(xs) == Fraction(0, 1)
        assert all(Fraction(-1, 1) <= x <= Fraction(1, 1) for x in xs)
        norm2 = sum(x * x for x in xs)
        assert norm2 > 0
        ek = elem_sym_poly_frac(xs, k)
        val = Fraction(-m * (m - 1), math.comb(m, k)) * ek / norm2
        assert val == expected, f"Barrier mismatch at C_{k}({m}): got {val}, expected {expected}"
        note = "< 1 (spectral barrier NOT blocking!)" if val < 1 else ">= 1 (BLOCKS all pure spectral proofs)"
        print(f"  C_{k:2d} (m={m:2d}): diag barrier = {val} = {_fmt_frac(val, 6)}  [{note}] [PASS]", flush=True)

    # Universal theorem: ALL k = 4r + 2 at m = k + 2 give exact ratio == 1 via x = (1^(m/2), (-1)^(m/2))
    for r in range(1, 15):
        k = 4 * r + 2
        m = k + 2
        xs = [Fraction(1, 1)] * (m // 2) + [Fraction(-1, 1)] * (m // 2)
        ek = elem_sym_poly_frac(xs, k)
        assert ek == Fraction(-m // 2, 1)
        val = Fraction(-m * (m - 1), math.comb(m, k)) * ek / Fraction(m, 1)
        assert val == Fraction(1, 1)
    print("  Universal k == 2 (mod 4), m = k + 2: x = (1^(m/2), (-1)^(m/2)) gives exact ratio = 1 (verified k=6..58) [PASS]", flush=True)


def verify_single_case(case):
    t0 = time.time()
    k = int(case["k"])
    m = int(case["m"])
    assert 3 <= k < len(DP) and m >= k, f"Invalid cycle parameters k={k}, m={m}"
    D_den = int(case["weight_den"])
    assert D_den > 0
    blocks = case["blocks"]
    terms = case["terms"]
    assert len(terms) > 0

    # Group terms by block_idx and track which indices i are actually used
    terms_by_block = defaultdict(list)
    used_idx_by_block = defaultdict(set)
    for term in terms:
        bi = int(term["block_idx"])
        assert 0 <= bi < len(blocks), f"Invalid block_idx {bi}"
        wn = int(term["weight_num"])
        assert wn > 0, f"Non-positive SOS weight {wn}"
        vs = [(int(idx), int(val)) for idx, val in term["v_sparse"] if int(val) != 0]
        assert len(vs) > 0
        n_reps_bi = len(blocks[bi]["reps"])
        seen_idx = set()
        for idx, _ in vs:
            assert 0 <= idx < n_reps_bi, f"Out-of-range rep index {idx} (len={n_reps_bi})"
            assert idx not in seen_idx, f"Duplicate index {idx} in v_sparse"
            seen_idx.add(idx)
            used_idx_by_block[bi].add(idx)
        terms_by_block[bi].append((wn, vs))

    # Accumulate exact integer coefficients (scaled by D_den) of (eps^0, eps^1, eps^2) for every active no-singleton pattern!
    elim_cache = {}
    pat_cache = {}
    def get_canon(w):
        res = pat_cache.get(w)
        if res is None:
            res = canon_trace_word(w)
            pat_cache[w] = res
        return res

    # poly_acc[pat] = [c0, c1, c2] in integer units (divided by D_den)
    poly_acc = defaultdict(lambda: [0, 0, 0])

    for bi, bcfg in enumerate(blocks):
        if bi not in terms_by_block:
            continue
        B = int(bcfg["B"])
        assert 1 <= B <= m, f"Block B={B} out of bounds for m={m}"
        op_type = bcfg["op_type"]
        assert op_type in ("I", "I+Q", "I-Q", "I-Q2")
        perms, chars = make_and_audit_group(B, bcfg["gspec"], op_type)
        reps = [tuple(int(x) for x in w) for w in bcfg["reps"]]
        for w in reps:
            assert len(w) >= 1, "Degree-0 identity word forbidden (Tr(I)=n grows with t)!"
            assert all(0 <= x < B for x in w)

        # Accumulate exact symmetric Gram weights W[i, j] (i <= j) across all rank-1 terms on block bi!
        # Wait: sum_ell wn_ell * v_i * v_j is symmetric in (i, j); multiplying by (1 if i==j else 2) collapses to i <= j!
        gram_upper = defaultdict(int)
        for wn, vs in terms_by_block[bi]:
            nv = len(vs)
            for a in range(nv):
                ia, va = vs[a]
                gram_upper[(ia, ia)] += wn * va * va
                for b in range(a + 1, nv):
                    ib, vb = vs[b]
                    p_ij = (ia, ib) if ia < ib else (ib, ia)
                    gram_upper[p_ij] += 2 * wn * va * vb

        ff = [math.perm(m - b, B - b) if b <= B else 0 for b in range(B + 1)]
        revs = {i: reps[i][::-1] for i in used_idx_by_block[bi]}
        trans = {i: [tuple(p[x] for x in reps[i]) for p in perms] for i in used_idx_by_block[bi]}

        # Expand ONLY nonzero Gram pairs (i <= j) across (eps^0, eps^1, eps^2)!
        raw_e0 = defaultdict(int)
        raw_e1 = defaultdict(int)
        raw_e2 = defaultdict(int)
        for (i, j), g_wt in gram_upper.items():
            if g_wt == 0:
                continue
            wi_rev = revs[i]
            tj = trans[j]
            for pi_idx, wj_p in enumerate(tj):
                wt = g_wt * chars[pi_idx]
                if op_type == "I":
                    ww = wi_rev + wj_p
                    raw_e0[get_canon(ww)] += wt * ff[len(set(ww))]
                elif op_type == "I+Q":
                    ww0 = wi_rev + wj_p
                    c0 = wt * ff[len(set(ww0))]
                    p0 = get_canon(ww0)
                    raw_e0[p0] += c0
                    raw_e1[p0] -= c0
                    ww1 = wi_rev + (0,) + wj_p
                    raw_e0[get_canon(ww1)] += wt * ff[len(set(ww1))]
                elif op_type == "I-Q":
                    ww0 = wi_rev + wj_p
                    c0 = wt * ff[len(set(ww0))]
                    p0 = get_canon(ww0)
                    raw_e0[p0] += c0
                    raw_e1[p0] += c0
                    ww1 = wi_rev + (0,) + wj_p
                    raw_e0[get_canon(ww1)] -= wt * ff[len(set(ww1))]
                elif op_type == "I-Q2":
                    ww0 = wi_rev + wj_p
                    c0 = wt * ff[len(set(ww0))]
                    p0 = get_canon(ww0)
                    raw_e0[p0] += c0
                    raw_e2[p0] -= c0
                    ww1 = wi_rev + (0,) + wj_p
                    raw_e1[get_canon(ww1)] += 2 * wt * ff[len(set(ww1))]
                    ww2 = wi_rev + (0, 0) + wj_p
                    raw_e0[get_canon(ww2)] -= wt * ff[len(set(ww2))]

        for deg_e, rmap in ((0, raw_e0), (1, raw_e1), (2, raw_e2)):
            for p_raw, coeff in rmap.items():
                if coeff == 0:
                    continue
                for sp, sv in eliminate_singletons(p_raw, m, elim_cache).items():
                    poly_acc[sp][deg_e] += coeff * sv

    # Add -S_k(Q) exact Mobius coefficients (scaled by D_den) on active deg-k patterns,
    # and compute exact untouched remainder rem_ub!
    active_sm_sum = 0
    for p in list(poly_acc.keys()):
        assert len(p) >= 2 and len(p) <= k, f"Unexpected pattern degree {len(p)} for C_{k}({m})"
        if len(p) == k:
            mc = mobius_coeff_of_pattern(p)
            if mc != 0:
                poly_acc[p][0] += (-mc) * D_den
                active_sm_sum += abs(mc) * math.perm(m, len(set(p))) * (m - 1)

    total_sm = S_mult_bound(m, k)
    rem_ub = total_sm - active_sm_sum
    assert rem_ub >= 0

    # Check exact eps = 0 bound!
    ub0_num = rem_ub * D_den
    for p, (a0, a1, a2) in poly_acc.items():
        if a0 == 0:
            continue
        if p == (0, 0):
            ub0_num += a0 * m * (m - 1)
        else:
            ub0_num += abs(a0) * math.perm(m, len(set(p))) * (m - 1)
    m_fall_k = math.perm(m, k)
    ratio_0 = Fraction(ub0_num, m_fall_k * D_den)
    assert ratio_0 < Fraction(1, 1), f"Asymptotic ratio >= 1 on C_{k}({m}): {ratio_0}"
    assert ratio_0 == Fraction(int(case["exact_ratio_num"]), int(case["exact_ratio_den"]))

    # Precompute exact monotone-in-eps upper bound polynomial UB_tilde(eps) = sum_{d=0}^{k+2} C_d * eps^d
    # Wait: every term is either:
    #  - rem_ub * (1 + eps)^{k - 1}
    #  - p == (0,0): (m*(m-1)/D_den) * [a0 + max(a0+a1,0)*eps + max(a1+a2,0)*eps^2 + max(a2,0)*eps^3]
    #  - other p: ((|a0| + |a1|*eps + |a2|*eps^2) / D_den) * (m)_{b(p)} * (m-1) * (1 + eps)^{len(p)-1}
    # Let's collapse into exact integer-scaled polynomial coefficients C_num[deg] (divided by D_den)!
    # Notice C_num[deg] >= 0 for ALL deg >= 1 -> PROVABLY monotonically non-decreasing in eps > 0!
    max_deg = k + 3
    C_num = [0] * (max_deg + 1)
    # 1) rem_ub * D_den * (1 + eps)^{k-1}
    for j in range(k):
        C_num[j] += rem_ub * D_den * math.comb(k - 1, j)
    # 2) active patterns
    for p, (a0, a1, a2) in poly_acc.items():
        if a0 == 0 and a1 == 0 and a2 == 0:
            continue
        if p == (0, 0):
            w00 = m * (m - 1)
            C_num[0] += a0 * w00
            C_num[1] += max(0, a0 + a1) * w00
            C_num[2] += max(0, a1 + a2) * w00
            C_num[3] += max(0, a2) * w00
        else:
            wp = math.perm(m, len(set(p))) * (m - 1)
            dp_1 = len(p) - 1
            aa = (abs(a0), abs(a1), abs(a2))
            for e_i in range(3):
                if aa[e_i] == 0:
                    continue
                for j in range(dp_1 + 1):
                    C_num[e_i + j] += aa[e_i] * wp * math.comb(dp_1, j)
    for deg in range(1, max_deg + 1):
        assert C_num[deg] >= 0, "Monotonicity check failed!"

    # Also precompute lower-order Mobius coefficients for r = 2..k-1
    lower_mob = [(r, math.comb(k, r) * math.perm(m - r, k - r) * S_mult_bound(m, r)) for r in range(2, k)]
    nonsimple_c = m_fall_k * math.comb(k, 2) * (m * m)

    def finite_t_ok(t_val):
        """Exact pure-Fraction check: RHS_tilde(t_val) < (m)_k."""
        mt = m * t_val
        eps = Fraction(1, mt)
        # 1) UB_tilde(eps)
        ub_val = Fraction(0, 1)
        ep = Fraction(1, 1)
        for deg in range(max_deg + 1):
            if C_num[deg] != 0:
                ub_val += Fraction(C_num[deg], D_den) * ep
            ep *= eps
        # 2) r = 0 term: (m)_k * eps^{k-1}
        rhs = ub_val + m_fall_k * (eps ** (k - 1))
        # 3) 2 <= r <= k-1 terms
        one_p_eps = 1 + eps
        for r, coeff_r in lower_mob:
            rhs += coeff_r * (eps ** (k - r)) * (one_p_eps ** (r - 1))
        # 4) non-simple closed rainbow walk error: (m)_k * C(k,2) * m^2 * eps * (1 + eps)
        rhs += nonsimple_c * eps * one_p_eps
        return rhs < m_fall_k

    # Binary search exact sharp minimum t_0!
    lo, hi = 1, 1
    while not finite_t_ok(hi):
        hi *= 2
        assert hi <= 10 ** 12, f"t_0 exceeded 10^12 on C_{k}({m})"
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if finite_t_ok(mid):
            hi = mid
        else:
            lo = mid + 1
    assert finite_t_ok(lo)
    if lo > 1:
        assert not finite_t_ok(lo - 1)
    n0 = m * lo + 1
    print(
        f"  C_{k:2d} (m={m:2d}): exact ratio = {_fmt_frac(ratio_0, 6)} < 1, "
        f"exact t_0 = {lo:,d} (n_0 = {n0:,d}), terms={len(terms)} [PASS] ({time.time()-t0:.2f}s)",
        flush=True,
    )
    return k, m, ratio_0, lo


def main():
    t_start = time.time()
    print("[Zero-Float Exact Verifier: Spectral Mobius + Zero-Sum + MultiDeg PSD (Erdos #811)]", flush=True)
    verify_stage1_finite_operators()
    verify_stage2_diagonal_barriers()

    print("\n[3/3] Exact Zero-Float Verification of All 18 Cycle PSD Certificates", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        data = json.load(f)
    verified = set()
    for case in data["cases"]:
        k, m, _, _ = verify_single_case(case)
        verified.add((k, m))

    # Confirm all 18 expected cycle certificates including complete m >= 2k - 6 closure for 7 <= k <= 14
    expected_pairs = {
        (5, 6), (6, 9), (7, 9), (7, 8), (8, 11), (8, 10), (8, 9),
        (9, 13), (9, 12), (9, 11), (10, 15), (10, 14),
        (11, 17), (11, 16), (12, 19), (12, 18), (13, 20), (14, 22),
    }
    assert verified == expected_pairs, f"Verified set mismatch: {verified} vs {expected_pairs}"
    for k in range(7, 15):
        assert (k, 2 * k - 6) in verified, f"Missing m=2k-6 closure for C_{k}"
    print(f"\nALL 3 STAGES ({len(verified)} EXACT CYCLE PSD THEOREMS + BARRIERS) PASSED (0 floats) in {time.time()-t_start:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
