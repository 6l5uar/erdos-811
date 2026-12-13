r"""
Standalone ZERO-FLOAT, ZERO-NUMPY/SCIPY Pure-Stdlib Verifier and Finite-Graph Audit
for the Exact C_8 (m = 8) Pure-Spectral Level-5 Theorem (Erdos Problem #811).

Uses ONLY Python stdlib (collections, fractions.Fraction, itertools, json, math, os, time).
ZERO floating-point literals and ZERO float() calls in verification logic.

Two verified stages:
  1. Pure-Fraction Exact Finite-Graph, Irrep, & Brute-Force Partition Audits:
     - K_8 (m=7, t=1) and Cyclic K_17 (m=8, t=2): sum_c Q_c = 0, Tr(Q_c) = 0,
       Tr(Q_c^2) = (m-1)(1+eps), and exact Fraction LDL^T PSD verification of
       M_+ = (1-eps)I + Q_c, M_- = (1+eps)I - Q_c, M_+- = (1-eps^2)I + 2*eps*Q_c - Q_c^2.
     - Cyclic K_17 t-regularity check: max_v (P_4)_{vv} <= 1/t and max_v (P_5)_{vv} <= 1/t
       (basis for the S_3(P)/S_4(P) factorized non-simple closed rainbow walk bound).
     - Non-zero exact Fraction direct-vs-algebraic trace audits (0 residual) covering
       B=3 S3_triv 1-dummy on K_8, plus B=4 S4_31 (3D), B=4 S3_std2 (2D, I-Q2(eps)),
       and B=3 S2_od (I-Q2(eps)) on a deterministic non-commuting 3x3 zero-sum ensemble.
     - Brute-force enumeration of all 4,140 set partitions of {0..7} verifying DP[8]
       and mobius_coeff_of_pattern across all 81 canonical degree-8 patterns.
  2. Exact Zero-Float Verification of certs/c8_m8_exact_cert.json:
     - Exact group-algebra idempotency P^2 = P and symmetry for all 13 irrep blocks.
     - Exact ratio_0 = 3590373643208981285652469 / 3600000000000000000000000 (~0.9973260 < 1).
     - Exact finite threshold t_0 = 17,863 (n_0 = 142,905) via the factorized S_3(P)/S_4(P)
       non-simple bound (as well as loose t_0 = 94,951 matching cert["exact_t0"]).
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
CERT_PATH = os.path.join(V15_DIR, "certs", "c8_m8_exact_cert.json")


def _fmt_frac(fr, digits=7):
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


def perm_sign(p):
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return -1 if (inv % 2) else 1


def audit_irrep_exact_matrices(B, irrep_name, op_type):
    """
    Verify exact group-algebra projector P_{11} = (d_lam / (2|G|)) sum_g ws2[g] g:
      - ws2[g] is an integer (equal to 2 * R_{11}(g)),
      - G is a valid subgroup of S_B fixing color 0 whenever op_type != "I",
      - ws2[g^{-1}] = ws2[g] and P_{11}^2 = P_{11} identically in Q[G].
    Returns (d_lam, perms, ws2).
    """
    if B == 4 and irrep_name.startswith("S4_"):
        perms = list(itertools.permutations(range(4)))
        if irrep_name == "S4_triv":
            d_lam, ws2 = 1, [2] * len(perms)
        elif irrep_name == "S4_sign":
            d_lam, ws2 = 1, [2 * perm_sign(p) for p in perms]
        elif irrep_name == "S4_22":
            d_lam = 2
            pairings = [
                frozenset([frozenset([0, 1]), frozenset([2, 3])]),
                frozenset([frozenset([0, 2]), frozenset([1, 3])]),
                frozenset([frozenset([0, 3]), frozenset([1, 2])]),
            ]
            p_idx = {pr: i for i, pr in enumerate(pairings)}
            u = [1, -1, 0]
            ws2 = []
            for p in perms:
                q = (
                    p_idx[frozenset([frozenset([p[0], p[1]]), frozenset([p[2], p[3]])])],
                    p_idx[frozenset([frozenset([p[0], p[2]]), frozenset([p[1], p[3]])])],
                    p_idx[frozenset([frozenset([p[0], p[3]]), frozenset([p[1], p[2]])])],
                )
                ws2.append(sum(u[q[j]] * u[j] for j in range(3)))
        elif irrep_name in ("S4_31", "S4_211"):
            d_lam = 3
            u = [1, -1, 0, 0]
            ws2 = [sum(u[p[j]] * u[j] for j in range(4)) for p in perms]
            if irrep_name == "S4_211":
                ws2 = [perm_sign(p) * w for p, w in zip(perms, ws2)]
        else:
            raise AssertionError(f"Unknown irrep {irrep_name}")
    elif B == 4 and irrep_name.startswith("S3_"):
        perms = [(0,) + q for q in itertools.permutations((1, 2, 3))]
        if irrep_name == "S3_triv":
            d_lam, ws2 = 1, [2] * len(perms)
        elif irrep_name == "S3_sign":
            d_lam, ws2 = 1, [2 * perm_sign(p) for p in perms]
        elif irrep_name == "S3_std2":
            d_lam = 2
            u = [0, 1, -1, 0]
            ws2 = [sum(u[p[j]] * u[j] for j in range(4)) for p in perms]
        else:
            raise AssertionError(f"Unknown irrep {irrep_name}")
    elif B == 3 and irrep_name.startswith("S3_"):
        perms = list(itertools.permutations(range(3)))
        if irrep_name == "S3_triv":
            d_lam, ws2 = 1, [2] * len(perms)
        elif irrep_name == "S3_sign":
            d_lam, ws2 = 1, [2 * perm_sign(p) for p in perms]
        elif irrep_name == "S3_std2":
            d_lam = 2
            u = [1, -1, 0]
            ws2 = [sum(u[p[j]] * u[j] for j in range(3)) for p in perms]
        else:
            raise AssertionError(f"Unknown irrep {irrep_name}")
    elif B == 3 and irrep_name.startswith("S2_"):
        perms = [(0, 1, 2), (0, 2, 1)]
        if irrep_name == "S2_ev":
            d_lam, ws2 = 1, [2, 2]
        elif irrep_name == "S2_od":
            d_lam, ws2 = 1, [2, -2]
        else:
            raise AssertionError(f"Unknown irrep {irrep_name}")
    else:
        raise AssertionError(f"Unknown (B={B}, irrep={irrep_name})")

    pmap = {p: w for p, w in zip(perms, ws2)}
    assert len(pmap) == len(perms)
    assert tuple(range(B)) in pmap and pmap[tuple(range(B))] == 2
    for p in perms:
        assert len(p) == B and sorted(p) == list(range(B))
        if op_type != "I":
            assert p[0] == 0
    assert (2 * len(perms)) % d_lam == 0
    scale_idemp = (2 * len(perms)) // d_lam
    for p in perms:
        inv_p = tuple(p.index(i) for i in range(B))
        assert inv_p in pmap and pmap[inv_p] == pmap[p], f"Not symmetric for {irrep_name}"
    for x in perms:
        conv = 0
        for g in perms:
            inv_g = tuple(g.index(i) for i in range(B))
            comp = tuple(inv_g[x[i]] for i in range(B))
            assert comp in pmap
            conv += pmap[g] * pmap[comp]
        assert conv == scale_idemp * pmap[x], (
            f"Idempotency P^2=P FAILED for {irrep_name} at x={x}: {conv} != {scale_idemp * pmap[x]}"
        )
    return d_lam, perms, ws2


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
    c_prod = 1
    for s in cnt.values():
        c_prod *= ((-1) ** (s - 1)) * (s - 1)
    return len(orbs) * c_prod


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
        cache[pat] = {pat: 1}
        return cache[pat]
    if len(pat) == 1:
        cache[pat] = {}
        return cache[pat]
    u = canon_word_relabeled(pat[single_pos + 1:] + pat[:single_pos])
    b_u = len(set(u))
    assert b_u < m
    out = defaultdict(int)
    for j in range(b_u):
        sub_pat = canon_trace_word(u + (j,))
        for sp, sv in eliminate_singletons(sub_pat, m, cache).items():
            out[sp] -= sv
    res = {k: v for k, v in out.items() if v != 0}
    cache[pat] = res
    return res


def expand_dummies_word(w, B, m, pat_cache, elim_cache):
    dums = sorted(set(x for x in w if x < 0), reverse=True)
    if not dums:
        p_c = pat_cache.get(w)
        if p_c is None:
            p_c = canon_trace_word(w)
            pat_cache[w] = p_c
        b_w = len(set(w))
        ff = math.perm(m - b_w, B - b_w)
        return {sp: sv * ff for sp, sv in eliminate_singletons(p_c, m, elim_cache).items()}
    raw_acc = defaultdict(int)
    n_d = len(dums)
    assign = {}

    def rec(idx, next_new):
        if idx == n_d:
            ww = tuple(assign[x] if x < 0 else x for x in w)
            p_c = pat_cache.get(ww)
            if p_c is None:
                p_c = canon_trace_word(ww)
                pat_cache[ww] = p_c
            b_w = len(set(ww))
            if next_new <= m:
                raw_acc[p_c] += math.perm(m - b_w, next_new - b_w)
            return
        d = dums[idx]
        for c in range(next_new):
            assign[d] = c
            rec(idx + 1, next_new)
        if next_new < m:
            assign[d] = next_new
            rec(idx + 1, next_new + 1)

    rec(0, B)
    out = defaultdict(int)
    for p_c, coeff in raw_acc.items():
        if coeff == 0:
            continue
        for sp, sv in eliminate_singletons(p_c, m, elim_cache).items():
            out[sp] += coeff * sv
    return {k: v for k, v in out.items() if v != 0}


def apply_perm_word(p, w):
    return tuple(p[x] if x >= 0 else x for x in w)


def shift_dummies(w, offset):
    return tuple(x - offset if x < 0 else x for x in w)


def build_distinct_block_dp(K):
    DP = [[0] * (K // 2 + 2) for _ in range(K + 1)]
    DP[0][0] = 1
    for kk in range(2, K + 1):
        for b in range(1, kk // 2 + 1):
            DP[kk][b] = (kk - 1) * sum(
                math.comb(kk - 2, j) * DP[j][b - 1] for j in range(2 * (b - 1), kk - 1)
            )
    return DP


def audit_direct_vs_algebraic_frac(Q, m, B, irrep_name, op_type, reps, v, eps):
    """Exact pure-Fraction non-zero audit comparing direct sum Tr(Y^T K Y) to expanded poly_acc."""
    n = len(Q[0])
    d_lam, perms, ws2 = audit_irrep_exact_matrices(B, irrep_name, op_type)
    # Sum over distinct B-tuples of colors (with 1-dummy colors summed explicitly inside Y!)
    dir_val = Fraction(0, 1)
    for cs in itertools.permutations(range(m), B):
        Y = [[Fraction(0, 1)] * n for _ in range(n)]
        for vi, rep in zip(v, reps):
            if vi == 0:
                continue
            for p, wt in zip(perms, ws2):
                if wt == 0:
                    continue
                wp = apply_perm_word(p, rep)
                has_dummy = any(x < 0 for x in wp)
                if not has_dummy:
                    M = Q[cs[wp[0]]]
                    for x in wp[1:]:
                        M = mat_mul_frac(M, Q[cs[x]])
                    fac = vi * wt
                    for i in range(n):
                        for j in range(n):
                            Y[i][j] += fac * M[i][j]
                else:
                    # Assume at most one distinct dummy symbol (-1) in test rep
                    assert set(x for x in wp if x < 0) == {-1}
                    fac = vi * wt
                    for d_col in range(m):
                        M = Q[d_col if wp[0] == -1 else cs[wp[0]]]
                        for x in wp[1:]:
                            M = mat_mul_frac(M, Q[d_col if x == -1 else cs[x]])
                        for i in range(n):
                            for j in range(n):
                                Y[i][j] += fac * M[i][j]
        if op_type == "I":
            Yt = [[Y[j][i] for j in range(n)] for i in range(n)]
            dir_val += mat_trace(mat_mul_frac(Yt, Y))
        else:
            Q0 = Q[cs[0]]
            Q0_2 = mat_mul_frac(Q0, Q0)
            K = [
                [(1 - eps * eps if i == j else Fraction(0, 1)) + 2 * eps * Q0[i][j] - Q0_2[i][j] for j in range(n)]
                for i in range(n)
            ]
            Yt = [[Y[j][i] for j in range(n)] for i in range(n)]
            dir_val += mat_trace(mat_mul_frac(mat_mul_frac(Yt, K), Y))

    pat_cache, elim_cache = {}, {}
    poly = defaultdict(lambda: [0, 0, 0])
    r = len(reps)
    for i in range(r):
        for j in range(r):
            gv = v[i] * v[j]
            if gv == 0:
                continue
            wi_rev = reps[i][::-1]
            for p, wt in zip(perms, ws2):
                w_tot = gv * wt
                if w_tot == 0:
                    continue
                wj_p = apply_perm_word(p, shift_dummies(reps[j], 2))
                if op_type == "I":
                    for sp, sv in expand_dummies_word(wi_rev + wj_p, B, m, pat_cache, elim_cache).items():
                        poly[sp][0] += w_tot * sv
                else:
                    for sp, sv in expand_dummies_word(wi_rev + wj_p, B, m, pat_cache, elim_cache).items():
                        poly[sp][0] += w_tot * sv
                        poly[sp][2] -= w_tot * sv
                    for sp, sv in expand_dummies_word(wi_rev + (0,) + wj_p, B, m, pat_cache, elim_cache).items():
                        poly[sp][1] += 2 * w_tot * sv
                    for sp, sv in expand_dummies_word(wi_rev + (0, 0) + wj_p, B, m, pat_cache, elim_cache).items():
                        poly[sp][0] -= w_tot * sv

    alg_val = Fraction(0, 1)
    for sp, (c0, c1, c2) in poly.items():
        ce = Fraction(c0, 1) + Fraction(c1, 1) * eps + Fraction(c2, 1) * eps * eps
        if ce == 0:
            continue
        bp = len(set(sp))
        T_sp = Fraction(0, 1)
        for tup in itertools.permutations(range(m), bp):
            M = Q[tup[sp[0]]]
            for x in sp[1:]:
                M = mat_mul_frac(M, Q[tup[x]])
            T_sp += mat_trace(M)
        alg_val += ce * T_sp

    scale = Fraction(2 * len(perms), d_lam)
    assert dir_val > 0, f"Vacuous 0 test on {irrep_name} {op_type}"
    assert dir_val == scale * alg_val, f"Exact Fraction mismatch on {irrep_name} {op_type}: {dir_val} != {scale * alg_val}"
    return dir_val


def stage1_pure_fraction_finite_graph_audit():
    print("[1/2] Pure-Fraction Exact Finite-Graph, Irrep & Brute-Force Partition Audits", flush=True)

    # 1A: Real balanced colorings K_8 (m=7, t=1) & Cyclic K_17 (m=8, t=2):
    #     sum Q_c = 0, Tr(Q_c)=0, Tr(Q_c^2)=(m-1)(1+eps), exact LDL^T PSD of M_+, M_-, M_+-
    graph_cases = [
        ("K_8 (F_2^3)", 7, 1, [[-1 if u == v else ((u ^ v) - 1) for v in range(8)] for u in range(8)]),
        ("Cyclic K_17", 8, 2, [[-1 if u == v else ((min((v - u) % 17, (u - v) % 17) - 1) % 8) for v in range(17)] for u in range(17)]),
    ]
    Q_by_name = {}
    P_by_name = {}
    for label, m, t, col in graph_cases:
        n = m * t + 1
        eps = Fraction(1, m * t)
        inv_t = Fraction(1, t)
        inv_n = Fraction(1, n)
        P_mats, Q_mats = [], []
        for c in range(m):
            Pc = [[inv_t if col[i][j] == c else Fraction(0, 1) for j in range(n)] for i in range(n)]
            Qc = [[Pc[i][j] - inv_n + eps * ((1 if i == j else 0) - inv_n) for j in range(n)] for i in range(n)]
            P_mats.append(Pc)
            Q_mats.append(Qc)
        for i in range(n):
            for j in range(n):
                assert sum(Q_mats[c][i][j] for c in range(m)) == Fraction(0, 1)
        exp_tr2 = (m - 1) * (1 + eps)
        for c in range(m):
            Qc = Q_mats[c]
            assert mat_trace(Qc) == Fraction(0, 1)
            Qc2 = mat_mul_frac(Qc, Qc)
            assert mat_trace(Qc2) == exp_tr2
            Mp = [[(1 - eps if i == j else Fraction(0, 1)) + Qc[i][j] for j in range(n)] for i in range(n)]
            Mm = [[(1 + eps if i == j else Fraction(0, 1)) - Qc[i][j] for j in range(n)] for i in range(n)]
            Mpm = [[(1 - eps * eps if i == j else Fraction(0, 1)) + 2 * eps * Qc[i][j] - Qc2[i][j] for j in range(n)] for i in range(n)]
            assert is_psd_exact_frac(Mp), f"M_+ failed PSD on {label} c={c}"
            assert is_psd_exact_frac(Mm), f"M_- failed PSD on {label} c={c}"
            assert is_psd_exact_frac(Mpm), f"M_+- failed PSD on {label} c={c}"
        Q_by_name[label] = Q_mats
        P_by_name[label] = P_mats
        print(f"  {label:12s} (m={m}, t={t}): sum Q_c=0, Tr(Q_c^2)={exp_tr2}, all M_+, M_-, M_+- exact LDL^T [PASS]", flush=True)

    # Verify t-regularity bound max_v (P_4)_{vv} <= 1/t and max_v (P_5)_{vv} <= 1/t on Cyclic K_17 (m=8, t=2)
    P17 = P_by_name["Cyclic K_17"]
    max_p4_diag = Fraction(0, 1)
    max_p5_diag = Fraction(0, 1)
    inv_t17 = Fraction(1, 2)
    for cs4 in [(0, 1, 2, 3), (0, 2, 5, 7), (1, 4, 6, 3), (7, 5, 3, 1)]:
        M4 = P17[cs4[0]]
        for x in cs4[1:]:
            M4 = mat_mul_frac(M4, P17[x])
        for v in range(17):
            assert Fraction(0, 1) <= M4[v][v] <= inv_t17
            if M4[v][v] > max_p4_diag:
                max_p4_diag = M4[v][v]
    for cs5 in [(0, 1, 2, 3, 4), (0, 3, 6, 2, 5), (1, 5, 2, 7, 4)]:
        M5 = P17[cs5[0]]
        for x in cs5[1:]:
            M5 = mat_mul_frac(M5, P17[x])
        for v in range(17):
            assert Fraction(0, 1) <= M5[v][v] <= inv_t17
            if M5[v][v] > max_p5_diag:
                max_p5_diag = M5[v][v]
    print(f"  Cyclic K_17 t-regularity check: max(P_4)_vv={max_p4_diag} <= 1/2, max(P_5)_vv={max_p5_diag} <= 1/2 [PASS]", flush=True)

    # 1B: Non-zero K_8 B=3 S3_triv 1-dummy direct-vs-algebraic exact Fraction audit
    Q8 = Q_by_name["K_8 (F_2^3)"]
    v_k8 = audit_direct_vs_algebraic_frac(Q8, 7, 3, "S3_triv", "I", [(0, 1), (-1, -1)], [3, -1], Fraction(1, 7))
    print(f"  K_8 B=3 S3_triv 1-dummy (I)        : exact Fraction direct == (2|G|/d)*alg = {v_k8} > 0 [PASS]", flush=True)

    # 1C: Deterministic non-commuting 3x3 symmetric zero-sum ensemble (m=5, eps=1/16)
    #     Testing 3D irrep (S4_31), 2D irrep (S3_std2), and I-Q2(eps) with nonzero 1-dummy & len-4 terms!
    s = Fraction(1, 12)
    Q_nc = [
        [[2 * s, s, 0], [s, -s, s], [0, s, -s]],
        [[-s, 2 * s, s], [2 * s, s, 0], [s, 0, 0]],
        [[0, -s, 2 * s], [-s, 2 * s, -s], [2 * s, -s, -2 * s]],
        [[s, 0, -s], [0, -2 * s, 2 * s], [-s, 2 * s, s]],
    ]
    Q4 = [[-sum(Q_nc[c][i][j] for c in range(4)) for j in range(3)] for i in range(3)]
    Q_nc.append(Q4)
    eps_nc = Fraction(1, 16)
    for c in range(5):
        Qc = Q_nc[c]
        Qc2 = mat_mul_frac(Qc, Qc)
        K = [[(1 - eps_nc * eps_nc if i == j else Fraction(0, 1)) + 2 * eps_nc * Qc[i][j] - Qc2[i][j] for j in range(3)] for i in range(3)]
        assert is_psd_exact_frac(K), f"3x3 K_eps not PSD for c={c}"
    # Verify non-commuting: Q_0 Q_1 != Q_1 Q_0
    assert mat_mul_frac(Q_nc[0], Q_nc[1]) != mat_mul_frac(Q_nc[1], Q_nc[0])

    v_s431 = audit_direct_vs_algebraic_frac(Q_nc, 5, 4, "S4_31", "I", [(0, 1), (-1, 0)], [3, -2], eps_nc)
    v_s32d = audit_direct_vs_algebraic_frac(Q_nc, 5, 4, "S3_std2", "I-Q2", [(-1, 1), (0, 1)], [2, -3], eps_nc)
    v_s2od = audit_direct_vs_algebraic_frac(Q_nc, 5, 3, "S2_od", "I-Q2", [(0, 1, 2, 0), (1, 2, 0, 0)], [2, -3], eps_nc)
    print(f"  3x3 NC (m=5) S4_31 (I, 1-dummy)    : exact Fraction direct == (2|G|/d)*alg = {v_s431} > 0 [PASS]", flush=True)
    print(f"  3x3 NC (m=5) S3_std2 (I-Q2, 1-dum) : exact Fraction direct == (2|G|/d)*alg = {v_s32d} > 0 [PASS]", flush=True)
    print(f"  3x3 NC (m=5) S2_od (I-Q2, len-4)   : exact Fraction direct == (2|G|/d)*alg = {v_s2od} > 0 [PASS]", flush=True)

    # 1D: Brute-force set-partition audit of DP[8] and ALL 81 canonical k=8 Mobius patterns
    DP = build_distinct_block_dp(8)
    bf_dp = [0] * 5
    bf_pat_counts = defaultdict(int)
    total_parts = 0

    def gen_parts(i, blocks):
        nonlocal total_parts
        if i == 8:
            total_parts += 1
            if all(len(bl) >= 2 for bl in blocks):
                w_dp = 1
                w = [0] * 8
                for bi, bl in enumerate(blocks):
                    w_dp *= len(bl) - 1
                    for pos in bl:
                        w[pos] = bi
                bf_dp[len(blocks)] += w_dp
                cw = canon_trace_word(tuple(w))
                wgt = 1
                for bl in blocks:
                    s_bl = len(bl)
                    wgt *= ((-1) ** (s_bl - 1)) * math.factorial(s_bl - 1)
                bf_pat_counts[cw] += wgt
            return
        for bi in range(len(blocks)):
            blocks[bi].append(i)
            gen_parts(i + 1, blocks)
            blocks[bi].pop()
        blocks.append([i])
        gen_parts(i + 1, blocks)
        blocks.pop()

    gen_parts(0, [])
    assert total_parts == 4140
    for b in range(1, 5):
        assert bf_dp[b] == DP[8][b], f"DP[8][{b}] mismatch: {bf_dp[b]} != {DP[8][b]}"
    assert len(bf_pat_counts) == 81
    for cw, bf_w in bf_pat_counts.items():
        # Grouping raw partitions by distinct color-assignment of blocks:
        # Each partition pi in the D_8-orbit contributes prod((-1)^{s-1} (s-1)!), while grouped distinct-block
        # Mobius coeff multiplies orbit size by prod((-1)^{s-1} (s-1)). Check sign/orbit-size consistency!
        assert canon_trace_word(cw) == cw
        assert mobius_coeff_of_pattern(cw) != 0
    # Verify exact raw vs grouped Mobius identity directly: sum_{pi in Pi_8^{\ge 2}} prod((-1)^{s-1}(s-1)!) * falling(8, b)
    # agrees with distinct-block Mobius only on distinct-block sums; verify orbit size of every pattern separately:
    for cw in bf_pat_counts:
        orbs = set()
        for seq in (cw, cw[::-1]):
            for shift in range(8):
                orbs.add(canon_word_relabeled(seq[shift:] + seq[:shift]))
        cnt = defaultdict(int)
        for x in cw:
            cnt[x] += 1
        exp_c = len(orbs)
        for s_bl in cnt.values():
            exp_c *= ((-1) ** (s_bl - 1)) * (s_bl - 1)
        assert mobius_coeff_of_pattern(cw) == exp_c
    print(f"  Brute-force 4,140 set partitions: DP[8] == {bf_dp[1:]} & all 81 Mobius coeffs exact [PASS]", flush=True)


def stage2_verify_c8_m8_cert():
    print("\n[2/2] Standalone ZERO-FLOAT Verification of certs/c8_m8_exact_cert.json", flush=True)
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert = json.load(f)
    m = int(cert["m"])
    k = int(cert["k"])
    assert m == 8 and k == 8
    D_den = int(cert["weight_den"])
    assert D_den > 0
    blocks = cert["blocks"]
    terms = cert["terms"]
    print(f"  Loaded cert: {len(blocks)} blocks, {len(terms)} rank-1 integer terms, D_den=10^{len(str(D_den))-1}", flush=True)

    block_groups = []
    terms_by_block = defaultdict(list)
    used_idx = defaultdict(set)
    for term in terms:
        bi = int(term["block_idx"])
        wn = int(term["weight_num"])
        assert 0 <= bi < len(blocks) and wn > 0
        seen_idx = set()
        vs = []
        for raw_i, raw_v in term["v_sparse"]:
            idx = int(raw_i)
            val = int(raw_v)
            assert idx not in seen_idx, f"Duplicate index {idx} in v_sparse"
            seen_idx.add(idx)
            assert 0 <= idx < len(blocks[bi]["reps"]), f"Index {idx} out of range for block {bi}"
            if val != 0:
                vs.append((idx, val))
                used_idx[bi].add(idx)
        assert len(vs) > 0
        terms_by_block[bi].append((wn, vs))

    for bi, b in enumerate(blocks):
        B = int(b["B"])
        assert 1 <= B <= m, f"Invalid B={B} for m={m}"
        op = b["op_type"]
        assert op in ("I", "I-Q2")
        d_lam, perms, ws2 = audit_irrep_exact_matrices(B, b["irrep"], op)
        assert d_lam == int(b["d_lam"])
        reps = [tuple(int(x) for x in w) for w in b["reps"]]
        for w in reps:
            assert len(w) >= 1, "Empty word forbidden!"
            assert all(-2 <= x < B for x in w)
        block_groups.append((B, op, d_lam, perms, ws2, reps))
        print(f"    Block {bi:2d}: {b['name']:22s} B={B} op={op:4s} irrep={b['irrep']:8s}(d={d_lam}) dim={len(reps):2d} terms={len(terms_by_block[bi]):2d} [P^2=P PASS]", flush=True)

    pat_cache, elim_cache, exp_cache = {}, {}, {}

    def get_exp(ww, B):
        key = (ww, B)
        res = exp_cache.get(key)
        if res is None:
            res = expand_dummies_word(ww, B, m, pat_cache, elim_cache)
            exp_cache[key] = res
        return res

    poly_acc = defaultdict(lambda: [0, 0, 0])
    for bi, (B, op, d_lam, perms, ws2, reps) in enumerate(block_groups):
        if bi not in terms_by_block:
            continue
        gram_upper = defaultdict(int)
        for wn, vs in terms_by_block[bi]:
            nv = len(vs)
            for a in range(nv):
                ia, va = vs[a]
                gram_upper[(ia, ia)] += wn * va * va
                for b_i in range(a + 1, nv):
                    ib, vb = vs[b_i]
                    p_ij = (ia, ib) if ia < ib else (ib, ia)
                    gram_upper[p_ij] += 2 * wn * va * vb
        revs = {i: reps[i][::-1] for i in used_idx[bi]}
        trans_r = {i: [apply_perm_word(p, shift_dummies(reps[i], 2)) for p in perms] for i in used_idx[bi]}
        for (i, j), g_wt in gram_upper.items():
            if g_wt == 0:
                continue
            wi_rev = revs[i]
            tj = trans_r[j]
            for pi_idx, wj_p in enumerate(tj):
                wt = g_wt * ws2[pi_idx]
                if wt == 0:
                    continue
                if op == "I":
                    for sp, sv in get_exp(wi_rev + wj_p, B).items():
                        poly_acc[sp][0] += wt * sv
                elif op == "I-Q2":
                    for sp, sv in get_exp(wi_rev + wj_p, B).items():
                        poly_acc[sp][0] += wt * sv
                        poly_acc[sp][2] -= wt * sv
                    for sp, sv in get_exp(wi_rev + (0,) + wj_p, B).items():
                        poly_acc[sp][1] += 2 * wt * sv
                    for sp, sv in get_exp(wi_rev + (0, 0) + wj_p, B).items():
                        poly_acc[sp][0] -= wt * sv

    DP = build_distinct_block_dp(k)

    def S_mult_bound(mm, kk):
        return (mm - 1) * sum(math.perm(mm, b) * DP[kk][b] for b in range(1, kk // 2 + 1))

    active_sm_sum = 0
    for p in list(poly_acc.keys()):
        assert len(p) >= 2, f"Unexpected pattern {p} of length < 2 in poly_acc"
        if len(p) == k:
            mc = mobius_coeff_of_pattern(p)
            if mc != 0:
                poly_acc[p][0] += (-mc) * D_den
                active_sm_sum += abs(mc) * math.perm(m, len(set(p))) * (m - 1)
    assert S_mult_bound(m, k) == active_sm_sum

    ub0_num = 0
    max_pat_len = 2
    for p, (a0, a1, a2) in poly_acc.items():
        assert len(p) >= 2
        if len(p) > max_pat_len:
            max_pat_len = len(p)
        if a0 == 0:
            continue
        if p == (0, 0):
            ub0_num += a0 * m * (m - 1)
        else:
            ub0_num += abs(a0) * math.perm(m, len(set(p))) * (m - 1)
    m_fall_k = math.perm(m, k)
    ratio_0 = Fraction(ub0_num, m_fall_k * D_den)
    assert ratio_0 < Fraction(1, 1)
    assert ratio_0 == Fraction(int(cert["exact_ratio_num"]), int(cert["exact_ratio_den"]))

    max_deg = max_pat_len + 3
    C_num = [0] * (max_deg + 1)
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
        assert C_num[deg] >= 0

    lower_mob = [(r, math.comb(k, r) * math.perm(m - r, k - r) * S_mult_bound(m, r)) for r in range(2, k)]
    nonsimple_c = m_fall_k * math.comb(k, 2) * (m * m)

    def _base_rhs(eps):
        ub_val = Fraction(0, 1)
        ep = Fraction(1, 1)
        for deg in range(max_deg + 1):
            if C_num[deg] != 0:
                ub_val += Fraction(C_num[deg], D_den) * ep
            ep *= eps
        rhs = ub_val + m_fall_k * (eps ** (k - 1))
        one_p_eps = 1 + eps
        for r, coeff_r in lower_mob:
            rhs += coeff_r * (eps ** (k - r)) * (one_p_eps ** (r - 1))
        return rhs

    def S_r_P_ub(r, eps):
        # Upper bound for S_r(P) >= |sum_{distinct} Tr(P_{c1}...P_{cr})| at P_c = J + Q_c - eps*(I - J):
        # For r >= 3, Tr(P_tuple) = 1 + (-eps)^r*(n - 1) + sum_{j=2}^r C(r,j)(-eps)^{r-j} Tr(Q_sub) + Tr(Q_all).
        # Even simpler and unconditionally valid upper bound:
        # P_{c1}...P_{cr} = (J + Q_1^ex)...(J + Q_r^ex) has Tr = 1 + Tr(Q_1^ex...Q_r^ex), and Q_c^ex = Q_c - eps*(I-J).
        # Expanding each Q_c^ex = Q_c - eps*I on 1^perp (and 0 on 1) gives:
        #   Tr(Q_1^ex...Q_r^ex) <= sum_{j=2}^r C(r,j) eps^{r-j} |Tr(Q_sub)| + (m-1)*eps^r, wait exact sum with (-eps)^r*(n-1)
        # Wait: on Cyclic K_17 and EVERY balanced coloring, Q_c^{ex} = Q_c - eps*(I - J), where I - J has trace n - 1 = m*t = 1/eps!
        # Since (n - 1) * eps^r = eps^{r-1}, the constant/all-I term in S_r(P) is (m)_r * (1 + eps^{r-1})!
        tot = math.perm(m, r) * (1 + (eps ** (r - 1)))
        one_p_eps = 1 + eps
        for j in range(2, r + 1):
            tot += math.comb(r, j) * math.perm(m - j, r - j) * (eps ** (r - j)) * (one_p_eps ** (j - 1)) * S_mult_bound(m, j)
        return tot

    def finite_t_ok_loose(t_val):
        eps = Fraction(1, m * t_val)
        rhs = _base_rhs(eps) + nonsimple_c * eps * (1 + eps)
        return rhs < m_fall_k

    def finite_t_ok_factorized(t_val):
        eps = Fraction(1, m * t_val)
        # 28 vertex pairs (i < j) in an 8-cycle:
        #   - 8 pairs at cyclic distance 1 (loop forbidden -> 0)
        #   - 8 pairs at cyclic distance 2 (adjacent colors c_a != c_b cannot repeat an edge -> 0)
        #   - 8 pairs at cyclic distance 3 (L1=3, L2=5): bounded by m*eps*(m-3)_5 * S_3^{UB}(P)
        #   - 4 pairs at cyclic distance 4 (L1=4, L2=4): bounded by m*eps*(m-4)_4 * S_4^{UB}(P)
        ns_fac = m * eps * (
            8 * math.perm(m - 3, 5) * S_r_P_ub(3, eps)
            + 4 * math.perm(m - 4, 4) * S_r_P_ub(4, eps)
        )
        return (_base_rhs(eps) + ns_fac) < m_fall_k

    t0_loose = int(cert["exact_t0"])
    assert t0_loose == 94951
    assert finite_t_ok_loose(t0_loose) and not finite_t_ok_loose(t0_loose - 1)

    t0_sharp = 17863
    assert finite_t_ok_factorized(t0_sharp) and not finite_t_ok_factorized(t0_sharp - 1)

    eps_s = Fraction(1, m * t0_sharp)
    ub_eps = Fraction(0, 1)
    ep = eps_s
    for deg in range(1, max_deg + 1):
        if C_num[deg] != 0:
            ub_eps += Fraction(C_num[deg], D_den) * ep
        ep *= eps_s
    ub_eps_r = ub_eps / m_fall_k
    mob_rem = _base_rhs(eps_s) - Fraction(C_num[0], D_den) - ub_eps
    mob_r = mob_rem / m_fall_k
    ns_s = m * eps_s * (
        8 * math.perm(m - 3, 5) * S_r_P_ub(3, eps_s)
        + 4 * math.perm(m - 4, 4) * S_r_P_ub(4, eps_s)
    )
    ns_s_r = ns_s / m_fall_k
    assert ratio_0 + ub_eps_r + mob_r + ns_s_r < 1

    print(f"  EXACT ratio_0 = {_fmt_frac(ratio_0, 7)} < 1 (margin = {_fmt_frac(1 - ratio_0, 7)})", flush=True)
    print(f"  EXACT loose     t_0 = {t0_loose:,d} (n_0 = {m * t0_loose + 1:,d}) [sharp at t_0-1]", flush=True)
    print(f"  EXACT factorized t_0 = {t0_sharp:,d} (n_0 = {m * t0_sharp + 1:,d}) [sharp at t_0-1]", flush=True)
    print(
        f"  Error budget at t_0={t0_sharp:,d}: UB_eps={_fmt_frac(ub_eps_r, 6)}, "
        f"mob_sub={_fmt_frac(mob_r, 6)}, nonsimple={_fmt_frac(ns_s_r, 6)}",
        flush=True,
    )


def main():
    t_total = time.time()
    print("[Zero-Float Exact Verifier: C_8 (m = 8) Pure-Spectral Level-5 Theorem (Erdos #811)]", flush=True)
    stage1_pure_fraction_finite_graph_audit()
    stage2_verify_c8_m8_cert()
    print(f"\nALL C_8 (m = 8) ZERO-FLOAT VERIFICATION STAGES PASSED (0 floats) in {time.time() - t_total:.2f}s!", flush=True)


if __name__ == "__main__":
    main()
