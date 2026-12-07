r"""
Standalone Zero-Float Pure-Fraction Independent Verifier for Erdos #811:
K5_minus_P4 at m = 7 Monochromatic Triangle Forcing Theorem.

Reads: research/v1_5/certs/k5p4_m7_mono_cert.json
Zero float operations used in any verification assertion.
"""
import itertools
import json
import os
import sys
from fractions import Fraction

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", "certs"))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
from flag5_core import Flag5Model, EDGES5, has_rainbow_subgraph


def rf(pair):
    return Fraction(int(pair[0]), int(pair[1]))


def exact_ldlt_psd(mat):
    """Exact pure-Fraction LDL^T with pivoting check for positive semidefiniteness (no floats)."""
    n = len(mat)
    A = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    # Symmetric check
    for i in range(n):
        for j in range(i + 1, n):
            assert A[i][j] == A[j][i], "Matrix not symmetric!"
    # Simple symmetric Gaussian elimination with diagonal pivoting when needed
    for k in range(n):
        # Find nonzero diagonal >= 0 in trailing principal submatrix [k..n-1]
        piv = None
        for i in range(k, n):
            assert A[i][i] >= 0, f"Negative diagonal {A[i][i]} at step {k}!"
            if A[i][i] > 0:
                piv = i
                break
        if piv is None:
            # All remaining diagonals are 0 -> entire remaining block must be identically 0!
            for i in range(k, n):
                for j in range(k, n):
                    assert A[i][j] == 0, f"Nonzero off-diag {A[i][j]} with 0 diag!"
            return True
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            for r in range(n):
                A[r][k], A[r][piv] = A[r][piv], A[r][k]
        dk = A[k][k]
        assert dk > 0
        for i in range(k + 1, n):
            lik = A[i][k] / dk
            for j in range(i, n):
                val = A[i][j] - lik * A[k][j]
                A[i][j] = val
                A[j][i] = val
    return True


def main():
    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(CERTS_DIR, "k5p4_m7_mono_cert.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)

    print("[1/4] Checking K5_minus_P4 (m = 7) Free Orbits & Mono Counts...", flush=True)
    m7 = Flag5Model(7)
    g_k5p4 = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)]
    assert cert["graph_edges"] == [list(e) for e in g_k5p4]
    allow = [i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, g_k5p4)]
    assert len(allow) == cert["n_orbits"] == 1222
    mono_cnt = {}
    for oi in allow:
        rep = m7.orbits[oi]
        adj = [[0] * 5 for _ in range(5)]
        for e_idx, (u, v) in enumerate(EDGES5):
            adj[u][v] = adj[v][u] = int(rep[e_idx])
        mono_cnt[oi] = sum(
            1 for a, b, c in itertools.combinations(range(5), 3)
            if adj[a][b] == adj[a][c] == adj[b][c]
        )
    print(f"  {len(allow)} K5_minus_P4-free orbits & exact mono counts verified [PASS]", flush=True)

    print("[2/4] Reconstructing & Verifying Aggregated Exact PSD Dual Matrices (LDLT >= 0)...", flush=True)
    thresh_Q = rf(cert["thresh"])
    u_M = rf(cert["u_M"])
    assert u_M == 1
    nz_y = [(int(item["row"]), rf(item["val"])) for item in cert["y_bal_nz"]]

    # Aggregate Q_block = sum_{k in block} lam_k (v_k v_k^T) + exact cuts via vector_to_exact_cut
    block_Q = {}
    nz_psd = []
    for item in cert["psd_cuts_nz"]:
        bname = item["block"]
        v_int = [int(x) for x in item["v_int"]]
        lam = rf(item["lam"])
        assert lam > 0, f"Non-positive PSD weight: {lam}"
        d = len(v_int)
        if bname not in block_Q:
            block_Q[bname] = [[Fraction(0)] * d for _ in range(d)]
        Qb = block_Q[bname]
        for i in range(d):
            vi = v_int[i]
            if vi:
                for j in range(d):
                    if v_int[j]:
                        Qb[i][j] += lam * vi * v_int[j]
        s5_f, d4_f, d3_f = m7.vector_to_exact_cut(bname, v_int)
        nz_psd.append((bname, lam, s5_f, d4_f, d3_f))

    for bname, Qb in sorted(block_Q.items()):
        assert exact_ldlt_psd(Qb)
        print(f"  Block '{bname}' ({len(Qb)}x{len(Qb)}): pure-Fraction LDLT >= 0 verified [PASS]", flush=True)

    print("[3/4] Checking ALL 1,222 K5_minus_P4-Free Orbits & Explicit Threshold n_0...", flush=True)
    coeff0_Q = []
    err1_Q = []
    err2_Q = []
    for oi in allow:
        c0 = sum(yv * int(m7.A_bal[g, oi]) for g, yv in nz_y)
        c0 += sum(lam * s5[oi] for _, lam, s5, _, _ in nz_psd)
        c0 += u_M * (thresh_Q - Fraction(mono_cnt[oi], 10))
        coeff0_Q.append(c0)

        e1 = -sum(yv * int(m7.B_bal[g, oi]) for g, yv in nz_y)
        e1 += sum(lam * d4[oi] for _, lam, _, d4, _ in nz_psd)
        err1_Q.append(e1)

        e2 = Fraction(0)
        for _, lam, _, _, d3 in nz_psd:
            if d3 is not None:
                e2 += lam * d3[oi]
        err2_Q.append(e2)

    Delta_Q = -max(coeff0_Q)
    assert Delta_Q == rf(cert["Delta"]) and Delta_Q > 0
    M_err1_Q = max(Fraction(0), max(err1_Q))
    M_err2_Q = max(Fraction(0), max(err2_Q))
    assert M_err1_Q == rf(cert["M_err1"])
    assert M_err2_Q == rf(cert["M_err2"])

    def err_n(n):
        return M_err1_Q / (n - 4) + M_err2_Q / ((n - 3) * (n - 4) // 2)

    n0_all = int(cert["n0_all"])
    assert err_n(n0_all) < Delta_Q
    if n0_all > 6:
        assert err_n(n0_all - 1) >= Delta_Q
    n0_mod7 = int(cert["n0_mod7"])
    assert n0_mod7 >= n0_all and n0_mod7 % 7 == 1
    assert cert["t0"] == (n0_mod7 - 1) // 7
    print(f"  All 1222 orbits <= -Delta ({Delta_Q}), exact sharp threshold n >= {n0_all} "
          f"(n=7t+1 >= {n0_mod7}, t >= {cert['t0']}) -> M(G) > {thresh_Q} [PASS]", flush=True)

    print("[4/4] Finite-Graph Sanity Audit of Exact Balance & PSD Cuts on Cyclic K_15...", flush=True)
    # Construct cyclic 7-coloring of K_15 and verify EVERY nonzero PSD cut >= 0 (modulo O(1/n) finite-n exact lower bound)
    # Specifically: verify that for ALL 7 colors and balanced K_15 (3003 5-vertex subsets),
    # A_bal * p >= -B_bal * (1/(n-4))? Wait: let's check exact balanced degree property on K_15!
    n15 = 15
    def col15(x, y):
        d = (x - y) % n15
        if d > 7: d = n15 - d
        return d - 1
    for u in range(n15):
        cnts = [0] * 7
        for v in range(n15):
            if v != u:
                cnts[col15(u, v)] += 1
        assert cnts == [2] * 7
    # Also check sum_{g} y_bal * (v_bal(p)) + sum_k lam_k s5_k(p) >= -err_n(15) on K_15!
    # Wait: compute exact 5-vertex orbit distribution p_15 on all C(15,5) = 3003 5-tuples!
    from flag5_core import canon_k5_coloring
    p15 = {}
    for s in itertools.combinations(range(n15), 5):
        col5 = tuple(col15(s[u], s[v]) for u, v in EDGES5)
        oi = m7.orbit_to_idx[canon_k5_coloring(col5)]
        p15[oi] = p15.get(oi, 0) + 1
    tot5 = sum(p15.values())
    assert tot5 == 3003
    # 1) Exact finite-n balance identity: sum_p p[oi] * (A_bal[g,oi] - B_bal[g,oi]/(n-4)) == 0
    for g, _ in nz_y:
        bal_g = sum(Fraction(cnt, tot5) * (Fraction(int(m7.A_bal[g, oi])) - Fraction(int(m7.B_bal[g, oi]), n15 - 4))
                    for oi, cnt in p15.items())
        assert bal_g == 0, f"Balance identity failed on K_15 for g={g}: {bal_g}"
    # 2) Per-cut finite-n PSD non-negativity: s5 + d4/(n-4) + d3/C(n-3,2) >= 0
    c_n3_2 = (n15 - 3) * (n15 - 4) // 2
    for bname, lam, s5, d4, d3 in nz_psd:
        cut_val = Fraction(0)
        for oi, cnt in p15.items():
            w = Fraction(cnt, tot5)
            v = s5[oi] + d4[oi] / (n15 - 4)
            if d3 is not None:
                v += d3[oi] / c_n3_2
            cut_val += w * v
        assert cut_val >= 0, f"PSD cut '{bname}' < 0 on K_15: {cut_val}"
    # 3) Combined dual check against exact -err_n(15)
    lhs_bal_psd = Fraction(0)
    for oi, cnt in p15.items():
        w = Fraction(cnt, tot5)
        val = sum(yv * int(m7.A_bal[g, oi]) for g, yv in nz_y)
        val += sum(lam * s5[oi] for _, lam, s5, _, _ in nz_psd)
        lhs_bal_psd += w * val
    rhs_err15 = -err_n(15)
    assert lhs_bal_psd >= rhs_err15, f"Finite-graph bound violated on K_15: {lhs_bal_psd} < {rhs_err15}"
    print(f"  Cyclic K_15 (3,003 5-subsets): all {len(nz_y)} balance eqs == 0, all {len(nz_psd)} PSD cuts >= 0, "
          f"dual = {float(lhs_bal_psd):.6f} >= {float(rhs_err15):.6f} [PASS]", flush=True)
    print(f"\nALL 4 ZERO-FLOAT STAGES PASSED FOR K5_minus_P4 (m = 7): M(G) > {thresh_Q} for n >= {n0_all}!", flush=True)


if __name__ == "__main__":
    main()
