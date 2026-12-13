r"""
Step 2: Cross-Perspective Frontier Probes for Erdős Problem #811:
  - Part A: Exact Abelian Z_5 x Z_5 (K_25, sanity) & Z_7 x Z_7 (K_49, t=8) Class A (m=6) Bitmask MRV
  - Part B: C_12 (m=19) & C_11 (m=17) Spectral/Combinatorial m = 2k - 5 Frontier Inspection
  - Part C: Non-Abelian Cayley & Frobenius (D_22, D_36, S_3 x S_3, Z_19 rtimes Z_3) Negative Hunt
            across ALL open e(G) = 7 targets (K_4, C_6, K_2+I_3, K_5-P_4, Core6_*, C_7).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import math
import random
import sys
import time

PROBES_DIR = os.path.dirname(os.path.abspath(__file__))
V15_DIR = os.path.abspath(os.path.join(PROBES_DIR, ".."))
RESEARCH_DIR = os.path.abspath(os.path.join(V15_DIR, ".."))
VERIFIERS_DIR = os.path.join(V15_DIR, "verifiers")
for p in (PROBES_DIR, RESEARCH_DIR, VERIFIERS_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from verify_2k3_bowtie_breakthroughs import FORB_FA, CORE7
from probe_classA_k25_k37_equivariant import has_rainbow_sub_2k3_bowtie
from probe_k25_equivariant_bitmask import compute_forb_tools
from verify_ck_spectral_mobius_exact import (
    build_distinct_block_dp, build_balanced_sos_dp, S_mult_bound
)
from verify_ck_2k4_complete_and_percolor_exact import per_color_ball_bound


# =====================================================================
# Part A: Exact Z_p x Z_p (K_25, K_49) Class A (m = 6) Bitmask MRV
# =====================================================================

def solve_zp2_class_a(p, forb_list, label, time_limit=45.0, node_limit=4_000_000):
    t0 = time.time()
    n = p * p
    assert (n - 1) % 12 == 0
    half = (n - 1) // 2
    k_per_col = half // 6

    _, forb_mask, _, color_reps = compute_forb_tools(forb_list)

    # Map Z_p x Z_p \ {(0,0)} into 0..half-1 antipodal pairs
    elems = [(a, b) for a in range(p) for b in range(p)]
    pairs = []
    elem_to_pid = {}
    for a, b in elems:
        if (a, b) == (0, 0) or (a, b) in elem_to_pid:
            continue
        na, nb = (-a) % p, (-b) % p
        pid = len(pairs)
        pairs.append(((a, b), (na, nb)))
        elem_to_pid[(a, b)] = elem_to_pid[(na, nb)] = pid
    assert len(pairs) == half

    diff_tris = set()
    nz = [x for x in elems if x != (0, 0)]
    for i in range(len(nz)):
        x1, y1 = nz[i]
        for j in range(i + 1, len(nz)):
            x2, y2 = nz[j]
            dx, dy = (x2 - x1) % p, (y2 - y1) % p
            if (dx, dy) == (0, 0):
                continue
            d1, d2, d3 = sorted((elem_to_pid[(x1, y1)], elem_to_pid[(x2, y2)], elem_to_pid[(dx, dy)]))
            if d1 != d2 and d2 != d3:
                diff_tris.add((d1, d2, d3))
    diff_tris = sorted(diff_tris)

    tri_adj = [[] for _ in range(half)]
    for d1, d2, d3 in diff_tris:
        tri_adj[d1].append((d2, d3))
        tri_adj[d2].append((d1, d3))
        tri_adj[d3].append((d1, d2))

    total_nodes = 0
    timed_out = False
    budget_per_rep = time_limit / max(1, len(color_reps))

    for rep_c in color_reps:
        t_rep = time.time()
        col = [-1] * half
        allowed = [63] * half
        rem = [k_per_col] * 6
        trail = []

        def set_pair(pid, c):
            if not ((allowed[pid] >> c) & 1) or rem[c] <= 0:
                return False
            col[pid] = c
            rem[c] -= 1
            trail.append(("P", pid, c))
            if rem[c] == 0:
                clear_bit = ~(1 << c)
                for x in range(half):
                    if col[x] == -1 and (allowed[x] & (1 << c)):
                        trail.append(("M", x, allowed[x]))
                        allowed[x] &= clear_bit
                        if allowed[x] == 0:
                            return False
            for q, r in tri_adj[pid]:
                cq, cr = col[q], col[r]
                if cq != -1 and cr != -1:
                    if (forb_mask[c][cq] >> cr) & 1:
                        return False
                elif cq != -1:
                    fm = forb_mask[c][cq]
                    if allowed[r] & fm:
                        trail.append(("M", r, allowed[r]))
                        allowed[r] &= ~fm
                        if allowed[r] == 0:
                            return False
                elif cr != -1:
                    fm = forb_mask[c][cr]
                    if allowed[q] & fm:
                        trail.append(("M", q, allowed[q]))
                        allowed[q] &= ~fm
                        if allowed[q] == 0:
                            return False
            for cc in range(6):
                need = rem[cc]
                if need > 0:
                    bit = 1 << cc
                    avail = 0
                    for x in range(half):
                        if col[x] == -1 and (allowed[x] & bit):
                            avail += 1
                    if avail < need:
                        return False
            return True

        def undo(mark):
            while len(trail) > mark:
                item = trail.pop()
                if item[0] == "P":
                    _, pid, c = item
                    col[pid] = -1
                    rem[c] += 1
                else:
                    _, x, oldm = item
                    allowed[x] = oldm

        if not set_pair(0, rep_c):
            continue

        sol = None

        def bt():
            nonlocal total_nodes, timed_out, sol
            total_nodes += 1
            if (total_nodes & 1023) == 0:
                if time.time() - t_rep > budget_per_rep or total_nodes >= node_limit:
                    timed_out = True
                    return False
            best_p = -1
            best_cnt = 10
            for x in range(half):
                if col[x] == -1:
                    cnt = allowed[x].bit_count()
                    if cnt == 0:
                        return False
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_p = x
                        if cnt == 1:
                            break
            if best_p == -1:
                sol = col[:]
                return True
            m = allowed[best_p]
            while m:
                lb = m & -m
                c = lb.bit_length() - 1
                m ^= lb
                mark = len(trail)
                if set_pair(best_p, c) and bt():
                    return True
                undo(mark)
                if timed_out:
                    return False
            return False

        if bt() and sol is not None:
            dt = time.time() - t0
            print(f"  [Z_{p}^2 (K_{n}) | {label}] *** SAT FOUND in {dt:.3f}s ({total_nodes} nodes)!! ***", flush=True)
            adj = [[-1] * n for _ in range(n)]
            for u, (xu, yu) in enumerate(elems):
                for v in range(u + 1, n):
                    xv, yv = elems[v]
                    dx, dy = (xv - xu) % p, (yv - yu) % p
                    adj[u][v] = adj[v][u] = sol[elem_to_pid[(dx, dy)]]
            assert has_rainbow_sub_2k3_bowtie(adj, n) is None
            return "SAT", adj

    dt = time.time() - t0
    status = "TIMEOUT" if timed_out else "UNSAT"
    print(f"  [Z_{p}^2 (K_{n}) | {label}] {status} in {dt:.3f}s (pairs={half}, tris={len(diff_tris)}, nodes={total_nodes})", flush=True)
    return status, None


def part_a_zp2():
    print("[Part A: Exact Abelian Z_p x Z_p Class A (m = 6) Bitmask MRV Solver]", flush=True)
    # Sanity on Z_5 x Z_5 (K_25, must be UNSAT)
    st5, _ = solve_zp2_class_a(5, FORB_FA, "FORB_FA (sanity)", time_limit=15.0)
    assert st5 == "UNSAT"
    st5c, _ = solve_zp2_class_a(5, CORE7, "CORE7 (sanity)", time_limit=15.0)
    assert st5c == "UNSAT"
    # Frontier Z_7 x Z_7 (K_49, t = 8)
    for fname, flist in (("FORB_FA", FORB_FA), ("CORE7", CORE7)):
        st7, adj7 = solve_zp2_class_a(7, flist, fname, time_limit=45.0, node_limit=4_000_000)
        if st7 == "SAT" and adj7 is not None:
            out_p = os.path.join(PROBES_DIR, f"classA_sat_Z7sq_{fname}.json")
            with open(out_p, "w", encoding="utf-8") as f:
                json.dump({"tag": f"Z7sq_{fname}", "n": 49, "adj": adj7}, f)
            print(f"  *** SAVED GENUINE Z_7^2 COUNTEREXAMPLE TO {out_p}!! ***", flush=True)


# =====================================================================
# Part B: C_12 (m = 19) & C_11 (m = 17) Frontier Analysis
# =====================================================================

def part_b_c12_c11_frontier():
    print("\n[Part B: C_12 (m = 19) & C_11 (m = 17) (m = 2k - 5) Frontier Anatomy]", flush=True)
    dp = build_distinct_block_dp(14)
    sos = build_balanced_sos_dp(14)

    for k, m in ((11, 17), (12, 19)):
        lhs = math.perm(m, k)
        rhs_raw = S_mult_bound(dp, m, k)
        rhs_sos = S_mult_bound(dp, m, k, sos=sos)
        print(f"  C_{k} (m={m}): Spectral raw/lhs = {rhs_raw/lhs:.5f}, 1-cut SOS/lhs = {rhs_sos/lhs:.5f}", flush=True)

        # Also check Combinatorial Per-Color Saving bound at d = 2
        r = k - 3
        F_max, info = per_color_ball_bound(m, r, 2)
        cmr = math.comb(m, r)
        print(f"    Combinatorial Per-Color Saving: C(m,r)={cmr}, m*F_max={m*F_max} (info={info}, ratio={m*F_max/cmr:.4f})", flush=True)

        # Evaluate b=5 breakdown for C_12 (m=19): sizes (2,2,2,2,4) vs (2,2,2,3,3)
        if k == 12:
            # Count weights for (2,2,2,2,4) vs (2,2,2,3,3) cleanly via multinomials:
            # 1) (2,2,2,2,4): choose 4-set (C(12,4)*3), partition remaining 8 into 4 pairs (7!! = 105)
            w_22224 = math.comb(12, 4) * 3 * (7 * 5 * 3 * 1)
            # 2) (2,2,2,3,3): choose two 3-sets (C(12,3)*C(9,3)/2 * 2*2), partition 6 into 3 pairs (5!! = 15)
            w_22233 = (math.comb(12, 3) * math.comb(9, 3) // 2) * (2 * 2) * (5 * 3 * 1)
            assert w_22224 + w_22233 == dp[12][5]
            t22224 = (m - 1) * math.perm(m, 5) * w_22224
            t22233 = (m - 1) * math.perm(m, 5) * w_22233
            print(f"    C_12 b=5 split: (2,2,2,2,4)={w_22224} ({t22224/lhs:.4f} lhs), (2,2,2,3,3)={w_22233} ({t22233/lhs:.4f} lhs)", flush=True)


# =====================================================================
# Part C: Non-Abelian Cayley & Frobenius Groups (m = 7, All Open Cores)
# =====================================================================

def build_group(name):
    if name == "D_22":
        elems = [(s, r) for s in range(2) for r in range(11)]
        idx = {e: i for i, e in enumerate(elems)}
        mult = [[0] * 22 for _ in range(22)]
        for i, (s1, r1) in enumerate(elems):
            for j, (s2, r2) in enumerate(elems):
                ns = s1 ^ s2
                nr = ((-r1 if s2 else r1) + r2) % 11
                mult[i][j] = idx[(ns, nr)]
        ident = idx[(0, 0)]
    elif name == "D_36":
        elems = [(s, r) for s in range(2) for r in range(18)]
        idx = {e: i for i, e in enumerate(elems)}
        mult = [[0] * 36 for _ in range(36)]
        for i, (s1, r1) in enumerate(elems):
            for j, (s2, r2) in enumerate(elems):
                ns = s1 ^ s2
                nr = ((-r1 if s2 else r1) + r2) % 18
                mult[i][j] = idx[(ns, nr)]
        ident = idx[(0, 0)]
    elif name == "S3xS3":
        s3 = list(itertools.permutations(range(3)))
        s3i = {p: i for i, p in enumerate(s3)}
        mult = [[0] * 36 for _ in range(36)]
        for a1 in range(6):
            for b1 in range(6):
                i = a1 * 6 + b1
                p1, q1 = s3[a1], s3[b1]
                for a2 in range(6):
                    for b2 in range(6):
                        j = a2 * 6 + b2
                        p2, q2 = s3[a2], s3[b2]
                        pa = tuple(p1[p2[x]] for x in range(3))
                        qb = tuple(q1[q2[x]] for x in range(3))
                        mult[i][j] = s3i[pa] * 6 + s3i[qb]
        ident = 0
    elif name == "Frob_19x3":
        elems = [(x, a) for x in range(19) for a in range(3)]
        idx = {e: i for i, e in enumerate(elems)}
        mult = [[0] * 57 for _ in range(57)]
        p7 = [1, 7, 11]  # 7^0, 7^1, 7^2 mod 19
        for i, (x1, a1) in enumerate(elems):
            for j, (x2, a2) in enumerate(elems):
                nx = (x1 + p7[a1] * x2) % 19
                na = (a1 + a2) % 3
                mult[i][j] = idx[(nx, na)]
        ident = idx[(0, 0)]
    else:
        raise ValueError(name)

    n = len(mult)
    inv = [-1] * n
    for x in range(n):
        assert mult[ident][x] == x and mult[x][ident] == x
        for y in range(n):
            if mult[x][y] == ident and mult[y][x] == ident:
                inv[x] = y
                break
        assert inv[x] != -1
    # Check associativity on sample triples
    rng_chk = random.Random(0)
    for _ in range(min(500, n * n)):
        a, b, c = rng_chk.randrange(n), rng_chk.randrange(n), rng_chk.randrange(n)
        assert mult[mult[a][b]][c] == mult[a][mult[b][c]]

    # Collect inverse-closed orbits in G \ {ident}
    seen = {ident}
    orbs1 = []
    orbs2 = []
    for x in range(n):
        if x in seen:
            continue
        ix = inv[x]
        if ix == x:
            seen.add(x)
            orbs1.append((x,))
        else:
            seen.add(x); seen.add(ix)
            orbs2.append((x, ix))
    return n, ident, inv, mult, orbs1, orbs2


def get_open_e7_targets():
    return [
        ("K4", 4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
        ("K4_pendant", 5, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4)]),
        ("K4_disj_K2", 6, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(4,5)]),
        ("C6", 6, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)]),
        ("C6_pendant", 7, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(0,6)]),
        ("C6_disj_K2", 8, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0),(6,7)]),
        ("K2+I3", 5, [(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)]),
        ("K5-P4", 5, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,4),(3,4)]),
        ("Core6_222224", 6, [(0,1),(0,2),(0,3),(0,4),(1,2),(3,5),(4,5)]),
        ("Core6_222233a", 6, [(0,1),(0,2),(0,3),(1,2),(1,4),(3,5),(4,5)]),
        ("Core6_222233b_Domino", 6, [(0,1),(0,2),(0,3),(1,4),(1,5),(2,4),(3,5)]),
        ("Core6_222233c_Theta", 6, [(0,1),(0,2),(0,3),(1,4),(2,4),(3,5),(4,5)]),
        ("C7", 7, [(0,1),(1,2),(2,3),(3,4),(4,5),(5,6),(6,0)]),
    ]


def compile_target(name, nv, edges):
    # Order vertices by descending degree, anchor vertex 0 of order -> 0 in Cayley graph!
    deg = [0] * nv
    for u, v in edges:
        deg[u] += 1; deg[v] += 1
    order = sorted(range(nv), key=lambda x: (-deg[x], x))
    pos = {v: i for i, v in enumerate(order)}
    adj_prev = [[] for _ in range(nv)]
    for u, v in edges:
        pu, pv = pos[u], pos[v]
        if pu < pv:
            adj_prev[pv].append(pu)
        else:
            adj_prev[pu].append(pv)
    return name, nv, adj_prev


def count_rainbow_at_zero(col_mat, n, compiled_target, stop_early=False):
    _, nv, adj_prev = compiled_target
    assigned = [-1] * nv
    assigned[0] = 0
    cnt = [0]

    def dfs(step, used_v, used_c):
        if step == nv:
            cnt[0] += 1
            return stop_early
        prevs = adj_prev[step]
        row = col_mat
        for x in range(1, n):
            if (used_v >> x) & 1:
                continue
            nc = used_c
            ok = True
            rx = row[x]
            for pi in prevs:
                c = rx[assigned[pi]]
                if (nc >> c) & 1:
                    ok = False
                    break
                nc |= 1 << c
            if ok:
                assigned[step] = x
                if dfs(step + 1, used_v | (1 << x), nc):
                    return True
        return False

    dfs(1, 1, 0)
    return cnt[0]


def sample_balanced_cayley_coloring(n, mult, orbs1, orbs2, t_val, rng):
    r"""Exact balanced random 7-coloring of G \ {e} by partitioning involutions & inverse pairs."""
    # Sizes needed per color: each color needs sum = t_val from items of weight 1 (orbs1) and weight 2 (orbs2).
    # First assign orbs2 randomly balanced across 7 colors subject to <= t_val // 2 pairs per color,
    # then fill remaining capacity (1's) with shuffled orbs1!
    for _ in range(200):
        o2 = orbs2[:]
        o1 = orbs1[:]
        rng.shuffle(o2)
        rng.shuffle(o1)
        caps = [t_val] * 7
        bins = [[] for _ in range(7)]
        # How many orbs2 can each color take? If t_val is odd, at least 1's total must be >= # colors with odd parity.
        # Greedy randomized assignment of o2:
        ok = True
        rem1 = len(o1)
        for orb in o2:
            cands = [c for c in range(7) if caps[c] >= 2]
            if not cands:
                ok = False
                break
            c = rng.choice(cands)
            bins[c].append(orb)
            caps[c] -= 2
        if not ok:
            continue
        if sum(caps) != rem1:
            continue
        p = 0
        for c in range(7):
            while caps[c] > 0:
                bins[c].append(o1[p])
                p += 1
                caps[c] -= 1
        chi = [-1] * n
        for c in range(7):
            for orb in bins[c]:
                for g in orb:
                    chi[g] = c
        return chi
    raise RuntimeError("Failed to sample balanced Cayley partition")


def chi_to_col_mat(n, inv, mult, chi):
    # Right-Cayley coloring col(u, v) = chi(u^{-1} v): symmetric since chi(g) == chi(g^{-1})
    col = [[-1] * n for _ in range(n)]
    for u in range(n):
        iu = inv[u]
        ru = mult[iu]
        row = col[u]
        for v in range(u + 1, n):
            c = chi[ru[v]]
            row[v] = col[v][u] = c
    return col


def part_c_nonabelian_hunt():
    print("\n[Part C: Non-Abelian Cayley & Frobenius (m = 7) Negative Hunt Across All Open e(G)=7 Targets]", flush=True)
    targets_raw = get_open_e7_targets()
    compiled = [compile_target(nm, nv, ed) for nm, nv, ed in targets_raw]
    rng = random.Random(20261213)

    for gname in ("D_22", "D_36", "S3xS3", "Frob_19x3"):
        t0 = time.time()
        n, ident, inv, mult, orbs1, orbs2 = build_group(gname)
        t_val = (n - 1) // 7
        assert n == 7 * t_val + 1
        min_counts = {nm: 10 ** 18 for nm, _, _ in targets_raw}
        n_trials = 150 if n <= 36 else 40
        for trial in range(n_trials):
            chi = sample_balanced_cayley_coloring(n, mult, orbs1, orbs2, t_val, rng)
            col = chi_to_col_mat(n, inv, mult, chi)
            # Check exact balance on vertex 0 and 1
            assert [col[0].count(c) for c in range(7)] == [t_val] * 7
            assert [col[1].count(c) for c in range(7)] == [t_val] * 7
            for ct in compiled:
                # Full count at v0 for <=5v (and 6v on n=22); early-stop zero-check for larger targets
                se = (ct[1] >= 7) or (n >= 36 and ct[1] >= 6)
                val = count_rainbow_at_zero(col, n, ct, stop_early=se)
                if val < min_counts[ct[0]]:
                    min_counts[ct[0]] = val
                    if val == 0:
                        out_p = os.path.join(PROBES_DIR, f"m7_nonabelian_zero_{gname}_{ct[0]}.json")
                        with open(out_p, "w", encoding="utf-8") as f:
                            json.dump({"group": gname, "n": n, "target": ct[0], "col": col}, f)
                        print(f"  >>> ZERO-RAINBOW HIT!! {gname} (n={n}) avoided {ct[0]} -> saved {out_p} <<<", flush=True)
        dt = time.time() - t0
        summary_str = ", ".join(f"{k}:{min_counts[k]}" for k, _, _ in targets_raw)
        print(f"  [{gname:9s} | n={n:2d}, t={t_val}, |I1|={len(orbs1):2d}, |I2|={len(orbs2):2d}, {n_trials} trials, {dt:.2f}s] min@v0 -> {summary_str}", flush=True)


def main():
    t0 = time.time()
    part_a_zp2()
    part_b_c12_c11_frontier()
    part_c_nonabelian_hunt()
    print(f"\nCompleted Step 2 probes in {time.time() - t0:.2f}s.", flush=True)


if __name__ == "__main__":
    main()
