r"""
Stage 1A: Exact Cyclic (Z_37, Z_49) & Group-Equivariant Balanced 6-Coloring MILP Solver
for Class A ({2K_3, Bowtie}-free, m = 6) on K_25 (t = 4) and K_37 (t = 6).

Tests:
1. Exact Cyclic Z_37 (18 diff pairs x 6 = 108 binary vars) and Z_49 (24 x 6 = 144 vars) for FORB_FA and CORE7.
2. Exact Group-Equivariant MILPs on K_25 (1 + 24) and K_37 (1 + 36) with G in:
   - Z_4 (trivial phi on 1 + 6x4)
   - Z_2 x Z_2 (trivial phi on 1 + 6x4)
   - Z_3 (phi: 3-cycle in Aut(FA) on 1 + 8x3)
   - Z_6 and S_3 (trivial AND nontrivial phi in Aut(FA) on 1 + 4x6 for K_25, 1 + 6x6 for K_37)
   - Z_2 (trivial AND involution phi in Aut(FA) on 1 + 12x2 for K_25, 30s cap)
   Also tests both FORB_FA and CORE7!
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import json
import sys
import time
from collections import defaultdict
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import csc_matrix

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
RESEARCH_DIR = os.path.abspath(os.path.join(SCRATCH_DIR, "..", ".."))
if RESEARCH_DIR not in sys.path:
    sys.path.insert(0, RESEARCH_DIR)

from verify_2k3_bowtie_breakthroughs import FA, FORB_FA, CORE7


def get_aut_fa():
    forb_set = {tuple(sorted(x)) for x in FORB_FA}
    auts = []
    for p in itertools.permutations(range(6)):
        if {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in forb_set} == forb_set:
            auts.append(p)
    assert len(auts) == 6
    return auts


def has_rainbow_sub_2k3_bowtie(adj, n):
    """Exact check for rainbow 2K_3 or rainbow Bowtie in colored K_n (6 colors)."""
    tris = []
    for a, b, c in itertools.combinations(range(n), 3):
        c1, c2, c3 = adj[a][b], adj[a][c], adj[b][c]
        if c1 != c2 and c2 != c3 and c1 != c3:
            tris.append(((1 << c1) | (1 << c2) | (1 << c3), {a, b, c}))
    by_mask = defaultdict(list)
    for m, vs in tris:
        by_mask[m].append(vs)
    for m, vs_list in by_mask.items():
        comp = 63 ^ m
        if comp not in by_mask:
            continue
        vs2_list = by_mask[comp]
        for v1 in vs_list:
            for v2 in vs2_list:
                inter = len(v1 & v2)
                if inter == 0:
                    return "2K3"
                if inter == 1:
                    return "Bowtie"
    return None


def cyclic_milp(n, forb_list, label, time_limit=20.0):
    assert (n - 1) % 12 == 0
    t_val = (n - 1) // 6
    half = (n - 1) // 2  # number of antipodal pairs
    k_per_col = half // 6  # pairs per color

    pairs = [(d, n - d) for d in range(1, half + 1)]
    elem_to_pid = {}
    for pid, (a, b) in enumerate(pairs):
        elem_to_pid[a] = pid
        elem_to_pid[b] = pid

    # Difference triangles anchored at vertex 0: (u, v) with 1 <= u < v < n, v != n - u
    diff_tris = set()
    for u in range(1, n):
        for v in range(u + 1, n):
            w = (v - u) % n
            if w == 0:
                continue
            d1, d2, d3 = sorted((elem_to_pid[u], elem_to_pid[v], elem_to_pid[w]))
            if d1 != d2 and d2 != d3:
                diff_tris.add((d1, d2, d3))
    diff_tris = sorted(diff_tris)

    forb_set = {tuple(sorted(x)) for x in forb_list}
    # Vars: x[pid * 6 + c] in {0, 1}
    nv = half * 6
    rr, cc, vv, lbs, ubs = [], [], [], [], []
    rc = 0
    # 1. Each pair has 1 color
    for pid in range(half):
        for c in range(6):
            rr.append(rc); cc.append(pid * 6 + c); vv.append(1.0)
        lbs.append(1.0); ubs.append(1.0); rc += 1
    # 2. Each color has k_per_col pairs
    for c in range(6):
        for pid in range(half):
            rr.append(rc); cc.append(pid * 6 + c); vv.append(1.0)
        lbs.append(float(k_per_col)); ubs.append(float(k_per_col)); rc += 1
    # 3. Symmetry break: pid 0 has color 0
    rr.append(rc); cc.append(0); vv.append(1.0)
    lbs.append(1.0); ubs.append(1.0); rc += 1
    # 4. Forb constraints
    for d1, d2, d3 in diff_tris:
        for a, b, c in forb_set:
            for pa, pb, pc in itertools.permutations((a, b, c)):
                rr.extend([rc, rc, rc])
                cc.extend([d1 * 6 + pa, d2 * 6 + pb, d3 * 6 + pc])
                vv.extend([1.0, 1.0, 1.0])
                lbs.append(-np.inf); ubs.append(2.0); rc += 1

    A_sp = csc_matrix((vv, (rr, cc)), shape=(rc, nv))
    t0 = time.time()
    res = milp(
        c=np.zeros(nv), integrality=np.ones(nv, dtype=int),
        bounds=Bounds(0.0, 1.0), constraints=LinearConstraint(A_sp, lbs, ubs),
        options={"time_limit": time_limit},
    )
    dt = time.time() - t0
    if res.status == 0 and res.x is not None:
        print(f"  [CYCLIC Z_{n} | {label}] *** SAT FOUND in {dt:.2f}s!! ***", flush=True)
        p2c = [int(np.argmax(res.x[pid * 6 : pid * 6 + 6])) for pid in range(half)]
        adj = [[-1] * n for _ in range(n)]
        for u in range(n):
            for v in range(u + 1, n):
                d = (v - u) % n
                adj[u][v] = adj[v][u] = p2c[elem_to_pid[d]]
        return adj, p2c
    print(f"  [CYCLIC Z_{n} | {label}]: status={res.status} ({res.message}) in {dt:.2f}s (vars={nv}, cons={rc})", flush=True)
    return None, None


def group_equivariant_milp(name, n, verts_perms, phi_perms, forb_list, time_limit=20.0):
    """
    Exact Group-Equivariant Balanced 6-Coloring MILP.
    verts_perms[gi] : tuple perm of 0..n-1 for group element gi.
    phi_perms[gi]   : tuple perm of 0..5 in Aut(FORB) (so col(g.u, g.v) = phi_g(col(u, v))).
    """
    t0 = time.time()
    assert (n - 1) % 6 == 0
    t_val = (n - 1) // 6
    nG = len(verts_perms)

    # 1. Vertex orbits
    v_orb_id = [-1] * n
    v_reps = []
    for v in range(n):
        if v_orb_id[v] == -1:
            oid = len(v_reps)
            v_reps.append(v)
            for gi in range(nG):
                v_orb_id[verts_perms[gi][v]] = oid

    # 2. Edge orbits: edge = (u, v) u < v
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    e_to_idx = {e: i for i, e in enumerate(edges)}
    nE = len(edges)
    e_orb_id = [-1] * nE
    e_reps = []
    e_to_rep_map = [None] * nE  # (orb_idx, phi_from_rep)

    for ei, (u, v) in enumerate(edges):
        if e_orb_id[ei] != -1:
            continue
        oid = len(e_reps)
        e_reps.append(ei)
        for gi in range(nG):
            a, b = verts_perms[gi][u], verts_perms[gi][v]
            if a > b:
                a, b = b, a
            ej = e_to_idx[(a, b)]
            if e_orb_id[ej] == -1:
                e_orb_id[ej] = oid
                e_to_rep_map[ej] = (oid, phi_perms[gi])

    # Allowed colors for each edge orbit (must be fixed by Stabilizer of rep edge)
    allowed_cols = []
    var_map = {}  # (oid, c) -> var_idx
    nv = 0
    for oid, ei in enumerate(e_reps):
        u, v = edges[ei]
        stab_phis = []
        for gi in range(nG):
            a, b = verts_perms[gi][u], verts_perms[gi][v]
            if (a == u and b == v) or (a == v and b == u):
                stab_phis.append(phi_perms[gi])
        cols_ok = [c for c in range(6) if all(sp[c] == c for sp in stab_phis)]
        if not cols_ok:
            print(f"  [{name}]: empty stabilized color set on edge orbit {oid} -> trivially UNSAT ({time.time()-t0:.2f}s)", flush=True)
            return None
        allowed_cols.append(cols_ok)
        for c in cols_ok:
            var_map[(oid, c)] = nv
            nv += 1

    # Helper: given concrete edge idx ej and color c_target, which rep color c0 produces c_target?
    def rep_var_for(ej, c_target):
        oid, p = e_to_rep_map[ej]
        # p[c0] == c_target
        for c0 in allowed_cols[oid]:
            if p[c0] == c_target:
                return var_map[(oid, c0)]
        return None

    rr, cc, vv, lbs, ubs = [], [], [], [], []
    rc = 0
    # 1. Exact 1 color per edge orbit
    for oid, cols_ok in enumerate(allowed_cols):
        for c in cols_ok:
            rr.append(rc); cc.append(var_map[(oid, c)]); vv.append(1.0)
        lbs.append(1.0); ubs.append(1.0); rc += 1

    # 2. Exact degree balance t_val for EVERY color at EVERY vertex orbit rep
    for v_rep in v_reps:
        inc_edges = [e_to_idx[(min(v_rep, w), max(v_rep, w))] for w in range(n) if w != v_rep]
        for c in range(6):
            cnts = defaultdict(int)
            for ej in inc_edges:
                vr = rep_var_for(ej, c)
                if vr is not None:
                    cnts[vr] += 1
            for vr, wt in cnts.items():
                rr.append(rc); cc.append(vr); vv.append(float(wt))
            lbs.append(float(t_val)); ubs.append(float(t_val)); rc += 1

    # 3. Triangle forbidden constraints (deduplicated modulo G AND symmetric var triples!)
    forb_set = {tuple(sorted(x)) for x in forb_list}
    seen_tri_orbs = set()
    seen_var_cons = set()
    for a, b, c in itertools.combinations(range(n), 3):
        # Canonicalize triangle orbit
        best = None
        for gi in range(nG):
            tri = tuple(sorted((verts_perms[gi][a], verts_perms[gi][b], verts_perms[gi][c])))
            if best is None or tri < best:
                best = tri
        if best in seen_tri_orbs:
            continue
        seen_tri_orbs.add(best)
        e1 = e_to_idx[(best[0], best[1])]
        e2 = e_to_idx[(best[0], best[2])]
        e3 = e_to_idx[(best[1], best[2])]
        for fa, fb, fc in forb_set:
            for c1, c2, c3 in itertools.permutations((fa, fb, fc)):
                v1 = rep_var_for(e1, c1)
                v2 = rep_var_for(e2, c2)
                v3 = rep_var_for(e3, c3)
                if v1 is None or v2 is None or v3 is None:
                    continue
                if v1 == v2 or v2 == v3 or v1 == v3:
                    # Wait: if two distinct edges lie in same orbit with c1 != c2, v1 != v2 automatically!
                    # Only if v1 == v2 AND v2 == v3 could sum <= 2 fail (or if 2 identical vars + 1).
                    key_c = defaultdict(int)
                    key_c[v1] += 1; key_c[v2] += 1; key_c[v3] += 1
                    sig = tuple(sorted(key_c.items()))
                    if sig in seen_var_cons:
                        continue
                    seen_var_cons.add(sig)
                    for col_v, w_v in sig:
                        rr.append(rc); cc.append(col_v); vv.append(float(w_v))
                    lbs.append(-np.inf); ubs.append(2.0); rc += 1
                else:
                    sig = tuple(sorted((v1, v2, v3)))
                    if sig in seen_var_cons:
                        continue
                    seen_var_cons.add(sig)
                    rr.extend([rc, rc, rc]); cc.extend(sig); vv.extend([1.0, 1.0, 1.0])
                    lbs.append(-np.inf); ubs.append(2.0); rc += 1

    A_sp = csc_matrix((vv, (rr, cc)), shape=(rc, nv))
    res = milp(
        c=np.zeros(nv), integrality=np.ones(nv, dtype=int),
        bounds=Bounds(0.0, 1.0), constraints=LinearConstraint(A_sp, lbs, ubs),
        options={"time_limit": time_limit},
    )
    dt = time.time() - t0
    if res.status == 0 and res.x is not None:
        print(f"  [{name}] *** SAT FOUND in {dt:.2f}s (vars={nv}, cons={rc})!! ***", flush=True)
        # Reconstruct full coloring
        rep_c = {}
        for oid, cols_ok in enumerate(allowed_cols):
            for c in cols_ok:
                if res.x[var_map[(oid, c)]] > 0.5:
                    rep_c[oid] = c
                    break
        adj = [[-1] * n for _ in range(n)]
        for ej, (u, v) in enumerate(edges):
            oid, p = e_to_rep_map[ej]
            adj[u][v] = adj[v][u] = p[rep_c[oid]]
        return adj
    print(f"  [{name}]: status={res.status} ({res.message}) in {dt:.2f}s (vars={nv}, cons={rc})", flush=True)
    return None


def make_group_pairs_z_m_blocks(n_blocks, block_sz, phi_gen):
    """G = Z_{block_sz} acting cyclically on each of n_blocks blocks, fixing vertex n-1."""
    n = n_blocks * block_sz + 1
    vp = []
    pp = []
    cur_p = tuple(range(6))
    for k in range(block_sz):
        perm = list(range(n))
        for b in range(n_blocks):
            for j in range(block_sz):
                perm[b * block_sz + j] = b * block_sz + ((j + k) % block_sz)
        vp.append(tuple(perm))
        pp.append(cur_p)
        cur_p = tuple(phi_gen[c] for c in cur_p)
    return vp, pp


def make_group_z2_x_z2(n_blocks, phi_gens):
    """G = Z_2 x Z_2 on n_blocks blocks of 4 + fixed apex."""
    n = n_blocks * 4 + 1
    xor_tables = []
    for a in range(2):
        for b in range(2):
            mask = (a << 1) | b
            perm = list(range(n))
            for blk in range(n_blocks):
                for j in range(4):
                    perm[blk * 4 + j] = blk * 4 + (j ^ mask)
            phi = list(range(6))
            if a:
                phi = [phi_gens[0][c] for c in phi]
            if b:
                phi = [phi_gens[1][c] for c in phi]
            xor_tables.append((tuple(perm), tuple(phi)))
    return [x[0] for x in xor_tables], [x[1] for x in xor_tables]


def make_group_s3_blocks(n_blocks, phi_s3_map):
    """G = S_3 acting regularly on blocks of 6 + fixed apex."""
    n = n_blocks * 6 + 1
    s3 = list(itertools.permutations(range(3)))
    s3_idx = {p: i for i, p in enumerate(s3)}
    vp, pp = [], []
    for g_idx, g in enumerate(s3):
        perm = list(range(n))
        for blk in range(n_blocks):
            for h_idx, h in enumerate(s3):
                gh = tuple(g[h[x]] for x in range(3))
                perm[blk * 6 + h_idx] = blk * 6 + s3_idx[gh]
        vp.append(tuple(perm))
        pp.append(phi_s3_map[g_idx])
    return vp, pp


def verify_and_dump_sat(adj, tag):
    n = len(adj)
    t_val = (n - 1) // 6
    for u in range(n):
        cnts = [0] * 6
        for v in range(n):
            if u != v:
                cnts[adj[u][v]] += 1
        assert all(c == t_val for c in cnts), f"Balance failed at {u}: {cnts}"
    res = has_rainbow_sub_2k3_bowtie(adj, n)
    print(f"    SAT VERIFICATION ({tag}, n={n}): balanced=True, has_2K3_or_Bowtie={res}", flush=True)
    if res is None:
        out_p = os.path.join(SCRATCH_DIR, f"classA_sat_{tag}.json")
        with open(out_p, "w", encoding="utf-8") as f:
            json.dump({"tag": tag, "n": n, "adj": adj}, f)
        print(f"    *** SAVED GENUINE COUNTEREXAMPLE TO {out_p}!! ***", flush=True)


def main():
    t0 = time.time()
    print("[Stage 1A: Exact Cyclic & Group-Equivariant Class A Solver on K_25 / K_37 / K_49]", flush=True)
    auts = get_aut_fa()
    id_phi = (0, 1, 2, 3, 4, 5)
    # Identify order-2 and order-3 elements in Aut(FA)
    ord2_phi = next(p for p in auts if p != id_phi and tuple(p[p[i]] for i in range(6)) == id_phi)
    ord3_phi = next(p for p in auts if p != id_phi and tuple(p[p[i]] for i in range(6)) != id_phi)
    print(f"  |Aut(FA)|={len(auts)}: ord2={ord2_phi}, ord3={ord3_phi}", flush=True)

    # 1. Exact Cyclic Z_37 and Z_49
    print("\n[1] Exact Cyclic MILPs (Z_37, Z_49):", flush=True)
    for n, tlim in ((37, 25.0), (49, 25.0)):
        adj, _ = cyclic_milp(n, FORB_FA, "FORB_FA", time_limit=tlim)
        if adj is not None:
            verify_and_dump_sat(adj, f"cyclic_Z{n}_FORB")
        adj_c, _ = cyclic_milp(n, CORE7, "CORE7", time_limit=15.0)
        if adj_c is not None:
            verify_and_dump_sat(adj_c, f"cyclic_Z{n}_CORE7")

    # 2. K_25 (1 + 24) Group-Equivariant MILPs
    print("\n[2] K_25 (1 + 24) Group-Equivariant MILPs:", flush=True)
    s3 = list(itertools.permutations(range(3)))
    # Homomorphism S_3 -> Aut(FA): match 0->(0,1,2) action in Aut(FA)
    # Find generator phi matching S_3 generators (0,1) and (0,1,2)
    # In Aut(FA), check action on {0, 1, 2} (Wait: maybe Aut(FA) permutes colors inside {0,1,2} & {3,4,5}!)
    s3_phi_triv = [id_phi] * 6
    # Build faithful homomorphism S_3 -> Aut(FA): map swaps (1,0,2) -> ord2_phi, cycle (1,2,0) -> ord3_phi
    s3_phi_faith = []
    # Check group relation: ord2 o ord3 o ord2 == ord3^{-1}
    inv3 = tuple(ord3_phi[ord3_phi[i]] for i in range(6))
    assert tuple(ord2_phi[ord3_phi[ord2_phi[i]]] for i in range(6)) == inv3
    gen_a = ord2_phi  # corresponds to transposition (0, 1)
    gen_b = ord3_phi  # corresponds to 3-cycle (0, 1, 2)
    for p in s3:
        # Express p in S_3 in terms of (0,1,2)^k and (0,1)^e
        if p == (0, 1, 2): phi_p = id_phi
        elif p == (1, 2, 0): phi_p = gen_b
        elif p == (2, 0, 1): phi_p = tuple(gen_b[gen_b[i]] for i in range(6))
        elif p == (1, 0, 2): phi_p = gen_a
        elif p == (0, 2, 1): phi_p = tuple(gen_b[gen_a[i]] for i in range(6))  # (1,2) = (0,1,2)(0,1)
        elif p == (2, 1, 0): phi_p = tuple(gen_b[gen_b[gen_a[i]]] for i in range(6))  # (0,2) = (0,1,2)^2 (0,1)
        s3_phi_faith.append(phi_p)

    # Order-2 swap + ord3 cycle on Z_6 -> Z_6 homomorphism: generator -> ord2 o ord3? No, ord2*ord3 has order 2!
    # Z_6 maps to Z_2 (ord2) or Z_3 (ord3):
    configs_k25 = [
        ("K25 Z4 trivial", *make_group_pairs_z_m_blocks(6, 4, id_phi)),
        ("K25 Z4->ord2", *make_group_pairs_z_m_blocks(6, 4, ord2_phi)),
        ("K25 Z2xZ2 trivial", *make_group_z2_x_z2(6, (id_phi, id_phi))),
        ("K25 Z2xZ2->(ord2,id)", *make_group_z2_x_z2(6, (ord2_phi, id_phi))),
        ("K25 Z3 trivial", *make_group_pairs_z_m_blocks(8, 3, id_phi)),
        ("K25 Z3->ord3", *make_group_pairs_z_m_blocks(8, 3, ord3_phi)),
        ("K25 Z6 trivial", *make_group_pairs_z_m_blocks(4, 6, id_phi)),
        ("K25 Z6->ord3", *make_group_pairs_z_m_blocks(4, 6, ord3_phi)),
        ("K25 Z6->ord2", *make_group_pairs_z_m_blocks(4, 6, ord2_phi)),
        ("K25 S3 trivial", *make_group_s3_blocks(4, s3_phi_triv)),
        ("K25 S3 faithful", *make_group_s3_blocks(4, s3_phi_faith)),
        ("K25 Z2->ord2", *make_group_pairs_z_m_blocks(12, 2, ord2_phi)),
        ("K25 Z2 trivial", *make_group_pairs_z_m_blocks(12, 2, id_phi)),
    ]
    for cname, vp, pp in configs_k25:
        tl = 25.0 if "Z2 " in cname or "Z2-" in cname else 15.0
        adj = group_equivariant_milp(f"{cname} | FORB_FA", 25, vp, pp, FORB_FA, time_limit=tl)
        if adj is not None:
            verify_and_dump_sat(adj, cname.replace(" ", "_").replace("->", "_"))
            return

    # 3. K_37 (1 + 36) S_3 and Z_6 MILPs
    print("\n[3] K_37 (1 + 36) Group-Equivariant MILPs:", flush=True)
    configs_k37 = [
        ("K37 Z6 trivial", *make_group_pairs_z_m_blocks(6, 6, id_phi)),
        ("K37 Z6->ord3", *make_group_pairs_z_m_blocks(6, 6, ord3_phi)),
        ("K37 Z6->ord2", *make_group_pairs_z_m_blocks(6, 6, ord2_phi)),
        ("K37 S3 trivial", *make_group_s3_blocks(6, s3_phi_triv)),
        ("K37 S3 faithful", *make_group_s3_blocks(6, s3_phi_faith)),
    ]
    for cname, vp, pp in configs_k37:
        adj = group_equivariant_milp(f"{cname} | FORB_FA", 37, vp, pp, FORB_FA, time_limit=20.0)
        if adj is not None:
            verify_and_dump_sat(adj, cname.replace(" ", "_").replace("->", "_"))
            return

    print(f"\nCompleted Stage 1A in {time.time() - t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
