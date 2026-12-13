r"""
Step 3: Ultra-fast pure-Python bitmask MRV backtracking solver for Class A (m = 6)
{2K_3, Bowtie}-free balanced 6-colorings:
  - Part A: Cyclic Z_37, Z_49, Z_61 (FORB_FA and CORE7)
  - Part B: Group-Equivariant K_25 (1 + 24) and K_37 (1 + 36) (FORB_FA)
"""
import itertools
import json
import os
import sys
import time
from collections import defaultdict

PROBES_DIR = os.path.dirname(os.path.abspath(__file__))
RESEARCH_DIR = os.path.abspath(os.path.join(PROBES_DIR, "..", ".."))
for p in (PROBES_DIR, RESEARCH_DIR):
    if p not in sys.path:
        sys.path.insert(0, p)

from verify_2k3_bowtie_breakthroughs import FORB_FA, CORE7
from probe_classA_k25_k37_equivariant import (
    get_aut_fa,
    has_rainbow_sub_2k3_bowtie,
    make_group_pairs_z_m_blocks,
    make_group_z2_x_z2,
    make_group_s3_blocks,
)


def compute_forb_tools(forb_list):
    forb_set = {tuple(sorted(x)) for x in forb_list}
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in forb_set:
        for pa, pb, pc in itertools.permutations((a, b, c)):
            forb_mask[pa][pb] |= 1 << pc
    auts = []
    for p in itertools.permutations(range(6)):
        if {tuple(sorted((p[a], p[b], p[c]))) for a, b, c in forb_set} == forb_set:
            auts.append(p)
    # Orbit representatives of auts on {0..5}
    seen = [False] * 6
    reps = []
    for c in range(6):
        if not seen[c]:
            reps.append(c)
            for p in auts:
                seen[p[c]] = True
    return forb_set, forb_mask, auts, reps


# =====================================================================
# Part A: Fast Bitmask MRV Cyclic Z_n Solver
# =====================================================================

def solve_cyclic_bitmask(n, forb_list, label, time_limit=30.0, node_limit=2_000_000):
    t0 = time.time()
    assert (n - 1) % 12 == 0
    half = (n - 1) // 2
    k_per_col = half // 6

    _, forb_mask, auts, color_reps = compute_forb_tools(forb_list)

    pairs = [(d, n - d) for d in range(1, half + 1)]
    elem_to_pid = {}
    for pid, (a, b) in enumerate(pairs):
        elem_to_pid[a] = elem_to_pid[b] = pid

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
            # Color capacity check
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
            print(f"  [CYCLIC Z_{n} | {label}] *** SAT FOUND in {dt:.3f}s ({total_nodes} nodes)!! ***", flush=True)
            adj = [[-1] * n for _ in range(n)]
            for u in range(n):
                for v in range(u + 1, n):
                    adj[u][v] = adj[v][u] = sol[elem_to_pid[(v - u) % n]]
            return "SAT", adj

    dt = time.time() - t0
    status = "TIMEOUT" if timed_out else "UNSAT"
    print(f"  [CYCLIC Z_{n} | {label}] {status} in {dt:.3f}s (nodes={total_nodes}, aut_reps={color_reps})", flush=True)
    return status, None


# =====================================================================
# Part B: Fast Bitmask MRV Group-Equivariant Solver
# =====================================================================

def solve_group_bitmask(name, n, verts_perms, phi_perms, forb_list, time_limit=30.0, node_limit=1_000_000):
    t0 = time.time()
    assert (n - 1) % 6 == 0
    t_val = (n - 1) // 6
    nG = len(verts_perms)

    forb_set, forb_mask, _, _ = compute_forb_tools(forb_list)

    # Distinct phis and lookup maps
    phi_list = []
    phi_id = {}
    for p in phi_perms:
        if p not in phi_id:
            phi_id[p] = len(phi_list)
            phi_list.append(p)
    # back_mask[pid][fm]: bitmask of x in 0..5 s.t. (fm >> phi_list[pid][x]) & 1
    back_mask = []
    for p in phi_list:
        bm = [0] * 64
        for fm in range(64):
            res_m = 0
            for x in range(6):
                if (fm >> p[x]) & 1:
                    res_m |= 1 << x
            bm[fm] = res_m
        back_mask.append(bm)

    # Vertex orbits
    v_orb_id = [-1] * n
    v_reps = []
    for v in range(n):
        if v_orb_id[v] == -1:
            oid = len(v_reps)
            v_reps.append(v)
            for gi in range(nG):
                v_orb_id[verts_perms[gi][v]] = oid

    # Edge orbits
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    e_to_idx = {e: i for i, e in enumerate(edges)}
    nE = len(edges)
    e_orb_id = [-1] * nE
    e_reps = []
    e_to_rep_pid = [None] * nE  # (orb_idx, pid)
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
                e_to_rep_pid[ej] = (oid, phi_id[phi_perms[gi]])

    nO = len(e_reps)
    allowed = [0] * nO
    for oid, ei in enumerate(e_reps):
        u, v = edges[ei]
        stab_pids = set()
        for gi in range(nG):
            a, b = verts_perms[gi][u], verts_perms[gi][v]
            if (a == u and b == v) or (a == v and b == u):
                stab_pids.add(phi_id[phi_perms[gi]])
        m = 0
        for c in range(6):
            if all(phi_list[pid][c] == c for pid in stab_pids):
                m |= 1 << c
        if m == 0:
            print(f"  [{name}] UNSAT trivially (empty stab mask on orb {oid}) in {time.time()-t0:.3f}s", flush=True)
            return "UNSAT", None
        allowed[oid] = m

    # Vertex-orbit degree contributions delta_deg[vo][oid][x][cc]
    nVO = len(v_reps)
    vo_touch_oids = [set() for _ in range(nVO)]
    raw_vo_oid = [defaultdict(list) for _ in range(nVO)]
    for vo, vr in enumerate(v_reps):
        for w in range(n):
            if w == vr:
                continue
            a, b = (vr, w) if vr < w else (w, vr)
            oid, pid = e_to_rep_pid[e_to_idx[(a, b)]]
            vo_touch_oids[vo].add(oid)
            raw_vo_oid[vo][oid].append(pid)

    vo_touch_list = [sorted(s) for s in vo_touch_oids]
    oid_to_vos = [[] for _ in range(nO)]
    delta_deg = [{} for _ in range(nVO)]
    for vo in range(nVO):
        for oid, pids in raw_vo_oid[vo].items():
            oid_to_vos[oid].append(vo)
            dd = []
            for x in range(6):
                vec = [0] * 6
                for pid in pids:
                    vec[phi_list[pid][x]] += 1
                dd.append(tuple(vec))
            delta_deg[vo][oid] = tuple(dd)
            # Prune any x that already exceeds t_val!
            for x in range(6):
                if (allowed[oid] >> x) & 1:
                    if any(cnt > t_val for cnt in dd[x]):
                        allowed[oid] &= ~(1 << x)
            if allowed[oid] == 0:
                print(f"  [{name}] UNSAT trivially (orb {oid} deg > {t_val}) in {time.time()-t0:.3f}s", flush=True)
                return "UNSAT", None

    # Orbit-reduced triangle constraints
    tri_seen = set()
    tris = []  # ((o1, pid1), (o2, pid2), (o3, pid3))
    for u in range(n):
        for v in range(u + 1, n):
            e1 = e_to_idx[(u, v)]
            for w in range(v + 1, n):
                if (u, v, w) in tri_seen:
                    continue
                for gi in range(nG):
                    vp = verts_perms[gi]
                    a, b, c = sorted((vp[u], vp[v], vp[w]))
                    tri_seen.add((a, b, c))
                spec1 = e_to_rep_pid[e1]
                spec2 = e_to_rep_pid[e_to_idx[(u, w)]]
                spec3 = e_to_rep_pid[e_to_idx[(v, w)]]
                tris.append((spec1, spec2, spec3))

    # Unary filtering if o1==o2==o3 or degenerate identical edge specs
    # Note: if o1==o2==o3, check directly on allowed[o1]
    clean_tris = []
    for s1, s2, s3 in tris:
        o1, p1 = s1
        o2, p2 = s2
        o3, p3 = s3
        if o1 == o2 == o3:
            keep = 0
            for x in range(6):
                if (allowed[o1] >> x) & 1:
                    c1, c2, c3 = phi_list[p1][x], phi_list[p2][x], phi_list[p3][x]
                    if not ((forb_mask[c1][c2] >> c3) & 1):
                        keep |= 1 << x
            allowed[o1] = keep
            if keep == 0:
                print(f"  [{name}] UNSAT at unary triangle ({time.time()-t0:.3f}s)", flush=True)
                return "UNSAT", None
        else:
            clean_tris.append((o1, p1, o2, p2, o3, p3))

    orb_tris = [[] for _ in range(nO)]
    for tid, (o1, p1, o2, p2, o3, p3) in enumerate(clean_tris):
        orb_tris[o1].append(tid)
        if o2 != o1:
            orb_tris[o2].append(tid)
        if o3 != o1 and o3 != o2:
            orb_tris[o3].append(tid)

    # Search state
    val = [-1] * nO
    vdeg = [[0] * 6 for _ in range(nVO)]
    trail = []
    nodes = 0
    timed_out = False

    def restrict_mask(oid, new_m):
        old_m = allowed[oid]
        if new_m != old_m:
            trail.append(("M", oid, old_m))
            allowed[oid] = new_m
            if new_m == 0:
                return False
        return True

    def propagate_deg(vo):
        # Forward check & degree saturation pruning for vertex orbit vo
        d = vdeg[vo]
        touches = vo_touch_list[vo]
        dd_vo = delta_deg[vo]
        for cc in range(6):
            cur = d[cc]
            if cur > t_val:
                return False
            if cur == t_val:
                for oid2 in touches:
                    if val[oid2] == -1:
                        dd2 = dd_vo[oid2]
                        m = allowed[oid2]
                        new_m = m
                        tmp = m
                        while tmp:
                            lb = tmp & -tmp
                            x = lb.bit_length() - 1
                            tmp ^= lb
                            if dd2[x][cc] > 0:
                                new_m &= ~(1 << x)
                        if not restrict_mask(oid2, new_m):
                            return False
            else:
                max_add = 0
                min_add = 0
                for oid2 in touches:
                    if val[oid2] == -1:
                        dd2 = dd_vo[oid2]
                        tmp = allowed[oid2]
                        hi = 0
                        lo = 100
                        while tmp:
                            lb = tmp & -tmp
                            x = lb.bit_length() - 1
                            tmp ^= lb
                            v = dd2[x][cc]
                            if v > hi: hi = v
                            if v < lo: lo = v
                        max_add += hi
                        min_add += lo
                if cur + max_add < t_val or cur + min_add > t_val:
                    return False
        return True

    def set_orb(oid, x):
        if not ((allowed[oid] >> x) & 1):
            return False
        val[oid] = x
        trail.append(("V", oid, allowed[oid]))
        allowed[oid] = 1 << x

        # Update vertex degrees & check
        for vo in oid_to_vos[oid]:
            inc = delta_deg[vo][oid][x]
            d = vdeg[vo]
            for cc in range(6):
                d[cc] += inc[cc]
                if d[cc] > t_val:
                    return False
        for vo in oid_to_vos[oid]:
            if not propagate_deg(vo):
                return False

        # Triangle checks & propagation
        for tid in orb_tris[oid]:
            o1, p1, o2, p2, o3, p3 = clean_tris[tid]
            v1, v2, v3 = val[o1], val[o2], val[o3]
            if v1 != -1 and v2 != -1 and v3 != -1:
                c1, c2, c3 = phi_list[p1][v1], phi_list[p2][v2], phi_list[p3][v3]
                if (forb_mask[c1][c2] >> c3) & 1:
                    return False
            elif v1 != -1 and v2 != -1:
                c1, c2 = phi_list[p1][v1], phi_list[p2][v2]
                bm = back_mask[p3][forb_mask[c1][c2]]
                if allowed[o3] & bm:
                    if not restrict_mask(o3, allowed[o3] & ~bm):
                        return False
            elif v1 != -1 and v3 != -1:
                c1, c3 = phi_list[p1][v1], phi_list[p3][v3]
                bm = back_mask[p2][forb_mask[c1][c3]]
                if allowed[o2] & bm:
                    if not restrict_mask(o2, allowed[o2] & ~bm):
                        return False
            elif v2 != -1 and v3 != -1:
                c2, c3 = phi_list[p2][v2], phi_list[p3][v3]
                bm = back_mask[p1][forb_mask[c2][c3]]
                if allowed[o1] & bm:
                    if not restrict_mask(o1, allowed[o1] & ~bm):
                        return False
            else:
                # 1 assigned, check if other two are the SAME unassigned orbit!
                if v1 != -1 and o2 == o3:
                    c1 = phi_list[p1][v1]
                    m = allowed[o2]
                    new_m = 0
                    tmp = m
                    while tmp:
                        lb = tmp & -tmp
                        xx = lb.bit_length() - 1
                        tmp ^= lb
                        if not ((forb_mask[c1][phi_list[p2][xx]] >> phi_list[p3][xx]) & 1):
                            new_m |= lb
                    if not restrict_mask(o2, new_m):
                        return False
                elif v2 != -1 and o1 == o3:
                    c2 = phi_list[p2][v2]
                    m = allowed[o1]
                    new_m = 0
                    tmp = m
                    while tmp:
                        lb = tmp & -tmp
                        xx = lb.bit_length() - 1
                        tmp ^= lb
                        if not ((forb_mask[phi_list[p1][xx]][c2] >> phi_list[p3][xx]) & 1):
                            new_m |= lb
                    if not restrict_mask(o1, new_m):
                        return False
                elif v3 != -1 and o1 == o2:
                    c3 = phi_list[p3][v3]
                    m = allowed[o1]
                    new_m = 0
                    tmp = m
                    while tmp:
                        lb = tmp & -tmp
                        xx = lb.bit_length() - 1
                        tmp ^= lb
                        if not ((forb_mask[phi_list[p1][xx]][phi_list[p2][xx]] >> c3) & 1):
                            new_m |= lb
                    if not restrict_mask(o1, new_m):
                        return False
        return True

    def undo(mark):
        while len(trail) > mark:
            item = trail.pop()
            if item[0] == "V":
                _, oid, old_m = item
                x = val[oid]
                val[oid] = -1
                allowed[oid] = old_m
                for vo in oid_to_vos[oid]:
                    inc = delta_deg[vo][oid][x]
                    d = vdeg[vo]
                    for cc in range(6):
                        d[cc] -= inc[cc]
            else:
                _, oid, old_m = item
                allowed[oid] = old_m

    # Initial degree check
    for vo in range(nVO):
        if not propagate_deg(vo):
            print(f"  [{name}] UNSAT at initial degree check ({time.time()-t0:.3f}s)", flush=True)
            return "UNSAT", None

    sol = None

    def bt():
        nonlocal nodes, timed_out, sol
        nodes += 1
        if (nodes & 1023) == 0:
            if time.time() - t0 > time_limit or nodes >= node_limit:
                timed_out = True
                return False
        best_o = -1
        best_cnt = 10
        for o in range(nO):
            if val[o] == -1:
                cnt = allowed[o].bit_count()
                if cnt == 0:
                    return False
                if cnt < best_cnt:
                    best_cnt = cnt
                    best_o = o
                    if cnt == 1:
                        break
        if best_o == -1:
            sol = val[:]
            return True
        m = allowed[best_o]
        while m:
            lb = m & -m
            x = lb.bit_length() - 1
            m ^= lb
            mark = len(trail)
            if set_orb(best_o, x) and bt():
                return True
            undo(mark)
            if timed_out:
                return False
        return False

    if bt() and sol is not None:
        dt = time.time() - t0
        print(f"  [{name}] *** SAT FOUND in {dt:.3f}s (orbs={nO}, tris={len(clean_tris)}, nodes={nodes})!! ***", flush=True)
        adj = [[-1] * n for _ in range(n)]
        for ej, (u, v) in enumerate(edges):
            oid, pid = e_to_rep_pid[ej]
            adj[u][v] = adj[v][u] = phi_list[pid][sol[oid]]
        return "SAT", adj

    dt = time.time() - t0
    status = "TIMEOUT" if timed_out else "UNSAT"
    print(f"  [{name}] {status} in {dt:.3f}s (orbs={nO}, tris={len(clean_tris)}, nodes={nodes})", flush=True)
    return status, None


def verify_sat(adj, tag, check_forb=True):
    n = len(adj)
    t_val = (n - 1) // 6
    for u in range(n):
        cnts = [0] * 6
        for v in range(n):
            if u != v:
                cnts[adj[u][v]] += 1
        assert all(c == t_val for c in cnts), f"Balance failed at {u}: {cnts}"
    if not check_forb:
        print(f"    [SANITY PASS] ({tag}, n={n}): balanced=True", flush=True)
        return None
    res = has_rainbow_sub_2k3_bowtie(adj, n)
    print(f"    SAT VERIFICATION ({tag}, n={n}): balanced=True, has_2K3_or_Bowtie={res}", flush=True)
    if res is None:
        out_p = os.path.join(PROBES_DIR, f"classA_sat_{tag}.json")
        with open(out_p, "w", encoding="utf-8") as f:
            json.dump({"tag": tag, "n": n, "adj": adj}, f)
        print(f"    *** SAVED GENUINE COUNTEREXAMPLE TO {out_p}!! ***", flush=True)
    return res


def main():
    t_all = time.time()
    print("[Step 3: Fast Pure-Python Bitmask MRV Solver for Class A (m = 6)]", flush=True)

    auts = get_aut_fa()
    id_phi = (0, 1, 2, 3, 4, 5)
    ord2_phi = next(p for p in auts if p != id_phi and tuple(p[p[i]] for i in range(6)) == id_phi)
    ord3_phi = next(p for p in auts if p != id_phi and tuple(p[p[i]] for i in range(6)) != id_phi)

    s3 = list(itertools.permutations(range(3)))
    s3_phi_triv = [id_phi] * 6
    s3_phi_faith = []
    for p in s3:
        if p == (0, 1, 2): phi_p = id_phi
        elif p == (1, 2, 0): phi_p = ord3_phi
        elif p == (2, 0, 1): phi_p = tuple(ord3_phi[ord3_phi[i]] for i in range(6))
        elif p == (1, 0, 2): phi_p = ord2_phi
        elif p == (0, 2, 1): phi_p = tuple(ord3_phi[ord2_phi[i]] for i in range(6))
        elif p == (2, 1, 0): phi_p = tuple(ord3_phi[ord3_phi[ord2_phi[i]]] for i in range(6))
        s3_phi_faith.append(phi_p)

    # Sanity Checks
    print("\n[0] Sanity Checks (Empty-forb SAT reconstruction + Known UNSAT K25 Z6/S3 trivial):", flush=True)
    st_emp, adj_emp = solve_group_bitmask(
        "SANITY K25 Z4 trivial | EMPTY_FORB", 25,
        *make_group_pairs_z_m_blocks(6, 4, id_phi), [], time_limit=5.0
    )
    assert st_emp == "SAT" and adj_emp is not None
    verify_sat(adj_emp, "SANITY_K25_Z4_empty", check_forb=False)

    st_z6, _ = solve_group_bitmask(
        "SANITY K25 Z6 trivial | FORB_FA", 25,
        *make_group_pairs_z_m_blocks(4, 6, id_phi), FORB_FA, time_limit=10.0
    )
    assert st_z6 == "UNSAT"
    st_s3, _ = solve_group_bitmask(
        "SANITY K25 S3 trivial | FORB_FA", 25,
        *make_group_s3_blocks(4, s3_phi_triv), FORB_FA, time_limit=10.0
    )
    assert st_s3 == "UNSAT"

    # Part A: Cyclic Z_37, Z_49, Z_61
    print("\n[Part A] Cyclic Z_37, Z_49, Z_61 (FORB_FA and CORE7):", flush=True)
    found_sat = []
    for n_cyc in (37, 49, 61):
        for fname, flist in (("FORB_FA", FORB_FA), ("CORE7", CORE7)):
            st, adj = solve_cyclic_bitmask(n_cyc, flist, fname, time_limit=30.0, node_limit=2_000_000)
            if n_cyc == 37:
                assert st == "UNSAT", f"Expected UNSAT on Z_37 {fname}, got {st}"
            if st == "SAT":
                res = verify_sat(adj, f"cyclic_Z{n_cyc}_{fname}")
                if res is None:
                    found_sat.append(f"cyclic_Z{n_cyc}_{fname}")

    # Part B: Group-Equivariant K_25 and K_37
    print("\n[Part B] Group-Equivariant K_25 (1+24) and K_37 (1+36) (FORB_FA):", flush=True)
    configs = [
        ("K25 Z4 trivial", 25, *make_group_pairs_z_m_blocks(6, 4, id_phi)),
        ("K25 Z4->ord2", 25, *make_group_pairs_z_m_blocks(6, 4, ord2_phi)),
        ("K25 Z2xZ2 trivial", 25, *make_group_z2_x_z2(6, (id_phi, id_phi))),
        ("K25 Z2xZ2->(ord2,id)", 25, *make_group_z2_x_z2(6, (ord2_phi, id_phi))),
        ("K25 Z3 trivial", 25, *make_group_pairs_z_m_blocks(8, 3, id_phi)),
        ("K25 Z3->ord3", 25, *make_group_pairs_z_m_blocks(8, 3, ord3_phi)),
        ("K25 Z6->ord3", 25, *make_group_pairs_z_m_blocks(4, 6, ord3_phi)),
        ("K25 Z6->ord2", 25, *make_group_pairs_z_m_blocks(4, 6, ord2_phi)),
        ("K25 S3 faithful", 25, *make_group_s3_blocks(4, s3_phi_faith)),
        ("K37 Z6 trivial", 37, *make_group_pairs_z_m_blocks(6, 6, id_phi)),
        ("K37 Z6->ord3", 37, *make_group_pairs_z_m_blocks(6, 6, ord3_phi)),
        ("K37 Z6->ord2", 37, *make_group_pairs_z_m_blocks(6, 6, ord2_phi)),
        ("K37 S3 trivial", 37, *make_group_s3_blocks(6, s3_phi_triv)),
        ("K37 S3 faithful", 37, *make_group_s3_blocks(6, s3_phi_faith)),
    ]
    for cname, nn, vp, pp in configs:
        st, adj = solve_group_bitmask(f"{cname} | FORB_FA", nn, vp, pp, FORB_FA, time_limit=30.0, node_limit=1_000_000)
        if st == "SAT":
            res = verify_sat(adj, cname.replace(" ", "_").replace("->", "_"))
            if res is None:
                found_sat.append(cname)

    print(f"\nCompleted Step 3 in {time.time() - t_all:.2f}s. Genuine Class A SAT hits: {found_sat}", flush=True)


if __name__ == "__main__":
    main()
