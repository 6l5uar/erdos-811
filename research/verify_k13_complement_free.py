"""
Standalone exhaustive proof (0 external dependencies) that NO balanced 6-edge-coloring
of K_13 (t = 2) has a complement-free rainbow triangle palette set.

Consequence:
- Closes the open K_13 complement-free base search from erdosproblemaday.com/report/811.
- Combined with the lexicographic-square lemma (for both 2K_3 and Bowtie), NO balanced
  6-coloring of K_13 can lexicographically amplify to avoid rainbow 2K_3 or rainbow Bowtie.
"""
import itertools
import json
import os
import time

RESEARCH_DIR = os.path.dirname(os.path.abspath(__file__))
ALL3 = list(itertools.combinations(range(6), 3))


def enumerate_maximal_comp_free_orbits():
    comp_pairs = []
    seen = set()
    for t in ALL3:
        if t in seen:
            continue
        c = tuple(sorted(set(range(6)) - set(t)))
        comp_pairs.append((t, c))
        seen.add(t)
        seen.add(c)
    assert len(comp_pairs) == 10

    def canon(F):
        best = None
        for p in itertools.permutations(range(6)):
            img = tuple(sorted(tuple(sorted((p[a], p[b], p[c]))) for a, b, c in F))
            if best is None or img < best:
                best = img
        return best

    orbits = {}
    for mask in range(1024):
        F = {comp_pairs[i][1 if (mask >> i) & 1 else 0] for i in range(10)}
        cf = canon(F)
        orbits[cf] = orbits.get(cf, 0) + 1
    return sorted(orbits.items())


def solve_k13_palette_family(allowed_triples):
    forb = [t for t in ALL3 if t not in allowed_triples]
    forb_mask = [[0] * 6 for _ in range(6)]
    for a, b, c in forb:
        forb_mask[a][b] |= 1 << c
        forb_mask[b][a] |= 1 << c
        forb_mask[a][c] |= 1 << b
        forb_mask[c][a] |= 1 << b
        forb_mask[b][c] |= 1 << a
        forb_mask[c][b] |= 1 << a

    n = 13
    adj = [[-1] * n for _ in range(n)]
    deg = [[0] * 6 for _ in range(n)]
    allowed = [[63] * n for _ in range(n)]
    trail = []

    def set_edge(u, v, c):
        adj[u][v] = adj[v][u] = c
        deg[u][c] += 1
        deg[v][c] += 1
        trail.append(("E", u, v, c))
        if deg[u][c] > 2 or deg[v][c] > 2:
            return False
        for x in (u, v):
            if deg[x][c] == 2:
                bit = ~(1 << c)
                for y in range(n):
                    if y != x and adj[x][y] == -1 and (allowed[x][y] & (1 << c)):
                        trail.append(("M", x, y, allowed[x][y]))
                        allowed[x][y] &= bit
                        allowed[y][x] &= bit
                        if allowed[x][y] == 0:
                            return False
        for w in range(n):
            if w == u or w == v:
                continue
            cuw, cvw = adj[u][w], adj[v][w]
            if cuw != -1 and cvw == -1:
                fm = forb_mask[c][cuw]
                if allowed[v][w] & fm:
                    trail.append(("M", v, w, allowed[v][w]))
                    allowed[v][w] &= ~fm
                    allowed[w][v] &= ~fm
                    if allowed[v][w] == 0:
                        return False
            elif cvw != -1 and cuw == -1:
                fm = forb_mask[c][cvw]
                if allowed[u][w] & fm:
                    trail.append(("M", u, w, allowed[u][w]))
                    allowed[u][w] &= ~fm
                    allowed[w][u] &= ~fm
                    if allowed[u][w] == 0:
                        return False
            elif cuw != -1 and cvw != -1:
                if forb_mask[c][cuw] & (1 << cvw):
                    return False
        for x in range(n):
            for col in range(6):
                need = 2 - deg[x][col]
                if need > 0:
                    avail = 0
                    bit = 1 << col
                    for y in range(n):
                        if y != x and adj[x][y] == -1 and (allowed[x][y] & bit):
                            avail += 1
                    if avail < need:
                        return False
        return True

    def undo(mark):
        while len(trail) > mark:
            item = trail.pop()
            if item[0] == "E":
                _, u, v, c = item
                adj[u][v] = adj[v][u] = -1
                deg[u][c] -= 1
                deg[v][c] -= 1
            else:
                _, u, v, oldm = item
                allowed[u][v] = allowed[v][u] = oldm

    # WLOG fix vertex 0's 12 incident edges (2 of each color)
    for c in range(6):
        if not set_edge(0, 1 + 2 * c, c):
            return "UNSAT", 0
        if not set_edge(0, 2 + 2 * c, c):
            return "UNSAT", 0

    nodes = 0

    def bt():
        nonlocal nodes
        nodes += 1
        best_e = None
        best_cnt = 10
        for u in range(1, n):
            for v in range(u + 1, n):
                if adj[u][v] == -1:
                    cnt = allowed[u][v].bit_count()
                    if cnt == 0:
                        return "UNSAT"
                    if cnt < best_cnt:
                        best_cnt = cnt
                        best_e = (u, v)
                        if cnt == 1:
                            break
            if best_cnt == 1:
                break
        if best_e is None:
            for x in range(n):
                assert [adj[x].count(c) for c in range(6)] == [2] * 6
            return "SAT"
        u, v = best_e
        mask = allowed[u][v]
        for c in range(6):
            if mask & (1 << c):
                mark = len(trail)
                if set_edge(u, v, c):
                    if bt() == "SAT":
                        return "SAT"
                undo(mark)
        return "UNSAT"

    return bt(), nodes


if __name__ == "__main__":
    t0 = time.time()
    st_san, n_san = solve_k13_palette_family(set(ALL3))
    assert st_san == "SAT"
    orbits = enumerate_maximal_comp_free_orbits()
    assert len(orbits) == 13 and sum(sz for _, sz in orbits) == 1024
    summary = []
    total_nodes = 0
    for idx, (cf, sz) in enumerate(orbits, 1):
        F = set(cf)
        cdegs = sorted(sum(1 for t in F if c in t) for c in range(6))
        t1 = time.time()
        st, nodes = solve_k13_palette_family(F)
        dt = time.time() - t1
        assert st == "UNSAT"
        total_nodes += nodes
        summary.append({
            "orbit": idx,
            "orbit_size": sz,
            "color_degrees": cdegs,
            "status": st,
            "nodes": nodes,
            "seconds": round(dt, 4),
            "triples": [list(t) for t in cf],
        })
        print(f"  Orbit {idx:2d}/13 (size={sz:3d}, cdegs={cdegs}): {st} in {nodes:6d} nodes ({dt:.3f}s)")
    print(f"\nALL 13 ORBITS (1024/1024 maximal complement-free families) PROVED UNSAT ON K_13! total_nodes={total_nodes}, time={time.time()-t0:.2f}s")
    out_path = os.path.join(RESEARCH_DIR, "k13_complement_free_unsat.json")
    with open(out_path, "w") as f:
        json.dump({"sanity_all20": {"status": st_san, "nodes": n_san}, "total_nodes": total_nodes, "orbits": summary}, f, indent=2)
    print(f"Saved {out_path}")
