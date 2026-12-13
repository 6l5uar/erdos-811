r"""
Stage 3B: Exhaustive Abelian (Z_25, Z_5 x Z_5) & Fast O(n)-Delta Kempe-Switch SA Search
for Class A ({2K_3, Bowtie}-free, m = 6) on K_25 (t = 4) and K_13 (t = 2).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import sys
import time
from collections import defaultdict
import numpy as np

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from phase2_classA_exact_edge_milp import FORB_FA


def find_aut_and_relabel_reps(forb_list):
    forb_set = {tuple(sorted(x)) for x in forb_list}
    aut = []
    reps = []
    seen_imgs = set()
    for p in itertools.permutations(range(6)):
        img = frozenset(tuple(sorted((p[a], p[b], p[c]))) for a, b, c in forb_set)
        if img == forb_set:
            aut.append(p)
        if img not in seen_imgs:
            seen_imgs.add(img)
            reps.append(img)
    return aut, reps


def part_a_abelian_exhaustive(forb_reps):
    print("[Part A: Exhaustive Z_25 & Z_5 x Z_5 Balanced 6-Coloring Search vs Class A]", flush=True)
    # Build antipodal difference pairs (0..11) for Z_25 and Z_5^2
    structures = []

    # 1. Z_25
    pairs25 = [(d, 25 - d) for d in range(1, 13)]
    elem_to_pid25 = {}
    for pid, (a, b) in enumerate(pairs25):
        elem_to_pid25[a] = pid
        elem_to_pid25[b] = pid
    tri_mult25 = defaultdict(int)
    for u in range(1, 25):
        for v in range(u + 1, 25):
            if v == 25 - u:
                continue
            d1, d2, d3 = elem_to_pid25[u], elem_to_pid25[v], elem_to_pid25[(v - u) % 25]
            if d1 != d2 and d2 != d3 and d1 != d3:
                tri_mult25[tuple(sorted((d1, d2, d3)))] += 1
    structures.append(("Z_25", list(tri_mult25.items())))

    # 2. Z_5 x Z_5
    nz = [(x, y) for x in range(5) for y in range(5) if not (x == 0 and y == 0)]
    seen = set()
    pairs55 = []
    elem_to_pid55 = {}
    for a in nz:
        if a in seen:
            continue
        b = ((-a[0]) % 5, (-a[1]) % 5)
        pid = len(pairs55)
        pairs55.append((a, b))
        elem_to_pid55[a] = pid
        elem_to_pid55[b] = pid
        seen.add(a); seen.add(b)
    assert len(pairs55) == 12
    tri_mult55 = defaultdict(int)
    for i, u in enumerate(nz):
        for v in nz[i + 1 :]:
            diff = ((v[0] - u[0]) % 5, (v[1] - u[1]) % 5)
            if diff == (0, 0):
                continue
            d1, d2, d3 = elem_to_pid55[u], elem_to_pid55[v], elem_to_pid55[diff]
            if d1 != d2 and d2 != d3 and d1 != d3:
                tri_mult55[tuple(sorted((d1, d2, d3)))] += 1
    structures.append(("Z_5 x Z_5", list(tri_mult55.items())))

    # Generate all 10,395 partitions of {0..11} into 6 pairs of size 2
    # Recursively pair the smallest unused element with any later unused element
    all_parts = []
    used = [False] * 12
    cur = []

    def gen_parts():
        for i in range(12):
            if not used[i]:
                first = i
                break
        else:
            all_parts.append(tuple(cur))
            return
        used[first] = True
        for j in range(first + 1, 12):
            if not used[j]:
                used[j] = True
                cur.append((first, j))
                gen_parts()
                cur.pop()
                used[j] = False
        used[first] = False

    gen_parts()
    assert len(all_parts) == 10395

    # Precompute bitmask reps (20 triples -> 20-bit int)
    tri_list = list(itertools.combinations(range(6), 3))
    tri_idx = {t: k for k, t in enumerate(tri_list)}
    forb_masks = [sum(1 << tri_idx[t] for t in rep) for rep in forb_reps]

    for gname, tri_items in structures:
        t_s = time.time()
        min_distinct = 99
        min_forb_distinct = 99
        min_forb_mult = 10 ** 9
        best_part = None
        for part in all_parts:
            p2c = [0] * 12
            for c, (a, b) in enumerate(part):
                p2c[a] = c
                p2c[b] = c
            present_mask = 0
            cnt_by_tri = [0] * 20
            for (d1, d2, d3), mult in tri_items:
                c1, c2, c3 = p2c[d1], p2c[d2], p2c[d3]
                if c1 != c2 and c2 != c3 and c1 != c3:
                    a, b, c = sorted((c1, c2, c3))
                    ti = tri_idx[(a, b, c)]
                    present_mask |= (1 << ti)
                    cnt_by_tri[ti] += mult
            n_dist = bin(present_mask).count("1")
            if n_dist < min_distinct:
                min_distinct = n_dist
            for fm in forb_masks:
                hit_m = present_mask & fm
                hd = bin(hit_m).count("1")
                if hd < min_forb_distinct:
                    min_forb_distinct = hd
                hm = 0
                for ti in range(20):
                    if (hit_m >> ti) & 1:
                        hm += cnt_by_tri[ti]
                if hm < min_forb_mult:
                    min_forb_mult = hm
                    best_part = part
                if hm == 0:
                    print(f"  FOUND ZERO-FORB_FA IN {gname}!! part={part}", flush=True)
        print(
            f"  {gname:10s} (10,395 partitions, {time.time()-t_s:.2f}s): min distinct rainbow triples = {min_distinct}/20, "
            f"min FORB_FA triples = {min_forb_distinct}/10, min weighted hits/vertex = {min_forb_mult} (best={best_part})",
            flush=True,
        )


def count_forb_full(col, forb_lut, n):
    tot = 0
    for u in range(n):
        ru = col[u]
        for v in range(u + 1, n):
            cuv = ru[v]
            rv = col[v]
            for w in range(v + 1, n):
                tot += forb_lut[cuv, ru[w], rv[w]]
    return tot


def run_kempe_sa(n, forb_lut, forb_reps_lut, seconds, seed):
    rng = np.random.default_rng(seed)
    t_deg = (n - 1) // 6
    # Initialize balanced cyclic coloring on K_n
    half = (n - 1) // 2
    diffs = np.repeat(np.arange(6), t_deg)
    rng.shuffle(diffs)
    col = np.zeros((n, n), dtype=np.int32)
    for u in range(n):
        for d in range(1, half + 1):
            v = (u + d) % n
            c = int(diffs[d - 1])
            col[u, v] = col[v, u] = c

    cur = count_forb_full(col, forb_lut, n)
    best = cur
    best_col = col.copy()
    t0 = time.time()
    moves = 0
    while time.time() - t0 < seconds and best > 0:
        u1 = int(rng.integers(0, n))
        v1 = int(rng.integers(0, n - 1))
        if v1 >= u1:
            v1 += 1
        c1 = int(col[u1, v1])
        # Find u2 with col[u2, v1] != c1, then v2 with col[u2, v2] == c1 and col[u1, v2] == c2
        cands_u2 = [x for x in range(n) if x != u1 and x != v1 and col[x, v1] != c1]
        if not cands_u2:
            continue
        u2 = int(cands_u2[rng.integers(len(cands_u2))])
        c2 = int(col[u2, v1])
        cands_v2 = [y for y in range(n) if y != u1 and y != v1 and y != u2 and col[u2, y] == c1 and col[u1, y] == c2]
        if not cands_v2:
            continue
        v2 = int(cands_v2[rng.integers(len(cands_v2))])

        # Compute exact O(n) delta across triangles touching {u1, v1, u2, v2}:
        # Flipping 4 edges: e1=(u1,v1): c1->c2, e2=(u2,v2): c1->c2, e3=(u1,v2): c2->c1, e4=(u2,v1): c2->c1.
        # Notice (u1,u2) and (v1,v2) do not change! Any triangle with 2 vertices among {u1,v1,u2,v2} touching 1 flipped edge
        # changes; plus the 4 internal triangles in {u1,v1,u2,v2} have 2 flipped edges AND 1 unflipped edge (or wait:
        # inside {u1,v1,u2,v2}, every triangle uses {e1,e2,e3,e4}: specifically (u1,v1,v2), (u1,v1,u2), (u2,v2,u1), (u2,v2,v1)!
        # Handle outside w not in {u1,v1,u2,v2} cleanly + 4 inside triangles!).
        delta = 0
        # 1) External w
        for w in range(n):
            if w == u1 or w == v1 or w == u2 or w == v2:
                continue
            cu1, cv1, cu2, cv2 = int(col[u1, w]), int(col[v1, w]), int(col[u2, w]), int(col[v2, w])
            old_t = forb_lut[c1, cu1, cv1] + forb_lut[c1, cu2, cv2] + forb_lut[c2, cu1, cv2] + forb_lut[c2, cu2, cv1]
            new_t = forb_lut[c2, cu1, cv1] + forb_lut[c2, cu2, cv2] + forb_lut[c1, cu1, cv2] + forb_lut[c1, cu2, cv1]
            delta += int(new_t - old_t)
        # 2) 4 internal triangles on {u1, v1, u2, v2}
        cu1u2 = int(col[u1, u2])
        cv1v2 = int(col[v1, v2])
        # (u1, v1, v2): (c1, c2, cv1v2) -> (c2, c1, cv1v2) [same!]
        # (u1, u2, v2): (c2, c1, cu1u2) -> (c1, c2, cu1u2) [same!]
        # Symmetrical swap leaves all 4 internal triple multisets unchanged!! Wait: verify (u1, v1, u2): (c1, c2, cu1u2) -> (c2, c1, cu1u2), identical!

        moves += 1
        frac = (time.time() - t0) / seconds
        temp = max(0.25, 12.0 * (1.0 - frac))
        if delta <= 0 or rng.random() < np.exp(-delta / temp):
            col[u1, v1] = col[v1, u1] = c2
            col[u2, v2] = col[v2, u2] = c2
            col[u1, v2] = col[v2, u1] = c1
            col[u2, v1] = col[v1, u2] = c1
            cur += delta
            if cur < best:
                best = cur
                best_col = col.copy()

    exact_best = count_forb_full(best_col, forb_lut, n)
    # Also check best over ALL S_6 relabelings of best_col!
    min_relab = exact_best
    for r_lut in forb_reps_lut:
        val = count_forb_full(best_col, r_lut, n)
        if val < min_relab:
            min_relab = val
    return exact_best, min_relab, moves, best_col


def make_forb_lut(forb_set):
    lut = np.zeros((6, 6, 6), dtype=np.int32)
    for a, b, c in forb_set:
        for p in itertools.permutations((a, b, c)):
            lut[p[0], p[1], p[2]] = 1
    return lut


def main():
    t0 = time.time()
    print("[Stage 3B: K_25 Class A ({2K_3, Bowtie}, m = 6) Algebraic & Kempe SA Search]", flush=True)
    aut, forb_reps = find_aut_and_relabel_reps(FORB_FA)
    print(f"  |Aut(FORB_FA)|={len(aut)}, distinct S_6 relabelings={len(forb_reps)}", flush=True)
    part_a_abelian_exhaustive(forb_reps)

    print("\n[Part B: Incremental O(n)-Delta Kempe-Switch SA on K_13 (t=2) and K_25 (t=4)]", flush=True)
    forb_lut = make_forb_lut({tuple(sorted(x)) for x in FORB_FA})
    forb_reps_lut = [make_forb_lut(rep) for rep in forb_reps]

    best13, rel13, mv13, _ = run_kempe_sa(13, forb_lut, forb_reps_lut, seconds=3.0, seed=101)
    print(f"  K_13 (t=2, 3s, {mv13} moves): min FORB_FA = {best13}, min over S_6 relabels = {rel13}", flush=True)

    overall_best = 10 ** 9
    for restart in range(5):
        b25, rel25, mv25, col25 = run_kempe_sa(25, forb_lut, forb_reps_lut, seconds=3.0, seed=200 + restart)
        print(f"  K_25 (t=4) restart {restart} (3s, {mv25} moves): min FORB_FA = {b25}, min over S_6 relabels = {rel25}", flush=True)
        if min(b25, rel25) < overall_best:
            overall_best = min(b25, rel25)
        if b25 == 0 or rel25 == 0:
            for u in range(25):
                cnts = [int(np.sum(col25[u] == c)) for c in range(6)]
                assert cnts == [4] * 6
            print("  COUNTEREXAMPLE FOUND!! Balanced K_25 6-coloring matrix:", flush=True)
            print(col25.tolist(), flush=True)
            break

    print(f"\n  Overall K_25 best FORB_FA = {overall_best}, Completed Stage 3B in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
