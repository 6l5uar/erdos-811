#!/usr/bin/env python3
"""Quick follow-up to Expedition 2: Rainbow-K_4-Rooted 6-Vertex Gluing + PSD/LP Check!

On fixed rainbow K_4 root {0,1,2,3} (all 6 colors 0..5), there are 507 valid
Bowtie-free M=0 5-vertex flags (25 S_4-orbits!).
We test:
  1. Exact 507x507 gluing compatibility matrix (can F_i and F_j glue via some c_45 in 0..5
     into a Bowtie-free M=0 K_6?).
  2. Exact 6-vertex balance equation + PSD matrix on the 507 flags (or 25 S_4-orbit density vector):
     In ANY Bowtie-free M=0 balanced 6-coloring limit (graphon) with K_4 density > 0,
     conditioning on a uniform random rainbow K_4 gives a probability distribution q on the
     25 S_4-orbits of 5v flags such that:
       (a) For each color c in 0..5 and each vertex u in {0,1,2,3},
           E_{f ~ q}[ 1_{f[u] == c} ] = 1/6  (exact balance!).
       (b) The 2-flag pair matrix P[i, j] = Pr[f4=i, f5=j | root = K_4] (averaged over S_4)
           satisfies:
             - P symmetric, P >= 0, sum P = 1, rowsum(P) = q_full,
             - P[i, j] = 0 whenever compat_cnt[i, j] == 0 (no valid c_45!),
             - P >> 0 (PSD!).
       (c) EVEN STRONGER: decompose P[i, j] = sum_{c=0}^5 P_c[i, j] where P_c[i, j] = 0
           unless (F_i, F_j, c) is a valid Bowtie-free M=0 K_6!
           Then balance of vertex 4 says:
             for each flag i and each color c in 0..5,
             sum_j P_c[i, j] = (1/6) * q_full[i]  (exact balance of color c at vertex 4!).
     Wait: if this tiny 6-vertex K_4-rooted system is INFEASIBLE, then K_4 = 0 in EVERY
     Bowtie-free M=0 balanced 6-coloring — which COMBINED with our already-verified exact
     Flag5+PSD certificate `Bowtie_M0_K4free_infeas` INSTANTLY kills `Bowtie-free & M = 0`!!
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import itertools
import collections
import time
import numpy as np
import cvxpy as cp

t0 = time.time()
m = 6
k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
k4_col = {e: i for i, e in enumerate(k4_edges)}
cmat4 = [[0] * 4 for _ in range(4)]
for (u, v), c in k4_col.items():
    cmat4[u][v] = cmat4[v][u] = c

# 1. Enumerate all 507 valid Bowtie-free M=0 5v flags on rainbow K_4
valid_flags = []
for f in itertools.product(range(m), repeat=4):
    ok = True
    for a, b in itertools.combinations(range(4), 2):
        if f[a] == f[b] == cmat4[a][b]:
            ok = False; break
    if not ok: continue
    for (a1, a2), (b1, b2) in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
        if len({cmat4[a1][a2], cmat4[b1][b2], f[0], f[1], f[2], f[3]}) == 6:
            ok = False; break
    if not ok: continue
    for c in range(4):
        others = [v for v in range(4) if v != c]
        for d in others:
            a1, a2 = [v for v in others if v != d]
            if len({cmat4[c][a1], cmat4[c][a2], cmat4[a1][a2], cmat4[c][d], f[c], f[d]}) == 6:
                ok = False; break
        if not ok: break
    if ok:
        valid_flags.append(f)

nF = len(valid_flags)
print(f"Valid 5v flags on rainbow K_4: {nF} ({time.time()-t0:.2f}s)")

# 2. Compute S_4 action on flags and colors
s4_perms = []
for p in itertools.permutations(range(4)):
    cp_map = [0] * 6
    for (u, v), ci in k4_col.items():
        pu, pv = (p[u], p[v]) if p[u] < p[v] else (p[v], p[u])
        cp_map[ci] = k4_col[(pu, pv)]
    s4_perms.append((p, cp_map))

def orb_rep(f):
    best = None
    for p, cp_map in s4_perms:
        nf = [0] * 4
        for u in range(4):
            nf[p[u]] = cp_map[f[u]]
        t = tuple(nf)
        if best is None or t < best:
            best = t
    return best

orb_map = collections.defaultdict(list)
flag_orb = [0] * nF
rep_to_oid = {}
orb_reps = []
for idx, f in enumerate(valid_flags):
    rep = orb_rep(f)
    if rep not in rep_to_oid:
        rep_to_oid[rep] = len(orb_reps)
        orb_reps.append(rep)
    oid = rep_to_oid[rep]
    flag_orb[idx] = oid
    orb_map[oid].append(idx)
nO = len(orb_reps)
print(f"S_4 orbits: {nO}")

# First test: just 1-flag balance LP on the 25 S_4 orbits!
# Note: by S_4 averaging, for every u in 0..3 and c in 0..5, Pr[f[u] == c] = 1/6.
# Since S_4 acts transitively on {0..3} and on the 6 edges (hence colors 0..5!),
# wait: sum_{u=0}^3 1_{f[u]==c} is automatically uniform over c! So 1-flag balance is ALWAYS satisfied!
# (Let's check anyway: every orbit has avg 4/6 = 2/3 occurrences of each color.)

# 3. Build EXACT compatibility bitmask (6-bit mask of valid c_45) for all 507 x 507 pairs!
# First precompute all 60 bowties on 6 vertices using BOTH 4 and 5, classified by edge locations.
t1 = time.time()
bt_45 = []
for c in range(6):
    others = [v for v in range(6) if v != c]
    for p1 in itertools.combinations(others, 2):
        rem = [v for v in others if v not in p1]
        for p2 in itertools.combinations(rem, 2):
            if p1 < p2:
                verts = (c, p1[0], p1[1], p2[0], p2[1])
                if 4 in verts and 5 in verts:
                    a1, a2 = p1
                    b1, b2 = p2
                    es = [tuple(sorted(e)) for e in [(c, a1), (c, a2), (a1, a2), (c, b1), (c, b2), (b1, b2)]]
                    k4m = 0
                    f_list = []
                    g_list = []
                    has45 = False
                    for x, y in es:
                        if y < 4:
                            k4m |= (1 << cmat4[x][y])
                        elif y == 4:
                            f_list.append(x)
                        elif x == 4:
                            has45 = True
                        else:
                            g_list.append(x)
                    bt_45.append((k4m, tuple(f_list), tuple(g_list), has45))

# Separate bt_45 into:
#   - has45 == False (blocks ALL 6 colors c_45 if the other 5 edges are distinct outside k4m!)
#   - has45 == True  (blocks the SINGLE missing color c_45 if the other 5 edges are distinct outside k4m!)
bt_all = [(k4m, fl, gl) for k4m, fl, gl, h in bt_45 if not h]
bt_one = [(k4m, fl, gl) for k4m, fl, gl, h in bt_45 if h]
print(f"bt_45 split: {len(bt_all)} no-(4,5) bowties, {len(bt_one)} with-(4,5) bowties")

# Precompute valid masks using numpy arrays for speed!
f_arr = np.array(valid_flags, dtype=np.int32)  # (nF, 4)
# For each flag i, precompute mono-triangle mask: for each color c, bitmask of flags j with some u where f[u]==g[u]==c
mono_forbid = np.zeros((nF, nF), dtype=np.int32)
for u in range(4):
    for c in range(6):
        mask_u = (f_arr[:, u] == c)
        if np.any(mask_u):
            idx_u = np.where(mask_u)[0]
            mono_forbid[np.ix_(idx_u, idx_u)] |= (1 << c)

# Precompute bt_all: pairs (i, j) forbidden for ALL c_45
pair_dead = np.zeros((nF, nF), dtype=bool)
for k4m, fl, gl in bt_all:
    # Since k4m + fl + gl has 6 edges, we need all edges distinct and disjoint from k4m!
    # Filter flags valid for (k4m, fl)
    # Build bitmask of colors of fl for each flag
    f_ok = np.ones(nF, dtype=bool)
    fm = np.full(nF, k4m, dtype=np.int32)
    for u in fl:
        bit = 1 << f_arr[:, u]
        f_ok &= ((fm & bit) == 0)
        fm |= bit
    g_ok = np.ones(nF, dtype=bool)
    gm = np.full(nF, k4m, dtype=np.int32)
    for u in gl:
        bit = 1 << f_arr[:, u]
        g_ok &= ((gm & bit) == 0)
        gm |= bit
    fi = np.where(f_ok)[0]
    gi = np.where(g_ok)[0]
    if len(fi) and len(gi):
        f_ext = fm[fi] ^ k4m
        g_ext = gm[gi] ^ k4m
        disj = (f_ext[:, None] & g_ext[None, :]) == 0
        pair_dead[np.ix_(fi, gi)] |= disj

# Precompute bt_one: pairs (i, j) forbidden for specific missing color c_45 = (63 ^ (fm | gm))
bt_forbid = mono_forbid.copy()
bt_forbid[pair_dead] |= 63
for k4m, fl, gl in bt_one:
    f_ok = np.ones(nF, dtype=bool)
    fm = np.full(nF, k4m, dtype=np.int32)
    for u in fl:
        bit = 1 << f_arr[:, u]
        f_ok &= ((fm & bit) == 0)
        fm |= bit
    g_ok = np.ones(nF, dtype=bool)
    gm = np.full(nF, k4m, dtype=np.int32)
    for u in gl:
        bit = 1 << f_arr[:, u]
        g_ok &= ((gm & bit) == 0)
        gm |= bit
    fi = np.where(f_ok)[0]
    gi = np.where(g_ok)[0]
    if len(fi) and len(gi):
        f_ext = fm[fi] ^ k4m
        g_ext = gm[gi] ^ k4m
        disj = (f_ext[:, None] & g_ext[None, :]) == 0
        union_m = k4m | f_ext[:, None] | g_ext[None, :]
        miss = 63 ^ union_m
        # Where disj is True, miss has exact 1 bit!
        ii, jj = np.where(disj)
        bt_forbid[fi[ii], gi[jj]] |= miss[ii, jj]

# Make sure bt_forbid is symmetric (since swapping 4 and 5 swaps f and g!)
assert np.array_equal(bt_forbid, bt_forbid.T), "bt_forbid not symmetric!"
valid_mask = 63 ^ bt_forbid
compat_cnt = np.zeros((nF, nF), dtype=np.int32)
for c in range(6):
    compat_cnt += (valid_mask >> c) & 1
print(f"Built exact 507x507 valid_mask in {time.time()-t1:.2f}s:")
print(f"  Zero-compat pairs: {int(np.sum(compat_cnt == 0))}/{nF*nF} ({100*np.sum(compat_cnt==0)/(nF*nF):.1f}%)")
print(f"  Zero-diag entries: {int(np.sum(np.diag(compat_cnt) == 0))}/{nF}")
print(f"  Dead flags (row sum 0): {int(np.sum(compat_cnt.sum(axis=1) == 0))}/{nF}")
print(f"  Dead orbits: {[oid for oid in range(nO) if all(compat_cnt[i].sum()==0 for i in orb_map[oid])]}")
vals, cnts = np.unique(compat_cnt, return_counts=True)
print(f"  compat_cnt hist: {dict(zip(vals.tolist(), cnts.tolist()))}")

# 4. Also check 5-vertex-rooted compatibility:
# Given a pair (f, g) with c45 in valid_mask[i, j], check the S_4-averaged flag-orbit transition LP!
# Build S_4-orbit transition variables: x[o1, o2] for o1 <= o2 (sym) represents Pr[orb(f4)=o1, orb(f5)=o2].
# Even stronger: test FULL 507x507? Too big for 1-core CLARABEL, so first test the 25-orbit LP WITH:
#   - 6-color balance at vertex 4: for each orbit o1, sum_{o2} sum_{c} P_c(o1, o2) = q[o1],
#     AND for each flag i in valid_flags and each c in 0..5, sum_j P_c[i,j] = (1/6) q_i!
# First test an ultra-fast S_4-symmetric 25-orbit PSD matrix check!
# Under S_4 symmetry, the 25x25 quotient matrix Q[o1, o2] = sum_{i in o1, j in o2} P[i, j]
# must satisfy:
#   - Q >= 0, Q symmetric, sum Q = 1
#   - Q[o1, o2] = 0 if NO (i in o1, j in o2) has compat_cnt[i, j] > 0!
#   - Q >> 0 (wait: P >> 0 implies Q = B^T P B >> 0!).
# Also decompose by color c! Even stronger: check the FULL S_4-averaged (f_i, f_j, c) LP on 25x25 orbits?
# Wait: test the exact per-flag color-balance LP on ALL 507 flags? No, wait — we can group (i, j) by S_4 orbits on PAIRS!
# How many S_4 orbits on pairs (i, j) with valid_mask[i, j] > 0?
flag_to_idx = {f: i for i, f in enumerate(valid_flags)}
s4_act = np.zeros((24, nF), dtype=np.int32)
for pi, (p, cp_map) in enumerate(s4_perms):
    for i, f in enumerate(valid_flags):
        nf = [0] * 4
        for u in range(4):
            nf[p[u]] = cp_map[f[u]]
        s4_act[pi, i] = flag_to_idx[tuple(nf)]

# Also color action of s4_perms on c_45 (0..5)
s4_cact = np.array([cp_map for _, cp_map in s4_perms], dtype=np.int32)

# Check feasibility of S_4-invariant 507x507 matrix P_c? First check the 25-orbit Q!
allowed_orb = np.zeros((nO, nO), dtype=bool)
for o1 in range(nO):
    for o2 in range(nO):
        if np.any(compat_cnt[np.ix_(orb_map[o1], orb_map[o2])] > 0):
            allowed_orb[o1, o2] = True
print(f"  25x25 orbit allowed pairs: {int(np.sum(allowed_orb))}/{nO*nO}")

# Check exact dead orbits if we require diag compat > 0? No, off-diag can be nonzero.
# Check if Q[o1, o2] >= 0, Q >> 0, sum Q = 1, Q[~allowed] = 0 is feasible AND check max_eigs!
# Even better: check EACH of the 507x507 diagonal/off-diagonal balance using S_4 orbits of triples (i, j, c)!
t2 = time.time()
Q = cp.Variable((nO, nO), symmetric=True)
cons = [Q >= 0, cp.sum(Q) == 1, Q >> 0]
for o1 in range(nO):
    for o2 in range(o1, nO):
        if not allowed_orb[o1, o2]:
            cons.append(Q[o1, o2] == 0)
prob = cp.Problem(cp.Minimize(0), cons)
prob.solve(solver=cp.CLARABEL)
print(f"  25x25 orbit-Q PSD feasibility: {prob.status} ({time.time()-t2:.2f}s)")

# Now stronger! In ANY valid K_4-rooted Bowtie-free M=0 coloring,
# let R(o1) = {c in 0..5 : there exists j with (i, j, c) valid} (Wait: check if for EVERY flag i and EVERY color c,
# there exists AT LEAST ONE flag j such that (i, j, c) is valid!).
dead_ic = []
min_deg_ic = 999
for i in range(nF):
    for c in range(6):
        deg = int(np.sum((valid_mask[i] >> c) & 1))
        if deg < min_deg_ic:
            min_deg_ic = deg
        if deg == 0:
            dead_ic.append((i, c))
print(f"  Per-(flag, color) gluing degrees: min={min_deg_ic}, dead_(i,c)={len(dead_ic)}")
if dead_ic:
    dead_i_set = sorted({i for i, _ in dead_ic})
    dead_o_set = sorted({flag_orb[i] for i in dead_i_set})
    print(f"  *** JACKPOT!! {len(dead_i_set)} flags ({len(dead_o_set)} orbits!) CANNOT satisfy 6-color balance! ***")
    for oid in dead_o_set:
        print(f"    DEAD BY COLOR BALANCE: orbit {oid} rep={orb_reps[oid]} size={len(orb_map[oid])}")

# Also check S_4-invariant P_c per-flag balance: even if deg >= 1, maybe a single flag i has
# conflicting balance across colors, OR check the tiny LP on S_4 orbits of valid (i, j, c) triples!
# Enumerate S_4 orbits of valid (i, j, c) triples where i <= j (swap (i,j) is also valid!).
triple_orb_id = {}
triple_orb_size = []
triple_orb_rep = []
t3 = time.time()
for o1 in range(nO):
    i = orb_map[o1][0]
    for j in range(nF):
        vm = int(valid_mask[i, j])
        if vm == 0: continue
        for c in range(6):
            if not ((vm >> c) & 1): continue
            # canonicalize (i, j, c) under S_4 (and swapping i <-> j)
            a1 = s4_act[:, i]
            a2 = s4_act[:, j]
            ac = s4_cact[:, c]
            # take min over 24 perms and 2 orders
            best = None
            for k in range(24):
                x, y, z = int(a1[k]), int(a2[k]), int(ac[k])
                t = (x, y, z) if x <= y else (y, x, z)
                if best is None or t < best:
                    best = t
            if best not in triple_orb_id:
                triple_orb_id[best] = len(triple_orb_rep)
                triple_orb_rep.append(best)
nTO = len(triple_orb_rep)
print(f"  S_4 x Z_2 orbits of valid (flag_i, flag_j, c_45) triples: {nTO} ({time.time()-t3:.2f}s)")
# Now build exact 6-color balance constraint at vertex 4:
# For each orbit rep i = orb_map[o1][0] and each color c in 0..5:
#   sum_j P(i, j, c) == (1/6) * sum_{j, c'} P(i, j, c')
# In terms of w[tid] = sum_{(x,y,z) in tid} P(x,y,z) (equivalently total prob of orbit tid):
# Each unordered orbit tid represents some number of ordered (i, j, c) triples!
# Wait: easier to use average over all (i in orb_map[o1])!
# For fixed (o1, c), sum_{i in o1} sum_j P(i, j, c) - (1/6) sum_{i in o1} sum_{j, c'} P(i, j, c') == 0!
# Better: group (o1, c) by S_4 orbits on (flag, color) pairs!
fc_orb_id = {}
fc_orbs = []
for o1 in range(nO):
    i = orb_map[o1][0]
    for c in range(6):
        a1 = s4_act[:, i]
        ac = s4_cact[:, c]
        best = min((int(a1[k]), int(ac[k])) for k in range(24))
        if best not in fc_orb_id:
            fc_orb_id[best] = len(fc_orbs)
            fc_orbs.append(best)
print(f"  S_4 orbits of (flag, color) balance constraints: {len(fc_orbs)}")
# Check if LP has a feasible solution + check how big the constraint matrix is
# Map each (o1, c) eq to w_t where w_t = prob of a single ordered triple in orbit t (actually avg P(i,j,c) for (i,j,c) in orb t)!
rows = []
rhs = []
import scipy.sparse as sp
# Actually just build dict for each (o1, fc_oid)
# For each triple orbit tid, representative (i0, j0, c0): generate all unique ordered triples (x, y, z)
row_r, row_c, row_v = [], [], []
# First: sum_{tid} size_ord[tid] * w[tid] == 1
fc_to_idx = {r: idx for idx, r in enumerate(fc_orbs)}
eq_map = collections.defaultdict(float)
sizes_ord = np.zeros(nTO, dtype=np.float64)
for tid, (i0, j0, c0) in enumerate(triple_orb_rep):
    seen_ord = set()
    for k in range(24):
        x, y, z = int(s4_act[k, i0]), int(s4_act[k, j0]), int(s4_cact[k, c0])
        seen_ord.add((x, y, z))
        seen_ord.add((y, x, z))
    sizes_ord[tid] = len(seen_ord)
    for x, y, z in seen_ord:
        # contributes +1 to (x, z) and -1/6 to all (x, z') for z' in 0..5
        # Find canonical fc_oid of (x, z)
        ax = s4_act[:, x]
        az = s4_cact[:, z]
        fcrep = min((int(ax[k]), int(az[k])) for k in range(24))
        eq_map[(fc_to_idx[fcrep], tid)] += 1.0
        for zp in range(6):
            azp = s4_cact[:, zp]
            fcrep_p = min((int(ax[k]), int(azp[k])) for k in range(24))
            eq_map[(fc_to_idx[fcrep_p], tid)] -= 1.0 / 6.0

nFC = len(fc_orbs)
A_sp = sp.lil_matrix((nFC + 1, nTO), dtype=np.float64)
for (ri, ci), val in eq_map.items():
    if abs(val) > 1e-12:
        A_sp[ri, ci] = val
A_sp[nFC, :] = sizes_ord
b_vec = np.zeros(nFC + 1, dtype=np.float64)
b_vec[nFC] = 1.0

# Also add PSD constraint on the 25x25 orbit matrix Q(w)!
# Q[o1, o2] = sum_{x in o1, y in o2, z} P(x, y, z)
# Note: check first pure LP feasibility!
t4 = time.time()
w = cp.Variable(nTO, nonneg=True)
cons_lp = [A_sp.tocsc() @ w == b_vec]
prob_lp = cp.Problem(cp.Minimize(0), cons_lp)
prob_lp.solve(solver=cp.CLARABEL)
print(f"  K_4-rooted 6v balance LP (nTO={nTO}, nFC={nFC}): status={prob_lp.status} ({time.time()-t4:.2f}s)")
if "infeasible" not in prob_lp.status:
    # Add 25x25 orbit-Q PSD + check!
    q_map = collections.defaultdict(float)
    for tid, (i0, j0, c0) in enumerate(triple_orb_rep):
        seen_ord = set()
        for k in range(24):
            x, y, z = int(s4_act[k, i0]), int(s4_act[k, j0]), int(s4_cact[k, c0])
            seen_ord.add((x, y, z))
            seen_ord.add((y, x, z))
        for x, y, z in seen_ord:
            q_map[(flag_orb[x], flag_orb[y], tid)] += 1.0
    # Build Q matrix map
    Q_mat = sp.lil_matrix((nO * nO, nTO), dtype=np.float64)
    for (o1, o2, tid), val in q_map.items():
        Q_mat[o1 * nO + o2, tid] = val
    Q_expr = cp.reshape(Q_mat.tocsc() @ w, (nO, nO), order="C")
    cons_sdp = [A_sp.tocsc() @ w == b_vec, 0.5 * (Q_expr + Q_expr.T) >> 0]
    t5 = time.time()
    prob_sdp = cp.Problem(cp.Minimize(0), cons_sdp)
    prob_sdp.solve(solver=cp.CLARABEL)
    print(f"  K_4-rooted 6v balance + 25x25 PSD: status={prob_sdp.status} ({time.time()-t5:.2f}s)")
    # Also test: what about EVERY color c45 fixed on the 25x25? No, color breaks S_4.
    # Instead, test if EVERY 5v flag orbit has nonzero probability OR min/max of a few orbits!
