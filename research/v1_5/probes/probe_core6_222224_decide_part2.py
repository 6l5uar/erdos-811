r"""
Stage 2B: Soft-Slack SA + Fano-comp Neighborhood Search on Core6_222224 (M_e = M_e^T).
"""
import os
os.environ["OMP_NUM_THREADS"] = "1"
os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["MKL_NUM_THREADS"] = "1"

import random
import sys
import time
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix, hstack, eye as sp_eye

SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)

from probe_core6_222224_fast_decide import prebuild_system, TRIPLES, T_IDX, NT


def main():
    t0 = time.time()
    nW, A_full, b_full, c4_vec, rm_vec, rain_cnt, mono_cnt = prebuild_system()
    m_eq = A_full.shape[0]
    full_mask = (1 << NT) - 1
    fano = [(0,1,2),(0,3,4),(0,5,6),(1,3,5),(1,4,6),(2,3,6),(2,4,5)]
    fano_comp = full_mask ^ sum(1 << T_IDX[T] for T in fano)

    # Prebuild soft feasibility slack block: A_sub @ w + s_plus - s_minus = b_full
    # Minimize sum(s_plus + s_minus) - 1e-3 * (rain_cnt @ w) so slack==0 gives max rain!
    I_m = sp_eye(m_eq, format="csc")
    c_slack = np.ones(2 * m_eq)
    cache = {}

    def eval_soft(A_mask):
        if A_mask in cache:
            return cache[A_mask]
        comp_mask = full_mask ^ A_mask
        active = np.where(((c4_vec & A_mask) == 0) & ((rm_vec & comp_mask) == 0))[0]
        if len(active) == 0:
            cache[A_mask] = (1e9, -1.0)
            return cache[A_mask]
        A_aug = hstack([A_full[:, active], I_m, -I_m], format="csc")
        c_aug = np.concatenate([-1e-4 * rain_cnt[active], c_slack])
        bounds = [(0.0, 1.0)] * len(active) + [(0.0, None)] * (2 * m_eq)
        res = linprog(c_aug, A_eq=A_aug, b_eq=b_full, bounds=bounds, method="highs")
        if not res.success:
            cache[A_mask] = (1e9, -1.0)
            return cache[A_mask]
        slack = float(np.sum(res.x[len(active):]))
        rain = float(np.dot(rain_cnt[active], res.x[:len(active)]))
        cache[A_mask] = (slack, rain)
        return cache[A_mask]

    rng = random.Random(999)
    print(f"Fano-comp soft: {eval_soft(fano_comp)}", flush=True)

    best_rain_feas = 28.0
    feas_masks = {fano_comp}

    # Check 1-bit and 2-bit flips around fano_comp first
    for b in range(NT):
        sk, rv = eval_soft(fano_comp ^ (1 << b))
        if sk < 1e-7:
            print(f"  1-flip from fano_comp FEAS: b={b} {TRIPLES[b]}, rain={rv:.4f}", flush=True)
            feas_masks.add(fano_comp ^ (1 << b))
            best_rain_feas = max(best_rain_feas, rv)

    # Multi-start soft-slack SA (25 restarts, searching from random |A|=24..32 and fano_comp)
    best_min_slack = (1e9, -1.0, None)
    for rst in range(25):
        if time.time() - t0 > 35.0:
            break
        if rst < 5:
            cur = fano_comp
            # Perturb by 3 random flips
            for b in rng.sample(range(NT), 3):
                cur ^= (1 << b)
        else:
            sz = rng.randint(24, 31)
            cur = sum(1 << b for b in rng.sample(range(NT), sz))
        cur_sk, cur_rv = eval_soft(cur)
        for st in range(120):
            if time.time() - t0 > 35.0:
                break
            b = rng.randrange(NT)
            nxt = cur ^ (1 << b) if rng.random() < 0.7 else (cur ^ (1 << rng.randrange(NT)) ^ (1 << rng.randrange(NT)))
            nsk, nrv = eval_soft(nxt)
            if nsk < 1e-7:
                if nxt not in feas_masks:
                    feas_masks.add(nxt)
                    print(f"  *** FOUND FEASIBLE A (|A|={nxt.bit_count()}, rain={nrv:.4f}, calls={len(cache)}) ***", flush=True)
                if nrv > best_rain_feas:
                    best_rain_feas = nrv
            if (nsk, -nrv) < (best_min_slack[0], -best_min_slack[1]):
                best_min_slack = (nsk, nrv, nxt)
            temp = max(0.01, 0.5 * (1.0 - st / 120.0))
            delta = (nsk - cur_sk) - 1e-4 * (nrv - cur_rv)
            if delta <= 0 or rng.random() < np.exp(-delta / temp):
                cur, cur_sk, cur_rv = nxt, nsk, nrv

    print(f"\nDone in {time.time()-t0:.2f}s (calls={len(cache)}): feas_masks={len(feas_masks)}, best_feas_rain={best_rain_feas:.4f}", flush=True)
    print(f"Lowest slack seen: slack={best_min_slack[0]:.6f}, rain={best_min_slack[1]:.4f}, |A|={best_min_slack[2].bit_count()}", flush=True)


if __name__ == "__main__":
    main()
