r"""
Phase 7 Script 3: Fast ADMM Feasibility Check on Remaining <=5-Vertex e(G) = 7 Cores
Tests K4_m7, K2_join_I3 (K_{2,3} + edge), and K5_minus_P4 with Flag5Model(7) using strict Cho/eigh ADMM (0.2s/100 iters vs >90s HiGHS cutting planes).
"""
import os
import sys
import time
import numpy as np
import networkx as nx
from scipy.linalg import cho_factor, cho_solve, qr
from scipy.optimize import linprog

sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "builders")))
sys.path.insert(0, os.path.abspath(os.path.join(SCRATCH_DIR, "..", "..")))
from flag5_core import Flag5Model, has_rainbow_subgraph
SCRATCH_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRATCH_DIR not in sys.path:
    sys.path.insert(0, SCRATCH_DIR)
import phase4_k23_handelman_cert as p4


def run_admm_flag5_7(m7, allowed_arr, name, max_iters=1200):
    t0 = time.time()
    A_sub = m7.A_bal[:, allowed_arr].astype(np.float64)
    nz = np.where(np.any(A_sub != 0, axis=1))[0]
    _, R_qr, piv = qr(A_sub[nz].T, pivoting=True, mode="economic")
    dg = np.abs(np.diag(R_qr))
    rk = int(np.sum(dg > 1e-9 * dg[0]))
    indep = nz[piv[:rk]]
    A_eq = np.vstack([m7.A_bal[indep][:, allowed_arr].astype(np.float64), np.ones((1, len(allowed_arr)))])
    b_eq = np.zeros(rk + 1); b_eq[-1] = 1.0
    blk_info = []
    for bname in ("v1", "mono", "bi", "rain"):
        if bname == "v1":
            S5 = m7.S5_v1[allowed_arr].astype(np.float64)
            pm = m7.v1_pair_mat; osz = m7.v1_pair_orbit_sizes.astype(np.float64)
        else:
            b = m7.v3_blocks[bname]
            S5 = b["S5"][allowed_arr].astype(np.float64)
            pm = b["pair_mat"]; osz = b["orbit_sizes"].astype(np.float64)
        gd = np.sum((S5 ** 2) / osz[None, :], axis=1)
        sc = 1.0 / max(np.sqrt(np.mean(gd)), 1e-6)
        blk_info.append({"name": bname, "sc": sc, "S5_sc": S5 * sc, "pair_mat": pm, "pair_mat_flat": pm.ravel(), "osizes": osz, "n_orb": len(osz)})

    res = p4.solve_admm_strict(m7, allowed_arr, A_eq, b_eq, blk_info, max_iters=max_iters)
    print(f"  {name:14s} ({len(allowed_arr)}/{m7.num_types} orbs): status={res['status']:10s} it={res['iters']:4d} worst_eig={res['worst_eig']:.2e} dual_max={res.get('dual_max',0):.3e} ({time.time()-t0:.2f}s)", flush=True)
    return res


def main():
    t0 = time.time()
    m7 = Flag5Model(7)
    print(f"Loaded Flag5Model(7): {m7.num_types} orbits ({time.time()-t0:.2f}s)", flush=True)
    cores = [
        ("K4_m7", nx.complete_graph(4)),
        ("K2_join_I3", nx.Graph([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])),
        ("K5_minus_P4", nx.Graph([(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 4), (3, 4)])),
    ]
    for cname, G in cores:
        gedges = list(G.edges())
        allowed = np.array([i for i, col5 in enumerate(m7.orbits) if not has_rainbow_subgraph(col5, gedges)], dtype=np.int64)
        run_admm_flag5_7(m7, allowed, cname, max_iters=1200)


if __name__ == "__main__":
    main()
