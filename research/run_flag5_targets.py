"""
Run the full 5-vertex Flag Algebra SDP (v1 + mono + bi + rain) on all target graphs
for m=6 (House, C5, K2,3) and m=5 (K4-, C5).
"""
import time
import numpy as np
from flag5_core import Flag5Model, TARGET_GRAPHS, has_rainbow_subgraph


def run_target(model, name, max_iters=180, tol=1e-7, cuts_per_block=3):
    t0 = time.time()
    edges = TARGET_GRAPHS[name]
    allowed = [i for i, col5 in enumerate(model.orbits) if not has_rainbow_subgraph(col5, edges)]
    print(f"\n================ {name} (m={model.m}) ================", flush=True)
    print(f"  Allowed K5 orbits: {len(allowed)} / {model.num_types}", flush=True)
    res = model.solve_sdp_cutting_plane(
        allowed,
        blocks=("v1", "mono", "bi", "rain"),
        max_iters=max_iters,
        tol=tol,
        cuts_per_block=cuts_per_block,
        verbose=True,
    )
    print(f"  => Result for {name} (m={model.m}): {res['status']} in {time.time()-t0:.2f}s", flush=True)
    if res["status"] in ("FEASIBLE", "MAX_ITERS"):
        p = res["p"]
        nz = np.where(p > 1e-5)[0]
        print(f"     Primal support size: {len(nz)}, min_eigs={res.get('min_eigs')}", flush=True)
        top = nz[np.argsort(-p[nz])[:8]]
        for ti in top:
            print(f"       orbit {ti:4d} (p={p[ti]:.5f}): {model.orbits[ti]}", flush=True)
    return res


if __name__ == "__main__":
    m6 = Flag5Model(6)
    run_target(m6, "House")
    run_target(m6, "C5")
    run_target(m6, "K23", max_iters=200, tol=1e-7, cuts_per_block=3)

    m5 = Flag5Model(5)
    run_target(m5, "K4_minus", max_iters=150, tol=1e-7, cuts_per_block=3)
    run_target(m5, "C5", max_iters=150, tol=1e-7, cuts_per_block=3)
