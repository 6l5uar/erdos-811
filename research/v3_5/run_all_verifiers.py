#!/usr/bin/env python3
"""
Master Verification Runner for Erdős #811 (v3.5-dev).

Fast pure-stdlib zero-float verifiers (always run, zero third-party dependencies):
  1. verifiers/verify_iterated_augmenting_packing_exact.py
     (Wave 1: Multi-round augmenting-exchange packing engine — exact slope-1 r C_k and
      deg-2 bipartitizable laws, Turan-minus-1 r K_k limits, superlinear r K_4^- (5.455r)
      and r B_3 (8.750r), Depth-L unwinding DAG & finite completion-cap audits)
  2. verifiers/verify_superlinear_book_packing_exact.py
     (Wave 2: Parametric (1 - 1/K) book packing engine — master algebraic criterion,
      universal all-b log saving, K_4^- limiting slope 16/3, r B_3 (25/3), r B_4 (225/19))
  3. verifiers/verify_almost_bipartite_log_degeneracy_exact.py
     (Wave 2: Almost-bipartite log-saving degeneracy law (chi >= 3) — edge-to-degeneracy,
      Stage 0a/0b/1a/1b/2/3/4 numerical budgets, usedC_A avoidance, finite chi >= 3 graphs)
  4. verifiers/verify_bowtie_w6_barrier_rigidity_exact.py
     (Wave 3: Bowtie (m = 6) W_6 barrier, 8-bijection rigidity & unconditional L_1-stability)
  5. verifiers/verify_furedi_kab_exact.py
     (Wave 3: Pure-kernel Furedi (1981) hypergraph matching & unconditional K_{a,b} bounds)
  6. verifiers/verify_bowtie_wave3_tierA_finite_exact.py
     (Wave 3: Bowtie (m = 6) Wave 3 4-block Flag Algebra PSD Tier A finite certificates)
  7. verifiers/verify_k24_m9_polygon_rigidity_exact.py
     (Wave 4: K_{2,4} (m = 9) Polygon(F_3^2) rigidity, Links C & D, all-Type-T & L_1-stability)
  8. verifiers/verify_multi_edge_augmenting_packing_exact.py
     (Wave 5: 2-edge-deletion iterated augmenting-exchange clique packing breaking Turan-minus-1)
  9. verifiers/verify_universal_mad_lower_bound_exact.py
     (Wave 6: Universal MAD lower bound, Regime I <-> II transitions & m_0 < m_0^+ separations)
 10. verifiers/verify_book_t2_complete_exact.py
     (Wave 6: Complete Book B_r (m = 3r - 1, t = 2) closure for all r >= 2 via AG(2,3) & 5 | 18)
 11. verifiers/verify_domino_m8_latin_stability_exact.py
     (Wave 6: Domino (m = 8) Latin(Z_2^3) non-affine cherry templates & L_1-stability bounds)
 12. verifiers/verify_nonuniform_subdivisions_2regular_exact.py
     (Wave 7: Non-uniform subdivisions +2q, 2-regular +3s & 2-core peeling exact audits)

Usage:
  python research/v3_5/run_all_verifiers.py
  python research/v3_5/run_all_verifiers.py --write-logs
"""
import argparse
import os
import subprocess
import sys
import time

V35_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.join(V35_DIR, "logs")

STDLIB_CHECKS = [
    (
        "Wave 1: Multi-round augmenting-exchange packing engine (r C_k, r K_k, r K_4^-, r B_3)",
        os.path.join(V35_DIR, "verifiers", "verify_iterated_augmenting_packing_exact.py"),
        "verify_iterated_augmenting_packing_exact.log",
    ),
    (
        "Wave 2: Superlinear K_{2,b}-deletion book packing (master, all-b log, 16/3, 25/3, 225/19)",
        os.path.join(V35_DIR, "verifiers", "verify_superlinear_book_packing_exact.py"),
        "verify_superlinear_book_packing_exact.log",
    ),
    (
        "Wave 2: Almost-bipartite log-saving degeneracy law (chi >= 3 lift, budgets & graphs)",
        os.path.join(V35_DIR, "verifiers", "verify_almost_bipartite_log_degeneracy_exact.py"),
        "verify_almost_bipartite_log_degeneracy_exact.log",
    ),
    (
        "Wave 3: Bowtie (m = 6) W_6 barrier, 8-bijection rigidity & unconditional L_1-stability",
        os.path.join(V35_DIR, "verifiers", "verify_bowtie_w6_barrier_rigidity_exact.py"),
        "verify_bowtie_w6_barrier_rigidity_exact.log",
    ),
    (
        "Wave 3: Pure-kernel Furedi (1981) hypergraph matching & unconditional K_{a,b} bounds",
        os.path.join(V35_DIR, "verifiers", "verify_furedi_kab_exact.py"),
        "verify_furedi_kab_exact.log",
    ),
    (
        "Wave 3: Bowtie (m = 6) Wave 3 4-block Flag Algebra PSD Tier A finite certificates",
        os.path.join(V35_DIR, "verifiers", "verify_bowtie_wave3_tierA_finite_exact.py"),
        "verify_bowtie_wave3_tierA_finite_exact.log",
    ),
    (
        "Wave 4: K_{2,4} (m = 9) Polygon(F_3^2) rigidity, Links C & D, all-Type-T & L_1-stability",
        os.path.join(V35_DIR, "verifiers", "verify_k24_m9_polygon_rigidity_exact.py"),
        "verify_k24_m9_polygon_rigidity_exact.log",
    ),
    (
        "Wave 5: 2-edge-deletion iterated augmenting-exchange clique packing (r K_4, r K_5, r K_6, all r K_k)",
        os.path.join(V35_DIR, "verifiers", "verify_multi_edge_augmenting_packing_exact.py"),
        "verify_multi_edge_augmenting_packing_exact.log",
    ),
    (
        "Wave 6: Universal MAD lower bound, Regime I <-> II transitions & m_0 < m_0^+ separations",
        os.path.join(V35_DIR, "verifiers", "verify_universal_mad_lower_bound_exact.py"),
        "verify_universal_mad_lower_bound_exact.log",
    ),
    (
        "Wave 6: Complete Book B_r (m = 3r - 1, t = 2) closure for all r >= 2 (AG(2,3) & 5 | 18)",
        os.path.join(V35_DIR, "verifiers", "verify_book_t2_complete_exact.py"),
        "verify_book_t2_complete_exact.log",
    ),
    (
        "Wave 6: Domino (m = 8) Latin(Z_2^3) non-affine cherry templates & unconditional L_1-stability",
        os.path.join(V35_DIR, "verifiers", "verify_domino_m8_latin_stability_exact.py"),
        "verify_domino_m8_latin_stability_exact.log",
    ),
    (
        "Wave 7: Non-uniform subdivisions (+2q), 2-regular (+3s) & 2-core peeling exact budgets",
        os.path.join(V35_DIR, "verifiers", "verify_nonuniform_subdivisions_2regular_exact.py"),
        "verify_nonuniform_subdivisions_2regular_exact.log",
    ),
]


def run_check(label: str, script: str, log_name: str, write_logs: bool) -> float:
    print(f"\n=== {label} ===")
    env = os.environ.copy()
    env.setdefault("OMP_NUM_THREADS", "1")
    env.setdefault("OPENBLAS_NUM_THREADS", "1")
    env.setdefault("MKL_NUM_THREADS", "1")
    t0 = time.perf_counter()
    proc = subprocess.run(
        [sys.executable, script],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
    )
    dt = time.perf_counter() - t0
    print(proc.stdout, end="")
    if write_logs:
        os.makedirs(LOGS_DIR, exist_ok=True)
        with open(os.path.join(LOGS_DIR, log_name), "w", encoding="utf-8", newline="\n") as fh:
            fh.write(proc.stdout)
    if proc.returncode != 0:
        raise RuntimeError(f"{label} failed with exit code {proc.returncode}")
    print(f"[PASS in {dt:.2f}s]")
    return dt


def main() -> int:
    parser = argparse.ArgumentParser(description="Run all v3.5 zero-float verifiers.")
    parser.add_argument("--write-logs", action="store_true", help="Save stdout logs under research/v3_5/logs/.")
    args = parser.parse_args()

    total_t = 0.0
    for label, script, log_name in STDLIB_CHECKS:
        total_t += run_check(label, script, log_name, args.write_logs)
    print(f"\nALL v3.5 VERIFIERS PASSED ({len(STDLIB_CHECKS)}/{len(STDLIB_CHECKS)}) in {total_t:.2f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
