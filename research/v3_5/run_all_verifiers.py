#!/usr/bin/env python3
"""
Master Verification Runner for Erdős #811 (v3.5-dev).

Fast pure-stdlib zero-float verifiers (always run, zero third-party dependencies):
  1. verifiers/verify_iterated_augmenting_packing_exact.py
     (Wave 1: Multi-round augmenting-exchange packing engine — exact slope-1 r C_k and
      deg-2 bipartitizable laws, Turan-minus-1 r K_k limits, superlinear r K_4^- (5.455r)
      and r B_3 (8.750r), Depth-L unwinding DAG & finite completion-cap audits)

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
