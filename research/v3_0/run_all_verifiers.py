#!/usr/bin/env python3
"""
Master Verification Runner for Erdős #811 (v3.0-dev — Wave 1).

Pure-stdlib zero-float verifiers (always run, zero third-party dependencies):
  1. verifiers/verify_consumption_subtracted_abel_exact.py
     (Wave 1: Consumption-subtracted unused-color Abel K=200/400 certificates:
      1.76de, 2.99e [t>=2], 2.78e [t>=10], 4.48e, 6.22e, 7.96e + 5,810 graph & 200 convexity audits)
  2. verifiers/verify_unused_color_abel_exact.py
     (Wave 1: Independent unused-color Abel baseline & 75/75 cherry identity audits)
  3. verifiers/verify_clique_3_4_k3_exact.py
     (Wave 1: Universal cliques m_0(K_k) <= ceil((3/4) k^3) for ALL k>=2, ALL t>=1;
      0.71 k^3 for k>=100)
  4. verifiers/verify_kab_all_ab_master_exact.py
     (Wave 1: Zero-exception, citation-free two-parameter law for ALL a>=2, b>=a:
      (1/46) a^2 b / ln(a+2) <= m_0(K_{a,b}) <= 10 a^2 b / ln(a+2), 87/87 Type-2 patterns)
  5. verifiers/verify_clique_matching_law_exact.py
     (Wave 3: Verstraete-Wilson 4-uniform constants & exact Fraction Claim 3/4 checks,
      plus zero-exception K_k matching law (1/50) k^3 / ln(k+2) <= m_0(K_k) <= 200,000 k^3 / ln(k+2))

Usage:
  python research/v3_0/run_all_verifiers.py
  python research/v3_0/run_all_verifiers.py --write-logs
"""
import argparse
import os
import subprocess
import sys
import time

V30_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.join(V30_DIR, "logs")

STDLIB_CHECKS = [
    (
        "Wave 1: Consumption-subtracted unused-color Abel (K=200/400)",
        os.path.join(V30_DIR, "verifiers", "verify_consumption_subtracted_abel_exact.py"),
        "verify_consumption_subtracted_abel_exact.log",
    ),
    (
        "Wave 1: Unused-color Abel baseline & cherry identities",
        os.path.join(V30_DIR, "verifiers", "verify_unused_color_abel_exact.py"),
        "verify_unused_color_abel_exact.log",
    ),
    (
        "Wave 1: Universal cliques m_0(K_k) <= ceil((3/4) k^3) all t>=1",
        os.path.join(V30_DIR, "verifiers", "verify_clique_3_4_k3_exact.py"),
        "verify_clique_3_4_k3_exact.log",
    ),
    (
        "Wave 1: Zero-exception K_{a,b} all-(a,b) law Theta(a^2 b / ln(a+2))",
        os.path.join(V30_DIR, "verifiers", "verify_kab_all_ab_master_exact.py"),
        "verify_kab_all_ab_master_exact.log",
    ),
    (
        "Wave 3: Verstraete-Wilson 4-uniform & exact K_k law Theta(k^3 / ln(k+2))",
        os.path.join(V30_DIR, "verifiers", "verify_clique_matching_law_exact.py"),
        "verify_clique_matching_law_exact.log",
    ),
]


def run_check(label: str, path: str, log_name: str, write_logs: bool) -> bool:
    print(f"\n=== {label} ===")
    print(f"    {os.path.relpath(path, V30_DIR)}")
    env = os.environ.copy()
    env["OMP_NUM_THREADS"] = "1"
    env["OPENBLAS_NUM_THREADS"] = "1"
    env["MKL_NUM_THREADS"] = "1"
    t0 = time.time()
    proc = subprocess.run(
        [sys.executable, path],
        capture_output=True,
        text=True,
        encoding="utf-8",
        errors="replace",
        env=env,
    )
    dt = time.time() - t0
    out = proc.stdout + (("\n[STDERR]\n" + proc.stderr) if proc.stderr else "")
    print(out.rstrip())
    if write_logs:
        os.makedirs(LOGS_DIR, exist_ok=True)
        with open(os.path.join(LOGS_DIR, log_name), "w", encoding="utf-8") as f:
            f.write(out)
    ok = proc.returncode == 0
    print(f"--> {'PASS' if ok else 'FAIL'} ({dt:.2f}s, exit={proc.returncode})")
    return ok


def main() -> int:
    ap = argparse.ArgumentParser(description="Run Erdős #811 v3.0 verification suite")
    ap.add_argument("--write-logs", action="store_true", help="Write outputs to research/v3_0/logs/")
    args = ap.parse_args()

    t_start = time.time()
    passed = 0
    for label, path, log_name in STDLIB_CHECKS:
        if run_check(label, path, log_name, args.write_logs):
            passed += 1
    total = len(STDLIB_CHECKS)
    print(f"\n============================================================")
    print(f"v3.0-dev pure-stdlib suite: {passed}/{total} PASS in {time.time() - t_start:.2f}s")
    print(f"============================================================")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
