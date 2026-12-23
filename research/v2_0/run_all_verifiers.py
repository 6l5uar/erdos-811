"""
Master Verification Runner for Erdős #811 (v2.0-dev — General Structural Theory).

Runs the 4 pure-stdlib (zero third-party dependencies, exact int/Fraction)
verifiers in research/v2_0/verifiers/, and optionally the 3 exact SymPy/Fraction
symbolic verifiers in research/v2_0/symbolic/:

  Pure-stdlib verifiers (always run):
    1. verifiers/verify_k666_collision_exact.py        (D_N free action, N_2/N_3, K_{6,6,6}, K_{10})
    2. verifiers/verify_theory_of_811_exact.py         (Theory of 811 v1: K_{a,a}, Dirac v>=34, F_2^{2j+1})
    3. verifiers/verify_theory_of_811_v2_exact.py      (Theory of 811 v2: F_2^d, K_{6,b}, Dirac v>=106, Paley, K_{2^7})
    4. verifiers/verify_degeneracy_transition_exact.py (d=2..5 phase transition: K_{2,6}, K_{3,5}, K_{4,10}, K_{5,b}, K_{11,11})

  Exact SymPy/Fraction verifiers (with --include-symbolic):
    5. symbolic/verify_b_alpha_theorems.py             (B_alpha Thms 1-3, K_4 m>=12/13; --lp-scan optional)
    6. symbolic/verify_6_weapons_exact.py              (Vertex-peeling, Tutte-Berge K_{2,r}/B_r, Long-Ear, Cascade)
    7. symbolic/verify_4_breakthroughs_exact.py        (Reverse-Markov Long-Ear, Sparse-C_0 rK_{2,q}, Mixed-Cherry, CE-LLL)

Usage:
  python research/v2_0/run_all_verifiers.py
  python research/v2_0/run_all_verifiers.py --include-symbolic --write-logs
"""
import argparse
import os
import subprocess
import sys
import time

V20_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.join(V20_DIR, "logs")

STDLIB_CHECKS = [
    ("K_{6,6,6} & K_{10} collision exact verifier", os.path.join(V20_DIR, "verifiers", "verify_k666_collision_exact.py"), "verify_k666_collision_exact.log"),
    ("Theory of 811 v1 exact verifier",             os.path.join(V20_DIR, "verifiers", "verify_theory_of_811_exact.py"), "verify_theory_of_811_exact.log"),
    ("Theory of 811 v2 exact verifier",             os.path.join(V20_DIR, "verifiers", "verify_theory_of_811_v2_exact.py"), "verify_theory_of_811_v2_exact.log"),
    ("Degeneracy phase transition exact verifier",  os.path.join(V20_DIR, "verifiers", "verify_degeneracy_transition_exact.py"), "verify_degeneracy_transition_exact.log"),
]

SYMBOLIC_CHECKS = [
    ("B_alpha general theorems (SymPy/Fraction)",   os.path.join(V20_DIR, "symbolic", "verify_b_alpha_theorems.py"), "verify_b_alpha_theorems.log"),
    ("6 weapons exact verifier (SymPy/Fraction)",   os.path.join(V20_DIR, "symbolic", "verify_6_weapons_exact.py"), "verify_6_weapons_exact.log"),
    ("4 breakthroughs exact verifier (SymPy)",      os.path.join(V20_DIR, "symbolic", "verify_4_breakthroughs_exact.py"), "verify_4_breakthroughs_exact.log"),
]


def main():
    parser = argparse.ArgumentParser(description="Run v2.0-dev exact general-theory verifiers.")
    parser.add_argument("--include-symbolic", action="store_true", help="Also run the 3 SymPy/Fraction scripts in symbolic/.")
    parser.add_argument("--write-logs", action="store_true", help="Write each verifier stdout/stderr to research/v2_0/logs/*.log.")
    args = parser.parse_args()

    checks = list(STDLIB_CHECKS)
    if args.include_symbolic:
        checks.extend(SYMBOLIC_CHECKS)

    if args.write_logs:
        os.makedirs(LOGS_DIR, exist_ok=True)

    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "1")
    env.setdefault("PYTHONUTF8", "1")

    results = []
    t_total = time.time()
    for label, script_path, log_name in checks:
        print(f"\n=== Running: {label} ({os.path.relpath(script_path, V20_DIR)}) ===", flush=True)
        t0 = time.time()
        proc = subprocess.run(
            [sys.executable, script_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
            env=env,
        )
        dt = time.time() - t0
        print(proc.stdout, end="" if proc.stdout.endswith("\n") else "\n", flush=True)
        if args.write_logs:
            log_path = os.path.join(LOGS_DIR, log_name)
            with open(log_path, "w", encoding="utf-8", newline="\n") as f:
                f.write(proc.stdout)
        status = "PASS" if proc.returncode == 0 else f"FAIL (exit={proc.returncode})"
        results.append((label, dt, status))
        if proc.returncode != 0:
            print(f"\nERROR: {label} failed with exit code {proc.returncode}.", file=sys.stderr)
            sys.exit(proc.returncode)

    print("\n=== v2.0-dev Verification Summary ===")
    for label, dt, status in results:
        print(f"  [{status}] {label:46s} ({dt:.2f}s)")
    print(f"All {len(results)} checks PASSED in {time.time() - t_total:.2f}s.")


if __name__ == "__main__":
    main()
