"""
Master Verification Runner for Erdős #811 (v2.5-dev — Linear Degeneracy O(d*e)
& End-to-End r*K_3 + Stage 2 Frontier Diagnostics).

Pure-stdlib verifiers (always run, zero third-party dependencies):
  1. verifiers/verify_c1_c2_exact.py
     (Track C1: O(d*e), planar 16.49e, 4-deg 12.75e, 3-deg 9e, 2-deg 5.237e, K_k 3/2*k^3;
      Track C2: Weighted-3-Graph subset reduction, Tier A r*K_3 at m>=4r+8, sharpened cascade)
  2. verifiers/verify_polygon_extensions_exact.py
     (Wave 2 Front 1: K_10 at N=136, K_{4,7,7}, K_{5,6,7}, odd K_{7,b}/K_{9,b}/K_{11,b})
  3. verifiers/verify_bowtie_nonW33_exact.py
     (Wave 2 Front 2: Bowtie m=6 pure non-W_cut(3,3) Flag5+PSD stability cert, t0=1)

Optional Stage 2 diagnostics (with --include-diagnostics; requires numpy/scipy/pysat):
  4. diagnostics/probe_bowtie_m6_stability.py
  5. diagnostics/probe_bipartite_frontier.py

Usage:
  python research/v2_5/run_all_verifiers.py
  python research/v2_5/run_all_verifiers.py --include-diagnostics --write-logs
"""
import argparse
import os
import subprocess
import sys
import time

V25_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.join(V25_DIR, "logs")

STDLIB_CHECKS = [
    (
        "Track C1 & C2 exact verifier (O(d*e), rK3)",
        os.path.join(V25_DIR, "verifiers", "verify_c1_c2_exact.py"),
        "verify_c1_c2_exact.log",
    ),
    (
        "Wave 2 Front 1: Polygon 1-factorization extensions",
        os.path.join(V25_DIR, "verifiers", "verify_polygon_extensions_exact.py"),
        "verify_polygon_extensions_exact.log",
    ),
    (
        "Wave 2 Front 2: Bowtie (m=6) non-W33 stability cert",
        os.path.join(V25_DIR, "verifiers", "verify_bowtie_nonW33_exact.py"),
        "verify_bowtie_nonW33_exact.log",
    ),
]

DIAGNOSTIC_CHECKS = [
    (
        "Bowtie (m=6) W_cut(3,3) Flag5+PSD diagnostic",
        os.path.join(V25_DIR, "diagnostics", "probe_bowtie_m6_stability.py"),
        "probe_bowtie_m6_stability.log",
    ),
    (
        "Bipartite frontier diagnostic (K_{5,b}, K_{2,b})",
        os.path.join(V25_DIR, "diagnostics", "probe_bipartite_frontier.py"),
        "probe_bipartite_frontier.log",
    ),
]


def main():
    parser = argparse.ArgumentParser(description="Run v2.5-dev exact verifiers.")
    parser.add_argument("--include-diagnostics", action="store_true", help="Also run Stage 2 diagnostic probes.")
    parser.add_argument("--write-logs", action="store_true", help="Write verifier outputs to research/v2_5/logs/*.log.")
    args = parser.parse_args()

    checks = list(STDLIB_CHECKS)
    if args.include_diagnostics:
        checks.extend(DIAGNOSTIC_CHECKS)

    if args.write_logs:
        os.makedirs(LOGS_DIR, exist_ok=True)

    env = dict(os.environ)
    env.setdefault("OMP_NUM_THREADS", "1")
    env.setdefault("PYTHONUTF8", "1")

    results = []
    t_total = time.time()
    for label, script_path, log_name in checks:
        print(f"\n=== Running: {label} ({os.path.relpath(script_path, V25_DIR)}) ===", flush=True)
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
            with open(os.path.join(LOGS_DIR, log_name), "w", encoding="utf-8", newline="\n") as f:
                f.write(proc.stdout)
        status = "PASS" if proc.returncode == 0 else f"FAIL (exit={proc.returncode})"
        results.append((label, dt, status))
        if proc.returncode != 0:
            print(f"\nERROR: {label} failed with exit code {proc.returncode}.", file=sys.stderr)
            sys.exit(proc.returncode)

    print("\n=== v2.5-dev Verification Summary ===")
    for label, dt, status in results:
        print(f"  [{status}] {label:50s} ({dt:.2f}s)")
    print(f"All {len(results)} checks PASSED in {time.time() - t_total:.2f}s.")


if __name__ == "__main__":
    main()
