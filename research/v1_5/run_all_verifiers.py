"""
Master Verification Runner for Erdős #811 (v1.5-dev).

Runs all zero-float pure-Fraction/int exact certificate verifiers plus
the pure-Fraction elementary C_6 (m >= 9) and C_k / C_7 verifiers in research/v1_5/:

  1. verifiers/verify_k23_m6_exact.py         (K_{2,3}, m=6, n_0=6,288)
  2. verifiers/verify_c6_m8_exact.py          (C_6, m=8, t_0=6,722, n_0=53,777)
  3. verifiers/verify_k3c4_m7_exact.py        (K_3 + C_4, m=7, t_0=1,285,577,868, n_0=8,999,045,077)
  4. verifiers/verify_k5p4_m7_mono_exact.py   (K_5 - P_4, m=7, M(G) > 1/2500 for n >= 9,924)
  5. verifiers/verify_c7_ck_uniform_exact.py  (C_k >= 2k-4, C_7 m=11, t_0=77)
  6. verifiers/verify_c7_m10_exact.py         (C_7, m=10, t_0=1,266, n_0=12,661)
  7. verifiers/verify_ck_2k4_complete_and_percolor_exact.py (ALL C_k m>=2k-4 & Per-Color Saving)
  8. verifiers/verify_c6_m7_flag6_fano_exact.py (Flag6 C_6 m=7 Fano & P3-Orb13/Orb14 Farkas exact)
  9. verifiers/verify_c6_m7_flag6_all3_exact.py (Flag6 C_6 m=7 remaining 3/6 single-3-graph Farkas exact)
 10. verifiers/verify_c6_m7_unconditional_exact.py (UNCONDITIONAL Flag6 C_6 m=7, t_0=19, n_0=134 + e=7 corollaries)
 11. verifiers/verify_core6_222233a_m7_unconditional_exact.py (UNCONDITIONAL Flag6 Core6_222233a m=7, t_0=20, n_0=141)
 12. verifiers/verify_ck_spectral_mobius_exact.py (Distinct-Block Spectral Mobius C_k/2-reg/Expander)
 13. verifiers/verify_ck_sos_exact.py         (Spectral Mobius + Zero-Sum + MultiDeg PSD 18 cycles & Barriers)
 14. verifiers/verify_c8_m8_exact.py          (C_8, m=8 Level-5 pure-spectral proof, t_0=17,863, n_0=142,905)
 15. builders/phase7_c6_m8_m9_breakthrough.py (C_6 for ALL m >= 9; Part A-C audit)

Usage:
  python research/v1_5/run_all_verifiers.py
  python research/v1_5/run_all_verifiers.py --write-logs
"""
import argparse
import os
import subprocess
import sys
import time

V15_DIR = os.path.dirname(os.path.abspath(__file__))
LOGS_DIR = os.path.join(V15_DIR, "logs")

CHECKS = [
    ("K2,3 (m=6) sharpened zero-float verifier",  os.path.join(V15_DIR, "verifiers", "verify_k23_m6_exact.py"), "verify_k23_m6_sharpened.log"),
    ("C_6 (m=8) zero-float verifier",             os.path.join(V15_DIR, "verifiers", "verify_c6_m8_exact.py"), "verify_c6_m8_exact.log"),
    ("K3_disj_C4 (m=7) zero-float verifier",      os.path.join(V15_DIR, "verifiers", "verify_k3c4_m7_exact.py"), "verify_k3c4_m7_exact.log"),
    ("K5_minus_P4 (m=7) zero-float verifier",     os.path.join(V15_DIR, "verifiers", "verify_k5p4_m7_mono_exact.py"), "verify_k5p4_m7_mono_exact.log"),
    ("C_k (m>=2k-2) & C_7 (m=11) exact verifier", os.path.join(V15_DIR, "verifiers", "verify_c7_ck_uniform_exact.py"), "verify_c7_ck_uniform_exact.log"),
    ("C_7 (m=10) zero-float proof-tree verifier", os.path.join(V15_DIR, "verifiers", "verify_c7_m10_exact.py"), "verify_c7_m10_exact.log"),
    ("C_k m>=2k-4 & Per-Color Saving verifier",   os.path.join(V15_DIR, "verifiers", "verify_ck_2k4_complete_and_percolor_exact.py"), "verify_ck_2k4_complete_and_percolor_exact.log"),
    ("Flag6 C_6 (m=7) Fano & P3 exact verifier",  os.path.join(V15_DIR, "verifiers", "verify_c6_m7_flag6_fano_exact.py"), "verify_c6_m7_flag6_fano_exact.log"),
    ("Flag6 C_6 (m=7) all 3 remaining verifier",  os.path.join(V15_DIR, "verifiers", "verify_c6_m7_flag6_all3_exact.py"), "verify_c6_m7_flag6_all3_exact.log"),
    ("Unconditional C_6 (m=7) + e=7 verifier",    os.path.join(V15_DIR, "verifiers", "verify_c6_m7_unconditional_exact.py"), "verify_c6_m7_unconditional_exact.log"),
    ("Unconditional Core6_222233a (m=7) verifier",os.path.join(V15_DIR, "verifiers", "verify_core6_222233a_m7_unconditional_exact.py"), "verify_core6_222233a_m7_unconditional_exact.log"),
    ("Distinct-Block Spectral Mobius verifier",   os.path.join(V15_DIR, "verifiers", "verify_ck_spectral_mobius_exact.py"), "verify_ck_spectral_mobius_exact.log"),
    ("Spectral Mobius + MultiDeg PSD verifier",   os.path.join(V15_DIR, "verifiers", "verify_ck_sos_exact.py"), "verify_ck_sos_exact.log"),
    ("C_8 (m=8) Level-5 pure-spectral verifier",  os.path.join(V15_DIR, "verifiers", "verify_c8_m8_exact.py"), "verify_c8_m8_exact.log"),
    ("C_6 (m>=9) + m=8 Part B-C suite",           os.path.join(V15_DIR, "builders", "phase7_c6_m8_m9_breakthrough.py"), "phase7_c6_m8_m9.log"),
]


def main():
    parser = argparse.ArgumentParser(description="Run all v1.5-dev exact verifiers.")
    parser.add_argument("--write-logs", action="store_true", help="Write each verifier stdout/stderr to research/v1_5/logs/*.log")
    args = parser.parse_args()

    if args.write_logs:
        os.makedirs(LOGS_DIR, exist_ok=True)

    results = []
    t_total = time.time()
    for label, script_path, log_name in CHECKS:
        print(f"\n=== Running: {label} ({os.path.relpath(script_path, V15_DIR)}) ===", flush=True)
        t0 = time.time()
        proc = subprocess.run(
            [sys.executable, script_path],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            encoding="utf-8",
            errors="replace",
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

    print("\n=== v1.5-dev Verification Summary ===")
    for label, dt, status in results:
        print(f"  [{status}] {label:42s} ({dt:.2f}s)")
    print(f"All {len(results)} checks PASSED in {time.time() - t_total:.2f}s.")


if __name__ == "__main__":
    main()
