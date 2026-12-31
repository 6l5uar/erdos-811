#!/usr/bin/env python3
"""
Master Verification Runner for Erdős #811 (v3.0-dev — Waves 1–15).

Fast pure-stdlib zero-float verifiers (always run, zero third-party dependencies):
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
  6. verifiers/verify_cycle_spectral_barriers_exact.py
     (Wave 4: Commuting-diagonal spectral barriers for C_k at m=k, k+1, k+2)
  7. verifiers/verify_cyclomatic_degeneracy_exact.py
     (Wave 4: Exact cyclomatic potential identity & 2e + O(sqrt(ce)) threshold audits)
  8. verifiers/verify_slack1_zero_density_barriers_exact.py
     (Wave 4: Slack-+1 omitted-color zero-density barriers on F_2^3 and F_3^2)
  9. verifiers/verify_general_odd_abelian_barriers_exact.py
     (Wave 5: General odd-order abelian PolygonBlowup(G, s) barriers & Book B_b disproofs)
  10. verifiers/verify_cycle_janson_exact.py
     (Wave 6: Non-spectral Cycle Shadow-Janson Law — cube-root & polylog O((ln k)^3) + 4/4 codegree)
  11. verifiers/verify_k24_m9_rigidity_exact.py
     (Wave 7: K_{2,4} (m=9) Tutte-Berge (3,3,3) dichotomy & exact K_{10} extremal rigidity, 14 B_4 reps)
  12. verifiers/verify_cycle_janson_v2_exact.py
     (Wave 8: Compressed polylog Janson cycle law, finite C_500..C_1000, 2-regular & Theta graphs)
  13. verifiers/verify_multipartite_log_degeneracy_exact.py
     (Wave 8: Complete multipartite identities, Shearer D_0 audit, M2 crossover & barriers)
  14. verifiers/verify_slack2_zero_density_barriers_exact.py
     (Wave 9: Slack-+2 Eulerian zero-density barriers, Z_2^d XOR census, sharpness of m >= k + 3)
  15. verifiers/verify_domino_m7_exact.py
     (Wave 10: UNCONDITIONAL Flag6 + Flag5-v3-PSD exact int/Fraction proof of Domino m=7,
      64 raw G-avg SOS terms [bi+rain], ALL 6,457,636 exts 0 violators, t_0=4,664, 4/4 graph audits)
  16. verifiers/verify_bipartite_log_degeneracy_exact.py
     (Wave 11: Exact Fraction/int verification of all numerical & logarithmic inequalities for
      the zero-exception General Bipartite Log-Saving Degeneracy Law m_0(H) <= 1500 de / ln(d+2))
  17. verifiers/verify_constant_slack_k_plus_3_exact.py
     (Wave 12: Exact hypergeometric 2nd/4th trace moments, m_0(C_k) <= k + 3 thresholds incl.
      Lean Young q=16 at k >= 4094, Theta_{L,L,L} PASS at m = E + 6 and K_4-subdiv PASS at
      m = E + 12 [exploratory m = E + 5 does not clear < 1/8])
  18. verifiers/verify_universal_packing_law_exact.py
     (Wave 12: Exact Moon-Moser/Jensen/CS, collision bound, rK_k additive constants,
      bipartite slope-1 convergence & chi-chromatic packing bounds)
  19. verifiers/verify_book_sharp_rigidity_exact.py
     (Wave 12: Tutte-Berge partitions at m = 3r - 1, t=1/t=2 rigidity, AG(d,3) m = 3r - 2 audits)
  20. verifiers/verify_augmenting_packing_and_repair_exact.py
     (Wave 13: 2-for-1 augmenting packing laws for rC_k, rK_4, rK_5, rK_4^-, rB_3 and
      exact Latin(Z_2^d, k) repair-edge separation audits)

Heavy pure-stdlib zero-float verifier (enabled with --include-heavy; run as parallel CI jobs):
  21. verifiers/verify_ck_2k_minus_7_complete_exact.py
     (Waves 4–5: All 8 exact integer rank-1 PSD cycle certs in certs/ck_v3_all_exact_certs.json
      incl. C_15(23) plus exact k>=16 universal Mobius tail closure for m >= 2k - 7 ALL k >= 8)

Usage:
  python research/v3_0/run_all_verifiers.py
  python research/v3_0/run_all_verifiers.py --include-heavy --write-logs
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
    (
        "Wave 4: Cycle commuting-diagonal spectral barriers (m=k, k+1, k+2)",
        os.path.join(V30_DIR, "verifiers", "verify_cycle_spectral_barriers_exact.py"),
        "verify_cycle_spectral_barriers_exact.log",
    ),
    (
        "Wave 4: Cyclomatic potential degeneracy law (2e + O(sqrt(ce)))",
        os.path.join(V30_DIR, "verifiers", "verify_cyclomatic_degeneracy_exact.py"),
        "verify_cyclomatic_degeneracy_exact.log",
    ),
    (
        "Wave 4: Universal slack-+1 zero-density barriers (F_2^3, F_3^2)",
        os.path.join(V30_DIR, "verifiers", "verify_slack1_zero_density_barriers_exact.py"),
        "verify_slack1_zero_density_barriers_exact.log",
    ),
    (
        "Wave 5: General odd-order abelian PolygonBlowup(G, s) barriers & Book B_b disproofs",
        os.path.join(V30_DIR, "verifiers", "verify_general_odd_abelian_barriers_exact.py"),
        "verify_general_odd_abelian_barriers_exact.log",
    ),
    (
        "Wave 6: Non-spectral Cycle Shadow-Janson Law (cube-root & polylog O((ln k)^3))",
        os.path.join(V30_DIR, "verifiers", "verify_cycle_janson_exact.py"),
        "verify_cycle_janson_exact.log",
    ),
    (
        "Wave 7: K_{2,4} (m=9) Tutte-Berge (3,3,3) dichotomy & exact K_{10} extremal rigidity",
        os.path.join(V30_DIR, "verifiers", "verify_k24_m9_rigidity_exact.py"),
        "verify_k24_m9_rigidity_exact.log",
    ),
    (
        "Wave 8: Compressed polylog Janson cycle, 2-regular & Theta exact audits",
        os.path.join(V30_DIR, "verifiers", "verify_cycle_janson_v2_exact.py"),
        "verify_cycle_janson_v2_exact.log",
    ),
    (
        "Wave 8: Complete multipartite log-saving degeneracy & M2 crossover audits",
        os.path.join(V30_DIR, "verifiers", "verify_multipartite_log_degeneracy_exact.py"),
        "verify_multipartite_log_degeneracy_exact.log",
    ),
    (
        "Wave 9: Slack-+2 Eulerian zero-density barriers & m >= k + 3 sharpness",
        os.path.join(V30_DIR, "verifiers", "verify_slack2_zero_density_barriers_exact.py"),
        "verify_slack2_zero_density_barriers_exact.log",
    ),
    (
        "Wave 10: Domino (m=7, e=7) unconditional Flag6 + Flag5-v3-PSD (6,457,636 exts, t_0=4,664)",
        os.path.join(V30_DIR, "verifiers", "verify_domino_m7_exact.py"),
        "verify_domino_m7_exact.log",
    ),
    (
        "Wave 11: General bipartite log-saving degeneracy law (1500 de / ln(d+2), all t>=1)",
        os.path.join(V30_DIR, "verifiers", "verify_bipartite_log_degeneracy_exact.py"),
        "verify_bipartite_log_degeneracy_exact.log",
    ),
    (
        "Wave 12: Constant-slack cycles m_0(C_k) <= k + 3 (hypergeometric trace moments, Young q=16)",
        os.path.join(V30_DIR, "verifiers", "verify_constant_slack_k_plus_3_exact.py"),
        "verify_constant_slack_k_plus_3_exact.log",
    ),
    (
        "Wave 12: Universal packing law (slope-1 bipartite, additive rK_k, chi-chromatic)",
        os.path.join(V30_DIR, "verifiers", "verify_universal_packing_law_exact.py"),
        "verify_universal_packing_law_exact.log",
    ),
    (
        "Wave 12: Book sharp rigidity at m = 3r - 1 & AG(d, 3) disproofs at m = 3r - 2",
        os.path.join(V30_DIR, "verifiers", "verify_book_sharp_rigidity_exact.py"),
        "verify_book_sharp_rigidity_exact.log",
    ),
    (
        "Wave 13: 2-for-1 augmenting packing laws & Latin(Z_2^d) repair-edge separation",
        os.path.join(V30_DIR, "verifiers", "verify_augmenting_packing_and_repair_exact.py"),
        "verify_augmenting_packing_and_repair_exact.log",
    ),
    (
        "Wave 14: Universal unification (constant-slack subdivisions, critical-vertex packing, Track 2 diagnosis)",
        os.path.join(V30_DIR, "verifiers", "verify_wave14_universal_unification_exact.py"),
        "verify_wave14_universal_unification_exact.log",
    ),
    (
        "Wave 15: Sharp rigidity reinforcement (K_{2,4} m=9 all-t Type-T, Book B_r K_1+(r-1)K_3, Bowtie W_cut defect gap)",
        os.path.join(V30_DIR, "verifiers", "verify_wave15_rigidity_reinforcement_exact.py"),
        "verify_wave15_rigidity_reinforcement_exact.log",
    ),
]

HEAVY_STDLIB_CHECKS = [
    (
        "Wave 4–5 (Heavy): Cycle PSD 8 exact certs & m >= 2k - 7 ALL k >= 8 closure",
        os.path.join(V30_DIR, "verifiers", "verify_ck_2k_minus_7_complete_exact.py"),
        "verify_ck_2k_minus_7_complete_exact.log",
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
    ap.add_argument("--include-heavy", action="store_true", help="Also run heavy cycle PSD exact certificate verifier (~10 min)")
    args = ap.parse_args()

    checks = list(STDLIB_CHECKS)
    if args.include_heavy:
        checks.extend(HEAVY_STDLIB_CHECKS)

    t_start = time.time()
    passed = 0
    for label, path, log_name in checks:
        if run_check(label, path, log_name, args.write_logs):
            passed += 1
    total = len(checks)
    print(f"\n============================================================")
    print(f"v3.0-dev pure-stdlib suite: {passed}/{total} PASS in {time.time() - t_start:.2f}s")
    print(f"============================================================")
    return 0 if passed == total else 1


if __name__ == "__main__":
    raise SystemExit(main())
