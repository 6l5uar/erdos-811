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
  4. verifiers/verify_bowtie_wave3_exact.py
     (Wave 3 Front 1: Bowtie m=6 quantitative W33>=14/25, W33&M=0, M=0&K4-free, K4-free=>M>=1/600)
  5. verifiers/verify_k5b_snf_classify_exact.py
     (Wave 4 Front 1: citation-free exact integer SNF classification of |D|+|S|<=22 5-sets)
  6. verifiers/verify_k5b_all_integers_exact.py
     (Wave 4 Front 1: 100% zero-float K_{5,b} all integers b>=73,465 master verifier)
  7. verifiers/verify_bowtie_wave3_rain_lean_exact.py
     (Wave 3b Lean 4: Bowtie m=6 rain-only W33>=3/20 t0=1 & W33&M=0 infeas certs)
  8. verifiers/verify_fqd_mod_H_k2b_exact.py
     (Wave 5a: Unified F_q^D / H projection-fiber K_{2,b} theorem, 50 zero-slack b<=200)
  9. verifiers/verify_wave5_kab_bounds_exact.py
     (Wave 5a: Furedi K_{a,b} positive bound audit & F_2^d K_{3, 2^{d-2}+1} m_0>=4b-4)
  10. verifiers/verify_polygon_cc_k5b_exact.py
     (Wave 6a: Polygon 1-factorization CC-Occupancy odd K_{5,b}, b=59..65, zero SNF)
  11. verifiers/verify_wave6b_max_sidon_tripartite_exact.py
     (Wave 6b: Maximal-Sidon 3-stratum + N_2eq odd K_{5,b} b>=47 & K_{7,b} b>=21;
      mixed P2_poly / 5-set P3_poly tripartite K_{5,5,9}, K_{5,7,7}, K_{4,7,9})
  12. verifiers/verify_wave7_master_exact.py
     (Wave 7 hardened: K_{a,b} Theta(a^2 b / ln a) law, Airtight Weighted-3-Graph rK3 cascade,
      TRUE-M Polygon pure-DS tripartite, Cyclic/Polygon prisms & Non-Prism v=36)
  13. verifiers/verify_wave8_master_exact.py
     (Wave 8 hardened: Restricted-Domain Dawson-Sankoff tripartite/prisms,
      Formal Generic-Degree Stratification odd K_{5,b} b=43..57 zero SNF)
  14. verifiers/verify_wave9_grand_universal_laws_exact.py
     (Wave 9 hardened: uniform-alpha linear degeneracy, Tree-Quotient OEIS A000311 EGF,
      Prism K_a[]K_2 a>=15, Dirac boundary v>=35, multipartite Markov-K benchmarks)
  15. verifiers/verify_wave10_crowning_universal_laws_exact.py
     (Wave 10 hardened: Abel K=200 non-uniform potential, gap-free log-degree,
      >50% Zero-One law v>=59, TRUE 4*ln(v) universal LB c0=1/17, Dirac v=35..56)
  16. verifiers/verify_k4_m9_m10_m11_exact.py
     (Wave 11 Lean 4: K_4 for m = 11, 10 [t0=1 zero-exc] & m = 9 [t0=487] 5-val rain5 certs)
  17. verifiers/verify_k5p4_ge8_exact.py
     (Wave 12 Lean 4: K_5-(P_3⊔K_2) ALL m>=8 [m>=9 t0=1 zero-exc, m=8 t0=22] 5-val rain5 certs)
  18. verifiers/verify_b3_m8_exact.py
     (Wave 12 Tier B: Book B_3 m=8 [t0=406,319, n0=3,250,553] exact TB-PSD+Flag5 cert)
  19. verifiers/verify_bowtie_1v_6classes_exact.py
     (Wave 15 Lean 4: Bowtie m=6 6 all-t 1-vertex palette-class eliminations, 332/1,024 under M=0)
  20. verifiers/verify_latin_z2d_zero_density_exact.py
     (Wave 16 Lean 4: Latin(Z_2^d) balanced colorings & zero-density barriers for m=8 graphs)
  21. verifiers/verify_polygon_abelian_barriers_exact.py
     (Wave 17 Lean 4: Zero-repair-edge PolygonBlowup(F_p^d, s), K_{2,(3^d-1)/2}+e, G_{9,b}, B_4)
  22. verifiers/verify_k2r_3r_minus_2_exact.py
     (Wave 18 Lean 4: Sharp K_{2,r} at m=3r-2 t>=3, AG(d,3) t=2 sharpness, K_{2,4} m=10 & K_{2,4}/e ≅ B_3)
  23. verifiers/verify_bowtie_wcut_3of9_exact.py
     (Wave 19 Lean 4: Bowtie m=6 W_cut(3,3) 1-vertex 6/9->3/9 rigidity, all t>=1)

Optional Stage 2 diagnostics (with --include-diagnostics; requires numpy/scipy/pysat/cvxpy):
  14. diagnostics/probe_bowtie_m6_stability.py
  15. diagnostics/probe_bipartite_frontier.py
  16. diagnostics/probe_bowtie_clarabel_profile.py
  17. diagnostics/probe_bowtie_m0_6v_dissect.py
  18. diagnostics/probe_bowtie_k4_root_psd.py
  19. diagnostics/probe_k24_k25_quotient.py
  20. diagnostics/probe_bowtie_k4_507_wedderburn.py
  21. diagnostics/probe_positive_kab_and_k4b.py
  22. diagnostics/probe_affine_quotient_kab.py
  23. diagnostics/probe_open1_biclique_tripartite.py
  24. diagnostics/probe_bowtie_m0_18roots_graphon.py
  25. diagnostics/probe_polygon_sis_oracle.py
  26. diagnostics/probe_bowtie_root14_coupled_psd.py
  27. diagnostics/probe_wave7_nonabelian_and_k222.py
  28. diagnostics/k222_m12_sa.cpp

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
    (
        "Wave 3 Front 1: Bowtie (m=6) W33>=14/25 & M=0 certs",
        os.path.join(V25_DIR, "verifiers", "verify_bowtie_wave3_exact.py"),
        "verify_bowtie_wave3_exact.log",
    ),
    (
        "Wave 4 Front 1: K_{5,b} exact SNF 5-set classifier",
        os.path.join(V25_DIR, "verifiers", "verify_k5b_snf_classify_exact.py"),
        "verify_k5b_snf_classify_exact.log",
    ),
    (
        "Wave 4 Front 1: K_{5,b} 100% all-integers verifier",
        os.path.join(V25_DIR, "verifiers", "verify_k5b_all_integers_exact.py"),
        "verify_k5b_all_integers_exact.log",
    ),
    (
        "Wave 3b Lean 4: Bowtie rain-only W33>=3/20 & M=0",
        os.path.join(V25_DIR, "verifiers", "verify_bowtie_wave3_rain_lean_exact.py"),
        "verify_bowtie_wave3_rain_lean_exact.log",
    ),
    (
        "Wave 5a: Unified F_q^D / H projection-fiber K_{2,b}",
        os.path.join(V25_DIR, "verifiers", "verify_fqd_mod_H_k2b_exact.py"),
        "verify_fqd_mod_H_k2b_exact.log",
    ),
    (
        "Wave 5a: Furedi K_{a,b} & F_2^d K_{3,b} bounds",
        os.path.join(V25_DIR, "verifiers", "verify_wave5_kab_bounds_exact.py"),
        "verify_wave5_kab_bounds_exact.log",
    ),
    (
        "Wave 6a: Polygon CC-Occupancy odd K_{5,b} (b=59..65)",
        os.path.join(V25_DIR, "verifiers", "verify_polygon_cc_k5b_exact.py"),
        "verify_polygon_cc_k5b_exact.log",
    ),
    (
        "Wave 6b: Maximal-Sidon & 5-set Bonferroni tripartite",
        os.path.join(V25_DIR, "verifiers", "verify_wave6b_max_sidon_tripartite_exact.py"),
        "verify_wave6b_max_sidon_tripartite_exact.log",
    ),
    (
        "Wave 7 hardened: K_{a,b} law, rK3 cascade, DS bounds",
        os.path.join(V25_DIR, "verifiers", "verify_wave7_master_exact.py"),
        "verify_wave7_master_exact.log",
    ),
    (
        "Wave 8 hardened: DS tripartite/prisms & odd K_{5,43..57}",
        os.path.join(V25_DIR, "verifiers", "verify_wave8_master_exact.py"),
        "verify_wave8_master_exact.log",
    ),
    (
        "Wave 9 hardened: Grand Universal Laws I-IV",
        os.path.join(V25_DIR, "verifiers", "verify_wave9_grand_universal_laws_exact.py"),
        "verify_wave9_grand_universal_laws_exact.log",
    ),
    (
        "Wave 10 hardened: Abel K=200, Zero-One, Dirac v>=35",
        os.path.join(V25_DIR, "verifiers", "verify_wave10_crowning_universal_laws_exact.py"),
        "verify_wave10_crowning_universal_laws_exact.log",
    ),
    (
        "Wave 11 Lean 4: K_4 m=9,10,11 5-val rain5 certs",
        os.path.join(V25_DIR, "verifiers", "verify_k4_m9_m10_m11_exact.py"),
        "verify_k4_m9_m10_m11_exact.log",
    ),
    (
        "Wave 12 Lean 4: K5_minus_P4 ALL m>=8 rain5 certs",
        os.path.join(V25_DIR, "verifiers", "verify_k5p4_ge8_exact.py"),
        "verify_k5p4_ge8_exact.log",
    ),
    (
        "Wave 12 Tier B: Book B_3 m=8 TB-PSD+Flag5 cert",
        os.path.join(V25_DIR, "verifiers", "verify_b3_m8_exact.py"),
        "verify_b3_m8_exact.log",
    ),
    (
        "Wave 15 Lean 4: Bowtie (m=6) 1v 6-class rigidity",
        os.path.join(V25_DIR, "verifiers", "verify_bowtie_1v_6classes_exact.py"),
        "verify_bowtie_1v_6classes_exact.log",
    ),
    (
        "Wave 16 Lean 4: Latin(Z_2^d) zero-density barriers",
        os.path.join(V25_DIR, "verifiers", "verify_latin_z2d_zero_density_exact.py"),
        "verify_latin_z2d_zero_density_exact.log",
    ),
    (
        "Wave 17 Lean 4: PolygonBlowup(F_p^d) barriers",
        os.path.join(V25_DIR, "verifiers", "verify_polygon_abelian_barriers_exact.py"),
        "verify_polygon_abelian_barriers_exact.log",
    ),
    (
        "Wave 18 Lean 4: Sharp K_{2,r} at m=3r-2 & AG(d,3)",
        os.path.join(V25_DIR, "verifiers", "verify_k2r_3r_minus_2_exact.py"),
        "verify_k2r_3r_minus_2_exact.log",
    ),
    (
        "Wave 19 Lean 4: Bowtie W_cut(3,3) 1v 6/9->3/9",
        os.path.join(V25_DIR, "verifiers", "verify_bowtie_wcut_3of9_exact.py"),
        "verify_bowtie_wcut_3of9_exact.log",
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
    (
        "Bowtie (m=6) Wedderburn CLARABEL extremal profile",
        os.path.join(V25_DIR, "diagnostics", "probe_bowtie_clarabel_profile.py"),
        "probe_bowtie_clarabel_profile.log",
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
