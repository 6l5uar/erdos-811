# `research/v3_0/` — `v3.0-dev` Breakthroughs (Waves 1–3)

Independent, zero-float pure-stdlib verification suite accompanying the `v3.0-dev` pure-kernel Lean 4.33.1 modules [`lean/Erdos811/ConsumptionSubtractedAbel.lean`](../../lean/Erdos811/ConsumptionSubtractedAbel.lean) (17 audited theorems incl. 6 `fc_*` bridges), [`lean/Erdos811/CliqueThreeQuarters.lean`](../../lean/Erdos811/CliqueThreeQuarters.lean) (4 audited theorems incl. 2 `fc_*` bridges), [`lean/Erdos811/ShearerIndep.lean`](../../lean/Erdos811/ShearerIndep.lean) (5 audited theorems), [`lean/Erdos811/KabMatchingLaw.lean`](../../lean/Erdos811/KabMatchingLaw.lean) (9 audited theorems incl. 1 `fc_*` bridge), [`lean/Erdos811/VerstraeteWilson4Uniform.lean`](../../lean/Erdos811/VerstraeteWilson4Uniform.lean) (7 audited theorems), and [`lean/Erdos811/CliqueMatchingLaw.lean`](../../lean/Erdos811/CliqueMatchingLaw.lean) (5 audited theorems incl. 1 `fc_*` bridge), advancing the library from **474 → 521** audited theorems.

## Quick Start

```powershell
python research/v3_0/run_all_verifiers.py
python research/v3_0/run_all_verifiers.py --write-logs
```

## Wave 1 Summary (`v2.5.0` → `v3.0-dev`)

### Tier A — Pure-Kernel Lean 4.33.1 (`0` `sorry`, `0` `native_decide`, `0` `maxHeartbeats`, standard axioms only)

1. **`lean/Erdos811/ConsumptionSubtractedAbel.lean` (17 audited: 11 theorems + 6 `fc_*` bridges)** — Unused-color cherry restriction (`Ū_i = [m] \ U_i`) + 3-line rational convexity identity eliminating double-charging of consumed cherries, for **ALL `t ≥ 1`, `k ≤ e`, zero exceptions**:
   - General `d ≥ 2` (`Δ`-free): **`m ≥ 1.78 d e`** (`hasRainbow_consumption_general_178`, `-34.7%` vs `v2.5` `2.7275 d e`)
   - `d ≤ 2`: **exact `m ≥ 3 e`** (`hasRainbow_consumption_2deg_3`, `-21.2%` vs `v2.5` `3.8052 e`) and **`m ≥ 2.80 e` for `t ≥ 10`** (`hasRainbow_consumption_2deg_280_t10`, breaking `3e` in pure-kernel Lean 4)
   - `d ≤ 3`: **`m ≥ 4.50 e`** (`hasRainbow_consumption_3deg_450`, `-30.4%` vs `v2.5` `6.4650 e`)
   - `d ≤ 4`: **`m ≥ 6.25 e`** (`hasRainbow_consumption_4deg_625`, `-32.0%` vs `v2.5` `9.1852 e`)
   - Planar `d ≤ 5`: **exact `m ≥ 8 e`** (`hasRainbow_consumption_planar_8`, `-32.8%` vs `v2.5` `11.9085 e`, **`41.3×`** vs `v2.0` `330 e`)
2. **`lean/Erdos811/CliqueThreeQuarters.lean` (4 audited: 2 theorems + 2 `fc_*` bridges)** — Halves `LinearDegeneracy.hasRainbow_clique_3_2_k3` (`(3/2) k³` with large `t₀`) and eliminates `t₀` completely:
   - **`hasRainbow_clique_3_4_k3`:** `m ≥ ⌈(3/4) k³⌉` for **ALL `k ≥ 2`, ALL `t ≥ 1`** (zero `t₀`, + `fc_hasRainbow_clique_3_4_k3`)
   - **`hasRainbow_clique_71_100_k3`:** `m ≥ ⌈(71/100) k³⌉` for **ALL `k ≥ 100`, ALL `t ≥ 1`** (+ `fc_hasRainbow_clique_71_100_k3`)

### Tier B — Pure-Stdlib Zero-Float Verifiers (`4/4 PASS`, zero external dependencies)

- `verifiers/verify_consumption_subtracted_abel_exact.py` — `K = 200/400` tighter certificates (`1.76 d e`, `2.99 e` [`t ≥ 2`], `2.78 e` [`t ≥ 10`], `4.48 e`, `6.22 e`, `7.96 e`), plus `5,810` graph-boundary and `200` convexity audits.
- `verifiers/verify_unused_color_abel_exact.py` — Independent unused-color Abel baseline and `75/75` cherry identity audits.
- `verifiers/verify_clique_3_4_k3_exact.py` — Universal cliques `m₀(K_k) ≤ ⌈(3/4) k³⌉` (`∀ k ≥ 2, ∀ t ≥ 1`) and `0.71 k³` (`k ≥ 100`).
- `verifiers/verify_kab_all_ab_master_exact.py` — **Zero-exception, citation-free (0 Stirling, 0 Füredi) two-parameter law for ALL integers `a ≥ 2, b ≥ a`:**
  `(1/46) a² b / ln(a + 2) ≤ m₀(K_{a,b}) ≤ 10 a² b / ln(a + 2)` (`87/87` Type-2 triangle patterns verified; sharpened asymptotic constants `C_up ∈ {8, 6, 5, 4, 3}` and `c_lo = 1/12` for `a ≥ 250`).

## Wave 2 Summary (`495 → 509` Audited Theorems)

### Tier A — Pure-Kernel Lean 4.33.1 (`0` `sorry`, `0` `native_decide`, `0` `maxHeartbeats`, standard axioms only)

1. **`lean/Erdos811/ShearerIndep.lean` (5 audited theorems)** — Self-contained, singularity-free Shearer independence-number bound via `shearerF x = ln(x + 5) / (2(x + 5))`:
   - `shearerF_ode_le_one`, `shearerF_tangent_le` — closed-form ODE and convexity/tangent-line lemmas
   - `shearer_triangle_free_indepSet_lb`, `shearer_linearized_indepSet_lb`, `shearer_subsample_indepSet_lb`
2. **`lean/Erdos811/KabMatchingLaw.lean` (9 audited theorems incl. 1 `fc_*` bridge)** — Zero-exception, citation-free (0 Stirling, 0 Füredi) two-parameter matching law for **ALL integers `a ≥ 2, b ≥ a`**:
   - **`kab_two_parameter_matching_law`:** `(1/46) a² b / ln(a + 2) ≤ m₀(K_{a,b}) ≤ 22 a² b / ln(a + 2)` (`1 ≤ m` on the lower bound, **ALL `t ≥ 1`** on the upper bound)
   - Lower bound (cyclic `r = 4`): `not_hasBalancedRainbowPropertyAt_of_Kab_base`, `exists_aut_graphKab`, `exists_aut_graphKabContract`, `not_hasBalancedRainbowPropertyAt_Kab_lower_ge250`, `not_hasBalancedRainbowPropertyAt_Kab_lower_all`
   - Upper bound (`C_up = 22`, `a₀ = 100,000`, `D₀ = √a / (10√ln(a+2))`, `87/87` canonical RGS triangle patterns checked by `decide`): `hasRainbow_Kab_upper_all`, `hasBalancedRainbowPropertyAt_Kab_upper_all`, `fc_hasRainbow_Kab_upper_all`

## Wave 3 Summary (`509 → 521` Audited Theorems)

### Tier A — Pure-Kernel Lean 4.33.1 (`0` `sorry`, `0` `native_decide`, `0` `maxHeartbeats`, standard axioms only)

1. **`lean/Erdos811/VerstraeteWilson4Uniform.lean` (7 audited theorems)** — First pure-kernel Lean 4 formalization of the Verstraëte–Wilson (2024/2026, *Random Structures & Algorithms*, arXiv:2409.19908) locally sparse 4-uniform hypergraph independence number theorem, with explicit constants, bugfixed `f_s^+`, and 1-line finite Gibbs-entropy Claim 2:
   - `caro_tuza_4uniform`, `card_indepSets_le`, `gibbs_entropy_le`, `claim1_Xtot_le`, `claim2_EX_le`
   - **`verstraete_wilson_4uniform`:** `α(H) ≥ (1/18) N (ln d / d)^(1/3)` for all `d ≥ 10⁹`
   - **`verstraete_wilson_4uniform_cube`:** `(1/5832) N³ ln d ≤ α(H)³ d`
2. **`lean/Erdos811/CliqueMatchingLaw.lean` (5 audited theorems incl. 1 `fc_*` bridge)** — First pure-kernel Lean 4 bound breaking `O(k³)` for Erdős Problem #811, **zero exceptions, zero `t₀`, zero Stirling, zero external citations**:
   - **`clique_exact_matching_law`:** `(1/50) k³ / ln(k + 2) ≤ m₀(K_k) ≤ 200,000 k³ / ln(k + 2)` for **ALL integers `k ≥ 2`** (`1 ≤ m` on the lower bound, **ALL `t ≥ 1`** on the upper bound)
   - `not_hasBalancedRainbowPropertyAt_clique_lower_all` (`cyclicColoring` pigeonhole + `UniversalLawsTierA` for `k ≥ 119`)
   - `hasRainbow_clique_cube_div_log`, `hasBalancedRainbowPropertyAt_clique_cube_div_log`, `fc_hasRainbow_clique_cube_div_log` (`CliqueThreeQuarters` for `2 ≤ k < 10³⁶` + 5-structure probabilistic subsampling & `VerstraeteWilson4Uniform` for `k ≥ 10³⁶`)

### Tier B — Pure-Stdlib Zero-Float Verifier (`5/5 PASS`)

- `verifiers/verify_clique_matching_law_exact.py` — Exact `int`/`Fraction` audit of all `VerstraeteWilson4Uniform` and `CliqueMatchingLaw` rational constants (`C_up = 200,000`, `margin = 1.12025 ≥ 1`, `c_lo = 1/50`, `k_min = 119`) plus exact `Fraction` Claim 3/4 verification on `loose_C4` (`N = 12, |I(H)| = 3,217`) and `loose_C4_plus_branch` (`N = 15, |I(H)| = 24,327`).

## Recorded Overnight Stage 2 Frontier Diagnostics (Non-Tier-B)

To prevent duplicate computation in future waves:
- **Bowtie (`m = 6, M = 0`) `Flag6 ∩ Flag5-PSD ∩ K₂-Flag6-PSD`:** Bit-exact single-DGEMM Reynolds model (`W₆: 2.31e-29, FD: 1.03e-10`), L-BFGS-B `741` cumulative evals (`f_hat: 7.51e-5 → 8.790e-6`, `eq_inf: 2.071e-3`, `min5: -1.352e-5`, `min6: -2.583e-4` [`+_(3,2)`], `best_min_g: -3.576e-4 < 0`, `W33 = 0.76160`, `K4_5 = 0.08942`, Top `15/15` `K₅` orbits all `W33 = 1`) — converges monotonically toward the `c = 0` Gilbert ghost (`W33 ≈ 0.772`); `K₂`-Flag6-PSD alone does not achieve Farkas separation.
- **`K₄` (`m = 8, M = 0`) TRUE `Flag6` Pure-LP (`18,982 × 578,018`):** C++20 SPG converges in `13.86s` (`FEASIBLE_CONVERGED`, `f = 4.915e-15, eq_inf = 5.298e-6`) — PSD coupling is mandatory.
- **`K_{3,4}` (`m = 12`) SA:** `K₂₅` (`3,757 → 2,161`) and `K₄₉` (`667,415 → 271,546`) — no small cyclic counterexamples found.
- **`K_{2,4}` (`m = 8`) Tutte–Berge residue LP:** 8-color `ν ≤ 3` (`17` types) + 7-color `w₀₀ = 1, ν ≤ 2` (`8` types, all `minL' ≥ 1.0`) audited.
