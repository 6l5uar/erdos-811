import Erdos811.VerstraeteWilson4Uniform
import Erdos811.CliqueThreeQuarters
import Erdos811.UniversalLawsTierA
import Erdos811.ZeroDensityBarriers
import Erdos811.TheoryOf811

/-!
# Zero-Exception Exact Clique Matching Law: `m₀(K_k) = Θ(k³ / ln(k + 2))`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Proves the first pure-kernel Lean 4 bound breaking `O(k³)` for Erdős Problem #811,
with **zero exceptions**, **zero `t₀`**, **zero Stirling**, and **zero external citations**:
```
  For ALL integers k ≥ 2:
    (1 / 50) * k³ / ln(k + 2)  ≤  m₀(K_k)  ≤  200,000 * k³ / ln(k + 2)
```
- **Lower bound (`not_hasBalancedRainbowPropertyAt_clique_lower_all`, all `k ≥ 2, m ≥ 1`):**
  Combines cyclic pigeonhole (`m < C(k, 2)`) with `UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_clique_cube_div_log` (`k ≥ 119`).
- **Upper bound (`hasRainbow_clique_cube_div_log`, all `k ≥ 2, ALL t ≥ 1`):**
  Combines `CliqueThreeQuarters.hasRainbow_clique_3_4_k3` (`2 ≤ k < 10^36`) with
  finite-`Finset` probabilistic subsampling + pruning to a locally sparse 4-uniform
  hypergraph and `VerstraeteWilson4Uniform.verstraete_wilson_4uniform_cube` (`k ≥ 10^36`).
-/

namespace Erdos811.CliqueMatchingLaw

open Finset Erdos811 Erdos811.VerstraeteWilson4Uniform Erdos811.TheoryOf811
open scoped BigOperators

/-! ### 1. Lower Bound for ALL `k ≥ 2`, ALL `m ≥ 1` -/

private lemma log_238_le_55_div_10 : Real.log (238 : ℝ) ≤ 55 / 10 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 238)]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsp : Real.exp (55 / 10 : ℝ) ^ 2 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hsq : (238 : ℝ) ^ 2 ≤ Real.exp (55 / 10 : ℝ) ^ 2 := by
    rw [hsp]
    calc (238 : ℝ) ^ 2 ≤ (2718 / 1000 : ℝ) ^ 11 := by norm_num
      _ ≤ (Real.exp 1) ^ 11 := pow_le_pow_left₀ (by norm_num) h1 11
  by_contra hgt; push Not at hgt
  nlinarith [sq_nonneg (238 - Real.exp (55 / 10 : ℝ)), Real.exp_pos (55 / 10 : ℝ)]

private lemma log_121_ge_479_div_100 : (479 / 100 : ℝ) ≤ Real.log (121 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 121)]
  have h1 : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (479 / 100 : ℝ) ^ 100 = (Real.exp 1) ^ 479 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle : Real.exp (479 / 100 : ℝ) ^ 100 ≤ (121 : ℝ) ^ 100 := by
    rw [hpow]
    have h47 : (2719 / 1000 : ℝ) ^ 47 ≤ 262 * 10 ^ 18 := by norm_num
    have h470 : (2719 / 1000 : ℝ) ^ 470 ≤ (262 * 10 ^ 18 : ℝ) ^ 10 := by
      rw [show (470 : ℕ) = 47 * 10 by norm_num, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h47 10
    have h9 : (2719 / 1000 : ℝ) ^ 9 ≤ 8130 := by norm_num
    have hcomb : (262 * 10 ^ 18 : ℝ) ^ 10 * 8130 ≤ (121 : ℝ) ^ 100 := by
      have h262 : (262 : ℝ) ^ 10 ≤ 153 * 10 ^ 22 := by norm_num
      have h121 : (672 * 10 ^ 18 : ℝ) ≤ (121 : ℝ) ^ 10 := by norm_num
      have hstep1 : (262 : ℝ) ^ 10 * 8130 ≤ (672 : ℝ) ^ 10 := by
        calc (262 : ℝ) ^ 10 * 8130 ≤ (153 * 10 ^ 22) * 8130 :=
              mul_le_mul_of_nonneg_right h262 (by norm_num)
          _ ≤ (672 : ℝ) ^ 10 := by norm_num
      calc (262 * 10 ^ 18 : ℝ) ^ 10 * 8130
          = ((262 : ℝ) ^ 10 * 8130) * ((10 ^ 18 : ℝ) ^ 10) := by rw [mul_pow]; ring
        _ ≤ (672 : ℝ) ^ 10 * ((10 ^ 18 : ℝ) ^ 10) :=
              mul_le_mul_of_nonneg_right hstep1 (by positivity)
        _ = (672 * 10 ^ 18 : ℝ) ^ 10 := by rw [mul_pow]
        _ ≤ ((121 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) h121 10
        _ = (121 : ℝ) ^ 100 := by rw [← pow_mul]
    calc (Real.exp 1) ^ 479 ≤ (2719 / 1000 : ℝ) ^ 479 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1 479
      _ = (2719 / 1000 : ℝ) ^ 470 * (2719 / 1000 : ℝ) ^ 9 := by rw [← pow_add]
      _ ≤ (262 * 10 ^ 18 : ℝ) ^ 10 * 8130 := mul_le_mul h470 h9 (by positivity) (by positivity)
      _ ≤ (121 : ℝ) ^ 100 := hcomb
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 121) (by decide : 100 ≠ 0)
  linarith

private lemma log_ratio_le_of_ge_119 {k : ℕ} (hk : 119 ≤ k) :
    40 * Real.log (2 * (k : ℝ)) * (k : ℝ) ^ 2 ≤
      50 * Real.log ((k + 2 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 := by
  have hk_r : (119 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k_le : Real.log (2 * (k : ℝ)) ≤ Real.log ((k + 2 : ℕ) : ℝ) + Real.log 2 := by
    have hle : 2 * (k : ℝ) ≤ 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; linarith
    calc Real.log (2 * (k : ℝ))
        ≤ Real.log (2 * ((k + 2 : ℕ) : ℝ)) := Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log ((k + 2 : ℕ) : ℝ) := Real.log_mul (by norm_num) (by positivity)
      _ = _ := by ring
  have hlog2 : Real.log (2 : ℝ) ≤ 7 / 10 := by
    rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)]
    have h := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
  have hlog_k2 : (479 / 100 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
    log_121_ge_479_div_100.trans (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 121 ≤ k + 2)))
  have hfrac : ((k : ℝ) - 1) ^ 2 ≥ (118 / 119 : ℝ) ^ 2 * (k : ℝ) ^ 2 := by
    have h1 : (118 / 119 : ℝ) * (k : ℝ) ≤ (k : ℝ) - 1 := by linarith
    nlinarith [h1, hk_r]
  have hcoeff : 40 * (Real.log ((k + 2 : ℕ) : ℝ) + 7 / 10) ≤
      50 * (118 / 119 : ℝ) ^ 2 * Real.log ((k + 2 : ℕ) : ℝ) := by
    nlinarith [hlog_k2]
  nlinarith [h2k_le, hlog2, hfrac, hcoeff, sq_nonneg (k : ℝ),
             show 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) by linarith]

private lemma ge_119_of_clique_slack {k m : ℕ} (hk : 2 ≤ k)
    (hm : k * (k - 1) / 2 ≤ m)
    (hslack : 50 * (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3) : 119 ≤ k := by
  by_contra hlt
  push Not at hlt
  have h2m : k * (k - 1) ≤ 2 * m := by
    have hdvd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  have h2m_r : (k : ℝ) * ((k : ℝ) - 1) ≤ 2 * (m : ℝ) := by
    have h : ((k * (k - 1) : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast h2m
    push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at h; exact h
  have hln_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
  have hkey : 25 * ((k : ℝ) - 1) * Real.log ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    nlinarith [h2m_r, hslack, hln_nn]
  -- Check by splitting into intervals using elementary rational exp bounds
  have he_lt : Real.exp 1 ≤ 27183 / 10000 := by
    have h := Real.exp_bound (x := (1 : ℝ)) (n := 8) (by norm_num) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith [(abs_le.mp h).2]
  have hlog_ge : ∀ (a n : ℕ), 0 < a → (27183 / 10000 : ℝ) ^ n ≤ (a : ℝ) ^ 10 →
      (n : ℝ) / 10 ≤ Real.log (a : ℝ) := by
    intro a n ha hpow
    have he_pow : Real.exp ((n : ℝ) / 10) ^ 10 ≤ (a : ℝ) ^ 10 := by
      have : Real.exp ((n : ℝ) / 10) ^ 10 = (Real.exp 1) ^ n := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt n).trans hpow
    have hle : Real.exp ((n : ℝ) / 10) ≤ (a : ℝ) := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (a : ℝ)) (by decide : 10 ≠ 0)
      linarith
    exact (Real.le_log_iff_exp_le (by exact_mod_cast ha)).mpr hle
  have hk_r : (k : ℝ) ≤ 118 := by exact_mod_cast (by omega : k ≤ 118)
  by_cases h1 : k ≤ 10
  · have hlog : 1 - 1 / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
      rw [Real.log_inv] at h
      rw [one_div]
      linarith
    have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h2' : (k : ℝ) ^ 2 < 25 * ((k : ℝ) - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ)) := by
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by linarith
      push_cast
      rw [show 1 - 1 / ((k : ℝ) + 2) = ((k : ℝ) + 1) / ((k : ℝ) + 2) by field_simp [hpos.ne']; ring,
          mul_div_assoc', lt_div_iff₀ hpos]
      nlinarith [sq_nonneg ((k : ℝ) - 2), show (k : ℝ) ≤ 10 by exact_mod_cast h1]
    have h3' : 25 * ((k : ℝ) - 1) * (1 - 1 / ((k + 2 : ℕ) : ℝ)) ≤
        25 * ((k : ℝ) - 1) * Real.log ((k + 2 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hlog (by linarith)
    linarith [hkey, h2', h3']
  · by_cases h2 : k ≤ 25
    · have hl : (24 / 10 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        (hlog_ge 13 24 (by decide) (by norm_num)).trans
          (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 13 ≤ k + 2)))
      have : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 11 ≤ k)
      have : (k : ℝ) ≤ 25 := by exact_mod_cast h2
      nlinarith
    · by_cases h3 : k ≤ 60
      · have hl : (32 / 10 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
          (hlog_ge 28 32 (by decide) (by norm_num)).trans
            (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 28 ≤ k + 2)))
        have : (26 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 26 ≤ k)
        have : (k : ℝ) ≤ 60 := by exact_mod_cast h3
        nlinarith
      · by_cases h4 : k ≤ 90
        · have hl : (41 / 10 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
            (hlog_ge 63 41 (by decide) (by norm_num)).trans
              (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 63 ≤ k + 2)))
          have : (61 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 61 ≤ k)
          have : (k : ℝ) ≤ 90 := by exact_mod_cast h4
          nlinarith
        · by_cases h5 : k ≤ 110
          · have hl : (45 / 10 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
              (hlog_ge 93 45 (by decide) (by norm_num)).trans
                (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 93 ≤ k + 2)))
            have : (91 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 91 ≤ k)
            have : (k : ℝ) ≤ 110 := by exact_mod_cast h5
            nlinarith
          · by_cases h6 : k ≤ 114
            · have hl : (47 / 10 : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
                (hlog_ge 113 47 (by decide) (by norm_num)).trans
                  (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 113 ≤ k + 2)))
              have : (111 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 111 ≤ k)
              have : (k : ℝ) ≤ 114 := by exact_mod_cast h6
              nlinarith
            · -- 115 ≤ k ≤ 118: check exact 1/100 precision via e^476 ≤ 117^100, e^477 ≤ 118^100, e^478 ≤ 119^100, e^479 ≤ 120^100
              have hlog100 : ∀ (a n : ℕ), 0 < a → (27183 / 10000 : ℝ) ^ n ≤ (a : ℝ) ^ 100 →
                  (n : ℝ) / 100 ≤ Real.log (a : ℝ) := by
                intro a n ha hpow
                have he_pow : Real.exp ((n : ℝ) / 100) ^ 100 ≤ (a : ℝ) ^ 100 := by
                  have : Real.exp ((n : ℝ) / 100) ^ 100 = (Real.exp 1) ^ n := by
                    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; ring
                  rw [this]
                  exact (pow_le_pow_left₀ (Real.exp_pos 1).le he_lt n).trans hpow
                have hle : Real.exp ((n : ℝ) / 100) ≤ (a : ℝ) := by
                  by_contra hgt; push Not at hgt
                  have := pow_lt_pow_left₀ hgt (by positivity : (0 : ℝ) ≤ (a : ℝ)) (by decide : 100 ≠ 0)
                  linarith
                exact (Real.le_log_iff_exp_le (by exact_mod_cast ha)).mpr hle
              have h47_b : (27183 / 10000 : ℝ) ^ 47 ≤ 259 * 10 ^ 18 := by norm_num
              have h470_b : (27183 / 10000 : ℝ) ^ 470 ≤ (259 * 10 ^ 18 : ℝ) ^ 10 := by
                rw [show (470 : ℕ) = 47 * 10 by norm_num, pow_mul]
                exact pow_le_pow_left₀ (by positivity) h47_b 10
              have h259_b : (259 : ℝ) ^ 10 ≤ 137 * 10 ^ 22 := by norm_num
              have hpow_ok : ∀ (a r : ℕ) (M : ℝ), 0 < a → (27183 / 10000 : ℝ) ^ r ≤ M →
                  (137 * 10 ^ 22 : ℝ) * M * 10 ^ 180 ≤ (a : ℝ) ^ 100 →
                  (470 + r : ℝ) / 100 ≤ Real.log (a : ℝ) := by
                intro a r M ha hrM hleM
                have h := hlog100 a (470 + r) ha (by
                  calc (27183 / 10000 : ℝ) ^ (470 + r)
                      = (27183 / 10000 : ℝ) ^ 470 * (27183 / 10000 : ℝ) ^ r := by rw [pow_add]
                    _ ≤ (259 * 10 ^ 18 : ℝ) ^ 10 * M := mul_le_mul h470_b hrM (by positivity) (by positivity)
                    _ = (259 : ℝ) ^ 10 * M * ((10 ^ 18 : ℝ) ^ 10) := by rw [mul_pow]; ring
                    _ ≤ (137 * 10 ^ 22 : ℝ) * M * ((10 ^ 18 : ℝ) ^ 10) := by
                          have hM : 0 ≤ M := le_trans (by positivity) hrM
                          have h1 := mul_le_mul_of_nonneg_right h259_b hM
                          exact mul_le_mul_of_nonneg_right h1 (by positivity)
                    _ = (137 * 10 ^ 22 : ℝ) * M * 10 ^ 180 := by rw [← pow_mul]
                    _ ≤ (a : ℝ) ^ 100 := hleM)
                simpa [Nat.cast_add] using h
              have hcases : k = 115 ∨ k = 116 ∨ k = 117 ∨ k = 118 := by omega
              rcases hcases with rfl | rfl | rfl | rfl
              · have hl1 := hpow_ok 117 6 405 (by decide) (by norm_num) (by
                  have : (117 : ℝ) ^ 10 ≥ 480 * 10 ^ 18 := by norm_num
                  calc _ ≤ (480 * 10 ^ 18 : ℝ) ^ 10 := by norm_num [mul_pow, ← pow_mul]
                    _ ≤ ((117 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) this 10
                    _ = (117 : ℝ) ^ 100 := by rw [← pow_mul])
                norm_num at hl1 hkey; linarith
              · have hl1 := hpow_ok 118 7 1100 (by decide) (by norm_num) (by
                  have : (118 : ℝ) ^ 10 ≥ 523 * 10 ^ 18 := by norm_num
                  calc _ ≤ (523 * 10 ^ 18 : ℝ) ^ 10 := by norm_num [mul_pow, ← pow_mul]
                    _ ≤ ((118 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) this 10
                    _ = (118 : ℝ) ^ 100 := by rw [← pow_mul])
                norm_num at hl1 hkey; linarith
              · have hl1 := hpow_ok 119 7 1100 (by decide) (by norm_num) (by
                  have : (119 : ℝ) ^ 10 ≥ 569 * 10 ^ 18 := by norm_num
                  calc _ ≤ (569 * 10 ^ 18 : ℝ) ^ 10 := by norm_num [mul_pow, ← pow_mul]
                    _ ≤ ((119 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) this 10
                    _ = (119 : ℝ) ^ 100 := by rw [← pow_mul])
                norm_num at hl1 hkey; linarith
              · have hl1 := hpow_ok 120 8 2989 (by decide) (by norm_num) (by
                  have : (120 : ℝ) ^ 10 ≥ 619 * 10 ^ 18 := by norm_num
                  calc _ ≤ (619 * 10 ^ 18 : ℝ) ^ 10 := by norm_num [mul_pow, ← pow_mul]
                    _ ≤ ((120 : ℝ) ^ 10) ^ 10 := pow_le_pow_left₀ (by positivity) this 10
                    _ = (120 : ℝ) ^ 100 := by rw [← pow_mul])
                norm_num at hl1 hkey; linarith

/-- **Zero-Exception Clique Lower Bound (ALL `k ≥ 2`, ALL `m ≥ 1`):**
If `50 * m * ln(k + 2) ≤ k³`, then `¬ HasBalancedRainbowPropertyAt (⊤ : SimpleGraph (Fin k)) m`. -/
theorem not_hasBalancedRainbowPropertyAt_clique_lower_all {k m : ℕ}
    (hk : 2 ≤ k) (hm_pos_nat : 1 ≤ m)
    (hm : 50 * (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3) :
    ¬ ZeroDensityBarriers.HasBalancedRainbowPropertyAt (⊤ : SimpleGraph (Fin k)) m := by
  by_cases hm_lt : m < k * (k - 1) / 2
  · -- Pigeonhole: cyclic m-coloring has only m < C(k,2) colors
    rintro ⟨t₀, hall⟩
    have hm_pos : 0 < m := hm_pos_nat
    set r := max t₀ 1
    let π : Fin (r * m) → Fin m := fun i => ⟨i.val % m, Nat.mod_lt _ hm_pos⟩
    have hπ : IsBalancedCyclicPartition r m π := by
      intro col
      have hbij : (Finset.univ.filter (fun i : Fin (r * m) => π i = col)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun i _ => ⟨i.val / m,
            Nat.div_lt_of_lt_mul (by have := i.isLt; linarith)⟩)
          (fun _ _ => mem_univ _)
          (fun i₁ h1 i₂ h2 heq => by
            have hm1 : i₁.val % m = col.val := congrArg Fin.val (mem_filter.mp h1).2
            have hm2 : i₂.val % m = col.val := congrArg Fin.val (mem_filter.mp h2).2
            have hd : i₁.val / m = i₂.val / m := congrArg Fin.val heq
            apply Fin.ext
            have e1 := Nat.div_add_mod i₁.val m
            have e2 := Nat.div_add_mod i₂.val m
            rw [← e1, ← e2, hd, hm1, hm2])
          (fun q _ => by
            have hlt : q.val * m + col.val < r * m := by
              have hq := q.isLt; have hc := col.isLt; nlinarith
            refine ⟨⟨q.val * m + col.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
            · apply Fin.ext; dsimp [π]
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt col.isLt]
            · apply Fin.ext; dsimp
              rw [mul_comm q.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt col.isLt]; omega)
      simpa using hbij
    let c := cyclicColoring hm_pos π hπ
    have hno : ¬ HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
      rintro ⟨f, hrain⟩
      let colOf : (⊤ : SimpleGraph (Fin k)).edgeFinset → Fin m := fun ed =>
        c.color (f ed.1.out.1) (f ed.1.out.2)
      have hinj : Function.Injective colOf := by
        intro e₁ e₂ heq
        apply Subtype.ext
        have h1 : (⊤ : SimpleGraph (Fin k)).Adj e₁.1.out.1 e₁.1.out.2 := by
          have hm1 := SimpleGraph.mem_edgeFinset.mp e₁.2
          rw [← Quot.out_eq e₁.1] at hm1; exact hm1
        have h2 : (⊤ : SimpleGraph (Fin k)).Adj e₂.1.out.1 e₂.1.out.2 := by
          have hm2 := SimpleGraph.mem_edgeFinset.mp e₂.2
          rw [← Quot.out_eq e₂.1] at hm2; exact hm2
        have hs := hrain h1 h2 heq
        exact (Quot.out_eq e₁.1).symm.trans (hs.trans (Quot.out_eq e₂.1))
      have hle := Fintype.card_le_of_injective colOf hinj
      simp only [Fintype.card_coe, Fintype.card_fin, CliqueThreeQuarters.edgeCard_top] at hle
      omega
    have hord_c : 2 * r * m + 1 = m * (2 * r) + 1 := by ring
    have hno_cast : ¬ HasRainbow (hord_c ▸ c) (⊤ : SimpleGraph (Fin k)) := by
      have : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (cc : BalancedColoring n₁ m (2 * r)),
          ¬ HasRainbow cc (⊤ : SimpleGraph (Fin k)) →
          ¬ HasRainbow (he ▸ cc) (⊤ : SimpleGraph (Fin k)) := by
        intro n₁ n₂ he cc h; subst he; exact h
      exact this _ _ hord_c c hno
    exact hno_cast (hall (2 * r) (by omega) (hord_c ▸ c))
  · push Not at hm_lt
    have hk119 : 119 ≤ k := ge_119_of_clique_slack hk hm_lt hm
    have hratio := log_ratio_le_of_ge_119 hk119
    have hslack' : 40 * (m : ℝ) * Real.log (2 * (k : ℝ)) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have h1 : 40 * (m : ℝ) * Real.log (2 * (k : ℝ)) * (k : ℝ) ^ 2 ≤
          50 * (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hratio hm_nn]
      have h2 : 50 * (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) * ((k : ℝ) - 1) ^ 2 ≤
          (k : ℝ) ^ 3 * ((k : ℝ) - 1) ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg ((k : ℝ) - 1))]
      nlinarith [sq_pos_of_pos hk_pos]
    rintro ⟨t₀, hall⟩
    rcases UniversalLawsTierA.not_hasBalancedRainbowPropertyAt_clique_cube_div_log
        hk hm_lt hslack' t₀ with ⟨t, ht, c, hno⟩
    exact hno (hall t ht c)

/-! ### 2. Conflict Sets & Exact 5-Structure Bounds (ALL `t ≥ 1`) -/

def hasMonoCherry {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin n)) : Prop :=
  ∃ u ∈ S, ∃ v ∈ S, ∃ w ∈ S, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ c.color u v = c.color u w

def hasMonoMatch2 {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin n)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ x ∈ S, ∃ y ∈ S,
    a ≠ b ∧ x ≠ y ∧ a ≠ x ∧ a ≠ y ∧ b ≠ x ∧ b ≠ y ∧ c.color a b = c.color x y

noncomputable instance {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin n)) :
    Decidable (hasMonoCherry c S) := by unfold hasMonoCherry; exact inferInstance

noncomputable instance {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin n)) :
    Decidable (hasMonoMatch2 c S) := by unfold hasMonoMatch2; exact inferInstance

noncomputable def E3 {n m t : ℕ} (c : BalancedColoring n m t) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 3).filter (hasMonoCherry c)

noncomputable def E4 {n m t : ℕ} (c : BalancedColoring n m t) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 4).filter (hasMonoMatch2 c)

noncomputable def C2_5 {n m t : ℕ} (c : BalancedColoring n m t) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 5).filter
    (fun S => ∃ e₁ ∈ E4 c, ∃ e₂ ∈ E4 c, e₁ ≠ e₂ ∧ e₁ ∪ e₂ = S)

noncomputable def C2_6 {n m t : ℕ} (c : BalancedColoring n m t) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 6).filter
    (fun S => ∃ e₁ ∈ E4 c, ∃ e₂ ∈ E4 c, e₁ ≠ e₂ ∧ e₁ ∪ e₂ = S)

noncomputable def C3_9 {n m t : ℕ} (c : BalancedColoring n m t) : Finset (Finset (Fin n)) :=
  ((Finset.univ : Finset (Fin n)).powersetCard 9).filter
    (fun S => ∃ e₀ ∈ E4 c, ∃ e₁ ∈ E4 c, ∃ e₂ ∈ E4 c,
      e₀ ≠ e₁ ∧ e₁ ≠ e₂ ∧ e₂ ≠ e₀ ∧
      (∃ v₀ v₁ v₂, v₀ ≠ v₁ ∧ v₁ ≠ v₂ ∧ v₂ ≠ v₀ ∧
        v₀ ∈ e₀ ∩ e₁ ∧ v₁ ∈ e₁ ∩ e₂ ∧ v₂ ∈ e₂ ∩ e₀) ∧
      e₀ ∪ e₁ ∪ e₂ = S)

private lemma color_class_edge_card {n m t : ℕ} (c : BalancedColoring n m t) (col : Fin m) :
    2 * (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
      (fun e => ∃ u v : Fin n, e = {u, v} ∧ u ≠ v ∧ c.color u v = col)).card = n * t := by
  let M := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∃ u v : Fin n, e = {u, v} ∧ u ≠ v ∧ c.color u v = col)
  have hswap : 2 * M.card = ∑ u : Fin n, (c.colorNeighbors u col).card := by
    calc 2 * M.card = ∑ e ∈ M, e.card := by
            have : ∀ e ∈ M, e.card = 2 := fun e he => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
            rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = ∑ e ∈ M, ∑ u : Fin n, if u ∈ e then 1 else 0 := by
            congr 1; ext e; simp
      _ = ∑ u : Fin n, ∑ e ∈ M, if u ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ u : Fin n, (M.filter (fun e => u ∈ e)).card := by
            congr 1; ext u; exact (Finset.card_filter _ _).symm
      _ = ∑ u : Fin n, (c.colorNeighbors u col).card := by
            congr 1; ext u
            refine (Finset.card_bij (fun w _ => ({u, w} : Finset (Fin n))) ?_ ?_ ?_).symm
            · intro w hw
              have hne : w ≠ u := (BalancedColoring.mem_colorNeighbors.mp hw).1
              have hcol : c.color u w = col := (BalancedColoring.mem_colorNeighbors.mp hw).2
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne.symm⟩,
                 u, w, rfl, hne.symm, hcol⟩, Finset.mem_insert_self u _⟩
            · intro w1 h1 w2 h2 heq
              have h1n : w1 ≠ u := (BalancedColoring.mem_colorNeighbors.mp h1).1
              have h2n : w2 ≠ u := (BalancedColoring.mem_colorNeighbors.mp h2).1
              have : w1 ∈ ({u, w2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              simpa [h1n] using this
            · intro e he
              have hu : u ∈ e := (Finset.mem_filter.mp he).2
              rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2 with ⟨a, b, rfl, hab, hcol⟩
              simp only [mem_insert, mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact ⟨b, BalancedColoring.mem_colorNeighbors.mpr ⟨hab.symm, hcol⟩, rfl⟩
              · exact ⟨a, BalancedColoring.mem_colorNeighbors.mpr ⟨hab, by rw [c.symm]; exact hcol⟩, Finset.pair_comm _ _⟩
  rw [hswap]
  have : ∑ u : Fin n, (c.colorNeighbors u col).card = ∑ _u : Fin n, t :=
    Finset.sum_congr rfl (fun u _ => c.card_colorNeighbors u col)
  rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Helper: any monochromatic 2-matching inside a 4-set `{u, v, w, x}` (`x ∉ {u, v, w}`)
forces `x` to pair with one of `u, v, w` in the color of the opposite edge. -/
private lemma match2_four_eq {n m t : ℕ} (c : BalancedColoring n m t)
    {u v w x : Fin n} (hxu : x ≠ u) (hxv : x ≠ v) (hxw : x ≠ w)
    (hm : hasMonoMatch2 c {u, v, w, x}) :
    c.color u x = c.color v w ∨ c.color v x = c.color u w ∨ c.color w x = c.color u v := by
  have haux : ∀ {b p q : Fin n},
      b ≠ x → p ≠ x → q ≠ x → p ≠ q → b ≠ p → b ≠ q →
      b ∈ ({u, v, w} : Finset (Fin n)) →
      p ∈ ({u, v, w} : Finset (Fin n)) →
      q ∈ ({u, v, w} : Finset (Fin n)) →
      c.color x b = c.color p q →
      c.color u x = c.color v w ∨ c.color v x = c.color u w ∨ c.color w x = c.color u v := by
    intro b p q hbx hpx hqx hpq hbp hbq hb hp hq hcol
    have huvw_disj : u ≠ v ∧ u ≠ w ∧ v ≠ w := by
      have h3 : ({b, p, q} : Finset (Fin n)).card = 3 := by simp [hbp, hbq, hpq]
      have hsub : ({b, p, q} : Finset (Fin n)) ⊆ {u, v, w} := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle := Finset.card_le_card hsub
      rw [h3] at hle
      refine ⟨?_, ?_, ?_⟩
      · intro h; subst h
        have h2 : ({u, u, w} : Finset (Fin n)).card ≤ 2 := by
          rw [show ({u, u, w} : Finset (Fin n)) = {u, w} by ext z; simp]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
      · intro h; subst h
        have h2 : ({u, v, u} : Finset (Fin n)).card ≤ 2 := by
          rw [show ({u, v, u} : Finset (Fin n)) = {u, v} by ext z; simp [or_comm]]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
      · intro h; subst h
        have h2 : ({u, v, v} : Finset (Fin n)).card ≤ 2 := by
          rw [show ({u, v, v} : Finset (Fin n)) = {u, v} by ext z; simp]
          exact (Finset.card_insert_le _ _).trans (by simp)
        omega
    simp only [mem_insert, mem_singleton] at hb hp hq
    rcases hb with rfl | rfl | rfl
    · left; rw [c.symm, hcol]
      rcases hp with h | rfl | rfl
      · exact (hbp h.symm).elim
      · rcases hq with h' | h' | rfl
        · exact (hbq h'.symm).elim
        · exact (hpq h'.symm).elim
        · rfl
      · rcases hq with h' | rfl | h'
        · exact (hbq h'.symm).elim
        · exact c.symm _ _
        · exact (hpq h'.symm).elim
    · right; left; rw [c.symm, hcol]
      rcases hp with rfl | h | rfl
      · rcases hq with h' | h' | rfl
        · exact (hpq h'.symm).elim
        · exact (hbq h'.symm).elim
        · rfl
      · exact (hbp h.symm).elim
      · rcases hq with rfl | h' | h'
        · exact c.symm _ _
        · exact (hbq h'.symm).elim
        · exact (hpq h'.symm).elim
    · right; right; rw [c.symm, hcol]
      rcases hp with rfl | rfl | h
      · rcases hq with h' | rfl | h'
        · exact (hpq h'.symm).elim
        · rfl
        · exact (hbq h'.symm).elim
      · rcases hq with rfl | h' | h'
        · exact c.symm _ _
        · exact (hpq h'.symm).elim
        · exact (hbq h'.symm).elim
      · exact (hbp h.symm).elim
  rcases hm with ⟨a, ha, b, hb, p, hp, q, hq, hab, hpq, hap, haq, hbp, hbq, hcol⟩
  have hsub : ({a, b, p, q} : Finset (Fin n)) ⊆ {u, v, w, x} := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hcard4 : ({a, b, p, q} : Finset (Fin n)).card = 4 := by
    simp [hab, hap, haq, hbp, hbq, hpq]
  have hle4 : ({u, v, w, x} : Finset (Fin n)).card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
  have heq_set : ({a, b, p, q} : Finset (Fin n)) = {u, v, w, x} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hx_mem : x ∈ ({a, b, p, q} : Finset (Fin n)) := by rw [heq_set]; simp
  have drop_x : ∀ z ∈ ({u, v, w, x} : Finset (Fin n)), z ≠ x → z ∈ ({u, v, w} : Finset (Fin n)) := by
    intro z hz hzx; simp only [mem_insert, mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (hzx rfl).elim
  simp only [mem_insert, mem_singleton] at hx_mem
  rcases hx_mem with rfl | rfl | rfl | rfl
  · exact haux hab.symm hap.symm haq.symm hpq hbp hbq
      (drop_x _ hb hab.symm) (drop_x _ hp hap.symm) (drop_x _ hq haq.symm) hcol
  · exact haux hab hbp.symm hbq.symm hpq hap haq
      (drop_x _ ha hab) (drop_x _ hp hbp.symm) (drop_x _ hq hbq.symm) (by rw [c.symm]; exact hcol)
  · exact haux hpq.symm hap hbp hab haq.symm hbq.symm
      (drop_x _ hq hpq.symm) (drop_x _ ha hap) (drop_x _ hb hbp)
      hcol.symm
  · exact haux hpq haq hbq hab hap.symm hbp.symm
      (drop_x _ hp hpq) (drop_x _ ha haq) (drop_x _ hb hbq)
      (by rw [c.symm]; exact hcol.symm)

private lemma card_partnerSingle_le {n m t : ℕ} (c : BalancedColoring n m t) (u v w : Fin n) :
    ((Finset.univ \ ({u, v, w} : Finset (Fin n))).filter
      (fun x => hasMonoMatch2 c {u, v, w, x})).card ≤ 3 * t := by
  let S := c.colorNeighbors u (c.color v w) ∪ c.colorNeighbors v (c.color u w) ∪ c.colorNeighbors w (c.color u v)
  have hsub : (Finset.univ \ ({u, v, w} : Finset (Fin n))).filter
      (fun x => hasMonoMatch2 c {u, v, w, x}) ⊆ S := by
    intro x hx
    have hxn := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
    have hxu : x ≠ u := fun h => hxn (by simp [h])
    have hxv : x ≠ v := fun h => hxn (by simp [h])
    have hxw : x ≠ w := fun h => hxn (by simp [h])
    have h3 := match2_four_eq c hxu hxv hxw (Finset.mem_filter.mp hx).2
    simp only [S, mem_union, c.mem_colorNeighbors]
    rcases h3 with h | h | h
    · exact Or.inl (Or.inl ⟨hxu, h⟩)
    · exact Or.inl (Or.inr ⟨hxv, h⟩)
    · exact Or.inr ⟨hxw, h⟩
  exact (Finset.card_le_card hsub).trans (by
    calc S.card ≤ (c.colorNeighbors u (c.color v w)).card + (c.colorNeighbors v (c.color u w)).card +
            (c.colorNeighbors w (c.color u v)).card :=
            (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      _ = 3 * t := by rw [c.card_colorNeighbors, c.card_colorNeighbors, c.card_colorNeighbors]; ring)

private lemma card_partnerPairs_le {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) :
    (((Finset.univ \ ({u, v} : Finset (Fin n))).powersetCard 2).filter
      (fun T => hasMonoMatch2 c ({u, v} ∪ T))).card ≤ 2 * n * t := by
  let Mcol := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∃ a b : Fin n, e = {a, b} ∧ a ≠ b ∧ c.color a b = c.color u v)
  let Cross' := ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n))).filter
    (fun p : Fin n × Fin n => p.2 ∈ c.colorNeighbors v (c.color u p.1))
  have hsub' : (((Finset.univ \ ({u, v} : Finset (Fin n))).powersetCard 2).filter
      (fun T => hasMonoMatch2 c ({u, v} ∪ T))) ⊆
      Mcol ∪ Cross'.image (fun p => ({p.1, p.2} : Finset (Fin n))) := by
    intro T hT
    have hTsub := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).1
    have hTcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
    rcases Finset.card_eq_two.mp hTcard with ⟨x, y, hxy, rfl⟩
    have hx_not : x ∉ ({u, v} : Finset (Fin n)) :=
      (Finset.mem_sdiff.mp (hTsub (Finset.mem_insert_self x _))).2
    have hy_not : y ∉ ({u, v} : Finset (Fin n)) :=
      (Finset.mem_sdiff.mp (hTsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))).2
    have hxu : x ≠ u := fun h => hx_not (by simp [h])
    have hxv : x ≠ v := fun h => hx_not (by simp [h])
    have hyu : y ≠ u := fun h => hy_not (by simp [h])
    have hyv : y ≠ v := fun h => hy_not (by simp [h])
    have heq_set : ({u, v} : Finset (Fin n)) ∪ {x, y} = {u, v, x, y} := by
      ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
    have hm_set : hasMonoMatch2 c {u, v, x, y} := by
      have := (Finset.mem_filter.mp hT).2; rwa [heq_set] at this
    have h3 := match2_four_eq c hyu hyv hxy.symm hm_set
    rw [Finset.mem_union]
    rcases h3 with h | h | h
    · right
      exact Finset.mem_image.mpr ⟨(y, x), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
         BalancedColoring.mem_colorNeighbors.mpr ⟨hxv, by rw [h]⟩⟩, Finset.pair_comm y x⟩
    · right
      exact Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
         BalancedColoring.mem_colorNeighbors.mpr ⟨hyv, by rw [h]⟩⟩, rfl⟩
    · left
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩,
         x, y, rfl, hxy, h⟩
  have hM_le : Mcol.card ≤ n * t := by
    have := color_class_edge_card c (c.color u v)
    dsimp [Mcol] at *; omega
  have hC_le : Cross'.card ≤ n * t := by
    have hfib : Cross'.card = ∑ x : Fin n, (c.colorNeighbors v (c.color u x)).card := by
      calc Cross'.card
          = ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
              if p.2 ∈ c.colorNeighbors v (c.color u p.1) then 1 else 0 := Finset.card_filter _ _
        _ = ∑ x : Fin n, ∑ y : Fin n, if y ∈ c.colorNeighbors v (c.color u x) then 1 else 0 :=
              Finset.sum_product _ _ _
        _ = ∑ x : Fin n, (c.colorNeighbors v (c.color u x)).card := by
              congr 1; ext x; simp
    rw [hfib]
    have : ∑ x : Fin n, (c.colorNeighbors v (c.color u x)).card = ∑ _x : Fin n, t :=
      Finset.sum_congr rfl (fun x _ => c.card_colorNeighbors v (c.color u x))
    rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact (Finset.card_le_card hsub').trans (by
    calc (Mcol ∪ Cross'.image (fun p => ({p.1, p.2} : Finset (Fin n)))).card
        ≤ Mcol.card + (Cross'.image (fun p => ({p.1, p.2} : Finset (Fin n)))).card := Finset.card_union_le _ _
      _ ≤ Mcol.card + Cross'.card := Nat.add_le_add_left Finset.card_image_le _
      _ ≤ n * t + n * t := Nat.add_le_add hM_le hC_le
      _ = 2 * n * t := by ring)

private lemma card_E3_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (hm : 1 ≤ m) :
    ((E3 c).card : ℝ) ≤ (n : ℝ) ^ 3 / (2 * (m : ℝ)) := by
  have hsub : E3 c ⊆ (Finset.univ : Finset (Fin n)).biUnion (fun u =>
      (Finset.univ : Finset (Fin m)).biUnion (fun col =>
        ((c.colorNeighbors u col).powersetCard 2).image (insert u))) := by
    intro S hS
    have hc3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases (Finset.mem_filter.mp hS).2 with ⟨u, hu, v, hv, w, hw, huv, huw, hvw, hcol⟩
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨c.color u v, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨{v, w},
          Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hvw⟩, ?_⟩⟩⟩
    · intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact c.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩
      · exact c.mem_colorNeighbors.mpr ⟨huw.symm, hcol.symm⟩
    · refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      · have h1 : (insert u ({v, w} : Finset (Fin n))).card = 3 := by
          simp [huv, huw, hvw]
        omega
  have hnat : 2 * (E3 c).card ≤ n * m * t ^ 2 := by
    calc 2 * (E3 c).card
        ≤ 2 * ∑ u : Fin n, ∑ col : Fin m, (((c.colorNeighbors u col).powersetCard 2).image (insert u)).card :=
            Nat.mul_le_mul_left 2 ((Finset.card_le_card hsub).trans
              (Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))))
      _ ≤ 2 * ∑ u : Fin n, ∑ col : Fin m, ((c.colorNeighbors u col).powersetCard 2).card :=
            Nat.mul_le_mul_left 2 (Finset.sum_le_sum (fun _ _ =>
              Finset.sum_le_sum (fun _ _ => Finset.card_image_le)))
      _ = ∑ u : Fin n, ∑ _col : Fin m, (2 * t.choose 2) := by
            rw [Finset.mul_sum]; congr 1; ext u; rw [Finset.mul_sum]; congr 1; ext col
            rw [Finset.card_powersetCard, c.card_colorNeighbors]
      _ ≤ ∑ _u : Fin n, ∑ _col : Fin m, t ^ 2 := by
            refine Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => ?_))
            rw [Nat.choose_two_right]
            have h1 : t * (t - 1) ≤ t ^ 2 := by
              rw [sq]; exact Nat.mul_le_mul_left t (Nat.sub_le t 1)
            have h2 : 2 * (t * (t - 1) / 2) = t * (t - 1) :=
              Nat.mul_div_cancel' (Nat.even_mul_pred_self t).two_dvd
            omega
      _ = n * m * t ^ 2 := by simp [Finset.sum_const, smul_eq_mul]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have : m * t ≤ n := by omega
    exact_mod_cast this
  have hnat_r : 2 * ((E3 c).card : ℝ) ≤ (n : ℝ) * (m : ℝ) * (t : ℝ) ^ 2 := by exact_mod_cast hnat
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
  have hmt2 : (m : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmt 2
    linarith [show ((m : ℝ) * (t : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
  nlinarith [hnat_r, hmt2, show (0 : ℝ) ≤ (n : ℝ) by positivity]

private lemma card_E4_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (hm : 1 ≤ m) :
    ((E4 c).card : ℝ) ≤ (n : ℝ) ^ 4 / (8 * (m : ℝ)) := by
  let M (col : Fin m) := ((Finset.univ : Finset (Fin n)).powersetCard 2).filter
    (fun e => ∃ a b : Fin n, e = {a, b} ∧ a ≠ b ∧ c.color a b = col)
  have hsub : E4 c ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun col =>
      ((M col).powersetCard 2).image (fun P => P.biUnion id)) := by
    intro S hS
    have hc4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases (Finset.mem_filter.mp hS).2 with ⟨a, ha, b, hb, p, hp, q, hq, hab, hpq, hap, haq, hbp, hbq, hcol⟩
    have he1 : ({a, b} : Finset (Fin n)) ∈ M (c.color a b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hab⟩,
        a, b, rfl, hab, rfl⟩
    have he2 : ({p, q} : Finset (Fin n)) ∈ M (c.color a b) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hpq⟩,
        p, q, rfl, hpq, hcol.symm⟩
    have hne : ({a, b} : Finset (Fin n)) ≠ {p, q} := by
      intro heq
      have : a ∈ ({p, q} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self a _
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> contradiction
    refine Finset.mem_biUnion.mpr ⟨c.color a b, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨{({a, b} : Finset (Fin n)), {p, q}},
        Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩, ?_⟩⟩
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro z hz
        rcases Finset.mem_biUnion.mp hz with ⟨e, he, hze⟩
        simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl
        · have hze' : z = a ∨ z = b := by simpa [mem_insert, mem_singleton] using hze
          rcases hze' with rfl | rfl <;> assumption
        · have hze' : z = p ∨ z = q := by simpa [mem_insert, mem_singleton] using hze
          rcases hze' with rfl | rfl <;> assumption
      · have hcard : (({({a, b} : Finset (Fin n)), {p, q}} : Finset (Finset (Fin n))).biUnion id).card = 4 := by
          have : (({({a, b} : Finset (Fin n)), {p, q}} : Finset (Finset (Fin n))).biUnion id) = {a, b, p, q} := by
            ext z; simp only [mem_biUnion, mem_insert, mem_singleton, id_eq, exists_eq_or_imp, exists_eq_left]; tauto
          rw [this]; simp [hab, hap, haq, hbp, hbq, hpq]
        omega
  have hnat : 8 * (E4 c).card ≤ m * n ^ 2 * t ^ 2 := by
    calc 8 * (E4 c).card
        ≤ 8 * ∑ col : Fin m, (((M col).powersetCard 2).image (fun P => P.biUnion id)).card :=
            Nat.mul_le_mul_left 8 ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ ≤ 8 * ∑ col : Fin m, ((M col).powersetCard 2).card :=
            Nat.mul_le_mul_left 8 (Finset.sum_le_sum (fun _ _ => Finset.card_image_le))
      _ = ∑ col : Fin m, (8 * (M col).card.choose 2) := by
            rw [Finset.mul_sum]; congr 1; ext col; rw [Finset.card_powersetCard]
      _ ≤ ∑ _col : Fin m, (n * t) ^ 2 := by
            refine Finset.sum_le_sum (fun col _ => ?_)
            have h2M : 2 * (M col).card = n * t := color_class_edge_card c col
            rw [Nat.choose_two_right]
            have h1 : 2 * ((M col).card * ((M col).card - 1) / 2) ≤ (M col).card ^ 2 := by
              have ha : (M col).card * ((M col).card - 1) ≤ (M col).card ^ 2 := by
                rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
              have hb := Nat.mul_div_cancel' (Nat.even_mul_pred_self (M col).card).two_dvd
              omega
            have h4 : 4 * (M col).card ^ 2 = (n * t) ^ 2 := by
              rw [← h2M]; ring
            omega
      _ = m * n ^ 2 * t ^ 2 := by simp [Finset.sum_const, smul_eq_mul]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m * t ≤ n)
  have hnat_r : 8 * ((E4 c).card : ℝ) ≤ (m : ℝ) * (n : ℝ) ^ 2 * (t : ℝ) ^ 2 := by exact_mod_cast hnat
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (m : ℝ))]
  have hmt2 : (m : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmt 2
    linarith [show ((m : ℝ) * (t : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
  nlinarith [hnat_r, hmt2, sq_nonneg (n : ℝ)]

private lemma card_C2_5_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (hm : 1 ≤ m) :
    ((C2_5 c).card : ℝ) ≤ 9 * (n : ℝ) ^ 5 / (m : ℝ) ^ 2 := by
  let P (A : Finset (Fin n)) := (Finset.univ \ A).filter (fun x => hasMonoMatch2 c (insert x A))
  have hsub : C2_5 c ⊆ ((Finset.univ : Finset (Fin n)).powersetCard 3).biUnion (fun A =>
      ((P A) ×ˢ (P A)).image (fun p => A ∪ {p.1, p.2})) := by
    intro S hS
    have hS5 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases (Finset.mem_filter.mp hS).2 with ⟨e1, he1, e2, he2, hne, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).2
    have hinter : (e1 ∩ e2).card = 3 := by
      have := Finset.card_union_add_card_inter e1 e2; omega
    have hs1 : (e1 \ e2).card = 1 := by
      have := Finset.card_sdiff_add_card_inter e1 e2; omega
    have hs2 : (e2 \ e1).card = 1 := by
      have := Finset.card_sdiff_add_card_inter e2 e1
      rw [Finset.inter_comm] at this; omega
    rcases Finset.card_eq_one.mp hs1 with ⟨x, hx_eq⟩
    rcases Finset.card_eq_one.mp hs2 with ⟨y, hy_eq⟩
    let A := e1 ∩ e2
    have hxe1 : insert x A = e1 := by
      ext z; simp only [A, mem_insert, mem_inter]
      constructor
      · rintro (rfl | ⟨h1, _⟩)
        · have hxmem : z ∈ e1 \ e2 := by rw [hx_eq]; exact Finset.mem_singleton_self z
          exact (Finset.mem_sdiff.mp hxmem).1
        · exact h1
      · intro h1
        by_cases h2 : z ∈ e2
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_sdiff.mpr ⟨h1, h2⟩))
    have hye2 : insert y A = e2 := by
      ext z; simp only [A, mem_insert, mem_inter]
      constructor
      · rintro (rfl | ⟨_, h2⟩)
        · have hymem : z ∈ e2 \ e1 := by rw [hy_eq]; exact Finset.mem_singleton_self z
          exact (Finset.mem_sdiff.mp hymem).1
        · exact h2
      · intro h2
        by_cases h1 : z ∈ e1
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl (Finset.mem_singleton.mp (hy_eq ▸ Finset.mem_sdiff.mpr ⟨h2, h1⟩))
    have hx_not : x ∉ A := fun h => (Finset.mem_sdiff.mp (hx_eq ▸ Finset.mem_singleton_self x)).2 (Finset.mem_inter.mp h).2
    have hy_not : y ∉ A := fun h => (Finset.mem_sdiff.mp (hy_eq ▸ Finset.mem_singleton_self y)).2 (Finset.mem_inter.mp h).1
    refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hinter⟩,
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx_not⟩,
            hxe1.symm ▸ (Finset.mem_filter.mp he1).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy_not⟩,
            hye2.symm ▸ (Finset.mem_filter.mp he2).2⟩⟩, ?_⟩⟩
    rw [← hxe1, ← hye2]; ext z; simp [or_left_comm]
  have hP_le : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, (P A).card ≤ 3 * t := by
    intro A hA
    rcases Finset.card_eq_three.mp (Finset.mem_powersetCard.mp hA).2 with ⟨u, v, w, _, _, _, rfl⟩
    have hEq : P {u, v, w} = (Finset.univ \ ({u, v, w} : Finset (Fin n))).filter
        (fun x => hasMonoMatch2 c {u, v, w, x}) := by
      ext x; simp only [P, mem_filter]
      have : insert x ({u, v, w} : Finset (Fin n)) = {u, v, w, x} := by ext z; simp [or_comm, or_left_comm]
      rw [this]
    rw [hEq]; exact card_partnerSingle_le c u v w
  have hnat : (C2_5 c).card ≤ n ^ 3 * (3 * t) ^ 2 := by
    calc (C2_5 c).card
        ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 3,
            (((P A) ×ˢ (P A)).image (fun p => A ∪ {p.1, p.2})).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, (P A).card ^ 2 :=
            Finset.sum_le_sum (fun A _ => Finset.card_image_le.trans (by rw [Finset.card_product, sq]))
      _ ≤ ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard 3, (3 * t) ^ 2 :=
            Finset.sum_le_sum (fun A hA => Nat.pow_le_pow_left (hP_le A hA) 2)
      _ = n.choose 3 * (3 * t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ n ^ 3 * (3 * t) ^ 2 := by
            apply Nat.mul_le_mul_right
            calc n.choose 3 = n.choose 3 := rfl
              _ ≤ n ^ 3 := by
                  have h := Nat.descFactorial_le_pow n 3
                  rw [Nat.choose_eq_descFactorial_div_factorial]
                  exact (Nat.div_le_self _ _).trans h
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m * t ≤ n)
  have hnat_r : ((C2_5 c).card : ℝ) ≤ 9 * (n : ℝ) ^ 3 * (t : ℝ) ^ 2 := by
    have : ((C2_5 c).card : ℝ) ≤ ((n ^ 3 * (3 * t) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  have hmt2 : (m : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmt 2
    linarith [show ((m : ℝ) * (t : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
  nlinarith [hnat_r, hmt2, show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]

private lemma card_C2_6_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (hm : 1 ≤ m) :
    ((C2_6 c).card : ℝ) ≤ 9 * (n : ℝ) ^ 6 / (m : ℝ) ^ 2 := by
  let P (A : Finset (Fin n)) := ((Finset.univ \ A).powersetCard 2).filter
    (fun T => hasMonoMatch2 c (A ∪ T))
  have hsub : C2_6 c ⊆ ((Finset.univ : Finset (Fin n)).powersetCard 2).biUnion (fun A =>
      ((P A) ×ˢ (P A)).image (fun p => A ∪ p.1 ∪ p.2)) := by
    intro S hS
    have hS6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases (Finset.mem_filter.mp hS).2 with ⟨e1, he1, e2, he2, _, rfl⟩
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).2
    have hinter : (e1 ∩ e2).card = 2 := by
      have := Finset.card_union_add_card_inter e1 e2; omega
    have hs1 : (e1 \ e2).card = 2 := by
      have := Finset.card_sdiff_add_card_inter e1 e2; omega
    have hs2 : (e2 \ e1).card = 2 := by
      have hcard := Finset.card_sdiff_add_card_inter e2 e1
      rw [Finset.inter_comm] at hcard; omega
    let A := e1 ∩ e2
    have he1_eq : A ∪ (e1 \ e2) = e1 := by
      ext z; simp only [A, mem_union, mem_inter, mem_sdiff]; tauto
    have he2_eq : A ∪ (e2 \ e1) = e2 := by
      ext z; simp only [A, mem_union, mem_inter, mem_sdiff]; tauto
    refine Finset.mem_biUnion.mpr ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hinter⟩,
      Finset.mem_image.mpr ⟨(e1 \ e2, e2 \ e1), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hA => (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hA).2⟩, hs1⟩,
            he1_eq.symm ▸ (Finset.mem_filter.mp he1).2⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
            ⟨fun z hz => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
                fun hA => (Finset.mem_sdiff.mp hz).2 (Finset.mem_inter.mp hA).1⟩, hs2⟩,
            he2_eq.symm ▸ (Finset.mem_filter.mp he2).2⟩⟩, ?_⟩⟩
    ext z; simp only [A, mem_union, mem_inter, mem_sdiff]; tauto
  have hP_le : ∀ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (P A).card ≤ 2 * n * t := by
    intro A hA
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hA).2 with ⟨u, v, _, rfl⟩
    exact card_partnerPairs_le c u v
  have hnat : (C2_6 c).card ≤ n ^ 2 * (2 * n * t) ^ 2 := by
    calc (C2_6 c).card
        ≤ ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (P A).card ^ 2 :=
            (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum (fun A _ => Finset.card_image_le.trans (by rw [Finset.card_product, sq]))))
      _ ≤ ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard 2, (2 * n * t) ^ 2 :=
            Finset.sum_le_sum (fun A hA => Nat.pow_le_pow_left (hP_le A hA) 2)
      _ = n.choose 2 * (2 * n * t) ^ 2 := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ ≤ n ^ 2 * (2 * n * t) ^ 2 := Nat.mul_le_mul_right _ (by
            rw [Nat.choose_eq_descFactorial_div_factorial]
            exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n 2))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m * t ≤ n)
  have hnat_r : ((C2_6 c).card : ℝ) ≤ 4 * (n : ℝ) ^ 4 * (t : ℝ) ^ 2 := by
    have : ((C2_6 c).card : ℝ) ≤ ((n ^ 2 * (2 * n * t) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  have hmt2 : (m : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hmt 2
    linarith [show ((m : ℝ) * (t : ℝ)) ^ 2 = (m : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
  nlinarith [hnat_r, hmt2, show (0 : ℝ) ≤ (n : ℝ) ^ 4 by positivity,
             show (0 : ℝ) ≤ (n : ℝ) ^ 6 by positivity]

private lemma card_C3_9_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (hm : 1 ≤ m) :
    ((C3_9 c).card : ℝ) ≤ 27 * (n : ℝ) ^ 9 / (m : ℝ) ^ 3 := by
  let P (u v : Fin n) := ((Finset.univ \ ({u, v} : Finset (Fin n))).powersetCard 2).filter
    (fun T => hasMonoMatch2 c ({u, v} ∪ T))
  have hsub : C3_9 c ⊆ ((Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ
      (Finset.univ : Finset (Fin n))).biUnion (fun q =>
        ((P q.1 q.2.2) ×ˢ (P q.1 q.2.1) ×ˢ (P q.2.1 q.2.2)).image
          (fun ts => {q.1, q.2.1, q.2.2} ∪ ts.1 ∪ ts.2.1 ∪ ts.2.2)) := by
    intro S hS
    have hS9 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    rcases (Finset.mem_filter.mp hS).2 with
      ⟨e0, he0, e1, he1, e2, he2, _, _, _, ⟨v0, v1, v2, h01, h12, h20, hv0, hv1, hv2⟩, rfl⟩
    have hv0e0 := (Finset.mem_inter.mp hv0).1; have hv0e1 := (Finset.mem_inter.mp hv0).2
    have hv1e1 := (Finset.mem_inter.mp hv1).1; have hv1e2 := (Finset.mem_inter.mp hv1).2
    have hv2e2 := (Finset.mem_inter.mp hv2).1; have hv2e0 := (Finset.mem_inter.mp hv2).2
    have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he0).1).2
    have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he1).1).2
    have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he2).1).2
    let T0 := e0 \ {v0, v2}
    let T1 := e1 \ {v0, v1}
    let T2 := e2 \ {v1, v2}
    have hT0c : T0.card = 2 := by
      have hp : ({v0, v2} : Finset (Fin n)) ⊆ e0 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hp, hc0, Finset.card_pair h20.symm]
    have hT1c : T1.card = 2 := by
      have hp : ({v0, v1} : Finset (Fin n)) ⊆ e1 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hp, hc1, Finset.card_pair h01]
    have hT2c : T2.card = 2 := by
      have hp : ({v1, v2} : Finset (Fin n)) ⊆ e2 := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hp, hc2, Finset.card_pair h12]
    have he0_eq : ({v0, v2} : Finset (Fin n)) ∪ T0 = e0 := Finset.union_sdiff_of_subset (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    have he1_eq : ({v0, v1} : Finset (Fin n)) ∪ T1 = e1 := Finset.union_sdiff_of_subset (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    have he2_eq : ({v1, v2} : Finset (Fin n)) ∪ T2 = e2 := Finset.union_sdiff_of_subset (fun z hz => by
      simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption)
    refine Finset.mem_biUnion.mpr ⟨(v0, v1, v2), Finset.mem_product.mpr
      ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩,
      Finset.mem_image.mpr ⟨(T0, T1, T2), Finset.mem_product.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun z hz =>
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩, hT0c⟩,
            he0_eq.symm ▸ (Finset.mem_filter.mp he0).2⟩,
         Finset.mem_product.mpr
           ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun z hz =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩, hT1c⟩,
              he1_eq.symm ▸ (Finset.mem_filter.mp he1).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun z hz =>
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hz).2⟩, hT2c⟩,
              he2_eq.symm ▸ (Finset.mem_filter.mp he2).2⟩⟩⟩, ?_⟩⟩
    rw [← he0_eq, ← he1_eq, ← he2_eq]
    ext z; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hnat : (C3_9 c).card ≤ n ^ 3 * (2 * n * t) ^ 3 := by
    calc (C3_9 c).card
        ≤ ∑ q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
            (P q.1 q.2.2).card * ((P q.1 q.2.1).card * (P q.2.1 q.2.2).card) :=
            (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum (fun _ _ => Finset.card_image_le.trans
                (by rw [Finset.card_product, Finset.card_product]))))
      _ ≤ ∑ _q ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
            (2 * n * t) * ((2 * n * t) * (2 * n * t)) :=
            Finset.sum_le_sum (fun q _ => Nat.mul_le_mul (card_partnerPairs_le c q.1 q.2.2)
              (Nat.mul_le_mul (card_partnerPairs_le c q.1 q.2.1) (card_partnerPairs_le c q.2.1 q.2.2)))
      _ = n ^ 3 * (2 * n * t) ^ 3 := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_product,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hmt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m * t ≤ n)
  have hnat_r : ((C3_9 c).card : ℝ) ≤ 8 * (n : ℝ) ^ 6 * (t : ℝ) ^ 3 := by
    have : ((C3_9 c).card : ℝ) ≤ ((n ^ 3 * (2 * n * t) ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at this; linarith
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 3)]
  have hmt3 : (m : ℝ) ^ 3 * (t : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by positivity) hmt 3
    linarith [show ((m : ℝ) * (t : ℝ)) ^ 3 = (m : ℝ) ^ 3 * (t : ℝ) ^ 3 by ring]
  calc ((C3_9 c).card : ℝ) * (m : ℝ) ^ 3
      ≤ (8 * (n : ℝ) ^ 6 * (t : ℝ) ^ 3) * (m : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hnat_r (by positivity)
    _ = 8 * (n : ℝ) ^ 6 * ((m : ℝ) ^ 3 * (t : ℝ) ^ 3) := by ring
    _ ≤ 8 * (n : ℝ) ^ 6 * (n : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hmt3 (by positivity)
    _ ≤ 27 * (n : ℝ) ^ 9 := by nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 9]

/-! ### 3. Probabilistic Subsampling & Upper Bound for ALL `k ≥ 2`, ALL `t ≥ 1` -/

private lemma log_1e36_add_2_le_90 : Real.log ((10 ^ 36 + 2 : ℕ) : ℝ) ≤ 90 := by
  rw [Real.log_le_iff_le_exp (by positivity)]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsp : Real.exp (90 : ℝ) = (Real.exp 1) ^ 90 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsp]
  calc ((10 ^ 36 + 2 : ℕ) : ℝ) ≤ (2718 / 1000 : ℝ) ^ 90 := by norm_num
    _ ≤ (Real.exp 1) ^ 90 := pow_le_pow_left₀ (by norm_num) h1 90

private lemma hasRainbow_of_avoid_E3_E4 {n m t k : ℕ} (c : BalancedColoring n m t)
    (I : Finset (Fin n)) (hk : k ≤ I.card)
    (hE3 : ∀ e ∈ E3 c, ¬ e ⊆ I) (hE4 : ∀ e ∈ E4 c, ¬ e ⊆ I) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  let emb := I.orderEmbOfFin rfl
  refine ⟨⟨fun i : Fin k => emb ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
    fun i j hij => Fin.ext (by
      have := emb.injective hij
      exact Fin.mk.inj this)⟩, ?_⟩
  intro a b p q hab hpq hcol
  have hne_ab : emb ⟨a.val, by omega⟩ ≠ emb ⟨b.val, by omega⟩ := fun h =>
    hab (Fin.ext (Fin.mk.inj (emb.injective h)))
  have hne_pq : emb ⟨p.val, by omega⟩ ≠ emb ⟨q.val, by omega⟩ := fun h =>
    hpq (Fin.ext (Fin.mk.inj (emb.injective h)))
  set u := emb ⟨a.val, by omega⟩
  set v := emb ⟨b.val, by omega⟩
  set x := emb ⟨p.val, by omega⟩
  set y := emb ⟨q.val, by omega⟩
  have huI : u ∈ I := I.orderEmbOfFin_mem rfl _
  have hvI : v ∈ I := I.orderEmbOfFin_mem rfl _
  have hxI : x ∈ I := I.orderEmbOfFin_mem rfl _
  have hyI : y ∈ I := I.orderEmbOfFin_mem rfl _
  by_cases hux : u = x
  · by_cases hvy : v = y
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (Fin.mk.inj (emb.injective hux)),
        Fin.ext (Fin.mk.inj (emb.injective hvy))⟩)
    · exfalso
      apply hE3 {u, v, y}
      · refine Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne_ab, hux ▸ hne_pq, hvy]⟩,
           u, by simp, v, by simp, y, by simp, hne_ab, hux ▸ hne_pq, hvy,
           by have hc : c.color u v = c.color x y := hcol; rwa [← hux] at hc⟩
      · intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
  · by_cases huy : u = y
    · by_cases hvx : v = x
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (Fin.mk.inj (emb.injective huy)),
          Fin.ext (Fin.mk.inj (emb.injective hvx))⟩)
      · exfalso
        apply hE3 {u, v, x}
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne_ab, hux, hvx]⟩,
             u, by simp, v, by simp, x, by simp, hne_ab, hux, hvx,
             by have hc : c.color u v = c.color x y := hcol; rw [hc, huy, c.symm]⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
    · by_cases hvx : v = x
      · exfalso
        apply hE3 {v, u, y}
        · refine Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne_ab.symm, hvx ▸ hne_pq, huy]⟩,
             v, by simp, u, by simp, y, by simp, hne_ab.symm, hvx ▸ hne_pq, huy,
             by have hc : c.color u v = c.color x y := hcol; rw [c.symm v u, hc, ← hvx]⟩
        · intro z hz; simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl <;> assumption
      · by_cases hvy : v = y
        · exfalso
          apply hE3 {v, u, x}
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne_ab.symm, hvy ▸ hne_pq.symm, hux]⟩,
               v, by simp, u, by simp, x, by simp, hne_ab.symm, hvy ▸ hne_pq.symm, hux,
               by have hc : c.color u v = c.color x y := hcol; rw [c.symm v u, hc, hvy, c.symm]⟩
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption
        · exfalso
          apply hE4 {u, v, x, y}
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [hne_ab, hux, huy, hvx, hvy, hne_pq]⟩,
               u, by simp, v, by simp, x, by simp, y, by simp,
               hne_ab, hne_pq, hux, huy, hvx, hvy, hcol⟩
          · intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption

private lemma log_d_ge_aux {k m d : ℕ} {q : ℝ}
    (hk0 : 10 ^ 36 ≤ k) (hq : 0 < q) (hq27 : q ^ 27 = (m : ℝ))
    (hm_ge_k52 : (50000 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (m : ℝ))
    (hd_ge_r : (2 / 27 : ℝ) * q ^ 3 ≤ (d : ℝ)) :
    (1 / 5 : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log (d : ℝ) := by
  have hk_r : (10 ^ 36 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
  have h5 : ((k + 2 : ℕ) : ℝ) ≤ (d : ℝ) ^ 5 := by
    have hm_k52 : (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (m : ℝ) := by
      have : (0 : ℝ) ≤ (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) := by positivity
      linarith [hm_ge_k52]
    have hq15 : ((2 / 27 : ℝ) * q ^ 3) ^ 5 ≤ (d : ℝ) ^ 5 :=
      pow_le_pow_left₀ (by positivity) hd_ge_r 5
    have hq54 : (k : ℝ) ^ 5 ≤ q ^ 54 := by
      have hsq := pow_le_pow_left₀ (by positivity) hm_k52 2
      rw [mul_pow, Real.sq_sqrt (by positivity), ← hq27] at hsq
      have heq1 : ((k : ℝ) ^ 2) ^ 2 * (k : ℝ) = (k : ℝ) ^ 5 := by ring
      have heq2 : (q ^ 27) ^ 2 = q ^ 54 := by rw [← pow_mul]
      linarith
    have h2_27_90 : (2 : ℝ) ^ 18 ≤ (2 / 27 : ℝ) ^ 90 * (10 ^ 36 : ℝ) ^ 7 := by
      have h27 : (27 : ℝ) ^ 90 ≤ (10 ^ 130 : ℝ) := by
        have h1 : (27 : ℝ) ^ 9 ≤ 10 ^ 13 := by norm_num
        calc (27 : ℝ) ^ 90 = ((27 : ℝ) ^ 9) ^ 10 := by rw [← pow_mul]
          _ ≤ (10 ^ 13 : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) h1 10
          _ = 10 ^ 130 := by rw [← pow_mul]
      rw [div_pow, show ((2 : ℝ) ^ 90 / (27 : ℝ) ^ 90) * ((10 ^ 36 : ℝ) ^ 7) =
          ((2 : ℝ) ^ 90 * (10 : ℝ) ^ 252) / (27 : ℝ) ^ 90 by rw [← pow_mul]; ring,
          le_div_iff₀ (by positivity)]
      calc (2 : ℝ) ^ 18 * (27 : ℝ) ^ 90 ≤ (2 : ℝ) ^ 18 * (10 : ℝ) ^ 130 :=
            mul_le_mul_of_nonneg_left h27 (by positivity)
        _ ≤ (2 : ℝ) ^ 90 * (10 : ℝ) ^ 252 :=
            mul_le_mul (pow_le_pow_right₀ (by norm_num) (by decide : 18 ≤ 90))
              (pow_le_pow_right₀ (by norm_num) (by decide : 130 ≤ 252))
              (by positivity) (by positivity)
    have h18 : ((k + 2 : ℕ) : ℝ) ^ 18 ≤ ((2 / 27 : ℝ) ^ 5 * q ^ 15) ^ 18 := by
      have h27 : ((2 / 27 : ℝ) ^ 5 * q ^ 15) ^ 18 = (2 / 27 : ℝ) ^ 90 * (q ^ 54) ^ 5 := by
        rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      rw [h27]
      have hpow5 := pow_le_pow_left₀ (by positivity) hq54 5
      have hk2 : ((k + 2 : ℕ) : ℝ) ^ 18 ≤ (2 / 27 : ℝ) ^ 90 * (k : ℝ) ^ 25 := by
        have hk_le : ((k + 2 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by push_cast; linarith
        have hp1 : ((k + 2 : ℕ) : ℝ) ^ 18 ≤ (2 : ℝ) ^ 18 * (k : ℝ) ^ 18 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hk_le 18
        have hk7 : (2 : ℝ) ^ 18 ≤ (2 / 27 : ℝ) ^ 90 * (k : ℝ) ^ 7 :=
          h2_27_90.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk_r 7) (by positivity))
        calc ((k + 2 : ℕ) : ℝ) ^ 18 ≤ (2 : ℝ) ^ 18 * (k : ℝ) ^ 18 := hp1
          _ ≤ ((2 / 27 : ℝ) ^ 90 * (k : ℝ) ^ 7) * (k : ℝ) ^ 18 :=
              mul_le_mul_of_nonneg_right hk7 (by positivity)
          _ = (2 / 27 : ℝ) ^ 90 * (k : ℝ) ^ 25 := by ring
      have hpow5' : (k : ℝ) ^ 25 ≤ (q ^ 54) ^ 5 := by
        have h25 : ((k : ℝ) ^ 5) ^ 5 = (k : ℝ) ^ 25 := by rw [← pow_mul]
        exact h25 ▸ hpow5
      exact hk2.trans (mul_le_mul_of_nonneg_left hpow5' (by positivity))
    have hbase : ((k + 2 : ℕ) : ℝ) ≤ (2 / 27 : ℝ) ^ 5 * q ^ 15 := by
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by positivity) (by decide : 18 ≠ 0)
      linarith
    have hmul_p : (2 / 27 : ℝ) ^ 5 * q ^ 15 = ((2 / 27 : ℝ) * q ^ 3) ^ 5 := by
      rw [mul_pow, ← pow_mul]
    exact hbase.trans (hmul_p ▸ hq15)
  have hl := Real.log_le_log (by positivity) h5
  rw [Real.log_pow] at hl
  push_cast at hl ⊢
  linarith only [hl]

private lemma hk_le_alpha_aux (w_r a_r d_r m_r k_r N_r L_r : ℝ)
    (hw : 0 ≤ w_r) (ha : 0 ≤ a_r) (hm_p : 0 < m_r) (hk_nn : 0 ≤ k_r)
    (hNp : 0 < N_r) (hL : 0 ≤ L_r)
    (hw_lb : (7 / 10 : ℝ) * N_r ≤ w_r)
    (hld : (1 / 5 : ℝ) * L_r ≤ Real.log d_r)
    (hdu : d_r ≤ (21 / 10 : ℝ) * (N_r ^ 3 / m_r))
    (hkm : 200000 * k_r ^ 3 ≤ m_r * L_r)
    (hvw_r : (1 / 5832 : ℝ) * w_r ^ 3 * Real.log d_r ≤ a_r ^ 3 * d_r) :
    k_r ≤ a_r := by
  have h1 : (1 / 5832 : ℝ) * ((7 / 10 : ℝ) * N_r) ^ 3 * ((1 / 5 : ℝ) * L_r) ≤
      (1 / 5832 : ℝ) * w_r ^ 3 * Real.log d_r :=
    mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by norm_num) hNp.le) hw_lb 3) (by norm_num))
      hld (mul_nonneg (by norm_num) hL) (mul_nonneg (by norm_num) (pow_nonneg hw 3))
  have h2 := h1.trans hvw_r
  have h3 := mul_le_mul_of_nonneg_left hdu (pow_nonneg ha 3)
  have h4 := h2.trans h3
  have hN3_p : 0 < N_r ^ 3 := pow_pos hNp 3
  have h5 : (1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ) * (m_r * L_r) ≤ a_r ^ 3 := by
    have hm4 := mul_le_mul_of_nonneg_right h4 (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 10 / 21) hm_p.le) hN3_p.le)
    have hL_eq : (1 / 5832 : ℝ) * ((7 / 10 : ℝ) * N_r) ^ 3 * ((1 / 5 : ℝ) * L_r) *
        ((10 / 21 : ℝ) * m_r / N_r ^ 3) =
        (1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ) * (m_r * L_r) := by
      field_simp [hN3_p.ne']
    have hR_eq : a_r ^ 3 * ((21 / 10 : ℝ) * (N_r ^ 3 / m_r)) * ((10 / 21 : ℝ) * m_r / N_r ^ 3) = a_r ^ 3 := by
      field_simp [hN3_p.ne', hm_p.ne']
    rw [hL_eq, hR_eq] at hm4
    exact hm4
  have hcoeff_ge : (1 : ℝ) ≤ (1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ) * 200000 := by
    norm_num
  have hcube : k_r ^ 3 ≤ a_r ^ 3 :=
    calc k_r ^ 3 = 1 * k_r ^ 3 := by ring
      _ ≤ ((1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ) * 200000) * k_r ^ 3 :=
          mul_le_mul_of_nonneg_right hcoeff_ge (pow_nonneg hk_nn 3)
      _ = ((1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ)) * (200000 * k_r ^ 3) := by ring
      _ ≤ ((1 / 5832 : ℝ) * (7 / 10 : ℝ) ^ 3 * (10 / 21 : ℝ) * (1 / 5 : ℝ)) * (m_r * L_r) :=
          mul_le_mul_of_nonneg_left hkm (by norm_num)
      _ ≤ a_r ^ 3 := h5
  exact le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) ha hcube

/-- **Zero-Exception Clique Upper Bound Breaking `O(k³)` (ALL `k ≥ 2`, ALL `t ≥ 1`, ZERO `t₀`):**
Every balanced `m`-coloring of `K_{mt+1}` with `200,000 * k³ ≤ m * ln(k + 2)` contains a rainbow `K_k`. -/
theorem hasRainbow_clique_cube_div_log {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hm : (200000 : ℝ) * (k : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  by_cases hk0 : k < 10 ^ 36
  · have hln : Real.log ((k + 2 : ℕ) : ℝ) ≤ 90 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : k + 2 ≤ 10 ^ 36 + 2))).trans
        log_1e36_add_2_le_90
    have h34 : 3 * k ^ 3 ≤ 4 * m := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hr : (3 : ℝ) * (k : ℝ) ^ 3 ≤ (4 : ℝ) * (m : ℝ) := by nlinarith
      exact_mod_cast hr
    exact CliqueThreeQuarters.hasRainbow_clique_3_4_k3 c hn ht hk h34
  · push Not at hk0
    have hk_r : (10 ^ 36 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    have hln_le_sqrt : Real.log ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt ((k + 2 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < Real.sqrt ((k + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_sqrt (by positivity)] at h
      linarith
    have hm_ge_k52 : (50000 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) ≤ (m : ℝ) := by
      have hsq : Real.sqrt ((k + 2 : ℕ) : ℝ) ≤ 2 * Real.sqrt (k : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
        apply Real.sqrt_le_sqrt; push_cast; linarith
      have hln_pos : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
      have hmul : (200000 : ℝ) * (k : ℝ) ^ 3 ≤ (m : ℝ) * (4 * Real.sqrt (k : ℝ)) := by
        nlinarith [hm, hln_le_sqrt, hsq, Nat.cast_nonneg (α := ℝ) m]
      have hsqrt_sq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      have hsqrt_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (by positivity)
      nlinarith [hmul, hsqrt_sq, hsqrt_pos, sq_nonneg (k : ℝ)]
    have hm_ge_3000 : ((3000 : ℝ) ^ 27) ≤ (m : ℝ) := by
      have hs : (10 ^ 18 : ℝ) ≤ Real.sqrt (k : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        nlinarith [hk_r]
      calc (3000 : ℝ) ^ 27 ≤ (50000 : ℝ) * (10 ^ 36 : ℝ) ^ 2 * 10 ^ 18 := by norm_num
        _ ≤ (50000 : ℝ) * (k : ℝ) ^ 2 * Real.sqrt (k : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hk_r 2) (by norm_num))
              hs (by norm_num) (by positivity)
        _ ≤ (m : ℝ) := hm_ge_k52
    have hm_pos : 1 ≤ m := by
      have : (1 : ℝ) ≤ (m : ℝ) := by linarith [hm_ge_3000, show (1 : ℝ) ≤ (3000 : ℝ) ^ 27 by norm_num]
      exact_mod_cast this
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    rcases exists_nth_root hm_pos_r (by decide : 1 ≤ 27) with ⟨q, hq, hq27⟩
    have hq_ge : (3000 : ℝ) ≤ q := by
      by_contra hlt; push Not at hlt
      have := pow_lt_pow_left₀ hlt hq.le (by decide : 27 ≠ 0)
      linarith
    let N : ℝ := (1 / 3 : ℝ) * q ^ 10
    have hN_pos : 0 < N := by positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_lt_n : (m : ℝ) < (n : ℝ) := by exact_mod_cast (by nlinarith : m < n)
    have hN_lt_m : N < (m : ℝ) := by
      dsimp [N]; rw [← hq27]
      have hq17 : (1 : ℝ) < q ^ 17 := by
        have : (1 : ℝ) < q := by linarith
        exact one_lt_pow₀ this (by decide : 17 ≠ 0)
      nlinarith [pow_pos hq 10]
    let p : ℝ := N / (n : ℝ)
    have hp0 : 0 ≤ p := by positivity
    have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hn_pos]; linarith
    let d : ℕ := Nat.ceil ((2 / 27 : ℝ) * q ^ 3)
    have hd_ge_r : (2 / 27 : ℝ) * q ^ 3 ≤ (d : ℝ) := Nat.le_ceil _
    have hd_lt_r : (d : ℝ) < (2 / 27 : ℝ) * q ^ 3 + 1 := Nat.ceil_lt_add_one (by positivity)
    have hd_ge_1e9 : 10 ^ 9 ≤ d := by
      have hq3 : (3000 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq_ge 3
      have : (10 ^ 9 : ℝ) ≤ (2 / 27 : ℝ) * q ^ 3 := by
        calc (10 ^ 9 : ℝ) ≤ (2 / 27 : ℝ) * 3000 ^ 3 := by norm_num
          _ ≤ (2 / 27 : ℝ) * q ^ 3 := mul_le_mul_of_nonneg_left hq3 (by norm_num)
      exact_mod_cast (this.trans hd_ge_r)
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    -- Expected surviving count after deleting E3, C2_5, C2_6, C3_9, and high-deg vertices
    have hE3_e : ∑ e ∈ E3 c, p ^ e.card ≤ (1 / 18 : ℝ) * q ^ 3 := by
      have hconst : ∑ e ∈ E3 c, p ^ e.card = ((E3 c).card : ℝ) * p ^ 3 := by
        rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have hcard := card_E3_le c hn hm_pos
      have heq : (n : ℝ) ^ 3 / (2 * (m : ℝ)) * p ^ 3 = N ^ 3 / (2 * (m : ℝ)) := by
        dsimp [p]; field_simp [hn_pos.ne', hm_pos_r.ne']
      calc ((E3 c).card : ℝ) * p ^ 3 ≤ (n : ℝ) ^ 3 / (2 * (m : ℝ)) * p ^ 3 :=
              mul_le_mul_of_nonneg_right hcard (pow_nonneg hp0 3)
        _ = N ^ 3 / (2 * (m : ℝ)) := heq
        _ = (1 / 54 : ℝ) * q ^ 3 := by dsimp [N]; rw [← hq27]; field_simp [hq.ne']; ring
        _ ≤ (1 / 18 : ℝ) * q ^ 3 := by nlinarith [pow_pos hq 3]
    have hC25_e : ∑ e ∈ C2_5 c, p ^ e.card ≤ (1 / 27 : ℝ) / q ^ 4 := by
      have hconst : ∑ e ∈ C2_5 c, p ^ e.card = ((C2_5 c).card : ℝ) * p ^ 5 := by
        rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have heq : 9 * (n : ℝ) ^ 5 / (m : ℝ) ^ 2 * p ^ 5 = 9 * N ^ 5 / (m : ℝ) ^ 2 := by
        dsimp [p]; field_simp [hn_pos.ne', hm_pos_r.ne']
      calc ((C2_5 c).card : ℝ) * p ^ 5 ≤ 9 * (n : ℝ) ^ 5 / (m : ℝ) ^ 2 * p ^ 5 :=
              mul_le_mul_of_nonneg_right (card_C2_5_le c hn hm_pos) (pow_nonneg hp0 5)
        _ = 9 * N ^ 5 / (m : ℝ) ^ 2 := heq
        _ = (1 / 27 : ℝ) / q ^ 4 := by dsimp [N]; rw [← hq27]; field_simp [hq.ne']; ring
    have hC26_e : ∑ e ∈ C2_6 c, p ^ e.card ≤ (1 / 81 : ℝ) * q ^ 6 := by
      have hconst : ∑ e ∈ C2_6 c, p ^ e.card = ((C2_6 c).card : ℝ) * p ^ 6 := by
        rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have heq : 9 * (n : ℝ) ^ 6 / (m : ℝ) ^ 2 * p ^ 6 = 9 * N ^ 6 / (m : ℝ) ^ 2 := by
        dsimp [p]; field_simp [hn_pos.ne', hm_pos_r.ne']
      calc ((C2_6 c).card : ℝ) * p ^ 6 ≤ 9 * (n : ℝ) ^ 6 / (m : ℝ) ^ 2 * p ^ 6 :=
              mul_le_mul_of_nonneg_right (card_C2_6_le c hn hm_pos) (pow_nonneg hp0 6)
        _ = 9 * N ^ 6 / (m : ℝ) ^ 2 := heq
        _ = (1 / 81 : ℝ) * q ^ 6 := by dsimp [N]; rw [← hq27]; field_simp [hq.ne']; ring
    have hC39_e : ∑ e ∈ C3_9 c, p ^ e.card ≤ (1 / 729 : ℝ) * q ^ 9 := by
      have hconst : ∑ e ∈ C3_9 c, p ^ e.card = ((C3_9 c).card : ℝ) * p ^ 9 := by
        rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have heq : 27 * (n : ℝ) ^ 9 / (m : ℝ) ^ 3 * p ^ 9 = 27 * N ^ 9 / (m : ℝ) ^ 3 := by
        dsimp [p]; field_simp [hn_pos.ne', hm_pos_r.ne']
      calc ((C3_9 c).card : ℝ) * p ^ 9 ≤ 27 * (n : ℝ) ^ 9 / (m : ℝ) ^ 3 * p ^ 9 :=
              mul_le_mul_of_nonneg_right (card_C3_9_le c hn hm_pos) (pow_nonneg hp0 9)
        _ = 27 * N ^ 9 / (m : ℝ) ^ 3 := heq
        _ = (1 / 729 : ℝ) * q ^ 9 := by dsimp [N]; rw [← hq27]; field_simp [hq.ne']; ring
    have hE4_e : (4 / (d : ℝ)) * ∑ e ∈ E4 c, p ^ e.card ≤ (1 / 4 : ℝ) * N := by
      have hconst : ∑ e ∈ E4 c, p ^ e.card = ((E4 c).card : ℝ) * p ^ 4 := by
        rw [Finset.sum_congr rfl (fun e he => by rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2]),
            Finset.sum_const, nsmul_eq_mul]
      rw [hconst]
      have heq : (n : ℝ) ^ 4 / (8 * (m : ℝ)) * p ^ 4 = N ^ 4 / (8 * (m : ℝ)) := by
        dsimp [p]; field_simp [hn_pos.ne', hm_pos_r.ne']
      have hE4_ub : ∑ e ∈ E4 c, p ^ e.card ≤ (1 / 8 : ℝ) * (N ^ 4 / (m : ℝ)) := by
        rw [hconst]
        calc ((E4 c).card : ℝ) * p ^ 4 ≤ (n : ℝ) ^ 4 / (8 * (m : ℝ)) * p ^ 4 :=
                mul_le_mul_of_nonneg_right (card_E4_le c hn hm_pos) (pow_nonneg hp0 4)
          _ = N ^ 4 / (8 * (m : ℝ)) := heq
          _ = (1 / 8 : ℝ) * (N ^ 4 / (m : ℝ)) := by ring
      have hd_lb : 2 * N ^ 3 / (m : ℝ) ≤ (d : ℝ) := by
        have : 2 * N ^ 3 / (m : ℝ) = (2 / 27 : ℝ) * q ^ 3 := by
          dsimp [N]; rw [← hq27]; field_simp [hq.ne']; ring
        rw [this]; exact hd_ge_r
      have hbound : (4 / (d : ℝ)) * ((1 / 8 : ℝ) * (N ^ 4 / (m : ℝ))) ≤ (1 / 4 : ℝ) * N := by
        rw [show (4 / (d : ℝ)) * ((1 / 8 : ℝ) * (N ^ 4 / (m : ℝ))) =
            N * (N ^ 3 / (2 * (m : ℝ) * (d : ℝ))) by ring]
        have hfrac : N ^ 3 / (2 * (m : ℝ) * (d : ℝ)) ≤ 1 / 4 := by
          rw [div_le_iff₀ (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hd_lb (show (0 : ℝ) ≤ (m : ℝ) by positivity)
          have heq2 : (m : ℝ) * (2 * N ^ 3 / (m : ℝ)) = 2 * N ^ 3 := by field_simp [hm_pos_r.ne']
          linarith
        linarith [mul_le_mul_of_nonneg_left hfrac hN_pos.le]
      exact (mul_le_mul_of_nonneg_left (hconst ▸ hE4_ub) (by positivity)).trans hbound
    let score (W : Finset (Fin n)) : ℝ :=
      (W.card : ℝ) - ((E3 c).filter (· ⊆ W)).card - ((C2_5 c).filter (· ⊆ W)).card -
      ((C2_6 c).filter (· ⊆ W)).card - ((C3_9 c).filter (· ⊆ W)).card -
      (4 / (d : ℝ)) * ((E4 c).filter (· ⊆ W)).card
    have hexp_ge : (7 / 10 : ℝ) * N ≤
        ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset, probW n p W * score W := by
      have hsplit : ∑ W ∈ (Finset.univ : Finset (Fin n)).powerset, probW n p W * score W =
          p * (n : ℝ) - (∑ e ∈ E3 c, p ^ e.card) - (∑ e ∈ C2_5 c, p ^ e.card) -
          (∑ e ∈ C2_6 c, p ^ e.card) - (∑ e ∈ C3_9 c, p ^ e.card) -
          (4 / (d : ℝ)) * (∑ e ∈ E4 c, p ^ e.card) := by
        dsimp [score]
        have heq : ∀ W : Finset (Fin n), probW n p W *
            ((W.card : ℝ) - ((E3 c).filter (· ⊆ W)).card - ((C2_5 c).filter (· ⊆ W)).card -
             ((C2_6 c).filter (· ⊆ W)).card - ((C3_9 c).filter (· ⊆ W)).card -
             (4 / (d : ℝ)) * ((E4 c).filter (· ⊆ W)).card) =
            probW n p W * (W.card : ℝ) - probW n p W * ((E3 c).filter (· ⊆ W)).card -
            probW n p W * ((C2_5 c).filter (· ⊆ W)).card -
            probW n p W * ((C2_6 c).filter (· ⊆ W)).card -
            probW n p W * ((C3_9 c).filter (· ⊆ W)).card -
            (4 / (d : ℝ)) * (probW n p W * ((E4 c).filter (· ⊆ W)).card) := fun W => by ring
        simp_rw [heq, Finset.sum_sub_distrib, ← Finset.mul_sum,
                 sum_probW_card, sum_probW_count_sub]
      rw [hsplit]
      have hpn : p * (n : ℝ) = N := by dsimp [p]; field_simp [hn_pos.ne']
      rw [hpn]
      have hsmall : (1 / 18 : ℝ) * q ^ 3 + (1 / 27 : ℝ) / q ^ 4 + (1 / 81 : ℝ) * q ^ 6 +
          (1 / 729 : ℝ) * q ^ 9 ≤ (1 / 20 : ℝ) * N := by
        have hq3 : q ^ 3 ≤ q ^ 10 / 3000 := by
          have h7 : (3000 : ℝ) ≤ q ^ 7 :=
            (show (3000 : ℝ) ≤ 3000 ^ 7 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq_ge 7)
          have h1 := mul_le_mul_of_nonneg_left h7 (pow_pos hq 3).le
          linarith [show q ^ 3 * q ^ 7 = q ^ 10 by ring]
        have hq6 : q ^ 6 ≤ q ^ 10 / 3000 := by
          have h4 : (3000 : ℝ) ≤ q ^ 4 :=
            (show (3000 : ℝ) ≤ 3000 ^ 4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq_ge 4)
          have h1 := mul_le_mul_of_nonneg_left h4 (pow_pos hq 6).le
          linarith [show q ^ 6 * q ^ 4 = q ^ 10 by ring]
        have hq9 : q ^ 9 ≤ q ^ 10 / 3000 := by
          have h1 := mul_le_mul_of_nonneg_left hq_ge (pow_pos hq 9).le
          linarith [show q ^ 9 * q = q ^ 10 by ring]
        have hqi : (1 / 27 : ℝ) / q ^ 4 ≤ q ^ 10 / 3000 := by
          rw [div_le_div_iff₀ (pow_pos hq 4) (by norm_num)]
          have h14 : (3000 : ℝ) ≤ q ^ 14 :=
            (show (3000 : ℝ) ≤ 3000 ^ 14 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hq_ge 14)
          calc (1 / 27 : ℝ) * 3000 ≤ q ^ 14 := by linarith
            _ = q ^ 10 * q ^ 4 := by ring
        have hsum_q : (1 / 18 + 1 + 1 / 81 + 1 / 729 : ℝ) / 3000 ≤ (1 / 20 : ℝ) * (1 / 3) := by norm_num
        have hq10_nn : 0 ≤ q ^ 10 := by positivity
        dsimp [N]
        calc (1 / 18 : ℝ) * q ^ 3 + (1 / 27 : ℝ) / q ^ 4 + (1 / 81 : ℝ) * q ^ 6 +
              (1 / 729 : ℝ) * q ^ 9
            ≤ (1 / 18 : ℝ) * (q ^ 10 / 3000) + q ^ 10 / 3000 +
              (1 / 81 : ℝ) * (q ^ 10 / 3000) + (1 / 729 : ℝ) * (q ^ 10 / 3000) := by linarith
          _ = ((1 / 18 + 1 + 1 / 81 + 1 / 729 : ℝ) / 3000) * q ^ 10 := by ring
          _ ≤ ((1 / 20 : ℝ) * (1 / 3)) * q ^ 10 := mul_le_mul_of_nonneg_right hsum_q hq10_nn
          _ = (1 / 20 : ℝ) * ((1 / 3 : ℝ) * q ^ 10) := by ring
      linarith [hE3_e, hC25_e, hC26_e, hC39_e, hE4_e, hsmall]
    rcases exists_of_probW_ge hp0 hp1 score ((7 / 10 : ℝ) * N) hexp_ge with ⟨W, _, hWscore⟩
    -- Prune 1 vertex from each bad set in W and all high-degree vertices (> d in E4(W))
    let pickMin (F : Finset (Finset (Fin n))) : Finset (Fin n) :=
      (F.filter (· ⊆ W)).image (fun S => if h : S.Nonempty then S.min' h else ⟨0, by omega⟩)
    let E4W := (E4 c).filter (· ⊆ W)
    let Bhi := W.filter (fun v => d < (E4W.filter (fun e => v ∈ e)).card)
    let kill := pickMin (E3 c) ∪ pickMin (C2_5 c) ∪ pickMin (C2_6 c) ∪ pickMin (C3_9 c) ∪ Bhi
    let W' := W \ kill
    have hkill_hit : ∀ (F : Finset (Finset (Fin n))) (k_sz : ℕ),
        (∀ S ∈ F, S.card = k_sz) → 1 ≤ k_sz →
        ∀ S ∈ F, S ⊆ W → ∃ x ∈ S, x ∈ pickMin F := by
      intro F k_sz hcard hk1 S hSF hSW
      have hne : S.Nonempty := Finset.card_pos.mp (by rw [hcard S hSF]; omega)
      refine ⟨S.min' hne, Finset.min'_mem S hne,
        Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨hSF, hSW⟩, by simp [hne]⟩⟩
    have hBhi_le : (Bhi.card : ℝ) ≤ (4 / (d : ℝ)) * (E4W.card : ℝ) := by
      have hnat : d * Bhi.card ≤ 4 * E4W.card := by
        calc d * Bhi.card = ∑ _v ∈ Bhi, d := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ Bhi, (E4W.filter (fun e => v ∈ e)).card :=
              Finset.sum_le_sum (fun v hv => (Finset.mem_filter.mp hv).2.le)
          _ ≤ ∑ v ∈ W, (E4W.filter (fun e => v ∈ e)).card :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
          _ = ∑ v ∈ W, ∑ e ∈ E4W, if v ∈ e then 1 else 0 := by
              congr 1; ext v; exact Finset.card_filter _ _
          _ = ∑ e ∈ E4W, ∑ v ∈ W, if v ∈ e then 1 else 0 := Finset.sum_comm
          _ = ∑ e ∈ E4W, e.card := by
              refine Finset.sum_congr rfl (fun e he => ?_)
              rw [← Finset.card_filter]
              exact congrArg Finset.card (by
                ext v; simp only [mem_filter]
                exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp he).2 h, h⟩⟩)
          _ = 4 * E4W.card := by
              have : ∑ e ∈ E4W, e.card = ∑ _e ∈ E4W, 4 :=
                Finset.sum_congr rfl (fun e he => (Finset.mem_powersetCard.mp
                  (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2)
              rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      have hnat_r : (d : ℝ) * (Bhi.card : ℝ) ≤ 4 * (E4W.card : ℝ) := by exact_mod_cast hnat
      rw [div_mul_eq_mul_div, le_div_iff₀ hd_pos_r]; linarith
    have hkill_card : (kill.card : ℝ) ≤ ((E3 c).filter (· ⊆ W)).card + ((C2_5 c).filter (· ⊆ W)).card +
        ((C2_6 c).filter (· ⊆ W)).card + ((C3_9 c).filter (· ⊆ W)).card + (4 / (d : ℝ)) * (E4W.card : ℝ) := by
      have h1 : (kill.card : ℝ) ≤ (pickMin (E3 c)).card + (pickMin (C2_5 c)).card +
          (pickMin (C2_6 c)).card + (pickMin (C3_9 c)).card + (Bhi.card : ℝ) := by
        have hnat : kill.card ≤ (pickMin (E3 c)).card + (pickMin (C2_5 c)).card +
            (pickMin (C2_6 c)).card + (pickMin (C3_9 c)).card + Bhi.card :=
          calc kill.card
              ≤ (pickMin (E3 c) ∪ pickMin (C2_5 c) ∪ pickMin (C2_6 c) ∪ pickMin (C3_9 c)).card + Bhi.card :=
                  Finset.card_union_le _ _
            _ ≤ ((pickMin (E3 c) ∪ pickMin (C2_5 c) ∪ pickMin (C2_6 c)).card + (pickMin (C3_9 c)).card) + Bhi.card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
            _ ≤ (((pickMin (E3 c) ∪ pickMin (C2_5 c)).card + (pickMin (C2_6 c)).card) + (pickMin (C3_9 c)).card) + Bhi.card :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
            _ ≤ ((((pickMin (E3 c)).card + (pickMin (C2_5 c)).card) + (pickMin (C2_6 c)).card) + (pickMin (C3_9 c)).card) + Bhi.card :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
        exact_mod_cast hnat
      have hm1 : ((pickMin (E3 c)).card : ℝ) ≤ ((E3 c).filter (· ⊆ W)).card := by exact_mod_cast Finset.card_image_le
      have hm2 : ((pickMin (C2_5 c)).card : ℝ) ≤ ((C2_5 c).filter (· ⊆ W)).card := by exact_mod_cast Finset.card_image_le
      have hm3 : ((pickMin (C2_6 c)).card : ℝ) ≤ ((C2_6 c).filter (· ⊆ W)).card := by exact_mod_cast Finset.card_image_le
      have hm4 : ((pickMin (C3_9 c)).card : ℝ) ≤ ((C3_9 c).filter (· ⊆ W)).card := by exact_mod_cast Finset.card_image_le
      linarith [h1, hm1, hm2, hm3, hm4, hBhi_le]
    have hW'_lb : (7 / 10 : ℝ) * N ≤ (W'.card : ℝ) := by
      have hsub_c : W.card ≤ W'.card + kill.card := by
        have h1 : W.card - kill.card ≤ W'.card := Finset.le_card_sdiff kill W
        omega
      have hsub_r : (W.card : ℝ) ≤ (W'.card : ℝ) + (kill.card : ℝ) := by exact_mod_cast hsub_c
      dsimp [score] at hWscore; linarith
    have hW'_pos : 1 ≤ W'.card := by
      have : (1 : ℝ) ≤ (7 / 10 : ℝ) * N := by
        dsimp [N]
        have : (3000 : ℝ) ^ 10 ≤ q ^ 10 := pow_le_pow_left₀ (by norm_num) hq_ge 10
        linarith
      exact_mod_cast (this.trans hW'_lb)
    -- Build the locally sparse 4-uniform hypergraph H' on Fin W'.card
    let emb := W'.orderEmbOfFin rfl
    let E4W' := (E4 c).filter (· ⊆ W')
    let H' : Uniform4Hypergraph W'.card := {
      edges := E4W'.image (fun e => Finset.univ.filter (fun i : Fin W'.card => emb i ∈ e))
      card_eq := fun e' he' => by
        rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
        have heW' : e ⊆ W' := (Finset.mem_filter.mp he).2
        have he4 : e.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).2
        have hbij : (Finset.univ.filter (fun i : Fin W'.card => emb i ∈ e)).card = e.card := by
          refine Finset.card_bij (fun i _ => emb i)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun _ _ _ _ h => emb.injective h)
            (fun x hx => by
              have hxW' : x ∈ W' := heW' hx
              have hrange : x ∈ Set.range emb := by
                rw [Finset.range_orderEmbOfFin]; exact hxW'
              rcases hrange with ⟨i, rfl⟩
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
        exact hbij.trans he4
    }
    -- Pullback helper: e' ∈ H'.edges implies e'.image emb ∈ E4W'
    have hpull : ∀ e' ∈ H'.edges, e'.image emb ∈ E4W' := by
      intro e' he'
      rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
      have heW' : e ⊆ W' := (Finset.mem_filter.mp he).2
      have heq : (Finset.univ.filter (fun i : Fin W'.card => emb i ∈ e)).image emb = e := by
        ext x; simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hx
          have hrange : x ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact heW' hx
          rcases hrange with ⟨i, rfl⟩; exact ⟨i, hx, rfl⟩
      rwa [heq]
    have hlin' : IsLinear H' := by
      intro e1' h1 e2' h2 hne
      by_contra hgt; push Not at hgt
      set e1 := e1'.image emb; set e2 := e2'.image emb
      have he1 : e1 ∈ E4W' := hpull e1' h1
      have he2 : e2 ∈ E4W' := hpull e2' h2
      have hne_e : e1 ≠ e2 := fun heq => hne (by
        ext i; constructor
        · intro hi
          have hmem : emb i ∈ e2 := heq ▸ Finset.mem_image_of_mem emb hi
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
          exact emb.injective hji ▸ hj
        · intro hi
          have hmem : emb i ∈ e1 := heq.symm ▸ Finset.mem_image_of_mem emb hi
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
          exact emb.injective hji ▸ hj)
      have hc1 : e1.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).1).2
      have hc2 : e2.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1).2
      have hi_ge : 2 ≤ (e1 ∩ e2).card := by
        have hsub : (e1' ∩ e2').image emb ⊆ e1 ∩ e2 := fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem emb (Finset.mem_inter.mp hi).1,
                                      Finset.mem_image_of_mem emb (Finset.mem_inter.mp hi).2⟩
        have hci : ((e1' ∩ e2').image emb).card = (e1' ∩ e2').card :=
          Finset.card_image_of_injective _ emb.injective
        exact (by omega : 2 ≤ (e1' ∩ e2').card).trans (hci ▸ Finset.card_le_card hsub)
      have hi_le : (e1 ∩ e2).card ≤ 3 := by
        by_contra h4; push Not at h4
        have he1i : e1 ∩ e2 = e1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
        have he2i : e1 ∩ e2 = e2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
        exact hne_e (he1i.symm.trans he2i)
      have hu_sub : e1 ∪ e2 ⊆ W' := Finset.union_subset (Finset.mem_filter.mp he1).2 (Finset.mem_filter.mp he2).2
      have hu_W : e1 ∪ e2 ⊆ W := hu_sub.trans Finset.sdiff_subset
      have hu_card := Finset.card_union_add_card_inter e1 e2
      have h56 : (e1 ∪ e2).card = 5 ∨ (e1 ∪ e2).card = 6 := by omega
      rcases h56 with h5 | h6
      · have hmem : e1 ∪ e2 ∈ C2_5 c := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h5⟩,
           e1, (Finset.mem_filter.mp he1).1, e2, (Finset.mem_filter.mp he2).1, hne_e, rfl⟩
        rcases hkill_hit (C2_5 c) 5 (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
            (by decide) (e1 ∪ e2) hmem hu_W with ⟨x, hxU, hxK⟩
        exact (Finset.mem_sdiff.mp (hu_sub hxU)).2 (by simp [kill, hxK])
      · have hmem : e1 ∪ e2 ∈ C2_6 c := Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h6⟩,
           e1, (Finset.mem_filter.mp he1).1, e2, (Finset.mem_filter.mp he2).1, hne_e, rfl⟩
        rcases hkill_hit (C2_6 c) 6 (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
            (by decide) (e1 ∪ e2) hmem hu_W with ⟨x, hxU, hxK⟩
        exact (Finset.mem_sdiff.mp (hu_sub hxU)).2 (by simp [kill, hxK])
    have hno3' : NoThreeCycle H' := by
      intro e0' h0 e1' h1 e2' h2 h01 h12 h20 v0' v1' v2' hv01 hv12 hv20 hm0 hm1 hm2
      set e0 := e0'.image emb; set e1 := e1'.image emb; set e2 := e2'.image emb
      have he0 := hpull e0' h0; have he1 := hpull e1' h1; have he2 := hpull e2' h2
      have hne_img : ∀ {a' b' : Finset (Fin W'.card)}, a' ≠ b' → a'.image emb ≠ b'.image emb := by
        intro a' b' hne heq; apply hne; ext i; constructor
        · intro hi
          have hmem : emb i ∈ b'.image emb := heq ▸ Finset.mem_image_of_mem emb hi
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
          exact emb.injective hji ▸ hj
        · intro hi
          have hmem : emb i ∈ a'.image emb := heq.symm ▸ Finset.mem_image_of_mem emb hi
          rcases Finset.mem_image.mp hmem with ⟨j, hj, hji⟩
          exact emb.injective hji ▸ hj
      have h01' := hne_img h01; have h12' := hne_img h12; have h20' := hne_img h20
      have hv0_i : emb v0' ∈ e0 ∩ e1 := Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm0).1,
         Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm0).2⟩
      have hv1_i : emb v1' ∈ e1 ∩ e2 := Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm1).1,
         Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm1).2⟩
      have hv2_i : emb v2' ∈ e2 ∩ e0 := Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm2).1,
         Finset.mem_image_of_mem emb (Finset.mem_inter.mp hm2).2⟩
      have hlin_e : ∀ {a' b' : Finset (Fin W'.card)}, a' ∈ H'.edges → b' ∈ H'.edges → a' ≠ b' →
          (a'.image emb ∩ b'.image emb).card ≤ 1 := by
        intro a' b' ha hb hne
        have hsub : a'.image emb ∩ b'.image emb = (a' ∩ b').image emb := by
          ext x; simp only [mem_inter, mem_image]
          constructor
          · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, heq⟩⟩; exact ⟨i, ⟨hi, emb.injective heq ▸ hj⟩, rfl⟩
          · rintro ⟨i, ⟨hi, hj⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, ⟨i, hj, rfl⟩⟩
        rw [hsub, Finset.card_image_of_injective _ emb.injective]
        exact hlin' a' ha b' hb hne
      have hi01 : e0 ∩ e1 = {emb v0'} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv0_i, fun z hz => by
        have h1 := hlin_e h0 h1 h01
        exact Finset.card_le_one.mp h1 z hz (emb v0') hv0_i⟩
      have hi12 : e1 ∩ e2 = {emb v1'} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv1_i, fun z hz => by
        have h1 := hlin_e h1 h2 h12
        exact Finset.card_le_one.mp h1 z hz (emb v1') hv1_i⟩
      have hi20 : e2 ∩ e0 = {emb v2'} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv2_i, fun z hz => by
        have h1 := hlin_e h2 h0 h20
        exact Finset.card_le_one.mp h1 z hz (emb v2') hv2_i⟩
      have hi012 : (e0 ∪ e1) ∩ e2 = {emb v1', emb v2'} := by
        rw [Finset.union_inter_distrib_right, hi12, Finset.inter_comm e0 e2, hi20]
        ext z; simp only [mem_union, mem_singleton, mem_insert]
        constructor <;> rintro (h | h) <;> [exact Or.inr h; exact Or.inl h; exact Or.inr h; exact Or.inl h]
      have hc0 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he0).1).1).2
      have hc1 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he1).1).1).2
      have hc2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he2).1).1).2
      have hu01 : (e0 ∪ e1).card = 7 := by
        have h := Finset.card_union_add_card_inter e0 e1
        rw [hi01, Finset.card_singleton, hc0, hc1] at h; omega
      have hu9 : (e0 ∪ e1 ∪ e2).card = 9 := by
        have h := Finset.card_union_add_card_inter (e0 ∪ e1) e2
        have hne12 : emb v1' ≠ emb v2' := fun hh => hv12 (emb.injective hh)
        rw [hi012, Finset.card_pair hne12, hu01, hc2] at h; omega
      have hu_sub : e0 ∪ e1 ∪ e2 ⊆ W' :=
        Finset.union_subset (Finset.union_subset (Finset.mem_filter.mp he0).2 (Finset.mem_filter.mp he1).2)
          (Finset.mem_filter.mp he2).2
      have hmem : e0 ∪ e1 ∪ e2 ∈ C3_9 c := Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hu9⟩,
         e0, (Finset.mem_filter.mp he0).1, e1, (Finset.mem_filter.mp he1).1, e2, (Finset.mem_filter.mp he2).1,
         h01', h12', h20',
         ⟨emb v0', emb v1', emb v2',
          fun h => hv01 (emb.injective h), fun h => hv12 (emb.injective h), fun h => hv20 (emb.injective h),
          hv0_i, hv1_i, hv2_i⟩, rfl⟩
      rcases hkill_hit (C3_9 c) 9 (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
          (by decide) (e0 ∪ e1 ∪ e2) hmem (hu_sub.trans Finset.sdiff_subset) with ⟨x, hxU, hxK⟩
      exact (Finset.mem_sdiff.mp (hu_sub hxU)).2 (by simp [kill, hxK])
    have hdeg' : ∀ i : Fin W'.card, deg H' i ≤ d := by
      intro i
      have hnotBhi : emb i ∉ Bhi := fun hb => (Finset.mem_sdiff.mp (W'.orderEmbOfFin_mem rfl i)).2
        (by exact Finset.mem_union_right _ hb)
      have hle_W : (E4W.filter (fun e => emb i ∈ e)).card ≤ d := by
        by_contra hgt; push Not at hgt
        exact hnotBhi (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (W'.orderEmbOfFin_mem rfl i)).1, hgt⟩)
      have hcard_le : deg H' i ≤ (E4W.filter (fun e => emb i ∈ e)).card := by
        unfold deg edgesAt
        refine Finset.card_le_card_of_injOn (fun e' => e'.image emb) ?_ ?_
        · intro e' he'
          have hmem := hpull e' (Finset.mem_filter.mp he').1
          have hi_in := (Finset.mem_filter.mp he').2
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hmem).1,
                (Finset.mem_filter.mp hmem).2.trans Finset.sdiff_subset⟩,
             Finset.mem_image_of_mem emb hi_in⟩
        · intro a' _ b' _ heq
          dsimp only at heq
          ext j; constructor
          · intro hj
            have hmem : emb j ∈ b'.image emb := heq ▸ Finset.mem_image_of_mem emb hj
            rcases Finset.mem_image.mp hmem with ⟨l, hl, hlj⟩
            exact emb.injective hlj ▸ hl
          · intro hj
            have hmem : emb j ∈ a'.image emb := heq.symm ▸ Finset.mem_image_of_mem emb hj
            rcases Finset.mem_image.mp hmem with ⟨l, hl, hlj⟩
            exact emb.injective hlj ▸ hl
      exact hcard_le.trans hle_W
    -- Apply Verstraëte–Wilson!
    have hvw := verstraete_wilson_4uniform_cube hW'_pos hd_ge_1e9 H' ⟨hlin', hno3'⟩ hdeg'
    have hlog_d_ge : (1 / 5 : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤ Real.log (d : ℝ) :=
      log_d_ge_aux hk0 hq hq27 hm_ge_k52 hd_ge_r
    have hd_ub : (d : ℝ) ≤ (21 / 10 : ℝ) * (N ^ 3 / (m : ℝ)) := by
      have h1 : (d : ℝ) ≤ (21 / 270 : ℝ) * q ^ 3 := by
        have hq3 : (3000 : ℝ) ^ 3 ≤ q ^ 3 := pow_le_pow_left₀ (by norm_num) hq_ge 3
        have h1_le : (1 : ℝ) ≤ (1 / 270 : ℝ) * q ^ 3 := by
          have hc : (1 : ℝ) ≤ (1 / 270 : ℝ) * 3000 ^ 3 := by norm_num
          exact hc.trans (mul_le_mul_of_nonneg_left hq3 (by norm_num))
        linarith only [hd_lt_r, h1_le]
      have hN3_eq : N ^ 3 / (m : ℝ) = (1 / 27 : ℝ) * q ^ 3 := by
        dsimp [N]; rw [← hq27]
        rw [mul_pow, show (q ^ 10) ^ 3 = q ^ 27 * q ^ 3 by rw [← pow_mul, ← pow_add]]
        have hq27_ne : q ^ 27 ≠ 0 := (pow_pos hq 27).ne'
        field_simp [hq27_ne]; ring
      rw [hN3_eq]; linarith only [h1]
    have hk_le_alpha : k ≤ alpha H' := by
      have hlog_nn : 0 ≤ Real.log ((k + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k + 2))
      have : (k : ℝ) ≤ (alpha H' : ℝ) :=
        hk_le_alpha_aux (W'.card : ℝ) (alpha H' : ℝ) (d : ℝ) (m : ℝ) (k : ℝ) N (Real.log ((k + 2 : ℕ) : ℝ))
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) hm_pos_r (Nat.cast_nonneg _) hN_pos hlog_nn
          hW'_lb hlog_d_ge hd_ub hm hvw
      exact_mod_cast this
    -- Extract an independent set I' ∈ indepSets H' of size = alpha H' ≥ k
    rcases Finset.exists_mem_eq_sup (indepSets H') (indepSets_nonempty H') Finset.card with
      ⟨I', hI'mem, hI'eq⟩
    have hI'_indep : IsIndep H' I' := (Finset.mem_filter.mp hI'mem).2
    let I : Finset (Fin n) := I'.image emb
    have hI_sub : I ⊆ W' := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact W'.orderEmbOfFin_mem rfl i
    have hI_card : k ≤ I.card := by
      rw [Finset.card_image_of_injective _ emb.injective]
      change alpha H' = I'.card at hI'eq
      omega
    have hI_E3 : ∀ e ∈ E3 c, ¬ e ⊆ I := by
      intro e he hsub
      have heW' : e ⊆ W' := hsub.trans hI_sub
      rcases hkill_hit (E3 c) 3 (fun S hS => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2)
          (by decide) e he (heW'.trans Finset.sdiff_subset) with ⟨x, hxe, hxK⟩
      exact (Finset.mem_sdiff.mp (heW' hxe)).2 (by simp [kill, hxK])
    have hI_E4 : ∀ e ∈ E4 c, ¬ e ⊆ I := by
      intro e he hsub
      have heW' : e ⊆ W' := hsub.trans hI_sub
      let e' := Finset.univ.filter (fun i : Fin W'.card => emb i ∈ e)
      have he'_mem : e' ∈ H'.edges := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heW'⟩, rfl⟩
      apply hI'_indep e' he'_mem
      intro i hi
      have hmi : emb i ∈ I := hsub (Finset.mem_filter.mp hi).2
      rcases Finset.mem_image.mp hmi with ⟨j, hj, heq⟩
      exact emb.injective heq ▸ hj
    exact hasRainbow_of_avoid_E3_E4 c I hI_card hI_E3 hI_E4

theorem hasBalancedRainbowPropertyAt_clique_cube_div_log {k m : ℕ}
    (hk : 2 ≤ k)
    (hm : (200000 : ℝ) * (k : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ)) :
    ZeroDensityBarriers.HasBalancedRainbowPropertyAt (⊤ : SimpleGraph (Fin k)) m :=
  ⟨1, fun _ ht c => hasRainbow_clique_cube_div_log c rfl ht hk hm⟩

theorem fc_hasRainbow_clique_cube_div_log {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hm : (200000 : ℝ) * (k : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (⊤ : SimpleGraph (Fin k)).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    linarith [pow_pos hk_pos 3]
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal ⊤).mp
    (hasRainbow_clique_cube_div_log (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn ht hk hm)

/-- **Master Zero-Exception Exact Clique Matching Law (`∀ k ≥ 2`):**
`(1/50) * k³ / ln(k + 2) ≤ m₀(K_k) ≤ 200,000 * k³ / ln(k + 2)`
(with `∀ t ≥ 1` on the upper bound, zero `t₀`, zero Stirling, zero external citations). -/
theorem clique_exact_matching_law {k : ℕ} (hk : 2 ≤ k) :
    (∀ m : ℕ, 1 ≤ m → 50 * (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) ≤ (k : ℝ) ^ 3 →
      ¬ ZeroDensityBarriers.HasBalancedRainbowPropertyAt (⊤ : SimpleGraph (Fin k)) m) ∧
    (∀ m : ℕ, (200000 : ℝ) * (k : ℝ) ^ 3 ≤ (m : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) →
      ∀ t : ℕ, 1 ≤ t → ∀ c : BalancedColoring (m * t + 1) m t,
        HasRainbow c (⊤ : SimpleGraph (Fin k))) :=
  ⟨fun _ hm_pos hm => not_hasBalancedRainbowPropertyAt_clique_lower_all hk hm_pos hm,
   fun _ hm _ ht c => hasRainbow_clique_cube_div_log c rfl ht hk hm⟩

end Erdos811.CliqueMatchingLaw
