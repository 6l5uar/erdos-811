import Erdos811.TreeQuotientLaw
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Wave 14 — Universal Laws Tier A Promotion & Full Asymptotic Zero-One Law

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Elementary Analytic Building Blocks (zero Stirling, zero big `decide`):**
   - `factorial_le_pow`, `factorial_le_exp_mul`,
   - `choose_rm_lower_bound`: `r^m / C(rm, m) ≤ (rm + 1) * ((r - 1)/r)^((r - 1)m)`,
   - `choose_slack_ratio_le_exp`: `C(m, e) * r^e / C(rm, e) ≤ exp(-(r-1)e(e-1)/(2rm))`,
   - `log_200_div_77_le`, `log_6_div_5_ge`, `log_8_div_7_ge`, `log_100_le_5`, `log_1000_le_7`,
   - `log_le_div_10`, `log_le_div_1000_add_6`, `log_27_div_16_ge`.
2. **Universal Slack Lower Bound Analytic Core (`r = 20`, `c = 1/20`):**
   - `universal_slack_treeQuotient_lt`: for ALL `v ≥ 2, e ≥ 1, m ≥ e` with `e ≤ v*(v-1)/2` and
     `10 * m * v * log(2v) ≤ e^2`, `schroderT v * (20*m) * (40*m+1)^(v-2) * (C(m,e)*20^e) < C(20*m, e)`.
   - `clique_slack_treeQuotient_lt`, `biclique_slack_treeQuotient_lt`.
   - `not_hasBalancedRainbowPropertyAt_universal_slack_lb`,
   - `not_hasBalancedRainbowPropertyAt_clique_cube_div_log`,
   - `not_hasBalancedRainbowPropertyAt_biclique_cube_div_log`.
3. **Gap-Free Log-Degree Universal Disproof (`ZERO` 2-percolation, `ZERO` min-degree):**
   - `not_hasBalancedRainbowProperty_of_log_degree_4` (ALL `v ≥ 100`, `4 * v * log v ≤ e`),
   - `fc_not_hasBalancedRainbowProperty_of_log_degree_4`.
4. **Sparse-Density Universal Disproofs (one-shot closed form, `ZERO` `decide`):**
   - `not_hasBalancedRainbowProperty_of_density_quarter` (ALL `v ≥ 135`, `v*(v-1) ≤ 8*e`),
   - `fc_not_hasBalancedRainbowProperty_of_density_quarter`,
   - `not_hasBalancedRainbowProperty_of_density_tenth` (ALL `v ≥ 380`, `v*(v-1) ≤ 20*e`),
   - `fc_not_hasBalancedRainbowProperty_of_density_tenth`.
5. **Full Asymptotic Zero-One Law (Labeled AND Unlabeled Graphs):**
   - `card_surviving_labeled_exp_bound` (ALL `v ≥ 135`: `3^(N - N/4) * surv(v) ≤ 4^N`),
   - `tendsto_surviving_labeled_fraction_zero`,
   - `tendsto_fc_surviving_labeled_fraction_zero`,
   - `UnlabeledGraph`, `HasBalancedRainbowPropertyUnlabeled`,
   - `card_surviving_unlabeled_exp_bound`,
   - `tendsto_surviving_unlabeled_fraction_zero`.
-/

namespace Erdos811.UniversalLawsTierA

open Finset Filter
open scoped BigOperators Topology
open Erdos811 Erdos811.TreeQuotientUniversal Erdos811.TreeQuotientLaw

/-! ### 1. Elementary Numeric & Analytic Helpers -/

private lemma exp_nat_mul_log {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp ((n : ℝ) * Real.log x) = x ^ n := by
  rw [Real.exp_nat_mul, Real.exp_log hx]

lemma factorial_le_pow {k : ℕ} (hk : 1 ≤ k) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      rw [Nat.factorial_succ, pow_succ']
      apply Nat.mul_le_mul_left
      exact (ih (by omega)).trans (Nat.pow_le_pow_left (by omega) _)

lemma factorial_le_exp_mul {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ≤ Real.exp 1 * k * ((k : ℝ) / Real.exp 1) ^ k := by
  induction k with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, pow_one]
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      field_simp [he.ne']
      exact le_rfl
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have ih' := ih hm1
      have hpos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
      have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      -- `(m+1)/(m+2) = 1 - 1/(m+2) ≤ exp(-1/(m+2))`
      have hstep : ((m + 1 : ℝ) / (m + 2 : ℝ)) ^ (m + 2) ≤ (Real.exp 1)⁻¹ := by
        have h1 : (m + 1 : ℝ) / (m + 2 : ℝ) ≤ Real.exp (-(1 / (m + 2 : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / (m + 2 : ℝ)))
          have heq : -(1 / (m + 2 : ℝ)) + 1 = (m + 1 : ℝ) / (m + 2 : ℝ) := by field_simp; ring
          rwa [heq] at this
        calc ((m + 1 : ℝ) / (m + 2 : ℝ)) ^ (m + 2)
            ≤ (Real.exp (-(1 / (m + 2 : ℝ)))) ^ (m + 2) := pow_le_pow_left₀ (by positivity) h1 _
          _ = Real.exp ((m + 2 : ℕ) * (-(1 / (m + 2 : ℝ)))) := (Real.exp_nat_mul _ _).symm
          _ = Real.exp (-1) := by congr 1; push_cast; field_simp
          _ = (Real.exp 1)⁻¹ := Real.exp_neg 1
      have hpow_le : (m + 1 : ℝ) * ((m + 1 : ℝ) / Real.exp 1) ^ (m + 1) ≤
          (m + 2 : ℝ) * ((m + 2 : ℝ) / Real.exp 1) ^ (m + 2) / (m + 2 : ℝ) := by
        have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
        rw [mul_div_cancel_left₀ _ hm2_pos.ne']
        have hmul := mul_le_mul_of_nonneg_right hstep (by positivity : (0 : ℝ) ≤ ((m + 2 : ℝ) ^ (m + 2) / (Real.exp 1) ^ (m + 1)))
        have hL : ((m + 1 : ℝ) / (m + 2 : ℝ)) ^ (m + 2) * ((m + 2 : ℝ) ^ (m + 2) / (Real.exp 1) ^ (m + 1)) =
            (m + 1 : ℝ) * ((m + 1 : ℝ) / Real.exp 1) ^ (m + 1) := by
          rw [div_pow, div_pow, pow_succ' (m + 1 : ℝ)]
          field_simp [hm2_pos.ne', he.ne']
        have hR : (Real.exp 1)⁻¹ * ((m + 2 : ℝ) ^ (m + 2) / (Real.exp 1) ^ (m + 1)) =
            ((m + 2 : ℝ) / Real.exp 1) ^ (m + 2) := by
          rw [div_pow, show m + 2 = (m + 1) + 1 by omega, pow_succ (Real.exp 1) (m + 1)]
          field_simp [he.ne']
        linarith [hmul, hL, hR]
      rw [Nat.factorial_succ]
      push_cast
      have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
      have hcast_eq : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      have hexp_eq : m + 1 + 1 = m + 2 := by omega
      rw [hcast_eq, hexp_eq]
      calc ((m + 2 : ℝ)) * (((m + 1).factorial : ℝ))
          ≤ (m + 2 : ℝ) * (Real.exp 1 * (m + 1 : ℝ) * ((m + 1 : ℝ) / Real.exp 1) ^ (m + 1)) := by
            apply mul_le_mul_of_nonneg_left _ hm2_pos.le
            simpa only [Nat.cast_add, Nat.cast_one] using ih'
        _ = (m + 2 : ℝ) * Real.exp 1 * ((m + 1 : ℝ) * ((m + 1 : ℝ) / Real.exp 1) ^ (m + 1)) := by ring
        _ ≤ (m + 2 : ℝ) * Real.exp 1 * (((m + 2 : ℝ) / Real.exp 1) ^ (m + 2)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rwa [mul_div_cancel_left₀ _ hm2_pos.ne'] at hpow_le
        _ = Real.exp 1 * (m + 2 : ℝ) * ((m + 2 : ℝ) / Real.exp 1) ^ (m + 2) := by ring

lemma log_200_div_77_le : Real.log (200 / 77 : ℝ) ≤ 956 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 200 / 77)]
  have h := Real.sum_le_exp_of_nonneg (x := (956 / 1000 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

lemma log_6_div_5_ge : (1823 / 10000 : ℝ) ≤ Real.log (6 / 5 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 6 / 5)]
  have h := Real.exp_bound (x := (1823 / 10000 : ℝ)) (n := 5) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

lemma log_8_div_7_ge : (1335 / 10000 : ℝ) ≤ Real.log (8 / 7 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 8 / 7)]
  have h := Real.exp_bound (x := (1335 / 10000 : ℝ)) (n := 5) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

lemma log_27_div_16_ge : (1 / 2 : ℝ) ≤ Real.log (27 / 16 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 27 / 16)]
  have h := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 5) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

lemma log_100_le_5 : Real.log (100 : ℝ) ≤ 5 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 100)]
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (100 : ℝ) ≤ (27 / 10 : ℝ) ^ 5 := by norm_num
    _ ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) he 5
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num

lemma log_1000_le_7 : Real.log (1000 : ℝ) ≤ 7 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 1000)]
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  calc (1000 : ℝ) ≤ (27 / 10 : ℝ) ^ 7 := by norm_num
    _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    _ = Real.exp 7 := by rw [← Real.exp_nat_mul]; norm_num

lemma log_le_div_10 {x : ℝ} (hx : 100 ≤ x) : Real.log x ≤ x / 10 := by
  have hxpos : (0 : ℝ) < x := by linarith
  have hsplit : Real.log x = Real.log (x / 100) + Real.log 100 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  have h1 : Real.log (x / 100) ≤ x / 100 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith [hsplit, h1, log_100_le_5]

lemma log_le_div_1000_add_6 {x : ℝ} (hx : 0 < x) : Real.log x ≤ x / 1000 + 6 := by
  have hsplit : Real.log x = Real.log (x / 1000) + Real.log 1000 := by
    rw [← Real.log_mul (by linarith) (by norm_num)]; congr 1; ring
  have h1 : Real.log (x / 1000) ≤ x / 1000 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  linarith [hsplit, h1, log_1000_le_7]

lemma log_100_ge_46 : (46 / 10 : ℝ) ≤ Real.log 100 := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 100)]
  have ha : Real.exp 1 ≤ (2719 / 1000 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have hb := Real.exp_bound (x := (6 / 10 : ℝ)) (n := 6) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  have hsp : Real.exp (46 / 10 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (6 / 10 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsp]
  calc (Real.exp 1) ^ 4 * Real.exp (6 / 10 : ℝ)
      ≤ (2719 / 1000 : ℝ) ^ 4 * (1824 / 1000 : ℝ) :=
        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 4) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
    _ ≤ 100 := by norm_num

lemma log_100_ge_4 : (4 : ℝ) ≤ Real.log 100 := by linarith [log_100_ge_46]

lemma log_135_le_492 : Real.log (135 : ℝ) ≤ 492 / 100 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 135)]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := Real.sum_le_exp_of_nonneg (x := (92 / 100 : ℝ)) (by norm_num) 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hsplit : Real.exp (492 / 100 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (92 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hp : (2718 / 1000 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
  have hq : (250 / 100 : ℝ) ≤ Real.exp (92 / 100 : ℝ) := by linarith
  calc (135 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 4 * (250 / 100 : ℝ) := by norm_num
    _ ≤ (Real.exp 1) ^ 4 * Real.exp (92 / 100 : ℝ) :=
      mul_le_mul hp hq (by norm_num) (by positivity)

lemma log_380_le_5941 : Real.log (380 : ℝ) ≤ 5941 / 1000 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 380)]
  have h1 : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have h2 := Real.sum_le_exp_of_nonneg (x := (941 / 1000 : ℝ)) (by norm_num) 7
  norm_num [Finset.sum_range_succ, Nat.factorial] at h2
  have hsplit : Real.exp (5941 / 1000 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (941 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [hsplit]
  have hp : (271828 / 100000 : ℝ) ^ 5 ≤ (Real.exp 1) ^ 5 := pow_le_pow_left₀ (by norm_num) h1 5
  have hq : (256239 / 100000 : ℝ) ≤ Real.exp (941 / 1000 : ℝ) := by linarith
  calc (380 : ℝ) ≤ (271828 / 100000 : ℝ) ^ 5 * (256239 / 100000 : ℝ) := by norm_num
    _ ≤ (Real.exp 1) ^ 5 * Real.exp (941 / 1000 : ℝ) :=
      mul_le_mul hp hq (by norm_num) (by positivity)

/-- **Elementary Exact Binomial Lower Bound** (zero Stirling!):
For all `r ≥ 2` and `m ≥ 1`, `r ^ m / C(r * m, m) ≤ (r * m + 1) * ((r - 1) / r) ^ ((r - 1) * m)`. -/
lemma choose_rm_lower_bound {r m : ℕ} (hr : 2 ≤ r) (_hm : 1 ≤ m) :
    ((r : ℝ) ^ m / ((r * m).choose m : ℝ)) ≤
      ((r * m + 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m) := by
  have hr_pos : (0 : ℝ) < r := by positivity
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < r - 1)
  have hrm_le : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
  have hch_pos : (0 : ℝ) < ((r * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos hrm_le
  let x : ℝ := 1 / ((r - 1 : ℕ) : ℝ)
  have hx_pos : 0 < x := by positivity
  let T : ℕ → ℝ := fun k => ((r * m).choose k : ℝ) * x ^ k
  have hstep : ∀ k < r * m, T (k + 1) * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) = T k * ((r * m - k : ℕ) : ℝ) := by
    intro k _
    have hch : (r * m).choose (k + 1) * (k + 1) = (r * m).choose k * (r * m - k) :=
      Nat.choose_succ_right_eq (r * m) k
    have hch_r : ((r * m).choose (k + 1) : ℝ) * (k + 1 : ℝ) = ((r * m).choose k : ℝ) * ((r * m - k : ℕ) : ℝ) := by
      exact_mod_cast hch
    dsimp only [T]
    rw [pow_succ']
    have hcancel : x * ((r - 1 : ℕ) : ℝ) = 1 := by dsimp [x]; field_simp [hr1_pos.ne']
    calc ((r * m).choose (k + 1) : ℝ) * (x * x ^ k) * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ))
        = (((r * m).choose (k + 1) : ℝ) * (k + 1 : ℝ)) * x ^ k * (x * ((r - 1 : ℕ) : ℝ)) := by ring
      _ = (((r * m).choose k : ℝ) * ((r * m - k : ℕ) : ℝ)) * x ^ k * 1 := by rw [hch_r, hcancel]
      _ = ((r * m).choose k : ℝ) * x ^ k * ((r * m - k : ℕ) : ℝ) := by ring
  have hmono_up : ∀ k, k < m → T k ≤ T (k + 1) := by
    intro k hk
    have hs := hstep k (lt_of_lt_of_le hk hrm_le)
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ) := by positivity
    have hnat : (k + 1) * (r - 1) ≤ r * m - k := by
      have h1 : (k + 1) * (r - 1) ≤ m * (r - 1) := Nat.mul_le_mul_right _ hk
      have h2 : m * (r - 1) = r * m - m := by
        rw [mul_comm, Nat.mul_sub_right_distrib, one_mul]
      omega
    have hreal : ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ ((r * m - k : ℕ) : ℝ) := by exact_mod_cast hnat
    have hTk_nn : 0 ≤ T k := by dsimp [T]; positivity
    have : T k * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ T (k + 1) * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      rw [hs]; exact mul_le_mul_of_nonneg_left hreal hTk_nn
    exact le_of_mul_le_mul_right this hden_pos
  have hmono_dn : ∀ k, m ≤ k → k < r * m → T (k + 1) ≤ T k := by
    intro k hmk hk
    have hs := hstep k hk
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ) := by positivity
    have hnat : r * m - k ≤ (k + 1) * (r - 1) := by
      have h1 : m * (r - 1) ≤ k * (r - 1) := Nat.mul_le_mul_right _ hmk
      have h2 : m * (r - 1) = r * m - m := by
        rw [mul_comm, Nat.mul_sub_right_distrib, one_mul]
      have h3 : k * (r - 1) ≤ (k + 1) * (r - 1) := Nat.mul_le_mul_right _ (by omega)
      omega
    have hreal : ((r * m - k : ℕ) : ℝ) ≤ ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) := by exact_mod_cast hnat
    have hTk_nn : 0 ≤ T k := by dsimp [T]; positivity
    have : T (k + 1) * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) ≤ T k * ((k + 1 : ℝ) * ((r - 1 : ℕ) : ℝ)) := by
      rw [hs]; exact mul_le_mul_of_nonneg_left hreal hTk_nn
    exact le_of_mul_le_mul_right this hden_pos
  have hmax : ∀ k ∈ Finset.range (r * m + 1), T k ≤ T m := by
    intro k hk
    have hkle : k ≤ r * m := by have := mem_range.mp hk; omega
    by_cases hkm : k ≤ m
    · have : ∀ d : ℕ, k + d ≤ m → T k ≤ T (k + d) := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro hd
          exact (ihd (by omega)).trans (hmono_up (k + d) (by omega))
      have h := this (m - k) (by omega)
      rwa [show k + (m - k) = m by omega] at h
    · push Not at hkm
      have : ∀ d : ℕ, m + d ≤ r * m → T (m + d) ≤ T m := by
        intro d; induction d with
        | zero => intro _; exact le_rfl
        | succ d ihd =>
          intro hd
          exact (hmono_dn (m + d) (by omega) (by omega)).trans (ihd (by omega))
      have h := this (k - m) (by omega)
      rwa [show m + (k - m) = k by omega] at h
  have hbin : ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r * m) ≤ ((r * m + 1 : ℕ) : ℝ) * T m := by
    have h1x : 1 + x = (r : ℝ) / ((r - 1 : ℕ) : ℝ) := by
      dsimp [x]
      have hrsub : ((r - 1 : ℕ) : ℝ) + 1 = (r : ℝ) := by exact_mod_cast (by omega : r - 1 + 1 = r)
      field_simp [hr1_pos.ne']
      linarith
    rw [← h1x, add_comm 1 x, add_pow]
    calc ∑ k ∈ Finset.range (r * m + 1), x ^ k * 1 ^ (r * m - k) * ((r * m).choose k : ℝ)
        = ∑ k ∈ Finset.range (r * m + 1), T k := by
          refine Finset.sum_congr rfl fun k _ => by dsimp [T]; simp [mul_comm]
      _ ≤ ∑ _k ∈ Finset.range (r * m + 1), T m := Finset.sum_le_sum hmax
      _ = ((r * m + 1 : ℕ) : ℝ) * T m := by simp [Finset.sum_const, nsmul_eq_mul]
  have hsplit_pow : r * m = m + (r - 1) * m := by
    have : r = 1 + (r - 1) := by omega
    conv_lhs => rw [this]
    ring
  have hL : ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ (r * m) =
      ((r : ℝ) ^ m * (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ ((r - 1) * m))) * x ^ m := by
    conv_lhs => rw [hsplit_pow, pow_add]
    dsimp [x]; rw [div_pow, div_pow, div_pow, one_pow]; field_simp [hr1_pos.ne']
  rw [hL] at hbin
  have hxm_pos : 0 < x ^ m := by positivity
  have hmul : (r : ℝ) ^ m * (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ ((r - 1) * m)) ≤
      ((r * m + 1 : ℕ) : ℝ) * ((r * m).choose m : ℝ) := by
    have hR : ((r * m + 1 : ℕ) : ℝ) * T m = (((r * m + 1 : ℕ) : ℝ) * ((r * m).choose m : ℝ)) * x ^ m := by
      dsimp [T]; ring
    rw [hR] at hbin
    exact le_of_mul_le_mul_right hbin hxm_pos
  have hpos_p : (0 : ℝ) < (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ ((r - 1) * m)) := by positivity
  rw [div_le_iff₀ hch_pos]
  calc (r : ℝ) ^ m
      = ((r : ℝ) ^ m * (((r : ℝ) / ((r - 1 : ℕ) : ℝ)) ^ ((r - 1) * m))) *
          ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m)) := by
            rw [mul_assoc, ← mul_pow, show ((r : ℝ) / ((r - 1 : ℕ) : ℝ)) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) = 1 by field_simp [hr_pos.ne', hr1_pos.ne'], one_pow, mul_one]
    _ ≤ (((r * m + 1 : ℕ) : ℝ) * ((r * m).choose m : ℝ)) * ((((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m)) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
    _ = ((r * m + 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m) * ((r * m).choose m : ℝ) := by ring

/-- Exact falling-factorial exponential upper bound for slack-color sampling:
`C(m, e) * r^e / C(r * m, e) ≤ exp(-(r - 1) * e * (e - 1) / (2 * r * m))`. -/
lemma choose_slack_ratio_le_exp {r m e : ℕ} (hr : 2 ≤ r) (he : 1 ≤ e) (hem : e ≤ m) :
    ((m.choose e : ℝ) * (r : ℝ) ^ e / ((r * m).choose e : ℝ)) ≤
      Real.exp (-(((r - 1 : ℕ) : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (2 * (r : ℝ) * (m : ℝ))) := by
  have hm_pos : 1 ≤ m := le_trans he hem
  have hrm_pos : (0 : ℝ) < (r : ℝ) * (m : ℝ) := by positivity
  have hprod_eq : ((m.choose e : ℝ) * (r : ℝ) ^ e / ((r * m).choose e : ℝ)) =
      ∏ j ∈ Finset.range e, ((r : ℝ) * ((m - j : ℕ) : ℝ) / ((r * m - j : ℕ) : ℝ)) := by
    clear he
    induction e with
    | zero => simp
    | succ k ih =>
      have hk : k ≤ m := by omega
      have ih' := ih hk
      have h1 : (m.choose (k + 1) : ℝ) * (k + 1 : ℝ) = (m.choose k : ℝ) * ((m - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq m k
      have h2 : ((r * m).choose (k + 1) : ℝ) * (k + 1 : ℝ) = ((r * m).choose k : ℝ) * ((r * m - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.choose_succ_right_eq (r * m) k
      have hck : (0 : ℝ) < ((r * m).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by nlinarith : k ≤ r * m)
      have hck1 : (0 : ℝ) < ((r * m).choose (k + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by nlinarith : k + 1 ≤ r * m)
      have hrmk : (0 : ℝ) < ((r * m - k : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : k < m) (Nat.le_mul_of_pos_left m (by omega)))
      have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
      rw [Finset.prod_range_succ, ← ih', pow_succ]
      have hden1 : ((r * m).choose (k + 1) : ℝ) ≠ 0 := hck1.ne'
      have hden2 : ((r * m).choose k : ℝ) ≠ 0 := hck.ne'
      have hden3 : ((r * m - k : ℕ) : ℝ) ≠ 0 := hrmk.ne'
      rw [div_mul_div_comm, div_eq_div_iff hden1 (mul_ne_zero hden2 hden3)]
      have hL : (m.choose (k + 1) : ℝ) * ((r : ℝ) ^ k * (r : ℝ)) * (((r * m).choose k : ℝ) * ((r * m - k : ℕ) : ℝ)) * (k + 1 : ℝ) =
          ((m.choose (k + 1) : ℝ) * (k + 1 : ℝ)) * ((r : ℝ) ^ k * (r : ℝ)) * (((r * m).choose k : ℝ) * ((r * m - k : ℕ) : ℝ)) := by ring
      have hR : ((m.choose k : ℝ) * (r : ℝ) ^ k * ((r : ℝ) * ((m - k : ℕ) : ℝ))) * ((r * m).choose (k + 1) : ℝ) * (k + 1 : ℝ) =
          ((m.choose k : ℝ) * ((m - k : ℕ) : ℝ)) * ((r : ℝ) ^ k * (r : ℝ)) * (((r * m).choose (k + 1) : ℝ) * (k + 1 : ℝ)) := by ring
      exact mul_right_cancel₀ hk1.ne' (by rw [hL, hR, h1, h2])
  rw [hprod_eq]
  have hfac : ∀ j ∈ Finset.range e,
      ((r : ℝ) * ((m - j : ℕ) : ℝ) / ((r * m - j : ℕ) : ℝ)) ≤
        Real.exp (-(((r - 1 : ℕ) : ℝ) * (j : ℝ)) / ((r : ℝ) * (m : ℝ))) := by
    intro j hj
    have hjlt : j < e := mem_range.mp hj
    have hjm : j ≤ m := by omega
    have hjrm : j ≤ r * m := by nlinarith
    have hden_pos : (0 : ℝ) < ((r * m - j : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega : j < m) (Nat.le_mul_of_pos_left m (by omega)))
    have hlin : (r : ℝ) * ((m - j : ℕ) : ℝ) / ((r * m - j : ℕ) : ℝ) ≤
        1 - ((r - 1 : ℕ) : ℝ) * (j : ℝ) / ((r : ℝ) * (m : ℝ)) := by
      rw [div_le_iff₀ hden_pos]
      rw [Nat.cast_sub hjm, Nat.cast_sub hjrm, Nat.cast_mul]
      have hrsub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by exact_mod_cast (by omega : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1)
      rw [hrsub]
      field_simp [hrm_pos.ne']
      have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
      nlinarith [sq_nonneg (j : ℝ)]
    refine hlin.trans ?_
    have hexp := Real.add_one_le_exp (-(((r - 1 : ℕ) : ℝ) * (j : ℝ) / ((r : ℝ) * (m : ℝ))))
    rw [neg_div]
    linarith
  calc ∏ j ∈ Finset.range e, ((r : ℝ) * ((m - j : ℕ) : ℝ) / ((r * m - j : ℕ) : ℝ))
      ≤ ∏ j ∈ Finset.range e, Real.exp (-(((r - 1 : ℕ) : ℝ) * (j : ℝ)) / ((r : ℝ) * (m : ℝ))) :=
        Finset.prod_le_prod (fun j _ => by positivity) hfac
    _ = Real.exp (∑ j ∈ Finset.range e, (-(((r - 1 : ℕ) : ℝ) * (j : ℝ)) / ((r : ℝ) * (m : ℝ)))) :=
        (Real.exp_sum _ _).symm
    _ = Real.exp (-(((r - 1 : ℕ) : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (2 * (r : ℝ) * (m : ℝ))) := by
        congr 1
        have hsum_j : ∑ j ∈ Finset.range e, (j : ℝ) = (e : ℝ) * ((e : ℝ) - 1) / 2 := by
          have hnat : 2 * ∑ j ∈ Finset.range e, j = e * (e - 1) := by
            rw [mul_comm]; exact Finset.sum_range_id_mul_two e
          have hr' : (2 : ℝ) * ∑ j ∈ Finset.range e, (j : ℝ) = (e : ℝ) * ((e - 1 : ℕ) : ℝ) := by
            have := (congrArg (Nat.cast (R := ℝ)) hnat)
            push_cast at this
            exact this
          rw [Nat.cast_sub he, Nat.cast_one] at hr'
          linarith
        have hpull : ∑ j ∈ Finset.range e, (-(((r - 1 : ℕ) : ℝ) * (j : ℝ)) / ((r : ℝ) * (m : ℝ))) =
            -(((r - 1 : ℕ) : ℝ) / ((r : ℝ) * (m : ℝ))) * ∑ j ∈ Finset.range e, (j : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        rw [hpull, hsum_j]
        field_simp [hrm_pos.ne']

/-- Re-usable `m`-monotonicity on `ℚ` for `phiQ`: wraps `TreeQuotientUniversal.choose_prob_succ_eq`. -/
private def phiQR (B : ℚ) (v m r : ℕ) : ℚ :=
  B * (r * m : ℚ) * (2 * r * m + 1 : ℚ) ^ (v - 2) * ((r : ℚ) ^ m / ((r * m).choose m : ℚ))

private lemma one_add_div_pow_le_three_pow' (n c : ℕ) (hn : 1 ≤ n) :
    ((n + c : ℚ) / n) ^ n ≤ (3 : ℚ) ^ c := by
  have h1 : ((n + c : ℚ) / n) ^ n ≤ ((1 + (1 : ℚ) / n) ^ n) ^ c := by
    have hbase : (n + c : ℚ) / n ≤ (1 + (1 : ℚ) / n) ^ c := by
      have : (n + c : ℚ) / n = 1 + (c : ℚ) * ((1 : ℚ) / n) := by field_simp [(by positivity : (n : ℚ) ≠ 0)]
      rw [this]
      exact one_add_mul_le_pow (show (-2 : ℚ) ≤ 1 / n by
        have h0 : (0 : ℚ) ≤ 1 / n := by positivity
        linarith) c
    calc ((n + c : ℚ) / n) ^ n
        ≤ ((1 + (1 : ℚ) / n) ^ c) ^ n := pow_le_pow_left₀ (by positivity) hbase n
      _ = ((1 + (1 : ℚ) / n) ^ n) ^ c := by rw [← pow_mul, ← pow_mul, mul_comm]
  have h2 : (1 + (1 : ℚ) / n) ^ n ≤ 3 := by
    have hr := Real.add_one_le_exp ((1 : ℝ) / n)
    have hpow : (((1 + (1 : ℚ) / n) ^ n : ℚ) : ℝ) ≤ Real.exp 1 := by
      push_cast
      calc (1 + 1 / (n : ℝ)) ^ n
          ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) (by linarith) n
        _ = Real.exp ((n : ℕ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by congr 1; field_simp [(by positivity : (n : ℝ) ≠ 0)]
    have h3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
    exact_mod_cast (hpow.trans h3)
  exact h1.trans (pow_le_pow_left₀ (by positivity) h2 c)

private lemma phiQR_antitone_m {B : ℚ} (hB : 0 ≤ B) {r v m₀ m : ℕ}
    (hr : 2 ≤ r) (hv : 2 ≤ v) (hm₀ : 4 * (v - 1) ≤ m₀) (hle : m₀ ≤ m)
    (hp : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m₀ + j : ℚ) / (r * m₀ + j : ℚ)) ≤ 1 / 2) :
    phiQR B v m r ≤ phiQR B v m₀ r := by
  induction m, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk_pos : 1 ≤ k := by omega
    have hstep_ratio : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ)) ≤ 1 / 2 :=
      (prob_step_ratio_antitone hr hk).trans hp
    have hm_rat : ((k + 1 : ℚ) / k) ^ (v - 1) ≤ 2 := by
      have h4 : (((k + 1 : ℚ) / k) ^ (v - 1)) ^ 4 ≤ (2 : ℚ) ^ 4 := by
        rw [← pow_mul]
        calc ((k + 1 : ℚ) / k) ^ ((v - 1) * 4)
            ≤ ((k + 1 : ℚ) / k) ^ k := pow_le_pow_right₀ (by rw [le_div_iff₀ (by positivity)]; linarith) (by omega)
          _ ≤ 3 := by simpa using one_add_div_pow_le_three_pow' k 1 hk_pos
          _ ≤ 2 ^ 4 := by norm_num
      by_contra hgt; push Not at hgt
      have : (2 : ℚ) ^ 4 < (((k + 1 : ℚ) / k) ^ (v - 1)) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
    have hlin : (2 * r * (k + 1 : ℚ) + 1) ≤ ((k + 1 : ℚ) / k) * (2 * r * k + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < k)]; nlinarith
    have hpow_fac : (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) ≤
        2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2)) := by
      have h1 : (r * (k + 1 : ℚ)) = ((k + 1 : ℚ) / k) * (r * k) := by field_simp [(by positivity : (k : ℚ) ≠ 0)]
      have h2 : (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) ≤ ((k + 1 : ℚ) / k) ^ (v - 2) * (2 * r * k + 1) ^ (v - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin (v - 2)
      calc (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2)
          ≤ (((k + 1 : ℚ) / k) * (r * k)) * (((k + 1 : ℚ) / k) ^ (v - 2) * (2 * r * k + 1) ^ (v - 2)) := by
            rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((k + 1 : ℚ) / k) ^ (v - 1) * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2)) := by
            rw [show v - 1 = (v - 2) + 1 by omega, pow_succ']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm_rat (by positivity)
    unfold phiQR
    push_cast
    rw [choose_prob_succ_eq hr]
    calc B * (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) *
            (((r : ℚ) ^ k / ((r * k).choose k : ℚ)) *
              ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ))
        = B * ((r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2)) *
            ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) *
            ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ) := by ring
      _ ≤ B * (2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2))) *
            ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) * (1 / 2) := by
            have hA : 0 ≤ B * (2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2))) * ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) := by positivity
            have hpr_nn : 0 ≤ ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ) :=
              Finset.prod_nonneg fun j _ => div_nonneg (by
                have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
                nlinarith [Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) j]) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_fac hB) (by positivity))
              hstep_ratio hpr_nn hA
      _ = B * (r * k : ℚ) * (2 * r * k + 1 : ℚ) ^ (v - 2) * ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) := by ring

private lemma phiQR_lt_one_of_real {v m r : ℕ} (hr : 1 ≤ r)
    (h : ((schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) *
          ((r : ℝ) ^ m / ((r * m).choose m : ℝ))) < 1) :
    schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m := by
  have hp : (0 : ℝ) < ((r * m).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left m hr)
  have hq : (schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) * (r : ℝ) ^ m < ((r * m).choose m : ℝ) := by
    have hm := mul_lt_mul_of_pos_right h hp
    have hL : (schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) *
        ((r : ℝ) ^ m / ((r * m).choose m : ℝ)) * ((r * m).choose m : ℝ) =
        (schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) * (r : ℝ) ^ m := by
      field_simp [hp.ne']
    linarith [hm, hL]
  exact_mod_cast hq

private lemma schroderT_real_le {v : ℕ} (hv : 1 ≤ v) :
    (schroderT v : ℝ) ≤ (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) := by
  have hmaj : (100 : ℝ) * 77 ^ v * (schroderT v : ℝ) ≤ 69 * 200 ^ v * (v.factorial : ℝ) := by
    exact_mod_cast schroderT_egf_majorant v hv
  have hden : (0 : ℝ) < 77 ^ v := by positivity
  rw [div_pow]
  have h1 : (schroderT v : ℝ) * 77 ^ v ≤ (200 : ℝ) ^ v * (v.factorial : ℝ) := by
    nlinarith [hmaj, hden]
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  exact h1

private lemma phiQR_upper_log_aux {v m r : ℕ} (hr : 2 ≤ r) (hv : 2 ≤ v) (hm : 1 ≤ m) :
    ((schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) *
      ((r : ℝ) ^ m / ((r * m).choose m : ℝ))) ≤
    (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (2 * r * m + 1 : ℝ) ^ v *
      (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m) := by
  have hT := schroderT_real_le (by omega : 1 ≤ v)
  have hch := choose_rm_lower_bound hr hm
  have hpair : (r * m : ℝ) * ((r * m + 1 : ℕ) : ℝ) ≤ (2 * r * m + 1 : ℝ) ^ 2 := by
    push_cast; nlinarith
  have hpow : (r * m : ℝ) * ((r * m + 1 : ℕ) : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) ≤
      (2 * r * m + 1 : ℝ) ^ v := by
    calc (r * m : ℝ) * ((r * m + 1 : ℕ) : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2)
        ≤ (2 * r * m + 1 : ℝ) ^ 2 * (2 * r * m + 1 : ℝ) ^ (v - 2) :=
          mul_le_mul_of_nonneg_right hpair (by positivity)
      _ = (2 * r * m + 1 : ℝ) ^ v := by rw [← pow_add]; congr 1; omega
  calc (schroderT v : ℝ) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) * ((r : ℝ) ^ m / ((r * m).choose m : ℝ))
      ≤ ((200 / 77 : ℝ) ^ v * (v.factorial : ℝ)) * (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2) *
          (((r * m + 1 : ℕ) : ℝ) * (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m)) := by
            have h1 := mul_le_mul_of_nonneg_right hT (by positivity : (0 : ℝ) ≤ (r * m : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2))
            have h2 := mul_le_mul h1 hch (by positivity) (by positivity)
            linarith
    _ = (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) *
          ((r * m : ℝ) * ((r * m + 1 : ℕ) : ℝ) * (2 * r * m + 1 : ℝ) ^ (v - 2)) *
          (((r - 1 : ℕ) : ℝ) / (r : ℝ)) ^ ((r - 1) * m) := by ring
    _ ≤ _ := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)

/-! ### 2. Universal Slack Lower Bound Analytic Core (`r = 20`, `c = 1/20`) -/

/-- **Analytic Core for Universal Slack Lower Bound (`m_0(H) ≥ (1/20) * dbar(H) * e(H) / ln(2v)`):**
Holds for ALL `v ≥ 2, e ≥ 1, m ≥ e` with `e ≤ v * (v - 1) / 2` and `10 * m * v * log(2v) ≤ e^2`!
(No minimum-degree, no 2-percolation, no `decide`, zero external citations!) -/
theorem universal_slack_treeQuotient_lt {v e m : ℕ}
    (hv : 2 ≤ v) (he : 1 ≤ e) (hem : e ≤ m)
    (he_ub : 2 * e ≤ v * (v - 1))
    (hslack : 10 * (m : ℝ) * (v : ℝ) * Real.log (2 * v : ℝ) ≤ (e : ℝ) ^ 2) :
    schroderT v * (20 * m) * (40 * m + 1) ^ (v - 2) * (m.choose e * 20 ^ e) < (20 * m).choose e := by
  have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
  have he_pos : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  -- Force `v ≥ 109` automatically from `10 * e * v * ln(2v) ≤ 10 * m * v * ln(2v) ≤ e^2` and `2e ≤ v(v-1)`!
  have h2e_ge : 20 * (v : ℝ) * Real.log (2 * v : ℝ) ≤ 2 * (e : ℝ) := by
    have h1 : 10 * (e : ℝ) * (v : ℝ) * Real.log (2 * v : ℝ) ≤ (e : ℝ) ^ 2 := by
      have hem_r : (e : ℝ) ≤ m := by exact_mod_cast hem
      have hv2 : (2 : ℝ) ≤ v := by exact_mod_cast hv
      have hl_nn : 0 ≤ Real.log (2 * v : ℝ) := Real.log_nonneg (by linarith)
      nlinarith
    nlinarith
  have hv_minus_1 : 20 * Real.log (2 * v : ℝ) ≤ (v : ℝ) - 1 := by
    have hub_r : (2 : ℝ) * (e : ℝ) ≤ (v : ℝ) * ((v : ℝ) - 1) := by
      have h := (Nat.cast_le (α := ℝ)).mpr he_ub
      push_cast [Nat.cast_sub (by omega : 1 ≤ v)] at h
      exact h
    nlinarith
  have hv_ge_109 : 109 ≤ v := by
    by_contra hlt; push Not at hlt
    -- Check `v ≤ 108` contradicts `20 * log(2v) ≤ v - 1` by splitting at `v = 100, 50, 10`
    have hlog2 : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hbad : (v : ℝ) - 1 < 20 * Real.log (2 * v : ℝ) := by
      by_cases h1 : v ≤ 50
      · have hlv : Real.log 2 ≤ Real.log (2 * v : ℝ) :=
          Real.log_le_log (by norm_num) (by linarith [show (2 : ℝ) ≤ v by exact_mod_cast hv])
        by_cases h2 : v ≤ 14
        · have hv_r : (v : ℝ) ≤ 14 := by exact_mod_cast h2
          linarith
        · have h15 : (15 : ℝ) ≤ v := by exact_mod_cast (by omega : 15 ≤ v)
          have h30 : (3 : ℝ) ≤ Real.log (2 * v : ℝ) := by
            have : Real.log 30 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
            have he3 : Real.exp 3 ≤ 30 := by
              have : Real.exp 1 ≤ 28 / 10 := by linarith [Real.exp_one_lt_d9]
              calc Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
                _ ≤ (28 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le this 3
                _ ≤ 30 := by norm_num
            exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he3).trans this
          have hv_r : (v : ℝ) ≤ 50 := by exact_mod_cast h1
          linarith
      · have h51 : (51 : ℝ) ≤ v := by exact_mod_cast (by omega : 51 ≤ v)
        have h100 : (4 : ℝ) ≤ Real.log (2 * v : ℝ) :=
          log_100_ge_4.trans (Real.log_le_log (by norm_num) (by linarith))
        by_cases h2 : v ≤ 80
        · have hv_r : (v : ℝ) ≤ 80 := by exact_mod_cast h2
          linarith
        · have h81 : (81 : ℝ) ≤ v := by exact_mod_cast (by omega : 81 ≤ v)
          have h5 : (5 : ℝ) ≤ Real.log (2 * v : ℝ) := by
            have : Real.log 162 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
            have he5 : Real.exp 5 ≤ 162 := by
              have : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
              calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
                _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le this 5
                _ ≤ 162 := by norm_num
            exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he5).trans this
          by_cases h3 : v ≤ 100
          · have hv_r : (v : ℝ) ≤ 100 := by exact_mod_cast h3
            linarith
          · have h101 : (101 : ℝ) ≤ v := by exact_mod_cast (by omega : 101 ≤ v)
            have h53 : (53 / 10 : ℝ) ≤ Real.log (2 * v : ℝ) := by
              have : Real.log 202 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
              have he53 : Real.exp (53 / 10 : ℝ) ≤ 202 := by
                have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
                have hb := Real.exp_bound (x := (3 / 10 : ℝ)) (n := 5) (by norm_num) (by decide)
                norm_num [Finset.sum_range_succ, Nat.factorial] at hb
                have hsp : Real.exp (53 / 10 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (3 / 10 : ℝ) := by
                  rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
                rw [hsp]
                calc (Real.exp 1) ^ 5 * Real.exp (3 / 10 : ℝ)
                    ≤ (2719 / 1000 : ℝ) ^ 5 * (1355 / 1000 : ℝ) :=
                      mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 5) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
                  _ ≤ 202 := by norm_num
              exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he53).trans this
            have hv_r : (v : ℝ) ≤ 106 := by
              by_contra h107; push Not at h107
              have hv107 : (107 : ℝ) ≤ v := by
                have : 107 ≤ v := by
                  by_contra hc; push Not at hc
                  have : (v : ℝ) ≤ 106 := by exact_mod_cast (by omega : v ≤ 106)
                  linarith
                exact_mod_cast this
              have h536 : (536 / 100 : ℝ) ≤ Real.log (2 * v : ℝ) := by
                have : Real.log 214 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
                have he536 : Real.exp (536 / 100 : ℝ) ≤ 214 := by
                  have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
                  have hb := Real.exp_bound (x := (36 / 100 : ℝ)) (n := 5) (by norm_num) (by decide)
                  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
                  have hsp : Real.exp (536 / 100 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (36 / 100 : ℝ) := by
                    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
                  rw [hsp]
                  calc (Real.exp 1) ^ 5 * Real.exp (36 / 100 : ℝ)
                      ≤ (2719 / 1000 : ℝ) ^ 5 * (1435 / 1000 : ℝ) :=
                        mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 5) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
                    _ ≤ 214 := by norm_num
                exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he536).trans this
              have hv_r' : (v : ℝ) ≤ 108 := by exact_mod_cast (by omega : v ≤ 108)
              linarith
            linarith
    linarith
  -- Now prove the real ratio `< 1` using `schroderT_real_le`, `factorial_le_pow`, `choose_slack_ratio_le_exp`!
  have hch_pos : (0 : ℝ) < ((20 * m).choose e : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : e ≤ 20 * m)
  suffices hreal : ((schroderT v : ℝ) * (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) *
      (((m.choose e : ℝ) * (20 : ℝ) ^ e) / ((20 * m).choose e : ℝ))) < 1 by
    have hm := mul_lt_mul_of_pos_right hreal hch_pos
    have hL : (schroderT v : ℝ) * (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) *
        (((m.choose e : ℝ) * (20 : ℝ) ^ e) / ((20 * m).choose e : ℝ)) * ((20 * m).choose e : ℝ) =
        (schroderT v : ℝ) * (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) * ((m.choose e : ℝ) * (20 : ℝ) ^ e) := by
      field_simp [hch_pos.ne']
    have : (schroderT v : ℝ) * (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) * ((m.choose e : ℝ) * (20 : ℝ) ^ e) <
        ((20 * m).choose e : ℝ) := by linarith
    exact_mod_cast this
  have h200 : (200 / 77 : ℝ) ≤ Real.exp (956 / 1000 : ℝ) :=
    (Real.log_le_iff_le_exp (by norm_num)).mp log_200_div_77_le
  have hT : (schroderT v : ℝ) ≤ Real.exp ((v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v) := by
    calc (schroderT v : ℝ)
        ≤ (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) := schroderT_real_le (by omega)
      _ ≤ (Real.exp (956 / 1000 : ℝ)) ^ v * ((v : ℝ) ^ v) :=
          mul_le_mul (pow_le_pow_left₀ (by norm_num) h200 v)
            (by exact_mod_cast factorial_le_pow (by omega : 1 ≤ v)) (by positivity) (by positivity)
      _ = Real.exp ((v : ℝ) * (956 / 1000 : ℝ)) * Real.exp ((v : ℝ) * Real.log v) := by
          rw [← Real.exp_nat_mul, ← exp_nat_mul_log hv_pos]
      _ = _ := (Real.exp_add _ _).symm
  -- Upper bound `(20*m) * (40*m+1)^(v-2) ≤ (40*m+1)^v ≤ (2*v^3)^v`!
  have he_ge_5864 : (5864 : ℝ) ≤ (e : ℝ) := by
    have hv109 : (109 : ℝ) ≤ v := by exact_mod_cast hv_ge_109
    have hlog218 : (538 / 100 : ℝ) ≤ Real.log (2 * v : ℝ) := by
      have : Real.log 218 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
      have he538 : Real.exp (538 / 100 : ℝ) ≤ 218 := by
        have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
        have hb := Real.exp_bound (x := (38 / 100 : ℝ)) (n := 5) (by norm_num) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        have hsp : Real.exp (538 / 100 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (38 / 100 : ℝ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        rw [hsp]
        calc (Real.exp 1) ^ 5 * Real.exp (38 / 100 : ℝ)
            ≤ (2719 / 1000 : ℝ) ^ 5 * (1465 / 1000 : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 5) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
          _ ≤ 218 := by norm_num
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he538).trans this
    have hmul_lb : 20 * 109 * (538 / 100 : ℝ) ≤ 20 * (v : ℝ) * Real.log (2 * v : ℝ) := by nlinarith
    linarith [h2e_ge, hmul_lb]
  have hm_ub : (40 * m + 1 : ℝ) ≤ 2 * (v : ℝ) ^ 3 := by
    have hv109 : (109 : ℝ) ≤ v := by exact_mod_cast hv_ge_109
    have hlog218 : (5 : ℝ) ≤ Real.log (2 * v : ℝ) := by
      have : Real.log 200 ≤ Real.log (2 * v : ℝ) := Real.log_le_log (by norm_num) (by linarith)
      have he5 : Real.exp 5 ≤ 200 := by
        have : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        calc Real.exp 5 = (Real.exp 1) ^ 5 := by rw [← Real.exp_nat_mul]; norm_num
          _ ≤ (272 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ (Real.exp_pos 1).le this 5
          _ ≤ 200 := by norm_num
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he5).trans this
    have hub_r : (2 : ℝ) * (e : ℝ) ≤ (v : ℝ) ^ 2 := by
      have h := (Nat.cast_le (α := ℝ)).mpr he_ub
      push_cast [Nat.cast_sub (by omega : 1 ≤ v)] at h
      nlinarith
    have hm_le : 50 * (m : ℝ) * (v : ℝ) ≤ (v : ℝ) ^ 4 / 4 := by
      have h1 : 50 * (m : ℝ) * (v : ℝ) ≤ 10 * (m : ℝ) * (v : ℝ) * Real.log (2 * v : ℝ) := by
        have hm_nn : 0 ≤ 10 * (m : ℝ) * (v : ℝ) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hlog218 hm_nn]
      have h2 : (e : ℝ) ^ 2 ≤ (v : ℝ) ^ 4 / 4 := by nlinarith
      linarith [h1, hslack, h2]
    nlinarith
  have hmid : (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) ≤ Real.exp ((v : ℝ) * (Real.log 2 + 3 * Real.log v)) := by
    calc (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2)
        ≤ (40 * m + 1 : ℝ) ^ 2 * (40 * m + 1 : ℝ) ^ (v - 2) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
      _ = (40 * m + 1 : ℝ) ^ v := by rw [← pow_add]; congr 1; omega
      _ ≤ (2 * (v : ℝ) ^ 3) ^ v := pow_le_pow_left₀ (by positivity) hm_ub v
      _ = (Real.exp (Real.log (2 * (v : ℝ) ^ 3))) ^ v := by rw [Real.exp_log (by positivity)]
      _ = Real.exp ((v : ℝ) * (Real.log 2 + 3 * Real.log v)) := by
          rw [← Real.exp_nat_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          push_cast; ring_nf
  have hprob := choose_slack_ratio_le_exp (r := 20) (m := m) (e := e) (by decide) he hem
  -- Show total exponent `< 0`!
  have hexp_neg :
      ((v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v) +
      ((v : ℝ) * (Real.log 2 + 3 * Real.log v)) +
      (-(((20 - 1 : ℕ) : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (2 * (20 : ℝ) * (m : ℝ))) < 0 := by
    have hv109 : (109 : ℝ) ≤ v := by exact_mod_cast hv_ge_109
    have hlog2_lo : (693 / 1000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 ≤ (694 / 1000 : ℝ) := by linarith [Real.log_two_lt_d9]
    have he_ratio : (5863 / 5864 : ℝ) * (e : ℝ) ≤ (e : ℝ) - 1 := by linarith [he_ge_5864]
    have hneg_lb : (19 / 4 * (5863 / 5864 : ℝ)) * (v : ℝ) * Real.log (2 * v : ℝ) ≤
        ((19 : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (40 * (m : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 40 * (m : ℝ))]
      have h1 : 19 * (5863 / 5864 : ℝ) * (e : ℝ) ^ 2 ≤ 19 * (e : ℝ) * ((e : ℝ) - 1) := by nlinarith
      nlinarith [hslack, h1]
    have hlog_split : Real.log (2 * v : ℝ) = Real.log 2 + Real.log v := Real.log_mul (by norm_num) hv_pos.ne'
    have hlogv_lo : (468 / 100 : ℝ) ≤ Real.log v := by
      have : Real.log 109 ≤ Real.log v := Real.log_le_log (by norm_num) hv109
      have he468 : Real.exp (468 / 100 : ℝ) ≤ 109 := by
        have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
        have hb := Real.exp_bound (x := (68 / 100 : ℝ)) (n := 6) (by norm_num) (by decide)
        norm_num [Finset.sum_range_succ, Nat.factorial] at hb
        have hsp : Real.exp (468 / 100 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (68 / 100 : ℝ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
        rw [hsp]
        calc (Real.exp 1) ^ 4 * Real.exp (68 / 100 : ℝ)
            ≤ (2719 / 1000 : ℝ) ^ 4 * (1975 / 1000 : ℝ) :=
              mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 4) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
          _ ≤ 109 := by norm_num
      exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he468).trans this
    have hnorm : ((20 - 1 : ℕ) : ℝ) = 19 := by norm_num
    rw [hnorm]
    have h40 : 2 * (20 : ℝ) * (m : ℝ) = 40 * (m : ℝ) := by ring
    rw [h40]
    have hper_v : (956 / 1000 : ℝ) + (Real.log 2 + 4 * Real.log v) -
        (19 / 4 * (5863 / 5864 : ℝ)) * (Real.log 2 + Real.log v) < 0 := by
      have h1 := mul_le_mul_of_nonneg_left hlogv_lo (by norm_num : (0 : ℝ) ≤ 19 / 4 * (5863 / 5864) - 4)
      linarith [h1, hlog2_lo, hlog2_hi]
    have hmul_v := mul_lt_mul_of_pos_right hper_v hv_pos
    rw [hlog_split] at hneg_lb
    rw [neg_div]
    linarith [hneg_lb, hmul_v]
  calc (schroderT v : ℝ) * (20 * m : ℝ) * (40 * m + 1 : ℝ) ^ (v - 2) *
          (((m.choose e : ℝ) * (20 : ℝ) ^ e) / ((20 * m).choose e : ℝ))
      ≤ Real.exp ((v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v) *
          Real.exp ((v : ℝ) * (Real.log 2 + 3 * Real.log v)) *
          Real.exp (-(((20 - 1 : ℕ) : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (2 * (20 : ℝ) * (m : ℝ))) := by
            have h1 := mul_le_mul hT hmid (by positivity) (by positivity)
            have h2 := mul_le_mul h1 hprob (by positivity) (by positivity)
            linarith
    _ = Real.exp (((v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v) +
          ((v : ℝ) * (Real.log 2 + 3 * Real.log v)) +
          (-(((20 - 1 : ℕ) : ℝ) * (e : ℝ) * ((e : ℝ) - 1)) / (2 * (20 : ℝ) * (m : ℝ)))) := by
            rw [← Real.exp_add, ← Real.exp_add]
    _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
    _ = 1 := Real.exp_zero

/-! ### 3. Gap-Free Log-Degree Universal Disproof (`e ≥ 4 * v * log v`, ALL `v ≥ 100`) -/

/-- **Gap-Free Log-Degree Universal Disproof (ZERO 2-percolation, ZERO min-degree!):**
Every finite simple graph `H` on `v ≥ 100` vertices with `e(H) ≥ 4 * v * log v` fails Erdős #811! -/
theorem not_hasBalancedRainbowProperty_of_log_degree_4 {v : ℕ} (hv : 100 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : 4 * (v : ℝ) * Real.log v ≤ (H.edgeFinset.card : ℝ)) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let m₀ : ℕ := Nat.ceil (4 * (v : ℝ) * Real.log v)
  have hm₀_le_m : m₀ ≤ m := Nat.ceil_le.mpr hE
  have hv_r : (100 : ℝ) ≤ v := by exact_mod_cast hv
  have hlogv_ge_4 : (46 / 10 : ℝ) ≤ Real.log v :=
    log_100_ge_46.trans (Real.log_le_log (by norm_num) hv_r)
  have hm₀_ge_r : 4 * (v : ℝ) * Real.log v ≤ (m₀ : ℝ) := Nat.le_ceil _
  have hm₀_lt_r : (m₀ : ℝ) < 4 * (v : ℝ) * Real.log v + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm₀_ge_4v : 4 * (v - 1) ≤ m₀ := by
    have : 4 * (v : ℝ) ≤ (m₀ : ℝ) := by nlinarith
    have : 4 * v ≤ m₀ := by exact_mod_cast this
    omega
  have hm₀_ge_100 : 100 ≤ m₀ := by omega
  have hm_pos : 1 ≤ m := by omega
  have hp6_100 : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * 100 + j) / (6 * 100 + j)) ≤ 1 / 2 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp6_m₀ : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * m₀ + j) / (6 * m₀ + j)) ≤ 1 / 2 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 6) hm₀_ge_100).trans hp6_100
  have hbase_real : ((schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
      ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ))) < 1 := by
    have haux := phiQR_upper_log_aux (v := v) (m := m₀) (r := 6) (by decide) (by omega) (by omega)
    have haux' : (schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
        ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ)) ≤
        (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (12 * m₀ + 1 : ℝ) ^ v * (5 / 6 : ℝ) ^ (5 * m₀) := by
      convert haux using 1 <;> norm_num
    have hm₀_ub : (12 * m₀ + 1 : ℝ) ≤ 5 * (v : ℝ) ^ 2 := by
      have hlv := log_le_div_10 hv_r
      nlinarith [hm₀_lt_r, hv_r, hlv]
    have h200 : (200 / 77 : ℝ) ≤ Real.exp (956 / 1000 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_200_div_77_le
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-(1823 / 10000 : ℝ)) := by
      have h := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 6 / 5)).mp log_6_div_5_ge
      rw [Real.exp_neg, show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos _) h
    have hexp_neg :
        (v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v +
        (v : ℝ) * (Real.log 5 + 2 * Real.log v) - 5 * (m₀ : ℝ) * (1823 / 10000 : ℝ) < 0 := by
      have hlog5 : Real.log (5 : ℝ) ≤ 17 / 10 := by
        rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 5)]
        have h := Real.sum_le_exp_of_nonneg (x := (17 / 10 : ℝ)) (by norm_num) 6
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have hper : (956 / 1000 : ℝ) + Real.log 5 + (3 - 20 * (1823 / 10000)) * Real.log v < 0 := by
        nlinarith [hlog5, hlogv_ge_4]
      have hmul := mul_lt_mul_of_pos_right hper (by linarith : (0 : ℝ) < v)
      nlinarith [hm₀_ge_r, hmul]
    have hfac_r : (v.factorial : ℝ) ≤ (v : ℝ) ^ v := by
      have := (Nat.cast_le (α := ℝ)).mpr (factorial_le_pow (by omega : 1 ≤ v))
      simpa using this
    calc (schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
            ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ))
        ≤ (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (12 * m₀ + 1 : ℝ) ^ v *
            ((5 / 6 : ℝ)) ^ (5 * m₀) := haux'
      _ ≤ (Real.exp (956 / 1000 : ℝ)) ^ v * ((v : ℝ) ^ v) * (5 * (v : ℝ) ^ 2) ^ v *
            (Real.exp (-(1823 / 10000 : ℝ))) ^ (5 * m₀) := by
              have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h200 v) hfac_r (by positivity) (by positivity)
              have h2 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hm₀_ub v) (by positivity) (by positivity)
              exact mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) h56 (5 * m₀)) (by positivity) (by positivity)
      _ = Real.exp ((v : ℝ) * (956 / 1000 : ℝ) + (v : ℝ) * Real.log v +
            (v : ℝ) * (Real.log 5 + 2 * Real.log v) - 5 * (m₀ : ℝ) * (1823 / 10000 : ℝ)) := by
              rw [← Real.exp_nat_mul, ← exp_nat_mul_log (by linarith : (0 : ℝ) < v),
                  ← Real.exp_nat_mul,
                  show (5 * (v : ℝ) ^ 2) ^ v = Real.exp ((v : ℝ) * (Real.log 5 + 2 * Real.log v)) by
                    conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < 5 * (v : ℝ) ^ 2)]
                    rw [← Real.exp_nat_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
                    push_cast; ring_nf]
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hbase_q : phiQR (schroderT v : ℚ) v m₀ 6 < 1 := by
    have hq_r : ((phiQR (schroderT v : ℚ) v m₀ 6 : ℚ) : ℝ) < 1 := by
      unfold phiQR; push_cast; convert hbase_real using 1; ring
    exact_mod_cast hq_r
  have hm_q : phiQR (schroderT v : ℚ) v m 6 < 1 :=
    (phiQR_antitone_m (Nat.cast_nonneg _) (by decide : 2 ≤ 6) (by omega) hm₀_ge_4v hm₀_le_m hp6_m₀).trans_lt hbase_q
  have hbound : schroderT v * (6 * m) * (2 * 6 * m + 1) ^ (v - 2) * 6 ^ m < (6 * m).choose m := by
    have hrm_pos : (0 : ℚ) < ((6 * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 6 * m)
    unfold phiQR at hm_q
    have hm_mul := mul_lt_mul_of_pos_right hm_q hrm_pos
    have hL : (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
        (((6 : ℕ) : ℚ) ^ m / ((6 * m).choose m : ℚ)) * ((6 * m).choose m : ℚ) =
        (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) * ((6 : ℕ) : ℚ) ^ m := by
      field_simp [hrm_pos.ne']
    have hfin : (schroderT v : ℚ) * (6 * m : ℚ) * (2 * 6 * m + 1 : ℚ) ^ (v - 2) * (6 : ℚ) ^ m <
        ((6 * m).choose m : ℚ) := by
      calc _ = (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
                (((6 : ℕ) : ℚ) ^ m / ((6 * m).choose m : ℚ)) * ((6 * m).choose m : ℚ) := by rw [hL]; norm_num
        _ < 1 * ((6 * m).choose m : ℚ) := hm_mul
        _ = _ := one_mul _
    exact_mod_cast hfin
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos hbound

theorem fc_not_hasBalancedRainbowProperty_of_log_degree_4 {v : ℕ} (hv : 100 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : 4 * (v : ℝ) * Real.log v ≤ (H.edgeFinset.card : ℝ)) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_log_degree_4 hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by
      have hv_r : (100 : ℝ) ≤ v := by exact_mod_cast hv
      have hlv : (4 : ℝ) ≤ Real.log v := log_100_ge_4.trans (Real.log_le_log (by norm_num) hv_r)
      have h1 : (4 * 100 * 4 : ℝ) ≤ 4 * (v : ℝ) * Real.log v := by nlinarith
      have : (1 : ℝ) ≤ (H.edgeFinset.card : ℝ) := by linarith
      exact_mod_cast this)).mpr h)

/-! ### 4. Sparse-Density Universal Disproofs (One-Shot Closed Form, ZERO `decide`!) -/

/-- Monotonicity helper: `A * log v - B * v` is decreasing for `v ≥ v₀` once `A ≤ B * v₀`. -/
private lemma lin_sub_log_antitone {A B v₀ v : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) (hv₀ : 0 < v₀) (hv : v₀ ≤ v)
    (hslope : A ≤ B * v₀) :
    A * Real.log v - B * v ≤ A * Real.log v₀ - B * v₀ := by
  have hlog_step : Real.log v - Real.log v₀ ≤ (v - v₀) / v₀ := by
    rw [← Real.log_div (by linarith) hv₀.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < v) hv₀)
    have : v / v₀ - 1 = (v - v₀) / v₀ := by field_simp [hv₀.ne']
    linarith
  have h1 : A * (Real.log v - Real.log v₀) ≤ A * ((v - v₀) / v₀) :=
    mul_le_mul_of_nonneg_left hlog_step hA
  have h2 : A * ((v - v₀) / v₀) ≤ B * (v - v₀) := by
    rw [← mul_div_assoc, div_le_iff₀ hv₀]
    nlinarith [mul_le_mul_of_nonneg_right hslope (sub_nonneg.mpr hv)]
  linarith

/-- **Density-`1/4` Universal Disproof (`e ≥ ⌈C(v,2)/4⌉`, ALL `v ≥ 135`)** — one-shot, ZERO `decide`! -/
theorem not_hasBalancedRainbowProperty_of_density_quarter {v : ℕ} (hv : 135 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 8 * H.edgeFinset.card) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let m₀ : ℕ := (v * (v - 1) + 7) / 8
  have hm₀_le_m : m₀ ≤ m := by dsimp [m₀]; omega
  have hm₀_ge_r : (v : ℝ) * ((v : ℝ) - 1) / 8 ≤ (m₀ : ℝ) := by
    have hnat : v * (v - 1) ≤ 8 * m₀ := by dsimp [m₀]; omega
    have hr : (v : ℝ) * ((v - 1 : ℕ) : ℝ) ≤ 8 * (m₀ : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
  have hm₀_le_r : (m₀ : ℝ) ≤ (v : ℝ) * ((v : ℝ) - 1) / 8 + 1 := by
    have hnat : 8 * m₀ ≤ v * (v - 1) + 7 := by dsimp [m₀]; omega
    have hr : 8 * (m₀ : ℝ) ≤ (v : ℝ) * ((v - 1 : ℕ) : ℝ) + 7 := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
  have hv_r : (135 : ℝ) ≤ v := by exact_mod_cast hv
  have hm₀_ge_4v : 4 * (v - 1) ≤ m₀ := by
    have : 4 * (v - 1) * 8 ≤ v * (v - 1) := by nlinarith
    dsimp [m₀]; omega
  have hm₀_ge_100 : 100 ≤ m₀ := by omega
  have hm_pos : 1 ≤ m := by omega
  have hp6_100 : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * 100 + j) / (6 * 100 + j)) ≤ 1 / 2 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp6_m₀ : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * m₀ + j) / (6 * m₀ + j)) ≤ 1 / 2 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 6) hm₀_ge_100).trans hp6_100
  have hbase_real : ((schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
      ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ))) < 1 := by
    have haux := phiQR_upper_log_aux (v := v) (m := m₀) (r := 6) (by decide) (by omega) (by omega)
    have hfac := factorial_le_exp_mul (by omega : 1 ≤ v)
    have h12m : (12 * m₀ + 1 : ℝ) ≤ (8 / 5 : ℝ) * (v : ℝ) ^ 2 := by nlinarith [hm₀_le_r, hv_r]
    have h200 : (200 / 77 : ℝ) ≤ Real.exp (956 / 1000 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_200_div_77_le
    have h56 : (5 / 6 : ℝ) ≤ Real.exp (-(1823 / 10000 : ℝ)) := by
      have h := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 6 / 5)).mp log_6_div_5_ge
      rw [Real.exp_neg, show (5 / 6 : ℝ) = (6 / 5 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos _) h
    have hexp_neg :
        (v : ℝ) * (956 / 1000 : ℝ) + (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) +
        (v : ℝ) * (Real.log (8 / 5 : ℝ) + 2 * Real.log v) - 5 * (m₀ : ℝ) * (1823 / 10000 : ℝ) < 0 := by
      have hdiv_v : (1 + Real.log v) / (v : ℝ) ≤ (1 + Real.log 135) / 135 := by
        have hlog135 : (49 / 10 : ℝ) ≤ Real.log 135 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
          have hb := Real.exp_bound (x := (9 / 10 : ℝ)) (n := 8) (by norm_num) (by decide)
          norm_num [Finset.sum_range_succ, Nat.factorial] at hb
          have hsp : Real.exp (49 / 10 : ℝ) = (Real.exp 1) ^ 4 * Real.exp (9 / 10 : ℝ) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
          rw [hsp]
          calc (Real.exp 1) ^ 4 * Real.exp (9 / 10 : ℝ)
              ≤ (2719 / 1000 : ℝ) ^ 4 * (2462 / 1000 : ℝ) :=
                mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 4) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
            _ ≤ 135 := by norm_num
        have hlv_le : Real.log v ≤ Real.log 135 + (v - 135) / 135 := by
          have : Real.log (v / 135) ≤ v / 135 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at this; linarith
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [hlv_le, hlog135, hv_r]
      have hlog85 : Real.log (8 / 5 : ℝ) ≤ 471 / 1000 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have h := Real.sum_le_exp_of_nonneg (x := (471 / 1000 : ℝ)) (by norm_num) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith
      have hlin_v := lin_sub_log_antitone (A := 3) (B := 5 / 8 * (1823 / 10000)) (v₀ := 135) (v := v)
        (by norm_num) (by norm_num) (by norm_num) hv_r (by norm_num)
      have hm_sub : 5 / 8 * (1823 / 10000 : ℝ) * ((v : ℝ) - 1) * (v : ℝ) ≤ 5 * (m₀ : ℝ) * (1823 / 10000 : ℝ) := by
        nlinarith [hm₀_ge_r]
      have hper_v :
          (956 / 1000 : ℝ) - 1 + (1 + Real.log 135) / 135 + (471 / 1000 : ℝ) +
          (3 * Real.log 135 - 5 / 8 * (1823 / 10000 : ℝ) * 135) + 5 / 8 * (1823 / 10000 : ℝ) < 0 := by
        linarith [log_135_le_492]
      have h1' : (1 + Real.log v) ≤ (1 + Real.log 135) / 135 * (v : ℝ) := by
        rwa [div_le_iff₀ (by linarith : (0 : ℝ) < v)] at hdiv_v
      nlinarith [h1', hlog85, hlin_v, hm_sub, hper_v, hv_r]
    have haux' : (schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
        ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ)) ≤
        (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (12 * m₀ + 1 : ℝ) ^ v * (5 / 6 : ℝ) ^ (5 * m₀) := by
      convert haux using 1 <;> norm_num
    calc (schroderT v : ℝ) * (6 * m₀ : ℝ) * (12 * m₀ + 1 : ℝ) ^ (v - 2) *
            ((6 : ℝ) ^ m₀ / ((6 * m₀).choose m₀ : ℝ))
        ≤ (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (12 * m₀ + 1 : ℝ) ^ v *
            ((5 / 6 : ℝ)) ^ (5 * m₀) := haux'
      _ ≤ (Real.exp (956 / 1000 : ℝ)) ^ v * (Real.exp 1 * (v : ℝ) * ((v : ℝ) / Real.exp 1) ^ v) *
            ((8 / 5 : ℝ) * (v : ℝ) ^ 2) ^ v * (Real.exp (-(1823 / 10000 : ℝ))) ^ (5 * m₀) := by
              have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h200 v) hfac (by positivity) (by positivity)
              have h2 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h12m v) (by positivity) (by positivity)
              exact mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) h56 (5 * m₀)) (by positivity) (by positivity)
      _ = Real.exp ((v : ℝ) * (956 / 1000 : ℝ) + (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) +
            (v : ℝ) * (Real.log (8 / 5 : ℝ) + 2 * Real.log v) - 5 * (m₀ : ℝ) * (1823 / 10000 : ℝ)) := by
              have hE1 : Real.exp 1 * (v : ℝ) * ((v : ℝ) / Real.exp 1) ^ v =
                  Real.exp (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) := by
                have hq : ((v : ℝ) / Real.exp 1) ^ v = Real.exp ((v : ℝ) * Real.log v - (v : ℝ)) := by
                  rw [div_pow, ← exp_nat_mul_log (by linarith : (0 : ℝ) < v), ← Real.exp_nat_mul, ← Real.exp_sub]
                  congr 1; ring
                have hv_exp : (v : ℝ) = Real.exp (Real.log v) := (Real.exp_log (by linarith)).symm
                rw [hq]
                calc Real.exp 1 * (v : ℝ) * Real.exp ((v : ℝ) * Real.log v - (v : ℝ))
                    = Real.exp 1 * Real.exp (Real.log v) * Real.exp ((v : ℝ) * Real.log v - (v : ℝ)) := by rw [← hv_exp]
                  _ = Real.exp (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) := by
                      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              have hE2 : ((8 / 5 : ℝ) * (v : ℝ) ^ 2) ^ v =
                  Real.exp ((v : ℝ) * (Real.log (8 / 5 : ℝ) + 2 * Real.log v)) := by
                conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < (8 / 5 : ℝ) * (v : ℝ) ^ 2)]
                rw [← Real.exp_nat_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
                push_cast; ring_nf
              rw [← Real.exp_nat_mul, hE1, hE2, ← Real.exp_nat_mul,
                  ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; push_cast; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hbase_q : phiQR (schroderT v : ℚ) v m₀ 6 < 1 := by
    have hq_r : ((phiQR (schroderT v : ℚ) v m₀ 6 : ℚ) : ℝ) < 1 := by
      unfold phiQR; push_cast; convert hbase_real using 1; ring
    exact_mod_cast hq_r
  have hm_q : phiQR (schroderT v : ℚ) v m 6 < 1 :=
    (phiQR_antitone_m (Nat.cast_nonneg _) (by decide : 2 ≤ 6) (by omega) hm₀_ge_4v hm₀_le_m hp6_m₀).trans_lt hbase_q
  have hbound : schroderT v * (6 * m) * (2 * 6 * m + 1) ^ (v - 2) * 6 ^ m < (6 * m).choose m := by
    have hrm_pos : (0 : ℚ) < ((6 * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 6 * m)
    unfold phiQR at hm_q
    have hm_mul := mul_lt_mul_of_pos_right hm_q hrm_pos
    have hL : (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
        (((6 : ℕ) : ℚ) ^ m / ((6 * m).choose m : ℚ)) * ((6 * m).choose m : ℚ) =
        (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) * ((6 : ℕ) : ℚ) ^ m := by
      field_simp [hrm_pos.ne']
    have hfin : (schroderT v : ℚ) * (6 * m : ℚ) * (2 * 6 * m + 1 : ℚ) ^ (v - 2) * (6 : ℚ) ^ m <
        ((6 * m).choose m : ℚ) := by
      calc _ = (schroderT v : ℚ) * ((6 : ℕ) * m : ℚ) * (2 * (6 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
                (((6 : ℕ) : ℚ) ^ m / ((6 * m).choose m : ℚ)) * ((6 * m).choose m : ℚ) := by rw [hL]; norm_num
        _ < 1 * ((6 * m).choose m : ℚ) := hm_mul
        _ = _ := one_mul _
    exact_mod_cast hfin
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos hbound

theorem fc_not_hasBalancedRainbowProperty_of_density_quarter {v : ℕ} (hv : 135 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 8 * H.edgeFinset.card) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_density_quarter hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by
      have : 135 * 134 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega); omega)).mpr h)

/-- **Density-`1/10` Universal Disproof (`e ≥ ⌈C(v,2)/10⌉`, ALL `v ≥ 380`)** — one-shot, ZERO `decide`! -/
theorem not_hasBalancedRainbowProperty_of_density_tenth {v : ℕ} (hv : 380 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 20 * H.edgeFinset.card) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let m₀ : ℕ := (v * (v - 1) + 19) / 20
  have hm₀_le_m : m₀ ≤ m := by dsimp [m₀]; omega
  have hm₀_ge_r : (v : ℝ) * ((v : ℝ) - 1) / 20 ≤ (m₀ : ℝ) := by
    have hnat : v * (v - 1) ≤ 20 * m₀ := by dsimp [m₀]; omega
    have hr : (v : ℝ) * ((v - 1 : ℕ) : ℝ) ≤ 20 * (m₀ : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
  have hm₀_le_r : (m₀ : ℝ) ≤ (v : ℝ) * ((v : ℝ) - 1) / 20 + 1 := by
    have hnat : 20 * m₀ ≤ v * (v - 1) + 19 := by dsimp [m₀]; omega
    have hr : 20 * (m₀ : ℝ) ≤ (v : ℝ) * ((v - 1 : ℕ) : ℝ) + 19 := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
  have hv_r : (380 : ℝ) ≤ v := by exact_mod_cast hv
  have hm₀_ge_4v : 4 * (v - 1) ≤ m₀ := by
    have : 4 * (v - 1) * 20 ≤ v * (v - 1) := by nlinarith
    dsimp [m₀]; omega
  have hm₀_ge_100 : 100 ≤ m₀ := by omega
  have hm_pos : 1 ≤ m := by omega
  have hp8_100 : (∏ j ∈ Finset.Ico (1 : ℕ) 8, ((8 - 1 : ℚ) * 100 + j) / (8 * 100 + j)) ≤ 1 / 2 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp8_m₀ : (∏ j ∈ Finset.Ico (1 : ℕ) 8, ((8 - 1 : ℚ) * m₀ + j) / (8 * m₀ + j)) ≤ 1 / 2 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 8) hm₀_ge_100).trans hp8_100
  have hbase_real : ((schroderT v : ℝ) * (8 * m₀ : ℝ) * (16 * m₀ + 1 : ℝ) ^ (v - 2) *
      ((8 : ℝ) ^ m₀ / ((8 * m₀).choose m₀ : ℝ))) < 1 := by
    have haux := phiQR_upper_log_aux (v := v) (m := m₀) (r := 8) (by decide) (by omega) (by omega)
    have hfac := factorial_le_exp_mul (by omega : 1 ≤ v)
    have h16m : (16 * m₀ + 1 : ℝ) ≤ (9 / 10 : ℝ) * (v : ℝ) ^ 2 := by nlinarith [hm₀_le_r, hv_r]
    have h200 : (200 / 77 : ℝ) ≤ Real.exp (956 / 1000 : ℝ) :=
      (Real.log_le_iff_le_exp (by norm_num)).mp log_200_div_77_le
    have h78 : (7 / 8 : ℝ) ≤ Real.exp (-(1335 / 10000 : ℝ)) := by
      have h := (Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 8 / 7)).mp log_8_div_7_ge
      rw [Real.exp_neg, show (7 / 8 : ℝ) = (8 / 7 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (Real.exp_pos _) h
    have hexp_neg :
        (v : ℝ) * (956 / 1000 : ℝ) + (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) +
        (v : ℝ) * (Real.log (9 / 10 : ℝ) + 2 * Real.log v) - 7 * (m₀ : ℝ) * (1335 / 10000 : ℝ) < 0 := by
      have hdiv_v : (1 + Real.log v) / (v : ℝ) ≤ (1 + Real.log 380) / 380 := by
        have hlog380 : (59 / 10 : ℝ) ≤ Real.log 380 := by
          rw [Real.le_log_iff_exp_le (by norm_num)]
          have ha : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
          have hb := Real.exp_bound (x := (9 / 10 : ℝ)) (n := 7) (by norm_num) (by decide)
          norm_num [Finset.sum_range_succ, Nat.factorial] at hb
          have hsp : Real.exp (59 / 10 : ℝ) = (Real.exp 1) ^ 5 * Real.exp (9 / 10 : ℝ) := by
            rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
          rw [hsp]
          calc (Real.exp 1) ^ 5 * Real.exp (9 / 10 : ℝ)
              ≤ (2719 / 1000 : ℝ) ^ 5 * (2462 / 1000 : ℝ) :=
                mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le ha 5) (by linarith [(abs_le.mp hb).2]) (Real.exp_pos _).le (by positivity)
            _ ≤ 380 := by norm_num
        have hlv_le : Real.log v ≤ Real.log 380 + (v - 380) / 380 := by
          have : Real.log (v / 380) ≤ v / 380 - 1 := Real.log_le_sub_one_of_pos (by linarith)
          rw [Real.log_div (by linarith) (by norm_num)] at this; linarith
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        nlinarith [hlv_le, hlog380, hv_r]
      have hlog910 : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10); linarith
      have hlin_v := lin_sub_log_antitone (A := 3) (B := 7 / 20 * (1335 / 10000)) (v₀ := 380) (v := v)
        (by norm_num) (by norm_num) (by norm_num) hv_r (by norm_num)
      have hm_sub : 7 / 20 * (1335 / 10000 : ℝ) * ((v : ℝ) - 1) * (v : ℝ) ≤ 7 * (m₀ : ℝ) * (1335 / 10000 : ℝ) := by
        nlinarith [hm₀_ge_r]
      have hper_v :
          (956 / 1000 : ℝ) - 1 + (1 + Real.log 380) / 380 - (1 / 10 : ℝ) +
          (3 * Real.log 380 - 7 / 20 * (1335 / 10000 : ℝ) * 380) + 7 / 20 * (1335 / 10000 : ℝ) < 0 := by
        linarith [log_380_le_5941]
      have h1' : (1 + Real.log v) ≤ (1 + Real.log 380) / 380 * (v : ℝ) := by
        rwa [div_le_iff₀ (by linarith : (0 : ℝ) < v)] at hdiv_v
      nlinarith [h1', hlog910, hlin_v, hm_sub, hper_v, hv_r]
    have haux' : (schroderT v : ℝ) * (8 * m₀ : ℝ) * (16 * m₀ + 1 : ℝ) ^ (v - 2) *
        ((8 : ℝ) ^ m₀ / ((8 * m₀).choose m₀ : ℝ)) ≤
        (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (16 * m₀ + 1 : ℝ) ^ v * (7 / 8 : ℝ) ^ (7 * m₀) := by
      convert haux using 1 <;> norm_num
    calc (schroderT v : ℝ) * (8 * m₀ : ℝ) * (16 * m₀ + 1 : ℝ) ^ (v - 2) *
            ((8 : ℝ) ^ m₀ / ((8 * m₀).choose m₀ : ℝ))
        ≤ (200 / 77 : ℝ) ^ v * (v.factorial : ℝ) * (16 * m₀ + 1 : ℝ) ^ v *
            ((7 / 8 : ℝ)) ^ (7 * m₀) := haux'
      _ ≤ (Real.exp (956 / 1000 : ℝ)) ^ v * (Real.exp 1 * (v : ℝ) * ((v : ℝ) / Real.exp 1) ^ v) *
            ((9 / 10 : ℝ) * (v : ℝ) ^ 2) ^ v * (Real.exp (-(1335 / 10000 : ℝ))) ^ (7 * m₀) := by
              have h1 := mul_le_mul (pow_le_pow_left₀ (by norm_num) h200 v) hfac (by positivity) (by positivity)
              have h2 := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h16m v) (by positivity) (by positivity)
              exact mul_le_mul h2 (pow_le_pow_left₀ (by norm_num) h78 (7 * m₀)) (by positivity) (by positivity)
      _ = Real.exp ((v : ℝ) * (956 / 1000 : ℝ) + (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) +
            (v : ℝ) * (Real.log (9 / 10 : ℝ) + 2 * Real.log v) - 7 * (m₀ : ℝ) * (1335 / 10000 : ℝ)) := by
              have hE1 : Real.exp 1 * (v : ℝ) * ((v : ℝ) / Real.exp 1) ^ v =
                  Real.exp (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) := by
                have hq : ((v : ℝ) / Real.exp 1) ^ v = Real.exp ((v : ℝ) * Real.log v - (v : ℝ)) := by
                  rw [div_pow, ← exp_nat_mul_log (by linarith : (0 : ℝ) < v), ← Real.exp_nat_mul, ← Real.exp_sub]
                  congr 1; ring
                have hv_exp : (v : ℝ) = Real.exp (Real.log v) := (Real.exp_log (by linarith)).symm
                rw [hq]
                calc Real.exp 1 * (v : ℝ) * Real.exp ((v : ℝ) * Real.log v - (v : ℝ))
                    = Real.exp 1 * Real.exp (Real.log v) * Real.exp ((v : ℝ) * Real.log v - (v : ℝ)) := by rw [← hv_exp]
                  _ = Real.exp (1 + Real.log v + (v : ℝ) * Real.log v - (v : ℝ)) := by
                      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
              have hE2 : ((9 / 10 : ℝ) * (v : ℝ) ^ 2) ^ v =
                  Real.exp ((v : ℝ) * (Real.log (9 / 10 : ℝ) + 2 * Real.log v)) := by
                conv_lhs => rw [← Real.exp_log (by positivity : (0 : ℝ) < (9 / 10 : ℝ) * (v : ℝ) ^ 2)]
                rw [← Real.exp_nat_mul, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
                push_cast; ring_nf
              rw [← Real.exp_nat_mul, hE1, hE2, ← Real.exp_nat_mul,
                  ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              congr 1; push_cast; ring
      _ < Real.exp 0 := Real.exp_lt_exp.mpr hexp_neg
      _ = 1 := Real.exp_zero
  have hbase_q : phiQR (schroderT v : ℚ) v m₀ 8 < 1 := by
    have hq_r : ((phiQR (schroderT v : ℚ) v m₀ 8 : ℚ) : ℝ) < 1 := by
      unfold phiQR; push_cast; convert hbase_real using 1; ring
    exact_mod_cast hq_r
  have hm_q : phiQR (schroderT v : ℚ) v m 8 < 1 :=
    (phiQR_antitone_m (Nat.cast_nonneg _) (by decide : 2 ≤ 8) (by omega) hm₀_ge_4v hm₀_le_m hp8_m₀).trans_lt hbase_q
  have hbound : schroderT v * (8 * m) * (2 * 8 * m + 1) ^ (v - 2) * 8 ^ m < (8 * m).choose m := by
    have hrm_pos : (0 : ℚ) < ((8 * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 8 * m)
    unfold phiQR at hm_q
    have hm_mul := mul_lt_mul_of_pos_right hm_q hrm_pos
    have hL : (schroderT v : ℚ) * ((8 : ℕ) * m : ℚ) * (2 * (8 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
        (((8 : ℕ) : ℚ) ^ m / ((8 * m).choose m : ℚ)) * ((8 * m).choose m : ℚ) =
        (schroderT v : ℚ) * ((8 : ℕ) * m : ℚ) * (2 * (8 : ℕ) * m + 1 : ℚ) ^ (v - 2) * ((8 : ℕ) : ℚ) ^ m := by
      field_simp [hrm_pos.ne']
    have hfin : (schroderT v : ℚ) * (8 * m : ℚ) * (2 * 8 * m + 1 : ℚ) ^ (v - 2) * (8 : ℚ) ^ m <
        ((8 * m).choose m : ℚ) := by
      calc _ = (schroderT v : ℚ) * ((8 : ℕ) * m : ℚ) * (2 * (8 : ℕ) * m + 1 : ℚ) ^ (v - 2) *
                (((8 : ℕ) : ℚ) ^ m / ((8 * m).choose m : ℚ)) * ((8 * m).choose m : ℚ) := by rw [hL]; norm_num
        _ < 1 * ((8 * m).choose m : ℚ) := hm_mul
        _ = _ := one_mul _
    exact_mod_cast hfin
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos hbound

theorem fc_not_hasBalancedRainbowProperty_of_density_tenth {v : ℕ} (hv : 380 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 20 * H.edgeFinset.card) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_density_tenth hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by
      have : 380 * 379 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega); omega)).mpr h)

/-! ### 5. Full Asymptotic Zero-One Law (Labeled & Unlabeled Graphs) -/

private lemma card_top_edgeFinset (v : ℕ) :
    (⊤ : SimpleGraph (Fin v)).edgeFinset.card = v * (v - 1) / 2 := by
  have hh := (⊤ : SimpleGraph (Fin v)).sum_degrees_eq_twice_card_edges
  have hdg : ∀ u : Fin v, (⊤ : SimpleGraph (Fin v)).degree u = v - 1 := fun u => by
    rw [SimpleGraph.degree, show (⊤ : SimpleGraph (Fin v)).neighborFinset u = Finset.univ.erase u by ext w; simp,
        Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
  simp_rw [hdg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
  exact (Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by linarith [hh])).symm

private lemma card_simpleGraph_eq (v : ℕ) :
    Fintype.card (SimpleGraph (Fin v)) = 2 ^ (v * (v - 1) / 2) := by
  classical
  let topE := (⊤ : SimpleGraph (Fin v)).edgeFinset
  have hbij : Fintype.card (SimpleGraph (Fin v)) = topE.powerset.card := by
    rw [← Fintype.card_coe]
    refine Fintype.card_congr
      { toFun := fun H => ⟨H.edgeFinset, Finset.mem_powerset.mpr fun e he => by
          cases e using Sym2.ind with | _ a b =>
            exact SimpleGraph.mem_edgeFinset.mpr (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he))⟩
        invFun := fun S => SimpleGraph.fromEdgeSet (S.1 : Set (Sym2 (Fin v)))
        left_inv := fun H => by
          ext a b
          simp only [SimpleGraph.fromEdgeSet_adj, Finset.mem_coe, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact ⟨fun h => h.1, fun h => ⟨h, H.ne_of_adj h⟩⟩
        right_inv := fun S => by
          apply Subtype.ext; ext e
          cases e using Sym2.ind with | _ a b =>
            simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
              Finset.mem_coe]
            refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
            have ht := SimpleGraph.mem_edgeFinset.mp (Finset.mem_powerset.mp S.2 h)
            exact ht }
  rw [hbij, Finset.card_powerset, card_top_edgeFinset]

private lemma sum_choose_quarter_le (N : ℕ) :
    3 ^ (N - N / 4) * (∑ k ∈ Finset.range (N / 4 + 1), N.choose k) ≤ 4 ^ N := by
  have h1 : (∑ k ∈ Finset.range (N / 4 + 1), N.choose k) * (3 : ℕ) ^ (N - N / 4) ≤
      ∑ k ∈ Finset.range (N + 1), N.choose k * 3 ^ (N - k) := by
    rw [Finset.sum_mul]
    calc ∑ k ∈ Finset.range (N / 4 + 1), N.choose k * 3 ^ (N - N / 4)
        ≤ ∑ k ∈ Finset.range (N / 4 + 1), N.choose k * 3 ^ (N - k) :=
          Finset.sum_le_sum fun k hk =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 3) (by have := mem_range.mp hk; omega))
      _ ≤ ∑ k ∈ Finset.range (N + 1), N.choose k * 3 ^ (N - k) :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  have hbin : ∑ k ∈ Finset.range (N + 1), N.choose k * 3 ^ (N - k) = 4 ^ N := by
    have := add_pow (1 : ℕ) 3 N
    norm_num at this
    rw [this]
    refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
  linarith

open scoped Classical in
/-- **Quantitative Exponential Tail for Labeled Graphs (ALL `v ≥ 135`)**:
`3 ^ (N - N/4) * |{H on Fin v : HasBalancedRainbowProperty H}| ≤ 4 ^ N` (`N = v(v-1)/2`). -/
theorem card_surviving_labeled_exp_bound {v : ℕ} (hv : 135 ≤ v) :
    let N := v * (v - 1) / 2
    3 ^ (N - N / 4) *
      (Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card ≤ 4 ^ N := by
  intro N
  let topE := (⊤ : SimpleGraph (Fin v)).edgeFinset
  let Surv := Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)
  let Small := (Finset.range (N / 4 + 1)).biUnion fun k => topE.powersetCard k
  have hsub : Surv.image (fun H : SimpleGraph (Fin v) => H.edgeFinset) ⊆ Small := by
    intro S hS
    rcases mem_image.mp hS with ⟨H, hH, rfl⟩
    have hbal := (mem_filter.mp hH).2
    have hlt : 8 * H.edgeFinset.card < v * (v - 1) := by
      by_contra hge; push Not at hge
      exact not_hasBalancedRainbowProperty_of_density_quarter hv H hge hbal
    have hcard_le : H.edgeFinset.card ≤ N / 4 := by omega
    refine mem_biUnion.mpr ⟨H.edgeFinset.card, mem_range.mpr (by omega),
      mem_powersetCard.mpr ⟨fun e he => by
        cases e using Sym2.ind with | _ a b =>
          exact SimpleGraph.mem_edgeFinset.mpr (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)), rfl⟩⟩
  have hinj : Set.InjOn (fun H : SimpleGraph (Fin v) => H.edgeFinset) (Surv : Set (SimpleGraph (Fin v))) := by
    intro H1 _ H2 _ heq
    ext a b
    have := Finset.ext_iff.mp heq s(a, b)
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using this
  have hcard_le : Surv.card ≤ ∑ k ∈ Finset.range (N / 4 + 1), N.choose k := by
    calc Surv.card = (Surv.image (fun H : SimpleGraph (Fin v) => H.edgeFinset)).card :=
            (Finset.card_image_of_injOn hinj).symm
      _ ≤ Small.card := Finset.card_le_card hsub
      _ ≤ ∑ k ∈ Finset.range (N / 4 + 1), (topE.powersetCard k).card := Finset.card_biUnion_le
      _ = ∑ k ∈ Finset.range (N / 4 + 1), N.choose k := by
            refine Finset.sum_congr rfl fun k _ => by rw [Finset.card_powersetCard, card_top_edgeFinset]
  exact (Nat.mul_le_mul_left _ hcard_le).trans (sum_choose_quarter_le N)

open scoped Classical in
/-- **Full Asymptotic Zero-One Law for Labeled Graphs:**
The fraction of labeled graphs on `Fin v` with Erdős #811's balanced rainbow property tends to `0`. -/
theorem tendsto_surviving_labeled_fraction_zero :
    Tendsto
      (fun v : ℕ =>
        ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun v : ℕ => Real.exp (-(v : ℝ))) ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨135, fun v hv => ?_⟩
    set N := v * (v - 1) / 2
    have hnn : 0 ≤ ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hexp := card_surviving_labeled_exp_bound hv
    have hexp_r : (3 : ℝ) ^ (N - N / 4) *
        ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) ≤ (4 : ℝ) ^ N := by
      exact_mod_cast hexp
    have hden : (Fintype.card (SimpleGraph (Fin v)) : ℝ) = (2 : ℝ) ^ N := by
      exact_mod_cast card_simpleGraph_eq v
    rw [hden]
    have h4_clean : (((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
        (2 : ℝ) ^ N) ^ 4 ≤ (16 / 27 : ℝ) ^ N := by
      have h34 : 3 * N ≤ 4 * (N - N / 4) := by omega
      have hpow4 : (3 : ℝ) ^ (3 * N) *
          ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) ^ 4 ≤
          (4 : ℝ) ^ (4 * N) := by
        calc (3 : ℝ) ^ (3 * N) * _
            ≤ (3 : ℝ) ^ (4 * (N - N / 4)) * _ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h34) (by positivity)
          _ = ((3 : ℝ) ^ (N - N / 4) * _) ^ 4 := by rw [mul_pow, ← pow_mul, mul_comm 4]
          _ ≤ ((4 : ℝ) ^ N) ^ 4 := pow_le_pow_left₀ (by positivity) hexp_r 4
          _ = (4 : ℝ) ^ (4 * N) := by rw [← pow_mul, mul_comm]
      rw [div_pow, div_pow, ← pow_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show (27 : ℝ) ^ N = (3 : ℝ) ^ (3 * N) by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul]]
      calc _ = (3 : ℝ) ^ (3 * N) * _ := by ring
        _ ≤ (4 : ℝ) ^ (4 * N) := hpow4
        _ = (16 : ℝ) ^ N * (2 : ℝ) ^ (N * 4) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
                ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
    have h1627_le : (16 / 27 : ℝ) ^ N ≤ (Real.exp (-(v : ℝ))) ^ 4 := by
      have h1 : (16 / 27 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        rw [Real.exp_neg, show (16 / 27 : ℝ) = (27 / 16 : ℝ)⁻¹ by norm_num]
        exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by norm_num)).mp log_27_div_16_ge)
      calc (16 / 27 : ℝ) ^ N
          ≤ (Real.exp (-(1 / 2 : ℝ))) ^ N := pow_le_pow_left₀ (by norm_num) h1 N
        _ = Real.exp (-(N : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-(4 * (v : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hv_r : (135 : ℝ) ≤ v := by exact_mod_cast hv
            have h2N : (v : ℝ) * ((v : ℝ) - 1) - 1 ≤ 2 * (N : ℝ) := by
              have hnat : v * (v - 1) ≤ 2 * N + 1 := by omega
              have hr : (v : ℝ) * ((v - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hnat
              rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
            nlinarith
        _ = (Real.exp (-(v : ℝ))) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow := h4_clean.trans h1627_le
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (Real.exp_pos _).le (by decide : 4 ≠ 0)
    linarith
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

open scoped Classical in
/-- **Full Asymptotic Zero-One Law for Google DeepMind `formal-conjectures` (`811.lean`):**
The fraction of labeled graphs on `Fin v` satisfying `FCHasRainbowProperty` tends to `0`. -/
theorem tendsto_fc_surviving_labeled_fraction_zero :
    Tendsto
      (fun v : ℕ =>
        ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => Erdos811.EndToEnd.FCHasRainbowProperty H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ))
      atTop (nhds 0) := by
  have hlim_add : Tendsto (fun v : ℕ =>
      ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
      (Fintype.card (SimpleGraph (Fin v)) : ℝ) + (1 / 2 : ℝ) ^ v) atTop (nhds 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [add_zero] using tendsto_surviving_labeled_fraction_zero.add h0
  refine squeeze_zero_norm' (a := fun v : ℕ =>
    ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
    (Fintype.card (SimpleGraph (Fin v)) : ℝ) + (1 / 2 : ℝ) ^ v) ?_ hlim_add
  rw [Filter.eventually_atTop]
  refine ⟨3, fun v hv => ?_⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have hsub : Finset.univ.filter (fun H : SimpleGraph (Fin v) => Erdos811.EndToEnd.FCHasRainbowProperty H) ⊆
      insert (⊥ : SimpleGraph (Fin v)) (Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)) := by
    intro H hH
    by_cases he : H.edgeFinset.card = 0
    · have hbot : H = ⊥ := by
        ext a b; simp only [SimpleGraph.bot_adj, iff_false]
        intro hab
        have hmem : s(a, b) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hab
        rw [Finset.card_eq_zero.mp he] at hmem; cases hmem
      exact mem_insert.mpr (Or.inl hbot)
    · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,
        (Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by omega)).mpr (mem_filter.mp hH).2⟩))
  have hcard : (Finset.univ.filter (fun H : SimpleGraph (Fin v) => Erdos811.EndToEnd.FCHasRainbowProperty H)).card ≤
      (Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card + 1 :=
    (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hcard_r : ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => Erdos811.EndToEnd.FCHasRainbowProperty H)).card : ℝ) ≤
      ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) + 1 := by
    exact_mod_cast hcard
  have hden_pos : (0 : ℝ) < (Fintype.card (SimpleGraph (Fin v)) : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨⊥⟩
  have h1_le : (1 : ℝ) / (Fintype.card (SimpleGraph (Fin v)) : ℝ) ≤ (1 / 2 : ℝ) ^ v := by
    rw [card_simpleGraph_eq v, one_div_pow]
    push_cast
    apply one_div_le_one_div_of_le (by positivity)
    apply pow_le_pow_right₀ (by norm_num)
    have h2v : 2 * v ≤ v * (v - 1) := by
      have hvm : 2 ≤ v - 1 := by omega
      calc 2 * v = v * 2 := mul_comm 2 v
        _ ≤ v * (v - 1) := Nat.mul_le_mul_left v hvm
    omega
  calc ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => Erdos811.EndToEnd.FCHasRainbowProperty H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ)
      ≤ (((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) + 1) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ) := div_le_div_of_nonneg_right hcard_r hden_pos.le
    _ = ((Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)).card : ℝ) /
        (Fintype.card (SimpleGraph (Fin v)) : ℝ) + 1 / (Fintype.card (SimpleGraph (Fin v)) : ℝ) := add_div _ _ _
    _ ≤ _ := by linarith [h1_le]

/-! ### 5b. Unlabeled Graphs (`Quotient` by Graph Isomorphism) -/

/-- Graph isomorphism preserves `HasBalancedRainbowProperty`. -/
lemma hasBalancedRainbowProperty_of_iso {v : ℕ} {H₁ H₂ : SimpleGraph (Fin v)}
    [DecidableRel H₁.Adj] [DecidableRel H₂.Adj] (iso : H₁ ≃g H₂)
    (h : HasBalancedRainbowProperty H₁) : HasBalancedRainbowProperty H₂ := by
  rcases h with ⟨t₀, ht₀⟩
  have hcard : H₂.edgeFinset.card = H₁.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map iso.symm e) ?_ ?_ ?_
    · intro e he; cases e using Sym2.ind with | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr ((iso.symm.map_adj_iff).mpr (SimpleGraph.mem_edgeFinset.mp he))
    · intro e1 _ e2 _ heq
      have := congrArg (Sym2.map iso) heq
      simpa [Sym2.map_map] using this
    · intro e he; cases e using Sym2.ind with | _ a b =>
        refine ⟨s(iso a, iso b), SimpleGraph.mem_edgeFinset.mpr ((iso.map_adj_iff).mpr (SimpleGraph.mem_edgeFinset.mp he)), ?_⟩
        simp
  refine ⟨t₀, fun t ht c => ?_⟩
  have h1 : ∀ (m₁ m₂ : ℕ) (he : m₂ = m₁) (c' : BalancedColoring (m₂ * t + 1) m₂ t),
      (∀ c₀ : BalancedColoring (m₁ * t + 1) m₁ t, HasRainbow c₀ H₁) → HasRainbow c' H₂ := by
    intro m₁ m₂ he c' hall; subst he
    rcases hall c' with ⟨f, hf⟩
    refine ⟨iso.symm.toEquiv.toEmbedding.trans f, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
    have hr := hf (iso.symm.map_adj_iff.mpr h1) (iso.symm.map_adj_iff.mpr h2) hc
    have := congrArg (Sym2.map iso) hr
    simpa [Sym2.map_map] using this
  exact h1 _ _ hcard c (ht₀ t ht)

/-- Setoid of graph isomorphism on `SimpleGraph (Fin v)`. -/
def graphIsoSetoid (v : ℕ) : Setoid (SimpleGraph (Fin v)) where
  r H₁ H₂ := Nonempty (H₁ ≃g H₂)
  iseqv :=
    ⟨fun _ => ⟨SimpleGraph.Iso.refl⟩,
     fun ⟨e⟩ => ⟨e.symm⟩,
     fun ⟨e1⟩ ⟨e2⟩ => ⟨e1.trans e2⟩⟩

/-- Unlabeled simple graphs on `v` vertices. -/
abbrev UnlabeledGraph (v : ℕ) : Type := Quotient (graphIsoSetoid v)

noncomputable instance instFintypeUnlabeledGraph (v : ℕ) : Fintype (UnlabeledGraph v) :=
  by classical exact Quotient.fintype (graphIsoSetoid v)

open scoped Classical in
/-- Well-definedness of `HasBalancedRainbowProperty` on unlabeled graphs. -/
def HasBalancedRainbowPropertyUnlabeled {v : ℕ} : UnlabeledGraph v → Prop :=
  Quotient.lift
    (fun H => HasBalancedRainbowProperty H)
    (fun _ _ ⟨iso⟩ => propext
      ⟨hasBalancedRainbowProperty_of_iso iso, hasBalancedRainbowProperty_of_iso iso.symm⟩)

open scoped Classical in
/-- **Quantitative Exponential Tail for Unlabeled Graphs (ALL `v ≥ 135`)**:
`3^(N - N/4) * surv_unl(v) * 2^N ≤ v! * 4^N * |UnlabeledGraph v|`. -/
theorem card_surviving_unlabeled_exp_bound {v : ℕ} (hv : 135 ≤ v) :
    let N := v * (v - 1) / 2
    3 ^ (N - N / 4) *
      (Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card * 2 ^ N ≤
      v.factorial * 4 ^ N * Fintype.card (UnlabeledGraph v) := by
  classical
  intro N
  let SurvU := Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)
  let SurvL := Finset.univ.filter (fun H : SimpleGraph (Fin v) => HasBalancedRainbowProperty H)
  -- `|SurvU| ≤ |SurvL|` via `Quotient.out`
  have hU_le_L : SurvU.card ≤ SurvL.card := by
    have hinj : Set.InjOn (Quotient.out : UnlabeledGraph v → SimpleGraph (Fin v)) (SurvU : Set (UnlabeledGraph v)) :=
      fun _ _ _ _ heq => by simpa using congrArg (Quotient.mk (graphIsoSetoid v)) heq
    have hsub : SurvU.image Quotient.out ⊆ SurvL := fun H hH => by
      rcases Finset.mem_image.mp hH with ⟨G, hG, rfl⟩
      have hp : HasBalancedRainbowPropertyUnlabeled G := (Finset.mem_filter.mp hG).2
      have hmk : Quotient.mk (graphIsoSetoid v) G.out = G := Quotient.out_eq G
      rw [← hmk] at hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
    calc SurvU.card = (SurvU.image Quotient.out).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ SurvL.card := Finset.card_le_card hsub
  -- `2^N = |Labeled| ≤ v! * |Unlabeled|` (every isomorphism class is hit by `Equiv.Perm (Fin v)`)
  have hL_le_facU : 2 ^ N ≤ v.factorial * Fintype.card (UnlabeledGraph v) := by
    rw [← card_simpleGraph_eq v]
    have hsurj : Function.Surjective (fun p : Equiv.Perm (Fin v) × UnlabeledGraph v =>
        SimpleGraph.map p.1.toEmbedding p.2.out) := by
      intro H
      let G : UnlabeledGraph v := Quotient.mk (graphIsoSetoid v) H
      rcases Quotient.exact (Quotient.out_eq G) with ⟨iso⟩
      refine ⟨(iso.toEquiv, G), ?_⟩
      ext a b
      change (a ≠ b ∧ ∃ x y, G.out.Adj x y ∧ iso x = a ∧ iso y = b) ↔ H.Adj a b
      exact ⟨fun ⟨_, x, y, hxy, ha, hb⟩ => by
        have hx : iso.symm a = x := iso.symm_apply_eq.mpr ha.symm
        have hy : iso.symm b = y := iso.symm_apply_eq.mpr hb.symm
        rw [← hx, ← hy] at hxy
        exact iso.symm.map_adj_iff.mp hxy,
        fun hab => ⟨H.ne_of_adj hab, iso.symm a, iso.symm b, iso.symm.map_adj_iff.mpr hab, iso.apply_symm_apply a, iso.apply_symm_apply b⟩⟩
    calc Fintype.card (SimpleGraph (Fin v))
        ≤ Fintype.card (Equiv.Perm (Fin v) × UnlabeledGraph v) := Fintype.card_le_of_surjective _ hsurj
      _ = v.factorial * Fintype.card (UnlabeledGraph v) := by
          rw [Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have hexp := card_surviving_labeled_exp_bound hv
  calc 3 ^ (N - N / 4) * SurvU.card * 2 ^ N
      ≤ 3 ^ (N - N / 4) * SurvL.card * (v.factorial * Fintype.card (UnlabeledGraph v)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hU_le_L) hL_le_facU
    _ ≤ 4 ^ N * (v.factorial * Fintype.card (UnlabeledGraph v)) :=
        Nat.mul_le_mul_right _ hexp
    _ = v.factorial * 4 ^ N * Fintype.card (UnlabeledGraph v) := by ring

open scoped Classical in
/-- **Full Asymptotic Zero-One Law for Unlabeled Graphs:**
The fraction of isomorphism classes of `v`-vertex graphs with Erdős #811's balanced rainbow property tends to `0`. -/
theorem tendsto_surviving_unlabeled_fraction_zero :
    Tendsto
      (fun v : ℕ =>
        ((Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card : ℝ) /
        (Fintype.card (UnlabeledGraph v) : ℝ))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' (a := fun v : ℕ => Real.exp (-(v : ℝ))) ?_ ?_
  · rw [Filter.eventually_atTop]
    refine ⟨135, fun v hv => ?_⟩
    set N := v * (v - 1) / 2
    have hU_pos : (0 : ℝ) < (Fintype.card (UnlabeledGraph v) : ℝ) := by
      exact_mod_cast Fintype.card_pos_iff.mpr ⟨Quotient.mk (graphIsoSetoid v) ⊥⟩
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_r : (3 : ℝ) ^ (N - N / 4) *
        ((Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card : ℝ) *
        (2 : ℝ) ^ N ≤ (v.factorial : ℝ) * (4 : ℝ) ^ N * (Fintype.card (UnlabeledGraph v) : ℝ) := by
      exact_mod_cast card_surviving_unlabeled_exp_bound hv
    have h4 : (((Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card : ℝ) /
        (Fintype.card (UnlabeledGraph v) : ℝ)) ^ 4 ≤
        (v.factorial : ℝ) ^ 4 * (16 / 27 : ℝ) ^ N := by
      have h34 : 3 * N ≤ 4 * (N - N / 4) := by omega
      have hpow4 : (3 : ℝ) ^ (3 * N) *
          ((Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card : ℝ) ^ 4 *
          (2 : ℝ) ^ (4 * N) ≤
          (v.factorial : ℝ) ^ 4 * (4 : ℝ) ^ (4 * N) * (Fintype.card (UnlabeledGraph v) : ℝ) ^ 4 := by
        calc (3 : ℝ) ^ (3 * N) * _ * (2 : ℝ) ^ (4 * N)
            ≤ (3 : ℝ) ^ (4 * (N - N / 4)) * _ * (2 : ℝ) ^ (4 * N) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h34) (by positivity))
                (by positivity)
          _ = ((3 : ℝ) ^ (N - N / 4) * _ * (2 : ℝ) ^ N) ^ 4 := by
              rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 4, mul_comm 4]
          _ ≤ ((v.factorial : ℝ) * (4 : ℝ) ^ N * (Fintype.card (UnlabeledGraph v) : ℝ)) ^ 4 :=
              pow_le_pow_left₀ (by positivity) hexp_r 4
          _ = _ := by rw [mul_pow, mul_pow, ← pow_mul, mul_comm N 4]
      rw [div_pow, div_pow, div_le_iff₀ (by positivity)]
      rw [show (v.factorial : ℝ) ^ 4 * ((16 : ℝ) ^ N / (27 : ℝ) ^ N) * (Fintype.card (UnlabeledGraph v) : ℝ) ^ 4 =
            ((v.factorial : ℝ) ^ 4 * (16 : ℝ) ^ N * (Fintype.card (UnlabeledGraph v) : ℝ) ^ 4) / (27 : ℝ) ^ N by ring,
          le_div_iff₀ (by positivity)]
      rw [show (27 : ℝ) ^ N = (3 : ℝ) ^ (3 * N) by rw [show (27 : ℝ) = 3 ^ 3 by norm_num, ← pow_mul]]
      have h4_eq : (4 : ℝ) ^ (4 * N) = (16 : ℝ) ^ N * (2 : ℝ) ^ (4 * N) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, show (16 : ℝ) = 2 ^ 4 by norm_num,
            ← pow_mul, ← pow_mul, ← pow_add]; congr 1; omega
      rw [h4_eq] at hpow4
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (4 * N) := by positivity
      have hcancel : (3 : ℝ) ^ (3 * N) *
          ((Finset.univ.filter (fun G : UnlabeledGraph v => HasBalancedRainbowPropertyUnlabeled G)).card : ℝ) ^ 4 ≤
          (v.factorial : ℝ) ^ 4 * (16 : ℝ) ^ N * (Fintype.card (UnlabeledGraph v) : ℝ) ^ 4 := by
        exact le_of_mul_le_mul_right (by linarith [hpow4]) hpos2
      linarith
    have hlog_ub : (v.factorial : ℝ) ^ 4 * (16 / 27 : ℝ) ^ N ≤ (Real.exp (-(v : ℝ))) ^ 4 := by
      have hfac : (v.factorial : ℝ) ^ 4 ≤ Real.exp (4 * (v : ℝ) * Real.log v) := by
        calc (v.factorial : ℝ) ^ 4
            ≤ ((v : ℝ) ^ v) ^ 4 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast factorial_le_pow (by omega : 1 ≤ v)) 4
          _ = (Real.exp ((v : ℝ) * Real.log v)) ^ 4 := by rw [exp_nat_mul_log (by positivity : (0 : ℝ) < v)]
          _ = Real.exp (4 * (v : ℝ) * Real.log v) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h1627 : (16 / 27 : ℝ) ^ N ≤ Real.exp (-(N : ℝ) / 2) := by
        have h1 : (16 / 27 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          rw [Real.exp_neg, show (16 / 27 : ℝ) = (27 / 16 : ℝ)⁻¹ by norm_num]
          exact inv_anti₀ (Real.exp_pos _) ((Real.le_log_iff_exp_le (by norm_num)).mp log_27_div_16_ge)
        calc (16 / 27 : ℝ) ^ N
            ≤ (Real.exp (-(1 / 2 : ℝ))) ^ N := pow_le_pow_left₀ (by norm_num) h1 N
          _ = Real.exp (-(N : ℝ) / 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      calc (v.factorial : ℝ) ^ 4 * (16 / 27 : ℝ) ^ N
          ≤ Real.exp (4 * (v : ℝ) * Real.log v) * Real.exp (-(N : ℝ) / 2) :=
            mul_le_mul hfac h1627 (by positivity) (by positivity)
        _ = Real.exp (4 * (v : ℝ) * Real.log v - (N : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(4 * (v : ℝ))) := by
            apply Real.exp_le_exp.mpr
            have hv_r : (135 : ℝ) ≤ v := by exact_mod_cast hv
            have hlv := log_le_div_1000_add_6 (by linarith : (0 : ℝ) < v)
            have h2N : (v : ℝ) * ((v : ℝ) - 1) - 1 ≤ 2 * (N : ℝ) := by
              have hnat : v * (v - 1) ≤ 2 * N + 1 := by omega
              have hr : (v : ℝ) * ((v - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) + 1 := by exact_mod_cast hnat
              rw [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_one] at hr; linarith
            nlinarith [hlv, h2N, hv_r]
        _ = (Real.exp (-(v : ℝ))) ^ 4 := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hpow := h4.trans hlog_ub
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (Real.exp_pos _).le (by decide : 4 ≠ 0)
    linarith
  · exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)

/-! ### 6. End-to-End Universal Slack Lower Bounds (`K_k`, `K_{a,a}`, and Arbitrary `H`) -/

/-- **Universal Slack Lower Bound (ALL simple graphs `H`, ZERO 2-percolation, ZERO min-degree!):**
For all `v ≥ 2`, `H : SimpleGraph (Fin v)` with `e = e(H) ≥ 1`, and all `m ≥ e` with
`10 * m * v * log(2v) ≤ e^2` (equivalently `m ≤ (1/20) * dbar(H) * e(H) / log(2v)`),
for every `t₀` there exist `t ≥ t₀` and a balanced `m`-coloring of `K_{mt+1}` with NO rainbow `H`. -/
theorem not_hasBalancedRainbowPropertyAt_universal_slack_lb {v m : ℕ}
    (hv : 2 ≤ v) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : 1 ≤ H.edgeFinset.card) (hem : H.edgeFinset.card ≤ m)
    (hslack : 10 * (m : ℝ) * (v : ℝ) * Real.log (2 * v : ℝ) ≤ (H.edgeFinset.card : ℝ) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧ ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c H := by
  have he_ub : 2 * H.edgeFinset.card ≤ v * (v - 1) := by
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph (Fin v)).edgeFinset := fun e he' => by
      cases e using Sym2.ind with | _ a b =>
        exact SimpleGraph.mem_edgeFinset.mpr (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he'))
    have hle := (Finset.card_le_card hsub).trans_eq (card_top_edgeFinset v)
    omega
  exact not_hasBalancedRainbowPropertyAt_of_treeQuotient_bound (by decide : 1 ≤ 20) hv H he hem
    (universal_slack_treeQuotient_lt hv he hem he_ub hslack)

/-- **Clique Lower Bound `m_0(K_k) = Ω(k^3 / log k)` (ZERO external citations!):**
For all `k ≥ 2` and `m ≥ k*(k-1)/2` with `40 * m * log(2k) ≤ k * (k - 1)^2`,
for every `t₀` there exist `t ≥ t₀` and a balanced `m`-coloring of `K_{mt+1}` with NO rainbow `K_k`. -/
theorem not_hasBalancedRainbowPropertyAt_clique_cube_div_log {k m : ℕ}
    (hk : 2 ≤ k) (hm : k * (k - 1) / 2 ≤ m)
    (hslack : 40 * (m : ℝ) * Real.log (2 * k : ℝ) ≤ (k : ℝ) * ((k : ℝ) - 1) ^ 2) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
      ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  have hcard : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = k * (k - 1) / 2 := card_top_edgeFinset k
  have he : 1 ≤ (⊤ : SimpleGraph (Fin k)).edgeFinset.card := by
    rw [hcard]
    have : 2 ≤ k * (k - 1) := Nat.mul_le_mul hk (show 1 ≤ k - 1 by omega)
    omega
  have hem : (⊤ : SimpleGraph (Fin k)).edgeFinset.card ≤ m := by rw [hcard]; exact hm
  have h2e : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
    have hdvd : 2 ∣ k * (k - 1) := (Nat.even_mul_pred_self k).two_dvd
    omega
  have hslack' : 10 * (m : ℝ) * (k : ℝ) * Real.log (2 * k : ℝ) ≤
      ((⊤ : SimpleGraph (Fin k)).edgeFinset.card : ℝ) ^ 2 := by
    rw [hcard]
    have h2e_r : 2 * ((k * (k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2e
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this
      exact this
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hmul : 40 * (m : ℝ) * (k : ℝ) * Real.log (2 * k : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) - 1) ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hslack hk_pos.le]
    nlinarith [h2e_r, hmul]
  exact not_hasBalancedRainbowPropertyAt_universal_slack_lb hk (⊤ : SimpleGraph (Fin k)) he hem hslack'

/-- The balanced complete bipartite graph `K_{a,a}` on `Fin (2 * a)`. -/
def balancedBiclique (a : ℕ) : SimpleGraph (Fin (2 * a)) where
  Adj u w := (u.val < a ∧ a ≤ w.val) ∨ (w.val < a ∧ a ≤ u.val)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance instDecidableRelBalancedBiclique (a : ℕ) : DecidableRel (balancedBiclique a).Adj :=
  fun u w => inferInstanceAs (Decidable ((u.val < a ∧ a ≤ w.val) ∨ (w.val < a ∧ a ≤ u.val)))

lemma card_balancedBiclique_edgeFinset (a : ℕ) :
    (balancedBiclique a).edgeFinset.card = a ^ 2 := by
  have hbij : (balancedBiclique a).edgeFinset.card = (Finset.univ : Finset (Fin a × Fin a)).card := by
    refine (Finset.card_bij
      (fun p _ => s((⟨p.1.val, by omega⟩ : Fin (2 * a)), (⟨a + p.2.val, by omega⟩ : Fin (2 * a))))
      ?_ ?_ ?_).symm
    · intro p _
      exact SimpleGraph.mem_edgeFinset.mpr (Or.inl ⟨p.1.isLt, by dsimp; omega⟩)
    · intro p1 _ p2 _ heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, _⟩
      · exact Prod.ext (Fin.ext (by have := congrArg Fin.val h1; exact this))
          (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
      · have := congrArg Fin.val h1; dsimp at this; have := p1.1.isLt; omega
    · intro e he
      cases e using Sym2.ind with | _ u w =>
        have hadj := SimpleGraph.mem_edgeFinset.mp he
        have hu_lt := u.isLt; have hw_lt := w.isLt
        rcases hadj with ⟨hu, hw⟩ | ⟨hw, hu⟩
        · refine ⟨(⟨u.val, hu⟩, ⟨w.val - a, by dsimp at hw; omega⟩), Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_iff]; left
          exact ⟨Fin.ext rfl, Fin.ext (by dsimp at hw ⊢; omega)⟩
        · refine ⟨(⟨w.val, hw⟩, ⟨u.val - a, by dsimp at hu; omega⟩), Finset.mem_univ _, ?_⟩
          rw [Sym2.eq_iff]; right
          exact ⟨Fin.ext rfl, Fin.ext (by dsimp at hu ⊢; omega)⟩
  rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]; ring

/-- **Balanced Biclique Lower Bound `m_0(K_{a,a}) = Ω(a^3 / log a)` (ZERO external citations!):**
For all `a ≥ 1` and `m ≥ a^2` with `20 * m * log(4a) ≤ a^3`,
for every `t₀` there exist `t ≥ t₀` and a balanced `m`-coloring of `K_{mt+1}` with NO rainbow `K_{a,a}`. -/
theorem not_hasBalancedRainbowPropertyAt_biclique_cube_div_log {a m : ℕ}
    (ha : 1 ≤ a) (hm : a ^ 2 ≤ m)
    (hslack : 20 * (m : ℝ) * Real.log (4 * a : ℝ) ≤ (a : ℝ) ^ 3) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧
      ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c (balancedBiclique a) := by
  have hcard : (balancedBiclique a).edgeFinset.card = a ^ 2 := card_balancedBiclique_edgeFinset a
  have he : 1 ≤ (balancedBiclique a).edgeFinset.card := by
    rw [hcard]; exact Nat.one_le_pow 2 a (by omega)
  have hem : (balancedBiclique a).edgeFinset.card ≤ m := by rw [hcard]; exact hm
  have hslack' : 10 * (m : ℝ) * ((2 * a : ℕ) : ℝ) * Real.log (2 * ((2 * a : ℕ) : ℝ)) ≤
      ((balancedBiclique a).edgeFinset.card : ℝ) ^ 2 := by
    rw [hcard]; push_cast
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hmul : 20 * (m : ℝ) * (a : ℝ) * Real.log (4 * (a : ℝ)) ≤ (a : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_left hslack ha_pos.le
      linarith
    have heq1 : 10 * (m : ℝ) * (2 * (a : ℝ)) * Real.log (2 * (2 * (a : ℝ))) =
        20 * (m : ℝ) * (a : ℝ) * Real.log (4 * (a : ℝ)) := by ring_nf
    linarith [heq1, hmul]
  exact not_hasBalancedRainbowPropertyAt_universal_slack_lb (by omega : 2 ≤ 2 * a)
    (balancedBiclique a) he hem hslack'

end Erdos811.UniversalLawsTierA
