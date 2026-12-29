import Erdos811.ShearerIndep
import Erdos811.TheoryOf811
import Erdos811.TheoryOf811Extensions
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalLawsTierA
import Erdos811.SlackEndToEnd
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Zero-Exception Two-Parameter Matching Law for `K_{a,b}` (`KabMatchingLaw.lean`)

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only), with **ZERO external citations**
(no Füredi, no Stirling) and **ALL `t ≥ 1`** on the upper bound:

For ALL integers `a ≥ 2` and ALL integers `b ≥ a`:
1. **Lower bound** (`not_hasBalancedRainbowPropertyAt_Kab_lower_all`):
   `46 * m * ln(a + 2) ≤ a^2 * b → ¬ HasBalancedRainbowPropertyAt (graphKab a b) m`
   (and sharpened `12 * m * ln a ≤ a^2 * b` for all `a ≥ 250` via cyclic `r = 4`).
2. **Upper bound** (`hasRainbow_Kab_upper_all`, **ALL `t ≥ 1`**):
   `22 * a^2 * b ≤ m * ln(a + 2) → HasRainbow c (graphKab a b)`
   (via `TheoryOf811Ext.hasRainbow_Kab_zero_exc` for `a < 100,000` and self-contained
   tangent-line Shearer subsampling + 87-pattern triangle counting for `a ≥ 100,000`).
3. **Direct `FormalConjectures` bridge** (`fc_hasRainbow_Kab_upper_all`) and
   **Unified Law** (`kab_two_parameter_matching_law`).
-/

namespace Erdos811.KabMatchingLaw

open Finset SimpleGraph Erdos811 Erdos811.ShearerIndep
open Erdos811.TheoryOf811 Erdos811.ZeroDensityBarriers
open scoped BigOperators

/-! ### 1. Elementary Real & Logarithmic Bounds -/

/-- `x^k ≤ exp(x) * k!` for all `x ≥ 0` and `k : ℕ` (single term of the Taylor series). -/
lemma pow_le_exp_mul_factorial {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ Real.exp x * (k.factorial : ℝ) :=
  (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp x hx k)

/-- For all `a, b : ℝ` with `e ≤ a ≤ b`, `a * ln b ≤ b * ln a`. -/
lemma mul_log_le_mul_log {a b : ℝ} (ha : Real.exp 1 ≤ a) (hab : a ≤ b) :
    a * Real.log b ≤ b * Real.log a := by
  have ha_pos : 0 < a := (Real.exp_pos 1).trans_le ha
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hlog_a : (1 : ℝ) ≤ Real.log a := by
    rw [Real.le_log_iff_exp_le ha_pos]; exact ha
  have hsub : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos ha_pos)
  rw [Real.log_div hb_pos.ne' ha_pos.ne'] at hsub
  have hmul := mul_le_mul_of_nonneg_left hsub ha_pos.le
  have hsimp : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
  rw [hsimp] at hmul
  nlinarith

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith [Real.log_two_gt_d9]

lemma log_49_ge : (38 / 10 : ℝ) ≤ Real.log 49 := by
  have h1 : Real.log (49 : ℝ) = Real.log 32 + Real.log (49 / 32) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; norm_num
  have hfrac : (1 - 32 / 49 : ℝ) ≤ Real.log (49 / 32) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32 / 49)
    have hinv : Real.log (32 / 49 : ℝ) = -Real.log (49 / 32) := by
      rw [show (32 / 49 : ℝ) = (49 / 32)⁻¹ by norm_num, Real.log_inv]
    linarith
  linarith [Real.log_two_gt_d9]

lemma log_173_ge : (51 / 10 : ℝ) ≤ Real.log 173 := by
  have h1 : Real.log (173 : ℝ) = Real.log 128 + Real.log (173 / 128) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h128 : Real.log (128 : ℝ) = 7 * Real.log 2 := by
    rw [show (128 : ℝ) = (2 : ℝ) ^ 7 by norm_num, Real.log_pow]; norm_num
  have hfrac : (1 - 128 / 173 : ℝ) ≤ Real.log (173 / 128) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 128 / 173)
    have hinv : Real.log (128 / 173 : ℝ) = -Real.log (173 / 128) := by
      rw [show (128 / 173 : ℝ) = (173 / 128)⁻¹ by norm_num, Real.log_inv]
    linarith
  linarith [Real.log_two_gt_d9]

lemma log_250_ge : (55 / 10 : ℝ) ≤ Real.log 250 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 11 < 62500 := by
    have h1 : Real.exp 11 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hlt : (Real.exp 1) ^ 11 < (2.7182818286 : ℝ) ^ 11 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hlt ⊢
    linarith
  have hlog : (11 : ℝ) < Real.log 62500 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hpow
  have h250 : Real.log (62500 : ℝ) = 2 * Real.log 250 := by
    rw [show (62500 : ℝ) = (250 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  linarith

lemma log_237_ge : (544 / 100 : ℝ) ≤ Real.log 237 := by
  have h1 : Real.log (250 : ℝ) = Real.log 237 + Real.log (250 / 237) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h2 : Real.log (250 / 237 : ℝ) ≤ 250 / 237 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  linarith [log_250_ge]

lemma log_100000_ge : (115 / 10 : ℝ) ≤ Real.log 100000 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 23 < (100000 : ℝ) ^ 2 := by
    have h1 : Real.exp 23 = (Real.exp 1) ^ 23 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have hlt : (Real.exp 1) ^ 23 < (2.7182818286 : ℝ) ^ 23 :=
      pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
    norm_num at hlt ⊢
    linarith
  have hlog : (23 : ℝ) < Real.log ((100000 : ℝ) ^ 2) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact hpow
  rw [Real.log_pow] at hlog
  norm_num at hlog
  linarith

lemma log_30_le : Real.log (30 : ℝ) ≤ 345 / 100 := by
  have h1 : Real.log (32 : ℝ) = Real.log 30 + Real.log (32 / 30) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have h32 : Real.log (32 : ℝ) = 5 * Real.log 2 := by
    rw [show (32 : ℝ) = (2 : ℝ) ^ 5 by norm_num, Real.log_pow]; norm_num
  have h2 : (1 - 30 / 32 : ℝ) ≤ Real.log (32 / 30) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 30 / 32)
    have hinv : Real.log (30 / 32 : ℝ) = -Real.log (32 / 30) := by
      rw [show (30 / 32 : ℝ) = (32 / 30)⁻¹ by norm_num, Real.log_inv]
    linarith
  linarith [Real.log_two_lt_d9]

lemma log_100002_lt_22 : Real.log (100002 : ℝ) < 22 := by
  have h1 : Real.log (100002 : ℝ) ≤ Real.log ((2 : ℝ) ^ 17) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  norm_num at h1
  linarith [Real.log_two_lt_d9]

/-! ### 2. Part A — Zero-Exception Lower Bound (`c_lo = 1/46`, `1/12` for `a ≥ 250`) -/

/-- Any single balanced `m`-coloring of `K_{mt+1}` avoiding both `K_{a,b}` and `K_{a,b}/e`
disproves `HasBalancedRainbowPropertyAt (graphKab a b) m` via iterated lexicographic powers. -/
theorem not_hasBalancedRainbowPropertyAt_of_Kab_base {a b m t : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (c₀ : BalancedColoring (m * t + 1) m t)
    (hnoH : ¬ HasRainbow c₀ (graphKab a b))
    (hnoC : ¬ HasRainbow c₀ (graphKabContract a b)) :
    ¬ HasBalancedRainbowPropertyAt (graphKab a b) m := by
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t',
        ¬ HasRainbow c (graphKab a b) ∧ ¬ HasRainbow c (graphKabContract a b) := by
    intro s
    induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hC'⟩
      have hn1 : 0 < m * t' + 1 := by omega
      have hn2 : 0 < m * t + 1 := by omega
      let cNext := c'.lexProd c₀ hn1 hn2
      have hpair := noRainbow_lexProd_graphKab ha hb c' c₀ hn1 hn2 hH' hC' hnoH hnoC
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      have hcast : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          ¬ HasRainbow c (graphKab a b) → ¬ HasRainbow c (graphKabContract a b) →
          ¬ HasRainbow (hn ▸ c) (graphKab a b) ∧ ¬ HasRainbow (hn ▸ c) (graphKabContract a b) := by
        intro n n' hn t'' c h1 h2; subst hn; exact ⟨h1, h2⟩
      refine ⟨(m * t + 1) * t' + t, ?_, hord ▸ cNext, hcast _ _ hord _ cNext hpair.1 hpair.2⟩
      have hmt : 1 ≤ m * t := by nlinarith
      nlinarith
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _⟩
  exact hH' (hall t' (by omega) c')

/-- Automorphism set of `graphKab a b` of exact cardinality `a! * b!`. -/
theorem exists_aut_graphKab (a b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b))),
      AutSet.card = a.factorial * b.factorial ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b),
        (graphKab a b).Adj (σ u) (σ v) ↔ (graphKab a b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a + b)) := {
    toFun := fun u =>
      if hu : u.val < a then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨a + (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val,
        by have := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < a then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨a + (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val,
        by have := (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < a
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ a + (p.2 ⟨u.val - a, by omega⟩).val < a by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
        omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < a
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ a + (p.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b)) => (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  let AutSet : Finset (Equiv.Perm (Fin (a + b))) := Finset.univ.image mkP
  refine ⟨AutSet, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (a + b), ((mkP p x).val < a) ↔ (x.val < a) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < a
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < a) ≠ ((mkP p v).val < a) ↔ (u.val < a) ≠ (v.val < a)
    simp only [hside]

/-- Automorphism set of `graphKabContract a b` of exact cardinality `(a - 1)! * (b - 1)!`. -/
theorem exists_aut_graphKabContract {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b - 1))),
      AutSet.card = (a - 1).factorial * (b - 1).factorial ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b - 1),
        (graphKabContract a b).Adj (σ u) (σ v) ↔ (graphKabContract a b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin (a - 1)) × Equiv.Perm (Fin (b - 1))) :
      Equiv.Perm (Fin (a + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < a then
        ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val,
          by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else
        ⟨a + (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val,
          by have := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < a then
        ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val,
          by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else
        ⟨a + (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val,
          by have := (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < a
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu,
            dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
        · simp only [dif_neg h0, dif_neg hu,
            dif_neg (show a + (p.2 ⟨u.val - a, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ a + (p.2 ⟨u.val - a, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < a
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv,
            dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
        · simp only [dif_neg h0, dif_neg hv,
            dif_neg (show a + (p.2.symm ⟨v.val - a, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ a + (p.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b - 1)) =>
        (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      have hi1 : 1 + i.val ≠ 0 := by omega
      have hi2 : 1 + i.val < a := by have := i.isLt; omega
      simp only [dif_neg hi1, dif_pos hi2, Nat.add_sub_cancel_left, Fin.eta] at h
      exact Nat.add_left_cancel h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b - 1)) =>
        (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      have hj1 : a + j.val ≠ 0 := by omega
      have hj2 : ¬ a + j.val < a := by omega
      simp only [dif_neg hj1, dif_neg hj2, Nat.add_sub_cancel_left, Fin.eta] at h
      exact Nat.add_left_cancel h
  let AutSet : Finset (Equiv.Perm (Fin (a + b - 1))) := Finset.univ.image mkP
  refine ⟨AutSet, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hzero : ∀ x : Fin (a + b - 1), ((mkP p x).val = 0) ↔ (x.val = 0) := fun x => by
      dsimp [mkP]; by_cases h0 : x.val = 0
      · simp [h0]
      · by_cases hx : x.val < a
        · simp only [dif_neg h0, dif_pos hx]; omega
        · simp only [dif_neg h0, dif_neg hx]; omega
    have hside : ∀ x : Fin (a + b - 1), ((mkP p x).val < a) ↔ (x.val < a) := fun x => by
      dsimp [mkP]; by_cases h0 : x.val = 0
      · simp [h0]
      · by_cases hx : x.val < a
        · simp only [dif_neg h0, dif_pos hx]
          exact ⟨fun _ => hx, fun _ => by exact (lt_of_lt_of_le (by omega) (le_refl _))⟩
        · simp only [dif_neg h0, dif_neg hx]
          exact ⟨fun h => by omega, fun h => absurd h hx⟩
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < a) ≠ ((mkP p v).val < a))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < a) ≠ (v.val < a)))
    simp only [(mkP p).injective.ne_iff, hzero, hside]

/-- Core real-number bound for the `a ≥ 250` cyclic `r = 4` lower bound. -/
private lemma kab_lower_core_lt {a b m e₂ : ℕ}
    (ha : 250 ≤ a) (hb : a ≤ b) (hm_pos_nat : 1 ≤ m)
    (hm_hi : 12 * (m : ℝ) * Real.log (a : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ))
    (he2 : e₂ = a * b - 1) :
    (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a *
      (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b *
      Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) < 1 / 2 := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos_nat
  have hab_ge : 62500 ≤ a * b := by nlinarith
  have hln_a : (55 / 10 : ℝ) ≤ Real.log (a : ℝ) :=
    log_250_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast ha))
  have he_le_a : Real.exp 1 ≤ (a : ℝ) := by
    have : (250 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith [Real.exp_one_lt_d9]
  have he_lt : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
  have h8em_a : 8 * Real.exp 1 * (m : ℝ) / (a : ℝ) ≤ 2 * (a : ℝ) * (b : ℝ) := by
    rw [div_le_iff₀ ha_pos]
    have h1 : 8 * Real.exp 1 * (m : ℝ) ≤ 24 * (m : ℝ) := by nlinarith
    have h2 : 24 * (m : ℝ) ≤ 12 * (m : ℝ) * Real.log (a : ℝ) := by nlinarith
    nlinarith
  have h8em_b : 8 * Real.exp 1 * (m : ℝ) / (b : ℝ) ≤ 2 * (a : ℝ) ^ 2 := by
    rw [div_le_iff₀ hb_pos]
    have h1 : 8 * Real.exp 1 * (m : ℝ) ≤ 24 * (m : ℝ) := by nlinarith
    have h2 : 24 * (m : ℝ) ≤ 12 * (m : ℝ) * Real.log (a : ℝ) := by nlinarith
    nlinarith
  have hlog_a_term : Real.log (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ≤
      Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ) := by
    calc Real.log (8 * Real.exp 1 * (m : ℝ) / (a : ℝ))
        ≤ Real.log (2 * (a : ℝ) * (b : ℝ)) := Real.log_le_log (by positivity) h8em_a
      _ = Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ) := by
          rw [Real.log_mul (by positivity) hb_pos.ne', Real.log_mul (by norm_num) ha_pos.ne']
  have hlog_b_term : Real.log (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ≤
      Real.log 2 + 2 * Real.log (a : ℝ) := by
    calc Real.log (8 * Real.exp 1 * (m : ℝ) / (b : ℝ))
        ≤ Real.log (2 * (a : ℝ) ^ 2) := Real.log_le_log (by positivity) h8em_b
      _ = Real.log 2 + 2 * Real.log (a : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have hexp_neg : 449 / 100 * (b : ℝ) * Real.log (a : ℝ) ≤
      3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ) / (8 * (m : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have he2_lo : (a : ℝ) * (b : ℝ) - 1 = (e₂ : ℝ) := by
      rw [he2, Nat.cast_sub (by omega : 1 ≤ a * b)]; push_cast; ring
    have he2m_lo : (a : ℝ) * (b : ℝ) - 2 = ((e₂ - 1 : ℕ) : ℝ) := by
      rw [he2, Nat.cast_sub (by omega : 1 ≤ a * b - 1),
        Nat.cast_sub (by omega : 1 ≤ a * b)]; push_cast; ring
    have hprod_lo : (999 / 1000 : ℝ) * ((a : ℝ) * (b : ℝ)) ^ 2 ≤
        (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ) := by
      rw [← he2_lo, ← he2m_lo]
      have habr : (62500 : ℝ) ≤ (a : ℝ) * (b : ℝ) := by exact_mod_cast hab_ge
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hm_hi hb_pos.le
    nlinarith
  have hmul_ab := mul_log_le_mul_log he_le_a (by exact_mod_cast hb : (a : ℝ) ≤ b)
  have hlog2_lt : Real.log (2 : ℝ) < 7 / 10 := by linarith [Real.log_two_lt_d9]
  have htot : (a : ℝ) * Real.log (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) +
      (b : ℝ) * Real.log (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) -
      3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ) / (8 * (m : ℝ)) < -Real.log 2 := by
    have ha_le_b : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have h1 := mul_le_mul_of_nonneg_left hlog_a_term ha_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlog_b_term hb_pos.le
    have hb_ge_2 : (2 : ℝ) ≤ (b : ℝ) := by
      have : (250 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hsum_pos : (a : ℝ) * (Real.log 2 + Real.log (a : ℝ) + Real.log (b : ℝ)) +
        (b : ℝ) * (Real.log 2 + 2 * Real.log (a : ℝ)) ≤
        (b : ℝ) * (2 * Real.log 2 + 4 * Real.log (a : ℝ)) := by nlinarith
    have hgap : (b : ℝ) * (2 * Real.log 2 + 4 * Real.log (a : ℝ)) + Real.log 2 <
        (449 / 100 : ℝ) * (b : ℝ) * Real.log (a : ℝ) := by
      have hcoef : 2 * Real.log 2 + Real.log 2 / 2 < (49 / 100 : ℝ) * Real.log (a : ℝ) := by linarith
      nlinarith
    linarith
  have hrewrite : (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a *
      (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b *
      Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) =
      Real.exp ((a : ℝ) * Real.log (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) +
        (b : ℝ) * Real.log (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) -
        3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ) / (8 * (m : ℝ))) := by
    rw [sub_eq_add_neg, neg_div, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
      Real.exp_log (by positivity), Real.exp_log (by positivity)]
  rw [hrewrite, show (1 / 2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]]
  exact Real.exp_lt_exp.mpr htot

/-- **Sharpened `K_{a,b}` Lower Bound for `a ≥ 250, b ≥ a`** (cyclic `r = 4`, zero Stirling):
If `a * b ≤ m` and `12 * m * ln a ≤ a^2 * b`, then `¬ HasBalancedRainbowPropertyAt (graphKab a b) m`. -/
theorem not_hasBalancedRainbowPropertyAt_Kab_lower_ge250 {a b m : ℕ}
    (ha : 250 ≤ a) (hb : a ≤ b)
    (hm_lo : a * b ≤ m) (hm_hi : 12 * (m : ℝ) * Real.log (a : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ)) :
    ¬ HasBalancedRainbowPropertyAt (graphKab a b) m := by
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have hm_pos_nat : 1 ≤ m := le_trans (by nlinarith : 1 ≤ a * b) hm_lo
  have hab_ge : 62500 ≤ a * b := by nlinarith
  rcases exists_aut_graphKab a b with ⟨Aut₁, hAut₁_card, hAut₁⟩
  rcases exists_aut_graphKabContract (by omega : 1 ≤ a) (by omega : 1 ≤ b) with ⟨Aut₂, hAut₂_card, hAut₂⟩
  have hΔ₁ : ∃ v : Fin (a + b), 2 ≤ ((graphKab a b).neighborFinset v).card := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hsub : ({⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin (a + b))) ⊆
        (graphKab a b).neighborFinset ⟨0, by omega⟩ := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (show (0 < a) ≠ (a < a) by simp; omega)
      · rw [mem_singleton.mp hx']
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (show (0 < a) ≠ (a + 1 < a) by simp; omega)
    have h2 : ({⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin (a + b))).card = 2 :=
      Finset.card_pair (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
    exact h2 ▸ Finset.card_le_card hsub
  have hΔ₂ : ∃ v : Fin (a + b - 1), 2 ≤ ((graphKabContract a b).neighborFinset v).card := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (a + b - 1))) ⊆
        (graphKabContract a b).neighborFinset ⟨0, by omega⟩ := by
      intro x hx; rcases mem_insert.mp hx with rfl | hx'
      · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega, Or.inl rfl⟩
      · rw [mem_singleton.mp hx']
        exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega, Or.inl rfl⟩
    have h2 : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (a + b - 1))).card = 2 :=
      Finset.card_pair (fun e => by have := congrArg Fin.val e; dsimp at this; omega)
    exact h2 ▸ Finset.card_le_card hsub
  set e₁ := a * b
  set e₂ := a * b - 1
  set N₁ := (Idist0 (r := 4) (m := m) (graphKab a b) ⟨0, by omega⟩).card * m.choose e₁ * 4 ^ e₁
  set N₂ := (Idist0 (r := 4) (m := m) (graphKabContract a b) ⟨0, by omega⟩).card * m.choose e₂ * 4 ^ e₂
  set D₁ := 2 * Aut₁.card * (4 * m).choose e₁
  set D₂ := 2 * Aut₂.card * (4 * m).choose e₂
  have hD₁_pos : 0 < (D₁ : ℝ) := by
    have hA : 0 < Aut₁.card := by rw [hAut₁_card]; positivity
    have hC : 0 < (4 * m).choose e₁ := Nat.choose_pos (by omega)
    dsimp [D₁]; positivity
  have hD₂_pos : 0 < (D₂ : ℝ) := by
    have hA : 0 < Aut₂.card := by rw [hAut₂_card]; positivity
    have hC : 0 < (4 * m).choose e₂ := Nat.choose_pos (by omega)
    dsimp [D₂]; positivity
  have hcore_lt := kab_lower_core_lt ha hb hm_pos_nat hm_hi (rfl : e₂ = a * b - 1)
  have hfa := pow_le_exp_mul_factorial (x := (a : ℝ)) ha_pos.le a
  have hfb := pow_le_exp_mul_factorial (x := (b : ℝ)) hb_pos.le b
  have hfac_lb : (a : ℝ) ^ a * (b : ℝ) ^ b ≤
      Real.exp (a : ℝ) * (a.factorial : ℝ) * (Real.exp (b : ℝ) * (b.factorial : ℝ)) :=
    mul_le_mul hfa hfb (by positivity) (by positivity)
  have hrat_ge1 : (1 : ℝ) ≤
      (Real.exp (a : ℝ) * (a.factorial : ℝ) * (Real.exp (b : ℝ) * (b.factorial : ℝ))) /
        ((a : ℝ) ^ a * (b : ℝ) ^ b) :=
    (one_le_div (by positivity)).mpr hfac_lb
  have hRHS_eq : (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a *
      (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b *
      (2 * (a.factorial : ℝ) * (b.factorial : ℝ)) =
      2 * ((8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b) *
      ((Real.exp (a : ℝ) * (a.factorial : ℝ) * (Real.exp (b : ℝ) * (b.factorial : ℝ))) /
        ((a : ℝ) ^ a * (b : ℝ) ^ b)) := by
    rw [div_pow, div_pow, mul_pow (8 * Real.exp 1) (m : ℝ) a, mul_pow (8 * Real.exp 1) (m : ℝ) b,
        mul_pow 8 (Real.exp 1) a, mul_pow 8 (Real.exp 1) b,
        mul_pow 8 (m : ℝ) a, mul_pow 8 (m : ℝ) b,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    simp only [mul_one]
    field_simp [ha_pos.ne', hb_pos.ne']
  have h1 : (N₁ : ℝ) / (D₁ : ℝ) < 1 / 2 := by
    have hI := card_Idist0_le_pow (r := 4) (m := m) (graphKab a b) ⟨0, by omega⟩
    have hch := UniversalLawsTierA.choose_slack_ratio_le_exp (r := 4) (m := m) (e := e₁)
      (by omega) (by dsimp [e₁]; omega) hm_lo
    have hpref : (8 * (m : ℝ)) ^ (a + b - 1) / (2 * (a.factorial : ℝ) * (b.factorial : ℝ)) ≤
        (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a * (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b := by
      have h8pow : (8 * (m : ℝ)) ^ (a + b - 1) ≤ (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := by
        rw [← pow_add]
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
        exact pow_le_pow_right₀ (by linarith) (by omega)
      rw [div_le_iff₀ (by positivity), hRHS_eq]
      calc (8 * (m : ℝ)) ^ (a + b - 1)
          ≤ (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := h8pow
        _ ≤ 2 * ((8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b) * 1 := by
            have : (0 : ℝ) ≤ (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hrat_ge1 (by positivity)
    have hsplit : (N₁ : ℝ) / (D₁ : ℝ) ≤
        ((8 * (m : ℝ)) ^ (a + b - 1) / (2 * (a.factorial : ℝ) * (b.factorial : ℝ))) *
        ((m.choose e₁ : ℝ) * (4 : ℝ) ^ e₁ / ((4 * m).choose e₁ : ℝ)) := by
      have hI' : ((Idist0 (r := 4) (m := m) (graphKab a b) ⟨0, by omega⟩).card : ℝ) ≤
          (8 * (m : ℝ)) ^ (a + b - 1) := by
        have hcast : ((Idist0 (r := 4) (m := m) (graphKab a b) ⟨0, by omega⟩).card : ℝ) ≤
            ((2 * 4 * m : ℕ) : ℝ) ^ (a + b - 1) := by exact_mod_cast hI
        have h8eq : ((2 * 4 * m : ℕ) : ℝ) = 8 * (m : ℝ) := by push_cast; ring
        rwa [h8eq] at hcast
      dsimp only [N₁, D₁]; rw [hAut₁_card]; push_cast
      have hden1 : (0 : ℝ) ≤ 2 * (a.factorial : ℝ) * (b.factorial : ℝ) := by positivity
      rw [mul_assoc,
        show (2 * ((a.factorial : ℝ) * (b.factorial : ℝ)) * ((4 * m).choose e₁ : ℝ)) =
          (2 * (a.factorial : ℝ) * (b.factorial : ℝ)) * ((4 * m).choose e₁ : ℝ) by ring,
        ← div_mul_div_comm]
      have hc_nn : 0 ≤ (m.choose e₁ : ℝ) * (4 : ℝ) ^ e₁ / ((4 * m).choose e₁ : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hI' hden1) hc_nn
    have hmono_exp : Real.exp (-(((4 - 1 : ℕ) : ℝ) * (e₁ : ℝ) * ((e₁ : ℝ) - 1)) /
        (2 * (4 : ℝ) * (m : ℝ))) ≤
        Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have he_le : (e₂ : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast (by dsimp [e₁, e₂]; omega : e₂ ≤ e₁)
      have hem_le : ((e₂ - 1 : ℕ) : ℝ) ≤ (e₁ : ℝ) - 1 := by
        have : (e₂ - 1 : ℕ) ≤ e₁ - 1 := by dsimp [e₁, e₂]; omega
        have h1 : ((e₂ - 1 : ℕ) : ℝ) ≤ ((e₁ - 1 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by dsimp [e₁]; omega : 1 ≤ e₁), Nat.cast_one] at h1
        exact h1
      have hprod : (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ) ≤ (e₁ : ℝ) * ((e₁ : ℝ) - 1) :=
        mul_le_mul he_le hem_le (by positivity) (by positivity)
      rw [show ((4 - 1 : ℕ) : ℝ) = 3 by norm_num, show (2 : ℝ) * 4 = 8 by norm_num]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc (N₁ : ℝ) / (D₁ : ℝ)
        ≤ ((8 * (m : ℝ)) ^ (a + b - 1) / (2 * (a.factorial : ℝ) * (b.factorial : ℝ))) *
          ((m.choose e₁ : ℝ) * (4 : ℝ) ^ e₁ / ((4 * m).choose e₁ : ℝ)) := hsplit
      _ ≤ ((8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a * (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b) *
          Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) :=
          mul_le_mul hpref (hch.trans hmono_exp) (by positivity) (by positivity)
      _ < 1 / 2 := hcore_lt
  have h2 : (N₂ : ℝ) / (D₂ : ℝ) < 1 / 2 := by
    have hI := card_Idist0_le_pow (r := 4) (m := m) (graphKabContract a b) ⟨0, by omega⟩
    have hch := UniversalLawsTierA.choose_slack_ratio_le_exp (r := 4) (m := m) (e := e₂)
      (by omega) (by dsimp [e₂]; omega) (by dsimp [e₂]; omega)
    have hfac_rel : ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ) * ((a : ℝ) * (b : ℝ)) =
        (a.factorial : ℝ) * (b.factorial : ℝ) := by
      have h1 : (a : ℝ) * ((a - 1).factorial : ℝ) = (a.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega)
      have h2 : (b : ℝ) * ((b - 1).factorial : ℝ) = (b.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (by omega)
      calc ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ) * ((a : ℝ) * (b : ℝ))
          = ((a : ℝ) * ((a - 1).factorial : ℝ)) * ((b : ℝ) * ((b - 1).factorial : ℝ)) := by ring
        _ = (a.factorial : ℝ) * (b.factorial : ℝ) := by rw [h1, h2]
    have hpref : (8 * (m : ℝ)) ^ (a + b - 1 - 1) /
        (2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ)) ≤
        (8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a * (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b := by
      have hLHS_eq : (8 * (m : ℝ)) ^ (a + b - 1 - 1) /
          (2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ)) =
          ((8 * (m : ℝ)) ^ (a + b - 1 - 1) * ((a : ℝ) * (b : ℝ))) /
          (2 * (a.factorial : ℝ) * (b.factorial : ℝ)) := by
        rw [div_eq_div_iff (by positivity) (by positivity)]
        have := congrArg (fun x => 2 * (8 * (m : ℝ)) ^ (a + b - 1 - 1) * x) hfac_rel
        linarith
      have h8step : (8 * (m : ℝ)) ^ (a + b - 1 - 1) * ((a : ℝ) * (b : ℝ)) ≤
          (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := by
        have hpow_eq : (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b =
            (8 * (m : ℝ)) ^ (a + b - 1 - 1) * (8 * (m : ℝ)) ^ 2 := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [hpow_eq]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm_ge : (a : ℝ) * (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
        have h1 : (a : ℝ) * (b : ℝ) ≤ (m : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos_nat
          nlinarith
        nlinarith
      rw [hLHS_eq, div_le_iff₀ (by positivity), hRHS_eq]
      calc (8 * (m : ℝ)) ^ (a + b - 1 - 1) * ((a : ℝ) * (b : ℝ))
          ≤ (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := h8step
        _ ≤ 2 * ((8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b) * 1 := by
            have : (0 : ℝ) ≤ (8 * (m : ℝ)) ^ a * (8 * (m : ℝ)) ^ b := by positivity
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_left hrat_ge1 (by positivity)
    have hsplit : (N₂ : ℝ) / (D₂ : ℝ) ≤
        ((8 * (m : ℝ)) ^ (a + b - 1 - 1) / (2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ))) *
        ((m.choose e₂ : ℝ) * (4 : ℝ) ^ e₂ / ((4 * m).choose e₂ : ℝ)) := by
      have hI' : ((Idist0 (r := 4) (m := m) (graphKabContract a b) ⟨0, by omega⟩).card : ℝ) ≤
          (8 * (m : ℝ)) ^ (a + b - 1 - 1) := by
        have hcast : ((Idist0 (r := 4) (m := m) (graphKabContract a b) ⟨0, by omega⟩).card : ℝ) ≤
            ((2 * 4 * m : ℕ) : ℝ) ^ (a + b - 1 - 1) := by exact_mod_cast hI
        have h8eq : ((2 * 4 * m : ℕ) : ℝ) = 8 * (m : ℝ) := by push_cast; ring
        rwa [h8eq] at hcast
      dsimp only [N₂, D₂]; rw [hAut₂_card]; push_cast
      have hden1 : (0 : ℝ) ≤ 2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ) := by positivity
      rw [mul_assoc,
        show (2 * (((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ)) * ((4 * m).choose e₂ : ℝ)) =
          (2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ)) * ((4 * m).choose e₂ : ℝ) by ring,
        ← div_mul_div_comm]
      have hc_nn : 0 ≤ (m.choose e₂ : ℝ) * (4 : ℝ) ^ e₂ / ((4 * m).choose e₂ : ℝ) := by positivity
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hI' hden1) hc_nn
    have hch' : ((m.choose e₂ : ℝ) * (4 : ℝ) ^ e₂ / ((4 * m).choose e₂ : ℝ)) ≤
        Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) := by
      have heq_arg : -(((4 - 1 : ℕ) : ℝ) * (e₂ : ℝ) * ((e₂ : ℝ) - 1)) / (2 * (4 : ℝ) * (m : ℝ)) =
          -(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ)) := by
        rw [Nat.cast_sub (by dsimp [e₂]; omega : 1 ≤ e₂), Nat.cast_one]; norm_num
      exact heq_arg ▸ hch
    calc (N₂ : ℝ) / (D₂ : ℝ)
        ≤ ((8 * (m : ℝ)) ^ (a + b - 1 - 1) / (2 * ((a - 1).factorial : ℝ) * ((b - 1).factorial : ℝ))) *
          ((m.choose e₂ : ℝ) * (4 : ℝ) ^ e₂ / ((4 * m).choose e₂ : ℝ)) := hsplit
      _ ≤ ((8 * Real.exp 1 * (m : ℝ) / (a : ℝ)) ^ a * (8 * Real.exp 1 * (m : ℝ) / (b : ℝ)) ^ b) *
          Real.exp (-(3 * (e₂ : ℝ) * ((e₂ - 1 : ℕ) : ℝ)) / (8 * (m : ℝ))) :=
          mul_le_mul hpref hch' (by positivity) (by positivity)
      _ < 1 / 2 := hcore_lt
  have hN1_lt : 2 * N₁ < D₁ := by
    have hr : 2 * (N₁ : ℝ) < (D₁ : ℝ) := by linarith [(div_lt_iff₀ hD₁_pos).mp h1]
    exact_mod_cast hr
  have hN2_lt : 2 * N₂ < D₂ := by
    have hr : 2 * (N₂ : ℝ) < (D₂ : ℝ) := by linarith [(div_lt_iff₀ hD₂_pos).mp h2]
    exact_mod_cast hr
  have hbound : N₁ * D₂ + N₂ * D₁ < D₁ * D₂ := by
    have ha1 : 2 * (N₁ * D₂) < D₁ * D₂ := by
      have hD2 : 0 < D₂ := by exact_mod_cast hD₂_pos
      calc 2 * (N₁ * D₂) = (2 * N₁) * D₂ := by ring
        _ < D₁ * D₂ := Nat.mul_lt_mul_of_pos_right hN1_lt hD2
    have ha2 : 2 * (N₂ * D₁) < D₁ * D₂ := by
      have hD1 : 0 < D₁ := by exact_mod_cast hD₁_pos
      calc 2 * (N₂ * D₁) = (2 * N₂) * D₁ := by ring
        _ < D₂ * D₁ := Nat.mul_lt_mul_of_pos_right hN2_lt hD1
        _ = D₁ * D₂ := mul_comm _ _
    omega
  rcases exists_rainbow_free_cyclic_two_of_bound hm_pos_nat (by omega : 1 ≤ 4)
      (by omega : 1 ≤ e₁) hm_lo (by omega : 1 ≤ e₂) (by omega : e₂ ≤ m)
      (graphKab a b) ⟨0, by omega⟩ (graphKabContract a b) ⟨0, by omega⟩
      (card_edges_graphKab a b) (card_edges_graphKabContract (by omega) (by omega))
      hΔ₁ hΔ₂ Aut₁ hAut₁ Aut₂ hAut₂ hbound with ⟨c₀, hnoH, hnoC⟩
  have hord_c0 : 2 * 4 * m + 1 = m * 8 + 1 := by ring
  have hcast_no : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (cc : BalancedColoring n₁ m 8),
      ¬ HasRainbow cc (graphKab a b) → ¬ HasRainbow cc (graphKabContract a b) →
      ¬ HasRainbow (he ▸ cc) (graphKab a b) ∧ ¬ HasRainbow (he ▸ cc) (graphKabContract a b) := by
    intro n₁ n₂ he cc h1 h2; subst he; exact ⟨h1, h2⟩
  rcases hcast_no _ _ hord_c0 c₀ hnoH hnoC with ⟨hnoH', hnoC'⟩
  exact not_hasBalancedRainbowPropertyAt_of_Kab_base (by omega) (by omega) hm_pos_nat (by omega)
    (hord_c0 ▸ c₀) hnoH' hnoC'

/-- **Zero-Exception `K_{a,b}` Lower Bound (ALL `a ≥ 2`, ALL `b ≥ a`, ALL `m ≥ 1`)**:
If `46 * m * ln(a + 2) ≤ a^2 * b`, then `¬ HasBalancedRainbowPropertyAt (graphKab a b) m`.
(Note `m ≥ 1` is required since `BalancedColoring 1 0 t` is uninhabited.) -/
theorem not_hasBalancedRainbowPropertyAt_Kab_lower_all {a b m : ℕ}
    (ha : 2 ≤ a) (hb : a ≤ b) (hm_pos_nat : 1 ≤ m)
    (hm : 46 * (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ)) :
    ¬ HasBalancedRainbowPropertyAt (graphKab a b) m := by
  by_cases hm_lt : m < a * b
  · -- Pigeonhole: not enough colors for the a * b edges of K_{a,b}.
    rintro ⟨t₀, hall⟩
    have hm_pos : 0 < m := hm_pos_nat
    set r := max t₀ 1
    let π : Fin (r * m) → Fin m := fun i => ⟨i.val % m, Nat.mod_lt _ hm_pos⟩
    have hπ : IsBalancedCyclicPartition r m π := by
      intro col
      have hbij : (Finset.univ.filter (fun i : Fin (r * m) => π i = col)).card =
          (Finset.univ : Finset (Fin r)).card := by
        refine Finset.card_bij (fun i _ => ⟨i.val / m, by
            exact Nat.div_lt_of_lt_mul (by have := i.isLt; linarith)⟩)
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
    have hno : ¬ HasRainbow c (graphKab a b) := by
      rintro ⟨f, hrain⟩
      let colOf : (graphKab a b).edgeFinset → Fin m := fun ed =>
        c.color (f ed.1.out.1) (f ed.1.out.2)
      have hinj : Function.Injective colOf := by
        intro e₁ e₂ heq
        apply Subtype.ext
        have h1 : (graphKab a b).Adj e₁.1.out.1 e₁.1.out.2 := by
          have hm1 := (SimpleGraph.mem_edgeFinset.mp e₁.2)
          rw [← Quot.out_eq e₁.1] at hm1
          exact hm1
        have h2 : (graphKab a b).Adj e₂.1.out.1 e₂.1.out.2 := by
          have hm2 := (SimpleGraph.mem_edgeFinset.mp e₂.2)
          rw [← Quot.out_eq e₂.1] at hm2
          exact hm2
        have hs := hrain h1 h2 heq
        exact (Quot.out_eq e₁.1).symm.trans (hs.trans (Quot.out_eq e₂.1))
      have hle := Fintype.card_le_of_injective colOf hinj
      simp only [Fintype.card_coe, Fintype.card_fin, card_edges_graphKab] at hle
      omega
    have hord_c : 2 * r * m + 1 = m * (2 * r) + 1 := by ring
    have hno_cast : ¬ HasRainbow (hord_c ▸ c) (graphKab a b) := by
      have : ∀ (n₁ n₂ : ℕ) (he : n₁ = n₂) (cc : BalancedColoring n₁ m (2 * r)),
          ¬ HasRainbow cc (graphKab a b) → ¬ HasRainbow (he ▸ cc) (graphKab a b) := by
        intro n₁ n₂ he cc h; subst he; exact h
      exact this _ _ hord_c c hno
    exact hno_cast (hall (2 * r) (by omega) (hord_c ▸ c))
  · push Not at hm_lt
    by_cases ha250 : 250 ≤ a
    · have hln_le : Real.log (a : ℝ) ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a ≤ a + 2))
      have hln_nn : 0 ≤ Real.log (a : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a))
      have h12 : 12 * (m : ℝ) * Real.log (a : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ) := by
        have hm_nn : 0 ≤ (m : ℝ) := by positivity
        nlinarith
      exact not_hasBalancedRainbowPropertyAt_Kab_lower_ge250 ha250 hb hm_lt h12
    · -- Finite range 2 ≤ a < 250: a < 46 * ln(a + 2), contradicting hm!
      have hsmall : (a : ℝ) < 46 * Real.log ((a + 2 : ℕ) : ℝ) := by
        by_cases h46 : a ≤ 46
        · have hl : (1 : ℝ) < Real.log ((a + 2 : ℕ) : ℝ) :=
            log_four_gt_one.trans_le (Real.log_le_log (by norm_num)
              (by exact_mod_cast (by omega : 4 ≤ a + 2)))
          have ha_le : (a : ℝ) ≤ 46 := by exact_mod_cast h46
          linarith
        · by_cases h170 : a ≤ 170
          · have hl : (38 / 10 : ℝ) ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
              log_49_ge.trans (Real.log_le_log (by norm_num)
                (by exact_mod_cast (by omega : 49 ≤ a + 2)))
            have ha_le : (a : ℝ) ≤ 170 := by exact_mod_cast h170
            linarith
          · by_cases h234 : a ≤ 234
            · have hl : (51 / 10 : ℝ) ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
                log_173_ge.trans (Real.log_le_log (by norm_num)
                  (by exact_mod_cast (by omega : 173 ≤ a + 2)))
              have ha_le : (a : ℝ) ≤ 234 := by exact_mod_cast h234
              linarith
            · have hl : (544 / 100 : ℝ) ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
                log_237_ge.trans (Real.log_le_log (by norm_num)
                  (by exact_mod_cast (by omega : 237 ≤ a + 2)))
              have ha_le : (a : ℝ) ≤ 249 := by exact_mod_cast (by omega : a ≤ 249)
              linarith
      have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by
        have : 0 < a * b := by nlinarith
        exact_mod_cast this
      have hm_ge : (a : ℝ) * (b : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lt
      have hln_nn : 0 ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
        Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 2))
      nlinarith

/-! ### 3. Part B — 87-Pattern Triangle Counting Table & Soundness -/

/-- Return `some (q, a1, b1)` if placing `v` after `seen` completes an edge `{v, q}` whose color
is already forced by a completed edge `{a1, b1}` inside `seen` in pattern `p`. -/
private def findWitness (p seen : List ℕ) (v : ℕ) : Option (ℕ × ℕ × ℕ) :=
  let p0 := 3 + p.getD 0 0
  let p1 := 3 + p.getD 1 0
  let p2 := 3 + p.getD 2 0
  let p3 := 3 + p.getD 3 0
  let p4 := 3 + p.getD 4 0
  let p5 := 3 + p.getD 5 0
  let pairs : List ((ℕ × ℕ) × (ℕ × ℕ)) :=
    [((0, p0), (1, p1)), ((1, p2), (2, p3)), ((2, p4), (0, p5))]
  pairs.findSome? fun ((a1, b1), (a2, b2)) =>
    if seen.contains a1 && seen.contains b1 then
      if v == a2 && seen.contains b2 && b2 != v then some (b2, a1, b1)
      else if v == b2 && seen.contains a2 && a2 != v then some (a2, a1, b1)
      else none
    else if seen.contains a2 && seen.contains b2 then
      if v == a1 && seen.contains b1 && b1 != v then some (b1, a2, b2)
      else if v == b1 && seen.contains a1 && a1 != v then some (a1, a2, b2)
      else none
    else none

/-- Count `(free, triggered)` steps along ordering `rem` starting from `seen`. -/
private def countSteps (p : List ℕ) (seen rem : List ℕ) : ℕ × ℕ :=
  match rem with
  | [] => (0, 0)
  | v :: vs =>
    let (en, et) := countSteps p (v :: seen) vs
    match findWitness p seen v with
    | some _ => (en, et + 1)
    | none => (en + 1, et)

/-- Check that a table row `(s, p, ord, en, et)` is a valid witness ordering. -/
private def checkRow (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) : Bool :=
  let (s, p, ord, en, et) := row
  (p.length == 6) &&
  (p.all (fun x => x < s)) &&
  (ord.length == 3 + s) &&
  ord.Nodup &&
  (ord.all (fun x => x < 3 + s)) &&
  (countSteps p [] ord == (en, et))

/-- Generate all canonical restricted-growth strings of length `6` avoiding
`p0 = p5`, `p1 = p2`, `p3 = p4`. -/
private def genRGS (idx nb : ℕ) (cur : List ℕ) : List (List ℕ) :=
  match idx with
  | 0 =>
    let p := cur.reverse
    if p.getD 0 0 == p.getD 5 0 || p.getD 1 0 == p.getD 2 0 || p.getD 3 0 == p.getD 4 0 then []
    else [p]
  | k + 1 =>
    (List.range (nb + 1)).flatMap fun b => genRGS k (max nb (b + 1)) (b :: cur)

private def allRGS : List (List ℕ) := genRGS 6 0 []

private def table_s2 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (2, [0, 0, 1, 0, 1, 1], [0, 3, 1, 2, 4], 3, 2),
  (2, [0, 0, 1, 1, 0, 1], [0, 3, 1, 2, 4], 3, 2),
  (2, [0, 1, 0, 0, 1, 1], [0, 1, 3, 2, 4], 3, 2),
  (2, [0, 1, 0, 1, 0, 1], [0, 1, 3, 4, 2], 3, 2)
]
private def table_s3c : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (3, [0, 0, 1, 1, 2, 2], [0, 3, 1, 4, 2, 5], 4, 2),
  (3, [0, 0, 1, 2, 1, 2], [0, 3, 1, 2, 4, 5], 4, 2),
  (3, [0, 1, 0, 1, 2, 2], [0, 1, 3, 4, 2, 5], 4, 2),
  (3, [0, 1, 0, 2, 1, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 0, 1, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 0, 2, 1], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 1, 0, 2], [0, 1, 2, 3, 4, 5], 4, 2),
  (3, [0, 1, 2, 2, 0, 1], [0, 1, 3, 4, 2, 5], 4, 2)
]
private def table_s3d : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (3, [0, 0, 1, 0, 1, 2], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 0, 2, 1], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 0, 2, 2], [0, 3, 1, 5, 2, 4], 3, 3),
  (3, [0, 0, 1, 1, 0, 2], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 0, 1, 1, 2, 1], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 0, 1, 2, 0, 1], [0, 3, 1, 2, 4, 5], 3, 3),
  (3, [0, 0, 1, 2, 0, 2], [0, 3, 1, 2, 5, 4], 3, 3),
  (3, [0, 0, 1, 2, 1, 1], [0, 3, 1, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 0, 1, 2], [0, 1, 3, 2, 4, 5], 3, 3),
  (3, [0, 1, 0, 0, 2, 1], [0, 1, 3, 2, 4, 5], 3, 3),
  (3, [0, 1, 0, 0, 2, 2], [0, 5, 2, 3, 1, 4], 3, 3),
  (3, [0, 1, 0, 1, 0, 2], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 1, 2, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 2, 0, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 0, 2, 0, 2], [0, 2, 3, 5, 1, 4], 3, 3),
  (3, [0, 1, 0, 2, 1, 1], [0, 1, 4, 2, 3, 5], 3, 3),
  (3, [0, 1, 2, 0, 1, 1], [0, 1, 4, 2, 3, 5], 3, 3),
  (3, [0, 1, 2, 0, 2, 2], [0, 1, 5, 2, 3, 4], 3, 3),
  (3, [0, 1, 2, 1, 0, 1], [0, 1, 3, 4, 2, 5], 3, 3),
  (3, [0, 1, 2, 1, 2, 1], [0, 2, 4, 5, 1, 3], 3, 3),
  (3, [0, 1, 2, 1, 2, 2], [0, 1, 5, 2, 4, 3], 3, 3),
  (3, [0, 1, 2, 2, 0, 2], [0, 1, 5, 2, 3, 4], 3, 3),
  (3, [0, 1, 2, 2, 1, 1], [0, 4, 2, 5, 1, 3], 3, 3),
  (3, [0, 1, 2, 2, 1, 2], [0, 1, 5, 2, 4, 3], 3, 3)
]
private def table_s4 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (4, [0, 0, 1, 0, 2, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 1, 2, 3], [0, 3, 1, 4, 2, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 0, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 1, 3], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 1], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 2], [0, 3, 1, 2, 4, 5, 6], 4, 3),
  (4, [0, 0, 1, 2, 3, 3], [0, 3, 1, 6, 2, 4, 5], 4, 3),
  (4, [0, 1, 0, 0, 2, 3], [0, 1, 3, 2, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 1, 2, 3], [0, 1, 3, 4, 2, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 0, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 1, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 0, 2, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 0, 1, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 2, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 0, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 1, 0, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 2, 3], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 1, 3, 3], [0, 1, 6, 2, 3, 4, 5], 4, 3),
  (4, [0, 1, 2, 2, 0, 3], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 1, 3], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 1], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 2], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 2, 3, 3], [0, 6, 2, 5, 1, 3, 4], 4, 3),
  (4, [0, 1, 2, 3, 0, 1], [0, 1, 3, 4, 2, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 0, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 0, 3], [0, 1, 2, 3, 4, 6, 5], 4, 3),
  (4, [0, 1, 2, 3, 1, 1], [0, 1, 4, 2, 3, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 1, 2], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 1, 3], [0, 1, 2, 3, 4, 6, 5], 4, 3),
  (4, [0, 1, 2, 3, 2, 1], [0, 1, 2, 3, 4, 5, 6], 4, 3),
  (4, [0, 1, 2, 3, 2, 2], [0, 1, 5, 2, 3, 4, 6], 4, 3),
  (4, [0, 1, 2, 3, 2, 3], [0, 2, 5, 6, 1, 3, 4], 4, 3)
]
private def table_s5 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (5, [0, 0, 1, 2, 3, 4], [0, 3, 1, 2, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 0, 2, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 0, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 1, 3, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 2, 3, 4], [0, 1, 5, 2, 3, 4, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 0, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 1, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 2, 4], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 1], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 2], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 3], [0, 1, 2, 3, 4, 5, 6, 7], 5, 3),
  (5, [0, 1, 2, 3, 4, 4], [0, 1, 7, 2, 3, 4, 5, 6], 5, 3)
]
private def table_s6 : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [
  (6, [0, 1, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5, 6, 7, 8], 6, 3)
]

private def allTable : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) :=
  table_s2 ++ table_s3c ++ table_s3d ++ table_s4 ++ table_s5 ++ table_s6

private lemma check_s2 : table_s2.all checkRow = true := by decide
private lemma check_s3c : table_s3c.all checkRow = true := by decide
private lemma check_s3d : table_s3d.all checkRow = true := by decide
private lemma check_s4 : table_s4.all checkRow = true := by decide
private lemma check_s5 : table_s5.all checkRow = true := by decide
private lemma check_s6 : table_s6.all checkRow = true := by decide

private lemma check_all_covered :
    allRGS.all (fun p => allTable.any (fun r => r.2.1 == p && r.1 == (p.foldl max 0) + 1)) = true := by decide

private lemma check_table_all : allTable.all checkRow = true := by
  simp only [allTable, List.all_append, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨check_s2, check_s3c⟩, check_s3d⟩, check_s4⟩, check_s5⟩, check_s6⟩

/-- Check that `bs` is a valid restricted-growth continuation starting from next-available label `nb`. -/
private def isRGS : List ℕ → ℕ → Bool
  | [], _ => true
  | b :: bs, nb => (b ≤ nb) && isRGS bs (max nb (b + 1))

private def goRGS (idx nb : ℕ) (cur : List ℕ) : List (List ℕ) :=
  match idx with
  | 0 => [cur.reverse]
  | k + 1 => (List.range (nb + 1)).flatMap fun b => goRGS k (max nb (b + 1)) (b :: cur)

private lemma mem_goRGS_of_isRGS :
    ∀ (k nb : ℕ) (cur bs : List ℕ), bs.length = k → isRGS bs nb = true →
      cur.reverse ++ bs ∈ goRGS k nb cur := by
  intro k
  induction k with
  | zero =>
    intro nb cur bs hlen _
    cases bs with
    | nil => simp [goRGS]
    | cons _ _ => simp at hlen
  | succ k ih =>
    intro nb cur bs hlen hok
    cases bs with
    | nil => simp at hlen
    | cons b bs' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq] at hok
      simp only [goRGS, List.mem_flatMap, List.mem_range]
      refine ⟨b, by omega, ?_⟩
      have h := ih (max nb (b + 1)) (b :: cur) bs' hlen hok.2
      simpa [List.reverse_cons, List.append_assoc] using h

private lemma genRGS_eq_filter :
    ∀ (k nb : ℕ) (cur : List ℕ),
      genRGS k nb cur =
        (goRGS k nb cur).filter (fun p =>
          !(p.getD 0 0 == p.getD 5 0 || p.getD 1 0 == p.getD 2 0 || p.getD 3 0 == p.getD 4 0)) := by
  intro k
  induction k with
  | zero =>
    intro nb cur
    simp only [genRGS, goRGS, List.filter_cons, List.filter_nil]
    by_cases h : (cur.reverse.getD 0 0 == cur.reverse.getD 5 0 ||
        cur.reverse.getD 1 0 == cur.reverse.getD 2 0 ||
        cur.reverse.getD 3 0 == cur.reverse.getD 4 0) = true
    · simp only [h, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    · simp only [h, Bool.false_eq_true, ite_false, Bool.not_false, ite_true]
  | succ k ih =>
    intro nb cur
    simp only [genRGS, goRGS, List.filter_flatMap]
    congr 1; funext b
    exact ih (max nb (b + 1)) (b :: cur)

/-- Canonicalize a list of values into `(rgs_indices, unique_list)`. -/
private def canonStep {α : Type*} [DecidableEq α] (acc : List α) (x : α) : List α × ℕ :=
  match acc.idxOf? x with
  | some i => (acc, i)
  | none => (acc ++ [x], acc.length)

private def canonList {α : Type*} [DecidableEq α] : List α → List α → List ℕ × List α
  | acc, [] => ([], acc)
  | acc, x :: xs =>
    let (acc1, i) := canonStep acc x
    let (is, acc2) := canonList acc1 xs
    (i :: is, acc2)

private lemma canonList_sound {α : Type*} [DecidableEq α] (d : α) :
    ∀ (xs acc : List α), acc.Nodup →
      let res := canonList acc xs
      res.1.length = xs.length ∧
      isRGS res.1 acc.length = true ∧
      res.2.Nodup ∧
      acc.length ≤ res.2.length ∧
      (∀ y ∈ res.2, y ∈ acc ∨ y ∈ xs) ∧
      (∀ i, i < acc.length → res.2.getD i d = acc.getD i d) ∧
      (∀ i, i < xs.length → res.1.getD i 0 < res.2.length ∧ res.2.getD (res.1.getD i 0) d = xs.getD i d) ∧
      (∀ j, acc.length ≤ j → j < res.2.length → ∃ i, i < xs.length ∧ res.1.getD i 0 = j) := by
  intro xs
  induction xs with
  | nil =>
    intro acc hnd
    refine ⟨rfl, rfl, hnd, le_rfl, fun y hy => Or.inl hy, fun _ _ => rfl,
      fun i hi => by simp at hi, fun j h1 h2 => by dsimp [canonList] at h2; omega⟩
  | cons x xs ih =>
    intro acc hnd
    cases hidx : acc.idxOf? x with
    | some i =>
      have hi_lt : i < acc.length := (List.idxOf?_eq_some_iff.mp hidx).1
      have hi_eq : acc.getD i d = x := by
        have hget := (List.idxOf?_eq_some_iff.mp hidx).2.1
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt, Option.getD_some]
        exact hget
      have hih := ih acc hnd
      have hmax : max acc.length (i + 1) = acc.length := Nat.max_eq_left (by omega)
      simp only [canonList, canonStep, hidx]
      refine ⟨by simp [hih.1], ?_, hih.2.2.1, hih.2.2.2.1, ?_, hih.2.2.2.2.2.1, ?_, ?_⟩
      · simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq, hmax]
        exact ⟨Nat.le_of_lt hi_lt, hih.2.1⟩
      · intro y hy
        rcases hih.2.2.2.2.1 y hy with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem x h)
      · intro idx hlt
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          exact ⟨lt_of_lt_of_le hi_lt hih.2.2.2.1, by rw [hih.2.2.2.2.2.1 i hi_lt, hi_eq]⟩
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
          simp only [List.getD_cons_succ]
          exact hih.2.2.2.2.2.2.1 k hlt
      · intro j hj1 hj2
        rcases hih.2.2.2.2.2.2.2 j hj1 hj2 with ⟨k, hk, hkeq⟩
        exact ⟨k + 1, by simp; omega, by simpa using hkeq⟩
    | none =>
      have hx_not : x ∉ acc := List.idxOf?_eq_none_iff.mp hidx
      have hnd1 : (acc ++ [x]).Nodup := by
        rw [List.nodup_append]
        exact ⟨hnd, List.nodup_singleton x, fun a ha b hb hab => by
          rw [List.mem_singleton.mp hb] at hab
          exact hx_not (hab ▸ ha)⟩
      have hih := ih (acc ++ [x]) hnd1
      have hlen1 : (acc ++ [x]).length = acc.length + 1 := by simp
      have hmax : max acc.length (acc.length + 1) = acc.length + 1 := Nat.max_eq_right (Nat.le_succ _)
      simp only [canonList, canonStep, hidx]
      refine ⟨by simp [hih.1], ?_, hih.2.2.1, Nat.le_trans (Nat.le_succ _) (by
        have := hih.2.2.2.1; rw [hlen1] at this; exact this), ?_, ?_, ?_, ?_⟩
      · simp only [isRGS, Bool.and_eq_true, decide_eq_true_eq, hmax]
        exact ⟨le_rfl, by rw [← hlen1]; exact hih.2.1⟩
      · intro y hy
        rcases hih.2.2.2.2.1 y hy with h | h
        · rcases List.mem_append.mp h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp h2)))
        · exact Or.inr (List.mem_cons_of_mem x h)
      · intro i hi
        have h1 := hih.2.2.2.2.2.1 i (by rw [hlen1]; omega)
        rw [h1]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
      · intro idx hlt
        cases idx with
        | zero =>
          simp only [List.getD_cons_zero]
          refine ⟨by have := hih.2.2.2.1; rw [hlen1] at this; omega, ?_⟩
          have h1 := hih.2.2.2.2.2.1 acc.length (by rw [hlen1]; omega)
          rw [h1]
          simp [List.getD_eq_getElem?_getD]
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
          simp only [List.getD_cons_succ]
          exact hih.2.2.2.2.2.2.1 k hlt
      · intro j hj1 hj2
        by_cases hj : j = acc.length
        · subst hj
          exact ⟨0, by simp, rfl⟩
        · rcases hih.2.2.2.2.2.2.2 j (by rw [hlen1]; omega) hj2 with ⟨k, hk, hkeq⟩
          exact ⟨k + 1, by simp; omega, hkeq⟩

/-- Pair constraint satisfaction for a tuple `f : Fin (3 + s) → Fin n` on pattern `p`. -/
private def satisfiesPat {n m t s : ℕ} (c : BalancedColoring n m t) (p : List ℕ)
    (f : Fin (3 + s) → Fin n) : Prop :=
  (∀ (i : Fin 3) (j : Fin s), f ⟨i.val, by omega⟩ ≠ f ⟨3 + j.val, by omega⟩) ∧
  (∀ (h0 : p.getD 0 0 < s) (h1 : p.getD 1 0 < s),
    c.color (f ⟨0, by omega⟩) (f ⟨3 + p.getD 0 0, by omega⟩) =
    c.color (f ⟨1, by omega⟩) (f ⟨3 + p.getD 1 0, by omega⟩)) ∧
  (∀ (h2 : p.getD 2 0 < s) (h3 : p.getD 3 0 < s),
    c.color (f ⟨1, by omega⟩) (f ⟨3 + p.getD 2 0, by omega⟩) =
    c.color (f ⟨2, by omega⟩) (f ⟨3 + p.getD 3 0, by omega⟩)) ∧
  (∀ (h4 : p.getD 4 0 < s) (h5 : p.getD 5 0 < s),
    c.color (f ⟨2, by omega⟩) (f ⟨3 + p.getD 4 0, by omega⟩) =
    c.color (f ⟨0, by omega⟩) (f ⟨3 + p.getD 5 0, by omega⟩))

/-- Soundness of `findWitness`: if it returns `some (q, a1, b1)`, any solution `f` forces
`f v ∈ c.colorNeighbors (f q) (c.color (f a1) (f b1))`. -/
private lemma findWitness_sound {n m t s : ℕ} (c : BalancedColoring n m t)
    (p seen : List ℕ) (hp : p.all (fun x => x < s) = true) (hplen : p.length = 6)
    (v q a1 b1 : ℕ) (hw : findWitness p seen v = some (q, a1, b1)) :
    q ∈ seen ∧ a1 ∈ seen ∧ b1 ∈ seen ∧ q ≠ v ∧
    ∃ (hv : v < 3 + s) (hq : q < 3 + s) (ha1 : a1 < 3 + s) (hb1 : b1 < 3 + s),
      ∀ f : Fin (3 + s) → Fin n, satisfiesPat c p f →
        f ⟨v, hv⟩ ∈ c.colorNeighbors (f ⟨q, hq⟩) (c.color (f ⟨a1, ha1⟩) (f ⟨b1, hb1⟩)) := by
  have hp_lt : ∀ idx, idx < 6 → p.getD idx 0 < s := fun idx hidx => by
    have h := List.all_eq_true.mp hp
    have hlen : idx < p.length := by omega
    have hm : p[idx]'hlen ∈ p := List.getElem_mem hlen
    have : p.getD idx 0 = p[idx]'hlen := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    exact this ▸ of_decide_eq_true (h _ hm)
  have hp0 := hp_lt 0 (by omega)
  have hp1 := hp_lt 1 (by omega)
  have hp2 := hp_lt 2 (by omega)
  have hp3 := hp_lt 3 (by omega)
  have hp4 := hp_lt 4 (by omega)
  have hp5 := hp_lt 5 (by omega)
  dsimp only [findWitness] at hw
  simp only [List.findSome?_cons, List.findSome?_nil] at hw
  have handle : ∀ (x1 y1 x2 y2 : ℕ)
      (hx1 : x1 < 3) (hx2 : x2 < 3) (hy1l : 3 ≤ y1) (hy1u : y1 < 3 + s) (hy2l : 3 ≤ y2) (hy2u : y2 < 3 + s),
      (∀ f, satisfiesPat c p f →
        c.color (f ⟨x1, by omega⟩) (f ⟨y1, hy1u⟩) =
        c.color (f ⟨x2, by omega⟩) (f ⟨y2, hy2u⟩)) →
      (if seen.contains x1 && seen.contains y1 then
        if v == x2 && seen.contains y2 && y2 != v then some (y2, x1, y1)
        else if v == y2 && seen.contains x2 && x2 != v then some (x2, x1, y1)
        else none
      else if seen.contains x2 && seen.contains y2 then
        if v == x1 && seen.contains y1 && y1 != v then some (y1, x2, y2)
        else if v == y1 && seen.contains x1 && x1 != v then some (x1, x2, y2)
        else none
      else none) = some (q, a1, b1) →
      q ∈ seen ∧ a1 ∈ seen ∧ b1 ∈ seen ∧ q ≠ v ∧
      ∃ (hv : v < 3 + s) (hq : q < 3 + s) (ha1 : a1 < 3 + s) (hb1 : b1 < 3 + s),
        ∀ f : Fin (3 + s) → Fin n, satisfiesPat c p f →
          f ⟨v, hv⟩ ∈ c.colorNeighbors (f ⟨q, hq⟩) (c.color (f ⟨a1, ha1⟩) (f ⟨b1, hb1⟩)) := by
    intro x1 y1 x2 y2 hx1 hx2 hy1l hy1u hy2l hy2u hcol hif
    have hmem : ∀ u, seen.contains u = true → u ∈ seen := fun u hu => List.contains_iff_mem.mp hu
    split_ifs at hif with hA hB hC hD hE hF
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hA hB
      rcases hB with ⟨⟨hv_eq, hy2s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; omega
      refine ⟨hmem _ hy2s, hmem _ hA.1, hmem _ hA.2, hne, hv_lt, hy2u, by omega, hy1u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x2, hx2⟩ ⟨y2 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y2 - 3) = y2 by omega] using h), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨x2, by omega⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f, c.symm, (hcol f hf).symm]
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hA hC
      rcases hC with ⟨⟨hv_eq, hx2s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; exact hy2u
      refine ⟨hmem _ hx2s, hmem _ hA.1, hmem _ hA.2, hne, hv_lt, by omega, by omega, hy1u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x2, hx2⟩ ⟨y2 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y2 - 3) = y2 by omega] using h.symm), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨y2, hy2u⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f]; exact (hcol f hf).symm
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hD hE
      rcases hE with ⟨⟨hv_eq, hy1s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; omega
      refine ⟨hmem _ hy1s, hmem _ hD.1, hmem _ hD.2, hne, hv_lt, hy1u, by omega, hy2u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x1, hx1⟩ ⟨y1 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y1 - 3) = y1 by omega] using h), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨x1, by omega⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f, c.symm, hcol f hf]
    · rcases Prod.mk.inj (Option.some.inj hif) with ⟨rfl, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hD hF
      rcases hF with ⟨⟨hv_eq, hx1s⟩, hne⟩
      have hv_lt : v < 3 + s := by rw [hv_eq]; exact hy1u
      refine ⟨hmem _ hx1s, hmem _ hD.1, hmem _ hD.2, hne, hv_lt, by omega, by omega, hy2u, ?_⟩
      intro f hf
      rw [c.mem_colorNeighbors]
      refine ⟨(hf.1 ⟨x1, hx1⟩ ⟨y1 - 3, by omega⟩ |> fun h => by
        simpa [hv_eq, show 3 + (y1 - 3) = y1 by omega] using h.symm), ?_⟩
      have hv_f : f ⟨v, hv_lt⟩ = f ⟨y1, hy1u⟩ := by congr 1; exact Fin.ext hv_eq
      rw [hv_f]; exact hcol f hf
  cases h1 : (if seen.contains 0 && seen.contains (3 + p.getD 0 0) then
      if v == 1 && seen.contains (3 + p.getD 1 0) && (3 + p.getD 1 0) != v then some (3 + p.getD 1 0, 0, 3 + p.getD 0 0)
      else if v == 3 + p.getD 1 0 && seen.contains 1 && 1 != v then some (1, 0, 3 + p.getD 0 0)
      else none
    else if seen.contains 1 && seen.contains (3 + p.getD 1 0) then
      if v == 0 && seen.contains (3 + p.getD 0 0) && (3 + p.getD 0 0) != v then some (3 + p.getD 0 0, 1, 3 + p.getD 1 0)
      else if v == 3 + p.getD 0 0 && seen.contains 0 && 0 != v then some (0, 1, 3 + p.getD 1 0)
      else none
    else none) with
  | some val =>
    rw [h1] at hw; dsimp at hw; rw [Option.some.inj hw] at h1
    exact handle 0 (3 + p.getD 0 0) 1 (3 + p.getD 1 0) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun f hf => hf.2.1 hp0 hp1) h1
  | none =>
    rw [h1] at hw; dsimp at hw
    cases h2 : (if seen.contains 1 && seen.contains (3 + p.getD 2 0) then
        if v == 2 && seen.contains (3 + p.getD 3 0) && (3 + p.getD 3 0) != v then some (3 + p.getD 3 0, 1, 3 + p.getD 2 0)
        else if v == 3 + p.getD 3 0 && seen.contains 2 && 2 != v then some (2, 1, 3 + p.getD 2 0)
        else none
      else if seen.contains 2 && seen.contains (3 + p.getD 3 0) then
        if v == 1 && seen.contains (3 + p.getD 2 0) && (3 + p.getD 2 0) != v then some (3 + p.getD 2 0, 2, 3 + p.getD 3 0)
        else if v == 3 + p.getD 2 0 && seen.contains 1 && 1 != v then some (1, 2, 3 + p.getD 3 0)
        else none
      else none) with
    | some val =>
      rw [h2] at hw; dsimp at hw; rw [Option.some.inj hw] at h2
      exact handle 1 (3 + p.getD 2 0) 2 (3 + p.getD 3 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun f hf => hf.2.2.1 hp2 hp3) h2
    | none =>
      rw [h2] at hw; dsimp at hw
      have hw3 : (if seen.contains 2 && seen.contains (3 + p.getD 4 0) then
          if v == 0 && seen.contains (3 + p.getD 5 0) && (3 + p.getD 5 0) != v then some (3 + p.getD 5 0, 2, 3 + p.getD 4 0)
          else if v == 3 + p.getD 5 0 && seen.contains 0 && 0 != v then some (0, 2, 3 + p.getD 4 0)
          else none
        else if seen.contains 0 && seen.contains (3 + p.getD 5 0) then
          if v == 2 && seen.contains (3 + p.getD 4 0) && (3 + p.getD 4 0) != v then some (3 + p.getD 4 0, 0, 3 + p.getD 5 0)
          else if v == 3 + p.getD 4 0 && seen.contains 2 && 2 != v then some (2, 0, 3 + p.getD 5 0)
          else none
        else none) = some (q, a1, b1) := by
        cases h3 : (if seen.contains 2 && seen.contains (3 + p.getD 4 0) then
            if v == 0 && seen.contains (3 + p.getD 5 0) && (3 + p.getD 5 0) != v then some (3 + p.getD 5 0, 2, 3 + p.getD 4 0)
            else if v == 3 + p.getD 5 0 && seen.contains 0 && 0 != v then some (0, 2, 3 + p.getD 4 0)
            else none
          else if seen.contains 0 && seen.contains (3 + p.getD 5 0) then
            if v == 2 && seen.contains (3 + p.getD 4 0) && (3 + p.getD 4 0) != v then some (3 + p.getD 4 0, 0, 3 + p.getD 5 0)
            else if v == 3 + p.getD 4 0 && seen.contains 2 && 2 != v then some (2, 0, 3 + p.getD 5 0)
            else none
          else none) with
        | none => rw [h3] at hw; cases hw
        | some val => rw [h3] at hw; exact hw
      exact handle 2 (3 + p.getD 4 0) 0 (3 + p.getD 5 0) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (fun f hf => hf.2.2.2 hp4 hp5) hw3

open Classical in
/-- General step-induction bound for any verified row `(s, p, ord, en, et)`. -/
private lemma card_pat_solutions_le {n m t s en et : ℕ} (c : BalancedColoring n m t)
    (p ord : List ℕ) (hck : checkRow (s, p, ord, en, et) = true) :
    (Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)).card ≤
      n ^ en * t ^ et := by
  simp only [checkRow, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨hplen, hpall⟩, hordlen⟩, hordnd⟩, hordlt⟩, hcnt⟩
  let Sol : Finset (Fin (3 + s) → Fin n) := Finset.univ.filter (satisfiesPat c p)
  have hstep : ∀ (rem seen : List ℕ),
      (∀ v ∈ rem, v < 3 + s) →
      (∀ i : Fin (3 + s), i.val ∈ seen ∨ i.val ∈ rem) →
      ∀ g : Fin (3 + s) → Fin n,
        (Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i)).card ≤
          n ^ (countSteps p seen rem).1 * t ^ (countSteps p seen rem).2 := by
    intro rem
    induction rem with
    | nil =>
      intro seen _ hcov g
      have hsub : Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i) ⊆ {g} := by
        intro f hf; rw [mem_singleton]; funext i
        have hi : i.val ∈ seen := (hcov i).resolve_right (by simp)
        exact (mem_filter.mp hf).2 i hi
      calc _ ≤ ({g} : Finset _).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton g
        _ = n ^ (countSteps p seen []).1 * t ^ (countSteps p seen []).2 := by simp [countSteps]
    | cons v vs ih =>
      intro seen hremlt hcov g
      have hv_lt : v < 3 + s := hremlt v (List.mem_cons_self ..)
      let vi : Fin (3 + s) := ⟨v, hv_lt⟩
      let E := Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ seen → f i = g i)
      have hcov' : ∀ i : Fin (3 + s), i.val ∈ v :: seen ∨ i.val ∈ vs := fun i => by
        rcases hcov i with h | h
        · exact Or.inl (List.mem_cons_of_mem v h)
        · rcases List.mem_cons.mp h with heq | h'
          · exact Or.inl (heq ▸ List.mem_cons_self ..)
          · exact Or.inr h'
      have hvs_lt : ∀ w ∈ vs, w < 3 + s := fun w hw => hremlt w (List.mem_cons_of_mem v hw)
      have hfiber_le : ∀ x : Fin n,
          (E.filter (fun f => f vi = x)).card ≤
            n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 := by
        intro x
        have hsub : E.filter (fun f => f vi = x) ⊆
            Sol.filter (fun f => ∀ i : Fin (3 + s), i.val ∈ v :: seen → f i = Function.update g vi x i) := by
          intro f hf
          rcases mem_filter.mp hf with ⟨hfE, hfx⟩
          rcases mem_filter.mp hfE with ⟨hfS, hfg⟩
          refine mem_filter.mpr ⟨hfS, fun i hi => ?_⟩
          by_cases hiv : i = vi
          · subst hiv; simp [hfx]
          · rw [Function.update_of_ne hiv]
            rcases List.mem_cons.mp hi with heq | hs
            · exact absurd (Fin.ext heq) hiv
            · exact hfg i hs
        exact (Finset.card_le_card hsub).trans (ih (v :: seen) hvs_lt hcov' (Function.update g vi x))
      cases hfw : findWitness p seen v with
      | none =>
        have hpart : E.card = ∑ x : Fin n, (E.filter (fun f => f vi = x)).card := by
          simpa using (Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (3 + s) → Fin n => f vi)
            (s := E) (t := Finset.univ) (fun _ _ => mem_univ _))
        rw [hpart]
        calc ∑ x : Fin n, (E.filter (fun f => f vi = x)).card
            ≤ ∑ _x : Fin n, n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 :=
              Finset.sum_le_sum fun x _ => hfiber_le x
          _ = n * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by simp
          _ = n ^ (countSteps p seen (v :: vs)).1 * t ^ (countSteps p seen (v :: vs)).2 := by
              simp only [countSteps, hfw, pow_succ']; ring
      | some w =>
        rcases w with ⟨q, a1, b1⟩
        have hps : p.all (fun x => x < s) = true := List.all_eq_true.mpr hpall
        rcases findWitness_sound c p seen hps hplen v q a1 b1 hfw with
          ⟨hq_mem, ha1_mem, hb1_mem, _, hv', hq', ha1', hb1', hsound⟩
        let allowed := c.colorNeighbors (g ⟨q, hq'⟩) (c.color (g ⟨a1, ha1'⟩) (g ⟨b1, hb1'⟩))
        have hmap : ∀ f ∈ E, f vi ∈ allowed := fun f hf => by
          rcases mem_filter.mp hf with ⟨hfS, hfg⟩
          have hs := hsound f (mem_filter.mp hfS).2
          rw [hfg ⟨q, hq'⟩ hq_mem, hfg ⟨a1, ha1'⟩ ha1_mem, hfg ⟨b1, hb1'⟩ hb1_mem] at hs
          exact hs
        have hpart : E.card = ∑ x ∈ allowed, (E.filter (fun f => f vi = x)).card :=
          Finset.card_eq_sum_card_fiberwise (f := fun f : Fin (3 + s) → Fin n => f vi) hmap
        rw [hpart]
        calc ∑ x ∈ allowed, (E.filter (fun f => f vi = x)).card
            ≤ ∑ _x ∈ allowed, n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2 :=
              Finset.sum_le_sum fun x _ => hfiber_le x
          _ = allowed.card * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by
              simp
          _ = t * (n ^ (countSteps p (v :: seen) vs).1 * t ^ (countSteps p (v :: seen) vs).2) := by
              rw [c.card_colorNeighbors]
          _ = n ^ (countSteps p seen (v :: vs)).1 * t ^ (countSteps p seen (v :: vs)).2 := by
              simp only [countSteps, hfw, pow_succ']; ring
  have hord_cov : ∀ i : Fin (3 + s), i.val ∈ ([] : List ℕ) ∨ i.val ∈ ord := by
    intro i; right
    have hsub : ord.toFinset ⊆ Finset.range (3 + s) := fun x hx =>
      Finset.mem_range.mpr (by simpa using hordlt x (List.mem_toFinset.mp hx))
    have hcard : ord.toFinset.card = (Finset.range (3 + s)).card := by
      rw [List.toFinset_card_of_nodup (of_decide_eq_true hordnd), hordlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_range.mpr i.isLt)
  by_cases hn0 : n = 0
  · subst hn0
    have hemp : Sol = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun f _ => (f ⟨0, by omega⟩).elim0
    change Sol.card ≤ 0 ^ en * t ^ et
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hfinal := hstep ord [] (fun v hv => by simpa using hordlt v hv) hord_cov
      (fun _ => ⟨0, hpos⟩)
    rw [hcnt] at hfinal
    convert hfinal using 2
    ext f; simp [Sol]

/-! ### 4. Conflict Graph `G_A` and Exact Averaging Bounds -/

/-- Vertices outside `A` whose `a` edges into `A` have pairwise distinct colors. -/
private def Vgood {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.univ \ A).filter (fun v => ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)

/-- Conflict graph `G_A`: two distinct vertices `x, y` conflict iff `∃ u, w ∈ A, c(x,u) = c(y,w)`. -/
private def GA {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ u ∈ A, ∃ w ∈ A, c.color x u = c.color y w
  symm := ⟨fun _ _ ⟨hne, u, hu, w, hw, hc⟩ => ⟨hne.symm, w, hw, u, hu, hc.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private instance {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) :
    DecidableRel (GA c A).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ ∃ u ∈ A, ∃ w ∈ A, c.color x u = c.color y w))

/-- An independent set of size `b` inside `Vgood c A` yields a rainbow `K_{a,b}`. -/
private lemma hasRainbow_Kab_of_indepSet {n m t a b : ℕ} (c : BalancedColoring n m t)
    (A : Finset (Fin n)) (hAc : A.card = a)
    (I : Finset (Fin n)) (hIsub : I ⊆ Vgood c A) (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ (GA c A).Adj x y)
    (hb : b ≤ I.card) :
    HasRainbow c (graphKab a b) := by
  classical
  rcases Finset.exists_subset_card_eq hb with ⟨B, hBI, hBc⟩
  have hBgood : B ⊆ Vgood c A := hBI.trans hIsub
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro x hxA hxB
    exact (mem_sdiff.mp (mem_filter.mp (hBgood hxB)).1).2 hxA
  let eA : Fin a ≃ A := Fintype.equivOfCardEq (by simp [hAc])
  let eB : Fin b ≃ B := Fintype.equivOfCardEq (by simp [hBc])
  let f : Fin (a + b) → Fin n := fun i =>
    if hi : i.val < a then (eA ⟨i.val, hi⟩).1
    else (eB ⟨i.val - a, by have := i.isLt; omega⟩).1
  have hinj : Function.Injective f := by
    intro i j heq
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · dsimp [f] at heq; rw [dif_pos hi, dif_pos hj] at heq
      have := congrArg Fin.val (eA.injective (Subtype.ext heq)); exact Fin.ext this
    · exfalso; dsimp [f] at heq; rw [dif_pos hi, dif_neg hj] at heq
      exact Finset.disjoint_left.mp hdisj (eA ⟨i.val, hi⟩).2 (heq ▸ (eB ⟨j.val - a, by omega⟩).2)
    · exfalso; dsimp [f] at heq; rw [dif_neg hi, dif_pos hj] at heq
      exact Finset.disjoint_left.mp hdisj (eA ⟨j.val, hj⟩).2 (heq.symm ▸ (eB ⟨i.val - a, by omega⟩).2)
    · dsimp [f] at heq; rw [dif_neg hi, dif_neg hj] at heq
      have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this
      exact Fin.ext (by omega)
  refine ⟨⟨f, hinj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  change c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) at hcol
  -- Orient each edge so `x ∈ B, u ∈ A`.
  have horient : ∀ u v : Fin (a + b), (graphKab a b).Adj u v →
      ∃ x ∈ B, ∃ y ∈ A, s(u, v) = (if u.val < a then s(u, v) else s(v, u)) ∧
      f (if u.val < a then v else u) = x ∧ f (if u.val < a then u else v) = y ∧
      c.color (f u) (f v) = c.color x y := by
    intro u v hadj
    change (u.val < a) ≠ (v.val < a) at hadj
    by_cases hu : u.val < a
    · have hv : ¬ v.val < a := fun h => hadj (by simp [hu, h])
      refine ⟨f v, by dsimp [f]; rw [dif_neg hv]; exact (eB _).2,
              f u, by dsimp [f]; rw [dif_pos hu]; exact (eA _).2,
              by simp [hu], by simp [hu], by simp [hu], c.symm _ _⟩
    · have hv : v.val < a := by by_contra h; exact hadj (by simp [hu, h])
      refine ⟨f u, by dsimp [f]; rw [dif_neg hu]; exact (eB _).2,
              f v, by dsimp [f]; rw [dif_pos hv]; exact (eA _).2,
              by simp [hu], by simp [hu], by simp [hu], rfl⟩
  rcases horient u₁ v₁ h1 with ⟨x₁, hx₁B, y₁, hy₁A, _, hfx1, hfy1, hc1⟩
  rcases horient u₂ v₂ h2 with ⟨x₂, hx₂B, y₂, hy₂A, _, hfx2, hfy2, hc2⟩
  rw [hc1, hc2] at hcol
  have hx_eq : x₁ = x₂ := by
    by_contra hne
    exact hIind x₁ (hBI hx₁B) x₂ (hBI hx₂B) ⟨hne, y₁, hy₁A, y₂, hy₂A, hcol⟩
  subst hx_eq
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    exact (mem_filter.mp (hBgood hx₁B)).2 y₁ hy₁A y₂ hy₂A hne hcol
  subst hy_eq
  have h1x := hinj (hfx1.trans hfx2.symm)
  have h1y := hinj (hfy1.trans hfy2.symm)
  by_cases hu₁ : u₁.val < a <;> by_cases hu₂ : u₂.val < a <;>
    simp only [if_pos, hu₁, hu₂] at h1x h1y
  · exact Sym2.eq_iff.mpr (Or.inl ⟨h1y, h1x⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨h1y, h1x⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨h1x, h1y⟩)
  · exact Sym2.eq_iff.mpr (Or.inl ⟨h1x, h1y⟩)

/-- Helper: number of `a`-subsets of `Fin n` containing a fixed `k`-subset `T`. -/
private lemma card_powersetCard_superset {n a : ℕ} (T : Finset (Fin n)) (hTa : T.card ≤ a) :
    ((Finset.univ : Finset (Fin n)).powersetCard a |>.filter (fun A => T ⊆ A)).card =
      (n - T.card).choose (a - T.card) := by
  have hrhs : ((Finset.univ \ T).powersetCard (a - T.card)).card = (n - T.card).choose (a - T.card) := by
    rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (subset_univ T),
        Finset.card_univ, Fintype.card_fin]
  rw [← hrhs]
  refine Finset.card_bij (fun A _ => A \ T) ?_ ?_ ?_
  · intro A hA
    rcases mem_filter.mp hA with ⟨hAp, hTA⟩
    refine mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (subset_univ _) (Subset.refl T), ?_⟩
    have := Finset.card_sdiff_add_card_eq_card hTA
    have hAc := (mem_powersetCard.mp hAp).2
    omega
  · intro A₁ h1 A₂ h2 heq
    have hT1 := (mem_filter.mp h1).2
    have hT2 := (mem_filter.mp h2).2
    ext x; by_cases hx : x ∈ T
    · simp [hT1 hx, hT2 hx]
    · have := Finset.ext_iff.mp heq x; simpa [hx] using this
  · intro B hB
    rcases mem_powersetCard.mp hB with ⟨hBs, hBc⟩
    have hdisj : Disjoint T B := by
      rw [Finset.disjoint_left]; intro x hxT hxB
      exact (mem_sdiff.mp (hBs hxB)).2 hxT
    refine ⟨T ∪ B, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
      rw [Finset.card_union_of_disjoint hdisj, hBc]; omega⟩, subset_union_left⟩, ?_⟩
    ext x; simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨hxT | hxB, hnx⟩; exact absurd hxT hnx; exact hxB
    · intro hxB; exact ⟨Or.inr hxB, (mem_sdiff.mp (hBs hxB)).2⟩

/-- Exact binomial inequality: `(n - s).choose (a - s) * n ^ s ≤ n.choose a * a ^ s`. -/
private lemma choose_sub_mul_pow_le {n a s : ℕ} (hsa : s ≤ a) (han : a ≤ n) :
    (n - s).choose (a - s) * n ^ s ≤ n.choose a * a ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    have hstep : (n - k) * (n - (k + 1)).choose (a - (k + 1)) =
        (a - k) * (n - k).choose (a - k) := by
      have h := Nat.add_one_mul_choose_eq (n - k - 1) (a - k - 1)
      have h1 : n - k - 1 + 1 = n - k := by omega
      have h2 : a - k - 1 + 1 = a - k := by omega
      rw [h1, h2] at h
      have h3 : n - (k + 1) = n - k - 1 := by omega
      have h4 : a - (k + 1) = a - k - 1 := by omega
      rw [h3, h4]
      linarith
    have hrat : (a - k) * n ≤ a * (n - k) := by
      zify [show k ≤ a by omega, show k ≤ n by omega]; nlinarith
    have hih := ih (by omega)
    have hpos : 0 < n - k := by omega
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc (n - k) * ((n - (k + 1)).choose (a - (k + 1)) * n ^ (k + 1))
        = ((n - k) * (n - (k + 1)).choose (a - (k + 1))) * n * n ^ k := by rw [pow_succ']; ring
      _ = ((a - k) * n) * ((n - k).choose (a - k) * n ^ k) := by rw [hstep]; ring
      _ ≤ (a * (n - k)) * (n.choose a * a ^ k) := Nat.mul_le_mul hrat hih
      _ = (n - k) * (n.choose a * a ^ (k + 1)) := by rw [pow_succ']; ring

/-- Averaging lower bound on `|Vgood c A|`. -/
private lemma sum_card_Vgood_ge {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 2 ≤ a) (han : a ≤ n) :
    n.choose a * n ≤
      (∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (Vgood c A).card) +
        n.choose a * (a + a ^ 2 * t) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  let badPairs (A : Finset (Fin n)) : ℕ :=
    ∑ u₁ ∈ A, ∑ u₂ ∈ A.erase u₁,
      (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card
  have hcov : ∀ A ∈ P, n ≤ (Vgood c A).card + a + badPairs A := by
    intro A hA
    have hAc : A.card = a := (mem_powersetCard.mp hA).2
    let Vbad := (Finset.univ \ A).filter (fun v =>
      ∃ u₁ ∈ A, ∃ u₂ ∈ A, u₁ ≠ u₂ ∧ c.color v u₁ = c.color v u₂)
    have hpart : (Finset.univ \ A).card = (Vgood c A).card + Vbad.card := by
      have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ \ A)
        (p := fun v => ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)
      have heq_bad : ((Finset.univ \ A).filter (fun v => ¬ ∀ u₁ ∈ A, ∀ u₂ ∈ A, u₁ ≠ u₂ → c.color v u₁ ≠ c.color v u₂)) = Vbad := by
        ext v; simp [Vbad]
      rw [heq_bad] at hp
      exact hp.symm
    have hsd : (Finset.univ \ A).card + a = n := by
      have := Finset.card_sdiff_add_card_eq_card (subset_univ A)
      rw [hAc, Finset.card_univ, Fintype.card_fin] at this; exact this
    have hbad_le : Vbad.card ≤ badPairs A := by
      have hsub : Vbad ⊆ A.biUnion fun u₁ => (A.erase u₁).biUnion fun u₂ =>
          Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂) := by
        intro v hv
        rcases mem_filter.mp hv with ⟨hvs, u₁, h1, u₂, h2, hne, hcol⟩
        have hnv : v ∉ A := (mem_sdiff.mp hvs).2
        exact mem_biUnion.mpr ⟨u₁, h1, mem_biUnion.mpr ⟨u₂, mem_erase.mpr ⟨hne.symm, h2⟩,
          mem_filter.mpr ⟨mem_univ _, fun e => hnv (e ▸ h1), fun e => hnv (e ▸ h2), hcol⟩⟩⟩
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
    omega
  have hsum_bad : ∑ A ∈ P, badPairs A = n.choose a * (a * (a - 1) * (t - 1)) := by
    let sc (u₁ u₂ : Fin n) : ℕ :=
      (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card
    have hswap : ∑ A ∈ P, badPairs A =
        ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
          (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card * sc u₁ u₂ := by
      calc _ = ∑ A ∈ P, ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
                if u₁ ∈ A ∧ u₂ ∈ A then sc u₁ u₂ else 0 := by
              refine Finset.sum_congr rfl fun A _ => ?_
              dsimp only [badPairs, sc]
              have hinner : ∀ u₁ ∈ A,
                  ∑ u₂ ∈ A.erase u₁, (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card =
                  ∑ u₂ ∈ Finset.univ.erase u₁, (if u₁ ∈ A ∧ u₂ ∈ A then
                    (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) := by
                intro u₁ hu₁
                rw [← Finset.sum_filter]
                refine Finset.sum_congr ?_ fun _ _ => rfl
                ext u₂; simp [hu₁]
              rw [Finset.sum_congr rfl hinner]
              calc ∑ u₁ ∈ A, ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0)
                  = ∑ u₁ ∈ (Finset.univ : Finset (Fin n)).filter (· ∈ A), ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) := by
                      congr 1; ext u₁; simp
                _ = ∑ u₁ : Fin n, (if u₁ ∈ A then ∑ u₂ ∈ Finset.univ.erase u₁,
                      (if u₁ ∈ A ∧ u₂ ∈ A then (Finset.univ.filter (fun v : Fin n => v ≠ u₁ ∧ v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card else 0) else 0) :=
                      Finset.sum_filter _ _
                _ = _ := Finset.sum_congr rfl fun u₁ _ => by
                      by_cases h1 : u₁ ∈ A <;> simp [h1]
        _ = ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
              ∑ A ∈ P, if u₁ ∈ A ∧ u₂ ∈ A then sc u₁ u₂ else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hcp : ∀ u₁ : Fin n, ∀ u₂ ∈ Finset.univ.erase u₁,
        (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card = (n - 2).choose (a - 2) := by
      intro u₁ u₂ hu₂
      have hne : u₁ ≠ u₂ := (mem_erase.mp hu₂).1.symm
      have hsub := card_powersetCard_superset (n := n) (a := a) {u₁, u₂} (by rw [Finset.card_pair hne]; exact ha)
      rw [Finset.card_pair hne] at hsub
      rw [← hsub]
      congr 1; ext A; simp [P, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    have hsc_sum : ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂ = n * (n - 1) * (t - 1) := by
      have h1 : ∀ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂ = (n - 1) * (t - 1) := by
        intro u₁
        calc ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂
            = ∑ u₂ ∈ Finset.univ.erase u₁, ∑ v ∈ Finset.univ.erase u₁,
                if v ≠ u₂ ∧ c.color v u₁ = c.color v u₂ then 1 else 0 := by
                refine Finset.sum_congr rfl fun u₂ _ => ?_
                dsimp only [sc]
                rw [← Finset.card_filter]
                congr 1; ext v; simp [mem_erase]
          _ = ∑ v ∈ Finset.univ.erase u₁,
                ((Finset.univ.erase u₁).filter (fun u₂ => v ≠ u₂ ∧ c.color v u₁ = c.color v u₂)).card := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
          _ = ∑ _v ∈ Finset.univ.erase u₁, (t - 1) := by
                refine Finset.sum_congr rfl fun v hv => ?_
                have hvu : u₁ ≠ v := (mem_erase.mp hv).1.symm
                have heq : (Finset.univ.erase u₁).filter (fun u₂ => v ≠ u₂ ∧ c.color v u₁ = c.color v u₂) =
                    (c.colorNeighbors v (c.color v u₁)).erase u₁ := by
                  ext u₂; simp only [mem_filter, mem_erase, mem_univ, and_true, c.mem_colorNeighbors]
                  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3.symm⟩,
                         fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, h3.symm⟩⟩
                rw [heq, Finset.card_erase_of_mem (c.mem_colorNeighbors.mpr ⟨hvu, rfl⟩),
                    c.card_colorNeighbors]
          _ = (n - 1) * (t - 1) := by simp [Finset.card_erase_of_mem (mem_univ u₁)]
      rw [Finset.sum_congr rfl fun u₁ _ => h1 u₁]; simp; ring
    have hbinom : (n - 2).choose (a - 2) * (n * (n - 1)) = n.choose a * (a * (a - 1)) := by
      have s1 := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
      have s2 := Nat.add_one_mul_choose_eq (n - 2) (a - 2)
      have hne1 : n - 1 + 1 = n := by omega
      have hne2 : a - 1 + 1 = a := by omega
      have hne3 : n - 2 + 1 = n - 1 := by omega
      have hne4 : a - 2 + 1 = a - 1 := by omega
      rw [hne1, hne2] at s1
      rw [hne3, hne4] at s2
      calc (n - 2).choose (a - 2) * (n * (n - 1))
          = n * ((n - 1) * (n - 2).choose (a - 2)) := by ring
        _ = n * ((n - 1).choose (a - 1) * (a - 1)) := by rw [s2]
        _ = (n * (n - 1).choose (a - 1)) * (a - 1) := by ring
        _ = (n.choose a * a) * (a - 1) := by rw [s1]
        _ = n.choose a * (a * (a - 1)) := by ring
    calc ∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁,
            (P.filter (fun A => u₁ ∈ A ∧ u₂ ∈ A)).card * sc u₁ u₂
        = (n - 2).choose (a - 2) * (∑ u₁ : Fin n, ∑ u₂ ∈ Finset.univ.erase u₁, sc u₁ u₂) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u₁ _ => by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun u₂ hu₂ => by rw [hcp u₁ u₂ hu₂]
      _ = (n - 2).choose (a - 2) * (n * (n - 1)) * (t - 1) := by rw [hsc_sum]; ring
      _ = n.choose a * (a * (a - 1) * (t - 1)) := by rw [hbinom]; ring
  have hsum := Finset.sum_le_sum hcov
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hsum_bad] at hsum
  have hPcard : P.card = n.choose a := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  rw [hPcard] at hsum
  have ha_sq : a * (a - 1) * (t - 1) ≤ a ^ 2 * t := by
    calc a * (a - 1) * (t - 1) ≤ a * a * t :=
          Nat.mul_le_mul (Nat.mul_le_mul_left a (Nat.sub_le a 1)) (Nat.sub_le t 1)
      _ = a ^ 2 * t := by ring
  nlinarith

/-- Averaging upper bound on `|edgePairs (GA c A) (Vgood c A)|`. -/
private lemma sum_card_edgePairs_GA_le {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 2 ≤ a) (_han : a ≤ n) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (edgePairs (GA c A) (Vgood c A)).card ≤ n.choose a * (n * a ^ 2 * t) := by
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  let pairCnt (u w : Fin n) : ℕ :=
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w)).card
  have hpair_le : ∀ u w : Fin n, pairCnt u w ≤ m * t ^ 2 := by
    intro u w
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w) ⊆
        (Finset.univ : Finset (Fin m)).biUnion fun col =>
          c.colorNeighbors u col ×ˢ c.colorNeighbors w col := by
      intro ⟨x, y⟩ hp
      rcases (mem_filter.mp hp).2 with ⟨hxu, hyw, hcol⟩
      exact mem_biUnion.mpr ⟨c.color u x, mem_univ _,
        mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hxu, rfl⟩,
          c.mem_colorNeighbors.mpr ⟨hyw, by rw [c.symm w y, ← hcol, c.symm u x]⟩⟩⟩
    calc pairCnt u w
        ≤ ∑ col : Fin m, (c.colorNeighbors u col ×ˢ c.colorNeighbors w col).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _col : Fin m, t * t :=
          Finset.sum_congr rfl fun col _ => by
            rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]
      _ = m * t ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  have hcov : ∀ A ∈ P, (edgePairs (GA c A) (Vgood c A)).card ≤
      ∑ u ∈ A, pairCnt u u + ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w := by
    intro A _
    let S1 := A.biUnion fun u =>
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ u ∧ p.2 ≠ u ∧ c.color p.1 u = c.color p.2 u)
    let S2 := A.biUnion fun u => (A.erase u).biUnion fun w =>
      Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ u ∧ p.2 ≠ w ∧ c.color p.1 u = c.color p.2 w)
    have hsub : edgePairs (GA c A) (Vgood c A) ⊆ S1 ∪ S2 := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, _, u, huA, w, hwA, hcol⟩
      rcases mem_product.mp hprod with ⟨hx, hy⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      by_cases huw : u = w
      · subst huw
        exact mem_union_left _ (mem_biUnion.mpr ⟨u, huA,
          mem_filter.mpr ⟨mem_univ _, fun e => hxn (by dsimp at e; exact e ▸ huA),
            fun e => hyn (by dsimp at e; exact e ▸ huA), hcol⟩⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨u, huA, mem_biUnion.mpr ⟨w,
          mem_erase.mpr ⟨Ne.symm huw, hwA⟩,
          mem_filter.mpr ⟨mem_univ _, fun e => hxn (by dsimp at e; exact e ▸ huA),
            fun e => hyn (by dsimp at e; exact e ▸ hwA), hcol⟩⟩⟩)
    calc (edgePairs (GA c A) (Vgood c A)).card
        ≤ (S1 ∪ S2).card := Finset.card_le_card hsub
      _ ≤ S1.card + S2.card := Finset.card_union_le _ _
      _ ≤ ∑ u ∈ A, pairCnt u u + ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w :=
          Nat.add_le_add Finset.card_biUnion_le
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
  have h1 : ∑ A ∈ P, ∑ u ∈ A, pairCnt u u ≤ n.choose a * (a * m * t ^ 2) := by
    calc ∑ A ∈ P, ∑ u ∈ A, pairCnt u u
        ≤ ∑ A ∈ P, ∑ _u ∈ A, m * t ^ 2 :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun u _ => hpair_le u u
      _ = ∑ A ∈ P, a * (m * t ^ 2) :=
          Finset.sum_congr rfl fun A hA => by rw [Finset.sum_const, (mem_powersetCard.mp hA).2, smul_eq_mul]
      _ = n.choose a * (a * m * t ^ 2) := by
          simp only [Finset.sum_const, smul_eq_mul]
          have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hP]; ring
  have h2 : ∑ A ∈ P, ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w ≤ n.choose a * (a * (a - 1) * m * t ^ 2) := by
    calc ∑ A ∈ P, ∑ u ∈ A, ∑ w ∈ A.erase u, pairCnt u w
        ≤ ∑ A ∈ P, ∑ u ∈ A, ∑ _w ∈ A.erase u, m * t ^ 2 :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun u _ =>
            Finset.sum_le_sum fun w _ => hpair_le u w
      _ = ∑ A ∈ P, a * ((a - 1) * (m * t ^ 2)) :=
          Finset.sum_congr rfl fun A hA => by
            have hAc := (mem_powersetCard.mp hA).2
            rw [Finset.sum_congr rfl fun u hu => by
              rw [Finset.sum_const, Finset.card_erase_of_mem hu, hAc, smul_eq_mul]]
            rw [Finset.sum_const, hAc, smul_eq_mul]
      _ = n.choose a * (a * (a - 1) * m * t ^ 2) := by
          simp only [Finset.sum_const, smul_eq_mul]
          have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
          rw [hP]; ring
  have hsum := Finset.sum_le_sum hcov
  rw [Finset.sum_add_distrib] at hsum
  have htot : a * m * t ^ 2 + a * (a - 1) * m * t ^ 2 ≤ n * a ^ 2 * t := by
    have ha1 : a + a * (a - 1) = a ^ 2 := by
      have hsub : a * (a - 1) + a = a * a := by
        have := Nat.mul_succ a (a - 1)
        rw [show (a - 1).succ = a by omega] at this
        linarith
      linarith [sq a]
    have hmt : m * t ≤ n := by omega
    calc a * m * t ^ 2 + a * (a - 1) * m * t ^ 2
        = (a + a * (a - 1)) * (m * t) * t := by ring
      _ = a ^ 2 * (m * t) * t := by rw [ha1]
      _ ≤ a ^ 2 * n * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ hmt)
      _ = n * a ^ 2 * t := by ring
  calc _ ≤ n.choose a * (a * m * t ^ 2) + n.choose a * (a * (a - 1) * m * t ^ 2) :=
        hsum.trans (Nat.add_le_add h1 h2)
    _ = n.choose a * (a * m * t ^ 2 + a * (a - 1) * m * t ^ 2) := by ring
    _ ≤ n.choose a * (n * a ^ 2 * t) := Nat.mul_le_mul_left _ htot

/-- Upper bound on Type-1 triangles (at least one repeated vertex `u0=u5`, `u1=u2`, or `u3=u4`). -/
private lemma card_T1_eq_case_le {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin n)) :
    (Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A,
        q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w)).card ≤
      m * A.card ^ 3 * t ^ 3 := by
  let S := (Finset.univ : Finset (Fin m)).biUnion fun col =>
    A.biUnion fun u => A.biUnion fun v => A.biUnion fun w =>
      c.colorNeighbors u col ×ˢ (c.colorNeighbors v col ×ˢ c.colorNeighbors w col)
  have hsub : Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A,
        q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w) ⊆ S := by
    intro ⟨x, y, z⟩ hq
    rcases (mem_filter.mp hq).2 with ⟨u, hu, v, hv, w, hw, hxu, hyv, hzw, hc1, hc2⟩
    refine mem_biUnion.mpr ⟨c.color u x, mem_univ _,
      mem_biUnion.mpr ⟨u, hu, mem_biUnion.mpr ⟨v, hv, mem_biUnion.mpr ⟨w, hw, ?_⟩⟩⟩⟩
    exact mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hxu, rfl⟩,
      mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hyv, by rw [c.symm v y, ← hc1, c.symm u x]⟩,
        c.mem_colorNeighbors.mpr ⟨hzw, by rw [c.symm w z, ← hc2, c.symm u x]⟩⟩⟩
  calc _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ ∑ _col : Fin m, ∑ _u ∈ A, ∑ _v ∈ A, ∑ _w ∈ A, t * (t * t) := by
        refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun v _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ => by
                rw [Finset.card_product, Finset.card_product,
                    c.card_colorNeighbors, c.card_colorNeighbors, c.card_colorNeighbors]))))
    _ = m * A.card ^ 3 * t ^ 3 := by simp; ring

/-- List-indexed union of finsets (avoids `DecidableEq`/`toFinset` recursion on nested lists). -/
private def unionCoverList {α β : Type*} [DecidableEq β] (f : α → Finset β) : List α → Finset β
  | [] => ∅
  | r :: rs => f r ∪ unionCoverList f rs

private lemma mem_unionCoverList {α β : Type*} [DecidableEq β] (f : α → Finset β) :
    ∀ (l : List α) r q, r ∈ l → q ∈ f r → q ∈ unionCoverList f l
  | [], _, _, h, _ => by simp at h
  | hd :: tl, r, q, hr, hq => by
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact Finset.mem_union_left _ hq
    · exact Finset.mem_union_right _ (mem_unionCoverList f tl r q hr' hq)

private lemma card_unionCoverList_le {α β : Type*} [DecidableEq β] (f : α → Finset β) (g : α → ℕ)
    (hfg : ∀ r, (f r).card ≤ g r) :
    ∀ l : List α, (unionCoverList f l).card ≤ (l.map g).sum
  | [] => by simp [unionCoverList]
  | hd :: tl => by
    simp only [unionCoverList, List.map_cons, List.sum_cons]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (hfg hd) (card_unionCoverList_le f g hfg tl))

/-- Averaging upper bound on ALL ordered triangles in `GA c A` (`T1 + T2` via 87-pattern table). -/
private lemma sum_card_tri_GA_le {n m t a : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ha : 100 ≤ a) (han : a ≤ n) (hm24 : 24 ≤ m) (_ht : 1 ≤ t) :
    ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      (triFinset (GA c A) (Vgood c A)).card ≤
      n.choose a * (28 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
  classical
  let P := (Finset.univ : Finset (Fin n)).powersetCard a
  -- Type-1 set for a fixed A.
  let T1 (A : Finset (Fin n)) : Finset (Fin n × Fin n × Fin n) :=
    (triFinset (GA c A) (Vgood c A)).filter (fun q =>
      ∃ u0 ∈ A, ∃ u1 ∈ A, ∃ u2 ∈ A, ∃ u3 ∈ A, ∃ u4 ∈ A, ∃ u5 ∈ A,
        c.color q.1 u0 = c.color q.2.1 u1 ∧
        c.color q.2.1 u2 = c.color q.2.2 u3 ∧
        c.color q.2.2 u4 = c.color q.1 u5 ∧
        (u0 = u5 ∨ u1 = u2 ∨ u3 = u4))
  -- For each table row, count pairs (A, q) generated by a solution f ∈ Sol(row) with g(Fin s) ⊆ A.
  let rowContrib (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) : ℕ :=
    let (s, p, _, _, _) := row
    let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)
    (n - s).choose (a - s) * Sol.card
  let T2Sum : ℕ := ∑ A ∈ P, ((triFinset (GA c A) (Vgood c A)) \ T1 A).card
  -- Bound each T1 A by 3 * m * a^3 * t^3.
  have hT1_le : ∀ A ∈ P, (T1 A).card ≤ 3 * m * a ^ 3 * t ^ 3 := by
    intro A hA
    have hAc : A.card = a := (mem_powersetCard.mp hA).2
    let C0 := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      ∃ u ∈ A, ∃ v ∈ A, ∃ w ∈ A, q.1 ≠ u ∧ q.2.1 ≠ v ∧ q.2.2 ≠ w ∧
        c.color q.1 u = c.color q.2.1 v ∧ c.color q.1 u = c.color q.2.2 w)
    let C1 := C0.image (fun q => (q.2.1, q.1, q.2.2))
    let C2 := C0.image (fun q => (q.2.2, q.2.1, q.1))
    have hsub : T1 A ⊆ C0 ∪ (C1 ∪ C2) := by
      intro ⟨x, y, z⟩ hq
      rcases mem_filter.mp hq with ⟨htri, u0, h0, u1, h1, u2, h2, u3, h3, u4, h4, u5, h5,
        hc1, hc2, hc3, hrep⟩
      rcases mem_product.mp (mem_filter.mp htri).1 with ⟨hx, hyz⟩
      rcases mem_product.mp hyz with ⟨hy, hz⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hzn : z ∉ A := (mem_sdiff.mp (mem_filter.mp hz).1).2
      rcases hrep with rfl | rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, u0, h0, u1, h1, u4, h4,
          fun e => hxn (by dsimp at e; exact e ▸ h0), fun e => hyn (by dsimp at e; exact e ▸ h1),
          fun e => hzn (by dsimp at e; exact e ▸ h4), hc1, hc3.symm⟩)
      · refine mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(y, x, z),
          mem_filter.mpr ⟨mem_univ _, u1, h1, u0, h0, u3, h3,
            fun e => hyn (by dsimp at e; exact e ▸ h1), fun e => hxn (by dsimp at e; exact e ▸ h0),
            fun e => hzn (by dsimp at e; exact e ▸ h3), hc1.symm, hc2⟩, rfl⟩))
      · refine mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨(z, y, x),
          mem_filter.mpr ⟨mem_univ _, u3, h3, u2, h2, u5, h5,
            fun e => hzn (by dsimp at e; exact e ▸ h3), fun e => hyn (by dsimp at e; exact e ▸ h2),
            fun e => hxn (by dsimp at e; exact e ▸ h5), hc2.symm, hc3⟩, rfl⟩))
    have hc0 : C0.card ≤ m * a ^ 3 * t ^ 3 := hAc ▸ card_T1_eq_case_le c A
    have hc1 : C1.card ≤ m * a ^ 3 * t ^ 3 := Finset.card_image_le.trans hc0
    have hc2 : C2.card ≤ m * a ^ 3 * t ^ 3 := Finset.card_image_le.trans hc0
    calc (T1 A).card ≤ (C0 ∪ (C1 ∪ C2)).card := Finset.card_le_card hsub
      _ ≤ C0.card + (C1.card + C2.card) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
      _ ≤ 3 * m * a ^ 3 * t ^ 3 := by linarith
  -- Bound T2Sum by ∑ row ∈ allTable, rowContrib row via canonical RGS injection.
  have hT2_le : T2Sum ≤ (allTable.map rowContrib).sum := by
    let BigPairs : Finset (Finset (Fin n) × (Fin n × Fin n × Fin n)) :=
      P.biUnion fun A => ((triFinset (GA c A) (Vgood c A)) \ T1 A).image (fun q => (A, q))
    have hBigCard : BigPairs.card = T2Sum := by
      rw [Finset.card_biUnion]
      · exact Finset.sum_congr rfl fun A _ =>
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)
      · intro A₁ _ A₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ⟨A, q⟩ h1 h2
        rcases mem_image.mp h1 with ⟨_, _, e1⟩
        rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne ((congrArg Prod.fst e1).trans (congrArg Prod.fst e2).symm)
    rw [← hBigCard]
    let CoverOf (row : ℕ × List ℕ × List ℕ × ℕ × ℕ) :
        Finset (Finset (Fin n) × (Fin n × Fin n × Fin n)) :=
      let (s, p, _, _, _) := row
      let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n =>
        satisfiesPat c p f ∧ Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩))
      Sol.biUnion fun f =>
        let Gimg : Finset (Fin n) := Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩)
        (P.filter (fun A => Gimg ⊆ A)).image (fun A => (A, (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)))
    have hCover_card : ∀ row, (CoverOf row).card ≤ rowContrib row := by
      intro ⟨s, p, ord, en, et⟩
      dsimp only [CoverOf, rowContrib]
      let SolInj := Finset.univ.filter (fun f : Fin (3 + s) → Fin n =>
        satisfiesPat c p f ∧ Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩))
      let Sol := Finset.univ.filter (fun f : Fin (3 + s) → Fin n => satisfiesPat c p f)
      have hsub_sol : SolInj ⊆ Sol := fun f hf =>
        mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1⟩
      have hpart : ∀ f ∈ SolInj,
          ((P.filter (fun A => Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩) ⊆ A)).image
            (fun A => (A, (f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩)))).card ≤
          (n - s).choose (a - s) := by
        intro f hf
        have hinj : Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩) :=
          (mem_filter.mp hf).2.2
        let Gimg : Finset (Fin n) := Finset.univ.image (fun j : Fin s => f ⟨3 + j.val, by omega⟩)
        have hgcard : Gimg.card = s := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        refine Finset.card_image_le.trans ?_
        by_cases hsa : s ≤ a
        · have hc := card_powersetCard_superset (n := n) (a := a) Gimg (by rw [hgcard]; exact hsa)
          rw [hgcard] at hc
          exact le_of_eq (by simpa [P] using hc)
        · have hemp : P.filter (fun A => Gimg ⊆ A) = ∅ := by
            refine Finset.eq_empty_iff_forall_notMem.mpr fun A hA => ?_
            have hle := Finset.card_le_card (mem_filter.mp hA).2
            rw [hgcard, (mem_powersetCard.mp (mem_filter.mp hA).1).2] at hle
            exact hsa hle
          rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      calc (SolInj.biUnion _).card
          ≤ ∑ f ∈ SolInj, _ := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ SolInj, (n - s).choose (a - s) := Finset.sum_le_sum hpart
        _ = (n - s).choose (a - s) * SolInj.card := by simp [mul_comm]
        _ ≤ (n - s).choose (a - s) * Sol.card := Nat.mul_le_mul_left _ (Finset.card_le_card hsub_sol)
    have hBigSub : BigPairs ⊆ unionCoverList CoverOf allTable := by
      intro ⟨A, ⟨x, y, z⟩⟩ hmem
      rcases mem_biUnion.mp hmem with ⟨A', hA'P, himg⟩
      rcases mem_image.mp himg with ⟨q', hq'diff, heq⟩
      have hA_eq : A' = A := congrArg Prod.fst heq
      have hq_eq : q' = (x, y, z) := congrArg Prod.snd heq
      rw [hA_eq] at hq'diff hA'P
      rw [hq_eq] at hq'diff
      rcases mem_sdiff.mp hq'diff with ⟨htri, hnT1⟩
      rcases mem_filter.mp htri with ⟨hprod, ha1, ha2, ha3⟩
      rcases mem_product.mp hprod with ⟨hx, hyz⟩
      rcases mem_product.mp hyz with ⟨hy, hz⟩
      have hxn : x ∉ A := (mem_sdiff.mp (mem_filter.mp hx).1).2
      have hyn : y ∉ A := (mem_sdiff.mp (mem_filter.mp hy).1).2
      have hzn : z ∉ A := (mem_sdiff.mp (mem_filter.mp hz).1).2
      rcases ha1 with ⟨_, u0, hu0, u1, hu1, hc1⟩
      rcases ha2 with ⟨_, u2, hu2, u3, hu3, hc2⟩
      rcases ha3 with ⟨_, u5, hu5, u4, hu4, hc3_raw⟩
      have hc3 : c.color (x, y, z).2.2 u4 = c.color (x, y, z).1 u5 := hc3_raw.symm
      have hne05 : u0 ≠ u5 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inl e⟩)
      have hne12 : u1 ≠ u2 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inr (Or.inl e)⟩)
      have hne34 : u3 ≠ u4 := fun e => hnT1 (mem_filter.mpr
        ⟨htri, u0, hu0, u1, hu1, u2, hu2, u3, hu3, u4, hu4, u5, hu5, hc1, hc2, hc3, Or.inr (Or.inr e)⟩)
      let xs : List (Fin n) := [u0, u1, u2, u3, u4, u5]
      have hcs := canonList_sound x xs [] List.nodup_nil
      set res := canonList [] xs with hres_def
      set p := res.1
      set acc := res.2
      have hp_len : p.length = 6 := hcs.1
      have hp_rgs : isRGS p 0 = true := hcs.2.1
      have hacc_nd : acc.Nodup := hcs.2.2.1
      have hacc_inA : ∀ w ∈ acc, w ∈ A := fun w hw => by
        rcases hcs.2.2.2.2.1 w hw with h | h
        · simp at h
        · simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
      have hget : ∀ i, i < 6 → p.getD i 0 < acc.length ∧ acc.getD (p.getD i 0) x = xs.getD i x :=
        fun i hi => hcs.2.2.2.2.2.2.1 i (by simpa [xs] using hi)
      have hsurj : ∀ j, j < acc.length → ∃ i, i < 6 ∧ p.getD i 0 = j :=
        fun j hj => by simpa [xs] using hcs.2.2.2.2.2.2.2 j (Nat.zero_le j) (by simpa using hj)
      have hp_ne05 : p.getD 0 0 ≠ p.getD 5 0 := fun e => hne05 (by
        have h0 := (hget 0 (by omega)).2; have h5 := (hget 5 (by omega)).2
        rw [e] at h0; simpa [xs] using h0.symm.trans h5)
      have hp_ne12 : p.getD 1 0 ≠ p.getD 2 0 := fun e => hne12 (by
        have h1 := (hget 1 (by omega)).2; have h2 := (hget 2 (by omega)).2
        rw [e] at h1; simpa [xs] using h1.symm.trans h2)
      have hp_ne34 : p.getD 3 0 ≠ p.getD 4 0 := fun e => hne34 (by
        have h3 := (hget 3 (by omega)).2; have h4 := (hget 4 (by omega)).2
        rw [e] at h3; simpa [xs] using h3.symm.trans h4)
      have hp_mem : p ∈ allRGS := by
        dsimp only [allRGS]
        rw [genRGS_eq_filter]
        refine List.mem_filter.mpr ⟨?_, ?_⟩
        · simpa using mem_goRGS_of_isRGS 6 0 [] p hp_len hp_rgs
        · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne]
          exact ⟨⟨hp_ne05, hp_ne12⟩, hp_ne34⟩
      have hcov_p := List.all_eq_true.mp check_all_covered p hp_mem
      rcases List.any_eq_true.mp hcov_p with ⟨row, hrow_mem, hrow_eq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hrow_eq
      rcases row with ⟨s, p', ord, en, et⟩
      have hp_eq : p' = p := hrow_eq.1
      subst hp_eq
      have hs_eq : s = p.foldl max 0 + 1 := hrow_eq.2
      have hfold_lt : p.foldl max 0 < acc.length := by
        have hgen : ∀ (l : List ℕ) (init : ℕ), init < acc.length → (∀ v ∈ l, v < acc.length) →
            l.foldl max init < acc.length := by
          intro l; induction l with
          | nil => intro init hi _; exact hi
          | cons b bs ih =>
            intro init hi hall
            exact ih (max init b) (max_lt hi (hall b (List.mem_cons_self ..)))
              (fun v hv => hall v (List.mem_cons_of_mem b hv))
        have hpos_acc : 0 < acc.length := lt_of_le_of_lt (Nat.zero_le _) (hget 0 (by omega)).1
        refine hgen p 0 hpos_acc fun v hv => ?_
        rcases List.getElem_of_mem hv with ⟨idx, hidx, rfl⟩
        have h := (hget idx (by omega)).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using h
      have hle_fold : ∀ j, j < acc.length → j ≤ p.foldl max 0 := by
        intro j hj
        rcases hsurj j hj with ⟨idx, hidx, heq⟩
        have hgen : ∀ (l : List ℕ) (init : ℕ), init ≤ l.foldl max init ∧
            ∀ v ∈ l, v ≤ l.foldl max init := by
          intro l; induction l with
          | nil => intro init; exact ⟨le_rfl, fun _ h => by simp at h⟩
          | cons b bs ih =>
            intro init
            have h1 := ih (max init b)
            refine ⟨(le_max_left init b).trans h1.1, fun v hv => ?_⟩
            rcases List.mem_cons.mp hv with hv_eq | hv'
            · rw [hv_eq]; exact (le_max_right init b).trans h1.1
            · exact h1.2 v hv'
        have hidx' : idx < p.length := by omega
        have hmem_p : p.getD idx 0 ∈ p := by
          have : p.getD idx 0 = p[idx]'hidx' := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx']
          exact this ▸ List.getElem_mem hidx'
        exact heq ▸ (hgen p 0).2 _ hmem_p
      have hacc_len : acc.length = s := by
        rw [hs_eq]
        have h1 : p.foldl max 0 + 1 ≤ acc.length := hfold_lt
        have h2 : acc.length - 1 ≤ p.foldl max 0 := hle_fold (acc.length - 1) (by omega)
        omega
      -- Construct f : Fin (3 + s) → Fin n.
      let f : Fin (3 + s) → Fin n := fun i =>
        if i.val = 0 then x
        else if i.val = 1 then y
        else if i.val = 2 then z
        else acc.getD (i.val - 3) x
      have hfj : ∀ j : Fin s, f ⟨3 + j.val, by omega⟩ = acc.getD j.val x := fun j => by
        dsimp [f]; simp [show 3 + j.val ≠ 1 by omega, show 3 + j.val ≠ 2 by omega]
      have hfj_inA : ∀ j : Fin s, f ⟨3 + j.val, by omega⟩ ∈ A := fun j => by
        rw [hfj j]
        have hjlt : j.val < acc.length := by omega
        have hm : acc[j.val]'hjlt ∈ acc := List.getElem_mem hjlt
        have heq : acc.getD j.val x = acc[j.val]'hjlt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjlt]
        exact heq ▸ hacc_inA _ hm
      have hf_inj : Function.Injective (fun j : Fin s => f ⟨3 + j.val, by omega⟩) := by
        intro j1 j2 heq
        dsimp only at heq
        rw [hfj j1, hfj j2] at heq
        have h1 : j1.val < acc.length := by omega
        have h2 : j2.val < acc.length := by omega
        have e1 : acc.getD j1.val x = acc[j1.val]'h1 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
        have e2 : acc.getD j2.val x = acc[j2.val]'h2 := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
        rw [e1, e2] at heq
        have hget_eq : acc[j1.val]'h1 = acc[j2.val]'h2 := heq
        have hfin : (⟨j1.val, h1⟩ : Fin acc.length) = ⟨j2.val, h2⟩ :=
          (List.nodup_iff_injective_getElem.mp hacc_nd) hget_eq
        exact Fin.ext (Fin.mk.inj hfin)
      have hf_sat : satisfiesPat c p f := by
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro i j heq
          have hi_val : f ⟨i.val, by omega⟩ = x ∨ f ⟨i.val, by omega⟩ = y ∨ f ⟨i.val, by omega⟩ = z := by
            fin_cases i <;> simp [f]
          have hin : f ⟨3 + j.val, by omega⟩ ∈ A := hfj_inA j
          rcases hi_val with h | h | h <;> rw [h] at heq
          · exact hxn (heq ▸ hin)
          · exact hyn (heq ▸ hin)
          · exact hzn (heq ▸ hin)
        · intro h0 h1
          have e0 := (hget 0 (by omega)).2; have e1 := (hget 1 (by omega)).2
          rw [hfj ⟨p.getD 0 0, h0⟩, hfj ⟨p.getD 1 0, h1⟩, e0, e1]
          simpa [f, xs] using hc1
        · intro h2 h3
          have e2 := (hget 2 (by omega)).2; have e3 := (hget 3 (by omega)).2
          rw [hfj ⟨p.getD 2 0, h2⟩, hfj ⟨p.getD 3 0, h3⟩, e2, e3]
          simpa [f, xs] using hc2
        · intro h4 h5
          have e4 := (hget 4 (by omega)).2; have e5 := (hget 5 (by omega)).2
          rw [hfj ⟨p.getD 4 0, h4⟩, hfj ⟨p.getD 5 0, h5⟩, e4, e5]
          simpa [f, xs] using hc3
      refine mem_unionCoverList CoverOf allTable (s, p, ord, en, et) (A, (x, y, z)) hrow_mem ?_
      refine mem_biUnion.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hf_sat, hf_inj⟩, ?_⟩
      refine mem_image.mpr ⟨A, mem_filter.mpr ⟨hA'P, fun w hw => ?_⟩, ?_⟩
      · rcases mem_image.mp hw with ⟨j, _, rfl⟩; exact hfj_inA j
      · simp [f]
    exact (Finset.card_le_card hBigSub).trans (card_unionCoverList_le CoverOf rowContrib hCover_card allTable)
  -- Bound each of the 6 table groups.
  have hgroup_le : ∀ (l : List (ℕ × List ℕ × List ℕ × ℕ × ℕ)) (s0 en0 et0 : ℕ),
      l.all (fun r => checkRow r && r.1 == s0 && r.2.2.2.1 == en0 && r.2.2.2.2 == et0) = true →
      s0 ≤ en0 → s0 ≤ a →
      (l.map rowContrib).sum ≤ l.length * (n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0)) := by
    intro l s0 en0 et0 hall hs_en hs_a
    induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hall
      rcases hall with ⟨⟨⟨⟨hck, hs⟩, hen⟩, het⟩, htl⟩
      rcases hd with ⟨s, p, ord, en, et⟩
      dsimp only at hs hen het
      subst s; subst en; subst et
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 : rowContrib (s0, p, ord, en0, et0) ≤ n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0) := by
        dsimp only [rowContrib]
        have hsol := card_pat_solutions_le c p ord hck
        have hbin := choose_sub_mul_pow_le (n := n) (a := a) (s := s0) hs_a han
        calc (n - s0).choose (a - s0) * (Finset.univ.filter (fun f : Fin (3 + s0) → Fin n => satisfiesPat c p f)).card
            ≤ (n - s0).choose (a - s0) * (n ^ en0 * t ^ et0) := Nat.mul_le_mul_left _ hsol
          _ = ((n - s0).choose (a - s0) * n ^ s0) * (n ^ (en0 - s0) * t ^ et0) := by
              have : n ^ en0 = n ^ s0 * n ^ (en0 - s0) := by rw [← pow_add, show s0 + (en0 - s0) = en0 by omega]
              rw [this]; ring
          _ ≤ (n.choose a * a ^ s0) * (n ^ (en0 - s0) * t ^ et0) := Nat.mul_le_mul_right _ hbin
          _ = n.choose a * (a ^ s0 * n ^ (en0 - s0) * t ^ et0) := by ring
      have h2 := ih htl
      nlinarith
  have hs2_ck : table_s2.all (fun r => checkRow r && r.1 == 2 && r.2.2.2.1 == 3 && r.2.2.2.2 == 2) = true := by decide
  have hs3c_ck : table_s3c.all (fun r => checkRow r && r.1 == 3 && r.2.2.2.1 == 4 && r.2.2.2.2 == 2) = true := by decide
  have hs3d_ck : table_s3d.all (fun r => checkRow r && r.1 == 3 && r.2.2.2.1 == 3 && r.2.2.2.2 == 3) = true := by decide
  have hs4_ck : table_s4.all (fun r => checkRow r && r.1 == 4 && r.2.2.2.1 == 4 && r.2.2.2.2 == 3) = true := by decide
  have hs5_ck : table_s5.all (fun r => checkRow r && r.1 == 5 && r.2.2.2.1 == 5 && r.2.2.2.2 == 3) = true := by decide
  have hs6_ck : table_s6.all (fun r => checkRow r && r.1 == 6 && r.2.2.2.1 == 6 && r.2.2.2.2 == 3) = true := by decide
  have b_s2 := hgroup_le table_s2 2 3 2 hs2_ck (by omega) (by omega)
  have b_s3c := hgroup_le table_s3c 3 4 2 hs3c_ck (by omega) (by omega)
  have b_s3d := hgroup_le table_s3d 3 3 3 hs3d_ck (by omega) (by omega)
  have b_s4 := hgroup_le table_s4 4 4 3 hs4_ck (by omega) (by omega)
  have b_s5 := hgroup_le table_s5 5 5 3 hs5_ck (by omega) (by omega)
  have b_s6 := hgroup_le table_s6 6 6 3 hs6_ck (by omega) (by omega)
  have hlen_all : table_s2.length = 4 ∧ table_s3c.length = 8 ∧ table_s3d.length = 24 ∧
      table_s4.length = 38 ∧ table_s5.length = 12 ∧ table_s6.length = 1 := by decide
  rcases hlen_all with ⟨l2, l3c, l3d, l4, l5, l6⟩
  rw [l2] at b_s2; rw [l3c] at b_s3c; rw [l3d] at b_s3d
  rw [l4] at b_s4; rw [l5] at b_s5; rw [l6] at b_s6
  have hsplit_sum : ∑ A ∈ P, (triFinset (GA c A) (Vgood c A)).card =
      (∑ A ∈ P, (T1 A).card) + T2Sum := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have hsub : T1 A ⊆ triFinset (GA c A) (Vgood c A) := Finset.filter_subset _ _
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  have hT1_sum : ∑ A ∈ P, (T1 A).card ≤ n.choose a * (3 * m * a ^ 3 * t ^ 3) := by
    have hP : P.card = n.choose a := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    calc _ ≤ ∑ _A ∈ P, 3 * m * a ^ 3 * t ^ 3 := Finset.sum_le_sum hT1_le
      _ = n.choose a * (3 * m * a ^ 3 * t ^ 3) := by rw [Finset.sum_const, hP, smul_eq_mul]
  have hnt : n ≤ 2 * m * t := by
    have h1 : 1 ≤ m * t := by nlinarith
    linarith [hn]
  have hT2_final : T2Sum ≤ n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
    have hall_sum : (allTable.map rowContrib).sum =
        (table_s2.map rowContrib).sum + (table_s3c.map rowContrib).sum +
        (table_s3d.map rowContrib).sum + (table_s4.map rowContrib).sum +
        (table_s5.map rowContrib).sum + (table_s6.map rowContrib).sum := by
      simp only [allTable, List.map_append, List.sum_append]
    have h2_b : 4 * (a ^ 2 * n * t ^ 2) ≤ 8 * m * a ^ 3 * t ^ 3 := by
      have ha23 : a ^ 2 ≤ a ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
      calc 4 * (a ^ 2 * n * t ^ 2) ≤ 4 * (a ^ 3 * (2 * m * t) * t ^ 2) :=
            Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right _ (Nat.mul_le_mul ha23 hnt))
        _ = 8 * m * a ^ 3 * t ^ 3 := by ring
    have h3c_b : 8 * (a ^ 3 * n * t ^ 2) ≤ 16 * m * a ^ 3 * t ^ 3 := by
      calc 8 * (a ^ 3 * n * t ^ 2) ≤ 8 * (a ^ 3 * (2 * m * t) * t ^ 2) :=
            Nat.mul_le_mul_left 8 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hnt))
        _ = 16 * m * a ^ 3 * t ^ 3 := by ring
    have h3d_b : 24 * (a ^ 3 * t ^ 3) ≤ m * a ^ 3 * t ^ 3 := by
      calc 24 * (a ^ 3 * t ^ 3) ≤ m * (a ^ 3 * t ^ 3) := Nat.mul_le_mul_right _ hm24
        _ = m * a ^ 3 * t ^ 3 := by ring
    have h456_b : 38 * a ^ 4 + 12 * a ^ 5 + a ^ 6 ≤ 2 * a ^ 6 := by
      have h1238 : 38 + 12 * a ≤ a ^ 2 := by
        have h1 : 100 * a ≤ a * a := Nat.mul_le_mul_right a ha
        have h2 : 38 + 12 * a ≤ 100 * a := by omega
        calc 38 + 12 * a ≤ 100 * a := h2
          _ ≤ a * a := h1
          _ = a ^ 2 := (sq a).symm
      calc 38 * a ^ 4 + 12 * a ^ 5 + a ^ 6
          = (38 + 12 * a) * a ^ 4 + a ^ 6 := by ring
        _ ≤ a ^ 2 * a ^ 4 + a ^ 6 := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1238) _
        _ = 2 * a ^ 6 := by ring
    have hsum6 : (table_s2.map rowContrib).sum + (table_s3c.map rowContrib).sum +
        (table_s3d.map rowContrib).sum + (table_s4.map rowContrib).sum +
        (table_s5.map rowContrib).sum + (table_s6.map rowContrib).sum ≤
        n.choose a * (4 * (a ^ 2 * n * t ^ 2) + 8 * (a ^ 3 * n * t ^ 2) +
          24 * (a ^ 3 * t ^ 3) + (38 * a ^ 4 + 12 * a ^ 5 + a ^ 6) * t ^ 3) := by
      have hsub1 : (table_s2.map rowContrib).sum ≤ n.choose a * (4 * (a ^ 2 * n * t ^ 2)) := by
        calc _ ≤ 4 * (n.choose a * (a ^ 2 * n ^ (3 - 2) * t ^ 2)) := b_s2
          _ = n.choose a * (4 * (a ^ 2 * n * t ^ 2)) := by norm_num; ring
      have hsub2 : (table_s3c.map rowContrib).sum ≤ n.choose a * (8 * (a ^ 3 * n * t ^ 2)) := by
        calc _ ≤ 8 * (n.choose a * (a ^ 3 * n ^ (4 - 3) * t ^ 2)) := b_s3c
          _ = n.choose a * (8 * (a ^ 3 * n * t ^ 2)) := by norm_num; ring
      have hsub3 : (table_s3d.map rowContrib).sum ≤ n.choose a * (24 * (a ^ 3 * t ^ 3)) := by
        calc _ ≤ 24 * (n.choose a * (a ^ 3 * n ^ (3 - 3) * t ^ 3)) := b_s3d
          _ = n.choose a * (24 * (a ^ 3 * t ^ 3)) := by norm_num; ring
      have hsub4 : (table_s4.map rowContrib).sum ≤ n.choose a * (38 * a ^ 4 * t ^ 3) := by
        calc _ ≤ 38 * (n.choose a * (a ^ 4 * n ^ (4 - 4) * t ^ 3)) := b_s4
          _ = n.choose a * (38 * a ^ 4 * t ^ 3) := by norm_num; ring
      have hsub5 : (table_s5.map rowContrib).sum ≤ n.choose a * (12 * a ^ 5 * t ^ 3) := by
        calc _ ≤ 12 * (n.choose a * (a ^ 5 * n ^ (5 - 5) * t ^ 3)) := b_s5
          _ = n.choose a * (12 * a ^ 5 * t ^ 3) := by norm_num; ring
      have hsub6 : (table_s6.map rowContrib).sum ≤ n.choose a * (a ^ 6 * t ^ 3) := by
        calc _ ≤ 1 * (n.choose a * (a ^ 6 * n ^ (6 - 6) * t ^ 3)) := b_s6
          _ = n.choose a * (a ^ 6 * t ^ 3) := by norm_num
      have hadd := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hsub1 hsub2) hsub3) hsub4) hsub5) hsub6
      calc _ ≤ _ := hadd
        _ = n.choose a * (4 * (a ^ 2 * n * t ^ 2) + 8 * (a ^ 3 * n * t ^ 2) +
              24 * (a ^ 3 * t ^ 3) + (38 * a ^ 4 + 12 * a ^ 5 + a ^ 6) * t ^ 3) := by ring
    calc T2Sum
        ≤ (allTable.map rowContrib).sum := hT2_le
      _ = _ := hall_sum
      _ ≤ _ := hsum6
      _ ≤ n.choose a * (8 * m * a ^ 3 * t ^ 3 + 16 * m * a ^ 3 * t ^ 3 +
            m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by
          apply Nat.mul_le_mul_left
          have h456t := Nat.mul_le_mul_right (t ^ 3) h456_b
          omega
      _ = n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by ring
  rw [hsplit_sum]
  calc (∑ A ∈ P, (T1 A).card) + T2Sum
      ≤ n.choose a * (3 * m * a ^ 3 * t ^ 3) + n.choose a * (25 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) :=
        Nat.add_le_add hT1_sum hT2_final
    _ = n.choose a * (28 * m * a ^ 3 * t ^ 3 + 2 * a ^ 6 * t ^ 3) := by ring

/-- Pure-real lower bound on the expected subsampled Shearer score in the `a ≥ 100,000` regime. -/
private lemma kab_upper_target_ge_b {n m t a b : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (ha_big : 100000 ≤ a) (hb : a ≤ b)
    (hm : 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ)) :
    let L : ℝ := Real.log ((a + 2 : ℕ) : ℝ)
    let D₀ : ℝ := Real.sqrt (a : ℝ) / (10 * Real.sqrt L)
    let p : ℝ := D₀ / ((a : ℝ) ^ 2 * (t : ℝ))
    let cW : ℝ := shearerF D₀ - D₀ * shearerF' D₀
    (b : ℝ) ≤
      cW * p * ((n : ℝ) - (a : ℝ) - (a : ℝ) ^ 2 * (t : ℝ)) +
      shearerF' D₀ * p ^ 2 * ((n : ℝ) * (a : ℝ) ^ 2 * (t : ℝ)) -
      cW * p ^ 3 * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3 + 2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3) := by
  intro L D₀ p cW
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
  have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hab : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hL_ge : (115 / 10 : ℝ) ≤ L :=
    log_100000_ge.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 100000 ≤ a + 2)))
  have hL_pos : 0 < L := by linarith
  have hsqa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
  have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
  have hD₀_le : D₀ ≤ (a : ℝ) / 1000 := by
    have hsqL_ge1 : (1 : ℝ) ≤ Real.sqrt L := by
      rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
    have hsqa_le : Real.sqrt (a : ℝ) ≤ (a : ℝ) / 100 := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (10000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 10000 ≤ a)
      nlinarith
    calc D₀ = Real.sqrt (a : ℝ) / (10 * Real.sqrt L) := rfl
      _ ≤ Real.sqrt (a : ℝ) / 10 := div_le_div_of_nonneg_left hsqa_pos.le (by norm_num) (by linarith)
      _ ≤ (a : ℝ) / 1000 := by linarith
  have hln_a_ge : L - 1 / 100 ≤ Real.log (a : ℝ) := by
    have hdiff : L - Real.log (a : ℝ) = Real.log (((a + 2 : ℕ) : ℝ) / (a : ℝ)) := by
      dsimp only [L]; rw [Real.log_div (by positivity) ha_pos.ne']
    have hup : Real.log (((a + 2 : ℕ) : ℝ) / (a : ℝ)) ≤ ((a + 2 : ℕ) : ℝ) / (a : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2a : ((a + 2 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 / 100 := by
      push_cast; rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      have : (100000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_big
      linarith
    linarith
  have hln_L_le : Real.log L ≤ L / 10 + 4 / 3 := by
    have h1 : Real.log (L / 10) ≤ L / 10 - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
    linarith [log_ten_le]
  have hln_D₀_ge : (9 / 20 : ℝ) * L - 301 / 100 ≤ Real.log D₀ := by
    have hln_D₀ : Real.log D₀ = Real.log (a : ℝ) / 2 - Real.log 10 - Real.log L / 2 := by
      dsimp only [D₀]
      rw [Real.log_div hsqa_pos.ne' (by positivity),
          Real.log_mul (by norm_num) hsqL_pos.ne',
          Real.log_sqrt ha_pos.le, Real.log_sqrt hL_pos.le]
      ring
    linarith [log_ten_le]
  have hD₀_ge_8 : (8 : ℝ) ≤ D₀ := by
    have hln8_le : Real.log (8 : ℝ) ≤ 21 / 10 := by
      have h8 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; norm_num
      linarith [Real.log_two_lt_d9]
    exact (Real.log_le_log_iff (by norm_num) hD₀_pos).mp (by linarith)
  have hp0 : 0 ≤ p := by dsimp [p]; positivity
  have hD0_sq : D₀ ^ 2 = (a : ℝ) / (100 * L) := by
    dsimp only [D₀]
    rw [div_pow, mul_pow, Real.sq_sqrt ha_pos.le, Real.sq_sqrt hL_pos.le]; ring
  have hlnD5_le_L : Real.log (D₀ + 5) ≤ L := by
    refine Real.log_le_log (by linarith) ?_
    have : (100000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_big
    push_cast; linarith
  have h2f_eq : 2 * shearerF D₀ = Real.log (D₀ + 5) / (D₀ + 5) := by
    unfold shearerF; have hpos : D₀ + 5 ≠ 0 := by linarith
    field_simp [hpos]
  have hcW_le_2f : cW ≤ 2 * shearerF D₀ := by
    dsimp only [cW, shearerF, shearerF']
    have hpos : 0 < D₀ + 5 := by linarith
    have hL5_nn : 0 ≤ Real.log (D₀ + 5) := Real.log_nonneg (by linarith)
    have hdiff : 2 * (Real.log (D₀ + 5) / (2 * (D₀ + 5))) -
        (Real.log (D₀ + 5) / (2 * (D₀ + 5)) - D₀ * ((1 - Real.log (D₀ + 5)) / (2 * (D₀ + 5) ^ 2))) =
        (5 * Real.log (D₀ + 5) + D₀) / (2 * (D₀ + 5) ^ 2) := by
      field_simp [hpos.ne']; ring
    have hnn : 0 ≤ (5 * Real.log (D₀ + 5) + D₀) / (2 * (D₀ + 5) ^ 2) := by positivity
    linarith
  have hcW_le_1 : cW ≤ 1 := by
    have h3 : Real.log (D₀ + 5) / (D₀ + 5) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < D₀ + 5)]
    linarith [h2f_eq]
  have hcW_D₀_le_L : cW * D₀ ≤ L := by
    have h1 : cW ≤ Real.log (D₀ + 5) / (D₀ + 5) := by linarith [h2f_eq]
    calc cW * D₀ ≤ (Real.log (D₀ + 5) / (D₀ + 5)) * D₀ := mul_le_mul_of_nonneg_right h1 hD₀_pos.le
      _ ≤ Real.log (D₀ + 5) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          have : 0 ≤ Real.log (D₀ + 5) := Real.log_nonneg (by linarith)
          nlinarith
      _ ≤ L := hlnD5_le_L
  have hcancel : cW * p * (n : ℝ) + shearerF' D₀ * p ^ 2 * ((n : ℝ) * (a : ℝ) ^ 2 * (t : ℝ)) =
      p * (n : ℝ) * shearerF D₀ := by
    have hpa : p * ((a : ℝ) ^ 2 * (t : ℝ)) = D₀ := by
      dsimp only [p]; field_simp [ha_pos.ne', ht_pos.ne']
    calc cW * p * (n : ℝ) + shearerF' D₀ * p ^ 2 * ((n : ℝ) * (a : ℝ) ^ 2 * (t : ℝ))
        = p * (n : ℝ) * (cW + shearerF' D₀ * (p * ((a : ℝ) ^ 2 * (t : ℝ)))) := by ring
      _ = p * (n : ℝ) * (cW + D₀ * shearerF' D₀) := by rw [hpa]; ring
      _ = p * (n : ℝ) * shearerF D₀ := by dsimp only [cW]; ring
  have hmain_lb : D₀ * (m : ℝ) / (a : ℝ) ^ 2 * shearerF D₀ ≤ p * (n : ℝ) * shearerF D₀ := by
    refine mul_le_mul_of_nonneg_right ?_ (shearerF_nonneg hD₀_pos.le)
    have hn_ge : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      have : m * t ≤ n := by omega
      exact_mod_cast this
    calc D₀ * (m : ℝ) / (a : ℝ) ^ 2
        = p * ((m : ℝ) * (t : ℝ)) := by dsimp only [p]; field_simp [ha_pos.ne', ht_pos.ne']
      _ ≤ p * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge hp0
  have hloss1 : cW * p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ)) ≤ (b : ℝ) / 500 := by
    have ha_le : (a : ℝ) ≤ (a : ℝ) ^ 2 * (t : ℝ) := by
      have h1 : (1 : ℝ) ≤ (a : ℝ) * (t : ℝ) := by
        have : 1 ≤ a * t := by nlinarith
        exact_mod_cast this
      calc (a : ℝ) = (a : ℝ) * 1 := (mul_one _).symm
        _ ≤ (a : ℝ) * ((a : ℝ) * (t : ℝ)) := mul_le_mul_of_nonneg_left h1 ha_pos.le
        _ = (a : ℝ) ^ 2 * (t : ℝ) := by ring
    have hpa : p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ)) ≤ 2 * D₀ := by
      calc p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ))
          ≤ p * (2 * ((a : ℝ) ^ 2 * (t : ℝ))) := mul_le_mul_of_nonneg_left (by linarith) hp0
        _ = 2 * D₀ := by dsimp only [p]; field_simp [ha_pos.ne', ht_pos.ne']
    have hpa_nn : 0 ≤ p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ)) := by positivity
    calc cW * p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ))
        = cW * (p * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ))) := mul_assoc _ _ _
      _ ≤ 1 * (2 * D₀) := mul_le_mul hcW_le_1 hpa hpa_nn (by norm_num)
      _ ≤ (b : ℝ) / 500 := by linarith
  have hloss2 : cW * p ^ 3 * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3) ≤
      (56 / 1150 : ℝ) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2 * shearerF D₀) := by
    have hsimp : p ^ 3 * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3) =
        28 * (D₀ ^ 2 / (a : ℝ)) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2) := by
      dsimp only [p]; field_simp [ha_pos.ne', ht_pos.ne']
    have hDrat : D₀ ^ 2 / (a : ℝ) ≤ 1 / 1150 := by
      rw [hD0_sq, div_div, div_le_iff₀ (by positivity)]
      have : (1150 : ℝ) ≤ 100 * L := by linarith
      calc (a : ℝ) = (1 / 1150) * (1150 * (a : ℝ)) := by ring
        _ ≤ (1 / 1150) * (100 * L * (a : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this ha_pos.le) (by norm_num)
        _ = 1 / 1150 * ((100 * L) * (a : ℝ)) := by ring
    calc cW * p ^ 3 * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3)
        = cW * (28 * (D₀ ^ 2 / (a : ℝ)) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2)) := by rw [mul_assoc, hsimp]
      _ ≤ (2 * shearerF D₀) * (28 * (1 / 1150) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2)) :=
          mul_le_mul hcW_le_2f
            (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
            (by positivity) (by linarith [shearerF_nonneg hD₀_pos.le])
      _ = (56 / 1150 : ℝ) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2 * shearerF D₀) := by ring
  have hloss3 : cW * p ^ 3 * (2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3) ≤ (b : ℝ) / 50 := by
    have hsimp : p ^ 3 * (2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3) = 2 * D₀ ^ 3 := by
      dsimp only [p]; field_simp [ha_pos.ne', ht_pos.ne']
    calc cW * p ^ 3 * (2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3)
        = 2 * (cW * D₀) * D₀ ^ 2 := by rw [mul_assoc, hsimp]; ring
      _ ≤ 2 * L * ((a : ℝ) / (100 * L)) := by
          rw [hD0_sq]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (a : ℝ) / 50 := by field_simp [hL_pos.ne']; ring
      _ ≤ (b : ℝ) / 50 := by linarith
  have hD0_f_lb : (57 / 1000 : ℝ) * L ≤ D₀ * shearerF D₀ := by
    have hln_D5 : (187 / 1000 : ℝ) * L ≤ Real.log (D₀ + 5) :=
      le_trans (by linarith) (Real.log_le_log hD₀_pos (by linarith))
    have hfrac : (8 / 13 : ℝ) ≤ D₀ / (D₀ + 5) := by rw [le_div_iff₀ (by linarith)]; linarith
    have heq : D₀ * shearerF D₀ = (1 / 2) * (D₀ / (D₀ + 5)) * Real.log (D₀ + 5) := by
      unfold shearerF; have hpos : D₀ + 5 ≠ 0 := by linarith
      field_simp [hpos]
    rw [heq]
    have h1 : (1 / 2 : ℝ) * (8 / 13) * ((187 / 1000) * L) ≤
        (1 / 2) * (D₀ / (D₀ + 5)) * Real.log (D₀ + 5) :=
      mul_le_mul (by linarith) hln_D5 (by positivity) (by positivity)
    linarith
  have hmain_b : (119 / 100 : ℝ) * (b : ℝ) ≤
      (1 - 56 / 1150) * (D₀ * (m : ℝ) / (a : ℝ) ^ 2 * shearerF D₀) := by
    have hm_rat : 22 * (b : ℝ) / L ≤ (m : ℝ) / (a : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hL_pos (by positivity)]
      calc 22 * (b : ℝ) * (a : ℝ) ^ 2 = 22 * (a : ℝ) ^ 2 * (b : ℝ) := by ring
        _ ≤ (m : ℝ) * L := hm
    have hprod : 22 * (b : ℝ) / L * ((57 / 1000 : ℝ) * L) ≤
        (m : ℝ) / (a : ℝ) ^ 2 * (D₀ * shearerF D₀) :=
      mul_le_mul hm_rat hD0_f_lb (by positivity) (by positivity)
    have hsimpL : 22 * (b : ℝ) / L * ((57 / 1000 : ℝ) * L) = (1254 / 1000 : ℝ) * (b : ℝ) := by
      field_simp [hL_pos.ne']; ring
    have hsimpR : (m : ℝ) / (a : ℝ) ^ 2 * (D₀ * shearerF D₀) =
        D₀ * (m : ℝ) / (a : ℝ) ^ 2 * shearerF D₀ := by ring
    rw [hsimpL, hsimpR] at hprod
    linarith
  linarith [hcancel, hmain_lb, hloss1, hloss2, hloss3, hmain_b]

/-- **Universal `K_{a,b}` Upper Bound (`C_up = 22`, ALL `a ≥ 2`, ALL `b ≥ a`, ALL `t ≥ 1`)**:
Zero external citations (no Füredi, no Stirling), pure-kernel Lean 4.33.1. -/
theorem hasRainbow_Kab_upper_all {n m t a b : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (ha : 2 ≤ a) (hb : a ≤ b)
    (hm : 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ)) :
    HasRainbow c (graphKab a b) := by
  by_cases ha_big : 100000 ≤ a
  · -- Asymptotic Shearer regime (a ≥ 100,000, b ≥ a, ALL t ≥ 1).
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
    set L : ℝ := Real.log ((a + 2 : ℕ) : ℝ)
    have hL_ge : (115 / 10 : ℝ) ≤ L :=
      log_100000_ge.trans (Real.log_le_log (by norm_num)
        (by exact_mod_cast (by omega : 100000 ≤ a + 2)))
    have hL_pos : 0 < L := by linarith
    have hL_le_2a : L ≤ 2 * (a : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < ((a + 2 : ℕ) : ℝ))
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      change L ≤ ((a + 2 : ℕ) : ℝ) - 1 at h1
      push_cast at h1; linarith
    have hm_ge_11ab : 11 * a * b ≤ m := by
      have hm_nn : 0 ≤ (m : ℝ) := by positivity
      have hr : (11 * a * b : ℝ) ≤ (m : ℝ) := by
        have h1 : (m : ℝ) * L ≤ (m : ℝ) * (2 * (a : ℝ)) := mul_le_mul_of_nonneg_left hL_le_2a hm_nn
        have h2 : 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ 2 * (a : ℝ) * (m : ℝ) := by linarith
        have h3 : (2 * (a : ℝ)) * (11 * (a : ℝ) * (b : ℝ)) ≤ (2 * (a : ℝ)) * (m : ℝ) := by linarith
        exact le_of_mul_le_mul_left h3 (by linarith)
      exact_mod_cast hr
    have hm24 : 24 ≤ m := by nlinarith
    have han : a ≤ n := by nlinarith
    have hna_pos : 0 < n.choose a := Nat.choose_pos han
    set D₀ : ℝ := Real.sqrt (a : ℝ) / (10 * Real.sqrt L)
    set p : ℝ := D₀ / ((a : ℝ) ^ 2 * (t : ℝ))
    have hsqa_pos : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.mpr ha_pos
    have hsqL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
    have hD₀_pos : 0 < D₀ := by dsimp [D₀]; positivity
    have hD₀_le : D₀ ≤ (a : ℝ) / 1000 := by
      have hsqL_ge1 : (1 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      have hsqa_le : Real.sqrt (a : ℝ) ≤ (a : ℝ) / 100 := by
        rw [Real.sqrt_le_left (by positivity)]
        have : (10000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 10000 ≤ a)
        nlinarith
      calc D₀ = Real.sqrt (a : ℝ) / (10 * Real.sqrt L) := rfl
        _ ≤ Real.sqrt (a : ℝ) / 10 := div_le_div_of_nonneg_left hsqa_pos.le (by norm_num) (by linarith)
        _ ≤ (a : ℝ) / 1000 := by linarith
    have hp0 : 0 ≤ p := by dsimp [p]; positivity
    have hp1 : p ≤ 1 := by
      rw [div_le_one (by positivity)]
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
      have ha_le : (a : ℝ) ≤ (a : ℝ) ^ 2 * (t : ℝ) := by
        calc (a : ℝ) = (a : ℝ) * 1 := (mul_one _).symm
          _ ≤ (a : ℝ) * ((a : ℝ) * (t : ℝ)) := mul_le_mul_of_nonneg_left (by nlinarith) ha_pos.le
          _ = (a : ℝ) ^ 2 * (t : ℝ) := by ring
      linarith
    set cW : ℝ := shearerF D₀ - D₀ * shearerF' D₀
    have hcW_nn : 0 ≤ cW := by
      have h1 := shearerF_nonneg hD₀_pos.le
      have h2 := shearerF'_nonpos hD₀_pos.le
      nlinarith
    let P := (Finset.univ : Finset (Fin n)).powersetCard a
    let scoreA (A : Finset (Fin n)) : ℝ :=
      cW * p * ((Vgood c A).card : ℝ) +
      shearerF' D₀ * p ^ 2 * ((edgePairs (GA c A) (Vgood c A)).card : ℝ) -
      cW * p ^ 3 * ((triFinset (GA c A) (Vgood c A)).card : ℝ)
    have hV_sum : (n.choose a : ℝ) * ((n : ℝ) - (a : ℝ) - (a : ℝ) ^ 2 * (t : ℝ)) ≤
        ∑ A ∈ P, ((Vgood c A).card : ℝ) := by
      have hr : (n.choose a : ℝ) * (n : ℝ) ≤
          (∑ A ∈ P, ((Vgood c A).card : ℝ)) + (n.choose a : ℝ) * ((a : ℝ) + (a : ℝ) ^ 2 * (t : ℝ)) := by
        exact_mod_cast sum_card_Vgood_ge c hn ha han
      linarith
    have hE_sum : ∑ A ∈ P, ((edgePairs (GA c A) (Vgood c A)).card : ℝ) ≤
        (n.choose a : ℝ) * ((n : ℝ) * (a : ℝ) ^ 2 * (t : ℝ)) := by
      exact_mod_cast sum_card_edgePairs_GA_le c hn ha han
    have hT_sum : ∑ A ∈ P, ((triFinset (GA c A) (Vgood c A)).card : ℝ) ≤
        (n.choose a : ℝ) * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3 + 2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3) := by
      exact_mod_cast sum_card_tri_GA_le c hn (by omega) han hm24 ht
    set target : ℝ :=
      cW * p * ((n : ℝ) - (a : ℝ) - (a : ℝ) ^ 2 * (t : ℝ)) +
      shearerF' D₀ * p ^ 2 * ((n : ℝ) * (a : ℝ) ^ 2 * (t : ℝ)) -
      cW * p ^ 3 * (28 * (m : ℝ) * (a : ℝ) ^ 3 * (t : ℝ) ^ 3 + 2 * (a : ℝ) ^ 6 * (t : ℝ) ^ 3)
    have hsum_ge : (n.choose a : ℝ) * target ≤ ∑ A ∈ P, scoreA A := by
      have hdist : ∑ A ∈ P, scoreA A =
          cW * p * (∑ A ∈ P, ((Vgood c A).card : ℝ)) +
          shearerF' D₀ * p ^ 2 * (∑ A ∈ P, ((edgePairs (GA c A) (Vgood c A)).card : ℝ)) -
          cW * p ^ 3 * (∑ A ∈ P, ((triFinset (GA c A) (Vgood c A)).card : ℝ)) := by
        simp only [scoreA, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hdist]
      have h1 := mul_le_mul_of_nonneg_left hV_sum (mul_nonneg hcW_nn hp0)
      have h2 := mul_le_mul_of_nonpos_left hE_sum
        (mul_nonpos_of_nonpos_of_nonneg (shearerF'_nonpos hD₀_pos.le) (sq_nonneg p))
      have h3 := mul_le_mul_of_nonneg_left hT_sum (mul_nonneg hcW_nn (pow_nonneg hp0 3))
      dsimp only [target]; linarith
    have htarget_ge_b : (b : ℝ) ≤ target := kab_upper_target_ge_b hn ht ha_big hb hm
    have hexA : ∃ A ∈ P, (b : ℝ) ≤ scoreA A := by
      by_contra hall; push Not at hall
      have hPcard_nat : P.card = n.choose a := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      have hPcard : (P.card : ℝ) = (n.choose a : ℝ) := by exact_mod_cast hPcard_nat
      have hlt : ∑ A ∈ P, scoreA A < ∑ _A ∈ P, (b : ℝ) :=
        Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (hPcard_nat ▸ hna_pos)) hall
      rw [Finset.sum_const, nsmul_eq_mul, hPcard] at hlt
      have hna_pos_r : (0 : ℝ) < (n.choose a : ℝ) := by exact_mod_cast hna_pos
      have hle_sum : (n.choose a : ℝ) * (b : ℝ) ≤ ∑ A ∈ P, scoreA A :=
        (mul_le_mul_of_nonneg_left htarget_ge_b hna_pos_r.le).trans hsum_ge
      linarith
    rcases hexA with ⟨A, hAP, hAb⟩
    rcases shearer_subsample_indepSet_lb (GA c A) (Vgood c A) D₀ p hD₀_pos.le hp0 hp1 with
      ⟨I, hIsub, hIind, hIlb⟩
    have hb_le_I : b ≤ I.card := by
      have hr : (b : ℝ) ≤ (I.card : ℝ) := hAb.trans hIlb
      exact_mod_cast hr
    exact hasRainbow_Kab_of_indepSet c A (mem_powersetCard.mp hAP).2 I hIsub hIind hb_le_I
  · -- Finite range 2 ≤ a < 100,000: ln(a+2) < 22 implies a^2 * b ≤ m, apply zero-exception bound!
    have hln : Real.log ((a + 2 : ℕ) : ℝ) < 22 :=
      (Real.log_le_log (by positivity) (by exact_mod_cast (by omega : a + 2 ≤ 100002))).trans_lt
        log_100002_lt_22
    have hln_nn : 0 ≤ Real.log ((a + 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ a + 2))
    have hab_le_m : a ^ 2 * b ≤ m := by
      have hr : (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) := by
        have hm_nn : 0 ≤ (m : ℝ) := by positivity
        nlinarith
      exact_mod_cast hr
    have hbound : a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1 ≤ m := by
      have h1 : a * (a - 1) / 2 + 1 ≤ a ^ 2 := by
        have hmul : a * (a - 1) ≤ a * a := Nat.mul_le_mul_left a (Nat.sub_le a 1)
        have h2 : a * (a - 1) + 2 ≤ 2 * a ^ 2 := by
          have ha2 : 2 ≤ a ^ 2 := by nlinarith
          nlinarith [sq a]
        omega
      have h2 : a ^ 2 * (b - 1) + a ^ 2 = a ^ 2 * b := by
        have := Nat.mul_succ (a ^ 2) (b - 1)
        rw [show (b - 1).succ = b by omega] at this
        linarith
      omega
    exact TheoryOf811Ext.hasRainbow_Kab_zero_exc ha (by omega) ht hn hbound c

theorem hasBalancedRainbowPropertyAt_Kab_upper_all {a b m : ℕ}
    (ha : 2 ≤ a) (hb : a ≤ b)
    (hm : 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ)) :
    HasBalancedRainbowPropertyAt (graphKab a b) m :=
  ⟨1, fun _ ht c => hasRainbow_Kab_upper_all c (c.order_eq (by omega)) ht ha hb hm⟩

theorem fc_hasRainbow_Kab_upper_all {n m t a b : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (ha : 2 ≤ a) (hb : a ≤ b)
    (hm : 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ))
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graphKab a b).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have ha_pos : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
    have : (0 : ℝ) < (a : ℝ) ^ 2 * (b : ℝ) := by positivity
    linarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal (graphKab a b)).mp
    (hasRainbow_Kab_upper_all (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn ht ha hb hm)

/-- **Master Zero-Exception Two-Parameter Law for `K_{a,b}` (ALL `a ≥ 2, b ≥ a`)**:
`(1/46) a^2 b / ln(a+2) ≤ m₀(K_{a,b}) ≤ 22 a^2 b / ln(a+2)` (with `∀ t ≥ 1` on the upper bound!). -/
theorem kab_two_parameter_matching_law {a b : ℕ} (ha : 2 ≤ a) (hb : a ≤ b) :
    (∀ m : ℕ, 1 ≤ m → 46 * (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ) ≤ (a : ℝ) ^ 2 * (b : ℝ) →
      ¬ HasBalancedRainbowPropertyAt (graphKab a b) m) ∧
    (∀ m : ℕ, 22 * (a : ℝ) ^ 2 * (b : ℝ) ≤ (m : ℝ) * Real.log ((a + 2 : ℕ) : ℝ) →
      ∀ t : ℕ, 1 ≤ t → ∀ c : BalancedColoring (m * t + 1) m t, HasRainbow c (graphKab a b)) :=
  ⟨fun _ hm_pos hm => not_hasBalancedRainbowPropertyAt_Kab_lower_all ha hb hm_pos hm,
   fun _ hm _ ht c => hasRainbow_Kab_upper_all c rfl ht ha hb hm⟩

end Erdos811.KabMatchingLaw

