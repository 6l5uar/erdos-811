import Erdos811.IteratedAugmentingPacking
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Superlinear `K_{2, b}`-Deletion Iterated Book Packing (`SuperlinearBookPacking.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), `Real.rpow`-free.

Generalizes Wave 1's fixed `4/5` iterated `K_{2, b}`-deletion packing engine
(`IteratedAugmentingPacking.lean`) to arbitrary `(1 - 1/K)` precision (`K ≥ 4`)
and establishes the **exact algebraic criterion** and **universal logarithmic saving**
for ALL book packings `r B_b` (`b ≥ 2`):

1. **`book_superlinear_iterated_packing_master`** (+ `fc_hasRainbow_r_Bb_superlinear_master`):
   For all `b ≥ 2`, `1 ≤ w_num < w_den` with `(b - 1)^(b - 1) * w_den^(b - 1) < 2 * b^(b + 1) * w_num^(b - 1)`:
   `∃ r₀, ∀ r ≥ r₀, ∀ m, (2b + 1) * w_den * r ≤ (w_den - w_num) * m → HasBalancedRainbowPropertyAt (r B_b) m`.
2. **`book_superlinear_log_saving_all_b`** (+ `fc_hasRainbow_r_Bb_log_saving_all_b`):
   For ALL `b ≥ 2`:
   `∃ r₀, ∀ r ≥ r₀, ∀ m, (2b + 1) * (1 + b / ln(2b²)) * r ≤ m → HasBalancedRainbowPropertyAt (r B_b) m`.
3. **`hasBalancedRainbowPropertyAt_r_K4Minus_limit_16_3`** (+ `fc_hasRainbow_r_K4Minus_limit_16_3`):
   Exact limiting slope `16/3 = 5.3333... r` for `r K_4^-` (`∀ p q, 16q < 3p`).
4. **`hasBalancedRainbowPropertyAt_r_B3_8334r`** (+ `fc_hasRainbow_r_B3_8334r`):
   `25 * r ≤ 3 * m` (`8.3333 r` for `r B_3`, beating Wave 1's `8.75 r` and Paper IV's `13 r`).
5. **`hasBalancedRainbowPropertyAt_r_B4_11843r`** (+ `fc_hasRainbow_r_B4_11843r`):
   `225 * r ≤ 19 * m` (`11.8421 r` for `r B_4`).
-/

namespace Erdos811.SuperlinearBookPacking

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.UniversalPackingLaw Erdos811.AugmentingPackingLaw
open Erdos811.UniversalAugmentingPacking Erdos811.IteratedAugmentingPacking
open scoped BigOperators Classical

/-! ### 1. Parametric `(1 - 1/K)` Book Hom & Error Lemmas -/

private lemma book_hom_lb_eps {n m t b K W_card M_cap : ℕ}
    (hn : n = m * t + 1) (hm_pos : 0 < m) (ht_pos : 0 < t)
    (hK : 4 ≤ K) (h2Kb : 2 * K * b ≤ t)
    (hM_eq_nat : M_cap = n * t * (W_card * t) ^ b) :
    (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (n : ℝ) ^ (2 + b) * (((W_card * t : ℕ) : ℝ) / (n : ℝ)) ^ (2 * b) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hmtn : 1 - (1 : ℝ) / (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) :=
    one_sub_inv_t_le_mt_div_n hn hm_pos ht_pos
  have hbern : 1 - (b : ℝ) / (t : ℝ) ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b := by
    have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 : ℝ) / (t : ℝ)) by linarith only [ht1]) b
    have h2 := pow_le_pow_left₀ (by linarith only [ht1]) hmtn b
    rw [← sub_eq_add_neg] at h1
    have heq : 1 + (b : ℝ) * -((1 : ℝ) / (t : ℝ)) = 1 - (b : ℝ) / (t : ℝ) := by ring
    linarith only [h1, h2, heq]
  have heps : 1 - (1 : ℝ) / (2 * (K : ℝ)) ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b := by
    have h2K : 2 * (K : ℝ) * (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast h2Kb
    have hbt : (b : ℝ) / (t : ℝ) ≤ 1 / (2 * (K : ℝ)) := by
      rw [div_le_div_iff₀ ht_r (by positivity)]
      linarith only [h2K]
    linarith only [hbern, hbt]
  have hM_eq : (M_cap : ℝ) = (n : ℝ) * (t : ℝ) * ((W_card : ℝ) * (t : ℝ)) ^ b := by
    rw [hM_eq_nat]; push_cast; ring
  have hcomb : ((W_card : ℝ) / (m : ℝ)) ^ b * ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b =
      ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ b := by
    rw [← mul_pow]; congr 1; field_simp [hm_r.ne']
  have hid : ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) =
      (m : ℝ) * (t : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by
    rw [mul_comm (((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b), hcomb, hM_eq,
        show (2 * b : ℕ) = b + b by omega, pow_add]
    have ht_pow : ((W_card : ℝ) * (t : ℝ)) ^ b = ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ b * (n : ℝ) ^ b := by
      rw [div_pow, div_mul_cancel₀ _ (pow_pos hn_r b).ne']
    rw [ht_pow]; ring
  have hkab_rw : (n : ℝ) ^ (2 + b) * (((W_card * t : ℕ) : ℝ) / (n : ℝ)) ^ (2 * b) =
      (n : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by
    rw [Nat.cast_mul, show 2 + b = 1 + 1 + b by omega, pow_add, pow_add, pow_one]
  have hmt_le_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith only [this]
  have hstep1 : (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    have hnn : 0 ≤ ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by positivity
    have := mul_le_mul_of_nonneg_right heps hnn
    linarith only [this]
  have hstep2 : (m : ℝ) * (t : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) ≤
      (n : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by
    have hnn : 0 ≤ (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by positivity
    have := mul_le_mul_of_nonneg_right hmt_le_n hnn
    linarith only [this]
  exact (hstep1.trans_eq hid).trans (hstep2.trans_eq hkab_rw.symm)

private lemma book_error_bound_eps {n m t b e s Q K w_num w_den W_card M_cap : ℕ}
    (hn : n = m * t + 1) (hm_pos : 0 < m) (ht_pos : 0 < t)
    (hK : 4 ≤ K) (hwn : 1 ≤ w_num) (hwd_pos : 1 ≤ w_den) (hbt : b ≤ t) (hs_le_m : s ≤ m)
    (hM_eq_nat : M_cap = n * t * (W_card * t) ^ b)
    (hw_min_le : (w_num : ℝ) / (w_den : ℝ) ≤ (W_card : ℝ) / (m : ℝ))
    (hC1_nat : 12 * K * w_den ^ (2 * b) * ((Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2) ≤ t)
    (hC2_nat : 12 * K * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2) ≤ m) :
    (m : ℝ) * (((s : ℝ) * ((2 + b : ℕ) : ℝ) + (Q : ℝ) * ((2 + b : ℕ) : ℝ)) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) +
        (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) ^ 2) +
      (((2 + b).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (s : ℝ) * ((2 + b : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) * (t : ℝ) ≤
      (1 / (2 * (K : ℝ))) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
  let V : ℕ := 2 + b
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hs_le_mr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
  have hmt_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith only [this]
  have hnb_le : (n : ℝ) ^ b ≤ 3 * ((m : ℝ) * (t : ℝ)) ^ b := by
    have hn_eq : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have h1 : (n : ℝ) / ((m : ℝ) * (t : ℝ)) ≤ Real.exp (1 / ((m : ℝ) * (t : ℝ))) := by
      rw [hn_eq, add_div, div_self (mul_pos hm_r ht_r).ne', add_comm]
      exact Real.add_one_le_exp _
    have h2 := pow_le_pow_left₀ (by positivity) h1 b
    rw [div_pow, ← Real.exp_nat_mul] at h2
    have hb_mt : (b : ℝ) * (1 / ((m : ℝ) * (t : ℝ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (mul_pos hm_r ht_r)]
      exact_mod_cast (show b ≤ m * t by nlinarith)
    have h3 : Real.exp ((b : ℝ) * (1 / ((m : ℝ) * (t : ℝ)))) ≤ 3 :=
      (Real.exp_le_exp.mpr hb_mt).trans (by linarith only [Real.exp_one_lt_d9])
    have h4 := h2.trans h3
    rwa [div_le_iff₀ (pow_pos (mul_pos hm_r ht_r) b)] at h4
  have hM_lb : (n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b ≤ (w_den : ℝ) ^ b * (M_cap : ℝ) := by
    have hM_eq : (M_cap : ℝ) = (n : ℝ) * (t : ℝ) * ((W_card : ℝ) * (t : ℝ)) ^ b := by
      rw [hM_eq_nat]; push_cast; ring
    rw [hM_eq]
    have hwd_le_r : (m : ℝ) ≤ (w_den : ℝ) * (W_card : ℝ) := by
      have h1 : (w_num : ℝ) * (m : ℝ) ≤ (W_card : ℝ) * (w_den : ℝ) := by
        have := hw_min_le
        rw [div_le_div_iff₀ (by exact_mod_cast hwd_pos) hm_r] at this
        exact this
      have hwn1 : (1 : ℝ) ≤ (w_num : ℝ) := by exact_mod_cast hwn
      have hm_le_wm : (m : ℝ) ≤ (w_num : ℝ) * (m : ℝ) := le_mul_of_one_le_left hm_r.le hwn1
      linarith only [hm_le_wm, h1]
    have hpb : ((m : ℝ) * (t : ℝ)) ^ b ≤ (w_den : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ)) ^ b := by
      have hmt_le : (m : ℝ) * (t : ℝ) ≤ (w_den : ℝ) * ((W_card : ℝ) * (t : ℝ)) := by
        have h1 : (m : ℝ) * (t : ℝ) ≤ ((w_den : ℝ) * (W_card : ℝ)) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right hwd_le_r ht_r.le
        linarith only [h1]
      exact (pow_le_pow_left₀ (by positivity) hmt_le b).trans_eq (mul_pow _ _ _)
    calc (n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b
        ≤ (n : ℝ) * (t : ℝ) * ((w_den : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ)) ^ b) :=
            mul_le_mul_of_nonneg_left hpb (by positivity)
      _ = _ := by ring
  have hwb_lb : ((w_den : ℝ) ^ b)⁻¹ ≤ ((w_num : ℝ) / (w_den : ℝ)) ^ b := by
    rw [div_pow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (one_le_pow₀ (by exact_mod_cast hwn)) (by positivity)
  have hn1 : (n : ℝ) ^ (b + 1) = (n : ℝ) * (n : ℝ) ^ b := pow_succ' (n : ℝ) b
  rw [hn1]
  have hA_t : (m : ℝ) * (((s : ℝ) * (V : ℝ) + (Q : ℝ) * (V : ℝ)) * (V : ℝ) * (n : ℝ) ^ b * (t : ℝ)) +
      ((V.choose 2 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) ^ b) +
      (s : ℝ) * (V : ℝ) * (V : ℝ) * ((n : ℝ) * (n : ℝ) ^ b) ≤
      (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b := by
    have h2 : (s : ℝ) + (Q : ℝ) ≤ ((Q + 1 : ℕ) : ℝ) * (m : ℝ) := by
      have hQm : (Q : ℝ) ≤ (Q : ℝ) * (m : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg Q) hm1_r
      push_cast; linarith only [hs_le_mr, hQm]
    have h3 : ((V.choose 2 : ℕ) : ℝ) * (n : ℝ) + (s : ℝ) * (V : ℝ) * (V : ℝ) * (n : ℝ) ≤
        (((V.choose 2 : ℕ) : ℝ) + (V : ℝ) * (V : ℝ)) * (m : ℝ) * (n : ℝ) := by
      have hc : ((V.choose 2 : ℕ) : ℝ) ≤ ((V.choose 2 : ℕ) : ℝ) * (m : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hm1_r
      have hsV : (s : ℝ) * (V : ℝ) * (V : ℝ) ≤ (m : ℝ) * (V : ℝ) * (V : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le_mr (Nat.cast_nonneg V)) (Nat.cast_nonneg V)
      have := mul_le_mul_of_nonneg_right (add_le_add hc hsV) hn_r.le
      linarith only [this]
    have h4 : (m : ℝ) * (((s : ℝ) * (V : ℝ) + (Q : ℝ) * (V : ℝ)) * (V : ℝ) * (t : ℝ)) ≤
        ((Q + 1 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) * (m : ℝ) * (n : ℝ) := by
      calc _ = ((s : ℝ) + (Q : ℝ)) * (V : ℝ) * (V : ℝ) * ((m : ℝ) * (t : ℝ)) := by ring
        _ ≤ (((Q + 1 : ℕ) : ℝ) * (m : ℝ)) * (V : ℝ) * (V : ℝ) * (n : ℝ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity))
              hmt_n (by positivity) (by positivity)
        _ = _ := by ring
    have h34 := mul_le_mul_of_nonneg_right (add_le_add h4 h3) (pow_nonneg hn_r.le b)
    push_cast at h34 ⊢
    linarith only [h34]
  have hB_m : (m : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) ^ 2) +
      ((e.choose 2 : ℕ) : ℝ) * ((n : ℝ) * (n : ℝ) ^ b) * (t : ℝ) ≤
      ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b := by
    have h1 : (m : ℝ) * (t : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ)) ≤
        (n : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ)) :=
      mul_le_mul_of_nonneg_right hmt_n (by positivity)
    linarith only [h1]
  have hC1 : 12 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) * (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) ≤ (t : ℝ) := by
    exact_mod_cast hC1_nat
  have hC2 : 12 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) ≤ (m : ℝ) := by
    exact_mod_cast hC2_nat
  have hwd_b_pos : (0 : ℝ) < (w_den : ℝ) ^ b := by positivity
  have hwd_2b_eq : (w_den : ℝ) ^ (2 * b) = (w_den : ℝ) ^ b * (w_den : ℝ) ^ b := by
    rw [show 2 * b = b + b by omega, pow_add]
  have hLHS_1 : (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b ≤
      (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by
    have h1 : 4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
        ((((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) ≤
        (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
      calc _ = (4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) := by ring
        _ ≤ (4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * (3 * ((m : ℝ) * (t : ℝ)) ^ b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hnb_le (mul_nonneg hm_r.le hn_r.le)) (by positivity)
        _ = (12 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by ring
        _ ≤ (t : ℝ) * ((m : ℝ) * (n : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
              mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ = (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by ring
    have h2 : (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) ≤
        (m : ℝ) * ((w_den : ℝ) ^ b * (M_cap : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_lb hm_r.le
    have h3 : 4 * (K : ℝ) * (w_den : ℝ) ^ b *
        ((((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) ≤
        (m : ℝ) * (M_cap : ℝ) := by
      have h12 := h1.trans h2
      rw [hwd_2b_eq] at h12
      exact le_of_mul_le_mul_left (by linarith only [h12]) hwd_b_pos
    rw [show (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) =
        ((m : ℝ) * (M_cap : ℝ)) / (4 * (K : ℝ) * (w_den : ℝ) ^ b) by field_simp [hK_r.ne', hwd_b_pos.ne'],
        le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hLHS_2 : ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b ≤
      (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by
    have h1 : 4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
        (((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) ≤
        (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
      calc _ = (4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) := by ring
        _ ≤ (4 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * (3 * ((m : ℝ) * (t : ℝ)) ^ b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hnb_le (mul_nonneg hn_r.le ht_r.le)) (by positivity)
        _ = (12 * (K : ℝ) * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by ring
        _ ≤ (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
              mul_le_mul_of_nonneg_right hC2 (by positivity)
    have h2 : (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) ≤
        (m : ℝ) * ((w_den : ℝ) ^ b * (M_cap : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_lb hm_r.le
    have h3 : 4 * (K : ℝ) * (w_den : ℝ) ^ b *
        (((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) ≤
        (m : ℝ) * (M_cap : ℝ) := by
      have h12 := h1.trans h2
      rw [hwd_2b_eq] at h12
      exact le_of_mul_le_mul_left (by linarith only [h12]) hwd_b_pos
    rw [show (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) =
        ((m : ℝ) * (M_cap : ℝ)) / (4 * (K : ℝ) * (w_den : ℝ) ^ b) by field_simp [hK_r.ne', hwd_b_pos.ne'],
        le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hwb_scale : (1 / (2 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) ≤
      (1 / (2 * (K : ℝ))) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    have := mul_le_mul_of_nonneg_right hwb_lb (mul_nonneg hm_r.le (Nat.cast_nonneg (α := ℝ) M_cap))
    have hscale := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 / (2 * (K : ℝ)) by positivity)
    linarith only [hscale]
  have hcoef : (1 / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ))) = 1 / (2 * (K : ℝ)) := by
    field_simp [hK_r.ne']; ring
  have hsum12 := add_le_add hLHS_1 hLHS_2
  have hsum12_eq : (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) +
      (1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) =
      (1 / (2 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by
    calc _ = (1 / (4 * (K : ℝ)) + 1 / (4 * (K : ℝ))) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by ring
      _ = _ := by rw [hcoef]
  linarith only [hA_t, hB_m, hsum12, hsum12_eq, hwb_scale]

/-- Abstract single-step algebraic inequality for the `(1 - 1/K)` book iteration
(kept separate from `augStep` so `whnf` never unfolds the recursive definition). -/
private lemma book_iter_step_eps {b w_num w_den K n m t s Q W0_card st_A st_W st'_A M_cap H_thresh hcount : ℕ}
    (hn : n = m * t + 1) (hm_pos : 0 < m) (ht_pos : 0 < t)
    (hK : 4 ≤ K) (hwn : 1 ≤ w_num) (hwd_pos : 1 ≤ w_den)
    (h2Kb : 2 * K * b ≤ t) (hs_lt : s < m)
    (hM_eq : M_cap = n * t * (st_W * t) ^ b)
    (hH_eq : H_thresh = (s * (2 + b) + Q * (2 + b)) * (2 + b) * n ^ b * t +
      Q * (2 * b) * n ^ b * t ^ 2)
    (hW0_lb : w_num * m ≤ w_den * W0_card)
    (hW_eq : st_W = W0_card + 2 * b * st_A)
    (hC1_nat : 12 * K * w_den ^ (2 * b) * ((Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2) ≤ t)
    (hC2_nat : 12 * K * w_den ^ (2 * b) * (Q * (2 * b) + (2 * b + 1).choose 2) ≤ m)
    (hstep : hcount ≤ st'_A * M_cap + m * H_thresh +
      ((2 + b).choose 2 + s * (2 + b) * (2 + b)) * n ^ (b + 1) +
      (2 * b + 1).choose 2 * n ^ (b + 1) * t)
    (hhom_lb : (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (hcount : ℝ)) :
    (1 - (1 : ℝ) / (K : ℝ)) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * ((st_A : ℝ) / (m : ℝ))) ^ b ≤
      (st'_A : ℝ) / (m : ℝ) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have h0 : (w_num : ℝ) / (w_den : ℝ) ≤ (W0_card : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hwd_pos) hm_r, mul_comm _ (w_den : ℝ)]
    exact_mod_cast hW0_lb
  have hW_r : (st_W : ℝ) = (W0_card : ℝ) + (2 * b : ℝ) * (st_A : ℝ) := by exact_mod_cast hW_eq
  have hw_d_ge : (w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * ((st_A : ℝ) / (m : ℝ)) ≤ (st_W : ℝ) / (m : ℝ) := by
    rw [hW_r, add_div, mul_div_assoc]; linarith only [h0]
  have hw_min_le : (w_num : ℝ) / (w_den : ℝ) ≤ (st_W : ℝ) / (m : ℝ) :=
    le_trans (le_add_of_nonneg_right (by positivity)) hw_d_ge
  have herr_tot : (m : ℝ) * (H_thresh : ℝ) +
      (((2 + b).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (s : ℝ) * ((2 + b : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (((2 * b + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) * (t : ℝ) ≤
      (1 / (2 * (K : ℝ))) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    have hH_r : (H_thresh : ℝ) =
        ((s : ℝ) * ((2 + b : ℕ) : ℝ) + (Q : ℝ) * ((2 + b : ℕ) : ℝ)) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) +
        (Q : ℝ) * ((2 * b : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) ^ 2 := by
      rw [hH_eq]; push_cast; ring
    rw [hH_r]
    exact book_error_bound_eps (e := 2 * b + 1) hn hm_pos ht_pos hK hwn hwd_pos
      (by have := h2Kb; nlinarith) hs_lt.le hM_eq hw_min_le hC1_nat (by simpa using hC2_nat)
  have hcast : (hcount : ℝ) ≤
      (st'_A : ℝ) * (M_cap : ℝ) +
      (m : ℝ) * (H_thresh : ℝ) +
      (((2 + b).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (s : ℝ) * ((2 + b : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (((2 * b + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) * (t : ℝ) := by
    have h1 : (hcount : ℝ) ≤
        ((st'_A * M_cap + m * H_thresh +
          ((2 + b).choose 2 + s * (2 + b) * (2 + b)) * n ^ (b + 1) +
          (2 * b + 1).choose 2 * n ^ (b + 1) * t : ℕ) : ℝ) := Nat.cast_le.mpr hstep
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h1 ⊢
    linarith only [h1]
  have hstep_r : (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (st'_A : ℝ) * (M_cap : ℝ) +
      (1 / (2 * (K : ℝ))) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    linarith only [hhom_lb, hcast, herr_tot]
  have hM_pos : (0 : ℝ) < (M_cap : ℝ) := by
    have hW_pos : 0 < st_W := by
      have : 0 < (w_num : ℝ) / (w_den : ℝ) := by positivity
      have : 0 < (st_W : ℝ) / (m : ℝ) := this.trans_le hw_min_le
      have : 0 < (st_W : ℝ) := (div_pos_iff_of_pos_right hm_r).mp this
      exact_mod_cast this
    rw [hM_eq]
    exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega : 0 < n) ht_pos) (pow_pos (Nat.mul_pos hW_pos ht_pos) b))
  have hwb_mono : ((w_num : ℝ) / (w_den : ℝ)) ^ b ≤ ((st_W : ℝ) / (m : ℝ)) ^ b :=
    pow_le_pow_left₀ (by positivity) hw_min_le b
  have hwd_mono : ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * ((st_A : ℝ) / (m : ℝ))) ^ b ≤ ((st_W : ℝ) / (m : ℝ)) ^ b :=
    pow_le_pow_left₀ (by positivity) hw_d_ge b
  rw [le_div_iff₀ hm_r]
  have hcoef_K : (1 - (1 : ℝ) / (2 * (K : ℝ))) - (1 / (2 * (K : ℝ))) = 1 - (1 : ℝ) / (K : ℝ) := by
    field_simp [hK_r.ne']; ring
  have hsub1 : (1 - (1 : ℝ) / (K : ℝ)) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (st'_A : ℝ) * (M_cap : ℝ) := by
    have hwb_m : (1 / (2 * (K : ℝ))) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        (1 / (2 * (K : ℝ))) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwb_mono (by positivity)) hm_r.le) hM_pos.le
    have hdiff : (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) -
        (1 / (2 * (K : ℝ))) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) =
        (1 - (1 : ℝ) / (K : ℝ)) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
      calc _ = ((1 - (1 : ℝ) / (2 * (K : ℝ))) - (1 / (2 * (K : ℝ)))) *
              ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by ring
        _ = _ := by rw [hcoef_K]
    linarith only [hstep_r, hwb_m, hdiff]
  have hK_nn : 0 ≤ 1 - (1 : ℝ) / (K : ℝ) := by
    have h1K : (1 : ℝ) / (K : ℝ) ≤ 1 := (div_le_one hK_r).mpr (by exact_mod_cast (by omega : 1 ≤ K))
    linarith only [h1K]
  have hsub2 : (1 - (1 : ℝ) / (K : ℝ)) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * ((st_A : ℝ) / (m : ℝ))) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (1 - (1 : ℝ) / (K : ℝ)) * ((st_W : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hwd_mono hK_nn) hm_r.le) hM_pos.le
  exact le_of_mul_le_mul_right (hsub2.trans hsub1) hM_pos

private lemma hasBalancedRainbowPropertyAt_r_book_of_iter_eps (b w_num w_den K L : ℕ)
    (hb : 2 ≤ b) (hwn : 1 ≤ w_num) (hwle : w_num ≤ w_den) (hK : 4 ≤ K)
    (hno_fp : ∀ (x : ℕ → ℝ),
      x 0 = 0 →
      (∀ d : ℕ, d < L →
        (1 - (1 : ℝ) / (K : ℝ)) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b ≤ x (d + 1)) →
      1 < (w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x L) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (2 * b + 1) * w_den * r ≤ (w_den - w_num) * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook b)) m := by
  let V := 2 + b
  let e := 2 * b + 1
  let Q := 2 * e ^ (L + 1)
  have hwd_pos : 1 ≤ w_den := by omega
  have hF_edges : (graphBook b).edgeFinset.card = e := card_edgeFinset_graphBook b
  let r₀ := 12 * K * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2 + 1) + 1
  refine ⟨r₀, fun r hr m hrm => ?_⟩
  have hwd_sub : 1 ≤ w_den - w_num := by
    by_contra h0; simp [show w_den - w_num = 0 by omega] at hrm
    have : 1 ≤ (2 * b + 1) * w_den * r := Nat.mul_pos (Nat.mul_pos (by omega) hwd_pos) (by omega)
    omega
  have hm_ge_r : r ≤ m := by
    have : w_den * r ≤ w_den * m := by
      have h1 : w_den * r ≤ (2 * b + 1) * w_den * r := by
        calc w_den * r = 1 * (w_den * r) := by ring
          _ ≤ (2 * b + 1) * (w_den * r) := Nat.mul_le_mul_right _ (by omega)
          _ = _ := by ring
      have h2 : (w_den - w_num) * m ≤ w_den * m := Nat.mul_le_mul_right m (Nat.sub_le _ _)
      omega
    exact Nat.le_of_mul_le_mul_left this hwd_pos
  have hm_pos : 0 < m := by omega
  let t₀ := 12 * K * w_den ^ (2 * b) * ((Q + 2) * V * V + V.choose 2 + 2 * K * b) + 2 * K * b + 1
  refine ⟨t₀, fun t ht c => ?_⟩
  have ht_pos : 0 < t := by omega
  let n := m * t + 1
  by_contra hno_r
  have hno_d : ¬ HasDisjointRainbowCopies c (graphBook b) r := fun hd =>
    hno_r (hasRainbow_disjointCopies_of_hasDisjoint c (graphBook b) hd)
  rcases exists_maximal_disjointCopies c (graphBook b) (by omega : 1 ≤ r) hno_d with
    ⟨s, hs_lt, ⟨P, hP_r, hP_V, hP_C⟩, hmax⟩
  have hP : IsValidPacking c (graphBook b) P := ⟨hP_r, hP_V, hP_C⟩
  let u₀ : Fin V := ⟨0, by omega⟩
  let w₀ : Fin V := ⟨1, by omega⟩
  have huw : (graphBook b).Adj u₀ w₀ :=
    ⟨by intro h; have := congrArg Fin.val h; simp [u₀, w₀] at this, Or.inl (by simp [u₀])⟩
  let H_thresh := (s * V + Q * V) * V * n ^ (V - 2) * t + Q * (e - 1) * n ^ (V - 2) * t ^ 2
  have hTh : (s * V + 2 * (graphBook b).edgeFinset.card ^ (L + 1) * V) * V * n ^ (V - 2) * t +
      (2 * (graphBook b).edgeFinset.card ^ (L + 1)) * ((graphBook b).edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 ≤
      H_thresh := by rw [hF_edges]
  have hW0_lb : w_num * m ≤ w_den * (unusedColors c (graphBook b) P).card := by
    have hcard := card_unusedColors_eq c (graphBook b) P hP
    rw [hF_edges] at hcard
    have hse_le : w_den * (s * e) ≤ (w_den - w_num) * m := by
      have : w_den * (s * e) = e * w_den * s := by ring
      rw [this]; exact (Nat.mul_le_mul_left _ (by omega : s ≤ r)).trans hrm
    have hse_m : s * e ≤ m :=
      Nat.le_of_mul_le_mul_left (hse_le.trans (Nat.mul_le_mul_right m (Nat.sub_le _ _))) hwd_pos
    have h1 : w_den * (m - s * e) = w_den * m - w_den * (s * e) := Nat.mul_sub_left_distrib _ _ _
    have h2 : (w_den - w_num) * m + w_num * m = w_den * m := by rw [← add_mul, Nat.sub_add_cancel hwle]
    rw [hcard]; omega
  have hC1_nat : 12 * K * w_den ^ (2 * b) * ((Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2) ≤ t := by
    have h1 : (Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2 ≤
        (Q + 2) * V * V + V.choose 2 + 2 * K * b := Nat.le_add_right _ _
    exact (Nat.mul_le_mul_left _ h1).trans ((Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans ht)
  have hC2_nat : 12 * K * w_den ^ (2 * b) * (Q * (2 * b) + (2 * b + 1).choose 2) ≤ m := by
    have h1 : Q * (2 * b) + (2 * b + 1).choose 2 ≤ Q * (e - 1) + e.choose 2 + 1 := by
      dsimp [e]; simp
    exact (Nat.mul_le_mul_left _ h1).trans ((Nat.le_add_right _ _).trans (hr.trans hm_ge_r))
  have h2Kb : 2 * K * b ≤ t :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans ht)
  let x (d : ℕ) : ℝ := ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh d).1.card : ℝ) / (m : ℝ)
  have hstep_x : ∀ d : ℕ, d < L →
      (1 - (1 : ℝ) / (K : ℝ)) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b ≤ x (d + 1) := by
    intro d hdL
    set st := augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh d
    set st' := augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh (d + 1)
    have hW_eq : st.2.2.card = (unusedColors c (graphBook b) P).card + 2 * b * st.1.card := by
      have h := card_augStep_W_eq c hm_pos (graphBook b) u₀ w₀ P H_thresh hP d
      rw [hF_edges] at h; simpa [e, Nat.add_sub_cancel] using h
    let M_cap := n * t * (st.2.2.card * t) ^ b
    have hstep := card_A_succ_mul_cap_ge c hm_pos (graphBook b) huw P H_thresh L hP hmax
      (by rw [hF_edges]; omega) hTh (by omega) M_cap
      (fun a _ => card_rainCompletions_book_le c st.2.2 a)
    have hkab := card_hom_Kab_regular_ge (colorSubgraph c st.2.2)
      (card_neighborFinset_colorSubgraph_iter c st.2.2) (by decide : 1 ≤ 2) (by omega : 1 ≤ b)
    have hhom_eq : (graphHoms (deleteEdge (graphBook b) u₀ w₀) (colorSubgraph c st.2.2)).card =
        (graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card := by
      congr 1; ext f
      simp only [graphHoms, Finset.mem_filter, Finset.mem_univ, true_and, u₀, w₀,
        deleteEdge_graphBook_eq_Kab b]
    rw [hF_edges, hhom_eq] at hstep
    have hhom_r : (1 - (1 : ℝ) / (2 * (K : ℝ))) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        ((graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card : ℝ) :=
      (book_hom_lb_eps rfl hm_pos ht_pos hK h2Kb rfl).trans hkab
    have hstep' : (graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card ≤
        st'.1.card * M_cap + m * H_thresh +
        ((2 + b).choose 2 + s * (2 + b) * (2 + b)) * n ^ (b + 1) +
        (2 * b + 1).choose 2 * n ^ (b + 1) * t := by
      have hpow_eq : 2 + b - 1 = b + 1 := by omega
      change (graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card ≤
        st'.1.card * M_cap + m * H_thresh +
        ((2 + b).choose 2 + s * (2 + b) * (2 + b)) * n ^ (2 + b - 1) +
        e.choose 2 * n ^ (2 + b - 1) * t at hstep
      rwa [hpow_eq] at hstep
    have hH_eq' : H_thresh = (s * (2 + b) + Q * (2 + b)) * (2 + b) * n ^ b * t +
        Q * (2 * b) * n ^ b * t ^ 2 := by
      have hV2 : V - 2 = b := by dsimp [V]; omega
      have he1 : e - 1 = 2 * b := by dsimp [e]
      dsimp only [H_thresh]; rw [hV2, he1]
    exact book_iter_step_eps rfl hm_pos ht_pos hK hwn hwd_pos h2Kb (by omega : s < m)
      rfl hH_eq' hW0_lb hW_eq hC1_nat hC2_nat hstep' hhom_r
  have h1 := hno_fp x (by simp [x, augStep]) hstep_x
  have hW_L_eq := card_augStep_W_eq c hm_pos (graphBook b) u₀ w₀ P H_thresh hP L
  rw [hF_edges] at hW_L_eq
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hW_L_le : ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh L).2.2.card : ℝ) / (m : ℝ) ≤ 1 := by
    rw [div_le_one hm_r]; exact_mod_cast ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have h0 : (w_num : ℝ) / (w_den : ℝ) ≤ ((unusedColors c (graphBook b) P).card : ℝ) / (m : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hwd_pos) hm_r, mul_comm _ (w_den : ℝ)]
    exact_mod_cast hW0_lb
  have hW_r : ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh L).2.2.card : ℝ) =
      ((unusedColors c (graphBook b) P).card : ℝ) + (2 * b : ℝ) * ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh L).1.card : ℝ) := by
    have := (by exact_mod_cast hW_L_eq : ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh L).2.2.card : ℝ) =
      ((unusedColors c (graphBook b) P).card : ℝ) + ((2 * b + 1 - 1 : ℕ) : ℝ) * ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh L).1.card : ℝ))
    simpa [Nat.add_sub_cancel] using this
  dsimp only [x] at h1
  rw [hW_r, add_div, mul_div_assoc] at hW_L_le
  linarith only [h1, h0, hW_L_le]

/-! ### 2. Polynomial Tangent Inequality & IVT Root (Zero `Real.rpow`) -/

private lemma pow_sub_tangent_nonneg (b : ℕ) (hb : 1 ≤ b) {y y0 : ℝ}
    (hy : 0 ≤ y) (hy0 : 0 ≤ y0) :
    (b : ℝ) * y0 ^ (b - 1) * y - ((b - 1 : ℕ) : ℝ) * y0 ^ b ≤ y ^ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases b with
    | zero => simp
    | succ b' =>
      have hih : ((b' + 1 : ℕ) : ℝ) * y0 ^ b' * y - (b' : ℝ) * y0 ^ (b' + 1) ≤ y ^ (b' + 1) := by
        simpa [Nat.add_sub_cancel] using ih (by omega)
      have hsq : 0 ≤ ((b' + 1 : ℕ) : ℝ) * y0 ^ b' * (y - y0) ^ 2 := by positivity
      have hy_mul : 0 ≤ y * (y ^ (b' + 1) - ((b' + 1 : ℕ) : ℝ) * y0 ^ b' * y + ((b' : ℕ) : ℝ) * y0 ^ (b' + 1)) :=
        mul_nonneg hy (by linarith only [hih])
      have hid : y ^ (b' + 2) - ((b' + 2 : ℕ) : ℝ) * y0 ^ (b' + 1) * y + ((b' + 1 : ℕ) : ℝ) * y0 ^ (b' + 2) =
          y * (y ^ (b' + 1) - ((b' + 1 : ℕ) : ℝ) * y0 ^ b' * y + ((b' : ℕ) : ℝ) * y0 ^ (b' + 1)) +
          ((b' + 1 : ℕ) : ℝ) * y0 ^ b' * (y - y0) ^ 2 := by
        push_cast; ring
      show ((b' + 2 : ℕ) : ℝ) * y0 ^ (b' + 1) * y - ((b' + 1 : ℕ) : ℝ) * y0 ^ (b' + 2) ≤ y ^ (b' + 2)
      linarith only [hid, hy_mul, hsq]

private lemma exists_pos_root_pow {k : ℕ} (hk : 1 ≤ k) {c : ℝ} (hc : 1 ≤ c) :
    ∃ y0 : ℝ, 0 < y0 ∧ y0 ≤ 1 ∧ c * y0 ^ k = 1 := by
  have hf : ContinuousOn (fun y : ℝ => c * y ^ k) (Set.Icc (0 : ℝ) 1) :=
    (continuous_const.mul (continuous_pow k)).continuousOn
  have h1 : (1 : ℝ) ∈ Set.Icc (c * (0 : ℝ) ^ k) (c * (1 : ℝ) ^ k) := by
    simp [zero_pow (by omega : k ≠ 0), hc]
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hf h1 with ⟨y0, ⟨hy0_ge, hy0_le⟩, heq⟩
  have hy0_pos : 0 < y0 := by
    by_contra h0
    have hz : y0 = 0 := le_antisymm (le_of_not_gt h0) hy0_ge
    dsimp only at heq
    rw [hz, zero_pow (by omega : k ≠ 0), mul_zero] at heq
    norm_num at heq
  exact ⟨y0, hy0_pos, hy0_le, heq⟩

/-! ### 3. Public Theorems: Master Exact Criterion, All-`b` Log Saving, and Sharp Instances -/

/-- **Master Exact Algebraic Criterion for Superlinear `r B_b` Iterated Packing (Tier A):**
For all `b ≥ 2` and rationals `w = w_num / w_den ∈ (0, 1)` satisfying
`(b - 1)^(b - 1) * w_den^(b - 1) < 2 * b^(b + 1) * w_num^(b - 1)`,
there exists `r₀` such that for all `r ≥ r₀` and all `m` with `(2b + 1) * w_den * r ≤ (w_den - w_num) * m`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook b)) m` holds. -/
theorem book_superlinear_iterated_packing_master (b w_num w_den : ℕ)
    (hb : 2 ≤ b) (hwn : 1 ≤ w_num) (hwlt : w_num < w_den)
    (hcrit : (b - 1) ^ (b - 1) * w_den ^ (b - 1) < 2 * b ^ (b + 1) * w_num ^ (b - 1)) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (2 * b + 1) * w_den * r ≤ (w_den - w_num) * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook b)) m := by
  let K : ℕ := 2 * (2 * b ^ (b + 1) * w_num ^ (b - 1)) + 4
  have hK4 : 4 ≤ K := by omega
  have hK_r : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hwd_pos : (0 : ℝ) < (w_den : ℝ) := by exact_mod_cast (by omega : 0 < w_den)
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  set w : ℝ := (w_num : ℝ) / (w_den : ℝ)
  set α : ℝ := 1 - (1 : ℝ) / (K : ℝ)
  have hw_pos : 0 < w := by positivity
  have hα_pos : 0 < α := by
    have : (1 : ℝ) / (K : ℝ) < 1 := (div_lt_one hK_r).mpr (by exact_mod_cast (by omega : 1 < K))
    linarith only [this]
  have hcrit_K : K * ((b - 1) ^ (b - 1) * w_den ^ (b - 1)) <
      (K - 1) * (2 * b ^ (b + 1) * w_num ^ (b - 1)) := by
    have hdiff : 1 ≤ 2 * b ^ (b + 1) * w_num ^ (b - 1) - (b - 1) ^ (b - 1) * w_den ^ (b - 1) := by omega
    have h1 : K * ((b - 1) ^ (b - 1) * w_den ^ (b - 1)) + K ≤ K * (2 * b ^ (b + 1) * w_num ^ (b - 1)) := by
      have := Nat.mul_le_mul_left K (show (b - 1) ^ (b - 1) * w_den ^ (b - 1) + 1 ≤
        2 * b ^ (b + 1) * w_num ^ (b - 1) by omega)
      linarith
    have h2 : 2 * b ^ (b + 1) * w_num ^ (b - 1) < K := by dsimp [K]; omega
    have h3 : (K - 1) * (2 * b ^ (b + 1) * w_num ^ (b - 1)) + 2 * b ^ (b + 1) * w_num ^ (b - 1) =
        K * (2 * b ^ (b + 1) * w_num ^ (b - 1)) := by
      conv_rhs => rw [show K = (K - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    omega
  have hc_ge1 : (1 : ℝ) ≤ 2 * α * (b : ℝ) ^ 2 := by
    have hα_ge : (1 / 2 : ℝ) ≤ α := by
      have : (1 : ℝ) / (K : ℝ) ≤ 1 / 2 := by
        have h2K : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : 2 ≤ K)
        exact one_div_le_one_div_of_le (by norm_num) h2K
      linarith only [this]
    have hb2 : (4 : ℝ) ≤ (b : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith only [this]
    nlinarith only [hα_ge, hb2]
  rcases exists_pos_root_pow (by omega : 1 ≤ b - 1) hc_ge1 with ⟨y0, hy0_pos, _, hy0_eq⟩
  have hgap_pow : (((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0) ^ (b - 1) < w ^ (b - 1) := by
    have hK_eq : α = ((K - 1 : ℕ) : ℝ) / (K : ℝ) := by
      dsimp [α]
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, sub_div, div_self hK_r.ne']
    have hcrit_R : (K : ℝ) * (((b - 1 : ℕ) : ℝ) ^ (b - 1) * (w_den : ℝ) ^ (b - 1)) <
        ((K - 1 : ℕ) : ℝ) * (2 * (b : ℝ) ^ (b + 1) * (w_num : ℝ) ^ (b - 1)) := by
      exact_mod_cast hcrit_K
    have hpow_l : (((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0) ^ (b - 1) * (2 * α * (b : ℝ) ^ 2) =
        (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ (b - 1) := by
      rw [mul_pow, show (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ (b - 1) * y0 ^ (b - 1) * (2 * α * (b : ℝ) ^ 2) =
          (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ (b - 1) * (2 * α * (b : ℝ) ^ 2 * y0 ^ (b - 1)) by ring,
          hy0_eq, mul_one]
    have hlt_rhs : (((b - 1 : ℕ) : ℝ) / (b : ℝ)) ^ (b - 1) < w ^ (b - 1) * (2 * α * (b : ℝ) ^ 2) := by
      rw [hK_eq, div_pow, show w ^ (b - 1) = (w_num : ℝ) ^ (b - 1) / (w_den : ℝ) ^ (b - 1) from div_pow _ _ _]
      have hb_pow : (b : ℝ) ^ (b + 1) = (b : ℝ) ^ 2 * (b : ℝ) ^ (b - 1) := by
        rw [← pow_add]; congr 1; omega
      have hden_pos : (0 : ℝ) < (K : ℝ) * (b : ℝ) ^ (b - 1) * (w_den : ℝ) ^ (b - 1) := by positivity
      rw [show (w_num : ℝ) ^ (b - 1) / (w_den : ℝ) ^ (b - 1) * (2 * (((K - 1 : ℕ) : ℝ) / (K : ℝ)) * (b : ℝ) ^ 2) =
          (((K - 1 : ℕ) : ℝ) * (2 * (b : ℝ) ^ 2 * (w_num : ℝ) ^ (b - 1))) / ((K : ℝ) * (w_den : ℝ) ^ (b - 1)) by ring,
          div_lt_div_iff₀ (pow_pos hb_r (b - 1)) (mul_pos hK_r (pow_pos hwd_pos (b - 1)))]
      rw [hb_pow] at hcrit_R
      linarith only [hcrit_R]
    exact lt_of_mul_lt_mul_right (hpow_l.trans_lt hlt_rhs) (by positivity)
  have hgap : ((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0 < w :=
    lt_of_pow_lt_pow_left₀ (b - 1) hw_pos.le hgap_pow
  set δ : ℝ := (w - ((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0) / (2 * (b : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hstep_gap : ∀ x : ℝ, 0 ≤ x → x + δ ≤ α * (w + (2 * b : ℝ) * x) ^ b := by
    intro x hx
    set y : ℝ := w + (2 * b : ℝ) * x
    have hy_nn : 0 ≤ y := by positivity
    have htan := pow_sub_tangent_nonneg b (by omega : 1 ≤ b) hy_nn hy0_pos.le
    have hcoef1 : α * ((b : ℝ) * y0 ^ (b - 1) * (2 * (b : ℝ))) = 1 := by
      have : α * ((b : ℝ) * y0 ^ (b - 1) * (2 * (b : ℝ))) = 2 * α * (b : ℝ) ^ 2 * y0 ^ (b - 1) := by ring
      rw [this, hy0_eq]
    have hcoef2 : α * ((b : ℝ) * y0 ^ (b - 1) * w - ((b - 1 : ℕ) : ℝ) * y0 ^ b) = δ := by
      have hfac : (b : ℝ) * y0 ^ (b - 1) * w - ((b - 1 : ℕ) : ℝ) * y0 ^ b =
          (b : ℝ) * y0 ^ (b - 1) * (w - ((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0) := by
        have hyb : y0 ^ b = y0 ^ (b - 1) * y0 := by
          conv_lhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
        rw [hyb]; field_simp [hb_r.ne']
      rw [hfac]
      have : α * ((b : ℝ) * y0 ^ (b - 1) * (w - ((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0)) =
          (α * ((b : ℝ) * y0 ^ (b - 1) * (2 * (b : ℝ)))) *
            ((w - ((b - 1 : ℕ) : ℝ) / (b : ℝ) * y0) / (2 * (b : ℝ))) := by
        field_simp [hb_r.ne']
      rw [this, hcoef1, one_mul]
    have hα_tan := mul_le_mul_of_nonneg_left htan hα_pos.le
    have hsplit : α * ((b : ℝ) * y0 ^ (b - 1) * y - ((b - 1 : ℕ) : ℝ) * y0 ^ b) =
        α * ((b : ℝ) * y0 ^ (b - 1) * w - ((b - 1 : ℕ) : ℝ) * y0 ^ b) +
        α * ((b : ℝ) * y0 ^ (b - 1) * (2 * (b : ℝ))) * x := by
      dsimp [y]; ring
    rw [hsplit, hcoef1, hcoef2, one_mul] at hα_tan
    linarith only [hα_tan]
  let L : ℕ := Nat.floor (1 / δ) + 1
  exact hasBalancedRainbowPropertyAt_r_book_of_iter_eps b w_num w_den K L hb hwn hwlt.le hK4
    (fun x hx0 hstep => by
      have hx_nn : ∀ d : ℕ, d ≤ L → 0 ≤ x d := fun d => by
        induction d with
        | zero => intro _; rw [hx0]
        | succ d ih =>
          intro hd
          have hp := ih (by omega)
          have hs := hstep d (by omega)
          have hg := hstep_gap (x d) hp
          linarith only [hp, hδ_pos, hg, hs]
      have hlb : ∀ d : ℕ, d ≤ L → (d : ℝ) * δ ≤ x d := fun d => by
        induction d with
        | zero => intro _; simp [hx0]
        | succ d ih =>
          intro hd
          have hp := ih (by omega)
          have hs := hstep d (by omega)
          have hg := hstep_gap (x d) (hx_nn d (by omega))
          push_cast; linarith only [hp, hg, hs]
      have hL_gt : 1 / δ < (L : ℝ) := by
        dsimp [L]; push_cast; exact Nat.lt_floor_add_one (1 / δ)
      have hLδ_gt : 1 < (L : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hL_gt
      have h1 : 1 < x L := hLδ_gt.trans_le (hlb L le_rfl)
      have h2 : (1 : ℝ) ≤ (2 * (b : ℝ)) * x L := by
        have hb2 : (1 : ℝ) ≤ 2 * (b : ℝ) := by
          have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
          linarith only [this]
        have hxL : 0 ≤ x L := hx_nn L le_rfl
        have := mul_le_mul hb2 h1.le zero_le_one (by positivity)
        linarith only [this]
      linarith only [hw_pos, h2])

/-- Direct `FormalConjectures` bridge for `book_superlinear_iterated_packing_master`. -/
theorem fc_hasRainbow_r_Bb_superlinear_master (b w_num w_den : ℕ)
    (hb : 2 ≤ b) (hwn : 1 ≤ w_num) (hwlt : w_num < w_den)
    (hcrit : (b - 1) ^ (b - 1) * w_den ^ (b - 1) < 2 * b ^ (b + 1) * w_num ^ (b - 1)) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (2 * b + 1) * w_den * r ≤ (w_den - w_num) * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphBook b)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases book_superlinear_iterated_packing_master b w_num w_den hb hwn hwlt hcrit with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hr1 : 1 ≤ r := (le_max_right r₀ 1).trans hr
    have hpos : 0 < (2 * b + 1) * w_den * r :=
      Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hr1
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hrm
      exact absurd (hpos.trans_le hrm) (Nat.lt_irrefl 0)
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Universal All-`b` Logarithmic Saving for Book Packings `r B_b` (Tier A):**
For ALL `b ≥ 2`:
`∃ r₀, ∀ r ≥ r₀, ∀ m, (2b + 1) * (1 + b / ln(2b²)) * r ≤ m → HasBalancedRainbowPropertyAt (r B_b) m`! -/
theorem book_superlinear_log_saving_all_b (b : ℕ) (hb : 2 ≤ b) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ,
      ((2 * b + 1 : ℕ) : ℝ) * (1 + (b : ℝ) / Real.log (2 * (b : ℝ) ^ 2)) * (r : ℝ) ≤ (m : ℝ) →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook b)) m := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbm1_r : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b - 1)
  have h2b2_gt1 : (1 : ℝ) < 2 * (b : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith only [this]
  set L : ℝ := Real.log (2 * (b : ℝ) ^ 2)
  have hL_pos : 0 < L := Real.log_pos h2b2_gt1
  set w_star : ℝ := (b : ℝ) / ((b : ℝ) + L)
  have hw_star_pos : 0 < w_star := by positivity
  have hw_star_lt1 : w_star < 1 := (div_lt_one (by positivity)).mpr (by linarith only [hL_pos])
  -- Elementary bound: `(1 + L/(b-1))^(b-1) ≤ exp(L) = 2 * b^2` implies `(b-1)^(b-1) < 2 * b^(b+1) * w_star^(b-1)`.
  have hstrict_star : ((b - 1 : ℕ) : ℝ) ^ (b - 1) < 2 * (b : ℝ) ^ (b + 1) * w_star ^ (b - 1) := by
    have h1 : (1 + L / ((b - 1 : ℕ) : ℝ)) ^ (b - 1) ≤ Real.exp L := by
      have he := Real.add_one_le_exp (L / ((b - 1 : ℕ) : ℝ))
      have hpow := pow_le_pow_left₀ (by positivity)
        (by linarith only [he] : 1 + L / ((b - 1 : ℕ) : ℝ) ≤ Real.exp (L / ((b - 1 : ℕ) : ℝ))) (b - 1)
      rw [← Real.exp_nat_mul] at hpow
      have hmul : ((b - 1 : ℕ) : ℝ) * (L / ((b - 1 : ℕ) : ℝ)) = L := mul_div_cancel₀ L hbm1_r.ne'
      rwa [hmul] at hpow
    rw [Real.exp_log (by positivity : (0 : ℝ) < 2 * (b : ℝ) ^ 2)] at h1
    have h3 : ((b : ℝ) + L) ^ (b - 1) < 2 * (b : ℝ) ^ 2 * (b : ℝ) ^ (b - 1) := by
      have h1' : (1 + L / (b : ℝ)) ^ (b - 1) < (1 + L / ((b - 1 : ℕ) : ℝ)) ^ (b - 1) := by
        refine pow_lt_pow_left₀ ?_ (by positivity) (by omega : b - 1 ≠ 0)
        have hbm1_lt : ((b - 1 : ℕ) : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : b - 1 < b)
        have := div_lt_div_of_pos_left hL_pos hbm1_r hbm1_lt
        linarith only [this]
      have hlt_2b2 : (1 + L / (b : ℝ)) ^ (b - 1) < 2 * (b : ℝ) ^ 2 := h1'.trans_le h1
      have hrew : (1 + L / (b : ℝ)) ^ (b - 1) = ((b : ℝ) + L) ^ (b - 1) / (b : ℝ) ^ (b - 1) := by
        rw [← div_pow]; congr 1; field_simp [hb_r.ne']
      rw [hrew, div_lt_iff₀ (pow_pos hb_r (b - 1))] at hlt_2b2
      exact hlt_2b2
    have hw_pow : w_star ^ (b - 1) = (b : ℝ) ^ (b - 1) / ((b : ℝ) + L) ^ (b - 1) := div_pow _ _ _
    have hbp : (b : ℝ) ^ (b + 1) = (b : ℝ) ^ 2 * (b : ℝ) ^ (b - 1) := by
      rw [← pow_add]; congr 1; omega
    have hstep : (((b - 1 : ℕ) : ℝ) ^ (b - 1)) * ((b : ℝ) + L) ^ (b - 1) <
        2 * (b : ℝ) ^ (b + 1) * (b : ℝ) ^ (b - 1) := by
      have hbm1_le_b : ((b - 1 : ℕ) : ℝ) ^ (b - 1) ≤ (b : ℝ) ^ (b - 1) :=
        pow_le_pow_left₀ hbm1_r.le (by exact_mod_cast (Nat.sub_le b 1)) (b - 1)
      have hlhs : ((b - 1 : ℕ) : ℝ) ^ (b - 1) * ((b : ℝ) + L) ^ (b - 1) ≤
          (b : ℝ) ^ (b - 1) * ((b : ℝ) + L) ^ (b - 1) :=
        mul_le_mul_of_nonneg_right hbm1_le_b (by positivity)
      have hrhs : (b : ℝ) ^ (b - 1) * ((b : ℝ) + L) ^ (b - 1) <
          (b : ℝ) ^ (b - 1) * (2 * (b : ℝ) ^ 2 * (b : ℝ) ^ (b - 1)) :=
        mul_lt_mul_of_pos_left h3 (pow_pos hb_r (b - 1))
      rw [hbp]
      linarith only [hlhs, hrhs]
    rw [hw_pow]
    have hden_pos : (0 : ℝ) < ((b : ℝ) + L) ^ (b - 1) := by positivity
    rw [show 2 * (b : ℝ) ^ (b + 1) * ((b : ℝ) ^ (b - 1) / ((b : ℝ) + L) ^ (b - 1)) =
        (2 * (b : ℝ) ^ (b + 1) * (b : ℝ) ^ (b - 1)) / ((b : ℝ) + L) ^ (b - 1) by ring,
        lt_div_iff₀ hden_pos]
    exact hstep
  -- Pick `q : ℚ` strictly close to `w_star` using `exists_rat_btwn` on `(lo, w_star)`.
  have hlo_real : ∃ lo : ℝ, 0 < lo ∧ lo < w_star ∧
      ((b - 1 : ℕ) : ℝ) ^ (b - 1) < 2 * (b : ℝ) ^ (b + 1) * lo ^ (b - 1) := by
    have hcont : Continuous (fun w : ℝ => 2 * (b : ℝ) ^ (b + 1) * w ^ (b - 1)) :=
      continuous_const.mul (continuous_pow (b - 1))
    have hopen : IsOpen {w : ℝ | ((b - 1 : ℕ) : ℝ) ^ (b - 1) < 2 * (b : ℝ) ^ (b + 1) * w ^ (b - 1) ∧ 0 < w} :=
      (isOpen_lt continuous_const hcont).inter (isOpen_lt continuous_const continuous_id)
    rcases Metric.isOpen_iff.mp hopen w_star ⟨hstrict_star, hw_star_pos⟩ with ⟨ε, hε_pos, hball⟩
    let lo : ℝ := w_star - ε / 2
    have hmem : lo ∈ Metric.ball w_star ε := by
      rw [Metric.mem_ball, Real.dist_eq, show lo - w_star = -(ε / 2) by dsimp [lo]; ring,
          abs_neg, abs_of_pos (by linarith only [hε_pos])]
      linarith only [hε_pos]
    rcases hball hmem with ⟨h1, h2⟩
    exact ⟨lo, h2, by dsimp [lo]; linarith only [hε_pos], h1⟩
  rcases hlo_real with ⟨lo, hlo_pos, hlo_lt, hlo_crit⟩
  rcases exists_rat_btwn hlo_lt with ⟨q, hlo_q, hq_star⟩
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast (hlo_pos.trans hlo_q)
  have hq_lt1 : (q : ℝ) < 1 := hq_star.trans hw_star_lt1
  let w_num : ℕ := q.num.toNat
  let w_den : ℕ := q.den
  have hq_num_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  have hwn_pos : 1 ≤ w_num := by
    have : (1 : ℤ) ≤ q.num := hq_num_pos
    omega
  have hq_eq : (w_num : ℝ) / (w_den : ℝ) = (q : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hq_num_pos.le)
  have hwlt : w_num < w_den := by
    have hwd_pos : (0 : ℝ) < (w_den : ℝ) := by exact_mod_cast q.pos
    have : (w_num : ℝ) < (w_den : ℝ) := (div_lt_one hwd_pos).mp (hq_eq.symm ▸ hq_lt1)
    exact_mod_cast this
  have hcrit_nat : (b - 1) ^ (b - 1) * w_den ^ (b - 1) < 2 * b ^ (b + 1) * w_num ^ (b - 1) := by
    have h1 : ((b - 1 : ℕ) : ℝ) ^ (b - 1) < 2 * (b : ℝ) ^ (b + 1) * (q : ℝ) ^ (b - 1) :=
      hlo_crit.trans (mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hlo_q hlo_pos.le (by omega)) (by positivity))
    rw [← hq_eq, div_pow] at h1
    have hwd_pow_pos : (0 : ℝ) < (w_den : ℝ) ^ (b - 1) := by
      exact_mod_cast pow_pos q.pos (b - 1)
    rw [show 2 * (b : ℝ) ^ (b + 1) * ((w_num : ℝ) ^ (b - 1) / (w_den : ℝ) ^ (b - 1)) =
        (2 * (b : ℝ) ^ (b + 1) * (w_num : ℝ) ^ (b - 1)) / (w_den : ℝ) ^ (b - 1) by ring,
        lt_div_iff₀ hwd_pow_pos] at h1
    exact_mod_cast h1
  rcases book_superlinear_iterated_packing_master b w_num w_den hb hwn_pos hwlt hcrit_nat with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hm => hr₀ r hr m ?_⟩
  have hwd_pos : (0 : ℝ) < (w_den : ℝ) := by exact_mod_cast q.pos
  have h1m : 1 - w_star = L / ((b : ℝ) + L) := by
    dsimp [w_star]; field_simp [(show (b : ℝ) + L ≠ 0 by positivity)]; ring
  have hinv_star : 1 / (1 - w_star) = 1 + (b : ℝ) / L := by
    rw [h1m]; field_simp [hL_pos.ne', (show (b : ℝ) + L ≠ 0 by positivity)]; ring
  have hfrac_le : ((w_den : ℝ) / ((w_den - w_num : ℕ) : ℝ)) ≤ 1 + (b : ℝ) / L := by
    have hsub_pos : (0 : ℝ) < ((w_den - w_num : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w_den - w_num)
    have hsub_eq : ((w_den - w_num : ℕ) : ℝ) / (w_den : ℝ) = 1 - (q : ℝ) := by
      rw [← hq_eq, Nat.cast_sub hwlt.le, sub_div, div_self hwd_pos.ne']
    have h1m_q : 1 - w_star < 1 - (q : ℝ) := by linarith only [hq_star]
    rw [← hinv_star]
    rw [show (w_den : ℝ) / ((w_den - w_num : ℕ) : ℝ) = 1 / (((w_den - w_num : ℕ) : ℝ) / (w_den : ℝ)) by
          field_simp [hwd_pos.ne', hsub_pos.ne'], hsub_eq]
    exact one_div_le_one_div_of_le (by linarith only [hw_star_lt1]) h1m_q.le
  have hR : (((2 * b + 1) * w_den * r : ℕ) : ℝ) ≤ (((w_den - w_num) * m : ℕ) : ℝ) := by
    have hsub_pos : (0 : ℝ) < ((w_den - w_num : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < w_den - w_num)
    have hmul := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hfrac_le (mul_nonneg (Nat.cast_nonneg (2 * b + 1)) (Nat.cast_nonneg r)))
      hsub_pos.le
    have hleft : ((w_den - w_num : ℕ) : ℝ) * (((w_den : ℝ) / ((w_den - w_num : ℕ) : ℝ)) *
        (((2 * b + 1 : ℕ) : ℝ) * (r : ℝ))) = ((2 * b + 1 : ℕ) : ℝ) * (w_den : ℝ) * (r : ℝ) := by
      field_simp [hsub_pos.ne']
    have hright : ((w_den - w_num : ℕ) : ℝ) * ((1 + (b : ℝ) / L) * (((2 * b + 1 : ℕ) : ℝ) * (r : ℝ))) ≤
        ((w_den - w_num : ℕ) : ℝ) * (m : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ hsub_pos.le
      linarith only [hm]
    push_cast at hleft hright hmul ⊢
    linarith only [hleft, hmul, hright]
  exact_mod_cast hR

/-- Direct `FormalConjectures` bridge for `book_superlinear_log_saving_all_b`. -/
theorem fc_hasRainbow_r_Bb_log_saving_all_b (b : ℕ) (hb : 2 ≤ b) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ,
      ((2 * b + 1 : ℕ) : ℝ) * (1 + (b : ℝ) / Real.log (2 * (b : ℝ) ^ 2)) * (r : ℝ) ≤ (m : ℝ) →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphBook b)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases book_superlinear_log_saving_all_b b hb with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hL : 0 < Real.log (2 * (b : ℝ) ^ 2) := Real.log_pos (by
      have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      nlinarith only [this])
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast ((le_max_right r₀ 1).trans hr)
    have hpos : (0 : ℝ) < ((2 * b + 1 : ℕ) : ℝ) * (1 + (b : ℝ) / Real.log (2 * (b : ℝ) ^ 2)) * (r : ℝ) := by
      positivity
    exact_mod_cast (hpos.trans_le hm)
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Exact Limiting Slope `16/3 = 5.3333... r` for `r K_4^-` (Tier A):**
For ALL rationals `p / q > 16 / 3`,
`∃ r₀, ∀ r ≥ r₀, ∀ m, p * r ≤ q * m → HasBalancedRainbowPropertyAt (r K_4^-) m`. -/
theorem hasBalancedRainbowPropertyAt_r_K4Minus_limit_16_3 (p q : ℕ)
    (hq : 0 < q) (hpq : 16 * q < 3 * p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * r ≤ q * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r graphK4Minus) m := by
  let w_num : ℕ := p - 5 * q
  let w_den : ℕ := p
  have hwn : 1 ≤ w_num := by omega
  have hwlt : w_num < w_den := by omega
  have hcrit : (2 - 1) ^ (2 - 1) * w_den ^ (2 - 1) < 2 * 2 ^ (2 + 1) * w_num ^ (2 - 1) := by
    simp only [Nat.reduceSub, Nat.reduceAdd, pow_one, one_mul, Nat.reducePow, w_num, w_den]
    omega
  rcases book_superlinear_iterated_packing_master 2 w_num w_den (by decide) hwn hwlt hcrit with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => ?_⟩
  have hsub : w_den - w_num = 5 * q := by omega
  have hrm' : (2 * 2 + 1) * w_den * r ≤ (w_den - w_num) * m := by
    rw [hsub]; dsimp [w_den]; nlinarith only [hrm]
  rcases hr₀ r hr m hrm' with ⟨t₀, ht₀⟩
  exact ⟨t₀, fun t ht c => hasRainbow_disjointCopies_of_equiv c (Equiv.refl (Fin 4))
    (fun u v => by decide +revert) (ht₀ t ht c)⟩

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_K4Minus_limit_16_3`. -/
theorem fc_hasRainbow_r_K4Minus_limit_16_3 (p q : ℕ)
    (hq : 0 < q) (hpq : 16 * q < 3 * p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * r ≤ q * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r graphK4Minus).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4Minus_limit_16_3 p q hq hpq with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hr1 : 1 ≤ r := (le_max_right r₀ 1).trans hr
    have hpos : 0 < p * r := Nat.mul_pos (by omega) hr1
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hrm; exact absurd (hpos.trans_le hrm) (Nat.lt_irrefl 0)
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Superlinear `r B_3` Packing at `25 * r ≤ 3 * m` (`8.3333 r`, Tier A):**
Beats Wave 1's `8.75 r` and Paper IV's `13 r` (`-35.9%`). -/
theorem hasBalancedRainbowPropertyAt_r_B3_8334r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 25 * r ≤ 3 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook 3)) m := by
  rcases book_superlinear_iterated_packing_master 3 4 25 (by decide) (by decide) (by decide) (by decide)
    with ⟨r₀, hr₀⟩
  exact ⟨r₀, fun r hr m hrm => hr₀ r hr m (by omega)⟩

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_B3_8334r`. -/
theorem fc_hasRainbow_r_B3_8334r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 25 * r ≤ 3 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphBook 3)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_B3_8334r with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Superlinear `r B_4` Packing at `225 * r ≤ 19 * m` (`11.8421 r`, Tier A):**
First pure-kernel superlinear `r B_4` theorem (beating Wave 1 Tier B's `12.329 r`). -/
theorem hasBalancedRainbowPropertyAt_r_B4_11843r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 225 * r ≤ 19 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook 4)) m := by
  rcases book_superlinear_iterated_packing_master 4 6 25 (by decide) (by decide) (by decide) (by decide)
    with ⟨r₀, hr₀⟩
  exact ⟨r₀, fun r hr m hrm => hr₀ r hr m (by omega)⟩

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_B4_11843r`. -/
theorem fc_hasRainbow_r_B4_11843r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 225 * r ≤ 19 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphBook 4)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_B4_11843r with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

end Erdos811.SuperlinearBookPacking
