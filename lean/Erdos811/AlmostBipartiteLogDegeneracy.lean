import Erdos811.AlmostBipartiteSeqEmbed
import Erdos811.LocallySparseNibble
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Almost-Bipartite Log-Saving Degeneracy Law (`AlmostBipartiteLogDegeneracy.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), `Real.rpow`-free,
zero external citations, zero RGS tables, zero LLL.

Extends `BipartiteLogDegeneracy.lean` (`χ(H) ≤ 2`) to **almost-bipartite graphs of
arbitrary chromatic number `χ(H) ≥ 3`**: `V(H) = A ∪ B` where `B` is an independent
set with `Δ_H(B) ≤ d` (`d ≥ 2`), and the core `H[A]` contains `e_A = internalEdgeCount H A`
internal edges!

**Main Theorems (+4 `FormalConjectures` bridges, ALL `t ≥ 1`):**
1. `hasRainbow_almostBipartite_core_degeneracy` (+ `fc_*`):
   for core degeneracy `≤ d_A'`, `200000 * d_A' * e_A ≤ m`, `200000 * d * e_A ≤ m`, and
   `2000 * d * e ≤ m * ln(d + 2)`.
2. `hasRainbow_dDegenerate_almostBipartite_log` (+ `fc_*`):
   for core degeneracy `≤ d` and `100 * e_A * ln(d + 2) ≤ e`,
   `2000 * d * e ≤ m * ln(d + 2)` alone suffices!
3. `hasRainbow_almostBipartite_unconditional_core` (+ `fc_*`):
   drops any core-degeneracy hypothesis via `d_A' ≤ Nat.sqrt (2 * e_A)`.
4. `hasRainbow_kPartite_almostBipartite_log` (+ `fc_*`):
   lifts any proper `r`-coloring `col : Fin k → Fin r` (`r ≥ 2`) with independent
   part `B = col⁻¹(last)`, `Δ_H(B) ≤ d`, `Δ_{H[A]}(A) ≤ d`, and `100 * e_A * ln(d + 2) ≤ e`.
-/

namespace Erdos811.AlmostBipartiteLogDegeneracy

open Finset SimpleGraph Erdos811 Erdos811.Slack Erdos811.EndToEnd
open Erdos811.LinearDegeneracy Erdos811.FiniteConcentration
open Erdos811.HaxellTransversal Erdos811.LocallySparseNibble
open Erdos811.BipartiteSeqEmbed Erdos811.AlmostBipartiteSeqEmbed
open Erdos811.ZeroDensityBarriers
open scoped BigOperators Classical

/-! ### 1. Elementary `Real.rpow`-Free Log / Power Lemmas -/

private def d0Nat : ℕ := 2 ^ 180 * 2 ^ 180

private lemma d0Nat_cast_R : (d0Nat : ℝ) = (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 := by
  unfold d0Nat; simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]

private lemma two_le_d0Nat : 2 ≤ d0Nat := by
  unfold d0Nat
  have h1 : 2 ≤ 2 ^ 180 :=
    (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 180))
  exact h1.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))

private lemma thousand_le_pow360 : (1000 : ℝ) ≤ (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 := by
  have h1 : (1000 : ℝ) ≤ (2 : ℝ) ^ 180 :=
    (by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 10).trans (pow_le_pow_right₀ (by norm_num) (by decide))
  exact h1.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

private lemma log_d0_lt_250 {d : ℕ} (hd : d < d0Nat) :
    Real.log ((d : ℝ) + 2) < 250 := by
  have hd_le : (d : ℝ) + 2 ≤ ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 180) * (1 + 1 / 1000) := by
    have h1 : d + 2 ≤ d0Nat + 1 := by omega
    have h2 : (d : ℝ) + 2 ≤ (d0Nat : ℝ) + 1 := by exact_mod_cast h1
    rw [d0Nat_cast_R] at h2
    have h3 : (1 : ℝ) ≤ ((2 : ℝ) ^ 180 * (2 : ℝ) ^ 180) * (1 / 1000) := by
      linarith only [thousand_le_pow360]
    linarith only [h2, h3]
  have hlog2 : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have h1 := Real.log_le_log hpos hd_le
  rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have hsmall := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / 1000 by norm_num)
  push_cast at h1; linarith only [h1, hlog2, hsmall]

private lemma log_ge_249 {d : ℕ} (hd : d0Nat ≤ d) :
    (249 : ℝ) ≤ Real.log ((d : ℝ) + 2) := by
  have hle : (2 : ℝ) ^ 180 * (2 : ℝ) ^ 180 ≤ (d : ℝ) + 2 := by
    have h1 : d0Nat ≤ d + 2 := by omega
    have h2 : (d0Nat : ℝ) ≤ (d : ℝ) + 2 := by exact_mod_cast h1
    rwa [d0Nat_cast_R] at h2
  have h1 := Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  push_cast at h1; linarith only [h1, hlog2]

private lemma s6_bounds {d : ℕ} (hd : d0Nat ≤ d) :
    let s6 := Nat.log 2 d / 6
    let d16 : ℝ := (2 : ℝ) ^ s6
    (2 : ℝ) ^ 60 ≤ d16 ∧ d16 ^ 6 ≤ (d : ℝ) ∧ (d : ℝ) < 64 * d16 ^ 6 := by
  intro s6 d16
  have h2d : 2 ≤ d := two_le_d0Nat.trans hd
  have hlog_ge : 360 ≤ Nat.log 2 d := by
    have hlog_add : ∀ a b : ℕ, Nat.log 2 (2 ^ a * 2 ^ b) = a + b := fun a b => by
      rw [← pow_add, Nat.log_pow (by decide : 1 < 2)]
    exact (hlog_add 180 180).symm.trans_le (Nat.log_mono_right hd)
  have hs6_ge : 60 ≤ s6 := by dsimp [s6]; omega
  refine ⟨pow_le_pow_right₀ (by norm_num) hs6_ge, ?_, ?_⟩
  · have h6 : 6 * s6 ≤ Nat.log 2 d := by dsimp [s6]; omega
    have hn : 2 ^ (6 * s6) ≤ d :=
      (Nat.pow_le_pow_right (by decide) h6).trans (Nat.pow_log_le_self 2 (by omega))
    have hR : ((2 ^ (6 * s6) : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn
    have heq : d16 ^ 6 = ((2 ^ (6 * s6) : ℕ) : ℝ) := by
      dsimp [d16]; rw [← pow_mul, mul_comm s6 6]; push_cast; rfl
    rwa [heq]
  · have h6 : Nat.log 2 d + 1 ≤ 6 * s6 + 6 := by dsimp [s6]; omega
    have hn : d < 2 ^ (6 * s6 + 6) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d).trans_le (Nat.pow_le_pow_right (by decide) h6)
    have hR : (d : ℝ) < ((2 ^ (6 * s6 + 6) : ℕ) : ℝ) := by exact_mod_cast hn
    have heq : 64 * d16 ^ 6 = ((2 ^ (6 * s6 + 6) : ℕ) : ℝ) := by
      dsimp [d16]; rw [← pow_mul, mul_comm s6 6, pow_add]; push_cast; ring
    rwa [heq]

private lemma L7_le_d16 {d : ℕ} (hd : d0Nat ≤ d) :
    Real.log ((d : ℝ) + 2) ^ 7 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6) := by
  set L := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd
  have hL_nn : 0 ≤ L := by linarith only [hL249]
  have ⟨_, _, hd_ub⟩ := s6_bounds hd
  have htay : L ^ 200 / (Nat.factorial 200 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL_nn 200
  rw [Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)] at htay
  have hf_pos : (0 : ℝ) < (Nat.factorial 200 : ℝ) := by positivity
  have hL200 : L ^ 200 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := by
    have := (div_le_iff₀ hf_pos).mp htay; linarith only [this]
  have hpow : (249 : ℝ) ^ 158 * L ^ 42 ≤ L ^ 200 := by
    calc (249 : ℝ) ^ 158 * L ^ 42 ≤ L ^ 158 * L ^ 42 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL249 158) (pow_nonneg hL_nn 42)
      _ = L ^ 200 := by rw [← pow_add]
  have hd2 : (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (two_le_d0Nat.trans hd)
    linarith only [hd_ub, h2d]
  have hconst : (Nat.factorial 200 : ℝ) * 128 ≤ (249 : ℝ) ^ 158 := by
    exact_mod_cast (by norm_num : Nat.factorial 200 * 128 ≤ 249 ^ 158)
  have h42 : (L ^ 7) ^ 6 ≤ d16 ^ 6 := by
    have h1 : (249 : ℝ) ^ 158 * L ^ 42 ≤ (Nat.factorial 200 : ℝ) * 128 * d16 ^ 6 := by
      calc (249 : ℝ) ^ 158 * L ^ 42 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := hpow.trans hL200
        _ ≤ (Nat.factorial 200 : ℝ) * (128 * d16 ^ 6) := mul_le_mul_of_nonneg_left hd2 hf_pos.le
        _ = _ := by ring
    have h2 : (249 : ℝ) ^ 158 * L ^ 42 ≤ (249 : ℝ) ^ 158 * d16 ^ 6 :=
      h1.trans (mul_le_mul_of_nonneg_right hconst (by positivity))
    have h3 : L ^ 42 ≤ d16 ^ 6 := le_of_mul_le_mul_left h2 (by positivity)
    rwa [← pow_mul]
  exact (pow_le_pow_iff_left₀ (pow_nonneg hL_nn 7) (by positivity) (by decide : 6 ≠ 0)).mp h42

private lemma L_hi_bounds {d : ℕ} (hd : d0Nat ≤ d) (hL715 : (715 : ℝ) ≤ Real.log ((d : ℝ) + 2)) :
    let L := Real.log ((d : ℝ) + 2)
    let d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
    (10 : ℝ) ^ 9 * L ^ 18 ≤ d16 ^ 3 ∧ L ^ 29 ≤ d16 ^ 4 := by
  intro L d16
  have hL_nn : 0 ≤ L := by linarith only [hL715]
  have ⟨_, _, hd_ub⟩ := s6_bounds hd
  have htay : L ^ 200 / (Nat.factorial 200 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL_nn 200
  rw [Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)] at htay
  have hf_pos : (0 : ℝ) < (Nat.factorial 200 : ℝ) := by positivity
  have hL200 : L ^ 200 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := by
    have := (div_le_iff₀ hf_pos).mp htay; linarith only [this]
  have hd2 : (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (two_le_d0Nat.trans hd)
    linarith only [hd_ub, h2d]
  have hmain : L ^ 200 ≤ (Nat.factorial 200 : ℝ) * 128 * d16 ^ 6 := by
    calc L ^ 200 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := hL200
      _ ≤ (Nat.factorial 200 : ℝ) * (128 * d16 ^ 6) := mul_le_mul_of_nonneg_left hd2 hf_pos.le
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hpow : (715 : ℝ) ^ 164 * L ^ 36 ≤ L ^ 200 := by
      calc (715 : ℝ) ^ 164 * L ^ 36 ≤ L ^ 164 * L ^ 36 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL715 164) (pow_nonneg hL_nn 36)
        _ = L ^ 200 := by rw [← pow_add]
    have hc : (Nat.factorial 200 : ℝ) * 128 * (10 : ℝ) ^ 18 ≤ (715 : ℝ) ^ 164 := by
      exact_mod_cast (by norm_num : Nat.factorial 200 * 128 * 10 ^ 18 ≤ 715 ^ 164)
    have hsq : ((10 : ℝ) ^ 9 * L ^ 18) ^ 2 ≤ (d16 ^ 3) ^ 2 := by
      have h1 : (715 : ℝ) ^ 164 * ((10 : ℝ) ^ 9 * L ^ 18) ^ 2 ≤
          (Nat.factorial 200 : ℝ) * 128 * (10 : ℝ) ^ 18 * d16 ^ 6 := by
        have := mul_le_mul_of_nonneg_left (hpow.trans hmain) (show (0 : ℝ) ≤ (10 : ℝ) ^ 18 by positivity)
        linarith only [this]
      have h2 : (715 : ℝ) ^ 164 * ((10 : ℝ) ^ 9 * L ^ 18) ^ 2 ≤ (715 : ℝ) ^ 164 * (d16 ^ 3) ^ 2 := by
        rw [show (d16 ^ 3) ^ 2 = d16 ^ 6 by ring]
        exact h1.trans (mul_le_mul_of_nonneg_right hc (by positivity))
      exact le_of_mul_le_mul_left h2 (by positivity)
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hsq
  · have hpow : (715 : ℝ) ^ 156 * L ^ 44 ≤ L ^ 200 := by
      calc (715 : ℝ) ^ 156 * L ^ 44 ≤ L ^ 156 * L ^ 44 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL715 156) (pow_nonneg hL_nn 44)
        _ = L ^ 200 := by rw [← pow_add]
    have hc : (Nat.factorial 200 : ℝ) * 128 ≤ (715 : ℝ) ^ 156 := by
      exact_mod_cast (by norm_num : Nat.factorial 200 * 128 ≤ 715 ^ 156)
    have h44 : L ^ 44 ≤ d16 ^ 6 :=
      le_of_mul_le_mul_left ((hpow.trans hmain).trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by positivity)
    have h2 : (L ^ 29) ^ 2 ≤ (d16 ^ 4) ^ 2 := by
      have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd
      have hL14 : L ^ 14 ≤ d16 ^ 2 := by
        have := pow_le_pow_left₀ (pow_nonneg hL_nn 7) hL7 2
        linarith only [this]
      calc (L ^ 29) ^ 2 = L ^ 44 * L ^ 14 := by ring
        _ ≤ d16 ^ 6 * d16 ^ 2 := mul_le_mul h44 hL14 (by positivity) (by positivity)
        _ = (d16 ^ 4) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp h2

private lemma keep_inv_pow50_le_d16 {d : ℕ} (hd : d0Nat ≤ d) :
    let L := Real.log ((d : ℝ) + 2)
    let keep := Real.exp (-L / 400)
    (keep⁻¹) ^ 50 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6) := by
  intro L keep
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  have ⟨hd16_ge, _, hd_ub⟩ := s6_bounds hd
  have hkeep_inv : keep⁻¹ = Real.exp (L / 400) := by dsimp [keep]; rw [← Real.exp_neg]; congr 1; ring
  have h8 : ((keep⁻¹) ^ 50) ^ 8 = (d : ℝ) + 2 := by
    rw [hkeep_inv, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [show ((8 : ℕ) : ℝ) * (((50 : ℕ) : ℝ) * (L / 400)) = L from by push_cast; ring]
    exact Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)
  have hd2 : (d : ℝ) + 2 ≤ d16 ^ 8 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (two_le_d0Nat.trans hd)
    have h128 : (128 : ℝ) ≤ d16 ^ 2 := by
      calc (128 : ℝ) ≤ (2 : ℝ) ^ 120 := by norm_num
        _ = ((2 : ℝ) ^ 60) ^ 2 := by ring
        _ ≤ d16 ^ 2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 60) hd16_ge 2
    calc (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by linarith only [hd_ub, h2d]
      _ ≤ d16 ^ 2 * d16 ^ 6 := mul_le_mul_of_nonneg_right h128 (by positivity)
      _ = d16 ^ 8 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp (h8.le.trans hd2)

private lemma stage1b_L4_le_d {d : ℕ} (hd : d0Nat ≤ d) :
    (10 ^ 9 : ℝ) * (Real.log ((d : ℝ) + 2)) ^ 4 ≤ (d : ℝ) := by
  set L := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd
  have hL4 : L ^ 4 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL249] : 1 ≤ L) (by decide : 4 ≤ 7)).trans hL7
  have hd16_5 : (10 ^ 9 : ℝ) ≤ d16 ^ 5 := by
    calc (10 ^ 9 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
      _ ≤ (2 : ℝ) ^ 300 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((2 : ℝ) ^ 60) ^ 5 := by rw [← pow_mul]
      _ ≤ d16 ^ 5 := pow_le_pow_left₀ (by positivity) hd16_ge 5
  calc (10 ^ 9 : ℝ) * L ^ 4 ≤ d16 ^ 5 * d16 := mul_le_mul hd16_5 hL4 (by positivity) (by positivity)
    _ = d16 ^ 6 := by ring
    _ ≤ (d : ℝ) := hd16_6

/-! ### 2. Stage 0a & Stage 0b (Degeneracy Closures) -/

private lemma exists_le_expVal {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ) :
    ∃ x : α, 0 < P.w x ∧ f x ≤ expVal P f := by
  by_contra h
  push Not at h
  have hex : ∃ x : α, 0 < P.w x := by
    by_contra h0; push Not at h0
    have hsum0 : ∑ x : α, P.w x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (h0 x) (P.nonneg x)
    linarith only [P.sum_eq_one, hsum0]
  rcases hex with ⟨x0, hx0⟩
  have hlt : ∑ x : α, P.w x * expVal P f < ∑ x : α, P.w x * f x :=
    Finset.sum_lt_sum
      (fun x _ => by
        by_cases hp : 0 < P.w x
        · exact mul_le_mul_of_nonneg_left (h x hp).le hp.le
        · have hz : P.w x = 0 := le_antisymm (le_of_not_gt hp) (P.nonneg x)
          simp [hz])
      ⟨x0, mem_univ x0, mul_lt_mul_of_pos_left (h x0 hx0) hx0⟩
  rw [← Finset.sum_mul, P.sum_eq_one, one_mul] at hlt
  exact lt_irrefl _ hlt

private lemma card_filter_val_lt {k m : ℕ} :
    (Finset.univ.filter fun j : Fin k => j.val < m).card ≤ m := by
  by_cases hm : m = 0
  · subst hm; simp
  · refine (Finset.card_le_card_of_injOn
      (fun j : Fin k => if h : j.val < m then (⟨j.val, h⟩ : Fin m) else ⟨0, Nat.pos_of_ne_zero hm⟩)
      (fun _ _ => mem_univ _)
      (fun j1 h1 j2 h2 heq => by
        have l1 := (mem_filter.mp h1).2; have l2 := (mem_filter.mp h2).2
        simp only [dif_pos l1, dif_pos l2] at heq
        exact Fin.ext (congrArg (fun x : Fin m => x.val) heq))).trans (by simp)

/-- Concatenate 4 disjoint blocks of vertices covering `Fin k`. -/
private lemma exists_equiv_four_blocks {k : ℕ}
    (S1 S2 S3 S4 : Finset (Fin k))
    (e1 : Fin S1.card → Fin k) (he1_m : ∀ i, e1 i ∈ S1) (he1_i : Function.Injective e1)
    (e2 : Fin S2.card → Fin k) (he2_m : ∀ i, e2 i ∈ S2) (he2_i : Function.Injective e2)
    (e3 : Fin S3.card → Fin k) (he3_m : ∀ i, e3 i ∈ S3) (he3_i : Function.Injective e3)
    (e4 : Fin S4.card → Fin k) (he4_m : ∀ i, e4 i ∈ S4) (he4_i : Function.Injective e4)
    (h12 : Disjoint S1 S2) (h13 : Disjoint S1 S3) (h14 : Disjoint S1 S4)
    (h23 : Disjoint S2 S3) (h24 : Disjoint S2 S4) (h34 : Disjoint S3 S4)
    (hun : S1 ∪ S2 ∪ S3 ∪ S4 = Finset.univ) :
    ∃ (e : Fin k → Fin k),
      Function.Injective e ∧
      (∀ (i : Fin k) (_hi : i.val < S1.card), e i = e1 ⟨i.val, _hi⟩) ∧
      (∀ (i : Fin k) (h1 : S1.card ≤ i.val) (h2 : i.val < S1.card + S2.card),
        e i = e2 ⟨i.val - S1.card, Nat.sub_lt_left_of_lt_add h1 h2⟩) ∧
      (∀ (i : Fin k) (h1 : S1.card + S2.card ≤ i.val) (h2 : i.val < S1.card + S2.card + S3.card),
        e i = e3 ⟨i.val - S1.card - S2.card, by
          have hsub : i.val - (S1.card + S2.card) < S3.card := Nat.sub_lt_left_of_lt_add h1 h2
          rwa [← Nat.sub_sub] at hsub⟩) ∧
      (∀ (i : Fin k) (h1 : S1.card + S2.card + S3.card ≤ i.val),
        e i = e4 ⟨i.val - S1.card - S2.card - S3.card, by
          have hc : S1.card + S2.card + S3.card + S4.card = k := by
            have := congrArg Finset.card hun
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
                  ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
                Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
                Finset.card_union_of_disjoint h12, Finset.card_univ, Fintype.card_fin] at this
            exact this
          have := i.2
          omega⟩) := by
  have hc : S1.card + S2.card + S3.card + S4.card = k := by
    have := congrArg Finset.card hun
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨h14, h24⟩, h34⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
        Finset.card_union_of_disjoint h12, Finset.card_univ, Fintype.card_fin] at this
    exact this
  let e : Fin k → Fin k := fun i =>
    if h1 : i.val < S1.card then e1 ⟨i.val, h1⟩
    else if h2 : i.val < S1.card + S2.card then e2 ⟨i.val - S1.card, by omega⟩
    else if h3 : i.val < S1.card + S2.card + S3.card then e3 ⟨i.val - S1.card - S2.card, by omega⟩
    else e4 ⟨i.val - S1.card - S2.card - S3.card, by omega⟩
  have hinj : Function.Injective e := by
    intro i j hij; dsimp [e] at hij
    by_cases hi1 : i.val < S1.card <;> by_cases hj1 : j.val < S1.card
    · simp only [dif_pos hi1, dif_pos hj1] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (he1_i hij))
    · simp only [dif_pos hi1, dif_neg hj1] at hij
      split_ifs at hij with hj2 hj3
      · exact absurd (hij ▸ he2_m _) (Finset.disjoint_left.mp h12 (he1_m _))
      · exact absurd (hij ▸ he3_m _) (Finset.disjoint_left.mp h13 (he1_m _))
      · exact absurd (hij ▸ he4_m _) (Finset.disjoint_left.mp h14 (he1_m _))
    · simp only [dif_neg hi1, dif_pos hj1] at hij
      split_ifs at hij with hi2 hi3
      · exact absurd (hij.symm ▸ he2_m _) (Finset.disjoint_left.mp h12 (he1_m _))
      · exact absurd (hij.symm ▸ he3_m _) (Finset.disjoint_left.mp h13 (he1_m _))
      · exact absurd (hij.symm ▸ he4_m _) (Finset.disjoint_left.mp h14 (he1_m _))
    · simp only [dif_neg hi1, dif_neg hj1] at hij
      by_cases hi2 : i.val < S1.card + S2.card <;> by_cases hj2 : j.val < S1.card + S2.card
      · simp only [dif_pos hi2, dif_pos hj2] at hij
        have := congrArg Fin.val (he2_i hij); exact Fin.ext (by dsimp at this; omega)
      · simp only [dif_pos hi2, dif_neg hj2] at hij
        split_ifs at hij with hj3
        · exact absurd (hij ▸ he3_m _) (Finset.disjoint_left.mp h23 (he2_m _))
        · exact absurd (hij ▸ he4_m _) (Finset.disjoint_left.mp h24 (he2_m _))
      · simp only [dif_neg hi2, dif_pos hj2] at hij
        split_ifs at hij with hi3
        · exact absurd (hij.symm ▸ he3_m _) (Finset.disjoint_left.mp h23 (he2_m _))
        · exact absurd (hij.symm ▸ he4_m _) (Finset.disjoint_left.mp h24 (he2_m _))
      · simp only [dif_neg hi2, dif_neg hj2] at hij
        by_cases hi3 : i.val < S1.card + S2.card + S3.card <;>
        by_cases hj3 : j.val < S1.card + S2.card + S3.card
        · simp only [dif_pos hi3, dif_pos hj3] at hij
          have := congrArg Fin.val (he3_i hij); exact Fin.ext (by dsimp at this; omega)
        · simp only [dif_pos hi3, dif_neg hj3] at hij
          exact absurd (hij ▸ he4_m _) (Finset.disjoint_left.mp h34 (he3_m _))
        · simp only [dif_neg hi3, dif_pos hj3] at hij
          exact absurd (hij.symm ▸ he4_m _) (Finset.disjoint_left.mp h34 (he3_m _))
        · simp only [dif_neg hi3, dif_neg hj3] at hij
          have := congrArg Fin.val (he4_i hij); exact Fin.ext (by dsimp at this; omega)
  refine ⟨e, hinj,
    fun i h1 => by simp [e, h1],
    fun i h1 h2 => by simp [e, show ¬ i.val < S1.card by omega, h2],
    fun i h1 h2 => by simp [e, show ¬ i.val < S1.card by omega, show ¬ i.val < S1.card + S2.card by omega, h2],
    fun i h1 => by simp [e, show ¬ i.val < S1.card by omega, show ¬ i.val < S1.card + S2.card by omega,
      show ¬ i.val < S1.card + S2.card + S3.card by omega]⟩

private lemma stage0a_ab_small_d {n m t k d d_A' e_A : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B A_core A_ind : Finset (Fin k))
    (eC : Fin A_core.card → Fin k)
    (heC_m : ∀ i, eC i ∈ A_core) (heC_i : Function.Injective eC)
    (heC_bd : ∀ i, (Finset.univ.filter fun j : Fin A_core.card => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d_A')
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (_hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hAc_disj : Disjoint A_core A_ind) (hAc_un : A_core ∪ A_ind = A)
    (hA_ind_no : ∀ u ∈ A_ind, ∀ v ∈ A, ¬ H.Adj u v)
    (he_A_eq : internalEdgeCount H A = e_A)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hk_le_2e : k ≤ 2 * H.edgeFinset.card)
    (hcore_pot : 200000 * d_A' * e_A ≤ m)
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hd_small : d < d0Nat) : HasRainbow c H := by
  set e := H.edgeFinset.card
  have hL_lt : Real.log ((d : ℝ) + 2) < 250 := log_d0_lt_250 hd_small
  have hm8 : 8 * d * e ≤ m := by
    have h1 : (8 : ℝ) * (d : ℝ) * (e : ℝ) ≤ (m : ℝ) := by
      have hstep : (m : ℝ) * Real.log ((d : ℝ) + 2) ≤ (m : ℝ) * 250 :=
        mul_le_mul_of_nonneg_left hL_lt.le (Nat.cast_nonneg m)
      linarith only [hm, hstep]
    exact_mod_cast h1
  let eqAi : Fin A_ind.card ≃ {u // u ∈ A_ind} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_ind)).symm
  let eqB : Fin B.card ≃ {u // u ∈ B} := (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
  let eqE : Fin (∅ : Finset (Fin k)).card → Fin k := fun i => i.elim0
  have hAc_B : Disjoint A_core B := hdisj.mono_left (hAc_un ▸ Finset.subset_union_left)
  have hAi_B : Disjoint A_ind B := hdisj.mono_left (hAc_un ▸ Finset.subset_union_right)
  have hun4 : A_core ∪ A_ind ∪ B ∪ ∅ = Finset.univ := by simp [hAc_un, hun]
  rcases exists_equiv_four_blocks A_core A_ind B ∅
      eC heC_m heC_i
      (fun i => (eqAi i).1) (fun i => (eqAi i).2) (fun _ _ h => eqAi.injective (Subtype.ext h))
      (fun i => (eqB i).1) (fun i => (eqB i).2) (fun _ _ h => eqB.injective (Subtype.ext h))
      eqE (fun i => i.elim0) (fun i => i.elim0)
      hAc_disj hAc_B (Finset.disjoint_empty_right _) hAi_B (Finset.disjoint_empty_right _)
      (Finset.disjoint_empty_right _) hun4
    with ⟨ord, hord_inj, h1, h2, h3, _⟩
  let eqv : Fin k ≃ Fin k := Equiv.ofBijective ord ((Fintype.bijective_iff_injective_and_card ord).mpr ⟨hord_inj, rfl⟩)
  let H' : SimpleGraph (Fin k) := H.comap eqv
  have he_eq : H'.edgeFinset.card = e := by
    refine Finset.card_nbij (Sym2.map eqv) ?_ (fun _ _ _ _ h => Sym2.map.injective eqv.injective h) ?_
    · intro ed hed; rcases ed with ⟨u, v⟩
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_edgeFinset (G := H)).mpr
        ((SimpleGraph.mem_edgeFinset (G := H')).mp hed))
    · intro ed hed; rcases ed with ⟨u, v⟩
      exact ⟨s(eqv.symm u, eqv.symm v), by simp only [H'] at hed ⊢; simpa using hed, by simp⟩
  have hbd_core : ∀ i : Fin k, i.val < A_core.card → backDeg H' i ≤ d_A' := by
    intro i hi
    unfold backDeg
    refine (Finset.card_le_card_of_injOn (fun j : Fin k => if h : j.val < A_core.card then ⟨j.val, h⟩ else ⟨0, by omega⟩)
      (fun j hj => by
        rcases mem_filter.mp hj with ⟨_, hji, ha⟩
        have hlt : j.val < A_core.card := lt_trans hji hi
        simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, dif_pos hlt]
        have he1 : eqv i = eC ⟨i.val, hi⟩ := h1 i hi
        have he2 : eqv j = eC ⟨j.val, hlt⟩ := h1 j hlt
        exact ⟨hji, by change H.Adj (eqv j) (eqv i) at ha; rwa [he1, he2] at ha⟩)
      (fun j1 hj1 j2 hj2 heq => by
        have l1 : j1.val < A_core.card := lt_trans (mem_filter.mp hj1).2.1 hi
        have l2 : j2.val < A_core.card := lt_trans (mem_filter.mp hj2).2.1 hi
        simp only [dif_pos l1, dif_pos l2] at heq
        exact Fin.ext (congrArg (fun x : Fin A_core.card => x.val) heq))).trans (heC_bd ⟨i.val, hi⟩)
  have hbd_ind : ∀ i : Fin k, A_core.card ≤ i.val → i.val < A_core.card + A_ind.card → backDeg H' i = 0 := by
    intro i hlo hhi
    unfold backDeg
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hji, ha⟩ => ?_)
    have hiA : eqv i ∈ A_ind := by
      have : eqv i = (eqAi ⟨i.val - A_core.card, by omega⟩).1 := h2 i hlo hhi
      rw [this]; exact (eqAi _).2
    have hjA : eqv j ∈ A := by
      by_cases h1j : j.val < A_core.card
      · rw [show eqv j = eC ⟨j.val, h1j⟩ from h1 j h1j]
        exact hAc_un ▸ mem_union_left _ (heC_m _)
      · rw [show eqv j = (eqAi ⟨j.val - A_core.card, by omega⟩).1 from h2 j (Nat.le_of_not_lt h1j) (by omega)]
        exact hAc_un ▸ mem_union_right _ (eqAi _).2
    exact hA_ind_no _ hiA _ hjA ha.symm
  have hbd_B : ∀ i : Fin k, A_core.card + A_ind.card ≤ i.val → backDeg H' i ≤ d := by
    intro i hlo
    have hlt_k : i.val < A_core.card + A_ind.card + B.card := by
      have := congrArg Finset.card hun4
      rw [Finset.union_empty, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAc_B, hAi_B⟩),
          Finset.card_union_of_disjoint hAc_disj, Finset.card_univ, Fintype.card_fin] at this
      omega
    have hiB : eqv i ∈ B := by
      rw [show eqv i = (eqB ⟨i.val - A_core.card - A_ind.card, by omega⟩).1 from h3 i hlo hlt_k]
      exact (eqB _).2
    have hc : backDeg H' i ≤ (H.neighborFinset (eqv i)).card := by
      unfold backDeg
      refine Finset.card_le_card_of_injOn eqv
        (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.2.symm)
        (fun _ _ _ _ h => eqv.injective h)
    exact hc.trans (hdegB _ hiB)
  have hsum_core : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < A_core.card), backDeg H' i ≤ e_A := by
    rw [← he_A_eq]; unfold internalEdgeCount
    have hsig : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < A_core.card), backDeg H' i =
        ((Finset.univ.filter fun i : Fin k => i.val < A_core.card).sigma fun i =>
          Finset.univ.filter fun j : Fin k => j.val < i.val ∧ H'.Adj j i).card := by
      simp [Finset.card_sigma, backDeg]
    rw [hsig]
    refine Finset.card_le_card_of_injOn (fun p => s(eqv p.2, eqv p.1))
      (fun p hp => by
        rcases Finset.mem_sigma.mp hp with ⟨hpi, hpj⟩
        rcases mem_filter.mp hpj with ⟨_, hlt, ha⟩
        have hi_lt : p.1.val < A_core.card := (mem_filter.mp hpi).2
        have hj_lt : p.2.val < A_core.card := lt_trans hlt hi_lt
        have hiA : eqv p.1 ∈ A := hAc_un ▸ mem_union_left _ (by rw [show eqv p.1 = eC ⟨p.1.val, hi_lt⟩ from h1 p.1 hi_lt]; exact heC_m _)
        have hjA : eqv p.2 ∈ A := hAc_un ▸ mem_union_left _ (by rw [show eqv p.2 = eC ⟨p.2.val, hj_lt⟩ from h1 p.2 hj_lt]; exact heC_m _)
        exact Finset.mem_coe.mpr (mem_filter.mpr
          ⟨(SimpleGraph.mem_edgeFinset (G := H)).mpr ha, by simp [edgeInSet, hjA, hiA]⟩))
      (fun p hp q hq heq => by
        have hp1 : p.2.val < p.1.val := (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
        have hq1 : q.2.val < q.1.val := (mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1
        rcases Sym2.eq_iff.mp heq with ⟨e2, e1⟩ | ⟨e2, e1⟩
        · have h_1 := eqv.injective e1; have h_2 := eqv.injective e2
          exact Sigma.ext h_1 (heq_of_eq h_2)
        · have h_1 := eqv.injective e1; have h_2 := eqv.injective e2
          omega)
  have hsum_B : ∑ i ∈ Finset.univ.filter (fun i : Fin k => A_core.card + A_ind.card ≤ i.val), backDeg H' i ≤ e := by
    rw [← he_eq]
    have hsig : ∑ i ∈ Finset.univ.filter (fun i : Fin k => A_core.card + A_ind.card ≤ i.val), backDeg H' i =
        ((Finset.univ.filter fun i : Fin k => A_core.card + A_ind.card ≤ i.val).sigma fun i =>
          Finset.univ.filter fun j : Fin k => j.val < i.val ∧ H'.Adj j i).card := by
      simp [Finset.card_sigma, backDeg]
    rw [hsig]
    exact Finset.card_le_card_of_injOn (fun p => s(p.2, p.1))
      (fun p hp => (SimpleGraph.mem_edgeFinset (G := H')).mpr (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2)
      (fun p hp q hq heq => by
        have hp1 : p.2.val < p.1.val := (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
        have hq1 : q.2.val < q.1.val := (mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1
        rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h2, h1⟩
        · exact Sigma.ext h1 (heq_of_eq h2)
        · omega)
  let A_p : ℕ := d_A' * e_A + d * e
  have hAp_pos : 1 ≤ A_p := by dsimp [A_p]; nlinarith
  have hk_le_2Ap : k ≤ 2 * A_p := by
    have : e ≤ d * e := Nat.le_mul_of_pos_left e (by omega)
    dsimp [A_p]; omega
  have hA_cond : ∀ i : Fin k, backDeg H' i * prevEdges H' i.val ≤ A_p := by
    intro i
    by_cases h1i : i.val < A_core.card
    · have hp_le : prevEdges H' i.val ≤ e_A := by
        rw [← he_A_eq]; unfold prevEdges internalEdgeCount
        change (Finset.univ.filter fun j : Fin k => j.val < i.val).sum (backDeg H') ≤ _
        have hsig : (Finset.univ.filter fun j : Fin k => j.val < i.val).sum (backDeg H') =
            ((Finset.univ.filter fun j : Fin k => j.val < i.val).sigma fun j =>
              Finset.univ.filter fun l : Fin k => l.val < j.val ∧ H'.Adj l j).card :=
          (Finset.card_sigma _ _).symm
        rw [hsig]
        refine Finset.card_le_card_of_injOn (fun p => s(eqv p.2, eqv p.1))
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hpj, hpl⟩
            rcases mem_filter.mp hpl with ⟨_, hlt, ha⟩
            have hj_lt : p.1.val < A_core.card := lt_trans (mem_filter.mp hpj).2 h1i
            have hl_lt : p.2.val < A_core.card := lt_trans hlt hj_lt
            have hjA : eqv p.1 ∈ A := hAc_un ▸ mem_union_left _ (by rw [show eqv p.1 = eC ⟨p.1.val, hj_lt⟩ from h1 p.1 hj_lt]; exact heC_m _)
            have hlA : eqv p.2 ∈ A := hAc_un ▸ mem_union_left _ (by rw [show eqv p.2 = eC ⟨p.2.val, hl_lt⟩ from h1 p.2 hl_lt]; exact heC_m _)
            exact Finset.mem_coe.mpr (mem_filter.mpr
              ⟨(SimpleGraph.mem_edgeFinset (G := H)).mpr ha, by simp [edgeInSet, hlA, hjA]⟩))
          (fun p hp q hq heq => by
            have hp1 : p.2.val < p.1.val := (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
            have hq1 : q.2.val < q.1.val := (mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1
            rcases Sym2.eq_iff.mp heq with ⟨e2, e1⟩ | ⟨e2, e1⟩
            · exact Sigma.ext (eqv.injective e1) (heq_of_eq (eqv.injective e2))
            · have := eqv.injective e1; have := eqv.injective e2; omega)
      have := Nat.mul_le_mul (hbd_core i h1i) hp_le
      dsimp [A_p]; omega
    · by_cases h2i : i.val < A_core.card + A_ind.card
      · rw [hbd_ind i (Nat.le_of_not_lt h1i) h2i, zero_mul]; exact Nat.zero_le _
      · have hp_le : prevEdges H' i.val ≤ e := by
          rw [← he_eq]; unfold prevEdges
          exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans (by
            have hsig : ∑ j : Fin k, backDeg H' j =
                ((Finset.univ : Finset (Fin k)).sigma fun j =>
                  Finset.univ.filter fun l : Fin k => l.val < j.val ∧ H'.Adj l j).card := by
              simp [Finset.card_sigma, backDeg]
            rw [hsig]
            exact Finset.card_le_card_of_injOn (fun p => s(p.2, p.1))
              (fun p hp => (SimpleGraph.mem_edgeFinset (G := H')).mpr (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.2)
              (fun p hp q hq heq => by
                have hp1 : p.2.val < p.1.val := (mem_filter.mp (Finset.mem_sigma.mp hp).2).2.1
                have hq1 : q.2.val < q.1.val := (mem_filter.mp (Finset.mem_sigma.mp hq).2).2.1
                rcases Sym2.eq_iff.mp heq with ⟨h2, h1⟩ | ⟨h2, h1⟩
                · exact Sigma.ext h1 (heq_of_eq h2)
                · omega))
        have := Nat.mul_le_mul (hbd_B i (Nat.le_of_not_lt h2i)) hp_le
        dsimp [A_p]; omega
  have h2B : 2 * potB H' ≤ A_p := by
    unfold potB
    have h2 : 2 * ∑ i : Fin k, backDeg H' i * (backDeg H' i - 1) / 2 ≤
        ∑ i : Fin k, backDeg H' i * (backDeg H' i - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ => Nat.mul_div_le _ 2
    have hsplit : ∑ i : Fin k, backDeg H' i * (backDeg H' i - 1) ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < A_core.card), d_A' * backDeg H' i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => A_core.card + A_ind.card ≤ i.val), d * backDeg H' i := by
      let S1 := Finset.univ.filter (fun i : Fin k => i.val < A_core.card)
      let S3 := Finset.univ.filter (fun i : Fin k => A_core.card + A_ind.card ≤ i.val)
      have hsub : ∀ i : Fin k, backDeg H' i * (backDeg H' i - 1) ≤
          (if i ∈ S1 then d_A' * backDeg H' i else 0) + (if i ∈ S3 then d * backDeg H' i else 0) := by
        intro i
        by_cases h1i : i.val < A_core.card
        · have hm1 : i ∈ S1 := mem_filter.mpr ⟨mem_univ _, h1i⟩
          rw [if_pos hm1]
          have hle1 : backDeg H' i - 1 ≤ d_A' := (Nat.sub_le _ 1).trans (hbd_core i h1i)
          have hmul : backDeg H' i * (backDeg H' i - 1) ≤ d_A' * backDeg H' i := by
            rw [mul_comm d_A']; exact Nat.mul_le_mul_left _ hle1
          exact hmul.trans (Nat.le_add_right _ _)
        · by_cases h2i : i.val < A_core.card + A_ind.card
          · rw [hbd_ind i (Nat.le_of_not_lt h1i) h2i]; simp
          · have hm3 : i ∈ S3 := mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt h2i⟩
            rw [if_pos hm3]
            have hle3 : backDeg H' i - 1 ≤ d := (Nat.sub_le _ 1).trans (hbd_B i (Nat.le_of_not_lt h2i))
            have hmul : backDeg H' i * (backDeg H' i - 1) ≤ d * backDeg H' i := by
              rw [mul_comm d]; exact Nat.mul_le_mul_left _ hle3
            exact hmul.trans (Nat.le_add_left _ _)
      calc ∑ i : Fin k, backDeg H' i * (backDeg H' i - 1)
          ≤ ∑ i : Fin k, ((if i ∈ S1 then d_A' * backDeg H' i else 0) +
              (if i ∈ S3 then d * backDeg H' i else 0)) := Finset.sum_le_sum fun i _ => hsub i
        _ = ∑ i ∈ S1, d_A' * backDeg H' i + ∑ i ∈ S3, d * backDeg H' i := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter]; simp
    have hfin : ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < A_core.card), d_A' * backDeg H' i +
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => A_core.card + A_ind.card ≤ i.val), d * backDeg H' i ≤ A_p := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left d_A' hsum_core) (Nat.mul_le_mul_left d hsum_B)
    exact (h2.trans hsplit).trans hfin
  have hm6 : 6 * A_p ≤ m := by
    have h1 : 200000 * (d_A' * e_A) ≤ m := by nlinarith only [hcore_pot]
    have h2 : 8 * (d * e) ≤ m := by nlinarith only [hm8]
    dsimp [A_p]; omega
  exact hasRainbow_of_equiv c eqv (fun u v => by simp [H'])
    (hasRainbow_of_pot_A_6le c hn ht H' (by
      have : H.edgeFinset.Nonempty := Finset.card_pos.mp he_pos
      rcases this with ⟨ed, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) ed.out.1.2)
      hAp_pos hk_le_2Ap hA_cond h2B hm6)

private lemma stage0b_ab_small_Bhi {n m t k d τ d_A' : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B B_hi B_lo A_core A_ind : Finset (Fin k))
    (eC : Fin A_core.card → Fin k)
    (heC_m : ∀ i, eC i ∈ A_core) (heC_i : Function.Injective eC)
    (heC_bd : ∀ i, (Finset.univ.filter fun j : Fin A_core.card => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d_A')
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B)
    (hAc_disj : Disjoint A_core A_ind) (hAc_un : A_core ∪ A_ind = A)
    (hA_ind_no : ∀ u ∈ A_ind, ∀ v ∈ A, ¬ H.Adj u v)
    (hB_lo_deg : ∀ w ∈ B_lo, (H.neighborFinset w).card ≤ τ)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hτ_pos : 1 ≤ τ) (hτ_le : (τ : ℝ) ≤ (d : ℝ) / (4 * Real.log ((d : ℝ) + 2)))
    (hL_pos : 0 < Real.log ((d : ℝ) + 2))
    (hk_pos : 1 ≤ k) (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hBhi_small : B_hi.card ≤ τ) (hdA_small : d_A' ≤ τ) : HasRainbow c H := by
  let eqBh : Fin B_hi.card ≃ {u // u ∈ B_hi} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_hi)).symm
  let eqAi : Fin A_ind.card ≃ {u // u ∈ A_ind} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_ind)).symm
  let eqBl : Fin B_lo.card ≃ {u // u ∈ B_lo} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_lo)).symm
  have hBh_sub : B_hi ⊆ B := hB_un ▸ Finset.subset_union_left
  have hBl_sub : B_lo ⊆ B := hB_un ▸ Finset.subset_union_right
  have hAc_sub : A_core ⊆ A := hAc_un ▸ Finset.subset_union_left
  have hAi_sub : A_ind ⊆ A := hAc_un ▸ Finset.subset_union_right
  have h12 : Disjoint B_hi A_core := hdisj.symm.mono hBh_sub hAc_sub
  have h13 : Disjoint B_hi A_ind := hdisj.symm.mono hBh_sub hAi_sub
  have h24 : Disjoint A_core B_lo := hdisj.mono hAc_sub hBl_sub
  have h34 : Disjoint A_ind B_lo := hdisj.mono hAi_sub hBl_sub
  have hun4 : B_hi ∪ A_core ∪ A_ind ∪ B_lo = Finset.univ := by
    ext v; rcases mem_union.mp (hun.symm ▸ mem_univ v) with hvA | hvB
    · rcases mem_union.mp (hAc_un.symm ▸ hvA) with h | h <;> simp [h]
    · rcases mem_union.mp (hB_un.symm ▸ hvB) with h | h <;> simp [h]
  rcases exists_equiv_four_blocks B_hi A_core A_ind B_lo
      (fun i => (eqBh i).1) (fun i => (eqBh i).2) (fun _ _ h => eqBh.injective (Subtype.ext h))
      eC heC_m heC_i
      (fun i => (eqAi i).1) (fun i => (eqAi i).2) (fun _ _ h => eqAi.injective (Subtype.ext h))
      (fun i => (eqBl i).1) (fun i => (eqBl i).2) (fun _ _ h => eqBl.injective (Subtype.ext h))
      h12 h13 hB_disj hAc_disj h24 h34 hun4
    with ⟨ord, hord_inj, h1, h2, h3, h4⟩
  let eqv : Fin k ≃ Fin k := Equiv.ofBijective ord ((Fintype.bijective_iff_injective_and_card ord).mpr ⟨hord_inj, rfl⟩)
  let H' : SimpleGraph (Fin k) := H.comap eqv
  have he_eq : H'.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_nbij (Sym2.map eqv) ?_ (fun _ _ _ _ h => Sym2.map.injective eqv.injective h) ?_
    · intro ed hed; rcases ed with ⟨u, v⟩
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_edgeFinset (G := H)).mpr
        ((SimpleGraph.mem_edgeFinset (G := H')).mp hed))
    · intro ed hed; rcases ed with ⟨u, v⟩
      exact ⟨s(eqv.symm u, eqv.symm v), by simp only [H'] at hed ⊢; simpa using hed, by simp⟩
  have hbd' : ∀ i : Fin k, backDeg H' i ≤ 2 * τ := by
    intro i
    by_cases h1i : i.val < B_hi.card
    · have hz : backDeg H' i = 0 := by
        unfold backDeg
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hji, ha⟩ => ?_)
        have hiB : eqv i ∈ B := hBh_sub (by rw [show eqv i = (eqBh ⟨i.val, h1i⟩).1 from h1 i h1i]; exact (eqBh _).2)
        have hjB : eqv j ∈ B := hBh_sub (by rw [show eqv j = (eqBh ⟨j.val, lt_trans hji h1i⟩).1 from h1 j (lt_trans hji h1i)]; exact (eqBh _).2)
        exact hB_ind _ hjB _ hiB ha
      omega
    · by_cases h2i : i.val < B_hi.card + A_core.card
      · have hei : eqv i = eC ⟨i.val - B_hi.card, by omega⟩ := h2 i (Nat.le_of_not_lt h1i) h2i
        have hsub : (Finset.univ.filter fun j : Fin k => j.val < i.val ∧ H'.Adj j i) ⊆
            (Finset.univ.filter fun j : Fin k => j.val < B_hi.card) ∪
            (Finset.univ.filter fun j : Fin k => B_hi.card ≤ j.val ∧ j.val < i.val ∧ H'.Adj j i) := by
          intro j hj; rcases mem_filter.mp hj with ⟨_, hji, ha⟩
          by_cases hjb : j.val < B_hi.card
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hjb⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hjb, hji, ha⟩)
        have hc1 : (Finset.univ.filter fun j : Fin k => j.val < B_hi.card).card ≤ B_hi.card := card_filter_val_lt
        have hc2 : (Finset.univ.filter fun j : Fin k => B_hi.card ≤ j.val ∧ j.val < i.val ∧ H'.Adj j i).card ≤ d_A' := by
          have hA_pos : 0 < A_core.card := by omega
          refine (Finset.card_le_card_of_injOn
            (fun j : Fin k => if h : B_hi.card ≤ j.val ∧ j.val < i.val then
                (⟨j.val - B_hi.card, by omega⟩ : Fin A_core.card) else ⟨0, hA_pos⟩)
            (fun j hj => by
              rw [Finset.mem_coe, Finset.mem_filter] at hj ⊢
              rcases hj with ⟨_, hjb, hji, ha⟩
              dsimp only; rw [dif_pos ⟨hjb, hji⟩]
              have hej : eqv j = eC ⟨j.val - B_hi.card, by omega⟩ := h2 j hjb (lt_trans hji h2i)
              exact ⟨mem_univ _, Nat.sub_lt_sub_right hjb hji,
                by change H.Adj (eqv j) (eqv i) at ha; rwa [hej, hei] at ha⟩)
            (fun j1 hj1 j2 hj2 heq => by
              have l1 := (mem_filter.mp hj1).2; have l2 := (mem_filter.mp hj2).2
              dsimp only at heq; rw [dif_pos ⟨l1.1, l1.2.1⟩, dif_pos ⟨l2.1, l2.2.1⟩] at heq
              have hv : j1.val - B_hi.card = j2.val - B_hi.card :=
                congrArg (fun x : Fin A_core.card => x.val) heq
              exact Fin.ext (by omega))).trans
            (heC_bd ⟨i.val - B_hi.card, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h1i) h2i⟩)
        unfold backDeg
        exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (by omega)
      · by_cases h3i : i.val < B_hi.card + A_core.card + A_ind.card
        · have hiAi : eqv i ∈ A_ind := by
            rw [show eqv i = (eqAi ⟨i.val - B_hi.card - A_core.card, by omega⟩).1 from
              h3 i (Nat.le_of_not_lt h2i) h3i]
            exact (eqAi _).2
          have hsub : (Finset.univ.filter fun j : Fin k => j.val < i.val ∧ H'.Adj j i) ⊆
              Finset.univ.filter fun j : Fin k => j.val < B_hi.card := by
            intro j hj; rcases mem_filter.mp hj with ⟨_, hji, ha⟩
            by_contra hnot; simp only [mem_filter, mem_univ, true_and] at hnot
            have hjA : eqv j ∈ A := by
              by_cases h2j : j.val < B_hi.card + A_core.card
              · rw [show eqv j = eC ⟨j.val - B_hi.card, by omega⟩ from h2 j (Nat.le_of_not_lt hnot) h2j]
                exact hAc_sub (heC_m _)
              · rw [show eqv j = (eqAi ⟨j.val - B_hi.card - A_core.card, by omega⟩).1 from
                  h3 j (Nat.le_of_not_lt h2j) (lt_trans hji h3i)]
                exact hAi_sub (eqAi _).2
            exact hA_ind_no _ hiAi _ hjA ha.symm
          have hc1 : (Finset.univ.filter fun j : Fin k => j.val < B_hi.card).card ≤ B_hi.card := card_filter_val_lt
          unfold backDeg; exact ((Finset.card_le_card hsub).trans hc1).trans (by omega)
        · have hiBl : eqv i ∈ B_lo := by
            rw [show eqv i = (eqBl ⟨i.val - B_hi.card - A_core.card - A_ind.card, _⟩).1 from
              h4 i (Nat.le_of_not_lt h3i)]
            exact (eqBl _).2
          have hc : backDeg H' i ≤ (H.neighborFinset (eqv i)).card := by
            unfold backDeg
            refine Finset.card_le_card_of_injOn eqv
              (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.2.symm)
              (fun _ _ _ _ h => eqv.injective h)
          exact (hc.trans (hB_lo_deg _ hiBl)).trans (by omega)
  have hm6 : 6 * (2 * τ) * H.edgeFinset.card ≤ m := by
    set L := Real.log ((d : ℝ) + 2)
    have h1 : (6 : ℝ) * (2 * (τ : ℝ)) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) := by
      have hde_nn : 0 ≤ (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
      calc (6 : ℝ) * (2 * (τ : ℝ)) * (H.edgeFinset.card : ℝ)
          ≤ 12 * ((d : ℝ) / (4 * L)) * (H.edgeFinset.card : ℝ) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num : (0 : ℝ) ≤ 12))
              (Nat.cast_nonneg H.edgeFinset.card)
            linarith only [this]
        _ = 3 * ((d : ℝ) * (H.edgeFinset.card : ℝ)) / L := by ring
        _ ≤ 2000 * ((d : ℝ) * (H.edgeFinset.card : ℝ)) / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hde_nn) hL_pos.le
        _ ≤ (m : ℝ) := (div_le_iff₀ hL_pos).mpr (by linarith only [hm])
    exact_mod_cast h1
  have hno_iso' : ∀ i : Fin k, ∃ j : Fin k, H'.Adj i j := fun i =>
    let ⟨w, hw⟩ := hno_iso (eqv i); ⟨eqv.symm w, by show H.Adj (eqv i) (eqv (eqv.symm w)); simpa using hw⟩
  exact hasRainbow_of_equiv c eqv (fun u v => Iff.rfl)
    (hasRainbow_of_backDeg_6de c hn ht H' hk_pos (by omega) hno_iso' hbd' (he_eq ▸ hm6))

/-! ### 3. Greedy Embedding Helper on `H_bip` -/

private lemma greedy_embed_bip_ab {n m t k a : ℕ}
    (hn_pos : 0 < n)
    (c : BalancedColoring n m t) (H_bip : SimpleGraph (Fin k))
    (A : Finset (Fin k)) (eA : Fin a → Fin k) (heA_inj : Function.Injective eA)
    (φ : Fin a → Fin n) (S : Finset (Fin k)) (hdisj : Disjoint S A)
    (hbip : ∀ w ∈ S, ∀ x : Fin k, H_bip.Adj w x → x ∈ A)
    (d_S colCap : ℕ) (hdeg : ∀ w ∈ S, (H_bip.neighborFinset w).card ≤ d_S)
    (usedV : Finset (Fin n)) (usedC : Finset (Fin m))
    (hcolCap : usedC.card + ∑ z ∈ S, (H_bip.neighborFinset z).card ≤ colCap)
    (hfit : ∀ w ∈ S, (usedV ∪ Finset.univ.image φ).card + S.card +
      (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + d_S * colCap * t < n) :
    ∃ f : Fin k → Fin n,
      (∀ w ∈ S, f w ∉ usedV ∪ Finset.univ.image φ) ∧
      (∀ w ∈ S, f w ∉ nonrainSet c H_bip eA w φ) ∧
      Set.InjOn f (S : Set (Fin k)) ∧
      (∀ w ∈ S, ∀ j : Fin a, H_bip.Adj w (eA j) → c.color (f w) (φ j) ∉ usedC) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ j₁ j₂ : Fin a,
        H_bip.Adj w₁ (eA j₁) → H_bip.Adj w₂ (eA j₂) →
        c.color (f w₁) (φ j₁) = c.color (f w₂) (φ j₂) →
        w₁ = w₂ ∧ j₁ = j₂) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0, hn_pos⟩, by simp, by simp, by simp, by simp, by simp⟩
  | @insert w S' hw_n ih =>
    have hsum_ins : ∑ z ∈ insert w S', (H_bip.neighborFinset z).card =
        (H_bip.neighborFinset w).card + ∑ z ∈ S', (H_bip.neighborFinset z).card := Finset.sum_insert hw_n
    have hc_ins : (insert w S').card = S'.card + 1 := Finset.card_insert_of_notMem hw_n
    rcases ih (hdisj.mono_left (Finset.subset_insert w S'))
        (fun z hz => hbip z (mem_insert_of_mem hz))
        (fun z hz => hdeg z (mem_insert_of_mem hz))
        (by omega) (fun z hz => by have := hfit z (mem_insert_of_mem hz); omega)
      with ⟨f', hf'_uv, hf'_nr, hf'_inj, hf'_uc, hf'_rain⟩
    let Jw : Finset (Fin a) := Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) w
    have hJw_le : Jw.card ≤ d_S :=
      (Finset.card_le_card_of_injOn eA
        (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
        (fun _ _ _ _ h => heA_inj h)).trans (hdeg w (mem_insert_self w S'))
    let colsS' : Finset (Fin m) :=
      S'.biUnion fun z => (Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) z).image fun j => c.color (f' z) (φ j)
    have hcolsS'_le : colsS'.card ≤ ∑ z ∈ S', (H_bip.neighborFinset z).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
        Finset.card_image_le.trans (Finset.card_le_card_of_injOn eA
          (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
          (fun _ _ _ _ h => heA_inj h)))
    let forbC : Finset (Fin m) := usedC ∪ colsS'
    have hforbC_le : forbC.card ≤ colCap := (Finset.card_union_le _ _).trans (by omega)
    let colBlk : Finset (Fin n) := Jw.biUnion fun j => forbC.biUnion fun col => c.colorNeighbors (φ j) col
    have hcolBlk_le : colBlk.card ≤ d_S * colCap * t := by
      calc colBlk.card ≤ ∑ j ∈ Jw, ∑ col ∈ forbC, (c.colorNeighbors (φ j) col).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        _ = Jw.card * forbC.card * t := by simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ d_S * colCap * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hJw_le hforbC_le)
    let forbV : Finset (Fin n) :=
      (usedV ∪ Finset.univ.image φ) ∪ (S'.image f') ∪
      (nonrainSet c H_bip eA w φ \ Finset.univ.image φ) ∪ colBlk
    have hforbV_lt : forbV.card < n := by
      have h1 := Finset.card_union_le
        ((usedV ∪ Finset.univ.image φ) ∪ S'.image f' ∪ (nonrainSet c H_bip eA w φ \ Finset.univ.image φ)) colBlk
      have h2 := Finset.card_union_le ((usedV ∪ Finset.univ.image φ) ∪ S'.image f')
        (nonrainSet c H_bip eA w φ \ Finset.univ.image φ)
      have h3 := Finset.card_union_le (usedV ∪ Finset.univ.image φ) (S'.image f')
      have h4 : (S'.image f').card ≤ S'.card := Finset.card_image_le
      have h5 := hfit w (mem_insert_self w S')
      have hS_ins : S'.card ≤ (insert w S').card := Finset.card_le_card (Finset.subset_insert w S')
      have hforb_le : forbV.card ≤ (usedV ∪ Finset.univ.image φ).card + (S'.image f').card +
          (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + colBlk.card :=
        h1.trans (Nat.add_le_add_right (h2.trans (Nat.add_le_add_right h3 _)) _)
      omega
    rcases Finset.card_pos.mp (by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forbV)
      rw [Finset.card_univ, Fintype.card_fin] at hsd
      have hlt : forbV.card < n := hforbV_lt
      omega : 0 < (Finset.univ \ forbV).card) with ⟨u, hu⟩
    have hunf : u ∉ forbV := (mem_sdiff.mp hu).2
    have hu_uv : u ∉ usedV ∪ Finset.univ.image φ := fun h =>
      hunf (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hu_S' : u ∉ S'.image f' := fun h =>
      hunf (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hu_nr : u ∉ nonrainSet c H_bip eA w φ := fun h =>
      hunf (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h, fun h' => hu_uv (mem_union_right _ h')⟩)))
    have hu_cb : u ∉ colBlk := fun h => hunf (mem_union_right _ h)
    have hu_col : ∀ j : Fin a, H_bip.Adj w (eA j) → c.color u (φ j) ∉ forbC := fun j hadj hmem =>
      hu_cb (Finset.mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hadj.symm⟩,
        Finset.mem_biUnion.mpr ⟨c.color u (φ j), hmem,
          BalancedColoring.mem_colorNeighbors.mpr
            ⟨fun he => hu_uv (mem_union_right _ (he ▸ Finset.mem_image_of_mem _ (mem_univ j))), c.symm (φ j) u⟩⟩⟩)
    refine ⟨Function.update f' w u, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · simpa using hu_uv
      · rw [Function.update_of_ne (show z ≠ w from fun h => hw_n (h ▸ hz'))]; exact hf'_uv z hz'
    · intro z hz; rcases mem_insert.mp hz with rfl | hz'
      · simpa using hu_nr
      · rw [Function.update_of_ne (show z ≠ w from fun h => hw_n (h ▸ hz'))]; exact hf'_nr z hz'
    · intro z1 hz1 z2 hz2 heq
      rcases mem_insert.mp hz1 with rfl | h1 <;> rcases mem_insert.mp hz2 with rfl | h2
      · rfl
      · exfalso; apply hu_S'
        rw [Function.update_self, Function.update_of_ne (show z2 ≠ z1 from fun h => hw_n (h ▸ h2))] at heq
        exact Finset.mem_image.mpr ⟨z2, h2, heq.symm⟩
      · exfalso; apply hu_S'
        rw [Function.update_of_ne (show z1 ≠ z2 from fun h => hw_n (h ▸ h1)), Function.update_self] at heq
        exact Finset.mem_image.mpr ⟨z1, h1, heq⟩
      · rw [Function.update_of_ne (show z1 ≠ w from fun h => hw_n (h ▸ h1)),
            Function.update_of_ne (show z2 ≠ w from fun h => hw_n (h ▸ h2))] at heq
        exact hf'_inj h1 h2 heq
    · intro z hz j hadj; rcases mem_insert.mp hz with rfl | hz'
      · rw [Function.update_self]; exact fun h => hu_col j hadj (mem_union_left _ h)
      · rw [Function.update_of_ne (show z ≠ w from fun h => hw_n (h ▸ hz'))]; exact hf'_uc z hz' j hadj
    · intro z1 hz1 z2 hz2 j1 j2 ha1 ha2 hc
      rcases mem_insert.mp hz1 with rfl | h1 <;> rcases mem_insert.mp hz2 with rfl | h2
      · rw [Function.update_self] at hc; refine ⟨rfl, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne (show j1.1 ≠ j2.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hu_nr (mem_filter.mpr ⟨mem_univ _, j1, j2, hlt, ha1.symm, ha2.symm, hc⟩)
        · exact hu_nr (mem_filter.mpr ⟨mem_univ _, j2, j1, hgt, ha2.symm, ha1.symm, hc.symm⟩)
      · exfalso
        rw [Function.update_self, Function.update_of_ne (show z2 ≠ z1 from fun h => hw_n (h ▸ h2))] at hc
        exact hu_col j1 ha1 (mem_union_right _ (Finset.mem_biUnion.mpr ⟨z2, h2,
          Finset.mem_image.mpr ⟨j2, mem_filter.mpr ⟨mem_univ _, ha2.symm⟩, hc.symm⟩⟩))
      · exfalso
        rw [Function.update_of_ne (show z1 ≠ z2 from fun h => hw_n (h ▸ h1)), Function.update_self] at hc
        exact hu_col j2 ha2 (mem_union_right _ (Finset.mem_biUnion.mpr ⟨z1, h1,
          Finset.mem_image.mpr ⟨j1, mem_filter.mpr ⟨mem_univ _, ha1.symm⟩, hc⟩⟩))
      · rw [Function.update_of_ne (show z1 ≠ w from fun h => hw_n (h ▸ h1)),
            Function.update_of_ne (show z2 ≠ w from fun h => hw_n (h ▸ h2))] at hc
        exact hf'_rain z1 h1 z2 h2 j1 j2 ha1 ha2 hc

/-! ### 4. Stage 1b & Stage 3 Modular Nibble Solvers (No Lower Bound on `b_hi`!) -/

private lemma stage1b_three_terms_le_ab {b_hi d e m n t N_0 D_0 L : ℝ}
    (hL4_d : (10 ^ 9 : ℝ) * L ^ 4 ≤ d) (hL249 : 249 ≤ L)
    (hbhi_pos : 0 < b_hi) (hd_pos : 0 < d) (he_pos : 0 < e) (hm_pos : 0 < m)
    (ht1 : 1 ≤ t) (hn_nn : 0 ≤ n) (hN0_pos : 0 < N_0) (hD0_pos : 0 < D_0)
    (hbhi_d_le : b_hi * d ≤ 4 * L * e)
    (he_lb : d ^ 2 / (32 * L ^ 2) ≤ e)
    (hm : 2000 * d * e ≤ m * L)
    (hm_div : 2000 * d * e / L ≤ m)
    (hN0_lb : (96 / 100 : ℝ) * m * t ≤ N_0)
    (hD0_lb : d * e * t ≤ D_0)
    (hn_ub : n ≤ (101 / 100 : ℝ) * m * t) :
    6 * b_hi ^ 2 * n * D_0 ^ 2 + 16 * b_hi * d ^ 5 * e ^ 3 * t ^ 4 +
        65536 * b_hi ^ 4 * d ^ 4 * n * t ^ 3 ≤
      b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (1000 * d)) := by
  have hL_pos : 0 < L := by linarith only [hL249]
  have ht_pos : 0 < t := by linarith only [ht1]
  have hd_big : (10 ^ 9 : ℝ) ≤ d :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith only [hL249]))).trans hL4_d
  have hT1 : 6 * b_hi ^ 2 * n * D_0 ^ 2 ≤ b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
    have h1 : 6 * b_hi * n ≤ N_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
      have hmt_pos : 0 < m * t := mul_pos hm_pos ht_pos
      have he_mt : e / (m * t) ≤ L / (2000 * d) := by
        rw [div_le_div_iff₀ hmt_pos (by positivity)]
        calc e * (2000 * d) = 2000 * d * e := by ring
          _ ≤ m * L := hm
          _ ≤ m * L * t := le_mul_of_one_le_right (by positivity) ht1
          _ = L * (m * t) := by ring
      have hb_n : 6 * b_hi * n ≤ 25 * L * e / d * (m * t) := by
        have hbd : b_hi ≤ 4 * L * e / d := (le_div_iff₀ hd_pos).mpr hbhi_d_le
        calc 6 * b_hi * n ≤ 6 * (4 * L * e / d) * ((101 / 100 : ℝ) * m * t) := by gcongr
          _ = (2424 / 100 : ℝ) * (L * e / d * (m * t)) := by ring
          _ ≤ 25 * (L * e / d * (m * t)) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 25 * L * e / d * (m * t) := by ring
      have hmul : 25 * L * e / d * (m * t) ≤ ((96 / 100 : ℝ) * m * t) ^ 2 * (L ^ 4 / (10000 * d)) := by
        have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL249] : 1 ≤ L) (by decide : 2 ≤ 4)
        have h100 : (25 : ℝ) / (2000 * d) ≤ ((96 / 100 : ℝ) ^ 2) / 10000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hd_big]
        have hstep : 25 * L * (e / (m * t)) / d ≤ (96 / 100 : ℝ) ^ 2 * L ^ 4 / (10000 * d) := by
          calc 25 * L * (e / (m * t)) / d ≤ 25 * L * (L / (2000 * d)) / d := by gcongr
            _ = (25 / (2000 * d)) * (L ^ 2 / d) := by ring
            _ ≤ ((96 / 100 : ℝ) ^ 2 / 10000) * (L ^ 4 / d) :=
                mul_le_mul h100 (div_le_div_of_nonneg_right hL2 hd_pos.le) (by positivity) (by positivity)
            _ = _ := by ring
        have hmult := mul_le_mul_of_nonneg_right hstep (sq_nonneg (m * t))
        have hl : 25 * L * (e / (m * t)) / d * (m * t) ^ 2 = 25 * L * e / d * (m * t) := by
          field_simp [hmt_pos.ne', hd_pos.ne']
        have hr : (96 / 100 : ℝ) ^ 2 * L ^ 4 / (10000 * d) * (m * t) ^ 2 =
            ((96 / 100 : ℝ) * m * t) ^ 2 * (L ^ 4 / (10000 * d)) := by ring
        linarith only [hmult, hl, hr]
      exact (hb_n.trans hmul).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hN0_lb 2) (by positivity))
    calc 6 * b_hi ^ 2 * n * D_0 ^ 2 = (6 * b_hi * n) * (b_hi * D_0 ^ 2) := by ring
      _ ≤ (N_0 ^ 2 * (L ^ 4 / (10000 * d))) * (b_hi * D_0 ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hT2 : 16 * b_hi * d ^ 5 * e ^ 3 * t ^ 4 ≤ b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d)) := by
    have he32 : d ^ 2 ≤ 32 * L ^ 2 * e := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 32 * L ^ 2)).mp he_lb; linarith only [this]
    have hcore : 16 * d ^ 5 * e ^ 3 * t ^ 4 ≤ N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d)) := by
      have hden_lb : ((96 / 100 : ℝ) * (2000 * d * e / L) * t) ^ 2 * (d * e * t) ^ 2 ≤ N_0 ^ 2 * D_0 ^ 2 := by
        have h1 : (96 / 100 : ℝ) * (2000 * d * e / L) * t ≤ N_0 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num)) ht_pos.le).trans hN0_lb
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
          (pow_le_pow_left₀ (by positivity) hD0_lb 2) (by positivity) (by positivity)
      have halg : 16 * d ^ 5 * e ^ 3 * t ^ 4 ≤
          ((96 / 100 : ℝ) * (2000 * d * e / L) * t) ^ 2 * (d * e * t) ^ 2 * (L ^ 4 / (2000 * d)) := by
        have hc : (512 : ℝ) ≤ (96 / 100 : ℝ) ^ 2 * 2000 ^ 2 / 2000 := by norm_num
        calc 16 * d ^ 5 * e ^ 3 * t ^ 4 = 16 * d ^ 2 * (d ^ 3 * e ^ 3 * t ^ 4) := by ring
          _ ≤ 16 * (32 * L ^ 2 * e) * (d ^ 3 * e ^ 3 * t ^ 4) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he32 (by norm_num)) (by positivity)
          _ = 512 * (L ^ 2 * d ^ 3 * e ^ 4 * t ^ 4) := by ring
          _ ≤ ((96 / 100 : ℝ) ^ 2 * 2000 ^ 2 / 2000) * (L ^ 2 * d ^ 3 * e ^ 4 * t ^ 4) :=
              mul_le_mul_of_nonneg_right hc (by positivity)
          _ = _ := by field_simp [hL_pos.ne', hd_pos.ne']
      exact halg.trans (mul_le_mul_of_nonneg_right hden_lb (by positivity))
    calc 16 * b_hi * d ^ 5 * e ^ 3 * t ^ 4 = b_hi * (16 * d ^ 5 * e ^ 3 * t ^ 4) := by ring
      _ ≤ b_hi * (N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d))) := mul_le_mul_of_nonneg_left hcore hbhi_pos.le
      _ = _ := by ring
  have hT3 : 65536 * b_hi ^ 4 * d ^ 4 * n * t ^ 3 ≤ b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
    have hcore : 65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3 ≤ N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
      have hbd3 : (b_hi * d) ^ 3 ≤ (4 * L * e) ^ 3 := pow_le_pow_left₀ (by positivity) hbhi_d_le 3
      have hnum : 65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3 ≤
          65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 := by
        calc 65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3 = 65536 * (b_hi * d) ^ 3 * (d * n * t ^ 3) := by ring
          _ ≤ 65536 * (4 * L * e) ^ 3 * (d * ((101 / 100 : ℝ) * m * t) * t ^ 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hbd3 (by norm_num))
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ub hd_pos.le) (by positivity))
                (by positivity) (by positivity)
          _ = _ := by ring
      have hden_lb : (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (2000 * d * e / L) * (d * e * t) ^ 2 ≤ N_0 ^ 2 * D_0 ^ 2 := by
        have hN2 : (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (2000 * d * e / L) ≤ N_0 ^ 2 := by
          have hm_step := mul_le_mul_of_nonneg_left hm_div (show 0 ≤ (96 / 100 : ℝ) ^ 2 * m by positivity)
          calc (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (2000 * d * e / L)
              = ((96 / 100 : ℝ) ^ 2 * m * (2000 * d * e / L)) * t ^ 2 := by ring
            _ ≤ ((96 / 100 : ℝ) ^ 2 * m * m) * t ^ 2 := mul_le_mul_of_nonneg_right hm_step (by positivity)
            _ = ((96 / 100 : ℝ) * m * t) ^ 2 := by ring
            _ ≤ N_0 ^ 2 := pow_le_pow_left₀ (by positivity) hN0_lb 2
        exact mul_le_mul hN2 (pow_le_pow_left₀ (by positivity) hD0_lb 2) (by positivity) (by positivity)
      have hcoef : (65536 : ℝ) * 64 * (101 / 100 : ℝ) * 10000 ≤ (96 / 100 : ℝ) ^ 2 * 2000 * d := by
        linarith only [hd_big]
      have hmid : 65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 ≤
          (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (2000 * d * e / L) * (d * e * t) ^ 2 * (L ^ 4 / (10000 * d)) := by
        have hstep := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000 by positivity)
        have hl : 65536 * 64 * (101 / 100 : ℝ) * 10000 * (L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000) =
            65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 := by ring
        have hr : (96 / 100 : ℝ) ^ 2 * 2000 * d * (L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000) =
            (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (2000 * d * e / L) * (d * e * t) ^ 2 * (L ^ 4 / (10000 * d)) := by
          field_simp [hL_pos.ne', hd_pos.ne']
        linarith only [hstep, hl, hr]
      exact (hnum.trans hmid).trans (mul_le_mul_of_nonneg_right hden_lb (by positivity))
    calc 65536 * b_hi ^ 4 * d ^ 4 * n * t ^ 3 = b_hi * (65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3) := by ring
      _ ≤ b_hi * (N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d))) := mul_le_mul_of_nonneg_left hcore hbhi_pos.le
      _ = _ := by ring
  have hsum : (L ^ 4 / (10000 * d)) + (L ^ 4 / (2000 * d)) + (L ^ 4 / (10000 * d)) ≤ L ^ 4 / (1000 * d) := by
    have hnn : 0 ≤ L ^ 4 / d := by positivity
    linarith only [hnn, show (L ^ 4 / (10000 * d)) + (L ^ 4 / (2000 * d)) + (L ^ 4 / (10000 * d)) = (7 / 10000 : ℝ) * (L ^ 4 / d) by ring,
      show L ^ 4 / (1000 * d) = (1 / 1000 : ℝ) * (L ^ 4 / d) by ring]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ b_hi * N_0 ^ 2 * D_0 ^ 2 by positivity)
  linarith only [hT1, hT2, hT3, hmul]

private lemma haxell_from_roundData_ab {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (S : Finset (Fin b)) (P : Fin b → Finset V) (N D Δ Q_max : ℕ)
    (rd : RoundData G S P N D Δ Q_max) (h2DN : 2 * D ≤ N) :
    ∃ f : Fin b → V, (∀ w ∈ S, f w ∈ P w) ∧ (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  let eS := rd.partEquiv
  let VS := rd.VS
  let Gsub : SimpleGraph {v : V // v ∈ VS} := G.induce (VS : Set V)
  let emb (i : Fin rd.s) : {u : V // u ∈ P (eS i).1} ↪ {v : V // v ∈ VS} :=
    ⟨fun u => ⟨u.1, Finset.mem_biUnion.mpr ⟨(eS i).1, (eS i).2, u.2⟩⟩,
      fun u1 u2 h => by cases u1; cases u2; cases h; rfl⟩
  let Psub : Fin rd.s → Finset {v : V // v ∈ VS} := fun i => (P (eS i).1).attach.map (emb i)
  have hdisj : ∀ i j, i ≠ j → Disjoint (Psub i) (Psub j) := fun i j hij =>
    Finset.disjoint_left.mpr fun v hvi hvj => by
      rcases Finset.mem_map.mp hvi with ⟨u1, _, he1⟩
      rcases Finset.mem_map.mp hvj with ⟨u2, _, he2⟩
      exact Finset.disjoint_left.mp (rd.hdisj _ (eS i).2 _ (eS j).2 (fun h => hij (eS.injective (Subtype.ext h))))
        u1.2 ((congrArg Subtype.val (he1.trans he2.symm)) ▸ u2.2)
  have hdeg : ∀ v : {v : V // v ∈ VS}, (Gsub.neighborFinset v).card ≤ D := fun v => by
    have hcard : (Gsub.neighborFinset v).card ≤ ((S.biUnion P).filter (G.Adj v.1)).card :=
      Finset.card_le_card_of_injOn (fun x => x.1)
        (fun x hx => by
          rw [Finset.mem_coe, Finset.mem_filter]
          exact ⟨x.2, (SimpleGraph.mem_neighborFinset Gsub v x).mp hx⟩)
        (fun _ _ _ _ h => Subtype.ext h)
    have h := rd.hdeg _ (rd.partOf v).2 v.1 (rd.mem_partOf v)
    unfold degIn at h
    exact hcard.trans (le_trans (le_of_eq (by
      congr 1; ext u; simp only [Finset.mem_filter])) h)
  have hcard : ∀ i : Fin rd.s, max 1 (2 * D) ≤ (Psub i).card := fun i => by
    rw [Finset.card_map, Finset.card_attach, rd.hcard (eS i).1 (eS i).2]; exact max_le rd.hN h2DN
  rcases haxell_independent_transversal Gsub Psub hdisj hdeg hcard with ⟨g, hg_mem, hg_ind⟩
  refine ⟨fun w => if hw : w ∈ S then (g (eS.symm ⟨w, hw⟩)).1 else Classical.arbitrary V,
    fun w hw => by
      simp only [dif_pos hw]
      rcases Finset.mem_map.mp (hg_mem (eS.symm ⟨w, hw⟩)) with ⟨u, _, heq⟩
      have hmem : (g (eS.symm ⟨w, hw⟩)).1 ∈ P (eS (eS.symm ⟨w, hw⟩)).1 :=
        (congrArg Subtype.val heq.symm) ▸ u.2
      simpa only [Equiv.apply_symm_apply] using hmem,
    fun w₁ hw₁ w₂ hw₂ hne hadj => by
      simp only [dif_pos hw₁, dif_pos hw₂] at hadj
      refine hg_ind _ _ (fun h => hne ?_) (by simpa [Gsub] using hadj)
      have hv : (eS (eS.symm ⟨w₁, hw₁⟩)).1 = (eS (eS.symm ⟨w₂, hw₂⟩)).1 := congrArg (fun j => (eS j).1) h
      simpa only [Equiv.apply_symm_apply] using hv⟩

private lemma stage3_hN_mc_ab {b_hi d e m t S_card N_0 D_0 Δ : ℕ}
    {L d16 keep r_0 c_step N_min q : ℝ}
    (hL715 : (715 : ℝ) ≤ L)
    (hd16_pos : 0 < d16) (hd16_1 : 1 ≤ d16) (hd16_ge : (2 : ℝ) ^ 60 ≤ d16) (hd16_6 : d16 ^ 6 ≤ (d : ℝ))
    (hd_pos : (0 : ℝ) < (d : ℝ)) (hd_ge1 : (1 : ℝ) ≤ (d : ℝ))
    (ht_pos : (0 : ℝ) < (t : ℝ)) (ht1 : (1 : ℝ) ≤ (t : ℝ))
    (he_pos : (0 : ℝ) < (e : ℝ)) (he_lb : (d : ℝ) ^ 2 / (32 * L ^ 2) ≤ (e : ℝ))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / L ≤ (m : ℝ))
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * L * (e : ℝ))
    (hS_le_R : (S_card : ℝ) ≤ (b_hi : ℝ))
    (hN0_pos : (0 : ℝ) < (N_0 : ℝ))
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (hN0_lt_2D0 : (N_0 : ℝ) < 2 * (D_0 : ℝ))
    (hD0_ub : (D_0 : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ))
    (hΔ_ub : (Δ : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ))
    (hL7 : L ^ 7 ≤ d16) (hL_le_d16 : L ≤ d16)
    (hkeep_pos : 0 < keep) (hkeep_inv_ge1 : 1 ≤ keep⁻¹) (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4)) (hNmin_def : N_min = keep * (N_0 : ℝ)) :
    (S_card : ℝ) * Real.exp (-2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 /
      ((S_card : ℝ) * (Δ : ℝ) ^ 2 + (N_0 : ℝ))) < 1 / 3 := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have hden_ub : (S_card : ℝ) * (Δ : ℝ) ^ 2 + (N_0 : ℝ) ≤ 10 * L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2 := by
    have h1 : (S_card : ℝ) * (Δ : ℝ) ^ 2 ≤ 5 * L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2 := by
      calc (S_card : ℝ) * (Δ : ℝ) ^ 2
          ≤ (b_hi : ℝ) * ((1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)) ^ 2 := by gcongr
        _ = (1001 / 1000 : ℝ) ^ 2 * ((b_hi : ℝ) * (d : ℝ)) * ((d : ℝ) ^ 3 * (t : ℝ) ^ 2) := by ring
        _ ≤ (1001 / 1000 : ℝ) ^ 2 * (4 * L * (e : ℝ)) * ((d : ℝ) ^ 3 * (t : ℝ) ^ 2) := by gcongr
        _ ≤ 5 * (L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2) := by
            have : 0 ≤ L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2 := by positivity
            nlinarith only [this]
        _ = _ := by ring
    have h2 : (N_0 : ℝ) ≤ 5 * L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2 := by
      have hprod1 : (1 : ℝ) ≤ L * (d : ℝ) ^ 2 * (t : ℝ) := by
        have hL1 : (1 : ℝ) ≤ L := by linarith only [hL715]
        have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
        calc (1 : ℝ) = 1 * 1 * 1 := by ring
          _ ≤ L * (d : ℝ) ^ 2 * (t : ℝ) := mul_le_mul (mul_le_mul hL1 hd2 (by norm_num) (by linarith only [hL1])) ht1 (by norm_num) (by positivity)
      calc (N_0 : ℝ) ≤ 2 * ((1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ)) := by linarith only [hN0_lt_2D0, hD0_ub]
        _ ≤ 5 * ((d : ℝ) * (e : ℝ) * (t : ℝ)) := by
            have hnn : 0 ≤ (d : ℝ) * (e : ℝ) * (t : ℝ) := by positivity
            linarith only [hnn]
        _ ≤ 5 * ((d : ℝ) * (e : ℝ) * (t : ℝ)) * (L * (d : ℝ) ^ 2 * (t : ℝ)) := le_mul_of_one_le_right (by positivity) hprod1
        _ = _ := by ring
    linarith only [h1, h2]
  have hnum_lb : 10 * keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2 ≤ 2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 := by
    have h2 : (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * (N_0 : ℝ) ≤ (1 / 20 : ℝ) * (c_step * r_0) * q * N_min := by
      calc _ = (99 / 100) * ((1 / 20 : ℝ) * (c_step * r_0) * N_min) := by rw [hc_def, hr0_def, hNmin_def]; field_simp [hL_pos.ne']; ring
        _ ≤ q * ((1 / 20 : ℝ) * (c_step * r_0) * N_min) := mul_le_mul_of_nonneg_right hq_lb (by rw [hc_def, hr0_def, hNmin_def]; positivity)
        _ = _ := by ring
    calc 10 * keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2
        ≤ (2 * (14157 / 4000 : ℝ) ^ 2) * (keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2) := by
            have hcoef : (10 : ℝ) ≤ 2 * (14157 / 4000 : ℝ) ^ 2 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2 by positivity)
            linarith only [hmul, show 10 * (keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2) = 10 * keep ^ 4 / L ^ 10 * (N_0 : ℝ) ^ 2 by ring]
      _ = 2 * ((14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * (N_0 : ℝ)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by norm_num)
  set u : ℝ := 2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 / ((S_card : ℝ) * (Δ : ℝ) ^ 2 + (N_0 : ℝ))
  set X : ℝ := 4 * L * (e : ℝ) / (d : ℝ)
  have hX_pos : 0 < X := by positivity
  have hS_le_X : (S_card : ℝ) ≤ X := hS_le_R.trans ((le_div_iff₀ hd_pos).mpr hbhi_d_le)
  have hX_ge : d16 ^ 5 / 8 ≤ X := by
    have h1 : d16 ^ 5 / 8 ≤ (d : ℝ) / (8 * L) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc d16 ^ 5 * (8 * L) ≤ d16 ^ 5 * (8 * d16) := by gcongr
        _ = d16 ^ 6 * 8 := by ring
        _ ≤ (d : ℝ) * 8 := by gcongr
    have h2 : (d : ℝ) / (8 * L) ≤ X := by
      calc (d : ℝ) / (8 * L) = 4 * L * ((d : ℝ) ^ 2 / (32 * L ^ 2)) / (d : ℝ) := by field_simp [hL_pos.ne', hd_pos.ne']; ring
        _ ≤ X := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he_lb (by positivity)) hd_pos.le
    exact h1.trans h2
  have hu_ge : X / d16 ^ 3 ≤ u := by
    have hN0_sq : (1920 / L) ^ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ (N_0 : ℝ) ^ 2 := by
      have h1 : (1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (N_0 : ℝ) := by
        have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num : (0 : ℝ) ≤ 96 / 100)) ht_pos.le
        have heq : (96 / 100 : ℝ) * (2000 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ) = (1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by ring
        linarith only [hm1, hN0_lb, heq]
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      linarith only [hsq, show ((1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ)) ^ 2 = (1920 / L) ^ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2 by ring]
    have hratio : X / d16 ^ 3 ≤ (10 * keep ^ 4 / L ^ 10 * ((1920 / L) ^ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2)) /
        (10 * L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : X * (10 * L * (d : ℝ) ^ 3 * (e : ℝ) * (t : ℝ) ^ 2) = 40 * L ^ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
        dsimp [X]; field_simp [hd_pos.ne']; ring
      have h2 : (10 * keep ^ 4 / L ^ 10 * ((1920 / L) ^ 2 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2)) * d16 ^ 3 =
          (10 * 1920 ^ 2) * (keep ^ 4 * d16 ^ 3 / L ^ 12) * (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
      rw [h1, h2]
      have h3 : 40 * L ^ 2 ≤ (10 * 1920 ^ 2) * (keep ^ 4 * d16 ^ 3 / L ^ 12) := by
        rw [show (10 * 1920 ^ 2 : ℝ) * (keep ^ 4 * d16 ^ 3 / L ^ 12) =
            10 * 1920 ^ 2 * keep ^ 4 * d16 ^ 3 / L ^ 12 by ring, le_div_iff₀ (by positivity)]
        have hk4 : keep⁻¹ ^ 4 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 4 ≤ 50)).trans hkeep_inv50
        have hL14 : L ^ 14 ≤ d16 ^ 2 := by rw [show L ^ 14 = (L ^ 7) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hL7 2
        have hprod : 40 * (keep⁻¹ ^ 4 * L ^ 14) ≤ (10 * 1920 ^ 2) * (d16 * d16 ^ 2) :=
          mul_le_mul (by norm_num) (mul_le_mul hk4 hL14 (by positivity) hd16_pos.le) (by positivity) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ keep ^ 4 by positivity)
        have hl : keep ^ 4 * (40 * (keep⁻¹ ^ 4 * L ^ 14)) = 40 * L ^ 2 * L ^ 12 := by field_simp [hkeep_pos.ne']
        have hr : keep ^ 4 * ((10 * 1920 ^ 2) * (d16 * d16 ^ 2)) = 10 * 1920 ^ 2 * keep ^ 4 * d16 ^ 3 := by ring
        linarith only [hmul, hl, hr]
      have hmul := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (d : ℝ) ^ 2 * (e : ℝ) ^ 2 * (t : ℝ) ^ 2 by positivity)
      linarith only [hmul]
    exact hratio.trans (div_le_div₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hN0_sq (by positivity)).trans hnum_lb)
      (by positivity) hden_ub)
  have hexp_u : 3 * X < Real.exp u := by
    have htay := Real.pow_div_factorial_le_exp u (le_trans (by positivity) hu_ge) 4
    rw [show (Nat.factorial 4 : ℝ) = 24 by norm_num] at htay
    have h3X : 3 * X < (X / d16 ^ 3) ^ 4 / 24 := by
      have hX3 : (d16 ^ 5 / 8) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX_ge 3
      have hbig : (36864 : ℝ) < d16 ^ 3 :=
        ((by norm_num : (36864 : ℝ) < (2 : ℝ) ^ 60).trans_le hd16_ge).trans_le (le_self_pow₀ hd16_1 (by decide : 3 ≠ 0))
      have hlt1 : 3 * X < X * (d16 ^ 3 / 12288) := by
        have := mul_lt_mul_of_pos_left (show (3 : ℝ) < d16 ^ 3 / 12288 by linarith only [hbig]) hX_pos
        linarith only [this]
      calc 3 * X < X * (d16 ^ 3 / 12288) := hlt1
        _ = X * ((d16 ^ 5 / 8) ^ 3 / d16 ^ 12) / 24 := by field_simp [hd16_pos.ne']; ring
        _ ≤ X * (X ^ 3 / d16 ^ 12) / 24 := by gcongr
        _ = (X / d16 ^ 3) ^ 4 / 24 := by ring
    exact lt_of_lt_of_le h3X ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu_ge 4) (by norm_num)).trans htay)
  have hneg : -2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 / ((S_card : ℝ) * (Δ : ℝ) ^ 2 + (N_0 : ℝ)) = -u := by
    dsimp [u]; ring
  rw [hneg, Real.exp_neg]
  calc (S_card : ℝ) * (Real.exp u)⁻¹ ≤ X / Real.exp u := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hS_le_X (inv_nonneg.mpr (Real.exp_pos _).le)
    _ < 1 / 3 := by rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith only [hexp_u]

private lemma stage3_hZ_mk_ab {d t N_0 D_0 Δ Q_max : ℕ}
    {L d16 keep r_0 c_step K N_min q : ℝ}
    (hL715 : (715 : ℝ) ≤ L)
    (hd16_pos : 0 < d16) (hd16_1 : 1 ≤ d16)
    (hd_ge1 : (1 : ℝ) ≤ (d : ℝ)) (ht1 : (1 : ℝ) ≤ (t : ℝ))
    (hN0_pos : (0 : ℝ) < (N_0 : ℝ))
    (hN0_ge_d16 : (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 ≤ (N_0 : ℝ))
    (hD0_div_N0_le : (D_0 : ℝ) / (N_0 : ℝ) ≤ L / 1430)
    (hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ))
    (hΔ_ub : (Δ : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ))
    (hQ_le : (Q_max : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d16 ^ 4)
    (hL7 : L ^ 7 ≤ d16) (h10e9_L18 : 10 ^ 9 * L ^ 18 ≤ d16 ^ 3)
    (hkeep_pos : 0 < keep) (hkeep_inv_ge1 : 1 ≤ keep⁻¹) (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4))
    (hK_def : K = L ^ 7 / (60 * keep ^ 2)) (hNmin_def : N_min = keep * (N_0 : ℝ)) :
    K * ((N_0 : ℝ) * ((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
      (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ)))) /
      (((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
        ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2) ≤ 1 / 3 := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have hq_nn : 0 ≤ q := by linarith only [hq_lb]
  have hden_ge : ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * (N_0 : ℝ) ^ 3 ≤
      ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) * ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2 := by
    have h1 : (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * (N_0 : ℝ) ≤ (1 / 20 : ℝ) * (c_step * r_0) * q * N_min := by
      calc _ = (99 / 100) * ((1 / 20 : ℝ) * (c_step * r_0) * N_min) := by rw [hc_def, hr0_def, hNmin_def]; field_simp [hL_pos.ne']; ring
        _ ≤ q * ((1 / 20 : ℝ) * (c_step * r_0) * N_min) := mul_le_mul_of_nonneg_right hq_lb (by rw [hc_def, hr0_def, hNmin_def]; positivity)
        _ = _ := by ring
    have h2 : (9801 / 2000000 : ℝ) * keep ^ 2 / L ^ 4 * (N_0 : ℝ) ≤ (1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min := by
      calc _ = (99 / 100) * ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * N_min) := by rw [hc_def, hNmin_def]; field_simp [hL_pos.ne']; ring
        _ ≤ q * ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * N_min) := mul_le_mul_of_nonneg_right hq_lb (by rw [hc_def, hNmin_def]; positivity)
        _ = _ := by ring
    calc ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * (N_0 : ℝ) ^ 3
        ≤ ((14157 / 4000 : ℝ) * (9801 / 2000000 : ℝ) ^ 2) * (keep ^ 6 / L ^ 13 * (N_0 : ℝ) ^ 3) := by
            have hcoef : (8 / 100000 : ℝ) ≤ (14157 / 4000 : ℝ) * (9801 / 2000000 : ℝ) ^ 2 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ keep ^ 6 / L ^ 13 * (N_0 : ℝ) ^ 3 by positivity)
            linarith only [hmul, show (8 / 100000 : ℝ) * (keep ^ 6 / L ^ 13 * (N_0 : ℝ) ^ 3) = ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * (N_0 : ℝ) ^ 3 by ring]
      _ = ((14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * (N_0 : ℝ)) *
            ((9801 / 2000000 : ℝ) * keep ^ 2 / L ^ 4 * (N_0 : ℝ)) ^ 2 := by ring
      _ ≤ _ := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (by positivity) (by rw [hc_def, hr0_def, hNmin_def]; positivity)
  have hK_div : K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) ≤ 209 * L ^ 20 * keep⁻¹ ^ 8 := by
    have : K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) = (625 / 3 : ℝ) * L ^ 20 * keep⁻¹ ^ 8 := by
      rw [hK_def]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    rw [this]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hk8 : keep⁻¹ ^ 8 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 8 ≤ 50)).trans hkeep_inv50
  have hL3 : L ^ 3 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 3 ≤ 7)).trans hL7
  have hM_le : 209 * L ^ 18 * keep⁻¹ ^ 8 / d16 ^ 4 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc 209 * L ^ 18 * keep⁻¹ ^ 8 * 1000 = (209000 * L ^ 18) * keep⁻¹ ^ 8 := by ring
      _ ≤ (10 ^ 9 * L ^ 18) * d16 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hk8 (by positivity) (by positivity)
      _ ≤ d16 ^ 3 * d16 := by gcongr
      _ = 1 * d16 ^ 4 := by ring
  have hN0_ge5 : d16 ^ 5 ≤ (N_0 : ℝ) :=
    (le_mul_of_one_le_left (by positivity) (by nlinarith only [hd_ge1, ht1] : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ))).trans hN0_ge_d16
  have hΔ_div_N0 : (Δ : ℝ) / (N_0 : ℝ) ≤ 2 / d16 ^ 5 := by
    rw [div_le_div_iff₀ hN0_pos (by positivity)]
    have h1 : (Δ : ℝ) * d16 ^ 5 ≤ ((1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)) * d16 ^ 5 := by gcongr
    have hnn : 0 ≤ (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 := by positivity
    linarith only [h1, hN0_ge_d16, hnn]
  have hcoef_c : 4 * (2 * c_step) / N_min = (2 / 5 : ℝ) / (L ^ 4 * (N_0 : ℝ)) := by
    rw [hc_def, hNmin_def]; field_simp [hkeep_pos.ne', hL_pos.ne', hN0_pos.ne']; ring
  have ht1' : 209 * L ^ 20 * keep⁻¹ ^ 8 * (D_0 : ℝ) / (N_0 : ℝ) ^ 2 ≤ 1 / 15 := by
    calc _ = (209 * L ^ 20 * keep⁻¹ ^ 8 / (N_0 : ℝ)) * ((D_0 : ℝ) / (N_0 : ℝ)) := by ring
      _ ≤ (209 * L ^ 20 * keep⁻¹ ^ 8 / d16 ^ 5) * (L / 1430) := by gcongr
      _ = (209 * L ^ 18 * L ^ 3 * keep⁻¹ ^ 8) / (1430 * d16 ^ 5) := by ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hL18 : (209 * 15 : ℝ) * L ^ 18 ≤ 10 ^ 9 * L ^ 18 := by gcongr; norm_num
            calc 209 * L ^ 18 * L ^ 3 * keep⁻¹ ^ 8 * 15 = (209 * 15 * L ^ 18) * L ^ 3 * keep⁻¹ ^ 8 := by ring
              _ ≤ (10 ^ 9 * L ^ 18) * d16 * d16 := by gcongr
              _ ≤ d16 ^ 3 * d16 * d16 := by gcongr
              _ = d16 ^ 5 := by ring
              _ ≤ 1 * (1430 * d16 ^ 5) := by linarith only [show (0 : ℝ) ≤ d16 ^ 5 by positivity]
  have ht2 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 * c_step) * (Δ : ℝ) * (D_0 : ℝ)) / (N_0 : ℝ) ^ 2 ≤ 1 / 15 := by
    have hk7 : keep⁻¹ ^ 7 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 7 ≤ 50)).trans hkeep_inv50
    have h2c : 2 * c_step = keep / (10 * L ^ 4) := by rw [hc_def]; ring
    rw [h2c]
    calc _ = (209 / 10 : ℝ) * (L ^ 16 * (keep⁻¹ ^ 8 * keep)) * ((D_0 : ℝ) / (N_0 : ℝ)) * ((Δ : ℝ) / (N_0 : ℝ)) := by
            field_simp [hL_pos.ne', hN0_pos.ne']
      _ ≤ (209 / 10 : ℝ) * (L ^ 16 * d16) * (L / 1430) * (2 / d16 ^ 5) := by
            rw [show keep⁻¹ ^ 8 * keep = keep⁻¹ ^ 7 by field_simp [hkeep_pos.ne']]; gcongr
      _ = (418 / 14300 : ℝ) * L ^ 17 / d16 ^ 4 := by field_simp [hd16_pos.ne']; ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hL17 : L ^ 17 ≤ L ^ 18 := pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 17 ≤ 18)
            have h1 := (mul_le_mul (by norm_num : (418 / 14300 : ℝ) * 15 ≤ 10 ^ 9) hL17 (by positivity) (by norm_num)).trans h10e9_L18
            have h2 : d16 ^ 3 ≤ d16 ^ 4 := pow_le_pow_right₀ hd16_1 (by decide : 3 ≤ 4)
            linarith only [h1, h2]
  have ht3 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2)) / (N_0 : ℝ) ^ 2 ≤ 1 / 15 := by
    rw [hcoef_c]
    calc _ = (209 * (4 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * ((D_0 : ℝ) / (N_0 : ℝ)) ^ 2 * ((Δ : ℝ) / (N_0 : ℝ)) := by
            field_simp [hL_pos.ne', hN0_pos.ne']; ring
      _ ≤ (209 * (4 / 5 : ℝ)) * L ^ 16 * d16 * (L / 1430) ^ 2 * (2 / d16 ^ 5) := by gcongr
      _ = (209 * (8 / 5 : ℝ) / 1430 ^ 2) * L ^ 18 / d16 ^ 4 := by field_simp [hd16_pos.ne']; ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 := (mul_le_mul_of_nonneg_right (by norm_num : (209 * (8 / 5 : ℝ) / 1430 ^ 2) * 15 ≤ 10 ^ 9)
              (show 0 ≤ L ^ 18 by positivity)).trans h10e9_L18
            have h2 : d16 ^ 3 ≤ d16 ^ 4 := pow_le_pow_right₀ hd16_1 (by decide : 3 ≤ 4)
            linarith only [h1, h2]
  have ht4 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (D_0 : ℝ) ^ 2) / (N_0 : ℝ) ^ 2 ≤ 1 / 15 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hΔ_ge1]))
        (by rw [hcoef_c]; positivity)) (by positivity)) (by positivity)).trans ht3
  have ht5 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (Q_max : ℝ)) / (N_0 : ℝ) ^ 2 ≤ 1 / 15 := by
    rw [hcoef_c]
    calc _ ≤ 209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 / 5 : ℝ) / (L ^ 4 * (N_0 : ℝ)) * ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d16 ^ 4)) / (N_0 : ℝ) ^ 2 := by gcongr
      _ = (209 * (2 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * ((D_0 : ℝ) / (N_0 : ℝ)) ^ 2 / d16 ^ 4 := by
            field_simp [hL_pos.ne', hN0_pos.ne', hd16_pos.ne']
      _ ≤ (209 * (2 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * (L / 1430) ^ 2 / d16 ^ 4 := by gcongr
      _ = ((2 / 5 : ℝ) / 1430 ^ 2) * (209 * L ^ 18 * keep⁻¹ ^ 8 / d16 ^ 4) := by ring
      _ ≤ ((2 / 5 : ℝ) / 1430 ^ 2) * (1 / 1000) := by gcongr
      _ ≤ 1 / 15 := by norm_num
  have hfac : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
      (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ))) / (N_0 : ℝ) ^ 2 ≤ 1 / 3 := by
    linarith only [ht1', ht2, ht3, ht4, ht5,
      show 209 * L ^ 20 * keep⁻¹ ^ 8 * ((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
        (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ))) / (N_0 : ℝ) ^ 2 =
        209 * L ^ 20 * keep⁻¹ ^ 8 * (D_0 : ℝ) / (N_0 : ℝ) ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 * c_step) * (Δ : ℝ) * (D_0 : ℝ)) / (N_0 : ℝ) ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2)) / (N_0 : ℝ) ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (D_0 : ℝ) ^ 2) / (N_0 : ℝ) ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (Q_max : ℝ)) / (N_0 : ℝ) ^ 2 by ring]
  calc _ ≤ K * ((N_0 : ℝ) * ((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
          (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ)))) /
        (((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * (N_0 : ℝ) ^ 3) :=
        div_le_div₀ (by rw [hK_def, hc_def, hNmin_def]; positivity) le_rfl (by positivity) hden_ge
    _ = (K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13)) *
          (((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
            (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ))) / (N_0 : ℝ) ^ 2) := by
        field_simp [hN0_pos.ne', hkeep_pos.ne', hL_pos.ne']
    _ ≤ (209 * L ^ 20 * keep⁻¹ ^ 8) *
          (((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
            (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ))) / (N_0 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_right hK_div (by rw [hc_def, hNmin_def]; positivity)
    _ = 209 * L ^ 20 * keep⁻¹ ^ 8 * ((D_0 : ℝ) + (2 * c_step) * (Δ : ℝ) * (D_0 : ℝ) +
          (4 * (2 * c_step) / N_min) * (2 * (Δ : ℝ) * (D_0 : ℝ) ^ 2 + (D_0 : ℝ) ^ 2 + (Q_max : ℝ))) / (N_0 : ℝ) ^ 2 := by ring
    _ ≤ 1 / 3 := hfac

private lemma stage3_solve_nibble_ab {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b_hi d e m t : ℕ}
    (S_init : Finset (Fin b_hi)) (P_init : Fin b_hi → Finset V)
    (N_0 D_0 Δ Q_max : ℕ)
    (rd0 : RoundData G S_init P_init N_0 D_0 Δ Q_max)
    (hd : d0Nat ≤ d) (ht : 1 ≤ t) (hbhi_pos_nat : 1 ≤ b_hi)
    (he_lb : (d : ℝ) ^ 2 / (32 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (e : ℝ))
    (hS_le_bhi : S_init.card ≤ b_hi)
    (hN0_pos : (0 : ℝ) < (N_0 : ℝ))
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (hD0_eq : D_0 = d * e * t + b_hi)
    (hΔ_eq : Δ = d ^ 2 * t + 1)
    (hQ_eq : Q_max = Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 4)) :
    ∃ f : Fin b_hi → V, (∀ w ∈ S_init, f w ∈ P_init w) ∧ (∀ w₁ ∈ S_init, ∀ w₂ ∈ S_init, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  by_cases h2DN : 2 * D_0 ≤ N_0
  · exact haxell_from_roundData_ab G S_init P_init N_0 D_0 Δ Q_max rd0 h2DN
  push Not at h2DN
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd
  have hL_pos : 0 < L := by linarith only [hL249]
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  have hd16_1 : 1 ≤ d16 := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by
    have hd0_pos : 0 < d0Nat := by unfold d0Nat; positivity
    exact_mod_cast (lt_of_lt_of_le hd0_pos hd)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := (one_le_pow₀ hd16_1).trans hd16_6
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have he_pos : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le (by positivity) he_lb
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_div
  have hbhi_pos : (0 : ℝ) < (b_hi : ℝ) := by exact_mod_cast hbhi_pos_nat
  have hN0_pos : (0 : ℝ) < (N_0 : ℝ) := by exact_mod_cast rd0.hN
  have hD0_pos : (0 : ℝ) < (D_0 : ℝ) := by exact_mod_cast rd0.hD
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith only [hL249] : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hkeep_inv50 : (Real.exp (-L / 400))⁻¹ ^ 50 ≤ d16 := keep_inv_pow50_le_d16 hd
  have hbhi_tiny : (b_hi : ℝ) ≤ (1 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
    have h1 : (b_hi : ℝ) ≤ 4 * L * (e : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hbhi_d_le
    have h2 : 4 * L / (d : ℝ) ≤ (1 / 1000 : ℝ) * (d : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have hL_le_d : L ≤ (d : ℝ) := hL_le_d16.trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
      have hd_big : (4000 : ℝ) ≤ (d : ℝ) :=
        ((by norm_num : (4000 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
      nlinarith only [hL_le_d, hd_big]
    calc (b_hi : ℝ) ≤ (4 * L / (d : ℝ)) * (e : ℝ) := by linarith only [h1, show 4 * L * (e : ℝ) / (d : ℝ) = (4 * L / (d : ℝ)) * (e : ℝ) by ring]
      _ ≤ ((1 / 1000 : ℝ) * (d : ℝ)) * (e : ℝ) := mul_le_mul_of_nonneg_right h2 he_pos.le
      _ ≤ (1 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := le_mul_of_one_le_right (by positivity) ht1
  have hD0_ub : (D_0 : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
    rw [hD0_eq]; push_cast; linarith only [hbhi_tiny]
  have hD0_lb : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (D_0 : ℝ) := by
    rw [hD0_eq]; push_cast; linarith only [hbhi_pos]
  have hr0_init : (1430 : ℝ) / L ≤ (N_0 : ℝ) / (D_0 : ℝ) := by
    rw [div_le_div_iff₀ hL_pos hD0_pos]
    calc (1430 : ℝ) * (D_0 : ℝ) ≤ 1430 * ((1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ)) := by gcongr
      _ ≤ (1920 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
          have : 0 ≤ (d : ℝ) * (e : ℝ) * (t : ℝ) := by positivity
          linarith only [this]
      _ = (96 / 100 : ℝ) * (2000 * (d : ℝ) * (e : ℝ)) * (t : ℝ) := by ring
      _ ≤ (96 / 100 : ℝ) * ((m : ℝ) * L) * (t : ℝ) := by
          have := (div_le_iff₀ hL_pos).mp hm_div; gcongr
      _ = ((96 / 100 : ℝ) * (m : ℝ) * (t : ℝ)) * L := by ring
      _ ≤ (N_0 : ℝ) * L := mul_le_mul_of_nonneg_right hN0_lb hL_pos.le
  have hN0_lt_2D0 : (N_0 : ℝ) < 2 * (D_0 : ℝ) := by exact_mod_cast h2DN
  have hL715 : (715 : ℝ) ≤ L := by
    have h1 := lt_of_le_of_lt hr0_init ((div_lt_iff₀ hD0_pos).mpr hN0_lt_2D0)
    have h2 := (div_lt_iff₀ hL_pos).mp h1
    linarith only [h2]
  have ⟨h10e9_L18, _⟩ := L_hi_bounds hd hL715
  set r_0 : ℝ := 1430 / L
  set keep : ℝ := Real.exp (-L / 400)
  set N_min : ℝ := keep * (N_0 : ℝ)
  set c_step : ℝ := keep / (20 * L ^ 4)
  set K : ℝ := L ^ 7 / (60 * keep ^ 2)
  set T : ℕ := Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) + 1
  set q : ℝ := RoundData.qTarget c_step
  have hkeep_pos : 0 < keep := Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hL_pos])
  have hkeep_inv_pos : 0 < keep⁻¹ := inv_pos.mpr hkeep_pos
  have hkeep_inv_ge1 : 1 ≤ keep⁻¹ := (one_le_inv₀ hkeep_pos).mpr hkeep_le1
  have hkeep_inv_le_d16 : keep⁻¹ ≤ d16 := (le_self_pow₀ hkeep_inv_ge1 (by decide : 50 ≠ 0)).trans hkeep_inv50
  have hc_pos : 0 < c_step := by dsimp [c_step]; positivity
  have hc_ub : c_step ≤ 1 / 200 := by
    dsimp [c_step]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL4 : (10 : ℝ) ≤ L ^ 4 :=
      ((by norm_num : (10 : ℝ) ≤ 715).trans hL715).trans (le_self_pow₀ (by linarith only [hL715]) (by decide : 4 ≠ 0))
    linarith only [hkeep_le1, hL4]
  have hK_pos : 1 ≤ K := by
    dsimp [K]; rw [le_div_iff₀ (by positivity)]
    have hL7_ge : (60 : ℝ) ≤ L ^ 7 :=
      ((by norm_num : (60 : ℝ) ≤ 715).trans hL715).trans (le_self_pow₀ (by linarith only [hL715]) (by decide : 7 ≠ 0))
    have hkeep2 : keep ^ 2 ≤ 1 := by nlinarith only [hkeep_pos, hkeep_le1]
    linarith only [hkeep2, hL7_ge]
  have hq_lb : (99 / 100 : ℝ) ≤ q := by
    dsimp [q, RoundData.qTarget]
    have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by linarith only [Real.add_one_le_exp (-1 / 100 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hc_ub]))
  have hN_min_pos : 0 < N_min := by dsimp [N_min]; positivity
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by rw [hΔ_eq]; push_cast; linarith only [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ) by positivity]
  have hΔ_ub : (Δ : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) := by
    rw [hΔ_eq]; push_cast
    have hd1000 : (1000 : ℝ) ≤ (d : ℝ) :=
      ((by norm_num : (1000 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
    nlinarith only [hd1000, ht1]
  have hN0_ge_d16 : (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 ≤ (N_0 : ℝ) := by
    have h1 : (1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (N_0 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num : (0 : ℝ) ≤ 96 / 100)) ht_pos.le
      have heq : (96 / 100 : ℝ) * (2000 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ) = (1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by ring
      linarith only [hm1, hN0_lb, heq]
    have he_d : (d : ℝ) * d16 ^ 5 * L / 1920 ≤ (e : ℝ) := by
      have hL3 : L ^ 3 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 3 ≤ 7)).trans hL7
      have h1' : d16 ^ 5 * L ^ 3 ≤ 60 * (d : ℝ) :=
        calc d16 ^ 5 * L ^ 3 ≤ d16 ^ 5 * d16 := mul_le_mul_of_nonneg_left hL3 (by positivity)
          _ = d16 ^ 6 := by ring
          _ ≤ (d : ℝ) := hd16_6
          _ ≤ 60 * (d : ℝ) := by linarith only [hd_pos]
      calc (d : ℝ) * d16 ^ 5 * L / 1920 = (d : ℝ) * (d16 ^ 5 * L ^ 3) / (1920 * L ^ 2) := by field_simp [hL_pos.ne']
        _ ≤ (d : ℝ) * (60 * (d : ℝ)) / (1920 * L ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hd_pos.le) (by positivity)
        _ = (d : ℝ) ^ 2 / (32 * L ^ 2) := by ring
        _ ≤ (e : ℝ) := he_lb
    calc (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 = (1920 / L) * (d : ℝ) * ((d : ℝ) * d16 ^ 5 * L / 1920) * (t : ℝ) := by field_simp [hL_pos.ne']
      _ ≤ (1920 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by gcongr
      _ ≤ (N_0 : ℝ) := h1
  have hD0_div_N0_le : (D_0 : ℝ) / (N_0 : ℝ) ≤ L / 1430 := by
    have h1 := (div_le_div_iff₀ hL_pos hD0_pos).mp hr0_init
    rw [div_le_div_iff₀ hN0_pos (by norm_num : (0 : ℝ) < 1430)]; linarith only [h1]
  have hΔ_div_Nmin : (Δ : ℝ) / N_min ≤ 2 * keep⁻¹ / d16 ^ 5 := by
    rw [div_le_div_iff₀ hN_min_pos (by positivity)]
    have h1 : (Δ : ℝ) * d16 ^ 5 ≤ 2 * ((d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5) :=
      calc (Δ : ℝ) * d16 ^ 5 ≤ ((1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)) * d16 ^ 5 :=
            mul_le_mul_of_nonneg_right hΔ_ub (by positivity)
        _ ≤ 2 * ((d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5) := by
            have : 0 ≤ (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 := by positivity
            linarith only [this]
    have h2 : 2 * (N_0 : ℝ) = 2 * keep⁻¹ * N_min := by dsimp [N_min]; field_simp [hkeep_pos.ne']
    linarith only [h1, hN0_ge_d16, h2]
  have hΔ_q : c_step * (Δ : ℝ) / (N_min / 2) ≤ 1 / 1000000 := by
    rw [show c_step * (Δ : ℝ) / (N_min / 2) = 2 * c_step * ((Δ : ℝ) / N_min) by ring]
    calc 2 * c_step * ((Δ : ℝ) / N_min) ≤ 2 * c_step * (2 * keep⁻¹ / d16 ^ 5) := by gcongr
      _ = 1 / (5 * L ^ 4 * d16 ^ 5) := by dsimp [c_step]; field_simp [hkeep_pos.ne', hL_pos.ne', hd16_pos.ne']; ring
      _ ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) (by
          have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL715])
          have hd5 : (200000 : ℝ) ≤ d16 ^ 5 :=
            ((by norm_num : (200000 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans (le_self_pow₀ hd16_1 (by decide : 5 ≠ 0))
          calc (1000000 : ℝ) = 5 * 1 * 200000 := by norm_num
            _ ≤ 5 * L ^ 4 * d16 ^ 5 := mul_le_mul (mul_le_mul_of_nonneg_left hL4 (by norm_num)) hd5 (by norm_num) (by positivity))
  have hΔD : 4 * (Δ : ℝ) ≤ N_min / 2 := by
    have h1 : 8 * ((Δ : ℝ) / N_min) ≤ 1 := by
      calc 8 * ((Δ : ℝ) / N_min) ≤ 8 * (2 * keep⁻¹ / d16 ^ 5) := by gcongr
        _ = 16 * keep⁻¹ / d16 ^ 5 := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by
            have h16 : (16 : ℝ) ≤ d16 ^ 4 :=
              ((by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans (le_self_pow₀ hd16_1 (by decide : 4 ≠ 0))
            calc 16 * keep⁻¹ ≤ d16 ^ 4 * d16 := mul_le_mul h16 hkeep_inv_le_d16 hkeep_inv_pos.le (by positivity)
              _ = d16 ^ 5 := by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 hN_min_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hN_min_pos.ne', one_mul] at h2; linarith only [h2]
  have h24Δ : 24 * (Δ : ℝ) ≤ c_step ^ 2 * N_min := by
    have h1 : 24 * ((Δ : ℝ) / N_min) ≤ c_step ^ 2 := by
      have h2 : 24 * (2 * keep⁻¹ / d16 ^ 5) ≤ c_step ^ 2 := by
        dsimp [c_step]
        rw [show 24 * (2 * keep⁻¹ / d16 ^ 5) = 48 * keep⁻¹ / d16 ^ 5 by ring,
            show (keep / (20 * L ^ 4)) ^ 2 = keep ^ 2 / (400 * L ^ 8) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have hL8 : L ^ 8 ≤ d16 ^ 2 :=
          (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 8 ≤ 14)).trans
            (by rw [show L ^ 14 = (L ^ 7) ^ 2 by ring]; exact pow_le_pow_left₀ (by positivity) hL7 2)
        have hk3 : keep⁻¹ ^ 3 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 3 ≤ 50)).trans hkeep_inv50
        have h48 : (48 * 400 : ℝ) ≤ d16 ^ 2 :=
          ((by norm_num : (48 * 400 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans (le_self_pow₀ hd16_1 (by decide : 2 ≠ 0))
        have hk3_d16 : 1 ≤ keep ^ 3 * d16 := by
          have h := mul_le_mul_of_nonneg_left hk3 (show 0 ≤ keep ^ 3 by positivity)
          have hk : keep ^ 3 * keep⁻¹ ^ 3 = 1 := by field_simp [hkeep_pos.ne']
          linarith only [h, hk]
        calc 48 * keep⁻¹ * (400 * L ^ 8) = (48 * 400) * keep⁻¹ * L ^ 8 := by ring
          _ ≤ d16 ^ 2 * keep⁻¹ * d16 ^ 2 := by gcongr
          _ = keep⁻¹ * d16 ^ 4 * 1 := by ring
          _ ≤ keep⁻¹ * d16 ^ 4 * (keep ^ 3 * d16) := by gcongr
          _ = keep ^ 2 * d16 ^ 5 := by field_simp [hkeep_pos.ne']
      exact (mul_le_mul_of_nonneg_left hΔ_div_Nmin (by norm_num)).trans h2
    have h2 := mul_le_mul_of_nonneg_right h1 hN_min_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hN_min_pos.ne'] at h2
  have hfloor : 1 ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
    have hL5 : L ^ 5 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 5 ≤ 7)).trans hL7
    have hk2 : keep⁻¹ ^ 2 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 2 ≤ 50)).trans hkeep_inv50
    have hN_ge : 2 * d16 ^ 2 ≤ (N_0 : ℝ) := by
      have hd2 : (2 : ℝ) ≤ (d : ℝ) := ((by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans
        ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
      calc 2 * d16 ^ 2 ≤ ((d : ℝ) ^ 2 * (t : ℝ)) * d16 ^ 5 :=
            mul_le_mul (hd2.trans ((le_self_pow₀ hd_ge1 (by decide : 2 ≠ 0)).trans (le_mul_of_one_le_right (by positivity) ht1)))
              (pow_le_pow_right₀ hd16_1 (by decide : 2 ≤ 5)) (by positivity) (by positivity)
        _ ≤ (N_0 : ℝ) := hN0_ge_d16
    have hprod : 1 ≤ (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) / L ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      have hkl : keep ^ 2 * (keep⁻¹ ^ 2 * L ^ 5) = L ^ 5 := by field_simp [hkeep_pos.ne']
      calc (1 : ℝ) * L ^ 5 = keep ^ 2 * (keep⁻¹ ^ 2 * L ^ 5) := by rw [one_mul, hkl]
        _ ≤ keep ^ 2 * (d16 * d16) := by gcongr
        _ = (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) := by ring
    calc (1 : ℝ) ≤ (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) / L ^ 5 := hprod
      _ ≤ (14157 / 20000 : ℝ) * (keep ^ 2 * (N_0 : ℝ)) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hN_ge (by positivity)) (by positivity) (by norm_num)
      _ = (99 / 100) * ((1 / 100 : ℝ) * (c_step * r_0) * N_min) := by dsimp [c_step, r_0, N_min]; ring
      _ ≤ q * ((1 / 100 : ℝ) * (c_step * r_0) * N_min) := by gcongr
      _ = _ := by ring
  have hS_le_R : (S_init.card : ℝ) ≤ (b_hi : ℝ) := by exact_mod_cast hS_le_bhi
  have hT2_mk : 1536 * K * c_step ^ 3 ≤ (8 / 100 : ℝ) * (c_step * r_0) * q := by
    have hl : 1536 * K * c_step ^ 3 = (4 / 1250 : ℝ) * keep / L ^ 5 := by
      dsimp [K, c_step]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    have hr : (8 / 100 : ℝ) * (c_step * r_0) * (99 / 100) = (14157 / 2500 : ℝ) * keep / L ^ 5 := by
      dsimp [c_step, r_0]; ring
    calc 1536 * K * c_step ^ 3 = (4 / 1250 : ℝ) * keep / L ^ 5 := hl
      _ ≤ (14157 / 2500 : ℝ) * keep / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by norm_num) hkeep_pos.le
      _ = (8 / 100 : ℝ) * (c_step * r_0) * (99 / 100) := hr.symm
      _ ≤ (8 / 100 : ℝ) * (c_step * r_0) * q := by gcongr
  have hbad_g : (2 / K) * (S_init.card : ℝ) * (Δ : ℝ) ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
    have hS_ub : (S_init.card : ℝ) * (Δ : ℝ) ≤ (4004 / 1000 : ℝ) * L * ((d : ℝ) * (e : ℝ) * (t : ℝ)) := by
      calc (S_init.card : ℝ) * (Δ : ℝ) ≤ (b_hi : ℝ) * ((1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)) := by gcongr
        _ = (1001 / 1000 : ℝ) * ((b_hi : ℝ) * (d : ℝ)) * ((d : ℝ) * (t : ℝ)) := by ring
        _ ≤ (1001 / 1000 : ℝ) * (4 * L * (e : ℝ)) * ((d : ℝ) * (t : ℝ)) := by gcongr
        _ = _ := by ring
    have hde_N0 : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (L / 1920) * (N_0 : ℝ) := by
      rw [show (L / 1920) * (N_0 : ℝ) = (N_0 : ℝ) * L / 1920 by ring, le_div_iff₀ (by norm_num)]
      have hm1 := (div_le_iff₀ hL_pos).mp hm_div
      calc (d : ℝ) * (e : ℝ) * (t : ℝ) * 1920 = (96 / 100 : ℝ) * (2000 * (d : ℝ) * (e : ℝ)) * (t : ℝ) := by ring
        _ ≤ (96 / 100 : ℝ) * ((m : ℝ) * L) * (t : ℝ) := by gcongr
        _ = ((96 / 100 : ℝ) * (m : ℝ) * (t : ℝ)) * L := by ring
        _ ≤ (N_0 : ℝ) * L := by gcongr
    have h2K : 2 / K = 120 * keep ^ 2 / L ^ 7 := by dsimp [K]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    calc (2 / K) * (S_init.card : ℝ) * (Δ : ℝ) = (2 / K) * ((S_init.card : ℝ) * (Δ : ℝ)) := by ring
      _ ≤ (120 * keep ^ 2 / L ^ 7) * ((4004 / 1000 : ℝ) * L * ((L / 1920) * (N_0 : ℝ))) := by
          rw [h2K]; exact mul_le_mul_of_nonneg_left (hS_ub.trans (mul_le_mul_of_nonneg_left hde_N0 (by positivity))) (by positivity)
      _ = (4004 / 16000 : ℝ) * (keep ^ 2 * (N_0 : ℝ)) / L ^ 5 := by field_simp [hL_pos.ne']; ring
      _ ≤ (14157 / 20000 : ℝ) * (keep ^ 2 * (N_0 : ℝ)) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (99 / 100) * ((1 / 100 : ℝ) * (c_step * r_0) * N_min) := by dsimp [c_step, r_0, N_min]; ring
      _ ≤ q * ((1 / 100 : ℝ) * (c_step * r_0) * N_min) := by gcongr
      _ = _ := by ring
  have hN_mc := stage3_hN_mc_ab hL715 hd16_pos hd16_1 hd16_ge hd16_6 hd_pos hd_ge1
    ht_pos ht1 he_pos he_lb hm_div hbhi_d_le hS_le_R hN0_pos hN0_lb hN0_lt_2D0 hD0_ub hΔ_ub
    hL7 hL_le_d16 hkeep_pos hkeep_inv_ge1 hkeep_inv50 hq_lb rfl rfl rfl
  have hQ_le : (Q_max : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d16 ^ 4 := by rw [hQ_eq]; exact Nat.floor_le (by positivity)
  have hZ_mk := stage3_hZ_mk_ab hL715 hd16_pos hd16_1 hd_ge1 ht1 hN0_pos hN0_ge_d16
    hD0_div_N0_le hΔ_ge1 hΔ_ub hQ_le hL7 h10e9_L18 hkeep_pos hkeep_inv_ge1 hkeep_inv50 hq_lb rfl rfl rfl rfl
  have hRatio_end : (D_0 : ℝ) / (N_0 : ℝ) - (42 / 100 : ℝ) * c_step * (T : ℝ) ≤ 1 / 2 := by
    have hT_ge : ((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step) ≤ (T : ℝ) := by
      dsimp [T]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hmul := mul_le_mul_of_nonneg_left hT_ge (show 0 ≤ (42 / 100 : ℝ) * c_step by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (42 / 100 : ℝ) * c_step ≠ 0)] at hmul
    linarith only [hmul]
  have hN_min_le : N_min ≤ ((1 - (42 / 100 : ℝ) * c_step) * q) ^ T * (N_0 : ℝ) := by
    have hstep : Real.exp (-(144 / 100 : ℝ) * c_step) ≤ (1 - (42 / 100 : ℝ) * c_step) * q := by
      have ha : Real.exp (-(43 / 100 : ℝ) * c_step) ≤ 1 - (42 / 100 : ℝ) * c_step := by
        have hsq : ((42 / 100 : ℝ) * c_step) ^ 2 ≤ (1 / 100 : ℝ) * c_step := by
          nlinarith only [hc_pos, hc_ub]
        exact (Real.exp_le_exp.mpr (by linarith only [hsq])).trans
          (exp_neg_sub_sq_le_one_sub (by linarith only [hc_pos]) (by linarith only [hc_ub]))
      have hb : Real.exp (-(101 / 100 : ℝ) * c_step) ≤ q :=
        Real.exp_le_exp.mpr (by linarith only [hc_pos])
      calc Real.exp (-(144 / 100 : ℝ) * c_step)
          = Real.exp (-(43 / 100 : ℝ) * c_step) * Real.exp (-(101 / 100 : ℝ) * c_step) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := mul_le_mul ha hb (Real.exp_pos _).le (by linarith only [hc_ub])
    have hT_ub : (T : ℝ) ≤ L / (598 * c_step) := by
      have hfl := Nat.floor_le (div_nonneg (show 0 ≤ (D_0 : ℝ) / (N_0 : ℝ) - 1 / 2 by
        have : (1 / 2 : ℝ) < (D_0 : ℝ) / (N_0 : ℝ) := (div_lt_div_iff₀ (by norm_num) hN0_pos).mpr (by linarith only [hN0_lt_2D0])
        linarith only [this]) (show 0 ≤ (42 / 100 : ℝ) * c_step by positivity))
      have h1_tiny : (1 : ℝ) ≤ L / (143000 * c_step) := by rw [le_div_iff₀ (by positivity)]; linarith only [hc_ub, hL715]
      have hdiv := div_le_div_of_nonneg_right (show (D_0 : ℝ) / (N_0 : ℝ) - 1 / 2 ≤ L / 1430 by linarith only [hD0_div_N0_le])
        (show 0 ≤ (42 / 100 : ℝ) * c_step by positivity)
      have hTc : (T : ℝ) = (Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) : ℝ) + 1 := by
        dsimp [T]; push_cast; rfl
      have hfrac : (1 / 600.6 : ℝ) + 1 / 143000 ≤ 1 / 598 := by norm_num
      have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ L / c_step by positivity)
      linarith only [hTc, hfl, hdiv, h1_tiny, hmul,
        show (L / 1430) / ((42 / 100 : ℝ) * c_step) = (1 / 600.6 : ℝ) * (L / c_step) by ring,
        show L / (143000 * c_step) = (1 / 143000 : ℝ) * (L / c_step) by ring,
        show L / (598 * c_step) = (1 / 598 : ℝ) * (L / c_step) by ring]
    have hexp_le : -L / 400 ≤ (-(144 / 100 : ℝ) * c_step) * (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hT_ub (show 0 ≤ (144 / 100 : ℝ) * c_step by positivity)
      have hsimp : (144 / 100 : ℝ) * c_step * (L / (598 * c_step)) = (144 / 59800 : ℝ) * L := by field_simp [hc_pos.ne']; ring
      linarith only [hmul, hsimp, hL_pos]
    calc N_min = Real.exp (-L / 400) * (N_0 : ℝ) := rfl
      _ ≤ Real.exp ((-(144 / 100 : ℝ) * c_step) * (T : ℝ)) * (N_0 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hN0_pos.le
      _ = (Real.exp (-(144 / 100 : ℝ) * c_step)) ^ T * (N_0 : ℝ) := by rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hstep T) hN0_pos.le
  exact locally_sparse_it_nibble G T S_init P_init N_0 D_0 Δ Q_max rd0
    hc_pos hc_ub hK_pos (by dsimp [r_0]; positivity) hr0_init hN_min_pos hN_min_le
    hΔ_q hΔD h24Δ hN_mc hZ_mk hT2_mk hbad_g hfloor hRatio_end

/-! ### 5. Assembly & Master Theorem (`hasRainbow_almostBipartite_core_degeneracy`) -/

private lemma assemble_ab_rainbow {n m t k a b_hi : ℕ}
    (c : BalancedColoring n m t) (H H_bip : SimpleGraph (Fin k))
    (A B B_hi B_lo : Finset (Fin k))
    (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k)
    (φ : Fin a → Fin n) (Bbad B_good : Finset (Fin b_hi))
    (f_bad f_lo : Fin k → Fin n) (f_good : Fin b_hi → Fin b_hi × Fin n)
    (usedC_A : Finset (Fin m))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hbip_eq : ∀ u v : Fin k, H_bip.Adj u v ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B) (hB_hi_sub : B_hi ⊆ B) (hB_lo_sub : B_lo ⊆ B)
    (heA_mem : ∀ j : Fin a, eA j ∈ A) (heA_inj : Function.Injective eA) (heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x)
    (heB_mem : ∀ w : Fin b_hi, eB w ∈ B_hi) (heB_inj : Function.Injective eB) (heB_surj : ∀ x ∈ B_hi, ∃ w : Fin b_hi, eB w = x)
    (hφ_inj : Function.Injective φ)
    (hφ_rain : ∀ i₁ j₁ i₂ j₂ : Fin a, i₁.val < j₁.val → i₂.val < j₂.val →
      H.Adj (eA i₁) (eA j₁) → H.Adj (eA i₂) (eA j₂) →
      c.color (φ i₁) (φ j₁) = c.color (φ i₂) (φ j₂) → i₁ = i₂ ∧ j₁ = j₂)
    (husedCA_def : ∀ i j : Fin a, i.val < j.val → H.Adj (eA i) (eA j) → c.color (φ i) (φ j) ∈ usedC_A)
    (hBg_eq : B_good = Finset.univ \ Bbad)
    (hf_bad_av : ∀ w ∈ Bbad.image eB, f_bad w ∉ (∅ : Finset (Fin n)) ∪ Finset.univ.image φ)
    (hf_bad_inj : Set.InjOn f_bad (Bbad.image eB : Set (Fin k)))
    (hf_bad_uc : ∀ w ∈ Bbad.image eB, ∀ j : Fin a, H_bip.Adj w (eA j) → c.color (f_bad w) (φ j) ∉ usedC_A)
    (hf_bad_rain : ∀ w₁ ∈ Bbad.image eB, ∀ w₂ ∈ Bbad.image eB, ∀ j₁ j₂ : Fin a,
      H_bip.Adj w₁ (eA j₁) → H_bip.Adj w₂ (eA j₂) →
      c.color (f_bad w₁) (φ j₁) = c.color (f_bad w₂) (φ j₂) → w₁ = w₂ ∧ j₁ = j₂)
    (hf_good_fst : ∀ w ∈ B_good, (f_good w).1 = w)
    (hf_good_ind : ∀ w₁ ∈ B_good, ∀ w₂ ∈ B_good, w₁ ≠ w₂ →
      ¬ (conflictGraph c H_bip eA eB φ).Adj (f_good w₁) (f_good w₂))
    (hgood_not_im : ∀ w ∈ B_good, (f_good w).2 ∉ Finset.univ.image φ)
    (hgood_not_nr : ∀ w ∈ B_good, (f_good w).2 ∉ nonrainSet c H_bip eA (eB w) φ)
    (hgood_not_bad : ∀ w ∈ B_good, (f_good w).2 ∉ (Bbad.image eB).image f_bad)
    (hgood_not_cA : ∀ w ∈ B_good, ∀ j : Fin a, H_bip.Adj (eA j) (eB w) → c.color (f_good w).2 (φ j) ∉ usedC_A)
    (hgood_not_cbad : ∀ w ∈ B_good, ∀ j : Fin a, H_bip.Adj (eA j) (eB w) →
      ∀ u ∈ Bbad.image eB, ∀ i : Fin a, H_bip.Adj (eA i) u → c.color (f_good w).2 (φ j) ≠ c.color (f_bad u) (φ i))
    (hf_lo_av : ∀ w ∈ B_lo,
      f_lo w ∉ (((Bbad.image eB).image f_bad) ∪ (B_good.image fun u => (f_good u).2)) ∪ Finset.univ.image φ)
    (hf_lo_inj : Set.InjOn f_lo (B_lo : Set (Fin k)))
    (hf_lo_cA : ∀ w ∈ B_lo, ∀ j : Fin a, H_bip.Adj w (eA j) → c.color (f_lo w) (φ j) ∉ usedC_A)
    (hf_lo_cbad : ∀ w ∈ B_lo, ∀ j : Fin a, H_bip.Adj w (eA j) →
      ∀ u ∈ Bbad.image eB, ∀ i : Fin a, H_bip.Adj (eA i) u → c.color (f_lo w) (φ j) ≠ c.color (f_bad u) (φ i))
    (hf_lo_cgood : ∀ w ∈ B_lo, ∀ j : Fin a, H_bip.Adj w (eA j) →
      ∀ u ∈ B_good, ∀ i : Fin a, H_bip.Adj (eA i) (eB u) → c.color (f_lo w) (φ j) ≠ c.color (f_good u).2 (φ i))
    (hf_lo_rain : ∀ w₁ ∈ B_lo, ∀ w₂ ∈ B_lo, ∀ j₁ j₂ : Fin a,
      H_bip.Adj w₁ (eA j₁) → H_bip.Adj w₂ (eA j₂) →
      c.color (f_lo w₁) (φ j₁) = c.color (f_lo w₂) (φ j₂) → w₁ = w₂ ∧ j₁ = j₂) :
    HasRainbow c H := by
  let B_bad_k : Finset (Fin k) := Bbad.image eB
  let B_good_k : Finset (Fin k) := B_good.image eB
  let F : Fin k → Fin n := fun x =>
    if hxA : x ∈ A then φ (heA_surj x hxA).choose
    else if hxB : x ∈ B_hi then
      let w := (heB_surj x hxB).choose
      if w ∈ Bbad then f_bad x else (f_good w).2
    else f_lo x
  have hF_A : ∀ j : Fin a, F (eA j) = φ j := fun j => by
    dsimp [F]; rw [dif_pos (heA_mem j)]
    exact congrArg φ (heA_inj (heA_surj (eA j) (heA_mem j)).choose_spec)
  have hF_bad : ∀ w ∈ B_bad_k, F w = f_bad w := fun x hx => by
    rcases Finset.mem_image.mp hx with ⟨w0, hw0, rfl⟩
    have hnA : eB w0 ∉ A := Finset.disjoint_right.mp hdisj (hB_hi_sub (heB_mem w0))
    dsimp [F]; rw [dif_neg hnA, dif_pos (heB_mem w0)]
    rw [heB_inj (heB_surj (eB w0) (heB_mem w0)).choose_spec, if_pos hw0]
  have hF_good : ∀ w ∈ B_good, F (eB w) = (f_good w).2 := fun w hw => by
    have hnA : eB w ∉ A := Finset.disjoint_right.mp hdisj (hB_hi_sub (heB_mem w))
    dsimp [F]; rw [dif_neg hnA, dif_pos (heB_mem w)]
    rw [heB_inj (heB_surj (eB w) (heB_mem w)).choose_spec, if_neg (by rw [hBg_eq] at hw; exact (mem_sdiff.mp hw).2)]
  have hF_lo : ∀ x ∈ B_lo, F x = f_lo x := fun x hx => by
    dsimp [F]; rw [dif_neg (Finset.disjoint_right.mp hdisj (hB_lo_sub hx)), dif_neg (Finset.disjoint_right.mp hB_disj hx)]
  have hcls : ∀ x : Fin k, x ∈ A ∨ x ∈ B_bad_k ∨ x ∈ B_good_k ∨ x ∈ B_lo := fun x => by
    rcases mem_union.mp (hun.symm ▸ mem_univ x) with hxA | hxB
    · exact Or.inl hxA
    · rcases mem_union.mp (hB_un.symm ▸ hxB) with hxBh | hxBl
      · rcases heB_surj x hxBh with ⟨w, rfl⟩
        by_cases hw : w ∈ Bbad
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem eB hw))
        · exact Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem eB (hBg_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hw⟩))))
      · exact Or.inr (Or.inr (Or.inr hxBl))
  have hF_inj : Function.Injective F := by
    have hbad_im : ∀ x ∈ B_bad_k, F x ∉ Finset.univ.image φ := fun x hx => by
      rw [hF_bad x hx]; exact fun h => hf_bad_av x hx (mem_union_right _ h)
    have hgood_im : ∀ x ∈ B_good_k, F x ∉ Finset.univ.image φ := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨w, hw, rfl⟩; rw [hF_good w hw]; exact hgood_not_im w hw
    have hlo_im : ∀ x ∈ B_lo, F x ∉ Finset.univ.image φ := fun x hx => by
      rw [hF_lo x hx]; exact fun h => hf_lo_av x hx (mem_union_right _ h)
    intro x y hxy
    rcases hcls x with hxA | hxBb | hxBg | hxBl <;> rcases hcls y with hyA | hyBb | hyBg | hyBl
    · rcases heA_surj x hxA with ⟨i, rfl⟩; rcases heA_surj y hyA with ⟨j, rfl⟩
      rw [hF_A i, hF_A j] at hxy; exact congrArg eA (hφ_inj hxy)
    · exfalso; rcases heA_surj x hxA with ⟨i, rfl⟩; rw [hF_A i] at hxy
      exact hbad_im y hyBb (hxy ▸ Finset.mem_image_of_mem φ (mem_univ i))
    · exfalso; rcases heA_surj x hxA with ⟨i, rfl⟩; rw [hF_A i] at hxy
      exact hgood_im y hyBg (hxy ▸ Finset.mem_image_of_mem φ (mem_univ i))
    · exfalso; rcases heA_surj x hxA with ⟨i, rfl⟩; rw [hF_A i] at hxy
      exact hlo_im y hyBl (hxy ▸ Finset.mem_image_of_mem φ (mem_univ i))
    · exfalso; rcases heA_surj y hyA with ⟨j, rfl⟩; rw [hF_A j] at hxy
      exact hbad_im x hxBb (hxy.symm ▸ Finset.mem_image_of_mem φ (mem_univ j))
    · rw [hF_bad x hxBb, hF_bad y hyBb] at hxy; exact hf_bad_inj hxBb hyBb hxy
    · exfalso; rcases Finset.mem_image.mp hyBg with ⟨w, hw, rfl⟩
      rw [hF_bad x hxBb, hF_good w hw] at hxy; exact hgood_not_bad w hw (hxy ▸ Finset.mem_image_of_mem f_bad hxBb)
    · exfalso; rw [hF_bad x hxBb, hF_lo y hyBl] at hxy
      exact hf_lo_av y hyBl (mem_union_left _ (mem_union_left _ (hxy ▸ Finset.mem_image_of_mem f_bad hxBb)))
    · exfalso; rcases heA_surj y hyA with ⟨j, rfl⟩; rw [hF_A j] at hxy
      exact hgood_im x hxBg (hxy.symm ▸ Finset.mem_image_of_mem φ (mem_univ j))
    · exfalso; rcases Finset.mem_image.mp hxBg with ⟨w, hw, rfl⟩
      rw [hF_good w hw, hF_bad y hyBb] at hxy; exact hgood_not_bad w hw (hxy.symm ▸ Finset.mem_image_of_mem f_bad hyBb)
    · rcases Finset.mem_image.mp hxBg with ⟨w1, hw1, rfl⟩
      rcases Finset.mem_image.mp hyBg with ⟨w2, hw2, rfl⟩
      rw [hF_good w1 hw1, hF_good w2 hw2] at hxy
      by_contra hne
      have hwn : w1 ≠ w2 := fun h => hne (by rw [h])
      exact hf_good_ind w1 hw1 w2 hw2 hwn ⟨by rw [hf_good_fst w1 hw1, hf_good_fst w2 hw2]; exact hwn, Or.inl hxy⟩
    · exfalso; rcases Finset.mem_image.mp hxBg with ⟨w, hw, rfl⟩
      rw [hF_good w hw, hF_lo y hyBl] at hxy
      exact hf_lo_av y hyBl (mem_union_left _ (mem_union_right _ (hxy ▸ Finset.mem_image_of_mem _ hw)))
    · exfalso; rcases heA_surj y hyA with ⟨j, rfl⟩; rw [hF_A j] at hxy
      exact hlo_im x hxBl (hxy.symm ▸ Finset.mem_image_of_mem φ (mem_univ j))
    · exfalso; rw [hF_lo x hxBl, hF_bad y hyBb] at hxy
      exact hf_lo_av x hxBl (mem_union_left _ (mem_union_left _ (hxy.symm ▸ Finset.mem_image_of_mem f_bad hyBb)))
    · exfalso; rcases Finset.mem_image.mp hyBg with ⟨w, hw, rfl⟩
      rw [hF_lo x hxBl, hF_good w hw] at hxy
      exact hf_lo_av x hxBl (mem_union_left _ (mem_union_right _ (hxy.symm ▸ Finset.mem_image_of_mem _ hw)))
    · rw [hF_lo x hxBl, hF_lo y hyBl] at hxy; exact hf_lo_inj hxBl hyBl hxy
  have hcol_AA : ∀ a1 a2, a1 ∈ A → a2 ∈ A → H.Adj a1 a2 → c.color (F a1) (F a2) ∈ usedC_A := by
    intro a1 a2 ha1 ha2 hadj
    rcases heA_surj a1 ha1 with ⟨i, rfl⟩; rcases heA_surj a2 ha2 with ⟨j, rfl⟩
    rw [hF_A i, hF_A j]
    rcases lt_or_gt_of_ne (show i.1 ≠ j.1 from fun h => H.loopless.irrefl _ (by rwa [Fin.ext h] at hadj)) with hlt | hgt
    · exact husedCA_def i j hlt hadj
    · rw [c.symm]; exact husedCA_def j i hgt hadj.symm
  have hcol_BA_not_A : ∀ b1 ∈ B, ∀ a1 ∈ A, H.Adj b1 a1 → c.color (F b1) (F a1) ∉ usedC_A := by
    intro b1 hb1 a1 ha1 hadj
    rcases heA_surj a1 ha1 with ⟨j, rfl⟩; rw [hF_A j]
    have hbip_j : H_bip.Adj b1 (eA j) := (hbip_eq _ _).mpr ⟨hadj, Or.inr ⟨hb1, ha1⟩⟩
    rcases hcls b1 with hA | h1b | h1g | h1l
    · exact absurd hb1 (Finset.disjoint_left.mp hdisj hA)
    · rw [hF_bad b1 h1b]; exact hf_bad_uc b1 h1b j hbip_j
    · rcases Finset.mem_image.mp h1g with ⟨w, hw, rfl⟩
      rw [hF_good w hw]; exact hgood_not_cA w hw j hbip_j.symm
    · rw [hF_lo b1 h1l]; exact hf_lo_cA b1 h1l j hbip_j
  have hrain_AA : ∀ u1 v1 u2 v2, u1 ∈ A → v1 ∈ A → u2 ∈ A → v2 ∈ A →
      H.Adj u1 v1 → H.Adj u2 v2 → c.color (F u1) (F v1) = c.color (F u2) (F v2) →
      s(u1, v1) = s(u2, v2) := by
    intro u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 hc
    rcases heA_surj u1 hu1 with ⟨i1, rfl⟩; rcases heA_surj v1 hv1 with ⟨j1, rfl⟩
    rcases heA_surj u2 hu2 with ⟨i2, rfl⟩; rcases heA_surj v2 hv2 with ⟨j2, rfl⟩
    rw [hF_A, hF_A, hF_A, hF_A] at hc
    rcases lt_or_gt_of_ne (show i1.1 ≠ j1.1 from fun h => H.loopless.irrefl _ (by rwa [Fin.ext h] at h1)) with lt1 | gt1 <;>
    rcases lt_or_gt_of_ne (show i2.1 ≠ j2.1 from fun h => H.loopless.irrefl _ (by rwa [Fin.ext h] at h2)) with lt2 | gt2
    · rcases hφ_rain i1 j1 i2 j2 lt1 lt2 h1 h2 hc with ⟨rfl, rfl⟩; rfl
    · rw [c.symm (φ i2) (φ j2)] at hc
      rcases hφ_rain i1 j1 j2 i2 lt1 gt2 h1 h2.symm hc with ⟨rfl, rfl⟩; exact Sym2.eq_swap
    · rw [c.symm (φ i1) (φ j1)] at hc
      rcases hφ_rain j1 i1 i2 j2 gt1 lt2 h1.symm h2 hc with ⟨rfl, rfl⟩; exact Sym2.eq_swap
    · rw [c.symm (φ i1) (φ j1), c.symm (φ i2) (φ j2)] at hc
      rcases hφ_rain j1 i1 j2 i2 gt1 gt2 h1.symm h2.symm hc with ⟨rfl, rfl⟩; rfl
  have hrain_BA : ∀ b1 ∈ B, ∀ b2 ∈ B, ∀ a1 ∈ A, ∀ a2 ∈ A,
      H.Adj b1 a1 → H.Adj b2 a2 → c.color (F b1) (F a1) = c.color (F b2) (F a2) →
      b1 = b2 ∧ a1 = a2 := by
    intro b1 hb1 b2 hb2 a1 ha1 a2 ha2 h1 h2 hc
    rcases heA_surj a1 ha1 with ⟨j1, rfl⟩; rcases heA_surj a2 ha2 with ⟨j2, rfl⟩
    rw [hF_A j1, hF_A j2] at hc
    have hb1' : H_bip.Adj b1 (eA j1) := (hbip_eq _ _).mpr ⟨h1, Or.inr ⟨hb1, ha1⟩⟩
    have hb2' : H_bip.Adj b2 (eA j2) := (hbip_eq _ _).mpr ⟨h2, Or.inr ⟨hb2, ha2⟩⟩
    have hclsB : ∀ x ∈ B, x ∈ B_bad_k ∨ x ∈ B_good_k ∨ x ∈ B_lo := fun x hx => by
      rcases mem_union.mp (hB_un.symm ▸ hx) with hxBh | hxBl
      · rcases heB_surj x hxBh with ⟨w, rfl⟩
        by_cases hw : w ∈ Bbad
        · exact Or.inl (Finset.mem_image_of_mem eB hw)
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem eB (hBg_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hw⟩)))
      · exact Or.inr (Or.inr hxBl)
    rcases hclsB b1 hb1 with h1b | h1g | h1l <;> rcases hclsB b2 hb2 with h2b | h2g | h2l
    · rw [hF_bad b1 h1b, hF_bad b2 h2b] at hc
      rcases hf_bad_rain b1 h1b b2 h2b j1 j2 hb1' hb2' hc with ⟨h1', h2'⟩
      exact ⟨h1', congrArg eA h2'⟩
    · exfalso; rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_bad b1 h1b, hF_good w2 hw2] at hc
      exact hgood_not_cbad w2 hw2 j2 hb2'.symm b1 h1b j1 hb1'.symm hc.symm
    · exfalso; rw [hF_bad b1 h1b, hF_lo b2 h2l] at hc
      exact hf_lo_cbad b2 h2l j2 hb2' b1 h1b j1 hb1'.symm hc.symm
    · exfalso; rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rw [hF_good w1 hw1, hF_bad b2 h2b] at hc
      exact hgood_not_cbad w1 hw1 j1 hb1'.symm b2 h2b j2 hb2'.symm hc
    · rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_good w1 hw1, hF_good w2 hw2] at hc
      by_cases hweq : w1 = w2
      · subst hweq; refine ⟨rfl, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne (show j1.val ≠ j2.val from fun h => hne (by rw [Fin.ext h])) with hlt | hgt
        · exact hgood_not_nr w1 hw1 (mem_filter.mpr ⟨mem_univ _, j1, j2, hlt, hb1'.symm, hb2'.symm, hc⟩)
        · exact hgood_not_nr w1 hw1 (mem_filter.mpr ⟨mem_univ _, j2, j1, hgt, hb2'.symm, hb1'.symm, hc.symm⟩)
      · exfalso
        exact hf_good_ind w1 hw1 w2 hw2 hweq
          ⟨by rw [hf_good_fst w1 hw1, hf_good_fst w2 hw2]; exact hweq,
           Or.inr ⟨j1, j2, by rw [hf_good_fst w1 hw1]; exact hb1'.symm,
             by rw [hf_good_fst w2 hw2]; exact hb2'.symm, hc⟩⟩
    · exfalso; rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rw [hF_good w1 hw1, hF_lo b2 h2l] at hc
      exact hf_lo_cgood b2 h2l j2 hb2' w1 hw1 j1 hb1'.symm hc.symm
    · exfalso; rw [hF_lo b1 h1l, hF_bad b2 h2b] at hc
      exact hf_lo_cbad b1 h1l j1 hb1' b2 h2b j2 hb2'.symm hc
    · exfalso; rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_lo b1 h1l, hF_good w2 hw2] at hc
      exact hf_lo_cgood b1 h1l j1 hb1' w2 hw2 j2 hb2'.symm hc
    · rw [hF_lo b1 h1l, hF_lo b2 h2l] at hc
      rcases hf_lo_rain b1 h1l b2 h2l j1 j2 hb1' hb2' hc with ⟨h1', h2'⟩
      exact ⟨h1', congrArg eA h2'⟩
  refine ⟨⟨F, hF_inj⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  change c.color (F u1) (F v1) = c.color (F u2) (F v2) at hc
  have he_cls : ∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ A) ∨ (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A) := fun u v ha => by
    rcases mem_union.mp (hun.symm ▸ mem_univ u) with huA | huB <;>
    rcases mem_union.mp (hun.symm ▸ mem_univ v) with hvA | hvB
    · exact Or.inl ⟨huA, hvA⟩
    · exact Or.inr (Or.inl ⟨huA, hvB⟩)
    · exact Or.inr (Or.inr ⟨huB, hvA⟩)
    · exact absurd ha (hB_ind u huB v hvB)
  rcases he_cls u1 v1 h1 with ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ | ⟨hu1, hv1⟩ <;>
  rcases he_cls u2 v2 h2 with ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩ | ⟨hu2, hv2⟩
  · exact hrain_AA u1 v1 u2 v2 hu1 hv1 hu2 hv2 h1 h2 hc
  · exfalso; rw [c.symm (F u2) (F v2)] at hc
    exact hcol_BA_not_A v2 hv2 u2 hu2 h2.symm (hc ▸ hcol_AA u1 v1 hu1 hv1 h1)
  · exfalso; exact hcol_BA_not_A u2 hu2 v2 hv2 h2 (hc ▸ hcol_AA u1 v1 hu1 hv1 h1)
  · exfalso; rw [c.symm (F u1) (F v1)] at hc
    exact hcol_BA_not_A v1 hv1 u1 hu1 h1.symm (hc.symm ▸ hcol_AA u2 v2 hu2 hv2 h2)
  · rw [c.symm (F u1) (F v1), c.symm (F u2) (F v2)] at hc
    rcases hrain_BA v1 hv1 v2 hv2 u1 hu1 u2 hu2 h1.symm h2.symm hc with ⟨rfl, rfl⟩; rfl
  · rw [c.symm (F u1) (F v1)] at hc
    rcases hrain_BA v1 hv1 u2 hu2 u1 hu1 v2 hv2 h1.symm h2 hc with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · exfalso; exact hcol_BA_not_A u1 hu1 v1 hv1 h1 (hc.symm ▸ hcol_AA u2 v2 hu2 hv2 h2)
  · rw [c.symm (F u2) (F v2)] at hc
    rcases hrain_BA u1 hu1 v2 hv2 v1 hv1 u2 hu2 h1 h2.symm hc with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · rcases hrain_BA u1 hu1 u2 hu2 v1 hv1 v2 hv2 h1 h2 hc with ⟨rfl, rfl⟩; rfl

private lemma stage1b_E_bad_ab {n m t k d a a_core a_hi b_hi e e_A N_0 D_0 Q_max : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H H_bip : SimpleGraph (Fin k)) [DecidableRel H.Adj] [DecidableRel H_bip.Adj]
    (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k)
    (he_split : e = e_A + H_bip.edgeFinset.card) (he_pos : 1 ≤ e)
    (hd : d0Nat ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (ht_pos : (0 : ℝ) < (t : ℝ))
    (he_pos_R : (0 : ℝ) < (e : ℝ))
    (hL_pos : 0 < Real.log ((d : ℝ) + 2)) (hL249 : (249 : ℝ) ≤ Real.log ((d : ℝ) + 2))
    (hL7 : Real.log ((d : ℝ) + 2) ^ 7 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hL4_d : (10 ^ 9 : ℝ) * Real.log ((d : ℝ) + 2) ^ 4 ≤ (d : ℝ))
    (hd16_1 : 1 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_6 : ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 6 ≤ (d : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (e : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (hm_pos_nat : 0 < m) (hmt_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (heA_inj : Function.Injective eA)
    (hdegB_hi : ∀ w : Fin b_hi, (H_bip.neighborFinset (eB w)).card ≤ d)
    (hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w'))).card ≤ H_bip.edgeFinset.card)
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (e : ℝ))
    (he_lb : (d : ℝ) ^ 2 / (32 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (hD0_def : D_0 = d * e * t + b_hi)
    (hQ_def : Q_max = Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 4))
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (hN0_pos : (0 : ℝ) < (N_0 : ℝ)) (hN0_pos_nat : 1 ≤ N_0)
    (hD0_lb : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (D_0 : ℝ)) (hD0_pos : (0 : ℝ) < (D_0 : ℝ))
    (hbhi_pos_R : (0 : ℝ) < (b_hi : ℝ)) :
    let P := seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn a (le_refl _)
    let d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
    let BbadFn (φ : Fin a → Fin n) : Finset (Fin b_hi) :=
      Finset.univ.filter fun w : Fin b_hi =>
        (N_0 : ℝ) / 100 < (((P_raw c H_bip eA eB φ w).filter fun p =>
          Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p).card : ℝ)
    expVal P (fun φ => ((BbadFn φ).card : ℝ)) ≤ (b_hi : ℝ) / (5 * d16) := by
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  set d23 : ℝ := d16 ^ 4
  have hd23_pos : 0 < d23 := by dsimp [d23]; positivity
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  let P := seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn a (le_refl _)
  have hE_raw := expVal_sum_c4Count_le_of_marginal c H_bip eA eB P (d := d) (by omega)
    (Nat.succ_le_of_lt (lt_of_lt_of_le (by unfold d0Nat; positivity) hd)) heA_inj
    (fun w => by convert hdegB_hi w) (by convert hsum_degB)
    (fun Q x => seqProbCore_marginal_le c H H_bip eA hn hm_pos_nat ht a (le_refl _) Q x)
  have hE_mono : expVal P (fun φ =>
      ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0,
        (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ)) ≤
      6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D_0 : ℝ) ^ 2 +
      16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 +
      65536 * (b_hi : ℝ) ^ 4 * (d : ℝ) ^ 4 * (n : ℝ) * (t : ℝ) ^ 3 := by
    have he_bip_le : (H_bip.edgeFinset.card : ℝ) ≤ (e : ℝ) := by
      have : H_bip.edgeFinset.card ≤ e := by rw [he_split]; exact Nat.le_add_left _ _
      exact_mod_cast this
    have hDbip_le : ((d * H_bip.edgeFinset.card * t + b_hi : ℕ) : ℝ) ≤ (D_0 : ℝ) := by
      have hbip : H_bip.edgeFinset.card ≤ e := by rw [he_split]; exact Nat.le_add_left _ _
      rw [hD0_def]; exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.mul_le_mul_left d hbip)) b_hi
    have ht1_le : 6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * ((d * H_bip.edgeFinset.card * t + b_hi : ℕ) : ℝ) ^ 2 ≤
        6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D_0 : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hDbip_le 2)
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Nat.cast_nonneg _))
    have ht2_le : 16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (H_bip.edgeFinset.card : ℝ) ^ 3 * (t : ℝ) ^ 4 ≤
        16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) he_bip_le 3)
          (mul_nonneg (mul_nonneg (by norm_num) hbhi_pos_R.le) (pow_nonneg hd_pos.le 5)))
        (pow_nonneg ht_pos.le 4)
    have hcard_bip_eq :
        (@SimpleGraph.edgeFinset (Fin k) H_bip
          (@SimpleGraph.fintypeEdgeSet (Fin k) H_bip Sym2.instFintype fun a b => Classical.propDecidable (H_bip.Adj a b))).card =
        H_bip.edgeFinset.card := by
      congr 1; ext ed; simp [SimpleGraph.mem_edgeFinset]
    have ht1_le' : 6 * (b_hi : ℝ) ^ 2 * (n : ℝ) *
        ((d * (@SimpleGraph.edgeFinset (Fin k) H_bip
          (@SimpleGraph.fintypeEdgeSet (Fin k) H_bip Sym2.instFintype fun a b => Classical.propDecidable (H_bip.Adj a b))).card * t + b_hi : ℕ) : ℝ) ^ 2 ≤
        6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D_0 : ℝ) ^ 2 := by rwa [hcard_bip_eq]
    have ht2_le' : 16 * (b_hi : ℝ) * (d : ℝ) ^ 5 *
        ((@SimpleGraph.edgeFinset (Fin k) H_bip
          (@SimpleGraph.fintypeEdgeSet (Fin k) H_bip Sym2.instFintype fun a b => Classical.propDecidable (H_bip.Adj a b))).card : ℝ) ^ 3 * (t : ℝ) ^ 4 ≤
        16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 := by rwa [hcard_bip_eq]
    exact hE_raw.trans (add_le_add (add_le_add ht1_le' ht2_le') le_rfl)
  have hn_le_101 : (n : ℝ) ≤ (101 / 100 : ℝ) * (m : ℝ) * (t : ℝ) := by
    have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith only [hnR, hmt_ge_1000]
  have hE_tot := hE_mono.trans (stage1b_three_terms_le_ab hL4_d hL249 hbhi_pos_R hd_pos he_pos_R
    (by exact_mod_cast hm_pos_nat) (by exact_mod_cast ht) (Nat.cast_nonneg n) hN0_pos hD0_pos
    hbhi_d_le he_lb hm hm_div hN0_lb hD0_lb hn_le_101)
  have hQ_lb : (99 / 100 : ℝ) * ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23) ≤ (Q_max : ℝ) := by
    have hbig : (100 : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23 := by
      rw [le_div_iff₀ hd23_pos]
      have hd23_le_d : d23 ≤ (d : ℝ) := (pow_le_pow_right₀ hd16_1 (by decide : 4 ≤ 6)).trans hd16_6
      have hD0_ge_d : (d : ℝ) ≤ (D_0 : ℝ) := by
        have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have hde : (d : ℝ) * 1 ≤ (d : ℝ) * (e : ℝ) := mul_le_mul_of_nonneg_left he1 hd_pos.le
        have hdet : ((d : ℝ) * (e : ℝ)) * 1 ≤ ((d : ℝ) * (e : ℝ)) * (t : ℝ) :=
          mul_le_mul_of_nonneg_left ht1 (mul_nonneg hd_pos.le he_pos_R.le)
        linarith only [hde, hdet, hD0_lb]
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := (one_le_pow₀ hd16_1).trans hd16_6
      calc 100 * d23 ≤ 100 * (d : ℝ) := by linarith only [hd23_le_d]
        _ ≤ (N_0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right (by linarith only [hN0_lb, hmt_ge_1000]) hd_pos.le
        _ ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hd_ge1, hD0_ge_d]) hN0_pos.le
    have hfl : (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23 - 1 < (Q_max : ℝ) := by rw [hQ_def]; exact Nat.sub_one_lt_floor _
    linarith only [hbig, hfl]
  let BbadFn (φ : Fin a → Fin n) : Finset (Fin b_hi) :=
    Finset.univ.filter fun w : Fin b_hi =>
      (N_0 : ℝ) / 100 < (((P_raw c H_bip eA eB φ w).filter fun p =>
        Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p).card : ℝ)
  have hmarkov_pt : ∀ φ : Fin a → Fin n,
      ((BbadFn φ).card : ℝ) * ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) ≤
      ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0,
        (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ) := fun φ =>
    calc ((BbadFn φ).card : ℝ) * ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23)
        = ∑ _w ∈ BbadFn φ, ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) := by simp
      _ ≤ ∑ w ∈ BbadFn φ, ∑ p ∈ P_raw c H_bip eA eB φ w,
            (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ) :=
          Finset.sum_le_sum fun w hw => by
            let Bv := (P_raw c H_bip eA eB φ w).filter fun p =>
              Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p
            calc (99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23
                = ((N_0 : ℝ) / 100) * ((99 / 100 : ℝ) * ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23)) := by ring
              _ ≤ (Bv.card : ℝ) * (Q_max : ℝ) :=
                  mul_le_mul (mem_filter.mp hw).2.le hQ_lb
                    (mul_nonneg (by norm_num) (div_nonneg (mul_nonneg hN0_pos.le (sq_nonneg _)) hd23_pos.le))
                    (Nat.cast_nonneg _)
              _ = ∑ _p ∈ Bv, (Q_max : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ ∑ p ∈ Bv, (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ) :=
                  Finset.sum_le_sum fun p hp => by exact_mod_cast (mem_filter.mp hp).2.le
              _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hE_bad : expVal P (fun φ => ((BbadFn φ).card : ℝ)) ≤ (b_hi : ℝ) / (5 * d16) := by
    have h1 : expVal P (fun φ => ((BbadFn φ).card : ℝ)) *
        ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) ≤
        (b_hi : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 * (L ^ 4 / (1000 * (d : ℝ))) := by
      rw [← expVal_mul_const]; exact (expVal_mono P hmarkov_pt).trans hE_tot
    have h2 : expVal P (fun φ => ((BbadFn φ).card : ℝ)) ≤ (b_hi : ℝ) * L ^ 4 * d23 / ((99 / 10 : ℝ) * (d : ℝ)) := by
      have hden_pos : 0 < (99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23 :=
        div_pos (mul_pos (mul_pos (by norm_num) (pow_pos hN0_pos 2)) (pow_pos hD0_pos 2)) hd23_pos
      rw [← le_div_iff₀ hden_pos] at h1
      exact h1.trans_eq (by field_simp [hN0_pos.ne', hD0_pos.ne', hd23_pos.ne', hd_pos.ne']; ring)
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hL4_d16 : 5 * L ^ 4 * d16 ≤ (99 / 10 : ℝ) * d16 ^ 2 := by
      have h1' : 5 * L ^ 4 ≤ (99 / 10 : ℝ) * L ^ 7 := by
        have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL249])
        calc 5 * L ^ 4 ≤ (99 / 10 : ℝ) * L ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ (99 / 10 : ℝ) * (L ^ 4 * L ^ 3) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hL3) (by norm_num)
          _ = _ := by ring
      calc 5 * L ^ 4 * d16 ≤ (99 / 10 : ℝ) * L ^ 7 * d16 := by gcongr
        _ ≤ (99 / 10 : ℝ) * d16 * d16 := by gcongr
        _ = _ := by ring
    calc (b_hi : ℝ) * L ^ 4 * d23 * (5 * d16) = (b_hi : ℝ) * d23 * (5 * L ^ 4 * d16) := by ring
      _ ≤ (b_hi : ℝ) * d23 * ((99 / 10 : ℝ) * d16 ^ 2) := by gcongr
      _ = (b_hi : ℝ) * ((99 / 10 : ℝ) * d16 ^ 6) := by dsimp [d23]; ring
      _ ≤ (b_hi : ℝ) * ((99 / 10 : ℝ) * (d : ℝ)) := by gcongr
  exact hE_bad

private lemma stage3_embed_Bgood_ab {n m t k d a b_hi e e_A N_0 D_0 Q_max B_bad_card : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H_bip : SimpleGraph (Fin k)) [DecidableRel H_bip.Adj]
    (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k) (φ : Fin a → Fin n)
    (B_good : Finset (Fin b_hi)) (usedV_bad : Finset (Fin n))
    (usedC_A usedC_bad : Finset (Fin m))
    (he_split : e = e_A + H_bip.edgeFinset.card) (he_pos : 1 ≤ e)
    (hd : d0Nat ≤ d) (hbhi_pos_nat : 1 ≤ b_hi)
    (he_lb : (d : ℝ) ^ 2 / (32 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (e : ℝ))
    (heA_inj : Function.Injective eA)
    (hdegB_hi : ∀ w : Fin b_hi, (H_bip.neighborFinset (eB w)).card ≤ d)
    (hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w'))).card ≤ H_bip.edgeFinset.card)
    (hD0_def : D_0 = d * e * t + b_hi)
    (hQ_def : Q_max = Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 4))
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (hN0_ub : (N_0 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
    (hN0_pos_nat : 1 ≤ N_0)
    (ha_1000 : 500 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (hBbad_1000 : 1000 * (B_bad_card : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (hdeA_1000 : (d : ℝ) * (e_A : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 200000)
    (hBbad_d2t : (B_bad_card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 1000)
    (husedCA_le : usedC_A.card ≤ e_A)
    (husedV_bad_le : usedV_bad.card ≤ B_bad_card)
    (husedC_bad_le : usedC_bad.card ≤ B_bad_card * d)
    (hbadC4_le : ∀ w ∈ B_good, (((P_raw c H_bip eA eB φ w).filter fun p =>
      Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p).card : ℝ) ≤ (N_0 : ℝ) / 100)
    (hnr_phi : ∀ w : Fin k, 100 * (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card ≤ m * t) :
    ∃ f_good : Fin b_hi → Fin b_hi × Fin n,
      (∀ w ∈ B_good, (f_good w).1 = w) ∧
      (∀ w₁ ∈ B_good, ∀ w₂ ∈ B_good, w₁ ≠ w₂ → ¬ (conflictGraph c H_bip eA eB φ).Adj (f_good w₁) (f_good w₂)) ∧
      (∀ w ∈ B_good, (f_good w).2 ∉ Finset.univ.image φ) ∧
      (∀ w ∈ B_good, (f_good w).2 ∉ nonrainSet c H_bip eA (eB w) φ) ∧
      (∀ w ∈ B_good, (f_good w).2 ∉ usedV_bad) ∧
      (∀ w ∈ B_good, ∀ j : Fin a, H_bip.Adj (eA j) (eB w) → c.color (f_good w).2 (φ j) ∉ usedC_A ∪ usedC_bad) := by
  -- Stage 3: clean candidate sets avoiding `usedC_A ∪ usedC_bad` and solve via `stage3_solve_nibble_ab`!
  let Gc := conflictGraph c H_bip eA eB φ
  let U_raw := Finset.univ.biUnion (P_raw c H_bip eA eB φ)
  let P_clean : Fin b_hi → Finset (Fin b_hi × Fin n) := fun w =>
    (P_raw c H_bip eA eB φ w).filter fun p =>
      c4Count Gc U_raw p ≤ Q_max ∧
      p.2 ∉ usedV_bad ∧
      ∀ j : Fin a, H_bip.Adj (eA j) (eB w) → c.color p.2 (φ j) ∉ usedC_A ∪ usedC_bad
  have hP_clean_ge : ∀ w ∈ B_good, N_0 ≤ (P_clean w).card := by
    intro w hw
    have hbadC4_le_w : (((P_raw c H_bip eA eB φ w).filter fun p => Q_max < c4Count Gc U_raw p).card : ℝ) ≤ (N_0 : ℝ) / 100 := hbadC4_le w hw
    let badC4 := (P_raw c H_bip eA eB φ w).filter fun p => Q_max < c4Count Gc U_raw p
    let badV := usedV_bad.image fun u => (w, u)
    let Jw := Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) (eB w)
    have hJw_le : Jw.card ≤ d :=
      (Finset.card_le_card_of_injOn eA
        (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr ((mem_filter.mp hj).2 : H_bip.Adj _ _).symm)
        (fun _ _ _ _ h => heA_inj h)).trans (hdegB_hi w)
    let badCol := Jw.biUnion fun j => (usedC_A ∪ usedC_bad).biUnion fun col =>
      (c.colorNeighbors (φ j) col).image fun u => (w, u)
    have hbadCol_le : badCol.card ≤ d * e_A * t + B_bad_card * d ^ 2 * t := by
      have hfc : (usedC_A ∪ usedC_bad).card ≤ e_A + B_bad_card * d :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add (husedCA_le) husedC_bad_le)
      calc badCol.card ≤ ∑ j ∈ Jw, ∑ col ∈ usedC_A ∪ usedC_bad, (c.colorNeighbors (φ j) col).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        _ = Jw.card * (usedC_A ∪ usedC_bad).card * t := by simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ d * (e_A + B_bad_card * d) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hJw_le hfc)
        _ = _ := by ring
    have hcov : P_raw c H_bip eA eB φ w ⊆ P_clean w ∪ badC4 ∪ badV ∪ badCol := fun p hp => by
      have hp1 : p.1 = w := by rcases Finset.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
      by_cases h1 : Q_max < c4Count Gc U_raw p
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1⟩)))
      · by_cases h2 : p.2 ∈ usedV_bad
        · exact mem_union_left _ (mem_union_right _ (Finset.mem_image.mpr ⟨p.2, h2, Prod.ext hp1.symm rfl⟩))
        · by_cases h3 : ∃ j : Fin a, H_bip.Adj (eA j) (eB w) ∧ c.color p.2 (φ j) ∈ usedC_A ∪ usedC_bad
          · rcases h3 with ⟨j, hadj, hcm⟩
            have hne : p.2 ≠ φ j := fun heq => by
              rcases Finset.mem_map.mp hp with ⟨u, hu, hpu⟩
              exact (mem_sdiff.mp hu).2 (mem_union_left _ (by rw [show u = φ j from (congrArg Prod.snd hpu).trans heq]; exact Finset.mem_image_of_mem _ (mem_univ j)))
            exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hadj⟩,
              Finset.mem_biUnion.mpr ⟨c.color p.2 (φ j), hcm,
                Finset.mem_image.mpr ⟨p.2, BalancedColoring.mem_colorNeighbors.mpr ⟨hne, c.symm (φ j) p.2⟩,
                  Prod.ext hp1.symm rfl⟩⟩⟩)
          · push Not at h1 h3
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2, h3⟩)))
    have hraw_card : n ≤ (P_raw c H_bip eA eB φ w).card + (Finset.univ.image φ).card +
        (nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ).card := by
      have h1 : (P_raw c H_bip eA eB φ w).card =
          (Finset.univ \ (Finset.univ.image φ ∪ nonrainSet c H_bip eA (eB w) φ)).card := Finset.card_map _
      rw [h1]
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image φ ∪ nonrainSet c H_bip eA (eB w) φ))
      rw [Finset.card_univ, Fintype.card_fin] at hsd
      have heq_u : Finset.univ.image φ ∪ nonrainSet c H_bip eA (eB w) φ =
          Finset.univ.image φ ∪ (nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ) := by
        ext v; by_cases hv : v ∈ Finset.univ.image φ <;> simp [hv]
      rw [heq_u] at hsd ⊢
      have hcu := Finset.card_union_le (Finset.univ.image φ) (nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ)
      omega
    have hcov_card : (P_raw c H_bip eA eB φ w).card ≤ (P_clean w).card + badC4.card + badV.card + badCol.card :=
      calc (P_raw c H_bip eA eB φ w).card ≤ (P_clean w ∪ badC4 ∪ badV ∪ badCol).card := Finset.card_le_card hcov
        _ ≤ (P_clean w ∪ badC4 ∪ badV).card + badCol.card := Finset.card_union_le _ _
        _ ≤ ((P_clean w ∪ badC4).card + badV.card) + badCol.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hR : (N_0 : ℝ) ≤ ((P_clean w).card : ℝ) := by
      have h1N : n ≤ (P_clean w).card + badC4.card + badV.card + badCol.card +
          (Finset.univ.image φ).card + (nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ).card := by omega
      have h1 : (n : ℝ) ≤ ((P_clean w).card : ℝ) + (badC4.card : ℝ) + (badV.card : ℝ) + (badCol.card : ℝ) +
          ((Finset.univ.image φ).card : ℝ) + ((nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ).card : ℝ) := by exact_mod_cast h1N
      have himR : ((Finset.univ.image φ).card : ℝ) ≤ (a : ℝ) := by exact_mod_cast (Finset.card_image_le.trans (by simp) : (Finset.univ.image φ).card ≤ a)
      have hnrR : 100 * ((nonrainSet c H_bip eA (eB w) φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        exact_mod_cast hnr_phi (eB w)
      have hbVR : (badV.card : ℝ) ≤ (B_bad_card : ℝ) := by exact_mod_cast ((Finset.card_image_le : badV.card ≤ usedV_bad.card).trans husedV_bad_le)
      have hbCR : (badCol.card : ℝ) ≤ (d : ℝ) * (e_A : ℝ) * (t : ℝ) + (B_bad_card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) := by
        exact_mod_cast hbadCol_le
      have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      linarith only [h1, hbadC4_le_w, himR, hnrR, hbVR, hbCR, hN0_ub, ha_1000, hBbad_1000, hdeA_1000, hBbad_d2t, hnR]
    exact_mod_cast hR
  let P_init : Fin b_hi → Finset (Fin b_hi × Fin n) := fun w =>
    if hw : w ∈ B_good then (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose else ∅
  have hP_init_sub_clean : ∀ w ∈ B_good, P_init w ⊆ P_clean w := fun w hw => by
    dsimp [P_init]; rw [dif_pos hw]; exact (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose_spec.1
  have hP_init_card : ∀ w ∈ B_good, (P_init w).card = N_0 := fun w hw => by
    dsimp [P_init]; rw [dif_pos hw]; exact (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose_spec.2
  have hP_init_sub_raw : ∀ w ∈ B_good, P_init w ⊆ P_raw c H_bip eA eB φ w := fun w hw =>
    (hP_init_sub_clean w hw).trans (Finset.filter_subset _ _)
  have hU_sub_raw : B_good.biUnion P_init ⊆ U_raw := fun p hp => by
    rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpP⟩
    exact Finset.mem_biUnion.mpr ⟨w, mem_univ _, hP_init_sub_raw w hw hpP⟩
  let rd0 : RoundData Gc B_good P_init N_0 D_0 (d ^ 2 * t + 1) Q_max :=
    { hN := hN0_pos_nat
      hD := by rw [hD0_def]; exact Nat.le_add_right_of_le (Nat.mul_pos (Nat.mul_pos (lt_of_lt_of_le (by unfold d0Nat; positivity) hd) he_pos) ht)
      hdisj := fun w₁ hw₁ w₂ hw₂ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => by
        have h1 : p.1 = w₁ := by rcases Finset.mem_map.mp (hP_init_sub_raw w₁ hw₁ hp1) with ⟨_, _, rfl⟩; rfl
        have h2 : p.1 = w₂ := by rcases Finset.mem_map.mp (hP_init_sub_raw w₂ hw₂ hp2) with ⟨_, _, rfl⟩; rfl
        exact hne (h1.symm.trans h2)
      hcard := hP_init_card
      hindep := fun w hw u hu v hv hadj => by
        have h1 : u.1 = w := by rcases Finset.mem_map.mp (hP_init_sub_raw w hw hu) with ⟨_, _, rfl⟩; rfl
        have h2 : v.1 = w := by rcases Finset.mem_map.mp (hP_init_sub_raw w hw hv) with ⟨_, _, rfl⟩; rfl
        exact hadj.1 (h1.trans h2.symm)
      hdeg := fun _ _ u _ => by
        have hbip : H_bip.edgeFinset.card ≤ e := by rw [he_split]; exact Nat.le_add_left _ _
        have hd_le := degIn_conflictGraph_le c H_bip eA eB heA_inj (fun w => by convert hdegB_hi w) (by convert hsum_degB) φ u.1 u.2
        have hcard_eq :
            (@SimpleGraph.edgeFinset (Fin k) H_bip
              (@SimpleGraph.fintypeEdgeSet (Fin k) H_bip Sym2.instFintype fun a b => Classical.propDecidable (H_bip.Adj a b))).card =
            H_bip.edgeFinset.card := by
          congr 1; ext ed; simp [SimpleGraph.mem_edgeFinset]
        rw [hD0_def]
        exact (Finset.card_le_card (Finset.filter_subset_filter _ hU_sub_raw)).trans
          (hd_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_right t (Nat.mul_le_mul_left d (hcard_eq.le.trans hbip))) _))
      hdeg_part := fun _ _ u _ w' hw' =>
        (Finset.card_le_card (Finset.filter_subset_filter _ (hP_init_sub_raw w' hw'))).trans
          (degIn_part_conflictGraph_le c H_bip eA eB heA_inj (fun w => by convert hdegB_hi w) φ u.1 w' u.2)
      hc4 := fun w hw u hu =>
        (c4Count_mono Gc hU_sub_raw u).trans (mem_filter.mp (hP_init_sub_clean w hw hu)).2.1 }
  have : Nonempty (Fin b_hi × Fin n) := ⟨(⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hbhi_pos_nat⟩, ⟨0, by rw [hn]; omega⟩)⟩
  rcases stage3_solve_nibble_ab Gc B_good P_init N_0 D_0 (d ^ 2 * t + 1) Q_max rd0 hd ht
      hbhi_pos_nat he_lb hm_div hbhi_d_le ((Finset.card_le_univ B_good).trans (by simp))
      (by exact_mod_cast hN0_pos_nat : (0 : ℝ) < (N_0 : ℝ)) hN0_lb hD0_def rfl hQ_def
    with ⟨f_good, hf_good_mem, hf_good_ind⟩
  have hf_good_fst : ∀ w ∈ B_good, (f_good w).1 = w := fun w hw => by
    rcases Finset.mem_map.mp (hP_init_sub_raw w hw (hf_good_mem w hw)) with ⟨_, _, heq⟩
    exact congrArg Prod.fst heq.symm
  refine ⟨f_good, hf_good_fst, hf_good_ind, ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases Finset.mem_map.mp (mem_filter.mp (hP_init_sub_clean w hw (hf_good_mem w hw))).1 with ⟨u, hu, heq⟩
    exact fun h => (mem_sdiff.mp hu).2 (mem_union_left _ (by rw [show u = (f_good w).2 from congrArg Prod.snd heq]; exact h))
  · intro w hw
    rcases Finset.mem_map.mp (mem_filter.mp (hP_init_sub_clean w hw (hf_good_mem w hw))).1 with ⟨u, hu, heq⟩
    exact fun h => (mem_sdiff.mp hu).2 (mem_union_right _ (by rw [show u = (f_good w).2 from congrArg Prod.snd heq]; exact h))
  · intro w hw; exact (mem_filter.mp (hP_init_sub_clean w hw (hf_good_mem w hw))).2.2.1
  · intro w hw; exact (mem_filter.mp (hP_init_sub_clean w hw (hf_good_mem w hw))).2.2.2

private lemma card_filter_adj_le_neighborFinset {k a : ℕ} (H_bip : SimpleGraph (Fin k)) [DecidableRel H_bip.Adj]
    (eA : Fin a → Fin k) (heA_inj : Function.Injective eA) (w : Fin k) :
    (Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) w).card ≤ (H_bip.neighborFinset w).card :=
  Finset.card_le_card_of_injOn eA
    (fun j hj => (SimpleGraph.mem_neighborFinset H_bip w (eA j)).mpr ((Finset.mem_filter.mp hj).2).symm)
    (fun _ _ _ _ h => heA_inj h)

private lemma stage2_to_5_ab {n m t k d a b_hi e e_A τ N_0 D_0 Q_max : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H H_bip : SimpleGraph (Fin k)) [DecidableRel H.Adj] [DecidableRel H_bip.Adj]
    (A B B_hi B_lo : Finset (Fin k)) (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k)
    (φ : Fin a → Fin n) (Bbad : Finset (Fin b_hi)) (usedC_A : Finset (Fin m))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hbip_eq : ∀ u v : Fin k, H_bip.Adj u v ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B)
    (hB_hi_sub : B_hi ⊆ B) (hB_lo_sub : B_lo ⊆ B)
    (hB_lo_deg_bip : ∀ w ∈ B_lo, (H_bip.neighborFinset w).card ≤ τ)
    (he_split : e = e_A + H_bip.edgeFinset.card) (he_pos : 1 ≤ e)
    (hsum_B : ∑ w ∈ B, (H_bip.neighborFinset w).card = H_bip.edgeFinset.card)
    (hB_le_e : B.card ≤ e)
    (hd : d0Nat ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (ht_pos : (0 : ℝ) < (t : ℝ))
    (hL_pos : 0 < Real.log ((d : ℝ) + 2)) (hL249 : (249 : ℝ) ≤ Real.log ((d : ℝ) + 2))
    (hL7 : Real.log ((d : ℝ) + 2) ^ 7 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_pos : 0 < (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_1 : 1 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_6 : ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 6 ≤ (d : ℝ))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (he_small : 1000 * (e : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (hτ_le : (τ : ℝ) * (e : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 8000)
    (hdeA_1000 : (d : ℝ) * (e_A : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 200000)
    (ha_1000 : 500 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (he_lb : (d : ℝ) ^ 2 / (32 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (hBhi_card : B_hi.card = b_hi) (hbhi_pos_nat : 1 ≤ b_hi) (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (e : ℝ))
    (heA_mem : ∀ i : Fin a, eA i ∈ A) (heA_inj : Function.Injective eA)
    (heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x)
    (heB_mem : ∀ w : Fin b_hi, eB w ∈ B_hi) (heB_inj : Function.Injective eB)
    (heB_surj : ∀ x ∈ B_hi, ∃ w : Fin b_hi, eB w = x)
    (hdegB_hi : ∀ w : Fin b_hi, (H_bip.neighborFinset (eB w)).card ≤ d)
    (hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w'))).card ≤ H_bip.edgeFinset.card)
    (hD0_def : D_0 = d * e * t + b_hi)
    (hQ_def : Q_max = Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 4))
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (hN0_ub : (N_0 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
    (hN0_pos_nat : 1 ≤ N_0)
    (hφ_inj : Function.Injective φ)
    (hφ_rain : ∀ (i₁ j₁ i₂ j₂ : Fin a), i₁.val < j₁.val → i₂.val < j₂.val →
      H.Adj (eA ⟨i₁.val, by omega⟩) (eA ⟨j₁.val, by omega⟩) →
      H.Adj (eA ⟨i₂.val, by omega⟩) (eA ⟨j₂.val, by omega⟩) →
      c.color (φ i₁) (φ j₁) = c.color (φ i₂) (φ j₂) → i₁ = i₂ ∧ j₁ = j₂)
    (husedCA_le : usedC_A.card ≤ e_A)
    (husedCA_def : ∀ (i j : Fin a), i.val < j.val → H.Adj (eA i) (eA j) → c.color (φ i) (φ j) ∈ usedC_A)
    (hBbad_le : (Bbad.card : ℝ) ≤ (b_hi : ℝ) / (5 * (2 : ℝ) ^ (Nat.log 2 d / 6)))
    (hbadC4_le : ∀ w ∈ Finset.univ \ Bbad, (((P_raw c H_bip eA eB φ w).filter fun p =>
      Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p).card : ℝ) ≤ (N_0 : ℝ) / 100)
    (hnr_phi : ∀ w : Fin k, 100 * (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card ≤ m * t) :
    HasRainbow c H := by
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  let B_good : Finset (Fin b_hi) := Finset.univ \ Bbad
  let B_bad_k : Finset (Fin k) := Bbad.image eB
  let B_good_k : Finset (Fin k) := B_good.image eB
  have hBbad_card_eq : B_bad_k.card = Bbad.card := Finset.card_image_of_injective _ heB_inj
  have hBbad_d2t : (B_bad_k.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 1000 := by
    rw [hBbad_card_eq]
    have hL2_d16 : 4 * L ^ 2 ≤ 10 * d16 := by
      have hL1 : (1 : ℝ) ≤ L := by linarith only [hL249]
      have hL5 : (4 : ℝ) ≤ L ^ 5 := (by linarith only [hL249] : (4 : ℝ) ≤ L).trans (le_self_pow₀ hL1 (by decide : 5 ≠ 0))
      calc 4 * L ^ 2 ≤ L ^ 5 * L ^ 2 := mul_le_mul_of_nonneg_right hL5 (sq_nonneg _)
        _ = L ^ 7 := by ring
        _ ≤ d16 := hL7
        _ ≤ 10 * d16 := by linarith only [hd16_pos]
    calc (Bbad.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)
        ≤ ((b_hi : ℝ) / (5 * d16)) * (d : ℝ) ^ 2 * (t : ℝ) := by gcongr
      _ = (((b_hi : ℝ) * (d : ℝ)) / (5 * d16)) * ((d : ℝ) * (t : ℝ)) := by ring
      _ ≤ ((4 * L * (e : ℝ)) / (5 * d16)) * ((d : ℝ) * (t : ℝ)) := by gcongr
      _ = (4 * L ^ 2 / (10000 * d16)) * ((2000 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ)) := by
          field_simp [hL_pos.ne', hd16_pos.ne']; ring
      _ ≤ (1 / 1000 : ℝ) * ((m : ℝ) * (t : ℝ)) := by
          have hc : 4 * L ^ 2 / (10000 * d16) ≤ 1 / 1000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hL2_d16]
          exact mul_le_mul hc (mul_le_mul_of_nonneg_right hm_div ht_pos.le) (by positivity) (by norm_num)
      _ = _ := by ring
  have hBbad_1000 : 1000 * (B_bad_k.card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := (one_le_pow₀ hd16_1).trans hd16_6
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hd2t1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ) := by nlinarith only [hd_ge1, ht1]
    have h1 := mul_le_mul_of_nonneg_left hd2t1 (Nat.cast_nonneg B_bad_k.card)
    linarith only [h1, hBbad_d2t]
  -- Stage 2: greedily embed `B_bad_k` avoiding `usedC_A`!
  have hBbad_disj_A : Disjoint B_bad_k A := Finset.disjoint_left.mpr fun x hx hxA => by
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
    exact Finset.disjoint_right.mp hdisj (hB_hi_sub (heB_mem w)) hxA
  have hBbad_bip : ∀ w ∈ B_bad_k, ∀ x : Fin k, H_bip.Adj w x → x ∈ A := fun w hw x hx => by
    rcases Finset.mem_image.mp hw with ⟨w0, _, rfl⟩
    exact (((hbip_eq _ _).mp hx).2.resolve_left fun h => Finset.disjoint_right.mp hdisj (hB_hi_sub (heB_mem w0)) h.1).2
  have hBbad_deg : ∀ w ∈ B_bad_k, (H_bip.neighborFinset w).card ≤ d := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨w0, _, rfl⟩; exact hdegB_hi w0
  have hBbad_colCap : (usedC_A).card + ∑ z ∈ B_bad_k, (H_bip.neighborFinset z).card ≤ e_A + B_bad_k.card * d := by
    have h1 := husedCA_le
    have h2 : ∑ z ∈ B_bad_k, (H_bip.neighborFinset z).card ≤ B_bad_k.card * d :=
      (Finset.sum_le_sum hBbad_deg).trans_eq (by simp)
    omega
  have hBbad_fit : ∀ w ∈ B_bad_k,
      ((∅ : Finset (Fin n)) ∪ Finset.univ.image φ).card + B_bad_k.card +
      (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + d * (e_A + B_bad_k.card * d) * t < n := by
    intro w _
    have him : (Finset.univ.image φ).card ≤ a := Finset.card_image_le.trans (by simp)
    have hnrR : 100 * ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast hnr_phi w
    have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have hR : (a : ℝ) + (B_bad_k.card : ℝ) + ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) +
        (d : ℝ) * (e_A : ℝ) * (t : ℝ) + (B_bad_k.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) < (n : ℝ) := by
      linarith only [ha_1000, hBbad_1000, hnrR, hdeA_1000, hBbad_d2t, hnR]
    have hN : a + B_bad_k.card + (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card +
        (d * e_A * t + B_bad_k.card * d ^ 2 * t) < n := by
      have hN' : a + B_bad_k.card + (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card +
          d * e_A * t + B_bad_k.card * d ^ 2 * t < n := by exact_mod_cast hR
      omega
    have heq : d * (e_A + B_bad_k.card * d) * t = d * e_A * t + B_bad_k.card * d ^ 2 * t := by ring
    simp only [Finset.empty_union, heq]; omega
  rcases greedy_embed_bip_ab (by omega) c H_bip A eA heA_inj φ B_bad_k
      hBbad_disj_A hBbad_bip d (e_A + B_bad_k.card * d) (fun w hw => by convert hBbad_deg w hw)
      ∅ usedC_A (by convert hBbad_colCap) hBbad_fit
    with ⟨f_bad, hf_bad_av, _, hf_bad_inj, hf_bad_uc, hf_bad_rain⟩
  let usedV_bad : Finset (Fin n) := B_bad_k.image f_bad
  let usedC_bad : Finset (Fin m) :=
    B_bad_k.biUnion fun w => (Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) w).image fun j => c.color (f_bad w) (φ j)
  have husedV_bad_le : usedV_bad.card ≤ B_bad_k.card := Finset.card_image_le
  have husedC_bad_le : usedC_bad.card ≤ B_bad_k.card * d :=
    (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ =>
      Finset.card_image_le.trans (card_filter_adj_le_neighborFinset H_bip eA heA_inj w))).trans
      ((Finset.sum_le_sum hBbad_deg).trans_eq (by simp))
  -- Stage 3: clean candidate sets avoiding `usedC_A ∪ usedC_bad` and solve via `stage3_embed_Bgood_ab`!
  rcases stage3_embed_Bgood_ab c hn ht H_bip eA eB φ B_good usedV_bad usedC_A usedC_bad
      he_split he_pos hd hbhi_pos_nat he_lb hm_div hbhi_d_le heA_inj hdegB_hi hsum_degB
      hD0_def hQ_def hN0_lb hN0_ub hN0_pos_nat ha_1000 hBbad_1000 hdeA_1000 hBbad_d2t
      husedCA_le husedV_bad_le husedC_bad_le
      hbadC4_le
      hnr_phi
    with ⟨f_good, hf_good_fst, hf_good_ind, hgood_not_im, hgood_not_nr, hgood_not_vbad, hgood_not_cbad⟩
  let usedV_good : Finset (Fin n) := B_good.image fun w => (f_good w).2
  let usedC_good : Finset (Fin m) :=
    B_good.biUnion fun w => (Finset.univ.filter fun j : Fin a => H_bip.Adj (eA j) (eB w)).image
      fun j => c.color (f_good w).2 (φ j)
  -- Stage 4: greedily embed `B_lo` avoiding `usedC_A ∪ usedC_bad ∪ usedC_good`!
  let usedV_4 : Finset (Fin n) := usedV_bad ∪ usedV_good
  let usedC_4 : Finset (Fin m) := usedC_A ∪ (usedC_bad ∪ usedC_good)
  have husedC_4_le : usedC_4.card ≤ e_A + ∑ w ∈ B_hi, (H_bip.neighborFinset w).card := by
    have hbad_c : usedC_bad.card ≤ ∑ w ∈ B_bad_k, (H_bip.neighborFinset w).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ =>
        Finset.card_image_le.trans (card_filter_adj_le_neighborFinset H_bip eA heA_inj w))
    have hgood_c : usedC_good.card ≤ ∑ w ∈ B_good_k, (H_bip.neighborFinset w).card :=
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ =>
        Finset.card_image_le.trans (card_filter_adj_le_neighborFinset H_bip eA heA_inj (eB w)))).trans_eq
        (Finset.sum_image (f := fun w => (H_bip.neighborFinset w).card) (fun _ _ _ _ h => heB_inj h)).symm
    have hdisj_bg : Disjoint B_bad_k B_good_k := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨w1, hw1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨w2, hw2, heq⟩
      exact (mem_sdiff.mp hw2).2 ((heB_inj heq) ▸ hw1)
    have hun_bg : B_bad_k ∪ B_good_k = B_hi := by
      ext x; simp only [B_bad_k, B_good_k, B_good, mem_union, Finset.mem_image, mem_sdiff, mem_univ, true_and]
      constructor
      · rintro (⟨w, _, rfl⟩ | ⟨w, _, rfl⟩) <;> exact heB_mem w
      · intro hx; rcases heB_surj x hx with ⟨w, rfl⟩
        by_cases hw : w ∈ Bbad
        · exact Or.inl ⟨w, hw, rfl⟩
        · exact Or.inr ⟨w, hw, rfl⟩
    have hbg : usedC_bad.card + usedC_good.card ≤ ∑ w ∈ B_hi, (H_bip.neighborFinset w).card := by
      calc _ ≤ ∑ w ∈ B_bad_k, (H_bip.neighborFinset w).card + ∑ w ∈ B_good_k, (H_bip.neighborFinset w).card :=
            Nat.add_le_add hbad_c hgood_c
        _ = ∑ w ∈ B_bad_k ∪ B_good_k, (H_bip.neighborFinset w).card := (Finset.sum_union hdisj_bg).symm
        _ = _ := by rw [hun_bg]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add (husedCA_le) ((Finset.card_union_le _ _).trans hbg))
  have hB_lo_colCap : usedC_4.card + ∑ z ∈ B_lo, (H_bip.neighborFinset z).card ≤ e := by
    have : ∑ w ∈ B_hi, (H_bip.neighborFinset w).card + ∑ w ∈ B_lo, (H_bip.neighborFinset w).card = H_bip.edgeFinset.card := by
      rw [← Finset.sum_union hB_disj, hB_un, hsum_B]
    omega
  have hB_lo_fit : ∀ w ∈ B_lo,
      (usedV_4 ∪ Finset.univ.image φ).card + B_lo.card +
      (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by
    intro w _
    have hV4_le : usedV_4.card + B_lo.card ≤ B.card := by
      have h1 : usedV_bad.card ≤ Bbad.card := Finset.card_image_le.trans (by rw [hBbad_card_eq])
      have h2 : usedV_good.card ≤ B_good.card := Finset.card_image_le
      have h3 : Bbad.card + B_good.card = b_hi := by
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bbad)
        rw [Finset.card_univ, Fintype.card_fin] at hsd; change Bbad.card + (Finset.univ \ Bbad).card = b_hi; omega
      have h4 : b_hi + B_lo.card = B.card := by
        have := Finset.card_union_of_disjoint hB_disj; rw [hB_un, hBhi_card] at this; exact this.symm
      have h5 : usedV_4.card ≤ usedV_bad.card + usedV_good.card := Finset.card_union_le usedV_bad usedV_good
      omega
    have hcu := Finset.card_union_le usedV_4 (Finset.univ.image φ)
    have him : (Finset.univ.image φ).card ≤ a := Finset.card_image_le.trans (by simp)
    have hBR : (B.card : ℝ) ≤ (e : ℝ) := by exact_mod_cast hB_le_e
    have hnrR : 100 * ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast hnr_phi w
    have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have hR : (B.card : ℝ) + (a : ℝ) + ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) +
        (τ : ℝ) * (e : ℝ) * (t : ℝ) < (n : ℝ) := by
      linarith only [hBR, he_small, ha_1000, hnrR, hτ_le, hnR]
    have hN : B.card + a + (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by exact_mod_cast hR
    omega
  rcases greedy_embed_bip_ab (by omega) c H_bip A eA heA_inj φ B_lo
      (hdisj.symm.mono_left hB_lo_sub)
      (fun w hw x hx => (((hbip_eq _ _).mp hx).2.resolve_left fun h => Finset.disjoint_right.mp hdisj (hB_lo_sub hw) h.1).2)
      τ e (fun w hw => by convert hB_lo_deg_bip w hw) usedV_4 usedC_4 (by convert hB_lo_colCap) hB_lo_fit
    with ⟨f_lo, hf_lo_av, _, hf_lo_inj, hf_lo_uc, hf_lo_rain⟩
  -- Stage 5: assemble via `assemble_ab_rainbow`!
  exact assemble_ab_rainbow c H H_bip A B B_hi B_lo eA eB φ Bbad B_good f_bad f_lo f_good usedC_A
    hdisj hun hB_ind hbip_eq hB_disj hB_un hB_hi_sub hB_lo_sub
    heA_mem heA_inj heA_surj heB_mem heB_inj heB_surj hφ_inj hφ_rain (husedCA_def) rfl
    hf_bad_av hf_bad_inj hf_bad_uc hf_bad_rain hf_good_fst hf_good_ind
    hgood_not_im hgood_not_nr hgood_not_vbad
    (fun w hw j hj hmem => hgood_not_cbad w hw j hj (Finset.mem_union_left _ hmem))
    (fun w hw j hj u hu i hi heq => hgood_not_cbad w hw j hj
      (Finset.mem_union_right _ (heq.symm ▸ Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩)))
    hf_lo_av hf_lo_inj
    (fun w hw j hj hmem => hf_lo_uc w hw j hj (Finset.mem_union_left _ hmem))
    (fun w hw j hj u hu i hi heq => hf_lo_uc w hw j hj
      (Finset.mem_union_right _ (Finset.mem_union_left _ (heq.symm ▸ Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩))))
    (fun w hw j hj u hu i hi heq => hf_lo_uc w hw j hj
      (Finset.mem_union_right _ (Finset.mem_union_right _ (heq.symm ▸ Finset.mem_biUnion.mpr
        ⟨u, hu, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩⟩))))
    hf_lo_rain

private lemma stage1b_to_5_ab {n m t k d d_eff a a_core a_hi e e_A τ : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H H_bip : SimpleGraph (Fin k)) [DecidableRel H.Adj] [DecidableRel H_bip.Adj]
    (A B B_hi B_lo : Finset (Fin k)) (eA : Fin a → Fin k)
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hbip_eq : ∀ u v : Fin k, H_bip.Adj u v ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)))
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B)
    (hB_hi_sub : B_hi ⊆ B) (hB_lo_sub : B_lo ⊆ B)
    (hB_hi_filt : ∀ w ∈ B_hi, τ < (H_bip.neighborFinset w).card)
    (hB_lo_deg_bip : ∀ w ∈ B_lo, (H_bip.neighborFinset w).card ≤ τ)
    (he_split : e = e_A + H_bip.edgeFinset.card)
    (he_pos : 1 ≤ e) (hdegB_le : ∀ w ∈ B, (H_bip.neighborFinset w).card ≤ d)
    (hsum_B : ∑ w ∈ B, (H_bip.neighborFinset w).card = H_bip.edgeFinset.card)
    (hB_le_e : B.card ≤ e)
    (hd : d0Nat ≤ d) (hd_pos : (0 : ℝ) < (d : ℝ)) (ht_pos : (0 : ℝ) < (t : ℝ))
    (he_pos_R : (0 : ℝ) < (e : ℝ))
    (hL_pos : 0 < Real.log ((d : ℝ) + 2)) (hL249 : (249 : ℝ) ≤ Real.log ((d : ℝ) + 2))
    (hL7 : Real.log ((d : ℝ) + 2) ^ 7 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hL4_d : (10 ^ 9 : ℝ) * Real.log ((d : ℝ) + 2) ^ 4 ≤ (d : ℝ))
    (hd16_pos : 0 < (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_1 : 1 ≤ (2 : ℝ) ^ (Nat.log 2 d / 6))
    (hd16_6 : ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 6 ≤ (d : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (e : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hm_div : 2000 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (hm_pos_nat : 0 < m) (hmt_n : m * t ≤ n)
    (he_small : 1000 * (e : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (hmt_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (_hτ_pos : 1 ≤ τ)
    (hτ_def : τ = Nat.floor ((d : ℝ) / (4 * Real.log ((d : ℝ) + 2))))
    (hτ_le : (τ : ℝ) * (e : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 8000)
    (hdeA_1000 : (d : ℝ) * (e_A : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 200000)
    (heA_mem : ∀ i : Fin a, eA i ∈ A) (heA_inj : Function.Injective eA)
    (heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x)
    (hcore_le_hi : a_core ≤ a_hi) (hhi_le_a : a_hi ≤ a)
    (hcore_deg : ∀ r : ℕ, (hr : r < a_core) → (coreBack H eA r (by omega)).card ≤ d_eff)
    (hA_core_edges : ∀ i j : Fin a, H.Adj (eA i) (eA j) → i.val < a_core ∧ j.val < a_core)
    (hcore_eA : (Finset.univ.filter fun p : Fin a × Fin a => p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).card ≤ e_A)
    (hdegB_A : ∀ w : Fin k, (∃ j : Fin a, H_bip.Adj (eA j) w) → (H_bip.neighborFinset w).card ≤ d)
    (hA_lo_cond : ∀ i : Fin a, a_hi ≤ i.val → (H_bip.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m)
    (ha_1000 : 500 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ))
    (hsize_a : 200 * a ≤ n)
    (hcore_pot_eff : 200000 * d_eff * e_A ≤ m)
    (ha_core_le_2e : a_core ≤ 2 * e_A)
    (he_lb : (d : ℝ) ^ 2 / (32 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (_h0b : ¬ (B_hi.card ≤ τ ∧ d_eff ≤ τ))
    (hBh_empty : B_hi ≠ ∅)
    (h100_nr : ∀ φ : Fin a → Fin n,
      (∀ i : Fin a, i.val < a_hi → ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val < i.val), same c (φ j) (φ i) ≤ 200 * a_hi * t) →
      (∀ i : Fin a, a_hi ≤ i.val → ∀ w : Fin k, H_bip.Adj (eA i) w →
        200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val < i.val ∧ H_bip.Adj (eA j) w), same c (φ j) (φ i) ≤ m * t) →
      ∀ w : Fin k, 100 * (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card ≤ m * t) :
    HasRainbow c H := by
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  let P := seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn a (le_refl _)
  let usedC_A (φ : Fin a → Fin n) : Finset (Fin m) :=
    (Finset.univ.filter fun p : Fin a × Fin a => p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).image
      fun p => c.color (φ p.1) (φ p.2)
  have husedCA_le : ∀ φ, (usedC_A φ).card ≤ e_A := fun φ => Finset.card_image_le.trans hcore_eA
  have husedCA_def : ∀ φ (i j : Fin a), i.val < j.val → H.Adj (eA i) (eA j) → c.color (φ i) (φ j) ∈ usedC_A φ :=
    fun φ i j hlt ha => Finset.mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt, ha⟩, rfl⟩
  -- Case 2: `B_hi.Nonempty` (`1 ≤ b_hi`) -> full Stages 1b, 2, 3, 4, 5!
  set b_hi : ℕ := B_hi.card
  have hbhi_pos_nat : 1 ≤ b_hi := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hBh_empty)
  let eqB : Fin b_hi ≃ {w : Fin k // w ∈ B_hi} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_hi)).symm
  let eB : Fin b_hi → Fin k := fun w => (eqB w).1
  have heB_inj : Function.Injective eB := fun _ _ h => eqB.injective (Subtype.ext h)
  have heB_mem : ∀ w : Fin b_hi, eB w ∈ B_hi := fun w => (eqB w).2
  have heB_surj : ∀ x ∈ B_hi, ∃ w : Fin b_hi, eB w = x := fun x hx =>
    ⟨eqB.symm ⟨x, hx⟩, congrArg Subtype.val (eqB.apply_symm_apply ⟨x, hx⟩)⟩
  have hdegB_hi : ∀ w : Fin b_hi, (H_bip.neighborFinset (eB w)).card ≤ d := fun w =>
    hdegB_le (eB w) (hB_hi_sub (heB_mem w))
  have hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w'))).card ≤
      H_bip.edgeFinset.card := by
    calc _ ≤ ∑ w' : Fin b_hi, (H_bip.neighborFinset (eB w')).card :=
          Finset.sum_le_sum fun w' _ => Finset.card_le_card_of_injOn eA
            (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr ((mem_filter.mp hj).2 : H_bip.Adj _ _).symm)
            (fun _ _ _ _ h => heA_inj h)
      _ = ∑ w ∈ B_hi, (H_bip.neighborFinset w).card := by
          rw [← Finset.sum_coe_sort B_hi]; exact Equiv.sum_comp eqB (fun w => (H_bip.neighborFinset w.1).card)
      _ ≤ ∑ w ∈ B, (H_bip.neighborFinset w).card := Finset.sum_le_sum_of_subset hB_hi_sub
      _ = H_bip.edgeFinset.card := hsum_B
  have hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * L * (e : ℝ) := by
    have h1 : (b_hi : ℝ) * ((d : ℝ) / (4 * L)) ≤ ∑ w ∈ B_hi, ((H_bip.neighborFinset w).card : ℝ) := by
      calc (b_hi : ℝ) * ((d : ℝ) / (4 * L)) = ∑ _w ∈ B_hi, ((d : ℝ) / (4 * L)) := by simp [b_hi]
        _ ≤ _ := Finset.sum_le_sum fun w hw => by
            have hlt : (τ : ℝ) + 1 ≤ ((H_bip.neighborFinset w).card : ℝ) := by exact_mod_cast hB_hi_filt w hw
            have hfl : (d : ℝ) / (4 * L) < (τ : ℝ) + 1 := by rw [hτ_def]; exact Nat.lt_floor_add_one _
            linarith only [hlt, hfl]
    have h2 : ∑ w ∈ B_hi, ((H_bip.neighborFinset w).card : ℝ) ≤ (e : ℝ) := by
      have : ∑ w ∈ B_hi, (H_bip.neighborFinset w).card ≤ e :=
        (Finset.sum_le_sum_of_subset hB_hi_sub).trans (by rw [hsum_B]; omega)
      exact_mod_cast this
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (show 0 ≤ 4 * L by positivity)
    field_simp [hL_pos.ne'] at h3; linarith only [h3]
  -- Stage 1b: select good `φ` via `expVal_sum_c4Count_le_of_marginal` + Markov
  set N_0 : ℕ := Nat.floor ((97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
  set D_0 : ℕ := d * e * t + b_hi
  set d23 : ℝ := d16 ^ 4
  set Q_max : ℕ := Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23)
  have hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ) := by
    have hfl : (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) - 1 < (N_0 : ℝ) := Nat.sub_one_lt_floor _
    linarith only [hfl, hmt_ge_1000]
  have hN0_ub : (N_0 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) := Nat.floor_le (by positivity)
  have hN0_pos : (0 : ℝ) < (N_0 : ℝ) := by linarith only [hN0_lb, hmt_ge_1000]
  have hN0_pos_nat : 1 ≤ N_0 := Nat.le_floor (by
    have h1 : (1 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) := by linarith only [hmt_ge_1000]
    simpa only [Nat.cast_one] using h1)
  have hD0_lb : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (D_0 : ℝ) := by
    dsimp [D_0]; rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
    linarith only [Nat.cast_nonneg (α := ℝ) b_hi]
  have hD0_pos : (0 : ℝ) < (D_0 : ℝ) := lt_of_lt_of_le (mul_pos (mul_pos hd_pos he_pos_R) ht_pos) hD0_lb
  have hd23_pos : 0 < d23 := by dsimp [d23]; positivity
  have hbhi_pos_R : (0 : ℝ) < (b_hi : ℝ) := by exact_mod_cast hbhi_pos_nat
  let BbadFn (φ : Fin a → Fin n) : Finset (Fin b_hi) :=
    Finset.univ.filter fun w : Fin b_hi =>
      (N_0 : ℝ) / 100 < (((P_raw c H_bip eA eB φ w).filter fun p =>
        Q_max < c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p).card : ℝ)
  have hE_bad : expVal P (fun φ => ((BbadFn φ).card : ℝ)) ≤ (b_hi : ℝ) / (5 * d16) :=
    stage1b_E_bad_ab c hn ht H H_bip eA eB (a_core := a_core) (a_hi := a_hi)
      he_split he_pos hd hd_pos ht_pos he_pos_R hL_pos hL249 hL7 hL4_d hd16_1 hd16_6
      hm hm_div hm_pos_nat hmt_ge_1000 heA_inj hdegB_hi hsum_degB hbhi_d_le he_lb
      rfl rfl hN0_lb hN0_pos hN0_pos_nat hD0_lb hD0_pos hbhi_pos_R
  rcases exists_le_expVal P (fun φ => ((BbadFn φ).card : ℝ)) with ⟨φ, hφ_pos, hφ_bad⟩
  rcases seqProbCore_support_good c H H_bip eA hn ht
      (Nat.succ_le_of_lt (lt_of_lt_of_le (by unfold d0Nat; positivity) hd)) heA_inj hcore_le_hi hhi_le_a
      hcore_deg hA_core_edges (by convert hcore_eA)
      (fun w hw => by convert hdegB_A w hw)
      (fun i hi => by convert hA_lo_cond i hi)
      hsize_a hmt_n hcore_pot_eff ha_core_le_2e
      a (le_refl _) φ hφ_pos
    with ⟨hφ_inj, hφ_rain, _, hhi, hlo⟩
  have hnr_phi : ∀ w : Fin k, 100 * (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card ≤ m * t :=
    h100_nr φ hhi (fun i hi w' hw' => by
      have hw'' : w' ∈ H_bip.neighborFinset (eA i) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw'
      convert hlo i hi w' (by convert hw''))
  have hBbad_le : ((BbadFn φ).card : ℝ) ≤ (b_hi : ℝ) / (5 * d16) := hφ_bad.trans hE_bad
  exact stage2_to_5_ab c hn ht H H_bip A B B_hi B_lo eA eB φ (BbadFn φ) (usedC_A φ)
    hdisj hun hB_ind hbip_eq hB_disj hB_un hB_hi_sub hB_lo_sub hB_lo_deg_bip
    he_split he_pos hsum_B hB_le_e hd hd_pos ht_pos hL_pos hL249 hL7 hd16_pos hd16_1 hd16_6
    hm_div he_small hτ_le hdeA_1000 ha_1000 he_lb rfl hbhi_pos_nat hbhi_d_le
    heA_mem heA_inj heA_surj heB_mem heB_inj heB_surj hdegB_hi hsum_degB
    rfl rfl hN0_lb hN0_ub hN0_pos_nat hφ_inj hφ_rain (husedCA_le φ) (husedCA_def φ) hBbad_le
    (fun w hw => by
      by_contra hlt; push Not at hlt
      exact (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _, hlt⟩))
    hnr_phi

/-- **Master Almost-Bipartite Log-Saving Degeneracy Law (Tier A, ALL `t ≥ 1`):**
For ANY finite graph `H = (A ∪ B, E)` on `Fin k` without isolated vertices, where
`B` is an independent set with `Δ_H(B) ≤ d` (`d ≥ 2`), `H[A]` has `e_A = internalEdgeCount H A`
edges and admits a degeneracy ordering with backward degree `≤ d_A'`, and:
- `200000 * d_A' * e_A ≤ m`,
- `200000 * d * e_A ≤ m`,
- `2000 * d * e ≤ m * ln(d + 2)`,
every balanced `m`-coloring of `K_{mt+1}` contains a rainbow copy of `H`! -/
theorem hasRainbow_almostBipartite_core_degeneracy {n m t k d d_A' : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_ord : ∃ (eC : Fin (A.filter fun u => ∃ v ∈ A, H.Adj u v).card → Fin k),
      (∀ i, eC i ∈ A.filter fun u => ∃ v ∈ A, H.Adj u v) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d_A'))
    (hcore_pot : 200000 * d_A' * internalEdgeCount H A ≤ m)
    (hcore_d : 200000 * d * internalEdgeCount H A ≤ m)
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  set e : ℕ := H.edgeFinset.card
  set e_A : ℕ := internalEdgeCount H A
  set L : ℝ := Real.log ((d : ℝ) + 2)
  let H_bip : SimpleGraph (Fin k) := bipPart H A B
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < d + 2))
  have hk_pos : 1 ≤ k := by
    rcases Finset.card_pos.mp he_pos with ⟨ed, _⟩; exact Nat.lt_of_le_of_lt (Nat.zero_le _) ed.out.1.2
  have hbip_eq : ∀ u v : Fin k, H_bip.Adj u v ↔ H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := fun _ _ => Iff.rfl
  have he_split : e = e_A + H_bip.edgeFinset.card :=
    card_edgeFinset_eq_internal_add_bipPart H A B hdisj hun hB_ind
  have hsum_deg_AB := sum_deg_bipPart_AB H A B hdisj hun
  have hdegB_bip : ∀ w ∈ B, (H_bip.neighborFinset w).card = (H.neighborFinset w).card := fun w hw => by
    congr 1; ext u; rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset, hbip_eq]
    exact ⟨fun ⟨ha, _⟩ => ha, fun ha => ⟨ha, Or.inr ⟨hw, (mem_union.mp (hun.symm ▸ mem_univ u)).resolve_right (fun huB => hB_ind w hw u huB ha)⟩⟩⟩
  have hdegB_le : ∀ w ∈ B, (H_bip.neighborFinset w).card ≤ d := fun w hw => (hdegB_bip w hw).le.trans (hdegB w hw)
  have hsum_B : ∑ w ∈ B, (H_bip.neighborFinset w).card = H_bip.edgeFinset.card := hsum_deg_AB.2
  have hsum_A : ∑ u ∈ A, (H_bip.neighborFinset u).card = H_bip.edgeFinset.card := hsum_deg_AB.1
  have hA_le_2e : A.card ≤ 2 * e := by
    have h1 := H.sum_degrees_eq_twice_card_edges
    have h2 : A.card ≤ ∑ u ∈ A, H.degree u := by
      calc A.card = ∑ _u ∈ A, 1 := by simp
        _ ≤ ∑ u ∈ A, H.degree u := Finset.sum_le_sum fun u _ => by
            rcases hno_iso u with ⟨w, hw⟩; exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
    exact h2.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ A)).trans h1.le)
  have hB_le_e : B.card ≤ e := by
    have h1 : B.card ≤ ∑ w ∈ B, (H.neighborFinset w).card := by
      calc B.card = ∑ _w ∈ B, 1 := by simp
        _ ≤ ∑ w ∈ B, (H.neighborFinset w).card := Finset.sum_le_sum fun w _ => by
            rcases hno_iso w with ⟨u, hu⟩; exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu⟩
    have h2 : ∑ w ∈ B, (H.neighborFinset w).card = H_bip.edgeFinset.card := by
      rw [← hsum_B]; exact Finset.sum_congr rfl fun w hw => (hdegB_bip w hw).symm
    omega
  have hk_le_3e : k ≤ 3 * e := by
    have : A.card + B.card = k := by
      have := Finset.card_union_of_disjoint hdisj; rw [hun, Finset.card_univ, Fintype.card_fin] at this; exact this.symm
    omega
  let A_core : Finset (Fin k) := A.filter fun u => ∃ v ∈ A, H.Adj u v
  let A_ind : Finset (Fin k) := A.filter fun u => ¬ ∃ v ∈ A, H.Adj u v
  have hAc_disj : Disjoint A_core A_ind := Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hAc_un : A_core ∪ A_ind = A := by
    ext u; simp only [A_core, A_ind, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hu => by by_cases h : ∃ v ∈ A, H.Adj u v <;> simp [hu, h]⟩
  have hA_ind_no : ∀ u ∈ A_ind, ∀ v ∈ A, ¬ H.Adj u v := fun u hu v hv ha => (mem_filter.mp hu).2 ⟨v, hv, ha⟩
  have ha_core_le_2e : A_core.card ≤ 2 * e_A := by
    have heq : A_core = A.filter fun u => (A.filter (H.Adj u)).Nonempty := by
      refine Finset.filter_congr fun u _ => ?_
      simp [Finset.Nonempty, mem_filter]
    rw [heq]; exact card_coreVerts_le_twice_internal H A
  -- Pick the tighter of user's `d_A'` and universal `Nat.sqrt (2 * e_A)`!
  set d_eff : ℕ := min d_A' (Nat.sqrt (2 * e_A))
  have hcore_eff : ∃ (eC : Fin A_core.card → Fin k),
      (∀ i, eC i ∈ A_core) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d_eff) := by
    by_cases hle : d_A' ≤ Nat.sqrt (2 * e_A)
    · rcases hcore_ord with ⟨eC, hmC, hiC, hbdC⟩
      exact ⟨eC, hmC, hiC, fun i => (hbdC i).trans (by rw [show d_eff = d_A' from min_eq_left hle])⟩
    · have he_sub : internalEdgeCount H A_core ≤ e_A := by
        unfold internalEdgeCount
        refine Finset.card_le_card fun ed hed => ?_
        rcases mem_filter.mp hed with ⟨h1, h2⟩
        rcases ed with ⟨u, v⟩
        simp only [edgeInSet, Sym2.lift_mk, decide_eq_true_eq] at h2
        exact mem_filter.mpr ⟨h1, by simp [edgeInSet, (mem_filter.mp h2.1).1, (mem_filter.mp h2.2).1]⟩
      rcases exists_degeneracy_order_of_edges H A_core with ⟨eC, hmC, hiC, hbdC⟩
      have hmin : d_eff = Nat.sqrt (2 * e_A) := min_eq_right (Nat.le_of_not_le hle)
      exact ⟨eC, hmC, hiC, fun i => (hbdC i).trans (hmin ▸ Nat.sqrt_le_sqrt (by omega))⟩
  rcases hcore_eff with ⟨eC, heC_m, heC_i, heC_bd⟩
  have hcore_pot_eff : 200000 * d_eff * e_A ≤ m :=
    (Nat.mul_le_mul_right e_A (Nat.mul_le_mul_left 200000 (min_le_left _ _))).trans hcore_pot
  -- Wait: `d_eff ≤ Nat.sqrt (2 * e_A)` implies `d_eff^2 ≤ 2 * e_A`, and `hcore_ord` with `d_eff = d_A'` vs `min`:
  -- Wait: for the `d_eff = Nat.sqrt (2 * e_A)` case we only need `e_A` bound in case `B_hi.card ≤ τ ∧ τ < d_eff`,
  -- which uses `exists_degeneracy_order_of_edges` giving `2 * e_A ≥ d_eff * d_eff`!
  -- Stage 0a: `d < d0Nat`
  by_cases hd_small : d < d0Nat
  · have hA_pot_le : k ≤ 2 * e := by
      have h := H.sum_degrees_eq_twice_card_edges
      have h1 : k ≤ ∑ v : Fin k, H.degree v := by
        calc k = ∑ _v : Fin k, 1 := by simp
          _ ≤ ∑ v : Fin k, H.degree v := Finset.sum_le_sum fun v _ => by
              rcases hno_iso v with ⟨w, hw⟩; exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
      omega
    exact stage0a_ab_small_d c hn ht H A B A_core A_ind eC heC_m heC_i heC_bd
      hdisj hun hB_ind hAc_disj hAc_un hA_ind_no rfl hd hdegB he_pos hA_pot_le hcore_pot_eff hm hd_small
  -- `d0Nat ≤ d`
  push Not at hd_small
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd_small
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd_small
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  have hd16_1 : 1 ≤ d16 := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd_small
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith only [hL249] : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hm_div : 2000 * (d : ℝ) * (e : ℝ) / L ≤ (m : ℝ) := (div_le_iff₀ hL_pos).mpr hm
  have hm_pos_nat : 0 < m := by
    have : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_div
    exact_mod_cast this
  have hmt_n : m * t ≤ n := by omega
  have he_small : 1000 * (e : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have hL_le_d : L ≤ (d : ℝ) := hL_le_d16.trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
    have h1 : 1000 * (e : ℝ) ≤ 2000 * (d : ℝ) * (e : ℝ) / L := by rw [le_div_iff₀ hL_pos]; nlinarith only [hL_le_d, he_pos_R]
    exact (h1.trans hm_div).trans (le_mul_of_one_le_right (by linarith only [h1, he_pos_R, hm_div]) (by exact_mod_cast ht))
  have hmt_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
    linarith only [he_small, this]
  set τ : ℕ := Nat.floor ((d : ℝ) / (4 * L))
  have hτ_pos : 1 ≤ τ := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) / (4 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have h4_d16 : (4 : ℝ) ≤ d16 ^ 5 := ((by norm_num : (4 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans (le_self_pow₀ hd16_1 (by decide : 5 ≠ 0))
      calc (1 : ℝ) * (4 * L) = 4 * L := one_mul _
        _ ≤ d16 ^ 5 * d16 := mul_le_mul h4_d16 hL_le_d16 hL_pos.le (by positivity)
        _ = d16 ^ 6 := by ring
        _ ≤ (d : ℝ) := hd16_6
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  have hτ_le_dL : (τ : ℝ) ≤ (d : ℝ) / (4 * L) := Nat.floor_le (by positivity)
  let B_hi : Finset (Fin k) := B.filter fun w => τ < (H_bip.neighborFinset w).card
  let B_lo : Finset (Fin k) := B.filter fun w => (H_bip.neighborFinset w).card ≤ τ
  have hB_disj : Disjoint B_hi B_lo := Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hB_un : B_hi ∪ B_lo = B := by
    ext w; simp only [B_hi, B_lo, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hw => by
      by_cases h : τ < (H_bip.neighborFinset w).card
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, Nat.le_of_not_lt h⟩⟩
  have hB_lo_deg_bip : ∀ w ∈ B_lo, (H_bip.neighborFinset w).card ≤ τ := fun _ hw => (mem_filter.mp hw).2
  have hB_lo_deg_H : ∀ w ∈ B_lo, (H.neighborFinset w).card ≤ τ := fun w hw =>
    (hdegB_bip w (mem_filter.mp hw).1).symm.le.trans (mem_filter.mp hw).2
  -- Stage 0b: if `B_hi.card ≤ τ ∧ d_eff ≤ τ`, close directly via `hasRainbow_of_backDeg_6de`!
  by_cases h0b : B_hi.card ≤ τ ∧ d_eff ≤ τ
  · exact stage0b_ab_small_Bhi c hn ht H A B B_hi B_lo A_core A_ind eC heC_m heC_i heC_bd
      hdisj hun hB_ind hB_disj hB_un hAc_disj hAc_un hA_ind_no hB_lo_deg_H hno_iso
      hτ_pos hτ_le_dL hL_pos hk_pos hm h0b.1 h0b.2
  -- Enumerate `A = A_core ∪ A_hi_ind ∪ A_lo_ind` (so `H[A]` edges stay in `< a_core`!).
  let A_hi_ind : Finset (Fin k) := A_ind.filter fun u => m < (H_bip.neighborFinset u).card * (20000 * d ^ 2)
  let A_lo_ind : Finset (Fin k) := A_ind.filter fun u => (H_bip.neighborFinset u).card * (20000 * d ^ 2) ≤ m
  have hAhi_d : Disjoint A_hi_ind A_lo_ind := Finset.disjoint_left.mpr fun _ h1 h2 => Nat.not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hAhi_u : A_hi_ind ∪ A_lo_ind = A_ind := by
    ext u; simp only [A_hi_ind, A_lo_ind, mem_union, mem_filter]
    exact ⟨fun h => h.elim And.left And.left, fun hu => by
      by_cases h : m < (H_bip.neighborFinset u).card * (20000 * d ^ 2)
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, Nat.le_of_not_lt h⟩⟩
  let a : ℕ := A.card
  let a_core : ℕ := A_core.card
  let a_hi : ℕ := a_core + A_hi_ind.card
  have ha_split : a_core + A_hi_ind.card + A_lo_ind.card = a := by
    have h1 := Finset.card_union_of_disjoint hAc_disj
    have h2 := Finset.card_union_of_disjoint hAhi_d
    rw [hAhi_u] at h2; rw [hAc_un] at h1; omega
  let eqAh : Fin A_hi_ind.card ≃ {u // u ∈ A_hi_ind} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_hi_ind)).symm
  let eqAl : Fin A_lo_ind.card ≃ {u // u ∈ A_lo_ind} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_lo_ind)).symm
  let eA : Fin a → Fin k := fun i =>
    if h1 : i.val < a_core then eC ⟨i.val, h1⟩
    else if h2 : i.val < a_hi then (eqAh ⟨i.val - a_core, by omega⟩).1
    else (eqAl ⟨i.val - a_hi, by omega⟩).1
  have heA_mem : ∀ i : Fin a, eA i ∈ A := fun i => by
    dsimp only [eA]
    by_cases h1 : i.val < a_core
    · rw [dif_pos h1]; exact Finset.mem_of_subset (by rw [← hAc_un]; exact Finset.subset_union_left) (heC_m _)
    · rw [dif_neg h1]
      by_cases h2 : i.val < a_hi
      · rw [dif_pos h2]; exact Finset.mem_of_subset (by rw [← hAc_un]; exact Finset.subset_union_right) (mem_filter.mp (eqAh _).2).1
      · rw [dif_neg h2]; exact Finset.mem_of_subset (by rw [← hAc_un]; exact Finset.subset_union_right) (mem_filter.mp (eqAl _).2).1
  have heA_inj : Function.Injective eA := by
    intro i j hij; dsimp [eA] at hij
    by_cases hi1 : i.val < a_core <;> by_cases hj1 : j.val < a_core
    · simp only [dif_pos hi1, dif_pos hj1] at hij; exact Fin.ext (by simpa using congrArg Fin.val (heC_i hij))
    · simp only [dif_pos hi1, dif_neg hj1] at hij
      split_ifs at hij with hj2
      · exact absurd (mem_filter.mp (eqAh _).2).1 (Finset.disjoint_left.mp hAc_disj (hij ▸ heC_m _))
      · exact absurd (mem_filter.mp (eqAl _).2).1 (Finset.disjoint_left.mp hAc_disj (hij ▸ heC_m _))
    · simp only [dif_neg hi1, dif_pos hj1] at hij
      split_ifs at hij with hi2
      · exact absurd (mem_filter.mp (eqAh _).2).1 (Finset.disjoint_left.mp hAc_disj (hij.symm ▸ heC_m _))
      · exact absurd (mem_filter.mp (eqAl _).2).1 (Finset.disjoint_left.mp hAc_disj (hij.symm ▸ heC_m _))
    · simp only [dif_neg hi1, dif_neg hj1] at hij
      by_cases hi2 : i.val < a_hi <;> by_cases hj2 : j.val < a_hi
      · simp only [dif_pos hi2, dif_pos hj2] at hij
        have := congrArg Fin.val (eqAh.injective (Subtype.ext hij)); exact Fin.ext (by dsimp at this; omega)
      · simp only [dif_pos hi2, dif_neg hj2] at hij
        exact absurd (hij ▸ (eqAl _).2) (Finset.disjoint_left.mp hAhi_d (eqAh _).2)
      · simp only [dif_neg hi2, dif_pos hj2] at hij
        exact absurd (hij.symm ▸ (eqAl _).2) (Finset.disjoint_left.mp hAhi_d (eqAh _).2)
      · simp only [dif_neg hi2, dif_neg hj2] at hij
        have := congrArg Fin.val (eqAl.injective (Subtype.ext hij)); exact Fin.ext (by dsimp at this; omega)
  have heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x := by
    intro x hx; rcases mem_union.mp (hAc_un.symm ▸ hx) with hxC | hxI
    · have hex : ∃ i : Fin a_core, eC i = x := by
        have hcard_eq : ((Finset.univ : Finset (Fin a_core)).image eC).card = a_core := by
          simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_image_of_injective (s := Finset.univ) heC_i
        have hsub : Finset.univ.image eC ⊆ A_core := Finset.image_subset_iff.mpr fun i _ => heC_m i
        have heq_set : Finset.univ.image eC = A_core := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        rcases Finset.mem_image.mp (heq_set.symm ▸ hxC) with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
      rcases hex with ⟨i, rfl⟩; refine ⟨⟨i.val, by omega⟩, by simp [eA, i.2]⟩
    · rcases mem_union.mp (hAhi_u.symm ▸ hxI) with hxH | hxL
      · let j := eqAh.symm ⟨x, hxH⟩
        refine ⟨⟨a_core + j.val, by omega⟩, ?_⟩
        dsimp [eA]; rw [dif_neg (by omega), dif_pos (by omega)]
        rw [show (⟨a_core + j.val - a_core, by omega⟩ : Fin A_hi_ind.card) = j from Fin.ext (by dsimp; omega)]
        exact congrArg Subtype.val (eqAh.apply_symm_apply ⟨x, hxH⟩)
      · let j := eqAl.symm ⟨x, hxL⟩
        refine ⟨⟨a_hi + j.val, by omega⟩, ?_⟩
        dsimp [eA]; rw [dif_neg (by omega), dif_neg (by omega)]
        rw [show (⟨a_hi + j.val - a_hi, by omega⟩ : Fin A_lo_ind.card) = j from Fin.ext (by dsimp; omega)]
        exact congrArg Subtype.val (eqAl.apply_symm_apply ⟨x, hxL⟩)
  have hcore_deg : ∀ r : ℕ, (hr : r < a_core) → (coreBack H eA r (by omega)).card ≤ d_eff := fun r hr => by
    unfold coreBack
    refine (Finset.card_le_card_of_injOn (t := Finset.univ.filter fun j : Fin a_core => j.val < r ∧ H.Adj (eC j) (eC ⟨r, hr⟩))
      (fun j : Fin r => (⟨j.1, lt_trans j.2 hr⟩ : Fin a_core))
      (fun j hj => by
        rw [Finset.mem_coe] at hj ⊢
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have h1 : eA ⟨j.1, by omega⟩ = eC ⟨j.1, lt_trans j.2 hr⟩ := by simp [eA, lt_trans j.2 hr]
        have h2 : eA ⟨r, by omega⟩ = eC ⟨r, hr⟩ := by simp [eA, hr]
        exact ⟨j.2, by rwa [h1, h2] at hj⟩)
      (fun _ _ _ _ h => Fin.ext (congrArg (fun x : Fin a_core => x.val) h))).trans (heC_bd ⟨r, hr⟩)
  have hA_core_edges : ∀ i j : Fin a, H.Adj (eA i) (eA j) → i.val < a_core ∧ j.val < a_core := by
    intro i j ha; constructor
    · by_contra hnot
      have hiI : eA i ∈ A_ind := by
        dsimp [eA]; rw [dif_neg hnot]; split_ifs
        · exact (mem_filter.mp (eqAh _).2).1
        · exact (mem_filter.mp (eqAl _).2).1
      exact hA_ind_no _ hiI _ (heA_mem j) ha
    · by_contra hnot
      have hjI : eA j ∈ A_ind := by
        dsimp [eA]; rw [dif_neg hnot]; split_ifs
        · exact (mem_filter.mp (eqAh _).2).1
        · exact (mem_filter.mp (eqAl _).2).1
      exact hA_ind_no _ hjI _ (heA_mem i) ha.symm
  have hcore_eA : (Finset.univ.filter fun p : Fin a × Fin a => p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).card ≤ e_A := by
    change _ ≤ internalEdgeCount H A; unfold internalEdgeCount
    refine Finset.card_le_card_of_injOn (fun p => s(eA p.1, eA p.2))
      (fun p hp => by
        rcases mem_filter.mp hp with ⟨_, _, ha⟩
        exact Finset.mem_coe.mpr (mem_filter.mpr
          ⟨(SimpleGraph.mem_edgeFinset (G := H)).mpr ha, by simp [edgeInSet, heA_mem p.1, heA_mem p.2]⟩))
      (fun p hp q hq heq => by
        have hltp : p.1.val < p.2.val := (mem_filter.mp hp).2.1
        have hltq : q.1.val < q.2.val := (mem_filter.mp hq).2.1
        rcases Sym2.eq_iff.mp heq with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext (heA_inj e1) (heA_inj e2)
        · have := heA_inj e1; have := heA_inj e2; omega)
  have hdegB_A : ∀ w : Fin k, (∃ j : Fin a, H_bip.Adj (eA j) w) → (H_bip.neighborFinset w).card ≤ d := by
    rintro w ⟨j, hj⟩
    have hwB : w ∈ B := (hj.2.resolve_right fun h => Finset.disjoint_left.mp hdisj (heA_mem j) h.1).2
    exact hdegB_le w hwB
  have hA_lo_cond : ∀ i : Fin a, a_hi ≤ i.val → (H_bip.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m := fun i hi => by
    have heq : eA i = (eqAl ⟨i.val - a_hi, by omega⟩).1 := by
      dsimp only [eA]; rw [dif_neg (by omega), dif_neg (by omega)]
    rw [heq]; exact (mem_filter.mp (eqAl _).2).2
  have ha_1000 : 500 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have h1 : (a : ℝ) ≤ 2 * (e : ℝ) := by exact_mod_cast hA_le_2e
    linarith only [h1, he_small]
  have hsize_a : 200 * a ≤ n := by
    have h1 : (200 : ℝ) * (a : ℝ) ≤ (m : ℝ) * (t : ℝ) := by linarith only [ha_1000]
    have h2 : 200 * a ≤ m * t := by exact_mod_cast h1
    omega
  have hhi_le_a : a_hi ≤ a := by omega
  have hcore_le_hi : a_core ≤ a_hi := by omega
  have he_lb : (d : ℝ) ^ 2 / (32 * L ^ 2) ≤ (e : ℝ) := by
    rcases not_and_or.mp h0b with hBh_gt | hdE_gt
    · have hBh_lt : τ < B_hi.card := Nat.lt_of_not_le hBh_gt
      have hsum_lb : B_hi.card * (τ + 1) ≤ H_bip.edgeFinset.card := by
        calc B_hi.card * (τ + 1) = ∑ _w ∈ B_hi, (τ + 1) := by simp
          _ ≤ ∑ w ∈ B_hi, (H_bip.neighborFinset w).card := Finset.sum_le_sum fun w hw => (mem_filter.mp hw).2
          _ ≤ ∑ w ∈ B, (H_bip.neighborFinset w).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = H_bip.edgeFinset.card := hsum_B
      have hbip_le_e : H_bip.edgeFinset.card ≤ e := by rw [he_split]; exact Nat.le_add_left _ _
      have hsq_n : (τ + 1) * (τ + 1) ≤ e :=
        (Nat.mul_le_mul (Nat.succ_le_of_lt hBh_lt) le_rfl).trans (hsum_lb.trans hbip_le_e)
      have hτ_gt : (d : ℝ) / (4 * L) < (τ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hsq_R : ((d : ℝ) / (4 * L)) ^ 2 ≤ (e : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hτ_gt.le 2).trans (by
          rw [sq]; exact_mod_cast hsq_n)
      calc (d : ℝ) ^ 2 / (32 * L ^ 2) ≤ (d : ℝ) ^ 2 / (16 * L ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith only [sq_nonneg L])
        _ = ((d : ℝ) / (4 * L)) ^ 2 := by ring
        _ ≤ (e : ℝ) := hsq_R
    · have hdE_lt : τ < d_eff := Nat.lt_of_not_le hdE_gt
      have hdE_le_sq : d_eff * d_eff ≤ 2 * e_A := by
        have hle_s : d_eff ≤ Nat.sqrt (2 * e_A) := min_le_right _ _
        exact (Nat.mul_le_mul hle_s hle_s).trans (Nat.sqrt_le (2 * e_A))
      have hτ_gt : (d : ℝ) / (4 * L) < (d_eff : ℝ) :=
        (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hdE_lt)
      have hsq_R : ((d : ℝ) / (4 * L)) ^ 2 ≤ 2 * (e : ℝ) :=
        (pow_le_pow_left₀ (by positivity) hτ_gt.le 2).trans (by
          have : d_eff * d_eff ≤ 2 * e := hdE_le_sq.trans (by omega)
          rw [sq]; exact_mod_cast this)
      have h1 : (d : ℝ) ^ 2 / (16 * L ^ 2) ≤ 2 * (e : ℝ) := by
        calc (d : ℝ) ^ 2 / (16 * L ^ 2) = ((d : ℝ) / (4 * L)) ^ 2 := by ring
          _ ≤ 2 * (e : ℝ) := hsq_R
      have h2 : (d : ℝ) ^ 2 / (32 * L ^ 2) = ((d : ℝ) ^ 2 / (16 * L ^ 2)) / 2 := by ring
      linarith only [h1, h2]
  have hm_lb : 2000 * (d : ℝ) ^ 3 / (32 * L ^ 3) ≤ (m : ℝ) := by
    calc 2000 * (d : ℝ) ^ 3 / (32 * L ^ 3)
        = 2000 * (d : ℝ) * ((d : ℝ) ^ 2 / (32 * L ^ 2)) / L := by ring
      _ ≤ 2000 * (d : ℝ) * (e : ℝ) / L := div_le_div_of_nonneg_right (by nlinarith only [hd_pos, he_lb]) hL_pos.le
      _ ≤ (m : ℝ) := hm_div
  have hL4_d : (10 ^ 9 : ℝ) * L ^ 4 ≤ (d : ℝ) := stage1b_L4_le_d hd_small
  have h100_nr : ∀ φ : Fin a → Fin n,
      (∀ i : Fin a, i.val < a_hi → ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val < i.val), same c (φ j) (φ i) ≤ 200 * a_hi * t) →
      (∀ i : Fin a, a_hi ≤ i.val → ∀ w : Fin k, H_bip.Adj (eA i) w →
        200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin a => j.val < i.val ∧ H_bip.Adj (eA j) w), same c (φ j) (φ i) ≤ m * t) →
      ∀ w : Fin k, 100 * (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card ≤ m * t := by
    intro φ hhi hlo w
    have hnr := nonrainSet_sdiff_card_le c H_bip eA φ (by omega : 1 ≤ d) heA_inj
      (fun w' hw' => by convert hdegB_A w' hw') hhi
      (fun i hi w' hw' => by convert hlo i hi w' ((SimpleGraph.mem_neighborFinset _ _ _).mp (by convert hw'))) w
    have hAhi_ind_le : (A_hi_ind.card : ℝ) ≤ 10 * (d : ℝ) * L := by
      have h1 : A_hi_ind.card * m ≤ 20000 * d ^ 2 * e := by
        calc A_hi_ind.card * m = ∑ _u ∈ A_hi_ind, m := by simp
          _ ≤ ∑ u ∈ A_hi_ind, (H_bip.neighborFinset u).card * (20000 * d ^ 2) :=
              Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2.le
          _ = (∑ u ∈ A_hi_ind, (H_bip.neighborFinset u).card) * (20000 * d ^ 2) := (Finset.sum_mul _ _ _).symm
          _ ≤ H_bip.edgeFinset.card * (20000 * d ^ 2) := by
              rw [← hsum_A]; exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset fun u hu => hAc_un ▸ mem_union_right _ (mem_filter.mp hu).1)
          _ ≤ e * (20000 * d ^ 2) := Nat.mul_le_mul_right _ (by omega)
          _ = 20000 * d ^ 2 * e := by ring
      have h1R : (A_hi_ind.card : ℝ) * (m : ℝ) ≤ 20000 * (d : ℝ) ^ 2 * (e : ℝ) := by exact_mod_cast h1
      have h2 : (A_hi_ind.card : ℝ) * (2000 * (d : ℝ) * (e : ℝ)) ≤ 20000 * (d : ℝ) ^ 2 * (e : ℝ) * L :=
        calc _ ≤ (A_hi_ind.card : ℝ) * ((m : ℝ) * L) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
          _ = ((A_hi_ind.card : ℝ) * (m : ℝ)) * L := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right h1R hL_pos.le
      have h3 : 2000 * (A_hi_ind.card : ℝ) ≤ 20000 * (d : ℝ) * L :=
        le_of_mul_le_mul_right (by linarith only [h2]) (mul_pos hd_pos he_pos_R)
      linarith only [h3]
    have h40k_m : 40000 * d * a_hi ≤ m := by
      have hcore_part : 40000 * d * a_core ≤ 80000 * d * e_A := by
        calc 40000 * d * a_core ≤ 40000 * d * (2 * e_A) := Nat.mul_le_mul_left _ ha_core_le_2e
          _ = 80000 * d * e_A := by ring
      have hind_part_R : 40000 * (d : ℝ) * (A_hi_ind.card : ℝ) ≤ (m : ℝ) / 2 := by
        have h1 : 40000 * (d : ℝ) * (A_hi_ind.card : ℝ) ≤ 400000 * L * (d : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hAhi_ind_le (show 0 ≤ 40000 * (d : ℝ) by positivity)
          linarith only [this]
        have h2 : 400000 * L * (d : ℝ) ^ 2 ≤ (2000 * (d : ℝ) ^ 3 / (32 * L ^ 3)) / 2 := by
          have hmul : 400000 * 64 * L ^ 4 ≤ 2000 * (d : ℝ) := by linarith only [hL4_d]
          have hstep := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (d : ℝ) ^ 2 / (64 * L ^ 3) by positivity)
          have hl : 400000 * 64 * L ^ 4 * ((d : ℝ) ^ 2 / (64 * L ^ 3)) = 400000 * L * (d : ℝ) ^ 2 := by
            field_simp [hL_pos.ne']
          have hr : 2000 * (d : ℝ) * ((d : ℝ) ^ 2 / (64 * L ^ 3)) = (2000 * (d : ℝ) ^ 3 / (32 * L ^ 3)) / 2 := by ring
          linarith only [hstep, hl, hr]
        linarith only [h1, h2, hm_lb]
      have hcore_part_R : 40000 * (d : ℝ) * (a_core : ℝ) ≤ (m : ℝ) / 2 := by
        have h1 : (40000 : ℝ) * (d : ℝ) * (a_core : ℝ) ≤ 80000 * (d : ℝ) * (e_A : ℝ) := by exact_mod_cast hcore_part
        have h2 : (200000 : ℝ) * (d : ℝ) * (e_A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcore_d
        linarith only [h1, h2]
      have htot_R : (40000 : ℝ) * (d : ℝ) * (a_hi : ℝ) ≤ (m : ℝ) := by
        have hahi_R : (a_hi : ℝ) = (a_core : ℝ) + (A_hi_ind.card : ℝ) := by exact_mod_cast (rfl : a_hi = a_core + A_hi_ind.card)
        rw [hahi_R]; linarith only [hcore_part_R, hind_part_R]
      exact_mod_cast htot_R
    have h40k_n : 40000 * d * a_hi * t ≤ m * t := Nat.mul_le_mul_right t h40k_m
    omega
  let P := seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn a (le_refl _)
  let usedC_A (φ : Fin a → Fin n) : Finset (Fin m) :=
    (Finset.univ.filter fun p : Fin a × Fin a => p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).image
      fun p => c.color (φ p.1) (φ p.2)
  have husedCA_le : ∀ φ, (usedC_A φ).card ≤ e_A := fun φ => Finset.card_image_le.trans hcore_eA
  have husedCA_def : ∀ φ (i j : Fin a), i.val < j.val → H.Adj (eA i) (eA j) → c.color (φ i) (φ j) ∈ usedC_A φ :=
    fun φ i j hlt ha => Finset.mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨mem_univ _, hlt, ha⟩, rfl⟩
  have hdeA_1000 : (d : ℝ) * (e_A : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 200000 := by
    have h1 : (200000 : ℝ) * (d : ℝ) * (e_A : ℝ) ≤ (m : ℝ) := by exact_mod_cast hcore_d
    have h2 := mul_le_mul_of_nonneg_right h1 ht_pos.le
    linarith only [h2]
  have hτ_le : (τ : ℝ) * (e : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 8000 := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτ_le_dL he_pos_R.le) ht_pos.le
    have h2 := mul_le_mul_of_nonneg_right hm_div ht_pos.le
    have heq : ((d : ℝ) / (4 * L)) * (e : ℝ) * (t : ℝ) = (2000 * (d : ℝ) * (e : ℝ) / L * (t : ℝ)) / 8000 := by ring
    linarith only [h1, h2, heq]
  -- Case 1: `B_hi = ∅` -> embed `A` via `seqProbCore`, then all of `B = B_lo` greedily!
  by_cases hBh_empty : B_hi = ∅
  · rcases exists_le_expVal P (fun _ => (0 : ℝ)) with ⟨φ, hφ_pos, _⟩
    rcases seqProbCore_support_good c H H_bip eA hn ht
      (by omega) heA_inj hcore_le_hi hhi_le_a
        hcore_deg hA_core_edges (by convert hcore_eA)
        (fun w hw => by convert hdegB_A w hw)
        (fun i hi => by convert hA_lo_cond i hi)
        hsize_a hmt_n hcore_pot_eff ha_core_le_2e
        a (le_refl _) φ hφ_pos
      with ⟨hφ_inj, hφ_rain, _, hhi, hlo⟩
    have hBlo_eq_B : B_lo = B := by rw [← hB_un, hBh_empty, Finset.empty_union]
    have hBlo_colCap : (usedC_A φ).card + ∑ z ∈ B_lo, (H_bip.neighborFinset z).card ≤ e := by
      have h1 := husedCA_le φ
      have h2 : ∑ z ∈ B_lo, (H_bip.neighborFinset z).card = H_bip.edgeFinset.card := by
        rw [hBlo_eq_B]; exact hsum_B
      omega
    have hBlo_fit : ∀ w ∈ B_lo,
        ((∅ : Finset (Fin n)) ∪ Finset.univ.image φ).card + B_lo.card +
        (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by
      intro w _
      have him : (Finset.univ.image φ).card ≤ a := Finset.card_image_le.trans (by simp)
      have hnrR : 100 * ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        exact_mod_cast h100_nr φ hhi (fun i hi w' hw' => by
          have hw'' : w' ∈ H_bip.neighborFinset (eA i) := (SimpleGraph.mem_neighborFinset _ _ _).mpr hw'
          convert hlo i hi w' (by convert hw'')) w
      have hBR : (B_lo.card : ℝ) ≤ (e : ℝ) := by rw [hBlo_eq_B]; exact_mod_cast hB_le_e
      have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have hR : (a : ℝ) + (B_lo.card : ℝ) + ((nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card : ℝ) +
          (τ : ℝ) * (e : ℝ) * (t : ℝ) < (n : ℝ) := by
        linarith only [ha_1000, hBR, he_small, hnrR, hτ_le, hnR, hmt_ge_1000]
      have hN : a + B_lo.card + (nonrainSet c H_bip eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by
        exact_mod_cast hR
      simp only [Finset.empty_union]; omega
    rcases greedy_embed_bip_ab (by omega) c H_bip A eA heA_inj φ B_lo
        (hdisj.symm.mono_left (Finset.filter_subset _ _))
        (fun w hw x hx => (hx.2.resolve_left fun h => Finset.disjoint_right.mp hdisj (mem_filter.mp hw).1 h.1).2)
        τ e (fun w hw => by convert hB_lo_deg_bip w hw) ∅ (usedC_A φ) (by convert hBlo_colCap) hBlo_fit
      with ⟨f_lo, hf_lo_av, _, hf_lo_inj, hf_lo_uc, hf_lo_rain⟩
    exact assemble_ab_rainbow c H H_bip A B B_hi B_lo eA Fin.elim0 φ ∅ ∅
      (fun _ => ⟨0, by omega⟩) f_lo Fin.elim0 (usedC_A φ)
      hdisj hun hB_ind hbip_eq hB_disj hB_un (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      heA_mem heA_inj heA_surj (fun i => i.elim0) (fun i => i.elim0)
      (fun x hx => by simp [hBh_empty] at hx) hφ_inj
      (fun i1 j1 i2 j2 h1 h2 ha1 ha2 hc => hφ_rain i1 j1 i2 j2 h1 h2 ha1 ha2 hc)
      (husedCA_def φ) (by ext i; exact i.elim0)
      (by simp) (by simp) (by simp) (by simp)
      (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
      (fun w hw => by simpa using hf_lo_av w hw) hf_lo_inj
      hf_lo_uc (by simp) (by simp) hf_lo_rain
  -- Case 2: `B_hi.Nonempty` (`1 ≤ b_hi`) -> full Stages 1b, 2, 3, 4, 5!
  exact stage1b_to_5_ab c hn ht H H_bip A B B_hi B_lo eA
    hdisj hun hB_ind hbip_eq hB_disj hB_un (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    (fun _ hw => (mem_filter.mp hw).2) hB_lo_deg_bip
    he_split he_pos hdegB_le hsum_B hB_le_e
    hd_small hd_pos ht_pos he_pos_R hL_pos hL249 hL7 hL4_d hd16_pos hd16_1 hd16_6
    hm hm_div hm_pos_nat hmt_n he_small hmt_ge_1000 hτ_pos rfl hτ_le hdeA_1000
    heA_mem heA_inj heA_surj hcore_le_hi hhi_le_a hcore_deg hA_core_edges hcore_eA
    hdegB_A hA_lo_cond ha_1000 hsize_a hcore_pot_eff ha_core_le_2e he_lb h0b hBh_empty h100_nr

/-- Direct `FormalConjectures` bridge for `hasRainbow_almostBipartite_core_degeneracy`. -/
theorem fc_hasRainbow_almostBipartite_core_degeneracy {m t k d d_A' : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_ord : ∃ (eC : Fin (A.filter fun u => ∃ v ∈ A, H.Adj u v).card → Fin k),
      (∀ i, eC i ∈ A.filter fun u => ∃ v ∈ A, H.Adj u v) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d_A'))
    (hcore_pot : 200000 * d_A' * internalEdgeCount H A ≤ m)
    (hcore_d : 200000 * d * internalEdgeCount H A ≤ m)
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have : (0 : ℝ) < 2000 * (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
    linarith only [hm, this]
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal H).mp
    (hasRainbow_almostBipartite_core_degeneracy (balancedColoringOfFC hm_pos rfl C hbal) rfl ht
      H A B hdisj hun hB_ind hno_iso hd hdegB he_pos hcore_ord hcore_pot hcore_d hm)

/-- **D-Degenerate Almost-Bipartite Log-Saving Law (Tier A, ALL `t ≥ 1`):**
When the core `H[A]` has degeneracy `≤ d` and `100 * e(H[A]) * ln(d + 2) ≤ e(H)`,
the **exact same** `2000 * d * e ≤ m * ln(d + 2)` condition forces a rainbow copy of `H`! -/
theorem hasRainbow_dDegenerate_almostBipartite_log {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_ord : ∃ (eC : Fin (A.filter fun u => ∃ v ∈ A, H.Adj u v).card → Fin k),
      (∀ i, eC i ∈ A.filter fun u => ∃ v ∈ A, H.Adj u v) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d))
    (heA_small : (100 : ℝ) * (internalEdgeCount H A : ℝ) * Real.log ((d : ℝ) + 2) ≤ (H.edgeFinset.card : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  have hL_pos : 0 < Real.log ((d : ℝ) + 2) := Real.log_pos (by exact_mod_cast (by omega : 1 < d + 2))
  have hcore_pot : 200000 * d * internalEdgeCount H A ≤ m := by
    have h1 : (200000 : ℝ) * (d : ℝ) * (internalEdgeCount H A : ℝ) * Real.log ((d : ℝ) + 2) ≤
        (m : ℝ) * Real.log ((d : ℝ) + 2) := by
      have := mul_le_mul_of_nonneg_left heA_small (show (0 : ℝ) ≤ 2000 * (d : ℝ) by positivity)
      linarith only [this, hm]
    exact_mod_cast le_of_mul_le_mul_right h1 hL_pos
  have hcore_d : 200000 * d * internalEdgeCount H A ≤ m := hcore_pot
  exact hasRainbow_almostBipartite_core_degeneracy c hn ht H A B hdisj hun hB_ind hno_iso hd hdegB he_pos
    hcore_ord hcore_pot hcore_d hm

/-- Direct `FormalConjectures` bridge for `hasRainbow_dDegenerate_almostBipartite_log`. -/
theorem fc_hasRainbow_dDegenerate_almostBipartite_log {m t k d : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_ord : ∃ (eC : Fin (A.filter fun u => ∃ v ∈ A, H.Adj u v).card → Fin k),
      (∀ i, eC i ∈ A.filter fun u => ∃ v ∈ A, H.Adj u v) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d))
    (heA_small : (100 : ℝ) * (internalEdgeCount H A : ℝ) * Real.log ((d : ℝ) + 2) ≤ (H.edgeFinset.card : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have : (0 : ℝ) < 2000 * (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
    linarith only [hm, this]
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal H).mp
    (hasRainbow_dDegenerate_almostBipartite_log (balancedColoringOfFC hm_pos rfl C hbal) rfl ht
      H A B hdisj hun hB_ind hno_iso hd hdegB he_pos hcore_ord heA_small hm)

/-- **Unconditional Core-Degeneracy-Free Almost-Bipartite Law (Tier A, ALL `t ≥ 1`):**
Uses `exists_degeneracy_order_of_edges` (`d_A' ≤ Nat.sqrt (2 * e_A)`), so NO ordering
hypothesis on `H[A]` is needed at all! -/
theorem hasRainbow_almostBipartite_unconditional_core {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_pot : 200000 * Nat.sqrt (2 * internalEdgeCount H A) * internalEdgeCount H A ≤ m)
    (hcore_d : 200000 * d * internalEdgeCount H A ≤ m)
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  let A_core := A.filter fun u => ∃ v ∈ A, H.Adj u v
  have he_sub : internalEdgeCount H A_core ≤ internalEdgeCount H A := by
    unfold internalEdgeCount
    refine Finset.card_le_card fun ed hed => ?_
    rcases mem_filter.mp hed with ⟨h1, h2⟩
    rcases ed with ⟨u, v⟩
    simp only [edgeInSet, Sym2.lift_mk, decide_eq_true_eq] at h2
    exact mem_filter.mpr ⟨h1, by simp [edgeInSet, (mem_filter.mp h2.1).1, (mem_filter.mp h2.2).1]⟩
  rcases exists_degeneracy_order_of_edges H A_core with ⟨eC, hmC, hiC, hbdC⟩
  have hord : ∃ (eC : Fin A_core.card → Fin k),
      (∀ i, eC i ∈ A_core) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤
        Nat.sqrt (2 * internalEdgeCount H A)) :=
    ⟨eC, hmC, hiC, fun i => (hbdC i).trans (Nat.sqrt_le_sqrt (by omega))⟩
  exact hasRainbow_almostBipartite_core_degeneracy c hn ht H A B hdisj hun hB_ind hno_iso hd hdegB he_pos
    hord hcore_pot hcore_d hm

/-- Direct `FormalConjectures` bridge for `hasRainbow_almostBipartite_unconditional_core`. -/
theorem fc_hasRainbow_almostBipartite_unconditional_core {m t k d : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hcore_pot : 200000 * Nat.sqrt (2 * internalEdgeCount H A) * internalEdgeCount H A ≤ m)
    (hcore_d : 200000 * d * internalEdgeCount H A ≤ m)
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have : (0 : ℝ) < 2000 * (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
    linarith only [hm, this]
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal H).mp
    (hasRainbow_almostBipartite_unconditional_core (balancedColoringOfFC hm_pos rfl C hbal) rfl ht
      H A B hdisj hun hB_ind hno_iso hd hdegB he_pos hcore_pot hcore_d hm)

/-- **`r`-Partite Almost-Bipartite Log-Saving Law (Tier A, ALL `t ≥ 1`, arbitrary `χ ≥ 2`):**
For any proper `r`-coloring `col : Fin k → Fin r` (`r ≥ 2`) with independent class
`B = col⁻¹(last)` and `A = col⁻¹(≠ last)` satisfying `Δ_H(B) ≤ d`, `Δ_{H[A]}(A) ≤ d`
(arbitrary degree from `A` into `B` allowed!), and `100 * e(H[A]) * ln(d + 2) ≤ e(H)`,
`2000 * d * e ≤ m * ln(d + 2)` forces a rainbow copy of `H`! -/
theorem hasRainbow_kPartite_almostBipartite_log {n m t k d r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hr : 2 ≤ r) (col : Fin k → Fin r)
    (hproper : ∀ u v : Fin k, H.Adj u v → col u ≠ col v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w : Fin k, col w = ⟨r - 1, by omega⟩ → (H.neighborFinset w).card ≤ d)
    (hdegA_int : ∀ u : Fin k, col u ≠ ⟨r - 1, by omega⟩ →
      ((Finset.univ.filter fun v : Fin k => col v ≠ ⟨r - 1, by omega⟩ ∧ H.Adj u v)).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (heA_small : (100 : ℝ) * (internalEdgeCount H (Finset.univ.filter fun v => col v ≠ ⟨r - 1, by omega⟩) : ℝ) *
      Real.log ((d : ℝ) + 2) ≤ (H.edgeFinset.card : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  let A : Finset (Fin k) := Finset.univ.filter fun v => col v ≠ ⟨r - 1, by omega⟩
  let B : Finset (Fin k) := Finset.univ.filter fun v => col v = ⟨r - 1, by omega⟩
  have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
  have hun : A ∪ B = Finset.univ := by
    ext v; simp only [A, B, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ne_or_eq _ _
  have hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v := fun u hu v hv ha =>
    hproper u v ha ((mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm)
  let A_core := A.filter fun u => ∃ v ∈ A, H.Adj u v
  let eqC : Fin A_core.card ≃ {u // u ∈ A_core} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_core)).symm
  have hord : ∃ (eC : Fin A_core.card → Fin k),
      (∀ i, eC i ∈ A_core) ∧ Function.Injective eC ∧
      (∀ i, (Finset.univ.filter fun j => j.val < i.val ∧ H.Adj (eC j) (eC i)).card ≤ d) := by
    refine ⟨fun i => (eqC i).1, fun i => (eqC i).2, fun _ _ h => eqC.injective (Subtype.ext h), fun i => ?_⟩
    have hiA : (eqC i).1 ∈ A := (mem_filter.mp (eqC i).2).1
    refine (Finset.card_le_card_of_injOn (fun j => (eqC j).1)
      (fun j hj => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp (eqC j).2).1).2,
        (mem_filter.mp hj).2.2.symm⟩)
      (fun _ _ _ _ h => eqC.injective (Subtype.ext h))).trans (hdegA_int _ (mem_filter.mp hiA).2)
  exact hasRainbow_dDegenerate_almostBipartite_log c hn ht H A B hdisj hun hB_ind hno_iso hd
    (fun w hw => hdegB w (mem_filter.mp hw).2) he_pos hord heA_small hm

/-- Direct `FormalConjectures` bridge for `hasRainbow_kPartite_almostBipartite_log`. -/
theorem fc_hasRainbow_kPartite_almostBipartite_log {m t k d r : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hr : 2 ≤ r) (col : Fin k → Fin r)
    (hproper : ∀ u v : Fin k, H.Adj u v → col u ≠ col v)
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w : Fin k, col w = ⟨r - 1, by omega⟩ → (H.neighborFinset w).card ≤ d)
    (hdegA_int : ∀ u : Fin k, col u ≠ ⟨r - 1, by omega⟩ →
      ((Finset.univ.filter fun v : Fin k => col v ≠ ⟨r - 1, by omega⟩ ∧ H.Adj u v)).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (heA_small : (100 : ℝ) * (internalEdgeCount H (Finset.univ.filter fun v => col v ≠ ⟨r - 1, by omega⟩) : ℝ) *
      Real.log ((d : ℝ) + 2) ≤ (H.edgeFinset.card : ℝ))
    (hm : (2000 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have : (0 : ℝ) < 2000 * (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
    linarith only [hm, this]
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal H).mp
    (hasRainbow_kPartite_almostBipartite_log (balancedColoringOfFC hm_pos rfl C hbal) rfl ht
      H hr col hproper hno_iso hd hdegB hdegA_int he_pos heA_small hm)

end Erdos811.AlmostBipartiteLogDegeneracy
