import Erdos811.BipartiteSeqEmbed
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
# General Bipartite Log-Saving Degeneracy Law (`BipartiteLogDegeneracy.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), `Real.rpow`-free,
zero external citations, zero RGS tables, zero LLL.

**Main Theorem (`hasRainbow_bipartite_log_degeneracy`):**
For ALL finite bipartite graphs `H = (A ∪ B, E)` on `Fin k` without isolated
vertices, `Δ(B) ≤ d` (`d ≥ 2`), `e = |E| ≥ 1`, and ALL integers `t ≥ 1`:
$$1500 \cdot d \cdot e \le m \cdot \ln(d + 2) \implies \mathrm{HasRainbow}(c, H)$$
for every balanced `m`-coloring `c` of `K_{mt+1}`.

Also exports:
- `hasBalancedRainbowPropertyAt_bipartite_log_degeneracy`
- `fc_hasRainbow_bipartite_log_degeneracy` (`FormalConjectures` bridge)
-/

namespace Erdos811.BipartiteLogDegeneracy

open Finset SimpleGraph Erdos811 Erdos811.Slack Erdos811.EndToEnd
open Erdos811.LinearDegeneracy Erdos811.FiniteConcentration
open Erdos811.HaxellTransversal Erdos811.LocallySparseNibble
open Erdos811.BipartiteSeqEmbed Erdos811.ZeroDensityBarriers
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
  refine ⟨?_, ?_, ?_⟩
  · exact pow_le_pow_right₀ (by norm_num) hs6_ge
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
  have hL_nn : 0 ≤ L := by linarith
  have ⟨_, _, hd_ub⟩ := s6_bounds hd
  have htay : L ^ 200 / (Nat.factorial 200 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL_nn 200
  rw [Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)] at htay
  have hf_pos : (0 : ℝ) < (Nat.factorial 200 : ℝ) := by positivity
  have hL200 : L ^ 200 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := by
    have := (div_le_iff₀ hf_pos).mp htay; linarith
  have hpow : (249 : ℝ) ^ 158 * L ^ 42 ≤ L ^ 200 := by
    calc (249 : ℝ) ^ 158 * L ^ 42 ≤ L ^ 158 * L ^ 42 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hL249 158) (pow_nonneg hL_nn 42)
      _ = L ^ 200 := by rw [← pow_add]
  have hd2 : (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (two_le_d0Nat.trans hd)
    linarith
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
  have hL_nn : 0 ≤ L := by linarith
  have ⟨_, _, hd_ub⟩ := s6_bounds hd
  have htay : L ^ 200 / (Nat.factorial 200 : ℝ) ≤ Real.exp L :=
    Real.pow_div_factorial_le_exp L hL_nn 200
  rw [Real.exp_log (by positivity : (0 : ℝ) < (d : ℝ) + 2)] at htay
  have hf_pos : (0 : ℝ) < (Nat.factorial 200 : ℝ) := by positivity
  have hL200 : L ^ 200 ≤ (Nat.factorial 200 : ℝ) * ((d : ℝ) + 2) := by
    have := (div_le_iff₀ hf_pos).mp htay; linarith
  have hd2 : (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (two_le_d0Nat.trans hd)
    linarith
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
        linarith
      have h2 : (715 : ℝ) ^ 164 * ((10 : ℝ) ^ 9 * L ^ 18) ^ 2 ≤ (715 : ℝ) ^ 164 * (d16 ^ 3) ^ 2 := by
        have : (d16 ^ 3) ^ 2 = d16 ^ 6 := by ring
        rw [this]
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
        linarith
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
    calc (d : ℝ) + 2 ≤ 128 * d16 ^ 6 := by linarith
      _ ≤ d16 ^ 2 * d16 ^ 6 := mul_le_mul_of_nonneg_right h128 (by positivity)
      _ = d16 ^ 8 := by ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 8 ≠ 0)).mp (h8.le.trans hd2)

/-! ### 2. Ordering Equivalences on `Fin k` -/

private lemma exists_equiv_two_parts {k : ℕ} (S1 S2 : Finset (Fin k))
    (hdisj : Disjoint S1 S2) (hun : S1 ∪ S2 = Finset.univ) :
    ∃ e : Fin k ≃ Fin k,
      (∀ v : Fin k, v ∈ S1 ↔ (e v).val < S1.card) ∧
      (∀ v : Fin k, v ∈ S2 ↔ S1.card ≤ (e v).val) := by
  have hc : S1.card + S2.card = k := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hun, Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  let e1 : {v : Fin k // v ∈ S1} ≃ Fin S1.card := Fintype.equivFinOfCardEq (Fintype.card_coe S1)
  let e2 : {v : Fin k // v ∈ S2} ≃ Fin S2.card := Fintype.equivFinOfCardEq (Fintype.card_coe S2)
  let toF (v : Fin k) : Fin k :=
    if h1 : v ∈ S1 then ⟨(e1 ⟨v, h1⟩).1, by omega⟩
    else
      have h2 : v ∈ S2 := (Finset.mem_union.mp (hun.symm ▸ mem_univ v)).resolve_left h1
      ⟨S1.card + (e2 ⟨v, h2⟩).1, by have := (e2 ⟨v, h2⟩).2; omega⟩
  have hlt1 : ∀ v : Fin k, v ∈ S1 ↔ (toF v).val < S1.card := by
    intro v; by_cases h1 : v ∈ S1
    · simp only [toF, dif_pos h1, h1, true_iff]; exact (e1 ⟨v, h1⟩).2
    · simp only [toF, dif_neg h1, h1, false_iff, not_lt]; omega
  have hge2 : ∀ v : Fin k, v ∈ S2 ↔ S1.card ≤ (toF v).val := by
    intro v; by_cases h1 : v ∈ S1
    · have hn2 : v ∉ S2 := Finset.disjoint_left.mp hdisj h1
      simp only [toF, dif_pos h1, hn2, false_iff, not_le]; exact (e1 ⟨v, h1⟩).2
    · have h2 : v ∈ S2 := (Finset.mem_union.mp (hun.symm ▸ mem_univ v)).resolve_left h1
      simp only [toF, dif_neg h1, h2, true_iff]; omega
  have hinj : Function.Injective toF := by
    intro a b hab
    by_cases ha : a ∈ S1 <;> by_cases hb : b ∈ S1
    · simp only [toF, dif_pos ha, dif_pos hb, Fin.mk.injEq] at hab
      exact congrArg Subtype.val (e1.injective (Fin.ext hab))
    · have := (hlt1 a).mp ha; have := (hlt1 b).not.mp hb; rw [hab] at *; omega
    · have := (hlt1 b).mp hb; have := (hlt1 a).not.mp ha; rw [hab] at *; omega
    · simp only [toF, dif_neg ha, dif_neg hb, Fin.mk.injEq, add_right_inj] at hab
      exact congrArg Subtype.val (e2.injective (Fin.ext hab))
  refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩), hlt1, hge2⟩

private lemma exists_equiv_three_parts {k : ℕ} (S1 S2 S3 : Finset (Fin k))
    (h12 : Disjoint S1 S2) (h13 : Disjoint S1 S3) (h23 : Disjoint S2 S3)
    (hun : S1 ∪ S2 ∪ S3 = Finset.univ) :
    ∃ e : Fin k ≃ Fin k,
      (∀ v : Fin k, v ∈ S1 ↔ (e v).val < S1.card) ∧
      (∀ v : Fin k, v ∈ S2 ↔ S1.card ≤ (e v).val ∧ (e v).val < S1.card + S2.card) ∧
      (∀ v : Fin k, v ∈ S3 ↔ S1.card + S2.card ≤ (e v).val) := by
  have hd12_3 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_union_left.mpr ⟨h13, h23⟩
  have hS12_card : (S1 ∪ S2).card = S1.card + S2.card := Finset.card_union_of_disjoint h12
  let e1 : {v : Fin k // v ∈ S1} ≃ Fin S1.card := Fintype.equivFinOfCardEq (Fintype.card_coe S1)
  let e2 : {v : Fin k // v ∈ S2} ≃ Fin S2.card := Fintype.equivFinOfCardEq (Fintype.card_coe S2)
  let e3 : {v : Fin k // v ∈ S3} ≃ Fin S3.card := Fintype.equivFinOfCardEq (Fintype.card_coe S3)
  have hc : S1.card + S2.card + S3.card = k := by
    have := Finset.card_union_of_disjoint hd12_3
    rw [hun, Finset.card_univ, Fintype.card_fin, hS12_card] at this
    exact this.symm
  let toF (v : Fin k) : Fin k :=
    if h1 : v ∈ S1 then ⟨(e1 ⟨v, h1⟩).1, by omega⟩
    else if h2 : v ∈ S2 then ⟨S1.card + (e2 ⟨v, h2⟩).1, by have := (e2 ⟨v, h2⟩).2; omega⟩
    else
      have h3 : v ∈ S3 := by
        have := Finset.mem_union.mp (hun.symm ▸ mem_univ v)
        rcases this with h | h
        · rcases Finset.mem_union.mp h with h | h
          · exact absurd h h1
          · exact absurd h h2
        · exact h
      ⟨S1.card + S2.card + (e3 ⟨v, h3⟩).1, by have := (e3 ⟨v, h3⟩).2; omega⟩
  have h1_iff : ∀ v : Fin k, v ∈ S1 ↔ (toF v).val < S1.card := by
    intro v; by_cases h1 : v ∈ S1
    · simp only [toF, dif_pos h1, h1, true_iff]; exact (e1 ⟨v, h1⟩).2
    · by_cases h2 : v ∈ S2
      · simp only [toF, dif_neg h1, dif_pos h2, h1, false_iff, not_lt]; omega
      · simp only [toF, dif_neg h1, dif_neg h2, h1, false_iff, not_lt]; omega
  have h2_iff : ∀ v : Fin k, v ∈ S2 ↔ S1.card ≤ (toF v).val ∧ (toF v).val < S1.card + S2.card := by
    intro v; by_cases h1 : v ∈ S1
    · have hn2 : v ∉ S2 := Finset.disjoint_left.mp h12 h1
      simp only [toF, dif_pos h1, hn2, false_iff]; intro h; have := (e1 ⟨v, h1⟩).2; omega
    · by_cases h2 : v ∈ S2
      · simp only [toF, dif_neg h1, dif_pos h2]; simp only [h2, true_iff]
        exact ⟨by omega, by have := (e2 ⟨v, h2⟩).2; omega⟩
      · simp only [toF, dif_neg h1, dif_neg h2]; simp only [h2, false_iff]; intro h; omega
  have h3_iff' : ∀ v : Fin k, v ∈ S3 ↔ S1.card + S2.card ≤ (toF v).val := by
    intro v; by_cases h1 : v ∈ S1
    · have hn3 : v ∉ S3 := Finset.disjoint_left.mp h13 h1
      simp only [toF, dif_pos h1, hn3, false_iff, not_le]; have := (e1 ⟨v, h1⟩).2; omega
    · by_cases h2 : v ∈ S2
      · have hn3 : v ∉ S3 := Finset.disjoint_left.mp h23 h2
        simp only [toF, dif_neg h1, dif_pos h2, hn3, false_iff, not_le]; have := (e2 ⟨v, h2⟩).2; omega
      · have h3 : v ∈ S3 := by
          rcases Finset.mem_union.mp (hun.symm ▸ mem_univ v) with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact absurd h h1
            · exact absurd h h2
          · exact h
        simp only [toF, dif_neg h1, dif_neg h2, h3, true_iff]; omega
  have hinj : Function.Injective toF := by
    intro a b hab
    by_cases ha1 : a ∈ S1 <;> by_cases hb1 : b ∈ S1
    · simp only [toF, dif_pos ha1, dif_pos hb1, Fin.mk.injEq] at hab
      exact congrArg Subtype.val (e1.injective (Fin.ext hab))
    · have := (h1_iff a).mp ha1; have := (h1_iff b).not.mp hb1; rw [hab] at *; omega
    · have := (h1_iff b).mp hb1; have := (h1_iff a).not.mp ha1; rw [hab] at *; omega
    · by_cases ha2 : a ∈ S2 <;> by_cases hb2 : b ∈ S2
      · simp only [toF, dif_neg ha1, dif_neg hb1, dif_pos ha2, dif_pos hb2, Fin.mk.injEq, add_right_inj] at hab
        exact congrArg Subtype.val (e2.injective (Fin.ext hab))
      · have := (h2_iff a).mp ha2; have := (h2_iff b).not.mp hb2; rw [hab] at *; omega
      · have := (h2_iff b).mp hb2; have := (h2_iff a).not.mp ha2; rw [hab] at *; omega
      · simp only [toF, dif_neg ha1, dif_neg hb1, dif_neg ha2, dif_neg hb2, Fin.mk.injEq, add_right_inj] at hab
        exact congrArg Subtype.val (e3.injective (Fin.ext hab))
  refine ⟨Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr ⟨hinj, rfl⟩), h1_iff, h2_iff, h3_iff'⟩

/-! ### 3. Direct Haxell Endgame (`2 * D_0 ≤ N_0`) -/

private lemma haxell_from_roundData {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b : ℕ}
    (S : Finset (Fin b)) (P : Fin b → Finset V) (N D Δ Q_max : ℕ)
    (rd : RoundData G S P N D Δ Q_max) (h2DN : 2 * D ≤ N) :
    ∃ f : Fin b → V,
      (∀ w ∈ S, f w ∈ P w) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  let eS := rd.partEquiv
  let VS := rd.VS
  let Gsub : SimpleGraph {v : V // v ∈ VS} := G.induce (VS : Set V)
  let emb (i : Fin rd.s) : {u : V // u ∈ P (eS i).1} ↪ {v : V // v ∈ VS} :=
    ⟨fun u => ⟨u.1, Finset.mem_biUnion.mpr ⟨(eS i).1, (eS i).2, u.2⟩⟩,
      fun u1 u2 h => by cases u1; cases u2; cases h; rfl⟩
  let Psub : Fin rd.s → Finset {v : V // v ∈ VS} := fun i => (P (eS i).1).attach.map (emb i)
  have hdisj : ∀ i j, i ≠ j → Disjoint (Psub i) (Psub j) := by
    intro i j hij; rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases Finset.mem_map.mp hvi with ⟨u1, _, he1⟩
    rcases Finset.mem_map.mp hvj with ⟨u2, _, he2⟩
    have hveq : u1.1 = u2.1 := congrArg Subtype.val (he1.trans he2.symm)
    have hwne : (eS i).1 ≠ (eS j).1 := fun h => hij (eS.injective (Subtype.ext h))
    exact Finset.disjoint_left.mp (rd.hdisj _ (eS i).2 _ (eS j).2 hwne) u1.2 (hveq ▸ u2.2)
  have hdeg : ∀ v : {v : V // v ∈ VS}, (Gsub.neighborFinset v).card ≤ D := by
    intro v
    have hc : (Gsub.neighborFinset v).card ≤ degIn G VS v.1 := by
      unfold degIn
      refine Finset.card_le_card_of_injOn (fun x => x.1) ?_ (fun _ _ _ _ h => Subtype.ext h)
      intro x hx
      have hadj : G.Adj v.1 x.1 := (SimpleGraph.mem_neighborFinset Gsub v x).mp hx
      simp only [Finset.mem_coe, mem_filter]
      exact ⟨x.2, hadj⟩
    exact hc.trans (rd.hdeg _ (rd.partOf v).2 v.1 (rd.mem_partOf v))
  have hcard : ∀ i : Fin rd.s, max 1 (2 * D) ≤ (Psub i).card := by
    intro i
    rw [Finset.card_map, Finset.card_attach, rd.hcard (eS i).1 (eS i).2]
    exact max_le rd.hN h2DN
  rcases haxell_independent_transversal Gsub Psub hdisj hdeg hcard with ⟨g, hg_mem, hg_ind⟩
  refine ⟨fun w => if hw : w ∈ S then (g (eS.symm ⟨w, hw⟩)).1 else Classical.arbitrary V, ?_, ?_⟩
  · intro w hw; simp only [dif_pos hw]
    rcases Finset.mem_map.mp (hg_mem (eS.symm ⟨w, hw⟩)) with ⟨u, _, heq⟩
    have hv : (g (eS.symm ⟨w, hw⟩)).1 = u.1 := congrArg Subtype.val heq.symm
    have hmem : (g (eS.symm ⟨w, hw⟩)).1 ∈ P (eS (eS.symm ⟨w, hw⟩)).1 := by rw [hv]; exact u.2
    simpa only [Equiv.apply_symm_apply] using hmem
  · intro w₁ hw₁ w₂ hw₂ hne; simp only [dif_pos hw₁, dif_pos hw₂]
    have hine : eS.symm ⟨w₁, hw₁⟩ ≠ eS.symm ⟨w₂, hw₂⟩ := fun h => hne (by
      have := congrArg (fun j => (eS j).1) h; simpa using this)
    exact fun hadj => hg_ind _ _ hine (by simpa [Gsub] using hadj)

/-! ### 4. Greedy Embedding Helper for `B_bad` (Stage 2) and `B_lo` (Stage 4) -/

private lemma greedy_embed_bipartite_subset {n m t k a : ℕ}
    (hn_pos : 0 < n)
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin k))
    (A : Finset (Fin k)) (eA : Fin a → Fin k)
    (heA_inj : Function.Injective eA)
    (φ : Fin a → Fin n)
    (S : Finset (Fin k)) (hdisj : Disjoint S A)
    (hbip : ∀ w ∈ S, ∀ x : Fin k, H.Adj w x → x ∈ A)
    (d_S colCap : ℕ) (hdeg : ∀ w ∈ S, (H.neighborFinset w).card ≤ d_S)
    (usedV : Finset (Fin n)) (usedC : Finset (Fin m))
    (hcolCap : usedC.card + ∑ z ∈ S, (H.neighborFinset z).card ≤ colCap)
    (hfit : ∀ w ∈ S, (usedV ∪ Finset.univ.image φ).card + S.card +
      (nonrainSet c H eA w φ \ Finset.univ.image φ).card + d_S * colCap * t < n) :
    ∃ f : Fin k → Fin n,
      (∀ w ∈ S, f w ∉ usedV ∪ Finset.univ.image φ) ∧
      (∀ w ∈ S, f w ∉ nonrainSet c H eA w φ) ∧
      Set.InjOn f (S : Set (Fin k)) ∧
      (∀ w ∈ S, ∀ j : Fin a, H.Adj w (eA j) → c.color (f w) (φ j) ∉ usedC) ∧
      (∀ w₁ ∈ S, ∀ w₂ ∈ S, ∀ j₁ j₂ : Fin a,
        H.Adj w₁ (eA j₁) → H.Adj w₂ (eA j₂) →
        c.color (f w₁) (φ j₁) = c.color (f w₂) (φ j₂) →
        w₁ = w₂ ∧ j₁ = j₂) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ⟨0, hn_pos⟩, by simp, by simp, by simp, by simp, by simp⟩
  | @insert w S' hw_n ih =>
    have hdisj' : Disjoint S' A := hdisj.mono_left (Finset.subset_insert w S')
    have hbip' : ∀ z ∈ S', ∀ x : Fin k, H.Adj z x → x ∈ A := fun z hz => hbip z (mem_insert_of_mem hz)
    have hdeg' : ∀ z ∈ S', (H.neighborFinset z).card ≤ d_S := fun z hz => hdeg z (mem_insert_of_mem hz)
    have hsum_ins : ∑ z ∈ insert w S', (H.neighborFinset z).card =
        (H.neighborFinset w).card + ∑ z ∈ S', (H.neighborFinset z).card := Finset.sum_insert hw_n
    have hcolCap' : usedC.card + ∑ z ∈ S', (H.neighborFinset z).card ≤ colCap := by omega
    have hfit' : ∀ z ∈ S', (usedV ∪ Finset.univ.image φ).card + S'.card +
        (nonrainSet c H eA z φ \ Finset.univ.image φ).card + d_S * colCap * t < n := by
      intro z hz
      have h1 := hfit z (mem_insert_of_mem hz)
      have hc : (insert w S').card = S'.card + 1 := Finset.card_insert_of_notMem hw_n
      omega
    rcases ih hdisj' hbip' hdeg' hcolCap' hfit' with ⟨f', hf'_uv, hf'_nr, hf'_inj, hf'_uc, hf'_rain⟩
    let Jw : Finset (Fin a) := Finset.univ.filter fun j : Fin a => H.Adj (eA j) w
    have hJw_le : Jw.card ≤ d_S :=
      (Finset.card_le_card_of_injOn eA
        (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
        (fun _ _ _ _ h => heA_inj h)).trans (hdeg w (mem_insert_self w S'))
    let colsS' : Finset (Fin m) :=
      S'.biUnion fun z => (Finset.univ.filter fun j : Fin a => H.Adj (eA j) z).image fun j => c.color (f' z) (φ j)
    have hcolsS'_le : colsS'.card ≤ ∑ z ∈ S', (H.neighborFinset z).card := by
      calc colsS'.card
          ≤ ∑ z ∈ S', ((Finset.univ.filter fun j : Fin a => H.Adj (eA j) z).image fun j => c.color (f' z) (φ j)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ z ∈ S', (Finset.univ.filter fun j : Fin a => H.Adj (eA j) z).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ z ∈ S', (H.neighborFinset z).card :=
            Finset.sum_le_sum fun z _ => Finset.card_le_card_of_injOn eA
              (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
              (fun _ _ _ _ h => heA_inj h)
    let forbC : Finset (Fin m) := usedC ∪ colsS'
    have hforbC_le : forbC.card ≤ colCap := (Finset.card_union_le _ _).trans (by omega)
    let colBlk : Finset (Fin n) :=
      Jw.biUnion fun j => forbC.biUnion fun col => c.colorNeighbors (φ j) col
    have hcolBlk_le : colBlk.card ≤ d_S * colCap * t := by
      calc colBlk.card
          ≤ ∑ j ∈ Jw, ∑ col ∈ forbC, (c.colorNeighbors (φ j) col).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        _ = Jw.card * forbC.card * t := by
            simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ d_S * colCap * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hJw_le hforbC_le)
    let forbV : Finset (Fin n) :=
      (usedV ∪ Finset.univ.image φ) ∪ (S'.image f') ∪
      (nonrainSet c H eA w φ \ Finset.univ.image φ) ∪ colBlk
    have hforbV_lt : forbV.card < n := by
      have h1 := Finset.card_union_le
        ((usedV ∪ Finset.univ.image φ) ∪ S'.image f' ∪ (nonrainSet c H eA w φ \ Finset.univ.image φ)) colBlk
      have h2 := Finset.card_union_le ((usedV ∪ Finset.univ.image φ) ∪ S'.image f')
        (nonrainSet c H eA w φ \ Finset.univ.image φ)
      have h3 := Finset.card_union_le (usedV ∪ Finset.univ.image φ) (S'.image f')
      have h4 : (S'.image f').card ≤ S'.card := Finset.card_image_le
      have h5 := hfit w (mem_insert_self w S')
      have hc : (insert w S').card = S'.card + 1 := Finset.card_insert_of_notMem hw_n
      have htot : forbV.card ≤ (usedV ∪ Finset.univ.image φ).card + S'.card +
          (nonrainSet c H eA w φ \ Finset.univ.image φ).card + d_S * colCap * t := by
        calc forbV.card
            ≤ _ := h1
          _ ≤ ((usedV ∪ Finset.univ.image φ) ∪ S'.image f').card +
                (nonrainSet c H eA w φ \ Finset.univ.image φ).card + colBlk.card := by omega
          _ ≤ (usedV ∪ Finset.univ.image φ).card + (S'.image f').card +
                (nonrainSet c H eA w φ \ Finset.univ.image φ).card + colBlk.card := by omega
          _ ≤ _ := by omega
      omega
    have hrem : (Finset.univ \ forbV).Nonempty := Finset.card_pos.mp (by
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ forbV)
      rw [Finset.card_univ, Fintype.card_fin] at hsd; omega)
    rcases hrem with ⟨u, hu⟩
    have hunf : u ∉ forbV := (mem_sdiff.mp hu).2
    have hu_uv : u ∉ usedV ∪ Finset.univ.image φ := fun h =>
      hunf (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have hu_S' : u ∉ S'.image f' := fun h =>
      hunf (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have hu_nr : u ∉ nonrainSet c H eA w φ := fun h =>
      hunf (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h, fun h' => hu_uv (mem_union_right _ h')⟩)))
    have hu_cb : u ∉ colBlk := fun h => hunf (mem_union_right _ h)
    have hu_col : ∀ j : Fin a, H.Adj w (eA j) → c.color u (φ j) ∉ forbC := by
      intro j hadj hmem
      have hne : u ≠ φ j := fun he => hu_uv (mem_union_right _ (he ▸ Finset.mem_image_of_mem _ (mem_univ j)))
      apply hu_cb
      refine Finset.mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hadj.symm⟩,
        Finset.mem_biUnion.mpr ⟨c.color u (φ j), hmem,
          BalancedColoring.mem_colorNeighbors.mpr ⟨hne, c.symm (φ j) u⟩⟩⟩
    refine ⟨Function.update f' w u, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · simpa using hu_uv
      · rw [Function.update_of_ne (show z ≠ w from fun h => hw_n (h ▸ hz'))]; exact hf'_uv z hz'
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz'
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
    · intro z hz j hadj
      rcases mem_insert.mp hz with rfl | hz'
      · rw [Function.update_self]; exact fun h => hu_col j hadj (mem_union_left _ h)
      · rw [Function.update_of_ne (show z ≠ w from fun h => hw_n (h ▸ hz'))]; exact hf'_uc z hz' j hadj
    · intro z1 hz1 z2 hz2 j1 j2 ha1 ha2 hc
      rcases mem_insert.mp hz1 with rfl | h1 <;> rcases mem_insert.mp hz2 with rfl | h2
      · rw [Function.update_self] at hc
        refine ⟨rfl, ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne (show j1.1 ≠ j2.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hu_nr (mem_filter.mpr ⟨mem_univ _, j1, j2, hlt, ha1.symm, ha2.symm, hc⟩)
        · exact hu_nr (mem_filter.mpr ⟨mem_univ _, j2, j1, hgt, ha2.symm, ha1.symm, hc.symm⟩)
      · exfalso
        rw [Function.update_self, Function.update_of_ne (show z2 ≠ z1 from fun h => hw_n (h ▸ h2))] at hc
        apply hu_col j1 ha1
        exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨z2, h2,
          Finset.mem_image.mpr ⟨j2, mem_filter.mpr ⟨mem_univ _, ha2.symm⟩, hc.symm⟩⟩)
      · exfalso
        rw [Function.update_of_ne (show z1 ≠ z2 from fun h => hw_n (h ▸ h1)), Function.update_self] at hc
        apply hu_col j2 ha2
        exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨z1, h1,
          Finset.mem_image.mpr ⟨j1, mem_filter.mpr ⟨mem_univ _, ha1.symm⟩, hc⟩⟩)
      · rw [Function.update_of_ne (show z1 ≠ w from fun h => hw_n (h ▸ h1)),
            Function.update_of_ne (show z2 ≠ w from fun h => hw_n (h ▸ h2))] at hc
        exact hf'_rain z1 h1 z2 h2 j1 j2 ha1 ha2 hc

/-! ### 5. Main Theorem (`1500 * d * e ≤ m * ln(d + 2)`) -/

/-! ### 5. Stage 1b, Stage 2, and Stage 3 Modular Helpers -/

private lemma exists_le_expVal {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ) :
    ∃ x : α, 0 < P.w x ∧ f x ≤ expVal P f := by
  by_contra h
  push Not at h
  have hex : ∃ x : α, 0 < P.w x := by
    by_contra h0; push Not at h0
    have hsum0 : ∑ x : α, P.w x = 0 :=
      Finset.sum_eq_zero fun x _ => le_antisymm (h0 x) (P.nonneg x)
    linarith [P.sum_eq_one]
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

private lemma stage1b_t2_alg {d e t L : ℝ} (hd : 0 < d) (he : 0 < e) (ht : 0 < t) (hL : 0 < L)
    (he16 : d ^ 2 ≤ 16 * L ^ 2 * e) :
    16 * d ^ 5 * e ^ 3 * t ^ 4 ≤
      ((96 / 100 : ℝ) * (1500 * d * e / L) * t) ^ 2 *
      (d * e * t) ^ 2 * (L ^ 4 / (2000 * d)) := by
  have hc : (256 : ℝ) ≤ (96 / 100 : ℝ) ^ 2 * 1500 ^ 2 / 2000 := by norm_num
  have hnn : 0 ≤ L ^ 2 * d ^ 3 * e ^ 4 * t ^ 4 := by positivity
  calc 16 * d ^ 5 * e ^ 3 * t ^ 4
      = 16 * d ^ 2 * (d ^ 3 * e ^ 3 * t ^ 4) := by ring
    _ ≤ 16 * (16 * L ^ 2 * e) * (d ^ 3 * e ^ 3 * t ^ 4) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he16 (by norm_num)) (by positivity)
    _ = 256 * (L ^ 2 * d ^ 3 * e ^ 4 * t ^ 4) := by ring
    _ ≤ ((96 / 100 : ℝ) ^ 2 * 1500 ^ 2 / 2000) * (L ^ 2 * d ^ 3 * e ^ 4 * t ^ 4) :=
        mul_le_mul_of_nonneg_right hc hnn
    _ = ((96 / 100 : ℝ) * (1500 * d * e / L) * t) ^ 2 *
          (d * e * t) ^ 2 * (L ^ 4 / (2000 * d)) := by
        field_simp [hL.ne', hd.ne']

private lemma stage1b_t3_num_alg {b_hi d e m n t L : ℝ}
    (hd_pos : 0 ≤ d) (he_pos : 0 ≤ e)
    (ht_pos : 0 ≤ t) (hL_pos : 0 ≤ L) (hn_pos : 0 ≤ n)
    (hbd3 : (b_hi * d) ^ 3 ≤ (4 * L * e) ^ 3)
    (hn_ub : n ≤ (101 / 100 : ℝ) * m * t) :
    65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3 ≤
      65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 := by
  calc 65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3
      = 65536 * (b_hi * d) ^ 3 * (d * n * t ^ 3) := by ring
    _ ≤ 65536 * (4 * L * e) ^ 3 * (d * ((101 / 100 : ℝ) * m * t) * t ^ 3) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hbd3 (by norm_num))
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_ub hd_pos) (by positivity))
          (by positivity) (by positivity)
    _ = 65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 := by ring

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

private lemma stage1b_three_terms_le {b_hi d e m n t N_0 D_0 L : ℝ}
    (hL4_d : (10 ^ 9 : ℝ) * L ^ 4 ≤ d) (hL249 : 249 ≤ L)
    (hbhi_pos : 0 < b_hi) (hd_pos : 0 < d) (he_pos : 0 < e) (hm_pos : 0 < m)
    (ht1 : 1 ≤ t) (hn_nn : 0 ≤ n) (hN0_pos : 0 < N_0) (hD0_pos : 0 < D_0)
    (hbhi_d_le : b_hi * d ≤ 4 * L * e)
    (he_lb : d ^ 2 / (16 * L ^ 2) ≤ e)
    (hm : 1500 * d * e ≤ m * L)
    (hm_div : 1500 * d * e / L ≤ m)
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
  have hT1 : 6 * b_hi ^ 2 * n * D_0 ^ 2 ≤
      b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
    have h1 : 6 * b_hi * n ≤ N_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
      have hmt_pos : 0 < m * t := mul_pos hm_pos ht_pos
      have he_mt : e / (m * t) ≤ L / (1500 * d) := by
        rw [div_le_div_iff₀ hmt_pos (by positivity)]
        calc e * (1500 * d) = 1500 * d * e := by ring
          _ ≤ m * L := hm
          _ ≤ m * L * t := le_mul_of_one_le_right (by positivity) ht1
          _ = L * (m * t) := by ring
      have hb_n : 6 * b_hi * n ≤ 25 * L * e / d * (m * t) := by
        have hbd : b_hi ≤ 4 * L * e / d := (le_div_iff₀ hd_pos).mpr hbhi_d_le
        have h6 : 6 * b_hi * n ≤ 6 * (4 * L * e / d) * ((101 / 100 : ℝ) * m * t) := by
          gcongr
        have hcoef : (2424 / 100 : ℝ) ≤ 25 := by norm_num
        have hpos_rhs : 0 ≤ L * e / d * (m * t) := by positivity
        calc 6 * b_hi * n ≤ 6 * (4 * L * e / d) * ((101 / 100 : ℝ) * m * t) := h6
          _ = (2424 / 100 : ℝ) * (L * e / d * (m * t)) := by ring
          _ ≤ 25 * (L * e / d * (m * t)) := mul_le_mul_of_nonneg_right hcoef hpos_rhs
          _ = 25 * L * e / d * (m * t) := by ring
      have hmul : 25 * L * e / d * (m * t) ≤
          ((96 / 100 : ℝ) * m * t) ^ 2 * (L ^ 4 / (10000 * d)) := by
        have hL2 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ (by linarith only [hL249] : 1 ≤ L) (by decide : 2 ≤ 4)
        have h100 : (25 : ℝ) / (1500 * d) ≤ ((96 / 100 : ℝ) ^ 2) / 10000 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [hd_big]
        have hstep : 25 * L * (e / (m * t)) / d ≤
            (96 / 100 : ℝ) ^ 2 * L ^ 4 / (10000 * d) := by
          calc 25 * L * (e / (m * t)) / d
              ≤ 25 * L * (L / (1500 * d)) / d := by gcongr
            _ = (25 / (1500 * d)) * (L ^ 2 / d) := by ring
            _ ≤ ((96 / 100 : ℝ) ^ 2 / 10000) * (L ^ 4 / d) :=
                mul_le_mul h100 (div_le_div_of_nonneg_right hL2 hd_pos.le) (by positivity) (by positivity)
            _ = (96 / 100 : ℝ) ^ 2 * L ^ 4 / (10000 * d) := by ring
        have hmult := mul_le_mul_of_nonneg_right hstep (sq_nonneg (m * t))
        have hlhs_eq : 25 * L * (e / (m * t)) / d * (m * t) ^ 2 =
            25 * L * e / d * (m * t) := by
          field_simp [hmt_pos.ne', hd_pos.ne']
        have hrhs_eq : (96 / 100 : ℝ) ^ 2 * L ^ 4 / (10000 * d) * (m * t) ^ 2 =
            ((96 / 100 : ℝ) * m * t) ^ 2 * (L ^ 4 / (10000 * d)) := by ring
        linarith only [hmult, hlhs_eq, hrhs_eq]
      exact (hb_n.trans hmul).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hN0_lb 2) (by positivity))
    calc 6 * b_hi ^ 2 * n * D_0 ^ 2
        = (6 * b_hi * n) * (b_hi * D_0 ^ 2) := by ring
      _ ≤ (N_0 ^ 2 * (L ^ 4 / (10000 * d))) * (b_hi * D_0 ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by ring
  have hT2 : 16 * b_hi * d ^ 5 * e ^ 3 * t ^ 4 ≤
      b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d)) := by
    have he16 : d ^ 2 ≤ 16 * L ^ 2 * e := by
      have h1 : d ^ 2 ≤ e * (16 * L ^ 2) :=
        (div_le_iff₀ (by positivity : (0 : ℝ) < 16 * L ^ 2)).mp he_lb
      linarith only [h1]
    have hcore : 16 * d ^ 5 * e ^ 3 * t ^ 4 ≤ N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d)) := by
      have hden_lb : ((96 / 100 : ℝ) * (1500 * d * e / L) * t) ^ 2 * (d * e * t) ^ 2 ≤
          N_0 ^ 2 * D_0 ^ 2 := by
        have h1 : (96 / 100 : ℝ) * (1500 * d * e / L) * t ≤ N_0 :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num)) ht_pos.le).trans hN0_lb
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 2)
          (pow_le_pow_left₀ (by positivity) hD0_lb 2) (by positivity) (by positivity)
      exact (stage1b_t2_alg hd_pos he_pos ht_pos hL_pos he16).trans
        (mul_le_mul_of_nonneg_right hden_lb (by positivity))
    calc 16 * b_hi * d ^ 5 * e ^ 3 * t ^ 4
        = b_hi * (16 * d ^ 5 * e ^ 3 * t ^ 4) := by ring
      _ ≤ b_hi * (N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d))) :=
          mul_le_mul_of_nonneg_left hcore hbhi_pos.le
      _ = b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (2000 * d)) := by ring
  have hT3 : 65536 * b_hi ^ 4 * d ^ 4 * n * t ^ 3 ≤
      b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
    have hcore : 65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3 ≤ N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by
      have hbd3 : (b_hi * d) ^ 3 ≤ (4 * L * e) ^ 3 := pow_le_pow_left₀ (by positivity) hbhi_d_le 3
      have hnum_le := stage1b_t3_num_alg hd_pos.le he_pos.le ht_pos.le hL_pos.le hn_nn hbd3 hn_ub
      have hden_lb : (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (1500 * d * e / L) * (d * e * t) ^ 2 ≤
          N_0 ^ 2 * D_0 ^ 2 := by
        have hN2 : (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (1500 * d * e / L) ≤ N_0 ^ 2 := by
          have hm_step : (96 / 100 : ℝ) ^ 2 * m * (1500 * d * e / L) ≤
              (96 / 100 : ℝ) ^ 2 * m * m := mul_le_mul_of_nonneg_left hm_div (by positivity)
          calc (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (1500 * d * e / L)
              = ((96 / 100 : ℝ) ^ 2 * m * (1500 * d * e / L)) * t ^ 2 := by ring
            _ ≤ ((96 / 100 : ℝ) ^ 2 * m * m) * t ^ 2 :=
                mul_le_mul_of_nonneg_right hm_step (by positivity)
            _ = ((96 / 100 : ℝ) * m * t) ^ 2 := by ring
            _ ≤ N_0 ^ 2 := pow_le_pow_left₀ (by positivity) hN0_lb 2
        exact mul_le_mul hN2 (pow_le_pow_left₀ (by positivity) hD0_lb 2) (by positivity) (by positivity)
      have hcoef : (65536 : ℝ) * 64 * (101 / 100 : ℝ) * 10000 ≤ (96 / 100 : ℝ) ^ 2 * 1500 * d := by
        linarith only [hd_big]
      have hmid : 65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 ≤
          (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (1500 * d * e / L) * (d * e * t) ^ 2 *
          (L ^ 4 / (10000 * d)) := by
        have hstep := mul_le_mul_of_nonneg_right hcoef
          (show 0 ≤ L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000 by positivity)
        have hl : 65536 * 64 * (101 / 100 : ℝ) * 10000 *
            (L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000) =
            65536 * 64 * (101 / 100 : ℝ) * L ^ 3 * d * e ^ 3 * m * t ^ 4 := by ring
        have hr : (96 / 100 : ℝ) ^ 2 * 1500 * d * (L ^ 3 * d * e ^ 3 * m * t ^ 4 / 10000) =
            (96 / 100 : ℝ) ^ 2 * m * t ^ 2 * (1500 * d * e / L) * (d * e * t) ^ 2 *
            (L ^ 4 / (10000 * d)) := by
          field_simp [hL_pos.ne', hd_pos.ne']
        linarith only [hstep, hl, hr]
      exact (hnum_le.trans hmid).trans (mul_le_mul_of_nonneg_right hden_lb (by positivity))
    calc 65536 * b_hi ^ 4 * d ^ 4 * n * t ^ 3
        = b_hi * (65536 * b_hi ^ 3 * d ^ 4 * n * t ^ 3) := by ring
      _ ≤ b_hi * (N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d))) :=
          mul_le_mul_of_nonneg_left hcore hbhi_pos.le
      _ = b_hi * N_0 ^ 2 * D_0 ^ 2 * (L ^ 4 / (10000 * d)) := by ring
  have hsum : (L ^ 4 / (10000 * d)) + (L ^ 4 / (2000 * d)) + (L ^ 4 / (10000 * d)) ≤
      L ^ 4 / (1000 * d) := by
    have hnn : 0 ≤ L ^ 4 / d := by positivity
    have h1 : (L ^ 4 / (10000 * d)) + (L ^ 4 / (2000 * d)) + (L ^ 4 / (10000 * d)) =
        (7 / 10000 : ℝ) * (L ^ 4 / d) := by ring
    have h2 : L ^ 4 / (1000 * d) = (1 / 1000 : ℝ) * (L ^ 4 / d) := by ring
    linarith only [hnn, h1, h2]
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ b_hi * N_0 ^ 2 * D_0 ^ 2 by positivity)
  linarith only [hT1, hT2, hT3, hmul]

private lemma stage3_exp_step_aux {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 200) :
    Real.exp (-(144 / 100 : ℝ) * x) ≤ (1 - (42 / 100 : ℝ) * x) * RoundData.qTarget x := by
  have ha : Real.exp (-(43 / 100 : ℝ) * x) ≤ 1 - (42 / 100 : ℝ) * x := by
    have hsq : ((42 / 100 : ℝ) * x) ^ 2 ≤ (1 / 100 : ℝ) * x := by
      have hc1 : (42 / 100 : ℝ) ^ 2 * (1 / 200 : ℝ) ≤ 1 / 100 := by norm_num
      have h0 : (42 / 100 : ℝ) ^ 2 * x ≤ (42 / 100 : ℝ) ^ 2 * (1 / 200) :=
        mul_le_mul_of_nonneg_left hx1 (by norm_num)
      calc ((42 / 100 : ℝ) * x) ^ 2 = ((42 / 100 : ℝ) ^ 2 * x) * x := by ring
        _ ≤ (1 / 100 : ℝ) * x := mul_le_mul_of_nonneg_right (h0.trans hc1) hx0.le
    have hlin : -(43 / 100 : ℝ) * x ≤ -((42 / 100 : ℝ) * x) - ((42 / 100 : ℝ) * x) ^ 2 := by
      linarith only [hsq]
    exact (Real.exp_le_exp.mpr hlin).trans
      (exp_neg_sub_sq_le_one_sub (by linarith only [hx0] : 0 ≤ (42 / 100 : ℝ) * x)
        (by linarith only [hx1] : (42 / 100 : ℝ) * x ≤ 1 / 2))
  have hb : Real.exp (-(101 / 100 : ℝ) * x) ≤ RoundData.qTarget x := by
    unfold RoundData.qTarget
    exact Real.exp_le_exp.mpr (by linarith only [hx0])
  calc Real.exp (-(144 / 100 : ℝ) * x)
      = Real.exp (-(43 / 100 : ℝ) * x) * Real.exp (-(101 / 100 : ℝ) * x) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ (1 - (42 / 100 : ℝ) * x) * RoundData.qTarget x :=
        mul_le_mul ha hb (Real.exp_pos _).le (by linarith only [hx1])

private lemma stage3_T_ub_aux {x L0 r0 : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 200)
    (hL0 : 715 ≤ L0) (hr1 : 1 / 2 ≤ r0) (hr2 : r0 ≤ L0 / 1430) :
    (Nat.floor ((r0 - 1 / 2) / ((42 / 100 : ℝ) * x)) : ℝ) + 1 ≤ L0 / (598 * x) := by
  have hfl := Nat.floor_le (div_nonneg (show 0 ≤ r0 - 1 / 2 by linarith only [hr1])
    (show 0 ≤ (42 / 100 : ℝ) * x by positivity))
  have h1_tiny : (1 : ℝ) ≤ L0 / (143000 * x) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hx1, hL0]
  have hdiv := div_le_div_of_nonneg_right
    (show r0 - 1 / 2 ≤ L0 / 1430 by linarith only [hr2])
    (show 0 ≤ (42 / 100 : ℝ) * x by positivity)
  have hfrac : (1 / 600.6 : ℝ) + 1 / 143000 ≤ 1 / 598 := by norm_num
  have hmul := mul_le_mul_of_nonneg_right hfrac (show 0 ≤ L0 / x by positivity)
  have heq : (L0 / 1430) / ((42 / 100 : ℝ) * x) = (1 / 600.6 : ℝ) * (L0 / x) := by ring
  have heq2 : L0 / (143000 * x) = (1 / 143000 : ℝ) * (L0 / x) := by ring
  have heq3 : L0 / (598 * x) = (1 / 598 : ℝ) * (L0 / x) := by ring
  linarith only [hfl, hdiv, h1_tiny, hmul, heq, heq2, heq3]

private lemma stage3_exp_le_aux {x L0 t0 : ℝ} (hx0 : 0 < x) (hL0 : 0 < L0)
    (ht0 : t0 ≤ L0 / (598 * x)) :
    -L0 / 400 ≤ (-(144 / 100 : ℝ) * x) * t0 := by
  have hmul := mul_le_mul_of_nonneg_left ht0 (show 0 ≤ (144 / 100 : ℝ) * x by positivity)
  have hsimp : (144 / 100 : ℝ) * x * (L0 / (598 * x)) = (144 / 59800 : ℝ) * L0 := by
    field_simp [hx0.ne']; ring
  linarith only [hmul, hsimp, hL0]

private lemma stage1b_good_phi {n m t k d a a_hi b_hi : ℕ}
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin k))
    (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hd : d0Nat ≤ d)
    (heA_inj : Function.Injective eA)
    (hdegB : ∀ w : Fin k, (∃ j : Fin a, H.Adj (eA j) w) → (H.neighborFinset w).card ≤ d)
    (hdegB_hi : ∀ w : Fin b_hi, (H.neighborFinset (eB w)).card ≤ d)
    (hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H.Adj (eA j) (eB w'))).card ≤
      H.edgeFinset.card)
    (hA_lo : ∀ i : Fin a, a_hi ≤ i.val → (H.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m)
    (hsize_a : 100 * a ≤ n) (hmt_n : m * t ≤ n)
    (ha_hi_le : (a_hi : ℝ) ≤ 14 * (d : ℝ) * Real.log ((d : ℝ) + 2))
    (hbhi_gt : (d : ℝ) / (4 * Real.log ((d : ℝ) + 2)) < (b_hi : ℝ))
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (H.edgeFinset.card : ℝ))
    (he_lb : (d : ℝ) ^ 2 / (16 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (H.edgeFinset.card : ℝ))
    (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hm_lb : 1500 * (d : ℝ) ^ 3 / (16 * Real.log ((d : ℝ) + 2) ^ 3) ≤ (m : ℝ)) :
    let d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
    let d23 : ℝ := d16 ^ 4
    let N_0 : ℕ := Nat.floor ((97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
    let D_0 : ℕ := d * H.edgeFinset.card * t + b_hi
    let Q_max : ℕ := Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23)
    ∃ φ : Fin a → Fin n,
      Function.Injective φ ∧
      (∀ w : Fin k, 100 * (nonrainSet c H eA w φ \ Finset.univ.image φ).card ≤ m * t) ∧
      (((Finset.univ.filter fun w : Fin b_hi =>
          (N_0 : ℝ) / 100 < (((P_raw c H eA eB φ w).filter fun p =>
            Q_max < c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p).card : ℝ)).card : ℝ) ≤
        (b_hi : ℝ) / (5 * d16)) := by
  intro d16 d23 N_0 D_0 Q_max
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set e : ℕ := H.edgeFinset.card
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd
  have hL_pos : 0 < L := by linarith
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  have hd23_pos : 0 < d23 := by dsimp [d23]; positivity
  have hd_ge2 : 2 ≤ d := two_le_d0Nat.trans hd
  have hd_pos_nat : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have he_pos : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le (by positivity) he_lb
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hbhi_pos : (0 : ℝ) < (b_hi : ℝ) := lt_trans (by positivity) hbhi_gt
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hmt_ge_d2 : (1000 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have h1 : (m : ℝ) ≤ (m : ℝ) * (t : ℝ) := le_mul_of_one_le_right hm_pos.le (by exact_mod_cast ht)
    have h2 : (1500 : ℝ) * d16 ^ 3 ≤ (m : ℝ) := by
      have h16 : (d : ℝ) ^ 3 / L ^ 3 ≥ d16 ^ 15 := by
        have h3 : (d16 ^ 6) ^ 3 ≤ (d : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hd16_6 3
        have hL3 : L ^ 3 ≤ d16 ^ 3 := pow_le_pow_left₀ hL_pos.le hL_le_d16 3
        rw [ge_iff_le, le_div_iff₀ (by positivity)]
        calc d16 ^ 15 * L ^ 3 ≤ d16 ^ 15 * d16 ^ 3 := mul_le_mul_of_nonneg_left hL3 (by positivity)
          _ = (d16 ^ 6) ^ 3 := by ring
          _ ≤ (d : ℝ) ^ 3 := h3
      have h16_big : (16 : ℝ) ≤ d16 ^ 12 := by
        have : (2 : ℝ) ^ 60 ≤ d16 := hd16_ge
        calc (16 : ℝ) ≤ (2 : ℝ) ^ 60 := by norm_num
          _ ≤ d16 := this
          _ = d16 ^ 1 := by ring
          _ ≤ d16 ^ 12 := pow_le_pow_right₀ (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]) (by decide)
      calc (1500 : ℝ) * d16 ^ 3 = 1500 * d16 ^ 3 * 16 / 16 := by ring
        _ ≤ 1500 * d16 ^ 3 * d16 ^ 12 / 16 := div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
        _ = 1500 * d16 ^ 15 / 16 := by ring
        _ ≤ 1500 * ((d : ℝ) ^ 3 / L ^ 3) / 16 := div_le_div_of_nonneg_right (by nlinarith) (by norm_num)
        _ = 1500 * (d : ℝ) ^ 3 / (16 * L ^ 3) := by ring
        _ ≤ (m : ℝ) := hm_lb
    have h1d : (1 : ℝ) ≤ d16 ^ 3 := one_le_pow₀ (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num])
    linarith
  have hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ) := by
    have hfl : (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) - 1 < (N_0 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hN0_pos : 0 < (N_0 : ℝ) := by linarith
  have hD0_lb : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (D_0 : ℝ) := by
    dsimp [D_0]; push_cast; linarith
  have hD0_pos : 0 < (D_0 : ℝ) := lt_of_lt_of_le (by positivity) hD0_lb
  have hQ_lb : (99 / 100 : ℝ) * ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23) ≤ (Q_max : ℝ) := by
    have hbig : (100 : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23 := by
      rw [le_div_iff₀ hd23_pos]
      have hd16_1 : 1 ≤ d16 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
      have hd23_le_d : d23 ≤ (d : ℝ) := by
        calc d23 = d16 ^ 4 := rfl
          _ ≤ d16 ^ 6 := pow_le_pow_right₀ hd16_1 (by decide)
          _ ≤ (d : ℝ) := hd16_6
      have hD0_ge_d : (d : ℝ) ≤ (D_0 : ℝ) := by
        have he1 : (1 : ℝ) ≤ (e : ℝ) := by
          have h1 : (d : ℝ) ^ 2 / (16 * L ^ 2) ≥ d16 ^ 8 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]
            have hL2 : L ^ 2 ≤ d16 ^ 2 := pow_le_pow_left₀ hL_pos.le hL_le_d16 2
            have h16 : (16 : ℝ) ≤ d16 ^ 2 := by nlinarith [hd16_ge]
            calc d16 ^ 8 * (16 * L ^ 2) ≤ d16 ^ 8 * (d16 ^ 2 * d16 ^ 2) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul h16 hL2 (by positivity) (by positivity)) (by positivity)
              _ = (d16 ^ 6) ^ 2 := by ring
              _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd16_6 2
          have : (1 : ℝ) ≤ d16 ^ 8 := one_le_pow₀ hd16_1
          linarith
        have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        calc (d : ℝ) = (d : ℝ) * 1 * 1 := by ring
          _ ≤ (d : ℝ) * (e : ℝ) * (t : ℝ) := by gcongr
          _ ≤ (D_0 : ℝ) := hD0_lb
      have hN0_ge100 : (100 : ℝ) ≤ (N_0 : ℝ) := by linarith
      have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
        calc (1 : ℝ) ≤ d16 ^ 6 := one_le_pow₀ hd16_1
          _ ≤ (d : ℝ) := hd16_6
      calc 100 * d23 ≤ 100 * (d : ℝ) := by linarith
        _ ≤ (N_0 : ℝ) * (d : ℝ) := mul_le_mul_of_nonneg_right hN0_ge100 hd_pos.le
        _ ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 := mul_le_mul_of_nonneg_left
            (calc (d : ℝ) = (d : ℝ) * 1 := by ring
              _ ≤ (d : ℝ) * (d : ℝ) := by gcongr
              _ ≤ (D_0 : ℝ) * (D_0 : ℝ) := by gcongr
              _ = (D_0 : ℝ) ^ 2 := by ring) hN0_pos.le
    have hfl : (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23 - 1 < (Q_max : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hm_div : 1500 * (d : ℝ) * (e : ℝ) / L ≤ (m : ℝ) := (div_le_iff₀ hL_pos).mpr hm
  have hn_ub : (n : ℝ) ≤ (101 / 100 : ℝ) * (m : ℝ) * (t : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith
  let P := seqProb c H (d := d) (a_hi := a_hi) eA hn ht hd_pos_nat heA_inj hdegB hA_lo hsize_a hmt_n a (le_refl _)
  have hE_raw := expVal_sum_c4Count_le c H eA eB hn ht hd_pos_nat heA_inj hdegB hdegB_hi hsum_degB hA_lo hsize_a hmt_n
  -- Bound the three terms by `(b_hi * N_0^2 * D_0^2) * L^4 / (1000 * d)`.
  have hL4_d : (10 ^ 9 : ℝ) * L ^ 4 ≤ (d : ℝ) := stage1b_L4_le_d hd
  have hE_tot : expVal P (fun φ =>
      ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H eA eB φ w0,
        (c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p : ℝ)) ≤
      (b_hi : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 * (L ^ 4 / (1000 * (d : ℝ))) :=
    hE_raw.trans (stage1b_three_terms_le hL4_d hL249 hbhi_pos hd_pos he_pos hm_pos
      (by exact_mod_cast ht) (Nat.cast_nonneg n) hN0_pos hD0_pos
      hbhi_d_le he_lb hm hm_div hN0_lb hD0_lb hn_ub)
  let Bbad (φ : Fin a → Fin n) : Finset (Fin b_hi) :=
    Finset.univ.filter fun w : Fin b_hi =>
      (N_0 : ℝ) / 100 < (((P_raw c H eA eB φ w).filter fun p =>
        Q_max < c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p).card : ℝ)
  have hmarkov_pt : ∀ φ : Fin a → Fin n,
      ((Bbad φ).card : ℝ) * ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) ≤
      ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H eA eB φ w0,
        (c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p : ℝ) := by
    intro φ
    calc ((Bbad φ).card : ℝ) * ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23)
        = ∑ _w ∈ Bbad φ, ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) := by simp
      _ ≤ ∑ w ∈ Bbad φ, ∑ p ∈ P_raw c H eA eB φ w,
            (c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p : ℝ) := by
          refine Finset.sum_le_sum fun w hw => ?_
          let Bv := (P_raw c H eA eB φ w).filter fun p =>
            Q_max < c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p
          have hcard : (N_0 : ℝ) / 100 < (Bv.card : ℝ) := (mem_filter.mp hw).2
          calc (99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23
              = ((N_0 : ℝ) / 100) * ((99 / 100 : ℝ) * ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23)) := by ring
            _ ≤ (Bv.card : ℝ) * (Q_max : ℝ) :=
                mul_le_mul hcard.le hQ_lb (by positivity) (by positivity)
            _ = ∑ _p ∈ Bv, (Q_max : ℝ) := by simp
            _ ≤ ∑ p ∈ Bv, (c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p : ℝ) :=
                Finset.sum_le_sum fun p hp => by exact_mod_cast (mem_filter.mp hp).2.le
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hE_bad : expVal P (fun φ => ((Bbad φ).card : ℝ)) ≤ (b_hi : ℝ) / (5 * d16) := by
    have h1 : expVal P (fun φ => ((Bbad φ).card : ℝ)) *
        ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) ≤
        (b_hi : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 * (L ^ 4 / (1000 * (d : ℝ))) := by
      rw [← expVal_mul_const]
      exact (expVal_mono P hmarkov_pt).trans hE_tot
    have hcoef_pos : 0 < (99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23 := by positivity
    have h2 : expVal P (fun φ => ((Bbad φ).card : ℝ)) ≤
        (b_hi : ℝ) * L ^ 4 * d23 / ((99 / 10 : ℝ) * (d : ℝ)) := by
      rw [← le_div_iff₀ hcoef_pos] at h1
      calc _ ≤ ((b_hi : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 * (L ^ 4 / (1000 * (d : ℝ)))) /
                ((99 / 10000 : ℝ) * (N_0 : ℝ) ^ 2 * (D_0 : ℝ) ^ 2 / d23) := h1
        _ = (b_hi : ℝ) * L ^ 4 * d23 / ((99 / 10 : ℝ) * (d : ℝ)) := by
            field_simp [hN0_pos.ne', hD0_pos.ne', hd23_pos.ne', hd_pos.ne']; ring
    have h3 : (b_hi : ℝ) * L ^ 4 * d23 / ((99 / 10 : ℝ) * (d : ℝ)) ≤ (b_hi : ℝ) / (5 * d16) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hL4_d16 : 5 * L ^ 4 * d16 ≤ (99 / 10 : ℝ) * d16 ^ 2 := by
        have h1' : 5 * L ^ 4 ≤ (99 / 10 : ℝ) * L ^ 7 := by
          have hL3 : (1 : ℝ) ≤ L ^ 3 := one_le_pow₀ (by linarith only [hL249])
          calc 5 * L ^ 4 ≤ (99 / 10 : ℝ) * L ^ 4 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (99 / 10 : ℝ) * (L ^ 4 * 1) := by ring
            _ ≤ (99 / 10 : ℝ) * (L ^ 4 * L ^ 3) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL3 (by positivity)) (by norm_num)
            _ = (99 / 10 : ℝ) * L ^ 7 := by ring
        calc 5 * L ^ 4 * d16 ≤ (99 / 10 : ℝ) * L ^ 7 * d16 := by gcongr
          _ ≤ (99 / 10 : ℝ) * d16 * d16 := by gcongr
          _ = (99 / 10 : ℝ) * d16 ^ 2 := by ring
      calc (b_hi : ℝ) * L ^ 4 * d23 * (5 * d16)
          = (b_hi : ℝ) * d23 * (5 * L ^ 4 * d16) := by ring
        _ ≤ (b_hi : ℝ) * d23 * ((99 / 10 : ℝ) * d16 ^ 2) := by gcongr
        _ = (b_hi : ℝ) * ((99 / 10 : ℝ) * (d16 ^ 6)) := by dsimp [d23]; ring
        _ ≤ (b_hi : ℝ) * ((99 / 10 : ℝ) * (d : ℝ)) := by gcongr
    exact h2.trans h3
  rcases exists_le_expVal P (fun φ => ((Bbad φ).card : ℝ)) with ⟨φ, hφ_pos, hφ_bad⟩
  rcases seqProb_support_good c H eA hn ht hd_pos_nat heA_inj hdegB hA_lo hsize_a hmt_n a (le_refl _) φ hφ_pos
    with ⟨hinj, hhi, hlo⟩
  refine ⟨φ, hinj, fun w => ?_, hφ_bad.trans hE_bad⟩
  have hnr := nonrainSet_sdiff_card_le c H eA φ hd_pos_nat heA_inj hdegB hhi hlo w
  have h40k : 40000 * (d : ℝ) * (a_hi : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    calc 40000 * (d : ℝ) * (a_hi : ℝ) * (t : ℝ)
        ≤ 40000 * (d : ℝ) * (14 * (d : ℝ) * L) * (t : ℝ) := by gcongr
      _ = 560000 * L * (d : ℝ) ^ 2 * (t : ℝ) := by ring
      _ ≤ (1500 / (16 * L ^ 3)) * (d : ℝ) ^ 3 * (t : ℝ) := by
          have : 560000 * (16 * L ^ 4) ≤ 1500 * (d : ℝ) := by linarith [hL4_d]
          have hstep := mul_le_mul_of_nonneg_right this (show 0 ≤ (d : ℝ) ^ 2 * (t : ℝ) / (16 * L ^ 3) by positivity)
          have hl : 560000 * (16 * L ^ 4) * ((d : ℝ) ^ 2 * (t : ℝ) / (16 * L ^ 3)) =
              560000 * L * (d : ℝ) ^ 2 * (t : ℝ) := by field_simp [hL_pos.ne']
          have hr : 1500 * (d : ℝ) * ((d : ℝ) ^ 2 * (t : ℝ) / (16 * L ^ 3)) =
              (1500 / (16 * L ^ 3)) * (d : ℝ) ^ 3 * (t : ℝ) := by ring
          linarith
      _ = (1500 * (d : ℝ) ^ 3 / (16 * L ^ 3)) * (t : ℝ) := by ring
      _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hm_lb ht_pos.le
  have h40k_n : 40000 * d * a_hi * t ≤ m * t := by exact_mod_cast h40k
  omega

private lemma stage3_step_bounds {L d16 d t N_0 Δ keep r_0 c_step q N_min : ℝ}
    (hL715 : 715 ≤ L) (hd16_ge : (2 : ℝ) ^ 60 ≤ d16) (hd16_6 : d16 ^ 6 ≤ d)
    (ht1 : 1 ≤ t) (hN0_pos : 0 < N_0) (hL7 : L ^ 7 ≤ d16)
    (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16)
    (hkeep_def : keep = Real.exp (-L / 400))
    (hr0_def : r_0 = 1430 / L)
    (hc_def : c_step = keep / (20 * L ^ 4))
    (hNmin_def : N_min = keep * N_0)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (hΔ_ub : Δ ≤ (1001 / 1000 : ℝ) * d ^ 2 * t)
    (hN0_ge_d16 : d ^ 2 * t * d16 ^ 5 ≤ N_0) :
    c_step * Δ / (N_min / 2) ≤ 1 / 1000000 ∧
    4 * Δ ≤ N_min / 2 ∧
    24 * Δ ≤ c_step ^ 2 * N_min ∧
    1 ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have hd16_pos : 0 < d16 := lt_of_lt_of_le (by positivity) hd16_ge
  have hd16_1 : 1 ≤ d16 := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge
  have hd_ge1 : 1 ≤ d := (one_le_pow₀ hd16_1).trans hd16_6
  have ht_pos : 0 < t := by linarith only [ht1]
  have hkeep_pos : 0 < keep := by rw [hkeep_def]; exact Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := by rw [hkeep_def]; exact Real.exp_le_one_iff.mpr (by linarith only [hL_pos])
  have hkeep_inv_pos : 0 < keep⁻¹ := inv_pos.mpr hkeep_pos
  have hkeep_inv_ge1 : 1 ≤ keep⁻¹ := (one_le_inv₀ hkeep_pos).mpr hkeep_le1
  have hkeep_inv_le_d16 : keep⁻¹ ≤ d16 := (le_self_pow₀ hkeep_inv_ge1 (by decide : 50 ≠ 0)).trans hkeep_inv50
  have hN_min_pos : 0 < N_min := by rw [hNmin_def]; positivity
  have hΔ_div_Nmin : Δ / N_min ≤ 2 * keep⁻¹ / d16 ^ 5 := by
    rw [div_le_div_iff₀ hN_min_pos (by positivity)]
    have hnn : 0 ≤ d ^ 2 * t * d16 ^ 5 := by positivity
    have h1 : Δ * d16 ^ 5 ≤ 2 * (d ^ 2 * t * d16 ^ 5) :=
      calc Δ * d16 ^ 5 ≤ ((1001 / 1000 : ℝ) * d ^ 2 * t) * d16 ^ 5 :=
              mul_le_mul_of_nonneg_right hΔ_ub (by positivity)
        _ = (1001 / 1000 : ℝ) * (d ^ 2 * t * d16 ^ 5) := by ring
        _ ≤ 2 * (d ^ 2 * t * d16 ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) hnn
    have h2 : 2 * (d ^ 2 * t * d16 ^ 5) ≤ 2 * N_0 := mul_le_mul_of_nonneg_left hN0_ge_d16 (by norm_num)
    have h3 : 2 * N_0 = 2 * keep⁻¹ * N_min := by rw [hNmin_def]; field_simp [hkeep_pos.ne']
    linarith only [h1, h2, h3]
  have hΔ_q : c_step * Δ / (N_min / 2) ≤ 1 / 1000000 := by
    have heq : c_step * Δ / (N_min / 2) = 2 * c_step * (Δ / N_min) := by ring
    rw [heq]
    have hc_pos : 0 < c_step := by rw [hc_def]; positivity
    calc 2 * c_step * (Δ / N_min)
        ≤ 2 * c_step * (2 * keep⁻¹ / d16 ^ 5) := mul_le_mul_of_nonneg_left hΔ_div_Nmin (by positivity)
      _ = 1 / (5 * L ^ 4 * d16 ^ 5) := by rw [hc_def]; field_simp [hkeep_pos.ne', hL_pos.ne', hd16_pos.ne']; ring
      _ ≤ 1 / 1000000 := one_div_le_one_div_of_le (by norm_num) (by
          have hL4 : (1 : ℝ) ≤ L ^ 4 := one_le_pow₀ (by linarith only [hL715])
          have hd5 : (200000 : ℝ) ≤ d16 ^ 5 :=
            ((by norm_num : (200000 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans
              (le_self_pow₀ hd16_1 (by decide : 5 ≠ 0))
          calc (1000000 : ℝ) = 5 * 1 * 200000 := by norm_num
            _ ≤ 5 * L ^ 4 * d16 ^ 5 :=
                mul_le_mul (mul_le_mul_of_nonneg_left hL4 (by norm_num)) hd5 (by norm_num) (by positivity))
  have hΔD : 4 * Δ ≤ N_min / 2 := by
    have h1 : 8 * (Δ / N_min) ≤ 1 := by
      calc 8 * (Δ / N_min) ≤ 8 * (2 * keep⁻¹ / d16 ^ 5) := mul_le_mul_of_nonneg_left hΔ_div_Nmin (by norm_num)
        _ = 16 * keep⁻¹ / d16 ^ 5 := by ring
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by
            have h16 : (16 : ℝ) ≤ d16 ^ 4 :=
              ((by norm_num : (16 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans
                (le_self_pow₀ hd16_1 (by decide : 4 ≠ 0))
            calc 16 * keep⁻¹ ≤ d16 ^ 4 * d16 := mul_le_mul h16 hkeep_inv_le_d16 hkeep_inv_pos.le (by positivity)
              _ = d16 ^ 5 := by ring)
    have h2 := mul_le_mul_of_nonneg_right h1 hN_min_pos.le
    rw [mul_assoc, div_mul_cancel₀ _ hN_min_pos.ne', one_mul] at h2
    linarith only [h2]
  have h24Δ : 24 * Δ ≤ c_step ^ 2 * N_min := by
    have h1 : 24 * (Δ / N_min) ≤ c_step ^ 2 := by
      have h2 : 24 * (2 * keep⁻¹ / d16 ^ 5) ≤ c_step ^ 2 := by
        rw [hc_def, show 24 * (2 * keep⁻¹ / d16 ^ 5) = 48 * keep⁻¹ / d16 ^ 5 by ring,
            show (keep / (20 * L ^ 4)) ^ 2 = keep ^ 2 / (400 * L ^ 8) by ring,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have hL8 : L ^ 8 ≤ d16 ^ 2 := by
          calc L ^ 8 ≤ L ^ 14 := pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 8 ≤ 14)
            _ = (L ^ 7) ^ 2 := by ring
            _ ≤ d16 ^ 2 := pow_le_pow_left₀ (by positivity) hL7 2
        have hkeep3 : keep⁻¹ ^ 3 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 3 ≤ 50)).trans hkeep_inv50
        have h48 : (48 * 400 : ℝ) ≤ d16 ^ 2 :=
          ((by norm_num : (48 * 400 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans
            (le_self_pow₀ hd16_1 (by decide : 2 ≠ 0))
        have hk3_d16 : 1 ≤ keep ^ 3 * d16 := by
          have h := mul_le_mul_of_nonneg_left hkeep3 (show 0 ≤ keep ^ 3 by positivity)
          have hk : keep ^ 3 * keep⁻¹ ^ 3 = 1 := by field_simp [hkeep_pos.ne']
          linarith only [h, hk]
        calc 48 * keep⁻¹ * (400 * L ^ 8)
            = (48 * 400) * keep⁻¹ * L ^ 8 := by ring
          _ ≤ d16 ^ 2 * keep⁻¹ * d16 ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h48 hkeep_inv_pos.le) hL8 (by positivity) (by positivity)
          _ = keep⁻¹ * d16 ^ 4 * 1 := by ring
          _ ≤ keep⁻¹ * d16 ^ 4 * (keep ^ 3 * d16) := mul_le_mul_of_nonneg_left hk3_d16 (by positivity)
          _ = keep ^ 2 * d16 ^ 5 := by field_simp [hkeep_pos.ne']
      exact (mul_le_mul_of_nonneg_left hΔ_div_Nmin (by norm_num)).trans h2
    have h2 := mul_le_mul_of_nonneg_right h1 hN_min_pos.le
    rwa [mul_assoc, div_mul_cancel₀ _ hN_min_pos.ne'] at h2
  have hfloor : 1 ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
    have hL5 : L ^ 5 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 5 ≤ 7)).trans hL7
    have hk2 : keep⁻¹ ^ 2 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 2 ≤ 50)).trans hkeep_inv50
    have hN_ge : 2 * d16 ^ 2 ≤ N_0 := by
      have h2dt : (2 : ℝ) ≤ d ^ 2 * t := by
        have hd2 : (2 : ℝ) ≤ d := ((by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge).trans
          ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
        calc (2 : ℝ) ≤ d := hd2
          _ ≤ d ^ 2 := le_self_pow₀ hd_ge1 (by decide : 2 ≠ 0)
          _ ≤ d ^ 2 * t := le_mul_of_one_le_right (by positivity) ht1
      have hd5 : d16 ^ 2 ≤ d16 ^ 5 := pow_le_pow_right₀ hd16_1 (by decide : 2 ≤ 5)
      calc 2 * d16 ^ 2 ≤ (d ^ 2 * t) * d16 ^ 5 := mul_le_mul h2dt hd5 (by positivity) (by positivity)
        _ ≤ N_0 := hN0_ge_d16
    have hprod : 1 ≤ (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) / L ^ 5 := by
      rw [le_div_iff₀ (by positivity)]
      have hkl : keep ^ 2 * (keep⁻¹ ^ 2 * L ^ 5) = L ^ 5 := by field_simp [hkeep_pos.ne']
      calc (1 : ℝ) * L ^ 5 = L ^ 5 := one_mul _
        _ = keep ^ 2 * (keep⁻¹ ^ 2 * L ^ 5) := hkl.symm
        _ ≤ keep ^ 2 * (d16 * d16) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hk2 hL5 (by positivity) hd16_pos.le) (by positivity)
        _ = (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) := by ring
    have hq_nn : 0 ≤ (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0) := by positivity
    calc (1 : ℝ) ≤ (1 / 2 : ℝ) * (keep ^ 2 * (2 * d16 ^ 2)) / L ^ 5 := hprod
      _ ≤ (14157 / 20000 : ℝ) * (keep ^ 2 * N_0) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul (by norm_num) (mul_le_mul_of_nonneg_left hN_ge (by positivity))
            (by positivity) (by norm_num)
      _ = (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (99 / 100) * (keep * N_0) := by ring
      _ ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
          rw [hc_def, hr0_def, hNmin_def]
          calc (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (99 / 100) * (keep * N_0)
              = (99 / 100) * ((1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) := by ring
            _ ≤ q * ((1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) :=
                mul_le_mul_of_nonneg_right hq_lb hq_nn
            _ = _ := by ring
  exact ⟨hΔ_q, hΔD, h24Δ, hfloor⟩

private lemma stage3_T2_and_bad_bounds {L d e t m N_0 Δ b_hi sCard keep r_0 c_step K q N_min : ℝ}
    (hL_pos : 0 < L) (hd_nn : 0 ≤ d) (hbhi_pos : 0 < b_hi) (_hs_nn : 0 ≤ sCard) (hΔ_nn : 0 ≤ Δ)
    (ht_pos : 0 < t) (hN0_pos : 0 < N_0) (hkeep_pos : 0 < keep)
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4))
    (hK_def : K = L ^ 7 / (60 * keep ^ 2)) (hNmin_def : N_min = keep * N_0)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (hm_div : 1500 * d * e / L ≤ m) (hN0_lb : (96 / 100 : ℝ) * m * t ≤ N_0)
    (hbhi_d_le : b_hi * d ≤ 4 * L * e) (hs_le_bhi : sCard ≤ b_hi)
    (hΔ_ub : Δ ≤ (1001 / 1000 : ℝ) * d ^ 2 * t) :
    1536 * K * c_step ^ 3 ≤ (8 / 100 : ℝ) * (c_step * r_0) * q ∧
    (2 / K) * sCard * Δ ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
  have hT2_mk : 1536 * K * c_step ^ 3 ≤ (8 / 100 : ℝ) * (c_step * r_0) * q := by
    have hlhs : 1536 * K * c_step ^ 3 = (4 / 1250 : ℝ) * keep / L ^ 5 := by
      rw [hK_def, hc_def]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    have hrhs : (8 / 100 : ℝ) * (c_step * r_0) * (99 / 100) = (14157 / 2500 : ℝ) * keep / L ^ 5 := by
      rw [hc_def, hr0_def]; ring
    have hnn : 0 ≤ (8 / 100 : ℝ) * (c_step * r_0) := by rw [hc_def, hr0_def]; positivity
    calc 1536 * K * c_step ^ 3 = (4 / 1250 : ℝ) * keep / L ^ 5 := hlhs
      _ ≤ (14157 / 2500 : ℝ) * keep / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by norm_num) hkeep_pos.le
      _ = (8 / 100 : ℝ) * (c_step * r_0) * (99 / 100) := hrhs.symm
      _ ≤ (8 / 100 : ℝ) * (c_step * r_0) * q := mul_le_mul_of_nonneg_left hq_lb hnn
  have hbad_g : (2 / K) * sCard * Δ ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
    have hS_ub : sCard * Δ ≤ (4004 / 1000 : ℝ) * L * (d * e * t) := by
      calc sCard * Δ
          ≤ b_hi * ((1001 / 1000 : ℝ) * d ^ 2 * t) := mul_le_mul hs_le_bhi hΔ_ub hΔ_nn hbhi_pos.le
        _ = (1001 / 1000 : ℝ) * (b_hi * d) * (d * t) := by ring
        _ ≤ (1001 / 1000 : ℝ) * (4 * L * e) * (d * t) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbhi_d_le (by norm_num))
              (mul_nonneg hd_nn ht_pos.le)
        _ = (4004 / 1000 : ℝ) * L * (d * e * t) := by ring
    have hde_N0 : d * e * t ≤ (L / 1440) * N_0 := by
      rw [show (L / 1440) * N_0 = N_0 * L / 1440 by ring, le_div_iff₀ (by norm_num)]
      have hm1 := (div_le_iff₀ hL_pos).mp hm_div
      calc d * e * t * 1440 = (96 / 100 : ℝ) * (1500 * d * e) * t := by ring
        _ ≤ (96 / 100 : ℝ) * (m * L) * t :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num)) ht_pos.le
        _ = ((96 / 100 : ℝ) * m * t) * L := by ring
        _ ≤ N_0 * L := mul_le_mul_of_nonneg_right hN0_lb hL_pos.le
    have hS_N0 : sCard * Δ ≤ (4004 / 1000 : ℝ) * L * ((L / 1440) * N_0) :=
      hS_ub.trans (mul_le_mul_of_nonneg_left hde_N0 (by positivity))
    have h2K : 2 / K = 120 * keep ^ 2 / L ^ 7 := by
      rw [hK_def]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    have hnn : 0 ≤ (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0) := by positivity
    calc (2 / K) * sCard * Δ = (2 / K) * (sCard * Δ) := by ring
      _ ≤ (120 * keep ^ 2 / L ^ 7) * ((4004 / 1000 : ℝ) * L * ((L / 1440) * N_0)) := by
          rw [h2K]; exact mul_le_mul_of_nonneg_left hS_N0 (by positivity)
      _ = (4004 / 12000 : ℝ) * (keep ^ 2 * N_0) / L ^ 5 := by field_simp [hL_pos.ne']; ring
      _ ≤ (14157 / 20000 : ℝ) * (keep ^ 2 * N_0) / L ^ 5 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (99 / 100) * (keep * N_0) := by ring
      _ ≤ (1 / 100 : ℝ) * (c_step * r_0) * q * N_min := by
          rw [hc_def, hr0_def, hNmin_def]
          calc (1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (99 / 100) * (keep * N_0)
              = (99 / 100) * ((1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) := by ring
            _ ≤ q * ((1 / 100 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) :=
                mul_le_mul_of_nonneg_right hq_lb hnn
            _ = _ := by ring
  exact ⟨hT2_mk, hbad_g⟩

private lemma stage3_hN_mc_bound {L d16 d e t m N_0 Δ b_hi sCard keep r_0 c_step q N_min : ℝ}
    (hL715 : 715 ≤ L) (hd16_ge : (2 : ℝ) ^ 60 ≤ d16) (hd16_6 : d16 ^ 6 ≤ d)
    (hL7 : L ^ 7 ≤ d16) (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16)
    (he_pos : 0 < e) (ht1 : 1 ≤ t) (hbhi_pos : 0 < b_hi) (hs_nn : 0 ≤ sCard) (hΔ_nn : 0 ≤ Δ)
    (hN0_pos : 0 < N_0) (hD0_ub_N0 : N_0 ≤ 2 * ((1001 / 1000 : ℝ) * d * e * t))
    (hkeep_def : keep = Real.exp (-L / 400))
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4)) (hNmin_def : N_min = keep * N_0)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (he_lb : d ^ 2 / (16 * L ^ 2) ≤ e)
    (hm_div : 1500 * d * e / L ≤ m) (hN0_lb : (96 / 100 : ℝ) * m * t ≤ N_0)
    (hbhi_d_le : b_hi * d ≤ 4 * L * e) (hs_le_bhi : sCard ≤ b_hi)
    (hΔ_ub : Δ ≤ (1001 / 1000 : ℝ) * d ^ 2 * t) :
    sCard * Real.exp (-2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 /
        (sCard * Δ ^ 2 + N_0)) < 1 / 3 := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have hd16_pos : 0 < d16 := lt_of_lt_of_le (by positivity) hd16_ge
  have hd16_1 : 1 ≤ d16 := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge
  have hd_ge1 : 1 ≤ d := (one_le_pow₀ hd16_1).trans hd16_6
  have hd_pos : 0 < d := by linarith only [hd_ge1]
  have ht_pos : 0 < t := by linarith only [ht1]
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hkeep_pos : 0 < keep := by rw [hkeep_def]; exact Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := by rw [hkeep_def]; exact Real.exp_le_one_iff.mpr (by linarith only [hL_pos])
  have hkeep_inv_ge1 : 1 ≤ keep⁻¹ := (one_le_inv₀ hkeep_pos).mpr hkeep_le1
  have hden_ub : sCard * Δ ^ 2 + N_0 ≤ 10 * L * d ^ 3 * e * t ^ 2 := by
    have h1 : sCard * Δ ^ 2 ≤ 5 * L * d ^ 3 * e * t ^ 2 := by
      calc sCard * Δ ^ 2
          ≤ b_hi * ((1001 / 1000 : ℝ) * d ^ 2 * t) ^ 2 :=
            mul_le_mul hs_le_bhi (pow_le_pow_left₀ hΔ_nn hΔ_ub 2) (by positivity) hbhi_pos.le
        _ = (1001 / 1000 : ℝ) ^ 2 * (b_hi * d) * (d ^ 3 * t ^ 2) := by ring
        _ ≤ (1001 / 1000 : ℝ) ^ 2 * (4 * L * e) * (d ^ 3 * t ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbhi_d_le (by positivity)) (by positivity)
        _ = (4 * (1001 / 1000 : ℝ) ^ 2) * (L * d ^ 3 * e * t ^ 2) := by ring
        _ ≤ 5 * (L * d ^ 3 * e * t ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 5 * L * d ^ 3 * e * t ^ 2 := by ring
    have h2 : N_0 ≤ 5 * L * d ^ 3 * e * t ^ 2 := by
      have h1L : (1 : ℝ) ≤ L := by linarith only [hL715]
      have h1d : (1 : ℝ) ≤ d ^ 2 := one_le_pow₀ hd_ge1
      have h1Ld : (1 : ℝ) ≤ L * d ^ 2 := by
        simpa only [one_mul] using mul_le_mul h1L h1d (by norm_num : (0 : ℝ) ≤ 1) hL_pos.le
      have hprod1 : (1 : ℝ) ≤ L * d ^ 2 * t := by
        simpa only [one_mul] using mul_le_mul h1Ld ht1 (by norm_num : (0 : ℝ) ≤ 1) (mul_nonneg hL_pos.le (sq_nonneg d))
      calc N_0 ≤ 2 * ((1001 / 1000 : ℝ) * d * e * t) := hD0_ub_N0
        _ = (2002 / 1000 : ℝ) * (d * e * t) := by ring
        _ ≤ 5 * (d * e * t) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 5 * (d * e * t) * 1 := by ring
        _ ≤ 5 * (d * e * t) * (L * d ^ 2 * t) := mul_le_mul_of_nonneg_left hprod1 (by positivity)
        _ = 5 * L * d ^ 3 * e * t ^ 2 := by ring
    linarith only [h1, h2]
  have hnum_lb : 10 * keep ^ 4 / L ^ 10 * N_0 ^ 2 ≤
      2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 := by
    have hnn : 0 ≤ (1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0) := by positivity
    have h2 : (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0 ≤
        (1 / 20 : ℝ) * (c_step * r_0) * q * N_min := by
      rw [hc_def, hr0_def, hNmin_def]
      calc (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0
          = (99 / 100) * ((1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) := by ring
        _ ≤ q * ((1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) :=
            mul_le_mul_of_nonneg_right hq_lb hnn
        _ = _ := by ring
    calc 10 * keep ^ 4 / L ^ 10 * N_0 ^ 2
        = 10 * (keep ^ 4 / L ^ 10 * N_0 ^ 2) := by ring
      _ ≤ (2 * (14157 / 4000 : ℝ) ^ 2) * (keep ^ 4 / L ^ 10 * N_0 ^ 2) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 2 * ((14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0) ^ 2 := by ring
      _ ≤ 2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2 2) (by norm_num)
  set u : ℝ := 2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 / (sCard * Δ ^ 2 + N_0)
  have hu_nn : 0 ≤ u := by positivity
  set X : ℝ := 4 * L * e / d
  have hX_pos : 0 < X := by positivity
  have hS_le_X : sCard ≤ X := hs_le_bhi.trans ((le_div_iff₀ hd_pos).mpr hbhi_d_le)
  have hX_ge_d16 : d16 ^ 5 / 4 ≤ X := by
    have hstep : d16 ^ 5 / 4 ≤ d / (4 * L) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc d16 ^ 5 * (4 * L) = 4 * (d16 ^ 5 * L) := by ring
        _ ≤ 4 * (d16 ^ 5 * d16) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hL_le_d16 (by positivity)) (by norm_num)
        _ = d16 ^ 6 * 4 := by ring
        _ ≤ d * 4 := mul_le_mul_of_nonneg_right hd16_6 (by norm_num)
    have h2 : d / (4 * L) ≤ X := by
      calc d / (4 * L) = 4 * L * (d ^ 2 / (16 * L ^ 2)) / d := by field_simp [hL_pos.ne', hd_pos.ne']; ring
        _ ≤ 4 * L * e / d := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left he_lb (by positivity)) hd_pos.le
    exact hstep.trans h2
  have hu_ge : X / d16 ^ 3 ≤ u := by
    have hN0_sq : (1440 / L) ^ 2 * d ^ 2 * e ^ 2 * t ^ 2 ≤ N_0 ^ 2 := by
      have h1 : (1440 / L) * d * e * t ≤ N_0 := by
        calc (1440 / L) * d * e * t
            = (96 / 100 : ℝ) * (1500 * d * e / L) * t := by ring
          _ ≤ (96 / 100 : ℝ) * m * t :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num)) ht_pos.le
          _ ≤ N_0 := hN0_lb
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have heq : ((1440 / L) * d * e * t) ^ 2 = (1440 / L) ^ 2 * d ^ 2 * e ^ 2 * t ^ 2 := by ring
      linarith only [hsq, heq]
    have hratio : X / d16 ^ 3 ≤
        (10 * keep ^ 4 / L ^ 10 * ((1440 / L) ^ 2 * d ^ 2 * e ^ 2 * t ^ 2)) /
        (10 * L * d ^ 3 * e * t ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : X * (10 * L * d ^ 3 * e * t ^ 2) = 40 * L ^ 2 * d ^ 2 * e ^ 2 * t ^ 2 := by
        dsimp [X]; field_simp [hd_pos.ne']; ring
      have h2 : (10 * keep ^ 4 / L ^ 10 * ((1440 / L) ^ 2 * d ^ 2 * e ^ 2 * t ^ 2)) * d16 ^ 3 =
          (10 * 1440 ^ 2) * (keep ^ 4 * d16 ^ 3 / L ^ 12) * d ^ 2 * e ^ 2 * t ^ 2 := by ring
      rw [h1, h2]
      have h3 : 40 * L ^ 2 ≤ (10 * 1440 ^ 2) * (keep ^ 4 * d16 ^ 3 / L ^ 12) := by
        rw [show (10 * 1440 ^ 2 : ℝ) * (keep ^ 4 * d16 ^ 3 / L ^ 12) =
            10 * 1440 ^ 2 * keep ^ 4 * d16 ^ 3 / L ^ 12 by ring,
            le_div_iff₀ (by positivity)]
        have hk4 : keep⁻¹ ^ 4 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 4 ≤ 50)).trans hkeep_inv50
        have hL14 : L ^ 14 ≤ d16 ^ 2 := by
          calc L ^ 14 = (L ^ 7) ^ 2 := by ring
            _ ≤ d16 ^ 2 := pow_le_pow_left₀ (by positivity) hL7 2
        have hprod : 40 * (keep⁻¹ ^ 4 * L ^ 14) ≤ (10 * 1440 ^ 2) * (d16 * d16 ^ 2) :=
          mul_le_mul (by norm_num) (mul_le_mul hk4 hL14 (by positivity) hd16_pos.le) (by positivity) (by norm_num)
        have hmul := mul_le_mul_of_nonneg_left hprod (show 0 ≤ keep ^ 4 by positivity)
        have hl : keep ^ 4 * (40 * (keep⁻¹ ^ 4 * L ^ 14)) = 40 * L ^ 2 * L ^ 12 := by
          field_simp [hkeep_pos.ne']
        have hr : keep ^ 4 * ((10 * 1440 ^ 2) * (d16 * d16 ^ 2)) =
            10 * 1440 ^ 2 * keep ^ 4 * d16 ^ 3 := by ring
        linarith only [hmul, hl, hr]
      have hmul := mul_le_mul_of_nonneg_right h3 (show 0 ≤ d ^ 2 * e ^ 2 * t ^ 2 by positivity)
      linarith only [hmul]
    have hmid : (10 * keep ^ 4 / L ^ 10 * ((1440 / L) ^ 2 * d ^ 2 * e ^ 2 * t ^ 2)) /
        (10 * L * d ^ 3 * e * t ^ 2) ≤ u :=
      div_le_div₀ (by positivity) ((mul_le_mul_of_nonneg_left hN0_sq (by positivity)).trans hnum_lb)
        (by positivity) hden_ub
    exact hratio.trans hmid
  have hexp_u : 3 * X < Real.exp u := by
    have htay : u ^ 4 / (Nat.factorial 4 : ℝ) ≤ Real.exp u := Real.pow_div_factorial_le_exp u hu_nn 4
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num
    rw [hfac] at htay
    have h3X : 3 * X < (X / d16 ^ 3) ^ 4 / 24 := by
      have hX3 : (d16 ^ 5 / 4) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (by positivity) hX_ge_d16 3
      have hbig : (4608 : ℝ) < d16 ^ 3 :=
        calc (4608 : ℝ) < (2 : ℝ) ^ 60 := by norm_num
          _ ≤ d16 := hd16_ge
          _ ≤ d16 ^ 3 := le_self_pow₀ hd16_1 (by decide : 3 ≠ 0)
      have hlt1 : 3 * X < X * (d16 ^ 3 / 1536) := by
        have := mul_lt_mul_of_pos_left (show (3 : ℝ) < d16 ^ 3 / 1536 by linarith only [hbig]) hX_pos
        linarith only [this]
      calc 3 * X < X * (d16 ^ 3 / 1536) := hlt1
        _ = X * ((d16 ^ 5 / 4) ^ 3 / d16 ^ 12) / 24 := by field_simp [hd16_pos.ne']; ring
        _ ≤ X * (X ^ 3 / d16 ^ 12) / 24 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hX3 (by positivity)) hX_pos.le) (by norm_num)
        _ = (X / d16 ^ 3) ^ 4 / 24 := by ring
    exact lt_of_lt_of_le h3X
      ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu_ge 4) (by norm_num)).trans htay)
  have hneg : -2 * ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) ^ 2 / (sCard * Δ ^ 2 + N_0) = -u := by
    dsimp [u]; ring
  rw [hneg, Real.exp_neg]
  calc sCard * (Real.exp u)⁻¹
      ≤ X * (Real.exp u)⁻¹ := mul_le_mul_of_nonneg_right hS_le_X (inv_nonneg.mpr (Real.exp_pos _).le)
    _ = X / Real.exp u := by ring
    _ < 1 / 3 := by rw [div_lt_div_iff₀ (Real.exp_pos _) (by norm_num)]; linarith only [hexp_u]

private lemma stage3_hZ_mk_bound {L d16 d t N_0 D_0 Δ Q_max keep r_0 c_step K q N_min : ℝ}
    (hL715 : 715 ≤ L) (hd16_ge : (2 : ℝ) ^ 60 ≤ d16) (hd16_6 : d16 ^ 6 ≤ d)
    (ht1 : 1 ≤ t) (hN0_pos : 0 < N_0) (hD0_nn : 0 ≤ D_0) (hQ_nn : 0 ≤ Q_max)
    (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16) (h10e9_L18 : (10 ^ 9 : ℝ) * L ^ 18 ≤ d16 ^ 3)
    (hkeep_def : keep = Real.exp (-L / 400))
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4))
    (hK_def : K = L ^ 7 / (60 * keep ^ 2)) (hNmin_def : N_min = keep * N_0)
    (hq_lb : (99 / 100 : ℝ) ≤ q)
    (hΔ_ge1 : 1 ≤ Δ) (hΔ_ub : Δ ≤ (1001 / 1000 : ℝ) * d ^ 2 * t)
    (hN0_ge_d16 : d ^ 2 * t * d16 ^ 5 ≤ N_0)
    (hD0_div_N0_le : D_0 / N_0 ≤ L / 1430)
    (hQ_le : Q_max ≤ N_0 * D_0 ^ 2 / d16 ^ 4) :
    K * (N_0 * (D_0 + (2 * c_step) * Δ * D_0 +
        (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max))) /
      (((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
        ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2) ≤ 1 / 3 := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have hd16_pos : 0 < d16 := lt_of_lt_of_le (by positivity) hd16_ge
  have hd16_1 : 1 ≤ d16 := (by norm_num : (1 : ℝ) ≤ (2 : ℝ) ^ 60).trans hd16_ge
  have hd_ge1 : 1 ≤ d := (one_le_pow₀ hd16_1).trans hd16_6
  have hkeep_pos : 0 < keep := by rw [hkeep_def]; exact Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := by rw [hkeep_def]; exact Real.exp_le_one_iff.mpr (by linarith only [hL_pos])
  have hkeep_inv_ge1 : 1 ≤ keep⁻¹ := (one_le_inv₀ hkeep_pos).mpr hkeep_le1
  have hΔ_nn : 0 ≤ Δ := by linarith only [hΔ_ge1]
  have hden_ge : ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * N_0 ^ 3 ≤
      ((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
        ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2 := by
    have hnn1 : 0 ≤ (1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0) := by positivity
    have h1 : (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0 ≤
        (1 / 20 : ℝ) * (c_step * r_0) * q * N_min := by
      rw [hc_def, hr0_def, hNmin_def]
      calc (14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0
          = (99 / 100) * ((1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) := by ring
        _ ≤ q * ((1 / 20 : ℝ) * ((keep / (20 * L ^ 4)) * (1430 / L)) * (keep * N_0)) :=
            mul_le_mul_of_nonneg_right hq_lb hnn1
        _ = _ := by ring
    have hnn2 : 0 ≤ (1 / 10 : ℝ) * (keep / (20 * L ^ 4)) * (99 / 100 : ℝ) * (keep * N_0) := by positivity
    have h2 : (9801 / 2000000 : ℝ) * keep ^ 2 / L ^ 4 * N_0 ≤
        (1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min := by
      rw [hc_def, hNmin_def]
      calc (9801 / 2000000 : ℝ) * keep ^ 2 / L ^ 4 * N_0
          = (99 / 100) * ((1 / 10 : ℝ) * (keep / (20 * L ^ 4)) * (99 / 100 : ℝ) * (keep * N_0)) := by ring
        _ ≤ q * ((1 / 10 : ℝ) * (keep / (20 * L ^ 4)) * (99 / 100 : ℝ) * (keep * N_0)) :=
            mul_le_mul_of_nonneg_right hq_lb hnn2
        _ = _ := by ring
    calc ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * N_0 ^ 3
        = (8 / 100000 : ℝ) * (keep ^ 6 / L ^ 13 * N_0 ^ 3) := by ring
      _ ≤ ((14157 / 4000 : ℝ) * (9801 / 2000000 : ℝ) ^ 2) * (keep ^ 6 / L ^ 13 * N_0 ^ 3) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = ((14157 / 4000 : ℝ) * keep ^ 2 / L ^ 5 * N_0) *
            ((9801 / 2000000 : ℝ) * keep ^ 2 / L ^ 4 * N_0) ^ 2 := by ring
      _ ≤ _ := mul_le_mul h1 (pow_le_pow_left₀ (by positivity) h2 2) (by positivity)
          (by rw [hc_def, hr0_def, hNmin_def]; positivity)
  have hK_div : K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) ≤ 209 * L ^ 20 * keep⁻¹ ^ 8 := by
    have heq : K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) = (625 / 3 : ℝ) * L ^ 20 * keep⁻¹ ^ 8 := by
      rw [hK_def]; field_simp [hkeep_pos.ne', hL_pos.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)
  have hk8 : keep⁻¹ ^ 8 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 8 ≤ 50)).trans hkeep_inv50
  have hM_le : 209 * L ^ 18 * keep⁻¹ ^ 8 / d16 ^ 4 ≤ 1 / 1000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc 209 * L ^ 18 * keep⁻¹ ^ 8 * 1000
        = (209000 * L ^ 18) * keep⁻¹ ^ 8 := by ring
      _ ≤ (10 ^ 9 * L ^ 18) * d16 :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hk8 (by positivity) (by positivity)
      _ ≤ d16 ^ 3 * d16 := mul_le_mul_of_nonneg_right h10e9_L18 hd16_pos.le
      _ = 1 * d16 ^ 4 := by ring
  have hN0_ge_d16_5 : d16 ^ 5 ≤ N_0 := by
    have h1dt : (1 : ℝ) ≤ d ^ 2 * t := by
      simpa only [one_mul] using mul_le_mul (one_le_pow₀ hd_ge1 (n := 2)) ht1 (by norm_num : (0 : ℝ) ≤ 1) (sq_nonneg d)
    exact (le_mul_of_one_le_left (by positivity) h1dt).trans hN0_ge_d16
  have hΔ_div_N0 : Δ / N_0 ≤ 2 / d16 ^ 5 := by
    rw [div_le_div_iff₀ hN0_pos (by positivity)]
    have hnn : 0 ≤ d ^ 2 * t * d16 ^ 5 := by positivity
    calc Δ * d16 ^ 5 ≤ ((1001 / 1000 : ℝ) * d ^ 2 * t) * d16 ^ 5 :=
            mul_le_mul_of_nonneg_right hΔ_ub (by positivity)
      _ = (1001 / 1000 : ℝ) * (d ^ 2 * t * d16 ^ 5) := by ring
      _ ≤ 2 * (d ^ 2 * t * d16 ^ 5) := mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ ≤ 2 * N_0 := mul_le_mul_of_nonneg_left hN0_ge_d16 (by norm_num)
  have hcoef_c : 4 * (2 * c_step) / N_min = (2 / 5 : ℝ) / (L ^ 4 * N_0) := by
    rw [hc_def, hNmin_def]; field_simp [hkeep_pos.ne', hL_pos.ne', hN0_pos.ne']; ring
  have h2c : 2 * c_step = keep / (10 * L ^ 4) := by rw [hc_def]; ring
  have hL3 : L ^ 3 ≤ d16 := by
    have hL18_le : (L ^ 6) ^ 3 ≤ d16 ^ 3 := by
      calc (L ^ 6) ^ 3 = L ^ 18 := by ring
        _ ≤ 10 ^ 9 * L ^ 18 := le_mul_of_one_le_left (by positivity) (by norm_num)
        _ ≤ d16 ^ 3 := h10e9_L18
    have hL6 : L ^ 6 ≤ d16 := by
      by_contra hlt; push Not at hlt
      exact not_le_of_gt (pow_lt_pow_left₀ hlt hd16_pos.le (by decide : 3 ≠ 0)) hL18_le
    exact (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 3 ≤ 6)).trans hL6
  have ht1' : 209 * L ^ 20 * keep⁻¹ ^ 8 * D_0 / N_0 ^ 2 ≤ 1 / 15 := by
    calc 209 * L ^ 20 * keep⁻¹ ^ 8 * D_0 / N_0 ^ 2
        = (209 * L ^ 20 * keep⁻¹ ^ 8 / N_0) * (D_0 / N_0) := by ring
      _ ≤ (209 * L ^ 20 * keep⁻¹ ^ 8 / d16 ^ 5) * (L / 1430) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (by positivity) hN0_ge_d16_5)
            hD0_div_N0_le (by positivity) (by positivity)
      _ = (209 * L ^ 18 * L ^ 3 * keep⁻¹ ^ 8) / (1430 * d16 ^ 5) := by ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hL18 : (209 * 15 : ℝ) * L ^ 18 ≤ 10 ^ 9 * L ^ 18 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            calc 209 * L ^ 18 * L ^ 3 * keep⁻¹ ^ 8 * 15
                = (209 * 15 * L ^ 18) * L ^ 3 * keep⁻¹ ^ 8 := by ring
              _ ≤ (10 ^ 9 * L ^ 18) * d16 * d16 :=
                  mul_le_mul (mul_le_mul hL18 hL3 (by positivity) (by positivity)) hk8 (by positivity) (by positivity)
              _ ≤ d16 ^ 3 * d16 * d16 :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h10e9_L18 hd16_pos.le) hd16_pos.le
              _ = d16 ^ 5 := by ring
              _ ≤ 1430 * d16 ^ 5 := by linarith only [show (0 : ℝ) ≤ d16 ^ 5 by positivity]
              _ = 1 * (1430 * d16 ^ 5) := (one_mul _).symm
  have ht2 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 * c_step) * Δ * D_0) / N_0 ^ 2 ≤ 1 / 15 := by
    rw [h2c]
    have hkeep_s : keep⁻¹ ^ 8 * keep = keep⁻¹ ^ 7 := by field_simp [hkeep_pos.ne']
    have hk7 : keep⁻¹ ^ 7 ≤ d16 := (pow_le_pow_right₀ hkeep_inv_ge1 (by decide : 7 ≤ 50)).trans hkeep_inv50
    calc _ = (209 / 10 : ℝ) * (L ^ 16 * (keep⁻¹ ^ 8 * keep)) * (D_0 / N_0) * (Δ / N_0) := by
            field_simp [hL_pos.ne', hN0_pos.ne']
      _ ≤ (209 / 10 : ℝ) * (L ^ 16 * d16) * (L / 1430) * (2 / d16 ^ 5) := by
            rw [hkeep_s]
            exact mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk7 (by positivity)) (by norm_num))
                hD0_div_N0_le (by positivity) (by positivity))
              hΔ_div_N0 (by positivity) (by positivity)
      _ = (418 / 14300 : ℝ) * L ^ 17 / d16 ^ 4 := by field_simp [hd16_pos.ne']; ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have hL17 : L ^ 17 ≤ L ^ 18 := pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 17 ≤ 18)
            have h1 : (418 / 14300 : ℝ) * 15 * L ^ 17 ≤ d16 ^ 3 :=
              (mul_le_mul (by norm_num : (418 / 14300 : ℝ) * 15 ≤ 10 ^ 9) hL17 (by positivity) (by norm_num)).trans h10e9_L18
            have h2 : d16 ^ 3 ≤ d16 ^ 4 := pow_le_pow_right₀ hd16_1 (by decide : 3 ≤ 4)
            linarith only [h1, h2]
  have ht3 : 209 * L ^ 20 * keep⁻¹ ^ 8 *
      ((4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2)) / N_0 ^ 2 ≤ 1 / 15 := by
    rw [hcoef_c]
    calc _ = (209 * (4 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * (D_0 / N_0) ^ 2 * (Δ / N_0) := by
            field_simp [hL_pos.ne', hN0_pos.ne']; ring
      _ ≤ (209 * (4 / 5 : ℝ)) * L ^ 16 * d16 * (L / 1430) ^ 2 * (2 / d16 ^ 5) :=
          mul_le_mul
            (mul_le_mul (mul_le_mul_of_nonneg_left hk8 (by positivity))
              (pow_le_pow_left₀ (by positivity) hD0_div_N0_le 2) (by positivity) (by positivity))
            hΔ_div_N0 (by positivity) (by positivity)
      _ = (209 * (8 / 5 : ℝ) / 1430 ^ 2) * L ^ 18 / d16 ^ 4 := by field_simp [hd16_pos.ne']; ring
      _ ≤ 1 / 15 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have h1 := (mul_le_mul_of_nonneg_right (by norm_num : (209 * (8 / 5 : ℝ) / 1430 ^ 2) * 15 ≤ 10 ^ 9)
              (show 0 ≤ L ^ 18 by positivity)).trans h10e9_L18
            have h2 : d16 ^ 3 ≤ d16 ^ 4 := pow_le_pow_right₀ hd16_1 (by decide : 3 ≤ 4)
            linarith only [h1, h2]
  have ht4 : 209 * L ^ 20 * keep⁻¹ ^ 8 *
      ((4 * (2 * c_step) / N_min) * D_0 ^ 2) / N_0 ^ 2 ≤ 1 / 15 := by
    have hle : D_0 ^ 2 ≤ 2 * Δ * D_0 ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg D_0) (by linarith only [hΔ_ge1])
    have hc_nn : 0 ≤ 4 * (2 * c_step) / N_min := by rw [hcoef_c]; positivity
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle hc_nn) (by positivity)) (by positivity)).trans ht3
  have ht5 : 209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * Q_max) / N_0 ^ 2 ≤ 1 / 15 := by
    rw [hcoef_c]
    calc _ ≤ 209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 / 5 : ℝ) / (L ^ 4 * N_0) * (N_0 * D_0 ^ 2 / d16 ^ 4)) / N_0 ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_le (by positivity)) (by positivity)) (by positivity)
      _ = (209 * (2 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * (D_0 / N_0) ^ 2 / d16 ^ 4 := by
            field_simp [hL_pos.ne', hN0_pos.ne', hd16_pos.ne']
      _ ≤ (209 * (2 / 5 : ℝ)) * L ^ 16 * keep⁻¹ ^ 8 * (L / 1430) ^ 2 / d16 ^ 4 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hD0_div_N0_le 2) (by positivity)) (by positivity)
      _ = ((2 / 5 : ℝ) / 1430 ^ 2) * (209 * L ^ 18 * keep⁻¹ ^ 8 / d16 ^ 4) := by ring
      _ ≤ ((2 / 5 : ℝ) / 1430 ^ 2) * (1 / 1000) := mul_le_mul_of_nonneg_left hM_le (by positivity)
      _ ≤ 1 / 15 := by norm_num
  have hfac : 209 * L ^ 20 * keep⁻¹ ^ 8 * (D_0 + (2 * c_step) * Δ * D_0 +
      (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) / N_0 ^ 2 ≤ 1 / 3 := by
    have hsplit : 209 * L ^ 20 * keep⁻¹ ^ 8 * (D_0 + (2 * c_step) * Δ * D_0 +
        (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) / N_0 ^ 2 =
        209 * L ^ 20 * keep⁻¹ ^ 8 * D_0 / N_0 ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((2 * c_step) * Δ * D_0) / N_0 ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2)) / N_0 ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * D_0 ^ 2) / N_0 ^ 2 +
        209 * L ^ 20 * keep⁻¹ ^ 8 * ((4 * (2 * c_step) / N_min) * Q_max) / N_0 ^ 2 := by ring
    linarith only [hsplit, ht1', ht2, ht3, ht4, ht5]
  have hnum_nn : 0 ≤ N_0 * (D_0 + (2 * c_step) * Δ * D_0 +
      (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) := by
    rw [hcoef_c, hc_def]; positivity
  calc K * (N_0 * (D_0 + (2 * c_step) * Δ * D_0 +
          (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max))) /
        (((1 / 20 : ℝ) * (c_step * r_0) * q * N_min) *
          ((1 / 10 : ℝ) * c_step * (99 / 100 : ℝ) * q * N_min) ^ 2)
      ≤ K * (N_0 * (D_0 + (2 * c_step) * Δ * D_0 +
          (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max))) /
        (((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13) * N_0 ^ 3) :=
        div_le_div₀ (by rw [hK_def]; positivity) le_rfl (by positivity) hden_ge
    _ = (K / ((8 / 100000 : ℝ) * keep ^ 6 / L ^ 13)) *
          ((D_0 + (2 * c_step) * Δ * D_0 +
            (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) / N_0 ^ 2) := by
        field_simp [hN0_pos.ne', hkeep_pos.ne', hL_pos.ne']
    _ ≤ (209 * L ^ 20 * keep⁻¹ ^ 8) *
          ((D_0 + (2 * c_step) * Δ * D_0 +
            (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) / N_0 ^ 2) :=
        mul_le_mul_of_nonneg_right hK_div (by rw [hcoef_c, hc_def]; positivity)
    _ = 209 * L ^ 20 * keep⁻¹ ^ 8 * (D_0 + (2 * c_step) * Δ * D_0 +
          (4 * (2 * c_step) / N_min) * (2 * Δ * D_0 ^ 2 + D_0 ^ 2 + Q_max)) / N_0 ^ 2 := by ring
    _ ≤ 1 / 3 := hfac

private lemma stage3_solve_nibble_abs {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b_hi : ℕ}
    (S_init : Finset (Fin b_hi)) (P_init : Fin b_hi → Finset V)
    (N_0 D_0 Δ Q_max : ℕ)
    (rd0 : RoundData G S_init P_init N_0 D_0 Δ Q_max)
    {L d16 d e t m keep r_0 c_step K N_min : ℝ} {T : ℕ} {q : ℝ}
    (hL715 : 715 ≤ L) (hd16_ge : (2 : ℝ) ^ 60 ≤ d16) (hd16_6 : d16 ^ 6 ≤ d)
    (hL7 : L ^ 7 ≤ d16) (hkeep_inv50 : keep⁻¹ ^ 50 ≤ d16)
    (h10e9_L18 : (10 ^ 9 : ℝ) * L ^ 18 ≤ d16 ^ 3)
    (he_pos : 0 < e) (ht1 : 1 ≤ t) (hbhi_pos : 0 < (b_hi : ℝ))
    (hd_pos : 0 < d) (hN0_pos : 0 < (N_0 : ℝ)) (hD0_pos : 0 < (D_0 : ℝ))
    (hkeep_def : keep = Real.exp (-L / 400))
    (hr0_def : r_0 = 1430 / L) (hc_def : c_step = keep / (20 * L ^ 4))
    (hK_def : K = L ^ 7 / (60 * keep ^ 2)) (hNmin_def : N_min = keep * (N_0 : ℝ))
    (hq_def : q = RoundData.qTarget c_step)
    (hT_def : T = Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) + 1)
    (hD0_ub : (D_0 : ℝ) ≤ (1001 / 1000 : ℝ) * d * e * t)
    (hN0_lt_2D0 : (N_0 : ℝ) < 2 * (D_0 : ℝ))
    (hN0_lb : (96 / 100 : ℝ) * m * t ≤ (N_0 : ℝ))
    (he_lb : d ^ 2 / (16 * L ^ 2) ≤ e)
    (hm_div : 1500 * d * e / L ≤ m)
    (hbhi_d_le : (b_hi : ℝ) * d ≤ 4 * L * e)
    (hS_le_bhi : (S_init.card : ℝ) ≤ (b_hi : ℝ))
    (hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ))
    (hΔ_ub : (Δ : ℝ) ≤ (1001 / 1000 : ℝ) * d ^ 2 * t)
    (hN0_ge_d16 : d ^ 2 * t * d16 ^ 5 ≤ (N_0 : ℝ))
    (hr0_init : r_0 ≤ (N_0 : ℝ) / (D_0 : ℝ))
    (hD0_div_N0_le : (D_0 : ℝ) / (N_0 : ℝ) ≤ L / 1430)
    (hQ_le : (Q_max : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d16 ^ 4) :
    ∃ f : Fin b_hi → V,
      (∀ w ∈ S_init, f w ∈ P_init w) ∧
      (∀ w₁ ∈ S_init, ∀ w₂ ∈ S_init, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  have hL_pos : 0 < L := by linarith only [hL715]
  have ht_pos : 0 < t := by linarith only [ht1]
  have hkeep_pos : 0 < keep := by rw [hkeep_def]; exact Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := by rw [hkeep_def]; exact Real.exp_le_one_iff.mpr (by linarith only [hL_pos])
  have hc_pos : 0 < c_step := by rw [hc_def]; positivity
  have hc_ub : c_step ≤ 1 / 200 := by
    rw [hc_def, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL4 : (10 : ℝ) ≤ L ^ 4 :=
      ((by norm_num : (10 : ℝ) ≤ 715).trans hL715).trans (le_self_pow₀ (by linarith only [hL715]) (by decide : 4 ≠ 0))
    linarith only [hkeep_le1, hL4]
  have hK_pos : 1 ≤ K := by
    rw [hK_def, le_div_iff₀ (by positivity)]
    have hL7_ge : (60 : ℝ) ≤ L ^ 7 :=
      ((by norm_num : (60 : ℝ) ≤ 715).trans hL715).trans (le_self_pow₀ (by linarith only [hL715]) (by decide : 7 ≠ 0))
    have hkeep2 : keep ^ 2 ≤ 1 := by
      calc keep ^ 2 = keep * keep := by ring
        _ ≤ 1 * 1 := mul_le_mul hkeep_le1 hkeep_le1 hkeep_pos.le (by norm_num)
        _ = 1 := by ring
    linarith only [hkeep2, hL7_ge]
  have hq_lb : (99 / 100 : ℝ) ≤ q := by
    rw [hq_def]; unfold RoundData.qTarget
    have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by linarith only [Real.add_one_le_exp (-1 / 100 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr (by linarith only [hc_ub]))
  have hN_min_pos : 0 < N_min := by rw [hNmin_def]; positivity
  have hRatio_end : (D_0 : ℝ) / (N_0 : ℝ) - (42 / 100 : ℝ) * c_step * (T : ℝ) ≤ 1 / 2 := by
    have hTc : (T : ℝ) = (Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) : ℝ) + 1 := by
      rw [hT_def]; push_cast; rfl
    have hT_ge : ((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step) ≤ (T : ℝ) := by
      rw [hTc]; exact (Nat.lt_floor_add_one _).le
    have hmul := mul_le_mul_of_nonneg_left hT_ge (show 0 ≤ (42 / 100 : ℝ) * c_step by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (42 / 100 : ℝ) * c_step ≠ 0)] at hmul
    linarith only [hmul]
  have hN_min_le : N_min ≤ ((1 - (42 / 100 : ℝ) * c_step) * q) ^ T * (N_0 : ℝ) := by
    have h1 : Real.exp (-(144 / 100 : ℝ) * c_step) ≤ (1 - (42 / 100 : ℝ) * c_step) * q := by
      rw [hq_def]; exact stage3_exp_step_aux hc_pos hc_ub
    have hT_ub : (T : ℝ) ≤ L / (598 * c_step) := by
      have hTc : (T : ℝ) = (Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) : ℝ) + 1 := by
        rw [hT_def]; push_cast; rfl
      rw [hTc]
      exact stage3_T_ub_aux hc_pos hc_ub hL715
        ((div_le_div_iff₀ (by norm_num) hN0_pos).mpr (by linarith only [hN0_lt_2D0])) hD0_div_N0_le
    have hexp_le : -L / 400 ≤ (-(144 / 100 : ℝ) * c_step) * (T : ℝ) :=
      stage3_exp_le_aux hc_pos hL_pos hT_ub
    calc N_min = Real.exp (-L / 400) * (N_0 : ℝ) := by rw [hNmin_def, hkeep_def]
      _ ≤ Real.exp ((-(144 / 100 : ℝ) * c_step) * (T : ℝ)) * (N_0 : ℝ) :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) hN0_pos.le
      _ = (Real.exp (-(144 / 100 : ℝ) * c_step)) ^ T * (N_0 : ℝ) := by
          rw [← Real.exp_nat_mul]; congr 2; ring
      _ ≤ ((1 - (42 / 100 : ℝ) * c_step) * q) ^ T * (N_0 : ℝ) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le h1 T) hN0_pos.le
  have ⟨hΔ_q, hΔD, h24Δ, hfloor⟩ :=
    stage3_step_bounds hL715 hd16_ge hd16_6 ht1 hN0_pos hL7 hkeep_inv50 hkeep_def hr0_def hc_def hNmin_def hq_lb hΔ_ub hN0_ge_d16
  have ⟨hT2_mk, hbad_g⟩ :=
    stage3_T2_and_bad_bounds hL_pos hd_pos.le hbhi_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) ht_pos hN0_pos hkeep_pos
      hr0_def hc_def hK_def hNmin_def hq_lb hm_div hN0_lb hbhi_d_le hS_le_bhi hΔ_ub
  have hN_mc :=
    stage3_hN_mc_bound hL715 hd16_ge hd16_6 hL7 hkeep_inv50 he_pos ht1 hbhi_pos (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) hN0_pos (hN0_lt_2D0.le.trans (mul_le_mul_of_nonneg_left hD0_ub (by norm_num)))
      hkeep_def hr0_def hc_def hNmin_def hq_lb he_lb hm_div hN0_lb hbhi_d_le hS_le_bhi hΔ_ub
  have hZ_mk :=
    stage3_hZ_mk_bound hL715 hd16_ge hd16_6 ht1 hN0_pos hD0_pos.le (Nat.cast_nonneg _) hkeep_inv50 h10e9_L18
      hkeep_def hr0_def hc_def hK_def hNmin_def hq_lb hΔ_ge1 hΔ_ub hN0_ge_d16 hD0_div_N0_le hQ_le
  exact locally_sparse_it_nibble G T S_init P_init N_0 D_0 Δ Q_max rd0
    hc_pos hc_ub hK_pos (by rw [hr0_def]; positivity) hr0_init hN_min_pos (by rwa [← hq_def])
    hΔ_q hΔD h24Δ (by rwa [← hq_def]) (by rwa [← hq_def]) (by rwa [← hq_def])
    (by rwa [← hq_def]) (by rwa [← hq_def]) hRatio_end

private lemma stage3_solve_nibble {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {b_hi d e m t : ℕ}
    (S_init : Finset (Fin b_hi)) (P_init : Fin b_hi → Finset V)
    (N_0 D_0 Δ Q_max : ℕ)
    (rd0 : RoundData G S_init P_init N_0 D_0 Δ Q_max)
    (hd : d0Nat ≤ d)
    (ht : 1 ≤ t)
    (he_lb : (d : ℝ) ^ 2 / (16 * Real.log ((d : ℝ) + 2) ^ 2) ≤ (e : ℝ))
    (hm_div : 1500 * (d : ℝ) * (e : ℝ) / Real.log ((d : ℝ) + 2) ≤ (m : ℝ))
    (hbhi_gt : (d : ℝ) / (4 * Real.log ((d : ℝ) + 2)) < (b_hi : ℝ))
    (hbhi_d_le : (b_hi : ℝ) * (d : ℝ) ≤ 4 * Real.log ((d : ℝ) + 2) * (e : ℝ))
    (hS_le_bhi : S_init.card ≤ b_hi)
    (hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ))
    (_hN0_ub : (N_0 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
    (hD0_eq : D_0 = d * e * t + b_hi)
    (hΔ_eq : Δ = d ^ 2 * t + 1)
    (hQ_eq : Q_max = Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / ((2 : ℝ) ^ (Nat.log 2 d / 6)) ^ 4)) :
    ∃ f : Fin b_hi → V,
      (∀ w ∈ S_init, f w ∈ P_init w) ∧
      (∀ w₁ ∈ S_init, ∀ w₂ ∈ S_init, w₁ ≠ w₂ → ¬ G.Adj (f w₁) (f w₂)) := by
  by_cases h2DN : 2 * D_0 ≤ N_0
  · exact haxell_from_roundData G S_init P_init N_0 D_0 Δ Q_max rd0 h2DN
  push Not at h2DN
  set L : ℝ := Real.log ((d : ℝ) + 2)
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  set d23 : ℝ := d16 ^ 4
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd
  have hL_pos : 0 < L := by linarith
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  have hd16_1 : 1 ≤ d16 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
  have hd23_pos : 0 < d23 := by dsimp [d23]; positivity
  have hd_ge2 : 2 ≤ d := two_le_d0Nat.trans hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have he_pos : (0 : ℝ) < (e : ℝ) := lt_of_lt_of_le (by positivity) he_lb
  have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_div
  have hbhi_pos : (0 : ℝ) < (b_hi : ℝ) := lt_trans (by positivity) hbhi_gt
  have hN0_pos : (0 : ℝ) < (N_0 : ℝ) := by exact_mod_cast rd0.hN
  have hD0_pos : (0 : ℝ) < (D_0 : ℝ) := by exact_mod_cast rd0.hD
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hkeep_inv50 : (Real.exp (-L / 400))⁻¹ ^ 50 ≤ d16 := keep_inv_pow50_le_d16 hd
  have hbhi_tiny : (b_hi : ℝ) ≤ (1 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
    have h1 : (b_hi : ℝ) ≤ 4 * L * (e : ℝ) / (d : ℝ) := (le_div_iff₀ hd_pos).mpr hbhi_d_le
    have h2 : 4 * L / (d : ℝ) ≤ (1 / 1000 : ℝ) * (d : ℝ) := by
      rw [div_le_iff₀ hd_pos]
      have hL_le_d : L ≤ (d : ℝ) := hL_le_d16.trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
      have hd_big : (4000 : ℝ) ≤ (d : ℝ) := by
        calc (4000 : ℝ) ≤ d16 := by linarith [show (4000 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
          _ ≤ d16 ^ 6 := le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)
          _ ≤ (d : ℝ) := hd16_6
      nlinarith
    calc (b_hi : ℝ) ≤ (4 * L / (d : ℝ)) * (e : ℝ) := by linarith [show 4 * L * (e : ℝ) / (d : ℝ) = (4 * L / (d : ℝ)) * (e : ℝ) by ring]
      _ ≤ ((1 / 1000 : ℝ) * (d : ℝ)) * (e : ℝ) := mul_le_mul_of_nonneg_right h2 he_pos.le
      _ ≤ (1 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := le_mul_of_one_le_right (by positivity) ht_ge1
  have hD0_ub : (D_0 : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
    rw [hD0_eq]; push_cast; linarith
  have hD0_lb : (d : ℝ) * (e : ℝ) * (t : ℝ) ≤ (D_0 : ℝ) := by
    rw [hD0_eq]; push_cast; linarith
  have hr0_init : (1430 : ℝ) / L ≤ (N_0 : ℝ) / (D_0 : ℝ) := by
    rw [div_le_div_iff₀ hL_pos hD0_pos]
    calc (1430 : ℝ) * (D_0 : ℝ)
        ≤ 1430 * ((1001 / 1000 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ)) := by gcongr
      _ = (143143 / 100 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by ring
      _ ≤ (1440 : ℝ) * (d : ℝ) * (e : ℝ) * (t : ℝ) := by
          have : 0 ≤ (d : ℝ) * (e : ℝ) * (t : ℝ) := by positivity
          linarith
      _ = (96 / 100 : ℝ) * (1500 * (d : ℝ) * (e : ℝ)) * (t : ℝ) := by ring
      _ ≤ (96 / 100 : ℝ) * ((m : ℝ) * L) * (t : ℝ) := by
          have := (div_le_iff₀ hL_pos).mp hm_div
          gcongr
      _ = ((96 / 100 : ℝ) * (m : ℝ) * (t : ℝ)) * L := by ring
      _ ≤ (N_0 : ℝ) * L := mul_le_mul_of_nonneg_right hN0_lb hL_pos.le
  have hN0_lt_2D0 : (N_0 : ℝ) < 2 * (D_0 : ℝ) := by exact_mod_cast h2DN
  have hL715 : (715 : ℝ) ≤ L := by
    have h1 : (1430 : ℝ) / L < 2 := lt_of_le_of_lt hr0_init ((div_lt_iff₀ hD0_pos).mpr hN0_lt_2D0)
    have h2 := (div_lt_iff₀ hL_pos).mp h1
    linarith
  have ⟨h10e9_L18, hL29⟩ := L_hi_bounds hd hL715
  set r_0 : ℝ := 1430 / L
  set keep : ℝ := Real.exp (-L / 400)
  set N_min : ℝ := keep * (N_0 : ℝ)
  set c_step : ℝ := keep / (20 * L ^ 4)
  set K : ℝ := L ^ 7 / (60 * keep ^ 2)
  set T : ℕ := Nat.floor (((D_0 : ℝ) / (N_0 : ℝ) - 1 / 2) / ((42 / 100 : ℝ) * c_step)) + 1
  set q : ℝ := RoundData.qTarget c_step
  have hkeep_pos : 0 < keep := Real.exp_pos _
  have hkeep_le1 : keep ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hkeep_inv_pos : 0 < keep⁻¹ := inv_pos.mpr hkeep_pos
  have hkeep_inv_ge1 : 1 ≤ keep⁻¹ := one_le_inv₀ hkeep_pos |>.mpr hkeep_le1
  have hkeep_inv_le_d16 : keep⁻¹ ≤ d16 := (le_self_pow₀ hkeep_inv_ge1 (by decide : 50 ≠ 0)).trans hkeep_inv50
  have hc_pos : 0 < c_step := by dsimp [c_step]; positivity
  have hc_ub : c_step ≤ 1 / 200 := by
    dsimp [c_step]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have hL4 : (10 : ℝ) ≤ L ^ 4 := by
      calc (10 : ℝ) ≤ 715 := by norm_num
        _ ≤ L := hL715
        _ ≤ L ^ 4 := le_self_pow₀ (by linarith) (by decide : 4 ≠ 0)
    linarith
  have hK_pos : 1 ≤ K := by
    dsimp [K]; rw [le_div_iff₀ (by positivity)]
    have hL7_ge : (60 : ℝ) ≤ L ^ 7 := by
      calc (60 : ℝ) ≤ 715 := by norm_num
        _ ≤ L := hL715
        _ ≤ L ^ 7 := le_self_pow₀ (by linarith) (by decide : 7 ≠ 0)
    have hkeep2 : keep ^ 2 ≤ 1 := by
      calc keep ^ 2 = keep * keep := by ring
        _ ≤ 1 * 1 := mul_le_mul hkeep_le1 hkeep_le1 hkeep_pos.le (by norm_num)
        _ = 1 := by ring
    calc 1 * (60 * keep ^ 2) = 60 * keep ^ 2 := one_mul _
      _ ≤ 60 * 1 := mul_le_mul_of_nonneg_left hkeep2 (by norm_num)
      _ = 60 := mul_one _
      _ ≤ L ^ 7 := hL7_ge
  have hq_pos : 0 < q := RoundData.qTarget_pos c_step
  have hq_lb : (99 / 100 : ℝ) ≤ q := by
    have h1 : (-1 / 100 : ℝ) ≤ -c_step * (1 + 1 / 1000000) := by linarith
    have h2 : (99 / 100 : ℝ) ≤ Real.exp (-1 / 100) := by linarith [Real.add_one_le_exp (-1 / 100 : ℝ)]
    exact h2.trans (Real.exp_le_exp.mpr h1)
  have hΔ_ub : (Δ : ℝ) ≤ (1001 / 1000 : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) := by
    rw [hΔ_eq]; push_cast
    have hd2_big : (1000 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ) := by
      have hd1000 : (1000 : ℝ) ≤ (d : ℝ) := by
        calc (1000 : ℝ) ≤ d16 := by linarith [show (1000 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
          _ ≤ d16 ^ 6 := le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)
          _ ≤ (d : ℝ) := hd16_6
      nlinarith
    linarith
  have hN0_ge_d16 : (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5 ≤ (N_0 : ℝ) := by
    have h1 : (96 / 100 : ℝ) * (1500 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ) ≤ (N_0 : ℝ) :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_div (by norm_num)) ht_pos.le).trans hN0_lb
    have he_d : (d : ℝ) * d16 ^ 5 * L / 1440 ≤ (e : ℝ) := by
      have h1' : d16 ^ 5 * L ^ 3 ≤ 90 * (d : ℝ) := by
        have hL3 : L ^ 3 ≤ d16 := (pow_le_pow_right₀ (by linarith only [hL715] : 1 ≤ L) (by decide : 3 ≤ 7)).trans hL7
        calc d16 ^ 5 * L ^ 3 ≤ d16 ^ 5 * d16 := mul_le_mul_of_nonneg_left hL3 (by positivity)
          _ = d16 ^ 6 := by ring
          _ ≤ (d : ℝ) := hd16_6
          _ ≤ 90 * (d : ℝ) := by linarith only [hd_pos]
      calc (d : ℝ) * d16 ^ 5 * L / 1440
          = (d : ℝ) * (d16 ^ 5 * L ^ 3) / (1440 * L ^ 2) := by field_simp [hL_pos.ne']
        _ ≤ (d : ℝ) * (90 * (d : ℝ)) / (1440 * L ^ 2) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1' hd_pos.le) (by positivity)
        _ = (d : ℝ) ^ 2 / (16 * L ^ 2) := by ring
        _ ≤ (e : ℝ) := he_lb
    calc (d : ℝ) ^ 2 * (t : ℝ) * d16 ^ 5
        = (1440 / L) * (d : ℝ) * ((d : ℝ) * d16 ^ 5 * L / 1440) * (t : ℝ) := by field_simp [hL_pos.ne']
      _ ≤ (1440 / L) * (d : ℝ) * (e : ℝ) * (t : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_d (by positivity)) ht_pos.le
      _ = (96 / 100 : ℝ) * (1500 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ) := by ring
      _ ≤ (N_0 : ℝ) := h1
  have hD0_div_N0_le : (D_0 : ℝ) / (N_0 : ℝ) ≤ L / 1430 := by
    have h1 := (div_le_div_iff₀ hL_pos hD0_pos).mp hr0_init
    rw [div_le_div_iff₀ hN0_pos (by norm_num : (0 : ℝ) < 1430)]
    linarith only [h1]
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by
    rw [hΔ_eq]; push_cast; linarith only [show (0 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ) by positivity]
  have hQ_le : (Q_max : ℝ) ≤ (N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d16 ^ 4 := by
    rw [hQ_eq]; exact Nat.floor_le (by positivity)
  exact stage3_solve_nibble_abs G S_init P_init N_0 D_0 Δ Q_max rd0
    hL715 hd16_ge hd16_6 hL7 hkeep_inv50 h10e9_L18 he_pos ht_ge1 hbhi_pos hd_pos hN0_pos hD0_pos
    rfl rfl rfl rfl rfl rfl rfl hD0_ub hN0_lt_2D0 hN0_lb he_lb hm_div hbhi_d_le
    (by exact_mod_cast hS_le_bhi) hΔ_ge1 hΔ_ub hN0_ge_d16 hr0_init hD0_div_N0_le hQ_le

/-- **General Bipartite Log-Saving Degeneracy Law (`Real.rpow`-free, ALL `t ≥ 1`):**
For every finite bipartite graph `H = (A ∪ B, E)` on `Fin k` without isolated vertices,
`Δ(B) ≤ d` (`d ≥ 2`), `e = |E| ≥ 1`, and every balanced `m`-coloring of `K_{mt+1}` with
`1500 * d * e ≤ m * ln(d + 2)`, `H` admits a rainbow copy. -/
private lemma stage0a_small_d {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d) (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (hk_pos : 1 ≤ k) (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hd_small : d < d0Nat) : HasRainbow c H := by
  have hL_lt : Real.log ((d : ℝ) + 2) < 250 := log_d0_lt_250 hd_small
  have hm6 : 6 * d * H.edgeFinset.card ≤ m := by
    have h1 : (6 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hstep : (m : ℝ) * Real.log ((d : ℝ) + 2) ≤ (m : ℝ) * 250 :=
        mul_le_mul_of_nonneg_left hL_lt.le hm_nn
      linarith only [hm, hstep]
    exact_mod_cast h1
  rcases exists_equiv_two_parts A B hdisj hun with ⟨eqv, hA_iff, hB_iff⟩
  let H' : SimpleGraph (Fin k) := H.comap eqv.symm
  have he_eq : H'.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_nbij (Sym2.map eqv.symm) ?_ ?_ ?_
    · intro ed hed; rcases ed with ⟨u, v⟩
      rw [Sym2.map_mk]
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_edgeFinset (G := H)).mpr
        ((SimpleGraph.mem_edgeFinset (G := H')).mp hed))
    · intro _ _ _ _ h; exact (Sym2.map.injective eqv.symm.injective) h
    · intro ed hed; rcases ed with ⟨u, v⟩
      refine ⟨s(eqv u, eqv v), ?_, by simp⟩
      simp only [H'] at hed ⊢; simpa using hed
  have hno_iso' : ∀ i : Fin k, ∃ j : Fin k, H'.Adj i j := fun i => by
    rcases hno_iso (eqv.symm i) with ⟨w, hw⟩; exact ⟨eqv w, by simpa [H'] using hw⟩
  have hbd' : ∀ i : Fin k, backDeg H' i ≤ d := by
    intro i
    by_cases hiA : eqv.symm i ∈ A
    · have hzero : backDeg H' i = 0 := by
        unfold backDeg
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hji, ha⟩ => ?_)
        have hjB : eqv.symm j ∈ B :=
          ((hbip (eqv.symm j) (eqv.symm i) ha).resolve_left fun h => Finset.disjoint_left.mp hdisj hiA h.2).1
        have h1 := (hA_iff (eqv.symm i)).mp hiA; simp at h1
        have h2 := (hB_iff (eqv.symm j)).mp hjB; simp at h2
        omega
      omega
    · have hiB : eqv.symm i ∈ B := (Finset.mem_union.mp (hun.symm ▸ mem_univ _)).resolve_left hiA
      have hc : backDeg H' i ≤ (H.neighborFinset (eqv.symm i)).card := by
        unfold backDeg
        refine Finset.card_le_card_of_injOn eqv.symm
          (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.2.symm)
          (fun _ _ _ _ h => eqv.symm.injective h)
      exact hc.trans (hdegB _ hiB)
  exact hasRainbow_of_equiv c eqv.symm (fun u v => by simp [H'])
    (hasRainbow_of_backDeg_6de c hn ht H' hk_pos (by omega) hno_iso' hbd' (he_eq ▸ hm6))

private lemma stage0b_small_Bhi {n m t k d τ : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) (A B B_hi B_lo : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B)
    (hB_hi_sub : B_hi ⊆ B) (hB_lo_sub : B_lo ⊆ B)
    (hB_lo_deg : ∀ w ∈ B_lo, (H.neighborFinset w).card ≤ τ)
    (hτ_pos : 1 ≤ τ) (hτ_le : (τ : ℝ) ≤ (d : ℝ) / (4 * Real.log ((d : ℝ) + 2)))
    (hL_pos : 0 < Real.log ((d : ℝ) + 2))
    (hk_pos : 1 ≤ k) (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (hBhi_small : B_hi.card ≤ τ) : HasRainbow c H := by
  have h12 : Disjoint B_hi A := hdisj.symm.mono_left hB_hi_sub
  have h23 : Disjoint A B_lo := hdisj.mono_right hB_lo_sub
  have hun3 : B_hi ∪ A ∪ B_lo = Finset.univ := by
    rw [Finset.union_right_comm, hB_un, Finset.union_comm, hun]
  rcases exists_equiv_three_parts B_hi A B_lo h12 hB_disj h23 hun3 with ⟨eqv, h1_iff, h2_iff, h3_iff⟩
  let H' : SimpleGraph (Fin k) := H.comap eqv.symm
  have he_eq : H'.edgeFinset.card = H.edgeFinset.card := by
    refine Finset.card_nbij (Sym2.map eqv.symm) ?_ ?_ ?_
    · intro ed hed; rcases ed with ⟨u, v⟩
      rw [Sym2.map_mk]
      exact Finset.mem_coe.mpr ((SimpleGraph.mem_edgeFinset (G := H)).mpr
        ((SimpleGraph.mem_edgeFinset (G := H')).mp hed))
    · intro _ _ _ _ h; exact (Sym2.map.injective eqv.symm.injective) h
    · intro ed hed; rcases ed with ⟨u, v⟩
      refine ⟨s(eqv u, eqv v), ?_, by simp⟩
      simp only [H'] at hed ⊢; simpa using hed
  have hno_iso' : ∀ i : Fin k, ∃ j : Fin k, H'.Adj i j := fun i => by
    rcases hno_iso (eqv.symm i) with ⟨w, hw⟩; exact ⟨eqv w, by simpa [H'] using hw⟩
  have hbd' : ∀ i : Fin k, backDeg H' i ≤ τ := by
    intro i
    by_cases hi1 : eqv.symm i ∈ B_hi
    · have hz : backDeg H' i = 0 := by
        unfold backDeg
        refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun j _ ⟨hji, ha⟩ => ?_)
        have hiB : eqv.symm i ∈ B := hB_hi_sub hi1
        have hjA : eqv.symm j ∈ A :=
          ((hbip (eqv.symm j) (eqv.symm i) ha).resolve_right fun h => Finset.disjoint_right.mp hdisj hiB h.2).1
        have h1 := (h1_iff (eqv.symm i)).mp hi1; simp at h1
        have h2 := (h2_iff (eqv.symm j)).mp hjA; simp at h2
        omega
      omega
    · by_cases hi2 : eqv.symm i ∈ A
      · have hc : backDeg H' i ≤ B_hi.card := by
          unfold backDeg
          refine Finset.card_le_card_of_injOn eqv.symm (fun j hj => ?_) (fun _ _ _ _ h => eqv.symm.injective h)
          rcases mem_filter.mp hj with ⟨_, hji, ha⟩
          have hjB : eqv.symm j ∈ B :=
            ((hbip (eqv.symm j) (eqv.symm i) ha).resolve_left fun h => Finset.disjoint_left.mp hdisj hi2 h.2).1
          have h2 := (h2_iff (eqv.symm i)).mp hi2; simp at h2
          have hjn3 : eqv.symm j ∉ B_lo := fun h => by
            have := (h3_iff (eqv.symm j)).mp h; simp at this; omega
          rw [← hB_un] at hjB; exact (mem_union.mp hjB).resolve_right hjn3
        exact hc.trans hBhi_small
      · have hi3 : eqv.symm i ∈ B_lo := by
          rcases mem_union.mp (hun3.symm ▸ mem_univ (eqv.symm i)) with h | h
          · rcases mem_union.mp h with h | h
            · exact absurd h hi1
            · exact absurd h hi2
          · exact h
        have hc : backDeg H' i ≤ (H.neighborFinset (eqv.symm i)).card := by
          unfold backDeg
          refine Finset.card_le_card_of_injOn eqv.symm
            (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.2.symm)
            (fun _ _ _ _ h => eqv.symm.injective h)
        exact hc.trans (hB_lo_deg _ hi3)
  have hm6 : 6 * τ * H.edgeFinset.card ≤ m := by
    set L := Real.log ((d : ℝ) + 2)
    have h1 : (6 : ℝ) * (τ : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) := by
      have hde_nn : 0 ≤ (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
      calc (6 : ℝ) * (τ : ℝ) * (H.edgeFinset.card : ℝ)
          ≤ 6 * ((d : ℝ) / (4 * L)) * (H.edgeFinset.card : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ_le (by norm_num)) (Nat.cast_nonneg _)
        _ = (3 / 2 : ℝ) * ((d : ℝ) * (H.edgeFinset.card : ℝ)) / L := by ring
        _ ≤ 1500 * ((d : ℝ) * (H.edgeFinset.card : ℝ)) / L :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hde_nn) hL_pos.le
        _ ≤ (m : ℝ) := (div_le_iff₀ hL_pos).mpr (by linarith only [hm])
    exact_mod_cast h1
  exact hasRainbow_of_equiv c eqv.symm (fun u v => by simp [H'])
    (hasRainbow_of_backDeg_6de c hn ht H' hk_pos hτ_pos hno_iso' hbd' (he_eq ▸ hm6))

private lemma assemble_bipartite_rainbow {n m t k a b_hi : ℕ}
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin k))
    (A B B_hi B_lo : Finset (Fin k))
    (eA : Fin a → Fin k) (eB : Fin b_hi → Fin k)
    (φ : Fin a → Fin n) (Bbad B_good : Finset (Fin b_hi))
    (f_bad f_lo : Fin k → Fin n) (f_good : Fin b_hi → Fin b_hi × Fin n)
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hB_disj : Disjoint B_hi B_lo) (hB_un : B_hi ∪ B_lo = B) (hB_hi_sub : B_hi ⊆ B) (hB_lo_sub : B_lo ⊆ B)
    (heA_mem : ∀ j : Fin a, eA j ∈ A) (heA_inj : Function.Injective eA) (heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x)
    (heB_mem : ∀ w : Fin b_hi, eB w ∈ B_hi) (heB_inj : Function.Injective eB) (heB_surj : ∀ x ∈ B_hi, ∃ w : Fin b_hi, eB w = x)
    (hφ_inj : Function.Injective φ) (hBg_eq : B_good = Finset.univ \ Bbad)
    (hf_bad_av : ∀ w ∈ Bbad.image eB, f_bad w ∉ (∅ : Finset (Fin n)) ∪ Finset.univ.image φ)
    (hf_bad_inj : Set.InjOn f_bad (Bbad.image eB : Set (Fin k)))
    (hf_bad_rain : ∀ w₁ ∈ Bbad.image eB, ∀ w₂ ∈ Bbad.image eB, ∀ j₁ j₂ : Fin a,
      H.Adj w₁ (eA j₁) → H.Adj w₂ (eA j₂) →
      c.color (f_bad w₁) (φ j₁) = c.color (f_bad w₂) (φ j₂) → w₁ = w₂ ∧ j₁ = j₂)
    (hf_good_fst : ∀ w ∈ B_good, (f_good w).1 = w)
    (hf_good_ind : ∀ w₁ ∈ B_good, ∀ w₂ ∈ B_good, w₁ ≠ w₂ →
      ¬ (conflictGraph c H eA eB φ).Adj (f_good w₁) (f_good w₂))
    (hgood_not_im : ∀ w ∈ B_good, (f_good w).2 ∉ Finset.univ.image φ)
    (hgood_not_nr : ∀ w ∈ B_good, (f_good w).2 ∉ nonrainSet c H eA (eB w) φ)
    (hgood_not_bad : ∀ w ∈ B_good, (f_good w).2 ∉ (Bbad.image eB).image f_bad)
    (hgood_not_cbad : ∀ w ∈ B_good, ∀ j : Fin a, H.Adj (eA j) (eB w) →
      c.color (f_good w).2 (φ j) ∉
        (Bbad.image eB).biUnion fun u =>
          (Finset.univ.filter fun i : Fin a => H.Adj (eA i) u).image fun i => c.color (f_bad u) (φ i))
    (hf_lo_av : ∀ w ∈ B_lo,
      f_lo w ∉ (((Bbad.image eB).image f_bad) ∪ (B_good.image fun u => (f_good u).2)) ∪ Finset.univ.image φ)
    (hf_lo_inj : Set.InjOn f_lo (B_lo : Set (Fin k)))
    (hf_lo_uc : ∀ w ∈ B_lo, ∀ j : Fin a, H.Adj w (eA j) →
      c.color (f_lo w) (φ j) ∉
        ((Bbad.image eB).biUnion fun u =>
          (Finset.univ.filter fun i : Fin a => H.Adj (eA i) u).image fun i => c.color (f_bad u) (φ i)) ∪
        (B_good.biUnion fun u =>
          (Finset.univ.filter fun i : Fin a => H.Adj (eA i) (eB u)).image fun i => c.color (f_good u).2 (φ i)))
    (hf_lo_rain : ∀ w₁ ∈ B_lo, ∀ w₂ ∈ B_lo, ∀ j₁ j₂ : Fin a,
      H.Adj w₁ (eA j₁) → H.Adj w₂ (eA j₂) →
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
    have hw_eq : (heB_surj (eB w0) (heB_mem w0)).choose = w0 := heB_inj (heB_surj (eB w0) (heB_mem w0)).choose_spec
    rw [hw_eq, if_pos hw0]
  have hF_good : ∀ w ∈ B_good, F (eB w) = (f_good w).2 := fun w hw => by
    have hnA : eB w ∉ A := Finset.disjoint_right.mp hdisj (hB_hi_sub (heB_mem w))
    dsimp [F]; rw [dif_neg hnA, dif_pos (heB_mem w)]
    have hw_eq : (heB_surj (eB w) (heB_mem w)).choose = w := heB_inj (heB_surj (eB w) (heB_mem w)).choose_spec
    rw [hw_eq, if_neg (by rw [hBg_eq] at hw; exact (mem_sdiff.mp hw).2)]
  have hF_lo : ∀ x ∈ B_lo, F x = f_lo x := fun x hx => by
    have hnA : x ∉ A := Finset.disjoint_right.mp hdisj (hB_lo_sub hx)
    have hnBh : x ∉ B_hi := Finset.disjoint_right.mp hB_disj hx
    dsimp [F]; rw [dif_neg hnA, dif_neg hnBh]
  have hF_inj : Function.Injective F := by
    have hcls : ∀ x : Fin k, x ∈ A ∨ x ∈ B_bad_k ∨ x ∈ B_good_k ∨ x ∈ B_lo := fun x => by
      rcases mem_union.mp (hun.symm ▸ mem_univ x) with hxA | hxB
      · exact Or.inl hxA
      · rw [← hB_un] at hxB
        rcases mem_union.mp hxB with hxBh | hxBl
        · rcases heB_surj x hxBh with ⟨w, rfl⟩
          by_cases hw : w ∈ Bbad
          · exact Or.inr (Or.inl (Finset.mem_image_of_mem eB hw))
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_image_of_mem eB (hBg_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hw⟩))))
        · exact Or.inr (Or.inr (Or.inr hxBl))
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
      rw [hF_bad x hxBb, hF_good w hw] at hxy
      exact hgood_not_bad w hw (hxy ▸ Finset.mem_image_of_mem f_bad hxBb)
    · exfalso; rw [hF_bad x hxBb, hF_lo y hyBl] at hxy
      exact hf_lo_av y hyBl (mem_union_left _ (mem_union_left _ (hxy ▸ Finset.mem_image_of_mem f_bad hxBb)))
    · exfalso; rcases heA_surj y hyA with ⟨j, rfl⟩; rw [hF_A j] at hxy
      exact hgood_im x hxBg (hxy.symm ▸ Finset.mem_image_of_mem φ (mem_univ j))
    · exfalso; rcases Finset.mem_image.mp hxBg with ⟨w, hw, rfl⟩
      rw [hF_good w hw, hF_bad y hyBb] at hxy
      exact hgood_not_bad w hw (hxy.symm ▸ Finset.mem_image_of_mem f_bad hyBb)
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
  have hrain_BA : ∀ b1 ∈ B, ∀ b2 ∈ B, ∀ a1 ∈ A, ∀ a2 ∈ A,
      H.Adj b1 a1 → H.Adj b2 a2 → c.color (F b1) (F a1) = c.color (F b2) (F a2) →
      b1 = b2 ∧ a1 = a2 := by
    intro b1 hb1 b2 hb2 a1 ha1 a2 ha2 h1 h2 hc
    rcases heA_surj a1 ha1 with ⟨j1, rfl⟩
    rcases heA_surj a2 ha2 with ⟨j2, rfl⟩
    rw [hF_A j1, hF_A j2] at hc
    have hclsB : ∀ x ∈ B, x ∈ B_bad_k ∨ x ∈ B_good_k ∨ x ∈ B_lo := fun x hx => by
      rw [← hB_un] at hx
      rcases mem_union.mp hx with hxBh | hxBl
      · rcases heB_surj x hxBh with ⟨w, rfl⟩
        by_cases hw : w ∈ Bbad
        · exact Or.inl (Finset.mem_image_of_mem eB hw)
        · exact Or.inr (Or.inl (Finset.mem_image_of_mem eB (hBg_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hw⟩)))
      · exact Or.inr (Or.inr hxBl)
    rcases hclsB b1 hb1 with h1b | h1g | h1l <;> rcases hclsB b2 hb2 with h2b | h2g | h2l
    · rw [hF_bad b1 h1b, hF_bad b2 h2b] at hc
      rcases hf_bad_rain b1 h1b b2 h2b j1 j2 h1 h2 hc with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · exfalso; rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_bad b1 h1b, hF_good w2 hw2] at hc
      exact hgood_not_cbad w2 hw2 j2 h2.symm (hc.symm ▸ Finset.mem_biUnion.mpr
        ⟨b1, h1b, Finset.mem_image.mpr ⟨j1, mem_filter.mpr ⟨mem_univ _, h1.symm⟩, rfl⟩⟩)
    · exfalso; rw [hF_bad b1 h1b, hF_lo b2 h2l] at hc
      exact hf_lo_uc b2 h2l j2 h2 (mem_union_left _ (hc.symm ▸ Finset.mem_biUnion.mpr
        ⟨b1, h1b, Finset.mem_image.mpr ⟨j1, mem_filter.mpr ⟨mem_univ _, h1.symm⟩, rfl⟩⟩))
    · exfalso; rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rw [hF_good w1 hw1, hF_bad b2 h2b] at hc
      exact hgood_not_cbad w1 hw1 j1 h1.symm (hc ▸ Finset.mem_biUnion.mpr
        ⟨b2, h2b, Finset.mem_image.mpr ⟨j2, mem_filter.mpr ⟨mem_univ _, h2.symm⟩, rfl⟩⟩)
    · rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_good w1 hw1, hF_good w2 hw2] at hc
      by_cases hweq : w1 = w2
      · subst hweq; refine ⟨rfl, ?_⟩
        by_contra hne
        have hjne : j1.val ≠ j2.val := fun h => hne (by rw [Fin.ext h])
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact hgood_not_nr w1 hw1 (mem_filter.mpr ⟨mem_univ _, j1, j2, hlt, h1.symm, h2.symm, hc⟩)
        · exact hgood_not_nr w1 hw1 (mem_filter.mpr ⟨mem_univ _, j2, j1, hgt, h2.symm, h1.symm, hc.symm⟩)
      · exfalso
        exact hf_good_ind w1 hw1 w2 hw2 hweq
          ⟨by rw [hf_good_fst w1 hw1, hf_good_fst w2 hw2]; exact hweq,
           Or.inr ⟨j1, j2, by rw [hf_good_fst w1 hw1]; exact h1.symm,
             by rw [hf_good_fst w2 hw2]; exact h2.symm, hc⟩⟩
    · exfalso; rcases Finset.mem_image.mp h1g with ⟨w1, hw1, rfl⟩
      rw [hF_good w1 hw1, hF_lo b2 h2l] at hc
      exact hf_lo_uc b2 h2l j2 h2 (mem_union_right _ (hc.symm ▸ Finset.mem_biUnion.mpr
        ⟨w1, hw1, Finset.mem_image.mpr ⟨j1, mem_filter.mpr ⟨mem_univ _, h1.symm⟩, rfl⟩⟩))
    · exfalso; rw [hF_lo b1 h1l, hF_bad b2 h2b] at hc
      exact hf_lo_uc b1 h1l j1 h1 (mem_union_left _ (hc ▸ Finset.mem_biUnion.mpr
        ⟨b2, h2b, Finset.mem_image.mpr ⟨j2, mem_filter.mpr ⟨mem_univ _, h2.symm⟩, rfl⟩⟩))
    · exfalso; rcases Finset.mem_image.mp h2g with ⟨w2, hw2, rfl⟩
      rw [hF_lo b1 h1l, hF_good w2 hw2] at hc
      exact hf_lo_uc b1 h1l j1 h1 (mem_union_right _ (hc ▸ Finset.mem_biUnion.mpr
        ⟨w2, hw2, Finset.mem_image.mpr ⟨j2, mem_filter.mpr ⟨mem_univ _, h2.symm⟩, rfl⟩⟩))
    · rw [hF_lo b1 h1l, hF_lo b2 h2l] at hc
      rcases hf_lo_rain b1 h1l b2 h2l j1 j2 h1 h2 hc with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  refine ⟨⟨F, hF_inj⟩, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  rcases hbip u1 v1 h1 with ⟨hu1A, hv1B⟩ | ⟨hu1B, hv1A⟩ <;>
  rcases hbip u2 v2 h2 with ⟨hu2A, hv2B⟩ | ⟨hu2B, hv2A⟩
  · have hc' : c.color (F v1) (F u1) = c.color (F v2) (F u2) := by
      rw [c.symm (F v1) (F u1), c.symm (F v2) (F u2)]; exact hc
    rcases hrain_BA v1 hv1B v2 hv2B u1 hu1A u2 hu2A h1.symm h2.symm hc' with ⟨rfl, rfl⟩; rfl
  · have hc' : c.color (F v1) (F u1) = c.color (F u2) (F v2) := by
      rw [c.symm (F v1) (F u1)]; exact hc
    rcases hrain_BA v1 hv1B u2 hu2B u1 hu1A v2 hv2A h1.symm h2 hc' with ⟨rfl, rfl⟩
    exact Sym2.eq_swap
  · have hc' : c.color (F u1) (F v1) = c.color (F v2) (F u2) := by
      rw [c.symm (F v2) (F u2)]; exact hc
    rcases hrain_BA u1 hu1B v2 hv2B v1 hv1A u2 hu2A h1 h2.symm hc' with ⟨rfl, rfl⟩
    exact Sym2.eq_swap
  · rcases hrain_BA u1 hu1B u2 hu2B v1 hv1A v2 hv2A h1 h2 hc with ⟨rfl, rfl⟩; rfl

private theorem hasRainbow_bipartite_log_degeneracy_classical {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k))
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  set e : ℕ := H.edgeFinset.card
  set L : ℝ := Real.log ((d : ℝ) + 2)
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < d + 2))
  have hk_pos : 1 ≤ k := by
    have : H.edgeFinset.Nonempty := Finset.card_pos.mp he_pos
    rcases this with ⟨ed, _⟩
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) ed.out.1.2
  have hsum_deg_AB : ∑ u ∈ A, H.degree u = e ∧ ∑ w ∈ B, H.degree w = e := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsplit : ∑ v : Fin k, H.degree v = ∑ u ∈ A, H.degree u + ∑ w ∈ B, H.degree w := by
      rw [← Finset.sum_union hdisj, hun]
    have hAB_eq : ∑ u ∈ A, H.degree u = ∑ w ∈ B, H.degree w := by
      simp_rw [SimpleGraph.degree, Finset.card_eq_sum_ones]
      calc ∑ u ∈ A, ∑ w ∈ H.neighborFinset u, 1
          = ∑ u ∈ A, ∑ w ∈ B, (if H.Adj u w then 1 else 0) :=
            Finset.sum_congr rfl fun u hu => by
              rw [← Finset.sum_filter]; congr 1; ext w
              simp only [SimpleGraph.mem_neighborFinset, mem_filter]
              exact ⟨fun ha => ⟨((hbip u w ha).resolve_right fun h => Finset.disjoint_left.mp hdisj hu h.1).2, ha⟩,
                fun ⟨_, ha⟩ => ha⟩
        _ = ∑ w ∈ B, ∑ u ∈ A, (if H.Adj w u then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [SimpleGraph.adj_comm]
        _ = ∑ w ∈ B, ∑ u ∈ H.neighborFinset w, 1 :=
            Finset.sum_congr rfl fun w hw => by
              rw [← Finset.sum_filter]; congr 1; ext u
              simp only [SimpleGraph.mem_neighborFinset, mem_filter]
              exact ⟨fun ⟨_, ha⟩ => ha,
                fun ha => ⟨((hbip w u ha).resolve_left fun h => Finset.disjoint_right.mp hdisj hw h.1).2, ha⟩⟩
    exact ⟨by omega, by omega⟩
  have hsum_A : ∑ u ∈ A, (H.neighborFinset u).card = e := hsum_deg_AB.1
  have hsum_B : ∑ w ∈ B, (H.neighborFinset w).card = e := hsum_deg_AB.2
  -- Stage 0a: `d < d0Nat`
  by_cases hd_small : d < d0Nat
  · exact stage0a_small_d c hn ht H A B hdisj hun hbip hno_iso hd hdegB hk_pos hm hd_small
  -- Stage 0b: `d0Nat ≤ d`
  push Not at hd_small
  have hL249 : (249 : ℝ) ≤ L := log_ge_249 hd_small
  set τ : ℕ := Nat.floor ((d : ℝ) / (4 * L))
  have hτ_pos : 1 ≤ τ := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) / (4 * L) := by
      rw [le_div_iff₀ (by positivity)]
      have hL7 := L7_le_d16 hd_small
      have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd_small
      set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
      have hd16_1 : 1 ≤ d16 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
      have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
      have h4_d16 : (4 : ℝ) ≤ d16 ^ 5 := by
        calc (4 : ℝ) ≤ (2 : ℝ) ^ 60 := by norm_num
          _ ≤ d16 := hd16_ge
          _ ≤ d16 ^ 5 := le_self_pow₀ hd16_1 (by decide : 5 ≠ 0)
      calc (1 : ℝ) * (4 * L) = 4 * L := one_mul _
        _ ≤ d16 ^ 5 * d16 := mul_le_mul h4_d16 hL_le_d16 hL_pos.le (by positivity)
        _ = d16 ^ 6 := by ring
        _ ≤ (d : ℝ) := hd16_6
    exact Nat.le_floor (by simpa only [Nat.cast_one] using h1)
  let B_hi : Finset (Fin k) := B.filter fun w => τ < (H.neighborFinset w).card
  let B_lo : Finset (Fin k) := B.filter fun w => (H.neighborFinset w).card ≤ τ
  have hB_disj : Disjoint B_hi B_lo := by
    rw [Finset.disjoint_left]; intro w h1 h2
    exact Nat.not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hB_un : B_hi ∪ B_lo = B := by
    ext w; simp only [B_hi, B_lo, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hw
      by_cases h : τ < H.degree w
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, Nat.le_of_not_lt h⟩
  by_cases hBhi_small : B_hi.card ≤ τ
  · exact stage0b_small_Bhi c hn ht H A B B_hi B_lo hdisj hun hbip hno_iso hB_disj hB_un
      (Finset.filter_subset _ _) (Finset.filter_subset _ _) (fun _ hw => (mem_filter.mp hw).2)
      hτ_pos (Nat.floor_le (by positivity)) hL_pos hk_pos hm hBhi_small
  -- Stages 1–4: `2^360 ≤ d` and `τ < B_hi.card`!
  push Not at hBhi_small
  have hbhi_gt : (d : ℝ) / (4 * L) < (B_hi.card : ℝ) := by
    have h1 : (τ : ℝ) + 1 ≤ (B_hi.card : ℝ) := by exact_mod_cast hBhi_small
    linarith [Nat.lt_floor_add_one ((d : ℝ) / (4 * L))]
  have hdeg_bhi_gt : ∀ w ∈ B_hi, (d : ℝ) / (4 * L) < ((H.neighborFinset w).card : ℝ) := by
    intro w hw
    have h1 : (τ : ℝ) + 1 ≤ ((H.neighborFinset w).card : ℝ) := by exact_mod_cast (mem_filter.mp hw).2
    linarith [Nat.lt_floor_add_one ((d : ℝ) / (4 * L))]
  have hbhi_d_le : (B_hi.card : ℝ) * (d : ℝ) ≤ 4 * L * (e : ℝ) := by
    have h1 : (B_hi.card : ℝ) * ((d : ℝ) / (4 * L)) ≤ ∑ w ∈ B_hi, ((H.neighborFinset w).card : ℝ) := by
      calc (B_hi.card : ℝ) * ((d : ℝ) / (4 * L))
          = ∑ _w ∈ B_hi, ((d : ℝ) / (4 * L)) := by simp
        _ ≤ _ := Finset.sum_le_sum fun w hw => (hdeg_bhi_gt w hw).le
    have h2 : ∑ w ∈ B_hi, ((H.neighborFinset w).card : ℝ) ≤ (e : ℝ) := by
      rw [← hsum_B]; exact_mod_cast Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 : (B_hi.card : ℝ) * ((d : ℝ) / (4 * L)) ≤ (e : ℝ) := h1.trans h2
    have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 4 * L by positivity)
    field_simp [hL_pos.ne'] at h4
    linarith
  have he_lb : (d : ℝ) ^ 2 / (16 * L ^ 2) ≤ (e : ℝ) := by
    have h1 : (B_hi.card : ℝ) * ((d : ℝ) / (4 * L)) ≤ (e : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      linarith [hbhi_d_le]
    have h2 := mul_le_mul_of_nonneg_right hbhi_gt.le (show 0 ≤ (d : ℝ) / (4 * L) by positivity)
    calc (d : ℝ) ^ 2 / (16 * L ^ 2) = ((d : ℝ) / (4 * L)) * ((d : ℝ) / (4 * L)) := by ring
      _ ≤ (B_hi.card : ℝ) * ((d : ℝ) / (4 * L)) := h2
      _ ≤ (e : ℝ) := h1
  have hm_lb : 1500 * (d : ℝ) ^ 3 / (16 * L ^ 3) ≤ (m : ℝ) := by
    have h1 := (div_le_iff₀ hL_pos).mpr hm
    calc 1500 * (d : ℝ) ^ 3 / (16 * L ^ 3)
        = 1500 * (d : ℝ) * ((d : ℝ) ^ 2 / (16 * L ^ 2)) / L := by ring
      _ ≤ 1500 * (d : ℝ) * (e : ℝ) / L := div_le_div_of_nonneg_right (by nlinarith) hL_pos.le
      _ ≤ (m : ℝ) := h1
  -- Stage 1a: partition `A = A_hi ∪ A_lo`, enumerate `A` (with `A_hi` first) and `B_hi`.
  have ⟨hd16_ge, hd16_6, _⟩ := s6_bounds hd_small
  set d16 : ℝ := (2 : ℝ) ^ (Nat.log 2 d / 6)
  set d23 : ℝ := d16 ^ 4
  have hd16_pos : 0 < d16 := by dsimp [d16]; positivity
  have hd16_1 : 1 ≤ d16 := by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 60 by norm_num]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have he_pos_R : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
  have hL7 : L ^ 7 ≤ d16 := L7_le_d16 hd_small
  have hL_le_d16 : L ≤ d16 := (le_self_pow₀ (by linarith : 1 ≤ L) (by decide : 7 ≠ 0)).trans hL7
  have hm_div : 1500 * (d : ℝ) * (e : ℝ) / L ≤ (m : ℝ) := (div_le_iff₀ hL_pos).mpr hm
  have hmt_n : m * t ≤ n := by omega
  have he_small : 1000 * (e : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have hL_le_d : L ≤ (d : ℝ) := hL_le_d16.trans ((le_self_pow₀ hd16_1 (by decide : 6 ≠ 0)).trans hd16_6)
    have h1 : 1000 * (e : ℝ) ≤ 1500 * (d : ℝ) * (e : ℝ) / L := by
      rw [le_div_iff₀ hL_pos]; nlinarith
    exact (h1.trans hm_div).trans (le_mul_of_one_le_right (by linarith) (by exact_mod_cast ht))
  have hA_le_e : A.card ≤ e := by
    rw [← hsum_A]
    calc A.card = ∑ _u ∈ A, 1 := by simp
      _ ≤ ∑ u ∈ A, (H.neighborFinset u).card := Finset.sum_le_sum fun u _ => by
          rcases hno_iso u with ⟨w, hw⟩
          exact Finset.card_pos.mpr ⟨w, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw⟩
  have hB_le_e : B.card ≤ e := by
    rw [← hsum_B]
    calc B.card = ∑ _w ∈ B, 1 := by simp
      _ ≤ ∑ w ∈ B, (H.neighborFinset w).card := Finset.sum_le_sum fun w _ => by
          rcases hno_iso w with ⟨u, hu⟩
          exact Finset.card_pos.mpr ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu⟩
  let A_hi : Finset (Fin k) := A.filter fun u => m < (H.neighborFinset u).card * (20000 * d ^ 2)
  let A_lo : Finset (Fin k) := A.filter fun u => (H.neighborFinset u).card * (20000 * d ^ 2) ≤ m
  have hA_disj : Disjoint A_hi A_lo := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact Nat.not_lt.mpr (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hA_un : A_hi ∪ A_lo = A := by
    ext u; simp only [A_hi, A_lo, mem_union, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hu
      by_cases h : m < H.degree u * (20000 * d ^ 2)
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, Nat.le_of_not_lt h⟩
  set a : ℕ := A.card
  set a_hi : ℕ := A_hi.card
  set b_hi : ℕ := B_hi.card
  have ha_split : a_hi + A_lo.card = a := by
    have := Finset.card_union_of_disjoint hA_disj; rw [hA_un] at this; exact this.symm
  have ha_hi_le : (a_hi : ℝ) ≤ 14 * (d : ℝ) * L := by
    have h1 : a_hi * m ≤ 20000 * d ^ 2 * e := by
      calc a_hi * m = ∑ _u ∈ A_hi, m := by simp [a_hi]
        _ ≤ ∑ u ∈ A_hi, (H.neighborFinset u).card * (20000 * d ^ 2) :=
            Finset.sum_le_sum fun u hu => (mem_filter.mp hu).2.le
        _ = (∑ u ∈ A_hi, (H.neighborFinset u).card) * (20000 * d ^ 2) := (Finset.sum_mul _ _ _).symm
        _ ≤ e * (20000 * d ^ 2) := by
            rw [← hsum_A]; exact Nat.mul_le_mul_right _ (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        _ = 20000 * d ^ 2 * e := by ring
    have h1R : (a_hi : ℝ) * (m : ℝ) ≤ 20000 * (d : ℝ) ^ 2 * (e : ℝ) := by exact_mod_cast h1
    have h2 : (a_hi : ℝ) * (1500 * (d : ℝ) * (e : ℝ)) ≤ 20000 * (d : ℝ) ^ 2 * (e : ℝ) * L := by
      calc (a_hi : ℝ) * (1500 * (d : ℝ) * (e : ℝ))
          ≤ (a_hi : ℝ) * ((m : ℝ) * L) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
        _ = ((a_hi : ℝ) * (m : ℝ)) * L := by ring
        _ ≤ (20000 * (d : ℝ) ^ 2 * (e : ℝ)) * L := mul_le_mul_of_nonneg_right h1R hL_pos.le
    have h3 : (1500 * (a_hi : ℝ)) * ((d : ℝ) * (e : ℝ)) ≤ (20000 * (d : ℝ) * L) * ((d : ℝ) * (e : ℝ)) := by
      linarith
    have h4 : 1500 * (a_hi : ℝ) ≤ 20000 * (d : ℝ) * L := le_of_mul_le_mul_right h3 (mul_pos hd_pos he_pos_R)
    have : 0 ≤ (d : ℝ) * L := by positivity
    linarith
  have hsize_a : 100 * a ≤ n := by
    have h1 : 1000 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
      (by exact_mod_cast Nat.mul_le_mul_left 1000 hA_le_e : (1000 : ℝ) * (a : ℝ) ≤ 1000 * (e : ℝ)).trans he_small
    have h2 : 1000 * a ≤ m * t := by exact_mod_cast h1
    omega
  have ha_1000 : 1000 * (a : ℝ) ≤ (m : ℝ) * (t : ℝ) :=
    (by exact_mod_cast Nat.mul_le_mul_left 1000 hA_le_e : (1000 : ℝ) * (a : ℝ) ≤ 1000 * (e : ℝ)).trans he_small
  let eqA_hi : Fin a_hi ≃ {u : Fin k // u ∈ A_hi} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_hi)).symm
  let eqA_lo : Fin A_lo.card ≃ {u : Fin k // u ∈ A_lo} := (Fintype.equivFinOfCardEq (Fintype.card_coe A_lo)).symm
  let eA : Fin a → Fin k := fun i =>
    if h : i.val < a_hi then (eqA_hi ⟨i.val, h⟩).1
    else (eqA_lo ⟨i.val - a_hi, by omega⟩).1
  have heA_mem : ∀ i : Fin a, eA i ∈ A := fun i => by
    dsimp [eA]; split_ifs with h
    · exact (mem_filter.mp (eqA_hi ⟨i.val, h⟩).2).1
    · exact (mem_filter.mp (eqA_lo ⟨i.val - a_hi, by omega⟩).2).1
  have heA_inj : Function.Injective eA := by
    intro i j hij; dsimp [eA] at hij
    by_cases hi : i.val < a_hi <;> by_cases hj : j.val < a_hi
    · simp only [dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (by simpa using congrArg Fin.val (eqA_hi.injective (Subtype.ext hij)))
    · simp only [dif_pos hi, dif_neg hj] at hij
      exact absurd (hij ▸ (eqA_lo ⟨j.val - a_hi, by omega⟩).2)
        (Finset.disjoint_left.mp hA_disj (eqA_hi ⟨i.val, hi⟩).2)
    · simp only [dif_neg hi, dif_pos hj] at hij
      exact absurd (hij.symm ▸ (eqA_hi ⟨j.val, hj⟩).2)
        (Finset.disjoint_right.mp hA_disj (eqA_lo ⟨i.val - a_hi, by omega⟩).2)
    · simp only [dif_neg hi, dif_neg hj] at hij
      have hv : i.val - a_hi = j.val - a_hi := congrArg Fin.val (eqA_lo.injective (Subtype.ext hij))
      exact Fin.ext (by omega)
  have heA_surj : ∀ x ∈ A, ∃ j : Fin a, eA j = x := by
    intro x hx; rw [← hA_un] at hx
    rcases mem_union.mp hx with h1 | h2
    · let j0 := eqA_hi.symm ⟨x, h1⟩
      refine ⟨⟨j0.val, by omega⟩, ?_⟩
      dsimp [eA]; rw [dif_pos j0.2]
      exact congrArg Subtype.val (eqA_hi.apply_symm_apply ⟨x, h1⟩)
    · let j0 := eqA_lo.symm ⟨x, h2⟩
      refine ⟨⟨a_hi + j0.val, by omega⟩, ?_⟩
      dsimp [eA]; rw [dif_neg (by omega)]
      have hsub : (⟨a_hi + j0.val - a_hi, by omega⟩ : Fin A_lo.card) = j0 := Fin.ext (by dsimp; omega)
      rw [hsub]; exact congrArg Subtype.val (eqA_lo.apply_symm_apply ⟨x, h2⟩)
  have hA_lo_cond : ∀ i : Fin a, a_hi ≤ i.val → (H.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m := by
    intro i hi
    have heq : eA i = (eqA_lo ⟨i.val - a_hi, by omega⟩).1 := by
      dsimp only [eA]; exact dif_neg (Nat.not_lt.mpr hi)
    rw [heq]
    exact (mem_filter.mp (eqA_lo ⟨i.val - a_hi, by omega⟩).2).2
  let eqB : Fin b_hi ≃ {w : Fin k // w ∈ B_hi} := (Fintype.equivFinOfCardEq (Fintype.card_coe B_hi)).symm
  let eB : Fin b_hi → Fin k := fun w => (eqB w).1
  have heB_inj : Function.Injective eB := fun _ _ h => eqB.injective (Subtype.ext h)
  have heB_mem : ∀ w : Fin b_hi, eB w ∈ B_hi := fun w => (eqB w).2
  have heB_surj : ∀ x ∈ B_hi, ∃ w : Fin b_hi, eB w = x := fun x hx =>
    ⟨eqB.symm ⟨x, hx⟩, congrArg Subtype.val (eqB.apply_symm_apply ⟨x, hx⟩)⟩
  have hdegB_A : ∀ w : Fin k, (∃ j : Fin a, H.Adj (eA j) w) → (H.neighborFinset w).card ≤ d := by
    rintro w ⟨j, hj⟩
    have hwB : w ∈ B := ((hbip (eA j) w hj).resolve_right fun h =>
      Finset.disjoint_left.mp hdisj (heA_mem j) h.1).2
    exact hdegB w hwB
  have hdegB_hi : ∀ w : Fin b_hi, (H.neighborFinset (eB w)).card ≤ d := fun w =>
    hdegB (eB w) (mem_filter.mp (heB_mem w)).1
  have hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H.Adj (eA j) (eB w'))).card ≤ e := by
    calc _ ≤ ∑ w' : Fin b_hi, (H.neighborFinset (eB w')).card :=
          Finset.sum_le_sum fun w' _ => Finset.card_le_card_of_injOn eA
            (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
            (fun _ _ _ _ h => heA_inj h)
      _ = ∑ w ∈ B_hi, (H.neighborFinset w).card := by
          rw [← Finset.sum_coe_sort B_hi]
          exact Equiv.sum_comp eqB (fun w => (H.neighborFinset w.1).card)
      _ ≤ ∑ w ∈ B, (H.neighborFinset w).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = e := hsum_B
  -- Stage 1b: select good `φ : Fin a → Fin n`.
  set N_0 : ℕ := Nat.floor ((97 / 100 : ℝ) * (m : ℝ) * (t : ℝ))
  set D_0 : ℕ := d * e * t + b_hi
  set Q_max : ℕ := Nat.floor ((N_0 : ℝ) * (D_0 : ℝ) ^ 2 / d23)
  rcases stage1b_good_phi c H eA eB hn ht hd_small heA_inj hdegB_A hdegB_hi hsum_degB
      hA_lo_cond hsize_a hmt_n ha_hi_le hbhi_gt hbhi_d_le he_lb hm hm_lb
    with ⟨φ, hφ_inj, hnr_φ, hBbad_le⟩
  let Bbad : Finset (Fin b_hi) :=
    Finset.univ.filter fun w : Fin b_hi =>
      (N_0 : ℝ) / 100 < (((P_raw c H eA eB φ w).filter fun p =>
        Q_max < c4Count (conflictGraph c H eA eB φ) (Finset.univ.biUnion (P_raw c H eA eB φ)) p).card : ℝ)
  let B_good : Finset (Fin b_hi) := Finset.univ \ Bbad
  let B_bad_k : Finset (Fin k) := Bbad.image eB
  let B_good_k : Finset (Fin k) := B_good.image eB
  have hBbad_card_eq : B_bad_k.card = Bbad.card := Finset.card_image_of_injective _ heB_inj
  have hBbad_d2t : (B_bad_k.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 1000 := by
    rw [hBbad_card_eq]
    have hL2_d16 : L ^ 2 ≤ d16 := (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 7)).trans hL7
    calc (Bbad.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ)
        ≤ ((b_hi : ℝ) / (5 * d16)) * (d : ℝ) ^ 2 * (t : ℝ) := by gcongr
      _ = (((b_hi : ℝ) * (d : ℝ)) / (5 * d16)) * ((d : ℝ) * (t : ℝ)) := by ring
      _ ≤ ((4 * L * (e : ℝ)) / (5 * d16)) * ((d : ℝ) * (t : ℝ)) := by gcongr
      _ = (4 * L ^ 2 / (7500 * d16)) * ((1500 * (d : ℝ) * (e : ℝ) / L) * (t : ℝ)) := by
          field_simp [hL_pos.ne', hd16_pos.ne']; ring
      _ ≤ (1 / 1000 : ℝ) * ((m : ℝ) * (t : ℝ)) := by
          have hc : 4 * L ^ 2 / (7500 * d16) ≤ 1 / 1000 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          exact mul_le_mul hc (mul_le_mul_of_nonneg_right hm_div ht_pos.le) (by positivity) (by norm_num)
      _ = _ := by ring
  have hBbad_1000 : 1000 * (B_bad_k.card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by
      calc (1 : ℝ) ≤ d16 ^ 6 := one_le_pow₀ hd16_1
        _ ≤ (d : ℝ) := hd16_6
    have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hd2t1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 * (t : ℝ) := by
      calc (1 : ℝ) = 1 * 1 * 1 := by ring
        _ ≤ (d : ℝ) * (d : ℝ) * (t : ℝ) := by gcongr
        _ = (d : ℝ) ^ 2 * (t : ℝ) := by ring
    have h1 : (B_bad_k.card : ℝ) * 1 ≤ (B_bad_k.card : ℝ) * ((d : ℝ) ^ 2 * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left hd2t1 (Nat.cast_nonneg _)
    linarith only [h1, hBbad_d2t]
  -- Stage 2: greedily embed `B_bad_k`.
  have hBbad_disj_A : Disjoint B_bad_k A := by
    rw [Finset.disjoint_left]; intro x hx hxA
    rcases Finset.mem_image.mp hx with ⟨w, _, rfl⟩
    exact Finset.disjoint_right.mp hdisj (mem_filter.mp (heB_mem w)).1 hxA
  have hBbad_bip : ∀ w ∈ B_bad_k, ∀ x : Fin k, H.Adj w x → x ∈ A := fun w hw x ha => by
    rcases Finset.mem_image.mp hw with ⟨w0, _, rfl⟩
    exact ((hbip (eB w0) x ha).resolve_left fun h =>
      Finset.disjoint_right.mp hdisj (mem_filter.mp (heB_mem w0)).1 h.1).2
  have hBbad_deg : ∀ w ∈ B_bad_k, (H.neighborFinset w).card ≤ d := fun w hw => by
    rcases Finset.mem_image.mp hw with ⟨w0, _, rfl⟩
    exact hdegB_hi w0
  have hBbad_colCap : (∅ : Finset (Fin m)).card + ∑ z ∈ B_bad_k, (H.neighborFinset z).card ≤ B_bad_k.card * d := by
    simp only [Finset.card_empty, zero_add]
    calc ∑ z ∈ B_bad_k, (H.neighborFinset z).card ≤ ∑ _z ∈ B_bad_k, d := Finset.sum_le_sum hBbad_deg
      _ = B_bad_k.card * d := by simp
  have hBbad_fit : ∀ w ∈ B_bad_k,
      ((∅ : Finset (Fin n)) ∪ Finset.univ.image φ).card + B_bad_k.card +
      (nonrainSet c H eA w φ \ Finset.univ.image φ).card + d * (B_bad_k.card * d) * t < n := by
    intro w _
    have him : (Finset.univ.image φ).card ≤ a := Finset.card_image_le.trans (by simp)
    have hnr := hnr_φ w
    have hR : (a : ℝ) + (B_bad_k.card : ℝ) + ((nonrainSet c H eA w φ \ Finset.univ.image φ).card : ℝ) +
        (B_bad_k.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) < (n : ℝ) := by
      have hnrR : 100 * ((nonrainSet c H eA w φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        exact_mod_cast hnr
      have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have hmt_pos : 0 < (m : ℝ) * (t : ℝ) :=
        mul_pos (lt_of_lt_of_le (by positivity) hm_lb) (by exact_mod_cast ht)
      linarith only [ha_1000, hBbad_1000, hnrR, hBbad_d2t, hnR, hmt_pos]
    have hN_lt : a + B_bad_k.card + (nonrainSet c H eA w φ \ Finset.univ.image φ).card +
        B_bad_k.card * d ^ 2 * t < n := by exact_mod_cast hR
    have heq_mul : d * (B_bad_k.card * d) * t = B_bad_k.card * d ^ 2 * t := by ring
    simp only [Finset.empty_union, heq_mul]; omega
  rcases greedy_embed_bipartite_subset (by omega) c H A eA heA_inj φ B_bad_k
      hBbad_disj_A hBbad_bip d (B_bad_k.card * d) hBbad_deg ∅ ∅ hBbad_colCap hBbad_fit
    with ⟨f_bad, hf_bad_av, hf_bad_nr, hf_bad_inj, _, hf_bad_rain⟩
  let usedV_bad : Finset (Fin n) := B_bad_k.image f_bad
  let usedC_bad : Finset (Fin m) :=
    B_bad_k.biUnion fun w => (Finset.univ.filter fun j : Fin a => H.Adj (eA j) w).image fun j => c.color (f_bad w) (φ j)
  have husedV_bad_le : usedV_bad.card ≤ B_bad_k.card := Finset.card_image_le
  have husedC_bad_le : usedC_bad.card ≤ B_bad_k.card * d := by
    calc usedC_bad.card ≤ ∑ w ∈ B_bad_k, (Finset.univ.filter fun j : Fin a => H.Adj (eA j) w).card :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      _ ≤ ∑ w ∈ B_bad_k, (H.neighborFinset w).card :=
          Finset.sum_le_sum fun w _ => Finset.card_le_card_of_injOn eA
            (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
            (fun _ _ _ _ h => heA_inj h)
      _ ≤ ∑ _w ∈ B_bad_k, d := Finset.sum_le_sum hBbad_deg
      _ = B_bad_k.card * d := by simp
  -- Build `P_clean`, trim to `P_init` of exact size `N_0`, and construct `rd0`.
  let Gc := conflictGraph c H eA eB φ
  let U_raw := Finset.univ.biUnion (P_raw c H eA eB φ)
  let P_clean : Fin b_hi → Finset (Fin b_hi × Fin n) := fun w =>
    (P_raw c H eA eB φ w).filter fun p =>
      c4Count Gc U_raw p ≤ Q_max ∧
      p.2 ∉ usedV_bad ∧
      ∀ j : Fin a, H.Adj (eA j) (eB w) → c.color p.2 (φ j) ∉ usedC_bad
  have hmt_ge_1000 : (1000 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_pos
    linarith [he_small]
  have hN0_lb : (96 / 100 : ℝ) * (m : ℝ) * (t : ℝ) ≤ (N_0 : ℝ) := by
    have hfl : (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) - 1 < (N_0 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hN0_ub : (N_0 : ℝ) ≤ (97 / 100 : ℝ) * (m : ℝ) * (t : ℝ) := Nat.floor_le (by positivity)
  have hN0_pos : 1 ≤ N_0 := Nat.le_floor (by norm_cast; linarith)
  have hP_clean_ge : ∀ w ∈ B_good, N_0 ≤ (P_clean w).card := by
    intro w hw
    have hw_nb : w ∉ Bbad := (mem_sdiff.mp hw).2
    let badC4 := (P_raw c H eA eB φ w).filter fun p => Q_max < c4Count Gc U_raw p
    have hbadC4_le : (badC4.card : ℝ) ≤ (N_0 : ℝ) / 100 := by
      by_contra hlt; push Not at hlt
      exact hw_nb (mem_filter.mpr ⟨mem_univ _, hlt⟩)
    let badV := usedV_bad.image fun u => (w, u)
    let Jw := Finset.univ.filter fun j : Fin a => H.Adj (eA j) (eB w)
    have hJw_le : Jw.card ≤ d :=
      (Finset.card_le_card_of_injOn eA
        (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
        (fun _ _ _ _ h => heA_inj h)).trans (hdegB_hi w)
    let badCol := Jw.biUnion fun j => usedC_bad.biUnion fun col =>
      (c.colorNeighbors (φ j) col).image fun u => (w, u)
    have hbadCol_le : badCol.card ≤ B_bad_k.card * d ^ 2 * t := by
      calc badCol.card
          ≤ ∑ j ∈ Jw, ∑ col ∈ usedC_bad, (c.colorNeighbors (φ j) col).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        _ = Jw.card * usedC_bad.card * t := by simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
        _ ≤ d * (B_bad_k.card * d) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hJw_le husedC_bad_le)
        _ = B_bad_k.card * d ^ 2 * t := by ring
    have hcov : P_raw c H eA eB φ w ⊆ P_clean w ∪ badC4 ∪ badV ∪ badCol := by
      intro p hp
      have hp1 : p.1 = w := by rcases Finset.mem_map.mp hp with ⟨_, _, rfl⟩; rfl
      by_cases h1 : Q_max < c4Count Gc U_raw p
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1⟩)))
      · by_cases h2 : p.2 ∈ usedV_bad
        · exact mem_union_left _ (mem_union_right _ (Finset.mem_image.mpr ⟨p.2, h2, Prod.ext hp1.symm rfl⟩))
        · by_cases h3 : ∃ j : Fin a, H.Adj (eA j) (eB w) ∧ c.color p.2 (φ j) ∈ usedC_bad
          · rcases h3 with ⟨j, hadj, hcm⟩
            have hne : p.2 ≠ φ j := fun heq => by
              rcases Finset.mem_map.mp hp with ⟨u, hu, hpu⟩
              have : p.2 = u := congrArg Prod.snd hpu.symm
              exact (mem_sdiff.mp hu).2 (mem_union_left _ (this ▸ heq ▸ Finset.mem_image_of_mem _ (mem_univ j)))
            exact mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hadj⟩,
              Finset.mem_biUnion.mpr ⟨c.color p.2 (φ j), hcm,
                Finset.mem_image.mpr ⟨p.2, BalancedColoring.mem_colorNeighbors.mpr ⟨hne, c.symm (φ j) p.2⟩,
                  Prod.ext hp1.symm rfl⟩⟩⟩)
          · push Not at h1 h3
            exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2, h3⟩)))
    have hraw_card : n ≤ (P_raw c H eA eB φ w).card + (Finset.univ.image φ).card +
        (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card := by
      have h1 : (P_raw c H eA eB φ w).card =
          (Finset.univ \ (Finset.univ.image φ ∪ nonrainSet c H eA (eB w) φ)).card := Finset.card_map _
      rw [h1]
      have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image φ ∪ nonrainSet c H eA (eB w) φ))
      rw [Finset.card_univ, Fintype.card_fin] at hsd
      have heq_u : Finset.univ.image φ ∪ nonrainSet c H eA (eB w) φ =
          Finset.univ.image φ ∪ (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ) := by
        ext v; by_cases hv : v ∈ Finset.univ.image φ <;> simp [hv]
      rw [heq_u] at hsd
      have hcu := Finset.card_union_le (Finset.univ.image φ) (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ)
      calc n = (Finset.univ \ (Finset.univ.image φ ∪ (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ))).card +
                (Finset.univ.image φ ∪ (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ)).card := hsd.symm
        _ ≤ (Finset.univ \ (Finset.univ.image φ ∪ (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ))).card +
                ((Finset.univ.image φ).card + (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card) :=
              Nat.add_le_add_left hcu _
        _ = (Finset.univ \ (Finset.univ.image φ ∪ nonrainSet c H eA (eB w) φ)).card +
                (Finset.univ.image φ).card + (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card := by
              rw [heq_u, Nat.add_assoc]
    have hcov_card : (P_raw c H eA eB φ w).card ≤ (P_clean w).card + badC4.card + badV.card + badCol.card :=
      calc (P_raw c H eA eB φ w).card
          ≤ (P_clean w ∪ badC4 ∪ badV ∪ badCol).card := Finset.card_le_card hcov
        _ ≤ (P_clean w ∪ badC4 ∪ badV).card + badCol.card := Finset.card_union_le _ _
        _ ≤ ((P_clean w ∪ badC4).card + badV.card) + badCol.card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ (((P_clean w).card + badC4.card) + badV.card) + badCol.card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
    have hR : (N_0 : ℝ) ≤ ((P_clean w).card : ℝ) := by
      have h1N : n ≤ (P_clean w).card + badC4.card + badV.card + badCol.card +
          (Finset.univ.image φ).card + (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card := by
        calc n ≤ (P_raw c H eA eB φ w).card + (Finset.univ.image φ).card +
                  (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card := hraw_card
          _ ≤ ((P_clean w).card + badC4.card + badV.card + badCol.card) + (Finset.univ.image φ).card +
                  (nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card :=
                Nat.add_le_add_right (Nat.add_le_add_right hcov_card _) _
      have h1 : (n : ℝ) ≤ ((P_clean w).card : ℝ) + (badC4.card : ℝ) + (badV.card : ℝ) + (badCol.card : ℝ) +
          ((Finset.univ.image φ).card : ℝ) + ((nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card : ℝ) := by
        exact_mod_cast h1N
      have himR : ((Finset.univ.image φ).card : ℝ) ≤ (a : ℝ) := by
        exact_mod_cast (Finset.card_image_le.trans (by simp) : (Finset.univ.image φ).card ≤ a)
      have hnrR : 100 * ((nonrainSet c H eA (eB w) φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        exact_mod_cast hnr_φ (eB w)
      have hbVR : (badV.card : ℝ) ≤ (B_bad_k.card : ℝ) := by
        exact_mod_cast ((Finset.card_image_le : badV.card ≤ usedV_bad.card).trans husedV_bad_le)
      have hbCR : (badCol.card : ℝ) ≤ (B_bad_k.card : ℝ) * (d : ℝ) ^ 2 * (t : ℝ) := by
        exact_mod_cast hbadCol_le
      have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      linarith only [h1, hbadC4_le, himR, hnrR, hbVR, hbCR, hN0_ub, ha_1000, hBbad_1000, hBbad_d2t, hnR]
    exact_mod_cast hR
  let P_init : Fin b_hi → Finset (Fin b_hi × Fin n) := fun w =>
    if hw : w ∈ B_good then (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose else ∅
  have hP_init_sub_clean : ∀ w ∈ B_good, P_init w ⊆ P_clean w := fun w hw => by
    dsimp [P_init]; rw [dif_pos hw]; exact (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose_spec.1
  have hP_init_card : ∀ w ∈ B_good, (P_init w).card = N_0 := fun w hw => by
    dsimp [P_init]; rw [dif_pos hw]; exact (Finset.exists_subset_card_eq (hP_clean_ge w hw)).choose_spec.2
  have hP_init_sub_raw : ∀ w ∈ B_good, P_init w ⊆ P_raw c H eA eB φ w := fun w hw =>
    (hP_init_sub_clean w hw).trans (Finset.filter_subset _ _)
  have hU_sub_raw : B_good.biUnion P_init ⊆ U_raw := by
    intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, hw, hpP⟩
    exact Finset.mem_biUnion.mpr ⟨w, mem_univ _, hP_init_sub_raw w hw hpP⟩
  let rd0 : RoundData Gc B_good P_init N_0 D_0 (d ^ 2 * t + 1) Q_max :=
    { hN := hN0_pos
      hD := by
        dsimp [D_0]
        exact Nat.le_add_right_of_le (Nat.mul_pos (Nat.mul_pos (by omega) he_pos) ht)
      hdisj := fun w₁ hw₁ w₂ hw₂ hne => by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have h1 : p.1 = w₁ := by rcases Finset.mem_map.mp (hP_init_sub_raw w₁ hw₁ hp1) with ⟨_, _, rfl⟩; rfl
        have h2 : p.1 = w₂ := by rcases Finset.mem_map.mp (hP_init_sub_raw w₂ hw₂ hp2) with ⟨_, _, rfl⟩; rfl
        exact hne (h1.symm.trans h2)
      hcard := hP_init_card
      hindep := fun w hw u hu v hv hadj => by
        have h1 : u.1 = w := by rcases Finset.mem_map.mp (hP_init_sub_raw w hw hu) with ⟨_, _, rfl⟩; rfl
        have h2 : v.1 = w := by rcases Finset.mem_map.mp (hP_init_sub_raw w hw hv) with ⟨_, _, rfl⟩; rfl
        exact hadj.1 (h1.trans h2.symm)
      hdeg := fun w hw u hu => by
        have h1 : u.1 = w := by rcases Finset.mem_map.mp (hP_init_sub_raw w hw hu) with ⟨_, _, rfl⟩; rfl
        have hsub : degIn Gc (B_good.biUnion P_init) u ≤ degIn Gc U_raw u :=
          Finset.card_le_card (Finset.filter_subset_filter _ hU_sub_raw)
        have h2 := degIn_conflictGraph_le c H eA eB heA_inj hdegB_hi hsum_degB φ u.1 u.2
        exact hsub.trans (by simpa [U_raw, Gc, D_0] using h2)
      hdeg_part := fun w hw u hu w' hw' => by
        have hsub : degIn Gc (P_init w') u ≤ degIn Gc (P_raw c H eA eB φ w') u :=
          Finset.card_le_card (Finset.filter_subset_filter _ (hP_init_sub_raw w' hw'))
        have h2 := degIn_part_conflictGraph_le c H eA eB heA_inj hdegB_hi φ u.1 w' u.2
        exact hsub.trans (by simpa [Gc] using h2)
      hc4 := fun w hw u hu => by
        have hqc : c4Count Gc U_raw u ≤ Q_max := (mem_filter.mp (hP_init_sub_clean w hw hu)).2.1
        exact (c4Count_mono Gc hU_sub_raw u).trans hqc }
  -- Stage 3: solve `rd0` via `stage3_solve_nibble`!
  have hb0 : 0 < b_hi := Nat.cast_pos.mp (lt_trans (by positivity) hbhi_gt)
  have : Nonempty (Fin b_hi × Fin n) := ⟨(⟨0, hb0⟩, ⟨0, by rw [hn]; omega⟩)⟩
  rcases stage3_solve_nibble Gc B_good P_init N_0 D_0 (d ^ 2 * t + 1) Q_max rd0 hd_small ht
      he_lb hm_div hbhi_gt hbhi_d_le ((Finset.card_le_univ B_good).trans (by simp))
      hN0_lb hN0_ub rfl rfl rfl
    with ⟨f_good, hf_good_mem, hf_good_ind⟩
  have hf_good_fst : ∀ w ∈ B_good, (f_good w).1 = w := fun w hw => by
    rcases Finset.mem_map.mp (hP_init_sub_raw w hw (hf_good_mem w hw)) with ⟨_, _, heq⟩
    exact congrArg Prod.fst heq.symm
  let usedV_good : Finset (Fin n) := B_good.image fun w => (f_good w).2
  let usedC_good : Finset (Fin m) :=
    B_good.biUnion fun w => (Finset.univ.filter fun j : Fin a => H.Adj (eA j) (eB w)).image
      fun j => c.color (f_good w).2 (φ j)
  -- Stage 4: greedily embed `B_lo`.
  let usedV_4 : Finset (Fin n) := usedV_bad ∪ usedV_good
  let usedC_4 : Finset (Fin m) := usedC_bad ∪ usedC_good
  have hB_lo_disj_A : Disjoint B_lo A := hdisj.symm.mono_left (Finset.filter_subset _ _)
  have hB_lo_bip : ∀ w ∈ B_lo, ∀ x : Fin k, H.Adj w x → x ∈ A := fun w hw x ha =>
    ((hbip w x ha).resolve_left fun h => Finset.disjoint_right.mp hdisj (mem_filter.mp hw).1 h.1).2
  have hB_lo_deg : ∀ w ∈ B_lo, (H.neighborFinset w).card ≤ τ := fun w hw => (mem_filter.mp hw).2
  have husedC_4_le : usedC_4.card ≤ ∑ w ∈ B_hi, (H.neighborFinset w).card := by
    have hbad_c : usedC_bad.card ≤ ∑ w ∈ B_bad_k, (H.neighborFinset w).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ =>
        Finset.card_image_le.trans (Finset.card_le_card_of_injOn eA
          (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
          (fun _ _ _ _ h => heA_inj h)))
    have hgood_c : usedC_good.card ≤ ∑ w ∈ B_good_k, (H.neighborFinset w).card := by
      calc usedC_good.card ≤ ∑ w ∈ B_good, (H.neighborFinset (eB w)).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w _ =>
              Finset.card_image_le.trans (Finset.card_le_card_of_injOn eA
                (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
                (fun _ _ _ _ h => heA_inj h)))
        _ = ∑ w ∈ B_good_k, (H.neighborFinset w).card :=
            (Finset.sum_image (f := fun w => (H.neighborFinset w).card) (fun _ _ _ _ h => heB_inj h)).symm
    have hdisj_bg : Disjoint B_bad_k B_good_k := by
      rw [Finset.disjoint_left]; intro x h1 h2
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
    calc usedC_4.card ≤ usedC_bad.card + usedC_good.card := Finset.card_union_le _ _
      _ ≤ ∑ w ∈ B_bad_k, (H.neighborFinset w).card + ∑ w ∈ B_good_k, (H.neighborFinset w).card :=
          Nat.add_le_add hbad_c hgood_c
      _ = ∑ w ∈ B_bad_k ∪ B_good_k, (H.neighborFinset w).card := (Finset.sum_union hdisj_bg).symm
      _ = ∑ w ∈ B_hi, (H.neighborFinset w).card := by rw [hun_bg]
  have hB_lo_colCap : usedC_4.card + ∑ z ∈ B_lo, (H.neighborFinset z).card ≤ e := by
    calc _ ≤ ∑ w ∈ B_hi, (H.neighborFinset w).card + ∑ w ∈ B_lo, (H.neighborFinset w).card :=
            Nat.add_le_add_right husedC_4_le _
      _ = ∑ w ∈ B_hi ∪ B_lo, (H.neighborFinset w).card := (Finset.sum_union hB_disj).symm
      _ = e := by rw [hB_un, hsum_B]
  have hB_lo_fit : ∀ w ∈ B_lo,
      (usedV_4 ∪ Finset.univ.image φ).card + B_lo.card +
      (nonrainSet c H eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by
    intro w _
    have hV4_le : usedV_4.card + B_lo.card ≤ B.card := by
      have h1 : usedV_bad.card ≤ Bbad.card := Finset.card_image_le.trans (by rw [hBbad_card_eq])
      have h2 : usedV_good.card ≤ B_good.card := Finset.card_image_le
      have h3 : Bbad.card + B_good.card = B_hi.card := by
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bbad)
        rw [Finset.card_univ, Fintype.card_fin] at hsd
        change Bbad.card + (Finset.univ \ Bbad).card = b_hi
        rw [Nat.add_comm]; exact hsd
      have h4 : B_hi.card + B_lo.card = B.card := by
        have := Finset.card_union_of_disjoint hB_disj; rw [hB_un] at this; exact this.symm
      have h5 := Finset.card_union_le usedV_bad usedV_good
      calc usedV_4.card + B_lo.card
          ≤ (usedV_bad.card + usedV_good.card) + B_lo.card := Nat.add_le_add_right h5 _
        _ ≤ (Bbad.card + B_good.card) + B_lo.card := Nat.add_le_add_right (Nat.add_le_add h1 h2) _
        _ = B_hi.card + B_lo.card := by rw [h3]
        _ = B.card := h4
    have hτ_le : (τ : ℝ) * (e : ℝ) * (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / 6000 := by
      have hτR : (τ : ℝ) ≤ (d : ℝ) / (4 * L) := Nat.floor_le (by positivity)
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hτR he_pos_R.le) ht_pos.le
      have h2 := mul_le_mul_of_nonneg_right hm_div ht_pos.le
      have heq : ((d : ℝ) / (4 * L)) * (e : ℝ) * (t : ℝ) = (1500 * (d : ℝ) * (e : ℝ) / L * (t : ℝ)) / 6000 := by ring
      linarith only [h1, h2, heq]
    have hcu := Finset.card_union_le usedV_4 (Finset.univ.image φ)
    have him : (Finset.univ.image φ).card ≤ a :=
      Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hR : ((B.card : ℝ)) + (a : ℝ) + ((nonrainSet c H eA w φ \ Finset.univ.image φ).card : ℝ) +
        (τ : ℝ) * (e : ℝ) * (t : ℝ) < (n : ℝ) := by
      have hBR : (B.card : ℝ) ≤ (e : ℝ) := by exact_mod_cast hB_le_e
      have hnrR : 100 * ((nonrainSet c H eA w φ \ Finset.univ.image φ).card : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        exact_mod_cast hnr_φ w
      have hnR : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      linarith [hBR, he_small, ha_1000, hnrR, hτ_le, hmt_ge_1000]
    have hN : B.card + a + (nonrainSet c H eA w φ \ Finset.univ.image φ).card + τ * e * t < n := by
      exact_mod_cast hR
    omega
  rcases greedy_embed_bipartite_subset (by omega) c H A eA heA_inj φ B_lo
      hB_lo_disj_A hB_lo_bip τ e hB_lo_deg usedV_4 usedC_4 hB_lo_colCap hB_lo_fit
    with ⟨f_lo, hf_lo_av, hf_lo_nr, hf_lo_inj, hf_lo_uc, hf_lo_rain⟩
  -- Assemble the full rainbow embedding `F : Fin k → Fin n` via `assemble_bipartite_rainbow`!
  have hgood_mem_clean : ∀ w ∈ B_good, f_good w ∈ P_clean w := fun w hw =>
    hP_init_sub_clean w hw (hf_good_mem w hw)
  have hgood_not_im : ∀ w ∈ B_good, (f_good w).2 ∉ Finset.univ.image φ := fun w hw => by
    rcases Finset.mem_map.mp (mem_filter.mp (hgood_mem_clean w hw)).1 with ⟨u, hu, heq⟩
    have h2 : (f_good w).2 = u := congrArg Prod.snd heq.symm
    exact fun h => (mem_sdiff.mp hu).2 (mem_union_left _ (h2 ▸ h))
  have hgood_not_nr : ∀ w ∈ B_good, (f_good w).2 ∉ nonrainSet c H eA (eB w) φ := fun w hw => by
    rcases Finset.mem_map.mp (mem_filter.mp (hgood_mem_clean w hw)).1 with ⟨u, hu, heq⟩
    have h2 : (f_good w).2 = u := congrArg Prod.snd heq.symm
    exact fun h => (mem_sdiff.mp hu).2 (mem_union_right _ (h2 ▸ h))
  have hgood_not_bad : ∀ w ∈ B_good, (f_good w).2 ∉ usedV_bad := fun w hw =>
    (mem_filter.mp (hgood_mem_clean w hw)).2.2.1
  have hgood_not_cbad : ∀ w ∈ B_good, ∀ j : Fin a, H.Adj (eA j) (eB w) →
      c.color (f_good w).2 (φ j) ∉ usedC_bad := fun w hw =>
    (mem_filter.mp (hgood_mem_clean w hw)).2.2.2
  exact assemble_bipartite_rainbow c H A B B_hi B_lo eA eB φ Bbad B_good f_bad f_lo f_good
    hdisj hun hbip hB_disj hB_un (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    heA_mem heA_inj heA_surj heB_mem heB_inj heB_surj hφ_inj rfl
    hf_bad_av hf_bad_inj hf_bad_rain hf_good_fst hf_good_ind
    hgood_not_im hgood_not_nr hgood_not_bad hgood_not_cbad
    hf_lo_av hf_lo_inj hf_lo_uc hf_lo_rain

/-- **General Bipartite Log-Saving Degeneracy Law (`Real.rpow`-free, ALL `t ≥ 1`):**
For every finite bipartite graph `H = (A ∪ B, E)` on `Fin k` without isolated vertices,
`Δ(B) ≤ d` (`d ≥ 2`), `e = |E| ≥ 1`, and every balanced `m`-coloring of `K_{mt+1}` with
`1500 * d * e ≤ m * ln(d + 2)`, `H` admits a rainbow copy. -/
theorem hasRainbow_bipartite_log_degeneracy {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasRainbow c H := by
  refine hasRainbow_bipartite_log_degeneracy_classical c hn ht H A B hdisj hun hbip hno_iso hd
    ?_ ?_ ?_
  · intro w hw
    convert hdegB w hw using 2
    ext x; simp [SimpleGraph.mem_neighborFinset]
  · convert he_pos using 2
    ext e; simp [SimpleGraph.mem_edgeFinset]
  · convert hm using 2
    all_goals
      congr 1; congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]

/-- `HasBalancedRainbowPropertyAt` form of the General Bipartite Log-Saving Degeneracy Law. -/
theorem hasBalancedRainbowPropertyAt_bipartite_log_degeneracy {m k d : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2)) :
    HasBalancedRainbowPropertyAt H m := by
  refine ⟨1, fun t ht c => ?_⟩
  exact hasRainbow_bipartite_log_degeneracy c rfl ht H A B hdisj hun hbip hno_iso hd hdegB he_pos hm

/-- Direct `FormalConjectures` bridge for the General Bipartite Log-Saving Degeneracy Law. -/
theorem fc_hasRainbow_bipartite_log_degeneracy {m t k d : ℕ} (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k))
    (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hbip : ∀ u v : Fin k, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
    (hno_iso : ∀ v : Fin k, ∃ w : Fin k, H.Adj v w)
    (hd : 2 ≤ d)
    (hdegB : ∀ w ∈ B, (H.neighborFinset w).card ≤ d)
    (he_pos : 1 ≤ H.edgeFinset.card)
    (hm : (1500 : ℝ) * (d : ℝ) * (H.edgeFinset.card : ℝ) ≤ (m : ℝ) * Real.log ((d : ℝ) + 2))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : H.Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0
    have hm0 : m = 0 := by omega
    subst hm0; simp at hm
    have h1 : (0 : ℝ) < 1500 * (d : ℝ) * (H.edgeFinset.card : ℝ) := by positivity
    linarith
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal H).mp
    (hasRainbow_bipartite_log_degeneracy (balancedColoringOfFC hm_pos rfl C hbal) rfl ht
      H A B hdisj hun hbip hno_iso hd hdegB he_pos hm)

end Erdos811.BipartiteLogDegeneracy
