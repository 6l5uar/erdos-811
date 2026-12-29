import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.CkUniform
import Erdos811.ZeroDensityBarriers
import Erdos811.JansonInequality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum


/-!
# The `ℓ`-Path Shadow–Janson Theorem for Rainbow Cycles (`CycleJansonLaw.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

**ZERO spectral theory. ZERO external citations. ZERO Stirling.**

Using our self-contained finite Harris/FKG + Weighted Janson inequality
(`Erdos811.Janson.janson_ineq_weighted`) and the **delete-one-unfixed-edge**
`ℓ`-path codegree lemma (`codegree_ell_path_le`), we prove:

1. **Cube-Root Cycle Slack Law (`hasRainbow_Ck_cubeRoot_slack`):**
   For ALL `k, m, t : ℕ` with `10^6 ≤ m`, `4 ≤ k`, `k ≤ m + 3`,
   `64 * m * ln m ≤ (m - k + 3)^3`, `18 * m^2 ≤ t`, and every
   `c : BalancedColoring (m * t + 1) m t`: `HasRainbow c (graphCycle k)`.
   *(i.e. `m₀(C_k) ≤ k + 4 * (k ln k)^(1/3)`!)*

2. **Polylogarithmic Cycle Slack Law (`hasRainbow_Ck_polylog_slack`):**
   For ALL `k, m, t : ℕ` with `60 ≤ m`, `ℓ := Nat.ceil (Real.log m)`,
   `ℓ + 1 < k`, `k ≤ m + ℓ`, `24 * ℓ^2 * ln m ≤ m - k + ℓ`, `6 * ℓ * m^2 ≤ t`,
   and every `c : BalancedColoring (m * t + 1) m t`: `HasRainbow c (graphCycle k)`.
   *(i.e. **`m₀(C_k) ≤ k + O((ln k)³)`** — beating every spectral bound `1.385k`,
   `2k - 7`, etc. with a purely combinatorial/probabilistic proof!)*

3. **`HasBalancedRainbowPropertyAt` & `FormalConjectures` bridges:**
   `hasBalancedRainbowPropertyAt_Ck_cubeRoot_slack`,
   `hasBalancedRainbowPropertyAt_Ck_polylog_slack`,
   `fc_hasRainbow_Ck_cubeRoot_slack`,
   `fc_hasRainbow_Ck_polylog_slack`.
-/

namespace Erdos811.CycleJanson

open Finset Erdos811 Erdos811.Janson Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open scoped BigOperators

private lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hun : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    exact hun.trans (by linarith)

/-! ### 1. Binomial Mode Lower Bound (`Pr[|B| = b] ≥ 1 / (m + 1)` at `p = b / m`) -/

/-- Probability mass of `Bin(m, b / m)` at `j`. -/
noncomputable def binMass (m b j : ℕ) : ℝ :=
  (m.choose j : ℝ) * ((b : ℝ) / (m : ℝ)) ^ j * (1 - (b : ℝ) / (m : ℝ)) ^ (m - j)

lemma binMass_nonneg {m b j : ℕ} (hm : 0 < m) (hb : b ≤ m) : 0 ≤ binMass m b j := by
  unfold binMass
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ (b : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_r.le
  have hp1 : 0 ≤ 1 - (b : ℝ) / m := by
    have : (b : ℝ) / m ≤ 1 := (div_le_one hm_r).mpr (by exact_mod_cast hb)
    linarith
  positivity

lemma sum_binMass_eq_one {m b : ℕ} : ∑ j ∈ Finset.range (m + 1), binMass m b j = 1 := by
  have h := add_pow ((b : ℝ) / (m : ℝ)) (1 - (b : ℝ) / (m : ℝ)) m
  rw [show (b : ℝ) / (m : ℝ) + (1 - (b : ℝ) / (m : ℝ)) = 1 by ring, one_pow] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold binMass; ring

/-- At `p = b / m`, the mode of `Bin(m, p)` is attained at `j = b`. -/
lemma binMass_le_mode {m b j : ℕ} (hm : 0 < m) (hb : b ≤ m) (hj : j ≤ m) :
    binMass m b j ≤ binMass m b b := by
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have hp0 : 0 ≤ (b : ℝ) / m := div_nonneg (Nat.cast_nonneg _) hm_r.le
  have hq0 : 0 ≤ 1 - (b : ℝ) / m := by
    have : (b : ℝ) / m ≤ 1 := (div_le_one hm_r).mpr (by exact_mod_cast hb)
    linarith
  have hstep_up : ∀ i : ℕ, i < b → binMass m b i ≤ binMass m b (i + 1) := by
    intro i hi
    have hi_lt : i < m := lt_of_lt_of_le hi hb
    unfold binMass
    have hch : ((m.choose (i + 1) : ℕ) : ℝ) * (i + 1 : ℝ) =
        ((m.choose i : ℕ) : ℝ) * (m - i : ℝ) := by
      have h := Nat.choose_succ_right_eq m i
      have hR : ((m.choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((m.choose i * (m - i) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub hi_lt.le] at hR
      exact hR
    have hpow_j : ((b : ℝ) / m) ^ (i + 1) = ((b : ℝ) / m) ^ i * ((b : ℝ) / m) := pow_succ _ _
    have hpow_q : (1 - (b : ℝ) / m) ^ (m - i) =
        (1 - (b : ℝ) / m) ^ (m - (i + 1)) * (1 - (b : ℝ) / m) := by
      rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ]
    rw [hpow_j, hpow_q]
    have hmain : (i + 1 : ℝ) * (1 - (b : ℝ) / m) ≤ (m - i : ℝ) * ((b : ℝ) / m) := by
      have hnat : ((i + 1 : ℕ) : ℝ) * (m - b : ℝ) ≤ ((m - i : ℕ) : ℝ) * (b : ℝ) := by
        have : (i + 1) * (m - b) ≤ (m - i) * b := by
          zify [show b ≤ m by omega, show i ≤ m by omega]
          nlinarith
        exact_mod_cast this
      have h1 : (1 - (b : ℝ) / m) = ((m - b : ℝ)) / m := by field_simp [hm_r.ne']
      rw [h1]
      have hcast1 : ((i + 1 : ℕ) : ℝ) = (i + 1 : ℝ) := by push_cast; rfl
      have hcast2 : ((m - i : ℕ) : ℝ) = (m - i : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast1, hcast2] at hnat
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hnat hm_r.le
    have hfac : 0 ≤ ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1))) /
        (i + 1 : ℝ) := by positivity
    have hrew : (m.choose (i + 1) : ℝ) = (m.choose i : ℝ) * (m - i : ℝ) / (i + 1 : ℝ) := by
      have hpos : (0 : ℝ) < i + 1 := by positivity
      exact (eq_div_iff hpos.ne').mpr hch
    rw [hrew]
    have hpos : (0 : ℝ) < i + 1 := by positivity
    have hlin := mul_le_mul_of_nonneg_left hmain hfac
    have hL : ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1)) / (i + 1)) *
        ((i + 1) * (1 - (b : ℝ) / m)) =
        (m.choose i : ℝ) * ((b : ℝ) / m) ^ i * ((1 - (b : ℝ) / m) ^ (m - (i + 1)) * (1 - (b : ℝ) / m)) := by
      field_simp [hpos.ne']
    have hR : ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1)) / (i + 1)) *
        ((m - i) * ((b : ℝ) / m)) =
        (m.choose i : ℝ) * (m - i) / (i + 1) * (((b : ℝ) / m) ^ i * ((b : ℝ) / m)) *
          (1 - (b : ℝ) / m) ^ (m - (i + 1)) := by
      field_simp [hpos.ne']
    linarith
  have hstep_dn : ∀ i : ℕ, b ≤ i → i < m → binMass m b (i + 1) ≤ binMass m b i := by
    intro i hbi hi_lt
    unfold binMass
    have hch : ((m.choose (i + 1) : ℕ) : ℝ) * (i + 1 : ℝ) =
        ((m.choose i : ℕ) : ℝ) * (m - i : ℝ) := by
      have h := Nat.choose_succ_right_eq m i
      have hR : ((m.choose (i + 1) * (i + 1) : ℕ) : ℝ) = ((m.choose i * (m - i) : ℕ) : ℝ) := by
        exact_mod_cast h
      push_cast [Nat.cast_sub hi_lt.le] at hR
      exact hR
    have hpow_j : ((b : ℝ) / m) ^ (i + 1) = ((b : ℝ) / m) ^ i * ((b : ℝ) / m) := pow_succ _ _
    have hpow_q : (1 - (b : ℝ) / m) ^ (m - i) =
        (1 - (b : ℝ) / m) ^ (m - (i + 1)) * (1 - (b : ℝ) / m) := by
      rw [show m - i = (m - (i + 1)) + 1 by omega, pow_succ]
    rw [hpow_j, hpow_q]
    have hmain : (m - i : ℝ) * ((b : ℝ) / m) ≤ (i + 1 : ℝ) * (1 - (b : ℝ) / m) := by
      have hnat : ((m - i : ℕ) : ℝ) * (b : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (m - b : ℝ) := by
        have : (m - i) * b ≤ (i + 1) * (m - b) := by
          zify [show b ≤ m by omega, show i ≤ m by omega]
          nlinarith
        exact_mod_cast this
      have h1 : (1 - (b : ℝ) / m) = ((m - b : ℝ)) / m := by field_simp [hm_r.ne']
      rw [h1]
      have hcast1 : ((i + 1 : ℕ) : ℝ) = (i + 1 : ℝ) := by push_cast; rfl
      have hcast2 : ((m - i : ℕ) : ℝ) = (m - i : ℝ) := by rw [Nat.cast_sub (by omega)]
      rw [hcast1, hcast2] at hnat
      rw [mul_div_assoc', mul_div_assoc']
      exact div_le_div_of_nonneg_right hnat hm_r.le
    have hfac : 0 ≤ ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1))) /
        (i + 1 : ℝ) := by positivity
    have hrew : (m.choose (i + 1) : ℝ) = (m.choose i : ℝ) * (m - i : ℝ) / (i + 1 : ℝ) := by
      have hpos : (0 : ℝ) < i + 1 := by positivity
      exact (eq_div_iff hpos.ne').mpr hch
    rw [hrew]
    have hpos : (0 : ℝ) < i + 1 := by positivity
    have hlin := mul_le_mul_of_nonneg_left hmain hfac
    have hL : ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1)) / (i + 1)) *
        ((i + 1) * (1 - (b : ℝ) / m)) =
        (m.choose i : ℝ) * ((b : ℝ) / m) ^ i * ((1 - (b : ℝ) / m) ^ (m - (i + 1)) * (1 - (b : ℝ) / m)) := by
      field_simp [hpos.ne']
    have hR : ((m.choose i : ℝ) * ((b : ℝ) / m) ^ i * (1 - (b : ℝ) / m) ^ (m - (i + 1)) / (i + 1)) *
        ((m - i) * ((b : ℝ) / m)) =
        (m.choose i : ℝ) * (m - i) / (i + 1) * (((b : ℝ) / m) ^ i * ((b : ℝ) / m)) *
          (1 - (b : ℝ) / m) ^ (m - (i + 1)) := by
      field_simp [hpos.ne']
    linarith
  by_cases hjb : j ≤ b
  · have hup : ∀ d : ℕ, j + d ≤ b → binMass m b j ≤ binMass m b (j + d) := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        exact (ih (by omega)).trans (hstep_up (j + d) (by omega))
    simpa [Nat.add_sub_of_le hjb] using hup (b - j) (by omega)
  · have hbj : b ≤ j := by omega
    have hdn : ∀ d : ℕ, b + d ≤ m → binMass m b (b + d) ≤ binMass m b b := by
      intro d hd; induction d with
      | zero => simp
      | succ d ih =>
        exact (hstep_dn (b + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le hbj] using hdn (j - b) (by omega)

/-- **Binomial Mode Lower Bound:** `1 / (m + 1) ≤ C(m, b) * (b/m)^b * (1 - b/m)^(m - b)`. -/
theorem binMass_mode_ge_inv_succ {m b : ℕ} (hm : 0 < m) (hb : b ≤ m) :
    (1 : ℝ) / (m + 1 : ℝ) ≤ binMass m b b := by
  have hsum : (1 : ℝ) ≤ (m + 1 : ℝ) * binMass m b b := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (m + 1), binMass m b j := sum_binMass_eq_one.symm
      _ ≤ ∑ _j ∈ Finset.range (m + 1), binMass m b b :=
          Finset.sum_le_sum fun j hj => binMass_le_mode hm hb (Nat.lt_succ_iff.mp (mem_range.mp hj))
      _ = (m + 1 : ℝ) * binMass m b b := by simp
  have hpos : (0 : ℝ) < m + 1 := by positivity
  exact (div_le_iff₀ hpos).mpr (by linarith)

/-- Relating a family `B_fam` of `b`-subsets avoiding all positive-weight `T`
to `prodProb (fun _ => b/m) (allAvoidSupp A q)`. -/
theorem card_avoid_subsets_le_janson {m b M : ℕ} (hm : 0 < m) (hb : b ≤ m)
    (A : Fin M → Finset (Fin m)) (q : Fin M → ℝ)
    (B_fam : Finset (Finset (Fin m)))
    (hcard : ∀ B ∈ B_fam, B.card = b)
    (havoid : ∀ B ∈ B_fam, ∀ i : Fin M, 0 < q i → ¬ A i ⊆ B) :
    (B_fam.card : ℝ) / (m.choose b : ℝ) ≤
      (m + 1 : ℝ) * prodProb (fun _ : Fin m => (b : ℝ) / (m : ℝ)) (allAvoidSupp A q) := by
  let p_val : ℝ := (b : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : ∀ _ : Fin m, 0 ≤ p_val ∧ p_val ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hm_r.le, (div_le_one hm_r).mpr (by exact_mod_cast hb)⟩
  let S_ω : Finset (Fin m → Bool) :=
    B_fam.image (fun B k => decide (k ∈ B))
  have hinj_ind : Function.Injective (fun B : Finset (Fin m) => fun k => decide (k ∈ B)) := by
    intro B₁ B₂ h; ext k
    have := congrFun h k
    simpa using this
  have hS_card : S_ω.card = B_fam.card := Finset.card_image_of_injective _ hinj_ind
  have hwt_eq : ∀ ω ∈ S_ω, bernWt (fun _ : Fin m => p_val) ω = p_val ^ b * (1 - p_val) ^ (m - b) := by
    intro ω hω
    rcases mem_image.mp hω with ⟨B, hB, rfl⟩
    unfold bernWt
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ B)]
    have h1 : Finset.univ.filter (· ∈ B) = B := by ext k; simp
    have h2 : (Finset.univ.filter (· ∉ B)).card = m - b := by
      have : Finset.univ.filter (· ∉ B) = Bᶜ := by ext k; simp
      rw [this, Finset.card_compl, Fintype.card_fin, hcard B hB]
    rw [h1]
    have hp1 : ∏ k ∈ B, (if decide (k ∈ B) = true then p_val else 1 - p_val) = p_val ^ b := by
      calc ∏ k ∈ B, (if decide (k ∈ B) = true then p_val else 1 - p_val)
          = ∏ _k ∈ B, p_val := Finset.prod_congr rfl fun k hk => by simp [hk]
        _ = p_val ^ b := by rw [Finset.prod_const, hcard B hB]
    have hp2 : ∏ k ∈ Finset.univ.filter (· ∉ B),
        (if decide (k ∈ B) = true then p_val else 1 - p_val) = (1 - p_val) ^ (m - b) := by
      calc ∏ k ∈ Finset.univ.filter (· ∉ B),
              (if decide (k ∈ B) = true then p_val else 1 - p_val)
          = ∏ _k ∈ Finset.univ.filter (· ∉ B), (1 - p_val) :=
              Finset.prod_congr rfl fun k hk => by simp [(mem_filter.mp hk).2]
        _ = (1 - p_val) ^ (m - b) := by rw [Finset.prod_const, h2]
    rw [hp1, hp2]
  have hav_eq : ∀ ω ∈ S_ω, allAvoidSupp A q ω = 1 := by
    intro ω hω
    rcases mem_image.mp hω with ⟨B, hB, rfl⟩
    unfold allAvoidSupp
    rw [if_pos]
    intro i hi hsub
    apply havoid B hB i hi
    intro k hk
    have := hsub k hk
    simpa using this
  have hprob_lb : (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b)) ≤
      prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := by
    unfold prodProb
    calc (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b))
        = ∑ _ω ∈ S_ω, (p_val ^ b * (1 - p_val) ^ (m - b)) := by simp [hS_card]
      _ = ∑ ω ∈ S_ω, bernWt (fun _ : Fin m => p_val) ω * allAvoidSupp A q ω :=
          Finset.sum_congr rfl fun ω hω => by rw [hwt_eq ω hω, hav_eq ω hω, mul_one]
      _ ≤ ∑ ω : Fin m → Bool, bernWt (fun _ : Fin m => p_val) ω * allAvoidSupp A q ω :=
          Finset.sum_le_univ_sum_of_nonneg fun ω => mul_nonneg (bernWt_nonneg hp ω) (by
            unfold allAvoidSupp; split_ifs <;> norm_num)
  have hmode : (1 : ℝ) / (m + 1 : ℝ) ≤ (m.choose b : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b)) := by
    simpa [binMass, p_val, mul_assoc] using binMass_mode_ge_inv_succ hm hb
  have hch_pos : (0 : ℝ) < m.choose b := by exact_mod_cast Nat.choose_pos hb
  have hm1_pos : (0 : ℝ) < m + 1 := by positivity
  have hstep : (B_fam.card : ℝ) / (m.choose b : ℝ) * ((1 : ℝ) / (m + 1 : ℝ)) ≤
      prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := by
    calc (B_fam.card : ℝ) / (m.choose b : ℝ) * ((1 : ℝ) / (m + 1 : ℝ))
        ≤ (B_fam.card : ℝ) / (m.choose b : ℝ) *
            ((m.choose b : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b))) :=
          mul_le_mul_of_nonneg_left hmode (by positivity)
      _ = (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b)) := by field_simp [hch_pos.ne']
      _ ≤ prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := hprob_lb
  have hmul := mul_le_mul_of_nonneg_left hstep hm1_pos.le
  have hsimp : (m + 1 : ℝ) * ((B_fam.card : ℝ) / (m.choose b : ℝ) * (1 / (m + 1 : ℝ))) =
      (B_fam.card : ℝ) / (m.choose b : ℝ) := by field_simp [hm1_pos.ne']
  linarith

/-! ### 2. Rainbow Paths, Gluing to `graphCycle k`, and Exact Codegree Bounds -/

/-- The color set of a path `p : Fin (ℓ + 1) → Fin n`. -/
def pathColors {n m t ℓ : ℕ} (c : BalancedColoring n m t) (p : Fin (ℓ + 1) → Fin n) :
    Finset (Fin m) :=
  Finset.univ.image (fun e : Fin ℓ => c.color (p e.castSucc) (p e.succ))

/-- Predicate that `p` is a simple rainbow `ℓ`-path in `c`. -/
def IsRainbowPath {n m t ℓ : ℕ} (c : BalancedColoring n m t) (p : Fin (ℓ + 1) → Fin n) : Prop :=
  Function.Injective p ∧
  Function.Injective (fun e : Fin ℓ => c.color (p e.castSucc) (p e.succ))

noncomputable instance instDecIsRainbowPath {n m t ℓ : ℕ} (c : BalancedColoring n m t)
    (p : Fin (ℓ + 1) → Fin n) : Decidable (IsRainbowPath c p) :=
  Classical.propDecidable _

lemma card_pathColors_of_rainbow {n m t ℓ : ℕ} {c : BalancedColoring n m t}
    {p : Fin (ℓ + 1) → Fin n} (hp : IsRainbowPath c p) :
    (pathColors c p).card = ℓ := by
  unfold pathColors
  rw [Finset.card_image_of_injective _ hp.2, Finset.card_univ, Fintype.card_fin]

/-- Simple rainbow `ℓ`-paths from `u` to `v`. -/
noncomputable def rainbowPathsUV {n m t : ℕ} (c : BalancedColoring n m t) (ℓ : ℕ)
    (u v : Fin n) : Finset (Fin (ℓ + 1) → Fin n) :=
  Finset.univ.filter (fun p => p 0 = u ∧ p ⟨ℓ, Nat.lt_succ_self ℓ⟩ = v ∧ IsRainbowPath c p)

/-- Gluing a color-disjoint, internally vertex-disjoint rainbow `r`-path and rainbow `ℓ`-path
sharing endpoints `u, v` yields a rainbow `graphCycle (r + ℓ)`. -/
theorem hasRainbow_graphCycle_of_two_paths {n m t r ℓ : ℕ} (c : BalancedColoring n m t)
    (hr : 1 ≤ r) (hℓ : 1 ≤ ℓ) {u v : Fin n}
    {p : Fin (r + 1) → Fin n} {q : Fin (ℓ + 1) → Fin n}
    (hp : p ∈ rainbowPathsUV c r u v) (hq : q ∈ rainbowPathsUV c ℓ u v)
    (hc_disj : Disjoint (pathColors c p) (pathColors c q))
    (hv_disj : ∀ (i : Fin (r + 1)) (j : Fin (ℓ + 1)),
      0 < i.val → i.val < r → 0 < j.val → j.val < ℓ → p i ≠ q j) :
    HasRainbow c (graphCycle (r + ℓ)) := by
  have hp' := (mem_filter.mp hp).2
  have hq' := (mem_filter.mp hq).2
  let k := r + ℓ
  let f : Fin k → Fin n := fun s =>
    if hs : s.val < r then p ⟨s.val, by omega⟩ else q ⟨k - s.val, by omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha : a.val < r <;> by_cases hb : b.val < r
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (by have := congrArg Fin.val (hp'.2.2.1 hab); dsimp at this; exact this)
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases ha0 : a.val = 0
      · have hq0 : q 0 = q ⟨k - b.val, by omega⟩ := by
          have : p ⟨a.val, by omega⟩ = u := by
            have : (⟨a.val, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext ha0
            rw [this, hp'.1]
          rw [hq'.1, ← this, hab]
        have := congrArg Fin.val (hq'.2.2.1 hq0); dsimp at this; omega
      · by_cases hbr : b.val = r
        · have hpr : p ⟨a.val, by omega⟩ = p ⟨r, Nat.lt_succ_self r⟩ := by
            have : q ⟨k - b.val, by omega⟩ = v := by
              have : (⟨k - b.val, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp; omega)
              rw [this, hq'.2.1]
            rw [hp'.2.1, ← this, ← hab]
          have := congrArg Fin.val (hp'.2.2.1 hpr); dsimp at this; omega
        · exact False.elim (hv_disj ⟨a.val, by omega⟩ ⟨k - b.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hab)
    · simp only [ha, hb, ↓reduceDIte] at hab
      by_cases hb0 : b.val = 0
      · have hq0 : q ⟨k - a.val, by omega⟩ = q 0 := by
          have : p ⟨b.val, by omega⟩ = u := by
            have : (⟨b.val, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hb0
            rw [this, hp'.1]
          rw [hab, this, hq'.1]
        have := congrArg Fin.val (hq'.2.2.1 hq0); dsimp at this; omega
      · by_cases har : a.val = r
        · have hpr : p ⟨r, Nat.lt_succ_self r⟩ = p ⟨b.val, by omega⟩ := by
            have : q ⟨k - a.val, by omega⟩ = v := by
              have : (⟨k - a.val, by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by dsimp; omega)
              rw [this, hq'.2.1]
            rw [hp'.2.1, ← this, hab]
          have := congrArg Fin.val (hp'.2.2.1 hpr); dsimp at this; omega
        · exact False.elim (hv_disj ⟨b.val, by omega⟩ ⟨k - a.val, by omega⟩
            (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) hab.symm)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have := congrArg Fin.val (hq'.2.2.1 hab); dsimp at this; exact Fin.ext (by omega)
  -- Helper mapping each cycle edge `{s, s+1 mod k}` to either a `p`-edge or a `q`-edge color.
  have hedge_info : ∀ (a b : Fin k), (graphCycle k).Adj a b →
      (∃ e : Fin r, c.color (f a) (f b) = c.color (p e.castSucc) (p e.succ) ∧
        s(a, b) = s(⟨e.val, by omega⟩, ⟨(e.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∨
      (∃ e : Fin ℓ, c.color (f a) (f b) = c.color (q e.castSucc) (q e.succ) ∧
        s(a, b) = s(⟨k - 1 - e.val, by omega⟩, ⟨(k - e.val) % k, Nat.mod_lt _ (by omega)⟩)) := by
    have hstep : ∀ s : Fin k,
        (∃ e : Fin r, c.color (f s) (f ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          c.color (p e.castSucc) (p e.succ) ∧
          s(s, ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
            s(⟨e.val, by omega⟩, ⟨(e.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) ∨
        (∃ e : Fin ℓ, c.color (f s) (f ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
          c.color (q e.castSucc) (q e.succ) ∧
          s(s, ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
            s(⟨k - 1 - e.val, by omega⟩, ⟨(k - e.val) % k, Nat.mod_lt _ (by omega)⟩)) := by
      intro s
      by_cases hs : s.val < r
      · left
        refine ⟨⟨s.val, hs⟩, ?_, by congr 1⟩
        have h1 : f s = p ⟨s.val, by omega⟩ := by simp [f, hs]
        have h2 : f ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = p ⟨s.val + 1, by omega⟩ := by
          have hlt : s.val + 1 < k := by omega
          have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt hlt
          dsimp only [f]
          by_cases hs1 : s.val + 1 < r
          · simp [hmod, hs1]
          · have heq : s.val + 1 = r := by omega
            simp only [hmod, hs1, ↓reduceDIte]
            have : (⟨k - (s.val + 1), by omega⟩ : Fin (ℓ + 1)) = ⟨ℓ, Nat.lt_succ_self ℓ⟩ :=
              Fin.ext (by dsimp; omega)
            rw [this, hq'.2.1, show (⟨s.val + 1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ from
              Fin.ext (by dsimp; omega), hp'.2.1]
        rw [h1, h2]; rfl
      · right
        let e : Fin ℓ := ⟨k - 1 - s.val, by omega⟩
        refine ⟨e, ?_, ?_⟩
        · have h1 : f s = q e.succ := by
            simp only [f, hs, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp [e]; omega)
          have h2 : f ⟨(s.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = q e.castSucc := by
            by_cases hlast : s.val + 1 = k
            · have hmod : (s.val + 1) % k = 0 := by rw [hlast, Nat.mod_self]
              have h0r : (0 : ℕ) < r := by omega
              simp only [f, hmod, h0r, ↓reduceDIte]
              have h0p : p ⟨0, by omega⟩ = u := hp'.1
              have h0q : q e.castSucc = u := by
                have : e.castSucc = 0 := Fin.ext (by dsimp [e]; omega)
                rw [this, hq'.1]
              rw [h0p, h0q]
            · have hmod : (s.val + 1) % k = s.val + 1 := Nat.mod_eq_of_lt (by omega)
              have hnr : ¬ s.val + 1 < r := by omega
              simp only [f, hmod, hnr, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp [e]; omega)
          rw [h1, h2, c.symm]
        · have he1 : k - 1 - e.val = s.val := by dsimp [e]; omega
          have he2 : k - e.val = s.val + 1 := by dsimp [e]; omega
          congr 1
          · exact Fin.ext he1.symm
          · exact Fin.ext (by dsimp; rw [he2])
    intro a b hab
    rcases hab.2 with h1 | h2
    · have hb : b = ⟨(a.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h1.symm
      rw [hb]; exact hstep a
    · have ha : a = ⟨(b.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := Fin.ext h2.symm
      rw [ha, c.symm, Sym2.eq_swap]; exact hstep b
  refine ⟨⟨f, hf_inj⟩, fun a₁ b₁ a₂ b₂ h₁ h₂ hcol => ?_⟩
  rcases hedge_info a₁ b₁ h₁ with ⟨e₁, hc₁, hs₁⟩ | ⟨e₁, hc₁, hs₁⟩ <;>
  rcases hedge_info a₂ b₂ h₂ with ⟨e₂, hc₂, hs₂⟩ | ⟨e₂, hc₂, hs₂⟩
  · have : e₁ = e₂ := hp'.2.2.2 (hc₁.symm.trans (hcol.trans hc₂))
    rw [hs₁, hs₂, this]
  · exfalso
    have hmem1 : c.color (p e₁.castSucc) (p e₁.succ) ∈ pathColors c p :=
      mem_image.mpr ⟨e₁, mem_univ _, rfl⟩
    have hmem2 : c.color (p e₁.castSucc) (p e₁.succ) ∈ pathColors c q :=
      mem_image.mpr ⟨e₂, mem_univ _, (hc₁.symm.trans (hcol.trans hc₂)).symm⟩
    exact Finset.disjoint_left.mp hc_disj hmem1 hmem2
  · exfalso
    have hmem1 : c.color (q e₁.castSucc) (q e₁.succ) ∈ pathColors c q :=
      mem_image.mpr ⟨e₁, mem_univ _, rfl⟩
    have hmem2 : c.color (q e₁.castSucc) (q e₁.succ) ∈ pathColors c p :=
      mem_image.mpr ⟨e₂, mem_univ _, (hc₁.symm.trans (hcol.trans hc₂)).symm⟩
    exact Finset.disjoint_left.mp hc_disj hmem2 hmem1
  · have : e₁ = e₂ := hq'.2.2.2 (hc₁.symm.trans (hcol.trans hc₂))
    rw [hs₁, hs₂, this]

/-- Number of walks `w : Fin (L + 1) → Fin n` starting at `x₀` whose `i`-th step is either
constrained to color `col` (at most `t` choices) or free (at most `m * t` choices). -/
lemma card_bounded_walks_from {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (L : ℕ) (x₀ : Fin n) (fc : Fin L → Option (Fin m)) :
    (Finset.univ.filter (fun w : Fin (L + 1) → Fin n =>
      w 0 = x₀ ∧
      (∀ i : Fin L, w i.castSucc ≠ w i.succ) ∧
      (∀ i : Fin L, ∀ col : Fin m, fc i = some col →
        c.color (w i.castSucc) (w i.succ) = col))).card ≤
      ∏ i : Fin L, if (fc i).isSome then t else m * t := by
  induction L generalizing x₀ with
  | zero =>
    have hsub : (Finset.univ.filter (fun w : Fin 1 → Fin n =>
        w 0 = x₀ ∧ (∀ i : Fin 0, w i.castSucc ≠ w i.succ) ∧
        (∀ i : Fin 0, ∀ col : Fin m, fc i = some col →
          c.color (w i.castSucc) (w i.succ) = col))) ⊆ {fun _ => x₀} := by
      intro w hw; simp only [mem_singleton]
      funext i; have : i = 0 := Fin.ext (by omega); subst this
      exact (mem_filter.mp hw).2.1
    calc _ ≤ ({fun _ => x₀} : Finset (Fin 1 → Fin n)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton _
      _ = _ := by simp
  | succ L ih =>
    let W := Finset.univ.filter (fun w : Fin (L + 2) → Fin n =>
      w 0 = x₀ ∧ (∀ i : Fin (L + 1), w i.castSucc ≠ w i.succ) ∧
      (∀ i : Fin (L + 1), ∀ col : Fin m, fc i = some col →
        c.color (w i.castSucc) (w i.succ) = col))
    let step1 : Finset (Fin n) := match fc 0 with
      | some col => c.colorNeighbors x₀ col
      | none => Finset.univ.erase x₀
    have hstep1_card : step1.card = if (fc 0).isSome then t else m * t := by
      cases h : fc 0 with
      | some col => simp [step1, h, c.card_colorNeighbors]
      | none =>
        simp only [step1, h, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Finset.card_erase_of_mem (mem_univ x₀), Finset.card_univ, Fintype.card_fin]
        omega
    let tailW (x₁ : Fin n) := Finset.univ.filter (fun w' : Fin (L + 1) → Fin n =>
      w' 0 = x₁ ∧ (∀ i : Fin L, w' i.castSucc ≠ w' i.succ) ∧
      (∀ i : Fin L, ∀ col : Fin m, fc i.succ = some col →
        c.color (w' i.castSucc) (w' i.succ) = col))
    let consV (x₁ : Fin n) (w' : Fin (L + 1) → Fin n) : Fin (L + 2) → Fin n :=
      fun i => if hi : i.val = 0 then x₀ else w' ⟨i.val - 1, by have := i.isLt; omega⟩
    have hsub : W ⊆ step1.biUnion (fun x₁ => (tailW x₁).image (consV x₁)) := by
      intro w hw
      have hw' := (mem_filter.mp hw).2
      have h1_mem : w 1 ∈ step1 := by
        cases h : fc 0 with
        | some col =>
          simp only [step1, h]
          refine c.mem_colorNeighbors.mpr ⟨?_, ?_⟩
          · have h0 : w 1 ≠ w 0 := (hw'.2.1 0).symm
            exact fun heq => h0 (heq.trans hw'.1.symm)
          · rw [← hw'.1]; exact hw'.2.2 0 col h
        | none =>
          simp only [step1, h, mem_erase, mem_univ, and_true]
          have h0 : w 1 ≠ w 0 := (hw'.2.1 0).symm
          exact fun heq => h0 (heq.trans hw'.1.symm)
      refine mem_biUnion.mpr ⟨w 1, h1_mem, mem_image.mpr ⟨w ∘ Fin.succ, ?_, ?_⟩⟩
      · refine mem_filter.mpr ⟨mem_univ _, rfl, fun i => hw'.2.1 i.succ, fun i col hcol => hw'.2.2 i.succ col hcol⟩
      · funext i
        dsimp only [consV, Function.comp_apply]
        split_ifs with hi
        · have : i = 0 := Fin.ext hi; rw [this, hw'.1]
        · congr 1; exact Fin.ext (by dsimp; omega)
    calc W.card
        ≤ (step1.biUnion (fun x₁ => (tailW x₁).image (consV x₁))).card := Finset.card_le_card hsub
      _ ≤ ∑ x₁ ∈ step1, ((tailW x₁).image (consV x₁)).card := Finset.card_biUnion_le
      _ ≤ ∑ x₁ ∈ step1, (tailW x₁).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _x₁ ∈ step1, ∏ i : Fin L, if (fc i.succ).isSome then t else m * t :=
          Finset.sum_le_sum fun x₁ _ => ih x₁ (fc ∘ Fin.succ)
      _ = step1.card * ∏ i : Fin L, if (fc i.succ).isSome then t else m * t := by
          rw [Finset.sum_const, smul_eq_mul]
      _ = ∏ i : Fin (L + 1), if (fc i).isSome then t else m * t := by
          rw [hstep1_card, Fin.prod_univ_succ]

/-- For fixed `u, v : Fin n` and fixed color sequence `π : Fin ℓ → Fin m` (`ℓ ≥ 1`),
at most `t^(ℓ - 1)` rainbow `ℓ`-paths from `u` to `v` realize `π`. -/
lemma card_pathsUV_with_colorSeq_le {n m t ℓ : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hℓ : 1 ≤ ℓ) (u v : Fin n) (π : Fin ℓ → Fin m) :
    ((rainbowPathsUV c ℓ u v).filter (fun p =>
      ∀ e : Fin ℓ, c.color (p e.castSucc) (p e.succ) = π e)).card ≤ t ^ (ℓ - 1) := by
  let L := ℓ - 1
  let fc : Fin L → Option (Fin m) := fun i => some (π ⟨i.val, by omega⟩)
  let W := Finset.univ.filter (fun w : Fin (L + 1) → Fin n =>
    w 0 = u ∧ (∀ i : Fin L, w i.castSucc ≠ w i.succ) ∧
    (∀ i : Fin L, ∀ col : Fin m, fc i = some col →
      c.color (w i.castSucc) (w i.succ) = col))
  have hinj : ((rainbowPathsUV c ℓ u v).filter (fun p =>
      ∀ e : Fin ℓ, c.color (p e.castSucc) (p e.succ) = π e)).card ≤ W.card := by
    refine Finset.card_le_card_of_injOn (fun p i => p ⟨i.val, by omega⟩) ?_ ?_
    · intro p hp
      have hp1 := (mem_filter.mp hp).1
      have hp2 := (mem_filter.mp hp).2
      have hp' := (mem_filter.mp hp1).2
      refine mem_filter.mpr ⟨mem_univ _, hp'.1, fun i => ?_, fun i col hcol => ?_⟩
      · exact fun h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h)
      · have hπ : π ⟨i.val, by omega⟩ = col := Option.some.inj (by simpa [fc] using hcol)
        have hstep := hp2 ⟨i.val, by omega⟩
        rw [hπ] at hstep
        exact hstep
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := (mem_filter.mp (mem_filter.mp hp₁).1).2.2.1
      have h2 := (mem_filter.mp (mem_filter.mp hp₂).1).2.2.1
      funext i
      by_cases hi : i.val ≤ L
      · exact congrFun heq ⟨i.val, by omega⟩
      · have hi_eq : i = ⟨ℓ, Nat.lt_succ_self ℓ⟩ := Fin.ext (by
          have hi_lt := i.isLt; dsimp [L] at hi; simp only; omega)
        rw [hi_eq, h1, h2]
  have hub := card_bounded_walks_from c hn L u fc
  have hprod : (∏ i : Fin L, if (fc i).isSome then t else m * t) = t ^ L := by
    simp [fc]
  exact hinj.trans (hub.trans_eq hprod)

/-- Exact bound on paths with fixed color set `T` (`|T| = ℓ`): `≤ ℓ! * t^(ℓ - 1)`. -/
theorem card_pathsUV_with_colorSet_le {n m t ℓ : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hℓ : 1 ≤ ℓ) (u v : Fin n) (T : Finset (Fin m)) (hT : T.card = ℓ) :
    ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = T)).card ≤
      ℓ.factorial * t ^ (ℓ - 1) := by
  let seqs : Finset (Fin ℓ → Fin m) :=
    Finset.univ.filter (fun π => Function.Injective π ∧ Finset.univ.image π = T)
  have hseqs_card : seqs.card = ℓ.factorial := by
    let eT : Fin ℓ ≃ T := (Fintype.equivFinOfCardEq (by simp [hT])).symm
    have hbij : seqs.card = Fintype.card (Equiv.Perm (Fin ℓ)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun π hπ => Equiv.ofBijective (fun i => eT.symm ⟨π i, by
        have hmem := (mem_filter.mp hπ).2.2
        rw [← hmem]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩) (by
          have hmem := (mem_filter.mp hπ).2.2
          have hinj : Function.Injective (fun i : Fin ℓ => eT.symm ⟨π i, by
            rw [← hmem]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩) := fun i j h => by
            have := eT.symm.injective h
            exact (mem_filter.mp hπ).2.1 (congrArg Subtype.val this)
          exact Finite.injective_iff_bijective.mp hinj)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro π₁ h₁ π₂ h₂ heq
        funext i
        have := congrArg (fun σ : Equiv.Perm (Fin ℓ) => (eT (σ i)).1) heq
        simpa using this
      · intro σ _
        refine ⟨fun i => (eT (σ i)).1, ?_, ?_⟩
        · refine mem_filter.mpr ⟨mem_univ _, fun i j h => σ.injective (eT.injective (Subtype.ext h)), ?_⟩
          ext x
          simp only [mem_image, mem_univ, true_and]
          constructor
          · rintro ⟨i, rfl⟩; exact (eT (σ i)).2
          · intro hx; exact ⟨σ.symm (eT.symm ⟨x, hx⟩), by simp⟩
        · ext i; simp
    rw [hbij, Fintype.card_perm, Fintype.card_fin]
  have hsub : (rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = T) ⊆
      seqs.biUnion (fun π => (rainbowPathsUV c ℓ u v).filter (fun p =>
        ∀ e : Fin ℓ, c.color (p e.castSucc) (p e.succ) = π e)) := by
    intro p hp
    have hp1 := (mem_filter.mp hp).1
    have hp2 := (mem_filter.mp hp).2
    have hrain := (mem_filter.mp hp1).2.2.2
    refine mem_biUnion.mpr ⟨fun e => c.color (p e.castSucc) (p e.succ),
      mem_filter.mpr ⟨mem_univ _, hrain.2, hp2⟩,
      mem_filter.mpr ⟨hp1, fun _ => rfl⟩⟩
  calc _ ≤ (seqs.biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ π ∈ seqs, ((rainbowPathsUV c ℓ u v).filter _).card := Finset.card_biUnion_le
    _ ≤ ∑ _π ∈ seqs, t ^ (ℓ - 1) :=
        Finset.sum_le_sum fun π _ => card_pathsUV_with_colorSeq_le c hn hℓ u v π
    _ = ℓ.factorial * t ^ (ℓ - 1) := by simp [hseqs_card]

/-- **Delete-One-Unfixed-Edge Codegree Bound (`codegree_ell_path_le`):**
For ANY `u, v : Fin n`, `1 ≤ S.card ≤ ℓ - 1`, the total number of simple rainbow
`ℓ`-paths from `u` to `v` whose color set contains `S` is AT MOST
  `(ℓ! / (ℓ - |S|)!) * m^(ℓ - 1 - |S|) * t^(ℓ - 1)`. -/
theorem codegree_ell_path_le {n m t ℓ : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (u v : Fin n) (S : Finset (Fin m)) (hS_pos : 1 ≤ S.card) (hS_lt : S.card < ℓ) :
    ((rainbowPathsUV c ℓ u v).filter (fun p => S ⊆ pathColors c p)).card ≤
      (ℓ.factorial / (ℓ - S.card).factorial) * m ^ (ℓ - 1 - S.card) * t ^ (ℓ - 1) := by
  let j := S.card
  let validMaps : Finset (S → Fin ℓ) :=
    Finset.univ.filter (fun σ : S → Fin ℓ => Function.Injective σ)
  have hmaps_card : validMaps.card = ℓ.factorial / (ℓ - j).factorial := by
    have hmaps_card_aux : validMaps.card = Fintype.card (S ↪ Fin ℓ) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun σ hσ => ⟨σ, (mem_filter.mp hσ).2⟩) (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => funext fun x => congrFun (congrArg DFunLike.coe h) x)
        (fun e _ => ⟨e, mem_filter.mpr ⟨mem_univ _, e.injective⟩, rfl⟩)
    rw [hmaps_card_aux, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
    exact (Nat.descFactorial_eq_div (by omega : j ≤ ℓ))
  -- For a fixed injective `σ : S → Fin ℓ`, delete one unfixed slot `e* ∉ range σ` and bound!
  have hfixed_map : ∀ σ ∈ validMaps,
      ((rainbowPathsUV c ℓ u v).filter (fun p =>
        ∀ col : S, c.color (p (σ col).castSucc) (p (σ col).succ) = col.1)).card ≤
        m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) := by
    intro σ hσ
    have hσ_inj : Function.Injective σ := (mem_filter.mp hσ).2
    let fixed : Finset (Fin ℓ) := Finset.univ.image σ
    have hfixed_card : fixed.card = j := by
      rw [Finset.card_image_of_injective _ hσ_inj, Finset.card_univ, Fintype.card_coe]
    have hex_free : (Finset.univ \ fixed).Nonempty := by
      refine Finset.card_pos.mp ?_
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hfixed_card]
      omega
    let e_star : Fin ℓ := hex_free.choose
    have he_not : e_star ∉ fixed := (Finset.mem_sdiff.mp hex_free.choose_spec).2
    let fc_all : Fin ℓ → Option (Fin m) := fun i =>
      if hi : ∃ col : S, σ col = i then some hi.choose.1 else none
    have hfc_some : ∀ i : Fin ℓ, (fc_all i).isSome = decide (i ∈ fixed) := by
      intro i
      by_cases hi : ∃ col : S, σ col = i
      · have hm : i ∈ fixed := by
          rcases hi with ⟨col, hσa⟩
          exact mem_image.mpr ⟨col, mem_univ _, hσa⟩
        have hs : (fc_all i).isSome = true := by dsimp only [fc_all]; rw [dif_pos hi]; rfl
        rw [hs, decide_eq_true hm]
      · have hm : i ∉ fixed := by
          intro h; rcases mem_image.mp h with ⟨col, _, rfl⟩; exact hi ⟨col, rfl⟩
        have hs : (fc_all i).isSome = false := by dsimp only [fc_all]; rw [dif_neg hi]; rfl
        rw [hs, decide_eq_false hm]
    -- Prefix walk `[0 .. e_star]` of length `L1 = e_star.val` from `u`.
    let L1 := e_star.val
    let fc1 : Fin L1 → Option (Fin m) := fun i => fc_all ⟨i.val, by omega⟩
    let W1 := Finset.univ.filter (fun w : Fin (L1 + 1) → Fin n =>
      w 0 = u ∧ (∀ i : Fin L1, w i.castSucc ≠ w i.succ) ∧
      (∀ i : Fin L1, ∀ col : Fin m, fc1 i = some col →
        c.color (w i.castSucc) (w i.succ) = col))
    -- Reversed suffix walk `[ℓ .. e_star + 1]` of length `L2 = ℓ - 1 - e_star.val` from `v`.
    let L2 := ℓ - 1 - e_star.val
    let fc2 : Fin L2 → Option (Fin m) := fun i => fc_all ⟨ℓ - 1 - i.val, by omega⟩
    let W2 := Finset.univ.filter (fun w : Fin (L2 + 1) → Fin n =>
      w 0 = v ∧ (∀ i : Fin L2, w i.castSucc ≠ w i.succ) ∧
      (∀ i : Fin L2, ∀ col : Fin m, fc2 i = some col →
        c.color (w i.castSucc) (w i.succ) = col))
    have hinj_pair : ((rainbowPathsUV c ℓ u v).filter (fun p =>
        ∀ col : S, c.color (p (σ col).castSucc) (p (σ col).succ) = col.1)).card ≤
        (W1 ×ˢ W2).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => (fun i : Fin (L1 + 1) => p ⟨i.val, by omega⟩,
                   fun i : Fin (L2 + 1) => p ⟨ℓ - i.val, by omega⟩)) ?_ ?_
      · intro p hp
        have hp1 := (mem_filter.mp hp).1
        have hp2 := (mem_filter.mp hp).2
        have hp' := (mem_filter.mp hp1).2
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp'.1, ?_, ?_⟩,
          mem_filter.mpr ⟨mem_univ _, hp'.2.1, ?_, ?_⟩⟩
        · intro i; exact fun h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h)
        · intro i col hcol
          dsimp only [fc1, fc_all] at hcol
          split_ifs at hcol with hi
          · have hce : hi.choose.1 = col := Option.some.inj hcol
            have hidx := hi.choose_spec
            have hstep := hp2 hi.choose
            rw [hidx] at hstep
            rw [← hce]
            exact hstep
        · intro i; exact fun h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h)
        · intro i col hcol
          dsimp only [fc2, fc_all] at hcol
          split_ifs at hcol with hi
          · have hce : hi.choose.1 = col := Option.some.inj hcol
            have hidx := hi.choose_spec
            have hstep := hp2 hi.choose
            rw [hidx] at hstep
            dsimp only
            rw [c.symm]
            have ha : (⟨ℓ - i.succ.val, by omega⟩ : Fin (ℓ + 1)) = (⟨ℓ - 1 - i.val, by omega⟩ : Fin ℓ).castSucc :=
              Fin.ext (by dsimp; omega)
            have hb : (⟨ℓ - i.castSucc.val, by omega⟩ : Fin (ℓ + 1)) = (⟨ℓ - 1 - i.val, by omega⟩ : Fin ℓ).succ :=
              Fin.ext (by dsimp; omega)
            rw [ha, hb, ← hce]
            exact hstep
      · intro p₁ _ p₂ _ heq
        have hL := congrArg Prod.fst heq
        have hR := congrArg Prod.snd heq
        funext i
        by_cases hi : i.val ≤ L1
        · exact congrFun hL ⟨i.val, by omega⟩
        · have := congrFun hR ⟨ℓ - i.val, by omega⟩
          simpa [show ℓ - (ℓ - i.val) = i.val by omega] using this
    have hb1 := card_bounded_walks_from c hn L1 u fc1
    have hb2 := card_bounded_walks_from c hn L2 v fc2
    -- Combine the two products into `∏ i ∈ univ.erase e_star, if i ∈ fixed then t else m * t`!
    have hprod_eq : (∏ i : Fin L1, if (fc1 i).isSome then t else m * t) *
        (∏ i : Fin L2, if (fc2 i).isSome then t else m * t) =
        m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) := by
      let f_wt : Fin ℓ → ℕ := fun i => if i ∈ fixed then t else m * t
      have hp1 : ∏ i : Fin L1, (if (fc1 i).isSome then t else m * t) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => i.val < e_star.val), f_wt i := by
        refine Finset.prod_bij (fun i _ => (⟨i.val, by omega⟩ : Fin ℓ))
          (fun i _ => mem_filter.mpr ⟨mem_univ _, i.isLt⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
          (fun k hk => ⟨⟨k.val, (mem_filter.mp hk).2⟩, mem_univ _, rfl⟩)
          (fun i _ => by simp [fc1, f_wt, hfc_some])
      have hp2 : ∏ i : Fin L2, (if (fc2 i).isSome then t else m * t) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ => e_star.val < i.val), f_wt i := by
        refine Finset.prod_bij (fun i _ => (⟨ℓ - 1 - i.val, by omega⟩ : Fin ℓ))
          (fun i _ => mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun k hk => ⟨⟨ℓ - 1 - k.val, by have := (mem_filter.mp hk).2; omega⟩, mem_univ _,
            Fin.ext (by dsimp; omega)⟩)
          (fun i _ => by simp [fc2, f_wt, hfc_some])
      rw [show (∏ i : Fin L1, _) = _ from hp1, show (∏ i : Fin L2, _) = _ from hp2]
      have hdj : Disjoint (Finset.univ.filter (fun i : Fin ℓ => i.val < e_star.val))
          (Finset.univ.filter (fun i : Fin ℓ => e_star.val < i.val)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hun : Finset.univ.filter (fun i : Fin ℓ => i.val < e_star.val) ∪
          Finset.univ.filter (fun i : Fin ℓ => e_star.val < i.val) = Finset.univ.erase e_star := by
        ext k; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        constructor
        · rintro (h | h) <;> exact Fin.ne_of_val_ne (by omega)
        · intro hne
          have : k.val ≠ e_star.val := fun h => hne (Fin.ext h)
          omega
      rw [← Finset.prod_union hdj, hun]
      rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ.erase e_star) (· ∈ fixed)]
      have hsub_f : (Finset.univ.erase e_star).filter (· ∈ fixed) = fixed := by
        ext k; simp only [mem_filter, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.2, fun hk => ⟨fun he => he_not (he ▸ hk), hk⟩⟩
      have hcard_nf : ((Finset.univ.erase e_star).filter (· ∉ fixed)).card = ℓ - 1 - j := by
        have hpart : ((Finset.univ.erase e_star).filter (· ∈ fixed)).card +
            ((Finset.univ.erase e_star).filter (· ∉ fixed)).card =
            (Finset.univ.erase e_star).card :=
          Finset.card_filter_add_card_filter_not _
        rw [hsub_f, hfixed_card, Finset.card_erase_of_mem (mem_univ e_star),
            Finset.card_univ, Fintype.card_fin] at hpart
        omega
      rw [hsub_f]
      have hpt1 : ∏ i ∈ fixed, f_wt i = t ^ j := by
        calc ∏ i ∈ fixed, f_wt i = ∏ _i ∈ fixed, t := Finset.prod_congr rfl fun i hi => by simp [f_wt, hi]
          _ = t ^ j := by rw [Finset.prod_const, hfixed_card]
      have hpt2 : ∏ i ∈ (Finset.univ.erase e_star).filter (· ∉ fixed), f_wt i =
          (m * t) ^ (ℓ - 1 - j) := by
        calc ∏ i ∈ (Finset.univ.erase e_star).filter (· ∉ fixed), f_wt i
            = ∏ _i ∈ (Finset.univ.erase e_star).filter (· ∉ fixed), (m * t) :=
                Finset.prod_congr rfl fun i hi => by simp [f_wt, (mem_filter.mp hi).2]
          _ = (m * t) ^ (ℓ - 1 - j) := by rw [Finset.prod_const, hcard_nf]
      rw [hpt1, hpt2, mul_pow]
      have hpow_t : t ^ j * t ^ (ℓ - 1 - j) = t ^ (ℓ - 1) := by
        rw [← pow_add, show j + (ℓ - 1 - j) = ℓ - 1 by omega]
      calc t ^ j * (m ^ (ℓ - 1 - j) * t ^ (ℓ - 1 - j))
          = m ^ (ℓ - 1 - j) * (t ^ j * t ^ (ℓ - 1 - j)) := by ring
        _ = m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) := by rw [hpow_t]
    calc _ ≤ (W1 ×ˢ W2).card := hinj_pair
      _ = W1.card * W2.card := Finset.card_product _ _
      _ ≤ (∏ i : Fin L1, if (fc1 i).isSome then t else m * t) *
          (∏ i : Fin L2, if (fc2 i).isSome then t else m * t) := Nat.mul_le_mul hb1 hb2
      _ = m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) := hprod_eq
  -- Union bound over all injective `σ : S → Fin ℓ`.
  have hcov : (rainbowPathsUV c ℓ u v).filter (fun p => S ⊆ pathColors c p) ⊆
      validMaps.biUnion (fun σ => (rainbowPathsUV c ℓ u v).filter (fun p =>
        ∀ col : S, c.color (p (σ col).castSucc) (p (σ col).succ) = col.1)) := by
    intro p hp
    have hp1 := (mem_filter.mp hp).1
    have hp2 := (mem_filter.mp hp).2
    have hrain := (mem_filter.mp hp1).2.2.2
    have hex : ∀ col : S, ∃ e : Fin ℓ, c.color (p e.castSucc) (p e.succ) = col.1 := fun col => by
      have hm := hp2 col.2
      rcases mem_image.mp hm with ⟨e, _, he⟩
      exact ⟨e, he⟩
    choose σ hσ using hex
    have hσ_inj : Function.Injective σ := fun a b hab => Subtype.ext (by
      have := hσ a; rw [hab] at this; exact this.symm.trans (hσ b))
    exact mem_biUnion.mpr ⟨σ, mem_filter.mpr ⟨mem_univ _, hσ_inj⟩,
      mem_filter.mpr ⟨hp1, hσ⟩⟩
  calc _ ≤ (validMaps.biUnion _).card := Finset.card_le_card hcov
    _ ≤ ∑ σ ∈ validMaps, ((rainbowPathsUV c ℓ u v).filter _).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ validMaps, m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) :=
        Finset.sum_le_sum hfixed_map
    _ = (ℓ.factorial / (ℓ - j).factorial) * m ^ (ℓ - 1 - j) * t ^ (ℓ - 1) := by
        rw [Finset.sum_const, smul_eq_mul, hmaps_card, mul_assoc]

/-- Number of simple rainbow `r`-paths from `u` to `v` with fixed color set `C` (`|C| = r`)
passing through a fixed vertex `w`: at most `(r - 1) * r! * t^(r - 2)`. -/
theorem card_pathsUV_through_vertex_le {n m t r : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 2 ≤ r) (u v w : Fin n) (C : Finset (Fin m)) (hC : C.card = r) :
    ((rainbowPathsUV c r u v).filter (fun p =>
      pathColors c p = C ∧ ∃ s : Fin (r + 1), 0 < s.val ∧ s.val < r ∧ p s = w)).card ≤
      (r - 1) * r.factorial * t ^ (r - 2) := by
  let seqs : Finset (Fin r → Fin m) :=
    Finset.univ.filter (fun π => Function.Injective π ∧ Finset.univ.image π = C)
  have hseqs_card : seqs.card = r.factorial := by
    let eC : Fin r ≃ C := (Fintype.equivFinOfCardEq (by simp [hC])).symm
    have hbij : seqs.card = Fintype.card (Equiv.Perm (Fin r)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun π hπ => Equiv.ofBijective (fun i => eC.symm ⟨π i, by
        have hmem := (mem_filter.mp hπ).2.2
        rw [← hmem]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩) (by
          exact Finite.injective_iff_bijective.mp fun i j h =>
            (mem_filter.mp hπ).2.1 (congrArg Subtype.val (eC.symm.injective h)))) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro _ _ _ _ heq
        funext i; simpa using congrArg (fun σ : Equiv.Perm (Fin r) => (eC (σ i)).1) heq
      · intro σ _
        refine ⟨fun i => (eC (σ i)).1,
          mem_filter.mpr ⟨mem_univ _, fun i j h => σ.injective (eC.injective (Subtype.ext h)), by
            ext x; simp only [mem_image, mem_univ, true_and]
            exact ⟨by rintro ⟨i, rfl⟩; exact (eC (σ i)).2,
                   fun hx => ⟨σ.symm (eC.symm ⟨x, hx⟩), by simp⟩⟩⟩,
          by ext i; simp [Equiv.ofBijective]⟩
    rw [hbij, Fintype.card_perm, Fintype.card_fin]
  let slots : Finset (Fin (r + 1)) := Finset.univ.filter (fun s => 0 < s.val ∧ s.val < r)
  have hslots_card : slots.card = r - 1 := by
    have : slots.card = (Finset.Ioo 0 r).card := by
      refine Finset.card_bij (fun s _ => s.val)
        (fun s hs => mem_Ioo.mpr (mem_filter.mp hs).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun x hx => ⟨⟨x, by have := (mem_Ioo.mp hx).2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, mem_Ioo.mp hx⟩, rfl⟩)
    rw [this, Nat.card_Ioo]; omega
  have hsingle : ∀ π ∈ seqs, ∀ s ∈ slots,
      ((rainbowPathsUV c r u v).filter (fun p =>
        p s = w ∧ ∀ e : Fin r, c.color (p e.castSucc) (p e.succ) = π e)).card ≤ t ^ (r - 2) := by
    intro π _ s hs
    have hs_pos : 0 < s.val := (mem_filter.mp hs).2.1
    have hs_lt : s.val < r := (mem_filter.mp hs).2.2
    let L1 := s.val - 1
    let L2 := r - s.val - 1
    let fc1 : Fin L1 → Option (Fin m) := fun i => some (π ⟨i.val, by omega⟩)
    let fc2 : Fin L2 → Option (Fin m) := fun i => some (π ⟨s.val + i.val, by omega⟩)
    let W1 := Finset.univ.filter (fun w1 : Fin (L1 + 1) → Fin n =>
      w1 0 = u ∧ (∀ i : Fin L1, w1 i.castSucc ≠ w1 i.succ) ∧
      (∀ i : Fin L1, ∀ col : Fin m, fc1 i = some col →
        c.color (w1 i.castSucc) (w1 i.succ) = col))
    let W2 := Finset.univ.filter (fun w2 : Fin (L2 + 1) → Fin n =>
      w2 0 = w ∧ (∀ i : Fin L2, w2 i.castSucc ≠ w2 i.succ) ∧
      (∀ i : Fin L2, ∀ col : Fin m, fc2 i = some col →
        c.color (w2 i.castSucc) (w2 i.succ) = col))
    have hinj : ((rainbowPathsUV c r u v).filter (fun p =>
        p s = w ∧ ∀ e : Fin r, c.color (p e.castSucc) (p e.succ) = π e)).card ≤ (W1 ×ˢ W2).card := by
      refine Finset.card_le_card_of_injOn
        (fun p => (fun i : Fin (L1 + 1) => p ⟨i.val, by omega⟩,
                   fun i : Fin (L2 + 1) => p ⟨s.val + i.val, by omega⟩)) ?_ ?_
      · intro p hp
        have hp1 := (mem_filter.mp hp).1
        have hp2 := (mem_filter.mp hp).2
        have hp' := (mem_filter.mp hp1).2
        refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp'.1,
          fun i h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h),
          fun i col hcol => by
            have hce : π ⟨i.val, by omega⟩ = col := Option.some.inj (by simpa [fc1] using hcol)
            have hstep := hp2.2 ⟨i.val, by omega⟩
            rw [hce] at hstep; exact hstep⟩,
          mem_filter.mpr ⟨mem_univ _, by simpa using hp2.1,
          fun i h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h),
          fun i col hcol => by
            have hce : π ⟨s.val + i.val, by omega⟩ = col := Option.some.inj (by simpa [fc2] using hcol)
            have hstep := hp2.2 ⟨s.val + i.val, by omega⟩
            rw [hce] at hstep
            have ha : (⟨s.val + i.val, by omega⟩ : Fin r).castSucc = ⟨s.val + i.val, by omega⟩ := rfl
            have hb : (⟨s.val + i.val, by omega⟩ : Fin r).succ = ⟨s.val + (i.val + 1), by omega⟩ :=
              Fin.ext (by dsimp; omega)
            rw [ha, hb] at hstep; exact hstep⟩⟩
      · intro p₁ hp₁ p₂ hp₂ heq
        have hL := congrArg Prod.fst heq
        have hR := congrArg Prod.snd heq
        have h1v := (mem_filter.mp (mem_filter.mp hp₁).1).2.2.1
        have h2v := (mem_filter.mp (mem_filter.mp hp₂).1).2.2.1
        funext i
        by_cases hi1 : i.val < s.val
        · exact congrFun hL ⟨i.val, by omega⟩
        · by_cases hi2 : i.val < r
          · have := congrFun hR ⟨i.val - s.val, by omega⟩
            simpa [show s.val + (i.val - s.val) = i.val by omega] using this
          · have : i = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := i.isLt; simp only; omega)
            rw [this, h1v, h2v]
    have hb1 := card_bounded_walks_from c hn L1 u fc1
    have hb2 := card_bounded_walks_from c hn L2 w fc2
    calc _ ≤ (W1 ×ˢ W2).card := hinj
      _ = W1.card * W2.card := Finset.card_product _ _
      _ ≤ t ^ L1 * t ^ L2 := Nat.mul_le_mul (hb1.trans_eq (by simp [fc1]))
          (hb2.trans_eq (by simp [fc2]))
      _ = t ^ (r - 2) := by rw [← pow_add, show L1 + L2 = r - 2 by omega]
  have hcov : (rainbowPathsUV c r u v).filter (fun p =>
      pathColors c p = C ∧ ∃ s : Fin (r + 1), 0 < s.val ∧ s.val < r ∧ p s = w) ⊆
      (seqs ×ˢ slots).biUnion (fun ps => (rainbowPathsUV c r u v).filter (fun p =>
        p ps.2 = w ∧ ∀ e : Fin r, c.color (p e.castSucc) (p e.succ) = ps.1 e)) := by
    intro p hp
    have hp1 := (mem_filter.mp hp).1
    have hp2 := (mem_filter.mp hp).2
    have hrain := (mem_filter.mp hp1).2.2.2
    rcases hp2.2 with ⟨s, hs1, hs2, hsw⟩
    exact mem_biUnion.mpr ⟨(fun e => c.color (p e.castSucc) (p e.succ), s),
      mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hrain.2, hp2.1⟩,
        mem_filter.mpr ⟨mem_univ _, hs1, hs2⟩⟩,
      mem_filter.mpr ⟨hp1, hsw, fun _ => rfl⟩⟩
  calc _ ≤ ((seqs ×ˢ slots).biUnion _).card := Finset.card_le_card hcov
    _ ≤ ∑ ps ∈ seqs ×ˢ slots, _ := Finset.card_biUnion_le
    _ ≤ ∑ _ps ∈ seqs ×ˢ slots, t ^ (r - 2) :=
        Finset.sum_le_sum fun ps hps => hsingle ps.1 (mem_product.mp hps).1 ps.2 (mem_product.mp hps).2
    _ = (r - 1) * r.factorial * t ^ (r - 2) := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_product, hseqs_card, hslots_card]; ring

/-! ### 3. Total Rainbow `L`-Path Lower Bound & Heavy-Pair Pigeonhole -/

/-- Bernoulli-style product lower bound:
`∏ i ∈ range L, (a i - d i) ≥ (∏ i ∈ range L, a i) - ∑ i ∈ range L, d i * ∏ j ∈ (range L).erase i, a j`. -/
lemma prod_sub_ge_nat (L : ℕ) (a d : ℕ → ℕ) (hd : ∀ i < L, d i ≤ a i) :
    (∏ i ∈ Finset.range L, a i) ≤
      (∏ i ∈ Finset.range L, (a i - d i)) +
      ∑ i ∈ Finset.range L, d i * ∏ j ∈ (Finset.range L).erase i, a j := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hprev := ih (fun i hi => hd i (by omega))
    have hL : d L ≤ a L := hd L (by omega)
    have hsub_mul : (a L - d L) * (∏ i ∈ Finset.range L, a i) ≤
        (a L - d L) * ((∏ i ∈ Finset.range L, (a i - d i)) +
          ∑ i ∈ Finset.range L, d i * ∏ j ∈ (Finset.range L).erase i, a j) :=
      Nat.mul_le_mul_left _ hprev
    have h1 : (∏ i ∈ Finset.range (L + 1), a i) = a L * ∏ i ∈ Finset.range L, a i := by
      rw [Finset.prod_range_succ, mul_comm]
    have h2 : (∏ i ∈ Finset.range (L + 1), (a i - d i)) =
        (a L - d L) * ∏ i ∈ Finset.range L, (a i - d i) := by
      rw [Finset.prod_range_succ, mul_comm]
    have hsum : ∑ i ∈ Finset.range (L + 1), d i * ∏ j ∈ (Finset.range (L + 1)).erase i, a j =
        d L * (∏ j ∈ Finset.range L, a j) +
        ∑ i ∈ Finset.range L, a L * (d i * ∏ j ∈ (Finset.range L).erase i, a j) := by
      rw [Finset.sum_range_succ, add_comm]
      congr 1
      · have : (Finset.range (L + 1)).erase L = Finset.range L := by
          ext x; simp only [mem_erase, mem_range]; omega
        rw [this]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt : i < L := mem_range.mp hi
        have he : (Finset.range (L + 1)).erase i = insert L ((Finset.range L).erase i) := by
          ext x; simp only [mem_erase, mem_range, mem_insert]; omega
        rw [he, Finset.prod_insert (by simp)]; ring
    rw [h1, h2, hsum]
    have hle_sum : ∑ i ∈ Finset.range L, (a L - d L) * (d i * ∏ j ∈ (Finset.range L).erase i, a j) ≤
        ∑ i ∈ Finset.range L, a L * (d i * ∏ j ∈ (Finset.range L).erase i, a j) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    have hsplit : a L * ∏ i ∈ Finset.range L, a i =
        (a L - d L) * (∏ i ∈ Finset.range L, a i) + d L * (∏ i ∈ Finset.range L, a i) := by
      rw [← add_mul, Nat.sub_add_cancel hL]
    rw [hsplit]
    have hdists : (a L - d L) * ((∏ i ∈ Finset.range L, (a i - d i)) +
          ∑ i ∈ Finset.range L, d i * ∏ j ∈ (Finset.range L).erase i, a j) =
        (a L - d L) * (∏ i ∈ Finset.range L, (a i - d i)) +
        ∑ i ∈ Finset.range L, (a L - d L) * (d i * ∏ j ∈ (Finset.range L).erase i, a j) := by
      rw [mul_add, Finset.mul_sum]
    rw [hdists] at hsub_mul
    omega

/-- Total number of simple rainbow `L`-paths in `K_n` (`L ≤ m`, `t ≥ 1`). -/
theorem card_all_rainbow_paths_lb {n m t : ℕ} (c : BalancedColoring n m t)
    (L : ℕ) (hL : L ≤ m) :
    n * (∏ i ∈ Finset.range L, ((m - i) * t - i)) ≤
      ∑ u : Fin n, ∑ v : Fin n, (rainbowPathsUV c L u v).card := by
  let allP (d : ℕ) : Finset (Fin (d + 1) → Fin n) :=
    Finset.univ.filter (IsRainbowPath c)
  have hsum_eq : (allP L).card = ∑ u : Fin n, ∑ v : Fin n, (rainbowPathsUV c L u v).card := by
    calc (allP L).card
        = ∑ uv : Fin n × Fin n, (rainbowPathsUV c L uv.1 uv.2).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p
            simp only [allP, rainbowPathsUV, mem_filter, mem_univ, true_and, mem_biUnion]
            exact ⟨fun hp => ⟨(p 0, p ⟨L, Nat.lt_succ_self L⟩), rfl, rfl, hp⟩,
                   by rintro ⟨_, _, _, hp⟩; exact hp⟩
          · intro uv₁ _ uv₂ _ hne; show Disjoint _ _
            rw [Finset.disjoint_left]; intro p h1 h2
            have hp1 := (mem_filter.mp h1).2
            have hp2 := (mem_filter.mp h2).2
            exact hne (Prod.ext (hp1.1.symm.trans hp2.1) (hp1.2.1.symm.trans hp2.2.1))
      _ = ∑ u : Fin n, ∑ v : Fin n, (rainbowPathsUV c L u v).card := Fintype.sum_prod_type _
  rw [← hsum_eq]
  clear hsum_eq
  induction L with
  | zero =>
    have h0 : (allP 0).card = n := by
      have : (allP 0).card = Fintype.card (Fin n) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun p _ => p 0) (fun _ _ => mem_univ _)
          (fun p₁ _ p₂ _ h => funext fun i => by
            have : i = 0 := Fin.ext (by omega); subst this; exact h)
          (fun u _ => ⟨fun _ => u, mem_filter.mpr ⟨mem_univ _,
            fun i j _ => Fin.ext (by omega), fun e => e.elim0⟩, rfl⟩)
      simpa using this
    simp [h0]
  | succ L ih =>
    have hih := ih (by omega)
    let extOf (p : Fin (L + 1) → Fin n) : Finset (Fin n) :=
      ((Finset.univ \ pathColors c p).biUnion (c.colorNeighbors (p ⟨L, Nat.lt_succ_self L⟩))) \
        Finset.univ.image p
    have hext_card : ∀ p ∈ allP L, (m - L) * t - L ≤ (extOf p).card := by
      intro p hp
      have hrain := (mem_filter.mp hp).2
      have hpc : (pathColors c p).card = L := card_pathColors_of_rainbow hrain
      have hnb_card : ((Finset.univ \ pathColors c p).biUnion
          (c.colorNeighbors (p ⟨L, Nat.lt_succ_self L⟩))).card = (m - L) * t := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun col _ => c.card_colorNeighbors _ _),
              Finset.sum_const, smul_eq_mul,
              Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpc]
        · intro c₁ _ c₂ _ hne; show Disjoint _ _
          rw [Finset.disjoint_left]; intro w h1 h2
          exact hne ((c.mem_colorNeighbors.mp h1).2.symm.trans (c.mem_colorNeighbors.mp h2).2)
      -- `p L` is already NOT in any `colorNeighbors (p L) col`, so at most `L` vertices of `image p` hit the union!
      let prevV : Finset (Fin n) := (Finset.univ.image p).erase (p ⟨L, Nat.lt_succ_self L⟩)
      have hprev_card : prevV.card = L := by
        have hmem_last : p ⟨L, Nat.lt_succ_self L⟩ ∈ Finset.univ.image p :=
          mem_image.mpr ⟨⟨L, Nat.lt_succ_self L⟩, mem_univ _, rfl⟩
        show ((Finset.univ.image p).erase (p ⟨L, Nat.lt_succ_self L⟩)).card = L
        rw [Finset.card_erase_of_mem hmem_last, Finset.card_image_of_injective _ hrain.1,
            Finset.card_univ, Fintype.card_fin]
        omega
      have heq_ext : extOf p = ((Finset.univ \ pathColors c p).biUnion
          (c.colorNeighbors (p ⟨L, Nat.lt_succ_self L⟩))) \ prevV := by
        ext w
        simp only [extOf, prevV, mem_sdiff, mem_erase, mem_biUnion]
        constructor
        · rintro ⟨hw, hnot⟩
          exact ⟨hw, fun ⟨_, hm⟩ => hnot hm⟩
        · rintro ⟨hw, hnot⟩
          refine ⟨hw, fun hm => ?_⟩
          by_cases he : w = p ⟨L, Nat.lt_succ_self L⟩
          · rcases hw with ⟨_, _, hnb⟩
            exact (c.mem_colorNeighbors.mp hnb).1 he
          · exact hnot ⟨he, hm⟩
      rw [heq_ext]
      have : ((Finset.univ \ pathColors c p).biUnion
          (c.colorNeighbors (p ⟨L, Nat.lt_succ_self L⟩))).card - prevV.card ≤
          (((Finset.univ \ pathColors c p).biUnion
            (c.colorNeighbors (p ⟨L, Nat.lt_succ_self L⟩))) \ prevV).card :=
        Finset.le_card_sdiff prevV _
      rw [hnb_card, hprev_card] at this
      exact this
    let snocP (p : Fin (L + 1) → Fin n) (w : Fin n) : Fin (L + 2) → Fin n :=
      fun i => if hi : i.val ≤ L then p ⟨i.val, by omega⟩ else w
    let pairs := (allP L).sigma extOf
    have hinj : pairs.card ≤ (allP (L + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun pw => snocP pw.1 pw.2) ?_ ?_
      · intro ⟨p, w⟩ hpw
        have hp : p ∈ allP L := (mem_sigma.mp hpw).1
        have hw : w ∈ extOf p := (mem_sigma.mp hpw).2
        have hrain := (mem_filter.mp hp).2
        have hw_not_v : ∀ i : Fin (L + 1), p i ≠ w := fun i hi =>
          (mem_sdiff.mp hw).2 (mem_image.mpr ⟨i, mem_univ _, hi⟩)
        have hw_c : c.color (p ⟨L, Nat.lt_succ_self L⟩) w ∉ pathColors c p := by
          rcases mem_biUnion.mp (mem_sdiff.mp hw).1 with ⟨col, hcol, hnb⟩
          have heq := (c.mem_colorNeighbors.mp hnb).2
          rw [heq]
          exact (mem_sdiff.mp hcol).2
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro a b hab
          dsimp only [snocP] at hab
          split_ifs at hab with ha hb hb
          · have hfin : (⟨a.val, by omega⟩ : Fin (L + 1)) = ⟨b.val, by omega⟩ := hrain.1 hab
            exact Fin.ext (congrArg (Fin.val : Fin (L + 1) → ℕ) hfin)
          · exact absurd hab (hw_not_v _)
          · exact absurd hab.symm (hw_not_v _)
          · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
        · intro e₁ e₂ hcol
          have hstep_c : ∀ e : Fin (L + 1),
              (∃ he : e.val < L, c.color (snocP p w e.castSucc) (snocP p w e.succ) =
                c.color (p (⟨e.val, he⟩ : Fin L).castSucc) (p (⟨e.val, he⟩ : Fin L).succ)) ∨
              (e.val = L ∧ c.color (snocP p w e.castSucc) (snocP p w e.succ) =
                c.color (p ⟨L, Nat.lt_succ_self L⟩) w) := fun e => by
            by_cases he : e.val < L
            · left; exact ⟨he, by simp only [snocP, Fin.val_castSucc, Fin.val_succ,
                dif_pos (show e.val ≤ L by omega), dif_pos (show e.val + 1 ≤ L by omega)]; rfl⟩
            · right; have hL_eq : e.val = L := by have := e.isLt; omega
              exact ⟨hL_eq, by simp only [snocP, Fin.val_castSucc, Fin.val_succ,
                dif_pos (show e.val ≤ L by omega), dif_neg (show ¬ e.val + 1 ≤ L by omega)]; congr 2; exact Fin.ext hL_eq⟩
          rcases hstep_c e₁ with ⟨h1, hc1⟩ | ⟨h1, hc1⟩ <;>
          rcases hstep_c e₂ with ⟨h2, hc2⟩ | ⟨h2, hc2⟩
          · have hfeq : (⟨e₁.val, h1⟩ : Fin L) = ⟨e₂.val, h2⟩ := hrain.2 (hc1.symm.trans (hcol.trans hc2))
            exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) hfeq)
          · exfalso; exact hw_c (mem_image.mpr ⟨⟨e₁.val, h1⟩, mem_univ _, hc1.symm.trans (hcol.trans hc2)⟩)
          · exfalso; exact hw_c (mem_image.mpr ⟨⟨e₂.val, h2⟩, mem_univ _, hc2.symm.trans (hcol.symm.trans hc1)⟩)
          · exact Fin.ext (by omega)
      · intro ⟨p₁, w₁⟩ _ ⟨p₂, w₂⟩ _ heq
        have hw : w₁ = w₂ := by
          have := congrFun heq ⟨L + 1, Nat.lt_succ_self (L + 1)⟩
          simpa [snocP] using this
        have hp : p₁ = p₂ := funext fun i => by
          have := congrFun heq ⟨i.val, by omega⟩
          simpa [snocP, show i.val ≤ L by omega] using this
        subst hp; subst hw; rfl
    calc n * ∏ i ∈ Finset.range (L + 1), ((m - i) * t - i)
        = (n * ∏ i ∈ Finset.range L, ((m - i) * t - i)) * ((m - L) * t - L) := by
            rw [Finset.prod_range_succ]; ring
      _ ≤ (allP L).card * ((m - L) * t - L) := Nat.mul_le_mul_right _ hih
      _ = ∑ _p ∈ allP L, ((m - L) * t - L) := by simp
      _ ≤ ∑ p ∈ allP L, (extOf p).card := Finset.sum_le_sum hext_card
      _ = pairs.card := (Finset.card_sigma (allP L) extOf).symm
      _ ≤ (allP (L + 1)).card := hinj

/-- **Step 1 — Heavy-Pair Pigeonhole (`exists_heavy_pair_rainbow_paths`):**
If `¬ HasRainbow c (graphCycle (r + ℓ))` with `r ≥ 2, ℓ ≥ 1, r ≤ m, b = m - r`,
and `t ≥ 2 * (r^2 + (ℓ - 1) * (r - 1) * m)`, then there exist distinct `u, v : Fin n`
and a family `B_fam ⊆ powersetCard b univ` with `|B_fam| ≥ C(m, b) / (2 * m)` such that
NO `B ∈ B_fam` contains the color set of any rainbow `ℓ`-path from `u` to `v`. -/
theorem exists_heavy_pair_rainbow_paths {n m t r ℓ : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (hℓ : 1 ≤ ℓ) (hrm : r ≤ m)
    (ht : 2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m) ≤ t)
    (hno : ¬ HasRainbow c (graphCycle (r + ℓ))) :
    let b := m - r
    ∃ u v : Fin n, u ≠ v ∧ ∃ B_fam : Finset (Finset (Fin m)),
      (∀ B ∈ B_fam, B.card = b) ∧
      (∀ B ∈ B_fam, ∀ q ∈ rainbowPathsUV c ℓ u v, ¬ pathColors c q ⊆ B) ∧
      (m.choose b : ℝ) / (2 * (m : ℝ)) ≤ (B_fam.card : ℝ) := by
  intro b
  have hm_pos : 0 < m := by omega
  have ht_pos : 0 < t := by
    have h1 : 1 ≤ r ^ 2 := by nlinarith
    have h2 : r ^ 2 ≤ r ^ 2 + (ℓ - 1) * (r - 1) * m := Nat.le_add_right _ _
    have h3 : 2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m) ≤ t := ht
    omega
  let thresh : ℕ := (ℓ - 1) * (r - 1) * r.factorial * t ^ (r - 2)
  let B_all : Finset (Finset (Fin m)) := Finset.univ.powersetCard b
  have hBall_card : B_all.card = m.choose b := by
    simp [B_all, Finset.card_powersetCard]
  let cntUVB (u v : Fin n) (B : Finset (Fin m)) : ℕ :=
    ((rainbowPathsUV c r u v).filter (fun p => pathColors c p = Finset.univ \ B)).card
  let B_heavy (u v : Fin n) : Finset (Finset (Fin m)) :=
    B_all.filter (fun B => thresh < cntUVB u v B)
  -- Every `B ∈ B_heavy u v` avoids `pathColors c q` for EVERY rainbow `ℓ`-path `q` from `u` to `v`!
  have havoid : ∀ u v : Fin n, ∀ B ∈ B_heavy u v, ∀ q ∈ rainbowPathsUV c ℓ u v,
      ¬ pathColors c q ⊆ B := by
    intro u v B hB q hq hsub
    have hgt : thresh < cntUVB u v B := (mem_filter.mp hB).2
    have hB_card : B.card = b := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    have hC_card : (Finset.univ \ B).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB_card]
      omega
    let intQ : Finset (Fin n) :=
      (Finset.univ.filter (fun j : Fin (ℓ + 1) => 0 < j.val ∧ j.val < ℓ)).image q
    have hintQ_card : intQ.card ≤ ℓ - 1 := by
      calc intQ.card
          ≤ (Finset.univ.filter (fun j : Fin (ℓ + 1) => 0 < j.val ∧ j.val < ℓ)).card :=
            Finset.card_image_le
        _ = (Finset.Ioo 0 ℓ).card := by
            refine Finset.card_bij (fun j _ => j.val)
              (fun j hj => mem_Ioo.mpr (mem_filter.mp hj).2)
              (fun _ _ _ _ h => Fin.ext h)
              (fun x hx => ⟨⟨x, by have := (mem_Ioo.mp hx).2; omega⟩,
                mem_filter.mpr ⟨mem_univ _, mem_Ioo.mp hx⟩, rfl⟩)
        _ = ℓ - 1 := Nat.card_Ioo 0 ℓ
    let bad := intQ.biUnion (fun w => (rainbowPathsUV c r u v).filter (fun p =>
      pathColors c p = Finset.univ \ B ∧
      ∃ s : Fin (r + 1), 0 < s.val ∧ s.val < r ∧ p s = w))
    have hbad_le : bad.card ≤ thresh := by
      calc bad.card
          ≤ ∑ w ∈ intQ, ((rainbowPathsUV c r u v).filter _).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ intQ, (r - 1) * r.factorial * t ^ (r - 2) :=
            Finset.sum_le_sum fun w _ => card_pathsUV_through_vertex_le c hn hr u v w _ hC_card
        _ = intQ.card * ((r - 1) * r.factorial * t ^ (r - 2)) := by simp
        _ ≤ (ℓ - 1) * ((r - 1) * r.factorial * t ^ (r - 2)) := Nat.mul_le_mul_right _ hintQ_card
        _ = thresh := by dsimp [thresh]; ring
    have hgood_nonempty : (((rainbowPathsUV c r u v).filter
        (fun p => pathColors c p = Finset.univ \ B)) \ bad).Nonempty := by
      refine Finset.card_pos.mp ?_
      have := Finset.le_card_sdiff bad ((rainbowPathsUV c r u v).filter
        (fun p => pathColors c p = Finset.univ \ B))
      change cntUVB u v B - bad.card ≤ _ at this
      omega
    rcases hgood_nonempty with ⟨p, hp⟩
    have hp_f := (mem_sdiff.mp hp).1
    have hp_nb := (mem_sdiff.mp hp).2
    have hp_uv := (mem_filter.mp hp_f).1
    have hp_col := (mem_filter.mp hp_f).2
    have hc_dj : Disjoint (pathColors c p) (pathColors c q) := by
      rw [hp_col, Finset.disjoint_left]; intro col h1 h2
      exact (mem_sdiff.mp h1).2 (hsub h2)
    have hv_dj : ∀ (i : Fin (r + 1)) (j : Fin (ℓ + 1)),
        0 < i.val → i.val < r → 0 < j.val → j.val < ℓ → p i ≠ q j := by
      intro i j hi1 hi2 hj1 hj2 heq
      apply hp_nb
      exact mem_biUnion.mpr ⟨q j,
        mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj1, hj2⟩, rfl⟩,
        mem_filter.mpr ⟨hp_uv, hp_col, i, hi1, hi2, heq⟩⟩
    exact hno (hasRainbow_graphCycle_of_two_paths c (by omega) hℓ hp_uv hq hc_dj hv_dj)
  -- Double-count total rainbow `r`-paths by `(u, v, B)`.
  have hdiag0 : ∀ u : Fin n, (rainbowPathsUV c r u u).card = 0 := fun u => by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun p hp => ?_)
    have h := (mem_filter.mp hp).2
    have : (0 : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := h.2.2.1 (h.1.trans h.2.1.symm)
    have := congrArg Fin.val this; dsimp at this; omega
  have htot_eq : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ B ∈ B_all, cntUVB u v B =
      ∑ u : Fin n, ∑ v : Fin n, (rainbowPathsUV c r u v).card := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_erase_add _ _ (mem_univ u), hdiag0 u, add_zero]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [mem_biUnion, mem_filter, B_all, mem_powersetCard]
      constructor
      · rintro ⟨_, _, hp, _⟩; exact hp
      · intro hp
        have hpc := card_pathColors_of_rainbow (mem_filter.mp hp).2.2.2
        refine ⟨Finset.univ \ pathColors c p, ⟨Finset.subset_univ _, ?_⟩, hp, ?_⟩
        · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpc]
        · ext col; simp
    · intro B₁ _ B₂ _ hne; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have h1' := (mem_filter.mp h1).2
      have h2' := (mem_filter.mp h2).2
      apply hne; ext col
      have hiff := Finset.ext_iff.mp (h1'.symm.trans h2') col
      simp only [mem_sdiff, mem_univ, true_and] at hiff
      exact not_iff_not.mp hiff
  -- Upper bound on `cntUVB u v B` is `r! * t^(r - 1)`.
  have hcnt_ub : ∀ u v : Fin n, ∀ B ∈ B_all, cntUVB u v B ≤ r.factorial * t ^ (r - 1) := by
    intro u v B hB
    have hB_c : B.card = b := (mem_powersetCard.mp hB).2
    have hC_c : (Finset.univ \ B).card = r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hB_c]; omega
    exact card_pathsUV_with_colorSet_le c hn (by omega) u v _ hC_c
  -- Upper bound total paths via heavy + light `(u, v, B)`.
  have htot_ub : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ B ∈ B_all, cntUVB u v B ≤
      (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) *
        (r.factorial * t ^ (r - 1)) +
      n * (m * t) * m.choose b * thresh := by
    have hrow : ∀ u v : Fin n, ∑ B ∈ B_all, cntUVB u v B ≤
        (B_heavy u v).card * (r.factorial * t ^ (r - 1)) + m.choose b * thresh := by
      intro u v
      rw [← Finset.sum_filter_add_sum_filter_not B_all (fun B => thresh < cntUVB u v B)]
      refine Nat.add_le_add ?_ ?_
      · calc ∑ B ∈ B_heavy u v, cntUVB u v B
            ≤ ∑ _B ∈ B_heavy u v, (r.factorial * t ^ (r - 1)) :=
              Finset.sum_le_sum fun B hB => hcnt_ub u v B (mem_filter.mp hB).1
          _ = (B_heavy u v).card * (r.factorial * t ^ (r - 1)) := by simp
      · calc ∑ B ∈ B_all.filter (fun B => ¬ thresh < cntUVB u v B), cntUVB u v B
            ≤ ∑ _B ∈ B_all.filter (fun B => ¬ thresh < cntUVB u v B), thresh :=
              Finset.sum_le_sum fun B hB => Nat.le_of_not_lt (mem_filter.mp hB).2
          _ = (B_all.filter (fun B => ¬ thresh < cntUVB u v B)).card * thresh := by simp
          _ ≤ B_all.card * thresh := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
          _ = m.choose b * thresh := by rw [hBall_card]
    calc _ ≤ ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
            ((B_heavy u v).card * (r.factorial * t ^ (r - 1)) + m.choose b * thresh) :=
          Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hrow u v
      _ = _ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
            Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
          have hn1 : n - 1 = m * t := by omega
          rw [hn1]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
  -- Lower bound total paths: `n * C(m, b) * r! * (t^r - r^2 * t^(r - 1))`.
  have hdesc_eq : (∏ i ∈ Finset.range r, (m - i)) = m.choose b * r.factorial := by
    rw [show m.choose b = m.choose r from Nat.choose_symm hrm]
    have hprod : ∀ s : ℕ, ∏ i ∈ Finset.range s, (m - i) = m.descFactorial s := fun s => by
      induction s with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Nat.descFactorial_succ, mul_comm, ih]
    rw [hprod r, Nat.descFactorial_eq_factorial_mul_choose m r, mul_comm]
  have hprod_lb : (m.choose b * r.factorial) * t ^ r ≤
      (∏ i ∈ Finset.range r, ((m - i) * t - i)) +
      (m.choose b * r.factorial) * (r ^ 2 * t ^ (r - 1)) := by
    have hps := prod_sub_ge_nat r (fun i => (m - i) * t) id (fun i hi => by
      have hm1 : 1 ≤ m - i := by omega
      have h1 : i ≤ t := by
        have : r ≤ r ^ 2 := by nlinarith
        omega
      exact h1.trans (Nat.le_mul_of_pos_left t hm1))
    have hpa : ∏ i ∈ Finset.range r, ((m - i) * t) = (m.choose b * r.factorial) * t ^ r := by
      rw [Finset.prod_mul_distrib, hdesc_eq, Finset.prod_const, Finset.card_range]
    have herr : ∑ i ∈ Finset.range r, i * ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) ≤
        (m.choose b * r.factorial) * (r ^ 2 * t ^ (r - 1)) := by
      have hterm : ∀ i ∈ Finset.range r,
          i * ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) ≤
          r * ((m.choose b * r.factorial) * t ^ (r - 1)) := by
        intro i hi
        have hi_lt : i < r := mem_range.mp hi
        have hm1 : 1 ≤ m - i := by omega
        have hp_le : ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) ≤
            (m.choose b * r.factorial) * t ^ (r - 1) := by
          have heq : ((m - i) * t) * ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) =
              ∏ j ∈ Finset.range r, ((m - j) * t) :=
            Finset.mul_prod_erase (Finset.range r) (fun j => (m - j) * t) hi
          rw [hpa] at heq
          have : t * ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) ≤
              (m.choose b * r.factorial) * (t * t ^ (r - 1)) := by
            have htp : t ^ r = t * t ^ (r - 1) := by
              conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
            rw [← htp, ← heq]
            exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left t hm1)
          have ht_m : t * ∏ j ∈ (Finset.range r).erase i, ((m - j) * t) ≤
              t * ((m.choose b * r.factorial) * t ^ (r - 1)) := by
            simpa [mul_left_comm, mul_comm, mul_assoc] using this
          exact Nat.le_of_mul_le_mul_left ht_m ht_pos
        exact Nat.mul_le_mul (by omega) hp_le
      calc _ ≤ ∑ _i ∈ Finset.range r, r * ((m.choose b * r.factorial) * t ^ (r - 1)) :=
            Finset.sum_le_sum hterm
        _ = (m.choose b * r.factorial) * (r ^ 2 * t ^ (r - 1)) := by
            simp [pow_two]; ring
    rw [hpa] at hps
    dsimp only [id] at hps
    omega
  have htot_lb := card_all_rainbow_paths_lb c r hrm
  rw [← htot_eq] at htot_lb
  -- Combine lower and upper bounds to extract a heavy ordered pair `(u, v)` with `u ≠ v`!
  have hsum_heavy : n * m.choose b * t ≤
      2 * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) := by
    have hmul_lb := Nat.mul_le_mul_left n hprod_lb
    rw [Nat.mul_add] at hmul_lb
    have hcomb : n * ((m.choose b * r.factorial) * t ^ r) ≤
        ((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) *
          (r.factorial * t ^ (r - 1)) + n * (m * t) * m.choose b * thresh) +
        n * ((m.choose b * r.factorial) * (r ^ 2 * t ^ (r - 1))) := by
      have hmid := Nat.add_le_add_right (htot_lb.trans htot_ub)
        (n * ((m.choose b * r.factorial) * (r ^ 2 * t ^ (r - 1))))
      exact hmul_lb.trans hmid
    have hfac_t : r.factorial * t ^ (r - 1) > 0 := by positivity
    have htr : t ^ r = t * t ^ (r - 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
    have hth : thresh * t = (ℓ - 1) * (r - 1) * (r.factorial * t ^ (r - 1)) := by
      dsimp [thresh]
      have : t ^ (r - 2) * t = t ^ (r - 1) := by
        rw [← pow_succ, show r - 2 + 1 = r - 1 by omega]
      calc (ℓ - 1) * (r - 1) * r.factorial * t ^ (r - 2) * t
          = (ℓ - 1) * (r - 1) * r.factorial * (t ^ (r - 2) * t) := by ring
        _ = (ℓ - 1) * (r - 1) * (r.factorial * t ^ (r - 1)) := by rw [this]; ring
    rw [htr] at hcomb
    have hdiv : n * m.choose b * t ≤
        (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) +
        n * m.choose b * (r ^ 2 + (ℓ - 1) * (r - 1) * m) := by
      have hre : n * (m.choose b * r.factorial * (t * t ^ (r - 1))) =
          (n * m.choose b * t) * (r.factorial * t ^ (r - 1)) := by ring
      have hre2 : ((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) *
          (r.factorial * t ^ (r - 1)) + n * (m * t) * m.choose b * thresh) +
          n * (m.choose b * r.factorial * (r ^ 2 * t ^ (r - 1))) =
          ((∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) +
           n * m.choose b * (r ^ 2 + (ℓ - 1) * (r - 1) * m)) * (r.factorial * t ^ (r - 1)) := by
        have hth2 : n * (m * t) * m.choose b * thresh =
            n * m.choose b * ((ℓ - 1) * (r - 1) * m) * (r.factorial * t ^ (r - 1)) := by
          calc n * (m * t) * m.choose b * thresh
              = n * m.choose b * m * (thresh * t) := by ring
            _ = n * m.choose b * m * ((ℓ - 1) * (r - 1) * (r.factorial * t ^ (r - 1))) := by rw [hth]
            _ = _ := by ring
        rw [hth2]; ring
      rw [hre, hre2] at hcomb
      exact Nat.le_of_mul_le_mul_right hcomb hfac_t
    have h2loss : 2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m) ≤ t := ht
    have hloss_mul : 2 * (n * m.choose b * (r ^ 2 + (ℓ - 1) * (r - 1) * m)) ≤ n * m.choose b * t := by
      calc _ = n * m.choose b * (2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m)) := by ring
        _ ≤ n * m.choose b * t := Nat.mul_le_mul_left _ h2loss
    omega
  -- Average over `n * (n - 1) = n * m * t` ordered pairs `(u, v)` with `u ≠ v`!
  by_contra hnone
  push Not at hnone
  have hlt_all : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (B_heavy u v).card * (2 * m) < m.choose b := by
    intro u v hv
    have hne : u ≠ v := (mem_erase.mp hv).1.symm
    have hspec := hnone u v hne (B_heavy u v)
      (fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2) (havoid u v)
    have hm_r : (0 : ℝ) < 2 * (m : ℝ) := by positivity
    have hlt_r : ((B_heavy u v).card : ℝ) * (2 * (m : ℝ)) < (m.choose b : ℝ) :=
      (lt_div_iff₀ hm_r).mp hspec
    exact_mod_cast hlt_r
  have hsum_lt : (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) * (2 * m) <
      n * (m * t) * m.choose b := by
    calc (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) * (2 * m)
        = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((B_heavy u v).card * (2 * m)) := by
            simp_rw [Finset.sum_mul]
      _ < ∑ _u : Fin n, ∑ _v ∈ Finset.univ.erase _u, m.choose b := by
            refine Finset.sum_lt_sum_of_nonempty ?_ fun u _ => ?_
            · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
            · refine Finset.sum_lt_sum_of_nonempty ?_ fun v hv => hlt_all u v hv
              refine Finset.card_pos.mp ?_
              rw [Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
              have hmt_pos : 1 ≤ m * t := Nat.mul_pos hm_pos ht_pos
              omega
      _ = n * (m * t) * m.choose b := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _),
              Finset.card_univ, Fintype.card_fin, smul_eq_mul]
            rw [show n - 1 = m * t by omega]; ring
  have hbad_ge : n * m.choose b * (m * t) ≤
      (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) * (2 * m) := by
    calc n * m.choose b * (m * t)
        = (n * m.choose b * t) * m := by ring
      _ ≤ (2 * ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (B_heavy u v).card) * m :=
          Nat.mul_le_mul_right m hsum_heavy
      _ = _ := by ring
  exact Nat.not_lt_of_ge hbad_ge (by simpa [mul_left_comm, mul_comm, mul_assoc] using hsum_lt)

/-! ### 4. Total `ℓ`-Path Weight Lower Bound (`W_ℓ ≥ m^(ℓ-1) * (1 - C(ℓ,2)/m - ℓ^2/(mt))`) -/

/- Exact lower bound on the sum of rainbow `ℓ`-path weights for a heavy pair `(u, v)`?
Wait: in Step 1 we need `(u, v)` to be **simultaneously** heavy for `B_heavy(u, v)` AND have
large `W_ℓ(u, v)`!
Let's make Step 1 EVEN stronger: since `W_ℓ(u, v) ≤ m^(ℓ - 1)` for EVERY pair `(u, v)`,
`∑_{u ≠ v} W_ℓ(u, v) ≥ n * (n - 1) * m^(ℓ - 1) * (1 - C(ℓ,2)/m - ℓ^2/(mt))`!
Wait: if `|B_heavy(u, v)| / C(m, b) ≥ 1 / (2m)`, we simply weight `(u, v)` by
`f(u, v) := |B_heavy(u, v)| / C(m, b) - 1/(2m)` — NO, `W_ℓ(u, v)` is **ONLY** bounded above
by `m^(ℓ-1)` — wait: for fixed `u, v`, **every** pair `(u, v)` (`u ≠ v`) satisfies
**`W_ℓ(u, v) ≥ m^(ℓ - 1) * (1 - C(ℓ,2)/m - ℓ^2/(mt))`!!**
Let's check that!
Pick the first `ℓ - 1` colors `c_0, ..., c_{ℓ-2}` DISTINCT (`m(m-1)...(m-ℓ+2)` choices),
walk `u = w_0 → w_1 → ... → w_{ℓ-2}` (`t^(ℓ-2)` choices avoiding `v` and previous vertices),
then pick `w_{ℓ-1}` as a neighbor of `v` in color `c_{ℓ-1}`? No, we need a 2-step bridge
`w_{ℓ-2} → w_{ℓ-1} → v`!
By **exact vertex balance**, for ANY `x ≠ v`, the number of `w` with `c(x, w) ∉ U` and
`c(w, v) ∉ U ∪ {c(x, w)}` is:
- Total `w ∈ V \ {x, v}`: `m*t - 1`.
- Bad `c(x, w) ∈ U`: `≤ (ℓ - 2) * t`.
- Bad `c(w, v) ∈ U`: `≤ (ℓ - 2) * t`.
- Bad `c(x, w) = c(w, v)`: `same_c(x, v)`.
AND **sum over `w_{ℓ-2}`** of `same_c(w_{ℓ-2}, v)` is **`≤ m * t * (t - 1)`** (by the exact cherry identity `∑_{x ≠ v} same_c(x, v) = m * t * (t - 1)`!)!
So for **EVERY** pair `(u, v)` (`u ≠ v`) and **ALL** `ℓ ≥ 2`:
- First `ℓ - 2` steps: `u = w_0 → ... → w_{ℓ-2}` with `ℓ - 2` distinct colors and avoiding `v` and previous vertices:
  `≥ ∏_{i=0}^{ℓ-3} ((m - i) * t - (i + 1))`!
  Notice each fixed `w_{ℓ-2} ≠ v` is reached with `≤ m^(ℓ - 3) * t^(ℓ - 3)`? Wait: even simpler!
  The total sum of `same_c(w_{ℓ-2}, v)` over ALL `ℓ - 2`-paths from `u` is at most
  `∑_{x ≠ v} (max paths u → x) * same_c(x, v) ≤ (m^(ℓ-2) * t^(ℓ-3)) * (m * t * (t - 1)) = m^(ℓ-1) * t^(ℓ-1)`!
  Wait — check the scaling!
  - Total good `(w_1, ..., w_{ℓ-1})`: `~ m^(ℓ - 1) * t^(ℓ - 1)`.
  - Total monochromatic cherries `c(w_{ℓ-2}, w_{ℓ-1}) = c(w_{ℓ-1}, v)`:
    Fix `(w_1, ..., w_{ℓ-3})` (`≤ (m * t)^(ℓ - 3)` choices), fix `w_{ℓ-1}` (`≤ m * t` choices),
    let `col := c(w_{ℓ-1}, v)` (1 fixed color!), then `w_{ℓ-2} ∈ colorNeighbors w_{ℓ-1} col` (**`≤ t` choices**)!
    **OH!! TOTAL: `≤ (m * t)^(ℓ - 3) * (m * t) * t = m^(ℓ - 2) * t^(ℓ - 1)`!!**
  - **COMPARE TO `m^(ℓ - 1) * t^(ℓ - 1)`: IT IS A `1 / m` FRACTION!!**
  - **NOT A SINGLE `same_c` AVERAGE NEEDED — IT HOLDS FOR *EVERY* `u ≠ v` IN 5 LINES!!**

Let's double-check that 5-line proof for EVERY `u ≠ v` and ALL `ℓ ≥ 2`!
Total simple rainbow `ℓ`-paths from `u` to `v`:
1. Start with all sequences `(w_1, ..., w_{ℓ-1})` of `ℓ - 1` distinct vertices in `V \ {u, v}` where the first `ℓ - 2` edge colors `c(u, w_1), c(w_1, w_2), ..., c(w_{ℓ-3}, w_{ℓ-2})` are pairwise distinct, and `w_{ℓ-1} ∈ V \ {u, v, w_1, ..., w_{ℓ-2}}`:
   - Count `≥ (∏_{i=0}^{ℓ-3} ((m - i) * t - (i + 1))) * (m * t - ℓ + 1)`
   - `≥ m^(ℓ - 1) * t^(ℓ - 1) * (1 - C(ℓ-2, 2)/m - ℓ^2/(mt))`!
   (Wait: check the last step `w_{ℓ-1}`! It is just ANY vertex in `V \ {u, v, w_1, ..., w_{ℓ-2}}`, so `m*t - (ℓ - 1)` choices! Product: `m^(ℓ-1) * t^(ℓ-1)` times `(1 - ...)`!)
2. Subtract the 3 bad cases (each is a trivial `≤` count!):
   - **(B1)** `c(w_{ℓ-2}, w_{ℓ-1}) ∈ {first ℓ - 2 colors}`: `≤ (m * t)^(ℓ - 2) * (ℓ - 2) * t` = `(ℓ - 2) * m^(ℓ - 2) * t^(ℓ - 1)`.
   - **(B2)** `c(w_{ℓ-1}, v) ∈ {first ℓ - 2 colors}`: fix `(w_1, ..., w_{ℓ-2})` (`≤ (m * t)^(ℓ - 2)`), pick `col` from the `ℓ - 2` colors, pick `w_{ℓ-1} ∈ colorNeighbors v col` (`≤ t`!): `≤ (ℓ - 2) * m^(ℓ - 2) * t^(ℓ - 1)`.
   - **(B3)** `c(w_{ℓ-2}, w_{ℓ-1}) = c(w_{ℓ-1}, v)`: fix `(w_1, ..., w_{ℓ-3})` (`≤ (m * t)^(ℓ - 3)`), fix `w_{ℓ-1}` (`≤ m * t`), then `w_{ℓ-2} ∈ colorNeighbors w_{ℓ-1} (c(w_{ℓ-1}, v))` (`≤ t`!): `≤ m^(ℓ - 2) * t^(ℓ - 1)`!
3. Total bad subtracted: `(2 * (ℓ - 2) + 1) * m^(ℓ - 2) * t^(ℓ - 1) = (2 * ℓ - 3) * m^(ℓ - 2) * t^(ℓ - 1)`!
4. Combined with the prefix loss `∑_{i=0}^{ℓ-3} i = C(ℓ-2, 2)`:
   **`|(rainbowPathsUV c ℓ u v)| ≥ m^(ℓ - 1) * t^(ℓ - 1) - (C(ℓ-2, 2) + 2*ℓ - 3) * m^(ℓ - 2) * t^(ℓ - 1) - ℓ^2 * m^(ℓ - 2) * t^(ℓ - 2)`**!
   Since `C(ℓ-2, 2) + 2*ℓ - 3 ≤ ℓ^2` for ALL `ℓ ≥ 2` (check `ℓ=2: 1 ≤ 4`, `ℓ=3: 4 ≤ 9`, `ℓ=4: 8 ≤ 16`!), we get the ultra-clean universal bound:
   **`|(rainbowPathsUV c ℓ u v)| ≥ m^(ℓ - 1) * t^(ℓ - 1) - ℓ^2 * m^(ℓ - 2) * t^(ℓ - 1) - ℓ^2 * m^(ℓ - 2) * t^(ℓ - 2)`**
   for **EVERY** pair `u ≠ v` and **ALL** `ℓ ≥ 2`!!

OH!! THAT IS A **MASTERPIECE**! Zero averaging needed between `B_heavy(u, v)` and `W_ℓ(u, v)`! -/

/-- **Universal `ℓ`-Path Count Lower Bound for EVERY `u ≠ v` (`ℓ ≥ 3`, `ℓ ≤ m`, `t ≥ 1`).** -/
theorem card_rainbowPathsUV_lb {n m t ℓ : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hℓ : 3 ≤ ℓ) (hℓm : ℓ ≤ m) {u v : Fin n} (huv : u ≠ v) :
    m ^ (ℓ - 1) * t ^ (ℓ - 1) ≤
      (rainbowPathsUV c ℓ u v).card +
      ℓ ^ 2 * m ^ (ℓ - 2) * t ^ (ℓ - 1) +
      ℓ ^ 2 * m ^ (ℓ - 2) * t ^ (ℓ - 2) := by
  have hm_pos : 0 < m := by omega
  have ht_pos_or : t = 0 ∨ 0 < t := Nat.eq_zero_or_pos t
  rcases ht_pos_or with rfl | ht_pos
  · simp [show ℓ - 1 ≠ 0 by omega]
  by_cases hm_small : m ≤ ℓ ^ 2
  · have hpow : m ^ (ℓ - 1) * t ^ (ℓ - 1) ≤ ℓ ^ 2 * m ^ (ℓ - 2) * t ^ (ℓ - 1) := by
      have hmp : m ^ (ℓ - 1) = m * m ^ (ℓ - 2) := by
        rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
      rw [hmp]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm_small)
    omega
  have hℓ2_lt : ℓ ^ 2 < m := Nat.lt_of_not_ge hm_small
  -- Step 1: count rainbow `(ℓ - 2)`-paths starting at `u` and avoiding `v`.
  let P (d : ℕ) : Finset (Fin (d + 1) → Fin n) :=
    Finset.univ.filter (fun p => p 0 = u ∧ (∀ i, p i ≠ v) ∧ IsRainbowPath c p)
  have hP_lb : ∀ d : ℕ, d ≤ m →
      ∏ i ∈ Finset.range d, ((m - i) * t - (i + 1)) ≤ (P d).card := by
    intro d hd
    induction d with
    | zero =>
      have : (P 0).card = 1 := by
        have heq : P 0 = {fun _ => u} := by
          ext p; simp only [P, mem_filter, mem_univ, true_and, mem_singleton]
          constructor
          · intro h; funext i; have : i = 0 := Fin.ext (by omega); subst this; exact h.1
          · rintro rfl; exact ⟨rfl, fun _ => huv, fun i j _ => Fin.ext (by omega), fun e => e.elim0⟩
        rw [heq, Finset.card_singleton]
      simp [this]
    | succ d ih =>
      have hih := ih (by omega)
      let extOf (p : Fin (d + 1) → Fin n) : Finset (Fin n) :=
        ((Finset.univ \ pathColors c p).biUnion (c.colorNeighbors (p ⟨d, Nat.lt_succ_self d⟩))) \
          insert v (Finset.univ.image p)
      have hext : ∀ p ∈ P d, (m - d) * t - (d + 1) ≤ (extOf p).card := by
        intro p hp
        have hrain := (mem_filter.mp hp).2.2.2
        have hpc : (pathColors c p).card = d := card_pathColors_of_rainbow hrain
        have hnb : ((Finset.univ \ pathColors c p).biUnion
            (c.colorNeighbors (p ⟨d, Nat.lt_succ_self d⟩))).card = (m - d) * t := by
          rw [Finset.card_biUnion]
          · rw [Finset.sum_congr rfl (fun col _ => c.card_colorNeighbors _ _),
                Finset.sum_const, smul_eq_mul,
                Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hpc]
          · intro c₁ _ c₂ _ hne; show Disjoint _ _
            rw [Finset.disjoint_left]; intro w h1 h2
            exact hne ((c.mem_colorNeighbors.mp h1).2.symm.trans (c.mem_colorNeighbors.mp h2).2)
        let badV : Finset (Fin n) := insert v ((Finset.univ.image p).erase (p ⟨d, Nat.lt_succ_self d⟩))
        have hbad_c : badV.card ≤ d + 1 := by
          have hmem_last : p ⟨d, Nat.lt_succ_self d⟩ ∈ Finset.univ.image p :=
            mem_image.mpr ⟨⟨d, Nat.lt_succ_self d⟩, mem_univ _, rfl⟩
          calc badV.card
              ≤ ((Finset.univ.image p).erase (p ⟨d, Nat.lt_succ_self d⟩)).card + 1 :=
                Finset.card_insert_le _ _
            _ = d + 1 := by
                rw [Finset.card_erase_of_mem hmem_last,
                    Finset.card_image_of_injective _ hrain.1, Finset.card_univ, Fintype.card_fin]
                omega
        have heq_e : extOf p = ((Finset.univ \ pathColors c p).biUnion
            (c.colorNeighbors (p ⟨d, Nat.lt_succ_self d⟩))) \ badV := by
          ext w; simp only [extOf, badV, mem_sdiff, mem_insert, mem_erase, mem_biUnion, not_or]
          constructor
          · rintro ⟨hw, hv, him⟩; exact ⟨hw, hv, fun ⟨_, hm⟩ => him hm⟩
          · rintro ⟨hw, hv, him⟩
            refine ⟨hw, hv, fun hm => ?_⟩
            by_cases he : w = p ⟨d, Nat.lt_succ_self d⟩
            · rcases hw with ⟨_, _, hnb'⟩; exact (c.mem_colorNeighbors.mp hnb').1 he
            · exact him ⟨he, hm⟩
        rw [heq_e]
        have hsd := Finset.le_card_sdiff badV
          ((Finset.univ \ pathColors c p).biUnion (c.colorNeighbors (p ⟨d, Nat.lt_succ_self d⟩)))
        omega
      let snocD (p : Fin (d + 1) → Fin n) (w : Fin n) : Fin (d + 2) → Fin n :=
        fun i => if hi : i.val ≤ d then p ⟨i.val, by omega⟩ else w
      let pairs := (P d).sigma extOf
      have hinj : pairs.card ≤ (P (d + 1)).card := by
        refine Finset.card_le_card_of_injOn (fun pw => snocD pw.1 pw.2) ?_ ?_
        · intro ⟨p, w⟩ hpw
          have hp := (mem_sigma.mp hpw).1
          have hw := (mem_sigma.mp hpw).2
          have hp' := (mem_filter.mp hp).2
          have hrain := hp'.2.2
          have hw_nv : w ≠ v := fun h => (mem_sdiff.mp hw).2 (by simp [h])
          have hw_np : ∀ i, p i ≠ w := fun i hi =>
            (mem_sdiff.mp hw).2 (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, hi⟩))
          have hw_nc : c.color (p ⟨d, Nat.lt_succ_self d⟩) w ∉ pathColors c p := by
            rcases mem_biUnion.mp (mem_sdiff.mp hw).1 with ⟨col, hcol, hnb⟩
            rw [(c.mem_colorNeighbors.mp hnb).2]
            exact (mem_sdiff.mp hcol).2
          refine mem_filter.mpr ⟨mem_univ _, by dsimp only [snocD]; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hp'.1, ?_, ?_, ?_⟩
          · intro i; dsimp only [snocD]; split_ifs with hi
            · exact hp'.2.1 _
            · exact hw_nv
          · intro a b hab
            dsimp only [snocD] at hab
            split_ifs at hab with ha hb hb
            · have hfin : (⟨a.val, by omega⟩ : Fin (d + 1)) = ⟨b.val, by omega⟩ := hrain.1 hab
              exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) hfin)
            · exact absurd hab (hw_np _)
            · exact absurd hab.symm (hw_np _)
            · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
          · intro e₁ e₂ hcol
            have hstep_c : ∀ e : Fin (d + 1),
                (∃ he : e.val < d, c.color (snocD p w e.castSucc) (snocD p w e.succ) =
                  c.color (p (⟨e.val, he⟩ : Fin d).castSucc) (p (⟨e.val, he⟩ : Fin d).succ)) ∨
                (e.val = d ∧ c.color (snocD p w e.castSucc) (snocD p w e.succ) =
                  c.color (p ⟨d, Nat.lt_succ_self d⟩) w) := fun e => by
              by_cases he : e.val < d
              · left; exact ⟨he, by simp only [snocD, Fin.val_castSucc, Fin.val_succ,
                  dif_pos (show e.val ≤ d by omega), dif_pos (show e.val + 1 ≤ d by omega)]; rfl⟩
              · right; have hd_eq : e.val = d := by have := e.isLt; omega
                exact ⟨hd_eq, by simp only [snocD, Fin.val_castSucc, Fin.val_succ,
                  dif_pos (show e.val ≤ d by omega), dif_neg (show ¬ e.val + 1 ≤ d by omega)]; congr 2; exact Fin.ext hd_eq⟩
            rcases hstep_c e₁ with ⟨h1, hc1⟩ | ⟨h1, hc1⟩ <;>
            rcases hstep_c e₂ with ⟨h2, hc2⟩ | ⟨h2, hc2⟩
            · have hfeq : (⟨e₁.val, h1⟩ : Fin d) = ⟨e₂.val, h2⟩ := hrain.2 (hc1.symm.trans (hcol.trans hc2))
              exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) hfeq)
            · exfalso; exact hw_nc (mem_image.mpr ⟨⟨e₁.val, h1⟩, mem_univ _, hc1.symm.trans (hcol.trans hc2)⟩)
            · exfalso; exact hw_nc (mem_image.mpr ⟨⟨e₂.val, h2⟩, mem_univ _, hc2.symm.trans (hcol.symm.trans hc1)⟩)
            · exact Fin.ext (by omega)
        · intro ⟨p₁, w₁⟩ _ ⟨p₂, w₂⟩ _ heq
          have hw : w₁ = w₂ := by
            have := congrFun heq ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
            simpa [snocD] using this
          have hp : p₁ = p₂ := funext fun i => by
            have := congrFun heq ⟨i.val, by omega⟩
            simpa [snocD, show i.val ≤ d by omega] using this
          subst hp; subst hw; rfl
      calc ∏ i ∈ Finset.range (d + 1), ((m - i) * t - (i + 1))
          = (∏ i ∈ Finset.range d, ((m - i) * t - (i + 1))) * ((m - d) * t - (d + 1)) :=
            Finset.prod_range_succ _ _
        _ ≤ (P d).card * ((m - d) * t - (d + 1)) := Nat.mul_le_mul_right _ hih
        _ = ∑ _p ∈ P d, ((m - d) * t - (d + 1)) := by simp
        _ ≤ ∑ p ∈ P d, (extOf p).card := Finset.sum_le_sum hext
        _ = pairs.card := (Finset.card_sigma (P d) extOf).symm
        _ ≤ (P (d + 1)).card := hinj
  -- Step 2: extend each `p ∈ P (ℓ - 2)` by `(w, v)`. Here `d = ℓ - 2 ≥ 1`.
  let d := ℓ - 2
  have hd_pos : 1 ≤ d := by omega
  have hP_ub : (P d).card ≤ (m * t) ^ d := by
    let fc : Fin d → Option (Fin m) := fun _ => none
    let W := Finset.univ.filter (fun w : Fin (d + 1) → Fin n =>
      w 0 = u ∧ (∀ i : Fin d, w i.castSucc ≠ w i.succ) ∧
      (∀ i : Fin d, ∀ col : Fin m, fc i = some col → c.color (w i.castSucc) (w i.succ) = col))
    have hsub : P d ⊆ W := fun p hp => by
      have hp' := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_univ _, hp'.1,
        fun i h => Fin.ne_of_val_ne (by simp) (hp'.2.2.1 h), fun _ _ hc => by cases hc⟩
    exact (Finset.card_le_card hsub).trans
      ((card_bounded_walks_from c hn d u fc).trans_eq (by simp [fc]))
  let goodExt (p : Fin (d + 1) → Fin n) : Finset (Fin n) :=
    Finset.univ.filter (fun w =>
      w ≠ v ∧ (∀ i, p i ≠ w) ∧
      c.color (p ⟨d, Nat.lt_succ_self d⟩) w ∉ pathColors c p ∧
      c.color w v ∉ pathColors c p ∧
      c.color (p ⟨d, Nat.lt_succ_self d⟩) w ≠ c.color w v)
  let b1 (p : Fin (d + 1) → Fin n) := (pathColors c p).biUnion (c.colorNeighbors (p ⟨d, Nat.lt_succ_self d⟩))
  let b2 (p : Fin (d + 1) → Fin n) := (pathColors c p).biUnion (c.colorNeighbors v)
  let b3 (p : Fin (d + 1) → Fin n) := Finset.univ.filter (fun w =>
    w ≠ v ∧ w ≠ p ⟨d, Nat.lt_succ_self d⟩ ∧ c.color (p ⟨d, Nat.lt_succ_self d⟩) w = c.color w v)
  have hrow_lb : ∀ p ∈ P d, m * t + 1 ≤ (goodExt p).card + (d + 2) + 2 * d * t + (b3 p).card := by
    intro p hp
    have hrain := (mem_filter.mp hp).2.2.2
    have hpc : (pathColors c p).card = d := card_pathColors_of_rainbow hrain
    have hb1 : (b1 p).card ≤ d * t := calc _ ≤ ∑ col ∈ pathColors c p, (c.colorNeighbors _ col).card := Finset.card_biUnion_le
      _ = d * t := by simp [c.card_colorNeighbors, hpc]
    have hb2 : (b2 p).card ≤ d * t := calc _ ≤ ∑ col ∈ pathColors c p, (c.colorNeighbors _ col).card := Finset.card_biUnion_le
      _ = d * t := by simp [c.card_colorNeighbors, hpc]
    let badV : Finset (Fin n) := insert v (Finset.univ.image p)
    have hbv : badV.card ≤ d + 2 := by
      calc badV.card ≤ (Finset.univ.image p).card + 1 := Finset.card_insert_le _ _
        _ = d + 2 := by rw [Finset.card_image_of_injective _ hrain.1, Finset.card_univ, Fintype.card_fin]
    have hcov : (Finset.univ : Finset (Fin n)) ⊆ goodExt p ∪ (badV ∪ b1 p ∪ b2 p ∪ b3 p) := by
      intro w _
      by_cases hv : w = v
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (by simp [badV, hv]))))
      by_cases hp_m : ∃ i, p i = w
      · rcases hp_m with ⟨i, rfl⟩
        exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_left _
          (mem_insert_of_mem (mem_image.mpr ⟨i, mem_univ _, rfl⟩)))))
      push Not at hp_m
      by_cases hc1 : c.color (p ⟨d, Nat.lt_succ_self d⟩) w ∈ pathColors c p
      · exact mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨_, hc1, c.mem_colorNeighbors.mpr ⟨(hp_m _).symm, rfl⟩⟩))))
      by_cases hc2 : c.color w v ∈ pathColors c p
      · exact mem_union_right _ (mem_union_left _ (mem_union_right _
          (mem_biUnion.mpr ⟨_, hc2, c.mem_colorNeighbors.mpr ⟨hv, (c.symm w v).symm⟩⟩)))
      by_cases hc3 : c.color (p ⟨d, Nat.lt_succ_self d⟩) w = c.color w v
      · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hv, (hp_m _).symm, hc3⟩))
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hv, hp_m, hc1, hc2, hc3⟩)
    have hcard_u : (Finset.univ : Finset (Fin n)).card ≤
        (goodExt p ∪ (badV ∪ b1 p ∪ b2 p ∪ b3 p)).card := Finset.card_le_card hcov
    have hu_n : (Finset.univ : Finset (Fin n)).card = m * t + 1 := by
      rw [Finset.card_univ, Fintype.card_fin, hn]
    have hu1 := Finset.card_union_le (goodExt p) (badV ∪ b1 p ∪ b2 p ∪ b3 p)
    have hu2 := Finset.card_union_le (badV ∪ b1 p ∪ b2 p) (b3 p)
    have hu3 := Finset.card_union_le (badV ∪ b1 p) (b2 p)
    have hu4 := Finset.card_union_le badV (b1 p)
    have hdt : 2 * d * t = d * t + d * t := by ring
    rw [hu_n] at hcard_u
    omega
  -- Exact global cherry bound using `univ.erase v` (card = `m * t` EXACTLY!):
  have hsum_b3 : ∑ p ∈ P d, (b3 p).card ≤ m ^ d * t ^ (d + 1) := by
    let P_pref := (P d).sigma b3
    rw [show ∑ p ∈ P d, (b3 p).card = P_pref.card from (Finset.card_sigma (P d) b3).symm]
    let fc : Fin (d - 1) → Option (Fin m) := fun _ => none
    let W_pre := Finset.univ.filter (fun wp : Fin d → Fin n =>
      wp ⟨0, by omega⟩ = u ∧ (∀ i : Fin (d - 1), wp ⟨i.val, by omega⟩ ≠ wp ⟨i.val + 1, by omega⟩))
    have hWp : W_pre.card ≤ (m * t) ^ (d - 1) := by
      let W' := Finset.univ.filter (fun wp : Fin ((d - 1) + 1) → Fin n =>
        wp 0 = u ∧ (∀ i : Fin (d - 1), wp i.castSucc ≠ wp i.succ) ∧
        (∀ i : Fin (d - 1), ∀ col : Fin m, fc i = some col →
          c.color (wp i.castSucc) (wp i.succ) = col))
      have heq_w : W_pre.card = W'.card := by
        refine Finset.card_bij (fun wp _ i => wp ⟨i.val, by omega⟩)
          (fun wp hwp => by
            have h := (mem_filter.mp hwp).2
            exact mem_filter.mpr ⟨mem_univ _, h.1, h.2, fun _ _ hc => by cases hc⟩)
          (fun _ _ _ _ h => funext fun i => congrFun h ⟨i.val, by omega⟩)
          (fun wp hwp => by
            have h := (mem_filter.mp hwp).2
            exact ⟨fun i => wp ⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, h.1, h.2.1⟩, rfl⟩)
      rw [heq_w]
      exact (card_bounded_walks_from c hn (d - 1) u fc).trans_eq (by simp [fc])
    let S_big := (W_pre ×ˢ (Finset.univ.erase v)).sigma
      (fun ww => c.colorNeighbors ww.2 (c.color ww.2 v))
    have hinj : P_pref.card ≤ S_big.card := by
      refine Finset.card_le_card_of_injOn
        (fun pw => ⟨(fun i : Fin d => pw.1 ⟨i.val, by omega⟩, pw.2), pw.1 ⟨d, Nat.lt_succ_self d⟩⟩)
        ?_ ?_
      · intro ⟨p, w⟩ hpw
        have hp' := (mem_filter.mp (mem_sigma.mp hpw).1).2
        have hw' := (mem_filter.mp (mem_sigma.mp hpw).2).2
        exact mem_sigma.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hp'.1,
          fun i h => Fin.ne_of_val_ne (by dsimp; omega) (hp'.2.2.1 h)⟩,
          mem_erase.mpr ⟨hw'.1, mem_univ _⟩⟩,
          c.mem_colorNeighbors.mpr ⟨hw'.2.1.symm, by rw [c.symm]; exact hw'.2.2⟩⟩
      · intro ⟨p₁, w₁⟩ _ ⟨p₂, w₂⟩ _ heq
        have hw : w₁ = w₂ := congrArg (fun x => x.1.2) heq
        have hpd : p₁ ⟨d, Nat.lt_succ_self d⟩ = p₂ ⟨d, Nat.lt_succ_self d⟩ := congrArg Sigma.snd heq
        have hpr := congrArg (fun x => x.1.1) heq
        have hp : p₁ = p₂ := funext fun i => by
          by_cases hi : i.val < d
          · exact congrFun hpr ⟨i.val, hi⟩
          · have : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by have := i.isLt; simp only; omega); rw [this, hpd]
        subst hp; subst hw; rfl
    have hS_le : S_big.card ≤ m ^ d * t ^ (d + 1) := by
      rw [Finset.card_sigma]
      calc _ ≤ ∑ _ww ∈ W_pre ×ˢ (Finset.univ.erase v), t :=
            Finset.sum_le_sum fun ww _ => (c.card_colorNeighbors _ _).le
        _ = W_pre.card * (m * t) * t := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_product,
                Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, Fintype.card_fin]
            rw [show n - 1 = m * t by omega]
        _ ≤ (m * t) ^ (d - 1) * (m * t) * t :=
            Nat.mul_le_mul_right t (Nat.mul_le_mul_right _ hWp)
        _ = m ^ d * t ^ (d + 1) := by
            rw [← pow_succ, show d - 1 + 1 = d by omega, mul_pow, mul_assoc, ← pow_succ]
    exact hinj.trans hS_le
  -- Map `(p, w) ∈ (P d).sigma goodExt` injectively into `rainbowPathsUV c ℓ u v`.
  have hinj_ext : ((P d).sigma goodExt).card ≤ (rainbowPathsUV c ℓ u v).card := by
    let mkPath (p : Fin (d + 1) → Fin n) (w : Fin n) : Fin (ℓ + 1) → Fin n :=
      fun i => if hi : i.val ≤ d then p ⟨i.val, by omega⟩
               else if i.val = d + 1 then w else v
    refine Finset.card_le_card_of_injOn (fun pw => mkPath pw.1 pw.2) ?_ ?_
    · intro ⟨p, w⟩ hpw
      have hp' := (mem_filter.mp (mem_sigma.mp hpw).1).2
      have hw' := (mem_filter.mp (mem_sigma.mp hpw).2).2
      have hrain := hp'.2.2
      refine mem_filter.mpr ⟨mem_univ _, by dsimp only [mkPath]; simp only [Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hp'.1,
        by simp [mkPath, show ¬ ℓ ≤ d by omega, show ℓ ≠ d + 1 by omega], ?_, ?_⟩
      · intro a b hab
        dsimp only [mkPath] at hab
        split_ifs at hab with ha1 hb1 hb2 ha2 hb3 hb4
        · have hfin : (⟨a.val, by omega⟩ : Fin (d + 1)) = ⟨b.val, by omega⟩ := hrain.1 hab
          exact Fin.ext (congrArg (Fin.val : Fin (d + 1) → ℕ) hfin)
        · exact absurd hab (hw'.2.1 _)
        · exact absurd hab (hp'.2.1 _)
        · exact absurd hab.symm (hw'.2.1 _)
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
        · exact absurd hab hw'.1
        · exact absurd hab.symm (hp'.2.1 _)
        · exact absurd hab.symm hw'.1
        · exact Fin.ext (by have := a.isLt; have := b.isLt; omega)
      · intro e₁ e₂ hcol
        have hcol_of : ∀ e : Fin ℓ,
            (∃ h1 : e.val < d, c.color (mkPath p w e.castSucc) (mkPath p w e.succ) =
              c.color (p ⟨e.val, by omega⟩) (p ⟨e.val + 1, by omega⟩)) ∨
            (e.val = d ∧ c.color (mkPath p w e.castSucc) (mkPath p w e.succ) =
              c.color (p ⟨d, Nat.lt_succ_self d⟩) w) ∨
            (e.val = d + 1 ∧ c.color (mkPath p w e.castSucc) (mkPath p w e.succ) =
              c.color w v) := fun e => by
          by_cases h1 : e.val < d
          · left; exact ⟨h1, by simp only [mkPath, Fin.val_castSucc, Fin.val_succ,
              dif_pos (show e.val ≤ d by omega), dif_pos (show e.val + 1 ≤ d by omega)]⟩
          · by_cases h2 : e.val = d
            · right; left; exact ⟨h2, by
                simp only [mkPath, Fin.val_castSucc, Fin.val_succ,
                  dif_pos (show e.val ≤ d by omega), dif_neg (show ¬ e.val + 1 ≤ d by omega),
                  if_pos (show e.val + 1 = d + 1 by omega)]; congr 2; exact Fin.ext h2⟩
            · right; right; have h3 : e.val = d + 1 := by have := e.isLt; omega
              exact ⟨h3, by simp [mkPath, h3, show ¬ d + 1 ≤ d by omega,
                show ¬ d + 2 ≤ d by omega]⟩
        rcases hcol_of e₁ with ⟨h1, hc1⟩ | ⟨h1, hc1⟩ | ⟨h1, hc1⟩ <;>
        rcases hcol_of e₂ with ⟨h2, hc2⟩ | ⟨h2, hc2⟩ | ⟨h2, hc2⟩
        · have he : (⟨e₁.val, h1⟩ : Fin d) = ⟨e₂.val, h2⟩ := hrain.2 (hc1.symm.trans (hcol.trans hc2))
          exact Fin.ext (congrArg (Fin.val : Fin d → ℕ) he)
        · exfalso; exact hw'.2.2.1 (mem_image.mpr ⟨⟨e₁.val, h1⟩, mem_univ _,
            (hc1.symm.trans (hcol.trans hc2))⟩)
        · exfalso; exact hw'.2.2.2.1 (mem_image.mpr ⟨⟨e₁.val, h1⟩, mem_univ _,
            (hc1.symm.trans (hcol.trans hc2))⟩)
        · exfalso; exact hw'.2.2.1 (mem_image.mpr ⟨⟨e₂.val, h2⟩, mem_univ _,
            (hc2.symm.trans (hcol.symm.trans hc1))⟩)
        · exact Fin.ext (by omega)
        · exfalso; exact hw'.2.2.2.2 (hc1.symm.trans (hcol.trans hc2))
        · exfalso; exact hw'.2.2.2.1 (mem_image.mpr ⟨⟨e₂.val, h2⟩, mem_univ _,
            (hc2.symm.trans (hcol.symm.trans hc1))⟩)
        · exfalso; exact hw'.2.2.2.2 (hc2.symm.trans (hcol.symm.trans hc1))
        · exact Fin.ext (by omega)
    · intro ⟨p₁, w₁⟩ _ ⟨p₂, w₂⟩ _ heq
      have hw : w₁ = w₂ := by
        have := congrFun heq ⟨d + 1, by omega⟩
        simpa [mkPath, show ¬ d + 1 ≤ d by omega] using this
      have hp : p₁ = p₂ := funext fun i => by
        have h := congrFun heq ⟨i.val, by omega⟩
        have hle : i.val ≤ d := by have := i.isLt; omega
        simpa [mkPath, hle] using h
      subst hp; subst hw; rfl
  -- Combine Step 1 & Step 2 inequalities!
  have hP_lb_d : m ^ d * t ^ d ≤ (P d).card + d * d * m ^ (d - 1) * t ^ d + d * d * m ^ (d - 1) * t ^ (d - 1) := by
    have hps := prod_sub_ge_nat d (fun i => (m - i) * t) (fun i => i + 1) (fun i hi => by
      have hm_ge : i + 1 ≤ m - i := by
        have h2ℓ : 2 * ℓ ≤ ℓ ^ 2 := by nlinarith
        omega
      exact (Nat.le_mul_of_pos_right (i + 1) ht_pos).trans (Nat.mul_le_mul_right t hm_ge))
    have hprod_lb := hP_lb d (by omega)
    have hpa_lb : m ^ d * t ^ d ≤ (∏ i ∈ Finset.range d, ((m - i) * t)) +
        (d * (d - 1)) * m ^ (d - 1) * t ^ d := by
      have hps2 := prod_sub_ge_nat d (fun _ => m * t) (fun i => i * t) (fun i hi =>
        Nat.mul_le_mul_right t (by omega))
      have heq_s : ∀ i ∈ Finset.range d, m * t - i * t = (m - i) * t := fun i _ => (Nat.sub_mul m i t).symm
      rw [Finset.prod_congr rfl heq_s] at hps2
      have hL : ∏ _i ∈ Finset.range d, (m * t) = m ^ d * t ^ d := by
        rw [Finset.prod_const, Finset.card_range, mul_pow]
      have hE : ∑ i ∈ Finset.range d, i * t * ∏ _j ∈ (Finset.range d).erase i, (m * t) ≤
          d * (d - 1) * m ^ (d - 1) * t ^ d := by
        have hterm : ∀ i ∈ Finset.range d,
            i * t * ∏ _j ∈ (Finset.range d).erase i, (m * t) ≤
            (d - 1) * m ^ (d - 1) * t ^ d := fun i hi => by
          have hi_lt : i < d := mem_range.mp hi
          rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range, mul_pow]
          have : i * t * (m ^ (d - 1) * t ^ (d - 1)) = i * m ^ (d - 1) * t ^ d := by
            have htp : t * t ^ (d - 1) = t ^ d := by
              conv_rhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
            calc _ = i * m ^ (d - 1) * (t * t ^ (d - 1)) := by ring
              _ = _ := by rw [htp]
          rw [this]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
        calc _ ≤ ∑ _i ∈ Finset.range d, (d - 1) * m ^ (d - 1) * t ^ d := Finset.sum_le_sum hterm
          _ = d * (d - 1) * m ^ (d - 1) * t ^ d := by simp; ring
      rw [hL] at hps2; omega
    have herr1 : ∑ i ∈ Finset.range d, (i + 1) * ∏ j ∈ (Finset.range d).erase i, ((m - j) * t) ≤
        d * d * m ^ (d - 1) * t ^ (d - 1) := by
      have hterm : ∀ i ∈ Finset.range d,
          (i + 1) * ∏ j ∈ (Finset.range d).erase i, ((m - j) * t) ≤
          d * m ^ (d - 1) * t ^ (d - 1) := fun i hi => by
        have hi_lt : i < d := mem_range.mp hi
        have hp_le : ∏ j ∈ (Finset.range d).erase i, ((m - j) * t) ≤
            (m * t) ^ (d - 1) := calc
          _ ≤ ∏ _j ∈ (Finset.range d).erase i, (m * t) :=
            Finset.prod_le_prod' fun j _ => Nat.mul_le_mul_right t (Nat.sub_le m j)
          _ = (m * t) ^ (d - 1) := by rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range]
        rw [mul_pow] at hp_le
        calc _ ≤ d * (m ^ (d - 1) * t ^ (d - 1)) := Nat.mul_le_mul (by omega) hp_le
          _ = _ := by ring
      calc _ ≤ ∑ _i ∈ Finset.range d, d * m ^ (d - 1) * t ^ (d - 1) := Finset.sum_le_sum hterm
        _ = d * d * m ^ (d - 1) * t ^ (d - 1) := by simp; ring
    have hdd : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
    have hdd_m := Nat.mul_le_mul_right (t ^ d) (Nat.mul_le_mul_right (m ^ (d - 1)) hdd)
    omega
  -- Sum `hrow_lb` over `P d` and combine with `hP_lb_d`!
  have hsum_row : (P d).card * (m * t) ≤
      (rainbowPathsUV c ℓ u v).card + (P d).card * (d + 2 + 2 * d * t) + m ^ d * t ^ (d + 1) := by
    have h1 := Finset.sum_le_sum hrow_lb
    simp_rw [Finset.sum_add_distrib] at h1
    rw [← Finset.card_sigma (P d) goodExt] at h1
    simp only [Finset.sum_const, smul_eq_mul] at h1
    have hmul_le : (P d).card * (m * t) ≤ (P d).card * (m * t + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have hsum_le : (P d).card * (m * t) ≤
        ((P d).sigma goodExt).card + (P d).card * (d + 2 + 2 * d * t) + ∑ p ∈ P d, (b3 p).card := by
      calc (P d).card * (m * t) ≤ (P d).card * (m * t + 1) := hmul_le
        _ ≤ ((P d).sigma goodExt).card + (P d).card * (d + 2) + (P d).card * (2 * d * t) +
            ∑ p ∈ P d, (b3 p).card := by
            nlinarith
        _ = ((P d).sigma goodExt).card + (P d).card * (d + 2 + 2 * d * t) +
            ∑ p ∈ P d, (b3 p).card := by ring
    exact hsum_le.trans (Nat.add_le_add (Nat.add_le_add_right hinj_ext _) hsum_b3)
  have hP_loss1 : (P d).card * (d + 2 + 2 * d * t) ≤
      (d + 2) * m ^ d * t ^ d + 2 * d * m ^ d * t ^ (d + 1) := by
    calc (P d).card * (d + 2 + 2 * d * t)
        ≤ (m * t) ^ d * (d + 2 + 2 * d * t) := Nat.mul_le_mul_right _ hP_ub
      _ = (d + 2) * m ^ d * t ^ d + 2 * d * m ^ d * t ^ (d + 1) := by rw [mul_pow]; ring
  have hP_mul : m ^ (d + 1) * t ^ (d + 1) ≤
      (P d).card * (m * t) + d * d * m ^ d * t ^ (d + 1) + d * d * m ^ d * t ^ d := by
    have hm_mul := Nat.mul_le_mul_right (m * t) hP_lb_d
    have hL : m ^ d * t ^ d * (m * t) = m ^ (d + 1) * t ^ (d + 1) := by ring
    have h1 : d * d * m ^ (d - 1) * t ^ d * (m * t) = d * d * m ^ d * t ^ (d + 1) := by
      have hmp : m ^ (d - 1) * m = m ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      calc _ = d * d * (m ^ (d - 1) * m) * (t ^ d * t) := by ring
        _ = _ := by rw [hmp]; ring
    have h2 : d * d * m ^ (d - 1) * t ^ (d - 1) * (m * t) = d * d * m ^ d * t ^ d := by
      have hmp : m ^ (d - 1) * m = m ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      have htp : t ^ (d - 1) * t = t ^ d := by rw [← pow_succ, show d - 1 + 1 = d by omega]
      calc _ = d * d * (m ^ (d - 1) * m) * (t ^ (d - 1) * t) := by ring
        _ = _ := by rw [hmp, htp]
    rw [hL] at hm_mul
    calc m ^ (d + 1) * t ^ (d + 1)
        ≤ ((P d).card + d * d * m ^ (d - 1) * t ^ d + d * d * m ^ (d - 1) * t ^ (d - 1)) * (m * t) := hm_mul
      _ = (P d).card * (m * t) + d * d * m ^ (d - 1) * t ^ d * (m * t) +
          d * d * m ^ (d - 1) * t ^ (d - 1) * (m * t) := by ring
      _ = (P d).card * (m * t) + d * d * m ^ d * t ^ (d + 1) + d * d * m ^ d * t ^ d := by rw [h1, h2]
  -- Verify numeric coefficient inequalities:
  -- `d^2 + 2d + 1 = (d + 1)^2 ≤ (d + 2)^2 = ℓ^2` and `d^2 + d + 2 ≤ (d + 2)^2 = ℓ^2`!
  have hd_ℓ1 : ℓ - 1 = d + 1 := by omega
  have hd_ℓ2 : ℓ - 2 = d := by omega
  rw [hd_ℓ1, hd_ℓ2]
  have hc1 : d * d + 2 * d + 1 ≤ ℓ ^ 2 := by rw [show ℓ = d + 2 by omega]; nlinarith
  have hc2 : d * d + d + 2 ≤ ℓ ^ 2 := by rw [show ℓ = d + 2 by omega]; nlinarith
  have hm1 := Nat.mul_le_mul_right (m ^ d * t ^ (d + 1)) hc1
  have hm2 := Nat.mul_le_mul_right (m ^ d * t ^ d) hc2
  nlinarith

/-! ### 5. Master Shadow–Janson Contradiction Lemma -/

/-- **Master Shadow–Janson Inequality for Rainbow Cycles:**
If `¬ HasRainbow c (graphCycle k)` with `3 ≤ ℓ`, `2 ≤ k - ℓ`, `k ≤ m + ℓ`,
`b := m - (k - ℓ)`, `t ≥ 2 * ((k - ℓ)^2 + (ℓ - 1) * (k - ℓ - 1) * m)`,
and `ℓ^2 / m + ℓ^2 / (m * t) < 1`, then letting
- `w_lb := 1 - ℓ^2 / m - ℓ^2 / (m * t)`,
- `μ_0 := w_lb * b^ℓ / (m * ℓ!)`,
- `Δ_over_μ := (1 / m) * ∑ j ∈ Ico 1 ℓ, (ℓ.choose j) * b^(ℓ - j) / (ℓ - j)!`,
we have
  `μ_0 ^ 2 / (2 * (μ_0 + μ_0 * Δ_over_μ)) ≤ Real.log (2 * m * (m + 1))`. -/
theorem cycle_janson_master_bound {n m t k ℓ : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hℓ : 3 ≤ ℓ) (hr : 2 ≤ k - ℓ) (hkm : k ≤ m + ℓ)
    (ht : 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m) ≤ t)
    (hno : ¬ HasRainbow c (graphCycle k)) :
    let b := m - (k - ℓ)
    let w_lb : ℝ := 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))
    0 < w_lb →
    let μ_0 : ℝ := w_lb * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))
    let d_ratio : ℝ := (1 / (m : ℝ)) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * (b : ℝ) ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)
    μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)) ≤ Real.log (2 * (m : ℝ) * ((m : ℝ) + 1)) := by
  intro b w_lb hw_pos μ_0 d_ratio
  let r := k - ℓ
  have hrm : r ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hℓm : ℓ ≤ m := by
    have hm_r' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have : (ℓ : ℝ) ^ 2 / (m : ℝ) < 1 := by
      have : 0 ≤ (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by positivity
      dsimp [w_lb] at hw_pos; linarith
    have hlt : (ℓ : ℝ) ^ 2 < (m : ℝ) := (div_lt_one hm_r').mp this
    have hlt_nat : ℓ * ℓ < m := by
      exact_mod_cast (show ((ℓ * ℓ : ℕ) : ℝ) < (m : ℝ) by push_cast; linarith [sq (ℓ : ℝ)])
    nlinarith
  have ht_pos : 0 < t := by
    have h1 : 1 ≤ r ^ 2 := by nlinarith
    have h2 : r ^ 2 ≤ r ^ 2 + (ℓ - 1) * (r - 1) * m := Nat.le_add_right _ _
    have h3 : 2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m) ≤ t := ht
    omega
  have hb_le : b ≤ m := Nat.sub_le _ _
  have hno' : ¬ HasRainbow c (graphCycle (r + ℓ)) := by rwa [show r + ℓ = k by omega]
  rcases exists_heavy_pair_rainbow_paths c hn hr (by omega) hrm ht hno' with
    ⟨u, v, huv, B_fam, hB_card, hB_avoid, hB_lb⟩
  -- Enumerate all `ℓ`-subsets of `Fin m` as `A : Fin M → Finset (Fin m)`.
  let allT : Finset (Finset (Fin m)) := Finset.univ.powersetCard ℓ
  let M := allT.card
  let eT : Fin M ≃ allT := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let A : Fin M → Finset (Fin m) := fun i => (eT i).1
  have hA_card : ∀ i : Fin M, (A i).card = ℓ := fun i => (mem_powersetCard.mp (eT i).2).2
  let cntT (i : Fin M) : ℕ := ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = A i)).card
  let den : ℝ := (ℓ.factorial : ℝ) * (t : ℝ) ^ (ℓ - 1)
  have hden_pos : 0 < den := by positivity
  let q : Fin M → ℝ := fun i => (cntT i : ℝ) / den
  have hq : ∀ i : Fin M, 0 ≤ q i ∧ q i ≤ 1 := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le,
     (div_le_one hden_pos).mpr (by
       have hnat := card_pathsUV_with_colorSet_le c hn (by omega) u v (A i) (hA_card i)
       have hr : (cntT i : ℝ) ≤ ((ℓ.factorial * t ^ (ℓ - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
       simpa [den, Nat.cast_mul, Nat.cast_pow] using hr)⟩
  -- Connect `B_fam` to `allAvoidSupp A q` via Binomial mode bound + Weighted Janson!
  have hB_janson : (B_fam.card : ℝ) / (m.choose b : ℝ) ≤
      (m + 1 : ℝ) * prodProb (fun _ : Fin m => (b : ℝ) / (m : ℝ)) (allAvoidSupp A q) :=
    card_avoid_subsets_le_janson hm_pos hb_le A q B_fam hB_card (fun B hB i hi hsub => by
      have hcnt_pos : 0 < cntT i := by
        have : (0 : ℝ) < (cntT i : ℝ) := by
          have := (div_pos_iff_of_pos_right hden_pos).mp hi
          exact this
        exact_mod_cast this
      rcases Finset.card_pos.mp hcnt_pos with ⟨p, hp⟩
      exact hB_avoid B hB p (mem_filter.mp hp).1 ((mem_filter.mp hp).2.symm ▸ hsub))
  let p_val : ℝ := (b : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hp : ∀ _ : Fin m, 0 ≤ p_val ∧ p_val ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hm_r.le, (div_le_one hm_r).mpr (by exact_mod_cast hb_le)⟩
  have hj := janson_ineq_weighted hp A hq
  dsimp only at hj
  let μ_q := ∑ i : Fin M, q i * ∏ _k ∈ A i, p_val
  let Δ_q := ∑ i : Fin M,
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
      q i * q j * ∏ _k ∈ A i ∪ A j, p_val
  -- Lower bound `μ_q ≥ μ_0`.
  have hsum_cnt : ∑ i : Fin M, cntT i = (rainbowPathsUV c ℓ u v).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      constructor
      · rintro ⟨_, hp, _⟩; exact hp
      · intro hp
        have hpc := card_pathColors_of_rainbow (mem_filter.mp hp).2.2.2
        have hmem : pathColors c p ∈ allT := mem_powersetCard.mpr ⟨Finset.subset_univ _, hpc⟩
        exact ⟨eT.symm ⟨pathColors c p, hmem⟩, hp, by simp [A]⟩
    · intro i₁ _ i₂ _ hne; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      have he : A i₁ = A i₂ := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
      exact hne (eT.injective (Subtype.ext he))
  have hμ_lb : μ_0 ≤ μ_q := by
    have hμ_eq : μ_q = ((rainbowPathsUV c ℓ u v).card : ℝ) * p_val ^ ℓ / den := by
      calc μ_q = ∑ i : Fin M, (cntT i : ℝ) / den * p_val ^ ℓ :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.prod_const, hA_card i]
        _ = (∑ i : Fin M, (cntT i : ℝ)) * p_val ^ ℓ / den := by
            rw [← Finset.sum_mul, ← Finset.sum_div]; ring
        _ = _ := by rw [← Nat.cast_sum, hsum_cnt]
    have hpath_lb := card_rainbowPathsUV_lb c hn hℓ hℓm huv
    have hpath_r : w_lb * ((m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1)) ≤
        ((rainbowPathsUV c ℓ u v).card : ℝ) := by
      have hnat_r : (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) ≤
          ((rainbowPathsUV c ℓ u v).card : ℝ) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by exact_mod_cast hpath_lb
      have h1 : (ℓ : ℝ) ^ 2 / (m : ℝ) * ((m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1)) =
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) := by
        have hmp : (m : ℝ) ^ (ℓ - 1) = (m : ℝ) * (m : ℝ) ^ (ℓ - 2) := by
          conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
        rw [hmp]; field_simp [hm_r.ne']
      have h2 : (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) * ((m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1)) =
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by
        have hmp : (m : ℝ) ^ (ℓ - 1) = (m : ℝ) * (m : ℝ) ^ (ℓ - 2) := by
          conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
        have htp : (t : ℝ) ^ (ℓ - 1) = (t : ℝ) * (t : ℝ) ^ (ℓ - 2) := by
          conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
        have ht_r : (0 : ℝ) < t := by exact_mod_cast ht_pos
        rw [hmp, htp]; field_simp [hm_r.ne', ht_r.ne']
      dsimp [w_lb]; linarith
    have hsimp : w_lb * ((m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1)) * p_val ^ ℓ / den = μ_0 := by
      have hmp : (m : ℝ) ^ ℓ = (m : ℝ) * (m : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      have htl : (0 : ℝ) < (t : ℝ) ^ (ℓ - 1) := by positivity
      have hfl : (0 : ℝ) < (ℓ.factorial : ℝ) := by positivity
      dsimp [μ_0, p_val, den]
      rw [div_pow, hmp]
      field_simp [hm_r.ne', htl.ne', hfl.ne']
    rw [hμ_eq, ← hsimp]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpath_r (by positivity)) hden_pos.le
  -- Upper bound `2 * Δ_q ≤ μ_q * d_ratio` via `codegree_ell_path_le`!
  have hΔ_ub : 2 * Δ_q ≤ μ_q * d_ratio := by
    have h2eq : 2 * Δ_q ≤ ∑ i : Fin M,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * p_val ^ (A i ∪ A j).card := by
      have hsym : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
            q i * q j * p_val ^ (A i ∪ A j).card =
          ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j ∧ ¬ Disjoint (A j) (A i)),
            q i * q j * p_val ^ (A i ∪ A j).card := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩)
          (fun x hx => by
            have h := (mem_filter.mp (mem_sigma.mp hx).2).2
            exact mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h.1, fun hd => h.2 hd.symm⟩⟩)
          (fun x₁ _ x₂ _ h => by
            cases x₁; cases x₂
            have h1 := congrArg Sigma.fst h
            have h2 := congrArg Sigma.snd h
            dsimp at h1 h2; subst h1; subst h2; rfl)
          (fun x hx => by
            have h := (mem_filter.mp (mem_sigma.mp hx).2).2
            exact ⟨⟨x.2, x.1⟩, mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h.1, fun hd => h.2 hd.symm⟩⟩, rfl⟩)
          (fun x _ => by rw [Finset.union_comm]; ring)
      have hsum_eq : 2 * Δ_q = ∑ i : Fin M,
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
            q i * q j * p_val ^ (A i ∪ A j).card := by
        have hpart : ∀ i : Fin M,
            Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)) =
            Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)) ∪
            Finset.univ.filter (fun j : Fin M => i < j ∧ ¬ Disjoint (A j) (A i)) := fun i => by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
          constructor
          · rintro ⟨hne, hd⟩; rcases lt_or_gt_of_ne hne with h | h
            · exact Or.inl ⟨h, hd⟩
            · exact Or.inr ⟨h, hd⟩
          · rintro (⟨h, hd⟩ | ⟨h, hd⟩)
            · exact ⟨ne_of_lt h, hd⟩
            · exact ⟨ne_of_gt h, hd⟩
        calc 2 * Δ_q = Δ_q + Δ_q := by ring
          _ = (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
                q i * q j * p_val ^ (A i ∪ A j).card) +
              (∑ i, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j ∧ ¬ Disjoint (A j) (A i)),
                q i * q j * p_val ^ (A i ∪ A j).card) := by
              dsimp [Δ_q]; simp_rw [Finset.prod_const]; rw [hsym]
          _ = _ := by
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hpart i, Finset.sum_union (by
                rw [Finset.disjoint_left]; intro j h1 h2
                exact lt_asymm (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1)]
      exact hsum_eq.le
    have hrow : ∀ i : Fin M,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
          q j * p_val ^ (A i ∪ A j).card ≤ p_val ^ ℓ * d_ratio := by
      intro i
      have hcov : Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)) ⊆
          (Finset.Ico 1 ℓ).biUnion (fun s =>
            ((A i).powersetCard s).biUnion (fun S =>
              Finset.univ.filter (fun j : Fin M => S ⊆ A j))) := by
        intro j hj
        have hne : j ≠ i := (mem_filter.mp hj).2.1
        have hnd : ¬ Disjoint (A j) (A i) := (mem_filter.mp hj).2.2
        let S := A i ∩ A j
        have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr (by
          rw [Finset.not_disjoint_iff] at hnd
          rcases hnd with ⟨x, hx1, hx2⟩; exact ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩)
        have hS_lt : S.card < ℓ := by
          by_contra hge
          have hcard_eq : S.card = ℓ := le_antisymm
            ((Finset.card_le_card Finset.inter_subset_left).trans_eq (hA_card i)) (by omega)
          have hAi : S = A i := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard_eq, hA_card i])
          have hAj : S = A j := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard_eq, hA_card j])
          exact hne (eT.injective (Subtype.ext (hAj.symm.trans hAi)))
        exact mem_biUnion.mpr ⟨S.card, mem_Ico.mpr ⟨hS_pos, hS_lt⟩,
          mem_biUnion.mpr ⟨S, mem_powersetCard.mpr ⟨Finset.inter_subset_left, rfl⟩,
            mem_filter.mpr ⟨mem_univ _, Finset.inter_subset_right⟩⟩⟩
      have hsub_le : ∀ j : Fin M, j ≠ i → ¬ Disjoint (A j) (A i) →
          q j * p_val ^ (A i ∪ A j).card = q j * p_val ^ ℓ * p_val ^ (ℓ - (A i ∩ A j).card) := by
        intro j _ _
        have hun : (A i ∪ A j).card + (A i ∩ A j).card = ℓ + ℓ := by
          rw [Finset.card_union_add_card_inter, hA_card i, hA_card j]
        have hle_i : (A i ∩ A j).card ≤ ℓ :=
          (Finset.card_le_card Finset.inter_subset_left).trans_eq (hA_card i)
        rw [show (A i ∪ A j).card = ℓ + (ℓ - (A i ∩ A j).card) by omega, pow_add]; ring
      -- Actually bound each term by summing over `S ⊆ A i ∩ A j` (`|S| = s ∈ [1..ℓ-1]`), using `p_val^(ℓ - s)`!
      -- Since `A i ∪ A j` has size `2ℓ - |A i ∩ A j|`, we simply pick `S := A i ∩ A j` (so `S` is UNIQUE for each `j`!)
      let interCard (j : Fin M) := (A i ∩ A j).card
      have hpart_j : ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
            q j * p_val ^ (A i ∪ A j).card ≤
          ∑ s ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard s,
            (∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j) * (p_val ^ ℓ * p_val ^ (ℓ - s)) := by
        calc _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
                q j * (p_val ^ ℓ * p_val ^ (ℓ - interCard j)) := by
              refine Finset.sum_le_sum fun j hj => ?_
              rw [hsub_le j (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2]; ring_nf; exact le_rfl
          _ = ∑ s ∈ Finset.Ico 1 ℓ,
                ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ interCard j = s),
                  q j * (p_val ^ ℓ * p_val ^ (ℓ - s)) := by
              have hrew_s : ∑ s ∈ Finset.Ico 1 ℓ,
                  ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ interCard j = s),
                    q j * (p_val ^ ℓ * p_val ^ (ℓ - s)) =
                  ∑ s ∈ Finset.Ico 1 ℓ,
                    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ interCard j = s),
                      q j * (p_val ^ ℓ * p_val ^ (ℓ - interCard j)) :=
                Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j hj => by
                  rw [(mem_filter.mp hj).2.2]
              rw [hrew_s, ← Finset.sum_biUnion]
              · refine Finset.sum_congr ?_ fun j _ => ?_
                · ext j; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_Ico]
                  constructor
                  · rintro ⟨hne, hnd⟩
                    have hpos : 1 ≤ interCard j := Finset.card_pos.mpr (by
                      rw [Finset.not_disjoint_iff] at hnd; rcases hnd with ⟨x, h1, h2⟩
                      exact ⟨x, mem_inter.mpr ⟨h2, h1⟩⟩)
                    have hlt : interCard j < ℓ := by
                      by_contra hge
                      have hce : (A i ∩ A j).card = ℓ := le_antisymm
                        ((Finset.card_le_card Finset.inter_subset_left).trans_eq (hA_card i)) (by change ℓ ≤ interCard j; omega)
                      have hAi : A i ∩ A j = A i :=
                        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hce, hA_card i])
                      have hAj : A i ∩ A j = A j :=
                        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hce, hA_card j])
                      exact hne (eT.injective (Subtype.ext (hAj.symm.trans hAi)))
                    exact ⟨interCard j, ⟨hpos, hlt⟩, hne, rfl⟩
                  · rintro ⟨s, ⟨hs1, _⟩, hne, hcs⟩
                    refine ⟨hne, ?_⟩
                    rw [Finset.not_disjoint_iff]
                    have hpos_i : 0 < (A i ∩ A j).card := by change 0 < interCard j; omega
                    rcases Finset.card_pos.mp hpos_i with ⟨x, hx⟩
                    exact ⟨x, (mem_inter.mp hx).2, (mem_inter.mp hx).1⟩
                · rfl
              · intro s₁ _ s₂ _ hne; show Disjoint _ _
                rw [Finset.disjoint_left]; intro j h1 h2
                exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
          _ ≤ ∑ s ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard s,
                (∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j) * (p_val ^ ℓ * p_val ^ (ℓ - s)) := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [← Finset.sum_mul, ← Finset.sum_mul]
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              calc ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ interCard j = s), q j
                  ≤ ∑ j ∈ ((A i).powersetCard s).biUnion (fun S => Finset.univ.filter (fun j : Fin M => S ⊆ A j)), q j :=
                    Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by
                      have hcs := (mem_filter.mp hj).2.2
                      exact mem_biUnion.mpr ⟨A i ∩ A j,
                        mem_powersetCard.mpr ⟨Finset.inter_subset_left, hcs⟩,
                        mem_filter.mpr ⟨mem_univ _, Finset.inter_subset_right⟩⟩)
                      (fun j _ _ => (hq j).1)
                _ ≤ ∑ S ∈ (A i).powersetCard s, ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j :=
                    sum_biUnion_le_of_nonneg fun j => (hq j).1
      -- Apply `codegree_ell_path_le` to every `S ∈ (A i).powersetCard s`!
      have hcodeg_sum : ∀ s ∈ Finset.Ico 1 ℓ, ∀ S ∈ (A i).powersetCard s,
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j ≤
            (m : ℝ) ^ (ℓ - 1 - s) / ((ℓ - s).factorial : ℝ) := by
        intro s hs S hS
        have hS_c : S.card = s := (mem_powersetCard.mp hS).2
        have hS_pos : 1 ≤ S.card := by rw [hS_c]; exact (mem_Ico.mp hs).1
        have hS_lt : S.card < ℓ := by rw [hS_c]; exact (mem_Ico.mp hs).2
        have hsum_nat : ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), cntT j ≤
            ((rainbowPathsUV c ℓ u v).filter (fun p => S ⊆ pathColors c p)).card := by
          rw [← Finset.card_biUnion]
          · refine Finset.card_le_card fun p hp => ?_
            rcases mem_biUnion.mp hp with ⟨j, hj, hpj⟩
            exact mem_filter.mpr ⟨(mem_filter.mp hpj).1,
              (mem_filter.mp hpj).2 ▸ (mem_filter.mp hj).2⟩
          · intro j₁ _ j₂ _ hne; show Disjoint _ _
            rw [Finset.disjoint_left]; intro p h1 h2
            exact hne (eT.injective (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))
        have hcd := hsum_nat.trans (codegree_ell_path_le c hn u v S hS_pos hS_lt)
        rw [hS_c] at hcd
        have hcd_r : (∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), (cntT j : ℝ)) ≤
            ((ℓ.factorial / (ℓ - s).factorial : ℕ) : ℝ) * (m : ℝ) ^ (ℓ - 1 - s) * (t : ℝ) ^ (ℓ - 1) := by
          exact_mod_cast hcd
        have hdiv_eq : ((ℓ.factorial / (ℓ - s).factorial : ℕ) : ℝ) =
            (ℓ.factorial : ℝ) / ((ℓ - s).factorial : ℝ) :=
          Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)
        rw [hdiv_eq] at hcd_r
        have hq_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), (cntT j : ℝ)) / den := by
          dsimp [q]; rw [Finset.sum_div]
        rw [hq_sum]
        calc _ ≤ ((ℓ.factorial : ℝ) / ((ℓ - s).factorial : ℝ) *
                (m : ℝ) ^ (ℓ - 1 - s) * (t : ℝ) ^ (ℓ - 1)) / den :=
              div_le_div_of_nonneg_right hcd_r hden_pos.le
          _ = (m : ℝ) ^ (ℓ - 1 - s) / ((ℓ - s).factorial : ℝ) := by
              dsimp [den]
              have hfl : (0 : ℝ) < (ℓ.factorial : ℝ) := by positivity
              have htl : (0 : ℝ) < (t : ℝ) ^ (ℓ - 1) := by positivity
              have hfs : (0 : ℝ) < ((ℓ - s).factorial : ℝ) := by positivity
              field_simp [hfl.ne', htl.ne', hfs.ne']
      refine hpart_j.trans ?_
      calc ∑ s ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard s,
              (∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), q j) * (p_val ^ ℓ * p_val ^ (ℓ - s))
          ≤ ∑ s ∈ Finset.Ico 1 ℓ, ∑ _S ∈ (A i).powersetCard s,
              ((m : ℝ) ^ (ℓ - 1 - s) / ((ℓ - s).factorial : ℝ)) * (p_val ^ ℓ * p_val ^ (ℓ - s)) :=
            Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun S hS =>
              mul_le_mul_of_nonneg_right (hcodeg_sum s hs S hS) (by positivity)
        _ = p_val ^ ℓ * d_ratio := by
            dsimp [d_ratio]
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s hs => ?_
            have hs_lt : s < ℓ := (mem_Ico.mp hs).2
            rw [Finset.sum_const, Finset.card_powersetCard, hA_card i, nsmul_eq_mul]
            dsimp [p_val]
            rw [div_pow]
            have hmp : (m : ℝ) ^ (ℓ - s) = (m : ℝ) * (m : ℝ) ^ (ℓ - 1 - s) := by
              rw [show ℓ - s = (ℓ - 1 - s) + 1 by omega, pow_succ, mul_comm]
            have hfs : (0 : ℝ) < ((ℓ - s).factorial : ℝ) := by positivity
            have hfac_cast : ((ℓ - s).factorial : ℝ) ≠ 0 := hfs.ne'
            have hbr_eq : ((b : ℝ) / (m : ℝ)) ^ (ℓ - s) = (b : ℝ) ^ (ℓ - s) / ((m : ℝ) * (m : ℝ) ^ (ℓ - 1 - s)) := by
              rw [div_pow, hmp]
            rw [hbr_eq]; field_simp [hm_r.ne', hfac_cast]
    calc 2 * Δ_q
        ≤ ∑ i : Fin M, q i * (∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
            q j * p_val ^ (A i ∪ A j).card) := by
          refine h2eq.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ i : Fin M, q i * (p_val ^ ℓ * d_ratio) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (hq i).1
      _ = μ_q * d_ratio := by
          calc _ = (∑ i : Fin M, q i * p_val ^ ℓ) * d_ratio := by
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring
            _ = μ_q * d_ratio := by
                  congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Finset.prod_const, hA_card i]
  -- Monotonicity of `x ↦ x^2 / (2 * (x + x * d_ratio)) = x / (2 * (1 + d_ratio))`!
  have hd_nn : 0 ≤ d_ratio :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  by_cases hb0 : b = 0
  · dsimp [μ_0]; rw [hb0]; simp only [Nat.cast_zero, zero_pow (by omega : ℓ ≠ 0), mul_zero, zero_div]
    rw [zero_pow (by decide : 2 ≠ 0), zero_div]
    have hge1 : (1 : ℝ) ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    exact Real.log_nonneg hge1
  have hμ0_pos' : 0 < μ_0 := by
    dsimp [μ_0]
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hb0
    exact div_pos (mul_pos hw_pos (pow_pos hb_pos _)) (mul_pos hm_r (by exact_mod_cast Nat.factorial_pos ℓ))
  have hexp_mono : μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)) ≤ μ_q ^ 2 / (2 * (μ_q + 2 * Δ_q)) := by
    have hμq_pos : 0 < μ_q := lt_of_lt_of_le hμ0_pos' hμ_lb
    have hΔ_nn : 0 ≤ Δ_q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq i).1 (hq j).1) (Finset.prod_nonneg fun x _ => (hp x).1)
    have hden_pos : 0 < 2 * (μ_q + 2 * Δ_q) := by linarith
    have h1 : μ_q ^ 2 / (2 * (μ_q + μ_q * d_ratio)) ≤ μ_q ^ 2 / (2 * (μ_q + 2 * Δ_q)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hden_pos (by linarith)
    have h2 : μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)) ≤ μ_q ^ 2 / (2 * (μ_q + μ_q * d_ratio)) := by
      have hL : μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)) = μ_0 / (2 * (1 + d_ratio)) := by
        field_simp [hμ0_pos'.ne']
      have hR : μ_q ^ 2 / (2 * (μ_q + μ_q * d_ratio)) = μ_q / (2 * (1 + d_ratio)) := by
        field_simp [hμq_pos.ne']
      rw [hL, hR]
      exact div_le_div_of_nonneg_right hμ_lb (by linarith : 0 ≤ 2 * (1 + d_ratio))
    exact h2.trans h1
  -- Chain: `1 / (2*m) ≤ |B_fam|/C(m,b) ≤ (m+1) * exp(-μ_q^2 / (2*(μ_q+2Δ_q))) ≤ (m+1) * exp(-E_0)`!
  have hch_pos : (0 : ℝ) < m.choose b := by exact_mod_cast Nat.choose_pos hb_le
  have hlb_frac : (1 : ℝ) / (2 * (m : ℝ)) ≤ (B_fam.card : ℝ) / (m.choose b : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hch_pos]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp hB_lb
    linarith
  have hcomb : (1 : ℝ) / (2 * (m : ℝ)) ≤
      (m + 1 : ℝ) * Real.exp (-(μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)))) := by
    calc (1 : ℝ) / (2 * (m : ℝ))
        ≤ (B_fam.card : ℝ) / (m.choose b : ℝ) := hlb_frac
      _ ≤ (m + 1 : ℝ) * prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := hB_janson
      _ ≤ (m + 1 : ℝ) * Real.exp (-(μ_q ^ 2) / (2 * (μ_q + 2 * Δ_q))) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ (m + 1 : ℝ) * Real.exp (-(μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
          rw [neg_div]; exact neg_le_neg hexp_mono
  have hinv_le : Real.exp (μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio))) ≤ 2 * (m : ℝ) * ((m : ℝ) + 1) := by
    have he_pos := Real.exp_pos (μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)))
    have hrew : Real.exp (-(μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)))) =
        (Real.exp (μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio))))⁻¹ := Real.exp_neg _
    rw [hrew] at hcomb
    have h1 := mul_le_mul_of_nonneg_right hcomb he_pos.le
    rw [mul_assoc, inv_mul_cancel₀ he_pos.ne', mul_one] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ))
    have hL : 2 * (m : ℝ) * (1 / (2 * (m : ℝ)) * Real.exp (μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio)))) =
        Real.exp (μ_0 ^ 2 / (2 * (μ_0 + μ_0 * d_ratio))) := by field_simp [hm_r.ne']
    linarith
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hinv_le

/-! ### 6. Headline Theorems: Cube-Root & Polylogarithmic Cycle Slack Laws! -/

private lemma cubeRoot_real_contradiction {mr br L w : ℝ}
    (hm_r : (10 ^ 6 : ℝ) ≤ mr) (hL_eq : L = Real.log mr) (hL_ge : (13 : ℝ) ≤ L)
    (hbr_nn : 0 ≤ br) (hb : 64 * mr * L ≤ br ^ 3) (hw_ge : (999 / 1000 : ℝ) ≤ w)
    (hmaster : (w * br ^ 3 / (mr * 6)) ^ 2 /
        (2 * (w * br ^ 3 / (mr * 6) + (w * br ^ 3 / (mr * 6)) * ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) ≤
        Real.log (2 * mr * (mr + 1))) : False := by
  have hm_pos : (0 : ℝ) < mr := by linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hbr_pos : (0 : ℝ) < br := by
    by_contra h
    have h0 : br = 0 := le_antisymm (not_lt.mp h) hbr_nn
    rw [h0] at hb; norm_num at hb; nlinarith
  have hlog_ub : Real.log (2 * mr * (mr + 1)) ≤ 2 * L + 1 := by
    have hle : 2 * mr * (mr + 1) ≤ Real.exp 1 * mr ^ 2 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      nlinarith
    calc Real.log (2 * mr * (mr + 1))
        ≤ Real.log (Real.exp 1 * mr ^ 2) := Real.log_le_log (by positivity) hle
      _ = Real.log (Real.exp 1) + Real.log (mr ^ 2) :=
          Real.log_mul (Real.exp_pos 1).ne' (by positivity)
      _ = 1 + 2 * L := by rw [Real.log_exp, Real.log_pow, hL_eq]; norm_num
      _ = 2 * L + 1 := by ring
  let x0 : ℝ := (64 * mr * L) ^ ((1 : ℝ) / 3)
  have hx0_pos : 0 < x0 := Real.rpow_pos_of_pos (by positivity) _
  have hx0_cube : x0 ^ 3 = 64 * mr * L := by
    dsimp [x0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hx0_le_br : x0 ≤ br := by
    by_contra h
    have hlt := pow_lt_pow_left₀ (not_le.mp h) hbr_nn (by decide : 3 ≠ 0)
    linarith [hx0_cube, hb]
  have hx0_ge_900 : (900 : ℝ) ≤ x0 := by
    by_contra h
    have hlt := pow_lt_pow_left₀ (not_le.mp h) hx0_pos.le (by decide : 3 ≠ 0)
    nlinarith [hx0_cube]
  have hbr_ge_900 : (900 : ℝ) ≤ br := hx0_ge_900.trans hx0_le_br
  have hd_simp : (3 * br ^ 2) / (2 * mr) + (3 * br) / mr ≤ (151 / 100 : ℝ) * br ^ 2 / mr := by
    have h3 : 3 * br ≤ (1 / 100 : ℝ) * br ^ 2 := by nlinarith
    have hL : (3 * br ^ 2) / (2 * mr) + (3 * br) / mr = ((3 / 2 : ℝ) * br ^ 2 + 3 * br) / mr := by
      field_simp [hm_pos.ne']
    rw [hL]; exact div_le_div_of_nonneg_right (by linarith) hm_pos.le
  have hrat_mono : x0 ^ 3 / (mr + (151 / 100 : ℝ) * x0 ^ 2) ≤
      br ^ 3 / (mr + (151 / 100 : ℝ) * br ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hdiff : br ^ 3 * (mr + (151 / 100 : ℝ) * x0 ^ 2) -
        x0 ^ 3 * (mr + (151 / 100 : ℝ) * br ^ 2) =
        (br - x0) * (mr * (br ^ 2 + br * x0 + x0 ^ 2) + (151 / 100 : ℝ) * br ^ 2 * x0 ^ 2) := by ring
    have hnn : 0 ≤ (br - x0) *
        (mr * (br ^ 2 + br * x0 + x0 ^ 2) + (151 / 100 : ℝ) * br ^ 2 * x0 ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hx0_le_br) (by positivity)
    linarith
  have hL2_le : 4096 * L ^ 2 ≤ mr := by
    let u : ℝ := mr ^ ((1 : ℝ) / 12)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hm_pos _
    have hu12 : u ^ 12 = mr := by
      dsimp [u]; rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; norm_num
    have hu_ge : (316 / 100 : ℝ) ≤ u := by
      by_contra h
      have hlt := pow_lt_pow_left₀ (not_le.mp h) hu_pos.le (by decide : 12 ≠ 0)
      have hpow : (316 / 100 : ℝ) ^ 12 < 10 ^ 6 := by norm_num
      linarith [hu12]
    have hL_le_u : L ≤ 12 * u / Real.exp 1 := by
      have h1 : Real.log (u / Real.exp 1) ≤ u / Real.exp 1 - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu_pos (Real.exp_pos 1))
      rw [Real.log_div hu_pos.ne' (Real.exp_pos 1).ne', Real.log_exp] at h1
      have h1' : Real.log u ≤ u / Real.exp 1 := by linarith
      have h2 : L = 12 * Real.log u := by
        rw [hL_eq, ← hu12, Real.log_pow]; norm_num
      rw [h2, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1' (by norm_num)
    have he_gt : (271 / 100 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hL_le_5u : L ≤ (45 / 10 : ℝ) * u := by
      have hdiv : 12 * u / Real.exp 1 ≤ 12 * u / (271 / 100 : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) he_gt.le
      linarith
    have hu10 : (82944 : ℝ) ≤ u ^ 10 := by
      calc (82944 : ℝ) ≤ (316 / 100 : ℝ) ^ 10 := by norm_num
        _ ≤ u ^ 10 := pow_le_pow_left₀ (by norm_num) hu_ge 10
    calc 4096 * L ^ 2 ≤ 4096 * ((45 / 10 : ℝ) * u) ^ 2 := by nlinarith
      _ = 82944 * u ^ 2 := by ring
      _ ≤ u ^ 10 * u ^ 2 := mul_le_mul_of_nonneg_right hu10 (by positivity)
      _ = mr := by rw [← pow_add, hu12]
  have hx0_sq_le : x0 ^ 2 ≤ mr := by
    have hcube_le : (x0 ^ 2) ^ 3 ≤ mr ^ 3 := by
      rw [show (x0 ^ 2) ^ 3 = (x0 ^ 3) ^ 2 by ring, hx0_cube,
          show (64 * mr * L) ^ 2 = (4096 * L ^ 2) * mr ^ 2 by ring]
      nlinarith
    by_contra h
    have hlt := pow_lt_pow_left₀ (not_le.mp h) hm_pos.le (by decide : 3 ≠ 0)
    linarith
  let μ : ℝ := w * br ^ 3 / (mr * 6)
  have hμ_ge : (999 / 6000 : ℝ) * (br ^ 3 / mr) ≤ μ := by
    calc (999 / 6000 : ℝ) * (br ^ 3 / mr)
        = (999 / 1000 : ℝ) * br ^ 3 / (mr * 6) := by ring
      _ ≤ w * br ^ 3 / (mr * 6) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw_ge (by positivity)) (by positivity)
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ_ge
  have hsimp_μ : μ ^ 2 / (2 * (μ + μ * ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) =
      μ / (2 * (1 + ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) := by
    field_simp [hμ_pos.ne']
  change μ ^ 2 / (2 * (μ + μ * ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) ≤ _ at hmaster
  rw [hsimp_μ] at hmaster
  have hE_lb : (999 / 12000 : ℝ) * (64 * L / (251 / 100 : ℝ)) ≤
      μ / (2 * (1 + ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) := by
    calc (999 / 12000 : ℝ) * (64 * L / (251 / 100 : ℝ))
        = (999 / 12000 : ℝ) * (x0 ^ 3 / (mr + (151 / 100 : ℝ) * mr)) := by
            rw [hx0_cube]; field_simp [hm_pos.ne']; ring
      _ ≤ (999 / 12000 : ℝ) * (x0 ^ 3 / (mr + (151 / 100 : ℝ) * x0 ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) (by norm_num)
      _ ≤ (999 / 12000 : ℝ) * (br ^ 3 / (mr + (151 / 100 : ℝ) * br ^ 2)) :=
            mul_le_mul_of_nonneg_left hrat_mono (by norm_num)
      _ = ((999 / 6000 : ℝ) * (br ^ 3 / mr)) / (2 * (1 + (151 / 100 : ℝ) * br ^ 2 / mr)) := by
            field_simp [hm_pos.ne']; ring
      _ ≤ μ / (2 * (1 + ((3 * br ^ 2) / (2 * mr) + (3 * br) / mr))) :=
            div_le_div₀ hμ_pos.le hμ_ge (by positivity) (by linarith)
  linarith

private lemma polylog_real_contradiction {ℓ : ℕ} {mr br L w d_ratio : ℝ}
    (hℓ4 : 4 ≤ ℓ) (hm_r : (60 : ℝ) ≤ mr) (hL_eq : L = Real.log mr) (hL_ge : (4 : ℝ) ≤ L)
    (hℓ_ge_L : L ≤ (ℓ : ℝ)) (hb : 24 * (ℓ : ℝ) ^ 2 * L ≤ br) (hw_ge : (1 / 2 : ℝ) ≤ w)
    (hd_eq : d_ratio = (1 / mr) * ∑ j ∈ Finset.Ico 1 ℓ,
        (ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ))
    (hmaster : (w * br ^ ℓ / (mr * (ℓ.factorial : ℝ))) ^ 2 /
        (2 * (w * br ^ ℓ / (mr * (ℓ.factorial : ℝ)) +
          (w * br ^ ℓ / (mr * (ℓ.factorial : ℝ))) * d_ratio)) ≤
        Real.log (2 * mr * (mr + 1))) : False := by
  have hm_pos : (0 : ℝ) < mr := by linarith
  have hL_pos : (0 : ℝ) < L := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hbr_pos : (0 : ℝ) < br := lt_of_lt_of_le (by positivity) hb
  have hfact_le : ∀ s : ℕ, s.factorial ≤ s ^ s := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.factorial_succ, pow_succ]
      calc (s + 1) * s.factorial
          ≤ (s + 1) * s ^ s := Nat.mul_le_mul_left (s + 1) ih
        _ ≤ (s + 1) * (s + 1) ^ s := Nat.mul_le_mul_left (s + 1) (Nat.pow_le_pow_left (by omega) s)
        _ = (s + 1) ^ s * (s + 1) := mul_comm _ _
  let μ : ℝ := w * br ^ ℓ / (mr * (ℓ.factorial : ℝ))
  have hμ0_lb : 12 * L ≤ μ := by
    have hbr_ge : 24 * (ℓ : ℝ) * L ≤ br / (ℓ : ℝ) := by
      rw [le_div_iff₀ hℓ_pos]; nlinarith
    have hexp_ge : mr ^ 3 ≤ (24 * (ℓ : ℝ) * L) ^ ℓ := by
      have hbase : Real.exp 3 ≤ 24 * (ℓ : ℝ) * L := by
        have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        have hp : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hp]
        have h3 : (Real.exp 1) ^ 3 ≤ 27 := by
          calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 3
            _ = 27 := by norm_num
        have hℓ4r : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
        nlinarith
      calc mr ^ 3 = (Real.exp L) ^ 3 := by rw [hL_eq, Real.exp_log hm_pos]
        _ = Real.exp (3 * L) := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ Real.exp (3 * (ℓ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp 3) ^ ℓ := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ (24 * (ℓ : ℝ) * L) ^ ℓ := pow_le_pow_left₀ (Real.exp_pos 3).le hbase ℓ
    have hμ_raw : mr ^ 2 / 2 ≤ μ := by
      have hfl : (ℓ.factorial : ℝ) ≤ (ℓ : ℝ) ^ ℓ := by exact_mod_cast hfact_le ℓ
      calc mr ^ 2 / 2
          = (1 / 2 : ℝ) * mr ^ 3 / mr := by field_simp [hm_pos.ne']
        _ ≤ (1 / 2 : ℝ) * (24 * (ℓ : ℝ) * L) ^ ℓ / mr :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge (by norm_num)) hm_pos.le
        _ ≤ (1 / 2 : ℝ) * (br / (ℓ : ℝ)) ^ ℓ / mr :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hbr_ge ℓ) (by norm_num)) hm_pos.le
        _ = (1 / 2 : ℝ) * br ^ ℓ / (mr * (ℓ : ℝ) ^ ℓ) := by rw [div_pow]; field_simp [hm_pos.ne']
        _ ≤ w * br ^ ℓ / (mr * (ℓ.factorial : ℝ)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right hw_ge (by positivity))
              (by positivity)
              (mul_le_mul_of_nonneg_left hfl hm_pos.le)
    have h12L : 12 * L ≤ mr ^ 2 / 2 := by
      have : L ≤ mr := by rw [hL_eq]; exact (Real.log_le_sub_one_of_pos hm_pos).trans (by linarith)
      nlinarith
    exact h12L.trans hμ_raw
  have hμ_pos : 0 < μ := lt_of_lt_of_le (by positivity) hμ0_lb
  have hd_nn : 0 ≤ d_ratio := by
    rw [hd_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  have hd_over_μ : d_ratio / μ ≤ 1 / (10 * L) := by
    let q_val : ℝ := (ℓ : ℝ) ^ 2 / br
    have hq_nn : 0 ≤ q_val := by positivity
    have hq_le : q_val ≤ 1 / (24 * L) := by
      dsimp [q_val]; rw [div_le_div_iff₀ hbr_pos (by positivity)]; linarith
    have hq_le_96 : q_val ≤ 1 / 96 := hq_le.trans (by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
    have hterm : ∀ j ∈ Finset.Ico 1 ℓ,
        ((ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)) /
          (br ^ ℓ / (2 * (ℓ.factorial : ℝ))) ≤ 2 * q_val ^ j := by
      intro j hj
      have hjl : j < ℓ := (mem_Ico.mp hj).2
      have hdesc : (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) ≤ (ℓ : ℝ) ^ j := by
        have hd_nat : ℓ.descFactorial j ≤ ℓ ^ j := Nat.descFactorial_le_pow ℓ j
        have hd_eq : ℓ.descFactorial j = ℓ.factorial / (ℓ - j).factorial :=
          Nat.descFactorial_eq_div (by omega)
        have hcast : ((ℓ.factorial / (ℓ - j).factorial : ℕ) : ℝ) =
            (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) :=
          Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)
        rw [← hcast, ← hd_eq]; exact_mod_cast hd_nat
      have hch_le : (ℓ.choose j : ℝ) ≤ (ℓ : ℝ) ^ j := by
        have hch_nat : ℓ.choose j ≤ ℓ.descFactorial j := by
          have := Nat.descFactorial_eq_factorial_mul_choose ℓ j
          have hf_pos : 1 ≤ j.factorial := Nat.factorial_pos j
          nlinarith
        exact_mod_cast hch_nat.trans (Nat.descFactorial_le_pow ℓ j)
      have hpow_split : br ^ ℓ = br ^ (ℓ - j) * br ^ j := by
        rw [← pow_add, show ℓ - j + j = ℓ by omega]
      have hrew : ((ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)) /
            (br ^ ℓ / (2 * (ℓ.factorial : ℝ))) =
          2 * (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j := by
        rw [hpow_split]
        have h1 : (0 : ℝ) < ((ℓ - j).factorial : ℝ) := by positivity
        have h2 : (0 : ℝ) < (ℓ.factorial : ℝ) := by positivity
        have h3 : (0 : ℝ) < br ^ (ℓ - j) := by positivity
        have h4 : (0 : ℝ) < br ^ j := by positivity
        field_simp [h1.ne', h2.ne', h3.ne', h4.ne']
      rw [hrew]
      have hprod : 2 * (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) ≤
          2 * ((ℓ : ℝ) ^ j * (ℓ : ℝ) ^ j) := by
        have hm := mul_le_mul hch_le hdesc (by positivity) (by positivity)
        linarith
      calc 2 * (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j
          ≤ 2 * ((ℓ : ℝ) ^ j * (ℓ : ℝ) ^ j) / br ^ j :=
            div_le_div_of_nonneg_right hprod (by positivity)
        _ = 2 * q_val ^ j := by
            dsimp [q_val]; rw [div_pow, show (ℓ : ℝ) ^ 2 = (ℓ : ℝ) * (ℓ : ℝ) by ring, mul_pow]; ring
    have hμ_base : br ^ ℓ / (2 * mr * (ℓ.factorial : ℝ)) ≤ μ := by
      calc br ^ ℓ / (2 * mr * (ℓ.factorial : ℝ))
          = (1 / 2 : ℝ) * br ^ ℓ / (mr * (ℓ.factorial : ℝ)) := by ring
        _ ≤ μ := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw_ge (by positivity)) (by positivity)
    have hgeom : ∑ j ∈ Finset.Ico 1 ℓ, q_val ^ j ≤ (6 / 5 : ℝ) * q_val := by
      have hsub : ∑ j ∈ Finset.Ico 1 ℓ, q_val ^ j = q_val * ∑ i ∈ Finset.range (ℓ - 1), q_val ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j - 1)
          (fun j hj => mem_range.mpr (by have := mem_Ico.mp hj; omega))
          (fun j₁ hj₁ j₂ hj₂ h => by have := mem_Ico.mp hj₁; have := mem_Ico.mp hj₂; omega)
          (fun i hi => ⟨i + 1, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, by omega⟩)
          (fun j hj => by
            have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
            change q_val ^ j = q_val * q_val ^ (j - 1)
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm])
      rw [hsub]
      have hgs : ∑ i ∈ Finset.range (ℓ - 1), q_val ^ i ≤ 6 / 5 := by
        have hsum_id : (1 - q_val) * ∑ i ∈ Finset.range (ℓ - 1), q_val ^ i = 1 - q_val ^ (ℓ - 1) := by
          have := geom_sum_mul q_val (ℓ - 1)
          linarith
        have hnn : 0 ≤ q_val ^ (ℓ - 1) := by positivity
        nlinarith
      calc q_val * ∑ i ∈ Finset.range (ℓ - 1), q_val ^ i
          ≤ q_val * (6 / 5) := mul_le_mul_of_nonneg_left hgs hq_nn
        _ = (6 / 5 : ℝ) * q_val := mul_comm _ _
    have hd_nn : 0 ≤ d_ratio := by
      rw [hd_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
    calc d_ratio / μ
        ≤ d_ratio / (br ^ ℓ / (2 * mr * (ℓ.factorial : ℝ))) :=
          div_le_div_of_nonneg_left hd_nn (by positivity) hμ_base
      _ = ∑ j ∈ Finset.Ico 1 ℓ,
            ((ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)) /
              (br ^ ℓ / (2 * (ℓ.factorial : ℝ))) := by
          rw [hd_eq]
          have h1 : (1 / mr) * (∑ j ∈ Finset.Ico 1 ℓ,
              (ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)) /
              (br ^ ℓ / (2 * mr * (ℓ.factorial : ℝ))) =
            (∑ j ∈ Finset.Ico 1 ℓ,
              (ℓ.choose j : ℝ) * br ^ (ℓ - j) / ((ℓ - j).factorial : ℝ)) /
              (br ^ ℓ / (2 * (ℓ.factorial : ℝ))) := by
            field_simp [hm_pos.ne']
          rw [h1, Finset.sum_div]
      _ ≤ ∑ j ∈ Finset.Ico 1 ℓ, 2 * q_val ^ j := Finset.sum_le_sum hterm
      _ = 2 * ∑ j ∈ Finset.Ico 1 ℓ, q_val ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ (12 / 5 : ℝ) * q_val := by linarith
      _ ≤ (12 / 5 : ℝ) * (1 / (24 * L)) := by linarith
      _ = 1 / (10 * L) := by field_simp [hL_pos.ne']; ring
  have hlog_ub : Real.log (2 * mr * (mr + 1)) ≤ 2 * L + 2 := by
    have hle : 2 * mr * (mr + 1) ≤ Real.exp 2 * mr ^ 2 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith
      nlinarith
    calc Real.log (2 * mr * (mr + 1))
        ≤ Real.log (Real.exp 2 * mr ^ 2) := Real.log_le_log (by positivity) hle
      _ = Real.log (Real.exp 2) + Real.log (mr ^ 2) :=
          Real.log_mul (Real.exp_pos 2).ne' (by positivity)
      _ = 2 + 2 * L := by rw [Real.log_exp, Real.log_pow, hL_eq]; norm_num
      _ = 2 * L + 2 := by ring
  have hinv_μ : 1 / μ ≤ 1 / (12 * L) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hL_pos) hμ0_lb
  change μ ^ 2 / (2 * (μ + μ * d_ratio)) ≤ _ at hmaster
  have hE_eq : μ ^ 2 / (2 * (μ + μ * d_ratio)) = 1 / (2 * (1 / μ + d_ratio / μ)) := by
    field_simp [hμ_pos.ne']
  rw [hE_eq] at hmaster
  have hE_gt : 2 * L + 2 < 1 / (2 * (1 / μ + d_ratio / μ)) := by
    have hsum_le : 2 * (1 / μ + d_ratio / μ) ≤ 2 * (1 / (12 * L) + 1 / (10 * L)) := by linarith
    have hfrac_ge : 1 / (2 * (1 / (12 * L) + 1 / (10 * L))) ≤ 1 / (2 * (1 / μ + d_ratio / μ)) :=
      div_le_div_of_nonneg_left (by norm_num)
        (mul_pos (by norm_num) (add_pos_of_pos_of_nonneg (div_pos (by norm_num) hμ_pos) (div_nonneg hd_nn hμ_pos.le)))
        hsum_le
    have hsimp_c : 1 / (2 * (1 / (12 * L) + 1 / (10 * L))) = (30 / 11 : ℝ) * L := by
      field_simp [hL_pos.ne']; ring
    linarith
  linarith

/-- **Headline Theorem 1 — Cube-Root Cycle Slack Law (`ℓ = 3`):**
For ALL `k, m, t : ℕ` with `10^6 ≤ m`, `5 ≤ k`, `k ≤ m + 3`,
`64 * m * ln m ≤ (m - k + 3)^3`, and `18 * m^2 ≤ t`, every balanced `m`-coloring
of `K_{mt+1}` contains a rainbow `C_k`!
*(i.e., `m₀(C_k) ≤ k + 4 * (k ln k)^(1/3)` — zero spectral theory, zero citations!)* -/
theorem hasRainbow_Ck_cubeRoot_slack {k m t : ℕ} (hm : 10 ^ 6 ≤ m) (hk : 5 ≤ k)
    (hkm : k ≤ m + 3) (hb : 64 * (m : ℝ) * Real.log (m : ℝ) ≤ ((m - (k - 3) : ℕ) : ℝ) ^ 3)
    (ht : 18 * m ^ 2 ≤ t) (c : BalancedColoring (m * t + 1) m t) :
    HasRainbow c (graphCycle k) := by
  by_contra hno
  have ht' : 2 * ((k - 3) ^ 2 + (3 - 1) * (k - 3 - 1) * m) ≤ t := by
    have h1 : k - 3 ≤ m := by omega
    have h2 : k - 3 - 1 ≤ m := by omega
    have h3 : (k - 3) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (3 - 1) * (k - 3 - 1) * m ≤ 2 * m ^ 2 := by
      have h2m : (3 - 1) * (k - 3 - 1) ≤ 2 * m := Nat.mul_le_mul_left 2 h2
      calc (3 - 1) * (k - 3 - 1) * m ≤ 2 * m * m := Nat.mul_le_mul_right m h2m
        _ = 2 * m ^ 2 := by ring
    nlinarith
  have hm_r : (10 ^ 6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ t)
  have hw_ge : (999 / 1000 : ℝ) ≤ 1 - (3 : ℝ) ^ 2 / (m : ℝ) - (3 : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by
    have h1 : (3 : ℝ) ^ 2 / (m : ℝ) ≤ (3 : ℝ) ^ 2 / (10 ^ 6 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 10 ^ 6) hm_r
    have h2 : (3 : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) ≤ (3 : ℝ) ^ 2 / (10 ^ 6 : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num : (0 : ℝ) < 10 ^ 6) (by nlinarith)
    norm_num at h1 h2 ⊢
    linarith
  have hw_pos : (0 : ℝ) < 1 - (3 : ℝ) ^ 2 / (m : ℝ) - (3 : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by linarith
  have hL_ge : (13 : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp 13 < (10 ^ 6 : ℝ) := by
      have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 13 = (Real.exp 1) ^ 13 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      calc (Real.exp 1) ^ 13 ≤ (2719 / 1000 : ℝ) ^ 13 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 13
        _ < 10 ^ 6 := by norm_num
    exact le_of_lt ((Real.lt_log_iff_exp_lt hm_pos).mpr (lt_of_lt_of_le h1 hm_r))
  have hmaster := cycle_janson_master_bound c rfl (by omega : 3 ≤ 3) (by omega : 2 ≤ k - 3) hkm ht' hno hw_pos
  dsimp only at hmaster
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.sum_pair (by decide)] at hmaster
  have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  have hd_eq : (1 / (m : ℝ)) * ((Nat.choose 3 1 : ℝ) * ((m - (k - 3) : ℕ) : ℝ) ^ (3 - 1) / ((3 - 1).factorial : ℝ) +
      (Nat.choose 3 2 : ℝ) * ((m - (k - 3) : ℕ) : ℝ) ^ (3 - 2) / ((3 - 2).factorial : ℝ)) =
      (3 * ((m - (k - 3) : ℕ) : ℝ) ^ 2) / (2 * (m : ℝ)) + (3 * ((m - (k - 3) : ℕ) : ℝ)) / (m : ℝ) := by
    norm_num [Nat.choose, Nat.factorial]; ring
  rw [hfact3, hd_eq] at hmaster
  exact cubeRoot_real_contradiction hm_r rfl hL_ge (Nat.cast_nonneg _) hb hw_ge hmaster

/-- **Headline Theorem 2 — Polylogarithmic Cycle Slack Law (`m₀(C_k) ≤ k + O((ln k)³)`!):**
For ALL `k, m, t : ℕ` with `60 ≤ m`, `ℓ := Nat.ceil (Real.log m)`, `ℓ + 1 < k`, `k ≤ m + ℓ`,
`24 * ℓ^2 * ln m ≤ m - k + ℓ`, and `6 * ℓ * m^2 ≤ t`, every balanced `m`-coloring
of `K_{mt+1}` contains a rainbow `C_k`!
*(Zero spectral theory. Zero external citations. Zero Stirling. Pure-kernel Lean 4.33.1!)* -/
theorem hasRainbow_Ck_polylog_slack {k m t : ℕ} (hm : 60 ≤ m)
    (hk_gt : Nat.ceil (Real.log (m : ℝ)) + 1 < k)
    (hkm : k ≤ m + Nat.ceil (Real.log (m : ℝ)))
    (hb : 24 * (Nat.ceil (Real.log (m : ℝ)) : ℝ) ^ 2 * Real.log (m : ℝ) ≤
      ((m - (k - Nat.ceil (Real.log (m : ℝ))) : ℕ) : ℝ))
    (ht : 6 * Nat.ceil (Real.log (m : ℝ)) * m ^ 2 ≤ t)
    (c : BalancedColoring (m * t + 1) m t) :
    HasRainbow c (graphCycle k) := by
  let ℓ : ℕ := Nat.ceil (Real.log (m : ℝ))
  have hm_r : (60 : ℝ) ≤ (m : ℝ) := Nat.ofNat_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hL_ge : (4 : ℝ) ≤ Real.log (m : ℝ) := by
    have h1 : Real.exp 4 < (60 : ℝ) := by
      have he : Real.exp 1 < 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hpow]
      calc (Real.exp 1) ^ 4 ≤ (2719 / 1000 : ℝ) ^ 4 := pow_le_pow_left₀ (Real.exp_pos 1).le he.le 4
        _ < 60 := by norm_num
    exact le_of_lt ((Real.lt_log_iff_exp_lt hm_pos).mpr (lt_of_lt_of_le h1 hm_r))
  have hℓ_ge_L : Real.log (m : ℝ) ≤ (ℓ : ℝ) := Nat.le_ceil _
  have hℓ_ge_4 : 4 ≤ ℓ := by
    have : (4 : ℝ) ≤ (ℓ : ℝ) := hL_ge.trans hℓ_ge_L
    exact_mod_cast this
  by_contra hno
  have hr_ge_2 : 2 ≤ k - ℓ := by omega
  have ht' : 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m) ≤ t := by
    have h1 : k - ℓ ≤ m := by omega
    have h2 : k - ℓ - 1 ≤ m := by omega
    have h3 : (k - ℓ) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (ℓ - 1) * (k - ℓ - 1) * m ≤ (ℓ - 1) * m ^ 2 := by
      calc (ℓ - 1) * (k - ℓ - 1) * m
          ≤ (ℓ - 1) * m * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (ℓ - 1) h2)
        _ = (ℓ - 1) * m ^ 2 := by ring
    calc 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m)
        ≤ 2 * (m ^ 2 + (ℓ - 1) * m ^ 2) := Nat.mul_le_mul_left 2 (Nat.add_le_add h3 h4)
      _ = 2 * ℓ * m ^ 2 := by
          have : 1 + (ℓ - 1) = ℓ := by omega
          calc 2 * (m ^ 2 + (ℓ - 1) * m ^ 2) = 2 * (1 + (ℓ - 1)) * m ^ 2 := by ring
            _ = 2 * ℓ * m ^ 2 := by rw [this]
      _ ≤ 6 * ℓ * m ^ 2 := by nlinarith
      _ ≤ t := ht
  have hbr_le_m : ((m - (k - ℓ) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m (k - ℓ))
  have hm_ge_b : 24 * (ℓ : ℝ) ^ 2 * Real.log (m : ℝ) ≤ (m : ℝ) := hb.trans hbr_le_m
  have ht_r : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by nlinarith : 1 ≤ t)
  have hw_ge : (1 / 2 : ℝ) ≤ 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by
    have h1 : (ℓ : ℝ) ^ 2 / (m : ℝ) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num)]; nlinarith
    have h2 : (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (mul_pos hm_pos (by linarith)) (by norm_num)]; nlinarith
    linarith
  have hw_pos : (0 : ℝ) < 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by linarith
  have hmaster := cycle_janson_master_bound c rfl (by omega : 3 ≤ ℓ) hr_ge_2 hkm ht' hno hw_pos
  dsimp only at hmaster
  exact polylog_real_contradiction hℓ_ge_4 hm_r rfl hL_ge hℓ_ge_L hb hw_ge rfl hmaster

/-- `HasBalancedRainbowPropertyAt` wrapper for the Cube-Root Cycle Slack Law. -/
theorem hasBalancedRainbowPropertyAt_Ck_cubeRoot_slack {k m : ℕ} (hm : 10 ^ 6 ≤ m) (hk : 5 ≤ k)
    (hkm : k ≤ m + 3) (hb : 64 * (m : ℝ) * Real.log (m : ℝ) ≤ ((m - (k - 3) : ℕ) : ℝ) ^ 3) :
    HasBalancedRainbowPropertyAt (graphCycle k) m :=
  ⟨18 * m ^ 2, fun _ ht c => hasRainbow_Ck_cubeRoot_slack hm hk hkm hb ht c⟩

/-- `HasBalancedRainbowPropertyAt` wrapper for the Polylogarithmic Cycle Slack Law. -/
theorem hasBalancedRainbowPropertyAt_Ck_polylog_slack {k m : ℕ} (hm : 60 ≤ m)
    (hk_gt : Nat.ceil (Real.log (m : ℝ)) + 1 < k)
    (hkm : k ≤ m + Nat.ceil (Real.log (m : ℝ)))
    (hb : 24 * (Nat.ceil (Real.log (m : ℝ)) : ℝ) ^ 2 * Real.log (m : ℝ) ≤
      ((m - (k - Nat.ceil (Real.log (m : ℝ))) : ℕ) : ℝ)) :
    HasBalancedRainbowPropertyAt (graphCycle k) m :=
  ⟨6 * Nat.ceil (Real.log (m : ℝ)) * m ^ 2,
    fun _ ht c => hasRainbow_Ck_polylog_slack hm hk_gt hkm hb ht c⟩

/-- Direct `FormalConjectures` bridge for the Cube-Root Cycle Slack Law. -/
theorem fc_hasRainbow_Ck_cubeRoot_slack {k m t : ℕ} (hm : 10 ^ 6 ≤ m) (hk : 5 ≤ k)
    (hkm : k ≤ m + 3) (hb : 64 * (m : ℝ) * Real.log (m : ℝ) ≤ ((m - (k - 3) : ℕ) : ℝ) ^ 3)
    (ht : 18 * m ^ 2 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphCycle k).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) rfl C hbal (graphCycle k)).mp
    (hasRainbow_Ck_cubeRoot_slack hm hk hkm hb ht (balancedColoringOfFC (by omega) rfl C hbal))

/-- Direct `FormalConjectures` bridge for the Polylogarithmic Cycle Slack Law. -/
theorem fc_hasRainbow_Ck_polylog_slack {k m t : ℕ} (hm : 60 ≤ m)
    (hk_gt : Nat.ceil (Real.log (m : ℝ)) + 1 < k)
    (hkm : k ≤ m + Nat.ceil (Real.log (m : ℝ)))
    (hb : 24 * (Nat.ceil (Real.log (m : ℝ)) : ℝ) ^ 2 * Real.log (m : ℝ) ≤
      ((m - (k - Nat.ceil (Real.log (m : ℝ))) : ℕ) : ℝ))
    (ht : 6 * Nat.ceil (Real.log (m : ℝ)) * m ^ 2 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphCycle k).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) rfl C hbal (graphCycle k)).mp
    (hasRainbow_Ck_polylog_slack hm hk_gt hkm hb ht (balancedColoringOfFC (by omega) rfl C hbal))

end Erdos811.CycleJanson
