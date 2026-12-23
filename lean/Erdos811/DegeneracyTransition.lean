import Erdos811.Core
import Erdos811.Negative
import Erdos811.TheoryOf811
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Degeneracy Phase Transition for Erdős Problem #811 (Pure-Kernel Lean 4.33.1)

Standalone pure-kernel `Erdos811` module, zero `sorry`, zero `native_decide`,
zero `maxHeartbeats`, zero `maxRecDepth`, zero custom axioms.
Reuses `Erdos811.TheoryOf811.{f2XorColoring, graphKab, graphKabContract,
not_hasBalancedRainbowProperty_of_Kab_base, not_hasBalancedRainbowProperty_Kaa_ge_12}` (read-only).

## Main Results
1. **Degeneracy `d = 2` (`F_p^2` determinant-fiber cherry-matching theorem):**
   - `not_hasBalancedRainbowProperty_K2_fp2` (`∀ p ≥ 5` prime, `K_{2, (p^2-1)/4}` fails)
   - `not_hasBalancedRainbowProperty_K2_6` (smallest planar, treewidth-2, 2-degenerate counterexample at `m = 12`)
2. **Degeneracy `d = 3` (`F_2^{2j}` XOR coset-packing theorem):**
   - `not_hasBalancedRainbowProperty_K3_f2d` (`∀ j ≥ 2`, `K_{3, (2^{2j}-1)/3}` fails)
   - `not_hasBalancedRainbowProperty_K3_5` (`m = 15`, `v = 8`, degeneracy 3)
3. **Degeneracy `d = 4` (`F_3^{2j}` subspace coset-packing theorem):**
   - `not_hasBalancedRainbowProperty_K4_f3d` (`∀ j ≥ 2`, `K_{4, (3^{2j}-1)/8}` fails)
   - `not_hasBalancedRainbowProperty_K4_10` (`m = 40`, `v = 14`, degeneracy 4)
4. **Polygon 1-Factorization Random `r`-Partition Engine (`N = rm + 1` even, `r` odd):**
   - `exists_rainbow_free_oneFac_two_of_bound`
   - `not_hasBalancedRainbowProperty_K5b_odd` (`∀ b ≥ 67` odd, `K_{5, b}` fails; degeneracy 5!)
   - `not_hasBalancedRainbowProperty_K11_11` (`r = 3, M = 363, N = 364`)
   - `not_hasBalancedRainbowProperty_Kaa_ge_11` (sharpens `K_{a,a}` from `a ≥ 12` to `a ≥ 11`!)
-/

namespace Erdos811.DegeneracyTransition

open Finset SimpleGraph Erdos811 Erdos811.TheoryOf811

/-! ### Section 0: Shared Helpers (BalancedColoring transport & `Finset.card` fiber sum) -/

/-- Transport a `BalancedColoring` along bijections on vertices and colors. -/
private def transportColoring {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {n m t : ℕ} (eV : Fin n ≃ α) (eC : β ≃ Fin m)
    (col : α → α → β)
    (hsym : ∀ u v, col u v = col v u)
    (hdeg : ∀ u (b : β), (Finset.univ.filter (fun v : α => v ≠ u ∧ col u v = b)).card = t) :
    BalancedColoring n m t where
  color u v := eC (col (eV u) (eV v))
  symm u v := congrArg eC (hsym (eV u) (eV v))
  deg_eq u c := by
    let b := eC.symm c
    have hbij : (Finset.univ.filter (fun v : Fin n => v ≠ u ∧ eC (col (eV u) (eV v)) = c)).card =
        (Finset.univ.filter (fun v' : α => v' ≠ eV u ∧ col (eV u) v' = b)).card := by
      refine Finset.card_bij (fun v _ => eV v) ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        refine ⟨fun h => hv.1 (eV.injective h), ?_⟩
        apply eC.injective; simpa [b] using hv.2
      · intro v₁ _ v₂ _ h; exact eV.injective h
      · intro v' hv'
        refine ⟨eV.symm v', ?_, eV.apply_symm_apply v'⟩
        simp only [mem_filter, mem_univ, true_and] at hv' ⊢
        refine ⟨fun h => hv'.1 (by simpa using congrArg eV h), ?_⟩
        simpa [b] using congrArg eC hv'.2
    rw [hbij, hdeg (eV u) b]

/-- Pull back a rainbow embedding along vertex bijection `eV` and color bijection `eC`. -/
private lemma hasRainbow_transport_iff {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    {n m t k : ℕ} (eV : Fin n ≃ α) (eC : β ≃ Fin m)
    (col : α → α → β)
    (hsym : ∀ u v, col u v = col v u)
    (hdeg : ∀ u (b : β), (Finset.univ.filter (fun v : α => v ≠ u ∧ col u v = b)).card = t)
    (H : SimpleGraph (Fin k)) :
    HasRainbow (transportColoring eV eC col hsym hdeg) H ↔
      ∃ f : Fin k ↪ α, ∀ ⦃u₁ v₁ u₂ v₂ : Fin k⦄, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        col (f u₁) (f v₁) = col (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f.trans eV.toEmbedding, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
    exact hf h1 h2 (congrArg eC hc)
  · rintro ⟨g, hg⟩
    refine ⟨g.trans eV.symm.toEmbedding, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
    have hc' : col (g u₁) (g v₁) = col (g u₂) (g v₂) := by
      have := eC.injective hc
      simpa [transportColoring] using this
    exact hg h1 h2 hc'

/-- Helper: if `S` is covered by `f : α → β`, then `S.card = ∑ b, (S.filter (f · = b)).card`. -/
private lemma card_eq_sum_fiber {α β : Type*} [DecidableEq α] [DecidableEq β] (S : Finset α)
    (T : Finset β) (f : α → β) (hf : ∀ x ∈ S, f x ∈ T) :
    S.card = ∑ b ∈ T, (S.filter (fun x => f x = b)).card := by
  rw [← Finset.card_biUnion]
  · congr 1; ext x
    simp only [mem_biUnion, mem_filter]
    constructor
    · intro hx; exact ⟨f x, hf x hx, hx, rfl⟩
    · rintro ⟨_, _, hx, _⟩; exact hx
  · intro b₁ _ b₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [mem_filter] at hx1 hx2
    exact hne (hx1.2.symm.trans hx2.2)

/-- Helper: if `S` of size `2 * k` is partitioned into pairs `{a i, b i}` with `f (a i) = f (b i)`,
then `k ≤ ∑ c ∈ T, (S.filter (f · = c)).card / 2`. -/
private lemma card_pairs_le_sum_fiber_div2 {α β ι : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (I : Finset ι) (T : Finset β) (a b : ι → α) (f : α → β)
    (h_ne : ∀ i ∈ I, a i ≠ b i)
    (h_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      a i ≠ a j ∧ a i ≠ b j ∧ b i ≠ a j ∧ b i ≠ b j)
    (h_same : ∀ i ∈ I, f (a i) = f (b i))
    (h_mem : ∀ i ∈ I, f (a i) ∈ T)
    (U : Finset α)
    (hU : ∀ i ∈ I, a i ∈ U ∧ b i ∈ U) :
    I.card ≤ ∑ c ∈ T, (U.filter (fun x => f x = c)).card / 2 := by
  have hle : ∀ c ∈ T, (I.filter (fun i => f (a i) = c)).card ≤
      (U.filter (fun x => f x = c)).card / 2 := by
    intro c _
    have hmul : 2 * (I.filter (fun i => f (a i) = c)).card ≤
        (U.filter (fun x => f x = c)).card := by
      let A := (I.filter (fun i => f (a i) = c)).image a
      let B := (I.filter (fun i => f (a i) = c)).image b
      have hA_card : A.card = (I.filter (fun i => f (a i) = c)).card :=
        Finset.card_image_of_injOn fun i hi j hj heq => by
          by_contra hne
          exact (h_disj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne).1 heq
      have hB_card : B.card = (I.filter (fun i => f (a i) = c)).card :=
        Finset.card_image_of_injOn fun i hi j hj heq => by
          by_contra hne
          exact (h_disj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hne).2.2.2 heq
      have hAB_disj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro x hxA hxB
        rcases mem_image.mp hxA with ⟨i, hi, rfl⟩
        rcases mem_image.mp hxB with ⟨j, hj, heq⟩
        by_cases hij : i = j
        · subst hij; exact h_ne i (mem_filter.mp hi).1 heq.symm
        · exact (h_disj i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 hij).2.1 heq.symm
      have hsub : A ∪ B ⊆ U.filter (fun x => f x = c) := by
        intro x hx
        rcases mem_union.mp hx with hxA | hxB
        · rcases mem_image.mp hxA with ⟨i, hi, rfl⟩
          exact mem_filter.mpr ⟨(hU i (mem_filter.mp hi).1).1, (mem_filter.mp hi).2⟩
        · rcases mem_image.mp hxB with ⟨i, hi, rfl⟩
          exact mem_filter.mpr ⟨(hU i (mem_filter.mp hi).1).2,
            (h_same i (mem_filter.mp hi).1).symm.trans (mem_filter.mp hi).2⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hAB_disj, hA_card, hB_card] at hcard
      omega
    omega
  calc I.card = ∑ c ∈ T, (I.filter (fun i => f (a i) = c)).card :=
        card_eq_sum_fiber I T (fun i => f (a i)) h_mem
    _ ≤ ∑ c ∈ T, (U.filter (fun x => f x = c)).card / 2 := Finset.sum_le_sum hle

/-! ### Section 1: Degeneracy `d = 2` — `𝔽_p^2` Determinant-Fiber Theorem (`K_{2, (p^2-1)/4}`) -/

section Degeneracy2

/-- Positive half-space predicate on `ZMod p × ZMod p` picking one representative per `±v` pair. -/
private def inHalf2 (p : ℕ) (z : ZMod p × ZMod p) : Bool :=
  (0 < z.1.val && 2 * z.1.val < p) || (z.1.val == 0 && 0 < z.2.val && 2 * z.2.val < p)

private lemma zmod_neg_val_eq {p : ℕ} (hp : 0 < p) (x : ZMod p) (hx : x.val ≠ 0) :
    (-x).val = p - x.val := by
  have : NeZero p := ⟨by omega⟩
  have hlt : x.val < p := ZMod.val_lt x
  have h : (-x).val = (p - x.val) % p := by
    rw [ZMod.neg_val]
    split_ifs with h0
    · exfalso; exact hx (by rw [h0]; simp)
    · exact (Nat.mod_eq_of_lt (by omega)).symm
  rw [h, Nat.mod_eq_of_lt (by omega)]

private lemma inHalf2_spec {p : ℕ} (hp_odd : p % 2 = 1) (z : ZMod p × ZMod p) (hz : z ≠ 0) :
    inHalf2 p z = true ↔ inHalf2 p (-z) = false := by
  have hp_pos : 0 < p := by omega
  have : NeZero p := ⟨by omega⟩
  unfold inHalf2
  have h1lt : z.1.val < p := ZMod.val_lt z.1
  have h2lt : z.2.val < p := ZMod.val_lt z.2
  have hneg1 : (-z).1 = -z.1 := rfl
  have hneg2 : (-z).2 = -z.2 := rfl
  rw [hneg1, hneg2]
  by_cases hx0 : z.1.val = 0
  · have hy0 : z.2.val ≠ 0 := by
      intro h0; apply hz
      ext
      · exact (ZMod.val_eq_zero z.1).mp hx0
      · exact (ZMod.val_eq_zero z.2).mp h0
    have hnx0 : (-z.1).val = 0 := by
      rw [(ZMod.val_eq_zero z.1).mp hx0, neg_zero]; simp
    have hny : (-z.2).val = p - z.2.val := zmod_neg_val_eq hp_pos z.2 hy0
    have hL : ((0 < z.1.val && 2 * z.1.val < p) || (z.1.val == 0 && 0 < z.2.val && 2 * z.2.val < p)) = true ↔
        2 * z.2.val < p := by
      simp [hx0, Nat.pos_of_ne_zero hy0]
    have hR : ((0 < (-z.1).val && 2 * (-z.1).val < p) || ((-z.1).val == 0 && 0 < (-z.2).val && 2 * (-z.2).val < p)) = false ↔
        ¬ (2 * (p - z.2.val) < p) := by
      simp [hnx0, hny, show 0 < p - z.2.val by omega]
    rw [hL, hR]; omega
  · have hnx : (-z.1).val = p - z.1.val := zmod_neg_val_eq hp_pos z.1 hx0
    have hnx_ne : (-z.1).val ≠ 0 := by omega
    have hL : ((0 < z.1.val && 2 * z.1.val < p) || (z.1.val == 0 && 0 < z.2.val && 2 * z.2.val < p)) = true ↔
        2 * z.1.val < p := by
      simp [hx0, beq_iff_eq, Nat.pos_of_ne_zero hx0]
    have hR : ((0 < (-z.1).val && 2 * (-z.1).val < p) || ((-z.1).val == 0 && 0 < (-z.2).val && 2 * (-z.2).val < p)) = false ↔
        ¬ (2 * (p - z.1.val) < p) := by
      have hne0 : p - z.1.val ≠ 0 := by omega
      simp [hnx, hne0, beq_iff_eq, Nat.pos_of_ne_zero hne0]
    rw [hL, hR]; omega

private lemma inHalf2_zero (p : ℕ) : inHalf2 p 0 = false := by
  simp [inHalf2]

private lemma inHalf2_neg_true {p : ℕ} (hp_odd : p % 2 = 1) (z : ZMod p × ZMod p) (hz : z ≠ 0)
    (h : inHalf2 p z = false) : inHalf2 p (-z) = true := by
  have := inHalf2_spec hp_odd z hz
  cases hnz : inHalf2 p (-z)
  · rw [hnz] at this; exact absurd (this.mpr rfl) (by simp [h])
  · rfl

/-- Canonical representative of `±z` in `P_p = {z : inHalf2 p z = true}`. -/
private def canon2 (p : ℕ) (z : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if inHalf2 p z then z else -z

private lemma canon2_neg {p : ℕ} (hp_odd : p % 2 = 1) (z : ZMod p × ZMod p) :
    canon2 p (-z) = canon2 p z := by
  by_cases hz : z = 0
  · simp [hz, canon2]
  · unfold canon2
    have hsp := inHalf2_spec hp_odd z hz
    cases h : inHalf2 p z
    · have hnz : inHalf2 p (-z) = true := inHalf2_neg_true hp_odd z hz h
      simp [hnz]
    · have hnz : inHalf2 p (-z) = false := hsp.mp h
      simp [hnz]

private lemma canon2_eq_self_or_neg (p : ℕ) (z : ZMod p × ZMod p) :
    canon2 p z = z ∨ canon2 p z = -z := by
  unfold canon2; split_ifs <;> simp

private lemma canon2_in_half {p : ℕ} (hp_odd : p % 2 = 1) (z : ZMod p × ZMod p) (hz : z ≠ 0) :
    inHalf2 p (canon2 p z) = true := by
  unfold canon2
  cases h : inHalf2 p z
  · simp [inHalf2_neg_true hp_odd z hz h]
  · simp [h]

private lemma canon2_eq_iff {p : ℕ} (hp_odd : p % 2 = 1) (z₁ z₂ : ZMod p × ZMod p) :
    canon2 p z₁ = canon2 p z₂ ↔ z₁ = z₂ ∨ z₁ = -z₂ := by
  constructor
  · intro h
    rcases canon2_eq_self_or_neg p z₁ with h1 | h1 <;>
    rcases canon2_eq_self_or_neg p z₂ with h2 | h2
    · rw [h1, h2] at h; exact Or.inl h
    · rw [h1, h2] at h; exact Or.inr h
    · rw [h1, h2] at h; exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · rw [h1, h2] at h; exact Or.inl (neg_inj.mp h)
  · rintro (rfl | rfl)
    · rfl
    · exact canon2_neg hp_odd z₂

private lemma zmod_ne_neg_of_ne_zero {p : ℕ} (hp_odd : p % 2 = 1) {z : ZMod p × ZMod p}
    (hz : z ≠ 0) : z ≠ -z := by
  have : NeZero p := ⟨by omega⟩
  intro h
  have h2z : ∀ x : ZMod p, x = -x → x = 0 := fun x hx => by
    have hv : x.val = (-x).val := congrArg ZMod.val hx
    by_cases hx0 : x.val = 0
    · exact (ZMod.val_eq_zero x).mp hx0
    · have := zmod_neg_val_eq (by omega) x hx0
      omega
  apply hz; ext
  · exact h2z z.1 (congrArg Prod.fst h)
  · exact h2z z.2 (congrArg Prod.snd h)

/-- Canonical color set `P_p = {z ∈ (ZMod p)² : inHalf2 p z = true}` has size `(p² - 1) / 2`. -/
private def halfSet2 (p : ℕ) [NeZero p] : Finset (ZMod p × ZMod p) :=
  Finset.univ.filter (fun z => inHalf2 p z = true)

private lemma card_halfSet2 {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) :
    (halfSet2 p).card = (p * p - 1) / 2 := by
  let negSet := Finset.univ.filter (fun z : ZMod p × ZMod p => z ≠ 0 ∧ inHalf2 p z = false)
  have hbij : negSet.card = (halfSet2 p).card := by
    refine Finset.card_bij (fun z _ => -z) ?_ ?_ ?_
    · intro z hz
      simp only [negSet, halfSet2, mem_filter, mem_univ, true_and] at hz ⊢
      exact inHalf2_neg_true hp_odd z hz.1 hz.2
    · intro z₁ _ z₂ _ h; exact neg_inj.mp h
    · intro z hz
      simp only [halfSet2, mem_filter, mem_univ, true_and] at hz
      refine ⟨-z, ?_, neg_neg z⟩
      have hne : z ≠ 0 := by intro h0; subst h0; simp [inHalf2_zero] at hz
      simp only [negSet, mem_filter, mem_univ, true_and]
      exact ⟨neg_ne_zero.mpr hne, (inHalf2_spec hp_odd z hne).mp hz⟩
  have hdisj : Disjoint (halfSet2 p) negSet := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [halfSet2, negSet, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1] at h2; cases h2.2
  have hunion : halfSet2 p ∪ negSet = (Finset.univ : Finset (ZMod p × ZMod p)).erase 0 := by
    ext z
    simp only [mem_union, halfSet2, negSet, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · rintro (h | ⟨hne, _⟩)
      · intro h0; subst h0; simp [inHalf2_zero] at h
      · exact hne
    · intro hne
      cases h : inHalf2 p z
      · exact Or.inr ⟨hne, rfl⟩
      · exact Or.inl rfl
  have htot := Finset.card_union_of_disjoint hdisj
  have hp_card : ((Finset.univ : Finset (ZMod p × ZMod p)).erase 0).card = p * p - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ 0), Finset.card_univ, Fintype.card_prod, ZMod.card]
  rw [hunion, hbij, hp_card] at htot
  omega

/-- Fiber cardinality of the determinant `det(δ, z) = δ.1 * z.2 - δ.2 * z.1` for `δ ≠ 0`. -/
private lemma card_det_eq {p : ℕ} [Fact p.Prime] {δ : ZMod p × ZMod p} (hδ : δ ≠ 0) (r : ZMod p) :
    (Finset.univ.filter (fun z : ZMod p × ZMod p => δ.1 * z.2 - δ.2 * z.1 = r)).card = p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  suffices h : (Finset.univ.filter (fun z : ZMod p × ZMod p => δ.1 * z.2 - δ.2 * z.1 = r)).card =
      (Finset.univ : Finset (ZMod p)).card by simpa [ZMod.card] using h
  by_cases h1 : δ.1 ≠ 0
  · refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [mem_filter, mem_univ, true_and] at hz₁ hz₂
      have hmul : δ.1 * z₁.2 = δ.1 * z₂.2 := by
        rw [heq] at hz₁; linear_combination hz₁ - hz₂
      exact Prod.ext heq (mul_left_cancel₀ h1 hmul)
    · intro x _
      refine ⟨(x, (r + δ.2 * x) * δ.1⁻¹), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and]
      have hinv : δ.1 * δ.1⁻¹ = 1 := mul_inv_cancel₀ h1
      calc δ.1 * ((r + δ.2 * x) * δ.1⁻¹) - δ.2 * x
          = (r + δ.2 * x) * (δ.1 * δ.1⁻¹) - δ.2 * x := by ring
        _ = (r + δ.2 * x) * 1 - δ.2 * x := by rw [hinv]
        _ = r := by ring
  · push Not at h1
    have h2 : δ.2 ≠ 0 := fun h2 => hδ (Prod.ext h1 h2)
    refine Finset.card_bij (fun z _ => z.2) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [mem_filter, mem_univ, true_and, h1, zero_mul, zero_sub] at hz₁ hz₂
      have hmul : δ.2 * z₁.1 = δ.2 * z₂.1 := by
        linear_combination hz₂ - hz₁
      exact Prod.ext (mul_left_cancel₀ h2 hmul) heq
    · intro y _
      refine ⟨(-r * δ.2⁻¹, y), ?_, rfl⟩
      simp only [mem_filter, mem_univ, true_and, h1, zero_mul, zero_sub]
      have hinv : δ.2 * δ.2⁻¹ = 1 := mul_inv_cancel₀ h2
      calc -(δ.2 * (-r * δ.2⁻¹))
          = r * (δ.2 * δ.2⁻¹) := by ring
        _ = r * 1 := by rw [hinv]
        _ = r := by ring

/-- Exact `|L|` map on `ZMod p`, sending `x` to `min x.val (-x).val ∈ {0, ..., (p-1)/2}`. -/
private def absZMod (p : ℕ) (x : ZMod p) : ℕ :=
  min x.val (-x).val

private lemma absZMod_neg (p : ℕ) (x : ZMod p) : absZMod p (-x) = absZMod p x := by
  unfold absZMod; rw [neg_neg, Nat.min_comm]

private lemma absZMod_le {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) (x : ZMod p) : absZMod p x ≤ (p - 1) / 2 := by
  have hlt : x.val < p := ZMod.val_lt x
  unfold absZMod
  by_cases hx0 : x.val = 0
  · rw [hx0, Nat.zero_min]; omega
  · rw [zmod_neg_val_eq (NeZero.pos p) x hx0]
    by_cases hle : x.val ≤ p - x.val
    · rw [Nat.min_eq_left hle]; omega
    · rw [Nat.min_eq_right (le_of_not_ge hle)]; omega

private lemma absZMod_eq_zero_iff {p : ℕ} [NeZero p] (x : ZMod p) : absZMod p x = 0 ↔ x = 0 := by
  unfold absZMod
  constructor
  · intro h
    rcases min_choice x.val (-x).val with h1 | h2
    · rw [h1] at h; exact (ZMod.val_eq_zero x).mp h
    · rw [h2] at h; exact neg_eq_zero.mp ((ZMod.val_eq_zero (-x)).mp h)
  · intro h; subst h; simp

private lemma absZMod_eq_iff {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) (x : ZMod p) (r : ℕ)
    (hr : 1 ≤ r) (hr_le : r ≤ (p - 1) / 2) :
    absZMod p x = r ↔ x = (r : ZMod p) ∨ x = -(r : ZMod p) := by
  have hval_r : ((r : ZMod p)).val = r := ZMod.val_natCast_of_lt (by omega)
  have hneg_r : (-(r : ZMod p)).val = p - r := by
    rw [zmod_neg_val_eq (NeZero.pos p) (r : ZMod p) (by rw [hval_r]; omega), hval_r]
  constructor
  · intro h
    unfold absZMod at h
    rcases min_choice x.val (-x).val with h1 | h2
    · rw [h1] at h
      left
      exact ZMod.val_injective p (by rw [h, hval_r])
    · rw [h2] at h
      right
      have : (-x) = (r : ZMod p) := ZMod.val_injective p (by rw [h, hval_r])
      exact neg_eq_iff_eq_neg.mp this
  · rintro (rfl | rfl)
    · unfold absZMod; rw [hval_r, hneg_r]; omega
    · rw [absZMod_neg]; unfold absZMod; rw [hval_r, hneg_r]; omega

/-- Determinant fiber `0` inside `halfSet2 p` has exact size `(p - 1) / 2`. -/
private lemma card_halfSet2_det_zero {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1)
    {δ : ZMod p × ZMod p} (hδ : δ ≠ 0) :
    ((halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = 0)).card = (p - 1) / 2 := by
  let S0 := Finset.univ.filter (fun z : ZMod p × ZMod p => δ.1 * z.2 - δ.2 * z.1 = 0)
  have hS0_card : S0.card = p := card_det_eq hδ 0
  have h0_mem : (0 : ZMod p × ZMod p) ∈ S0 := by simp [S0]
  let A := (halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = 0)
  let B := S0.filter (fun z => z ≠ 0 ∧ inHalf2 p z = false)
  have hbij : B.card = A.card := by
    refine Finset.card_bij (fun z _ => -z) ?_ ?_ ?_
    · intro z hz
      simp only [B, S0, A, halfSet2, mem_filter, mem_univ, true_and] at hz ⊢
      refine ⟨inHalf2_neg_true hp_odd z hz.2.1 hz.2.2, ?_⟩
      have hdet : δ.1 * (-z).2 - δ.2 * (-z).1 = -(δ.1 * z.2 - δ.2 * z.1) := by
        show δ.1 * (-z.2) - δ.2 * (-z.1) = _; ring
      rw [hdet, hz.1, neg_zero, absZMod_eq_zero_iff]
    · intro z₁ _ z₂ _ h; exact neg_inj.mp h
    · intro z hz
      simp only [A, halfSet2, B, S0, mem_filter, mem_univ, true_and] at hz ⊢
      have hne : z ≠ 0 := by intro h0; subst h0; simp [inHalf2_zero] at hz
      have hdet0 : δ.1 * z.2 - δ.2 * z.1 = 0 := (absZMod_eq_zero_iff _).mp hz.2
      have hdetn : δ.1 * (-z).2 - δ.2 * (-z).1 = 0 := by
        show δ.1 * (-z.2) - δ.2 * (-z.1) = 0; linear_combination -hdet0
      exact ⟨-z, ⟨hdetn, neg_ne_zero.mpr hne, (inHalf2_spec hp_odd z hne).mp hz.1⟩, neg_neg z⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    simp only [A, halfSet2, B, mem_filter, mem_univ, true_and] at h1 h2
    rw [h1.1] at h2; cases h2.2.2
  have hunion : A ∪ B = S0.erase 0 := by
    ext z
    simp only [mem_union, A, B, halfSet2, S0, mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · rintro (⟨hh, hd⟩ | ⟨hd, hne, _⟩)
      · exact ⟨fun h0 => by subst h0; simp [inHalf2_zero] at hh, (absZMod_eq_zero_iff _).mp hd⟩
      · exact ⟨hne, hd⟩
    · rintro ⟨hne, hd⟩
      cases hh : inHalf2 p z
      · exact Or.inr ⟨hd, hne, rfl⟩
      · exact Or.inl ⟨rfl, (absZMod_eq_zero_iff _).mpr hd⟩
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hbij, Finset.card_erase_of_mem h0_mem, hS0_card] at htot
  change A.card = (p - 1) / 2
  omega

/-- Every nonzero determinant fiber `|L| = r` (`1 ≤ r ≤ (p-1)/2`) inside `halfSet2 p` has exact size `p` (ODD!). -/
private lemma card_halfSet2_det_pos {p : ℕ} [Fact p.Prime] (hp_odd : p % 2 = 1)
    {δ : ZMod p × ZMod p} (hδ : δ ≠ 0) {r : ℕ} (hr : 1 ≤ r) (hr_le : r ≤ (p - 1) / 2) :
    ((halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = r)).card = p := by
  let Lr := Finset.univ.filter (fun z : ZMod p × ZMod p => δ.1 * z.2 - δ.2 * z.1 = (r : ZMod p))
  have hLr : Lr.card = p := card_det_eq hδ (r : ZMod p)
  suffices h : ((halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = r)).card = Lr.card from
    h.trans hLr
  refine Finset.card_bij (fun z _ =>
      if δ.1 * z.2 - δ.2 * z.1 = (r : ZMod p) then z else -z) ?_ ?_ ?_
  · intro z hz
    simp only [halfSet2, Lr, mem_filter, mem_univ, true_and] at hz ⊢
    rcases (absZMod_eq_iff hp_odd _ r hr hr_le).mp hz.2 with heq | hneq
    · simp [heq]
    · have hne : δ.1 * z.2 - δ.2 * z.1 ≠ (r : ZMod p) := by
        intro hc
        have h2r : ((r : ZMod p)) = -(r : ZMod p) := hc.symm.trans hneq
        have hval := congrArg ZMod.val h2r
        have hvr : ((r : ZMod p)).val = r := ZMod.val_natCast_of_lt (by omega)
        have hnr : (-(r : ZMod p)).val = p - r := by
          rw [zmod_neg_val_eq (NeZero.pos p) (r : ZMod p) (by rw [hvr]; omega), hvr]
        omega
      simp only [if_neg hne]
      show δ.1 * (-z.2) - δ.2 * (-z.1) = (r : ZMod p)
      linear_combination -hneq
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [halfSet2, mem_filter, mem_univ, true_and] at hz₁ hz₂
    have hne1 : z₁ ≠ 0 := fun h0 => by subst h0; simp [inHalf2_zero] at hz₁
    have hne2 : z₂ ≠ 0 := fun h0 => by subst h0; simp [inHalf2_zero] at hz₂
    by_cases c1 : δ.1 * z₁.2 - δ.2 * z₁.1 = (r : ZMod p) <;>
    by_cases c2 : δ.1 * z₂.2 - δ.2 * z₂.1 = (r : ZMod p)
    · simp [c1, c2] at heq; exact heq
    · simp [c1, c2] at heq
      have h1 : inHalf2 p (-z₂) = false := by
        have := (inHalf2_spec hp_odd z₂ hne2).mp hz₂.1; exact this
      rw [← heq, hz₁.1] at h1; cases h1
    · simp [c1, c2] at heq
      have h1 : inHalf2 p (-z₁) = false := by
        have := (inHalf2_spec hp_odd z₁ hne1).mp hz₁.1; exact this
      rw [heq, hz₂.1] at h1; cases h1
    · simp [c1, c2] at heq; exact heq
  · intro w hw
    simp only [Lr, mem_filter, mem_univ, true_and] at hw
    have hw_ne : w ≠ 0 := by
      intro h0; subst h0
      simp only [Prod.fst_zero, Prod.snd_zero, mul_zero, sub_zero] at hw
      have hvr : ((r : ZMod p)).val = r := ZMod.val_natCast_of_lt (by omega)
      have := congrArg ZMod.val hw; rw [hvr] at this; simp at this; omega
    by_cases hh : inHalf2 p w = true
    · refine ⟨w, ?_, by simp [hw]⟩
      simp only [halfSet2, mem_filter, mem_univ, true_and]
      exact ⟨hh, (absZMod_eq_iff hp_odd _ r hr hr_le).mpr (Or.inl hw)⟩
    · have hf : inHalf2 p w = false := by cases h : inHalf2 p w <;> simp_all
      have hnh : inHalf2 p (-w) = true := inHalf2_neg_true hp_odd w hw_ne hf
      have hdetn : δ.1 * (-w).2 - δ.2 * (-w).1 = -(r : ZMod p) := by
        show δ.1 * (-w.2) - δ.2 * (-w.1) = _; linear_combination -hw
      have hne_r : δ.1 * (-w).2 - δ.2 * (-w).1 ≠ (r : ZMod p) := by
        rw [hdetn]
        intro hc
        have hval := congrArg ZMod.val hc
        have hvr : ((r : ZMod p)).val = r := ZMod.val_natCast_of_lt (by omega)
        have hnr : (-(r : ZMod p)).val = p - r := by
          rw [zmod_neg_val_eq (NeZero.pos p) (r : ZMod p) (by rw [hvr]; omega), hvr]
        omega
      refine ⟨-w, ?_, by simp only [if_neg hne_r, neg_neg]⟩
      simp only [halfSet2, mem_filter, mem_univ, true_and]
      exact ⟨hnh, (absZMod_eq_iff hp_odd _ r hr hr_le).mpr (Or.inr hdetn)⟩

/-- **Degeneracy `d = 2` Universal Construction (`𝔽_p^2`)**:
For every prime `p ≥ 5`, there exists a balanced `((p^2 - 1)/2)`-coloring of `K_{p^2}` (`t = 2`)
avoiding BOTH rainbow `K_{2, (p^2-1)/4}` and rainbow `K_{2, (p^2-1)/4}/e`. -/
theorem exists_fp2_no_K2b {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    let b := (p * p - 1) / 4
    ∃ c₀ : BalancedColoring (2 * b * 2 + 1) (2 * b) 2,
      ¬ HasRainbow c₀ (graphKab 2 b) ∧ ¬ HasRainbow c₀ (graphKabContract 2 b) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have : NeZero p := ⟨by omega⟩
  set k := (p - 1) / 2 with hk_def
  have hp_eq : p = 2 * k + 1 := by omega
  have hk_ge2 : 2 ≤ k := by omega
  have h1 : (p * p - 1) = 4 * (k * (k + 1)) := by
    have : p * p = (2 * k + 1) * (2 * k + 1) := by rw [hp_eq]
    have : (2 * k + 1) * (2 * k + 1) = 4 * (k * (k + 1)) + 1 := by ring
    omega
  set b := (p * p - 1) / 4 with hb_def
  have hb_eq : b = k * (k + 1) := by rw [hb_def, h1]; omega
  have hb_ge6 : 6 ≤ b := by rw [hb_eq]; nlinarith
  have hm_eq : (p * p - 1) / 2 = 2 * b := by rw [h1, hb_eq]; omega
  have hN_eq : 2 * b * 2 + 1 = p * p := by rw [hb_eq, hp_eq]; ring
  have hcard_P : (halfSet2 p).card = 2 * b := by rw [card_halfSet2 hp_odd, hm_eq]
  -- Bijections
  let eV : Fin (2 * b * 2 + 1) ≃ ZMod p × ZMod p :=
    (finCongr hN_eq).trans (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, ZMod.card])).symm
  let P_eq : {z : ZMod p × ZMod p // z ∈ halfSet2 p} ≃ Fin (2 * b) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_P])
  -- Default element in halfSet2 p
  have hP_nonempty : (halfSet2 p).Nonempty := Finset.card_pos.mp (by rw [hcard_P]; nlinarith)
  let d0 : {z // z ∈ halfSet2 p} := ⟨hP_nonempty.choose, hP_nonempty.choose_spec⟩
  let col : ZMod p × ZMod p → ZMod p × ZMod p → {z // z ∈ halfSet2 p} := fun u v =>
    if h : v - u = 0 then d0
    else ⟨canon2 p (v - u), by
      simp only [halfSet2, mem_filter, mem_univ, true_and]
      exact canon2_in_half hp_odd (v - u) h⟩
  have hsym : ∀ u v, col u v = col v u := fun u v => by
    dsimp only [col]
    by_cases h : v - u = 0
    · have h' : u - v = 0 := by rw [← neg_sub v u, h, neg_zero]
      simp [h, h']
    · have h' : u - v ≠ 0 := by rw [← neg_sub v u]; exact neg_ne_zero.mpr h
      simp only [dif_neg h, dif_neg h', Subtype.mk.injEq]
      rw [← neg_sub v u, canon2_neg hp_odd]
  have hdeg : ∀ u (d : {z // z ∈ halfSet2 p}),
      (Finset.univ.filter (fun v => v ≠ u ∧ col u v = d)).card = 2 := fun u d => by
    have hd_ne : d.1 ≠ 0 := by
      intro h0
      have hd_mem := d.2
      simp only [halfSet2, mem_filter, mem_univ, true_and, h0, inHalf2_zero] at hd_mem
      cases hd_mem
    have hset : Finset.univ.filter (fun v => v ≠ u ∧ col u v = d) = {u + d.1, u - d.1} := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, hc⟩
        have hsub : v - u ≠ 0 := sub_ne_zero.mpr hne
        simp only [col, dif_neg hsub, Subtype.ext_iff] at hc
        have hd_eq : canon2 p d.1 = d.1 := by
          unfold canon2
          have := d.2; simp only [halfSet2, mem_filter, mem_univ, true_and] at this
          simp [this]
        rw [← hd_eq, canon2_eq_iff hp_odd] at hc
        rcases hc with h1 | h2
        · left; rw [← h1]; abel
        · right; rw [eq_sub_iff_add_eq, eq_add_of_sub_eq h2]; abel
      · rintro (rfl | rfl)
        · refine ⟨fun h => hd_ne (by
            have := congrArg (· - u) h; simpa using this), ?_⟩
          have hsub : u + d.1 - u ≠ 0 := by simpa using hd_ne
          simp only [col, dif_neg hsub, Subtype.ext_iff]
          have : u + d.1 - u = d.1 := by abel
          rw [this]; unfold canon2
          have := d.2; simp only [halfSet2, mem_filter, mem_univ, true_and] at this
          simp [this]
        · refine ⟨fun h => hd_ne (by
            have := congrArg (u - ·) h; simpa using this), ?_⟩
          have hsub : u - d.1 - u ≠ 0 := by
            have : u - d.1 - u = -d.1 := by abel
            rw [this]; exact neg_ne_zero.mpr hd_ne
          simp only [col, dif_neg hsub, Subtype.ext_iff]
          have : u - d.1 - u = -d.1 := by abel
          rw [this, canon2_neg hp_odd]; unfold canon2
          have := d.2; simp only [halfSet2, mem_filter, mem_univ, true_and] at this
          simp [this]
    have hne_pair : u + d.1 ≠ u - d.1 := fun h =>
      zmod_ne_neg_of_ne_zero hp_odd hd_ne (by
        have := congrArg (· - u) h
        simpa [add_sub_cancel_left, sub_eq_add_neg, add_assoc] using this)
    rw [hset, Finset.card_pair hne_pair]
  let c₀ := transportColoring eV P_eq col hsym hdeg
  refine ⟨c₀, ?_, ?_⟩
  · -- Part 1: no rainbow K_{2, b}
    rw [hasRainbow_transport_iff]
    rintro ⟨f, hf⟩
    let u0 := f ⟨0, by omega⟩
    let u1 := f ⟨1, by omega⟩
    let δ := u1 - u0
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
    let absL : {z // z ∈ halfSet2 p} → ℕ := fun d => absZMod p (δ.1 * d.1.2 - δ.2 * d.1.1)
    have h_absL_canon : ∀ z : ZMod p × ZMod p,
        absZMod p (δ.1 * (canon2 p z).2 - δ.2 * (canon2 p z).1) =
        absZMod p (δ.1 * z.2 - δ.2 * z.1) := fun z => by
      rcases canon2_eq_self_or_neg p z with h | h
      · rw [h]
      · rw [h]
        have : δ.1 * (-z).2 - δ.2 * (-z).1 = -(δ.1 * z.2 - δ.2 * z.1) := by
          show δ.1 * (-z.2) - δ.2 * (-z.1) = _; ring
        rw [this, absZMod_neg]
    let aE : Fin b → {z // z ∈ halfSet2 p} := fun i => col u0 (f ⟨2 + i.val, by omega⟩)
    let bE : Fin b → {z // z ∈ halfSet2 p} := fun i => col u1 (f ⟨2 + i.val, by omega⟩)
    have hsame : ∀ i ∈ (Finset.univ : Finset (Fin b)), absL (aE i) = absL (bE i) := fun i _ => by
      let w := f ⟨2 + i.val, by omega⟩
      have hne0 : w - u0 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
      have hne1 : w - u1 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp; omega))
      dsimp only [absL, aE, bE, col]
      rw [dif_neg hne0, dif_neg hne1, h_absL_canon, h_absL_canon]
      congr 1
      have : w - u1 = (w - u0) - δ := by dsimp [δ]; ring
      show δ.1 * (w - u0).2 - δ.2 * (w - u0).1 = δ.1 * (w - u1).2 - δ.2 * (w - u1).1
      rw [this]
      show _ = δ.1 * ((w - u0).2 - δ.2) - δ.2 * ((w - u0).1 - δ.1)
      ring
    have hadj0 : ∀ i : Fin b, (graphKab 2 b).Adj ⟨0, by omega⟩ ⟨2 + i.val, by omega⟩ := fun i => by
      simp [graphKab]; omega
    have hadj1 : ∀ i : Fin b, (graphKab 2 b).Adj ⟨1, by omega⟩ ⟨2 + i.val, by omega⟩ := fun i => by
      simp [graphKab]; omega
    have hne_ab : ∀ i ∈ (Finset.univ : Finset (Fin b)), aE i ≠ bE i := fun i _ hc => by
      have hs := hf (hadj0 i) (hadj1 i) hc
      simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
    have hdisj_ab : ∀ i ∈ (Finset.univ : Finset (Fin b)), ∀ j ∈ (Finset.univ : Finset (Fin b)),
        i ≠ j → aE i ≠ aE j ∧ aE i ≠ bE j ∧ bE i ≠ aE j ∧ bE i ≠ bE j := fun i _ j _ hij => by
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc; have hs := hf (hadj0 i) (hadj0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj0 i) (hadj1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj1 i) (hadj0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj1 i) (hadj1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
    have hbound := card_pairs_le_sum_fiber_div2 Finset.univ (Finset.range (k + 1)) aE bE absL
      hne_ab hdisj_ab hsame (fun i _ => Finset.mem_range.mpr (by
        change absZMod p (δ.1 * (aE i).1.2 - δ.2 * (aE i).1.1) < k + 1
        have := absZMod_le hp_odd (δ.1 * (aE i).1.2 - δ.2 * (aE i).1.1); omega))
      Finset.univ (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    -- Compute fiber sizes on Finset.univ : Finset {z // z ∈ halfSet2 p}
    have hfib : ∀ r : ℕ,
        ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r)).card =
        ((halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = r)).card := fun r => by
      refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨d.2, (mem_filter.mp hd).2⟩
      · intro d₁ _ d₂ _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (mem_filter.mp hz).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, rfl⟩
    have hsum_val : ∑ r ∈ Finset.range (k + 1),
        ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r)).card / 2 =
        k / 2 + k * k := by
      have hsplit : Finset.range (k + 1) = insert 0 ((Finset.Icc 1 k)) := by
        ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = 0)).card = k := by
        rw [hfib, card_halfSet2_det_zero hp_odd hδ, hk_def]
      have hpos : ∀ r ∈ Finset.Icc 1 k,
          ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r)).card / 2 = k := by
        intro r hr
        rw [hfib, card_halfSet2_det_pos hp_odd hδ (mem_Icc.mp hr).1 (mem_Icc.mp hr).2]
        omega
      rw [h0, Finset.sum_congr rfl hpos, Finset.sum_const, Nat.card_Icc]
      simp [smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_fin, hsum_val] at hbound
    rw [hb_eq] at hbound
    have : k * (k + 1) = k * k + k := by ring
    omega
  · -- Part 2: no rainbow K_{2, b} / e
    rw [hasRainbow_transport_iff]
    rintro ⟨f, hf⟩
    let w0 := f ⟨0, by omega⟩
    let u1 := f ⟨1, by omega⟩
    let δ := u1 - w0
    have hδ : δ ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
    let absL : {z // z ∈ halfSet2 p} → ℕ := fun d => absZMod p (δ.1 * d.1.2 - δ.2 * d.1.1)
    have h_absL_canon : ∀ z : ZMod p × ZMod p,
        absZMod p (δ.1 * (canon2 p z).2 - δ.2 * (canon2 p z).1) =
        absZMod p (δ.1 * z.2 - δ.2 * z.1) := fun z => by
      rcases canon2_eq_self_or_neg p z with h | h
      · rw [h]
      · rw [h]
        have : δ.1 * (-z).2 - δ.2 * (-z).1 = -(δ.1 * z.2 - δ.2 * z.1) := by
          show δ.1 * (-z.2) - δ.2 * (-z.1) = _; ring
        rw [this, absZMod_neg]
    let c_edge := col w0 u1
    have hc_edge_0 : absL c_edge = 0 := by
      dsimp only [absL, c_edge, col]
      rw [dif_neg hδ, h_absL_canon]
      have : δ.1 * δ.2 - δ.2 * δ.1 = 0 := by ring
      rw [this, absZMod_eq_zero_iff]
    let aE : Fin (b - 1) → {z // z ∈ halfSet2 p} := fun i => col w0 (f ⟨2 + i.val, by omega⟩)
    let bE : Fin (b - 1) → {z // z ∈ halfSet2 p} := fun i => col u1 (f ⟨2 + i.val, by omega⟩)
    have hsame : ∀ i ∈ (Finset.univ : Finset (Fin (b - 1))), absL (aE i) = absL (bE i) := fun i _ => by
      let w := f ⟨2 + i.val, by omega⟩
      have hne0 : w - w0 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp))
      have hne1 : w - u1 ≠ 0 := sub_ne_zero.mpr (f.injective.ne (by simp; omega))
      dsimp only [absL, aE, bE, col]
      rw [dif_neg hne0, dif_neg hne1, h_absL_canon, h_absL_canon]
      congr 1
      have : w - u1 = (w - w0) - δ := by dsimp [δ]; ring
      show δ.1 * (w - w0).2 - δ.2 * (w - w0).1 = δ.1 * (w - u1).2 - δ.2 * (w - u1).1
      rw [this]
      show _ = δ.1 * ((w - w0).2 - δ.2) - δ.2 * ((w - w0).1 - δ.1)
      ring
    have hadj_e : (graphKabContract 2 b).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      simp [graphKabContract]
    have hadj0 : ∀ i : Fin (b - 1), (graphKabContract 2 b).Adj ⟨0, by omega⟩ ⟨2 + i.val, by omega⟩ :=
      fun i => ⟨by simp [Fin.ext_iff]; omega, Or.inl rfl⟩
    have hadj1 : ∀ i : Fin (b - 1), (graphKabContract 2 b).Adj ⟨1, by omega⟩ ⟨2 + i.val, by omega⟩ :=
      fun i => ⟨by simp [Fin.ext_iff]; omega, Or.inr (Or.inr (by simp; omega))⟩
    have hne_ab : ∀ i ∈ (Finset.univ : Finset (Fin (b - 1))), aE i ≠ bE i := fun i _ hc => by
      have hs := hf (hadj0 i) (hadj1 i) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
    have hdisj_ab : ∀ i ∈ (Finset.univ : Finset (Fin (b - 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (b - 1))), i ≠ j →
        aE i ≠ aE j ∧ aE i ≠ bE j ∧ bE i ≠ aE j ∧ bE i ≠ bE j := fun i _ j _ hij => by
      have hval : i.val ≠ j.val := fun h => hij (Fin.ext h)
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hc; have hs := hf (hadj0 i) (hadj0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj0 i) (hadj1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj1 i) (hadj0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj1 i) (hadj1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
    let U := (Finset.univ : Finset {z // z ∈ halfSet2 p}).erase c_edge
    have hU : ∀ i ∈ (Finset.univ : Finset (Fin (b - 1))), aE i ∈ U ∧ bE i ∈ U := fun i _ => by
      refine ⟨mem_erase.mpr ⟨?_, mem_univ _⟩, mem_erase.mpr ⟨?_, mem_univ _⟩⟩
      · intro hc; have hs := hf (hadj0 i) hadj_e hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
      · intro hc; have hs := hf (hadj1 i) hadj_e hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
    have hbound := card_pairs_le_sum_fiber_div2 Finset.univ (Finset.range (k + 1)) aE bE absL
      hne_ab hdisj_ab hsame (fun i _ => Finset.mem_range.mpr (by
        change absZMod p (δ.1 * (aE i).1.2 - δ.2 * (aE i).1.1) < k + 1
        have := absZMod_le hp_odd (δ.1 * (aE i).1.2 - δ.2 * (aE i).1.1); omega))
      U hU
    have hfib : ∀ r : ℕ,
        ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r)).card =
        ((halfSet2 p).filter (fun z => absZMod p (δ.1 * z.2 - δ.2 * z.1) = r)).card := fun r => by
      refine Finset.card_bij (fun d _ => d.1) ?_ ?_ ?_
      · intro d hd; exact mem_filter.mpr ⟨d.2, (mem_filter.mp hd).2⟩
      · intro d₁ _ d₂ _ h; exact Subtype.ext h
      · intro z hz; exact ⟨⟨z, (mem_filter.mp hz).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, rfl⟩
    have hsum_val : ∑ r ∈ Finset.range (k + 1), (U.filter (fun d => absL d = r)).card / 2 =
        (k - 1) / 2 + k * k := by
      have hsplit : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
        ext r; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h0 : (U.filter (fun d => absL d = 0)).card = k - 1 := by
        have hmem : c_edge ∈ (Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = 0) :=
          mem_filter.mpr ⟨mem_univ _, hc_edge_0⟩
        have heq : U.filter (fun d => absL d = 0) =
            ((Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = 0)).erase c_edge := by
          ext d; simp [U, mem_filter, mem_erase]
        rw [heq, Finset.card_erase_of_mem hmem, hfib, card_halfSet2_det_zero hp_odd hδ, hk_def]
      have hpos : ∀ r ∈ Finset.Icc 1 k, (U.filter (fun d => absL d = r)).card / 2 = k := by
        intro r hr
        have hnotmem : c_edge ∉ (Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r) := by
          simp only [mem_filter, mem_univ, true_and, hc_edge_0]
          have := (mem_Icc.mp hr).1; omega
        have heq : U.filter (fun d => absL d = r) =
            (Finset.univ : Finset {z // z ∈ halfSet2 p}).filter (fun d => absL d = r) := by
          ext d; simp only [U, mem_filter, mem_erase, mem_univ, and_true, true_and]
          constructor
          · exact And.right
          · intro hr'; exact ⟨fun hc => hnotmem (mem_filter.mpr ⟨mem_univ _, hc ▸ hr'⟩), hr'⟩
        rw [heq, hfib, card_halfSet2_det_pos hp_odd hδ (mem_Icc.mp hr).1 (mem_Icc.mp hr).2]
        omega
      rw [h0, Finset.sum_congr rfl hpos, Finset.sum_const, Nat.card_Icc]
      simp [smul_eq_mul]
    rw [Finset.card_univ, Fintype.card_fin, hsum_val] at hbound
    rw [hb_eq] at hbound
    have : k * (k + 1) = k * k + k := by ring
    omega

/-- **Degeneracy `d = 2` Universal Disproof (`𝔽_p^2`)**:
For every prime `p ≥ 5`, `K_{2, (p^2-1)/4}` fails the balanced rainbow property (`#811`). -/
theorem not_hasBalancedRainbowProperty_K2_fp2 (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ¬ HasBalancedRainbowProperty (graphKab 2 ((p * p - 1) / 4)) := by
  have hb : 2 ≤ (p * p - 1) / 4 := by
    have : 25 ≤ p * p := by nlinarith
    omega
  rcases exists_fp2_no_K2b hp with ⟨c₀, hnoH, hnoC⟩
  exact not_hasBalancedRainbowProperty_of_Kab_base (by decide) hb (by decide) c₀ hnoH hnoC

/-- **Smallest Known Planar, Series-Parallel, Treewidth-2, 2-Degenerate Counterexample**:
`K_{2, 6}` (`v = 8, m = 12, d = 2`) fails the balanced rainbow property via `𝔽_5^2`! -/
theorem not_hasBalancedRainbowProperty_K2_6 :
    ¬ HasBalancedRainbowProperty (graphKab 2 6) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_fp2 5 (by decide)

end Degeneracy2

/-! ### Section 2: Degeneracy `d = 3` — `𝔽_2^{2j}` XOR Coset-Packing (`K_{3, (2^{2j}-1)/3}`) -/

section Degeneracy3

/-- Four-element XOR coset `{z, z ^^^ x, z ^^^ y, z ^^^ x ^^^ y}` on `Fin (2^d)`. -/
private def xorCoset4 {d : ℕ} (x y z : Fin (2 ^ d)) : Finset (Fin (2 ^ d)) :=
  {z, ⟨z.val ^^^ x.val, Nat.xor_lt_two_pow z.isLt x.isLt⟩,
      ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩,
      ⟨z.val ^^^ x.val ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow z.isLt x.isLt) y.isLt⟩}

private lemma nat_xor_eq_zero_iff' (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hx : Nat.testBit a i <;> cases hy : Nat.testBit b i <;> simp_all
  · rintro rfl; exact Nat.xor_self a

private lemma xor_fin_eq_iff {d : ℕ} (a b : Fin (2 ^ d)) : a.val ^^^ b.val = 0 ↔ a = b := by
  constructor
  · intro h; exact Fin.ext ((nat_xor_eq_zero_iff' _ _).mp h)
  · intro h; subst h; simp

private lemma xorCoset4_card {d : ℕ} {x y : Fin (2 ^ d)} (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (hxy : x.val ≠ y.val) (z : Fin (2 ^ d)) :
    (xorCoset4 x y z).card = 4 := by
  unfold xorCoset4
  let zx : Fin (2 ^ d) := ⟨z.val ^^^ x.val, Nat.xor_lt_two_pow z.isLt x.isLt⟩
  let zy : Fin (2 ^ d) := ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩
  let zxy : Fin (2 ^ d) := ⟨z.val ^^^ x.val ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow z.isLt x.isLt) y.isLt⟩
  change ({z, zx, zy, zxy} : Finset (Fin (2 ^ d))).card = 4
  have h1 : z ≠ zx := fun h => by
    have hv : z.val = z.val ^^^ x.val := congrArg Fin.val h
    have : x.val = 0 := by
      have h0 := congrArg (z.val ^^^ ·) hv
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h0.symm
    exact hx this
  have h2 : z ≠ zy := fun h => by
    have hv : z.val = z.val ^^^ y.val := congrArg Fin.val h
    have : y.val = 0 := by
      have h0 := congrArg (z.val ^^^ ·) hv
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h0.symm
    exact hy this
  have h3 : z ≠ zxy := fun h => by
    have hv : z.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have : x.val ^^^ y.val = 0 := by
      have h0 := congrArg (z.val ^^^ ·) hv
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h0.symm
    exact hxy ((nat_xor_eq_zero_iff' _ _).mp this)
  have h4 : zx ≠ zy := fun h => by
    have hv : z.val ^^^ x.val = z.val ^^^ y.val := congrArg Fin.val h
    have : x.val = y.val := by
      have h0 := congrArg (z.val ^^^ ·) hv
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h0
    exact hxy this
  have h5 : zx ≠ zxy := fun h => by
    have hv : z.val ^^^ x.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have : y.val = 0 := by
      have h0 := congrArg ((z.val ^^^ x.val) ^^^ ·) hv
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h0.symm
    exact hy this
  have h6 : zy ≠ zxy := fun h => by
    have hv : z.val ^^^ y.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have : x.val = 0 := by
      have h0 := congrArg (· ^^^ y.val) hv
      have h1' : z.val = z.val ^^^ x.val := by
        simpa [Nat.xor_assoc, Nat.xor_self] using h0
      have h2' := congrArg (z.val ^^^ ·) h1'
      simpa [Nat.xor_self, ← Nat.xor_assoc] using h2'.symm
    exact hx this
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h6]
  · simp [h4, h5]
  · simp [h1, h2, h3]

private lemma xorCoset4_eq_of_mem {d : ℕ} (x y z w : Fin (2 ^ d)) (hw : w ∈ xorCoset4 x y z) :
    xorCoset4 x y w = xorCoset4 x y z := by
  have hfx : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b => by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  unfold xorCoset4 at hw ⊢
  simp only [mem_insert, mem_singleton] at hw
  ext q
  simp only [mem_insert, mem_singleton, Fin.ext_iff]
  rcases hw with rfl | rfl | rfl | rfl
  · rfl
  · dsimp only
    rw [hfx z.val x.val]
    have e3 : z.val ^^^ x.val ^^^ y.val = z.val ^^^ y.val ^^^ x.val := by
      rw [Nat.xor_assoc, Nat.xor_comm x.val y.val, ← Nat.xor_assoc]
    tauto
  · dsimp only
    have e1 : z.val ^^^ y.val ^^^ x.val = z.val ^^^ x.val ^^^ y.val := by
      rw [Nat.xor_assoc, Nat.xor_comm y.val x.val, ← Nat.xor_assoc]
    have e2 : z.val ^^^ y.val ^^^ y.val = z.val := hfx z.val y.val
    rw [e1, e2, hfx]
    tauto
  · dsimp only
    have e1 : z.val ^^^ x.val ^^^ y.val ^^^ x.val = z.val ^^^ y.val := by
      rw [Nat.xor_assoc, Nat.xor_comm y.val x.val, ← Nat.xor_assoc, hfx]
    have e2 : z.val ^^^ x.val ^^^ y.val ^^^ y.val = z.val ^^^ x.val := hfx _ _
    rw [e1, e2, hfx]
    tauto

/-- **Degeneracy `d = 3` Universal Disproof (`𝔽_2^{2j}`)**:
For every `j ≥ 2`, `K_{3, (2^{2j}-1)/3}` fails the balanced rainbow property (`#811`). -/
theorem not_hasBalancedRainbowProperty_K3_f2d (j : ℕ) (hj : 2 ≤ j) :
    ¬ HasBalancedRainbowProperty (graphKab 3 ((2 ^ (2 * j) - 1) / 3)) := by
  set d := 2 * j with hd_def
  have hd : 2 ≤ d := by omega
  have hdiv : 3 ∣ 2 ^ d - 1 := by
    have : 2 ^ d = 4 ^ j := by rw [hd_def, pow_mul]; norm_num
    rw [this]
    have h4 : ∀ n, 4 ^ n % 3 = 1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have := h4 j
    omega
  set b := (2 ^ d - 1) / 3 with hb_def
  have h3b : 3 * b = 2 ^ d - 1 := Nat.mul_div_cancel' hdiv
  have hpow : 16 ≤ 2 ^ d := by
    have : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hb_ge5 : 5 ≤ b := by omega
  have hN_eq : 3 * b * 1 + 1 = 2 ^ d := by omega
  let eV : Fin (3 * b * 1 + 1) ≃ Fin (2 ^ d) := finCongr hN_eq
  let c₀ : BalancedColoring (3 * b * 1 + 1) (3 * b) 1 := {
    color := fun u v =>
      let eu := eV u; let ev := eV v
      if h : eu.val ≠ ev.val then
        ⟨(eu.val ^^^ ev.val) - 1, by
          have hlt := Nat.xor_lt_two_pow eu.isLt ev.isLt
          have hpos : 0 < eu.val ^^^ ev.val := Nat.pos_of_ne_zero fun hz => h ((nat_xor_eq_zero_iff' _ _).mp hz)
          omega⟩
      else ⟨0, by omega⟩
    symm := fun u v => by
      dsimp only
      by_cases h : (eV u).val = (eV v).val
      · simp [h]
      · simp only [dif_pos h, dif_pos (Ne.symm h), Nat.xor_comm]
    deg_eq := fun u c => by
      let eu := eV u
      have hlt_c : c.val + 1 < 2 ^ d := by have := c.isLt; omega
      let w0 : Fin (2 ^ d) := ⟨eu.val ^^^ (c.val + 1), Nat.xor_lt_two_pow eu.isLt hlt_c⟩
      have hset : Finset.univ.filter (fun v : Fin (3 * b * 1 + 1) =>
          v ≠ u ∧ (if h : eu.val ≠ (eV v).val then
            ⟨(eu.val ^^^ (eV v).val) - 1, by
              have hlt := Nat.xor_lt_two_pow eu.isLt (eV v).isLt
              have hpos : 0 < eu.val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => h ((nat_xor_eq_zero_iff' _ _).mp hz)
              omega⟩ else ⟨0, by omega⟩) = c) = {eV.symm w0} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hne, hc⟩
          have hnev : eu.val ≠ (eV v).val := fun h => hne (eV.injective (Fin.ext h)).symm
          rw [dif_pos hnev] at hc
          have hval : (eu.val ^^^ (eV v).val) - 1 = c.val := congrArg Fin.val hc
          have hpos : 0 < eu.val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => hnev ((nat_xor_eq_zero_iff' _ _).mp hz)
          have hxeq : eu.val ^^^ (eV v).val = c.val + 1 := by omega
          have hevv : eV v = w0 := by
            apply Fin.ext; dsimp [w0]
            have := congrArg (eu.val ^^^ ·) hxeq
            simpa [Nat.xor_self, ← Nat.xor_assoc] using this
          exact eV.injective (by simpa using hevv)
        · intro hv; subst hv
          have hnev : eu.val ≠ w0.val := by
            intro h
            have : c.val + 1 = 0 := by
              have := congrArg (eu.val ^^^ ·) h
              simpa [w0, Nat.xor_self, ← Nat.xor_assoc] using this.symm
            omega
          refine ⟨fun h => hnev (congrArg (fun x => (eV x).val) h.symm |>.trans (by simp [w0])), ?_⟩
          simp only [Equiv.apply_symm_apply, dif_pos hnev]
          apply Fin.ext; dsimp [w0]
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; omega
      rw [hset, Finset.card_singleton]
  }
  have hcol_xor : ∀ u v : Fin (3 * b * 1 + 1), u ≠ v →
      (c₀.color u v).val + 1 = (eV u).val ^^^ (eV v).val := by
    intro u v hne
    have hnev : (eV u).val ≠ (eV v).val := fun h => hne (eV.injective (Fin.ext h))
    have hpos : 0 < (eV u).val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => hnev ((nat_xor_eq_zero_iff' _ _).mp hz)
    show ((if h : (eV u).val ≠ (eV v).val then _ else _ : Fin (3 * b)).val) + 1 = _
    rw [dif_pos hnev]; dsimp; omega
  have hcard_cosets : ∀ (x y : Fin (2 ^ d)), x.val ≠ 0 → y.val ≠ 0 → x.val ≠ y.val →
      (Finset.univ.image (xorCoset4 x y)).card = 2 ^ (d - 2) := by
    intro x y hx hy hxy
    let Q := Finset.univ.image (xorCoset4 x y)
    have hdisj : (Q : Set (Finset (Fin (2 ^ d)))).PairwiseDisjoint id := by
      intro C1 hC1 C2 hC2 hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases mem_image.mp hC1 with ⟨z1, _, rfl⟩
      rcases mem_image.mp hC2 with ⟨z2, _, rfl⟩
      exact hne ((xorCoset4_eq_of_mem x y z1 w hw1).symm.trans (xorCoset4_eq_of_mem x y z2 w hw2))
    have hunion : Q.biUnion id = Finset.univ := by
      ext z; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨xorCoset4 x y z, mem_image.mpr ⟨z, mem_univ z, rfl⟩, by simp [xorCoset4]⟩
    have hsum := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have h4 : ∀ C ∈ Q, C.card = 4 := by
      intro C hC; rcases mem_image.mp hC with ⟨z, _, rfl⟩; exact xorCoset4_card hx hy hxy z
    simp only [id_eq] at hsum
    rw [Finset.sum_congr rfl (fun C hC => h4 C hC), Finset.sum_const, smul_eq_mul] at hsum
    have hpow_split : 2 ^ d = 2 ^ (d - 2) * 4 := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hmul_eq : Q.card * 4 = 2 ^ (d - 2) * 4 := hsum.symm.trans hpow_split
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) hmul_eq
  refine not_hasBalancedRainbowProperty_of_Kab_base (by decide) (by omega) (by decide) c₀ ?_ ?_
  · rintro ⟨f, hf⟩
    let u0 := eV (f ⟨0, by omega⟩)
    let u1 := eV (f ⟨1, by omega⟩)
    let u2 := eV (f ⟨2, by omega⟩)
    let x : Fin (2 ^ d) := ⟨u1.val ^^^ u0.val, Nat.xor_lt_two_pow u1.isLt u0.isLt⟩
    let y : Fin (2 ^ d) := ⟨u2.val ^^^ u0.val, Nat.xor_lt_two_pow u2.isLt u0.isLt⟩
    have hx : x.val ≠ 0 := fun h => by
      have : u1 = u0 := (xor_fin_eq_iff u1 u0).mp h
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) : (⟨1, by omega⟩ : Fin (3 + b)) ≠ ⟨0, by omega⟩)) (eV.injective this)
    have hy : y.val ≠ 0 := fun h => by
      have : u2 = u0 := (xor_fin_eq_iff u2 u0).mp h
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0) : (⟨2, by omega⟩ : Fin (3 + b)) ≠ ⟨0, by omega⟩)) (eV.injective this)
    have hxy : x.val ≠ y.val := fun h => by
      have h12 : u1.val = u2.val := by
        have := congrArg (· ^^^ u0.val) h
        simpa [x, y, Nat.xor_assoc, Nat.xor_self] using this
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (3 + b)) ≠ ⟨2, by omega⟩)) (eV.injective (Fin.ext h12))
    let q : Fin b → Finset (Fin (2 ^ d)) := fun i =>
      xorCoset4 x y ⟨(eV (f ⟨3 + i.val, by omega⟩)).val ^^^ u0.val, Nat.xor_lt_two_pow (eV _).isLt u0.isLt⟩
    let cols : Fin b → Finset (Fin (2 ^ d)) := fun i =>
      let v := f ⟨3 + i.val, by omega⟩
      {⟨(c₀.color (f ⟨0, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨0, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨1, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨1, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨2, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨2, by omega⟩) v).isLt; omega⟩}
    have hcols_sub : ∀ i : Fin b, cols i ⊆ q i := fun i => by
      intro w hw
      let v := f ⟨3 + i.val, by omega⟩
      simp only [cols, q, xorCoset4, mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · left; apply Fin.ext; dsimp only; rw [hcol_xor _ _ (f.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]; exact Nat.xor_comm _ _
      · right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
        show u1.val ^^^ (eV v).val = (eV v).val ^^^ u0.val ^^^ (u1.val ^^^ u0.val)
        rw [Nat.xor_comm u1.val (eV v).val]
        calc (eV v).val ^^^ u1.val
            = (eV v).val ^^^ (u0.val ^^^ (u0.val ^^^ u1.val)) := by rw [← Nat.xor_assoc u0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ u0.val ^^^ (u1.val ^^^ u0.val) := by rw [Nat.xor_comm u0.val u1.val, ← Nat.xor_assoc]
      · right; right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp; omega))]
        show u2.val ^^^ (eV v).val = (eV v).val ^^^ u0.val ^^^ (u2.val ^^^ u0.val)
        rw [Nat.xor_comm u2.val (eV v).val]
        calc (eV v).val ^^^ u2.val
            = (eV v).val ^^^ (u0.val ^^^ (u0.val ^^^ u2.val)) := by rw [← Nat.xor_assoc u0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ u0.val ^^^ (u2.val ^^^ u0.val) := by rw [Nat.xor_comm u0.val u2.val, ← Nat.xor_assoc]
    have hcols_card : ∀ i : Fin b, (cols i).card = 3 := fun i => by
      have hadj : ∀ r : Fin 3, (graphKab 3 b).Adj ⟨r.val, by omega⟩ ⟨3 + i.val, by omega⟩ :=
        fun r => by simp [graphKab]
      have hne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          (c₀.color (f ⟨r₁.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 ≠
          (c₀.color (f ⟨r₂.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 := fun r₁ r₂ hr hc => by
        have hs := hf (hadj r₁) (hadj r₂) (Fin.ext (by omega))
        simp only [Sym2.eq_iff, Fin.ext_iff] at hs
        have : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h); omega
      dsimp only [cols]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [mem_singleton, Fin.ext_iff]; exact hne 1 2 (by decide)
      · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]
        exact ⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩
    have hq_inj : Function.Injective q := fun i l heq => by
      by_contra hne
      have hdisj : Disjoint (cols i) (cols l) := by
        rw [Finset.disjoint_left]; intro w hwi hwl
        simp only [cols, mem_insert, mem_singleton] at hwi hwl
        have hadj : ∀ (r : Fin 3) (t : Fin b), (graphKab 3 b).Adj ⟨r.val, by omega⟩ ⟨3 + t.val, by omega⟩ :=
          fun r t => by simp [graphKab]
        have hbad : ∀ (r₁ r₂ : Fin 3),
            (c₀.color (f ⟨r₁.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 =
            (c₀.color (f ⟨r₂.val, by omega⟩) (f ⟨3 + l.val, by omega⟩)).val + 1 → False := fun r₁ r₂ hc => by
          have hs := hf (hadj r₁ i) (hadj r₂ l) (Fin.ext (by omega))
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs
          have : i.val ≠ l.val := fun h => hne (Fin.ext h); omega
        rcases hwi with rfl | rfl | rfl <;> rcases hwl with hw | hw | hw
        · exact hbad 0 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 0 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 0 2 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 2 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 2 (by simpa using congrArg Fin.val hw)
      have hsub : cols i ∪ cols l ⊆ q i := Finset.union_subset (hcols_sub i) (heq ▸ hcols_sub l)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcols_card i, hcols_card l] at hcard
      have hq4 : (q i).card = 4 := xorCoset4_card hx hy hxy _
      omega
    have hb_le : b ≤ 2 ^ (d - 2) := by
      have hsub : Finset.univ.image q ⊆ Finset.univ.image (xorCoset4 x y) := by
        intro C hC; rcases mem_image.mp hC with ⟨i, _, rfl⟩
        exact mem_image.mpr ⟨_, mem_univ _, rfl⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin,
        hcard_cosets x y hx hy hxy] at hle
      exact hle
    have hpow_split : 2 ^ d = 2 ^ (d - 2) * 4 := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    omega
  · rintro ⟨f, hf⟩
    let w0 := eV (f ⟨0, by omega⟩)
    let u1 := eV (f ⟨1, by omega⟩)
    let u2 := eV (f ⟨2, by omega⟩)
    let x : Fin (2 ^ d) := ⟨u1.val ^^^ w0.val, Nat.xor_lt_two_pow u1.isLt w0.isLt⟩
    let y : Fin (2 ^ d) := ⟨u2.val ^^^ w0.val, Nat.xor_lt_two_pow u2.isLt w0.isLt⟩
    have hx : x.val ≠ 0 := fun h => by
      have : u1 = w0 := (xor_fin_eq_iff u1 w0).mp h
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) : (⟨1, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨0, by omega⟩)) (eV.injective this)
    have hy : y.val ≠ 0 := fun h => by
      have : u2 = w0 := (xor_fin_eq_iff u2 w0).mp h
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0) : (⟨2, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨0, by omega⟩)) (eV.injective this)
    have hxy : x.val ≠ y.val := fun h => by
      have h12 : u1.val = u2.val := by
        have := congrArg (· ^^^ w0.val) h
        simpa [x, y, Nat.xor_assoc, Nat.xor_self] using this
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨2, by omega⟩)) (eV.injective (Fin.ext h12))
    let q : Fin (b - 1) → Finset (Fin (2 ^ d)) := fun i =>
      xorCoset4 x y ⟨(eV (f ⟨3 + i.val, by omega⟩)).val ^^^ w0.val, Nat.xor_lt_two_pow (eV _).isLt w0.isLt⟩
    let cols : Fin (b - 1) → Finset (Fin (2 ^ d)) := fun i =>
      let v := f ⟨3 + i.val, by omega⟩
      {⟨(c₀.color (f ⟨0, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨0, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨1, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨1, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨2, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨2, by omega⟩) v).isLt; omega⟩}
    let zeroC : Finset (Fin (2 ^ d)) := xorCoset4 x y ⟨0, by omega⟩
    have hadj_e1 : (graphKabContract 3 b).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    have hadj_e2 : (graphKabContract 3 b).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ :=
      ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    have hadj_r : ∀ (r : Fin 3) (i : Fin (b - 1)),
        (graphKabContract 3 b).Adj ⟨r.val, by omega⟩ ⟨3 + i.val, by omega⟩ := fun r i => by
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      by_cases hr0 : r.val = 0
      · exact Or.inl hr0
      · exact Or.inr (Or.inr (by simp))
    have hcols_sub : ∀ i : Fin (b - 1), cols i ⊆ q i := fun i => by
      intro w hw
      let v := f ⟨3 + i.val, by omega⟩
      simp only [cols, q, xorCoset4, mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · left; apply Fin.ext; dsimp only; rw [hcol_xor _ _ (f.injective.ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]; exact Nat.xor_comm _ _
      · right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
        show u1.val ^^^ (eV v).val = (eV v).val ^^^ w0.val ^^^ (u1.val ^^^ w0.val)
        rw [Nat.xor_comm u1.val (eV v).val]
        calc (eV v).val ^^^ u1.val
            = (eV v).val ^^^ (w0.val ^^^ (w0.val ^^^ u1.val)) := by rw [← Nat.xor_assoc w0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ w0.val ^^^ (u1.val ^^^ w0.val) := by rw [Nat.xor_comm w0.val u1.val, ← Nat.xor_assoc]
      · right; right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp; omega))]
        show u2.val ^^^ (eV v).val = (eV v).val ^^^ w0.val ^^^ (u2.val ^^^ w0.val)
        rw [Nat.xor_comm u2.val (eV v).val]
        calc (eV v).val ^^^ u2.val
            = (eV v).val ^^^ (w0.val ^^^ (w0.val ^^^ u2.val)) := by rw [← Nat.xor_assoc w0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ w0.val ^^^ (u2.val ^^^ w0.val) := by rw [Nat.xor_comm w0.val u2.val, ← Nat.xor_assoc]
    have hcols_card : ∀ i : Fin (b - 1), (cols i).card = 3 := fun i => by
      have hne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          (c₀.color (f ⟨r₁.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 ≠
          (c₀.color (f ⟨r₂.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 := fun r₁ r₂ hr hc => by
        have hs := hf (hadj_r r₁ i) (hadj_r r₂ i) (Fin.ext (by omega))
        simp only [Sym2.eq_iff, Fin.ext_iff] at hs
        have : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h); omega
      dsimp only [cols]
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [mem_singleton, Fin.ext_iff]; exact hne 1 2 (by decide)
      · simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or]
        exact ⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩
    have hq_ne_zero : ∀ i : Fin (b - 1), q i ≠ zeroC := fun i heq => by
      have hxe : x ∈ zeroC := by simp [zeroC, xorCoset4]
      have hye : y ∈ zeroC := by simp [zeroC, xorCoset4]
      have hxy_disj : Disjoint (cols i) ({x, y} : Finset (Fin (2 ^ d))) := by
        rw [Finset.disjoint_left]; intro w hwi hwe
        simp only [cols, mem_insert, mem_singleton] at hwi hwe
        have hbad : ∀ (r : Fin 3),
            (c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 = x.val → False := fun r hc => by
          have hc1 := hcol_xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f.injective.ne (by simp))
          have hce : c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩) =
              c₀.color (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := Fin.ext (by
                have hxdef : x.val = u1.val ^^^ w0.val := rfl
                have hxc : x.val = w0.val ^^^ u1.val := hxdef.trans (Nat.xor_comm _ _)
                exact Nat.add_right_cancel (by rw [hc, hxc, ← hc1]))
          have hs := hf (hadj_r r i) hadj_e1 hce
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
        have hbad2 : ∀ (r : Fin 3),
            (c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 = y.val → False := fun r hc => by
          have hc2 := hcol_xor (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) (f.injective.ne (by simp))
          have hce : c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩) =
              c₀.color (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) := Fin.ext (by
                have hydef : y.val = u2.val ^^^ w0.val := rfl
                have hyc : y.val = w0.val ^^^ u2.val := hydef.trans (Nat.xor_comm _ _)
                exact Nat.add_right_cancel (by rw [hc, hyc, ← hc2]))
          have hs := hf (hadj_r r i) hadj_e2 hce
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
        rcases hwi with rfl | rfl | rfl <;> rcases hwe with hw | hw
        · exact hbad 0 (congrArg Fin.val hw)
        · exact hbad2 0 (congrArg Fin.val hw)
        · exact hbad 1 (congrArg Fin.val hw)
        · exact hbad2 1 (congrArg Fin.val hw)
        · exact hbad 2 (congrArg Fin.val hw)
        · exact hbad2 2 (congrArg Fin.val hw)
      have hsub : cols i ∪ {x, y} ⊆ zeroC :=
        Finset.union_subset (heq ▸ hcols_sub i) (fun w hw => by
          simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hxy_disj, hcols_card i,
        Finset.card_pair (fun h => hxy (congrArg Fin.val h))] at hcard
      have hz4 : zeroC.card = 4 := xorCoset4_card hx hy hxy _
      omega
    have hq_inj : Function.Injective q := fun i l heq => by
      by_contra hne
      have hdisj : Disjoint (cols i) (cols l) := by
        rw [Finset.disjoint_left]; intro w hwi hwl
        simp only [cols, mem_insert, mem_singleton] at hwi hwl
        have hbad : ∀ (r₁ r₂ : Fin 3),
            (c₀.color (f ⟨r₁.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 =
            (c₀.color (f ⟨r₂.val, by omega⟩) (f ⟨3 + l.val, by omega⟩)).val + 1 → False := fun r₁ r₂ hc => by
          have hs := hf (hadj_r r₁ i) (hadj_r r₂ l) (Fin.ext (by omega))
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs
          have : i.val ≠ l.val := fun h => hne (Fin.ext h); omega
        rcases hwi with rfl | rfl | rfl <;> rcases hwl with hw | hw | hw
        · exact hbad 0 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 0 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 0 2 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 1 2 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 0 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 1 (by simpa using congrArg Fin.val hw)
        · exact hbad 2 2 (by simpa using congrArg Fin.val hw)
      have hsub : cols i ∪ cols l ⊆ q i := Finset.union_subset (hcols_sub i) (heq ▸ hcols_sub l)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hcols_card i, hcols_card l] at hcard
      have hq4 : (q i).card = 4 := xorCoset4_card hx hy hxy _
      omega
    have hbm1_le : b - 1 ≤ 2 ^ (d - 2) - 1 := by
      have hsub : Finset.univ.image q ⊆ (Finset.univ.image (xorCoset4 x y)).erase zeroC := by
        intro C hC; rcases mem_image.mp hC with ⟨i, _, rfl⟩
        exact mem_erase.mpr ⟨hq_ne_zero i, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
      have hle := Finset.card_le_card hsub
      have hzm : zeroC ∈ Finset.univ.image (xorCoset4 x y) := mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
      rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin,
        Finset.card_erase_of_mem hzm, hcard_cosets x y hx hy hxy] at hle
      exact hle
    have hpow_split : 2 ^ d = 2 ^ (d - 2) * 4 := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    omega

/-- **Smallest Known 3-Degenerate Bipartite Counterexample**: `K_{3, 5}` (`v = 8, m = 15, d = 3`). -/
theorem not_hasBalancedRainbowProperty_K3_5 :
    ¬ HasBalancedRainbowProperty (graphKab 3 5) :=
  not_hasBalancedRainbowProperty_K3_f2d 2 (by decide)

end Degeneracy3

/-! ### Section 3: Degeneracy `d = 4` — `𝔽_3^{2j}` Subspace Coset-Packing (`K_{4, (3^{2j}-1)/8}`) -/

section Degeneracy4

open scoped Classical

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private def inHalf3 {d : ℕ} (v : Fin d → ZMod 3) : Prop :=
  ∃ i : Fin d, (∀ j : Fin d, j < i → v j = 0) ∧ v i = 1

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = -1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma inHalf3_spec {d : ℕ} {v : Fin d → ZMod 3} (hv : v ≠ 0) :
    inHalf3 v ↔ ¬ inHalf3 (-v) := by
  constructor
  · rintro ⟨i, hlt, hi⟩ ⟨i', hlt', hi'⟩
    rcases lt_trichotomy i i' with h | h | h
    · have := hlt' i h; simp [hi] at this
    · subst h; simp [hi] at hi'; exact absurd hi' (by decide)
    · have := hlt i' h; simp [this] at hi'
  · intro hnot
    have hex : ∃ i : Fin d, v i ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    let S := Finset.univ.filter (fun i : Fin d => v i ≠ 0)
    have hSne : S.Nonempty := by
      rcases hex with ⟨i, hi⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
    let i0 := S.min' hSne
    have hi0_ne : v i0 ≠ 0 := (mem_filter.mp (Finset.min'_mem S hSne)).2
    have hlt : ∀ j : Fin d, j < i0 → v j = 0 := fun j hj => by
      by_contra hne
      exact not_le_of_gt hj (Finset.min'_le S j (mem_filter.mpr ⟨mem_univ j, hne⟩))
    rcases zmod3_cases (v i0) with h0 | h1 | hn1
    · exact absurd h0 hi0_ne
    · exact ⟨i0, hlt, h1⟩
    · exfalso; exact hnot ⟨i0, fun j hj => by simp [hlt j hj], by simp [hn1]⟩

private lemma not_inHalf3_zero (d : ℕ) : ¬ inHalf3 (0 : Fin d → ZMod 3) := by
  rintro ⟨i, _, hi⟩; simp at hi

private noncomputable def canon3 {d : ℕ} (v : Fin d → ZMod 3) : Fin d → ZMod 3 :=
  if inHalf3 v then v else -v

private lemma canon3_neg {d : ℕ} (v : Fin d → ZMod 3) : canon3 (-v) = canon3 v := by
  by_cases hv : v = 0
  · simp [hv, canon3]
  · unfold canon3
    by_cases h : inHalf3 v
    · simp [h, (inHalf3_spec hv).mp h]
    · have hn : inHalf3 (-v) := by by_contra hnn; exact h ((inHalf3_spec hv).mpr hnn)
      simp [h, hn]

private lemma canon3_in_half {d : ℕ} {v : Fin d → ZMod 3} (hv : v ≠ 0) : inHalf3 (canon3 v) := by
  unfold canon3; split_ifs with h
  · exact h
  · by_contra hnn; exact h ((inHalf3_spec hv).mpr hnn)

private lemma canon3_eq_self_or_neg {d : ℕ} (v : Fin d → ZMod 3) :
    canon3 v = v ∨ canon3 v = -v := by
  unfold canon3; split_ifs <;> simp

private lemma canon3_eq_iff {d : ℕ} (v₁ v₂ : Fin d → ZMod 3) :
    canon3 v₁ = canon3 v₂ ↔ v₁ = v₂ ∨ v₁ = -v₂ := by
  constructor
  · intro h
    rcases canon3_eq_self_or_neg v₁ with h1 | h1 <;>
    rcases canon3_eq_self_or_neg v₂ with h2 | h2
    · rw [h1, h2] at h; exact Or.inl h
    · rw [h1, h2] at h; exact Or.inr h
    · rw [h1, h2] at h; exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · rw [h1, h2] at h; exact Or.inl (neg_inj.mp h)
  · rintro (rfl | rfl)
    · rfl
    · exact canon3_neg v₂

private lemma zmod3_vec_ne_neg {d : ℕ} {v : Fin d → ZMod 3} (hv : v ≠ 0) : v ≠ -v := by
  intro h; apply hv; funext i
  have : ∀ x : ZMod 3, x = -x → x = 0 := by decide
  exact this (v i) (congrFun h i)

private lemma card_inHalf3_filter {d : ℕ}
    (S : Finset (Fin d → ZMod 3)) (h0 : (0 : Fin d → ZMod 3) ∈ S)
    (hneg : ∀ v ∈ S, -v ∈ S) :
    (S.filter inHalf3).card = (S.card - 1) / 2 := by
  let A := S.filter inHalf3
  let B := S.filter (fun v => v ≠ 0 ∧ ¬ inHalf3 v)
  have hbij : B.card = A.card := by
    refine Finset.card_bij (fun v _ => -v) ?_ ?_ ?_
    · intro v hv; simp only [B, A, mem_filter] at hv ⊢
      exact ⟨hneg v hv.1, by by_contra hnn; exact hv.2.2 ((inHalf3_spec hv.2.1).mpr hnn)⟩
    · intro _ _ _ _ h; exact neg_inj.mp h
    · intro v hv; simp only [A, B, mem_filter] at hv ⊢
      have hne : v ≠ 0 := fun he => by subst he; exact not_inHalf3_zero d hv.2
      exact ⟨-v, ⟨hneg v hv.1, neg_ne_zero.mpr hne, (inHalf3_spec hne).mp hv.2⟩, neg_neg v⟩
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro v h1 h2; exact (mem_filter.mp h2).2.2 (mem_filter.mp h1).2
  have hunion : A ∪ B = S.erase 0 := by
    ext v; simp only [mem_union, A, B, mem_filter, mem_erase]
    constructor
    · rintro (⟨hS, hh⟩ | ⟨hS, hne, _⟩)
      · exact ⟨fun he => by subst he; exact not_inHalf3_zero d hh, hS⟩
      · exact ⟨hne, hS⟩
    · rintro ⟨hne, hS⟩
      by_cases hh : inHalf3 v
      · exact Or.inl ⟨hS, hh⟩
      · exact Or.inr ⟨hS, hne, hh⟩
  have htot := Finset.card_union_of_disjoint hdisj
  rw [hunion, hbij, Finset.card_erase_of_mem h0] at htot
  change A.card = (S.card - 1) / 2
  omega

private lemma card_half3_nz_coset {d : ℕ} (W : Submodule (ZMod 3) (Fin d → ZMod 3))
    {a : Fin d → ZMod 3} (ha : a ∉ W) :
    (Finset.univ.filter (fun v : Fin d → ZMod 3 =>
      inHalf3 v ∧ (v - a ∈ W ∨ v + a ∈ W))).card = Fintype.card W := by
  let S := Finset.univ.filter (fun v : Fin d → ZMod 3 => v - a ∈ W)
  have hS_card : S.card = Fintype.card W := by
    refine Finset.card_bij (fun v hv => ⟨v - a, (mem_filter.mp hv).2⟩) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro _ _ _ _ h; exact sub_left_injective (congrArg Subtype.val h)
    · rintro ⟨w, hw⟩ _
      exact ⟨a + w, mem_filter.mpr ⟨mem_univ _, by simpa using hw⟩, by ext i; simp⟩
  rw [← hS_card]
  refine Finset.card_bij (fun v _ => if v - a ∈ W then v else -v) ?_ ?_ ?_
  · intro v hv; simp only [S, mem_filter, mem_univ, true_and] at hv ⊢
    by_cases hc : v - a ∈ W
    · simp [hc]
    · simp only [if_neg hc]
      have : -v - a = -(v + a) := by abel
      rw [this]; exact W.neg_mem (hv.2.resolve_left hc)
  · intro v₁ hv₁ v₂ hv₂ heq; simp only [mem_filter, mem_univ, true_and] at hv₁ hv₂
    by_cases c1 : v₁ - a ∈ W <;> by_cases c2 : v₂ - a ∈ W
    · simp [c1, c2] at heq; exact heq
    · simp [c1, c2] at heq
      have hne1 : v₁ ≠ 0 := fun h0 => by subst h0; exact ha (by simpa using W.neg_mem c1)
      have hneg1 := (inHalf3_spec hne1).mp hv₁.1; rw [heq, neg_neg] at hneg1; exact absurd hv₂.1 hneg1
    · simp [c1, c2] at heq
      have hne2 : v₂ ≠ 0 := fun h0 => by subst h0; exact ha (by simpa using W.neg_mem c2)
      have hneg2 := (inHalf3_spec hne2).mp hv₂.1; rw [← heq, neg_neg] at hneg2; exact absurd hv₁.1 hneg2
    · simp [c1, c2] at heq; exact heq
  · intro w hw; simp only [S, mem_filter, mem_univ, true_and] at hw ⊢
    have hw_ne : w ≠ 0 := fun h0 => by subst h0; exact ha (by simpa using W.neg_mem hw)
    by_cases hh : inHalf3 w
    · exact ⟨w, ⟨hh, Or.inl hw⟩, by simp [hw]⟩
    · have hnh : inHalf3 (-w) := by by_contra hnn; exact hh ((inHalf3_spec hw_ne).mpr hnn)
      have hn_not : -w - a ∉ W := fun hc => by
        have hsum := W.add_mem hw hc
        have : (w - a) + (-w - a) = -((2 : ZMod 3) • a) := by funext i; dsimp; ring
        rw [this] at hsum
        have h2a : (2 : ZMod 3) • a ∈ W := by simpa using W.neg_mem hsum
        have haW : a ∈ W := by
          have := W.smul_mem (2 : ZMod 3) h2a
          have he : (2 : ZMod 3) • ((2 : ZMod 3) • a) = a := by
            funext i; change (2 : ZMod 3) * ((2 : ZMod 3) * a i) = a i
            calc (2 : ZMod 3) * ((2 : ZMod 3) * a i) = ((2 : ZMod 3) * 2) * a i := by ring
              _ = 1 * a i := by rw [show (2 : ZMod 3) * 2 = 1 by decide]
              _ = a i := one_mul (a i)
          rwa [he] at this
        exact ha haW
      have hn_pa : -w + a ∈ W := by
        have : -w + a = -(w - a) := by abel
        rw [this]; exact W.neg_mem hw
      exact ⟨-w, ⟨hnh, Or.inr hn_pa⟩, by simp only [if_neg hn_not, neg_neg]⟩

/-- **Degeneracy `d = 4` Universal Disproof (`𝔽_3^{2j}`)**:
For every `j ≥ 2`, `K_{4, (3^{2j}-1)/8}` fails the balanced rainbow property (`#811`). -/
theorem not_hasBalancedRainbowProperty_K4_f3d (j : ℕ) (hj : 2 ≤ j) :
    ¬ HasBalancedRainbowProperty (graphKab 4 ((3 ^ (2 * j) - 1) / 8)) := by
  set d := 2 * j with hd_def
  have hdiv : 8 ∣ 3 ^ d - 1 := by
    have : 3 ^ d = 9 ^ j := by rw [hd_def, pow_mul]; norm_num
    rw [this]
    have h9 : ∀ n, 9 ^ n % 8 = 1 := fun n => by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have := h9 j
    omega
  set b := (3 ^ d - 1) / 8 with hb_def
  have h8b : 8 * b = 3 ^ d - 1 := Nat.mul_div_cancel' hdiv
  have hpow : 81 ≤ 3 ^ d := by
    have : 3 ^ 4 ≤ 3 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using this
  have hb_ge10 : 10 ≤ b := by omega
  have hN_eq : 4 * b * 2 + 1 = 3 ^ d := by omega
  have hm_eq : (3 ^ d - 1) / 2 = 4 * b := by omega
  let V := Fin d → ZMod 3
  let P3 : Finset V := Finset.univ.filter inHalf3
  have hcard_P3 : P3.card = 4 * b := by
    have h := card_inHalf3_filter (Finset.univ : Finset V) (mem_univ 0) (fun _ _ => mem_univ _)
    rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at h
    rw [h, hm_eq]
  have hP3_ne : P3.Nonempty := Finset.card_pos.mp (by rw [hcard_P3]; omega)
  let d0 : {v : V // v ∈ P3} := ⟨hP3_ne.choose, hP3_ne.choose_spec⟩
  let eV : Fin (4 * b * 2 + 1) ≃ V :=
    (finCongr hN_eq).trans (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin])).symm
  let eC : {v : V // v ∈ P3} ≃ Fin (4 * b) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard_P3])
  let col : V → V → {v : V // v ∈ P3} := fun u v =>
    if h : v - u = 0 then d0
    else ⟨canon3 (v - u), mem_filter.mpr ⟨mem_univ _, canon3_in_half h⟩⟩
  have hsym : ∀ u v, col u v = col v u := fun u v => by
    dsimp only [col]
    by_cases h : v - u = 0
    · have h' : u - v = 0 := by rw [← neg_sub v u, h, neg_zero]
      simp [h, h']
    · have h' : u - v ≠ 0 := by rw [← neg_sub v u]; exact neg_ne_zero.mpr h
      simp only [dif_neg h, dif_neg h', Subtype.mk.injEq]
      rw [← neg_sub v u, canon3_neg]
  have hdeg : ∀ u (p : {v : V // v ∈ P3}),
      (Finset.univ.filter (fun v : V => v ≠ u ∧ col u v = p)).card = 2 := fun u p => by
    have hp_h : inHalf3 p.1 := (mem_filter.mp p.2).2
    have hp_ne : p.1 ≠ 0 := fun h0 => by rw [h0] at hp_h; exact not_inHalf3_zero d hp_h
    have hp_canon : canon3 p.1 = p.1 := by unfold canon3; simp [hp_h]
    have hset : Finset.univ.filter (fun v : V => v ≠ u ∧ col u v = p) = {u + p.1, u - p.1} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hne, hc⟩
        have hsub : v - u ≠ 0 := sub_ne_zero.mpr hne
        simp only [col, dif_neg hsub, Subtype.ext_iff] at hc
        rw [← hp_canon, canon3_eq_iff] at hc
        rcases hc with h1 | h2
        · left; rw [← h1]; abel
        · right; rw [eq_sub_iff_add_eq, eq_add_of_sub_eq h2]; abel
      · rintro (rfl | rfl)
        · refine ⟨fun h => hp_ne (by
            have := congrArg (· - u) h; simpa using this), ?_⟩
          have hsub : u + p.1 - u ≠ 0 := by simpa using hp_ne
          simp only [col, dif_neg hsub, Subtype.ext_iff]
          have : u + p.1 - u = p.1 := by abel
          rw [this, hp_canon]
        · refine ⟨fun h => hp_ne (by
            have := congrArg (u - ·) h; simpa using this), ?_⟩
          have hsub : u - p.1 - u ≠ 0 := by
            have : u - p.1 - u = -p.1 := by abel
            rw [this]; exact neg_ne_zero.mpr hp_ne
          simp only [col, dif_neg hsub, Subtype.ext_iff]
          have : u - p.1 - u = -p.1 := by abel
          rw [this, canon3_neg, hp_canon]
    have hne_pair : u + p.1 ≠ u - p.1 := fun h =>
      zmod3_vec_ne_neg hp_ne (by
        have := congrArg (· - u) h
        simpa [add_sub_cancel_left, sub_eq_add_neg, add_assoc] using this)
    rw [hset, Finset.card_pair hne_pair]
  let c₀ := transportColoring eV eC col hsym hdeg
  have hcoset_bound : ∀ (u0 u1 u2 u3 : V)
      (W : Submodule (ZMod 3) V)
      (hW_mem : u1 - u0 ∈ W ∧ u2 - u0 ∈ W ∧ u3 - u0 ∈ W)
      (hk_ge : 2 ≤ Module.finrank (ZMod 3) W),
      ∃ (Q : Finset (Finset {v : V // v ∈ P3})) (q0 : Finset {v : V // v ∈ P3}),
        q0 ∈ Q ∧
        (∀ x : {v : V // v ∈ P3}, x ∈ q0 ↔ x.1 ∈ W) ∧
        (∀ C ∈ Q, C ≠ q0 → C.card = 3 ^ Module.finrank (ZMod 3) W) ∧
        q0.card = (3 ^ Module.finrank (ZMod 3) W - 1) / 2 ∧
        (Q.erase q0).card = (3 ^ (d - Module.finrank (ZMod 3) W) - 1) / 2 ∧
        (∀ v : V, v ≠ u0 → v ≠ u1 → v ≠ u2 → v ≠ u3 →
          ∃ C ∈ Q, col u0 v ∈ C ∧ col u1 v ∈ C ∧ col u2 v ∈ C ∧ col u3 v ∈ C) := by
    intro u0 u1 u2 u3 W hW_mem hk_ge
    let π : V →ₗ[ZMod 3] V ⧸ W := Submodule.mkQ W
    let classOf : V → Finset {v : V // v ∈ P3} := fun a =>
      Finset.univ.filter (fun x : {v : V // v ∈ P3} => π x.1 = π a ∨ π x.1 = -π a)
    let q0 := classOf 0
    let Q := (Finset.univ : Finset {v : V // v ∈ P3}).image (fun x => classOf x.1)
    let bW := Module.finBasis (ZMod 3) W
    have hcard_W : Fintype.card W = 3 ^ Module.finrank (ZMod 3) W := by
      rw [Fintype.card_congr bW.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have hq0_iff : ∀ x : {v : V // v ∈ P3}, x ∈ q0 ↔ x.1 ∈ W := fun x => by
      simp only [q0, classOf, mem_filter, mem_univ, true_and, map_zero, neg_zero, or_self]
      exact Submodule.Quotient.mk_eq_zero W
    have hq0_card : q0.card = (3 ^ Module.finrank (ZMod 3) W - 1) / 2 := by
      let Wfin : Finset V := Finset.univ.filter (fun v : V => v ∈ W)
      have hbij : q0.card = (Wfin.filter inHalf3).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (hq0_iff x).mp hx⟩, (mem_filter.mp x.2).2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv; rcases mem_filter.mp hv with ⟨hW, hh⟩
          exact ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hh⟩⟩, (hq0_iff _).mpr (mem_filter.mp hW).2, rfl⟩
      rw [hbij, card_inHalf3_filter Wfin (mem_filter.mpr ⟨mem_univ _, W.zero_mem⟩)
        (fun v hv => mem_filter.mpr ⟨mem_univ _, W.neg_mem (mem_filter.mp hv).2⟩)]
      have hWf : Wfin.card = Fintype.card W := by
        refine Finset.card_bij (fun v hv => ⟨v, (mem_filter.mp hv).2⟩) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro _ _ _ _ h; exact congrArg Subtype.val h
        · rintro ⟨v, hv⟩ _; exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩, rfl⟩
      rw [hWf, hcard_W]
    have hmem_Q : ∀ x : {v : V // v ∈ P3}, ∃ C ∈ Q, x ∈ C := fun x =>
      ⟨classOf x.1, mem_image.mpr ⟨x, mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩⟩
    have hclass_eq : ∀ a b : V, (π a = π b ∨ π a = -π b) → classOf a = classOf b := by
      intro a b hab; ext x; simp only [classOf, mem_filter, mem_univ, true_and]
      rcases hab with h | h <;> rw [h]
      simp [neg_neg, or_comm]
    have hdisj : (Q : Set (Finset {v : V // v ∈ P3})).PairwiseDisjoint id := by
      intro C1 hC1 C2 hC2 hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases mem_image.mp hC1 with ⟨a, _, rfl⟩
      rcases mem_image.mp hC2 with ⟨b, _, rfl⟩
      have ha := (mem_filter.mp hx1).2; have hb := (mem_filter.mp hx2).2
      apply hne; apply hclass_eq a.1 b.1
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · left; rw [← ha, hb]
      · right; rw [← ha, hb]
      · right; exact neg_eq_iff_eq_neg.mp (ha.symm.trans hb)
      · left; exact neg_inj.mp (ha.symm.trans hb)
    have hq0_mem : q0 ∈ Q := by
      have h0 : ∃ x : {v : V // v ∈ P3}, x.1 ∈ W := by
        by_contra hall; push Not at hall
        have : q0.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
          hall x ((hq0_iff x).mp hx))
        rw [hq0_card] at this
        have : 9 ≤ 3 ^ Module.finrank (ZMod 3) W := by
          calc 9 = 3 ^ 2 := by norm_num
            _ ≤ 3 ^ Module.finrank (ZMod 3) W := Nat.pow_le_pow_right (by decide) hk_ge
        omega
      rcases h0 with ⟨x0, hx0⟩
      exact mem_image.mpr ⟨x0, mem_univ _,
        hclass_eq x0.1 0 (Or.inl (by rw [map_zero]; exact (Submodule.Quotient.mk_eq_zero W).mpr hx0))⟩
    have hnz_card : ∀ C ∈ Q, C ≠ q0 → C.card = 3 ^ Module.finrank (ZMod 3) W := by
      intro C hC hne; rcases mem_image.mp hC with ⟨a, _, rfl⟩
      have ha_not : a.1 ∉ W := fun hW => hne (hclass_eq a.1 0
        (Or.inl (by rw [map_zero]; exact (Submodule.Quotient.mk_eq_zero W).mpr hW)))
      have hbij : (classOf a.1).card =
          (Finset.univ.filter (fun v : V => inHalf3 v ∧ (v - a.1 ∈ W ∨ v + a.1 ∈ W))).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp x.2).2, ?_⟩
          rcases (mem_filter.mp hx).2 with h1 | h2
          · left; exact (Submodule.Quotient.mk_eq_zero W).mp (show π (x.1 - a.1) = 0 by rw [map_sub, h1, sub_self])
          · right; exact (Submodule.Quotient.mk_eq_zero W).mp (show π (x.1 + a.1) = 0 by rw [map_add, h2, neg_add_cancel])
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro v hv; rcases mem_filter.mp hv with ⟨_, hh, h12⟩
          refine ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hh⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
          rcases h12 with h1 | h2
          · left; exact sub_eq_zero.mp (by rw [← map_sub]; exact (Submodule.Quotient.mk_eq_zero W).mpr h1)
          · right; exact eq_neg_of_add_eq_zero_left (by rw [← map_add]; exact (Submodule.Quotient.mk_eq_zero W).mpr h2)
      rw [hbij, card_half3_nz_coset W ha_not, hcard_W]
    have hQ_erase_card : (Q.erase q0).card = (3 ^ (d - Module.finrank (ZMod 3) W) - 1) / 2 := by
      have hunion : Q.biUnion id = Finset.univ := by
        ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true]; exact hmem_Q x
      have hsum := Finset.card_biUnion hdisj
      rw [hunion, Finset.card_univ, Fintype.card_coe, hcard_P3] at hsum
      simp only [id_eq] at hsum
      rw [← Finset.add_sum_erase Q _ hq0_mem] at hsum
      have hsum_nz : ∑ C ∈ Q.erase q0, C.card = (Q.erase q0).card * 3 ^ Module.finrank (ZMod 3) W := by
        rw [Finset.sum_congr rfl (fun C hC => hnz_card C (mem_erase.mp hC).2 (mem_erase.mp hC).1),
          Finset.sum_const, smul_eq_mul]
      rw [hq0_card, hsum_nz] at hsum
      have hk_le_d : Module.finrank (ZMod 3) W ≤ d := by
        have := Submodule.finrank_le W; simpa [V] using this
      have hpow_d : 3 ^ d = 3 ^ (d - Module.finrank (ZMod 3) W) * 3 ^ Module.finrank (ZMod 3) W := by
        rw [← pow_add]; congr 1; omega
      have hpos : 0 < 3 ^ Module.finrank (ZMod 3) W := by positivity
      have hodd_k : 3 ^ Module.finrank (ZMod 3) W % 2 = 1 := by
        have : ∀ n, 3 ^ n % 2 = 1 := fun n => by induction n with | zero => simp | succ n ih => rw [pow_succ]; omega
        exact this _
      have hmul : 2 * (Q.erase q0).card * 3 ^ Module.finrank (ZMod 3) W =
          (3 ^ (d - Module.finrank (ZMod 3) W) - 1) * 3 ^ Module.finrank (ZMod 3) W := by
        have h1' : 2 * q0.card = 3 ^ Module.finrank (ZMod 3) W - 1 := by rw [hq0_card]; omega
        have h2' : 2 * (4 * b) = 3 ^ d - 1 := by omega
        have h3' : 2 * q0.card + 2 * ((Q.erase q0).card * 3 ^ Module.finrank (ZMod 3) W) = 3 ^ d - 1 := by omega
        rw [h1'] at h3'
        have h4' : 2 * (Q.erase q0).card * 3 ^ Module.finrank (ZMod 3) W + 3 ^ Module.finrank (ZMod 3) W = 3 ^ d := by
          linarith [Nat.sub_add_cancel (show 1 ≤ 3 ^ Module.finrank (ZMod 3) W by omega),
                    Nat.sub_add_cancel (show 1 ≤ 3 ^ d by omega)]
        rw [hpow_d] at h4'
        have h5' : 1 ≤ 3 ^ (d - Module.finrank (ZMod 3) W) := Nat.one_le_pow _ _ (by decide)
        rw [Nat.sub_mul, one_mul]; omega
      have h2eq : 2 * (Q.erase q0).card = 3 ^ (d - Module.finrank (ZMod 3) W) - 1 :=
        Nat.eq_of_mul_eq_mul_right hpos hmul
      omega
    have hcols_same : ∀ v : V, v ≠ u0 → v ≠ u1 → v ≠ u2 → v ≠ u3 →
        ∃ C ∈ Q, col u0 v ∈ C ∧ col u1 v ∈ C ∧ col u2 v ∈ C ∧ col u3 v ∈ C := by
      intro v h0 h1 h2 h3
      refine ⟨classOf (v - u0), ?_, ?_, ?_, ?_, ?_⟩
      · let hx : {v : V // v ∈ P3} := col u0 v
        have : classOf hx.1 = classOf (v - u0) := by
          apply hclass_eq
          have hvx : hx.1 = canon3 (v - u0) := by
            change (col u0 v).1 = canon3 (v - u0)
            dsimp [col]; rw [dif_neg (sub_ne_zero.mpr h0)]
          rw [hvx]
          rcases canon3_eq_self_or_neg (v - u0) with hc | hc
          · left; rw [hc]
          · right; rw [hc, map_neg]
        exact this ▸ mem_image.mpr ⟨hx, mem_univ _, rfl⟩
      · simp only [classOf, mem_filter, mem_univ, true_and, col, dif_neg (sub_ne_zero.mpr h0)]
        rcases canon3_eq_self_or_neg (v - u0) with hc | hc
        · left; rw [hc]
        · right; rw [hc, map_neg]
      · simp only [classOf, mem_filter, mem_univ, true_and, col, dif_neg (sub_ne_zero.mpr h1)]
        have hπ : π (v - u1) = π (v - u0) := by
          have he : v - u1 = (v - u0) - (u1 - u0) := by abel
          have h0' : π (u1 - u0) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW_mem.1
          rw [he, map_sub, h0', sub_zero]
        rcases canon3_eq_self_or_neg (v - u1) with hc | hc
        · left; rw [hc, hπ]
        · right; rw [hc, map_neg, hπ]
      · simp only [classOf, mem_filter, mem_univ, true_and, col, dif_neg (sub_ne_zero.mpr h2)]
        have hπ : π (v - u2) = π (v - u0) := by
          have he : v - u2 = (v - u0) - (u2 - u0) := by abel
          have h0' : π (u2 - u0) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW_mem.2.1
          rw [he, map_sub, h0', sub_zero]
        rcases canon3_eq_self_or_neg (v - u2) with hc | hc
        · left; rw [hc, hπ]
        · right; rw [hc, map_neg, hπ]
      · simp only [classOf, mem_filter, mem_univ, true_and, col, dif_neg (sub_ne_zero.mpr h3)]
        have hπ : π (v - u3) = π (v - u0) := by
          have he : v - u3 = (v - u0) - (u3 - u0) := by abel
          have h0' : π (u3 - u0) = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hW_mem.2.2
          rw [he, map_sub, h0', sub_zero]
        rcases canon3_eq_self_or_neg (v - u3) with hc | hc
        · left; rw [hc, hπ]
        · right; rw [hc, map_neg, hπ]
    exact ⟨Q, q0, hq0_mem, hq0_iff, hnz_card, hq0_card, hQ_erase_card, hcols_same⟩
  have hfinrank_span3 : ∀ (x y z : V), x ≠ 0 → y ≠ 0 → z ≠ 0 → x ≠ y → x ≠ z → y ≠ z →
      2 ≤ Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({x, y, z} : Set V)) ∧
      Module.finrank (ZMod 3) (Submodule.span (ZMod 3) ({x, y, z} : Set V)) ≤ 3 := by
    intro x y z hx hy hz hxy hxz hyz
    let W := Submodule.span (ZMod 3) ({x, y, z} : Set V)
    let bW := Module.finBasis (ZMod 3) W
    have hcard_W : Fintype.card W = 3 ^ Module.finrank (ZMod 3) W := by
      rw [Fintype.card_congr bW.equivFun.toEquiv, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have h4_le : 4 ≤ Fintype.card W := by
      let S : Finset W := {⟨0, W.zero_mem⟩, ⟨x, Submodule.subset_span (by simp)⟩,
        ⟨y, Submodule.subset_span (by simp)⟩, ⟨z, Submodule.subset_span (by simp)⟩}
      have hSc : S.card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Subtype.ext_iff, hyz]
        · simp [Subtype.ext_iff, hxy, hxz]
        · simp [Subtype.ext_iff, hx.symm, hy.symm, hz.symm]
      calc 4 = S.card := hSc.symm
        _ ≤ Fintype.card W := Finset.card_le_univ S
    have hk_ge : 2 ≤ Module.finrank (ZMod 3) W := by
      by_contra hlt; push Not at hlt
      have hle3 : 3 ^ Module.finrank (ZMod 3) W ≤ 3 := by
        calc 3 ^ Module.finrank (ZMod 3) W ≤ 3 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
          _ = 3 := by norm_num
      omega
    have hk_le : Module.finrank (ZMod 3) W ≤ 3 := by
      have hle := finrank_span_le_card (R := ZMod 3) ({x, y, z} : Set V)
      refine le_trans hle ?_
      have heq : (({x, y, z} : Set V).toFinset) = ({x, y, z} : Finset V) := by
        ext v; simp
      rw [heq]
      exact Finset.card_le_three (a := x) (b := y) (c := z)
    exact ⟨hk_ge, hk_le⟩
  refine not_hasBalancedRainbowProperty_of_Kab_base (by decide) (by omega) (by decide) c₀ ?_ ?_
  · rw [hasRainbow_transport_iff]
    rintro ⟨f, hf⟩
    let u0 := f ⟨0, by omega⟩; let u1 := f ⟨1, by omega⟩
    let u2 := f ⟨2, by omega⟩; let u3 := f ⟨3, by omega⟩
    have ⟨hk_ge, hk_le⟩ := hfinrank_span3 (u1 - u0) (u2 - u0) (u3 - u0)
      (sub_ne_zero.mpr (f.injective.ne (by simp))) (sub_ne_zero.mpr (f.injective.ne (by simp)))
      (sub_ne_zero.mpr (f.injective.ne (by simp)))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (4 + b)) ≠ ⟨2, by omega⟩) (sub_left_inj.mp h))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 3) : (⟨1, by omega⟩ : Fin (4 + b)) ≠ ⟨3, by omega⟩) (sub_left_inj.mp h))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 3) : (⟨2, by omega⟩ : Fin (4 + b)) ≠ ⟨3, by omega⟩) (sub_left_inj.mp h))
    let W := Submodule.span (ZMod 3) ({u1 - u0, u2 - u0, u3 - u0} : Set V)
    rcases hcoset_bound u0 u1 u2 u3 W
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      hk_ge with ⟨Q, q0, hq0_mem, _, hnz_card, hq0_card, hQ_er_card, hcols_same⟩
    set k := Module.finrank (ZMod 3) W
    have hadj : ∀ (r : Fin 4) (i : Fin b), (graphKab 4 b).Adj ⟨r.val, by omega⟩ ⟨4 + i.val, by omega⟩ :=
      fun r i => by simp [graphKab]
    let cOf : Fin b → Finset {v : V // v ∈ P3} := fun i =>
      (hcols_same (f ⟨4 + i.val, by omega⟩)
        (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega))
        (f.injective.ne (by simp [Fin.ext_iff]; omega)) (f.injective.ne (by simp [Fin.ext_iff]; omega))).choose
    have hcOf_spec : ∀ i : Fin b, cOf i ∈ Q ∧
        col u0 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧ col u1 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧
        col u2 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧ col u3 (f ⟨4 + i.val, by omega⟩) ∈ cOf i :=
      fun i => (hcols_same (f ⟨4 + i.val, by omega⟩)
        (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega))
        (f.injective.ne (by simp [Fin.ext_iff]; omega)) (f.injective.ne (by simp [Fin.ext_iff]; omega))).choose_spec
    have hcol_ne : ∀ (r₁ r₂ : Fin 4) (i l : Fin b), i ≠ l →
        col (f ⟨r₁.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) =
        col (f ⟨r₂.val, by omega⟩) (f ⟨4 + l.val, by omega⟩) → False := fun r₁ r₂ i l hil hc => by
      have hs := hf (hadj r₁ i) (hadj r₂ l) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs
      have : i.val ≠ l.val := fun h => hil (Fin.ext h); omega
    have hfib_le : ∀ C ∈ Q, 4 * (Finset.univ.filter (fun i : Fin b => cOf i = C)).card ≤ C.card := by
      intro C _
      let I := Finset.univ.filter (fun i : Fin b => cOf i = C)
      let S := I.biUnion (fun i =>
        ({col u0 (f ⟨4 + i.val, by omega⟩), col u1 (f ⟨4 + i.val, by omega⟩),
          col u2 (f ⟨4 + i.val, by omega⟩), col u3 (f ⟨4 + i.val, by omega⟩)} : Finset {v : V // v ∈ P3}))
      have hsub : S ⊆ C := by
        intro x hx; rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        rw [← (mem_filter.mp hi).2]; have hs := hcOf_spec i
        simp only [mem_insert, mem_singleton] at hxi
        rcases hxi with rfl | rfl | rfl | rfl
        · exact hs.2.1
        · exact hs.2.2.1
        · exact hs.2.2.2.1
        · exact hs.2.2.2.2
      have hSc : S.card = 4 * I.card := by
        rw [Finset.card_biUnion]
        · have h4 : ∀ i ∈ I, ({col u0 (f ⟨4 + i.val, by omega⟩), col u1 (f ⟨4 + i.val, by omega⟩),
              col u2 (f ⟨4 + i.val, by omega⟩), col u3 (f ⟨4 + i.val, by omega⟩)} : Finset {v : V // v ∈ P3}).card = 4 := by
            intro i _
            have hne : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ →
                col (f ⟨r₁.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) ≠
                col (f ⟨r₂.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) := fun r₁ r₂ hr hc => by
              have hs := hf (hadj r₁ i) (hadj r₂ i) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs
              have : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h); omega
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [mem_singleton]; exact hne 2 3 (by decide)
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩
          rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro i _ l _ hil; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hxi hxl
          simp only [mem_insert, mem_singleton] at hxi hxl
          rcases hxi with rfl | rfl | rfl | rfl <;> rcases hxl with h | h | h | h
          · exact hcol_ne 0 0 i l hil h
          · exact hcol_ne 0 1 i l hil h
          · exact hcol_ne 0 2 i l hil h
          · exact hcol_ne 0 3 i l hil h
          · exact hcol_ne 1 0 i l hil h
          · exact hcol_ne 1 1 i l hil h
          · exact hcol_ne 1 2 i l hil h
          · exact hcol_ne 1 3 i l hil h
          · exact hcol_ne 2 0 i l hil h
          · exact hcol_ne 2 1 i l hil h
          · exact hcol_ne 2 2 i l hil h
          · exact hcol_ne 2 3 i l hil h
          · exact hcol_ne 3 0 i l hil h
          · exact hcol_ne 3 1 i l hil h
          · exact hcol_ne 3 2 i l hil h
          · exact hcol_ne 3 3 i l hil h
      rw [← hSc]; exact Finset.card_le_card hsub
    have hb_le : b ≤ ∑ C ∈ Q, C.card / 4 := by
      calc b = (Finset.univ : Finset (Fin b)).card := by simp
        _ = ∑ C ∈ Q, (Finset.univ.filter (fun i : Fin b => cOf i = C)).card :=
            card_eq_sum_fiber Finset.univ Q cOf (fun i _ => (hcOf_spec i).1)
        _ ≤ ∑ C ∈ Q, C.card / 4 := Finset.sum_le_sum (fun C hC => by have := hfib_le C hC; omega)
    rw [← Finset.add_sum_erase Q _ hq0_mem] at hb_le
    have hsum_nz : ∑ C ∈ Q.erase q0, C.card / 4 = ((3 ^ (d - k) - 1) / 2) * (3 ^ k / 4) := by
      rw [Finset.sum_congr rfl (fun C hC => by rw [hnz_card C (mem_erase.mp hC).2 (mem_erase.mp hC).1]),
        Finset.sum_const, smul_eq_mul, hQ_er_card]
    rw [hq0_card, hsum_nz] at hb_le
    have hpow2 : 3 ^ d = 3 ^ (d - 2) * 9 := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hpow3 : 3 ^ d = 3 ^ (d - 3) * 27 := by
      have : d = (d - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    rcases (show k = 2 ∨ k = 3 by omega) with hk2 | hk3
    · rw [hk2] at hb_le; norm_num at hb_le; omega
    · rw [hk3] at hb_le; norm_num at hb_le; omega
  · rw [hasRainbow_transport_iff]
    rintro ⟨f, hf⟩
    let w0 := f ⟨0, by omega⟩; let u1 := f ⟨1, by omega⟩
    let u2 := f ⟨2, by omega⟩; let u3 := f ⟨3, by omega⟩
    have ⟨hk_ge, hk_le⟩ := hfinrank_span3 (u1 - w0) (u2 - w0) (u3 - w0)
      (sub_ne_zero.mpr (f.injective.ne (by simp))) (sub_ne_zero.mpr (f.injective.ne (by simp)))
      (sub_ne_zero.mpr (f.injective.ne (by simp)))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (4 + b - 1)) ≠ ⟨2, by omega⟩) (sub_left_inj.mp h))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 3) : (⟨1, by omega⟩ : Fin (4 + b - 1)) ≠ ⟨3, by omega⟩) (sub_left_inj.mp h))
      (fun h => f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 3) : (⟨2, by omega⟩ : Fin (4 + b - 1)) ≠ ⟨3, by omega⟩) (sub_left_inj.mp h))
    let W := Submodule.span (ZMod 3) ({u1 - w0, u2 - w0, u3 - w0} : Set V)
    rcases hcoset_bound w0 u1 u2 u3 W
      ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
      hk_ge with ⟨Q, q0, hq0_mem, hq0_iff, hnz_card, hq0_card, hQ_er_card, hcols_same⟩
    set k := Module.finrank (ZMod 3) W
    have hadj_e : ∀ r : Fin 3, (graphKabContract 4 b).Adj ⟨0, by omega⟩ ⟨r.val + 1, by omega⟩ :=
      fun r => ⟨by simp only [ne_eq, Fin.ext_iff]; omega, Or.inl rfl⟩
    have hadj_r : ∀ (r : Fin 4) (i : Fin (b - 1)),
        (graphKabContract 4 b).Adj ⟨r.val, by omega⟩ ⟨4 + i.val, by omega⟩ := fun r i => by
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      by_cases hr0 : r.val = 0
      · exact Or.inl hr0
      · exact Or.inr (Or.inr (by simp))
    let E0 : Finset {v : V // v ∈ P3} := {col w0 u1, col w0 u2, col w0 u3}
    have hE0_sub : E0 ⊆ q0 := by
      intro x hx; simp only [E0, mem_insert, mem_singleton] at hx; rw [hq0_iff]
      rcases hx with rfl | rfl | rfl
      · have hcx : (col w0 u1).1 = canon3 (u1 - w0) := by
          dsimp [col]; rw [dif_neg (sub_ne_zero.mpr (f.injective.ne (by simp)))]
        rw [hcx]; rcases canon3_eq_self_or_neg (u1 - w0) with hc | hc
        · rw [hc]; exact Submodule.subset_span (by simp)
        · rw [hc]; exact W.neg_mem (Submodule.subset_span (by simp))
      · have hcx : (col w0 u2).1 = canon3 (u2 - w0) := by
          dsimp [col]; rw [dif_neg (sub_ne_zero.mpr (f.injective.ne (by simp)))]
        rw [hcx]; rcases canon3_eq_self_or_neg (u2 - w0) with hc | hc
        · rw [hc]; exact Submodule.subset_span (by simp)
        · rw [hc]; exact W.neg_mem (Submodule.subset_span (by simp))
      · have hcx : (col w0 u3).1 = canon3 (u3 - w0) := by
          dsimp [col]; rw [dif_neg (sub_ne_zero.mpr (f.injective.ne (by simp)))]
        rw [hcx]; rcases canon3_eq_self_or_neg (u3 - w0) with hc | hc
        · rw [hc]; exact Submodule.subset_span (by simp)
        · rw [hc]; exact W.neg_mem (Submodule.subset_span (by simp))
    have hE0_card : E0.card = 3 := by
      have hne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          col w0 (f ⟨r₁.val + 1, by omega⟩) ≠ col w0 (f ⟨r₂.val + 1, by omega⟩) := fun r₁ r₂ hr hc => by
        have hs := hf (hadj_e r₁) (hadj_e r₂) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs
        have : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h); omega
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp only [mem_singleton]; exact hne 1 2 (by decide)
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne 0 1 (by decide), hne 0 2 (by decide)⟩
    let cOf : Fin (b - 1) → Finset {v : V // v ∈ P3} := fun i =>
      (hcols_same (f ⟨4 + i.val, by omega⟩)
        (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega))
        (f.injective.ne (by simp [Fin.ext_iff]; omega)) (f.injective.ne (by simp [Fin.ext_iff]; omega))).choose
    have hcOf_spec : ∀ i : Fin (b - 1), cOf i ∈ Q ∧
        col w0 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧ col u1 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧
        col u2 (f ⟨4 + i.val, by omega⟩) ∈ cOf i ∧ col u3 (f ⟨4 + i.val, by omega⟩) ∈ cOf i :=
      fun i => (hcols_same (f ⟨4 + i.val, by omega⟩)
        (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega))
        (f.injective.ne (by simp [Fin.ext_iff]; omega)) (f.injective.ne (by simp [Fin.ext_iff]; omega))).choose_spec
    have hcol_ne : ∀ (r₁ r₂ : Fin 4) (i l : Fin (b - 1)), i ≠ l →
        col (f ⟨r₁.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) =
        col (f ⟨r₂.val, by omega⟩) (f ⟨4 + l.val, by omega⟩) → False := fun r₁ r₂ i l hil hc => by
      have hs := hf (hadj_r r₁ i) (hadj_r r₂ l) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs
      have : i.val ≠ l.val := fun h => hil (Fin.ext h); omega
    have hfib_le : ∀ C ∈ Q, 4 * (Finset.univ.filter (fun i : Fin (b - 1) => cOf i = C)).card ≤
        (if C = q0 then C.card - 3 else C.card) := by
      intro C _
      let I := Finset.univ.filter (fun i : Fin (b - 1) => cOf i = C)
      let S := I.biUnion (fun i =>
        ({col w0 (f ⟨4 + i.val, by omega⟩), col u1 (f ⟨4 + i.val, by omega⟩),
          col u2 (f ⟨4 + i.val, by omega⟩), col u3 (f ⟨4 + i.val, by omega⟩)} : Finset {v : V // v ∈ P3}))
      have hSc : S.card = 4 * I.card := by
        rw [Finset.card_biUnion]
        · have h4 : ∀ i ∈ I, ({col w0 (f ⟨4 + i.val, by omega⟩), col u1 (f ⟨4 + i.val, by omega⟩),
              col u2 (f ⟨4 + i.val, by omega⟩), col u3 (f ⟨4 + i.val, by omega⟩)} : Finset {v : V // v ∈ P3}).card = 4 := by
            intro i _
            have hne : ∀ r₁ r₂ : Fin 4, r₁ ≠ r₂ →
                col (f ⟨r₁.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) ≠
                col (f ⟨r₂.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) := fun r₁ r₂ hr hc => by
              have hs := hf (hadj_r r₁ i) (hadj_r r₂ i) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs
              have : r₁.val ≠ r₂.val := fun h => hr (Fin.ext h); omega
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp only [mem_singleton]; exact hne 2 3 (by decide)
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne 1 2 (by decide), hne 1 3 (by decide)⟩
            · simp only [mem_insert, mem_singleton, not_or]; exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩
          rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, mul_comm]
        · intro i _ l _ hil; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hxi hxl
          simp only [mem_insert, mem_singleton] at hxi hxl
          rcases hxi with rfl | rfl | rfl | rfl <;> rcases hxl with h | h | h | h
          · exact hcol_ne 0 0 i l hil h
          · exact hcol_ne 0 1 i l hil h
          · exact hcol_ne 0 2 i l hil h
          · exact hcol_ne 0 3 i l hil h
          · exact hcol_ne 1 0 i l hil h
          · exact hcol_ne 1 1 i l hil h
          · exact hcol_ne 1 2 i l hil h
          · exact hcol_ne 1 3 i l hil h
          · exact hcol_ne 2 0 i l hil h
          · exact hcol_ne 2 1 i l hil h
          · exact hcol_ne 2 2 i l hil h
          · exact hcol_ne 2 3 i l hil h
          · exact hcol_ne 3 0 i l hil h
          · exact hcol_ne 3 1 i l hil h
          · exact hcol_ne 3 2 i l hil h
          · exact hcol_ne 3 3 i l hil h
      have hsub : S ⊆ C := by
        intro x hx; rcases mem_biUnion.mp hx with ⟨i, hi, hxi⟩
        rw [← (mem_filter.mp hi).2]; have hs := hcOf_spec i
        simp only [mem_insert, mem_singleton] at hxi
        rcases hxi with rfl | rfl | rfl | rfl
        · exact hs.2.1
        · exact hs.2.2.1
        · exact hs.2.2.2.1
        · exact hs.2.2.2.2
      by_cases hCq : C = q0
      · subst hCq; rw [if_pos rfl]
        have hdisjE : Disjoint S E0 := by
          rw [Finset.disjoint_left]; intro x hxS hxE
          rcases mem_biUnion.mp hxS with ⟨i, _, hxi⟩
          simp only [E0, mem_insert, mem_singleton] at hxi hxE
          have hbad : ∀ (r₁ : Fin 4) (r₂ : Fin 3),
              col (f ⟨r₁.val, by omega⟩) (f ⟨4 + i.val, by omega⟩) =
              col w0 (f ⟨r₂.val + 1, by omega⟩) → False := fun r₁ r₂ hc => by
            have hs := hf (hadj_r r₁ i) (hadj_e r₂) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
          rcases hxi with rfl | rfl | rfl | rfl <;> rcases hxE with h | h | h
          · exact hbad 0 0 h
          · exact hbad 0 1 h
          · exact hbad 0 2 h
          · exact hbad 1 0 h
          · exact hbad 1 1 h
          · exact hbad 1 2 h
          · exact hbad 2 0 h
          · exact hbad 2 1 h
          · exact hbad 2 2 h
          · exact hbad 3 0 h
          · exact hbad 3 1 h
          · exact hbad 3 2 h
        have hcard := Finset.card_le_card (Finset.union_subset hsub hE0_sub)
        rw [Finset.card_union_of_disjoint hdisjE, hSc, hE0_card] at hcard
        change 4 * I.card ≤ C.card - 3; omega
      · rw [if_neg hCq, ← hSc]; exact Finset.card_le_card hsub
    have hbm1_le : b - 1 ≤ ∑ C ∈ Q, (if C = q0 then C.card - 3 else C.card) / 4 := by
      calc b - 1 = (Finset.univ : Finset (Fin (b - 1))).card := by simp
        _ = ∑ C ∈ Q, (Finset.univ.filter (fun i : Fin (b - 1) => cOf i = C)).card :=
            card_eq_sum_fiber Finset.univ Q cOf (fun i _ => (hcOf_spec i).1)
        _ ≤ ∑ C ∈ Q, (if C = q0 then C.card - 3 else C.card) / 4 :=
            Finset.sum_le_sum (fun C hC => by have := hfib_le C hC; omega)
    rw [← Finset.add_sum_erase Q _ hq0_mem] at hbm1_le
    simp only [if_true] at hbm1_le
    have hsum_nz : ∑ C ∈ Q.erase q0, (if C = q0 then C.card - 3 else C.card) / 4 =
        ((3 ^ (d - k) - 1) / 2) * (3 ^ k / 4) := by
      rw [Finset.sum_congr rfl (fun C hC => by
        rw [if_neg (mem_erase.mp hC).1, hnz_card C (mem_erase.mp hC).2 (mem_erase.mp hC).1]),
        Finset.sum_const, smul_eq_mul, hQ_er_card]
    rw [hq0_card, hsum_nz] at hbm1_le
    have hpow2 : 3 ^ d = 3 ^ (d - 2) * 9 := by
      have : d = (d - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    have hpow3 : 3 ^ d = 3 ^ (d - 3) * 27 := by
      have : d = (d - 3) + 3 := by omega
      conv_lhs => rw [this, pow_add]; norm_num
    rcases (show k = 2 ∨ k = 3 by omega) with hk2 | hk3
    · rw [hk2] at hbm1_le; norm_num at hbm1_le; omega
    · rw [hk3] at hbm1_le; norm_num at hbm1_le; omega

/-- **Smallest Known 4-Degenerate Bipartite Counterexample**: `K_{4, 10}` (`v = 14, m = 40, d = 4`). -/
theorem not_hasBalancedRainbowProperty_K4_10 :
    ¬ HasBalancedRainbowProperty (graphKab 4 10) :=
  not_hasBalancedRainbowProperty_K4_f3d 2 (by decide)

end Degeneracy4

/-! ### Section 4: Polygon 1-Factorization Random `r`-Partition Engine (`K_{5,b}` odd `b ≥ 67` & `K_{11,11}`) -/

section OneFactorization

/-- The polygon 1-factorization on `Fin (M + 1)` (`M` odd):
`polyFacIdx M u v = (u + v) * ((M + 1) / 2) mod M` for `u, v < M`, and `polyFacIdx M M v = v`. -/
def polyFacIdx (M : ℕ) (hM : 1 ≤ M) (u v : Fin (M + 1)) : Fin M :=
  if hu : u.val = M then
    if hv : v.val < M then ⟨v.val, hv⟩ else ⟨0, hM⟩
  else if hv : v.val = M then
    ⟨u.val, by omega⟩
  else
    ⟨((u.val + v.val) * ((M + 1) / 2)) % M, Nat.mod_lt _ hM⟩

lemma polyFacIdx_symm {M : ℕ} (hM : 1 ≤ M) (u v : Fin (M + 1)) :
    polyFacIdx M hM u v = polyFacIdx M hM v u := by
  unfold polyFacIdx
  by_cases hu : u.val = M <;> by_cases hv : v.val = M
  · simp [hu, hv]
  · have hlt : v.val < M := by omega
    simp [hu, hv, hlt]
  · have hlt : u.val < M := by omega
    simp [hu, hv, hlt]
  · simp [hu, hv, Nat.add_comm]

lemma polyFacIdx_bijective {M : ℕ} (hM : 1 ≤ M) (hodd : M % 2 = 1) (u : Fin (M + 1)) :
    ∀ f : Fin M, ∃! v : Fin (M + 1), v ≠ u ∧ polyFacIdx M hM u v = f := by
  intro f
  by_cases hM1 : M = 1
  · subst hM1
    refine ⟨⟨1 - u.val, by omega⟩, ⟨?_, Subsingleton.elim _ _⟩, fun v ⟨hne, _⟩ => ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · have := u.isLt; have := v.isLt
      have : v.val ≠ u.val := fun h => hne (Fin.ext h)
      exact Fin.ext (by dsimp; omega)
  have h2inv : (2 * ((M + 1) / 2)) % M = 1 := by
    have hM1' : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [hM1', Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
  by_cases hu : u.val = M
  · refine ⟨⟨f.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrArg Fin.val h; dsimp at this; omega
    · unfold polyFacIdx; simp [hu, f.isLt]
    · intro v ⟨hne, hf⟩
      have hvm : v.val < M := by
        have := v.isLt
        by_contra hc; push Not at hc
        have : v.val = M := by omega
        exact hne (Fin.ext (by omega))
      unfold polyFacIdx at hf; simp [hu, hvm] at hf
      exact Fin.ext (by simpa using congrArg Fin.val hf)
  · have hult : u.val < M := by omega
    by_cases huf : u.val = f.val
    · refine ⟨⟨M, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; have := congrArg Fin.val h; dsimp at this; omega
      · unfold polyFacIdx; rw [dif_neg hu, dif_pos rfl]; exact Fin.ext huf
      · intro v ⟨hne, hf⟩
        by_cases hvm : v.val = M
        · exact Fin.ext hvm
        · exfalso
          have hvlt : v.val < M := by omega
          unfold polyFacIdx at hf; simp [hu, hvm] at hf
          have hval : ((u.val + v.val) * ((M + 1) / 2)) % M = u.val := by
            have := congrArg Fin.val hf; dsimp at this; rwa [← huf] at this
          have hmul : (u.val + v.val) % M = (2 * u.val) % M := by
            have h1 := congrArg (fun x => (2 * x) % M) hval
            have hL : (2 * (((u.val + v.val) * ((M + 1) / 2)) % M)) % M = (u.val + v.val) % M := by
              rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
              have : 2 * ((u.val + v.val) * ((M + 1) / 2)) = (u.val + v.val) * (2 * ((M + 1) / 2)) := by ring
              rw [this, Nat.mul_mod, h2inv, mul_one, Nat.mod_mod]
            rw [hL] at h1; exact h1
          have hvu : v.val = u.val := by
            have h1 : (u.val + v.val) % M = (u.val + u.val) % M := by
              have : 2 * u.val = u.val + u.val := by ring
              rwa [this] at hmul
            have h2 := congrArg (fun x => (x + (M - u.val)) % M) h1
            rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
            have ha1 : u.val + v.val + (M - u.val) = v.val + M := by omega
            have ha2 : u.val + u.val + (M - u.val) = u.val + M := by omega
            rw [ha1, ha2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hult] at h2
            exact h2
          exact hne (Fin.ext hvu)
    · let w : ℕ := (2 * f.val + M - u.val) % M
      have hwlt : w < M := Nat.mod_lt _ hM
      have hw_ne_u : w ≠ u.val := by
        intro hw
        have h1 : (2 * f.val + M - u.val) % M = u.val := hw
        have h2 := congrArg (fun x => (x + u.val) % M) h1
        rw [Nat.mod_add_mod, show 2 * f.val + M - u.val + u.val = 2 * f.val + M by omega,
          Nat.add_mod_right] at h2
        have h3 := congrArg (fun x => (x * ((M + 1) / 2)) % M) h2
        rw [Nat.mod_mul_mod, show 2 * f.val * ((M + 1) / 2) = f.val * (2 * ((M + 1) / 2)) by ring,
          Nat.mul_mod, h2inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt f.isLt,
          Nat.mod_mul_mod, show (u.val + u.val) * ((M + 1) / 2) = u.val * (2 * ((M + 1) / 2)) by ring,
          Nat.mul_mod u.val, h2inv, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hult] at h3
        exact huf h3.symm
      refine ⟨⟨w, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · intro h; exact hw_ne_u (congrArg Fin.val h)
      · unfold polyFacIdx; simp only [dif_neg hu, dif_neg (by omega : w ≠ M)]
        apply Fin.ext; dsimp only [w]
        rw [Nat.mul_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, ← Nat.mul_mod]
        have heq : (u.val + (2 * f.val + M - u.val)) * ((M + 1) / 2) =
            f.val * (2 * ((M + 1) / 2)) + M * ((M + 1) / 2) := by
          have : u.val + (2 * f.val + M - u.val) = 2 * f.val + M := by omega
          rw [this]; ring
        rw [heq, Nat.add_mul_mod_self_left, Nat.mul_mod, h2inv, mul_one, Nat.mod_mod,
          Nat.mod_eq_of_lt f.isLt]
      · intro v ⟨hne, hf⟩
        by_cases hvm : v.val = M
        · unfold polyFacIdx at hf; simp [hu, hvm] at hf; exact absurd (congrArg Fin.val hf) huf
        · have hvlt : v.val < M := by omega
          unfold polyFacIdx at hf; simp [hu, hvm] at hf
          have h1 := congrArg (fun x => (2 * x) % M) (congrArg Fin.val hf)
          have hL : (2 * (((u.val + v.val) * ((M + 1) / 2)) % M)) % M = (u.val + v.val) % M := by
            rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            have : 2 * ((u.val + v.val) * ((M + 1) / 2)) = (u.val + v.val) * (2 * ((M + 1) / 2)) := by ring
            rw [this, Nat.mul_mod, h2inv, mul_one, Nat.mod_mod]
          rw [hL] at h1
          have h2 := congrArg (fun x => (x + (M - u.val)) % M) h1
          rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
          have ha1 : u.val + v.val + (M - u.val) = v.val + M := by omega
          have ha2 : 2 * f.val + (M - u.val) = 2 * f.val + M - u.val := by omega
          rw [ha1, ha2, Nat.add_mod_right, Nat.mod_eq_of_lt hvlt] at h2
          exact Fin.ext h2

/-- A balanced `r`-partition of `M = r * m` 1-factors induces a `BalancedColoring (M + 1) m r`. -/
def oneFacColoring {r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : (r * m) % 2 = 1)
    (π : Fin (r * m) → Fin m) (hπ : IsBalancedCyclicPartition r m π) :
    BalancedColoring (r * m + 1) m r where
  color u v := π (polyFacIdx (r * m) (Nat.mul_pos hr hm) u v)
  symm u v := congrArg π (polyFacIdx_symm _ u v)
  deg_eq u c := by
    let Fset := Finset.univ.filter (fun f : Fin (r * m) => π f = c)
    have hFcard : Fset.card = r := hπ c
    suffices h : (Finset.univ.filter (fun v => v ≠ u ∧ π (polyFacIdx (r * m) (Nat.mul_pos hr hm) u v) = c)).card = Fset.card from
      h.trans hFcard
    refine Finset.card_bij (fun v _ => polyFacIdx (r * m) (Nat.mul_pos hr hm) u v) ?_ ?_ ?_
    · intro v hv; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2.2⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h1 := polyFacIdx_bijective (M := r * m) (Nat.mul_pos hr hm) hodd u
        (polyFacIdx (r * m) (Nat.mul_pos hr hm) u v₁)
      exact h1.unique ⟨(mem_filter.mp hv₁).2.1, rfl⟩ ⟨(mem_filter.mp hv₂).2.1, heq.symm⟩
    · intro f hf
      rcases (polyFacIdx_bijective (Nat.mul_pos hr hm) hodd u f).exists with ⟨v, hvne, hvf⟩
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hvne, by rw [hvf]; exact (mem_filter.mp hf).2⟩, hvf⟩

/-- Distinct-factor labeled embeddings of `H` into `K_{r*m + 1}`. -/
def isDistFac {k r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (H : SimpleGraph (Fin k)) (f : Fin k → Fin (r * m + 1)) : Prop :=
  Function.Injective f ∧
    ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₁) (f v₁) =
      polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₂) (f v₂) →
      s(u₁, v₁) = s(u₂, v₂)

open Classical in
/-- Finset of distinct-factor labeled embeddings of `H` into `K_{r*m + 1}`. -/
noncomputable def IdistFac {k r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (H : SimpleGraph (Fin k)) : Finset (Fin k → Fin (r * m + 1)) :=
  Finset.univ.filter (isDistFac hm hr H)

open Classical in
/-- Exact partition-count symmetry: for any `e`-subset `S ⊆ Fin (r * m)` (`e ≤ m`),
the fraction of balanced `r`-partitions injective on `S` is `C(m, e) * r^e / C(r*m, e)`. -/
lemma card_parts_injOn_eq {r m e : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (_hem : e ≤ m)
    (S : Finset (Fin (r * m))) (hS : S.card = e) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card =
    Parts.card * (m.choose e * r ^ e) := by
  intro Parts
  let GoodPairs := (Parts ×ˢ (Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
    (fun p => Set.InjOn p.1 (p.2 : Set (Fin (r * m))))
  have hRHS : GoodPairs.card = Parts.card * (m.choose e * r ^ e) := by
    have hfix : ∀ π ∈ Parts,
        (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
          (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))))).card = m.choose e * r ^ e := by
      intro π hπ
      have hbal := (mem_filter.mp hπ).2
      let Ccls (c : Fin m) : Finset (Fin (r * m)) := Finset.univ.filter (fun d => π d = c)
      have hpart_C : ∀ C ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
          (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
            (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)).card = r ^ e := by
        intro C hC
        have hCcard : C.card = e := (mem_powersetCard.mp hC).2
        have hbij : (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
              (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)).card =
            (Fintype.piFinset (fun c : C => Ccls c.1)).card := by
          refine Finset.card_bij (fun T _ => fun c =>
            if hc : ∃ d ∈ T, π d = c.1 then Classical.choose hc else ⟨0, Nat.mul_pos hr hm⟩) ?_ ?_ ?_
          · intro T hT; rcases (mem_filter.mp hT).2 with ⟨_, himg⟩
            rw [Fintype.mem_piFinset]; intro c
            have hc : ∃ d ∈ T, π d = c.1 := by
              have : c.1 ∈ T.image π := himg.symm ▸ c.2
              exact mem_image.mp this
            rw [dif_pos hc]; exact mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec hc).2⟩
          · intro T₁ hT₁ T₂ hT₂ heq
            rcases (mem_filter.mp hT₁).2 with ⟨hi1, himg1⟩
            rcases (mem_filter.mp hT₂).2 with ⟨hi2, himg2⟩
            ext d; constructor
            · intro hd1
              have hc_mem : π d ∈ C := by rw [← himg1]; exact mem_image.mpr ⟨d, hd1, rfl⟩
              have ex1 : ∃ x ∈ T₁, π x = π d := ⟨d, hd1, rfl⟩
              have ex2 : ∃ x ∈ T₂, π x = π d := mem_image.mp (himg2.symm ▸ hc_mem)
              have hfun := congrFun heq ⟨π d, hc_mem⟩
              rw [dif_pos ex1, dif_pos ex2] at hfun
              have hx_eq : Classical.choose ex1 = d := hi1 (Classical.choose_spec ex1).1 hd1 (Classical.choose_spec ex1).2
              rw [← hx_eq, hfun]; exact (Classical.choose_spec ex2).1
            · intro hd2
              have hc_mem : π d ∈ C := by rw [← himg2]; exact mem_image.mpr ⟨d, hd2, rfl⟩
              have ex2 : ∃ x ∈ T₂, π x = π d := ⟨d, hd2, rfl⟩
              have ex1 : ∃ x ∈ T₁, π x = π d := mem_image.mp (himg1.symm ▸ hc_mem)
              have hfun := congrFun heq ⟨π d, hc_mem⟩
              rw [dif_pos ex1, dif_pos ex2] at hfun
              have hx_eq : Classical.choose ex2 = d := hi2 (Classical.choose_spec ex2).1 hd2 (Classical.choose_spec ex2).2
              rw [← hx_eq, ← hfun]; exact (Classical.choose_spec ex1).1
          · intro g hg; rw [Fintype.mem_piFinset] at hg
            have hginj : Function.Injective g := fun c₁ c₂ h => Subtype.ext (by
              have h1 := (mem_filter.mp (hg c₁)).2; have h2 := (mem_filter.mp (hg c₂)).2
              rw [h] at h1; exact h1.symm.trans h2)
            let T := Finset.univ.image g
            have hTcard : T.card = e := by
              rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, hCcard]
            have hTinj : Set.InjOn π (T : Set _) := fun _ hd1 _ hd2 hp => by
              rcases mem_image.mp hd1 with ⟨c₁, _, rfl⟩
              rcases mem_image.mp hd2 with ⟨c₂, _, rfl⟩
              rw [(mem_filter.mp (hg c₁)).2, (mem_filter.mp (hg c₂)).2] at hp
              rw [show c₁ = c₂ from Subtype.ext hp]
            have hTimg : T.image π = C := by
              ext c; simp only [T, mem_image, mem_univ, true_and]; constructor
              · rintro ⟨_, ⟨c', rfl⟩, rfl⟩; rw [(mem_filter.mp (hg c')).2]; exact c'.2
              · intro hc; exact ⟨g ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, (mem_filter.mp (hg ⟨c, hc⟩)).2⟩
            refine ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, hTinj, hTimg⟩, ?_⟩
            funext c
            have ex : ∃ d ∈ T, π d = c.1 := ⟨g c, mem_image.mpr ⟨c, mem_univ c, rfl⟩, (mem_filter.mp (hg c)).2⟩
            rw [dif_pos ex]
            exact hTinj (Classical.choose_spec ex).1 (mem_image.mpr ⟨c, mem_univ c, rfl⟩)
              ((Classical.choose_spec ex).2.trans (mem_filter.mp (hg c)).2.symm)
        rw [hbij, Fintype.card_piFinset]
        have hcard_c : ∀ c : C, (Ccls c.1).card = r := fun c => hbal c.1
        simp only [hcard_c, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hCcard]
      have hdisj : (((Finset.univ : Finset (Fin m)).powersetCard e) : Set (Finset (Fin m))).PairwiseDisjoint
          (fun C : Finset (Fin m) => ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
            (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)) := by
        intro C₁ _ C₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
        exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      have hun : ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set _)) =
          ((Finset.univ : Finset (Fin m)).powersetCard e).biUnion
            (fun C : Finset (Fin m) => ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
              (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set _) ∧ T.image π = C)) := by
        ext T; simp only [mem_filter, mem_biUnion, mem_powersetCard, subset_univ, true_and]; constructor
        · rintro ⟨hTc, hTi⟩; exact ⟨T.image π, by rw [Finset.card_image_of_injOn hTi, hTc], hTc, hTi, rfl⟩
        · rintro ⟨_, _, hTc, hTi, _⟩; exact ⟨hTc, hTi⟩
      rw [hun, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpart_C,
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc GoodPairs.card
        = ∑ π ∈ Parts, (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
            (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set _))).card := by
          simp only [GoodPairs, Finset.card_filter, Finset.sum_product]
      _ = ∑ _π ∈ Parts, m.choose e * r ^ e := Finset.sum_congr rfl hfix
      _ = Parts.card * (m.choose e * r ^ e) := by simp
  have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
      (Parts.filter (fun π => Set.InjOn π (T : Set _))).card =
      (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
    intro T hT
    have hTcard : T.card = e := (mem_powersetCard.mp hT).2
    have hSc_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
      have h1 := Finset.card_sdiff_add_card_eq_card (subset_univ S)
      have h2 := Finset.card_sdiff_add_card_eq_card (subset_univ T)
      omega
    let eST : S ≃ T := Fintype.equivOfCardEq (by simp [hS, hTcard])
    let eRest : (↑(Finset.univ \ S) : Type) ≃ (↑(Finset.univ \ T) : Type) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hSc_card])
    let σ : Equiv.Perm (Fin (r * m)) := {
      toFun := fun x => if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
      invFun := fun y => if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ S
        · dsimp only; rw [dif_pos hx, dif_pos (eST ⟨x, hx⟩).2]; simp
        · dsimp only; rw [dif_neg hx, dif_neg (mem_sdiff.mp (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2]; simp
      right_inv := fun y => by
        by_cases hy : y ∈ T
        · dsimp only; rw [dif_pos hy, dif_pos (eST.symm ⟨y, hy⟩).2]; simp
        · dsimp only; rw [dif_neg hy, dif_neg (mem_sdiff.mp (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2]; simp
    }
    have hσS : ∀ x ∈ S, σ x ∈ T := fun x hx => by dsimp [σ]; rw [dif_pos hx]; exact (eST ⟨x, hx⟩).2
    have hσT : ∀ y ∈ T, σ.symm y ∈ S := fun y hy => by dsimp [σ]; rw [dif_pos hy]; exact (eST.symm ⟨y, hy⟩).2
    refine Finset.card_bij (fun π _ => π ∘ σ) ?_ ?_ ?_
    · intro π hπ; rcases mem_filter.mp hπ with ⟨hπP, hπInj⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, fun x₁ hx₁ x₂ hx₂ heq =>
        σ.injective (hπInj (hσS x₁ hx₁) (hσS x₂ hx₂) heq)⟩
      exact (Finset.card_bij (fun x _ => σ x)
        (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => σ.injective h)
        (fun y hy => ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hy).2⟩, by simp⟩)).trans
        ((mem_filter.mp hπP).2 col)
    · intro _ _ _ _ heq; funext y; simpa [Function.comp] using congrFun heq (σ.symm y)
    · intro π' hπ'; rcases mem_filter.mp hπ' with ⟨hπ'P, hπ'Inj⟩
      refine ⟨π' ∘ σ.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, fun y₁ hy₁ y₂ hy₂ heq =>
        σ.symm.injective (hπ'Inj (hσT y₁ hy₁) (hσT y₂ hy₂) heq)⟩, by funext x; simp [Function.comp]⟩
      exact (Finset.card_bij (fun y _ => σ.symm y)
        (fun _ hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => σ.symm.injective h)
        (fun x hx => ⟨σ x, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hx).2⟩, by simp⟩)).trans
        ((mem_filter.mp hπ'P).2 col)
  have hLHS : GoodPairs.card = (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
    calc GoodPairs.card
        = ∑ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
            (Parts.filter (fun π => Set.InjOn π (T : Set _))).card := by
          simp only [GoodPairs, Finset.card_filter, Finset.sum_product_right]
      _ = ∑ _T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
            (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := Finset.sum_congr rfl hconst
      _ = (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  exact hLHS.symm.trans hRHS

open Classical in
/-- Double-counting bound on bad balanced `r`-partitions for `H` on the polygon 1-factorization
(NO `D_N` stabilizer needed — divides directly by `|AutSet|`!). -/
lemma card_badParts_oneFac_le {k r m e : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r)
    (hodd : (r * m) % 2 = 1) (hem : e ≤ m)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hcard_E : H.edgeFinset.card = e)
    (AutSet : Finset (Equiv.Perm (Fin k)))
    (hAut : ∀ σ ∈ AutSet, ∀ u v : Fin k, H.Adj (σ u) (σ v) ↔ H.Adj u v) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    (Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
      HasRainbow (oneFacColoring hm hr hodd π hπ) H)).card * (AutSet.card * (r * m).choose e) ≤
    Parts.card * ((IdistFac hm hr H).card * m.choose e * r ^ e) := by
  intro Parts
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    HasRainbow (oneFacColoring hm hr hodd π hπ) H)
  let Pairs := (Parts ×ˢ IdistFac hm hr H).filter (fun p =>
    ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      p.1 (polyFacIdx (r * m) (Nat.mul_pos hr hm) (p.2 u₁) (p.2 v₁)) =
      p.1 (polyFacIdx (r * m) (Nat.mul_pos hr hm) (p.2 u₂) (p.2 v₂)) →
      s(u₁, v₁) = s(u₂, v₂))
  -- Lower bound: every bad π admits ≥ |AutSet| labeled rainbow embeddings
  have hLB : Bad.card * AutSet.card ≤ Pairs.card := by
    have hfix : ∀ π ∈ Bad, AutSet.card ≤ ((IdistFac hm hr H).filter (fun f =>
        ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
          π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₁) (f v₁)) =
          π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₂) (f v₂)) →
          s(u₁, v₁) = s(u₂, v₂))).card := by
      intro π hπ
      rcases (mem_filter.mp hπ).2 with ⟨hπb, f, hf⟩
      refine Finset.card_le_card_of_injOn (fun σ => f ∘ σ) ?_ ?_
      · intro σ hσ
        have hσA := hAut σ hσ
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, f.injective.comp σ.injective, ?_⟩, ?_⟩
        · intro u₁ v₁ u₂ v₂ h1 h2 hfeq
          have hce : (oneFacColoring hm hr hodd π hπb).color (f (σ u₁)) (f (σ v₁)) =
              (oneFacColoring hm hr hodd π hπb).color (f (σ u₂)) (f (σ v₂)) := congrArg π hfeq
          have hs := hf ((hσA u₁ v₁).mpr h1) ((hσA u₂ v₂).mpr h2) hce
          simp only [Sym2.eq_iff] at hs ⊢
          rcases hs with ⟨a, b⟩ | ⟨a, b⟩
          · left; exact ⟨σ.injective a, σ.injective b⟩
          · right; exact ⟨σ.injective a, σ.injective b⟩
        · intro u₁ v₁ u₂ v₂ h1 h2 hceq
          have hce : (oneFacColoring hm hr hodd π hπb).color (f (σ u₁)) (f (σ v₁)) =
              (oneFacColoring hm hr hodd π hπb).color (f (σ u₂)) (f (σ v₂)) := hceq
          have hs := hf ((hσA u₁ v₁).mpr h1) ((hσA u₂ v₂).mpr h2) hce
          simp only [Sym2.eq_iff] at hs ⊢
          rcases hs with ⟨a, b⟩ | ⟨a, b⟩
          · left; exact ⟨σ.injective a, σ.injective b⟩
          · right; exact ⟨σ.injective a, σ.injective b⟩
      · intro σ₁ _ σ₂ _ heq; ext u; exact congrArg Fin.val (f.injective (congrFun heq u))
    calc Bad.card * AutSet.card
        = ∑ _π ∈ Bad, AutSet.card := by simp
      _ ≤ ∑ π ∈ Bad, ((IdistFac hm hr H).filter _).card := Finset.sum_le_sum hfix
      _ ≤ ∑ π ∈ Parts, ((IdistFac hm hr H).filter _).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = Pairs.card := by simp only [Pairs, Finset.card_filter, Finset.sum_product]
  -- Upper bound: fix f ∈ IdistFac, its edge-factor set S_f has exact size e
  have hUB : Pairs.card * (r * m).choose e =
      Parts.card * ((IdistFac hm hr H).card * m.choose e * r ^ e) := by
    have hfix_f : ∀ f ∈ IdistFac hm hr H,
        (r * m).choose e * (Parts.filter (fun π =>
          ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
            π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₁) (f v₁)) =
            π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₂) (f v₂)) →
            s(u₁, v₁) = s(u₂, v₂))).card = Parts.card * (m.choose e * r ^ e) := by
      intro f hf
      have hd := (mem_filter.mp hf).2
      let facOf : Sym2 (Fin k) → Fin (r * m) := fun ed =>
        polyFacIdx (r * m) (Nat.mul_pos hr hm) (f ed.out.1) (f ed.out.2)
      let Sf := H.edgeFinset.image facOf
      have hfac_eq : ∀ u v : Fin k, facOf s(u, v) = polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u) (f v) :=
        fun u v => by
          dsimp [facOf]
          have ho : s(s(u, v).out.1, s(u, v).out.2) = s(u, v) := Quot.out_eq _
          rcases Sym2.eq_iff.mp ho with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2, polyFacIdx_symm]
      have hSf_inj : Set.InjOn facOf (H.edgeFinset : Set (Sym2 (Fin k))) := by
        intro e1 he1 e2 he2 heq
        induction e1 using Sym2.ind with | _ u₁ v₁ =>
        induction e2 using Sym2.ind with | _ u₂ v₂ =>
          rw [hfac_eq, hfac_eq] at heq
          exact hd.2 u₁ v₁ u₂ v₂ (SimpleGraph.mem_edgeFinset.mp he1)
            (SimpleGraph.mem_edgeFinset.mp he2) heq
      have hSf_card : Sf.card = e := by
        rw [Finset.card_image_of_injOn hSf_inj, hcard_E]
      have hfilt_eq : Parts.filter (fun π =>
            ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
              π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₁) (f v₁)) =
              π (polyFacIdx (r * m) (Nat.mul_pos hr hm) (f u₂) (f v₂)) →
              s(u₁, v₁) = s(u₂, v₂)) =
          Parts.filter (fun π => Set.InjOn π (Sf : Set (Fin (r * m)))) := by
        ext π; simp only [mem_filter]; constructor
        · rintro ⟨hπP, hrain⟩; refine ⟨hπP, fun x₁ hx₁ x₂ hx₂ hpx => ?_⟩
          rcases mem_image.mp hx₁ with ⟨e1, he1, rfl⟩
          rcases mem_image.mp hx₂ with ⟨e2, he2, rfl⟩
          induction e1 using Sym2.ind with | _ u₁ v₁ =>
          induction e2 using Sym2.ind with | _ u₂ v₂ =>
            rw [hfac_eq, hfac_eq] at hpx ⊢
            have hs := hrain u₁ v₁ u₂ v₂ (SimpleGraph.mem_edgeFinset.mp he1)
              (SimpleGraph.mem_edgeFinset.mp he2) hpx
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]
            · rw [h1, h2, polyFacIdx_symm]
        · rintro ⟨hπP, hinj⟩; refine ⟨hπP, fun u₁ v₁ u₂ v₂ h1 h2 hpx => ?_⟩
          have hm1 : facOf s(u₁, v₁) ∈ Sf := mem_image.mpr ⟨s(u₁, v₁), SimpleGraph.mem_edgeFinset.mpr h1, rfl⟩
          have hm2 : facOf s(u₂, v₂) ∈ Sf := mem_image.mpr ⟨s(u₂, v₂), SimpleGraph.mem_edgeFinset.mpr h2, rfl⟩
          have hfeq := hinj hm1 hm2 (by rwa [hfac_eq, hfac_eq])
          exact hSf_inj (SimpleGraph.mem_edgeFinset.mpr h1) (SimpleGraph.mem_edgeFinset.mpr h2) hfeq
      rw [hfilt_eq]
      exact card_parts_injOn_eq hm hr hem Sf hSf_card
    calc Pairs.card * (r * m).choose e
        = (r * m).choose e * ∑ f ∈ IdistFac hm hr H, (Parts.filter _).card := by
          rw [mul_comm]; simp only [Pairs, Finset.card_filter, Finset.sum_product_right]
      _ = ∑ f ∈ IdistFac hm hr H, (r * m).choose e * (Parts.filter _).card := Finset.mul_sum _ _ _
      _ = ∑ _f ∈ IdistFac hm hr H, Parts.card * (m.choose e * r ^ e) := Finset.sum_congr rfl hfix_f
      _ = Parts.card * ((IdistFac hm hr H).card * m.choose e * r ^ e) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  calc Bad.card * (AutSet.card * (r * m).choose e)
      = (Bad.card * AutSet.card) * (r * m).choose e := by ring
    _ ≤ Pairs.card * (r * m).choose e := Nat.mul_le_mul_right _ hLB
    _ = Parts.card * ((IdistFac hm hr H).card * m.choose e * r ^ e) := hUB

open Classical in
/-- **2-Graph Union-Bound Polygon 1-Factorization Existence Theorem** (for `K_{a,b}` & `K_{a,b}/e`). -/
theorem exists_rainbow_free_oneFac_two_of_bound {k₁ k₂ r m e₁ e₂ : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : (r * m) % 2 = 1) (hem₁ : e₁ ≤ m) (hem₂ : e₂ ≤ m)
    (H₁ : SimpleGraph (Fin k₁)) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph (Fin k₂)) [DecidableRel H₂.Adj]
    (hE₁ : H₁.edgeFinset.card = e₁) (hE₂ : H₂.edgeFinset.card = e₂)
    (Aut₁ : Finset (Equiv.Perm (Fin k₁)))
    (hAut₁ : ∀ σ ∈ Aut₁, ∀ u v : Fin k₁, H₁.Adj (σ u) (σ v) ↔ H₁.Adj u v)
    (Aut₂ : Finset (Equiv.Perm (Fin k₂)))
    (hAut₂ : ∀ σ ∈ Aut₂, ∀ u v : Fin k₂, H₂.Adj (σ u) (σ v) ↔ H₂.Adj u v)
    (hbound :
      ((IdistFac hm hr H₁).card * m.choose e₁ * r ^ e₁) * (Aut₂.card * (r * m).choose e₂) +
      ((IdistFac hm hr H₂).card * m.choose e₂ * r ^ e₂) * (Aut₁.card * (r * m).choose e₁) <
      (Aut₁.card * (r * m).choose e₁) * (Aut₂.card * (r * m).choose e₂)) :
    ∃ c : BalancedColoring (r * m + 1) m r, ¬ HasRainbow c H₁ ∧ ¬ HasRainbow c H₂ := by
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm hr
  have hb1 := card_badParts_oneFac_le hm hr hodd hem₁ H₁ hE₁ Aut₁ hAut₁
  have hb2 := card_badParts_oneFac_le hm hr hodd hem₂ H₂ hE₂ Aut₂ hAut₂
  let Bad₁ := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (oneFacColoring hm hr hodd π hπ) H₁)
  let Bad₂ := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (oneFacColoring hm hr hodd π hπ) H₂)
  set D₁ := Aut₁.card * (r * m).choose e₁
  set D₂ := Aut₂.card * (r * m).choose e₂
  set N₁ := (IdistFac hm hr H₁).card * m.choose e₁ * r ^ e₁
  set N₂ := (IdistFac hm hr H₂).card * m.choose e₂ * r ^ e₂
  have hlt : Bad₁.card + Bad₂.card < Parts.card := by
    by_contra hge; push Not at hge
    have hcomb : Parts.card * (D₁ * D₂) ≤ Parts.card * (N₁ * D₂ + N₂ * D₁) := by
      calc Parts.card * (D₁ * D₂) ≤ (Bad₁.card + Bad₂.card) * (D₁ * D₂) := Nat.mul_le_mul_right _ hge
        _ = (Bad₁.card * D₁) * D₂ + (Bad₂.card * D₂) * D₁ := by ring
        _ ≤ (Parts.card * N₁) * D₂ + (Parts.card * N₂) * D₁ :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hb1) (Nat.mul_le_mul_right _ hb2)
        _ = Parts.card * (N₁ * D₂ + N₂ * D₁) := by ring
    have := Nat.le_of_mul_le_mul_left hcomb hPpos
    omega
  have hun_le : (Bad₁ ∪ Bad₂).card < Parts.card := lt_of_le_of_lt (Finset.card_union_le _ _) hlt
  have hsub : Bad₁ ∪ Bad₂ ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ (Bad₁ ∪ Bad₂)).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  exact ⟨oneFacColoring hm hr hodd π hπb,
    fun h1 => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, h1⟩)),
    fun h2 => hπnB (mem_union_right _ (mem_filter.mpr ⟨hπP, hπb, h2⟩))⟩

open Classical in
/-- Sequential 1-neighbor upper bound on `|IdistFac H|` along any vertex ordering `seq`. -/
lemma card_IdistFac_le_of_order {k r m : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : (r * m) % 2 = 1)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (seq : List (Fin k)) (hnodup : seq.Nodup) (hfull : ∀ x : Fin k, x ∈ seq)
    (bound : ℕ → ℕ)
    (hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => H.Adj p.1 p.2)).card / 2
      (∀ x ∈ prev, ¬ H.Adj u x) ∧ r * m + 1 ≤ bound i ∨
      (∃ x ∈ prev, H.Adj u x) ∧ r * m ≤ bound i + prevE) :
    (IdistFac hm hr H).card ≤ (List.range seq.length).foldl (fun acc i => acc * bound i) 1 := by
  -- Prove by induction on prefix length `j ≤ seq.length`!
  let validPref (j : ℕ) : Finset (Fin j → Fin (r * m + 1)) :=
    Finset.univ.filter (fun g =>
      Function.Injective g ∧
      ∀ (a b c d : Fin j),
        (hj : j ≤ seq.length) →
        H.Adj (seq[a.val]'(by omega)) (seq[b.val]'(by omega)) →
        H.Adj (seq[c.val]'(by omega)) (seq[d.val]'(by omega)) →
        polyFacIdx (r * m) (Nat.mul_pos hr hm) (g a) (g b) =
        polyFacIdx (r * m) (Nat.mul_pos hr hm) (g c) (g d) →
        s(a, b) = s(c, d))
  have hprefix_le : ∀ j (hj : j ≤ seq.length),
      (validPref j).card ≤ (List.range j).foldl (fun acc i => acc * bound i) 1 := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      calc (validPref 0).card ≤ (Finset.univ : Finset (Fin 0 → Fin (r * m + 1))).card := Finset.card_le_univ _
        _ = 1 := by simp
    | succ j ih =>
      intro hj
      have hj_lt : j < seq.length := by omega
      have hfold : (List.range (j + 1)).foldl (fun acc i => acc * bound i) 1 =
          (List.range j).foldl (fun acc i => acc * bound i) 1 * bound j := by
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      -- Fiber over prefix restriction `Fin.init`
      let rest (g : Fin (j + 1) → Fin (r * m + 1)) : Fin j → Fin (r * m + 1) :=
        fun a => g a.castSucc
      have hmem_rest : ∀ g ∈ validPref (j + 1), rest g ∈ validPref j := by
        intro g hg; rcases mem_filter.mp hg with ⟨_, hinj, hdist⟩
        refine mem_filter.mpr ⟨mem_univ _, fun a b hab => Fin.castSucc_injective j (hinj hab), ?_⟩
        intro a b c d _ hab hcd hf
        have hs := hdist a.castSucc b.castSucc c.castSucc d.castSucc hj hab hcd hf
        simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc] at hs ⊢
        exact hs
      have hfib : ∀ g0 ∈ validPref j,
          ((validPref (j + 1)).filter (fun g => rest g = g0)).card ≤ bound j := by
        intro g0 hg0
        rcases hstep j hj_lt with ⟨_, hNle⟩ | ⟨⟨x, hx_prev, hux⟩, hMle⟩
        · refine le_trans ?_ hNle
          refine le_trans (Finset.card_le_card_of_injOn (fun g => g (Fin.last j))
            (fun _ _ => mem_univ _) (fun g₁ h1 g₂ h2 heq => by
              funext a
              by_cases ha : a = Fin.last j
              · subst ha; exact heq
              · have hlt : a.val < j := by have := a.isLt; have : a.val ≠ j := fun h => ha (Fin.ext h); omega
                have hrest := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm
                exact congrFun hrest ⟨a.val, hlt⟩)) ?_
          simp
        · -- Extract index a0 < j with seq[a0] = x
          rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hx_prev) with ⟨a0, ha0_len, ha0_eq⟩
          have ha0_lt : a0 < j := by rw [List.length_take] at ha0_len; omega
          have hseq_a0 : seq[a0]'(by omega) = x := by simpa [List.getElem_take] using ha0_eq
          -- Used factors among edges inside `prev`
          let prev := (seq.take j).toFinset
          let usedPairs := (Finset.univ : Finset (Fin j × Fin j)).filter (fun p =>
            p.1.val < p.2.val ∧ H.Adj (seq[p.1.val]'(by omega)) (seq[p.2.val]'(by omega)))
          let usedFacs := usedPairs.image (fun p =>
            polyFacIdx (r * m) (Nat.mul_pos hr hm) (g0 p.1) (g0 p.2))
          have hcard_used : usedFacs.card = ((prev ×ˢ prev).filter (fun p => H.Adj p.1 p.2)).card / 2 := by
            have hinj_used : Set.InjOn (fun p : Fin j × Fin j =>
                polyFacIdx (r * m) (Nat.mul_pos hr hm) (g0 p.1) (g0 p.2)) (usedPairs : Set (Fin j × Fin j)) := by
              intro p hp q hq heq
              have hdist0 := (mem_filter.mp hg0).2.2
              have hs := hdist0 p.1 p.2 q.1 q.2 (by omega) (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2 heq
              simp only [Sym2.eq_iff, Fin.ext_iff] at hs
              have hp_lt := (mem_filter.mp hp).2.1; have hq_lt := (mem_filter.mp hq).2.1
              rcases hs with ⟨a, b⟩ | ⟨a, b⟩
              · exact Prod.ext (Fin.ext a) (Fin.ext b)
              · omega
            rw [Finset.card_image_of_injOn hinj_used]
            let S1 := usedPairs.image (fun p => (seq[p.1.val]'(by omega), seq[p.2.val]'(by omega)))
            let S2 := usedPairs.image (fun p => (seq[p.2.val]'(by omega), seq[p.1.val]'(by omega)))
            have hget_inj : ∀ {a b : ℕ} (ha : a < seq.length) (hb : b < seq.length),
                seq[a]'ha = seq[b]'hb → a = b := fun ha hb h =>
              (List.Nodup.getElem_inj_iff hnodup).mp h
            have hdisj : Disjoint S1 S2 := by
              rw [Finset.disjoint_left]; intro z h1 h2
              rcases mem_image.mp h1 with ⟨p, hp, rfl⟩
              rcases mem_image.mp h2 with ⟨q, hq, heq⟩
              have eq1 := hget_inj (by omega) (by omega) (congrArg Prod.fst heq)
              have eq2 := hget_inj (by omega) (by omega) (congrArg Prod.snd heq)
              have hp' := (mem_filter.mp hp).2.1; have hq' := (mem_filter.mp hq).2.1; omega
            have h1c : S1.card = usedPairs.card :=
              Finset.card_image_of_injOn fun p _ q _ heq => Prod.ext
                (Fin.ext (hget_inj (by omega) (by omega) (congrArg Prod.fst heq)))
                (Fin.ext (hget_inj (by omega) (by omega) (congrArg Prod.snd heq)))
            have h2c : S2.card = usedPairs.card :=
              Finset.card_image_of_injOn fun p _ q _ heq => Prod.ext
                (Fin.ext (hget_inj (by omega) (by omega) (congrArg Prod.snd heq)))
                (Fin.ext (hget_inj (by omega) (by omega) (congrArg Prod.fst heq)))
            have heq_set : S1 ∪ S2 = (prev ×ˢ prev).filter (fun p => H.Adj p.1 p.2) := by
              ext ⟨u, v⟩; constructor
              · intro hz
                rcases mem_union.mp hz with h1 | h2
                · rcases mem_image.mp h1 with ⟨p, hp, heq⟩
                  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  exact mem_filter.mpr ⟨mem_product.mpr ⟨
                    List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨p.1.val, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩),
                    List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨p.2.val, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)⟩,
                    (mem_filter.mp hp).2.2⟩
                · rcases mem_image.mp h2 with ⟨p, hp, heq⟩
                  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                  exact mem_filter.mpr ⟨mem_product.mpr ⟨
                    List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨p.2.val, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩),
                    List.mem_toFinset.mpr (List.mem_iff_getElem.mpr ⟨p.1.val, by rw [List.length_take]; omega, by simp [List.getElem_take]⟩)⟩,
                    (mem_filter.mp hp).2.2.symm⟩
              · intro huv
                rcases mem_filter.mp huv with ⟨hpr, hadj⟩
                rcases mem_product.mp hpr with ⟨hu, hv⟩
                rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hu) with ⟨i₁, hi₁, h1eq⟩
                rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hv) with ⟨i₂, hi₂, h2eq⟩
                have hi₁' : i₁ < j := by rw [List.length_take] at hi₁; omega
                have hi₂' : i₂ < j := by rw [List.length_take] at hi₂; omega
                have hs1 : seq[i₁]'(by omega) = u := by simpa [List.getElem_take] using h1eq
                have hs2 : seq[i₂]'(by omega) = v := by simpa [List.getElem_take] using h2eq
                have hne_i : i₁ ≠ i₂ := fun he => by subst he; exact H.ne_of_adj hadj (hs1.symm.trans hs2)
                rcases lt_or_gt_of_ne hne_i with hlt | hgt
                · exact mem_union_left _ (mem_image.mpr ⟨(⟨i₁, hi₁'⟩, ⟨i₂, hi₂'⟩),
                    mem_filter.mpr ⟨mem_univ _, hlt, by simpa [hs1, hs2] using hadj⟩,
                    Prod.ext hs1 hs2⟩)
                · exact mem_union_right _ (mem_image.mpr ⟨(⟨i₂, hi₂'⟩, ⟨i₁, hi₁'⟩),
                    mem_filter.mpr ⟨mem_univ _, hgt, by simpa [hs1, hs2] using hadj.symm⟩,
                    Prod.ext hs1 hs2⟩)
            have htot := Finset.card_union_of_disjoint hdisj
            rw [heq_set, h1c, h2c] at htot; omega
          -- Map valid extension `g` to factor `polyFacIdx (g0 a0) (g (Fin.last j)) ∈ univ \ usedFacs`!
          have hcard_ext : ((validPref (j + 1)).filter (fun g => rest g = g0)).card ≤
              (Finset.univ \ usedFacs).card := by
            refine Finset.card_le_card_of_injOn
              (fun g => polyFacIdx (r * m) (Nat.mul_pos hr hm) (g0 ⟨a0, ha0_lt⟩) (g (Fin.last j))) ?_ ?_
            · intro g hg
              rcases mem_filter.mp hg with ⟨hgv, hgr⟩
              rcases mem_filter.mp hgv with ⟨_, _, hdist⟩
              refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
              rcases mem_image.mp hmem with ⟨p, hp, hpeq⟩
              have hrest_a0 : g (⟨a0, ha0_lt⟩ : Fin j).castSucc = g0 ⟨a0, ha0_lt⟩ := congrFun hgr _
              have hrest_p1 : g p.1.castSucc = g0 p.1 := congrFun hgr _
              have hrest_p2 : g p.2.castSucc = g0 p.2 := congrFun hgr _
              have hfac_eq : polyFacIdx (r * m) (Nat.mul_pos hr hm) (g (⟨a0, ha0_lt⟩ : Fin j).castSucc) (g (Fin.last j)) =
                  polyFacIdx (r * m) (Nat.mul_pos hr hm) (g p.1.castSucc) (g p.2.castSucc) := by
                rw [hrest_a0, hrest_p1, hrest_p2]; exact hpeq.symm
              have hs := hdist (⟨a0, ha0_lt⟩ : Fin j).castSucc (Fin.last j) p.1.castSucc p.2.castSucc hj
                (by simpa [hseq_a0] using hux.symm) (mem_filter.mp hp).2.2 hfac_eq
              simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_last] at hs
              have := p.1.isLt; have := p.2.isLt; omega
            · intro g₁ hg₁ g₂ hg₂ heq
              have hne1 : g₁ (Fin.last j) ≠ g0 ⟨a0, ha0_lt⟩ := by
                have h1 := (mem_filter.mp (mem_filter.mp hg₁).1).2.1
                rw [← congrFun (mem_filter.mp hg₁).2 ⟨a0, ha0_lt⟩]
                exact h1.ne (by simp [Fin.ext_iff]; omega)
              have hne2 : g₂ (Fin.last j) ≠ g0 ⟨a0, ha0_lt⟩ := by
                have h2 := (mem_filter.mp (mem_filter.mp hg₂).1).2.1
                rw [← congrFun (mem_filter.mp hg₂).2 ⟨a0, ha0_lt⟩]
                exact h2.ne (by simp [Fin.ext_iff]; omega)
              have hlast : g₁ (Fin.last j) = g₂ (Fin.last j) :=
                (polyFacIdx_bijective (Nat.mul_pos hr hm) hodd (g0 ⟨a0, ha0_lt⟩) _).unique
                  ⟨hne1, rfl⟩ ⟨hne2, heq.symm⟩
              funext a
              by_cases ha : a = Fin.last j
              · subst ha; exact hlast
              · have hlt : a.val < j := by have := a.isLt; have : a.val ≠ j := fun h => ha (Fin.ext h); omega
                exact congrFun ((mem_filter.mp hg₁).2.trans (mem_filter.mp hg₂).2.symm) ⟨a.val, hlt⟩
          have hsd : (Finset.univ \ usedFacs).card = r * m - usedFacs.card := by
            have := Finset.card_sdiff_add_card_eq_card (subset_univ usedFacs)
            simp only [Finset.card_univ, Fintype.card_fin] at this; omega
          change _ ≤ bound j
          have h1 : r * m - usedFacs.card ≤ bound j := by
            dsimp only [prev] at hcard_used
            omega
          exact le_trans hcard_ext (hsd ▸ h1)
      calc (validPref (j + 1)).card
          = ∑ g0 ∈ validPref j, ((validPref (j + 1)).filter (fun g => rest g = g0)).card :=
            card_eq_sum_fiber (validPref (j + 1)) (validPref j) rest hmem_rest
        _ ≤ ∑ _g0 ∈ validPref j, bound j := Finset.sum_le_sum hfib
        _ = (validPref j).card * bound j := by simp
        _ ≤ (List.range j).foldl (fun acc i => acc * bound i) 1 * bound j := Nat.mul_le_mul_right _ (ih (by omega))
  -- Map IdistFac injectively into validPref seq.length
  let eIdx : Fin seq.length ≃ Fin k :=
    Equiv.ofBijective (fun i => seq[i.val]'i.isLt)
      (by
        constructor
        · intro a b hab; have := (List.nodup_iff_injective_getElem.mp hnodup) hab; exact Fin.ext (by omega)
        · intro x; rcases List.mem_iff_getElem.mp (hfull x) with ⟨i, hi, he⟩
          exact ⟨⟨i, hi⟩, he⟩)
  have hinj_card : (IdistFac hm hr H).card ≤ (validPref seq.length).card := by
    refine Finset.card_le_card_of_injOn (fun f => f ∘ eIdx) ?_ ?_
    · intro f hf
      have hd := (mem_filter.mp hf).2
      refine mem_filter.mpr ⟨mem_univ _, hd.1.comp eIdx.injective, fun a b c d _ hab hcd hfeq => ?_⟩
      have hs := hd.2 (eIdx a) (eIdx b) (eIdx c) (eIdx d) hab hcd hfeq
      simp only [Sym2.eq_iff] at hs ⊢
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; exact ⟨eIdx.injective h1, eIdx.injective h2⟩
      · right; exact ⟨eIdx.injective h1, eIdx.injective h2⟩
    · intro f₁ _ f₂ _ heq; funext x; simpa [Function.comp] using congrFun heq (eIdx.symm x)
  exact le_trans hinj_card (hprefix_le seq.length le_rfl)

/-! ### Phase 2: Binomial Step Lemmas, `K_{5,b}` (odd `b ≥ 67`), `K_{11,11}`, and `K_{a,a}` (`a ≥ 11`) -/

/-- Exact central-ish binomial step identity:
`C(3(m+1), m+1) * (2(m+1)(2m+1)) = C(3m, m) * (3(3m+2)(3m+1))`. -/
lemma choose_3m_step_eq (m : ℕ) :
    (3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1)) =
    (3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1)) := by
  have h6 : (3 * m + 3).choose (m + 1) * (m + 1) = (3 * m + 2).choose m * (3 * m + 3) := by
    have := Nat.add_one_mul_choose_eq (3 * m + 2) m
    simpa [Nat.mul_comm, Nat.add_assoc] using this.symm
  have h7 : (3 * m + 2).choose m * (2 * m + 2) = (3 * m + 1).choose m * (3 * m + 2) := by
    have := Nat.choose_mul_succ_eq (3 * m + 1) m
    have hsub : 3 * m + 1 + 1 - m = 2 * m + 2 := by omega
    rw [hsub, show 3 * m + 1 + 1 = 3 * m + 2 by omega] at this
    exact this.symm
  have h8 : (3 * m + 1).choose m * (2 * m + 1) = (3 * m).choose m * (3 * m + 1) := by
    have := Nat.choose_mul_succ_eq (3 * m) m
    have hsub : 3 * m + 1 - m = 2 * m + 1 := by omega
    rw [hsub] at this; exact this.symm
  have hmul : (3 * m + 3).choose (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1)) =
      (3 * m).choose m * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) := by
    calc (3 * m + 3).choose (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1))
        = ((3 * m + 3).choose (m + 1) * (m + 1)) * (2 * m + 2) * (2 * m + 1) := by ring
      _ = ((3 * m + 2).choose m * (2 * m + 2)) * (2 * m + 1) * (3 * m + 3) := by rw [h6]; ring
      _ = ((3 * m + 1).choose m * (2 * m + 1)) * (3 * m + 2) * (3 * m + 3) := by rw [h7]; ring
      _ = (3 * m).choose m * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) := by rw [h8]; ring
  have h3m : 3 * (m + 1) = 3 * m + 3 := by ring
  rw [h3m]
  have hcancel : (3 * m + 3).choose (m + 1) * (2 * (m + 1) * (2 * m + 1)) * (m + 1) =
      (3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1)) * (m + 1) := by
    linarith [hmul]
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1) hcancel

/-- Rational lower-bound step lemma for `C(3m, m)`. -/
lemma choose_3m_step_rat {m0 num den : ℕ}
    (hstep : ∀ m ≥ m0, num * (2 * (m + 1) * (2 * m + 1)) ≤ den * (3 * (3 * m + 2) * (3 * m + 1))) :
    ∀ m ≥ m0, num * (3 * m).choose m ≤ den * (3 * (m + 1)).choose (m + 1) := by
  intro m hm
  have hpos : 0 < 2 * (m + 1) * (2 * m + 1) := by positivity
  have hmul : (num * (3 * m).choose m) * (2 * (m + 1) * (2 * m + 1)) ≤
      (den * (3 * (m + 1)).choose (m + 1)) * (2 * (m + 1) * (2 * m + 1)) := by
    calc (num * (3 * m).choose m) * (2 * (m + 1) * (2 * m + 1))
        = (3 * m).choose m * (num * (2 * (m + 1) * (2 * m + 1))) := by ring
      _ ≤ (3 * m).choose m * (den * (3 * (3 * m + 2) * (3 * m + 1))) :=
          Nat.mul_le_mul_left _ (hstep m hm)
      _ = den * ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) := by ring
      _ = den * ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) := by
          rw [← choose_3m_step_eq m]
      _ = (den * (3 * (m + 1)).choose (m + 1)) * (2 * (m + 1) * (2 * m + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Iterated rational lower-bound step lemma for `C(3m, m)`. -/
lemma choose_3m_step_rat_iter {m0 num den : ℕ} (hden : 0 < den)
    (hstep : ∀ m ≥ m0, num * (2 * (m + 1) * (2 * m + 1)) ≤ den * (3 * (3 * m + 2) * (3 * m + 1)))
    (k : ℕ) :
    num ^ k * (3 * m0).choose m0 ≤ den ^ k * (3 * (m0 + k)).choose (m0 + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := choose_3m_step_rat hstep (m0 + k) (by omega)
    have hmul : (num ^ (k + 1) * (3 * m0).choose m0) * den ≤
        (den ^ (k + 1) * (3 * (m0 + (k + 1))).choose (m0 + (k + 1))) * den := by
      calc (num ^ (k + 1) * (3 * m0).choose m0) * den
          = (num * den) * (num ^ k * (3 * m0).choose m0) := by ring
        _ ≤ (num * den) * (den ^ k * (3 * (m0 + k)).choose (m0 + k)) :=
            Nat.mul_le_mul_left _ ih
        _ = (den ^ (k + 1)) * (num * (3 * (m0 + k)).choose (m0 + k)) := by ring
        _ ≤ (den ^ (k + 1)) * (den * (3 * (m0 + k + 1)).choose (m0 + k + 1)) :=
            Nat.mul_le_mul_left _ hs
        _ = (den ^ (k + 1) * (3 * (m0 + (k + 1))).choose (m0 + (k + 1))) * den := by
            rw [Nat.add_assoc]; ring
    exact Nat.le_of_mul_le_mul_right hmul hden

/-- Uniform upper-bound step lemma: `4 * C(3(m+1), m+1) ≤ 27 * C(3m, m)`. -/
lemma choose_3m_step_ub (m : ℕ) :
    4 * (3 * (m + 1)).choose (m + 1) ≤ 27 * (3 * m).choose m := by
  have hpos : 0 < 2 * (m + 1) * (2 * m + 1) := by positivity
  have hineq : 4 * (3 * (3 * m + 2) * (3 * m + 1)) ≤ 27 * (2 * (m + 1) * (2 * m + 1)) := by
    nlinarith
  have hmul : (4 * (3 * (m + 1)).choose (m + 1)) * (2 * (m + 1) * (2 * m + 1)) ≤
      (27 * (3 * m).choose m) * (2 * (m + 1) * (2 * m + 1)) := by
    calc (4 * (3 * (m + 1)).choose (m + 1)) * (2 * (m + 1) * (2 * m + 1))
        = 4 * ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) := by ring
      _ = 4 * ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) := by rw [choose_3m_step_eq m]
      _ = (3 * m).choose m * (4 * (3 * (3 * m + 2) * (3 * m + 1))) := by ring
      _ ≤ (3 * m).choose m * (27 * (2 * (m + 1) * (2 * m + 1))) := Nat.mul_le_mul_left _ hineq
      _ = (27 * (3 * m).choose m) * (2 * (m + 1) * (2 * m + 1)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

/-- Exact telescoping identity avoiding kernel reduction of large `Nat.choose`:
`C(3b, b) * ∏_{m ∈ [a,b)} 2(m+1)(2m+1) = C(3a, a) * ∏_{m ∈ [a,b)} 3(3m+2)(3m+1)`. -/
lemma choose_3m_telescope (a b : ℕ) (hab : a ≤ b) :
    (3 * b).choose b * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) =
    (3 * a).choose a * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1))) := by
  induction b with
  | zero =>
    have : a = 0 := by omega
    subst this; simp
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; simp
    · have hab' : a ≤ b := by omega
      rw [Finset.prod_Ico_succ_top hab', Finset.prod_Ico_succ_top hab']
      calc (3 * (b + 1)).choose (b + 1) *
            ((∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) * (2 * (b + 1) * (2 * b + 1)))
          = ((3 * (b + 1)).choose (b + 1) * (2 * (b + 1) * (2 * b + 1))) *
              (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) := by ring
        _ = ((3 * b).choose b * (3 * (3 * b + 2) * (3 * b + 1))) *
              (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) := by rw [choose_3m_step_eq b]
        _ = ((3 * b).choose b * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1)))) *
              (3 * (3 * b + 2) * (3 * b + 1)) := by ring
        _ = (3 * a).choose a *
              ((∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1))) * (3 * (3 * b + 2) * (3 * b + 1))) := by
            rw [ih hab']; ring

/-- Helper: `C(3m, m-1) * (2m + 1) = C(3m, m) * m` for `m ≥ 1`. -/
private lemma choose_3m_prev_eq {m : ℕ} (hm : 1 ≤ m) :
    (3 * m).choose (m - 1) * (2 * m + 1) = (3 * m).choose m * m := by
  have h := Nat.choose_succ_right_eq (3 * m) (m - 1)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : 3 * m - (m - 1) = 2 * m + 1 := by omega
  rw [h1, h2] at h
  exact h.symm

/-- Automorphism set of `graphKab 5 b` of exact size `5! * b!`. -/
private lemma exists_aut_K5b (b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b))),
      AutSet.card = Nat.factorial 5 * Nat.factorial b ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b), (graphKab 5 b).Adj (σ u) (σ v) ↔ (graphKab 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 5) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (5 + b)) := {
    toFun := fun u =>
      if hu : u.val < 5 then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < 5 then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < 5
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
        omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < 5
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (5 + b), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < 5
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < 5) ≠ ((mkP p v).val < 5) ↔ (u.val < 5) ≠ (v.val < 5)
    simp only [hside]

/-- Automorphism set of `graphKabContract 5 b` of exact size `4! * (b - 1)!`. -/
private lemma exists_aut_K5bContract (b : ℕ) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b - 1))),
      AutSet.card = Nat.factorial 4 * Nat.factorial (b - 1) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b - 1),
        (graphKabContract 5 b).Adj (σ u) (σ v) ↔ (graphKabContract 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin (b - 1))) : Equiv.Perm (Fin (5 + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < 5 then ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val, by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < 5 then ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < 5
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu, dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
        · simp only [dif_neg h0, dif_neg hu, dif_neg (show 5 + (p.2 ⟨u.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < 5
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv, dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
        · simp only [dif_neg h0, dif_neg hv, dif_neg (show 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have h0 : ∀ x : Fin (5 + b - 1), (mkP p x).val = 0 ↔ x.val = 0 := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5 <;> simp [hx0, hx]
    have hside : ∀ x : Fin (5 + b - 1), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5
        · rw [dif_pos hx]; have := (p.1 ⟨x.val - 1, by omega⟩).isLt; simp [hx]; omega
        · rw [dif_neg hx]; simp [hx]
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < 5) ≠ ((mkP p v).val < 5))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < 5) ≠ (v.val < 5)))
    simp only [(mkP p).injective.ne_iff, h0, hside]

/-- Helper: descending factorial product for `5*(3b - j)` over `j = 0..b-1`. -/
private lemma foldl_5_desc (b : ℕ) :
    ∀ k ≤ b, (List.range k).foldl (fun acc j => acc * (5 * (3 * b - j))) 1 =
      5 ^ k * (3 * b).descFactorial k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), Nat.descFactorial_succ, pow_succ]
    ring

private lemma foldl_mul_pull (f : ℕ → ℕ) (xs : List ℕ) (acc : ℕ) :
    xs.foldl (fun a j => a * f j) acc = acc * xs.foldl (fun a j => a * f j) 1 := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (acc * f x), ih (1 * f x)]
    ring

private lemma chain2_mul_le {a1 a2 b1 b2 c0 c1 c2 : ℕ}
    (h1 : a1 * c0 ≤ b1 * c1) (h2 : a2 * c1 ≤ b2 * c2) :
    (a1 * a2) * c0 ≤ (b1 * b2) * c2 :=
  calc (a1 * a2) * c0 = a2 * (a1 * c0) := by ring
    _ ≤ a2 * (b1 * c1) := Nat.mul_le_mul_left _ h1
    _ = b1 * (a2 * c1) := by ring
    _ ≤ b1 * (b2 * c2) := Nat.mul_le_mul_left _ h2
    _ = (b1 * b2) * c2 := by ring

private lemma chain3_mul_le {a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : ℕ}
    (h1 : a1 * c0 ≤ b1 * c1) (h2 : a2 * c1 ≤ b2 * c2) (h3 : a3 * c2 ≤ b3 * c3) :
    (a1 * a2 * a3) * c0 ≤ (b1 * b2 * b3) * c3 := by
  have h12 := chain2_mul_le h1 h2
  have h123 := chain2_mul_le h12 h3
  simpa [mul_assoc] using h123

private lemma mul_choose_lt_of_bound {A B C0 C1 P Q : ℕ}
    (hC0 : 0 < C0) (hnum : A * P < B * Q) (hC : Q * C0 ≤ P * C1) :
    A * C0 < B * C1 := by
  have hmul : (A * C0) * P < (B * C1) * P :=
    calc (A * C0) * P = (A * P) * C0 := by ring
      _ < (B * Q) * C0 := Nat.mul_lt_mul_of_pos_right hnum hC0
      _ = B * (Q * C0) := by ring
      _ ≤ B * (P * C1) := Nat.mul_le_mul_left _ hC
      _ = (B * C1) * P := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma K5b_base_67 :
    (15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67 * (3 * 67).choose 67 * 3 ^ (5 * 67) <
    120 * (15 * 67).choose (5 * 67) := by
  -- Base b = 67: cancel C(201, 67) using 3-range step lower bound (ZERO Nat.choose reduction!)
  have hs1 : 67 ^ 33 * (3 * 67).choose 67 ≤ 10 ^ 33 * (3 * 100).choose 100 := by
    have h := choose_3m_step_rat_iter (m0 := 67) (num := 67) (den := 10) (by decide)
      (fun m hm => by nlinarith) 33
    rw [show (67 + 33 : ℕ) = 100 by omega] at h
    exact h
  have hs2 : 6716 ^ 80 * (3 * 100).choose 100 ≤ 1000 ^ 80 * (3 * 180).choose 180 := by
    have h := choose_3m_step_rat_iter (m0 := 100) (num := 6716) (den := 1000) (by decide)
      (fun m hm => by nlinarith) 80
    rw [show (100 + 80 : ℕ) = 180 by omega] at h
    exact h
  have hs3 : 6731 ^ 155 * (3 * 180).choose 180 ≤ 1000 ^ 155 * (3 * 335).choose 335 := by
    have h := choose_3m_step_rat_iter (m0 := 180) (num := 6731) (den := 1000) (by decide)
      (fun m hm => by nlinarith) 155
    rw [show (180 + 155 : ℕ) = 335 by omega] at h
    exact h
  have hC_lb : (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155) * (3 * 67).choose 67 ≤
      (10 ^ 33 * 1000 ^ 235) * (15 * 67).choose (5 * 67) := by
    have h123 := chain3_mul_le hs1 hs2 hs3
    rw [show (15 * 67 : ℕ) = 3 * 335 by decide, show (5 * 67 : ℕ) = 335 by decide]
    rw [show (10 ^ 33 * 1000 ^ 80 * 1000 ^ 155 : ℕ) = 10 ^ 33 * 1000 ^ 235 by
      rw [mul_assoc, ← pow_add]] at h123
    exact h123
  -- 5-sig-digit squaring chain (zero maxRecDepth, zero exponentiation threshold warning!)
  have hnum_lt :
      ((15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67 * 3 ^ (5 * 67)) * (10 ^ 33 * 1000 ^ 235) <
      120 * (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155) := by
    have hA : (15 * 67 + 1) ^ 5 * (2 * 67) ≤ 120 * 11506 * 10 ^ 11 := by norm_num
    have h53 : 5 ^ 67 * 3 ^ (5 * 67) = 1215 ^ 67 := by
      rw [pow_mul, ← mul_pow]; norm_num
    have hbase_step : 1215 * 10 ^ 9 ≤ 60295 * 67 ^ 4 := by norm_num
    have hbase_pow : 1215 ^ 67 * 10 ^ 603 ≤ 60295 ^ 67 * 67 ^ 268 := by
      calc 1215 ^ 67 * 10 ^ 603 = (1215 * 10 ^ 9) ^ 67 := by rw [mul_pow, ← pow_mul]
        _ ≤ (60295 * 67 ^ 4) ^ 67 := Nat.pow_le_pow_left hbase_step 67
        _ = 60295 ^ 67 * 67 ^ 268 := by rw [mul_pow, ← pow_mul]
    have hu2 : 60295 ^ 2 ≤ 36355 * 10 ^ 5 := by norm_num
    have hu4 : 60295 ^ 4 ≤ 13217 * 10 ^ 15 := by
      calc 60295 ^ 4 = (60295 ^ 2) ^ 2 := by ring
        _ ≤ (36355 * 10 ^ 5) ^ 2 := Nat.pow_le_pow_left hu2 2
        _ = 36355 ^ 2 * 10 ^ 10 := by rw [mul_pow, ← pow_mul]
        _ ≤ (13217 * 10 ^ 5) * 10 ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 13217 * 10 ^ 15 := by rw [mul_assoc, ← pow_add]
    have hu8 : 60295 ^ 8 ≤ 17469 * 10 ^ 34 := by
      calc 60295 ^ 8 = (60295 ^ 4) ^ 2 := by ring
        _ ≤ (13217 * 10 ^ 15) ^ 2 := Nat.pow_le_pow_left hu4 2
        _ = 13217 ^ 2 * 10 ^ 30 := by rw [mul_pow, ← pow_mul]
        _ ≤ (17469 * 10 ^ 4) * 10 ^ 30 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 17469 * 10 ^ 34 := by rw [mul_assoc, ← pow_add]
    have hu16 : 60295 ^ 16 ≤ 30517 * 10 ^ 72 := by
      calc 60295 ^ 16 = (60295 ^ 8) ^ 2 := by ring
        _ ≤ (17469 * 10 ^ 34) ^ 2 := Nat.pow_le_pow_left hu8 2
        _ = 17469 ^ 2 * 10 ^ 68 := by rw [mul_pow, ← pow_mul]
        _ ≤ (30517 * 10 ^ 4) * 10 ^ 68 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 30517 * 10 ^ 72 := by rw [mul_assoc, ← pow_add]
    have hu32 : 60295 ^ 32 ≤ 93129 * 10 ^ 148 := by
      calc 60295 ^ 32 = (60295 ^ 16) ^ 2 := by ring
        _ ≤ (30517 * 10 ^ 72) ^ 2 := Nat.pow_le_pow_left hu16 2
        _ = 30517 ^ 2 * 10 ^ 144 := by rw [mul_pow, ← pow_mul]
        _ ≤ (93129 * 10 ^ 4) * 10 ^ 144 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 93129 * 10 ^ 148 := by rw [mul_assoc, ← pow_add]
    have hu64 : 60295 ^ 64 ≤ 86731 * 10 ^ 301 := by
      calc 60295 ^ 64 = (60295 ^ 32) ^ 2 := by rw [← pow_mul]
        _ ≤ (93129 * 10 ^ 148) ^ 2 := Nat.pow_le_pow_left hu32 2
        _ = 93129 ^ 2 * 10 ^ 296 := by rw [mul_pow, ← pow_mul]
        _ ≤ (86731 * 10 ^ 5) * 10 ^ 296 := Nat.mul_le_mul_right _ (by norm_num)
        _ = 86731 * 10 ^ 301 := by rw [mul_assoc, ← pow_add]
    have hu67 : 60295 ^ 67 ≤ 86731 * 21921 * 10 ^ 311 := by
      calc 60295 ^ 67 = 60295 ^ 64 * 60295 ^ 3 := by rw [← pow_add]
        _ ≤ (86731 * 10 ^ 301) * (21921 * 10 ^ 10) := Nat.mul_le_mul hu64 (by norm_num)
        _ = 86731 * 21921 * 10 ^ 311 := by
            rw [mul_assoc 86731, mul_left_comm (10 ^ 301) 21921, ← mul_assoc 86731 21921, ← pow_add]
    have hr1_base : 10119 * 6700 ^ 5 ≤ 6716 ^ 5 * 10000 := by norm_num
    have hr1_pow : 10119 ^ 16 * 6700 ^ 80 ≤ 6716 ^ 80 * 10000 ^ 16 := by
      calc 10119 ^ 16 * 6700 ^ 80 = (10119 * 6700 ^ 5) ^ 16 := by rw [mul_pow, ← pow_mul]
        _ ≤ (6716 ^ 5 * 10000) ^ 16 := Nat.pow_le_pow_left hr1_base 16
        _ = 6716 ^ 80 * 10000 ^ 16 := by rw [mul_pow, ← pow_mul]
    have hr1_lb : 12075 * 10000 ^ 15 ≤ 10119 ^ 16 := by
      have l2 : 10239 * 10000 ≤ 10119 ^ 2 := by norm_num
      have l4 : 10483 * 10000 ^ 3 ≤ 10119 ^ 4 := by
        calc 10483 * 10000 ^ 3 = (10483 * 10000) * 10000 ^ 2 := by ring
          _ ≤ 10239 ^ 2 * 10000 ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (10239 * 10000) ^ 2 := by ring
          _ ≤ (10119 ^ 2) ^ 2 := Nat.pow_le_pow_left l2 2
          _ = 10119 ^ 4 := by ring
      have l8 : 10989 * 10000 ^ 7 ≤ 10119 ^ 8 := by
        calc 10989 * 10000 ^ 7 = (10989 * 10000) * 10000 ^ 6 := by ring
          _ ≤ 10483 ^ 2 * 10000 ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (10483 * 10000 ^ 3) ^ 2 := by ring
          _ ≤ (10119 ^ 4) ^ 2 := Nat.pow_le_pow_left l4 2
          _ = 10119 ^ 8 := by ring
      calc 12075 * 10000 ^ 15 = (12075 * 10000) * 10000 ^ 14 := by ring
        _ ≤ 10989 ^ 2 * 10000 ^ 14 := Nat.mul_le_mul_right _ (by norm_num)
        _ = (10989 * 10000 ^ 7) ^ 2 := by ring
        _ ≤ (10119 ^ 8) ^ 2 := Nat.pow_le_pow_left l8 2
        _ = 10119 ^ 16 := by ring
    have hr1_tot : 12075 * 6700 ^ 80 ≤ 6716 ^ 80 * 10000 := by
      have h := le_trans (Nat.mul_le_mul_right (6700 ^ 80) hr1_lb) hr1_pow
      have h2 : (12075 * 6700 ^ 80) * 10000 ^ 15 ≤ (6716 ^ 80 * 10000) * 10000 ^ 15 := by
        calc (12075 * 6700 ^ 80) * 10000 ^ 15
            = 12075 * 10000 ^ 15 * 6700 ^ 80 := by rw [mul_right_comm]
          _ ≤ 6716 ^ 80 * 10000 ^ 16 := h
          _ = (6716 ^ 80 * 10000) * 10000 ^ 15 := by rw [mul_assoc, ← pow_succ']
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    have hr2_base : 10233 * 6700 ^ 5 ≤ 6731 ^ 5 * 10000 := by norm_num
    have hr2_pow : 10233 ^ 31 * 6700 ^ 155 ≤ 6731 ^ 155 * 10000 ^ 31 := by
      calc 10233 ^ 31 * 6700 ^ 155 = (10233 * 6700 ^ 5) ^ 31 := by rw [mul_pow, ← pow_mul]
        _ ≤ (6731 ^ 5 * 10000) ^ 31 := Nat.pow_le_pow_left hr2_base 31
        _ = 6731 ^ 155 * 10000 ^ 31 := by rw [mul_pow, ← pow_mul]
    have hr2_lb : (10233 * 10471 * 10964 * 12020 * 14448) * 10000 ^ 26 ≤ 10233 ^ 31 := by
      have l2 : 10471 * 10000 ≤ 10233 ^ 2 := by norm_num
      have l4 : 10964 * 10000 ^ 3 ≤ 10233 ^ 4 := by
        calc 10964 * 10000 ^ 3 = (10964 * 10000) * 10000 ^ 2 := by ring
          _ ≤ 10471 ^ 2 * 10000 ^ 2 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (10471 * 10000) ^ 2 := by ring
          _ ≤ (10233 ^ 2) ^ 2 := Nat.pow_le_pow_left l2 2
          _ = 10233 ^ 4 := by ring
      have l8 : 12020 * 10000 ^ 7 ≤ 10233 ^ 8 := by
        calc 12020 * 10000 ^ 7 = (12020 * 10000) * 10000 ^ 6 := by ring
          _ ≤ 10964 ^ 2 * 10000 ^ 6 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (10964 * 10000 ^ 3) ^ 2 := by ring
          _ ≤ (10233 ^ 4) ^ 2 := Nat.pow_le_pow_left l4 2
          _ = 10233 ^ 8 := by ring
      have l16 : 14448 * 10000 ^ 15 ≤ 10233 ^ 16 := by
        calc 14448 * 10000 ^ 15 = (14448 * 10000) * 10000 ^ 14 := by ring
          _ ≤ 12020 ^ 2 * 10000 ^ 14 := Nat.mul_le_mul_right _ (by norm_num)
          _ = (12020 * 10000 ^ 7) ^ 2 := by ring
          _ ≤ (10233 ^ 8) ^ 2 := Nat.pow_le_pow_left l8 2
          _ = 10233 ^ 16 := by ring
      calc (10233 * 10471 * 10964 * 12020 * 14448) * 10000 ^ 26
          = 10233 * (10471 * 10000) * (10964 * 10000 ^ 3) * (12020 * 10000 ^ 7) * (14448 * 10000 ^ 15) := by ring
        _ ≤ 10233 * 10233 ^ 2 * 10233 ^ 4 * 10233 ^ 8 * 10233 ^ 16 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ l2) l4) l8) l16
        _ = 10233 ^ 31 := by ring
    have hr2_tot : (10233 * 10471 * 10964 * 12020 * 14448) * 6700 ^ 155 ≤ 6731 ^ 155 * 10000 ^ 5 := by
      have h := le_trans (Nat.mul_le_mul_right (6700 ^ 155) hr2_lb) hr2_pow
      have h2 : ((10233 * 10471 * 10964 * 12020 * 14448) * 6700 ^ 155) * 10000 ^ 26 ≤
          (6731 ^ 155 * 10000 ^ 5) * 10000 ^ 26 := by
        calc ((10233 * 10471 * 10964 * 12020 * 14448) * 6700 ^ 155) * 10000 ^ 26
            = (10233 * 10471 * 10964 * 12020 * 14448) * 10000 ^ 26 * 6700 ^ 155 := by rw [mul_right_comm]
          _ ≤ 6731 ^ 155 * 10000 ^ 31 := h
          _ = (6731 ^ 155 * 10000 ^ 5) * 10000 ^ 26 := by rw [mul_assoc, ← pow_add]
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    have hfin : 11506 * 86731 * 21921 * 10 ^ 11 < 12075 * (10233 * 10471 * 10964 * 12020 * 14448) := by
      norm_num
    have hten : (10 ^ 33 * 1000 ^ 235 : ℕ) = 10 ^ 738 := by
      rw [show (1000 : ℕ) = 10 ^ 3 by norm_num, ← pow_mul, ← pow_add]
    have h67_split : (6700 : ℕ) ^ 80 * 6700 ^ 155 = 67 ^ 235 * 10 ^ 470 := by
      rw [← pow_add, show (6700 : ℕ) = 67 * 10 ^ 2 by norm_num, mul_pow, ← pow_mul]
    have h1000_24 : (10000 : ℕ) * 10000 ^ 5 = 10 ^ 24 := by
      rw [show (10000 : ℕ) = 10 ^ 4 by norm_num, ← pow_mul, ← pow_add]
    have hcomb_lb :
        (12075 * (10233 * 10471 * 10964 * 12020 * 14448)) * (67 ^ 268 * 10 ^ 470) ≤
        (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155) * 10 ^ 24 := by
      have hr12 := Nat.mul_le_mul hr1_tot hr2_tot
      set R2 := 10233 * 10471 * 10964 * 12020 * 14448
      have hr12' : (12075 * R2) * (67 ^ 235 * 10 ^ 470) ≤ (6716 ^ 80 * 6731 ^ 155) * 10 ^ 24 := by
        calc (12075 * R2) * (67 ^ 235 * 10 ^ 470)
            = (12075 * R2) * (6700 ^ 80 * 6700 ^ 155) := by rw [← h67_split]
          _ = (12075 * 6700 ^ 80) * (R2 * 6700 ^ 155) := by rw [mul_mul_mul_comm]
          _ ≤ (6716 ^ 80 * 10000) * (6731 ^ 155 * 10000 ^ 5) := hr12
          _ = (6716 ^ 80 * 6731 ^ 155) * (10000 * 10000 ^ 5) := by rw [mul_mul_mul_comm]
          _ = (6716 ^ 80 * 6731 ^ 155) * 10 ^ 24 := by rw [h1000_24]
      calc (12075 * R2) * (67 ^ 268 * 10 ^ 470)
          = (12075 * R2) * ((67 ^ 33 * 67 ^ 235) * 10 ^ 470) := by
              rw [show (67 : ℕ) ^ 268 = 67 ^ 33 * 67 ^ 235 by rw [← pow_add]]
        _ = 67 ^ 33 * ((12075 * R2) * (67 ^ 235 * 10 ^ 470)) := by
              rw [mul_assoc (67 ^ 33), mul_left_comm (12075 * R2)]
        _ ≤ 67 ^ 33 * ((6716 ^ 80 * 6731 ^ 155) * 10 ^ 24) := Nat.mul_le_mul_left _ hr12'
        _ = (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155) * 10 ^ 24 := by
              rw [← mul_assoc (67 ^ 33), ← mul_assoc (67 ^ 33)]
    have hscaled :
        (((15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67 * 3 ^ (5 * 67)) * (10 ^ 33 * 1000 ^ 235)) * 10 ^ 24 <
        (120 * (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155)) * 10 ^ 24 := by
      have h1 : (15 * 67 + 1) ^ 5 * (2 * 67) * (1215 ^ 67 * 10 ^ 603) ≤
          (120 * 11506 * 10 ^ 11) * (86731 * 21921 * 10 ^ 311 * 67 ^ 268) :=
        Nat.mul_le_mul hA (le_trans hbase_pow (Nat.mul_le_mul_right _ hu67))
      have h67p : 0 < 67 ^ 268 := pow_pos (by decide : 0 < 67) 268
      set A0 := (15 * 67 + 1) ^ 5 * (2 * 67)
      set C0 := 11506 * 86731 * 21921 * 10 ^ 11
      set C1 := 12075 * (10233 * 10471 * 10964 * 12020 * 14448)
      set P := 67 ^ 268 * 10 ^ 470
      have hLHS_eq : (A0 * 5 ^ 67 * 3 ^ (5 * 67) * (10 ^ 33 * 1000 ^ 235)) * 10 ^ 24 =
          (A0 * (1215 ^ 67 * 10 ^ 603)) * 10 ^ 159 := by
        rw [mul_assoc A0, h53, hten, mul_assoc (A0 * 1215 ^ 67), ← pow_add,
            show (738 + 24 : ℕ) = 603 + 159 by decide, pow_add,
            ← mul_assoc (A0 * 1215 ^ 67), mul_assoc A0]
      have hMID_eq : ((120 * 11506 * 10 ^ 11) * (86731 * 21921 * 10 ^ 311 * 67 ^ 268)) * 10 ^ 159 =
          (120 * C0) * P := by
        calc ((120 * 11506 * 10 ^ 11) * (86731 * 21921 * 10 ^ 311 * 67 ^ 268)) * 10 ^ 159
            = (120 * (11506 * 86731 * 21921 * 10 ^ 11)) * (67 ^ 268 * (10 ^ 311 * 10 ^ 159)) := by
                ac_rfl
          _ = (120 * C0) * P := by rw [← pow_add]
      calc (A0 * 5 ^ 67 * 3 ^ (5 * 67) * (10 ^ 33 * 1000 ^ 235)) * 10 ^ 24
          = (A0 * (1215 ^ 67 * 10 ^ 603)) * 10 ^ 159 := hLHS_eq
        _ ≤ ((120 * 11506 * 10 ^ 11) * (86731 * 21921 * 10 ^ 311 * 67 ^ 268)) * 10 ^ 159 :=
            Nat.mul_le_mul_right _ h1
        _ = (120 * C0) * P := hMID_eq
        _ < (120 * C1) * P :=
            Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hfin (by decide))
              (Nat.mul_pos h67p (pow_pos (by decide : 0 < 10) 470))
        _ = 120 * (C1 * P) := by rw [mul_assoc]
        _ ≤ 120 * ((67 ^ 33 * 6716 ^ 80 * 6731 ^ 155) * 10 ^ 24) :=
            Nat.mul_le_mul_left _ hcomb_lb
        _ = (120 * (67 ^ 33 * 6716 ^ 80 * 6731 ^ 155)) * 10 ^ 24 := by rw [← mul_assoc]
    exact Nat.lt_of_mul_lt_mul_right hscaled
  have hrearr :
      (15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67 * (3 * 67).choose 67 * 3 ^ (5 * 67) =
      ((15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67 * 3 ^ (5 * 67)) * (3 * 67).choose 67 := by
    let a := (15 * 67 + 1) ^ 5 * (2 * 67) * 5 ^ 67
    let c := (3 * 67).choose 67
    let d := 3 ^ (5 * 67)
    exact mul_right_comm a c d
  rw [hrearr]
  exact mul_choose_lt_of_bound (Nat.choose_pos (by decide)) hnum_lt hC_lb

private lemma K5b_main_ineq : ∀ n ≥ 67,
    (15 * n + 1) ^ 5 * (2 * n) * 5 ^ n * (3 * n).choose n * 3 ^ (5 * n) <
    120 * (15 * n).choose (5 * n) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact K5b_base_67
  | succ n0 hn0 ih' =>
    have hpow5 : 10 * (15 * (n0 + 1) + 1) ^ 5 ≤ 11 * (15 * n0 + 1) ^ 5 := by
      have hlin : 1006 * (15 * (n0 + 1) + 1) ≤ 1021 * (15 * n0 + 1) := by omega
      have hpow_l : 1006 ^ 5 * (15 * (n0 + 1) + 1) ^ 5 ≤ 1021 ^ 5 * (15 * n0 + 1) ^ 5 := by
        calc 1006 ^ 5 * (15 * (n0 + 1) + 1) ^ 5 = (1006 * (15 * (n0 + 1) + 1)) ^ 5 := by ring
          _ ≤ (1021 * (15 * n0 + 1)) ^ 5 := Nat.pow_le_pow_left hlin 5
          _ = 1021 ^ 5 * (15 * n0 + 1) ^ 5 := by ring
      have hconst : 10 * 1021 ^ 5 ≤ 11 * 1006 ^ 5 := by norm_num
      have hmul : (10 * (15 * (n0 + 1) + 1) ^ 5) * 1006 ^ 5 ≤ (11 * (15 * n0 + 1) ^ 5) * 1006 ^ 5 := by
        calc (10 * (15 * (n0 + 1) + 1) ^ 5) * 1006 ^ 5
            = 10 * (1006 ^ 5 * (15 * (n0 + 1) + 1) ^ 5) := by ring
          _ ≤ 10 * (1021 ^ 5 * (15 * n0 + 1) ^ 5) := Nat.mul_le_mul_left _ hpow_l
          _ = (10 * 1021 ^ 5) * (15 * n0 + 1) ^ 5 := by ring
          _ ≤ (11 * 1006 ^ 5) * (15 * n0 + 1) ^ 5 := Nat.mul_le_mul_right _ hconst
          _ = (11 * (15 * n0 + 1) ^ 5) * 1006 ^ 5 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
    have hn_step : 67 * (n0 + 1) ≤ 68 * n0 := by omega
    have hCub : 4 * (3 * (n0 + 1)).choose (n0 + 1) ≤ 27 * (3 * n0).choose n0 := choose_3m_step_ub n0
    have hClb : 67 ^ 5 * (15 * n0).choose (5 * n0) ≤ 10 ^ 5 * (15 * (n0 + 1)).choose (5 * (n0 + 1)) := by
      have h := choose_3m_step_rat_iter (m0 := 5 * n0) (num := 67) (den := 10) (by decide)
        (fun m hm => by nlinarith) 5
      rw [show 3 * (5 * n0) = 15 * n0 by ring,
          show 5 * n0 + 5 = 5 * (n0 + 1) by ring,
          show 3 * (5 * (n0 + 1)) = 15 * (n0 + 1) by ring] at h
      exact h
    have hratio : 11 * 68 * 27 * 1215 * 10 ^ 4 < 4 * 67 ^ 6 := by norm_num
    have hLHS_step :
        (4 * 67 * 10) * ((15 * (n0 + 1) + 1) ^ 5 * (2 * (n0 + 1)) * 5 ^ (n0 + 1) * (3 * (n0 + 1)).choose (n0 + 1) * 3 ^ (5 * (n0 + 1))) ≤
        (11 * 68 * 27 * 1215) * ((15 * n0 + 1) ^ 5 * (2 * n0) * 5 ^ n0 * (3 * n0).choose n0 * 3 ^ (5 * n0)) := by
      calc (4 * 67 * 10) * ((15 * (n0 + 1) + 1) ^ 5 * (2 * (n0 + 1)) * 5 ^ (n0 + 1) * (3 * (n0 + 1)).choose (n0 + 1) * 3 ^ (5 * (n0 + 1)))
          = (10 * (15 * (n0 + 1) + 1) ^ 5) * (67 * (n0 + 1)) * (4 * (3 * (n0 + 1)).choose (n0 + 1)) * (1215 * (2 * 5 ^ n0 * 3 ^ (5 * n0))) := by
            rw [show 5 ^ (n0 + 1) = 5 * 5 ^ n0 by rw [pow_succ']]
            rw [show 3 ^ (5 * (n0 + 1)) = 243 * 3 ^ (5 * n0) by
              rw [show 5 * (n0 + 1) = 5 * n0 + 5 by ring, pow_add,
                  show (3 : ℕ) ^ 5 = 243 by decide, mul_comm]]
            ring
        _ ≤ (11 * (15 * n0 + 1) ^ 5) * (68 * n0) * (27 * (3 * n0).choose n0) * (1215 * (2 * 5 ^ n0 * 3 ^ (5 * n0))) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul hpow5 hn_step) hCub)
        _ = (11 * 68 * 27 * 1215) * ((15 * n0 + 1) ^ 5 * (2 * n0) * 5 ^ n0 * (3 * n0).choose n0 * 3 ^ (5 * n0)) := by ring
    have hmul_tot :
        (4 * 67 * 10 ^ 5) * ((15 * (n0 + 1) + 1) ^ 5 * (2 * (n0 + 1)) * 5 ^ (n0 + 1) * (3 * (n0 + 1)).choose (n0 + 1) * 3 ^ (5 * (n0 + 1))) <
        (4 * 67 * 10 ^ 5) * (120 * (15 * (n0 + 1)).choose (5 * (n0 + 1))) := by
      calc (4 * 67 * 10 ^ 5) * ((15 * (n0 + 1) + 1) ^ 5 * (2 * (n0 + 1)) * 5 ^ (n0 + 1) * (3 * (n0 + 1)).choose (n0 + 1) * 3 ^ (5 * (n0 + 1)))
          = 10 ^ 4 * ((4 * 67 * 10) * ((15 * (n0 + 1) + 1) ^ 5 * (2 * (n0 + 1)) * 5 ^ (n0 + 1) * (3 * (n0 + 1)).choose (n0 + 1) * 3 ^ (5 * (n0 + 1)))) := by ring
        _ ≤ (11 * 68 * 27 * 1215 * 10 ^ 4) * ((15 * n0 + 1) ^ 5 * (2 * n0) * 5 ^ n0 * (3 * n0).choose n0 * 3 ^ (5 * n0)) := by
            rw [show 11 * 68 * 27 * 1215 * 10 ^ 4 = 10 ^ 4 * (11 * 68 * 27 * 1215) by ring]
            calc _ ≤ 10 ^ 4 * ((11 * 68 * 27 * 1215) * _) := Nat.mul_le_mul_left _ hLHS_step
              _ = _ := by ring
        _ < (11 * 68 * 27 * 1215 * 10 ^ 4) * (120 * (15 * n0).choose (5 * n0)) :=
            Nat.mul_lt_mul_of_pos_left ih' (by decide)
        _ < (4 * 67 ^ 6) * (120 * (15 * n0).choose (5 * n0)) :=
            Nat.mul_lt_mul_of_pos_right hratio (Nat.mul_pos (by decide) (Nat.choose_pos (by omega)))
        _ = (4 * 67 * 120) * (67 ^ 5 * (15 * n0).choose (5 * n0)) := by ring
        _ ≤ (4 * 67 * 120) * (10 ^ 5 * (15 * (n0 + 1)).choose (5 * (n0 + 1))) := Nat.mul_le_mul_left _ hClb
        _ = (4 * 67 * 10 ^ 5) * (120 * (15 * (n0 + 1)).choose (5 * (n0 + 1))) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul_tot

/-- **Degeneracy `d = 5` Universal Bipartite Disproof (`K_{5, b}` for ALL odd `b ≥ 67`)**:
Via polygon 1-factorization random 3-partition (`M = 15b, N = 15b + 1`),
zero-`choose` 3-range base at `b = 67` + uniform step `b ↦ b + 1`. -/
theorem not_hasBalancedRainbowProperty_K5b_odd (b : ℕ) (hb : 67 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 5 b) := by
  have hm_ge : 1 ≤ 5 * b := by omega
  have hr_ge : 1 ≤ 3 := by decide
  have hModd : (3 * (5 * b)) % 2 = 1 := by omega
  have hE1 : (graphKab 5 b).edgeFinset.card = 5 * b := card_edges_graphKab 5 b
  have hE2 : (graphKabContract 5 b).edgeFinset.card = 5 * b - 1 :=
    card_edges_graphKabContract (by decide : 1 ≤ 5) (by omega)
  -- Vertex ordering for K_{5,b}: [0, 5, 1, 2, 3, 4, 6, 7, ..., 5+b-1]
  let f1 (i : Fin (5 + b)) : Fin (5 + b) :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val = 1 then ⟨5, by omega⟩
    else if i.val ≤ 5 then ⟨i.val - 1, by omega⟩
    else i
  have hf1_inj : Function.Injective f1 := by
    intro a c hac; have h := congrArg Fin.val hac
    dsimp [f1] at h
    split_ifs at h <;> (try simp only [Fin.val_zero] at h) <;> exact Fin.ext (by omega)
  let L1 : List (Fin (5 + b)) := (List.finRange (5 + b)).map f1
  have hL1_len : L1.length = 5 + b := by simp [L1]
  have hL1_nodup : L1.Nodup := (List.nodup_finRange (5 + b)).map hf1_inj
  have hL1_full : ∀ x : Fin (5 + b), x ∈ L1 := by
    intro x
    have hsurj : Function.Surjective f1 := Finite.surjective_of_injective hf1_inj
    rcases hsurj x with ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  let bnd1 (i : ℕ) : ℕ :=
    if i = 0 then 15 * b + 1
    else if i = 1 then 15 * b
    else if i ≤ 5 then 15 * b + 1
    else 5 * (3 * b - (i - 5))
  have hId1 : (IdistFac hm_ge hr_ge (graphKab 5 b)).card ≤
      (15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * Nat.factorial b := by
    have hstep1 : ∀ i (hi : i < L1.length),
        let u := L1[i]
        let prev := (L1.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphKab 5 b).Adj p.1 p.2)).card / 2
        (∀ x ∈ prev, ¬ (graphKab 5 b).Adj u x) ∧ 3 * (5 * b) + 1 ≤ bnd1 i ∨
        (∃ x ∈ prev, (graphKab 5 b).Adj u x) ∧ 3 * (5 * b) ≤ bnd1 i + prevE := by
      intro i hi
      have hilen : i < 5 + b := by rwa [hL1_len] at hi
      have hLi : L1[i]'hi = f1 ⟨i, hilen⟩ := by
        dsimp [L1]; rw [List.getElem_map, List.getElem_finRange]; rfl
      by_cases h0 : i = 0
      · left; subst h0; refine ⟨fun x hx => ?_, by dsimp [bnd1]; omega⟩
        simp at hx
      · by_cases h1 : i = 1
        · right; subst h1
          have hmem0 : (⟨0, by omega⟩ : Fin (5 + b)) ∈ (L1.take 1).toFinset := by
            rw [List.mem_toFinset, List.mem_iff_getElem]
            exact ⟨0, by rw [List.length_take]; omega, by simp [L1, f1]⟩
          refine ⟨⟨⟨0, by omega⟩, hmem0, by rw [hLi]; simp [f1, graphKab]⟩, by dsimp [bnd1]; omega⟩
        · by_cases hle5 : i ≤ 5
          · right
            have hmem5 : (⟨5, by omega⟩ : Fin (5 + b)) ∈ (L1.take i).toFinset := by
              rw [List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨1, by rw [List.length_take]; omega, by simp [L1, f1]⟩
            refine ⟨⟨⟨5, by omega⟩, hmem5, by rw [hLi]; simp [f1, h0, h1, hle5, graphKab]; omega⟩, ?_⟩
            dsimp [bnd1]; simp only [h0, h1, hle5, ↓reduceIte]; omega
          · right
            have hmem0 : (⟨0, by omega⟩ : Fin (5 + b)) ∈ (L1.take i).toFinset := by
              rw [List.mem_toFinset, List.mem_iff_getElem]
              exact ⟨0, by rw [List.length_take]; omega, by simp [L1, f1]⟩
            refine ⟨⟨⟨0, by omega⟩, hmem0, by rw [hLi]; simp [f1, h0, h1, hle5, graphKab]; omega⟩, ?_⟩
            -- Count edges inside prev: left vertices = {0,1,2,3,4} (size 5), right vertices = {5..i-1} (size i-5)
            let leftP : Finset (Fin (5 + b)) := Finset.univ.filter (fun v => v.val < 5)
            let rightP : Finset (Fin (5 + b)) := Finset.univ.filter (fun v => 5 ≤ v.val ∧ v.val < i)
            have hprev_eq : (L1.take i).toFinset = leftP ∪ rightP := by
              ext v; simp only [List.mem_toFinset, List.mem_iff_getElem, List.length_take,
                List.getElem_take, mem_union, leftP, rightP, mem_filter, mem_univ, true_and]
              constructor
              · rintro ⟨t, ht, rfl⟩
                have hti : t < i := by omega
                have htv : (L1[t]'(by omega)).val = (f1 ⟨t, by omega⟩).val := by simp [L1]
                rw [htv]; dsimp [f1]
                split_ifs <;> (try simp only [Fin.val_zero]) <;> omega
              · intro hv
                rcases hv with hlt5 | ⟨hge5, hlti⟩
                · by_cases hv0 : v.val = 0
                  · exact ⟨0, by omega, Fin.ext (by simp [L1, f1, hv0])⟩
                  · exact ⟨v.val + 1, by omega, Fin.ext (by simp [L1, f1, hv0]; split_ifs <;> omega)⟩
                · by_cases hv5 : v.val = 5
                  · exact ⟨1, by omega, Fin.ext (by simp [L1, f1, hv5])⟩
                  · exact ⟨v.val, by omega, Fin.ext (by simp [L1, f1]; split_ifs <;> omega)⟩
            have hdisj_lr : Disjoint leftP rightP := by
              rw [Finset.disjoint_left]; intro v h1' h2'
              simp only [leftP, rightP, mem_filter, mem_univ, true_and] at h1' h2'; omega
            have hprevE_eq : (((L1.take i).toFinset ×ˢ (L1.take i).toFinset).filter
                (fun p => (graphKab 5 b).Adj p.1 p.2)).card = 2 * (5 * (i - 5)) := by
              rw [hprev_eq]
              have hsplit : ((leftP ∪ rightP) ×ˢ (leftP ∪ rightP)).filter
                    (fun p => (graphKab 5 b).Adj p.1 p.2) =
                  (leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP) := by
                ext ⟨x, y⟩
                simp only [mem_filter, mem_product, mem_union, leftP, rightP, mem_univ, true_and, graphKab]
                by_cases hx : x.val < 5 <;> by_cases hy : y.val < 5 <;> simp [hx, hy]
              rw [hsplit, Finset.card_union_of_disjoint (by
                rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1' h2'
                simp only [mem_product, leftP, rightP, mem_filter, mem_univ, true_and] at h1' h2'; omega)]
              have hlc : leftP.card = 5 := by
                have := Finset.card_bij (s := leftP) (t := (Finset.univ : Finset (Fin 5)))
                  (fun v hv => ⟨v.val, (mem_filter.mp hv).2⟩)
                  (fun _ _ => mem_univ _)
                  (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
                  (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, rfl⟩)
                simpa using this
              have hrc : rightP.card = i - 5 := by
                have := Finset.card_bij (s := rightP) (t := (Finset.univ : Finset (Fin (i - 5))))
                  (fun v hv => ⟨v.val - 5, by have := (mem_filter.mp hv).2; omega⟩)
                  (fun _ _ => mem_univ _)
                  (fun x hx y hy h => by
                    have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                    have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
                  (fun j _ => ⟨⟨5 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, by apply Fin.ext; dsimp; omega⟩)
                simpa using this
              rw [Finset.card_product, Finset.card_product, hlc, hrc]; ring
            dsimp [bnd1]; simp only [h0, h1, hle5, ↓reduceIte]
            rw [hprevE_eq]; omega
    have hbound := card_IdistFac_le_of_order hm_ge hr_ge hModd (graphKab 5 b) L1 hL1_nodup hL1_full bnd1 hstep1
    have hfold_val : (List.range L1.length).foldl (fun acc i => acc * bnd1 i) 1 ≤
        (15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * Nat.factorial b := by
      rw [hL1_len]
      have hsplit : List.range (5 + b) = List.range 6 ++ (List.range (b - 1)).map (· + 6) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.getElem_range]
          by_cases hi : i < 6
          · rw [List.getElem_append_left (by simp [hi]), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
      rw [hsplit, List.foldl_append, List.foldl_map]
      have hhead : (List.range 6).foldl (fun acc i => acc * bnd1 i) 1 ≤ (15 * b + 1) ^ 5 * (5 * (3 * b)) := by
        simp [List.range_succ, bnd1]; nlinarith
      have htail : ∀ (acc : ℕ),
          (List.range (b - 1)).foldl (fun a j => a * bnd1 (j + 6)) acc =
          acc * (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1 := by
        intro acc
        have hstep_eq : ∀ j, bnd1 (j + 6) = 5 * (3 * b - (j + 1)) := fun j => by
          have h0' : j + 6 ≠ 0 := by omega
          have h1' : j + 6 ≠ 1 := by omega
          have h5' : ¬ j + 6 ≤ 5 := by omega
          simp only [bnd1, h0', h1', h5', ↓reduceIte]
          congr 2
        rw [show (fun a j => a * bnd1 (j + 6)) = (fun a j => a * (5 * (3 * b - (j + 1)))) from by
          funext a j; rw [hstep_eq]]
        exact foldl_mul_pull (fun j => 5 * (3 * b - (j + 1))) (List.range (b - 1)) acc
      rw [htail]
      have hdesc : (5 * (3 * b)) * (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1 =
          5 ^ b * (3 * b).descFactorial b := by
        have hrev : (List.range b).foldl (fun a j => a * (5 * (3 * b - j))) 1 =
            (5 * (3 * b)) * (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1 := by
          have hb_eq : List.range b = 0 :: (List.range (b - 1)).map (· + 1) := by
            apply List.ext_getElem
            · simp; omega
            · intro i h1 h2
              cases i with
              | zero => simp
              | succ i => simp [List.getElem_cons_succ, List.getElem_map]
          rw [hb_eq, List.foldl_cons, List.foldl_map]
          simpa using foldl_mul_pull (fun j => 5 * (3 * b - (j + 1))) (List.range (b - 1)) (1 * (5 * (3 * b - 0)))
        rw [← hrev, foldl_5_desc b b le_rfl]
      calc (List.range 6).foldl (fun acc i => acc * bnd1 i) 1 *
            (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1
          ≤ ((15 * b + 1) ^ 5 * (5 * (3 * b))) *
              (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1 :=
            Nat.mul_le_mul_right _ hhead
        _ = (15 * b + 1) ^ 5 * ((5 * (3 * b)) *
              (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - (j + 1)))) 1) := by ring
        _ = (15 * b + 1) ^ 5 * (5 ^ b * (3 * b).descFactorial b) := by rw [hdesc]
        _ = (15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * Nat.factorial b := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    exact le_trans hbound hfold_val
  -- Vertex ordering for K_{5,b}/e: natural order [0, 1, ..., 5+b-2]
  let L2 : List (Fin (5 + b - 1)) := List.finRange (5 + b - 1)
  have hL2_len : L2.length = 5 + b - 1 := by simp [L2]
  have hL2_nodup : L2.Nodup := List.nodup_finRange (5 + b - 1)
  have hL2_full : ∀ x : Fin (5 + b - 1), x ∈ L2 := List.mem_finRange
  let bnd2 (i : ℕ) : ℕ :=
    if i ≤ 4 then 15 * b + 1 else 5 * (3 * b - (i - 5))
  have hId2 : (IdistFac hm_ge hr_ge (graphKabContract 5 b)).card * (2 * b + 1) ≤
      (15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b := by
    have hstep2 : ∀ i (hi : i < L2.length),
        let u := L2[i]
        let prev := (L2.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphKabContract 5 b).Adj p.1 p.2)).card / 2
        (∀ x ∈ prev, ¬ (graphKabContract 5 b).Adj u x) ∧ 3 * (5 * b) + 1 ≤ bnd2 i ∨
        (∃ x ∈ prev, (graphKabContract 5 b).Adj u x) ∧ 3 * (5 * b) ≤ bnd2 i + prevE := by
      intro i hi
      have hilen : i < 5 + b - 1 := by rwa [hL2_len] at hi
      have hLi : L2[i] = ⟨i, hilen⟩ := by simp [L2]
      by_cases h0 : i = 0
      · left; subst h0; refine ⟨fun x hx => ?_, by dsimp [bnd2]; omega⟩
        simp at hx
      · right
        have hmem0 : (⟨0, by omega⟩ : Fin (5 + b - 1)) ∈ (L2.take i).toFinset := by
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; omega, by simp [L2]⟩
        refine ⟨⟨⟨0, by omega⟩, hmem0, by rw [hLi]; exact ⟨by simp [Fin.ext_iff]; omega, Or.inr (Or.inl rfl)⟩⟩, ?_⟩
        by_cases hle4 : i ≤ 4
        · dsimp [bnd2]; simp only [hle4, ↓reduceIte]; omega
        · -- Count edges inside {0..i-1} for K_{5,b}/e: 4 + 5*(i-5)
          let prev := (L2.take i).toFinset
          let leftP : Finset (Fin (5 + b - 1)) := Finset.univ.filter (fun v => 1 ≤ v.val ∧ v.val < 5)
          let rightP : Finset (Fin (5 + b - 1)) := Finset.univ.filter (fun v => 5 ≤ v.val ∧ v.val < i)
          let e0 := Finset.univ.filter (fun p : Fin (5 + b - 1) × Fin (5 + b - 1) =>
            (p.1.val = 0 ∧ 1 ≤ p.2.val ∧ p.2.val < i) ∨ (p.2.val = 0 ∧ 1 ≤ p.1.val ∧ p.1.val < i))
          let lr := (leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP)
          have hprev_eq : ∀ v : Fin (5 + b - 1), v ∈ prev ↔ v.val < i := fun v => by
            simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
            constructor
            · rintro ⟨t, ht, rfl⟩; simp [L2]; omega
            · intro hlt; exact ⟨v.val, by omega, by apply Fin.ext; simp [L2]⟩
          have hsub_lr : (leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP) ⊆
              (prev ×ˢ prev).filter (fun p => (graphKabContract 5 b).Adj p.1 p.2) := by
            rintro ⟨x, y⟩ hxy
            simp only [mem_union, mem_product, leftP, rightP, mem_filter, mem_univ, true_and] at hxy
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hprev_eq x).mpr (by omega)
            · rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hprev_eq y).mpr (by omega)
            · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  Or.inr (Or.inr (fun hh => by dsimp only at hh; have : y.val < 5 := (iff_of_eq hh).mp (by omega); omega))⟩
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
                  Or.inr (Or.inr (fun hh => by dsimp only at hh; have : x.val < 5 := (iff_of_eq hh).mpr (by omega); omega))⟩
          have hsub_e0 : e0 ⊆ (prev ×ˢ prev).filter (fun p => (graphKabContract 5 b).Adj p.1 p.2) := by
            rintro ⟨x, y⟩ hxy
            simp only [e0, mem_filter, mem_univ, true_and] at hxy
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
            · rcases hxy with ⟨hx0, _, _⟩ | ⟨_, _, _⟩ <;> exact (hprev_eq x).mpr (by omega)
            · rcases hxy with ⟨_, _, _⟩ | ⟨hy0, _, _⟩ <;> exact (hprev_eq y).mpr (by omega)
            · rcases hxy with ⟨hx0, _, _⟩ | ⟨hy0, _, _⟩
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl hx0⟩
              · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl hy0)⟩
          have hdisj_el : Disjoint e0 ((leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP)) := by
            rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
            simp only [e0, mem_union, mem_product, leftP, rightP, mem_filter, mem_univ, true_and] at h1 h2
            omega
          have hdisj_lr : Disjoint (leftP ×ˢ rightP) (rightP ×ˢ leftP) := by
            rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
            simp only [mem_product, leftP, rightP, mem_filter, mem_univ, true_and] at h1 h2; omega
          have hlc : leftP.card = 4 := by
            have := Finset.card_bij (s := leftP) (t := (Finset.univ : Finset (Fin 4)))
              (fun v hv => ⟨v.val - 1, by have := (mem_filter.mp hv).2; omega⟩)
              (fun _ _ => mem_univ _)
              (fun x hx y hy h => by
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨1 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, by apply Fin.ext; dsimp; omega⟩)
            simpa using this
          have hrc : rightP.card = i - 5 := by
            have := Finset.card_bij (s := rightP) (t := (Finset.univ : Finset (Fin (i - 5))))
              (fun v hv => ⟨v.val - 5, by have := (mem_filter.mp hv).2; omega⟩)
              (fun _ _ => mem_univ _)
              (fun x hx y hy h => by
                have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2
                have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
              (fun j _ => ⟨⟨5 + j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega, by dsimp; omega⟩, by apply Fin.ext; dsimp; omega⟩)
            simpa using this
          have he0c : 2 * (i - 1) ≤ e0.card := by
            let A : Finset (Fin (5 + b - 1) × Fin (5 + b - 1)) :=
              (Finset.univ : Finset (Fin (i - 1))).image (fun j => (⟨0, by omega⟩, ⟨1 + j.val, by omega⟩))
            let B : Finset (Fin (5 + b - 1) × Fin (5 + b - 1)) :=
              (Finset.univ : Finset (Fin (i - 1))).image (fun j => (⟨1 + j.val, by omega⟩, ⟨0, by omega⟩))
            have hA : A.card = i - 1 := by
              rw [Finset.card_image_of_injOn (fun x _ y _ h => Fin.ext (by
                have := congrArg (fun p : Fin (5 + b - 1) × Fin (5 + b - 1) => p.2.val) h; dsimp at this; omega))]
              simp
            have hB : B.card = i - 1 := by
              rw [Finset.card_image_of_injOn (fun x _ y _ h => Fin.ext (by
                have := congrArg (fun p : Fin (5 + b - 1) × Fin (5 + b - 1) => p.1.val) h; dsimp at this; omega))]
              simp
            have hAB : Disjoint A B := by
              rw [Finset.disjoint_left]; rintro ⟨x, y⟩ ha hb'
              rcases mem_image.mp ha with ⟨j1, _, h1⟩; rcases mem_image.mp hb' with ⟨j2, _, h2⟩
              have := congrArg (fun p : Fin (5 + b - 1) × Fin (5 + b - 1) => p.1.val) (h1.trans h2.symm)
              dsimp at this; omega
            have hsubAB : A ∪ B ⊆ e0 := by
              rintro ⟨x, y⟩ hz
              simp only [e0, mem_filter, mem_univ, true_and]
              rcases mem_union.mp hz with ha | hb'
              · rcases mem_image.mp ha with ⟨j, _, hj⟩
                rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
                have hjlt := j.isLt
                left; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
              · rcases mem_image.mp hb' with ⟨j, _, hj⟩
                rcases Prod.mk.inj hj with ⟨rfl, rfl⟩
                have hjlt := j.isLt
                right; exact ⟨rfl, by dsimp; omega, by dsimp; omega⟩
            have hc := Finset.card_le_card hsubAB
            rw [Finset.card_union_of_disjoint hAB, hA, hB] at hc; omega
          have htot_ge : 2 * (4 + 5 * (i - 5)) ≤
              ((prev ×ˢ prev).filter (fun p => (graphKabContract 5 b).Adj p.1 p.2)).card := by
            have hc := Finset.card_le_card (Finset.union_subset hsub_e0 hsub_lr)
            rw [Finset.card_union_of_disjoint hdisj_el, Finset.card_union_of_disjoint hdisj_lr,
                Finset.card_product, Finset.card_product, hlc, hrc] at hc
            omega
          dsimp [bnd2]; simp only [hle4, ↓reduceIte]
          change 3 * (5 * b) ≤ 5 * (3 * b - (i - 5)) + ((prev ×ˢ prev).filter _).card / 2
          omega
    have hbound := card_IdistFac_le_of_order hm_ge hr_ge hModd (graphKabContract 5 b) L2 hL2_nodup hL2_full bnd2 hstep2
    have hfold_val : (List.range L2.length).foldl (fun acc i => acc * bnd2 i) 1 ≤
        (15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).descFactorial (b - 1) := by
      rw [hL2_len]
      have hsplit : List.range (5 + b - 1) = List.range 5 ++ (List.range (b - 1)).map (· + 5) := by
        apply List.ext_getElem
        · simp; omega
        · intro i h1 h2
          simp only [List.getElem_range]
          by_cases hi : i < 5
          · rw [List.getElem_append_left (by simp [hi]), List.getElem_range]
          · rw [List.getElem_append_right (by simp; omega)]
            simp only [List.length_range, List.getElem_map, List.getElem_range]; omega
      rw [hsplit, List.foldl_append, List.foldl_map]
      have hhead : (List.range 5).foldl (fun acc i => acc * bnd2 i) 1 = (15 * b + 1) ^ 5 := by
        simp [List.range_succ, bnd2]; ring
      have htail : ∀ (acc : ℕ),
          (List.range (b - 1)).foldl (fun a j => a * bnd2 (j + 5)) acc =
          acc * (List.range (b - 1)).foldl (fun a j => a * (5 * (3 * b - j))) 1 := by
        intro acc
        have hstep_eq : ∀ j, bnd2 (j + 5) = 5 * (3 * b - j) := fun j => by
          have h4' : ¬ j + 5 ≤ 4 := by omega
          simp only [bnd2, h4', ↓reduceIte]
          congr 2
        rw [show (fun a j => a * bnd2 (j + 5)) = (fun a j => a * (5 * (3 * b - j))) from by
          funext a j; rw [hstep_eq]]
        exact foldl_mul_pull (fun j => 5 * (3 * b - j)) (List.range (b - 1)) acc
      exact le_of_eq (by rw [htail, hhead, foldl_5_desc b (b - 1) (by omega)]; ring)
    have hdesc_eq : (3 * b).descFactorial (b - 1) * (2 * b + 1) =
        (3 * b).choose b * Nat.factorial b := by
      have h1 : (3 * b).descFactorial b = (3 * b).descFactorial (b - 1) * (3 * b - (b - 1)) := by
        have := Nat.descFactorial_succ (3 * b) (b - 1)
        rw [show b - 1 + 1 = b by omega] at this
        simpa [Nat.mul_comm] using this
      rw [show 3 * b - (b - 1) = 2 * b + 1 by omega] at h1
      rw [← h1, Nat.descFactorial_eq_factorial_mul_choose, Nat.mul_comm]
    calc (IdistFac hm_ge hr_ge (graphKabContract 5 b)).card * (2 * b + 1)
        ≤ ((15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).descFactorial (b - 1)) * (2 * b + 1) :=
          Nat.mul_le_mul_right _ (le_trans hbound hfold_val)
      _ = (15 * b + 1) ^ 5 * 5 ^ (b - 1) * ((3 * b).descFactorial (b - 1) * (2 * b + 1)) := by ring
      _ = (15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b := by rw [hdesc_eq]; ring
  -- Main zero-choose inequality for all b ≥ 67:
  -- (15*b + 1)^5 * (2*b) * 5^b * C(3b, b) * 3^(5b) < 120 * C(15b, 5b)
  have hF_lt := K5b_main_ineq
  -- Apply exists_rainbow_free_oneFac_two_of_bound!
  rcases exists_aut_K5b b with ⟨Aut1, hAut1_card, hAut1⟩
  rcases exists_aut_K5bContract b (by omega) with ⟨Aut2, hAut2_card, hAut2⟩
  have hbound :
      ((IdistFac hm_ge hr_ge (graphKab 5 b)).card * (5 * b).choose (5 * b) * 3 ^ (5 * b)) *
        (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) +
      ((IdistFac hm_ge hr_ge (graphKabContract 5 b)).card * (5 * b).choose (5 * b - 1) * 3 ^ (5 * b - 1)) *
        (Aut1.card * (3 * (5 * b)).choose (5 * b)) <
      (Aut1.card * (3 * (5 * b)).choose (5 * b)) * (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) := by
    rw [hAut1_card, hAut2_card, Nat.choose_self,
        show (5 * b).choose (5 * b - 1) = 5 * b by rw [Nat.choose_symm (by omega), Nat.choose_one_right]]
    set m := 5 * b
    set C1 := (3 * m).choose m
    set C2 := (3 * m).choose (m - 1)
    set N1 := (IdistFac hm_ge hr_ge (graphKab 5 b)).card
    set N2 := (IdistFac hm_ge hr_ge (graphKabContract 5 b)).card
    have hC2_rel : C2 * (2 * m + 1) = C1 * m := choose_3m_prev_eq hm_ge
    have hfac_b : Nat.factorial b = b * Nat.factorial (b - 1) := by
      cases b with | zero => omega | succ b' => simp [Nat.factorial_succ]
    have hpos_m : 0 < 2 * m + 1 := by omega
    have hpos_b : 0 < 2 * b + 1 := by omega
    have hpos_f : 0 < Nat.factorial (b - 1) := Nat.factorial_pos _
    have hpos_fb : 0 < Nat.factorial b := Nat.factorial_pos _
    have hF : (15 * b + 1) ^ 5 * (2 * b) * 5 ^ b * (3 * b).choose b * 3 ^ (5 * b) < 120 * C1 := by
      have h := hF_lt b hb
      conv at h => rhs; rw [show (15 * b : ℕ) = 3 * m by dsimp [m]; ring]
      exact h
    -- Multiply target by (2 * m + 1) * (2 * b + 1) to eliminate ALL division!
    have hpoly : 3 * (2 * b + 1) + b * (2 * m + 1) ≤ 6 * b * (2 * b + 1) := by
      have : m = 5 * b := rfl; rw [this]; nlinarith
    have h3m : 3 * 3 ^ (m - 1) = 3 ^ m := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have h5b : 5 * 5 ^ (b - 1) = 5 ^ b := by
      rw [← pow_succ', show b - 1 + 1 = b by omega]
    have hterm1 :
        N1 * 3 ^ m * (24 * Nat.factorial (b - 1) * C2) * (2 * m + 1) * (2 * b + 1) ≤
        ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (3 * (2 * b + 1)) *
          (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by
      calc N1 * 3 ^ m * (24 * Nat.factorial (b - 1) * C2) * (2 * m + 1) * (2 * b + 1)
          = (N1 * 3 ^ m) * (24 * Nat.factorial (b - 1)) * (C2 * (2 * m + 1)) * (2 * b + 1) := by ring
        _ = N1 * (3 ^ m * 24 * Nat.factorial (b - 1) * C1 * m * (2 * b + 1)) := by rw [hC2_rel]; ring
        _ ≤ ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * Nat.factorial b) *
              (3 ^ m * 24 * Nat.factorial (b - 1) * C1 * m * (2 * b + 1)) :=
            Nat.mul_le_mul_right _ hId1
        _ = ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (3 * (2 * b + 1)) *
              (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by rw [← h3m]; ring
    have hterm2 :
        N2 * m * 3 ^ (m - 1) * (120 * Nat.factorial b * C1) * (2 * m + 1) * (2 * b + 1) ≤
        ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (b * (2 * m + 1)) *
          (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by
      calc N2 * m * 3 ^ (m - 1) * (120 * Nat.factorial b * C1) * (2 * m + 1) * (2 * b + 1)
          = (N2 * (2 * b + 1)) * (120 * m * 3 ^ (m - 1) * Nat.factorial b * C1 * (2 * m + 1)) := by ring
        _ ≤ ((15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b) *
              (120 * m * 3 ^ (m - 1) * Nat.factorial b * C1 * (2 * m + 1)) :=
            Nat.mul_le_mul_right _ hId2
        _ = ((15 * b + 1) ^ 5 * (5 * 5 ^ (b - 1)) * (3 * b).choose b * 3 ^ (m - 1)) *
              (b * (2 * m + 1)) * (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by
            have h120 : 120 * Nat.factorial b = 24 * (5 * (b * Nat.factorial (b - 1))) := by
              rw [← hfac_b]; ring
            calc ((15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b) *
                  (120 * m * 3 ^ (m - 1) * Nat.factorial b * C1 * (2 * m + 1))
                = ((15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b) *
                  ((120 * Nat.factorial b) * m * 3 ^ (m - 1) * C1 * (2 * m + 1)) := by ring
              _ = ((15 * b + 1) ^ 5 * 5 ^ (b - 1) * (3 * b).choose b * Nat.factorial b) *
                  ((24 * (5 * (b * Nat.factorial (b - 1)))) * m * 3 ^ (m - 1) * C1 * (2 * m + 1)) := by rw [h120]
              _ = _ := by ring
        _ = ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (b * (2 * m + 1)) *
              (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by rw [h5b]
    have hRHS_eq :
        (120 * Nat.factorial b * C1) * (24 * Nat.factorial (b - 1) * C2) * ((2 * m + 1) * (2 * b + 1)) =
        (120 * C1) * ((2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m)) := by
      calc _ = (120 * C1) * (2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * (C2 * (2 * m + 1))) := by ring
        _ = (120 * C1) * (2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * (C1 * m)) := by rw [hC2_rel]
        _ = _ := by ring
    have hsum_le :
        (N1 * 1 * 3 ^ m * (24 * Nat.factorial (b - 1) * C2) +
         N2 * m * 3 ^ (m - 1) * (120 * Nat.factorial b * C1)) * ((2 * m + 1) * (2 * b + 1)) <
        (120 * Nat.factorial b * C1) * (24 * Nat.factorial (b - 1) * C2) * ((2 * m + 1) * (2 * b + 1)) := by
      have hfactor_pos : 0 < 24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hpos_f) hpos_fb) (Nat.choose_pos (by omega))) (by omega)
      calc _ = N1 * 3 ^ m * (24 * Nat.factorial (b - 1) * C2) * (2 * m + 1) * (2 * b + 1) +
               N2 * m * 3 ^ (m - 1) * (120 * Nat.factorial b * C1) * (2 * m + 1) * (2 * b + 1) := by ring
        _ ≤ ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (3 * (2 * b + 1) + b * (2 * m + 1)) *
              (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) := by
            linarith [hterm1, hterm2]
        _ ≤ ((15 * b + 1) ^ 5 * 5 ^ b * (3 * b).choose b * 3 ^ (m - 1)) * (6 * b * (2 * b + 1)) *
              (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
        _ = ((15 * b + 1) ^ 5 * (2 * b) * 5 ^ b * (3 * b).choose b * (3 * 3 ^ (m - 1))) *
              ((2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m)) := by ring
        _ = ((15 * b + 1) ^ 5 * (2 * b) * 5 ^ b * (3 * b).choose b * 3 ^ (5 * b)) *
              ((2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m)) := by rw [h3m]
        _ < (120 * C1) *
              ((2 * b + 1) * (24 * Nat.factorial (b - 1) * Nat.factorial b * C1 * m)) :=
            Nat.mul_lt_mul_of_pos_right hF (Nat.mul_pos hpos_b hfactor_pos)
        _ = (120 * Nat.factorial b * C1) * (24 * Nat.factorial (b - 1) * C2) * ((2 * m + 1) * (2 * b + 1)) :=
            hRHS_eq.symm
    exact Nat.lt_of_mul_lt_mul_right hsum_le
  rcases exists_rainbow_free_oneFac_two_of_bound hm_ge hr_ge hModd le_rfl (by omega)
    (graphKab 5 b) (graphKabContract 5 b) hE1 hE2 Aut1 hAut1 Aut2 hAut2 hbound with ⟨c₀, hno1, hno2⟩
  let eV : Fin (5 * b * 3 + 1) ≃ Fin (3 * (5 * b) + 1) := finCongr (by ring)
  let c₀' : BalancedColoring (5 * b * 3 + 1) (5 * b) 3 :=
    transportColoring eV (Equiv.refl (Fin (5 * b))) c₀.color c₀.symm c₀.deg_eq
  have hno1' : ¬ HasRainbow c₀' (graphKab 5 b) := fun hr =>
    hno1 ((hasRainbow_transport_iff eV (Equiv.refl _) c₀.color c₀.symm c₀.deg_eq _).mp hr)
  have hno2' : ¬ HasRainbow c₀' (graphKabContract 5 b) := fun hr =>
    hno2 ((hasRainbow_transport_iff eV (Equiv.refl _) c₀.color c₀.symm c₀.deg_eq _).mp hr)
  exact not_hasBalancedRainbowProperty_of_Kab_base (t := 3) (by decide) (by omega) (by decide) c₀' hno1' hno2'

/-- Alternating 1-neighbor bound product for `K_{11, 11}` (`N = 364, M = 363`). -/
private def bndK11H (i : ℕ) : ℕ :=
  if i = 0 then 364
  else if i % 2 = 1 then 363 - (i / 2) * (i / 2 + 1)
  else 363 - (i / 2) * (i / 2)

/-- Alternating 1-neighbor bound product for `K_{11, 11} / e` (`N = 364, M = 363`). -/
private def bndK11C (i : ℕ) : ℕ :=
  if i = 0 then 364
  else if i % 2 = 1 then 363 - (((i + 1) / 2) * ((i + 1) / 2) - 1)
  else 363 - ((i / 2) * (i / 2 + 1) - 1)

private lemma choose_3m_block_lb (a b q e : ℕ) (hab : a ≤ b)
    (h : q * 10 ^ e * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) ≤
         1000 * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1)))) :
    q * 10 ^ e * (3 * a).choose a ≤ 1000 * (3 * b).choose b := by
  have htel := choose_3m_telescope a b hab
  set D := ∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))
  set N := ∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1))
  have hpos : 0 < D := Finset.prod_pos fun m _ => by positivity
  have hmul : (q * 10 ^ e * (3 * a).choose a) * D ≤ (1000 * (3 * b).choose b) * D :=
    calc (q * 10 ^ e * (3 * a).choose a) * D
        = (3 * a).choose a * (q * 10 ^ e * D) := by ring
      _ ≤ (3 * a).choose a * (1000 * N) := Nat.mul_le_mul_left _ h
      _ = 1000 * ((3 * a).choose a * N) := by ring
      _ = 1000 * ((3 * b).choose b * D) := by rw [← htel]
      _ = (1000 * (3 * b).choose b) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma K11_b1_b3 :
    (1395 * 10 ^ 8 * (1605 * 10 ^ 8) * (1701 * 10 ^ 8)) * (3 * 10).choose 10 ≤
    (1000 * 1000 * 1000) * (3 * 40).choose 40 := by
  have b1 : 1395 * 10 ^ 8 * (3 * 10).choose 10 ≤ 1000 * (3 * 20).choose 20 :=
    choose_3m_block_lb 10 20 1395 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b2 : 1605 * 10 ^ 8 * (3 * 20).choose 20 ≤ 1000 * (3 * 30).choose 30 :=
    choose_3m_block_lb 20 30 1605 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b3 : 1701 * 10 ^ 8 * (3 * 30).choose 30 ≤ 1000 * (3 * 40).choose 40 :=
    choose_3m_block_lb 30 40 1701 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  exact chain3_mul_le b1 b2 b3

private lemma K11_b4_b6 :
    (1757 * 10 ^ 8 * (1793 * 10 ^ 8) * (1818 * 10 ^ 8)) * (3 * 40).choose 40 ≤
    (1000 * 1000 * 1000) * (3 * 70).choose 70 := by
  have b4 : 1757 * 10 ^ 8 * (3 * 40).choose 40 ≤ 1000 * (3 * 50).choose 50 :=
    choose_3m_block_lb 40 50 1757 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b5 : 1793 * 10 ^ 8 * (3 * 50).choose 50 ≤ 1000 * (3 * 60).choose 60 :=
    choose_3m_block_lb 50 60 1793 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b6 : 1818 * 10 ^ 8 * (3 * 60).choose 60 ≤ 1000 * (3 * 70).choose 70 :=
    choose_3m_block_lb 60 70 1818 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  exact chain3_mul_le b4 b5 b6

private lemma K11_b7_b9 :
    (1837 * 10 ^ 8 * (1851 * 10 ^ 8) * (1862 * 10 ^ 8)) * (3 * 70).choose 70 ≤
    (1000 * 1000 * 1000) * (3 * 100).choose 100 := by
  have b7 : 1837 * 10 ^ 8 * (3 * 70).choose 70 ≤ 1000 * (3 * 80).choose 80 :=
    choose_3m_block_lb 70 80 1837 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b8 : 1851 * 10 ^ 8 * (3 * 80).choose 80 ≤ 1000 * (3 * 90).choose 90 :=
    choose_3m_block_lb 80 90 1851 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b9 : 1862 * 10 ^ 8 * (3 * 90).choose 90 ≤ 1000 * (3 * 100).choose 100 :=
    choose_3m_block_lb 90 100 1862 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  exact chain3_mul_le b7 b8 b9

private lemma K11_b10_b11 :
    (1872 * 10 ^ 8 * (1263 * 10 ^ 9)) * (3 * 100).choose 100 ≤
    (1000 * 1000) * (3 * 121).choose 121 := by
  have b10 : 1872 * 10 ^ 8 * (3 * 100).choose 100 ≤ 1000 * (3 * 110).choose 110 :=
    choose_3m_block_lb 100 110 1872 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b11 : 1263 * 10 ^ 9 * (3 * 110).choose 110 ≤ 1000 * (3 * 121).choose 121 :=
    choose_3m_block_lb 110 121 1263 9 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  exact chain2_mul_le b10 b11

private lemma K11_C30 : (3 * 10).choose 10 = 30045015 := by
  have h := choose_3m_telescope 0 10 (by decide)
  have h0 : (3 * 0).choose 0 = 1 := rfl
  rw [h0, one_mul] at h
  have hpos : 0 < ∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1)) :=
    Finset.prod_pos fun m _ => Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos m)) (Nat.succ_pos _)
  have heq : (3 * 10).choose 10 * (∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1))) =
      30045015 * (∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1))) := by
    rw [h]; norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma K11_C363_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1263) * 10 ^ 56 * 30045015 ≤
    (3 * 121).choose 121 := by
  have h16 := chain2_mul_le K11_b1_b3 K11_b4_b6
  have h711 := chain2_mul_le K11_b7_b9 K11_b10_b11
  have hall := chain2_mul_le h16 h711
  rw [K11_C30] at hall
  have hL : (1395 * 10 ^ 8 * (1605 * 10 ^ 8) * (1701 * 10 ^ 8) *
      (1757 * 10 ^ 8 * (1793 * 10 ^ 8) * (1818 * 10 ^ 8)) *
      (1837 * 10 ^ 8 * (1851 * 10 ^ 8) * (1862 * 10 ^ 8) * (1872 * 10 ^ 8 * (1263 * 10 ^ 9)))) =
      ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1263) * 10 ^ 56) * 10 ^ 33 := by
    have hpoly : ∀ t : ℕ,
        (1395 * t ^ 8 * (1605 * t ^ 8) * (1701 * t ^ 8) *
        (1757 * t ^ 8 * (1793 * t ^ 8) * (1818 * t ^ 8)) *
        (1837 * t ^ 8 * (1851 * t ^ 8) * (1862 * t ^ 8) * (1872 * t ^ 8 * (1263 * t ^ 9)))) =
        ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1263) * t ^ 56) * t ^ 33 :=
      fun t => by ring
    exact hpoly 10
  have hR : (1000 * 1000 * 1000 * (1000 * 1000 * 1000) *
      (1000 * 1000 * 1000 * (1000 * 1000)) : ℕ) = 10 ^ 33 := by norm_num
  rw [hL, hR] at hall
  set Q := 1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1263
  have hcancel : (Q * 10 ^ 56 * 30045015) * 10 ^ 33 ≤ (3 * 121).choose 121 * 10 ^ 33 :=
    le_trans (le_of_eq (mul_right_comm (Q * 10 ^ 56) 30045015 (10 ^ 33)))
      (le_trans hall (le_of_eq (mul_comm _ _)))
  exact Nat.le_of_mul_le_mul_right hcancel (pow_pos (by decide : 0 < 10) 33)

private lemma K11_num_lt :
    (List.range 22).foldl (fun acc i => acc * bndK11H i) 1 * 3 ^ 121 +
    (List.range 21).foldl (fun acc i => acc * bndK11C i) 1 * 243 * 3 ^ 120 * 121 <
    (2 * (Nat.factorial 11) ^ 2) *
      ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1263) * 10 ^ 56 * 30045015) := by
  norm_num [bndK11H, bndK11C, List.range_succ, Nat.factorial]

private lemma K11_base_lt :
    (List.range 22).foldl (fun acc i => acc * bndK11H i) 1 * 3 ^ 121 +
    (List.range 21).foldl (fun acc i => acc * bndK11C i) 1 * 243 * 3 ^ 120 * 121 <
    (2 * (Nat.factorial 11) ^ 2) * (3 * 121).choose 121 :=
  lt_of_lt_of_le K11_num_lt (Nat.mul_le_mul_left _ K11_C363_lb)

/-- **Balanced Biclique `K_{11, 11}` Disproof** (`r = 3, m = 121, M = 363, N = 364`),
verified via polygon 1-factorization random 3-partition + exact 11-block telescoping from `C(30, 10)`! -/
theorem not_hasBalancedRainbowProperty_K11_11 :
    ¬ HasBalancedRainbowProperty (graphKab 11 11) := by
  have hm_ge : 1 ≤ 121 := by decide
  have hr_ge : 1 ≤ 3 := by decide
  have hModd : (3 * 121) % 2 = 1 := by decide
  have hE1 : (graphKab 11 11).edgeFinset.card = 121 := by
    have := card_edges_graphKab 11 11; norm_num at this; exact this
  have hE2 : (graphKabContract 11 11).edgeFinset.card = 120 := by
    have := card_edges_graphKabContract (by decide : 1 ≤ 11) (by decide : 1 ≤ 11); norm_num at this; exact this
  -- Alternating ordering for K_{11, 11}: [0, 11, 1, 12, ..., 10, 21]
  let f1 (i : Fin 22) : Fin 22 :=
    if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩ else ⟨11 + i.val / 2, by omega⟩
  have hf1_inj : Function.Injective f1 := by
    intro a c hac; have h := congrArg Fin.val hac
    dsimp [f1] at h
    by_cases ha : a.val % 2 = 0 <;> by_cases hc : c.val % 2 = 0 <;>
    simp only [ha, hc, ↓reduceIte] at h <;> exact Fin.ext (by omega)
  let L1 : List (Fin 22) := (List.finRange 22).map f1
  have hL1_len : L1.length = 22 := by simp [L1]
  have hL1_nodup : L1.Nodup := (List.nodup_finRange 22).map hf1_inj
  have hL1_full : ∀ x : Fin 22, x ∈ L1 := fun x => by
    rcases Finite.surjective_of_injective hf1_inj x with ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hId1 : (IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKab 11 11)).card ≤
      (List.range 22).foldl (fun acc i => acc * bndK11H i) 1 := by
    have hstep1 : ∀ i (hi : i < L1.length),
        let u := L1[i]
        let prev := (L1.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphKab 11 11).Adj p.1 p.2)).card / 2
        (∀ x ∈ prev, ¬ (graphKab 11 11).Adj u x) ∧ 3 * 121 + 1 ≤ bndK11H i ∨
        (∃ x ∈ prev, (graphKab 11 11).Adj u x) ∧ 3 * 121 ≤ bndK11H i + prevE := by
      intro i hi
      have hilen : i < 22 := by rwa [hL1_len] at hi
      have hLi : L1[i]'hi = f1 ⟨i, hilen⟩ := by
        dsimp [L1]; rw [List.getElem_map, List.getElem_finRange]; rfl
      by_cases h0 : i = 0
      · left; subst h0; exact ⟨fun x hx => by simp at hx, by dsimp [bndK11H]; omega⟩
      · right
        let prev := (L1.take i).toFinset
        have hprev_iff : ∀ v : Fin 22, v ∈ prev ↔
            (v.val < 11 ∧ 2 * v.val < i) ∨ (11 ≤ v.val ∧ 2 * (v.val - 11) + 1 < i) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have htv : (L1[t]'(by omega)).val = (f1 ⟨t, by omega⟩).val := by simp [L1]
            rw [htv]; dsimp [f1]
            by_cases hte : t % 2 = 0 <;> simp only [hte, ↓reduceIte] <;> omega
          · rintro (⟨hlt, h2⟩ | ⟨hge, h2⟩)
            · exact ⟨2 * v.val, by omega, Fin.ext (by simp [L1, f1])⟩
            · exact ⟨2 * (v.val - 11) + 1, by omega, Fin.ext (by simp [L1, f1]; omega)⟩
        let leftP : Finset (Fin 22) := prev.filter (fun v => v.val < 11)
        let rightP : Finset (Fin 22) := prev.filter (fun v => 11 ≤ v.val)
        have hlc : leftP.card = (i + 1) / 2 := by
          have := Finset.card_bij (s := leftP) (t := (Finset.univ : Finset (Fin ((i + 1) / 2))))
            (fun v hv => ⟨v.val, by have := (hprev_iff v).mp (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega⟩)
            (fun _ _ => mem_univ _)
            (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨(hprev_iff _).mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩), by dsimp; omega⟩, rfl⟩)
          simpa using this
        have hrc : rightP.card = i / 2 := by
          have := Finset.card_bij (s := rightP) (t := (Finset.univ : Finset (Fin (i / 2))))
            (fun v hv => ⟨v.val - 11, by have := (hprev_iff v).mp (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega⟩)
            (fun _ _ => mem_univ _)
            (fun x hx y hy h => by
              have := congrArg Fin.val h; dsimp at this
              have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨11 + j.val, by omega⟩, mem_filter.mpr ⟨(hprev_iff _).mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩), by dsimp; omega⟩,
              by apply Fin.ext; dsimp; omega⟩)
          simpa using this
        have hprevE : ((prev ×ˢ prev).filter (fun p => (graphKab 11 11).Adj p.1 p.2)).card =
            2 * (((i + 1) / 2) * (i / 2)) := by
          have hsplit : (prev ×ˢ prev).filter (fun p => (graphKab 11 11).Adj p.1 p.2) =
              (leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP) := by
            ext ⟨x, y⟩
            simp only [mem_filter, mem_product, mem_union, leftP, rightP, graphKab]
            by_cases hx : x.val < 11 <;> by_cases hy : y.val < 11 <;> simp [hx, hy] <;> omega
          rw [hsplit, Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1' h2'
            simp only [mem_product, leftP, rightP, mem_filter] at h1' h2'; omega),
            Finset.card_product, Finset.card_product, hlc, hrc]; ring
        have hmem0 : (⟨0, by omega⟩ : Fin 22) ∈ prev := (hprev_iff _).mpr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩)
        have hodd_or : i % 2 = 1 ∨ i % 2 = 0 := by omega
        rcases hodd_or with hodd_i | hev_i
        · refine ⟨⟨⟨0, by omega⟩, hmem0, by
            change (graphKab 11 11).Adj (L1[i]'hi) ⟨0, by omega⟩
            rw [hLi]; simp [f1, hodd_i, graphKab]⟩, ?_⟩
          rw [hprevE]; dsimp [bndK11H]; simp only [h0, hodd_i, ↓reduceIte]
          have hsq : (i + 1) / 2 = i / 2 + 1 := by omega
          rw [hsq]
          have hle_m : (i / 2 + 1) * (i / 2) ≤ 363 := by
            have : i / 2 ≤ 10 := by omega
            nlinarith
          rw [Nat.mul_comm (i / 2 + 1) (i / 2)]
          omega
        · have hge2 : 2 ≤ i := by omega
          refine ⟨⟨⟨11, by omega⟩, (hprev_iff _).mpr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩),
            by change (graphKab 11 11).Adj (L1[i]'hi) ⟨11, by omega⟩; rw [hLi]; simp [f1, hev_i, graphKab]; omega⟩, ?_⟩
          rw [hprevE]; dsimp [bndK11H]; simp only [h0, hev_i, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have hsq : (i + 1) / 2 = i / 2 := by omega
          rw [hsq]
          have hle_m : (i / 2) * (i / 2) ≤ 363 := by
            have : i / 2 ≤ 10 := by omega
            nlinarith
          omega
    simpa [hL1_len] using card_IdistFac_le_of_order hm_ge hr_ge hModd (graphKab 11 11) L1 hL1_nodup hL1_full bndK11H hstep1
  -- Alternating ordering for K_{11, 11}/e: [0, 1, 11, 2, 12, ..., 10, 20]
  let f2 (i : Fin 21) : Fin 21 :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val % 2 = 1 then ⟨(i.val + 1) / 2, by omega⟩
    else ⟨10 + i.val / 2, by omega⟩
  have hf2_inj : Function.Injective f2 := by
    intro a c hac; have h := congrArg Fin.val hac
    dsimp [f2] at h
    by_cases ha0 : a.val = 0 <;> by_cases hc0 : c.val = 0 <;>
    by_cases ha1 : a.val % 2 = 1 <;> by_cases hc1 : c.val % 2 = 1 <;>
    simp only [ha0, hc0, ha1, hc1, ↓reduceIte] at h <;> exact Fin.ext (by omega)
  let L2 : List (Fin 21) := (List.finRange 21).map f2
  have hL2_len : L2.length = 21 := by simp [L2]
  have hL2_nodup : L2.Nodup := (List.nodup_finRange 21).map hf2_inj
  have hL2_full : ∀ x : Fin 21, x ∈ L2 := fun x => by
    rcases Finite.surjective_of_injective hf2_inj x with ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hId2 : (IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKabContract 11 11)).card ≤
      (List.range 21).foldl (fun acc i => acc * bndK11C i) 1 := by
    have hstep2 : ∀ i (hi : i < L2.length),
        let u := L2[i]
        let prev := (L2.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphKabContract 11 11).Adj p.1 p.2)).card / 2
        (∀ x ∈ prev, ¬ (graphKabContract 11 11).Adj u x) ∧ 3 * 121 + 1 ≤ bndK11C i ∨
        (∃ x ∈ prev, (graphKabContract 11 11).Adj u x) ∧ 3 * 121 ≤ bndK11C i + prevE := by
      intro i hi
      have hilen : i < 21 := by rwa [hL2_len] at hi
      have hLi : L2[i]'hi = f2 ⟨i, hilen⟩ := by
        dsimp [L2]; rw [List.getElem_map, List.getElem_finRange]; rfl
      by_cases h0 : i = 0
      · left; subst h0; exact ⟨fun x hx => by simp at hx, by dsimp [bndK11C]; omega⟩
      · right
        let prev := (L2.take i).toFinset
        have hprev_iff : ∀ v : Fin 21, v ∈ prev ↔
            v.val = 0 ∨ (1 ≤ v.val ∧ v.val < 11 ∧ 2 * v.val - 1 < i) ∨
            (11 ≤ v.val ∧ 2 * (v.val - 10) < i) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have htv : (L2[t]'(by omega)).val = (f2 ⟨t, by omega⟩).val := by simp [L2]
            rw [htv]; dsimp [f2]
            by_cases ht0 : t = 0 <;> by_cases ht1 : t % 2 = 1 <;>
            simp only [ht0, ht1, ↓reduceIte] <;> omega
          · rintro (hv0 | ⟨_, _, _⟩ | ⟨_, _⟩)
            · exact ⟨0, by omega, Fin.ext (by simp [L2, f2, hv0])⟩
            · exact ⟨2 * v.val - 1, by omega, Fin.ext (by
                have hne : 2 * v.val - 1 ≠ 0 := by omega
                have hod : (2 * v.val - 1) % 2 = 1 := by omega
                simp [L2, f2, hne, hod]; omega)⟩
            · exact ⟨2 * (v.val - 10), by omega, Fin.ext (by
                have hne : 2 * (v.val - 10) ≠ 0 := by omega
                have hev : ¬ (2 * (v.val - 10)) % 2 = 1 := by omega
                simp [L2, f2, hne]; omega)⟩
        have hmem0 : (⟨0, by omega⟩ : Fin 21) ∈ prev := (hprev_iff _).mpr (Or.inl rfl)
        refine ⟨⟨⟨0, by omega⟩, hmem0, by
          change (graphKabContract 11 11).Adj (L2[i]'hi) ⟨0, by omega⟩
          rw [hLi]; refine ⟨fun h => ?_, Or.inr (Or.inl rfl)⟩
          have := congrArg Fin.val h; dsimp [f2] at this
          by_cases h1' : i % 2 = 1 <;> simp only [h0, h1', ↓reduceIte] at this <;> omega⟩, ?_⟩
        -- Count edges inside prev: A = {0..l-1} (size l = (i+2)/2), B = {11..11+r-1} (size r = (i-1)/2)
        -- Inside K_{11,11}/e, prev is complete bipartite A × B plus star from 0 to A\{0}!
        -- Exact edge count: l*r + (l - 1) = l*(r + 1) - 1!
        let leftP : Finset (Fin 21) := prev.filter (fun v => 1 ≤ v.val ∧ v.val < 11)
        let rightP : Finset (Fin 21) := prev.filter (fun v => 11 ≤ v.val)
        let l := (i + 2) / 2
        let r := (i - 1) / 2
        have hlc : leftP.card = l - 1 := by
          have := Finset.card_bij (s := leftP) (t := (Finset.univ : Finset (Fin (l - 1))))
            (fun v hv => ⟨v.val - 1, by have := (hprev_iff v).mp (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega⟩)
            (fun _ _ => mem_univ _)
            (fun x hx y hy h => by
              have := congrArg Fin.val h; dsimp at this
              have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨1 + j.val, by omega⟩, mem_filter.mpr ⟨(hprev_iff _).mpr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩)), by dsimp; omega, by dsimp; omega⟩,
              by apply Fin.ext; dsimp; omega⟩)
          simpa using this
        have hrc : rightP.card = r := by
          have := Finset.card_bij (s := rightP) (t := (Finset.univ : Finset (Fin r)))
            (fun v hv => ⟨v.val - 11, by have := (hprev_iff v).mp (mem_filter.mp hv).1; have := (mem_filter.mp hv).2; omega⟩)
            (fun _ _ => mem_univ _)
            (fun x hx y hy h => by
              have := congrArg Fin.val h; dsimp at this
              have hx' := (mem_filter.mp hx).2; have hy' := (mem_filter.mp hy).2; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨11 + j.val, by omega⟩, mem_filter.mpr ⟨(hprev_iff _).mpr (Or.inr (Or.inr ⟨by dsimp; omega, by dsimp; omega⟩)), by dsimp; omega⟩,
              by apply Fin.ext; dsimp; omega⟩)
          simpa using this
        let S0 := leftP ∪ rightP
        have hS0c : S0.card = (l - 1) + r := by
          rw [Finset.card_union_of_disjoint (by
            rw [Finset.disjoint_left]; intro v h1' h2'
            simp only [leftP, rightP, mem_filter] at h1' h2'; omega), hlc, hrc]
        let E0 := (({⟨0, by omega⟩} : Finset (Fin 21)) ×ˢ S0) ∪ (S0 ×ˢ {⟨0, by omega⟩})
        let ELR := (leftP ×ˢ rightP) ∪ (rightP ×ˢ leftP)
        have hsub : E0 ∪ ELR ⊆ (prev ×ˢ prev).filter (fun p => (graphKabContract 11 11).Adj p.1 p.2) := by
          rintro ⟨x, y⟩ hxy
          simp only [E0, ELR, S0, mem_union, mem_product, mem_singleton, leftP, rightP, mem_filter] at hxy
          rcases hxy with (⟨rfl, hx⟩ | ⟨hy, rfl⟩) | (⟨hx, hy⟩ | ⟨hx, hy⟩)
          · rcases hx with ⟨hp, h1', _⟩ | ⟨hp, h1'⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem0, hp⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl rfl⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hmem0, hp⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl rfl⟩
          · rcases hy with ⟨hp, h1', _⟩ | ⟨hp, h1'⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hmem0⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl rfl)⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hmem0⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl rfl)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hy.1⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr (fun hh => by dsimp only at hh; have : y.val < 11 := (iff_of_eq hh).mp (by omega); omega))⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hy.1⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inr (fun hh => by dsimp only at hh; have : x.val < 11 := (iff_of_eq hh).mpr (by omega); omega))⟩
        have hdisj_outer : Disjoint E0 ELR := by
          rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1' h2'
          simp only [E0, ELR, S0, mem_union, mem_product, mem_singleton, leftP, rightP, mem_filter] at h1' h2'
          rcases h1' with (⟨rfl, _⟩ | ⟨_, rfl⟩) <;> rcases h2' with (⟨hx, hy⟩ | ⟨hx, hy⟩) <;> dsimp at hx hy <;> omega
        have hdisj_e0 : Disjoint (({⟨0, by omega⟩} : Finset (Fin 21)) ×ˢ S0) (S0 ×ˢ {⟨0, by omega⟩}) := by
          rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1' h2'
          simp only [mem_product, mem_singleton, S0, mem_union, leftP, rightP, mem_filter] at h1' h2'
          rcases h1' with ⟨rfl, _⟩; rcases h2' with ⟨hx, _⟩; rcases hx with ⟨_, h1'', _⟩ | ⟨_, h1''⟩ <;> dsimp at h1'' <;> omega
        have hdisj_lr : Disjoint (leftP ×ˢ rightP) (rightP ×ˢ leftP) := by
          rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1' h2'
          simp only [mem_product, leftP, rightP, mem_filter] at h1' h2'; omega
        have hprevE_ge : 2 * (((l - 1) + r) + (l - 1) * r) ≤
            ((prev ×ˢ prev).filter (fun p => (graphKabContract 11 11).Adj p.1 p.2)).card := by
          have hc := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint hdisj_outer,
              Finset.card_union_of_disjoint hdisj_e0,
              Finset.card_union_of_disjoint hdisj_lr,
              Finset.card_product, Finset.card_product, Finset.card_product, Finset.card_product,
              Finset.card_singleton, hS0c, hlc, hrc] at hc
          linarith
        dsimp [bndK11C]; simp only [h0, ↓reduceIte]
        have hodd_or : i % 2 = 1 ∨ i % 2 = 0 := by omega
        rcases hodd_or with hodd_i | hev_i
        · simp only [hodd_i, ↓reduceIte]
          have hl_eq : l = (i + 1) / 2 := by dsimp [l]; omega
          have hr_eq : r = (i + 1) / 2 - 1 := by dsimp [r]; omega
          rw [hl_eq, hr_eq] at hprevE_ge
          have hge1 : 1 ≤ (i + 1) / 2 := by omega
          have hmul_id : ((i + 1) / 2 - 1) + ((i + 1) / 2 - 1) + ((i + 1) / 2 - 1) * ((i + 1) / 2 - 1) =
              ((i + 1) / 2) * ((i + 1) / 2) - 1 := by
            cases hq : (i + 1) / 2 with
            | zero => omega
            | succ q =>
              simp only [Nat.add_sub_cancel]
              rw [show (q + 1) * (q + 1) = (q + q + q * q) + 1 by ring, Nat.add_sub_cancel]
          have hle_m : ((i + 1) / 2) * ((i + 1) / 2) - 1 ≤ 363 := by
            have h1 : (i + 1) / 2 ≤ 10 := by omega
            have h2 : (i + 1) / 2 * ((i + 1) / 2) ≤ 100 := by nlinarith
            omega
          change 3 * 121 ≤ 363 - (((i + 1) / 2) * ((i + 1) / 2) - 1) + ((prev ×ˢ prev).filter _).card / 2
          omega
        · simp only [hev_i, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte]
          have hl_eq : l = i / 2 + 1 := by dsimp [l]; omega
          have hr_eq : r = i / 2 - 1 := by dsimp [r]; omega
          rw [hl_eq, hr_eq] at hprevE_ge
          have hge1 : 1 ≤ i / 2 := by omega
          have hmul_id : (i / 2 + 1 - 1) + (i / 2 - 1) + (i / 2 + 1 - 1) * (i / 2 - 1) =
              (i / 2) * (i / 2 + 1) - 1 := by
            cases hq : i / 2 with
            | zero => omega
            | succ q =>
              simp only [Nat.add_sub_cancel]
              rw [show (q + 1) * (q + 1 + 1) = ((q + 1) + q + (q + 1) * q) + 1 by ring, Nat.add_sub_cancel]
          have hle_m : (i / 2) * (i / 2 + 1) - 1 ≤ 363 := by
            have h1 : i / 2 ≤ 10 := by omega
            have h2 : i / 2 * (i / 2 + 1) ≤ 110 := by nlinarith
            omega
          change 3 * 121 ≤ 363 - ((i / 2) * (i / 2 + 1) - 1) + ((prev ×ˢ prev).filter _).card / 2
          omega
    simpa [hL2_len] using card_IdistFac_le_of_order hm_ge hr_ge hModd (graphKabContract 11 11) L2 hL2_nodup hL2_full bndK11C hstep2
  rcases exists_aut_Kaa 11 (by decide) with ⟨Aut1, hAut1_card, hAut1⟩
  rcases exists_aut_KaaContract 11 (by decide) with ⟨Aut2, hAut2_card, hAut2⟩
  have hbound :
      ((IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKab 11 11)).card * (121 : ℕ).choose 121 * 3 ^ 121) *
        (Aut2.card * (3 * 121).choose 120) +
      ((IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKabContract 11 11)).card * (121 : ℕ).choose 120 * 3 ^ 120) *
        (Aut1.card * (3 * 121).choose 121) <
      (Aut1.card * (3 * 121).choose 121) * (Aut2.card * (3 * 121).choose 120) := by
    rw [hAut1_card, hAut2_card, Nat.choose_self,
        show (121 : ℕ).choose 120 = 121 by rw [← Nat.choose_symm (by decide : 120 ≤ 121), show 121 - 120 = 1 by decide, Nat.choose_one_right]]
    set C1 := (3 * 121).choose 121
    set C2 := (3 * 121).choose 120
    set N1 := (IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKab 11 11)).card
    set N2 := (IdistFac (r := 3) (m := 121) hm_ge hr_ge (graphKabContract 11 11)).card
    have hC2_rel : C2 * 243 = C1 * 121 := by
      have h := choose_3m_prev_eq (m := 121) (by decide)
      rw [show (121 - 1 : ℕ) = 120 by rfl, show (2 * 121 + 1 : ℕ) = 243 by rfl] at h
      exact h
    have hbase_lt :
        (List.range 22).foldl (fun acc i => acc * bndK11H i) 1 * 3 ^ 121 +
        (List.range 21).foldl (fun acc i => acc * bndK11C i) 1 * 243 * 3 ^ 120 * 121 <
        (2 * (Nat.factorial 11) ^ 2) * C1 := K11_base_lt
    have hfac11 : (Nat.factorial 11) ^ 2 = 121 * (Nat.factorial 10) ^ 2 := by decide
    have hK_pos : 0 < 2 * (Nat.factorial 10) ^ 2 * C1 * 121 := by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (by positivity)) (Nat.choose_pos (by decide))) (by decide)
    have hmul243 :
        (N1 * 1 * 3 ^ 121 * (2 * (Nat.factorial 10) ^ 2 * C2) +
         N2 * 121 * 3 ^ 120 * (2 * (Nat.factorial 11) ^ 2 * C1)) * 243 <
        ((2 * (Nat.factorial 11) ^ 2 * C1) * (2 * (Nat.factorial 10) ^ 2 * C2)) * 243 := by
      calc (N1 * 1 * 3 ^ 121 * (2 * (Nat.factorial 10) ^ 2 * C2) +
            N2 * 121 * 3 ^ 120 * (2 * (Nat.factorial 11) ^ 2 * C1)) * 243
          = N1 * 3 ^ 121 * (2 * (Nat.factorial 10) ^ 2 * (C2 * 243)) +
            N2 * 243 * 3 ^ 120 * 121 * (2 * (121 * (Nat.factorial 10) ^ 2) * C1) := by
              rw [hfac11]; ring
        _ = (N1 * 3 ^ 121 + N2 * 243 * 3 ^ 120 * 121) *
            (2 * (Nat.factorial 10) ^ 2 * C1 * 121) := by
              rw [hC2_rel]; ring
        _ ≤ ((List.range 22).foldl (fun acc i => acc * bndK11H i) 1 * 3 ^ 121 +
             (List.range 21).foldl (fun acc i => acc * bndK11C i) 1 * 243 * 3 ^ 120 * 121) *
            (2 * (Nat.factorial 10) ^ 2 * C1 * 121) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hId1)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hId2))))
        _ < ((2 * (Nat.factorial 11) ^ 2) * C1) *
            (2 * (Nat.factorial 10) ^ 2 * C1 * 121) :=
            Nat.mul_lt_mul_of_pos_right hbase_lt hK_pos
        _ = (2 * (Nat.factorial 11) ^ 2 * C1) * (2 * (Nat.factorial 10) ^ 2 * (C1 * 121)) := by ring
        _ = (2 * (Nat.factorial 11) ^ 2 * C1) * (2 * (Nat.factorial 10) ^ 2 * (C2 * 243)) := by rw [← hC2_rel]
        _ = ((2 * (Nat.factorial 11) ^ 2 * C1) * (2 * (Nat.factorial 10) ^ 2 * C2)) * 243 := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul243
  rcases exists_rainbow_free_oneFac_two_of_bound hm_ge hr_ge hModd le_rfl (by decide)
    (graphKab 11 11) (graphKabContract 11 11) hE1 hE2 Aut1 hAut1 Aut2 hAut2 hbound with ⟨c₀, hno1, hno2⟩
  exact not_hasBalancedRainbowProperty_of_Kab_base (t := 3) (by decide) (by decide) (by decide) c₀ hno1 hno2

/-- **Balanced Biclique Universal Disproof Sharpened to `a ≥ 11`**
(combines `not_hasBalancedRainbowProperty_K11_11` with `TheoryOf811.not_hasBalancedRainbowProperty_Kaa_ge_12`). -/
theorem not_hasBalancedRainbowProperty_Kaa_ge_11 (a : ℕ) (ha : 11 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphKab a a) := by
  by_cases h11 : a = 11
  · subst h11; exact not_hasBalancedRainbowProperty_K11_11
  · exact TheoryOf811.not_hasBalancedRainbowProperty_Kaa_ge_12 a (by omega)

end OneFactorization

end Erdos811.DegeneracyTransition
