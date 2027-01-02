import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalPackingLaw
import Erdos811.AugmentingPackingLaw
import Erdos811.UniversalAugmentingPacking
import Erdos811.IteratedAugmentingPacking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Multi-Edge König Augmenting-Exchange Packing (`MultiEdgeAugmentingPacking.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, 0 `Real.rpow`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Shatters Wave 1's Turán-minus-1 clique packing slope `(k - 2) * C(k, 2) * r`
(`IteratedAugmentingPacking.clique_packing_turan_slope_limit`) for **ALL cliques `r K_k` (`k ≥ 4`)**
by deleting **two disjoint edges** `e₁ = (0, 1), e₂ = (2, 3)` from `K_k`, yielding the
`(k - 2)`-partite graph `K_{2, 2, 1, ..., 1}` (Turán density `(k - 4) / (k - 3)`),
paired with:
1. A pure-`ℕ` **König `ν ≤ 1` bound** (`konig_bipartite_nu_le_one`) and maximal disjoint-pair
   extraction (`exists_maximal_disjoint_pairs`).
2. Exact pure-`ℕ` **`hom(K_{k-2}, G_W)` cancellation** between the homomorphism lower bound
   (`card_hom_K4_del2_regular_ge`, `card_hom_Kk_del2_regular_ge`) and the per-pair completion cap
   (`card_rainCompletions2_K4_le`, `card_rainCompletions2_Kk_le`).
3. A sound **2-edge Depth-`L` Unwinding Lemma** (`unwinding_lemma_2edge`) supporting both
   1-block releases (`S_new`) and maximal-matching 2-block releases (`M_new`).

## Headline Theorems (all with direct `FormalConjectures` `fc_*` bridges)
- **`hasBalancedRainbowPropertyAt_r_K4_61_6`** (`61 * r ≤ 6 * m`, `10.167 r` vs Wave 1 `12 r`).
- **`hasBalancedRainbowPropertyAt_r_K5_127_5`** (`127 * r ≤ 5 * m`, `25.4 r` vs Wave 1 `30 r`).
- **`hasBalancedRainbowPropertyAt_r_K6_160_3`** (`160 * r ≤ 3 * m`, `53.333 r` vs Wave 1 `60 r`).
- **`hasBalancedRainbowPropertyAt_r_Kk_uniform_break`** (`∀ k ≥ 4`, `(10k - 23) C(k, 2) r ≤ 10 m`).
- **`clique_packing_turan_minus_2_limit`** (`∀ p q > 0`, `∃ k₀, ∀ k ≥ k₀`, `((k - 3) q + p) C(k, 2) r ≤ q m`).
-/

namespace Erdos811.MultiEdgeAugmentingPacking

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.UniversalPackingLaw Erdos811.AugmentingPackingLaw
open Erdos811.UniversalAugmentingPacking Erdos811.IteratedAugmentingPacking
open scoped BigOperators Classical

/-! ### Section 1: Pure Combinatorial Primitives -/

/-- **Pure-`ℕ` König `ν ≤ 1` bound:** any bipartite edge set `E ⊆ A × B` with no two
vertex-disjoint edges is contained in a single row or column, so `|E| ≤ max(|A|, |B|)`. -/
lemma konig_bipartite_nu_le_one {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (B : Finset β) (E : Finset (α × β))
    (hsub : E ⊆ A ×ˢ B)
    (hnu : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 ∨ p.2 = q.2) :
    E.card ≤ max A.card B.card := by
  by_cases hE : E.Nonempty
  · rcases hE with ⟨⟨a₀, b₀⟩, h0⟩
    by_cases hrow : ∀ p ∈ E, p.1 = a₀
    · have hs : E ⊆ ({a₀} : Finset α) ×ˢ B := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr (hrow p hp),
          (Finset.mem_product.mp (hsub hp)).2⟩
      exact (Finset.card_le_card hs).trans (by
        rw [Finset.card_product, Finset.card_singleton, one_mul]
        exact le_max_right _ _)
    · push Not at hrow
      rcases hrow with ⟨⟨a₁, b₁⟩, h1, ha1⟩
      have hb1 : b₁ = b₀ := (hnu ⟨a₁, b₁⟩ h1 ⟨a₀, b₀⟩ h0).resolve_left ha1
      subst hb1
      have hcol : ∀ p ∈ E, p.2 = b₁ := by
        intro p hp
        rcases hnu p hp ⟨a₀, b₁⟩ h0 with hp1 | hp2
        · exact (hnu p hp ⟨a₁, b₁⟩ h1).resolve_left (fun h => ha1 (h.symm.trans hp1))
        · exact hp2
      have hs : E ⊆ A ×ˢ ({b₁} : Finset β) := fun p hp =>
        Finset.mem_product.mpr ⟨(Finset.mem_product.mp (hsub hp)).1,
          Finset.mem_singleton.mpr (hcol p hp)⟩
      exact (Finset.card_le_card hs).trans (by
        rw [Finset.card_product, Finset.card_singleton, mul_one]
        exact le_max_left _ _)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty]
    exact Nat.zero_le _

/-- Greedy maximal matching of pairwise vertex-disjoint distinct pairs in a symmetric relation. -/
lemma exists_maximal_disjoint_pairs {α : Type*} [DecidableEq α]
    (S : Finset α) (R : α → α → Prop) [DecidableRel R]
    (_hsym : ∀ a b, R a b → R b a) :
    ∃ M : Finset (α × α),
      (∀ p ∈ M, p.1 ∈ S ∧ p.2 ∈ S ∧ p.1 ≠ p.2 ∧ R p.1 p.2) ∧
      (∀ p ∈ M, ∀ q ∈ M, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        (∀ p ∈ M, a ≠ p.1 ∧ a ≠ p.2) →
        (∀ p ∈ M, b ≠ p.1 ∧ b ≠ p.2) → ¬ R a b) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hex : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ R a b
    · rcases hex with ⟨a, haS, b, hbS, hab, hRab⟩
      let S' : Finset α := (S.erase a).erase b
      have hb_in : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbS⟩
      have hcard' : S'.card < k := by
        rw [← hn]
        have h1 : S'.card = (S.erase a).card - 1 := Finset.card_erase_of_mem hb_in
        have h2 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
        have hpos : 2 ≤ S.card := by
          have : ({a, b} : Finset α) ⊆ S := by
            intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
            · exact haS
            · exact Finset.mem_singleton.mp hx ▸ hbS
          exact (by rw [Finset.card_pair hab] : ({a, b} : Finset α).card = 2) ▸ Finset.card_le_card this
        omega
      rcases ih S'.card hcard' S' rfl with ⟨M', hmem', hdj', hmax'⟩
      refine ⟨insert (a, b) M', ?_, ?_, ?_⟩
      · intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact ⟨haS, hbS, hab, hRab⟩
        · rcases hmem' p hp' with ⟨h1, h2, hne, hR⟩
          exact ⟨Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1),
                 Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2), hne, hR⟩
      · intro p hp q hq hpq
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact (hpq rfl).elim
        · rcases hmem' q hq' with ⟨h1, h2, _, _⟩
          have h1b : q.1 ≠ b := (Finset.mem_erase.mp h1).1
          have h1a : q.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1
          have h2b : q.2 ≠ b := (Finset.mem_erase.mp h2).1
          have h2a : q.2 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1
          exact ⟨h1a.symm, h2a.symm, h1b.symm, h2b.symm⟩
        · rcases hmem' p hp' with ⟨h1, h2, _, _⟩
          have h1b : p.1 ≠ b := (Finset.mem_erase.mp h1).1
          have h1a : p.1 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h1)).1
          have h2b : p.2 ≠ b := (Finset.mem_erase.mp h2).1
          have h2a : p.2 ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase h2)).1
          exact ⟨h1a, h1b, h2a, h2b⟩
        · exact hdj' p hp' q hq' hpq
      · intro x hxS y hyS hxy hx_av hy_av
        have hxab := hx_av (a, b) (Finset.mem_insert_self _ _)
        have hyab := hy_av (a, b) (Finset.mem_insert_self _ _)
        exact hmax' x (Finset.mem_erase.mpr ⟨hxab.2, Finset.mem_erase.mpr ⟨hxab.1, hxS⟩⟩)
          y (Finset.mem_erase.mpr ⟨hyab.2, Finset.mem_erase.mpr ⟨hyab.1, hyS⟩⟩) hxy
          (fun p hp => hx_av p (Finset.mem_insert_of_mem hp))
          (fun p hp => hy_av p (Finset.mem_insert_of_mem hp))
    · push Not at hex
      exact ⟨∅, by simp, by simp, fun a ha b hb hab _ _ => hex a ha b hb hab⟩

/-! ### Section 2: `deleteTwoEdges`, `RainCompletions2`, and Avoidance Bounds -/

/-- Delete two edges `u₀ w₀` and `u₁ w₁` from a simple graph `F`. -/
def deleteTwoEdges {V : ℕ} (F : SimpleGraph (Fin V)) (u₀ w₀ u₁ w₁ : Fin V) : SimpleGraph (Fin V) :=
  deleteEdge (deleteEdge F u₀ w₀) u₁ w₁

private lemma card_deleteTwoEdges_edgeFinset {V : ℕ} (F : SimpleGraph (Fin V)) [DecidableRel F.Adj]
    {u₀ w₀ u₁ w₁ : Fin V} (h0 : F.Adj u₀ w₀) (h1 : F.Adj u₁ w₁) (hne : s(u₀, w₀) ≠ s(u₁, w₁)) :
    (deleteTwoEdges F u₀ w₀ u₁ w₁).edgeFinset.card = F.edgeFinset.card - 2 := by
  have heq : (deleteTwoEdges F u₀ w₀ u₁ w₁).edgeFinset =
      (F.edgeFinset.erase s(u₀, w₀)).erase s(u₁, w₁) := by
    ext e
    refine Sym2.ind (fun x y => ?_) e
    simp only [SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeSet]
    change (F.Adj x y ∧ s(x, y) ≠ s(u₀, w₀)) ∧ s(x, y) ≠ s(u₁, w₁) ↔ _
    tauto
  have hm0 : s(u₀, w₀) ∈ F.edgeFinset := SimpleGraph.mem_edgeFinset.mpr h0
  have hm1 : s(u₁, w₁) ∈ F.edgeFinset.erase s(u₀, w₀) :=
    Finset.mem_erase.mpr ⟨hne.symm, SimpleGraph.mem_edgeFinset.mpr h1⟩
  rw [heq, Finset.card_erase_of_mem hm1, Finset.card_erase_of_mem hm0]
  omega

/-- Rainbow copies of `F` mapping `u₀ w₀ ↦ α`, `u₁ w₁ ↦ β`, and all remaining edges into `W_set`. -/
noncomputable def RainCompletions2 {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ u₁ w₁ : Fin V)
    (W_set : Finset (Fin m)) (α β : Fin m) : Finset (Fin V → Fin n) :=
  Finset.univ.filter fun f : Fin V → Fin n =>
    Function.Injective f ∧
    c.color (f u₀) (f w₀) = α ∧
    c.color (f u₁) (f w₁) = β ∧
    (∀ x y : Fin V, (deleteTwoEdges F u₀ w₀ u₁ w₁).Adj x y → c.color (f x) (f y) ∈ W_set) ∧
    (∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))

/-- Symmetry of `RainCompletions2` on `K_k` (`k ≥ 4`) under swapping `(0, 1) ↔ (2, 3)`. -/
private lemma card_rainCompletions2_top_symm {n m t k : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (W_set : Finset (Fin m)) (α β : Fin m) :
    (RainCompletions2 c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β).card =
    (RainCompletions2 c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set β α).card := by
  let σ : Fin k ≃ Fin k := Equiv.trans (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) (Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩)
  have hσ0 : σ ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne
      (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)]
  have hσ1 : σ ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]
    have h1 : (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)
    rw [h1, Equiv.swap_apply_left]
  have hσ2 : σ ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]
    rw [Equiv.swap_apply_right]
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)
  have hσ3 : σ ⟨3, by omega⟩ = ⟨1, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]
    have h3 : (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩) ⟨3, by omega⟩ = ⟨3, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)
    rw [h3, Equiv.swap_apply_right]
  have hs0 : σ.symm ⟨2, by omega⟩ = ⟨0, by omega⟩ := σ.injective (by simp [hσ0])
  have hs1 : σ.symm ⟨3, by omega⟩ = ⟨1, by omega⟩ := σ.injective (by simp [hσ1])
  have hs2 : σ.symm ⟨0, by omega⟩ = ⟨2, by omega⟩ := σ.injective (by simp [hσ2])
  have hs3 : σ.symm ⟨1, by omega⟩ = ⟨3, by omega⟩ := σ.injective (by simp [hσ3])
  have hmap_pair : ∀ x y : Fin k,
      s(σ x, σ y) = s((⟨0, by omega⟩ : Fin k), ⟨1, by omega⟩) ↔ s(x, y) = s(⟨2, by omega⟩, ⟨3, by omega⟩) := by
    intro x y; constructor
    · intro h
      have := congrArg (Sym2.map σ.symm) h
      simp only [Sym2.map_mk, Equiv.symm_apply_apply] at this
      rwa [hs2, hs3] at this
    · intro h
      have := congrArg (Sym2.map σ) h
      simp only [Sym2.map_mk, hσ2, hσ3] at this
      exact this
  have hmap_pair2 : ∀ x y : Fin k,
      s(σ x, σ y) = s((⟨2, by omega⟩ : Fin k), ⟨3, by omega⟩) ↔ s(x, y) = s(⟨0, by omega⟩, ⟨1, by omega⟩) := by
    intro x y; constructor
    · intro h
      have := congrArg (Sym2.map σ.symm) h
      simp only [Sym2.map_mk, Equiv.symm_apply_apply] at this
      rwa [hs0, hs1] at this
    · intro h
      have := congrArg (Sym2.map σ) h
      simp only [Sym2.map_mk, hσ0, hσ1] at this
      exact this
  refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hα, hβ, hW, hrain⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.injective, ?_, ?_, ?_, ?_⟩
    · dsimp only [Function.comp_apply]; rw [hσ0, hσ1]; exact hβ
    · dsimp only [Function.comp_apply]; rw [hσ2, hσ3]; exact hα
    · intro x y ⟨⟨hxy, hne1⟩, hne2⟩
      exact hW (σ x) (σ y) ⟨⟨σ.injective.ne hxy, (hmap_pair x y).not.mpr hne2⟩, (hmap_pair2 x y).not.mpr hne1⟩
    · intro x₁ y₁ x₂ y₂ h1 h2 hcol
      have hs := hrain (σ x₁) (σ y₁) (σ x₂) (σ y₂) (σ.injective.ne h1) (σ.injective.ne h2) hcol
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.injective ha, σ.injective hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.injective ha, σ.injective hb⟩)
  · intro f₁ _ f₂ _ heq
    funext i
    have := congrFun heq (σ.symm i)
    simpa [Function.comp_apply] using this
  · intro g hg
    refine ⟨g ∘ σ.symm, ?_, by funext i; simp [Function.comp_apply]⟩
    rcases (Finset.mem_filter.mp hg).2 with ⟨hinj, hβ, hα, hW, hrain⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.symm.injective, ?_, ?_, ?_, ?_⟩
    · dsimp only [Function.comp_apply]; rw [hs2, hs3]; exact hα
    · dsimp only [Function.comp_apply]; rw [hs0, hs1]; exact hβ
    · intro x y ⟨⟨hxy, hne1⟩, hne2⟩
      apply hW (σ.symm x) (σ.symm y)
      refine ⟨⟨σ.symm.injective.ne hxy, ?_⟩, ?_⟩
      · intro h
        have h' := congrArg (Sym2.map σ) h
        simp only [Sym2.map_mk, Equiv.apply_symm_apply, hσ0, hσ1] at h'
        exact hne2 h'
      · intro h
        have h' := congrArg (Sym2.map σ) h
        simp only [Sym2.map_mk, Equiv.apply_symm_apply, hσ2, hσ3] at h'
        exact hne1 h'
    · intro x₁ y₁ x₂ y₂ h1 h2 hcol
      have hs := hrain (σ.symm x₁) (σ.symm y₁) (σ.symm x₂) (σ.symm y₂)
        (σ.symm.injective.ne h1) (σ.symm.injective.ne h2) hcol
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.symm.injective ha, σ.symm.injective hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.symm.injective ha, σ.symm.injective hb⟩)

private lemma sum_rainCompletions2_in_W_le_RC1 {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ u₁ w₁ : Fin V)
    (W_set : Finset (Fin m)) (β : Fin m) :
    ∑ α ∈ W_set, (RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).card ≤
      (RainCompletions c F u₁ w₁ W_set β).card := by
  have hdisj : (W_set : Set (Fin m)).PairwiseDisjoint
      (fun α => RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β) := by
    intro α₁ _ α₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro f h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
  rw [← Finset.card_biUnion hdisj]
  refine Finset.card_le_card fun f hf => ?_
  rcases Finset.mem_biUnion.mp hf with ⟨α, hα, hfα⟩
  rcases (Finset.mem_filter.mp hfα).2 with ⟨hinj, hα_eq, hβ_eq, hW, hrain⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hβ_eq, ?_, hrain⟩
  intro x y ⟨hxy, hne1⟩
  by_cases hne0 : s(x, y) = s(u₀, w₀)
  · rcases Sym2.eq_iff.mp hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hα_eq.symm ▸ hα
    · exact ((c.symm _ _).trans hα_eq).symm ▸ hα
  · exact hW x y ⟨⟨hxy, hne0⟩, hne1⟩

private lemma card_fun_fixed_three_coords_two_edges {n m t V : ℕ} (c : BalancedColoring n m t)
    (u₀ w₀ u₁ w₁ : Fin V) (hdisj : [u₀, w₀, u₁, w₁].Nodup)
    (q₁ p₁ q₂ p₂ q₃ p₃ : Fin V)
    (hp_nd : [p₁, p₂, p₃].Nodup)
    (h1 : q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₁ ≠ p₃)
    (h2 : q₂ ≠ p₁ ∧ q₂ ≠ p₂ ∧ q₂ ≠ p₃)
    (h3 : q₃ ≠ p₁ ∧ q₃ ≠ p₂ ∧ q₃ ≠ p₃)
    (c₁ c₂ c₃ : Fin m) :
    (Finset.univ.filter fun f : Fin V → Fin n =>
      f q₁ ≠ f p₁ ∧ c.color (f q₁) (f p₁) = c₁ ∧
      f q₂ ≠ f p₂ ∧ c.color (f q₂) (f p₂) = c₂ ∧
      f q₃ ≠ f p₃ ∧ c.color (f q₃) (f p₃) = c₃).card ≤ n ^ (V - 3) * t ^ 3 := by
  have hdisj' := hdisj
  clear hdisj'
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hp_nd
  rcases hp_nd with ⟨⟨hp12, hp13⟩, hp23⟩
  let R : Finset (Fin V) := ((Finset.univ.erase p₁).erase p₂).erase p₃
  have hR_card : R.card = V - 3 := by
    have h2m : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨Ne.symm hp12, Finset.mem_univ _⟩
    have h3m : p₃ ∈ (Finset.univ.erase p₁).erase p₂ :=
      Finset.mem_erase.mpr ⟨Ne.symm hp23, Finset.mem_erase.mpr ⟨Ne.symm hp13, Finset.mem_univ _⟩⟩
    rw [Finset.card_erase_of_mem h3m, Finset.card_erase_of_mem h2m,
        Finset.card_erase_of_mem (Finset.mem_univ p₁), Finset.card_univ, Fintype.card_fin]
    omega
  have hq1R : q₁ ∈ R := Finset.mem_erase.mpr ⟨h1.2.2, Finset.mem_erase.mpr ⟨h1.2.1, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_univ _⟩⟩⟩
  have hq2R : q₂ ∈ R := Finset.mem_erase.mpr ⟨h2.2.2, Finset.mem_erase.mpr ⟨h2.2.1, Finset.mem_erase.mpr ⟨h2.1, Finset.mem_univ _⟩⟩⟩
  have hq3R : q₃ ∈ R := Finset.mem_erase.mpr ⟨h3.2.2, Finset.mem_erase.mpr ⟨h3.2.1, Finset.mem_erase.mpr ⟨h3.1, Finset.mem_univ _⟩⟩⟩
  let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
    c.colorNeighbors (g ⟨q₁, hq1R⟩) c₁ ×ˢ (c.colorNeighbors (g ⟨q₂, hq2R⟩) c₂ ×ˢ c.colorNeighbors (g ⟨q₃, hq3R⟩) c₃)
  have hT_card : T.card = n ^ (V - 3) * t ^ 3 := by
    rw [Finset.card_sigma]
    have hfib : ∀ g : R → Fin n,
        (c.colorNeighbors (g ⟨q₁, hq1R⟩) c₁ ×ˢ (c.colorNeighbors (g ⟨q₂, hq2R⟩) c₂ ×ˢ c.colorNeighbors (g ⟨q₃, hq3R⟩) c₃)).card = t ^ 3 :=
      fun g => by simp only [Finset.card_product, c.card_colorNeighbors]; ring
    simp [hfib, hR_card]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f p₁, (f p₂, f p₃))⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hn1, hc1, hn2, hc2, hn3, hc3⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨c.mem_colorNeighbors.mpr ⟨hn1.symm, hc1⟩, Finset.mem_product.mpr
          ⟨c.mem_colorNeighbors.mpr ⟨hn2.symm, hc2⟩, c.mem_colorNeighbors.mpr ⟨hn3.symm, hc3⟩⟩⟩⟩)
    (fun f₁ _ f₂ _ heq => by
      have h1' : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
      have h2' : (f₁ p₁, (f₁ p₂, f₁ p₃)) = (f₂ p₁, (f₂ p₂, f₂ p₃)) := eq_of_heq (Sigma.mk.inj heq).2
      funext i
      by_cases hi1 : i = p₁
      · exact hi1 ▸ congrArg Prod.fst h2'
      · by_cases hi2 : i = p₂
        · exact hi2 ▸ congrArg (fun x => x.2.1) h2'
        · by_cases hi3 : i = p₃
          · exact hi3 ▸ congrArg (fun x => x.2.2) h2'
          · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hi3, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩⟩)

/-- Helper: fixed vertex `z` + two vertex-disjoint edges of colors `α, β`. -/
private lemma card_rainCompletions2_hit_vertex_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ u₁ w₁ : Fin V}
    (hdisj : [u₀, w₀, u₁, w₁].Nodup)
    (W_set : Finset (Fin m)) (α β : Fin m) (z : Fin n) :
    ((RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).filter (fun f => ∃ x : Fin V, f x = z)).card ≤
      V * n ^ (V - 3) * t ^ 2 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hdisj
  rcases hdisj with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
  have hsingle : ∀ x : Fin V,
      (Finset.univ.filter fun f : Fin V → Fin n =>
        f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
        f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β).card ≤ n ^ (V - 3) * t ^ 2 := by
    intro x
    -- Choose anchor q_a, free p_a from {u0, w0} with p_a ≠ x, and similarly from {u1, w1}.
    have ⟨q₀, p₀, hqp₀, hpx₀, hpair₀⟩ : ∃ q p : Fin V, q ≠ p ∧ p ≠ x ∧ s(q, p) = s(u₀, w₀) := by
      by_cases hx : x = w₀
      · exact ⟨w₀, u₀, Ne.symm h01, hx ▸ h01, Sym2.eq_swap⟩
      · exact ⟨u₀, w₀, h01, Ne.symm hx, rfl⟩
    have ⟨q₁, p₁, hqp₁, hpx₁, hpair₁⟩ : ∃ q p : Fin V, q ≠ p ∧ p ≠ x ∧ s(q, p) = s(u₁, w₁) := by
      by_cases hx : x = w₁
      · exact ⟨w₁, u₁, Ne.symm h23, hx ▸ h23, Sym2.eq_swap⟩
      · exact ⟨u₁, w₁, h23, Ne.symm hx, rfl⟩
    have hp01 : p₀ ≠ p₁ := by
      have hm0 : p₀ = u₀ ∨ p₀ = w₀ := by
        rcases Sym2.eq_iff.mp hpair₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hm1 : p₁ = u₁ ∨ p₁ = w₁ := by
        rcases Sym2.eq_iff.mp hpair₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      rcases hm0 with rfl | rfl <;> rcases hm1 with rfl | rfl <;> assumption
    let R : Finset (Fin V) := ((Finset.univ.erase x).erase p₀).erase p₁
    have hR_card : R.card = V - 3 := by
      have h2m : p₀ ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hpx₀, Finset.mem_univ _⟩
      have h3m : p₁ ∈ (Finset.univ.erase x).erase p₀ :=
        Finset.mem_erase.mpr ⟨hp01.symm, Finset.mem_erase.mpr ⟨hpx₁, Finset.mem_univ _⟩⟩
      rw [Finset.card_erase_of_mem h3m, Finset.card_erase_of_mem h2m,
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      omega
    have hq0_ne_p1 : q₀ ≠ p₁ := by
      have hm0 : q₀ = u₀ ∨ q₀ = w₀ := by
        rcases Sym2.eq_iff.mp hpair₀ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hm1 : p₁ = u₁ ∨ p₁ = w₁ := by
        rcases Sym2.eq_iff.mp hpair₁ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      rcases hm0 with rfl | rfl <;> rcases hm1 with rfl | rfl <;> assumption
    have hq1_ne_p0 : q₁ ≠ p₀ := by
      have hm1 : q₁ = u₁ ∨ q₁ = w₁ := by
        rcases Sym2.eq_iff.mp hpair₁ with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hm0 : p₀ = u₀ ∨ p₀ = w₀ := by
        rcases Sym2.eq_iff.mp hpair₀ with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      rcases hm1 with rfl | rfl <;> rcases hm0 with rfl | rfl
      · exact Ne.symm h02
      · exact Ne.symm h12
      · exact Ne.symm h03
      · exact Ne.symm h13
    let Q := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
      (c.colorNeighbors (if h : q₀ = x then z else g ⟨q₀, Finset.mem_erase.mpr ⟨hq0_ne_p1, Finset.mem_erase.mpr ⟨hqp₀, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩⟩) α) ×ˢ
      (c.colorNeighbors (if h : q₁ = x then z else g ⟨q₁, Finset.mem_erase.mpr ⟨hqp₁, Finset.mem_erase.mpr ⟨hq1_ne_p0, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩⟩) β)
    have hQ_card : Q.card = n ^ (V - 3) * t ^ 2 := by
      rw [Finset.card_sigma]
      have hfib : ∀ g : R → Fin n,
          ((c.colorNeighbors (if h : q₀ = x then z else g ⟨q₀, Finset.mem_erase.mpr ⟨hq0_ne_p1, Finset.mem_erase.mpr ⟨hqp₀, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩⟩) α) ×ˢ
           (c.colorNeighbors (if h : q₁ = x then z else g ⟨q₁, Finset.mem_erase.mpr ⟨hqp₁, Finset.mem_erase.mpr ⟨hq1_ne_p0, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩⟩) β)).card = t ^ 2 := fun _ => by
        rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq]
      simp [hfib, hR_card]
    rw [← hQ_card]
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f p₀, f p₁)⟩)
      (fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfx, hn0, hc0, hn1, hc1⟩
        have hcp0 : f q₀ ≠ f p₀ ∧ c.color (f q₀) (f p₀) = α := by
          rcases Sym2.eq_iff.mp hpair₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hn0, hc0⟩
          · exact ⟨hn0.symm, (c.symm _ _).trans hc0⟩
        have hcp1 : f q₁ ≠ f p₁ ∧ c.color (f q₁) (f p₁) = β := by
          rcases Sym2.eq_iff.mp hpair₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hn1, hc1⟩
          · exact ⟨hn1.symm, (c.symm _ _).trans hc1⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
        · by_cases h : q₀ = x
          · simp only [dif_pos h]; refine c.mem_colorNeighbors.mpr ⟨?_, ?_⟩
            · rw [← hfx, ← h]; exact hcp0.1.symm
            · rw [← hfx, ← h]; exact hcp0.2
          · simp only [dif_neg h]; exact c.mem_colorNeighbors.mpr ⟨hcp0.1.symm, hcp0.2⟩
        · by_cases h : q₁ = x
          · simp only [dif_pos h]; refine c.mem_colorNeighbors.mpr ⟨?_, ?_⟩
            · rw [← hfx, ← h]; exact hcp1.1.symm
            · rw [← hfx, ← h]; exact hcp1.2
          · simp only [dif_neg h]; exact c.mem_colorNeighbors.mpr ⟨hcp1.1.symm, hcp1.2⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have hfx₁ := (Finset.mem_filter.mp hf₁).2.1
        have hfx₂ := (Finset.mem_filter.mp hf₂).2.1
        have h1' : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
        have h2' : (f₁ p₀, f₁ p₁) = (f₂ p₀, f₂ p₁) := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hi0 : i = p₀
        · exact hi0 ▸ congrArg Prod.fst h2'
        · by_cases hi1 : i = p₁
          · exact hi1 ▸ congrArg Prod.snd h2'
          · by_cases hix : i = x
            · exact hix ▸ hfx₁.trans hfx₂.symm
            · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩⟩⟩⟩)
  have hsub : (RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).filter (fun f => ∃ x : Fin V, f x = z) ⊆
      Finset.univ.biUnion fun x : Fin V =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
          f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hrc, x, hfx⟩
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hinj, hα, hβ, _, _⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hfx, hinj.ne h01, hα, hinj.ne h23, hβ⟩⟩
  calc ((RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).filter (fun f => ∃ x : Fin V, f x = z)).card
      ≤ ∑ x : Fin V, (Finset.univ.filter fun f : Fin V → Fin n =>
            f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
            f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x : Fin V, n ^ (V - 3) * t ^ 2 := Finset.sum_le_sum fun x _ => hsingle x
    _ = V * n ^ (V - 3) * t ^ 2 := by simp [mul_assoc]

/-- Helper: fixed color `γ` on some edge of `deleteTwoEdges F u₀ w₀ u₁ w₁` has card `≤ (e - 2) * n^(V-3) * t^3`. -/
private lemma card_rainCompletions2_hit_color_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ u₁ w₁ : Fin V}
    (hdisj : [u₀, w₀, u₁, w₁].Nodup) (h0 : F.Adj u₀ w₀) (h1 : F.Adj u₁ w₁)
    (W_set : Finset (Fin m)) (α β γ : Fin m) :
    ((RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).filter
      (fun f => ∃ x y : Fin V, (deleteTwoEdges F u₀ w₀ u₁ w₁).Adj x y ∧ c.color (f x) (f y) = γ)).card ≤
      (F.edgeFinset.card - 2) * n ^ (V - 3) * t ^ 3 := by
  have hnd := hdisj
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
  have hne01 : s(u₀, w₀) ≠ s(u₁, w₁) := by
    intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h02 rfl
    · exact h03 rfl
  let E' := (deleteTwoEdges F u₀ w₀ u₁ w₁).edgeFinset
  have hE'_card : E'.card = F.edgeFinset.card - 2 :=
    card_deleteTwoEdges_edgeFinset F h0 h1 hne01
  have hsingle_edge : ∀ ed ∈ E',
      (Finset.univ.filter fun f : Fin V → Fin n =>
        f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
        f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β ∧
        f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = γ).card ≤
      n ^ (V - 3) * t ^ 3 := by
    intro ed hed
    let x := ed.out.1; let y := ed.out.2
    have hxy_adj : (deleteTwoEdges F u₀ w₀ u₁ w₁).Adj x y := by
      have hm : s(x, y) ∈ (deleteTwoEdges F u₀ w₀ u₁ w₁).edgeFinset := by
        rw [show s(x, y) = ed from Quot.out_eq ed]; exact hed
      exact SimpleGraph.mem_edgeFinset.mp hm
    have hxy : x ≠ y := F.ne_of_adj hxy_adj.1.1
    have hne_e0 : s(x, y) ≠ s(u₀, w₀) := hxy_adj.1.2
    have hne_e1 : s(x, y) ≠ s(u₁, w₁) := hxy_adj.2
    -- Case split: edge `xy` has a vertex outside `{u₀,w₀,u₁,w₁}`, OR bridges `{u₀,w₀}` and `{u₁,w₁}`!
    let S4 : Finset (Fin V) := {u₀, w₀, u₁, w₁}
    by_cases hxy_out : x ∉ S4 ∨ y ∉ S4
    · have ⟨q₃, p₃, hqp₃, hp₃_out, hpair₃⟩ : ∃ q p : Fin V, q ≠ p ∧ p ∉ S4 ∧ s(q, p) = s(x, y) := by
        rcases hxy_out with hx | hy
        · exact ⟨y, x, hxy.symm, hx, Sym2.eq_swap⟩
        · exact ⟨x, y, hxy, hy, rfl⟩
      have hp₃_ne : p₃ ≠ u₀ ∧ p₃ ≠ w₀ ∧ p₃ ≠ u₁ ∧ p₃ ≠ w₁ := by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hp₃_out
        exact hp₃_out
      have ⟨a₀, b₀, hp0_s, ha0b0, hq3_b0, ha0_p3, hb0_p3⟩ :
          ∃ a₀ b₀ : Fin V, s(a₀, b₀) = s(u₀, w₀) ∧ a₀ ≠ b₀ ∧ q₃ ≠ b₀ ∧ a₀ ≠ p₃ ∧ b₀ ≠ p₃ := by
        by_cases hqw : q₃ = w₀
        · exact ⟨w₀, u₀, Sym2.eq_swap, Ne.symm h01, hqw ▸ Ne.symm h01, Ne.symm hp₃_ne.2.1, Ne.symm hp₃_ne.1⟩
        · exact ⟨u₀, w₀, rfl, h01, hqw, Ne.symm hp₃_ne.1, Ne.symm hp₃_ne.2.1⟩
      have ⟨a₁, b₁, hp1_s, ha1b1, hq3_b1, ha1_p3, hb1_p3⟩ :
          ∃ a₁ b₁ : Fin V, s(a₁, b₁) = s(u₁, w₁) ∧ a₁ ≠ b₁ ∧ q₃ ≠ b₁ ∧ a₁ ≠ p₃ ∧ b₁ ≠ p₃ := by
        by_cases hqw : q₃ = w₁
        · exact ⟨w₁, u₁, Sym2.eq_swap, Ne.symm h23, hqw ▸ Ne.symm h23, Ne.symm hp₃_ne.2.2.2, Ne.symm hp₃_ne.2.2.1⟩
        · exact ⟨u₁, w₁, rfl, h23, hqw, Ne.symm hp₃_ne.2.2.1, Ne.symm hp₃_ne.2.2.2⟩
      have hm_b0 : b₀ = u₀ ∨ b₀ = w₀ := by
        rcases Sym2.eq_iff.mp hp0_s with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hm_a0 : a₀ = u₀ ∨ a₀ = w₀ := by
        rcases Sym2.eq_iff.mp hp0_s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hm_b1 : b₁ = u₁ ∨ b₁ = w₁ := by
        rcases Sym2.eq_iff.mp hp1_s with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp
      have hm_a1 : a₁ = u₁ ∨ a₁ = w₁ := by
        rcases Sym2.eq_iff.mp hp1_s with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      have hb0b1 : b₀ ≠ b₁ := by rcases hm_b0 with rfl | rfl <;> rcases hm_b1 with rfl | rfl <;> assumption
      have ha0b1 : a₀ ≠ b₁ := by rcases hm_a0 with rfl | rfl <;> rcases hm_b1 with rfl | rfl <;> assumption
      have ha1b0 : a₁ ≠ b₀ := by rcases hm_a1 with rfl | rfl <;> rcases hm_b0 with rfl | rfl <;> first | exact Ne.symm h02 | exact Ne.symm h12 | exact Ne.symm h03 | exact Ne.symm h13
      have hcard := card_fun_fixed_three_coords_two_edges c u₀ w₀ u₁ w₁ hdisj
        a₀ b₀ a₁ b₁ q₃ p₃
        (by simp [hb0b1, hb0_p3, hb1_p3])
        ⟨ha0b0, ha0b1, ha0_p3⟩
        ⟨ha1b0, ha1b1, ha1_p3⟩
        ⟨hq3_b0, hq3_b1, hqp₃⟩
        α β γ
      refine (Finset.card_le_card fun f hf => ?_).trans hcard
      rcases (Finset.mem_filter.mp hf).2 with ⟨hn0, hc0, hn1, hc1, hne3, hc3⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rcases Sym2.eq_iff.mp hp0_s with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hn0
        · rw [h1', h2']; exact hn0.symm
      · rcases Sym2.eq_iff.mp hp0_s with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hc0
        · rw [h1', h2', c.symm]; exact hc0
      · rcases Sym2.eq_iff.mp hp1_s with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hn1
        · rw [h1', h2']; exact hn1.symm
      · rcases Sym2.eq_iff.mp hp1_s with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hc1
        · rw [h1', h2', c.symm]; exact hc1
      · rcases Sym2.eq_iff.mp hpair₃ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hne3
        · rw [h1', h2']; exact hne3.symm
      · rcases Sym2.eq_iff.mp hpair₃ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · rw [h1', h2']; exact hc3
        · rw [h1', h2', c.symm]; exact hc3
    · push Not at hxy_out
      rcases hxy_out with ⟨hx4, hy4⟩
      -- Both x and y lie in {u₀, w₀, u₁, w₁}, and xy is neither u₀w₀ nor u₁w₁,
      -- so one lies in {u₀, w₀} and the other lies in {u₁, w₁}!
      have hx_mem : (x = u₀ ∨ x = w₀) ∨ (x = u₁ ∨ x = w₁) := by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hx4; tauto
      have hy_mem : (y = u₀ ∨ y = w₀) ∨ (y = u₁ ∨ y = w₁) := by
        simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hy4; tauto
      have ⟨a₀, b₀, a₁, b₁, ha0b0, ha1b1, hcross, _, _, hnd4⟩ :
          ∃ a₀ b₀ a₁ b₁ : Fin V,
            s(a₀, b₀) = s(u₀, w₀) ∧ s(a₁, b₁) = s(u₁, w₁) ∧ s(a₀, a₁) = s(x, y) ∧
            a₀ ≠ b₀ ∧ a₁ ≠ b₁ ∧ [a₀, b₀, a₁, b₁].Nodup := by
        rcases hx_mem with (hx0 | hx0) | (hx1 | hx1) <;> rcases hy_mem with (hy0 | hy0) | (hy1 | hy1)
        · exact (hxy (hx0.trans hy0.symm)).elim
        · exact (hne_e0 (by rw [hx0, hy0])).elim
        · exact ⟨u₀, w₀, u₁, w₁, rfl, rfl, by rw [hx0, hy1], h01, h23, hdisj⟩
        · exact ⟨u₀, w₀, w₁, u₁, rfl, Sym2.eq_swap, by rw [hx0, hy1], h01, Ne.symm h23, by simp [h01, h02, h03, h12, h13, Ne.symm h23]⟩
        · exact (hne_e0 (by rw [hx0, hy0, Sym2.eq_swap])).elim
        · exact (hxy (hx0.trans hy0.symm)).elim
        · exact ⟨w₀, u₀, u₁, w₁, Sym2.eq_swap, rfl, by rw [hx0, hy1], Ne.symm h01, h23, by simp [Ne.symm h01, h02, h03, h12, h13, h23]⟩
        · exact ⟨w₀, u₀, w₁, u₁, Sym2.eq_swap, Sym2.eq_swap, by rw [hx0, hy1], Ne.symm h01, Ne.symm h23, by simp [Ne.symm h01, h02, h03, h12, h13, Ne.symm h23]⟩
        · exact ⟨u₀, w₀, u₁, w₁, rfl, rfl, by rw [hx1, hy0, Sym2.eq_swap], h01, h23, hdisj⟩
        · exact ⟨w₀, u₀, u₁, w₁, Sym2.eq_swap, rfl, by rw [hx1, hy0, Sym2.eq_swap], Ne.symm h01, h23, by simp [Ne.symm h01, h02, h03, h12, h13, h23]⟩
        · exact (hxy (hx1.trans hy1.symm)).elim
        · exact (hne_e1 (by rw [hx1, hy1])).elim
        · exact ⟨u₀, w₀, w₁, u₁, rfl, Sym2.eq_swap, by rw [hx1, hy0, Sym2.eq_swap], h01, Ne.symm h23, by simp [h01, h02, h03, h12, h13, Ne.symm h23]⟩
        · exact ⟨w₀, u₀, w₁, u₁, Sym2.eq_swap, Sym2.eq_swap, by rw [hx1, hy0, Sym2.eq_swap], Ne.symm h01, Ne.symm h23, by simp [Ne.symm h01, h02, h03, h12, h13, Ne.symm h23]⟩
        · exact (hne_e1 (by rw [hx1, hy1, Sym2.eq_swap])).elim
        · exact (hxy (hx1.trans hy1.symm)).elim
      have hnd4' := hnd4
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd4'
      rcases hnd4' with ⟨⟨ha0b0', ha0a1, ha0b1⟩, ⟨hb0a1, hb0b1⟩, ha1b1'⟩
      let R : Finset (Fin V) := ((Finset.univ.erase b₀).erase a₁).erase b₁
      have hR_card : R.card = V - 3 := by
        have h2m : a₁ ∈ Finset.univ.erase b₀ := Finset.mem_erase.mpr ⟨Ne.symm hb0a1, Finset.mem_univ _⟩
        have h3m : b₁ ∈ (Finset.univ.erase b₀).erase a₁ :=
          Finset.mem_erase.mpr ⟨Ne.symm ha1b1', Finset.mem_erase.mpr ⟨Ne.symm hb0b1, Finset.mem_univ _⟩⟩
        rw [Finset.card_erase_of_mem h3m, Finset.card_erase_of_mem h2m,
            Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, Fintype.card_fin]
        omega
      have ha0R : a₀ ∈ R := Finset.mem_erase.mpr ⟨ha0b1, Finset.mem_erase.mpr ⟨ha0a1, Finset.mem_erase.mpr ⟨ha0b0', Finset.mem_univ _⟩⟩⟩
      let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
        c.colorNeighbors (g ⟨a₀, ha0R⟩) α ×ˢ
        ((c.colorNeighbors (g ⟨a₀, ha0R⟩) γ).sigma fun va1 => c.colorNeighbors va1 β)
      have hT_card : T.card = n ^ (V - 3) * t ^ 3 := by
        rw [Finset.card_sigma]
        have hfib : ∀ g : R → Fin n,
            (c.colorNeighbors (g ⟨a₀, ha0R⟩) α ×ˢ
              ((c.colorNeighbors (g ⟨a₀, ha0R⟩) γ).sigma fun va1 => c.colorNeighbors va1 β)).card = t ^ 3 :=
          fun g => by
            rw [Finset.card_product, Finset.card_sigma, c.card_colorNeighbors]
            simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
        simp [hfib, hR_card]
      rw [← hT_card]
      refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f b₀, ⟨f a₁, f b₁⟩)⟩)
        (fun f hf => by
          rcases (Finset.mem_filter.mp hf).2 with ⟨hn0, hc0, hn1, hc1, hn3, hc3⟩
          have h0' : f a₀ ≠ f b₀ ∧ c.color (f a₀) (f b₀) = α := by
            rcases Sym2.eq_iff.mp ha0b0 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2']; exact ⟨hn0, hc0⟩
            · rw [h1', h2']; exact ⟨hn0.symm, (c.symm _ _).trans hc0⟩
          have h1' : f a₁ ≠ f b₁ ∧ c.color (f a₁) (f b₁) = β := by
            rcases Sym2.eq_iff.mp ha1b1 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2']; exact ⟨hn1, hc1⟩
            · rw [h1', h2']; exact ⟨hn1.symm, (c.symm _ _).trans hc1⟩
          have h3' : f a₀ ≠ f a₁ ∧ c.color (f a₀) (f a₁) = γ := by
            rcases Sym2.eq_iff.mp hcross with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
            · rw [h1', h2']; exact ⟨hn3, hc3⟩
            · rw [h1', h2']; exact ⟨hn3.symm, (c.symm _ _).trans hc3⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨c.mem_colorNeighbors.mpr ⟨h0'.1.symm, h0'.2⟩,
             Finset.mem_sigma.mpr ⟨c.mem_colorNeighbors.mpr ⟨h3'.1.symm, h3'.2⟩,
               c.mem_colorNeighbors.mpr ⟨h1'.1.symm, h1'.2⟩⟩⟩⟩)
        (fun f₁ _ f₂ _ heq => by
          have hfR : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
          have hfP : (f₁ b₀, (⟨f₁ a₁, f₁ b₁⟩ : (_ : Fin n) × Fin n)) = (f₂ b₀, ⟨f₂ a₁, f₂ b₁⟩) :=
            eq_of_heq (Sigma.mk.inj heq).2
          have hfb0 : f₁ b₀ = f₂ b₀ := congrArg Prod.fst hfP
          have hfsig : (⟨f₁ a₁, f₁ b₁⟩ : (_ : Fin n) × Fin n) = ⟨f₂ a₁, f₂ b₁⟩ := congrArg Prod.snd hfP
          have hfa1 : f₁ a₁ = f₂ a₁ := congrArg Sigma.fst hfsig
          have hfb1 : f₁ b₁ = f₂ b₁ := eq_of_heq (Sigma.mk.inj hfsig).2
          funext i
          by_cases hib0 : i = b₀
          · exact hib0 ▸ hfb0
          · by_cases hia1 : i = a₁
            · exact hia1 ▸ hfa1
            · by_cases hib1 : i = b₁
              · exact hib1 ▸ hfb1
              · exact congrFun hfR ⟨i, Finset.mem_erase.mpr ⟨hib1, Finset.mem_erase.mpr ⟨hia1, Finset.mem_erase.mpr ⟨hib0, Finset.mem_univ _⟩⟩⟩⟩)
  have hsub : (RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β).filter
      (fun f => ∃ x y : Fin V, (deleteTwoEdges F u₀ w₀ u₁ w₁).Adj x y ∧ c.color (f x) (f y) = γ) ⊆
      E'.biUnion fun ed =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
          f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β ∧
          f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = γ := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hrc, x, y, hxy, hcy⟩
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hinj, hcα, hcβ, _, _⟩
    have hmem : s(x, y) ∈ E' := SimpleGraph.mem_edgeFinset.mpr hxy
    have hout : s((s(x, y) : Sym2 (Fin V)).out.1, (s(x, y) : Sym2 (Fin V)).out.2) = s(x, y) :=
      Quot.out_eq _
    refine Finset.mem_biUnion.mpr ⟨s(x, y), hmem, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hinj.ne h01, hcα, hinj.ne h23, hcβ, ?_, ?_⟩⟩
    · rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hinj.ne (by rw [h1', h2']; exact F.ne_of_adj hxy.1.1)
      · exact hinj.ne (by rw [h1', h2']; exact (F.ne_of_adj hxy.1.1).symm)
    · rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; exact hcy
      · rw [h1', h2', c.symm]; exact hcy
  calc _ ≤ ∑ ed ∈ E', (Finset.univ.filter fun f : Fin V → Fin n =>
            f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = α ∧
            f u₁ ≠ f w₁ ∧ c.color (f u₁) (f w₁) = β ∧
            f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = γ).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ed ∈ E', n ^ (V - 3) * t ^ 3 := Finset.sum_le_sum hsingle_edge
    _ = (F.edgeFinset.card - 2) * n ^ (V - 3) * t ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hE'_card, mul_assoc]

/-! Local 1-edge avoidance helpers for `RainCompletions` (mirroring `IteratedAugmentingPacking`). -/

private lemma card_rc1_hit_vertex_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a : Fin m) (z : Fin n) :
    ((RainCompletions c F u₀ w₀ W_set a).filter (fun f => ∃ x : Fin V, f x = z)).card ≤
      V * n ^ (V - 2) * t := by
  have hsingle : ∀ x : Fin V,
      (Finset.univ.filter fun f : Fin V → Fin n =>
        f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a).card ≤ n ^ (V - 2) * t := by
    intro x
    have ⟨q, p, hqp, hpx, hpair⟩ : ∃ q p : Fin V, q ≠ p ∧ p ≠ x ∧ s(q, p) = s(u₀, w₀) := by
      by_cases hx : x = w₀
      · exact ⟨w₀, u₀, (F.ne_of_adj huw).symm, hx ▸ F.ne_of_adj huw, Sym2.eq_swap⟩
      · exact ⟨u₀, w₀, F.ne_of_adj huw, Ne.symm hx, rfl⟩
    let R : Finset (Fin V) := (Finset.univ.erase x).erase p
    have hR_card : R.card = V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpx, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]; omega
    let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
      c.colorNeighbors (if h : q = x then z else g ⟨q, Finset.mem_erase.mpr ⟨hqp, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩) a
    have hT_card : T.card = n ^ (V - 2) * t := by
      rw [Finset.card_sigma]; simp [c.card_colorNeighbors, hR_card]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, f p⟩)
      (fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfx, hne, hcol⟩
        have hcp : f q ≠ f p ∧ c.color (f q) (f p) = a := by
          rcases Sym2.eq_iff.mp hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, hcol⟩
          · exact ⟨hne.symm, (c.symm _ _).trans hcol⟩
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases h : q = x
        · simp only [dif_pos h]; refine c.mem_colorNeighbors.mpr ⟨?_, ?_⟩
          · rw [← hfx, ← h]; exact hcp.1.symm
          · rw [← hfx, ← h]; exact hcp.2
        · simp only [dif_neg h]; exact c.mem_colorNeighbors.mpr ⟨hcp.1.symm, hcp.2⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have hfx₁ := (Finset.mem_filter.mp hf₁).2.1
        have hfx₂ := (Finset.mem_filter.mp hf₂).2.1
        have h1' : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
        have h2' : f₁ p = f₂ p := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hip : i = p
        · exact hip ▸ h2'
        · by_cases hix : i = x
          · exact hix ▸ hfx₁.trans hfx₂.symm
          · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hip, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩⟩⟩)
  have hsub : (RainCompletions c F u₀ w₀ W_set a).filter (fun f => ∃ x : Fin V, f x = z) ⊆
      Finset.univ.biUnion fun x : Fin V =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hrc, x, hfx⟩
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hinj, hcol, _, _⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hfx, hinj.ne (F.ne_of_adj huw), hcol⟩⟩
  calc _ ≤ ∑ x : Fin V, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x : Fin V, n ^ (V - 2) * t := Finset.sum_le_sum fun x _ => hsingle x
    _ = V * n ^ (V - 2) * t := by simp [mul_assoc]

private lemma card_rc1_hit_color_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a col : Fin m) :
    ((RainCompletions c F u₀ w₀ W_set a).filter
      (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col)).card ≤
      (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 := by
  let E' := (deleteEdge F u₀ w₀).edgeFinset
  have hsingle : ∀ ed ∈ E',
      (Finset.univ.filter fun f : Fin V → Fin n =>
        f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a ∧
        f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = col).card ≤ n ^ (V - 2) * t ^ 2 := by
    intro ed hed
    let x := ed.out.1; let y := ed.out.2
    have hxy_adj : (deleteEdge F u₀ w₀).Adj x y := by
      have hm : s(x, y) ∈ (deleteEdge F u₀ w₀).edgeFinset := by
        rw [show s(x, y) = ed from Quot.out_eq ed]; exact hed
      exact SimpleGraph.mem_edgeFinset.mp hm
    have hxy : x ≠ y := F.ne_of_adj hxy_adj.1
    have hne_e : s(x, y) ≠ s(u₀, w₀) := hxy_adj.2
    have ⟨q, p, hqp, hp0, hp1, hpair⟩ : ∃ q p : Fin V, q ≠ p ∧ p ≠ u₀ ∧ p ≠ w₀ ∧ s(q, p) = s(x, y) := by
      by_cases hy : y ≠ u₀ ∧ y ≠ w₀
      · exact ⟨x, y, hxy, hy.1, hy.2, rfl⟩
      · have hx : x ≠ u₀ ∧ x ≠ w₀ := by
          by_contra hnx; apply hne_e
          have h1' : x = u₀ ∨ x = w₀ := by tauto
          have h2' : y = u₀ ∨ y = w₀ := by tauto
          rcases h1' with hx0 | hx0 <;> rcases h2' with hy0 | hy0
          · exact (hxy (hx0.trans hy0.symm)).elim
          · rw [hx0, hy0]
          · rw [hx0, hy0, Sym2.eq_swap]
          · exact (hxy (hx0.trans hy0.symm)).elim
        exact ⟨y, x, hxy.symm, hx.1, hx.2, Sym2.eq_swap⟩
    -- Pick free vertex p₀ from {u₀, w₀} different from q
    have ⟨q₀, p₀, hq0p0, hp0p, hq_ne_p0, hpair₀⟩ :
        ∃ q₀ p₀ : Fin V, q₀ ≠ p₀ ∧ p₀ ≠ p ∧ q ≠ p₀ ∧ s(q₀, p₀) = s(u₀, w₀) := by
      by_cases hqw : q = w₀
      · exact ⟨w₀, u₀, (F.ne_of_adj huw).symm, hp0.symm, hqw ▸ (F.ne_of_adj huw).symm, Sym2.eq_swap⟩
      · exact ⟨u₀, w₀, F.ne_of_adj huw, hp1.symm, hqw, rfl⟩
    have hq0_ne_p : q₀ ≠ p := by
      rcases Sym2.eq_iff.mp hpair₀ with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hp0.symm
      · exact hp1.symm
    let R : Finset (Fin V) := (Finset.univ.erase p₀).erase p
    have hR_card : R.card = V - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp0p.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ p₀), Finset.card_univ, Fintype.card_fin]; omega
    have hq0R : q₀ ∈ R := Finset.mem_erase.mpr ⟨hq0_ne_p, Finset.mem_erase.mpr ⟨hq0p0, Finset.mem_univ _⟩⟩
    have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hqp, Finset.mem_erase.mpr ⟨hq_ne_p0, Finset.mem_univ _⟩⟩
    let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
      c.colorNeighbors (g ⟨q₀, hq0R⟩) a ×ˢ c.colorNeighbors (g ⟨q, hqR⟩) col
    have hT_card : T.card = n ^ (V - 2) * t ^ 2 := by
      rw [Finset.card_sigma]; simp [c.card_colorNeighbors, hR_card, sq]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f p₀, f p)⟩)
      (fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨hn0, hc0, hn1, hc1⟩
        have h0' : f q₀ ≠ f p₀ ∧ c.color (f q₀) (f p₀) = a := by
          rcases Sym2.eq_iff.mp hpair₀ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hn0, hc0⟩
          · exact ⟨hn0.symm, (c.symm _ _).trans hc0⟩
        have h1' : f q ≠ f p ∧ c.color (f q) (f p) = col := by
          rcases Sym2.eq_iff.mp hpair with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · rw [h1', h2']; exact ⟨hn1, hc1⟩
          · rw [h1', h2']; exact ⟨hn1.symm, (c.symm _ _).trans hc1⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
          ⟨c.mem_colorNeighbors.mpr ⟨h0'.1.symm, h0'.2⟩, c.mem_colorNeighbors.mpr ⟨h1'.1.symm, h1'.2⟩⟩⟩)
      (fun f₁ _ f₂ _ heq => by
        have h1' : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
        have h2' : (f₁ p₀, f₁ p) = (f₂ p₀, f₂ p) := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hi0 : i = p₀
        · exact hi0 ▸ congrArg Prod.fst h2'
        · by_cases hi1 : i = p
          · exact hi1 ▸ congrArg Prod.snd h2'
          · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hi1, Finset.mem_erase.mpr ⟨hi0, Finset.mem_univ _⟩⟩⟩)
  have hsub : (RainCompletions c F u₀ w₀ W_set a).filter
      (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col) ⊆
      E'.biUnion fun ed =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a ∧
          f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = col := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hrc, x, y, hxy, hcy⟩
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hinj, hca, _, _⟩
    have hmem : s(x, y) ∈ E' := SimpleGraph.mem_edgeFinset.mpr hxy
    have hout : s((s(x, y) : Sym2 (Fin V)).out.1, (s(x, y) : Sym2 (Fin V)).out.2) = s(x, y) :=
      Quot.out_eq _
    refine Finset.mem_biUnion.mpr ⟨s(x, y), hmem, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hinj.ne (F.ne_of_adj huw), hca, ?_, ?_⟩⟩
    · rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact hinj.ne (by rw [h1', h2']; exact F.ne_of_adj hxy.1)
      · exact hinj.ne (by rw [h1', h2']; exact (F.ne_of_adj hxy.1).symm)
    · rcases Sym2.eq_iff.mp hout with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · rw [h1', h2']; exact hcy
      · rw [h1', h2', c.symm]; exact hcy
  calc _ ≤ ∑ ed ∈ E', _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ed ∈ E', n ^ (V - 2) * t ^ 2 := Finset.sum_le_sum hsingle
    _ = (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 := by
        have hEc : E'.card = F.edgeFinset.card - 1 := by
          have heq : E' = F.edgeFinset.erase s(u₀, w₀) := by
            ext e; refine Sym2.ind (fun x y => ?_) e
            simp only [E', SimpleGraph.mem_edgeFinset, Finset.mem_erase, SimpleGraph.mem_edgeSet]
            change F.Adj x y ∧ s(x, y) ≠ s(u₀, w₀) ↔ _
            tauto
          rw [heq, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr huw)]
        rw [Finset.sum_const, smul_eq_mul, hEc, mul_assoc]

/-! ### Section 3: Exact `C_4` / `K_{2,2,1,...,1}` Homomorphism Cancellation & Per-Pair Caps -/

/-- **Pure-`ℕ` `C_4` Cauchy–Schwarz bound for `K_4 - 2e`:**
in any `d`-regular graph `G` on `n` vertices, `d^4 ≤ hom(K_4 - {01, 23}, G)`. -/
theorem card_hom_K4_del2_regular_ge {n d : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) :
    d ^ 4 ≤ (graphHoms (deleteTwoEdges (⊤ : SimpleGraph (Fin 4)) 0 1 2 3) G).card := by
  let cn (p : Fin n × Fin n) : ℕ := ((G.neighborFinset p.1) ∩ (G.neighborFinset p.2)).card
  have hsum_cn : ∑ p : Fin n × Fin n, cn p = n * d ^ 2 := by
    have h1 : ∀ p : Fin n × Fin n, cn p = ∑ w : Fin n, if G.Adj w p.1 ∧ G.Adj w p.2 then 1 else 0 := by
      intro p; dsimp only [cn]
      have hset : G.neighborFinset p.1 ∩ G.neighborFinset p.2 =
          Finset.univ.filter fun w : Fin n => G.Adj w p.1 ∧ G.Adj w p.2 := by
        ext w; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
      rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ w : Fin n, ∑ p : Fin n × Fin n, (if G.Adj w p.1 ∧ G.Adj w p.2 then 1 else 0) = d ^ 2 := by
      intro w
      have : (Finset.univ.filter fun p : Fin n × Fin n => G.Adj w p.1 ∧ G.Adj w p.2) =
          G.neighborFinset w ×ˢ G.neighborFinset w := by
        ext ⟨a, b⟩; simp [SimpleGraph.mem_neighborFinset]
      rw [← Finset.card_filter, this, Finset.card_product, hreg w, sq]
    simp [h2]
  have hsum_sq : ∑ p : Fin n × Fin n, (cn p) ^ 2 ≤
      (graphHoms (deleteTwoEdges (⊤ : SimpleGraph (Fin 4)) 0 1 2 3) G).card := by
    let T := (Finset.univ : Finset (Fin n × Fin n)).sigma fun p =>
      (G.neighborFinset p.1 ∩ G.neighborFinset p.2) ×ˢ (G.neighborFinset p.1 ∩ G.neighborFinset p.2)
    have hT : T.card = ∑ p : Fin n × Fin n, (cn p) ^ 2 := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_product, sq]
    rw [← hT]
    refine Finset.card_le_card_of_injOn
      (fun x : (p : Fin n × Fin n) × (Fin n × Fin n) =>
        fun i : Fin 4 => match i.val with | 0 => x.1.1 | 1 => x.1.2 | 2 => x.2.1 | _ => x.2.2)
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨_, hmem⟩
        rcases Finset.mem_product.mp hmem with ⟨h2, h3⟩
        rcases Finset.mem_inter.mp h2 with ⟨h02, h12⟩
        rcases Finset.mem_inter.mp h3 with ⟨h03, h13⟩
        rw [SimpleGraph.mem_neighborFinset] at h02 h12 h03 h13
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        fin_cases a <;> fin_cases b <;> simp_all [deleteTwoEdges, deleteEdge, G.adj_comm])
      (fun x₁ _ x₂ _ heq => by
        have h0 := congrFun heq 0; have h1 := congrFun heq 1
        have h2 := congrFun heq 2; have h3 := congrFun heq 3
        dsimp only at h0 h1 h2 h3
        rcases x₁ with ⟨⟨a1, b1⟩, ⟨c1, d1⟩⟩; rcases x₂ with ⟨⟨a2, b2⟩, ⟨c2, d2⟩⟩
        simp only at h0 h1 h2 h3; subst h0; subst h1; subst h2; subst h3; rfl)
  have hcs : (∑ p : Fin n × Fin n, cn p) ^ 2 ≤
      (Finset.univ : Finset (Fin n × Fin n)).card * ∑ p : Fin n × Fin n, (cn p) ^ 2 := by
    exact_mod_cast (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n × Fin n)))
      (f := fun p => (cn p : ℤ)))
  have hcard_u : (Finset.univ : Finset (Fin n × Fin n)).card = n ^ 2 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  rw [hsum_cn, hcard_u] at hcs
  have hmul : n ^ 2 * d ^ 4 ≤ n ^ 2 * ∑ p : Fin n × Fin n, (cn p) ^ 2 := by
    calc n ^ 2 * d ^ 4 = (n * d ^ 2) ^ 2 := by ring
      _ ≤ n ^ 2 * ∑ p : Fin n × Fin n, (cn p) ^ 2 := hcs
  exact (Nat.le_of_mul_le_mul_left hmul (pow_pos hn 2)).trans hsum_sq

/-- Per-pair completion cap for `K_4 - {01, 23}`: at most `|W| * n * t^3`. -/
theorem card_rainCompletions2_K4_le {n m t : ℕ} (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (α β : Fin m) :
    (RainCompletions2 c (⊤ : SimpleGraph (Fin 4)) 0 1 2 3 W_set α β).card ≤
      W_set.card * n * t ^ 3 := by
  let T := (Finset.univ : Finset (Fin n)).sigma fun v0 =>
    (c.colorNeighbors v0 α ×ˢ (colorSubgraph c W_set).neighborFinset v0).sigma fun p =>
      c.colorNeighbors p.2 β
  have hT_card : T.card = W_set.card * n * t ^ 3 := by
    rw [Finset.card_sigma]
    have hfib : ∀ v0 : Fin n,
        ((c.colorNeighbors v0 α ×ˢ (colorSubgraph c W_set).neighborFinset v0).sigma fun p =>
          c.colorNeighbors p.2 β).card = W_set.card * t ^ 3 := fun v0 => by
      rw [Finset.card_sigma]
      simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul,
        Finset.card_product, card_neighborFinset_colorSubgraph_iter]
      ring
    simp only [hfib, Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
    ring
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f => ⟨f 0, ⟨(f 1, f 2), f 3⟩⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hα, hβ, hW, _⟩
      have h02 : (colorSubgraph c W_set).Adj (f 0) (f 2) :=
        ⟨hinj.ne (by decide), hW 0 2 (by simp [deleteTwoEdges, deleteEdge])⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_sigma.mpr
        ⟨Finset.mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hinj.ne (by decide), hα⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr h02⟩,
         c.mem_colorNeighbors.mpr ⟨hinj.ne (by decide), hβ⟩⟩⟩)
    (fun f₁ _ f₂ _ heq => by
      have h0 : f₁ 0 = f₂ 0 := congrArg Sigma.fst heq
      have hs : (⟨(f₁ 1, f₁ 2), f₁ 3⟩ : (_ : Fin n × Fin n) × Fin n) = ⟨(f₂ 1, f₂ 2), f₂ 3⟩ :=
        eq_of_heq (Sigma.mk.inj heq).2
      have h12 : (f₁ 1, f₁ 2) = (f₂ 1, f₂ 2) := congrArg Sigma.fst hs
      have h3 : f₁ 3 = f₂ 3 := eq_of_heq (Sigma.mk.inj hs).2
      funext i; fin_cases i
      · exact h0
      · exact congrArg Prod.fst h12
      · exact congrArg Prod.snd h12
      · exact h3)

/-- **Pure-`ℕ` `hom(K_{k-2}, G)` Cancellation Bound for `K_k - {01, 23}` (`k ≥ 5`):**
in any `d`-regular graph `G` on `n` vertices with `(k - 3) * d ≥ (k - 4) * n`,
`d * hom(K_k - {01, 23}, G) ≥ ((k - 3) * d - (k - 4) * n)^3 * hom(K_{k-2}, G)`. -/
theorem card_hom_Kk_del2_regular_ge {k n d : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (hd : (k - 4) * n ≤ (k - 3) * d) :
    ((k - 3) * d - (k - 4) * n) ^ 3 * (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) G).card ≤
      d * (graphHoms (deleteTwoEdges (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩) G).card := by
  let D_min : ℕ := (k - 3) * d - (k - 4) * n
  let NQ (Q : Fin (k - 4) → Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun v : Fin n => ∀ j : Fin (k - 4), G.Adj (Q j) v
  let degNQ (Q : Fin (k - 4) → Fin n) (u : Fin n) : ℕ := (NQ Q ∩ G.neighborFinset u).card
  let eQ (Q : Fin (k - 4) → Fin n) : ℕ := ∑ u ∈ NQ Q, degNQ Q u
  let c4Q (Q : Fin (k - 4) → Fin n) : ℕ :=
    ∑ p ∈ NQ Q ×ˢ NQ Q, (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card ^ 2
  -- 1. Pointwise |NQ| ≤ d (since k - 4 ≥ 1)
  have hNQ_le : ∀ Q : Fin (k - 4) → Fin n, (NQ Q).card ≤ d := fun Q => by
    have hsub : NQ Q ⊆ G.neighborFinset (Q ⟨0, by omega⟩) := fun v hv =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ((Finset.mem_filter.mp hv).2 ⟨0, by omega⟩)
    exact (Finset.card_le_card hsub).trans_eq (hreg _)
  -- 2. Pointwise inclusion-exclusion: for every u ∈ NQ, degNQ Q u ≥ D_min
  have hdeg_ge : ∀ (Q : Fin (k - 4) → Fin n) (u : Fin n), D_min ≤ degNQ Q u := by
    intro Q u
    have hbad_sub : Finset.univ \ (NQ Q ∩ G.neighborFinset u) ⊆
        (Finset.univ \ G.neighborFinset u) ∪
          Finset.univ.biUnion fun j : Fin (k - 4) => Finset.univ \ G.neighborFinset (Q j) := by
      intro v hv
      have hnot := (Finset.mem_sdiff.mp hv).2
      by_cases hu : v ∈ G.neighborFinset u
      · have hnotQ : v ∉ NQ Q := fun hQ => hnot (Finset.mem_inter.mpr ⟨hQ, hu⟩)
        simp only [NQ, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnotQ
        rcases hnotQ with ⟨j, hj⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => hj ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)
    have hbad_le : (Finset.univ \ (NQ Q ∩ G.neighborFinset u)).card ≤ (k - 3) * (n - d) := by
      calc (Finset.univ \ (NQ Q ∩ G.neighborFinset u)).card
          ≤ (Finset.univ \ G.neighborFinset u).card +
              ∑ j : Fin (k - 4), (Finset.univ \ G.neighborFinset (Q j)).card :=
            (Finset.card_le_card hbad_sub).trans
              ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
        _ = (n - d) + (k - 4) * (n - d) := by
            have h1 : ∀ x : Fin n, (Finset.univ \ G.neighborFinset x).card = n - d := fun x => by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                  Finset.card_univ, Fintype.card_fin, hreg x]
            simp [h1]
        _ = (k - 3) * (n - d) := by
            have : 1 + (k - 4) = k - 3 := by omega
            calc (n - d) + (k - 4) * (n - d) = (1 + (k - 4)) * (n - d) := by ring
              _ = (k - 3) * (n - d) := by rw [this]
    have hd_le_n : d ≤ n := by
      calc d = (G.neighborFinset u).card := (hreg u).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Fintype.card_fin n
    have hsdiff : (Finset.univ \ (NQ Q ∩ G.neighborFinset u)).card = n - degNQ Q u := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin]
    have hmul_sub : (k - 3) * (n - d) = (k - 3) * n - (k - 3) * d := Nat.mul_sub_left_distrib _ _ _
    have hsub_n : n - ((k - 3) * n - (k - 3) * d) = (k - 3) * d - (k - 4) * n := by
      have : (k - 3) * n = n + (k - 4) * n := by
        have hk' : k - 3 = 1 + (k - 4) := by omega
        calc (k - 3) * n = (1 + (k - 4)) * n := by rw [hk']
          _ = n + (k - 4) * n := by ring
      have hle_nd : (k - 3) * d ≤ (k - 3) * n := Nat.mul_le_mul_left _ hd_le_n
      omega
    dsimp only [D_min]; omega
  -- 3. Pointwise Cauchy–Schwarz: D_min^3 * eQ Q ≤ d * c4Q Q
  have hpt : ∀ Q : Fin (k - 4) → Fin n, D_min ^ 3 * eQ Q ≤ d * c4Q Q := by
    intro Q
    by_cases h0 : (NQ Q).card = 0
    · have hemp : NQ Q = ∅ := Finset.card_eq_zero.mp h0
      simp [eQ, hemp]
    · have hpos : 0 < (NQ Q).card := Nat.pos_of_ne_zero h0
      have heQ_ge : (NQ Q).card * D_min ≤ eQ Q := by
        calc (NQ Q).card * D_min = ∑ _u ∈ NQ Q, D_min := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ NQ Q, degNQ Q u := Finset.sum_le_sum fun u _ => hdeg_ge Q u
      have hsum_cn : ∑ p ∈ NQ Q ×ˢ NQ Q, (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
          ∑ w ∈ NQ Q, (degNQ Q w) ^ 2 := by
        have h1 : ∀ p ∈ NQ Q ×ˢ NQ Q,
            (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card =
              ∑ w ∈ NQ Q, if G.Adj w p.1 ∧ G.Adj w p.2 then 1 else 0 := by
          intro p _
          have hset : NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2 =
              (NQ Q).filter fun w => G.Adj w p.1 ∧ G.Adj w p.2 := by
            ext w; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm]
          rw [hset, Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        have hset : ((NQ Q ×ˢ NQ Q).filter fun p => G.Adj w p.1 ∧ G.Adj w p.2) =
            (NQ Q ∩ G.neighborFinset w) ×ˢ (NQ Q ∩ G.neighborFinset w) := by
          ext ⟨a, b⟩; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset]; tauto
        rw [← Finset.card_filter, hset, Finset.card_product, sq]
      have hsq_ge : D_min * eQ Q ≤ ∑ w ∈ NQ Q, (degNQ Q w) ^ 2 := by
        calc D_min * eQ Q = ∑ w ∈ NQ Q, D_min * degNQ Q w := by rw [Finset.mul_sum]
          _ ≤ ∑ w ∈ NQ Q, degNQ Q w * degNQ Q w :=
              Finset.sum_le_sum fun w _ => Nat.mul_le_mul_right _ (hdeg_ge Q w)
          _ = ∑ w ∈ NQ Q, (degNQ Q w) ^ 2 := Finset.sum_congr rfl fun w _ => (sq _).symm
      have hcs : (∑ p ∈ NQ Q ×ˢ NQ Q, (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card) ^ 2 ≤
          (NQ Q ×ˢ NQ Q).card * c4Q Q := by
        exact_mod_cast (sq_sum_le_card_mul_sum_sq (s := NQ Q ×ˢ NQ Q)
          (f := fun p => ((NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2).card : ℤ)))
      rw [hsum_cn, Finset.card_product] at hcs
      have hmul : (NQ Q).card * (D_min ^ 3 * eQ Q) ≤ (NQ Q).card * ((NQ Q).card * c4Q Q) := by
        calc (NQ Q).card * (D_min ^ 3 * eQ Q)
            = ((NQ Q).card * D_min) * (D_min ^ 2 * eQ Q) := by ring
          _ ≤ eQ Q * (D_min ^ 2 * eQ Q) := Nat.mul_le_mul_right _ heQ_ge
          _ = (D_min * eQ Q) ^ 2 := by ring
          _ ≤ (∑ w ∈ NQ Q, (degNQ Q w) ^ 2) ^ 2 := Nat.pow_le_pow_left hsq_ge 2
          _ ≤ (NQ Q).card * (NQ Q).card * c4Q Q := hcs
          _ = (NQ Q).card * ((NQ Q).card * c4Q Q) := by ring
      have hred : D_min ^ 3 * eQ Q ≤ (NQ Q).card * c4Q Q :=
        Nat.le_of_mul_le_mul_left hmul hpos
      exact hred.trans (Nat.mul_le_mul_right _ (hNQ_le Q))
  -- 4. Sum over Q ∈ graphHoms K_{k-4} G
  let HQ := graphHoms (⊤ : SimpleGraph (Fin (k - 4))) G
  have hsum_eQ : (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) G).card ≤ ∑ Q ∈ HQ, eQ Q := by
    let S := HQ.sigma fun Q => (NQ Q).sigma fun u => NQ Q ∩ G.neighborFinset u
    have hS_card : S.card = ∑ Q ∈ HQ, eQ Q := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun Q _ => by rw [Finset.card_sigma]
    rw [← hS_card]
    refine Finset.card_le_card_of_injOn
      (fun f : Fin (k - 2) → Fin n =>
        ⟨fun j : Fin (k - 4) => f ⟨j.val + 2, by omega⟩, ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩⟩⟩)
      (fun f hf => by
        have hfa := (Finset.mem_filter.mp hf).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij =>
          hfa ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩ (fun h => hij (Fin.ext (by
            have hv := congrArg Fin.val h; dsimp only at hv; omega)))⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
            hfa ⟨j.val + 2, by omega⟩ ⟨0, by omega⟩ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩,
            Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j =>
              hfa ⟨j.val + 2, by omega⟩ ⟨1, by omega⟩ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega)⟩,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hfa ⟨0, by omega⟩ ⟨1, by omega⟩ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))⟩⟩⟩)
      (fun f₁ _ f₂ _ heq => by
        have hQ : (fun j : Fin (k - 4) => f₁ ⟨j.val + 2, by omega⟩) =
            (fun j : Fin (k - 4) => f₂ ⟨j.val + 2, by omega⟩) := congrArg Sigma.fst heq
        have hs : (⟨f₁ ⟨0, by omega⟩, f₁ ⟨1, by omega⟩⟩ : (_ : Fin n) × Fin n) =
            ⟨f₂ ⟨0, by omega⟩, f₂ ⟨1, by omega⟩⟩ := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hi0 : i.val = 0
        · have : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [this]; exact congrArg Sigma.fst hs
        · by_cases hi1 : i.val = 1
          · have : i = ⟨1, by omega⟩ := Fin.ext hi1; rw [this]; exact eq_of_heq (Sigma.mk.inj hs).2
          · have := congrFun hQ ⟨i.val - 2, by omega⟩
            simpa [show i.val - 2 + 2 = i.val by omega] using this)
  have hsum_c4Q : ∑ Q ∈ HQ, c4Q Q ≤
      (graphHoms (deleteTwoEdges (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩) G).card := by
    let T := HQ.sigma fun Q => (NQ Q ×ˢ NQ Q).sigma fun p =>
      (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2) ×ˢ
      (NQ Q ∩ G.neighborFinset p.1 ∩ G.neighborFinset p.2)
    have hT_card : T.card = ∑ Q ∈ HQ, c4Q Q := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun Q _ => by
        rw [Finset.card_sigma]
        exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_product, sq]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn
      (fun x : (Q : Fin (k - 4) → Fin n) × ((p : Fin n × Fin n) × (Fin n × Fin n)) =>
        fun i : Fin k =>
          if h0 : i.val = 0 then x.2.1.1
          else if h1 : i.val = 1 then x.2.1.2
          else if h2 : i.val = 2 then x.2.2.1
          else if h3 : i.val = 3 then x.2.2.2
          else x.1 ⟨i.val - 4, by omega⟩)
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hQ, hxs⟩
        rcases Finset.mem_sigma.mp hxs with ⟨hp, hpair⟩
        rcases Finset.mem_product.mp hp with ⟨hp1Q, hp2Q⟩
        rcases Finset.mem_product.mp hpair with ⟨hv1, hv3⟩
        have hQa := (Finset.mem_filter.mp hQ).2
        have hQ_p1 := (Finset.mem_filter.mp hp1Q).2
        have hQ_p2 := (Finset.mem_filter.mp hp2Q).2
        rcases Finset.mem_inter.mp hv1 with ⟨hv1', h_p2_v1⟩
        rcases Finset.mem_inter.mp hv1' with ⟨hv1Q, h_p1_v1⟩
        rcases Finset.mem_inter.mp hv3 with ⟨hv3', h_p2_v3⟩
        rcases Finset.mem_inter.mp hv3' with ⟨hv3Q, h_p1_v3⟩
        have hQ_v1 := (Finset.mem_filter.mp hv1Q).2
        have hQ_v3 := (Finset.mem_filter.mp hv3Q).2
        rw [SimpleGraph.mem_neighborFinset] at h_p1_v1 h_p2_v1 h_p1_v3 h_p2_v3
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b ⟨⟨hab, hne01⟩, hne23⟩ => ?_⟩
        have hab_v : a.val ≠ b.val := Fin.val_ne_of_ne hab
        have hne01_v : ¬ ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0)) := by
          intro h; apply hne01; apply Sym2.eq_iff.mpr
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
          · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
        have hne23_v : ¬ ((a.val = 2 ∧ b.val = 3) ∨ (a.val = 3 ∧ b.val = 2)) := by
          intro h; apply hne23; apply Sym2.eq_iff.mpr
          rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact Or.inl ⟨Fin.ext ha, Fin.ext hb⟩
          · exact Or.inr ⟨Fin.ext ha, Fin.ext hb⟩
        dsimp only
        split_ifs with ha0 hb1 ha1 hb2 hb3 ha2 hb0 ha3 hb0' hb1' hb2' hb3' <;>
          first
          | (exfalso; omega)
          | exact h_p1_v1 | exact h_p1_v1.symm
          | exact h_p1_v3 | exact h_p1_v3.symm
          | exact h_p2_v1 | exact h_p2_v1.symm
          | exact h_p2_v3 | exact h_p2_v3.symm
          | exact hQ_p1 _ | exact (hQ_p1 _).symm
          | exact hQ_p2 _ | exact (hQ_p2 _).symm
          | exact hQ_v1 _ | exact (hQ_v1 _).symm
          | exact hQ_v3 _ | exact (hQ_v3 _).symm
          | exact hQa _ _ (by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega))
      (fun x₁ _ x₂ _ heq => by
        rcases x₁ with ⟨Q1, ⟨⟨p11, p12⟩, ⟨v11, v13⟩⟩⟩
        rcases x₂ with ⟨Q2, ⟨⟨p21, p22⟩, ⟨v21, v23⟩⟩⟩
        have h0 : p11 = p21 := by simpa using congrFun heq ⟨0, by omega⟩
        have h1 : p12 = p22 := by simpa using congrFun heq ⟨1, by omega⟩
        have h2 : v11 = v21 := by simpa using congrFun heq ⟨2, by omega⟩
        have h3 : v13 = v23 := by simpa using congrFun heq ⟨3, by omega⟩
        have hQ : Q1 = Q2 := by
          funext j
          have := congrFun heq ⟨j.val + 4, by omega⟩
          simpa [show j.val + 4 ≠ 0 by omega, show j.val + 4 ≠ 1 by omega,
                 show j.val + 4 ≠ 2 by omega, show j.val + 4 ≠ 3 by omega] using this
        subst hQ; subst h0; subst h1; subst h2; subst h3; rfl)
  calc D_min ^ 3 * (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) G).card
      ≤ D_min ^ 3 * ∑ Q ∈ HQ, eQ Q := Nat.mul_le_mul_left _ hsum_eQ
    _ = ∑ Q ∈ HQ, D_min ^ 3 * eQ Q := by rw [Finset.mul_sum]
    _ ≤ ∑ Q ∈ HQ, d * c4Q Q := Finset.sum_le_sum fun Q _ => hpt Q
    _ = d * ∑ Q ∈ HQ, c4Q Q := by rw [← Finset.mul_sum]
    _ ≤ d * _ := Nat.mul_le_mul_left _ hsum_c4Q

/-- Per-pair completion cap for `K_k - {01, 23}` (`k ≥ 5`): at most `hom(K_{k-2}, G_W) * t^2`. -/
theorem card_rainCompletions2_Kk_le {n m t k : ℕ} (hk : 5 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (α β : Fin m) :
    (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β).card ≤
      (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) (colorSubgraph c W_set)).card * t ^ 2 := by
  let T := (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) (colorSubgraph c W_set)).sigma fun g =>
    c.colorNeighbors (g ⟨0, by omega⟩) α ×ˢ c.colorNeighbors (g ⟨1, by omega⟩) β
  have hT_card : T.card = (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) (colorSubgraph c W_set)).card * t ^ 2 := by
    rw [Finset.card_sigma]
    have hfib : ∀ g : Fin (k - 2) → Fin n,
        (c.colorNeighbors (g ⟨0, by omega⟩) α ×ˢ c.colorNeighbors (g ⟨1, by omega⟩) β).card = t ^ 2 :=
      fun g => by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq]
    simp [hfib]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn
    (fun f => ⟨fun j : Fin (k - 2) =>
      if hj0 : j.val = 0 then f ⟨0, by omega⟩
      else if hj1 : j.val = 1 then f ⟨2, by omega⟩
      else f ⟨j.val + 2, by omega⟩, (f ⟨1, by omega⟩, f ⟨3, by omega⟩)⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hα, hβ, hW, _⟩
      let g : Fin (k - 2) → Fin n := fun j =>
        if j.val = 0 then f ⟨0, by omega⟩
        else if j.val = 1 then f ⟨2, by omega⟩
        else f ⟨j.val + 2, by omega⟩
      have hidx_ne : ∀ i j : Fin (k - 2), i ≠ j →
          let idx (x : Fin (k - 2)) : Fin k :=
            if x.val = 0 then ⟨0, by omega⟩ else if x.val = 1 then ⟨2, by omega⟩ else ⟨x.val + 2, by omega⟩
          s(idx i, idx j) ≠ s(⟨0, by omega⟩, ⟨1, by omega⟩) ∧
          s(idx i, idx j) ≠ s(⟨2, by omega⟩, ⟨3, by omega⟩) ∧
          idx i ≠ idx j := by
        intro i j hij
        have hiv : i.val ≠ j.val := Fin.val_ne_of_ne hij
        have hval : ∀ x : Fin (k - 2),
            (if x.val = 0 then (⟨0, by omega⟩ : Fin k) else if x.val = 1 then ⟨2, by omega⟩ else ⟨x.val + 2, by omega⟩).val =
            if x.val = 0 then 0 else if x.val = 1 then 2 else x.val + 2 := by
          intro x; split_ifs <;> rfl
        refine ⟨?_, ?_, ?_⟩
        · intro h; rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · have hv := congrArg Fin.val hb; rw [hval] at hv; dsimp only at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val ha; rw [hval] at hv; dsimp only at hv; split_ifs at hv <;> omega
        · intro h; rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · have hv := congrArg Fin.val hb; rw [hval] at hv; dsimp only at hv; split_ifs at hv <;> omega
          · have hv := congrArg Fin.val ha; rw [hval] at hv; dsimp only at hv; split_ifs at hv <;> omega
        · intro h; have hv := congrArg Fin.val h; rw [hval, hval] at hv; split_ifs at hv <;> omega
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩,
        Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · rcases hidx_ne i j hij with ⟨hne01, hne23, hne⟩
        change (colorSubgraph c W_set).Adj (g i) (g j)
        have heq_g : ∀ x : Fin (k - 2), g x = f (if x.val = 0 then ⟨0, by omega⟩ else if x.val = 1 then ⟨2, by omega⟩ else ⟨x.val + 2, by omega⟩) := by
          intro x; dsimp only [g]; split_ifs <;> rfl
        rw [heq_g i, heq_g j]
        exact ⟨hinj.ne hne, hW _ _ ⟨⟨hne, hne01⟩, hne23⟩⟩
      · change f ⟨1, by omega⟩ ∈ c.colorNeighbors (g ⟨0, by omega⟩) α
        exact c.mem_colorNeighbors.mpr ⟨hinj.ne (show (⟨1, by omega⟩ : Fin k) ≠ ⟨0, by omega⟩ by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega), hα⟩
      · change f ⟨3, by omega⟩ ∈ c.colorNeighbors (g ⟨1, by omega⟩) β
        exact c.mem_colorNeighbors.mpr ⟨hinj.ne (show (⟨3, by omega⟩ : Fin k) ≠ ⟨2, by omega⟩ by intro h; have hv := congrArg Fin.val h; dsimp only at hv; omega), hβ⟩)
    (fun f₁ _ f₂ _ heq => by
      have hg : _ = _ := congrArg Sigma.fst heq
      have hp : (f₁ ⟨1, by omega⟩, f₁ ⟨3, by omega⟩) = (f₂ ⟨1, by omega⟩, f₂ ⟨3, by omega⟩) :=
        eq_of_heq (Sigma.mk.inj heq).2
      funext i
      by_cases h0 : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this]; simpa using congrFun hg ⟨0, by omega⟩
      · by_cases h1 : i.val = 1
        · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this]; exact congrArg Prod.fst hp
        · by_cases h2 : i.val = 2
          · have : i = ⟨2, by omega⟩ := Fin.ext h2; rw [this]; simpa using congrFun hg ⟨1, by omega⟩
          · by_cases h3 : i.val = 3
            · have : i = ⟨3, by omega⟩ := Fin.ext h3; rw [this]; exact congrArg Prod.snd hp
            · have := congrFun hg ⟨i.val - 2, by omega⟩
              simpa [show i.val - 2 ≠ 0 by omega, show i.val - 2 ≠ 1 by omega,
                     show i.val - 2 + 2 = i.val by omega] using this)

/-! ### Section 4: 2-Edge Augmenting Hierarchy & Sound Depth-`L` Unwinding Lemma -/

private lemma card_edgeColorSet_top {n m t k : ℕ} (c : BalancedColoring n m t)
    (f : Fin k ↪ Fin n)
    (hrain : ∀ x₁ y₁ x₂ y₂ : Fin k, (⊤ : SimpleGraph (Fin k)).Adj x₁ y₁ →
      (⊤ : SimpleGraph (Fin k)).Adj x₂ y₂ →
      c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂)) :
    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) f).card = k.choose 2 := by
  have h1 := card_edgeColorSet_eq c (⊤ : SimpleGraph (Fin k)) f hrain
  rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at h1

private lemma mem_edgeColorSet_top_iff {n m t k : ℕ} (c : BalancedColoring n m t)
    (f : Fin k ↪ Fin n) (col : Fin m) :
    col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) f ↔
      ∃ x y : Fin k, x ≠ y ∧ c.color (f x) (f y) = col := by
  unfold edgeColorSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    exact ⟨x, y, SimpleGraph.mem_edgeFinset.mp hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy, rfl⟩

/-- Avoiding `V_forb` and `C_forb` inside `RainCompletions` (1-edge). -/
private lemma exists_rc1_avoiding {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (β : Fin m)
    (V_forb : Finset (Fin n)) (C_forb : Finset (Fin m))
    (hcard : V_forb.card * (k * n ^ (k - 2) * t) +
      C_forb.card * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) <
      (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β).card) :
    ∃ emb : Fin k ↪ Fin n,
      (emb : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β ∧
      Disjoint (Finset.univ.image emb) V_forb ∧
      Disjoint ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb).erase β) C_forb := by
  let F : SimpleGraph (Fin k) := ⊤
  let u₀ : Fin k := ⟨0, by omega⟩
  let w₀ : Fin k := ⟨1, by omega⟩
  have huw : F.Adj u₀ w₀ := by intro h; have hv := congrArg Fin.val h; dsimp [u₀, w₀] at hv; omega
  let RC := RainCompletions c F u₀ w₀ W_set β
  let badV := V_forb.biUnion fun z => RC.filter fun f => ∃ x : Fin k, f x = z
  let badC := C_forb.biUnion fun γ => RC.filter fun f =>
    ∃ x y : Fin k, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = γ
  have hbadV : badV.card ≤ V_forb.card * (k * n ^ (k - 2) * t) := by
    calc badV.card ≤ ∑ z ∈ V_forb, (RC.filter fun f => ∃ x : Fin k, f x = z).card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ V_forb, (k * n ^ (k - 2) * t) :=
          Finset.sum_le_sum fun z _ => card_rc1_hit_vertex_le c F huw W_set β z
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hbadC : badC.card ≤ C_forb.card * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) := by
    have he : F.edgeFinset.card = k.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    calc badC.card ≤ ∑ γ ∈ C_forb, _ := Finset.card_biUnion_le
      _ ≤ ∑ _γ ∈ C_forb, ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) :=
          Finset.sum_le_sum fun γ _ => he ▸ card_rc1_hit_color_le c F huw W_set β γ
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hne : (RC \ (badV ∪ badC)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : RC ⊆ badV ∪ badC := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le badV badC)
    change (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β).card ≤
      badV.card + badC.card at hle
    omega
  rcases hne with ⟨f, hf⟩
  rcases Finset.mem_sdiff.mp hf with ⟨hfRC, hfnot⟩
  have hnotV : f ∉ badV := fun h => hfnot (Finset.mem_union_left _ h)
  have hnotC : f ∉ badC := fun h => hfnot (Finset.mem_union_right _ h)
  rcases (Finset.mem_filter.mp hfRC).2 with ⟨hinj, hβ, _, _⟩
  refine ⟨⟨f, hinj⟩, hfRC, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    exact hnotV (Finset.mem_biUnion.mpr ⟨f x, hz2, Finset.mem_filter.mpr ⟨hfRC, x, rfl⟩⟩)
  · rw [Finset.disjoint_left]; intro γ hγ1 hγ2
    rcases Finset.mem_erase.mp hγ1 with ⟨hγne, hγmem⟩
    rcases (mem_edgeColorSet_top_iff c ⟨f, hinj⟩ γ).mp hγmem with ⟨x, y, hxy, hcol⟩
    have hne_e : s(x, y) ≠ s(u₀, w₀) := by
      intro heq; apply hγne
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol.symm.trans hβ
      · exact hcol.symm.trans ((c.symm _ _).trans hβ)
    exact hnotC (Finset.mem_biUnion.mpr ⟨γ, hγ2, Finset.mem_filter.mpr ⟨hfRC, x, y, ⟨hxy, hne_e⟩, hcol⟩⟩)

/-- Avoiding `V_forb` and `C_forb` inside `RainCompletions2` (2-edge). -/
private lemma exists_rc2_avoiding {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (α β : Fin m)
    (V_forb : Finset (Fin n)) (C_forb : Finset (Fin m))
    (hcard : V_forb.card * (k * n ^ (k - 3) * t ^ 2) +
      C_forb.card * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) <
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β).card) :
    ∃ emb : Fin k ↪ Fin n,
      (emb : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β ∧
      Disjoint (Finset.univ.image emb) V_forb ∧
      Disjoint (((edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb).erase α).erase β) C_forb := by
  let F : SimpleGraph (Fin k) := ⊤
  let u₀ : Fin k := ⟨0, by omega⟩; let w₀ : Fin k := ⟨1, by omega⟩
  let u₁ : Fin k := ⟨2, by omega⟩; let w₁ : Fin k := ⟨3, by omega⟩
  have hdisj : [u₀, w₀, u₁, w₁].Nodup := by
    simp [u₀, w₀, u₁, w₁, Fin.ext_iff]
  have h0 : F.Adj u₀ w₀ := by intro h; have hv := congrArg Fin.val h; dsimp [u₀, w₀] at hv; omega
  have h1 : F.Adj u₁ w₁ := by intro h; have hv := congrArg Fin.val h; dsimp [u₁, w₁] at hv; omega
  let RC := RainCompletions2 c F u₀ w₀ u₁ w₁ W_set α β
  let badV := V_forb.biUnion fun z => RC.filter fun f => ∃ x : Fin k, f x = z
  let badC := C_forb.biUnion fun γ => RC.filter fun f =>
    ∃ x y : Fin k, (deleteTwoEdges F u₀ w₀ u₁ w₁).Adj x y ∧ c.color (f x) (f y) = γ
  have hbadV : badV.card ≤ V_forb.card * (k * n ^ (k - 3) * t ^ 2) := by
    calc badV.card ≤ ∑ z ∈ V_forb, _ := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ V_forb, (k * n ^ (k - 3) * t ^ 2) :=
          Finset.sum_le_sum fun z _ => card_rainCompletions2_hit_vertex_le c F hdisj W_set α β z
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hbadC : badC.card ≤ C_forb.card * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) := by
    have he : F.edgeFinset.card = k.choose 2 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    calc badC.card ≤ ∑ γ ∈ C_forb, _ := Finset.card_biUnion_le
      _ ≤ ∑ _γ ∈ C_forb, ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) :=
          Finset.sum_le_sum fun γ _ => he ▸ card_rainCompletions2_hit_color_le c F hdisj h0 h1 W_set α β γ
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  have hne : (RC \ (badV ∪ badC)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : RC ⊆ badV ∪ badC := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le badV badC)
    change (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β).card ≤
      badV.card + badC.card at hle
    omega
  rcases hne with ⟨f, hf⟩
  rcases Finset.mem_sdiff.mp hf with ⟨hfRC, hfnot⟩
  have hnotV : f ∉ badV := fun h => hfnot (Finset.mem_union_left _ h)
  have hnotC : f ∉ badC := fun h => hfnot (Finset.mem_union_right _ h)
  rcases (Finset.mem_filter.mp hfRC).2 with ⟨hinj, hα, hβ, _, _⟩
  refine ⟨⟨f, hinj⟩, hfRC, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨x, _, rfl⟩
    exact hnotV (Finset.mem_biUnion.mpr ⟨f x, hz2, Finset.mem_filter.mpr ⟨hfRC, x, rfl⟩⟩)
  · rw [Finset.disjoint_left]; intro γ hγ1 hγ2
    rcases Finset.mem_erase.mp hγ1 with ⟨hγneβ, hγ1'⟩
    rcases Finset.mem_erase.mp hγ1' with ⟨hγneα, hγmem⟩
    rcases (mem_edgeColorSet_top_iff c ⟨f, hinj⟩ γ).mp hγmem with ⟨x, y, hxy, hcol⟩
    have hne0 : s(x, y) ≠ s(u₀, w₀) := by
      intro heq; apply hγneα
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol.symm.trans hα
      · exact hcol.symm.trans ((c.symm _ _).trans hα)
    have hne1 : s(x, y) ≠ s(u₁, w₁) := by
      intro heq; apply hγneβ
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hcol.symm.trans hβ
      · exact hcol.symm.trans ((c.symm _ _).trans hβ)
    exact hnotC (Finset.mem_biUnion.mpr ⟨γ, hγ2, Finset.mem_filter.mpr ⟨hfRC, x, y, ⟨⟨hxy, hne0⟩, hne1⟩, hcol⟩⟩)

/-- Every color used by a 1-edge completion is either `β` or lies in `W_set`. -/
private lemma rc1_color_cases {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (β : Fin m) (emb : Fin k ↪ Fin n)
    (hemb : (emb : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β)
    {col : Fin m} (hcol : col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb) :
    col = β ∨ col ∈ W_set := by
  rcases (Finset.mem_filter.mp hemb).2 with ⟨_, hβ, hW, _⟩
  rcases (mem_edgeColorSet_top_iff c emb col).mp hcol with ⟨x, y, hxy, hcy⟩
  by_cases he : s(x, y) = s((⟨0, by omega⟩ : Fin k), ⟨1, by omega⟩)
  · left; rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at hcy; exact hcy.symm.trans hβ
    · rw [hx, hy] at hcy; exact hcy.symm.trans ((c.symm _ _).trans hβ)
  · right; exact hcy ▸ hW x y ⟨hxy, he⟩

/-- Every color used by a 2-edge completion is `α`, `β`, or lies in `W_set`. -/
private lemma rc2_color_cases {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (α β : Fin m) (emb : Fin k ↪ Fin n)
    (hemb : (emb : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β)
    {col : Fin m} (hcol : col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb) :
    col = α ∨ col = β ∨ col ∈ W_set := by
  rcases (Finset.mem_filter.mp hemb).2 with ⟨_, hα, hβ, hW, _⟩
  rcases (mem_edgeColorSet_top_iff c emb col).mp hcol with ⟨x, y, hxy, hcy⟩
  by_cases he0 : s(x, y) = s((⟨0, by omega⟩ : Fin k), ⟨1, by omega⟩)
  · left; rcases Sym2.eq_iff.mp he0 with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [hx, hy] at hcy; exact hcy.symm.trans hα
    · rw [hx, hy] at hcy; exact hcy.symm.trans ((c.symm _ _).trans hα)
  · by_cases he1 : s(x, y) = s((⟨2, by omega⟩ : Fin k), ⟨3, by omega⟩)
    · right; left; rcases Sym2.eq_iff.mp he1 with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy] at hcy; exact hcy.symm.trans hβ
      · rw [hx, hy] at hcy; exact hcy.symm.trans ((c.symm _ _).trans hβ)
    · right; right; exact hcy ▸ hW x y ⟨⟨hxy, he0⟩, he1⟩

private lemma card_rc1_inter_W_le {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (β : Fin m) (emb : Fin k ↪ Fin n)
    (hβ_nW : β ∉ W_set)
    (hemb : (emb : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β) :
    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ∩ W_set).card ≤ k.choose 2 - 1 := by
  rcases (Finset.mem_filter.mp hemb).2 with ⟨_, hβ, _, hrain⟩
  have hβ_in : β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb :=
    (mem_edgeColorSet_top_iff c emb β).mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by intro h; have := congrArg Fin.val h; dsimp at this; omega, hβ⟩
  have hsub : edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ∩ W_set ⊆
      (edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb).erase β := fun x hx =>
    Finset.mem_erase.mpr ⟨fun he => hβ_nW (by rw [← he]; exact (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_erase_of_mem hβ_in, card_edgeColorSet_top c emb hrain])

private lemma card_rc2_inter_W_le {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (α β : Fin m) (emb : Fin k ↪ Fin n)
    (hab : α ≠ β) (hα_nW : α ∉ W_set) (hβ_nW : β ∉ W_set)
    (hemb : (emb : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β) :
    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ∩ W_set).card ≤ k.choose 2 - 2 := by
  rcases (Finset.mem_filter.mp hemb).2 with ⟨_, hα, hβ, _, hrain⟩
  have hα_in : α ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb :=
    (mem_edgeColorSet_top_iff c emb α).mpr ⟨⟨0, by omega⟩, ⟨1, by omega⟩,
      by intro h; have := congrArg Fin.val h; dsimp at this; omega, hα⟩
  have hβ_in : β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb :=
    (mem_edgeColorSet_top_iff c emb β).mpr ⟨⟨2, by omega⟩, ⟨3, by omega⟩,
      by intro h; have := congrArg Fin.val h; dsimp at this; omega, hβ⟩
  have hsub : edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ∩ W_set ⊆
      ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb).erase α).erase β := fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => hβ_nW (h ▸ (Finset.mem_inter.mp hx).2),
      Finset.mem_erase.mpr ⟨fun h => hα_nW (h ▸ (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩⟩
  exact (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hβ_in⟩),
        Finset.card_erase_of_mem hα_in, card_edgeColorSet_top c emb hrain]; omega)

/-- Clean color-disjointness for a matched pair of 2-edge completions `(α, β)` and `(α', β')`. -/
private lemma rc2_pair_color_disjoint {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (W_set U1 U2 : Finset (Fin m)) (α β α' β' : Fin m)
    (h12 : Disjoint U1 U2) (hW1 : Disjoint W_set U1) (hW2 : Disjoint W_set U2)
    (hα : α ∈ U1) (hα' : α' ∈ U1) (hβ : β ∈ U2) (hβ' : β' ∈ U2)
    (hαne : α ≠ α') (hβne : β ≠ β')
    (e1 e2 : Fin k ↪ Fin n)
    (he1 : (e1 : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α β)
    (he2 : (e2 : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W_set α' β')
    (hdW : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e1 ∩ W_set)
                    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e2 ∩ W_set)) :
    Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e1)
             (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e2) := by
  rw [Finset.disjoint_left]; intro col hc1 hc2
  rcases rc2_color_cases hk c W_set α β e1 he1 hc1 with rfl | rfl | h1W <;>
  rcases rc2_color_cases hk c W_set α' β' e2 he2 hc2 with heq | heq | h2W
  · exact hαne heq
  · exact Finset.disjoint_left.mp h12 hα (heq ▸ hβ')
  · exact Finset.disjoint_left.mp hW1 h2W hα
  · exact Finset.disjoint_left.mp h12 (heq ▸ hα') hβ
  · exact hβne heq
  · exact Finset.disjoint_left.mp hW2 h2W hβ
  · exact Finset.disjoint_left.mp hW1 h1W (heq ▸ hα')
  · exact Finset.disjoint_left.mp hW2 h1W (heq ▸ hβ')
  · exact Finset.disjoint_left.mp hdW (Finset.mem_inter.mpr ⟨hc1, h1W⟩) (Finset.mem_inter.mpr ⟨hc2, h2W⟩)

/-- **Sound unwinding invariant** for a 2-edge augmenting hierarchy above base packing `P`. -/
private def CanUnwind2 {n m t k s : ℕ} (c : BalancedColoring n m t)
    (P : Fin s → (Fin k ↪ Fin n)) (B_act : Finset (Fin s)) (W : Finset (Fin m))
    (q Q_V : ℕ) : Prop :=
  ∀ (C_req : Finset (Fin m)) (V_forb : Finset (Fin n)),
    C_req ⊆ W → C_req.card ≤ q → V_forb.card ≤ Q_V →
    ∃ P' : Fin s → (Fin k ↪ Fin n),
      IsValidPacking c (⊤ : SimpleGraph (Fin k)) P' ∧
      (∀ i : Fin s, i ∉ B_act → P' i = P i) ∧
      (∀ i ∈ B_act,
        (P' i = P i ∨ Disjoint (Finset.univ.image (P' i)) V_forb) ∧
        edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P' i) ⊆
          W ∪ B_act.biUnion (fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P j))) ∧
      (∀ col ∈ C_req, ∀ i : Fin s, col ∉ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P' i))

private lemma CanUnwind2.mono {n m t k s q q' QV QV' : ℕ} {c : BalancedColoring n m t}
    {P : Fin s → (Fin k ↪ Fin n)} {B_act : Finset (Fin s)} {W : Finset (Fin m)}
    (h : CanUnwind2 c P B_act W q QV) (hq : q' ≤ q) (hV : QV' ≤ QV) :
    CanUnwind2 c P B_act W q' QV' :=
  fun C_req V_forb hsub hc hv => h C_req V_forb hsub (hc.trans hq) (hv.trans hV)

/-- One-step 2-edge augmentation state above a fixed valid packing `P` of `s` copies of `K_k`. -/
private structure Aug2State {n m t k s : ℕ} (c : BalancedColoring n m t)
    (P : Fin s → (Fin k ↪ Fin n)) (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (T₁ T₂ q_cur QV_cur : ℕ) where
  W : Finset (Fin m)
  B_act : Finset (Fin s)
  S_cum : ℕ
  A_cum : ℕ
  hW0_sub : unusedColors c (⊤ : SimpleGraph (Fin k)) P ⊆ W
  hW_card : W.card = (unusedColors c (⊤ : SimpleGraph (Fin k)) P).card +
    (k.choose 2 - 1) * S_cum + (k.choose 2 - 2) * A_cum
  hSA_eq : S_cum + A_cum = B_act.card
  hW_sub : W ⊆ unusedColors c (⊤ : SimpleGraph (Fin k)) P ∪
    B_act.biUnion (fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P j))
  hW_disj_free : ∀ i : Fin s, i ∉ B_act →
    Disjoint W (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i))
  hunwind : CanUnwind2 c P B_act W q_cur QV_cur

/-- Relation `Rel2`: pair `(i, j)` of blocks has two vertex-disjoint heavy color pairs in `st.W`. -/
private def Rel2 {n m t k s : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (P : Fin s → (Fin k ↪ Fin n)) (W : Finset (Fin m)) (T₂ : ℕ) (i j : Fin s) : Prop :=
  let U (x : Fin s) := edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P x)
  ∃ α ∈ U i, ∃ β ∈ U j, ∃ α' ∈ U i, ∃ β' ∈ U j,
    α ≠ α' ∧ β ≠ β' ∧
    T₂ < (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β).card ∧
    T₂ < (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β').card

private lemma Rel2_symm {n m t k s : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t)
    (P : Fin s → (Fin k ↪ Fin n)) (W : Finset (Fin m)) (T₂ : ℕ) (i j : Fin s)
    (h : Rel2 hk c P W T₂ i j) : Rel2 hk c P W T₂ j i := by
  rcases h with ⟨α, hα, β, hβ, α', hα', β', hβ', hαne, hβne, h1, h2⟩
  refine ⟨β, hβ, α, hα, β', hβ', α', hα', hβne, hαne, ?_, ?_⟩
  · rwa [card_rainCompletions2_top_symm hk c W β α]
  · rwa [card_rainCompletions2_top_symm hk c W β' α']

/-- Helper: greedily pick vertex- and `W`-color-disjoint 1-edge replacements for `S_hit`. -/
private lemma pick_S_replacements {n m t k s T₁ q Q_V : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (W : Finset (Fin m)) (B_act S_hit : Finset (Fin s))
    (hW_disj : ∀ i : Fin s, i ∉ B_act → Disjoint W (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i)))
    (lockS : Fin s → Finset (Fin m))
    (hS_spec : ∀ i ∈ S_hit, i ∉ B_act ∧
      ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i),
        lockS i = {β} ∧
        T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W β).card)
    (C_req : Finset (Fin m)) (V_forb : Finset (Fin n))
    (hC_card : C_req.card ≤ q) (hV_card : V_forb.card ≤ Q_V) (hS_le_q : S_hit.card ≤ q)
    (hT₁ : (s * k + Q_V + 2 * k * q) * (k * n ^ (k - 2) * t) +
      (2 * k.choose 2 * q) * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) ≤ T₁) :
    ∃ fS : Fin s → (Fin k ↪ Fin n),
      (∀ i ∈ S_hit,
        (∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i), lockS i = {β} ∧
          (fS i : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k))
            ⟨0, by omega⟩ ⟨1, by omega⟩ W β) ∧
        Disjoint (Finset.univ.image (fS i)) (packVerts P ∪ V_forb) ∧
        Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W) (C_req ∩ W)) ∧
      (∀ i ∈ S_hit, ∀ j ∈ S_hit, i ≠ j →
        Disjoint (Finset.univ.image (fS i)) (Finset.univ.image (fS j)) ∧
        Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W)
                 (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS j) ∩ W)) := by
  have hV_base_le : (packVerts P ∪ V_forb).card ≤ s * k + Q_V := by
    have hpv : (packVerts P).card ≤ s * k := by
      unfold packVerts
      calc _ ≤ ∑ i : Fin s, (Finset.univ.image (P i)).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin s, k := Finset.sum_congr rfl fun i _ => by
            rw [Finset.card_image_of_injective _ (P i).injective, Finset.card_univ, Fintype.card_fin]
        _ = s * k := by simp [Finset.sum_const, smul_eq_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hpv hV_card)
  have hind : ∀ S' : Finset (Fin s), S' ⊆ S_hit →
      ∃ fS : Fin s → (Fin k ↪ Fin n),
        (∀ i ∈ S',
          (∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i), lockS i = {β} ∧
            (fS i : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k))
              ⟨0, by omega⟩ ⟨1, by omega⟩ W β) ∧
          Disjoint (Finset.univ.image (fS i)) (packVerts P ∪ V_forb) ∧
          Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W) (C_req ∩ W)) ∧
        (∀ i ∈ S', ∀ j ∈ S', i ≠ j →
          Disjoint (Finset.univ.image (fS i)) (Finset.univ.image (fS j)) ∧
          Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W)
                   (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS j) ∩ W)) := by
    intro S' hS'
    induction S' using Finset.induction with
    | empty => exact ⟨P, by simp, by simp⟩
    | @insert a S'' ha ih =>
      rcases ih ((Finset.subset_insert a S'').trans hS') with ⟨fS'', h1'', h2''⟩
      rcases hS_spec a (hS' (Finset.mem_insert_self a S'')) with ⟨ha_out, β, hβU, hlock, hβ_big⟩
      have hβ_nW : β ∉ W := fun hW => Finset.disjoint_left.mp (hW_disj a ha_out) hW hβU
      let V_used := (packVerts P ∪ V_forb) ∪ S''.biUnion (fun j => Finset.univ.image (fS'' j))
      let C_used := (C_req ∩ W) ∪ S''.biUnion (fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS'' j) ∩ W)
      have hS''_lt : S''.card < q := by
        have hle := Finset.card_le_card hS'; rw [Finset.card_insert_of_notMem ha] at hle; omega
      have hV_used_le : V_used.card ≤ s * k + Q_V + 2 * k * q := by
        have hbu : (S''.biUnion fun j => Finset.univ.image (fS'' j)).card ≤ S''.card * k := by
          calc _ ≤ ∑ j ∈ S'', (Finset.univ.image (fS'' j)).card := Finset.card_biUnion_le
            _ = ∑ _j ∈ S'', k := Finset.sum_congr rfl fun j _ => by
                rw [Finset.card_image_of_injective _ (fS'' j).injective, Finset.card_univ, Fintype.card_fin]
            _ = S''.card * k := by simp [Finset.sum_const, smul_eq_mul]
        have := (Finset.card_union_le _ _).trans (Nat.add_le_add hV_base_le hbu)
        nlinarith
      have hC_used_le : C_used.card ≤ 2 * k.choose 2 * q := by
        have hbu : (S''.biUnion fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS'' j) ∩ W).card ≤
            S''.card * (k.choose 2 - 1) := by
          calc _ ≤ ∑ j ∈ S'', (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS'' j) ∩ W).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _j ∈ S'', (k.choose 2 - 1) := Finset.sum_le_sum fun j hj => by
                rcases (h1'' j hj).1 with ⟨βj, hβjU, _, hjRC⟩
                have hj_out := (hS_spec j ((Finset.subset_insert a S'').trans hS' hj)).1
                exact card_rc1_inter_W_le hk c W βj (fS'' j)
                  (fun hW => Finset.disjoint_left.mp (hW_disj j hj_out) hW hβjU) hjRC
            _ = S''.card * (k.choose 2 - 1) := by simp [Finset.sum_const, smul_eq_mul]
        have he6 : 6 ≤ k.choose 2 := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk
        have hcr : (C_req ∩ W).card ≤ q := (Finset.card_le_card Finset.inter_subset_left).trans hC_card
        have hu := (Finset.card_union_le _ _).trans (Nat.add_le_add hcr hbu)
        calc C_used.card ≤ q + S''.card * (k.choose 2 - 1) := hu
          _ ≤ q + q * k.choose 2 := Nat.add_le_add_left
              (Nat.mul_le_mul (by omega) (Nat.sub_le _ _)) q
          _ ≤ 2 * k.choose 2 * q := by nlinarith
      have hlt : V_used.card * (k * n ^ (k - 2) * t) +
          C_used.card * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) <
          (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W β).card :=
        lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul_right _ hV_used_le) (Nat.mul_le_mul_right _ hC_used_le))
          (lt_of_le_of_lt hT₁ hβ_big)
      rcases exists_rc1_avoiding hk c W β V_used C_used hlt with ⟨emb, hemb, hdjV, hdjC⟩
      have hdjC_full : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ∩ W) C_used :=
        hdjC.mono_left fun x hx => Finset.mem_erase.mpr
          ⟨fun he => hβ_nW (by rw [← he]; exact (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩
      let fS := fun i => if i = a then emb else fS'' i
      refine ⟨fS, ?_, ?_⟩
      · intro i hi; rcases Finset.mem_insert.mp hi with hieq | hi''
        · subst hieq
          exact ⟨⟨β, hβU, hlock, by simpa [fS] using hemb⟩,
            by simpa [fS] using hdjV.mono_right Finset.subset_union_left,
            by simpa [fS] using hdjC_full.mono_right Finset.subset_union_left⟩
        · have hia : i ≠ a := fun h => ha (h ▸ hi'')
          simpa [fS, hia] using h1'' i hi''
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with hieq | hi'' <;>
        rcases Finset.mem_insert.mp hj with hjeq | hj''
        · exact (hij (hieq.trans hjeq.symm)).elim
        · have hja : j ≠ a := fun h => ha (h ▸ hj'')
          rw [show fS i = emb by simp [fS, hieq], show fS j = fS'' j by simp [fS, hja]]
          exact ⟨hdjV.mono_right ((Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (fS'' x)) hj'').trans Finset.subset_union_right),
                 hdjC_full.mono_right ((Finset.subset_biUnion_of_mem (fun x => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS'' x) ∩ W) hj'').trans Finset.subset_union_right)⟩
        · have hia : i ≠ a := fun h => ha (h ▸ hi'')
          rw [show fS i = fS'' i by simp [fS, hia], show fS j = emb by simp [fS, hjeq]]
          exact ⟨(hdjV.mono_right ((Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (fS'' x)) hi'').trans Finset.subset_union_right)).symm,
                 (hdjC_full.mono_right ((Finset.subset_biUnion_of_mem (fun x => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS'' x) ∩ W) hi'').trans Finset.subset_union_right)).symm⟩
        · have hia : i ≠ a := fun h => ha (h ▸ hi'')
          have hja : j ≠ a := fun h => ha (h ▸ hj'')
          simpa [fS, hia, hja] using h2'' i hi'' j hj'' hij
  exact hind S_hit Subset.rfl

/-- Helper: greedily pick vertex- and `W`-color-disjoint pairs of 2-edge replacements for `M_hit`. -/
private lemma pick_M_replacements {n m t k s T₂ q Q_V : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (W : Finset (Fin m)) (B_act : Finset (Fin s))
    (hW_disj : ∀ i : Fin s, i ∉ B_act → Disjoint W (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i)))
    (M_hit : Finset (Fin s × Fin s)) (lockM : (Fin s × Fin s) → Finset (Fin m))
    (hM_spec : ∀ p ∈ M_hit, p.1 ∉ B_act ∧ p.2 ∉ B_act ∧ p.1 ≠ p.2 ∧
      ∃ α ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
      ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
      ∃ α' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
      ∃ β' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
        α ≠ α' ∧ β ≠ β' ∧ lockM p = {α, β, α', β'} ∧
        T₂ < (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β).card ∧
        T₂ < (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β').card)
    (C_req : Finset (Fin m)) (V_forb VS : Finset (Fin n)) (CS : Finset (Fin m))
    (S_card : ℕ)
    (hC_card : C_req.card ≤ q) (hV_card : V_forb.card ≤ Q_V)
    (hVS_le : VS.card ≤ S_card * k) (hCS_le : CS.card ≤ S_card * (k.choose 2 - 1))
    (hSM_le : S_card + M_hit.card ≤ q)
    (hT₂ : (s * k + Q_V + 2 * k * q) * (k * n ^ (k - 3) * t ^ 2) +
      (2 * k.choose 2 * q) * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) ≤ T₂) :
    ∃ fM1 fM2 : (Fin s × Fin s) → (Fin k ↪ Fin n),
      (∀ p ∈ M_hit,
        (∃ α ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
         ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
         ∃ α' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
         ∃ β' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
          α ≠ α' ∧ β ≠ β' ∧ lockM p = {α, β, α', β'} ∧
          (fM1 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β ∧
          (fM2 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β') ∧
        Disjoint (Finset.univ.image (fM1 p)) (packVerts P ∪ V_forb ∪ VS) ∧
        Disjoint (Finset.univ.image (fM2 p)) (packVerts P ∪ V_forb ∪ VS) ∧
        Disjoint (Finset.univ.image (fM1 p)) (Finset.univ.image (fM2 p)) ∧
        Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ((C_req ∩ W) ∪ CS) ∧
        Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W) ((C_req ∩ W) ∪ CS) ∧
        Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W)
                 (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W)) ∧
      (∀ p ∈ M_hit, ∀ q' ∈ M_hit, p ≠ q' →
        Disjoint (Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p))
                 (Finset.univ.image (fM1 q') ∪ Finset.univ.image (fM2 q')) ∧
        Disjoint ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ∪
                  (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W))
                 ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 q') ∩ W) ∪
                  (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 q') ∩ W))) := by
  have he_ge6 : 6 ≤ k.choose 2 := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk
  have hV_base_le : (packVerts P ∪ V_forb).card ≤ s * k + Q_V := by
    have hpv : (packVerts P).card ≤ s * k := by
      unfold packVerts
      calc _ ≤ ∑ i : Fin s, (Finset.univ.image (P i)).card := Finset.card_biUnion_le
        _ = ∑ _i : Fin s, k := Finset.sum_congr rfl fun i _ => by
            rw [Finset.card_image_of_injective _ (P i).injective, Finset.card_univ, Fintype.card_fin]
        _ = s * k := by simp [Finset.sum_const, smul_eq_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hpv hV_card)
  have hind : ∀ M' : Finset (Fin s × Fin s), M' ⊆ M_hit →
      ∃ fM1 fM2 : (Fin s × Fin s) → (Fin k ↪ Fin n),
        (∀ p ∈ M',
          (∃ α ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
           ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
           ∃ α' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
           ∃ β' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
            α ≠ α' ∧ β ≠ β' ∧ lockM p = {α, β, α', β'} ∧
            (fM1 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β ∧
            (fM2 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
              ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β') ∧
          Disjoint (Finset.univ.image (fM1 p)) (packVerts P ∪ V_forb ∪ VS) ∧
          Disjoint (Finset.univ.image (fM2 p)) (packVerts P ∪ V_forb ∪ VS) ∧
          Disjoint (Finset.univ.image (fM1 p)) (Finset.univ.image (fM2 p)) ∧
          Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ((C_req ∩ W) ∪ CS) ∧
          Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W) ((C_req ∩ W) ∪ CS) ∧
          Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W)
                   (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W)) ∧
        (∀ p ∈ M', ∀ q' ∈ M', p ≠ q' →
          Disjoint (Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p))
                   (Finset.univ.image (fM1 q') ∪ Finset.univ.image (fM2 q')) ∧
          Disjoint ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ∪
                    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W))
                   ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 q') ∩ W) ∪
                    (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 q') ∩ W))) := by
    intro M' hM'
    induction M' using Finset.induction with
    | empty => exact ⟨fun p => P p.1, fun p => P p.2, by simp, by simp⟩
    | @insert p₀ M'' hp₀ ih =>
      rcases ih ((Finset.subset_insert p₀ M'').trans hM') with ⟨f1'', f2'', h1'', h2''⟩
      rcases hM_spec p₀ (hM' (Finset.mem_insert_self p₀ M'')) with
        ⟨hp1_out, hp2_out, hp_ne, α, hαU, β, hβU, α', hα'U, β', hβ'U, hαne, hβne, hlock, hbig1, hbig2⟩
      have hα_nW : α ∉ W := fun hW => Finset.disjoint_left.mp (hW_disj p₀.1 hp1_out) hW hαU
      have hβ_nW : β ∉ W := fun hW => Finset.disjoint_left.mp (hW_disj p₀.2 hp2_out) hW hβU
      have hα'_nW : α' ∉ W := fun hW => Finset.disjoint_left.mp (hW_disj p₀.1 hp1_out) hW hα'U
      have hβ'_nW : β' ∉ W := fun hW => Finset.disjoint_left.mp (hW_disj p₀.2 hp2_out) hW hβ'U
      have hαβ : α ≠ β := fun h => Finset.disjoint_left.mp (hP.2.2 p₀.1 p₀.2 hp_ne) hαU (h ▸ hβU)
      have hα'β' : α' ≠ β' := fun h => Finset.disjoint_left.mp (hP.2.2 p₀.1 p₀.2 hp_ne) hα'U (h ▸ hβ'U)
      have hSM''_lt : S_card + M''.card < q := by
        have hle := Finset.card_le_card hM'; rw [Finset.card_insert_of_notMem hp₀] at hle; omega
      let V_m := M''.biUnion fun p => Finset.univ.image (f1'' p) ∪ Finset.univ.image (f2'' p)
      let C_m := M''.biUnion fun p =>
        (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f1'' p) ∩ W) ∪
        (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f2'' p) ∩ W)
      have hVm_le : V_m.card ≤ M''.card * (2 * k) := by
        calc V_m.card ≤ ∑ p ∈ M'', (Finset.univ.image (f1'' p) ∪ Finset.univ.image (f2'' p)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ M'', (2 * k) := Finset.sum_le_sum fun p _ => by
              have h1 := Finset.card_union_le (Finset.univ.image (f1'' p)) (Finset.univ.image (f2'' p))
              rw [Finset.card_image_of_injective _ (f1'' p).injective,
                  Finset.card_image_of_injective _ (f2'' p).injective,
                  Finset.card_univ, Fintype.card_fin] at h1; omega
          _ = M''.card * (2 * k) := by simp [Finset.sum_const, smul_eq_mul]
      have hCm_le : C_m.card ≤ M''.card * (2 * (k.choose 2 - 2)) := by
        calc C_m.card ≤ ∑ p ∈ M'',
              ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f1'' p) ∩ W) ∪
               (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f2'' p) ∩ W)).card := Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ M'', (2 * (k.choose 2 - 2)) := Finset.sum_le_sum fun p hp => by
              rcases hM_spec p ((Finset.subset_insert p₀ M'').trans hM' hp) with ⟨hp1o, hp2o, hpn, _⟩
              rcases (h1'' p hp).1 with ⟨ap, hapU, bp, hbpU, ap', hap'U, bp', hbp'U, _, _, _, hf1p, hf2p⟩
              have hc1 := card_rc2_inter_W_le hk c W ap bp (f1'' p)
                (fun h => Finset.disjoint_left.mp (hP.2.2 p.1 p.2 hpn) hapU (h ▸ hbpU))
                (fun hW => Finset.disjoint_left.mp (hW_disj p.1 hp1o) hW hapU)
                (fun hW => Finset.disjoint_left.mp (hW_disj p.2 hp2o) hW hbpU) hf1p
              have hc2 := card_rc2_inter_W_le hk c W ap' bp' (f2'' p)
                (fun h => Finset.disjoint_left.mp (hP.2.2 p.1 p.2 hpn) hap'U (h ▸ hbp'U))
                (fun hW => Finset.disjoint_left.mp (hW_disj p.1 hp1o) hW hap'U)
                (fun hW => Finset.disjoint_left.mp (hW_disj p.2 hp2o) hW hbp'U) hf2p
              exact (Finset.card_union_le _ _).trans (by omega)
          _ = M''.card * (2 * (k.choose 2 - 2)) := by simp [Finset.sum_const, smul_eq_mul]
      let V_base1 := (packVerts P ∪ V_forb ∪ VS) ∪ V_m
      let C_base1 := ((C_req ∩ W) ∪ CS) ∪ C_m
      have hVb1_le : V_base1.card + k ≤ s * k + Q_V + 2 * k * q := by
        have := (Finset.card_union_le (packVerts P ∪ V_forb ∪ VS) V_m).trans
          (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hV_base_le hVS_le)) hVm_le)
        nlinarith
      have hCb1_le : C_base1.card + (k.choose 2 - 2) ≤ 2 * k.choose 2 * q := by
        have hcr : (C_req ∩ W).card ≤ q := (Finset.card_le_card Finset.inter_subset_left).trans hC_card
        have hu := (Finset.card_union_le ((C_req ∩ W) ∪ CS) C_m).trans
          (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hcr hCS_le)) hCm_le)
        have hsm : S_card + M''.card + 1 ≤ q := by omega
        calc C_base1.card + (k.choose 2 - 2)
            ≤ q + S_card * (k.choose 2 - 1) + M''.card * (2 * (k.choose 2 - 2)) + (k.choose 2 - 2) :=
                Nat.add_le_add_right hu _
          _ ≤ q + S_card * (2 * k.choose 2 - 2) + (M''.card + 1) * (2 * k.choose 2 - 2) := by
                have h1 : S_card * (k.choose 2 - 1) ≤ S_card * (2 * k.choose 2 - 2) :=
                  Nat.mul_le_mul_left _ (by omega)
                have h2 : M''.card * (2 * (k.choose 2 - 2)) + (k.choose 2 - 2) ≤
                    (M''.card + 1) * (2 * k.choose 2 - 2) := by
                  have ha : 2 * (k.choose 2 - 2) ≤ 2 * k.choose 2 - 2 := by omega
                  have hb : k.choose 2 - 2 ≤ 2 * k.choose 2 - 2 := by omega
                  calc M''.card * (2 * (k.choose 2 - 2)) + (k.choose 2 - 2)
                      ≤ M''.card * (2 * k.choose 2 - 2) + (2 * k.choose 2 - 2) :=
                        Nat.add_le_add (Nat.mul_le_mul_left _ ha) hb
                    _ = (M''.card + 1) * (2 * k.choose 2 - 2) := by ring
                omega
          _ = q + (S_card + M''.card + 1) * (2 * k.choose 2 - 2) := by ring
          _ ≤ q + q * (2 * k.choose 2 - 2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hsm) q
          _ = q * ((2 * k.choose 2 - 2) + 1) := by ring
          _ ≤ q * (2 * k.choose 2) := Nat.mul_le_mul_left q (by omega)
          _ = 2 * k.choose 2 * q := mul_comm _ _
      have hlt1 : V_base1.card * (k * n ^ (k - 3) * t ^ 2) +
          C_base1.card * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) <
          (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β).card :=
        lt_of_le_of_lt (Nat.add_le_add
          (Nat.mul_le_mul_right _ (by omega : V_base1.card ≤ s * k + Q_V + 2 * k * q))
          (Nat.mul_le_mul_right _ (by omega : C_base1.card ≤ 2 * k.choose 2 * q)))
          (lt_of_le_of_lt hT₂ hbig1)
      rcases exists_rc2_avoiding hk c W α β V_base1 C_base1 hlt1 with ⟨e1, he1, hdjV1, hdjC1⟩
      have hdjC1_full : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e1 ∩ W) C_base1 :=
        hdjC1.mono_left fun x hx => Finset.mem_erase.mpr
          ⟨fun h => hβ_nW (by rw [← h]; exact (Finset.mem_inter.mp hx).2),
            Finset.mem_erase.mpr ⟨fun h => hα_nW (by rw [← h]; exact (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩⟩
      let V_base2 := V_base1 ∪ Finset.univ.image e1
      let C_base2 := C_base1 ∪ (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e1 ∩ W)
      have hVb2_le : V_base2.card ≤ s * k + Q_V + 2 * k * q := by
        have hu : V_base2.card ≤ V_base1.card + k := by
          have := Finset.card_union_le V_base1 (Finset.univ.image e1)
          rwa [Finset.card_image_of_injective _ e1.injective, Finset.card_univ, Fintype.card_fin] at this
        exact hu.trans hVb1_le
      have hCb2_le : C_base2.card ≤ 2 * k.choose 2 * q := by
        have hc1 := card_rc2_inter_W_le hk c W α β e1 hαβ hα_nW hβ_nW he1
        have hu := Finset.card_union_le C_base1 (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e1 ∩ W)
        exact hu.trans (Nat.add_le_add_left hc1 _ |>.trans (by omega))
      have hlt2 : V_base2.card * (k * n ^ (k - 3) * t ^ 2) +
          C_base2.card * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) <
          (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
            ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β').card :=
        lt_of_le_of_lt (Nat.add_le_add
          (Nat.mul_le_mul_right _ hVb2_le) (Nat.mul_le_mul_right _ hCb2_le))
          (lt_of_le_of_lt hT₂ hbig2)
      rcases exists_rc2_avoiding hk c W α' β' V_base2 C_base2 hlt2 with ⟨e2, he2, hdjV2, hdjC2⟩
      have hdjC2_full : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) e2 ∩ W) C_base2 :=
        hdjC2.mono_left fun x hx => Finset.mem_erase.mpr
          ⟨fun h => hβ'_nW (by rw [← h]; exact (Finset.mem_inter.mp hx).2),
            Finset.mem_erase.mpr ⟨fun h => hα'_nW (by rw [← h]; exact (Finset.mem_inter.mp hx).2), (Finset.mem_inter.mp hx).1⟩⟩
      let f1 := fun p => if p = p₀ then e1 else f1'' p
      let f2 := fun p => if p = p₀ then e2 else f2'' p
      refine ⟨f1, f2, ?_, ?_⟩
      · intro p hp; rcases Finset.mem_insert.mp hp with hpeq | hp''
        · subst hpeq
          refine ⟨⟨α, hαU, β, hβU, α', hα'U, β', hβ'U, hαne, hβne, hlock,
            by simpa [f1] using he1, by simpa [f2] using he2⟩,
            by simpa [f1] using hdjV1.mono_right Finset.subset_union_left,
            by simpa [f2] using hdjV2.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
            by simpa [f1, f2] using (hdjV2.mono_right Finset.subset_union_right).symm,
            by simpa [f1] using hdjC1_full.mono_right Finset.subset_union_left,
            by simpa [f2] using hdjC2_full.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
            by simpa [f1, f2] using (hdjC2_full.mono_right Finset.subset_union_right).symm⟩
        · have hne : p ≠ p₀ := fun h => hp₀ (h ▸ hp'')
          simpa [f1, f2, hne] using h1'' p hp''
      · intro p hp q' hq' hpq
        let gV := fun r => Finset.univ.image (f1'' r) ∪ Finset.univ.image (f2'' r)
        let gC := fun r => (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f1'' r) ∩ W) ∪
          (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (f2'' r) ∩ W)
        rcases Finset.mem_insert.mp hp with hpeq | hp'' <;>
        rcases Finset.mem_insert.mp hq' with hqeq | hq''
        · exact (hpq (hpeq.trans hqeq.symm)).elim
        · have hqne : q' ≠ p₀ := fun h => hp₀ (h ▸ hq'')
          rw [show f1 p = e1 by simp [f1, hpeq], show f2 p = e2 by simp [f2, hpeq],
              show f1 q' = f1'' q' by simp [f1, hqne], show f2 q' = f2'' q' by simp [f2, hqne]]
          refine ⟨Finset.disjoint_union_left.mpr
            ⟨hdjV1.mono_right ((Finset.subset_biUnion_of_mem gV hq'').trans Finset.subset_union_right),
             hdjV2.mono_right ((Finset.subset_biUnion_of_mem gV hq'').trans (Finset.subset_union_right.trans Finset.subset_union_left))⟩,
            Finset.disjoint_union_left.mpr
            ⟨hdjC1_full.mono_right ((Finset.subset_biUnion_of_mem gC hq'').trans Finset.subset_union_right),
             hdjC2_full.mono_right ((Finset.subset_biUnion_of_mem gC hq'').trans (Finset.subset_union_right.trans Finset.subset_union_left))⟩⟩
        · have hpne : p ≠ p₀ := fun h => hp₀ (h ▸ hp'')
          rw [show f1 p = f1'' p by simp [f1, hpne], show f2 p = f2'' p by simp [f2, hpne],
              show f1 q' = e1 by simp [f1, hqeq], show f2 q' = e2 by simp [f2, hqeq]]
          refine ⟨(Finset.disjoint_union_left.mpr
            ⟨hdjV1.mono_right ((Finset.subset_biUnion_of_mem gV hp'').trans Finset.subset_union_right),
             hdjV2.mono_right ((Finset.subset_biUnion_of_mem gV hp'').trans (Finset.subset_union_right.trans Finset.subset_union_left))⟩).symm,
            (Finset.disjoint_union_left.mpr
            ⟨hdjC1_full.mono_right ((Finset.subset_biUnion_of_mem gC hp'').trans Finset.subset_union_right),
             hdjC2_full.mono_right ((Finset.subset_biUnion_of_mem gC hp'').trans (Finset.subset_union_right.trans Finset.subset_union_left))⟩).symm⟩
        · have hpne : p ≠ p₀ := fun h => hp₀ (h ▸ hp'')
          have hqne : q' ≠ p₀ := fun h => hp₀ (h ▸ hq'')
          simpa [f1, f2, hpne, hqne] using h2'' p hp'' q' hq'' hpq
  exact hind M_hit Subset.rfl

/-- Assemble the unwound packing `P'` from `P_mid`, `fS`, and `(fM1, fM2)` and verify `CanUnwind2`. -/
private lemma assemble_unwound_packing_2edge {n m t k s : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (W W_S W_M : Finset (Fin m)) (B_act S_new A_new : Finset (Fin s))
    (M_new : Finset (Fin s × Fin s))
    (lockS : Fin s → Finset (Fin m)) (lockM : (Fin s × Fin s) → Finset (Fin m))
    (C_req : Finset (Fin m))
    (hW_disj : ∀ i : Fin s, i ∉ B_act → Disjoint W (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i)))
    (hS_out : ∀ i ∈ S_new, i ∉ B_act)
    (hM_mem : ∀ p ∈ M_new, p.1 ∉ B_act ∧ p.2 ∉ B_act ∧ p.1 ≠ p.2 ∧ p.1 ∉ S_new ∧ p.2 ∉ S_new)
    (hM_dj : ∀ p ∈ M_new, ∀ q' ∈ M_new, p ≠ q' →
      p.1 ≠ q'.1 ∧ p.1 ≠ q'.2 ∧ p.2 ≠ q'.1 ∧ p.2 ≠ q'.2)
    (hA_def : A_new = M_new.image Prod.fst ∪ M_new.image Prod.snd)
    (_hWS_def : ∀ i ∈ S_new, edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i) \ lockS i ⊆ W_S)
    (_hWM_def : ∀ p ∈ M_new,
      (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1) ∪
       edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2)) \ lockM p ⊆ W_M)
    (S_hit : Finset (Fin s)) (M_hit : Finset (Fin s × Fin s))
    (hSh_sub : S_hit ⊆ S_new) (hMh_sub : M_hit ⊆ M_new)
    (hS_unhit : ∀ i ∈ S_new, i ∉ S_hit →
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i) \ lockS i) C_req)
    (hM_unhit : ∀ p ∈ M_new, p ∉ M_hit →
      Disjoint ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1) ∪
                 edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2)) \ lockM p) C_req)
    (V_forb : Finset (Fin n)) (hC_sub : C_req ⊆ W ∪ W_S ∪ W_M)
    (_hdj_WS : Disjoint W W_S) (_hdj_WM : Disjoint W W_M) (_hdj_SM : Disjoint W_S W_M)
    (hWS_loc : ∀ col ∈ W_S, ∃ i ∈ S_new, col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i) \ lockS i)
    (hWM_loc : ∀ col ∈ W_M, ∃ p ∈ M_new,
      col ∈ (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1) ∪
             edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2)) \ lockM p)
    (fS : Fin s → (Fin k ↪ Fin n))
    (hfS1 : ∀ i ∈ S_hit,
      (∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i), lockS i = {β} ∧
        (fS i : Fin k → Fin n) ∈ RainCompletions c (⊤ : SimpleGraph (Fin k))
          ⟨0, by omega⟩ ⟨1, by omega⟩ W β) ∧
      Disjoint (Finset.univ.image (fS i)) (packVerts P ∪ V_forb) ∧
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W) (C_req ∩ W))
    (hfS2 : ∀ i ∈ S_hit, ∀ j ∈ S_hit, i ≠ j →
      Disjoint (Finset.univ.image (fS i)) (Finset.univ.image (fS j)) ∧
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W)
               (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS j) ∩ W))
    (fM1 fM2 : (Fin s × Fin s) → (Fin k ↪ Fin n))
    (hfM1 : ∀ p ∈ M_hit,
      (∃ α ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
       ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
       ∃ α' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.1),
       ∃ β' ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P p.2),
        α ≠ α' ∧ β ≠ β' ∧ lockM p = {α, β, α', β'} ∧
        (fM1 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β ∧
        (fM2 p : Fin k → Fin n) ∈ RainCompletions2 c (⊤ : SimpleGraph (Fin k))
          ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α' β') ∧
      Disjoint (Finset.univ.image (fM1 p))
        (packVerts P ∪ V_forb ∪ S_hit.biUnion (fun i => Finset.univ.image (fS i))) ∧
      Disjoint (Finset.univ.image (fM2 p))
        (packVerts P ∪ V_forb ∪ S_hit.biUnion (fun i => Finset.univ.image (fS i))) ∧
      Disjoint (Finset.univ.image (fM1 p)) (Finset.univ.image (fM2 p)) ∧
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W)
        ((C_req ∩ W) ∪ S_hit.biUnion (fun i => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W)) ∧
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W)
        ((C_req ∩ W) ∪ S_hit.biUnion (fun i => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W)) ∧
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W)
               (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W))
    (hfM2 : ∀ p ∈ M_hit, ∀ q' ∈ M_hit, p ≠ q' →
      Disjoint (Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p))
               (Finset.univ.image (fM1 q') ∪ Finset.univ.image (fM2 q')) ∧
      Disjoint ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ∪
                (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W))
               ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 q') ∩ W) ∪
                (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 q') ∩ W)))
    (P_mid : Fin s → (Fin k ↪ Fin n))
    (hP_mid : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P_mid)
    (hP_mid_out : ∀ i : Fin s, i ∉ B_act → P_mid i = P i)
    (hP_mid_act : ∀ i ∈ B_act,
      (P_mid i = P i ∨
        Disjoint (Finset.univ.image (P_mid i))
          (V_forb ∪ S_hit.biUnion (fun j => Finset.univ.image (fS j)) ∪
           M_hit.biUnion (fun p => Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p)))) ∧
      edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P_mid i) ⊆
        W ∪ B_act.biUnion (fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P j)))
    (hP_mid_free : ∀ col ∈
      ((C_req ∩ W) ∪ S_hit.biUnion (fun i => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ W) ∪
       M_hit.biUnion (fun p => (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ W) ∪
                               (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ W))),
      ∀ i : Fin s, col ∉ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P_mid i)) :
    ∃ P' : Fin s → (Fin k ↪ Fin n),
      IsValidPacking c (⊤ : SimpleGraph (Fin k)) P' ∧
      (∀ i : Fin s, i ∉ B_act ∪ S_new ∪ A_new → P' i = P i) ∧
      (∀ i ∈ B_act ∪ S_new ∪ A_new,
        (P' i = P i ∨ Disjoint (Finset.univ.image (P' i)) V_forb) ∧
        edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P' i) ⊆
          (W ∪ W_S ∪ W_M) ∪ (B_act ∪ S_new ∪ A_new).biUnion
            (fun j => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P j))) ∧
      (∀ col ∈ C_req, ∀ i : Fin s, col ∉ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P' i)) := by
  let F : SimpleGraph (Fin k) := ⊤
  let U (i : Fin s) := edgeColorSet c F (P i)
  let VS := S_hit.biUnion fun i => Finset.univ.image (fS i)
  let VM := M_hit.biUnion fun p => Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p)
  let CS := S_hit.biUnion fun i => edgeColorSet c F (fS i) ∩ W
  let CM := M_hit.biUnion fun p => (edgeColorSet c F (fM1 p) ∩ W) ∪ (edgeColorSet c F (fM2 p) ∩ W)
  let C_req' := (C_req ∩ W) ∪ CS ∪ CM
  let B_act' := B_act ∪ S_new ∪ A_new
  let P' : Fin s → (Fin k ↪ Fin n) := fun i =>
    if _ : i ∈ S_hit then fS i
    else if h1 : ∃ p ∈ M_hit, p.1 = i then fM1 (Classical.choose h1)
    else if h2 : ∃ p ∈ M_hit, p.2 = i then fM2 (Classical.choose h2)
    else P_mid i
  have hP'_fS : ∀ i ∈ S_hit, P' i = fS i := fun i hi => by dsimp only [P']; rw [dif_pos hi]
  have hP'_fM1 : ∀ p ∈ M_hit, P' p.1 = fM1 p := fun p hp => by
    have hpM := hM_mem p (hMh_sub hp)
    have hnS : p.1 ∉ S_hit := fun h => hpM.2.2.2.1 (hSh_sub h)
    have ex1 : ∃ q' ∈ M_hit, q'.1 = p.1 := ⟨p, hp, rfl⟩
    dsimp only [P']; rw [dif_neg hnS, dif_pos ex1]
    have hsp := Classical.choose_spec ex1
    have heq : Classical.choose ex1 = p := by
      by_contra hne; exact (hM_dj _ (hMh_sub hsp.1) p (hMh_sub hp) hne).1 hsp.2
    rw [heq]
  have hP'_fM2 : ∀ p ∈ M_hit, P' p.2 = fM2 p := fun p hp => by
    have hpM := hM_mem p (hMh_sub hp)
    have hnS : p.2 ∉ S_hit := fun h => hpM.2.2.2.2 (hSh_sub h)
    have hn1 : ¬ ∃ q' ∈ M_hit, q'.1 = p.2 := by
      rintro ⟨q', hq', heq⟩
      by_cases hqp : q' = p
      · subst hqp; exact hpM.2.2.1 heq
      · exact (hM_dj q' (hMh_sub hq') p (hMh_sub hp) hqp).2.1 heq
    have ex2 : ∃ q' ∈ M_hit, q'.2 = p.2 := ⟨p, hp, rfl⟩
    dsimp only [P']; rw [dif_neg hnS, dif_neg hn1, dif_pos ex2]
    have hsp := Classical.choose_spec ex2
    have heq : Classical.choose ex2 = p := by
      by_contra hne; exact (hM_dj _ (hMh_sub hsp.1) p (hMh_sub hp) hne).2.2.2 hsp.2
    rw [heq]
  have hP'_else : ∀ i : Fin s, i ∉ S_hit → (∀ p ∈ M_hit, i ≠ p.1 ∧ i ≠ p.2) → P' i = P_mid i := by
    intro i hS hM
    dsimp only [P']
    rw [dif_neg hS, dif_neg (fun ⟨p, hp, he⟩ => (hM p hp).1 he.symm),
        dif_neg (fun ⟨p, hp, he⟩ => (hM p hp).2 he.symm)]
  have hU_out_WB : ∀ i : Fin s, i ∉ B_act → Disjoint (U i) (W ∪ B_act.biUnion U) := fun i hi =>
    Finset.disjoint_union_right.mpr ⟨(hW_disj i hi).symm,
      Finset.disjoint_left.mpr fun col h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨j, hj, hcj⟩
        exact Finset.disjoint_left.mp (hP.2.2 i j (fun h => hi (h ▸ hj))) h1 hcj⟩
  have hfS_cols : ∀ i ∈ S_hit, ∀ col ∈ edgeColorSet c F (fS i),
      col ∈ (edgeColorSet c F (fS i) ∩ W) ∨ (col ∈ U i ∧ col ∈ lockS i) := by
    intro i hi col hcol
    rcases (hfS1 i hi).1 with ⟨β, hβU, hlock, hrc⟩
    rcases rc1_color_cases hk c W β (fS i) hrc hcol with rfl | hW
    · exact Or.inr ⟨hβU, by rw [hlock]; simp⟩
    · exact Or.inl (Finset.mem_inter.mpr ⟨hcol, hW⟩)
  have hfM_cols : ∀ p ∈ M_hit, ∀ sel : Bool, ∀ col ∈ edgeColorSet c F (if sel then fM1 p else fM2 p),
      col ∈ (edgeColorSet c F (if sel then fM1 p else fM2 p) ∩ W) ∨
      ((col ∈ U p.1 ∨ col ∈ U p.2) ∧ col ∈ lockM p) := by
    intro p hp sel col hcol
    rcases (hfM1 p hp).1 with ⟨α, hαU, β, hβU, α', hα'U, β', hβ'U, _, _, hlock, hrc1, hrc2⟩
    cases sel
    · rcases rc2_color_cases hk c W α' β' (fM2 p) hrc2 hcol with rfl | rfl | hW
      · exact Or.inr ⟨Or.inl hα'U, by rw [hlock]; simp⟩
      · exact Or.inr ⟨Or.inr hβ'U, by rw [hlock]; simp⟩
      · exact Or.inl (Finset.mem_inter.mpr ⟨hcol, hW⟩)
    · rcases rc2_color_cases hk c W α β (fM1 p) hrc1 hcol with rfl | rfl | hW
      · exact Or.inr ⟨Or.inl hαU, by rw [hlock]; simp⟩
      · exact Or.inr ⟨Or.inr hβU, by rw [hlock]; simp⟩
      · exact Or.inl (Finset.mem_inter.mpr ⟨hcol, hW⟩)
  have hnew_vs_mid : ∀ (emb : Fin k ↪ Fin n) (B_loc : Finset (Fin s)),
      Disjoint (Finset.univ.image emb) (packVerts P ∪ V_forb) →
      Finset.univ.image emb ⊆ VS ∪ VM →
      edgeColorSet c F emb ∩ W ⊆ C_req' →
      edgeColorSet c F emb ⊆ (edgeColorSet c F emb ∩ W) ∪ B_loc.biUnion U →
      (∀ x ∈ B_loc, x ∉ B_act) →
      ∀ j : Fin s, j ∉ S_hit → (∀ p ∈ M_hit, j ≠ p.1 ∧ j ≠ p.2) → j ∉ B_loc →
        Disjoint (Finset.univ.image emb) (Finset.univ.image (P_mid j)) ∧
        Disjoint (edgeColorSet c F emb) (edgeColorSet c F (P_mid j)) := by
    intro emb B_loc hdjV himg hWreq hcsub hBout j hjS hjM hjB
    refine ⟨?_, ?_⟩
    · by_cases hjA : j ∈ B_act
      · rcases (hP_mid_act j hjA).1 with heq | hdjV'
        · rw [heq]
          exact hdjV.mono_right ((Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (P x))
            (Finset.mem_univ j)).trans Finset.subset_union_left)
        · exact (hdjV'.mono_right (himg.trans (Finset.union_subset
            (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right))).symm
      · rw [hP_mid_out j hjA]
        exact hdjV.mono_right ((Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (P x))
          (Finset.mem_univ j)).trans Finset.subset_union_left)
    · rw [Finset.disjoint_left]; intro col hc1 hc2
      rcases Finset.mem_union.mp (hcsub hc1) with hW | hBL
      · exact hP_mid_free col (hWreq hW) j hc2
      · rcases Finset.mem_biUnion.mp hBL with ⟨x, hxB, hcx⟩
        by_cases hjA : j ∈ B_act
        · exact Finset.disjoint_left.mp (hU_out_WB x (hBout x hxB)) hcx ((hP_mid_act j hjA).2 hc2)
        · rw [hP_mid_out j hjA] at hc2
          exact Finset.disjoint_left.mp (hP.2.2 x j (fun h => hjB (h ▸ hxB))) hcx hc2
  have hdj_fS_P' : ∀ i ∈ S_hit, ∀ j : Fin s, i ≠ j →
      Disjoint (Finset.univ.image (fS i)) (Finset.univ.image (P' j)) ∧
      Disjoint (edgeColorSet c F (fS i)) (edgeColorSet c F (P' j)) := by
    intro i hi j hij
    have hi_out : i ∉ B_act := hS_out i (hSh_sub hi)
    have hWreq : edgeColorSet c F (fS i) ∩ W ⊆ C_req' := fun x hx =>
      Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hx⟩))
    by_cases hjS : j ∈ S_hit
    · rw [hP'_fS j hjS]; refine ⟨(hfS2 i hi j hjS hij).1, ?_⟩
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have hj_out := hS_out j (hSh_sub hjS)
      rcases hfS_cols i hi col hc1 with hW1 | ⟨hU1, _⟩ <;>
      rcases hfS_cols j hjS col hc2 with hW2 | ⟨hU2, _⟩
      · exact Finset.disjoint_left.mp (hfS2 i hi j hjS hij).2 hW1 hW2
      · exact Finset.disjoint_left.mp (hW_disj j hj_out) (Finset.mem_inter.mp hW1).2 hU2
      · exact Finset.disjoint_left.mp (hW_disj i hi_out) (Finset.mem_inter.mp hW2).2 hU1
      · exact Finset.disjoint_left.mp (hP.2.2 i j hij) hU1 hU2
    · by_cases hj1 : ∃ p ∈ M_hit, p.1 = j
      · rcases hj1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]
        have hpM := hM_mem p (hMh_sub hp)
        refine ⟨((hfM1 p hp).2.1.mono_right ((Finset.subset_biUnion_of_mem _ hi).trans Finset.subset_union_right)).symm, ?_⟩
        rw [Finset.disjoint_left]; intro col hc1 hc2
        rcases hfS_cols i hi col hc1 with hW1 | ⟨hU1, _⟩ <;>
        rcases hfM_cols p hp true col hc2 with hW2 | ⟨hU2, _⟩
        · exact Finset.disjoint_left.mp (hfM1 p hp).2.2.2.2.1 hW2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hW1⟩))
        · rcases hU2 with hu | hu
          · exact Finset.disjoint_left.mp (hW_disj p.1 hpM.1) (Finset.mem_inter.mp hW1).2 hu
          · exact Finset.disjoint_left.mp (hW_disj p.2 hpM.2.1) (Finset.mem_inter.mp hW1).2 hu
        · exact Finset.disjoint_left.mp (hW_disj i hi_out) (Finset.mem_inter.mp hW2).2 hU1
        · rcases hU2 with hu | hu
          · exact Finset.disjoint_left.mp (hP.2.2 i p.1 hij) hU1 hu
          · exact Finset.disjoint_left.mp (hP.2.2 i p.2 (fun h => hpM.2.2.2.2 (h ▸ hSh_sub hi))) hU1 hu
      · by_cases hj2 : ∃ p ∈ M_hit, p.2 = j
        · rcases hj2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]
          have hpM := hM_mem p (hMh_sub hp)
          refine ⟨((hfM1 p hp).2.2.1.mono_right ((Finset.subset_biUnion_of_mem _ hi).trans Finset.subset_union_right)).symm, ?_⟩
          rw [Finset.disjoint_left]; intro col hc1 hc2
          rcases hfS_cols i hi col hc1 with hW1 | ⟨hU1, _⟩ <;>
          rcases hfM_cols p hp false col hc2 with hW2 | ⟨hU2, _⟩
          · exact Finset.disjoint_left.mp (hfM1 p hp).2.2.2.2.2.1 hW2 (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hW1⟩))
          · rcases hU2 with hu | hu
            · exact Finset.disjoint_left.mp (hW_disj p.1 hpM.1) (Finset.mem_inter.mp hW1).2 hu
            · exact Finset.disjoint_left.mp (hW_disj p.2 hpM.2.1) (Finset.mem_inter.mp hW1).2 hu
          · exact Finset.disjoint_left.mp (hW_disj i hi_out) (Finset.mem_inter.mp hW2).2 hU1
          · rcases hU2 with hu | hu
            · exact Finset.disjoint_left.mp (hP.2.2 i p.1 (fun h => hpM.2.2.2.1 (h ▸ hSh_sub hi))) hU1 hu
            · exact Finset.disjoint_left.mp (hP.2.2 i p.2 hij) hU1 hu
        · have hnotM : ∀ p ∈ M_hit, j ≠ p.1 ∧ j ≠ p.2 := fun p hp =>
            ⟨fun h => hj1 ⟨p, hp, h.symm⟩, fun h => hj2 ⟨p, hp, h.symm⟩⟩
          rw [hP'_else j hjS hnotM]
          exact hnew_vs_mid (fS i) {i} (hfS1 i hi).2.1
            ((Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (fS x)) hi).trans Finset.subset_union_left) hWreq
            (fun col hc => (hfS_cols i hi col hc).elim
              (fun hW => Finset.mem_union_left _ hW)
              (fun hU => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_singleton_self i, hU.1⟩)))
            (fun x hx => (Finset.mem_singleton.mp hx) ▸ hi_out) j hjS hnotM (by simp [hij.symm])
  have hdj_fM_P' : ∀ p ∈ M_hit, ∀ sel : Bool, ∀ j : Fin s, (if sel then p.1 else p.2) ≠ j →
      Disjoint (Finset.univ.image (if sel then fM1 p else fM2 p)) (Finset.univ.image (P' j)) ∧
      Disjoint (edgeColorSet c F (if sel then fM1 p else fM2 p)) (edgeColorSet c F (P' j)) := by
    intro p hp sel j hne
    have hpM := hM_mem p (hMh_sub hp)
    have hselV : Disjoint (Finset.univ.image (if sel then fM1 p else fM2 p)) (packVerts P ∪ V_forb ∪ VS) := by
      cases sel; exact (hfM1 p hp).2.2.1; exact (hfM1 p hp).2.1
    have hWreq : edgeColorSet c F (if sel then fM1 p else fM2 p) ∩ W ⊆ C_req' := by
      cases sel
      · exact fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ hx⟩)
      · exact fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hx⟩)
    have himg : Finset.univ.image (if sel then fM1 p else fM2 p) ⊆ VS ∪ VM := by
      cases sel
      · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_right _ hz⟩)
      · exact fun z hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_union_left _ hz⟩)
    by_cases hjS : j ∈ S_hit
    · have := hdj_fS_P' j hjS (if sel then p.1 else p.2) hne.symm
      rw [hP'_fS j hjS]
      cases sel
      · simp only [Bool.false_eq_true, ↓reduceIte] at hne this ⊢
        rw [hP'_fM2 p hp] at this; exact ⟨this.1.symm, this.2.symm⟩
      · simp only [↓reduceIte] at hne this ⊢
        rw [hP'_fM1 p hp] at this; exact ⟨this.1.symm, this.2.symm⟩
    · by_cases hj1 : ∃ q' ∈ M_hit, q'.1 = j
      · rcases hj1 with ⟨q', hq', rfl⟩; rw [hP'_fM1 q' hq']
        have hqM := hM_mem q' (hMh_sub hq')
        by_cases hpq : p = q'
        · subst hpq; cases sel
          · rcases (hfM1 p hp).1 with ⟨α, hαU, β, hβU, α', hα'U, β', hβ'U, hαne, hβne, _, hrc1, hrc2⟩
            exact ⟨(hfM1 p hp).2.2.2.1.symm,
              (rc2_pair_color_disjoint hk c W (U p.1) (U p.2) α β α' β'
                (hP.2.2 p.1 p.2 hpM.2.2.1) (hW_disj p.1 hpM.1) (hW_disj p.2 hpM.2.1)
                hαU hα'U hβU hβ'U hαne hβne (fM1 p) (fM2 p) hrc1 hrc2 (hfM1 p hp).2.2.2.2.2.2).symm⟩
          · exact (hne rfl).elim
        · rcases hM_dj p (hMh_sub hp) q' (hMh_sub hq') hpq with ⟨h11, h12, h21, h22⟩
          refine ⟨(hfM2 p hp q' hq' hpq).1.mono (by cases sel <;> simp) Finset.subset_union_left, ?_⟩
          rw [Finset.disjoint_left]; intro col hc1 hc2
          rcases hfM_cols p hp sel col hc1 with hW1 | ⟨hU1, _⟩ <;>
          rcases hfM_cols q' hq' true col hc2 with hW2 | ⟨hU2, _⟩
          · have hmemL : col ∈ (edgeColorSet c F (fM1 p) ∩ W) ∪ (edgeColorSet c F (fM2 p) ∩ W) := by
              cases sel
              · exact Finset.mem_union_right _ hW1
              · exact Finset.mem_union_left _ hW1
            exact Finset.disjoint_left.mp (hfM2 p hp q' hq' hpq).2 hmemL (Finset.mem_union_left _ hW2)
          · rcases hU2 with hu | hu
            · exact Finset.disjoint_left.mp (hW_disj q'.1 hqM.1) (Finset.mem_inter.mp hW1).2 hu
            · exact Finset.disjoint_left.mp (hW_disj q'.2 hqM.2.1) (Finset.mem_inter.mp hW1).2 hu
          · rcases hU1 with hu | hu
            · exact Finset.disjoint_left.mp (hW_disj p.1 hpM.1) (Finset.mem_inter.mp hW2).2 hu
            · exact Finset.disjoint_left.mp (hW_disj p.2 hpM.2.1) (Finset.mem_inter.mp hW2).2 hu
          · rcases hU1 with hu1 | hu1 <;> rcases hU2 with hu2 | hu2
            · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.1 h11) hu1 hu2
            · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.2 h12) hu1 hu2
            · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.1 h21) hu1 hu2
            · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.2 h22) hu1 hu2
      · by_cases hj2 : ∃ q' ∈ M_hit, q'.2 = j
        · rcases hj2 with ⟨q', hq', rfl⟩; rw [hP'_fM2 q' hq']
          have hqM := hM_mem q' (hMh_sub hq')
          by_cases hpq : p = q'
          · subst hpq; cases sel
            · exact (hne rfl).elim
            · rcases (hfM1 p hp).1 with ⟨α, hαU, β, hβU, α', hα'U, β', hβ'U, hαne, hβne, _, hrc1, hrc2⟩
              exact ⟨(hfM1 p hp).2.2.2.1,
                rc2_pair_color_disjoint hk c W (U p.1) (U p.2) α β α' β'
                  (hP.2.2 p.1 p.2 hpM.2.2.1) (hW_disj p.1 hpM.1) (hW_disj p.2 hpM.2.1)
                  hαU hα'U hβU hβ'U hαne hβne (fM1 p) (fM2 p) hrc1 hrc2 (hfM1 p hp).2.2.2.2.2.2⟩
          · rcases hM_dj p (hMh_sub hp) q' (hMh_sub hq') hpq with ⟨h11, h12, h21, h22⟩
            refine ⟨(hfM2 p hp q' hq' hpq).1.mono (by cases sel <;> simp) Finset.subset_union_right, ?_⟩
            rw [Finset.disjoint_left]; intro col hc1 hc2
            rcases hfM_cols p hp sel col hc1 with hW1 | ⟨hU1, _⟩ <;>
            rcases hfM_cols q' hq' false col hc2 with hW2 | ⟨hU2, _⟩
            · have hmemL : col ∈ (edgeColorSet c F (fM1 p) ∩ W) ∪ (edgeColorSet c F (fM2 p) ∩ W) := by
                cases sel
                · exact Finset.mem_union_right _ hW1
                · exact Finset.mem_union_left _ hW1
              exact Finset.disjoint_left.mp (hfM2 p hp q' hq' hpq).2 hmemL (Finset.mem_union_right _ hW2)
            · rcases hU2 with hu | hu
              · exact Finset.disjoint_left.mp (hW_disj q'.1 hqM.1) (Finset.mem_inter.mp hW1).2 hu
              · exact Finset.disjoint_left.mp (hW_disj q'.2 hqM.2.1) (Finset.mem_inter.mp hW1).2 hu
            · rcases hU1 with hu | hu
              · exact Finset.disjoint_left.mp (hW_disj p.1 hpM.1) (Finset.mem_inter.mp hW2).2 hu
              · exact Finset.disjoint_left.mp (hW_disj p.2 hpM.2.1) (Finset.mem_inter.mp hW2).2 hu
            · rcases hU1 with hu1 | hu1 <;> rcases hU2 with hu2 | hu2
              · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.1 h11) hu1 hu2
              · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.2 h12) hu1 hu2
              · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.1 h21) hu1 hu2
              · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.2 h22) hu1 hu2
        · have hnotM : ∀ q' ∈ M_hit, j ≠ q'.1 ∧ j ≠ q'.2 := fun q' hq' =>
            ⟨fun h => hj1 ⟨q', hq', h.symm⟩, fun h => hj2 ⟨q', hq', h.symm⟩⟩
          rw [hP'_else j hjS hnotM]
          cases sel
          · simp only [Bool.false_eq_true, ↓reduceIte] at hselV hWreq himg hnotM ⊢
            exact hnew_vs_mid (fM2 p) {p.1, p.2} (hselV.mono_right Finset.subset_union_left) himg hWreq
              (fun col hc => (hfM_cols p hp false col hc).elim
                (fun hW => Finset.mem_union_left _ hW)
                (fun h => Finset.mem_union_right _ (h.1.elim
                  (fun hu => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_insert_self _ _, hu⟩)
                  (fun hu => Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hu⟩))))
              (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hpM.1; exact hpM.2.1)
              j hjS hnotM (by simp [(hnotM p hp).1, (hnotM p hp).2])
          · simp only [↓reduceIte] at hselV hWreq himg hnotM ⊢
            exact hnew_vs_mid (fM1 p) {p.1, p.2} (hselV.mono_right Finset.subset_union_left) himg hWreq
              (fun col hc => (hfM_cols p hp true col hc).elim
                (fun hW => Finset.mem_union_left _ hW)
                (fun h => Finset.mem_union_right _ (h.1.elim
                  (fun hu => Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_insert_self _ _, hu⟩)
                  (fun hu => Finset.mem_biUnion.mpr ⟨p.2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hu⟩))))
              (fun x hx => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl; exact hpM.1; exact hpM.2.1)
              j hjS hnotM (by simp [(hnotM p hp).1, (hnotM p hp).2])
  have hP'_valid : IsValidPacking c F P' := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      by_cases hS : i ∈ S_hit
      · rw [hP'_fS i hS]; rcases (hfS1 i hS).1 with ⟨_, _, _, hrc⟩; exact (Finset.mem_filter.mp hrc).2.2.2.2
      · by_cases h1 : ∃ p ∈ M_hit, p.1 = i
        · rcases h1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]
          rcases (hfM1 p hp).1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hrc, _⟩; exact (Finset.mem_filter.mp hrc).2.2.2.2.2
        · by_cases h2 : ∃ p ∈ M_hit, p.2 = i
          · rcases h2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]
            rcases (hfM1 p hp).1 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hrc⟩; exact (Finset.mem_filter.mp hrc).2.2.2.2.2
          · rw [hP'_else i hS (fun p hp => ⟨fun h => h1 ⟨p, hp, h.symm⟩, fun h => h2 ⟨p, hp, h.symm⟩⟩)]
            exact hP_mid.1 i
    · intro i j hij
      by_cases hiS : i ∈ S_hit
      · rw [hP'_fS i hiS]; exact (hdj_fS_P' i hiS j hij).1
      · by_cases hi1 : ∃ p ∈ M_hit, p.1 = i
        · rcases hi1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]; exact (hdj_fM_P' p hp true j hij).1
        · by_cases hi2 : ∃ p ∈ M_hit, p.2 = i
          · rcases hi2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]; exact (hdj_fM_P' p hp false j hij).1
          · by_cases hjS : j ∈ S_hit
            · rw [hP'_fS j hjS]; exact (hdj_fS_P' j hjS i hij.symm).1.symm
            · by_cases hj1 : ∃ p ∈ M_hit, p.1 = j
              · rcases hj1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]; exact (hdj_fM_P' p hp true i hij.symm).1.symm
              · by_cases hj2 : ∃ p ∈ M_hit, p.2 = j
                · rcases hj2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]; exact (hdj_fM_P' p hp false i hij.symm).1.symm
                · rw [hP'_else i hiS (fun p hp => ⟨fun h => hi1 ⟨p, hp, h.symm⟩, fun h => hi2 ⟨p, hp, h.symm⟩⟩),
                      hP'_else j hjS (fun p hp => ⟨fun h => hj1 ⟨p, hp, h.symm⟩, fun h => hj2 ⟨p, hp, h.symm⟩⟩)]
                  exact hP_mid.2.1 i j hij
    · intro i j hij
      by_cases hiS : i ∈ S_hit
      · rw [hP'_fS i hiS]; exact (hdj_fS_P' i hiS j hij).2
      · by_cases hi1 : ∃ p ∈ M_hit, p.1 = i
        · rcases hi1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]; exact (hdj_fM_P' p hp true j hij).2
        · by_cases hi2 : ∃ p ∈ M_hit, p.2 = i
          · rcases hi2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]; exact (hdj_fM_P' p hp false j hij).2
          · by_cases hjS : j ∈ S_hit
            · rw [hP'_fS j hjS]; exact (hdj_fS_P' j hjS i hij.symm).2.symm
            · by_cases hj1 : ∃ p ∈ M_hit, p.1 = j
              · rcases hj1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]; exact (hdj_fM_P' p hp true i hij.symm).2.symm
              · by_cases hj2 : ∃ p ∈ M_hit, p.2 = j
                · rcases hj2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]; exact (hdj_fM_P' p hp false i hij.symm).2.symm
                · rw [hP'_else i hiS (fun p hp => ⟨fun h => hi1 ⟨p, hp, h.symm⟩, fun h => hi2 ⟨p, hp, h.symm⟩⟩),
                      hP'_else j hjS (fun p hp => ⟨fun h => hj1 ⟨p, hp, h.symm⟩, fun h => hj2 ⟨p, hp, h.symm⟩⟩)]
                  exact hP_mid.2.2 i j hij
  have hlockS_kill : ∀ i ∈ S_hit, ∀ col ∈ C_req, col ∈ U i → col ∈ lockS i → False := by
    intro i hi col hcol hcolU hL
    have hiS := hSh_sub hi
    rcases Finset.mem_union.mp (hC_sub hcol) with h1 | hM
    · rcases Finset.mem_union.mp h1 with hW0 | hS0
      · exact Finset.disjoint_left.mp (hW_disj i (hS_out i hiS)) hW0 hcolU
      · rcases hWS_loc col hS0 with ⟨j, hj, hcj⟩
        have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hP.2.2 i j hne) hcolU (Finset.mem_sdiff.mp hcj).1
        subst hij; exact (Finset.mem_sdiff.mp hcj).2 hL
    · rcases hWM_loc col hM with ⟨p, hp, hcp⟩
      have hpM := hM_mem p hp
      rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hcp).1 with hu1 | hu2
      · exact Finset.disjoint_left.mp (hP.2.2 i p.1 (fun h => hpM.2.2.2.1 (h ▸ hiS))) hcolU hu1
      · exact Finset.disjoint_left.mp (hP.2.2 i p.2 (fun h => hpM.2.2.2.2 (h ▸ hiS))) hcolU hu2
  have hlockM_kill : ∀ p ∈ M_hit, ∀ col ∈ C_req, col ∈ U p.1 ∨ col ∈ U p.2 → col ∈ lockM p → False := by
    intro p hp col hcol hcolU hL
    have hpM := hM_mem p (hMh_sub hp)
    rcases Finset.mem_union.mp (hC_sub hcol) with h1 | hM
    · rcases Finset.mem_union.mp h1 with hW0 | hS0
      · rcases hcolU with hu1 | hu2
        · exact Finset.disjoint_left.mp (hW_disj p.1 hpM.1) hW0 hu1
        · exact Finset.disjoint_left.mp (hW_disj p.2 hpM.2.1) hW0 hu2
      · rcases hWS_loc col hS0 with ⟨j, hj, hcj⟩
        rcases hcolU with hu1 | hu2
        · exact Finset.disjoint_left.mp (hP.2.2 j p.1 (fun h => hpM.2.2.2.1 (h ▸ hj))) (Finset.mem_sdiff.mp hcj).1 hu1
        · exact Finset.disjoint_left.mp (hP.2.2 j p.2 (fun h => hpM.2.2.2.2 (h ▸ hj))) (Finset.mem_sdiff.mp hcj).1 hu2
    · rcases hWM_loc col hM with ⟨q', hq', hcq⟩
      by_cases hpq : p = q'
      · subst hpq; exact (Finset.mem_sdiff.mp hcq).2 hL
      · rcases hM_dj p (hMh_sub hp) q' hq' hpq with ⟨h11, h12, h21, h22⟩
        rcases hcolU with hu1 | hu2 <;> rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hcq).1 with hq1 | hq2
        · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.1 h11) hu1 hq1
        · exact Finset.disjoint_left.mp (hP.2.2 p.1 q'.2 h12) hu1 hq2
        · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.1 h21) hu2 hq1
        · exact Finset.disjoint_left.mp (hP.2.2 p.2 q'.2 h22) hu2 hq2
  refine ⟨P', hP'_valid, ?_, ?_, ?_⟩
  · intro i hi
    have hnS : i ∉ S_hit := fun h => hi (Finset.mem_union_left _ (Finset.mem_union_right _ (hSh_sub h)))
    have hnM : ∀ p ∈ M_hit, i ≠ p.1 ∧ i ≠ p.2 := fun p hp =>
      ⟨fun h => hi (Finset.mem_union_right _ (by rw [hA_def]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hMh_sub hp, h.symm⟩))),
       fun h => hi (Finset.mem_union_right _ (by rw [hA_def]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hMh_sub hp, h.symm⟩)))⟩
    have hnB : i ∉ B_act := fun h => hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    rw [hP'_else i hnS hnM, hP_mid_out i hnB]
  · intro i hi
    by_cases hS : i ∈ S_hit
    · rw [hP'_fS i hS]
      refine ⟨Or.inr ((hfS1 i hS).2.1.mono_right Finset.subset_union_right), fun col hcol => ?_⟩
      rcases hfS_cols i hS col hcol with hW | ⟨hU, _⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hW).2))
      · exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hi hU)
    · by_cases h1 : ∃ p ∈ M_hit, p.1 = i
      · rcases h1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp]
        refine ⟨Or.inr ((hfM1 p hp).2.1.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)), fun col hcol => ?_⟩
        rcases hfM_cols p hp true col hcol with hW | ⟨hu1 | hu2, _⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hW).2))
        · exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hi hu1)
        · have hp2 : p.2 ∈ B_act' := Finset.mem_union_right _ (by rw [hA_def]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hMh_sub hp, rfl⟩))
          exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hp2 hu2)
      · by_cases h2 : ∃ p ∈ M_hit, p.2 = i
        · rcases h2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp]
          refine ⟨Or.inr ((hfM1 p hp).2.2.1.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)), fun col hcol => ?_⟩
          rcases hfM_cols p hp false col hcol with hW | ⟨hu1 | hu2, _⟩
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mp hW).2))
          · have hp1 : p.1 ∈ B_act' := Finset.mem_union_right _ (by rw [hA_def]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hMh_sub hp, rfl⟩))
            exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hp1 hu1)
          · exact Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hi hu2)
        · rw [hP'_else i hS (fun p hp => ⟨fun h => h1 ⟨p, hp, h.symm⟩, fun h => h2 ⟨p, hp, h.symm⟩⟩)]
          by_cases hiB : i ∈ B_act
          · refine ⟨(hP_mid_act i hiB).1.imp id fun hd => hd.mono_right (Finset.subset_union_left.trans Finset.subset_union_left),
              (hP_mid_act i hiB).2.trans (Finset.union_subset_union
                (Finset.subset_union_left.trans Finset.subset_union_left)
                (Finset.biUnion_subset_biUnion_of_subset_left U (Finset.subset_union_left.trans Finset.subset_union_left)))⟩
          · rw [hP_mid_out i hiB]
            exact ⟨Or.inl rfl, fun col hcol => Finset.mem_union_right _ (Finset.subset_biUnion_of_mem U hi hcol)⟩
  · intro col hcol i hci
    by_cases hS : i ∈ S_hit
    · rw [hP'_fS i hS] at hci
      rcases hfS_cols i hS col hci with hW | ⟨hU, hL⟩
      · exact Finset.disjoint_left.mp (hfS1 i hS).2.2 hW (Finset.mem_inter.mpr ⟨hcol, (Finset.mem_inter.mp hW).2⟩)
      · exact hlockS_kill i hS col hcol hU hL
    · by_cases h1 : ∃ p ∈ M_hit, p.1 = i
      · rcases h1 with ⟨p, hp, rfl⟩; rw [hP'_fM1 p hp] at hci
        rcases hfM_cols p hp true col hci with hW | ⟨hU, hL⟩
        · exact Finset.disjoint_left.mp (hfM1 p hp).2.2.2.2.1 hW (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcol, (Finset.mem_inter.mp hW).2⟩))
        · exact hlockM_kill p hp col hcol hU hL
      · by_cases h2 : ∃ p ∈ M_hit, p.2 = i
        · rcases h2 with ⟨p, hp, rfl⟩; rw [hP'_fM2 p hp] at hci
          rcases hfM_cols p hp false col hci with hW | ⟨hU, hL⟩
          · exact Finset.disjoint_left.mp (hfM1 p hp).2.2.2.2.2.1 hW (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcol, (Finset.mem_inter.mp hW).2⟩))
          · exact hlockM_kill p hp col hcol hU hL
        · rw [hP'_else i hS (fun p hp => ⟨fun h => h1 ⟨p, hp, h.symm⟩, fun h => h2 ⟨p, hp, h.symm⟩⟩)] at hci
          by_cases hiB : i ∈ B_act
          · rcases Finset.mem_union.mp ((hP_mid_act i hiB).2 hci) with hW0 | hUB
            · exact hP_mid_free col (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcol, hW0⟩))) i hci
            · rcases Finset.mem_biUnion.mp hUB with ⟨x, hxB, hcx⟩
              rcases Finset.mem_union.mp (hC_sub hcol) with h1' | hM
              · rcases Finset.mem_union.mp h1' with hW0 | hS0
                · exact hP_mid_free col (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hcol, hW0⟩))) i hci
                · rcases hWS_loc col hS0 with ⟨j, hj, hcj⟩
                  exact Finset.disjoint_left.mp (hP.2.2 x j (fun h => hS_out j hj (h ▸ hxB))) hcx (Finset.mem_sdiff.mp hcj).1
              · rcases hWM_loc col hM with ⟨p, hp, hcp⟩
                have hpM := hM_mem p hp
                rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hcp).1 with hu1 | hu2
                · exact Finset.disjoint_left.mp (hP.2.2 x p.1 (fun h => hpM.1 (h ▸ hxB))) hcx hu1
                · exact Finset.disjoint_left.mp (hP.2.2 x p.2 (fun h => hpM.2.1 (h ▸ hxB))) hcx hu2
          · rw [hP_mid_out i hiB] at hci
            rcases Finset.mem_union.mp (hC_sub hcol) with h1' | hM
            · rcases Finset.mem_union.mp h1' with hW0 | hS0
              · exact Finset.disjoint_left.mp (hW_disj i hiB) hW0 hci
              · rcases hWS_loc col hS0 with ⟨j, hj, hcj⟩
                have hij : i = j := by by_contra hne; exact Finset.disjoint_left.mp (hP.2.2 i j hne) hci (Finset.mem_sdiff.mp hcj).1
                subst hij
                by_cases hih : i ∈ S_hit
                · exact hS hih
                · exact Finset.disjoint_left.mp (hS_unhit i hj hih) hcj hcol
            · rcases hWM_loc col hM with ⟨p, hp, hcp⟩
              rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hcp).1 with hu1 | hu2
              · have hip : i = p.1 := by by_contra hne; exact Finset.disjoint_left.mp (hP.2.2 i p.1 hne) hci hu1
                subst hip
                by_cases hph : p ∈ M_hit
                · exact h1 ⟨p, hph, rfl⟩
                · exact Finset.disjoint_left.mp (hM_unhit p hp hph) hcp hcol
              · have hip : i = p.2 := by by_contra hne; exact Finset.disjoint_left.mp (hP.2.2 i p.2 hne) hci hu2
                subst hip
                by_cases hph : p ∈ M_hit
                · exact h2 ⟨p, hph, rfl⟩
                · exact Finset.disjoint_left.mp (hM_unhit p hp hph) hcp hcol

/-- Result structure for one 2-edge augmentation step. -/
private structure Aug2StepResult {n m t k s T₁ T₂ q Q_V : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (st : Aug2State c P hP T₁ T₂ (2 * k.choose 2 * q) (Q_V + 2 * k * q)) where
  st' : Aug2State c P hP T₁ T₂ q Q_V
  S_new : Finset (Fin s)
  M_new : Finset (Fin s × Fin s)
  A_new : Finset (Fin s)
  hS_eq : S_new = (Finset.univ \ st.B_act).filter fun i =>
    ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i),
      T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
  hA_eq : A_new = M_new.image Prod.fst ∪ M_new.image Prod.snd
  hA_card : A_new.card = 2 * M_new.card
  hM_mem : ∀ p ∈ M_new, p.1 ∈ (Finset.univ \ st.B_act) \ S_new ∧
    p.2 ∈ (Finset.univ \ st.B_act) \ S_new ∧ p.1 ≠ p.2
  hM_dj : ∀ p ∈ M_new, ∀ q' ∈ M_new, p ≠ q' →
    p.1 ≠ q'.1 ∧ p.1 ≠ q'.2 ∧ p.2 ≠ q'.1 ∧ p.2 ≠ q'.2
  hM_max : ∀ i ∈ (Finset.univ \ st.B_act) \ S_new, ∀ j ∈ (Finset.univ \ st.B_act) \ S_new, i ≠ j →
    (∀ p ∈ M_new, i ≠ p.1 ∧ i ≠ p.2) → (∀ p ∈ M_new, j ≠ p.1 ∧ j ≠ p.2) →
    ¬ Rel2 hk c P st.W T₂ i j
  hW_mono : st.W ⊆ st'.W
  hW_card' : st'.W.card = st.W.card + (k.choose 2 - 1) * S_new.card + (k.choose 2 - 2) * (2 * M_new.card)
  hB_card' : st'.B_act.card = st.B_act.card + S_new.card + 2 * M_new.card
  hS_cum' : st'.S_cum = st.S_cum + S_new.card
  hA_cum' : st'.A_cum = st.A_cum + 2 * M_new.card

/-- Compact one-step 2-edge augmentation transition (`< 120` lines, default heartbeats). -/
private noncomputable def aug2Advance {n m t k s T₁ T₂ q Q_V : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (st : Aug2State c P hP T₁ T₂ (2 * k.choose 2 * q) (Q_V + 2 * k * q))
    (hT₁ : (s * k + Q_V + 2 * k * q) * (k * n ^ (k - 2) * t) +
      (2 * k.choose 2 * q) * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) ≤ T₁)
    (hT₂ : (s * k + Q_V + 2 * k * q) * (k * n ^ (k - 3) * t ^ 2) +
      (2 * k.choose 2 * q) * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) ≤ T₂) :
    Aug2StepResult hk c P hP st := by
  let U (i : Fin s) := edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i)
  have hU_card : ∀ i : Fin s, (U i).card = k.choose 2 := fun i => card_edgeColorSet_top c (P i) (hP.1 i)
  have he_ge6 : 6 ≤ k.choose 2 := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk
  let B_free := Finset.univ \ st.B_act
  let S_new := B_free.filter fun i => ∃ β ∈ U i,
    T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
  let R₀ := B_free \ S_new
  have hM_ex := exists_maximal_disjoint_pairs R₀ (Rel2 hk c P st.W T₂) (Rel2_symm hk c P st.W T₂)
  let M_new := Classical.choose hM_ex
  rcases Classical.choose_spec hM_ex with ⟨hM_mem, hM_dj, hM_max⟩
  let A_new := M_new.image Prod.fst ∪ M_new.image Prod.snd
  have hA_sub : A_new ⊆ R₀ := fun i hi => by
    rcases Finset.mem_union.mp hi with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩; exact (hM_mem p hp).1
    · rcases Finset.mem_image.mp h2 with ⟨p, hp, rfl⟩; exact (hM_mem p hp).2.1
  have hA_card : A_new.card = 2 * M_new.card := by
    have hdj : Disjoint (M_new.image Prod.fst) (M_new.image Prod.snd) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q', hq', heq⟩
      by_cases hpq : p = q'
      · subst hpq; exact (hM_mem p hp).2.2.1 heq.symm
      · exact (hM_dj p hp q' hq' hpq).2.1 heq.symm
    have hi1 : Set.InjOn Prod.fst (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).1 heq
    have hi2 : Set.InjOn Prod.snd (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).2.2.2 heq
    rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]; omega
  let lockS (i : Fin s) : Finset (Fin m) :=
    if h : ∃ β ∈ U i, T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
    then {Classical.choose h} else ∅
  let relS (i : Fin s) := U i \ lockS i
  let lockM (p : Fin s × Fin s) : Finset (Fin m) :=
    if h : Rel2 hk c P st.W T₂ p.1 p.2 then
      {Classical.choose h,
       Classical.choose (Classical.choose_spec h).2,
       Classical.choose (Classical.choose_spec (Classical.choose_spec h).2).2,
       Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h).2).2).2}
    else ∅
  let relM (p : Fin s × Fin s) := (U p.1 ∪ U p.2) \ lockM p
  have hrelS_card : ∀ i ∈ S_new, (relS i).card = k.choose 2 - 1 := fun i hi => by
    have hex := (Finset.mem_filter.mp hi).2
    dsimp only [relS, lockS]; rw [dif_pos hex, Finset.sdiff_singleton_eq_erase,
      Finset.card_erase_of_mem (Classical.choose_spec hex).1, hU_card i]
  have hrelM_card : ∀ p ∈ M_new, (relM p).card = 2 * (k.choose 2 - 2) := fun p hp => by
    have hrel := (hM_mem p hp).2.2.2
    have hdjU := hP.2.2 p.1 p.2 (hM_mem p hp).2.2.1
    dsimp only [relM, lockM]; rw [dif_pos hrel]
    let α := Classical.choose hrel
    let β := Classical.choose (Classical.choose_spec hrel).2
    let α' := Classical.choose (Classical.choose_spec (Classical.choose_spec hrel).2).2
    let β' := Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrel).2).2).2
    have hαU : α ∈ U p.1 := (Classical.choose_spec hrel).1
    have hβU : β ∈ U p.2 := (Classical.choose_spec (Classical.choose_spec hrel).2).1
    have hα'U : α' ∈ U p.1 := (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrel).2).2).1
    have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrel).2).2).2
    have hβ'U : β' ∈ U p.2 := hsp.1
    have hαne : α ≠ α' := hsp.2.1
    have hβne : β ≠ β' := hsp.2.2.1
    change ((U p.1 ∪ U p.2) \ ({α, β, α', β'} : Finset (Fin m))).card = 2 * (k.choose 2 - 2)
    have hsub4 : ({α, β, α', β'} : Finset (Fin m)) ⊆ U p.1 ∪ U p.2 := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [hαU, hβU, hα'U, hβ'U]
    have hc4 : ({α, β, α', β'} : Finset (Fin m)).card = 4 := by
      have h12 : α ≠ β := fun h => Finset.disjoint_left.mp hdjU hαU (h ▸ hβU)
      have h14 : α ≠ β' := fun h => Finset.disjoint_left.mp hdjU hαU (h ▸ hβ'U)
      have h23 : β ≠ α' := fun h => Finset.disjoint_left.mp hdjU (h ▸ hα'U) hβU
      have h34 : α' ≠ β' := fun h => Finset.disjoint_left.mp hdjU hα'U (h ▸ hβ'U)
      rw [Finset.card_insert_of_notMem (by simp [h12, hαne, h14]),
          Finset.card_insert_of_notMem (by simp [h23, hβne]),
          Finset.card_insert_of_notMem (by simp [h34]), Finset.card_singleton]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4, hc4,
        Finset.card_union_of_disjoint hdjU, hU_card p.1, hU_card p.2]; omega
  let W_S := S_new.biUnion relS
  let W_M := M_new.biUnion relM
  let W' := st.W ∪ W_S ∪ W_M
  let B_act' := st.B_act ∪ S_new ∪ A_new
  have hS_out : ∀ i ∈ S_new, i ∉ st.B_act := fun i hi => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hi).1).2
  have hM_out : ∀ p ∈ M_new, p.1 ∉ st.B_act ∧ p.2 ∉ st.B_act ∧ p.1 ≠ p.2 ∧ p.1 ∉ S_new ∧ p.2 ∉ S_new :=
    fun p hp => ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM_mem p hp).1).1).2,
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hM_mem p hp).2.1).1).2, (hM_mem p hp).2.2.1,
      (Finset.mem_sdiff.mp (hM_mem p hp).1).2, (Finset.mem_sdiff.mp (hM_mem p hp).2.1).2⟩
  have hdj_WS : Disjoint st.W W_S := Finset.disjoint_left.mpr fun col h1 h2 => by
    rcases Finset.mem_biUnion.mp h2 with ⟨i, hi, hc⟩
    exact Finset.disjoint_left.mp (st.hW_disj_free i (hS_out i hi)) h1 (Finset.mem_sdiff.mp hc).1
  have hdj_WM : Disjoint st.W W_M := Finset.disjoint_left.mpr fun col h1 h2 => by
    rcases Finset.mem_biUnion.mp h2 with ⟨p, hp, hc⟩
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hc).1 with hu | hu
    · exact Finset.disjoint_left.mp (st.hW_disj_free p.1 (hM_out p hp).1) h1 hu
    · exact Finset.disjoint_left.mp (st.hW_disj_free p.2 (hM_out p hp).2.1) h1 hu
  have hdj_SM : Disjoint W_S W_M := Finset.disjoint_left.mpr fun col h1 h2 => by
    rcases Finset.mem_biUnion.mp h1 with ⟨i, hi, hci⟩
    rcases Finset.mem_biUnion.mp h2 with ⟨p, hp, hcp⟩
    rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hcp).1 with hu | hu
    · exact Finset.disjoint_left.mp (hP.2.2 i p.1 (fun h => (hM_out p hp).2.2.2.1 (h ▸ hi))) (Finset.mem_sdiff.mp hci).1 hu
    · exact Finset.disjoint_left.mp (hP.2.2 i p.2 (fun h => (hM_out p hp).2.2.2.2 (h ▸ hi))) (Finset.mem_sdiff.mp hci).1 hu
  have hdj_BS : Disjoint st.B_act S_new := Finset.disjoint_left.mpr fun i h1 h2 => hS_out i h2 h1
  have hdj_BA : Disjoint st.B_act A_new := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (hA_sub h2)).1).2 h1
  have hdj_SA : Disjoint S_new A_new := Finset.disjoint_left.mpr fun i h1 h2 => (Finset.mem_sdiff.mp (hA_sub h2)).2 h1
  have hWS_card : W_S.card = (k.choose 2 - 1) * S_new.card := by
    rw [Finset.card_biUnion (fun i _ j _ hne => (hP.2.2 i j hne).mono Finset.sdiff_subset Finset.sdiff_subset),
        Finset.sum_congr rfl hrelS_card, Finset.sum_const, smul_eq_mul, mul_comm]
  have hWM_card : W_M.card = (k.choose 2 - 2) * (2 * M_new.card) := by
    rw [Finset.card_biUnion (fun p hp q' hq' hne => by
      rcases hM_dj p hp q' hq' hne with ⟨h11, h12, h21, h22⟩
      exact (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hP.2.2 p.1 q'.1 h11, hP.2.2 p.1 q'.2 h12⟩,
         Finset.disjoint_union_right.mpr ⟨hP.2.2 p.2 q'.1 h21, hP.2.2 p.2 q'.2 h22⟩⟩).mono
        Finset.sdiff_subset Finset.sdiff_subset),
      Finset.sum_congr rfl hrelM_card, Finset.sum_const, smul_eq_mul]; ring
  have hW'_card : W'.card = st.W.card + (k.choose 2 - 1) * S_new.card + (k.choose 2 - 2) * (2 * M_new.card) := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_WM, hdj_SM⟩),
        Finset.card_union_of_disjoint hdj_WS, hWS_card, hWM_card]
  have hB'_card : B_act'.card = st.B_act.card + S_new.card + 2 * M_new.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdj_BA, hdj_SA⟩),
        Finset.card_union_of_disjoint hdj_BS, hA_card]
  have hunwind' : CanUnwind2 c P B_act' W' q Q_V := by
    intro C_req V_forb hC_sub hC_card hV_card
    let S_hit := S_new.filter fun i => ¬ Disjoint (relS i) C_req
    let M_hit := M_new.filter fun p => ¬ Disjoint (relM p) C_req
    have hhit_card : S_hit.card + M_hit.card ≤ q := by
      have hpw_s : (S_hit : Set (Fin s)).PairwiseDisjoint (fun i => relS i ∩ C_req) := fun i _ j _ hne =>
        (hP.2.2 i j hne).mono (Finset.inter_subset_left.trans Finset.sdiff_subset) (Finset.inter_subset_left.trans Finset.sdiff_subset)
      have hpw_m : (M_hit : Set (Fin s × Fin s)).PairwiseDisjoint (fun p => relM p ∩ C_req) := fun p hp q' hq' hne => by
        rcases hM_dj p (Finset.mem_filter.mp hp).1 q' (Finset.mem_filter.mp hq').1 hne with ⟨h11, h12, h21, h22⟩
        exact (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_right.mpr ⟨hP.2.2 p.1 q'.1 h11, hP.2.2 p.1 q'.2 h12⟩,
           Finset.disjoint_union_right.mpr ⟨hP.2.2 p.2 q'.1 h21, hP.2.2 p.2 q'.2 h22⟩⟩).mono
          (Finset.inter_subset_left.trans Finset.sdiff_subset) (Finset.inter_subset_left.trans Finset.sdiff_subset)
      have hdj_sm : Disjoint (S_hit.biUnion fun i => relS i ∩ C_req) (M_hit.biUnion fun p => relM p ∩ C_req) :=
        hdj_SM.mono (Finset.biUnion_subset.mpr fun i hi => Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem relS (Finset.mem_filter.mp hi).1))
          (Finset.biUnion_subset.mpr fun p hp => Finset.inter_subset_left.trans (Finset.subset_biUnion_of_mem relM (Finset.mem_filter.mp hp).1))
      have hun_sub : (S_hit.biUnion fun i => relS i ∩ C_req) ∪ (M_hit.biUnion fun p => relM p ∩ C_req) ⊆ C_req :=
        Finset.union_subset
          (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
          (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      have htot := (Finset.card_le_card hun_sub).trans hC_card
      rw [Finset.card_union_of_disjoint hdj_sm, Finset.card_biUnion hpw_s, Finset.card_biUnion hpw_m] at htot
      have h1 : S_hit.card ≤ ∑ i ∈ S_hit, (relS i ∩ C_req).card :=
        (by simp [Finset.sum_const, smul_eq_mul] : S_hit.card = ∑ _i ∈ S_hit, 1).trans_le
          (Finset.sum_le_sum fun i hi => Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hi).2))
      have h2 : M_hit.card ≤ ∑ p ∈ M_hit, (relM p ∩ C_req).card :=
        (by simp [Finset.sum_const, smul_eq_mul] : M_hit.card = ∑ _p ∈ M_hit, 1).trans_le
          (Finset.sum_le_sum fun p hp => Finset.one_le_card.mpr (Finset.not_disjoint_iff_nonempty_inter.mp (Finset.mem_filter.mp hp).2))
      omega
    rcases pick_S_replacements hk c P st.W st.B_act S_hit st.hW_disj_free lockS
        (fun i hi => by
          have hiS := (Finset.mem_filter.mp hi).1
          have hex := (Finset.mem_filter.mp hiS).2
          exact ⟨hS_out i hiS, Classical.choose hex, (Classical.choose_spec hex).1,
            by dsimp only [lockS]; exact dif_pos hex, (Classical.choose_spec hex).2⟩)
        C_req V_forb hC_card hV_card (by omega) hT₁ with ⟨fS, hfS1, hfS2⟩
    let VS := S_hit.biUnion fun i => Finset.univ.image (fS i)
    let CS := S_hit.biUnion fun i => edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ st.W
    have hVS_le : VS.card ≤ S_hit.card * k := by
      calc VS.card ≤ ∑ i ∈ S_hit, (Finset.univ.image (fS i)).card := Finset.card_biUnion_le
        _ = ∑ _i ∈ S_hit, k := Finset.sum_congr rfl fun i _ => by
            rw [Finset.card_image_of_injective _ (fS i).injective, Finset.card_univ, Fintype.card_fin]
        _ = S_hit.card * k := by simp [Finset.sum_const, smul_eq_mul]
    have hCS_le : CS.card ≤ S_hit.card * (k.choose 2 - 1) := by
      calc CS.card ≤ ∑ i ∈ S_hit, (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fS i) ∩ st.W).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ S_hit, (k.choose 2 - 1) := Finset.sum_le_sum fun i hi => by
            rcases (hfS1 i hi).1 with ⟨βi, hβiU, _, hrc⟩
            exact card_rc1_inter_W_le hk c st.W βi (fS i)
              (fun hW => Finset.disjoint_left.mp (st.hW_disj_free i (hS_out i (Finset.mem_filter.mp hi).1)) hW hβiU) hrc
        _ = S_hit.card * (k.choose 2 - 1) := by simp [Finset.sum_const, smul_eq_mul]
    rcases pick_M_replacements hk c P hP st.W st.B_act st.hW_disj_free M_hit lockM
        (fun p hp => by
          have hpM := (Finset.mem_filter.mp hp).1
          have hrel := (hM_mem p hpM).2.2.2
          have hsp := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrel).2).2).2
          exact ⟨(hM_out p hpM).1, (hM_out p hpM).2.1, (hM_out p hpM).2.2.1,
            _, (Classical.choose_spec hrel).1,
            _, (Classical.choose_spec (Classical.choose_spec hrel).2).1,
            _, (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hrel).2).2).1,
            _, hsp.1, hsp.2.1, hsp.2.2.1, by dsimp only [lockM]; exact dif_pos hrel, hsp.2.2.2.1, hsp.2.2.2.2⟩)
        C_req V_forb VS CS S_hit.card hC_card hV_card hVS_le hCS_le hhit_card hT₂ with ⟨fM1, fM2, hfM1, hfM2⟩
    let VM := M_hit.biUnion fun p => Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p)
    let CM := M_hit.biUnion fun p => (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ st.W) ∪
      (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ st.W)
    have hVM_le : VM.card ≤ M_hit.card * (2 * k) := by
      calc VM.card ≤ ∑ p ∈ M_hit, (Finset.univ.image (fM1 p) ∪ Finset.univ.image (fM2 p)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ M_hit, (2 * k) := Finset.sum_le_sum fun p _ => by
            have h1 := Finset.card_union_le (Finset.univ.image (fM1 p)) (Finset.univ.image (fM2 p))
            rw [Finset.card_image_of_injective _ (fM1 p).injective, Finset.card_image_of_injective _ (fM2 p).injective,
                Finset.card_univ, Fintype.card_fin] at h1; omega
        _ = M_hit.card * (2 * k) := by simp [Finset.sum_const, smul_eq_mul]
    have hCM_le : CM.card ≤ M_hit.card * (2 * (k.choose 2 - 2)) := by
      calc CM.card ≤ ∑ p ∈ M_hit, ((edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM1 p) ∩ st.W) ∪
            (edgeColorSet c (⊤ : SimpleGraph (Fin k)) (fM2 p) ∩ st.W)).card := Finset.card_biUnion_le
        _ ≤ ∑ _p ∈ M_hit, (2 * (k.choose 2 - 2)) := Finset.sum_le_sum fun p hp => by
            have hpM := (Finset.mem_filter.mp hp).1
            rcases (hfM1 p hp).1 with ⟨ap, hapU, bp, hbpU, ap', hap'U, bp', hbp'U, _, _, _, hf1p, hf2p⟩
            have hc1 := card_rc2_inter_W_le hk c st.W ap bp (fM1 p)
              (fun h => Finset.disjoint_left.mp (hP.2.2 p.1 p.2 (hM_out p hpM).2.2.1) hapU (h ▸ hbpU))
              (fun hW => Finset.disjoint_left.mp (st.hW_disj_free p.1 (hM_out p hpM).1) hW hapU)
              (fun hW => Finset.disjoint_left.mp (st.hW_disj_free p.2 (hM_out p hpM).2.1) hW hbpU) hf1p
            have hc2 := card_rc2_inter_W_le hk c st.W ap' bp' (fM2 p)
              (fun h => Finset.disjoint_left.mp (hP.2.2 p.1 p.2 (hM_out p hpM).2.2.1) hap'U (h ▸ hbp'U))
              (fun hW => Finset.disjoint_left.mp (st.hW_disj_free p.1 (hM_out p hpM).1) hW hap'U)
              (fun hW => Finset.disjoint_left.mp (st.hW_disj_free p.2 (hM_out p hpM).2.1) hW hbp'U) hf2p
            exact (Finset.card_union_le _ _).trans (by omega)
        _ = M_hit.card * (2 * (k.choose 2 - 2)) := by simp [Finset.sum_const, smul_eq_mul]
    have hCreq'_sub : (C_req ∩ st.W) ∪ CS ∪ CM ⊆ st.W :=
      Finset.union_subset (Finset.union_subset Finset.inter_subset_right
        (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
        (Finset.biUnion_subset.mpr fun _ _ => Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have hCreq'_card : ((C_req ∩ st.W) ∪ CS ∪ CM).card ≤ 2 * k.choose 2 * q := by
      have hcr : (C_req ∩ st.W).card ≤ q := (Finset.card_le_card Finset.inter_subset_left).trans hC_card
      have hu := (Finset.card_union_le ((C_req ∩ st.W) ∪ CS) CM).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hcr hCS_le)) hCM_le)
      calc _ ≤ q + S_hit.card * (k.choose 2 - 1) + M_hit.card * (2 * (k.choose 2 - 2)) := hu
        _ ≤ q + (S_hit.card + M_hit.card) * (2 * k.choose 2 - 2) := by
              have h1 : S_hit.card * (k.choose 2 - 1) ≤ S_hit.card * (2 * k.choose 2 - 2) :=
                Nat.mul_le_mul_left _ (by omega)
              have h2 : M_hit.card * (2 * (k.choose 2 - 2)) ≤ M_hit.card * (2 * k.choose 2 - 2) :=
                Nat.mul_le_mul_left _ (by omega)
              have heq : S_hit.card * (2 * k.choose 2 - 2) + M_hit.card * (2 * k.choose 2 - 2) =
                  (S_hit.card + M_hit.card) * (2 * k.choose 2 - 2) := by ring
              omega
        _ ≤ q + q * (2 * k.choose 2 - 2) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hhit_card) q
        _ = q * ((2 * k.choose 2 - 2) + 1) := by ring
        _ ≤ q * (2 * k.choose 2) := Nat.mul_le_mul_left q (by omega)
        _ = 2 * k.choose 2 * q := mul_comm _ _
    have hVforb'_card : (V_forb ∪ VS ∪ VM).card ≤ Q_V + 2 * k * q := by
      have hu := (Finset.card_union_le (V_forb ∪ VS) VM).trans
        (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add hV_card hVS_le)) hVM_le)
      calc _ ≤ Q_V + S_hit.card * k + M_hit.card * (2 * k) := hu
        _ ≤ Q_V + (S_hit.card + M_hit.card) * (2 * k) := by
              have h1 : S_hit.card * k ≤ S_hit.card * (2 * k) := Nat.mul_le_mul_left _ (by omega)
              have heq : S_hit.card * (2 * k) + M_hit.card * (2 * k) = (S_hit.card + M_hit.card) * (2 * k) := by ring
              omega
        _ ≤ Q_V + 2 * k * q := by
              have h1 : (S_hit.card + M_hit.card) * (2 * k) ≤ q * (2 * k) := Nat.mul_le_mul_right _ hhit_card
              linarith
    rcases st.hunwind _ _ hCreq'_sub hCreq'_card hVforb'_card with ⟨P_mid, hP_mid, hPm_out, hPm_act, hPm_free⟩
    exact assemble_unwound_packing_2edge hk c P hP st.W W_S W_M st.B_act S_new A_new M_new
      lockS lockM C_req st.hW_disj_free hS_out hM_out hM_dj rfl
      (fun i hi => Finset.subset_biUnion_of_mem relS hi)
      (fun p hp => Finset.subset_biUnion_of_mem relM hp)
      S_hit M_hit (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun i hi hnh => by
        by_contra hnd; exact hnh (Finset.mem_filter.mpr ⟨hi, hnd⟩))
      (fun p hp hnh => by
        by_contra hnd; exact hnh (Finset.mem_filter.mpr ⟨hp, hnd⟩))
      V_forb hC_sub hdj_WS hdj_WM hdj_SM
      (fun col hcol => Finset.mem_biUnion.mp hcol)
      (fun col hcol => Finset.mem_biUnion.mp hcol)
      fS hfS1 hfS2 fM1 fM2 hfM1 hfM2 P_mid hP_mid hPm_out hPm_act hPm_free
  exact {
    st' := {
      W := W'
      B_act := B_act'
      S_cum := st.S_cum + S_new.card
      A_cum := st.A_cum + 2 * M_new.card
      hW0_sub := st.hW0_sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)
      hW_card := by rw [hW'_card, st.hW_card]; ring
      hSA_eq := by rw [hB'_card, ← st.hSA_eq]; omega
      hW_sub := fun col hcol => by
        rcases Finset.mem_union.mp hcol with h1 | hM
        · rcases Finset.mem_union.mp h1 with hW0 | hS0
          · exact Finset.union_subset_union_right
              (Finset.biUnion_subset_biUnion_of_subset_left U (Finset.subset_union_left.trans Finset.subset_union_left))
              (st.hW_sub hW0)
          · rcases Finset.mem_biUnion.mp hS0 with ⟨i, hi, hc⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨i, Finset.mem_union_left _ (Finset.mem_union_right _ hi), (Finset.mem_sdiff.mp hc).1⟩)
        · rcases Finset.mem_biUnion.mp hM with ⟨p, hp, hc⟩
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hc).1 with hu | hu
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨p.1, Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)), hu⟩)
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨p.2, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)), hu⟩)
      hW_disj_free := fun i hi => Finset.disjoint_left.mpr fun col hcol hU => by
        have hiB : i ∉ st.B_act := fun h => hi (Finset.mem_union_left _ (Finset.mem_union_left _ h))
        have hiS : i ∉ S_new := fun h => hi (Finset.mem_union_left _ (Finset.mem_union_right _ h))
        have hiA : i ∉ A_new := fun h => hi (Finset.mem_union_right _ h)
        rcases Finset.mem_union.mp hcol with h1 | hM
        · rcases Finset.mem_union.mp h1 with hW0 | hS0
          · exact Finset.disjoint_left.mp (st.hW_disj_free i hiB) hW0 hU
          · rcases Finset.mem_biUnion.mp hS0 with ⟨j, hj, hc⟩
            exact Finset.disjoint_left.mp (hP.2.2 j i (fun h => hiS (h ▸ hj))) (Finset.mem_sdiff.mp hc).1 hU
        · rcases Finset.mem_biUnion.mp hM with ⟨p, hp, hc⟩
          rcases Finset.mem_union.mp (Finset.mem_sdiff.mp hc).1 with hu | hu
          · exact Finset.disjoint_left.mp (hP.2.2 p.1 i (fun h => hiA (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, hp, h⟩)))) hu hU
          · exact Finset.disjoint_left.mp (hP.2.2 p.2 i (fun h => hiA (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, h⟩)))) hu hU
      hunwind := hunwind'
    }
    S_new := S_new
    M_new := M_new
    A_new := A_new
    hS_eq := rfl
    hA_eq := rfl
    hA_card := hA_card
    hM_mem := fun p hp => ⟨(hM_mem p hp).1, (hM_mem p hp).2.1, (hM_mem p hp).2.2.1⟩
    hM_dj := hM_dj
    hM_max := hM_max
    hW_mono := Finset.subset_union_left.trans Finset.subset_union_left
    hW_card' := hW'_card
    hB_card' := hB'_card
    hS_cum' := rfl
    hA_cum' := rfl
  }

/-- Initial depth-0 state for the 2-edge augmenting hierarchy. -/
private noncomputable def aug2Init {n m t k s T₁ T₂ q QV : ℕ}
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P) :
    Aug2State c P hP T₁ T₂ q QV where
  W := unusedColors c (⊤ : SimpleGraph (Fin k)) P
  B_act := ∅
  S_cum := 0
  A_cum := 0
  hW0_sub := Subset.rfl
  hW_card := by simp
  hSA_eq := by simp
  hW_sub := by simp
  hW_disj_free := fun i _ => Finset.disjoint_left.mpr fun col hW hU =>
    (Finset.mem_sdiff.mp hW).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hU⟩)
  hunwind := fun C_req _ hsub _ _ =>
    ⟨P, hP, fun _ _ => rfl, fun _ h => (Finset.notMem_empty _ h).elim,
      fun col hcol i hci => (Finset.mem_sdiff.mp (hsub hcol)).2
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hci⟩)⟩

private def qCap2 (k L d : ℕ) : ℕ := k.choose 2 * (2 * k.choose 2) ^ (L - d)
private def qvCap2 (k L d : ℕ) : ℕ := k + 2 * k * qCap2 k L d

/-- Depth-`L` chain of 2-edge augmentation states. -/
private noncomputable def aug2Chain {n m t k s L T₁ T₂ : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (hT₁ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 2) * t) +
      qCap2 k L 0 * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) ≤ T₁)
    (hT₂ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 3) * t ^ 2) +
      qCap2 k L 0 * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) ≤ T₂) :
    ∀ d : ℕ, d ≤ L → Aug2State c P hP T₁ T₂ (qCap2 k L d) (qvCap2 k L d)
  | 0, _ => aug2Init c P hP
  | d + 1, hd => by
      have st := aug2Chain hk c P hP hT₁ hT₂ d (by omega)
      have hq_eq : 2 * k.choose 2 * qCap2 k L (d + 1) = qCap2 k L d := by
        dsimp only [qCap2]
        have : L - d = (L - (d + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      have hq_le : 2 * k.choose 2 * qCap2 k L (d + 1) ≤ qCap2 k L 0 := by
        rw [hq_eq]; dsimp only [qCap2]
        have he : 1 ≤ 2 * k.choose 2 := by
          have := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk; omega
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (by omega))
      have hqv_le : qvCap2 k L (d + 1) + 2 * k * qCap2 k L (d + 1) ≤ qvCap2 k L d := by
        dsimp only [qvCap2]
        have hstep : qCap2 k L (d + 1) + qCap2 k L (d + 1) ≤ qCap2 k L d := by
          rw [← hq_eq]
          have he : 2 ≤ 2 * k.choose 2 := by
            have := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk; omega
          nlinarith
        nlinarith
      have hqv_le0 : qvCap2 k L (d + 1) + 2 * k * qCap2 k L (d + 1) ≤ qvCap2 k L 0 := by
        refine hqv_le.trans ?_; dsimp only [qvCap2]
        have he : 1 ≤ 2 * k.choose 2 := by
          have := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk; omega
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right he (by omega)))) k
      have st_w : Aug2State c P hP T₁ T₂ (2 * k.choose 2 * qCap2 k L (d + 1))
          (qvCap2 k L (d + 1) + 2 * k * qCap2 k L (d + 1)) :=
        { W := st.W, B_act := st.B_act, S_cum := st.S_cum, A_cum := st.A_cum,
          hW0_sub := st.hW0_sub, hW_card := st.hW_card, hSA_eq := st.hSA_eq,
          hW_sub := st.hW_sub, hW_disj_free := st.hW_disj_free,
          hunwind := st.hunwind.mono (by rw [hq_eq]) hqv_le }
      exact (aug2Advance hk c P hP st_w
        (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₁)
        (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₂)).st'

private lemma hasDisjoint_succ_of_append2 {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (P : Fin s → (Fin V ↪ Fin n))
    (hP : IsValidPacking c F P) (g : Fin V ↪ Fin n)
    (hg_rain : ∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (g x₁) (g y₁) = c.color (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂))
    (hg_V : ∀ i : Fin s, Disjoint (Finset.univ.image (P i)) (Finset.univ.image g))
    (hg_C : edgeColorSet c F g ⊆ unusedColors c F P) :
    HasDisjointRainbowCopies c F (s + 1) := by
  let P' : Fin (s + 1) → (Fin V ↪ Fin n) := fun i =>
    if h : i.val < s then P ⟨i.val, h⟩ else g
  refine ⟨P', ?_, ?_, ?_⟩
  · intro i; dsimp only [P']; split_ifs with h
    · exact hP.1 ⟨i.val, h⟩
    · exact hg_rain
  · intro i j hne; dsimp only [P']
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [dif_pos hi, dif_pos hj]
      exact hP.2.1 _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [dif_pos hi, dif_neg hj]; exact hg_V _
    · simp only [dif_neg hi, dif_pos hj]; exact (hg_V _).symm
    · exact (hne (Fin.ext (by omega))).elim
  · intro i j hne; dsimp only [P']
    have hdisj_g : ∀ r : Fin s, Disjoint (edgeColorSet c F (P r)) (edgeColorSet c F g) :=
      fun r => Finset.disjoint_left.mpr fun col hr hg' =>
        (Finset.mem_sdiff.mp (hg_C hg')).2 (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _, hr⟩)
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [dif_pos hi, dif_pos hj]
      exact hP.2.2 _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [dif_pos hi, dif_neg hj]; exact hdisj_g _
    · simp only [dif_neg hi, dif_pos hj]; exact (hdisj_g _).symm
    · exact (hne (Fin.ext (by omega))).elim

private lemma card_rc1_top_swap {n m t k : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (W_set : Finset (Fin m)) (β : Fin m) :
    (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨2, by omega⟩ ⟨3, by omega⟩ W_set β).card =
    (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set β).card := by
  let σ : Fin k ≃ Fin k := Equiv.trans (Equiv.swap ⟨0, by omega⟩ ⟨2, by omega⟩) (Equiv.swap ⟨1, by omega⟩ ⟨3, by omega⟩)
  have hσ0 : σ ⟨0, by omega⟩ = ⟨2, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]; rw [Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)
  have hσ1 : σ ⟨1, by omega⟩ = ⟨3, by omega⟩ := by
    dsimp only [σ, Equiv.trans_apply]
    have h1 : (Equiv.swap (⟨0, by omega⟩ : Fin k) ⟨2, by omega⟩) ⟨1, by omega⟩ = ⟨1, by omega⟩ :=
      Equiv.swap_apply_of_ne_of_ne (by intro h; simp [Fin.ext_iff] at h) (by intro h; simp [Fin.ext_iff] at h)
    rw [h1, Equiv.swap_apply_left]
  have hs2 : σ.symm ⟨2, by omega⟩ = ⟨0, by omega⟩ := σ.injective (by simp [hσ0])
  have hs3 : σ.symm ⟨3, by omega⟩ = ⟨1, by omega⟩ := σ.injective (by simp [hσ1])
  refine Finset.card_bij (fun f _ => f ∘ σ) ?_ ?_ ?_
  · intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hβ, hW, hrain⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.injective, ?_, ?_, ?_⟩
    · dsimp only [Function.comp_apply]; rw [hσ0, hσ1]; exact hβ
    · intro x y ⟨hxy, hne⟩
      apply hW (σ x) (σ y); refine ⟨σ.injective.ne hxy, ?_⟩
      intro heq; apply hne
      have := congrArg (Sym2.map σ.symm) heq
      simp only [Sym2.map_mk, Equiv.symm_apply_apply] at this
      rwa [hs2, hs3] at this
    · intro x₁ y₁ x₂ y₂ h1 h2 hcol
      have hs := hrain (σ x₁) (σ y₁) (σ x₂) (σ y₂) (σ.injective.ne h1) (σ.injective.ne h2) hcol
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.injective ha, σ.injective hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.injective ha, σ.injective hb⟩)
  · intro f₁ _ f₂ _ heq; funext i; simpa [Function.comp_apply] using congrFun heq (σ.symm i)
  · intro g hg
    refine ⟨g ∘ σ.symm, ?_, by funext i; simp [Function.comp_apply]⟩
    rcases (Finset.mem_filter.mp hg).2 with ⟨hinj, hβ, hW, hrain⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.comp σ.symm.injective, ?_, ?_, ?_⟩
    · dsimp only [Function.comp_apply]; rw [hs2, hs3]; exact hβ
    · intro x y ⟨hxy, hne⟩
      apply hW (σ.symm x) (σ.symm y); refine ⟨σ.symm.injective.ne hxy, ?_⟩
      intro heq; apply hne
      have := congrArg (Sym2.map σ) heq
      simp only [Sym2.map_mk, Equiv.apply_symm_apply] at this
      rwa [hσ0, hσ1] at this
    · intro x₁ y₁ x₂ y₂ h1 h2 hcol
      have hs := hrain (σ.symm x₁) (σ.symm y₁) (σ.symm x₂) (σ.symm y₂)
        (σ.symm.injective.ne h1) (σ.symm.injective.ne h2) hcol
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.symm.injective ha, σ.symm.injective hb⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.symm.injective ha, σ.symm.injective hb⟩)

/-- If `P` is a maximum packing, then no pair `(α, β) ∈ W × W` is heavy (`> T₂`). -/
private lemma no_heavy2_in_W_cross_W {n m t k s T₁ T₂ q QV : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (hmax : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin k)) (s + 1))
    (st : Aug2State c P hP T₁ T₂ q QV)
    (hq : k.choose 2 ≤ q) (hQV : k ≤ QV)
    (hT₂ : (s * k) * (k * n ^ (k - 3) * t ^ 2) ≤ T₂) :
    ∀ α ∈ st.W, ∀ β ∈ st.W,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card ≤ T₂ := by
  intro α hα β hβ; by_contra hgt; push Not at hgt
  have hpv : (packVerts P).card ≤ s * k := by
    unfold packVerts
    calc _ ≤ ∑ i : Fin s, (Finset.univ.image (P i)).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin s, k := Finset.sum_congr rfl fun i _ => by
          rw [Finset.card_image_of_injective _ (P i).injective, Finset.card_univ, Fintype.card_fin]
      _ = s * k := by simp [Finset.sum_const, smul_eq_mul]
  have hlt : (packVerts P).card * (k * n ^ (k - 3) * t ^ 2) +
      (∅ : Finset (Fin m)).card * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) <
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card := by
    simp only [Finset.card_empty, zero_mul, add_zero]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ hpv).trans hT₂) hgt
  rcases exists_rc2_avoiding hk c st.W α β (packVerts P) ∅ hlt with ⟨emb, hemb, hdjV, _⟩
  have hemb_rain := (Finset.mem_filter.mp hemb).2.2.2.2.2
  have hCsub : edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb ⊆ st.W := fun col hc => by
    rcases rc2_color_cases hk c st.W α β emb hemb hc with rfl | rfl | hW <;> assumption
  have hCcard : (edgeColorSet c (⊤ : SimpleGraph (Fin k)) emb).card ≤ q := by
    rw [card_edgeColorSet_top c emb hemb_rain]; exact hq
  have hVcard : (Finset.univ.image emb).card ≤ QV := by
    rw [Finset.card_image_of_injective _ emb.injective, Finset.card_univ, Fintype.card_fin]; exact hQV
  rcases st.hunwind _ _ hCsub hCcard hVcard with ⟨P', hP', hP'_out, hP'_act, hP'_free⟩
  apply hmax
  refine hasDisjoint_succ_of_append2 c (⊤ : SimpleGraph (Fin k)) P' hP' emb hemb_rain ?_ ?_
  · intro i
    by_cases hi : i ∈ st.B_act
    · rcases (hP'_act i hi).1 with heq | hdj
      · rw [heq]
        exact (hdjV.mono_right (Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (P x)) (Finset.mem_univ i))).symm
      · exact hdj
    · rw [hP'_out i hi]
      exact (hdjV.mono_right (Finset.subset_biUnion_of_mem (fun x => Finset.univ.image (P x)) (Finset.mem_univ i))).symm
  · intro col hcol
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hused => by
      rcases Finset.mem_biUnion.mp hused with ⟨i, _, hi⟩
      exact hP'_free col hcol i hi⟩

/-- Pigeonhole frozen round: exists `ℓ < L` where `|S_new| + 2|M_new|` is at most `2m / (L * e)`. -/
private lemma exists_frozen_round {n m t k s L T₁ T₂ : ℕ} (hk : 4 ≤ k) (hL : 1 ≤ L)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (hT₁ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 2) * t) +
      qCap2 k L 0 * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) ≤ T₁)
    (hT₂ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 3) * t ^ 2) +
      qCap2 k L 0 * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) ≤ T₂) :
    ∃ (ℓ : ℕ) (hℓ : ℓ < L),
      let st := aug2Chain hk c P hP hT₁ hT₂ ℓ (by omega)
      let B_free := Finset.univ \ st.B_act
      let S_new := B_free.filter fun i =>
        ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i),
          T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
      let R₀ := B_free \ S_new
      ∃ (M_new : Finset (Fin s × Fin s)),
        (∀ p ∈ M_new, p.1 ∈ R₀ ∧ p.2 ∈ R₀ ∧ p.1 ≠ p.2) ∧
        (∀ p ∈ M_new, ∀ q' ∈ M_new, p ≠ q' → p.1 ≠ q'.1 ∧ p.1 ≠ q'.2 ∧ p.2 ≠ q'.1 ∧ p.2 ≠ q'.2) ∧
        (∀ i ∈ R₀, ∀ j ∈ R₀, i ≠ j →
          (∀ p ∈ M_new, i ≠ p.1 ∧ i ≠ p.2) → (∀ p ∈ M_new, j ≠ p.1 ∧ j ≠ p.2) →
          ¬ Rel2 hk c P st.W T₂ i j) ∧
        L * ((S_new.card + 2 * M_new.card) * k.choose 2) ≤ 2 * m := by
  have he_ge6 : 6 ≤ k.choose 2 := (by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk
  let Wc (d : ℕ) : ℕ := if hd : d ≤ L then (aug2Chain hk c P hP hT₁ hT₂ d hd).W.card else 0
  have hmono : ∀ d : ℕ, d < L → Wc d ≤ Wc (d + 1) := fun d hd => by
    have hd1 : d ≤ L := by omega
    have hd2 : d + 1 ≤ L := by omega
    simp only [Wc, dif_pos hd1, dif_pos hd2]
    dsimp only [aug2Chain]
    set st := aug2Chain hk c P hP hT₁ hT₂ d hd1
    have hq_eq : 2 * k.choose 2 * qCap2 k L (d + 1) = qCap2 k L d := by
      dsimp only [qCap2]; rw [show L - d = (L - (d + 1)) + 1 by omega, pow_succ]; ring
    have hq_le : 2 * k.choose 2 * qCap2 k L (d + 1) ≤ qCap2 k L 0 := by
      rw [hq_eq]; dsimp only [qCap2]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    have hqv_le : qvCap2 k L (d + 1) + 2 * k * qCap2 k L (d + 1) ≤ qvCap2 k L d := by
      dsimp only [qvCap2]
      have hst : qCap2 k L (d + 1) + qCap2 k L (d + 1) ≤ qCap2 k L d := by rw [← hq_eq]; nlinarith
      nlinarith
    have hqv_le0 : qvCap2 k L (d + 1) + 2 * k * qCap2 k L (d + 1) ≤ qvCap2 k L 0 := by
      refine hqv_le.trans ?_; dsimp only [qvCap2]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) k
    exact Finset.card_le_card (aug2Advance hk c P hP
      { W := st.W, B_act := st.B_act, S_cum := st.S_cum, A_cum := st.A_cum,
        hW0_sub := st.hW0_sub, hW_card := st.hW_card, hSA_eq := st.hSA_eq,
        hW_sub := st.hW_sub, hW_disj_free := st.hW_disj_free,
        hunwind := st.hunwind.mono (by rw [hq_eq]) hqv_le }
      (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₁)
      (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₂)).hW_mono
  have htel : ∀ N : ℕ, N ≤ L → ∑ d ∈ Finset.range N, (Wc (d + 1) - Wc d) = Wc N - Wc 0 := by
    intro N; induction N with
    | zero => intro _; simp
    | succ N ih =>
      intro hN; rw [Finset.sum_range_succ, ih (by omega)]
      have h0N : Wc 0 ≤ Wc N := by
        clear ih
        induction N with
        | zero => exact le_rfl
        | succ r ihr => exact (ihr (by omega)).trans (hmono r (by omega))
      have hNN1 := hmono N (by omega); omega
  have hsum_le : ∑ d ∈ Finset.range L, (Wc (d + 1) - Wc d) ≤ m := by
    rw [htel L le_rfl]
    have hL_le : Wc L ≤ m := by
      simp only [Wc, dif_pos le_rfl]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    omega
  have hmin : ∃ ℓ ∈ Finset.range L, L * (Wc (ℓ + 1) - Wc ℓ) ≤ m := by
    by_contra hall; push Not at hall
    have hge : L * (m + 1) ≤ ∑ d ∈ Finset.range L, L * (Wc (d + 1) - Wc d) := by
      calc L * (m + 1) = ∑ _d ∈ Finset.range L, (m + 1) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ d ∈ Finset.range L, L * (Wc (d + 1) - Wc d) := Finset.sum_le_sum fun d hd => hall d hd
    rw [← Finset.mul_sum] at hge
    have := Nat.mul_le_mul_left L hsum_le
    nlinarith
  rcases hmin with ⟨ℓ, hℓ_mem, hℓ_le⟩
  have hℓ : ℓ < L := Finset.mem_range.mp hℓ_mem
  have hℓ1 : ℓ ≤ L := by omega
  have hℓ2 : ℓ + 1 ≤ L := by omega
  simp only [Wc, dif_pos hℓ1, dif_pos hℓ2] at hℓ_le
  set st := aug2Chain hk c P hP hT₁ hT₂ ℓ hℓ1
  have hq_eq : 2 * k.choose 2 * qCap2 k L (ℓ + 1) = qCap2 k L ℓ := by
    dsimp only [qCap2]; rw [show L - ℓ = (L - (ℓ + 1)) + 1 by omega, pow_succ]; ring
  have hq_le : 2 * k.choose 2 * qCap2 k L (ℓ + 1) ≤ qCap2 k L 0 := by
    rw [hq_eq]; dsimp only [qCap2]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hqv_le : qvCap2 k L (ℓ + 1) + 2 * k * qCap2 k L (ℓ + 1) ≤ qvCap2 k L ℓ := by
    dsimp only [qvCap2]
    have hst : qCap2 k L (ℓ + 1) + qCap2 k L (ℓ + 1) ≤ qCap2 k L ℓ := by rw [← hq_eq]; nlinarith
    nlinarith
  have hqv_le0 : qvCap2 k L (ℓ + 1) + 2 * k * qCap2 k L (ℓ + 1) ≤ qvCap2 k L 0 := by
    refine hqv_le.trans ?_; dsimp only [qvCap2]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))) k
  let res := aug2Advance hk c P hP
    { W := st.W, B_act := st.B_act, S_cum := st.S_cum, A_cum := st.A_cum,
      hW0_sub := st.hW0_sub, hW_card := st.hW_card, hSA_eq := st.hSA_eq,
      hW_sub := st.hW_sub, hW_disj_free := st.hW_disj_free,
      hunwind := st.hunwind.mono (by rw [hq_eq]) hqv_le }
    (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₁)
    (le_trans (Nat.add_le_add (Nat.mul_le_mul_right _ (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hqv_le0 _)) (Nat.mul_le_mul_right _ hq_le)) hT₂)
  have hstep_eq : (aug2Chain hk c P hP hT₁ hT₂ (ℓ + 1) hℓ2).W.card = res.st'.W.card := rfl
  have hdiff : (res.S_new.card + 2 * res.M_new.card) * (k.choose 2 - 2) ≤
      (aug2Chain hk c P hP hT₁ hT₂ (ℓ + 1) hℓ2).W.card - st.W.card := by
    rw [hstep_eq, res.hW_card', Nat.add_assoc, Nat.add_sub_cancel_left]
    have h1 : res.S_new.card * (k.choose 2 - 2) ≤ (k.choose 2 - 1) * res.S_new.card := by
      rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
    calc (res.S_new.card + 2 * res.M_new.card) * (k.choose 2 - 2)
        = res.S_new.card * (k.choose 2 - 2) + (k.choose 2 - 2) * (2 * res.M_new.card) := by ring
      _ ≤ (k.choose 2 - 1) * res.S_new.card + (k.choose 2 - 2) * (2 * res.M_new.card) :=
          Nat.add_le_add_right h1 _
  have he_2 : k.choose 2 ≤ 2 * (k.choose 2 - 2) := by omega
  refine ⟨ℓ, hℓ, res.M_new, ?_, res.hM_dj, ?_, ?_⟩
  · intro p hp; rcases res.hM_mem p hp with ⟨h1, h2, hne⟩; exact ⟨by rwa [← res.hS_eq], by rwa [← res.hS_eq], hne⟩
  · intro i hi j hj hij hiM hjM
    exact res.hM_max i (by rw [res.hS_eq]; exact hi) j (by rw [res.hS_eq]; exact hj) hij hiM hjM
  · rw [← res.hS_eq]
    calc L * ((res.S_new.card + 2 * res.M_new.card) * k.choose 2)
        ≤ L * ((res.S_new.card + 2 * res.M_new.card) * (2 * (k.choose 2 - 2))) :=
          Nat.mul_le_mul_left L (Nat.mul_le_mul_left _ he_2)
      _ = 2 * (L * ((res.S_new.card + 2 * res.M_new.card) * (k.choose 2 - 2))) := by ring
      _ ≤ 2 * (L * ((aug2Chain hk c P hP hT₁ hT₂ (ℓ + 1) hℓ2).W.card - st.W.card)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L hdiff)
      _ ≤ 2 * m := Nat.mul_le_mul_left 2 hℓ_le

/-- Upper bound on injective homomorphisms of `deleteTwoEdges ⊤ 0 1 2 3` that fail to be rainbow on `⊤`. -/
private lemma card_nonRainbow_top_le {n m t k : ℕ} (hk : 4 ≤ k) (c : BalancedColoring n m t) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter fun f =>
      Function.Injective f ∧ ¬ (∀ x₁ y₁ x₂ y₂ : Fin k, (⊤ : SimpleGraph (Fin k)).Adj x₁ y₁ →
        (⊤ : SimpleGraph (Fin k)).Adj x₂ y₂ →
        c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))).card ≤
      (k.choose 2).choose 2 * (m * t ^ 2 * n ^ (k - 2)) := by
  let EP := (⊤ : SimpleGraph (Fin k)).edgeFinset.powersetCard 2
  have hEP_card : EP.card = (k.choose 2).choose 2 := by
    rw [Finset.card_powersetCard, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hsub : ((Finset.univ : Finset (Fin k → Fin n)).filter fun f =>
      Function.Injective f ∧ ¬ (∀ x₁ y₁ x₂ y₂ : Fin k, (⊤ : SimpleGraph (Fin k)).Adj x₁ y₁ →
        (⊤ : SimpleGraph (Fin k)).Adj x₂ y₂ →
        c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))) ⊆
      EP.biUnion fun S => Finset.univ.filter fun f : Fin k → Fin n =>
        Function.Injective f ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hnr⟩
    push Not at hnr
    rcases hnr with ⟨x₁, y₁, x₂, y₂, h1, h2, hcol, hne⟩
    have hm1 : s(x₁, y₁) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset := SimpleGraph.mem_edgeFinset.mpr h1
    have hm2 : s(x₂, y₂) ∈ (⊤ : SimpleGraph (Fin k)).edgeFinset := SimpleGraph.mem_edgeFinset.mpr h2
    refine Finset.mem_biUnion.mpr ⟨{s(x₁, y₁), s(x₂, y₂)},
      Finset.mem_powersetCard.mpr ⟨fun e he => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl <;> assumption, Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, s(x₁, y₁), by simp, s(x₂, y₂), by simp, hne, hcol⟩⟩
  have hsingle : ∀ S ∈ EP,
      (Finset.univ.filter fun f : Fin k → Fin n =>
        Function.Injective f ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f)).card ≤
      m * t ^ 2 * n ^ (k - 2) := by
    intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨e₁, e₂, hne, rfl⟩
    let a := e₁.out.1; let b := e₁.out.2
    have he1_eq : s(a, b) = e₁ := Quot.out_eq e₁
    have hab : a ≠ b := by
      have hm := (Finset.mem_powersetCard.mp hS).1 (by simp : e₁ ∈ {e₁, e₂})
      rw [← he1_eq] at hm; exact SimpleGraph.mem_edgeFinset.mp hm
    let x := e₂.out.1; let y := e₂.out.2
    have he2_eq : s(x, y) = e₂ := Quot.out_eq e₂
    have hxy : x ≠ y := by
      have hm := (Finset.mem_powersetCard.mp hS).1 (by simp : e₂ ∈ {e₁, e₂})
      rw [← he2_eq] at hm; exact SimpleGraph.mem_edgeFinset.mp hm
    have hne_s : s(a, b) ≠ s(x, y) := by rwa [he1_eq, he2_eq]
    have hsub_pair : (Finset.univ.filter fun f : Fin k → Fin n =>
        Function.Injective f ∧ ∃ u ∈ ({e₁, e₂} : Finset _), ∃ v ∈ ({e₁, e₂} : Finset _), u ≠ v ∧
          Sym2.lift ⟨c.color, c.symm⟩ (u.map f) = Sym2.lift ⟨c.color, c.symm⟩ (v.map f)) ⊆
        Finset.univ.biUnion fun col : Fin m =>
          Finset.univ.filter fun f : Fin k → Fin n =>
            f a ≠ f b ∧ c.color (f a) (f b) = col ∧ f x ≠ f y ∧ c.color (f x) (f y) = col := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, u, hu, v, hv, huv, hcol⟩
      have heq_c : c.color (f a) (f b) = c.color (f x) (f y) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        have h1' : Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = c.color (f a) (f b) := by rw [← he1_eq]; rfl
        have h2' : Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f) = c.color (f x) (f y) := by rw [← he2_eq]; rfl
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · rw [← h1', ← h2']; exact hcol
        · rw [← h1', ← h2']; exact hcol.symm
        · exact (huv rfl).elim
      exact Finset.mem_biUnion.mpr ⟨c.color (f a) (f b), Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj.ne hab, rfl, hinj.ne hxy, heq_c.symm⟩⟩
    have hfix_col : ∀ col : Fin m,
        (Finset.univ.filter fun f : Fin k → Fin n =>
          f a ≠ f b ∧ c.color (f a) (f b) = col ∧ f x ≠ f y ∧ c.color (f x) (f y) = col).card ≤
        n ^ (k - 2) * t ^ 2 := by
      intro col
      have ⟨q₂, p₂, hqp₂, hp₂_a, hp₂_b, hpair₂⟩ : ∃ q p : Fin k, q ≠ p ∧ p ≠ a ∧ p ≠ b ∧ s(q, p) = s(x, y) := by
        by_cases hxa : x = a
        · refine ⟨x, y, hxy, ?_, ?_, rfl⟩
          · intro h; exact hxy (hxa.trans h.symm)
          · intro h; exact hne_s (by rw [hxa, h])
        · by_cases hxb : x = b
          · refine ⟨x, y, hxy, ?_, ?_, rfl⟩
            · intro h; exact hne_s (by rw [hxb, h, Sym2.eq_swap])
            · intro h; exact hxy (hxb.trans h.symm)
          · exact ⟨y, x, hxy.symm, hxa, hxb, Sym2.eq_swap⟩
      have ⟨a₀, b₀, hp0_s, ha0b0, hq2_b0, ha0_p2, hb0_p2⟩ :
          ∃ a₀ b₀ : Fin k, s(a₀, b₀) = s(a, b) ∧ a₀ ≠ b₀ ∧ q₂ ≠ b₀ ∧ a₀ ≠ p₂ ∧ b₀ ≠ p₂ := by
        by_cases hqb : q₂ = b
        · exact ⟨b, a, Sym2.eq_swap, hab.symm, hqb ▸ hab.symm, Ne.symm hp₂_b, Ne.symm hp₂_a⟩
        · exact ⟨a, b, rfl, hab, hqb, Ne.symm hp₂_a, Ne.symm hp₂_b⟩
      let R : Finset (Fin k) := (Finset.univ.erase b₀).erase p₂
      have hR_card : R.card = k - 2 := by
        have hm : p₂ ∈ Finset.univ.erase b₀ := Finset.mem_erase.mpr ⟨hb0_p2.symm, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem (Finset.mem_univ b₀),
            Finset.card_univ, Fintype.card_fin]; omega
      have ha₀R : a₀ ∈ R := Finset.mem_erase.mpr ⟨ha0_p2, Finset.mem_erase.mpr ⟨ha0b0, Finset.mem_univ _⟩⟩
      let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
        c.colorNeighbors (g ⟨a₀, ha₀R⟩) col ×ˢ
        c.colorNeighbors (if h : q₂ = b₀ then g ⟨a₀, ha₀R⟩ else g ⟨q₂, Finset.mem_erase.mpr ⟨hqp₂, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩) col
      have hT_card : T.card = n ^ (k - 2) * t ^ 2 := by
        rw [Finset.card_sigma]
        have hf : ∀ g : R → Fin n,
            (c.colorNeighbors (g ⟨a₀, ha₀R⟩) col ×ˢ
              c.colorNeighbors (if h : q₂ = b₀ then g ⟨a₀, ha₀R⟩ else g ⟨q₂, Finset.mem_erase.mpr ⟨hqp₂, Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩⟩⟩) col).card = t ^ 2 :=
          fun g => by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq]
        simp [hf, hR_card]
      rw [← hT_card]
      refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f b₀, f p₂)⟩)
        (fun f hf => by
          rcases (Finset.mem_filter.mp hf).2 with ⟨hn1, hc1, hn2, hc2⟩
          have h1' : f a₀ ≠ f b₀ ∧ c.color (f a₀) (f b₀) = col := by
            rcases Sym2.eq_iff.mp hp0_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact ⟨hn1, hc1⟩
            · rw [h1, h2]; exact ⟨hn1.symm, (c.symm _ _).trans hc1⟩
          have h2' : f q₂ ≠ f p₂ ∧ c.color (f q₂) (f p₂) = col := by
            rcases Sym2.eq_iff.mp hpair₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [h1, h2]; exact ⟨hn2, hc2⟩
            · rw [h1, h2]; exact ⟨hn2.symm, (c.symm _ _).trans hc2⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨c.mem_colorNeighbors.mpr ⟨h1'.1.symm, h1'.2⟩, ?_⟩⟩
          simp only [dif_neg hq2_b0]
          exact c.mem_colorNeighbors.mpr ⟨h2'.1.symm, h2'.2⟩)
        (fun f₁ _ f₂ _ heq => by
          have hfR : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
          have hfP : (f₁ b₀, f₁ p₂) = (f₂ b₀, f₂ p₂) := eq_of_heq (Sigma.mk.inj heq).2
          funext i
          by_cases hib : i = b₀
          · exact hib ▸ congrArg Prod.fst hfP
          · by_cases hip : i = p₂
            · exact hip ▸ congrArg Prod.snd hfP
            · exact congrFun hfR ⟨i, Finset.mem_erase.mpr ⟨hip, Finset.mem_erase.mpr ⟨hib, Finset.mem_univ _⟩⟩⟩)
    calc _ ≤ ∑ col : Fin m, (Finset.univ.filter fun f : Fin k → Fin n =>
            f a ≠ f b ∧ c.color (f a) (f b) = col ∧ f x ≠ f y ∧ c.color (f x) (f y) = col).card :=
          (Finset.card_le_card hsub_pair).trans Finset.card_biUnion_le
      _ ≤ ∑ _col : Fin m, (n ^ (k - 2) * t ^ 2) := Finset.sum_le_sum fun col _ => hfix_col col
      _ = m * t ^ 2 * n ^ (k - 2) := by simp [Finset.sum_const, smul_eq_mul]; ring
  calc _ ≤ ∑ S ∈ EP, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ EP, (m * t ^ 2 * n ^ (k - 2)) := Finset.sum_le_sum hsingle
    _ = (k.choose 2).choose 2 * (m * t ^ 2 * n ^ (k - 2)) := by
        rw [Finset.sum_const, smul_eq_mul, hEP_card]

/-- Decompose `graphHoms (deleteTwoEdges ⊤ 0 1 2 3) (colorSubgraph c W)` into non-injective,
non-rainbow, and `∑_{α, β} |RainCompletions2 c ⊤ 0 1 2 3 W α β|`. -/
private lemma card_hom_del2_le_sum_rc2_plus_err {n m t k : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (W : Finset (Fin m)) :
    (graphHoms (deleteTwoEdges (⊤ : SimpleGraph (Fin k))
      ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩) (colorSubgraph c W)).card ≤
    (∑ α : Fin m, ∑ β : Fin m,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ W α β).card) +
    k.choose 2 * n ^ (k - 1) +
    (k.choose 2).choose 2 * (m * t ^ 2 * n ^ (k - 2)) := by
  let F : SimpleGraph (Fin k) := ⊤
  let u₀ : Fin k := ⟨0, by omega⟩; let w₀ : Fin k := ⟨1, by omega⟩
  let u₁ : Fin k := ⟨2, by omega⟩; let w₁ : Fin k := ⟨3, by omega⟩
  let Homs := graphHoms (deleteTwoEdges F u₀ w₀ u₁ w₁) (colorSubgraph c W)
  let B_ni := (Finset.univ : Finset (Fin k → Fin n)).filter fun f => ¬ Function.Injective f
  let B_nr := (Finset.univ : Finset (Fin k → Fin n)).filter fun f =>
    Function.Injective f ∧ ¬ (∀ x₁ y₁ x₂ y₂ : Fin k, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))
  let Good := (Finset.univ : Finset (Fin m)).biUnion fun α =>
    (Finset.univ : Finset (Fin m)).biUnion fun β =>
      RainCompletions2 c F u₀ w₀ u₁ w₁ W α β
  have hsub : Homs ⊆ Good ∪ B_ni ∪ B_nr := fun f hf => by
    have hfa := (Finset.mem_filter.mp hf).2
    by_cases hinj : Function.Injective f
    · by_cases hrain : ∀ x₁ y₁ x₂ y₂ : Fin k, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
          c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨c.color (f u₀) (f w₀), Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨c.color (f u₁) (f w₁), Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, rfl, rfl,
                fun x y hxy => (hfa x y hxy).2, hrain⟩⟩⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hrain⟩)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))
  have hgood : Good.card ≤ ∑ α : Fin m, ∑ β : Fin m, (RainCompletions2 c F u₀ w₀ u₁ w₁ W α β).card :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
  have hni : B_ni.card ≤ k.choose 2 * n ^ (k - 1) := card_nonInjective_le (by omega)
  have hnr : B_nr.card ≤ (k.choose 2).choose 2 * (m * t ^ 2 * n ^ (k - 2)) := card_nonRainbow_top_le hk c
  have h1 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  exact h1.trans (Nat.add_le_add (Nat.add_le_add hgood hni) hnr)

/-- **6-category König sum bound** at a frozen round `ℓ`. -/
private lemma frozen_round_konig_sum_le {n m t k s T₁ T₂ q QV M_cap2 : ℕ} (hk : 4 ≤ k)
    (c : BalancedColoring n m t) (P : Fin s → (Fin k ↪ Fin n))
    (hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P)
    (st : Aug2State c P hP T₁ T₂ q QV)
    (hno_WW : ∀ α ∈ st.W, ∀ β ∈ st.W,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card ≤ T₂)
    (hM_cap : ∀ α β : Fin m,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card ≤ M_cap2)
    (S_new A_new : Finset (Fin s)) (M_new : Finset (Fin s × Fin s))
    (hS_eq : S_new = (Finset.univ \ st.B_act).filter fun i =>
      ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i),
        T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card)
    (hA_eq : A_new = M_new.image Prod.fst ∪ M_new.image Prod.snd)
    (hA_card : A_new.card = 2 * M_new.card)
    (hM_mem : ∀ p ∈ M_new, p.1 ∈ (Finset.univ \ st.B_act) \ S_new ∧
      p.2 ∈ (Finset.univ \ st.B_act) \ S_new ∧ p.1 ≠ p.2)
    (hM_max : ∀ i ∈ (Finset.univ \ st.B_act) \ S_new, ∀ j ∈ (Finset.univ \ st.B_act) \ S_new, i ≠ j →
      (∀ p ∈ M_new, i ≠ p.1 ∧ i ≠ p.2) → (∀ p ∈ M_new, j ≠ p.1 ∧ j ≠ p.2) →
      ¬ Rel2 hk c P st.W T₂ i j) :
    let B_rem := ((Finset.univ \ st.B_act) \ S_new) \ A_new
    (∑ α : Fin m, ∑ β : Fin m,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card) ≤
    2 * (st.S_cum + 2 * st.A_cum) * m * M_cap2 +
    2 * ((S_new.card + 2 * M_new.card) * k.choose 2) * m * M_cap2 +
    2 * m * T₁ +
    m * k.choose 2 * M_cap2 +
    B_rem.card ^ 2 * k.choose 2 * M_cap2 +
    2 * m ^ 2 * T₂ := by
  let F : SimpleGraph (Fin k) := ⊤
  let u₀ : Fin k := ⟨0, by omega⟩; let w₀ : Fin k := ⟨1, by omega⟩
  let u₁ : Fin k := ⟨2, by omega⟩; let w₁ : Fin k := ⟨3, by omega⟩
  let U (i : Fin s) := edgeColorSet c F (P i)
  have hU_card : ∀ i : Fin s, (U i).card = k.choose 2 := fun i => card_edgeColorSet_top c (P i) (hP.1 i)
  let B_rem := ((Finset.univ \ st.B_act) \ S_new) \ A_new
  let C_W := st.W
  let C_L := (unusedColors c F P ∪ st.B_act.biUnion U) \ st.W
  let C_SA := (S_new ∪ A_new).biUnion U
  let C_R := B_rem.biUnion U
  let RC (p : Fin m × Fin m) := (RainCompletions2 c F u₀ w₀ u₁ w₁ st.W p.1 p.2).card
  have hsum_prod : (∑ α : Fin m, ∑ β : Fin m, RC (α, β)) = ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ, RC p := by
    rw [Finset.sum_product]
  have hC_L_card : C_L.card = st.S_cum + 2 * st.A_cum := by
    have hdj : Disjoint (unusedColors c F P) (st.B_act.biUnion U) :=
      Finset.disjoint_left.mpr fun col hW hBU => by
        rcases Finset.mem_biUnion.mp hBU with ⟨j, _, hU⟩
        exact (Finset.mem_sdiff.mp hW).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hU⟩)
    have hun_card : (unusedColors c F P ∪ st.B_act.biUnion U).card =
        (unusedColors c F P).card + st.B_act.card * k.choose 2 := by
      rw [Finset.card_union_of_disjoint hdj,
          Finset.card_biUnion (fun i _ j _ hne => hP.2.2 i j hne),
          Finset.sum_congr rfl fun i _ => hU_card i, Finset.sum_const, smul_eq_mul]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr st.hW_sub, hun_card, st.hW_card, ← st.hSA_eq]
    have he2 : 2 ≤ k.choose 2 := le_trans (by decide) ((by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk)
    apply Nat.sub_eq_of_eq_add
    have h1 : (k.choose 2 - 1) * st.S_cum + st.S_cum = st.S_cum * k.choose 2 := by
      calc (k.choose 2 - 1) * st.S_cum + st.S_cum = ((k.choose 2 - 1) + 1) * st.S_cum := by ring
        _ = k.choose 2 * st.S_cum := by rw [Nat.sub_add_cancel (by omega)]
        _ = st.S_cum * k.choose 2 := mul_comm _ _
    have h2 : (k.choose 2 - 2) * st.A_cum + 2 * st.A_cum = st.A_cum * k.choose 2 := by
      calc (k.choose 2 - 2) * st.A_cum + 2 * st.A_cum = ((k.choose 2 - 2) + 2) * st.A_cum := by ring
        _ = k.choose 2 * st.A_cum := by rw [Nat.sub_add_cancel he2]
        _ = st.A_cum * k.choose 2 := mul_comm _ _
    linarith
  have hC_SA_card : C_SA.card = (S_new.card + 2 * M_new.card) * k.choose 2 := by
    have hdj_SA : Disjoint S_new A_new := Finset.disjoint_left.mpr fun i h1 h2 => by
      rw [hA_eq] at h2
      rcases Finset.mem_union.mp h2 with h | h
      · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩; exact (Finset.mem_sdiff.mp (hM_mem p hp).1).2 h1
      · rcases Finset.mem_image.mp h with ⟨p, hp, rfl⟩; exact (Finset.mem_sdiff.mp (hM_mem p hp).2.1).2 h1
    rw [Finset.card_biUnion (fun i _ j _ hne => hP.2.2 i j hne),
        Finset.sum_congr rfl fun i _ => hU_card i, Finset.sum_const, smul_eq_mul,
        Finset.card_union_of_disjoint hdj_SA, hA_card]
  have hcover_col : ∀ col : Fin m, col ∈ C_W ∨ col ∈ C_L ∨ col ∈ C_SA ∨ col ∈ C_R := by
    intro col
    by_cases hW : col ∈ st.W
    · exact Or.inl hW
    · by_cases hU0 : col ∈ unusedColors c F P
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hU0, hW⟩))
      · have hused : ∃ i : Fin s, col ∈ U i := by
          unfold unusedColors at hU0
          have hmem : col ∈ Finset.univ.biUnion U := by
            by_contra hn; exact hU0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
          rcases Finset.mem_biUnion.mp hmem with ⟨i, _, hi⟩; exact ⟨i, hi⟩
        rcases hused with ⟨i, hi⟩
        by_cases hiB : i ∈ st.B_act
        · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiB, hi⟩), hW⟩))
        · by_cases hiS : i ∈ S_new
          · exact Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_union_left _ hiS, hi⟩)))
          · by_cases hiA : i ∈ A_new
            · exact Or.inr (Or.inr (Or.inl (Finset.mem_biUnion.mpr ⟨i, Finset.mem_union_right _ hiA, hi⟩)))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_biUnion.mpr
                ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiB⟩, hiS⟩, hiA⟩, hi⟩)))
  let E_WW := C_W ×ˢ C_W
  let E_L := (C_L ×ˢ (Finset.univ : Finset (Fin m))) ∪ ((Finset.univ : Finset (Fin m)) ×ˢ C_L)
  let E_SA := (C_SA ×ˢ (Finset.univ : Finset (Fin m))) ∪ ((Finset.univ : Finset (Fin m)) ×ˢ C_SA)
  let E_WR := C_W ×ˢ C_R
  let E_RW := C_R ×ˢ C_W
  let E_RR := C_R ×ˢ C_R
  have hcov : (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ ⊆ E_WW ∪ E_L ∪ E_SA ∪ E_WR ∪ E_RW ∪ E_RR := by
    intro ⟨α, β⟩ _
    rcases hcover_col α with hα | hα | hα | hα
    · rcases hcover_col β with hβ | hβ | hβ | hβ
      · simp [E_WW, hα, hβ]
      · simp [E_L, hβ]
      · simp [E_SA, hβ]
      · simp [E_WR, hα, hβ]
    · simp [E_L, hα]
    · simp [E_SA, hα]
    · rcases hcover_col β with hβ | hβ | hβ | hβ
      · simp [E_RW, hα, hβ]
      · simp [E_L, hβ]
      · simp [E_SA, hβ]
      · simp [E_RR, hα, hβ]
  have h1_WW : ∑ p ∈ E_WW, RC p ≤ m ^ 2 * T₂ := by
    calc ∑ p ∈ E_WW, RC p ≤ ∑ _p ∈ E_WW, T₂ :=
          Finset.sum_le_sum fun p hp => hno_WW p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2
      _ = E_WW.card * T₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m ^ 2 * T₂ := Nat.mul_le_mul_right _ (by
          rw [Finset.card_product, ← sq]
          exact Nat.pow_le_pow_left ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) 2)
  have h2_L : ∑ p ∈ E_L, RC p ≤ 2 * (st.S_cum + 2 * st.A_cum) * m * M_cap2 := by
    calc ∑ p ∈ E_L, RC p ≤ ∑ _p ∈ E_L, M_cap2 := Finset.sum_le_sum fun p _ => hM_cap p.1 p.2
      _ = E_L.card * M_cap2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * C_L.card * m) * M_cap2 := Nat.mul_le_mul_right _ (by
          have h := Finset.card_union_le (C_L ×ˢ (Finset.univ : Finset (Fin m))) ((Finset.univ : Finset (Fin m)) ×ˢ C_L)
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h; nlinarith)
      _ = _ := by rw [hC_L_card]
  have h4_SA : ∑ p ∈ E_SA, RC p ≤ 2 * ((S_new.card + 2 * M_new.card) * k.choose 2) * m * M_cap2 := by
    calc ∑ p ∈ E_SA, RC p ≤ ∑ _p ∈ E_SA, M_cap2 := Finset.sum_le_sum fun p _ => hM_cap p.1 p.2
      _ = E_SA.card * M_cap2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * C_SA.card * m) * M_cap2 := Nat.mul_le_mul_right _ (by
          have h := Finset.card_union_le (C_SA ×ˢ (Finset.univ : Finset (Fin m))) ((Finset.univ : Finset (Fin m)) ×ˢ C_SA)
          rw [Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin] at h; nlinarith)
      _ = _ := by rw [hC_SA_card]
  have hRC1_R : ∀ β ∈ C_R, (RainCompletions c F u₀ w₀ st.W β).card ≤ T₁ := by
    intro β hβ
    rcases Finset.mem_biUnion.mp hβ with ⟨i, hi, hβi⟩
    have hi_f : i ∈ Finset.univ \ st.B_act := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).1
    have hi_nS : i ∉ S_new := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi).1).2
    by_contra hgt; push Not at hgt
    exact hi_nS (by rw [hS_eq]; exact Finset.mem_filter.mpr ⟨hi_f, β, hβi, hgt⟩)
  have h3_WR : ∑ p ∈ E_WR, RC p ≤ m * T₁ := by
    rw [Finset.sum_product, Finset.sum_comm]
    calc ∑ β ∈ C_R, ∑ α ∈ C_W, RC (α, β)
        ≤ ∑ β ∈ C_R, (RainCompletions c F u₁ w₁ st.W β).card :=
          Finset.sum_le_sum fun β _ => sum_rainCompletions2_in_W_le_RC1 c F u₀ w₀ u₁ w₁ st.W β
      _ = ∑ β ∈ C_R, (RainCompletions c F u₀ w₀ st.W β).card :=
          Finset.sum_congr rfl fun β _ => card_rc1_top_swap hk c st.W β
      _ ≤ ∑ _β ∈ C_R, T₁ := Finset.sum_le_sum hRC1_R
      _ = C_R.card * T₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * T₁ := Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have h3_RW : ∑ p ∈ E_RW, RC p ≤ m * T₁ := by
    rw [Finset.sum_product]
    calc ∑ α ∈ C_R, ∑ β ∈ C_W, RC (α, β)
        = ∑ α ∈ C_R, ∑ β ∈ C_W, RC (β, α) :=
          Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ =>
            card_rainCompletions2_top_symm hk c st.W α β
      _ ≤ ∑ α ∈ C_R, (RainCompletions c F u₁ w₁ st.W α).card :=
          Finset.sum_le_sum fun α _ => sum_rainCompletions2_in_W_le_RC1 c F u₀ w₀ u₁ w₁ st.W α
      _ = ∑ α ∈ C_R, (RainCompletions c F u₀ w₀ st.W α).card :=
          Finset.sum_congr rfl fun α _ => card_rc1_top_swap hk c st.W α
      _ ≤ ∑ _α ∈ C_R, T₁ := Finset.sum_le_sum hRC1_R
      _ = C_R.card * T₁ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ m * T₁ := Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m))
  have h56_RR : ∑ p ∈ E_RR, RC p ≤ m * k.choose 2 * M_cap2 + B_rem.card ^ 2 * k.choose 2 * M_cap2 + m ^ 2 * T₂ := by
    have hpw : (B_rem : Set (Fin s)).PairwiseDisjoint U := fun i _ j _ hne => hP.2.2 i j hne
    -- Fix: sum_comm order
    have hsplit_ok : ∑ p ∈ E_RR, RC p = ∑ i ∈ B_rem, ∑ j ∈ B_rem, ∑ α ∈ U i, ∑ β ∈ U j, RC (α, β) := by
      rw [Finset.sum_product, Finset.sum_biUnion hpw]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ∑ α ∈ U i, ∑ β ∈ C_R, RC (α, β) = ∑ α ∈ U i, ∑ j ∈ B_rem, ∑ β ∈ U j, RC (α, β) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_biUnion hpw
      rw [this, Finset.sum_comm]
    rw [hsplit_ok]
    have hpair : ∀ i ∈ B_rem, ∀ j ∈ B_rem,
        ∑ α ∈ U i, ∑ β ∈ U j, RC (α, β) ≤
          (if i = j then k.choose 2 ^ 2 * M_cap2
           else k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) := by
      intro i hi j hj
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        calc ∑ α ∈ U j, ∑ β ∈ U j, RC (α, β) ≤ ∑ _α ∈ U j, ∑ _β ∈ U j, M_cap2 :=
              Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => hM_cap α β
          _ = k.choose 2 ^ 2 * M_cap2 := by
              simp [Finset.sum_const, smul_eq_mul, hU_card j]; ring
      · simp only [if_neg hij]
        let H := (U i ×ˢ U j).filter fun p => T₂ < RC p
        have hnu : ∀ p ∈ H, ∀ q' ∈ H, p.1 = q'.1 ∨ p.2 = q'.2 := by
          intro p hp q' hq'; by_contra hne; push Not at hne
          have hno := hM_max i (Finset.mem_sdiff.mp hi).1 j (Finset.mem_sdiff.mp hj).1 hij
            (fun r hr => ⟨fun h => (Finset.mem_sdiff.mp hi).2 (by rw [hA_eq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, h.symm⟩)),
                          fun h => (Finset.mem_sdiff.mp hi).2 (by rw [hA_eq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, h.symm⟩))⟩)
            (fun r hr => ⟨fun h => (Finset.mem_sdiff.mp hj).2 (by rw [hA_eq]; exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, h.symm⟩)),
                          fun h => (Finset.mem_sdiff.mp hj).2 (by rw [hA_eq]; exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, hr, h.symm⟩))⟩)
          exact hno ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
                     p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2,
                     q'.1, (Finset.mem_product.mp (Finset.mem_filter.mp hq').1).1,
                     q'.2, (Finset.mem_product.mp (Finset.mem_filter.mp hq').1).2,
                     hne.1, hne.2, (Finset.mem_filter.mp hp).2, (Finset.mem_filter.mp hq').2⟩
        have hH_card : H.card ≤ k.choose 2 := by
          have := konig_bipartite_nu_le_one (U i) (U j) H (Finset.filter_subset _ _) hnu
          rwa [hU_card i, hU_card j, max_self] at this
        have hsum_eq : ∑ α ∈ U i, ∑ β ∈ U j, RC (α, β) = ∑ p ∈ U i ×ˢ U j, RC p := (Finset.sum_product _ _ _).symm
        rw [hsum_eq, ← Finset.sum_filter_add_sum_filter_not (U i ×ˢ U j) (fun p => T₂ < RC p)]
        have h1 : ∑ p ∈ H, RC p ≤ k.choose 2 * M_cap2 :=
          (Finset.sum_le_sum fun p _ => hM_cap p.1 p.2).trans (by rw [Finset.sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hH_card)
        have h2 : ∑ p ∈ (U i ×ˢ U j).filter (fun p => ¬ T₂ < RC p), RC p ≤ k.choose 2 ^ 2 * T₂ :=
          (Finset.sum_le_sum fun p hp => Nat.le_of_not_lt (Finset.mem_filter.mp hp).2).trans
            (by rw [Finset.sum_const, smul_eq_mul]
                exact Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans
                  (by rw [Finset.card_product, hU_card i, hU_card j, sq])))
        exact Nat.add_le_add h1 h2
    have hBe_le : B_rem.card * k.choose 2 ≤ m := by
      have hcard_R : C_R.card = B_rem.card * k.choose 2 := by
        rw [Finset.card_biUnion hpw, Finset.sum_congr rfl fun i _ => hU_card i, Finset.sum_const, smul_eq_mul]
      rw [← hcard_R]; exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    calc ∑ i ∈ B_rem, ∑ j ∈ B_rem, ∑ α ∈ U i, ∑ β ∈ U j, RC (α, β)
        ≤ ∑ i ∈ B_rem, ∑ j ∈ B_rem, (if i = j then k.choose 2 ^ 2 * M_cap2 else k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) :=
          Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hpair i hi j hj
      _ ≤ ∑ i ∈ B_rem, (k.choose 2 ^ 2 * M_cap2 + B_rem.card * (k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂)) :=
          Finset.sum_le_sum fun i hi => by
            have hd : ∑ j ∈ B_rem, (if i = j then k.choose 2 ^ 2 * M_cap2 else 0) = k.choose 2 ^ 2 * M_cap2 := by
              simp [hi]
            have ho : ∑ j ∈ B_rem, (if i = j then 0 else k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) ≤
                B_rem.card * (k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) :=
              (Finset.sum_le_sum fun j _ => by split_ifs <;> [exact Nat.zero_le _; exact le_rfl]).trans
                (by simp [Finset.sum_const, smul_eq_mul])
            have heq : ∀ j, (if i = j then k.choose 2 ^ 2 * M_cap2 else k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) =
                (if i = j then k.choose 2 ^ 2 * M_cap2 else 0) + (if i = j then 0 else k.choose 2 * M_cap2 + k.choose 2 ^ 2 * T₂) :=
              fun j => by split_ifs <;> simp
            simp_rw [heq]; rw [Finset.sum_add_distrib, hd]; exact Nat.add_le_add_left ho _
      _ = B_rem.card * k.choose 2 * k.choose 2 * M_cap2 + B_rem.card ^ 2 * k.choose 2 * M_cap2 +
          (B_rem.card * k.choose 2) ^ 2 * T₂ := by simp [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ m * k.choose 2 * M_cap2 + B_rem.card ^ 2 * k.choose 2 * M_cap2 + m ^ 2 * T₂ := by
          have h1 := Nat.mul_le_mul_right M_cap2 (Nat.mul_le_mul_right (k.choose 2) hBe_le)
          have h2 := Nat.mul_le_mul_right T₂ (Nat.pow_le_pow_left hBe_le 2)
          omega
  rw [hsum_prod]
  have htot := Finset.sum_le_sum_of_subset (f := RC) hcov
  have hsu : ∀ (A B : Finset (Fin m × Fin m)), ∑ p ∈ A ∪ B, RC p ≤ ∑ p ∈ A, RC p + ∑ p ∈ B, RC p :=
    fun A B => by
      have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := RC)
      omega
  have hu1 := hsu (E_WW ∪ E_L ∪ E_SA ∪ E_WR ∪ E_RW) E_RR
  have hu2 := hsu (E_WW ∪ E_L ∪ E_SA ∪ E_WR) E_RW
  have hu3 := hsu (E_WW ∪ E_L ∪ E_SA) E_WR
  have hu4 := hsu (E_WW ∪ E_L) E_SA
  have hu5 := hsu E_WW E_L
  have hchain : ∑ p ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ, RC p ≤
      ∑ p ∈ E_WW, RC p + ∑ p ∈ E_L, RC p + ∑ p ∈ E_SA, RC p +
      ∑ p ∈ E_WR, RC p + ∑ p ∈ E_RW, RC p + ∑ p ∈ E_RR, RC p := by omega
  have hmid : ∑ p ∈ E_WR, RC p + ∑ p ∈ E_RW, RC p ≤ 2 * m * T₁ := by linarith
  have hT2 : m ^ 2 * T₂ + m ^ 2 * T₂ = 2 * m ^ 2 * T₂ := by ring
  linarith

/-! ### Section 4b: Master 2-Edge Iterated Packing Theorems (`K_4` and `K_k`, `k ≥ 5`) -/

/-- Exact ratio monotonicity for `k ≥ 5`: if `0 < ρ₁ ≤ ρ₂` and `(k-4) < (k-3) * ρ₁`,
then `((k-3)ρ₁ - (k-4))³ / ρ₁ ≤ ((k-3)ρ₂ - (k-4))³ / ρ₂`. -/
private lemma clique_del2_ratio_mono {k : ℕ} (hk : 5 ≤ k) {ρ₁ ρ₂ : ℝ}
    (hρ₁ : 0 < ρ₁) (hle : ρ₁ ≤ ρ₂)
    (hpos : 0 < ((k - 3 : ℕ) : ℝ) * ρ₁ - ((k - 4 : ℕ) : ℝ)) :
    (((k - 3 : ℕ) : ℝ) * ρ₁ - ((k - 4 : ℕ) : ℝ)) ^ 3 / ρ₁ ≤
      (((k - 3 : ℕ) : ℝ) * ρ₂ - ((k - 4 : ℕ) : ℝ)) ^ 3 / ρ₂ := by
  have hk3 : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
  have hk4 : (0 : ℝ) ≤ ((k - 4 : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_le (k - 4))
  have hρ₂ : 0 < ρ₂ := hρ₁.trans_le hle
  set δ₁ := ((k - 3 : ℕ) : ℝ) * ρ₁ - ((k - 4 : ℕ) : ℝ)
  set δ₂ := ((k - 3 : ℕ) : ℝ) * ρ₂ - ((k - 4 : ℕ) : ℝ)
  have hδle : δ₁ ≤ δ₂ := by dsimp [δ₁, δ₂]; nlinarith
  have hrat : δ₁ / ρ₁ ≤ δ₂ / ρ₂ := by
    rw [div_le_div_iff₀ hρ₁ hρ₂]; dsimp [δ₁, δ₂]; nlinarith
  have hsq : δ₁ ^ 2 ≤ δ₂ ^ 2 := by nlinarith
  calc δ₁ ^ 3 / ρ₁ = δ₁ ^ 2 * (δ₁ / ρ₁) := by ring
    _ ≤ δ₂ ^ 2 * (δ₂ / ρ₂) := mul_le_mul hsq hrat (by positivity) (by positivity)
    _ = δ₂ ^ 3 / ρ₂ := by ring

/-- Elementary cube lower bound: if `0 ≤ ε ≤ b`, then `b^3 - 3 * b^2 * ε ≤ (b - ε)^3`. -/
private lemma cube_sub_ge {b ε : ℝ} (hε0 : 0 ≤ ε) (hεb : ε ≤ b) :
    b ^ 3 - 3 * b ^ 2 * ε ≤ (b - ε) ^ 3 := by
  have h := mul_nonneg hε0 (show 0 ≤ 3 * b * ε - ε ^ 2 by nlinarith)
  linarith

/-- Pure scalar contradiction lemma for `two_edge_iterated_packing_K4` (zero `Aug2State` context). -/
private lemma k4_frozen_contra_real (ρ₀ gap : ℝ)
    (m t n s L Q_top QV_top W_card S_cum A_cum S_new_card M_new_card B_rem_card : ℕ)
    (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) (hgap : 0 < gap)
    (hm_pos : 0 < m) (ht_pos : 0 < t) (hn_eq : n = m * t + 1) (hL_pos : 1 ≤ L)
    (hs_le_m : s ≤ m) (hW_le_m : W_card ≤ m)
    (hs6_le_m : (s : ℝ) * 6 ≤ (1 - ρ₀) * (m : ℝ))
    (hW_card : W_card = (m - s * 6) + 5 * S_cum + 4 * A_cum)
    (hSA_le_s : S_cum + A_cum ≤ s)
    (hsum_le_s : S_cum + A_cum + B_rem_card ≤ s)
    (hSA_bound : L * ((S_new_card + 2 * M_new_card) * 6) ≤ 2 * m)
    (hL_err : (4 : ℝ) / (L : ℝ) ≤ gap / 8)
    (hm_err : (250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) ≤ gap / 4)
    (ht_err : (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ)) ≤ gap / 4)
    (hpoly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 - ρ₀ →
      (2 / 3 : ℝ) * x + (1 / 6 : ℝ) * (1 - ρ₀ - x) ^ 2 + gap ≤ (ρ₀ + (2 / 3 : ℝ) * x) ^ 3)
    (hchain_nat : (W_card * t) ^ 4 ≤
      2 * (S_cum + 2 * A_cum) * m * (W_card * n * t ^ 3) +
      2 * ((S_new_card + 2 * M_new_card) * 6) * m * (W_card * n * t ^ 3) +
      2 * m * ((s * 4 + QV_top) * (4 * n ^ 2 * t) + Q_top * (5 * n ^ 2 * t ^ 2)) +
      m * 6 * (W_card * n * t ^ 3) +
      B_rem_card ^ 2 * 6 * (W_card * n * t ^ 3) +
      2 * m ^ 2 * ((s * 4 + QV_top) * (4 * n * t ^ 2) + Q_top * (4 * n * t ^ 3)) +
      6 * n ^ 3 + 15 * (m * t ^ 2 * n ^ 2)) : False := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have hnr : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
    have hmt1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast (Nat.mul_pos hm_pos ht_pos)
    linarith
  have hs6_nat : s * 6 ≤ m := by
    have : ((s * 6 : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      linarith [hs6_le_m, mul_nonneg hρ₀.le hm_r.le]
    exact_mod_cast this
  have hW_ge_ρ0 : ρ₀ * (m : ℝ) ≤ (W_card : ℝ) := by
    have h0r : ((m - s * 6 : ℕ) : ℝ) ≤ (W_card : ℝ) := by exact_mod_cast (show m - s * 6 ≤ W_card by omega)
    rw [Nat.cast_sub hs6_nat, Nat.cast_mul, Nat.cast_ofNat] at h0r
    linarith
  have hW_pos_r : (0 : ℝ) < (W_card : ℝ) := lt_of_lt_of_le (by positivity) hW_ge_ρ0
  let M_cap2 : ℝ := (W_card : ℝ) * (n : ℝ) * (t : ℝ) ^ 3
  have hM_pos : 0 < M_cap2 := by dsimp only [M_cap2]; positivity
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * M_cap2 := by positivity
  let s_tot : ℝ := ((S_cum + A_cum) * 6 : ℝ) / (m : ℝ)
  have hs_tot_nn : 0 ≤ s_tot := by positivity
  have hs_tot_le : s_tot ≤ 1 - ρ₀ := by
    rw [div_le_iff₀ hm_r]
    have : ((S_cum + A_cum) * 6 : ℝ) ≤ (s : ℝ) * 6 := by exact_mod_cast (Nat.mul_le_mul_right 6 hSA_le_s)
    linarith
  have hρ_act_ge : ρ₀ + (2 / 3 : ℝ) * s_tot ≤ (W_card : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_r]
    have hWc : (W_card : ℝ) = ((m - s * 6 : ℕ) : ℝ) + 5 * (S_cum : ℝ) + 4 * (A_cum : ℝ) := by
      exact_mod_cast hW_card
    rw [Nat.cast_sub hs6_nat, Nat.cast_mul, Nat.cast_ofNat] at hWc
    have : (ρ₀ + (2 / 3 : ℝ) * s_tot) * (m : ℝ) = ρ₀ * (m : ℝ) + 4 * (S_cum : ℝ) + 4 * (A_cum : ℝ) := by
      dsimp only [s_tot]; field_simp [hm_r.ne']; ring
    linarith
  have hBrem_le : (B_rem_card * 6 : ℝ) / (m : ℝ) ≤ 1 - ρ₀ - s_tot := by
    rw [div_le_iff₀ hm_r]
    have hbr : ((S_cum + A_cum) * 6 : ℝ) + (B_rem_card * 6 : ℝ) ≤ (s : ℝ) * 6 := by
      exact_mod_cast (show (S_cum + A_cum) * 6 + B_rem_card * 6 ≤ s * 6 by omega)
    have : (1 - ρ₀ - s_tot) * (m : ℝ) = (1 - ρ₀) * (m : ℝ) - ((S_cum + A_cum) * 6 : ℝ) := by
      dsimp only [s_tot]; field_simp [hm_r.ne']
    linarith
  let T1_r : ℝ := ((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) ^ 2 * (t : ℝ)) +
    (Q_top : ℝ) * (5 * (n : ℝ) ^ 2 * (t : ℝ) ^ 2)
  let T2_r : ℝ := ((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) * (t : ℝ) ^ 2) +
    (Q_top : ℝ) * (4 * (n : ℝ) * (t : ℝ) ^ 3)
  have hcast : ((W_card : ℝ) * (t : ℝ)) ^ 4 ≤
      2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) * (m : ℝ) * M_cap2 +
      2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * 6) * (m : ℝ) * M_cap2 +
      2 * (m : ℝ) * T1_r + (m : ℝ) * 6 * M_cap2 +
      (B_rem_card : ℝ) ^ 2 * 6 * M_cap2 +
      2 * (m : ℝ) ^ 2 * T2_r + 6 * (n : ℝ) ^ 3 + 15 * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ 2) := by
    have h : (((W_card * t) ^ 4 : ℕ) : ℝ) ≤ _ := Nat.cast_le.mpr hchain_nat
    dsimp only [M_cap2, T1_r, T2_r]; push_cast at h ⊢; linarith only [h]
  have hLHS_le : ((W_card : ℝ) / (m : ℝ)) ^ 3 * (1 - (1 : ℝ) / (t : ℝ)) * ((m : ℝ) ^ 2 * M_cap2) ≤
      ((W_card : ℝ) * (t : ℝ)) ^ 4 := by
    have hmt := one_sub_inv_t_le_mt_div_n hn_eq hm_pos ht_pos
    have : ((W_card : ℝ) / (m : ℝ)) ^ 3 * ((m : ℝ) * (t : ℝ) / (n : ℝ)) * ((m : ℝ) ^ 2 * M_cap2) =
        ((W_card : ℝ) * (t : ℝ)) ^ 4 := by dsimp only [M_cap2]; field_simp [hm_r.ne', hn_r.ne']
    rw [← this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmt (by positivity)) (by positivity)
  have hSA_r : 2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * 6) * (m : ℝ) * M_cap2 ≤
      ((4 : ℝ) / (L : ℝ)) * ((m : ℝ) ^ 2 * M_cap2) := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hb : (L : ℝ) * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * 6) ≤ 2 * (m : ℝ) := by
      exact_mod_cast hSA_bound
    have hb2 : 2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * 6) ≤ ((4 : ℝ) / (L : ℝ)) * (m : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hLr]; linarith
    calc _ = 2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * 6) * ((m : ℝ) * M_cap2) := by ring
      _ ≤ (((4 : ℝ) / (L : ℝ)) * (m : ℝ)) * ((m : ℝ) * M_cap2) :=
          mul_le_mul_of_nonneg_right hb2 (by positivity)
      _ = _ := by ring
  have hCL_r : 2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) * (m : ℝ) * M_cap2 ≤
      ((2 / 3 : ℝ) * s_tot) * ((m : ℝ) ^ 2 * M_cap2) := by
    have h1 : 2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) ≤ (2 / 3 : ℝ) * s_tot * (m : ℝ) := by
      dsimp only [s_tot]; field_simp [hm_r.ne']; linarith
    calc _ = (2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ))) * ((m : ℝ) * M_cap2) := by ring
      _ ≤ ((2 / 3 : ℝ) * s_tot * (m : ℝ)) * ((m : ℝ) * M_cap2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by ring
  have hBR_r : (B_rem_card : ℝ) ^ 2 * 6 * M_cap2 ≤
      ((1 / 6 : ℝ) * (1 - ρ₀ - s_tot) ^ 2) * ((m : ℝ) ^ 2 * M_cap2) := by
    have hsq := pow_le_pow_left₀ (by positivity) hBrem_le 2
    have : ((B_rem_card * 6 : ℝ) / (m : ℝ)) ^ 2 * (1 / 6 : ℝ) * ((m : ℝ) ^ 2 * M_cap2) =
        (B_rem_card : ℝ) ^ 2 * 6 * M_cap2 := by field_simp [hm_r.ne']
    rw [← this]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by norm_num : (0 : ℝ) ≤ 1 / 6)) hden_pos.le
    linarith
  have hs_mr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
  have hρW : ρ₀ * (m : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 * M_cap2 := by
    have h1 := mul_le_mul_of_nonneg_right hW_ge_ρ0 (by positivity : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3)
    dsimp only [M_cap2]; linarith only [h1]
  have hn2 : (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
    have h1 := pow_le_pow_left₀ hn_r.le hn_le_2mt 2
    linarith only [h1]
  have hsQ_le : (s : ℝ) * 4 + (QV_top : ℝ) ≤ 4 * ((m : ℝ) + (QV_top : ℝ)) := by
    linarith only [hs_mr, Nat.cast_nonneg (α := ℝ) QV_top]
  have ht_part : 2 * (m : ℝ) * (((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) ^ 2 * (t : ℝ))) +
      2 * (m : ℝ) ^ 2 * (((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) * (t : ℝ) ^ 2)) +
      6 * (n : ℝ) ^ 3 ≤
      250 * ((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by
    have h1 : 2 * (m : ℝ) * (((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) ^ 2 * (t : ℝ))) ≤
        64 * ((m : ℝ) + (QV_top : ℝ)) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right hsQ_le (by positivity : 0 ≤ 8 * (m : ℝ) * (n : ℝ) ^ 2 * (t : ℝ))
      have hb := mul_le_mul_of_nonneg_left hn_le_2mt (by positivity : 0 ≤ 32 * ((m : ℝ) + (QV_top : ℝ)) * (m : ℝ) * (n : ℝ) * (t : ℝ))
      linarith only [ha, hb]
    have h2 : 2 * (m : ℝ) ^ 2 * (((s : ℝ) * 4 + (QV_top : ℝ)) * (4 * (n : ℝ) * (t : ℝ) ^ 2)) ≤
        32 * ((m : ℝ) + (QV_top : ℝ)) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right hsQ_le (by positivity : 0 ≤ 8 * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2)
      linarith only [ha]
    have h3 : 6 * (n : ℝ) ^ 3 ≤ 24 * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by
      have ha := mul_le_mul_of_nonneg_right hn2 (by positivity : 0 ≤ 6 * (n : ℝ))
      linarith only [ha]
    have hpos : 0 ≤ ((m : ℝ) + (QV_top : ℝ)) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by positivity
    have hpos2 : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 := by positivity
    linarith only [h1, h2, h3, hpos, hpos2]
  have hm_part : 2 * (m : ℝ) * ((Q_top : ℝ) * (5 * (n : ℝ) ^ 2 * (t : ℝ) ^ 2)) +
      (m : ℝ) * 6 * M_cap2 +
      2 * (m : ℝ) ^ 2 * ((Q_top : ℝ) * (4 * (n : ℝ) * (t : ℝ) ^ 3)) +
      15 * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤
      250 * ((Q_top : ℝ) + 1) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by
    have h1 : 2 * (m : ℝ) * ((Q_top : ℝ) * (5 * (n : ℝ) ^ 2 * (t : ℝ) ^ 2)) ≤
        20 * (Q_top : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by
      have ha := mul_le_mul_of_nonneg_left hn_le_2mt (by positivity : 0 ≤ 10 * (m : ℝ) * (Q_top : ℝ) * (n : ℝ) * (t : ℝ) ^ 2)
      linarith only [ha]
    have h2 : (m : ℝ) * 6 * M_cap2 ≤ 6 * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by
      have hWm : (W_card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hW_le_m
      have ha := mul_le_mul_of_nonneg_right hWm (by positivity : 0 ≤ 6 * (m : ℝ) * (n : ℝ) * (t : ℝ) ^ 3)
      dsimp only [M_cap2]; linarith only [ha]
    have h3 : 15 * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤ 30 * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by
      have ha := mul_le_mul_of_nonneg_left hn_le_2mt (by positivity : 0 ≤ 15 * (m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ))
      linarith only [ha]
    have hpos : 0 ≤ (Q_top : ℝ) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by positivity
    have hpos2 : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 := by positivity
    linarith only [h1, h2, h3, hpos, hpos2]
  have hRHS_lb :
      250 * ((Q_top : ℝ) + 1) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 +
      250 * ((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 2 ≤
      ((250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) +
       (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ))) * ((m : ℝ) ^ 2 * M_cap2) := by
    rw [add_mul]
    refine add_le_add ?_ ?_
    · rw [show (250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) * ((m : ℝ) ^ 2 * M_cap2) =
        250 * ((Q_top : ℝ) + 1) * ((m : ℝ) ^ 2 * M_cap2) / (ρ₀ * (m : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left hρW (by positivity : 0 ≤ 250 * ((Q_top : ℝ) + 1))
      linarith
    · rw [show (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ)) * ((m : ℝ) ^ 2 * M_cap2) =
        250 * ((m : ℝ) + (QV_top : ℝ) + 1) * ((m : ℝ) ^ 2 * M_cap2) / (ρ₀ * (t : ℝ)) by ring,
        le_div_iff₀ (by positivity)]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hρW_t : ρ₀ * (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3 ≤ (m : ℝ) ^ 2 * M_cap2 := by
        have h1 : ρ₀ ≤ ρ₀ * (m : ℝ) := le_mul_of_one_le_right hρ₀.le hm1
        have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (m : ℝ) ^ 2 * (n : ℝ) * (t : ℝ) ^ 3)
        linarith only [h2, hρW]
      have h3 := mul_le_mul_of_nonneg_left hρW_t (by positivity : 0 ≤ 250 * ((m : ℝ) + (QV_top : ℝ) + 1))
      linarith only [h3]
  have herr_r : 2 * (m : ℝ) * T1_r + (m : ℝ) * 6 * M_cap2 + 2 * (m : ℝ) ^ 2 * T2_r +
      6 * (n : ℝ) ^ 3 + 15 * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ 2) ≤
      ((250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) +
       (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ))) * ((m : ℝ) ^ 2 * M_cap2) := by
    dsimp only [T1_r, T2_r]; linarith only [ht_part, hm_part, hRHS_lb]
  have hnorm : ((W_card : ℝ) / (m : ℝ)) ^ 3 * (1 - (1 : ℝ) / (t : ℝ)) ≤
      (2 / 3 : ℝ) * s_tot + (1 / 6 : ℝ) * (1 - ρ₀ - s_tot) ^ 2 +
      (4 : ℝ) / (L : ℝ) +
      (250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) +
      (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ)) :=
    le_of_mul_le_mul_right (by linarith only [hLHS_le, hcast, hCL_r, hSA_r, hBR_r, herr_r]) hden_pos
  have hρ_le_1 : (W_card : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr (by exact_mod_cast hW_le_m)
  have hinv_t : (1 : ℝ) / (t : ℝ) ≤ gap / 4 := by
    have h1 : ρ₀ ≤ 250 * ((m : ℝ) + (QV_top : ℝ) + 1) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := hm_r.le
      have hq_nn : (0 : ℝ) ≤ (QV_top : ℝ) := Nat.cast_nonneg _
      linarith only [hρ₁, hm_nn, hq_nn]
    have : (1 : ℝ) / (t : ℝ) ≤ (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ)) := by
      rw [div_le_div_iff₀ ht_r (by positivity)]
      have h2 := mul_le_mul_of_nonneg_right h1 ht_r.le
      linarith only [h2]
    linarith only [this, ht_err]
  have hcube_lb : (ρ₀ + (2 / 3 : ℝ) * s_tot) ^ 3 ≤ ((W_card : ℝ) / (m : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hρ_act_ge 3
  have hcube_t : ((W_card : ℝ) / (m : ℝ)) ^ 3 - (1 : ℝ) / (t : ℝ) ≤
      ((W_card : ℝ) / (m : ℝ)) ^ 3 * (1 - (1 : ℝ) / (t : ℝ)) := by
    have h1 : ((W_card : ℝ) / (m : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ (by positivity) hρ_le_1
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (1 : ℝ) / (t : ℝ))
    linarith only [h2]
  have hgap_ineq := hpoly s_tot hs_tot_nn hs_tot_le
  linarith only [hcube_lb, hcube_t, hnorm, hgap_ineq, hL_err, hm_err, ht_err, hinv_t, hgap]

/-- **Master 2-Edge Iterated Packing Theorem for `K_4` (`e = 6`):**
Any positive uniform gap on `[0, 1 - ρ₀]` yields `HasBalancedRainbowPropertyAt (r K_4) m`
for all sufficiently large `r` whenever `6r ≤ (1 - ρ₀)m`. -/
theorem two_edge_iterated_packing_K4 (ρ₀ gap : ℝ)
    (hρ₀ : 0 < ρ₀) (hρ₁ : ρ₀ < 1) (hgap : 0 < gap)
    (hpoly : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - ρ₀ →
      (2 / 3 : ℝ) * s + (1 / 6 : ℝ) * (1 - ρ₀ - s) ^ 2 + gap ≤ (ρ₀ + (2 / 3 : ℝ) * s) ^ 3) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (r : ℝ) * 6 ≤ (1 - ρ₀) * (m : ℝ) →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m := by
  have hk4 : (4 : ℕ) ≤ 4 := le_rfl
  have he4 : (4 : ℕ).choose 2 = 6 := by decide
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (32 / gap)
  have hL_pos : 1 ≤ L := by
    by_contra h0; have : L = 0 := by omega
    subst this; simp only [Nat.cast_zero] at hL_gt
    have hpos32 : 0 < 32 / gap := by positivity
    linarith
  have hL_err : (4 : ℝ) / (L : ℝ) ≤ gap / 8 := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    rw [div_le_div_iff₀ hLr (by norm_num : (0 : ℝ) < 8)]
    have := (div_lt_iff₀ hgap).mp hL_gt
    linarith
  let Q_top := qCap2 4 L 0
  let QV_top := qvCap2 4 L 0
  obtain ⟨r₀, hr₀_gt⟩ := exists_nat_gt (4 * (250 * ((Q_top : ℝ) + 1)) / (ρ₀ * gap))
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  have hm_ge_r : (r : ℝ) ≤ (m : ℝ) := by nlinarith
  have hm_pos : 0 < m := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hr)
    have : (1 : ℝ) ≤ (m : ℝ) := hr1.trans hm_ge_r
    exact_mod_cast this
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_err : (250 * ((Q_top : ℝ) + 1)) / (ρ₀ * (m : ℝ)) ≤ gap / 4 := by
    have hrm0 : (r₀ : ℝ) ≤ (m : ℝ) := (by exact_mod_cast (le_trans (le_max_left _ _) hr) : (r₀ : ℝ) ≤ (r : ℝ)).trans hm_ge_r
    rw [div_le_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ρ₀ * gap)).mp hr₀_gt
    have h2 : (r₀ : ℝ) * (ρ₀ * gap) ≤ (m : ℝ) * (ρ₀ * gap) := mul_le_mul_of_nonneg_right hrm0 (by positivity)
    linarith
  obtain ⟨t₀, ht₀_gt⟩ := exists_nat_gt (4 * (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * gap))
  refine ⟨max t₀ 1, fun t ht c => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) ht)
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have ht_err : (250 * ((m : ℝ) + (QV_top : ℝ) + 1)) / (ρ₀ * (t : ℝ)) ≤ gap / 4 := by
    have htt0 : (t₀ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) ht)
    rw [div_le_div_iff₀ (by positivity) (by positivity : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ρ₀ * gap)).mp ht₀_gt
    have h2 : (t₀ : ℝ) * (ρ₀ * gap) ≤ (t : ℝ) * (ρ₀ * gap) := mul_le_mul_of_nonneg_right htt0 (by positivity)
    linarith
  let n := m * t + 1
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast (rfl : n = m * t + 1)
    have hmt1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast (Nat.mul_pos hm_pos ht_pos)
    linarith
  by_contra hno_r
  have hno_d : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin 4)) r := fun hd =>
    hno_r (hasRainbow_disjointCopies_of_hasDisjoint c (⊤ : SimpleGraph (Fin 4)) hd)
  rcases exists_maximal_disjointCopies c (⊤ : SimpleGraph (Fin 4))
      (le_trans (le_max_right _ _) hr) hno_d with ⟨s, hs_lt, ⟨P, hP_r, hP_V, hP_C⟩, hmax⟩
  have hP : IsValidPacking c (⊤ : SimpleGraph (Fin 4)) P := ⟨hP_r, hP_V, hP_C⟩
  have hs_le_m : s ≤ m := by
    have h1 : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : s ≤ r)
    exact_mod_cast (h1.trans hm_ge_r)
  let T₁ := (s * 4 + QV_top) * (4 * n ^ 2 * t) + Q_top * (5 * n ^ 2 * t ^ 2)
  let T₂ := (s * 4 + QV_top) * (4 * n * t ^ 2) + Q_top * (4 * n * t ^ 3)
  have hT₁ : (s * 4 + qvCap2 4 L 0) * (4 * n ^ (4 - 2) * t) +
      qCap2 4 L 0 * (((4 : ℕ).choose 2 - 1) * n ^ (4 - 2) * t ^ 2) ≤ T₁ := by
    simp [T₁, Q_top, QV_top, he4]
  have hT₂ : (s * 4 + qvCap2 4 L 0) * (4 * n ^ (4 - 3) * t ^ 2) +
      qCap2 4 L 0 * (((4 : ℕ).choose 2 - 2) * n ^ (4 - 3) * t ^ 3) ≤ T₂ := by
    simp [T₂, Q_top, QV_top, he4]
  rcases exists_frozen_round hk4 hL_pos c P hP hT₁ hT₂ with ⟨ℓ, hℓ, M_new, hM_mem, hM_dj, hM_max, hSA_bound⟩
  let st := aug2Chain hk4 c P hP hT₁ hT₂ ℓ (by omega)
  let B_free := Finset.univ \ st.B_act
  let S_new := B_free.filter fun i =>
    ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (P i),
      T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin 4)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
  let A_new := M_new.image Prod.fst ∪ M_new.image Prod.snd
  have hA_card : A_new.card = 2 * M_new.card := by
    have hdj : Disjoint (M_new.image Prod.fst) (M_new.image Prod.snd) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q', hq', heq⟩
      by_cases hpq : p = q'
      · subst hpq; exact (hM_mem p hp).2.2 heq.symm
      · exact (hM_dj p hp q' hq' hpq).2.1 heq.symm
    have hi1 : Set.InjOn Prod.fst (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).1 heq
    have hi2 : Set.InjOn Prod.snd (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).2.2.2 heq
    rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]; omega
  have hno_WW := no_heavy2_in_W_cross_W hk4 c P hP hmax st
    (by dsimp only [qCap2]; rw [he4]; exact Nat.le_mul_of_pos_right _ (by positivity))
    (by dsimp only [qvCap2]; omega)
    (by
      have h1 : s * 4 ≤ s * 4 + QV_top := Nat.le_add_right _ _
      have h2 := Nat.mul_le_mul_right (4 * (m * t + 1) * t ^ 2) h1
      rw [show 4 - 3 = 1 by decide, pow_one]
      exact h2.trans (Nat.le_add_right _ _))
  let M_cap2 := st.W.card * n * t ^ 3
  have hM_cap : ∀ α β : Fin m,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin 4))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card ≤ M_cap2 :=
    fun α β => card_rainCompletions2_K4_le c st.W α β
  have hkonig := frozen_round_konig_sum_le hk4 c P hP st hno_WW hM_cap S_new A_new M_new
    rfl rfl hA_card hM_mem hM_max
  have hdecomp := card_hom_del2_le_sum_rc2_plus_err hk4 c st.W
  have hhom_lb := card_hom_K4_del2_regular_ge hn_pos (colorSubgraph c st.W)
    (card_neighborFinset_colorSubgraph_iter c st.W)
  have hchain_nat : (st.W.card * t) ^ 4 ≤
      2 * (st.S_cum + 2 * st.A_cum) * m * (st.W.card * n * t ^ 3) +
      2 * ((S_new.card + 2 * M_new.card) * 6) * m * (st.W.card * n * t ^ 3) +
      2 * m * ((s * 4 + QV_top) * (4 * n ^ 2 * t) + Q_top * (5 * n ^ 2 * t ^ 2)) +
      m * 6 * (st.W.card * n * t ^ 3) +
      ((B_free \ S_new) \ A_new).card ^ 2 * 6 * (st.W.card * n * t ^ 3) +
      2 * m ^ 2 * ((s * 4 + QV_top) * (4 * n * t ^ 2) + Q_top * (4 * n * t ^ 3)) +
      6 * n ^ 3 + 15 * (m * t ^ 2 * n ^ 2) := by
    have h1 := hhom_lb.trans hdecomp
    have h2 : (4 : ℕ).choose 2 = 6 := he4
    have h3 : (6 : ℕ).choose 2 = 15 := by decide
    simp only [h2, h3, show 4 - 1 = 3 by decide, show 4 - 2 = 2 by decide] at h1 hkonig
    exact h1.trans (Nat.add_le_add_right (Nat.add_le_add_right hkonig _) _)
  have hW0_eq : (unusedColors c (⊤ : SimpleGraph (Fin 4)) P).card = m - s * 6 := by
    have := card_unusedColors_eq c (⊤ : SimpleGraph (Fin 4)) P hP
    rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, he4] at this
  have hs6_le_m : (s : ℝ) * 6 ≤ (1 - ρ₀) * (m : ℝ) := by
    have hs_le_r : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : s ≤ r)
    linarith only [mul_le_mul_of_nonneg_right hs_le_r (by norm_num : (0 : ℝ) ≤ 6), hrm]
  have hsum_card : st.S_cum + st.A_cum + ((B_free \ S_new) \ A_new).card ≤ s := by
    rw [st.hSA_eq]
    have hdj : Disjoint st.B_act ((B_free \ S_new) \ A_new) :=
      Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2 h1
    calc _ = (st.B_act ∪ ((B_free \ S_new) \ A_new)).card := (Finset.card_union_of_disjoint hdj).symm
      _ ≤ s := (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
  have hSA_le_s : st.S_cum + st.A_cum ≤ s :=
    st.hSA_eq.le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
  exact k4_frozen_contra_real ρ₀ gap m t n s L Q_top QV_top st.W.card st.S_cum st.A_cum
    S_new.card M_new.card ((B_free \ S_new) \ A_new).card hρ₀ hρ₁ hgap hm_pos ht_pos rfl hL_pos
    hs_le_m ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) hs6_le_m
    (by have := st.hW_card; rw [hW0_eq, he4] at this; exact this)
    hSA_le_s hsum_card (he4 ▸ hSA_bound) hL_err hm_err ht_err hpoly hchain_nat

/-- Pure scalar LHS lower bound for `kk_frozen_contra_real`. -/
private lemma kk_frozen_lhs_bound (k : ℕ) (hk : 5 ≤ k) (ρ₀ : ℝ)
    (m t n s W_card S_cum A_cum H_km2 : ℕ)
    (hρ₀ : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀)
    (hm_pos : 0 < m) (ht_pos : 0 < t) (hn_eq : n = m * t + 1)
    (hW_le_m : W_card ≤ m)
    (hse_le_m : (s : ℝ) * (k.choose 2 : ℝ) ≤ (1 - ρ₀) * (m : ℝ))
    (hW_card : W_card = (m - s * k.choose 2) + (k.choose 2 - 1) * S_cum + (k.choose 2 - 2) * A_cum)
    (hSA_le_s : S_cum + A_cum ≤ s)
    (hδ_t : ((k - 4 : ℕ) : ℝ) / (t : ℝ) ≤ (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) / 2)
    (hH_pos_r : (0 : ℝ) < (H_km2 : ℝ))
    (hd_cond : (k - 4) * n ≤ (k - 3) * (W_card * t)) :
    let e : ℝ := (k.choose 2 : ℝ)
    let s_tot : ℝ := ((S_cum + A_cum) * e) / (m : ℝ)
    let ρ_low : ℝ := ρ₀ + ((e - 2) / e) * s_tot
    let D_min : ℕ := (k - 3) * (W_card * t) - (k - 4) * n
    0 < ρ_low ∧
    (((k - 3 : ℕ) : ℝ) * ρ_low - ((k - 4 : ℕ) : ℝ)) ^ 3 / ρ_low -
      3 * ((k - 4 : ℕ) : ℝ) / (ρ₀ * (t : ℝ)) ≤
      (D_min : ℝ) ^ 3 * (H_km2 : ℝ) / (((W_card * t : ℕ) : ℝ) * (m : ℝ) ^ 2 * ((H_km2 : ℝ) * (t : ℝ) ^ 2)) := by
  let e : ℕ := k.choose 2
  have he_ge10 : 10 ≤ e := (by decide : (5 : ℕ).choose 2 = 10) ▸ Nat.choose_le_choose 2 hk
  have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hk3_r : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
  have hk4_nn : (0 : ℝ) ≤ ((k - 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt (by positivity) hρ₀
  let δ₀ : ℝ := ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)
  have hδ₀_pos : 0 < δ₀ := by
    have := (div_lt_iff₀ hk3_r).mp hρ₀; dsimp only [δ₀]; linarith
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hse_nat : s * e ≤ m := by
    have : ((s * e : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul]; linarith only [hse_le_m, mul_nonneg hρ₀_pos.le hm_r.le]
    exact_mod_cast this
  have hW_ge_ρ0 : ρ₀ * (m : ℝ) ≤ (W_card : ℝ) := by
    have h0r : ((m - s * e : ℕ) : ℝ) ≤ (W_card : ℝ) := by
      exact_mod_cast (show m - s * e ≤ W_card by dsimp only [e]; omega)
    rw [Nat.cast_sub hse_nat, Nat.cast_mul] at h0r
    linarith only [h0r, hse_le_m]
  have hW_pos_r : (0 : ℝ) < (W_card : ℝ) := lt_of_lt_of_le (by positivity) hW_ge_ρ0
  have hW_le_mr : (W_card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hW_le_m
  let d : ℕ := W_card * t
  let D_min : ℕ := (k - 3) * d - (k - 4) * n
  let s_tot : ℝ := ((S_cum + A_cum) * (e : ℝ)) / (m : ℝ)
  let ρ_low : ℝ := ρ₀ + (((e : ℝ) - 2) / (e : ℝ)) * s_tot
  let ρ_act : ℝ := (W_card : ℝ) / (m : ℝ)
  have hs_tot_nn : 0 ≤ s_tot := by positivity
  have hρ_low_le : ρ_low ≤ ρ_act := by
    dsimp only [ρ_low, ρ_act]
    rw [le_div_iff₀ hm_r]
    have hWc : (W_card : ℝ) = ((m - s * e : ℕ) : ℝ) + ((e : ℝ) - 1) * (S_cum : ℝ) + ((e : ℝ) - 2) * (A_cum : ℝ) := by
      have h := (by exact_mod_cast hW_card :
        (W_card : ℝ) = ((m - s * e : ℕ) : ℝ) + ((e - 1 : ℕ) : ℝ) * (S_cum : ℝ) + ((e - 2 : ℕ) : ℝ) * (A_cum : ℝ))
      rwa [Nat.cast_sub (by omega : 1 ≤ e), Nat.cast_sub (by omega : 2 ≤ e), Nat.cast_one, Nat.cast_ofNat] at h
    rw [Nat.cast_sub hse_nat, Nat.cast_mul] at hWc
    have : (ρ₀ + (((e : ℝ) - 2) / (e : ℝ)) * s_tot) * (m : ℝ) =
        ρ₀ * (m : ℝ) + ((e : ℝ) - 2) * (S_cum : ℝ) + ((e : ℝ) - 2) * (A_cum : ℝ) := by
      dsimp only [s_tot]; field_simp [hm_r.ne', he_r.ne']; ring
    have hSc_nn : (0 : ℝ) ≤ (S_cum : ℝ) := Nat.cast_nonneg _
    have hse_le_s' : ((s : ℝ) * (e : ℝ)) ≤ (1 - ρ₀) * (m : ℝ) := hse_le_m
    linarith only [hWc, hse_le_s', this, hSc_nn]
  have he2_nn : 0 ≤ ((e : ℝ) - 2) / (e : ℝ) := by
    apply div_nonneg _ he_r.le
    have : (10 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge10
    linarith only [this]
  have hρ_low_pos : 0 < ρ_low :=
    lt_of_lt_of_le hρ₀_pos (le_add_of_nonneg_right (mul_nonneg he2_nn hs_tot_nn))
  have hρ_act_pos : 0 < ρ_act := hρ_low_pos.trans_le hρ_low_le
  have hδ_low_pos : 0 < ((k - 3 : ℕ) : ℝ) * ρ_low - ((k - 4 : ℕ) : ℝ) := by
    dsimp only [ρ_low]
    have hnn := mul_nonneg hk3_r.le (mul_nonneg he2_nn hs_tot_nn)
    dsimp only [δ₀] at hδ₀_pos
    linarith only [hδ₀_pos, hnn]
  have hD_min_r : (D_min : ℝ) = ((k - 3 : ℕ) : ℝ) * (d : ℝ) - ((k - 4 : ℕ) : ℝ) * (n : ℝ) := by
    dsimp only [D_min]; rw [Nat.cast_sub hd_cond]; dsimp only [d]; push_cast; ring
  refine ⟨hρ_low_pos, ?_⟩
  change (((k - 3 : ℕ) : ℝ) * ρ_low - ((k - 4 : ℕ) : ℝ)) ^ 3 / ρ_low -
      3 * ((k - 4 : ℕ) : ℝ) / (ρ₀ * (t : ℝ)) ≤
      (D_min : ℝ) ^ 3 * (H_km2 : ℝ) / ((d : ℝ) * (m : ℝ) ^ 2 * ((H_km2 : ℝ) * (t : ℝ) ^ 2))
  have hsimp : (D_min : ℝ) ^ 3 * (H_km2 : ℝ) / ((d : ℝ) * (m : ℝ) ^ 2 * ((H_km2 : ℝ) * (t : ℝ) ^ 2)) =
      ((D_min : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 3 / ρ_act := by
    dsimp only [d, ρ_act]; push_cast; field_simp [hH_pos_r.ne', hm_r.ne', ht_r.ne', hW_pos_r.ne']
  rw [hsimp]
  have hD_rat : ((k - 3 : ℕ) : ℝ) * ρ_act - ((k - 4 : ℕ) : ℝ) - ((k - 4 : ℕ) : ℝ) / (t : ℝ) ≤
      (D_min : ℝ) / ((m : ℝ) * (t : ℝ)) := by
    rw [hD_min_r]; dsimp only [d, ρ_act]
    have hdn : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
    rw [hdn]; push_cast
    have heq : (((k - 3 : ℕ) : ℝ) * ((W_card : ℝ) * (t : ℝ)) - ((k - 4 : ℕ) : ℝ) * ((m : ℝ) * (t : ℝ) + 1)) /
        ((m : ℝ) * (t : ℝ)) =
        ((k - 3 : ℕ) : ℝ) * ((W_card : ℝ) / (m : ℝ)) - ((k - 4 : ℕ) : ℝ) - ((k - 4 : ℕ) : ℝ) / ((m : ℝ) * (t : ℝ)) := by
      field_simp [hm_r.ne', ht_r.ne']; ring
    rw [heq]
    have ht_le_mt : (t : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left t hm_pos
    have : ((k - 4 : ℕ) : ℝ) / ((m : ℝ) * (t : ℝ)) ≤ ((k - 4 : ℕ) : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_left hk4_nn ht_r ht_le_mt
    linarith only [this]
  set δ_act := ((k - 3 : ℕ) : ℝ) * ρ_act - ((k - 4 : ℕ) : ℝ)
  have hδ_act_ge_δ₀ : δ₀ ≤ δ_act := by
    dsimp only [δ₀, δ_act, ρ_act]
    have hρle : ρ₀ ≤ (W_card : ℝ) / (m : ℝ) := (le_div_iff₀ hm_r).mpr hW_ge_ρ0
    have hmul := mul_le_mul_of_nonneg_left hρle hk3_r.le
    linarith only [hmul]
  have hδ_act_le_1 : δ_act ≤ 1 := by
    have hρle1 : ρ_act ≤ 1 := (div_le_one hm_r).mpr hW_le_mr
    dsimp only [δ_act]
    have hk34 : ((k - 3 : ℕ) : ℝ) - ((k - 4 : ℕ) : ℝ) = 1 := by
      rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 4 ≤ k)]; push_cast; ring
    have hmul := mul_le_mul_of_nonneg_left hρle1 hk3_r.le
    linarith only [hmul, hk34]
  have hcub := cube_sub_ge (b := δ_act) (by positivity : 0 ≤ ((k - 4 : ℕ) : ℝ) / (t : ℝ))
    (by linarith only [hδ_t, hδ_act_ge_δ₀, hδ₀_pos])
  have hcub2 : δ_act ^ 3 - 3 * (((k - 4 : ℕ) : ℝ) / (t : ℝ)) ≤ ((D_min : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 3 := by
    have h1 : δ_act ^ 2 ≤ 1 := pow_le_one₀ (by linarith only [hδ₀_pos, hδ_act_ge_δ₀]) hδ_act_le_1
    have h2 := pow_le_pow_left₀ (by linarith only [hδ_t, hδ_act_ge_δ₀, hδ₀_pos]) hD_rat 3
    have h3 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 3 * (((k - 4 : ℕ) : ℝ) / (t : ℝ)))
    linarith only [hcub, h2, h3]
  have hdiv := div_le_div_of_nonneg_right hcub2 hρ_act_pos.le
  rw [sub_div] at hdiv
  have hρ_t : 3 * (((k - 4 : ℕ) : ℝ) / (t : ℝ)) / ρ_act ≤ 3 * ((k - 4 : ℕ) : ℝ) / (ρ₀ * (t : ℝ)) := by
    have hρ0_le : ρ₀ ≤ ρ_act := (le_div_iff₀ hm_r).mpr hW_ge_ρ0
    rw [show 3 * (((k - 4 : ℕ) : ℝ) / (t : ℝ)) / ρ_act = 3 * ((k - 4 : ℕ) : ℝ) / (ρ_act * (t : ℝ)) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hρ0_le ht_r.le)
  have hmono := clique_del2_ratio_mono hk hρ_low_pos hρ_low_le hδ_low_pos
  have _ := hSA_le_s
  linarith only [hdiv, hρ_t, hmono]

/-- Pure scalar 5-term error bound for `kk_frozen_contra_real`. -/
private lemma kk_frozen_err_terms_bound (k : ℕ) (hk : 5 ≤ k) (e m t n s Q_top QV_top H_km2 : ℕ) (C_d : ℝ)
    (he_ge10 : 10 ≤ e) (hm_pos : 0 < m) (ht_pos : 0 < t) (hn_eq : n = m * t + 1)
    (hs_le_m : s ≤ m) (hH_pos_r : (0 : ℝ) < (H_km2 : ℝ)) (hCd_pos : 0 < C_d)
    (hnk2_div_H : (n : ℝ) ^ (k - 2) / (H_km2 : ℝ) ≤ C_d) :
    let M_cap2 : ℝ := (H_km2 : ℝ) * (t : ℝ) ^ 2
    let T1_r : ℝ := ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * ((k : ℝ) * (n : ℝ) ^ (k - 2) * (t : ℝ)) +
      (Q_top : ℝ) * (((e : ℝ) - 1) * (n : ℝ) ^ (k - 2) * (t : ℝ) ^ 2)
    let T2_r : ℝ := ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * ((k : ℝ) * (n : ℝ) ^ (k - 3) * (t : ℝ) ^ 2) +
      (Q_top : ℝ) * (((e : ℝ) - 2) * (n : ℝ) ^ (k - 3) * (t : ℝ) ^ 3)
    2 * (m : ℝ) * T1_r / ((m : ℝ) ^ 2 * M_cap2) +
    (e : ℝ) / (m : ℝ) +
    2 * (m : ℝ) ^ 2 * T2_r / ((m : ℝ) ^ 2 * M_cap2) +
    (e : ℝ) * (n : ℝ) ^ (k - 1) / ((m : ℝ) ^ 2 * M_cap2) +
    (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) / ((m : ℝ) ^ 2 * M_cap2) ≤
    (C_d * (10 * ((Q_top : ℝ) + 1) * (e : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2) + (e : ℝ)) / (m : ℝ) +
    C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) / (t : ℝ) := by
  intro M_cap2 T1_r T2_r
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have hnr : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
    have hmt1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast (Nat.mul_pos hm_pos ht_pos)
    linarith only [hnr, hmt1]
  have hs_mr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
  have hnk3_div : (n : ℝ) ^ (k - 3) / (H_km2 : ℝ) ≤ C_d / (n : ℝ) := by
    rw [div_le_div_iff₀ hH_pos_r hn_r]
    have : (n : ℝ) ^ (k - 3) * (n : ℝ) = (n : ℝ) ^ (k - 2) := by rw [← pow_succ]; congr 1; omega
    rw [this]; exact (div_le_iff₀ hH_pos_r).mp hnk2_div_H
  have hnk1_div : (n : ℝ) ^ (k - 1) / (H_km2 : ℝ) ≤ C_d * (n : ℝ) := by
    have : (n : ℝ) ^ (k - 1) = (n : ℝ) ^ (k - 2) * (n : ℝ) := by rw [← pow_succ]; congr 1; omega
    rw [this, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hnk2_div_H hn_r.le
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hmk1_r : (1 : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
    simpa only [one_mul] using mul_le_mul hm1_r hk1_r zero_le_one hm_r.le
  have hs_m2 : (s : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
    have hm_m2 : (m : ℝ) ≤ (m : ℝ) * (m : ℝ) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hm1_r hm_r.le
    exact hs_mr.trans hm_m2
  have hsk_le : (s : ℝ) * (k : ℝ) + (QV_top : ℝ) ≤
      ((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) * (k : ℝ) := by
    have h1 : (s : ℝ) * (k : ℝ) ≤ (m : ℝ) * (m : ℝ) * (k : ℝ) :=
      mul_le_mul_of_nonneg_right hs_m2 (by positivity)
    have h2 : (QV_top : ℝ) ≤ (QV_top : ℝ) * ((m : ℝ) * (k : ℝ)) := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hmk1_r (Nat.cast_nonneg QV_top)
    have h3 : (0 : ℝ) ≤ (m : ℝ) * (k : ℝ) := mul_nonneg hm_r.le (by positivity)
    calc (s : ℝ) * (k : ℝ) + (QV_top : ℝ)
        ≤ (m : ℝ) * (m : ℝ) * (k : ℝ) + (QV_top : ℝ) * ((m : ℝ) * (k : ℝ)) + (m : ℝ) * (k : ℝ) := by
          linarith only [h1, h2, h3]
      _ = ((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) * (k : ℝ) := by ring
  have he1_nn : (0 : ℝ) ≤ (e : ℝ) - 1 := by
    have : (10 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge10
    linarith only [this]
  have he2_nn : (0 : ℝ) ≤ (e : ℝ) - 2 := by
    have : (10 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he_ge10
    linarith only [this]
  have hT1_div : 2 * (m : ℝ) * T1_r / ((m : ℝ) ^ 2 * M_cap2) ≤
      C_d * (2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) + 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ)) := by
    have heq : 2 * (m : ℝ) * T1_r / ((m : ℝ) ^ 2 * M_cap2) =
        ((n : ℝ) ^ (k - 2) / (H_km2 : ℝ)) *
        (2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) / ((m : ℝ) * (t : ℝ)) +
         2 * (Q_top : ℝ) * ((e : ℝ) - 1) / (m : ℝ)) := by
      dsimp only [T1_r, M_cap2]; field_simp [hm_r.ne', ht_r.ne', hH_pos_r.ne']
    rw [heq]
    have h1 : 2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) / ((m : ℝ) * (t : ℝ)) ≤
        2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) ht_r]
      calc 2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) * (t : ℝ)
          = ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (2 * (k : ℝ) * (t : ℝ)) := by ring
        _ ≤ (((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) * (k : ℝ)) * (2 * (k : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right hsk_le (by positivity)
        _ = 2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 * ((m : ℝ) * (t : ℝ)) := by ring
    have h2 : 2 * (Q_top : ℝ) * ((e : ℝ) - 1) / (m : ℝ) ≤ 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only) (by positivity)) hm_r.le
    exact mul_le_mul hnk2_div_H (add_le_add h1 h2) (by positivity) hCd_pos.le
  have hT2_div : 2 * (m : ℝ) ^ 2 * T2_r / ((m : ℝ) ^ 2 * M_cap2) ≤
      C_d * (2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) + 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ)) := by
    have heq : 2 * (m : ℝ) ^ 2 * T2_r / ((m : ℝ) ^ 2 * M_cap2) =
        ((n : ℝ) ^ (k - 3) / (H_km2 : ℝ)) *
        (2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) + 2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ)) := by
      dsimp only [T2_r, M_cap2]; field_simp [hm_r.ne', ht_r.ne', hH_pos_r.ne']
    rw [heq]
    have hmt_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
      have hcast : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
      linarith only [hcast]
    have h1 : 2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) / (n : ℝ) ≤
        2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) := by
      rw [div_le_div_iff₀ hn_r ht_r]
      calc 2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) * (t : ℝ)
          = ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (2 * (k : ℝ) * (t : ℝ)) := by ring
        _ ≤ (((m : ℝ) + (QV_top : ℝ) + 1) * (m : ℝ) * (k : ℝ)) * (2 * (k : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right hsk_le (by positivity)
        _ = 2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 * ((m : ℝ) * (t : ℝ)) := by ring
        _ ≤ 2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hmt_n (by positivity)
    have h2 : 2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ) / (n : ℝ) ≤ 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hn_r hm_r]
      calc 2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ) * (m : ℝ)
          = ((e : ℝ) - 2) * (2 * (Q_top : ℝ) * (t : ℝ) * (m : ℝ)) := by ring
        _ ≤ (e : ℝ) * (2 * (Q_top : ℝ) * (t : ℝ) * (m : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
        _ = 2 * (Q_top : ℝ) * (e : ℝ) * ((m : ℝ) * (t : ℝ)) := by ring
        _ ≤ 2 * (Q_top : ℝ) * (e : ℝ) * (n : ℝ) :=
            mul_le_mul_of_nonneg_left hmt_n (by positivity)
    have hfac : (1 / (n : ℝ)) * (2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) +
        2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ)) ≤
        2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) + 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) := by
      calc (1 / (n : ℝ)) * (2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) +
              2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ))
          = 2 * ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * (k : ℝ) / (n : ℝ) +
            2 * (Q_top : ℝ) * ((e : ℝ) - 2) * (t : ℝ) / (n : ℝ) := by ring
        _ ≤ _ := add_le_add h1 h2
    calc _ ≤ (C_d / (n : ℝ)) * _ := mul_le_mul_of_nonneg_right hnk3_div (by positivity)
      _ = C_d * ((1 / (n : ℝ)) * _) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hfac hCd_pos.le
  have hni_div : (e : ℝ) * (n : ℝ) ^ (k - 1) / ((m : ℝ) ^ 2 * M_cap2) ≤ C_d * (2 * (e : ℝ) / (m : ℝ)) := by
    have heq : (e : ℝ) * (n : ℝ) ^ (k - 1) / ((m : ℝ) ^ 2 * M_cap2) =
        ((n : ℝ) ^ (k - 1) / (H_km2 : ℝ)) * ((e : ℝ) / ((m : ℝ) ^ 2 * (t : ℝ) ^ 2)) := by
      dsimp only [M_cap2]; field_simp [hm_r.ne', ht_r.ne', hH_pos_r.ne']
    rw [heq]
    have hm_le_mt : (m : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right m ht_pos
    calc _ ≤ (C_d * (n : ℝ)) * ((e : ℝ) / ((m : ℝ) ^ 2 * (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hnk1_div (by positivity)
      _ ≤ (C_d * (2 * (m : ℝ) * (t : ℝ))) * ((e : ℝ) / ((m : ℝ) ^ 2 * (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn_le_2mt hCd_pos.le) (by positivity)
      _ = C_d * (2 * (e : ℝ) / ((m : ℝ) * (t : ℝ))) := by field_simp [hm_r.ne', ht_r.ne']
      _ ≤ C_d * (2 * (e : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hm_r hm_le_mt) hCd_pos.le
  have hnr_div : (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) / ((m : ℝ) ^ 2 * M_cap2) ≤
      C_d * ((e : ℝ) ^ 2 / (m : ℝ)) := by
    have heq : (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) / ((m : ℝ) ^ 2 * M_cap2) =
        ((n : ℝ) ^ (k - 2) / (H_km2 : ℝ)) * ((e.choose 2 : ℝ) / (m : ℝ)) := by
      dsimp only [M_cap2]; field_simp [hm_r.ne', ht_r.ne', hH_pos_r.ne']
    rw [heq]
    have hch : (e.choose 2 : ℝ) ≤ (e : ℝ) ^ 2 := by
      have hnat : e.choose 2 ≤ e ^ 2 := by
        rw [Nat.choose_two_right, sq]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left e (Nat.sub_le e 1))
      exact_mod_cast hnat
    exact mul_le_mul hnk2_div_H (div_le_div_of_nonneg_right hch hm_r.le) (by positivity) hCd_pos.le
  have he_sq : (e : ℝ) ≤ (e : ℝ) ^ 2 := by
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
    have := mul_le_mul_of_nonneg_right he1 he_r.le
    linarith only [this]
  have hcomb_m : C_d * (2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) + 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) +
      2 * (e : ℝ) / (m : ℝ) + (e : ℝ) ^ 2 / (m : ℝ)) + (e : ℝ) / (m : ℝ) ≤
      (C_d * (10 * ((Q_top : ℝ) + 1) * (e : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2) + (e : ℝ)) / (m : ℝ) := by
    rw [show C_d * (2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) + 2 * (Q_top : ℝ) * (e : ℝ) / (m : ℝ) +
        2 * (e : ℝ) / (m : ℝ) + (e : ℝ) ^ 2 / (m : ℝ)) + (e : ℝ) / (m : ℝ) =
        (C_d * (4 * (Q_top : ℝ) * (e : ℝ) + 2 * (e : ℝ) + (e : ℝ) ^ 2) + (e : ℝ)) / (m : ℝ) by ring]
    have h1 : 4 * (Q_top : ℝ) * (e : ℝ) + 2 * (e : ℝ) + (e : ℝ) ^ 2 ≤
        10 * ((Q_top : ℝ) + 1) * (e : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2 := by
      have hq := mul_le_mul_of_nonneg_left he_sq (by positivity : 0 ≤ 4 * (Q_top : ℝ))
      have hnn1 : 0 ≤ (Q_top : ℝ) * (e : ℝ) ^ 2 := by positivity
      have hnn2 : 0 ≤ (e : ℝ) ^ 2 := by positivity
      have hnn3 : 0 ≤ (k : ℝ) ^ 2 := by positivity
      linarith only [hq, he_sq, hnn1, hnn2, hnn3]
    exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left h1 hCd_pos.le) le_rfl) hm_r.le
  have hcomb_t : C_d * (2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) +
      2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ)) ≤
      C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) / (t : ℝ) := by
    rw [show C_d * (2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ) +
        2 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 / (t : ℝ)) =
        C_d * (4 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) / (t : ℝ) by ring]
    have hnn : 0 ≤ ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hnn]) hCd_pos.le) ht_r.le
  linarith only [hT1_div, hT2_div, hni_div, hnr_div, hcomb_m, hcomb_t]

/-- Pure scalar contradiction lemma for `two_edge_iterated_packing_Kk` (zero `Aug2State` context). -/
private lemma kk_frozen_contra_real (k : ℕ) (hk : 5 ≤ k) (ρ₀ gap : ℝ)
    (m t n s L Q_top QV_top W_card S_cum A_cum S_new_card M_new_card B_rem_card H_km2 : ℕ)
    (hρ₀ : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀) (hgap : 0 < gap)
    (hm_pos : 0 < m) (ht_pos : 0 < t) (hn_eq : n = m * t + 1) (hL_pos : 1 ≤ L)
    (hs_le_m : s ≤ m) (hW_le_m : W_card ≤ m)
    (hse_le_m : (s : ℝ) * (k.choose 2 : ℝ) ≤ (1 - ρ₀) * (m : ℝ))
    (hW_card : W_card = (m - s * k.choose 2) + (k.choose 2 - 1) * S_cum + (k.choose 2 - 2) * A_cum)
    (hSA_le_s : S_cum + A_cum ≤ s)
    (hsum_le_s : S_cum + A_cum + B_rem_card ≤ s)
    (hSA_bound : L * ((S_new_card + 2 * M_new_card) * k.choose 2) ≤ 2 * m)
    (hL_err : (4 : ℝ) / (L : ℝ) ≤ gap / 8)
    (hm_err : (((4 / (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ))) ^ (k - 2)) *
        (10 * ((Q_top : ℝ) + 1) * (k.choose 2 : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2) + (k.choose 2 : ℝ)) / (m : ℝ) ≤ gap / 4)
    (ht_err : (((4 / (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ))) ^ (k - 2)) *
        (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) +
        3 * ((k - 4 : ℕ) : ℝ) / ρ₀ +
        2 * ((k - 4 : ℕ) : ℝ) / (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ))) / (t : ℝ) ≤ gap / 4)
    (hδ_t : ((k - 4 : ℕ) : ℝ) / (t : ℝ) ≤ (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) / 2)
    (hH_lb : (k - 4) * n ≤ (k - 3) * (W_card * t) →
      ((k - 3) * (W_card * t) - (k - 4) * n) ^ (k - 2) ≤ H_km2)
    (hchain : (k - 4) * n ≤ (k - 3) * (W_card * t) →
      ((k - 3) * (W_card * t) - (k - 4) * n) ^ 3 * H_km2 ≤ (W_card * t) * (
        2 * (S_cum + 2 * A_cum) * m * (H_km2 * t ^ 2) +
        2 * ((S_new_card + 2 * M_new_card) * k.choose 2) * m * (H_km2 * t ^ 2) +
        2 * m * ((s * k + QV_top) * (k * n ^ (k - 2) * t) + Q_top * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2)) +
        m * k.choose 2 * (H_km2 * t ^ 2) +
        B_rem_card ^ 2 * k.choose 2 * (H_km2 * t ^ 2) +
        2 * m ^ 2 * ((s * k + QV_top) * (k * n ^ (k - 3) * t ^ 2) + Q_top * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3)) +
        k.choose 2 * n ^ (k - 1) +
        (k.choose 2).choose 2 * (m * t ^ 2 * n ^ (k - 2))))
    (hpoly : ∀ x : ℝ, 0 ≤ x → x ≤ 1 - ρ₀ →
      let e : ℝ := (k.choose 2 : ℝ)
      let ρs : ℝ := ρ₀ + ((e - 2) / e) * x
      ρs * ((4 / e) * x + (1 / e) * (1 - ρ₀ - x) ^ 2 + gap) ≤
        (((k - 3 : ℕ) : ℝ) * ρs - ((k - 4 : ℕ) : ℝ)) ^ 3) : False := by
  let e : ℕ := k.choose 2
  have he_ge10 : 10 ≤ e := (by decide : (5 : ℕ).choose 2 = 10) ▸ Nat.choose_le_choose 2 hk
  have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hk3_r : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
  have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt (by positivity) hρ₀
  let δ₀ : ℝ := ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)
  have hδ₀_pos : 0 < δ₀ := by
    have := (div_lt_iff₀ hk3_r).mp hρ₀; dsimp only [δ₀]; linarith
  let C_d : ℝ := (4 / δ₀) ^ (k - 2)
  have hCd_pos : 0 < C_d := by positivity
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have hnr : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
    have hmt1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast (Nat.mul_pos hm_pos ht_pos)
    linarith only [hnr, hmt1]
  have hse_nat : s * e ≤ m := by
    have : ((s * e : ℕ) : ℝ) ≤ (m : ℝ) := by
      rw [Nat.cast_mul]; linarith only [hse_le_m, mul_nonneg hρ₀_pos.le hm_r.le]
    exact_mod_cast this
  have hW_ge_ρ0 : ρ₀ * (m : ℝ) ≤ (W_card : ℝ) := by
    have h0r : ((m - s * e : ℕ) : ℝ) ≤ (W_card : ℝ) := by
      exact_mod_cast (show m - s * e ≤ W_card by dsimp only [e]; omega)
    rw [Nat.cast_sub hse_nat, Nat.cast_mul] at h0r
    linarith only [h0r, hse_le_m]
  have hW_pos_r : (0 : ℝ) < (W_card : ℝ) := lt_of_lt_of_le (by positivity) hW_ge_ρ0
  let d : ℕ := W_card * t
  let D_min : ℕ := (k - 3) * d - (k - 4) * n
  have hδ_D : (δ₀ / 2) * (m : ℝ) * (t : ℝ) ≤ ((k - 3 : ℕ) : ℝ) * (d : ℝ) - ((k - 4 : ℕ) : ℝ) * (n : ℝ) := by
    have hdn : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_eq
    have hd_r : (d : ℝ) = (W_card : ℝ) * (t : ℝ) := by dsimp only [d]; push_cast; ring
    have h1 : ((k - 4 : ℕ) : ℝ) ≤ (δ₀ / 2) * (t : ℝ) := by
      have := (div_le_div_iff₀ ht_r (by norm_num : (0 : ℝ) < 2)).mp hδ_t; linarith
    have h2 : ((k - 4 : ℕ) : ℝ) ≤ (δ₀ / 2) * (m : ℝ) * (t : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      nlinarith
    have h3 : δ₀ * (m : ℝ) * (t : ℝ) ≤ ((k - 3 : ℕ) : ℝ) * (d : ℝ) - ((k - 4 : ℕ) : ℝ) * (m : ℝ) * (t : ℝ) := by
      dsimp only [δ₀]; rw [hd_r]
      have := mul_le_mul_of_nonneg_right hW_ge_ρ0 (mul_nonneg hk3_r.le ht_r.le)
      linarith only [this]
    rw [hdn]; linarith
  have hd_cond : (k - 4) * n ≤ (k - 3) * d := by
    have : ((k - 4 : ℕ) : ℝ) * (n : ℝ) ≤ ((k - 3 : ℕ) : ℝ) * (d : ℝ) := by
      have hposδ : 0 ≤ (δ₀ / 2) * (m : ℝ) * (t : ℝ) := by positivity
      linarith only [hposδ, hδ_D]
    exact_mod_cast this
  have hD_min_r : (D_min : ℝ) = ((k - 3 : ℕ) : ℝ) * (d : ℝ) - ((k - 4 : ℕ) : ℝ) * (n : ℝ) := by
    dsimp only [D_min]; rw [Nat.cast_sub hd_cond]; dsimp only [d]; push_cast; ring
  have hD_lb_n : (δ₀ / 4) * (n : ℝ) ≤ (D_min : ℝ) := by rw [hD_min_r]; nlinarith [hδ_D, hn_le_2mt]
  have hH_ge_pow : D_min ^ (k - 2) ≤ H_km2 := hH_lb hd_cond
  have hH_pos_r : (0 : ℝ) < (H_km2 : ℝ) := by
    have hDp : 0 < (D_min : ℝ) := lt_of_lt_of_le (by positivity) hD_lb_n
    exact lt_of_lt_of_le (pow_pos hDp (k - 2)) (by exact_mod_cast hH_ge_pow)
  have hnk2_div_H : (n : ℝ) ^ (k - 2) / (H_km2 : ℝ) ≤ C_d := by
    rw [div_le_iff₀ hH_pos_r]
    have h1 : (n : ℝ) ≤ (4 / δ₀) * (D_min : ℝ) := by
      have := mul_le_mul_of_nonneg_left hD_lb_n (by positivity : 0 ≤ 4 / δ₀)
      have hsimp : (4 / δ₀) * ((δ₀ / 4) * (n : ℝ)) = (n : ℝ) := by field_simp [hδ₀_pos.ne']
      linarith
    have h2 := pow_le_pow_left₀ hn_r.le h1 (k - 2)
    rw [mul_pow] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hH_ge_pow) hCd_pos.le)
  have hchain_nat := hchain hd_cond
  let M_cap2 : ℝ := (H_km2 : ℝ) * (t : ℝ) ^ 2
  have hM_pos : 0 < M_cap2 := by dsimp only [M_cap2]; positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := by dsimp only [d]; push_cast; positivity
  have hden_pos : (0 : ℝ) < (d : ℝ) * (m : ℝ) ^ 2 * M_cap2 := by positivity
  let s_tot : ℝ := ((S_cum + A_cum) * e : ℝ) / (m : ℝ)
  have hs_tot_nn : 0 ≤ s_tot := by positivity
  have hs_tot_le : s_tot ≤ 1 - ρ₀ := by
    rw [div_le_iff₀ hm_r]
    have : ((S_cum + A_cum) * e : ℝ) ≤ (s : ℝ) * (e : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right e hSA_le_s)
    linarith only [this, hse_le_m]
  let ρ_low : ℝ := ρ₀ + (((e : ℝ) - 2) / (e : ℝ)) * s_tot
  obtain ⟨hρ_low_pos, hLHS_r⟩ := kk_frozen_lhs_bound k hk ρ₀ m t n s W_card S_cum A_cum H_km2
    hρ₀ hm_pos ht_pos hn_eq hW_le_m hse_le_m hW_card hSA_le_s hδ_t hH_pos_r hd_cond
  have hBrem_le : (B_rem_card * e : ℝ) / (m : ℝ) ≤ 1 - ρ₀ - s_tot := by
    rw [div_le_iff₀ hm_r]
    have hbr : ((S_cum + A_cum) * e : ℝ) + (B_rem_card * e : ℝ) ≤ (s : ℝ) * (e : ℝ) := by
      have hn : (S_cum + A_cum) * e + B_rem_card * e ≤ s * e := by
        rw [← add_mul]; exact Nat.mul_le_mul_right e hsum_le_s
      exact_mod_cast hn
    have : (1 - ρ₀ - s_tot) * (m : ℝ) = (1 - ρ₀) * (m : ℝ) - ((S_cum + A_cum) * e : ℝ) := by
      dsimp only [s_tot]; field_simp [hm_r.ne']
    linarith only [hbr, hse_le_m, this]
  let T1_r : ℝ := ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * ((k : ℝ) * (n : ℝ) ^ (k - 2) * (t : ℝ)) +
    (Q_top : ℝ) * (((e : ℝ) - 1) * (n : ℝ) ^ (k - 2) * (t : ℝ) ^ 2)
  let T2_r : ℝ := ((s : ℝ) * (k : ℝ) + (QV_top : ℝ)) * ((k : ℝ) * (n : ℝ) ^ (k - 3) * (t : ℝ) ^ 2) +
    (Q_top : ℝ) * (((e : ℝ) - 2) * (n : ℝ) ^ (k - 3) * (t : ℝ) ^ 3)
  have hcast : ((D_min : ℝ) ^ 3 * (H_km2 : ℝ)) ≤ (d : ℝ) * (
      2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) * (m : ℝ) * M_cap2 +
      2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * (e : ℝ)) * (m : ℝ) * M_cap2 +
      2 * (m : ℝ) * T1_r + (m : ℝ) * (e : ℝ) * M_cap2 +
      (B_rem_card : ℝ) ^ 2 * (e : ℝ) * M_cap2 +
      2 * (m : ℝ) ^ 2 * T2_r + (e : ℝ) * (n : ℝ) ^ (k - 1) +
      (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2))) := by
    have h : (((D_min ^ 3 * H_km2 : ℕ) : ℝ)) ≤ _ := Nat.cast_le.mpr hchain_nat
    dsimp only [M_cap2, T1_r, T2_r, d, e]
    push_cast [Nat.cast_sub (by omega : 1 ≤ k.choose 2), Nat.cast_sub (by omega : 2 ≤ k.choose 2)] at h ⊢
    linarith only [h]
  have hcancel := div_le_div_of_nonneg_right hcast hden_pos.le
  have hCL : 2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) / (m : ℝ) ≤ (4 / (e : ℝ)) * s_tot := by
    dsimp only [s_tot]; field_simp [hm_r.ne', he_r.ne']
    linarith only [Nat.cast_nonneg (α := ℝ) S_cum]
  have hSA : 2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * (e : ℝ)) / (m : ℝ) ≤ (4 : ℝ) / (L : ℝ) := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    have hb : (L : ℝ) * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * (e : ℝ)) ≤ 2 * (m : ℝ) := by
      exact_mod_cast hSA_bound
    rw [div_le_div_iff₀ hm_r hLr]; linarith only [hb]
  have hBR : (B_rem_card : ℝ) ^ 2 * (e : ℝ) / (m : ℝ) ^ 2 ≤ (1 / (e : ℝ)) * (1 - ρ₀ - s_tot) ^ 2 := by
    have hsq := pow_le_pow_left₀ (by positivity) hBrem_le 2
    have : ((B_rem_card * e : ℝ) / (m : ℝ)) ^ 2 * (1 / (e : ℝ)) =
        (B_rem_card : ℝ) ^ 2 * (e : ℝ) / (m : ℝ) ^ 2 := by field_simp [hm_r.ne', he_r.ne']
    rw [← this]
    have hmul := mul_le_mul_of_nonneg_right hsq (by positivity : 0 ≤ 1 / (e : ℝ))
    linarith only [hmul]
  have herr := kk_frozen_err_terms_bound k hk e m t n s Q_top QV_top H_km2 C_d
    he_ge10 hm_pos ht_pos hn_eq hs_le_m hH_pos_r hCd_pos hnk2_div_H
  have hsplit_rhs : (d : ℝ) * (
      2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) * (m : ℝ) * M_cap2 +
      2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * (e : ℝ)) * (m : ℝ) * M_cap2 +
      2 * (m : ℝ) * T1_r + (m : ℝ) * (e : ℝ) * M_cap2 +
      (B_rem_card : ℝ) ^ 2 * (e : ℝ) * M_cap2 +
      2 * (m : ℝ) ^ 2 * T2_r + (e : ℝ) * (n : ℝ) ^ (k - 1) +
      (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2))) / ((d : ℝ) * (m : ℝ) ^ 2 * M_cap2) =
      2 * ((S_cum : ℝ) + 2 * (A_cum : ℝ)) / (m : ℝ) +
      2 * (((S_new_card : ℝ) + 2 * (M_new_card : ℝ)) * (e : ℝ)) / (m : ℝ) +
      2 * (m : ℝ) * T1_r / ((m : ℝ) ^ 2 * M_cap2) +
      (e : ℝ) / (m : ℝ) +
      (B_rem_card : ℝ) ^ 2 * (e : ℝ) / (m : ℝ) ^ 2 +
      2 * (m : ℝ) ^ 2 * T2_r / ((m : ℝ) ^ 2 * M_cap2) +
      (e : ℝ) * (n : ℝ) ^ (k - 1) / ((m : ℝ) ^ 2 * M_cap2) +
      (e.choose 2 : ℝ) * ((m : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) / ((m : ℝ) ^ 2 * M_cap2) := by
    field_simp [hd_pos.ne', hm_r.ne', hM_pos.ne']
  have hRHS_r : (D_min : ℝ) ^ 3 * (H_km2 : ℝ) / ((d : ℝ) * (m : ℝ) ^ 2 * M_cap2) ≤
      (4 / (e : ℝ)) * s_tot + (1 / (e : ℝ)) * (1 - ρ₀ - s_tot) ^ 2 + (4 : ℝ) / (L : ℝ) +
      (C_d * (10 * ((Q_top : ℝ) + 1) * (e : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2) + (e : ℝ)) / (m : ℝ) +
      C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) / (t : ℝ) :=
    hcancel.trans (by rw [hsplit_rhs]; linarith only [hCL, hSA, hBR, herr])
  have hpoly_s := hpoly s_tot hs_tot_nn hs_tot_le
  have hpoly_div : (4 / (e : ℝ)) * s_tot + (1 / (e : ℝ)) * (1 - ρ₀ - s_tot) ^ 2 + gap ≤
      (((k - 3 : ℕ) : ℝ) * ρ_low - ((k - 4 : ℕ) : ℝ)) ^ 3 / ρ_low := by
    rw [le_div_iff₀ hρ_low_pos]; linarith only [hpoly_s]
  have hCt_sum : C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) / (t : ℝ) +
      3 * ((k - 4 : ℕ) : ℝ) / (ρ₀ * (t : ℝ)) ≤
      (C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) +
        3 * ((k - 4 : ℕ) : ℝ) / ρ₀ + 2 * ((k - 4 : ℕ) : ℝ) / δ₀) / (t : ℝ) := by
    rw [show 3 * ((k - 4 : ℕ) : ℝ) / (ρ₀ * (t : ℝ)) = (3 * ((k - 4 : ℕ) : ℝ) / ρ₀) / (t : ℝ) by ring,
      add_div, add_div]
    linarith only [show (0 : ℝ) ≤ (2 * ((k - 4 : ℕ) : ℝ) / δ₀) / (t : ℝ) by positivity]
  linarith only [hLHS_r, hRHS_r, hpoly_div, hCt_sum, hL_err, hm_err, ht_err, hgap]

/-- **Master 2-Edge Iterated Packing Theorem for `K_k` (`k ≥ 5`):**
Any positive uniform gap on `[0, 1 - ρ₀]` yields `HasBalancedRainbowPropertyAt (r K_k) m`
for all sufficiently large `r` whenever `C(k, 2) * r ≤ (1 - ρ₀) * m`. -/
theorem two_edge_iterated_packing_Kk (k : ℕ) (hk : 5 ≤ k) (ρ₀ gap : ℝ)
    (hρ₀ : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀) (hρ₁ : ρ₀ < 1) (hgap : 0 < gap)
    (hpoly : ∀ s : ℝ, 0 ≤ s → s ≤ 1 - ρ₀ →
      let e : ℝ := (k.choose 2 : ℝ)
      let ρs : ℝ := ρ₀ + ((e - 2) / e) * s
      ρs * ((4 / e) * s + (1 / e) * (1 - ρ₀ - s) ^ 2 + gap) ≤
        (((k - 3 : ℕ) : ℝ) * ρs - ((k - 4 : ℕ) : ℝ)) ^ 3) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (r : ℝ) * (k.choose 2 : ℝ) ≤ (1 - ρ₀) * (m : ℝ) →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  have _ := hρ₁
  let e : ℕ := k.choose 2
  have he_ge10 : 10 ≤ e := (by decide : (5 : ℕ).choose 2 = 10) ▸ Nat.choose_le_choose 2 hk
  have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hk3_r : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
  have hk4_nn : (0 : ℝ) ≤ ((k - 4 : ℕ) : ℝ) := by exact_mod_cast (Nat.zero_le (k - 4))
  have hρ₀_pos : 0 < ρ₀ := lt_of_le_of_lt (by positivity) hρ₀
  let δ₀ : ℝ := ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)
  have hδ₀_pos : 0 < δ₀ := by
    have := (div_lt_iff₀ hk3_r).mp hρ₀; dsimp only [δ₀]; linarith
  let C_d : ℝ := (4 / δ₀) ^ (k - 2)
  have hCd_pos : 0 < C_d := by positivity
  obtain ⟨L, hL_gt⟩ := exists_nat_gt (32 / gap)
  have hL_pos : 1 ≤ L := by
    by_contra h0; have : L = 0 := by omega
    subst this; simp only [Nat.cast_zero] at hL_gt
    have hpos32 : 0 < 32 / gap := by positivity
    linarith
  have hL_err : (4 : ℝ) / (L : ℝ) ≤ gap / 8 := by
    have hLr : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    rw [div_le_div_iff₀ hLr (by norm_num : (0 : ℝ) < 8)]
    have := (div_lt_iff₀ hgap).mp hL_gt; linarith
  let Q_top := qCap2 k L 0
  let QV_top := qvCap2 k L 0
  let Cm : ℝ := C_d * (10 * ((Q_top : ℝ) + 1) * (e : ℝ) ^ 2 + 10 * (k : ℝ) ^ 2) + (e : ℝ)
  obtain ⟨r₀, hr₀_gt⟩ := exists_nat_gt (4 * Cm / gap)
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  have hm_ge_r : (r : ℝ) ≤ (m : ℝ) := by
    have he1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
    nlinarith
  have hm_pos : 0 < m := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hr)
    exact_mod_cast (hr1.trans hm_ge_r)
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hm_err : Cm / (m : ℝ) ≤ gap / 4 := by
    have hrm0 : (r₀ : ℝ) ≤ (m : ℝ) := (by exact_mod_cast (le_trans (le_max_left _ _) hr) : (r₀ : ℝ) ≤ (r : ℝ)).trans hm_ge_r
    rw [div_le_div_iff₀ hm_r (by norm_num : (0 : ℝ) < 4)]
    have h1 := (div_lt_iff₀ hgap).mp hr₀_gt
    have h2 : (r₀ : ℝ) * gap ≤ (m : ℝ) * gap := mul_le_mul_of_nonneg_right hrm0 hgap.le
    linarith
  let Ct : ℝ := C_d * (10 * ((m : ℝ) + (QV_top : ℝ) + 1) * (k : ℝ) ^ 2) + 3 * ((k - 4 : ℕ) : ℝ) / ρ₀ + 2 * ((k - 4 : ℕ) : ℝ) / δ₀
  obtain ⟨t₀, ht₀_gt⟩ := exists_nat_gt (4 * Ct / gap + 2 * ((k - 4 : ℕ) : ℝ) / δ₀)
  refine ⟨max t₀ 1, fun t ht c => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) ht)
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have ht_gt' : 4 * Ct / gap + 2 * ((k - 4 : ℕ) : ℝ) / δ₀ < (t : ℝ) :=
    lt_of_lt_of_le ht₀_gt (by exact_mod_cast (le_trans (le_max_left _ _) ht))
  have ht_err : Ct / (t : ℝ) ≤ gap / 4 := by
    have : 4 * Ct / gap < (t : ℝ) := by linarith [show 0 ≤ 2 * ((k - 4 : ℕ) : ℝ) / δ₀ by positivity]
    rw [div_le_div_iff₀ ht_r (by norm_num : (0 : ℝ) < 4)]
    have := (div_lt_iff₀ hgap).mp this; linarith
  have hδ_t : ((k - 4 : ℕ) : ℝ) / (t : ℝ) ≤ δ₀ / 2 := by
    have : 2 * ((k - 4 : ℕ) : ℝ) / δ₀ < (t : ℝ) := by linarith [show 0 ≤ 4 * Ct / gap by positivity]
    rw [div_le_div_iff₀ ht_r (by norm_num : (0 : ℝ) < 2)]
    have := (div_lt_iff₀ hδ₀_pos).mp this; linarith
  let n := m * t + 1
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast (rfl : n = m * t + 1)
    have hmt1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast (Nat.mul_pos hm_pos ht_pos)
    linarith
  by_contra hno_r
  have hno_d : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin k)) r := fun hd =>
    hno_r (hasRainbow_disjointCopies_of_hasDisjoint c (⊤ : SimpleGraph (Fin k)) hd)
  rcases exists_maximal_disjointCopies c (⊤ : SimpleGraph (Fin k))
      (le_trans (le_max_right _ _) hr) hno_d with ⟨s, hs_lt, ⟨P, hP_r, hP_V, hP_C⟩, hmax⟩
  have hP : IsValidPacking c (⊤ : SimpleGraph (Fin k)) P := ⟨hP_r, hP_V, hP_C⟩
  have hs_le_m : s ≤ m := by
    have h1 : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : s ≤ r)
    exact_mod_cast (h1.trans hm_ge_r)
  let T₁ := (s * k + QV_top) * (k * n ^ (k - 2) * t) + Q_top * ((e - 1) * n ^ (k - 2) * t ^ 2)
  let T₂ := (s * k + QV_top) * (k * n ^ (k - 3) * t ^ 2) + Q_top * ((e - 2) * n ^ (k - 3) * t ^ 3)
  have hT₁ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 2) * t) +
      qCap2 k L 0 * ((k.choose 2 - 1) * n ^ (k - 2) * t ^ 2) ≤ T₁ := le_rfl
  have hT₂ : (s * k + qvCap2 k L 0) * (k * n ^ (k - 3) * t ^ 2) +
      qCap2 k L 0 * ((k.choose 2 - 2) * n ^ (k - 3) * t ^ 3) ≤ T₂ := le_rfl
  rcases exists_frozen_round (by omega : 4 ≤ k) hL_pos c P hP hT₁ hT₂ with ⟨ℓ, hℓ, M_new, hM_mem, hM_dj, hM_max, hSA_bound⟩
  let st := aug2Chain (by omega : 4 ≤ k) c P hP hT₁ hT₂ ℓ (by omega)
  let B_free := Finset.univ \ st.B_act
  let S_new := B_free.filter fun i =>
    ∃ β ∈ edgeColorSet c (⊤ : SimpleGraph (Fin k)) (P i),
      T₁ < (RainCompletions c (⊤ : SimpleGraph (Fin k)) ⟨0, by omega⟩ ⟨1, by omega⟩ st.W β).card
  let A_new := M_new.image Prod.fst ∪ M_new.image Prod.snd
  have hA_card : A_new.card = 2 * M_new.card := by
    have hdj : Disjoint (M_new.image Prod.fst) (M_new.image Prod.snd) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      rcases Finset.mem_image.mp h1 with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨q', hq', heq⟩
      by_cases hpq : p = q'
      · subst hpq; exact (hM_mem p hp).2.2 heq.symm
      · exact (hM_dj p hp q' hq' hpq).2.1 heq.symm
    have hi1 : Set.InjOn Prod.fst (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).1 heq
    have hi2 : Set.InjOn Prod.snd (M_new : Set (Fin s × Fin s)) := fun p hp q' hq' heq => by
      by_contra hne; exact (hM_dj p hp q' hq' hne).2.2.2 heq
    rw [Finset.card_union_of_disjoint hdj, Finset.card_image_of_injOn hi1, Finset.card_image_of_injOn hi2]; omega
  have hno_WW := no_heavy2_in_W_cross_W (by omega : 4 ≤ k) c P hP hmax st
    (by dsimp only [qCap2]; exact Nat.le_mul_of_pos_right _ (by positivity))
    (by dsimp only [qvCap2]; omega)
    (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) (Nat.le_add_right _ _))
  let H_km2 := (graphHoms (⊤ : SimpleGraph (Fin (k - 2))) (colorSubgraph c st.W)).card
  let M_cap2 := H_km2 * t ^ 2
  have hM_cap : ∀ α β : Fin m,
      (RainCompletions2 c (⊤ : SimpleGraph (Fin k))
        ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨3, by omega⟩ st.W α β).card ≤ M_cap2 :=
    fun α β => card_rainCompletions2_Kk_le hk c st.W α β
  have hkonig := frozen_round_konig_sum_le (by omega : 4 ≤ k) c P hP st hno_WW hM_cap S_new A_new M_new
    rfl rfl hA_card hM_mem hM_max
  have hdecomp := card_hom_del2_le_sum_rc2_plus_err (by omega : 4 ≤ k) c st.W
  have hW0_eq : (unusedColors c (⊤ : SimpleGraph (Fin k)) P).card = m - s * k.choose 2 := by
    have := card_unusedColors_eq c (⊤ : SimpleGraph (Fin k)) P hP
    rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin] at this
  have hse_le_m : (s : ℝ) * (k.choose 2 : ℝ) ≤ (1 - ρ₀) * (m : ℝ) := by
    have hs_le_r : (s : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : s ≤ r)
    linarith only [mul_le_mul_of_nonneg_right hs_le_r he_r.le, hrm]
  have hsum_card : st.S_cum + st.A_cum + ((B_free \ S_new) \ A_new).card ≤ s := by
    rw [st.hSA_eq]
    have hdj : Disjoint st.B_act ((B_free \ S_new) \ A_new) :=
      Finset.disjoint_left.mpr fun i h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2).1).1).2 h1
    calc _ = (st.B_act ∪ ((B_free \ S_new) \ A_new)).card := (Finset.card_union_of_disjoint hdj).symm
      _ ≤ s := (Finset.card_le_univ _).trans_eq (Fintype.card_fin s)
  have hSA_le_s : st.S_cum + st.A_cum ≤ s :=
    st.hSA_eq.le.trans ((Finset.card_le_univ _).trans_eq (Fintype.card_fin s))
  exact kk_frozen_contra_real k hk ρ₀ gap m t n s L Q_top QV_top st.W.card st.S_cum st.A_cum
    S_new.card M_new.card ((B_free \ S_new) \ A_new).card H_km2 hρ₀ hgap hm_pos ht_pos rfl hL_pos
    hs_le_m ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) hse_le_m
    (by have := st.hW_card; rw [hW0_eq] at this; exact this)
    hSA_le_s hsum_card hSA_bound hL_err hm_err ht_err hδ_t
    (fun hd_cond => by
      have hcl := card_labeledCliques_regular_ge (colorSubgraph c st.W)
        (card_neighborFinset_colorSubgraph_iter c st.W) (k - 2)
      have hdn : st.W.card * t ≤ n := by
        have hWm : st.W.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
        exact Nat.le_succ_of_le (Nat.mul_le_mul_right t hWm)
      have hprod : ((k - 3) * (st.W.card * t) - (k - 4) * n) ^ (k - 2) ≤
          ∏ j ∈ Finset.range (k - 2), (n - j * (n - st.W.card * t)) := by
        calc _ = ∏ _j ∈ Finset.range (k - 2), ((k - 3) * (st.W.card * t) - (k - 4) * n) := by simp
          _ ≤ _ := Finset.prod_le_prod' fun j hj => by
              have hj_le : j ≤ k - 3 := by have := Finset.mem_range.mp hj; omega
              have hmul := Nat.mul_le_mul_right (n - st.W.card * t) hj_le
              have hsub_eq : n - (k - 3) * (n - st.W.card * t) = (k - 3) * (st.W.card * t) - (k - 4) * n := by
                have hk' : k - 3 = (k - 4) + 1 := by omega
                have hle_lhs : (k - 3) * (n - st.W.card * t) ≤ n := by
                  have h1 : (k - 3) * (n - st.W.card * t) + (k - 3) * (st.W.card * t) = (k - 3) * n := by
                    rw [← mul_add, Nat.sub_add_cancel hdn]
                  have h2 : (k - 3) * n = n + (k - 4) * n := by rw [hk']; ring
                  omega
                zify [hdn, hd_cond, hle_lhs]
                have hkz : ((k - 3 : ℕ) : ℤ) = ((k - 4 : ℕ) : ℤ) + 1 := by omega
                rw [hkz]; ring
              omega
      exact hprod.trans hcl)
    (fun hd_cond => by
      have hhom_lb := card_hom_Kk_del2_regular_ge hk (colorSubgraph c st.W)
        (card_neighborFinset_colorSubgraph_iter c st.W) hd_cond
      have h1 := hhom_lb.trans (Nat.mul_le_mul_left (st.W.card * t) hdecomp)
      exact h1.trans (Nat.mul_le_mul_left (st.W.card * t)
        (Nat.add_le_add_right (Nat.add_le_add_right hkonig _) _)))
    hpoly

/-! ### Section 5: Five Headline Clique-Packing Theorems & `FormalConjectures` Bridges -/

/-- **Headline 1 (`r K_4` at `61 r ≤ 6 m`, slope `10.167 r` vs Wave 1 `12 r`):**
Shatters Wave 1's Turán-minus-1 barrier `12 r` for `r K_4` by `-15.27%`. -/
theorem hasBalancedRainbowPropertyAt_r_K4_61_6 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 61 * r ≤ 6 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m := by
  rcases two_edge_iterated_packing_K4 (25 / 61) (1 / 5000)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s hs _ => by
        let u : ℝ := s - 1 / 8
        have hid : (25 / 61 + (2 / 3) * s) ^ 3 -
            ((2 / 3) * s + (1 / 6) * (1 - 25 / 61 - s) ^ 2 + 1 / 5000) =
            (1495 / 3294) * (u - 10119 / 364780) ^ 2 +
            179292067 / 146593409040000 +
            (8 / 27) * s * u ^ 2 := by dsimp only [u]; ring
        have hnn : 0 ≤ (1495 / 3294 : ℝ) * (u - 10119 / 364780) ^ 2 +
            179292067 / 146593409040000 + (8 / 27) * s * u ^ 2 := by positivity
        linarith) with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
  have hrm_r : (61 : ℝ) * (r : ℝ) ≤ 6 * (m : ℝ) := by exact_mod_cast hrm
  linarith

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_K4_61_6`. -/
theorem fc_hasRainbow_r_K4_61_6 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 61 * r ≤ 6 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4_61_6 with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Headline 2 (`r K_5` at `127 r ≤ 5 m`, slope `25.4 r` vs Wave 1 `30 r`):**
Shatters Wave 1's Turán-minus-1 barrier `30 r` for `r K_5` by `-15.33%`. -/
theorem hasBalancedRainbowPropertyAt_r_K5_127_5 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 127 * r ≤ 5 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))) m := by
  rcases two_edge_iterated_packing_Kk 5 (by decide) (77 / 127) (1 / 10000)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s hs _ => by
        have he5 : ((5 : ℕ).choose 2 : ℝ) = 10 := by exact_mod_cast (by decide : (5 : ℕ).choose 2 = 10)
        dsimp only; rw [he5]
        let u : ℝ := s - 1 / 16
        have hid : (((5 - 3 : ℕ) : ℝ) * (77 / 127 + (10 - 2) / 10 * s) - ((5 - 4 : ℕ) : ℝ)) ^ 3 -
            (77 / 127 + (10 - 2) / 10 * s) * (4 / 10 * s + 1 / 10 * (1 - 77 / 127 - s) ^ 2 + 1 / 10000) =
            (115387 / 63500) * (u + 1426729297 / 23446638400) ^ 2 +
            44112740847438391 / 302536664602880000000 +
            (502 / 125) * s * u ^ 2 := by dsimp only [u]; norm_num; ring
        have hnn : 0 ≤ (115387 / 63500 : ℝ) * (u + 1426729297 / 23446638400) ^ 2 +
            44112740847438391 / 302536664602880000000 + (502 / 125) * s * u ^ 2 := by positivity
        linarith) with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
  have he5 : ((5 : ℕ).choose 2 : ℝ) = 10 := by exact_mod_cast (by decide : (5 : ℕ).choose 2 = 10)
  have hrm_r : (127 : ℝ) * (r : ℝ) ≤ 5 * (m : ℝ) := by exact_mod_cast hrm
  rw [he5]; linarith

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_K5_127_5`. -/
theorem fc_hasRainbow_r_K5_127_5 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 127 * r ≤ 5 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K5_127_5 with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Headline 3 (`r K_6` at `160 r ≤ 3 m`, slope `53.333 r` vs Wave 1 `60 r`):**
Shatters Wave 1's Turán-minus-1 barrier `60 r` for `r K_6` by `-11.11%`. -/
theorem hasBalancedRainbowPropertyAt_r_K6_160_3 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 160 * r ≤ 3 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 6))) m := by
  rcases two_edge_iterated_packing_Kk 6 (by decide) (23 / 32) (1 / 100000)
      (by norm_num) (by norm_num) (by norm_num)
      (fun s hs _ => by
        have he6 : ((6 : ℕ).choose 2 : ℝ) = 15 := by exact_mod_cast (by decide : (6 : ℕ).choose 2 = 15)
        dsimp only; rw [he6]
        let u : ℝ := s - 1 / 40
        have hid : (((6 - 3 : ℕ) : ℝ) * (23 / 32 + (15 - 2) / 15 * s) - ((6 - 4 : ℕ) : ℝ)) ^ 3 -
            (23 / 32 + (15 - 2) / 15 * s) * (4 / 15 * s + 1 / 15 * (1 - 23 / 32 - s) ^ 2 + 1 / 100000) =
            (14243 / 3750) * (u + 3601709 / 136732800) ^ 2 +
            51164175179 / 4922380800000000 +
            (19708 / 1125) * s * u ^ 2 := by dsimp only [u]; norm_num; ring
        have hnn : 0 ≤ (14243 / 3750 : ℝ) * (u + 3601709 / 136732800) ^ 2 +
            51164175179 / 4922380800000000 + (19708 / 1125) * s * u ^ 2 := by positivity
        linarith) with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
  have he6 : ((6 : ℕ).choose 2 : ℝ) = 15 := by exact_mod_cast (by decide : (6 : ℕ).choose 2 = 15)
  have hrm_r : (160 : ℝ) * (r : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast hrm
  rw [he6]; linarith

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_K6_160_3`. -/
theorem fc_hasRainbow_r_K6_160_3 :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 160 * r ≤ 3 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 6))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K6_160_3 with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- Shared 2-line universal linear-lower-bound criterion for `two_edge_iterated_packing_Kk` (`k ≥ 6`). -/
private lemma universal_cond_I_II {k : ℕ} (hk : 6 ≤ k) {ρ₀ gap s : ℝ}
    (hρ₀_ge : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀) (hρ₁ : ρ₀ < 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1 - ρ₀) (hgap : 0 < gap)
    (hI : (1 / (k.choose 2 : ℝ)) * (1 - ρ₀) ^ 2 + gap ≤ (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 3)
    (hII : (4 : ℝ) ≤ 3 * (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 2 *
      ((k - 3 : ℕ) : ℝ) * ((k.choose 2 : ℝ) - 2)) :
    let e : ℝ := (k.choose 2 : ℝ)
    let ρs : ℝ := ρ₀ + ((e - 2) / e) * s
    ρs * ((4 / e) * s + (1 / e) * (1 - ρ₀ - s) ^ 2 + gap) ≤
      (((k - 3 : ℕ) : ℝ) * ρs - ((k - 4 : ℕ) : ℝ)) ^ 3 := by
  dsimp only
  set e : ℝ := (k.choose 2 : ℝ)
  have he_ge15 : 15 ≤ k.choose 2 := (by decide : (6 : ℕ).choose 2 = 15) ▸ Nat.choose_le_choose 2 hk
  have he_pos : 0 < e := by dsimp only [e]; exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 15) he_ge15)
  set δ₀ : ℝ := ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)
  have hδ₀ : 0 < δ₀ := by
    have hk3 : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 3)
    have := (div_lt_iff₀ hk3).mp hρ₀_ge; dsimp only [δ₀]; linarith
  set D₁ : ℝ := ((k - 3 : ℕ) : ℝ) * ((e - 2) / e)
  have hρs_le : ρ₀ + ((e - 2) / e) * s ≤ 1 := by
    have : (e - 2) / e ≤ 1 := by rw [div_le_one he_pos]; linarith
    nlinarith
  have hsq_le : (1 - ρ₀ - s) ^ 2 ≤ (1 - ρ₀) ^ 2 := by nlinarith
  have hLHS : (ρ₀ + ((e - 2) / e) * s) * ((4 / e) * s + (1 / e) * (1 - ρ₀ - s) ^ 2 + gap) ≤
      (4 / e) * s + (1 / e) * (1 - ρ₀) ^ 2 + gap := by
    have hnn : 0 ≤ (4 / e) * s + (1 / e) * (1 - ρ₀ - s) ^ 2 + gap := by positivity
    have h1 := mul_le_mul_of_nonneg_right hρs_le hnn
    have h2 : (1 / e) * (1 - ρ₀ - s) ^ 2 ≤ (1 / e) * (1 - ρ₀) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    linarith
  have hcub : δ₀ ^ 3 + 3 * δ₀ ^ 2 * D₁ * s ≤ (δ₀ + D₁ * s) ^ 3 := by
    have hD1_nn : 0 ≤ D₁ * s := by
      have he2 : 0 ≤ (e - 2) / e := by
        apply div_nonneg _ he_pos.le
        have : (15 : ℝ) ≤ e := by dsimp only [e]; exact_mod_cast he_ge15
        linarith
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he2) hs0
    have : (δ₀ + D₁ * s) ^ 3 = δ₀ ^ 3 + 3 * δ₀ ^ 2 * (D₁ * s) + 3 * δ₀ * (D₁ * s) ^ 2 + (D₁ * s) ^ 3 := by ring
    nlinarith [sq_nonneg (D₁ * s)]
  have hII' : (4 / e) * s ≤ 3 * δ₀ ^ 2 * D₁ * s := by
    have : (4 / e) ≤ 3 * δ₀ ^ 2 * D₁ := by
      dsimp only [D₁]
      rw [show 3 * δ₀ ^ 2 * (((k - 3 : ℕ) : ℝ) * ((e - 2) / e)) =
          (3 * δ₀ ^ 2 * ((k - 3 : ℕ) : ℝ) * (e - 2)) / e by ring]
      exact div_le_div_of_nonneg_right hII he_pos.le
    exact mul_le_mul_of_nonneg_right this hs0
  have heq : ((k - 3 : ℕ) : ℝ) * (ρ₀ + ((e - 2) / e) * s) - ((k - 4 : ℕ) : ℝ) = δ₀ + D₁ * s := by
    dsimp only [δ₀, D₁]; ring
  rw [heq]; linarith

/-- **Headline 4 (Uniform Break for ALL `k ≥ 4`):**
`(10k - 23) * C(k, 2) * r ≤ 10 * m` strictly beats Wave 1's `(k - 2) * C(k, 2) * r` for ALL `k ≥ 4`! -/
theorem hasBalancedRainbowPropertyAt_r_Kk_uniform_break (k : ℕ) (hk : 4 ≤ k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (10 * k - 23) * k.choose 2 * r ≤ 10 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  by_cases hk4 : k = 4
  · subst hk4; rcases hasBalancedRainbowPropertyAt_r_K4_61_6 with ⟨r₀, hr₀⟩
    refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
    have : (10 * 4 - 23) * (4 : ℕ).choose 2 = 102 := by decide
    rw [this] at hrm; omega
  · by_cases hk5 : k = 5
    · subst hk5; rcases hasBalancedRainbowPropertyAt_r_K5_127_5 with ⟨r₀, hr₀⟩
      refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
      have : (10 * 5 - 23) * (5 : ℕ).choose 2 = 270 := by decide
      rw [this] at hrm; omega
    · have hk6 : 6 ≤ k := by omega
      set M : ℝ := 10 * (k : ℝ) - 23
      have hM_pos : 0 < M := by
        have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
        dsimp only [M]; linarith
      set ρ₀ : ℝ := (10 * (k : ℝ) - 33) / M
      set gap : ℝ := 1 / M ^ 3
      have hk3_eq : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := Nat.cast_sub (by omega)
      have hk4_eq : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := Nat.cast_sub (by omega)
      have hM_def : M = 10 * (k : ℝ) - 23 := rfl
      have h1ρ : 1 - ρ₀ = 10 / M := by
        change 1 - (10 * (k : ℝ) - 33) / M = 10 / M
        field_simp [hM_pos.ne']; linarith [hM_def]
      have hδ₀_eq : ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ) = 7 / M := by
        rw [hk3_eq, hk4_eq]; change ((k : ℝ) - 3) * ((10 * (k : ℝ) - 33) / M) - ((k : ℝ) - 4) = 7 / M
        field_simp [hM_pos.ne']; rw [hM_def]; ring
      have hρ₀_gt : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀ := by
        rw [div_lt_iff₀ (by rw [hk3_eq]; linarith [show (6 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk6])]
        have : 0 < 7 / M := by positivity
        linarith [hδ₀_eq]
      have hρ₁ : ρ₀ < 1 := by change (10 * (k : ℝ) - 33) / M < 1; rw [div_lt_one hM_pos]; linarith [hM_def]
      have he_eq : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        have hnat : 2 * k.choose 2 = k * (k - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
        have hr : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
          have := (by exact_mod_cast hnat : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ))
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this; exact this
        linarith
      have hI : (1 / (k.choose 2 : ℝ)) * (1 - ρ₀) ^ 2 + gap ≤ (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 3 := by
        rw [hδ₀_eq, h1ρ]
        have he_pos : 0 < (k.choose 2 : ℝ) := by
          exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 15) ((by decide : (6 : ℕ).choose 2 = 15) ▸ Nat.choose_le_choose 2 hk6))
        have hsimp : (1 / (k.choose 2 : ℝ)) * (10 / M) ^ 2 + 1 / M ^ 3 ≤ (7 / M) ^ 3 ↔
            100 * M + (k.choose 2 : ℝ) ≤ 343 * (k.choose 2 : ℝ) := by
          field_simp [he_pos.ne', hM_pos.ne']; exact ⟨fun h => by linarith, fun h => by linarith⟩
        rw [hsimp, he_eq]
        have hu : 0 ≤ (k : ℝ) - 6 := by
          have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
          linarith
        rw [hM_def]; nlinarith
      have hII : (4 : ℝ) ≤ 3 * (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 2 *
          ((k - 3 : ℕ) : ℝ) * ((k.choose 2 : ℝ) - 2) := by
        rw [hδ₀_eq, hk3_eq, he_eq]
        have hsimp : (4 : ℝ) ≤ 3 * (7 / M) ^ 2 * ((k : ℝ) - 3) * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 2) ↔
            8 * M ^ 2 ≤ 147 * ((k : ℝ) - 3) * ((k : ℝ) * ((k : ℝ) - 1) - 4) := by
          field_simp [hM_pos.ne']; exact ⟨fun h => by linarith, fun h => by linarith⟩
        rw [hsimp]
        have hu : 0 ≤ (k : ℝ) - 6 := by
          have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
          linarith
        rw [hM_def]; nlinarith [sq_nonneg ((k : ℝ) - 6), mul_nonneg hu (sq_nonneg ((k : ℝ) - 6))]
      rcases two_edge_iterated_packing_Kk k (by omega) ρ₀ gap hρ₀_gt hρ₁ (by positivity)
          (fun s hs0 hs1 => universal_cond_I_II hk6 hρ₀_gt hρ₁ hs0 hs1 (by positivity) hI hII)
          with ⟨r₀, hr₀⟩
      refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
      rw [h1ρ, div_mul_eq_mul_div, le_div_iff₀ hM_pos]
      have hrm_r : M * (k.choose 2 : ℝ) * (r : ℝ) ≤ 10 * (m : ℝ) := by
        have hM_nat : ((10 * k - 23 : ℕ) : ℝ) = M := by
          rw [Nat.cast_sub (by omega : 23 ≤ 10 * k)]; push_cast; rfl
        have := (by exact_mod_cast hrm : ((10 * k - 23 : ℕ) : ℝ) * (k.choose 2 : ℝ) * (r : ℝ) ≤ 10 * (m : ℝ))
        rwa [hM_nat] at this
      linarith

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_Kk_uniform_break`. -/
theorem fc_hasRainbow_r_Kk_uniform_break (k : ℕ) (hk : 4 ≤ k) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (10 * k - 23) * k.choose 2 * r ≤ 10 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_Kk_uniform_break k hk with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have he1 : 1 ≤ k.choose 2 := le_trans (by decide) ((by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 hk)
    have hpos : 1 ≤ (10 * k - 23) * k.choose 2 * r :=
      Nat.mul_pos (Nat.mul_pos (by omega) he1) (le_trans (le_max_right _ _) hr)
    omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Headline 5 (Asymptotic Turán-minus-2 Clique Packing Limit):**
For EVERY rational `ε = p / q > 0`, for all sufficiently large `k ≥ max 6 (4 q³ + 6)`,
`((k - 3) q + p) * C(k, 2) * r ≤ q * m` implies `HasBalancedRainbowPropertyAt (r K_k) m`,
improving Wave 1's `(k - 2)` limit down to `(k - 3)`! -/
theorem clique_packing_turan_minus_2_limit (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, ((k - 3) * q + p) * k.choose 2 * r ≤ q * m →
        HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  refine ⟨max 6 (4 * q ^ 3 + 6), fun k hk => ?_⟩
  have hk6 : 6 ≤ k := le_trans (le_max_left _ _) hk
  have hkq : 4 * q ^ 3 + 6 ≤ k := le_trans (le_max_right _ _) hk
  have hq_r : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hk_r : (4 * (q : ℝ) ^ 3 + 6) ≤ (k : ℝ) := by exact_mod_cast hkq
  set M : ℝ := ((k : ℝ) - 3) * (q : ℝ) + 1
  have hM_def : M = ((k : ℝ) - 3) * (q : ℝ) + 1 := rfl
  have hM_pos : 0 < M := by
    have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
    rw [hM_def]; nlinarith
  set ρ₀ : ℝ := (((k : ℝ) - 4) * (q : ℝ) + 1) / M
  set gap : ℝ := 1 / (2 * M ^ 3)
  have hk3_eq : ((k - 3 : ℕ) : ℝ) = (k : ℝ) - 3 := Nat.cast_sub (by omega)
  have hk4_eq : ((k - 4 : ℕ) : ℝ) = (k : ℝ) - 4 := Nat.cast_sub (by omega)
  have h1ρ : 1 - ρ₀ = (q : ℝ) / M := by
    change 1 - (((k : ℝ) - 4) * (q : ℝ) + 1) / M = (q : ℝ) / M
    field_simp [hM_pos.ne']; linarith [hM_def]
  have hδ₀_eq : ((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ) = 1 / M := by
    rw [hk3_eq, hk4_eq]; change ((k : ℝ) - 3) * ((((k : ℝ) - 4) * (q : ℝ) + 1) / M) - ((k : ℝ) - 4) = 1 / M
    field_simp [hM_pos.ne']; rw [hM_def]; ring
  have hρ₀_gt : ((k - 4 : ℕ) : ℝ) / ((k - 3 : ℕ) : ℝ) < ρ₀ := by
    rw [div_lt_iff₀ (by rw [hk3_eq]; linarith [show (6 : ℝ) ≤ (k : ℝ) by exact_mod_cast hk6])]
    have : 0 < 1 / M := by positivity
    linarith [hδ₀_eq]
  have hρ₁ : ρ₀ < 1 := by
    change (((k : ℝ) - 4) * (q : ℝ) + 1) / M < 1; rw [div_lt_one hM_pos]; linarith [hM_def]
  have he_eq : (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd]
    have hr : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have := (by exact_mod_cast hnat : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ))
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this; exact this
    linarith
  have hI : (1 / (k.choose 2 : ℝ)) * (1 - ρ₀) ^ 2 + gap ≤ (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 3 := by
    rw [hδ₀_eq]
    rw [h1ρ]
    have he_pos : 0 < (k.choose 2 : ℝ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 15) ((by decide : (6 : ℕ).choose 2 = 15) ▸ Nat.choose_le_choose 2 hk6))
    have hsimp : (1 / (k.choose 2 : ℝ)) * ((q : ℝ) / M) ^ 2 + 1 / (2 * M ^ 3) ≤ (1 / M) ^ 3 ↔
        2 * (q : ℝ) ^ 2 * M ≤ (k.choose 2 : ℝ) := by
      field_simp [he_pos.ne', hM_pos.ne']; constructor <;> intro h <;> linarith
    rw [hsimp, he_eq]
    have hk_ge_q : 4 * (q : ℝ) ^ 3 ≤ (k : ℝ) - 6 := by linarith
    dsimp only [M]; nlinarith [pow_nonneg (show 0 ≤ (q : ℝ) - 1 by linarith) 2]
  have hII : (4 : ℝ) ≤ 3 * (((k - 3 : ℕ) : ℝ) * ρ₀ - ((k - 4 : ℕ) : ℝ)) ^ 2 *
      ((k - 3 : ℕ) : ℝ) * ((k.choose 2 : ℝ) - 2) := by
    rw [hδ₀_eq, hk3_eq, he_eq]
    have hsimp : (4 : ℝ) ≤ 3 * (1 / M) ^ 2 * ((k : ℝ) - 3) * ((k : ℝ) * ((k : ℝ) - 1) / 2 - 2) ↔
        8 * M ^ 2 ≤ 3 * ((k : ℝ) - 3) * ((k : ℝ) * ((k : ℝ) - 1) - 4) := by
      field_simp [hM_pos.ne']; constructor <;> intro h <;> linarith
    rw [hsimp]
    have hM_le : M ≤ (k : ℝ) * (q : ℝ) := by dsimp only [M]; nlinarith
    have h1 : 8 * M ^ 2 ≤ 8 * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 := by nlinarith [hM_pos]
    have h2 : 8 * (k : ℝ) ^ 2 * (q : ℝ) ^ 2 ≤ 3 * ((k : ℝ) - 3) * ((k : ℝ) * ((k : ℝ) - 1) - 4) := by
      have hk6_r : (6 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk6
      have hq2_le : 4 * (q : ℝ) ^ 2 ≤ (k : ℝ) - 6 := by nlinarith
      nlinarith
    linarith
  rcases two_edge_iterated_packing_Kk k (by omega) ρ₀ gap hρ₀_gt hρ₁ (by positivity)
      (fun s hs0 hs1 => universal_cond_I_II hk6 hρ₀_gt hρ₁ hs0 hs1 (by positivity) hI hII)
      with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => hr₀ r hr m ?_⟩
  rw [h1ρ, div_mul_eq_mul_div, le_div_iff₀ hM_pos]
  have hred : ((k - 3) * q + 1) * k.choose 2 * r ≤ q * m :=
    le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_right _ (by omega))) hrm
  have hr_cast : M * (k.choose 2 : ℝ) * (r : ℝ) ≤ (q : ℝ) * (m : ℝ) := by
    have := (by exact_mod_cast hred : (((k - 3) * q + 1 : ℕ) : ℝ) * (k.choose 2 : ℝ) * (r : ℝ) ≤ (q : ℝ) * (m : ℝ))
    push_cast [Nat.cast_sub (by omega : 3 ≤ k)] at this; exact this
  linarith

/-- Direct `FormalConjectures` bridge for `clique_packing_turan_minus_2_limit`. -/
theorem fc_hasRainbow_r_Kk_turan_minus_2_limit (p q : ℕ) (hp : 0 < p) (hq : 0 < q) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, ((k - 3) * q + p) * k.choose 2 * r ≤ q * m →
        ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
          ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
            ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases clique_packing_turan_minus_2_limit p q hp hq with ⟨k₀, hk₀⟩
  refine ⟨max k₀ 4, fun k hk => ?_⟩
  rcases hk₀ k (le_trans (le_max_left _ _) hk) with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have he1 : 1 ≤ k.choose 2 :=
      le_trans (by decide) ((by decide : (4 : ℕ).choose 2 = 6) ▸ Nat.choose_le_choose 2 (le_trans (le_max_right _ _) hk))
    have hpos : 1 ≤ ((k - 3) * q + p) * k.choose 2 * r :=
      Nat.mul_pos (Nat.mul_pos (by omega) he1) (le_trans (le_max_right _ _) hr)
    by_contra hm0; simp [show m = 0 by omega] at hrm; omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

end Erdos811.MultiEdgeAugmentingPacking
