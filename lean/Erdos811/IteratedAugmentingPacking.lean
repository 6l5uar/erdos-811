import Erdos811.Core
import Erdos811.CkUniform
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalPackingLaw
import Erdos811.AugmentingPackingLaw
import Erdos811.UniversalAugmentingPacking
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Multi-Round Augmenting-Exchange Packing Engine (`IteratedAugmentingPacking.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Extends Wave 14's 1-round 2-for-1 block-swap engine (`UniversalAugmentingPacking.lean`)
to an arbitrary finite depth `L` via an inductive augmenting hierarchy and a sound
**Depth-`L` Unwinding Lemma** (`unwinding_lemma`), eliminating the `+ 1` slope penalty
across all critical-vertex packing families and unlocking superlinear iterated gains for
`K_{2, b}`-deletion graphs:

1. **Master Iterated Critical-Vertex Packing Limit (`critical_vertex_iterated_packing_limit`):**
   For every finite graph `F` on `Fin (v + 1)` (`v ≥ 2, e ≥ 3`) with edge `u₀ w₀`
   (`b = |N_F(w₀) \ {u₀}| ≥ 1`) such that `F - w₀` is properly `χ₁`-colorable
   (`χ₁ ≥ 2, χ₁ - 1 ≤ b`) with nonempty parts, and every rational `p / q > b`:
   `∃ r₀, ∀ r ≥ r₀, ∀ m, p * e * r ≤ q * m → HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m`.
2. **Exact Slope-1 Non-Bipartite Packing Law — ALL Cycles `r C_k` (`k ≥ 3`):**
   `cycle_packing_ratio_limit_one` + `fc_hasRainbow_r_Ck_ratio_limit_one`.
3. **Exact Slope-1 Packing Law — ALL Degree-2-Bipartitizable Graphs:**
   `deg2_bipartitizable_packing_ratio_limit_one` + `fc_hasRainbow_r_deg2_bipartitizable_limit_one`.
4. **Exact Turán-Minus-1 Slope `(k - 2) C(k, 2)` — ALL Cliques `r K_k` (`k ≥ 3`):**
   `clique_packing_turan_slope_limit` + `fc_hasRainbow_r_Kk_turan_slope_limit`.
5. **Superlinear `K_{2, b}`-Deletion Iterated Packing:**
   - `hasBalancedRainbowPropertyAt_r_K4Minus_5455r` + `fc_hasRainbow_r_K4Minus_5455r`
     (`60 * r ≤ 11 * m`, slope `5.455 r`, slashing `8 r` by 31.8%).
   - `hasBalancedRainbowPropertyAt_r_B3_875r` + `fc_hasRainbow_r_B3_875r`
     (`35 * r ≤ 4 * m`, slope `8.75 r`, slashing `13 r` by 32.7%).
-/

namespace Erdos811.IteratedAugmentingPacking

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.UniversalPackingLaw Erdos811.AugmentingPackingLaw
open Erdos811.UniversalAugmentingPacking
open scoped BigOperators Classical

/-! ### 1. Abstract Packing State, `RainCompletions`, and Universal Avoidance Bounds -/

/-- Rainbow copies of `F` mapping the distinguished edge `u₀ w₀` to color `a` and all
other edges of `F` into `W_set`. -/
noncomputable def RainCompletions {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ : Fin V)
    (W_set : Finset (Fin m)) (a : Fin m) : Finset (Fin V → Fin n) :=
  Finset.univ.filter fun f : Fin V → Fin n =>
    Function.Injective f ∧
    c.color (f u₀) (f w₀) = a ∧
    (∀ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y → c.color (f x) (f y) ∈ W_set) ∧
    (∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))

/-- Validity predicate for a family of `s` pairwise vertex- and color-disjoint rainbow
copies of `F`. -/
def IsValidPacking {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (P : Fin s → (Fin V ↪ Fin n)) : Prop :=
  (∀ i : Fin s, ∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
    c.color (P i x₁) (P i y₁) = c.color (P i x₂) (P i y₂) → s(x₁, y₁) = s(x₂, y₂)) ∧
  (∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (P i)) (Finset.univ.image (P j))) ∧
  (∀ i j : Fin s, i ≠ j → Disjoint (edgeColorSet c F (P i)) (edgeColorSet c F (P j)))

/-- Colors unused by packing `P`. -/
noncomputable def unusedColors {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (P : Fin s → (Fin V ↪ Fin n)) :
    Finset (Fin m) :=
  Finset.univ \ Finset.univ.biUnion (fun i : Fin s => edgeColorSet c F (P i))

/-- Vertices occupied by packing `P`. -/
def packVerts {n V s : ℕ} (P : Fin s → (Fin V ↪ Fin n)) : Finset (Fin n) :=
  Finset.univ.biUnion (fun i : Fin s => Finset.univ.image (P i))

private lemma card_packVerts_eq {n V s : ℕ} (P : Fin s → (Fin V ↪ Fin n))
    (hdisjV : ∀ i j : Fin s, i ≠ j →
      Disjoint (Finset.univ.image (P i)) (Finset.univ.image (P j))) :
    (packVerts P).card = s * V := by
  unfold packVerts
  rw [Finset.card_biUnion (fun i _ j _ h => hdisjV i j h)]
  have h1 : ∀ i : Fin s, (Finset.univ.image (P i)).card = V := fun i => by
    rw [Finset.card_image_of_injective _ (P i).injective, Finset.card_univ, Fintype.card_fin]
  simp [h1]

private lemma card_unusedColors_eq {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (P : Fin s → (Fin V ↪ Fin n))
    (hP : IsValidPacking c F P) :
    (unusedColors c F P).card = m - s * F.edgeFinset.card := by
  unfold unusedColors
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
      Finset.card_univ, Fintype.card_fin,
      Finset.card_biUnion (fun i _ j _ h => hP.2.2 i j h)]
  have h1 : ∀ i : Fin s, (edgeColorSet c F (P i)).card = F.edgeFinset.card := fun i =>
    card_edgeColorSet_eq c F (P i) (hP.1 i)
  simp [h1]

private lemma mem_edgeColorSet_iff {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (f : Fin V ↪ Fin n) (col : Fin m) :
    col ∈ edgeColorSet c F f ↔ ∃ x y : Fin V, F.Adj x y ∧ c.color (f x) (f y) = col := by
  unfold edgeColorSet
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    refine Sym2.ind (fun x y => ?_) e he
    intro hxy
    exact ⟨x, y, SimpleGraph.mem_edgeFinset.mp hxy, rfl⟩
  · rintro ⟨x, y, hxy, rfl⟩
    exact ⟨s(x, y), SimpleGraph.mem_edgeFinset.mpr hxy, rfl⟩

private lemma edgeColorSet_completion_props {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    {W_set : Finset (Fin m)} {a : Fin m} {emb : Fin V ↪ Fin n}
    (hf : (emb : Fin V → Fin n) ∈ RainCompletions c F u₀ w₀ W_set a) :
    a ∈ edgeColorSet c F emb ∧ (edgeColorSet c F emb).erase a ⊆ W_set := by
  rcases (Finset.mem_filter.mp hf).2 with ⟨_, ha_col, hW, _⟩
  refine ⟨(mem_edgeColorSet_iff c F emb a).mpr ⟨u₀, w₀, huw, ha_col⟩, ?_⟩
  intro col hcol
  rcases Finset.mem_erase.mp hcol with ⟨hne, hmem⟩
  rcases (mem_edgeColorSet_iff c F emb col).mp hmem with ⟨x, y, hxy, hcy⟩
  have hneq_e : s(x, y) ≠ s(u₀, w₀) := by
    intro heq
    apply hne
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hcy.symm.trans ha_col
    · exact hcy.symm.trans ((c.symm _ _).trans ha_col)
  exact hcy ▸ hW x y ⟨hxy, hneq_e⟩

private lemma card_neighborFinset_colorSubgraph_iter {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (x : Fin n) :
    ((colorSubgraph c C0).neighborFinset x).card = C0.card * t := by
  have heq : (colorSubgraph c C0).neighborFinset x =
      C0.biUnion fun a => c.colorNeighbors x a := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_biUnion]
    constructor
    · rintro ⟨hxy, hcol⟩; exact ⟨c.color x y, hcol, BalancedColoring.mem_colorNeighbors.mpr ⟨hxy.symm, rfl⟩⟩
    · rintro ⟨a, ha, hy⟩
      rcases BalancedColoring.mem_colorNeighbors.mp hy with ⟨hxy, hcol⟩
      exact ⟨hxy.symm, hcol.symm ▸ ha⟩
  have hpw : (C0 : Set (Fin m)).PairwiseDisjoint (fun a => c.colorNeighbors x a) := by
    intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro y h1 h2
    exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
      (BalancedColoring.mem_colorNeighbors.mp h2).2)
  rw [heq, Finset.card_biUnion hpw]
  simp [c.card_colorNeighbors]

private lemma card_fun_fixed_one_coord_and_edge {n m t V : ℕ} (c : BalancedColoring n m t)
    (x u₀ w₀ : Fin V) (huw : u₀ ≠ w₀) (hxw : x ≠ w₀) (z : Fin n) (a : Fin m) :
    (Finset.univ.filter fun f : Fin V → Fin n =>
      f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a).card ≤ n ^ (V - 2) * t := by
  let R : Finset (Fin V) := (Finset.univ.erase x).erase w₀
  have hR_card : R.card = V - 2 := by
    have hw_in : w₀ ∈ Finset.univ.erase x := Finset.mem_erase.mpr ⟨hxw.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem (Finset.mem_univ x),
        Finset.card_univ, Fintype.card_fin]; omega
  by_cases hxu : x = u₀
  · subst hxu
    let T := (Finset.univ : Finset (R → Fin n)).sigma fun _ => c.colorNeighbors z a
    have hT_card : T.card = n ^ (V - 2) * t := by
      rw [Finset.card_sigma]; simp [c.card_colorNeighbors, hR_card]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, f w₀⟩)
      (fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨hfx, hne, hcol⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          c.mem_colorNeighbors.mpr ⟨by rw [← hfx]; exact hne.symm, by rw [← hfx]; exact hcol⟩⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have hfx₁ := (Finset.mem_filter.mp hf₁).2.1
        have hfx₂ := (Finset.mem_filter.mp hf₂).2.1
        have h1 : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
        have h2 : f₁ w₀ = f₂ w₀ := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hiw : i = w₀
        · exact hiw ▸ h2
        · by_cases hix : i = x
          · exact hix ▸ (hfx₁.trans hfx₂.symm)
          · exact congrFun h1 ⟨i, Finset.mem_erase.mpr ⟨hiw, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩⟩⟩)
  · have hu_mem : u₀ ∈ R := Finset.mem_erase.mpr ⟨huw, Finset.mem_erase.mpr ⟨Ne.symm hxu, Finset.mem_univ _⟩⟩
    let T := (Finset.univ : Finset (R → Fin n)).sigma fun g => c.colorNeighbors (g ⟨u₀, hu_mem⟩) a
    have hT_card : T.card = n ^ (V - 2) * t := by
      rw [Finset.card_sigma]; simp [c.card_colorNeighbors, hR_card]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, f w₀⟩)
      (fun f hf => by
        rcases (Finset.mem_filter.mp hf).2 with ⟨_, hne, hcol⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          c.mem_colorNeighbors.mpr ⟨hne.symm, hcol⟩⟩)
      (fun f₁ hf₁ f₂ hf₂ heq => by
        have hfx₁ := (Finset.mem_filter.mp hf₁).2.1
        have hfx₂ := (Finset.mem_filter.mp hf₂).2.1
        have h1 : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
        have h2 : f₁ w₀ = f₂ w₀ := eq_of_heq (Sigma.mk.inj heq).2
        funext i
        by_cases hiw : i = w₀
        · exact hiw ▸ h2
        · by_cases hix : i = x
          · exact hix ▸ (hfx₁.trans hfx₂.symm)
          · exact congrFun h1 ⟨i, Finset.mem_erase.mpr ⟨hiw, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩⟩⟩)

private lemma card_fun_fixed_two_edges_general {n m t V : ℕ} (c : BalancedColoring n m t)
    (q₁ p₁ q₂ p₂ : Fin V)
    (hp12 : p₁ ≠ p₂) (hq1p1 : q₁ ≠ p₁) (hq1p2 : q₁ ≠ p₂) (hq2p1 : q₂ ≠ p₁) (hq2p2 : q₂ ≠ p₂)
    (a col : Fin m) :
    (Finset.univ.filter fun f : Fin V → Fin n =>
      f q₁ ≠ f p₁ ∧ c.color (f q₁) (f p₁) = a ∧
      f q₂ ≠ f p₂ ∧ c.color (f q₂) (f p₂) = col).card ≤ n ^ (V - 2) * t ^ 2 := by
  let R : Finset (Fin V) := (Finset.univ.erase p₁).erase p₂
  have hR_card : R.card = V - 2 := by
    have h2 : p₂ ∈ Finset.univ.erase p₁ := Finset.mem_erase.mpr ⟨hp12.symm, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ p₁),
        Finset.card_univ, Fintype.card_fin]; omega
  have hq1_mem : q₁ ∈ R := Finset.mem_erase.mpr ⟨hq1p2, Finset.mem_erase.mpr ⟨hq1p1, Finset.mem_univ _⟩⟩
  have hq2_mem : q₂ ∈ R := Finset.mem_erase.mpr ⟨hq2p2, Finset.mem_erase.mpr ⟨hq2p1, Finset.mem_univ _⟩⟩
  let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
    c.colorNeighbors (g ⟨q₁, hq1_mem⟩) a ×ˢ c.colorNeighbors (g ⟨q₂, hq2_mem⟩) col
  have hT_card : T.card = n ^ (V - 2) * t ^ 2 := by
    rw [Finset.card_sigma]
    have h1 : ∀ g : R → Fin n,
        (c.colorNeighbors (g ⟨q₁, hq1_mem⟩) a ×ˢ c.colorNeighbors (g ⟨q₂, hq2_mem⟩) col).card = t ^ 2 :=
      fun g => by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq]
    simp [h1, hR_card]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, (f p₁, f p₂)⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hn1, hc1, hn2, hc2⟩
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
        ⟨c.mem_colorNeighbors.mpr ⟨hn1.symm, hc1⟩, c.mem_colorNeighbors.mpr ⟨hn2.symm, hc2⟩⟩⟩)
    (fun f₁ _ f₂ _ heq => by
      have h1 : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
      have h2 : (f₁ p₁, f₁ p₂) = (f₂ p₁, f₂ p₂) := eq_of_heq (Sigma.mk.inj heq).2
      funext i
      by_cases hi1 : i = p₁
      · exact hi1 ▸ congrArg Prod.fst h2
      · by_cases hi2 : i = p₂
        · exact hi2 ▸ congrArg Prod.snd h2
        · exact congrFun h1 ⟨i, Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ _⟩⟩⟩)

private lemma card_fun_same_color_pair_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (x₁ y₁ x₂ y₂ : Fin V) (h2 : x₂ ≠ y₂) (hne_e : s(x₁, y₁) ≠ s(x₂, y₂)) :
    (Finset.univ.filter fun f : Fin V → Fin n =>
      Function.Injective f ∧ c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂)).card ≤
      n ^ (V - 1) * t := by
  have hex : ∃ q p : Fin V, s(q, p) = s(x₂, y₂) ∧ p ≠ x₁ ∧ p ≠ y₁ := by
    by_cases hy : y₂ ≠ x₁ ∧ y₂ ≠ y₁
    · exact ⟨x₂, y₂, rfl, hy.1, hy.2⟩
    · have hx : x₂ ≠ x₁ ∧ x₂ ≠ y₁ := by
        by_contra hnx
        apply hne_e
        have hmx : x₂ = x₁ ∨ x₂ = y₁ := by tauto
        have hmy : y₂ = x₁ ∨ y₂ = y₁ := by tauto
        rcases hmx with rfl | rfl <;> rcases hmy with rfl | rfl
        · exact (h2 rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (h2 rfl).elim
      exact ⟨y₂, x₂, Sym2.eq_swap, hx.1, hx.2⟩
  rcases hex with ⟨q, p, hqp_eq, hpx1, hpy1⟩
  have hqp : q ≠ p := by
    intro h; subst h
    rcases Sym2.eq_iff.mp hqp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact h2 rfl
  let R : Finset (Fin V) := Finset.univ.erase p
  have hR_card : R.card = V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
  have hx1R : x₁ ∈ R := Finset.mem_erase.mpr ⟨hpx1.symm, Finset.mem_univ _⟩
  have hy1R : y₁ ∈ R := Finset.mem_erase.mpr ⟨hpy1.symm, Finset.mem_univ _⟩
  have hqR : q ∈ R := Finset.mem_erase.mpr ⟨hqp, Finset.mem_univ _⟩
  let T := (Finset.univ : Finset (R → Fin n)).sigma fun g =>
    c.colorNeighbors (g ⟨q, hqR⟩) (c.color (g ⟨x₁, hx1R⟩) (g ⟨y₁, hy1R⟩))
  have hT_card : T.card = n ^ (V - 1) * t := by
    rw [Finset.card_sigma]; simp [c.card_colorNeighbors, hR_card]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f => ⟨fun r => f r.1, f p⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hcol⟩
      have hcq : c.color (f q) (f p) = c.color (f x₂) (f y₂) := by
        rcases Sym2.eq_iff.mp hqp_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact c.symm _ _
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        c.mem_colorNeighbors.mpr ⟨hinj.ne hqp.symm, hcq.trans hcol.symm⟩⟩)
    (fun f₁ _ f₂ _ heq => by
      have h1' : (fun r : R => f₁ r.1) = (fun r : R => f₂ r.1) := congrArg Sigma.fst heq
      have h2' : f₁ p = f₂ p := eq_of_heq (Sigma.mk.inj heq).2
      funext i
      by_cases hip : i = p
      · exact hip ▸ h2'
      · exact congrFun h1' ⟨i, Finset.mem_erase.mpr ⟨hip, Finset.mem_univ _⟩⟩)

private lemma card_rainCompletions_hit_vertex_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a : Fin m) (z : Fin n) :
    ((RainCompletions c F u₀ w₀ W_set a).filter (fun f => ∃ x : Fin V, f x = z)).card ≤
      V * n ^ (V - 2) * t := by
  have hsub : (RainCompletions c F u₀ w₀ W_set a).filter (fun f => ∃ x : Fin V, f x = z) ⊆
      Finset.univ.biUnion fun x : Fin V =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hrc, x, hfx⟩
    rcases (Finset.mem_filter.mp hrc).2 with ⟨hinj, hcol, _, _⟩
    exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hfx, hinj.ne (F.ne_of_adj huw), hcol⟩⟩
  calc ((RainCompletions c F u₀ w₀ W_set a).filter (fun f => ∃ x : Fin V, f x = z)).card
      ≤ ∑ x : Fin V, (Finset.univ.filter fun f : Fin V → Fin n =>
            f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _x : Fin V, n ^ (V - 2) * t := Finset.sum_le_sum fun x _ => by
          by_cases hxw : x = w₀
          · have heq : (Finset.univ.filter fun f : Fin V → Fin n =>
                f x = z ∧ f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a) =
                (Finset.univ.filter fun f : Fin V → Fin n =>
                  f x = z ∧ f w₀ ≠ f u₀ ∧ c.color (f w₀) (f u₀) = a) := by
              ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, (c.symm _ _).trans h3⟩,
                     fun ⟨h1, h2, h3⟩ => ⟨h1, h2.symm, (c.symm _ _).trans h3⟩⟩
            rw [heq]
            exact card_fun_fixed_one_coord_and_edge c x w₀ u₀ (F.ne_of_adj huw).symm
              (hxw.symm ▸ (F.ne_of_adj huw).symm) z a
          · exact card_fun_fixed_one_coord_and_edge c x u₀ w₀ (F.ne_of_adj huw) hxw z a
    _ = V * n ^ (V - 2) * t := by simp [mul_assoc]

private lemma card_rainCompletions_hit_color_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a col : Fin m) :
    ((RainCompletions c F u₀ w₀ W_set a).filter
      (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col)).card ≤
      (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 := by
  let E' := (deleteEdge F u₀ w₀).edgeFinset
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
    · rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hinj.ne (by rw [h1, h2]; exact F.ne_of_adj hxy.1)
      · exact hinj.ne (by rw [h1, h2]; exact (F.ne_of_adj hxy.1).symm)
    · rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hcy
      · rw [h1, h2, c.symm]; exact hcy
  have hper : ∀ ed ∈ E', (Finset.univ.filter fun f : Fin V → Fin n =>
      f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a ∧
      f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = col).card ≤
      n ^ (V - 2) * t ^ 2 := by
    intro ed hed
    have hadj : (deleteEdge F u₀ w₀).Adj ed.out.1 ed.out.2 := by
      have hm_e : s(ed.out.1, ed.out.2) ∈ E' := by
        change Quot.mk _ ed.out ∈ E'; rw [Quot.out_eq ed]; exact hed
      exact SimpleGraph.mem_edgeFinset.mp hm_e
    set x := ed.out.1; set y := ed.out.2
    have hxy : x ≠ y := F.ne_of_adj hadj.1
    have huw_ne : u₀ ≠ w₀ := F.ne_of_adj huw
    have hne_s : s(x, y) ≠ s(u₀, w₀) := hadj.2
    have hex : ∃ (q₁ p₁ q₂ p₂ : Fin V),
        s(q₁, p₁) = s(u₀, w₀) ∧ s(q₂, p₂) = s(x, y) ∧
        p₁ ≠ p₂ ∧ q₁ ≠ p₁ ∧ q₁ ≠ p₂ ∧ q₂ ≠ p₁ ∧ q₂ ≠ p₂ := by
      by_cases hx1 : x = u₀
      · have hyw : y ≠ w₀ := fun h => hne_s (by rw [hx1, h])
        have hyu : y ≠ u₀ := fun h => hxy (hx1.trans h.symm)
        exact ⟨u₀, w₀, x, y, rfl, rfl, hyw.symm, huw_ne, hyu.symm, hx1 ▸ huw_ne, hxy⟩
      · by_cases hx2 : x = w₀
        · have hyu : y ≠ u₀ := fun h => hne_s (by rw [hx2, h, Sym2.eq_swap])
          have hyw : y ≠ w₀ := fun h => hxy (hx2.trans h.symm)
          exact ⟨w₀, u₀, x, y, Sym2.eq_swap, rfl, hyu.symm, huw_ne.symm, hyw.symm, hx2 ▸ huw_ne.symm, hxy⟩
        · by_cases hy1 : y = u₀
          · exact ⟨u₀, w₀, y, x, rfl, Sym2.eq_swap, Ne.symm hx2, huw_ne, Ne.symm hx1, hy1 ▸ huw_ne, hxy.symm⟩
          · by_cases hy2 : y = w₀
            · exact ⟨w₀, u₀, y, x, Sym2.eq_swap, Sym2.eq_swap, Ne.symm hx1, huw_ne.symm, Ne.symm hx2, hy2 ▸ huw_ne.symm, hxy.symm⟩
            · exact ⟨u₀, w₀, x, y, rfl, rfl, Ne.symm hy2, huw_ne, Ne.symm hy1, hx2, hxy⟩
    rcases hex with ⟨q₁, p₁, q₂, p₂, h1, h2, hp12, hq1p1, hq1p2, hq2p1, hq2p2⟩
    have heq_f : (Finset.univ.filter fun f : Fin V → Fin n =>
        f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a ∧ f x ≠ f y ∧ c.color (f x) (f y) = col) =
        (Finset.univ.filter fun f : Fin V → Fin n =>
          f q₁ ≠ f p₁ ∧ c.color (f q₁) (f p₁) = a ∧ f q₂ ≠ f p₂ ∧ c.color (f q₂) (f p₂) = col) := by
      ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have ha_iff : (f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a) ↔
          (f q₁ ≠ f p₁ ∧ c.color (f q₁) (f p₁) = a) := by
        rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact ⟨fun ⟨hn, hc⟩ => ⟨hn.symm, (c.symm _ _).trans hc⟩,
                 fun ⟨hn, hc⟩ => ⟨hn.symm, (c.symm _ _).trans hc⟩⟩
      have hb_iff : (f x ≠ f y ∧ c.color (f x) (f y) = col) ↔
          (f q₂ ≠ f p₂ ∧ c.color (f q₂) (f p₂) = col) := by
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact ⟨fun ⟨hn, hc⟩ => ⟨hn.symm, (c.symm _ _).trans hc⟩,
                 fun ⟨hn, hc⟩ => ⟨hn.symm, (c.symm _ _).trans hc⟩⟩
      exact ⟨fun ⟨h1, h2, h3, h4⟩ =>
          let ha := ha_iff.mp ⟨h1, h2⟩; let hb := hb_iff.mp ⟨h3, h4⟩
          ⟨ha.1, ha.2, hb.1, hb.2⟩,
        fun ⟨h1, h2, h3, h4⟩ =>
          let ha := ha_iff.mpr ⟨h1, h2⟩; let hb := hb_iff.mpr ⟨h3, h4⟩
          ⟨ha.1, ha.2, hb.1, hb.2⟩⟩
    rw [heq_f]
    exact card_fun_fixed_two_edges_general c q₁ p₁ q₂ p₂ hp12 hq1p1 hq1p2 hq2p1 hq2p2 a col
  calc ((RainCompletions c F u₀ w₀ W_set a).filter
        (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col)).card
      ≤ ∑ ed ∈ E', (Finset.univ.filter fun f : Fin V → Fin n =>
            f u₀ ≠ f w₀ ∧ c.color (f u₀) (f w₀) = a ∧
            f ed.out.1 ≠ f ed.out.2 ∧ c.color (f ed.out.1) (f ed.out.2) = col).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _ed ∈ E', n ^ (V - 2) * t ^ 2 := Finset.sum_le_sum hper
    _ = E'.card * (n ^ (V - 2) * t ^ 2) := by simp
    _ = (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 := by
          rw [show E'.card = F.edgeFinset.card - 1 from card_deleteEdge_edgeFinset F u₀ w₀ huw]; ring

private lemma exists_rainCompletion_avoiding {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a : Fin m)
    (V_forb : Finset (Fin n)) (C_forb : Finset (Fin m)) (ha_not : a ∉ C_forb)
    (hcard : V_forb.card * V * n ^ (V - 2) * t +
      C_forb.card * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 <
      (RainCompletions c F u₀ w₀ W_set a).card) :
    ∃ (H : Fin V ↪ Fin n),
      (H : Fin V → Fin n) ∈ RainCompletions c F u₀ w₀ W_set a ∧
      Disjoint (Finset.univ.image H) V_forb ∧
      Disjoint (edgeColorSet c F H) C_forb := by
  let RC := RainCompletions c F u₀ w₀ W_set a
  let badV := V_forb.biUnion fun z => RC.filter (fun f => ∃ x : Fin V, f x = z)
  let badC := C_forb.biUnion fun col =>
    RC.filter (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col)
  have hbV : badV.card ≤ V_forb.card * V * n ^ (V - 2) * t :=
    calc badV.card ≤ ∑ z ∈ V_forb, (RC.filter (fun f => ∃ x : Fin V, f x = z)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ V_forb, V * n ^ (V - 2) * t :=
            Finset.sum_le_sum fun z _ => card_rainCompletions_hit_vertex_le c F huw W_set a z
      _ = V_forb.card * V * n ^ (V - 2) * t := by simp; ring
  have hbC : badC.card ≤ C_forb.card * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 :=
    calc badC.card ≤ ∑ col ∈ C_forb, (RC.filter
            (fun f => ∃ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y ∧ c.color (f x) (f y) = col)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _col ∈ C_forb, (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 :=
            Finset.sum_le_sum fun col _ => card_rainCompletions_hit_color_le c F huw W_set a col
      _ = C_forb.card * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 := by simp; ring
  have hne : (RC \ (badV ∪ badC)).Nonempty :=
    Finset.card_pos.mp (by
      have h1 := Finset.card_sdiff_add_card_inter RC (badV ∪ badC)
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := RC) (s₂ := badV ∪ badC))
      have h3 := Finset.card_union_le badV badC
      have hlt : badV.card + badC.card < RC.card := (Nat.add_le_add hbV hbC).trans_lt hcard
      omega)
  rcases hne with ⟨f, hf⟩
  rcases Finset.mem_sdiff.mp hf with ⟨hf_rc, hf_nb⟩
  rcases (Finset.mem_filter.mp hf_rc).2 with ⟨hinj, ha_col, _, _⟩
  refine ⟨⟨f, hinj⟩, hf_rc, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro z hzV hzF
    rcases Finset.mem_image.mp hzV with ⟨x, _, rfl⟩
    apply hf_nb; apply Finset.mem_union_left
    exact Finset.mem_biUnion.mpr ⟨f x, hzF, Finset.mem_filter.mpr ⟨hf_rc, x, rfl⟩⟩
  · rw [Finset.disjoint_left]; intro col hcol1 hcol2
    rcases (mem_edgeColorSet_iff c F ⟨f, hinj⟩ col).mp hcol1 with ⟨x, y, hxy, hcy⟩
    by_cases he : s(x, y) = s(u₀, w₀)
    · have : col = a := by
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcy.symm.trans ha_col
        · exact hcy.symm.trans ((c.symm _ _).trans ha_col)
      exact ha_not (this ▸ hcol2)
    · apply hf_nb; apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨col, hcol2, Finset.mem_filter.mpr ⟨hf_rc, x, y, ⟨hxy, he⟩, hcy⟩⟩

/-! #### Inductive Augmenting Hierarchy & Depth-`L` Unwinding Lemma -/

private noncomputable def augStep {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ : Fin V)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh : ℕ) :
    ℕ → (Finset (Fin s) × (Fin s → Fin m) × Finset (Fin m))
  | 0 => (∅, fun _ => ⟨0, hm⟩, unusedColors c F P)
  | d + 1 =>
    let st := augStep c hm F u₀ w₀ P H_thresh d
    let A := st.1; let hub := st.2.1; let W := st.2.2
    let newBlk := Finset.univ.filter fun j : Fin s =>
      j ∉ A ∧ ∃ a ∈ edgeColorSet c F (P j), H_thresh < (RainCompletions c F u₀ w₀ W a).card
    let A' := A ∪ newBlk
    let hub' : Fin s → Fin m := fun j =>
      if h : j ∈ newBlk then ((Finset.mem_filter.mp h).2.2).choose else hub j
    let W' := unusedColors c F P ∪ A'.biUnion (fun j => (edgeColorSet c F (P j)).erase (hub' j))
    (A', hub', W')

private lemma augStep_invariants {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ : Fin V)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh : ℕ) (hP : IsValidPacking c F P) :
    ∀ d : ℕ,
      let st := augStep c hm F u₀ w₀ P H_thresh d
      let st' := augStep c hm F u₀ w₀ P H_thresh (d + 1)
      (st.1 ⊆ st'.1) ∧
      (st.2.2 ⊆ st'.2.2) ∧
      (∀ j ∈ st.1, st'.2.1 j = st.2.1 j) ∧
      (∀ j ∈ st.1, st.2.1 j ∈ edgeColorSet c F (P j)) ∧
      (st.2.2 = unusedColors c F P ∪
        st.1.biUnion (fun j => (edgeColorSet c F (P j)).erase (st.2.1 j))) ∧
      (∀ j : Fin s, j ∉ st.1 → Disjoint (edgeColorSet c F (P j)) st.2.2) ∧
      (∀ j ∈ st'.1 \ st.1,
        st'.2.1 j ∈ edgeColorSet c F (P j) ∧
        H_thresh < (RainCompletions c F u₀ w₀ st.2.2 (st'.2.1 j)).card) := by
  have haux : ∀ d : ℕ,
      (∀ j ∈ (augStep c hm F u₀ w₀ P H_thresh d).1,
        (augStep c hm F u₀ w₀ P H_thresh d).2.1 j ∈ edgeColorSet c F (P j)) ∧
      ((augStep c hm F u₀ w₀ P H_thresh d).2.2 = unusedColors c F P ∪
        (augStep c hm F u₀ w₀ P H_thresh d).1.biUnion
          (fun j => (edgeColorSet c F (P j)).erase ((augStep c hm F u₀ w₀ P H_thresh d).2.1 j))) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun _ h => absurd h (Finset.notMem_empty _), ?_⟩
      change unusedColors c F P = unusedColors c F P ∪ (∅ : Finset (Fin s)).biUnion _
      simp
    | succ d ih =>
      set st := augStep c hm F u₀ w₀ P H_thresh d
      set newBlk := Finset.univ.filter fun j : Fin s =>
        j ∉ st.1 ∧ ∃ a ∈ edgeColorSet c F (P j), H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a).card
      constructor
      · intro j hj
        change (if h : j ∈ newBlk then _ else st.2.1 j) ∈ edgeColorSet c F (P j)
        by_cases hnew : j ∈ newBlk
        · rw [dif_pos hnew]; exact ((Finset.mem_filter.mp hnew).2.2).choose_spec.1
        · rw [dif_neg hnew]
          exact ih.1 j ((Finset.mem_union.mp hj).resolve_right hnew)
      · rfl
  intro d
  set st := augStep c hm F u₀ w₀ P H_thresh d
  set st' := augStep c hm F u₀ w₀ P H_thresh (d + 1)
  set newBlk := Finset.univ.filter fun j : Fin s =>
    j ∉ st.1 ∧ ∃ a ∈ edgeColorSet c F (P j), H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a).card
  have hsubA : st.1 ⊆ st'.1 := Finset.subset_union_left
  have hhub_eq : ∀ j ∈ st.1, st'.2.1 j = st.2.1 j := fun j hj => by
    have hnn : j ∉ newBlk := fun h => (Finset.mem_filter.mp h).2.1 hj
    change (if h : j ∈ newBlk then _ else st.2.1 j) = st.2.1 j
    exact dif_neg hnn
  have hsubW : st.2.2 ⊆ st'.2.2 := by
    rw [(haux d).2, (haux (d + 1)).2]
    intro x hx
    rcases Finset.mem_union.mp hx with h0 | hbi
    · exact Finset.mem_union_left _ h0
    · rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hxj⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hsubA hj, by rwa [hhub_eq j hj]⟩)
  have hdisj : ∀ j : Fin s, j ∉ st.1 → Disjoint (edgeColorSet c F (P j)) st.2.2 := by
    intro j hj
    rw [(haux d).2, Finset.disjoint_left]
    intro x hxj hxw
    rcases Finset.mem_union.mp hxw with h0 | hbi
    · exact (Finset.mem_sdiff.mp h0).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hxj⟩)
    · rcases Finset.mem_biUnion.mp hbi with ⟨i, hi, hxi⟩
      have hne : i ≠ j := fun heq => hj (heq ▸ hi)
      exact Finset.disjoint_left.mp (hP.2.2 i j hne) (Finset.mem_of_mem_erase hxi) hxj
  have hnew : ∀ j ∈ st'.1 \ st.1,
      st'.2.1 j ∈ edgeColorSet c F (P j) ∧
      H_thresh < (RainCompletions c F u₀ w₀ st.2.2 (st'.2.1 j)).card := by
    intro j hj
    rcases Finset.mem_sdiff.mp hj with ⟨h1, h2⟩
    have hnb : j ∈ newBlk := (Finset.mem_union.mp h1).resolve_left h2
    have hsp := ((Finset.mem_filter.mp hnb).2.2).choose_spec
    have heq_hub : st'.2.1 j = ((Finset.mem_filter.mp hnb).2.2).choose := dif_pos hnb
    rw [heq_hub]
    exact hsp
  exact ⟨hsubA, hsubW, hhub_eq, (haux d).1, (haux d).2, hdisj, hnew⟩

private lemma card_augStep_W_eq {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ : Fin V)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh : ℕ) (hP : IsValidPacking c F P) (d : ℕ) :
    (augStep c hm F u₀ w₀ P H_thresh d).2.2.card =
      (unusedColors c F P).card + (F.edgeFinset.card - 1) * (augStep c hm F u₀ w₀ P H_thresh d).1.card := by
  have hinv := augStep_invariants c hm F u₀ w₀ P H_thresh hP d
  set st := augStep c hm F u₀ w₀ P H_thresh d
  rw [hinv.2.2.2.2.1]
  have hdisj0 : Disjoint (unusedColors c F P)
      (st.1.biUnion fun j => (edgeColorSet c F (P j)).erase (st.2.1 j)) := by
    rw [Finset.disjoint_left]; intro x hx0 hbi
    rcases Finset.mem_biUnion.mp hbi with ⟨j, _, hxj⟩
    exact (Finset.mem_sdiff.mp hx0).2
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_of_mem_erase hxj⟩)
  have hpw : (st.1 : Set (Fin s)).PairwiseDisjoint
      (fun j => (edgeColorSet c F (P j)).erase (st.2.1 j)) :=
    fun i _ j _ hne => (hP.2.2 i j hne).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  rw [Finset.card_union_of_disjoint hdisj0, Finset.card_biUnion hpw]
  have h1 : ∀ j ∈ st.1, ((edgeColorSet c F (P j)).erase (st.2.1 j)).card = F.edgeFinset.card - 1 :=
    fun j hj => by
      rw [Finset.card_erase_of_mem (hinv.2.2.2.1 j hj), card_edgeColorSet_eq c F (P j) (hP.1 j)]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma augStep_W0_subset {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (u₀ w₀ : Fin V)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh : ℕ) (hP : IsValidPacking c F P) (d : ℕ) :
    unusedColors c F P ⊆ (augStep c hm F u₀ w₀ P H_thresh d).2.2 := by
  rw [(augStep_invariants c hm F u₀ w₀ P H_thresh hP d).2.2.2.2.1]
  exact Finset.subset_union_left

private lemma pick_disjoint_completions {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (hub : Fin s → Fin m) (H_thresh : ℕ)
    (J : Finset (Fin s)) (V_init : Finset (Fin n)) (C_init : Finset (Fin m))
    (hhub_notW : ∀ j ∈ J, hub j ∉ W_set)
    (hhub_notC : ∀ j ∈ J, hub j ∉ C_init)
    (hhub_inj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → hub j₁ ≠ hub j₂)
    (hheavy : ∀ j ∈ J, H_thresh < (RainCompletions c F u₀ w₀ W_set (hub j)).card)
    (hTh : (V_init.card + J.card * V) * V * n ^ (V - 2) * t +
      (C_init.card + J.card * (F.edgeFinset.card - 1)) *
        (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh) :
    ∃ H' : ∀ j : Fin s, j ∈ J → (Fin V ↪ Fin n),
      (∀ j (hj : j ∈ J), (H' j hj : Fin V → Fin n) ∈ RainCompletions c F u₀ w₀ W_set (hub j)) ∧
      (∀ j (hj : j ∈ J), Disjoint (Finset.univ.image (H' j hj)) V_init) ∧
      (∀ j (hj : j ∈ J), Disjoint (edgeColorSet c F (H' j hj)) C_init) ∧
      (∀ j₁ (h1 : j₁ ∈ J) j₂ (h2 : j₂ ∈ J), j₁ ≠ j₂ →
        Disjoint (Finset.univ.image (H' j₁ h1)) (Finset.univ.image (H' j₂ h2))) ∧
      (∀ j₁ (h1 : j₁ ∈ J) j₂ (h2 : j₂ ∈ J), j₁ ≠ j₂ →
        Disjoint (edgeColorSet c F (H' j₁ h1)) (edgeColorSet c F (H' j₂ h2))) := by
  induction J using Finset.induction_on generalizing V_init C_init with
  | empty =>
    exact ⟨fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _),
      fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert j₀ J' hj₀ ih =>
    have hc_ins : (insert j₀ J').card = J'.card + 1 := Finset.card_insert_of_notMem hj₀
    have hlt0 : V_init.card * V * n ^ (V - 2) * t +
        C_init.card * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 <
        (RainCompletions c F u₀ w₀ W_set (hub j₀)).card := by
      have hv1 : V_init.card ≤ V_init.card + (insert j₀ J').card * V := Nat.le_add_right _ _
      have hc1 : C_init.card ≤ C_init.card + (insert j₀ J').card * (F.edgeFinset.card - 1) :=
        Nat.le_add_right _ _
      have hb1 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right V hv1))
      have hb2 := Nat.mul_le_mul_right (t ^ 2)
        (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right (F.edgeFinset.card - 1) hc1))
      have hh0 := hheavy j₀ (Finset.mem_insert_self j₀ J')
      omega
    rcases exists_rainCompletion_avoiding c F huw W_set (hub j₀) V_init C_init
        (hhub_notC j₀ (Finset.mem_insert_self j₀ J')) hlt0 with
      ⟨H₀, hH₀_rc, hH₀_V, hH₀_C⟩
    have hH₀_props := edgeColorSet_completion_props c F huw hH₀_rc
    have hH₀_cardV : (Finset.univ.image H₀).card = V := by
      rw [Finset.card_image_of_injective _ H₀.injective, Finset.card_univ, Fintype.card_fin]
    have hH₀_cardC : ((edgeColorSet c F H₀).erase (hub j₀)).card = F.edgeFinset.card - 1 := by
      rw [Finset.card_erase_of_mem hH₀_props.1,
          card_edgeColorSet_eq c F H₀ (Finset.mem_filter.mp hH₀_rc).2.2.2.2]
    let V_next := V_init ∪ Finset.univ.image H₀
    let C_next := C_init ∪ (edgeColorSet c F H₀).erase (hub j₀)
    have hV_next : V_next.card ≤ V_init.card + V :=
      (Finset.card_union_le _ _).trans (by rw [hH₀_cardV])
    have hC_next : C_next.card ≤ C_init.card + (F.edgeFinset.card - 1) :=
      (Finset.card_union_le _ _).trans (by rw [hH₀_cardC])
    have hTh_next : (V_next.card + J'.card * V) * V * n ^ (V - 2) * t +
        (C_next.card + J'.card * (F.edgeFinset.card - 1)) *
          (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh := by
      have hv1 : V_next.card + J'.card * V ≤ V_init.card + (insert j₀ J').card * V := by
        rw [hc_ins]; linarith
      have hc1 : C_next.card + J'.card * (F.edgeFinset.card - 1) ≤
          C_init.card + (insert j₀ J').card * (F.edgeFinset.card - 1) := by
        rw [hc_ins]; linarith
      have hb1 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right V hv1))
      have hb2 := Nat.mul_le_mul_right (t ^ 2)
        (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right (F.edgeFinset.card - 1) hc1))
      omega
    rcases ih V_next C_next
        (fun j hj => hhub_notW j (Finset.mem_insert_of_mem hj))
        (fun j hj hmem => by
          rcases Finset.mem_union.mp hmem with h1 | h2
          · exact hhub_notC j (Finset.mem_insert_of_mem hj) h1
          · exact hhub_notW j (Finset.mem_insert_of_mem hj) (hH₀_props.2 h2))
        (fun j₁ h1 j₂ h2 hne =>
          hhub_inj j₁ (Finset.mem_insert_of_mem h1) j₂ (Finset.mem_insert_of_mem h2) hne)
        (fun j hj => hheavy j (Finset.mem_insert_of_mem hj))
        hTh_next with ⟨Hr, hHr_rc, hHr_V, hHr_C, hHr_dV, hHr_dC⟩
    let H' : ∀ j : Fin s, j ∈ insert j₀ J' → (Fin V ↪ Fin n) := fun j hj =>
      if h : j = j₀ then H₀ else Hr j ((Finset.mem_insert.mp hj).resolve_left h)
    have hdisj_0_r : ∀ j (hj : j ∈ J'), Disjoint (edgeColorSet c F H₀) (edgeColorSet c F (Hr j hj)) := by
      intro j hj
      rw [Finset.disjoint_left]; intro col hc0 hcj
      by_cases he : col = hub j₀
      · subst he
        by_cases he2 : hub j₀ = hub j
        · exact hhub_inj j₀ (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
            (fun h => hj₀ (h ▸ hj)) he2
        · have hsub := (edgeColorSet_completion_props c F huw (hHr_rc j hj)).2
          exact hhub_notW j₀ (Finset.mem_insert_self _ _) (hsub (Finset.mem_erase.mpr ⟨he2, hcj⟩))
      · exact Finset.disjoint_left.mp (hHr_C j hj) hcj
          (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he, hc0⟩))
    refine ⟨H', ?_, ?_, ?_, ?_, ?_⟩
    · intro j hj; dsimp only [H']
      by_cases h : j = j₀
      · subst h; simp [hH₀_rc]
      · simp only [dif_neg h]; exact hHr_rc j _
    · intro j hj; dsimp only [H']
      by_cases h : j = j₀
      · simp [h, hH₀_V]
      · simp only [dif_neg h]; exact (hHr_V j _).mono_right Finset.subset_union_left
    · intro j hj; dsimp only [H']
      by_cases h : j = j₀
      · simp [h, hH₀_C]
      · simp only [dif_neg h]; exact (hHr_C j _).mono_right Finset.subset_union_left
    · intro j₁ h1 j₂ h2 hne; dsimp only [H']
      by_cases e1 : j₁ = j₀ <;> by_cases e2 : j₂ = j₀
      · exact (hne (e1.trans e2.symm)).elim
      · simp only [dif_pos e1, dif_neg e2]
        exact ((hHr_V j₂ _).mono_right Finset.subset_union_right).symm
      · simp only [dif_neg e1, dif_pos e2]
        exact (hHr_V j₁ _).mono_right Finset.subset_union_right
      · simp only [dif_neg e1, dif_neg e2]
        exact hHr_dV j₁ _ j₂ _ hne
    · intro j₁ h1 j₂ h2 hne; dsimp only [H']
      by_cases e1 : j₁ = j₀ <;> by_cases e2 : j₂ = j₀
      · exact (hne (e1.trans e2.symm)).elim
      · simp only [dif_pos e1, dif_neg e2]; exact hdisj_0_r j₂ _
      · simp only [dif_neg e1, dif_pos e2]; exact (hdisj_0_r j₁ _).symm
      · simp only [dif_neg e1, dif_neg e2]; exact hHr_dC j₁ _ j₂ _ hne

/-- **Depth-`L` Unwinding Lemma:** Any forbidden vertex set `V_forb` of size
`≤ 2 * V * e^(L - d + 1)` and color set `T ⊆ W_at d` of size `≤ 2 * e^(L - d + 1)`
can be simultaneously evacuated by unwinding the augmenting hierarchy back to `d = 0`. -/
private lemma unwinding_lemma {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh L : ℕ) (hP : IsValidPacking c F P)
    (he2 : 2 ≤ F.edgeFinset.card)
    (hTh : (s * V + 2 * F.edgeFinset.card ^ (L + 1) * V) * V * n ^ (V - 2) * t +
      (2 * F.edgeFinset.card ^ (L + 1)) * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh) :
    ∀ d : ℕ, d ≤ L →
      ∀ (V_forb : Finset (Fin n)) (T : Finset (Fin m)),
        V_forb.card ≤ 2 * V * F.edgeFinset.card ^ (L - d + 1) →
        T ⊆ (augStep c hm F u₀ w₀ P H_thresh d).2.2 →
        T.card ≤ 2 * F.edgeFinset.card ^ (L - d + 1) →
        ∃ P' : Fin s → (Fin V ↪ Fin n),
          IsValidPacking c F P' ∧
          (∀ i : Fin s, i ∉ (augStep c hm F u₀ w₀ P H_thresh d).1 → P' i = P i) ∧
          (∀ i : Fin s, P' i = P i ∨ Disjoint (Finset.univ.image (P' i)) V_forb) ∧
          T ⊆ unusedColors c F P' := by
  set e := F.edgeFinset.card
  intro d
  induction d with
  | zero =>
    intro _ V_forb T _ hT_sub _
    exact ⟨P, hP, fun _ _ => rfl, fun _ => Or.inl rfl, hT_sub⟩
  | succ d ih =>
    intro hdL V_forb T hVc hT_sub hTc
    have hinv := augStep_invariants c hm F u₀ w₀ P H_thresh hP d
    set st := augStep c hm F u₀ w₀ P H_thresh d
    set st' := augStep c hm F u₀ w₀ P H_thresh (d + 1)
    let T_old := T ∩ st.2.2
    let T_new := T \ st.2.2
    have hT_new_loc : ∀ x ∈ T_new, ∃ j ∈ st'.1 \ st.1,
        x ∈ (edgeColorSet c F (P j)).erase (st'.2.1 j) := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxnW⟩
      have hxW' : x ∈ st'.2.2 := hT_sub hxT
      have hinv' := augStep_invariants c hm F u₀ w₀ P H_thresh hP (d + 1)
      rw [hinv'.2.2.2.2.1] at hxW'
      rcases Finset.mem_union.mp hxW' with hx0 | hbi
      · exact (hxnW (augStep_W0_subset c hm F u₀ w₀ P H_thresh hP d hx0)).elim
      · rcases Finset.mem_biUnion.mp hbi with ⟨j, hj, hxj⟩
        have hjnA : j ∉ st.1 := by
          intro hjA; apply hxnW
          rw [hinv.2.2.2.2.1]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
            ⟨j, hjA, by rwa [hinv.2.2.1 j hjA] at hxj⟩)
        exact ⟨j, Finset.mem_sdiff.mpr ⟨hj, hjnA⟩, hxj⟩
    let J : Finset (Fin s) := (st'.1 \ st.1).filter fun j =>
      ∃ x ∈ T_new, x ∈ (edgeColorSet c F (P j)).erase (st'.2.1 j)
    have hJ_le_Tnew : J.card ≤ T_new.card := by
      have hmap : ∀ j ∈ J, ∃ x ∈ T_new, x ∈ (edgeColorSet c F (P j)).erase (st'.2.1 j) :=
        fun j hj => (Finset.mem_filter.mp hj).2
      choose f_x hf_x_T hf_x_C using hmap
      refine Finset.card_le_card_of_injOn (fun j => if h : j ∈ J then f_x j h else ⟨0, hm⟩)
        (fun j hj => by
          have hj' : j ∈ J := hj
          change (if h : j ∈ J then f_x j h else ⟨0, hm⟩) ∈ T_new
          rw [dif_pos hj']; exact hf_x_T j hj')
        (fun j₁ h1 j₂ h2 heq => by
          have h1' : j₁ ∈ J := h1; have h2' : j₂ ∈ J := h2
          dsimp only at heq
          rw [dif_pos h1', dif_pos h2'] at heq
          by_contra hne
          exact Finset.disjoint_left.mp (hP.2.2 j₁ j₂ hne)
            (Finset.mem_of_mem_erase (hf_x_C j₁ h1'))
            (heq ▸ Finset.mem_of_mem_erase (hf_x_C j₂ h2')))
    have hJ_le_T : J.card ≤ T.card := hJ_le_Tnew.trans (Finset.card_le_card Finset.sdiff_subset)
    have hpow_step : e ^ (L - (d + 1) + 1) * e = e ^ (L - d + 1) := by
      rw [← pow_succ]; congr 1; omega
    have hpow_le_Q : e ^ (L - d + 1) ≤ e ^ (L + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    let V_init := packVerts P ∪ V_forb
    have hV_init_le : V_init.card + J.card * V ≤ s * V + 2 * e ^ (L + 1) * V := by
      have h1 : V_init.card ≤ s * V + V_forb.card :=
        (Finset.card_union_le _ _).trans (by rw [card_packVerts_eq P hP.2.1])
      have h2 : V_forb.card + J.card * V ≤ 2 * V * e ^ (L - d + 1) := by
        have h2a : J.card * V ≤ 2 * V * e ^ (L - (d + 1) + 1) := by
          calc J.card * V ≤ (2 * e ^ (L - (d + 1) + 1)) * V := Nat.mul_le_mul_right V (hJ_le_T.trans hTc)
            _ = 2 * V * e ^ (L - (d + 1) + 1) := by ring
        calc V_forb.card + J.card * V
            ≤ 2 * V * e ^ (L - (d + 1) + 1) + 2 * V * e ^ (L - (d + 1) + 1) := Nat.add_le_add hVc h2a
          _ = 2 * V * (e ^ (L - (d + 1) + 1) * 2) := by ring
          _ ≤ 2 * V * (e ^ (L - (d + 1) + 1) * e) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he2)
          _ = 2 * V * e ^ (L - d + 1) := by rw [hpow_step]
      have h3 : 2 * V * e ^ (L - d + 1) ≤ 2 * e ^ (L + 1) * V := by
        calc 2 * V * e ^ (L - d + 1) = 2 * e ^ (L - d + 1) * V := by ring
          _ ≤ 2 * e ^ (L + 1) * V := Nat.mul_le_mul_right V (Nat.mul_le_mul_left 2 hpow_le_Q)
      omega
    have hC_init_le : T_old.card + J.card * (e - 1) ≤ 2 * e ^ (L - d + 1) := by
      have hsumT : T_old.card + T_new.card = T.card := Finset.card_inter_add_card_sdiff T st.2.2
      calc T_old.card + J.card * (e - 1)
          ≤ T_old.card + T_new.card * (e - 1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hJ_le_Tnew) _
        _ ≤ (T_old.card + T_new.card) * e := by
            have h1 : T_old.card ≤ T_old.card * e := Nat.le_mul_of_pos_right _ (by omega)
            have h2 : T_new.card * (e - 1) ≤ T_new.card * e := Nat.mul_le_mul_left _ (Nat.sub_le e 1)
            rw [add_mul]; omega
        _ = T.card * e := by rw [hsumT]
        _ ≤ (2 * e ^ (L - (d + 1) + 1)) * e := Nat.mul_le_mul_right e hTc
        _ = 2 * e ^ (L - d + 1) := by rw [mul_assoc, hpow_step]
    have hTh_call : (V_init.card + J.card * V) * V * n ^ (V - 2) * t +
        (T_old.card + J.card * (e - 1)) * (e - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh := by
      have hcQ : T_old.card + J.card * (e - 1) ≤ 2 * e ^ (L + 1) :=
        hC_init_le.trans (Nat.mul_le_mul_left 2 hpow_le_Q)
      have hb1 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right V hV_init_le))
      have hb2 := Nat.mul_le_mul_right (t ^ 2)
        (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right (e - 1) hcQ))
      omega
    rcases pick_disjoint_completions c F huw st.2.2 st'.2.1 H_thresh J V_init T_old
        (fun j hj => by
          have hj_s := (Finset.mem_filter.mp hj).1
          exact Finset.disjoint_left.mp
            (hinv.2.2.2.2.2.1 j (Finset.mem_sdiff.mp hj_s).2)
            (hinv.2.2.2.2.2.2 j hj_s).1)
        (fun j hj hmem => by
          have hj_s := (Finset.mem_filter.mp hj).1
          exact Finset.disjoint_left.mp
            (hinv.2.2.2.2.2.1 j (Finset.mem_sdiff.mp hj_s).2)
            (hinv.2.2.2.2.2.2 j hj_s).1 (Finset.mem_inter.mp hmem).2)
        (fun j₁ h1 j₂ h2 hne heq => by
          have m1 := (hinv.2.2.2.2.2.2 j₁ (Finset.mem_filter.mp h1).1).1
          have m2 := (hinv.2.2.2.2.2.2 j₂ (Finset.mem_filter.mp h2).1).1
          exact Finset.disjoint_left.mp (hP.2.2 j₁ j₂ hne) m1 (heq ▸ m2))
        (fun j hj => (hinv.2.2.2.2.2.2 j (Finset.mem_filter.mp hj).1).2)
        hTh_call with ⟨H', hH'_rc, hH'_V, hH'_C, hH'_dV, hH'_dC⟩
    let V_forb' := V_forb ∪ J.attach.biUnion (fun j => Finset.univ.image (H' j.1 j.2))
    let T' := T_old ∪ J.attach.biUnion (fun j => (edgeColorSet c F (H' j.1 j.2)).erase (st'.2.1 j.1))
    have hV'_card : V_forb'.card ≤ 2 * V * e ^ (L - d + 1) := by
      have hb : (J.attach.biUnion (fun j => Finset.univ.image (H' j.1 j.2))).card ≤ J.card * V := by
        calc _ ≤ ∑ j ∈ J.attach, (Finset.univ.image (H' j.1 j.2)).card := Finset.card_biUnion_le
          _ = ∑ _j ∈ J.attach, V := Finset.sum_congr rfl fun j _ => by
                rw [Finset.card_image_of_injective _ (H' j.1 j.2).injective, Finset.card_univ, Fintype.card_fin]
          _ = J.card * V := by simp [Finset.card_attach]
      have h2a : J.card * V ≤ 2 * V * e ^ (L - (d + 1) + 1) := by
        calc J.card * V ≤ (2 * e ^ (L - (d + 1) + 1)) * V := Nat.mul_le_mul_right V (hJ_le_T.trans hTc)
          _ = 2 * V * e ^ (L - (d + 1) + 1) := by ring
      calc V_forb'.card ≤ V_forb.card + J.card * V := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hb _)
        _ ≤ 2 * V * e ^ (L - (d + 1) + 1) + 2 * V * e ^ (L - (d + 1) + 1) := Nat.add_le_add hVc h2a
        _ = 2 * V * (e ^ (L - (d + 1) + 1) * 2) := by ring
        _ ≤ 2 * V * (e ^ (L - (d + 1) + 1) * e) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he2)
        _ = 2 * V * e ^ (L - d + 1) := by rw [hpow_step]
    have hT'_sub : T' ⊆ st.2.2 := by
      intro x hx
      rcases Finset.mem_union.mp hx with h1 | h2
      · exact (Finset.mem_inter.mp h1).2
      · rcases Finset.mem_biUnion.mp h2 with ⟨j, _, hxj⟩
        exact (edgeColorSet_completion_props c F huw (hH'_rc j.1 j.2)).2 hxj
    have hT'_card : T'.card ≤ 2 * e ^ (L - d + 1) := by
      have hb : (J.attach.biUnion (fun j => (edgeColorSet c F (H' j.1 j.2)).erase (st'.2.1 j.1))).card ≤
          J.card * (e - 1) := by
        calc _ ≤ ∑ j ∈ J.attach, ((edgeColorSet c F (H' j.1 j.2)).erase (st'.2.1 j.1)).card :=
                Finset.card_biUnion_le
          _ = ∑ _j ∈ J.attach, (e - 1) := Finset.sum_congr rfl fun j _ => by
                have hp := edgeColorSet_completion_props c F huw (hH'_rc j.1 j.2)
                rw [Finset.card_erase_of_mem hp.1,
                    card_edgeColorSet_eq c F (H' j.1 j.2) (Finset.mem_filter.mp (hH'_rc j.1 j.2)).2.2.2.2]
          _ = J.card * (e - 1) := by simp [Finset.card_attach]
      exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left hb _).trans hC_init_le)
    rcases ih (by omega) V_forb' T' hV'_card hT'_sub hT'_card with
      ⟨P'', hP''_val, hP''_fix, hP''_V, hP''_T⟩
    let P' : Fin s → (Fin V ↪ Fin n) := fun i =>
      if h : i ∈ J then H' i h else P'' i
    have hdisjV_cross : ∀ i (hi : i ∉ J) j (hj : j ∈ J),
        Disjoint (Finset.univ.image (P'' i)) (Finset.univ.image (H' j hj)) := by
      intro i _ j hj
      rcases hP''_V i with hEq | hDisj
      · rw [hEq]
        exact ((hH'_V j hj).mono_right (Finset.subset_union_left.trans'
          (Finset.subset_biUnion_of_mem (fun k : Fin s => Finset.univ.image (P k))
            (Finset.mem_univ i)))).symm
      · exact hDisj.mono_right (Finset.subset_union_right.trans'
          (Finset.subset_biUnion_of_mem (fun k : {x // x ∈ J} => Finset.univ.image (H' k.1 k.2))
            (Finset.mem_attach J ⟨j, hj⟩)))
    have hdisjC_cross : ∀ i (hi : i ∉ J) j (hj : j ∈ J),
        Disjoint (edgeColorSet c F (P'' i)) (edgeColorSet c F (H' j hj)) := by
      intro i hi j hj
      rw [Finset.disjoint_left]; intro col hci hcj
      by_cases he : col = st'.2.1 j
      · subst he
        have hj_nA : j ∉ st.1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2
        have hhub_in : st'.2.1 j ∈ edgeColorSet c F (P'' j) := by
          rw [hP''_fix j hj_nA]; exact (hinv.2.2.2.2.2.2 j (Finset.mem_filter.mp hj).1).1
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        exact Finset.disjoint_left.mp (hP''_val.2.2 i j hne) hci hhub_in
      · have hmemT' : col ∈ T' := Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, Finset.mem_erase.mpr ⟨he, hcj⟩⟩)
        have hnu := hP''_T hmemT'
        exact (Finset.mem_sdiff.mp hnu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hci⟩)
    refine ⟨P', ?_, ?_, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · intro i; dsimp only [P']
        by_cases h : i ∈ J
        · simp only [dif_pos h]; exact (Finset.mem_filter.mp (hH'_rc i h)).2.2.2.2
        · simp only [dif_neg h]; exact hP''_val.1 i
      · intro i j hne; dsimp only [P']
        by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
        · simp only [dif_pos hi, dif_pos hj]; exact hH'_dV i hi j hj hne
        · simp only [dif_pos hi, dif_neg hj]; exact (hdisjV_cross j hj i hi).symm
        · simp only [dif_neg hi, dif_pos hj]; exact hdisjV_cross i hi j hj
        · simp only [dif_neg hi, dif_neg hj]; exact hP''_val.2.1 i j hne
      · intro i j hne; dsimp only [P']
        by_cases hi : i ∈ J <;> by_cases hj : j ∈ J
        · simp only [dif_pos hi, dif_pos hj]; exact hH'_dC i hi j hj hne
        · simp only [dif_pos hi, dif_neg hj]; exact (hdisjC_cross j hj i hi).symm
        · simp only [dif_neg hi, dif_pos hj]; exact hdisjC_cross i hi j hj
        · simp only [dif_neg hi, dif_neg hj]; exact hP''_val.2.2 i j hne
    · intro i hi
      have hinJ : i ∉ J := fun h => hi (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
      have hinA : i ∉ st.1 := fun h => hi (hinv.1 h)
      dsimp only [P']; simp only [dif_neg hinJ]; exact hP''_fix i hinA
    · intro i; dsimp only [P']
      by_cases hJ : i ∈ J
      · simp only [dif_pos hJ]; exact Or.inr ((hH'_V i hJ).mono_right Finset.subset_union_right)
      · simp only [dif_neg hJ]
        exact (hP''_V i).imp id (fun hd => hd.mono_right Finset.subset_union_left)
    · intro x hxT
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hused
      rcases Finset.mem_biUnion.mp hused with ⟨i, _, hxi⟩
      dsimp only [P'] at hxi
      by_cases hxW : x ∈ st.2.2
      · have hx_old : x ∈ T_old := Finset.mem_inter.mpr ⟨hxT, hxW⟩
        by_cases hiJ : i ∈ J
        · simp only [dif_pos hiJ] at hxi
          exact Finset.disjoint_left.mp (hH'_C i hiJ) hxi hx_old
        · simp only [dif_neg hiJ] at hxi
          have hnu := hP''_T (Finset.mem_union_left _ hx_old)
          exact (Finset.mem_sdiff.mp hnu).2 (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hxi⟩)
      · have hx_new : x ∈ T_new := Finset.mem_sdiff.mpr ⟨hxT, hxW⟩
        rcases hT_new_loc x hx_new with ⟨j, hj_s, hxj⟩
        have hjJ : j ∈ J := Finset.mem_filter.mpr ⟨hj_s, x, hx_new, hxj⟩
        by_cases hiJ : i ∈ J
        · simp only [dif_pos hiJ] at hxi
          by_cases hij : i = j
          · subst hij
            exact hxW ((edgeColorSet_completion_props c F huw (hH'_rc i hiJ)).2
              (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxj).1, hxi⟩))
          · have hne : x ≠ st'.2.1 i := fun heq =>
              Finset.disjoint_left.mp (hP.2.2 j i (Ne.symm hij))
                (Finset.mem_of_mem_erase hxj)
                (heq ▸ (hinv.2.2.2.2.2.2 i (Finset.mem_filter.mp hiJ).1).1)
            exact hxW ((edgeColorSet_completion_props c F huw (hH'_rc i hiJ)).2
              (Finset.mem_erase.mpr ⟨hne, hxi⟩))
        · simp only [dif_neg hiJ] at hxi
          have hj_nA : j ∉ st.1 := (Finset.mem_sdiff.mp hj_s).2
          have hmem_j : x ∈ edgeColorSet c F (P'' j) := by
            rw [hP''_fix j hj_nA]; exact Finset.mem_of_mem_erase hxj
          have hij : i ≠ j := fun heq => hiJ (heq ▸ hjJ)
          exact Finset.disjoint_left.mp (hP''_val.2.2 i j hij) hxi hmem_j

/-- Append one extra disjoint rainbow copy `g` to a valid `s`-packing to get `s + 1`. -/
private lemma hasDisjoint_succ_of_append {n m t V s : ℕ} (c : BalancedColoring n m t)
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
    have hdisj_g : ∀ k : Fin s, Disjoint (edgeColorSet c F (P k)) (edgeColorSet c F g) :=
      fun k => Finset.disjoint_left.mpr fun col hk hg' =>
        (Finset.mem_sdiff.mp (hg_C hg')).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ _, hk⟩)
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [dif_pos hi, dif_pos hj]
      exact hP.2.2 _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [dif_pos hi, dif_neg hj]; exact hdisj_g _
    · simp only [dif_neg hi, dif_pos hj]; exact (hdisj_g _).symm
    · exact (hne (Fin.ext (by omega))).elim

/-- Replace one block `j₀` with `H₁` and append `H₂` to increase packing size `s → s + 1`. -/
private lemma hasDisjoint_succ_of_swap2 {n m t V s : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] (P : Fin s → (Fin V ↪ Fin n))
    (hP : IsValidPacking c F P) (j₀ : Fin s) (H₁ H₂ : Fin V ↪ Fin n)
    (h1_rain : ∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (H₁ x₁) (H₁ y₁) = c.color (H₁ x₂) (H₁ y₂) → s(x₁, y₁) = s(x₂, y₂))
    (h2_rain : ∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (H₂ x₁) (H₂ y₁) = c.color (H₂ x₂) (H₂ y₂) → s(x₁, y₁) = s(x₂, y₂))
    (hdV_12 : Disjoint (Finset.univ.image H₁) (Finset.univ.image H₂))
    (hdC_12 : Disjoint (edgeColorSet c F H₁) (edgeColorSet c F H₂))
    (hdV_1 : ∀ i : Fin s, Disjoint (Finset.univ.image (P i)) (Finset.univ.image H₁))
    (hdV_2 : ∀ i : Fin s, Disjoint (Finset.univ.image (P i)) (Finset.univ.image H₂))
    (hdC_1 : ∀ i : Fin s, i ≠ j₀ → Disjoint (edgeColorSet c F (P i)) (edgeColorSet c F H₁))
    (hdC_2 : ∀ i : Fin s, i ≠ j₀ → Disjoint (edgeColorSet c F (P i)) (edgeColorSet c F H₂)) :
    HasDisjointRainbowCopies c F (s + 1) := by
  let P' : Fin (s + 1) → (Fin V ↪ Fin n) := fun i =>
    if h : i.val < s then (if (⟨i.val, h⟩ : Fin s) = j₀ then H₁ else P ⟨i.val, h⟩) else H₂
  refine ⟨P', ?_, ?_, ?_⟩
  · intro i; dsimp only [P']
    split_ifs with h he
    · exact h1_rain
    · exact hP.1 ⟨i.val, h⟩
    · exact h2_rain
  · intro i j hne; dsimp only [P']
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [dif_pos hi, dif_pos hj]
      have hne' : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      split_ifs with ei ej
      · exact (hne' (ei.trans ej.symm)).elim
      · exact (hdV_1 _).symm
      · exact hdV_1 _
      · exact hP.2.1 _ _ hne'
    · simp only [dif_pos hi, dif_neg hj]; split_ifs
      · exact hdV_12
      · exact hdV_2 _
    · simp only [dif_neg hi, dif_pos hj]; split_ifs
      · exact hdV_12.symm
      · exact (hdV_2 _).symm
    · exact (hne (Fin.ext (by omega))).elim
  · intro i j hne; dsimp only [P']
    by_cases hi : i.val < s <;> by_cases hj : j.val < s
    · simp only [dif_pos hi, dif_pos hj]
      have hne' : (⟨i.val, hi⟩ : Fin s) ≠ ⟨j.val, hj⟩ := fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))
      split_ifs with ei ej
      · exact (hne' (ei.trans ej.symm)).elim
      · exact (hdC_1 _ ej).symm
      · exact hdC_1 _ ei
      · exact hP.2.2 _ _ hne'
    · simp only [dif_pos hi, dif_neg hj]; split_ifs with ei
      · exact hdC_12
      · exact hdC_2 _ ei
    · simp only [dif_neg hi, dif_pos hj]; split_ifs with ej
      · exact hdC_12.symm
      · exact (hdC_2 _ ej).symm
    · exact (hne (Fin.ext (by omega))).elim

/-- **Master One-Step Augmenting Counting Lemma:**
For any maximal `s`-packing `P` and any depth `d < L`, assuming per-color ceiling `M_cap`
on colors outside `W_at d`, the homomorphism count of `deleteEdge F u₀ w₀` inside `W_at d`
is bounded linearly in `(A_at (d + 1)).card` plus explicit error terms! -/
private lemma card_A_succ_mul_cap_ge {n m t V s : ℕ} (c : BalancedColoring n m t)
    (hm : 0 < m) (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {u₀ w₀ : Fin V} (huw : F.Adj u₀ w₀)
    (P : Fin s → (Fin V ↪ Fin n)) (H_thresh L : ℕ) (hP : IsValidPacking c F P)
    (hmax : ¬ HasDisjointRainbowCopies c F (s + 1))
    (he2 : 2 ≤ F.edgeFinset.card)
    (hTh : (s * V + 2 * F.edgeFinset.card ^ (L + 1) * V) * V * n ^ (V - 2) * t +
      (2 * F.edgeFinset.card ^ (L + 1)) * (F.edgeFinset.card - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh)
    {d : ℕ} (hdL : d ≤ L) (M_cap : ℕ)
    (hcap : ∀ a : Fin m, a ∉ (augStep c hm F u₀ w₀ P H_thresh d).2.2 →
      (RainCompletions c F u₀ w₀ (augStep c hm F u₀ w₀ P H_thresh d).2.2 a).card ≤ M_cap) :
    (graphHoms (deleteEdge F u₀ w₀)
      (colorSubgraph c (augStep c hm F u₀ w₀ P H_thresh d).2.2)).card ≤
      (augStep c hm F u₀ w₀ P H_thresh (d + 1)).1.card * M_cap +
      m * H_thresh +
      (V.choose 2 + s * V * V) * n ^ (V - 1) +
      F.edgeFinset.card.choose 2 * n ^ (V - 1) * t := by
  set e := F.edgeFinset.card
  set st := augStep c hm F u₀ w₀ P H_thresh d
  set st' := augStep c hm F u₀ w₀ P H_thresh (d + 1)
  have hinv := augStep_invariants c hm F u₀ w₀ P H_thresh hP d
  -- (a) No rainbow copy of `F` avoids `packVerts P` and uses only colors in `st.2.2`.
  have hno_W : ∀ (g : Fin V ↪ Fin n),
      (∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
        c.color (g x₁) (g y₁) = c.color (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂)) →
      Disjoint (Finset.univ.image g) (packVerts P) →
      edgeColorSet c F g ⊆ st.2.2 → False := by
    intro g hg_r hg_disj hg_sub
    have hVc : (Finset.univ.image g).card ≤ 2 * V * e ^ (L - d + 1) := by
      rw [Finset.card_image_of_injective _ g.injective, Finset.card_univ, Fintype.card_fin]
      calc V ≤ 2 * V * 1 := by omega
        _ ≤ 2 * V * e ^ (L - d + 1) := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
    have hTc : (edgeColorSet c F g).card ≤ 2 * e ^ (L - d + 1) := by
      rw [card_edgeColorSet_eq c F g hg_r]
      calc e = e ^ 1 := by simp
        _ ≤ e ^ (L - d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ ≤ 2 * e ^ (L - d + 1) := by omega
    rcases unwinding_lemma c hm F huw P H_thresh L hP he2 hTh d hdL
        (Finset.univ.image g) (edgeColorSet c F g) hVc hg_sub hTc with
      ⟨P', hP'_val, _, hP'_V, hP'_T⟩
    apply hmax
    exact hasDisjoint_succ_of_append c F P' hP'_val g hg_r (fun i => by
      rcases hP'_V i with hEq | hDisj
      · rw [hEq]
        exact (hg_disj.mono_right (Finset.subset_biUnion_of_mem (fun k : Fin s => Finset.univ.image (P k))
          (Finset.mem_univ i))).symm
      · exact hDisj) hP'_T
  -- (b) No unactivated block `j ∉ st.1` has two distinct heavy colors.
  have hno_two : ∀ j : Fin s, j ∉ st.1 →
      ∀ a₁ ∈ edgeColorSet c F (P j), ∀ a₂ ∈ edgeColorSet c F (P j), a₁ ≠ a₂ →
      H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a₁).card →
      H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a₂).card → False := by
    intro j hj a₁ ha₁ a₂ ha₂ hne hh1 hh2
    have ha1_nW : a₁ ∉ st.2.2 := Finset.disjoint_left.mp (hinv.2.2.2.2.2.1 j hj) ha₁
    have ha2_nW : a₂ ∉ st.2.2 := Finset.disjoint_left.mp (hinv.2.2.2.2.2.1 j hj) ha₂
    have hTh1 : (packVerts P).card * V * n ^ (V - 2) * t +
        (∅ : Finset (Fin m)).card * (e - 1) * n ^ (V - 2) * t ^ 2 <
        (RainCompletions c F u₀ w₀ st.2.2 a₁).card := by
      have hpv : (packVerts P).card ≤ s * V + 2 * e ^ (L + 1) * V := by
        rw [card_packVerts_eq P hP.2.1]; omega
      have hb1 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right V hpv))
      simp only [Finset.card_empty, zero_mul, add_zero] at *
      omega
    rcases exists_rainCompletion_avoiding c F huw st.2.2 a₁ (packVerts P) ∅
        (Finset.notMem_empty _) hTh1 with ⟨H₁, hH₁_rc, hH₁_V, _⟩
    have hH₁_p := edgeColorSet_completion_props c F huw hH₁_rc
    have hH₁_r := (Finset.mem_filter.mp hH₁_rc).2.2.2.2
    let V2 := packVerts P ∪ Finset.univ.image H₁
    let C2 := (edgeColorSet c F H₁).erase a₁
    have hV2_le : V2.card ≤ s * V + 2 * e ^ (L + 1) * V := by
      have h1 := Finset.card_union_le (packVerts P) (Finset.univ.image H₁)
      rw [card_packVerts_eq P hP.2.1, Finset.card_image_of_injective _ H₁.injective,
          Finset.card_univ, Fintype.card_fin] at h1
      have h2 : 1 ≤ 2 * e ^ (L + 1) := by have := Nat.one_le_pow (L + 1) e (by omega); omega
      have h3 : V ≤ 2 * e ^ (L + 1) * V := by simpa using Nat.mul_le_mul_right V h2
      exact h1.trans (Nat.add_le_add_left h3 _)
    have hC2_le : C2.card ≤ 2 * e ^ (L + 1) := by
      rw [Finset.card_erase_of_mem hH₁_p.1, card_edgeColorSet_eq c F H₁ hH₁_r]
      have h2 : e ≤ e ^ (L + 1) := le_self_pow₀ (by omega) (by omega)
      omega
    have hTh2 : V2.card * V * n ^ (V - 2) * t +
        C2.card * (e - 1) * n ^ (V - 2) * t ^ 2 <
        (RainCompletions c F u₀ w₀ st.2.2 a₂).card := by
      have hb1 := Nat.mul_le_mul_right t (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right V hV2_le))
      have hb2 := Nat.mul_le_mul_right (t ^ 2)
        (Nat.mul_le_mul_right (n ^ (V - 2)) (Nat.mul_le_mul_right (e - 1) hC2_le))
      have hsum : V2.card * V * n ^ (V - 2) * t + C2.card * (e - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh :=
        (Nat.add_le_add hb1 hb2).trans hTh
      exact hsum.trans_lt hh2
    rcases exists_rainCompletion_avoiding c F huw st.2.2 a₂ V2 C2
        (fun hm => ha2_nW (hH₁_p.2 hm)) hTh2 with ⟨H₂, hH₂_rc, hH₂_V, hH₂_C⟩
    have hH₂_p := edgeColorSet_completion_props c F huw hH₂_rc
    have hH₂_r := (Finset.mem_filter.mp hH₂_rc).2.2.2.2
    let V_f := Finset.univ.image H₁ ∪ Finset.univ.image H₂
    let T_f := C2 ∪ (edgeColorSet c F H₂).erase a₂
    have hVf_c : V_f.card ≤ 2 * V * e ^ (L - d + 1) := by
      have h1 := Finset.card_union_le (Finset.univ.image H₁) (Finset.univ.image H₂)
      rw [Finset.card_image_of_injective _ H₁.injective,
          Finset.card_image_of_injective _ H₂.injective,
          Finset.card_univ, Fintype.card_fin] at h1
      have := Nat.one_le_pow (L - d + 1) e (by omega)
      nlinarith
    have hTf_sub : T_f ⊆ st.2.2 := Finset.union_subset hH₁_p.2 hH₂_p.2
    have hTf_c : T_f.card ≤ 2 * e ^ (L - d + 1) := by
      have h1 := Finset.card_union_le C2 ((edgeColorSet c F H₂).erase a₂)
      have hc1 : C2.card ≤ e := by
        rw [Finset.card_erase_of_mem hH₁_p.1, card_edgeColorSet_eq c F H₁ hH₁_r]; omega
      have hc2 : ((edgeColorSet c F H₂).erase a₂).card ≤ e := by
        rw [Finset.card_erase_of_mem hH₂_p.1, card_edgeColorSet_eq c F H₂ hH₂_r]; omega
      have hp : e ≤ e ^ (L - d + 1) := le_self_pow₀ (by omega) (by omega)
      calc T_f.card ≤ C2.card + ((edgeColorSet c F H₂).erase a₂).card := h1
        _ ≤ e + e := Nat.add_le_add hc1 hc2
        _ ≤ 2 * e ^ (L - d + 1) := by omega
    rcases unwinding_lemma c hm F huw P H_thresh L hP he2 hTh d hdL V_f T_f hVf_c hTf_sub hTf_c with
      ⟨P', hP'_val, hP'_fix, hP'_V, hP'_T⟩
    have hdC_12 : Disjoint (edgeColorSet c F H₁) (edgeColorSet c F H₂) := by
      rw [Finset.disjoint_left]; intro col h1 h2
      by_cases he : col = a₁
      · rw [he] at h2
        exact ha1_nW (hH₂_p.2 (Finset.mem_erase.mpr ⟨hne, h2⟩))
      · exact Finset.disjoint_left.mp hH₂_C h2 (Finset.mem_erase.mpr ⟨he, h1⟩)
    have hdC_1 : ∀ i : Fin s, i ≠ j → Disjoint (edgeColorSet c F (P' i)) (edgeColorSet c F H₁) := by
      intro i hij; rw [Finset.disjoint_left]; intro col hi h1
      by_cases he : col = a₁
      · rw [he] at hi
        have hm_j : a₁ ∈ edgeColorSet c F (P' j) := by rw [hP'_fix j hj]; exact ha₁
        exact Finset.disjoint_left.mp (hP'_val.2.2 i j hij) hi hm_j
      · exact (Finset.mem_sdiff.mp (hP'_T (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨he, h1⟩)))).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hdC_2 : ∀ i : Fin s, i ≠ j → Disjoint (edgeColorSet c F (P' i)) (edgeColorSet c F H₂) := by
      intro i hij; rw [Finset.disjoint_left]; intro col hi h2
      by_cases he : col = a₂
      · rw [he] at hi
        have hm_j : a₂ ∈ edgeColorSet c F (P' j) := by rw [hP'_fix j hj]; exact ha₂
        exact Finset.disjoint_left.mp (hP'_val.2.2 i j hij) hi hm_j
      · exact (Finset.mem_sdiff.mp (hP'_T (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨he, h2⟩)))).2
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
    have hdV_1 : ∀ i : Fin s, Disjoint (Finset.univ.image (P' i)) (Finset.univ.image H₁) := fun i => by
      rcases hP'_V i with hEq | hD
      · rw [hEq]
        exact (hH₁_V.mono_right (Finset.subset_biUnion_of_mem (fun k : Fin s => Finset.univ.image (P k))
          (Finset.mem_univ i))).symm
      · exact hD.mono_right Finset.subset_union_left
    have hdV_2 : ∀ i : Fin s, Disjoint (Finset.univ.image (P' i)) (Finset.univ.image H₂) := fun i => by
      rcases hP'_V i with hEq | hD
      · rw [hEq]
        exact ((hH₂_V.mono_right (Finset.subset_union_left.trans'
          (Finset.subset_biUnion_of_mem (fun k : Fin s => Finset.univ.image (P k))
            (Finset.mem_univ i))))).symm
      · exact hD.mono_right Finset.subset_union_right
    exact hmax (hasDisjoint_succ_of_swap2 c F P' hP'_val j H₁ H₂ hH₁_r hH₂_r
      ((hH₂_V.mono_right Finset.subset_union_right).symm) hdC_12 hdV_1 hdV_2 hdC_1 hdC_2)
  -- (c) Partition `graphHoms (deleteEdge F u₀ w₀) (colorSubgraph c st.2.2)` into 4 pieces.
  let Homs := graphHoms (deleteEdge F u₀ w₀) (colorSubgraph c st.2.2)
  let B_noninj := Homs.filter fun f => ¬ Function.Injective f
  let B_hitP := Homs.filter fun f => ∃ x : Fin V, f x ∈ packVerts P
  let B_nonrain := Homs.filter fun f =>
    Function.Injective f ∧ ¬ (∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
      c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂))
  let Good := (Finset.univ.filter (fun a : Fin m => a ∉ st.2.2)).biUnion fun a =>
    RainCompletions c F u₀ w₀ st.2.2 a
  have hcover : Homs ⊆ B_noninj ∪ B_hitP ∪ B_nonrain ∪ Good := by
    intro f hf
    by_cases hinj : Function.Injective f
    · by_cases hhit : ∃ x : Fin V, f x ∈ packVerts P
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hf, hhit⟩)))
      · by_cases hrain : ∀ x₁ y₁ x₂ y₂ : Fin V, F.Adj x₁ y₁ → F.Adj x₂ y₂ →
            c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) → s(x₁, y₁) = s(x₂, y₂)
        · apply Finset.mem_union_right
          set a := c.color (f u₀) (f w₀)
          have hW_mem : ∀ x y : Fin V, (deleteEdge F u₀ w₀).Adj x y → c.color (f x) (f y) ∈ st.2.2 :=
            fun x y hxy => ((Finset.mem_filter.mp hf).2 x y hxy).2
          have ha_nW : a ∉ st.2.2 := by
            intro haW
            apply hno_W ⟨f, hinj⟩ hrain
            · rw [Finset.disjoint_left]; intro z hz hzP
              rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
              exact hhit ⟨x, hzP⟩
            · intro col hcol
              rcases (mem_edgeColorSet_iff c F ⟨f, hinj⟩ col).mp hcol with ⟨x, y, hxy, hcy⟩
              by_cases he : s(x, y) = s(u₀, w₀)
              · have : col = a := by
                  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hcy.symm
                  · exact hcy.symm.trans (c.symm _ _)
                exact this ▸ haW
              · exact hcy ▸ hW_mem x y ⟨hxy, he⟩
          exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_nW⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, rfl, hW_mem, hrain⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hf, hinj, hrain⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hf, hinj⟩)))
  have hB1 : B_noninj.card ≤ V.choose 2 * n ^ (V - 1) := by
    let pairs := (Finset.univ : Finset (Fin V)).powersetCard 2
    have hsub : B_noninj ⊆ pairs.biUnion fun p =>
        Finset.univ.filter fun f : Fin V → Fin n => ∀ x ∈ p, ∀ y ∈ p, f x = f y := by
      intro f hf
      have hni := (Finset.mem_filter.mp hf).2
      simp only [Function.Injective, not_forall] at hni
      rcases hni with ⟨x, y, hfxy, hxy⟩
      refine Finset.mem_biUnion.mpr ⟨{x, y}, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, Finset.card_pair hxy⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro a ha b hb
      rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · rw [Finset.mem_singleton.mp hb']; exact hfxy
      · rw [Finset.mem_singleton.mp ha']; exact hfxy.symm
      · rw [Finset.mem_singleton.mp ha', Finset.mem_singleton.mp hb']
    have hper : ∀ p ∈ pairs,
        (Finset.univ.filter fun f : Fin V → Fin n => ∀ x ∈ p, ∀ y ∈ p, f x = f y).card ≤ n ^ (V - 1) := by
      intro p hp
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp).2 with ⟨x, y, hxy, rfl⟩
      let R := (Finset.univ : Finset (Fin V)).erase y
      have hR : R.card = V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ y), Finset.card_univ, Fintype.card_fin]
      calc _ ≤ (Finset.univ : Finset (R → Fin n)).card :=
            Finset.card_le_card_of_injOn (fun f r => f r.1) (fun _ _ => Finset.mem_univ _)
              (fun f₁ h1 f₂ h2 heq => by
                have hf1 : f₁ x = f₁ y := (Finset.mem_filter.mp h1).2 x (by simp) y (by simp)
                have hf2 : f₂ x = f₂ y := (Finset.mem_filter.mp h2).2 x (by simp) y (by simp)
                funext i
                by_cases hiy : i = y
                · subst hiy
                  have := congrFun heq ⟨x, Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ _⟩⟩
                  exact hf1.symm.trans (this.trans hf2)
                · exact congrFun heq ⟨i, Finset.mem_erase.mpr ⟨hiy, Finset.mem_univ _⟩⟩)
        _ = n ^ (V - 1) := by simp [hR]
    calc B_noninj.card ≤ ∑ p ∈ pairs, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, n ^ (V - 1) := Finset.sum_le_sum hper
      _ = V.choose 2 * n ^ (V - 1) := by simp [pairs, Finset.card_powersetCard]
  have hB2 : B_hitP.card ≤ s * V * V * n ^ (V - 1) := by
    have hsub : B_hitP ⊆ (Finset.univ : Finset (Fin V)).biUnion fun x =>
        (packVerts P).biUnion fun z => Finset.univ.filter fun f : Fin V → Fin n => f x = z := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨x, hfx⟩
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨f x, hfx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hper : ∀ (x : Fin V) (z : Fin n),
        (Finset.univ.filter fun f : Fin V → Fin n => f x = z).card ≤ n ^ (V - 1) := by
      intro x z
      let R := (Finset.univ : Finset (Fin V)).erase x
      have hR : R.card = V - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
      calc _ ≤ (Finset.univ : Finset (R → Fin n)).card :=
            Finset.card_le_card_of_injOn (fun f r => f r.1) (fun _ _ => Finset.mem_univ _)
              (fun f₁ h1 f₂ h2 heq => by
                funext i
                by_cases hix : i = x
                · subst hix; exact (Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm
                · exact congrFun heq ⟨i, Finset.mem_erase.mpr ⟨hix, Finset.mem_univ _⟩⟩)
        _ = n ^ (V - 1) := by simp [hR]
    calc B_hitP.card
        ≤ ∑ x : Fin V, ∑ z ∈ packVerts P, (Finset.univ.filter fun f : Fin V → Fin n => f x = z).card :=
            (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le))
      _ ≤ ∑ _x : Fin V, ∑ _z ∈ packVerts P, n ^ (V - 1) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hper x z
      _ = s * V * V * n ^ (V - 1) := by
            simp [card_packVerts_eq P hP.2.1]; ring
  have hB3 : B_nonrain.card ≤ e.choose 2 * n ^ (V - 1) * t := by
    let epairs := F.edgeFinset.powersetCard 2
    have hsub : B_nonrain ⊆ epairs.biUnion fun ep =>
        Finset.univ.filter fun f : Fin V → Fin n =>
          Function.Injective f ∧ ∃ e₁ ∈ ep, ∃ e₂ ∈ ep, e₁ ≠ e₂ ∧
            c.color (f e₁.out.1) (f e₁.out.2) = c.color (f e₂.out.1) (f e₂.out.2) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hnr⟩
      push Not at hnr
      rcases hnr with ⟨x₁, y₁, x₂, y₂, h1, h2, hcol, hne⟩
      have hout_c : ∀ x y : Fin V, c.color (f (s(x, y) : Sym2 (Fin V)).out.1)
          (f (s(x, y) : Sym2 (Fin V)).out.2) = c.color (f x) (f y) := fun x y => by
        have ho : s((s(x, y) : Sym2 (Fin V)).out.1, (s(x, y) : Sym2 (Fin V)).out.2) = s(x, y) :=
          Quot.out_eq _
        rcases Sym2.eq_iff.mp ho with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, c.symm]
      refine Finset.mem_biUnion.mpr ⟨{s(x₁, y₁), s(x₂, y₂)},
        Finset.mem_powersetCard.mpr ⟨fun ed hed => by
          rcases Finset.mem_insert.mp hed with rfl | hed'
          · exact SimpleGraph.mem_edgeFinset.mpr h1
          · rw [Finset.mem_singleton.mp hed']; exact SimpleGraph.mem_edgeFinset.mpr h2,
          Finset.card_pair hne⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj,
          s(x₁, y₁), by simp, s(x₂, y₂), by simp, hne,
          (hout_c x₁ y₁).trans (hcol.trans (hout_c x₂ y₂).symm)⟩⟩
    have hper : ∀ ep ∈ epairs, (Finset.univ.filter fun f : Fin V → Fin n =>
        Function.Injective f ∧ ∃ e₁ ∈ ep, ∃ e₂ ∈ ep, e₁ ≠ e₂ ∧
          c.color (f e₁.out.1) (f e₁.out.2) = c.color (f e₂.out.1) (f e₂.out.2)).card ≤
        n ^ (V - 1) * t := by
      intro ep hep
      have hsub_e : ep ⊆ F.edgeFinset := (Finset.mem_powersetCard.mp hep).1
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hep).2 with ⟨e₁, e₂, hne, rfl⟩
      have hadj1 : F.Adj e₁.out.1 e₁.out.2 := by
        have hm1 : s(e₁.out.1, e₁.out.2) ∈ F.edgeFinset := by
          change Quot.mk _ e₁.out ∈ F.edgeFinset; rw [Quot.out_eq e₁]; exact hsub_e (by simp)
        exact SimpleGraph.mem_edgeFinset.mp hm1
      have hadj2 : F.Adj e₂.out.1 e₂.out.2 := by
        have hm2 : s(e₂.out.1, e₂.out.2) ∈ F.edgeFinset := by
          change Quot.mk _ e₂.out ∈ F.edgeFinset; rw [Quot.out_eq e₂]; exact hsub_e (by simp)
        exact SimpleGraph.mem_edgeFinset.mp hm2
      have hne_out : s(e₁.out.1, e₁.out.2) ≠ s(e₂.out.1, e₂.out.2) := by
        have ho1 : s(e₁.out.1, e₁.out.2) = e₁ := Quot.out_eq e₁
        have ho2 : s(e₂.out.1, e₂.out.2) = e₂ := Quot.out_eq e₂
        rw [ho1, ho2]; exact hne
      have hsub2 : (Finset.univ.filter fun f : Fin V → Fin n =>
          Function.Injective f ∧ ∃ a ∈ ({e₁, e₂} : Finset (Sym2 (Fin V))),
            ∃ b ∈ ({e₁, e₂} : Finset (Sym2 (Fin V))), a ≠ b ∧
            c.color (f a.out.1) (f a.out.2) = c.color (f b.out.1) (f b.out.2)) ⊆
          Finset.univ.filter fun f : Fin V → Fin n =>
            Function.Injective f ∧ c.color (f e₁.out.1) (f e₁.out.2) = c.color (f e₂.out.1) (f e₂.out.2) := by
        intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, a, ha, b, hb, hab, hcol⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact hcol
        · exact hcol.symm
        · exact (hab rfl).elim
      let _ := hadj1
      exact (Finset.card_le_card hsub2).trans
        (card_fun_same_color_pair_le c e₁.out.1 e₁.out.2 e₂.out.1 e₂.out.2 (F.ne_of_adj hadj2) hne_out)
    calc B_nonrain.card ≤ ∑ ep ∈ epairs, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _ep ∈ epairs, n ^ (V - 1) * t := Finset.sum_le_sum hper
      _ = e.choose 2 * n ^ (V - 1) * t := by simp [epairs, Finset.card_powersetCard]; ring
  -- (d) Bound `Good.card ≤ st'.1.card * M_cap + m * H_thresh`!
  have hGood : Good.card ≤ st'.1.card * M_cap + m * H_thresh := by
    let outW := Finset.univ.filter (fun a : Fin m => a ∉ st.2.2)
    let heavy := outW.filter (fun a : Fin m => H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a).card)
    let light := outW.filter (fun a : Fin m => ¬ H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a).card)
    have hsplit : outW = heavy ∪ light := by
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, heavy, light]
      by_cases h : H_thresh < (RainCompletions c F u₀ w₀ st.2.2 a).card
      · simp [h]
      · simp [h]
    have hheavy_card : heavy.card ≤ st'.1.card := by
      have hmap : ∀ a ∈ heavy, ∃ j ∈ st'.1, a ∈ edgeColorSet c F (P j) ∧
          (j ∈ st.1 → a = st.2.1 j) := by
        intro a ha
        rcases Finset.mem_filter.mp ha with ⟨haW, hgt⟩
        have hanW := (Finset.mem_filter.mp haW).2
        have han0 : a ∉ unusedColors c F P := fun h0 => hanW (augStep_W0_subset c hm F u₀ w₀ P H_thresh hP d h0)
        have hbi : a ∈ Finset.univ.biUnion (fun i : Fin s => edgeColorSet c F (P i)) := by
          by_contra hnbi
          exact han0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnbi⟩)
        rcases Finset.mem_biUnion.mp hbi with ⟨j, _, haj⟩
        by_cases hjA : j ∈ st.1
        · refine ⟨j, hinv.1 hjA, haj, fun _ => ?_⟩
          by_contra hne
          apply hanW; rw [hinv.2.2.2.2.1]
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjA, Finset.mem_erase.mpr ⟨hne, haj⟩⟩)
        · have hjA' : j ∈ st'.1 := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA, a, haj, hgt⟩)
          exact ⟨j, hjA', haj, fun h => (hjA h).elim⟩
      choose fj hfj_A hfj_C hfj_eq using hmap
      by_cases hhne : heavy.Nonempty
      · let j0 : Fin s := fj hhne.choose hhne.choose_spec
        refine Finset.card_le_card_of_injOn (fun a => if h : a ∈ heavy then fj a h else j0)
          (fun a ha => by
            have ha' : a ∈ heavy := ha
            change (if h : a ∈ heavy then fj a h else j0) ∈ st'.1
            rw [dif_pos ha']; exact hfj_A a ha')
          (fun a₁ h1 a₂ h2 heq => by
            have h1' : a₁ ∈ heavy := h1; have h2' : a₂ ∈ heavy := h2
            change (if h : a₁ ∈ heavy then fj a₁ h else j0) =
              (if h : a₂ ∈ heavy then fj a₂ h else j0) at heq
            rw [dif_pos h1', dif_pos h2'] at heq
            by_contra hne
            have h2C : a₂ ∈ edgeColorSet c F (P (fj a₁ h1')) := by rw [heq]; exact hfj_C a₂ h2'
            by_cases hjA : fj a₁ h1' ∈ st.1
            · exact hne ((hfj_eq a₁ h1' hjA).trans (by
                have hj2A : fj a₂ h2' ∈ st.1 := heq ▸ hjA
                rw [hfj_eq a₂ h2' hj2A, heq]))
            · exact hno_two (fj a₁ h1') hjA a₁ (hfj_C a₁ h1') a₂ h2C hne
                (Finset.mem_filter.mp h1').2 (Finset.mem_filter.mp h2').2)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hhne]; simp
    have hdj_hl : Disjoint heavy light := Finset.disjoint_left.mpr fun a h1 h2 =>
      (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    calc Good.card
        ≤ ∑ a ∈ outW, (RainCompletions c F u₀ w₀ st.2.2 a).card := Finset.card_biUnion_le
      _ = (∑ a ∈ heavy, (RainCompletions c F u₀ w₀ st.2.2 a).card) +
          (∑ a ∈ light, (RainCompletions c F u₀ w₀ st.2.2 a).card) := by
            rw [hsplit, Finset.sum_union hdj_hl]
      _ ≤ (∑ _a ∈ heavy, M_cap) + (∑ _a ∈ light, H_thresh) :=
            Nat.add_le_add
              (Finset.sum_le_sum fun a ha => hcap a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2)
              (Finset.sum_le_sum fun a ha => Nat.le_of_not_lt (Finset.mem_filter.mp ha).2)
      _ = heavy.card * M_cap + light.card * H_thresh := by simp
      _ ≤ st'.1.card * M_cap + m * H_thresh :=
            Nat.add_le_add (Nat.mul_le_mul_right _ hheavy_card)
              (Nat.mul_le_mul_right _ ((Finset.card_le_univ light).trans_eq (Fintype.card_fin m)))
  have htot : Homs.card ≤ B_noninj.card + B_hitP.card + B_nonrain.card + Good.card :=
    (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
  calc Homs.card
      ≤ B_noninj.card + B_hitP.card + B_nonrain.card + Good.card := htot
    _ ≤ V.choose 2 * n ^ (V - 1) + s * V * V * n ^ (V - 1) +
        e.choose 2 * n ^ (V - 1) * t + (st'.1.card * M_cap + m * H_thresh) := by
          have := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hB1 hB2) hB3) hGood
          exact this
    _ = st'.1.card * M_cap + m * H_thresh +
        (V.choose 2 + s * V * V) * n ^ (V - 1) + e.choose 2 * n ^ (V - 1) * t := by ring

/-! ### 2. Master Iterated Critical-Vertex Packing Limit & Exact-Slope Corollaries -/

private lemma card_rainCompletions_le_hom_mul_t {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj] (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (W_set : Finset (Fin m)) (a : Fin m) :
    (RainCompletions c F u₀ w₀ W_set a).card ≤
      (graphHoms (F.comap w₀.succAbove) (colorSubgraph c W_set)).card * t := by
  rcases Fin.exists_succAbove_eq (F.ne_of_adj huw) with ⟨u₀', hu₀'⟩
  let T := (graphHoms (F.comap w₀.succAbove) (colorSubgraph c W_set)).sigma fun g =>
    c.colorNeighbors (g u₀') a
  have hT_card : T.card = (graphHoms (F.comap w₀.succAbove) (colorSubgraph c W_set)).card * t := by
    rw [Finset.card_sigma]; simp [c.card_colorNeighbors]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn (fun f => ⟨fun i => f (w₀.succAbove i), f w₀⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, ha_col, hW, _⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩, ?_⟩
      · have hne_e : s(w₀.succAbove i, w₀.succAbove j) ≠ s(u₀, w₀) := fun heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact Fin.succAbove_ne w₀ j h2
          · exact Fin.succAbove_ne w₀ i h1
        exact ⟨hinj.ne (F.ne_of_adj hij), hW _ _ ⟨hij, hne_e⟩⟩
      · refine c.mem_colorNeighbors.mpr ⟨?_, ?_⟩
        · dsimp only; rw [hu₀']; exact hinj.ne (F.ne_of_adj huw).symm
        · dsimp only; rw [hu₀']; exact ha_col)
    (fun f₁ _ f₂ _ heq => by
      have h1 : (fun i : Fin v => f₁ (w₀.succAbove i)) = (fun i : Fin v => f₂ (w₀.succAbove i)) :=
        congrArg Sigma.fst heq
      have h2 : f₁ w₀ = f₂ w₀ := eq_of_heq (Sigma.mk.inj heq).2
      funext x
      by_cases hx : x = w₀
      · exact hx ▸ h2
      · rcases Fin.exists_succAbove_eq hx with ⟨i, rfl⟩
        exact congrFun h1 i)

private lemma graphHoms_colorSubgraph_mono {n m t V : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin V)) [DecidableRel F.Adj] {W₁ W₂ : Finset (Fin m)} (hsub : W₁ ⊆ W₂) :
    (graphHoms F (colorSubgraph c W₁)).card ≤ (graphHoms F (colorSubgraph c W₂)).card :=
  Finset.card_le_card fun _ hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij =>
    let h := (Finset.mem_filter.mp hf).2 i j hij
    ⟨h.1, hsub h.2⟩⟩

private lemma one_sub_inv_t_le_mt_div_n {n m t : ℕ} (hn : n = m * t + 1) (hm : 0 < m) (ht : 0 < t) :
    1 - (1 : ℝ) / (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) := by
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_r' : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
  rw [le_div_iff₀ hn_r, hn_r']
  have h1 : (1 : ℝ) / (t : ℝ) * ((m : ℝ) * (t : ℝ) + 1) = (m : ℝ) + 1 / (t : ℝ) := by
    field_simp [ht_r.ne']
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_pos : (0 : ℝ) < 1 / (t : ℝ) := div_pos one_pos ht_r
  have hexp : (1 - (1 : ℝ) / (t : ℝ)) * ((m : ℝ) * (t : ℝ) + 1) =
      (m : ℝ) * (t : ℝ) + 1 - ((1 : ℝ) / (t : ℝ) * ((m : ℝ) * (t : ℝ) + 1)) := by ring
  linarith

private lemma prod_m_sub_jX_lb {m χ X Δ' : ℕ} (hχ : 2 ≤ χ) (hgap : (χ - 1) * X + Δ' ≤ m) :
    (χ - 2).factorial * Δ' * m ^ (χ - 1) ≤
      (χ - 1) ^ (χ - 2) * ∏ j ∈ Finset.range χ, (m - j * X) := by
  have hpt : ∀ j ∈ Finset.range χ,
      (χ - 1 - j) * m + (if j = χ - 1 then Δ' * (χ - 1) else 0) ≤ (χ - 1) * (m - j * X) := by
    intro j hj
    have hj_lt : j < χ := Finset.mem_range.mp hj
    by_cases hlast : j = χ - 1
    · subst hlast; rw [if_pos rfl, Nat.sub_self, zero_mul, zero_add]
      have h2 : (χ - 1) * Δ' ≤ (χ - 1) * (m - (χ - 1) * X) := Nat.mul_le_mul_left _ (by omega)
      linarith
    · rw [if_neg hlast, add_zero]
      have h2 : (χ - 1) * (j * X) ≤ j * m := by
        calc (χ - 1) * (j * X) = j * ((χ - 1) * X) := by ring
          _ ≤ j * m := Nat.mul_le_mul_left j (by omega)
      have h3 : (χ - 1 - j) * m + j * m = (χ - 1) * m := by
        rw [← add_mul, Nat.sub_add_cancel (by omega)]
      have hjX : j * X ≤ m :=
        (Nat.mul_le_mul_right X (by omega : j ≤ χ - 1)).trans (by omega)
      have h4 : (χ - 1) * (m - j * X) + (χ - 1) * (j * X) = (χ - 1) * m := by
        rw [← mul_add, Nat.sub_add_cancel hjX]
      omega
  have hsplit : ∏ j ∈ Finset.range χ, (m - j * X) =
      (∏ j ∈ Finset.range (χ - 1), (m - j * X)) * (m - (χ - 1) * X) := by
    conv_lhs => rw [show χ = (χ - 1) + 1 by omega, Finset.prod_range_succ]
  rw [hsplit]
  have hlast_ge : Δ' ≤ m - (χ - 1) * X := by omega
  have hprod_lt : (χ - 1).factorial * m ^ (χ - 1) ≤
      (χ - 1) ^ (χ - 1) * ∏ j ∈ Finset.range (χ - 1), (m - j * X) := by
    have hp := Finset.prod_le_prod (s := Finset.range (χ - 1)) (fun _ _ => Nat.zero_le _)
      (fun j hj => by
        have hj_lt : j < χ - 1 := Finset.mem_range.mp hj
        have h := hpt j (Finset.mem_range.mpr (by omega))
        simp only [if_neg (show j ≠ χ - 1 by omega), add_zero] at h
        exact h)
    have hlhs : ∏ j ∈ Finset.range (χ - 1), (χ - 1 - j) * m = (χ - 1).factorial * m ^ (χ - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      congr 1
      clear hp hpt hlast_ge hsplit
      set k := χ - 1
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ', Nat.factorial_succ]
        simp only [Nat.sub_zero]
        rw [mul_comm]; congr 1
        exact (Finset.prod_congr rfl fun i _ => by omega).trans ih
    have hrhs : ∏ j ∈ Finset.range (χ - 1), (χ - 1) * (m - j * X) =
        (χ - 1) ^ (χ - 1) * ∏ j ∈ Finset.range (χ - 1), (m - j * X) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rwa [hlhs, hrhs] at hp
  have hfact_eq : (χ - 1).factorial = (χ - 1) * (χ - 2).factorial := by
    obtain ⟨c, hc⟩ : ∃ c, χ - 1 = c + 1 := ⟨χ - 2, by omega⟩
    rw [hc, Nat.factorial_succ, show c = χ - 2 by omega]
  have hpow_eq : (χ - 1) ^ (χ - 1) = (χ - 1) * (χ - 1) ^ (χ - 2) := by
    have : χ - 1 = (χ - 2) + 1 := by omega
    calc (χ - 1) ^ (χ - 1) = (χ - 1) ^ ((χ - 2) + 1) := by rw [this]
      _ = (χ - 1) * (χ - 1) ^ (χ - 2) := by rw [pow_succ']
  rw [hfact_eq, hpow_eq] at hprod_lt
  have hcancel : (χ - 2).factorial * m ^ (χ - 1) ≤
      (χ - 1) ^ (χ - 2) * ∏ j ∈ Finset.range (χ - 1), (m - j * X) :=
    Nat.le_of_mul_le_mul_left (by linarith) (by omega : 0 < χ - 1)
  calc (χ - 2).factorial * Δ' * m ^ (χ - 1)
      = Δ' * ((χ - 2).factorial * m ^ (χ - 1)) := by ring
    _ ≤ (m - (χ - 1) * X) * ((χ - 1) ^ (χ - 2) * ∏ j ∈ Finset.range (χ - 1), (m - j * X)) :=
        Nat.mul_le_mul hlast_ge hcancel
    _ = (χ - 1) ^ (χ - 2) * ((∏ j ∈ Finset.range (χ - 1), (m - j * X)) * (m - (χ - 1) * X)) := by ring

/-- Normalized Moon–Moser lower bound for `hom(K_χ, colorSubgraph c C0)` (`χ ≥ 2`). -/
private lemma clique_hom_density_lb_iter {n m t χ Δ' : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (hn : n = m * t + 1) (hχ : 2 ≤ χ) (hm : 0 < m)
    (hgap : (χ - 1) * (m - C0.card) + Δ' ≤ m) (h2χ2 : 2 * χ * χ ≤ t) :
    (1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
      ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ)) ≤
    ((graphHoms (⊤ : SimpleGraph (Fin χ)) (colorSubgraph c C0)).card : ℝ) / (n : ℝ) ^ χ := by
  let G := colorSubgraph c C0
  let d := C0.card * t
  let X := m - C0.card
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d :=
    card_neighborFinset_colorSubgraph_iter c C0
  have hC0_le : C0.card ≤ m := (Finset.card_le_univ C0).trans_eq (Fintype.card_fin m)
  have ht_pos : 0 < t := by nlinarith
  have hn_pos : 0 < n := by omega
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnd : n - d = X * t + 1 := by
    have : C0.card * t + X * t = m * t := by rw [← add_mul, Nat.add_sub_cancel' hC0_le]
    dsimp only [d]; omega
  have hmm_nat := card_labeledCliques_regular_ge G hreg χ
  have htn_ratio : (1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ) ≤ ((t : ℝ) / (n : ℝ)) ^ χ := by
    have h1 := one_sub_inv_t_le_mt_div_n hn hm ht_pos
    have h2 : 1 - (χ : ℝ) / (t : ℝ) ≤ (1 - (1 : ℝ) / (t : ℝ)) ^ χ := by
      have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 : ℝ) / (t : ℝ)) by linarith) χ
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    have h3 : (1 - (1 : ℝ) / (t : ℝ)) ^ χ ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ χ :=
      pow_le_pow_left₀ (by
        have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
        linarith) h1 χ
    calc (1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)
        ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ χ * ((1 : ℝ) / (m : ℝ) ^ χ) :=
            mul_le_mul_of_nonneg_right (h2.trans h3) (by positivity)
      _ = ((t : ℝ) / (n : ℝ)) ^ χ := by rw [div_pow, mul_pow, div_pow]; field_simp [hm_r.ne']
  have hχt : (χ : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast (by nlinarith : χ ≤ t))
  have hfactor' : ∀ j ∈ Finset.range χ,
      (1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ) := by
    intro j hj
    have hj_lt : j < χ := Finset.mem_range.mp hj
    have hjX_le : j * X ≤ m := (Nat.mul_le_mul_right X (by omega : j ≤ χ - 1)).trans (by dsimp only [X]; omega)
    have hRHS_ge : (m - j * X) * t - j ≤ n - j * (n - d) := by
      rw [hnd]
      have h1 : j * (X * t + 1) = j * X * t + j := by ring
      have h2 : (m - j * X) * t + j * X * t = m * t := by rw [← add_mul, Nat.sub_add_cancel hjX_le]
      omega
    have hRHS_r : ((m - j * X : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ) := by
      by_cases hjm : j ≤ (m - j * X) * t
      · have := (by exact_mod_cast hRHS_ge : (((m - j * X) * t - j : ℕ) : ℝ) ≤ ((n - j * (n - d) : ℕ) : ℝ))
        rwa [Nat.cast_sub hjm, Nat.cast_mul] at this
      · have hneg : ((m - j * X : ℕ) : ℝ) * (t : ℝ) - (j : ℝ) ≤ 0 := by
          have hr : ((m - j * X : ℕ) : ℝ) * (t : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show (m - j * X) * t ≤ j by omega)
          linarith
        exact hneg.trans (Nat.cast_nonneg _)
    by_cases hpos_m : 0 < m - j * X
    · have h1m : (1 : ℝ) ≤ ((m - j * X : ℕ) : ℝ) := by exact_mod_cast hpos_m
      have hj_le : (j : ℝ) ≤ (χ : ℝ) * ((m - j * X : ℕ) : ℝ) := by
        have hjr : (j : ℝ) ≤ (χ : ℝ) := by exact_mod_cast hj_lt.le
        nlinarith
      have hmul : ((χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) =
          (χ : ℝ) * ((m - j * X : ℕ) : ℝ) := by field_simp [ht_r.ne']
      linarith
    · simp [show m - j * X = 0 by omega]
  have hprod_lb : (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
      (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ) ≤
      ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) := by
    have hnn : ∀ j ∈ Finset.range χ,
        0 ≤ (1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ) := fun _ _ =>
      mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ht_r.le
    have hp := Finset.prod_le_prod hnn hfactor'
    have hbern' : 1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ) ≤ (1 - (χ : ℝ) / (t : ℝ)) ^ χ := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((χ : ℝ) / (t : ℝ)) by linarith) χ
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    calc (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
            (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)
        ≤ (1 - (χ : ℝ) / (t : ℝ)) ^ χ *
            (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ) :=
            mul_le_mul_of_nonneg_right hbern' (by positivity)
      _ = ∏ j ∈ Finset.range χ, ((1 - (χ : ℝ) / (t : ℝ)) * ((m - j * X : ℕ) : ℝ) * (t : ℝ)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.prod_const, Finset.card_range, Nat.cast_prod]; ring
      _ ≤ ∏ j ∈ Finset.range χ, ((n - j * (n - d) : ℕ) : ℝ) := hp
      _ = ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) := by rw [Nat.cast_prod]
  have hprod_m : (χ - 2).factorial * Δ' * m ^ (χ - 1) ≤
      (χ - 1) ^ (χ - 2) * ∏ j ∈ Finset.range χ, (m - j * X) :=
    prod_m_sub_jX_lb hχ hgap
  have hprod_m_r : (((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ) ≤
      ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ := by
    have hden1 : (0 : ℝ) < (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by omega : 0 < χ - 1) _) hm
    rw [div_le_div_iff₀ hden1 (pow_pos hm_r χ)]
    have hmp : (m : ℝ) ^ χ = (m : ℝ) * (m : ℝ) ^ (χ - 1) := by
      conv_lhs => rw [show χ = (χ - 1) + 1 by omega, pow_succ']
    have hcast : (((χ - 2).factorial * Δ' : ℕ) : ℝ) * (m : ℝ) ^ (χ - 1) ≤
        (((χ - 1) ^ (χ - 2) : ℕ) : ℝ) * ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) := by
      exact_mod_cast hprod_m
    rw [hmp]
    push_cast at hcast ⊢
    nlinarith [hm_r]
  have h1m_nn : 0 ≤ 1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ) := by
    have : (χ : ℝ) * (χ : ℝ) ≤ (t : ℝ) := by exact_mod_cast (by nlinarith : χ * χ ≤ t)
    linarith [(div_le_one ht_r).mpr this]
  have hcomb_1 : 1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ) ≤
      (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ)) := by
    have hχ1 : (χ : ℝ) ≤ (χ : ℝ) * (χ : ℝ) := by
      have : (1 : ℝ) ≤ (χ : ℝ) := by exact_mod_cast (by omega : 1 ≤ χ)
      nlinarith
    have h1 : (χ : ℝ) / (t : ℝ) ≤ (χ : ℝ) * (χ : ℝ) / (t : ℝ) :=
      div_le_div_of_nonneg_right hχ1 ht_r.le
    have h2 : 0 ≤ ((χ : ℝ) * (χ : ℝ) / (t : ℝ)) * ((χ : ℝ) / (t : ℝ)) := by positivity
    have h2a : 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ) = 2 * ((χ : ℝ) * (χ : ℝ) / (t : ℝ)) := by ring
    have hexp : (1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ)) =
        1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ) - (χ : ℝ) / (t : ℝ) +
          ((χ : ℝ) * (χ : ℝ) / (t : ℝ)) * ((χ : ℝ) / (t : ℝ)) := by ring
    linarith only [h2a, hexp, h1, h2]
  have htn_nn : 0 ≤ (1 - (χ : ℝ) / (t : ℝ)) := by linarith
  have hstep_a : (1 - 2 * (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          ((((χ - 2).factorial * Δ' : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ))
      ≤ ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ))) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ) :=
    mul_le_mul hcomb_1 hprod_m_r (by positivity) (mul_nonneg h1m_nn htn_nn)
  have hmid_eq : ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) * (1 - (χ : ℝ) / (t : ℝ))) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ) =
      ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ *
          (((1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)) / ((t : ℝ) / (n : ℝ)) ^ χ) := by
    have htχ : (t : ℝ) ^ χ ≠ 0 := (pow_pos ht_r χ).ne'
    have hnχ : (n : ℝ) ^ χ ≠ 0 := (pow_pos hn_r χ).ne'
    have hmχ : (m : ℝ) ^ χ ≠ 0 := (pow_pos hm_r χ).ne'
    rw [div_pow]; field_simp [htχ, hnχ, hmχ]
  have hstep_b : ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ *
          (((1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)) / ((t : ℝ) / (n : ℝ)) ^ χ)
      ≤ ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ := by
    have hle1 : ((1 - (χ : ℝ) / (t : ℝ)) * ((1 : ℝ) / (m : ℝ) ^ χ)) / ((t : ℝ) / (n : ℝ)) ^ χ ≤ 1 :=
      (div_le_one (pow_pos (div_pos ht_r hn_r) χ)).mpr htn_ratio
    have hnn : 0 ≤ ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
        (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ :=
      div_nonneg (mul_nonneg h1m_nn (by positivity)) (by positivity)
    exact (mul_le_mul_of_nonneg_left hle1 hnn).trans_eq (mul_one _)
  have hstep_c : ((1 - (χ : ℝ) * (χ : ℝ) / (t : ℝ)) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) * (t : ℝ) ^ χ)) / (n : ℝ) ^ χ
      ≤ ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) / (n : ℝ) ^ χ :=
    div_le_div_of_nonneg_right hprod_lb (by positivity)
  have hstep_d : ((∏ j ∈ Finset.range χ, (n - j * (n - d)) : ℕ) : ℝ) / (n : ℝ) ^ χ
      ≤ ((graphHoms (⊤ : SimpleGraph (Fin χ)) G).card : ℝ) / (n : ℝ) ^ χ :=
    div_le_div_of_nonneg_right (by exact_mod_cast hmm_nat) (by positivity)
  exact ((hstep_a.trans_eq hmid_eq).trans hstep_b).trans (hstep_c.trans hstep_d)

private lemma exists_iter_depth_crit (b p q : ℕ) (_hb : 1 ≤ b) (_hq : 0 < q) (hpq : b * q < p) :
    ∃ L : ℕ, b * p * 5 ^ L < 8 ^ L * (p - b * q) := by
  refine ⟨3 * (b * p + 1), ?_⟩
  set k := b * p + 1
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : (2 * 5 ^ 3) ^ k ≤ (8 ^ 3) ^ k := Nat.pow_le_pow_left (by decide) k
  rw [mul_pow, ← pow_mul, ← pow_mul] at h2
  have hg : 1 ≤ p - b * q := by omega
  calc b * p * 5 ^ (3 * k) < k * 5 ^ (3 * k) := Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (by decide) _)
    _ < 2 ^ k * 5 ^ (3 * k) := Nat.mul_lt_mul_of_pos_right h1 (pow_pos (by decide) _)
    _ ≤ 8 ^ (3 * k) := h2
    _ = 8 ^ (3 * k) * 1 := by ring
    _ ≤ 8 ^ (3 * k) * (p - b * q) := Nat.mul_le_mul_left _ hg

/-- Transport `HasRainbow` for `graphDisjointCopies r` across a graph isomorphism. -/
private lemma hasRainbow_disjointCopies_of_equiv {n m t v₁ v₂ r : ℕ}
    (c : BalancedColoring n m t)
    {F₁ : SimpleGraph (Fin v₁)} {F₂ : SimpleGraph (Fin v₂)}
    [DecidableRel F₁.Adj] [DecidableRel F₂.Adj]
    (eqv : Fin v₂ ≃ Fin v₁) (hadj : ∀ x y : Fin v₂, F₂.Adj x y ↔ F₁.Adj (eqv x) (eqv y))
    (h : HasRainbow c (graphDisjointCopies r F₁)) :
    HasRainbow c (graphDisjointCopies r F₂) := by
  by_cases hv₂ : 0 < v₂
  · have hv₁ : 0 < v₁ := by
      have := Fintype.card_congr eqv; simp at this; omega
    have hveq : v₂ = v₁ := by
      have := Fintype.card_congr eqv; simpa using this
    rcases h with ⟨f, hrain⟩
    let mapV : Fin (r * v₂) → Fin (r * v₁) := fun x =>
      ⟨(x.val / v₂) * v₁ + (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).val, by
        have hq : x.val / v₂ < r := Nat.div_lt_of_lt_mul (by linarith [x.isLt])
        have hr := (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).isLt
        nlinarith⟩
    have hdiv_m : ∀ x : Fin (r * v₂), (mapV x).val / v₁ = x.val / v₂ := fun x => by
      dsimp only [mapV]
      have hr := (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).isLt
      rw [mul_comm (x.val / v₂) v₁, Nat.mul_add_div hv₁, Nat.div_eq_of_lt hr, add_zero]
    have hmod_m : ∀ x : Fin (r * v₂), (mapV x).val % v₁ = (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).val := fun x => by
      dsimp only [mapV]
      have hr := (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).isLt
      rw [mul_comm (x.val / v₂) v₁, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    have hmap_inj : Function.Injective mapV := fun x y hxy => by
      have hd : x.val / v₂ = y.val / v₂ := by rw [← hdiv_m x, ← hdiv_m y, hxy]
      have hm : (eqv ⟨x.val % v₂, Nat.mod_lt _ hv₂⟩).val = (eqv ⟨y.val % v₂, Nat.mod_lt _ hv₂⟩).val := by
        rw [← hmod_m x, ← hmod_m y, hxy]
      have hr : x.val % v₂ = y.val % v₂ := congrArg Fin.val (eqv.injective (Fin.ext hm))
      exact Fin.ext (by
        have e1 := Nat.div_add_mod x.val v₂
        have e2 := Nat.div_add_mod y.val v₂
        rw [hd, hr] at e1; omega)
    refine ⟨⟨fun x => f (mapV x), f.injective.comp hmap_inj⟩, fun x₁ y₁ x₂ y₂ h1 h2 hc => ?_⟩
    simp only [graphDisjointCopies, dif_pos hv₂] at h1 h2
    have h1' : (graphDisjointCopies r F₁).Adj (mapV x₁) (mapV y₁) := by
      simp only [graphDisjointCopies, dif_pos hv₁]
      refine ⟨by rw [hdiv_m, hdiv_m]; exact h1.1, ?_⟩
      have hm1 : (⟨(mapV x₁).val % v₁, Nat.mod_lt _ hv₁⟩ : Fin v₁) = eqv ⟨x₁.val % v₂, Nat.mod_lt _ hv₂⟩ :=
        Fin.ext (hmod_m x₁)
      have hm2 : (⟨(mapV y₁).val % v₁, Nat.mod_lt _ hv₁⟩ : Fin v₁) = eqv ⟨y₁.val % v₂, Nat.mod_lt _ hv₂⟩ :=
        Fin.ext (hmod_m y₁)
      rw [hm1, hm2]; exact (hadj _ _).mp h1.2
    have h2' : (graphDisjointCopies r F₁).Adj (mapV x₂) (mapV y₂) := by
      simp only [graphDisjointCopies, dif_pos hv₁]
      refine ⟨by rw [hdiv_m, hdiv_m]; exact h2.1, ?_⟩
      have hm1 : (⟨(mapV x₂).val % v₁, Nat.mod_lt _ hv₁⟩ : Fin v₁) = eqv ⟨x₂.val % v₂, Nat.mod_lt _ hv₂⟩ :=
        Fin.ext (hmod_m x₂)
      have hm2 : (⟨(mapV y₂).val % v₁, Nat.mod_lt _ hv₁⟩ : Fin v₁) = eqv ⟨y₂.val % v₂, Nat.mod_lt _ hv₂⟩ :=
        Fin.ext (hmod_m y₂)
      rw [hm1, hm2]; exact (hadj _ _).mp h2.2
    have hs := hrain h1' h2' hc
    rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
    · rw [hmap_inj a, hmap_inj b]
    · rw [hmap_inj a, hmap_inj b, Sym2.eq_swap]
  · have hv2_0 : v₂ = 0 := by omega
    subst hv2_0
    exact ⟨⟨fun x => Fin.elim0 (by simpa using x), fun x => Fin.elim0 (by simpa using x)⟩,
      fun x => Fin.elim0 (by simpa using x)⟩

private lemma critical_vertex_H0_lb {n m t v χ₁ p g Δ₀ : ℕ}
    (c : BalancedColoring n m t) (C0 : Finset (Fin m))
    (F₁ : SimpleGraph (Fin v)) [DecidableRel F₁.Adj]
    (a : Fin χ₁ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ₁,
      (∀ i j : Fin v, F₁.Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin χ₁, (Finset.univ.filter fun i : Fin v => col i = c').card = a c')
    (hsum_a : ∑ i : Fin χ₁, a i = v)
    (ha : ∀ i : Fin χ₁, 1 ≤ a i)
    (hn : n = m * t + 1) (hχ : 2 ≤ χ₁) (hm_pos : 0 < m) (ht_pos : 0 < t) (hp_pos : 1 ≤ p)
    (hgap_mm : (χ₁ - 1) * (m - C0.card) + Δ₀ ≤ m)
    (hp_Δ₀ : g * m ≤ p * Δ₀)
    (h4χ2 : 4 * χ₁ * χ₁ ≤ t) :
    (((χ₁ - 2).factorial * g) ^ (∏ i : Fin χ₁, a i) : ℕ) * (n : ℝ) ^ v ≤
      ((2 * (χ₁ - 1) ^ (χ₁ - 2) * p) ^ (∏ i : Fin χ₁, a i) : ℕ) *
        ((graphHoms F₁ (colorSubgraph c C0)).card : ℝ) := by
  let P_prod := ∏ i : Fin χ₁, a i
  let G0 := colorSubgraph c C0
  have hn_pos : 0 < n := by omega
  have h2χ2 : 2 * χ₁ * χ₁ ≤ t := by nlinarith
  have hcl := clique_hom_density_lb_iter c C0 hn hχ hm_pos hgap_mm h2χ2
  have hhalf : (1 / 2 : ℝ) ≤ 1 - 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ) := by
    have h1 : 4 * (χ₁ : ℝ) * (χ₁ : ℝ) ≤ (t : ℝ) := by exact_mod_cast h4χ2
    have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have : 2 * (χ₁ : ℝ) * (χ₁ : ℝ) / (t : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ ht_r (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith
  have hrat : (((χ₁ - 2).factorial * g : ℕ) : ℝ) / ((2 * (χ₁ - 1) ^ (χ₁ - 2) * p : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * ((((χ₁ - 2).factorial * Δ₀ : ℕ) : ℝ) / (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ)) := by
    have hd1 : (0 : ℝ) < ((2 * (χ₁ - 1) ^ (χ₁ - 2) * p : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) _)) hp_pos
    have hd2 : (0 : ℝ) < (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (pow_pos (by omega) _) hm_pos
    have hgm : (g : ℝ) * (m : ℝ) ≤ (p : ℝ) * (Δ₀ : ℝ) := by exact_mod_cast hp_Δ₀
    rw [show (1 / 2 : ℝ) * ((((χ₁ - 2).factorial * Δ₀ : ℕ) : ℝ) / (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ)) =
        (((χ₁ - 2).factorial * Δ₀ : ℕ) : ℝ) / (2 * (((χ₁ - 1) ^ (χ₁ - 2) * m : ℕ) : ℝ)) by ring,
        div_le_div_iff₀ hd1 (by positivity)]
    push_cast
    nlinarith [show (0 : ℝ) ≤ ((χ₁ - 2).factorial : ℝ) * ((χ₁ - 1 : ℕ) : ℝ) ^ (χ₁ - 2) by positivity]
  have hstep := hrat.trans ((mul_le_mul_of_nonneg_right hhalf (by positivity)).trans hcl)
  have hpow := pow_le_pow_left₀ (by positivity) hstep P_prod
  have hdep := depMultipartite_density_ge G0 hn_pos a ha
  rw [hsum_a] at hdep
  have hdep_le : (depMultipartiteHoms G0 a).card ≤ (graphHoms F₁ G0).card := by
    rcases hpart with ⟨col, hcol_adj, hca⟩
    let eqv (i : Fin χ₁) := (Finset.univ.filter fun u : Fin v => col u = i).equivFinOfCardEq (hca i)
    let ψ : Fin v → (Σ i : Fin χ₁, Fin (a i)) := fun u =>
      ⟨col u, eqv (col u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hψ_inj : Function.Injective ψ := fun u₁ u₂ h => by
      have hc : col u₁ = col u₂ := congrArg Sigma.fst h
      have hval : (eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val =
          (eqv (col u₂) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val :=
        congrArg (fun x : Σ i : Fin χ₁, Fin (a i) => x.2.val) h
      have heq_f : ∀ (i j : Fin χ₁) (hij : i = j) (h1 : col u₁ = i) (h2 : col u₂ = j),
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv j ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).val →
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv i ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans hij.symm⟩⟩).val :=
        fun i j hij h1 h2 hv' => by subst hij; exact hv'
      have hs' : eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
          eqv (col u₁) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩⟩ :=
        Fin.ext (heq_f (col u₁) (col u₂) hc rfl rfl hval)
      exact congrArg Subtype.val ((eqv (col u₁)).injective hs')
    let ψ_eq := Equiv.ofBijective ψ
      ((Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [Fintype.card_sigma, hsum_a]⟩)
    refine Finset.card_le_card_of_injOn (fun f u => f (ψ u).1 (ψ u).2)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w huw' =>
        (Finset.mem_filter.mp hf).2 (col u) (col w) (hcol_adj u w huw') _ _⟩)
      (fun f₁ _ f₂ _ heq => by
        funext i x
        have := congrFun heq (ψ_eq.symm ⟨i, x⟩)
        have hback : ψ (ψ_eq.symm ⟨i, x⟩) = ⟨i, x⟩ := ψ_eq.apply_symm_apply ⟨i, x⟩
        change f₁ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 =
          f₂ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 at this
        rwa [hback] at this)
  have hdep_le_r : ((depMultipartiteHoms G0 a).card : ℝ) ≤ ((graphHoms F₁ G0).card : ℝ) := by
    exact_mod_cast hdep_le
  have hcomb := hpow.trans (hdep.trans (div_le_div_of_nonneg_right hdep_le_r (by positivity)))
  rw [div_pow, ← Nat.cast_pow, ← Nat.cast_pow] at hcomb
  have hDH_pos : (0 : ℝ) < (((2 * (χ₁ - 1) ^ (χ₁ - 2) * p) ^ P_prod : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) _)) hp_pos) P_prod
  rw [div_le_div_iff₀ hDH_pos (by positivity)] at hcomb
  simpa [mul_comm, P_prod, G0] using hcomb

private lemma critical_vertex_step_4_5 {n m t v e b s Q p g N_H D_H Δd A_succ H1 : ℕ}
    (hn : n = m * t + 1) (hv : 2 ≤ v) (hm_pos : 0 < m) (ht_pos : 0 < t)
    (hp_pos : 1 ≤ p) (hg_pos : 1 ≤ g) (hNH_pos : 1 ≤ N_H) (hDH_pos : 1 ≤ D_H)
    (hΔd_pos : 1 ≤ Δd) (hs_le_m : s ≤ m)
    (h20b : 20 * b ≤ t)
    (ht_Q : 40 * p * D_H * ((Q + 1) * (v + 1) * (v + 1)) ≤ t)
    (ht_V : 40 * p * D_H * ((v + 1).choose 2 + (v + 1) * (v + 1)) ≤ t)
    (hm_Q : 40 * p * D_H * (Q * (e - 1)) ≤ m)
    (hm_e : 40 * p * D_H * e.choose 2 ≤ m)
    (hΔd_r : (g : ℝ) * (m : ℝ) ≤ (p : ℝ) * (Δd : ℝ))
    (hH1_ge : (N_H : ℝ) * (n : ℝ) ^ v ≤ (D_H : ℝ) * (H1 : ℝ))
    (hnat_lb : ((Δd : ℝ) * (t : ℝ) + 1 - (b : ℝ)) * (H1 : ℝ) ≤
      (A_succ : ℝ) * ((H1 : ℝ) * (t : ℝ)) +
      (m : ℝ) * (((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) +
        (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2) +
      (((v + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v +
      (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) * (n : ℝ) ^ v +
      ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ)) :
    4 * Δd ≤ 5 * A_succ := by
  let V : ℕ := v + 1
  have hmt_le_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith
  have hnv_eq : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
  have hs_le_mr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
  have hm_r1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hg1 : (1 : ℝ) ≤ (g : ℝ) * (N_H : ℝ) := by exact_mod_cast Nat.mul_pos hg_pos hNH_pos
  have hPD_pos : (0 : ℝ) < (p : ℝ) * (D_H : ℝ) := by exact_mod_cast Nat.mul_pos hp_pos hDH_pos
  have herr0 : (b : ℝ) * (H1 : ℝ) ≤ (1 / 20 : ℝ) * (Δd : ℝ) * (t : ℝ) * (H1 : ℝ) := by
    have h20 : (20 : ℝ) * (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast h20b
    have h1d : (1 : ℝ) ≤ (Δd : ℝ) := by exact_mod_cast hΔd_pos
    have hbt : (b : ℝ) ≤ (1 / 20 : ℝ) * (Δd : ℝ) * (t : ℝ) := by
      have : (20 : ℝ) * (b : ℝ) ≤ (Δd : ℝ) * (t : ℝ) :=
        calc (20 : ℝ) * (b : ℝ) ≤ 1 * (t : ℝ) := by linarith only [h20]
          _ ≤ (Δd : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right h1d (Nat.cast_nonneg t)
      linarith only [this]
    exact mul_le_mul_of_nonneg_right hbt (Nat.cast_nonneg H1)
  have herr1a : (m : ℝ) * ((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ≤
      (1 / 20 : ℝ) * (Δd : ℝ) * (t : ℝ) * (H1 : ℝ) := by
    have hm1 : (m : ℝ) * (t : ℝ) * (n : ℝ) ^ (v - 1) ≤ (n : ℝ) ^ v := by
      rw [hnv_eq]; exact mul_le_mul_of_nonneg_right hmt_le_n (by positivity)
    have hlhs_le : (m : ℝ) * ((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ≤
        ((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ) * (m : ℝ) * (n : ℝ) ^ v := by
      have hsQ : (s : ℝ) + (Q : ℝ) ≤ ((Q : ℝ) + 1) * (m : ℝ) := by
        have hQm : (Q : ℝ) ≤ (Q : ℝ) * (m : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg Q) hm_r1
        linarith only [hs_le_mr, hQm]
      calc _ = ((s : ℝ) + (Q : ℝ)) * (v + 1 : ℝ) * (v + 1 : ℝ) * ((m : ℝ) * (t : ℝ) * (n : ℝ) ^ (v - 1)) := by ring
        _ ≤ (((Q : ℝ) + 1) * (m : ℝ)) * (v + 1 : ℝ) * (v + 1 : ℝ) * (n : ℝ) ^ v :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsQ (by positivity)) (by positivity))
              hm1 (by positivity) (by positivity)
        _ = _ := by ring
    have ht_big : 20 * (p : ℝ) * (D_H : ℝ) * (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ)) ≤ (g : ℝ) * (N_H : ℝ) * (t : ℝ) := by
      have ht1r : 40 * (p : ℝ) * (D_H : ℝ) * (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ)) ≤ (t : ℝ) := by
        exact_mod_cast ht_Q
      have hnn : 0 ≤ (p : ℝ) * (D_H : ℝ) * (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ)) := by positivity
      calc 20 * (p : ℝ) * (D_H : ℝ) * (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ))
          ≤ (t : ℝ) := by linarith only [ht1r, hnn]
        _ = 1 * (t : ℝ) := (one_mul _).symm
        _ ≤ (g : ℝ) * (N_H : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg t)
    have hstep1 : 20 * (p : ℝ) * (D_H : ℝ) *
        (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ) * (m : ℝ) * (n : ℝ) ^ v) ≤
        (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) := by
      have := mul_le_mul_of_nonneg_right ht_big
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) v))
      linarith only [this]
    have hstep2 : (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) ≤
        (p : ℝ) * (Δd : ℝ) * (t : ℝ) * ((D_H : ℝ) * (H1 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΔd_r (Nat.cast_nonneg t)) hH1_ge
        (by positivity) (by positivity)
    have h12 : 20 * ((p : ℝ) * (D_H : ℝ)) *
        ((m : ℝ) * ((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ)) ≤
        ((p : ℝ) * (D_H : ℝ)) * ((Δd : ℝ) * (t : ℝ) * (H1 : ℝ)) :=
      calc _ ≤ 20 * (p : ℝ) * (D_H : ℝ) *
              (((Q : ℝ) + 1) * (v + 1 : ℝ) * (v + 1 : ℝ) * (m : ℝ) * (n : ℝ) ^ v) := by
                have := mul_le_mul_of_nonneg_left hlhs_le (show 0 ≤ 20 * ((p : ℝ) * (D_H : ℝ)) by positivity)
                linarith only [this]
        _ ≤ (p : ℝ) * (Δd : ℝ) * (t : ℝ) * ((D_H : ℝ) * (H1 : ℝ)) := hstep1.trans hstep2
        _ = _ := by ring
    have hdiv := le_of_mul_le_mul_left (by linarith only [h12] :
      ((p : ℝ) * (D_H : ℝ)) * (20 * ((m : ℝ) * ((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ))) ≤
      ((p : ℝ) * (D_H : ℝ)) * ((Δd : ℝ) * (t : ℝ) * (H1 : ℝ))) hPD_pos
    linarith only [hdiv]
  have herr1b : (m : ℝ) * (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2 ≤
      (1 / 20 : ℝ) * (Δd : ℝ) * (t : ℝ) * (H1 : ℝ) := by
    have hm1 : (m : ℝ) * (t : ℝ) * (n : ℝ) ^ (v - 1) ≤ (n : ℝ) ^ v := by
      rw [hnv_eq]; exact mul_le_mul_of_nonneg_right hmt_le_n (by positivity)
    have hlhs_le : (m : ℝ) * (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2 ≤
        (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ) := by
      calc _ = (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * ((m : ℝ) * (t : ℝ) * (n : ℝ) ^ (v - 1)) * (t : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by positivity)) (by positivity)
    have hm_big : 20 * (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ)) ≤ (g : ℝ) * (N_H : ℝ) * (m : ℝ) := by
      have h1r : 40 * (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ)) ≤ (m : ℝ) := by exact_mod_cast hm_Q
      have hnn : 0 ≤ (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ)) := by positivity
      calc 20 * (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ))
          ≤ (m : ℝ) := by linarith only [h1r, hnn]
        _ = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ (g : ℝ) * (N_H : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg m)
    have hstep1 : 20 * (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ)) ≤
        (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) := by
      have := mul_le_mul_of_nonneg_right hm_big
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) t) (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) v))
      linarith only [this]
    have hstep2 : (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) ≤
        (p : ℝ) * (Δd : ℝ) * (t : ℝ) * ((D_H : ℝ) * (H1 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΔd_r (Nat.cast_nonneg t)) hH1_ge
        (by positivity) (by positivity)
    have h12 : ((p : ℝ) * (D_H : ℝ)) *
        (20 * ((m : ℝ) * (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2)) ≤
        ((p : ℝ) * (D_H : ℝ)) * ((Δd : ℝ) * (t : ℝ) * (H1 : ℝ)) :=
      calc _ ≤ 20 * (p : ℝ) * (D_H : ℝ) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ)) := by
                have := mul_le_mul_of_nonneg_left hlhs_le (show 0 ≤ 20 * ((p : ℝ) * (D_H : ℝ)) by positivity)
                linarith only [this]
        _ ≤ (p : ℝ) * (Δd : ℝ) * (t : ℝ) * ((D_H : ℝ) * (H1 : ℝ)) := hstep1.trans hstep2
        _ = _ := by ring
    linarith only [le_of_mul_le_mul_left h12 hPD_pos]
  have herr2 : (((v + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v +
      (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) * (n : ℝ) ^ v +
      ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ) ≤
      (1 / 20 : ℝ) * (Δd : ℝ) * (t : ℝ) * (H1 : ℝ) := by
    have ht_big : 40 * (p : ℝ) * (D_H : ℝ) * ((((v + 1).choose 2 : ℕ) : ℝ) + (v + 1 : ℝ) * (v + 1 : ℝ)) ≤
        (g : ℝ) * (N_H : ℝ) * (t : ℝ) := by
      have ht1r : 40 * (p : ℝ) * (D_H : ℝ) * ((((v + 1).choose 2 : ℕ) : ℝ) + (v + 1 : ℝ) * (v + 1 : ℝ)) ≤ (t : ℝ) := by
        exact_mod_cast ht_V
      calc _ ≤ (t : ℝ) := ht1r
        _ = 1 * (t : ℝ) := (one_mul _).symm
        _ ≤ (g : ℝ) * (N_H : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg t)
    have hm_big : 40 * (p : ℝ) * (D_H : ℝ) * ((e.choose 2 : ℕ) : ℝ) ≤ (g : ℝ) * (N_H : ℝ) * (m : ℝ) := by
      have h1r : 40 * (p : ℝ) * (D_H : ℝ) * ((e.choose 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_e
      calc _ ≤ (m : ℝ) := h1r
        _ = 1 * (m : ℝ) := (one_mul _).symm
        _ ≤ (g : ℝ) * (N_H : ℝ) * (m : ℝ) := mul_le_mul_of_nonneg_right hg1 (Nat.cast_nonneg m)
    have hs_bd : (((v + 1).choose 2 : ℕ) : ℝ) + (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) ≤
        ((((v + 1).choose 2 : ℕ) : ℝ) + (v + 1 : ℝ) * (v + 1 : ℝ)) * (m : ℝ) := by
      have h1 : (((v + 1).choose 2 : ℕ) : ℝ) ≤ (((v + 1).choose 2 : ℕ) : ℝ) * (m : ℝ) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hm_r1
      have h2 : (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) ≤ (m : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs_le_mr (by positivity)) (by positivity)
      linarith only [h1, h2]
    have hA : 40 * (p : ℝ) * (D_H : ℝ) * ((((v + 1).choose 2 : ℕ) : ℝ) + (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ)) ≤
        (g : ℝ) * (N_H : ℝ) * (m : ℝ) * (t : ℝ) :=
      calc _ ≤ 40 * (p : ℝ) * (D_H : ℝ) *
              (((((v + 1).choose 2 : ℕ) : ℝ) + (v + 1 : ℝ) * (v + 1 : ℝ)) * (m : ℝ)) :=
                mul_le_mul_of_nonneg_left hs_bd (by positivity)
        _ = (40 * (p : ℝ) * (D_H : ℝ) * ((((v + 1).choose 2 : ℕ) : ℝ) + (v + 1 : ℝ) * (v + 1 : ℝ))) * (m : ℝ) := by ring
        _ ≤ ((g : ℝ) * (N_H : ℝ) * (t : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right ht_big (Nat.cast_nonneg m)
        _ = _ := by ring
    have hB : 40 * (p : ℝ) * (D_H : ℝ) * (((e.choose 2 : ℕ) : ℝ) * (t : ℝ)) ≤
        (g : ℝ) * (N_H : ℝ) * (m : ℝ) * (t : ℝ) :=
      calc _ = (40 * (p : ℝ) * (D_H : ℝ) * ((e.choose 2 : ℕ) : ℝ)) * (t : ℝ) := by ring
        _ ≤ ((g : ℝ) * (N_H : ℝ) * (m : ℝ)) * (t : ℝ) := mul_le_mul_of_nonneg_right hm_big (Nat.cast_nonneg t)
        _ = _ := by ring
    have hstep1 : 20 * (p : ℝ) * (D_H : ℝ) *
        (((((v + 1).choose 2 : ℕ) : ℝ) + (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) +
          ((e.choose 2 : ℕ) : ℝ) * (t : ℝ)) * (n : ℝ) ^ v) ≤
        (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) := by
      have hAB := mul_le_mul_of_nonneg_right (add_le_add hA hB) (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) v)
      linarith only [hAB]
    have hstep2 : (g : ℝ) * (m : ℝ) * (t : ℝ) * ((N_H : ℝ) * (n : ℝ) ^ v) ≤
        (p : ℝ) * (Δd : ℝ) * (t : ℝ) * ((D_H : ℝ) * (H1 : ℝ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hΔd_r (Nat.cast_nonneg t)) hH1_ge
        (by positivity) (by positivity)
    have h12 : ((p : ℝ) * (D_H : ℝ)) *
        (20 * ((((v + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v +
          (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) * (n : ℝ) ^ v +
          ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ))) ≤
        ((p : ℝ) * (D_H : ℝ)) * ((Δd : ℝ) * (t : ℝ) * (H1 : ℝ)) := by
      have := hstep1.trans hstep2
      linarith only [this]
    linarith only [le_of_mul_le_mul_left h12 hPD_pos]
  have hH1t_pos : (0 : ℝ) < (H1 : ℝ) * (t : ℝ) := by
    have hH1_pos : (0 : ℝ) < (H1 : ℝ) := by
      have hpos_l : (0 : ℝ) < (N_H : ℝ) * (n : ℝ) ^ v := by
        have hn_pos : 0 < n := by omega
        positivity
      have hD_pos : (0 : ℝ) < (D_H : ℝ) := by exact_mod_cast hDH_pos
      exact (mul_pos_iff_of_pos_left hD_pos).mp (hpos_l.trans_le hH1_ge)
    exact mul_pos hH1_pos (by exact_mod_cast ht_pos)
  have h45_mul : (4 : ℝ) * (Δd : ℝ) * ((H1 : ℝ) * (t : ℝ)) ≤
      (5 : ℝ) * (A_succ : ℝ) * ((H1 : ℝ) * (t : ℝ)) := by
    have := add_le_add (add_le_add herr0 herr1a) (add_le_add herr1b herr2)
    linarith only [this, hnat_lb, Nat.cast_nonneg (α := ℝ) H1]
  have h45_r : (4 : ℝ) * (Δd : ℝ) ≤ (5 : ℝ) * (A_succ : ℝ) :=
    le_of_mul_le_mul_right h45_mul hH1t_pos
  exact_mod_cast h45_r

/-- **Master Iterated Critical-Vertex Packing Limit (Tier A, pure-kernel Lean 4.33.1):**
For every finite graph `F` on `Fin (v + 1)` (`v ≥ 2, e ≥ 3`) with edge `u₀ w₀`
(`b = |N_F(w₀) \ {u₀}| ≥ 1`) such that `F - w₀` is properly `χ₁`-colorable
(`χ₁ ≥ 2, χ₁ - 1 ≤ b`) with nonempty parts, and every rational `p / q > b`,
there exists `r₀` such that for all `r ≥ r₀` and all `m` with `p * e * r ≤ q * m`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m` holds! -/
theorem critical_vertex_iterated_packing_limit {v χ₁ : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (a : Fin χ₁ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ₁,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin χ₁, (Finset.univ.filter fun i : Fin v => col i = c').card = a c')
    (hv : 2 ≤ v) (he : 3 ≤ F.edgeFinset.card) (hχ : 2 ≤ χ₁)
    (hχb : χ₁ - 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (hb : 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (ha : ∀ i : Fin χ₁, 1 ≤ a i)
    (p q : ℕ) (hq : 0 < q) (hpq : ((F.neighborFinset w₀).erase u₀).card * q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * F.edgeFinset.card * r ≤ q * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m := by
  let V := v + 1
  let e := F.edgeFinset.card
  let b := ((F.neighborFinset w₀).erase u₀).card
  let F₁ : SimpleGraph (Fin v) := F.comap w₀.succAbove
  let P_prod := ∏ i : Fin χ₁, a i
  let g := p - b * q
  have hbq_lt : b * q < p := hpq
  have hg_pos : 1 ≤ g := by omega
  have hp_pos : 1 ≤ p := by nlinarith
  have hP_pos : 1 ≤ P_prod := Finset.one_le_prod' fun i _ => ha i
  have hsum_a : ∑ i : Fin χ₁, a i = v := by
    rcases hpart with ⟨col, _, hca⟩
    calc ∑ i : Fin χ₁, a i
        = ∑ i : Fin χ₁, (Finset.univ.filter fun u : Fin v => col u = i).card :=
            Finset.sum_congr rfl fun i _ => (hca i).symm
      _ = (Finset.univ.biUnion fun i : Fin χ₁ => Finset.univ.filter fun u : Fin v => col u = i).card := by
            rw [Finset.card_biUnion]
            intro i _ j _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = v := by
            have : (Finset.univ.biUnion fun i : Fin χ₁ => Finset.univ.filter fun u : Fin v => col u = i) =
                Finset.univ := by ext u; simp
            rw [this, Finset.card_univ, Fintype.card_fin]
  rcases exists_iter_depth_crit b p q hb hq hbq_lt with ⟨L, hL⟩
  let Q := 2 * e ^ (L + 1)
  let D_H := (2 * (χ₁ - 1) ^ (χ₁ - 2) * p) ^ P_prod
  let N_H := ((χ₁ - 2).factorial * g) ^ P_prod
  have hDH_pos : 1 ≤ D_H := Nat.one_le_pow _ _
    (Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos (by omega) _)) hp_pos)
  have hNH_pos : 1 ≤ N_H := Nat.one_le_pow _ _ (Nat.mul_pos (Nat.factorial_pos _) hg_pos)
  let r₀ := 40 * p * D_H * (Q * (e - 1) + e.choose 2 + 1) + 1
  refine ⟨r₀, fun r hr m hpm => ?_⟩
  have hpm' : p * e * r ≤ q * m := hpm
  have hr_ge1 : 1 ≤ r := by omega
  have hm_ge_r : r ≤ m := by
    have : q * r ≤ q * m := by
      have h1 : q * r ≤ p * r := Nat.mul_le_mul_right r (by nlinarith)
      have h2 : p * r ≤ p * e * r := by
        calc p * r = p * 1 * r := by ring
          _ ≤ p * e * r := Nat.mul_le_mul_right r (Nat.mul_le_mul_left p (by omega))
      exact (h1.trans h2).trans hpm'
    exact Nat.le_of_mul_le_mul_left this hq
  have hm_pos : 0 < m := by omega
  let t₀ := 40 * p * D_H * ((Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁) + 20 * b + 1
  refine ⟨t₀, fun t ht c => ?_⟩
  have ht_pos : 0 < t := by omega
  let n := m * t + 1
  by_contra hno_r
  have hno_d : ¬ HasDisjointRainbowCopies c F r := fun hd =>
    hno_r (hasRainbow_disjointCopies_of_hasDisjoint c F hd)
  rcases exists_maximal_disjointCopies c F hr_ge1 hno_d with ⟨s, hs_lt, ⟨P, hP_r, hP_V, hP_C⟩, hmax⟩
  have hP : IsValidPacking c F P := ⟨hP_r, hP_V, hP_C⟩
  let H_thresh := (s * V + Q * V) * V * n ^ (V - 2) * t + Q * (e - 1) * n ^ (V - 2) * t ^ 2
  have hTh : (s * V + 2 * e ^ (L + 1) * V) * V * n ^ (V - 2) * t +
      (2 * e ^ (L + 1)) * (e - 1) * n ^ (V - 2) * t ^ 2 ≤ H_thresh := le_rfl
  have hW0_card : (unusedColors c F P).card = m - s * e := card_unusedColors_eq c F P hP
  have hbse_le_m : b * (s * e) ≤ m := by
    have : q * (b * (s * e)) ≤ q * m := by
      have h1 : b * q * (s * e) ≤ p * e * r := by
        calc b * q * (s * e) = b * q * e * s := by ring
          _ ≤ p * e * r := Nat.mul_le_mul (Nat.mul_le_mul_right e hbq_lt.le) (by omega)
      calc q * (b * (s * e)) = b * q * (s * e) := by ring
        _ ≤ p * e * r := h1
        _ ≤ q * m := hpm'
    exact Nat.le_of_mul_le_mul_left this hq
  have hse_le_m : s * e ≤ m :=
    (Nat.le_mul_of_pos_left (s * e) hb).trans hbse_le_m
  let Δ₀ := m - b * (s * e)
  have hp_Δ₀ : g * m ≤ p * Δ₀ := by
    have h1 : p * (b * (s * e)) ≤ b * q * m := by
      have h2 : p * e * s ≤ p * e * r := Nat.mul_le_mul_left _ (by omega)
      calc p * (b * (s * e)) = b * (p * e * s) := by ring
        _ ≤ b * (p * e * r) := Nat.mul_le_mul_left b h2
        _ ≤ b * (q * m) := Nat.mul_le_mul_left b hpm'
        _ = b * q * m := by ring
    have h2 : p * Δ₀ + p * (b * (s * e)) = p * m := by
      rw [← mul_add, Nat.sub_add_cancel hbse_le_m]
    have h3 : g * m + b * q * m = p * m := by
      rw [← add_mul, Nat.sub_add_cancel hbq_lt.le]
    omega
  have hΔ₀_pos : 1 ≤ Δ₀ := by
    have : 1 ≤ g * m := Nat.mul_pos hg_pos hm_pos
    by_contra h0; simp [show Δ₀ = 0 by omega] at hp_Δ₀; omega
  have hH0_lb : (N_H : ℝ) * (n : ℝ) ^ v ≤
      (D_H : ℝ) * ((graphHoms F₁ (colorSubgraph c (unusedColors c F P))).card : ℝ) := by
    have hgap_mm : (χ₁ - 1) * (m - (unusedColors c F P).card) + Δ₀ ≤ m := by
      rw [hW0_card, Nat.sub_sub_self hse_le_m]
      have h1 : (χ₁ - 1) * (s * e) ≤ b * (s * e) := Nat.mul_le_mul_right (s * e) hχb
      have h2 : b * (s * e) + Δ₀ = m := Nat.add_sub_cancel' hbse_le_m
      exact (Nat.add_le_add_right h1 Δ₀).trans_eq h2
    have h4χ2 : 4 * χ₁ * χ₁ ≤ t := by
      have h1 : 1 ≤ 40 * p * D_H := Nat.mul_pos (Nat.mul_pos (by decide) hp_pos) hDH_pos
      have h2 : 4 * P_prod * χ₁ * χ₁ ≤ t₀ := by
        calc 4 * P_prod * χ₁ * χ₁
            ≤ (Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁ := Nat.le_add_left _ _
          _ = 1 * ((Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁) := (one_mul _).symm
          _ ≤ 40 * p * D_H * ((Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁) :=
              Nat.mul_le_mul_right _ h1
          _ ≤ t₀ := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      have h3 : 4 * χ₁ * χ₁ ≤ 4 * P_prod * χ₁ * χ₁ :=
        calc 4 * χ₁ * χ₁ = 4 * 1 * χ₁ * χ₁ := by ring
          _ ≤ 4 * P_prod * χ₁ * χ₁ :=
              Nat.mul_le_mul_right χ₁ (Nat.mul_le_mul_right χ₁ (Nat.mul_le_mul_left 4 hP_pos))
      exact (h3.trans h2).trans ht
    exact critical_vertex_H0_lb c (unusedColors c F P) F₁ a hpart hsum_a ha rfl hχ hm_pos ht_pos
      hp_pos hgap_mm hp_Δ₀ h4χ2
  let Δ (d : ℕ) : ℕ := b * (augStep c hm_pos F u₀ w₀ P H_thresh d).2.2.card - (b - 1) * m
  have hΔ_eq0 : Δ 0 = Δ₀ := by
    change b * (unusedColors c F P).card - (b - 1) * m = m - b * (s * e)
    rw [hW0_card]
    have h1 : b * (m - s * e) = b * m - b * (s * e) := Nat.mul_sub_left_distrib b m (s * e)
    have h2 : (b - 1) * m + m = b * m := by
      calc (b - 1) * m + m = ((b - 1) + 1) * m := by ring
        _ = b * m := by rw [Nat.sub_add_cancel hb]
    omega
  have ht_Q : 40 * p * D_H * ((Q + 1) * V * V) ≤ t := by
    have hinner : (Q + 1) * V * V ≤ (Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁ := by
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
    exact (Nat.mul_le_mul_left _ hinner).trans ((Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans ht)
  have ht_V : 40 * p * D_H * (V.choose 2 + V * V) ≤ t := by
    have hVV : V * V ≤ (Q + 1) * V * V :=
      calc V * V = 1 * V * V := by ring
        _ ≤ (Q + 1) * V * V := Nat.mul_le_mul_right V (Nat.mul_le_mul_right V (Nat.succ_pos Q))
    have hinner : V.choose 2 + V * V ≤ (Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁ := by
      calc V.choose 2 + V * V = V * V + V.choose 2 := Nat.add_comm _ _
        _ ≤ (Q + 1) * V * V + V.choose 2 := Nat.add_le_add_right hVV _
        _ ≤ (Q + 1) * V * V + V.choose 2 + b + 4 * P_prod * χ₁ * χ₁ :=
            Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ hinner).trans ((Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans ht)
  have hm_Q : 40 * p * D_H * (Q * (e - 1)) ≤ m := by
    have hinner : Q * (e - 1) ≤ Q * (e - 1) + e.choose 2 + 1 :=
      Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ hinner).trans ((Nat.le_add_right _ _).trans (hr.trans hm_ge_r))
  have hm_e : 40 * p * D_H * e.choose 2 ≤ m := by
    have hinner : e.choose 2 ≤ Q * (e - 1) + e.choose 2 + 1 :=
      Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
    exact (Nat.mul_le_mul_left _ hinner).trans ((Nat.le_add_right _ _).trans (hr.trans hm_ge_r))
  have hgrowth : ∀ d : ℕ, d ≤ L → 8 ^ d * Δ₀ ≤ 5 ^ d * Δ d := by
    intro d
    induction d with
    | zero => intro _; simp [hΔ_eq0]
    | succ d ih =>
      intro hdL
      have hd_ih := ih (by omega)
      set st := augStep c hm_pos F u₀ w₀ P H_thresh d
      set st' := augStep c hm_pos F u₀ w₀ P H_thresh (d + 1)
      have hWd_ge : (unusedColors c F P).card ≤ st.2.2.card :=
        Finset.card_le_card (augStep_W0_subset c hm_pos F u₀ w₀ P H_thresh hP d)
      have hWd_le : st.2.2.card ≤ m := (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
      have hΔd_ge : Δ₀ ≤ Δ d := by
        rw [← hΔ_eq0]; exact Nat.sub_le_sub_right (Nat.mul_le_mul_left b hWd_ge) _
      have hH1_ge : (N_H : ℝ) * (n : ℝ) ^ v ≤
          (D_H : ℝ) * ((graphHoms F₁ (colorSubgraph c st.2.2)).card : ℝ) :=
        hH0_lb.trans (mul_le_mul_of_nonneg_left
          (by exact_mod_cast graphHoms_colorSubgraph_mono c F₁ (augStep_W0_subset c hm_pos F u₀ w₀ P H_thresh hP d))
          (by positivity))
      let H1 := (graphHoms F₁ (colorSubgraph c st.2.2)).card
      have hstep := card_A_succ_mul_cap_ge c hm_pos F huw P H_thresh L hP hmax (by omega) hTh (by omega)
        (H1 * t) (fun a _ => card_rainCompletions_le_hom_mul_t c F u₀ w₀ huw st.2.2 a)
      have hhom_lb := card_hom_deleteEdge_ge F u₀ w₀ huw (colorSubgraph c st.2.2)
        (card_neighborFinset_colorSubgraph_iter c st.2.2)
      have hnd_eq : (n - b * (n - st.2.2.card * t)) + b = Δ d * t + 1 := by
        have h1 : n - st.2.2.card * t = (m - st.2.2.card) * t + 1 := by
          have : st.2.2.card * t + (m - st.2.2.card) * t = m * t := by
            rw [← add_mul, Nat.add_sub_cancel' hWd_le]
          omega
        have h2 : b * (m - st.2.2.card) + Δ d = m := by
          change b * (m - st.2.2.card) + (b * st.2.2.card - (b - 1) * m) = m
          have hbm_m : (b - 1) * m + m = b * m := by
            calc (b - 1) * m + m = ((b - 1) + 1) * m := by ring
              _ = b * m := by rw [Nat.sub_add_cancel hb]
          have hbm : (b - 1) * m ≤ b * st.2.2.card := by
            have h1 : b * (unusedColors c F P).card = b * m - b * (s * e) := by
              rw [hW0_card, Nat.mul_sub_left_distrib]
            have h2 : b * (unusedColors c F P).card ≤ b * st.2.2.card := Nat.mul_le_mul_left b hWd_ge
            have h3 : (b - 1) * m ≤ b * m - b * (s * e) := by omega
            exact (h3.trans_eq h1.symm).trans h2
          have hms : b * (m - st.2.2.card) + b * st.2.2.card = b * m := by
            rw [← mul_add, Nat.sub_add_cancel hWd_le]
          rw [← Nat.add_sub_assoc hbm, hms]
          exact Nat.sub_eq_of_eq_add (by linarith only [hbm_m])
        have h3 : Δ d * t + b * (m - st.2.2.card) * t = m * t := by rw [← add_mul, add_comm, h2]
        have h4 : b * (n - st.2.2.card * t) = b * (m - st.2.2.card) * t + b := by rw [h1]; ring
        have h5 : b ≤ Δ d * t :=
          (Nat.le_trans (by omega : b ≤ 20 * b) (by omega : 20 * b ≤ t)).trans
            (Nat.le_mul_of_pos_left t (hΔ₀_pos.trans hΔd_ge))
        rw [h4]
        change (m * t + 1 - (b * (m - st.2.2.card) * t + b)) + b = Δ d * t + 1
        omega
      have hΔd_r : (g : ℝ) * (m : ℝ) ≤ (p : ℝ) * (Δ d : ℝ) := by
        exact_mod_cast (hp_Δ₀.trans (Nat.mul_le_mul_left p hΔd_ge))
      have hnat_lb_r : ((Δ d : ℝ) * (t : ℝ) + 1 - (b : ℝ)) * (H1 : ℝ) ≤
          (st'.1.card : ℝ) * ((H1 : ℝ) * (t : ℝ)) +
          (m : ℝ) * (((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) +
            (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2) +
          (((v + 1).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v +
          (s : ℝ) * (v + 1 : ℝ) * (v + 1 : ℝ) * (n : ℝ) ^ v +
          ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ v * (t : ℝ) := by
        have h1_nat : (n - b * (n - st.2.2.card * t)) * H1 ≤
            st'.1.card * (H1 * t) + m * H_thresh +
            (V.choose 2 + s * V * V) * n ^ (V - 1) +
            e.choose 2 * n ^ (V - 1) * t := hhom_lb.trans hstep
        have h1 : (((n - b * (n - st.2.2.card * t) : ℕ) : ℝ)) * (H1 : ℝ) ≤
            (st'.1.card : ℝ) * ((H1 : ℝ) * (t : ℝ)) + (m : ℝ) * (H_thresh : ℝ) +
            (((V.choose 2 : ℕ) : ℝ) + (s : ℝ) * (V : ℝ) * (V : ℝ)) * (n : ℝ) ^ (V - 1) +
            ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (V - 1) * (t : ℝ) := by
          have hc : (((n - b * (n - st.2.2.card * t)) * H1 : ℕ) : ℝ) ≤
              (((st'.1.card * (H1 * t) + m * H_thresh +
                (V.choose 2 + s * V * V) * n ^ (V - 1) +
                e.choose 2 * n ^ (V - 1) * t : ℕ) : ℝ)) := Nat.cast_le.mpr h1_nat
          push_cast at hc
          linarith only [hc]
        have hnd_r : (((n - b * (n - st.2.2.card * t) : ℕ) : ℝ)) + (b : ℝ) = (Δ d : ℝ) * (t : ℝ) + 1 := by
          have hc : (((n - b * (n - st.2.2.card * t)) + b : ℕ) : ℝ) = (((Δ d * t + 1 : ℕ) : ℝ)) :=
            congrArg (Nat.cast (R := ℝ)) hnd_eq
          push_cast at hc
          exact hc
        have hcoef : (Δ d : ℝ) * (t : ℝ) + 1 - (b : ℝ) =
            (((n - b * (n - st.2.2.card * t) : ℕ) : ℝ)) := by linarith only [hnd_r]
        have hV_eq : V - 1 = v := rfl
        have hV2_eq : V - 2 = v - 1 := rfl
        have hH_r : (H_thresh : ℝ) =
            ((s : ℝ) * (v + 1 : ℝ) + (Q : ℝ) * (v + 1 : ℝ)) * (v + 1 : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) +
            (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ (v - 1) * (t : ℝ) ^ 2 := by
          dsimp only [H_thresh]; rw [hV2_eq]; dsimp only [V]; push_cast; ring
        rw [hH_r, hV_eq] at h1
        have hVr : (V : ℝ) = (v + 1 : ℝ) := by dsimp only [V]; push_cast; ring
        rw [hVr] at h1
        rw [hcoef]
        linarith only [h1]
      have h45 : 4 * Δ d ≤ 5 * st'.1.card :=
        critical_vertex_step_4_5 rfl hv hm_pos ht_pos hp_pos hg_pos hNH_pos hDH_pos
          (hΔ₀_pos.trans hΔd_ge) (by omega) (by omega) ht_Q ht_V hm_Q hm_e hΔd_r hH1_ge hnat_lb_r
      have hΔ_succ_ge : 2 * st'.1.card ≤ Δ (d + 1) := by
        have hW' := card_augStep_W_eq c hm_pos F u₀ w₀ P H_thresh hP (d + 1)
        change 2 * st'.1.card ≤ b * st'.2.2.card - (b - 1) * m
        rw [hW', hW0_card]
        have hbm : (b - 1) * m ≤ b * (m - s * e) := by
          have h1 : b * (m - s * e) = b * m - b * (s * e) := Nat.mul_sub_left_distrib b m (s * e)
          have h2 : (b - 1) * m + m = b * m := by
            calc (b - 1) * m + m = ((b - 1) + 1) * m := by ring
              _ = b * m := by rw [Nat.sub_add_cancel hb]
          omega
        have hbe : 2 ≤ b * (e - 1) :=
          calc 2 = 1 * 2 := rfl
            _ ≤ b * (e - 1) := Nat.mul_le_mul hb (by omega : 2 ≤ e - 1)
        calc 2 * st'.1.card ≤ b * (e - 1) * st'.1.card := Nat.mul_le_mul_right _ hbe
          _ = b * ((e - 1) * st'.1.card) := mul_assoc _ _ _
          _ ≤ b * (m - s * e) - (b - 1) * m + b * ((e - 1) * st'.1.card) := Nat.le_add_left _ _
          _ = b * (m - s * e + (e - 1) * st'.1.card) - (b - 1) * m := by
              rw [mul_add, Nat.sub_add_comm hbm]
      calc 8 ^ (d + 1) * Δ₀ = 8 * (8 ^ d * Δ₀) := by rw [pow_succ']; ring
        _ ≤ 8 * (5 ^ d * Δ d) := Nat.mul_le_mul_left 8 hd_ih
        _ = 5 ^ d * (2 * (4 * Δ d)) := by ring
        _ ≤ 5 ^ d * (2 * (5 * st'.1.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 h45)
        _ = 5 ^ (d + 1) * (2 * st'.1.card) := by rw [pow_succ']; ring
        _ ≤ 5 ^ (d + 1) * Δ (d + 1) := Nat.mul_le_mul_left _ hΔ_succ_ge
  have hfinal := hgrowth L le_rfl
  have hΔL_le : Δ L ≤ m := by
    have hW_le : (augStep c hm_pos F u₀ w₀ P H_thresh L).2.2.card ≤ m :=
      (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
    have h1 : b * (augStep c hm_pos F u₀ w₀ P H_thresh L).2.2.card ≤ b * m :=
      Nat.mul_le_mul_left b hW_le
    have h2 : (b - 1) * m + m = b * m := by
      calc (b - 1) * m + m = ((b - 1) + 1) * m := by ring
        _ = b * m := by rw [Nat.sub_add_cancel hb]
    dsimp only [Δ]; omega
  have hΔL_bm : Δ L ≤ b * m := hΔL_le.trans (Nat.le_mul_of_pos_left m hb)
  have hcontra1 : 8 ^ L * (g * m) ≤ p * (5 ^ L * (b * m)) := by
    calc 8 ^ L * (g * m) ≤ 8 ^ L * (p * Δ₀) := Nat.mul_le_mul_left _ hp_Δ₀
      _ = p * (8 ^ L * Δ₀) := by ring
      _ ≤ p * (5 ^ L * Δ L) := Nat.mul_le_mul_left p hfinal
      _ ≤ p * (5 ^ L * (b * m)) := Nat.mul_le_mul_left p (Nat.mul_le_mul_left _ hΔL_bm)
  have hcontra2 : p * (5 ^ L * (b * m)) < 8 ^ L * (g * m) := by
    have h1 : p * (5 ^ L * (b * m)) = b * p * 5 ^ L * m := by ring
    have h2 : 8 ^ L * (g * m) = 8 ^ L * (p - b * q) * m := by dsimp only [g]; ring
    rw [h1, h2]
    exact Nat.mul_lt_mul_of_pos_right hL hm_pos
  omega

/-- Direct `FormalConjectures` bridge for `critical_vertex_iterated_packing_limit`. -/
theorem fc_hasRainbow_r_critical_vertex_iterated {v χ₁ : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (u₀ w₀ : Fin (v + 1)) (huw : F.Adj u₀ w₀)
    (a : Fin χ₁ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ₁,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin χ₁, (Finset.univ.filter fun i : Fin v => col i = c').card = a c')
    (hv : 2 ≤ v) (he : 3 ≤ F.edgeFinset.card) (hχ : 2 ≤ χ₁)
    (hχb : χ₁ - 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (hb : 1 ≤ ((F.neighborFinset w₀).erase u₀).card)
    (ha : ∀ i : Fin χ₁, 1 ≤ a i)
    (p q : ℕ) (hq : 0 < q) (hpq : ((F.neighborFinset w₀).erase u₀).card * q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * F.edgeFinset.card * r ≤ q * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r F).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases critical_vertex_iterated_packing_limit F u₀ w₀ huw a hpart hv he hχ hχb hb ha p q hq hpq
    with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hpm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hpm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hr1 : 1 ≤ r := (le_max_right r₀ 1).trans hr
    have hp1 : 1 ≤ p := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hpq)
    have hpos : 0 < p * F.edgeFinset.card * r :=
      Nat.mul_pos (Nat.mul_pos hp1 (by omega)) hr1
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hpm
      exact absurd (hpos.trans_le hpm) (Nat.lt_irrefl 0)
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Exact Slope-1 Packing Law for ALL Degree-2-Bipartitizable Graphs (Tier A):**
Every graph `F` on `Fin (v + 1)` (`v ≥ 2, e ≥ 3`) having a degree-2 vertex `w₀` such that
`F - w₀` is bipartite with nonempty color classes satisfies `lim_{r → ∞} m₀(r F) / (e r) = 1`! -/
theorem deg2_bipartitizable_packing_ratio_limit_one {v : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (w₀ : Fin (v + 1)) (hdeg : (F.neighborFinset w₀).card = 2)
    (hbip : ∃ col : Fin v → Fin 2,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      (∃ i : Fin v, col i = 0) ∧ (∃ i : Fin v, col i = 1))
    (hv : 2 ≤ v) (he : 3 ≤ F.edgeFinset.card)
    (p q : ℕ) (hq : 0 < q) (hpq : q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * F.edgeFinset.card * r ≤ q * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m := by
  rcases Finset.card_pos.mp (by omega : 0 < (F.neighborFinset w₀).card) with ⟨u₀, hu₀⟩
  have huw : F.Adj u₀ w₀ := ((SimpleGraph.mem_neighborFinset _ _ _).mp hu₀).symm
  have hb_eq : ((F.neighborFinset w₀).erase u₀).card = 1 := by
    rw [Finset.card_erase_of_mem hu₀, hdeg]
  rcases hbip with ⟨col, hcol_adj, ⟨i0, hi0⟩, ⟨i1, hi1⟩⟩
  let a : Fin 2 → ℕ := fun c' => (Finset.univ.filter fun i : Fin v => col i = c').card
  have ha : ∀ i : Fin 2, 1 ≤ a i := fun c' => by
    fin_cases c'
    · exact Finset.card_pos.mpr ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    · exact Finset.card_pos.mpr ⟨i1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩⟩
  exact critical_vertex_iterated_packing_limit F u₀ w₀ huw a ⟨col, hcol_adj, fun _ => rfl⟩
    hv he (by decide) (by omega) (by omega) ha p q hq (by rw [hb_eq, one_mul]; exact hpq)

/-- Direct `FormalConjectures` bridge for `deg2_bipartitizable_packing_ratio_limit_one`. -/
theorem fc_hasRainbow_r_deg2_bipartitizable_limit_one {v : ℕ}
    (F : SimpleGraph (Fin (v + 1))) [DecidableRel F.Adj]
    (w₀ : Fin (v + 1)) (hdeg : (F.neighborFinset w₀).card = 2)
    (hbip : ∃ col : Fin v → Fin 2,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      (∃ i : Fin v, col i = 0) ∧ (∃ i : Fin v, col i = 1))
    (hv : 2 ≤ v) (he : 3 ≤ F.edgeFinset.card)
    (p q : ℕ) (hq : 0 < q) (hpq : q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * F.edgeFinset.card * r ≤ q * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r F).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases deg2_bipartitizable_packing_ratio_limit_one F w₀ hdeg hbip hv he p q hq hpq with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hpm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hpm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hr1 : 1 ≤ r := (le_max_right r₀ 1).trans hr
    have hpos : 0 < p * F.edgeFinset.card * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hr1
    exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at hpm
      exact absurd (hpos.trans_le hpm) (Nat.lt_irrefl 0)
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **First Exact Slope-1 Packing Law for Non-Bipartite Graphs — ALL Cycles `r C_k` (`k ≥ 3`):**
For every `k ≥ 3` (odd AND even) and every rational `p / q > 1`:
`∃ r₀, ∀ r ≥ r₀, ∀ m, p * k * r ≤ q * m → HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphCycle k)) m`! -/
theorem cycle_packing_ratio_limit_one {k : ℕ} (hk : 3 ≤ k)
    (p q : ℕ) (hq : 0 < q) (hpq : q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * k * r ≤ q * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphCycle k)) m := by
  let v := k - 1
  have hv_eq : v + 1 = k := by omega
  let eqv : Fin k ≃ Fin (v + 1) := finCongr hv_eq.symm
  let F : SimpleGraph (Fin (v + 1)) := (graphCycle k).comap eqv.symm
  have hF_edges : F.edgeFinset.card = k := by
    have hbij : F.edgeFinset.card = (graphCycle k).edgeFinset.card :=
      Finset.card_bij (fun e _ => e.map eqv.symm)
        (fun e he => by
          refine Sym2.ind (fun x y => ?_) e he
          intro hxy; simpa [Sym2.map_mk, SimpleGraph.mem_edgeFinset, F] using hxy)
        (fun e₁ _ e₂ _ h => Sym2.map.injective eqv.symm.injective h)
        (fun e he => by
          refine ⟨e.map eqv, ?_, by simp [Sym2.map_map]⟩
          refine Sym2.ind (fun x y => ?_) e he
          intro hxy; exact SimpleGraph.mem_edgeFinset.mpr (by
            have : (graphCycle k).Adj x y := SimpleGraph.mem_edgeFinset.mp hxy
            change (graphCycle k).Adj (eqv.symm (eqv x)) (eqv.symm (eqv y))
            simpa using this))
    rw [hbij, card_edgeFinset_graphCycle hk]
  let w₀ : Fin (v + 1) := ⟨0, by omega⟩
  have hdeg : (F.neighborFinset w₀).card = 2 := by
    have hset : F.neighborFinset w₀ = {⟨1, by omega⟩, ⟨k - 1, by omega⟩} := by
      ext x; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases hx with ⟨hne, hor⟩
        have hnv : x.val ≠ 0 := fun h => hne (Fin.ext h.symm)
        rcases hor with h1 | h2
        · left; apply Fin.ext; dsimp [eqv, w₀] at h1 ⊢
          rw [Nat.mod_eq_of_lt (by omega : 1 < k)] at h1; omega
        · right; apply Fin.ext; dsimp [eqv, w₀] at h2 ⊢
          by_cases hx1 : x.val + 1 = k
          · omega
          · exfalso; rw [Nat.mod_eq_of_lt (by have := x.isLt; omega)] at h2; omega
      · rintro (rfl | rfl)
        · exact ⟨by intro h; have := congrArg Fin.val (eqv.symm.injective h); simp [w₀] at this,
            Or.inl (by dsimp [eqv, w₀]; rw [Nat.mod_eq_of_lt (by omega : 1 < k)])⟩
        · exact ⟨by intro h; have := congrArg Fin.val (eqv.symm.injective h); simp [w₀] at this; omega,
            Or.inr (by dsimp [eqv, w₀]; rw [show k - 1 + 1 = k by omega, Nat.mod_self])⟩
    rw [hset, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this; omega)]
  have hbip : ∃ col : Fin v → Fin 2,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      (∃ i : Fin v, col i = 0) ∧ (∃ i : Fin v, col i = 1) := by
    refine ⟨fun i => ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_,
      ⟨⟨0, by omega⟩, by simp⟩, ⟨⟨1, by omega⟩, by simp⟩⟩
    intro i j hij
    have hsucc : ∀ x : Fin v, (w₀.succAbove x).val = x.val + 1 := fun x => by
      simp [Fin.succAbove, w₀]
    rcases hij with ⟨_, hor⟩
    have hi := hsucc i; have hj := hsucc j
    have hi_lt : i.val < k - 1 := by omega
    have hj_lt : j.val < k - 1 := by omega
    intro hmod
    have hmv : i.val % 2 = j.val % 2 := congrArg Fin.val hmod
    rcases hor with h1 | h2
    · change ((w₀.succAbove i).val + 1) % k = (w₀.succAbove j).val at h1
      rw [hi, hj] at h1
      by_cases hlt : i.val + 2 < k
      · rw [Nat.mod_eq_of_lt hlt] at h1; omega
      · have : i.val + 2 = k := by omega
        rw [this, Nat.mod_self] at h1; omega
    · change ((w₀.succAbove j).val + 1) % k = (w₀.succAbove i).val at h2
      rw [hi, hj] at h2
      by_cases hlt : j.val + 2 < k
      · rw [Nat.mod_eq_of_lt hlt] at h2; omega
      · have : j.val + 2 = k := by omega
        rw [this, Nat.mod_self] at h2; omega
  rcases deg2_bipartitizable_packing_ratio_limit_one F w₀ hdeg hbip (by omega) (by rw [hF_edges]; exact hk)
      p q hq hpq with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hpm => ?_⟩
  rcases hr₀ r hr m (by rw [hF_edges]; exact hpm) with ⟨t₀, ht₀⟩
  exact ⟨t₀, fun t ht c => hasRainbow_disjointCopies_of_equiv c eqv (fun _ _ => by simp [F]) (ht₀ t ht c)⟩

/-- Direct `FormalConjectures` bridge for `cycle_packing_ratio_limit_one`. -/
theorem fc_hasRainbow_r_Ck_ratio_limit_one {k : ℕ} (hk : 3 ≤ k)
    (p q : ℕ) (hq : 0 < q) (hpq : q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * k * r ≤ q * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphCycle k)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases cycle_packing_ratio_limit_one hk p q hq hpq with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hpm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hpm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have : 1 ≤ p * k * r := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    by_contra h0; simp [show m = 0 by omega] at hpm; omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Exact Turán-Minus-1 Packing Slope `(k - 2) C(k, 2)` for ALL Cliques `r K_k` (`k ≥ 3`):**
For every `k ≥ 3` and every rational `p / q > k - 2`:
`∃ r₀, ∀ r ≥ r₀, ∀ m, p * C(k, 2) * r ≤ q * m → HasBalancedRainbowPropertyAt (graphDisjointCopies r K_k) m`! -/
theorem clique_packing_turan_slope_limit {k : ℕ} (hk : 3 ≤ k)
    (p q : ℕ) (hq : 0 < q) (hpq : (k - 2) * q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * k.choose 2 * r ≤ q * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  let v := k - 1
  have hv_eq : v + 1 = k := by omega
  let eqv : Fin k ≃ Fin (v + 1) := finCongr hv_eq.symm
  let F : SimpleGraph (Fin (v + 1)) := ⊤
  have hF_edges : F.edgeFinset.card = k.choose 2 := by
    change (⊤ : SimpleGraph (Fin (v + 1))).edgeFinset.card = k.choose 2
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin, hv_eq]
  let w₀ : Fin (v + 1) := ⟨0, by omega⟩
  let u₀ : Fin (v + 1) := ⟨1, by omega⟩
  have huw : F.Adj u₀ w₀ := by intro h; have := congrArg Fin.val h; simp [u₀, w₀] at this
  have hb_eq : ((F.neighborFinset w₀).erase u₀).card = k - 2 := by
    have hu_in : u₀ ∈ F.neighborFinset w₀ := (SimpleGraph.mem_neighborFinset _ _ _).mpr huw.symm
    have hdeg : (F.neighborFinset w₀).card = k - 1 := by
      have hset : F.neighborFinset w₀ = Finset.univ.erase w₀ := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, Finset.mem_erase,
          Finset.mem_univ, and_true, F, ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.card_erase_of_mem hu_in, hdeg]; omega
  have hpart : ∃ col : Fin v → Fin v,
      (∀ i j : Fin v, (F.comap w₀.succAbove).Adj i j → col i ≠ col j) ∧
      ∀ c' : Fin v, (Finset.univ.filter fun i : Fin v => col i = c').card = 1 :=
    ⟨id, fun i j hij => fun h => hij (congrArg w₀.succAbove h),
      fun c' => by
        change (Finset.univ.filter fun i : Fin v => i = c').card = 1
        rw [Finset.filter_eq', if_pos (Finset.mem_univ c'), Finset.card_singleton]⟩
  have he3 : 3 ≤ F.edgeFinset.card := by
    rw [hF_edges]
    exact (by decide : (3 : ℕ).choose 2 = 3) ▸ Nat.choose_le_choose 2 hk
  rcases critical_vertex_iterated_packing_limit F u₀ w₀ huw (fun _ => 1) hpart
      (by omega) he3 (by omega) (by omega) (by omega) (fun _ => le_rfl) p q hq (by rw [hb_eq]; exact hpq)
    with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hpm => ?_⟩
  rcases hr₀ r hr m (by rw [hF_edges]; exact hpm) with ⟨t₀, ht₀⟩
  exact ⟨t₀, fun t ht c => hasRainbow_disjointCopies_of_equiv c eqv (fun x y => by
    change x ≠ y ↔ eqv x ≠ eqv y; exact ⟨eqv.injective.ne, fun h he => h (by rw [he])⟩) (ht₀ t ht c)⟩

/-- Direct `FormalConjectures` bridge for `clique_packing_turan_slope_limit`. -/
theorem fc_hasRainbow_r_Kk_turan_slope_limit {k : ℕ} (hk : 3 ≤ k)
    (p q : ℕ) (hq : 0 < q) (hpq : (k - 2) * q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, p * k.choose 2 * r ≤ q * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases clique_packing_turan_slope_limit hk p q hq hpq with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hpm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hpm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have hch : 3 ≤ k.choose 2 := (by decide : (3 : ℕ).choose 2 = 3) ▸ Nat.choose_le_choose 2 hk
    have : 1 ≤ p * k.choose 2 * r := Nat.mul_pos (Nat.mul_pos (by nlinarith) (by omega)) (by omega)
    by_contra h0; simp [show m = 0 by omega] at hpm; omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-! ### 3. Superlinear `K_{2, b}`-Deletion Iterated Packing (`r K_4^-` at `5.455 r`, `r B_3` at `8.75 r`) -/

private lemma card_edgeFinset_graphBook (b : ℕ) : (graphBook b).edgeFinset.card = 2 * b + 1 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (graphBook b)
  have hd0 : ∀ u : Fin (2 + b), u.val < 2 → (graphBook b).degree u = b + 1 := fun u hu => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show (graphBook b).neighborFinset u = Finset.univ.erase u by
          ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_erase]
          exact ⟨fun ⟨hn, _⟩ => ⟨hn.symm, Finset.mem_univ _⟩,
                 fun ⟨hn, _⟩ => ⟨hn.symm, Or.inl hu⟩⟩,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  have hd1 : ∀ u : Fin (2 + b), ¬ u.val < 2 → (graphBook b).degree u = 2 := fun u hu => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree,
        show (graphBook b).neighborFinset u = {⟨0, by omega⟩, ⟨1, by omega⟩} by
          ext v; rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨_, h1 | h2⟩
            · exact (hu h1).elim
            · have : v.val = 0 ∨ v.val = 1 := by omega
              rcases this with h | h <;> [left; right] <;> exact Fin.ext h
          · rintro (rfl | rfl)
            · exact ⟨fun h => hu (by rw [h]; simp), Or.inr (by simp)⟩
            · exact ⟨fun h => hu (by rw [h]; simp), Or.inr (by simp)⟩,
        Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  have hsp := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (2 + b) => u.val < 2)
    (fun u => (graphBook b).degree u)).symm
  have hc0 : (Finset.univ.filter fun u : Fin (2 + b) => u.val < 2).card = 2 := by
    have : Finset.univ.filter (fun u : Fin (2 + b) => u.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
      ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hu; have : u.val = 0 ∨ u.val = 1 := by omega
        rcases this with h | h <;> [left; right] <;> exact Fin.ext h
      · rintro (rfl | rfl) <;> simp
    rw [this, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
  have hc1 : (Finset.univ.filter fun u : Fin (2 + b) => ¬ u.val < 2).card = b := by
    have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 + b))))
      (p := fun u => u.val < 2)
    rw [Finset.card_univ, Fintype.card_fin, hc0] at hadd; omega
  rw [hsp, Finset.sum_congr rfl fun u hu => hd0 u (Finset.mem_filter.mp hu).2,
      Finset.sum_congr rfl fun u hu => hd1 u (Finset.mem_filter.mp hu).2,
      Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, hc0, hc1] at hsum
  omega

private lemma card_rainCompletions_book_le {n m t b : ℕ} (c : BalancedColoring n m t)
    (W_set : Finset (Fin m)) (a : Fin m) :
    (RainCompletions c (graphBook b) ⟨0, by omega⟩ ⟨1, by omega⟩ W_set a).card ≤
      n * t * (W_set.card * t) ^ b := by
  let u₀ : Fin (2 + b) := ⟨0, by omega⟩
  let w₀ : Fin (2 + b) := ⟨1, by omega⟩
  let G := colorSubgraph c W_set
  let T := ((Finset.univ : Finset (Fin n)).sigma fun x => c.colorNeighbors x a).sigma fun p =>
    Fintype.piFinset fun _ : Fin b => G.neighborFinset p.1
  have hT_card : T.card = n * t * (W_set.card * t) ^ b := by
    rw [Finset.card_sigma]
    have h1 : ∀ p : (x : Fin n) × Fin n, (Fintype.piFinset fun _ : Fin b => G.neighborFinset p.1).card =
        (W_set.card * t) ^ b := fun p => by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          card_neighborFinset_colorSubgraph_iter c W_set]
    rw [Finset.sum_congr rfl fun p _ => h1 p, Finset.sum_const, smul_eq_mul, Finset.card_sigma]
    simp [c.card_colorNeighbors]
  rw [← hT_card]
  refine Finset.card_le_card_of_injOn
    (fun f => ⟨⟨f u₀, f w₀⟩, fun i : Fin b => f ⟨2 + i.val, by omega⟩⟩)
    (fun f hf => by
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, ha_col, hW, _⟩
      have hne01 : u₀ ≠ w₀ := by intro h; have := congrArg Fin.val h; simp [u₀, w₀] at this
      refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        c.mem_colorNeighbors.mpr ⟨hinj.ne hne01.symm, ha_col⟩⟩, ?_⟩
      change (fun i : Fin b => f ⟨2 + i.val, by omega⟩) ∈ Fintype.piFinset _
      rw [Fintype.mem_piFinset]
      intro i
      rw [SimpleGraph.mem_neighborFinset]
      have hne : u₀ ≠ ⟨2 + i.val, by omega⟩ := by intro h; have := congrArg Fin.val h; simp [u₀] at this; omega
      have hadj_d : (deleteEdge (graphBook b) u₀ w₀).Adj u₀ ⟨2 + i.val, by omega⟩ :=
        ⟨⟨hne, Or.inl (by simp [u₀])⟩, fun heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
          · have := congrArg Fin.val h2; simp [w₀] at this; omega
          · have := congrArg Fin.val h1; simp [u₀, w₀] at this⟩
      exact ⟨hinj.ne hne, hW _ _ hadj_d⟩)
    (fun f₁ _ f₂ _ heq => by
      have h1 : (⟨f₁ u₀, f₁ w₀⟩ : (x : Fin n) × Fin n) = ⟨f₂ u₀, f₂ w₀⟩ := congrArg Sigma.fst heq
      have h2 : (fun i : Fin b => f₁ ⟨2 + i.val, by omega⟩) = (fun i : Fin b => f₂ ⟨2 + i.val, by omega⟩) :=
        eq_of_heq (Sigma.mk.inj heq).2
      funext x
      by_cases hx0 : x.val = 0
      · have : x = u₀ := Fin.ext hx0; subst this; exact congrArg Sigma.fst h1
      · by_cases hx1 : x.val = 1
        · have : x = w₀ := Fin.ext hx1; subst this; exact eq_of_heq (Sigma.mk.inj h1).2
        · have hx2 : x = ⟨2 + (x.val - 2), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx2]; exact congrFun h2 ⟨x.val - 2, by omega⟩)

private lemma deleteEdge_graphBook_eq_Kab (b : ℕ) :
    deleteEdge (graphBook b) ⟨0, by omega⟩ ⟨1, by omega⟩ = TheoryOf811.graphKab 2 b := by
  ext u v
  simp only [deleteEdge, graphBook, TheoryOf811.graphKab]
  constructor
  · rintro ⟨⟨hne, hor⟩, hns⟩ heq
    have h01 : u.val < 2 ∧ v.val < 2 := by
      rcases hor with hu | hv
      · exact ⟨hu, by rwa [← heq]⟩
      · exact ⟨by rwa [heq], hv⟩
    apply hns
    have : (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) := by
      have : u.val ≠ v.val := fun h => hne (Fin.ext h); omega
    rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext h1, Fin.ext h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext h1, Fin.ext h2⟩)
  · intro hne_b
    refine ⟨⟨fun h => hne_b (by rw [h]), ?_⟩, fun hs => ?_⟩
    · by_cases hu : u.val < 2
      · exact Or.inl hu
      · right; by_contra hv; exact hne_b (by simp [hu, hv])
    · rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        (subst h1; subst h2; exact hne_b (by simp))

private lemma book_hom_lb_19_20 {n m t b W_card M_cap : ℕ}
    (hn : n = m * t + 1) (hm_pos : 0 < m) (ht_pos : 0 < t) (h20b : 20 * b ≤ t)
    (hM_eq_nat : M_cap = n * t * (W_card * t) ^ b) :
    (19 / 20 : ℝ) * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      (n : ℝ) ^ (2 + b) * (((W_card * t : ℕ) : ℝ) / (n : ℝ)) ^ (2 * b) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmtn : 1 - (1 : ℝ) / (t : ℝ) ≤ (m : ℝ) * (t : ℝ) / (n : ℝ) :=
    one_sub_inv_t_le_mt_div_n hn hm_pos ht_pos
  have hbern : 1 - (b : ℝ) / (t : ℝ) ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b := by
    have ht1 : (1 : ℝ) / (t : ℝ) ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_pos)
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -((1 : ℝ) / (t : ℝ)) by linarith) b
    have h2 := pow_le_pow_left₀ (by linarith) hmtn b
    rw [← sub_eq_add_neg] at h1
    have heq : 1 + (b : ℝ) * -((1 : ℝ) / (t : ℝ)) = 1 - (b : ℝ) / (t : ℝ) := by ring
    linarith
  have h1920 : (19 / 20 : ℝ) ≤ ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b := by
    have : 20 * (b : ℝ) ≤ (t : ℝ) := by exact_mod_cast h20b
    have : (b : ℝ) / (t : ℝ) ≤ 1 / 20 := by rw [div_le_div_iff₀ ht_r (by norm_num)]; linarith
    linarith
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
    linarith
  have hstep1 : (19 / 20 : ℝ) * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
      ((m : ℝ) * (t : ℝ) / (n : ℝ)) ^ b * ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    have hnn : 0 ≤ ((W_card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by positivity
    nlinarith
  have hstep2 : (m : ℝ) * (t : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) ≤
      (n : ℝ) * (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by
    have hnn : 0 ≤ (n : ℝ) * (n : ℝ) ^ b * ((W_card : ℝ) * (t : ℝ) / (n : ℝ)) ^ (2 * b) := by positivity
    nlinarith
  exact (hstep1.trans_eq hid).trans (hstep2.trans_eq hkab_rw.symm)

private lemma book_error_bound_3_20 {n m t b e s Q w_num w_den W_card M_cap : ℕ}
    (hn : n = m * t + 1) (hm_pos : 0 < m) (ht_pos : 0 < t)
    (hwn : 1 ≤ w_num) (hwd_pos : 1 ≤ w_den) (hbt : b ≤ t) (hs_le_m : s ≤ m)
    (hM_eq_nat : M_cap = n * t * (W_card * t) ^ b)
    (hw_min_le : (w_num : ℝ) / (w_den : ℝ) ≤ (W_card : ℝ) / (m : ℝ))
    (hC1_nat : 120 * w_den ^ (2 * b) * ((Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2) ≤ t)
    (hC2_nat : 120 * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2) ≤ m) :
    (m : ℝ) * (((s : ℝ) * ((2 + b : ℕ) : ℝ) + (Q : ℝ) * ((2 + b : ℕ) : ℝ)) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) +
        (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) ^ 2) +
      (((2 + b).choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      (s : ℝ) * ((2 + b : ℕ) : ℝ) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) +
      ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (b + 1) * (t : ℝ) ≤
      (3 / 20 : ℝ) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
  let V : ℕ := 2 + b
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hs_le_mr : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hs_le_m
  have hmt_n : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    linarith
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
      (Real.exp_le_exp.mpr hb_mt).trans (by linarith [Real.exp_one_lt_d9])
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
      have : (1 : ℝ) ≤ (w_num : ℝ) := by exact_mod_cast hwn
      nlinarith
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
  have hC1 : 120 * (w_den : ℝ) ^ (2 * b) * (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) ≤ (t : ℝ) := by
    exact_mod_cast hC1_nat
  have hC2 : 120 * (w_den : ℝ) ^ (2 * b) * ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) ≤ (m : ℝ) := by
    exact_mod_cast hC2_nat
  have hwd_b_pos : (0 : ℝ) < (w_den : ℝ) ^ b := by positivity
  have hwd_2b_eq : (w_den : ℝ) ^ (2 * b) = (w_den : ℝ) ^ b * (w_den : ℝ) ^ b := by
    rw [show 2 * b = b + b by omega, pow_add]
  have hLHS_1 : (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b ≤
      (3 / 40 : ℝ) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by
    have h1 : 40 * (w_den : ℝ) ^ (2 * b) *
        ((((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) ≤
        3 * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
      calc _ = (40 * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) := by ring
        _ ≤ (40 * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * (3 * ((m : ℝ) * (t : ℝ)) ^ b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hnb_le (mul_nonneg hm_r.le hn_r.le)) (by positivity)
        _ = (120 * (w_den : ℝ) ^ (2 * b) *
              (((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ))) *
              ((m : ℝ) * (n : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by ring
        _ ≤ (t : ℝ) * ((m : ℝ) * (n : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
              mul_le_mul_of_nonneg_right hC1 (by positivity)
        _ ≤ (3 : ℝ) * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by
              have hnn : 0 ≤ (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by positivity
              linarith only [hnn]
    have h2 : 3 * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) ≤
        3 * (m : ℝ) * ((w_den : ℝ) ^ b * (M_cap : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_lb (by positivity)
    have h3 : 40 * (w_den : ℝ) ^ b *
        ((((Q + 2 : ℕ) : ℝ) * (V : ℝ) * (V : ℝ) + ((V.choose 2 : ℕ) : ℝ)) * (m : ℝ) * (n : ℝ) * (n : ℝ) ^ b) ≤
        3 * (m : ℝ) * (M_cap : ℝ) := by
      have h12 := h1.trans h2
      rw [hwd_2b_eq] at h12
      exact le_of_mul_le_mul_left (by linarith only [h12]) hwd_b_pos
    rw [show (3 / 40 : ℝ) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) =
        (3 * (m : ℝ) * (M_cap : ℝ)) / (40 * (w_den : ℝ) ^ b) by field_simp [hwd_b_pos.ne'],
        le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hLHS_2 : ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b ≤
      (3 / 40 : ℝ) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) := by
    have h1 : 40 * (w_den : ℝ) ^ (2 * b) *
        (((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) ≤
        3 * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
      calc _ = (40 * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) := by ring
        _ ≤ (40 * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * (3 * ((m : ℝ) * (t : ℝ)) ^ b)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hnb_le (mul_nonneg hn_r.le ht_r.le)) (by positivity)
        _ = (120 * (w_den : ℝ) ^ (2 * b) *
              ((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ))) *
              ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by ring
        _ ≤ (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) :=
              mul_le_mul_of_nonneg_right hC2 (by positivity)
        _ ≤ (3 : ℝ) * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by
              have hnn : 0 ≤ (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) := by positivity
              linarith only [hnn]
    have h2 : 3 * (m : ℝ) * ((n : ℝ) * (t : ℝ) * ((m : ℝ) * (t : ℝ)) ^ b) ≤
        3 * (m : ℝ) * ((w_den : ℝ) ^ b * (M_cap : ℝ)) :=
      mul_le_mul_of_nonneg_left hM_lb (by positivity)
    have h3 : 40 * (w_den : ℝ) ^ b *
        (((Q : ℝ) * ((e - 1 : ℕ) : ℝ) + ((e.choose 2 : ℕ) : ℝ)) * (n : ℝ) * (t : ℝ) * (n : ℝ) ^ b) ≤
        3 * (m : ℝ) * (M_cap : ℝ) := by
      have h12 := h1.trans h2
      rw [hwd_2b_eq] at h12
      exact le_of_mul_le_mul_left (by linarith only [h12]) hwd_b_pos
    rw [show (3 / 40 : ℝ) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) =
        (3 * (m : ℝ) * (M_cap : ℝ)) / (40 * (w_den : ℝ) ^ b) by field_simp [hwd_b_pos.ne'],
        le_div_iff₀ (by positivity)]
    linarith only [h3]
  have hwb_scale : (3 / 20 : ℝ) * ((w_den : ℝ) ^ b)⁻¹ * (m : ℝ) * (M_cap : ℝ) ≤
      (3 / 20 : ℝ) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
    have := mul_le_mul_of_nonneg_right hwb_lb (mul_nonneg hm_r.le (Nat.cast_nonneg (α := ℝ) M_cap))
    linarith only [this]
  linarith only [hA_t, hB_m, hLHS_1, hLHS_2, hwb_scale]

/-- Unified superlinear `K_{2, b}`-deletion iterated packing engine for `graphBook b` (`b ≥ 2`). -/
private lemma hasBalancedRainbowPropertyAt_r_book_of_iter (b w_num w_den L : ℕ)
    (hb : 2 ≤ b) (hwn : 1 ≤ w_num) (hwle : w_num ≤ w_den)
    (hno_fp : ∀ (_r : ℕ) (x : ℕ → ℝ),
      x 0 = 0 →
      (∀ d : ℕ, d < L → (4 / 5 : ℝ) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b ≤ x (d + 1)) →
      1 < (w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x L) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, (2 * b + 1) * w_den * r ≤ (w_den - w_num) * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook b)) m := by
  let V := 2 + b
  let e := 2 * b + 1
  let Q := 2 * e ^ (L + 1)
  have hwd_pos : 1 ≤ w_den := by omega
  have hF_edges : (graphBook b).edgeFinset.card = e := card_edgeFinset_graphBook b
  let r₀ := 120 * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2 + 1) + 1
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
  let t₀ := 120 * w_den ^ (2 * b) * ((Q + 2) * V * V + V.choose 2 + 20 * b) + 20 * b + 1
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
  have hC1_nat : 120 * w_den ^ (2 * b) * ((Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2) ≤ t := by
    have h1 : (Q + 2) * (2 + b) * (2 + b) + (2 + b).choose 2 ≤
        (Q + 2) * V * V + V.choose 2 + 20 * b := Nat.le_add_right _ _
    exact (Nat.mul_le_mul_left _ h1).trans ((Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)).trans ht)
  have hC2_nat : 120 * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2) ≤ m := by
    calc _ ≤ 120 * w_den ^ (2 * b) * (Q * (e - 1) + e.choose 2 + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ r₀ := by omega
      _ ≤ m := hr.trans hm_ge_r
  let x (d : ℕ) : ℝ := ((augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh d).1.card : ℝ) / (m : ℝ)
  have hstep_x : ∀ d : ℕ, d < L →
      (4 / 5 : ℝ) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b ≤ x (d + 1) := by
    intro d hdL
    set st := augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh d
    set st' := augStep c hm_pos (graphBook b) u₀ w₀ P H_thresh (d + 1)
    have hW_eq := card_augStep_W_eq c hm_pos (graphBook b) u₀ w₀ P H_thresh hP d
    rw [hF_edges] at hW_eq
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hw_d_ge : (w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d ≤ (st.2.2.card : ℝ) / (m : ℝ) := by
      have h0 : (w_num : ℝ) / (w_den : ℝ) ≤ ((unusedColors c (graphBook b) P).card : ℝ) / (m : ℝ) := by
        rw [div_le_div_iff₀ (by exact_mod_cast hwd_pos) hm_r, mul_comm _ (w_den : ℝ)]
        exact_mod_cast hW0_lb
      have hW_r : (st.2.2.card : ℝ) = ((unusedColors c (graphBook b) P).card : ℝ) + (2 * b : ℝ) * (st.1.card : ℝ) := by
        have := (by exact_mod_cast hW_eq : (st.2.2.card : ℝ) = ((unusedColors c (graphBook b) P).card : ℝ) +
          ((2 * b + 1 - 1 : ℕ) : ℝ) * (st.1.card : ℝ))
        simpa [Nat.add_sub_cancel] using this
      dsimp only [x]; rw [hW_r, add_div, mul_div_assoc]; linarith
    have hw_min_le : (w_num : ℝ) / (w_den : ℝ) ≤ (st.2.2.card : ℝ) / (m : ℝ) :=
      le_trans (le_add_of_nonneg_right (by positivity)) hw_d_ge
    let M_cap := n * t * (st.2.2.card * t) ^ b
    have hstep := card_A_succ_mul_cap_ge c hm_pos (graphBook b) huw P H_thresh L hP hmax
      (by rw [hF_edges]; omega) hTh (by omega) M_cap
      (fun a _ => card_rainCompletions_book_le c st.2.2 a)
    have hkab := card_hom_Kab_regular_ge (colorSubgraph c st.2.2)
      (card_neighborFinset_colorSubgraph_iter c st.2.2) (by decide : 1 ≤ 2) (by omega : 1 ≤ b)
    have hhom_eq : (graphHoms (deleteEdge (graphBook b) u₀ w₀) (colorSubgraph c st.2.2)).card =
        (graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card := by
      congr 1; ext f
      simp only [graphHoms, Finset.mem_filter, Finset.mem_univ, true_and]
      have hGeq : deleteEdge (graphBook b) u₀ w₀ = TheoryOf811.graphKab 2 b :=
        deleteEdge_graphBook_eq_Kab b
      simp only [hGeq]
    rw [hF_edges, hhom_eq] at hstep
    have hhom_r : (19 / 20 : ℝ) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        ((graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card : ℝ) :=
      (book_hom_lb_19_20 rfl hm_pos ht_pos (by omega) rfl).trans hkab
    have herr_tot : (m : ℝ) * (H_thresh : ℝ) +
        ((V.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (V - 1) + (s : ℝ) * (V : ℝ) * (V : ℝ) * (n : ℝ) ^ (V - 1) +
        ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (V - 1) * (t : ℝ) ≤
        (3 / 20 : ℝ) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
      have hV1 : V - 1 = b + 1 := by dsimp [V]; omega
      have hV2 : V - 2 = b := by dsimp [V]; omega
      have hH_r : (H_thresh : ℝ) =
          ((s : ℝ) * ((2 + b : ℕ) : ℝ) + (Q : ℝ) * ((2 + b : ℕ) : ℝ)) * ((2 + b : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) +
          (Q : ℝ) * ((e - 1 : ℕ) : ℝ) * (n : ℝ) ^ b * (t : ℝ) ^ 2 := by
        dsimp only [H_thresh]; rw [hV2]; dsimp only [V]; push_cast; ring
      rw [hH_r, hV1]
      exact book_error_bound_3_20 rfl hm_pos ht_pos hwn hwd_pos (by omega) (by omega) rfl hw_min_le hC1_nat hC2_nat
    have hstep_r : (19 / 20 : ℝ) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        (st'.1.card : ℝ) * (M_cap : ℝ) +
        (3 / 20 : ℝ) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) := by
      have hnat_n : (graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card ≤
          st'.1.card * M_cap + m * H_thresh +
          (V.choose 2 + s * V * V) * n ^ (V - 1) +
          e.choose 2 * n ^ (V - 1) * t := hstep
      have hnat : ((graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card : ℝ) ≤
          (st'.1.card : ℝ) * (M_cap : ℝ) +
          (m : ℝ) * (H_thresh : ℝ) +
          ((V.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (V - 1) +
          (s : ℝ) * (V : ℝ) * (V : ℝ) * (n : ℝ) ^ (V - 1) +
          ((e.choose 2 : ℕ) : ℝ) * (n : ℝ) ^ (V - 1) * (t : ℝ) := by
        have hcast : ((graphHoms (TheoryOf811.graphKab 2 b) (colorSubgraph c st.2.2)).card : ℝ) ≤
            (((st'.1.card * M_cap + m * H_thresh +
              (V.choose 2 + s * V * V) * n ^ (V - 1) +
              e.choose 2 * n ^ (V - 1) * t : ℕ) : ℝ)) := Nat.cast_le.mpr hnat_n
        push_cast at hcast
        linarith only [hcast]
      linarith only [hhom_r, hnat, herr_tot]
    have hM_pos : (0 : ℝ) < (M_cap : ℝ) := by
      have hW_pos : 0 < st.2.2.card := by
        have : 0 < (w_num : ℝ) / (w_den : ℝ) := by positivity
        have : 0 < (st.2.2.card : ℝ) / (m : ℝ) := this.trans_le hw_min_le
        have : 0 < (st.2.2.card : ℝ) := (div_pos_iff_of_pos_right hm_r).mp this
        exact_mod_cast this
      exact_mod_cast (Nat.mul_pos (Nat.mul_pos (by omega) ht_pos) (pow_pos (Nat.mul_pos hW_pos ht_pos) b))
    have hwb_mono : ((w_num : ℝ) / (w_den : ℝ)) ^ b ≤ ((st.2.2.card : ℝ) / (m : ℝ)) ^ b :=
      pow_le_pow_left₀ (by positivity) hw_min_le b
    have hwd_mono : ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b ≤ ((st.2.2.card : ℝ) / (m : ℝ)) ^ b :=
      pow_le_pow_left₀ (by positivity) hw_d_ge b
    dsimp only [x]
    rw [le_div_iff₀ hm_r]
    have hsub1 : (4 / 5 : ℝ) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        (st'.1.card : ℝ) * (M_cap : ℝ) := by
      have hwb_m : (3 / 20 : ℝ) * ((w_num : ℝ) / (w_den : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
          (3 / 20 : ℝ) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hwb_mono (by norm_num)) hm_r.le) hM_pos.le
      linarith only [hstep_r, hwb_m]
    have hsub2 : (4 / 5 : ℝ) * ((w_num : ℝ) / (w_den : ℝ) + (2 * b : ℝ) * x d) ^ b * (m : ℝ) * (M_cap : ℝ) ≤
        (4 / 5 : ℝ) * ((st.2.2.card : ℝ) / (m : ℝ)) ^ b * (m : ℝ) * (M_cap : ℝ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hwd_mono (by norm_num)) hm_r.le) hM_pos.le
    exact le_of_mul_le_mul_right (hsub2.trans hsub1) hM_pos
  have h1 := hno_fp r x (by simp [x, augStep]) hstep_x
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
  linarith

/-- **Superlinear `r K_4^-` Iterated Packing (Tier A, slope `60/11 = 5.455 r`, slashing `8 r` by 31.8%):** -/
theorem hasBalancedRainbowPropertyAt_r_K4Minus_5455r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 60 * r ≤ 11 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r graphK4Minus) m := by
  have hiter := hasBalancedRainbowPropertyAt_r_book_of_iter 2 1 12 250 (by decide) (by decide) (by decide)
    (fun r x hx0 hstep => by
      have hinc : ∀ d : ℕ, d < 250 → x d + (1 / 1000 : ℝ) ≤ x (d + 1) := fun d hd => by
        have hstep_d := hstep d hd
        have hquad : x d + (1 / 1000 : ℝ) ≤ (4 / 5 : ℝ) * ((1 : ℝ) / 12 + (4 : ℝ) * x d) ^ 2 := by
          nlinarith [sq_nonneg (x d - 7 / 384)]
        linarith [hquad, hstep_d]
      have hlb : ∀ d : ℕ, d ≤ 250 → (d : ℝ) / 1000 ≤ x d := fun d => by
        induction d with
        | zero => intro _; simp [hx0]
        | succ d ih =>
          intro hd; have := ih (by omega); have := hinc d (by omega); push_cast; linarith
      have h250 := hlb 250 le_rfl
      norm_num at h250 ⊢
      linarith)
  rcases hiter with ⟨r₀, hr₀⟩
  refine ⟨r₀, fun r hr m hrm => ?_⟩
  rcases hr₀ r hr m (by omega) with ⟨t₀, ht₀⟩
  exact ⟨t₀, fun t ht c => hasRainbow_disjointCopies_of_equiv c (Equiv.refl (Fin 4))
    (fun u v => by decide +revert) (ht₀ t ht c)⟩

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_K4Minus_5455r`. -/
theorem fc_hasRainbow_r_K4Minus_5455r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 60 * r ≤ 11 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r graphK4Minus).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4Minus_5455r with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Superlinear `r B_3` Iterated Packing (Tier A, slope `35/4 = 8.75 r`, slashing `13 r` by 32.7%):** -/
theorem hasBalancedRainbowPropertyAt_r_B3_875r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 35 * r ≤ 4 * m →
      HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook 3)) m := by
  have hiter := hasBalancedRainbowPropertyAt_r_book_of_iter 3 1 5 50 (by decide) (by decide) (by decide)
    (fun r x hx0 hstep => by
      have hx_nn : ∀ d : ℕ, d ≤ 50 → 0 ≤ x d := fun d => by
        induction d with
        | zero => intro _; simp [hx0]
        | succ d ih =>
          intro hd
          have hx_prev := ih (by omega)
          have hs := hstep d (by omega)
          have hbase : 0 ≤ (1 : ℝ) / 5 + (2 * 3 : ℝ) * x d := by linarith
          have : 0 ≤ (4 / 5 : ℝ) * ((1 : ℝ) / 5 + (2 * 3 : ℝ) * x d) ^ 3 := by positivity
          linarith
      have hinc : ∀ d : ℕ, d < 50 → x d + (1 / 300 : ℝ) ≤ x (d + 1) := fun d hd => by
        have hstep_d := hstep d hd
        let y : ℝ := (1 : ℝ) / 5 + (6 : ℝ) * x d
        have hy_nn : 0 ≤ y := by
          have := hx_nn d (by omega)
          dsimp only [y]; linarith
        have hcub : x d + (1 / 300 : ℝ) ≤ (4 / 5 : ℝ) * y ^ 3 := by
          have hid : 24 * y ^ 3 - 5 * y + 1 =
              24 * (y - 19 / 72) ^ 2 * (y + 19 / 36) + y / 72 + 917 / 7776 := by ring
          have hpos : 0 ≤ 24 * (y - 19 / 72) ^ 2 * (y + 19 / 36) := by positivity
          have hge : (1 / 10 : ℝ) ≤ 24 * y ^ 3 - 5 * y + 1 := by linarith [hid, hpos, hy_nn]
          dsimp only [y] at hge ⊢; linarith
        dsimp only [y] at hcub; linarith [hcub, hstep_d]
      have hlb : ∀ d : ℕ, d ≤ 50 → (d : ℝ) / 300 ≤ x d := fun d => by
        induction d with
        | zero => intro _; simp [hx0]
        | succ d ih =>
          intro hd; have := ih (by omega); have := hinc d (by omega); push_cast; linarith
      have h50 := hlb 50 le_rfl
      norm_num at h50 ⊢
      linarith)
  rcases hiter with ⟨r₀, hr₀⟩
  exact ⟨r₀, fun r hr m hrm => hr₀ r hr m (by omega)⟩

/-- Direct `FormalConjectures` bridge for `hasBalancedRainbowPropertyAt_r_B3_875r`. -/
theorem fc_hasRainbow_r_B3_875r :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r → ∀ m : ℕ, 35 * r ≤ 4 * m →
      ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
        ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
          ∃ f : (graphDisjointCopies r (graphBook 3)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_B3_875r with ⟨r₀, hr₀⟩
  refine ⟨max r₀ 1, fun r hr m hrm => ?_⟩
  rcases hr₀ r (le_trans (le_max_left _ _) hr) m hrm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

end Erdos811.IteratedAugmentingPacking
