import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.TheoryOf811
import Erdos811.UniversalPackingLaw
import Erdos811.AugmentingPackingLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Extended 2-for-1 Augmenting Packing Laws (`AugmentingPackingExt.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Extends `AugmentingPackingLaw.lean` using the same elementary, citation-free
**1-color-in-`W` 2-for-1 block swap** to break Turán slopes across three more
fundamental families:

1. **`r K₅` (breaking Turán slope `4`: `40r + 441 → 39r + 1000`, slope `3.9`):**
   - `card_hom_K5MinusEdge_regular_ge`
   - `hasBalancedRainbowPropertyAt_r_K5_39r`, `fc_hasRainbow_r_K5_39r`
2. **`r K₄⁻` (diamond, breaking slope `2 → 1.60`):**
   - `hasBalancedRainbowPropertyAt_r_K4Minus_8r`, `fc_hasRainbow_r_K4Minus_8r`
3. **`r B₃` (book `B_3`, breaking slope `2 → 1.857`):**
   - `hasBalancedRainbowPropertyAt_r_B3_13r`, `fc_hasRainbow_r_B3_13r`
-/

namespace Erdos811.AugmentingPackingExt

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers Erdos811.TheoryOf811 Erdos811.UniversalPackingLaw
open Erdos811.AugmentingPackingLaw
open scoped BigOperators Classical

/-! ### 0. Top-Level Finite Edge Tables & `by decide` Combinatorial Lemmas -/

private def k5Edges : Finset (Fin 5 × Fin 5) :=
  {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4)}
private def k5AllEdges : Finset (Fin 5 × Fin 5) :=
  {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)}
private lemma k5Edges_card : k5Edges.card = 9 := by decide
private lemma k5AllEdges_powerset2_card : (k5AllEdges.powersetCard 2).card = 45 := by decide
private lemma k5AllEdges_ne : ∀ e ∈ k5AllEdges, e.1 ≠ e.2 := by decide
private lemma k5AllEdges_sym2_ne : ∀ u ∈ k5AllEdges, ∀ v ∈ k5AllEdges, u ≠ v → s(u.1, u.2) ≠ s(v.1, v.2) := by decide
private lemma k5AllEdges_canon : ∀ x y : Fin 5, x ≠ y → ∃ e ∈ k5AllEdges, s(e.1, e.2) = s(x, y) := by decide
private lemma k5Edges_or : ∀ u v : Fin 5, u ≠ v → s(u, v) ≠ s(3, 4) → (u, v) ∈ k5Edges ∨ (v, u) ∈ k5Edges := by decide
private lemma k5_fin5_star_order : ∀ v : Fin 5,
    ∃ (i0 i1 i2 i3 : Fin 5),
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      (∀ j : Fin 5, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 ∨ j = v) ∧
      s(i0, i1) ≠ s(3, 4) ∧ s(i0, i2) ≠ s(3, 4) ∧ s(i0, i3) ≠ s(3, 4) := by decide

private def k4mC4Edges : Finset (Fin 4 × Fin 4) := {(0,2),(1,2),(0,3),(1,3)}
private def k4mAllEdges : Finset (Fin 4 × Fin 4) := {(0,1),(0,2),(0,3),(1,2),(1,3)}
private lemma k4mC4Edges_card : k4mC4Edges.card = 4 := by decide
private lemma k4mAllEdges_powerset2_card : (k4mAllEdges.powersetCard 2).card = 10 := by decide
private lemma k4mAllEdges_ne : ∀ e ∈ k4mAllEdges, e.1 ≠ e.2 := by decide
private lemma k4mAllEdges_sym2_ne : ∀ u ∈ k4mAllEdges, ∀ v ∈ k4mAllEdges, u ≠ v → s(u.1, u.2) ≠ s(v.1, v.2) := by decide
private lemma k4mAllEdges_canon : ∀ x y : Fin 4, graphK4Minus.Adj x y → ∃ e ∈ k4mAllEdges, s(e.1, e.2) = s(x, y) := by decide
private lemma k4mC4Edges_or : ∀ u v : Fin 4, graphK4Minus.Adj u v → s(u, v) ≠ s(0, 1) →
    (u, v) ∈ k4mC4Edges ∨ (v, u) ∈ k4mC4Edges := by decide

private def b3K23Edges : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)}
private def b3AllEdges : Finset (Fin 5 × Fin 5) := {(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4)}
private def b3BadPairs : Finset (Fin 5 × Fin 5) := {(0,1),(2,3),(2,4),(3,4)}
private lemma b3K23Edges_card : b3K23Edges.card = 6 := by decide
private lemma b3AllEdges_powerset2_card : (b3AllEdges.powersetCard 2).card = 21 := by decide
private lemma b3BadPairs_card : b3BadPairs.card = 4 := by decide
private lemma b3AllEdges_ne : ∀ e ∈ b3AllEdges, e.1 ≠ e.2 := by decide
private lemma b3AllEdges_sym2_ne : ∀ u ∈ b3AllEdges, ∀ v ∈ b3AllEdges, u ≠ v → s(u.1, u.2) ≠ s(v.1, v.2) := by decide
private lemma b3AllEdges_canon : ∀ x y : Fin 5, (graphBook 3).Adj x y → ∃ e ∈ b3AllEdges, s(e.1, e.2) = s(x, y) := by decide
private lemma b3K23Edges_or : ∀ u v : Fin 5, (graphBook 3).Adj u v → s(u, v) ≠ s(0, 1) →
    (u, v) ∈ b3K23Edges ∨ (v, u) ∈ b3K23Edges := by decide

private lemma split_distinct_edge {v : ℕ} {a b p q' : Fin v}
    (hpq : p ≠ q') (hsne : s(a, b) ≠ s(p, q')) :
    ∃ (x0 x1 y0 y1 : Fin v),
      s(x0, x1) = s(a, b) ∧ s(y0, y1) = s(p, q') ∧ y1 ≠ x0 ∧ y1 ≠ x1 ∧ y1 ≠ y0 := by
  by_cases hpa : p = a
  · exact ⟨a, b, a, q', rfl, by rw [hpa], by rw [← hpa]; exact hpq.symm,
      fun h => hsne (by rw [hpa, h]), by rw [← hpa]; exact hpq.symm⟩
  · by_cases hpb : p = b
    · exact ⟨a, b, b, q', rfl, by rw [hpb], fun h => hsne (by rw [hpb, h, Sym2.eq_swap]),
        by rw [← hpb]; exact hpq.symm, by rw [← hpb]; exact hpq.symm⟩
    · by_cases hqa : q' = a
      · exact ⟨a, b, a, p, rfl, by rw [hqa, Sym2.eq_swap], hpa, hpb, by rw [← hqa]; exact hpq⟩
      · by_cases hqb : q' = b
        · exact ⟨a, b, b, p, rfl, by rw [hqb, Sym2.eq_swap], hpa, hpb, by rw [← hqb]; exact hpq⟩
        · exact ⟨a, b, p, q', rfl, rfl, hqa, hqb, hpq.symm⟩

/-! ### 1. `r K₅`: Breaking Turán Slope `4` (`40r + 441 → 39r + 1000`, Slope `3.9`) -/

/-- Exact Moon–Moser + Cauchy–Schwarz `K₅ - e` lower bound in any `d`-regular graph:
`(n * d ^ 2) * hom(K₅ - e, G) ≥ (n * d * (2 * d - n) * (3 * d - 2 * n)) ^ 2`. -/
lemma card_hom_K5MinusEdge_regular_ge {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) :
    let K5e := Finset.univ.filter fun q : Fin 5 → Fin n =>
      G.Adj (q 0) (q 1) ∧ G.Adj (q 0) (q 2) ∧ G.Adj (q 1) (q 2) ∧
      G.Adj (q 0) (q 3) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 2) (q 3) ∧
      G.Adj (q 0) (q 4) ∧ G.Adj (q 1) (q 4) ∧ G.Adj (q 2) (q 4)
    (n * d ^ 2) * K5e.card ≥ (n * d * (2 * d - n) * (3 * d - 2 * n)) ^ 2 := by
  intro K5e
  let K3 := Finset.univ.filter fun f : Fin 3 → Fin n =>
    G.Adj (f 0) (f 1) ∧ G.Adj (f 0) (f 2) ∧ G.Adj (f 1) (f 2)
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hd_le : d ≤ n := by
    have := (G.neighborFinset ⟨0, Nat.pos_of_ne_zero hn0⟩).card_le_univ
    simpa [hreg ⟨0, Nat.pos_of_ne_zero hn0⟩] using this
  let cn (f : Fin 3 → Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n => G.Adj (f 0) w ∧ G.Adj (f 1) w ∧ G.Adj (f 2) w
  have hK3_ub : K3.card ≤ n * d ^ 2 := by
    let S := Finset.univ.sigma fun x0 : Fin n => G.neighborFinset x0 ×ˢ G.neighborFinset x0
    have hle : K3.card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun f => ⟨f 0, (f 1, f 2)⟩)
        (fun f hf => by
          rcases (Finset.mem_filter.mp hf).2 with ⟨h01, h02, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h01,
             (SimpleGraph.mem_neighborFinset _ _ _).mpr h02⟩⟩)
        (fun f₁ _ f₂ _ heq => by
          rcases Sigma.mk.inj heq with ⟨h0, h12⟩; replace h12 := eq_of_heq h12
          funext i; fin_cases i
          · exact h0
          · exact congrArg Prod.fst h12
          · exact congrArg Prod.snd h12)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    simp [Finset.card_product, hreg, Finset.sum_const, smul_eq_mul, sq]
  have hK4_eq : ∑ f ∈ K3, (cn f).card = (graphHoms (⊤ : SimpleGraph (Fin 4)) G).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij
      (fun x _ => ![x.1 0, x.1 1, x.1 2, x.2])
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hf, hw⟩
        rcases (Finset.mem_filter.mp hf).2 with ⟨h01, h02, h12⟩
        rcases (Finset.mem_filter.mp hw).2 with ⟨h03, h13, h23⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.top_adj, G.symm.symm])
      (fun x₁ _ x₂ _ heq =>
        Sigma.ext (funext fun i => by fin_cases i <;> [exact congrFun heq 0; exact congrFun heq 1; exact congrFun heq 2])
          (heq_of_eq (congrFun heq 3)))
      (fun g hg => by
        have ha := (Finset.mem_filter.mp hg).2
        refine ⟨⟨![g 0, g 1, g 2], g 3⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ha 0 1 (by decide), ha 0 2 (by decide), ha 1 2 (by decide)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              ha 0 3 (by decide), ha 1 3 (by decide), ha 2 3 (by decide)⟩⟩,
          funext fun i => by fin_cases i <;> rfl⟩)
  have hK4_lb : n * d * (2 * d - n) * (3 * d - 2 * n) ≤ ∑ f ∈ K3, (cn f).card := by
    rw [hK4_eq]
    have hmm := card_labeledCliques_regular_ge G hreg 4
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, Nat.sub_zero] at hmm
    rw [show n - (n - d) = d by omega, show n - 2 * (n - d) = 2 * d - n by omega,
        show n - 3 * (n - d) = 3 * d - 2 * n by omega] at hmm
    simpa [mul_assoc] using hmm
  have hK5e_eq : ∑ f ∈ K3, (cn f).card ^ 2 = K5e.card := by
    have : ∑ f ∈ K3, (cn f).card ^ 2 = (K3.sigma fun f => cn f ×ˢ cn f).card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, sq]
    rw [this]
    refine Finset.card_bij
      (fun x _ => ![x.1 0, x.1 1, x.1 2, x.2.1, x.2.2])
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hf, hw⟩
        rcases Finset.mem_product.mp hw with ⟨hw1, hw2⟩
        rcases (Finset.mem_filter.mp hf).2 with ⟨h01, h02, h12⟩
        rcases (Finset.mem_filter.mp hw1).2 with ⟨h03, h13, h23⟩
        rcases (Finset.mem_filter.mp hw2).2 with ⟨h04, h14, h24⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h02, h12, h03, h13, h23, h04, h14, h24⟩)
      (fun x₁ _ x₂ _ heq =>
        Sigma.ext (funext fun i => by fin_cases i <;> [exact congrFun heq 0; exact congrFun heq 1; exact congrFun heq 2])
          (heq_of_eq (Prod.ext (congrFun heq 3) (congrFun heq 4))))
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24⟩
        exact ⟨⟨![q 0, q 1, q 2], (q 3, q 4)⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h01, h02, h12⟩,
            Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h03, h13, h23⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, h04, h14, h24⟩⟩⟩,
          funext fun i => by fin_cases i <;> rfl⟩)
  have hcs := pow_sum_le_card_mul_sum_pow
    (s := K3) (f := fun f => ((cn f).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) 1
  simp only [show 1 + 1 = 2 by rfl, pow_one] at hcs
  have h1R : ((n * d * (2 * d - n) * (3 * d - 2 * n) : ℕ) : ℝ) ≤ ∑ f ∈ K3, ((cn f).card : ℝ) := by exact_mod_cast hK4_lb
  have h2R : ((n * d * (2 * d - n) * (3 * d - 2 * n) : ℕ) : ℝ) ^ 2 ≤ (∑ f ∈ K3, ((cn f).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1R 2
  have h3R : ∑ f ∈ K3, ((cn f).card : ℝ) ^ 2 = (K5e.card : ℝ) := by rw [← hK5e_eq]; push_cast; rfl
  rw [h3R] at hcs
  have h4R : (K3.card : ℝ) ≤ ((n * d ^ 2 : ℕ) : ℝ) := by exact_mod_cast hK3_ub
  have hfinalR : ((n * d * (2 * d - n) * (3 * d - 2 * n) : ℕ) : ℝ) ^ 2 ≤ ((n * d ^ 2 : ℕ) : ℝ) * (K5e.card : ℝ) :=
    h2R.trans (hcs.trans (mul_le_mul_of_nonneg_right h4R (Nat.cast_nonneg _)))
  exact_mod_cast hfinalR

private lemma rK5_badV_le {n m t d : ℕ} (c : BalancedColoring n m t) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hreg : ∀ x : Fin n, (G.neighborFinset x).card = d)
    (GoodA2 : Finset (Fin 5 → Fin n)) (V1 : Finset (Fin n)) (a₂ : Fin m)
    (hcardV1 : V1.card ≤ 5)
    (hGood : ∀ q ∈ GoodA2, Function.Injective q ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b)) ∧
      c.color (q 3) (q 4) = a₂) :
    (V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 5 => GoodA2.filter fun q => q j = z).card ≤
    25 * t * d ^ 3 := by
  have hcell : ∀ (z : Fin n) (j : Fin 5), (GoodA2.filter fun q => q j = z).card ≤ t * d ^ 3 := by
    intro z j
    have hcol34 : ∀ q ∈ GoodA2.filter fun q => q j = z, q 4 ≠ q 3 ∧ c.color (q 3) (q 4) = a₂ := fun q hq =>
      ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide),
       (hGood q (Finset.mem_filter.mp hq).1).2.2⟩
    have hcol43 : ∀ q ∈ GoodA2.filter fun q => q j = z, q 3 ≠ q 4 ∧ c.color (q 4) (q 3) = a₂ := fun q hq =>
      ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide),
       by rw [c.symm]; exact (hGood q (Finset.mem_filter.mp hq).1).2.2⟩
    fin_cases j
    · exact card_fin5_fixed_v_col_le c G hreg _ 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z a₂ 0 0 3 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 0 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 0 2 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 0 3 (by decide) (by decide)) hcol34
    · exact card_fin5_fixed_v_col_le c G hreg _ 1 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z a₂ 1 1 3 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 1 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 1 2 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 1 3 (by decide) (by decide)) hcol34
    · exact card_fin5_fixed_v_col_le c G hreg _ 2 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z a₂ 2 2 3 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 2 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 2 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 2 3 (by decide) (by decide)) hcol34
    · exact card_fin5_fixed_v_col_le c G hreg _ 3 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z a₂ 3 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide)) hcol34
    · exact card_fin5_fixed_v_col_le c G hreg _ 4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        z a₂ 4 4 4 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 4 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 4 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 4 2 (by decide) (by decide)) hcol43
  calc (V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 5 => GoodA2.filter fun q => q j = z).card
      ≤ ∑ z ∈ V1, ∑ j : Fin 5, t * d ^ 3 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z j))
    _ = V1.card * (5 * (t * d ^ 3)) := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ 5 * (5 * (t * d ^ 3)) := Nat.mul_le_mul_right _ hcardV1
    _ = 25 * t * d ^ 3 := by ring

private lemma rK5_badC_le {n m t d : ℕ} (c : BalancedColoring n m t) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (hreg : ∀ x : Fin n, (G.neighborFinset x).card = d)
    (GoodA2 : Finset (Fin 5 → Fin n)) (C1 : Finset (Fin m)) (a₂ : Fin m)
    (hcardC1 : C1.card ≤ 9)
    (hGood : ∀ q ∈ GoodA2, Function.Injective q ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b)) ∧
      c.color (q 3) (q 4) = a₂) :
    (C1.biUnion fun col => k5Edges.biUnion fun e => GoodA2.filter fun q => c.color (q e.1) (q e.2) = col).card ≤
    81 * n * t ^ 2 * d ^ 2 := by
  have hcell : ∀ (col : Fin m) (e : Fin 5 × Fin 5), e ∈ k5Edges →
      (GoodA2.filter fun q => c.color (q e.1) (q e.2) = col).card ≤ n * t ^ 2 * d ^ 2 := by
    intro col ⟨ea, eb⟩ he
    have hfix : ∀ q ∈ GoodA2.filter fun q => c.color (q ea) (q eb) = col, q 3 ≠ q 4 ∧ c.color (q 3) (q 4) = a₂ := fun q hq =>
      ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide),
       (hGood q (Finset.mem_filter.mp hq).1).2.2⟩
    have hrc : (ea, eb) = (0,1) ∨ (ea, eb) = (0,2) ∨ (ea, eb) = (0,3) ∨ (ea, eb) = (0,4) ∨
        (ea, eb) = (1,2) ∨ (ea, eb) = (1,3) ∨ (ea, eb) = (1,4) ∨ (ea, eb) = (2,3) ∨ (ea, eb) = (2,4) := by simpa [k5Edges] using he
    rcases hrc with h|h|h|h|h|h|h|h|h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 0 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 0 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl))) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 1 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 4 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl))) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 4 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 2 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 3 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
    · exact card_fin5_fixed_edge_col_le c G hreg _ 3 4 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        a₂ col 3 3 4 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 0 (by decide) (by decide))
        (fun q hq => (hGood q (Finset.mem_filter.mp hq).1).2.1 3 1 (by decide) (by decide))
        (fun q hq => ⟨fun h => absurd ((hGood q (Finset.mem_filter.mp hq).1).1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
  calc (C1.biUnion fun col => k5Edges.biUnion fun e => GoodA2.filter fun q => c.color (q e.1) (q e.2) = col).card
      ≤ ∑ col ∈ C1, ∑ e ∈ k5Edges, n * t ^ 2 * d ^ 2 :=
          Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e he => hcell col e he))
    _ = C1.card * (9 * (n * t ^ 2 * d ^ 2)) := by simp [Finset.sum_const, smul_eq_mul, k5Edges_card]
    _ ≤ 9 * (9 * (n * t ^ 2 * d ^ 2)) := Nat.mul_le_mul_right _ hcardC1
    _ = 81 * n * t ^ 2 * d ^ 2 := by ring

private lemma rK5_good_upper_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1000 * m ^ 2 ≤ t)
    (f : Fin s → (Fin 5 ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin 5, (⊤ : SimpleGraph (Fin 5)).Adj u₁ v₁ →
      (⊤ : SimpleGraph (Fin 5)).Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i)) (edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin 5)) (s + 1))
    (hu82 : 82 ≤ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s =>
      edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i))).card)
    (hm_pos : 1 ≤ m) :
    let W := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i)
    let C0 := Finset.univ \ W
    let VM := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
    let G := colorSubgraph c C0
    let d := C0.card * t
    let Good := Finset.univ.filter fun q : Fin 5 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 5, q i ∉ VM) ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 5, a₁ ≠ b₁ → a₂ ≠ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    Good.card ≤ s * (n * t * d ^ 3) + s * 9 * (25 * t * d ^ 3 + 81 * n * t ^ 2 * d ^ 2) := by
  intro W C0 VM G d Good
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i)
  have hK5_edges : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hcardB : ∀ i : Fin s, (B i).card = 10 := fun i => by
    rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK5_edges]
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  set u := C0.card
  have hu_le : u ≤ m := by simpa [Fintype.card_fin] using C0.card_le_univ
  have hgood_emb : ∀ (q : Fin 5 → Fin n), q ∈ Good →
      (∀ i : Fin s, Disjoint (Finset.univ.image q) (Finset.univ.image (f i))) ∧
      edgeColorSet c (⊤ : SimpleGraph (Fin 5)) q ⊆ insert (c.color (q 3) (q 4)) C0 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hnoVM, hadj, _⟩
    refine ⟨fun i => ?_, fun col hcol => ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      exact hnoVM j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
    · rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hne : a ≠ b := by simpa [SimpleGraph.top_adj] using SimpleGraph.mem_edgeFinset.mp hab
      by_cases hs : s(a, b) = s(3, 4)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · change c.color (q 4) (q 3) ∈ _; rw [c.symm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hadj a b hne hs).2
  have hclose_in_W : ∀ q ∈ Good, c.color (q 3) (q 4) ∈ W := by
    intro q hq; by_contra hnotW
    have hcC0 : c.color (q 3) (q 4) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj, _, _, hrainq⟩
    exact not_disjoint_copy_in_C0 c (⊤ : SimpleGraph (Fin 5)) f hrain hdisjV hdisjC hmax
      ⟨q, hinj⟩ hrainq (hgood_emb q hq).1
      ((hgood_emb q hq).2.trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun q => c.color (q 3) (q 4) = a
  let H (a : Fin m) : ℕ := (GoodA a).card
  have hsum_H : ∑ a ∈ W, H a = Good.card := by
    have hdisj : (W : Set (Fin m)).PairwiseDisjoint GoodA := by
      intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [Finset.mem_biUnion, GoodA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨_, hclose_in_W q hq, hq, rfl⟩⟩
  have hH_cap : ∀ a : Fin m, H a ≤ n * t * d ^ 3 := by
    intro a
    let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
    let S := edgeA.sigma fun p => (G.neighborFinset p.1 ×ˢ G.neighborFinset p.1) ×ˢ G.neighborFinset p.1
    have hle : (GoodA a).card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨(q 3, q 4), ((q 0, q 1), q 2)⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
          rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, hadj, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => absurd (hinj h) (by decide), hcol⟩,
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj 3 0 (by decide) (by decide)),
               (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj 3 1 (by decide) (by decide))⟩,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj 3 2 (by decide) (by decide))⟩⟩)
        (fun q₁ _ q₂ _ heq => by
          rcases Sigma.mk.inj heq with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i; fin_cases i
          · exact congrArg (fun x => x.1.1) h2
          · exact congrArg (fun x => x.1.2) h2
          · exact congrArg Prod.snd h2
          · exact congrArg Prod.fst h1
          · exact congrArg Prod.snd h1)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
    calc ∑ p ∈ edgeA, ((G.neighborFinset p.1 ×ˢ G.neighborFinset p.1) ×ˢ G.neighborFinset p.1).card
        = ∑ _p ∈ edgeA, d ^ 3 := Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, Finset.card_product, hreg]; ring
      _ = n * t * d ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hE]
  let H_thresh : ℕ := 25 * t * d ^ 3 + 81 * n * t ^ 2 * d ^ 2
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨q₁, hq1⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hq1G, hq1_col⟩
    let V1 : Finset (Fin n) := Finset.univ.image q₁
    let C1 : Finset (Fin m) := k5Edges.image fun e => c.color (q₁ e.1) (q₁ e.2)
    have hcardV1 : V1.card ≤ 5 := Finset.card_image_le.trans (by simp)
    have hcardC1 : C1.card ≤ 9 := Finset.card_image_le.trans (by rw [k5Edges_card])
    have hGoodA2 : ∀ q ∈ GoodA a₂, Function.Injective q ∧
        (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b)) ∧
        c.color (q 3) (q 4) = a₂ := fun q hq => by
      rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
      rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, hadj, _⟩
      exact ⟨hinj, hadj, hcol⟩
    let BadV := V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 5 => (GoodA a₂).filter fun q => q j = z
    have hBadV_le : BadV.card ≤ 25 * t * d ^ 3 :=
      rK5_badV_le c G hreg (GoodA a₂) V1 a₂ hcardV1 hGoodA2
    let BadC := C1.biUnion fun col => k5Edges.biUnion fun e => (GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col
    have hBadC_le : BadC.card ≤ 81 * n * t ^ 2 * d ^ 2 :=
      rK5_badC_le c G hreg (GoodA a₂) C1 a₂ hcardC1 hGoodA2
    have hrem_ne : (GoodA a₂ \ (BadV ∪ BadC)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_sdiff_add_card_inter (GoodA a₂) (BadV ∪ BadC)
      have h2 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodA a₂))).trans (Finset.card_union_le BadV BadC)
      dsimp only [H, H_thresh] at hH2
      omega
    rcases hrem_ne with ⟨q₂, hq2_mem⟩
    rcases Finset.mem_sdiff.mp hq2_mem with ⟨hq2, hq2_not⟩
    rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2_col⟩
    rcases (Finset.mem_filter.mp hq1G).2 with ⟨hinj1, _, _, hrain1⟩
    rcases (Finset.mem_filter.mp hq2G).2 with ⟨hinj2, _, _, hrain2⟩
    let g₁ : Fin 5 ↪ Fin n := ⟨q₁, hinj1⟩
    let g₂ : Fin 5 ↪ Fin n := ⟨q₂, hinj2⟩
    have hC1_sub := (hgood_emb q₁ hq1G).2; rw [hq1_col] at hC1_sub
    have hC2_sub := (hgood_emb q₂ hq2G).2; rw [hq2_col] at hC2_sub
    have hdisjV12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj2⟩
      apply hq2_not; apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨q₁ j₁, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq2, hj2⟩⟩⟩
    have hdisjC12 : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin 5)) g₁)
        (edgeColorSet c (⊤ : SimpleGraph (Fin 5)) g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · have hmem : ∀ (q : Fin 5 → Fin n) (aq : Fin m),
              c.color (q 3) (q 4) = aq → aq ∈ W → col ∈ C0 →
              col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin 5)) q →
              ∃ e ∈ k5Edges, c.color (q e.1) (q e.2) = col := by
            intro q aq hqa haW hcolC0 hm
            rcases Finset.mem_image.mp hm with ⟨e, he, hce⟩
            refine Sym2.ind (fun u v huv heq => ?_) e he hce
            change c.color (q u) (q v) = col at heq
            have hne : u ≠ v := by simpa [SimpleGraph.top_adj] using SimpleGraph.mem_edgeFinset.mp huv
            by_cases h34 : s(u, v) = s(3, 4)
            · exfalso
              have hca : col = aq := by
                rw [← heq]; rcases Sym2.eq_iff.mp h34 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hqa
                · rw [c.symm]; exact hqa
              exact (Finset.mem_sdiff.mp hcolC0).2 (hca ▸ haW)
            · rcases k5Edges_or u v hne h34 with h | h
              · exact ⟨(u, v), h, heq⟩
              · exact ⟨(v, u), h, (c.symm _ _).trans heq⟩
          rcases hmem q₁ a₁ hq1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) h1C0 hc1 with ⟨e1, he1, hc_e1⟩
          rcases hmem q₂ a₂ hq2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) h2C0 hc2 with ⟨e2, he2, hc_e2⟩
          apply hq2_not; apply Finset.mem_union_right
          have hm1 : col ∈ C1 := Finset.mem_image.mpr ⟨e1, he1, hc_e1⟩
          have hm2 : q₂ ∈ k5Edges.biUnion fun e => (GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col := by
            rw [Finset.mem_biUnion]
            exact ⟨e2, he2, Finset.mem_filter.mpr ⟨hq2, hc_e2⟩⟩
          dsimp only [BadC]; rw [Finset.mem_biUnion]
          exact ⟨col, hm1, hm2⟩
    exact not_two_disjoint_completions_in_same_block c (⊤ : SimpleGraph (Fin 5)) f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ hrain1 hrain2 hdisjV12
      (hgood_emb q₁ hq1G).1 (hgood_emb q₂ hq2G).1 hC1_sub hC2_sub hdisjC12
  have hTM : H_thresh ≤ n * t * d ^ 3 := by
    have h1 : 25 * t * d ^ 3 + 81 * n * t ^ 2 * d ^ 2 = (25 * u + 81 * n) * (t ^ 2 * d ^ 2) := by
      rw [show d = u * t from rfl]; ring
    have h2 : n * t * d ^ 3 = (n * u) * (t ^ 2 * d ^ 2) := by
      rw [show d = u * t from rfl]; ring
    dsimp [H_thresh]; rw [h1, h2]
    apply Nat.mul_le_mul_right
    have ht25 : 25 ≤ t := by
      calc 25 ≤ 1000 * 1 ^ 2 := by norm_num
        _ ≤ 1000 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 2)
        _ ≤ t := ht
    have h25 : 25 * u ≤ n := by
      calc 25 * u ≤ 25 * m := Nat.mul_le_mul_left _ hu_le
        _ ≤ t * m := Nat.mul_le_mul_right _ ht25
        _ = m * t := mul_comm _ _
        _ ≤ m * t + 1 := Nat.le_succ _
        _ = n := hn.symm
    calc 25 * u + 81 * n ≤ n + 81 * n := Nat.add_le_add_right h25 _
      _ = 82 * n := by ring
      _ ≤ u * n := Nat.mul_le_mul_right _ hu82
      _ = n * u := mul_comm _ _
  rw [← hsum_H]
  exact sum_completions_le_of_no_two_heavy B hcardB hdisjC H (n * t * d ^ 3) H_thresh
    (fun _ a _ => hH_cap a) hno2 hTM

private lemma rK5_good_lower_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (VM : Finset (Fin n)) (hcardVM : VM.card ≤ s * 5) :
    let G := colorSubgraph c C0
    let d := C0.card * t
    let K5e := Finset.univ.filter fun q : Fin 5 → Fin n =>
      G.Adj (q 0) (q 1) ∧ G.Adj (q 0) (q 2) ∧ G.Adj (q 1) (q 2) ∧
      G.Adj (q 0) (q 3) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 2) (q 3) ∧
      G.Adj (q 0) (q 4) ∧ G.Adj (q 1) (q 4) ∧ G.Adj (q 2) (q 4)
    let Good := Finset.univ.filter fun q : Fin 5 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 5, q i ∉ VM) ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 5, a₁ ≠ b₁ → a₂ ≠ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    K5e.card ≤ Good.card + n * d ^ 3 + 25 * s * n ^ 4 + 45 * (n * t * d ^ 3) := by
  intro G d K5e Good
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hadj_of_k5e : ∀ q ∈ K5e, ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ s(3, 4) → G.Adj (q a) (q b) := by
    intro q hq a b hab hs
    rcases (Finset.mem_filter.mp hq).2 with ⟨h01, h02, h12, h03, h13, h23, h04, h14, h24⟩
    fin_cases a <;> fin_cases b <;> first
      | exact (hab rfl).elim | exact (hs rfl).elim | exact (hs Sym2.eq_swap).elim
      | assumption | exact G.symm.symm _ _ (by assumption)
  have hinj_of_k5e : ∀ q ∈ K5e, q 3 ≠ q 4 → Function.Injective q := by
    intro q hq h34 a b hab; by_contra hne
    by_cases hs : s(a, b) = s(3, 4)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h34 hab
      · exact h34 hab.symm
    · exact G.ne_of_adj (hadj_of_k5e q hq a b hne hs) hab
  let B_ni := K5e.filter fun q => q 3 = q 4
  have hBni_le : B_ni.card ≤ n * d ^ 3 := by
    let S := Finset.univ.sigma fun x0 : Fin n => (G.neighborFinset x0 ×ˢ G.neighborFinset x0) ×ˢ G.neighborFinset x0
    have hle : B_ni.card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨q 0, ((q 1, q 2), q 3)⟩)
        (fun q hq => by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h01, h02, _, h03, _, _, _, _, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_product.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h01,
             (SimpleGraph.mem_neighborFinset _ _ _).mpr h02⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr h03⟩⟩)
        (fun q₁ h₁ q₂ h₂ heq => by
          have h1e : q₁ 3 = q₁ 4 := (Finset.mem_filter.mp h₁).2
          have h2e : q₂ 3 = q₂ 4 := (Finset.mem_filter.mp h₂).2
          rcases Sigma.mk.inj heq with ⟨h0, h⟩; replace h := eq_of_heq h
          funext i; fin_cases i
          · exact h0
          · exact congrArg (fun x => x.1.1) h
          · exact congrArg (fun x => x.1.2) h
          · exact congrArg Prod.snd h
          · exact h1e.symm.trans ((congrArg Prod.snd h).trans h2e))
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have h1 : ∀ x0 : Fin n, ((G.neighborFinset x0 ×ˢ G.neighborFinset x0) ×ˢ G.neighborFinset x0).card = d ^ 3 := fun x0 => by
      rw [Finset.card_product, Finset.card_product, hreg x0]; ring
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  let B_vm := Finset.univ.filter fun q : Fin 5 → Fin n => ∃ j : Fin 5, q j ∈ VM
  have hBvm_le : B_vm.card ≤ 25 * s * n ^ 4 := by
    have h1 := card_hits_VM_le (n := n) (v := 5) VM (by decide)
    calc B_vm.card ≤ 5 * VM.card * n ^ 4 := by simpa using h1
      _ ≤ 5 * (s * 5) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardVM)
      _ = 25 * s * n ^ 4 := by ring
  let P_dc := k5AllEdges.powersetCard 2
  let B_dc := P_dc.biUnion fun S => K5e.filter fun q =>
    q 3 ≠ q 4 ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)
  have hBdc_le : B_dc.card ≤ 45 * (n * t * d ^ 3) := by
    have hpair : ∀ e₁ ∈ k5AllEdges, ∀ e₂ ∈ k5AllEdges, e₁ ≠ e₂ →
        (K5e.filter fun q => q 3 ≠ q 4 ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)).card ≤
        n * t * d ^ 3 := by
      intro ⟨a, b⟩ h1 ⟨p, q'⟩ h2 hne
      rcases split_distinct_edge (k5AllEdges_ne (p, q') h2) (k5AllEdges_sym2_ne (a, b) h1 (p, q') h2 hne)
        with ⟨x0, x1, y0, y1, hs1, hs2, hx0, hx1, hy0⟩
      rcases k5_fin5_star_order y1 with ⟨i0, i1, i2, i3, h01, h02, h12, h03, h13, h23, huniq, hs01, hs02, hs03⟩
      exact card_fin5_tree_colmatch_le c G hreg _ i0 i1 i2 i3 y1 h01 h02 h12 h03 h13 h23 huniq
        i0 i0 x0 x1 y0 (Or.inl rfl) (Or.inl rfl) hx0.symm hx1.symm hy0.symm
        (fun q hq => let hqK := (Finset.mem_filter.mp hq).1
          ⟨hadj_of_k5e q hqK i0 i1 h01 hs01, hadj_of_k5e q hqK i0 i2 h02 hs02, hadj_of_k5e q hqK i0 i3 h03 hs03⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqK, h34, hc⟩
          refine ⟨fun h => hy0 (hinj_of_k5e q hqK h34 h), ?_⟩
          have c1 : c.color (q x0) (q x1) = c.color (q a) (q b) := by
            rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
          have c2 : c.color (q y0) (q y1) = c.color (q p) (q q') := by
            rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
          rw [c1, c2]; exact hc.symm)
    calc B_dc.card ≤ ∑ S ∈ P_dc, n * t * d ^ 3 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS => by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨e1, e2, he_ne, rfl⟩
            have hSsub := (Finset.mem_powersetCard.mp hS).1
            refine (Finset.card_le_card fun q hq => ?_).trans (hpair e1 (hSsub (by simp)) e2 (hSsub (by simp)) he_ne)
            rcases Finset.mem_filter.mp hq with ⟨hqK, h34, a, ha, b, hb, hab, hcol⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact Finset.mem_filter.mpr ⟨hqK, h34, hcol⟩
            · exact Finset.mem_filter.mpr ⟨hqK, h34, hcol.symm⟩
            · exact (hab rfl).elim)
      _ = 45 * (n * t * d ^ 3) := by
            rw [Finset.sum_const, smul_eq_mul, show P_dc.card = 45 from k5AllEdges_powerset2_card]
  have hcov : K5e ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro q hqK
    by_cases h34 : q 3 = q 4
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqK, h34⟩))
    · have hinj := hinj_of_k5e q hqK h34
      by_cases hvm : ∀ j : Fin 5, q j ∉ VM
      · by_cases hrainq : ∀ a₁ b₁ a₂ b₂ : Fin 5, a₁ ≠ b₁ → a₂ ≠ b₂ →
            c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hvm, hadj_of_k5e q hqK, hrainq⟩)
        · push Not at hrainq; rcases hrainq with ⟨a1, b1, a2, b2, h1ne, h2ne, hcc, hsne⟩
          rcases k5AllEdges_canon a1 b1 h1ne with ⟨e1, he1, hs1⟩
          rcases k5AllEdges_canon a2 b2 h2ne with ⟨e2, he2, hs2⟩
          have hene : e1 ≠ e2 := fun h => hsne (hs1.symm.trans (by rw [h, hs2]))
          have hc12 : c.color (q e1.1) (q e1.2) = c.color (q e2.1) (q e2.2) := by
            have p1 : c.color (q e1.1) (q e1.2) = c.color (q a1) (q b1) := by
              rcases Sym2.eq_iff.mp hs1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
            have p2 : c.color (q e2.1) (q e2.2) = c.color (q a2) (q b2) := by
              rcases Sym2.eq_iff.mp hs2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
            rw [p1, p2]; exact hcc
          apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨{e1, e2},
            Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
              Finset.card_pair hene⟩,
            Finset.mem_filter.mpr ⟨hqK, h34, e1, by simp, e2, by simp, hene, hc12⟩⟩
      · push Not at hvm; rcases hvm with ⟨j, hj⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)))
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  omega

private lemma rK5_hpoly_pos (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 < (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) ^ 2 -
        (29 * (u0 + 1) + 1010) ^ 2 * ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) := by
  have heq : (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) ^ 2 -
      (29 * (u0 + 1) + 1010) ^ 2 * ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) =
      1104025034715 + 56067820718 * u0 + 947453407 * u0 ^ 2 + 5528232 * u0 ^ 3 + 4852 * u0 ^ 4 := by ring
  rw [heq]
  have h1 : 0 ≤ 56067820718 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 947453407 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  have h3 : 0 ≤ 5528232 * u0 ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hu0 3)
  have h4 : 0 ≤ 4852 * u0 ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hu0 4)
  linarith

private lemma rK5_hcross1_nn (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 ≤ 2 * (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) * (28 * (u0 + 1) + 2047) -
        (29 * (u0 + 1) + 1010) ^ 2 * (u0 + 1 + 47) -
        2 * (29 * (u0 + 1) + 1010) * ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) := by
  have heq : 2 * (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) * (28 * (u0 + 1) + 2047) -
      (29 * (u0 + 1) + 1010) ^ 2 * (u0 + 1 + 47) -
      2 * (29 * (u0 + 1) + 1010) * ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) =
      4310119014 + 167342051 * u0 + 1991998 * u0 ^ 2 + 7053 * u0 ^ 3 := by ring
  rw [heq]
  have h1 : 0 ≤ 167342051 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 1991998 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  have h3 : 0 ≤ 7053 * u0 ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hu0 3)
  linarith

private lemma rK5_hcross2_nn (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 ≤ (28 * (u0 + 1) + 2047) ^ 2 + 2 * (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) -
        ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) -
        2 * (29 * (u0 + 1) + 1010) * (u0 + 1 + 47) := by
  have heq : (28 * (u0 + 1) + 2047) ^ 2 + 2 * (171 * (u0 + 1) ^ 2 + 28703 * (u0 + 1) + 1047532) -
      ((29 * (u0 + 1) + 1010) * (u0 + 1 + 47) + 729 * (u0 + 1)) -
      2 * (29 * (u0 + 1) + 1010) * (u0 + 1 + 47) =
      6308092 + 166268 * u0 + 1039 * u0 ^ 2 := by ring
  rw [heq]
  have h1 : 0 ≤ 166268 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 1039 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  linarith

private lemma rK5_marg_lt {m r s u : ℕ} (hr : 1 ≤ r) (hm : 39 * r + 1000 ≤ m)
    (hs_lt : s < r) (hu_eq : u = m - 10 * s) :
    u ^ 3 * (s + 48) + 729 * s * u ^ 2 < (2 * u - m - 1) ^ 2 * (3 * u - 2 * m - 2) ^ 2 := by
  suffices h : ((u ^ 3 * (s + 48) + 729 * s * u ^ 2 : ℕ) : ℤ) <
      (((2 * u - m - 1) ^ 2 * (3 * u - 2 * m - 2) ^ 2 : ℕ) : ℤ) by exact_mod_cast h
  have hu_z : (u : ℤ) = (m : ℤ) - 10 * s := by omega
  have h2_z : ((2 * u - m - 1 : ℕ) : ℤ) = 2 * (u : ℤ) - m - 1 := by omega
  have h3_z : ((3 * u - 2 * m - 2 : ℕ) : ℤ) = 3 * (u : ℤ) - 2 * m - 2 := by omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [h2_z, h3_z, hu_z]
  set a : ℤ := (m : ℤ) - 39 * r - 1000
  set b : ℤ := (r : ℤ) - 1 - s
  have ha0 : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hm_eq : (m : ℤ) = 39 * r + 1000 + a := by omega
  have hs_eq : (s : ℤ) = r - 1 - b := by omega
  have hX : 2 * ((m : ℤ) - 10 * s) - m - 1 = 19 * r + 1019 + a + 20 * b := by linarith
  have hY : 3 * ((m : ℤ) - 10 * s) - 2 * m - 2 = 9 * r + 1028 + a + 30 * b := by linarith
  have hU : (m : ℤ) - 10 * s = 29 * r + 1010 + a + 10 * b := by linarith
  rw [hX, hY, hU, hs_eq]
  set c0 : ℤ := a + 10 * b
  have hc0 : 0 ≤ c0 := by linarith
  have hU_eq : 29 * (r : ℤ) + 1010 + a + 10 * b = 29 * r + 1010 + c0 := by ring
  rw [hU_eq]
  have hLHS_le : (29 * (r : ℤ) + 1010 + c0) ^ 3 * (r - 1 - b + 48) + 729 * (r - 1 - b) * (29 * r + 1010 + c0) ^ 2 ≤
      (29 * r + 1010 + c0) ^ 2 * ((29 * r + 1010 + c0) * (r + 47) + 729 * r) := by
    have hfac : (29 * (r : ℤ) + 1010 + c0) ^ 3 * (r - 1 - b + 48) + 729 * (r - 1 - b) * (29 * r + 1010 + c0) ^ 2 =
        (29 * r + 1010 + c0) ^ 2 * ((29 * r + 1010 + c0) * (r + 47 - b) + 729 * (r - 1 - b)) := by ring
    rw [hfac]
    exact mul_le_mul_of_nonneg_left (by
      have h1 : (29 * (r : ℤ) + 1010 + c0) * (r + 47 - b) ≤ (29 * r + 1010 + c0) * (r + 47) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith) (sq_nonneg _)
  have hRHS_ge : ((19 * (r : ℤ) + 1019 + c0) * (9 * r + 1028 + c0)) ^ 2 ≤
      (19 * r + 1019 + a + 20 * b) ^ 2 * (9 * r + 1028 + a + 30 * b) ^ 2 := by
    have h1 : (19 * (r : ℤ) + 1019 + c0) * (9 * r + 1028 + c0) ≤
        (19 * r + 1019 + a + 20 * b) * (9 * r + 1028 + a + 30 * b) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h2 := pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) h1 2
    linarith [show ((19 * (r : ℤ) + 1019 + a + 20 * b) * (9 * r + 1028 + a + 30 * b)) ^ 2 =
      (19 * r + 1019 + a + 20 * b) ^ 2 * (9 * r + 1028 + a + 30 * b) ^ 2 by ring]
  have hstep1 : 0 < ((19 * (r : ℤ) + 1019 + c0) * (9 * r + 1028 + c0)) ^ 2 -
      (29 * r + 1010 + c0) ^ 2 * ((29 * r + 1010 + c0) * (r + 47) + 729 * r) := by
    have hA : (19 * (r : ℤ) + 1019 + c0) * (9 * r + 1028 + c0) =
        171 * r ^ 2 + 28703 * r + 1047532 + (28 * r + 2047) * c0 + c0 ^ 2 := by ring
    rw [hA]
    have hr_u : (r : ℤ) = ((r : ℤ) - 1) + 1 := by ring
    have hu0 : 0 ≤ (r : ℤ) - 1 := by linarith
    have hpoly : 0 < (171 * (r : ℤ) ^ 2 + 28703 * r + 1047532) ^ 2 -
        (29 * r + 1010) ^ 2 * ((29 * r + 1010) * (r + 47) + 729 * r) := by
      rw [hr_u]; exact rK5_hpoly_pos ((r : ℤ) - 1) hu0
    have hcross1 : 0 ≤ 2 * (171 * (r : ℤ) ^ 2 + 28703 * r + 1047532) * (28 * r + 2047) -
        (29 * r + 1010) ^ 2 * (r + 47) - 2 * (29 * r + 1010) * ((29 * r + 1010) * (r + 47) + 729 * r) := by
      rw [hr_u]; exact rK5_hcross1_nn ((r : ℤ) - 1) hu0
    have hcross2 : 0 ≤ (28 * (r : ℤ) + 2047) ^ 2 + 2 * (171 * r ^ 2 + 28703 * r + 1047532) -
        ((29 * r + 1010) * (r + 47) + 729 * r) - 2 * (29 * r + 1010) * (r + 47) := by
      rw [hr_u]; exact rK5_hcross2_nn ((r : ℤ) - 1) hu0
    have hcross3 : 0 ≤ 2 * (28 * (r : ℤ) + 2047) - (r + 47) := by linarith
    have hexp : (171 * (r : ℤ) ^ 2 + 28703 * r + 1047532 + (28 * r + 2047) * c0 + c0 ^ 2) ^ 2 -
        (29 * r + 1010 + c0) ^ 2 * ((29 * r + 1010 + c0) * (r + 47) + 729 * r) =
        ((171 * r ^ 2 + 28703 * r + 1047532) ^ 2 - (29 * r + 1010) ^ 2 * ((29 * r + 1010) * (r + 47) + 729 * r)) +
        c0 * (2 * (171 * r ^ 2 + 28703 * r + 1047532) * (28 * r + 2047) -
          (29 * r + 1010) ^ 2 * (r + 47) - 2 * (29 * r + 1010) * ((29 * r + 1010) * (r + 47) + 729 * r)) +
        c0 ^ 2 * ((28 * r + 2047) ^ 2 + 2 * (171 * r ^ 2 + 28703 * r + 1047532) -
          ((29 * r + 1010) * (r + 47) + 729 * r) - 2 * (29 * r + 1010) * (r + 47)) +
        c0 ^ 3 * (2 * (28 * r + 2047) - (r + 47)) + c0 ^ 4 := by ring
    rw [hexp]
    have ht1 := mul_nonneg hc0 hcross1
    have ht2 := mul_nonneg (sq_nonneg c0) hcross2
    have ht3 := mul_nonneg (pow_nonneg hc0 3) hcross3
    have ht4 : 0 ≤ c0 ^ 4 := pow_nonneg hc0 4
    linarith
  linarith

private lemma rK5_arith_lt {n m t r s u : ℕ}
    (hn_def : n = m * t + 1) (hr : 1 ≤ r) (hm : 39 * r + 1000 ≤ m)
    (hs_lt : s < r) (hu_eq : u = m - 10 * s) (ht : 1000 * m ^ 2 ≤ t) :
    let d := u * t
    let H_thresh := 25 * t * d ^ 3 + 81 * n * t ^ 2 * d ^ 2
    (n * d ^ 2) * (s * (n * t * d ^ 3) + s * 9 * H_thresh + n * d ^ 3 +
      25 * s * n ^ 4 + 45 * (n * t * d ^ 3)) <
    (n * d * (2 * d - n) * (3 * d - 2 * n)) ^ 2 := by
  intro d H_thresh
  have hm_pos : 1 ≤ m := by omega
  have hu_ge : 29 * r + 1010 ≤ u := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 1000 * 1 ^ 2 := by norm_num
      _ ≤ 1000 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 2)
      _ ≤ t := ht
  have hn_pos : 1 ≤ n := by omega
  have hmarg_nat := rK5_marg_lt hr hm hs_lt hu_eq
  have hR : ((n : ℝ) * (d : ℝ) ^ 2) *
      ((s : ℝ) * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3) + (s : ℝ) * 9 * (H_thresh : ℝ) +
       (n : ℝ) * (d : ℝ) ^ 3 + 25 * (s : ℝ) * (n : ℝ) ^ 4 + 45 * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3)) <
      ((n : ℝ) * (d : ℝ) * ((2 * d - n : ℕ) : ℝ) * ((3 * d - 2 * n : ℕ) : ℝ)) ^ 2 := by
    have hd_r : (d : ℝ) = (u : ℝ) * (t : ℝ) := by exact_mod_cast (rfl : d = u * t)
    have hdiv_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6 := by positivity
    have hstep1 : ((n : ℝ) * (d : ℝ) ^ 2) *
        ((s : ℝ) * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3) + (s : ℝ) * 9 * (H_thresh : ℝ) +
         (n : ℝ) * (d : ℝ) ^ 3 + 25 * (s : ℝ) * (n : ℝ) ^ 4 + 45 * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3)) =
        (((u : ℝ) ^ 3 * ((s : ℝ) + 45) + 729 * (s : ℝ) * (u : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) +
         225 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 5 * (t : ℝ) ^ 6 +
         (n : ℝ) ^ 2 * (u : ℝ) ^ 5 * (t : ℝ) ^ 5 +
         25 * (s : ℝ) * (n : ℝ) ^ 5 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) := by
      dsimp [H_thresh]; push_cast; rw [hd_r]; ring
    have hnt : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_def
    have ht_ge : (1000 : ℝ) * (m : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht
    have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show s ≤ m by omega)
    have hmu : (m : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast (show m ≤ 2 * u by omega)
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    have hnm : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul hm1 ht1 (by norm_num) (by linarith)
      linarith
    have hB1 : 225 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 5 * (t : ℝ) ^ 6 ≤
        (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
      have h225 : 225 * (s : ℝ) ≤ (n : ℝ) := by
        have h1 : 225 * (m : ℝ) ≤ 1000 * (m : ℝ) ^ 2 := by
          calc 225 * (m : ℝ) ≤ 1000 * (m : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = (1000 * (m : ℝ)) * 1 := by ring
            _ ≤ (1000 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 (by positivity)
            _ = 1000 * (m : ℝ) ^ 2 := by ring
        have h2 : (t : ℝ) ≤ (m : ℝ) * (t : ℝ) := le_mul_of_one_le_left (by positivity) hm1
        linarith [mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 225)]
      calc 225 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 5 * (t : ℝ) ^ 6
          = (225 * (s : ℝ)) * ((n : ℝ) * (u : ℝ) ^ 5 * (t : ℝ) ^ 6) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) * (u : ℝ) ^ 5 * (t : ℝ) ^ 6) := mul_le_mul_of_nonneg_right h225 (by positivity)
        _ = (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by ring
    have hB2 : (n : ℝ) ^ 2 * (u : ℝ) ^ 5 * (t : ℝ) ^ 5 ≤
        (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
      calc (n : ℝ) ^ 2 * (u : ℝ) ^ 5 * (t : ℝ) ^ 5
          = 1 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 5 * (t : ℝ) ^ 5) := by ring
        _ ≤ (t : ℝ) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 5 * (t : ℝ) ^ 5) := mul_le_mul_of_nonneg_right ht1 (by positivity)
        _ = (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by ring
    have hB3 : 25 * (s : ℝ) * (n : ℝ) ^ 5 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤
        (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
      have hn3 : (n : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3 := by
        calc (n : ℝ) ^ 3 ≤ (2 * (m : ℝ) * (t : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hnm 3
          _ = 8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3 := by ring
      have h1600 : 1600 * (s : ℝ) ≤ (t : ℝ) := by
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        calc 1600 * (s : ℝ) ≤ 1600 * (m : ℝ) := mul_le_mul_of_nonneg_left hsm (by norm_num)
          _ ≤ (1000 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 1000 * (m : ℝ) ^ 2 := by ring
          _ ≤ (t : ℝ) := ht_ge
      have h200 : 200 * (s : ℝ) * (m : ℝ) ^ 3 ≤ (u : ℝ) ^ 3 * (t : ℝ) := by
        have hu3 : ((m : ℝ) / 2) ^ 3 ≤ (u : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        calc 200 * (s : ℝ) * (m : ℝ) ^ 3
            = (1600 * (s : ℝ)) * ((m : ℝ) / 2) ^ 3 := by ring
          _ ≤ (t : ℝ) * (u : ℝ) ^ 3 := mul_le_mul h1600 hu3 (by positivity) (by positivity)
          _ = (u : ℝ) ^ 3 * (t : ℝ) := mul_comm _ _
      have h25 : 25 * (s : ℝ) * (n : ℝ) ^ 3 ≤ (u : ℝ) ^ 3 * (t : ℝ) ^ 4 := by
        calc 25 * (s : ℝ) * (n : ℝ) ^ 3
            ≤ 25 * (s : ℝ) * (8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3) :=
              mul_le_mul_of_nonneg_left hn3 (by positivity)
          _ = (200 * (s : ℝ) * (m : ℝ) ^ 3) * (t : ℝ) ^ 3 := by ring
          _ ≤ ((u : ℝ) ^ 3 * (t : ℝ)) * (t : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_right h200 (by positivity)
          _ = (u : ℝ) ^ 3 * (t : ℝ) ^ 4 := by ring
      calc 25 * (s : ℝ) * (n : ℝ) ^ 5 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2
          = (25 * (s : ℝ) * (n : ℝ) ^ 3) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) := by ring
        _ ≤ ((u : ℝ) ^ 3 * (t : ℝ) ^ 4) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right h25 (by positivity)
        _ = (u : ℝ) ^ 3 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by ring
    have hLHS_ub : ((n : ℝ) * (d : ℝ) ^ 2) *
        ((s : ℝ) * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3) + (s : ℝ) * 9 * (H_thresh : ℝ) +
         (n : ℝ) * (d : ℝ) ^ 3 + 25 * (s : ℝ) * (n : ℝ) ^ 4 + 45 * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ 3)) ≤
        ((u ^ 3 * (s + 48) + 729 * s * u ^ 2 : ℕ) : ℝ) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
      rw [hstep1]; push_cast; linarith
    have h2d_lb : ((2 * u - m - 1 : ℕ) : ℝ) * (t : ℝ) ≤ ((2 * d - n : ℕ) : ℝ) := by
      have hsub : (2 * u - m - 1) * t ≤ 2 * d - n := by
        have h1 : (2 * u - m - 1) * t + (m + 1) * t = 2 * d := by
          rw [← add_mul, show (2 * u - m - 1) + (m + 1) = 2 * u by omega]; dsimp [d]; ring
        have hnt_le : n ≤ (m + 1) * t := by
          rw [hn_def, show (m + 1) * t = m * t + t by ring]; omega
        omega
      exact_mod_cast hsub
    have h3d_lb : ((3 * u - 2 * m - 2 : ℕ) : ℝ) * (t : ℝ) ≤ ((3 * d - 2 * n : ℕ) : ℝ) := by
      have hsub : (3 * u - 2 * m - 2) * t ≤ 3 * d - 2 * n := by
        have h1 : (3 * u - 2 * m - 2) * t + (2 * m + 2) * t = 3 * d := by
          rw [← add_mul, show (3 * u - 2 * m - 2) + (2 * m + 2) = 3 * u by omega]; dsimp [d]; ring
        have h2nt_le : 2 * n ≤ (2 * m + 2) * t := by
          rw [hn_def, show (2 * m + 2) * t = 2 * (m * t) + 2 * t by ring]; omega
        omega
      exact_mod_cast hsub
    have hRHS_lb : (((2 * u - m - 1) ^ 2 * (3 * u - 2 * m - 2) ^ 2 : ℕ) : ℝ) *
        ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6) ≤
        ((n : ℝ) * (d : ℝ) * ((2 * d - n : ℕ) : ℝ) * ((3 * d - 2 * n : ℕ) : ℝ)) ^ 2 := by
      have hstepR : ((n : ℝ) * (d : ℝ) * ((2 * d - n : ℕ) : ℝ) * ((3 * d - 2 * n : ℕ) : ℝ)) ^ 2 =
          ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) *
          (((2 * d - n : ℕ) : ℝ) ^ 2 * ((3 * d - 2 * n : ℕ) : ℝ) ^ 2) := by rw [hd_r]; ring
      rw [hstepR]; simp only [Nat.cast_mul, Nat.cast_pow]
      have hsq2 := pow_le_pow_left₀ (by positivity) h2d_lb 2
      have hsq3 := pow_le_pow_left₀ (by positivity) h3d_lb 2
      have hprod := mul_le_mul hsq2 hsq3 (by positivity) (by positivity)
      calc ((2 * u - m - 1 : ℕ) : ℝ) ^ 2 * ((3 * u - 2 * m - 2 : ℕ) : ℝ) ^ 2 *
              ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 6)
          = ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) *
              ((((2 * u - m - 1 : ℕ) : ℝ) * (t : ℝ)) ^ 2 * (((3 * u - 2 * m - 2 : ℕ) : ℝ) * (t : ℝ)) ^ 2) := by ring
        _ ≤ ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) *
              (((2 * d - n : ℕ) : ℝ) ^ 2 * ((3 * d - 2 * n : ℕ) : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
    have hmarg_R : ((u ^ 3 * (s + 48) + 729 * s * u ^ 2 : ℕ) : ℝ) <
        (((2 * u - m - 1) ^ 2 * (3 * u - 2 * m - 2) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmarg_nat
    exact lt_of_le_of_lt hLHS_ub (lt_of_lt_of_le (mul_lt_mul_of_pos_right hmarg_R hdiv_pos) hRHS_lb)
  exact_mod_cast hR

/-- **`r K₅` for ALL `r ≥ 1` at `m ≥ 39 * r + 1000`** (beats Wave 12 `40r + 441` for all `r ≥ 560`;
breaks Turán slope `4` down to `3.9`). -/
theorem hasBalancedRainbowPropertyAt_r_K5_39r {r m : ℕ} (hr : 1 ≤ r) (hm : 39 * r + 1000 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))) m := by
  refine ⟨1000 * m ^ 2, fun t ht c => ?_⟩
  let n := m * t + 1
  have hn_def : n = m * t + 1 := rfl
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin 5)) r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c _ h)
  rcases exists_maximal_disjointCopies c (⊤ : SimpleGraph (Fin 5)) hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let W : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i)
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  have hK5_edges : (⊤ : SimpleGraph (Fin 5)).edgeFinset.card = 10 := by decide
  have hcardW : W.card = s * 10 := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (edgeColorSet c (⊤ : SimpleGraph (Fin 5)) (f i)).card
        = ∑ _i : Fin s, 10 := Finset.sum_congr rfl fun i _ => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK5_edges]
      _ = s * 10 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardVM : VM.card ≤ s * 5 :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, 5 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * 5 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set u := C0.card
  have hu_eq : u = m - 10 * s := by
    have h : u + W.card = m := by
      simpa [u, C0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    omega
  have hm_pos : 1 ≤ m := by omega
  have hu_ge : 29 * r + 1010 ≤ u := by omega
  have hu82 : 82 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 1000 * 1 ^ 2 := by norm_num
      _ ≤ 1000 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 2)
      _ ≤ t := ht
  let G := colorSubgraph c C0
  let d := u * t
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hUB := rK5_good_upper_bound c hn_def ht f hrain hdisjV hdisjC hmax hu82 hm_pos
  have hLB := rK5_good_lower_bound c C0 VM hcardVM
  have hK5e_lb := card_hom_K5MinusEdge_regular_ge G hreg
  set H_thresh : ℕ := 25 * t * d ^ 3 + 81 * n * t ^ 2 * d ^ 2
  have htot : (n * d * (2 * d - n) * (3 * d - 2 * n)) ^ 2 ≤
      (n * d ^ 2) * (s * (n * t * d ^ 3) + s * 9 * H_thresh + n * d ^ 3 + 25 * s * n ^ 4 + 45 * (n * t * d ^ 3)) :=
    hK5e_lb.trans (Nat.mul_le_mul_left _ (by dsimp only [n, G, u, d, W, C0, VM, H_thresh] at hUB hLB ⊢; omega))
  have hrev_nat := rK5_arith_lt hn_def hr hm hs_lt hu_eq ht
  exact not_lt_of_ge htot hrev_nat

/-- Direct `FormalConjectures` bridge for `r K₅` at `m ≥ 39 * r + 1000`. -/
theorem fc_hasRainbow_r_K5_39r {r m : ℕ} (hr : 1 ≤ r) (hm : 39 * r + 1000 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K5_39r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-! ### 2. `r K₄⁻` (Diamond): Breaking Slope `2 → 1.60` (`8r + 100`) -/

private lemma rK4m_good_upper_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 64 * m ^ 3 ≤ t)
    (f : Fin s → (Fin 4 ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin 4, graphK4Minus.Adj u₁ v₁ → graphK4Minus.Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c graphK4Minus (f i)) (edgeColorSet c graphK4Minus (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c graphK4Minus (s + 1))
    (hu17 : 17 ≤ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s => edgeColorSet c graphK4Minus (f i))).card)
    (hm_pos : 1 ≤ m) :
    let W := Finset.univ.biUnion fun i : Fin s => edgeColorSet c graphK4Minus (f i)
    let C0 := Finset.univ \ W
    let VM := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
    let G := colorSubgraph c C0
    let d := C0.card * t
    let Good := Finset.univ.filter fun q : Fin 4 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 4, q i ∉ VM) ∧
      (G.Adj (q 0) (q 2) ∧ G.Adj (q 2) (q 1) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 3) (q 0)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 4, graphK4Minus.Adj a₁ b₁ → graphK4Minus.Adj a₂ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    Good.card ≤ s * (n * t * d ^ 2) + s * 4 * (16 * t * d ^ 2 + 16 * n * t ^ 2 * d) := by
  intro W C0 VM G d Good
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c graphK4Minus (f i)
  have hK4m_edges : graphK4Minus.edgeFinset.card = 5 := by decide
  have hcardB : ∀ i : Fin s, (B i).card = 5 := fun i => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK4m_edges]
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  set u := C0.card
  have hu_le : u ≤ m := by simpa [Fintype.card_fin] using C0.card_le_univ
  have hgood_emb : ∀ (q : Fin 4 → Fin n), q ∈ Good →
      (∀ i : Fin s, Disjoint (Finset.univ.image q) (Finset.univ.image (f i))) ∧
      edgeColorSet c graphK4Minus q ⊆ insert (c.color (q 0) (q 1)) C0 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hnoVM, ⟨h02, h21, h13, h30⟩, _⟩
    refine ⟨fun i => ?_, fun col hcol => ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      exact hnoVM j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
    · rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hA : graphK4Minus.Adj a b := SimpleGraph.mem_edgeFinset.mp hab
      fin_cases a <;> fin_cases b <;> first
        | (exact ((by decide : ¬ graphK4Minus.Adj _ _) hA).elim)
        | exact Finset.mem_insert_self _ _
        | (change c.color (q 1) (q 0) ∈ _; rw [c.symm]; exact Finset.mem_insert_self _ _)
        | exact Finset.mem_insert_of_mem h02.2
        | exact Finset.mem_insert_of_mem h21.2
        | exact Finset.mem_insert_of_mem h13.2
        | exact Finset.mem_insert_of_mem h30.2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h02).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h21).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h13).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h30).2
  have hclose_in_W : ∀ q ∈ Good, c.color (q 0) (q 1) ∈ W := by
    intro q hq; by_contra hnotW
    have hcC0 : c.color (q 0) (q 1) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj, _, _, hrainq⟩
    exact not_disjoint_copy_in_C0 c graphK4Minus f hrain hdisjV hdisjC hmax
      ⟨q, hinj⟩ hrainq (hgood_emb q hq).1
      ((hgood_emb q hq).2.trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun q => c.color (q 0) (q 1) = a
  let H (a : Fin m) : ℕ := (GoodA a).card
  have hsum_H : ∑ a ∈ W, H a = Good.card := by
    have hdisj : (W : Set (Fin m)).PairwiseDisjoint GoodA := by
      intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [Finset.mem_biUnion, GoodA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨_, hclose_in_W q hq, hq, rfl⟩⟩
  have hH_cap : ∀ a : Fin m, H a ≤ n * t * d ^ 2 := by
    intro a
    let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
    let S := edgeA.sigma fun p => G.neighborFinset p.1 ×ˢ G.neighborFinset p.1
    have hle : (GoodA a).card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨(q 0, q 1), (q 2, q 3)⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
          rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, ⟨h02, _, _, h30⟩, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => absurd (hinj h) (by decide), hcol⟩,
            Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h02,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ h30)⟩⟩)
        (fun q₁ _ q₂ _ heq => by
          rcases Sigma.mk.inj heq with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i; fin_cases i
          · exact congrArg Prod.fst h1
          · exact congrArg Prod.snd h1
          · exact congrArg Prod.fst h2
          · exact congrArg Prod.snd h2)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
    calc ∑ p ∈ edgeA, (G.neighborFinset p.1 ×ˢ G.neighborFinset p.1).card
        = ∑ _p ∈ edgeA, d ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, hreg, sq]
      _ = n * t * d ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hE]
  let H_thresh : ℕ := 16 * t * d ^ 2 + 16 * n * t ^ 2 * d
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨q₁, hq1⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hq1G, hq1_col⟩
    let V1 : Finset (Fin n) := Finset.univ.image q₁
    let C1 : Finset (Fin m) := k4mC4Edges.image fun e => c.color (q₁ e.1) (q₁ e.2)
    have hcardV1 : V1.card ≤ 4 := Finset.card_image_le.trans (by simp)
    have hcardC1 : C1.card ≤ 4 := Finset.card_image_le.trans (by rw [k4mC4Edges_card])
    let BadV := V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 4 => (GoodA a₂).filter fun q => q j = z
    have hBadV_le : BadV.card ≤ 16 * t * d ^ 2 := by
      have hcell : ∀ (z : Fin n) (j : Fin 4), ((GoodA a₂).filter fun q => q j = z).card ≤ t * d ^ 2 := by
        intro z j
        fin_cases j
        · exact card_fin4_fixed_v_col_le c G hreg _ 0 2 3 1 (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 (Or.inl rfl) (Or.inl rfl)
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩)
        · exact card_fin4_fixed_v_col_le c G hreg _ 1 2 3 0 (by decide) (by decide) (by decide) (by decide) z a₂ 1 1 (Or.inl rfl) (Or.inl rfl)
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩)
        · exact card_fin4_fixed_v_col_le c G hreg _ 2 0 3 1 (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 (Or.inr rfl) (Or.inr (Or.inl rfl))
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩)
        · exact card_fin4_fixed_v_col_le c G hreg _ 3 0 2 1 (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 (Or.inr rfl) (Or.inr (Or.inl rfl))
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩)
      calc BadV.card ≤ ∑ z ∈ V1, ∑ j : Fin 4, t * d ^ 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z j))
        _ = V1.card * (4 * (t * d ^ 2)) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * (4 * (t * d ^ 2)) := Nat.mul_le_mul_right _ hcardV1
        _ = 16 * t * d ^ 2 := by ring
    let BadC := C1.biUnion fun col => k4mC4Edges.biUnion fun e => (GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col
    have hBadC_le : BadC.card ≤ 16 * n * t ^ 2 * d := by
      have hcell : ∀ (col : Fin m) (e : Fin 4 × Fin 4), e ∈ k4mC4Edges →
          ((GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col).card ≤ n * t ^ 2 * d := by
        intro col ⟨ea, eb⟩ he
        have hfix : ∀ q ∈ (GoodA a₂).filter fun q => c.color (q ea) (q eb) = col, q 0 ≠ q 1 ∧ c.color (q 0) (q 1) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        have hrc : (ea, eb) = (0,2) ∨ (ea, eb) = (1,2) ∨ (ea, eb) = (0,3) ∨ (ea, eb) = (1,3) := by simpa [k4mC4Edges] using he
        rcases hrc with h|h|h|h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact card_fin4_fixed_edge_col_le c G hreg _ 0 1 3 2 (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 0 1 3 2 (by decide) (by decide) (by decide) (by decide) a₂ col 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 0 1 2 3 (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 0 1 2 3 (by decide) (by decide) (by decide) (by decide) a₂ col 0 1 (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
      calc BadC.card ≤ ∑ col ∈ C1, ∑ e ∈ k4mC4Edges, n * t ^ 2 * d :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e he => hcell col e he))
        _ = C1.card * (4 * (n * t ^ 2 * d)) := by simp [Finset.sum_const, smul_eq_mul, k4mC4Edges_card]
        _ ≤ 4 * (4 * (n * t ^ 2 * d)) := Nat.mul_le_mul_right _ hcardC1
        _ = 16 * n * t ^ 2 * d := by ring
    have hrem_ne : (GoodA a₂ \ (BadV ∪ BadC)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_sdiff_add_card_inter (GoodA a₂) (BadV ∪ BadC)
      have h2 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodA a₂))).trans (Finset.card_union_le BadV BadC)
      dsimp only [H, H_thresh] at hH2
      omega
    rcases hrem_ne with ⟨q₂, hq2_mem⟩
    rcases Finset.mem_sdiff.mp hq2_mem with ⟨hq2, hq2_not⟩
    rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2_col⟩
    rcases (Finset.mem_filter.mp hq1G).2 with ⟨hinj1, _, _, hrain1⟩
    rcases (Finset.mem_filter.mp hq2G).2 with ⟨hinj2, _, _, hrain2⟩
    let g₁ : Fin 4 ↪ Fin n := ⟨q₁, hinj1⟩
    let g₂ : Fin 4 ↪ Fin n := ⟨q₂, hinj2⟩
    have hC1_sub := (hgood_emb q₁ hq1G).2; rw [hq1_col] at hC1_sub
    have hC2_sub := (hgood_emb q₂ hq2G).2; rw [hq2_col] at hC2_sub
    have hdisjV12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj2⟩
      apply hq2_not; apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨q₁ j₁, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq2, hj2⟩⟩⟩
    have hdisjC12 : Disjoint (edgeColorSet c graphK4Minus g₁) (edgeColorSet c graphK4Minus g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · have hmem : ∀ (q : Fin 4 → Fin n) (aq : Fin m),
              c.color (q 0) (q 1) = aq → aq ∈ W → col ∈ C0 →
              col ∈ edgeColorSet c graphK4Minus q →
              ∃ e ∈ k4mC4Edges, c.color (q e.1) (q e.2) = col := by
            intro q aq hqa haW hcolC0 hm
            rcases Finset.mem_image.mp hm with ⟨e, he, hce⟩
            refine Sym2.ind (fun u v huv heq => ?_) e he hce
            change c.color (q u) (q v) = col at heq
            have hA : graphK4Minus.Adj u v := SimpleGraph.mem_edgeFinset.mp huv
            by_cases h01 : s(u, v) = s(0, 1)
            · exfalso
              have hca : col = aq := by
                rw [← heq]; rcases Sym2.eq_iff.mp h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hqa
                · rw [c.symm]; exact hqa
              exact (Finset.mem_sdiff.mp hcolC0).2 (hca ▸ haW)
            · rcases k4mC4Edges_or u v hA h01 with h | h
              · exact ⟨(u, v), h, heq⟩
              · exact ⟨(v, u), h, (c.symm _ _).trans heq⟩
          rcases hmem q₁ a₁ hq1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) h1C0 hc1 with ⟨e1, he1, hc_e1⟩
          rcases hmem q₂ a₂ hq2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) h2C0 hc2 with ⟨e2, he2, hc_e2⟩
          apply hq2_not; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨col, Finset.mem_image.mpr ⟨e1, he1, hc_e1⟩,
            Finset.mem_biUnion.mpr ⟨e2, he2, Finset.mem_filter.mpr ⟨hq2, hc_e2⟩⟩⟩
    exact not_two_disjoint_completions_in_same_block c graphK4Minus f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ hrain1 hrain2 hdisjV12
      (hgood_emb q₁ hq1G).1 (hgood_emb q₂ hq2G).1 hC1_sub hC2_sub hdisjC12
  have hTM : H_thresh ≤ n * t * d ^ 2 := by
    have h1 : 16 * t * d ^ 2 + 16 * n * t ^ 2 * d = (16 * u + 16 * n) * (u * t ^ 3) := by
      rw [show d = u * t from rfl]; ring
    have h2 : n * t * d ^ 2 = (n * u) * (u * t ^ 3) := by
      rw [show d = u * t from rfl]; ring
    dsimp [H_thresh]; rw [h1, h2]
    apply Nat.mul_le_mul_right
    have ht16 : 16 ≤ t := by
      calc 16 ≤ 64 * 1 ^ 3 := by norm_num
        _ ≤ 64 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
        _ ≤ t := ht
    have h16 : 16 * u ≤ n := by
      calc 16 * u ≤ 16 * m := Nat.mul_le_mul_left _ hu_le
        _ ≤ t * m := Nat.mul_le_mul_right _ ht16
        _ = m * t := mul_comm _ _
        _ ≤ m * t + 1 := Nat.le_succ _
        _ = n := hn.symm
    calc 16 * u + 16 * n ≤ n + 16 * n := Nat.add_le_add_right h16 _
      _ = 17 * n := by ring
      _ ≤ u * n := Nat.mul_le_mul_right _ hu17
      _ = n * u := mul_comm _ _
  rw [← hsum_H]
  exact sum_completions_le_of_no_two_heavy B hcardB hdisjC H (n * t * d ^ 2) H_thresh
    (fun _ a _ => hH_cap a) hno2 hTM

private lemma rK4m_good_lower_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (VM : Finset (Fin n)) (hcardVM : VM.card ≤ s * 4) :
    let G := colorSubgraph c C0
    let d := C0.card * t
    let C4F := Finset.univ.filter fun q : Fin 4 → Fin n =>
      G.Adj (q 0) (q 2) ∧ G.Adj (q 2) (q 1) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 3) (q 0)
    let Good := Finset.univ.filter fun q : Fin 4 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 4, q i ∉ VM) ∧
      (G.Adj (q 0) (q 2) ∧ G.Adj (q 2) (q 1) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 3) (q 0)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 4, graphK4Minus.Adj a₁ b₁ → graphK4Minus.Adj a₂ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    C4F.card ≤ Good.card + 2 * (n * d ^ 2) + 16 * s * n ^ 3 + 10 * (n * t * d ^ 2) := by
  intro G d C4F Good
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hinj_c4 : ∀ q ∈ C4F, q 0 ≠ q 1 → q 2 ≠ q 3 → Function.Injective q := by
    intro q hq h01 h23 a b hab
    rcases (Finset.mem_filter.mp hq).2 with ⟨h02, h21, h13, h30⟩
    fin_cases a <;> fin_cases b <;> first
      | rfl | exact (h01 hab).elim | exact (h01 hab.symm).elim
      | exact (h23 hab).elim | exact (h23 hab.symm).elim
      | exact (G.ne_of_adj h02 hab).elim | exact (G.ne_of_adj h02 hab.symm).elim
      | exact (G.ne_of_adj h21 hab).elim | exact (G.ne_of_adj h21 hab.symm).elim
      | exact (G.ne_of_adj h13 hab).elim | exact (G.ne_of_adj h13 hab.symm).elim
      | exact (G.ne_of_adj h30 hab).elim | exact (G.ne_of_adj h30 hab.symm).elim
  let B_ni := (C4F.filter fun q => q 0 = q 1) ∪ (C4F.filter fun q => q 2 = q 3)
  have hBni_le : B_ni.card ≤ 2 * (n * d ^ 2) := by
    have h01_le : (C4F.filter fun q => q 0 = q 1).card ≤ n * d ^ 2 := by
      let S := Finset.univ.sigma fun x0 : Fin n => G.neighborFinset x0 ×ˢ G.neighborFinset x0
      have hle : (C4F.filter fun q => q 0 = q 1).card ≤ S.card :=
        Finset.card_le_card_of_injOn (fun q => ⟨q 0, (q 2, q 3)⟩)
          (fun q hq => by
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h02, _, _, h30⟩
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h02,
               (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ h30)⟩⟩)
          (fun q₁ h₁ q₂ h₂ heq => by
            have e1 : q₁ 0 = q₁ 1 := (Finset.mem_filter.mp h₁).2
            have e2 : q₂ 0 = q₂ 1 := (Finset.mem_filter.mp h₂).2
            rcases Sigma.mk.inj heq with ⟨hx0, h⟩; replace h := eq_of_heq h
            funext i; fin_cases i
            · exact hx0
            · exact e1.symm.trans (hx0.trans e2)
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h)
      refine hle.trans (le_of_eq ?_)
      dsimp [S]; rw [Finset.card_sigma]
      simp [Finset.card_product, hreg, Finset.sum_const, smul_eq_mul, sq]
    have h23_le : (C4F.filter fun q => q 2 = q 3).card ≤ n * d ^ 2 := by
      let S := Finset.univ.sigma fun x2 : Fin n => G.neighborFinset x2 ×ˢ G.neighborFinset x2
      have hle : (C4F.filter fun q => q 2 = q 3).card ≤ S.card :=
        Finset.card_le_card_of_injOn (fun q => ⟨q 2, (q 0, q 1)⟩)
          (fun q hq => by
            rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h02, h21, _, _⟩
            exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ h02),
               (SimpleGraph.mem_neighborFinset _ _ _).mpr h21⟩⟩)
          (fun q₁ h₁ q₂ h₂ heq => by
            have e1 : q₁ 2 = q₁ 3 := (Finset.mem_filter.mp h₁).2
            have e2 : q₂ 2 = q₂ 3 := (Finset.mem_filter.mp h₂).2
            rcases Sigma.mk.inj heq with ⟨hx2, h⟩; replace h := eq_of_heq h
            funext i; fin_cases i
            · exact congrArg Prod.fst h
            · exact congrArg Prod.snd h
            · exact hx2
            · exact e1.symm.trans (hx2.trans e2))
      refine hle.trans (le_of_eq ?_)
      dsimp [S]; rw [Finset.card_sigma]
      simp [Finset.card_product, hreg, Finset.sum_const, smul_eq_mul, sq]
    exact (Finset.card_union_le _ _).trans (by omega)
  let B_vm := Finset.univ.filter fun q : Fin 4 → Fin n => ∃ j : Fin 4, q j ∈ VM
  have hBvm_le : B_vm.card ≤ 16 * s * n ^ 3 := by
    have h1 := card_hits_VM_le (n := n) (v := 4) VM (by decide)
    calc B_vm.card ≤ 4 * VM.card * n ^ 3 := by simpa using h1
      _ ≤ 4 * (s * 4) * n ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardVM)
      _ = 16 * s * n ^ 3 := by ring
  let P_dc := k4mAllEdges.powersetCard 2
  let B_dc := P_dc.biUnion fun S => C4F.filter fun q =>
    q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)
  have hBdc_le : B_dc.card ≤ 10 * (n * t * d ^ 2) := by
    have hpair : ∀ e₁ ∈ k4mAllEdges, ∀ e₂ ∈ k4mAllEdges, e₁ ≠ e₂ →
        (C4F.filter fun q => q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)).card ≤
        n * t * d ^ 2 := by
      intro ⟨a, b⟩ h1 ⟨p, q'⟩ h2 hne
      rcases split_distinct_edge (k4mAllEdges_ne (p, q') h2) (k4mAllEdges_sym2_ne (a, b) h1 (p, q') h2 hne)
        with ⟨x0, x1, y0, y1, hs1, hs2, hx0, hx1, hy0⟩
      have hcol_q : ∀ q ∈ C4F.filter fun q => q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ c.color (q a) (q b) = c.color (q p) (q q'),
          q y1 ≠ q y0 ∧ c.color (q y0) (q y1) = c.color (q x0) (q x1) := fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqC, h01, h23, hc⟩
        refine ⟨fun h => hy0 (hinj_c4 q hqC h01 h23 h), ?_⟩
        have c1 : c.color (q x0) (q x1) = c.color (q a) (q b) := by
          rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
        have c2 : c.color (q y0) (q y1) = c.color (q p) (q q') := by
          rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
        rw [c1, c2]; exact hc.symm
      fin_cases y1
      · exact card_fin4_tree_colmatch_le c G hreg _ 2 1 3 0 (by decide) (by decide) (by decide) (by decide)
          1 x0 x1 y0 (Or.inr rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2; ⟨h.2.1, h.2.2.1⟩) hcol_q
      · exact card_fin4_tree_colmatch_le c G hreg _ 2 0 3 1 (by decide) (by decide) (by decide) (by decide)
          0 x0 x1 y0 (Or.inr rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2; ⟨G.symm.symm _ _ h.1, G.symm.symm _ _ h.2.2.2⟩) hcol_q
      · exact card_fin4_tree_colmatch_le c G hreg _ 0 3 1 2 (by decide) (by decide) (by decide) (by decide)
          3 x0 x1 y0 (Or.inr rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2; ⟨G.symm.symm _ _ h.2.2.2, G.symm.symm _ _ h.2.2.1⟩) hcol_q
      · exact card_fin4_tree_colmatch_le c G hreg _ 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
          2 x0 x1 y0 (Or.inr rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2; ⟨h.1, h.2.1⟩) hcol_q
    calc B_dc.card ≤ ∑ S ∈ P_dc, n * t * d ^ 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS => by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨e1, e2, he_ne, rfl⟩
            have hSsub := (Finset.mem_powersetCard.mp hS).1
            refine (Finset.card_le_card fun q hq => ?_).trans (hpair e1 (hSsub (by simp)) e2 (hSsub (by simp)) he_ne)
            rcases Finset.mem_filter.mp hq with ⟨hqC, h01, h23, a, ha, b, hb, hab, hcol⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact Finset.mem_filter.mpr ⟨hqC, h01, h23, hcol⟩
            · exact Finset.mem_filter.mpr ⟨hqC, h01, h23, hcol.symm⟩
            · exact (hab rfl).elim)
      _ = 10 * (n * t * d ^ 2) := by
            rw [Finset.sum_const, smul_eq_mul, show P_dc.card = 10 from k4mAllEdges_powerset2_card]
  have hcov : C4F ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro q hqC
    by_cases h01 : q 0 = q 1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqC, h01⟩)))
    · by_cases h23 : q 2 = q 3
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqC, h23⟩)))
      · have hinj := hinj_c4 q hqC h01 h23
        by_cases hvm : ∀ j : Fin 4, q j ∉ VM
        · by_cases hrainq : ∀ a₁ b₁ a₂ b₂ : Fin 4, graphK4Minus.Adj a₁ b₁ → graphK4Minus.Adj a₂ b₂ →
              c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂)
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hvm, (Finset.mem_filter.mp hqC).2, hrainq⟩)
          · push Not at hrainq; rcases hrainq with ⟨a1, b1, a2, b2, h1A, h2A, hcc, hsne⟩
            rcases k4mAllEdges_canon a1 b1 h1A with ⟨e1, he1, hs1⟩
            rcases k4mAllEdges_canon a2 b2 h2A with ⟨e2, he2, hs2⟩
            have hene : e1 ≠ e2 := fun h => hsne (hs1.symm.trans (by rw [h, hs2]))
            have hc12 : c.color (q e1.1) (q e1.2) = c.color (q e2.1) (q e2.2) := by
              have p1 : c.color (q e1.1) (q e1.2) = c.color (q a1) (q b1) := by
                rcases Sym2.eq_iff.mp hs1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
              have p2 : c.color (q e2.1) (q e2.2) = c.color (q a2) (q b2) := by
                rcases Sym2.eq_iff.mp hs2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
              rw [p1, p2]; exact hcc
            apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
            exact Finset.mem_biUnion.mpr ⟨{e1, e2},
              Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
                Finset.card_pair hene⟩,
              Finset.mem_filter.mpr ⟨hqC, h01, h23, e1, by simp, e2, by simp, hene, hc12⟩⟩
        · push Not at hvm; rcases hvm with ⟨j, hj⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)))
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  omega

private lemma rK4m_arith_lt {n m t r s u : ℕ}
    (hn_def : n = m * t + 1) (hr : 1 ≤ r) (hm : 8 * r + 100 ≤ m)
    (hs_lt : s < r) (hu_eq : u = m - 5 * s) (ht : 64 * m ^ 3 ≤ t) :
    let d := u * t
    let H_thresh := 16 * t * d ^ 2 + 16 * n * t ^ 2 * d
    ((s * (n * t * d ^ 2) + s * 4 * H_thresh + 2 * (n * d ^ 2) +
      16 * s * n ^ 3 + 10 * (n * t * d ^ 2) : ℕ) : ℝ) < (d : ℝ) ^ 4 := by
  intro d H_thresh
  have hm_pos : 1 ≤ m := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 64 * 1 ^ 3 := by norm_num
      _ ≤ 64 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
      _ ≤ t := ht
  have hmarg_nat : (m + 1) * (u * (s + 13) + 64 * s) < u ^ 3 := by
    suffices h : (((m + 1) * (u * (s + 13) + 64 * s) : ℕ) : ℤ) < ((u ^ 3 : ℕ) : ℤ) by exact_mod_cast h
    have hu_z : (u : ℤ) = (m : ℤ) - 5 * s := by omega
    push_cast; rw [hu_z]
    set a : ℤ := (m : ℤ) - 8 * r - 100
    set b : ℤ := (r : ℤ) - 1 - s
    have ha0 : 0 ≤ a := by omega
    have hb0 : 0 ≤ b := by omega
    have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
    have hm_eq : (m : ℤ) = 8 * r + 100 + a := by omega
    have hs_eq : (s : ℤ) = r - 1 - b := by omega
    rw [hm_eq, hs_eq]
    have hU : 8 * (r : ℤ) + 100 + a - 5 * (r - 1 - b) = 3 * r + 105 + a + 5 * b := by ring
    rw [hU]
    set c0 : ℤ := a + 5 * b
    have hc0 : 0 ≤ c0 := by linarith
    have h1 : (8 * (r : ℤ) + 100 + a + 1) * ((3 * r + 105 + a + 5 * b) * (r - 1 - b + 13) + 64 * (r - 1 - b)) ≤
        (8 * r + 101 + c0) * ((3 * r + 105 + c0) * (r + 12) + 64 * r) := by
      have hU_eq : 3 * (r : ℤ) + 105 + a + 5 * b = 3 * r + 105 + c0 := by ring
      rw [hU_eq]
      have hL1 : 8 * (r : ℤ) + 100 + a + 1 ≤ 8 * r + 101 + c0 := by linarith
      have hL2 : (3 * (r : ℤ) + 105 + c0) * (r - 1 - b + 13) + 64 * (r - 1 - b) ≤
          (3 * r + 105 + c0) * (r + 12) + 64 * r := by
        have := mul_le_mul_of_nonneg_left (show (r : ℤ) - 1 - b + 13 ≤ r + 12 by linarith) (by linarith : 0 ≤ 3 * (r : ℤ) + 105 + c0)
        linarith
      have hR_nn : 0 ≤ (3 * (r : ℤ) + 105 + c0) * (r - 1 - b + 13) + 64 * (r - 1 - b) := by
        have : 0 ≤ (r : ℤ) - 1 - b := by omega
        nlinarith
      exact mul_le_mul hL1 hL2 hR_nn (by linarith)
    have h2 : (8 * (r : ℤ) + 101 + c0) * ((3 * r + 105 + c0) * (r + 12) + 64 * r) < (3 * r + 105 + c0) ^ 3 := by
      have hbase : 0 < (3 * (r : ℤ) + 105) ^ 3 - (8 * r + 101) * ((3 * r + 105) * (r + 12) + 64 * r) := by
        set u0 : ℤ := (r : ℤ) - 1
        have hu0 : 0 ≤ u0 := by linarith
        have hr_u : (r : ℤ) = u0 + 1 := by ring
        rw [hr_u]
        have : (3 * (u0 + 1) + 105) ^ 3 - (8 * (u0 + 1) + 101) * ((3 * (u0 + 1) + 105) * (u0 + 1 + 12) + 64 * (u0 + 1)) =
            1099700 + 70233 * u0 + 901 * u0 ^ 2 + 3 * u0 ^ 3 := by ring
        rw [this]; positivity
      have hc1 : 0 ≤ 3 * (3 * (r : ℤ) + 105) ^ 2 - (8 * r + 101) * (r + 12) - ((3 * r + 105) * (r + 12) + 64 * r) := by
        set u0 : ℤ := (r : ℤ) - 1
        have hu0 : 0 ≤ u0 := by linarith
        have hr_u : (r : ℤ) = u0 + 1 := by ring
        rw [hr_u]
        have : 3 * (3 * (u0 + 1) + 105) ^ 2 - (8 * (u0 + 1) + 101) * (u0 + 1 + 12) -
            ((3 * (u0 + 1) + 105) * (u0 + 1 + 12) + 64 * (u0 + 1)) =
            32107 + 1520 * u0 + 16 * u0 ^ 2 := by ring
        rw [this]; positivity
      have hc2 : 0 ≤ 3 * (3 * (r : ℤ) + 105) - (r + 12) := by linarith
      have hexp : (3 * (r : ℤ) + 105 + c0) ^ 3 - (8 * r + 101 + c0) * ((3 * r + 105 + c0) * (r + 12) + 64 * r) =
          ((3 * r + 105) ^ 3 - (8 * r + 101) * ((3 * r + 105) * (r + 12) + 64 * r)) +
          c0 * (3 * (3 * r + 105) ^ 2 - (8 * r + 101) * (r + 12) - ((3 * r + 105) * (r + 12) + 64 * r)) +
          c0 ^ 2 * (3 * (3 * r + 105) - (r + 12)) + c0 ^ 3 := by ring
      rw [← sub_pos, hexp]
      have ht1 := mul_nonneg hc0 hc1
      have ht2 := mul_nonneg (sq_nonneg c0) hc2
      have ht3 : 0 ≤ c0 ^ 3 := pow_nonneg hc0 3
      linarith
    have h3 : (3 * (r : ℤ) + 105 + a + 5 * b) ^ 3 = (3 * r + 105 + c0) ^ 3 := by congr 1; ring
    linarith
  have hd_r : (d : ℝ) = (u : ℝ) * (t : ℝ) := by exact_mod_cast (rfl : d = u * t)
  have hnt : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_def
  have ht_ge : (64 : ℝ) * (m : ℝ) ^ 3 ≤ (t : ℝ) := by exact_mod_cast ht
  have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show s ≤ m by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
  have hmu : (m : ℝ) ≤ 3 * (u : ℝ) := by exact_mod_cast (show m ≤ 3 * u by omega)
  have hnm : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by linarith
  have hstep1 : ((s * (n * t * d ^ 2) + s * 4 * H_thresh + 2 * (n * d ^ 2) +
      16 * s * n ^ 3 + 10 * (n * t * d ^ 2) : ℕ) : ℝ) =
      (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * (n : ℝ) * (u : ℝ) * (t : ℝ) ^ 3 +
       64 * (s : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 3 +
       2 * (n : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 2 +
       16 * (s : ℝ) * (n : ℝ) ^ 3) := by
    dsimp [H_thresh]; push_cast; rw [hd_r]; ring
  have hB1 : 64 * (s : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 3 ≤ ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by
    have h64 : 64 * (s : ℝ) ≤ (t : ℝ) := by
      have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
        calc (m : ℝ) = (m : ℝ) * 1 := by ring
          _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = (m : ℝ) ^ 3 := by ring
      calc 64 * (s : ℝ) ≤ 64 * (m : ℝ) := mul_le_mul_of_nonneg_left hsm (by norm_num)
        _ ≤ 64 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hm3 (by norm_num)
        _ ≤ (t : ℝ) := ht_ge
    calc 64 * (s : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 3
        = (64 * (s : ℝ)) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 3) := by ring
      _ ≤ (t : ℝ) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h64 (by positivity)
      _ = 1 * ((u : ℝ) ^ 2 * (t : ℝ) ^ 4) := by ring
      _ ≤ ((m : ℝ) + 1) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 4) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by ring
  have hB2 : 2 * (n : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 2 ≤ ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by
    have ht2 : (2 : ℝ) ≤ (t : ℝ) := by
      calc (2 : ℝ) ≤ 64 * 1 ^ 3 := by norm_num
        _ ≤ 64 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm1 3) (by norm_num)
        _ ≤ (t : ℝ) := ht_ge
    have h2n : 2 * (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) ^ 2 := by
      calc 2 * (n : ℝ) ≤ 2 * (((m : ℝ) + 1) * (t : ℝ)) := mul_le_mul_of_nonneg_left hnm (by norm_num)
        _ ≤ (t : ℝ) * (((m : ℝ) + 1) * (t : ℝ)) := mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = ((m : ℝ) + 1) * (t : ℝ) ^ 2 := by ring
    calc 2 * (n : ℝ) * (u : ℝ) ^ 2 * (t : ℝ) ^ 2
        = (2 * (n : ℝ)) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 2) := by ring
      _ ≤ (((m : ℝ) + 1) * (t : ℝ) ^ 2) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h2n (by positivity)
      _ = ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by ring
  have hB3 : 16 * (s : ℝ) * (n : ℝ) ^ 3 ≤ ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by
    have hnm2 : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul hm1 ht1 (by norm_num) (by linarith)
      linarith
    have hn2 : (n : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
      calc (n : ℝ) ^ 2 ≤ (2 * (m : ℝ) * (t : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hnm2 2
        _ = 4 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
    have h576 : 576 * (s : ℝ) ≤ (t : ℝ) := by
      have hm100 : (100 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 100 ≤ m by omega)
      calc 576 * (s : ℝ) ≤ 576 * (m : ℝ) := mul_le_mul_of_nonneg_left hsm (by norm_num)
        _ ≤ (64 * (m : ℝ) ^ 2) * (m : ℝ) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = 64 * (m : ℝ) ^ 3 := by ring
        _ ≤ (t : ℝ) := ht_ge
    have h64m : 64 * (s : ℝ) * (m : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 * (t : ℝ) := by
      have hu2 : ((m : ℝ) / 3) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      calc 64 * (s : ℝ) * (m : ℝ) ^ 2
          = (576 * (s : ℝ)) * ((m : ℝ) / 3) ^ 2 := by ring
        _ ≤ (t : ℝ) * (u : ℝ) ^ 2 := mul_le_mul h576 hu2 (by positivity) (by positivity)
        _ = (u : ℝ) ^ 2 * (t : ℝ) := mul_comm _ _
    calc 16 * (s : ℝ) * (n : ℝ) ^ 3
        = (16 * (s : ℝ) * (n : ℝ) ^ 2) * (n : ℝ) := by ring
      _ ≤ (16 * (s : ℝ) * (4 * (m : ℝ) ^ 2 * (t : ℝ) ^ 2)) * (((m : ℝ) + 1) * (t : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn2 (by positivity)) hnm (by positivity) (by positivity)
      _ = (64 * (s : ℝ) * (m : ℝ) ^ 2) * (((m : ℝ) + 1) * (t : ℝ) ^ 3) := by ring
      _ ≤ ((u : ℝ) ^ 2 * (t : ℝ)) * (((m : ℝ) + 1) * (t : ℝ) ^ 3) := mul_le_mul_of_nonneg_right h64m (by positivity)
      _ = ((m : ℝ) + 1) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by ring
  have hmain : (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * (n : ℝ) * (u : ℝ) * (t : ℝ) ^ 3) ≤
      (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * ((m : ℝ) + 1) * (u : ℝ) * (t : ℝ) ^ 4) := by
    calc (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * (n : ℝ) * (u : ℝ) * (t : ℝ) ^ 3)
        = (n : ℝ) * (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * (u : ℝ) * (t : ℝ) ^ 3) := by ring
      _ ≤ (((m : ℝ) + 1) * (t : ℝ)) * (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * (u : ℝ) * (t : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hnm (by positivity)
      _ = (((u : ℝ) * ((s : ℝ) + 10) + 64 * (s : ℝ)) * ((m : ℝ) + 1) * (u : ℝ) * (t : ℝ) ^ 4) := by ring
  have hLHS_ub : ((s * (n * t * d ^ 2) + s * 4 * H_thresh + 2 * (n * d ^ 2) +
      16 * s * n ^ 3 + 10 * (n * t * d ^ 2) : ℕ) : ℝ) ≤
      (((m + 1) * (u * (s + 13) + 64 * s) : ℕ) : ℝ) * ((u : ℝ) * (t : ℝ) ^ 4) := by
    rw [hstep1]; push_cast; linarith
  have hRHS_eq : (d : ℝ) ^ 4 = ((u ^ 3 : ℕ) : ℝ) * ((u : ℝ) * (t : ℝ) ^ 4) := by push_cast; rw [hd_r]; ring
  rw [hRHS_eq]
  have hmarg_R : (((m + 1) * (u * (s + 13) + 64 * s) : ℕ) : ℝ) < ((u ^ 3 : ℕ) : ℝ) := by exact_mod_cast hmarg_nat
  exact lt_of_le_of_lt hLHS_ub (mul_lt_mul_of_pos_right hmarg_R (by positivity))

/-- **`r K₄⁻` for ALL `r ≥ 1` at `m ≥ 8 * r + 100`** (slope `8/5 = 1.60 < 2`). -/
theorem hasBalancedRainbowPropertyAt_r_K4Minus_8r {r m : ℕ} (hr : 1 ≤ r) (hm : 8 * r + 100 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r graphK4Minus) m := by
  refine ⟨64 * m ^ 3, fun t ht c => ?_⟩
  let n := m * t + 1
  have hn_def : n = m * t + 1 := rfl
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c graphK4Minus r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c _ h)
  rcases exists_maximal_disjointCopies c graphK4Minus hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let W : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => edgeColorSet c graphK4Minus (f i)
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  have hK4m_edges : graphK4Minus.edgeFinset.card = 5 := by decide
  have hcardW : W.card = s * 5 := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (edgeColorSet c graphK4Minus (f i)).card
        = ∑ _i : Fin s, 5 := Finset.sum_congr rfl fun i _ => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK4m_edges]
      _ = s * 5 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardVM : VM.card ≤ s * 4 :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, 4 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set u := C0.card
  have hu_eq : u = m - 5 * s := by
    have h : u + W.card = m := by
      simpa [u, C0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    omega
  have hm_pos : 1 ≤ m := by omega
  have hu17 : 17 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 64 * 1 ^ 3 := by norm_num
      _ ≤ 64 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
      _ ≤ t := ht
  have hn_pos : 0 < n := by omega
  let G := colorSubgraph c C0
  let d := u * t
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hUB := rK4m_good_upper_bound c hn_def ht f hrain hdisjV hdisjC hmax hu17 hm_pos
  have hLB := rK4m_good_lower_bound c C0 VM hcardVM
  let C4F := Finset.univ.filter fun q : Fin 4 → Fin n =>
    G.Adj (q 0) (q 2) ∧ G.Adj (q 2) (q 1) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 3) (q 0)
  have hC4_lb : (d : ℝ) ^ 4 ≤ (C4F.card : ℝ) := by
    have heq : C4F.card = (graphHoms (graphCycle 4) G).card :=
      Finset.card_bij (fun q _ => ![q 0, q 2, q 1, q 3])
        (fun q hq => by
          rcases (Finset.mem_filter.mp hq).2 with ⟨h02, h21, h13, h30⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
          fin_cases a <;> fin_cases b <;> first
            | (exact ((by decide : ¬ (graphCycle 4).Adj _ _) hab).elim)
            | exact h02 | exact h21 | exact h13 | exact h30
            | exact G.symm.symm _ _ h02 | exact G.symm.symm _ _ h21
            | exact G.symm.symm _ _ h13 | exact G.symm.symm _ _ h30)
        (fun q₁ _ q₂ _ heq => funext fun i => by
          fin_cases i
          · exact congrFun heq 0
          · exact congrFun heq 2
          · exact congrFun heq 1
          · exact congrFun heq 3)
        (fun g hg => by
          have ha := (Finset.mem_filter.mp hg).2
          exact ⟨![g 0, g 2, g 1, g 3], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ha 0 1 (by decide), ha 1 2 (by decide), ha 2 3 (by decide), ha 3 0 (by decide)⟩,
            funext fun i => by fin_cases i <;> rfl⟩)
    rw [heq]; exact card_hom_evenCycle_regular_ge G hn_pos hreg (k := 2) (by decide)
  set H_thresh : ℕ := 16 * t * d ^ 2 + 16 * n * t ^ 2 * d
  have htot_R : (d : ℝ) ^ 4 ≤ ((s * (n * t * d ^ 2) + s * 4 * H_thresh + 2 * (n * d ^ 2) + 16 * s * n ^ 3 + 10 * (n * t * d ^ 2) : ℕ) : ℝ) :=
    hC4_lb.trans (by exact_mod_cast (by dsimp only [n, G, u, d, W, C0, VM, H_thresh, C4F] at hUB hLB ⊢; omega : C4F.card ≤ _))
  have hrev_R := rK4m_arith_lt hn_def hr hm hs_lt hu_eq ht
  linarith

/-- Direct `FormalConjectures` bridge for `r K₄⁻` at `m ≥ 8 * r + 100`. -/
theorem fc_hasRainbow_r_K4Minus_8r {r m : ℕ} (hr : 1 ≤ r) (hm : 8 * r + 100 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r graphK4Minus).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4Minus_8r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-! ### 3. `r B₃` (Book `B₃`): Breaking Slope `2 → 1.857` (`13r + 200`) -/

private lemma rB3_good_upper_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 10000 * m ^ 3 ≤ t)
    (f : Fin s → (Fin 5 ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin 5, (graphBook 3).Adj u₁ v₁ → (graphBook 3).Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c (graphBook 3) (f i)) (edgeColorSet c (graphBook 3) (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c (graphBook 3) (s + 1))
    (hu37 : 37 ≤ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s => edgeColorSet c (graphBook 3) (f i))).card)
    (hm_pos : 1 ≤ m) :
    let W := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (graphBook 3) (f i)
    let C0 := Finset.univ \ W
    let VM := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
    let G := colorSubgraph c C0
    let d := C0.card * t
    let Good := Finset.univ.filter fun q : Fin 5 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 5, q i ∉ VM) ∧
      (G.Adj (q 0) (q 2) ∧ G.Adj (q 0) (q 3) ∧ G.Adj (q 0) (q 4) ∧
       G.Adj (q 1) (q 2) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 1) (q 4)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 5, (graphBook 3).Adj a₁ b₁ → (graphBook 3).Adj a₂ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    Good.card ≤ s * (n * t * d ^ 3) + s * 6 * (25 * t * d ^ 3 + 36 * n * t ^ 2 * d ^ 2) := by
  intro W C0 VM G d Good
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c (graphBook 3) (f i)
  have hB3_edges : (graphBook 3).edgeFinset.card = 7 := by decide
  have hcardB : ∀ i : Fin s, (B i).card = 7 := fun i => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hB3_edges]
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  set u := C0.card
  have hu_le : u ≤ m := by simpa [Fintype.card_fin] using C0.card_le_univ
  have hgood_emb : ∀ (q : Fin 5 → Fin n), q ∈ Good →
      (∀ i : Fin s, Disjoint (Finset.univ.image q) (Finset.univ.image (f i))) ∧
      edgeColorSet c (graphBook 3) q ⊆ insert (c.color (q 0) (q 1)) C0 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hnoVM, ⟨h02, h03, h04, h12, h13, h14⟩, _⟩
    refine ⟨fun i => ?_, fun col hcol => ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      exact hnoVM j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
    · rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hA : (graphBook 3).Adj a b := SimpleGraph.mem_edgeFinset.mp hab
      fin_cases a <;> fin_cases b <;> first
        | (exact ((by decide : ¬ (graphBook 3).Adj _ _) hA).elim)
        | exact Finset.mem_insert_self _ _
        | (change c.color (q 1) (q 0) ∈ _; rw [c.symm]; exact Finset.mem_insert_self _ _)
        | exact Finset.mem_insert_of_mem h02.2 | exact Finset.mem_insert_of_mem h03.2
        | exact Finset.mem_insert_of_mem h04.2 | exact Finset.mem_insert_of_mem h12.2
        | exact Finset.mem_insert_of_mem h13.2 | exact Finset.mem_insert_of_mem h14.2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h02).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h03).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h04).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h12).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h13).2
        | exact Finset.mem_insert_of_mem (G.symm.symm _ _ h14).2
  have hclose_in_W : ∀ q ∈ Good, c.color (q 0) (q 1) ∈ W := by
    intro q hq; by_contra hnotW
    have hcC0 : c.color (q 0) (q 1) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj, _, _, hrainq⟩
    exact not_disjoint_copy_in_C0 c (graphBook 3) f hrain hdisjV hdisjC hmax
      ⟨q, hinj⟩ hrainq (hgood_emb q hq).1
      ((hgood_emb q hq).2.trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun q => c.color (q 0) (q 1) = a
  let H (a : Fin m) : ℕ := (GoodA a).card
  have hsum_H : ∑ a ∈ W, H a = Good.card := by
    have hdisj : (W : Set (Fin m)).PairwiseDisjoint GoodA := by
      intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro q h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext q; simp only [Finset.mem_biUnion, GoodA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hq, _⟩ => hq, fun hq => ⟨_, hclose_in_W q hq, hq, rfl⟩⟩
  have hH_cap : ∀ a : Fin m, H a ≤ n * t * d ^ 3 := by
    intro a
    let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
    let S := edgeA.sigma fun p => (G.neighborFinset p.1 ×ˢ G.neighborFinset p.1) ×ˢ G.neighborFinset p.1
    have hle : (GoodA a).card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨(q 0, q 1), ((q 2, q 3), q 4)⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
          rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, ⟨h02, h03, h04, _, _, _⟩, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => absurd (hinj h) (by decide), hcol⟩,
            Finset.mem_product.mpr ⟨Finset.mem_product.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h02,
               (SimpleGraph.mem_neighborFinset _ _ _).mpr h03⟩,
              (SimpleGraph.mem_neighborFinset _ _ _).mpr h04⟩⟩)
        (fun q₁ _ q₂ _ heq => by
          rcases Sigma.mk.inj heq with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i; fin_cases i
          · exact congrArg Prod.fst h1
          · exact congrArg Prod.snd h1
          · exact congrArg (fun x => x.1.1) h2
          · exact congrArg (fun x => x.1.2) h2
          · exact congrArg Prod.snd h2)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
    calc ∑ p ∈ edgeA, ((G.neighborFinset p.1 ×ˢ G.neighborFinset p.1) ×ˢ G.neighborFinset p.1).card
        = ∑ _p ∈ edgeA, d ^ 3 := Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, Finset.card_product, hreg]; ring
      _ = n * t * d ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hE]
  let H_thresh : ℕ := 25 * t * d ^ 3 + 36 * n * t ^ 2 * d ^ 2
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨q₁, hq1⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hq1G, hq1_col⟩
    let V1 : Finset (Fin n) := Finset.univ.image q₁
    let C1 : Finset (Fin m) := b3K23Edges.image fun e => c.color (q₁ e.1) (q₁ e.2)
    have hcardV1 : V1.card ≤ 5 := Finset.card_image_le.trans (by simp)
    have hcardC1 : C1.card ≤ 6 := Finset.card_image_le.trans (by rw [b3K23Edges_card])
    let BadV := V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 5 => (GoodA a₂).filter fun q => q j = z
    have hBadV_le : BadV.card ≤ 25 * t * d ^ 3 := by
      have hcell : ∀ (z : Fin n) (j : Fin 5), ((GoodA a₂).filter fun q => q j = z).card ≤ t * d ^ 3 := by
        intro z j
        have hcol01 : ∀ q ∈ (GoodA a₂).filter fun q => q j = z, q 1 ≠ q 0 ∧ c.color (q 0) (q 1) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        have hcol10 : ∀ q ∈ (GoodA a₂).filter fun q => q j = z, q 0 ≠ q 1 ∧ c.color (q 1) (q 0) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        fin_cases j
        · exact card_fin5_fixed_v_col_le c G hreg _ 0 2 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1) hcol01
        · exact card_fin5_fixed_v_col_le c G hreg _ 1 2 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z a₂ 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.2.2.2) hcol10
        · exact card_fin5_fixed_v_col_le c G hreg _ 2 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 0 (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1) hcol01
        · exact card_fin5_fixed_v_col_le c G hreg _ 3 0 2 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 0 (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1) hcol01
        · exact card_fin5_fixed_v_col_le c G hreg _ 4 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) z a₂ 0 0 0 (Or.inr rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
            (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => G.symm.symm _ _ (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1) hcol01
      calc BadV.card ≤ ∑ z ∈ V1, ∑ j : Fin 5, t * d ^ 3 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z j))
        _ = V1.card * (5 * (t * d ^ 3)) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 5 * (5 * (t * d ^ 3)) := Nat.mul_le_mul_right _ hcardV1
        _ = 25 * t * d ^ 3 := by ring
    let BadC := C1.biUnion fun col => b3K23Edges.biUnion fun e => (GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col
    have hBadC_le : BadC.card ≤ 36 * n * t ^ 2 * d ^ 2 := by
      have hcell : ∀ (col : Fin m) (e : Fin 5 × Fin 5), e ∈ b3K23Edges →
          ((GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col).card ≤ n * t ^ 2 * d ^ 2 := by
        intro col ⟨ea, eb⟩ he
        have hfix : ∀ q ∈ (GoodA a₂).filter fun q => c.color (q ea) (q eb) = col, q 0 ≠ q 1 ∧ c.color (q 0) (q 1) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        have hrc : (ea, eb) = (0,2) ∨ (ea, eb) = (0,3) ∨ (ea, eb) = (0,4) ∨ (ea, eb) = (1,2) ∨ (ea, eb) = (1,3) ∨ (ea, eb) = (1,4) := by simpa [b3K23Edges] using he
        rcases hrc with h|h|h|h|h|h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 0 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 3 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 2 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin5_fixed_edge_col_le c G hreg _ 0 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a₂ col 0 0 1 (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.1)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1.2.1)
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
      calc BadC.card ≤ ∑ col ∈ C1, ∑ e ∈ b3K23Edges, n * t ^ 2 * d ^ 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e he => hcell col e he))
        _ = C1.card * (6 * (n * t ^ 2 * d ^ 2)) := by simp [Finset.sum_const, smul_eq_mul, b3K23Edges_card]
        _ ≤ 6 * (6 * (n * t ^ 2 * d ^ 2)) := Nat.mul_le_mul_right _ hcardC1
        _ = 36 * n * t ^ 2 * d ^ 2 := by ring
    have hrem_ne : (GoodA a₂ \ (BadV ∪ BadC)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_sdiff_add_card_inter (GoodA a₂) (BadV ∪ BadC)
      have h2 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodA a₂))).trans (Finset.card_union_le BadV BadC)
      dsimp only [H, H_thresh] at hH2
      omega
    rcases hrem_ne with ⟨q₂, hq2_mem⟩
    rcases Finset.mem_sdiff.mp hq2_mem with ⟨hq2, hq2_not⟩
    rcases Finset.mem_filter.mp hq2 with ⟨hq2G, hq2_col⟩
    rcases (Finset.mem_filter.mp hq1G).2 with ⟨hinj1, _, _, hrain1⟩
    rcases (Finset.mem_filter.mp hq2G).2 with ⟨hinj2, _, _, hrain2⟩
    let g₁ : Fin 5 ↪ Fin n := ⟨q₁, hinj1⟩
    let g₂ : Fin 5 ↪ Fin n := ⟨q₂, hinj2⟩
    have hC1_sub := (hgood_emb q₁ hq1G).2; rw [hq1_col] at hC1_sub
    have hC2_sub := (hgood_emb q₂ hq2G).2; rw [hq2_col] at hC2_sub
    have hdisjV12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj2⟩
      apply hq2_not; apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨q₁ j₁, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq2, hj2⟩⟩⟩
    have hdisjC12 : Disjoint (edgeColorSet c (graphBook 3) g₁) (edgeColorSet c (graphBook 3) g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · have hmem : ∀ (q : Fin 5 → Fin n) (aq : Fin m),
              c.color (q 0) (q 1) = aq → aq ∈ W → col ∈ C0 →
              col ∈ edgeColorSet c (graphBook 3) q →
              ∃ e ∈ b3K23Edges, c.color (q e.1) (q e.2) = col := by
            intro q aq hqa haW hcolC0 hm
            rcases Finset.mem_image.mp hm with ⟨e, he, hce⟩
            refine Sym2.ind (fun u v huv heq => ?_) e he hce
            change c.color (q u) (q v) = col at heq
            have hA : (graphBook 3).Adj u v := SimpleGraph.mem_edgeFinset.mp huv
            by_cases h01 : s(u, v) = s(0, 1)
            · exfalso
              have hca : col = aq := by
                rw [← heq]; rcases Sym2.eq_iff.mp h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hqa
                · rw [c.symm]; exact hqa
              exact (Finset.mem_sdiff.mp hcolC0).2 (hca ▸ haW)
            · rcases b3K23Edges_or u v hA h01 with h | h
              · exact ⟨(u, v), h, heq⟩
              · exact ⟨(v, u), h, (c.symm _ _).trans heq⟩
          rcases hmem q₁ a₁ hq1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) h1C0 hc1 with ⟨e1, he1, hc_e1⟩
          rcases hmem q₂ a₂ hq2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) h2C0 hc2 with ⟨e2, he2, hc_e2⟩
          apply hq2_not; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨col, Finset.mem_image.mpr ⟨e1, he1, hc_e1⟩,
            Finset.mem_biUnion.mpr ⟨e2, he2, Finset.mem_filter.mpr ⟨hq2, hc_e2⟩⟩⟩
    exact not_two_disjoint_completions_in_same_block c (graphBook 3) f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ hrain1 hrain2 hdisjV12
      (hgood_emb q₁ hq1G).1 (hgood_emb q₂ hq2G).1 hC1_sub hC2_sub hdisjC12
  have hTM : H_thresh ≤ n * t * d ^ 3 := by
    have h1 : 25 * t * d ^ 3 + 36 * n * t ^ 2 * d ^ 2 = (25 * u + 36 * n) * (t ^ 2 * d ^ 2) := by
      rw [show d = u * t from rfl]; ring
    have h2 : n * t * d ^ 3 = (n * u) * (t ^ 2 * d ^ 2) := by
      rw [show d = u * t from rfl]; ring
    dsimp [H_thresh]; rw [h1, h2]
    apply Nat.mul_le_mul_right
    have ht25 : 25 ≤ t := by
      calc 25 ≤ 10000 * 1 ^ 3 := by norm_num
        _ ≤ 10000 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
        _ ≤ t := ht
    have h25 : 25 * u ≤ n := by
      calc 25 * u ≤ 25 * m := Nat.mul_le_mul_left _ hu_le
        _ ≤ t * m := Nat.mul_le_mul_right _ ht25
        _ = m * t := mul_comm _ _
        _ ≤ m * t + 1 := Nat.le_succ _
        _ = n := hn.symm
    calc 25 * u + 36 * n ≤ n + 36 * n := Nat.add_le_add_right h25 _
      _ = 37 * n := by ring
      _ ≤ u * n := Nat.mul_le_mul_right _ hu37
      _ = n * u := mul_comm _ _
  rw [← hsum_H]
  exact sum_completions_le_of_no_two_heavy B hcardB hdisjC H (n * t * d ^ 3) H_thresh
    (fun _ a _ => hH_cap a) hno2 hTM

private lemma rB3_good_lower_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (VM : Finset (Fin n)) (hcardVM : VM.card ≤ s * 5) :
    let G := colorSubgraph c C0
    let d := C0.card * t
    let K23F := graphHoms (graphKab 2 3) G
    let Good := Finset.univ.filter fun q : Fin 5 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 5, q i ∉ VM) ∧
      (G.Adj (q 0) (q 2) ∧ G.Adj (q 0) (q 3) ∧ G.Adj (q 0) (q 4) ∧
       G.Adj (q 1) (q 2) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 1) (q 4)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 5, (graphBook 3).Adj a₁ b₁ → (graphBook 3).Adj a₂ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    K23F.card ≤ Good.card + 4 * (n * d ^ 3) + 25 * s * n ^ 4 + 21 * (n * t * d ^ 3) := by
  intro G d K23F Good
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hadj_k23 : ∀ q ∈ K23F,
      G.Adj (q 0) (q 2) ∧ G.Adj (q 0) (q 3) ∧ G.Adj (q 0) (q 4) ∧
      G.Adj (q 1) (q 2) ∧ G.Adj (q 1) (q 3) ∧ G.Adj (q 1) (q 4) := fun q hq =>
    let ha := (Finset.mem_filter.mp hq).2
    ⟨ha 0 2 (by decide), ha 0 3 (by decide), ha 0 4 (by decide),
     ha 1 2 (by decide), ha 1 3 (by decide), ha 1 4 (by decide)⟩
  have hinj_k23 : ∀ q ∈ K23F, q 0 ≠ q 1 → q 2 ≠ q 3 → q 2 ≠ q 4 → q 3 ≠ q 4 → Function.Injective q := by
    intro q hq h01 h23 h24 h34 a b hab
    rcases hadj_k23 q hq with ⟨h02, h03, h04, h12, h13, h14⟩
    fin_cases a <;> fin_cases b <;> first
      | rfl | exact (h01 hab).elim | exact (h01 hab.symm).elim
      | exact (h23 hab).elim | exact (h23 hab.symm).elim
      | exact (h24 hab).elim | exact (h24 hab.symm).elim
      | exact (h34 hab).elim | exact (h34 hab.symm).elim
      | exact (G.ne_of_adj h02 hab).elim | exact (G.ne_of_adj h02 hab.symm).elim
      | exact (G.ne_of_adj h03 hab).elim | exact (G.ne_of_adj h03 hab.symm).elim
      | exact (G.ne_of_adj h04 hab).elim | exact (G.ne_of_adj h04 hab.symm).elim
      | exact (G.ne_of_adj h12 hab).elim | exact (G.ne_of_adj h12 hab.symm).elim
      | exact (G.ne_of_adj h13 hab).elim | exact (G.ne_of_adj h13 hab.symm).elim
      | exact (G.ne_of_adj h14 hab).elim | exact (G.ne_of_adj h14 hab.symm).elim
  let B_ni := b3BadPairs.biUnion fun p => K23F.filter fun q => q p.1 = q p.2
  have hBni_le : B_ni.card ≤ 4 * (n * d ^ 3) := by
    have hcell : ∀ p ∈ b3BadPairs, (K23F.filter fun q => q p.1 = q p.2).card ≤ n * d ^ 3 := by
      intro p hp
      have h3v : ∀ (i0 i1 i2 i3 i4 p2 p3 : Fin 5),
          (∀ j : Fin 5, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 ∨ j = i4) →
          (p2 = i0 ∨ p2 = i1) → (p3 = i0 ∨ p3 = i1 ∨ p3 = i2) →
          (i0 ≠ i1) → (i0 ≠ i2) → (i1 ≠ i2) →
          (∀ q ∈ K23F.filter fun q => q p.1 = q p.2, G.Adj (q i0) (q i1) ∧ G.Adj (q p2) (q i2) ∧ G.Adj (q p3) (q i3)) →
          (∀ q₁ ∈ K23F.filter fun q => q p.1 = q p.2, ∀ q₂ ∈ K23F.filter fun q => q p.1 = q p.2,
            q₁ i0 = q₂ i0 → q₁ i1 = q₂ i1 → q₁ i2 = q₂ i2 → q₁ i3 = q₂ i3 → q₁ i4 = q₂ i4) →
          (K23F.filter fun q => q p.1 = q p.2).card ≤ n * d ^ 3 := by
        intro i0 i1 i2 i3 i4 p2 p3 huniq hp2 hp3 h01 h02 h12 hst hext
        let S := Finset.univ.sigma fun z0 : Fin n =>
          (G.neighborFinset z0).sigma fun z1 =>
            (if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1).sigma fun z2 =>
              if p3 = i0 then G.neighborFinset z0 else if p3 = i1 then G.neighborFinset z1 else G.neighborFinset z2
        have hle : (K23F.filter fun q => q p.1 = q p.2).card ≤ S.card :=
          Finset.card_le_card_of_injOn (fun q => ⟨q i0, ⟨q i1, ⟨q i2, q i3⟩⟩⟩)
            (fun q hq => by
              rcases hst q hq with ⟨h1, h2, h3⟩
              refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                Finset.mem_sigma.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1,
                Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩⟩
              · by_cases h : p2 = i0
                · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h]; exact h2
                · simp only [if_neg h, SimpleGraph.mem_neighborFinset]; rw [← hp2.resolve_left h]; exact h2
              · by_cases h3a : p3 = i0
                · simp only [if_pos h3a, SimpleGraph.mem_neighborFinset]; rw [← h3a]; exact h3
                · by_cases h3b : p3 = i1
                  · simp only [if_neg h3a, if_pos h3b, SimpleGraph.mem_neighborFinset]; rw [← h3b]; exact h3
                  · simp only [if_neg h3a, if_neg h3b, SimpleGraph.mem_neighborFinset]
                    rw [← (hp3.resolve_left h3a).resolve_left h3b]; exact h3)
            (fun q₁ h₁ q₂ h₂ heq => by
              rcases Sigma.mk.inj heq with ⟨hx0, r1⟩
              rcases Sigma.mk.inj (eq_of_heq r1) with ⟨hx1, r2⟩
              rcases Sigma.mk.inj (eq_of_heq r2) with ⟨hx2, hx3⟩; replace hx3 := eq_of_heq hx3
              funext j; rcases huniq j with rfl | rfl | rfl | rfl | rfl
              · exact hx0
              · exact hx1
              · exact hx2
              · exact hx3
              · exact hext q₁ h₁ q₂ h₂ hx0 hx1 hx2 hx3)
        refine hle.trans (le_of_eq ?_)
        dsimp [S]; rw [Finset.card_sigma]
        have h1 : ∀ z0 : Fin n, ((G.neighborFinset z0).sigma fun z1 =>
            (if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1).sigma fun z2 =>
              if p3 = i0 then G.neighborFinset z0 else if p3 = i1 then G.neighborFinset z1 else G.neighborFinset z2).card = d ^ 3 := fun z0 => by
          rw [Finset.card_sigma]
          calc _ = ∑ z1 ∈ G.neighborFinset z0, d ^ 2 := Finset.sum_congr rfl fun z1 _ => by
                  rw [Finset.card_sigma]
                  calc _ = ∑ _z2 ∈ (if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1), d :=
                          Finset.sum_congr rfl fun _ _ => by split_ifs <;> exact hreg _
                    _ = d ^ 2 := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul, sq]
            _ = d ^ 3 := by simp [hreg, Finset.sum_const, smul_eq_mul]; ring
        simp [h1, Finset.sum_const, smul_eq_mul]
      have hrc : p = (0,1) ∨ p = (2,3) ∨ p = (2,4) ∨ p = (3,4) := by simpa [b3BadPairs] using hp
      rcases hrc with rfl | rfl | rfl | rfl
      · exact h3v 0 2 3 4 1 0 0 (by decide) (Or.inl rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.1, h.2.1, h.2.2.1⟩)
          (fun q₁ h₁ q₂ h₂ hx0 _ _ _ => (Finset.mem_filter.mp h₁).2.symm.trans (hx0.trans (Finset.mem_filter.mp h₂).2))
      · exact h3v 0 2 1 4 3 2 0 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.1, G.symm.symm _ _ h.2.2.2.1, h.2.2.1⟩)
          (fun q₁ h₁ q₂ h₂ _ hx1 _ _ => (Finset.mem_filter.mp h₁).2.symm.trans (hx1.trans (Finset.mem_filter.mp h₂).2))
      · exact h3v 0 2 1 3 4 2 0 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.1, G.symm.symm _ _ h.2.2.2.1, h.2.1⟩)
          (fun q₁ h₁ q₂ h₂ _ hx1 _ _ => (Finset.mem_filter.mp h₁).2.symm.trans (hx1.trans (Finset.mem_filter.mp h₂).2))
      · exact h3v 0 3 1 2 4 3 0 (by decide) (Or.inr rfl) (Or.inl rfl) (by decide) (by decide) (by decide)
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.2.1, G.symm.symm _ _ h.2.2.2.2.1, h.1⟩)
          (fun q₁ h₁ q₂ h₂ _ hx1 _ _ => (Finset.mem_filter.mp h₁).2.symm.trans (hx1.trans (Finset.mem_filter.mp h₂).2))
    calc B_ni.card ≤ ∑ p ∈ b3BadPairs, n * d ^ 3 := Finset.card_biUnion_le.trans (Finset.sum_le_sum hcell)
      _ = 4 * (n * d ^ 3) := by rw [Finset.sum_const, smul_eq_mul, b3BadPairs_card]
  let B_vm := Finset.univ.filter fun q : Fin 5 → Fin n => ∃ j : Fin 5, q j ∈ VM
  have hBvm_le : B_vm.card ≤ 25 * s * n ^ 4 := by
    have h1 := card_hits_VM_le (n := n) (v := 5) VM (by decide)
    calc B_vm.card ≤ 5 * VM.card * n ^ 4 := by simpa using h1
      _ ≤ 5 * (s * 5) * n ^ 4 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardVM)
      _ = 25 * s * n ^ 4 := by ring
  let P_dc := b3AllEdges.powersetCard 2
  let B_dc := P_dc.biUnion fun S => K23F.filter fun q =>
    q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ q 2 ≠ q 4 ∧ q 3 ≠ q 4 ∧
    ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)
  have hBdc_le : B_dc.card ≤ 21 * (n * t * d ^ 3) := by
    have hpair : ∀ e₁ ∈ b3AllEdges, ∀ e₂ ∈ b3AllEdges, e₁ ≠ e₂ →
        (K23F.filter fun q => q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ q 2 ≠ q 4 ∧ q 3 ≠ q 4 ∧
          c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)).card ≤ n * t * d ^ 3 := by
      intro ⟨a, b⟩ h1 ⟨p, q'⟩ h2 hne
      rcases split_distinct_edge (b3AllEdges_ne (p, q') h2) (b3AllEdges_sym2_ne (a, b) h1 (p, q') h2 hne)
        with ⟨x0, x1, y0, y1, hs1, hs2, hx0, hx1, hy0⟩
      have hcol_q : ∀ q ∈ K23F.filter fun q => q 0 ≠ q 1 ∧ q 2 ≠ q 3 ∧ q 2 ≠ q 4 ∧ q 3 ≠ q 4 ∧
            c.color (q a) (q b) = c.color (q p) (q q'),
          q y1 ≠ q y0 ∧ c.color (q y0) (q y1) = c.color (q x0) (q x1) := fun q hq => by
        rcases Finset.mem_filter.mp hq with ⟨hqK, h01, h23, h24, h34, hc⟩
        refine ⟨fun h => hy0 (hinj_k23 q hqK h01 h23 h24 h34 h), ?_⟩
        have c1 : c.color (q x0) (q x1) = c.color (q a) (q b) := by
          rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
        have c2 : c.color (q y0) (q y1) = c.color (q p) (q q') := by
          rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
        rw [c1, c2]; exact hc.symm
      fin_cases y1
      · exact card_fin5_tree_colmatch_le c G hreg _ 2 1 3 4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          1 1 x0 x1 y0 (Or.inr rfl) (Or.inr (Or.inl rfl)) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨G.symm.symm _ _ h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) hcol_q
      · exact card_fin5_tree_colmatch_le c G hreg _ 2 0 3 4 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          0 0 x0 x1 y0 (Or.inr rfl) (Or.inr (Or.inl rfl)) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨G.symm.symm _ _ h.1, h.2.1, h.2.2.1⟩) hcol_q
      · exact card_fin5_tree_colmatch_le c G hreg _ 0 3 1 4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          3 0 x0 x1 y0 (Or.inr rfl) (Or.inl rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.2.1, G.symm.symm _ _ h.2.2.2.2.1, h.2.2.1⟩) hcol_q
      · exact card_fin5_tree_colmatch_le c G hreg _ 0 2 1 4 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          2 0 x0 x1 y0 (Or.inr rfl) (Or.inl rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.1, G.symm.symm _ _ h.2.2.2.1, h.2.2.1⟩) hcol_q
      · exact card_fin5_tree_colmatch_le c G hreg _ 0 2 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          2 0 x0 x1 y0 (Or.inr rfl) (Or.inl rfl) hx0.symm hx1.symm hy0.symm
          (fun q hq => let h := hadj_k23 q (Finset.mem_filter.mp hq).1; ⟨h.1, G.symm.symm _ _ h.2.2.2.1, h.2.1⟩) hcol_q
    calc B_dc.card ≤ ∑ S ∈ P_dc, n * t * d ^ 3 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS => by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨e1, e2, he_ne, rfl⟩
            have hSsub := (Finset.mem_powersetCard.mp hS).1
            refine (Finset.card_le_card fun q hq => ?_).trans (hpair e1 (hSsub (by simp)) e2 (hSsub (by simp)) he_ne)
            rcases Finset.mem_filter.mp hq with ⟨hqK, h01, h23, h24, h34, a, ha, b, hb, hab, hcol⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact Finset.mem_filter.mpr ⟨hqK, h01, h23, h24, h34, hcol⟩
            · exact Finset.mem_filter.mpr ⟨hqK, h01, h23, h24, h34, hcol.symm⟩
            · exact (hab rfl).elim)
      _ = 21 * (n * t * d ^ 3) := by
            rw [Finset.sum_const, smul_eq_mul, show P_dc.card = 21 from b3AllEdges_powerset2_card]
  have hcov : K23F ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro q hqK
    by_cases h01 : q 0 = q 1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(0,1), by decide, Finset.mem_filter.mpr ⟨hqK, h01⟩⟩))
    · by_cases h23 : q 2 = q 3
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(2,3), by decide, Finset.mem_filter.mpr ⟨hqK, h23⟩⟩))
      · by_cases h24 : q 2 = q 4
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(2,4), by decide, Finset.mem_filter.mpr ⟨hqK, h24⟩⟩))
        · by_cases h34 : q 3 = q 4
          · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(3,4), by decide, Finset.mem_filter.mpr ⟨hqK, h34⟩⟩))
          · have hinj := hinj_k23 q hqK h01 h23 h24 h34
            by_cases hvm : ∀ j : Fin 5, q j ∉ VM
            · by_cases hrainq : ∀ a₁ b₁ a₂ b₂ : Fin 5, (graphBook 3).Adj a₁ b₁ → (graphBook 3).Adj a₂ b₂ →
                  c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hvm, hadj_k23 q hqK, hrainq⟩)
              · push Not at hrainq; rcases hrainq with ⟨a1, b1, a2, b2, h1A, h2A, hcc, hsne⟩
                rcases b3AllEdges_canon a1 b1 h1A with ⟨e1, he1, hs1⟩
                rcases b3AllEdges_canon a2 b2 h2A with ⟨e2, he2, hs2⟩
                have hene : e1 ≠ e2 := fun h => hsne (hs1.symm.trans (by rw [h, hs2]))
                have hc12 : c.color (q e1.1) (q e1.2) = c.color (q e2.1) (q e2.2) := by
                  have p1 : c.color (q e1.1) (q e1.2) = c.color (q a1) (q b1) := by
                    rcases Sym2.eq_iff.mp hs1 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
                  have p2 : c.color (q e2.1) (q e2.2) = c.color (q a2) (q b2) := by
                    rcases Sym2.eq_iff.mp hs2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> [rw [h, h']; rw [h, h', c.symm]]
                  rw [p1, p2]; exact hcc
                apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
                exact Finset.mem_biUnion.mpr ⟨{e1, e2},
                  Finset.mem_powersetCard.mpr ⟨by intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
                    Finset.card_pair hene⟩,
                  Finset.mem_filter.mpr ⟨hqK, h01, h23, h24, h34, e1, by simp, e2, by simp, hene, hc12⟩⟩
            · push Not at hvm; rcases hvm with ⟨j, hj⟩
              exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)))
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  omega

private lemma rB3_hbase_pos (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 < (6 * (u0 + 1) + 207) ^ 4 -
        (13 * (u0 + 1) + 201) ^ 2 * ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) := by
  have heq : (6 * (u0 + 1) + 207) ^ 4 -
      (13 * (u0 + 1) + 201) ^ 2 * ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) =
      1814345073 + 176040228 * u0 + 5436324 * u0 ^ 2 + 53811 * u0 ^ 3 + 282 * u0 ^ 4 := by ring
  rw [heq]
  have h1 : 0 ≤ 176040228 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 5436324 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  have h3 : 0 ≤ 53811 * u0 ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hu0 3)
  have h4 : 0 ≤ 282 * u0 ^ 4 := mul_nonneg (by norm_num) (pow_nonneg hu0 4)
  linarith

private lemma rB3_hc1_nn (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 ≤ 4 * (6 * (u0 + 1) + 207) ^ 3 - (13 * (u0 + 1) + 201) ^ 2 * (u0 + 1 + 23) -
        2 * (13 * (u0 + 1) + 201) * ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) := by
  have heq : 4 * (6 * (u0 + 1) + 207) ^ 3 - (13 * (u0 + 1) + 201) ^ 2 * (u0 + 1 + 23) -
      2 * (13 * (u0 + 1) + 201) * ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) =
      35274900 + 2703464 * u0 + 64930 * u0 ^ 2 + 539 * u0 ^ 3 := by ring
  rw [heq]
  have h1 : 0 ≤ 2703464 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 64930 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  have h3 : 0 ≤ 539 * u0 ^ 3 := mul_nonneg (by norm_num) (pow_nonneg hu0 3)
  linarith

private lemma rB3_hc2_nn (u0 : ℤ) (hu0 : 0 ≤ u0) :
    0 ≤ 6 * (6 * (u0 + 1) + 207) ^ 2 -
        ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) -
        2 * (13 * (u0 + 1) + 201) * (u0 + 1 + 23) := by
  have heq : 6 * (6 * (u0 + 1) + 207) ^ 2 -
      ((6 * (u0 + 1) + 207) * (u0 + 1 + 23) + 216 * (u0 + 1)) -
      2 * (13 * (u0 + 1) + 201) * (u0 + 1 + 23) =
      256614 + 13711 * u0 + 184 * u0 ^ 2 := by ring
  rw [heq]
  have h1 : 0 ≤ 13711 * u0 := mul_nonneg (by norm_num) hu0
  have h2 : 0 ≤ 184 * u0 ^ 2 := mul_nonneg (by norm_num) (sq_nonneg u0)
  linarith

private lemma rB3_marg_lt {m r s u : ℕ} (hr : 1 ≤ r) (hm : 13 * r + 200 ≤ m)
    (hs_lt : s < r) (hu_eq : u = m - 7 * s) :
    (m + 1) ^ 2 * (u * (s + 24) + 216 * s) < u ^ 4 := by
  suffices h : (((m + 1) ^ 2 * (u * (s + 24) + 216 * s) : ℕ) : ℤ) < ((u ^ 4 : ℕ) : ℤ) by exact_mod_cast h
  have hu_z : (u : ℤ) = (m : ℤ) - 7 * s := by omega
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hu_z]
  set a : ℤ := (m : ℤ) - 13 * r - 200
  set b : ℤ := (r : ℤ) - 1 - s
  have ha0 : 0 ≤ a := by omega
  have hb0 : 0 ≤ b := by omega
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hm_eq : (m : ℤ) = 13 * r + 200 + a := by omega
  have hs_eq : (s : ℤ) = r - 1 - b := by omega
  rw [hm_eq, hs_eq]
  have hU : 13 * (r : ℤ) + 200 + a - 7 * (r - 1 - b) = 6 * r + 207 + a + 7 * b := by ring
  rw [hU]
  set c0 : ℤ := a + 7 * b
  have hc0 : 0 ≤ c0 := by linarith
  have h1 : (13 * (r : ℤ) + 200 + a + 1) ^ 2 * ((6 * r + 207 + a + 7 * b) * (r - 1 - b + 24) + 216 * (r - 1 - b)) ≤
      (13 * r + 201 + c0) ^ 2 * ((6 * r + 207 + c0) * (r + 23) + 216 * r) := by
    have hm_le : 13 * (r : ℤ) + 200 + a + 1 ≤ 13 * r + 201 + c0 := by linarith
    have hsq : (13 * (r : ℤ) + 200 + a + 1) ^ 2 ≤ (13 * r + 201 + c0) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hm_le 2
    have hR_le : (6 * (r : ℤ) + 207 + a + 7 * b) * (r - 1 - b + 24) + 216 * (r - 1 - b) ≤
        (6 * r + 207 + c0) * (r + 23) + 216 * r := by
      rw [show 6 * (r : ℤ) + 207 + a + 7 * b = 6 * r + 207 + c0 by ring]
      have := mul_le_mul_of_nonneg_left (show (r : ℤ) - 1 - b + 24 ≤ r + 23 by linarith) (by linarith : 0 ≤ 6 * (r : ℤ) + 207 + c0)
      linarith
    have hR_nn : 0 ≤ (6 * (r : ℤ) + 207 + a + 7 * b) * (r - 1 - b + 24) + 216 * (r - 1 - b) := by
      have : 0 ≤ (r : ℤ) - 1 - b := by omega
      nlinarith
    exact mul_le_mul hsq hR_le hR_nn (sq_nonneg _)
  have h2 : (13 * (r : ℤ) + 201 + c0) ^ 2 * ((6 * r + 207 + c0) * (r + 23) + 216 * r) < (6 * r + 207 + c0) ^ 4 := by
    have hr_u : (r : ℤ) = ((r : ℤ) - 1) + 1 := by ring
    have hu0 : 0 ≤ (r : ℤ) - 1 := by linarith
    have hbase : 0 < (6 * (r : ℤ) + 207) ^ 4 - (13 * r + 201) ^ 2 * ((6 * r + 207) * (r + 23) + 216 * r) := by
      rw [hr_u]; exact rB3_hbase_pos ((r : ℤ) - 1) hu0
    have hc1 : 0 ≤ 4 * (6 * (r : ℤ) + 207) ^ 3 - (13 * r + 201) ^ 2 * (r + 23) -
        2 * (13 * r + 201) * ((6 * r + 207) * (r + 23) + 216 * r) := by
      rw [hr_u]; exact rB3_hc1_nn ((r : ℤ) - 1) hu0
    have hc2 : 0 ≤ 6 * (6 * (r : ℤ) + 207) ^ 2 - ((6 * r + 207) * (r + 23) + 216 * r) -
        2 * (13 * r + 201) * (r + 23) := by
      rw [hr_u]; exact rB3_hc2_nn ((r : ℤ) - 1) hu0
    have hc3 : 0 ≤ 4 * (6 * (r : ℤ) + 207) - (r + 23) := by linarith
    have hexp : (6 * (r : ℤ) + 207 + c0) ^ 4 - (13 * r + 201 + c0) ^ 2 * ((6 * r + 207 + c0) * (r + 23) + 216 * r) =
        ((6 * r + 207) ^ 4 - (13 * r + 201) ^ 2 * ((6 * r + 207) * (r + 23) + 216 * r)) +
        c0 * (4 * (6 * r + 207) ^ 3 - (13 * r + 201) ^ 2 * (r + 23) - 2 * (13 * r + 201) * ((6 * r + 207) * (r + 23) + 216 * r)) +
        c0 ^ 2 * (6 * (6 * r + 207) ^ 2 - ((6 * r + 207) * (r + 23) + 216 * r) - 2 * (13 * r + 201) * (r + 23)) +
        c0 ^ 3 * (4 * (6 * r + 207) - (r + 23)) + c0 ^ 4 := by ring
    rw [← sub_pos, hexp]
    have ht1 := mul_nonneg hc0 hc1
    have ht2 := mul_nonneg (sq_nonneg c0) hc2
    have ht3 := mul_nonneg (pow_nonneg hc0 3) hc3
    have ht4 : 0 ≤ c0 ^ 4 := pow_nonneg hc0 4
    linarith
  have h3 : (6 * (r : ℤ) + 207 + a + 7 * b) ^ 4 = (6 * r + 207 + c0) ^ 4 := by congr 1; ring
  linarith

private lemma rB3_arith_lt {n m t r s u : ℕ}
    (hn_def : n = m * t + 1) (hr : 1 ≤ r) (hm : 13 * r + 200 ≤ m)
    (hs_lt : s < r) (hu_eq : u = m - 7 * s) (ht : 10000 * m ^ 3 ≤ t) :
    let d := u * t
    let H_thresh := 25 * t * d ^ 3 + 36 * n * t ^ 2 * d ^ 2
    (n : ℝ) * ((s * (n * t * d ^ 3) + s * 6 * H_thresh + 4 * (n * d ^ 3) +
      25 * s * n ^ 4 + 21 * (n * t * d ^ 3) : ℕ) : ℝ) < (d : ℝ) ^ 6 := by
  intro d H_thresh
  have hm_pos : 1 ≤ m := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 10000 * 1 ^ 3 := by norm_num
      _ ≤ 10000 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
      _ ≤ t := ht
  have hmarg_nat := rB3_marg_lt hr hm hs_lt hu_eq
  have hd_r : (d : ℝ) = (u : ℝ) * (t : ℝ) := by exact_mod_cast (rfl : d = u * t)
  have hnt : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn_def
  have ht_ge : (10000 : ℝ) * (m : ℝ) ^ 3 ≤ (t : ℝ) := by exact_mod_cast ht
  have hsm : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show s ≤ m by omega)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
  have hmu : (m : ℝ) ≤ 3 * (u : ℝ) := by exact_mod_cast (show m ≤ 3 * u by omega)
  have hnm : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by linarith
  have hn2_ub : (n : ℝ) ^ 2 ≤ ((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2 := by
    calc (n : ℝ) ^ 2 ≤ (((m : ℝ) + 1) * (t : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hnm 2
      _ = ((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2 := by ring
  have hstep1 : (n : ℝ) * ((s * (n * t * d ^ 3) + s * 6 * H_thresh + 4 * (n * d ^ 3) +
      25 * s * n ^ 4 + 21 * (n * t * d ^ 3) : ℕ) : ℝ) =
      (((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ)) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 +
       150 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 +
       4 * (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 +
       25 * (s : ℝ) * (n : ℝ) ^ 5) := by
    dsimp [H_thresh]; push_cast; rw [hd_r]; ring
  have hB1 : 150 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 ≤
      ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by
    have h150 : 150 * (s : ℝ) ≤ (n : ℝ) := by
      have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
        calc (m : ℝ) = (m : ℝ) * 1 := by ring
          _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = (m : ℝ) ^ 3 := by ring
      have h1 : 150 * (m : ℝ) ≤ (t : ℝ) := by
        calc 150 * (m : ℝ) ≤ 10000 * (m : ℝ) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 10000 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hm3 (by norm_num)
          _ ≤ (t : ℝ) := ht_ge
      have h2 : (t : ℝ) ≤ (m : ℝ) * (t : ℝ) := le_mul_of_one_le_left (by positivity) hm1
      linarith [mul_le_mul_of_nonneg_left hsm (by norm_num : (0 : ℝ) ≤ 150)]
    calc 150 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4
        = (150 * (s : ℝ)) * ((n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4) := mul_le_mul_of_nonneg_right h150 (by positivity)
      _ = (n : ℝ) ^ 2 * ((u : ℝ) ^ 3 * (t : ℝ) ^ 4) := by ring
      _ ≤ (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) * ((u : ℝ) ^ 3 * (t : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hn2_ub (by positivity)
      _ = ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by ring
  have hB2 : 4 * (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 ≤
      ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by
    have ht4 : (4 : ℝ) ≤ (t : ℝ) := by
      calc (4 : ℝ) ≤ 10000 * 1 ^ 3 := by norm_num
        _ ≤ 10000 * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hm1 3) (by norm_num)
        _ ≤ (t : ℝ) := ht_ge
    calc 4 * (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3
        = 4 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3) := by ring
      _ ≤ (t : ℝ) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ht4 (by positivity)
      _ = (n : ℝ) ^ 2 * ((u : ℝ) ^ 3 * (t : ℝ) ^ 4) := by ring
      _ ≤ (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) * ((u : ℝ) ^ 3 * (t : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hn2_ub (by positivity)
      _ = ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by ring
  have hB3 : 25 * (s : ℝ) * (n : ℝ) ^ 5 ≤ ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by
    have hnm2 : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
      have : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        calc (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul hm1 ht1 (by norm_num) (by linarith)
      linarith
    have hn3 : (n : ℝ) ^ 3 ≤ 8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3 := by
      calc (n : ℝ) ^ 3 ≤ (2 * (m : ℝ) * (t : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) hnm2 3
        _ = 8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3 := by ring
    have h5400 : 5400 * (s : ℝ) ≤ (t : ℝ) := by
      have hm3 : (m : ℝ) ≤ (m : ℝ) ^ 3 := by
        calc (m : ℝ) = (m : ℝ) * 1 := by ring
          _ ≤ (m : ℝ) * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
          _ = (m : ℝ) ^ 3 := by ring
      calc 5400 * (s : ℝ) ≤ 5400 * (m : ℝ) := mul_le_mul_of_nonneg_left hsm (by norm_num)
        _ ≤ 10000 * (m : ℝ) ^ 3 := by linarith
        _ ≤ (t : ℝ) := ht_ge
    have h200 : 200 * (s : ℝ) * (m : ℝ) ^ 3 ≤ (u : ℝ) ^ 3 * (t : ℝ) := by
      have hu3 : ((m : ℝ) / 3) ^ 3 ≤ (u : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc 200 * (s : ℝ) * (m : ℝ) ^ 3
          = (5400 * (s : ℝ)) * ((m : ℝ) / 3) ^ 3 := by ring
        _ ≤ (t : ℝ) * (u : ℝ) ^ 3 := mul_le_mul h5400 hu3 (by positivity) (by positivity)
        _ = (u : ℝ) ^ 3 * (t : ℝ) := mul_comm _ _
    calc 25 * (s : ℝ) * (n : ℝ) ^ 5
        = (25 * (s : ℝ) * (n : ℝ) ^ 3) * (n : ℝ) ^ 2 := by ring
      _ ≤ (25 * (s : ℝ) * (8 * (m : ℝ) ^ 3 * (t : ℝ) ^ 3)) * (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn3 (by positivity)) hn2_ub (by positivity) (by positivity)
      _ = (200 * (s : ℝ) * (m : ℝ) ^ 3) * (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 5) := by ring
      _ ≤ ((u : ℝ) ^ 3 * (t : ℝ)) * (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 5) := mul_le_mul_of_nonneg_right h200 (by positivity)
      _ = ((m : ℝ) + 1) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 6 := by ring
  have hmain : (((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ)) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) ≤
      (((m : ℝ) + 1) ^ 2 * ((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ))) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
    calc (((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ)) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4)
        = (n : ℝ) ^ 2 * (((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ)) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) := by ring
      _ ≤ (((m : ℝ) + 1) ^ 2 * (t : ℝ) ^ 2) * (((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ)) * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right hn2_ub (by positivity)
      _ = (((m : ℝ) + 1) ^ 2 * ((u : ℝ) * ((s : ℝ) + 21) + 216 * (s : ℝ))) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by ring
  have hLHS_ub : (n : ℝ) * ((s * (n * t * d ^ 3) + s * 6 * H_thresh + 4 * (n * d ^ 3) +
      25 * s * n ^ 4 + 21 * (n * t * d ^ 3) : ℕ) : ℝ) ≤
      (((m + 1) ^ 2 * (u * (s + 24) + 216 * s) : ℕ) : ℝ) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by
    rw [hstep1]; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; linarith
  have hRHS_eq : (d : ℝ) ^ 6 = ((u ^ 4 : ℕ) : ℝ) * ((u : ℝ) ^ 2 * (t : ℝ) ^ 6) := by push_cast; rw [hd_r]; ring
  rw [hRHS_eq]
  have hmarg_R : (((m + 1) ^ 2 * (u * (s + 24) + 216 * s) : ℕ) : ℝ) < ((u ^ 4 : ℕ) : ℝ) := by exact_mod_cast hmarg_nat
  exact lt_of_le_of_lt hLHS_ub (mul_lt_mul_of_pos_right hmarg_R (by positivity))

/-- **`r B₃` for ALL `r ≥ 1` at `m ≥ 13 * r + 200`** (slope `13/7 ≈ 1.857 < 2`). -/
theorem hasBalancedRainbowPropertyAt_r_B3_13r {r m : ℕ} (hr : 1 ≤ r) (hm : 13 * r + 200 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphBook 3)) m := by
  refine ⟨10000 * m ^ 3, fun t ht c => ?_⟩
  let n := m * t + 1
  have hn_def : n = m * t + 1 := rfl
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c (graphBook 3) r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c _ h)
  rcases exists_maximal_disjointCopies c (graphBook 3) hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let W : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (graphBook 3) (f i)
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  have hB3_edges : (graphBook 3).edgeFinset.card = 7 := by decide
  have hcardW : W.card = s * 7 := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (edgeColorSet c (graphBook 3) (f i)).card
        = ∑ _i : Fin s, 7 := Finset.sum_congr rfl fun i _ => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hB3_edges]
      _ = s * 7 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardVM : VM.card ≤ s * 5 :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, 5 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * 5 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set u := C0.card
  have hu_eq : u = m - 7 * s := by
    have h : u + W.card = m := by
      simpa [u, C0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    omega
  have hm_pos : 1 ≤ m := by omega
  have hu37 : 37 ≤ u := by omega
  have ht_pos : 1 ≤ t := by
    calc 1 ≤ 10000 * 1 ^ 3 := by norm_num
      _ ≤ 10000 * m ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pos 3)
      _ ≤ t := ht
  have hn_pos : 0 < n := by omega
  let G := colorSubgraph c C0
  let d := u * t
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hUB := rB3_good_upper_bound c hn_def ht f hrain hdisjV hdisjC hmax hu37 hm_pos
  have hLB := rB3_good_lower_bound c C0 VM hcardVM
  let K23F := graphHoms (graphKab 2 3) G
  have hK23_lb : (d : ℝ) ^ 6 ≤ (n : ℝ) * (K23F.card : ℝ) := by
    have hj := card_hom_Kab_regular_ge G hreg (a := 2) (b := 3) (by decide) (by decide)
    have hn_r : (0 : ℝ) < n := by exact_mod_cast hn_pos
    have : (n : ℝ) ^ 5 * ((d : ℝ) / n) ^ 6 = (d : ℝ) ^ 6 / n := by field_simp
    change (n : ℝ) ^ 5 * ((d : ℝ) / n) ^ 6 ≤ (K23F.card : ℝ) at hj
    rw [this, div_le_iff₀ hn_r] at hj
    linarith
  set H_thresh : ℕ := 25 * t * d ^ 3 + 36 * n * t ^ 2 * d ^ 2
  have htot_R : (d : ℝ) ^ 6 ≤ (n : ℝ) * ((s * (n * t * d ^ 3) + s * 6 * H_thresh + 4 * (n * d ^ 3) + 25 * s * n ^ 4 + 21 * (n * t * d ^ 3) : ℕ) : ℝ) :=
    hK23_lb.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast (by dsimp only [n, G, u, d, W, C0, VM, H_thresh, K23F] at hUB hLB ⊢; omega : K23F.card ≤ _)) (by positivity))
  have hrev_R := rB3_arith_lt hn_def hr hm hs_lt hu_eq ht
  linarith

/-- Direct `FormalConjectures` bridge for `r B₃` at `m ≥ 13 * r + 200`. -/
theorem fc_hasRainbow_r_B3_13r {r m : ℕ} (hr : 1 ≤ r) (hm : 13 * r + 200 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (graphBook 3)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_B3_13r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

end Erdos811.AugmentingPackingExt
