import Erdos811.Core
import Erdos811.CkUniform
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.UniversalPackingLaw
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Universal 2-for-1 Augmenting Packing Law (`AugmentingPackingLaw.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Breaks Wave 12 `UniversalPackingLaw.lean`'s Turán slopes (`χ - 1` for cliques and `2`
for odd cycles / almost-bipartite graphs) using an elementary, zero-citation,
regularity-lemma-free **1-color-in-`W` 2-for-1 block swap**:

1. **Universal 2-for-1 Block-Swap Principle (`Section 1`):**
   - `HasDisjointRainbowCopies`, `hasRainbow_disjointCopies_of_hasDisjoint`,
     `exists_maximal_disjointCopies`, `not_two_disjoint_completions_in_same_block`,
     `sum_completions_le_of_no_two_heavy`.
2. **ALL Cycles `r C_k` (`k ≥ 3`, odd AND even — breaking slope `2 → 1 + 1/k`, `Section 2`):**
   - `hasRainbow_r_Ck_linear`, `hasBalancedRainbowPropertyAt_r_Ck_linear`,
     `fc_hasRainbow_r_Ck_linear` (`m ≥ (k + 1) * r + k ^ 3`, `t ≥ k ^ 3 * m`).
3. **`r K_4` Breaking Turán Slope `3` (`18r + 50 → 16r + 800`, asymptotic slope `5/2`, `Section 3`):**
   - `card_hom_K4Minus_regular_ge`, `hasBalancedRainbowPropertyAt_r_K4_16r`,
     `fc_hasRainbow_r_K4_16r`, `hasBalancedRainbowPropertyAt_r_K4_asymptotic_15`.
4. **`r K_5` Breaking Turán Slope `4` (`40r + 441 → 39r + 1000`, slope `3.9`, `Section 4`):**
   - `card_hom_K5MinusEdge_regular_ge`, `hasBalancedRainbowPropertyAt_r_K5_39r`,
     `fc_hasRainbow_r_K5_39r`.
5. **Almost-Bipartite Packing Breaking Slope `2` (`Section 5`):**
   - `hasBalancedRainbowPropertyAt_r_K4Minus_8r` (`8r + 100`, slope `1.60 < 2`) + `fc_*`.
   - `hasBalancedRainbowPropertyAt_r_B3_13r` (`13r + 200`, slope `1.857 < 2`) + `fc_*`.
-/

namespace Erdos811.AugmentingPackingLaw

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.UniversalPackingLaw
open scoped BigOperators Classical

/-! ### 1. Abstract Packing State & Universal 2-for-1 Block-Swap Principle -/

/-- Existence of `s` pairwise vertex-disjoint and edge-color-disjoint rainbow copies of `F`. -/
def HasDisjointRainbowCopies {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (s : ℕ) : Prop :=
  ∃ f : Fin s → (Fin v ↪ Fin n),
    (∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
    (∀ i j : Fin s, i ≠ j →
      Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j))) ∧
    (∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c F (f i)) (edgeColorSet c F (f j)))

/-- Convert `HasDisjointRainbowCopies c F r` into `HasRainbow c (graphDisjointCopies r F)`. -/
theorem hasRainbow_disjointCopies_of_hasDisjoint {n m t v r : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (h : HasDisjointRainbowCopies c F r) :
    HasRainbow c (graphDisjointCopies r F) := by
  by_cases hv : 0 < v
  · rcases h with ⟨f, hrain, hdisjV, hdisjC⟩
    let g : Fin (r * v) → Fin n := fun x =>
      f ⟨x.val / v, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩ ⟨x.val % v, Nat.mod_lt _ hv⟩
    have hg_inj : Function.Injective g := by
      intro x y hxy
      let ix : Fin r := ⟨x.val / v, Nat.div_lt_of_lt_mul (by linarith [x.isLt])⟩
      let iy : Fin r := ⟨y.val / v, Nat.div_lt_of_lt_mul (by linarith [y.isLt])⟩
      let ux : Fin v := ⟨x.val % v, Nat.mod_lt _ hv⟩
      let uy : Fin v := ⟨y.val % v, Nat.mod_lt _ hv⟩
      have hxy' : f ix ux = f iy uy := hxy
      by_cases hij : ix = iy
      · have hfx : f ix ux = f ix uy := by rwa [← hij] at hxy'
        have hu : ux = uy := (f ix).injective hfx
        have hdiv : x.val / v = y.val / v := congrArg Fin.val hij
        have hmod : x.val % v = y.val % v := congrArg Fin.val hu
        exact Fin.ext (by
          have e1 := Nat.div_add_mod x.val v
          have e2 := Nat.div_add_mod y.val v
          rw [hdiv, hmod] at e1; omega)
      · exfalso
        have h1 : f ix ux ∈ Finset.univ.image (f ix) := Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h2 : f ix ux ∈ Finset.univ.image (f iy) := by
          rw [hxy']; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        exact Finset.disjoint_left.mp (hdisjV ix iy hij) h1 h2
    refine ⟨⟨g, hg_inj⟩, ?_⟩
    intro x₁ y₁ x₂ y₂ h1 h2 hc
    change c.color (g x₁) (g y₁) = c.color (g x₂) (g y₂) at hc
    simp only [graphDisjointCopies, dif_pos hv] at h1 h2
    let i₁ : Fin r := ⟨x₁.val / v, Nat.div_lt_of_lt_mul (by linarith [x₁.isLt])⟩
    let j₁ : Fin r := ⟨y₁.val / v, Nat.div_lt_of_lt_mul (by linarith [y₁.isLt])⟩
    let i₂ : Fin r := ⟨x₂.val / v, Nat.div_lt_of_lt_mul (by linarith [x₂.isLt])⟩
    let j₂ : Fin r := ⟨y₂.val / v, Nat.div_lt_of_lt_mul (by linarith [y₂.isLt])⟩
    have hi1 : j₁ = i₁ := Fin.ext h1.1.symm
    have hi2 : j₂ = i₂ := Fin.ext h2.1.symm
    have e1 : c.color (g x₁) (g y₁) =
        c.color (f i₁ ⟨x₁.val % v, Nat.mod_lt _ hv⟩) (f i₁ ⟨y₁.val % v, Nat.mod_lt _ hv⟩) := by
      change c.color (f i₁ _) (f j₁ _) = _; rw [hi1]
    have e2 : c.color (g x₂) (g y₂) =
        c.color (f i₂ ⟨x₂.val % v, Nat.mod_lt _ hv⟩) (f i₂ ⟨y₂.val % v, Nat.mod_lt _ hv⟩) := by
      change c.color (f i₂ _) (f j₂ _) = _; rw [hi2]
    have hmem1 : c.color (g x₁) (g y₁) ∈ edgeColorSet c F (f i₁) := by
      rw [e1]; exact Finset.mem_image.mpr
        ⟨s(⟨x₁.val % v, Nat.mod_lt _ hv⟩, ⟨y₁.val % v, Nat.mod_lt _ hv⟩),
         SimpleGraph.mem_edgeFinset.mpr h1.2, rfl⟩
    have hmem2 : c.color (g x₁) (g y₁) ∈ edgeColorSet c F (f i₂) := by
      rw [hc, e2]; exact Finset.mem_image.mpr
        ⟨s(⟨x₂.val % v, Nat.mod_lt _ hv⟩, ⟨y₂.val % v, Nat.mod_lt _ hv⟩),
         SimpleGraph.mem_edgeFinset.mpr h2.2, rfl⟩
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisjC i₁ i₂ hne) hmem1 hmem2
    have hc' : c.color (f i₁ ⟨x₁.val % v, Nat.mod_lt _ hv⟩) (f i₁ ⟨y₁.val % v, Nat.mod_lt _ hv⟩) =
        c.color (f i₁ ⟨x₂.val % v, Nat.mod_lt _ hv⟩) (f i₁ ⟨y₂.val % v, Nat.mod_lt _ hv⟩) := by
      rw [← e1, hc, e2, hi_eq]
    have hsym := hrain i₁ _ _ _ _ h1.2 h2.2 hc'
    have hdiv_eq : ∀ a b : Fin (r * v), a.val / v = b.val / v → a.val % v = b.val % v → a = b :=
      fun a b hd hm => Fin.ext (by
        have ea := Nat.div_add_mod a.val v
        have eb := Nat.div_add_mod b.val v
        rw [hd, hm] at ea; omega)
    rcases Sym2.eq_iff.mp hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact by
        rw [hdiv_eq x₁ x₂ (congrArg Fin.val hi_eq) (congrArg Fin.val ha),
            hdiv_eq y₁ y₂ (congrArg Fin.val (hi1.trans (hi_eq.trans hi2.symm))) (congrArg Fin.val hb)]
    · exact by
        rw [hdiv_eq x₁ y₂ (congrArg Fin.val (hi_eq.trans hi2.symm)) (congrArg Fin.val ha),
            hdiv_eq y₁ x₂ (congrArg Fin.val (hi1.trans hi_eq)) (congrArg Fin.val hb), Sym2.eq_swap]
  · have hv0 : v = 0 := by omega
    subst hv0
    refine ⟨⟨fun x => Fin.elim0 (by simpa using x), fun x => Fin.elim0 (by simpa using x)⟩, ?_⟩
    intro x; exact Fin.elim0 (by simpa using x)

/-- If `c` has no `r` disjoint rainbow copies of `F`, there exists a maximal `s < r`. -/
lemma exists_maximal_disjointCopies {n m t v r : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (hr : 1 ≤ r)
    (hno : ¬ HasDisjointRainbowCopies c F r) :
    ∃ s < r, HasDisjointRainbowCopies c F s ∧ ¬ HasDisjointRainbowCopies c F (s + 1) := by
  have h0 : HasDisjointRainbowCopies c F 0 :=
    ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have haux : ∀ k ≤ r, HasDisjointRainbowCopies c F k →
      ∃ s < r, HasDisjointRainbowCopies c F s ∧ ¬ HasDisjointRainbowCopies c F (s + 1) := by
    intro k hk hck
    induction hrem : r - k generalizing k with
    | zero =>
      have : k = r := by omega
      subst this; exact absurd hck hno
    | succ d ih =>
      by_cases hsucc : HasDisjointRainbowCopies c F (k + 1)
      · exact ih (k + 1) (by omega) hsucc (by omega)
      · exact ⟨k, by omega, hck, hsucc⟩
  exact haux 0 (by omega) h0

/-- **Universal 2-for-1 Replacement Lemma.** -/
theorem not_two_disjoint_completions_in_same_block {n m t v s : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (f : Fin s → (Fin v ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j →
      Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c F (f i)) (edgeColorSet c F (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c F (s + 1))
    (i₀ : Fin s) (a₁ a₂ : Fin m)
    (ha1 : a₁ ∈ edgeColorSet c F (f i₀))
    (ha2 : a₂ ∈ edgeColorSet c F (f i₀))
    (g₁ g₂ : Fin v ↪ Fin n)
    (hg1_rain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (g₁ u₁) (g₁ v₁) = c.color (g₁ u₂) (g₁ v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hg2_rain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (g₂ u₁) (g₂ v₁) = c.color (g₂ u₂) (g₂ v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV_12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂))
    (hdisjV_1 : ∀ i : Fin s, Disjoint (Finset.univ.image g₁) (Finset.univ.image (f i)))
    (hdisjV_2 : ∀ i : Fin s, Disjoint (Finset.univ.image g₂) (Finset.univ.image (f i)))
    (hC1_sub : edgeColorSet c F g₁ ⊆
      insert a₁ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s => edgeColorSet c F (f i))))
    (hC2_sub : edgeColorSet c F g₂ ⊆
      insert a₂ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s => edgeColorSet c F (f i))))
    (hdisjC_12 : Disjoint (edgeColorSet c F g₁) (edgeColorSet c F g₂)) :
    False := by
  let f' : Fin (s + 1) → (Fin v ↪ Fin n) := fun j =>
    if hj : j.val < s then
      if (⟨j.val, hj⟩ : Fin s) = i₀ then g₁ else f ⟨j.val, hj⟩
    else g₂
  have h1_eq : ∀ (j : Fin (s + 1)) (hj : j.val < s), (⟨j.val, hj⟩ : Fin s) = i₀ → f' j = g₁ :=
    fun j hj heq => by simp [f', hj, heq]
  have h2_eq : ∀ (j : Fin (s + 1)) (hj : j.val < s), (⟨j.val, hj⟩ : Fin s) ≠ i₀ → f' j = f ⟨j.val, hj⟩ :=
    fun j hj hne => by simp [f', hj, hne]
  have h3_eq : ∀ (j : Fin (s + 1)), ¬ j.val < s → f' j = g₂ :=
    fun j hge => by simp [f', hge]
  have hdisjC_g1 : ∀ i : Fin s, i ≠ i₀ → Disjoint (edgeColorSet c F g₁) (edgeColorSet c F (f i)) := by
    intro i hne; rw [Finset.disjoint_left]; intro col hc1 hci
    have h1 := hC1_sub hc1
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
    rcases h1 with rfl | hnotW
    · exact Finset.disjoint_left.mp (hdisjC i₀ i hne.symm) ha1 hci
    · exact hnotW (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hci⟩)
  have hdisjC_g2 : ∀ i : Fin s, i ≠ i₀ → Disjoint (edgeColorSet c F g₂) (edgeColorSet c F (f i)) := by
    intro i hne; rw [Finset.disjoint_left]; intro col hc2 hci
    have h2 := hC2_sub hc2
    simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_univ, true_and] at h2
    rcases h2 with rfl | hnotW
    · exact Finset.disjoint_left.mp (hdisjC i₀ i hne.symm) ha2 hci
    · exact hnotW (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hci⟩)
  have hne_fin : ∀ (j₁ j₂ : Fin (s + 1)) (h1 : j₁.val < s) (h2 : j₂.val < s),
      j₁ ≠ j₂ → (⟨j₁.val, h1⟩ : Fin s) ≠ ⟨j₂.val, h2⟩ :=
    fun _ _ _ _ hne heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))
  apply hmax
  refine ⟨f', ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val < s
    · by_cases hi : (⟨j.val, hj⟩ : Fin s) = i₀
      · rw [h1_eq j hj hi]; exact hg1_rain
      · rw [h2_eq j hj hi]; exact hrain _
    · rw [h3_eq j hj]; exact hg2_rain
  · intro j₁ j₂ hne
    by_cases h1 : j₁.val < s <;> by_cases h2 : j₂.val < s
    · by_cases hi1 : (⟨j₁.val, h1⟩ : Fin s) = i₀ <;> by_cases hi2 : (⟨j₂.val, h2⟩ : Fin s) = i₀
      · exfalso; exact hne_fin j₁ j₂ h1 h2 hne (hi1.trans hi2.symm)
      · rw [h1_eq j₁ h1 hi1, h2_eq j₂ h2 hi2]; exact hdisjV_1 _
      · rw [h2_eq j₁ h1 hi1, h1_eq j₂ h2 hi2]; exact (hdisjV_1 _).symm
      · rw [h2_eq j₁ h1 hi1, h2_eq j₂ h2 hi2]; exact hdisjV _ _ (hne_fin j₁ j₂ h1 h2 hne)
    · by_cases hi1 : (⟨j₁.val, h1⟩ : Fin s) = i₀
      · rw [h1_eq j₁ h1 hi1, h3_eq j₂ h2]; exact hdisjV_12
      · rw [h2_eq j₁ h1 hi1, h3_eq j₂ h2]; exact (hdisjV_2 _).symm
    · by_cases hi2 : (⟨j₂.val, h2⟩ : Fin s) = i₀
      · rw [h3_eq j₁ h1, h1_eq j₂ h2 hi2]; exact hdisjV_12.symm
      · rw [h3_eq j₁ h1, h2_eq j₂ h2 hi2]; exact hdisjV_2 _
    · exact (hne (Fin.ext (by omega))).elim
  · intro j₁ j₂ hne
    by_cases h1 : j₁.val < s <;> by_cases h2 : j₂.val < s
    · by_cases hi1 : (⟨j₁.val, h1⟩ : Fin s) = i₀ <;> by_cases hi2 : (⟨j₂.val, h2⟩ : Fin s) = i₀
      · exfalso; exact hne_fin j₁ j₂ h1 h2 hne (hi1.trans hi2.symm)
      · rw [h1_eq j₁ h1 hi1, h2_eq j₂ h2 hi2]; exact hdisjC_g1 _ hi2
      · rw [h2_eq j₁ h1 hi1, h1_eq j₂ h2 hi2]; exact (hdisjC_g1 _ hi1).symm
      · rw [h2_eq j₁ h1 hi1, h2_eq j₂ h2 hi2]; exact hdisjC _ _ (hne_fin j₁ j₂ h1 h2 hne)
    · by_cases hi1 : (⟨j₁.val, h1⟩ : Fin s) = i₀
      · rw [h1_eq j₁ h1 hi1, h3_eq j₂ h2]; exact hdisjC_12
      · rw [h2_eq j₁ h1 hi1, h3_eq j₂ h2]; exact (hdisjC_g2 _ hi1).symm
    · by_cases hi2 : (⟨j₂.val, h2⟩ : Fin s) = i₀
      · rw [h3_eq j₁ h1, h1_eq j₂ h2 hi2]; exact hdisjC_12.symm
      · rw [h3_eq j₁ h1, h2_eq j₂ h2 hi2]; exact hdisjC_g2 _ hi2
    · exact (hne (Fin.ext (by omega))).elim

/-- **Universal Heavy-Color Pigeonhole Lemma.** -/
lemma sum_completions_le_of_no_two_heavy {m s e : ℕ}
    (B : Fin s → Finset (Fin m))
    (hcardB : ∀ i : Fin s, (B i).card = e)
    (hdisjB : ∀ i j : Fin s, i ≠ j → Disjoint (B i) (B j))
    (H : Fin m → ℕ) (M_cap H_thresh : ℕ)
    (hcap : ∀ i : Fin s, ∀ a ∈ B i, H a ≤ M_cap)
    (hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh)
    (hTM : H_thresh ≤ M_cap) :
    ∑ a ∈ Finset.univ.biUnion B, H a ≤ s * M_cap + s * (e - 1) * H_thresh := by
  have hpw : ((Finset.univ : Finset (Fin s)) : Set (Fin s)).PairwiseDisjoint B :=
    fun i _ j _ h => hdisjB i j h
  rw [Finset.sum_biUnion hpw]
  have hblock : ∀ i : Fin s, ∑ a ∈ B i, H a ≤ M_cap + (e - 1) * H_thresh := by
    intro i
    by_cases he : ∃ a ∈ B i, H_thresh < H a
    · rcases he with ⟨a₀, ha₀, hgt⟩
      rw [← Finset.add_sum_erase (B i) H ha₀]
      have h1 : H a₀ ≤ M_cap := hcap i a₀ ha₀
      have h2 : ∑ a ∈ (B i).erase a₀, H a ≤ (e - 1) * H_thresh := by
        calc ∑ a ∈ (B i).erase a₀, H a
            ≤ ∑ _a ∈ (B i).erase a₀, H_thresh :=
                Finset.sum_le_sum fun a ha =>
                  hno2 i a₀ ha₀ a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha).symm hgt
          _ = ((B i).erase a₀).card * H_thresh := by simp [Finset.sum_const, smul_eq_mul]
          _ = (e - 1) * H_thresh := by rw [Finset.card_erase_of_mem ha₀, hcardB i]
      exact Nat.add_le_add h1 h2
    · push Not at he
      calc ∑ a ∈ B i, H a ≤ ∑ _a ∈ B i, H_thresh := Finset.sum_le_sum fun a ha => he a ha
        _ = e * H_thresh := by simp [hcardB i, Finset.sum_const, smul_eq_mul]
        _ ≤ M_cap + (e - 1) * H_thresh := by
            by_cases he0 : e = 0
            · simp [he0]
            · have : e * H_thresh = H_thresh + (e - 1) * H_thresh := by
                have hsub : e = (e - 1) + 1 := by omega
                conv_lhs => rw [hsub, add_mul, one_mul]
                omega
              linarith
  calc ∑ i : Fin s, ∑ a ∈ B i, H a
      ≤ ∑ _i : Fin s, (M_cap + (e - 1) * H_thresh) := Finset.sum_le_sum fun i _ => hblock i
    _ = s * M_cap + s * (e - 1) * H_thresh := by
        simp [Finset.sum_const, smul_eq_mul]; ring

/-- Color set cardinality of a rainbow embedding. -/
lemma card_edgeColorSet_eq {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (f : Fin v ↪ Fin n)
    (hrain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)) :
    (edgeColorSet c F f).card = F.edgeFinset.card := by
  unfold edgeColorSet
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ heq
  have h1 : s(e₁.out.1, e₁.out.2) = e₁ := Quot.out_eq e₁
  have h2 : s(e₂.out.1, e₂.out.2) = e₂ := Quot.out_eq e₂
  have ha1 : F.Adj e₁.out.1 e₁.out.2 := by
    have : e₁ ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp he₁
    rwa [← h1] at this
  have ha2 : F.Adj e₂.out.1 e₂.out.2 := by
    have : e₂ ∈ F.edgeSet := SimpleGraph.mem_edgeFinset.mp he₂
    rwa [← h2] at this
  rw [← h1, ← h2] at heq ⊢
  exact hrain _ _ _ _ ha1 ha2 heq

/-- Ordered pairs `(x, y)` with `x ≠ y` and `c.color x y = a` number `n * t`. -/
lemma card_ordered_edges_of_col {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) :
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a).card = n * t := by
  have hpart : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a) =
      Finset.univ.biUnion fun u : Fin n =>
        (Finset.univ.filter fun w : Fin n => w ≠ u ∧ c.color u w = a).image (fun w => (u, w)) := by
    ext ⟨u, w⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hne, hc⟩; exact ⟨u, w, ⟨hne.symm, hc⟩, rfl, rfl⟩
    · rintro ⟨u', w', ⟨hne, hc⟩, rfl, rfl⟩; exact ⟨hne.symm, hc⟩
  rw [hpart, Finset.card_biUnion]
  · simp [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), c.deg_eq,
      Finset.sum_const, smul_eq_mul]
  · intro u₁ _ u₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]; intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
    exact hne (congrArg Prod.fst h2').symm

/-- Extend an `s`-packing by one disjoint rainbow copy lying wholly in `C₀`. -/
lemma not_disjoint_copy_in_C0 {n m t v s : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (f : Fin s → (Fin v ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j →
      Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c F (f i)) (edgeColorSet c F (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c F (s + 1))
    (g : Fin v ↪ Fin n)
    (hg_rain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (g u₁) (g v₁) = c.color (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjVg : ∀ i : Fin s, Disjoint (Finset.univ.image g) (Finset.univ.image (f i)))
    (hC_sub : edgeColorSet c F g ⊆
      Finset.univ \ (Finset.univ.biUnion fun i : Fin s => edgeColorSet c F (f i))) :
    False := by
  let f' : Fin (s + 1) → (Fin v ↪ Fin n) := fun j =>
    if hj : j.val < s then f ⟨j.val, hj⟩ else g
  apply hmax
  refine ⟨f', fun j => ?_, fun j₁ j₂ hne => ?_, fun j₁ j₂ hne => ?_⟩
  · by_cases hj : j.val < s
    · simp only [f', dif_pos hj]; exact hrain _
    · simp only [f', dif_neg hj]; exact hg_rain
  · by_cases h1 : j₁.val < s <;> by_cases h2 : j₂.val < s
    · simp only [f', dif_pos h1, dif_pos h2]
      exact hdisjV _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [f', dif_pos h1, dif_neg h2]; exact (hdisjVg _).symm
    · simp only [f', dif_neg h1, dif_pos h2]; exact hdisjVg _
    · exact (hne (Fin.ext (by omega))).elim
  · by_cases h1 : j₁.val < s <;> by_cases h2 : j₂.val < s
    · simp only [f', dif_pos h1, dif_pos h2]
      exact hdisjC _ _ (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [f', dif_pos h1, dif_neg h2]
      rw [Finset.disjoint_left]; intro col hc1 hc2
      exact (Finset.mem_sdiff.mp (hC_sub hc2)).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hc1⟩)
    · simp only [f', dif_neg h1, dif_pos h2]
      rw [Finset.disjoint_left]; intro col hc1 hc2
      exact (Finset.mem_sdiff.mp (hC_sub hc1)).2 (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, hc2⟩)
    · exact (hne (Fin.ext (by omega))).elim

/-! ### 0. Reusable Exact Tree-Counting Helpers on `Fin 4` and `Fin 5` -/

/-- Exact count of `q : Fin v → Fin n` hitting `VM` at any coordinate: `≤ v * VM.card * n^(v-1)`. -/
lemma card_hits_VM_le {n v : ℕ} (VM : Finset (Fin n)) (_hv : 1 ≤ v) :
    (Finset.univ.filter fun q : Fin v → Fin n => ∃ j : Fin v, q j ∈ VM).card ≤
    v * VM.card * n ^ (v - 1) := by
  have hsub : (Finset.univ.filter fun q : Fin v → Fin n => ∃ j : Fin v, q j ∈ VM) ⊆
      Finset.univ.biUnion fun j : Fin v => VM.biUnion fun z =>
        Finset.univ.filter fun q : Fin v → Fin n => q j = z := by
    intro q hq; rcases (Finset.mem_filter.mp hq).2 with ⟨j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨q j, hj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hfix : ∀ (j : Fin v) (z : Fin n),
      (Finset.univ.filter fun q : Fin v → Fin n => q j = z).card = n ^ (v - 1) := fun j z => by
    let e : {q : Fin v → Fin n // q j = z} ≃ ({i : Fin v // i ≠ j} → Fin n) := {
      toFun := fun q i => q.1 i.1
      invFun := fun g => ⟨fun i => if h : i = j then z else g ⟨i, h⟩, by simp⟩
      left_inv := fun ⟨q, hq⟩ => Subtype.ext (funext fun i => by by_cases h : i = j <;> simp [h, hq])
      right_inv := fun g => funext fun ⟨i, hi⟩ => by simp [hi]
    }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc (Finset.univ.filter fun q : Fin v → Fin n => ∃ j : Fin v, q j ∈ VM).card
      ≤ ∑ j : Fin v, ∑ z ∈ VM, n ^ (v - 1) := (Finset.card_le_card hsub).trans
          (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => le_of_eq (hfix j z))))
    _ = v * VM.card * n ^ (v - 1) := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- Bound `q : Fin 4 → Fin n` with fixed `q i0 = z`, two `G`-steps from predecessors,
and one color-`a` step from a predecessor: `≤ t * d ^ 2`. -/
lemma card_fin4_fixed_v_col_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 4 → Fin n)) (i0 i1 i2 i3 : Fin 4)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (huniq : ∀ j : Fin 4, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3)
    (z : Fin n) (a : Fin m) (p2 p3 : Fin 4)
    (hp2 : p2 = i0 ∨ p2 = i1) (hp3 : p3 = i0 ∨ p3 = i1 ∨ p3 = i2)
    (hfix : ∀ q ∈ S, q i0 = z)
    (hstep1 : ∀ q ∈ S, G.Adj (q i0) (q i1))
    (hstep2 : ∀ q ∈ S, G.Adj (q p2) (q i2))
    (hcol : ∀ q ∈ S, q i3 ≠ q p3 ∧ c.color (q p3) (q i3) = a) :
    S.card ≤ t * d ^ 2 := by
  let T := (G.neighborFinset z).sigma fun x1 =>
    (if p2 = i0 then G.neighborFinset z else G.neighborFinset x1).sigma fun x2 =>
      let src := if p3 = i0 then z else if p3 = i1 then x1 else x2
      Finset.univ.filter fun x3 : Fin n => x3 ≠ src ∧ c.color src x3 = a
  have hle : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨q i1, ⟨q i2, q i3⟩⟩)
      (fun q hq => by
        have h0 := hfix q hq
        have h1 := hstep1 q hq
        have h2 := hstep2 q hq
        have ⟨hne3, hc3⟩ := hcol q hq
        have hsrc : (if p3 = i0 then z else if p3 = i1 then q i1 else q i2) = q p3 := by
          rcases hp3 with rfl | rfl | rfl
          · simp [h0]
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
        refine Finset.mem_sigma.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (h0 ▸ h1),
           Finset.mem_sigma.mpr ⟨?_,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsrc]; exact hne3, by rw [hsrc]; exact hc3⟩⟩⟩
        by_cases h : p2 = i0
        · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h0, ← h]; exact h2
        · simp only [if_neg h, SimpleGraph.mem_neighborFinset]
          have : p2 = i1 := hp2.resolve_left h; rw [← this]; exact h2)
      (fun q₁ h₁ q₂ h₂ heq => by
        rcases Sigma.mk.inj heq with ⟨hx1, h23⟩
        rcases Sigma.mk.inj (eq_of_heq h23) with ⟨hx2, hx3⟩
        replace hx3 := eq_of_heq hx3
        funext j
        rcases huniq j with rfl | rfl | rfl | rfl
        · exact (hfix q₁ h₁).trans (hfix q₂ h₂).symm
        · exact hx1
        · exact hx2
        · exact hx3)
  refine hle.trans (le_of_eq ?_)
  dsimp [T]; rw [Finset.card_sigma]
  calc ∑ x1 ∈ G.neighborFinset z,
          ((if p2 = i0 then G.neighborFinset z else G.neighborFinset x1).sigma fun x2 =>
            Finset.univ.filter fun x3 : Fin n =>
              x3 ≠ (if p3 = i0 then z else if p3 = i1 then x1 else x2) ∧
              c.color (if p3 = i0 then z else if p3 = i1 then x1 else x2) x3 = a).card
      = ∑ _x1 ∈ G.neighborFinset z, d * t := Finset.sum_congr rfl fun x1 _ => by
          rw [Finset.card_sigma]
          calc ∑ x2 ∈ (if p2 = i0 then G.neighborFinset z else G.neighborFinset x1),
                  (Finset.univ.filter fun x3 : Fin n =>
                    x3 ≠ (if p3 = i0 then z else if p3 = i1 then x1 else x2) ∧
                    c.color (if p3 = i0 then z else if p3 = i1 then x1 else x2) x3 = a).card
              = ∑ _x2 ∈ (if p2 = i0 then G.neighborFinset z else G.neighborFinset x1), t :=
                  Finset.sum_congr rfl fun _ _ => c.deg_eq _ a
            _ = d * t := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
    _ = t * d ^ 2 := by simp [hreg, Finset.sum_const, smul_eq_mul]; ring

/-- Bound `q : Fin 4 → Fin n` with fixed edge `(q a0, q a1)` of color `a`,
one `G`-step `q i2`, and one color-`col` step `q i3`: `≤ n * t ^ 2 * d`. -/
lemma card_fin4_fixed_edge_col_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 4 → Fin n)) (a0 a1 i2 i3 : Fin 4)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ i2) (ha12 : a1 ≠ i2)
    (huniq : ∀ j : Fin 4, j = a0 ∨ j = a1 ∨ j = i2 ∨ j = i3)
    (a col : Fin m) (p2 p3 : Fin 4)
    (hp2 : p2 = a0 ∨ p2 = a1) (hp3 : p3 = a0 ∨ p3 = a1 ∨ p3 = i2)
    (hfix : ∀ q ∈ S, q a0 ≠ q a1 ∧ c.color (q a0) (q a1) = a)
    (hstep2 : ∀ q ∈ S, G.Adj (q p2) (q i2))
    (hstep3 : ∀ q ∈ S, q i3 ≠ q p3 ∧ c.color (q p3) (q i3) = col) :
    S.card ≤ n * t ^ 2 * d := by
  let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
  let T := edgeA.sigma fun p =>
    (if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2).sigma fun x2 =>
      let src := if p3 = a0 then p.1 else if p3 = a1 then p.2 else x2
      Finset.univ.filter fun x3 : Fin n => x3 ≠ src ∧ c.color src x3 = col
  have hle : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨(q a0, q a1), ⟨q i2, q i3⟩⟩)
      (fun q hq => by
        have ⟨hne, hc⟩ := hfix q hq
        have h2 := hstep2 q hq
        have ⟨hne3, hc3⟩ := hstep3 q hq
        have hsrc : (if p3 = a0 then q a0 else if p3 = a1 then q a1 else q i2) = q p3 := by
          rcases hp3 with rfl | rfl | rfl
          · simp
          · simp [ha01.symm]
          · simp [ha02.symm, ha12.symm]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hc⟩,
          Finset.mem_sigma.mpr ⟨?_,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsrc]; exact hne3, by rw [hsrc]; exact hc3⟩⟩⟩
        by_cases h : p2 = a0
        · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h]; exact h2
        · simp only [if_neg h, SimpleGraph.mem_neighborFinset]
          have : p2 = a1 := hp2.resolve_left h; rw [← this]; exact h2)
      (fun q₁ _ q₂ _ heq => by
        rcases Sigma.mk.inj heq with ⟨hp, h23⟩
        rcases Sigma.mk.inj (eq_of_heq h23) with ⟨hx2, hx3⟩
        replace hx3 := eq_of_heq hx3
        funext j
        rcases huniq j with rfl | rfl | rfl | rfl
        · exact congrArg Prod.fst hp
        · exact congrArg Prod.snd hp
        · exact hx2
        · exact hx3)
  refine hle.trans (le_of_eq ?_)
  dsimp [T]; rw [Finset.card_sigma]
  have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
  calc ∑ p ∈ edgeA,
          ((if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2).sigma fun x2 =>
            Finset.univ.filter fun x3 : Fin n =>
              x3 ≠ (if p3 = a0 then p.1 else if p3 = a1 then p.2 else x2) ∧
              c.color (if p3 = a0 then p.1 else if p3 = a1 then p.2 else x2) x3 = col).card
      = ∑ _p ∈ edgeA, d * t := Finset.sum_congr rfl fun p _ => by
          rw [Finset.card_sigma]
          calc ∑ x2 ∈ (if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2),
                  (Finset.univ.filter fun x3 : Fin n =>
                    x3 ≠ (if p3 = a0 then p.1 else if p3 = a1 then p.2 else x2) ∧
                    c.color (if p3 = a0 then p.1 else if p3 = a1 then p.2 else x2) x3 = col).card
              = ∑ _x2 ∈ (if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2), t :=
                  Finset.sum_congr rfl fun _ _ => c.deg_eq _ col
            _ = d * t := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
    _ = edgeA.card * (d * t) := by simp [Finset.sum_const, smul_eq_mul]
    _ = n * t ^ 2 * d := by rw [hE]; ring

/-- Bound `q : Fin 4 → Fin n` with 3-vertex `G`-tree `(i0, i1, i2)` and color-match step
`c(q y0, q i3) = c(q x0, q x1)`: `≤ n * t * d ^ 2`. -/
lemma card_fin4_tree_colmatch_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 4 → Fin n)) (i0 i1 i2 i3 : Fin 4)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (huniq : ∀ j : Fin 4, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3)
    (p2 x0 x1 y0 : Fin 4)
    (hp2 : p2 = i0 ∨ p2 = i1)
    (hx0 : x0 ≠ i3) (hx1 : x1 ≠ i3) (hy0 : y0 ≠ i3)
    (hstep : ∀ q ∈ S, G.Adj (q i0) (q i1) ∧ G.Adj (q p2) (q i2))
    (hcol : ∀ q ∈ S, q i3 ≠ q y0 ∧ c.color (q y0) (q i3) = c.color (q x0) (q x1)) :
    S.card ≤ n * t * d ^ 2 := by
  let Base := Finset.univ.sigma fun z0 : Fin n =>
    (G.neighborFinset z0).sigma fun z1 =>
      if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1
  have hBase : Base.card = n * d ^ 2 := by
    rw [Finset.card_sigma]
    have h1 : ∀ z0 : Fin n, ((G.neighborFinset z0).sigma fun z1 =>
        if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1).card = d ^ 2 := fun z0 => by
      rw [Finset.card_sigma]
      calc _ = ∑ _z1 ∈ G.neighborFinset z0, d := Finset.sum_congr rfl fun _ _ => by split_ifs <;> exact hreg _
        _ = d ^ 2 := by simp [hreg, Finset.sum_const, smul_eq_mul, sq]
    simp [h1, Finset.sum_const, smul_eq_mul]
  let ev (b : (z0 : Fin n) × (z1 : Fin n) × Fin n) (j : Fin 4) : Fin n :=
    if j = i0 then b.1 else if j = i1 then b.2.1 else b.2.2
  let Full := Base.sigma fun b =>
    Finset.univ.filter fun v : Fin n => v ≠ ev b y0 ∧ c.color (ev b y0) v = c.color (ev b x0) (ev b x1)
  have hle : S.card ≤ Full.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨⟨q i0, ⟨q i1, q i2⟩⟩, q i3⟩)
      (fun q hq => by
        have hev : ∀ j : Fin 4, j ≠ i3 → ev ⟨q i0, ⟨q i1, q i2⟩⟩ j = q j := fun j hj => by
          rcases huniq j with rfl | rfl | rfl | rfl
          · simp [ev]
          · simp [ev, h01.symm]
          · simp [ev, h02.symm, h12.symm]
          · exact (hj rfl).elim
        have ⟨h1, h2⟩ := hstep q hq
        have ⟨hne, hc⟩ := hcol q hq
        refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_sigma.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1, ?_⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hev y0 hy0]; exact hne,
            by rw [hev y0 hy0, hev x0 hx0, hev x1 hx1]; exact hc⟩⟩
        by_cases h : p2 = i0
        · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h]; exact h2
        · simp only [if_neg h, SimpleGraph.mem_neighborFinset]
          have : p2 = i1 := hp2.resolve_left h; rw [← this]; exact h2)
      (fun q₁ _ q₂ _ heq => by
        rcases Sigma.mk.inj heq with ⟨hb, hx3⟩; replace hx3 := eq_of_heq hx3
        rcases Sigma.mk.inj hb with ⟨hx0', h12'⟩
        rcases Sigma.mk.inj (eq_of_heq h12') with ⟨hx1', hx2'⟩; replace hx2' := eq_of_heq hx2'
        funext j; rcases huniq j with rfl | rfl | rfl | rfl <;> assumption)
  refine hle.trans (le_of_eq ?_)
  dsimp [Full]; rw [Finset.card_sigma]
  calc ∑ b ∈ Base, (Finset.univ.filter fun v : Fin n =>
          v ≠ ev b y0 ∧ c.color (ev b y0) v = c.color (ev b x0) (ev b x1)).card
      = ∑ _b ∈ Base, t := Finset.sum_congr rfl fun _ _ => c.deg_eq _ _
    _ = Base.card * t := by simp [Finset.sum_const, smul_eq_mul]
    _ = n * t * d ^ 2 := by rw [hBase]; ring

/-- Bound `q : Fin 5 → Fin n` with fixed `q i0 = z`, three `G`-steps from predecessors,
and one color-`a` step from a predecessor: `≤ t * d ^ 3`. -/
lemma card_fin5_fixed_v_col_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 5 → Fin n)) (i0 i1 i2 i3 i4 : Fin 5)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (h03 : i0 ≠ i3) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (huniq : ∀ j : Fin 5, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 ∨ j = i4)
    (z : Fin n) (a : Fin m) (p2 p3 p4 : Fin 5)
    (hp2 : p2 = i0 ∨ p2 = i1)
    (hp3 : p3 = i0 ∨ p3 = i1 ∨ p3 = i2)
    (hp4 : p4 = i0 ∨ p4 = i1 ∨ p4 = i2 ∨ p4 = i3)
    (hfix : ∀ q ∈ S, q i0 = z)
    (hstep1 : ∀ q ∈ S, G.Adj (q i0) (q i1))
    (hstep2 : ∀ q ∈ S, G.Adj (q p2) (q i2))
    (hstep3 : ∀ q ∈ S, G.Adj (q p3) (q i3))
    (hcol : ∀ q ∈ S, q i4 ≠ q p4 ∧ c.color (q p4) (q i4) = a) :
    S.card ≤ t * d ^ 3 := by
  let T := (G.neighborFinset z).sigma fun x1 =>
    (if p2 = i0 then G.neighborFinset z else G.neighborFinset x1).sigma fun x2 =>
      (if p3 = i0 then G.neighborFinset z else if p3 = i1 then G.neighborFinset x1 else G.neighborFinset x2).sigma fun x3 =>
        let src := if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3
        Finset.univ.filter fun x4 : Fin n => x4 ≠ src ∧ c.color src x4 = a
  have hle : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨q i1, ⟨q i2, ⟨q i3, q i4⟩⟩⟩)
      (fun q hq => by
        have h0 := hfix q hq
        have h1 := hstep1 q hq
        have h2 := hstep2 q hq
        have h3 := hstep3 q hq
        have ⟨hne4, hc4⟩ := hcol q hq
        have hsrc : (if p4 = i0 then z else if p4 = i1 then q i1 else if p4 = i2 then q i2 else q i3) = q p4 := by
          rcases hp4 with rfl | rfl | rfl | rfl
          · simp [h0]
          · simp [h01.symm]
          · simp [h02.symm, h12.symm]
          · simp [h03.symm, h13.symm, h23.symm]
        refine Finset.mem_sigma.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (h0 ▸ h1),
           Finset.mem_sigma.mpr ⟨?_,
             Finset.mem_sigma.mpr ⟨?_,
               Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsrc]; exact hne4, by rw [hsrc]; exact hc4⟩⟩⟩⟩
        · by_cases h : p2 = i0
          · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h0, ← h]; exact h2
          · simp only [if_neg h, SimpleGraph.mem_neighborFinset]; rw [← hp2.resolve_left h]; exact h2
        · by_cases h3a : p3 = i0
          · simp only [if_pos h3a, SimpleGraph.mem_neighborFinset]; rw [← h0, ← h3a]; exact h3
          · by_cases h3b : p3 = i1
            · simp only [if_neg h3a, if_pos h3b, SimpleGraph.mem_neighborFinset]; rw [← h3b]; exact h3
            · simp only [if_neg h3a, if_neg h3b, SimpleGraph.mem_neighborFinset]
              rw [← (hp3.resolve_left h3a).resolve_left h3b]; exact h3)
      (fun q₁ h₁ q₂ h₂ heq => by
        rcases Sigma.mk.inj heq with ⟨hx1, r1⟩
        rcases Sigma.mk.inj (eq_of_heq r1) with ⟨hx2, r2⟩
        rcases Sigma.mk.inj (eq_of_heq r2) with ⟨hx3, hx4⟩
        replace hx4 := eq_of_heq hx4
        funext j; rcases huniq j with rfl | rfl | rfl | rfl | rfl
        · exact (hfix q₁ h₁).trans (hfix q₂ h₂).symm
        · exact hx1
        · exact hx2
        · exact hx3
        · exact hx4)
  refine hle.trans (le_of_eq ?_)
  dsimp [T]; rw [Finset.card_sigma]
  have hinner : ∀ x1 x2 : Fin n,
      ((if p3 = i0 then G.neighborFinset z else if p3 = i1 then G.neighborFinset x1 else G.neighborFinset x2).sigma fun x3 =>
        Finset.univ.filter fun x4 : Fin n =>
          x4 ≠ (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) ∧
          c.color (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) x4 = a).card = d * t := by
    intro x1 x2; rw [Finset.card_sigma]
    calc ∑ x3 ∈ (if p3 = i0 then G.neighborFinset z else if p3 = i1 then G.neighborFinset x1 else G.neighborFinset x2),
            (Finset.univ.filter fun x4 : Fin n =>
              x4 ≠ (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) ∧
              c.color (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) x4 = a).card
        = ∑ _x3 ∈ (if p3 = i0 then G.neighborFinset z else if p3 = i1 then G.neighborFinset x1 else G.neighborFinset x2), t :=
            Finset.sum_congr rfl fun _ _ => c.deg_eq _ a
      _ = d * t := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
  calc ∑ x1 ∈ G.neighborFinset z,
          ((if p2 = i0 then G.neighborFinset z else G.neighborFinset x1).sigma fun x2 =>
            (if p3 = i0 then G.neighborFinset z else if p3 = i1 then G.neighborFinset x1 else G.neighborFinset x2).sigma fun x3 =>
              Finset.univ.filter fun x4 : Fin n =>
                x4 ≠ (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) ∧
                c.color (if p4 = i0 then z else if p4 = i1 then x1 else if p4 = i2 then x2 else x3) x4 = a).card
      = ∑ x1 ∈ G.neighborFinset z, d * (d * t) := Finset.sum_congr rfl fun x1 _ => by
          rw [Finset.card_sigma]
          calc _ = ∑ _x2 ∈ (if p2 = i0 then G.neighborFinset z else G.neighborFinset x1), d * t :=
                  Finset.sum_congr rfl fun x2 _ => hinner x1 x2
            _ = d * (d * t) := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
    _ = t * d ^ 3 := by simp [hreg, Finset.sum_const, smul_eq_mul]; ring

/-- Bound `q : Fin 5 → Fin n` with fixed edge `(q a0, q a1)` of color `a`,
two `G`-steps `q i2, q i3`, and one color-`col` step `q i4`: `≤ n * t ^ 2 * d ^ 2`. -/
lemma card_fin5_fixed_edge_col_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 5 → Fin n)) (a0 a1 i2 i3 i4 : Fin 5)
    (ha01 : a0 ≠ a1) (ha02 : a0 ≠ i2) (ha12 : a1 ≠ i2)
    (ha03 : a0 ≠ i3) (ha13 : a1 ≠ i3) (h23 : i2 ≠ i3)
    (huniq : ∀ j : Fin 5, j = a0 ∨ j = a1 ∨ j = i2 ∨ j = i3 ∨ j = i4)
    (a col : Fin m) (p2 p3 p4 : Fin 5)
    (hp2 : p2 = a0 ∨ p2 = a1)
    (hp3 : p3 = a0 ∨ p3 = a1 ∨ p3 = i2)
    (hp4 : p4 = a0 ∨ p4 = a1 ∨ p4 = i2 ∨ p4 = i3)
    (hfix : ∀ q ∈ S, q a0 ≠ q a1 ∧ c.color (q a0) (q a1) = a)
    (hstep2 : ∀ q ∈ S, G.Adj (q p2) (q i2))
    (hstep3 : ∀ q ∈ S, G.Adj (q p3) (q i3))
    (hstep4 : ∀ q ∈ S, q i4 ≠ q p4 ∧ c.color (q p4) (q i4) = col) :
    S.card ≤ n * t ^ 2 * d ^ 2 := by
  let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
  let T := edgeA.sigma fun p =>
    (if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2).sigma fun x2 =>
      (if p3 = a0 then G.neighborFinset p.1 else if p3 = a1 then G.neighborFinset p.2 else G.neighborFinset x2).sigma fun x3 =>
        let src := if p4 = a0 then p.1 else if p4 = a1 then p.2 else if p4 = i2 then x2 else x3
        Finset.univ.filter fun x4 : Fin n => x4 ≠ src ∧ c.color src x4 = col
  have hle : S.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨(q a0, q a1), ⟨q i2, ⟨q i3, q i4⟩⟩⟩)
      (fun q hq => by
        have ⟨hne, hc⟩ := hfix q hq
        have h2 := hstep2 q hq
        have h3 := hstep3 q hq
        have ⟨hne4, hc4⟩ := hstep4 q hq
        have hsrc : (if p4 = a0 then q a0 else if p4 = a1 then q a1 else if p4 = i2 then q i2 else q i3) = q p4 := by
          rcases hp4 with rfl | rfl | rfl | rfl
          · simp
          · simp [ha01.symm]
          · simp [ha02.symm, ha12.symm]
          · simp [ha03.symm, ha13.symm, h23.symm]
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hc⟩,
          Finset.mem_sigma.mpr ⟨?_,
            Finset.mem_sigma.mpr ⟨?_,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsrc]; exact hne4, by rw [hsrc]; exact hc4⟩⟩⟩⟩
        · by_cases h : p2 = a0
          · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h]; exact h2
          · simp only [if_neg h, SimpleGraph.mem_neighborFinset]; rw [← hp2.resolve_left h]; exact h2
        · by_cases h3a : p3 = a0
          · simp only [if_pos h3a, SimpleGraph.mem_neighborFinset]; rw [← h3a]; exact h3
          · by_cases h3b : p3 = a1
            · simp only [if_neg h3a, if_pos h3b, SimpleGraph.mem_neighborFinset]; rw [← h3b]; exact h3
            · simp only [if_neg h3a, if_neg h3b, SimpleGraph.mem_neighborFinset]
              rw [← (hp3.resolve_left h3a).resolve_left h3b]; exact h3)
      (fun q₁ _ q₂ _ heq => by
        rcases Sigma.mk.inj heq with ⟨hp, r1⟩
        rcases Sigma.mk.inj (eq_of_heq r1) with ⟨hx2, r2⟩
        rcases Sigma.mk.inj (eq_of_heq r2) with ⟨hx3, hx4⟩
        replace hx4 := eq_of_heq hx4
        funext j; rcases huniq j with rfl | rfl | rfl | rfl | rfl
        · exact congrArg Prod.fst hp
        · exact congrArg Prod.snd hp
        · exact hx2
        · exact hx3
        · exact hx4)
  refine hle.trans (le_of_eq ?_)
  dsimp [T]; rw [Finset.card_sigma]
  have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
  calc ∑ p ∈ edgeA,
          ((if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2).sigma fun x2 =>
            (if p3 = a0 then G.neighborFinset p.1 else if p3 = a1 then G.neighborFinset p.2 else G.neighborFinset x2).sigma fun x3 =>
              Finset.univ.filter fun x4 : Fin n =>
                x4 ≠ (if p4 = a0 then p.1 else if p4 = a1 then p.2 else if p4 = i2 then x2 else x3) ∧
                c.color (if p4 = a0 then p.1 else if p4 = a1 then p.2 else if p4 = i2 then x2 else x3) x4 = col).card
      = ∑ _p ∈ edgeA, d * (d * t) := Finset.sum_congr rfl fun p _ => by
          rw [Finset.card_sigma]
          calc _ = ∑ x2 ∈ (if p2 = a0 then G.neighborFinset p.1 else G.neighborFinset p.2), d * t :=
                  Finset.sum_congr rfl fun x2 _ => by
                    rw [Finset.card_sigma]
                    calc _ = ∑ _x3 ∈ (if p3 = a0 then G.neighborFinset p.1 else if p3 = a1 then G.neighborFinset p.2 else G.neighborFinset x2), t :=
                            Finset.sum_congr rfl fun _ _ => c.deg_eq _ col
                      _ = d * t := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
            _ = d * (d * t) := by split_ifs <;> simp [hreg, Finset.sum_const, smul_eq_mul]
    _ = edgeA.card * (d * (d * t)) := by simp [Finset.sum_const, smul_eq_mul]
    _ = n * t ^ 2 * d ^ 2 := by rw [hE]; ring

/-- Bound `q : Fin 5 → Fin n` with 4-vertex `G`-tree `(i0, i1, i2, i3)` and color-match step
`c(q y0, q i4) = c(q x0, q x1)`: `≤ n * t * d ^ 3`. -/
lemma card_fin5_tree_colmatch_le {n m t d : ℕ} (c : BalancedColoring n m t)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d)
    (S : Finset (Fin 5 → Fin n)) (i0 i1 i2 i3 i4 : Fin 5)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h12 : i1 ≠ i2)
    (h03 : i0 ≠ i3) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (huniq : ∀ j : Fin 5, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = i3 ∨ j = i4)
    (p2 p3 x0 x1 y0 : Fin 5)
    (hp2 : p2 = i0 ∨ p2 = i1)
    (hp3 : p3 = i0 ∨ p3 = i1 ∨ p3 = i2)
    (hx0 : x0 ≠ i4) (hx1 : x1 ≠ i4) (hy0 : y0 ≠ i4)
    (hstep : ∀ q ∈ S, G.Adj (q i0) (q i1) ∧ G.Adj (q p2) (q i2) ∧ G.Adj (q p3) (q i3))
    (hcol : ∀ q ∈ S, q i4 ≠ q y0 ∧ c.color (q y0) (q i4) = c.color (q x0) (q x1)) :
    S.card ≤ n * t * d ^ 3 := by
  let Base := Finset.univ.sigma fun z0 : Fin n =>
    (G.neighborFinset z0).sigma fun z1 =>
      (if p2 = i0 then G.neighborFinset z0 else G.neighborFinset z1).sigma fun z2 =>
        if p3 = i0 then G.neighborFinset z0 else if p3 = i1 then G.neighborFinset z1 else G.neighborFinset z2
  have hBase : Base.card = n * d ^ 3 := by
    rw [Finset.card_sigma]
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
  let ev (b : (z0 : Fin n) × (z1 : Fin n) × (z2 : Fin n) × Fin n) (j : Fin 5) : Fin n :=
    if j = i0 then b.1 else if j = i1 then b.2.1 else if j = i2 then b.2.2.1 else b.2.2.2
  let Full := Base.sigma fun b =>
    Finset.univ.filter fun v : Fin n => v ≠ ev b y0 ∧ c.color (ev b y0) v = c.color (ev b x0) (ev b x1)
  have hle : S.card ≤ Full.card :=
    Finset.card_le_card_of_injOn (fun q => ⟨⟨q i0, ⟨q i1, ⟨q i2, q i3⟩⟩⟩, q i4⟩)
      (fun q hq => by
        have hev : ∀ j : Fin 5, j ≠ i4 → ev ⟨q i0, ⟨q i1, ⟨q i2, q i3⟩⟩⟩ j = q j := fun j hj => by
          rcases huniq j with rfl | rfl | rfl | rfl | rfl
          · simp [ev]
          · simp [ev, h01.symm]
          · simp [ev, h02.symm, h12.symm]
          · simp [ev, h03.symm, h13.symm, h23.symm]
          · exact (hj rfl).elim
        have ⟨h1, h2, h3⟩ := hstep q hq
        have ⟨hne, hc⟩ := hcol q hq
        refine Finset.mem_sigma.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
          Finset.mem_sigma.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h1,
          Finset.mem_sigma.mpr ⟨?_, ?_⟩⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hev y0 hy0]; exact hne,
            by rw [hev y0 hy0, hev x0 hx0, hev x1 hx1]; exact hc⟩⟩
        · by_cases h : p2 = i0
          · simp only [if_pos h, SimpleGraph.mem_neighborFinset]; rw [← h]; exact h2
          · simp only [if_neg h, SimpleGraph.mem_neighborFinset]; rw [← hp2.resolve_left h]; exact h2
        · by_cases h3a : p3 = i0
          · simp only [if_pos h3a, SimpleGraph.mem_neighborFinset]; rw [← h3a]; exact h3
          · by_cases h3b : p3 = i1
            · simp only [if_neg h3a, if_pos h3b, SimpleGraph.mem_neighborFinset]; rw [← h3b]; exact h3
            · simp only [if_neg h3a, if_neg h3b, SimpleGraph.mem_neighborFinset]
              rw [← (hp3.resolve_left h3a).resolve_left h3b]; exact h3)
      (fun q₁ _ q₂ _ heq => by
        rcases Sigma.mk.inj heq with ⟨hb, hx4⟩; replace hx4 := eq_of_heq hx4
        rcases Sigma.mk.inj hb with ⟨hx0', r1⟩
        rcases Sigma.mk.inj (eq_of_heq r1) with ⟨hx1', r2⟩
        rcases Sigma.mk.inj (eq_of_heq r2) with ⟨hx2', hx3'⟩; replace hx3' := eq_of_heq hx3'
        funext j; rcases huniq j with rfl | rfl | rfl | rfl | rfl <;> assumption)
  refine hle.trans (le_of_eq ?_)
  dsimp [Full]; rw [Finset.card_sigma]
  calc ∑ b ∈ Base, (Finset.univ.filter fun v : Fin n =>
          v ≠ ev b y0 ∧ c.color (ev b y0) v = c.color (ev b x0) (ev b x1)).card
      = ∑ _b ∈ Base, t := Finset.sum_congr rfl fun _ _ => c.deg_eq _ _
    _ = Base.card * t := by simp [Finset.sum_const, smul_eq_mul]
    _ = n * t * d ^ 3 := by rw [hBase]; ring


/-! ### 2. `r K₄`: Breaking Turán Slope `3` (`18r + 50 → 16r + 800`, Asymptotic `5/2`) -/

/-- Exact Moon–Moser + Cauchy–Schwarz diamond (`K₄⁻`) lower bound in any `d`-regular graph:
`n * d * hom(K₄⁻, G) ≥ (n * d * (2 * d - n)) ^ 2`.
We encode `K₄⁻` as 4-tuples `(u, v, w₁, w₂)` with `uv, uw₁, uw₂, vw₁, vw₂ ∈ E(G)`
(missing edge `(w₁, w₂)`). -/
lemma card_hom_diamond_regular_ge {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) :
    let Diamond := Finset.univ.filter fun q : (Fin n × Fin n) × (Fin n × Fin n) =>
      G.Adj q.1.1 q.1.2 ∧ G.Adj q.1.1 q.2.1 ∧ G.Adj q.1.1 q.2.2 ∧
      G.Adj q.1.2 q.2.1 ∧ G.Adj q.1.2 q.2.2
    (n * d) * Diamond.card ≥ (n * d * (2 * d - n)) ^ 2 := by
  intro Diamond
  let Edir := Finset.univ.filter fun p : Fin n × Fin n => G.Adj p.1 p.2
  let cn (p : Fin n × Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n => G.Adj p.1 w ∧ G.Adj p.2 w
  have hEdir : Edir.card = n * d := by
    have hpart : Edir = Finset.univ.biUnion fun u : Fin n => (G.neighborFinset u).image (fun v => (u, v)) := by
      ext ⟨u, v⟩; simp [Edir, SimpleGraph.mem_neighborFinset]
    rw [hpart, Finset.card_biUnion]
    · simp [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), hreg,
        Finset.sum_const, smul_eq_mul]
    · intro u₁ _ u₂ _ hne; change Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne (congrArg Prod.fst h2').symm
  have hK3_eq : ∑ p ∈ Edir, (cn p).card = (graphHoms (⊤ : SimpleGraph (Fin 3)) G).card := by
    let S := Edir.sigma cn
    have : ∑ p ∈ Edir, (cn p).card = S.card := (Finset.card_sigma Edir cn).symm
    rw [this]
    refine Finset.card_bij
      (fun x _ => ![x.1.1, x.1.2, x.2])
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hp, hw⟩
        have h12 : G.Adj x.1.1 x.1.2 := (Finset.mem_filter.mp hp).2
        have ⟨h13, h23⟩ := (Finset.mem_filter.mp hw).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
        fin_cases a <;> fin_cases b <;> simp_all [SimpleGraph.top_adj, G.symm.symm])
      (fun x₁ _ x₂ _ heq => by
        have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        have h2 := congrFun heq 2
        dsimp at h0 h1 h2
        exact Sigma.ext (Prod.ext h0 h1) (heq_of_eq h2))
      (fun f hf => by
        have ha := (Finset.mem_filter.mp hf).2
        refine ⟨⟨(f 0, f 1), f 2⟩,
          Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha 0 1 (by decide)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha 0 2 (by decide), ha 1 2 (by decide)⟩⟩,
          funext fun i => by fin_cases i <;> rfl⟩)
  have hK3_lb : n * d * (2 * d - n) ≤ ∑ p ∈ Edir, (cn p).card := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hd_le : d ≤ n := by
      have := (G.neighborFinset ⟨0, Nat.pos_of_ne_zero hn0⟩).card_le_univ
      simpa [hreg ⟨0, Nat.pos_of_ne_zero hn0⟩] using this
    rw [hK3_eq]
    have hmm := card_labeledCliques_regular_ge G hreg 3
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, zero_mul, Nat.sub_zero] at hmm
    have h1 : n - (n - d) = d := by omega
    have h2 : n - 2 * (n - d) = 2 * d - n := by omega
    rw [h1, h2] at hmm
    simpa [mul_assoc] using hmm
  have hDiam_eq : ∑ p ∈ Edir, (cn p).card ^ 2 = Diamond.card := by
    let S := Edir.sigma fun p => cn p ×ˢ cn p
    have : ∑ p ∈ Edir, (cn p).card ^ 2 = S.card := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun p _ => by rw [Finset.card_product, sq]
    rw [this]
    refine Finset.card_bij
      (fun x _ => (x.1, x.2))
      (fun x hx => by
        rcases Finset.mem_sigma.mp hx with ⟨hp, hw⟩
        rcases Finset.mem_product.mp hw with ⟨hw1, hw2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2,
          (Finset.mem_filter.mp hw1).2.1, (Finset.mem_filter.mp hw2).2.1,
          (Finset.mem_filter.mp hw1).2.2, (Finset.mem_filter.mp hw2).2.2⟩)
      (fun x₁ _ x₂ _ h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h12, h13, h14, h23, h24⟩
        exact ⟨⟨q.1, q.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h13, h23⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h14, h24⟩⟩⟩, rfl⟩)
  have hcs := pow_sum_le_card_mul_sum_pow
    (s := Edir) (f := fun p => ((cn p).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) 1
  simp only [show 1 + 1 = 2 by rfl, pow_one] at hcs
  have h1R : ((n * d * (2 * d - n) : ℕ) : ℝ) ≤ ∑ p ∈ Edir, ((cn p).card : ℝ) := by
    exact_mod_cast hK3_lb
  have h2R : ((n * d * (2 * d - n) : ℕ) : ℝ) ^ 2 ≤ (∑ p ∈ Edir, ((cn p).card : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h1R 2
  have h3R : ∑ p ∈ Edir, ((cn p).card : ℝ) ^ 2 = (Diamond.card : ℝ) := by
    rw [← hDiam_eq]; push_cast; rfl
  have h4R : (Edir.card : ℝ) = ((n * d : ℕ) : ℝ) := by exact_mod_cast hEdir
  rw [h3R, h4R] at hcs
  have hfinalR : ((n * d * (2 * d - n) : ℕ) : ℝ) ^ 2 ≤ ((n * d : ℕ) : ℝ) * (Diamond.card : ℝ) :=
    h2R.trans hcs
  exact_mod_cast hfinalR


/-! ### 2b. Top-Level Finite Edge Tables & Split `r K₄` Lemmas -/

private def k4DiamEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)}
private def k4AllEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)}

private lemma k4DiamEdges_card : k4DiamEdges.card = 5 := by decide
private lemma k4AllEdges_powerset2_card : (k4AllEdges.powersetCard 2).card = 15 := by decide
private lemma k4AllEdges_ne : ∀ e ∈ k4AllEdges, e.1 ≠ e.2 := by decide
private lemma k4AllEdges_sym2_ne : ∀ u ∈ k4AllEdges, ∀ v ∈ k4AllEdges, u ≠ v → s(u.1, u.2) ≠ s(v.1, v.2) := by decide
private lemma k4AllEdges_canon : ∀ x y : Fin 4, x ≠ y → ∃ e ∈ k4AllEdges, s(e.1, e.2) = s(x, y) := by decide
private lemma k4DiamEdges_or : ∀ u v : Fin 4, u ≠ v → s(u, v) ≠ s(2, 3) → (u, v) ∈ k4DiamEdges ∨ (v, u) ∈ k4DiamEdges := by decide

private lemma k4_fin4_tree_order : ∀ v : Fin 4,
    ∃ i0 i1 i2 : Fin 4,
      i0 ≠ i1 ∧ i0 ≠ i2 ∧ i1 ≠ i2 ∧
      (∀ j : Fin 4, j = i0 ∨ j = i1 ∨ j = i2 ∨ j = v) ∧
      s(i0, i1) ≠ s(2, 3) ∧ s(i0, i2) ≠ s(2, 3) := by decide

private lemma k4_mem_diam {n m t : ℕ} (c : BalancedColoring n m t) (W C0 : Finset (Fin m))
    (q : Fin 4 → Fin n) (aq col : Fin m)
    (hqa : c.color (q 2) (q 3) = aq) (haW : aq ∈ W) (hC0 : C0 = Finset.univ \ W)
    (hcolC0 : col ∈ C0) (hmem : col ∈ edgeColorSet c (⊤ : SimpleGraph (Fin 4)) q) :
    ∃ e ∈ k4DiamEdges, c.color (q e.1) (q e.2) = col := by
  rcases Finset.mem_image.mp hmem with ⟨e, he, hce⟩
  refine Sym2.ind (fun u v huv heq => ?_) e he hce
  change c.color (q u) (q v) = col at heq
  have hne : u ≠ v := by simpa [SimpleGraph.top_adj] using SimpleGraph.mem_edgeFinset.mp huv
  by_cases h23 : s(u, v) = s(2, 3)
  · exfalso
    have hca : col = aq := by
      rw [← heq]
      rcases Sym2.eq_iff.mp h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hqa
      · rw [c.symm]; exact hqa
    rw [hC0] at hcolC0
    exact (Finset.mem_sdiff.mp hcolC0).2 (hca ▸ haW)
  · rcases k4DiamEdges_or u v hne h23 with h | h
    · exact ⟨(u, v), h, heq⟩
    · exact ⟨(v, u), h, (c.symm _ _).trans heq⟩

private lemma rK4_good_upper_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 32 * m ^ 2 ≤ t)
    (f : Fin s → (Fin 4 ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin 4, (⊤ : SimpleGraph (Fin 4)).Adj u₁ v₁ →
      (⊤ : SimpleGraph (Fin 4)).Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i)) (edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin 4)) (s + 1))
    (hu26 : 26 ≤ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s =>
      edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i))).card)
    (hm_pos : 1 ≤ m) :
    let W := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i)
    let C0 := Finset.univ \ W
    let VM := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
    let G := colorSubgraph c C0
    let u := C0.card
    let d := u * t
    let Good := Finset.univ.filter fun q : Fin 4 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 4, q i ∉ VM) ∧
      (∀ a b : Fin 4, a ≠ b → s(a, b) ≠ s(2, 3) → G.Adj (q a) (q b)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ ≠ b₁ → a₂ ≠ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    Good.card ≤ s * (n * t * d ^ 2) + s * 5 * (16 * t * d ^ 2 + 25 * n * t ^ 2 * d) := by
  intro W C0 VM G u d Good
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i)
  have hK4_edges : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hcardB : ∀ i : Fin s, (B i).card = 6 := fun i => by
    rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK4_edges]
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hu_le : u ≤ m := by
    have := (C0.card_le_univ); simpa [Fintype.card_fin] using this
  have hgood_emb : ∀ (q : Fin 4 → Fin n), q ∈ Good →
      (∀ i : Fin s, Disjoint (Finset.univ.image q) (Finset.univ.image (f i))) ∧
      edgeColorSet c (⊤ : SimpleGraph (Fin 4)) q ⊆ insert (c.color (q 2) (q 3)) C0 := by
    intro q hq
    rcases (Finset.mem_filter.mp hq).2 with ⟨_, hnoVM, hadj, _⟩
    refine ⟨fun i => ?_, fun col hcol => ?_⟩
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
      exact hnoVM j (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
    · rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
      refine Sym2.ind (fun a b hab => ?_) e he
      have hne : a ≠ b := by simpa [SimpleGraph.top_adj] using SimpleGraph.mem_edgeFinset.mp hab
      by_cases hs : s(a, b) = s(2, 3)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Finset.mem_insert_self _ _
        · change c.color (q 3) (q 2) ∈ _; rw [c.symm]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hadj a b hne hs).2
  have hclose_in_W : ∀ q ∈ Good, c.color (q 2) (q 3) ∈ W := by
    intro q hq; by_contra hnotW
    have hcC0 : c.color (q 2) (q 3) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    rcases (Finset.mem_filter.mp hq).2 with ⟨hinj, _, _, hrainq⟩
    exact not_disjoint_copy_in_C0 c (⊤ : SimpleGraph (Fin 4)) f hrain hdisjV hdisjC hmax
      ⟨q, hinj⟩ hrainq (hgood_emb q hq).1
      ((hgood_emb q hq).2.trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun q => c.color (q 2) (q 3) = a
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
      Finset.card_le_card_of_injOn (fun q => ⟨(q 2, q 3), (q 0, q 1)⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqG, hcol⟩
          rcases (Finset.mem_filter.mp hqG).2 with ⟨hinj, _, hadj, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              fun h => absurd (hinj h) (by decide), hcol⟩,
            Finset.mem_product.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj 2 0 (by decide) (by decide)),
              (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj 2 1 (by decide) (by decide))⟩⟩)
        (fun q₁ _ q₂ _ heq => by
          rcases Sigma.mk.inj heq with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i; fin_cases i
          · exact congrArg Prod.fst h2
          · exact congrArg Prod.snd h2
          · exact congrArg Prod.fst h1
          · exact congrArg Prod.snd h1)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
    calc ∑ p ∈ edgeA, (G.neighborFinset p.1 ×ˢ G.neighborFinset p.1).card
        = ∑ _p ∈ edgeA, d ^ 2 := Finset.sum_congr rfl fun _ _ => by rw [Finset.card_product, hreg, sq]
      _ = n * t * d ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hE]
  let H_thresh : ℕ := 16 * t * d ^ 2 + 25 * n * t ^ 2 * d
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨q₁, hq1⟩
    rcases Finset.mem_filter.mp hq1 with ⟨hq1G, hq1_col⟩
    let V1 : Finset (Fin n) := Finset.univ.image q₁
    let C1 : Finset (Fin m) := k4DiamEdges.image fun e => c.color (q₁ e.1) (q₁ e.2)
    have hcardV1 : V1.card ≤ 4 := Finset.card_image_le.trans (by simp)
    have hcardC1 : C1.card ≤ 5 := Finset.card_image_le.trans (by rw [k4DiamEdges_card])
    let BadV := V1.biUnion fun z => Finset.univ.biUnion fun j : Fin 4 => (GoodA a₂).filter fun q => q j = z
    have hBadV_le : BadV.card ≤ 16 * t * d ^ 2 := by
      have hcell : ∀ (z : Fin n) (j : Fin 4), ((GoodA a₂).filter fun q => q j = z).card ≤ t * d ^ 2 := by
        intro z j
        have hcol23 : ∀ q ∈ (GoodA a₂).filter fun q => q j = z,
            q 3 ≠ q 2 ∧ c.color (q 2) (q 3) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide),
           (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        have hcol32 : ∀ q ∈ (GoodA a₂).filter fun q => q j = z,
            q 2 ≠ q 3 ∧ c.color (q 3) (q 2) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide),
           by rw [c.symm]; exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        fin_cases j
        · exact card_fin4_fixed_v_col_le c G hreg _ 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
            z a₂ 0 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 0 1 (by decide) (by decide))
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 0 2 (by decide) (by decide)) hcol23
        · exact card_fin4_fixed_v_col_le c G hreg _ 1 0 2 3 (by decide) (by decide) (by decide) (by decide)
            z a₂ 1 2 (Or.inl rfl) (Or.inr (Or.inr rfl)) (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 1 0 (by decide) (by decide))
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 1 2 (by decide) (by decide)) hcol23
        · exact card_fin4_fixed_v_col_le c G hreg _ 2 0 1 3 (by decide) (by decide) (by decide) (by decide)
            z a₂ 2 2 (Or.inl rfl) (Or.inl rfl) (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 0 (by decide) (by decide))
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 1 (by decide) (by decide)) hcol23
        · exact card_fin4_fixed_v_col_le c G hreg _ 3 0 1 2 (by decide) (by decide) (by decide) (by decide)
            z a₂ 3 3 (Or.inl rfl) (Or.inl rfl) (fun q hq => (Finset.mem_filter.mp hq).2)
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 3 0 (by decide) (by decide))
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 3 1 (by decide) (by decide)) hcol32
      calc BadV.card ≤ ∑ z ∈ V1, ∑ j : Fin 4, t * d ^ 2 :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z j))
        _ = V1.card * (4 * (t * d ^ 2)) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ 4 * (4 * (t * d ^ 2)) := Nat.mul_le_mul_right _ hcardV1
        _ = 16 * t * d ^ 2 := by ring
    let BadC := C1.biUnion fun col => k4DiamEdges.biUnion fun e =>
      (GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col
    have hBadC_le : BadC.card ≤ 25 * n * t ^ 2 * d := by
      have hcell : ∀ (col : Fin m) (e : Fin 4 × Fin 4), e ∈ k4DiamEdges →
          ((GoodA a₂).filter fun q => c.color (q e.1) (q e.2) = col).card ≤ n * t ^ 2 * d := by
        intro col ⟨ea, eb⟩ he
        have hfix : ∀ q ∈ (GoodA a₂).filter fun q => c.color (q ea) (q eb) = col,
            q 2 ≠ q 3 ∧ c.color (q 2) (q 3) = a₂ := fun q hq =>
          ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide),
           (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2⟩
        have hrc : (ea, eb) = (0,1) ∨ (ea, eb) = (0,2) ∨ (ea, eb) = (0,3) ∨
            (ea, eb) = (1,2) ∨ (ea, eb) = (1,3) := by simpa [k4DiamEdges] using he
        rcases hrc with h|h|h|h|h <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩
        · exact card_fin4_fixed_edge_col_le c G hreg _ 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
            a₂ col 2 0 (Or.inl rfl) (Or.inr (Or.inr rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 0 (by decide) (by decide))
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 2 3 1 0 (by decide) (by decide) (by decide) (by decide)
            a₂ col 2 2 (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 1 (by decide) (by decide))
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 2 3 1 0 (by decide) (by decide) (by decide) (by decide)
            a₂ col 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 1 (by decide) (by decide))
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
            a₂ col 2 2 (Or.inl rfl) (Or.inl rfl) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 0 (by decide) (by decide))
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
        · exact card_fin4_fixed_edge_col_le c G hreg _ 2 3 0 1 (by decide) (by decide) (by decide) (by decide)
            a₂ col 2 3 (Or.inl rfl) (Or.inr (Or.inl rfl)) hfix
            (fun q hq => (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.2.2.1 2 0 (by decide) (by decide))
            (fun q hq => ⟨fun h => absurd ((Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).2.1 h) (by decide), by rw [c.symm]; exact (Finset.mem_filter.mp hq).2⟩)
      calc BadC.card ≤ ∑ col ∈ C1, ∑ e ∈ k4DiamEdges, n * t ^ 2 * d :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e he => hcell col e he))
        _ = C1.card * (5 * (n * t ^ 2 * d)) := by simp [Finset.sum_const, smul_eq_mul, k4DiamEdges_card]
        _ ≤ 5 * (5 * (n * t ^ 2 * d)) := Nat.mul_le_mul_right _ hcardC1
        _ = 25 * n * t ^ 2 * d := by ring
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
    have hdisjC12 : Disjoint (edgeColorSet c (⊤ : SimpleGraph (Fin 4)) g₁)
        (edgeColorSet c (⊤ : SimpleGraph (Fin 4)) g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · rcases k4_mem_diam c W C0 q₁ a₁ col hq1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) rfl h1C0 hc1 with ⟨e1, he1, hc_e1⟩
          rcases k4_mem_diam c W C0 q₂ a₂ col hq2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) rfl h2C0 hc2 with ⟨e2, he2, hc_e2⟩
          apply hq2_not; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨col, Finset.mem_image.mpr ⟨e1, he1, hc_e1⟩,
            Finset.mem_biUnion.mpr ⟨e2, he2, Finset.mem_filter.mpr ⟨hq2, hc_e2⟩⟩⟩
    exact not_two_disjoint_completions_in_same_block c (⊤ : SimpleGraph (Fin 4)) f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ hrain1 hrain2 hdisjV12
      (hgood_emb q₁ hq1G).1 (hgood_emb q₂ hq2G).1 hC1_sub hC2_sub hdisjC12
  have hTM : H_thresh ≤ n * t * d ^ 2 := by
    have hre1 : 16 * t * d ^ 2 + 25 * n * t ^ 2 * d = (16 * u + 25 * n) * (u * t ^ 3) := by
      rw [show d = u * t from rfl]; ring
    have hre2 : n * t * d ^ 2 = (n * u) * (u * t ^ 3) := by
      rw [show d = u * t from rfl]; ring
    dsimp [H_thresh]; rw [hre1, hre2]
    apply Nat.mul_le_mul_right
    have ht16 : 16 ≤ t := by nlinarith
    have h16 : 16 * u ≤ n := by nlinarith
    nlinarith
  rw [← hsum_H]
  exact sum_completions_le_of_no_two_heavy B hcardB hdisjC H (n * t * d ^ 2) H_thresh
    (fun _ a _ => hH_cap a) hno2 hTM

private lemma rK4_good_lower_bound {n m t s : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (VM : Finset (Fin n)) (hcardVM : VM.card ≤ s * 4) :
    let G := colorSubgraph c C0
    let d := C0.card * t
    let Diamond := Finset.univ.filter fun p : (Fin n × Fin n) × (Fin n × Fin n) =>
      G.Adj p.1.1 p.1.2 ∧ G.Adj p.1.1 p.2.1 ∧ G.Adj p.1.1 p.2.2 ∧
      G.Adj p.1.2 p.2.1 ∧ G.Adj p.1.2 p.2.2
    let Good := Finset.univ.filter fun q : Fin 4 → Fin n =>
      Function.Injective q ∧ (∀ i : Fin 4, q i ∉ VM) ∧
      (∀ a b : Fin 4, a ≠ b → s(a, b) ≠ s(2, 3) → G.Adj (q a) (q b)) ∧
      (∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ ≠ b₁ → a₂ ≠ b₂ →
        c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂))
    Diamond.card ≤ Good.card + n * d ^ 2 + 16 * s * n ^ 3 + 15 * (n * t * d ^ 2) := by
  intro G d Diamond Good
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  let DiamF := Finset.univ.filter fun q : Fin 4 → Fin n =>
    G.Adj (q 0) (q 1) ∧ G.Adj (q 0) (q 2) ∧ G.Adj (q 0) (q 3) ∧ G.Adj (q 1) (q 2) ∧ G.Adj (q 1) (q 3)
  have hDiamF_eq : DiamF.card = Diamond.card :=
    Finset.card_bij (fun q _ => ((q 0, q 1), (q 2, q 3)))
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h1, h2, h3, h4, h5⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5⟩)
      (fun q₁ _ q₂ _ h => funext fun i => by
        fin_cases i
        · exact congrArg (fun x => x.1.1) h
        · exact congrArg (fun x => x.1.2) h
        · exact congrArg (fun x => x.2.1) h
        · exact congrArg (fun x => x.2.2) h)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨h1, h2, h3, h4, h5⟩
        exact ⟨![p.1.1, p.1.2, p.2.1, p.2.2],
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3, h4, h5⟩, rfl⟩)
  have hadj_of_d : ∀ q ∈ DiamF, ∀ u v : Fin 4, u ≠ v → s(u, v) ≠ s(2, 3) → G.Adj (q u) (q v) := by
    intro q hq u v huv hs
    rcases (Finset.mem_filter.mp hq).2 with ⟨h01, h02, h03, h12, h13⟩
    fin_cases u <;> fin_cases v <;> first
      | exact (huv rfl).elim | exact (hs rfl).elim | exact (hs Sym2.eq_swap).elim
      | assumption | exact G.symm.symm _ _ (by assumption)
  have hinj_of_d : ∀ q ∈ DiamF, q 2 ≠ q 3 → Function.Injective q := by
    intro q hq h23 u v huv; by_contra hne
    by_cases hs : s(u, v) = s(2, 3)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h23 huv
      · exact h23 huv.symm
    · exact G.ne_of_adj (hadj_of_d q hq u v hne hs) huv
  let B_ni := DiamF.filter fun q => q 2 = q 3
  have hBni_le : B_ni.card ≤ n * d ^ 2 := by
    let S := Finset.univ.sigma fun x0 : Fin n => G.neighborFinset x0 ×ˢ G.neighborFinset x0
    have hle : B_ni.card ≤ S.card :=
      Finset.card_le_card_of_injOn (fun q => ⟨q 0, (q 1, q 2)⟩)
        (fun q hq => by
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 with ⟨h01, h02, _, _, _⟩
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr
            ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h01,
             (SimpleGraph.mem_neighborFinset _ _ _).mpr h02⟩⟩)
        (fun q₁ h₁ q₂ h₂ heq => by
          have h23_1 : q₁ 2 = q₁ 3 := (Finset.mem_filter.mp h₁).2
          have h23_2 : q₂ 2 = q₂ 3 := (Finset.mem_filter.mp h₂).2
          rcases Sigma.mk.inj heq with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i; fin_cases i
          · exact h1
          · exact congrArg Prod.fst h2
          · exact congrArg Prod.snd h2
          · exact h23_1.symm.trans ((congrArg Prod.snd h2).trans h23_2))
    refine hle.trans ?_
    change S.card ≤ n * d ^ 2; dsimp [S]; rw [Finset.card_sigma]
    simp [Finset.card_product, hreg, Finset.sum_const, smul_eq_mul, sq]
  let B_vm := Finset.univ.filter fun q : Fin 4 → Fin n => ∃ j : Fin 4, q j ∈ VM
  have hBvm_le : B_vm.card ≤ 16 * s * n ^ 3 := by
    have h1 := card_hits_VM_le (n := n) (v := 4) VM (by decide)
    calc B_vm.card ≤ 4 * VM.card * n ^ 3 := by simpa using h1
      _ ≤ 4 * (s * 4) * n ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcardVM)
      _ = 16 * s * n ^ 3 := by ring
  let P_dc := k4AllEdges.powersetCard 2
  let B_dc := P_dc.biUnion fun S => DiamF.filter fun q =>
    q 2 ≠ q 3 ∧ ∃ e₁ ∈ S, ∃ e₂ ∈ S, e₁ ≠ e₂ ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)
  have hBdc_le : B_dc.card ≤ 15 * (n * t * d ^ 2) := by
    have hpair : ∀ e₁ ∈ k4AllEdges, ∀ e₂ ∈ k4AllEdges, e₁ ≠ e₂ →
        (DiamF.filter fun q => q 2 ≠ q 3 ∧ c.color (q e₁.1) (q e₁.2) = c.color (q e₂.1) (q e₂.2)).card ≤
        n * t * d ^ 2 := by
      intro ⟨a, b⟩ h1 ⟨p, q'⟩ h2 hne
      have hpq : p ≠ q' := k4AllEdges_ne (p, q') h2
      have hsne : s(a, b) ≠ s(p, q') := k4AllEdges_sym2_ne (a, b) h1 (p, q') h2 hne
      have hex_y : ∃ (x0 x1 y0 y1 : Fin 4),
          s(x0, x1) = s(a, b) ∧ s(y0, y1) = s(p, q') ∧ y1 ≠ x0 ∧ y1 ≠ x1 ∧ y1 ≠ y0 := by
        by_cases hpa : p = a
        · exact ⟨a, b, a, q', rfl, by rw [hpa], by rw [← hpa]; exact hpq.symm, fun h => hsne (by rw [hpa, h]), by rw [← hpa]; exact hpq.symm⟩
        · by_cases hpb : p = b
          · exact ⟨a, b, b, q', rfl, by rw [hpb], fun h => hsne (by rw [hpb, h, Sym2.eq_swap]), by rw [← hpb]; exact hpq.symm, by rw [← hpb]; exact hpq.symm⟩
          · by_cases hqa : q' = a
            · exact ⟨a, b, a, p, rfl, by rw [hqa, Sym2.eq_swap], hpa, hpb, by rw [← hqa]; exact hpq⟩
            · by_cases hqb : q' = b
              · exact ⟨a, b, b, p, rfl, by rw [hqb, Sym2.eq_swap], hpa, hpb, by rw [← hqb]; exact hpq⟩
              · exact ⟨a, b, p, q', rfl, rfl, hqa, hqb, hpq.symm⟩
      rcases hex_y with ⟨x0, x1, y0, y1, hs1, hs2, hx0, hx1, hy0⟩
      rcases k4_fin4_tree_order y1 with ⟨i0, i1, i2, h01, h02, h12, huniq, hs01, hs02⟩
      exact card_fin4_tree_colmatch_le c G hreg _ i0 i1 i2 y1 h01 h02 h12 huniq
        i0 x0 x1 y0 (Or.inl rfl) hx0.symm hx1.symm hy0.symm
        (fun q hq => let hqD := (Finset.mem_filter.mp hq).1
          ⟨hadj_of_d q hqD i0 i1 h01 hs01, hadj_of_d q hqD i0 i2 h02 hs02⟩)
        (fun q hq => by
          rcases Finset.mem_filter.mp hq with ⟨hqD, h23, hc⟩
          refine ⟨fun h => hy0 (hinj_of_d q hqD h23 h), ?_⟩
          have c1 : c.color (q x0) (q x1) = c.color (q a) (q b) := by
            rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
          have c2 : c.color (q y0) (q y1) = c.color (q p) (q q') := by
            rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
          rw [c1, c2]; exact hc.symm)
    calc B_dc.card ≤ ∑ S ∈ P_dc, n * t * d ^ 2 := Finset.card_biUnion_le.trans (Finset.sum_le_sum fun S hS => by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨e1, e2, he_ne, rfl⟩
            have hSsub := (Finset.mem_powersetCard.mp hS).1
            refine (Finset.card_le_card fun q hq => ?_).trans (hpair e1 (hSsub (by simp)) e2 (hSsub (by simp)) he_ne)
            rcases Finset.mem_filter.mp hq with ⟨hqD, h23, a, ha, b, hb, hab, hcol⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact (hab rfl).elim
            · exact Finset.mem_filter.mpr ⟨hqD, h23, hcol⟩
            · exact Finset.mem_filter.mpr ⟨hqD, h23, hcol.symm⟩
            · exact (hab rfl).elim)
      _ = 15 * (n * t * d ^ 2) := by
            rw [Finset.sum_const, smul_eq_mul, show P_dc.card = 15 from k4AllEdges_powerset2_card]
  have hcov : DiamF ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro q hqD
    by_cases h23 : q 2 = q 3
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hqD, h23⟩))
    · have hinj := hinj_of_d q hqD h23
      by_cases hvm : ∀ j : Fin 4, q j ∉ VM
      · by_cases hrainq : ∀ a₁ b₁ a₂ b₂ : Fin 4, a₁ ≠ b₁ → a₂ ≠ b₂ →
            c.color (q a₁) (q b₁) = c.color (q a₂) (q b₂) → s(a₁, b₁) = s(a₂, b₂)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hvm, hadj_of_d q hqD, hrainq⟩)
        · push Not at hrainq
          rcases hrainq with ⟨a1, b1, a2, b2, h1ne, h2ne, hcc, hsne⟩
          rcases k4AllEdges_canon a1 b1 h1ne with ⟨e1, he1, hs1⟩
          rcases k4AllEdges_canon a2 b2 h2ne with ⟨e2, he2, hs2⟩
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
            Finset.mem_filter.mpr ⟨hqD, h23, e1, by simp, e2, by simp, hene, hc12⟩⟩
      · push Not at hvm; rcases hvm with ⟨j, hj⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, j, hj⟩)))
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [hDiamF_eq] at hcard; omega

private lemma rK4_arith_lt {n m t s u : ℕ}
    (hn : n = m * t + 1) (hm52 : 52 ≤ m) (hsu : s ≤ m) (hum : u ≤ m)
    (h2u_gt : m < 2 * u) (ht : 32 * m ^ 2 ≤ t)
    (hmarg : u * (s + 17) + 125 * s < (2 * u - m) ^ 2) :
    let d := u * t
    let H_thresh := 16 * t * d ^ 2 + 25 * n * t ^ 2 * d
    (n * d) * (s * (n * t * d ^ 2) + s * 5 * H_thresh + n * d ^ 2 +
      16 * s * n ^ 3 + 15 * (n * t * d ^ 2)) <
    (n * d * (2 * d - n)) ^ 2 := by
  intro d H_thresh
  have hm_pos : 1 ≤ m := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by nlinarith
  have hn_pos : 1 ≤ n := by omega
  have hR : ((n : ℝ) * d) * (s * (n * t * d ^ 2) + s * 5 * (H_thresh : ℝ) + n * d ^ 2 +
      16 * s * n ^ 3 + 15 * (n * t * d ^ 2)) < ((n : ℝ) * d * (2 * d - n : ℕ)) ^ 2 := by
    have hd_r : (d : ℝ) = (u : ℝ) * (t : ℝ) := by exact_mod_cast (rfl : d = u * t)
    have hnt : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have ht_ge : (32 : ℝ) * (m : ℝ) ^ 2 ≤ (t : ℝ) := by exact_mod_cast ht
    have hsu_r : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsu
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
    have hu1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_pos
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have h2d_sub : ((2 * u - m : ℕ) : ℝ) = 2 * (u : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    have h2d_lb : (2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) - 1 ≤ ((2 * d - n : ℕ) : ℝ) := by
      have hnat : (2 * u - m) * t ≤ 2 * d - n + 1 := by
        have hsub : (2 * u - m) * t + m * t = 2 * d := by
          rw [← add_mul, Nat.sub_add_cancel (by omega : m ≤ 2 * u)]; dsimp [d]; ring
        omega
      have hc : (((2 * u - m : ℕ) * t : ℕ) : ℝ) ≤ ((2 * d - n : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
      rw [Nat.cast_mul, h2d_sub] at hc; linarith
    have hLHS_r : ((u * (s + 17) + 125 * s : ℕ) : ℝ) + 1 ≤ (((2 * u - m) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hmarg
    push_cast [Nat.cast_sub (by omega : m ≤ 2 * u)] at hLHS_r
    have hdiv_pos : (0 : ℝ) < (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 := by positivity
    have hstep1 : ((n : ℝ) * d) * (s * (n * t * d ^ 2) + s * 5 * (H_thresh : ℝ) + n * d ^ 2 +
        16 * s * n ^ 3 + 15 * (n * t * d ^ 2)) =
        (((u : ℝ) * ((s : ℝ) + 15) + 125 * (s : ℝ)) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) +
         80 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 +
         (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 +
         16 * (s : ℝ) * (n : ℝ) ^ 4 * (u : ℝ) * (t : ℝ)) := by
      dsimp [H_thresh]; push_cast; rw [hd_r]; ring
    have hB1 : 80 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 ≤
        (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 2 := by
      have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 5 ≤ m by omega)
      have h160 : 160 * (s : ℝ) ≤ (n : ℝ) := by
        have h1 : 160 * (m : ℝ) ≤ 32 * (m : ℝ) ^ 2 * (m : ℝ) := by
          calc 160 * (m : ℝ) ≤ (32 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 32 * (m : ℝ) ^ 2 := by ring
            _ ≤ 32 * (m : ℝ) ^ 2 * (m : ℝ) := le_mul_of_one_le_right (by positivity) hm1
        have h2 : 32 * (m : ℝ) ^ 2 * (m : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
          calc 32 * (m : ℝ) ^ 2 * (m : ℝ) = (m : ℝ) * (32 * (m : ℝ) ^ 2) := by ring
            _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge (by positivity)
        linarith [mul_le_mul_of_nonneg_left hsu_r (by norm_num : (0 : ℝ) ≤ 160)]
      have hfac_nn : (0 : ℝ) ≤ (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 / 2 := by positivity
      calc 80 * (s : ℝ) * (n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4
          = (160 * (s : ℝ)) * ((n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 / 2) := by ring
        _ ≤ (n : ℝ) * ((n : ℝ) * (u : ℝ) ^ 3 * (t : ℝ) ^ 4 / 2) := mul_le_mul_of_nonneg_right h160 hfac_nn
        _ = (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 2 := by ring
    have hB2 : (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 ≤
        (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 4 := by
      have ht4 : (4 : ℝ) ≤ (t : ℝ) := by
        calc (4 : ℝ) ≤ 32 * 1 ^ 2 := by norm_num
          _ ≤ 32 * (m : ℝ) ^ 2 := by nlinarith
          _ ≤ (t : ℝ) := ht_ge
      have hfac_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4 := by positivity
      calc (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3
          = 4 * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4) := by ring
        _ ≤ (t : ℝ) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4) := mul_le_mul_of_nonneg_right ht4 hfac_nn
        _ = (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 4 := by ring
    have hB3 : 16 * (s : ℝ) * (n : ℝ) ^ 4 * (u : ℝ) * (t : ℝ) ≤
        (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 4 := by
      have hnm : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
        have : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by nlinarith
        linarith
      have hmu : (m : ℝ) < 2 * (u : ℝ) := by exact_mod_cast h2u_gt
      have hn2 : (n : ℝ) ^ 2 ≤ 16 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
        have h1 : (n : ℝ) ≤ 4 * (u : ℝ) * (t : ℝ) := by
          linarith [mul_le_mul_of_nonneg_right hmu.le (by positivity : (0 : ℝ) ≤ 2 * (t : ℝ))]
        calc (n : ℝ) ^ 2 ≤ (4 * (u : ℝ) * (t : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
          _ = 16 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2 := by ring
      have h1024 : 1024 * (s : ℝ) ≤ (t : ℝ) := by
        have hm52_r : (52 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm52
        calc 1024 * (s : ℝ) ≤ 1024 * (m : ℝ) := mul_le_mul_of_nonneg_left hsu_r (by norm_num)
          _ = (32 * 32) * (m : ℝ) := by ring
          _ ≤ (32 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 32 * (m : ℝ) ^ 2 := by ring
          _ ≤ (t : ℝ) := ht_ge
      have hfac_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4 := by positivity
      calc 16 * (s : ℝ) * (n : ℝ) ^ 4 * (u : ℝ) * (t : ℝ)
          = (16 * (s : ℝ) * (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 * (u : ℝ) * (t : ℝ)) := by ring
        _ ≤ (16 * (s : ℝ) * (16 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2)) * ((n : ℝ) ^ 2 * (u : ℝ) * (t : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 (by positivity)) (by positivity)
        _ = (1024 * (s : ℝ)) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4) := by ring
        _ ≤ (t : ℝ) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 3 * (t : ℝ) ^ 3 / 4) := mul_le_mul_of_nonneg_right h1024 hfac_nn
        _ = (u : ℝ) * (n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4 / 4 := by ring
    have hLHS_ub : ((n : ℝ) * d) * (s * (n * t * d ^ 2) + s * 5 * (H_thresh : ℝ) + n * d ^ 2 +
        16 * s * n ^ 3 + 15 * (n * t * d ^ 2)) ≤
        ((u : ℝ) * ((s : ℝ) + 16) + 125 * (s : ℝ)) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) := by
      rw [hstep1]; linarith
    have h2d_sq : ((2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1) * (t : ℝ) ^ 2 ≤ ((2 * d - n : ℕ) : ℝ) ^ 2 := by
      have hgap : (1 : ℝ) ≤ 2 * (u : ℝ) - (m : ℝ) := by
        have hc : (1 : ℝ) ≤ ((2 * u - m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * u - m by omega)
        rwa [h2d_sub] at hc
      have h1 : (0 : ℝ) ≤ (2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) := by
          calc (1 : ℝ) = 1 * 1 := by norm_num
            _ ≤ (2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) := mul_le_mul hgap ht1 (by norm_num) (by linarith)
        linarith
      have h2 := pow_le_pow_left₀ h1 h2d_lb 2
      have hum_r : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hum
      have h3 : (2 * (2 * (u : ℝ) - (m : ℝ))) * (t : ℝ) ≤ (t : ℝ) ^ 2 + 1 := by
        have hsub_u : 2 * (u : ℝ) - (m : ℝ) ≤ (m : ℝ) := by linarith
        have h2m : 2 * (m : ℝ) ≤ 32 * (m : ℝ) ^ 2 := by
          calc 2 * (m : ℝ) ≤ (32 * (m : ℝ)) * (m : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 32 * (m : ℝ) ^ 2 := by ring
        calc (2 * (2 * (u : ℝ) - (m : ℝ))) * (t : ℝ)
            ≤ (2 * (m : ℝ)) * (t : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ ≤ (32 * (m : ℝ) ^ 2) * (t : ℝ) := mul_le_mul_of_nonneg_right h2m (by positivity)
          _ ≤ (t : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_right ht_ge (by positivity)
          _ = (t : ℝ) ^ 2 := by ring
          _ ≤ (t : ℝ) ^ 2 + 1 := le_add_of_nonneg_right (by norm_num)
      have hexp : ((2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) - 1) ^ 2 =
          (2 * (u : ℝ) - (m : ℝ)) ^ 2 * (t : ℝ) ^ 2 - (2 * (2 * (u : ℝ) - (m : ℝ))) * (t : ℝ) + 1 := by ring
      have h4 : ((2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1) * (t : ℝ) ^ 2 ≤ ((2 * (u : ℝ) - (m : ℝ)) * (t : ℝ) - 1) ^ 2 := by
        linarith
      exact h4.trans h2
    have hRHS_lb : ((2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4) ≤
        ((n : ℝ) * d * (2 * d - n : ℕ)) ^ 2 := by
      have hstepR : ((n : ℝ) * d * (2 * d - n : ℕ)) ^ 2 =
          ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) * ((2 * d - n : ℕ) : ℝ) ^ 2 := by rw [hd_r]; ring
      rw [hstepR]
      calc ((2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1) * ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 4)
          = ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) * (((2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1) * (t : ℝ) ^ 2) := by ring
        _ ≤ ((n : ℝ) ^ 2 * (u : ℝ) ^ 2 * (t : ℝ) ^ 2) * ((2 * d - n : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h2d_sq (by positivity)
    have hstrict : (u : ℝ) * ((s : ℝ) + 16) + 125 * (s : ℝ) < (2 * (u : ℝ) - (m : ℝ)) ^ 2 - 1 := by
      have : (u : ℝ) * ((s : ℝ) + 17) = (u : ℝ) * ((s : ℝ) + 16) + (u : ℝ) := by ring
      linarith
    exact lt_of_le_of_lt hLHS_ub (lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hdiv_pos) hRHS_lb)
  exact_mod_cast hR

/-- **Generic `1`-Color-in-`W` Completion Helper for `r K₄`.**
If `s < r` and `u * (s + 17) + 125 * s < (2 * u - m)^2` (where `u = m - 6 * s`, `m < 2 * u`),
then every balanced `m`-coloring of `K_{mt+1}` with `m ≥ 52` and `t ≥ 32 * m^2` contains a rainbow `r K₄`! -/
theorem hasRainbow_r_K4_of_margin {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hm : 6 * r ≤ m) (hm52 : 52 ≤ m)
    (ht : 32 * m ^ 2 ≤ t)
    (hmargin : ∀ s < r,
      let u := m - 6 * s
      m < 2 * u ∧ u * (s + 17) + 125 * s < (2 * u - m) ^ 2) :
    HasRainbow c (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) := by
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c (⊤ : SimpleGraph (Fin 4)) r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c _ h)
  rcases exists_maximal_disjointCopies c (⊤ : SimpleGraph (Fin 4)) hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let W : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i)
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  have hK4_edges : (⊤ : SimpleGraph (Fin 4)).edgeFinset.card = 6 := by decide
  have hcardW : W.card = s * 6 := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (edgeColorSet c (⊤ : SimpleGraph (Fin 4)) (f i)).card
        = ∑ _i : Fin s, 6 := Finset.sum_congr rfl fun i _ => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), hK4_edges]
      _ = s * 6 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardVM : VM.card ≤ s * 4 :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, 4 := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * 4 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set u := C0.card
  have hu_eq : u = m - 6 * s := by
    have h : u + W.card = m := by
      simpa [u, C0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    omega
  have ⟨h2u_gt, hmarg⟩ := hmargin s hs_lt
  rw [← hu_eq] at h2u_gt hmarg
  have hm_pos : 1 ≤ m := by omega
  have hu26 : 26 ≤ u := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by nlinarith
  let G := colorSubgraph c C0
  let d := u * t
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  have hUB := rK4_good_upper_bound c hn ht f hrain hdisjV hdisjC hmax hu26 hm_pos
  have hLB := rK4_good_lower_bound c C0 VM hcardVM
  have hDiam_lb := card_hom_diamond_regular_ge G hreg
  set H_thresh : ℕ := 16 * t * d ^ 2 + 25 * n * t ^ 2 * d
  have htot : (n * d * (2 * d - n)) ^ 2 ≤
      (n * d) * (s * (n * t * d ^ 2) + s * 5 * H_thresh + n * d ^ 2 + 16 * s * n ^ 3 + 15 * (n * t * d ^ 2)) :=
    hDiam_lb.trans (Nat.mul_le_mul_left (n * d) (by dsimp only [G, u, d, W, C0, VM, H_thresh] at hUB hLB ⊢; omega))
  have hrev_nat := rK4_arith_lt hn hm52 (show s ≤ m by omega) (show u ≤ m by omega) h2u_gt ht hmarg
  exact not_lt_of_ge htot hrev_nat

/-- **`r K₄` for ALL `r ≥ 1` at `m ≥ 16 * r + 800`** (beats Wave 12 `18r + 50` for all `r ≥ 376`). -/
theorem hasBalancedRainbowPropertyAt_r_K4_16r {r m : ℕ} (hr : 1 ≤ r) (hm : 16 * r + 800 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m := by
  refine ⟨32 * m ^ 2, fun t ht c => hasRainbow_r_K4_of_margin c rfl hr (by omega) (by omega) ht ?_⟩
  intro s hs; dsimp only; refine ⟨by omega, ?_⟩
  have hdiff : ((m - 6 * s : ℕ) : ℤ) = (m : ℤ) - 6 * (s : ℤ) := by omega
  have ha_z : ((2 * (m - 6 * s) - m : ℕ) : ℤ) = (m : ℤ) - 12 * (s : ℤ) := by omega
  suffices h : (((m - 6 * s) * (s + 17) + 125 * s : ℕ) : ℤ) < (((2 * (m - 6 * s) - m) ^ 2 : ℕ) : ℤ) by exact_mod_cast h
  push_cast; rw [hdiff, ha_z]
  have hm_z : 16 * (r : ℤ) + 800 ≤ (m : ℤ) := by exact_mod_cast hm
  have hs_z : (s : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hs0 : (0 : ℤ) ≤ (s : ℤ) := Nat.cast_nonneg s
  have hr1 : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
  nlinarith [sq_nonneg ((m : ℤ) - 16 * (r : ℤ) - 800),
             mul_nonneg (sub_nonneg.mpr hm_z) (sub_nonneg.mpr hs_z),
             mul_nonneg (sub_nonneg.mpr hm_z) hs0,
             mul_nonneg hs0 (sub_nonneg.mpr hs_z)]

/-- Direct `FormalConjectures` bridge for `r K₄` at `m ≥ 16 * r + 800`. -/
theorem fc_hasRainbow_r_K4_16r {r m : ℕ} (hr : 1 ≤ r) (hm : 16 * r + 800 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4_16r hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- **Asymptotic Slope `5/2 = 2.5 < 3` for `r K₄`:** for every integer `ε ≥ 1`,
`ε * m ≥ (15 * ε + 1) * r + 3500 * ε^2` suffices for ALL `r ≥ 1`! -/
theorem hasBalancedRainbowPropertyAt_r_K4_asymptotic_15 {ε r m : ℕ}
    (hε : 1 ≤ ε) (hr : 1 ≤ r) (hm : (15 * ε + 1) * r + 3500 * ε ^ 2 ≤ ε * m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m := by
  refine ⟨32 * m ^ 2, fun t ht c => hasRainbow_r_K4_of_margin c rfl hr (by nlinarith) (by nlinarith) ht ?_⟩
  intro s hs; dsimp only
  have hm_ge : 15 * r + 3500 * ε ≤ m := by nlinarith
  refine ⟨by omega, ?_⟩
  have hdiff : ((m - 6 * s : ℕ) : ℤ) = (m : ℤ) - 6 * (s : ℤ) := by omega
  have ha_z : ((2 * (m - 6 * s) - m : ℕ) : ℤ) = (m : ℤ) - 12 * (s : ℤ) := by omega
  suffices h : (((m - 6 * s) * (s + 17) + 125 * s : ℕ) : ℤ) < (((2 * (m - 6 * s) - m) ^ 2 : ℕ) : ℤ) by exact_mod_cast h
  push_cast; rw [hdiff, ha_z]
  have hs0 : (0 : ℤ) ≤ s := Nat.cast_nonneg s
  have hsr : (s : ℤ) ≤ (r : ℤ) - 1 := by omega
  have hε1 : (1 : ℤ) ≤ ε := by exact_mod_cast hε
  have hr1 : (1 : ℤ) ≤ r := by exact_mod_cast hr
  have hmε : (15 * (ε : ℤ) + 1) * r + 3500 * ε ^ 2 ≤ ε * m := by exact_mod_cast hm
  have hid : ((m : ℤ) - 12 * s) ^ 2 - ((m : ℤ) - 6 * s) * s = ((m : ℤ) - 15 * s) * ((m : ℤ) - 10 * s) := by ring
  have h3500 : 3500 * (ε : ℤ) ≤ (m : ℤ) - 15 * s := by nlinarith
  have hlin : (m : ℤ) - 10 * s - 17 ≥ 5 * s + 3483 := by linarith
  have hkey : ((m : ℤ) - 15 * s) * ((m : ℤ) - 10 * s) > 17 * ((m : ℤ) - 6 * s) + 125 * s := by nlinarith
  linarith

/-! ### 3. ALL Cycles `r C_k` (`k ≥ 3`, Odd AND Even — Breaking Slope `2 → 1 + 1/k`) -/

/-- Walks of length `L` in a simple graph `G` on `Fin n`. -/
def walksFin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (L : ℕ) :
    Finset (Fin (L + 1) → Fin n) :=
  Finset.univ.filter fun w => ∀ i : Fin L, G.Adj (w i.castSucc) (w i.succ)

/-- Exact count of walks of length `L` starting at a fixed vertex `z` in a `d`-regular graph. -/
lemma card_walks_start_eq {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) :
    ∀ (L : ℕ) (z : Fin n), ((walksFin G L).filter fun w => w 0 = z).card = d ^ L
  | 0, z => by
    have : ((walksFin G 0).filter fun w => w 0 = z) = {fun _ => z} := by
      ext w; simp only [walksFin, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro ⟨_, h0⟩; funext i; fin_cases i; exact h0
      · rintro rfl; exact ⟨fun i => i.elim0, rfl⟩
    rw [this]; simp
  | L + 1, z => by
    let S := ((walksFin G L).filter fun w => w 0 = z).sigma fun w => G.neighborFinset (w (Fin.last L))
    have heq : ((walksFin G (L + 1)).filter fun w => w 0 = z).card = S.card := by
      refine Finset.card_bij
        (fun w _ => ⟨fun i : Fin (L + 1) => w ⟨i.val, by omega⟩, w (Fin.last (L + 1))⟩)
        (fun w hw => by
          rcases Finset.mem_filter.mp hw with ⟨hwW, hw0⟩
          have hadj := (Finset.mem_filter.mp hwW).2
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => hadj ⟨i.val, by omega⟩⟩, hw0⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr (hadj (Fin.last L))⟩)
        (fun w₁ _ w₂ _ h => by
          rcases Sigma.mk.inj h with ⟨h1, h2⟩; replace h2 := eq_of_heq h2
          funext i
          by_cases hi : i.val < L + 1
          · exact congrFun h1 ⟨i.val, hi⟩
          · have : i = Fin.last (L + 1) := Fin.ext (by simp [Fin.last]; omega)
            rw [this]; exact h2)
        (fun ⟨w, x⟩ hx => by
          rcases Finset.mem_sigma.mp hx with ⟨hw, hxN⟩
          rcases Finset.mem_filter.mp hw with ⟨hwW, hw0⟩
          have hadj := (Finset.mem_filter.mp hwW).2
          have hxA : G.Adj (w (Fin.last L)) x := (SimpleGraph.mem_neighborFinset _ _ _).mp hxN
          let w' : Fin (L + 2) → Fin n := fun i =>
            if h : i.val < L + 1 then w ⟨i.val, h⟩ else x
          refine ⟨w', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
            by show (if h : (0 : ℕ) < L + 1 then w ⟨0, h⟩ else x) = z; rw [dif_pos (Nat.zero_lt_succ L)]; exact hw0⟩,
            Sigma.ext (funext fun i => by show (if h : i.val < L + 1 then w ⟨i.val, h⟩ else x) = w i; rw [dif_pos i.isLt])
              (heq_of_eq (by show (if h : L + 1 < L + 1 then w ⟨L + 1, h⟩ else x) = x; rw [dif_neg (lt_irrefl _)]))⟩
          by_cases h1 : i.val + 1 < L + 1
          · have h0 : i.val < L + 1 := by omega
            show G.Adj (if h : i.val < L + 1 then w ⟨i.val, h⟩ else x)
                       (if h : i.val + 1 < L + 1 then w ⟨i.val + 1, h⟩ else x)
            rw [dif_pos h0, dif_pos h1]
            exact hadj ⟨i.val, by omega⟩
          · have h0 : i.val = L := by omega
            show G.Adj (if h : i.val < L + 1 then w ⟨i.val, h⟩ else x)
                       (if h : i.val + 1 < L + 1 then w ⟨i.val + 1, h⟩ else x)
            rw [dif_pos (by omega : i.val < L + 1), dif_neg h1]
            have : (⟨i.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext h0
            rw [this]; exact hxA)
    rw [heq, Finset.card_sigma]
    have hsum : ∑ w ∈ (walksFin G L).filter fun w => w 0 = z,
        (G.neighborFinset (w (Fin.last L))).card =
        ((walksFin G L).filter fun w => w 0 = z).card * d := by
      simp [hreg, Finset.sum_const, smul_eq_mul]
    rw [hsum, card_walks_start_eq G hreg L z, pow_succ]

/-- Exact count of walks of length `L` ending at a fixed vertex `z` in a `d`-regular graph. -/
lemma card_walks_end_eq {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (L : ℕ) (z : Fin n) :
    ((walksFin G L).filter fun w => w (Fin.last L) = z).card = d ^ L := by
  have hbij : ((walksFin G L).filter fun w => w (Fin.last L) = z).card =
      ((walksFin G L).filter fun w => w 0 = z).card :=
    Finset.card_bij
      (fun w _ i => w i.rev)
      (fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hwl⟩
        have hadj := (Finset.mem_filter.mp hwW).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
          by simpa [Fin.rev_zero] using hwl⟩
        have := hadj i.rev
        have e1 : i.rev.succ = i.castSucc.rev := by apply Fin.ext; simp [Fin.rev]; omega
        have e2 : i.rev.castSucc = i.succ.rev := by apply Fin.ext; simp [Fin.rev]
        rw [e1, e2] at this
        exact G.symm.symm _ _ this)
      (fun w₁ _ w₂ _ h => funext fun i => by simpa [Fin.rev_rev] using congrFun h i.rev)
      (fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hw0⟩
        have hadj := (Finset.mem_filter.mp hwW).2
        refine ⟨fun i => w i.rev,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
            by simpa [Fin.rev_last] using hw0⟩,
          funext fun i => by simp [Fin.rev_rev]⟩
        have := hadj i.rev
        have e1 : i.rev.succ = i.castSucc.rev := by apply Fin.ext; simp [Fin.rev]; omega
        have e2 : i.rev.castSucc = i.succ.rev := by apply Fin.ext; simp [Fin.rev]
        rw [e1, e2] at this
        exact G.symm.symm _ _ this)
  rw [hbij, card_walks_start_eq G hreg L z]

/-- Exact count of all walks of length `L` in a `d`-regular graph on `n` vertices: `n * d ^ L`. -/
lemma card_walks_regular_eq {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (L : ℕ) :
    (walksFin G L).card = n * d ^ L := by
  have hpart : walksFin G L = Finset.univ.biUnion fun z : Fin n => (walksFin G L).filter fun w => w 0 = z := by
    ext w; simp
  rw [hpart, Finset.card_biUnion]
  · simp [card_walks_start_eq G hreg L, Finset.sum_const, smul_eq_mul]
  · intro z₁ _ z₂ _ hne; change Disjoint _ _
    rw [Finset.disjoint_left]; intro w h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)

/-- Walks of length `L` passing through vertex `z` at position `j` number `d ^ L`. -/
lemma card_walks_pos_eq {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (L : ℕ) (j : Fin (L + 1)) (z : Fin n) :
    ((walksFin G L).filter fun w => w j = z).card = d ^ L := by
  have hj_le : j.val ≤ L := Nat.le_of_lt_succ j.isLt
  let S1 := (walksFin G j.val).filter fun u => u (Fin.last j.val) = z
  let S2 := (walksFin G (L - j.val)).filter fun v => v 0 = z
  have hbij : ((walksFin G L).filter fun w => w j = z).card = (S1 ×ˢ S2).card := by
    refine Finset.card_bij
      (fun w _ => (fun i : Fin (j.val + 1) => w ⟨i.val, by omega⟩,
                   fun i : Fin (L - j.val + 1) => w ⟨j.val + i.val, by omega⟩))
      (fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwW, hwj⟩
        have hadj := (Finset.mem_filter.mp hwW).2
        refine Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => hadj ⟨i.val, by omega⟩⟩, hwj⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => hadj ⟨j.val + i.val, by omega⟩⟩,
            by simpa using hwj⟩⟩)
      (fun w₁ _ w₂ _ h => by
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        funext i
        by_cases hi : i.val ≤ j.val
        · exact congrFun h1 ⟨i.val, by omega⟩
        · have := congrFun h2 ⟨i.val - j.val, by omega⟩
          have e : (⟨j.val + (i.val - j.val), by omega⟩ : Fin (L + 1)) = i := Fin.ext (by dsimp; omega)
          simpa [e] using this)
      (fun ⟨u, v⟩ huv => by
        rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
        rcases Finset.mem_filter.mp hu with ⟨huW, hul⟩
        rcases Finset.mem_filter.mp hv with ⟨hvW, hv0⟩
        have huA := (Finset.mem_filter.mp huW).2
        have hvA := (Finset.mem_filter.mp hvW).2
        let w : Fin (L + 1) → Fin n := fun i =>
          if h : i.val ≤ j.val then u ⟨i.val, by omega⟩ else v ⟨i.val - j.val, by omega⟩
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩,
          by show (if h : j.val ≤ j.val then u ⟨j.val, by omega⟩ else v ⟨j.val - j.val, by omega⟩) = z
             rw [dif_pos le_rfl]; exact hul⟩,
          Prod.ext
            (funext fun i => by
              have hle : i.val ≤ j.val := Nat.le_of_lt_succ i.isLt
              show (if h : i.val ≤ j.val then u ⟨i.val, by omega⟩ else v ⟨i.val - j.val, by omega⟩) = u i
              rw [dif_pos hle])
            (funext fun i => by
              by_cases hi : i.val = 0
              · have hle : j.val + i.val ≤ j.val := by omega
                show (if h : j.val + i.val ≤ j.val then u ⟨j.val + i.val, by omega⟩ else v ⟨j.val + i.val - j.val, by omega⟩) = v i
                rw [dif_pos hle]
                have eu : (⟨j.val + i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := Fin.ext (by simp [Fin.last, hi])
                have ei : i = 0 := Fin.ext hi
                change u (Fin.last j.val) = z at hul
                rw [eu, ei, hul, ← hv0]
              · have hgt : ¬ j.val + i.val ≤ j.val := by omega
                show (if h : j.val + i.val ≤ j.val then u ⟨j.val + i.val, by omega⟩ else v ⟨j.val + i.val - j.val, by omega⟩) = v i
                rw [dif_neg hgt]
                congr 1; exact Fin.ext (by dsimp; omega))⟩
        by_cases h1 : i.val + 1 ≤ j.val
        · show G.Adj (if h : i.val ≤ j.val then u ⟨i.val, by omega⟩ else v ⟨i.val - j.val, by omega⟩)
                     (if h : i.val + 1 ≤ j.val then u ⟨i.val + 1, by omega⟩ else v ⟨i.val + 1 - j.val, by omega⟩)
          rw [dif_pos (by omega), dif_pos h1]; exact huA ⟨i.val, by omega⟩
        · by_cases h0 : i.val = j.val
          · show G.Adj (if h : i.val ≤ j.val then u ⟨i.val, by omega⟩ else v ⟨i.val - j.val, by omega⟩)
                       (if h : i.val + 1 ≤ j.val then u ⟨i.val + 1, by omega⟩ else v ⟨i.val + 1 - j.val, by omega⟩)
            rw [dif_pos (by omega), dif_neg h1]
            have eu : u ⟨i.val, by omega⟩ = z := by
              have : (⟨i.val, by omega⟩ : Fin (j.val + 1)) = Fin.last j.val := Fin.ext h0
              rw [this]; exact hul
            have hpos : 0 < L - j.val := by omega
            have ev : v ⟨i.val + 1 - j.val, by omega⟩ = v ⟨1, by omega⟩ := by
              congr 1; exact Fin.ext (by dsimp; omega)
            rw [eu, ← hv0, ev]; exact hvA ⟨0, hpos⟩
          · have hgt0 : ¬ i.val ≤ j.val := by omega
            show G.Adj (if h : i.val ≤ j.val then u ⟨i.val, by omega⟩ else v ⟨i.val - j.val, by omega⟩)
                       (if h : i.val + 1 ≤ j.val then u ⟨i.val + 1, by omega⟩ else v ⟨i.val + 1 - j.val, by omega⟩)
            rw [dif_neg hgt0, dif_neg h1]
            have hlt' : i.val - j.val < L - j.val := by omega
            have hv' := hvA ⟨i.val - j.val, hlt'⟩
            have e : (⟨i.val - j.val + 1, by omega⟩ : Fin (L - j.val + 1)) = ⟨i.val + 1 - j.val, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            simpa [e] using hv')
  rw [hbij, Finset.card_product, card_walks_end_eq G hreg j.val z, card_walks_start_eq G hreg (L - j.val) z,
      ← pow_add, show j.val + (L - j.val) = L by omega]

/-- Helper: exact edge count of `graphCycle k` for `k ≥ 3`. -/
lemma card_edgeFinset_graphCycle {k : ℕ} (hk : 3 ≤ k) :
    (graphCycle k).edgeFinset.card = k := by
  have heq : (graphCycle k).edgeFinset =
      Finset.univ.image fun i : Fin k => s(i, (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) := by
    ext e; refine Sym2.ind (fun u v => ?_) e
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [graphCycle, Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff]
    constructor
    · rintro ⟨_, h⟩
      rcases h with h | h
      · exact ⟨u, Or.inl ⟨rfl, Fin.ext h⟩⟩
      · exact ⟨v, Or.inr ⟨rfl, Fin.ext h⟩⟩
    · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · refine ⟨fun h => ?_, Or.inl rfl⟩
        have hv : i.val = (i.val + 1) % k := congrArg Fin.val h
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
      · refine ⟨fun h => ?_, Or.inr rfl⟩
        have hv : (i.val + 1) % k = i.val := congrArg Fin.val h
        by_cases hlt : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt hlt] at hv; omega
        · rw [show i.val + 1 = k by omega, Nat.mod_self] at hv; omega
  rw [heq, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    simp only [Sym2.eq_iff] at hij
    rcases hij with ⟨h, _⟩ | ⟨h1, h2⟩
    · exact h
    · exfalso
      have e1 : i.val = (j.val + 1) % k := congrArg Fin.val h1
      have e2 : (i.val + 1) % k = j.val := congrArg Fin.val h2
      by_cases hi : i.val + 1 < k <;> by_cases hj : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
      · rw [Nat.mod_eq_of_lt hi] at e2; rw [show j.val + 1 = k by omega, Nat.mod_self] at e1; omega
      · rw [show i.val + 1 = k by omega, Nat.mod_self] at e2; rw [Nat.mod_eq_of_lt hj] at e1; omega
      · rw [show i.val + 1 = k by omega, Nat.mod_self] at e2; rw [show j.val + 1 = k by omega, Nat.mod_self] at e1; omega

private lemma rCk_good_upper_bound {n m t k s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 3 ≤ k) (ht : k ^ 3 * m ≤ t)
    (f : Fin s → (Fin k ↪ Fin n))
    (hrain : ∀ i : Fin s, ∀ u₁ v₁ u₂ v₂ : Fin k, (graphCycle k).Adj u₁ v₁ →
      (graphCycle k).Adj u₂ v₂ →
      c.color (f i u₁) (f i v₁) = c.color (f i u₂) (f i v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hdisjV : ∀ i j : Fin s, i ≠ j → Disjoint (Finset.univ.image (f i)) (Finset.univ.image (f j)))
    (hdisjC : ∀ i j : Fin s, i ≠ j →
      Disjoint (edgeColorSet c (graphCycle k) (f i)) (edgeColorSet c (graphCycle k) (f j)))
    (hmax : ¬ HasDisjointRainbowCopies c (graphCycle k) (s + 1))
    (hku : k ^ 2 ≤ (Finset.univ \ (Finset.univ.biUnion fun i : Fin s =>
      edgeColorSet c (graphCycle k) (f i))).card)
    (_hk2m : k ^ 2 ≤ m) :
    let W := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (graphCycle k) (f i)
    let C0 := Finset.univ \ W
    let VM := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
    let G := colorSubgraph c C0
    let L := k - 1
    let d := C0.card * t
    let nextIdx (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let toK (w : Fin (L + 1) → Fin n) (i : Fin k) : Fin n := w ⟨i.val, by omega⟩
    let Good := Finset.univ.filter fun w : Fin (L + 1) → Fin n =>
      Function.Injective w ∧ (∀ j : Fin (L + 1), w j ∉ VM) ∧
      (∀ i : Fin L, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ e₁ e₂ : Fin k, c.color (toK w e₁) (toK w (nextIdx e₁)) =
        c.color (toK w e₂) (toK w (nextIdx e₂)) → e₁ = e₂)
    Good.card ≤ s * (n * t * d ^ (L - 1)) +
      s * L * (k ^ 2 * t * d ^ (L - 1) + L ^ 2 * n * t ^ 2 * d ^ (L - 2)) := by
  intro W C0 VM G L d nextIdx toK Good
  have hL2 : 2 ≤ L := by omega
  have hk_eq : k = L + 1 := by omega
  let B : Fin s → Finset (Fin m) := fun i => edgeColorSet c (graphCycle k) (f i)
  have hcardB : ∀ i : Fin s, (B i).card = k := fun i => by
    rw [card_edgeColorSet_eq c _ (f i) (hrain i), card_edgeFinset_graphCycle hk]
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  set u := C0.card
  have hu_le : u ≤ m := by simpa [Fintype.card_fin] using C0.card_le_univ
  have hcycle_edge_mem : ∀ (u₁ v₁ : Fin k), (graphCycle k).Adj u₁ v₁ →
      ∃ e : Fin k, s(e, nextIdx e) = s(u₁, v₁) := by
    intro u₁ v₁ ⟨_, h⟩
    rcases h with h | h
    · exact ⟨u₁, by rw [show nextIdx u₁ = v₁ from Fin.ext h]⟩
    · exact ⟨v₁, by rw [show nextIdx v₁ = u₁ from Fin.ext h, Sym2.eq_swap]⟩
  have hgood_rain : ∀ w ∈ Good,
      ∀ u₁ v₁ u₂ v₂ : Fin k, (graphCycle k).Adj u₁ v₁ → (graphCycle k).Adj u₂ v₂ →
        c.color (toK w u₁) (toK w v₁) = c.color (toK w u₂) (toK w v₂) → s(u₁, v₁) = s(u₂, v₂) := by
    intro w hw u₁ v₁ u₂ v₂ h1 h2 hc
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, _, hdist⟩
    rcases hcycle_edge_mem u₁ v₁ h1 with ⟨e₁, he1⟩
    rcases hcycle_edge_mem u₂ v₂ h2 with ⟨e₂, he2⟩
    have hc1 : c.color (toK w e₁) (toK w (nextIdx e₁)) = c.color (toK w u₁) (toK w v₁) := by
      rcases Sym2.eq_iff.mp he1 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [b, a]
      · rw [b, a, c.symm]
    have hc2 : c.color (toK w e₂) (toK w (nextIdx e₂)) = c.color (toK w u₂) (toK w v₂) := by
      rcases Sym2.eq_iff.mp he2 with ⟨a, b⟩ | ⟨a, b⟩
      · rw [b, a]
      · rw [b, a, c.symm]
    rw [← he1, ← he2, hdist e₁ e₂ (by rw [hc1, hc2]; exact hc)]
  have hgood_Csub : ∀ w ∈ Good,
      edgeColorSet c (graphCycle k) (toK w) ⊆ insert (c.color (w 0) (w (Fin.last L))) C0 := by
    intro w hw col hcol
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, _, hadj, _⟩
    rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
    refine Sym2.ind (fun u₁ v₁ huv => ?_) e he
    rcases hcycle_edge_mem u₁ v₁ (SimpleGraph.mem_edgeFinset.mp huv) with ⟨idx, hidx⟩
    have hce : c.color (toK w u₁) (toK w v₁) = c.color (toK w idx) (toK w (nextIdx idx)) := by
      rcases Sym2.eq_iff.mp hidx with ⟨a, b⟩ | ⟨a, b⟩
      · rw [← a, ← b]
      · rw [← a, ← b, c.symm]
    change c.color (toK w u₁) (toK w v₁) ∈ _
    rw [hce]
    by_cases hlt : idx.val < L
    · have h1 : nextIdx idx = ⟨idx.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
      rw [h1]; exact Finset.mem_insert_of_mem (hadj ⟨idx.val, hlt⟩).2
    · have hidx_eq : idx.val = L := by omega
      have h1 : nextIdx idx = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx, show idx.val + 1 = k by omega])
      have hi_eq : (⟨idx.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hidx_eq
      rw [h1]; change c.color (w ⟨idx.val, by omega⟩) (w 0) ∈ _
      rw [hi_eq, c.symm]; exact Finset.mem_insert_self _ _
  have hgood_disjV : ∀ w ∈ Good, ∀ i : Fin s,
      Disjoint (Finset.univ.image (toK w)) (Finset.univ.image (f i)) := by
    intro w hw i; rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases (Finset.mem_filter.mp hw).2 with ⟨_, hnoVM, _, _⟩
    rcases Finset.mem_image.mp hx1 with ⟨j, _, rfl⟩
    exact hnoVM ⟨j.val, by omega⟩ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx2⟩)
  have htoK_inj : ∀ w ∈ Good, Function.Injective (toK w) := by
    intro w hw a b hab
    have hval := congrArg Fin.val ((Finset.mem_filter.mp hw).2.1 (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hab)
    exact Fin.ext hval
  have hclose_in_W : ∀ w ∈ Good, c.color (w 0) (w (Fin.last L)) ∈ W := by
    intro w hw; by_contra hnotW
    have hcC0 : c.color (w 0) (w (Fin.last L)) ∈ C0 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnotW⟩
    exact not_disjoint_copy_in_C0 c (graphCycle k) f hrain hdisjV hdisjC hmax
      ⟨toK w, htoK_inj w hw⟩ (hgood_rain w hw) (hgood_disjV w hw)
      ((hgood_Csub w hw).trans (Finset.insert_subset hcC0 (Finset.Subset.refl C0)))
  let GoodA (a : Fin m) := Good.filter fun w => c.color (w 0) (w (Fin.last L)) = a
  let H (a : Fin m) : ℕ := (GoodA a).card
  have hsum_H : ∑ a ∈ W, H a = Good.card := by
    have hdisj : (W : Set (Fin m)).PairwiseDisjoint GoodA := by
      intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]
    congr 1; ext w; simp only [Finset.mem_biUnion, GoodA, Finset.mem_filter]
    exact ⟨fun ⟨_, _, hw, _⟩ => hw, fun hw => ⟨_, hclose_in_W w hw, hw, rfl⟩⟩
  have hH_cap : ∀ a : Fin m, H a ≤ n * t * d ^ (L - 1) := by
    intro a
    let edgeA := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a
    let S := edgeA.sigma fun p => (walksFin G (L - 1)).filter fun u => u 0 = p.1
    have hle : (GoodA a).card ≤ S.card := Finset.card_le_card_of_injOn
      (fun w => ⟨(w 0, w (Fin.last L)), fun i : Fin (L - 1 + 1) => w ⟨i.val, by omega⟩⟩)
      (fun w hw => by
        rcases Finset.mem_filter.mp hw with ⟨hwG, hcol⟩
        rcases (Finset.mem_filter.mp hwG).2 with ⟨hinj, _, hadj, _⟩
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun h => by have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega, hcol⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => hadj ⟨i.val, by omega⟩⟩, rfl⟩⟩)
      (fun w₁ _ w₂ _ heq => by
        rcases Sigma.mk.inj heq with ⟨hp, hu⟩; replace hu := eq_of_heq hu
        funext i
        by_cases hi : i.val < L
        · exact congrFun hu ⟨i.val, by omega⟩
        · have : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
          rw [this]; exact congrArg Prod.snd hp)
    refine hle.trans (le_of_eq ?_)
    dsimp [S]; rw [Finset.card_sigma]
    have hE : edgeA.card = n * t := card_ordered_edges_of_col c a
    calc ∑ p ∈ edgeA, ((walksFin G (L - 1)).filter fun u => u 0 = p.1).card
        = ∑ _p ∈ edgeA, d ^ (L - 1) := Finset.sum_congr rfl fun p _ => card_walks_start_eq G hreg (L - 1) p.1
      _ = n * t * d ^ (L - 1) := by rw [Finset.sum_const, smul_eq_mul, hE]
  let H_thresh : ℕ := k ^ 2 * t * d ^ (L - 1) + L ^ 2 * n * t ^ 2 * d ^ (L - 2)
  have hno2 : ∀ i : Fin s, ∀ a₁ ∈ B i, ∀ a₂ ∈ B i, a₁ ≠ a₂ → H_thresh < H a₁ → H a₂ ≤ H_thresh := by
    intro i₀ a₁ ha1 a₂ ha2 ha_ne hH1
    by_contra hH2; push Not at hH2
    rcases Finset.card_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) hH1) with ⟨w₁, hw1⟩
    rcases Finset.mem_filter.mp hw1 with ⟨hw1G, hw1_col⟩
    let V1 : Finset (Fin n) := Finset.univ.image w₁
    let C1 : Finset (Fin m) := (Finset.univ : Finset (Fin L)).image fun i => c.color (w₁ i.castSucc) (w₁ i.succ)
    have hcardV1 : V1.card ≤ k := Finset.card_image_le.trans (by simp [hk_eq])
    have hcardC1 : C1.card ≤ L := Finset.card_image_le.trans (by simp)
    let BadV := V1.biUnion fun z => Finset.univ.biUnion fun j : Fin (L + 1) =>
      (GoodA a₂).filter fun w => w j = z
    have hBadV_le : BadV.card ≤ k ^ 2 * t * d ^ (L - 1) := by
      have hcell : ∀ (z : Fin n) (j : Fin (L + 1)),
          ((GoodA a₂).filter fun w => w j = z).card ≤ t * d ^ (L - 1) := by
        intro z j
        by_cases hjL : j.val = L
        · let S := (Finset.univ.filter fun v : Fin n => v ≠ z ∧ c.color z v = a₂).sigma fun v =>
            (walksFin G (L - 1)).filter fun u => u 0 = v
          have hle : ((GoodA a₂).filter fun w => w j = z).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨w 0, fun i : Fin (L - 1 + 1) => w ⟨i.val, by omega⟩⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwa, hz⟩
                rcases Finset.mem_filter.mp hwa with ⟨hwG, hcol⟩
                rcases (Finset.mem_filter.mp hwG).2 with ⟨hinj, _, hadj, _⟩
                have hwl : w (Fin.last L) = z := by have : j = Fin.last L := Fin.ext hjL; rwa [← this]
                exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj (h.trans hwl.symm)); simp [Fin.last] at this; omega,
                    by rw [← hwl, c.symm]; exact hcol⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hadj ⟨i.val, by omega⟩⟩, rfl⟩⟩)
              (fun w₁ h₁ w₂ h₂ heq => by
                have hz1 : w₁ j = z := (Finset.mem_filter.mp h₁).2
                have hz2 : w₂ j = z := (Finset.mem_filter.mp h₂).2
                rcases Sigma.mk.inj heq with ⟨_, hu⟩; replace hu := eq_of_heq hu
                funext i
                by_cases hi : i.val < L
                · exact congrFun hu ⟨i.val, by omega⟩
                · have : i = j := Fin.ext (by omega); rw [this]; exact hz1.trans hz2.symm)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ v ∈ Finset.univ.filter fun v : Fin n => v ≠ z ∧ c.color z v = a₂,
                  ((walksFin G (L - 1)).filter fun u => u 0 = v).card
              = ∑ _v ∈ Finset.univ.filter fun v : Fin n => v ≠ z ∧ c.color z v = a₂, d ^ (L - 1) :=
                  Finset.sum_congr rfl fun v _ => card_walks_start_eq G hreg (L - 1) v
            _ = t * d ^ (L - 1) := by rw [Finset.sum_const, smul_eq_mul, c.deg_eq z a₂]
        · let S := ((walksFin G (L - 1)).filter fun u => u ⟨j.val, by omega⟩ = z).sigma fun u =>
            Finset.univ.filter fun v : Fin n => v ≠ u 0 ∧ c.color (u 0) v = a₂
          have hle : ((GoodA a₂).filter fun w => w j = z).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨fun i : Fin (L - 1 + 1) => w ⟨i.val, by omega⟩, w (Fin.last L)⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwa, hz⟩
                rcases Finset.mem_filter.mp hwa with ⟨hwG, hcol⟩
                rcases (Finset.mem_filter.mp hwG).2 with ⟨hinj, _, hadj, _⟩
                exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun i => hadj ⟨i.val, by omega⟩⟩, hz⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega, hcol⟩⟩)
              (fun w₁ _ w₂ _ heq => by
                rcases Sigma.mk.inj heq with ⟨hu, hv⟩; replace hv := eq_of_heq hv
                funext i
                by_cases hi : i.val < L
                · exact congrFun hu ⟨i.val, by omega⟩
                · have : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega); rw [this]; exact hv)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ u ∈ (walksFin G (L - 1)).filter fun u => u ⟨j.val, by omega⟩ = z,
                  (Finset.univ.filter fun v : Fin n => v ≠ u 0 ∧ c.color (u 0) v = a₂).card
              = ∑ _u ∈ (walksFin G (L - 1)).filter fun u => u ⟨j.val, by omega⟩ = z, t :=
                  Finset.sum_congr rfl fun u _ => c.deg_eq (u 0) a₂
            _ = d ^ (L - 1) * t := by rw [Finset.sum_const, smul_eq_mul, card_walks_pos_eq G hreg (L - 1) ⟨j.val, by omega⟩ z]
            _ = t * d ^ (L - 1) := mul_comm _ _
      calc BadV.card ≤ ∑ z ∈ V1, ∑ j : Fin (L + 1), t * d ^ (L - 1) :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell z j))
        _ = V1.card * (k * (t * d ^ (L - 1))) := by simp [Finset.sum_const, smul_eq_mul, hk_eq]
        _ ≤ k * (k * (t * d ^ (L - 1))) := Nat.mul_le_mul_right _ hcardV1
        _ = k ^ 2 * t * d ^ (L - 1) := by ring
    let BadC := C1.biUnion fun col => (Finset.univ : Finset (Fin L)).biUnion fun j =>
      (GoodA a₂).filter fun w => c.color (w j.castSucc) (w j.succ) = col
    have hBadC_le : BadC.card ≤ L ^ 2 * n * t ^ 2 * d ^ (L - 2) := by
      let edgeA2 := Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ c.color p.1 p.2 = a₂
      have hE2 : edgeA2.card = n * t := card_ordered_edges_of_col c a₂
      have hcell : ∀ (col : Fin m) (j : Fin L),
          ((GoodA a₂).filter fun w => c.color (w j.castSucc) (w j.succ) = col).card ≤
          n * t ^ 2 * d ^ (L - 2) := by
        intro col j
        by_cases hj : j.val + 1 < L
        · let S := edgeA2.sigma fun p =>
            ((walksFin G j.val).filter fun u => u 0 = p.1).sigma fun u =>
              (Finset.univ.filter fun x : Fin n => x ≠ u (Fin.last j.val) ∧
                c.color (u (Fin.last j.val)) x = col).sigma fun x =>
                (walksFin G (L - 2 - j.val)).filter fun v => v 0 = x
          have hle : ((GoodA a₂).filter fun w => c.color (w j.castSucc) (w j.succ) = col).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨(w 0, w (Fin.last L)), ⟨fun i : Fin (j.val + 1) => w ⟨i.val, by omega⟩,
                ⟨w j.succ, fun i : Fin (L - 2 - j.val + 1) => w ⟨j.val + 1 + i.val, by omega⟩⟩⟩⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwa, hce⟩
                rcases Finset.mem_filter.mp hwa with ⟨hwG, hcol⟩
                rcases (Finset.mem_filter.mp hwG).2 with ⟨hinj, _, hadj, _⟩
                exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega, hcol⟩,
                  Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun i => hadj ⟨i.val, by omega⟩⟩, rfl⟩,
                  Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj h); simp [Fin.succ] at this,
                    hce⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun i => hadj ⟨j.val + 1 + i.val, by omega⟩⟩, rfl⟩⟩⟩⟩)
              (fun w₁ _ w₂ _ heq => by
                rcases Sigma.mk.inj heq with ⟨hp, hr⟩
                rcases Sigma.mk.inj (eq_of_heq hr) with ⟨hu, hxv⟩
                rcases Sigma.mk.inj (eq_of_heq hxv) with ⟨_, hv⟩; replace hv := eq_of_heq hv
                funext i
                by_cases h1 : i.val ≤ j.val
                · exact congrFun hu ⟨i.val, by omega⟩
                · by_cases h2 : i.val < L
                  · have := congrFun hv ⟨i.val - (j.val + 1), by omega⟩
                    have e : (⟨j.val + 1 + (i.val - (j.val + 1)), by omega⟩ : Fin (L + 1)) = i := Fin.ext (by dsimp; omega)
                    simpa [e] using this
                  · have : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
                    rw [this]; exact congrArg Prod.snd hp)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ p ∈ edgeA2, (((walksFin G j.val).filter fun u => u 0 = p.1).sigma fun u =>
                  (Finset.univ.filter fun x : Fin n => x ≠ u (Fin.last j.val) ∧
                    c.color (u (Fin.last j.val)) x = col).sigma fun x =>
                    (walksFin G (L - 2 - j.val)).filter fun v => v 0 = x).card
              = ∑ _p ∈ edgeA2, d ^ j.val * (t * d ^ (L - 2 - j.val)) :=
                  Finset.sum_congr rfl fun p _ => by
                    rw [Finset.card_sigma]
                    calc ∑ u ∈ (walksFin G j.val).filter fun u => u 0 = p.1,
                            ((Finset.univ.filter fun x : Fin n => x ≠ u (Fin.last j.val) ∧
                              c.color (u (Fin.last j.val)) x = col).sigma fun x =>
                              (walksFin G (L - 2 - j.val)).filter fun v => v 0 = x).card
                        = ∑ _u ∈ (walksFin G j.val).filter fun u => u 0 = p.1, t * d ^ (L - 2 - j.val) :=
                            Finset.sum_congr rfl fun u _ => by
                              rw [Finset.card_sigma]
                              simp [card_walks_start_eq G hreg (L - 2 - j.val), c.deg_eq _ col, Finset.sum_const, smul_eq_mul]
                      _ = d ^ j.val * (t * d ^ (L - 2 - j.val)) := by
                            rw [Finset.sum_const, smul_eq_mul, card_walks_start_eq G hreg j.val p.1]
            _ = edgeA2.card * (t * d ^ (L - 2)) := by
                  rw [Finset.sum_const, smul_eq_mul]; congr 1
                  rw [← mul_assoc, mul_comm (d ^ j.val) t, mul_assoc, ← pow_add,
                    show j.val + (L - 2 - j.val) = L - 2 by omega]
            _ = n * t ^ 2 * d ^ (L - 2) := by rw [hE2]; ring
        · let S := edgeA2.sigma fun p =>
            (Finset.univ.filter fun x : Fin n => x ≠ p.2 ∧ c.color p.2 x = col) ×ˢ
              ((walksFin G (L - 2)).filter fun u => u 0 = p.1)
          have hle : ((GoodA a₂).filter fun w => c.color (w j.castSucc) (w j.succ) = col).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨(w 0, w (Fin.last L)), (w j.castSucc, fun i : Fin (L - 2 + 1) => w ⟨i.val, by omega⟩)⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwa, hce⟩
                rcases Finset.mem_filter.mp hwa with ⟨hwG, hcol⟩
                rcases (Finset.mem_filter.mp hwG).2 with ⟨hinj, _, hadj, _⟩
                have hjs : j.succ = Fin.last L := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
                rw [hjs] at hce
                exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega, hcol⟩,
                  Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun h => by have := congrArg Fin.val (hinj h); simp [Fin.castSucc, Fin.last] at this; omega,
                    by rw [c.symm]; exact hce⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hadj ⟨i.val, by omega⟩⟩, rfl⟩⟩⟩)
              (fun w₁ _ w₂ _ heq => by
                rcases Sigma.mk.inj heq with ⟨hp, hxu⟩; replace hxu := eq_of_heq hxu
                funext i
                by_cases h1 : i.val ≤ L - 2
                · exact congrFun (congrArg Prod.snd hxu) ⟨i.val, by omega⟩
                · by_cases h2 : i.val = L - 1
                  · have : i = j.castSucc := Fin.ext (by simp [Fin.castSucc]; omega)
                    rw [this]; exact congrArg Prod.fst hxu
                  · have : i = Fin.last L := Fin.ext (by simp [Fin.last]; omega)
                    rw [this]; exact congrArg Prod.snd hp)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ p ∈ edgeA2, ((Finset.univ.filter fun x : Fin n => x ≠ p.2 ∧ c.color p.2 x = col) ×ˢ
                  ((walksFin G (L - 2)).filter fun u => u 0 = p.1)).card
              = ∑ _p ∈ edgeA2, t * d ^ (L - 2) := Finset.sum_congr rfl fun p _ => by
                  rw [Finset.card_product, c.deg_eq p.2 col, card_walks_start_eq G hreg (L - 2) p.1]
            _ = n * t ^ 2 * d ^ (L - 2) := by rw [Finset.sum_const, smul_eq_mul, hE2]; ring
      calc BadC.card ≤ ∑ col ∈ C1, ∑ j : Fin L, n * t ^ 2 * d ^ (L - 2) :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun col _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => hcell col j))
        _ = C1.card * (L * (n * t ^ 2 * d ^ (L - 2))) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ L * (L * (n * t ^ 2 * d ^ (L - 2))) := Nat.mul_le_mul_right _ hcardC1
        _ = L ^ 2 * n * t ^ 2 * d ^ (L - 2) := by ring
    have hrem_ne : (GoodA a₂ \ (BadV ∪ BadC)).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_sdiff_add_card_inter (GoodA a₂) (BadV ∪ BadC)
      have h2 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := GoodA a₂))).trans (Finset.card_union_le BadV BadC)
      dsimp only [H, H_thresh] at hH2
      omega
    rcases hrem_ne with ⟨w₂, hw2_mem⟩
    rcases Finset.mem_sdiff.mp hw2_mem with ⟨hw2, hw2_not⟩
    rcases Finset.mem_filter.mp hw2 with ⟨hw2G, hw2_col⟩
    let g₁ : Fin k ↪ Fin n := ⟨toK w₁, htoK_inj w₁ hw1G⟩
    let g₂ : Fin k ↪ Fin n := ⟨toK w₂, htoK_inj w₂ hw2G⟩
    have hC1_sub : edgeColorSet c (graphCycle k) g₁ ⊆ insert a₁ C0 := by
      have := hgood_Csub w₁ hw1G; rwa [hw1_col] at this
    have hC2_sub : edgeColorSet c (graphCycle k) g₂ ⊆ insert a₂ C0 := by
      have := hgood_Csub w₂ hw2G; rwa [hw2_col] at this
    have hdisjV12 : Disjoint (Finset.univ.image g₁) (Finset.univ.image g₂) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨j₂, _, hj2⟩
      apply hw2_not; apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨w₁ ⟨j₁.val, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_biUnion.mpr ⟨⟨j₂.val, by omega⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw2, hj2⟩⟩⟩
    have hdisjC12 : Disjoint (edgeColorSet c (graphCycle k) g₁) (edgeColorSet c (graphCycle k) g₂) := by
      rw [Finset.disjoint_left]; intro col hc1 hc2
      have h1' := hC1_sub hc1; have h2' := hC2_sub hc2
      simp only [Finset.mem_insert] at h1' h2'
      rcases h1' with rfl | h1C0
      · rcases h2' with h | h2C0
        · exact ha_ne h
        · exact (Finset.mem_sdiff.mp h2C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩)
      · rcases h2' with rfl | h2C0
        · exact (Finset.mem_sdiff.mp h1C0).2 (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩)
        · have hex_path : ∀ (w : Fin (L + 1) → Fin n) (aq : Fin m),
              c.color (w 0) (w (Fin.last L)) = aq → aq ∈ W → col ∈ C0 →
              col ∈ edgeColorSet c (graphCycle k) (toK w) →
              ∃ j : Fin L, c.color (w j.castSucc) (w j.succ) = col := by
            intro w aq hwa haW hcolC0 hmem
            rcases Finset.mem_image.mp hmem with ⟨e, he, hce⟩
            refine Sym2.ind (fun u₁ v₁ huv hcol_eq => ?_) e he hce
            change c.color (toK w u₁) (toK w v₁) = col at hcol_eq
            rcases hcycle_edge_mem u₁ v₁ (SimpleGraph.mem_edgeFinset.mp huv) with ⟨idx, hidx⟩
            have hce' : c.color (toK w idx) (toK w (nextIdx idx)) = col := by
              rw [← hcol_eq]
              rcases Sym2.eq_iff.mp hidx with ⟨a, b⟩ | ⟨a, b⟩
              · rw [b, a]
              · rw [b, a, c.symm]
            by_cases hlt : idx.val < L
            · refine ⟨⟨idx.val, hlt⟩, ?_⟩
              have hn' : nextIdx idx = ⟨idx.val + 1, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
              rw [hn'] at hce'; exact hce'
            · exfalso
              have hi_eq : (⟨idx.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext (by dsimp [Fin.last]; omega)
              have hn' : nextIdx idx = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx, show idx.val + 1 = k by omega])
              rw [hn'] at hce'; change c.color (w ⟨idx.val, by omega⟩) (w 0) = col at hce'
              rw [hi_eq, c.symm, hwa] at hce'
              exact (Finset.mem_sdiff.mp hcolC0).2 (hce' ▸ haW)
          rcases hex_path w₁ a₁ hw1_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha1⟩) h1C0 hc1 with ⟨j₁, hj1⟩
          rcases hex_path w₂ a₂ hw2_col (Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_univ _, ha2⟩) h2C0 hc2 with ⟨j₂, hj2⟩
          apply hw2_not; apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨col, Finset.mem_image.mpr ⟨j₁, Finset.mem_univ _, hj1⟩,
            Finset.mem_biUnion.mpr ⟨j₂, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hw2, hj2⟩⟩⟩
    exact not_two_disjoint_completions_in_same_block c (graphCycle k) f hrain hdisjV hdisjC hmax
      i₀ a₁ a₂ ha1 ha2 g₁ g₂ (hgood_rain w₁ hw1G) (hgood_rain w₂ hw2G) hdisjV12
      (hgood_disjV w₁ hw1G) (hgood_disjV w₂ hw2G) hC1_sub hC2_sub hdisjC12
  have hTM : H_thresh ≤ n * t * d ^ (L - 1) := by
    have hd_pow : d ^ (L - 1) = d ^ (L - 2) * d := by
      conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ]
    have h1 : k ^ 2 * t * d ^ (L - 1) + L ^ 2 * n * t ^ 2 * d ^ (L - 2) =
        (k ^ 2 * u + L ^ 2 * n) * (t ^ 2 * d ^ (L - 2)) := by
      rw [hd_pow, show d = u * t from rfl]; ring
    have h2 : n * t * d ^ (L - 1) = (n * u) * (t ^ 2 * d ^ (L - 2)) := by
      rw [hd_pow, show d = u * t from rfl]; ring
    dsimp [H_thresh]; rw [h1, h2]
    apply Nat.mul_le_mul_right
    have hL2u : L ^ 2 ≤ u := by
      have : L ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left (by omega) 2
      exact this.trans hku
    have hdiff_ge : 1 ≤ u - L ^ 2 := by
      have hLsq : L ^ 2 + 1 ≤ k ^ 2 := by
        have hLk : k = L + 1 := hk_eq
        rw [hLk]; nlinarith
      omega
    have hk2u_le_n : k ^ 2 * u ≤ n := by
      have hk3_ge : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      calc k ^ 2 * u ≤ k ^ 3 * m := Nat.mul_le_mul hk3_ge hu_le
        _ ≤ t := ht
        _ ≤ m * t := Nat.le_mul_of_pos_left t (by omega)
        _ ≤ m * t + 1 := Nat.le_succ _
        _ = n := hn.symm
    have hstep : k ^ 2 * u ≤ (u - L ^ 2) * n := by
      calc k ^ 2 * u ≤ 1 * n := by simpa using hk2u_le_n
        _ ≤ (u - L ^ 2) * n := Nat.mul_le_mul_right n hdiff_ge
    have hadd := Nat.add_le_add_right hstep (L ^ 2 * n)
    have hrhs : (u - L ^ 2) * n + L ^ 2 * n = n * u := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : L ^ 2 ≤ u), mul_comm]
    linarith
  rw [← hsum_H]
  exact sum_completions_le_of_no_two_heavy B hcardB hdisjC H (n * t * d ^ (L - 1)) H_thresh
    (fun _ a _ => hH_cap a) hno2 hTM

private lemma rCk_good_lower_bound {n m t k s : ℕ} (c : BalancedColoring n m t)
    (hk : 3 ≤ k) (C0 : Finset (Fin m)) (VM : Finset (Fin n)) (hcardVM : VM.card ≤ s * k) :
    let G := colorSubgraph c C0
    let L := k - 1
    let d := C0.card * t
    let nextIdx (i : Fin k) : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    let toK (w : Fin (L + 1) → Fin n) (i : Fin k) : Fin n := w ⟨i.val, by omega⟩
    let Good := Finset.univ.filter fun w : Fin (L + 1) → Fin n =>
      Function.Injective w ∧ (∀ j : Fin (L + 1), w j ∉ VM) ∧
      (∀ i : Fin L, G.Adj (w i.castSucc) (w i.succ)) ∧
      (∀ e₁ e₂ : Fin k, c.color (toK w e₁) (toK w (nextIdx e₁)) =
        c.color (toK w e₂) (toK w (nextIdx e₂)) → e₁ = e₂)
    n * d ^ L ≤ Good.card + k.choose 2 * (n * d ^ (L - 1)) +
      s * k ^ 2 * d ^ L + k.choose 2 * (n * t * d ^ (L - 1)) := by
  intro G L d nextIdx toK Good
  have hL2 : 2 ≤ L := by omega
  have hk_eq : k = L + 1 := by omega
  have hreg : ∀ x : Fin n, (G.neighborFinset x).card = d := card_neighborFinset_colorSubgraph c C0
  let pairIdx := (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))).filter fun p => p.1.val < p.2.val
  have hpair_card : pairIdx.card = k.choose 2 := by
    have : pairIdx.card = ((Finset.univ : Finset (Fin k)).powersetCard 2).card := by
      refine Finset.card_bij
        (fun p _ => ({Fin.cast hk_eq.symm p.1, Fin.cast hk_eq.symm p.2} : Finset (Fin k)))
        (fun p hp => by
          have hlt := (Finset.mem_filter.mp hp).2
          exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
            Finset.card_pair (fun h => by have := congrArg Fin.val h; simp at this; omega)⟩)
        (fun p₁ h₁ p₂ h₂ heq => by
          have l1 := (Finset.mem_filter.mp h₁).2
          have l2 := (Finset.mem_filter.mp h₂).2
          have hm1 : Fin.cast hk_eq.symm p₁.1 ∈ ({Fin.cast hk_eq.symm p₂.1, Fin.cast hk_eq.symm p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
          have hm2 : Fin.cast hk_eq.symm p₁.2 ∈ ({Fin.cast hk_eq.symm p₂.1, Fin.cast hk_eq.symm p₂.2} : Finset (Fin k)) := by rw [← heq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_cast] at hm1 hm2
          rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
          · omega
          · exact Prod.ext (Fin.ext h11) (Fin.ext h22)
          · omega
          · omega)
        (fun S hS => by
          rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hne, rfl⟩
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
          · exact ⟨(⟨b.val, by omega⟩, ⟨a.val, by omega⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm _ _⟩)
    rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let B_ni := pairIdx.biUnion fun p => (walksFin G L).filter fun w => w p.1 = w p.2
  have hBni_le : B_ni.card ≤ k.choose 2 * (n * d ^ (L - 1)) := by
    have hcell : ∀ p ∈ pairIdx, ((walksFin G L).filter fun w => w p.1 = w p.2).card ≤ n * d ^ (L - 1) := by
      intro ⟨i, j⟩ hp
      have hij : i.val < j.val := (Finset.mem_filter.mp hp).2
      have hj_le : j.val ≤ L := Nat.le_of_lt_succ j.isLt
      let S := (walksFin G (j.val - 1)).sigma fun u => (walksFin G (L - j.val)).filter fun v =>
        v 0 = u ⟨i.val, by omega⟩
      have hle : ((walksFin G L).filter fun w => w i = w j).card ≤ S.card :=
        Finset.card_le_card_of_injOn
          (fun w => ⟨fun a : Fin (j.val - 1 + 1) => w ⟨a.val, by omega⟩,
                     fun a : Fin (L - j.val + 1) => w ⟨j.val + a.val, by omega⟩⟩)
          (fun w hw => by
            rcases Finset.mem_filter.mp hw with ⟨hwW, hwij⟩
            have hadj := (Finset.mem_filter.mp hwW).2
            exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hadj ⟨a.val, by omega⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hadj ⟨j.val + a.val, by omega⟩⟩,
                by simpa using hwij.symm⟩⟩)
          (fun w₁ _ w₂ _ heq => by
            rcases Sigma.mk.inj heq with ⟨hu, hv⟩; replace hv := eq_of_heq hv
            funext a
            by_cases ha : a.val < j.val
            · exact congrFun hu ⟨a.val, by omega⟩
            · have := congrFun hv ⟨a.val - j.val, by omega⟩
              have e : (⟨j.val + (a.val - j.val), by omega⟩ : Fin (L + 1)) = a := Fin.ext (by dsimp; omega)
              simpa [e] using this)
      refine hle.trans (le_of_eq ?_)
      dsimp [S]; rw [Finset.card_sigma]
      calc ∑ u ∈ walksFin G (j.val - 1), ((walksFin G (L - j.val)).filter fun v => v 0 = u ⟨i.val, by omega⟩).card
          = ∑ _u ∈ walksFin G (j.val - 1), d ^ (L - j.val) :=
              Finset.sum_congr rfl fun u _ => card_walks_start_eq G hreg (L - j.val) _
        _ = (walksFin G (j.val - 1)).card * d ^ (L - j.val) := by rw [Finset.sum_const, smul_eq_mul]
        _ = n * d ^ (L - 1) := by
              rw [card_walks_regular_eq G hreg (j.val - 1), mul_assoc, ← pow_add,
                show j.val - 1 + (L - j.val) = L - 1 by omega]
    calc B_ni.card ≤ ∑ p ∈ pairIdx, n * d ^ (L - 1) := Finset.card_biUnion_le.trans (Finset.sum_le_sum hcell)
      _ = k.choose 2 * (n * d ^ (L - 1)) := by rw [Finset.sum_const, smul_eq_mul, hpair_card]
  let B_vm := VM.biUnion fun z => Finset.univ.biUnion fun j : Fin (L + 1) =>
    (walksFin G L).filter fun w => w j = z
  have hBvm_le : B_vm.card ≤ s * k ^ 2 * d ^ L := by
    calc B_vm.card ≤ ∑ z ∈ VM, ∑ j : Fin (L + 1), d ^ L :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ =>
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ =>
                le_of_eq (card_walks_pos_eq G hreg L j z)))
      _ = VM.card * (k * d ^ L) := by simp [Finset.sum_const, smul_eq_mul, hk_eq]
      _ ≤ (s * k) * (k * d ^ L) := Nat.mul_le_mul_right _ hcardVM
      _ = s * k ^ 2 * d ^ L := by ring
  let B_dc := pairIdx.biUnion fun p => (walksFin G L).filter fun w =>
    Function.Injective w ∧
    c.color (toK w ⟨p.1.val, by omega⟩) (toK w (nextIdx ⟨p.1.val, by omega⟩)) =
    c.color (toK w ⟨p.2.val, by omega⟩) (toK w (nextIdx ⟨p.2.val, by omega⟩))
  have hBdc_le : B_dc.card ≤ k.choose 2 * (n * t * d ^ (L - 1)) := by
    have hcell : ∀ p ∈ pairIdx, ((walksFin G L).filter fun w =>
        Function.Injective w ∧
        c.color (toK w ⟨p.1.val, by omega⟩) (toK w (nextIdx ⟨p.1.val, by omega⟩)) =
        c.color (toK w ⟨p.2.val, by omega⟩) (toK w (nextIdx ⟨p.2.val, by omega⟩))).card ≤
        n * t * d ^ (L - 1) := by
      intro ⟨i, j⟩ hp
      have hij : i.val < j.val := (Finset.mem_filter.mp hp).2
      have hj_le : j.val ≤ L := Nat.le_of_lt_succ j.isLt
      by_cases hjL : j.val = L
      · by_cases hi_last : i.val = L - 1
        · let S := (Finset.univ : Finset (Fin n)).sigma fun z =>
            (G.neighborFinset z).sigma fun y =>
              (Finset.univ.filter fun x : Fin n => x ≠ z ∧ c.color z x = c.color y z).sigma fun x =>
                (walksFin G (L - 2)).filter fun u => u 0 = x
          have hle : ((walksFin G L).filter fun w =>
              Function.Injective w ∧
              c.color (toK w ⟨i.val, by omega⟩) (toK w (nextIdx ⟨i.val, by omega⟩)) =
              c.color (toK w ⟨j.val, by omega⟩) (toK w (nextIdx ⟨j.val, by omega⟩))).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨w (Fin.last L), ⟨w ⟨L - 1, by omega⟩, ⟨w 0, fun a : Fin (L - 2 + 1) => w ⟨a.val, by omega⟩⟩⟩⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwW, hinj, hce⟩
                have hadj := (Finset.mem_filter.mp hwW).2
                have hn_i : nextIdx ⟨i.val, by omega⟩ = ⟨L, by omega⟩ :=
                  Fin.ext (by show (i.val + 1) % k = L; rw [show i.val + 1 = L by omega, Nat.mod_eq_of_lt (by omega)])
                have hn_j : nextIdx ⟨j.val, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx, show j.val + 1 = k by omega])
                rw [hn_i, hn_j] at hce
                have hce' : c.color (w ⟨L - 1, by omega⟩) (w (Fin.last L)) = c.color (w (Fin.last L)) (w 0) := by
                  have e1 : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨L - 1, by omega⟩ := Fin.ext hi_last
                  have e2 : (⟨j.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hjL
                  change c.color (w ⟨i.val, by omega⟩) (w ⟨L, by omega⟩) = c.color (w ⟨j.val, by omega⟩) (w 0) at hce
                  rwa [e1, e2] at hce
                have hyl : G.Adj (w (Fin.last L)) (w ⟨L - 1, by omega⟩) := by
                  have := hadj ⟨L - 1, by omega⟩
                  have e1 : (⟨L - 1, by omega⟩ : Fin L).succ = Fin.last L := Fin.ext (by simp [Fin.succ, Fin.last]; omega)
                  rw [e1] at this; exact G.symm.symm _ _ this
                have hne0l : w 0 ≠ w (Fin.last L) := fun h => by
                  have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega
                exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
                  Finset.mem_sigma.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hyl,
                  Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne0l, hce'.symm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hadj ⟨a.val, by omega⟩⟩, rfl⟩⟩⟩⟩)
              (fun w₁ _ w₂ _ heq => by
                rcases Sigma.mk.inj heq with ⟨hz, hr⟩
                rcases Sigma.mk.inj (eq_of_heq hr) with ⟨hy, hxu⟩
                rcases Sigma.mk.inj (eq_of_heq hxu) with ⟨_, hu⟩; replace hu := eq_of_heq hu
                funext a
                by_cases h1 : a.val ≤ L - 2
                · exact congrFun hu ⟨a.val, by omega⟩
                · by_cases h2 : a.val = L - 1
                  · have : a = ⟨L - 1, by omega⟩ := Fin.ext h2; rw [this]; exact hy
                  · have : a = Fin.last L := Fin.ext (by simp [Fin.last]; omega); rw [this]; exact hz)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ z : Fin n, ((G.neighborFinset z).sigma fun y =>
                  (Finset.univ.filter fun x : Fin n => x ≠ z ∧ c.color z x = c.color y z).sigma fun x =>
                    (walksFin G (L - 2)).filter fun u => u 0 = x).card
              = ∑ _z : Fin n, d * (t * d ^ (L - 2)) := Finset.sum_congr rfl fun z _ => by
                  rw [Finset.card_sigma]
                  calc ∑ y ∈ G.neighborFinset z,
                          ((Finset.univ.filter fun x : Fin n => x ≠ z ∧ c.color z x = c.color y z).sigma fun x =>
                            (walksFin G (L - 2)).filter fun u => u 0 = x).card
                      = ∑ _y ∈ G.neighborFinset z, t * d ^ (L - 2) := Finset.sum_congr rfl fun y _ => by
                          rw [Finset.card_sigma]
                          simp [card_walks_start_eq G hreg (L - 2), c.deg_eq z _, Finset.sum_const, smul_eq_mul]
                    _ = d * (t * d ^ (L - 2)) := by rw [Finset.sum_const, smul_eq_mul, hreg z]
            _ = n * (t * (d * d ^ (L - 2))) := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
            _ = n * t * d ^ (L - 1) := by rw [← pow_succ', show (L - 2) + 1 = L - 1 by omega]; ring
        · let S := (walksFin G (L - 1)).sigma fun u =>
            Finset.univ.filter fun x : Fin n => x ≠ u 0 ∧
              c.color (u 0) x = c.color (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)
          have hle : ((walksFin G L).filter fun w =>
              Function.Injective w ∧
              c.color (toK w ⟨i.val, by omega⟩) (toK w (nextIdx ⟨i.val, by omega⟩)) =
              c.color (toK w ⟨j.val, by omega⟩) (toK w (nextIdx ⟨j.val, by omega⟩))).card ≤ S.card :=
            Finset.card_le_card_of_injOn
              (fun w => ⟨fun a : Fin (L - 1 + 1) => w ⟨a.val, by omega⟩, w (Fin.last L)⟩)
              (fun w hw => by
                rcases Finset.mem_filter.mp hw with ⟨hwW, hinj, hce⟩
                have hadj := (Finset.mem_filter.mp hwW).2
                have hn_i : nextIdx ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
                  Fin.ext (by show (i.val + 1) % k = i.val + 1; exact Nat.mod_eq_of_lt (by omega))
                have hn_j : nextIdx ⟨j.val, by omega⟩ = ⟨0, by omega⟩ := Fin.ext (by simp [nextIdx, show j.val + 1 = k by omega])
                rw [hn_i, hn_j] at hce
                have hne : w (Fin.last L) ≠ w 0 := fun h => by
                  have := congrArg Fin.val (hinj h); simp [Fin.last] at this; omega
                have hce' : c.color (w 0) (w (Fin.last L)) = c.color (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩) := by
                  have e2 : (⟨j.val, by omega⟩ : Fin (L + 1)) = Fin.last L := Fin.ext hjL
                  change c.color (w ⟨i.val, by omega⟩) (w ⟨i.val + 1, by omega⟩) = c.color (w ⟨j.val, by omega⟩) (w 0) at hce
                  rw [e2] at hce; rw [c.symm]; exact hce.symm
                exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hadj ⟨a.val, by omega⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hce'⟩⟩)
              (fun w₁ _ w₂ _ heq => by
                rcases Sigma.mk.inj heq with ⟨hu, hx⟩; replace hx := eq_of_heq hx
                funext a
                by_cases ha : a.val < L
                · exact congrFun hu ⟨a.val, by omega⟩
                · have : a = Fin.last L := Fin.ext (by simp [Fin.last]; omega); rw [this]; exact hx)
          refine hle.trans (le_of_eq ?_)
          dsimp [S]; rw [Finset.card_sigma]
          calc ∑ u ∈ walksFin G (L - 1),
                  (Finset.univ.filter fun x : Fin n => x ≠ u 0 ∧
                    c.color (u 0) x = c.color (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)).card
              = ∑ _u ∈ walksFin G (L - 1), t := Finset.sum_congr rfl fun u _ => c.deg_eq (u 0) _
            _ = (walksFin G (L - 1)).card * t := by rw [Finset.sum_const, smul_eq_mul]
            _ = n * t * d ^ (L - 1) := by rw [card_walks_regular_eq G hreg (L - 1)]; ring
      · have hj_lt : j.val < L := by omega
        let S := (walksFin G j.val).sigma fun u =>
          (Finset.univ.filter fun x : Fin n => x ≠ u (Fin.last j.val) ∧
            c.color (u (Fin.last j.val)) x = c.color (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)).sigma fun x =>
            (walksFin G (L - 1 - j.val)).filter fun v => v 0 = x
        have hle : ((walksFin G L).filter fun w =>
            Function.Injective w ∧
            c.color (toK w ⟨i.val, by omega⟩) (toK w (nextIdx ⟨i.val, by omega⟩)) =
            c.color (toK w ⟨j.val, by omega⟩) (toK w (nextIdx ⟨j.val, by omega⟩))).card ≤ S.card :=
          Finset.card_le_card_of_injOn
            (fun w => ⟨fun a : Fin (j.val + 1) => w ⟨a.val, by omega⟩,
              ⟨w ⟨j.val + 1, by omega⟩, fun a : Fin (L - 1 - j.val + 1) => w ⟨j.val + 1 + a.val, by omega⟩⟩⟩)
            (fun w hw => by
              rcases Finset.mem_filter.mp hw with ⟨hwW, hinj, hce⟩
              have hadj := (Finset.mem_filter.mp hwW).2
              have hn_i : nextIdx ⟨i.val, by omega⟩ = ⟨i.val + 1, by omega⟩ :=
                Fin.ext (by show (i.val + 1) % k = i.val + 1; exact Nat.mod_eq_of_lt (by omega))
              have hn_j : nextIdx ⟨j.val, by omega⟩ = ⟨j.val + 1, by omega⟩ :=
                Fin.ext (by show (j.val + 1) % k = j.val + 1; exact Nat.mod_eq_of_lt (by omega))
              rw [hn_i, hn_j] at hce
              have hne : w ⟨j.val + 1, by omega⟩ ≠ w ⟨j.val, by omega⟩ := fun h => by
                have := congrArg Fin.val (hinj h); dsimp at this; omega
              exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => hadj ⟨a.val, by omega⟩⟩,
                Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hce.symm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    fun a => hadj ⟨j.val + 1 + a.val, by omega⟩⟩, rfl⟩⟩⟩)
            (fun w₁ _ w₂ _ heq => by
              rcases Sigma.mk.inj heq with ⟨hu, hxv⟩
              rcases Sigma.mk.inj (eq_of_heq hxv) with ⟨_, hv⟩; replace hv := eq_of_heq hv
              funext a
              by_cases ha : a.val ≤ j.val
              · exact congrFun hu ⟨a.val, by omega⟩
              · have := congrFun hv ⟨a.val - (j.val + 1), by omega⟩
                have e : (⟨j.val + 1 + (a.val - (j.val + 1)), by omega⟩ : Fin (L + 1)) = a := Fin.ext (by dsimp; omega)
                simpa [e] using this)
        refine hle.trans (le_of_eq ?_)
        dsimp [S]; rw [Finset.card_sigma]
        calc ∑ u ∈ walksFin G j.val,
                ((Finset.univ.filter fun x : Fin n => x ≠ u (Fin.last j.val) ∧
                  c.color (u (Fin.last j.val)) x = c.color (u ⟨i.val, by omega⟩) (u ⟨i.val + 1, by omega⟩)).sigma fun x =>
                  (walksFin G (L - 1 - j.val)).filter fun v => v 0 = x).card
            = ∑ _u ∈ walksFin G j.val, t * d ^ (L - 1 - j.val) := Finset.sum_congr rfl fun u _ => by
                rw [Finset.card_sigma]
                simp [card_walks_start_eq G hreg (L - 1 - j.val), c.deg_eq _ _, Finset.sum_const, smul_eq_mul]
          _ = (walksFin G j.val).card * (t * d ^ (L - 1 - j.val)) := by rw [Finset.sum_const, smul_eq_mul]
          _ = n * t * (d ^ j.val * d ^ (L - 1 - j.val)) := by rw [card_walks_regular_eq G hreg j.val]; ring
          _ = n * t * d ^ (L - 1) := by rw [← pow_add, show j.val + (L - 1 - j.val) = L - 1 by omega]
    calc B_dc.card ≤ ∑ p ∈ pairIdx, n * t * d ^ (L - 1) := Finset.card_biUnion_le.trans (Finset.sum_le_sum hcell)
      _ = k.choose 2 * (n * t * d ^ (L - 1)) := by rw [Finset.sum_const, smul_eq_mul, hpair_card]
  have hcov : walksFin G L ⊆ Good ∪ (B_ni ∪ (B_vm ∪ B_dc)) := by
    intro w hwW
    have hadj := (Finset.mem_filter.mp hwW).2
    by_cases hinj : Function.Injective w
    · by_cases hvm : ∀ j : Fin (L + 1), w j ∉ VM
      · by_cases hdist : ∀ e₁ e₂ : Fin k,
            c.color (toK w e₁) (toK w (nextIdx e₁)) = c.color (toK w e₂) (toK w (nextIdx e₂)) → e₁ = e₂
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hvm, hadj, hdist⟩)
        · push Not at hdist; rcases hdist with ⟨e₁, e₂, hc, hne⟩
          apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_right
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · exact Finset.mem_biUnion.mpr ⟨(⟨e₁.val, by omega⟩, ⟨e₂.val, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_filter.mpr ⟨hwW, hinj, hc⟩⟩
          · exact Finset.mem_biUnion.mpr ⟨(⟨e₂.val, by omega⟩, ⟨e₁.val, by omega⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.mem_filter.mpr ⟨hwW, hinj, hc.symm⟩⟩
      · push Not at hvm; rcases hvm with ⟨j, hj⟩
        apply Finset.mem_union_right; apply Finset.mem_union_right; apply Finset.mem_union_left
        exact Finset.mem_biUnion.mpr ⟨w j, hj, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hwW, rfl⟩⟩⟩
    · have hex : ∃ a b : Fin (L + 1), a ≠ b ∧ w a = w b := by
        by_contra h; push Not at h; exact hinj fun a b hab => by_contra fun hne => h a b hne hab
      rcases hex with ⟨a, b, hne, hab⟩
      apply Finset.mem_union_right; apply Finset.mem_union_left
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.mem_filter.mpr ⟨hwW, hab⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.mem_filter.mpr ⟨hwW, hab.symm⟩⟩
  have hcard := (Finset.card_le_card hcov).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
  rw [card_walks_regular_eq G hreg L] at hcard; omega

private lemma rCk_arith_lt {n m t k s u : ℕ}
    (hn : n = m * t + 1) (hk : 3 ≤ k) (ht : k ^ 3 * m ≤ t)
    (hsu : s ≤ u) (hsm : s ≤ m) (hum : u ≤ m) (hk2m : k ^ 2 ≤ m)
    (hu_gt_s : s + k ^ 3 + k ≤ u) :
    let L := k - 1
    let d := u * t
    let H_thresh := k ^ 2 * t * d ^ (L - 1) + L ^ 2 * n * t ^ 2 * d ^ (L - 2)
    s * (n * t * d ^ (L - 1)) + s * L * H_thresh +
      k.choose 2 * (n * d ^ (L - 1)) + s * k ^ 2 * d ^ L +
      k.choose 2 * (n * t * d ^ (L - 1)) < n * d ^ L := by
  intro L d H_thresh
  have hk3_pos : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
  have hm_pos : 1 ≤ m := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by nlinarith
  have hn_pos : 1 ≤ n := by omega
  have hrev_R : ((s * (n * t * d ^ (L - 1)) + s * L * H_thresh +
      k.choose 2 * (n * d ^ (L - 1)) + s * k ^ 2 * d ^ L +
      k.choose 2 * (n * t * d ^ (L - 1)) : ℕ) : ℝ) < ((n * d ^ L : ℕ) : ℝ) := by
    have hd_r : (d : ℝ) = (u : ℝ) * (t : ℝ) := by exact_mod_cast (rfl : d = u * t)
    have hdpow1 : (d : ℝ) ^ (L - 1) = (d : ℝ) ^ (L - 2) * (d : ℝ) := by
      conv_lhs => rw [show L - 1 = (L - 2) + 1 by omega, pow_succ]
    have hdpowL : (d : ℝ) ^ L = (d : ℝ) ^ (L - 1) * (d : ℝ) := by
      conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
    have hnorm_pos : (0 : ℝ) < (n : ℝ) * (t : ℝ) * (d : ℝ) ^ (L - 1) := by positivity
    have hstep_LHS : ((s * (n * t * d ^ (L - 1)) + s * L * H_thresh +
        k.choose 2 * (n * d ^ (L - 1)) + s * k ^ 2 * d ^ L +
        k.choose 2 * (n * t * d ^ (L - 1)) : ℕ) : ℝ) =
        (((s : ℝ) + (k.choose 2 : ℝ)) + (s : ℝ) * (L : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) +
         (s : ℝ) * (L : ℝ) ^ 3 / (u : ℝ) + (k.choose 2 : ℝ) / (t : ℝ) +
         (s : ℝ) * (k : ℝ) ^ 2 * (u : ℝ) / (n : ℝ)) * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ (L - 1)) := by
      dsimp [H_thresh]; push_cast
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hu_ne : (u : ℝ) ≠ 0 := by positivity
      have ht_ne : (t : ℝ) ≠ 0 := by positivity
      have hd_ne : (d : ℝ) ≠ 0 := by positivity
      rw [hdpowL, hdpow1, hd_r]; field_simp; ring
    have hstep_RHS : ((n * d ^ L : ℕ) : ℝ) = (u : ℝ) * ((n : ℝ) * (t : ℝ) * (d : ℝ) ^ (L - 1)) := by
      push_cast; rw [hdpowL, hd_r]; ring
    rw [hstep_LHS, hstep_RHS]
    refine mul_lt_mul_of_pos_right ?_ hnorm_pos
    have hsr : (s : ℝ) ≤ (u : ℝ) := by exact_mod_cast hsu
    have hsm_r : (s : ℝ) ≤ (m : ℝ) := by exact_mod_cast hsm
    have hum_r : (u : ℝ) ≤ (m : ℝ) := by exact_mod_cast hum
    have hnt : (m : ℝ) * (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m * t ≤ n by omega)
    have ht_ge : (k : ℝ) ^ 3 * (m : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hLk : (L : ℝ) = (k : ℝ) - 1 := by
      dsimp [L]; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; rfl
    have hchR : 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have hch : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have := (Nat.cast_inj (R := ℝ)).mpr hch
      push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at this; exact this
    have hE1 : (s : ℝ) * (L : ℝ) * (k : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hLk_le : (L : ℝ) ≤ (k : ℝ) := by linarith
      have h1 : (s : ℝ) * (L : ℝ) * (k : ℝ) ^ 2 ≤ (m : ℝ) * (k : ℝ) ^ 3 := by
        calc (s : ℝ) * (L : ℝ) * (k : ℝ) ^ 2
            ≤ (m : ℝ) * (k : ℝ) * (k : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul hsm_r hLk_le (by positivity) (by positivity)) (by positivity)
          _ = (m : ℝ) * (k : ℝ) ^ 3 := by ring
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
        have hk2m_r : (k : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hk2m
        have : (9 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        linarith
      have h2 : (m : ℝ) * (k : ℝ) ^ 3 ≤ (t : ℝ) := by linarith
      have h3 : 2 * ((m : ℝ) * (k : ℝ) ^ 3) ≤ (m : ℝ) * (t : ℝ) := by
        calc 2 * ((m : ℝ) * (k : ℝ) ^ 3)
            ≤ (m : ℝ) * ((m : ℝ) * (k : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hm2 (by positivity)
          _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
      linarith
    have hE2 : (s : ℝ) * (L : ℝ) ^ 3 / (u : ℝ) ≤ (L : ℝ) ^ 3 := by
      rw [div_le_iff₀ (by positivity)]
      calc (s : ℝ) * (L : ℝ) ^ 3 ≤ (u : ℝ) * (L : ℝ) ^ 3 := mul_le_mul_of_nonneg_right hsr (by positivity)
        _ = (L : ℝ) ^ 3 * (u : ℝ) := by ring
    have hE3 : (k.choose 2 : ℝ) / (t : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h2c : 2 * (k.choose 2 : ℝ) ≤ (k : ℝ) ^ 3 := by nlinarith
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      have hk3t : (k : ℝ) ^ 3 ≤ (t : ℝ) := by
        calc (k : ℝ) ^ 3 = (k : ℝ) ^ 3 * 1 := by ring
          _ ≤ (k : ℝ) ^ 3 * (m : ℝ) := mul_le_mul_of_nonneg_left hm1 (by positivity)
          _ ≤ (t : ℝ) := ht_ge
      linarith
    have hE4 : (s : ℝ) * (k : ℝ) ^ 2 * (u : ℝ) / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (s : ℝ) * (k : ℝ) ^ 2 * (u : ℝ) ≤ (m : ℝ) * (k : ℝ) ^ 2 * (m : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hsm_r (by positivity)) hum_r (by positivity) (by positivity)
      have h2k : 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 3 := by
        calc 2 * (k : ℝ) ^ 2 ≤ (k : ℝ) * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (k : ℝ) ^ 3 := by ring
      have h2 : 2 * ((m : ℝ) * (k : ℝ) ^ 2 * (m : ℝ)) ≤ (m : ℝ) * (t : ℝ) := by
        calc 2 * ((m : ℝ) * (k : ℝ) ^ 2 * (m : ℝ)) = (m : ℝ) * (2 * (k : ℝ) ^ 2 * (m : ℝ)) := by ring
          _ ≤ (m : ℝ) * ((k : ℝ) ^ 3 * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2k (by positivity)) (by positivity)
          _ ≤ (m : ℝ) * (t : ℝ) := mul_le_mul_of_nonneg_left ht_ge (by positivity)
      linarith
    have hus : (s : ℝ) + (k : ℝ) ^ 3 + (k : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu_gt_s
    have hL3_lt : ((k : ℝ) - 1) ^ 3 + (k : ℝ) * ((k : ℝ) - 1) / 2 + 3 / 2 < (k : ℝ) ^ 3 + (k : ℝ) := by
      have : (k : ℝ) ^ 3 - ((k : ℝ) - 1) ^ 3 = 3 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1 := by ring
      have : (k : ℝ) * ((k : ℝ) - 1) / 2 + 3 / 2 < 3 * (k : ℝ) ^ 2 - 3 * (k : ℝ) + 1 + (k : ℝ) := by nlinarith
      linarith
    rw [hLk] at hE1 hE2 ⊢; linarith
  exact_mod_cast hrev_R

/-- **Universal `r C_k` Packing Law (ALL `k ≥ 3`, odd AND even — breaking slope `2 → 1 + 1/k`):**
For every `k ≥ 3`, `r ≥ 1`, `m ≥ (k + 1) * r + k ^ 3`, and `t ≥ k ^ 3 * m`, every balanced
`m`-coloring of `K_{mt+1}` contains a rainbow `r C_k`! -/
theorem hasRainbow_r_Ck_linear {n m t k r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hm : (k + 1) * r + k ^ 3 ≤ m) (ht : k ^ 3 * m ≤ t) :
    HasRainbow c (graphDisjointCopies r (graphCycle k)) := by
  by_contra hno
  have hno_d : ¬ HasDisjointRainbowCopies c (graphCycle k) r :=
    fun h => hno (hasRainbow_disjointCopies_of_hasDisjoint c _ h)
  rcases exists_maximal_disjointCopies c (graphCycle k) hr hno_d with
    ⟨s, hs_lt, ⟨f, hrain, hdisjV, hdisjC⟩, hmax⟩
  let W : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => edgeColorSet c (graphCycle k) (f i)
  let C0 : Finset (Fin m) := Finset.univ \ W
  let VM : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => Finset.univ.image (f i)
  have hcardW : W.card = s * k := by
    rw [Finset.card_biUnion (fun i _ j _ h => hdisjC i j h)]
    calc ∑ i : Fin s, (edgeColorSet c (graphCycle k) (f i)).card
        = ∑ _i : Fin s, k := Finset.sum_congr rfl fun i _ => by rw [card_edgeColorSet_eq c _ (f i) (hrain i), card_edgeFinset_graphCycle hk]
      _ = s * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hcardVM : VM.card ≤ s * k :=
    Finset.card_biUnion_le.trans (by
      calc ∑ i : Fin s, (Finset.univ.image (f i)).card
          ≤ ∑ _i : Fin s, k := Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by simp)
        _ = s * k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])
  set u := C0.card
  have hu_eq : u = m - k * s := by
    have h : u + W.card = m := by
      simpa [u, C0, Fintype.card_fin] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W)
    rw [hcardW, mul_comm] at h; omega
  have hk_expand : (k + 1) * (s + 1) = k * s + s + k + 1 := by ring
  have hu_gt_s : s + k ^ 3 + k ≤ u := by
    have h1 : (k + 1) * (s + 1) + k ^ 3 ≤ m := by
      have := Nat.mul_le_mul_left (k + 1) (show s + 1 ≤ r by omega); omega
    omega
  have hk3_pos : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
  have hm_pos : 1 ≤ m := by omega
  have hu_pos : 1 ≤ u := by omega
  have ht_pos : 1 ≤ t := by nlinarith
  have hn_pos : 1 ≤ n := by omega
  have hk2u : k ^ 2 ≤ u := by
    have : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  have hk2m : k ^ 2 ≤ m := by
    have : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    omega
  set L := k - 1 with hL_def
  set d := u * t
  set H_thresh : ℕ := k ^ 2 * t * d ^ (L - 1) + L ^ 2 * n * t ^ 2 * d ^ (L - 2)
  have hUB := rCk_good_upper_bound c hn hk ht f hrain hdisjV hdisjC hmax hk2u hk2m
  have hLB := rCk_good_lower_bound c hk C0 VM hcardVM
  have htot : n * d ^ L ≤ s * (n * t * d ^ (L - 1)) + s * L * H_thresh +
      k.choose 2 * (n * d ^ (L - 1)) + s * k ^ 2 * d ^ L + k.choose 2 * (n * t * d ^ (L - 1)) := by
    dsimp only [W, C0, VM, L, u, d, H_thresh] at hUB hLB ⊢; omega
  have hrev_nat := rCk_arith_lt hn hk ht (show s ≤ u by omega) (show s ≤ m by omega)
    (show u ≤ m by omega) hk2m hu_gt_s
  exact not_lt_of_ge htot hrev_nat

/-- **`r C_k` Packing Law (ALL `k ≥ 3`, odd AND even — breaking slope `2 → 1 + 1/k`):**
`m ≥ (k + 1) * r + k ^ 3` suffices for ALL `r ≥ 1`! -/
theorem hasBalancedRainbowPropertyAt_r_Ck_linear {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r) (hm : (k + 1) * r + k ^ 3 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphCycle k)) m :=
  ⟨k ^ 3 * m, fun _ ht c => hasRainbow_r_Ck_linear c rfl hk hr hm ht⟩

/-- Direct `FormalConjectures` bridge for `r C_k` at `m ≥ (k + 1) * r + k ^ 3`. -/
theorem fc_hasRainbow_r_Ck_linear {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r) (hm : (k + 1) * r + k ^ 3 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (graphCycle k)).Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    have hk3 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega); omega
  rcases hasBalancedRainbowPropertyAt_r_Ck_linear hk hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

end Erdos811.AugmentingPackingLaw
