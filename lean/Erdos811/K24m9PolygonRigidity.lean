import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.K2rSharp3rMinus2
import Erdos811.K24m9Rigidity
import Erdos811.SharpRigidityReinforcement
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.PolygonAbelianBarriers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card

/-!
# `K_{2,4}` at `m = 9`: `Polygon(𝔽₃²)` Zero-Density Barrier, Links C & D,
# Global All-`Type-T` Refutations, Unconditional `L₁`-Stability, and `Type-M1` Rigidity

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 custom axioms; standard axioms `[propext, Classical.choice, Quot.sound]` only).

## Main Results
1. **Section 1 — `Polygon(𝔽₃², s)` Zero-Density Barrier & Constructive Apex Witness (`∀ s ≥ 1`):**
   - `card_rainbowEmbeddings_polygonF32_K24_le` (`≤ 2 * (9*s+1)^5`)
   - `not_hasPositiveRainbowDensityAt_K24_m9`
   - `polygonF32_hasRainbow_K24` (`∀ s ≥ 1`)
2. **Section 2 — `𝔽₃²` Arithmetic on `Fin 9`, Link C, and Link D:**
   - `linkC_symm_333_latin_unique`: exact `3/3` normalized symmetric `(3,3,3)` `9 × 9` Latin squares.
   - `linkC_all_assoc_ord3`: all 3 are associative, commutative, order-3, and isomorphic to `𝔽₃²`.
   - `linkD_affine_rigidity_single`, `linkD_affine_rigidity_multi`, `linkD_no_plus_one_extension`.
3. **Section 3 — Global All-`Type-T` Refutations (`∀ t ≥ 1`):**
   - `tripleTwin_equiv`, `tripleTwin_class_card_le_3t`.
   - `all_typeT_class_card_lt_3t` (unrestricted 280 partitions).
   - `no_all_typeT_twin_or_zero_mono_all_t` (+ `fc_*` bridge).
   - `no_vertex_all_F32_line_typeT_all_t`, `no_all_typeT_F32_lines_all_t` (+ `fc_*` bridge).
4. **Section 4 — Unconditional `L₁`-Stability Around `Polygon(𝔽₃²)` (`∀ t ≥ 50`, NO `M = 0`):**
   - `hasRainbow_K24_m9_of_near_PolygonF32` (+ `fc_*` bridge).
5. **Section 5 — Tier 2/3 Structural Reinforcement Lemmas (`∀ t ≥ 1`):**
   - `non_typeT_mono_eq_pred_K5_K3` (`Type-M1` `(5,3,1)` rigidity).
   - `t2_color_class_not_all_triangles` (at `t = 2`, every color class creates a non-`M1` pair).
-/

namespace Erdos811.K24m9PolygonRigidity

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.TheoryOf811 Erdos811.K24m9Rigidity
open Erdos811.ZeroDensityBarriers Erdos811.SlackOneZeroDensityBarriers
open Erdos811.PolygonAbelianBarriers

/-! ### Shared Helper: Direct Rainbow `K_{2,4}` Construction from 4 Disjoint Cherries -/

lemma hasRainbow_K24_of_four_cherries {n m t : ℕ} (c : BalancedColoring n m t)
    (top0 top1 : Fin n) (bot : Fin 4 → Fin n)
    (hverts : [top0, top1, bot 0, bot 1, bot 2, bot 3].Nodup)
    (hcols : [c.color top0 (bot 0), c.color top1 (bot 0),
              c.color top0 (bot 1), c.color top1 (bot 1),
              c.color top0 (bot 2), c.color top1 (bot 2),
              c.color top0 (bot 3), c.color top1 (bot 3)].Nodup) :
    HasRainbow c (graphK2r 4) := by
  let f : Fin 6 → Fin n := fun p =>
    match p.val with
    | 0 => top0 | 1 => top1 | 2 => bot 0 | 3 => bot 1 | 4 => bot 2 | _ => bot 3
  have hv_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hlt : i < j ∨ j < i := lt_or_gt_of_ne hne
    have hord : ∀ a b : Fin 6, a < b → f a ≠ f b := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    rcases hlt with h | h
    · exact hord i j h hij
    · exact hord j i h hij.symm
  let colAt : Fin 8 → Fin m := fun q =>
    match q.val with
    | 0 => c.color top0 (bot 0) | 1 => c.color top1 (bot 0)
    | 2 => c.color top0 (bot 1) | 3 => c.color top1 (bot 1)
    | 4 => c.color top0 (bot 2) | 5 => c.color top1 (bot 2)
    | 6 => c.color top0 (bot 3) | _ => c.color top1 (bot 3)
  have hcol_inj : Function.Injective colAt := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hcols
    rcases hcols with ⟨⟨c01, c02, c03, c04, c05, c06, c07⟩,
                       ⟨c12, c13, c14, c15, c16, c17⟩,
                       ⟨c23, c24, c25, c26, c27⟩,
                       ⟨c34, c35, c36, c37⟩,
                       ⟨c45, c46, c47⟩,
                       ⟨c56, c57⟩,
                       c67⟩
    have hord : ∀ a b : Fin 8, a.val < b.val → colAt a ≠ colAt b := by
      intro a b hab
      have ha : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨
                a.val = 4 ∨ a.val = 5 ∨ a.val = 6 := by omega
      have hb : b.val = 1 ∨ b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨
                b.val = 5 ∨ b.val = 6 ∨ b.val = 7 := by omega
      rcases ha with ha|ha|ha|ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb|hb|hb|hb <;>
        (try omega) <;> dsimp only [colAt] <;> simp only [ha, hb] <;> assumption
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hord i j h hij
    · exact hord j i h hij.symm
  have hpair_to_idx : ∀ a b : Fin 6, (graphK2r 4).Adj a b →
      ∃ q : Fin 8, c.color (f a) (f b) = colAt q ∧
        ((q.val % 2 = 0 ∧ s(a, b) = s(⟨0, by decide⟩, ⟨q.val / 2 + 2, by omega⟩)) ∨
         (q.val % 2 = 1 ∧ s(a, b) = s(⟨1, by decide⟩, ⟨q.val / 2 + 2, by omega⟩))) := by
    intro a b hab
    rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · let qv := (b.val - 2) * 2 + a.val
      refine ⟨⟨qv, by omega⟩, ?_, ?_⟩
      · have h01 : a.val = 0 ∨ a.val = 1 := by omega
        have hb2 : b.val = 2 ∨ b.val = 3 ∨ b.val = 4 ∨ b.val = 5 := by omega
        rcases h01 with ha | ha <;> rcases hb2 with hb | hb | hb | hb <;>
          simp [f, colAt, qv, ha, hb]
      · have h01 : a.val = 0 ∨ a.val = 1 := by omega
        rcases h01 with ha0 | ha1
        · left; refine ⟨by dsimp [qv]; omega, ?_⟩
          have : a = ⟨0, by decide⟩ := Fin.ext ha0
          have : b = ⟨qv / 2 + 2, by omega⟩ := Fin.ext (by dsimp [qv]; omega)
          simp_all
        · right; refine ⟨by dsimp [qv]; omega, ?_⟩
          have : a = ⟨1, by decide⟩ := Fin.ext ha1
          have : b = ⟨qv / 2 + 2, by omega⟩ := Fin.ext (by dsimp [qv]; omega)
          simp_all
    · let qv := (a.val - 2) * 2 + b.val
      refine ⟨⟨qv, by omega⟩, ?_, ?_⟩
      · rw [c.symm (f a) (f b)]
        have h01 : b.val = 0 ∨ b.val = 1 := by omega
        have ha2 : a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 := by omega
        rcases h01 with hb | hb <;> rcases ha2 with ha | ha | ha | ha <;>
          simp [f, colAt, qv, hb, ha]
      · have h01 : b.val = 0 ∨ b.val = 1 := by omega
        rcases h01 with hb0 | hb1
        · left; refine ⟨by dsimp [qv]; omega, ?_⟩
          have : b = ⟨0, by decide⟩ := Fin.ext hb0
          have : a = ⟨qv / 2 + 2, by omega⟩ := Fin.ext (by dsimp [qv]; omega)
          rw [Sym2.eq_swap]; simp_all
        · right; refine ⟨by dsimp [qv]; omega, ?_⟩
          have : b = ⟨1, by decide⟩ := Fin.ext hb1
          have : a = ⟨qv / 2 + 2, by omega⟩ := Fin.ext (by dsimp [qv]; omega)
          rw [Sym2.eq_swap]; simp_all
  refine ⟨⟨f, hv_inj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hc
  rcases hpair_to_idx u₁ v₁ h1 with ⟨q₁, hc₁, hs₁⟩
  rcases hpair_to_idx u₂ v₂ h2 with ⟨q₂, hc₂, hs₂⟩
  have hq : q₁ = q₂ := hcol_inj (hc₁.symm.trans (hc.trans hc₂))
  subst hq
  rcases hs₁ with ⟨he₁, hse₁⟩ | ⟨ho₁, hse₁⟩ <;> rcases hs₂ with ⟨he₂, hse₂⟩ | ⟨ho₂, hse₂⟩
  · exact hse₁.trans hse₂.symm
  · omega
  · omega
  · exact hse₁.trans hse₂.symm

/-! ### Section 1: Exact `Polygon(𝔽₃², s)` Zero-Density Barrier & Constructive Apex Witness -/

/-- For every `s ≥ 1`, `PolygonBlowup(𝔽₃², s)` contains at most `2 * (9*s+1)^5` injective
rainbow embeddings of `K_{2,4}` (every rainbow `K_{2,4}` must hit the unique apex `none`). -/
theorem card_rainbowEmbeddings_polygonF32_K24_le (s : ℕ) (hs : 1 ≤ s) :
    (rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs) (graphK2r 4)).card ≤
      2 * (9 * s + 1) ^ 5 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let n := 3 ^ 2 * s + 1
  let eV := vertEquiv 3 2 s
  let apexFin : Fin n := eV.symm none
  have hK24 : ∀ i : Fin 4, (graphK2r 4).Adj ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ ∧
      (graphK2r 4).Adj ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩ := fun i =>
    ⟨Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, Or.inl ⟨by dsimp; omega, by dsimp; omega⟩⟩
  let S : Finset (Fin 6) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  have hcov : rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs) (graphK2r 4) ⊆
      S.biUnion (fun u => Finset.univ.filter (fun f : Fin 6 → Fin n => f u = apexFin)) := by
    intro f hf
    rw [rainbowEmbeddings, mem_filter] at hf
    have hdiff : ∀ u₁ v₁ u₂ v₂ : Fin 6, (graphK2r 4).Adj u₁ v₁ → (graphK2r 4).Adj u₂ v₂ →
        polyColRaw 3 2 s (eV (f u₁)) (eV (f v₁)) = polyColRaw 3 2 s (eV (f u₂)) (eV (f v₂)) →
        s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h1 h2 hc =>
      hf.2.2 u₁ v₁ u₂ v₂ h1 h2 (congrArg (colEquiv 3 2) hc)
    have hap := K2b_rainbow_hits_apex_0_or_1 (p := 3) (d := 2) (s := s) (b := 4)
      (by decide) (by omega) (by norm_num) (fun x => eV (f x)) (eV.injective.comp hf.2.1)
      (fun i j hc => by
        have hs' := hdiff _ _ _ _ (hK24 i).1 (hK24 j).2 hc
        rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
          (have := congrArg Fin.val h1; dsimp at this; omega))
      (fun i j hij hc => by
        have hs' := hdiff _ _ _ _ (hK24 i).1 (hK24 j).1 hc
        rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hij (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
        · have := congrArg Fin.val h1; dsimp at this; omega)
      (fun i j hij hc => by
        have hs' := hdiff _ _ _ _ (hK24 i).2 (hK24 j).2 hc
        rw [Sym2.eq_iff] at hs'; rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hij (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
        · have := congrArg Fin.val h1; dsimp at this; omega)
    rcases hap with h0 | h1
    · exact mem_biUnion.mpr ⟨⟨0, by decide⟩, by simp [S],
        mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa [apexFin] using h0)⟩⟩
    · exact mem_biUnion.mpr ⟨⟨1, by decide⟩, by simp [S],
        mem_filter.mpr ⟨mem_univ _, eV.injective (by simpa [apexFin] using h1)⟩⟩
  have hfib : ∀ u ∈ S,
      (Finset.univ.filter (fun f : Fin 6 → Fin n => f u = apexFin)).card ≤ n ^ 5 := by
    intro u _
    let rem : Finset (Fin 6) := Finset.univ.erase u
    have hrem : rem.card = 5 := by simp [rem]
    have hcard : (Finset.univ.filter (fun f : Fin 6 → Fin n => f u = apexFin)).card ≤
        (Finset.univ : Finset (rem → Fin n)).card := by
      refine Finset.card_le_card_of_injOn (fun f (x : rem) => f x.1) (fun _ _ => mem_univ _) ?_
      intro f₁ h₁ f₂ h₂ heq
      funext w
      by_cases hw : w = u
      · subst hw; exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
      · exact congrFun heq ⟨w, mem_erase.mpr ⟨hw, mem_univ _⟩⟩
    exact le_trans hcard (le_of_eq (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hrem, Fintype.card_fin]))
  have hcardS : S.card = 2 := by
    simp only [S]
    rw [Finset.card_insert_of_notMem (by decide), Finset.card_singleton]
  calc (rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs) (graphK2r 4)).card
      ≤ (S.biUnion (fun u => Finset.univ.filter (fun f : Fin 6 → Fin n => f u = apexFin))).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ u ∈ S, (Finset.univ.filter (fun f : Fin 6 → Fin n => f u = apexFin)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ S, n ^ 5 := Finset.sum_le_sum hfib
    _ = 2 * (9 * s + 1) ^ 5 := by simp [Finset.sum_const, smul_eq_mul, hcardS, n]

/-- **Exact `m = 9` Zero-Density Barrier for `K_{2,4}`** (`¬ HasPositiveRainbowDensityAt (graphK2r 4) 9`). -/
theorem not_hasPositiveRainbowDensityAt_K24_m9 :
    ¬ HasPositiveRainbowDensityAt (graphK2r 4) 9 := by
  rintro ⟨ε, hε, t₀, ht₀⟩
  obtain ⟨s0, hs0⟩ := exists_nat_gt ((2 : ℝ) / ε)
  let s := max 1 (max t₀ s0)
  have hs1 : 1 ≤ s := le_max_left _ _
  have ht_ge : t₀ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge : s0 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := 9 * s + 1
  have hlb : ε * (n : ℝ) ^ 6 ≤
      ((rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs1) (graphK2r 4)).card : ℝ) :=
    ht₀ s ht_ge (polygonBlowupColoring 3 2 s (by decide) hs1)
  have hub : ((rainbowEmbeddings (polygonBlowupColoring 3 2 s (by decide) hs1) (graphK2r 4)).card : ℝ) ≤
      2 * (n : ℝ) ^ 5 := by
    exact_mod_cast card_rainbowEmbeddings_polygonF32_K24_le s hs1
  have hcomb : ε * (n : ℝ) ^ 6 ≤ 2 * (n : ℝ) ^ 5 := le_trans hlb hub
  have hεn : ε * (n : ℝ) ≤ 2 := by
    have : (0 : ℝ) < (n : ℝ) ^ 5 := by positivity
    nlinarith
  have hsn : (s : ℝ) < (n : ℝ) := by
    have : s < 9 * s + 1 := by omega
    exact_mod_cast this
  have hlt : (2 : ℝ) < ε * (s : ℝ) := by
    have h3 : (2 : ℝ) / ε < (s : ℝ) := lt_of_lt_of_le hs0 (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ hε).mp h3
    linarith
  nlinarith

/-- Helper vector in `FpVec 3 2`. -/
private def v32 (x y : ZMod 3) : FpVec 3 2 := fun i => if i.val = 0 then x else y

/-- Constructive apex witness: for ALL `s ≥ 1`, `PolygonBlowup(𝔽₃², s)` contains a rainbow `K_{2,4}`
(showing `Θ(s^5)` existence without positive density). -/
theorem polygonF32_hasRainbow_K24 (s : ℕ) (hs : 1 ≤ s) :
    HasRainbow (polygonBlowupColoring 3 2 s (by decide) hs) (graphK2r 4) := by
  let c := polygonBlowupColoring 3 2 s (by decide) hs
  let eV := vertEquiv 3 2 s
  let i0 : Fin s := ⟨0, hs⟩
  let g0 : PolygonVert 3 2 s := none
  let g1 : PolygonVert 3 2 s := some (v32 0 0, i0)
  let gb : Fin 4 → PolygonVert 3 2 s := fun j =>
    match j.val with
    | 0 => some (v32 1 0, i0)
    | 1 => some (v32 0 1, i0)
    | 2 => some (v32 1 1, i0)
    | _ => some (v32 1 2, i0)
  have hvec_ne : ∀ (x₁ y₁ x₂ y₂ : ZMod 3), (x₁ ≠ x₂ ∨ y₁ ≠ y₂) → v32 x₁ y₁ ≠ v32 x₂ y₂ := by
    intro x₁ y₁ x₂ y₂ hor heq
    rcases hor with hx | hy
    · exact hx (by simpa [v32] using congrFun heq 0)
    · exact hy (by simpa [v32] using congrFun heq 1)
  have hverts_raw : [g0, g1, gb 0, gb 1, gb 2, gb 3].Nodup := by
    change [none, some (v32 0 0, i0), some (v32 1 0, i0), some (v32 0 1, i0),
            some (v32 1 1, i0), some (v32 1 2, i0)].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨by simp, by simp, by simp, by simp, by simp⟩,
           ⟨fun h => by injection h with h'; exact hvec_ne 0 0 1 0 (Or.inl (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 0 0 0 1 (Or.inr (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 0 0 1 1 (Or.inl (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 0 0 1 2 (Or.inl (by decide)) (Prod.mk.inj h').1⟩,
           ⟨fun h => by injection h with h'; exact hvec_ne 1 0 0 1 (Or.inl (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 1 0 1 1 (Or.inr (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 1 0 1 2 (Or.inr (by decide)) (Prod.mk.inj h').1⟩,
           ⟨fun h => by injection h with h'; exact hvec_ne 0 1 1 1 (Or.inl (by decide)) (Prod.mk.inj h').1,
            fun h => by injection h with h'; exact hvec_ne 0 1 1 2 (Or.inl (by decide)) (Prod.mk.inj h').1⟩,
           fun h => by injection h with h'; exact hvec_ne 1 1 1 2 (Or.inr (by decide)) (Prod.mk.inj h').1⟩
  have hverts : [eV.symm g0, eV.symm g1, eV.symm (gb 0), eV.symm (gb 1),
                 eV.symm (gb 2), eV.symm (gb 3)].Nodup := by
    simpa [List.map_cons, List.map_nil] using hverts_raw.map eV.symm.injective
  have hv_add : ∀ x₁ y₁ x₂ y₂ : ZMod 3, v32 x₁ y₁ + v32 x₂ y₂ = v32 (x₁ + x₂) (y₁ + y₂) := by
    intro x₁ y₁ x₂ y₂; funext k; fin_cases k <;> simp [v32]
  have hcol_raw : [polyColRaw 3 2 s g0 (gb 0), polyColRaw 3 2 s g1 (gb 0),
                   polyColRaw 3 2 s g0 (gb 1), polyColRaw 3 2 s g1 (gb 1),
                   polyColRaw 3 2 s g0 (gb 2), polyColRaw 3 2 s g1 (gb 2),
                   polyColRaw 3 2 s g0 (gb 3), polyColRaw 3 2 s g1 (gb 3)].Nodup := by
    have heq : [polyColRaw 3 2 s g0 (gb 0), polyColRaw 3 2 s g1 (gb 0),
                polyColRaw 3 2 s g0 (gb 1), polyColRaw 3 2 s g1 (gb 1),
                polyColRaw 3 2 s g0 (gb 2), polyColRaw 3 2 s g1 (gb 2),
                polyColRaw 3 2 s g0 (gb 3), polyColRaw 3 2 s g1 (gb 3)] =
               [v32 2 0, v32 1 0, v32 0 2, v32 0 1, v32 2 2, v32 1 1, v32 2 1, v32 1 2] := by
      simp only [polyColRaw, g0, g1, gb, hv_add]
      have h11 : (1 : ZMod 3) + 1 = 2 := by decide
      have h22 : (2 : ZMod 3) + 2 = 1 := by decide
      have h0a : ∀ x : ZMod 3, (0 : ZMod 3) + x = x := zero_add
      have hv0 : v32 0 0 = 0 := by funext k; fin_cases k <;> rfl
      simp [hv0, h11, h22, h0a, hv_add]
    rw [heq]
    have hinj : Function.Injective (fun p : ZMod 3 × ZMod 3 => v32 p.1 p.2) := by
      intro p₁ p₂ h
      exact Prod.ext (by simpa [v32] using congrFun h 0) (by simpa [v32] using congrFun h 1)
    have hn : ([((2 : ZMod 3), (0 : ZMod 3)), (1, 0), (0, 2), (0, 1), (2, 2), (1, 1), (2, 1), (1, 2)] :
        List (ZMod 3 × ZMod 3)).Nodup := by decide
    have hmap := hn.map hinj
    simpa only [List.map_cons, List.map_nil] using hmap
  have hcols : [c.color (eV.symm g0) (eV.symm (gb 0)), c.color (eV.symm g1) (eV.symm (gb 0)),
                c.color (eV.symm g0) (eV.symm (gb 1)), c.color (eV.symm g1) (eV.symm (gb 1)),
                c.color (eV.symm g0) (eV.symm (gb 2)), c.color (eV.symm g1) (eV.symm (gb 2)),
                c.color (eV.symm g0) (eV.symm (gb 3)), c.color (eV.symm g1) (eV.symm (gb 3))].Nodup := by
    have hmap := hcol_raw.map (colEquiv 3 2).injective
    simpa [c, polygonBlowupColoring, eV, List.map_cons, List.map_nil] using hmap
  exact hasRainbow_K24_of_four_cherries c (eV.symm g0) (eV.symm g1) (fun j => eV.symm (gb j)) hverts hcols

/-! ### Section 2: `𝔽₃²` Arithmetic on `Fin 9`, Link C, and Link D -/

/-- Addition in `𝔽₃²` encoded on `Fin 9` (`a ↦ (a / 3, a % 3)`). -/
def f32Add (a b : Fin 9) : Fin 9 :=
  ⟨3 * ((a.val / 3 + b.val / 3) % 3) + ((a.val % 3 + b.val % 3) % 3), by omega⟩

/-- Negation in `𝔽₃²` (`-a = a + a`). -/
def f32Neg (a : Fin 9) : Fin 9 := f32Add a a

/-- Subtraction in `𝔽₃²`. -/
def f32Sub (a b : Fin 9) : Fin 9 := f32Add a (f32Neg b)

/-- Scalar multiplication by `Fin 3` in `𝔽₃²`. -/
def f32Smul (c : Fin 3) (a : Fin 9) : Fin 9 :=
  match c.val with
  | 0 => 0
  | 1 => a
  | _ => f32Neg a

/-- Membership in the `𝔽₃`-span `⟨d⟩ = {0, d, -d}`. -/
def f32InSpan (d v : Fin 9) : Prop :=
  v = 0 ∨ v = d ∨ v = f32Neg d

instance (d v : Fin 9) : Decidable (f32InSpan d v) := by
  unfold f32InSpan; infer_instance

lemma f32Add_comm (a b : Fin 9) : f32Add a b = f32Add b a := by
  revert a b; decide

lemma f32Add_assoc (a b c : Fin 9) : f32Add (f32Add a b) c = f32Add a (f32Add b c) := by
  revert a b c; decide

lemma f32Add_zero (a : Fin 9) : f32Add a 0 = a := by
  revert a; decide

lemma f32Zero_add (a : Fin 9) : f32Add 0 a = a := by
  revert a; decide

lemma f32Add_neg_self (a : Fin 9) : f32Add a (f32Neg a) = 0 := by
  revert a; decide

lemma f32Add_sub_cancel (a b : Fin 9) : f32Add a (f32Sub b a) = b := by
  revert a b; decide

lemma f32Sub_add_cancel (a b : Fin 9) : f32Sub (f32Add a b) b = a := by
  revert a b; decide

lemma f32Sub_self (a : Fin 9) : f32Sub a a = 0 := by
  revert a; decide

lemma f32Sub_eq_zero_iff (a b : Fin 9) : f32Sub a b = 0 ↔ a = b := by
  revert a b; decide

lemma f32Add_left_injective (a : Fin 9) : Function.Injective (f32Add a) := by
  intro x y h; revert a x y h; decide

lemma f32Add_right_injective (b : Fin 9) : Function.Injective (fun x => f32Add x b) := by
  intro x y h; revert b x y h; decide

lemma f32InSpan_add_iff (d v : Fin 9) : f32InSpan d (f32Add d v) ↔ f32InSpan d v := by
  revert d v; decide

lemma f32Add_ord3 (a : Fin 9) : f32Add (f32Add a a) a = 0 := by
  revert a; decide

lemma f32Sub_add_shift (u a b k : Fin 9) :
    f32Sub (f32Add u b) k = f32Add (f32Sub u a) (f32Sub (f32Add a b) k) := by
  revert u a b k; decide

/-- Normalized row 1 of a symmetric `(3,3,3)` `9 × 9` Latin square. -/
def row1Norm (j : Fin 9) : Fin 9 := f32Add 1 j

/-- The 3 explicit normalized symmetric `(3,3,3)` `9 × 9` Latin squares (`k ∈ Fin 3`). -/
def linkCEquiv (k : Fin 3) (x : Fin 9) : Fin 9 :=
  if x.val < 6 then x
  else ⟨6 + (x.val - 6 + (3 - k.val)) % 3, by omega⟩

def linkCEquivInv (k : Fin 3) (x : Fin 9) : Fin 9 :=
  if x.val < 6 then x
  else ⟨6 + (x.val - 6 + k.val) % 3, by omega⟩

def linkCTab (k : Fin 3) (i j : Fin 9) : Fin 9 :=
  linkCEquivInv k (f32Add (linkCEquiv k i) (linkCEquiv k j))

/-- Predicate defining a normalized symmetric `9 × 9` Latin square whose every row transition
`π_{i,j}` (`i ≠ j`) has `π³ = id` (and no fixed points by column injectivity, hence cycle type `(3,3,3)`). -/
def IsNormSymm333Latin (L : Fin 9 → Fin 9 → Fin 9) : Prop :=
  (∀ i j, L i j = L j i) ∧
  (∀ i, Function.Injective (L i)) ∧
  (∀ j, L 0 j = j) ∧
  (∀ j, L 1 j = row1Norm j) ∧
  (∀ i j : Fin 9, i ≠ j → ∀ k : Fin 9, ∃ k₁ k₂ : Fin 9,
    L i k₁ = L j k ∧ L i k₂ = L j k₁ ∧ L i k = L j k₂)

private lemma linkCTab_eq_of_canon {L : Fin 9 → Fin 9 → Fin 9}
    (hsym : ∀ i j, L i j = L j i)
    (hinj : ∀ i, Function.Injective (L i))
    (hr0 : ∀ j, L 0 j = j)
    (hr1 : ∀ j, L 1 j = f32Add 1 j)
    (htr : ∀ i j : Fin 9, i ≠ j → ∀ k : Fin 9, ∃ k₁ k₂ : Fin 9,
      L i k₁ = L j k ∧ L i k₂ = L j k₁ ∧ L i k = L j k₂)
    (hr3 : ∀ j, L 3 j = f32Add 3 j) :
    ∀ i j, L i j = f32Add i j := by
  have hord3 : ∀ j : Fin 9, j ≠ 0 → ∀ x : Fin 9, L j (L j (L j x)) = x := by
    intro j hj x
    rcases htr 0 j hj.symm x with ⟨k₁, k₂, h1, h2, h3⟩
    rw [hr0] at h1 h2 h3; rw [← h1, ← h2, ← h3]
  have hcyc : ∀ (i j : Fin 9), i ≠ j → ∀ k k₁ k₂ : Fin 9,
      L i k₁ = L j k → L i k₂ = L j k₁ → L j k₂ = L i k := by
    intro i j hij k k₁ k₂ h1 h2
    rcases htr i j hij k with ⟨a₁, a₂, ha1, ha2, ha3⟩
    have e1 : a₁ = k₁ := hinj i (ha1.trans h1.symm); subst e1
    have e2 : a₂ = k₂ := hinj i (ha2.trans h2.symm); subst e2
    exact ha3.symm
  -- Known rows 0, 1, 3 (plus symmetric columns 0, 1, 3).
  have l20 : L 2 0 = 2 := by rw [hsym 2 0, hr0]
  have l21 : L 2 1 = 0 := by rw [hsym 2 1, hr1]; decide
  have l23 : L 2 3 = 5 := by rw [hsym 2 3, hr3]; decide
  have l40 : L 4 0 = 4 := by rw [hsym 4 0, hr0]
  have l41 : L 4 1 = 5 := by rw [hsym 4 1, hr1]; decide
  have l43 : L 4 3 = 7 := by rw [hsym 4 3, hr3]; decide
  have l50 : L 5 0 = 5 := by rw [hsym 5 0, hr0]
  have l51 : L 5 1 = 3 := by rw [hsym 5 1, hr1]; decide
  have l53 : L 5 3 = 8 := by rw [hsym 5 3, hr3]; decide
  have l60 : L 6 0 = 6 := by rw [hsym 6 0, hr0]
  have l61 : L 6 1 = 7 := by rw [hsym 6 1, hr1]; decide
  have l63 : L 6 3 = 0 := by rw [hsym 6 3, hr3]; decide
  have l70 : L 7 0 = 7 := by rw [hsym 7 0, hr0]
  have l71 : L 7 1 = 8 := by rw [hsym 7 1, hr1]; decide
  have l73 : L 7 3 = 1 := by rw [hsym 7 3, hr3]; decide
  have l80 : L 8 0 = 8 := by rw [hsym 8 0, hr0]
  have l81 : L 8 1 = 6 := by rw [hsym 8 1, hr1]; decide
  have l83 : L 8 3 = 2 := by rw [hsym 8 3, hr3]; decide
  -- Round 1a: 5 one-line `hord3` deductions
  have l22 : L 2 2 = 1 := by
    have h := hord3 2 (by decide) 1; rw [l21, l20] at h; exact h
  have l58 : L 5 8 = 1 := by have h := hord3 5 (by decide) 1; rw [l51, l53] at h; exact h
  have l66 : L 6 6 = 3 := by
    have h := hord3 6 (by decide) 3; rw [l63, l60] at h; exact h
  have l78 : L 7 8 = 3 := by have h := hord3 7 (by decide) 3; rw [l73, l71] at h; exact h
  have l85 : L 8 5 = 1 := by rw [hsym 8 5, l58]
  have l86 : L 8 6 = 5 := by have h := hord3 8 (by decide) 5; rw [l85, l81] at h; exact h
  have l87 : L 8 7 = 3 := by rw [hsym 8 7, l78]
  have l82 : L 8 2 = 7 := by have h := hord3 8 (by decide) 7; rw [l87, l83] at h; exact h
  have l68 : L 6 8 = 5 := by rw [hsym 6 8, l86]
  have l28 : L 2 8 = 7 := by rw [hsym 2 8, l82]
  -- Round 1b: 15 one-line `hcyc` deductions
  have l46 : L 4 6 = 1 := hcyc 1 4 (by decide) 0 3 6 (by rw [hr1, l40]; decide) (by rw [hr1, l43]; decide) |>.trans (by rw [hr1]; decide)
  have l64 : L 6 4 = 1 := by rw [hsym 6 4, l46]
  have l54 : L 5 4 = 6 := (hcyc 1 5 (by decide) 8 0 4 (by rw [hr1, l58]; decide) (by rw [hr1, l50]; decide)).trans (by rw [hr1]; decide)
  have l45 : L 4 5 = 6 := by rw [hsym 4 5, l54]
  have l65 : L 6 5 = 2 := (hcyc 1 6 (by decide) 1 6 5 (by rw [hr1, l61]; decide) (by rw [hr1, l66]; decide)).trans (by rw [hr1]; decide)
  have l56 : L 5 6 = 2 := by rw [hsym 5 6, l65]
  have l76 : L 7 6 = 4 := (hcyc 1 7 (by decide) 3 0 6 (by rw [hr1, l73]; decide) (by rw [hr1, l70]; decide)).trans (by rw [hr1]; decide)
  have l67 : L 6 7 = 4 := by rw [hsym 6 7, l76]
  have l84 : L 8 4 = 0 := (hcyc 1 8 (by decide) 2 6 4 (by rw [hr1, l82]; decide) (by rw [hr1, l86]; decide)).trans (by rw [hr1]; decide)
  have l48 : L 4 8 = 0 := by rw [hsym 4 8, l84]
  have l88 : L 8 8 = 4 := (hcyc 1 8 (by decide) 3 1 8 (by rw [hr1, l83]; decide) (by rw [hr1, l81]; decide)).trans (by rw [hr1]; decide)
  have l24 : L 2 4 = 3 := (hcyc 3 2 (by decide) 0 8 4 (by rw [hr3, l20]; decide) (by rw [hr3, l28]; decide)).trans (by rw [hr3]; decide)
  have l42 : L 4 2 = 3 := by rw [hsym 4 2, l24]
  have l27 : L 2 7 = 6 := (hcyc 3 2 (by decide) 3 2 7 (by rw [hr3, l23]; decide) (by rw [hr3, l22]; decide)).trans (by rw [hr3]; decide)
  have l72 : L 7 2 = 6 := by rw [hsym 7 2, l27]
  have l44 : L 4 4 = 8 := (hcyc 3 4 (by decide) 5 3 4 (by rw [hr3, l45]; decide) (by rw [hr3, l43]; decide)).trans (by rw [hr3]; decide)
  have l47 : L 4 7 = 2 := (hcyc 3 4 (by decide) 8 6 7 (by rw [hr3, l48]; decide) (by rw [hr3, l46]; decide)).trans (by rw [hr3]; decide)
  have l74 : L 7 4 = 2 := by rw [hsym 7 4, l47]
  have l52 : L 5 2 = 4 := (hcyc 3 5 (by decide) 1 0 2 (by rw [hr3, l51]; decide) (by rw [hr3, l50]; decide)).trans (by rw [hr3]; decide)
  have l25 : L 2 5 = 4 := by rw [hsym 2 5, l52]
  have l55 : L 5 5 = 7 := (hcyc 3 5 (by decide) 4 3 5 (by rw [hr3, l54]; decide) (by rw [hr3, l53]; decide)).trans (by rw [hr3]; decide)
  have l57 : L 5 7 = 0 := (hcyc 3 5 (by decide) 6 8 7 (by rw [hr3, l56]; decide) (by rw [hr3, l58]; decide)).trans (by rw [hr3]; decide)
  have l75 : L 7 5 = 0 := by rw [hsym 7 5, l57]
  have l62 : L 6 2 = 8 := (hcyc 3 6 (by decide) 5 8 2 (by rw [hr3, l65]; decide) (by rw [hr3, l68]; decide)).trans (by rw [hr3]; decide)
  have l26 : L 2 6 = 8 := by rw [hsym 2 6, l62]
  have l77 : L 7 7 = 5 := (hcyc 3 7 (by decide) 2 3 7 (by rw [hr3, l72]; decide) (by rw [hr3, l73]; decide)).trans (by rw [hr3]; decide)
  intro i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hr0, hr1, hr3,
    l20, l21, l22, l23, l24, l25, l26, l27, l28,
    l40, l41, l42, l43, l44, l45, l46, l47, l48,
    l50, l51, l52, l53, l54, l55, l56, l57, l58,
    l60, l61, l62, l63, l64, l65, l66, l67, l68,
    l70, l71, l72, l73, l74, l75, l76, l77, l78,
    l80, l81, l82, l83, l84, l85, l86, l87, l88] <;> decide

private lemma linkCEquivInv_left (k : Fin 3) (x : Fin 9) :
    linkCEquivInv k (linkCEquiv k x) = x := by revert k x; decide

private lemma linkCEquiv_left (k : Fin 3) (x : Fin 9) :
    linkCEquiv k (linkCEquivInv k x) = x := by revert k x; decide

private lemma linkCEquivInv_lt6 (k : Fin 3) (x : Fin 9) (hx : x.val < 6) :
    linkCEquivInv k x = x := by revert k x hx; decide

private lemma linkCEquiv_f32Add1 (k : Fin 3) (j : Fin 9) :
    linkCEquiv k (f32Add 1 (linkCEquivInv k j)) = f32Add 1 j := by revert k j; decide

private lemma linkCEquiv_shift (k : Fin 3) (v : Fin 9) (hv : v.val = 6 + k.val) :
    linkCEquiv k v = 6 := by revert k v hv; decide

private lemma linkCEquiv_ge6 (k : Fin 3) (v : Fin 9) (hv : 6 ≤ v.val) :
    6 ≤ (linkCEquiv k v).val := by revert k v hv; decide

private lemma linkCEquivInv_zero (k : Fin 3) :
    linkCEquivInv k (linkCEquivInv k (linkCEquivInv k 0)) = 0 := by revert k; decide

private lemma linkCEquivInv_ord3_zero (k : Fin 3) :
    linkCEquivInv k 0 = 0 := by revert k; decide

private lemma f32InSpan_iff_smul (d v : Fin 9) : f32InSpan d v ↔ ∃ c : Fin 3, v = f32Smul c d := by
  revert d v; decide

private lemma linkC_r3_2_eq_5 {L : Fin 9 → Fin 9 → Fin 9}
    (hsym : ∀ i j, L i j = L j i)
    (hinj : ∀ i, Function.Injective (L i))
    (hr0 : ∀ j, L 0 j = j)
    (hr1 : ∀ j, L 1 j = f32Add 1 j)
    (htr : ∀ i j : Fin 9, i ≠ j → ∀ k : Fin 9, ∃ k₁ k₂ : Fin 9,
      L i k₁ = L j k ∧ L i k₂ = L j k₁ ∧ L i k = L j k₂)
    (hord3 : ∀ j : Fin 9, j ≠ 0 → ∀ x : Fin 9, L j (L j (L j x)) = x)
    (hr3_0 : L 3 0 = 3) (hr3_1 : L 3 1 = 4) :
    L 3 2 = 5 := by
  have l20 : L 2 0 = 2 := by rw [hsym 2 0, hr0]
  have l21 : L 2 1 = 0 := by rw [hsym 2 1, hr1]; decide
  have l22 : L 2 2 = 1 := by have h := hord3 2 (by decide) 1; rw [l21, l20] at h; exact h
  have h23 : L 3 2 = L 2 3 := hsym 3 2
  have hne0 : L 3 2 ≠ 0 := fun h => absurd (hinj 2 ((h23.symm.trans h).trans l21.symm)) (by decide)
  have hne1 : L 3 2 ≠ 1 := fun h => absurd (hinj 2 ((h23.symm.trans h).trans l22.symm)) (by decide)
  have hne2 : L 3 2 ≠ 2 := fun h => absurd (hinj 2 ((h23.symm.trans h).trans l20.symm)) (by decide)
  have hne3 : L 3 2 ≠ 3 := fun h => absurd (hinj 3 (h.trans hr3_0.symm)) (by decide)
  have hne4 : L 3 2 ≠ 4 := fun h => absurd (hinj 3 (h.trans hr3_1.symm)) (by decide)
  by_contra hne5
  let a := L 3 2
  have ha_ge : 6 ≤ a.val := by
    have := a.isLt
    have : a.val ≠ 0 := fun h => hne0 (Fin.ext h)
    have : a.val ≠ 1 := fun h => hne1 (Fin.ext h)
    have : a.val ≠ 2 := fun h => hne2 (Fin.ext h)
    have : a.val ≠ 3 := fun h => hne3 (Fin.ext h)
    have : a.val ≠ 4 := fun h => hne4 (Fin.ext h)
    have : a.val ≠ 5 := fun h => hne5 (Fin.ext h)
    omega
  let b := L 3 3; let d := L 3 4; let e := L 3 a
  have hb0 : L 3 b = 0 := by have h := hord3 3 (by decide) 0; rw [hr3_0] at h; exact h
  have hd1 : L 3 d = 1 := by have h := hord3 3 (by decide) 1; rw [hr3_1] at h; exact h
  have he2 : L 3 e = 2 := by have h := hord3 3 (by decide) 2; exact h
  have h_not_small : ∀ x : Fin 9, (L 3 x = 0 ∨ L 3 x = 1 ∨ L 3 x = 2) → 5 ≤ x.val ∧ x ≠ a := by
    intro x hx
    have hx_ne : ∀ y : Fin 9, L 3 y ≠ L 3 x → x ≠ y := fun y h heq => h (heq ▸ rfl)
    have h0 : x ≠ 0 := hx_ne 0 (by rw [hr3_0]; rcases hx with h|h|h <;> rw [h] <;> decide)
    have h1 : x ≠ 1 := hx_ne 1 (by rw [hr3_1]; rcases hx with h|h|h <;> rw [h] <;> decide)
    have h2 : x ≠ 2 := hx_ne 2 (by
      have : L 3 2 = a := rfl
      rw [this]; rcases hx with h|h|h <;> rw [h] <;> [exact hne0; exact hne1; exact hne2])
    have h3 : x ≠ 3 := hx_ne 3 (fun h => by
      have := hord3 3 (by decide) 0; rw [hr3_0, h] at this
      rcases hx with h'|h'|h' <;> rw [h'] at this
      · rw [hr3_0] at this; exact absurd this (by decide)
      · rw [hr3_1] at this; exact absurd this (by decide)
      · exact hne0 this)
    have h4 : x ≠ 4 := hx_ne 4 (fun h => by
      have := hord3 3 (by decide) 1; rw [hr3_1, h] at this
      rcases hx with h'|h'|h' <;> rw [h'] at this
      · rw [hr3_0] at this; exact absurd this (by decide)
      · rw [hr3_1] at this; exact absurd this (by decide)
      · exact hne1 this)
    have ha' : x ≠ a := hx_ne a (fun h => by
      have := hord3 3 (by decide) 2
      have h2a : L 3 2 = a := rfl
      rw [h2a, h] at this
      rcases hx with h'|h'|h' <;> rw [h'] at this
      · rw [hr3_0] at this; exact absurd this (by decide)
      · rw [hr3_1] at this; exact absurd this (by decide)
      · exact hne2 this)
    refine ⟨?_, ha'⟩
    have := x.isLt
    have : x.val ≠ 0 := fun h => h0 (Fin.ext h)
    have : x.val ≠ 1 := fun h => h1 (Fin.ext h)
    have : x.val ≠ 2 := fun h => h2 (Fin.ext h)
    have : x.val ≠ 3 := fun h => h3 (Fin.ext h)
    have : x.val ≠ 4 := fun h => h4 (Fin.ext h)
    omega
  have hb_s := h_not_small b (Or.inl hb0)
  have hd_s := h_not_small d (Or.inr (Or.inl hd1))
  have he_s := h_not_small e (Or.inr (Or.inr he2))
  have hbd : b ≠ d := fun h => by have := congrArg (L 3) h; rw [hb0, hd1] at this; revert this; decide
  have hbe : b ≠ e := fun h => by have := congrArg (L 3) h; rw [hb0, he2] at this; revert this; decide
  have hde : d ≠ e := fun h => by have := congrArg (L 3) h; rw [hd1, he2] at this; revert this; decide
  have h5_in : (5 : Fin 9) = b ∨ (5 : Fin 9) = d ∨ (5 : Fin 9) = e := by
    have := b.isLt; have := d.isLt; have := e.isLt; have := a.isLt
    have : b.val ≠ d.val := Fin.val_ne_of_ne hbd
    have : b.val ≠ e.val := Fin.val_ne_of_ne hbe
    have : d.val ≠ e.val := Fin.val_ne_of_ne hde
    have : b.val ≠ a.val := Fin.val_ne_of_ne hb_s.2
    have : d.val ≠ a.val := Fin.val_ne_of_ne hd_s.2
    have : e.val ≠ a.val := Fin.val_ne_of_ne he_s.2
    by_contra hn; push Not at hn
    have : b.val ≠ 5 := fun h => hn.1 (Fin.ext h).symm
    have : d.val ≠ 5 := fun h => hn.2.1 (Fin.ext h).symm
    have : e.val ≠ 5 := fun h => hn.2.2 (Fin.ext h).symm
    omega
  rcases htr 1 3 (by decide) 0 with ⟨k₁, k₂, h1, h2, h3⟩
  rw [hr3_0, hr1] at h1
  have hk1 : k₁ = 5 := by
    have : ∀ x : Fin 9, f32Add 1 x = 3 → x = 5 := by decide
    exact this k₁ h1
  subst hk1
  rw [hr1] at h2 h3
  have h3_1 : L 3 k₂ = 1 := h3.symm.trans (by decide)
  rcases h5_in with h5 | h5 | h5
  · rw [← h5] at hb0; rw [hb0] at h2
    have hk2 : k₂ = 2 := by
      have : ∀ x : Fin 9, f32Add 1 x = 0 → x = 2 := by decide
      exact this k₂ h2
    rw [hk2] at h3_1; exact hne1 h3_1
  · rw [← h5] at hd1; rw [hd1] at h2
    have hk2 : k₂ = 0 := by
      have : ∀ x : Fin 9, f32Add 1 x = 1 → x = 0 := by decide
      exact this k₂ h2
    rw [hk2] at h3_1; rw [hr3_0] at h3_1; revert h3_1; decide
  · rw [← h5] at he2; rw [he2] at h2
    have hk2 : k₂ = 1 := by
      have : ∀ x : Fin 9, f32Add 1 x = 2 → x = 1 := by decide
      exact this k₂ h2
    rw [hk2] at h3_1; rw [hr3_1] at h3_1; revert h3_1; decide

/-- **Canonical Link C Theorem (`∀ L`):** Every normalized symmetric `9 × 9` Latin square
whose row transitions all satisfy `π³ = id` (exact cycle type `(3,3,3)`) MUST equal one of
the 3 explicit tables `linkCTab 0`, `linkCTab 1`, `linkCTab 2`! -/
theorem linkC_symm_333_latin_unique (L : Fin 9 → Fin 9 → Fin 9)
    (hL : IsNormSymm333Latin L) :
    ∃ k : Fin 3, ∀ i j : Fin 9, L i j = linkCTab k i j := by
  rcases hL with ⟨hsym, hinj, hr0, hr1, htr⟩
  have hord3 : ∀ j : Fin 9, j ≠ 0 → ∀ x : Fin 9, L j (L j (L j x)) = x := by
    intro j hj x
    rcases htr 0 j hj.symm x with ⟨k₁, k₂, h1, h2, h3⟩
    rw [hr0] at h1 h2 h3; rw [← h1, ← h2, h3]
  have hr3_0 : L 3 0 = 3 := by rw [hsym 3 0, hr0]
  have hr3_1 : L 3 1 = 4 := by rw [hsym 3 1, hr1]; decide
  have hr3_2 : L 3 2 = 5 := linkC_r3_2_eq_5 hsym hinj hr0 hr1 htr hord3 hr3_0 hr3_1
  have hr3_in678 : ∀ a : Fin 9, (a = 3 ∨ a = 4 ∨ a = 5) → 6 ≤ (L 3 a).val := by
    intro a ha
    have hv := (L 3 a).isLt
    by_contra hlt
    have hcases : (L 3 a).val = 0 ∨ (L 3 a).val = 1 ∨ (L 3 a).val = 2 ∨
                  (L 3 a).val = 3 ∨ (L 3 a).val = 4 ∨ (L 3 a).val = 5 := by omega
    rcases hcases with h|h|h|h|h|h
    · have he : L 3 a = 0 := Fin.ext h
      rcases ha with rfl | rfl | rfl
      · have := hord3 3 (by decide) 0; rw [hr3_0, he, hr3_0] at this; revert this; decide
      · have := hord3 3 (by decide) 1; rw [hr3_1, he, hr3_0] at this; revert this; decide
      · have := hord3 3 (by decide) 2; rw [hr3_2, he, hr3_0] at this; revert this; decide
    · have he : L 3 a = 1 := Fin.ext h
      rcases ha with rfl | rfl | rfl
      · have := hord3 3 (by decide) 0; rw [hr3_0, he, hr3_1] at this; revert this; decide
      · have := hord3 3 (by decide) 1; rw [hr3_1, he, hr3_1] at this; revert this; decide
      · have := hord3 3 (by decide) 2; rw [hr3_2, he, hr3_1] at this; revert this; decide
    · have he : L 3 a = 2 := Fin.ext h
      rcases ha with rfl | rfl | rfl
      · have := hord3 3 (by decide) 0; rw [hr3_0, he, hr3_2] at this; revert this; decide
      · have := hord3 3 (by decide) 1; rw [hr3_1, he, hr3_2] at this; revert this; decide
      · have := hord3 3 (by decide) 2; rw [hr3_2, he, hr3_2] at this; revert this; decide
    · exact absurd (hinj 3 ((Fin.ext h).trans hr3_0.symm)) (by rcases ha with rfl|rfl|rfl <;> decide)
    · exact absurd (hinj 3 ((Fin.ext h).trans hr3_1.symm)) (by rcases ha with rfl|rfl|rfl <;> decide)
    · exact absurd (hinj 3 ((Fin.ext h).trans hr3_2.symm)) (by rcases ha with rfl|rfl|rfl <;> decide)
  have h33_ge : 6 ≤ (L 3 3).val := hr3_in678 3 (Or.inl rfl)
  let k : Fin 3 := ⟨(L 3 3).val - 6, by have := (L 3 3).isLt; omega⟩
  let e := linkCEquiv k
  let eI := linkCEquivInv k
  have he_inv : ∀ x : Fin 9, eI (e x) = x := linkCEquivInv_left k
  have he_inv' : ∀ x : Fin 9, e (eI x) = x := linkCEquiv_left k
  let L' : Fin 9 → Fin 9 → Fin 9 := fun i j => e (L (eI i) (eI j))
  have hL'_sym : ∀ i j, L' i j = L' j i := fun i j => by simp [L', hsym]
  have hL'_inj : ∀ i, Function.Injective (L' i) := fun i x y h => by
    have h1 := congrArg eI h; simp only [L', he_inv] at h1
    have h2 := hinj (eI i) h1
    have h3 := congrArg e h2; simpa [he_inv'] using h3
  have hL'_r0 : ∀ j, L' 0 j = j := fun j => by
    change e (L (eI 0) (eI j)) = j
    rw [show eI 0 = 0 from linkCEquivInv_lt6 k 0 (by decide), hr0]
    exact he_inv' j
  have hL'_r1 : ∀ j, L' 1 j = f32Add 1 j := fun j => by
    change e (L (eI 1) (eI j)) = f32Add 1 j
    rw [show eI 1 = 1 from linkCEquivInv_lt6 k 1 (by decide), hr1]
    exact linkCEquiv_f32Add1 k j
  have hL'_tr : ∀ i j : Fin 9, i ≠ j → ∀ x : Fin 9, ∃ x₁ x₂ : Fin 9,
      L' i x₁ = L' j x ∧ L' i x₂ = L' j x₁ ∧ L' i x = L' j x₂ := by
    intro i j hij x
    have hne : eI i ≠ eI j := fun h => hij (by have := congrArg e h; simpa [he_inv'] using this)
    rcases htr (eI i) (eI j) hne (eI x) with ⟨a₁, a₂, h1, h2, h3⟩
    exact ⟨e a₁, e a₂, by simp [L', he_inv, h1], by simp [L', he_inv, h2], by simp [L', he_inv, h3]⟩
  have hL'_30 : L' 3 0 = 3 := by rw [hL'_sym 3 0, hL'_r0]
  have hL'_31 : L' 3 1 = 4 := by rw [hL'_sym 3 1, hL'_r1]; decide
  have hL'_ord3 : ∀ j : Fin 9, j ≠ 0 → ∀ x : Fin 9, L' j (L' j (L' j x)) = x := by
    intro j hj x; rcases hL'_tr 0 j hj.symm x with ⟨a₁, a₂, h1, h2, h3⟩
    rw [hL'_r0] at h1 h2 h3; rw [← h1, ← h2, ← h3]
  have hL'_32 : L' 3 2 = 5 := linkC_r3_2_eq_5 hL'_sym hL'_inj hL'_r0 hL'_r1 hL'_tr hL'_ord3 hL'_30 hL'_31
  have hL'_33 : L' 3 3 = 6 := by
    change e (L (eI 3) (eI 3)) = 6
    rw [show eI 3 = 3 from linkCEquivInv_lt6 k 3 (by decide)]
    exact linkCEquiv_shift k (L 3 3) (by dsimp [k]; omega)
  have hL'_6 : L' 3 6 = 0 := by have := hL'_ord3 3 (by decide) 0; rw [hL'_30, hL'_33] at this; exact this
  have hL'_4_ge : 6 ≤ (L' 3 4).val := by
    change 6 ≤ (e (L (eI 3) (eI 4))).val
    rw [show eI 3 = 3 from linkCEquivInv_lt6 k 3 (by decide),
        show eI 4 = 4 from linkCEquivInv_lt6 k 4 (by decide)]
    exact linkCEquiv_ge6 k (L 3 4) (hr3_in678 4 (Or.inr (Or.inl rfl)))
  have hL'_5_ge : 6 ≤ (L' 3 5).val := by
    change 6 ≤ (e (L (eI 3) (eI 5))).val
    rw [show eI 3 = 3 from linkCEquivInv_lt6 k 3 (by decide),
        show eI 5 = 5 from linkCEquivInv_lt6 k 5 (by decide)]
    exact linkCEquiv_ge6 k (L 3 5) (hr3_in678 5 (Or.inr (Or.inr rfl)))
  have hL'_34 : L' 3 4 = 7 := by
    have hne6 : L' 3 4 ≠ 6 := fun h => by have := hL'_inj 3 (h.trans hL'_33.symm); revert this; decide
    have hlt := (L' 3 4).isLt
    by_cases h7 : (L' 3 4).val = 7
    · exact Fin.ext h7
    · exfalso
      have h8 : L' 3 4 = 8 := Fin.ext (by have : (L' 3 4).val ≠ 6 := fun hc => hne6 (Fin.ext hc); omega)
      have hL'_35 : L' 3 5 = 7 := Fin.ext (by
        have hne6' : L' 3 5 ≠ 6 := fun h => by have := hL'_inj 3 (h.trans hL'_33.symm); revert this; decide
        have hne8' : L' 3 5 ≠ 8 := fun h => by have := hL'_inj 3 (h.trans h8.symm); revert this; decide
        have : (L' 3 5).val ≠ 6 := fun hc => hne6' (Fin.ext hc)
        have : (L' 3 5).val ≠ 8 := fun hc => hne8' (Fin.ext hc)
        have := (L' 3 5).isLt; omega)
      rcases hL'_tr 1 3 (by decide) 0 with ⟨a₁, a₂, ha1, ha2, ha3⟩
      have ea1 : a₁ = 5 := hL'_inj 1 (by rw [ha1, hL'_30, hL'_r1]; decide)
      subst ea1
      have ea2 : a₂ = 6 := hL'_inj 1 (by rw [ha2, hL'_35, hL'_r1]; decide)
      subst ea2
      rw [hL'_r1, hL'_6] at ha3
      revert ha3; decide
  have hL'_35 : L' 3 5 = 8 := by
    have hne6 : L' 3 5 ≠ 6 := fun h => by have := hL'_inj 3 (h.trans hL'_33.symm); revert this; decide
    have hne7 : L' 3 5 ≠ 7 := fun h => by have := hL'_inj 3 (h.trans hL'_34.symm); revert this; decide
    have : (L' 3 5).val ≠ 6 := fun hc => hne6 (Fin.ext hc)
    have : (L' 3 5).val ≠ 7 := fun hc => hne7 (Fin.ext hc)
    have := (L' 3 5).isLt; exact Fin.ext (by omega)
  have hL'_7 : L' 3 7 = 1 := by have := hL'_ord3 3 (by decide) 1; rw [hL'_31, hL'_34] at this; exact this
  have hL'_8 : L' 3 8 = 2 := by have := hL'_ord3 3 (by decide) 2; rw [hL'_32, hL'_35] at this; exact this
  have hL'_r3 : ∀ j, L' 3 j = f32Add 3 j := fun j => by
    fin_cases j
    · exact hL'_30
    · exact hL'_31
    · exact hL'_32
    · exact hL'_33
    · exact hL'_34
    · exact hL'_35
    · exact hL'_6
    · exact hL'_7
    · exact hL'_8
  have hcanon := linkCTab_eq_of_canon hL'_sym hL'_inj hL'_r0 hL'_r1 hL'_tr hL'_r3
  refine ⟨k, fun i j => ?_⟩
  have h := hcanon (e i) (e j)
  simp only [L', he_inv] at h
  have h2 := congrArg eI h
  simpa [he_inv, linkCTab, e, eI] using h2

/-- All 3 normalized symmetric `(3,3,3)` `9 × 9` Latin squares are associative, commutative,
order-3 (`x + x + x = 0`), and isomorphic to `𝔽₃²`. -/
theorem linkC_all_assoc_ord3 (k : Fin 3) :
    (∀ x y z : Fin 9, linkCTab k (linkCTab k x y) z = linkCTab k x (linkCTab k y z)) ∧
    (∀ x y : Fin 9, linkCTab k x y = linkCTab k y x) ∧
    (∀ x : Fin 9, linkCTab k (linkCTab k x x) x = 0) ∧
    (∃ e : Fin 9 ≃ Fin 9, ∀ x y : Fin 9, e (linkCTab k x y) = f32Add (e x) (e y)) := by
  let e : Fin 9 ≃ Fin 9 := ⟨linkCEquiv k, linkCEquivInv k, linkCEquivInv_left k, linkCEquiv_left k⟩
  refine ⟨?_, ?_, ?_, ⟨e, fun x y => by simp [linkCTab, e, linkCEquiv_left k]⟩⟩
  · intro x y z; simp only [linkCTab, linkCEquiv_left k, f32Add_assoc]
  · intro x y; simp only [linkCTab, f32Add_comm]
  · intro x; simp only [linkCTab, linkCEquiv_left k, f32Add_ord3, linkCEquivInv_ord3_zero k]

private lemma f32Sub_zero (x : Fin 9) : f32Sub x 0 = x := by revert x; decide
private lemma f32Sub_add_left (r d : Fin 9) : f32Sub (f32Add r d) r = d := by revert r d; decide
private lemma f32Add_ne_self_1 (r : Fin 9) : r ≠ f32Add r 1 := by revert r; decide
private lemma f32Add_ne_self_3 (r : Fin 9) : r ≠ f32Add r 3 := by revert r; decide
private lemma f32_sub_cancel_mid (x y z : Fin 9) : f32Sub (f32Sub x z) (f32Sub y z) = f32Sub x y := by
  revert x y z; decide
private lemma f32_pin (c : Fin 3) (rr fr : Fin 9) :
    f32InSpan rr fr →
    f32InSpan (f32Sub rr 1) (f32Sub fr (f32Smul c 1)) →
    f32InSpan (f32Sub rr 3) (f32Sub fr (f32Smul c 3)) →
    fr = f32Smul c rr := by revert c rr fr; decide
private lemma f32_span_inter_zero (x y z w : Fin 9) :
    f32InSpan 1 (f32Sub z x) → f32InSpan 1 (f32Sub z y) →
    f32InSpan 3 (f32Sub w x) → f32InSpan 3 (f32Sub w y) → x = y := by revert x y z w; decide
private lemma f32_c_eq (c₁ c₂ : Fin 3) :
    f32InSpan (f32Sub 3 1) (f32Sub (f32Smul c₂ 3) (f32Smul c₁ 1)) → c₁ = c₂ := by revert c₁ c₂; decide

/-- **Link D (Single-Valued `𝔽₃²` Affine Rigidity):**
If `f 0 = 0` and `f(s) - f(r) ∈ ⟨s - r⟩` for all `r, s ∈ 𝔽₃²`, then `f(r) = c • r` for some `c ∈ 𝔽₃`. -/
theorem linkD_affine_rigidity_single (f : Fin 9 → Fin 9) (hf0 : f 0 = 0)
    (hspan : ∀ r s : Fin 9, f32InSpan (f32Sub s r) (f32Sub (f s) (f r))) :
    ∃ c : Fin 3, ∀ r : Fin 9, f r = f32Smul c r := by
  have h1 : f32InSpan 1 (f 1) := by
    have h := hspan 0 1; rw [hf0, f32Sub_zero 1, f32Sub_zero (f 1)] at h; exact h
  have h3 : f32InSpan 3 (f 3) := by
    have h := hspan 0 3; rw [hf0, f32Sub_zero 3, f32Sub_zero (f 3)] at h; exact h
  have h13 : f32InSpan (f32Sub 3 1) (f32Sub (f 3) (f 1)) := hspan 1 3
  rcases (f32InSpan_iff_smul 1 (f 1)).mp h1 with ⟨c₁, hc₁⟩
  rcases (f32InSpan_iff_smul 3 (f 3)).mp h3 with ⟨c₂, hc₂⟩
  rw [hc₁, hc₂] at h13
  have hc_eq : c₁ = c₂ := f32_c_eq c₁ c₂ h13
  subst hc_eq
  refine ⟨c₁, fun r => ?_⟩
  have hr0 := hspan 0 r; rw [hf0, f32Sub_zero r, f32Sub_zero (f r)] at hr0
  have hr1 := hspan 1 r; rw [hc₁] at hr1
  have hr3 := hspan 3 r; rw [hc₂] at hr3
  exact f32_pin c₁ r (f r) hr0 hr1 hr3

/-- **Link D (Multi-Valued Collapse):**
If `S : Fin 9 → Finset (Fin 9)` is everywhere nonempty and cross-coset clean
(`r ≠ s, a ∈ S r, b ∈ S s ⇒ b - a ∈ ⟨s - r⟩`), then `S r = {a₀ + c • r}` for unique `a₀, c`. -/
theorem linkD_affine_rigidity_multi (S : Fin 9 → Finset (Fin 9))
    (hne : ∀ r : Fin 9, (S r).Nonempty)
    (hcross : ∀ r s : Fin 9, r ≠ s → ∀ a ∈ S r, ∀ b ∈ S s, f32InSpan (f32Sub s r) (f32Sub b a)) :
    ∃ (a₀ : Fin 9) (c : Fin 3), ∀ r : Fin 9, S r = {f32Add a₀ (f32Smul c r)} := by
  have hsub_single : ∀ r : Fin 9, ∀ a₁ ∈ S r, ∀ a₂ ∈ S r, a₁ = a₂ := by
    intro r a₁ ha₁ a₂ ha₂
    let s₁ := f32Add r 1
    let s₂ := f32Add r 3
    have hs1 : r ≠ s₁ := f32Add_ne_self_1 r
    have hs2 : r ≠ s₂ := f32Add_ne_self_3 r
    rcases hne s₁ with ⟨b₁, hb₁⟩
    rcases hne s₂ with ⟨b₂, hb₂⟩
    have h1a := hcross r s₁ hs1 a₁ ha₁ b₁ hb₁
    have h1b := hcross r s₁ hs1 a₂ ha₂ b₁ hb₁
    have h2a := hcross r s₂ hs2 a₁ ha₁ b₂ hb₂
    have h2b := hcross r s₂ hs2 a₂ ha₂ b₂ hb₂
    rw [f32Sub_add_left r 1] at h1a h1b
    rw [f32Sub_add_left r 3] at h2a h2b
    exact f32_span_inter_zero a₁ a₂ b₁ b₂ h1a h1b h2a h2b
  choose f hf using hne
  let a₀ := f 0
  let g : Fin 9 → Fin 9 := fun r => f32Sub (f r) a₀
  have hg0 : g 0 = 0 := f32Sub_self a₀
  have hgsub : ∀ r s : Fin 9, f32Sub (g s) (g r) = f32Sub (f s) (f r) :=
    fun r s => f32_sub_cancel_mid (f s) (f r) a₀
  have hgspan : ∀ r s : Fin 9, f32InSpan (f32Sub s r) (f32Sub (g s) (g r)) := by
    intro r s
    rw [hgsub r s]
    by_cases hrs : r = s
    · subst hrs; rw [f32Sub_self, f32Sub_self]; exact Or.inl rfl
    · exact hcross r s hrs (f r) (hf r) (f s) (hf s)
  rcases linkD_affine_rigidity_single g hg0 hgspan with ⟨c, hc⟩
  refine ⟨a₀, c, fun r => ?_⟩
  have hfr : f r = f32Add a₀ (f32Smul c r) := by
    have h := hc r; dsimp [g] at h
    rw [← h, f32Add_sub_cancel]
  ext x; simp only [mem_singleton]
  exact ⟨fun hx => (hsub_single r x hx (f r) (hf r)).trans hfr, fun hx => hx ▸ hfr ▸ hf r⟩

/-- **Link D (`+1` Apex Extension Impossible, `∀ t ≥ 1`):**
Any balanced `9`-coloring of `K_{9t+1}` containing a `9`-part bulk `B : Fin 9 → Finset (Fin (9*t+1))`
of pairwise disjoint size-`t` parts colored by `f32Add u v` MUST contain a rainbow `K_{2,4}`! -/
theorem linkD_no_plus_one_extension {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t) (B : Fin 9 → Finset (Fin (9 * t + 1)))
    (hcard : ∀ u : Fin 9, (B u).card = t)
    (hdisj : ∀ u v : Fin 9, u ≠ v → Disjoint (B u) (B v))
    (hcol : ∀ u v : Fin 9, ∀ x ∈ B u, ∀ y ∈ B v, x ≠ y → c.color x y = f32Add u v) :
    HasRainbow c (graphK2r 4) := by
  let U : Finset (Fin (9 * t + 1)) := Finset.univ.biUnion B
  have hU_card : U.card = 9 * t := by
    rw [Finset.card_biUnion (fun u _ v _ h => hdisj u v h)]
    simp [hcard, Finset.sum_const, smul_eq_mul]
  have hcompl_card : (Finset.univ \ U).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
      Finset.card_univ, Fintype.card_fin, hU_card]
    omega
  rcases Finset.card_eq_one.mp hcompl_card with ⟨apex, hapex_eq⟩
  have hapex_not_mem : ∀ u : Fin 9, apex ∉ B u := by
    intro u hmem
    have hm : apex ∈ Finset.univ \ U := by rw [hapex_eq]; exact mem_singleton_self apex
    exact (mem_sdiff.mp hm).2 (mem_biUnion.mpr ⟨u, mem_univ u, hmem⟩)
  -- Balance at every `x ∈ B u` forces `c.color apex x = f32Add u u = f32Neg u`!
  have hapex_col : ∀ u : Fin 9, ∀ x ∈ B u, c.color apex x = f32Add u u := by
    intro u x hx
    have hnb_sub : (B u).erase x ⊆ c.colorNeighbors x (f32Add u u) := by
      intro y hy
      rcases mem_erase.mp hy with ⟨hyx, hyB⟩
      exact BalancedColoring.mem_colorNeighbors.mpr ⟨hyx, hcol u u x hx y hyB hyx.symm⟩
    have hcard_er : ((B u).erase x).card = t - 1 := by rw [Finset.card_erase_of_mem hx, hcard u]
    have hcard_nb := c.card_colorNeighbors x (f32Add u u)
    have hdiff_pos : 0 < (c.colorNeighbors x (f32Add u u) \ (B u).erase x).card := by
      have := Finset.card_sdiff_add_card_eq_card hnb_sub; omega
    rcases Finset.card_pos.mp hdiff_pos with ⟨z, hz⟩
    have hz_nb := (mem_sdiff.mp hz).1
    have hz_not := (mem_sdiff.mp hz).2
    have hzx := (BalancedColoring.mem_colorNeighbors.mp hz_nb).1
    have hcz := (BalancedColoring.mem_colorNeighbors.mp hz_nb).2
    have hz_apex : z = apex := by
      by_contra hne
      have hzU : z ∈ U := by
        by_contra hnu
        have : z ∈ Finset.univ \ U := mem_sdiff.mpr ⟨mem_univ z, hnu⟩
        rw [hapex_eq] at this; exact hne (mem_singleton.mp this)
      rcases mem_biUnion.mp hzU with ⟨v, _, hzv⟩
      have hvu : v ≠ u := fun heq => hz_not (mem_erase.mpr ⟨hzx, heq ▸ hzv⟩)
      have hc' : f32Add u v = f32Add u u := (hcol u v x hx z hzv hzx.symm).symm.trans hcz
      exact hvu (f32Add_left_injective u hc')
    subst hz_apex
    rw [c.symm z x, hcz]
  have hex : ∀ u : Fin 9, ∃ x : Fin (9 * t + 1), x ∈ B u := fun u =>
    Finset.card_pos.mp (by rw [hcard u]; omega)
  choose rep hrep using hex
  let top0 := apex
  let top1 := rep 0
  let bot : Fin 4 → Fin (9 * t + 1) := fun j =>
    match j.val with | 0 => rep 3 | 1 => rep 1 | 2 => rep 4 | _ => rep 5
  have hrep_ne : ∀ u v : Fin 9, u ≠ v → rep u ≠ rep v := fun u v h heq =>
    Finset.disjoint_left.mp (hdisj u v h) (hrep u) (heq ▸ hrep v)
  have hverts : [top0, top1, bot 0, bot 1, bot 2, bot 3].Nodup := by
    change [apex, rep 0, rep 3, rep 1, rep 4, rep 5].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨fun h => hapex_not_mem 0 (h ▸ hrep 0),
            fun h => hapex_not_mem 3 (h ▸ hrep 3),
            fun h => hapex_not_mem 1 (h ▸ hrep 1),
            fun h => hapex_not_mem 4 (h ▸ hrep 4),
            fun h => hapex_not_mem 5 (h ▸ hrep 5)⟩,
           ⟨hrep_ne 0 3 (by decide), hrep_ne 0 1 (by decide),
            hrep_ne 0 4 (by decide), hrep_ne 0 5 (by decide)⟩,
           ⟨hrep_ne 3 1 (by decide), hrep_ne 3 4 (by decide), hrep_ne 3 5 (by decide)⟩,
           ⟨hrep_ne 1 4 (by decide), hrep_ne 1 5 (by decide)⟩,
           hrep_ne 4 5 (by decide)⟩
  have hcols : [c.color top0 (bot 0), c.color top1 (bot 0),
                c.color top0 (bot 1), c.color top1 (bot 1),
                c.color top0 (bot 2), c.color top1 (bot 2),
                c.color top0 (bot 3), c.color top1 (bot 3)].Nodup := by
    change [c.color apex (rep 3), c.color (rep 0) (rep 3),
            c.color apex (rep 1), c.color (rep 0) (rep 1),
            c.color apex (rep 4), c.color (rep 0) (rep 4),
            c.color apex (rep 5), c.color (rep 0) (rep 5)].Nodup
    rw [hapex_col 3 (rep 3) (hrep 3), hapex_col 1 (rep 1) (hrep 1),
        hapex_col 4 (rep 4) (hrep 4), hapex_col 5 (rep 5) (hrep 5),
        hcol 0 3 (rep 0) (hrep 0) (rep 3) (hrep 3) (hrep_ne 0 3 (by decide)),
        hcol 0 1 (rep 0) (hrep 0) (rep 1) (hrep 1) (hrep_ne 0 1 (by decide)),
        hcol 0 4 (rep 0) (hrep 0) (rep 4) (hrep 4) (hrep_ne 0 4 (by decide)),
        hcol 0 5 (rep 0) (hrep 0) (rep 5) (hrep 5) (hrep_ne 0 5 (by decide))]
    decide
  exact hasRainbow_K24_of_four_cherries c top0 top1 bot hverts hcols

/-! ### Section 3: Global All-`Type-T` Refutations (`∀ t ≥ 1`) -/

open Classical in

/-- A balanced `(3,3,3)` color partition `P : Fin 9 → Fin 3`. -/
def TriplePartition (P : Fin 9 → Fin 3) : Prop :=
  ∀ j : Fin 3, (Finset.univ.filter (fun a : Fin 9 => P a = j)).card = 3

/-- The `~_P` equivalence relation: `u = v` or every `w ≠ u, v` sees `u, v` in the same `P`-block. -/
def TripleTwin {n t : ℕ} (c : BalancedColoring n 9 t) (P : Fin 9 → Fin 3) (u v : Fin n) : Prop :=
  u = v ∨ ∀ w : Fin n, w ≠ u → w ≠ v → P (c.color u w) = P (c.color v w)

lemma hasTripleBlockPartition_iff_tripleTwin {n t : ℕ} (c : BalancedColoring n 9 t)
    {u v : Fin n} (huv : u ≠ v) :
    HasTripleBlockPartition c u v ↔ ∃ P : Fin 9 → Fin 3, TriplePartition P ∧ TripleTwin c P u v := by
  classical
  constructor
  · rintro ⟨blocks, hdisj, hcard3, hbi, hch⟩
    have hbc : blocks.card = 3 := by
      have h1 := congrArg Finset.card hbi
      rw [Finset.card_biUnion hdisj] at h1
      simp only [id_eq] at h1
      rw [Finset.sum_congr rfl hcard3, Finset.sum_const, smul_eq_mul,
        Finset.card_univ, Fintype.card_fin] at h1
      omega
    let eB := blocks.equivFinOfCardEq hbc
    have hmem : ∀ a : Fin 9, ∃ T ∈ blocks, a ∈ T := fun a => by
      have ha : a ∈ blocks.biUnion id := by rw [hbi]; exact mem_univ a
      exact mem_biUnion.mp ha
    choose blk hblk_mem hblk_in using hmem
    have hblk_uniq : ∀ a T, T ∈ blocks → a ∈ T → T = blk a := fun a T hT ha => by
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hT (hblk_mem a) hne) ha (hblk_in a)
    let P : Fin 9 → Fin 3 := fun a => eB ⟨blk a, hblk_mem a⟩
    refine ⟨P, fun j => ?_, Or.inr fun w hwu hwv => ?_⟩
    · let Tj := (eB.symm j).1
      have hset : Finset.univ.filter (fun a : Fin 9 => P a = j) = Tj := by
        ext a; simp only [mem_filter, mem_univ, true_and, P]
        constructor
        · intro h
          have heq : (⟨blk a, hblk_mem a⟩ : {T // T ∈ blocks}) = eB.symm j :=
            eB.injective (by simpa using h)
          have hT : blk a = Tj := congrArg Subtype.val heq
          rw [← hT]; exact hblk_in a
        · intro ha
          have hT := hblk_uniq a Tj (eB.symm j).2 ha
          have : (⟨blk a, hblk_mem a⟩ : {T // T ∈ blocks}) = eB.symm j := Subtype.ext hT.symm
          rw [this]; exact eB.apply_symm_apply j
      rw [hset]; exact hcard3 Tj (eB.symm j).2
    · rcases hch w hwu hwv with ⟨T, hT, h1, h2⟩
      have e1 := hblk_uniq (c.color u w) T hT h1
      have e2 := hblk_uniq (c.color v w) T hT h2
      dsimp only [P]
      congr 1; exact Subtype.ext (e1.symm.trans e2)
  · rintro ⟨P, hP, htwin⟩
    rcases htwin with rfl | htw
    · exact (huv rfl).elim
    let block (j : Fin 3) : Finset (Fin 9) := Finset.univ.filter (fun a : Fin 9 => P a = j)
    let blocks : Finset (Finset (Fin 9)) := Finset.univ.image block
    refine ⟨blocks, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne
      rcases mem_image.mp hA with ⟨j₁, _, rfl⟩
      rcases mem_image.mp hB with ⟨j₂, _, rfl⟩
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a h1 h2
      exact hne (by rw [(mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2])
    · intro T hT
      rcases mem_image.mp hT with ⟨j, _, rfl⟩; exact hP j
    · ext a; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨block (P a), mem_image.mpr ⟨P a, mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
    · intro w hwu hwv
      refine ⟨block (P (c.color u w)), mem_image.mpr ⟨P (c.color u w), mem_univ _, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩, mem_filter.mpr ⟨mem_univ _, (htw w hwu hwv).symm⟩⟩

lemma tripleTwin_refl {n t : ℕ} (c : BalancedColoring n 9 t) (P : Fin 9 → Fin 3) (u : Fin n) :
    TripleTwin c P u u := Or.inl rfl

lemma tripleTwin_symm {n t : ℕ} (c : BalancedColoring n 9 t) (P : Fin 9 → Fin 3) {u v : Fin n}
    (h : TripleTwin c P u v) : TripleTwin c P v u := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr fun w hwv hwu => (h w hwu hwv).symm

/-- Transitivity of `~_P` (exact equivalence relation for ALL `t ≥ 1`!). -/
lemma tripleTwin_trans {n t : ℕ} (c : BalancedColoring n 9 t) (P : Fin 9 → Fin 3)
    {u v z : Fin n} (huv : TripleTwin c P u v) (hvz : TripleTwin c P v z) :
    TripleTwin c P u z := by
  rcases huv with rfl | huv
  · exact hvz
  rcases hvz with rfl | hvz
  · exact Or.inr huv
  by_cases huz : u = z
  · exact Or.inl huz
  refine Or.inr fun w hwu hwz => ?_
  by_cases hwv : w = v
  · rw [hwv]
    have hdeg_blk : ∀ (x : Fin n) (j : Fin 3),
        (Finset.univ.filter (fun y => y ≠ x ∧ P (c.color x y) = j)).card =
        (Finset.univ.filter (fun a : Fin 9 => P a = j)).card * t := by
      intro x j
      have hbi : Finset.univ.filter (fun y => y ≠ x ∧ P (c.color x y) = j) =
          (Finset.univ.filter (fun a : Fin 9 => P a = j)).biUnion (fun a => c.colorNeighbors x a) := by
        ext y; simp only [mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
        exact ⟨fun ⟨hyx, hp⟩ => ⟨c.color x y, hp, hyx, rfl⟩, fun ⟨a, ha, hyx, hc⟩ => ⟨hyx, hc ▸ ha⟩⟩
      have hd : ((Finset.univ.filter (fun a : Fin 9 => P a = j)) : Set (Fin 9)).PairwiseDisjoint
          (fun a => c.colorNeighbors x a) := by
        intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
        exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp h2).2)
      rw [hbi, Finset.card_biUnion hd, Finset.sum_congr rfl fun a _ => c.card_colorNeighbors x a,
        Finset.sum_const, smul_eq_mul]
    by_contra hne_blk
    let j0 := P (c.color u v)
    have heq_cnt := (hdeg_blk u j0).trans (hdeg_blk z j0).symm
    let R := Finset.univ.filter (fun y : Fin n => y ≠ u ∧ y ≠ v ∧ y ≠ z ∧ P (c.color u y) = j0)
    have hRz : R = Finset.univ.filter (fun y : Fin n => y ≠ u ∧ y ≠ v ∧ y ≠ z ∧ P (c.color z y) = j0) := by
      ext y; simp only [R, mem_filter, mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, h3, hp⟩ => ⟨h1, h2, h3, (hvz y h2 h3).symm.trans ((huv y h1 h2).symm.trans hp)⟩,
             fun ⟨h1, h2, h3, hp⟩ => ⟨h1, h2, h3, (huv y h1 h2).trans ((hvz y h2 h3).trans hp)⟩⟩
    have huv_ne : u ≠ v := fun h => hwu (hwv.trans h.symm)
    have hzv_ne : z ≠ v := fun h => hwz (hwv.trans h.symm)
    have hu_split : (Finset.univ.filter (fun y : Fin n => y ≠ u ∧ P (c.color u y) = j0)).card =
        R.card + 1 + (if P (c.color u z) = j0 then 1 else 0) := by
      let S := insert v (if P (c.color u z) = j0 then ({z} : Finset (Fin n)) else ∅)
      have hU : Finset.univ.filter (fun y : Fin n => y ≠ u ∧ P (c.color u y) = j0) = R ∪ S := by
        ext y; simp only [R, S, mem_union, mem_filter, mem_univ, true_and, mem_insert]
        by_cases h1 : y = v
        · subst h1; simp [huv_ne.symm, j0]
        · by_cases h2 : y = z
          · rw [h2]; by_cases hp : P (c.color u z) = j0 <;> simp [Ne.symm huz, hp, hzv_ne]
          · by_cases hp : P (c.color u z) = j0 <;> simp [h1, h2, hp]
      have hdj : Disjoint R S := Finset.disjoint_left.mpr fun y hyR hyS => by
        simp only [R, mem_filter, mem_univ, true_and] at hyR
        simp only [S, mem_insert] at hyS
        rcases hyS with rfl | hy'
        · exact hyR.2.1 rfl
        · by_cases hp : P (c.color u z) = j0 <;> simp [hp] at hy'
          exact hyR.2.2.1 hy'
      rw [hU, Finset.card_union_of_disjoint hdj]
      have hS_card : S.card = 1 + (if P (c.color u z) = j0 then 1 else 0) := by
        by_cases hp : P (c.color u z) = j0
        · simp [S, hp, hzv_ne.symm]
        · simp [S, hp]
      omega
    have hz_split : (Finset.univ.filter (fun y : Fin n => y ≠ z ∧ P (c.color z y) = j0)).card =
        R.card + (if P (c.color u z) = j0 then 1 else 0) := by
      let S := if P (c.color u z) = j0 then ({u} : Finset (Fin n)) else ∅
      have hU : Finset.univ.filter (fun y : Fin n => y ≠ z ∧ P (c.color z y) = j0) = R ∪ S := by
        rw [hRz]; ext y; simp only [S, mem_union, mem_filter, mem_univ, true_and]
        by_cases h1 : y = v
        · rw [h1]
          have hnz : P (c.color z v) ≠ j0 := fun h => hne_blk h.symm
          by_cases hp : P (c.color u z) = j0 <;> simp [hnz, hp, huv_ne.symm, hzv_ne.symm]
        · by_cases h2 : y = u
          · rw [h2, c.symm z u]
            by_cases hp : P (c.color u z) = j0 <;> simp [huz, hp, huv_ne]
          · by_cases hp : P (c.color u z) = j0 <;> simp [h1, h2, hp]
      have hdj : Disjoint R S := Finset.disjoint_left.mpr fun y hyR hyS => by
        rw [hRz] at hyR; simp only [mem_filter, mem_univ, true_and] at hyR
        by_cases hp : P (c.color u z) = j0 <;> simp [S, hp] at hyS
        exact hyR.1 hyS
      rw [hU, Finset.card_union_of_disjoint hdj]
      by_cases hp : P (c.color u z) = j0 <;> simp [S, hp]
    rw [hu_split, hz_split] at heq_cnt
    omega
  · exact (huv w hwu hwv).trans (hvz w hwv hwz)

lemma card_block_neighbors {n t : ℕ} (c : BalancedColoring n 9 t) {P : Fin 9 → Fin 3}
    (hP : TriplePartition P) (x : Fin n) (j : Fin 3) :
    (Finset.univ.filter (fun y : Fin n => y ≠ x ∧ P (c.color x y) = j)).card = 3 * t := by
  have hbi : Finset.univ.filter (fun y : Fin n => y ≠ x ∧ P (c.color x y) = j) =
      (Finset.univ.filter (fun a : Fin 9 => P a = j)).biUnion (fun a => c.colorNeighbors x a) := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
    exact ⟨fun ⟨hyx, hp⟩ => ⟨c.color x y, hp, hyx, rfl⟩, fun ⟨a, ha, hyx, hc⟩ => ⟨hyx, hc ▸ ha⟩⟩
  have hd : ((Finset.univ.filter (fun a : Fin 9 => P a = j)) : Set (Fin 9)).PairwiseDisjoint
      (fun a => c.colorNeighbors x a) := by
    intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
    exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
      (BalancedColoring.mem_colorNeighbors.mp h2).2)
  rw [hbi, Finset.card_biUnion hd, Finset.sum_congr rfl fun a _ => c.card_colorNeighbors x a,
    Finset.sum_const, smul_eq_mul, hP j]

open Classical in
/-- Every `~_P` equivalence class of size `≥ 2` is `P`-monochromatic! -/
lemma tripleTwin_class_mono {n t : ℕ} (c : BalancedColoring n 9 t) (P : Fin 9 → Fin 3)
    (u : Fin n) :
    let E := Finset.univ.filter (fun x : Fin n => TripleTwin c P u x)
    ∀ x ∈ E, ∀ y ∈ E, ∀ x' ∈ E, ∀ y' ∈ E, x ≠ y → x' ≠ y' →
      P (c.color x y) = P (c.color x' y') := by
  intro E x hx y hy x' hx' y' hy' hxy hx'y'
  have htw : ∀ a ∈ E, ∀ b ∈ E, TripleTwin c P a b := fun a ha b hb =>
    tripleTwin_trans c P (tripleTwin_symm c P (mem_filter.mp ha).2) (mem_filter.mp hb).2
  have hstep : ∀ a ∈ E, ∀ b ∈ E, ∀ d ∈ E, a ≠ b → a ≠ d → P (c.color a b) = P (c.color a d) := by
    intro a ha b hb d hd hab had
    by_cases hbd : b = d
    · subst hbd; rfl
    rcases htw b hb d hd with rfl | h
    · exact (hbd rfl).elim
    · rw [c.symm a b, c.symm a d]; exact h a hab had
  by_cases hxx' : x = x'
  · subst hxx'; exact hstep x hx y hy y' hy' hxy hx'y'
  · have h1 := hstep x hx y hy x' hx' hxy hxx'
    have h2 : P (c.color x x') = P (c.color x' y') := by
      rw [c.symm x x']; exact hstep x' hx' x hx y' hy' (Ne.symm hxx') hx'y'
    exact h1.trans h2

open Classical in
/-- Every `~_P` equivalence class in a balanced `9`-coloring of `K_{9t+1}` has size `≤ 3*t`. -/
theorem tripleTwin_class_card_le_3t {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t) {P : Fin 9 → Fin 3} (hP : TriplePartition P)
    (u : Fin (9 * t + 1)) :
    (Finset.univ.filter (fun x => TripleTwin c P u x)).card ≤ 3 * t := by
  let E := Finset.univ.filter (fun x => TripleTwin c P u x)
  by_contra hbig
  push Not at hbig
  change 3 * t < E.card at hbig
  have huE : u ∈ E := mem_filter.mpr ⟨mem_univ u, Or.inl rfl⟩
  have hge2 : 2 ≤ E.card := by omega
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huE]; omega) with ⟨v, hv⟩
  have hvE : v ∈ E := (mem_erase.mp hv).2
  have hvu : v ≠ u := (mem_erase.mp hv).1
  let j0 := P (c.color u v)
  have hmono : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → P (c.color x y) = j0 := fun x hx y hy hxy =>
    tripleTwin_class_mono c P u x hx y hy u huE v hvE hxy hvu.symm
  -- `u` has `|E| - 1 ≥ 3*t` edges of block `j0` inside `E`, forcing `|E| = 3*t + 1`!
  have hsub : E.erase u ⊆ Finset.univ.filter (fun y => y ≠ u ∧ P (c.color u y) = j0) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_univ y, (mem_erase.mp hy).1, hmono u huE y (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm⟩
  have hE_eq : E.card = 3 * t + 1 := by
    have hle := (Finset.card_le_card hsub).trans (le_of_eq (card_block_neighbors c hP u j0))
    rw [Finset.card_erase_of_mem huE] at hle
    omega
  -- Since `|E| = 3*t + 1 < 9*t + 1`, pick `w ∉ E`. `w` sees all of `E` in a single block `j_w`!
  have hne_univ : (Finset.univ \ E).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ E),
      Finset.card_univ, Fintype.card_fin, hE_eq]; omega)
  rcases hne_univ with ⟨w, hw⟩
  have hwE : w ∉ E := (mem_sdiff.mp hw).2
  let jw := P (c.color w u)
  have hsub_w : E ⊆ Finset.univ.filter (fun y => y ≠ w ∧ P (c.color w y) = jw) := by
    intro y hy
    refine mem_filter.mpr ⟨mem_univ y, fun h => hwE (h ▸ hy), ?_⟩
    by_cases hyu : y = u
    · subst hyu; rfl
    rcases (mem_filter.mp hy).2 with rfl | htw
    · rfl
    · dsimp only [jw]; rw [c.symm w y, c.symm w u]
      exact (htw w (fun h => hwE (h ▸ huE)) (fun h => hwE (h ▸ hy))).symm
  have hle_w := (Finset.card_le_card hsub_w).trans (le_of_eq (card_block_neighbors c hP w jw))
  omega

open Classical in
/-- **Theorem 3A (Unrestricted 280 Partitions, `∀ t ≥ 1`):**
If EVERY pair `u ≠ v` in a balanced `9`-coloring of `K_{9t+1}` is `Type-T`, then EVERY
`~_P` equivalence class has size `≤ 3*t - 1` (hence every vertex requires `≥ 4` distinct partitions!). -/
theorem all_typeT_class_card_lt_3t {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t)
    (hall : ∀ u v : Fin (9 * t + 1), u ≠ v → HasTripleBlockPartition c u v)
    {P : Fin 9 → Fin 3} (hP : TriplePartition P) (u : Fin (9 * t + 1)) :
    (Finset.univ.filter (fun x => TripleTwin c P u x)).card < 3 * t := by
  let E0 := Finset.univ.filter (fun x => TripleTwin c P u x)
  have hle : E0.card ≤ 3 * t := tripleTwin_class_card_le_3t ht c hP u
  by_contra hnot
  change ¬ E0.card < 3 * t at hnot
  have hE0_card : E0.card = 3 * t := by omega
  have huE0 : u ∈ E0 := mem_filter.mpr ⟨mem_univ u, Or.inl rfl⟩
  have hge2 : 2 ≤ E0.card := by omega
  rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huE0]; omega) with ⟨v0, hv0⟩
  let j0 : Fin 3 := P (c.color u v0)
  have hmono0 : ∀ x ∈ E0, ∀ y ∈ E0, x ≠ y → P (c.color x y) = j0 := fun x hx y hy hxy =>
    tripleTwin_class_mono c P u x hx y hy u huE0 v0 (mem_erase.mp hv0).2 hxy (mem_erase.mp hv0).1.symm
  -- Every `w ∉ E0` sees ALL of `E0` in the same `P`-block `blkW w`!
  let blkW (w : Fin (9 * t + 1)) : Fin 3 := P (c.color w u)
  have hblkW_eq : ∀ w, w ∉ E0 → ∀ x ∈ E0, P (c.color w x) = blkW w := by
    intro w hw x hx
    rcases (mem_filter.mp hx).2 with rfl | htw
    · rfl
    · dsimp only [blkW]; rw [c.symm w x, c.symm w u]
      exact (htw w (fun h => hw (h ▸ huE0)) (fun h => hw (h ▸ hx))).symm
  let W (j : Fin 3) : Finset (Fin (9 * t + 1)) :=
    (Finset.univ \ E0).filter (fun w => blkW w = j)
  -- For EVERY `x ∈ E0`, the `j0`-neighbors of `x` outside `E0` are EXACTLY `W j0` (size 1)!
  -- And the `j`-neighbors (`j ≠ j0`) of `x` are EXACTLY `W j` (size `3*t`)!
  have hW_card : ∀ j : Fin 3, (W j).card = if j = j0 then 1 else 3 * t := by
    intro j
    have hnb_u := card_block_neighbors c hP u j
    have hset : Finset.univ.filter (fun y => y ≠ u ∧ P (c.color u y) = j) =
        (if j = j0 then E0.erase u else ∅) ∪ W j := by
      ext y; simp only [mem_union, mem_filter, mem_univ, true_and, W, mem_sdiff]
      by_cases hyE : y ∈ E0
      · by_cases hyu : y = u
        · rw [hyu]; by_cases hj : j = j0 <;> simp [hj, huE0]
        · have hm : P (c.color u y) = j0 := hmono0 u huE0 y hyE (Ne.symm hyu)
          by_cases hj : j = j0 <;> simp [hyE, hyu, hm, hj, Ne.symm]
      · have hnu : y ≠ u := fun h => hyE (h ▸ huE0)
        have hbw : P (c.color u y) = blkW y := by rw [c.symm u y]
        by_cases hj : j = j0 <;> simp [hyE, hnu, hbw, hj]
    have hdj : Disjoint (if j = j0 then E0.erase u else ∅) (W j) := by
      by_cases hj : j = j0
      · simp only [hj, ↓reduceIte]; exact Finset.disjoint_left.mpr fun y hy1 hy2 =>
          (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_erase.mp hy1).2
      · simp [hj]
    rw [hset, Finset.card_union_of_disjoint hdj] at hnb_u
    by_cases hj : j = j0
    · simp only [hj, ↓reduceIte, Finset.card_erase_of_mem huE0, hE0_card] at hnb_u ⊢; omega
    · simp only [hj, ↓reduceIte, Finset.card_empty, zero_add] at hnb_u ⊢; exact hnb_u
  rcases Finset.card_eq_one.mp (by rw [hW_card j0, if_pos rfl]) with ⟨apex, hapex_eq⟩
  have hapex_mem : apex ∈ W j0 := by rw [hapex_eq]; exact mem_singleton_self apex
  have hapex_not_E0 : apex ∉ E0 := (mem_sdiff.mp (mem_filter.mp hapex_mem).1).2
  let j1 : Fin 3 := ⟨(j0.val + 1) % 3, by omega⟩
  let j2 : Fin 3 := ⟨(j0.val + 2) % 3, by omega⟩
  have hj01 : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; dsimp [j1] at this; omega
  have hj02 : j0 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j2] at this; omega
  have hj12 : j1 ≠ j2 := by intro h; have := congrArg Fin.val h; dsimp [j1, j2] at this; omega
  have hj_cases : ∀ j : Fin 3, j = j0 ∨ j = j1 ∨ j = j2 := fun j => by
    have := j.isLt; have := j0.isLt
    by_cases h0 : j.val = j0.val
    · exact Or.inl (Fin.ext h0)
    by_cases h1 : j.val = (j0.val + 1) % 3
    · exact Or.inr (Or.inl (Fin.ext h1))
    · exact Or.inr (Or.inr (Fin.ext (by dsimp [j2]; omega)))
  have hW1_card : (W j1).card = 3 * t := by rw [hW_card j1, if_neg hj01.symm]
  have hW2_card : (W j2).card = 3 * t := by rw [hW_card j2, if_neg hj02.symm]
  -- Every `w ∈ W j1` already uses all `3*t` edges of block `j1` on `E0` ⇒ NO `j1`-edges outside `E0`!
  have hW1_no_j1 : ∀ w ∈ W j1, ∀ z, z ≠ w → z ∉ E0 → P (c.color w z) ≠ j1 := by
    intro w hw z hzw hzE heq
    have hE0_sub : E0 ⊆ Finset.univ.filter (fun y => y ≠ w ∧ P (c.color w y) = j1) := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ hx),
        (hblkW_eq w (mem_sdiff.mp (mem_filter.mp hw).1).2 x hx).trans (mem_filter.mp hw).2⟩
    have hEQ := Finset.eq_of_subset_of_card_le hE0_sub (by rw [hE0_card, card_block_neighbors c hP w j1])
    exact hzE (hEQ ▸ mem_filter.mpr ⟨mem_univ z, hzw, heq⟩)
  -- Similarly, every `w ∈ W j2` has NO `j2`-edges outside `E0`!
  have hW2_no_j2 : ∀ w ∈ W j2, ∀ z, z ≠ w → z ∉ E0 → P (c.color w z) ≠ j2 := by
    intro w hw z hzw hzE heq
    have hE0_sub : E0 ⊆ Finset.univ.filter (fun y => y ≠ w ∧ P (c.color w y) = j2) := fun x hx =>
      mem_filter.mpr ⟨mem_univ x, fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ hx),
        (hblkW_eq w (mem_sdiff.mp (mem_filter.mp hw).1).2 x hx).trans (mem_filter.mp hw).2⟩
    have hEQ := Finset.eq_of_subset_of_card_le hE0_sub (by rw [hE0_card, card_block_neighbors c hP w j2])
    exact hzE (hEQ ▸ mem_filter.mpr ⟨mem_univ z, hzw, heq⟩)
  -- Hence `apex` sends ALL `j2`-edges to `W j1` (exact equality of sets since both have size `3*t`!)
  have hapex_j2_eq : ∀ w ∈ W j1, P (c.color apex w) = j2 := by
    have hsub : Finset.univ.filter (fun y => y ≠ apex ∧ P (c.color apex y) = j2) ⊆ W j1 := by
      intro y hy
      rcases (mem_filter.mp hy).2 with ⟨hya, hcp⟩
      have hy_not_E0 : y ∉ E0 := fun hE => by
        have := (hblkW_eq apex hapex_not_E0 y hE).trans (mem_filter.mp hapex_mem).2
        exact hj02 (this.symm.trans hcp)
      rcases hj_cases (blkW y) with h0 | h1 | h2
      · exfalso
        have : y ∈ W j0 := mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hy_not_E0⟩, h0⟩
        rw [hapex_eq] at this; exact hya (mem_singleton.mp this)
      · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hy_not_E0⟩, h1⟩
      · exfalso
        exact hW2_no_j2 y (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hy_not_E0⟩, h2⟩)
          apex hya.symm hapex_not_E0 (by rw [c.symm y apex]; exact hcp)
    have hEQ := Finset.eq_of_subset_of_card_le hsub (by rw [hW1_card, card_block_neighbors c hP apex j2])
    intro w hw
    exact (mem_filter.mp (hEQ.symm ▸ hw)).2.2
  -- NOW: for ANY `v ∈ E0`, pick `Q` witnessing `TripleTwin c Q apex v`!
  -- Counting `w ∈ W j1` shows `|P⁻¹(j2) ∩ Q⁻¹(k)| = |P⁻¹(j1) ∩ Q⁻¹(k)|` for all `k : Fin 3`,
  -- which forces `|P⁻¹(j0) ∩ Q⁻¹(k)| = 1` for all `k : Fin 3`!
  have hapex_E0_same : ∀ v ∈ E0, ∀ x ∈ E0, x ≠ v → c.color apex x = c.color v x := by
    intro v hv
    have hav : apex ≠ v := fun h => hapex_not_E0 (h ▸ hv)
    rcases (hasTripleBlockPartition_iff_tripleTwin c hav).mp (hall apex v hav) with ⟨Q, hQ, htwQ⟩
    rcases htwQ with rfl | htw
    · exact (hav rfl).elim
    -- Show `|P⁻¹(j1) ∩ Q⁻¹(k)| = |P⁻¹(j2) ∩ Q⁻¹(k)|` for every `k : Fin 3`!
    have hbal_12 : ∀ k : Fin 3,
        (Finset.univ.filter (fun a : Fin 9 => P a = j1 ∧ Q a = k)).card =
        (Finset.univ.filter (fun a : Fin 9 => P a = j2 ∧ Q a = k)).card := by
      intro k
      have hset : (W j1).filter (fun w => Q (c.color v w) = k) =
          (W j1).filter (fun w => Q (c.color apex w) = k) := by
        ext w; simp only [mem_filter]
        refine and_congr_right fun hw => ?_
        have hwa : w ≠ apex := fun h => by
          have : apex ∈ W j1 := h ▸ hw
          exact hj01 ((mem_filter.mp hapex_mem).2.symm.trans (mem_filter.mp this).2)
        have hwv : w ≠ v := fun h => (mem_sdiff.mp (mem_filter.mp hw).1).2 (h ▸ hv)
        exact Iff.of_eq (congrArg (fun x => x = k) (htw w hwa hwv).symm)
      have hcnt_v : ((W j1).filter (fun w => Q (c.color v w) = k)).card =
          (Finset.univ.filter (fun a : Fin 9 => P a = j1 ∧ Q a = k)).card * t := by
        have hW1_is : W j1 = Finset.univ.filter (fun w => w ≠ v ∧ P (c.color v w) = j1) := by
          ext w; simp only [W, mem_filter, mem_sdiff, mem_univ, true_and]
          constructor
          · rintro ⟨hwE, hbw⟩
            exact ⟨fun h => hwE (h ▸ hv), by rw [c.symm v w]; exact (hblkW_eq w hwE v hv).trans hbw⟩
          · rintro ⟨hwv, hp⟩
            have hwE : w ∉ E0 := fun hE => hj01 ((hmono0 v hv w hE hwv.symm).symm.trans hp)
            exact ⟨hwE, (hblkW_eq w hwE v hv).symm.trans (by rwa [c.symm w v])⟩
        rw [hW1_is]
        have hbi : (Finset.univ.filter (fun w => w ≠ v ∧ P (c.color v w) = j1)).filter
            (fun w => Q (c.color v w) = k) =
            (Finset.univ.filter (fun a : Fin 9 => P a = j1 ∧ Q a = k)).biUnion (fun a => c.colorNeighbors v a) := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨c.color v w, ⟨h2, h3⟩, h1, rfl⟩,
                 fun ⟨a, ⟨h2, h3⟩, h1, hc⟩ => ⟨⟨h1, hc ▸ h2⟩, hc ▸ h3⟩⟩
        rw [hbi, Finset.card_biUnion (fun a _ b _ hne => by
          dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
          exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
            (BalancedColoring.mem_colorNeighbors.mp h2).2))]
        rw [Finset.sum_congr rfl fun a _ => c.card_colorNeighbors v a, Finset.sum_const, smul_eq_mul]
      have hcnt_a : ((W j1).filter (fun w => Q (c.color apex w) = k)).card =
          (Finset.univ.filter (fun a : Fin 9 => P a = j2 ∧ Q a = k)).card * t := by
        have hW1_is : W j1 = Finset.univ.filter (fun w => w ≠ apex ∧ P (c.color apex w) = j2) := by
          refine Finset.eq_of_subset_of_card_le (fun w hw => ?_)
            (by rw [hW1_card, card_block_neighbors c hP apex j2])
          exact mem_filter.mpr ⟨mem_univ w, fun h => by
            have : apex ∈ W j1 := h ▸ hw
            exact hj01 ((mem_filter.mp hapex_mem).2.symm.trans (mem_filter.mp this).2), hapex_j2_eq w hw⟩
        rw [hW1_is]
        have hbi : (Finset.univ.filter (fun w => w ≠ apex ∧ P (c.color apex w) = j2)).filter
            (fun w => Q (c.color apex w) = k) =
            (Finset.univ.filter (fun a : Fin 9 => P a = j2 ∧ Q a = k)).biUnion (fun a => c.colorNeighbors apex a) := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, BalancedColoring.mem_colorNeighbors]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨c.color apex w, ⟨h2, h3⟩, h1, rfl⟩,
                 fun ⟨a, ⟨h2, h3⟩, h1, hc⟩ => ⟨⟨h1, hc ▸ h2⟩, hc ▸ h3⟩⟩
        rw [hbi, Finset.card_biUnion (fun a _ b _ hne => by
          dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro y h1 h2
          exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
            (BalancedColoring.mem_colorNeighbors.mp h2).2))]
        rw [Finset.sum_congr rfl fun a _ => c.card_colorNeighbors apex a, Finset.sum_const, smul_eq_mul]
      have hmul := hcnt_v.symm.trans ((congrArg Finset.card hset).trans hcnt_a)
      exact Nat.eq_of_mul_eq_mul_right ht hmul
    -- Since `|Q⁻¹(k)| = 3` and `|P⁻¹(j1) ∩ Q⁻¹(k)| = |P⁻¹(j2) ∩ Q⁻¹(k)|`,
    -- `|P⁻¹(j0) ∩ Q⁻¹(k)| + 2 * |P⁻¹(j1) ∩ Q⁻¹(k)| = 3`, so `|P⁻¹(j0) ∩ Q⁻¹(k)| ≥ 1` for ALL `k : Fin 3`!
    -- Since their sum over `k : Fin 3` is `|P⁻¹(j0)| = 3`, each equals EXACTLY `1` (`Q ⊥ P` on `P⁻¹(j0)`)!
    have hsplit_k : ∀ k : Fin 3,
        (Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)).card +
        2 * (Finset.univ.filter (fun a : Fin 9 => P a = j1 ∧ Q a = k)).card = 3 := by
      intro k
      let S0 := Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)
      let S1 := Finset.univ.filter (fun a : Fin 9 => P a = j1 ∧ Q a = k)
      let S2 := Finset.univ.filter (fun a : Fin 9 => P a = j2 ∧ Q a = k)
      have hU : Finset.univ.filter (fun a : Fin 9 => Q a = k) = S0 ∪ S1 ∪ S2 := by
        ext a; simp only [mem_union, S0, S1, S2, mem_filter, mem_univ, true_and]
        constructor
        · intro hqa; rcases hj_cases (P a) with h | h | h
          · exact Or.inl (Or.inl ⟨h, hqa⟩)
          · exact Or.inl (Or.inr ⟨h, hqa⟩)
          · exact Or.inr ⟨h, hqa⟩
        · rintro ((⟨_, h⟩ | ⟨_, h⟩) | ⟨_, h⟩) <;> exact h
      have hd01 : Disjoint S0 S1 := Finset.disjoint_left.mpr fun a h1 h2 =>
        hj01 ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      have hd02 : Disjoint S0 S2 := Finset.disjoint_left.mpr fun a h1 h2 =>
        hj02 ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun a h1 h2 =>
        hj12 ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
      have hc := hQ k
      rw [hU, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
        Finset.card_union_of_disjoint hd01] at hc
      have h12 := hbal_12 k
      dsimp only [S0, S1, S2] at hc; omega
    have hpos_k : ∀ k : Fin 3, 1 ≤ (Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)).card := by
      intro k; have := hsplit_k k; omega
    have hsum_j0 : ∑ k : Fin 3, (Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)).card = 3 := by
      have hbi : Finset.univ.filter (fun a : Fin 9 => P a = j0) =
          Finset.univ.biUnion (fun k : Fin 3 => Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)) := by
        ext a; simp only [mem_filter, mem_univ, true_and, mem_biUnion]
        exact ⟨fun h => ⟨Q a, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
      have hdj : ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)).PairwiseDisjoint
          (fun k : Fin 3 => Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)) :=
        fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun a h1 h2 =>
          hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
      rw [← Finset.card_biUnion hdj, ← hbi, hP j0]
    have hcard_one : ∀ k : Fin 3,
        (Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k)).card = 1 := fun k =>
      ((Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun _ => 1)
        (g := fun k' => (Finset.univ.filter (fun a : Fin 9 => P a = j0 ∧ Q a = k')).card)
        (fun k' _ => hpos_k k')).mp (by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_one, hsum_j0]) k (mem_univ k)).symm
    have hQ_inj_j0 : ∀ a b : Fin 9, P a = j0 → P b = j0 → Q a = Q b → a = b := by
      intro a b ha hb hq
      rcases Finset.card_eq_one.mp (hcard_one (Q a)) with ⟨x, hx⟩
      have ha' : a ∈ Finset.univ.filter (fun z : Fin 9 => P z = j0 ∧ Q z = Q a) := mem_filter.mpr ⟨mem_univ a, ha, rfl⟩
      have hb' : b ∈ Finset.univ.filter (fun z : Fin 9 => P z = j0 ∧ Q z = Q a) := mem_filter.mpr ⟨mem_univ b, hb, hq.symm⟩
      rw [hx] at ha' hb'
      exact (mem_singleton.mp ha').trans (mem_singleton.mp hb').symm
    intro x hx hxv
    have hxa : x ≠ apex := fun h => hapex_not_E0 (h ▸ hx)
    have h1 : P (c.color apex x) = j0 := (hblkW_eq apex hapex_not_E0 x hx).trans (mem_filter.mp hapex_mem).2
    have h2 : P (c.color v x) = j0 := hmono0 v hv x hx (Ne.symm hxv)
    exact hQ_inj_j0 (c.color apex x) (c.color v x) h1 h2 (htw x hxa hxv)
  -- Since `|E0| = 3*t ≥ 3`, pick distinct `v₁ ∈ E0`; for EVERY `x ∈ E0`, `c(apex, x) = c(apex, v₁)`!
  rcases Finset.card_pos.mp (by omega : 0 < E0.card) with ⟨v₁, hv₁⟩
  let α : Fin 9 := c.color apex v₁
  have hE0_const : ∀ x ∈ E0, c.color apex x = α := by
    intro x hx
    by_cases hx1 : x = v₁
    · subst hx1; rfl
    · have h1 := hapex_E0_same v₁ hv₁ x hx hx1
      have h2 := hapex_E0_same x hx v₁ hv₁ (Ne.symm hx1)
      exact h1.trans ((c.symm v₁ x).trans h2.symm)
  have hsub_α : E0 ⊆ c.colorNeighbors apex α := fun x hx =>
    BalancedColoring.mem_colorNeighbors.mpr ⟨fun h => hapex_not_E0 (h ▸ hx), hE0_const x hx⟩
  have hbig := (Finset.card_le_card hsub_α).trans (le_of_eq (c.card_colorNeighbors apex α))
  omega

/-- Helper lemma: in any balanced `9`-coloring, `HasTripleBlockPartition c u v` implies `¬ (ν ≥ 4)`,
i.e., `∀ u v, u ≠ v → HasTripleBlockPartition c u v` implies `¬ HasRainbow c (graphK2r 4)`. -/
lemma not_hasRainbow_K24_of_all_typeT {n t : ℕ} (c : BalancedColoring n 9 t)
    (hall : ∀ u v : Fin n, u ≠ v → HasTripleBlockPartition c u v) :
    ¬ HasRainbow c (graphK2r 4) := by
  rintro ⟨f, hrain⟩
  let u := f ⟨0, by decide⟩
  let v := f ⟨1, by decide⟩
  have huv : u ≠ v := fun h => by
    have := congrArg Fin.val (f.injective h); simp at this
  rcases (hasTripleBlockPartition_iff_tripleTwin c huv).mp (hall u v huv) with ⟨P, hP, htw⟩
  rcases htw with h_eq | htw
  · exact huv h_eq
  let bot : Fin 4 → Fin n := fun i => f ⟨i.val + 2, by omega⟩
  have hne_uv : ∀ i : Fin 4, bot i ≠ u ∧ bot i ≠ v := fun i =>
    ⟨fun h => by have := congrArg Fin.val (f.injective h); dsimp [bot, u] at this; omega,
     fun h => by have := congrArg Fin.val (f.injective h); dsimp [bot, v] at this; omega⟩
  -- The 8 edge colors are pairwise distinct, and each pair `(c(u, bot i), c(v, bot i))` lies in ONE `P`-block!
  have hcols_nd : [c.color u (bot 0), c.color v (bot 0),
                   c.color u (bot 1), c.color v (bot 1),
                   c.color u (bot 2), c.color v (bot 2),
                   c.color u (bot 3), c.color v (bot 3)].Nodup := by
    let g : Fin 8 → Fin 9 := fun q =>
      if q.val % 2 = 0 then c.color u (bot ⟨q.val / 2, by omega⟩)
      else c.color v (bot ⟨q.val / 2, by omega⟩)
    have hginj : Function.Injective g := by
      intro q₁ q₂ hq
      have hedge : ∀ q : Fin 8, ∃ a b : Fin 6, (graphK2r 4).Adj a b ∧
          c.color (f a) (f b) = g q ∧
          a.val = q.val % 2 ∧ b.val = q.val / 2 + 2 := fun q => by
        refine ⟨⟨q.val % 2, by omega⟩, ⟨q.val / 2 + 2, by omega⟩,
          Or.inl ⟨by dsimp; omega, by dsimp; omega⟩, ?_, rfl, rfl⟩
        by_cases he : q.val % 2 = 0
        · simp [g, he, u, bot]
        · have ho : q.val % 2 = 1 := by omega
          simp [g, ho, v, bot]
      rcases hedge q₁ with ⟨a₁, b₁, ha₁, hc₁, ha1v, hb1v⟩
      rcases hedge q₂ with ⟨a₂, b₂, ha₂, hc₂, ha2v, hb2v⟩
      have hs := hrain ha₁ ha₂ (hc₁.trans (hq.trans hc₂.symm))
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; exact Fin.ext (by omega)
      · have := congrArg Fin.val ha; have := congrArg Fin.val hb; omega
    have hlist : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).Nodup := by decide
    simpa [g, List.map_cons, List.map_nil] using hlist.map hginj
  -- 4 disjoint pairs of elements of `Fin 9` mapped to `Fin 3` ⇒ some block gets `≥ 2` pairs = `≥ 4` distinct colors!
  let blk : Fin 4 → Fin 3 := fun i => P (c.color u (bot i))
  have hsum : ∑ j : Fin 3, (Finset.univ.filter (fun i : Fin 4 => blk i = j)).card = 4 := by
    have := Finset.card_eq_sum_card_fiberwise (f := blk) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _)
    simpa using this.symm
  have hex_big : ∃ j : Fin 3, 2 ≤ (Finset.univ.filter (fun i : Fin 4 => blk i = j)).card := by
    by_contra hall1; push Not at hall1
    have : ∑ j : Fin 3, (Finset.univ.filter (fun i : Fin 4 => blk i = j)).card ≤ 3 :=
      calc ∑ j : Fin 3, (Finset.univ.filter (fun i : Fin 4 => blk i = j)).card
          ≤ ∑ _j : Fin 3, 1 := Finset.sum_le_sum fun j _ => by have := hall1 j; omega
        _ = 3 := by simp
    omega
  rcases hex_big with ⟨j0, hj0⟩
  rcases Finset.exists_subset_card_eq hj0 with ⟨S2, hS2_sub, hS2_card⟩
  rcases Finset.card_eq_two.mp hS2_card with ⟨i₁, i₂, hi12, hS2_eq⟩
  have h1 : blk i₁ = j0 := (mem_filter.mp (hS2_sub (hS2_eq ▸ mem_insert_self i₁ _))).2
  have h2 : blk i₂ = j0 := (mem_filter.mp (hS2_sub (hS2_eq ▸ mem_insert_of_mem (mem_singleton_self i₂)))).2
  let fourCols : Finset (Fin 9) := {c.color u (bot i₁), c.color v (bot i₁), c.color u (bot i₂), c.color v (bot i₂)}
  have h4_sub : fourCols ⊆ Finset.univ.filter (fun a : Fin 9 => P a = j0) := by
    intro a ha; simp only [fourCols, mem_insert, mem_singleton] at ha
    refine mem_filter.mpr ⟨mem_univ a, ?_⟩
    rcases ha with rfl | rfl | rfl | rfl
    · exact h1
    · exact (htw (bot i₁) (hne_uv i₁).1 (hne_uv i₁).2).symm.trans h1
    · exact h2
    · exact (htw (bot i₂) (hne_uv i₂).1 (hne_uv i₂).2).symm.trans h2
  have h4_card : fourCols.card = 4 := by
    have hidx : ∀ i j : Fin 4, i ≠ j →
        c.color u (bot i) ≠ c.color v (bot i) ∧
        c.color u (bot i) ≠ c.color u (bot j) ∧
        c.color u (bot i) ≠ c.color v (bot j) ∧
        c.color v (bot i) ≠ c.color v (bot j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
    have ha := hidx i₁ i₂ hi12
    have hb := (hidx i₂ i₁ hi12.symm).2.2.1
    dsimp only [fourCols]
    rw [Finset.card_insert_of_notMem (by simp [ha.1, ha.2.1, ha.2.2.1]),
        Finset.card_insert_of_notMem (by simp [hb.symm, ha.2.2.2]),
        Finset.card_insert_of_notMem (by simp [(hidx i₂ i₁ hi12.symm).1]),
        Finset.card_singleton]
  have hle3 := (Finset.card_le_card h4_sub).trans (le_of_eq (hP j0))
  omega

/-- **Theorem 3B (`∀ t ≥ 1`):** No balanced `9`-coloring of `K_{9t+1}` has every pair
either exact color-twins or `Type-T` with `monoCount = 0`. -/
theorem no_all_typeT_twin_or_zero_mono_all_t {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t)
    (h : ∀ u v : Fin (9 * t + 1), u ≠ v →
      (∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → c.color u w = c.color v w) ∨
      (HasTripleBlockPartition c u v ∧ monoCount c u v = 0)) :
    False := by
  by_cases ht1 : t = 1
  · subst ht1
    -- At `t = 1`, exact color-twins imply `mono = 8 ≥ 1` and `∀ P, TripleTwin c P u v` (so every pair is Type-T!).
    have hallT : ∀ u v : Fin (9 * 1 + 1), u ≠ v → HasTripleBlockPartition c u v := by
      intro u v huv
      rcases h u v huv with htw | ⟨hT, _⟩
      · refine (hasTripleBlockPartition_iff_tripleTwin c huv).mpr
          ⟨fun a => ⟨a.val / 3, by omega⟩,
            fun j => by revert j; decide,
            Or.inr fun w hwu hwv => congrArg (fun a : Fin 9 => (⟨a.val / 3, by omega⟩ : Fin 3)) (htw w hwu hwv)⟩
      · exact hT
    exact not_hasRainbow_K24_of_all_typeT c hallT (hasRainbow_K24_m9_t1 c)
  · have ht2 : 2 ≤ t := by omega
    -- At `t ≥ 2`: exact twin relation `u ≡ v` makes each `N_α(0)` an exact twin class of size `t`.
    let twin (x y : Fin (9 * t + 1)) : Prop :=
      x = y ∨ ∀ w, w ≠ x → w ≠ y → c.color x w = c.color y w
    let u0 : Fin (9 * t + 1) := ⟨0, by omega⟩
    let E0 : Finset (Fin (9 * t + 1)) := c.colorNeighbors u0 0
    have hE0_card : E0.card = t := c.card_colorNeighbors u0 0
    rcases Finset.card_pos.mp (by rw [hE0_card]; omega) with ⟨v1, hv1⟩
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv1, hE0_card]; omega) with ⟨v2, hv2'⟩
    have hv2 : v2 ∈ E0 := (mem_erase.mp hv2').2
    have hv12 : v1 ≠ v2 := (mem_erase.mp hv2').1.symm
    have h1u : v1 ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hv1).1
    have h2u : v2 ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hv2).1
    -- `u0` is a mono cherry of color `0` for `(v1, v2)` ⇒ `v1 ≡ v2`!
    have htw12 : ∀ w, w ≠ v1 → w ≠ v2 → c.color v1 w = c.color v2 w := by
      rcases h v1 v2 hv12 with htw | ⟨_, hzero⟩
      · exact htw
      · exfalso
        have hpos : 0 < monoCount c v1 v2 := Finset.card_pos.mpr
          ⟨u0, mem_filter.mpr ⟨mem_univ u0, h1u.symm, h2u.symm,
            (c.symm v1 u0).trans ((BalancedColoring.mem_colorNeighbors.mp hv1).2.trans
              ((BalancedColoring.mem_colorNeighbors.mp hv2).2.symm.trans (c.symm u0 v2)))⟩⟩
        omega
    let d0 : Fin 9 := c.color v1 v2
    -- Every `x ∈ E0` is an exact twin of `v1` and `v2`, so `c.color v1 x = d0` for all `x ∈ E0 \ {v1}`!
    have hE0_col : ∀ x ∈ E0, x ≠ v1 → c.color v1 x = d0 := by
      intro x hx hxv1
      by_cases hxv2 : x = v2
      · subst hxv2; rfl
      have hxu : x ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hx).1
      have htw_2x : ∀ w, w ≠ v2 → w ≠ x → c.color v2 w = c.color x w := by
        rcases h v2 x (Ne.symm hxv2) with htw | ⟨_, hz⟩
        · exact htw
        · exfalso
          have hpos : 0 < monoCount c v2 x := Finset.card_pos.mpr
            ⟨u0, mem_filter.mpr ⟨mem_univ u0, h2u.symm, hxu.symm,
              (c.symm v2 u0).trans ((BalancedColoring.mem_colorNeighbors.mp hv2).2.trans
                ((BalancedColoring.mem_colorNeighbors.mp hx).2.symm.trans (c.symm u0 x)))⟩⟩
          omega
      exact (c.symm v1 x).trans ((htw_2x v1 hv12 (Ne.symm hxv1)).symm.trans (c.symm v2 v1))
    -- Case `d0 = 0`: `v1` has `t - 1` color-0 edges inside `E0` + edge `(v1, u0)` of color `0` = `t`,
    -- and `v2` is a mono cherry for `(u0, v1)` forcing `u0 ≡ v1`, so `|N_0(u0)|` has `v1`...
    -- Wait: `u0 ≡ v1` means for every `x ∈ N_1(u0)` (size `t`), `c(v1, x) = 1`; and for `v3 ∈ E0 \ {v1}`:
    -- `c(u0, v3) = 0 = c(v1, v3)`. Wait: `u0 ≡ v1` implies `c(u0, x) = c(v1, x)` for all `x ≠ u0, v1`.
    -- Taking `y ∈ N_1(u0)`, `c(v1, y) = 1`.
    -- Actually `c(v1, v2) = 0` gives `v2` is a mono cherry for `(u0, v1)` ⇒ `u0 ≡ v1`,
    -- and `v1` is a mono cherry for `(u0, v2)` ⇒ `u0 ≡ v2`, so `E0 ∪ {u0}` is a `0`-clique of size `t + 1`,
    -- giving `deg_0(u0) = t`, fine! Wait: then pick ANY `y ∈ N_1(u0)` (color 1 from `u0`):
    -- `u0 ≡ v1 ⇒ c(v1, y) = 1`, `u0 ≡ v2 ⇒ c(v2, y) = 1`, so `v1, v2` give `c(u0, y) = c(v1, y) = c(v2, y) = 1`,
    -- forcing ALL `t + 1` vertices of `E0 ∪ {u0}` to send color `1` to `y` ⇒ `deg_1(y) ≥ t + 1 > t`!!
    by_cases hd0 : d0 = 0
    · have htw_u1 : ∀ w, w ≠ u0 → w ≠ v1 → c.color u0 w = c.color v1 w := by
        rcases h u0 v1 h1u.symm with htw | ⟨_, hz⟩
        · exact htw
        · exfalso
          have hpos : 0 < monoCount c u0 v1 := Finset.card_pos.mpr
            ⟨v2, mem_filter.mpr ⟨mem_univ v2, h2u, hv12.symm,
              (BalancedColoring.mem_colorNeighbors.mp hv2).2.trans (show (0 : Fin 9) = c.color v1 v2 from hd0.symm)⟩⟩
          omega
      rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u0 1]; omega) with ⟨y, hy⟩
      have hyu : y ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hy).1
      have hcy : c.color u0 y = 1 := (BalancedColoring.mem_colorNeighbors.mp hy).2
      have hsub : insert u0 E0 ⊆ c.colorNeighbors y 1 := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hxE
        · exact BalancedColoring.mem_colorNeighbors.mpr ⟨hyu.symm, by rw [c.symm y u0]; exact hcy⟩
        · have hxu : x ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hxE).1
          have hxy : x ≠ y := fun h => by
            have := (BalancedColoring.mem_colorNeighbors.mp hxE).2
            rw [h, hcy] at this; revert this; decide
          refine BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, ?_⟩
          rw [c.symm y x]
          by_cases hxv1 : x = v1
          · subst hxv1; exact (htw_u1 y hyu hxy.symm).symm.trans hcy
          · have hxv2 : x ≠ v2 ∨ x = v2 := ne_or_eq x v2
            rcases hxv2 with hxv2 | rfl
            · have htw_u2 : ∀ w, w ≠ u0 → w ≠ v2 → c.color u0 w = c.color v2 w := by
                rcases h u0 v2 h2u.symm with htw | ⟨_, hz⟩
                · exact htw
                · exfalso
                  have hpos : 0 < monoCount c u0 v2 := Finset.card_pos.mpr
                    ⟨v1, mem_filter.mpr ⟨mem_univ v1, h1u, hv12,
                      (BalancedColoring.mem_colorNeighbors.mp hv1).2.trans (show (0 : Fin 9) = c.color v2 v1 by
                        rw [c.symm v2 v1]; exact hd0.symm)⟩⟩
                  omega
              have htw_1x : ∀ w, w ≠ v1 → w ≠ x → c.color v1 w = c.color x w := by
                rcases h v1 x (Ne.symm hxv1) with htw | ⟨_, hz⟩
                · exact htw
                · exfalso
                  have hpos : 0 < monoCount c v1 x := Finset.card_pos.mpr
                    ⟨u0, mem_filter.mpr ⟨mem_univ u0, h1u.symm, hxu.symm,
                      (c.symm v1 u0).trans ((BalancedColoring.mem_colorNeighbors.mp hv1).2.trans
                        ((BalancedColoring.mem_colorNeighbors.mp hxE).2.symm.trans (c.symm u0 x)))⟩⟩
                  omega
              have hv1_ne_y : y ≠ v1 := fun h => by
                have := (BalancedColoring.mem_colorNeighbors.mp hv1).2
                rw [← h, hcy] at this; revert this; decide
              exact (htw_1x y hv1_ne_y (Ne.symm hxy)).symm.trans
                ((htw_u1 y hyu hv1_ne_y).symm.trans hcy)
            · have htw_u2 : ∀ w, w ≠ u0 → w ≠ x → c.color u0 w = c.color x w := by
                rcases h u0 x h2u.symm with htw | ⟨_, hz⟩
                · exact htw
                · exfalso
                  have hpos : 0 < monoCount c u0 x := Finset.card_pos.mpr
                    ⟨v1, mem_filter.mpr ⟨mem_univ v1, h1u, hv12,
                      (BalancedColoring.mem_colorNeighbors.mp hv1).2.trans (show (0 : Fin 9) = c.color x v1 by
                        rw [c.symm x v1]; exact hd0.symm)⟩⟩
                  omega
              exact (htw_u2 y hyu hxy.symm).symm.trans hcy
      have hcard_le := (Finset.card_le_card hsub).trans (le_of_eq (c.card_colorNeighbors y 1))
      rw [Finset.card_insert_of_notMem (c.not_mem_colorNeighbors_self u0 0), hE0_card] at hcard_le
      omega
    · -- Case `d0 ≠ 0`: `v1` has `t - 1` color-`d0` edges inside `E0`, so must send `1` color-`d0` edge
      -- to some `w ∉ E0 ∪ {u0}`. Let `β := c.color u0 w` (`β ≠ 0`). Then every `z ∈ N_β(u0)` is an exact twin
      -- of `w`, forcing ALL `t` edges `v1 ↔ N_β(u0)` to have color `d0` ⇒ `deg_{d0}(v1) ≥ 2*t - 1 > t`!
      have hsub_E0 : E0.erase v1 ⊆ c.colorNeighbors v1 d0 := fun x hx =>
        BalancedColoring.mem_colorNeighbors.mpr
          ⟨(mem_erase.mp hx).1, hE0_col x (mem_erase.mp hx).2 (mem_erase.mp hx).1⟩
      have hdiff_pos : 0 < (c.colorNeighbors v1 d0 \ E0.erase v1).card := by
        have := Finset.card_sdiff_add_card_eq_card hsub_E0
        rw [c.card_colorNeighbors v1 d0, Finset.card_erase_of_mem hv1, hE0_card] at this
        omega
      rcases Finset.card_pos.mp hdiff_pos with ⟨w, hw⟩
      have hw_nb := (mem_sdiff.mp hw).1
      have hw_not := (mem_sdiff.mp hw).2
      have hwv1 : w ≠ v1 := (BalancedColoring.mem_colorNeighbors.mp hw_nb).1
      have hcw : c.color v1 w = d0 := (BalancedColoring.mem_colorNeighbors.mp hw_nb).2
      have hwu : w ≠ u0 := fun heq => by
        subst heq
        have := (BalancedColoring.mem_colorNeighbors.mp hv1).2
        rw [c.symm v1 u0, this] at hcw
        exact hd0 hcw.symm
      let β := c.color u0 w
      have hw_mem : w ∈ c.colorNeighbors u0 β := BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, rfl⟩
      have hβ0 : β ≠ 0 := fun h0 => hw_not (mem_erase.mpr ⟨hwv1,
        BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, h0⟩⟩)
      have hNb_sub : c.colorNeighbors u0 β ⊆ c.colorNeighbors v1 d0 := by
        intro z hz
        have hzu : z ≠ u0 := (BalancedColoring.mem_colorNeighbors.mp hz).1
        have hcz : c.color u0 z = β := (BalancedColoring.mem_colorNeighbors.mp hz).2
        have hzv1 : z ≠ v1 := fun h => hβ0 (by rw [← hcz, h, (BalancedColoring.mem_colorNeighbors.mp hv1).2])
        refine BalancedColoring.mem_colorNeighbors.mpr ⟨hzv1, ?_⟩
        by_cases hzw : z = w
        · subst hzw; exact hcw
        rcases h w z (Ne.symm hzw) with htw | ⟨_, hzero⟩
        · have heq := htw v1 hwv1.symm hzv1.symm
          rw [c.symm w v1, c.symm z v1] at heq
          exact heq.symm.trans hcw
        · exfalso
          have hpos : 0 < monoCount c w z := Finset.card_pos.mpr
            ⟨u0, mem_filter.mpr ⟨mem_univ u0, hwu.symm, hzu.symm,
              (c.symm w u0).trans (hcz.symm.trans (c.symm u0 z))⟩⟩
          omega
      have hdj : Disjoint (E0.erase v1) (c.colorNeighbors u0 β) := Finset.disjoint_left.mpr fun x h1 h2 =>
        hβ0 ((BalancedColoring.mem_colorNeighbors.mp h2).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp (mem_erase.mp h1).2).2)
      have hbig := (Finset.card_le_card (Finset.union_subset hsub_E0 hNb_sub)).trans
        (le_of_eq (c.card_colorNeighbors v1 d0))
      rw [Finset.card_union_of_disjoint hdj, Finset.card_erase_of_mem hv1, hE0_card,
        c.card_colorNeighbors u0 β] at hbig
      omega

/-- `FormalConjectures` bridge for `no_all_typeT_twin_or_zero_mono_all_t`. -/
theorem fc_no_all_typeT_twin_or_zero_mono_all_t {t : ℕ} (ht : 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (9 * t + 1)) (Fin 9)) (hbal : FCIsBalanced C)
    (h : ∀ u v : Fin (9 * t + 1), u ≠ v →
      (∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v →
        (balancedColoringOfFC (by decide) rfl C hbal).color u w =
        (balancedColoringOfFC (by decide) rfl C hbal).color v w) ∨
      (HasTripleBlockPartition (balancedColoringOfFC (by decide) rfl C hbal) u v ∧
       monoCount (balancedColoringOfFC (by decide) rfl C hbal) u v = 0)) :
    False :=
  no_all_typeT_twin_or_zero_mono_all_t ht (balancedColoringOfFC (by decide) rfl C hbal) h

/-- Direction vector `d_i` for the 4 affine line partitions of `𝔽₃²`:
`(1,0)=3, (0,1)=1, (1,1)=4, (1,2)=5`. -/
def f32LineDir (i : Fin 4) : Fin 9 :=
  match i.val with
  | 0 => 3 | 1 => 1 | 2 => 4 | _ => 5

/-- The 4 affine line partitions of `𝔽₃²` (cosets of `⟨d_i⟩`). -/
def f32LinePart (i : Fin 4) (a : Fin 9) : Fin 3 :=
  match i.val with
  | 0 => ⟨a.val % 3, by omega⟩
  | 1 => ⟨a.val / 3, by omega⟩
  | 2 => ⟨(a.val / 3 + 2 * (a.val % 3)) % 3, by omega⟩
  | _ => ⟨(a.val / 3 + a.val % 3) % 3, by omega⟩

lemma f32LinePart_is_triple (i : Fin 4) : TriplePartition (f32LinePart i) := by
  intro j; revert i j; decide

lemma f32LinePart_ortho (i j : Fin 4) (hij : i ≠ j) (a b : Fin 9) :
    f32LinePart i a = f32LinePart i b → f32LinePart j a = f32LinePart j b → a = b := by
  revert i j hij a b; decide

lemma f32LinePart_inter_formula (i j : Fin 4) (hij : i ≠ j) (c₀ p q x : Fin 9) :
    f32LinePart i x = f32LinePart i q → f32LinePart j x = f32LinePart j p →
    f32LinePart i p = f32LinePart i c₀ → f32LinePart j q = f32LinePart j c₀ →
    x = f32Sub (f32Add p q) c₀ := by
  revert i j hij c₀ p q x; decide

/-- Finite 4-line concurrency lemma: if 4 choices of cosets `(L₀, L₁, L₂, L₃)` (one per `f32LinePart i`)
cover all 9 elements of `Fin 9`, then there is a unique center `c₀ : Fin 9` belonging to all 4 lines! -/
lemma f32_four_lines_cover_iff_concurrent (k : Fin 4 → Fin 3) :
    (∀ a : Fin 9, ∃ i : Fin 4, f32LinePart i a = k i) →
    ∃ c₀ : Fin 9, ∀ i : Fin 4, f32LinePart i c₀ = k i := by
  intro hcov
  let fk : Fin 81 → (Fin 4 → Fin 3) := fun n i =>
    ⟨(n.val / (3 ^ i.val)) % 3, Nat.mod_lt _ (by decide)⟩
  have hdec : ∀ n : Fin 81,
      (∀ a : Fin 9, ∃ i : Fin 4, f32LinePart i a = fk n i) →
      ∃ c₀ : Fin 9, ∀ i : Fin 4, f32LinePart i c₀ = fk n i := by decide
  let idx : Fin 81 := ⟨(k 0).val + 3 * (k 1).val + 9 * (k 2).val + 27 * (k 3).val, by
    have := (k 0).isLt; have := (k 1).isLt; have := (k 2).isLt; have := (k 3).isLt; omega⟩
  have hfk : ∀ i : Fin 4, fk idx i = k i := by
    intro i; fin_cases i <;> exact Fin.ext (by
      have := (k 0).isLt; have := (k 1).isLt; have := (k 2).isLt; have := (k 3).isLt
      dsimp [fk, idx]; omega)
  have hcov' : ∀ a : Fin 9, ∃ i : Fin 4, f32LinePart i a = fk idx i := fun a => by
    rcases hcov a with ⟨i, hi⟩; exact ⟨i, hi.trans (hfk i).symm⟩
  rcases hdec idx hcov' with ⟨c₀, hc₀⟩
  exact ⟨c₀, fun i => (hc₀ i).trans (hfk i)⟩

open Classical in
/-- **Theorem 3C (Single-Vertex `𝔽₃²`-Line Refutation, `∀ t ≥ 1`, ZERO `monoCount` restriction!):**
If even a SINGLE vertex `u` in a balanced `9`-coloring of `K_{9t+1}` has every neighbor `v ≠ u`
lying in one of the 4 `𝔽₃²`-line `~`-relations with `u`, then there exists a pair `(x, y)`
that fails `HasTripleBlockPartition` over ALL 280 partitions! -/
theorem no_vertex_all_F32_line_typeT_all_t {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t) (u : Fin (9 * t + 1))
    (hu : ∀ v : Fin (9 * t + 1), v ≠ u → ∃ i : Fin 4, TripleTwin c (f32LinePart i) u v) :
    ∃ x y : Fin (9 * t + 1), x ≠ y ∧ ¬ HasTripleBlockPartition c x y := by
  let E (i : Fin 4) : Finset (Fin (9 * t + 1)) :=
    Finset.univ.filter (fun v => TripleTwin c (f32LinePart i) u v)
  let T : Finset (Fin (9 * t + 1)) :=
    Finset.univ.filter (fun v => v = u ∨ ∀ w, w ≠ u → w ≠ v → c.color u w = c.color v w)
  have huT : u ∈ T := mem_filter.mpr ⟨mem_univ u, Or.inl rfl⟩
  have hT_sub : ∀ i : Fin 4, T ⊆ E i := fun i v hv =>
    mem_filter.mpr ⟨mem_univ v, by
      rcases (mem_filter.mp hv).2 with rfl | htw
      · exact Or.inl rfl
      · exact Or.inr fun w hwu hwv => congrArg (f32LinePart i) (htw w hwu hwv)⟩
  have hEi_inter : ∀ i j : Fin 4, i ≠ j → E i ∩ E j = T := by
    intro i j hij; ext v; simp only [mem_inter, E, T, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hj⟩
      by_cases hvu : v = u
      · exact Or.inl hvu
      rcases hi with rfl | hi; · exact Or.inl rfl
      rcases hj with rfl | hj; · exact Or.inl rfl
      exact Or.inr fun w hwu hwv => f32LinePart_ortho i j hij _ _ (hi w hwu hwv) (hj w hwu hwv)
    · intro hv
      exact ⟨(mem_filter.mp (hT_sub i (mem_filter.mpr ⟨mem_univ v, hv⟩))).2,
             (mem_filter.mp (hT_sub j (mem_filter.mpr ⟨mem_univ v, hv⟩))).2⟩
  -- For any `i : Fin 4`, if `E i \ T` is nonempty, let `k i` be its unique internal line block!
  -- First show `T` is `c`-monochromatic of some color `c0`, and `E i` is `f32LinePart i`-mono!
  have hEi_ne_exists : ∀ i : Fin 4, (E i \ T).Nonempty →
      ∃ k : Fin 3, ∀ x ∈ E i, ∀ y ∈ E i, x ≠ y → f32LinePart i (c.color x y) = k := by
    intro i ⟨v, hv⟩
    have hvE := (mem_sdiff.mp hv).1
    have hvu : v ≠ u := fun h => (mem_sdiff.mp hv).2 (h ▸ huT)
    exact ⟨f32LinePart i (c.color u v), fun x hx y hy hxy =>
      tripleTwin_class_mono c (f32LinePart i) u x hx y hy u (hT_sub i huT) v hvE hxy hvu.symm⟩
  -- Every color `α : Fin 9` has `t ≥ 1` neighbors of `u`, so some `E i` gets `α`!
  -- Show `∀ i, (E i \ T).Nonempty` (otherwise the remaining ≤ 3 lines cover at most 7 colors — wait:
  -- if `T = {u}` and 3 lines meet at `c0`, they cover `1 + 2 + 2 + 2 = 7 < 9` colors; if `|T| ≥ 2`,
  -- `T` has color `c0`, and any `v ∈ E i \ T` puts `c(u,v)` in `k i`, so 3 lines still cover `≤ 7` or `≤ 8`!).
  -- First check `|T| ≤ t`:
  have hT_le : T.card ≤ t := by
    by_cases hT1 : T.card ≤ 1
    · omega
    rcases Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huT]; omega) with ⟨v, hv⟩
    let α0 := c.color u v
    have hmonoT : ∀ x ∈ T, x ≠ u → c.color u x = α0 := fun x hx hxu => by
      by_cases hxv : x = v
      · subst hxv; rfl
      have htw := ((mem_filter.mp (mem_erase.mp hv).2).2).resolve_left (mem_erase.mp hv).1
      -- Actually `c(u, x) = c(v, x)` if `x ~ v`, wait: `T` is exact-twin!
      have htw_u : ∀ w, w ≠ u → w ≠ x → c.color u w = c.color x w :=
        ((mem_filter.mp hx).2).resolve_left hxu
      have hvx : v ≠ x := Ne.symm hxv
      have h1 := htw x hxu (Ne.symm hvx) -- `c(u,x) = c(v,x)`
      have h2 := htw_u v (mem_erase.mp hv).1 hvx -- `c(u,v) = c(x,v)`
      exact h1.trans ((c.symm v x).trans h2.symm)
    have hsub : T.erase u ⊆ c.colorNeighbors u α0 := fun x hx =>
      BalancedColoring.mem_colorNeighbors.mpr ⟨(mem_erase.mp hx).1, hmonoT x (mem_erase.mp hx).2 (mem_erase.mp hx).1⟩
    have hle := (Finset.card_le_card hsub).trans (le_of_eq (c.card_colorNeighbors u α0))
    rw [Finset.card_erase_of_mem huT] at hle
    -- If `T.card = t + 1`, then `c(u, x) = α0` for all `x ∈ T \ {u}`, and any `w ∉ T` sees ALL `t+1` vertices of `T` in one color `≠ α0`!
    by_contra hbig
    have hTeq : T.card = t + 1 := by omega
    rcases Finset.card_pos.mp (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ T),
        Finset.card_univ, Fintype.card_fin, hTeq]; omega : 0 < (Finset.univ \ T).card) with ⟨w, hw⟩
    have hwT : w ∉ T := (mem_sdiff.mp hw).2
    let β := c.color w u
    have hsub_w : T ⊆ c.colorNeighbors w β := fun x hx => by
      refine BalancedColoring.mem_colorNeighbors.mpr ⟨fun h => hwT (h ▸ hx), ?_⟩
      rcases (mem_filter.mp hx).2 with rfl | htw
      · rfl
      · dsimp only [β]; rw [c.symm w x, c.symm w u]
        exact (htw w (fun h => hwT (h ▸ huT)) (fun h => hwT (h ▸ hx))).symm
    have hle_w := (Finset.card_le_card hsub_w).trans (le_of_eq (c.card_colorNeighbors w β))
    omega
  -- Now prove: for every `i`, `E i \ T` is nonempty AND all 4 lines are concurrent at a unique `c0`!
  -- Actually, assign `k i` to be `f32LinePart i (c.color u v)` if `v ∈ E i \ T`, else `0`!
  let k (i : Fin 4) : Fin 3 :=
    if h : (E i \ T).Nonempty then f32LinePart i (c.color u h.choose) else 0
  have hcov_k : ∀ a : Fin 9, ∃ i : Fin 4, f32LinePart i a = k i := by
    intro a
    -- Case 1: some `w ∈ c.colorNeighbors u a` lies in `E i \ T`!
    by_cases hex : ∃ w ∈ c.colorNeighbors u a, w ∉ T
    · rcases hex with ⟨w, hw, hwT⟩
      have hwu : w ≠ u := (BalancedColoring.mem_colorNeighbors.mp hw).1
      have hca : c.color u w = a := (BalancedColoring.mem_colorNeighbors.mp hw).2
      rcases hu w hwu with ⟨i, hi⟩
      have hwE : w ∈ E i := mem_filter.mpr ⟨mem_univ w, hi⟩
      have hne : (E i \ T).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwE, hwT⟩⟩
      refine ⟨i, ?_⟩
      simp only [k, dif_pos hne]
      have hvc : hne.choose ∈ E i := (mem_sdiff.mp hne.choose_spec).1
      have hvu : hne.choose ≠ u := fun h => (mem_sdiff.mp hne.choose_spec).2 (h ▸ huT)
      rw [← hca]
      exact tripleTwin_class_mono c (f32LinePart i) u u (hT_sub i huT) w hwE u (hT_sub i huT) hne.choose hvc hwu.symm hvu.symm
    · -- Case 2: ALL `t` neighbors of `u` in color `a` lie in `T`!
      -- Since `|T \ {u}| ≤ t - 1`, this is impossible!
      push Not at hex
      have hsub : c.colorNeighbors u a ⊆ T.erase u := fun w hw =>
        mem_erase.mpr ⟨(BalancedColoring.mem_colorNeighbors.mp hw).1, hex w hw⟩
      have hle := (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem huT])
      rw [c.card_colorNeighbors u a] at hle
      omega
  rcases f32_four_lines_cover_iff_concurrent k hcov_k with ⟨c₀, hc₀⟩
  -- Every color `α ≠ c0` belongs to a UNIQUE line `L_i = {a | f32LinePart i a = k i}`!
  have huniq_line : ∀ a : Fin 9, a ≠ c₀ → ∃! i : Fin 4, f32LinePart i a = k i := by
    intro a ha
    rcases hcov_k a with ⟨i, hi⟩
    refine ⟨i, hi, fun j hj => ?_⟩
    by_contra hji
    exact ha (f32LinePart_ortho j i hji a c₀ (hj.trans (hc₀ j).symm) (hi.trans (hc₀ i).symm))
  -- Therefore EVERY `E i \ T` contains BOTH `N_{c0 + d_i}(u)` and `N_{c0 + 2 d_i}(u)` (each size `t`)!
  have hpart_dir_aux : ∀ (i : Fin 4) (x : Fin 9),
      f32LinePart i (f32Add x (f32LineDir i)) = f32LinePart i x ∧
      f32LinePart i (f32Add x (f32Neg (f32LineDir i))) = f32LinePart i x := by decide
  have hdir_ne_aux : ∀ (i : Fin 4) (x : Fin 9),
      f32Add x (f32LineDir i) ≠ x ∧
      f32Add x (f32Neg (f32LineDir i)) ≠ x ∧
      f32Add x (f32LineDir i) ≠ f32Add x (f32Neg (f32LineDir i)) := by decide
  have hpart_dir : ∀ i : Fin 4, f32LinePart i (f32Add c₀ (f32LineDir i)) = k i ∧
      f32LinePart i (f32Add c₀ (f32Neg (f32LineDir i))) = k i := by
    intro i; rw [← hc₀ i]; exact hpart_dir_aux i c₀
  have hdir_ne : ∀ i : Fin 4, f32Add c₀ (f32LineDir i) ≠ c₀ ∧
      f32Add c₀ (f32Neg (f32LineDir i)) ≠ c₀ ∧
      f32Add c₀ (f32LineDir i) ≠ f32Add c₀ (f32Neg (f32LineDir i)) :=
    fun i => hdir_ne_aux i c₀
  -- For any `x ∈ c.colorNeighbors u α` with `α ≠ c0`, if `f32LinePart i α = k i`, then `x ∈ E i \ T`!
  have hNb_in_Ei : ∀ (i : Fin 4) (α : Fin 9), α ≠ c₀ → f32LinePart i α = k i →
      c.colorNeighbors u α ⊆ E i \ T := by
    intro i α hαc hαi w hw
    have hwu : w ≠ u := (BalancedColoring.mem_colorNeighbors.mp hw).1
    have hca : c.color u w = α := (BalancedColoring.mem_colorNeighbors.mp hw).2
    have hw_not_T : w ∉ T := by
      intro hwT
      have hline_ne : ∀ j : Fin 4, (E j \ T).Nonempty := by
        intro j
        have hdiff_pos : 0 < (c.colorNeighbors u (f32Add c₀ (f32LineDir j)) \ T.erase u).card := by
          have h1 : (T.erase u).card ≤ t - 1 := by rw [Finset.card_erase_of_mem huT]; omega
          have h2 : (c.colorNeighbors u (f32Add c₀ (f32LineDir j))).card = t := c.card_colorNeighbors _ _
          have hsd := Finset.card_sdiff_add_card_inter (c.colorNeighbors u (f32Add c₀ (f32LineDir j))) (T.erase u)
          have hin : (c.colorNeighbors u (f32Add c₀ (f32LineDir j)) ∩ T.erase u).card ≤ (T.erase u).card :=
            Finset.card_le_card Finset.inter_subset_right
          omega
        rcases Finset.card_pos.mp hdiff_pos with ⟨z, hz⟩
        have hzn := (mem_sdiff.mp hz).1
        have hzt : z ∉ T.erase u := (mem_sdiff.mp hz).2
        have hzu : z ≠ u := (BalancedColoring.mem_colorNeighbors.mp hzn).1
        have hcz : c.color u z = f32Add c₀ (f32LineDir j) := (BalancedColoring.mem_colorNeighbors.mp hzn).2
        have hz_not_T : z ∉ T := fun h => hzt (mem_erase.mpr ⟨hzu, h⟩)
        rcases hu z hzu with ⟨j', hj'⟩
        have hzE' : z ∈ E j' := mem_filter.mpr ⟨mem_univ z, hj'⟩
        have hne' : (E j' \ T).Nonempty := ⟨z, mem_sdiff.mpr ⟨hzE', hz_not_T⟩⟩
        have hkj' : f32LinePart j' (f32Add c₀ (f32LineDir j)) = k j' := by
          simp only [k, dif_pos hne']
          have hvE' := (mem_sdiff.mp hne'.choose_spec).1
          have hvu' : hne'.choose ≠ u := fun h => (mem_sdiff.mp hne'.choose_spec).2 (h ▸ huT)
          rw [← hcz]
          exact tripleTwin_class_mono c (f32LinePart j') u u (hT_sub j' huT) z hzE'
            u (hT_sub j' huT) hne'.choose hvE' hzu.symm hvu'.symm
        have hjeq : j' = j := (huniq_line _ (hdir_ne j).1).unique hkj' (hpart_dir j).1
        exact hjeq ▸ hne'
      have hα_all : ∀ j : Fin 4, f32LinePart j α = k j := by
        intro j
        have hne := hline_ne j
        simp only [k, dif_pos hne]
        have hvE := (mem_sdiff.mp hne.choose_spec).1
        have hvu : hne.choose ≠ u := fun h => (mem_sdiff.mp hne.choose_spec).2 (h ▸ huT)
        rw [← hca]
        exact tripleTwin_class_mono c (f32LinePart j) u u (hT_sub j huT) w (hT_sub j hwT)
          u (hT_sub j huT) hne.choose hvE hwu.symm hvu.symm
      exact hαc (f32LinePart_ortho 0 1 (by decide) α c₀
        ((hα_all 0).trans (hc₀ 0).symm) ((hα_all 1).trans (hc₀ 1).symm))
    rcases hu w hwu with ⟨i', hi'⟩
    have hwE' : w ∈ E i' := mem_filter.mpr ⟨mem_univ w, hi'⟩
    have hne' : (E i' \ T).Nonempty := ⟨w, mem_sdiff.mpr ⟨hwE', hw_not_T⟩⟩
    have hαi' : f32LinePart i' α = k i' := by
      simp only [k, dif_pos hne']
      have hvE' := (mem_sdiff.mp hne'.choose_spec).1
      have hvu' : hne'.choose ≠ u := fun h => (mem_sdiff.mp hne'.choose_spec).2 (h ▸ huT)
      rw [← hca]
      exact tripleTwin_class_mono c (f32LinePart i') u u (hT_sub i' huT) w hwE'
        u (hT_sub i' huT) hne'.choose hvE' hwu.symm hvu'.symm
    have heq : i' = i := (huniq_line α hαc).unique hαi' hαi
    exact mem_sdiff.mpr ⟨heq ▸ hwE', hw_not_T⟩
  -- Deduce `k i` is exact for all `i : Fin 4` and `c(u, x) = c0` for all `x ∈ T \ {u}`!
  have hEi_line_mono : ∀ (i : Fin 4), ∀ x ∈ E i, ∀ y ∈ E i, x ≠ y → f32LinePart i (c.color x y) = k i := by
    intro i x hx y hy hxy
    have hne : (E i \ T).Nonempty := by
      rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32LineDir i))]; omega) with ⟨z, hz⟩
      exact ⟨z, hNb_in_Ei i _ (hdir_ne i).1 (hpart_dir i).1 hz⟩
    have hvE := (mem_sdiff.mp hne.choose_spec).1
    have hvu : hne.choose ≠ u := fun h => (mem_sdiff.mp hne.choose_spec).2 (h ▸ huT)
    simp only [k, dif_pos hne]
    exact tripleTwin_class_mono c (f32LinePart i) u x hx y hy u (hT_sub i huT) hne.choose hvE hxy hvu.symm
  have hT_col : ∀ x ∈ T, x ≠ u → c.color u x = c₀ := by
    intro x hx hxu
    have hall_k : ∀ i : Fin 4, f32LinePart i (c.color u x) = k i := fun i =>
      hEi_line_mono i u (hT_sub i huT) x (hT_sub i hx) hxu.symm
    exact f32LinePart_ortho 0 1 (by decide) _ c₀
      ((hall_k 0).trans (hc₀ 0).symm) ((hall_k 1).trans (hc₀ 1).symm)
  -- Partition `E i \ T = A i ∪ B1 i ∪ B2 i`!
  let A (i : Fin 4) : Finset (Fin (9 * t + 1)) := (E i \ T).filter (fun x => c.color u x = c₀)
  let B1 (i : Fin 4) : Finset (Fin (9 * t + 1)) := c.colorNeighbors u (f32Add c₀ (f32LineDir i))
  let B2 (i : Fin 4) : Finset (Fin (9 * t + 1)) := c.colorNeighbors u (f32Add c₀ (f32Neg (f32LineDir i)))
  have hB1_sub : ∀ i : Fin 4, B1 i ⊆ E i \ T := fun i => hNb_in_Ei i _ (hdir_ne i).1 (hpart_dir i).1
  have hB2_sub : ∀ i : Fin 4, B2 i ⊆ E i \ T := fun i => hNb_in_Ei i _ (hdir_ne i).2.1 (hpart_dir i).2
  have hline_elems : ∀ (i : Fin 4) (α : Fin 9), f32LinePart i α = k i →
      α = c₀ ∨ α = f32Add c₀ (f32LineDir i) ∨ α = f32Add c₀ (f32Neg (f32LineDir i)) := by
    have haux : ∀ (i : Fin 4) (a α : Fin 9), f32LinePart i α = f32LinePart i a →
        α = a ∨ α = f32Add a (f32LineDir i) ∨ α = f32Add a (f32Neg (f32LineDir i)) := by decide
    intro i α hα; rw [← hc₀ i] at hα; exact haux i c₀ α hα
  have hEi_sdiff_eq : ∀ i : Fin 4, E i \ T = A i ∪ B1 i ∪ B2 i := by
    intro i; ext x; simp only [A, B1, B2, mem_union, mem_filter, BalancedColoring.mem_colorNeighbors]
    constructor
    · intro hx
      have hxE := (mem_sdiff.mp hx).1
      have hxu : x ≠ u := fun h => (mem_sdiff.mp hx).2 (h ▸ huT)
      have hlin := hEi_line_mono i u (hT_sub i huT) x hxE hxu.symm
      rcases hline_elems i (c.color u x) hlin with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hx, h0⟩)
      · exact Or.inl (Or.inr ⟨hxu, h1⟩)
      · exact Or.inr ⟨hxu, h2⟩
    · rintro ((⟨hx, _⟩ | hx) | hx)
      · exact hx
      · exact hB1_sub i (BalancedColoring.mem_colorNeighbors.mpr hx)
      · exact hB2_sub i (BalancedColoring.mem_colorNeighbors.mpr hx)
  -- Cross-block color formula: `∀ i ≠ j, ∀ p ∈ E i \ T, ∀ q ∈ E j \ T, c(p, q) = c(u, p) + c(u, q) - c₀`!
  have hcross_col : ∀ (i j : Fin 4), i ≠ j → ∀ p ∈ E i \ T, ∀ q ∈ E j \ T,
      c.color p q = f32Sub (f32Add (c.color u p) (c.color u q)) c₀ := by
    intro i j hij p hp q hq
    have hpu : p ≠ u := fun h => (mem_sdiff.mp hp).2 (h ▸ huT)
    have hqu : q ≠ u := fun h => (mem_sdiff.mp hq).2 (h ▸ huT)
    have hpq : p ≠ q := fun h => (mem_sdiff.mp hp).2 (hEi_inter i j hij ▸ mem_inter.mpr ⟨(mem_sdiff.mp hp).1, h ▸ (mem_sdiff.mp hq).1⟩)
    have hi_eq : f32LinePart i (c.color p q) = f32LinePart i (c.color u q) :=
      ((mem_filter.mp (mem_sdiff.mp hp).1).2.resolve_left hpu.symm) q hqu hpq.symm |>.symm
    have hj_eq : f32LinePart j (c.color p q) = f32LinePart j (c.color u p) := by
      rw [c.symm p q]
      exact ((mem_filter.mp (mem_sdiff.mp hq).1).2.resolve_left hqu.symm) p hpu hpq |>.symm
    have hpi : f32LinePart i (c.color u p) = f32LinePart i c₀ :=
      (hEi_line_mono i u (hT_sub i huT) p (mem_sdiff.mp hp).1 hpu.symm).trans (hc₀ i).symm
    have hqj : f32LinePart j (c.color u q) = f32LinePart j c₀ :=
      (hEi_line_mono j u (hT_sub j huT) q (mem_sdiff.mp hq).1 hqu.symm).trans (hc₀ j).symm
    exact f32LinePart_inter_formula i j hij c₀ (c.color u p) (c.color u q) (c.color p q)
      hi_eq hj_eq hpi hqj
  -- Count color `c0` neighbors of `u`: `(T.erase u).card + ∑ i : Fin 4, (A i).card = t`!
  have hsum_a : (T.erase u).card + ∑ i : Fin 4, (A i).card = t := by
    have hU : c.colorNeighbors u c₀ = T.erase u ∪ Finset.univ.biUnion A := by
      ext x; simp only [BalancedColoring.mem_colorNeighbors, mem_union, mem_erase, mem_biUnion, mem_univ,
        true_and, A, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨hxu, hc⟩
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxu, hxT⟩
        · rcases hu x hxu with ⟨i, hi⟩
          exact Or.inr ⟨i, ⟨mem_filter.mpr ⟨mem_univ x, hi⟩, hxT⟩, hc⟩
      · rintro (⟨hxu, hxT⟩ | ⟨i, ⟨_, hxnotT⟩, hc⟩)
        · exact ⟨hxu, hT_col x hxT hxu⟩
        · exact ⟨fun h => hxnotT (h ▸ huT), hc⟩
    have hdj_TA : Disjoint (T.erase u) (Finset.univ.biUnion A) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases mem_biUnion.mp h2 with ⟨i, _, hi⟩
      exact (mem_sdiff.mp (mem_filter.mp hi).1).2 (mem_erase.mp h1).2
    have hdj_A : ((Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A := fun i _ j _ hij => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact (mem_sdiff.mp (mem_filter.mp h1).1).2
        (hEi_inter i j hij ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h1).1).1, (mem_sdiff.mp (mem_filter.mp h2).1).1⟩)
    have hc0_card := c.card_colorNeighbors u c₀
    rw [hU, Finset.card_union_of_disjoint hdj_TA, Finset.card_biUnion hdj_A] at hc0_card
    exact hc0_card
  -- For EVERY `y ∈ B1 j`: outside `E j \ T`, `y` sends color `c0 + d_j` to ALL of `T` and ALL of `A i` (`i ≠ j`)!
  have hB1_out : ∀ (j : Fin 4) (y : Fin (9 * t + 1)), y ∈ B1 j →
      (T ∪ (Finset.univ.erase j).biUnion A) ⊆ c.colorNeighbors y (f32Add c₀ (f32LineDir j)) := by
    intro j y hy x hx
    have hyE := hB1_sub j hy
    have hyu := (BalancedColoring.mem_colorNeighbors.mp hy).1
    have hcy := (BalancedColoring.mem_colorNeighbors.mp hy).2
    rcases mem_union.mp hx with hxT | hxA
    · have hxy : x ≠ y := fun h => (mem_sdiff.mp hyE).2 (h ▸ hxT)
      refine BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, ?_⟩
      rcases (mem_filter.mp hxT).2 with h_eq | htw
      · rw [h_eq, c.symm y u, hcy]
      · rw [c.symm y x, (htw y hyu hxy.symm).symm, hcy]
    · rcases mem_biUnion.mp hxA with ⟨i, hi, hxAi⟩
      have hij : i ≠ j := (mem_erase.mp hi).1
      have hxE := (mem_filter.mp hxAi).1
      have hcx := (mem_filter.mp hxAi).2
      have hxy : x ≠ y := fun h => (mem_sdiff.mp hxE).2
        (hEi_inter i j hij ▸ mem_inter.mpr ⟨(mem_sdiff.mp hxE).1, h ▸ (mem_sdiff.mp hyE).1⟩)
      refine BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, ?_⟩
      rw [c.symm y x, hcross_col i j hij x hxE y hyE, hcx, hcy]
      rw [f32Add_comm c₀ (f32Add c₀ (f32LineDir j)), f32Sub_add_cancel]
  -- Hence `a_0 ≥ 1` (`|A 0| ≥ 1`) AND every `y ∈ B1 0` has at most `a_0 - 1` neighbors of color `c0 + d_0` inside `E 0 \ T`!
  have hB1_in_le : ∀ (j : Fin 4) (y : Fin (9 * t + 1)), y ∈ B1 j →
      ((c.colorNeighbors y (f32Add c₀ (f32LineDir j))) ∩ (E j \ T)).card + 1 ≤ (A j).card := by
    intro j y hy
    let out := T ∪ (Finset.univ.erase j).biUnion A
    have hdj_out_in : Disjoint out (E j \ T) := by
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h2).2 h1,
        Finset.disjoint_left.mpr fun x h1 h2 => ?_⟩
      rcases mem_biUnion.mp h1 with ⟨i, hi, hxAi⟩
      have hij : i ≠ j := (mem_erase.mp hi).1
      exact (mem_sdiff.mp h2).2
        (hEi_inter i j hij ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxAi).1).1, (mem_sdiff.mp h2).1⟩)
    have hdj_TA : Disjoint T ((Finset.univ.erase j).biUnion A) := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases mem_biUnion.mp h2 with ⟨i, _, hi⟩
      exact (mem_sdiff.mp (mem_filter.mp hi).1).2 h1
    have hdj_A : ((Finset.univ.erase j : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint A :=
      fun i _ i' _ hne => by
        dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h1).1).2
          (hEi_inter i i' hne ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp h1).1).1, (mem_sdiff.mp (mem_filter.mp h2).1).1⟩)
    have hout_card : out.card = (T.erase u).card + 1 + ∑ i ∈ Finset.univ.erase j, (A i).card := by
      dsimp only [out]
      rw [Finset.card_union_of_disjoint hdj_TA, Finset.card_biUnion hdj_A,
        ← Finset.card_erase_add_one huT]
    have hsum_split : ∑ i : Fin 4, (A i).card = (A j).card + ∑ i ∈ Finset.univ.erase j, (A i).card :=
      (Finset.add_sum_erase _ _ (mem_univ j)).symm
    have htot := Finset.card_le_card
      (Finset.union_subset (hB1_out j y hy) (Finset.inter_subset_left (s₂ := E j \ T)))
    rw [Finset.card_union_of_disjoint (hdj_out_in.mono_right (Finset.inter_subset_right (s₁ := c.colorNeighbors y (f32Add c₀ (f32LineDir j))))),
      c.card_colorNeighbors y _, hout_card] at htot
    omega
  -- Pick `x ∈ A 0` and `w ∈ (A 0 \ {x}) ∪ B2 0` with `c.color x w = c0 + d_0` by counting `c0 + d_0` edges from `A 0`!
  have hA0_pos : 0 < (A 0).card := by
    rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32LineDir 0))]; omega) with ⟨y0, hy0⟩
    have := hB1_in_le 0 y0 hy0; omega
  have hA0_in : ∀ x ∈ A 0, c.colorNeighbors x (f32Add c₀ (f32LineDir 0)) ⊆ E 0 \ T := by
    intro x hx z hz
    have hzx := (BalancedColoring.mem_colorNeighbors.mp hz).1
    have hcz := (BalancedColoring.mem_colorNeighbors.mp hz).2
    have hcx := (mem_filter.mp hx).2
    have hxE := (mem_filter.mp hx).1
    have hxu : x ≠ u := fun h => (mem_sdiff.mp hxE).2 (h ▸ huT)
    have hz_not_T : z ∉ T := fun hzT => by
      rcases (mem_filter.mp hzT).2 with h_eq | htw
      · rw [h_eq] at hcz; rw [c.symm x u, hcx] at hcz; exact (hdir_ne 0).1 hcz.symm
      · have h1 := (htw x hxu (Ne.symm hzx)).trans ((c.symm z x).trans hcz)
        rw [hcx] at h1; exact (hdir_ne 0).1 h1.symm
    have hzu : z ≠ u := fun h => hz_not_T (h ▸ huT)
    rcases hu z hzu with ⟨j, hj⟩
    have hzE : z ∈ E j := mem_filter.mpr ⟨mem_univ z, hj⟩
    by_cases hj0 : j = 0
    · exact mem_sdiff.mpr ⟨hj0 ▸ hzE, hz_not_T⟩
    · exfalso
      have hcr := hcross_col 0 j (Ne.symm hj0) x hxE z (mem_sdiff.mpr ⟨hzE, hz_not_T⟩)
      rw [hcz, hcx, f32Add_comm c₀ (c.color u z), f32Sub_add_cancel] at hcr
      have hlin := (hEi_line_mono j u (hT_sub j huT) z hzE hzu.symm)
      rw [← hcr] at hlin
      exact hj0 ((huniq_line _ (hdir_ne 0).1).unique hlin (hpart_dir 0).1)
  have hex_xw : ∃ x ∈ A 0, ∃ w ∈ E 0 \ T, w ∉ B1 0 ∧ w ≠ x ∧ c.color x w = f32Add c₀ (f32LineDir 0) := by
    by_contra hnone; push Not at hnone
    -- Then every `x ∈ A 0` sends all `t` of its `c0 + d_0` edges into `B1 0`!
    have hsum_L : ∑ x ∈ A 0, (c.colorNeighbors x (f32Add c₀ (f32LineDir 0))).card = (A 0).card * t := by
      simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
    have hsum_eq : ∑ x ∈ A 0, (c.colorNeighbors x (f32Add c₀ (f32LineDir 0))).card =
        ∑ y ∈ B1 0, ((c.colorNeighbors y (f32Add c₀ (f32LineDir 0))) ∩ A 0).card := by
      have h1 : ∀ x ∈ A 0, (c.colorNeighbors x (f32Add c₀ (f32LineDir 0))).card =
          ∑ y ∈ B1 0, if y ∈ c.colorNeighbors x (f32Add c₀ (f32LineDir 0)) then 1 else 0 := by
        intro x hx; rw [← Finset.card_filter]; congr 1; ext y; simp only [mem_filter]
        refine ⟨fun hy => ⟨?_, hy⟩, fun h => h.2⟩
        by_contra hny
        have hyE := hA0_in x hx hy
        exact hnone x hx y hyE hny (BalancedColoring.mem_colorNeighbors.mp hy).1
          (BalancedColoring.mem_colorNeighbors.mp hy).2
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.card_filter]; congr 1; ext x
      simp only [mem_filter, mem_inter, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hxA, hyx, hcy⟩; exact ⟨⟨hyx.symm, (c.symm y x).trans hcy⟩, hxA⟩
      · rintro ⟨⟨hxy, hcx⟩, hxA⟩; exact ⟨hxA, hxy.symm, (c.symm x y).trans hcx⟩
    have hsum_R : ∑ y ∈ B1 0, ((c.colorNeighbors y (f32Add c₀ (f32LineDir 0))) ∩ A 0).card ≤
        t * ((A 0).card - 1) := by
      calc ∑ y ∈ B1 0, ((c.colorNeighbors y (f32Add c₀ (f32LineDir 0))) ∩ A 0).card
          ≤ ∑ y ∈ B1 0, ((c.colorNeighbors y (f32Add c₀ (f32LineDir 0))) ∩ (E 0 \ T)).card :=
            Finset.sum_le_sum fun y _ => Finset.card_le_card
              (Finset.inter_subset_inter_left (fun x hx => (mem_filter.mp hx).1))
        _ ≤ ∑ _y ∈ B1 0, ((A 0).card - 1) := Finset.sum_le_sum fun y hy => by
            have := hB1_in_le 0 y hy; omega
        _ = t * ((A 0).card - 1) := by
            simp [Finset.sum_const, smul_eq_mul, B1, c.card_colorNeighbors]
    rw [hsum_eq] at hsum_L
    have hbad : (A 0).card * t ≤ t * ((A 0).card - 1) := hsum_L ▸ hsum_R
    rw [mul_comm (A 0).card t] at hbad
    have hle := Nat.le_of_mul_le_mul_left hbad ht
    omega
  rcases hex_xw with ⟨x, hxA, w, hwE, hw_not_B1, hwx, hcxw⟩
  -- Pick `y ∈ B1 1`, `z21 ∈ B1 2`, `z31 ∈ B1 3`, `z22 ∈ B2 2`, `z32 ∈ B2 3`!
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32LineDir 1))]; omega) with ⟨y, hy⟩
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32LineDir 2))]; omega) with ⟨z21, hz21⟩
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32LineDir 3))]; omega) with ⟨z31, hz31⟩
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32Neg (f32LineDir 2)))]; omega) with ⟨z22, hz22⟩
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u (f32Add c₀ (f32Neg (f32LineDir 3)))]; omega) with ⟨z32, hz32⟩
  have hxy : x ≠ y := fun h => (mem_sdiff.mp (mem_filter.mp hxA).1).2
    (hEi_inter 0 1 (by decide) ▸ mem_inter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hxA).1).1, h ▸ (mem_sdiff.mp (hB1_sub 1 hy)).1⟩)
  refine ⟨x, y, hxy, fun hT => ?_⟩
  rcases (hasTripleBlockPartition_iff_tripleTwin c hxy).mp hT with ⟨P, hP, htw⟩
  rcases htw with rfl | htw; · exact hxy rfl
  have hxE := (mem_filter.mp hxA).1
  have hcx := (mem_filter.mp hxA).2
  have hyE := hB1_sub 1 hy
  have hcy := (BalancedColoring.mem_colorNeighbors.mp hy).2
  have hxu : x ≠ u := fun h => (mem_sdiff.mp hxE).2 (h ▸ huT)
  have hyu : y ≠ u := (BalancedColoring.mem_colorNeighbors.mp hy).1
  have hwy : w ≠ y := fun h => (mem_sdiff.mp hwE).2
    (hEi_inter 0 1 (by decide) ▸ mem_inter.mpr ⟨(mem_sdiff.mp hwE).1, h ▸ (mem_sdiff.mp hyE).1⟩)
  have hne_cross : ∀ (j : Fin 4) (z : Fin (9 * t + 1)), j ≠ 0 → j ≠ 1 → z ∈ E j \ T → z ≠ x ∧ z ≠ y :=
    fun j z hj0 hj1 hz =>
      ⟨fun h => (mem_sdiff.mp hz).2 (hEi_inter j 0 hj0 ▸ mem_inter.mpr ⟨(mem_sdiff.mp hz).1, h ▸ (mem_sdiff.mp hxE).1⟩),
       fun h => (mem_sdiff.mp hz).2 (hEi_inter j 1 hj1 ▸ mem_inter.mpr ⟨(mem_sdiff.mp hz).1, h ▸ (mem_sdiff.mp hyE).1⟩)⟩
  -- Translate every color relative to `c0` via `g a := P (f32Add c₀ a)`!
  let g (a : Fin 9) : Fin 3 := P (f32Add c₀ a)
  have hg_card : ∀ j : Fin 3, (Finset.univ.filter (fun a : Fin 9 => g a = j)).card = 3 := by
    intro j
    have hbij : (Finset.univ.filter (fun a : Fin 9 => g a = j)).card =
        (Finset.univ.filter (fun b : Fin 9 => P b = j)).card :=
      Finset.card_bij (fun a _ => f32Add c₀ a)
        (fun a ha => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩)
        (fun _ _ _ _ h => f32Add_left_injective c₀ h)
        (fun b hb => ⟨f32Sub b c₀, mem_filter.mpr ⟨mem_univ _, by
          dsimp [g]; rw [f32Add_sub_cancel]; exact (mem_filter.mp hb).2⟩, f32Add_sub_cancel c₀ b⟩)
    rw [hbij, hP j]
  have hpair_g : ∀ z : Fin (9 * t + 1), z ≠ x → z ≠ y →
      g (f32Sub (c.color x z) c₀) = g (f32Sub (c.color y z) c₀) := fun z hzx hzy => by
    dsimp [g]; rw [f32Add_sub_cancel, f32Add_sub_cancel]; exact htw z hzx hzy
  have hsub_add_cancel_self : ∀ a b : Fin 9, f32Sub (f32Add a b) a = b := by decide
  have heq_u : g 0 = g 1 := by
    have h := hpair_g u hxu.symm hyu.symm
    rw [c.symm x u, c.symm y u, hcx, hcy, f32Sub_self, hsub_add_cancel_self c₀ (f32LineDir 1)] at h
    exact h
  have hcross_g : ∀ (j : Fin 4) (z : Fin (9 * t + 1)), j ≠ 0 → j ≠ 1 → z ∈ E j \ T →
      g (f32Sub (c.color u z) c₀) = g (f32Add (f32Sub (c.color u z) c₀) 1) := by
    intro j z hj0 hj1 hz
    rcases hne_cross j z hj0 hj1 hz with ⟨hzx, hzy⟩
    have h := hpair_g z hzx hzy
    rw [hcross_col 0 j (Ne.symm hj0) x hxE z hz, hcross_col 1 j (Ne.symm hj1) y hyE z hz, hcx, hcy] at h
    have hs1 : ∀ a b : Fin 9, f32Sub (f32Sub (f32Add a b) a) a = f32Sub b a := by decide
    have hs2 : ∀ a b : Fin 9, f32Sub (f32Sub (f32Add (f32Add a 1) b) a) a = f32Add (f32Sub b a) 1 := by decide
    rw [hs1 c₀ (c.color u z), show f32LineDir 1 = 1 from rfl, hs2 c₀ (c.color u z)] at h
    exact h
  -- The two 3-vertex paths in `Fin 9` (shifted by `-c0`):
  --   `4 = (1,1), 5 = (1,2), 3 = (1,0)`: `g 4 = g 5 = g 3`!
  --   `8 = (2,2), 7 = (2,1), 6 = (2,0)`: `g 8 = g 7 = g 6`!
  have hg45 : g 4 = g 5 := by
    have h := hcross_g 2 z21 (by decide) (by decide) (hB1_sub 2 hz21)
    rw [(BalancedColoring.mem_colorNeighbors.mp hz21).2, hsub_add_cancel_self c₀ (f32LineDir 2)] at h; exact h
  have hg53 : g 5 = g 3 := by
    have h := hcross_g 3 z31 (by decide) (by decide) (hB1_sub 3 hz31)
    rw [(BalancedColoring.mem_colorNeighbors.mp hz31).2, hsub_add_cancel_self c₀ (f32LineDir 3)] at h
    exact h.trans (by congr 1)
  have hg86 : g 8 = g 6 := by
    have h := hcross_g 2 z22 (by decide) (by decide) (hB2_sub 2 hz22)
    rw [(BalancedColoring.mem_colorNeighbors.mp hz22).2, hsub_add_cancel_self c₀ (f32Neg (f32LineDir 2))] at h; exact h
  have hg78 : g 7 = g 8 := by
    have h := hcross_g 3 z32 (by decide) (by decide) (hB2_sub 3 hz32)
    rw [(BalancedColoring.mem_colorNeighbors.mp hz32).2, hsub_add_cancel_self c₀ (f32Neg (f32LineDir 3))] at h; exact h
  -- Note `w ∈ (A 0) ∪ (B2 0)` since `w ∈ E 0 \ T` and `w ∉ B1 0`!
  have hw_cases : c.color u w = c₀ ∨ c.color u w = f32Add c₀ (f32Neg (f32LineDir 0)) := by
    rw [hEi_sdiff_eq 0] at hwE
    rcases mem_union.mp hwE with h1 | h2
    · rcases mem_union.mp h1 with hA | hB1
      · exact Or.inl (mem_filter.mp hA).2
      · exact (hw_not_B1 hB1).elim
    · exact Or.inr (BalancedColoring.mem_colorNeighbors.mp h2).2
  have hfin_no : ∀ (g' : Fin 9 → Fin 3),
      (∀ j : Fin 3, (Finset.univ.filter (fun a : Fin 9 => g' a = j)).card = 3) →
      g' 0 = g' 1 → g' 4 = g' 5 → g' 5 = g' 3 → g' 7 = g' 8 → g' 8 = g' 6 →
      (g' 3 = g' 1 ∨ g' 3 = g' 7) → False := by
    intro g' hcard' h01 h45 h53 h78 h86 hor
    rcases hor with h31 | h37
    · let S5 : Finset (Fin 9) := {0, 1, 3, 4, 5}
      have hsub : S5 ⊆ Finset.univ.filter (fun a : Fin 9 => g' a = g' 3) := fun a ha => by
        simp only [S5, mem_insert, mem_singleton] at ha
        refine mem_filter.mpr ⟨mem_univ a, ?_⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl
        · exact h01.trans h31.symm
        · exact h31.symm
        · rfl
        · exact h45.trans h53
        · exact h53
      have := (Finset.card_le_card hsub).trans (le_of_eq (hcard' (g' 3)))
      have hc5 : S5.card = 5 := by decide
      omega
    · let S6 : Finset (Fin 9) := {3, 4, 5, 6, 7, 8}
      have hsub : S6 ⊆ Finset.univ.filter (fun a : Fin 9 => g' a = g' 3) := fun a ha => by
        simp only [S6, mem_insert, mem_singleton] at ha
        refine mem_filter.mpr ⟨mem_univ a, ?_⟩
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
        · rfl
        · exact h45.trans h53
        · exact h53
        · exact (h37.trans h78).trans h86 |>.symm
        · exact h37.symm
        · exact (h37.trans h78).symm
      have := (Finset.card_le_card hsub).trans (le_of_eq (hcard' (g' 3)))
      have hc6 : S6.card = 6 := by decide
      omega
  refine hfin_no g hg_card heq_u hg45 hg53 hg78 hg86 ?_
  have hw_eq := hpair_g w hwx hwy
  rw [hcxw, hcross_col 1 0 (by decide) y hyE w hwE, hcy] at hw_eq
  rcases hw_cases with h0 | h2
  · left
    rw [h0] at hw_eq
    have hb : ∀ a : Fin 9, f32Sub (f32Sub (f32Add (f32Add a (f32LineDir 1)) a) a) a = 1 := by decide
    rwa [hsub_add_cancel_self c₀ (f32LineDir 0), hb c₀] at hw_eq
  · right
    rw [h2] at hw_eq
    have hb : ∀ a : Fin 9, f32Sub (f32Sub (f32Add (f32Add a (f32LineDir 1)) (f32Add a (f32Neg (f32LineDir 0)))) a) a = 7 := by
      decide
    rwa [hsub_add_cancel_self c₀ (f32LineDir 0), hb c₀] at hw_eq

/-- Corollary: No balanced `9`-coloring of `K_{9t+1}` (`t ≥ 1`) has ALL pairs `Type-T`
within the 4 `𝔽₃²`-line partitions! -/
theorem no_all_typeT_F32_lines_all_t {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t)
    (hall : ∀ u v : Fin (9 * t + 1), u ≠ v → ∃ i : Fin 4, TripleTwin c (f32LinePart i) u v) :
    False := by
  let u0 : Fin (9 * t + 1) := ⟨0, by omega⟩
  rcases no_vertex_all_F32_line_typeT_all_t ht c u0 (fun v hv => hall u0 v hv.symm)
    with ⟨x, y, hxy, hnot⟩
  rcases hall x y hxy with ⟨i, hi⟩
  exact hnot ((hasTripleBlockPartition_iff_tripleTwin c hxy).mpr ⟨f32LinePart i, f32LinePart_is_triple i, hi⟩)

/-- `FormalConjectures` bridge for `no_all_typeT_F32_lines_all_t`. -/
theorem fc_no_all_typeT_F32_lines_all_t {t : ℕ} (ht : 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (9 * t + 1)) (Fin 9)) (hbal : FCIsBalanced C)
    (hall : ∀ u v : Fin (9 * t + 1), u ≠ v →
      ∃ i : Fin 4, TripleTwin (balancedColoringOfFC (by decide) rfl C hbal) (f32LinePart i) u v) :
    False :=
  no_all_typeT_F32_lines_all_t ht (balancedColoringOfFC (by decide) rfl C hbal) hall

/-! ### Section 4: Unconditional `L₁`-Stability Around `Polygon(𝔽₃²)` (`∀ t ≥ 50`, NO `M = 0`!) -/

/-- Ordered defect pairs of a balanced `9`-coloring with respect to a part assignment `part`. -/
def polyDefectPairs {n t : ℕ} (c : BalancedColoring n 9 t) (part : Fin n → Fin 9) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 ≠ f32Add (part p.1) (part p.2))

/-- Defect degree of a vertex `x` relative to `part`. -/
def polyDegDef {n t : ℕ} (c : BalancedColoring n 9 t) (part : Fin n → Fin 9) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun y => y ≠ x ∧ c.color x y ≠ f32Add (part x) (part y))).card

private lemma sum_polyDegDef_eq {n t : ℕ} (c : BalancedColoring n 9 t) (part : Fin n → Fin 9) :
    ∑ x : Fin n, polyDegDef c part x = (polyDefectPairs c part).card := by
  have h1 : (polyDefectPairs c part).card =
      ∑ x : Fin n, ∑ y : Fin n, if x ≠ y ∧ c.color x y ≠ f32Add (part x) (part y) then 1 else 0 := by
    rw [polyDefectPairs, Finset.card_filter, Fintype.sum_prod_type]
  rw [h1]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [polyDegDef, Finset.card_filter]
  refine Finset.sum_congr rfl fun y _ => by simp [ne_comm]

/-- Finite `𝔽₃²` lemma (Step 3): any cross-coset pair `(k, l)` for `(u, v)` leaves 3 disjoint
bulk cherries `r₁, r₂, r₃` making all 8 colors distinct! -/
lemma exists_three_cross_coset_parts (u v k l : Fin 9) (huv : u ≠ v)
    (hcross : ¬ f32InSpan (f32Sub v u) (f32Sub l k)) :
    ∃ r₁ r₂ r₃ : Fin 9,
      [k, l, f32Add u r₁, f32Add v r₁, f32Add u r₂, f32Add v r₂, f32Add u r₃, f32Add v r₃].Nodup := by
  let dv := f32Sub v u
  let dl := f32Sub l k
  have hdv : dv ≠ 0 := fun h => huv ((f32Sub_eq_zero_iff v u).mp h).symm
  let s₁ := dv
  let s₂ := f32Add dl dv
  let s₃ := f32Neg dl
  let ku := f32Sub k u
  refine ⟨f32Add ku s₁, f32Add ku s₂, f32Add ku s₃, ?_⟩
  have hlist_nd : ∀ a b : Fin 9, a ≠ 0 → ¬ f32InSpan a b →
      [0, b, a, f32Add a a, f32Add b a, f32Add a (f32Add b a),
       f32Neg b, f32Add a (f32Neg b)].Nodup := by decide
  have hshift : ∀ (x y z : Fin 9), f32Add x (f32Add (f32Sub z x) y) = f32Add z y := by decide
  have hshift2 : ∀ (x y z w : Fin 9),
      f32Add y (f32Add (f32Sub z x) w) = f32Add z (f32Add (f32Sub y x) w) := by decide
  have hbase := hlist_nd dv dl hdv hcross
  have hmap := hbase.map (f32Add_left_injective k)
  simpa only [List.map_cons, List.map_nil, f32Add_zero, f32Add_sub_cancel,
    hshift u s₁ k, hshift u s₂ k, hshift u s₃ k,
    hshift2 u v k s₁, hshift2 u v k s₂, hshift2 u v k s₃,
    dv, dl, ku, s₁, s₂, s₃] using hmap

/-- Finite `𝔽₃²` lemma (Step 4, `λ = 2`): for every `a : Fin 9`, there exist 4 parts `r₁..r₄`
whose cherries `(a - r_j, r_j)` yield 8 pairwise distinct colors! -/
lemma exists_four_lambda2_parts (a : Fin 9) :
    ∃ r₁ r₂ r₃ r₄ : Fin 9,
      [f32Sub a r₁, r₁, f32Sub a r₂, r₂, f32Sub a r₃, r₃, f32Sub a r₄, r₄].Nodup := by
  revert a; decide

/-- Finite `𝔽₃²` lemma (Step 5): for every `a₀` and `d ≠ 0`, there exists `u ≠ a₀`
with `d ∉ ⟨u - a₀⟩`. -/
lemma exists_cross_coset_part (a₀ d : Fin 9) (hd : d ≠ 0) :
    ∃ u : Fin 9, u ≠ a₀ ∧ ¬ f32InSpan (f32Sub u a₀) d := by
  revert a₀ d hd; decide

/-- **Theorem 4 (Unconditional `L₁`-Stability Around `Polygon(𝔽₃²)`, `∀ t ≥ 50`, ZERO `M = 0`!):**
Every balanced `9`-coloring of `K_{9t+1}` (`t ≥ 50`) within `L₁`-defect density `≤ t² / 5000`
of `Polygon(𝔽₃²)` contains a rainbow `K_{2,4}`! -/
theorem hasRainbow_K24_m9_of_near_PolygonF32 {t : ℕ} (ht : 50 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t) (part : Fin (9 * t + 1) → Fin 9)
    (hnear : 5000 * (polyDefectPairs c part).card ≤ t ^ 2) :
    HasRainbow c (graphK2r 4) := by
  classical
  let n := 9 * t + 1
  -- Step 1: Pick a minimum-defect vertex `x₀` and build clean cores `clean u` of size `≥ 0.98 t`.
  have hsum_def := sum_polyDegDef_eq c part
  have hmin_ex : ∃ x₀ : Fin n, 45000 * polyDegDef c part x₀ ≤ t := by
    by_contra hall; push Not at hall
    have hsum_ge : n * (t + 1) ≤ ∑ x : Fin n, 45000 * polyDegDef c part x := by
      calc n * (t + 1) = ∑ _x : Fin n, (t + 1) := by simp [n]
        _ ≤ ∑ x : Fin n, 45000 * polyDegDef c part x :=
            Finset.sum_le_sum fun x _ => hall x
    rw [← Finset.mul_sum, hsum_def] at hsum_ge
    have h45 : 45000 * (polyDefectPairs c part).card ≤ 9 * t ^ 2 := by nlinarith [hnear]
    have hn_eq : n = 9 * t + 1 := rfl
    rw [hn_eq] at hsum_ge
    nlinarith [hsum_ge, h45]
  rcases hmin_ex with ⟨x₀, hx₀_def⟩
  let dirty : Finset (Fin n) := Finset.univ.filter (fun x => t < 50 * polyDegDef c part x)
  have hdirty_card : 100 * dirty.card ≤ t := by
    have h1 : dirty.card * t ≤ ∑ x ∈ dirty, 50 * polyDegDef c part x :=
      calc dirty.card * t = ∑ _x ∈ dirty, t := by simp
        _ ≤ ∑ x ∈ dirty, 50 * polyDegDef c part x :=
            Finset.sum_le_sum fun x hx => le_of_lt (mem_filter.mp hx).2
    have h2 : ∑ x ∈ dirty, 50 * polyDegDef c part x ≤ 50 * (polyDefectPairs c part).card := by
      rw [← Finset.mul_sum, ← hsum_def]
      exact Nat.mul_le_mul_left 50 (Finset.sum_le_sum_of_subset (Finset.subset_univ dirty))
    nlinarith
  let clean (u : Fin 9) : Finset (Fin n) :=
    (c.colorNeighbors x₀ (f32Add (part x₀) u)).filter (fun x => part x = u ∧ 50 * polyDegDef c part x ≤ t)
  have hclean_disj : ∀ u v : Fin 9, u ≠ v → Disjoint (clean u) (clean v) := by
    intro u v huv; rw [Finset.disjoint_left]; intro x h1 h2
    exact huv ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have hclean_card : ∀ u : Fin 9, 98 * t ≤ 100 * (clean u).card := by
    intro u
    let Bu := c.colorNeighbors x₀ (f32Add (part x₀) u)
    let badX0 := Finset.univ.filter (fun y => y ≠ x₀ ∧ c.color x₀ y ≠ f32Add (part x₀) (part y))
    have hsub : Bu \ clean u ⊆ badX0 ∪ dirty := by
      intro x hx
      rcases mem_sdiff.mp hx with ⟨hxB, hxnc⟩
      have hne : x ≠ x₀ := (BalancedColoring.mem_colorNeighbors.mp hxB).1
      have hcx : c.color x₀ x = f32Add (part x₀) u := (BalancedColoring.mem_colorNeighbors.mp hxB).2
      by_cases hp : part x = u
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ x, by
          by_contra hle; exact hxnc (mem_filter.mpr ⟨hxB, hp, Nat.le_of_not_lt hle⟩)⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ x, hne, fun h => hp (f32Add_left_injective (part x₀) (h.symm.trans hcx))⟩)
    have hsd := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x => part x = u ∧ 50 * polyDegDef c part x ≤ t) Bu)
    have hBu : Bu.card = t := c.card_colorNeighbors x₀ (f32Add (part x₀) u)
    have hbad_le : (Bu \ clean u).card ≤ polyDegDef c part x₀ + dirty.card :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le badX0 dirty)
    have hsd' : (Bu \ clean u).card + (clean u).card = t := by simpa [hBu] using hsd
    omega
  -- Helper: from a clean vertex `p ∈ clean u`, at most `polyDegDef c part p ≤ t / 50` vertices
  -- in `clean r` are defects of `p`!
  have hclean_good : ∀ (p q : Fin n) (u r : Fin 9), p ∈ clean u → q ∈ clean r → p ≠ q →
      c.color p q ≠ f32Add u r → q ∈ Finset.univ.filter (fun y => y ≠ p ∧ c.color p y ≠ f32Add (part p) (part y)) := by
    intro p q u r hp hq hpq hne
    exact mem_filter.mpr ⟨mem_univ q, hpq.symm, by rw [(mem_filter.mp hp).2.1, (mem_filter.mp hq).2.1]; exact hne⟩
  have hclean_def_le : ∀ (u : Fin 9) (p : Fin n), p ∈ clean u → 50 * polyDegDef c part p ≤ t :=
    fun _ _ hp => (mem_filter.mp hp).2.2
  have hclean_pick_pair_avoid : ∀ (r : Fin 9) (p q : Fin n) (u v : Fin 9) (z : Fin n),
      p ∈ clean u → q ∈ clean v →
      ∃ w ∈ clean r, w ≠ z ∧ w ≠ p ∧ w ≠ q ∧ c.color p w = f32Add u r ∧ c.color q w = f32Add v r := by
    intro r p q u v z hp hq
    let defP := Finset.univ.filter (fun y => y ≠ p ∧ c.color p y ≠ f32Add (part p) (part y))
    let defQ := Finset.univ.filter (fun y => y ≠ q ∧ c.color q y ≠ f32Add (part q) (part y))
    let forb := ({z, p, q} : Finset (Fin n)) ∪ defP ∪ defQ
    have hforb_le : forb.card ≤ 3 + polyDegDef c part p + polyDegDef c part q := by
      calc forb.card ≤ ({z, p, q} ∪ defP).card + defQ.card := Finset.card_union_le _ _
        _ ≤ (({z, p, q} : Finset (Fin n)).card + defP.card) + defQ.card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
        _ ≤ 3 + polyDegDef c part p + polyDegDef c part q := by
            have h3 : ({z, p, q} : Finset (Fin n)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)
            exact Nat.add_le_add_right (Nat.add_le_add_right h3 _) _
    have hpos : 0 < (clean r \ forb).card := by
      have hc := hclean_card r
      have hp_d := hclean_def_le u p hp
      have hq_d := hclean_def_le v q hq
      have hsd := Finset.card_sdiff_add_card_inter (clean r) forb
      have hin : (clean r ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    have hwc := (mem_sdiff.mp hw).1
    have hwnf := (mem_sdiff.mp hw).2
    have hne_z : w ≠ z := fun h => hwnf (mem_union_left _ (mem_union_left _ (by simp [h])))
    have hne_p : w ≠ p := fun h => hwnf (mem_union_left _ (mem_union_left _ (by simp [h])))
    have hne_q : w ≠ q := fun h => hwnf (mem_union_left _ (mem_union_left _ (by simp [h])))
    have hcp : c.color p w = f32Add u r := by
      by_contra hne
      exact hwnf (mem_union_left _ (mem_union_right _ (hclean_good p w u r hp hwc hne_p.symm hne)))
    have hcq : c.color q w = f32Add v r := by
      by_contra hne
      exact hwnf (mem_union_right _ (hclean_good q w v r hq hwc hne_q.symm hne))
    exact ⟨w, hwc, hne_z, hne_p, hne_q, hcp, hcq⟩
  -- Step 2: For any `z : Fin n`, define `heavy z u = {k : t < 20 * d_z(clean u, k)}`.
  let dz (z : Fin n) (u k : Fin 9) : ℕ :=
    ((clean u).filter (fun x => x ≠ z ∧ c.color z x = k)).card
  let heavy (z : Fin n) (u : Fin 9) : Finset (Fin 9) :=
    Finset.univ.filter (fun k : Fin 9 => t < 20 * dz z u k)
  have hdz_sum : ∀ (z : Fin n) (u : Fin 9), ∑ k : Fin 9, dz z u k = ((clean u).erase z).card := by
    intro z u
    have hbi : (clean u).erase z =
        Finset.univ.biUnion (fun k : Fin 9 => (clean u).filter (fun x => x ≠ z ∧ c.color z x = k)) := by
      ext x; simp only [mem_erase, mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨hxz, hxu⟩ => ⟨c.color z x, hxu, hxz, rfl⟩, fun ⟨_, hxu, hxz, _⟩ => ⟨hxz, hxu⟩⟩
    have hdj : ((Finset.univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint
        (fun k : Fin 9 => (clean u).filter (fun x => x ≠ z ∧ c.color z x = k)) := by
      intro k₁ _ k₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    rw [hbi, Finset.card_biUnion hdj]
  have hheavy_ne : ∀ (z : Fin n) (u : Fin 9), (heavy z u).Nonempty := by
    intro z u; by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hle : ∑ k : Fin 9, 20 * dz z u k ≤ 9 * t := by
      calc ∑ k : Fin 9, 20 * dz z u k
          ≤ ∑ _k : Fin 9, t := Finset.sum_le_sum fun k _ => by
            by_contra hgt; push Not at hgt
            have : k ∈ heavy z u := mem_filter.mpr ⟨mem_univ k, hgt⟩
            rw [hemp] at this; exact Finset.notMem_empty k this
        _ = 9 * t := by simp
    rw [← Finset.mul_sum, hdz_sum] at hle
    have hc := hclean_card u
    have her : (clean u).card ≤ ((clean u).erase z).card + 1 := by
      by_cases hz : z ∈ clean u
      · rw [Finset.card_erase_of_mem hz]; omega
      · rw [Finset.erase_eq_of_notMem hz]; omega
    omega
  -- Step 3: Cross-coset killing — either `HasRainbow c (graphK2r 4)` or `heavy z` is cross-coset clean!
  by_contra hno_rain
  have hheavy_clean : ∀ (z : Fin n) (u v : Fin 9), u ≠ v →
      ∀ k ∈ heavy z u, ∀ l ∈ heavy z v, f32InSpan (f32Sub v u) (f32Sub l k) := by
    intro z u v huv k hk l hl
    by_contra hcross
    have hpos_k : 0 < dz z u k := by have := (mem_filter.mp hk).2; omega
    have hpos_l : 0 < dz z v l := by have := (mem_filter.mp hl).2; omega
    rcases Finset.card_pos.mp hpos_k with ⟨p, hp'⟩
    rcases Finset.card_pos.mp hpos_l with ⟨q, hq'⟩
    have hp := (mem_filter.mp hp').1
    have hq := (mem_filter.mp hq').1
    have hpz := (mem_filter.mp hp').2.1
    have hqz := (mem_filter.mp hq').2.1
    have hcpz := (mem_filter.mp hp').2.2
    have hcqz := (mem_filter.mp hq').2.2
    have hpq : p ≠ q := fun h => Finset.disjoint_left.mp (hclean_disj u v huv) hp (h ▸ hq)
    rcases exists_three_cross_coset_parts u v k l huv hcross with ⟨r₁, r₂, r₃, hnd⟩
    have hr_ne : ∀ a b : Fin 9, f32Add u a ≠ f32Add u b → a ≠ b := fun a b h heq => h (heq ▸ rfl)
    have h12 : r₁ ≠ r₂ := hr_ne r₁ r₂ (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.1)
    have h13 : r₁ ≠ r₃ := hr_ne r₁ r₃ (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.2.2.1)
    have h23 : r₂ ≠ r₃ := hr_ne r₂ r₃ (by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.2.1.2.1)
    rcases hclean_pick_pair_avoid r₁ p q u v z hp hq with ⟨w₁, hw1, h1z, h1p, h1q, hpw1, hqw1⟩
    rcases hclean_pick_pair_avoid r₂ p q u v z hp hq with ⟨w₂, hw2, h2z, h2p, h2q, hpw2, hqw2⟩
    rcases hclean_pick_pair_avoid r₃ p q u v z hp hq with ⟨w₃, hw3, h3z, h3p, h3q, hpw3, hqw3⟩
    let bot : Fin 4 → Fin n := fun j =>
      match j.val with | 0 => z | 1 => w₁ | 2 => w₂ | _ => w₃
    have hne_w : ∀ a b : Fin 9, ∀ x y : Fin n, a ≠ b → x ∈ clean a → y ∈ clean b → x ≠ y :=
      fun a b x y hab hx hy heq => Finset.disjoint_left.mp (hclean_disj a b hab) hx (heq ▸ hy)
    have hverts : [p, q, bot 0, bot 1, bot 2, bot 3].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true, bot]
      exact ⟨⟨hpq, hpz, h1p.symm, h2p.symm, h3p.symm⟩,
             ⟨hqz, h1q.symm, h2q.symm, h3q.symm⟩,
             ⟨h1z.symm, h2z.symm, h3z.symm⟩,
             ⟨hne_w r₁ r₂ w₁ w₂ h12 hw1 hw2, hne_w r₁ r₃ w₁ w₃ h13 hw1 hw3⟩,
             hne_w r₂ r₃ w₂ w₃ h23 hw2 hw3⟩
    have hcols : [c.color p (bot 0), c.color q (bot 0),
                  c.color p (bot 1), c.color q (bot 1),
                  c.color p (bot 2), c.color q (bot 2),
                  c.color p (bot 3), c.color q (bot 3)].Nodup := by
      change [c.color p z, c.color q z, c.color p w₁, c.color q w₁,
              c.color p w₂, c.color q w₂, c.color p w₃, c.color q w₃].Nodup
      rw [c.symm p z, c.symm q z, hcpz, hcqz, hpw1, hqw1, hpw2, hqw2, hpw3, hqw3]
      exact hnd
    exact hno_rain (hasRainbow_K24_of_four_cherries c p q bot hverts hcols)
  -- Step 4: Multi-valued Link D forces `∀ z, ∃ τ z, ∀ u, 100 * d_z(clean u, τ z + u) ≥ 56 * t`!
  have htau_ex : ∀ z : Fin n, ∃ a₀ : Fin 9, ∀ u : Fin 9, 56 * t ≤ 100 * dz z u (f32Add a₀ u) := by
    intro z
    rcases linkD_affine_rigidity_multi (heavy z) (hheavy_ne z) (hheavy_clean z) with ⟨a₀, lam, hlam⟩
    have hdom : ∀ u : Fin 9, 56 * t ≤ 100 * dz z u (f32Add a₀ (f32Smul lam u)) := by
      intro u
      let f0 := f32Add a₀ (f32Smul lam u)
      have hrest : ∑ k ∈ Finset.univ.erase f0, 20 * dz z u k ≤ 8 * t := by
        calc ∑ k ∈ Finset.univ.erase f0, 20 * dz z u k
            ≤ ∑ _k ∈ Finset.univ.erase f0, t := Finset.sum_le_sum fun k hk => by
              by_contra hgt; push Not at hgt
              have hmem : k ∈ heavy z u := mem_filter.mpr ⟨mem_univ k, hgt⟩
              rw [hlam u] at hmem
              exact (mem_erase.mp hk).1 (mem_singleton.mp hmem)
          _ = 8 * t := by
              rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (mem_univ f0),
                Finset.card_univ, Fintype.card_fin]
      rw [← Finset.mul_sum] at hrest
      have hsplit := Finset.add_sum_erase Finset.univ (fun k : Fin 9 => dz z u k) (mem_univ f0)
      rw [hdz_sum] at hsplit
      have hc := hclean_card u
      have her : (clean u).card ≤ ((clean u).erase z).card + 1 := by
        by_cases hz : z ∈ clean u
        · rw [Finset.card_erase_of_mem hz]; omega
        · rw [Finset.erase_eq_of_notMem hz]; omega
      change 56 * t ≤ 100 * dz z u f0
      omega
    fin_cases lam
    · -- `λ = 0`: `deg_{a₀}(z) ≥ 9 * 0.56 * t > t`, contradiction!
      exfalso
      have hsum : ∑ u : Fin 9, dz z u a₀ ≤ t := by
        have hbi : Finset.univ.biUnion (fun u : Fin 9 => (clean u).filter (fun x => x ≠ z ∧ c.color z x = a₀))
            ⊆ c.colorNeighbors z a₀ := fun x hx => by
          rcases mem_biUnion.mp hx with ⟨u, _, hxu⟩
          exact BalancedColoring.mem_colorNeighbors.mpr (mem_filter.mp hxu).2
        have hdj : ((Finset.univ : Finset (Fin 9)) : Set (Fin 9)).PairwiseDisjoint
            (fun u : Fin 9 => (clean u).filter (fun x => x ≠ z ∧ c.color z x = a₀)) :=
          fun u _ v _ huv => (hclean_disj u v huv).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        calc ∑ u : Fin 9, dz z u a₀
            = (Finset.univ.biUnion (fun u : Fin 9 => (clean u).filter (fun x => x ≠ z ∧ c.color z x = a₀))).card :=
              (Finset.card_biUnion hdj).symm
          _ ≤ (c.colorNeighbors z a₀).card := Finset.card_le_card hbi
          _ = t := c.card_colorNeighbors z a₀
      have hbig : 9 * (56 * t) ≤ 100 * ∑ u : Fin 9, dz z u a₀ := by
        rw [Finset.mul_sum]
        calc 9 * (56 * t) = ∑ _u : Fin 9, 56 * t := by simp
          _ ≤ ∑ u : Fin 9, 100 * dz z u a₀ := Finset.sum_le_sum fun u _ => by
              have := hdom u; simp only [f32Smul, f32Add_zero] at this; exact this
      omega
    · -- `λ = 1`: exact desired conclusion!
      exact ⟨a₀, fun u => by simpa [f32Smul] using hdom u⟩
    · -- `λ = 2`: pick `p ∈ clean 0 \ {z}` and 4 parts `r₁..r₄` from `exists_four_lambda2_parts a₀`!
      exfalso
      rcases Finset.card_pos.mp (by
        have := hclean_card 0
        by_cases hz : z ∈ clean 0
        · rw [Finset.card_erase_of_mem hz]; omega
        · rw [Finset.erase_eq_of_notMem hz]; omega) with ⟨p, hp'⟩
      have hpz : p ≠ z := (mem_erase.mp hp').1
      have hp := (mem_erase.mp hp').2
      rcases exists_four_lambda2_parts a₀ with ⟨r₁, r₂, r₃, r₄, hnd⟩
      have hpick : ∀ r : Fin 9, ∃ w ∈ clean r, w ≠ z ∧ w ≠ p ∧
          c.color z w = f32Sub a₀ r ∧ c.color p w = r := by
        intro r
        let goodZ := (clean r).filter (fun w => w ≠ z ∧ c.color z w = f32Sub a₀ r)
        let defP := Finset.univ.filter (fun y => y ≠ p ∧ c.color p y ≠ f32Add (part p) (part y))
        let forb := ({p} : Finset (Fin n)) ∪ defP
        have hpos : 0 < (goodZ \ forb).card := by
          have hg : 56 * t ≤ 100 * goodZ.card := by
            have := hdom r
            have heq : f32Add a₀ (f32Smul ((fun i => i) ⟨2, by decide⟩) r) = f32Sub a₀ r := by
              have h2 : ∀ a b : Fin 9, f32Add a (f32Smul 2 b) = f32Sub a b := by decide
              exact h2 a₀ r
            rw [heq] at this; exact this
          have hp_d := hclean_def_le 0 p hp
          have hforb : forb.card ≤ 1 + polyDegDef c part p :=
            (Finset.card_union_le _ _).trans (by
              rw [Finset.card_singleton]; exact Nat.add_le_add_left le_rfl 1)
          have hsd := Finset.card_sdiff_add_card_inter goodZ forb
          have hin : (goodZ ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
          omega
        rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
        have hwg := (mem_sdiff.mp hw).1
        have hwnf := (mem_sdiff.mp hw).2
        have hwc := (mem_filter.mp hwg).1
        have hwz := (mem_filter.mp hwg).2.1
        have hczw := (mem_filter.mp hwg).2.2
        have hwp : w ≠ p := fun h => hwnf (mem_union_left _ (by simp [h]))
        have hcpw : c.color p w = r := by
          by_contra hne
          exact hwnf (mem_union_right _ (hclean_good p w 0 r hp hwc hwp.symm (by rwa [f32Zero_add])))
        exact ⟨w, hwc, hwz, hwp, hczw, hcpw⟩
      rcases hpick r₁ with ⟨w₁, hw1, h1z, h1p, hz1, hp1⟩
      rcases hpick r₂ with ⟨w₂, hw2, h2z, h2p, hz2, hp2⟩
      rcases hpick r₃ with ⟨w₃, hw3, h3z, h3p, hz3, hp3⟩
      rcases hpick r₄ with ⟨w₄, hw4, h4z, h4p, hz4, hp4⟩
      have hne_w : ∀ a b : Fin 9, ∀ x y : Fin n, a ≠ b → x ∈ clean a → y ∈ clean b → x ≠ y :=
        fun a b x y hab hx hy heq => Finset.disjoint_left.mp (hclean_disj a b hab) hx (heq ▸ hy)
      have hr12 : r₁ ≠ r₂ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.1
      have hr13 : r₁ ≠ r₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.2.2.1
      have hr14 : r₁ ≠ r₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.1.2.2.2.2.2.1
      have hr23 : r₂ ≠ r₃ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.1.2.1
      have hr24 : r₂ ≠ r₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.1.2.2.2.1
      have hr34 : r₃ ≠ r₄ := by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.2.2.1.2.1
      let bot : Fin 4 → Fin n := fun j =>
        match j.val with | 0 => w₁ | 1 => w₂ | 2 => w₃ | _ => w₄
      have hverts : [z, p, bot 0, bot 1, bot 2, bot 3].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true, bot]
        exact ⟨⟨hpz.symm, h1z.symm, h2z.symm, h3z.symm, h4z.symm⟩,
               ⟨h1p.symm, h2p.symm, h3p.symm, h4p.symm⟩,
               ⟨hne_w r₁ r₂ w₁ w₂ hr12 hw1 hw2, hne_w r₁ r₃ w₁ w₃ hr13 hw1 hw3,
                hne_w r₁ r₄ w₁ w₄ hr14 hw1 hw4⟩,
               ⟨hne_w r₂ r₃ w₂ w₃ hr23 hw2 hw3, hne_w r₂ r₄ w₂ w₄ hr24 hw2 hw4⟩,
               hne_w r₃ r₄ w₃ w₄ hr34 hw3 hw4⟩
      have hcols : [c.color z (bot 0), c.color p (bot 0),
                    c.color z (bot 1), c.color p (bot 1),
                    c.color z (bot 2), c.color p (bot 2),
                    c.color z (bot 3), c.color p (bot 3)].Nodup := by
        change [c.color z w₁, c.color p w₁, c.color z w₂, c.color p w₂,
                c.color z w₃, c.color p w₃, c.color z w₄, c.color p w₄].Nodup
        rw [hz1, hp1, hz2, hp2, hz3, hp3, hz4, hp4]; exact hnd
      exact hno_rain (hasRainbow_K24_of_four_cherries c z p bot hverts hcols)
  choose τ hτ using htau_ex
  -- Show `z ∈ clean b ⇒ τ z = b`!
  have hτ_clean : ∀ (b : Fin 9) (z : Fin n), z ∈ clean b → τ z = b := by
    intro b z hz
    by_contra hne
    let u : Fin 9 := f32Add b 1
    have hub : u ≠ b := by
      have : ∀ x : Fin 9, f32Add x 1 ≠ x := by decide
      exact this b
    have hcol_ne : f32Add (τ z) u ≠ f32Add b u := fun h => hne (f32Add_right_injective u h)
    let S1 := (clean u).filter (fun w => w ≠ z ∧ c.color z w = f32Add (τ z) u)
    let S2 := (clean u).filter (fun w => w ≠ z ∧ c.color z w = f32Add b u)
    have hS1_ge : 56 * t ≤ 100 * S1.card := hτ z u
    have hS2_ge : 96 * t ≤ 100 * S2.card := by
      let defZ := Finset.univ.filter (fun w => w ≠ z ∧ c.color z w ≠ f32Add (part z) (part w))
      have hsub : clean u \ defZ ⊆ S2 := fun w hw => by
        rcases mem_sdiff.mp hw with ⟨hwc, hwn⟩
        have hzw : w ≠ z := fun h => Finset.disjoint_left.mp (hclean_disj b u hub.symm) hz (h ▸ hwc)
        refine mem_filter.mpr ⟨hwc, hzw, ?_⟩
        by_contra hnc
        exact hwn (hclean_good z w b u hz hwc hzw.symm hnc)
      have hsd := Finset.card_sdiff_add_card_inter (clean u) defZ
      have hin : (clean u ∩ defZ).card ≤ defZ.card := Finset.card_le_card Finset.inter_subset_right
      have hzd := hclean_def_le b z hz
      have hcu := hclean_card u
      have hle := Finset.card_le_card hsub
      change (clean u \ defZ).card ≤ S2.card at hle
      have hdefZ_eq : defZ.card = polyDegDef c part z := rfl
      omega
    have hdj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun w h1 h2 =>
      hcol_ne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
    have hle_t : S1.card + S2.card ≤ t := by
      calc S1.card + S2.card = (S1 ∪ S2).card := (Finset.card_union_of_disjoint hdj).symm
        _ ≤ (clean u).card := Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        _ ≤ t := (Finset.card_le_card (Finset.filter_subset _ _)).trans (le_of_eq (c.card_colorNeighbors x₀ _))
    omega
  -- Step 5: Pigeonhole on `τ : Fin (9*t+1) → Fin 9` gives `a₀` with `|τ⁻¹(a₀)| ≥ t + 1`,
  --         yielding a 1-defect explosion!
  have hsum_τ : ∑ a : Fin 9, (Finset.univ.filter (fun x : Fin n => τ x = a)).card = 9 * t + 1 := by
    have := Finset.card_eq_sum_card_fiberwise (f := τ) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ => mem_univ _)
    simpa [n] using this.symm
  have hex_a0 : ∃ a₀ : Fin 9, t + 1 ≤ (Finset.univ.filter (fun x : Fin n => τ x = a₀)).card := by
    by_contra hall; push Not at hall
    have : ∑ a : Fin 9, (Finset.univ.filter (fun x : Fin n => τ x = a)).card ≤ 9 * t :=
      calc ∑ a : Fin 9, (Finset.univ.filter (fun x : Fin n => τ x = a)).card
          ≤ ∑ _a : Fin 9, t := Finset.sum_le_sum fun a _ => by have := hall a; omega
        _ = 9 * t := by simp
    omega
  rcases hex_a0 with ⟨a₀, ha₀_card⟩
  let b : Fin 9 := f32Add a₀ 1
  have hba : b ≠ a₀ := by
    have : ∀ x : Fin 9, f32Add x 1 ≠ x := by decide
    exact this a₀
  rcases Finset.card_pos.mp (by have := hclean_card b; omega : 0 < (clean b).card) with ⟨y, hy⟩
  have hτy : τ y = b := hτ_clean b y hy
  have hdiff_pos : 0 < ((Finset.univ.filter (fun x : Fin n => τ x = a₀)) \
      c.colorNeighbors y (f32Add a₀ b)).card := by
    have hsd := Finset.card_sdiff_add_card_inter
      (Finset.univ.filter (fun x : Fin n => τ x = a₀)) (c.colorNeighbors y (f32Add a₀ b))
    have hin : ((Finset.univ.filter (fun x : Fin n => τ x = a₀)) ∩ c.colorNeighbors y (f32Add a₀ b)).card ≤ t :=
      (Finset.card_le_card Finset.inter_subset_right).trans (le_of_eq (c.card_colorNeighbors y _))
    omega
  rcases Finset.card_pos.mp hdiff_pos with ⟨x, hx'⟩
  have hx_τ : τ x = a₀ := (mem_filter.mp (mem_sdiff.mp hx').1).2
  have hxy : x ≠ y := fun h => hba (hτy.symm.trans (h ▸ hx_τ))
  let k : Fin 9 := c.color x y
  have hk_ne : k ≠ f32Add a₀ b := fun h =>
    (mem_sdiff.mp hx').2 (BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, by rw [c.symm y x]; exact h⟩)
  let d : Fin 9 := f32Sub (f32Add a₀ b) k
  have hd_ne : d ≠ 0 := fun h => hk_ne ((f32Sub_eq_zero_iff _ _).mp h).symm
  rcases exists_cross_coset_part a₀ d hd_ne with ⟨u, hua₀, hd_cross⟩
  -- Pick `p ∈ clean u` with `p ≠ x`, `p ≠ y`, `c(x, p) = a₀ + u`, and `c(p, y) = u + b`!
  have hpick_p : ∃ p ∈ clean u, p ≠ x ∧ p ≠ y ∧ c.color x p = f32Add a₀ u ∧ c.color p y = f32Add u b := by
    let goodX := (clean u).filter (fun p => p ≠ x ∧ c.color x p = f32Add a₀ u)
    let defY := Finset.univ.filter (fun w => w ≠ y ∧ c.color y w ≠ f32Add (part y) (part w))
    let forb := ({y} : Finset (Fin n)) ∪ defY
    have hpos : 0 < (goodX \ forb).card := by
      have hg : 56 * t ≤ 100 * goodX.card := by have := hτ x u; rw [hx_τ] at this; exact this
      have hy_d := hclean_def_le b y hy
      have hforb : forb.card ≤ 1 + polyDegDef c part y :=
        (Finset.card_union_le _ _).trans (by
          rw [Finset.card_singleton]; exact Nat.add_le_add_left le_rfl 1)
      have hsd := Finset.card_sdiff_add_card_inter goodX forb
      have hin : (goodX ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rcases Finset.card_pos.mp hpos with ⟨p, hp'⟩
    have hpg := (mem_sdiff.mp hp').1
    have hpnf := (mem_sdiff.mp hp').2
    have hpc := (mem_filter.mp hpg).1
    have hpx := (mem_filter.mp hpg).2.1
    have hcxp := (mem_filter.mp hpg).2.2
    have hpy : p ≠ y := fun h => hpnf (mem_union_left _ (by simp [h]))
    have hcpy : c.color p y = f32Add u b := by
      rw [c.symm p y]
      by_contra hne
      exact hpnf (mem_union_right _ (hclean_good y p b u hy hpc hpy.symm (by rwa [f32Add_comm b u])))
    exact ⟨p, hpc, hpx, hpy, hcxp, hcpy⟩
  rcases hpick_p with ⟨p, hp, hpx, hpy, hcxp, hcpy⟩
  have hcross_kp : ¬ f32InSpan (f32Sub u a₀) (f32Sub (f32Add u b) k) := by
    rw [f32Sub_add_shift u a₀ b k, f32InSpan_add_iff]
    exact hd_cross
  rcases exists_three_cross_coset_parts a₀ u k (f32Add u b) hua₀.symm hcross_kp with ⟨r₁, r₂, r₃, hnd⟩
  have hpick_w : ∀ r : Fin 9, ∃ w ∈ clean r, w ≠ x ∧ w ≠ p ∧ w ≠ y ∧
      c.color x w = f32Add a₀ r ∧ c.color p w = f32Add u r := by
    intro r
    let goodX := (clean r).filter (fun w => w ≠ x ∧ c.color x w = f32Add a₀ r)
    let defP := Finset.univ.filter (fun w => w ≠ p ∧ c.color p w ≠ f32Add (part p) (part w))
    let forb := ({p, y} : Finset (Fin n)) ∪ defP
    have hpos : 0 < (goodX \ forb).card := by
      have hg : 56 * t ≤ 100 * goodX.card := by have := hτ x r; rw [hx_τ] at this; exact this
      have hp_d := hclean_def_le u p hp
      have hforb : forb.card ≤ 2 + polyDegDef c part p :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) _)
      have hsd := Finset.card_sdiff_add_card_inter goodX forb
      have hin : (goodX ∩ forb).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_right
      omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw'⟩
    have hwg := (mem_sdiff.mp hw').1
    have hwnf := (mem_sdiff.mp hw').2
    have hwc := (mem_filter.mp hwg).1
    have hwx := (mem_filter.mp hwg).2.1
    have hcxw := (mem_filter.mp hwg).2.2
    have hwp : w ≠ p := fun h => hwnf (mem_union_left _ (by simp [h]))
    have hwy : w ≠ y := fun h => hwnf (mem_union_left _ (by simp [h]))
    have hcpw : c.color p w = f32Add u r := by
      by_contra hne
      exact hwnf (mem_union_right _ (hclean_good p w u r hp hwc hwp.symm hne))
    exact ⟨w, hwc, hwx, hwp, hwy, hcxw, hcpw⟩
  rcases hpick_w r₁ with ⟨w₁, hw1, h1x, h1p, h1y, hx1, hp1⟩
  rcases hpick_w r₂ with ⟨w₂, hw2, h2x, h2p, h2y, hx2, hp2⟩
  rcases hpick_w r₃ with ⟨w₃, hw3, h3x, h3p, h3y, hx3, hp3⟩
  have hr_ne : ∀ a b : Fin 9, f32Add a₀ a ≠ f32Add a₀ b → a ≠ b := fun a b h heq => h (heq ▸ rfl)
  have h12 : r₁ ≠ r₂ := hr_ne r₁ r₂ (by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.1)
  have h13 : r₁ ≠ r₃ := hr_ne r₁ r₃ (by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.1.2.2.2.1)
  have h23 : r₂ ≠ r₃ := hr_ne r₂ r₃ (by simp only [List.nodup_cons, List.mem_cons, not_or] at hnd; exact hnd.2.2.2.2.1.2.1)
  have hne_w : ∀ a b : Fin 9, ∀ v₁ v₂ : Fin n, a ≠ b → v₁ ∈ clean a → v₂ ∈ clean b → v₁ ≠ v₂ :=
    fun a b v₁ v₂ hab hv1 hv2 heq => Finset.disjoint_left.mp (hclean_disj a b hab) hv1 (heq ▸ hv2)
  let bot : Fin 4 → Fin n := fun j =>
    match j.val with | 0 => y | 1 => w₁ | 2 => w₂ | _ => w₃
  have hverts : [x, p, bot 0, bot 1, bot 2, bot 3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true, bot]
    exact ⟨⟨hpx.symm, hxy, h1x.symm, h2x.symm, h3x.symm⟩,
           ⟨hpy, h1p.symm, h2p.symm, h3p.symm⟩,
           ⟨h1y.symm, h2y.symm, h3y.symm⟩,
           ⟨hne_w r₁ r₂ w₁ w₂ h12 hw1 hw2, hne_w r₁ r₃ w₁ w₃ h13 hw1 hw3⟩,
           hne_w r₂ r₃ w₂ w₃ h23 hw2 hw3⟩
  have hcols : [c.color x (bot 0), c.color p (bot 0),
                c.color x (bot 1), c.color p (bot 1),
                c.color x (bot 2), c.color p (bot 2),
                c.color x (bot 3), c.color p (bot 3)].Nodup := by
    change [c.color x y, c.color p y, c.color x w₁, c.color p w₁,
            c.color x w₂, c.color p w₂, c.color x w₃, c.color p w₃].Nodup
    rw [hcpy, hx1, hp1, hx2, hp2, hx3, hp3]; exact hnd
  exact hno_rain (hasRainbow_K24_of_four_cherries c x p bot hverts hcols)

/-- `FormalConjectures` bridge for `hasRainbow_K24_m9_of_near_PolygonF32`. -/
theorem fc_hasRainbow_K24_m9_of_near_PolygonF32 {t : ℕ} (ht : 50 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (9 * t + 1)) (Fin 9)) (hbal : FCIsBalanced C)
    (part : Fin (9 * t + 1) → Fin 9)
    (hnear : 5000 * (polyDefectPairs (balancedColoringOfFC (by decide) rfl C hbal) part).card ≤ t ^ 2) :
    ∃ f : (graphK2r 4).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by decide) rfl C hbal (graphK2r 4)).mp
    (hasRainbow_K24_m9_of_near_PolygonF32 ht (balancedColoringOfFC (by decide) rfl C hbal) part hnear)

/-! ### Section 5: Tier 2/3 Structural Reinforcement (`Type-M1` `(5,3,1)` Rigidity & `t = 2`) -/

/-- **Theorem 5A (`Type-M1` `(5,3,1)` Rigidity, `∀ t ≥ 1`):**
In any `K_{2,4}`-free balanced `9`-coloring of `K_{9t+1}`, every pair `u ≠ v` with
`¬ HasTripleBlockPartition c u v` and `monoCount c u v = t - 1` satisfies:
1. every monochromatic cherry at `(u, v)` has color `c(u, v)` (so `c(u, v)` is isolated in `H_{u,v}`), and
2. the remaining `8` colors `Fin 9 \ {c(u, v)}` partition into a `5`-set `B₅` and a `3`-set `B₃`
   capturing every cherry `(c(u, w), c(v, w))` (`H_{u,v} \ {c(u, v)} ⊆ K₅ ⊔ K₃`). -/
theorem non_typeT_mono_eq_pred_K5_K3 {t : ℕ} (ht : 1 ≤ t)
    (c : BalancedColoring (9 * t + 1) 9 t)
    (hno_rain : ¬ HasRainbow c (graphK2r 4))
    {u v : Fin (9 * t + 1)} (huv : u ≠ v)
    (hnotT : ¬ HasTripleBlockPartition c u v)
    (hmono : monoCount c u v = t - 1) :
    (∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v) ∧
    ∃ B5 B3 : Finset (Fin 9),
      B5.card = 5 ∧ B3.card = 3 ∧
      Disjoint B5 B3 ∧ c.color u v ∉ B5 ∧ c.color u v ∉ B3 ∧
      B5 ∪ B3 = Finset.univ.erase (c.color u v) ∧
      ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → c.color u w ≠ c.color u v →
        (c.color u w ∈ B5 ∧ c.color v w ∈ B5) ∨ (c.color u w ∈ B3 ∧ c.color v w ∈ B3) := by
  classical
  have hrig : ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → c.color u w = c.color v w → c.color u w = c.color u v := by
    rcases tutte_berge_3r_minus_3_dichotomy c rfl (by decide : 3 ≤ 4) rfl ht hno_rain huv with hT | ⟨_, hr⟩
    · exact (hnotT hT).elim
    · exact (hr hmono).resolve_left hnotT
  refine ⟨hrig, ?_⟩
  let c0 : Fin 9 := c.color u v
  -- First prove `c0` has NO edges in `H_{u,v}`!
  have hc0_iso : ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → (c.color u w = c0 ↔ c.color v w = c0) := by
    intro w hwu hwv
    let Mu := Finset.univ.filter (fun x : Fin (9 * t + 1) => x ≠ u ∧ x ≠ v ∧ c.color u x = c.color v x)
    have hMu_sub_u : Mu ⊆ (c.colorNeighbors u c0).erase v := fun x hx => by
      rcases (mem_filter.mp hx).2 with ⟨h1, h2, h3⟩
      exact mem_erase.mpr ⟨h2, BalancedColoring.mem_colorNeighbors.mpr ⟨h1, hrig x h1 h2 h3⟩⟩
    have hMu_sub_v : Mu ⊆ (c.colorNeighbors v c0).erase u := fun x hx => by
      rcases (mem_filter.mp hx).2 with ⟨h1, h2, h3⟩
      exact mem_erase.mpr ⟨h1, BalancedColoring.mem_colorNeighbors.mpr ⟨h2, h3.symm.trans (hrig x h1 h2 h3)⟩⟩
    have hcard_u : ((c.colorNeighbors u c0).erase v).card = t - 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩),
        c.card_colorNeighbors u c0]
    have hcard_v : ((c.colorNeighbors v c0).erase u).card = t - 1 := by
      rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩),
        c.card_colorNeighbors v c0]
    have hEu : Mu = (c.colorNeighbors u c0).erase v := Finset.eq_of_subset_of_card_le hMu_sub_u (by
      rw [hcard_u]; exact le_of_eq hmono.symm)
    have hEv : Mu = (c.colorNeighbors v c0).erase u := Finset.eq_of_subset_of_card_le hMu_sub_v (by
      rw [hcard_v]; exact le_of_eq hmono.symm)
    constructor
    · intro h1
      have : w ∈ Mu := hEu.symm ▸ mem_erase.mpr ⟨hwv, BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, h1⟩⟩
      exact (BalancedColoring.mem_colorNeighbors.mp (mem_erase.mp (hEv ▸ this)).2).2
    · intro h2
      have : w ∈ Mu := hEv.symm ▸ mem_erase.mpr ⟨hwu, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, h2⟩⟩
      exact (BalancedColoring.mem_colorNeighbors.mp (mem_erase.mp (hEu ▸ this)).2).2
  -- Build cherry graph `H` on `Fin 9` and apply `tutte_berge_of_no_large_matching`!
  let H : SimpleGraph (Fin 9) := {
    Adj := fun a b => a ≠ b ∧ ∃ w : Fin (9 * t + 1), w ≠ u ∧ w ≠ v ∧
      ((c.color u w = a ∧ c.color v w = b) ∨ (c.color u w = b ∧ c.color v w = a))
    symm := ⟨fun a b ⟨hne, w, h1, h2, hor⟩ => ⟨hne.symm, w, h1, h2, hor.symm⟩⟩
    loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩
  }
  have hno_m : ∀ M : H.Subgraph, M.IsMatching → M.verts.ncard ≤ 2 * 3 := by
    intro M hM; by_contra hbig; push Not at hbig
    -- Extract 4 matching edges → direct rainbow `K_{2,4}` via `hasRainbow_K24_of_four_cherries`!
    let Efin : Finset (Sym2 (Fin 9)) := M.edgeSet.toFinset
    have hE2 : 2 * Efin.card = M.verts.ncard := by
      have hbij : ∀ e ∈ Efin, (Finset.univ.filter (fun a : Fin 9 => a ∈ e ∧ a ∈ M.verts)).card = 2 := by
        intro e he
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ Set.mem_toFinset.mp he)
        have hset : Finset.univ.filter (fun a : Fin 9 => a ∈ e ∧ a ∈ M.verts) = {e.out.1, e.out.2} := by
          ext a; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hae, _⟩; exact Sym2.mem_iff.mp (by rwa [ho] : a ∈ s(e.out.1, e.out.2))
          · rintro (rfl | rfl)
            · exact ⟨by have h : e.out.1 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_left _ _; rwa [ho] at h,
                M.edge_vert hadj⟩
            · exact ⟨by have h : e.out.2 ∈ s(e.out.1, e.out.2) := Sym2.mem_mk_right _ _; rwa [ho] at h,
                M.edge_vert (M.symm.symm _ _ hadj)⟩
        rw [hset, Finset.card_pair (H.ne_of_adj (M.adj_sub hadj))]
      have hVfin : M.verts.toFinset =
          Efin.biUnion (fun e => Finset.univ.filter (fun a : Fin 9 => a ∈ e ∧ a ∈ M.verts)) := by
        ext a; simp only [Set.mem_toFinset, mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun ha => by rcases hM ha with ⟨b, hab, _⟩; exact ⟨s(a, b), Set.mem_toFinset.mpr ((M.mem_edgeSet).mpr hab), Sym2.mem_mk_left a b, ha⟩,
               fun ⟨_, _, _, ha⟩ => ha⟩
      have hdj : (Efin : Set (Sym2 (Fin 9))).PairwiseDisjoint
          (fun e => Finset.univ.filter (fun a : Fin 9 => a ∈ e ∧ a ∈ M.verts)) := by
        intro e₁ h₁ e₂ h₂ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro a ha1 ha2
        have hpair : ∀ (e : Sym2 (Fin 9)), e ∈ M.edgeSet → a ∈ e → ∃ b, M.Adj a b ∧ e = s(a, b) := by
          intro e he hae; have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
          have hadj : M.Adj e.out.1 e.out.2 := (M.mem_edgeSet).mp (ho.symm ▸ he)
          rcases Sym2.mem_iff.mp (by rwa [ho] : a ∈ s(e.out.1, e.out.2)) with h | h
          · exact ⟨e.out.2, h ▸ hadj, ho.symm.trans (by rw [h])⟩
          · exact ⟨e.out.1, M.symm.symm _ _ (h ▸ hadj), ho.symm.trans (by rw [h, Sym2.eq_swap])⟩
        rcases hpair e₁ (Set.mem_toFinset.mp h₁) (mem_filter.mp ha1).2.1 with ⟨b₁, hb₁, he₁⟩
        rcases hpair e₂ (Set.mem_toFinset.mp h₂) (mem_filter.mp ha2).2.1 with ⟨b₂, hb₂, he₂⟩
        exact hne (by rw [he₁, he₂, hM.eq_of_adj_left hb₁ hb₂])
      rw [Set.ncard_eq_toFinset_card', hVfin, Finset.card_biUnion hdj,
        Finset.sum_congr rfl hbij, Finset.sum_const, smul_eq_mul, mul_comm]
    rcases Finset.exists_subset_card_eq (by omega : 4 ≤ Efin.card) with ⟨E4, hE4s, hE4c⟩
    let e4 := E4.equivFinOfCardEq hE4c
    have hex_w : ∀ i : Fin 4, ∃ w : Fin (9 * t + 1), w ≠ u ∧ w ≠ v ∧
        s(c.color u w, c.color v w) = (e4.symm i).1 := fun i => by
      let e := (e4.symm i).1; have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hadj : H.Adj e.out.1 e.out.2 := M.adj_sub ((M.mem_edgeSet).mp (ho.symm ▸ Set.mem_toFinset.mp (hE4s (e4.symm i).2)))
      rcases hadj.2 with ⟨w, h1, h2, hor⟩
      refine ⟨w, h1, h2, ?_⟩; rcases hor with ⟨a, b⟩ | ⟨a, b⟩
      · rw [a, b, ho]
      · rw [a, b, Sym2.eq_swap, ho]
    choose bot hbu hbv hbeq using hex_w
    have hdisj_col : ∀ i j : Fin 4, i ≠ j →
        ∀ a ∈ s(c.color u (bot i), c.color v (bot i)), a ∉ s(c.color u (bot j), c.color v (bot j)) := by
      intro i j hij a ha1 ha2
      have hpm : ∀ k : Fin 4, M.Adj (c.color u (bot k)) (c.color v (bot k)) := fun k =>
        (M.mem_edgeSet).mp (by rw [hbeq k]; exact Set.mem_toFinset.mp (hE4s (e4.symm k).2))
      have hmm : ∀ k : Fin 4, ∀ x ∈ s(c.color u (bot k), c.color v (bot k)), ∃ y, M.Adj x y ∧ s(x, y) = (e4.symm k).1 := by
        intro k x hx; rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨c.color v (bot k), hpm k, hbeq k⟩
        · exact ⟨c.color u (bot k), M.symm.symm _ _ (hpm k), by rw [Sym2.eq_swap, hbeq k]⟩
      rcases hmm i a ha1 with ⟨y₁, hy₁, he₁⟩
      rcases hmm j a ha2 with ⟨y₂, hy₂, he₂⟩
      exact hij (e4.symm.injective (Subtype.ext (by rw [← he₁, ← he₂, hM.eq_of_adj_left hy₁ hy₂])))
    have hne_col : ∀ i : Fin 4, c.color u (bot i) ≠ c.color v (bot i) := fun i =>
      H.ne_of_adj (M.adj_sub ((M.mem_edgeSet).mp (by rw [hbeq i]; exact Set.mem_toFinset.mp (hE4s (e4.symm i).2))))
    have hbot_ne : ∀ i j : Fin 4, i ≠ j → bot i ≠ bot j := fun i j hij heq =>
      hij (e4.symm.injective (Subtype.ext (by rw [← hbeq i, ← hbeq j, heq])))
    have hverts : [u, v, bot 0, bot 1, bot 2, bot 3].Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨huv, (hbu 0).symm, (hbu 1).symm, (hbu 2).symm, (hbu 3).symm⟩,
             ⟨(hbv 0).symm, (hbv 1).symm, (hbv 2).symm, (hbv 3).symm⟩,
             ⟨hbot_ne 0 1 (by decide), hbot_ne 0 2 (by decide), hbot_ne 0 3 (by decide)⟩,
             ⟨hbot_ne 1 2 (by decide), hbot_ne 1 3 (by decide)⟩,
             hbot_ne 2 3 (by decide)⟩
    have hcols : [c.color u (bot 0), c.color v (bot 0),
                  c.color u (bot 1), c.color v (bot 1),
                  c.color u (bot 2), c.color v (bot 2),
                  c.color u (bot 3), c.color v (bot 3)].Nodup := by
      have hd : ∀ i j : Fin 4, i ≠ j →
          c.color u (bot i) ≠ c.color u (bot j) ∧ c.color u (bot i) ≠ c.color v (bot j) ∧
          c.color v (bot i) ≠ c.color u (bot j) ∧ c.color v (bot i) ≠ c.color v (bot j) := fun i j hij =>
        ⟨fun h => hdisj_col i j hij _ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _),
         fun h => hdisj_col i j hij _ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _),
         fun h => hdisj_col i j hij _ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _),
         fun h => hdisj_col i j hij _ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hne_col 0, (hd 0 1 (by decide)).1, (hd 0 1 (by decide)).2.1,
              (hd 0 2 (by decide)).1, (hd 0 2 (by decide)).2.1,
              (hd 0 3 (by decide)).1, (hd 0 3 (by decide)).2.1⟩,
             ⟨(hd 0 1 (by decide)).2.2.1, (hd 0 1 (by decide)).2.2.2,
              (hd 0 2 (by decide)).2.2.1, (hd 0 2 (by decide)).2.2.2,
              (hd 0 3 (by decide)).2.2.1, (hd 0 3 (by decide)).2.2.2⟩,
             ⟨hne_col 1, (hd 1 2 (by decide)).1, (hd 1 2 (by decide)).2.1,
              (hd 1 3 (by decide)).1, (hd 1 3 (by decide)).2.1⟩,
             ⟨(hd 1 2 (by decide)).2.2.1, (hd 1 2 (by decide)).2.2.2,
              (hd 1 3 (by decide)).2.2.1, (hd 1 3 (by decide)).2.2.2⟩,
             ⟨hne_col 2, (hd 2 3 (by decide)).1, (hd 2 3 (by decide)).2.1⟩,
             ⟨(hd 2 3 (by decide)).2.2.1, (hd 2 3 (by decide)).2.2.2⟩,
             hne_col 3⟩
    exact hno_rain (hasRainbow_K24_of_four_cherries c u v bot hverts hcols)
  -- Strip `c0` and build exact Tutte–Berge partition of `V' = Fin 9 \ {c0}`!
  rcases tutte_berge_of_no_large_matching H hno_m with ⟨S0, comps0, hdisj0, hcov0, htb0⟩
  let V' : Finset (Fin 9) := Finset.univ.erase c0
  let S : Finset (Fin 9) := S0.erase c0
  let stripped : Finset (Finset (Fin 9)) := (comps0.image (fun C => (C \ S0).erase c0)).filter Finset.Nonempty
  let uncov : Finset (Fin 9) := V'.filter (fun a => a ∉ S ∧ ∀ C ∈ stripped, a ∉ C)
  let comps : Finset (Finset (Fin 9)) := stripped ∪ uncov.image (fun a => ({a} : Finset (Fin 9)))
  have hS_sub : S ⊆ V' := fun a ha => mem_erase.mpr ⟨(mem_erase.mp ha).1, mem_univ _⟩
  have hdisj : (comps : Set (Finset (Fin 9))).PairwiseDisjoint id := by
    intro A hA B hB hne
    have hst : (stripped : Set (Finset (Fin 9))).PairwiseDisjoint id := by
      intro X hX Y hY hXY
      rcases mem_image.mp (mem_filter.mp hX).1 with ⟨C₁, hC₁, rfl⟩
      rcases mem_image.mp (mem_filter.mp hY).1 with ⟨C₂, hC₂, rfl⟩
      exact (hdisj0 hC₁ hC₂ (fun h => hXY (by rw [h]))).mono
        ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
        ((Finset.erase_subset _ _).trans Finset.sdiff_subset)
    simp only [comps, mem_coe, mem_union] at hA hB
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · exact hst hA hB hne
    · rcases mem_image.mp hB with ⟨a, ha, rfl⟩
      exact Finset.disjoint_singleton_right.mpr ((mem_filter.mp ha).2.2 A hA)
    · rcases mem_image.mp hA with ⟨a, ha, rfl⟩
      exact Finset.disjoint_singleton_left.mpr ((mem_filter.mp ha).2.2 B hB)
    · rcases mem_image.mp hA with ⟨a, _, rfl⟩
      rcases mem_image.mp hB with ⟨b, _, rfl⟩
      exact Finset.disjoint_singleton.mpr (fun h => hne (by rw [h]))
  have hprop : ∀ C ∈ comps, C.Nonempty ∧ Disjoint C S ∧ c0 ∉ C := by
    intro C hC; rcases mem_union.mp hC with h1 | h2
    · rcases mem_image.mp (mem_filter.mp h1).1 with ⟨D, _, rfl⟩
      exact ⟨(mem_filter.mp h1).2,
        Finset.sdiff_disjoint.mono (Finset.erase_subset _ _) (Finset.erase_subset _ _),
        Finset.notMem_erase c0 _⟩
    · rcases mem_image.mp h2 with ⟨a, ha, rfl⟩
      exact ⟨Finset.singleton_nonempty a,
        Finset.disjoint_singleton_left.mpr (mem_filter.mp ha).2.1,
        fun h => (mem_erase.mp (mem_filter.mp ha).1).1 (mem_singleton.mp h).symm⟩
  have hcov_v : ∀ a ∈ V', a ∉ S → ∃ C ∈ comps, a ∈ C := fun a ha haS => by
    by_cases h : ∃ C ∈ stripped, a ∈ C
    · rcases h with ⟨C, hC, haC⟩; exact ⟨C, mem_union_left _ hC, haC⟩
    · push Not at h
      exact ⟨{a}, mem_union_right _ (mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, haS, h⟩, rfl⟩),
        mem_singleton_self a⟩
  have hcov_e : ∀ a b : Fin 9, a ≠ b → a ∈ V' → b ∈ V' → a ∉ S → b ∉ S → H.Adj a b →
      ∃ C ∈ comps, a ∈ C ∧ b ∈ C := fun a b hab ha hb haS hbS hadj => by
    have hac : a ≠ c0 := (mem_erase.mp ha).1
    have hbc : b ≠ c0 := (mem_erase.mp hb).1
    have haS0 : a ∉ S0 := fun h => haS (mem_erase.mpr ⟨hac, h⟩)
    have hbS0 : b ∉ S0 := fun h => hbS (mem_erase.mpr ⟨hbc, h⟩)
    rcases hcov0 a b hab haS0 hbS0 hadj with ⟨D, hD, haD, hbD⟩
    have haE : a ∈ (D \ S0).erase c0 := mem_erase.mpr ⟨hac, mem_sdiff.mpr ⟨haD, haS0⟩⟩
    have hbE : b ∈ (D \ S0).erase c0 := mem_erase.mpr ⟨hbc, mem_sdiff.mpr ⟨hbD, hbS0⟩⟩
    exact ⟨(D \ S0).erase c0, mem_union_left _ (mem_filter.mpr ⟨mem_image.mpr ⟨D, hD, rfl⟩, ⟨a, haE⟩⟩), haE, hbE⟩
  have htb : S.card + ∑ C ∈ comps, C.card / 2 ≤ 3 := by
    have hdj : Disjoint stripped (uncov.image (fun a => ({a} : Finset (Fin 9)))) :=
      Finset.disjoint_left.mpr fun A h1 h2 => by
        rcases mem_image.mp h2 with ⟨a, ha, rfl⟩
        exact (mem_filter.mp ha).2.2 {a} h1 (mem_singleton_self a)
    have hsing0 : ∑ C ∈ uncov.image (fun a => ({a} : Finset (Fin 9))), C.card / 2 = 0 :=
      Finset.sum_eq_zero fun C hC => by rcases mem_image.mp hC with ⟨_, _, rfl⟩; simp
    have hst_le : ∑ C ∈ stripped, C.card / 2 ≤ ∑ C ∈ comps0, C.card / 2 :=
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans
        ((Finset.sum_image_le_of_nonneg fun _ _ => Nat.zero_le _).trans
          (Finset.sum_le_sum fun _ _ => Nat.div_le_div_right
            (Finset.card_erase_le.trans (Finset.card_le_card Finset.sdiff_subset))))
    have hS_le : S.card ≤ S0.card := Finset.card_erase_le
    rw [show comps = stripped ∪ uncov.image (fun a => ({a} : Finset (Fin 9))) from rfl,
      Finset.sum_union hdj, hsing0, add_zero]
    omega
  have hsum_comps : S.card + ∑ C ∈ comps, C.card = 8 := by
    have hU : V' = S ∪ comps.biUnion id := by
      ext a; simp only [mem_union, mem_biUnion, id_eq]
      constructor
      · intro ha; by_cases h : a ∈ S
        · exact Or.inl h
        · exact Or.inr (hcov_v a ha h)
      · rintro (haS | ⟨C, hC, haC⟩)
        · exact hS_sub haS
        · exact mem_erase.mpr ⟨fun h => (hprop C hC).2.2 (h ▸ haC), mem_univ _⟩
    have hdj_SU : Disjoint S (comps.biUnion id) := Finset.disjoint_left.mpr fun a haS haU => by
      rcases mem_biUnion.mp haU with ⟨C, hC, haC⟩
      exact Finset.disjoint_left.mp (hprop C hC).2.1 haC haS
    have hcard := congrArg Finset.card hU
    rw [Finset.card_union_of_disjoint hdj_SU, Finset.card_biUnion hdisj] at hcard
    simp only [id_eq] at hcard
    have hV'c : V'.card = 8 := by
      rw [Finset.card_erase_of_mem (mem_univ c0), Finset.card_univ, Fintype.card_fin]
    omega
  -- Balance of `I1` (singletons in `comps`) vs `S`: since there is NO mono outside `c0`,
  -- ALL edges from `I1` go to `S`! So `|I1| ≤ |S|`!
  let singles := comps.filter (fun C => C.card = 1)
  let evens := comps.filter (fun C => C.card % 2 = 0)
  let bigOdd := comps.filter (fun C => C.card % 2 = 1 ∧ 3 ≤ C.card)
  have hI1_le_S : singles.card ≤ S.card := by
    let I1 := singles.biUnion id
    have hI1_card : I1.card = singles.card := by
      rw [Finset.card_biUnion (hdisj.subset (Finset.filter_subset _ _))]
      simp only [id_eq]
      rw [Finset.sum_congr rfl fun C hC => (mem_filter.mp hC).2]; simp [singles]
    let Wu := I1.biUnion (fun a => c.colorNeighbors u a)
    let Wv := S.biUnion (fun b => c.colorNeighbors v b)
    have hdj_u : (I1 : Set (Fin 9)).PairwiseDisjoint (fun a => c.colorNeighbors u a) := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans (BalancedColoring.mem_colorNeighbors.mp h2).2)
    have hWu_card : Wu.card = I1.card * t := by
      rw [Finset.card_biUnion hdj_u]; simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
    have hWv_le : Wv.card ≤ S.card * t :=
      Finset.card_biUnion_le.trans (by simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul])
    have hsub : Wu ⊆ Wv := by
      intro w hw
      rcases mem_biUnion.mp hw with ⟨a, haI, hwa⟩
      rcases mem_biUnion.mp haI with ⟨C, hC, haC⟩
      have hCin : C ∈ comps := (mem_filter.mp hC).1
      have haV' : a ∈ V' := mem_erase.mpr ⟨fun h => (hprop C hCin).2.2 (h ▸ haC), mem_univ _⟩
      have haS : a ∉ S := Finset.disjoint_left.mp (hprop C hCin).2.1 haC
      have hwu : w ≠ u := (BalancedColoring.mem_colorNeighbors.mp hwa).1
      have hca : c.color u w = a := (BalancedColoring.mem_colorNeighbors.mp hwa).2
      have hwv : w ≠ v := fun h => (mem_erase.mp haV').1 (by rw [← hca, h])
      have hbv : c.color v w ∈ V' := mem_erase.mpr
        ⟨fun h => (mem_erase.mp haV').1 (hca.symm.trans ((hc0_iso w hwu hwv).mpr h)), mem_univ _⟩
      have hne_ab : a ≠ c.color v w := fun h =>
        (mem_erase.mp haV').1 (hca.symm.trans (hrig w hwu hwv (hca.trans h)))
      have hbS : c.color v w ∈ S := by
        by_contra hns
        rcases hcov_e a (c.color v w) hne_ab haV' hbv haS hns ⟨hne_ab, w, hwu, hwv, Or.inl ⟨hca, rfl⟩⟩
          with ⟨C2, hC2, haC2, hbC2⟩
        have hCeq : C = C2 := by by_contra hne; exact Finset.disjoint_left.mp (hdisj hCin hC2 hne) haC haC2
        subst hCeq
        have h2 := Finset.card_le_card (show ({a, c.color v w} : Finset (Fin 9)) ⊆ C by
          intro x hx; rcases mem_insert.mp hx with rfl | hx'
          · exact haC
          · rw [mem_singleton.mp hx']; exact hbC2)
        rw [Finset.card_pair hne_ab] at h2
        have := (mem_filter.mp hC).2; omega
      exact mem_biUnion.mpr ⟨c.color v w, hbS, BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, rfl⟩⟩
    have hmul := (hWu_card ▸ Finset.card_le_card hsub).trans hWv_le
    rw [hI1_card] at hmul
    exact Nat.le_of_mul_le_mul_right hmul ht
  -- Exact parity arithmetic: `2*S.card + evens.card + 2*bigOdd.card ...`
  have hdj_se : Disjoint singles evens := Finset.disjoint_left.mpr fun C h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hdj_sb : Disjoint singles bigOdd := Finset.disjoint_left.mpr fun C h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.2; omega
  have hdj_eb : Disjoint evens bigOdd := Finset.disjoint_left.mpr fun C h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2.1; omega
  have hce : comps = singles ∪ evens ∪ bigOdd := by
    ext C; simp only [singles, evens, bigOdd, mem_union, mem_filter]
    constructor
    · intro hC; have hp := (hprop C hC).1.card_pos
      by_cases hm : C.card % 2 = 0
      · exact Or.inl (Or.inr ⟨hC, hm⟩)
      · by_cases h1 : C.card = 1
        · exact Or.inl (Or.inl ⟨hC, h1⟩)
        · exact Or.inr ⟨hC, by omega, by omega⟩
    · rintro ((⟨hC, _⟩ | ⟨hC, _⟩) | ⟨hC, _⟩) <;> exact hC
  have hparity : ∑ C ∈ comps, C.card = 2 * (∑ C ∈ comps, C.card / 2) + singles.card + bigOdd.card := by
    rw [Finset.sum_congr rfl fun C _ => (Nat.div_add_mod C.card 2).symm,
      Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc]
    congr 1
    rw [hce, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
      Finset.sum_union hdj_se]
    have hs_one : ∑ C ∈ singles, C.card % 2 = singles.card := by
      rw [Finset.sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2]]
      simp
    have he_zero : ∑ C ∈ evens, C.card % 2 = 0 :=
      Finset.sum_eq_zero fun C hC => (mem_filter.mp hC).2
    have hb_one : ∑ C ∈ bigOdd, C.card % 2 = bigOdd.card := by
      rw [Finset.sum_congr rfl fun C hC => (mem_filter.mp hC).2.1]
      simp
    rw [hs_one, he_zero, hb_one, add_zero]
  have hsum_s : ∑ C ∈ singles, C.card = singles.card := by
    rw [Finset.sum_congr rfl fun C hC => (mem_filter.mp hC).2]; simp [singles]
  have hsum_e : 2 * evens.card ≤ ∑ C ∈ evens, C.card :=
    calc 2 * evens.card = ∑ _C ∈ evens, 2 := by simp [mul_comm]
      _ ≤ ∑ C ∈ evens, C.card := Finset.sum_le_sum fun C hC => by
          have := (hprop C (mem_filter.mp hC).1).1.card_pos; have := (mem_filter.mp hC).2; omega
  have hsum_b : 3 * bigOdd.card ≤ ∑ C ∈ bigOdd, C.card :=
    calc 3 * bigOdd.card = ∑ _C ∈ bigOdd, 3 := by simp [mul_comm]
      _ ≤ ∑ C ∈ bigOdd, C.card := Finset.sum_le_sum fun C hC => (mem_filter.mp hC).2.2
  have hsplit : ∑ C ∈ comps, C.card = singles.card + ∑ C ∈ evens, C.card + ∑ C ∈ bigOdd, C.card := by
    rw [hce, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdj_sb, hdj_eb⟩),
      Finset.sum_union hdj_se, hsum_s]
  -- Wait: `S.card + singles.card + bigOdd.card ≥ 2`, `S.card ≥ singles.card`, `S.card + ∑ C/2 ≤ 3`, `S.card + ∑ C = 8`
  -- forces `(S.card, evens.card, singles.card) ∈ {(0,0,0), (1,0,0)}` (wait: `(1,0,0)` gives `(3,3,1)` + `S={s}`, which
  -- ALSO makes `S={s}` + `I1` = impossible? Wait: `S={s}, comps=(3,3,1)` has `I1=1, S=1` ⇒ `T0 = {c0, s, a1}` is a `(3,3,3)` Type-T partition!!).
  have hS0 : S.card = 0 := by
    by_contra hne
    have hS1 : S.card = 1 ∧ evens.card = 0 ∧ singles.card = 1 ∧ bigOdd.card = 2 := by omega
    -- In case `(S.card = 1, evens = 0, singles = 1, bigOdd = 2)`: `T0 = {c0} ∪ S ∪ I1` has card 3,
    -- and every edge of `S` goes to `I1` (since `I1` has size 1 = `S.card` and ALL edges of `I1` go to `S`!)
    -- ⇒ `HasTripleBlockPartition c u v`, contradicting `hnotT`!!
    exfalso
    have hE_emp : evens = ∅ := Finset.card_eq_zero.mp hS1.2.1
    rcases Finset.card_eq_one.mp hS1.1 with ⟨s0, hSeq⟩
    rcases Finset.card_eq_one.mp hS1.2.2.1 with ⟨C1, hC1eq⟩
    have hC1_in : C1 ∈ comps := (mem_filter.mp (show C1 ∈ singles by rw [hC1eq]; exact mem_singleton_self C1)).1
    have hC1_card : C1.card = 1 := (mem_filter.mp (show C1 ∈ singles by rw [hC1eq]; exact mem_singleton_self C1)).2
    rcases Finset.card_eq_one.mp hC1_card with ⟨i0, hi0eq⟩
    have hs0_ne_c0 : s0 ≠ c0 := (mem_erase.mp (hSeq ▸ mem_singleton_self s0)).1
    have hi0_ne_c0 : i0 ≠ c0 := fun h => (hprop C1 hC1_in).2.2 (h ▸ hi0eq ▸ mem_singleton_self i0)
    have hi0_ne_s0 : i0 ≠ s0 := fun h =>
      Finset.disjoint_left.mp (hprop C1 hC1_in).2.1 (hi0eq ▸ mem_singleton_self i0) (h ▸ hSeq ▸ mem_singleton_self s0)
    -- Every neighbor of `i0` from `u` has color `s0` from `v` (and vice versa)!
    have hi0_to_s0 : ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v →
        (c.color u w = i0 → c.color v w = s0) ∧ (c.color v w = i0 → c.color u w = s0) := by
      intro w hwu hwv
      constructor
      · intro h1
        have hbv : c.color v w ∈ V' := mem_erase.mpr
          ⟨fun h => hi0_ne_c0 (h1.symm.trans ((hc0_iso w hwu hwv).mpr h)), mem_univ _⟩
        have hne : i0 ≠ c.color v w := fun h =>
          hi0_ne_c0 (h1.symm.trans (hrig w hwu hwv (h1.trans h)))
        by_contra hns0
        have hns : c.color v w ∉ S := fun h => hns0 (mem_singleton.mp (hSeq ▸ h))
        have hi0_ns : i0 ∉ S := fun h => hi0_ne_s0 (mem_singleton.mp (hSeq ▸ h))
        rcases hcov_e i0 (c.color v w) hne (mem_erase.mpr ⟨hi0_ne_c0, mem_univ _⟩) hbv hi0_ns hns
            ⟨hne, w, hwu, hwv, Or.inl ⟨h1, rfl⟩⟩ with ⟨C2, hC2, hA2, hB2⟩
        have hCeq : C1 = C2 := by
          by_contra hneC
          exact Finset.disjoint_left.mp (hdisj hC1_in hC2 hneC) (show i0 ∈ C1 by rw [hi0eq]; exact mem_singleton_self i0) hA2
        subst hCeq; exact hne (mem_singleton.mp (show c.color v w ∈ {i0} by rw [← hi0eq]; exact hB2)).symm
      · intro h2
        have hau : c.color u w ∈ V' := mem_erase.mpr
          ⟨fun h => hi0_ne_c0 (h2.symm.trans ((hc0_iso w hwu hwv).mp h)), mem_univ _⟩
        have hne : i0 ≠ c.color u w := fun h => by
          have heq : c.color u w = c.color v w := h.symm.trans h2.symm
          exact hi0_ne_c0 (h.trans (hrig w hwu hwv heq))
        by_contra hns0
        have hns : c.color u w ∉ S := fun h => hns0 (mem_singleton.mp (hSeq ▸ h))
        have hi0_ns : i0 ∉ S := fun h => hi0_ne_s0 (mem_singleton.mp (hSeq ▸ h))
        rcases hcov_e i0 (c.color u w) hne (mem_erase.mpr ⟨hi0_ne_c0, mem_univ _⟩) hau hi0_ns hns
            ⟨hne, w, hwu, hwv, Or.inr ⟨rfl, h2⟩⟩ with ⟨C2, hC2, hA2, hB2⟩
        have hCeq : C1 = C2 := by
          by_contra hneC
          exact Finset.disjoint_left.mp (hdisj hC1_in hC2 hneC) (show i0 ∈ C1 by rw [hi0eq]; exact mem_singleton_self i0) hA2
        subst hCeq; exact hne (mem_singleton.mp (show c.color u w ∈ {i0} by rw [← hi0eq]; exact hB2)).symm
    -- By exact cardinality `t`, EVERY neighbor of `s0` from `u` has color `i0` from `v`, and vice versa!
    have hs0_to_i0 : ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v →
        (c.color u w = s0 → c.color v w = i0) ∧ (c.color v w = s0 → c.color u w = i0) := by
      have h1 : c.colorNeighbors u i0 ⊆ c.colorNeighbors v s0 := fun w hw => by
        have hwu := (BalancedColoring.mem_colorNeighbors.mp hw).1
        have hca := (BalancedColoring.mem_colorNeighbors.mp hw).2
        have hwv : w ≠ v := fun h => hi0_ne_c0 (by rw [← hca, h])
        exact BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, (hi0_to_s0 w hwu hwv).1 hca⟩
      have h1eq := Finset.eq_of_subset_of_card_le h1 (by rw [c.card_colorNeighbors u i0, c.card_colorNeighbors v s0])
      have h2 : c.colorNeighbors v i0 ⊆ c.colorNeighbors u s0 := fun w hw => by
        have hwv := (BalancedColoring.mem_colorNeighbors.mp hw).1
        have hca := (BalancedColoring.mem_colorNeighbors.mp hw).2
        have hwu : w ≠ u := fun h => hi0_ne_c0 (by rw [← hca, h, c.symm v u])
        exact BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, (hi0_to_s0 w hwu hwv).2 hca⟩
      have h2eq := Finset.eq_of_subset_of_card_le h2 (by rw [c.card_colorNeighbors v i0, c.card_colorNeighbors u s0])
      intro w hwu hwv
      exact ⟨fun hs => (BalancedColoring.mem_colorNeighbors.mp (h2eq.symm ▸ BalancedColoring.mem_colorNeighbors.mpr ⟨hwu, hs⟩)).2,
             fun hs => (BalancedColoring.mem_colorNeighbors.mp (h1eq.symm ▸ BalancedColoring.mem_colorNeighbors.mpr ⟨hwv, hs⟩)).2⟩
    have hsum_b3 : ∑ C ∈ bigOdd, C.card = 6 := by omega
    have hall3 : ∀ C ∈ bigOdd, C.card = 3 := fun C hC =>
      ((Finset.sum_eq_sum_iff_of_le (s := bigOdd) (f := fun _ => 3) (g := fun D => D.card)
        (fun D hD => (mem_filter.mp hD).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, hS1.2.2.2, hsum_b3]) C hC).symm
    let T0 : Finset (Fin 9) := {c0, s0, i0}
    have hT0_card : T0.card = 3 := by
      simp only [T0]
      rw [Finset.card_insert_of_notMem (by simp [hs0_ne_c0.symm, hi0_ne_c0.symm]),
          Finset.card_insert_of_notMem (by simp [hi0_ne_s0.symm]), Finset.card_singleton]
    have hT0_dj : ∀ C ∈ bigOdd, Disjoint T0 C := fun C hC => by
      have hCin := (mem_filter.mp hC).1
      rw [Finset.disjoint_left]; intro a haT haC
      simp only [T0, mem_insert, mem_singleton] at haT
      rcases haT with rfl | h | h
      · exact (hprop C hCin).2.2 haC
      · rw [h] at haC
        exact Finset.disjoint_left.mp (hprop C hCin).2.1 haC (show s0 ∈ S by rw [hSeq]; exact mem_singleton_self s0)
      · rw [h] at haC
        have hne : C1 ≠ C := fun heq => by have := hall3 C hC; rw [← heq, hC1_card] at this; omega
        exact Finset.disjoint_left.mp (hdisj hC1_in hCin hne) (show i0 ∈ C1 by rw [hi0eq]; exact mem_singleton_self i0) haC
    refine hnotT ⟨insert T0 bigOdd, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne; simp only [mem_coe, mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact hT0_dj B hB
      · exact (hT0_dj A hA).symm
      · exact hdisj (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
    · intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact hT0_card
      · exact hall3 T hT
    · ext a; simp only [mem_biUnion, id_eq, mem_insert, mem_univ, iff_true]
      by_cases hc : a = c0
      · exact ⟨T0, Or.inl rfl, by simp [T0, hc]⟩
      · by_cases hs : a = s0
        · exact ⟨T0, Or.inl rfl, by simp [T0, hs]⟩
        · rcases hcov_v a (mem_erase.mpr ⟨hc, mem_univ _⟩) (by simp [hSeq, hs]) with ⟨C, hC, haC⟩
          rw [hce, hE_emp] at hC; rcases mem_union.mp hC with h1 | hbig
          · simp only [union_empty] at h1
            have : C = C1 := mem_singleton.mp (hC1eq ▸ h1)
            subst this; exact ⟨T0, Or.inl rfl, by simp [T0, mem_singleton.mp (hi0eq ▸ haC)]⟩
          · exact ⟨C, Or.inr hbig, haC⟩
    · intro w hwu hwv
      by_cases h1 : c.color u w = c0
      · exact ⟨T0, mem_insert_self _ _, by simp [T0, h1], by simp [T0, (hc0_iso w hwu hwv).mp h1]⟩
      · by_cases h2 : c.color u w = s0
        · exact ⟨T0, mem_insert_self _ _, by simp [T0, h2], by simp [T0, (hs0_to_i0 w hwu hwv).1 h2]⟩
        · by_cases h3 : c.color u w = i0
          · exact ⟨T0, mem_insert_self _ _, by simp [T0, h3], by simp [T0, (hi0_to_s0 w hwu hwv).1 h3]⟩
          · have hbv : c.color v w ∈ V' := mem_erase.mpr ⟨fun h => h1 ((hc0_iso w hwu hwv).mpr h), mem_univ _⟩
            have hbv_s : c.color v w ∉ S := fun h => by
              rw [hSeq, mem_singleton] at h; exact h3 ((hs0_to_i0 w hwu hwv).2 h)
            have hau : c.color u w ∈ V' := mem_erase.mpr ⟨h1, mem_univ _⟩
            have hau_s : c.color u w ∉ S := by simp [hSeq, h2]
            rcases hcov_v (c.color u w) hau hau_s with ⟨C, hC, haC⟩
            have hCbig : C ∈ bigOdd := by
              rw [hce, hE_emp] at hC; rcases mem_union.mp hC with h1' | hb'
              · simp only [union_empty] at h1'
                have : C = C1 := mem_singleton.mp (hC1eq ▸ h1')
                exact (h3 (mem_singleton.mp (hi0eq ▸ (this ▸ haC)))).elim
              · exact hb'
            by_cases heq : c.color u w = c.color v w
            · exact ⟨C, mem_insert_of_mem hCbig, haC, heq ▸ haC⟩
            · rcases hcov_e _ _ heq hau hbv hau_s hbv_s ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩
                with ⟨C2, hC2, ha2, hb2⟩
              have hCeq : C = C2 := by by_contra hneC; exact Finset.disjoint_left.mp (hdisj (mem_filter.mp hCbig).1 hC2 hneC) haC ha2
              exact ⟨C, mem_insert_of_mem hCbig, haC, hCeq ▸ hb2⟩
  -- Now `S = ∅` ⇒ `singles = ∅`, `evens = ∅`, `bigOdd.card = 2`, `∑ C ∈ bigOdd, C.card = 8`!
  -- Only partition of `8` into two odd parts `≥ 3` is `(5, 3)`!
  have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
  have hsing_emp : singles = ∅ := Finset.card_eq_zero.mp (by omega)
  have hev_emp : evens = ∅ := by
    by_contra hne_ev
    have hev_pos : 1 ≤ evens.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne_ev)
    have hsing_zero : singles.card = 0 := by rw [hsing_emp]; simp
    have h233 : evens.card = 1 ∧ bigOdd.card = 2 := by omega
    have hsum_e2 : ∑ C ∈ evens, C.card = 2 := by omega
    have hsum_b6 : ∑ C ∈ bigOdd, C.card = 6 := by omega
    rcases Finset.card_eq_one.mp h233.1 with ⟨E2, hE2eq⟩
    have hE2_in : E2 ∈ comps := (mem_filter.mp (show E2 ∈ evens by rw [hE2eq]; exact mem_singleton_self E2)).1
    have hE2_card : E2.card = 2 := by rw [hE2eq] at hsum_e2; simpa using hsum_e2
    have hE2_c0 : c0 ∉ E2 := (hprop E2 hE2_in).2.2
    have hall3 : ∀ C ∈ bigOdd, C.card = 3 := fun C hC =>
      ((Finset.sum_eq_sum_iff_of_le (s := bigOdd) (f := fun _ => 3) (g := fun D => D.card)
        (fun D hD => (mem_filter.mp hD).2.2)).mp
        (by rw [Finset.sum_const, smul_eq_mul, h233.2, hsum_b6]) C hC).symm
    let T0 : Finset (Fin 9) := insert c0 E2
    have hT0_card : T0.card = 3 := by rw [Finset.card_insert_of_notMem hE2_c0, hE2_card]
    have hT0_dj : ∀ C ∈ bigOdd, Disjoint T0 C := fun C hC => by
      have hCin := (mem_filter.mp hC).1
      have hne : E2 ≠ C := fun heq => by have := hall3 C hC; rw [← heq, hE2_card] at this; omega
      rw [Finset.disjoint_left]; intro a haT haC
      rcases mem_insert.mp haT with rfl | haE
      · exact (hprop C hCin).2.2 haC
      · exact Finset.disjoint_left.mp (hdisj hE2_in hCin hne) haE haC
    refine hnotT ⟨insert T0 bigOdd, ?_, ?_, ?_, ?_⟩
    · intro A hA B hB hne; simp only [mem_coe, mem_insert] at hA hB
      rcases hA with rfl | hA <;> rcases hB with rfl | hB
      · exact (hne rfl).elim
      · exact hT0_dj B hB
      · exact (hT0_dj A hA).symm
      · exact hdisj (mem_filter.mp hA).1 (mem_filter.mp hB).1 hne
    · intro T hT; rcases mem_insert.mp hT with rfl | hT
      · exact hT0_card
      · exact hall3 T hT
    · ext a; simp only [mem_biUnion, id_eq, mem_insert, mem_univ, iff_true]
      by_cases hc : a = c0
      · exact ⟨T0, Or.inl rfl, by rw [hc]; exact mem_insert_self _ _⟩
      · rcases hcov_v a (mem_erase.mpr ⟨hc, mem_univ _⟩) (by simp [hS_emp]) with ⟨C, hC, haC⟩
        rw [hce, hsing_emp, hE2eq] at hC; simp only [empty_union, mem_union, mem_singleton] at hC
        rcases hC with rfl | hbig
        · exact ⟨T0, Or.inl rfl, mem_insert_of_mem haC⟩
        · exact ⟨C, Or.inr hbig, haC⟩
    · intro w hwu hwv
      by_cases h1 : c.color u w = c0
      · exact ⟨T0, mem_insert_self _ _, by rw [h1]; exact mem_insert_self _ _,
          by rw [(hc0_iso w hwu hwv).mp h1]; exact mem_insert_self _ _⟩
      · have hau : c.color u w ∈ V' := mem_erase.mpr ⟨h1, mem_univ _⟩
        have hbv : c.color v w ∈ V' := mem_erase.mpr ⟨fun h => h1 ((hc0_iso w hwu hwv).mpr h), mem_univ _⟩
        by_cases heq : c.color u w = c.color v w
        · rcases hcov_v (c.color u w) hau (by simp [hS_emp]) with ⟨C, hC, haC⟩
          rw [hce, hsing_emp, hE2eq] at hC; simp only [empty_union, mem_union, mem_singleton] at hC
          rcases hC with rfl | hbig
          · exact ⟨T0, mem_insert_self _ _, mem_insert_of_mem haC, heq ▸ mem_insert_of_mem haC⟩
          · exact ⟨C, mem_insert_of_mem hbig, haC, heq ▸ haC⟩
        · rcases hcov_e _ _ heq hau hbv (by simp [hS_emp]) (by simp [hS_emp])
            ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩ with ⟨C, hC, haC, hbC⟩
          rw [hce, hsing_emp, hE2eq] at hC; simp only [empty_union, mem_union, mem_singleton] at hC
          rcases hC with rfl | hbig
          · exact ⟨T0, mem_insert_self _ _, mem_insert_of_mem haC, mem_insert_of_mem hbC⟩
          · exact ⟨C, mem_insert_of_mem hbig, haC, hbC⟩
  have hbig_card : bigOdd.card = 2 := by
    have : singles.card = 0 := by rw [hsing_emp]; simp
    have : evens.card = 0 := by rw [hev_emp]; simp
    omega
  rcases Finset.card_eq_two.mp hbig_card with ⟨A, B, hAB, hbig_eq⟩
  have hA3 : 3 ≤ A.card := (mem_filter.mp (hbig_eq ▸ mem_insert_self A _)).2.2
  have hB3 : 3 ≤ B.card := (mem_filter.mp (hbig_eq ▸ mem_insert_of_mem (mem_singleton_self B))).2.2
  have hAodd : A.card % 2 = 1 := (mem_filter.mp (hbig_eq ▸ mem_insert_self A _)).2.1
  have hBodd : B.card % 2 = 1 := (mem_filter.mp (hbig_eq ▸ mem_insert_of_mem (mem_singleton_self B))).2.1
  have hAB_sum : A.card + B.card = 8 := by
    have : ∑ C ∈ comps, C.card = 8 := by omega
    rw [hce, hsing_emp, hev_emp, hbig_eq] at this
    simp [Finset.sum_pair hAB] at this; exact this
  have hAB_sizes : (A.card = 5 ∧ B.card = 3) ∨ (A.card = 3 ∧ B.card = 5) := by omega
  have hce_AB : comps = {A, B} := by rw [hce, hsing_emp, hev_emp, hbig_eq]; simp
  have hAB_dj : Disjoint A B := hdisj (hce_AB ▸ mem_insert_self A _)
    (hce_AB ▸ mem_insert_of_mem (mem_singleton_self B)) hAB
  have hAc0 : c0 ∉ A := (hprop A (hce_AB ▸ mem_insert_self A _)).2.2
  have hBc0 : c0 ∉ B := (hprop B (hce_AB ▸ mem_insert_of_mem (mem_singleton_self B))).2.2
  have hAB_union : A ∪ B = V' := by
    ext a; constructor
    · intro ha; rcases mem_union.mp ha with h | h
      · exact mem_erase.mpr ⟨fun he => hAc0 (he ▸ h), mem_univ _⟩
      · exact mem_erase.mpr ⟨fun he => hBc0 (he ▸ h), mem_univ _⟩
    · intro ha; rcases hcov_v a ha (by simp [hS_emp]) with ⟨C, hC, haC⟩
      rw [hce_AB] at hC; rcases mem_insert.mp hC with rfl | hC'
      · exact mem_union_left _ haC
      · exact mem_union_right _ (mem_singleton.mp hC' ▸ haC)
  have hAB_cher : ∀ w : Fin (9 * t + 1), w ≠ u → w ≠ v → c.color u w ≠ c0 →
      (c.color u w ∈ A ∧ c.color v w ∈ A) ∨ (c.color u w ∈ B ∧ c.color v w ∈ B) := by
    intro w hwu hwv hnc0
    have hau : c.color u w ∈ V' := mem_erase.mpr ⟨hnc0, mem_univ _⟩
    have hbv : c.color v w ∈ V' := mem_erase.mpr ⟨fun h => hnc0 ((hc0_iso w hwu hwv).mpr h), mem_univ _⟩
    by_cases heq : c.color u w = c.color v w
    · rw [← hAB_union] at hau
      rcases mem_union.mp hau with h | h
      · exact Or.inl ⟨h, heq ▸ h⟩
      · exact Or.inr ⟨h, heq ▸ h⟩
    · rcases hcov_e _ _ heq hau hbv (by simp [hS_emp]) (by simp [hS_emp])
        ⟨heq, w, hwu, hwv, Or.inl ⟨rfl, rfl⟩⟩ with ⟨C, hC, h1, h2⟩
      rw [hce_AB] at hC; rcases mem_insert.mp hC with rfl | hC'
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨mem_singleton.mp hC' ▸ h1, mem_singleton.mp hC' ▸ h2⟩
  rcases hAB_sizes with ⟨hA5, hB3⟩ | ⟨hA3, hB5⟩
  · exact ⟨A, B, hA5, hB3, hAB_dj, hAc0, hBc0, hAB_union, hAB_cher⟩
  · exact ⟨B, A, hB5, hA3, hAB_dj.symm, hBc0, hAc0, by rw [Finset.union_comm]; exact hAB_union,
      fun w h1 h2 h3 => (hAB_cher w h1 h2 h3).symm⟩

/-- **Theorem 5B (`t = 2`, `K_{19}`, `3 ∤ 19`):**
In ANY balanced `9`-coloring of `K_{19}`, every color class `α : Fin 9` contains a vertex `w`
whose two `α`-neighbors `u, v` satisfy `c.color u v ≠ α` (so `(u, v)` has a monochromatic cherry
of color `α ≠ c(u, v)`, and hence in any `K_{2,4}`-free coloring MUST be `Type-T` or have `monoCount ≥ 2`). -/
theorem t2_color_class_not_all_triangles (c : BalancedColoring (9 * 2 + 1) 9 2) (α : Fin 9) :
    ∃ u v w : Fin (9 * 2 + 1),
      u ≠ v ∧ w ≠ u ∧ w ≠ v ∧
      c.color u w = α ∧ c.color v w = α ∧ c.color u v ≠ α := by
  by_contra hall; push Not at hall
  -- Then every `α`-closed triple `B(x) = {x} ∪ N_α(x)` has size `3` and distinct triples are disjoint,
  -- forcing `3 ∣ 19`, contradiction!
  let B (x : Fin 19) : Finset (Fin 19) := insert x (c.colorNeighbors x α)
  have hB_card : ∀ x : Fin 19, (B x).card = 3 := fun x => by
    rw [Finset.card_insert_of_notMem (c.not_mem_colorNeighbors_self x α), c.card_colorNeighbors x α]
  have hB_eq : ∀ x y : Fin 19, y ∈ B x → B y = B x := by
    intro x y hy
    by_cases hyx : y = x
    · rw [hyx]
    refine Finset.eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hB_card x, hB_card y])
    by_cases hzx : z = x
    · rw [hzx]; exact mem_insert_self x _
    · by_cases hzy : z = y
      · rw [hzy]; exact hy
      · have hcyz : c.color y z = α := (BalancedColoring.mem_colorNeighbors.mp ((mem_insert.mp hz).resolve_left hzy)).2
        have hcyx : c.color y x = α := by rw [c.symm y x]; exact (BalancedColoring.mem_colorNeighbors.mp ((mem_insert.mp hy).resolve_left hyx)).2
        have hcxz : c.color x z = α := hall x z y (Ne.symm hzx) hyx (Ne.symm hzy)
          ((c.symm x y).trans hcyx) ((c.symm z y).trans hcyz)
        exact mem_insert_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨hzx, hcxz⟩)
  let blocks : Finset (Finset (Fin 19)) := Finset.univ.image B
  have hdj : (blocks : Set (Finset (Fin 19))).PairwiseDisjoint id := by
    intro A hA C hC hne
    rcases mem_image.mp hA with ⟨x, _, rfl⟩
    rcases mem_image.mp hC with ⟨y, _, rfl⟩
    dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro z hz1 hz2
    exact hne ((hB_eq x z hz1).symm.trans (hB_eq y z hz2))
  have hbi : blocks.biUnion id = Finset.univ := by
    ext x; simp only [mem_biUnion, id_eq, mem_univ, iff_true, blocks, mem_image, true_and]
    exact ⟨B x, ⟨x, rfl⟩, mem_insert_self x _⟩
  have hcard := congrArg Finset.card hbi
  rw [Finset.card_biUnion hdj] at hcard
  simp only [id_eq] at hcard
  rw [Finset.sum_congr rfl (g := fun _ => 3) (fun A hA => by
    rcases mem_image.mp hA with ⟨x, _, rfl⟩; exact hB_card x),
    Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin] at hcard
  omega

end Erdos811.K24m9PolygonRigidity
