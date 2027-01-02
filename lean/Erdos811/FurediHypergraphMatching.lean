import Erdos811.Core
import Erdos811.ProjectiveBipartite
import Erdos811.SlackEndToEnd
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Füredi's (1981) `r`-Uniform Fractional Matching Theorem & Unconditional `K_{a,b}` Master Laws

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Discharges the external Füredi (1981) hypothesis `hfuredi` of
`Erdos811.ProjectiveBipartite.hasRainbow_Kab_of_furedi_ratio` from first principles —
with zero topology, zero Hahn–Banach, zero LP duality, and zero external citations:

1. **Section 1 — Elementary Linear-Algebra Proof of Füredi (1981):**
   - `IsFracMatching`, `IsMatching`
   - `exists_basic_fracMatching`: strong induction on `|supp(w)| + |slack(w)|`
     using only finite-dimensional `finrank` kernel existence.
   - `furedi_exists_low_neighborhood_edge`: double counting yields an active edge `e₀`
     with closed-neighborhood fractional weight `≤ (r² - r + 1) / r`.
   - `furedi_uniform_fracMatching_le`: every fractional matching on an `r`-uniform
     hypergraph (`r ≥ 2`) admits an integral matching of size `≥ (r / (r² - r + 1)) * ∑ w`.
   - `furedi_multiHypergraph_le`: multiplicity-aware corollary for `D`-bounded color
     hypergraphs.
2. **Section 2 — Exact Tightness at `r = 3` (Fano Plane `PG(2, 2)`):**
   - `fano_furedi_sharp`: `∑ w = 7/3` while every integral matching has size `≤ 1`.
3. **Section 3 — Unconditional Zero-Exception `K_{a,b}` Master Theorems & Spotlights:**
   - `hasRainbow_Kab_furedi_unconditional` (`∀ a ≥ 2, b ≥ 1, t ≥ 1, m ≥ (a²-a+1)(b-1) + C(a,2) + 1`)
   - `hasRainbow_Kab_furedi_sharp_ge3` (`∀ a ≥ 3, b ≥ 1, t ≥ 1, m ≥ (a²-a+1)(b-1) + C(a,2)`, strict `-1`!)
   - `fc_hasRainbow_Kab_furedi_unconditional`, `fc_hasRainbow_Kab_furedi_sharp_ge3`
   - Spotlights: `K_{2,r}` (`3r-1`), `K_{3,r}` (`7r-4`), `K_{3,3}` (`17`), `K_{3,4}` (`24`),
     `K_{4,r}` (`13r-7`), `K_{4,4}` (`45`), `K_{5,r}` (`21r-11`), `K_{5,5}` (`94`).
-/

namespace Erdos811.FurediHypergraphMatching

open Finset SimpleGraph Erdos811 Erdos811.TheoryOf811 Erdos811.ProjectiveBipartite Erdos811.EndToEnd
open scoped BigOperators Classical

/-! ### Section 1: Pure-Kernel Proof of Füredi (1981) -/

/-- A fractional matching on a finite hypergraph `(V, E)`. -/
def IsFracMatching {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) : Prop :=
  (∀ e ∈ E, 0 ≤ w e) ∧ (∀ v : V, ∑ e ∈ E.filter (fun e => v ∈ e), w e ≤ 1)

/-- An integral matching: pairwise-disjoint hyperedges. -/
def IsMatching {V : Type*} [DecidableEq V] (M : Finset (Finset V)) : Prop :=
  ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂

private noncomputable def degAt {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) (v : V) : ℝ :=
  ∑ e ∈ E.filter (fun e => v ∈ e), w e

private noncomputable def suppSet {V : Type*} [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) : Finset (Finset V) :=
  E.filter (fun e => 0 < w e)

private noncomputable def tightSet {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => degAt E w v = 1)

private noncomputable def slackSet {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) : Finset V :=
  Finset.univ.filter (fun v => degAt E w v < 1)

private noncomputable def potential {V : Type*} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)) (w : Finset V → ℝ) : ℕ :=
  (suppSet E w).card + (slackSet E w).card

private lemma degAt_eq_sum_supp {V : Type*} [Fintype V] [DecidableEq V]
    {E : Finset (Finset V)} {w : Finset V → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e) (v : V) :
    degAt E w v = ∑ e ∈ (suppSet E w).filter (fun e => v ∈ e), w e := by
  unfold degAt suppSet
  refine (Finset.sum_subset ?_ ?_).symm
  · intro e he
    simp only [mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  · intro e he hne
    simp only [mem_filter] at he hne
    have hle : ¬ (0 < w e) := fun hp => hne ⟨⟨he.1, hp⟩, he.2⟩
    linarith [hw e he.1]

private lemma sum_eq_sum_supp {V : Type*} [DecidableEq V]
    {E : Finset (Finset V)} {w : Finset V → ℝ} (hw : ∀ e ∈ E, 0 ≤ w e) :
    ∑ e ∈ E, w e = ∑ e ∈ suppSet E w, w e := by
  unfold suppSet
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro e he hne
  have hle : ¬ (0 < w e) := fun hp => hne (mem_filter.mpr ⟨he, hp⟩)
  linarith [hw e he]

private lemma exists_nonzero_in_kernel_of_card_lt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hcard : Fintype.card κ < Fintype.card ι) (T : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) :
    ∃ c : ι → ℝ, c ≠ 0 ∧ T c = 0 := by
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi (R := ℝ), Module.finrank_pi (R := ℝ)] at hle
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  rcases hnot_inj with ⟨a, b, hab, hne⟩
  refine ⟨a - b, sub_ne_zero.mpr hne, ?_⟩
  rw [map_sub, hab, sub_self]

/-- **Basic Fractional Matching Lemma (Pure Linear Algebra):**
Every fractional matching `w` on an `r`-uniform hypergraph (`r ≥ 1`) can be replaced by a
fractional matching `w'` of at least the same total weight with `|supp(w')| ≤ |tight(w')|`. -/
theorem exists_basic_fracMatching {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 1 ≤ r) (E : Finset (Finset V)) (hunif : ∀ e ∈ E, e.card = r)
    (w : Finset V → ℝ) (hw : IsFracMatching E w) :
    ∃ w' : Finset V → ℝ, IsFracMatching E w' ∧
      ∑ e ∈ E, w e ≤ ∑ e ∈ E, w' e ∧
      (suppSet E w').card ≤ (tightSet E w').card := by
  have aux : ∀ k : ℕ, ∀ w₀ : Finset V → ℝ,
      potential E w₀ = k → IsFracMatching E w₀ →
      ∃ w' : Finset V → ℝ, IsFracMatching E w' ∧
        ∑ e ∈ E, w₀ e ≤ ∑ e ∈ E, w' e ∧
        (suppSet E w').card ≤ (tightSet E w').card := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w₀ hk hw₀
      by_cases hfree : ∃ e₀ ∈ suppSet E w₀, ∀ v ∈ e₀, degAt E w₀ v < 1
      · -- Case 1: raise a strictly-slack active edge until some vertex in e₀ hits 1
        rcases hfree with ⟨e₀, he₀_supp, he₀_slack⟩
        have he₀_E : e₀ ∈ E := (mem_filter.mp he₀_supp).1
        have he₀_pos : 0 < w₀ e₀ := (mem_filter.mp he₀_supp).2
        have he₀_ne : e₀.Nonempty := Finset.card_pos.mp (by rw [hunif e₀ he₀_E]; omega)
        rcases Finset.exists_min_image e₀ (fun v => 1 - degAt E w₀ v) he₀_ne with
          ⟨vstar, hvstar_e₀, hvstar_min⟩
        let δ : ℝ := 1 - degAt E w₀ vstar
        have hδ_pos : 0 < δ := by dsimp [δ]; linarith [he₀_slack vstar hvstar_e₀]
        let w₁ : Finset V → ℝ := Function.update w₀ e₀ (w₀ e₀ + δ)
        have hdeg_w1 : ∀ v : V, degAt E w₁ v =
            degAt E w₀ v + (if v ∈ e₀ then δ else 0) := by
          intro v
          unfold degAt
          have hsub : E.filter (fun e => v ∈ e) =
              if v ∈ e₀ then insert e₀ ((E.filter (fun e => v ∈ e)).erase e₀)
              else E.filter (fun e => v ∈ e) := by
            split_ifs with hv
            · exact (Finset.insert_erase (mem_filter.mpr ⟨he₀_E, hv⟩)).symm
            · rfl
          by_cases hv : v ∈ e₀
          · rw [if_pos hv, hsub, if_pos hv,
              Finset.sum_insert (Finset.notMem_erase _ _),
              Finset.sum_insert (Finset.notMem_erase _ _)]
            have hrest : ∑ e ∈ (E.filter (fun e => v ∈ e)).erase e₀, w₁ e =
                ∑ e ∈ (E.filter (fun e => v ∈ e)).erase e₀, w₀ e :=
              Finset.sum_congr rfl fun e he =>
                Function.update_of_ne (Finset.mem_erase.mp he).1 _ _
            rw [hrest, show w₁ e₀ = w₀ e₀ + δ from Function.update_self _ _ _]
            ring
          · rw [if_neg hv]
            have hcongr : ∑ e ∈ E.filter (fun e => v ∈ e), w₁ e =
                ∑ e ∈ E.filter (fun e => v ∈ e), w₀ e :=
              Finset.sum_congr rfl fun e he =>
                Function.update_of_ne (fun heq : e = e₀ => hv (heq ▸ (mem_filter.mp he).2)) _ _
            rw [hcongr, add_zero]
        have hw₁ : IsFracMatching E w₁ := by
          refine ⟨?_, ?_⟩
          · intro e he
            by_cases h : e = e₀
            · subst h; rw [show w₁ e = w₀ e + δ from Function.update_self _ _ _]; linarith
            · rw [show w₁ e = w₀ e from Function.update_of_ne h _ _]; exact hw₀.1 e he
          · intro v
            change degAt E w₁ v ≤ 1
            rw [hdeg_w1 v]
            by_cases hv : v ∈ e₀
            · rw [if_pos hv]
              have hmin := hvstar_min v hv
              dsimp [δ]; linarith
            · rw [if_neg hv, add_zero]; exact hw₀.2 v
        have hsum_le : ∑ e ∈ E, w₀ e ≤ ∑ e ∈ E, w₁ e := by
          refine Finset.sum_le_sum fun e _ => ?_
          by_cases h : e = e₀
          · subst h; rw [show w₁ e = w₀ e + δ from Function.update_self _ _ _]; linarith
          · rw [show w₁ e = w₀ e from Function.update_of_ne h _ _]
        have hsupp_eq : suppSet E w₁ = suppSet E w₀ := by
          ext e; unfold suppSet; simp only [mem_filter]
          by_cases h : e = e₀
          · subst h; simp only [he₀_E, true_and, show w₁ e = w₀ e + δ from Function.update_self _ _ _]
            exact ⟨fun _ => he₀_pos, fun _ => by linarith⟩
          · simp only [show w₁ e = w₀ e from Function.update_of_ne h _ _]
        have hslack_ss : slackSet E w₁ ⊂ slackSet E w₀ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · intro v hv
            simp only [slackSet, mem_filter, mem_univ, true_and] at hv ⊢
            rw [hdeg_w1 v] at hv
            split_ifs at hv <;> linarith
          · intro heq
            have hmem0 : vstar ∈ slackSet E w₀ :=
              mem_filter.mpr ⟨mem_univ _, he₀_slack vstar hvstar_e₀⟩
            have hmem1 : vstar ∈ slackSet E w₁ := heq.symm ▸ hmem0
            have hlt := (mem_filter.mp hmem1).2
            rw [hdeg_w1 vstar, if_pos hvstar_e₀] at hlt
            dsimp [δ] at hlt; linarith
        have hpot_lt : potential E w₁ < k := by
          rw [← hk]; unfold potential
          rw [hsupp_eq]
          have := Finset.card_lt_card hslack_ss
          omega
        rcases ih (potential E w₁) hpot_lt w₁ rfl hw₁ with ⟨w', hw', hs', hb'⟩
        exact ⟨w', hw', hsum_le.trans hs', hb'⟩
      · -- Every active edge meets at least one tight vertex!
        push Not at hfree
        have hmeet_tight : ∀ e ∈ suppSet E w₀, ∃ v ∈ e, degAt E w₀ v = 1 := by
          intro e he
          rcases hfree e he with ⟨v, hve, hvge⟩
          exact ⟨v, hve, le_antisymm (hw₀.2 v) hvge⟩
        by_cases hcard : (suppSet E w₀).card ≤ (tightSet E w₀).card
        · exact ⟨w₀, hw₀, le_rfl, hcard⟩
        · -- Case 3: linear dependence on tight vertices drops support or slack
          push Not at hcard
          let S := suppSet E w₀
          let K := tightSet E w₀
          have hlt_card : Fintype.card {v : V // v ∈ K} < Fintype.card {e : Finset V // e ∈ S} := by
            simpa [Fintype.card_coe] using hcard
          let T : ({e : Finset V // e ∈ S} → ℝ) →ₗ[ℝ] ({v : V // v ∈ K} → ℝ) :=
            { toFun := fun f v => ∑ e : {e : Finset V // e ∈ S}, if v.val ∈ e.val then f e else 0
              map_add' := fun f g => by
                ext v; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
              map_smul' := fun r f => by
                ext v; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring }
          rcases exists_nonzero_in_kernel_of_card_lt hlt_card T with ⟨c0, hc0_ne, hc0_ker⟩
          let cRaw : Finset V → ℝ := fun e => if h : e ∈ S then c0 ⟨e, h⟩ else 0
          let c : Finset V → ℝ := if 0 ≤ ∑ e ∈ S, cRaw e then cRaw else fun e => -cRaw e
          have hc_sum_nn : 0 ≤ ∑ e ∈ S, c e := by
            dsimp only [c]
            split_ifs with h
            · exact h
            · rw [Finset.sum_neg_distrib]; linarith
          have hc_ne : ∃ e ∈ S, c e ≠ 0 := by
            have : ∃ e : {e : Finset V // e ∈ S}, c0 e ≠ 0 := by
              by_contra hall; push Not at hall; exact hc0_ne (funext hall)
            rcases this with ⟨⟨e, he⟩, hne⟩
            refine ⟨e, he, ?_⟩
            dsimp only [c, cRaw]
            split_ifs <;> simp [he, hne]
          have hc_ker : ∀ v ∈ K, ∑ e ∈ S.filter (fun e => v ∈ e), c e = 0 := by
            intro v hv
            have hraw : ∑ e ∈ S.filter (fun e => v ∈ e), cRaw e = 0 := by
              have hTv : (T c0) ⟨v, hv⟩ = 0 := congrFun hc0_ker ⟨v, hv⟩
              dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk] at hTv
              have heq : ∑ e ∈ S.filter (fun e => v ∈ e), cRaw e =
                  ∑ e ∈ S, if v ∈ e then cRaw e else 0 := Finset.sum_filter _ _
              rw [heq]
              have heq2 : ∑ e ∈ S, (if v ∈ e then cRaw e else 0) =
                  ∑ e : {e : Finset V // e ∈ S}, if v ∈ e.val then c0 e else 0 := by
                rw [← Finset.sum_attach S]
                refine Finset.sum_congr rfl fun ⟨e, he⟩ _ => by
                  dsimp only [cRaw]; rw [dif_pos he]
              rw [heq2, hTv]
            dsimp only [c]
            split_ifs
            · exact hraw
            · rw [Finset.sum_neg_distrib, hraw, neg_zero]
          -- Show S_neg = {e ∈ S | c e < 0} is nonempty
          let S_neg : Finset (Finset V) := S.filter (fun e => c e < 0)
          have hS_neg_ne : S_neg.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            have hall_nn : ∀ e ∈ S, 0 ≤ c e := by
              intro e he
              by_contra hlt; push Not at hlt
              have : e ∈ S_neg := mem_filter.mpr ⟨he, hlt⟩
              rw [hempty] at this; exact absurd this (Finset.notMem_empty _)
            rcases hc_ne with ⟨e₁, he₁S, hc₁ne⟩
            have hc₁pos : 0 < c e₁ := lt_of_le_of_ne (hall_nn e₁ he₁S) hc₁ne.symm
            rcases hmeet_tight e₁ he₁S with ⟨v₁, hv₁e, hv₁eq⟩
            have hv₁K : v₁ ∈ K := mem_filter.mpr ⟨mem_univ _, hv₁eq⟩
            have hzero := hc_ker v₁ hv₁K
            have hge : c e₁ ≤ ∑ e ∈ S.filter (fun e => v₁ ∈ e), c e :=
              Finset.single_le_sum (fun e he => hall_nn e (mem_filter.mp he).1)
                (mem_filter.mpr ⟨he₁S, hv₁e⟩)
            linarith
          let dC : V → ℝ := fun v => ∑ e ∈ S.filter (fun e => v ∈ e), c e
          rcases Finset.exists_min_image S_neg (fun e => w₀ e / (-c e)) hS_neg_ne with
            ⟨estar, hestar_neg, hestar_min⟩
          have hestar_S : estar ∈ S := (mem_filter.mp hestar_neg).1
          have hc_estar : c estar < 0 := (mem_filter.mp hestar_neg).2
          have hw_estar : 0 < w₀ estar := (mem_filter.mp hestar_S).2
          let ε₁ : ℝ := w₀ estar / (-c estar)
          have hε₁_pos : 0 < ε₁ := div_pos hw_estar (by linarith)
          let S_posV : Finset V := (slackSet E w₀).filter (fun v => 0 < dC v)
          -- Pick step size ε and witness that either estar drops out of supp or vstar leaves slack
          have hex_step : ∃ ε : ℝ, 0 < ε ∧
              (∀ e ∈ S, 0 ≤ w₀ e + ε * c e) ∧
              (∀ v : V, degAt E w₀ v + ε * dC v ≤ 1) ∧
              ((w₀ estar + ε * c estar = 0) ∨
               (∃ vstar ∈ slackSet E w₀, degAt E w₀ vstar + ε * dC vstar = 1)) := by
            by_cases hposV : S_posV.Nonempty
            · rcases Finset.exists_min_image S_posV (fun v => (1 - degAt E w₀ v) / dC v) hposV with
                ⟨vstar, hvstar_posV, hvstar_min⟩
              have hvstar_sl : vstar ∈ slackSet E w₀ := (mem_filter.mp hvstar_posV).1
              have hdC_vstar : 0 < dC vstar := (mem_filter.mp hvstar_posV).2
              have hdeg_vstar : degAt E w₀ vstar < 1 := (mem_filter.mp hvstar_sl).2
              let ε₂ : ℝ := (1 - degAt E w₀ vstar) / dC vstar
              have hε₂_pos : 0 < ε₂ := div_pos (by linarith) hdC_vstar
              let ε : ℝ := min ε₁ ε₂
              refine ⟨ε, lt_min hε₁_pos hε₂_pos, ?_, ?_, ?_⟩
              · intro e he
                by_cases hce : c e < 0
                · have hle : ε ≤ w₀ e / (-c e) := (min_le_left ε₁ ε₂).trans
                    (hestar_min e (mem_filter.mpr ⟨he, hce⟩))
                  have hmul := (le_div_iff₀ (show 0 < -c e by linarith)).mp hle
                  linarith
                · have hnn : 0 ≤ c e := by linarith
                  have hw_nn : 0 ≤ w₀ e := hw₀.1 e (mem_filter.mp he).1
                  have hεnn : 0 ≤ ε := (lt_min hε₁_pos hε₂_pos).le
                  nlinarith
              · intro v
                by_cases hvK : degAt E w₀ v = 1
                · have h0 : dC v = 0 := hc_ker v (mem_filter.mpr ⟨mem_univ _, hvK⟩)
                  rw [hvK, h0, mul_zero, add_zero]
                · have hv_lt : degAt E w₀ v < 1 := lt_of_le_of_ne (hw₀.2 v) hvK
                  by_cases hdp : 0 < dC v
                  · have hle : ε ≤ (1 - degAt E w₀ v) / dC v := (min_le_right ε₁ ε₂).trans
                      (hvstar_min v (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv_lt⟩, hdp⟩))
                    have hmul := (le_div_iff₀ hdp).mp hle
                    linarith
                  · have hεnn : 0 ≤ ε := (lt_min hε₁_pos hε₂_pos).le
                    nlinarith
              · by_cases hmin : ε₁ ≤ ε₂
                · left
                  have hεeq : ε = ε₁ := min_eq_left hmin
                  rw [hεeq]; dsimp [ε₁]
                  have hne : c estar ≠ 0 := by linarith
                  field_simp [hne]; ring
                · right
                  have hεeq : ε = ε₂ := min_eq_right (le_of_not_ge hmin)
                  refine ⟨vstar, hvstar_sl, ?_⟩
                  rw [hεeq]; dsimp [ε₂]
                  field_simp [hdC_vstar.ne']; ring
            · rw [Finset.not_nonempty_iff_eq_empty] at hposV
              refine ⟨ε₁, hε₁_pos, ?_, ?_, Or.inl ?_⟩
              · intro e he
                by_cases hce : c e < 0
                · have hle : ε₁ ≤ w₀ e / (-c e) := hestar_min e (mem_filter.mpr ⟨he, hce⟩)
                  have hmul := (le_div_iff₀ (show 0 < -c e by linarith)).mp hle
                  linarith
                · have hnn : 0 ≤ c e := by linarith
                  have hw_nn : 0 ≤ w₀ e := hw₀.1 e (mem_filter.mp he).1
                  nlinarith
              · intro v
                by_cases hvK : degAt E w₀ v = 1
                · have h0 : dC v = 0 := hc_ker v (mem_filter.mpr ⟨mem_univ _, hvK⟩)
                  rw [hvK, h0, mul_zero, add_zero]
                · have hv_lt : degAt E w₀ v < 1 := lt_of_le_of_ne (hw₀.2 v) hvK
                  have hd_le : dC v ≤ 0 := by
                    by_contra hdp; push Not at hdp
                    have : v ∈ S_posV := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hv_lt⟩, hdp⟩
                    rw [hposV] at this; exact absurd this (Finset.notMem_empty _)
                  nlinarith
              · dsimp [ε₁]
                have hne : c estar ≠ 0 := by linarith
                field_simp [hne]; ring
          rcases hex_step with ⟨ε, hε_pos, hw1_nn, hdeg1_le, hdrop⟩
          let w₁ : Finset V → ℝ := fun e => if e ∈ S then w₀ e + ε * c e else 0
          have hdeg_w1 : ∀ v : V, degAt E w₁ v = degAt E w₀ v + ε * dC v := by
            intro v
            have h1 : degAt E w₁ v = ∑ e ∈ S.filter (fun e => v ∈ e), (w₀ e + ε * c e) := by
              unfold degAt
              have hsub : S.filter (fun e => v ∈ e) ⊆ E.filter (fun e => v ∈ e) := by
                intro e he; simp only [S, suppSet, mem_filter] at he ⊢
                exact ⟨he.1.1, he.2⟩
              refine (Finset.sum_subset hsub ?_).symm.trans ?_
              · intro e he hne
                have hnotS : e ∉ S := fun hS => hne (mem_filter.mpr ⟨hS, (mem_filter.mp he).2⟩)
                dsimp only [w₁]; exact if_neg hnotS
              · refine Finset.sum_congr rfl fun e he => ?_
                dsimp only [w₁]; exact if_pos (mem_filter.mp he).1
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← degAt_eq_sum_supp hw₀.1 v]
          have hw₁ : IsFracMatching E w₁ := by
            refine ⟨?_, ?_⟩
            · intro e _
              dsimp only [w₁]; split_ifs with h
              · exact hw1_nn e h
              · exact le_rfl
            · intro v; change degAt E w₁ v ≤ 1; rw [hdeg_w1 v]; exact hdeg1_le v
          have hsum_le : ∑ e ∈ E, w₀ e ≤ ∑ e ∈ E, w₁ e := by
            rw [sum_eq_sum_supp hw₀.1]
            have h1 : ∑ e ∈ E, w₁ e = ∑ e ∈ S, (w₀ e + ε * c e) := by
              have hsub : S ⊆ E := Finset.filter_subset _ _
              refine (Finset.sum_subset hsub ?_).symm.trans ?_
              · intro e _ hnotS; dsimp only [w₁]; exact if_neg hnotS
              · refine Finset.sum_congr rfl fun e he => ?_; dsimp only [w₁]; exact if_pos he
            rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
            change ∑ e ∈ S, w₀ e ≤ ∑ e ∈ S, w₀ e + ε * ∑ e ∈ S, c e
            nlinarith
          have hsupp_sub : suppSet E w₁ ⊆ S := by
            intro e he
            have hp : 0 < w₁ e := (mem_filter.mp he).2
            by_contra hnotS
            dsimp only [w₁] at hp; rw [if_neg hnotS] at hp; linarith
          have hslack_sub : slackSet E w₁ ⊆ slackSet E w₀ := by
            intro v hv
            have hlt1 : degAt E w₁ v < 1 := (mem_filter.mp hv).2
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            by_contra hge; push Not at hge
            have hvK : degAt E w₀ v = 1 := le_antisymm (hw₀.2 v) hge
            have h0 : dC v = 0 := hc_ker v (mem_filter.mpr ⟨mem_univ _, hvK⟩)
            rw [hdeg_w1 v, hvK, h0, mul_zero, add_zero] at hlt1
            linarith
          have hpot_lt : potential E w₁ < k := by
            rw [← hk]; unfold potential
            rcases hdrop with hzero | ⟨vstar, hvstar_sl, htight⟩
            · have hss : suppSet E w₁ ⊂ S :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hsupp_sub, fun heq => by
                  have hm : estar ∈ suppSet E w₁ := heq.symm ▸ hestar_S
                  have hp : 0 < w₁ estar := (mem_filter.mp hm).2
                  dsimp only [w₁] at hp; rw [if_pos hestar_S, hzero] at hp; linarith⟩
              have h1 := Finset.card_lt_card hss
              have h2 := Finset.card_le_card hslack_sub
              change (suppSet E w₁).card + (slackSet E w₁).card < S.card + (slackSet E w₀).card
              omega
            · have hss : slackSet E w₁ ⊂ slackSet E w₀ :=
                Finset.ssubset_iff_subset_ne.mpr ⟨hslack_sub, fun heq => by
                  have hm : vstar ∈ slackSet E w₁ := heq.symm ▸ hvstar_sl
                  have hlt : degAt E w₁ vstar < 1 := (mem_filter.mp hm).2
                  rw [hdeg_w1 vstar, htight] at hlt; linarith⟩
              have h1 := Finset.card_le_card hsupp_sub
              have h2 := Finset.card_lt_card hss
              change (suppSet E w₁).card + (slackSet E w₁).card < S.card + (slackSet E w₀).card
              omega
          rcases ih (potential E w₁) hpot_lt w₁ rfl hw₁ with ⟨w', hw', hs', hb'⟩
          exact ⟨w', hw', hsum_le.trans hs', hb'⟩
  exact aux (potential E w) w rfl hw

/-- **Füredi (1981) Local Neighborhood Lemma:**
At any basic fractional matching `w` with positive total weight on an `r`-uniform hypergraph
(`r ≥ 2`), there exists an active edge `e₀` whose closed neighborhood has fractional weight
at most `(r² - r + 1) / r`. -/
theorem furedi_exists_low_neighborhood_edge {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset V)) (hunif : ∀ e ∈ E, e.card = r)
    (w : Finset V → ℝ) (hw : IsFracMatching E w)
    (hbasic : (suppSet E w).card ≤ (tightSet E w).card)
    (hpos : 0 < ∑ e ∈ E, w e) :
    ∃ e₀ ∈ suppSet E w,
      ∑ f ∈ E.filter (fun f => ¬ Disjoint f e₀), w f ≤
        (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) := by
  let S := suppSet E w
  let K := tightSet E w
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [sum_eq_sum_supp hw.1] at hpos
    change 0 < ∑ e ∈ S, w e at hpos
    rw [hempty, Finset.sum_empty] at hpos; linarith
  have hsum_deg_eq : ∑ v : V, degAt E w v = (r : ℝ) * ∑ e ∈ S, w e := by
    have h1 : ∀ v : V, degAt E w v = ∑ e ∈ S, if v ∈ e then w e else 0 := fun v => by
      rw [degAt_eq_sum_supp hw.1 v, Finset.sum_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    calc ∑ e ∈ S, ∑ v : V, (if v ∈ e then w e else 0)
        = ∑ e ∈ S, (e.card : ℝ) * w e := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← Finset.sum_filter]
            have hf : (Finset.univ.filter (fun v : V => v ∈ e)) = e := by ext v; simp
            rw [hf, Finset.sum_const, nsmul_eq_mul]
      _ = ∑ e ∈ S, (r : ℝ) * w e :=
            Finset.sum_congr rfl fun e he => by rw [hunif e (mem_filter.mp he).1]
      _ = (r : ℝ) * ∑ e ∈ S, w e := (Finset.mul_sum _ _ _).symm
  have hW_ge_S : (S.card : ℝ) ≤ (r : ℝ) * ∑ e ∈ S, w e := by
    have h1 : (K.card : ℝ) ≤ ∑ v : V, degAt E w v := by
      calc (K.card : ℝ) = ∑ _v ∈ K, (1 : ℝ) := by simp
        _ = ∑ v ∈ K, degAt E w v := Finset.sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
        _ ≤ ∑ v : V, degAt E w v :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ K) fun v _ _ =>
              Finset.sum_nonneg fun e he => hw.1 e (mem_filter.mp he).1
    have h2 : (S.card : ℝ) ≤ (K.card : ℝ) := by exact_mod_cast hbasic
    linarith [hsum_deg_eq]
  -- Define closed neighborhood weight N(e)
  let N : Finset V → ℝ := fun e => ∑ f ∈ S.filter (fun f => ¬ Disjoint f e), w f
  have hN_bound : ∀ e ∈ S, N e + ((r : ℝ) - 1) * w e ≤ (r : ℝ) := by
    intro e heS
    have hsum_e : ∑ v ∈ e, degAt E w v ≤ (r : ℝ) := by
      calc ∑ v ∈ e, degAt E w v
          ≤ ∑ _v ∈ e, (1 : ℝ) := Finset.sum_le_sum fun v _ => hw.2 v
        _ = (e.card : ℝ) := by simp
        _ = (r : ℝ) := by rw [hunif e (mem_filter.mp heS).1]
    have hswap : ∑ v ∈ e, degAt E w v = ∑ f ∈ S, ((f ∩ e).card : ℝ) * w f := by
      have h1 : ∀ v : V, degAt E w v = ∑ f ∈ S, if v ∈ f then w f else 0 := fun v => by
        rw [degAt_eq_sum_supp hw.1 v, Finset.sum_filter]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.sum_filter]
      have hf : e.filter (fun v => v ∈ f) = f ∩ e := by
        ext v; simp [Finset.mem_inter, and_comm]
      rw [hf, Finset.sum_const, nsmul_eq_mul]
    have hlower : N e + ((r : ℝ) - 1) * w e ≤ ∑ f ∈ S, ((f ∩ e).card : ℝ) * w f := by
      have hN_rw : N e = ∑ f ∈ S, (if ¬ Disjoint f e then (1 : ℝ) else 0) * w f := by
        dsimp only [N]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
      have he_rw : ((r : ℝ) - 1) * w e =
          ∑ f ∈ S, (if f = e then (r : ℝ) - 1 else 0) * w f := by
        have h : ∑ f ∈ S, (if f = e then (r : ℝ) - 1 else 0) * w f =
            ∑ f ∈ S, if f = e then ((r : ℝ) - 1) * w f else 0 :=
          Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
        rw [h, Finset.sum_ite_eq' S e, if_pos heS]
      rw [hN_rw, he_rw, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun f hfS => ?_
      have hwf_nn : 0 ≤ w f := (mem_filter.mp hfS).2.le
      have hcoeff : (if ¬ Disjoint f e then (1 : ℝ) else 0) +
          (if f = e then (r : ℝ) - 1 else 0) ≤ ((f ∩ e).card : ℝ) := by
        by_cases hfe : f = e
        · subst hfe
          have hne_d : ¬ Disjoint f f := by
            intro hd
            have hcf : f = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro x hx; exact Finset.disjoint_left.mp hd hx hx
            have hc := hunif f (mem_filter.mp hfS).1
            rw [hcf, Finset.card_empty] at hc; omega
          rw [if_pos hne_d, if_pos rfl, Finset.inter_self, hunif f (mem_filter.mp hfS).1]
          linarith
        · rw [if_neg hfe, add_zero]
          by_cases hd : Disjoint f e
          · rw [if_neg (not_not.mpr hd)]; positivity
          · rw [if_pos hd]
            rw [Finset.not_disjoint_iff] at hd
            rcases hd with ⟨x, hxf, hxe⟩
            have h1 : 1 ≤ (f ∩ e).card := Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hxf, hxe⟩⟩
            exact_mod_cast h1
      nlinarith
    linarith [hsum_e, hswap, hlower]
  have hsum_N : ∑ e ∈ S, N e + ((r : ℝ) - 1) * ∑ e ∈ S, w e ≤ (r : ℝ) * (S.card : ℝ) := by
    calc ∑ e ∈ S, N e + ((r : ℝ) - 1) * ∑ e ∈ S, w e
        = ∑ e ∈ S, (N e + ((r : ℝ) - 1) * w e) := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ∑ _e ∈ S, (r : ℝ) := Finset.sum_le_sum hN_bound
      _ = (r : ℝ) * (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hcast_r : ((r * r - r + 1 : ℕ) : ℝ) = (r : ℝ) * (r : ℝ) - (r : ℝ) + 1 := by
    have hle : r ≤ r * r := by nlinarith
    rw [Nat.cast_add, Nat.cast_sub hle, Nat.cast_mul, Nat.cast_one]
  have havg_ineq : ∑ e ∈ S, (r : ℝ) * N e ≤ ((r * r - r + 1 : ℕ) : ℝ) * (S.card : ℝ) := by
    rw [← Finset.mul_sum, hcast_r]
    have hr1_nn : (0 : ℝ) ≤ (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    nlinarith [hsum_N, hW_ge_S]
  -- Pigeonhole on nonempty S
  have hex : ∃ e₀ ∈ S, (r : ℝ) * N e₀ ≤ ((r * r - r + 1 : ℕ) : ℝ) := by
    by_contra hall; push Not at hall
    have hgt : ((r * r - r + 1 : ℕ) : ℝ) * (S.card : ℝ) < ∑ e ∈ S, (r : ℝ) * N e := by
      calc ((r * r - r + 1 : ℕ) : ℝ) * (S.card : ℝ)
          = ∑ _e ∈ S, ((r * r - r + 1 : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ < ∑ e ∈ S, (r : ℝ) * N e := Finset.sum_lt_sum_of_nonempty hS_ne hall
    linarith
  rcases hex with ⟨e₀, he₀S, he₀_le⟩
  refine ⟨e₀, he₀S, ?_⟩
  have hEN_eq : ∑ f ∈ E.filter (fun f => ¬ Disjoint f e₀), w f = N e₀ := by
    dsimp only [N]
    refine (Finset.sum_subset ?_ ?_).symm
    · intro f hf; simp only [S, suppSet, mem_filter] at hf ⊢; exact ⟨hf.1.1, hf.2⟩
    · intro f hf hnf
      simp only [S, suppSet, mem_filter] at hf hnf
      have : ¬ (0 < w f) := fun hp => hnf ⟨⟨hf.1, hp⟩, hf.2⟩
      linarith [hw.1 f hf.1]
  rw [hEN_eq]
  exact (le_div_iff₀ hr_pos).mpr (by linarith)

/-- **Füredi's (1981) `r`-Uniform Fractional Matching Theorem (Pure-Kernel Lean 4.33.1):**
For every `r ≥ 2` and every fractional matching `w` on an `r`-uniform finite hypergraph `E`,
there exists an integral matching `M ⊆ E` satisfying
`∑ e ∈ E, w e ≤ ((r² - r + 1) / r) * |M|`. -/
theorem furedi_uniform_fracMatching_le {V : Type*} [Fintype V] [DecidableEq V]
    {r : ℕ} (hr : 2 ≤ r) (E : Finset (Finset V)) (hunif : ∀ e ∈ E, e.card = r)
    (w : Finset V → ℝ) (hw : IsFracMatching E w) :
    ∃ M : Finset (Finset V), M ⊆ E ∧ IsMatching M ∧
      ∑ e ∈ E, w e ≤ (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) * (M.card : ℝ) := by
  have aux : ∀ k : ℕ, ∀ F : Finset (Finset V), F.card = k →
      (∀ e ∈ F, e.card = r) → ∀ wf : Finset V → ℝ, IsFracMatching F wf →
      ∃ M : Finset (Finset V), M ⊆ F ∧ IsMatching M ∧
        ∑ e ∈ F, wf e ≤ (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) * (M.card : ℝ) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro F hFcard hFunif wf hwf
      by_cases hzero : ∑ e ∈ F, wf e ≤ 0
      · exact ⟨∅, Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _),
          by simpa using hzero⟩
      · push Not at hzero
        rcases exists_basic_fracMatching (by omega) F hFunif wf hwf with ⟨w', hw', hsum_le, hbasic⟩
        have hw'_pos : 0 < ∑ e ∈ F, w' e := lt_of_lt_of_le hzero hsum_le
        rcases furedi_exists_low_neighborhood_edge hr F hFunif w' hw' hbasic hw'_pos with
          ⟨e₀, he₀_supp, hnb_le⟩
        have he₀_F : e₀ ∈ F := (mem_filter.mp he₀_supp).1
        let F' : Finset (Finset V) := F.filter (fun f => Disjoint f e₀)
        have hnot_mem : e₀ ∉ F' := by
          intro h
          have hd := (mem_filter.mp h).2
          have hce : e₀ = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro x hx; exact Finset.disjoint_left.mp hd hx hx
          have hc := hFunif e₀ he₀_F
          rw [hce, Finset.card_empty] at hc; omega
        have hF'_lt : F'.card < k := by
          rw [← hFcard]
          exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset _ _, fun heq => hnot_mem (heq ▸ he₀_F)⟩)
        have hF'_unif : ∀ e ∈ F', e.card = r := fun e he => hFunif e (mem_filter.mp he).1
        have hw'_res : IsFracMatching F' w' :=
          ⟨fun e he => hw'.1 e (mem_filter.mp he).1,
           fun v => (Finset.sum_le_sum_of_subset_of_nonneg
             (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
             (fun e he _ => hw'.1 e (mem_filter.mp he).1)).trans (hw'.2 v)⟩
        rcases ih F'.card hF'_lt F' rfl hF'_unif w' hw'_res with ⟨M', hM'_sub, hM'_m, hM'_le⟩
        have he₀_notM : e₀ ∉ M' := fun h => hnot_mem (hM'_sub h)
        refine ⟨insert e₀ M', Finset.insert_subset he₀_F (hM'_sub.trans (Finset.filter_subset _ _)), ?_, ?_⟩
        · intro e₁ h1 e₂ h2 hne
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact (mem_filter.mp (hM'_sub h2')).2.symm
          · exact (mem_filter.mp (hM'_sub h1')).2
          · exact hM'_m e₁ h1' e₂ h2' hne
        · have hsplit : ∑ e ∈ F, w' e =
              ∑ e ∈ F', w' e + ∑ e ∈ F.filter (fun f => ¬ Disjoint f e₀), w' e := by
            have hdj : Disjoint F' (F.filter (fun f => ¬ Disjoint f e₀)) :=
              Finset.disjoint_left.mpr fun e h1 h2 =>
                (mem_filter.mp h2).2 (mem_filter.mp h1).2
            have hun : F' ∪ F.filter (fun f => ¬ Disjoint f e₀) = F := by
              ext e; simp only [F', mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left,
                fun h => by by_cases hd : Disjoint e e₀ <;> simp [h, hd]⟩
            rw [← Finset.sum_union hdj, hun]
          rw [Finset.card_insert_of_notMem he₀_notM]
          have hmul : (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) * (((M'.card + 1 : ℕ) : ℝ)) =
              (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) * (M'.card : ℝ) +
              (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) := by
            push_cast; ring
          rw [hmul]
          linarith [hsum_le, hsplit, hnb_le, hM'_le]
  exact aux E.card E rfl hunif w hw

/-- **Multiplicity-Aware Füredi Corollary:**
Any finite family `W` of `r`-element subsets of `V` (`r ≥ 2`) with maximum vertex degree `≤ D`
(`D ≥ 1`) contains a pairwise-disjoint subfamily `B ⊆ W` of size
`≥ (r / (r² - r + 1)) * (|W| / D)`. -/
theorem furedi_multiHypergraph_le {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (W : Finset α) (colSet : α → Finset V) {r D : ℕ} (hr : 2 ≤ r) (hD : 1 ≤ D)
    (hunif : ∀ w ∈ W, (colSet w).card = r)
    (hdeg : ∀ v : V, (W.filter (fun w => v ∈ colSet w)).card ≤ D) :
    ∃ B : Finset α, B ⊆ W ∧
      (∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ → Disjoint (colSet w₁) (colSet w₂)) ∧
      (W.card : ℝ) / (D : ℝ) ≤ (((r * r - r + 1 : ℕ) : ℝ) / (r : ℝ)) * (B.card : ℝ) := by
  let E : Finset (Finset V) := W.image colSet
  have hE_unif : ∀ e ∈ E, e.card = r := by
    intro e he; rcases mem_image.mp he with ⟨w, hw, rfl⟩; exact hunif w hw
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  let wf : Finset V → ℝ := fun e => ((W.filter (fun x => colSet x = e)).card : ℝ) / (D : ℝ)
  have hsum_eq : ∑ e ∈ E, wf e = (W.card : ℝ) / (D : ℝ) := by
    dsimp only [wf]
    have hpull : ∑ e ∈ E, ((W.filter (fun x => colSet x = e)).card : ℝ) / (D : ℝ) =
        (∑ e ∈ E, ((W.filter (fun x => colSet x = e)).card : ℝ)) / (D : ℝ) := by
      simp_rw [div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
    rw [hpull]
    congr 1
    have hdisj : (E : Set (Finset V)).PairwiseDisjoint (fun e => W.filter (fun x => colSet x = e)) := by
      intro e₁ _ e₂ _ hne; exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hun : E.biUnion (fun e => W.filter (fun x => colSet x = e)) = W := by
      ext x; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hx, _⟩ => hx, fun hx => ⟨colSet x, mem_image_of_mem _ hx, hx, rfl⟩⟩
    exact_mod_cast (by rw [← Finset.card_biUnion hdisj, hun] :
      ∑ e ∈ E, (W.filter (fun x => colSet x = e)).card = W.card)
  have hwf : IsFracMatching E wf := by
    refine ⟨fun e _ => by dsimp only [wf]; positivity, fun v => ?_⟩
    dsimp only [wf]
    have hpull : ∑ e ∈ E.filter (fun e => v ∈ e), ((W.filter (fun x => colSet x = e)).card : ℝ) / (D : ℝ) =
        (∑ e ∈ E.filter (fun e => v ∈ e), ((W.filter (fun x => colSet x = e)).card : ℝ)) / (D : ℝ) := by
      simp_rw [div_eq_mul_inv]; exact (Finset.sum_mul _ _ _).symm
    rw [hpull, div_le_one hD_pos]
    have hdisj : ((E.filter (fun e => v ∈ e)) : Set (Finset V)).PairwiseDisjoint
        (fun e => W.filter (fun x => colSet x = e)) := by
      intro e₁ _ e₂ _ hne; exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hsub : (E.filter (fun e => v ∈ e)).biUnion (fun e => W.filter (fun x => colSet x = e)) ⊆
        W.filter (fun x => v ∈ colSet x) := by
      intro x hx; rcases mem_biUnion.mp hx with ⟨e, he, hx'⟩
      exact mem_filter.mpr ⟨(mem_filter.mp hx').1,
        (mem_filter.mp hx').2.symm ▸ (mem_filter.mp he).2⟩
    have hc : ∑ e ∈ E.filter (fun e => v ∈ e), (W.filter (fun x => colSet x = e)).card ≤ D := by
      rw [← Finset.card_biUnion hdisj]
      exact (Finset.card_le_card hsub).trans (hdeg v)
    exact_mod_cast hc
  rcases furedi_uniform_fracMatching_le hr E hE_unif wf hwf with ⟨M, hM_sub, hM_m, hM_le⟩
  -- Pick one representative w ∈ W for each distinct color set e ∈ M
  have hex_rep : ∀ e : Finset V, e ∈ M → ∃ w ∈ W, colSet w = e :=
    fun e he => mem_image.mp (hM_sub he)
  have hB : ∃ B : Finset α, B ⊆ W ∧
      (∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ → Disjoint (colSet w₁) (colSet w₂)) ∧
      B.card = M.card := by
    let g : {e : Finset V // e ∈ M} → α := fun e => Classical.choose (hex_rep e.val e.property)
    have hg_W : ∀ e, g e ∈ W := fun e => (Classical.choose_spec (hex_rep e.val e.property)).1
    have hg_col : ∀ e, colSet (g e) = e.val := fun e => (Classical.choose_spec (hex_rep e.val e.property)).2
    have hg_inj : Function.Injective g := fun e₁ e₂ heq =>
      Subtype.ext (by rw [← hg_col e₁, ← hg_col e₂, heq])
    let B : Finset α := Finset.univ.image g
    refine ⟨B, ?_, ?_, ?_⟩
    · intro x hx; rcases mem_image.mp hx with ⟨e, _, rfl⟩; exact hg_W e
    · intro w₁ h1 w₂ h2 hne
      rcases mem_image.mp h1 with ⟨e₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨e₂, _, rfl⟩
      have he_ne : e₁.val ≠ e₂.val := fun h => hne (by rw [Subtype.ext h])
      rw [hg_col e₁, hg_col e₂]
      exact hM_m e₁.val e₁.property e₂.val e₂.property he_ne
    · rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe]
  rcases hB with ⟨B, hB_sub, hB_disj, hB_card⟩
  refine ⟨B, hB_sub, hB_disj, ?_⟩
  rw [← hsum_eq, hB_card]
  exact hM_le

/-! ### Section 2: Exact Füredi Tightness at `r = 3` (Fano Plane `PG(2, 2)`) -/

/-- The 7 lines of the Fano plane `PG(2, 2)` on `Fin 7`. -/
def fanoLines : Finset (Finset (Fin 7)) :=
  { {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6}, {4, 5, 0}, {5, 6, 1}, {6, 0, 2} }

/-- **Exact Tightness of Füredi (1981) at `r = 3`:**
On the Fano plane `PG(2, 2)`, the constant weight `1/3` is a valid fractional matching
of total weight `7/3`, while every integral matching has size at most `1`. -/
theorem fano_furedi_sharp :
    (∀ e ∈ fanoLines, e.card = 3) ∧
    IsFracMatching fanoLines (fun _ => (1 : ℝ) / 3) ∧
    ∑ _e ∈ fanoLines, ((1 : ℝ) / 3) = 7 / 3 ∧
    (∀ M : Finset (Finset (Fin 7)), M ⊆ fanoLines → IsMatching M → M.card ≤ 1) := by
  have hcard3 : ∀ e ∈ fanoLines, e.card = 3 := by decide +kernel
  have h7 : fanoLines.card = 7 := by decide +kernel
  have hdeg3 : ∀ v : Fin 7, (fanoLines.filter (fun e => v ∈ e)).card = 3 := by decide +kernel
  have hno_dj : ∀ e₁ ∈ fanoLines, ∀ e₂ ∈ fanoLines, e₁ ≠ e₂ → ¬ Disjoint e₁ e₂ := by decide +kernel
  refine ⟨hcard3, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ => by norm_num, fun v => ?_⟩
    rw [Finset.sum_const, nsmul_eq_mul, hdeg3 v]; norm_num
  · rw [Finset.sum_const, nsmul_eq_mul, h7]; norm_num
  · intro M hMsub hMm
    exact Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => by
      by_contra hne
      exact hno_dj e₁ (hMsub h1) e₂ (hMsub h2) hne (hMm e₁ h1 e₂ h2 hne)

/-! ### Section 3: Unconditional Zero-Exception `K_{a,b}` Master Theorems & Spotlights -/

/-- **Unconditional Füredi `K_{a,b}` Theorem (ALL `a ≥ 2, b ≥ 1, t ≥ 1`, Zero Citations):**
Every balanced `m`-coloring of `K_{mt+1}` with
`m ≥ (a² - a + 1)(b - 1) + C(a, 2) + 1` contains a rainbow `K_{a,b}`. -/
theorem hasRainbow_Kab_furedi_unconditional {n m t a b : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : (a * a - a + 1) * (b - 1) + a * (a - 1) / 2 + 1 ≤ m) :
    HasRainbow c (graphKab a b) := by
  refine hasRainbow_Kab_of_furedi_ratio c hn ha hb ht hm (fun A hA_card => ?_)
  let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
  -- Local vertex-degree bound ≤ a * t holds unconditionally for ANY a-set A!
  have hdeg : ∀ col : Fin m, (W_good.filter (fun w => col ∈ A.image (c.color w))).card ≤ a * t := by
    intro col
    have hsub : W_good.filter (fun w => col ∈ A.image (c.color w)) ⊆
        A.biUnion (fun x => Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col)) := by
      intro w hw
      have hmem := mem_filter.mp hw
      rcases mem_image.mp hmem.2 with ⟨x, hxA, hcol⟩
      have hwx : w ≠ x := fun h => (mem_sdiff.mp (mem_filter.mp hmem.1).1).2 (h ▸ hxA)
      exact mem_biUnion.mpr ⟨x, hxA, mem_filter.mpr ⟨mem_univ _, hwx, by rw [c.symm]; exact hcol⟩⟩
    calc (W_good.filter (fun w => col ∈ A.image (c.color w))).card
        ≤ (A.biUnion (fun x => Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ x ∈ A, (Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col)).card :=
            Finset.card_biUnion_le
      _ = ∑ _x ∈ A, t := Finset.sum_congr rfl fun x _ => c.deg_eq x col
      _ = a * t := by rw [Finset.sum_const, smul_eq_mul, hA_card]
  exact furedi_multiHypergraph_le W_good (fun w => A.image (c.color w)) ha (Nat.mul_pos (by omega) ht)
    (fun w hw => (mem_filter.mp hw).2) hdeg

/-- **Sharp `-1`-Color Unconditional Füredi `K_{a,b}` Theorem (ALL `a ≥ 3, b ≥ 1, t ≥ 1`):**
For every `a ≥ 3`, `b ≥ 1`, and `t ≥ 1`, every balanced `m`-coloring of `K_{mt+1}` with
`m ≥ (a² - a + 1)(b - 1) + C(a, 2)` contains a rainbow `K_{a,b}`. -/
theorem hasRainbow_Kab_furedi_sharp_ge3 {n m t a b : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ha : 3 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : (a * a - a + 1) * (b - 1) + a * (a - 1) / 2 ≤ m) :
    HasRainbow c (graphKab a b) := by
  have hca2_ge_a : a ≤ a * (a - 1) / 2 := by
    have h1 : 2 * a ≤ a * (a - 1) := by
      have := Nat.mul_le_mul_left a (show 2 ≤ a - 1 by omega); linarith
    have h2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
    omega
  by_cases hb1 : b = 1
  · -- Trivial rainbow star K_{a,1}: pick vertex 0 and one neighbor per color 0..a-1
    subst hb1
    have hma : a ≤ m := by omega
    have h0 : 0 < n := by omega
    let v0 : Fin n := ⟨0, h0⟩
    have hnbr : ∀ i : Fin a, ∃ w : Fin n, w ≠ v0 ∧ c.color v0 w = ⟨i.val, by omega⟩ := by
      intro i
      have : (Finset.univ.filter (fun w => w ≠ v0 ∧ c.color v0 w = ⟨i.val, by omega⟩)).card = t :=
        c.deg_eq v0 ⟨i.val, by omega⟩
      have hpos : 0 < (Finset.univ.filter (fun w => w ≠ v0 ∧ c.color v0 w = ⟨i.val, by omega⟩)).card := by
        omega
      rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
      exact ⟨w, (mem_filter.mp hw).2⟩
    let pick : Fin a → Fin n := fun i => Classical.choose (hnbr i)
    have hpick_ne : ∀ i, pick i ≠ v0 := fun i => (Classical.choose_spec (hnbr i)).1
    have hpick_col : ∀ i, c.color v0 (pick i) = ⟨i.val, by omega⟩ :=
      fun i => (Classical.choose_spec (hnbr i)).2
    have hpick_inj : Function.Injective pick := fun i j heq => by
      have hc : (⟨i.val, by omega⟩ : Fin m) = ⟨j.val, by omega⟩ := by
        rw [← hpick_col i, ← hpick_col j, heq]
      exact Fin.ext (by simpa using congrArg Fin.val hc)
    let fFun : Fin (a + 1) → Fin n := fun u => if h : u.val < a then pick ⟨u.val, h⟩ else v0
    have hf_inj : Function.Injective fFun := fun u v heq => by
      by_cases hu : u.val < a <;> by_cases hv : v.val < a
      · simp only [fFun, dif_pos hu, dif_pos hv] at heq
        exact Fin.ext (by simpa using congrArg Fin.val (hpick_inj heq))
      · exfalso; simp only [fFun, dif_pos hu, dif_neg hv] at heq
        exact hpick_ne ⟨u.val, hu⟩ heq
      · exfalso; simp only [fFun, dif_neg hu, dif_pos hv] at heq
        exact hpick_ne ⟨v.val, hv⟩ heq.symm
      · exact Fin.ext (by have := u.isLt; have := v.isLt; omega)
    refine ⟨⟨fFun, hf_inj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
    have hnorm : ∀ u v : Fin (a + 1), (graphKab a 1).Adj u v →
        ∃ x w : Fin (a + 1), x.val < a ∧ ¬ w.val < a ∧ s(u, v) = s(x, w) := fun u v huv => by
      change (u.val < a) ≠ (v.val < a) at huv
      by_cases hu : u.val < a
      · exact ⟨u, v, hu, fun hv => huv (by simp [hu, hv]), rfl⟩
      · exact ⟨v, u, by by_contra hv; exact huv (by simp [hu, hv]), hu, Sym2.eq_swap⟩
    rcases hnorm u₁ v₁ h1 with ⟨x₁, w₁, hx1, hw1, hs1⟩
    rcases hnorm u₂ v₂ h2 with ⟨x₂, w₂, hx2, hw2, hs2⟩
    rw [hs1, hs2]
    have hcol_of : ∀ x w : Fin (a + 1), ∀ (hx : x.val < a), ¬ w.val < a →
        c.color (fFun x) (fFun w) = ⟨x.val, lt_of_lt_of_le hx hma⟩ := fun x w hx hw => by
      simp only [fFun, dif_pos hx, dif_neg hw]; rw [c.symm]; exact hpick_col ⟨x.val, hx⟩
    have h1' : c.color (fFun u₁) (fFun v₁) = c.color (fFun x₁) (fFun w₁) := by
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have h2' : c.color (fFun u₂) (fFun v₂) = c.color (fFun x₂) (fFun w₂) := by
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have hceq : c.color (fFun x₁) (fFun w₁) = c.color (fFun x₂) (fFun w₂) := by
      rw [← h1', ← h2']; exact hc
    rw [hcol_of x₁ w₁ hx1 hw1, hcol_of x₂ w₂ hx2 hw2] at hceq
    have hx_eq : x₁ = x₂ := Fin.ext (by simpa using congrArg Fin.val hceq)
    have hw_eq : w₁ = w₂ := Fin.ext (by have := w₁.isLt; have := w₂.isLt; omega)
    exact Sym2.eq_iff.mpr (Or.inl ⟨hx_eq, hw_eq⟩)
  · -- Case b ≥ 2: keep the strict `+1` from `exists_good_aset_color_hypergraph`!
    have hca2_pos : a * (a - 1) / 2 + 1 ≤ m := by
      have h1 : 1 ≤ a * a - a + 1 := by omega
      have h2 : 1 ≤ b - 1 := by omega
      nlinarith
    rcases exists_good_aset_color_hypergraph c hn (by omega) ht hca2_pos with
      ⟨A, hA_card, hW_lb, _⟩
    let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
    have hW_strict : (m - a * (a - 1) / 2) * t + 1 ≤ W_good.card := by
      have h1 : (m - a * (a - 1) / 2) * t + 1 ≤
          (m - a * (a - 1) / 2) * t + 1 + a * (a - 1) / 2 - a := by omega
      exact h1.trans hW_lb
    have hdeg : ∀ col : Fin m, (W_good.filter (fun w => col ∈ A.image (c.color w))).card ≤ a * t := by
      intro col
      have hsub : W_good.filter (fun w => col ∈ A.image (c.color w)) ⊆
          A.biUnion (fun x => Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col)) := by
        intro w hw
        have hmem := mem_filter.mp hw
        rcases mem_image.mp hmem.2 with ⟨x, hxA, hcol⟩
        have hwx : w ≠ x := fun h => (mem_sdiff.mp (mem_filter.mp hmem.1).1).2 (h ▸ hxA)
        exact mem_biUnion.mpr ⟨x, hxA, mem_filter.mpr ⟨mem_univ _, hwx, by rw [c.symm]; exact hcol⟩⟩
      calc (W_good.filter (fun w => col ∈ A.image (c.color w))).card
          ≤ (A.biUnion (fun x => Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col))).card :=
              Finset.card_le_card hsub
        _ ≤ ∑ x ∈ A, (Finset.univ.filter (fun w => w ≠ x ∧ c.color x w = col)).card :=
              Finset.card_biUnion_le
        _ = ∑ _x ∈ A, t := Finset.sum_congr rfl fun x _ => c.deg_eq x col
        _ = a * t := by rw [Finset.sum_const, smul_eq_mul, hA_card]
    rcases furedi_multiHypergraph_le W_good (fun w => A.image (c.color w)) (by omega)
      (Nat.mul_pos (by omega) ht) (fun w hw => (mem_filter.mp hw).2) hdeg with
      ⟨B, hB_sub, hB_disj, hB_frac⟩
    have hB_gt : ((b - 1 : ℕ) : ℝ) < (B.card : ℝ) := by
      have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
      have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
      have hcoeff_pos : (0 : ℝ) < ((a * a - a + 1 : ℕ) : ℝ) := by
        have : 0 < a * a - a + 1 := by omega
        exact_mod_cast this
      have hρ_pos : (0 : ℝ) < ((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ) := div_pos hcoeff_pos ha_pos
      have hnat : (a * a - a + 1) * (b - 1) ≤ m - a * (a - 1) / 2 := by omega
      have h1 : ((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ) * ((b - 1 : ℕ) : ℝ) <
          (W_good.card : ℝ) / ((a * t : ℕ) : ℝ) := by
        rw [Nat.cast_mul, lt_div_iff₀ (mul_pos ha_pos ht_pos)]
        have hstep : ((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ) * ((b - 1 : ℕ) : ℝ) * ((a : ℝ) * (t : ℝ)) =
            (((a * a - a + 1) * (b - 1) * t : ℕ) : ℝ) := by push_cast; field_simp [ha_pos.ne']
        rw [hstep]
        have hstrict : (a * a - a + 1) * (b - 1) * t < W_good.card := by
          have := Nat.mul_le_mul_right t hnat; omega
        exact_mod_cast hstrict
      exact (mul_lt_mul_iff_right₀ hρ_pos).mp (lt_of_lt_of_le h1 hB_frac)
    have hB_card_ge : b ≤ B.card := by
      have : b - 1 < B.card := by exact_mod_cast hB_gt
      omega
    rcases Finset.exists_subset_card_eq hB_card_ge with ⟨B', hB'_sub, hB'_card⟩
    have hAB_disj : Disjoint A B' := Finset.disjoint_left.mpr fun x hxA hxB =>
      (mem_sdiff.mp (mem_filter.mp (hB_sub (hB'_sub hxB))).1).2 hxA
    let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA_card])).symm
    let eB : Fin b ≃ B' := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hB'_card])).symm
    let fFun : Fin (a + b) → Fin n := fun u =>
      if h : u.val < a then (eA ⟨u.val, h⟩).val else (eB ⟨u.val - a, by have := u.isLt; omega⟩).val
    have hf_inj : Function.Injective fFun := fun u v heq => by
      by_cases hu : u.val < a <;> by_cases hv : v.val < a
      · simp only [fFun, dif_pos hu, dif_pos hv] at heq
        have := congrArg Fin.val (eA.injective (Subtype.ext heq)); exact Fin.ext (by simpa using this)
      · exfalso; simp only [fFun, dif_pos hu, dif_neg hv] at heq
        exact Finset.disjoint_left.mp hAB_disj (eA _).property (heq ▸ (eB _).property)
      · exfalso; simp only [fFun, dif_neg hu, dif_pos hv] at heq
        exact Finset.disjoint_left.mp hAB_disj (eA _).property (heq.symm ▸ (eB _).property)
      · simp only [fFun, dif_neg hu, dif_neg hv] at heq
        have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this; exact Fin.ext (by omega)
    refine ⟨⟨fFun, hf_inj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
    have hnorm : ∀ u v : Fin (a + b), (graphKab a b).Adj u v →
        ∃ (x w : Fin (a + b)), x.val < a ∧ ¬ w.val < a ∧ s(u, v) = s(x, w) := fun u v huv => by
      change (u.val < a) ≠ (v.val < a) at huv
      by_cases hu : u.val < a
      · exact ⟨u, v, hu, fun hv => huv (by simp [hu, hv]), rfl⟩
      · exact ⟨v, u, by by_contra hv; exact huv (by simp [hu, hv]), hu, Sym2.eq_swap⟩
    rcases hnorm u₁ v₁ h1 with ⟨x₁, w₁, hx1, hw1, hs1⟩
    rcases hnorm u₂ v₂ h2 with ⟨x₂, w₂, hx2, hw2, hs2⟩
    rw [hs1, hs2]
    have hc' : c.color (fFun x₁) (fFun w₁) = c.color (fFun x₂) (fFun w₂) := by
      have h1' : c.color (fFun u₁) (fFun v₁) = c.color (fFun x₁) (fFun w₁) := by
        rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
      have h2' : c.color (fFun u₂) (fFun v₂) = c.color (fFun x₂) (fFun w₂) := by
        rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [rfl; exact c.symm _ _]
      rw [← h1', ← h2']; exact hc
    have hfx1 : fFun x₁ ∈ A := by simp only [fFun, dif_pos hx1]; exact (eA _).property
    have hfx2 : fFun x₂ ∈ A := by simp only [fFun, dif_pos hx2]; exact (eA _).property
    have hfw1 : fFun w₁ ∈ B' := by simp only [fFun, dif_neg hw1]; exact (eB _).property
    have hfw2 : fFun w₂ ∈ B' := by simp only [fFun, dif_neg hw2]; exact (eB _).property
    have hw_eq : fFun w₁ = fFun w₂ := by
      by_contra hne
      have hdisj := hB_disj (fFun w₁) (hB'_sub hfw1) (fFun w₂) (hB'_sub hfw2) hne
      exact Finset.disjoint_left.mp hdisj
        (mem_image.mpr ⟨fFun x₁, hfx1, by rw [c.symm]⟩)
        (mem_image.mpr ⟨fFun x₂, hfx2, by rw [c.symm, ← hc']⟩)
    have hx_eq : fFun x₁ = fFun x₂ := by
      have hcard_im := (mem_filter.mp (hB_sub (hB'_sub hfw1))).2
      have hinj : Set.InjOn (c.color (fFun w₁)) (A : Set (Fin n)) :=
        Finset.injOn_of_card_image_eq (hcard_im.trans hA_card.symm)
      exact hinj hfx1 hfx2 (by rw [c.symm, hc', hw_eq, c.symm])
    exact Sym2.eq_iff.mpr (Or.inl ⟨hf_inj hx_eq, hf_inj hw_eq⟩)

/-! #### `FormalConjectures` Bridges & Concrete Zero-Exception Spotlights -/

theorem fc_hasRainbow_Kab_furedi_unconditional {n m t a b : ℕ}
    (hn : n = m * t + 1) (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : (a * a - a + 1) * (b - 1) + a * (a - 1) / 2 + 1 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graphKab a b).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C :=
  (EndToEnd.hasRainbow_iff_fc_copy (by omega) hn C hbal (graphKab a b)).mp
    (hasRainbow_Kab_furedi_unconditional
      (EndToEnd.balancedColoringOfFC (by omega) hn C hbal) hn ha hb ht hm)

theorem fc_hasRainbow_Kab_furedi_sharp_ge3 {n m t a b : ℕ}
    (hn : n = m * t + 1) (ha : 3 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : (a * a - a + 1) * (b - 1) + a * (a - 1) / 2 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graphKab a b).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by
    have hca : 2 * a ≤ a * (a - 1) := by
      have := Nat.mul_le_mul_left a (show 2 ≤ a - 1 by omega); linarith
    have hdiv : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
    omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal (graphKab a b)).mp
    (hasRainbow_Kab_furedi_sharp_ge3
      (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn ha hb ht hm)

theorem hasRainbow_K2r_3r_minus_1_all_t {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 3 * r - 1 ≤ m) :
    HasRainbow c (graphKab 2 r) :=
  hasRainbow_Kab_furedi_unconditional c hn (by omega) hr ht (by omega)

theorem hasRainbow_K3r_7r_minus_4 {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 7 * r - 4 ≤ m) :
    HasRainbow c (graphKab 3 r) :=
  hasRainbow_Kab_furedi_sharp_ge3 c hn (by omega) hr ht (by omega)

theorem fc_hasRainbow_K3r_7r_minus_4 {n m t r : ℕ}
    (hn : n = m * t + 1) (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 7 * r - 4 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graphKab 3 r).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C :=
  fc_hasRainbow_Kab_furedi_sharp_ge3 hn (by omega) hr ht (by omega) C hbal

theorem hasRainbow_K33_ge17 {n m t : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t) (hm : 17 ≤ m) :
    HasRainbow c (graphKab 3 3) :=
  hasRainbow_K3r_7r_minus_4 c hn (by omega) ht (by omega)

theorem hasRainbow_K34_ge24 {n m t : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t) (hm : 24 ≤ m) :
    HasRainbow c (graphKab 3 4) :=
  hasRainbow_K3r_7r_minus_4 c hn (by omega) ht (by omega)

theorem fc_hasRainbow_K34_ge24 {n m t : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (hm : 24 ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graphKab 3 4).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C :=
  fc_hasRainbow_K3r_7r_minus_4 hn (by omega) ht (by omega) C hbal

theorem hasRainbow_K4r_13r_minus_7 {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 13 * r - 7 ≤ m) :
    HasRainbow c (graphKab 4 r) :=
  hasRainbow_Kab_furedi_sharp_ge3 c hn (by omega) hr ht (by omega)

theorem hasRainbow_K44_ge45 {n m t : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t) (hm : 45 ≤ m) :
    HasRainbow c (graphKab 4 4) :=
  hasRainbow_K4r_13r_minus_7 c hn (by omega) ht (by omega)

theorem hasRainbow_K5r_21r_minus_11 {n m t r : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 1 ≤ r) (ht : 1 ≤ t) (hm : 21 * r - 11 ≤ m) :
    HasRainbow c (graphKab 5 r) :=
  hasRainbow_Kab_furedi_sharp_ge3 c hn (by omega) hr ht (by omega)

theorem hasRainbow_K55_ge94 {n m t : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t) (hm : 94 ≤ m) :
    HasRainbow c (graphKab 5 5) :=
  hasRainbow_K5r_21r_minus_11 c hn (by omega) ht (by omega)

end Erdos811.FurediHypergraphMatching
