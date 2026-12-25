import Erdos811.Core
import Erdos811.Negative
import Erdos811.TheoryOf811
import Erdos811.SlackEndToEnd
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Projective Bipartite Counterexamples & Bounds for Erdős Problem #811 (Pure-Kernel Lean 4.33.1)

Wave 5b standalone pure-kernel `Erdos811` module.
Zero `sorry`, zero `native_decide`, zero `admit`, zero `maxHeartbeats`, zero custom axioms.

## Main Results
1. **General Slack Quotient-Lexicographic Amplification (`K_{a,b}`):**
   - `exists_arbitrarily_large_no_Kab`: any base balanced `m`-coloring avoiding both `K_{a,b}`
     and `K_{a,b}/e` yields arbitrarily large balanced `m`-colorings avoiding `K_{a,b}`.
   - `fc_exists_arbitrarily_large_no_Kab`: `FormalConjectures` `TopEdgeLabeling` bridge.
2. **Unified `F_q^D / H` Projection-Fiber Master `K_{2,b}` Theorem (Coordinate-Free!):**
   - `neg_one_mem_of_even_card`: even-order subgroups of `Fˣ` (odd `|F|`) contain `-1`.
   - `exists_fqd_mod_H_no_K2b`: exact fiber decomposition `(s; q^M)` over ANY finite field `F`
     of odd order, `D ≥ 2`, even-order `H ≤ Fˣ`, giving sharp matching bounds
     `ν ≤ ⌊s/2⌋ + M⌊q/2⌋` and `ν_c ≤ ⌊(s-1)/2⌋ + M⌊q/2⌋`.
   - `not_hasBalancedRainbowProperty_K2_of_fqd_mod_H`: prime-power zero-slack disproof.
   - `not_hasBalancedRainbowProperty_K2_q_add_1`: positive-density infinite family `K_{2, q+1}`
     (`m = 2q + 2`) for ALL odd prime powers `q ≡ 1 (mod 4)` (`D = 2, s = 2`, 3-line corollary!).
   - Concrete spotlights: `K_{2,10}`, `K_{2,14}`, `K_{2,18}`, `K_{2,20}`, `K_{2,21}`,
     plus `fc_not_hasBalancedRainbowProperty_K2_q_add_1`.
   - `fqd_mod_H_linear_slack_K2b`: linear slack lower bounds `m_0(K_{2,b}) ≥ (2q/(q-1))b - O(1)`.
3. **`F_2^d` Linear Slack Theorem for `K_{3, 2^{d-2}+1}` (ALL `d ≥ 4`):**
   - `f2d_no_K3_linear_slack`, `f2d_linear_slack_K3b` (`m_0 ≥ 4b - 4`),
     plus `f2d_linear_slack_K3_9` (`m_0 ≥ 32`) and `f2d_linear_slack_K3_17` (`m_0 ≥ 64`).
4. **Fractional-Matching / Füredi `K_{a,b}` Upper-Bound Reduction (Zero Custom Axioms):**
   - `exists_good_aset_color_hypergraph`: unconditional monochromatic-cherry averaging producing
     an `a`-set `A` with `|W_good| ≥ (m - C(a,2))t + 1 + C(a,2) - a` and max color degree `≤ at`.
   - `hasRainbow_Kab_of_fracMatching_bound` & `hasRainbow_Kab_of_furedi_ratio`
     (`m ≥ (a² - a + 1)(b - 1) + C(a,2) + 1`, zero exceptions `t ≥ 1`).
-/

namespace Erdos811.ProjectiveBipartite

open Finset SimpleGraph Erdos811 Erdos811.TheoryOf811 Erdos811.EndToEnd

/-! ### Section 0: Shared Helpers -/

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

/-! ### Section 1: General Slack Quotient-Lexicographic Amplification for `K_{a,b}` -/

/-- Any balanced `m`-coloring of `K_{mt+1}` (`m ≥ 1, t ≥ 1`) avoiding both `K_{a,b}` and `K_{a,b}/e`
yields arbitrarily large balanced `m`-colorings avoiding `K_{a,b}` (proving `m_0(K_{a,b}) ≥ m + 1`). -/
theorem exists_arbitrarily_large_no_Kab {a b m t : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (c₀ : BalancedColoring (m * t + 1) m t)
    (hnoH : ¬ HasRainbow c₀ (graphKab a b))
    (hnoC : ¬ HasRainbow c₀ (graphKabContract a b)) :
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t', ¬ HasRainbow c (graphKab a b) := by
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t',
        ¬ HasRainbow c (graphKab a b) ∧ ¬ HasRainbow c (graphKabContract a b) := by
    intro s
    induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hC'⟩
      have hn1 : 0 < m * t' + 1 := by omega
      have hn2 : 0 < m * t + 1 := by omega
      let cNext := c'.lexProd c₀ hn1 hn2
      have hpair := noRainbow_lexProd_graphKab ha hb c' c₀ hn1 hn2 hH' hC' hnoH hnoC
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      have hcast : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          ¬ HasRainbow c (graphKab a b) → ¬ HasRainbow c (graphKabContract a b) →
          ¬ HasRainbow (hn ▸ c) (graphKab a b) ∧ ¬ HasRainbow (hn ▸ c) (graphKabContract a b) := by
        intro n n' hn t'' c h1 h2; subst hn; exact ⟨h1, h2⟩
      refine ⟨(m * t + 1) * t' + t, ?_, hord ▸ cNext, hcast _ _ hord _ cNext hpair.1 hpair.2⟩
      have hmt : 1 ≤ m * t := Nat.mul_pos hm ht
      nlinarith
  intro t₀
  rcases hpow t₀ with ⟨t', ht', c', hH', _⟩
  exact ⟨t', by omega, c', hH'⟩

/-- `FormalConjectures` `TopEdgeLabeling` bridge for `exists_arbitrarily_large_no_Kab`. -/
theorem fc_exists_arbitrarily_large_no_Kab {a b m t : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 1 ≤ m) (ht : 1 ≤ t)
    (c₀ : BalancedColoring (m * t + 1) m t)
    (hnoH : ¬ HasRainbow c₀ (graphKab a b))
    (hnoC : ¬ HasRainbow c₀ (graphKabContract a b)) :
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ C : TopEdgeLabeling (Fin (m * t' + 1)) (Fin m),
        FCIsBalanced C ∧ ¬ ∃ f : (graphKab a b).Copy ⊤, FCIsRainbow f.toHom C := by
  intro t₀
  rcases exists_arbitrarily_large_no_Kab ha hb hm ht c₀ hnoH hnoC t₀ with ⟨t', ht', c, hno⟩
  refine ⟨t', ht', fcLabelingOfBalanced c,
    fcIsBalanced_of_balancedColoring c (by omega) rfl, ?_⟩
  intro hfc
  rcases hfc with ⟨cp, hcp⟩
  apply hno
  refine ⟨⟨cp, cp.injective⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_⟩
  have heq : EdgeLabeling.pullback (fcLabelingOfBalanced c) cp.toHom ⟨s(u₁, v₁), h1⟩ =
      EdgeLabeling.pullback (fcLabelingOfBalanced c) cp.toHom ⟨s(u₂, v₂), h2⟩ := by
    rw [EdgeLabeling.pullback_apply, EdgeLabeling.pullback_apply]
    have h1' : fcLabelingOfBalanced c (cp.toHom.mapEdgeSet ⟨s(u₁, v₁), h1⟩) = c.color (cp u₁) (cp v₁) :=
      fcLabelingOfBalanced_get c (cp.injective.ne ((graphKab a b).ne_of_adj h1))
    have h2' : fcLabelingOfBalanced c (cp.toHom.mapEdgeSet ⟨s(u₂, v₂), h2⟩) = c.color (cp u₂) (cp v₂) :=
      fcLabelingOfBalanced_get c (cp.injective.ne ((graphKab a b).ne_of_adj h2))
    rw [h1', h2']
    exact hc
  exact congrArg Subtype.val (hcp heq)

/-! ### Section 2: Unified `F_q^D / H` Projection-Fiber Master `K_{2,b}` Theorem -/

/-- In a finite field of odd order, every even-order subgroup of `Fˣ` contains `-1`. -/
theorem neg_one_mem_of_even_card {F : Type*} [Field F] [Fintype F]
    (_hodd : Odd (Fintype.card F)) (H : Subgroup Fˣ) [Fintype H] (heven : Even (Fintype.card H)) :
    (-1 : Fˣ) ∈ H := by
  have hdvd : 2 ∣ Fintype.card H := even_iff_two_dvd.mp heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases exists_prime_orderOf_dvd_card 2 hdvd with ⟨x, hx⟩
  have hsq : (x.val : F) ^ 2 = 1 := by
    have h1 : x ^ 2 = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
    have h2 : (x.val : Fˣ) ^ 2 = 1 := by
      have := congrArg Subtype.val h1; simpa using this
    have h3 : ((x.val ^ 2 : Fˣ) : F) = ((1 : Fˣ) : F) := congrArg Units.val h2
    simpa using h3
  have hne1 : (x.val : F) ≠ 1 := by
    intro h1
    have hux : x = 1 := Subtype.ext (Units.ext h1)
    rw [hux, orderOf_one] at hx
    omega
  have hneg : (x.val : F) = -1 := by
    have hfac : ((x.val : F) - 1) * ((x.val : F) + 1) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with h | h
    · exact (hne1 (sub_eq_zero.mp h)).elim
    · linear_combination h
  have hxeq : x.val = (-1 : Fˣ) := Units.ext (by simpa using hneg)
  rw [← hxeq]
  exact x.property

/-- Helper: `H`-orbit equivalence relation on nonzero vectors of an `F`-module `M`. -/
private def hOrbitSetoid (F M : Type*) [Field F] [AddCommGroup M] [Module F M]
    (H : Subgroup Fˣ) : Setoid {w : M // w ≠ 0} where
  r a b := ∃ h : H, (h.val : F) • a.val = b.val
  iseqv := {
    refl := fun a => ⟨1, by simp⟩
    symm := fun {a b} ⟨h, hh⟩ => ⟨h⁻¹, by
      calc (((h⁻¹ : H).val : F) • b.val)
          = ((h.val⁻¹ : Fˣ) : F) • ((h.val : F) • a.val) := by rw [hh]; rfl
        _ = (((h.val⁻¹ : Fˣ) : F) * (h.val : F)) • a.val := by rw [smul_smul]
        _ = (1 : F) • a.val := by simp
        _ = a.val := one_smul F _⟩
    trans := fun {a b c} ⟨h1, h1e⟩ ⟨h2, h2e⟩ => ⟨h2 * h1, by
      calc (((h2 * h1 : H).val : F) • a.val)
          = ((h2.val : F) * (h1.val : F)) • a.val := by rfl
        _ = (h2.val : F) • ((h1.val : F) • a.val) := (smul_smul _ _ _).symm
        _ = (h2.val : F) • b.val := by rw [h1e]
        _ = c.val := h2e⟩
  }

/-- Every `H`-orbit on `{w : M // w ≠ 0}` has exact cardinality `|H|`,
hence the orbit quotient has exact cardinality `(|M| - 1) / |H|`. -/
private lemma card_hOrbit_quotient {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    [Fintype F] [Fintype M] [DecidableEq M]
    (H : Subgroup Fˣ) [Fintype H] [DecidableRel (hOrbitSetoid F M H).r] :
    Fintype.card (Quotient (hOrbitSetoid F M H)) * Fintype.card H = Fintype.card M - 1 := by
  classical
  let Q := Quotient (hOrbitSetoid F M H)
  let mk : {w : M // w ≠ 0} → Q := Quotient.mk (hOrbitSetoid F M H)
  have hfib : ∀ q : Q, (Finset.univ.filter (fun w : {w : M // w ≠ 0} => mk w = q)).card =
      Fintype.card H := by
    intro q
    induction q using Quotient.inductionOn with
    | h w₀ =>
      have hcard_H : (Finset.univ : Finset H).card = Fintype.card H := Finset.card_univ
      rw [← hcard_H]
      refine Finset.card_bij
        (fun w hw => (Quotient.exact (show mk w₀ = mk w from (mem_filter.mp hw).2.symm)).choose)
        (fun _ _ => mem_univ _) ?_ ?_
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Quotient.exact (show mk w₀ = mk w₁ from (mem_filter.mp hw₁).2.symm)).choose_spec
        have h2 := (Quotient.exact (show mk w₀ = mk w₂ from (mem_filter.mp hw₂).2.symm)).choose_spec
        exact Subtype.ext (by rw [← h1, heq, h2])
      · intro h _
        let wh : {w : M // w ≠ 0} := ⟨(h.val : F) • w₀.val, by
          intro hz
          have hu : (h.val : F) ≠ 0 := Units.ne_zero h.val
          exact w₀.property ((smul_eq_zero.mp hz).resolve_left hu)⟩
        have hmem : wh ∈ Finset.univ.filter (fun w : {w : M // w ≠ 0} => mk w = mk w₀) := by
          refine mem_filter.mpr ⟨mem_univ _, Quotient.sound ⟨h⁻¹, ?_⟩⟩
          change ((h.val⁻¹ : Fˣ) : F) • ((h.val : F) • w₀.val) = w₀.val
          rw [smul_smul]; simp
        refine ⟨wh, hmem, ?_⟩
        have hs := (Quotient.exact (show mk w₀ = mk wh from (mem_filter.mp hmem).2.symm)).choose_spec
        set h' := (Quotient.exact (show mk w₀ = mk wh from (mem_filter.mp hmem).2.symm)).choose
        have heq_s : ((h'.val : F) - (h.val : F)) • w₀.val = 0 := by
          rw [sub_smul, sub_eq_zero]; exact hs
        have hfeq : (h'.val : F) = (h.val : F) :=
          sub_eq_zero.mp ((smul_eq_zero.mp heq_s).resolve_right w₀.property)
        exact Subtype.ext (Units.ext hfeq)
  have hsum := card_eq_sum_fiber (Finset.univ : Finset {w : M // w ≠ 0}) (Finset.univ : Finset Q)
    mk (fun _ _ => mem_univ _)
  rw [Finset.sum_congr rfl (fun q _ => hfib q), Finset.sum_const, smul_eq_mul,
    Finset.card_univ, Finset.card_univ] at hsum
  have hcard_nz : Fintype.card {w : M // w ≠ 0} = Fintype.card M - 1 := by
    have := Fintype.card_subtype_compl (fun w : M => w = 0)
    simpa only [Fintype.card_unique] using this
  rw [hcard_nz] at hsum
  exact hsum.symm

/-- **Coordinate-Free `F_q^D / H` Projection-Fiber Master `K_{2,b}` Theorem**:
For ANY finite field `F` of odd order `q`, `D ≥ 2`, and even-order subgroup `H ≤ Fˣ`
of size `t = |H|` and index `s = (q - 1) / t`, coloring `F^D` by `c(u, v) = H · (u - v)`
gives a balanced `m`-coloring of `K_{mt+1}` (`m = s * (q^D - 1)/(q - 1)`) satisfying:
- `¬ HasRainbow c₀ (graphKab 2 b)` for every `b > ⌊s/2⌋ + M⌊q/2⌋`, and
- `¬ HasRainbow c₀ (graphKabContract 2 b)` for every `b > ⌊(s-1)/2⌋ + M⌊q/2⌋ + 1`,
where `M = s * (q^{D-1} - 1) / (q - 1)`. -/
theorem exists_fqd_mod_H_no_K2b {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hodd : Odd (Fintype.card F)) {D : ℕ} (hD : 2 ≤ D)
    (H : Subgroup Fˣ) [Fintype H] (heven : Even (Fintype.card H)) :
    let q := Fintype.card F
    let t := Fintype.card H
    let s := (q - 1) / t
    let m := s * ((q ^ D - 1) / (q - 1))
    let M := s * ((q ^ (D - 1) - 1) / (q - 1))
    ∃ c₀ : BalancedColoring (m * t + 1) m t,
      (∀ b : ℕ, s / 2 + M * (q / 2) < b → ¬ HasRainbow c₀ (graphKab 2 b)) ∧
      (∀ b : ℕ, (s - 1) / 2 + M * (q / 2) + 1 < b → ¬ HasRainbow c₀ (graphKabContract 2 b)) := by
  classical
  intro q t s m M
  let V := Fin D → F
  have hneg1 : (-1 : Fˣ) ∈ H := neg_one_mem_of_even_card hodd H heven
  have ht_pos : 0 < t := by
    change 0 < Fintype.card H
    exact Fintype.card_pos_iff.mpr ⟨1⟩
  have hq_ge3 : 3 ≤ q := by
    have : 2 ≤ q := Fintype.one_lt_card
    rcases hodd with ⟨k, hk⟩
    omega
  have ht_dvd_q1 : t ∣ q - 1 := by
    have hcard_u : Nat.card Fˣ = q - 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_units]
    have ht_nat : t = Nat.card H := (Nat.card_eq_fintype_card).symm
    rw [ht_nat, ← hcard_u]
    exact Subgroup.card_subgroup_dvd_card H
  have hst : s * t = q - 1 := Nat.div_mul_cancel ht_dvd_q1
  have hq1_dvd : ∀ k : ℕ, q - 1 ∣ q ^ k - 1 := fun k => by
    have := Nat.sub_dvd_pow_sub_pow q 1 k
    simpa using this
  have hmt_eq : m * t + 1 = q ^ D := by
    have h1 : m * t = (q ^ D - 1) / (q - 1) * (s * t) := by dsimp [m]; ring
    rw [h1, hst, Nat.div_mul_cancel (hq1_dvd D)]
    have hqD : 1 ≤ q ^ D := Nat.one_le_pow D q (by omega)
    omega
  have hMt_eq : M * t = q ^ (D - 1) - 1 := by
    have h1 : M * t = (q ^ (D - 1) - 1) / (q - 1) * (s * t) := by dsimp [M]; ring
    rw [h1, hst, Nat.div_mul_cancel (hq1_dvd (D - 1))]
  have hV_card : Fintype.card V = q ^ D := by simp [V, q]
  let S := hOrbitSetoid F V H
  let C := Quotient S
  have hC_card : Fintype.card C = m := by
    have h := card_hOrbit_quotient (F := F) (M := V) H
    rw [hV_card, ← show m * t = q ^ D - 1 by omega] at h
    exact Nat.eq_of_mul_eq_mul_right ht_pos h
  have hcard_V : Fintype.card V = m * t + 1 := by rw [hV_card, hmt_eq]
  let eV : Fin (m * t + 1) ≃ V := (Fintype.equivFinOfCardEq hcard_V).symm
  let eC : C ≃ Fin m := Fintype.equivFinOfCardEq hC_card
  have hq_ne_zero : ∀ w : V, w ≠ 0 → (0 : F) ≠ (1 : F) := fun _ _ => zero_ne_one
  have hc0_nonempty : Nonempty C := by
    have : 0 < Fintype.card C := by
      rw [hC_card]
      have h1 : 1 ≤ s := by
        have : t ≤ q - 1 := Nat.le_of_dvd (by omega) ht_dvd_q1
        exact Nat.div_pos this ht_pos
      have h2 : 1 ≤ (q ^ D - 1) / (q - 1) := by
        have : q - 1 ≤ q ^ D - 1 := Nat.sub_le_sub_right (by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ D := Nat.pow_le_pow_right (by omega) (by omega)) 1
        exact Nat.div_pos this (by omega)
      exact Nat.mul_pos h1 h2
    exact Fintype.card_pos_iff.mp this
  let defaultC : C := Classical.choice hc0_nonempty
  let col : V → V → C := fun u v =>
    if h : v - u ≠ 0 then Quotient.mk S ⟨v - u, h⟩ else defaultC
  have hsym : ∀ u v : V, col u v = col v u := fun u v => by
    dsimp only [col]
    by_cases h : v - u = 0
    · have h' : u - v = 0 := by rw [show u - v = -(v - u) by abel, h, neg_zero]
      simp [h, h']
    · have h' : u - v ≠ 0 := by
        intro h0; exact h (by rw [show v - u = -(u - v) by abel, h0, neg_zero])
      rw [dif_pos h, dif_pos h']
      refine Quotient.sound ⟨⟨-1, hneg1⟩, ?_⟩
      change ((-1 : Fˣ) : F) • (v - u) = u - v
      simp [neg_sub]
  have hdeg : ∀ (u : V) (c : C),
      (Finset.univ.filter (fun v : V => v ≠ u ∧ col u v = c)).card = t := fun u c => by
    induction c using Quotient.inductionOn with
    | h w₀ =>
      have hcard_H : (Finset.univ : Finset H).card = t := Finset.card_univ
      rw [← hcard_H]
      have hbij_eq : ∀ (v : V), v ∈ Finset.univ.filter (fun v' : V => v' ≠ u ∧ col u v' = Quotient.mk S w₀) →
          ∃ h : H, (h.val : F) • w₀.val = v - u := fun v hv => by
        have hne : v ≠ u := (mem_filter.mp hv).2.1
        have hc := (mem_filter.mp hv).2.2
        dsimp only [col] at hc
        rw [dif_pos (sub_ne_zero.mpr hne)] at hc
        exact Quotient.exact hc.symm
      refine Finset.card_bij
        (fun v hv => (hbij_eq v hv).choose)
        (fun _ _ => mem_univ _) ?_ ?_
      · intro v₁ hv₁ v₂ hv₂ heq
        have h1 := (hbij_eq v₁ hv₁).choose_spec
        have h2 := (hbij_eq v₂ hv₂).choose_spec
        have hsub : v₁ - u = v₂ - u := by rw [← h1, heq, h2]
        exact sub_left_inj.mp hsub
      · intro h _
        let v : V := u + (h.val : F) • w₀.val
        have hne : v ≠ u := by
          intro heq
          have hz : (h.val : F) • w₀.val = 0 := by
            have := congrArg (fun z => z - u) heq; simpa [v] using this
          exact w₀.property ((smul_eq_zero.mp hz).resolve_left (Units.ne_zero h.val))
        have hmem : v ∈ Finset.univ.filter (fun v' : V => v' ≠ u ∧ col u v' = Quotient.mk S w₀) := by
          refine mem_filter.mpr ⟨mem_univ _, hne, ?_⟩
          dsimp only [col]; rw [dif_pos (sub_ne_zero.mpr hne)]
          refine Quotient.sound ⟨h⁻¹, ?_⟩
          change ((h.val⁻¹ : Fˣ) : F) • (v - u) = w₀.val
          rw [show v - u = (h.val : F) • w₀.val by dsimp [v]; abel, smul_smul]; simp
        refine ⟨v, hmem, ?_⟩
        have hs := (hbij_eq v hmem).choose_spec
        set h' := (hbij_eq v hmem).choose
        have heq_s : ((h'.val : F) - (h.val : F)) • w₀.val = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact hs.trans (by dsimp [v]; abel)
        exact Subtype.ext (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp heq_s).resolve_right w₀.property)))
  let c₀ : BalancedColoring (m * t + 1) m t := transportColoring eV eC col hsym hdeg
  -- Fiber decomposition helper for any distinct pair (u, v) in V
  have hfiber_bound : ∀ (u v : V), u ≠ v →
      ∃ (Q : Type _) (_ : Fintype Q) (_ : DecidableEq Q) (inv : C → Option Q),
        (∀ x : V, x ≠ u → x ≠ v → inv (col u x) = inv (col v x)) ∧
        inv (col u v) = none ∧
        (Finset.univ.filter (fun c : C => inv c = none)).card = s ∧
        Fintype.card Q = M ∧
        (∀ o : Q, (Finset.univ.filter (fun c : C => inv c = some o)).card = q) := by
    intro u v huv
    let Δ : V := v - u
    have hΔ : Δ ≠ 0 := sub_ne_zero.mpr huv.symm
    let L : Submodule F V := Submodule.span F {Δ}
    let W := V ⧸ L
    let π : V →ₗ[F] W := L.mkQ
    let SW := hOrbitSetoid F W H
    let Q := Quotient SW
    let inv : C → Option Q := Quotient.lift
      (fun w : {w : V // w ≠ 0} =>
        if hπ : π w.val = 0 then none else some (Quotient.mk SW ⟨π w.val, hπ⟩))
      (fun w₁ w₂ ⟨h, hh⟩ => by
        have hlin : π w₂.val = (h.val : F) • π w₁.val := by rw [← hh, map_smul]
        by_cases h1 : π w₁.val = 0
        · have h2 : π w₂.val = 0 := by rw [hlin, h1, smul_zero]
          simp [h1, h2]
        · have h2 : π w₂.val ≠ 0 := by
            rw [hlin]; exact fun hz => h1 ((smul_eq_zero.mp hz).resolve_left (Units.ne_zero h.val))
          rw [dif_neg h1, dif_neg h2]
          congr 1
          exact Quotient.sound ⟨h, hlin.symm⟩)
    -- (1) Cherry invariance: π(x - v) = π(x - u - Δ) = π(x - u)
    have hcherry : ∀ x : V, x ≠ u → x ≠ v → inv (col u x) = inv (col v x) := fun x hxu hxv => by
      dsimp only [col]; rw [dif_pos (sub_ne_zero.mpr hxu), dif_pos (sub_ne_zero.mpr hxv)]
      have hπΔ : π Δ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton Δ))
      have hπeq : π (x - v) = π (x - u) := by
        rw [show x - v = (x - u) - Δ by dsimp [Δ]; abel, map_sub, hπΔ, sub_zero]
      change (if h1 : π (x - u) = 0 then none else some (Quotient.mk SW ⟨π (x - u), h1⟩)) =
             (if h2 : π (x - v) = 0 then none else some (Quotient.mk SW ⟨π (x - v), h2⟩))
      by_cases h1 : π (x - u) = 0
      · have h2 : π (x - v) = 0 := hπeq.trans h1
        rw [dif_pos h1, dif_pos h2]
      · have h2 : π (x - v) ≠ 0 := fun hz => h1 (hπeq.symm.trans hz)
        rw [dif_neg h1, dif_neg h2]
        congr 1; exact Quotient.sound ⟨1, by simp [hπeq]⟩
    -- (2) col u v maps to none
    have huv_none : inv (col u v) = none := by
      dsimp only [col]; rw [dif_pos hΔ]
      have hπΔ : π Δ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton Δ))
      change (if h1 : π Δ = 0 then none else _) = none
      rw [dif_pos hπΔ]
    -- (3) Zero fiber has exact size s
    have hnone_card : (Finset.univ.filter (fun c : C => inv c = none)).card = s := by
      let T0 := Finset.univ.filter (fun c : C => inv c = none)
      have hmul : T0.card * t = q - 1 := by
        let ZV := Finset.univ.filter (fun w : {w : V // w ≠ 0} => π w.val = 0)
        have hZV_card : ZV.card = q - 1 := by
          have hbij : ZV.card = (Finset.univ.filter (fun a : F => a ≠ 0)).card := by
            refine Finset.card_bij
              (fun w hw => (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hw).2)).choose)
              (fun w hw => mem_filter.mpr ⟨mem_univ _, fun ha0 => by
                have := (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hw).2)).choose_spec
                rw [ha0, zero_smul] at this; exact w.property this.symm⟩) ?_ ?_
            · intro w₁ hw₁ w₂ hw₂ heq
              have h1 := (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hw₁).2)).choose_spec
              have h2 := (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hw₂).2)).choose_spec
              exact Subtype.ext (by rw [← h1, heq, h2])
            · intro a ha
              have ha0 : a ≠ 0 := (mem_filter.mp ha).2
              let wa : {w : V // w ≠ 0} := ⟨a • Δ, fun hz => hΔ ((smul_eq_zero.mp hz).resolve_left ha0)⟩
              have hwam : wa ∈ ZV := mem_filter.mpr ⟨mem_univ _, by
                change Submodule.Quotient.mk (p := L) (a • Δ) = 0
                rw [Submodule.Quotient.mk_eq_zero L, Submodule.mem_span_singleton]; exact ⟨a, rfl⟩⟩
              refine ⟨wa, hwam, ?_⟩
              have hs := (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hwam).2)).choose_spec
              set a' := (Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp (mem_filter.mp hwam).2)).choose
              have : (a' - a) • Δ = 0 := by rw [sub_smul, sub_eq_zero]; exact hs
              exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hΔ)
          rw [hbij]
          have hc_eq : (Finset.univ.filter (fun a : F => a ≠ 0)).card = Fintype.card {a : F // a ≠ 0} :=
            (Fintype.card_subtype (fun a : F => a ≠ 0)).symm
          rw [hc_eq]
          have hF_eq : Fintype.card F = q := rfl
          have := Fintype.card_subtype_compl (fun a : F => a = 0)
          simpa only [Fintype.card_unique, hF_eq] using this
        have hfib_t : ∀ c ∈ T0, (ZV.filter (fun w => Quotient.mk S w = c)).card = t := fun c hc => by
          induction c using Quotient.inductionOn with
          | h w₀ =>
            have hcard_H : (Finset.univ : Finset H).card = t := Finset.card_univ
            rw [← hcard_H]
            have hbij_z : ∀ w ∈ ZV.filter (fun w' => Quotient.mk S w' = Quotient.mk S w₀),
                ∃ h : H, (h.val : F) • w₀.val = w.val := fun w hw =>
              Quotient.exact (mem_filter.mp hw).2.symm
            refine Finset.card_bij
              (fun w hw => (hbij_z w hw).choose)
              (fun _ _ => mem_univ _) ?_ ?_
            · intro w₁ hw₁ w₂ hw₂ heq
              have h1 := (hbij_z w₁ hw₁).choose_spec
              have h2 := (hbij_z w₂ hw₂).choose_spec
              exact Subtype.ext (by rw [← h1, heq, h2])
            · intro h _
              have hw0π : π w₀.val = 0 := by
                have hc' := (mem_filter.mp hc).2
                change (if hπ : π w₀.val = 0 then none else _) = none at hc'
                by_contra hne; rw [dif_neg hne] at hc'; simp at hc'
              let wh : {w : V // w ≠ 0} := ⟨(h.val : F) • w₀.val,
                fun hz => w₀.property ((smul_eq_zero.mp hz).resolve_left (Units.ne_zero h.val))⟩
              have hmem : wh ∈ ZV.filter (fun w => Quotient.mk S w = Quotient.mk S w₀) := by
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by change π ((h.val : F) • w₀.val) = 0; rw [map_smul, hw0π, smul_zero]⟩,
                  Quotient.sound ⟨h⁻¹, by change ((h.val⁻¹ : Fˣ) : F) • ((h.val : F) • w₀.val) = w₀.val; rw [smul_smul]; simp⟩⟩
              refine ⟨wh, hmem, ?_⟩
              have hs := (hbij_z wh hmem).choose_spec
              set h' := (hbij_z wh hmem).choose
              have : ((h'.val : F) - (h.val : F)) • w₀.val = 0 := by rw [sub_smul, sub_eq_zero]; exact hs
              exact Subtype.ext (Units.ext (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right w₀.property)))
        have hsum := card_eq_sum_fiber ZV T0 (Quotient.mk S) fun w hw => by
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          change (if hπ : π w.val = 0 then none else _) = none
          rw [dif_pos (mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hfib_t, Finset.sum_const, smul_eq_mul, hZV_card] at hsum
        exact hsum.symm
      rw [← hst] at hmul
      exact Nat.eq_of_mul_eq_mul_right ht_pos hmul
    -- (4) Exact cardinality of W = V ⧸ L is q^(D - 1), so |Q| = M
    have hW_card : Fintype.card W = q ^ (D - 1) := by
      have hL_rk : Module.finrank F L = 1 := finrank_span_singleton hΔ
      have hV_rk : Module.finrank F V = D := by simp [V]
      have hadd := Submodule.finrank_quotient_add_finrank L
      have hW_rk : Module.finrank F W = D - 1 := by
        change Module.finrank F (V ⧸ L) = D - 1
        omega
      rw [Module.card_eq_pow_finrank (K := F) (V := W), hW_rk]
    have hQ_card : Fintype.card Q = M := by
      have h := card_hOrbit_quotient (F := F) (M := W) H
      rw [hW_card, ← hMt_eq] at h
      exact Nat.eq_of_mul_eq_mul_right ht_pos h
    -- (5) Every nonzero fiber has exact size q (via a : F ↦ [w₀ + a • Δ]_H)
    have hsome_card : ∀ o : Q, (Finset.univ.filter (fun c : C => inv c = some o)).card = q := by
      intro o
      induction o using Quotient.inductionOn with
      | h y₀ =>
        rcases Submodule.Quotient.mk_surjective L y₀.val with ⟨w₀, hw₀⟩
        have hw₀π : π w₀ = y₀.val := hw₀
        have hw₀_ne : ∀ a : F, w₀ + a • Δ ≠ 0 := fun a hz => by
          have h0 : π (w₀ + a • Δ) = 0 := by rw [hz, map_zero]
          have hπΔ : π Δ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton Δ))
          rw [map_add, map_smul, hπΔ, smul_zero, add_zero, hw₀π] at h0
          exact y₀.property h0
        have hπΔ : π Δ = 0 := (Submodule.Quotient.mk_eq_zero L).mpr (Submodule.subset_span (Set.mem_singleton Δ))
        refine Eq.trans ?_ (Finset.card_univ (α := F))
        refine (Finset.card_bij
          (fun (a : F) _ => Quotient.mk S ⟨w₀ + a • Δ, hw₀_ne a⟩) ?_ ?_ ?_).symm
        · intro a _
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          have hπa : π (w₀ + a • Δ) = y₀.val := by
            rw [map_add, map_smul, hπΔ, smul_zero, add_zero, hw₀π]
          change (if hπ : π (w₀ + a • Δ) = 0 then none else some (Quotient.mk SW ⟨π (w₀ + a • Δ), hπ⟩)) =
                 some (Quotient.mk SW y₀)
          rw [dif_neg (by rw [hπa]; exact y₀.property)]
          congr 1; exact Quotient.sound ⟨1, by simp [hπa]⟩
        · intro a₁ _ a₂ _ heq
          rcases Quotient.exact heq with ⟨h, hh⟩
          have hπ_eq : (h.val : F) • y₀.val = y₀.val := by
            have := congrArg π hh
            simp only [map_smul, map_add, hπΔ, smul_zero, add_zero, hw₀π] at this
            exact this
          have h1 : (h.val : F) = 1 := by
            have : ((h.val : F) - 1) • y₀.val = 0 := by rw [sub_smul, one_smul, sub_eq_zero]; exact hπ_eq
            exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right y₀.property)
          rw [h1, one_smul] at hh
          have : (a₁ - a₂) • Δ = 0 := by
            rw [sub_smul, sub_eq_zero]
            exact add_left_cancel hh
          exact sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hΔ)
        · intro c hc
          induction c using Quotient.inductionOn with
          | h w =>
            have hinv := (mem_filter.mp hc).2
            change (if hπ : π w.val = 0 then none else some (Quotient.mk SW ⟨π w.val, hπ⟩)) =
                   some (Quotient.mk SW y₀) at hinv
            by_cases hπw : π w.val = 0
            · rw [dif_pos hπw] at hinv; simp at hinv
            · rw [dif_neg hπw] at hinv
              have hqeq : Quotient.mk SW ⟨π w.val, hπw⟩ = Quotient.mk SW y₀ := Option.some.inj hinv
              rcases Quotient.exact hqeq with ⟨h, hh⟩
              have hdiff_ker : π ((h.val : F) • w.val - w₀) = 0 := by
                rw [map_sub, map_smul, hw₀π, hh, sub_self]
              rcases Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero L).mp hdiff_ker) with ⟨a, ha⟩
              refine ⟨a, mem_univ a, Quotient.sound ⟨h⁻¹, ?_⟩⟩
              change ((h.val⁻¹ : Fˣ) : F) • (w₀ + a • Δ) = w.val
              have heq_w : w₀ + a • Δ = (h.val : F) • w.val := by
                calc w₀ + a • Δ = w₀ + ((h.val : F) • w.val - w₀) := by rw [ha]
                  _ = (h.val : F) • w.val := by abel
              rw [heq_w, smul_smul]; simp
    exact ⟨Q, inferInstance, inferInstance, inv, hcherry, huv_none, hnone_card, hQ_card, hsome_card⟩
  -- Fiber decomposition helper returns in the same universe as `F`
  -- Inline the exact bound directly using `Q`
  refine ⟨c₀, ?_, ?_⟩
  · intro b hb hrain
    rcases (hasRainbow_transport_iff eV eC col hsym hdeg (graphKab 2 b)).mp hrain with ⟨f, hf⟩
    let u := f ⟨0, by omega⟩
    let v := f ⟨1, by omega⟩
    have huv : u ≠ v := f.injective.ne (by simp [Fin.ext_iff])
    rcases hfiber_bound u v huv with ⟨Q, _, _, inv, hcherry, _, hnone, hQcard, hsome⟩
    let aFn : Fin b → C := fun i => col u (f ⟨2 + i.val, by omega⟩)
    let bFn : Fin b → C := fun i => col v (f ⟨2 + i.val, by omega⟩)
    have hadj : ∀ (r : Fin 2) (i : Fin b), (graphKab 2 b).Adj ⟨r.val, by omega⟩ ⟨2 + i.val, by omega⟩ :=
      fun r i => by
        show ((⟨r.val, by omega⟩ : Fin (2 + b)).val < 2) ≠ ((⟨2 + i.val, by omega⟩ : Fin (2 + b)).val < 2)
        have : r.val < 2 := r.isLt
        exact by simp [this]; omega
    have hbd := card_pairs_le_sum_fiber_div2 (Finset.univ : Finset (Fin b)) (Finset.univ : Finset (Option Q))
      aFn bFn inv
      (fun i _ hc => by
        have hs := hf (hadj 0 i) (hadj 1 i) hc
        simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega)
      (fun i _ j _ hij => by
        have hne_ij : i.val ≠ j.val := fun e => hij (Fin.ext e)
        refine ⟨fun hc => by have hs := hf (hadj 0 i) (hadj 0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 0 i) (hadj 1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 1 i) (hadj 0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 1 i) (hadj 1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega⟩)
      (fun i _ => hcherry _ (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega)))
      (fun _ _ => mem_univ _)
      (Finset.univ : Finset C)
      (fun _ _ => ⟨mem_univ _, mem_univ _⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hbd
    have hsum_eq : ∑ o : Option Q, ((Finset.univ : Finset C).filter (fun c => inv c = o)).card / 2 =
        s / 2 + M * (q / 2) := by
      rw [Fintype.sum_option, hnone]
      simp_rw [hsome]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hQcard]
    omega
  · intro b hb hrain
    rcases (hasRainbow_transport_iff eV eC col hsym hdeg (graphKabContract 2 b)).mp hrain with ⟨f, hf⟩
    let u := f ⟨0, by omega⟩
    let v := f ⟨1, by omega⟩
    have huv : u ≠ v := f.injective.ne (by simp [Fin.ext_iff])
    rcases hfiber_bound u v huv with ⟨Q, _, _, inv, hcherry, huv_none, hnone, hQcard, hsome⟩
    let U : Finset C := Finset.univ.erase (col u v)
    let aFn : Fin (b - 1) → C := fun i => col u (f ⟨2 + i.val, by omega⟩)
    let bFn : Fin (b - 1) → C := fun i => col v (f ⟨2 + i.val, by omega⟩)
    have hadj_uv : (graphKabContract 2 b).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ :=
      ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    have hadj : ∀ (r : Fin 2) (i : Fin (b - 1)),
        (graphKabContract 2 b).Adj ⟨r.val, by omega⟩ ⟨2 + i.val, by omega⟩ := fun r i => by
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      by_cases hr0 : r.val = 0
      · exact Or.inl hr0
      · exact Or.inr (Or.inr (by
          show ((⟨r.val, by omega⟩ : Fin (2 + b - 1)).val < 2) ≠ ((⟨2 + i.val, by omega⟩ : Fin (2 + b - 1)).val < 2)
          have : r.val < 2 := r.isLt
          exact by simp [this]; omega))
    have hbd := card_pairs_le_sum_fiber_div2 (Finset.univ : Finset (Fin (b - 1))) (Finset.univ : Finset (Option Q))
      aFn bFn inv
      (fun i _ hc => by
        have hs := hf (hadj 0 i) (hadj 1 i) hc
        simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega)
      (fun i _ j _ hij => by
        have hne_ij : i.val ≠ j.val := fun e => hij (Fin.ext e)
        refine ⟨fun hc => by have hs := hf (hadj 0 i) (hadj 0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 0 i) (hadj 1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 1 i) (hadj 0 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega,
                fun hc => by have hs := hf (hadj 1 i) (hadj 1 j) hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega⟩)
      (fun i _ => hcherry _ (f.injective.ne (by simp [Fin.ext_iff])) (f.injective.ne (by simp [Fin.ext_iff]; omega)))
      (fun _ _ => mem_univ _)
      U
      (fun i _ => ⟨mem_erase.mpr ⟨fun hc => by
          have hs := hf (hadj 0 i) hadj_uv hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega, mem_univ _⟩,
        mem_erase.mpr ⟨fun hc => by
          have hs := hf (hadj 1 i) hadj_uv hc; simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega, mem_univ _⟩⟩)
    rw [Finset.card_univ, Fintype.card_fin] at hbd
    have hsum_eq : ∑ o : Option Q, (U.filter (fun c => inv c = o)).card / 2 =
        (s - 1) / 2 + M * (q / 2) := by
      rw [Fintype.sum_option]
      have h0 : (U.filter (fun c => inv c = none)).card = s - 1 := by
        have hmem : col u v ∈ Finset.univ.filter (fun c : C => inv c = none) :=
          mem_filter.mpr ⟨mem_univ _, huv_none⟩
        have heq : U.filter (fun c => inv c = none) =
            (Finset.univ.filter (fun c : C => inv c = none)).erase (col u v) := by
          ext c; simp [U, mem_filter, mem_erase]
        rw [heq, Finset.card_erase_of_mem hmem, hnone]
      have hpos : ∀ o : Q, (U.filter (fun c => inv c = some o)).card = q := fun o => by
        have heq : U.filter (fun c => inv c = some o) =
            Finset.univ.filter (fun c : C => inv c = some o) := by
          ext c; simp only [U, mem_filter, mem_erase, mem_univ, and_true, true_and]
          constructor
          · exact And.right
          · intro hc; exact ⟨fun he => by rw [he, huv_none] at hc; simp at hc, hc⟩
        rw [heq, hsome o]
      rw [h0]; simp_rw [hpos]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, hQcard]
    omega

/-- In any finite field `F`, every divisor `d` of `|Fˣ|` is the order of a subgroup of `Fˣ`. -/
lemma exists_subgroup_of_dvd_units {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hd : d ∣ Fintype.card Fˣ) :
    ∃ (H : Subgroup Fˣ) (_ : Fintype H), Fintype.card H = d := by
  classical
  have hpos : 0 < Fintype.card Fˣ := Fintype.card_pos_iff.mpr ⟨1⟩
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hpos
  rcases IsCyclic.exists_generator (α := Fˣ) with ⟨g, hg⟩
  have hord_g : orderOf g = Fintype.card Fˣ := by
    have htop : Subgroup.zpowers g = ⊤ := eq_top_iff.mpr fun x _ => hg x
    rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card]
  let k := Fintype.card Fˣ / d
  have hk_mul : k * d = Fintype.card Fˣ := Nat.div_mul_cancel hd
  have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hpos hd) hd_pos
  let H : Subgroup Fˣ := Subgroup.zpowers (g ^ k)
  refine ⟨H, inferInstance, ?_⟩
  rw [← Nat.card_eq_fintype_card, Nat.card_zpowers, orderOf_pow' g hk_pos.ne', hord_g]
  have hgcd : (Fintype.card Fˣ).gcd k = k :=
    Nat.gcd_eq_right ⟨d, by rw [← hk_mul, mul_comm]⟩
  rw [hgcd]
  exact Nat.div_eq_of_eq_mul_left hk_pos (by rw [← hk_mul, mul_comm])

/-- **Prime-Power Zero-Slack `K_{2,b}` Disproof (`F_{p^k}^D / H`)**:
For any odd prime `p`, `k ≥ 1`, `q = p^k`, `D ≥ 2`, `s ≥ 1` with `s ∣ (q - 1) / 2`,
`m = s * (q^D - 1)/(q - 1)`, `M = s * (q^{D-1} - 1)/(q - 1)`, if `2 ∣ m`, `b = m / 2 ≥ 2`,
`s/2 + M*(q/2) < b`, and `(s-1)/2 + M*(q/2) + 1 < b`, then `K_{2, b}` fails `#811`. -/
theorem not_hasBalancedRainbowProperty_K2_of_fqd_mod_H
    (p k D s : ℕ) [Fact p.Prime] (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hD : 2 ≤ D)
    (hs_pos : 1 ≤ s) (hs_dvd : s ∣ (p ^ k - 1) / 2)
    (hm_even : 2 ∣ s * ((p ^ k) ^ D - 1) / (p ^ k - 1))
    (hb_ge2 : 2 ≤ s * ((p ^ k) ^ D - 1) / (p ^ k - 1) / 2)
    (hnu : s / 2 + s * ((p ^ k) ^ (D - 1) - 1) / (p ^ k - 1) * (p ^ k / 2) <
      s * ((p ^ k) ^ D - 1) / (p ^ k - 1) / 2)
    (hnuc : (s - 1) / 2 + s * ((p ^ k) ^ (D - 1) - 1) / (p ^ k - 1) * (p ^ k / 2) + 1 <
      s * ((p ^ k) ^ D - 1) / (p ^ k - 1) / 2) :
    ¬ HasBalancedRainbowProperty (graphKab 2 (s * ((p ^ k) ^ D - 1) / (p ^ k - 1) / 2)) := by
  classical
  let q := p ^ k
  let F := GaloisField p k
  have hF_nat : Nat.card F = q := GaloisField.card p k (by omega)
  have hF_ne0 : Nat.card F ≠ 0 := by rw [hF_nat]; exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have : Finite F := Nat.finite_of_card_ne_zero hF_ne0
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, hF_nat]
  have hq_odd : Odd q := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  have hoddF : Odd (Fintype.card F) := hF_card.symm ▸ hq_odd
  have hq_ge3 : 3 ≤ q := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2dvd : 2 ∣ q - 1 := by rcases hq_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hs_q1 : s ∣ q - 1 := hs_dvd.trans (Nat.div_dvd_of_dvd h2dvd)
  have ht_def_dvd : (q - 1) / s ∣ q - 1 := Nat.div_dvd_of_dvd hs_q1
  have hcard_u : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hF_card]
  rcases exists_subgroup_of_dvd_units (F := F) (hcard_u.symm ▸ ht_def_dvd) with ⟨H, hH_fin, hH_card⟩
  let _ : Fintype H := hH_fin
  have hH_card' : Fintype.card H = (q - 1) / s := by rw [hH_card, hcard_u]
  have heven : Even (Fintype.card H) := by
    rw [hH_card']
    rcases hs_dvd with ⟨r, hr⟩
    have : q - 1 = 2 * (s * r) := by
      have := Nat.div_mul_cancel h2dvd
      omega
    have ht_eq : (q - 1) / s = 2 * r := by
      rw [this, show 2 * (s * r) = s * (2 * r) by ring, Nat.mul_div_cancel_left _ hs_pos]
    exact ⟨r, by omega⟩
  rcases exists_fqd_mod_H_no_K2b (F := F) hoddF hD H heven with ⟨c₀, hnoH, hnoC⟩
  let t := (q - 1) / s
  have ht_pos : 1 ≤ t := by
    rcases heven with ⟨r, hr⟩
    rw [hH_card'] at hr
    by_contra h0
    have : r = 0 := by omega
    have hcard0 : Fintype.card H = 0 := by omega
    have := Fintype.card_pos_iff.mpr (⟨1⟩ : Nonempty H)
    omega
  have hs_eq : (q - 1) / t = s := Nat.div_div_self hs_q1 (by omega)
  let m := s * ((q ^ D - 1) / (q - 1))
  let b := m / 2
  have hm_val : m = s * (q ^ D - 1) / (q - 1) :=
    (Nat.mul_div_assoc s (by simpa using Nat.sub_dvd_pow_sub_pow q 1 D)).symm
  have hM_val : s * ((q ^ (D - 1) - 1) / (q - 1)) = s * (q ^ (D - 1) - 1) / (q - 1) :=
    (Nat.mul_div_assoc s (by simpa using Nat.sub_dvd_pow_sub_pow q 1 (D - 1))).symm
  have hm_even' : 2 ∣ m := hm_val ▸ hm_even
  have hm_eq : 2 * b = m := Nat.mul_div_cancel' hm_even'
  have hb_ge2' : 2 ≤ b := by dsimp [b]; rw [hm_val]; exact hb_ge2
  -- Normalize `c₀` parameters to match `2 * b` and `t`
  have hc_cast : ∀ (m₁ t₁ : ℕ) (h1 : m₁ = 2 * b) (h2 : t₁ = t)
      (c : BalancedColoring (m₁ * t₁ + 1) m₁ t₁),
      ¬ HasRainbow c (graphKab 2 b) → ¬ HasRainbow c (graphKabContract 2 b) →
      ∃ c' : BalancedColoring (2 * b * t + 1) (2 * b) t,
        ¬ HasRainbow c' (graphKab 2 b) ∧ ¬ HasRainbow c' (graphKabContract 2 b) := by
    intro m₁ t₁ h1 h2 c hH hC
    subst h1; subst h2; exact ⟨c, hH, hC⟩
  have hnoH' := hnoH b (by
    rw [hF_card, hH_card', hs_eq, hM_val]; dsimp [b]; rw [hm_val]; exact hnu)
  have hnoC' := hnoC b (by
    rw [hF_card, hH_card', hs_eq, hM_val]; dsimp [b]; rw [hm_val]; exact hnuc)
  rcases hc_cast _ _ (by rw [hF_card, hH_card', hs_eq]; exact hm_eq.symm) hH_card' c₀ hnoH' hnoC' with ⟨c₁, h1, h2⟩
  have hgoal := not_hasBalancedRainbowProperty_of_Kab_base (by decide) hb_ge2' ht_pos c₁ h1 h2
  have hbeq : b = s * ((p ^ k) ^ D - 1) / (p ^ k - 1) / 2 := by dsimp [b]; rw [hm_val]
  exact hbeq ▸ hgoal

/-- **Positive-Density Infinite Family (`s = 2, D = 2`)**:
For EVERY odd prime power `q = p^k ≡ 1 (mod 4)`, `K_{2, q + 1}` fails the balanced rainbow
property (`#811`) at `m = 2q + 2` (3-line corollary of `not_hasBalancedRainbowProperty_K2_of_fqd_mod_H`)! -/
theorem not_hasBalancedRainbowProperty_K2_q_add_1
    (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hmod4 : p ^ k % 4 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 2 (p ^ k + 1)) := by
  set q := p ^ k with hq_def
  have hp_odd : p % 2 = 1 := by
    by_contra he
    have hp2 : p = 2 := ((Fact.out : p.Prime).eq_two_or_odd.resolve_right (by omega))
    have h2dvd : 2 ∣ q := by rw [hq_def, hp2]; exact dvd_pow_self 2 (by omega : k ≠ 0)
    omega
  have hq_ge5 : 5 ≤ q := by
    have : 3 ≤ q := by
      have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
      calc 3 ≤ p := hp3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hs_dvd : 2 ∣ (q - 1) / 2 := by omega
  have hdiv2 : 2 * (q ^ 2 - 1) / (q - 1) = 2 * (q + 1) := by
    have : q ^ 2 - 1 = (q - 1) * (q + 1) := by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring
    rw [this, show 2 * ((q - 1) * (q + 1)) = (q - 1) * (2 * (q + 1)) by ring,
        Nat.mul_div_cancel_left _ (by omega)]
  have hdiv1 : 2 * (q ^ (2 - 1) - 1) / (q - 1) = 2 := by
    rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.mul_div_cancel _ (by omega)]
  have hth := not_hasBalancedRainbowProperty_K2_of_fqd_mod_H p k 2 2 hp_odd hk (by decide) (by decide) hs_dvd
    (by rw [hdiv2]; exact ⟨q + 1, rfl⟩)
    (by rw [hdiv2]; omega)
    (by rw [hdiv2, hdiv1]; omega)
    (by rw [hdiv2, hdiv1]; omega)
  have hbe : 2 * (q ^ 2 - 1) / (q - 1) / 2 = q + 1 := by rw [hdiv2]; omega
  rwa [hbe] at hth

/-- `FormalConjectures` `TopEdgeLabeling` bridge for `not_hasBalancedRainbowProperty_K2_q_add_1`. -/
theorem fc_not_hasBalancedRainbowProperty_K2_q_add_1
    (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (hmod4 : p ^ k % 4 = 1) :
    ¬ FCHasRainbowProperty (graphKab 2 (p ^ k + 1)) := by
  intro hfc
  have hne : 0 < (graphKab 2 (p ^ k + 1)).edgeFinset.card := by
    rw [card_edges_graphKab]; positivity
  exact not_hasBalancedRainbowProperty_K2_q_add_1 p k hk hmod4
    ((hasBalancedRainbowProperty_iff_fc (graphKab 2 (p ^ k + 1)) hne).mpr hfc)

/-- Spotlight corollary: `K_{2, 10}` (`m = 20`, via `F_9^2 / H_4`). -/
theorem not_hasBalancedRainbowProperty_K2_10 : ¬ HasBalancedRainbowProperty (graphKab 2 10) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_q_add_1 3 2 (by decide) (by decide)

/-- Spotlight corollary: `K_{2, 14}` (`m = 28`, via `F_{13}^2 / H_6`). -/
theorem not_hasBalancedRainbowProperty_K2_14 : ¬ HasBalancedRainbowProperty (graphKab 2 14) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_q_add_1 13 1 (by decide) (by decide)

/-- Spotlight corollary: `K_{2, 18}` (`m = 36`, via `F_{17}^2 / H_8`). -/
theorem not_hasBalancedRainbowProperty_K2_18 : ¬ HasBalancedRainbowProperty (graphKab 2 18) := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_q_add_1 17 1 (by decide) (by decide)

/-- Spotlight corollary: `K_{2, 20}` (`m = 40`, via `F_3^4 / H_2`). -/
theorem not_hasBalancedRainbowProperty_K2_20 : ¬ HasBalancedRainbowProperty (graphKab 2 20) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_of_fqd_mod_H 3 1 4 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Spotlight corollary: `K_{2, 21}` (`m = 42`, via `F_{13}^2 / H_4`). -/
theorem not_hasBalancedRainbowProperty_K2_21 : ¬ HasBalancedRainbowProperty (graphKab 2 21) := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact not_hasBalancedRainbowProperty_K2_of_fqd_mod_H 13 1 2 3 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Unified Linear Slack Lower Bound (`m_0(K_{2, b}) ≥ (2q/(q-1)) b - O(1)`)**:
For every odd prime power `q = p^k`, `D ≥ 2`, `s ∣ (q-1)/2`, letting
`m = s * (q^D - 1)/(q - 1)`, `M = s * (q^{D-1} - 1)/(q - 1)`, and
`b = max (s/2 + M*(q/2) + 1) ((s-1)/2 + M*(q/2) + 2)`,
there exist arbitrarily large balanced `m`-colorings avoiding `K_{2, b}`. -/
theorem fqd_mod_H_linear_slack_K2b
    (p k D s : ℕ) [Fact p.Prime] (hp_odd : p % 2 = 1) (hk : 1 ≤ k) (hD : 2 ≤ D)
    (hs_pos : 1 ≤ s) (hs_dvd : s ∣ (p ^ k - 1) / 2) :
    let q := p ^ k
    let m := s * ((q ^ D - 1) / (q - 1))
    let M := s * ((q ^ (D - 1) - 1) / (q - 1))
    let b := max (s / 2 + M * (q / 2) + 1) ((s - 1) / 2 + M * (q / 2) + 2)
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t', ¬ HasRainbow c (graphKab 2 b) := by
  classical
  intro q m M b
  let F := GaloisField p k
  have hF_nat : Nat.card F = q := GaloisField.card p k (by omega)
  have hF_ne0 : Nat.card F ≠ 0 := by rw [hF_nat]; exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne'
  have : Finite F := Nat.finite_of_card_ne_zero hF_ne0
  let _ : Fintype F := Fintype.ofFinite F
  have hF_card : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, hF_nat]
  have hq_odd : Odd q := (Nat.odd_iff.mpr (by omega : p % 2 = 1)).pow
  have hoddF : Odd (Fintype.card F) := hF_card.symm ▸ hq_odd
  have hq_ge3 : 3 ≤ q := by
    have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have h2dvd : 2 ∣ q - 1 := by rcases hq_odd with ⟨r, hr⟩; exact ⟨r, by omega⟩
  have hs_q1 : s ∣ q - 1 := hs_dvd.trans (Nat.div_dvd_of_dvd h2dvd)
  have hcard_u : Fintype.card Fˣ = q - 1 := by rw [Fintype.card_units, hF_card]
  rcases exists_subgroup_of_dvd_units (F := F) (hcard_u.symm ▸ Nat.div_dvd_of_dvd hs_q1) with ⟨H, hH_fin, hH_card⟩
  let _ : Fintype H := hH_fin
  have hH_card' : Fintype.card H = (q - 1) / s := by rw [hH_card, hcard_u]
  have heven : Even (Fintype.card H) := by
    rw [hH_card']
    rcases hs_dvd with ⟨r, hr⟩
    have : q - 1 = 2 * (s * r) := by have := Nat.div_mul_cancel h2dvd; omega
    exact ⟨r, by rw [this, show 2 * (s * r) = s * (2 * r) by ring, Nat.mul_div_cancel_left _ hs_pos]; ring⟩
  rcases exists_fqd_mod_H_no_K2b (F := F) hoddF hD H heven with ⟨c₀, hnoH, hnoC⟩
  let t := (q - 1) / s
  have ht_pos : 1 ≤ t := by
    rcases heven with ⟨r, hr⟩; rw [hH_card'] at hr
    by_contra h0; have : r = 0 := by omega
    have hcard0 : Fintype.card H = 0 := by omega
    exact absurd hcard0 (Fintype.card_pos_iff.mpr (⟨1⟩ : Nonempty H)).ne'
  have hs_eq : (q - 1) / t = s := Nat.div_div_self hs_q1 (by omega)
  have hm_pos : 1 ≤ m := by
    have h1 : q - 1 ≤ q ^ D - 1 := Nat.sub_le_sub_right (by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ D := Nat.pow_le_pow_right (by omega) (by omega)) 1
    exact Nat.mul_pos hs_pos (Nat.div_pos h1 (by omega))
  have hb_ge2 : 2 ≤ b := le_trans (by omega : 2 ≤ (s - 1) / 2 + M * (q / 2) + 2) (le_max_right _ _)
  have hcast : ∀ (m₁ m₂ t₁ t₂ : ℕ) (h1 : m₁ = m₂) (h2 : t₁ = t₂)
      (c : BalancedColoring (m₁ * t₁ + 1) m₁ t₁),
      ¬ HasRainbow c (graphKab 2 b) → ¬ HasRainbow c (graphKabContract 2 b) →
      ∃ c' : BalancedColoring (m₂ * t₂ + 1) m₂ t₂,
        ¬ HasRainbow c' (graphKab 2 b) ∧ ¬ HasRainbow c' (graphKabContract 2 b) := by
    intro m₁ m₂ t₁ t₂ h1 h2 c hH hC; subst h1; subst h2; exact ⟨c, hH, hC⟩
  have hnoH' := hnoH b (by
    rw [hF_card, hH_card', hs_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _))
  have hnoC' := hnoC b (by
    rw [hF_card, hH_card', hs_eq]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  rcases hcast _ m _ t (by rw [hF_card, hH_card', hs_eq]) hH_card' c₀ hnoH' hnoC' with ⟨c₁, h1, h2⟩
  exact exists_arbitrarily_large_no_Kab (by decide) hb_ge2 hm_pos ht_pos c₁ h1 h2

/-! ### Section 3: `F_2^d` Linear Slack Theorem for `K_{3, 2^{d-2}+1}` (`m_0 ≥ 4b - 4`, ALL `d ≥ 4`) -/

private def xorCoset4' {d : ℕ} (x y z : Fin (2 ^ d)) : Finset (Fin (2 ^ d)) :=
  {z, ⟨z.val ^^^ x.val, Nat.xor_lt_two_pow z.isLt x.isLt⟩,
      ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩,
      ⟨z.val ^^^ x.val ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow z.isLt x.isLt) y.isLt⟩}

private lemma nat_xor_eq_zero_iff'' (a b : ℕ) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hx : Nat.testBit a i <;> cases hy : Nat.testBit b i <;> simp_all
  · rintro rfl; exact Nat.xor_self a

private lemma xor_fin_eq_iff' {d : ℕ} (a b : Fin (2 ^ d)) : a.val ^^^ b.val = 0 ↔ a = b := by
  constructor
  · intro h; exact Fin.ext ((nat_xor_eq_zero_iff'' _ _).mp h)
  · intro h; subst h; simp

private lemma xorCoset4'_card {d : ℕ} {x y : Fin (2 ^ d)} (hx : x.val ≠ 0) (hy : y.val ≠ 0)
    (hxy : x.val ≠ y.val) (z : Fin (2 ^ d)) :
    (xorCoset4' x y z).card = 4 := by
  unfold xorCoset4'
  let zx : Fin (2 ^ d) := ⟨z.val ^^^ x.val, Nat.xor_lt_two_pow z.isLt x.isLt⟩
  let zy : Fin (2 ^ d) := ⟨z.val ^^^ y.val, Nat.xor_lt_two_pow z.isLt y.isLt⟩
  let zxy : Fin (2 ^ d) := ⟨z.val ^^^ x.val ^^^ y.val, Nat.xor_lt_two_pow (Nat.xor_lt_two_pow z.isLt x.isLt) y.isLt⟩
  change ({z, zx, zy, zxy} : Finset (Fin (2 ^ d))).card = 4
  have h1 : z ≠ zx := fun h => hx (by
    have hv : z.val = z.val ^^^ x.val := congrArg Fin.val h
    have h0 := congrArg (z.val ^^^ ·) hv
    have : 0 = x.val := by simpa [Nat.xor_self, ← Nat.xor_assoc] using h0
    exact this.symm)
  have h2 : z ≠ zy := fun h => hy (by
    have hv : z.val = z.val ^^^ y.val := congrArg Fin.val h
    have h0 := congrArg (z.val ^^^ ·) hv
    have : 0 = y.val := by simpa [Nat.xor_self, ← Nat.xor_assoc] using h0
    exact this.symm)
  have h3 : z ≠ zxy := fun h => hxy ((nat_xor_eq_zero_iff'' _ _).mp (by
    have hv : z.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have h0 := congrArg (z.val ^^^ ·) hv
    have : 0 = x.val ^^^ y.val := by simpa [Nat.xor_self, ← Nat.xor_assoc] using h0
    exact this.symm))
  have h4 : zx ≠ zy := fun h => hxy (by
    have hv : z.val ^^^ x.val = z.val ^^^ y.val := congrArg Fin.val h
    have h0 := congrArg (z.val ^^^ ·) hv
    simpa [Nat.xor_self, ← Nat.xor_assoc] using h0)
  have h5 : zx ≠ zxy := fun h => hy (by
    have hv : z.val ^^^ x.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have h0 := congrArg ((z.val ^^^ x.val) ^^^ ·) hv
    have : 0 = y.val := by simpa [Nat.xor_self, ← Nat.xor_assoc] using h0
    exact this.symm)
  have h6 : zy ≠ zxy := fun h => hx (by
    have hv : z.val ^^^ y.val = z.val ^^^ x.val ^^^ y.val := congrArg Fin.val h
    have h0 := congrArg (· ^^^ y.val) hv
    have h1' : z.val = z.val ^^^ x.val := by simpa [Nat.xor_assoc, Nat.xor_self] using h0
    have h2' := congrArg (z.val ^^^ ·) h1'
    have : 0 = x.val := by simpa [Nat.xor_self, ← Nat.xor_assoc] using h2'
    exact this.symm)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · simp [h6]
  · simp [h4, h5]
  · simp [h1, h2, h3]

private lemma xorCoset4'_eq_of_mem {d : ℕ} (x y z w : Fin (2 ^ d)) (hw : w ∈ xorCoset4' x y z) :
    xorCoset4' x y w = xorCoset4' x y z := by
  have hfx : ∀ a b : ℕ, (a ^^^ b) ^^^ b = a := fun a b => by
    rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  unfold xorCoset4' at hw ⊢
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
    rw [e1, e2, hfx]; tauto
  · dsimp only
    have e1 : z.val ^^^ x.val ^^^ y.val ^^^ x.val = z.val ^^^ y.val := by
      rw [Nat.xor_assoc, Nat.xor_comm y.val x.val, ← Nat.xor_assoc, hfx]
    have e2 : z.val ^^^ x.val ^^^ y.val ^^^ y.val = z.val ^^^ x.val := hfx _ _
    rw [e1, e2, hfx]; tauto

/-- For every `d ≥ 4`, the `F_2^d` XOR coloring on `K_{2^d}` (`m = 2^d - 1 = 4b - 5`)
avoids BOTH `K_{3, 2^{d-2}+1}` and `K_{3, 2^{d-2}+1} / e`. -/
theorem f2d_no_K3_linear_slack (d : ℕ) (hd : 4 ≤ d) :
    let m := 2 ^ d - 1
    let b := 2 ^ (d - 2) + 1
    ∃ c₀ : BalancedColoring (m * 1 + 1) m 1,
      ¬ HasRainbow c₀ (graphKab 3 b) ∧ ¬ HasRainbow c₀ (graphKabContract 3 b) := by
  intro m b
  have hpow16 : 16 ≤ 2 ^ d := by
    have : 2 ^ 4 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    simpa using this
  have hpow_split : 2 ^ d = 2 ^ (d - 2) * 4 := by
    have : d = (d - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]; norm_num
  have hN_eq : m * 1 + 1 = 2 ^ d := by omega
  let eV : Fin (m * 1 + 1) ≃ Fin (2 ^ d) := finCongr hN_eq
  let c₀ : BalancedColoring (m * 1 + 1) m 1 := {
    color := fun u v =>
      let eu := eV u; let ev := eV v
      if h : eu.val ≠ ev.val then
        ⟨(eu.val ^^^ ev.val) - 1, by
          have hlt := Nat.xor_lt_two_pow eu.isLt ev.isLt
          have hpos : 0 < eu.val ^^^ ev.val := Nat.pos_of_ne_zero fun hz => h ((nat_xor_eq_zero_iff'' _ _).mp hz)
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
      have hset : Finset.univ.filter (fun v : Fin (m * 1 + 1) =>
          v ≠ u ∧ (if h : eu.val ≠ (eV v).val then
            ⟨(eu.val ^^^ (eV v).val) - 1, by
              have hlt := Nat.xor_lt_two_pow eu.isLt (eV v).isLt
              have hpos : 0 < eu.val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => h ((nat_xor_eq_zero_iff'' _ _).mp hz)
              omega⟩ else ⟨0, by omega⟩) = c) = {eV.symm w0} := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · rintro ⟨hne, hc⟩
          have hnev : eu.val ≠ (eV v).val := fun h => hne (eV.injective (Fin.ext h)).symm
          rw [dif_pos hnev] at hc
          have hpos : 0 < eu.val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => hnev ((nat_xor_eq_zero_iff'' _ _).mp hz)
          have hxeq : eu.val ^^^ (eV v).val = c.val + 1 := by
            have := congrArg Fin.val hc; dsimp at this; omega
          have hevv : eV v = w0 := Fin.ext (by
            have := congrArg (eu.val ^^^ ·) hxeq
            simpa [w0, Nat.xor_self, ← Nat.xor_assoc] using this)
          exact eV.injective (by simpa using hevv)
        · intro hv; subst hv
          have hnev : eu.val ≠ w0.val := fun h => by
            have := congrArg (eu.val ^^^ ·) h
            have : c.val + 1 = 0 := by simpa [w0, Nat.xor_self, ← Nat.xor_assoc] using this.symm
            omega
          refine ⟨fun h => hnev (congrArg (fun x => (eV x).val) h.symm |>.trans (by simp [w0])), ?_⟩
          simp only [Equiv.apply_symm_apply, dif_pos hnev]
          apply Fin.ext; dsimp [w0]
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]; omega
      rw [hset, Finset.card_singleton]
  }
  have hcol_xor : ∀ u v : Fin (m * 1 + 1), u ≠ v →
      (c₀.color u v).val + 1 = (eV u).val ^^^ (eV v).val := fun u v hne => by
    have hnev : (eV u).val ≠ (eV v).val := fun h => hne (eV.injective (Fin.ext h))
    have hpos : 0 < (eV u).val ^^^ (eV v).val := Nat.pos_of_ne_zero fun hz => hnev ((nat_xor_eq_zero_iff'' _ _).mp hz)
    show ((if h : (eV u).val ≠ (eV v).val then _ else _ : Fin m).val) + 1 = _
    rw [dif_pos hnev]; dsimp; omega
  have hcard_cosets : ∀ (x y : Fin (2 ^ d)), x.val ≠ 0 → y.val ≠ 0 → x.val ≠ y.val →
      (Finset.univ.image (xorCoset4' x y)).card = 2 ^ (d - 2) := fun x y hx hy hxy => by
    let Q := Finset.univ.image (xorCoset4' x y)
    have hdisj : (Q : Set (Finset (Fin (2 ^ d)))).PairwiseDisjoint id := fun C1 hC1 C2 hC2 hne => by
      dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w hw1 hw2
      rcases mem_image.mp hC1 with ⟨z1, _, rfl⟩
      rcases mem_image.mp hC2 with ⟨z2, _, rfl⟩
      exact hne ((xorCoset4'_eq_of_mem x y z1 w hw1).symm.trans (xorCoset4'_eq_of_mem x y z2 w hw2))
    have hunion : Q.biUnion id = Finset.univ := by
      ext z; simp only [mem_biUnion, id_eq, mem_univ, iff_true]
      exact ⟨xorCoset4' x y z, mem_image.mpr ⟨z, mem_univ z, rfl⟩, by simp [xorCoset4']⟩
    have hsum := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hsum
    have h4 : ∀ C ∈ Q, C.card = 4 := fun C hC => by
      rcases mem_image.mp hC with ⟨z, _, rfl⟩; exact xorCoset4'_card hx hy hxy z
    simp only [id_eq] at hsum
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at hsum
    exact Nat.eq_of_mul_eq_mul_right (by decide : 0 < 4) (hsum.symm.trans hpow_split)
  refine ⟨c₀, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    let u0 := eV (f ⟨0, by omega⟩)
    let u1 := eV (f ⟨1, by omega⟩)
    let u2 := eV (f ⟨2, by omega⟩)
    let x : Fin (2 ^ d) := ⟨u1.val ^^^ u0.val, Nat.xor_lt_two_pow u1.isLt u0.isLt⟩
    let y : Fin (2 ^ d) := ⟨u2.val ^^^ u0.val, Nat.xor_lt_two_pow u2.isLt u0.isLt⟩
    have hx : x.val ≠ 0 := fun h =>
      (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) : (⟨1, by omega⟩ : Fin (3 + b)) ≠ ⟨0, by omega⟩))
        (eV.injective ((xor_fin_eq_iff' u1 u0).mp h))
    have hy : y.val ≠ 0 := fun h =>
      (f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0) : (⟨2, by omega⟩ : Fin (3 + b)) ≠ ⟨0, by omega⟩))
        (eV.injective ((xor_fin_eq_iff' u2 u0).mp h))
    have hxy : x.val ≠ y.val := fun h => by
      have h12 : u1.val = u2.val := by
        have := congrArg (· ^^^ u0.val) h
        simpa [x, y, Nat.xor_assoc, Nat.xor_self] using this
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (3 + b)) ≠ ⟨2, by omega⟩))
        (eV.injective (Fin.ext h12))
    let q : Fin b → Finset (Fin (2 ^ d)) := fun i =>
      xorCoset4' x y ⟨(eV (f ⟨3 + i.val, by omega⟩)).val ^^^ u0.val, Nat.xor_lt_two_pow (eV _).isLt u0.isLt⟩
    let cols : Fin b → Finset (Fin (2 ^ d)) := fun i =>
      let v := f ⟨3 + i.val, by omega⟩
      {⟨(c₀.color (f ⟨0, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨0, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨1, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨1, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨2, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨2, by omega⟩) v).isLt; omega⟩}
    have hadj : ∀ (r : Fin 3) (i : Fin b), (graphKab 3 b).Adj ⟨r.val, by omega⟩ ⟨3 + i.val, by omega⟩ :=
      fun r i => by change (r.val < 3) ≠ (3 + i.val < 3); simp [r.isLt]
    have hcols_sub : ∀ i : Fin b, cols i ⊆ q i := fun i w hw => by
      let v := f ⟨3 + i.val, by omega⟩
      simp only [cols, q, xorCoset4', mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]; exact Nat.xor_comm _ _
      · right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
        show u1.val ^^^ (eV v).val = (eV v).val ^^^ u0.val ^^^ (u1.val ^^^ u0.val)
        rw [Nat.xor_comm u1.val (eV v).val]
        calc (eV v).val ^^^ u1.val
            = (eV v).val ^^^ (u0.val ^^^ (u0.val ^^^ u1.val)) := by rw [← Nat.xor_assoc u0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ u0.val ^^^ (u1.val ^^^ u0.val) := by rw [Nat.xor_comm u0.val u1.val, ← Nat.xor_assoc]
      · right; right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
        show u2.val ^^^ (eV v).val = (eV v).val ^^^ u0.val ^^^ (u2.val ^^^ u0.val)
        rw [Nat.xor_comm u2.val (eV v).val]
        calc (eV v).val ^^^ u2.val
            = (eV v).val ^^^ (u0.val ^^^ (u0.val ^^^ u2.val)) := by rw [← Nat.xor_assoc u0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ u0.val ^^^ (u2.val ^^^ u0.val) := by rw [Nat.xor_comm u0.val u2.val, ← Nat.xor_assoc]
    have hcols_card : ∀ i : Fin b, (cols i).card = 3 := fun i => by
      have hne : ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ →
          (c₀.color (f ⟨r₁.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 ≠
          (c₀.color (f ⟨r₂.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 := fun r₁ r₂ hr hc => by
        have hs := hf (hadj r₁ i) (hadj r₂ i) (Fin.ext (by omega))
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
      have hcard := Finset.card_le_card (Finset.union_subset (hcols_sub i) (heq ▸ hcols_sub l))
      rw [Finset.card_union_of_disjoint hdisj, hcols_card i, hcols_card l, xorCoset4'_card hx hy hxy] at hcard
      omega
    have hle := Finset.card_le_card (show Finset.univ.image q ⊆ Finset.univ.image (xorCoset4' x y) from
      fun C hC => by rcases mem_image.mp hC with ⟨i, _, rfl⟩; exact mem_image.mpr ⟨_, mem_univ _, rfl⟩)
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin,
      hcard_cosets x y hx hy hxy] at hle
    omega
  · rintro ⟨f, hf⟩
    let w0 := eV (f ⟨0, by omega⟩)
    let u1 := eV (f ⟨1, by omega⟩)
    let u2 := eV (f ⟨2, by omega⟩)
    let x : Fin (2 ^ d) := ⟨u1.val ^^^ w0.val, Nat.xor_lt_two_pow u1.isLt w0.isLt⟩
    let y : Fin (2 ^ d) := ⟨u2.val ^^^ w0.val, Nat.xor_lt_two_pow u2.isLt w0.isLt⟩
    have hx : x.val ≠ 0 := fun h =>
      (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0) : (⟨1, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨0, by omega⟩))
        (eV.injective ((xor_fin_eq_iff' u1 w0).mp h))
    have hy : y.val ≠ 0 := fun h =>
      (f.injective.ne (Fin.ne_of_val_ne (by decide : (2 : ℕ) ≠ 0) : (⟨2, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨0, by omega⟩))
        (eV.injective ((xor_fin_eq_iff' u2 w0).mp h))
    have hxy : x.val ≠ y.val := fun h => by
      have h12 : u1.val = u2.val := by
        have := congrArg (· ^^^ w0.val) h
        simpa [x, y, Nat.xor_assoc, Nat.xor_self] using this
      exact (f.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin (3 + b - 1)) ≠ ⟨2, by omega⟩))
        (eV.injective (Fin.ext h12))
    let q : Fin (b - 1) → Finset (Fin (2 ^ d)) := fun i =>
      xorCoset4' x y ⟨(eV (f ⟨3 + i.val, by omega⟩)).val ^^^ w0.val, Nat.xor_lt_two_pow (eV _).isLt w0.isLt⟩
    let cols : Fin (b - 1) → Finset (Fin (2 ^ d)) := fun i =>
      let v := f ⟨3 + i.val, by omega⟩
      {⟨(c₀.color (f ⟨0, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨0, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨1, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨1, by omega⟩) v).isLt; omega⟩,
       ⟨(c₀.color (f ⟨2, by omega⟩) v).val + 1, by have := (c₀.color (f ⟨2, by omega⟩) v).isLt; omega⟩}
    let zeroC : Finset (Fin (2 ^ d)) := xorCoset4' x y ⟨0, by omega⟩
    have hadj_e1 : (graphKabContract 3 b).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    have hadj_e2 : (graphKabContract 3 b).Adj ⟨0, by omega⟩ ⟨2, by omega⟩ := ⟨by simp [Fin.ext_iff], Or.inl rfl⟩
    have hadj_r : ∀ (r : Fin 3) (i : Fin (b - 1)),
        (graphKabContract 3 b).Adj ⟨r.val, by omega⟩ ⟨3 + i.val, by omega⟩ := fun r i => by
      refine ⟨by simp [Fin.ext_iff]; omega, ?_⟩
      by_cases hr0 : r.val = 0
      · exact Or.inl hr0
      · exact Or.inr (Or.inr (by
          show ((⟨r.val, by omega⟩ : Fin (3 + b - 1)).val < 3) ≠ ((⟨3 + i.val, by omega⟩ : Fin (3 + b - 1)).val < 3)
          have : r.val < 3 := r.isLt
          exact by simp [this]))
    have hcols_sub : ∀ i : Fin (b - 1), cols i ⊆ q i := fun i w hw => by
      let v := f ⟨3 + i.val, by omega⟩
      simp only [cols, q, xorCoset4', mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl | rfl
      · left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]; exact Nat.xor_comm _ _
      · right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
        show u1.val ^^^ (eV v).val = (eV v).val ^^^ w0.val ^^^ (u1.val ^^^ w0.val)
        rw [Nat.xor_comm u1.val (eV v).val]
        calc (eV v).val ^^^ u1.val
            = (eV v).val ^^^ (w0.val ^^^ (w0.val ^^^ u1.val)) := by rw [← Nat.xor_assoc w0.val, Nat.xor_self, Nat.zero_xor]
          _ = (eV v).val ^^^ w0.val ^^^ (u1.val ^^^ w0.val) := by rw [Nat.xor_comm w0.val u1.val, ← Nat.xor_assoc]
      · right; right; left; apply Fin.ext; dsimp only
        rw [hcol_xor _ _ (f.injective.ne (by simp [Fin.ext_iff]; omega))]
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
      have hxe : x ∈ zeroC := by simp [zeroC, xorCoset4']
      have hye : y ∈ zeroC := by simp [zeroC, xorCoset4']
      have hxy_disj : Disjoint (cols i) ({x, y} : Finset (Fin (2 ^ d))) := by
        rw [Finset.disjoint_left]; intro w hwi hwe
        simp only [cols, mem_insert, mem_singleton] at hwi hwe
        have hbad : ∀ (r : Fin 3),
            (c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 = x.val → False := fun r hc => by
          have hc1 := hcol_xor (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) (f.injective.ne (by simp))
          have hce : c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩) =
              c₀.color (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := Fin.ext (Nat.add_right_cancel (by
                rw [hc, show x.val = w0.val ^^^ u1.val from Nat.xor_comm _ _, ← hc1]))
          have hs := hf (hadj_r r i) hadj_e1 hce
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
        have hbad2 : ∀ (r : Fin 3),
            (c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩)).val + 1 = y.val → False := fun r hc => by
          have hc2 := hcol_xor (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) (f.injective.ne (by simp))
          have hce : c₀.color (f ⟨r.val, by omega⟩) (f ⟨3 + i.val, by omega⟩) =
              c₀.color (f ⟨0, by omega⟩) (f ⟨2, by omega⟩) := Fin.ext (Nat.add_right_cancel (by
                rw [hc, show y.val = w0.val ^^^ u2.val from Nat.xor_comm _ _, ← hc2]))
          have hs := hf (hadj_r r i) hadj_e2 hce
          simp only [Sym2.eq_iff, Fin.ext_iff] at hs; omega
        rcases hwi with rfl | rfl | rfl <;> rcases hwe with hw | hw
        · exact hbad 0 (congrArg Fin.val hw)
        · exact hbad2 0 (congrArg Fin.val hw)
        · exact hbad 1 (congrArg Fin.val hw)
        · exact hbad2 1 (congrArg Fin.val hw)
        · exact hbad 2 (congrArg Fin.val hw)
        · exact hbad2 2 (congrArg Fin.val hw)
      have hcard := Finset.card_le_card (Finset.union_subset (heq ▸ hcols_sub i) fun w hw => by
        rw [mem_insert, mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact hxe
        · rw [hw]; exact hye)
      rw [Finset.card_union_of_disjoint hxy_disj, hcols_card i,
        Finset.card_pair (fun h => hxy (congrArg Fin.val h)), xorCoset4'_card hx hy hxy] at hcard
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
      have hcard := Finset.card_le_card (Finset.union_subset (hcols_sub i) (heq ▸ hcols_sub l))
      rw [Finset.card_union_of_disjoint hdisj, hcols_card i, hcols_card l, xorCoset4'_card hx hy hxy] at hcard
      omega
    have hle := Finset.card_le_card (show Finset.univ.image q ⊆ (Finset.univ.image (xorCoset4' x y)).erase zeroC from
      fun C hC => by
        rcases mem_image.mp hC with ⟨i, _, rfl⟩
        exact mem_erase.mpr ⟨hq_ne_zero i, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩)
    have hz_mem : zeroC ∈ Finset.univ.image (xorCoset4' x y) :=
      mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, rfl⟩
    rw [Finset.card_image_of_injective _ hq_inj, Finset.card_univ, Fintype.card_fin,
      Finset.card_erase_of_mem hz_mem, hcard_cosets x y hx hy hxy] at hle
    omega

/-- **Infinite Linear Slack Family for `K_{3, b}` (`m_0(K_{3, 2^{d-2}+1}) ≥ 4b - 4`)**:
For every `d ≥ 4`, `b = 2^{d-2} + 1`, `m = 4b - 5 = 2^d - 1`, there exist arbitrarily large
balanced `m`-colorings avoiding `K_{3, b}`. -/
theorem f2d_linear_slack_K3b (d : ℕ) (hd : 4 ≤ d) :
    let b := 2 ^ (d - 2) + 1
    let m := 2 ^ d - 1
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t', ¬ HasRainbow c (graphKab 3 b) := by
  intro b m
  have hb : 2 ≤ b := by
    have : 4 ≤ 2 ^ (d - 2) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (d - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hm : 1 ≤ m := by
    have : 16 ≤ 2 ^ d := by
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  rcases f2d_no_K3_linear_slack d hd with ⟨c₀, h1, h2⟩
  exact exists_arbitrarily_large_no_Kab (by decide) hb hm (by decide) c₀ h1 h2

/-- Concrete corollary: `m_0(K_{3, 9}) ≥ 32` (via `F_2^5`). -/
theorem f2d_linear_slack_K3_9 :
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ c : BalancedColoring (31 * t' + 1) 31 t', ¬ HasRainbow c (graphKab 3 9) :=
  f2d_linear_slack_K3b 5 (by decide)

/-- Concrete corollary: `m_0(K_{3, 17}) ≥ 64` (via `F_2^6`). -/
theorem f2d_linear_slack_K3_17 :
    ∀ t₀ : ℕ, ∃ t' : ℕ, t₀ ≤ t' ∧
      ∃ c : BalancedColoring (63 * t' + 1) 63 t', ¬ HasRainbow c (graphKab 3 17) :=
  f2d_linear_slack_K3b 6 (by decide)

/-! ### Section 4: Unconditional Fractional-Matching Averaging & Füredi `K_{a,b}` Reduction -/

/-- **Unconditional Monochromatic-Cherry Averaging Lemma for `K_{a,b}`**:
In every balanced `m`-coloring of `K_{mt+1}` (`a ≥ 2, m ≥ C(a,2) + 1, t ≥ 1`),
there exists an `a`-subset `A` whose rainbow-star vertex set
`W_good(A) = {w ∉ A | (A.image (c.color w)).card = a}` satisfies:
1. `|W_good(A)| ≥ (m - C(a,2)) * t + 1 + C(a,2) - a`, and
2. every color `col` appears at most `a * t` times among edges between `W_good(A)` and `A`. -/
theorem exists_good_aset_color_hypergraph {n m t a : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ha : 2 ≤ a) (ht : 1 ≤ t) (hm : a * (a - 1) / 2 + 1 ≤ m) :
    ∃ A : Finset (Fin n), A.card = a ∧
      let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
      (m - a * (a - 1) / 2) * t + 1 + a * (a - 1) / 2 - a ≤ W_good.card ∧
      (∀ col : Fin m, (W_good.filter (fun w => ∃ x ∈ A, c.color w x = col)).card ≤ a * t) := by
  have ha_le_n : a ≤ n := by
    have hca2 : a - 1 ≤ a * (a - 1) / 2 := by
      have h2 : 2 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right _ ha
      have h3 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
      omega
    have : a ≤ m := by omega
    nlinarith
  let allA : Finset (Finset (Fin n)) := Finset.univ.powersetCard a
  have hallA_pos : 0 < allA.card := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos ha_le_n
  -- Direct double counting over `A ∈ allA` and bad triples `(w, {x, y})` with `c(w, x) = c(w, y)`!
  let badCount (A : Finset (Fin n)) : ℕ :=
    ((Finset.univ \ A).filter (fun w => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c.color w x = c.color w y)).card
  have hbad_sum_le : ∑ A ∈ allA, badCount A ≤
      (n * m * t * (t - 1) / 2) * (n - 3).choose (a - 2) := by
    -- Count ordered pairs `(A, w)` with `w ∉ A` and `∃ {x, y} ⊆ A` sharing color to `w`
    have h1 : ∀ A ∈ allA, badCount A ≤
        ∑ p ∈ A.powersetCard 2,
          ((Finset.univ \ A).filter (fun w => ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y)).card := by
      intro A _
      have hsub : (Finset.univ \ A).filter (fun w => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c.color w x = c.color w y) ⊆
          (A.powersetCard 2).biUnion (fun p =>
            (Finset.univ \ A).filter (fun w => ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y)) := by
        intro w hw
        rcases (mem_filter.mp hw).2 with ⟨x, hx, y, hy, hxy, hcol⟩
        refine mem_biUnion.mpr ⟨{x, y}, Finset.mem_powersetCard.mpr ⟨fun z hz => by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption,
          Finset.card_pair hxy⟩, mem_filter.mpr ⟨(mem_filter.mp hw).1, fun u hu v hv => by
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · rfl
            · exact hcol
            · exact hcol.symm
            · rfl⟩⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    let badPair (p : Finset (Fin n)) (w : Fin n) : Prop :=
      w ∉ p ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y
    have hswap : ∑ A ∈ allA,
        ∑ p ∈ A.powersetCard 2,
          ((Finset.univ \ A).filter (fun w => ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y)).card ≤
        ∑ w : Fin n,
          ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card * (n - 3).choose (a - 2) := by
      calc ∑ A ∈ allA, ∑ p ∈ A.powersetCard 2,
              ((Finset.univ \ A).filter (fun w => ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y)).card
          = ∑ A ∈ allA, ∑ p ∈ A.powersetCard 2, ∑ w ∈ Finset.univ \ A,
              if (∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0 := by
              refine Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun p _ => by
                rw [Finset.card_filter]
        _ ≤ ∑ A ∈ allA, ∑ p ∈ Finset.univ.powersetCard 2, ∑ w : Fin n,
              if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0 := by
              refine Finset.sum_le_sum fun A _ => ?_
              have hle1 : ∑ p ∈ A.powersetCard 2, ∑ w ∈ Finset.univ \ A,
                    (if (∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) =
                  ∑ p ∈ A.powersetCard 2, ∑ w : Fin n,
                    (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) :=
                Finset.sum_congr rfl fun p hp => by
                  have hsub : p ⊆ A := (Finset.mem_powersetCard.mp hp).1
                  have hfeq : Finset.univ.filter (fun w : Fin n => w ∉ A) = Finset.univ \ A := by
                    ext w; simp
                  calc ∑ w ∈ Finset.univ \ A, (if (∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0)
                      = ∑ w ∈ Finset.univ.filter (fun w : Fin n => w ∉ A),
                          (if (∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) := by rw [hfeq]
                    _ = ∑ w : Fin n, (if w ∉ A then (if (∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) else 0) :=
                        Finset.sum_filter _ _
                    _ = ∑ w : Fin n, (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) :=
                        Finset.sum_congr rfl fun w _ => by by_cases hwn : w ∉ A <;> simp [hsub, hwn]
              rw [hle1]
              exact Finset.sum_le_sum_of_subset fun p hp =>
                Finset.mem_powersetCard.mpr ⟨Finset.subset_univ p, (Finset.mem_powersetCard.mp hp).2⟩
        _ = ∑ w : Fin n, ∑ p ∈ Finset.univ.powersetCard 2, ∑ A ∈ allA,
              if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0 := by
              calc ∑ A ∈ allA, ∑ p ∈ Finset.univ.powersetCard 2, ∑ w : Fin n,
                    (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0)
                  = ∑ p ∈ Finset.univ.powersetCard 2, ∑ A ∈ allA, ∑ w : Fin n,
                    (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) :=
                    Finset.sum_comm
                _ = ∑ p ∈ Finset.univ.powersetCard 2, ∑ w : Fin n, ∑ A ∈ allA,
                    (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ w : Fin n, ∑ p ∈ Finset.univ.powersetCard 2, ∑ A ∈ allA,
                    (if (p ⊆ A ∧ w ∉ A ∧ ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y) then 1 else 0) :=
                    Finset.sum_comm
        _ = ∑ w : Fin n, ∑ p ∈ (Finset.univ.powersetCard 2).filter (fun p => badPair p w),
              (allA.filter (fun A => p ⊆ A ∧ w ∉ A)).card := by
              refine Finset.sum_congr rfl fun w _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun p _ => ?_
              by_cases hbp : badPair p w
              · rw [if_pos hbp, Finset.card_filter]
                refine Finset.sum_congr rfl fun A _ => ?_
                by_cases hsubA : p ⊆ A ∧ w ∉ A
                · rw [if_pos ⟨hsubA.1, hsubA.2, hbp.2⟩, if_pos hsubA]
                · rw [if_neg (fun h => hsubA ⟨h.1, h.2.1⟩), if_neg hsubA]
              · rw [if_neg hbp]
                refine Finset.sum_eq_zero fun A _ => ?_
                by_contra hnz
                split_ifs at hnz with hcond
                · exact hbp ⟨fun hwp => hcond.2.1 (hcond.1 hwp), hcond.2.2⟩
                · exact hnz rfl
        _ = ∑ w : Fin n, ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card *
              (n - 3).choose (a - 2) := by
              refine Finset.sum_congr rfl fun w _ => ?_
              have hcardA : ∀ p ∈ (Finset.univ.powersetCard 2).filter (fun p => badPair p w),
                  (allA.filter (fun A => p ⊆ A ∧ w ∉ A)).card = (n - 3).choose (a - 2) := by
                intro p hp
                have hp2 : p.card = 2 := (Finset.mem_powersetCard.mp (mem_filter.mp hp).1).2
                have hwp : w ∉ p := (mem_filter.mp hp).2.1
                let rest := (Finset.univ \ insert w p)
                have hrest_c : rest.card = n - 3 := by
                  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_insert_of_notMem hwp, hp2,
                    Finset.card_univ, Fintype.card_fin]
                have hbij : (allA.filter (fun A => p ⊆ A ∧ w ∉ A)).card =
                    (rest.powersetCard (a - 2)).card := by
                  refine Finset.card_bij (fun A _ => A \ p) ?_ ?_ ?_
                  · intro A hA
                    have hAa : A.card = a := (Finset.mem_powersetCard.mp (mem_filter.mp hA).1).2
                    have hpA : p ⊆ A := (mem_filter.mp hA).2.1
                    have hwA : w ∉ A := (mem_filter.mp hA).2.2
                    refine Finset.mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
                    · have hxA := (mem_sdiff.mp hx).1
                      have hxp := (mem_sdiff.mp hx).2
                      exact mem_sdiff.mpr ⟨mem_univ _, by
                        simp only [mem_insert, not_or]; exact ⟨fun hxw => hwA (hxw ▸ hxA), hxp⟩⟩
                    · rw [Finset.card_sdiff_of_subset hpA, hAa, hp2]
                  · intro A₁ h1 A₂ h2 heq
                    have hp1 : p ⊆ A₁ := (mem_filter.mp h1).2.1
                    have hp2' : p ⊆ A₂ := (mem_filter.mp h2).2.1
                    calc A₁ = (A₁ \ p) ∪ p := (Finset.sdiff_union_of_subset hp1).symm
                      _ = (A₂ \ p) ∪ p := by rw [heq]
                      _ = A₂ := Finset.sdiff_union_of_subset hp2'
                  · intro S hS
                    have hSr : S ⊆ rest := (Finset.mem_powersetCard.mp hS).1
                    have hSc : S.card = a - 2 := (Finset.mem_powersetCard.mp hS).2
                    have hdisj : Disjoint S p := Finset.disjoint_left.mpr fun x hxS hxp =>
                      (mem_sdiff.mp (hSr hxS)).2 (mem_insert_of_mem hxp)
                    have hwS : w ∉ S := fun hwS => (mem_sdiff.mp (hSr hwS)).2 (mem_insert_self w p)
                    refine ⟨S ∪ p, mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                      rw [Finset.card_union_of_disjoint hdisj, hSc, hp2]; omega⟩,
                      Finset.subset_union_right, by simp [hwS, hwp]⟩, ?_⟩
                    exact Finset.union_sdiff_cancel_right hdisj
                rw [hbij, Finset.card_powersetCard, hrest_c]
              rw [Finset.sum_congr rfl hcardA, Finset.sum_const, smul_eq_mul]
    have hcherry_w : ∀ w : Fin n,
        ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card = m * (t * (t - 1) / 2) := by
      intro w
      let monoW (col : Fin m) : Finset (Fin n) := Finset.univ.filter (fun x => x ≠ w ∧ c.color w x = col)
      have hpart : (Finset.univ.powersetCard 2).filter (fun p => badPair p w) =
          Finset.univ.biUnion (fun col : Fin m => (monoW col).powersetCard 2) := by
        ext p; simp only [mem_filter, Finset.mem_powersetCard, mem_biUnion, mem_univ, true_and, badPair]
        constructor
        · rintro ⟨⟨_, hp2⟩, hwp, hsame⟩
          rcases Finset.card_eq_two.mp hp2 with ⟨x, y, hxy, rfl⟩
          refine ⟨c.color w x, fun z hz => ?_, hp2⟩
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with hz | hz
          · subst hz; exact mem_filter.mpr ⟨mem_univ _, fun h => hwp (by simp [h]), rfl⟩
          · subst hz; exact mem_filter.mpr ⟨mem_univ _, fun h => hwp (by simp [h]), (hsame x (by simp) z (by simp)).symm⟩
        · rintro ⟨col, hsub, hp2⟩
          refine ⟨⟨Finset.subset_univ _, hp2⟩, fun hwp => (mem_filter.mp (hsub hwp)).2.1 rfl, fun x hx y hy => ?_⟩
          rw [(mem_filter.mp (hsub hx)).2.2, (mem_filter.mp (hsub hy)).2.2]
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) (fun col => (monoW col).powersetCard 2) := by
        intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p hp1 hp2
        rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hp1).2 with ⟨x, y, _, rfl⟩
        have h1 := (mem_filter.mp ((Finset.mem_powersetCard.mp hp1).1 (by simp : x ∈ ({x, y} : Finset _)))).2.2
        have h2 := (mem_filter.mp ((Finset.mem_powersetCard.mp hp2).1 (by simp : x ∈ ({x, y} : Finset _)))).2.2
        exact hne (h1.symm.trans h2)
      rw [hpart, Finset.card_biUnion hdisj]
      have heach : ∀ col : Fin m, ((monoW col).powersetCard 2).card = t * (t - 1) / 2 := fun col => by
        rw [Finset.card_powersetCard, c.deg_eq w col, Nat.choose_two_right]
      simp_rw [heach]; simp
    have heven_t : 2 ∣ t * (t - 1) := Nat.even_mul_pred_self t |>.two_dvd
    have hsum_w : ∑ w : Fin n, ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card =
        n * m * t * (t - 1) / 2 := by
      simp_rw [hcherry_w]
      rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_fin]
      rcases heven_t with ⟨k, hk⟩
      rw [hk, show 2 * k / 2 = k by omega, show n * (m * k) = n * m * k by ring]
      have : n * m * t * (t - 1) = 2 * (n * m * k) := by
        calc n * m * t * (t - 1) = n * m * (t * (t - 1)) := by ring
          _ = n * m * (2 * k) := by rw [hk]
          _ = 2 * (n * m * k) := by ring
      omega
    calc ∑ A ∈ allA, badCount A
        ≤ ∑ A ∈ allA, ∑ p ∈ A.powersetCard 2,
            ((Finset.univ \ A).filter (fun w => ∀ x ∈ p, ∀ y ∈ p, c.color w x = c.color w y)).card :=
          Finset.sum_le_sum h1
      _ ≤ ∑ w : Fin n, ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card *
            (n - 3).choose (a - 2) := hswap
      _ = (∑ w : Fin n, ((Finset.univ.powersetCard 2).filter (fun p => badPair p w)).card) *
            (n - 3).choose (a - 2) := (Finset.sum_mul _ _ _).symm
      _ = (n * m * t * (t - 1) / 2) * (n - 3).choose (a - 2) := by rw [hsum_w]
  -- Binomial identity: n * (n - 3).choose (a - 2) ≤ n.choose a * a * (a - 1)
  have hbinom_eq : n * (n - 1) * (n - 2).choose (a - 2) = n.choose a * (a * (a - 1)) := by
    have h1 : n * (n - 1).choose (a - 1) = n.choose a * a :=
      Nat.add_one_mul_choose_eq (n - 1) (a - 1) |>.symm |> fun h => by
        have hn1 : n - 1 + 1 = n := by omega
        have ha1 : a - 1 + 1 = a := by omega
        rw [hn1, ha1] at h; linarith
    have h2 : (n - 1) * (n - 2).choose (a - 2) = (n - 1).choose (a - 1) * (a - 1) :=
      Nat.add_one_mul_choose_eq (n - 2) (a - 2) |>.symm |> fun h => by
        have hn2 : n - 2 + 1 = n - 1 := by omega
        have ha2 : a - 2 + 1 = a - 1 := by omega
        rw [hn2, ha2] at h; linarith
    calc n * (n - 1) * (n - 2).choose (a - 2)
        = n * ((n - 1) * (n - 2).choose (a - 2)) := by ring
      _ = n * ((n - 1).choose (a - 1) * (a - 1)) := by rw [h2]
      _ = (n * (n - 1).choose (a - 1)) * (a - 1) := by ring
      _ = n.choose a * a * (a - 1) := by rw [h1]
      _ = n.choose a * (a * (a - 1)) := by ring
  -- Average bound: ∑ A ∈ allA, badCount A ≤ allA.card * (a * (a - 1) / 2 * (t - 1))
  have havg_le : ∑ A ∈ allA, badCount A ≤ allA.card * (a * (a - 1) / 2 * (t - 1)) := by
    have hmt : n - 1 = m * t := by omega
    have hmono : (n - 3).choose (a - 2) ≤ (n - 2).choose (a - 2) :=
      Nat.choose_le_choose (a - 2) (by omega)
    have hca2_2 : 2 * (a * (a - 1) / 2) = a * (a - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
    have hev_t : 2 * (n * m * t * (t - 1) / 2) = n * m * t * (t - 1) := by
      refine Nat.mul_div_cancel' ?_
      have := (Nat.even_mul_pred_self t).two_dvd
      rcases this with ⟨k, hk⟩
      exact ⟨n * m * k, by calc n * m * t * (t - 1) = n * m * (t * (t - 1)) := by ring
        _ = n * m * (2 * k) := by rw [hk]
        _ = 2 * (n * m * k) := by ring⟩
    have hmul2 : 2 * ((n * m * t * (t - 1) / 2) * (n - 3).choose (a - 2)) ≤
        2 * (allA.card * (a * (a - 1) / 2 * (t - 1))) := by
      calc 2 * ((n * m * t * (t - 1) / 2) * (n - 3).choose (a - 2))
          = (2 * (n * m * t * (t - 1) / 2)) * (n - 3).choose (a - 2) := by ring
        _ = n * (m * t) * (t - 1) * (n - 3).choose (a - 2) := by rw [hev_t]; ring
        _ = n * (n - 1) * (n - 3).choose (a - 2) * (t - 1) := by rw [hmt]; ring
        _ ≤ n * (n - 1) * (n - 2).choose (a - 2) * (t - 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmono)
        _ = n.choose a * (a * (a - 1)) * (t - 1) := by rw [hbinom_eq]
        _ = n.choose a * (2 * (a * (a - 1) / 2)) * (t - 1) := by rw [hca2_2]
        _ = 2 * (n.choose a * (a * (a - 1) / 2 * (t - 1))) := by ring
        _ = 2 * (allA.card * (a * (a - 1) / 2 * (t - 1))) := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact hbad_sum_le.trans (Nat.le_of_mul_le_mul_left hmul2 (by decide : 0 < 2))
  -- Pigeonhole: there exists `A ∈ allA` with `badCount A ≤ C(a, 2) * (t - 1)`
  have hex_good : ∃ A ∈ allA, badCount A ≤ a * (a - 1) / 2 * (t - 1) := by
    by_contra hall; push Not at hall
    have hgt : allA.card * (a * (a - 1) / 2 * (t - 1)) < ∑ A ∈ allA, badCount A := by
      have hne : allA.Nonempty := Finset.card_pos.mp hallA_pos
      calc allA.card * (a * (a - 1) / 2 * (t - 1))
          = ∑ _A ∈ allA, (a * (a - 1) / 2 * (t - 1)) := by simp
        _ < ∑ A ∈ allA, badCount A := Finset.sum_lt_sum (fun A hA => (hall A hA).le)
            (let ⟨A0, hA0⟩ := hne; ⟨A0, hA0, hall A0 hA0⟩)
    omega
  rcases hex_good with ⟨A, hA_mem, hA_bad⟩
  have hA_card : A.card = a := (Finset.mem_powersetCard.mp hA_mem).2
  refine ⟨A, hA_card, ?_, ?_⟩
  · -- Lower bound on |W_good|
    let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ \ A)
      (p := fun w => (A.image (c.color w)).card = a)
    have hnot_eq : (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card ≠ a) =
        (Finset.univ \ A).filter (fun w => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c.color w x = c.color w y) := by
      ext w; simp only [mem_filter]
      constructor
      · rintro ⟨hw, hne⟩
        refine ⟨hw, ?_⟩
        by_contra hno; push Not at hno
        exact hne ((Finset.card_image_of_injOn fun x hx y hy hcol => by
          by_contra hxy; exact hno x hx y hy hxy hcol).trans hA_card)
      · rintro ⟨hw, x, hx, y, hy, hxy, hcol⟩
        refine ⟨hw, fun heq => hxy ?_⟩
        have hinj : Set.InjOn (c.color w) (A : Set (Fin n)) :=
          Finset.injOn_of_card_image_eq (heq.trans hA_card.symm)
        exact hinj hx hy hcol
    rw [hnot_eq, Finset.card_sdiff, Finset.inter_univ, hA_card, Finset.card_univ, Fintype.card_fin] at hsplit
    have hW_ge : n - a - a * (a - 1) / 2 * (t - 1) ≤ W_good.card := by
      have : badCount A = ((Finset.univ \ A).filter
          (fun w => ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c.color w x = c.color w y)).card := rfl
      have hsplit' : W_good.card + badCount A = n - a := hsplit
      omega
    have hca2_le_m : a * (a - 1) / 2 ≤ m := by omega
    have hrhs : (m - a * (a - 1) / 2) * t + 1 + a * (a - 1) / 2 - a =
        n - a - a * (a - 1) / 2 * (t - 1) := by
      have hca2_ge : a - 1 ≤ a * (a - 1) / 2 := by
        have h2 : 2 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right _ ha
        have h3 : 2 * (a * (a - 1) / 2) = a * (a - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
        omega
      have hb1 : a * (a - 1) / 2 * (t - 1) ≤ n - a := by
        have : a * (a - 1) / 2 * (t - 1) + a ≤ m * t + 1 := by
          have hmt1 : (a * (a - 1) / 2 + 1) * t ≤ m * t := Nat.mul_le_mul_right t hm
          have h1' : a * (a - 1) / 2 * (t - 1) + a * (a - 1) / 2 = a * (a - 1) / 2 * t := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel ht]
          have h2' : a * (a - 1) / 2 * t + t = (a * (a - 1) / 2 + 1) * t := by ring
          omega
        omega
      have hb2 : a ≤ (m - a * (a - 1) / 2) * t + 1 + a * (a - 1) / 2 := by
        have hmt1 : 1 * t ≤ (m - a * (a - 1) / 2) * t := Nat.mul_le_mul_right t (by omega)
        omega
      zify [ha_le_n, hca2_le_m, ht, hb1, hb2]
      rw [hn]; push_cast; ring
    rw [hrhs]; exact hW_ge
  · -- Max color degree bound: each color `col` appears at most `t` times per vertex `x ∈ A`
    intro col
    let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
    have hsub : W_good.filter (fun w => ∃ x ∈ A, c.color w x = col) ⊆
        A.biUnion (fun x => Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w = col)) := by
      intro w hw
      rcases (mem_filter.mp hw).2 with ⟨x, hx, hcol⟩
      have hwx : w ≠ x := fun e => (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hw).1).1).2 (e ▸ hx)
      exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨mem_univ _, hwx, by rw [c.symm, hcol]⟩⟩
    calc (W_good.filter (fun w => ∃ x ∈ A, c.color w x = col)).card
        ≤ (A.biUnion (fun x => Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w = col))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ x ∈ A, (Finset.univ.filter (fun w : Fin n => w ≠ x ∧ c.color x w = col)).card :=
          Finset.card_biUnion_le
      _ = ∑ _x ∈ A, t := Finset.sum_congr rfl fun x _ => c.deg_eq x col
      _ = a * t := by rw [Finset.sum_const, smul_eq_mul, hA_card]

/-- **General Fractional-Matching Reduction for `K_{a,b}` (Zero Custom Axioms)**:
Given ANY ratio `ρ > 0` certifying that on every `a`-subset `A`,
`|W_good(A)| / (a * t) ≤ ρ * ν(H_A)` (for example, Füredi 1981 Theorem 1 gives
`ρ = (a² - a + 1) / a`), if `m - C(a,2) > a * ρ * (b - 1)`, then EVERY balanced
`m`-coloring of `K_{mt+1}` with `t ≥ 1` contains a rainbow `K_{a, b}`! -/
theorem hasRainbow_Kab_of_fracMatching_bound {n m t a b : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hm : (a : ℝ) * ρ * ((b - 1 : ℕ) : ℝ) < ((m - a * (a - 1) / 2 : ℕ) : ℝ))
    (hca2 : a * (a - 1) / 2 + 1 ≤ m)
    (hfrac : ∀ (A : Finset (Fin n)), A.card = a →
      let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
      ∃ B : Finset (Fin n), B ⊆ W_good ∧
        (∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ → Disjoint (A.image (c.color w₁)) (A.image (c.color w₂))) ∧
        (W_good.card : ℝ) / ((a * t : ℕ) : ℝ) ≤ ρ * (B.card : ℝ)) :
    HasRainbow c (graphKab a b) := by
  rcases exists_good_aset_color_hypergraph c hn ha ht hca2 with ⟨A, hA_card, hW_lb, _⟩
  rcases hfrac A hA_card with ⟨B, hB_sub, hB_disj, hB_frac⟩
  let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
  have hrem_nn : 0 ≤ 1 + a * (a - 1) / 2 - a := by omega
  have hW_ge : (m - a * (a - 1) / 2) * t ≤ W_good.card := by
    have h1 : a ≤ 1 + a * (a - 1) / 2 := by
      have : 2 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right _ ha
      have : 2 * (a * (a - 1) / 2) = a * (a - 1) := Nat.mul_div_cancel' (Nat.even_mul_pred_self a |>.two_dvd)
      omega
    have hW_lb' : (m - a * (a - 1) / 2) * t + 1 + a * (a - 1) / 2 - a ≤ W_good.card := hW_lb
    omega
  have hB_gt : ((b - 1 : ℕ) : ℝ) < (B.card : ℝ) := by
    have hat_pos : (0 : ℝ) < ((a * t : ℕ) : ℝ) := by positivity
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have h1 : ((m - a * (a - 1) / 2 : ℕ) : ℝ) / (a : ℝ) ≤ (W_good.card : ℝ) / ((a * t : ℕ) : ℝ) := by
      rw [Nat.cast_mul, show ((m - a * (a - 1) / 2 : ℕ) : ℝ) / (a : ℝ) =
        (((m - a * (a - 1) / 2 : ℕ) : ℝ) * (t : ℝ)) / ((a : ℝ) * (t : ℝ)) by field_simp [ht_pos.ne']]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hW_ge) (by positivity)
    have h2 : ρ * ((b - 1 : ℕ) : ℝ) < ((m - a * (a - 1) / 2 : ℕ) : ℝ) / (a : ℝ) := by
      rw [lt_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ))]; linarith
    have h3 : ρ * ((b - 1 : ℕ) : ℝ) < ρ * (B.card : ℝ) := lt_of_lt_of_le (lt_of_lt_of_le h2 h1) hB_frac
    exact (mul_lt_mul_iff_right₀ hρ).mp h3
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
  -- Normalize both edges to (x ∈ A, w ∈ B')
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
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have h2' : c.color (fFun u₂) (fFun v₂) = c.color (fFun x₂) (fFun w₂) := by
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have hc0 : c.color (fFun u₁) (fFun v₁) = c.color (fFun u₂) (fFun v₂) := hc
    rw [← h1', ← h2', hc0]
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

/-- **Füredi (1981) Specialization for `K_{a,b}` (`m ≥ (a² - a + 1)(b - 1) + C(a,2) + 1`, ALL `t ≥ 1`)**:
Recovers `a = 2: 3b - 1`, `a = 3: 7b - 3`, `a = 4: 13b - 6`, `a = 5: 21b - 10`, zero exceptions! -/
theorem hasRainbow_Kab_of_furedi_ratio {n m t a b : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : (a * a - a + 1) * (b - 1) + a * (a - 1) / 2 + 1 ≤ m)
    (hfuredi : ∀ (A : Finset (Fin n)), A.card = a →
      let W_good := (Finset.univ \ A).filter (fun w => (A.image (c.color w)).card = a)
      ∃ B : Finset (Fin n), B ⊆ W_good ∧
        (∀ w₁ ∈ B, ∀ w₂ ∈ B, w₁ ≠ w₂ → Disjoint (A.image (c.color w₁)) (A.image (c.color w₂))) ∧
        (W_good.card : ℝ) / ((a * t : ℕ) : ℝ) ≤ (((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ)) * (B.card : ℝ)) :
    HasRainbow c (graphKab a b) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hcoeff_pos : 0 < a * a - a + 1 := by omega
  refine hasRainbow_Kab_of_fracMatching_bound c hn ha hb ht
    (((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ)) (div_pos (by exact_mod_cast hcoeff_pos) ha_pos) ?_ (by omega) hfuredi
  have hnat : (a * a - a + 1) * (b - 1) < m - a * (a - 1) / 2 := by omega
  have heq : (a : ℝ) * (((a * a - a + 1 : ℕ) : ℝ) / (a : ℝ)) * ((b - 1 : ℕ) : ℝ) =
      (((a * a - a + 1) * (b - 1) : ℕ) : ℝ) := by
    push_cast; field_simp [ha_pos.ne']
  rw [heq]; exact_mod_cast hnat

end Erdos811.ProjectiveBipartite
