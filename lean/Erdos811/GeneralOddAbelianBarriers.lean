import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.GroupTheory.OrderOfElement

/-!
# General Odd-Order Abelian `PolygonBlowup(G, s)` Barriers & Exact Disproofs

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `admit`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

Generalizes `PolygonAbelianBarriers.lean` from odd prime powers `𝔽_p^d` to **EVERY
odd-order finite `AddCommGroup G`** (`Odd (Fintype.card G)`), unlocking composite
non-prime-power colorings (`m = 15, 21, 25, 45, 63, 75, ...`):

1. **Exact Balanced Zero-Repair-Edge Coloring (`polygonBlowupColoring`):**
   - For ANY finite `AddCommGroup G` with `Odd (Fintype.card G)` and ANY `s ≥ 1`,
     `V = (G × Fin s) ⊔ {∞}` (`n = |G|·s + 1, m = |G|`) with `col((a,i),(b,j)) = a + b`
     and `col(∞, (a,i)) = a + a` is **100% exactly balanced**!
2. **5-Line Odd-Order Coset-Shift Matching Lemma (`card_disjoint_add_shift_le`):**
   - If `∀ g : G, e • g = 0` (`Odd e`, `0 < e`), `Δ ≠ 0`, and
     `Disjoint Y (Y.image (· + Δ))`, then `2 * Y.card ≤ |G| - |G| / e`.
3. **Universal Odd-Abelian `K_{2,b}` & `Book B_b` Zero-Density Barriers:**
   - `polygonBlowup_no_apexFree_K2b`: if `2 * b > |G| - |G| / e`, every rainbow
     embedding of any graph containing `K_{2,b}` MUST use the apex `∞`.
   - `card_rainbowEmbeddings_le_of_hits_apex`: at most `v * n^(v - 1)` rainbow copies.
   - `not_hasPositiveRainbowDensityAt_of_K2b_oddAbelian` (arbitrary slack `m = |G|`).
   - `not_hasPositiveRainbowDensity_graphBook_nonSquarefree`: **ALL** non-squarefree
     odd `m = p^2 * r` (`p` odd prime, `r ≥ 1` odd, zero-slack `B_{(m-1)/2}`) have
     zero rainbow density!
   - Concrete composite corollaries: `B_{22}` (`m=45`), `B_{31}` (`m=63`), `B_{37}` (`m=75`).
4. **Direct Zero-Copy Disproof of `Book B_b` on `PolygonBlowup(𝔽_7^d, s)` (`d ≥ 2`):**
   - 5-line `∞`-spine 3-orbit lemma `card_disjoint_four_smul_F7d_le`: `3 * |X| ≤ 7^d - 1`.
   - `polygonBlowup_F7d_no_graphBook`: for ALL `d ≥ 2`, `s ≥ 1`, `b ≥ 3 * 7^(d-1) + 2`,
     ZERO rainbow copies of `graphBook b` exist!
   - `not_hasBalancedRainbowPropertyAt_graphBook_F7d` (`m = 7^d`, linear slack `(7/3) b - O(1)`).
   - `not_hasBalancedRainbowProperty_graphBook_F7d` (zero-slack `b = (7^d - 1)/2`, all `d ≥ 2`).
   - `fc_not_hasBalancedRainbowProperty_graphBook_F7d` (`FormalConjectures` bridge).
   - Concrete `m = 49` corollaries: `B_{24}` (zero slack) & `B_{23}` (slack `+2`!).
-/

namespace Erdos811.GeneralOddAbelianBarriers

open Finset Erdos811 Erdos811.ZeroDensityBarriers Erdos811.EndToEnd
open scoped BigOperators

/-! ### 1. Exact Balanced `polygonBlowupColoring` for ANY Odd-Order Finite `AddCommGroup G` -/

/-- Vertex set of `PolygonBlowup(G, s)`: `none` is the apex `∞`, `some (a, i)` is `(a, i)`. -/
abbrev PolyVert (G : Type*) (s : ℕ) := Option (G × Fin s)

/-- Multiplication by `2` is injective on any finite `AddCommGroup` of odd cardinality. -/
lemma add_self_cancel_of_odd {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) {x y : G} (h : x + x = y + y) : x = y := by
  have hsub : (2 : ℕ) • (x - y) = 0 := by
    rw [two_nsmul, sub_add_sub_comm, h, sub_self]
  rcases hodd with ⟨k, hk⟩
  have hcard : (Fintype.card G) • (x - y) = 0 := by
    rw [← Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero'
  have hmul : (2 * k + 1) • (x - y) = x - y := by
    rw [add_nsmul, mul_comm 2 k, mul_nsmul', hsub, smul_zero, zero_add, one_nsmul]
  rw [← hk, hcard] at hmul
  exact sub_eq_zero.mp hmul.symm

/-- Multiplication by `2` is bijective on any finite `AddCommGroup` of odd cardinality,
so every `c : G` has a unique half `a` with `a + a = c`. -/
lemma existsUnique_half_of_odd {G : Type*} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (c : G) : ∃! a : G, a + a = c := by
  have hinj : Function.Injective (fun a : G => a + a) := fun _ _ h => add_self_cancel_of_odd hodd h
  have hsurj : Function.Surjective (fun a : G => a + a) := Finite.injective_iff_surjective.mp hinj
  rcases hsurj c with ⟨a, ha⟩
  exact ⟨a, ha, fun b hb => hinj (hb.trans ha.symm)⟩

/-- Raw zero-repair-edge `PolygonBlowup(G, s)` coloring. -/
def polyColRaw {G : Type*} [AddCommGroup G] (s : ℕ) : PolyVert G s → PolyVert G s → G
  | none, none => 0
  | none, some (a, _) => a + a
  | some (a, _), none => a + a
  | some (a, _), some (b, _) => a + b

lemma polyColRaw_symm {G : Type*} [AddCommGroup G] {s : ℕ} (u v : PolyVert G s) :
    polyColRaw s u v = polyColRaw s v u := by
  cases u with
  | none => cases v <;> rfl
  | some a =>
    cases v with
    | none => rfl
    | some b => exact add_comm a.1 b.1

/-- **Exact Balance Lemma for ALL Odd-Order Finite `AddCommGroup G` and ALL `s ≥ 1`.** -/
theorem polyColRaw_deg_eq {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) {s : ℕ} (hs : 1 ≤ s)
    (u : PolyVert G s) (c : G) :
    (Finset.univ.filter (fun v : PolyVert G s => v ≠ u ∧ polyColRaw s u v = c)).card = s := by
  classical
  cases u with
  | none =>
    rcases existsUnique_half_of_odd hodd c with ⟨a₀, ha₀, huniq⟩
    have hset : Finset.univ.filter (fun v : PolyVert G s => v ≠ none ∧ polyColRaw s none v = c) =
        Finset.univ.image (fun i : Fin s => (some (a₀, i) : PolyVert G s)) := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image]
      cases v with
      | none => simp
      | some ai =>
        rcases ai with ⟨a, i⟩
        simp only [polyColRaw, ne_eq, reduceCtorEq, not_false_eq_true, true_and,
          Option.some.injEq, Prod.mk.injEq]
        constructor
        · intro ha; exact ⟨i, (huniq a ha).symm, rfl⟩
        · rintro ⟨j, ha, _⟩; rw [← ha]; exact ha₀
    rw [hset, Finset.card_image_of_injective _ (fun i j h => by
      injection h with h'; exact (Prod.mk.inj h').2)]
    simp
  | some ai₀ =>
    rcases ai₀ with ⟨a₀, i₀⟩
    let b₀ := c - a₀
    have hb_eq : ∀ b : G, a₀ + b = c ↔ b = b₀ := fun b => by
      simp [b₀, eq_sub_iff_add_eq']
    by_cases hab : b₀ = a₀
    · have hc : a₀ + a₀ = c := (hb_eq a₀).mpr hab.symm
      let S1 : Finset (PolyVert G s) := {none}
      let S2 : Finset (PolyVert G s) :=
        (Finset.univ.erase i₀).image (fun i : Fin s => (some (a₀, i) : PolyVert G s))
      have hset : Finset.univ.filter
          (fun v : PolyVert G s => v ≠ some (a₀, i₀) ∧ polyColRaw s (some (a₀, i₀)) v = c) =
          S1 ∪ S2 := by
        ext v
        simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image,
          mem_erase]
        cases v with
        | none => simp [polyColRaw, hc]
        | some bi =>
          rcases bi with ⟨b, i⟩
          simp only [polyColRaw, hb_eq, hab, ne_eq, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
            false_or]
          constructor
          · rintro ⟨hne, rfl⟩
            exact ⟨i, ⟨fun hi => hne ⟨rfl, hi⟩, trivial⟩, rfl, rfl⟩
          · rintro ⟨j, hj, hb, rfl⟩
            exact ⟨fun h => hj.1 h.2, hb.symm⟩
      have hd12 : Disjoint S1 S2 := by
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [S1, S2, mem_singleton, mem_image] at h1 h2
        subst h1; rcases h2 with ⟨_, _, heq⟩; cases heq
      rw [hset, Finset.card_union_of_disjoint hd12, Finset.card_singleton,
        Finset.card_image_of_injective _ (fun i j h => by
          injection h with h'; exact (Prod.mk.inj h').2),
        Finset.card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
      omega
    · have hnc : a₀ + a₀ ≠ c := fun h => hab ((hb_eq a₀).mp h).symm
      have hset : Finset.univ.filter
          (fun v : PolyVert G s => v ≠ some (a₀, i₀) ∧ polyColRaw s (some (a₀, i₀)) v = c) =
          Finset.univ.image (fun i : Fin s => (some (b₀, i) : PolyVert G s)) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_image]
        cases v with
        | none => simp [polyColRaw, hnc]
        | some bi =>
          rcases bi with ⟨b, i⟩
          simp only [polyColRaw, hb_eq, ne_eq, Option.some.injEq, Prod.mk.injEq]
          constructor
          · rintro ⟨_, rfl⟩; exact ⟨i, rfl, rfl⟩
          · rintro ⟨j, hb, rfl⟩; exact ⟨fun h => hab (hb.trans h.1), hb.symm⟩
      rw [hset, Finset.card_image_of_injective _ (fun i j h => by
        injection h with h'; exact (Prod.mk.inj h').2)]
      simp

lemma card_PolyVert (G : Type*) [Fintype G] (s : ℕ) :
    Fintype.card (PolyVert G s) = Fintype.card G * s + 1 := by
  simp [PolyVert]

noncomputable def vertEquiv (G : Type*) [Fintype G] (s : ℕ) :
    Fin (Fintype.card G * s + 1) ≃ PolyVert G s :=
  (Fintype.equivFinOfCardEq (card_PolyVert G s)).symm

noncomputable def colEquiv (G : Type*) [Fintype G] : G ≃ Fin (Fintype.card G) :=
  Fintype.equivFinOfCardEq rfl

/-- **Exact Balanced Zero-Repair-Edge `PolygonBlowup(G, s)` Coloring** on `K_{|G|·s + 1}`
for ANY odd-order finite `AddCommGroup G` and ANY `s ≥ 1`. -/
noncomputable def polygonBlowupColoring (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) (s : ℕ) (hs : 1 ≤ s) :
    BalancedColoring (Fintype.card G * s + 1) (Fintype.card G) s where
  color u v := colEquiv G (polyColRaw s (vertEquiv G s u) (vertEquiv G s v))
  symm u v := congrArg (colEquiv G) (polyColRaw_symm _ _)
  deg_eq u c := by
    let eV := vertEquiv G s
    let eC := colEquiv G
    have hbij : (Finset.univ.filter (fun v : Fin (Fintype.card G * s + 1) =>
        v ≠ u ∧ eC (polyColRaw s (eV u) (eV v)) = c)).card =
        (Finset.univ.filter (fun w : PolyVert G s =>
          w ≠ eV u ∧ polyColRaw s (eV u) w = eC.symm c)).card := by
      refine Finset.card_bij (fun v _ => eV v) ?_ ?_ ?_
      · intro v hv
        simp only [mem_filter, mem_univ, true_and] at hv ⊢
        exact ⟨fun h => hv.1 (eV.injective h), eC.injective (by simpa using hv.2)⟩
      · intro v₁ _ v₂ _ h; exact eV.injective h
      · intro w hw
        simp only [mem_filter, mem_univ, true_and] at hw
        exact ⟨eV.symm w, by
          simp only [mem_filter, mem_univ, true_and, eV.apply_symm_apply]
          exact ⟨fun h => hw.1 (by rw [← eV.apply_symm_apply w, h]), by simp [hw.2]⟩,
          eV.apply_symm_apply w⟩
    rw [hbij]
    exact polyColRaw_deg_eq hodd hs (eV u) (eC.symm c)

/-! ### 2. 5-Line Odd-Order Coset-Shift Matching Lemma -/

/-- **5-Line Odd-Order Coset-Shift Matching Lemma:**
In any finite `AddCommGroup G` of odd cardinality whose exponent divides odd `e ≥ 1`,
for any `Δ ≠ 0` and any `Y ⊆ G` disjoint from `Y + Δ`, we have
`2 * Y.card ≤ |G| - |G| / e`. -/
theorem card_disjoint_add_shift_le {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) {e : ℕ} (he_pos : 0 < e) (hexp : ∀ g : G, e • g = 0)
    {Δ : G} (_hΔ : Δ ≠ 0) {Y : Finset G} (hdisj : Disjoint Y (Y.image (· + Δ))) :
    2 * Y.card ≤ Fintype.card G - Fintype.card G / e := by
  classical
  let H : AddSubgroup G := AddSubgroup.zmultiples Δ
  let d : ℕ := addOrderOf Δ
  have hd_eq : Fintype.card H = d := Fintype.card_zmultiples
  have hd_dvd_card : d ∣ Fintype.card G := by
    rw [← hd_eq, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact AddSubgroup.card_addSubgroup_dvd_card H
  have hd_dvd_e : d ∣ e := addOrderOf_dvd_of_nsmul_eq_zero (hexp Δ)
  have hd_pos : 0 < d := by
    rw [← hd_eq]; exact Fintype.card_pos
  have hd_le_e : d ≤ e := Nat.le_of_dvd he_pos hd_dvd_e
  have hodd_d : Odd d := by
    rcases hd_dvd_card with ⟨q, hq⟩
    by_contra hnot
    have hev : Even d := Nat.not_odd_iff_even.mp hnot
    rcases hev with ⟨m, hm⟩
    have : Even (Fintype.card G) := ⟨m * q, by rw [hq, hm]; ring⟩
    exact Nat.not_even_iff_odd.mpr hodd this
  let q : ℕ := Fintype.card (G ⧸ H)
  have hcard_eq : Fintype.card G = d * q := by
    have hmul := AddSubgroup.index_mul_card H
    rw [AddSubgroup.index_eq_card] at hmul
    simp only [Nat.card_eq_fintype_card, hd_eq] at hmul
    exact hmul.symm.trans (mul_comm q d)
  have hq_ge : Fintype.card G / e ≤ q := by
    refine Nat.div_le_of_le_mul ?_
    rw [hcard_eq, mul_comm d q, mul_comm e q]
    exact Nat.mul_le_mul_left q hd_le_e
  -- Partition `G` by quotient cosets `π : G → G ⧸ H`.
  let π : G → G ⧸ H := QuotientAddGroup.mk
  have hcoset_card : ∀ c : G ⧸ H, (Finset.univ.filter (fun x : G => π x = c)).card = d := by
    intro c
    induction c using QuotientAddGroup.induction_on with
    | H g =>
      have hbij : (Finset.univ.filter (fun x : G => π x = π g)).card = Fintype.card H := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun x hx => (⟨x - g, ?_⟩ : H)) ?_ ?_ ?_
        · have hx' : π x = π g := (mem_filter.mp hx).2
          have : -g + x ∈ H := QuotientAddGroup.eq.mp hx'.symm
          simpa [sub_eq_add_neg, add_comm] using this
        · intro _ _; exact mem_univ _
        · intro x₁ _ x₂ _ h
          have : x₁ - g = x₂ - g := congrArg Subtype.val h
          exact sub_left_inj.mp this
        · intro h _
          refine ⟨h.1 + g, ?_, by simp⟩
          simp only [mem_filter, mem_univ, true_and]
          apply QuotientAddGroup.eq.mpr
          have hmem : -(h.1 + g) + g = -h.1 := by abel
          rw [hmem]
          exact H.neg_mem h.2
      rw [hbij, hd_eq]
  have hcoset_bound : ∀ c : G ⧸ H, 2 * (Y.filter (fun x : G => π x = c)).card ≤ d - 1 := by
    intro c
    let Yc := Y.filter (fun x : G => π x = c)
    let C := Finset.univ.filter (fun x : G => π x = c)
    have hYc_sub : Yc ⊆ C := fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have hshift_sub : Yc.image (· + Δ) ⊆ C := by
      intro y hy
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      simp only [C, mem_filter, mem_univ, true_and]
      have hx' : π x = c := (mem_filter.mp hx).2
      rw [← hx']
      apply QuotientAddGroup.eq.mpr
      have : -(x + Δ) + x = -Δ := by abel
      rw [this]
      exact H.neg_mem (AddSubgroup.mem_zmultiples Δ)
    have hdj : Disjoint Yc (Yc.image (· + Δ)) := by
      refine hdisj.mono (Finset.filter_subset _ _) ?_
      exact Finset.image_subset_image (Finset.filter_subset _ _)
    have hsum_le : Yc.card + (Yc.image (· + Δ)).card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint hdj]
      exact Finset.card_le_card (Finset.union_subset hYc_sub hshift_sub)
    have hinj_shift : (Yc.image (· + Δ)).card = Yc.card :=
      Finset.card_image_of_injective _ (fun x y h => add_right_cancel h)
    rw [hinj_shift, hcoset_card c] at hsum_le
    rcases hodd_d with ⟨m, hm⟩
    change 2 * Yc.card ≤ d - 1
    omega
  have hY_sum : Y.card = ∑ c : G ⧸ H, (Y.filter (fun x : G => π x = c)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp
    · intro c₁ _ c₂ _ hne
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro x h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have htot : 2 * Y.card ≤ q * (d - 1) := by
    rw [hY_sum, Finset.mul_sum]
    calc ∑ c : G ⧸ H, 2 * (Y.filter (fun x : G => π x = c)).card
        ≤ ∑ _c : G ⧸ H, (d - 1) := Finset.sum_le_sum (fun c _ => hcoset_bound c)
      _ = q * (d - 1) := by simp [q]
  have hqd : q * (d - 1) = Fintype.card G - q := by
    rw [hcard_eq, Nat.mul_sub_left_distrib, mul_one, mul_comm d q]
  omega

/-! ### 3. Universal Odd-Abelian `K_{2,b}` & `Book B_b` Zero-Density Barriers -/

/-- Parameterized positive rainbow density at palette size `m` (matches
`SlackOneZeroDensityBarriers.HasPositiveRainbowDensityAt`). -/
def HasPositiveRainbowDensityAt {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (m : ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ c : BalancedColoring (m * t + 1) m t,
      ε * ((m * t + 1 : ℕ) : ℝ) ^ v ≤ ((rainbowEmbeddings c H).card : ℝ)

/-- Every rainbow embedding of a graph containing a `K_{2,b}` (`2 * b > |G| - |G| / e`)
into `polygonBlowupColoring G s` MUST hit the apex `none` (`∞`). -/
theorem polygonBlowup_hits_apex_of_K2b {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) {e : ℕ} (he_pos : 0 < e) (hexp : ∀ g : G, e • g = 0)
    {s v b : ℕ} (_hs : 1 ≤ s) (hb : Fintype.card G - Fintype.card G / e < 2 * b)
    (H : SimpleGraph (Fin v))
    (u w : Fin v) (huw : u ≠ w) (leaf : Fin b ↪ Fin v)
    (hleaf_adj : ∀ i : Fin b, H.Adj u (leaf i) ∧ H.Adj w (leaf i))
    (g : Fin v → PolyVert G s) (_hg_inj : Function.Injective g)
    (hg_rain : ∀ x₁ y₁ x₂ y₂ : Fin v, H.Adj x₁ y₁ → H.Adj x₂ y₂ →
      polyColRaw s (g x₁) (g y₁) = polyColRaw s (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂)) :
    ∃ x : Fin v, g x = none := by
  by_contra hno
  push Not at hno
  have hget : ∀ x : Fin v, ∃ ai : G × Fin s, g x = some ai := fun x => by
    cases hx : g x with
    | none => exact False.elim (hno x hx)
    | some ai => exact ⟨ai, rfl⟩
  rcases hget u with ⟨⟨a₀, i₀⟩, hu_eq⟩
  rcases hget w with ⟨⟨b₀, j₀⟩, hw_eq⟩
  have hL : ∀ i : Fin b, ∃ ai : G × Fin s, g (leaf i) = some ai := fun i => hget (leaf i)
  choose lf hlf_eq using hL
  let Δ : G := b₀ - a₀
  have hΔ_ne : Δ ≠ 0 := by
    intro hΔ0
    have hab : a₀ = b₀ := (sub_eq_zero.mp hΔ0).symm
    have hb_pos : 0 < b := by omega
    let i : Fin b := ⟨0, hb_pos⟩
    have hcol : polyColRaw s (g u) (g (leaf i)) = polyColRaw s (g w) (g (leaf i)) := by
      rw [hu_eq, hw_eq, hlf_eq i, polyColRaw, polyColRaw, hab]
    have hs_eq := hg_rain u (leaf i) w (leaf i) (hleaf_adj i).1 (hleaf_adj i).2 hcol
    rw [Sym2.eq_iff] at hs_eq
    rcases hs_eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact huw h1
    · exact H.ne_of_adj (hleaf_adj i).1 h1
  -- Distinct leaves must have distinct `G`-labels (else edges to `u` share color!).
  have hlf_inj : Function.Injective (fun i : Fin b => (lf i).1) := by
    intro i j hij
    dsimp only at hij
    have hcol : polyColRaw s (g u) (g (leaf i)) = polyColRaw s (g u) (g (leaf j)) := by
      rw [hu_eq, hlf_eq i, hlf_eq j, polyColRaw, polyColRaw, hij]
    have hs_eq := hg_rain u (leaf i) u (leaf j) (hleaf_adj i).1 (hleaf_adj j).1 hcol
    rw [Sym2.eq_iff] at hs_eq
    rcases hs_eq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact leaf.injective h2
    · exfalso; exact H.ne_of_adj (hleaf_adj j).1 h1
  let Y : Finset G := Finset.univ.image (fun i : Fin b => (lf i).1)
  have hY_card : Y.card = b := by
    rw [Finset.card_image_of_injective _ hlf_inj, Finset.card_univ, Fintype.card_fin]
  have hdisj : Disjoint Y (Y.image (· + Δ)) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases mem_image.mp hy1 with ⟨j, _, rfl⟩
    rcases mem_image.mp hy2 with ⟨z, hz, hz_eq⟩
    rcases mem_image.mp hz with ⟨i, _, rfl⟩
    have hcol : polyColRaw s (g u) (g (leaf j)) = polyColRaw s (g w) (g (leaf i)) := by
      rw [hu_eq, hw_eq, hlf_eq j, hlf_eq i, polyColRaw, polyColRaw]
      have h1 : a₀ + (lf j).1 = a₀ + ((lf i).1 + (b₀ - a₀)) := by rw [hz_eq]
      rw [h1]; abel
    have hs_eq := hg_rain u (leaf j) w (leaf i) (hleaf_adj j).1 (hleaf_adj i).2 hcol
    rw [Sym2.eq_iff] at hs_eq
    rcases hs_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact huw h1
    · have : g u = g (leaf i) := congrArg g h1
      have : g w = g (leaf j) := congrArg g h2.symm
      exact H.ne_of_adj (hleaf_adj i).1 h1
  have hub := card_disjoint_add_shift_le hodd he_pos hexp hΔ_ne hdisj
  rw [hY_card] at hub
  omega

/-- Transport `rainbowEmbeddings` along `castBC`. -/
private def castBC {m₁ m₂ t : ℕ} (h : m₁ = m₂)
    (c : BalancedColoring (m₂ * t + 1) m₂ t) : BalancedColoring (m₁ * t + 1) m₁ t :=
  h ▸ c

private lemma card_rainbowEmbeddings_castBC {m₁ m₂ t v : ℕ} (h : m₁ = m₂)
    (c : BalancedColoring (m₂ * t + 1) m₂ t) (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] :
    (rainbowEmbeddings (castBC h c) H).card = (rainbowEmbeddings c H).card := by
  subst h; rfl

/-- If every rainbow embedding of `H` in `polygonBlowupColoring G s` hits the apex `none`,
then `#(rainbowEmbeddings) ≤ v * (|G| * s + 1)^(v - 1)`. -/
theorem card_rainbowEmbeddings_le_of_hits_apex {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hodd : Odd (Fintype.card G)) {s v : ℕ} (hs : 1 ≤ s) (_hv : 1 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hhits : ∀ g : Fin v → PolyVert G s, Function.Injective g →
      (∀ x₁ y₁ x₂ y₂ : Fin v, H.Adj x₁ y₁ → H.Adj x₂ y₂ →
        polyColRaw s (g x₁) (g y₁) = polyColRaw s (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂)) →
      ∃ x : Fin v, g x = none) :
    (rainbowEmbeddings (polygonBlowupColoring G hodd s hs) H).card ≤
      v * (Fintype.card G * s + 1) ^ (v - 1) := by
  classical
  let n := Fintype.card G * s + 1
  let eV := vertEquiv G s
  let eC := colEquiv G
  let apex : Fin n := eV.symm none
  have hsub : rainbowEmbeddings (polygonBlowupColoring G hodd s hs) H ⊆
      Finset.univ.biUnion (fun x : Fin v =>
        Finset.univ.filter (fun f : Fin v → Fin n => f x = apex)) := by
    intro f hf
    simp only [rainbowEmbeddings, mem_filter, mem_univ, true_and] at hf
    rcases hf with ⟨hfinj, hfrain⟩
    let g : Fin v → PolyVert G s := fun x => eV (f x)
    have hginj : Function.Injective g := eV.injective.comp hfinj
    have hgrain : ∀ x₁ y₁ x₂ y₂ : Fin v, H.Adj x₁ y₁ → H.Adj x₂ y₂ →
        polyColRaw s (g x₁) (g y₁) = polyColRaw s (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂) :=
      fun x₁ y₁ x₂ y₂ ha₁ ha₂ hc => hfrain x₁ y₁ x₂ y₂ ha₁ ha₂ (congrArg eC hc)
    rcases hhits g hginj hgrain with ⟨x, hx⟩
    refine mem_biUnion.mpr ⟨x, mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    exact eV.injective (by simpa [g, apex] using hx)
  calc (rainbowEmbeddings (polygonBlowupColoring G hodd s hs) H).card
      ≤ (Finset.univ.biUnion (fun x : Fin v =>
          Finset.univ.filter (fun f : Fin v → Fin n => f x = apex))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ x : Fin v, (Finset.univ.filter (fun f : Fin v → Fin n => f x = apex)).card :=
        Finset.card_biUnion_le
    _ = ∑ _x : Fin v, n ^ (v - 1) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have hbij : (Finset.univ.filter (fun f : Fin v → Fin n => f x = apex)).card =
            Fintype.card ({y : Fin v // y ≠ x} → Fin n) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun f _ => fun y => f y.1) (fun _ _ => mem_univ _) ?_ ?_
          · intro f₁ hf₁ f₂ hf₂ h
            funext y
            by_cases hy : y = x
            · subst hy; exact (mem_filter.mp hf₁).2.trans (mem_filter.mp hf₂).2.symm
            · exact congrFun h ⟨y, hy⟩
          · intro g _
            refine ⟨fun y => if hy : y = x then apex else g ⟨y, hy⟩, ?_, ?_⟩
            · simp [mem_filter]
            · funext ⟨y, hy⟩; simp [hy]
        rw [hbij, Fintype.card_fun, Fintype.card_fin]
        have hrest : Fintype.card {y : Fin v // y ≠ x} = v - 1 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
        rw [hrest]
    _ = v * n ^ (v - 1) := by simp

/-- **Universal Odd-Abelian Zero-Density Barrier (Arbitrary Slack `m = |G|`).** -/
theorem not_hasPositiveRainbowDensityAt_of_K2b_oddAbelian
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (hodd : Odd (Fintype.card G)) {e : ℕ} (he_pos : 0 < e) (hexp : ∀ g : G, e • g = 0)
    {v b : ℕ} (hv : 1 ≤ v) (hb : Fintype.card G - Fintype.card G / e < 2 * b)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (u w : Fin v) (huw : u ≠ w) (leaf : Fin b ↪ Fin v)
    (hleaf_adj : ∀ i : Fin b, H.Adj u (leaf i) ∧ H.Adj w (leaf i)) :
    ¬ HasPositiveRainbowDensityAt H (Fintype.card G) := by
  rintro ⟨ε, hε, t₀, ht₀⟩
  obtain ⟨s0, hs0⟩ := exists_nat_gt ((v : ℝ) / ε)
  let s := max 1 (max t₀ s0)
  have hs1 : 1 ≤ s := le_max_left _ _
  have ht_ge : t₀ ≤ s := le_trans (le_max_left _ _) (le_max_right _ _)
  have hs_ge : s0 ≤ s := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := Fintype.card G * s + 1
  have hlb : ε * (n : ℝ) ^ v ≤
      ((rainbowEmbeddings (polygonBlowupColoring G hodd s hs1) H).card : ℝ) :=
    ht₀ s ht_ge (polygonBlowupColoring G hodd s hs1)
  have hub_nat := card_rainbowEmbeddings_le_of_hits_apex hodd hs1 hv H
    (fun g hgi hgr => polygonBlowup_hits_apex_of_K2b hodd he_pos hexp hs1 hb H u w huw leaf hleaf_adj g hgi hgr)
  have hub : ((rainbowEmbeddings (polygonBlowupColoring G hodd s hs1) H).card : ℝ) ≤
      (v : ℝ) * (n : ℝ) ^ (v - 1) := by exact_mod_cast hub_nat
  have hpow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have hpos : (0 : ℝ) < (n : ℝ) ^ (v - 1) := by
    have : 0 < n := by omega
    positivity
  have hεn : ε * (n : ℝ) ≤ (v : ℝ) := by
    have hcomb := le_trans hlb hub
    rw [hpow] at hcomb
    nlinarith
  have hsn : (s : ℝ) < (n : ℝ) := by
    have : s < Fintype.card G * s + 1 := by
      have : 1 ≤ Fintype.card G := Fintype.card_pos
      nlinarith
    exact_mod_cast this
  have hlt : (v : ℝ) < ε * (s : ℝ) := by
    have h3 : (v : ℝ) / ε < (s : ℝ) := lt_of_lt_of_le hs0 (by exact_mod_cast hs_ge)
    have := (div_lt_iff₀ hε).mp h3
    linarith
  nlinarith

/-- Edge count of `graphBook b` is `2 * b + 1`. -/
lemma card_edges_graphBook (b : ℕ) : (graphBook b).edgeFinset.card = 2 * b + 1 := by
  have hdeg : ∀ u : Fin (2 + b), (graphBook b).degree u =
      if u.val < 2 then b + 1 else 2 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hu : u.val < 2
    · simp only [hu, ↓reduceIte]
      have hset : (graphBook b).neighborFinset u = Finset.univ.erase u := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [graphBook, mem_erase, mem_univ, and_true]
        exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl hu⟩⟩
      rw [hset, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [hu, ↓reduceIte]
      have hset : (graphBook b).neighborFinset u = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
        ext v
        rw [SimpleGraph.mem_neighborFinset]
        simp only [graphBook, mem_insert, mem_singleton]
        constructor
        · rintro ⟨_, h⟩
          rcases h with h1 | h2
          · omega
          · by_cases hv0 : v.val = 0
            · left; exact Fin.ext hv0
            · right; exact Fin.ext (show v.val = 1 by omega)
        · rintro (rfl | rfl)
          · exact ⟨fun h => hu (by rw [h]; simp), Or.inr (by simp)⟩
          · exact ⟨fun h => hu (by rw [h]; simp), Or.inr (by simp)⟩
      rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by simp))]
  have hsum := (graphBook b).sum_degrees_eq_twice_card_edges
  simp_rw [hdeg] at hsum
  have hcalc : ∑ u : Fin (2 + b), (if u.val < 2 then b + 1 else 2) = 2 * (2 * b + 1) := by
    let A : Finset (Fin (2 + b)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    rw [← Finset.sum_add_sum_compl A]
    have hA : ∑ u ∈ A, (if u.val < 2 then b + 1 else 2) = 2 * (b + 1) := by
      rw [Finset.sum_pair (Fin.ne_of_val_ne (by simp))]; simp; ring
    have hAc : ∑ u ∈ Aᶜ, (if u.val < 2 then b + 1 else 2) = 2 * b := by
      have : ∀ u ∈ Aᶜ, (if u.val < 2 then b + 1 else 2) = 2 := by
        intro u hu
        simp only [A, mem_compl, mem_insert, mem_singleton, not_or] at hu
        have h0 : u.val ≠ 0 := fun h => hu.1 (Fin.ext h)
        have h1 : u.val ≠ 1 := fun h => hu.2 (Fin.ext h)
        have : ¬ u.val < 2 := by omega
        simp [this]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      have hcardA : A.card = 2 := Finset.card_pair (Fin.ne_of_val_ne (by simp))
      have hcardAc : Aᶜ.card = b := by
        rw [Finset.card_compl, Fintype.card_fin, hcardA]; omega
      rw [hcardAc]; ring
    rw [hA, hAc]; ring
  omega

/-- **Infinite Non-Squarefree Zero-Slack Book Barrier:**
For EVERY odd prime `p` and odd `r ≥ 1`, letting `m = p^2 * r` and `b = (m - 1) / 2`
(so `e(B_b) = 2b + 1 = m`, exact zero slack), `B_b` does NOT have positive rainbow density!
Covers `m = 9, 25, 27, 45, 49, 63, 75, 81, 99, ...` (including composite non-prime-powers). -/
theorem not_hasPositiveRainbowDensity_graphBook_nonSquarefree
    {p r : ℕ} [Fact p.Prime] (hp : p % 2 = 1) (hr : r % 2 = 1) :
    ¬ HasPositiveRainbowDensity (graphBook ((p ^ 2 * r - 1) / 2)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hp_ge3 : 3 ≤ p := by
    have := (Fact.out : p.Prime).two_le; omega
  have hr_pos : 0 < r := by omega
  have : NeZero p := ⟨by omega⟩
  have : NeZero r := ⟨by omega⟩
  let G := ZMod p × ZMod p × ZMod r
  let b := (p ^ 2 * r - 1) / 2
  have hcardG : Fintype.card G = p ^ 2 * r := by
    simp [G, ZMod.card]; ring
  have hm_odd : (p ^ 2 * r) % 2 = 1 := by
    have hp2 : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp]
    rw [pow_two, Nat.mul_mod, hp2, hr]
  have hm_ge3 : 3 ≤ p ^ 2 * r := by
    calc 3 ≤ p := hp_ge3
      _ = p * 1 * 1 := by ring
      _ ≤ p * p * r := Nat.mul_le_mul (Nat.mul_le_mul_left p (by omega)) hr_pos
      _ = p ^ 2 * r := by ring
  have hoddG : Odd (Fintype.card G) := by
    rw [hcardG]
    exact ⟨(p ^ 2 * r - 1) / 2, by omega⟩
  have hexp : ∀ g : G, (p * r) • g = 0 := fun ⟨x, y, z⟩ => by
    apply Prod.ext
    · change (p * r) • x = 0
      rw [mul_comm p r, mul_nsmul', show p • x = 0 from by simp [nsmul_eq_mul], smul_zero]
    · apply Prod.ext
      · change (p * r) • y = 0
        rw [mul_comm p r, mul_nsmul', show p • y = 0 from by simp [nsmul_eq_mul], smul_zero]
      · change (p * r) • z = 0
        rw [mul_nsmul', show r • z = 0 from by simp [nsmul_eq_mul], smul_zero]
  have hdiv : Fintype.card G / (p * r) = p := by
    rw [hcardG, show p ^ 2 * r = (p * r) * p by ring, Nat.mul_div_right p (by positivity)]
  have hb_gt : Fintype.card G - Fintype.card G / (p * r) < 2 * b := by
    rw [hdiv, hcardG]
    have h2b : 2 * b = p ^ 2 * r - 1 := by dsimp [b]; omega
    omega
  have he_eq : (graphBook b).edgeFinset.card = Fintype.card G := by
    rw [card_edges_graphBook, hcardG]
    have h2b : 2 * b = p ^ 2 * r - 1 := by dsimp [b]; omega
    omega
  have hnotAt := not_hasPositiveRainbowDensityAt_of_K2b_oddAbelian
    hoddG (e := p * r) (by positivity) hexp (by omega) hb_gt (graphBook b)
    ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by simp))
    ⟨fun i => ⟨2 + i.val, by omega⟩, fun i j h => Fin.ext (by
      have := congrArg Fin.val h; dsimp at this; omega)⟩
    (fun i => ⟨⟨Fin.ne_of_val_ne (show 0 ≠ 2 + i.val by omega), Or.inl (by simp)⟩,
               ⟨Fin.ne_of_val_ne (show 1 ≠ 2 + i.val by omega), Or.inl (by simp)⟩⟩)
  rintro ⟨ε, hε, t₀, ht₀⟩
  apply hnotAt
  refine ⟨ε, hε, t₀, fun t ht c => ?_⟩
  have h0 := ht₀ t ht (castBC he_eq c)
  rw [card_rainbowEmbeddings_castBC] at h0
  rw [he_eq] at h0
  exact h0

/-- Concrete composite non-prime-power corollary: `B_{22}` (`m = 45 = 3^2 * 5`, zero slack). -/
theorem not_hasPositiveRainbowDensity_B22 : ¬ HasPositiveRainbowDensity (graphBook 22) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_hasPositiveRainbowDensity_graphBook_nonSquarefree (p := 3) (r := 5) (by decide) (by decide)

/-- Concrete composite non-prime-power corollary: `B_{31}` (`m = 63 = 3^2 * 7`, zero slack). -/
theorem not_hasPositiveRainbowDensity_B31 : ¬ HasPositiveRainbowDensity (graphBook 31) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact not_hasPositiveRainbowDensity_graphBook_nonSquarefree (p := 3) (r := 7) (by decide) (by decide)

/-- Concrete composite non-prime-power corollary: `B_{37}` (`m = 75 = 5^2 * 3`, zero slack). -/
theorem not_hasPositiveRainbowDensity_B37 : ¬ HasPositiveRainbowDensity (graphBook 37) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_hasPositiveRainbowDensity_graphBook_nonSquarefree (p := 5) (r := 3) (by decide) (by decide)

/-! ### 4. Direct Zero-Copy Disproof of `Book B_b` on `PolygonBlowup(𝔽_7^d, s)` (`d ≥ 2`) -/

/-- **5-Line `∞`-Spine 3-Orbit Lemma in `𝔽_7^d`:**
For any `X ⊆ 𝔽_7^d \ {0}` disjoint from `(4 : ZMod 7) • X`, we have `3 * |X| ≤ 7^d - 1`.
Proof: multiplication by `4` has order `3` on `𝔽_7^d \ {0}` (`4^3 = 1`, `4 ≠ 1`). -/
theorem card_disjoint_four_smul_F7d_le (d : ℕ) {X : Finset (Fin d → ZMod 7)}
    (h0 : (0 : Fin d → ZMod 7) ∉ X)
    (hdisj : Disjoint X (X.image (fun x => (4 : ZMod 7) • x))) :
    3 * X.card ≤ 7 ^ d - 1 := by
  let f : (Fin d → ZMod 7) → (Fin d → ZMod 7) := fun x => (4 : ZMod 7) • x
  have hf_inj : Function.Injective f := fun x y h => by
    funext i
    have hi : (4 : ZMod 7) * x i = (4 : ZMod 7) * y i := congrFun h i
    have h2 : (2 : ZMod 7) * ((4 : ZMod 7) * x i) = (2 : ZMod 7) * ((4 : ZMod 7) * y i) :=
      congrArg ((2 : ZMod 7) * ·) hi
    simpa [← mul_assoc, show (2 : ZMod 7) * 4 = 1 by decide] using h2
  have hfff : ∀ x, f (f (f x)) = x := fun x => by
    funext i; simp [f, smul_eq_mul, ← mul_assoc, show (4 : ZMod 7) * 4 * 4 = 1 by decide]
  let X1 := X.image f
  let X2 := X1.image f
  have hd01 : Disjoint X X1 := hdisj
  have hd12 : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    rcases mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases mem_image.mp h2 with ⟨y, hy, hy_eq⟩
    have hyx : y = x := hf_inj hy_eq
    subst hyx
    exact Finset.disjoint_left.mp hdisj hx hy
  have hd02 : Disjoint X X2 := by
    rw [Finset.disjoint_left]
    intro z hz0 hz2
    rcases mem_image.mp hz2 with ⟨y, hy, rfl⟩
    rcases mem_image.mp hy with ⟨x, hx, rfl⟩
    have hfx : f (f (f x)) ∈ X1 := mem_image.mpr ⟨f (f x), hz0, rfl⟩
    rw [hfff x] at hfx
    exact Finset.disjoint_left.mp hdisj hx hfx
  have h01 : X1.card = X.card := Finset.card_image_of_injective _ hf_inj
  have h02 : X2.card = X.card := by
    rw [Finset.card_image_of_injective _ hf_inj, h01]
  have hsub : X ∪ X1 ∪ X2 ⊆ Finset.univ.erase 0 := by
    intro z hz
    refine mem_erase.mpr ⟨?_, mem_univ _⟩
    rintro rfl
    rcases mem_union.mp hz with h01' | h2'
    · rcases mem_union.mp h01' with h | h1'
      · exact h0 h
      · rcases mem_image.mp h1' with ⟨x, hx, hx0⟩
        exact h0 (by rw [← hf_inj (hx0.trans (by simp [f] : (0 : Fin d → ZMod 7) = f 0))]; exact hx)
    · rcases mem_image.mp h2' with ⟨y, hy, hy0⟩
      rcases mem_image.mp hy with ⟨x, hx, rfl⟩
      have : x = 0 := hf_inj (hf_inj (hy0.trans (by simp [f] : (0 : Fin d → ZMod 7) = f 0)))
      exact h0 (this ▸ hx)
  have hcard_le := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩),
    Finset.card_union_of_disjoint hd01, h01, h02,
    Finset.card_erase_of_mem (mem_univ _), Finset.card_univ] at hcard_le
  have hcardF : Fintype.card (Fin d → ZMod 7) = 7 ^ d := by simp [ZMod.card]
  rw [hcardF] at hcard_le
  omega

/-- **Direct Zero-Copy Disproof:** For ALL `d ≥ 2`, ALL `s ≥ 1`, and ALL
`b ≥ 3 * 7^(d-1) + 2`, `polygonBlowupColoring (Fin d → ZMod 7) s` contains
**ZERO rainbow copies of `graphBook b`**. -/
theorem polygonBlowup_F7d_no_graphBook {d s b : ℕ} (hd : 2 ≤ d) (hs : 1 ≤ s)
    (hb : 3 * 7 ^ (d - 1) + 2 ≤ b) :
    ¬ HasRainbow (polygonBlowupColoring (Fin d → ZMod 7)
        (by
          have : Fintype.card (Fin d → ZMod 7) = 7 ^ d := by simp [ZMod.card]
          rw [this]
          exact Odd.pow (by decide)) s hs) (graphBook b) := by
  let G := Fin d → ZMod 7
  have hcardG : Fintype.card G = 7 ^ d := by simp [G, ZMod.card]
  have hoddG : Odd (Fintype.card G) := by rw [hcardG]; exact Odd.pow (by decide)
  have hexp : ∀ g : G, (7 : ℕ) • g = 0 := fun g => by
    funext i; change (7 : ℕ) • g i = 0
    rw [nsmul_eq_mul, show ((7 : ℕ) : ZMod 7) = 0 by decide, zero_mul]
  have hdiv : Fintype.card G / 7 = 7 ^ (d - 1) := by
    rw [hcardG, show 7 ^ d = 7 * 7 ^ (d - 1) by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]]
    exact Nat.mul_div_right _ (by decide)
  rintro ⟨f, hfrain⟩
  let eV := vertEquiv G s
  let eC := colEquiv G
  let g : Fin (2 + b) → PolyVert G s := fun x => eV (f x)
  have hginj : Function.Injective g := eV.injective.comp f.injective
  have hgrain : ∀ x₁ y₁ x₂ y₂ : Fin (2 + b), (graphBook b).Adj x₁ y₁ → (graphBook b).Adj x₂ y₂ →
      polyColRaw s (g x₁) (g y₁) = polyColRaw s (g x₂) (g y₂) → s(x₁, y₁) = s(x₂, y₂) :=
    fun x₁ y₁ x₂ y₂ ha₁ ha₂ hc => hfrain ha₁ ha₂ (congrArg eC hc)
  let u : Fin (2 + b) := ⟨0, by omega⟩
  let w : Fin (2 + b) := ⟨1, by omega⟩
  have huw : u ≠ w := Fin.ne_of_val_ne (by simp [u, w])
  have hleaf_adj : ∀ i : Fin b,
      (graphBook b).Adj u ⟨2 + i.val, by omega⟩ ∧ (graphBook b).Adj w ⟨2 + i.val, by omega⟩ :=
    fun i => ⟨⟨Fin.ne_of_val_ne (by dsimp [u]; omega), Or.inl (by simp [u])⟩,
              ⟨Fin.ne_of_val_ne (by dsimp [w]; omega), Or.inl (by simp [w])⟩⟩
  by_cases hspine : g u = none ∨ g w = none
  · -- Case 2: `∞ ∈ {g u, g w}` → `3 * b ≤ 7^d - 1`, contradicting `b ≥ 3 * 7^(d-1) + 2`.
    have hcase : ∀ x₀ x₁ : Fin (2 + b), x₀ ≠ x₁ → g x₀ = none →
        (∀ i : Fin b, (graphBook b).Adj x₀ ⟨2 + i.val, by omega⟩ ∧
          (graphBook b).Adj x₁ ⟨2 + i.val, by omega⟩) →
        (graphBook b).Adj x₀ x₁ → False := by
      intro x₀ x₁ hx01 hg0 hla hspine_adj
      rcases (show ∃ ai : G × Fin s, g x₁ = some ai from by
        cases h : g x₁ with
        | none => exact False.elim (hx01 (hginj (hg0.trans h.symm)))
        | some ai => exact ⟨ai, rfl⟩) with ⟨⟨a₀, i₀⟩, hg1⟩
      have hL : ∀ i : Fin b, ∃ ai : G × Fin s, g ⟨2 + i.val, by omega⟩ = some ai := fun i => by
        cases h : g ⟨2 + i.val, by omega⟩ with
        | none =>
          exact False.elim ((graphBook b).ne_of_adj (hla i).1 (hginj (hg0.trans h.symm)))
        | some ai => exact ⟨ai, rfl⟩
      choose lf hlf using hL
      let xval : Fin b → G := fun i => (lf i).1 - a₀
      have h0 : ∀ i : Fin b, xval i ≠ 0 := by
        intro i hi
        have heq_a : (lf i).1 = a₀ := sub_eq_zero.mp hi
        have hcol : polyColRaw s (g x₀) (g ⟨2 + i.val, by omega⟩) = polyColRaw s (g x₀) (g x₁) := by
          rw [hg0, hg1, hlf i, polyColRaw, polyColRaw, heq_a]
        have hs' := hgrain x₀ ⟨2 + i.val, by omega⟩ x₀ x₁ (hla i).1 hspine_adj hcol
        rw [Sym2.eq_iff] at hs'
        rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact (graphBook b).ne_of_adj (hla i).2 h2.symm
        · exact hx01 h1
      have hinj_x : Function.Injective xval := by
        intro i j hij
        have heq_a : (lf i).1 = (lf j).1 := sub_left_inj.mp hij
        have hcol : polyColRaw s (g x₁) (g ⟨2 + i.val, by omega⟩) =
            polyColRaw s (g x₁) (g ⟨2 + j.val, by omega⟩) := by
          rw [hg1, hlf i, hlf j, polyColRaw, polyColRaw, heq_a]
        have hs' := hgrain x₁ ⟨2 + i.val, by omega⟩ x₁ ⟨2 + j.val, by omega⟩
          (hla i).2 (hla j).2 hcol
        rw [Sym2.eq_iff] at hs'
        rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega)
        · exact False.elim ((graphBook b).ne_of_adj (hla j).2 h1)
      let X : Finset G := Finset.univ.image xval
      have hX_card : X.card = b := by
        rw [Finset.card_image_of_injective _ hinj_x, Finset.card_univ, Fintype.card_fin]
      have h0_not : (0 : G) ∉ X := by
        intro hmem; rcases mem_image.mp hmem with ⟨i, _, hi⟩; exact h0 i hi
      have hdisj4 : Disjoint X (X.image (fun x => (4 : ZMod 7) • x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases mem_image.mp hy1 with ⟨j, _, rfl⟩
        rcases mem_image.mp hy2 with ⟨z, hz, hz_eq⟩
        rcases mem_image.mp hz with ⟨i, _, rfl⟩
        have h2x : (lf i).1 = (lf j).1 + (lf j).1 - a₀ := by
          funext k
          have hk := congrFun hz_eq k
          change (4 : ZMod 7) * ((lf i).1 k - a₀ k) = (lf j).1 k - a₀ k at hk
          have h2 : (2 : ZMod 7) * ((4 : ZMod 7) * ((lf i).1 k - a₀ k)) =
              (2 : ZMod 7) * ((lf j).1 k - a₀ k) := congrArg ((2 : ZMod 7) * ·) hk
          have hmul : (2 : ZMod 7) * 4 = 1 := by decide
          rw [← mul_assoc, hmul, one_mul] at h2
          change (lf i).1 k = (lf j).1 k + (lf j).1 k - a₀ k
          linear_combination h2
        have hcol : polyColRaw s (g x₀) (g ⟨2 + j.val, by omega⟩) =
            polyColRaw s (g x₁) (g ⟨2 + i.val, by omega⟩) := by
          rw [hg0, hg1, hlf j, hlf i, polyColRaw, polyColRaw, h2x]
          abel
        have hs' := hgrain x₀ ⟨2 + j.val, by omega⟩ x₁ ⟨2 + i.val, by omega⟩
          (hla j).1 (hla i).2 hcol
        rw [Sym2.eq_iff] at hs'
        rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hx01 h1
        · exact (graphBook b).ne_of_adj (hla i).1 h1
      have hub := card_disjoint_four_smul_F7d_le d h0_not hdisj4
      rw [hX_card] at hub
      have hpow : 7 ^ d = 7 * 7 ^ (d - 1) := by
        conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
      rw [hpow] at hub
      omega
    rcases hspine with hgu | hgw
    · exact hcase u w huw hgu hleaf_adj ⟨huw, Or.inl (by simp [u])⟩
    · exact hcase w u huw.symm hgw (fun i => (hleaf_adj i).symm) ⟨huw.symm, Or.inl (by simp [w])⟩
  · -- Case 1: `∞ ∉ {g u, g w}` → at most 1 leaf at `∞`, remaining `≥ b - 1` leaves give `Y` with `2|Y| ≤ 6 * 7^(d-1)`.
    push Not at hspine
    rcases (show ∃ ai : G × Fin s, g u = some ai from by
      cases h : g u with | none => exact absurd h hspine.1 | some ai => exact ⟨ai, rfl⟩) with ⟨⟨a₀, i₀⟩, hgu⟩
    rcases (show ∃ ai : G × Fin s, g w = some ai from by
      cases h : g w with | none => exact absurd h hspine.2 | some ai => exact ⟨ai, rfl⟩) with ⟨⟨b₀, j₀⟩, hgw⟩
    let S : Finset (Fin b) := Finset.univ.filter (fun i : Fin b => g ⟨2 + i.val, by omega⟩ ≠ none)
    have hS_card : b - 1 ≤ S.card := by
      let B : Finset (Fin b) := Finset.univ.filter (fun i : Fin b => g ⟨2 + i.val, by omega⟩ = none)
      have hB_le : B.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
        have := hginj ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
        exact Fin.ext (by have := congrArg Fin.val this; dsimp at this; omega)
      have hpart : S.card + B.card = b := by
        have hdj : Disjoint S B := by
          rw [Finset.disjoint_left]; intro i h1 h2
          exact (mem_filter.mp h1).2 (mem_filter.mp h2).2
        have hun : S ∪ B = Finset.univ := by
          ext i; simp only [S, B, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact ne_or_eq _ _
        rw [← Finset.card_union_of_disjoint hdj, hun, Finset.card_univ, Fintype.card_fin]
      omega
    have hgetL : ∀ i : S, ∃ ai : G × Fin s, g ⟨2 + i.1.val, by omega⟩ = some ai := fun i => by
      cases h : g ⟨2 + i.1.val, by omega⟩ with
      | none => exact absurd h (mem_filter.mp i.2).2
      | some ai => exact ⟨ai, rfl⟩
    choose lf hlf using hgetL
    let Δ : G := b₀ - a₀
    have hΔ_ne : Δ ≠ 0 := by
      intro hΔ0
      have hab : a₀ = b₀ := (sub_eq_zero.mp hΔ0).symm
      have hS_pos : 0 < S.card := by
        have : 1 ≤ 7 ^ (d - 1) := Nat.one_le_pow _ _ (by decide)
        omega
      rcases Finset.card_pos.mp hS_pos with ⟨i, hi⟩
      have hcol : polyColRaw s (g u) (g ⟨2 + i.val, by omega⟩) =
          polyColRaw s (g w) (g ⟨2 + i.val, by omega⟩) := by
        rw [hgu, hgw, hlf ⟨i, hi⟩, polyColRaw, polyColRaw, hab]
      have hs' := hgrain u ⟨2 + i.val, by omega⟩ w ⟨2 + i.val, by omega⟩
        (hleaf_adj i).1 (hleaf_adj i).2 hcol
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huw h1
      · exact (graphBook b).ne_of_adj (hleaf_adj i).1 h1
    have hlf_inj : Function.Injective (fun i : S => (lf i).1) := by
      intro i j hij
      dsimp only at hij
      have hcol : polyColRaw s (g u) (g ⟨2 + i.1.val, by omega⟩) =
          polyColRaw s (g u) (g ⟨2 + j.1.val, by omega⟩) := by
        rw [hgu, hlf i, hlf j, polyColRaw, polyColRaw, hij]
      have hs' := hgrain u ⟨2 + i.1.val, by omega⟩ u ⟨2 + j.1.val, by omega⟩
        (hleaf_adj i.1).1 (hleaf_adj j.1).1 hcol
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact Subtype.ext (Fin.ext (by have := congrArg Fin.val h2; dsimp at this; omega))
      · exact False.elim ((graphBook b).ne_of_adj (hleaf_adj j.1).1 h1)
    let Y : Finset G := Finset.univ.image (fun i : S => (lf i).1)
    have hY_card : Y.card = S.card := by
      rw [Finset.card_image_of_injective _ hlf_inj, Finset.card_univ, Fintype.card_coe]
    have hdisj : Disjoint Y (Y.image (· + Δ)) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases mem_image.mp hy1 with ⟨j, _, rfl⟩
      rcases mem_image.mp hy2 with ⟨z, hz, hz_eq⟩
      rcases mem_image.mp hz with ⟨i, _, rfl⟩
      have hcol : polyColRaw s (g u) (g ⟨2 + j.1.val, by omega⟩) =
          polyColRaw s (g w) (g ⟨2 + i.1.val, by omega⟩) := by
        rw [hgu, hgw, hlf j, hlf i, polyColRaw, polyColRaw]
        have h1 : a₀ + (lf j).1 = a₀ + ((lf i).1 + (b₀ - a₀)) := by rw [hz_eq]
        rw [h1]; abel
      have hs' := hgrain u ⟨2 + j.1.val, by omega⟩ w ⟨2 + i.1.val, by omega⟩
        (hleaf_adj j.1).1 (hleaf_adj i.1).2 hcol
      rw [Sym2.eq_iff] at hs'
      rcases hs' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact huw h1
      · exact (graphBook b).ne_of_adj (hleaf_adj i.1).1 h1
    have hub := card_disjoint_add_shift_le hoddG (e := 7) (by decide) hexp hΔ_ne hdisj
    rw [hY_card, hdiv, hcardG] at hub
    have hpow : 7 ^ d = 7 * 7 ^ (d - 1) := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
    rw [hpow] at hub
    omega

/-- **Linear-Slack Disproof of `Book B_b` (`m_0(B_b) > 7^d` for ALL `d ≥ 2, b ≥ 3·7^(d-1) + 2`).** -/
theorem not_hasBalancedRainbowPropertyAt_graphBook_F7d {d b : ℕ} (hd : 2 ≤ d)
    (hb : 3 * 7 ^ (d - 1) + 2 ≤ b) :
    ¬ HasBalancedRainbowPropertyAt (graphBook b) (7 ^ d) := by
  rintro ⟨t₀, ht₀⟩
  let s := max t₀ 1
  have hs1 : 1 ≤ s := le_max_right _ _
  have hcardG : Fintype.card (Fin d → ZMod 7) = 7 ^ d := by simp [ZMod.card]
  have hoddG : Odd (Fintype.card (Fin d → ZMod 7)) := by rw [hcardG]; exact Odd.pow (by decide)
  have hcs := ht₀ s (le_max_left _ _) (castBC hcardG.symm (polygonBlowupColoring (Fin d → ZMod 7) hoddG s hs1))
  have hcs' : HasRainbow (polygonBlowupColoring (Fin d → ZMod 7) hoddG s hs1) (graphBook b) := by
    have : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (c : BalancedColoring (m₂ * s + 1) m₂ s),
        HasRainbow (castBC h c) (graphBook b) → HasRainbow c (graphBook b) := by
      intro m₁ m₂ h c hr; subst h; exact hr
    exact this hcardG.symm _ hcs
  exact polygonBlowup_F7d_no_graphBook hd hs1 hb hcs'

/-- **Infinite Zero-Slack Book Disproof Family (`∀ d ≥ 2`, `b = (7^d - 1)/2`, `m = 7^d`).** -/
theorem not_hasBalancedRainbowProperty_graphBook_F7d (d : ℕ) (hd : 2 ≤ d) :
    ¬ HasBalancedRainbowProperty (graphBook ((7 ^ d - 1) / 2)) := by
  have hpow : 7 ^ d = 7 * 7 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
  have h7 : 7 ≤ 7 ^ (d - 1) := by
    calc 7 = 7 ^ 1 := by simp
      _ ≤ 7 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hodd7 : 7 ^ d % 2 = 1 := by
    rcases Odd.pow (a := 7) (n := d) (by decide) with ⟨k, hk⟩; omega
  have hb : 3 * 7 ^ (d - 1) + 2 ≤ (7 ^ d - 1) / 2 := by omega
  have he : (graphBook ((7 ^ d - 1) / 2)).edgeFinset.card = 7 ^ d := by
    rw [card_edges_graphBook]; omega
  rintro ⟨t₀, ht₀⟩
  apply not_hasBalancedRainbowPropertyAt_graphBook_F7d hd hb
  refine ⟨t₀, fun t ht c => ?_⟩
  have h0 := ht₀ t ht (castBC he c)
  have : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (cc : BalancedColoring (m₂ * t + 1) m₂ t),
      HasRainbow (castBC h cc) (graphBook ((7 ^ d - 1) / 2)) →
      HasRainbow cc (graphBook ((7 ^ d - 1) / 2)) := by
    intro m₁ m₂ h cc hr; subst h; exact hr
  exact this he c h0

/-- `FormalConjectures` bridge for `¬ FCHasRainbowProperty (graphBook ((7^d - 1)/2))`. -/
theorem fc_not_hasBalancedRainbowProperty_graphBook_F7d (d : ℕ) (hd : 2 ≤ d) :
    ¬ FCHasRainbowProperty (graphBook ((7 ^ d - 1) / 2)) := by
  rw [← hasBalancedRainbowProperty_iff_fc _ (by rw [card_edges_graphBook]; omega)]
  exact not_hasBalancedRainbowProperty_graphBook_F7d d hd

/-- Concrete `m = 49` zero-slack disproof: `B_{24}` (`e = 49`). -/
theorem not_hasBalancedRainbowProperty_B24 : ¬ HasBalancedRainbowProperty (graphBook 24) :=
  not_hasBalancedRainbowProperty_graphBook_F7d 2 (by omega)

/-- Concrete `m = 49` slack-`+2` disproof: `B_{23}` (`e = 47`, `m = 49`). -/
theorem not_hasBalancedRainbowPropertyAt_B23_m49 :
    ¬ HasBalancedRainbowPropertyAt (graphBook 23) 49 :=
  not_hasBalancedRainbowPropertyAt_graphBook_F7d (d := 2) (b := 23) (by omega) (by decide)

end Erdos811.GeneralOddAbelianBarriers
