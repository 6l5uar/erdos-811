import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Verstraëte–Wilson Locally Sparse 4-Uniform Hypergraph Independence Theorem

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only)
of the `r = 3` (4-uniform) Verstraëte–Wilson (2024/2026, *Random Structures & Algorithms*,
arXiv:2409.19908) Shearer-type independence number bound for locally sparse hypergraphs
(linear and free of 3-cycles), with explicit constants and zero `o_d(1)` terms:

For every `N, d : ℕ` with `10^9 ≤ d`, every locally sparse 4-uniform hypergraph `H` on
`Fin N` with maximum degree `≤ d`, and every `u, l3 > 0` with `u^3 = d` and `l3^3 = log d`:
```
  (1 / 18) * N * (l3 / u) ≤ α(H)
```
and its cube-root-free corollary:
```
  (1 / 5832) * N^3 * log d ≤ α(H)^3 * d.
```
Includes the bugfixed `f_s^+` weight (`b2^((s+1).choose 2) * b3^((s+1).choose 3)` for `s < 3`,
`0` for `s = 3`) and a 1-line finite Gibbs-entropy proof of Claim 2.
-/

namespace Erdos811.VerstraeteWilson4Uniform

open Finset
open scoped BigOperators

/-! ### 1. Definitions for 4-Uniform Locally Sparse Hypergraphs -/

/-- A 4-uniform hypergraph on `Fin N`. -/
structure Uniform4Hypergraph (N : ℕ) where
  edges : Finset (Finset (Fin N))
  card_eq : ∀ e ∈ edges, e.card = 4

/-- A hypergraph is linear if any two distinct edges share at most one vertex (no 2-cycles). -/
def IsLinear {N : ℕ} (H : Uniform4Hypergraph N) : Prop :=
  ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges, e₁ ≠ e₂ → (e₁ ∩ e₂).card ≤ 1

/-- A hypergraph has no 3-cycles (Berger / loose triangles). -/
def NoThreeCycle {N : ℕ} (H : Uniform4Hypergraph N) : Prop :=
  ∀ e₀ ∈ H.edges, ∀ e₁ ∈ H.edges, ∀ e₂ ∈ H.edges,
    e₀ ≠ e₁ → e₁ ≠ e₂ → e₂ ≠ e₀ →
    ∀ v₀ v₁ v₂ : Fin N, v₀ ≠ v₁ → v₁ ≠ v₂ → v₂ ≠ v₀ →
    v₀ ∈ e₀ ∩ e₁ → v₁ ∈ e₁ ∩ e₂ → v₂ ∈ e₂ ∩ e₀ → False

/-- Locally sparse means linear and free of 3-cycles. -/
def IsLocallySparse {N : ℕ} (H : Uniform4Hypergraph N) : Prop :=
  IsLinear H ∧ NoThreeCycle H

/-- Edges incident to vertex `v`. -/
def edgesAt {N : ℕ} (H : Uniform4Hypergraph N) (v : Fin N) : Finset (Finset (Fin N)) :=
  H.edges.filter (fun e => v ∈ e)

/-- Degree of vertex `v` in `H`. -/
def deg {N : ℕ} (H : Uniform4Hypergraph N) (v : Fin N) : ℕ :=
  (edgesAt H v).card

/-- Neighborhood of `v`: all vertices sharing an edge with `v`, excluding `v`. -/
def nbr {N : ℕ} (H : Uniform4Hypergraph N) (v : Fin N) : Finset (Fin N) :=
  (edgesAt H v).biUnion (fun e => e.erase v)

/-- `I` is an independent set of `H` if it contains no hyperedge. -/
def IsIndep {N : ℕ} (H : Uniform4Hypergraph N) (I : Finset (Fin N)) : Prop :=
  ∀ e ∈ H.edges, ¬ e ⊆ I

noncomputable instance instDecidableIsIndep {N : ℕ} (H : Uniform4Hypergraph N) (I : Finset (Fin N)) :
    Decidable (IsIndep H I) := by
  unfold IsIndep; exact inferInstance

/-- The collection of all independent sets of `H`. -/
noncomputable def indepSets {N : ℕ} (H : Uniform4Hypergraph N) : Finset (Finset (Fin N)) :=
  (Finset.univ : Finset (Fin N)).powerset.filter (IsIndep H)

/-- The independence number `α(H)`. -/
noncomputable def alpha {N : ℕ} (H : Uniform4Hypergraph N) : ℕ :=
  (indepSets H).sup Finset.card

/-- The `k`-shadow of `H` on `I`: `k`-subsets of `I` contained in some edge of `H`. -/
def shadow {N : ℕ} (H : Uniform4Hypergraph N) (k : ℕ) (I : Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  (I.powersetCard k).filter (fun T => ∃ e ∈ H.edges, T ⊆ e)

/-- The `k`-link-shadow of `v` on `I`: `k`-subsets of `I` completing an edge with `v`. -/
def linkShadow {N : ℕ} (H : Uniform4Hypergraph N) (k : ℕ) (v : Fin N) (I : Finset (Fin N)) :
    Finset (Finset (Fin N)) :=
  (edgesAt H v).biUnion (fun e => ((e.erase v) ∩ I).powersetCard k)

/-! ### 2. Structural Lemmas on Shadows and Local Sparsity -/

lemma empty_mem_indepSets {N : ℕ} (H : Uniform4Hypergraph N) :
    ∅ ∈ indepSets H := by
  simp only [indepSets, mem_filter, mem_powerset, empty_subset, true_and, IsIndep]
  intro e he hsub
  have hc := H.card_eq e he
  have h0 : e.card = 0 := Finset.card_eq_zero.mpr (Finset.subset_empty.mp hsub)
  omega

lemma indepSets_nonempty {N : ℕ} (H : Uniform4Hypergraph N) :
    (indepSets H).Nonempty := ⟨∅, empty_mem_indepSets H⟩

lemma card_le_alpha {N : ℕ} {H : Uniform4Hypergraph N} {I : Finset (Fin N)}
    (hI : I ∈ indepSets H) : I.card ≤ alpha H :=
  Finset.le_sup (f := Finset.card) hI

lemma alpha_le_card {N : ℕ} (H : Uniform4Hypergraph N) : alpha H ≤ N := by
  unfold alpha
  apply Finset.sup_le
  intro I _
  exact (Finset.card_le_univ I).trans_eq (Fintype.card_fin N)

lemma alpha_pos {N : ℕ} (hN : 1 ≤ N) (H : Uniform4Hypergraph N) : 1 ≤ alpha H := by
  let v0 : Fin N := ⟨0, by omega⟩
  have hsing : ({v0} : Finset (Fin N)) ∈ indepSets H := by
    simp only [indepSets, mem_filter, mem_powerset, subset_univ, true_and, IsIndep]
    intro e he hsub
    have hle := Finset.card_le_card hsub
    rw [H.card_eq e he, Finset.card_singleton] at hle
    omega
  exact (Finset.card_singleton v0).symm.le.trans (card_le_alpha hsing)

lemma sum_deg_eq_four_mul_card_edges {N : ℕ} (H : Uniform4Hypergraph N) :
    ∑ v : Fin N, deg H v = 4 * H.edges.card := by
  unfold deg edgesAt
  have hswap : ∑ v : Fin N, (H.edges.filter (fun e => v ∈ e)).card =
      ∑ e ∈ H.edges, e.card := by
    calc ∑ v : Fin N, (H.edges.filter (fun e => v ∈ e)).card
        = ∑ v : Fin N, ∑ e ∈ H.edges, if v ∈ e then 1 else 0 := by
            congr 1; ext v; exact Finset.card_filter _ _
      _ = ∑ e ∈ H.edges, ∑ v : Fin N, if v ∈ e then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ H.edges, e.card := by
            congr 1; ext e
            simp only [Finset.sum_boole, Nat.cast_id]
            congr 1; ext v; simp
  rw [hswap]
  have : ∑ e ∈ H.edges, e.card = ∑ _e ∈ H.edges, 4 :=
    Finset.sum_congr rfl (fun e he => H.card_eq e he)
  rw [this, Finset.sum_const, smul_eq_mul, mul_comm]

lemma shadow_eq_biUnion {N : ℕ} (H : Uniform4Hypergraph N) (k : ℕ) (I : Finset (Fin N)) :
    shadow H k I = H.edges.biUnion (fun e => (e ∩ I).powersetCard k) := by
  ext T
  simp only [shadow, mem_filter, mem_powersetCard, mem_biUnion, subset_inter_iff]
  constructor
  · rintro ⟨⟨hTI, hTk⟩, e, he, hTe⟩
    exact ⟨e, he, ⟨hTe, hTI⟩, hTk⟩
  · rintro ⟨e, he, ⟨hTe, hTI⟩, hTk⟩
    exact ⟨⟨hTI, hTk⟩, e, he, hTe⟩

lemma card_shadow_eq_sum_edges {N : ℕ} {H : Uniform4Hypergraph N} (hlin : IsLinear H)
    {k : ℕ} (hk : 2 ≤ k) (I : Finset (Fin N)) :
    (shadow H k I).card = ∑ e ∈ H.edges, ((e ∩ I).card).choose k := by
  rw [shadow_eq_biUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun e _ => Finset.card_powersetCard k (e ∩ I))
  · intro e₁ he₁ e₂ he₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T h1 h2
    simp only [mem_powersetCard, subset_inter_iff] at h1 h2
    have hsub : T ⊆ e₁ ∩ e₂ := Finset.subset_inter h1.1.1 h2.1.1
    have hle := (Finset.card_le_card hsub).trans (hlin e₁ he₁ e₂ he₂ hne)
    omega

lemma disjoint_erase_edgesAt {N : ℕ} {H : Uniform4Hypergraph N} (hlin : IsLinear H)
    {v : Fin N} {e₁ e₂ : Finset (Fin N)}
    (h1 : e₁ ∈ edgesAt H v) (h2 : e₂ ∈ edgesAt H v) (hne : e₁ ≠ e₂) :
    Disjoint (e₁.erase v) (e₂.erase v) := by
  simp only [edgesAt, mem_filter] at h1 h2
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have hxv : x ≠ v := (Finset.mem_erase.mp hx1).1
  have hxe1 : x ∈ e₁ := (Finset.mem_erase.mp hx1).2
  have hxe2 : x ∈ e₂ := (Finset.mem_erase.mp hx2).2
  have hpair : ({v, x} : Finset (Fin N)) ⊆ e₁ ∩ e₂ := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    · exact Finset.mem_inter.mpr ⟨hxe1, hxe2⟩
  have hle := (Finset.card_le_card hpair).trans (hlin e₁ h1.1 e₂ h2.1 hne)
  rw [Finset.card_pair hxv.symm] at hle
  omega

lemma card_linkShadow_eq_sum {N : ℕ} {H : Uniform4Hypergraph N} (hlin : IsLinear H)
    {k : ℕ} (hk : 1 ≤ k) (v : Fin N) (I : Finset (Fin N)) :
    (linkShadow H k v I).card = ∑ e ∈ edgesAt H v, (((e.erase v) ∩ I).card).choose k := by
  unfold linkShadow
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun e _ => Finset.card_powersetCard k _)
  · intro e₁ h1 e₂ h2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro T hT1 hT2
    simp only [mem_powersetCard, subset_inter_iff] at hT1 hT2
    have hd := disjoint_erase_edgesAt hlin h1 h2 hne
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases hTne with ⟨x, hx⟩
    exact Finset.disjoint_left.mp hd (hT1.1.1 hx) (hT2.1.1 hx)

lemma card_inter_nbr_le_one {N : ℕ} {H : Uniform4Hypergraph N} (hls : IsLocallySparse H)
    {v : Fin N} {h : Finset (Fin N)} (hh : h ∈ H.edges) (hvh : v ∉ h) :
    (h ∩ nbr H v).card ≤ 1 := by
  rcases hls with ⟨hlin, hno3⟩
  by_contra hgt
  have h2 : 1 < (h ∩ nbr H v).card := by omega
  rcases Finset.one_lt_card.mp h2 with ⟨x, hx, y, hy, hxy⟩
  have hxh : x ∈ h := (Finset.mem_inter.mp hx).1
  have hyh : y ∈ h := (Finset.mem_inter.mp hy).1
  have hxn : x ∈ nbr H v := (Finset.mem_inter.mp hx).2
  have hyn : y ∈ nbr H v := (Finset.mem_inter.mp hy).2
  rcases Finset.mem_biUnion.mp hxn with ⟨ex, hex, hxex⟩
  rcases Finset.mem_biUnion.mp hyn with ⟨ey, hey, hyey⟩
  have hex_mem : ex ∈ H.edges := (Finset.mem_filter.mp hex).1
  have hvex : v ∈ ex := (Finset.mem_filter.mp hex).2
  have hey_mem : ey ∈ H.edges := (Finset.mem_filter.mp hey).1
  have hvey : v ∈ ey := (Finset.mem_filter.mp hey).2
  have hxv : x ≠ v := (Finset.mem_erase.mp hxex).1
  have hxe : x ∈ ex := (Finset.mem_erase.mp hxex).2
  have hyv : y ≠ v := (Finset.mem_erase.mp hyey).1
  have hye : y ∈ ey := (Finset.mem_erase.mp hyey).2
  have hxh_ne : ex ≠ h := fun heq => hvh (heq ▸ hvex)
  have hyh_ne : ey ≠ h := fun heq => hvh (heq ▸ hvey)
  by_cases heq : ex = ey
  · subst heq
    have hpair : ({x, y} : Finset (Fin N)) ⊆ ex ∩ h := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxe, hxh⟩
      · exact Finset.mem_inter.mpr ⟨hye, hyh⟩
    have hle := (Finset.card_le_card hpair).trans (hlin ex hex_mem h hh hxh_ne)
    rw [Finset.card_pair hxy] at hle
    omega
  · exact hno3 ex hex_mem ey hey_mem h hh heq hyh_ne hxh_ne.symm
      v y x hyv.symm hxy.symm hxv
      (Finset.mem_inter.mpr ⟨hvex, hvey⟩)
      (Finset.mem_inter.mpr ⟨hye, hyh⟩)
      (Finset.mem_inter.mpr ⟨hxh, hxe⟩)

/-! ### 3. Elementary Analytic & Probabilistic Helpers (Zero `rpow`) -/

lemma exists_nth_root {x : ℝ} (hx : 0 < x) {r : ℕ} (hr : 1 ≤ r) :
    ∃ y : ℝ, 0 < y ∧ y ^ r = x := by
  refine ⟨x ^ ((r : ℝ)⁻¹), Real.rpow_pos_of_pos hx _, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  have hr0 : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  rw [inv_mul_cancel₀ hr0, Real.rpow_one]

/-- Product-measure weight of subset `W ⊆ Fin N` under independent inclusion probability `p`. -/
def probW (N : ℕ) (p : ℝ) (W : Finset (Fin N)) : ℝ :=
  p ^ W.card * (1 - p) ^ (N - W.card)

lemma probW_nonneg {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset (Fin N)) :
    0 ≤ probW N p W := by
  unfold probW
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

private lemma sum_powerset_prod_p {N : ℕ} (S : Finset (Fin N)) (p : ℝ) :
    ∑ W ∈ S.powerset, p ^ W.card * (1 - p) ^ (S.card - W.card) = 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union]
    · have h1 : ∑ W ∈ S.powerset, p ^ W.card * (1 - p) ^ ((insert a S).card - W.card) =
          (1 - p) * ∑ W ∈ S.powerset, p ^ W.card * (1 - p) ^ (S.card - W.card) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun W hW => ?_)
        have hle : W.card ≤ S.card := Finset.card_le_card (Finset.mem_powerset.mp hW)
        rw [Finset.card_insert_of_notMem ha, show S.card + 1 - W.card = (S.card - W.card) + 1 by omega,
            pow_succ]
        ring
      have h2 : ∑ W ∈ S.powerset.image (insert a), p ^ W.card * (1 - p) ^ ((insert a S).card - W.card) =
          p * ∑ W ∈ S.powerset, p ^ W.card * (1 - p) ^ (S.card - W.card) := by
        rw [Finset.sum_image]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun W hW => ?_)
          have haW : a ∉ W := fun h => ha (Finset.mem_powerset.mp hW h)
          rw [Finset.card_insert_of_notMem haW, Finset.card_insert_of_notMem ha,
              Nat.add_sub_add_right, pow_succ]
          ring
        · intro W₁ h1 W₂ h2 heq
          have ha1 : a ∉ W₁ := fun h => ha (Finset.mem_powerset.mp h1 h)
          have ha2 : a ∉ W₂ := fun h => ha (Finset.mem_powerset.mp h2 h)
          have := congrArg (fun T => T.erase a) heq
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
      rw [h1, h2, ih]
      ring
    · rw [Finset.disjoint_left]
      intro W hW1 hW2
      rcases Finset.mem_image.mp hW2 with ⟨W', _, rfl⟩
      exact ha (Finset.mem_powerset.mp hW1 (Finset.mem_insert_self a W'))

lemma sum_probW_eq_one (N : ℕ) (p : ℝ) :
    ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W = 1 := by
  have h := sum_powerset_prod_p (Finset.univ : Finset (Fin N)) p
  simpa [probW, Finset.card_univ, Fintype.card_fin] using h

lemma sum_probW_filter_superset {N : ℕ} (p : ℝ) (S : Finset (Fin N)) :
    ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun W => S ⊆ W), probW N p W =
      p ^ S.card := by
  let R := Finset.univ \ S
  have hbij : ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun W => S ⊆ W), probW N p W =
      p ^ S.card * ∑ T ∈ R.powerset, p ^ T.card * (1 - p) ^ (R.card - T.card) := by
    rw [Finset.mul_sum]
    refine (Finset.sum_bij (fun T _ => S ∪ T) ?_ ?_ ?_ ?_).symm
    · intro T _
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), Finset.subset_union_left⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hd1 : Disjoint S T₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₁)
      have hd2 : Disjoint S T₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT₂)
      have := congrArg (fun W => W \ S) heq
      simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
    · intro W hW
      have hSW : S ⊆ W := (Finset.mem_filter.mp hW).2
      refine ⟨W \ S, Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hSW⟩
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · intro T hT
      have hd : Disjoint S T := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hT)
      have hRc : R.card = N - S.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      unfold probW
      rw [Finset.card_union_of_disjoint hd, pow_add, hRc,
          show N - (S.card + T.card) = N - S.card - T.card by omega]
      ring
  rw [hbij, sum_powerset_prod_p, mul_one]

lemma sum_probW_card {N : ℕ} (p : ℝ) :
    ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * (W.card : ℝ) = p * (N : ℝ) := by
  have h1 : ∀ W : Finset (Fin N), (W.card : ℝ) = ∑ v : Fin N, if v ∈ W then (1 : ℝ) else 0 := by
    intro W; simp
  calc ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * (W.card : ℝ)
      = ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∑ v : Fin N, if v ∈ W then probW N p W else 0 := by
            congr 1; ext W; rw [h1 W, Finset.mul_sum]; congr 1; ext v; split_ifs <;> ring
    _ = ∑ v : Fin N, ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
          if v ∈ W then probW N p W else 0 := Finset.sum_comm
    _ = ∑ v : Fin N, ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun W => ({v} : Finset (Fin N)) ⊆ W),
          probW N p W := by
            congr 1; ext v
            rw [← Finset.sum_filter]
            congr 1; ext W; simp [Finset.singleton_subset_iff]
    _ = ∑ _v : Fin N, p := by
            congr 1; ext v; simpa using sum_probW_filter_superset (N := N) p {v}
    _ = p * (N : ℝ) := by simp [mul_comm]

lemma sum_probW_count_sub {N : ℕ} (p : ℝ) (F : Finset (Finset (Fin N))) :
    ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * ((F.filter (fun S => S ⊆ W)).card : ℝ) =
      ∑ S ∈ F, p ^ S.card := by
  have h1 : ∀ W : Finset (Fin N), ((F.filter (fun S => S ⊆ W)).card : ℝ) =
      ∑ S ∈ F, if S ⊆ W then (1 : ℝ) else 0 := by
    intro W; rw [Finset.card_filter]; push_cast; rfl
  calc ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * ((F.filter (fun S => S ⊆ W)).card : ℝ)
      = ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
          ∑ S ∈ F, if S ⊆ W then probW N p W else 0 := by
            congr 1; ext W; rw [h1 W, Finset.mul_sum]; congr 1; ext S; split_ifs <;> ring
    _ = ∑ S ∈ F, ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
          if S ⊆ W then probW N p W else 0 := Finset.sum_comm
    _ = ∑ S ∈ F, ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun W => S ⊆ W),
          probW N p W := by
            congr 1; ext S; rw [← Finset.sum_filter]
    _ = ∑ S ∈ F, p ^ S.card := by
            congr 1; ext S; exact sum_probW_filter_superset p S

lemma exists_of_probW_ge {N : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (f : Finset (Fin N) → ℝ) (c : ℝ)
    (h : c ≤ ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * f W) :
    ∃ W ∈ (Finset.univ : Finset (Fin N)).powerset, c ≤ f W := by
  by_contra hnone
  push Not at hnone
  have hsum : ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * f W <
      ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * c := by
    apply Finset.sum_lt_sum
    · intro W hW
      exact mul_le_mul_of_nonneg_left (hnone W hW).le (probW_nonneg hp0 hp1 W)
    · -- At least one W has probW > 0 since sum = 1
      have hpos_ex : ∃ W ∈ (Finset.univ : Finset (Fin N)).powerset, 0 < probW N p W := by
        by_contra h0; push Not at h0
        have hle : ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W ≤ 0 :=
          Finset.sum_nonpos h0
        linarith [sum_probW_eq_one N p]
      rcases hpos_ex with ⟨W₀, hW₀, hp₀⟩
      exact ⟨W₀, hW₀, mul_lt_mul_of_pos_left (hnone W₀ hW₀) hp₀⟩
  rw [← Finset.sum_mul, sum_probW_eq_one, one_mul] at hsum
  linarith

/-! ### 4. Caro–Tuza, Binomial-Sum, and Gibbs-Entropy Lemmas -/

/-- **Caro–Tuza 4-uniform independence number lower bound:** `α(H) ≥ (3/4) * N / d^(1/3)`. -/
theorem caro_tuza_4uniform {N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (H : Uniform4Hypergraph N) (hdeg : ∀ v : Fin N, deg H v ≤ d)
    {u : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ)) :
    (3 / 4 : ℝ) * (N : ℝ) / u ≤ (alpha H : ℝ) := by
  have h1_le_d : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1_le_u : (1 : ℝ) ≤ u := by
    by_contra hlt; push Not at hlt
    have : u ^ 3 < 1 := by
      have := pow_lt_pow_left₀ hlt hu.le (by decide : 3 ≠ 0); simpa using this
    linarith
  let p : ℝ := 1 / u
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by dsimp [p]; rw [div_le_one hu]; exact h1_le_u
  have hE_le : 4 * (H.edges.card : ℝ) ≤ (N : ℝ) * (d : ℝ) := by
    have hnat : 4 * H.edges.card ≤ N * d := by
      rw [← sum_deg_eq_four_mul_card_edges H]
      calc ∑ v : Fin N, deg H v ≤ ∑ _v : Fin N, d := Finset.sum_le_sum (fun v _ => hdeg v)
        _ = N * d := by simp [Finset.sum_const, smul_eq_mul]
    exact_mod_cast hnat
  have hexp : (3 / 4 : ℝ) * (N : ℝ) / u ≤
      ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
        probW N p W * ((W.card : ℝ) - ((H.edges.filter (fun e => e ⊆ W)).card : ℝ)) := by
    have hsplit : ∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
          probW N p W * ((W.card : ℝ) - ((H.edges.filter (fun e => e ⊆ W)).card : ℝ)) =
        p * (N : ℝ) - ∑ e ∈ H.edges, p ^ e.card := by
      calc _ = (∑ W ∈ (Finset.univ : Finset (Fin N)).powerset, probW N p W * (W.card : ℝ)) -
              (∑ W ∈ (Finset.univ : Finset (Fin N)).powerset,
                probW N p W * ((H.edges.filter (fun e => e ⊆ W)).card : ℝ)) := by
                rw [← Finset.sum_sub_distrib]; congr 1; ext W; ring
        _ = p * (N : ℝ) - ∑ e ∈ H.edges, p ^ e.card := by
                rw [sum_probW_card, sum_probW_count_sub]
    rw [hsplit]
    have hp4 : ∑ e ∈ H.edges, p ^ e.card = (H.edges.card : ℝ) * p ^ 4 := by
      have : ∑ e ∈ H.edges, p ^ e.card = ∑ _e ∈ H.edges, p ^ 4 :=
        Finset.sum_congr rfl (fun e he => by rw [H.card_eq e he])
      rw [this, Finset.sum_const, nsmul_eq_mul]
    rw [hp4]
    have hbound : (H.edges.card : ℝ) * p ^ 4 ≤ (1 / 4 : ℝ) * (N : ℝ) * p := by
      have hd_eq : (d : ℝ) * p ^ 4 = p := by
        rw [← hu3]; dsimp [p]; field_simp [hu.ne']
      have : 4 * ((H.edges.card : ℝ) * p ^ 4) ≤ (N : ℝ) * ((d : ℝ) * p ^ 4) := by
        nlinarith [pow_nonneg hp0 4, hE_le]
      rw [hd_eq] at this; linarith
    dsimp [p] at hbound ⊢
    rw [show (1 / u : ℝ) * (N : ℝ) = (N : ℝ) / u by ring]
    rw [show (1 / 4 : ℝ) * (N : ℝ) * (1 / u) = (1 / 4 : ℝ) * (N : ℝ) / u by ring] at hbound
    have h34 : (3 / 4 : ℝ) * (N : ℝ) / u = (N : ℝ) / u - (1 / 4 : ℝ) * (N : ℝ) / u := by ring
    linarith [hbound, h34]
  rcases exists_of_probW_ge hp0 hp1 _ _ hexp with ⟨W, _, hW⟩
  -- Prune one vertex from each edge contained in W
  let bad := H.edges.filter (fun e => e ⊆ W)
  let kill : Finset (Fin N) := bad.image (fun e =>
    if h : e.Nonempty then e.min' h else ⟨0, by omega⟩)
  let I : Finset (Fin N) := W \ kill
  have hI_indep : I ∈ indepSets H := by
    simp only [indepSets, mem_filter, mem_powerset, subset_univ, true_and, IsIndep]
    intro e he hsub
    have heW : e ⊆ W := hsub.trans Finset.sdiff_subset
    have hebad : e ∈ bad := Finset.mem_filter.mpr ⟨he, heW⟩
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [H.card_eq e he]; omega)
    have hmin_in_e : e.min' hne ∈ e := Finset.min'_mem e hne
    have hmin_in_kill : e.min' hne ∈ kill :=
      Finset.mem_image.mpr ⟨e, hebad, by simp [hne]⟩
    exact (Finset.mem_sdiff.mp (hsub hmin_in_e)).2 hmin_in_kill
  have hkill_le : kill.card ≤ bad.card := Finset.card_image_le
  have hI_card : (W.card : ℝ) - (bad.card : ℝ) ≤ (I.card : ℝ) := by
    have hnat : W.card - kill.card ≤ I.card := Finset.le_card_sdiff kill W
    have hnat2 : W.card ≤ I.card + bad.card := by omega
    have hr : (W.card : ℝ) ≤ (I.card : ℝ) + (bad.card : ℝ) := by exact_mod_cast hnat2
    linarith
  exact hW.trans (hI_card.trans (by exact_mod_cast card_le_alpha hI_indep))

/-- Chernoff-style upper bound on the number of independent sets: `|I(H)| ≤ (e N / α)^α`. -/
theorem card_indepSets_le {N : ℕ} (hN : 1 ≤ N) (H : Uniform4Hypergraph N) :
    ((indepSets H).card : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (alpha H : ℝ)) ^ (alpha H) := by
  set a := alpha H
  have ha1 : 1 ≤ a := alpha_pos hN H
  have haN : a ≤ N := alpha_le_card H
  have hcard_le : (indepSets H).card ≤ ∑ j ∈ Finset.range (a + 1), N.choose j := by
    have hsub : indepSets H ⊆ (Finset.range (a + 1)).biUnion
        (fun j => (Finset.univ : Finset (Fin N)).powersetCard j) := by
      intro I hI
      exact Finset.mem_biUnion.mpr ⟨I.card, Finset.mem_range.mpr (Nat.lt_succ_of_le (card_le_alpha hI)),
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, rfl⟩⟩
    calc (indepSets H).card
        ≤ ((Finset.range (a + 1)).biUnion (fun j => (Finset.univ : Finset (Fin N)).powersetCard j)).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ j ∈ Finset.range (a + 1), ((Finset.univ : Finset (Fin N)).powersetCard j).card :=
            Finset.card_biUnion_le
      _ = ∑ j ∈ Finset.range (a + 1), N.choose j := by
            congr 1; ext j; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let x : ℝ := (a : ℝ) / (N : ℝ)
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by dsimp [x]; rw [div_le_one hN_pos]; exact_mod_cast haN
  have hmul : x ^ a * ((indepSets H).card : ℝ) ≤ Real.exp (a : ℝ) := by
    calc x ^ a * ((indepSets H).card : ℝ)
        ≤ x ^ a * ∑ j ∈ Finset.range (a + 1), (N.choose j : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx0.le a)
            exact_mod_cast hcard_le
      _ = ∑ j ∈ Finset.range (a + 1), (N.choose j : ℝ) * x ^ a := by
            rw [Finset.mul_sum]; congr 1; ext j; ring
      _ ≤ ∑ j ∈ Finset.range (a + 1), (N.choose j : ℝ) * x ^ j := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact pow_le_pow_of_le_one hx0.le hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ ≤ ∑ j ∈ Finset.range (N + 1), (N.choose j : ℝ) * x ^ j := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · exact Finset.range_mono (Nat.succ_le_succ haN)
            · intro j _ _; positivity
      _ = (x + 1) ^ N := by
            rw [add_pow]; congr 1; ext j; ring
      _ ≤ (Real.exp x) ^ N := pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) N
      _ = Real.exp ((N : ℝ) * x) := (Real.exp_nat_mul x N).symm
      _ = Real.exp (a : ℝ) := by congr 1; dsimp [x]; field_simp [hN_pos.ne']
  have hdiv : ((indepSets H).card : ℝ) ≤ Real.exp (a : ℝ) / x ^ a := by
    rwa [le_div_iff₀' (pow_pos hx0 a)]
  have hEq : Real.exp (a : ℝ) / x ^ a = (Real.exp 1 * (N : ℝ) / (a : ℝ)) ^ a := by
    have : Real.exp (a : ℝ) = (Real.exp 1) ^ a := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [this, ← div_pow]
    congr 1; dsimp [x]; field_simp [ha_pos.ne', hN_pos.ne']
  exact hEq ▸ hdiv

/-- **1-Line Finite Gibbs-Entropy Inequality:** `E_p[Z] ≤ log |S|` for `p(a) ∝ exp(-Z(a))`. -/
theorem gibbs_entropy_le {α : Type*} (S : Finset α) (Z : α → ℝ)
    (h0 : ∃ a₀ ∈ S, Z a₀ = 0) :
    let W := ∑ a ∈ S, Real.exp (-Z a)
    (∑ a ∈ S, (Real.exp (-Z a) / W) * Z a) ≤ Real.log (S.card : ℝ) := by
  intro W
  rcases h0 with ⟨a₀, ha₀, hZa₀⟩
  have hW_ge_1 : (1 : ℝ) ≤ W := by
    calc (1 : ℝ) = Real.exp (-Z a₀) := by rw [hZa₀, neg_zero, Real.exp_zero]
      _ ≤ ∑ a ∈ S, Real.exp (-Z a) :=
          Finset.single_le_sum (f := fun a => Real.exp (-Z a)) (fun a _ => (Real.exp_pos _).le) ha₀
  have hW_pos : 0 < W := by linarith
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr ⟨a₀, ha₀⟩
  have hlogW_nn : 0 ≤ Real.log W := Real.log_nonneg hW_ge_1
  have hp_sum : ∑ a ∈ S, Real.exp (-Z a) / W = 1 := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self hW_pos.ne'
  have hkl : ∑ a ∈ S, (Real.exp (-Z a) / W) * (Z a + Real.log W - Real.log (S.card : ℝ)) ≤ 0 := by
    calc ∑ a ∈ S, (Real.exp (-Z a) / W) * (Z a + Real.log W - Real.log (S.card : ℝ))
        = ∑ a ∈ S, (Real.exp (-Z a) / W) *
            Real.log (1 / ((Real.exp (-Z a) / W) * (S.card : ℝ))) := by
            congr 1; ext a
            congr 1
            have hp_pos : 0 < Real.exp (-Z a) / W := by positivity
            rw [one_div, Real.log_inv, Real.log_mul hp_pos.ne' hS_pos.ne',
                Real.log_div (Real.exp_pos _).ne' hW_pos.ne', Real.log_exp]
            ring
      _ ≤ ∑ a ∈ S, (Real.exp (-Z a) / W) *
            (1 / ((Real.exp (-Z a) / W) * (S.card : ℝ)) - 1) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact Real.log_le_sub_one_of_pos (by positivity)
      _ = ∑ a ∈ S, (1 / (S.card : ℝ) - Real.exp (-Z a) / W) := by
            congr 1; ext a
            have hp_pos : 0 < Real.exp (-Z a) / W := by positivity
            field_simp [hp_pos.ne', hS_pos.ne']
      _ = 1 - 1 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hp_sum]
            field_simp [hS_pos.ne']
      _ = 0 := by ring
  have hsplit : ∑ a ∈ S, (Real.exp (-Z a) / W) * (Z a + Real.log W - Real.log (S.card : ℝ)) =
      (∑ a ∈ S, (Real.exp (-Z a) / W) * Z a) + Real.log W - Real.log (S.card : ℝ) := by
    calc _ = (∑ a ∈ S, (Real.exp (-Z a) / W) * Z a) +
            (∑ a ∈ S, (Real.exp (-Z a) / W)) * (Real.log W - Real.log (S.card : ℝ)) := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            congr 1; ext a; ring
      _ = _ := by rw [hp_sum, one_mul]; ring
  linarith [hkl, hsplit, hlogW_nn]

/-! ### 5. Verstraëte–Wilson Claims 1–5 (`r = 3`, Explicit Constants) -/

/-- Penalty function `Z(I) = 2 δ² |∂₂ I| + δ |∂₃ I|`. -/
noncomputable def Zfun {N : ℕ} (H : Uniform4Hypergraph N) (δ : ℝ) (I : Finset (Fin N)) : ℝ :=
  2 * δ ^ 2 * ((shadow H 2 I).card : ℝ) + δ * ((shadow H 3 I).card : ℝ)

/-- Boltzmann weight `wt(I) = exp(-Z(I))`. -/
noncomputable def wt {N : ℕ} (H : Uniform4Hypergraph N) (δ : ℝ) (I : Finset (Fin N)) : ℝ :=
  Real.exp (-Zfun H δ I)

/-- Per-vertex score `X_v(I)`. -/
noncomputable def Xv {N : ℕ} (H : Uniform4Hypergraph N) (u δ : ℝ)
    (v : Fin N) (I : Finset (Fin N)) : ℝ :=
  if v ∈ I then u
  else δ ^ 2 * ((linkShadow H 1 v I).card : ℝ) +
       δ * ((linkShadow H 2 v I).card : ℝ) +
       ((linkShadow H 3 v I).card : ℝ)

/-- Total score `X(I) = ∑_v X_v(I)`. -/
noncomputable def Xtot {N : ℕ} (H : Uniform4Hypergraph N) (u δ : ℝ) (I : Finset (Fin N)) : ℝ :=
  ∑ v : Fin N, Xv H u δ v I

lemma wt_pos {N : ℕ} (H : Uniform4Hypergraph N) (δ : ℝ) (I : Finset (Fin N)) :
    0 < wt H δ I := Real.exp_pos _

lemma Zfun_empty {N : ℕ} (H : Uniform4Hypergraph N) (δ : ℝ) : Zfun H δ ∅ = 0 := by
  unfold Zfun shadow
  have h2 : (∅ : Finset (Fin N)).powersetCard 2 = ∅ := powersetCard_eq_empty.mpr (by simp)
  have h3 : (∅ : Finset (Fin N)).powersetCard 3 = ∅ := powersetCard_eq_empty.mpr (by simp)
  rw [h2, h3]; simp

/-- Internal helper: `∑_{v ∉ I} |linkShadow 1 v I| ≤ 3 d |I|`. -/
private lemma sum_linkShadow_1_le {N d : ℕ} {H : Uniform4Hypergraph N}
    (hlin : IsLinear H) (hdeg : ∀ v : Fin N, deg H v ≤ d) (I : Finset (Fin N)) :
    ∑ v ∈ (Finset.univ \ I), (linkShadow H 1 v I).card ≤ 3 * d * I.card := by
  calc ∑ v ∈ (Finset.univ \ I), (linkShadow H 1 v I).card
      = ∑ v ∈ (Finset.univ \ I), ∑ e ∈ edgesAt H v, ((e.erase v) ∩ I).card := by
          congr 1; ext v
          rw [card_linkShadow_eq_sum hlin le_rfl v I]
          congr 1; ext e; simp
    _ = ∑ v ∈ (Finset.univ \ I), ∑ e ∈ H.edges, if v ∈ e then ((e.erase v) ∩ I).card else 0 := by
          congr 1; ext v; unfold edgesAt; exact Finset.sum_filter _ _
    _ = ∑ e ∈ H.edges, ∑ v ∈ (e \ I), ((e.erase v) ∩ I).card := by
          rw [Finset.sum_comm]; congr 1; ext e; rw [← Finset.sum_filter]
          congr 1; ext v; simp [and_comm]
    _ = ∑ e ∈ H.edges, (e \ I).card * (e ∩ I).card := by
          congr 1; ext e
          have : ∀ v ∈ e \ I, ((e.erase v) ∩ I).card = (e ∩ I).card := by
            intro v hv
            congr 1; ext x
            simp only [mem_inter, mem_erase]
            constructor
            · rintro ⟨⟨_, hxe⟩, hxI⟩; exact ⟨hxe, hxI⟩
            · rintro ⟨hxe, hxI⟩; exact ⟨⟨fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hxI), hxe⟩, hxI⟩
          rw [Finset.sum_congr rfl (fun v hv => by rw [this v hv]), Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ H.edges, 3 * (e ∩ I).card := by
          refine Finset.sum_le_sum (fun e he => ?_)
          by_cases h0 : (e ∩ I).card = 0
          · simp [h0]
          · have hsplit : (e \ I).card + (e ∩ I).card = e.card := Finset.card_sdiff_add_card_inter e I
            rw [H.card_eq e he] at hsplit
            exact Nat.mul_le_mul_right _ (by omega)
    _ = 3 * ∑ e ∈ H.edges, (e ∩ I).card := by rw [Finset.mul_sum]
    _ = 3 * ∑ x ∈ I, deg H x := by
          congr 1
          calc ∑ e ∈ H.edges, (e ∩ I).card
              = ∑ e ∈ H.edges, ∑ x ∈ I, if x ∈ e then 1 else 0 := by
                  congr 1; ext e; rw [← Finset.card_filter]; congr 1; ext x; simp [and_comm]
            _ = ∑ x ∈ I, ∑ e ∈ H.edges, if x ∈ e then 1 else 0 := Finset.sum_comm
            _ = ∑ x ∈ I, deg H x := by
                  congr 1; ext x; unfold deg edgesAt; exact (Finset.card_filter _ _).symm
    _ ≤ 3 * ∑ _x ∈ I, d := Nat.mul_le_mul_left 3 (Finset.sum_le_sum (fun x _ => hdeg x))
    _ = 3 * d * I.card := by simp [Finset.sum_const, smul_eq_mul]; ring

/-- Internal helper: `∑_{v ∉ I} |linkShadow k v I| ≤ (4 - k) |∂_k I|` for `k ∈ {2, 3}`. -/
private lemma sum_linkShadow_k_le {N : ℕ} {H : Uniform4Hypergraph N}
    (hlin : IsLinear H) {k : ℕ} (hk : 2 ≤ k) (hk3 : k ≤ 3) (I : Finset (Fin N)) :
    ∑ v ∈ (Finset.univ \ I), (linkShadow H k v I).card ≤ (4 - k) * (shadow H k I).card := by
  rw [card_shadow_eq_sum_edges hlin hk I, Finset.mul_sum]
  calc ∑ v ∈ (Finset.univ \ I), (linkShadow H k v I).card
      = ∑ v ∈ (Finset.univ \ I), ∑ e ∈ edgesAt H v, (((e.erase v) ∩ I).card).choose k := by
          congr 1; ext v; exact card_linkShadow_eq_sum hlin (by omega) v I
    _ = ∑ v ∈ (Finset.univ \ I), ∑ e ∈ H.edges, if v ∈ e then (((e.erase v) ∩ I).card).choose k else 0 := by
          congr 1; ext v; unfold edgesAt; exact Finset.sum_filter _ _
    _ = ∑ e ∈ H.edges, ∑ v ∈ (e \ I), (((e.erase v) ∩ I).card).choose k := by
          rw [Finset.sum_comm]; congr 1; ext e; rw [← Finset.sum_filter]
          congr 1; ext v; simp [and_comm]
    _ = ∑ e ∈ H.edges, (e \ I).card * ((e ∩ I).card).choose k := by
          congr 1; ext e
          have : ∀ v ∈ e \ I, ((e.erase v) ∩ I).card = (e ∩ I).card := by
            intro v hv
            congr 1; ext x
            simp only [mem_inter, mem_erase]
            constructor
            · rintro ⟨⟨_, hxe⟩, hxI⟩; exact ⟨hxe, hxI⟩
            · rintro ⟨hxe, hxI⟩; exact ⟨⟨fun h => (Finset.mem_sdiff.mp hv).2 (h ▸ hxI), hxe⟩, hxI⟩
          rw [Finset.sum_congr rfl (fun v hv => by rw [this v hv]), Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ e ∈ H.edges, (4 - k) * ((e ∩ I).card).choose k := by
          refine Finset.sum_le_sum (fun e he => ?_)
          by_cases hlt : (e ∩ I).card < k
          · simp [Nat.choose_eq_zero_of_lt hlt]
          · have hsplit : (e \ I).card + (e ∩ I).card = e.card := Finset.card_sdiff_add_card_inter e I
            rw [H.card_eq e he] at hsplit
            exact Nat.mul_le_mul_right _ (by omega)

/-- **Claim 1:** Pointwise upper bound `X(I) ≤ (u + 3 d δ²) |I| + Z(I) / δ`. -/
theorem claim1_Xtot_le {N d : ℕ} {H : Uniform4Hypergraph N}
    (hlin : IsLinear H) (hdeg : ∀ v : Fin N, deg H v ≤ d)
    {u δ : ℝ} (hδ : 0 < δ) (I : Finset (Fin N)) :
    Xtot H u δ I ≤ (u + 3 * (d : ℝ) * δ ^ 2) * (I.card : ℝ) + Zfun H δ I / δ := by
  have hsplit : Xtot H u δ I =
      ∑ v ∈ I, Xv H u δ v I + ∑ v ∈ (Finset.univ \ I), Xv H u δ v I := by
    unfold Xtot
    have hu : I ∪ (Finset.univ \ I) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ I)
    have hd : Disjoint I (Finset.univ \ I) := Finset.disjoint_sdiff
    conv_lhs => rw [← hu]
    exact Finset.sum_union hd
  have hIn : ∑ v ∈ I, Xv H u δ v I = u * (I.card : ℝ) := by
    have : ∀ v ∈ I, Xv H u δ v I = u := fun v hv => if_pos hv
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hOut : ∑ v ∈ (Finset.univ \ I), Xv H u δ v I =
      δ ^ 2 * (∑ v ∈ (Finset.univ \ I), ((linkShadow H 1 v I).card : ℝ)) +
      δ * (∑ v ∈ (Finset.univ \ I), ((linkShadow H 2 v I).card : ℝ)) +
      (∑ v ∈ (Finset.univ \ I), ((linkShadow H 3 v I).card : ℝ)) := by
    have : ∀ v ∈ (Finset.univ \ I), Xv H u δ v I =
        δ ^ 2 * ((linkShadow H 1 v I).card : ℝ) +
        δ * ((linkShadow H 2 v I).card : ℝ) +
        ((linkShadow H 3 v I).card : ℝ) := fun v hv => if_neg (Finset.mem_sdiff.mp hv).2
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
  have hb1 : ∑ v ∈ (Finset.univ \ I), ((linkShadow H 1 v I).card : ℝ) ≤ 3 * (d : ℝ) * (I.card : ℝ) := by
    exact_mod_cast sum_linkShadow_1_le hlin hdeg I
  have hb2 : ∑ v ∈ (Finset.univ \ I), ((linkShadow H 2 v I).card : ℝ) ≤ 2 * ((shadow H 2 I).card : ℝ) := by
    exact_mod_cast sum_linkShadow_k_le hlin (by decide) (by decide) I
  have hb3 : ∑ v ∈ (Finset.univ \ I), ((linkShadow H 3 v I).card : ℝ) ≤ ((shadow H 3 I).card : ℝ) := by
    simpa using (show (∑ v ∈ (Finset.univ \ I), ((linkShadow H 3 v I).card : ℝ)) ≤
        ((4 - 3 : ℕ) : ℝ) * ((shadow H 3 I).card : ℝ) by
      exact_mod_cast sum_linkShadow_k_le hlin (by decide) (by decide) I)
  have hZeq : Zfun H δ I / δ =
      2 * δ * ((shadow H 2 I).card : ℝ) + ((shadow H 3 I).card : ℝ) := by
    unfold Zfun; field_simp [hδ.ne']
  rw [hsplit, hIn, hOut, hZeq]
  nlinarith [hb1, hb2, hb3, hδ, sq_nonneg δ]

/-! ### Elementary Numeric Bounds for `d ≥ 10^9` -/

private lemma log_ge_20_of_ge_1e9 {d : ℕ} (hd : 10 ^ 9 ≤ d) : (20 : ℝ) ≤ Real.log (d : ℝ) := by
  have hd_r : (10 ^ 9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he20 : Real.exp (20 : ℝ) ≤ (10 ^ 9 : ℝ) := by
    have h1 : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
    have hsp : Real.exp (20 : ℝ) = (Real.exp 1) ^ 20 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hsp]
    calc (Real.exp 1) ^ 20 ≤ (2719 / 1000 : ℝ) ^ 20 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le h1 20
      _ ≤ 10 ^ 9 := by norm_num
  exact ((Real.le_log_iff_exp_le (by norm_num)).mpr he20).trans
    (Real.log_le_log (by norm_num) hd_r)

private lemma log_four_thirds_le_third : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
  linarith

private lemma log_20_le_3 : Real.log (20 : ℝ) ≤ 3 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 20)]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsp : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsp]
  calc (20 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3

private lemma log_79_div_10_ge_2 : (2 : ℝ) ≤ Real.log (79 / 10 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 79 / 10)]
  have h1 : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hsp : Real.exp (2 : ℝ) = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsp]
  calc (Real.exp 1) ^ 2 ≤ (2719 / 1000 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h1 2
    _ ≤ 79 / 10 := by norm_num

private lemma log_1e9_le_21 : Real.log (10 ^ 9 : ℝ) ≤ 21 := by
  rw [Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 10 ^ 9)]
  have h1 : (2718 / 1000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hsp : Real.exp (21 : ℝ) = (Real.exp 1) ^ 21 := by rw [← Real.exp_nat_mul]; norm_num
  rw [hsp]
  calc (10 ^ 9 : ℝ) ≤ (2718 / 1000 : ℝ) ^ 21 := by norm_num
    _ ≤ (Real.exp 1) ^ 21 := pow_le_pow_left₀ (by norm_num) h1 21

private lemma delta_le_1_div_1000 {d : ℕ} (hd : 10 ^ 9 ≤ d)
    {u l3 : ℝ} (_hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ))
    (_hl3 : 0 < l3) (hl33 : l3 ^ 3 = Real.log (d : ℝ)) :
    (1 / 3 : ℝ) * l3 / u ≤ 1 / 1000 := by
  have hd_r : (10 ^ 9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hld_le : Real.log (d : ℝ) ≤ 21 * ((d : ℝ) / (10 ^ 9 : ℝ)) := by
    have hdiv := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) / 10 ^ 9)
    rw [Real.log_div (by linarith) (by norm_num)] at hdiv
    have h1e9 := log_1e9_le_21
    have hratio : (1 : ℝ) ≤ (d : ℝ) / (10 ^ 9 : ℝ) := by
      rw [one_le_div (by norm_num : (0 : ℝ) < 10 ^ 9)]; exact hd_r
    norm_num at hdiv h1e9 hratio ⊢
    linarith [hdiv, h1e9, hratio]
  have hcube : ((1 / 3 : ℝ) * l3 / u) ^ 3 ≤ (1 / 1000 : ℝ) ^ 3 := by
    rw [div_pow, mul_pow, hl33, hu3]
    have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
    rw [div_le_iff₀ hd_pos]
    nlinarith [hld_le]
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1 / 1000) (by decide : 3 ≠ 0)
  linarith

private lemma log_div_u_le_9_div_100 {d : ℕ} (hd : 10 ^ 9 ≤ d)
    {u : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ)) :
    Real.log (d : ℝ) / u ≤ 9 / 100 := by
  rcases exists_nth_root hu (by decide : 1 ≤ 3) with ⟨w, hw, hw3⟩
  have hw9 : w ^ 9 = (d : ℝ) := by
    calc w ^ 9 = (w ^ 3) ^ 3 := by ring
      _ = u ^ 3 := by rw [hw3]
      _ = (d : ℝ) := hu3
  have hw_ge_10 : (10 : ℝ) ≤ w := by
    have hd_r : (10 ^ 9 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    by_contra hlt; push Not at hlt
    have := pow_lt_pow_left₀ hlt hw.le (by decide : 9 ≠ 0)
    linarith
  have hld : Real.log (d : ℝ) ≤ 9 * w := by
    rw [← hw9, Real.log_pow]
    push_cast
    have := Real.log_le_sub_one_of_pos hw
    linarith
  rw [div_le_iff₀ hu, ← hw3]
  have hw2 : (100 : ℝ) ≤ w ^ 2 := by nlinarith [hw_ge_10]
  nlinarith [hld, hw2, hw]

/-- **Claim 2:** Gibbs-entropy upper bound `E[X] ≤ (3/5) * (log d / δ) * α(H)`. -/
theorem claim2_EX_le {N d : ℕ} (hN : 1 ≤ N) (hd : 10 ^ 9 ≤ d)
    (H : Uniform4Hypergraph N) (hlin : IsLinear H) (hdeg : ∀ v : Fin N, deg H v ≤ d)
    {u l3 : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ))
    (hl3 : 0 < l3) (hl33 : l3 ^ 3 = Real.log (d : ℝ)) :
    let δ := (1 / 3 : ℝ) * l3 / u
    let W := ∑ I ∈ indepSets H, wt H δ I
    (∑ I ∈ indepSets H, (wt H δ I / W) * Xtot H u δ I) ≤
      (3 / 5 : ℝ) * (Real.log (d : ℝ) / δ) * (alpha H : ℝ) := by
  intro δ W
  have hδ : 0 < δ := by positivity
  have hW_ge_1 : (1 : ℝ) ≤ W := by
    calc (1 : ℝ) = wt H δ ∅ := by unfold wt; rw [Zfun_empty, neg_zero, Real.exp_zero]
      _ ≤ W := Finset.single_le_sum (fun I _ => (wt_pos H δ I).le) (empty_mem_indepSets H)
  have hW_pos : 0 < W := by linarith
  have hp_sum : ∑ I ∈ indepSets H, wt H δ I / W = 1 := by
    simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, ← div_eq_mul_inv]
    exact div_self hW_pos.ne'
  have hgibbs : (∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I) ≤
      Real.log ((indepSets H).card : ℝ) :=
    gibbs_entropy_le (indepSets H) (Zfun H δ) ⟨∅, empty_mem_indepSets H, Zfun_empty H δ⟩
  have hlogI : Real.log ((indepSets H).card : ℝ) ≤
      (alpha H : ℝ) * ((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3) := by
    have hcard_pos : (0 : ℝ) < ((indepSets H).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (indepSets_nonempty H)
    have hα_pos : (0 : ℝ) < (alpha H : ℝ) := by exact_mod_cast alpha_pos hN H
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hct := caro_tuza_4uniform hN (by omega : 1 ≤ d) H hdeg hu hu3
    have hratio : (N : ℝ) / (alpha H : ℝ) ≤ (4 / 3 : ℝ) * u := by
      rw [div_le_iff₀ hα_pos]
      have h1 := mul_le_mul_of_nonneg_left hct (by positivity : (0 : ℝ) ≤ (4 / 3) * u)
      have heq : (4 / 3 : ℝ) * u * ((3 / 4 : ℝ) * (N : ℝ) / u) = (N : ℝ) := by
        field_simp [hu.ne']
      linarith [h1, heq]
    have hlog_u : Real.log u = (1 / 3 : ℝ) * Real.log (d : ℝ) := by
      rw [← hu3, Real.log_pow]; push_cast; ring
    have hlog_ratio : Real.log (Real.exp 1 * (N : ℝ) / (alpha H : ℝ)) ≤
        (1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3 := by
      rw [mul_div_assoc, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
      have h1 := Real.log_le_log (by positivity) hratio
      rw [Real.log_mul (by norm_num) hu.ne', hlog_u] at h1
      linarith [h1, log_four_thirds_le_third]
    have hci := Real.log_le_log hcard_pos (card_indepSets_le hN H)
    rw [Real.log_pow] at hci
    exact hci.trans (mul_le_mul_of_nonneg_left hlog_ratio hα_pos.le)
  have hL_ge : (20 : ℝ) ≤ Real.log (d : ℝ) := log_ge_20_of_ge_1e9 hd
  have hδ3 : δ ^ 3 = Real.log (d : ℝ) / (27 * (d : ℝ)) := by
    dsimp [δ]; rw [div_pow, mul_pow, hl33, hu3]; ring
  have hterm1 : u ≤ (1 / 20 : ℝ) * (Real.log (d : ℝ) / δ) := by
    rw [show (1 / 20 : ℝ) * (Real.log (d : ℝ) / δ) = Real.log (d : ℝ) / (20 * δ) by ring,
        le_div_iff₀ (by positivity)]
    have : u * (20 * δ) = (20 / 3 : ℝ) * l3 := by dsimp [δ]; field_simp [hu.ne']
    rw [this]
    have hcube : ((20 / 3 : ℝ) * l3) ^ 3 ≤ (Real.log (d : ℝ)) ^ 3 := by
      rw [mul_pow, hl33]
      nlinarith [sq_nonneg (Real.log (d : ℝ) - 20), hL_ge]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt (by linarith : (0 : ℝ) ≤ Real.log (d : ℝ)) (by decide : 3 ≠ 0)
    linarith
  have hterm2 : 3 * (d : ℝ) * δ ^ 2 = (1 / 9 : ℝ) * (Real.log (d : ℝ) / δ) := by
    have h1 : 3 * (d : ℝ) * δ ^ 3 = (1 / 9 : ℝ) * Real.log (d : ℝ) := by
      rw [hδ3]; have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      field_simp [hd_pos.ne']; ring
    rw [show (1 / 9 : ℝ) * (Real.log (d : ℝ) / δ) = ((1 / 9 : ℝ) * Real.log (d : ℝ)) / δ by ring,
        eq_div_iff hδ.ne']
    linarith
  have hterm3 : ((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3) / δ ≤ (2 / 5 : ℝ) * (Real.log (d : ℝ) / δ) := by
    rw [show (2 / 5 : ℝ) * (Real.log (d : ℝ) / δ) = ((2 / 5 : ℝ) * Real.log (d : ℝ)) / δ by ring]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  have hEX : (∑ I ∈ indepSets H, (wt H δ I / W) * Xtot H u δ I) ≤
      (u + 3 * (d : ℝ) * δ ^ 2) * (alpha H : ℝ) +
      (∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I) / δ := by
    calc (∑ I ∈ indepSets H, (wt H δ I / W) * Xtot H u δ I)
        ≤ ∑ I ∈ indepSets H, (wt H δ I / W) *
            ((u + 3 * (d : ℝ) * δ ^ 2) * (alpha H : ℝ) + Zfun H δ I / δ) := by
            refine Finset.sum_le_sum (fun I hI => ?_)
            apply mul_le_mul_of_nonneg_left _ (div_nonneg (wt_pos H δ I).le hW_pos.le)
            have hc1 := claim1_Xtot_le hlin hdeg (u := u) hδ I
            have hαI : (I.card : ℝ) ≤ (alpha H : ℝ) := by exact_mod_cast card_le_alpha hI
            have hcoeff : 0 ≤ u + 3 * (d : ℝ) * δ ^ 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hαI hcoeff
            linarith [hc1, hmul]
      _ = (∑ I ∈ indepSets H, wt H δ I / W) * ((u + 3 * (d : ℝ) * δ ^ 2) * (alpha H : ℝ)) +
          (∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I) / δ := by
            rw [Finset.sum_mul]
            have hdiv : (∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I) / δ =
                ∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I / δ := by
              simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
            rw [hdiv, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun I _ => by ring)
      _ = _ := by rw [hp_sum, one_mul]
  have hcoeff_sum : u + 3 * (d : ℝ) * δ ^ 2 + ((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3) / δ ≤
      (3 / 5 : ℝ) * (Real.log (d : ℝ) / δ) := by
    linarith [hterm1, hterm2, hterm3, show (0 : ℝ) ≤ Real.log (d : ℝ) / δ by positivity]
  have hZdiv : (∑ I ∈ indepSets H, (wt H δ I / W) * Zfun H δ I) / δ ≤
      (alpha H : ℝ) * (((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3) / δ) := by
    rw [show (alpha H : ℝ) * (((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3) / δ) =
        ((alpha H : ℝ) * ((1 / 3 : ℝ) * Real.log (d : ℝ) + 4 / 3)) / δ by ring]
    exact div_le_div_of_nonneg_right (hgibbs.trans hlogI) hδ.le
  have hα_nn : (0 : ℝ) ≤ (alpha H : ℝ) := Nat.cast_nonneg _
  nlinarith [hEX, hZdiv, hcoeff_sum, hα_nn]

/-! ### 6. Factorization Helpers & Claim 3 (Exact Conditional Weights) -/

private lemma sum_powerset_biUnion_prod {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (ω : α → Finset β)
    (hdisj : Set.PairwiseDisjoint (E : Set α) ω)
    (g : α → Finset β → ℝ) :
    ∑ S ∈ (E.biUnion ω).powerset, ∏ e ∈ E, g e (S ∩ ω e) =
      ∏ e ∈ E, ∑ T ∈ (ω e).powerset, g e T := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e E he ih =>
    have hdisjE : Set.PairwiseDisjoint (E : Set α) ω :=
      hdisj.subset (by intro x hx; exact Finset.mem_insert_of_mem hx)
    have hde : Disjoint (ω e) (E.biUnion ω) := by
      rw [Finset.disjoint_biUnion_right]
      intro e' he'
      exact hdisj (Finset.mem_insert_self e E) (Finset.mem_insert_of_mem he')
        (fun heq => he (heq ▸ he'))
    rw [Finset.biUnion_insert, Finset.prod_insert he]
    have hbij : ∑ S ∈ (ω e ∪ E.biUnion ω).powerset, ∏ a ∈ insert e E, g a (S ∩ ω a) =
        ∑ p ∈ (ω e).powerset ×ˢ (E.biUnion ω).powerset,
          g e p.1 * ∏ a ∈ E, g a (p.2 ∩ ω a) := by
      refine (Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        exact Finset.mem_powerset.mpr
          (Finset.union_subset_union (Finset.mem_powerset.mp hp1) (Finset.mem_powerset.mp hp2))
      · intro p1 hp1 p2 hp2 heq
        rcases Finset.mem_product.mp hp1 with ⟨h1a, h1b⟩
        rcases Finset.mem_product.mp hp2 with ⟨h2a, h2b⟩
        have i1 : (p1.1 ∪ p1.2) ∩ ω e = p1.1 := by
          rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h1a)]
          have hemp : p1.2 ∩ ω e = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hde.mono_right (Finset.mem_powerset.mp h1b)).symm
          rw [hemp, Finset.union_empty]
        have i2 : (p2.1 ∪ p2.2) ∩ ω e = p2.1 := by
          rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h2a)]
          have hemp : p2.2 ∩ ω e = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hde.mono_right (Finset.mem_powerset.mp h2b)).symm
          rw [hemp, Finset.union_empty]
        have b1 : (p1.1 ∪ p1.2) ∩ E.biUnion ω = p1.2 := by
          rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h1b)]
          have hemp : p1.1 ∩ E.biUnion ω = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hde.mono_left (Finset.mem_powerset.mp h1a))
          rw [hemp, Finset.empty_union]
        have b2 : (p2.1 ∪ p2.2) ∩ E.biUnion ω = p2.2 := by
          rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp h2b)]
          have hemp : p2.1 ∩ E.biUnion ω = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hde.mono_left (Finset.mem_powerset.mp h2a))
          rw [hemp, Finset.empty_union]
        exact Prod.ext (i1.symm.trans ((congrArg (· ∩ ω e) heq).trans i2))
                       (b1.symm.trans ((congrArg (· ∩ E.biUnion ω) heq).trans b2))
      · intro S hS
        refine ⟨(S ∩ ω e, S ∩ E.biUnion ω),
          Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
                                  Finset.mem_powerset.mpr Finset.inter_subset_right⟩, ?_⟩
        rw [← Finset.inter_union_distrib_left,
            Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hS)]
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.prod_insert he]
        congr 1
        · congr 1
          rw [Finset.union_inter_distrib_right,
              Finset.inter_eq_left.mpr (Finset.mem_powerset.mp hp1)]
          have hemp : p.2 ∩ ω e = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hde.mono_right (Finset.mem_powerset.mp hp2)).symm
          rw [hemp, Finset.union_empty]
        · refine Finset.prod_congr rfl (fun a ha => ?_)
          congr 1
          have hda : Disjoint (ω e) (ω a) :=
            hdisj (Finset.mem_insert_self e E) (Finset.mem_insert_of_mem ha)
              (fun heq => he (heq ▸ ha))
          rw [Finset.union_inter_distrib_right]
          have hemp : p.1 ∩ ω a = ∅ := Finset.disjoint_iff_inter_eq_empty.mp
            (hda.mono_left (Finset.mem_powerset.mp hp1))
          rw [hemp, Finset.empty_union]
    rw [hbij, Finset.sum_product]
    simp_rw [← Finset.mul_sum, ih hdisjE, ← Finset.sum_mul]

/-- Clean version without conditional division: directly factors `∑ S, ∑_{e₀ ∈ E} h e₀ (S ∩ ω e₀) * ∏_{e ≠ e₀} g e (S ∩ ω e)`. -/
private lemma sum_powerset_biUnion_factor_sum {α β : Type*} [DecidableEq α] [DecidableEq β]
    (E : Finset α) (ω : α → Finset β)
    (hdisj : Set.PairwiseDisjoint (E : Set α) ω)
    (g h : α → Finset β → ℝ)
    (hpos : ∀ e ∈ E, 0 < ∑ T ∈ (ω e).powerset, g e T) :
    (∑ S ∈ (E.biUnion ω).powerset,
      ∑ e₀ ∈ E, h e₀ (S ∩ ω e₀) * ∏ e ∈ E.erase e₀, g e (S ∩ ω e)) =
      (∏ e ∈ E, ∑ T ∈ (ω e).powerset, g e T) *
        ∑ e₀ ∈ E, (∑ T ∈ (ω e₀).powerset, h e₀ T) / (∑ T ∈ (ω e₀).powerset, g e₀ T) := by
  calc _ = ∑ e₀ ∈ E, ∑ S ∈ (E.biUnion ω).powerset,
            ∏ e ∈ E, (if e = e₀ then h e (S ∩ ω e) else g e (S ∩ ω e)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun e₀ he₀ => Finset.sum_congr rfl (fun S _ => ?_))
            rw [← Finset.mul_prod_erase E _ he₀, if_pos rfl]
            congr 1
            exact Finset.prod_congr rfl (fun e he => (if_neg (Finset.mem_erase.mp he).1).symm)
    _ = ∑ e₀ ∈ E, ∏ e ∈ E,
            ∑ T ∈ (ω e).powerset, (if e = e₀ then h e T else g e T) := by
            refine Finset.sum_congr rfl (fun e₀ _ =>
              sum_powerset_biUnion_prod E ω hdisj (fun e T => if e = e₀ then h e T else g e T))
    _ = ∑ e₀ ∈ E, (∑ T ∈ (ω e₀).powerset, h e₀ T) *
            ∏ e ∈ E.erase e₀, ∑ T ∈ (ω e).powerset, g e T := by
            refine Finset.sum_congr rfl (fun e₀ he₀ => ?_)
            rw [← Finset.mul_prod_erase E _ he₀]
            congr 1
            · simp
            · exact Finset.prod_congr rfl (fun e he => by simp [(Finset.mem_erase.mp he).1])
    _ = (∏ e ∈ E, ∑ T ∈ (ω e).powerset, g e T) *
          ∑ e₀ ∈ E, (∑ T ∈ (ω e₀).powerset, h e₀ T) / (∑ T ∈ (ω e₀).powerset, g e₀ T) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun e₀ he₀ => ?_)
            rw [← Finset.mul_prod_erase E _ he₀]
            have h0 := (hpos e₀ he₀).ne'
            field_simp [h0]

/-- Weight factors `f_s` and `f_s^+` (bugfixed!) for Verstraëte–Wilson `r = 3`. -/
noncomputable def fVal (δ : ℝ) (s : ℕ) : ℝ :=
  Real.exp (-(2 * δ ^ 2 * (s.choose 2 : ℝ) + δ * (s.choose 3 : ℝ)))

noncomputable def fpVal (δ : ℝ) (s : ℕ) : ℝ :=
  if s < 3 then
    Real.exp (-(2 * δ ^ 2 * ((s + 1).choose 2 : ℝ) + δ * ((s + 1).choose 3 : ℝ)))
  else 0

lemma fVal_pos (δ : ℝ) (s : ℕ) : 0 < fVal δ s := Real.exp_pos _

lemma fpVal_nonneg (δ : ℝ) (s : ℕ) : 0 ≤ fpVal δ s := by
  unfold fpVal; split_ifs; exact (Real.exp_pos _).le; exact le_rfl

lemma fVal_eq_cases (δ : ℝ) {s : ℕ} (hs : s ≤ 3) :
    (s = 0 → fVal δ s = 1) ∧
    (s = 1 → fVal δ s = 1) ∧
    (s = 2 → fVal δ s = Real.exp (-(2 * δ ^ 2))) ∧
    (s = 3 → fVal δ s = Real.exp (-(6 * δ ^ 2 + δ))) := by
  unfold fVal
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp [Nat.choose]
  ring_nf

lemma fpVal_eq_cases (δ : ℝ) {s : ℕ} (hs : s ≤ 3) :
    (s = 0 → fpVal δ s = 1) ∧
    (s = 1 → fpVal δ s = Real.exp (-(2 * δ ^ 2))) ∧
    (s = 2 → fpVal δ s = Real.exp (-(6 * δ ^ 2 + δ))) ∧
    (s = 3 → fpVal δ s = 0) := by
  unfold fpVal
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> subst h <;> simp [Nat.choose]
  ring_nf

/-- **Claim 4:** `fVal s ≤ exp(δ + 4 δ²) * fpVal s` for `s ≤ 2`, and `W_ω / W_ω^+ ≤ (8/7) * exp(δ + 4 δ²)`. -/
private lemma claim4_ratio_le {N : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : Finset (Fin N)) (hω : ω.card ≤ 3)
    (βx : Fin N → ℝ) (hβ0 : ∀ x ∈ ω, 0 < βx x) (hβ1 : ∀ x ∈ ω, βx x ≤ 1) :
    let Wω := ∑ S ∈ ω.powerset, (∏ x ∈ S, βx x) * fVal δ S.card
    let Wpω := ∑ S ∈ ω.powerset, (∏ x ∈ S, βx x) * fpVal δ S.card
    0 < Wpω ∧ 0 < Wω ∧ Wω ≤ (8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2) * Wpω := by
  intro Wω Wpω
  have hβS_pos : ∀ S ∈ ω.powerset, 0 < ∏ x ∈ S, βx x := fun S hS =>
    Finset.prod_pos (fun x hx => hβ0 x (Finset.mem_powerset.mp hS hx))
  have hWp_ge1 : (1 : ℝ) ≤ Wpω := by
    have h0 : (∏ x ∈ (∅ : Finset (Fin N)), βx x) * fpVal δ (∅ : Finset (Fin N)).card = 1 := by
      simp [fpVal, Nat.choose]
    calc (1 : ℝ) = (∏ x ∈ (∅ : Finset (Fin N)), βx x) * fpVal δ (∅ : Finset (Fin N)).card := h0.symm
      _ ≤ Wpω := Finset.single_le_sum (f := fun S => (∏ x ∈ S, βx x) * fpVal δ S.card)
          (fun S hS => mul_nonneg (hβS_pos S hS).le (fpVal_nonneg δ S.card))
          (Finset.empty_mem_powerset ω)
  have hWp_pos : 0 < Wpω := by linarith
  have hstep : ∀ S ∈ ω.powerset, S.card < 3 →
      fVal δ S.card ≤ Real.exp (δ + 4 * δ ^ 2) * fpVal δ S.card := by
    intro S _ hlt
    have hs3 : S.card ≤ 3 := hlt.le
    rcases (fVal_eq_cases δ hs3) with ⟨f0, f1, f2, _⟩
    rcases (fpVal_eq_cases δ hs3) with ⟨p0, p1, p2, _⟩
    have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
    rcases hc with h | h | h
    · rw [f0 h, p0 h, mul_one]; exact Real.one_le_exp (by positivity)
    · rw [f1 h, p1 h, ← Real.exp_add]
      exact Real.one_le_exp (by nlinarith [sq_nonneg δ])
    · rw [f2 h, p2 h, ← Real.exp_add]
      apply le_of_eq; congr 1; ring
  have hW_sub_le : (∑ S ∈ ω.powerset.filter (fun S => S.card < 3),
        (∏ x ∈ S, βx x) * fVal δ S.card) ≤ Real.exp (δ + 4 * δ ^ 2) * Wpω := by
    calc _ ≤ ∑ S ∈ ω.powerset.filter (fun S => S.card < 3),
              Real.exp (δ + 4 * δ ^ 2) * ((∏ x ∈ S, βx x) * fpVal δ S.card) := by
              refine Finset.sum_le_sum (fun S hS => ?_)
              have hm := Finset.mem_filter.mp hS
              have hle := hstep S hm.1 hm.2
              nlinarith [hβS_pos S hm.1, hle]
      _ = Real.exp (δ + 4 * δ ^ 2) *
            ∑ S ∈ ω.powerset.filter (fun S => S.card < 3), (∏ x ∈ S, βx x) * fpVal δ S.card := by
              rw [← Finset.mul_sum]
      _ ≤ Real.exp (δ + 4 * δ ^ 2) * Wpω := by
              apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun S hS _ => mul_nonneg (hβS_pos S hS).le (fpVal_nonneg δ S.card))
  have hW_le : Wω ≤ (8 / 7 : ℝ) * ∑ S ∈ ω.powerset.filter (fun S => S.card < 3),
        (∏ x ∈ S, βx x) * fVal δ S.card := by
    by_cases h3 : ω.card < 3
    · have hfilt : ω.powerset.filter (fun S => S.card < 3) = ω.powerset := by
        ext S; simp only [mem_filter, mem_powerset]
        exact ⟨fun h => h.1, fun h => ⟨h, lt_of_le_of_lt (Finset.card_le_card h) h3⟩⟩
      rw [hfilt]
      have hnn : 0 ≤ ∑ S ∈ ω.powerset, (∏ x ∈ S, βx x) * fVal δ S.card :=
        Finset.sum_nonneg (fun S hS => mul_nonneg (hβS_pos S hS).le (fVal_pos δ S.card).le)
      linarith
    · have hcard3 : ω.card = 3 := by omega
      have hsplit : Wω = (∑ S ∈ ω.powerset.filter (fun S => S.card < 3),
            (∏ x ∈ S, βx x) * fVal δ S.card) + (∏ x ∈ ω, βx x) * fVal δ 3 := by
        have herase : ω.powerset.filter (fun S => S.card < 3) = ω.powerset.erase ω := by
          ext S; simp only [mem_filter, mem_powerset, mem_erase]
          constructor
          · rintro ⟨hS, hlt⟩; exact ⟨fun heq => by rw [heq, hcard3] at hlt; omega, hS⟩
          · rintro ⟨hne, hS⟩
            refine ⟨hS, ?_⟩
            have hle : S.card ≤ 3 := (Finset.card_le_card hS).trans_eq hcard3
            by_contra hge
            have heq : S = ω := Finset.eq_of_subset_of_card_le hS (by omega)
            exact hne heq
        rw [herase]
        have := Finset.add_sum_erase ω.powerset (fun S => (∏ x ∈ S, βx x) * fVal δ S.card)
          (Finset.mem_powerset.mpr Subset.rfl)
        rw [hcard3] at this
        linarith
      have hdom : ∀ S ∈ ω.powerset.filter (fun S => S.card < 3),
          (∏ x ∈ ω, βx x) * fVal δ 3 ≤ (∏ x ∈ S, βx x) * fVal δ S.card := by
        intro S hS
        have hSsub : S ⊆ ω := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
        have hβle : ∏ x ∈ ω, βx x ≤ ∏ x ∈ S, βx x := by
          rw [← Finset.prod_sdiff hSsub]
          have hrest : ∏ x ∈ ω \ S, βx x ≤ 1 :=
            Finset.prod_le_one (fun x hx => (hβ0 x (Finset.mem_sdiff.mp hx).1).le)
              (fun x hx => hβ1 x (Finset.mem_sdiff.mp hx).1)
          have hS_nn : 0 ≤ ∏ x ∈ S, βx x := (hβS_pos S (Finset.mem_powerset.mpr hSsub)).le
          nlinarith
        have hfle : fVal δ 3 ≤ fVal δ S.card := by
          unfold fVal
          apply Real.exp_le_exp.mpr
          have hlt := (Finset.mem_filter.mp hS).2
          have hc2 : S.card.choose 2 ≤ (3 : ℕ).choose 2 := Nat.choose_le_choose 2 hlt.le
          have hc3 : S.card.choose 3 ≤ (3 : ℕ).choose 3 := Nat.choose_le_choose 3 hlt.le
          have h2r : (S.card.choose 2 : ℝ) ≤ ((3 : ℕ).choose 2 : ℝ) := by exact_mod_cast hc2
          have h3r : (S.card.choose 3 : ℝ) ≤ ((3 : ℕ).choose 3 : ℝ) := by exact_mod_cast hc3
          nlinarith [hδ, sq_nonneg δ]
        exact mul_le_mul hβle hfle (fVal_pos δ 3).le (hβS_pos S (Finset.mem_powerset.mpr hSsub)).le
      have hcard_filt : (ω.powerset.filter (fun S => S.card < 3)).card = 7 := by
        have herase : ω.powerset.filter (fun S => S.card < 3) = ω.powerset.erase ω := by
          ext S; simp only [mem_filter, mem_powerset, mem_erase]
          constructor
          · rintro ⟨hS, hlt⟩; exact ⟨fun heq => by rw [heq, hcard3] at hlt; omega, hS⟩
          · rintro ⟨hne, hS⟩
            refine ⟨hS, ?_⟩
            have hle : S.card ≤ 3 := (Finset.card_le_card hS).trans_eq hcard3
            by_contra hge
            exact hne (Finset.eq_of_subset_of_card_le hS (by omega))
        rw [herase, Finset.card_erase_of_mem (Finset.mem_powerset.mpr Subset.rfl),
            Finset.card_powerset, hcard3]; norm_num
      have h7 : 7 * ((∏ x ∈ ω, βx x) * fVal δ 3) ≤
          ∑ S ∈ ω.powerset.filter (fun S => S.card < 3), (∏ x ∈ S, βx x) * fVal δ S.card := by
        calc 7 * ((∏ x ∈ ω, βx x) * fVal δ 3)
            = ∑ _S ∈ ω.powerset.filter (fun S => S.card < 3), (∏ x ∈ ω, βx x) * fVal δ 3 := by
                rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]; norm_num
          _ ≤ _ := Finset.sum_le_sum hdom
      linarith [hsplit, h7]
  have hW_pos : 0 < Wω := by
    have h0 : (∏ x ∈ (∅ : Finset (Fin N)), βx x) * fVal δ (∅ : Finset (Fin N)).card = 1 := by
      simp [fVal]
    have hge1 : (1 : ℝ) ≤ Wω :=
      h0.symm.le.trans (Finset.single_le_sum (f := fun S => (∏ x ∈ S, βx x) * fVal δ S.card)
        (fun S hS => mul_nonneg (hβS_pos S hS).le (fVal_pos δ S.card).le)
        (Finset.empty_mem_powerset ω))
    linarith
  exact ⟨hWp_pos, hW_pos, by
    calc Wω ≤ (8 / 7 : ℝ) * ∑ S ∈ ω.powerset.filter (fun S => S.card < 3),
              (∏ x ∈ S, βx x) * fVal δ S.card := hW_le
      _ ≤ (8 / 7 : ℝ) * (Real.exp (δ + 4 * δ ^ 2) * Wpω) :=
              mul_le_mul_of_nonneg_left hW_sub_le (by norm_num)
      _ = (8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2) * Wpω := by ring⟩

/-- `fVal s - fpVal s ≤ (2 + 4 δ) * δ^(3 - s) * fVal s` for `s ∈ {1, 2, 3}` (and `= 0` at `s = 0`). -/
private lemma fVal_sub_fpVal_le {δ : ℝ} (hδ : 0 < δ) {s : ℕ} (hs : s ≤ 3) :
    fVal δ s - fpVal δ s ≤
      if s = 0 then 0 else (2 + 4 * δ) * δ ^ (3 - s) * fVal δ s := by
  rcases fVal_eq_cases δ hs with ⟨f0, f1, f2, f3⟩
  rcases fpVal_eq_cases δ hs with ⟨p0, p1, p2, p3⟩
  have hc : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
  rcases hc with rfl | rfl | rfl | rfl
  · simp [f0 rfl, p0 rfl]
  · simp only [show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, f1 rfl, p1 rfl, mul_one,
               show (3 - 1 : ℕ) = 2 by decide]
    have h := Real.add_one_le_exp (-(2 * δ ^ 2))
    nlinarith [sq_nonneg δ, hδ]
  · simp only [show (2 : ℕ) ≠ 0 by decide, ↓reduceIte, f2 rfl, p2 rfl,
               show (3 - 2 : ℕ) = 1 by decide, pow_one]
    have h := Real.add_one_le_exp (-(δ + 4 * δ ^ 2))
    have hsplit : Real.exp (-(6 * δ ^ 2 + δ)) =
        Real.exp (-(δ + 4 * δ ^ 2)) * Real.exp (-(2 * δ ^ 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    have hp : 0 < Real.exp (-(2 * δ ^ 2)) := Real.exp_pos _
    nlinarith [h, hp, hδ]
  · simp only [show (3 : ℕ) ≠ 0 by decide, ↓reduceIte, p3 rfl, sub_zero,
               show (3 - 3 : ℕ) = 0 by decide, pow_zero, mul_one]
    nlinarith [fVal_pos δ 3, hδ]

/-- Elementary 1D optimization for Claim 5: for `d ≥ 10^9` and `p ∈ (0, 1)`,
`p * u + (43/100) * (1 - p) * log ((1 - p) / p) ≥ (1 / 10) * log d`. -/
private lemma claim5_min_p_ge {d : ℕ} (hd : 10 ^ 9 ≤ d)
    {u p : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ)) (hp0 : 0 < p) (hp1 : p < 1) :
    (1 / 10 : ℝ) * Real.log (d : ℝ) ≤
      p * u + (43 / 100 : ℝ) * (1 - p) * Real.log ((1 - p) / p) := by
  set L := Real.log (d : ℝ)
  have hL_ge : (20 : ℝ) ≤ L := log_ge_20_of_ge_1e9 hd
  have hLu : L / u ≤ 9 / 100 := log_div_u_le_9_div_100 hd hu hu3
  let pcut : ℝ := (1 / 8 : ℝ) * L / u
  have hpcut_pos : 0 < pcut := by positivity
  have hpcut_le : pcut ≤ 1 / 80 := by
    dsimp [pcut]
    rw [show (1 / 8 : ℝ) * L / u = (1 / 8 : ℝ) * (L / u) by ring]
    linarith [hLu]
  by_cases hp : pcut ≤ p
  · -- Case 1: p ≥ pcut. Bound (1 - p) * log((1 - p) / p) ≥ -p ≥ -1!
    have hlog_ge : -1 ≤ (1 - p) * Real.log ((1 - p) / p) := by
      have hlow : 1 - p / (1 - p) ≤ Real.log ((1 - p) / p) := by
        have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < p / (1 - p))
        have hneg : Real.log (p / (1 - p)) = -Real.log ((1 - p) / p) := by
          rw [← Real.log_inv, inv_div]
        linarith
      have hmul := mul_le_mul_of_nonneg_left hlow (by linarith : (0 : ℝ) ≤ 1 - p)
      have heq : (1 - p) * (1 - p / (1 - p)) = 1 - 2 * p := by
        field_simp [show (1 - p) ≠ 0 by linarith]; ring
      linarith
    have hpu : (1 / 8 : ℝ) * L ≤ p * u := by
      have := mul_le_mul_of_nonneg_right hp hu.le
      dsimp [pcut] at this
      rwa [div_mul_cancel₀ _ hu.ne'] at this
    linarith [hpu, hlog_ge, hL_ge]
  · -- Case 2: p < pcut ≤ 1/80
    push Not at hp
    have h1mp : (79 / 80 : ℝ) ≤ 1 - p := by linarith
    have hratio : (79 / 10 : ℝ) * u / L ≤ (1 - p) / p := by
      rw [div_le_div_iff₀ (by linarith) hp0]
      have hpu : p * u < (1 / 8 : ℝ) * L := by
        have := mul_lt_mul_of_pos_right hp hu
        dsimp [pcut] at this
        rwa [div_mul_cancel₀ _ hu.ne'] at this
      nlinarith [h1mp, hpu, hL_ge, hu]
    have hlogL : Real.log L ≤ L / 20 + 2 := by
      have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < L / 20)
      rw [Real.log_div (by linarith) (by norm_num)] at this
      linarith [log_20_le_3]
    have hlogu : Real.log u = (1 / 3 : ℝ) * L := by
      change Real.log u = (1 / 3 : ℝ) * Real.log (d : ℝ)
      rw [← hu3, Real.log_pow]; push_cast; ring
    have hlog_ge : (17 / 60 : ℝ) * L ≤ Real.log ((1 - p) / p) := by
      calc (17 / 60 : ℝ) * L
          ≤ 2 + (1 / 3 : ℝ) * L - (L / 20 + 2) := by linarith
        _ ≤ Real.log (79 / 10 : ℝ) + Real.log u - Real.log L := by
            linarith [log_79_div_10_ge_2, hlogu, hlogL]
        _ = Real.log ((79 / 10 : ℝ) * u / L) := by
            symm
            rw [Real.log_div (by positivity) (by linarith),
                Real.log_mul (by norm_num : (79 / 10 : ℝ) ≠ 0) hu.ne']
        _ ≤ Real.log ((1 - p) / p) := Real.log_le_log (by positivity) hratio
    have hpu_nn : 0 ≤ p * u := by positivity
    nlinarith [h1mp, hlog_ge, hpu_nn, hL_ge]

private lemma exp_2_div_1000_le : Real.exp (2 / 1000 : ℝ) ≤ 1003 / 1000 := by
  have h := Real.exp_bound (x := (2 / 1000 : ℝ)) (n := 3) (by norm_num) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

/-! ### 7. Exact Weight Decomposition & Claim 5 (Tower Property) -/

/-- Conditional expectation lower bound for a fixed vertex `v` and fixed exterior `Iv`. -/
private lemma claim5_cond_EXv_ge {N d : ℕ} (hd : 10 ^ 9 ≤ d)
    {H : Uniform4Hypergraph N} (hls : IsLocallySparse H)
    {u l3 : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ))
    (hl3 : 0 < l3) (hl33 : l3 ^ 3 = Real.log (d : ℝ))
    (v : Fin N)
    (Iv : Finset (Fin N)) (hIv_disj : Disjoint Iv (insert v (nbr H v)))
    (hIv_indep : IsIndep H Iv) :
    let δ := (1 / 3 : ℝ) * l3 / u
    let grp := (indepSets H).filter (fun I => I \ insert v (nbr H v) = Iv)
    let Wg := ∑ I ∈ grp, wt H δ I
    0 < Wg ∧ (1 / 10 : ℝ) * Real.log (d : ℝ) * Wg ≤ ∑ I ∈ grp, wt H δ I * Xv H u δ v I := by
  classical
  intro δ grp Wg
  rcases hls with ⟨hlin, hno3⟩
  have hδ : 0 < δ := by positivity
  have hδ_le : δ ≤ 1 / 1000 := delta_le_1_div_1000 hd hu hu3 hl3 hl33
  set E := edgesAt H v
  let ω (e : Finset (Fin N)) : Finset (Fin N) := (e.erase v).filter (fun x => IsIndep H (Iv ∪ {x}))
  have hdisj : Set.PairwiseDisjoint (E : Set (Finset (Fin N))) ω := by
    intro e1 h1 e2 h2 hne
    exact (disjoint_erase_edgesAt hlin h1 h2 hne).mono
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  let U : Finset (Fin N) := E.biUnion ω
  let b2 : ℝ := Real.exp (-(2 * δ ^ 2))
  let b3 : ℝ := Real.exp (-δ)
  let βx (x : Fin N) : ℝ :=
    Real.exp (-(∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
      (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ))))
  have hβ0 : ∀ x, 0 < βx x := fun x => Real.exp_pos _
  have hβ1 : ∀ x, βx x ≤ 1 := fun x => Real.exp_le_one_iff.mpr (by
    apply neg_nonpos.mpr
    exact Finset.sum_nonneg (fun _ _ => by positivity))
  have hU_sub_nbr : U ⊆ nbr H v := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨e, he, hxe⟩
    exact Finset.mem_biUnion.mpr ⟨e, he, (Finset.mem_filter.mp hxe).1⟩
  have hU_disj_Iv : Disjoint Iv U :=
    hIv_disj.mono_right (hU_sub_nbr.trans (Finset.subset_insert v _))
  have hv_notin_U : v ∉ U := fun hvU =>
    (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_biUnion.mp hvU).choose_spec.2).1).1 rfl
  have hv_notin_Iv : v ∉ Iv := fun hvI =>
    Finset.disjoint_left.mp hIv_disj hvI (Finset.mem_insert_self v _)
  -- Helper: exact intersection identity for h ∈ H.edges with v ∉ h and S ⊆ U
  have hwt_union : ∀ S ⊆ U,
      wt H δ (Iv ∪ S) = wt H δ Iv * ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) * fVal δ (S ∩ ω e).card := by
    intro S hSU
    have hZ_diff : Zfun H δ (Iv ∪ S) = Zfun H δ Iv +
        ∑ e ∈ E, (2 * δ ^ 2 * ((S ∩ ω e).card.choose 2 : ℝ) + δ * ((S ∩ ω e).card.choose 3 : ℝ)) +
        ∑ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
          (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) := by
      unfold Zfun
      rw [card_shadow_eq_sum_edges hlin (by decide) (Iv ∪ S),
          card_shadow_eq_sum_edges hlin (by decide) (Iv ∪ S),
          card_shadow_eq_sum_edges hlin (by decide) Iv,
          card_shadow_eq_sum_edges hlin (by decide) Iv]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      -- Split H.edges into E (= v ∈ h) and H.edges \ E (= v ∉ h)
      have hsplit_E : ∀ f : Finset (Fin N) → ℝ,
          ∑ h ∈ H.edges, f h = (∑ e ∈ E, f e) + ∑ h ∈ H.edges.filter (fun h => v ∉ h), f h := by
        intro f
        simpa [E, edgesAt, add_comm] using (Finset.sum_filter_add_sum_filter_not H.edges (fun h => v ∈ h) f).symm
      rw [hsplit_E, hsplit_E]
      -- On E: e ∩ Iv = ∅ and e ∩ S = S ∩ ω e
      have hE_Iv : ∀ e ∈ E,
          2 * δ ^ 2 * (((e ∩ Iv).card).choose 2 : ℝ) + δ * (((e ∩ Iv).card).choose 3 : ℝ) = 0 := by
        intro e he
        have hem : e ∩ Iv = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxe := (Finset.mem_inter.mp hx).1
          have hxI := (Finset.mem_inter.mp hx).2
          by_cases hxv : x = v
          · exact hv_notin_Iv (hxv ▸ hxI)
          · exact Finset.disjoint_left.mp hIv_disj hxI
              (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩))
        simp [hem]
      have hE_US : ∀ e ∈ E, e ∩ (Iv ∪ S) = S ∩ ω e := by
        intro e he; ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hxe, hxI | hxS⟩
          · by_cases hxv : x = v
            · exact (hv_notin_Iv (hxv ▸ hxI)).elim
            · exact (Finset.disjoint_left.mp hIv_disj hxI
                (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩))).elim
          · rcases Finset.mem_biUnion.mp (hSU hxS) with ⟨e', he', hxe'⟩
            have heq : e' = e := by
              by_contra hne
              have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hxe').1).1
              have h1 := Finset.mem_erase.mpr ⟨hxv, hxe⟩
              have h2 := (Finset.mem_filter.mp hxe').1
              exact Finset.disjoint_left.mp (disjoint_erase_edgesAt hlin he he' (Ne.symm hne)) h1 h2
            subst heq; exact ⟨hxS, hxe'⟩
        · rintro ⟨hxS, hxw⟩
          exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hxw).1).2, Or.inr hxS⟩
      rw [Finset.sum_congr rfl hE_Iv, Finset.sum_const_zero, zero_add]
      have hE_sum : ∑ e ∈ E,
          (2 * δ ^ 2 * (((e ∩ (Iv ∪ S)).card).choose 2 : ℝ) + δ * (((e ∩ (Iv ∪ S)).card).choose 3 : ℝ)) =
          ∑ e ∈ E, (2 * δ ^ 2 * ((S ∩ ω e).card.choose 2 : ℝ) + δ * ((S ∩ ω e).card.choose 3 : ℝ)) :=
        Finset.sum_congr rfl (fun e he => by rw [hE_US e he])
      rw [hE_sum]
      -- On H.edges \ E (v ∉ h): (h ∩ S).card ≤ 1!
      have hswap : ∑ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
            (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) =
          ∑ h ∈ H.edges.filter (fun h => v ∉ h),
            ∑ x ∈ S, if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
        have : ∀ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) =
            ∑ h ∈ H.edges.filter (fun h => v ∉ h), if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
          intro x _
          rw [← Finset.sum_filter, Finset.filter_filter]
        rw [Finset.sum_congr rfl this, Finset.sum_comm]
      rw [hswap]
      have hdiff_h : ∀ h ∈ H.edges.filter (fun h => v ∉ h),
          (2 * δ ^ 2 * (((h ∩ (Iv ∪ S)).card).choose 2 : ℝ) + δ * (((h ∩ (Iv ∪ S)).card).choose 3 : ℝ)) =
          (2 * δ ^ 2 * (((h ∩ Iv).card).choose 2 : ℝ) + δ * (((h ∩ Iv).card).choose 3 : ℝ)) +
          ∑ x ∈ S, if x ∈ h then
            (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
        intro h hh
        have hhe : h ∈ H.edges := (Finset.mem_filter.mp hh).1
        have hvh : v ∉ h := (Finset.mem_filter.mp hh).2
        have hle1 : (h ∩ S).card ≤ 1 :=
          (Finset.card_le_card (Finset.inter_subset_inter_left (hSU.trans hU_sub_nbr))).trans
            (card_inter_nbr_le_one ⟨hlin, hno3⟩ hhe hvh)
        have hdisj_h : Disjoint (h ∩ Iv) (h ∩ S) :=
          hU_disj_Iv.mono Finset.inter_subset_right (Finset.inter_subset_right.trans hSU)
        have hcard_u : (h ∩ (Iv ∪ S)).card = (h ∩ Iv).card + (h ∩ S).card := by
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj_h]
        have hsum_h : (∑ x ∈ S, if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0) =
            ((h ∩ S).card : ℝ) *
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfeq : S.filter (fun x => x ∈ h) = h ∩ S := by ext x; simp [and_comm]
          rw [hfeq]
        rw [hcard_u, hsum_h]
        have hc01 : (h ∩ S).card = 0 ∨ (h ∩ S).card = 1 := by omega
        rcases hc01 with h0 | h1
        · simp [h0]
        · rw [h1, Nat.choose_succ_succ, Nat.choose_succ_succ]
          push_cast; simp [Nat.choose_one_right]; ring
      rw [Finset.sum_congr rfl hdiff_h, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    -- Exponentiate -hZ_diff
    unfold wt
    rw [hZ_diff]
    have hprod_S : ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) = ∏ x ∈ S, βx x := by
      rw [← Finset.prod_biUnion]
      · congr 1
        rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hSU]
      · intro e1 h1 e2 h2 hne
        exact (hdisj h1 h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hprod_eq : ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) * fVal δ (S ∩ ω e).card =
        (∏ x ∈ S, βx x) * ∏ e ∈ E, fVal δ (S ∩ ω e).card := by
      rw [Finset.prod_mul_distrib, hprod_S]
    rw [hprod_eq]
    dsimp [βx, fVal]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [Finset.sum_neg_distrib]; ring
  -- Also exact weight for insert v (Iv ∪ S) when every |S ∩ ω e| < 3
  have hwt_insert : ∀ S ⊆ U, (∀ e ∈ E, (S ∩ ω e).card < 3) →
      wt H δ (insert v (Iv ∪ S)) =
        wt H δ Iv * ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) * fpVal δ (S ∩ ω e).card := by
    intro S hSU hlt3
    have hZ_diff : Zfun H δ (insert v (Iv ∪ S)) = Zfun H δ Iv +
        ∑ e ∈ E, (2 * δ ^ 2 * (((S ∩ ω e).card + 1).choose 2 : ℝ) + δ * (((S ∩ ω e).card + 1).choose 3 : ℝ)) +
        ∑ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
          (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) := by
      unfold Zfun
      rw [card_shadow_eq_sum_edges hlin (by decide) (insert v (Iv ∪ S)),
          card_shadow_eq_sum_edges hlin (by decide) (insert v (Iv ∪ S)),
          card_shadow_eq_sum_edges hlin (by decide) Iv,
          card_shadow_eq_sum_edges hlin (by decide) Iv]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsplit_E : ∀ f : Finset (Fin N) → ℝ,
          ∑ h ∈ H.edges, f h = (∑ e ∈ E, f e) + ∑ h ∈ H.edges.filter (fun h => v ∉ h), f h := by
        intro f
        simpa [E, edgesAt, add_comm] using (Finset.sum_filter_add_sum_filter_not H.edges (fun h => v ∈ h) f).symm
      rw [hsplit_E, hsplit_E]
      have hE_Iv : ∀ e ∈ E,
          2 * δ ^ 2 * (((e ∩ Iv).card).choose 2 : ℝ) + δ * (((e ∩ Iv).card).choose 3 : ℝ) = 0 := by
        intro e he
        have hem : e ∩ Iv = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro x hx
          have hxe := (Finset.mem_inter.mp hx).1; have hxI := (Finset.mem_inter.mp hx).2
          by_cases hxv : x = v
          · exact hv_notin_Iv (hxv ▸ hxI)
          · exact Finset.disjoint_left.mp hIv_disj hxI
              (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩))
        simp [hem]
      have hE_vUS : ∀ e ∈ E, e ∩ insert v (Iv ∪ S) = insert v (S ∩ ω e) := by
        intro e he; ext x
        simp only [mem_inter, mem_insert, mem_union]
        constructor
        · rintro ⟨hxe, rfl | hxI | hxS⟩
          · exact Or.inl rfl
          · by_cases hxv : x = v
            · exact Or.inl hxv
            · exact (Finset.disjoint_left.mp hIv_disj hxI
                (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩))).elim
          · rcases Finset.mem_biUnion.mp (hSU hxS) with ⟨e', he', hxe'⟩
            have heq : e' = e := by
              by_contra hne
              have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp hxe').1).1
              exact Finset.disjoint_left.mp (disjoint_erase_edgesAt hlin he he' (Ne.symm hne))
                (Finset.mem_erase.mpr ⟨hxv, hxe⟩) (Finset.mem_filter.mp hxe').1
            subst heq; exact Or.inr ⟨hxS, hxe'⟩
        · rintro (rfl | ⟨hxS, hxw⟩)
          · exact ⟨(Finset.mem_filter.mp he).2, Or.inl rfl⟩
          · exact ⟨(Finset.mem_erase.mp (Finset.mem_filter.mp hxw).1).2, Or.inr (Or.inr hxS)⟩
      rw [Finset.sum_congr rfl hE_Iv, Finset.sum_const_zero, zero_add]
      have hE_sum : ∑ e ∈ E,
          (2 * δ ^ 2 * (((e ∩ insert v (Iv ∪ S)).card).choose 2 : ℝ) +
           δ * (((e ∩ insert v (Iv ∪ S)).card).choose 3 : ℝ)) =
          ∑ e ∈ E, (2 * δ ^ 2 * (((S ∩ ω e).card + 1).choose 2 : ℝ) +
                    δ * (((S ∩ ω e).card + 1).choose 3 : ℝ)) := by
        refine Finset.sum_congr rfl (fun e he => ?_)
        have hv_no : v ∉ S ∩ ω e := fun hv' => hv_notin_U (by
          exact Finset.mem_biUnion.mpr ⟨e, he, (Finset.mem_inter.mp hv').2⟩)
        rw [hE_vUS e he, Finset.card_insert_of_notMem hv_no]
      rw [hE_sum]
      have hswap : ∑ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
            (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) =
          ∑ h ∈ H.edges.filter (fun h => v ∉ h),
            ∑ x ∈ S, if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
        have : ∀ x ∈ S, ∑ h ∈ H.edges.filter (fun h => v ∉ h ∧ x ∈ h),
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) =
            ∑ h ∈ H.edges.filter (fun h => v ∉ h), if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
          intro x _; rw [← Finset.sum_filter, Finset.filter_filter]
        rw [Finset.sum_congr rfl this, Finset.sum_comm]
      rw [hswap]
      have hdiff_h : ∀ h ∈ H.edges.filter (fun h => v ∉ h),
          (2 * δ ^ 2 * (((h ∩ insert v (Iv ∪ S)).card).choose 2 : ℝ) +
           δ * (((h ∩ insert v (Iv ∪ S)).card).choose 3 : ℝ)) =
          (2 * δ ^ 2 * (((h ∩ Iv).card).choose 2 : ℝ) + δ * (((h ∩ Iv).card).choose 3 : ℝ)) +
          ∑ x ∈ S, if x ∈ h then
            (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0 := by
        intro h hh
        have hhe : h ∈ H.edges := (Finset.mem_filter.mp hh).1
        have hvh : v ∉ h := (Finset.mem_filter.mp hh).2
        have hhint : h ∩ insert v (Iv ∪ S) = h ∩ (Iv ∪ S) := by
          ext x; simp only [mem_inter, mem_insert]
          constructor
          · rintro ⟨hxh, rfl | h'⟩; exact (hvh hxh).elim; exact ⟨hxh, h'⟩
          · rintro ⟨hxh, h'⟩; exact ⟨hxh, Or.inr h'⟩
        rw [hhint]
        have hle1 : (h ∩ S).card ≤ 1 :=
          (Finset.card_le_card (Finset.inter_subset_inter_left (hSU.trans hU_sub_nbr))).trans
            (card_inter_nbr_le_one ⟨hlin, hno3⟩ hhe hvh)
        have hdisj_h : Disjoint (h ∩ Iv) (h ∩ S) :=
          hU_disj_Iv.mono Finset.inter_subset_right (Finset.inter_subset_right.trans hSU)
        have hcard_u : (h ∩ (Iv ∪ S)).card = (h ∩ Iv).card + (h ∩ S).card := by
          rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisj_h]
        have hsum_h : (∑ x ∈ S, if x ∈ h then
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) else 0) =
            ((h ∩ S).card : ℝ) *
              (2 * δ ^ 2 * ((h ∩ Iv).card : ℝ) + δ * (((h ∩ Iv).card).choose 2 : ℝ)) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hfeq : S.filter (fun x => x ∈ h) = h ∩ S := by ext x; simp [and_comm]
          rw [hfeq]
        rw [hcard_u, hsum_h]
        have hc01 : (h ∩ S).card = 0 ∨ (h ∩ S).card = 1 := by omega
        rcases hc01 with h0 | h1
        · simp [h0]
        · rw [h1, Nat.choose_succ_succ, Nat.choose_succ_succ]
          push_cast; simp [Nat.choose_one_right]; ring
      rw [Finset.sum_congr rfl hdiff_h, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    unfold wt
    rw [hZ_diff]
    have hprod_S : ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) = ∏ x ∈ S, βx x := by
      rw [← Finset.prod_biUnion]
      · congr 1; rw [← Finset.inter_biUnion, Finset.inter_eq_left.mpr hSU]
      · intro e1 h1 e2 h2 hne
        exact (hdisj h1 h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have hprod_eq : ∏ e ∈ E, (∏ x ∈ S ∩ ω e, βx x) * fpVal δ (S ∩ ω e).card =
        (∏ x ∈ S, βx x) * ∏ e ∈ E, fpVal δ (S ∩ ω e).card := by
      rw [Finset.prod_mul_distrib, hprod_S]
    rw [hprod_eq]
    have hfp_eq : ∀ e ∈ E, fpVal δ (S ∩ ω e).card =
        Real.exp (-(2 * δ ^ 2 * (((S ∩ ω e).card + 1).choose 2 : ℝ) +
                    δ * (((S ∩ ω e).card + 1).choose 3 : ℝ))) :=
      fun e he => by unfold fpVal; exact if_pos (hlt3 e he)
    rw [Finset.prod_congr rfl hfp_eq]
    dsimp [βx]
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add, ← Real.exp_add]
    congr 1; simp only [Finset.sum_neg_distrib]; ring
  -- Independence characterization for Iv ∪ S and insert v (Iv ∪ S)
  have hindep_US : ∀ S ⊆ U, IsIndep H (Iv ∪ S) := by
    intro S hSU h he hsub
    by_cases hvh : v ∈ h
    · have hhe : h ∈ E := Finset.mem_filter.mpr ⟨he, hvh⟩
      have hv_in : v ∈ Iv ∪ S := hsub hvh
      rcases Finset.mem_union.mp hv_in with hvI | hvS
      · exact hv_notin_Iv hvI
      · exact hv_notin_U (hSU hvS)
    · have hle1 : (h ∩ S).card ≤ 1 :=
        (Finset.card_le_card (Finset.inter_subset_inter_left (hSU.trans hU_sub_nbr))).trans
          (card_inter_nbr_le_one ⟨hlin, hno3⟩ he hvh)
      have hcard_h : h.card = 4 := H.card_eq h he
      by_cases h0 : (h ∩ S).card = 0
      · apply hIv_indep h he
        intro x hxh
        rcases Finset.mem_union.mp (hsub hxh) with hxI | hxS
        · exact hxI
        · exact (Finset.notMem_empty x (Finset.card_eq_zero.mp h0 ▸ Finset.mem_inter.mpr ⟨hxh, hxS⟩)).elim
      · have h1 : (h ∩ S).card = 1 := by omega
        rcases Finset.card_eq_one.mp h1 with ⟨x, hx_eq⟩
        have hmem_x : x ∈ h ∩ S := hx_eq ▸ Finset.mem_singleton_self x
        have hxS : x ∈ S := (Finset.mem_inter.mp hmem_x).2
        rcases Finset.mem_biUnion.mp (hSU hxS) with ⟨e', _, hxe'⟩
        have hx_ind : IsIndep H (Iv ∪ {x}) := (Finset.mem_filter.mp hxe').2
        apply hx_ind h he
        intro y hyh
        rcases Finset.mem_union.mp (hsub hyh) with hyI | hyS
        · exact Finset.mem_union_left _ hyI
        · have hyx : y = x := Finset.mem_singleton.mp (hx_eq ▸ Finset.mem_inter.mpr ⟨hyh, hyS⟩)
          exact Finset.mem_union_right _ (hyx ▸ Finset.mem_singleton_self x)
  have hindep_vUS : ∀ S ⊆ U, IsIndep H (insert v (Iv ∪ S)) ↔ ∀ e ∈ E, (S ∩ ω e).card < 3 := by
    intro S hSU
    constructor
    · intro hind e he
      by_contra hge
      have hcard_e : e.card = 4 := H.card_eq e (Finset.mem_filter.mp he).1
      have hsub_ω : (S ∩ ω e) ⊆ e.erase v :=
        Finset.inter_subset_right.trans (Finset.filter_subset _ _)
      have hle3 : (S ∩ ω e).card ≤ 3 :=
        (Finset.card_le_card hsub_ω).trans_eq (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, hcard_e])
      have heq_e : S ∩ ω e = e.erase v := Finset.eq_of_subset_of_card_le hsub_ω (by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, hcard_e]; omega)
      apply hind e (Finset.mem_filter.mp he).1
      intro x hxe
      by_cases hxv : x = v
      · exact hxv ▸ Finset.mem_insert_self v (Iv ∪ S)
      · have hxS : x ∈ S := (Finset.mem_inter.mp (heq_e.symm ▸ Finset.mem_erase.mpr ⟨hxv, hxe⟩)).1
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ hxS)
    · intro hlt3 h he hsub
      by_cases hvh : v ∈ h
      · have hhe : h ∈ E := Finset.mem_filter.mpr ⟨he, hvh⟩
        have hsub_S : h.erase v ⊆ S ∩ ω h := by
          intro x hx
          have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
          have hxh : x ∈ h := (Finset.mem_erase.mp hx).2
          rcases Finset.mem_insert.mp (hsub hxh) with rfl | hxUS
          · exact (hxv rfl).elim
          · rcases Finset.mem_union.mp hxUS with hxI | hxS
            · exact (Finset.disjoint_left.mp hIv_disj hxI
                (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨h, hhe, hx⟩))).elim
            · rcases Finset.mem_biUnion.mp (hSU hxS) with ⟨e', he', hxe'⟩
              have heq : e' = h := by
                by_contra hne
                exact Finset.disjoint_left.mp (disjoint_erase_edgesAt hlin hhe he' (Ne.symm hne))
                  hx (Finset.mem_filter.mp hxe').1
              subst heq; exact Finset.mem_inter.mpr ⟨hxS, hxe'⟩
        have hle := Finset.card_le_card hsub_S
        rw [Finset.card_erase_of_mem hvh, H.card_eq h he] at hle
        exact absurd hle (not_le_of_gt (hlt3 h hhe))
      · apply hindep_US S hSU h he
        intro x hxh
        rcases Finset.mem_insert.mp (hsub hxh) with rfl | hxUS
        · exact (hvh hxh).elim
        · exact hxUS
  -- Membership characterization for grp
  have hmem_grp0 : ∀ S ⊆ U, Iv ∪ S ∈ grp ∧ v ∉ Iv ∪ S := by
    intro S hSU
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hindep_US S hSU⟩, ?_⟩, ?_⟩
    · ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hxI | hxS, hxn⟩
        · exact hxI
        · exact (hxn (Finset.mem_insert_of_mem (hU_sub_nbr (hSU hxS)))).elim
      · intro hxI
        exact ⟨Or.inl hxI, Finset.disjoint_left.mp hIv_disj hxI⟩
    · intro hv
      rcases Finset.mem_union.mp hv with hvI | hvS
      · exact hv_notin_Iv hvI
      · exact hv_notin_U (hSU hvS)
  have hmem_grp1 : ∀ S ⊆ U, (∀ e ∈ E, (S ∩ ω e).card < 3) →
      insert v (Iv ∪ S) ∈ grp ∧ v ∈ insert v (Iv ∪ S) := by
    intro S hSU hlt3
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (hindep_vUS S hSU).mpr hlt3⟩, ?_⟩,
      Finset.mem_insert_self v _⟩
    ext x
    simp only [mem_sdiff, mem_insert, mem_union]
    constructor
    · rintro ⟨rfl | hxI | hxS, hxn⟩
      · exact (hxn (Or.inl rfl)).elim
      · exact hxI
      · exact (hxn (Or.inr (hU_sub_nbr (hSU hxS)))).elim
    · intro hxI
      exact ⟨Or.inr (Or.inl hxI), by simpa [Finset.mem_insert] using Finset.disjoint_left.mp hIv_disj hxI⟩
  have hgrp_sub : ∀ I ∈ grp, v ∉ I → I \ Iv ⊆ U ∧ I = Iv ∪ (I \ Iv) := by
    intro I hIg hvI
    have hI_indep : IsIndep H I := (Finset.mem_filter.mp (Finset.mem_filter.mp hIg).1).2
    have hI_ext : I \ insert v (nbr H v) = Iv := (Finset.mem_filter.mp hIg).2
    refine ⟨?_, ?_⟩
    · intro x hx
      have hxI : x ∈ I := (Finset.mem_sdiff.mp hx).1
      have hxIv : x ∉ Iv := (Finset.mem_sdiff.mp hx).2
      have hxv : x ≠ v := fun heq => hvI (heq ▸ hxI)
      have hxn : x ∈ nbr H v := by
        by_contra hnot
        exact hxIv (hI_ext ▸ Finset.mem_sdiff.mpr ⟨hxI, by simp [hxv, hnot]⟩)
      rcases Finset.mem_biUnion.mp hxn with ⟨e, he, hxe⟩
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
      intro h hh hsub
      apply hI_indep h hh
      intro y hyh
      rcases Finset.mem_union.mp (hsub hyh) with hyIv | hyx
      · exact (Finset.mem_sdiff.mp (hI_ext.symm ▸ hyIv)).1
      · exact (Finset.mem_singleton.mp hyx) ▸ hxI
    · ext x
      simp only [mem_union, mem_sdiff]
      constructor
      · intro hxI
        by_cases hxIv : x ∈ Iv
        · exact Or.inl hxIv
        · exact Or.inr ⟨hxI, hxIv⟩
      · rintro (hxIv | ⟨hxI, _⟩)
        · exact (Finset.mem_sdiff.mp (hI_ext.symm ▸ hxIv)).1
        · exact hxI
  -- Define per-edge sums
  let g0 (e : Finset (Fin N)) (T : Finset (Fin N)) : ℝ := (∏ x ∈ T, βx x) * fVal δ T.card
  let g1 (e : Finset (Fin N)) (T : Finset (Fin N)) : ℝ := (∏ x ∈ T, βx x) * fpVal δ T.card
  let hS (e : Finset (Fin N)) (T : Finset (Fin N)) : ℝ :=
    if T = ∅ then 0 else δ ^ (3 - T.card) * g0 e T
  let Wω (e : Finset (Fin N)) : ℝ := ∑ T ∈ (ω e).powerset, g0 e T
  let Wpω (e : Finset (Fin N)) : ℝ := ∑ T ∈ (ω e).powerset, g1 e T
  have hω_le3 : ∀ e ∈ E, (ω e).card ≤ 3 := fun e he =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
      (by rw [Finset.card_erase_of_mem (Finset.mem_filter.mp he).2, H.card_eq e (Finset.mem_filter.mp he).1])
  have hc4 : ∀ e ∈ E, 0 < Wpω e ∧ 0 < Wω e ∧ Wω e ≤ (8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2) * Wpω e :=
    fun e he => claim4_ratio_le hδ.le (ω e) (hω_le3 e he) βx (fun x _ => hβ0 x) (fun x _ => hβ1 x)
  let sum0 : ℝ := ∑ I ∈ grp.filter (fun I => v ∉ I), wt H δ I
  let sum1 : ℝ := ∑ I ∈ grp.filter (fun I => v ∈ I), wt H δ I
  have hsum0_eq : sum0 = wt H δ Iv * ∏ e ∈ E, Wω e := by
    have hbij : sum0 = ∑ S ∈ U.powerset, wt H δ (Iv ∪ S) := by
      refine (Finset.sum_bij (fun S _ => Iv ∪ S) ?_ ?_ ?_ ?_).symm
      · intro S hS
        have h := hmem_grp0 S (Finset.mem_powerset.mp hS)
        exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
      · intro S1 h1 S2 h2 heq
        have hd1 : Disjoint Iv S1 := hU_disj_Iv.mono_right (Finset.mem_powerset.mp h1)
        have hd2 : Disjoint Iv S2 := hU_disj_Iv.mono_right (Finset.mem_powerset.mp h2)
        have := congrArg (· \ Iv) heq
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
      · intro I hI
        have hIg := (Finset.mem_filter.mp hI).1
        have hvI := (Finset.mem_filter.mp hI).2
        have hspec := hgrp_sub I hIg hvI
        exact ⟨I \ Iv, Finset.mem_powerset.mpr hspec.1, hspec.2.symm⟩
      · intro _ _; rfl
    rw [hbij]
    calc ∑ S ∈ U.powerset, wt H δ (Iv ∪ S)
        = ∑ S ∈ U.powerset, wt H δ Iv * ∏ e ∈ E, g0 e (S ∩ ω e) :=
            Finset.sum_congr rfl (fun S hS => hwt_union S (Finset.mem_powerset.mp hS))
      _ = wt H δ Iv * ∑ S ∈ U.powerset, ∏ e ∈ E, g0 e (S ∩ ω e) := (Finset.mul_sum _ _ _).symm
      _ = wt H δ Iv * ∏ e ∈ E, Wω e := by
            congr 1; exact sum_powerset_biUnion_prod E ω hdisj g0
  have hsum1_eq : sum1 = wt H δ Iv * ∏ e ∈ E, Wpω e := by
    have hbij : sum1 = ∑ S ∈ U.powerset,
        if (∀ e ∈ E, (S ∩ ω e).card < 3) then wt H δ (insert v (Iv ∪ S)) else 0 := by
      rw [← Finset.sum_filter]
      refine (Finset.sum_bij (fun S _ => insert v (Iv ∪ S)) ?_ ?_ ?_ ?_).symm
      · intro S hS
        have hm := Finset.mem_filter.mp hS
        have h := hmem_grp1 S (Finset.mem_powerset.mp hm.1) hm.2
        exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
      · intro S1 h1 S2 h2 heq
        have h1U := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
        have h2U := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
        have hv1 : v ∉ S1 := fun hv => hv_notin_U (h1U hv)
        have hv2 : v ∉ S2 := fun hv => hv_notin_U (h2U hv)
        have hd1 : Disjoint Iv S1 := hU_disj_Iv.mono_right h1U
        have hd2 : Disjoint Iv S2 := hU_disj_Iv.mono_right h2U
        have heq' : Iv ∪ S1 = Iv ∪ S2 := by
          have := congrArg (·.erase v) heq
          simpa [Finset.erase_insert (show v ∉ Iv ∪ S1 by simp [hv_notin_Iv, hv1]),
                 Finset.erase_insert (show v ∉ Iv ∪ S2 by simp [hv_notin_Iv, hv2])] using this
        have := congrArg (· \ Iv) heq'
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
      · intro I hI
        have hIg := (Finset.mem_filter.mp hI).1
        have hvI := (Finset.mem_filter.mp hI).2
        have hI_indep : IsIndep H I := (Finset.mem_filter.mp (Finset.mem_filter.mp hIg).1).2
        have hI_ext : I \ insert v (nbr H v) = Iv := (Finset.mem_filter.mp hIg).2
        let S : Finset (Fin N) := (I.erase v) \ Iv
        have hSU : S ⊆ U := by
          intro x hx
          have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
          have hxI : x ∈ I := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2
          have hxIv : x ∉ Iv := (Finset.mem_sdiff.mp hx).2
          have hxn : x ∈ nbr H v := by
            by_contra hnot
            exact hxIv (hI_ext ▸ Finset.mem_sdiff.mpr ⟨hxI, by simp [hxv, hnot]⟩)
          rcases Finset.mem_biUnion.mp hxn with ⟨e, he, hxe⟩
          refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨hxe, ?_⟩⟩
          intro h hh hsub
          apply hI_indep h hh
          intro y hyh
          rcases Finset.mem_union.mp (hsub hyh) with hyIv | hyx
          · exact (Finset.mem_sdiff.mp (hI_ext.symm ▸ hyIv)).1
          · exact (Finset.mem_singleton.mp hyx) ▸ hxI
        have hIeq : I = insert v (Iv ∪ S) := by
          ext x
          constructor
          · intro hxI
            by_cases hxv : x = v
            · exact hxv ▸ Finset.mem_insert_self v (Iv ∪ S)
            · by_cases hxIv : x ∈ Iv
              · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ hxIv)
              · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, hxI⟩, hxIv⟩))
          · intro hx
            rcases Finset.mem_insert.mp hx with rfl | hxUS
            · exact hvI
            · rcases Finset.mem_union.mp hxUS with hxIv | hxS
              · exact (Finset.mem_sdiff.mp (hI_ext.symm ▸ hxIv)).1
              · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxS).1).2
        have hlt3 : ∀ e ∈ E, (S ∩ ω e).card < 3 := (hindep_vUS S hSU).mp (hIeq ▸ hI_indep)
        exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSU, hlt3⟩, hIeq.symm⟩
      · intro _ _; rfl
    rw [hbij]
    have hpt : ∀ S ∈ U.powerset,
        (if (∀ e ∈ E, (S ∩ ω e).card < 3) then wt H δ (insert v (Iv ∪ S)) else 0) =
        wt H δ Iv * ∏ e ∈ E, g1 e (S ∩ ω e) := by
      intro S hS
      have hSU := Finset.mem_powerset.mp hS
      split_ifs with hlt3
      · exact hwt_insert S hSU hlt3
      · push Not at hlt3
        rcases hlt3 with ⟨e0, he0, hge3⟩
        have hle3 : (S ∩ ω e0).card ≤ 3 :=
          (Finset.card_le_card Finset.inter_subset_right).trans (hω_le3 e0 he0)
        have heq3 : (S ∩ ω e0).card = 3 := by omega
        have hg1_0 : g1 e0 (S ∩ ω e0) = 0 := by
          dsimp [g1, fpVal]; rw [heq3]; simp
        rw [Finset.prod_eq_zero he0 hg1_0, mul_zero]
    rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum, sum_powerset_biUnion_prod E ω hdisj g1]
  have hsum0_pos : 0 < sum0 := by
    rw [hsum0_eq]
    exact mul_pos (wt_pos H δ Iv) (Finset.prod_pos (fun e he => (hc4 e he).2.1))
  have hsum1_pos : 0 < sum1 := by
    rw [hsum1_eq]
    exact mul_pos (wt_pos H δ Iv) (Finset.prod_pos (fun e he => (hc4 e he).1))
  have hWg_eq : Wg = sum1 + sum0 := by
    dsimp [Wg, sum0, sum1]
    exact (Finset.sum_filter_add_sum_filter_not grp (fun I => v ∈ I) (wt H δ)).symm
  have hWg_pos : 0 < Wg := by linarith
  -- Now lower bound log (sum0 / sum1) via fVal_sub_fpVal_le
  let Q : ℝ := ∑ e ∈ E, (∑ T ∈ (ω e).powerset, hS e T) / Wω e
  have hlog_ratio : Real.log (sum0 / sum1) ≤
      (100 / 43 : ℝ) * Q := by
    have hdiv_eq : sum0 / sum1 = ∏ e ∈ E, (Wω e / Wpω e) := by
      rw [hsum0_eq, hsum1_eq, mul_div_mul_left _ _ (wt_pos H δ Iv).ne', Finset.prod_div_distrib]
    rw [hdiv_eq, Real.log_prod (fun e he => (div_pos (hc4 e he).2.1 (hc4 e he).1).ne')]
    have hC_le : (2 + 4 * δ) * ((8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2)) ≤ 100 / 43 := by
      have hexp : Real.exp (δ + 4 * δ ^ 2) ≤ 1003 / 1000 :=
        (Real.exp_le_exp.mpr (by nlinarith [hδ, hδ_le])).trans exp_2_div_1000_le
      nlinarith [hδ, hδ_le, hexp]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun e he => ?_)
    have hWp_p := (hc4 e he).1
    have hW_p := (hc4 e he).2.1
    have hrat := (hc4 e he).2.2
    have hlog_e : Real.log (Wω e / Wpω e) ≤ (Wω e - Wpω e) / Wpω e := by
      have := Real.log_le_sub_one_of_pos (div_pos hW_p hWp_p)
      have : Wω e / Wpω e - 1 = (Wω e - Wpω e) / Wpω e := by field_simp [hWp_p.ne']
      linarith
    have hdiff_le : Wω e - Wpω e ≤ (2 + 4 * δ) * ∑ T ∈ (ω e).powerset, hS e T := by
      rw [Finset.mul_sum]
      calc Wω e - Wpω e = ∑ T ∈ (ω e).powerset, (g0 e T - g1 e T) :=
              (Finset.sum_sub_distrib _ _).symm
        _ ≤ ∑ T ∈ (ω e).powerset, (2 + 4 * δ) * hS e T := by
              refine Finset.sum_le_sum (fun T hT => ?_)
              have hT3 : T.card ≤ 3 := (Finset.card_le_card (Finset.mem_powerset.mp hT)).trans (hω_le3 e he)
              have hf := fVal_sub_fpVal_le hδ hT3
              have hβ_nn : 0 ≤ ∏ x ∈ T, βx x := Finset.prod_nonneg (fun x _ => (hβ0 x).le)
              dsimp [g0, g1, hS]
              by_cases hTe : T = ∅
              · rw [hTe]; simp [fVal, fpVal, Nat.choose]
              · have hT0 : T.card ≠ 0 := Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hTe)
                have hf' : fVal δ T.card - fpVal δ T.card ≤ (2 + 4 * δ) * δ ^ (3 - T.card) * fVal δ T.card := by
                  simpa [hT0] using hf
                have hmul := mul_le_mul_of_nonneg_left hf' hβ_nn
                simp only [hTe, ↓reduceIte]
                linarith
    have hQ_nn : 0 ≤ ∑ T ∈ (ω e).powerset, hS e T :=
      Finset.sum_nonneg (fun T _ => by
        dsimp [hS, g0]; split_ifs
        · exact le_rfl
        · exact mul_nonneg (pow_nonneg hδ.le _) (mul_nonneg (Finset.prod_nonneg (fun x _ => (hβ0 x).le)) (fVal_pos δ _).le))
    calc Real.log (Wω e / Wpω e)
        ≤ (Wω e - Wpω e) / Wpω e := hlog_e
      _ ≤ ((2 + 4 * δ) * ∑ T ∈ (ω e).powerset, hS e T) / Wpω e :=
            div_le_div_of_nonneg_right hdiff_le hWp_p.le
      _ ≤ ((2 + 4 * δ) * ((8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2))) *
            ((∑ T ∈ (ω e).powerset, hS e T) / Wω e) := by
            rw [show ((2 + 4 * δ) * ((8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2))) *
                ((∑ T ∈ (ω e).powerset, hS e T) / Wω e) =
                ((2 + 4 * δ) * ∑ T ∈ (ω e).powerset, hS e T) *
                (((8 / 7 : ℝ) * Real.exp (δ + 4 * δ ^ 2)) / Wω e) by ring]
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith) hQ_nn)
            rw [inv_eq_one_div, div_le_div_iff₀ hWp_p hW_p]
            linarith [hrat]
      _ ≤ (100 / 43 : ℝ) * ((∑ T ∈ (ω e).powerset, hS e T) / Wω e) :=
            mul_le_mul_of_nonneg_right hC_le (div_nonneg hQ_nn hW_p.le)
  -- Lower bound ∑_{I ∈ grp, v ∉ I} wt I * Xv I ≥ sum0 * Q
  have hEX0 : sum0 * Q ≤ ∑ I ∈ grp.filter (fun I => v ∉ I), wt H δ I * Xv H u δ v I := by
    have hpt_Xv : ∀ S ⊆ U,
        ∑ e ∈ E, (if (S ∩ ω e) = ∅ then 0 else δ ^ (3 - (S ∩ ω e).card)) ≤ Xv H u δ v (Iv ∪ S) := by
      intro S hSU
      have hv_no : v ∉ Iv ∪ S := (hmem_grp0 S hSU).2
      rw [Xv, if_neg hv_no,
          card_linkShadow_eq_sum hlin (by decide) v (Iv ∪ S),
          card_linkShadow_eq_sum hlin (by decide) v (Iv ∪ S),
          card_linkShadow_eq_sum hlin (by decide) v (Iv ∪ S)]
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun e he => ?_)
      have heq_s : (e.erase v) ∩ (Iv ∪ S) = S ∩ ω e := by
        ext x; simp only [mem_inter, mem_erase, mem_union]
        constructor
        · rintro ⟨⟨hxv, hxe⟩, hxI | hxS⟩
          · exact (Finset.disjoint_left.mp hIv_disj hxI
              (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_erase.mpr ⟨hxv, hxe⟩⟩))).elim
          · rcases Finset.mem_biUnion.mp (hSU hxS) with ⟨e', he', hxe'⟩
            have heq : e' = e := by
              by_contra hne
              exact Finset.disjoint_left.mp (disjoint_erase_edgesAt hlin he he' (Ne.symm hne))
                (Finset.mem_erase.mpr ⟨hxv, hxe⟩) (Finset.mem_filter.mp hxe').1
            subst heq; exact ⟨hxS, hxe'⟩
        · rintro ⟨hxS, hxw⟩
          exact ⟨Finset.mem_erase.mp (Finset.mem_filter.mp hxw).1, Or.inr hxS⟩
      rw [heq_s]
      have hs3 : (S ∩ ω e).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (hω_le3 e he)
      split_ifs with hem
      · positivity
      · have hpos : 1 ≤ (S ∩ ω e).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hem)
        have hc : (S ∩ ω e).card = 1 ∨ (S ∩ ω e).card = 2 ∨ (S ∩ ω e).card = 3 := by omega
        rcases hc with h | h | h <;> rw [h] <;> norm_num <;> nlinarith [hδ, sq_nonneg δ]
    have hbij : ∑ I ∈ grp.filter (fun I => v ∉ I), wt H δ I * Xv H u δ v I =
        ∑ S ∈ U.powerset, wt H δ (Iv ∪ S) * Xv H u δ v (Iv ∪ S) := by
      refine (Finset.sum_bij (fun S _ => Iv ∪ S) ?_ ?_ ?_ ?_).symm
      · intro S hS
        have h := hmem_grp0 S (Finset.mem_powerset.mp hS)
        exact Finset.mem_filter.mpr ⟨h.1, h.2⟩
      · intro S1 h1 S2 h2 heq
        have hd1 : Disjoint Iv S1 := hU_disj_Iv.mono_right (Finset.mem_powerset.mp h1)
        have hd2 : Disjoint Iv S2 := hU_disj_Iv.mono_right (Finset.mem_powerset.mp h2)
        have := congrArg (· \ Iv) heq
        simpa [Finset.union_sdiff_cancel_left hd1, Finset.union_sdiff_cancel_left hd2] using this
      · intro I hI
        have hspec := hgrp_sub I (Finset.mem_filter.mp hI).1 (Finset.mem_filter.mp hI).2
        exact ⟨I \ Iv, Finset.mem_powerset.mpr hspec.1, hspec.2.symm⟩
      · intro _ _; rfl
    rw [hbij, hsum0_eq, mul_assoc]
    calc wt H δ Iv * ((∏ e ∈ E, Wω e) * Q)
        = wt H δ Iv * ∑ S ∈ U.powerset,
            ∑ e0 ∈ E, hS e0 (S ∩ ω e0) * ∏ e ∈ E.erase e0, g0 e (S ∩ ω e) := by
            congr 1; exact (sum_powerset_biUnion_factor_sum E ω hdisj g0 hS (fun e he => (hc4 e he).2.1)).symm
      _ = ∑ S ∈ U.powerset, wt H δ (Iv ∪ S) *
            ∑ e0 ∈ E, (if S ∩ ω e0 = ∅ then 0 else δ ^ (3 - (S ∩ ω e0).card)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun S hS_mem => ?_)
            rw [hwt_union S (Finset.mem_powerset.mp hS_mem), mul_assoc]
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun e0 he0 => ?_)
            rw [← Finset.mul_prod_erase E _ he0]
            dsimp [hS, g0]; split_ifs <;> ring
      _ ≤ ∑ S ∈ U.powerset, wt H δ (Iv ∪ S) * Xv H u δ v (Iv ∪ S) :=
            Finset.sum_le_sum (fun S hS_mem =>
              mul_le_mul_of_nonneg_left (hpt_Xv S (Finset.mem_powerset.mp hS_mem)) (wt_pos H δ _).le)
  have hEX1 : ∑ I ∈ grp.filter (fun I => v ∈ I), wt H δ I * Xv H u δ v I = sum1 * u := by
    dsimp [sum1]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl (fun I hI => by rw [Xv, if_pos (Finset.mem_filter.mp hI).2])
  have hsum_split : ∑ I ∈ grp, wt H δ I * Xv H u δ v I =
      (∑ I ∈ grp.filter (fun I => v ∈ I), wt H δ I * Xv H u δ v I) +
      (∑ I ∈ grp.filter (fun I => v ∉ I), wt H δ I * Xv H u δ v I) :=
    (Finset.sum_filter_add_sum_filter_not grp (fun I => v ∈ I) _).symm
  let p := sum1 / Wg
  have hp0 : 0 < p := div_pos hsum1_pos hWg_pos
  have hp1 : p < 1 := by dsimp [p]; rw [div_lt_one hWg_pos]; linarith
  have h1mp : 1 - p = sum0 / Wg := by dsimp [p]; field_simp [hWg_pos.ne']; linarith [hWg_eq]
  have hratio_eq : (1 - p) / p = sum0 / sum1 := by
    rw [h1mp]; dsimp [p]; field_simp [hWg_pos.ne', hsum1_pos.ne']
  have hmin := claim5_min_p_ge hd hu hu3 hp0 hp1
  rw [hratio_eq] at hmin
  have hQ_ge : (43 / 100 : ℝ) * Real.log (sum0 / sum1) ≤ Q := by linarith [hlog_ratio]
  refine ⟨hWg_pos, ?_⟩
  have hmul_Wg := mul_le_mul_of_nonneg_right hmin hWg_pos.le
  rw [add_mul, mul_assoc, mul_assoc, h1mp] at hmul_Wg
  have h1 : p * (u * Wg) = sum1 * u := by dsimp [p]; field_simp [hWg_pos.ne']
  have h2 : (43 / 100 : ℝ) * (sum0 / Wg * (Real.log (sum0 / sum1) * Wg)) =
      sum0 * ((43 / 100 : ℝ) * Real.log (sum0 / sum1)) := by field_simp [hWg_pos.ne']
  have hstep : sum0 * ((43 / 100 : ℝ) * Real.log (sum0 / sum1)) ≤ sum0 * Q :=
    mul_le_mul_of_nonneg_left hQ_ge hsum0_pos.le
  linarith [hsum_split, hEX1, hEX0, hmul_Wg, h1, h2, hstep]

/-! ### 8. Main Theorem: Verstraëte–Wilson Locally Sparse 4-Uniform Bound -/

/-- **Verstraëte–Wilson (2024/2026) Locally Sparse 4-Uniform Hypergraph Independence Theorem:**
For every `N, d : ℕ` with `10^9 ≤ d`, every locally sparse 4-uniform hypergraph `H` on `Fin N`
with maximum degree `≤ d`, and `u, l3 > 0` with `u^3 = d` and `l3^3 = log d`:
`α(H) ≥ (1 / 18) * N * (l3 / u)`. -/
theorem verstraete_wilson_4uniform {N d : ℕ} (hN : 1 ≤ N) (hd : 10 ^ 9 ≤ d)
    (H : Uniform4Hypergraph N) (hls : IsLocallySparse H)
    (hdeg : ∀ v : Fin N, deg H v ≤ d)
    {u l3 : ℝ} (hu : 0 < u) (hu3 : u ^ 3 = (d : ℝ))
    (hl3 : 0 < l3) (hl33 : l3 ^ 3 = Real.log (d : ℝ)) :
    (1 / 18 : ℝ) * (N : ℝ) * (l3 / u) ≤ (alpha H : ℝ) := by
  classical
  let δ := (1 / 3 : ℝ) * l3 / u
  have hδ : 0 < δ := by positivity
  let W := ∑ I ∈ indepSets H, wt H δ I
  have hW_ge_1 : (1 : ℝ) ≤ W := by
    calc (1 : ℝ) = wt H δ ∅ := by unfold wt; rw [Zfun_empty, neg_zero, Real.exp_zero]
      _ ≤ W := Finset.single_le_sum (fun I _ => (wt_pos H δ I).le) (empty_mem_indepSets H)
  have hW_pos : 0 < W := by linarith
  -- Tower property: for each v, E[X_v] ≥ (1/10) log d
  have hEXv : ∀ v : Fin N,
      (1 / 10 : ℝ) * Real.log (d : ℝ) ≤ ∑ I ∈ indepSets H, (wt H δ I / W) * Xv H u δ v I := by
    intro v
    let extSets := (Finset.univ \ insert v (nbr H v)).powerset.filter (IsIndep H)
    have hpart : ∀ f : Finset (Fin N) → ℝ,
        ∑ I ∈ indepSets H, f I =
        ∑ Iv ∈ extSets, ∑ I ∈ (indepSets H).filter (fun I => I \ insert v (nbr H v) = Iv), f I := by
      intro f
      exact (Finset.sum_fiberwise_of_maps_to (fun I hI => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · intro h hh hsub
          exact (Finset.mem_filter.mp hI).2 h hh (hsub.trans Finset.sdiff_subset)) f).symm
    have hnum : (1 / 10 : ℝ) * Real.log (d : ℝ) * W ≤ ∑ I ∈ indepSets H, wt H δ I * Xv H u δ v I := by
      rw [show W = ∑ I ∈ indepSets H, wt H δ I from rfl, hpart, hpart, Finset.mul_sum]
      refine Finset.sum_le_sum (fun Iv hIv => ?_)
      have hIv_disj : Disjoint Iv (insert v (nbr H v)) :=
        Finset.disjoint_sdiff.symm.mono_left (Finset.mem_powerset.mp (Finset.mem_filter.mp hIv).1)
      have hIv_indep : IsIndep H Iv := (Finset.mem_filter.mp hIv).2
      exact (claim5_cond_EXv_ge hd hls hu hu3 hl3 hl33 v Iv hIv_disj hIv_indep).2
    rw [show (∑ I ∈ indepSets H, (wt H δ I / W) * Xv H u δ v I) =
        (∑ I ∈ indepSets H, wt H δ I * Xv H u δ v I) / W by
          simp_rw [div_eq_mul_inv]; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun I _ => by ring)]
    rwa [le_div_iff₀ hW_pos]
  -- Sum over v and compare with Claim 2
  have hlo : (1 / 10 : ℝ) * (N : ℝ) * Real.log (d : ℝ) ≤
      ∑ I ∈ indepSets H, (wt H δ I / W) * Xtot H u δ I := by
    calc (1 / 10 : ℝ) * (N : ℝ) * Real.log (d : ℝ)
        = ∑ _v : Fin N, (1 / 10 : ℝ) * Real.log (d : ℝ) := by
            simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ v : Fin N, ∑ I ∈ indepSets H, (wt H δ I / W) * Xv H u δ v I :=
            Finset.sum_le_sum (fun v _ => hEXv v)
      _ = ∑ I ∈ indepSets H, (wt H δ I / W) * Xtot H u δ I := by
            rw [Finset.sum_comm]
            congr 1; ext I; unfold Xtot; rw [← Finset.mul_sum]
  have hhi := claim2_EX_le hN hd H hls.1 hdeg hu hu3 hl3 hl33
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [log_ge_20_of_ge_1e9 hd]
  have hcomb : (1 / 10 : ℝ) * (N : ℝ) * Real.log (d : ℝ) ≤
      (3 / 5 : ℝ) * (Real.log (d : ℝ) / δ) * (alpha H : ℝ) := hlo.trans hhi
  have hcancel : (1 / 10 : ℝ) * (N : ℝ) * δ ≤ (3 / 5 : ℝ) * (alpha H : ℝ) := by
    have := mul_le_mul_of_nonneg_right hcomb (div_nonneg hδ.le hL_pos.le)
    have hL1 : (1 / 10 : ℝ) * (N : ℝ) * Real.log (d : ℝ) * (δ / Real.log (d : ℝ)) =
        (1 / 10 : ℝ) * (N : ℝ) * δ := by field_simp [hL_pos.ne']
    have hR1 : (3 / 5 : ℝ) * (Real.log (d : ℝ) / δ) * (alpha H : ℝ) * (δ / Real.log (d : ℝ)) =
        (3 / 5 : ℝ) * (alpha H : ℝ) := by field_simp [hL_pos.ne', hδ.ne']
    linarith
  dsimp [δ] at hcancel
  have hcancel' : (1 / 30 : ℝ) * (N : ℝ) * (l3 / u) ≤ (3 / 5 : ℝ) * (alpha H : ℝ) := by
    calc (1 / 30 : ℝ) * (N : ℝ) * (l3 / u) = (1 / 10 : ℝ) * (N : ℝ) * (1 / 3 * l3 / u) := by ring
      _ ≤ (3 / 5 : ℝ) * (alpha H : ℝ) := hcancel
  linarith

/-- Cube-root-free corollary of `verstraete_wilson_4uniform`:
`(1 / 5832) * N^3 * log d ≤ α(H)^3 * d`. -/
theorem verstraete_wilson_4uniform_cube {N d : ℕ} (hN : 1 ≤ N) (hd : 10 ^ 9 ≤ d)
    (H : Uniform4Hypergraph N) (hls : IsLocallySparse H)
    (hdeg : ∀ v : Fin N, deg H v ≤ d) :
    (1 / 5832 : ℝ) * (N : ℝ) ^ 3 * Real.log (d : ℝ) ≤ (alpha H : ℝ) ^ 3 * (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hL_pos : 0 < Real.log (d : ℝ) := by linarith [log_ge_20_of_ge_1e9 hd]
  rcases exists_nth_root hd_pos (by decide : 1 ≤ 3) with ⟨u, hu, hu3⟩
  rcases exists_nth_root hL_pos (by decide : 1 ≤ 3) with ⟨l3, hl3, hl33⟩
  have h := verstraete_wilson_4uniform hN hd H hls hdeg hu hu3 hl3 hl33
  have hcube := pow_le_pow_left₀ (by positivity) h 3
  have hL : ((1 / 18 : ℝ) * (N : ℝ) * (l3 / u)) ^ 3 =
      (1 / 5832 : ℝ) * (N : ℝ) ^ 3 * Real.log (d : ℝ) / (d : ℝ) := by
    rw [mul_pow, mul_pow, div_pow (l3) u, hl33, hu3]; norm_num; ring
  rw [hL, div_le_iff₀ hd_pos] at hcube
  exact hcube

end Erdos811.VerstraeteWilson4Uniform

