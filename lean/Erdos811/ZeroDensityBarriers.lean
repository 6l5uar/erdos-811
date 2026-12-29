import Erdos811.Core
import Erdos811.AbelPotential
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Zero-Density Barriers and Exact 2-Core Spectrum Equivalence

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `admit`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Exact 2-Core Spectrum Equivalence:**
   - `hasBalancedRainbowProperty_iff_of_same_core`: two graphs with the same edge count
     that peel (`PeelsFrom`) to isomorphic induced 2-cores satisfy
     `HasBalancedRainbowProperty` simultaneously.
   - `hasBalancedRainbowPropertyAt_of_degeneracy_27275`: connects directly to
     `AbelPotential.hasRainbow_abel_general_27275` showing every `d`-degenerate graph
     has a finite, explicitly bounded failure spectrum (`m ≤ ⌊2.7275 * d * e⌋`).

2. **Elementary Abelian `Latin(Z_2^d)` Zero-Density Barrier Theorem (`d ≥ 3`, `m = 2^d`):**
   - `sum_univ_z2Vec_eq_zero`: `∑ x : (Fin d → ZMod 2), x = 0` for all `d ≥ 2`.
   - `sum_edges_z2Vec_eq_sum_oddVerts`: `∑ e ∈ H.edgeFinset, (L u + L w) = ∑ u ∈ oddVerts H, L u`.
   - `latinZ2dColoring`: explicit, **100% exactly balanced** `2^d`-coloring of
     `K_{2^d * (2^d * k) + 1}` for all `d ≥ 3, k ≥ 1` agreeing with `L(x) + L(y)` outside
     at most `3 * s * (m - 1)` ordered repair pairs.
   - `card_rainbowEmbeddings_le_Z2d`: `≤ 6 * 2^d * n^(v - 1)` rainbow embeddings for any
     `2^d`-edge graph `H` with either (A) 2 odd-degree vertices sharing a common neighbor,
     or (B) 4 odd-degree vertices spanning two vertex-disjoint edges.
   - `not_hasPositiveRainbowDensity_of_two_odd` & `not_hasPositiveRainbowDensity_of_four_odd`:
     rules out ALL positive-density (Flag Algebra `OPT > 0`) proofs for these infinite families!
   - Concrete `m = 8` (`d = 3`) corollaries: **`W_4`** (planar, `K_4`-free, 2-percolating!),
     **`K_5 - P_3`**, **`K_{3,3} - e`**, and **`Θ(2,2,4)`**.
-/

namespace Erdos811.ZeroDensityBarriers

open Finset Erdos811
open scoped BigOperators

/-! ### 1. Exact 2-Core Spectrum Equivalence & Finite Failure Spectrum -/

/-- A graph `H` satisfies the balanced rainbow property at palette size `m` if every
balanced `m`-coloring of `K_{mt+1}` with sufficiently large `t` contains a rainbow copy. -/
def HasBalancedRainbowPropertyAt {k : ℕ} (H : SimpleGraph (Fin k)) (m : ℕ) : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ c : BalancedColoring (m * t + 1) m t, HasRainbow c H

/-- Transport `HasRainbowOn` across an adjacency-preserving bijection between induced subsets. -/
lemma hasRainbowOn_of_inducedEquiv {n m t k₁ k₂ : ℕ}
    {c : BalancedColoring n m t}
    {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    {S₁ : Finset (Fin k₁)} {S₂ : Finset (Fin k₂)}
    (e : S₁ ≃ S₂)
    (hadj : ∀ a b : S₁, H₁.Adj a.1 b.1 ↔ H₂.Adj (e a).1 (e b).1)
    (hn : 0 < n)
    (h₁ : HasRainbowOn c H₁ S₁) :
    HasRainbowOn c H₂ S₂ := by
  classical
  rcases h₁ with ⟨f, hinj, hrain⟩
  let g : Fin k₂ → Fin n := fun x =>
    if hx : x ∈ S₂ then f (e.symm ⟨x, hx⟩).1 else ⟨0, hn⟩
  have hg_eq : ∀ y : S₂, g y.1 = f (e.symm y).1 := fun y => by
    simp [g, y.2]
  refine ⟨g, ?_, ?_⟩
  · intro x hx y hy hxy
    have h1 := hg_eq ⟨x, hx⟩
    have h2 := hg_eq ⟨y, hy⟩
    rw [h1, h2] at hxy
    have hsub := hinj (e.symm ⟨x, hx⟩).2 (e.symm ⟨y, hy⟩).2 hxy
    have hS : e.symm ⟨x, hx⟩ = e.symm ⟨y, hy⟩ := Subtype.ext hsub
    exact congrArg Subtype.val (e.symm.injective hS)
  · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ ha₁ ha₂ hcol
    rw [hg_eq ⟨u₁, hu₁⟩, hg_eq ⟨v₁, hv₁⟩, hg_eq ⟨u₂, hu₂⟩, hg_eq ⟨v₂, hv₂⟩] at hcol
    have ha₁' : H₁.Adj (e.symm ⟨u₁, hu₁⟩).1 (e.symm ⟨v₁, hv₁⟩).1 := by
      have := (hadj (e.symm ⟨u₁, hu₁⟩) (e.symm ⟨v₁, hv₁⟩)).mpr
      simp only [Equiv.apply_symm_apply] at this
      exact this ha₁
    have ha₂' : H₁.Adj (e.symm ⟨u₂, hu₂⟩).1 (e.symm ⟨v₂, hv₂⟩).1 := by
      have := (hadj (e.symm ⟨u₂, hu₂⟩) (e.symm ⟨v₂, hv₂⟩)).mpr
      simp only [Equiv.apply_symm_apply] at this
      exact this ha₂
    have hs := hrain (e.symm ⟨u₁, hu₁⟩).2 (e.symm ⟨v₁, hv₁⟩).2
      (e.symm ⟨u₂, hu₂⟩).2 (e.symm ⟨v₂, hv₂⟩).2 ha₁' ha₂' hcol
    rcases Sym2.eq_iff.mp hs with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · have h1 : u₁ = u₂ := congrArg Subtype.val (e.symm.injective (Subtype.ext hu))
      have h2 : v₁ = v₂ := congrArg Subtype.val (e.symm.injective (Subtype.ext hv))
      rw [h1, h2]
    · have h1 : u₁ = v₂ := congrArg Subtype.val (e.symm.injective (Subtype.ext hu))
      have h2 : v₁ = u₂ := congrArg Subtype.val (e.symm.injective (Subtype.ext hv))
      rw [h1, h2, Sym2.eq_swap]

/-- Restrict a full rainbow embedding of `H` to any induced subset `S`. -/
lemma hasRainbowOn_of_hasRainbow {n m t k : ℕ}
    {c : BalancedColoring n m t} {H : SimpleGraph (Fin k)}
    (S : Finset (Fin k)) (h : HasRainbow c H) :
    HasRainbowOn c H S := by
  rcases h with ⟨f, hrain⟩
  exact ⟨f, f.injective.injOn, fun _ _ _ _ _ _ _ _ ha₁ ha₂ hc => hrain ha₁ ha₂ hc⟩

/-- Transport a `BalancedColoring` along an equality of palette sizes `m₁ = m₂`. -/
private def castBalancedColoring {m₁ m₂ t : ℕ} (h : m₁ = m₂)
    (c : BalancedColoring (m₂ * t + 1) m₂ t) : BalancedColoring (m₁ * t + 1) m₁ t :=
  h ▸ c

private lemma hasRainbow_castBalancedColoring {m₁ m₂ t k : ℕ} (h : m₁ = m₂)
    {c : BalancedColoring (m₂ * t + 1) m₂ t} {H : SimpleGraph (Fin k)}
    (hr : HasRainbow c H) : HasRainbow (castBalancedColoring h c) H := by
  subst h; exact hr

private lemma castBalancedColoring_color {m₁ m₂ t : ℕ} (h : m₁ = m₂)
    (c : BalancedColoring (m₂ * t + 1) m₂ t) (u v : Fin (m₁ * t + 1)) :
    (castBalancedColoring h c).color u v =
      Fin.cast h.symm (c.color (Fin.cast (by rw [h]) u) (Fin.cast (by rw [h]) v)) := by
  subst h; rfl

/-- **Exact 2-Core Spectrum Equivalence**: If `H₁` and `H₂` have the same edge count
`m ≥ 1` and peel down to isomorphic induced 2-cores `H₁[S₁] ≃ H₂[S₂]`, then they satisfy
`HasBalancedRainbowProperty` simultaneously. -/
theorem hasBalancedRainbowProperty_iff_of_same_core {k₁ k₂ : ℕ}
    (H₁ : SimpleGraph (Fin k₁)) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph (Fin k₂)) [DecidableRel H₂.Adj]
    (he_eq : H₁.edgeFinset.card = H₂.edgeFinset.card)
    (he_pos : 0 < H₁.edgeFinset.card)
    {S₁ : Finset (Fin k₁)} {S₂ : Finset (Fin k₂)}
    (hpeel₁ : PeelsFrom H₁ S₁ Finset.univ)
    (hpeel₂ : PeelsFrom H₂ S₂ Finset.univ)
    (e : S₁ ≃ S₂)
    (hadj : ∀ a b : S₁, H₁.Adj a.1 b.1 ↔ H₂.Adj (e a).1 (e b).1) :
    HasBalancedRainbowProperty H₁ ↔ HasBalancedRainbowProperty H₂ := by
  constructor
  · rintro ⟨t₀, ht₀⟩
    refine ⟨max t₀ (k₂ - 1), fun t ht c => ?_⟩
    have hc1 : HasRainbow (castBalancedColoring he_eq c) H₁ :=
      ht₀ t (le_trans (le_max_left _ _) ht) (castBalancedColoring he_eq c)
    have hOn₁ : HasRainbowOn c H₁ S₁ := by
      rcases hc1 with ⟨f, hrain⟩
      refine ⟨fun x => Fin.cast (by rw [he_eq]) (f x), ?_, ?_⟩
      · intro a _ b _ hab
        exact f.injective (Fin.ext (by simpa using congrArg Fin.val hab))
      · intro u₁ v₁ u₂ v₂ _ _ _ _ ha₁ ha₂ hcol
        refine hrain ha₁ ha₂ ?_
        rw [castBalancedColoring_color, castBalancedColoring_color]
        exact congrArg (Fin.cast he_eq.symm) hcol
    have hOn₂ : HasRainbowOn c H₂ S₂ :=
      hasRainbowOn_of_inducedEquiv e hadj (by omega) hOn₁
    exact hasRainbow_of_hasRainbowOn_univ
      (greedy_forest_extension c H₂ rfl le_rfl (he_eq ▸ he_pos) (le_trans (le_max_right _ _) ht)
        hpeel₂ hOn₂)
  · rintro ⟨t₀, ht₀⟩
    refine ⟨max t₀ (k₁ - 1), fun t ht c => ?_⟩
    have hc2 : HasRainbow (castBalancedColoring he_eq.symm c) H₂ :=
      ht₀ t (le_trans (le_max_left _ _) ht) (castBalancedColoring he_eq.symm c)
    have hOn₂ : HasRainbowOn c H₂ S₂ := by
      rcases hc2 with ⟨f, hrain⟩
      refine ⟨fun x => Fin.cast (by rw [he_eq.symm]) (f x), ?_, ?_⟩
      · intro a _ b _ hab
        exact f.injective (Fin.ext (by simpa using congrArg Fin.val hab))
      · intro u₁ v₁ u₂ v₂ _ _ _ _ ha₁ ha₂ hcol
        refine hrain ha₁ ha₂ ?_
        rw [castBalancedColoring_color, castBalancedColoring_color]
        exact congrArg (Fin.cast he_eq) hcol
    have hOn₁ : HasRainbowOn c H₁ S₁ :=
      hasRainbowOn_of_inducedEquiv e.symm (fun a b => by
        have := (hadj (e.symm a) (e.symm b)).symm
        simpa using this) (by omega) hOn₂
    exact hasRainbow_of_hasRainbowOn_univ
      (greedy_forest_extension c H₁ rfl le_rfl he_pos (le_trans (le_max_right _ _) ht)
        hpeel₁ hOn₁)

/-- **Explicit Finite Failure Spectrum**: Every `d`-degenerate graph (`d ≥ 2`, `k ≤ e`, `e ≥ 1`)
satisfies `HasBalancedRainbowPropertyAt H m` for all `m ≥ ⌈2.7275 * d * e⌉` (with `t₀ = 1`!). -/
theorem hasBalancedRainbowPropertyAt_of_degeneracy_27275 {k d m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, LinearDegeneracy.backDeg H i ≤ d)
    (hm : 27275 * d * H.edgeFinset.card ≤ 10000 * m) :
    HasBalancedRainbowPropertyAt H m :=
  ⟨1, fun _ ht c => AbelPotential.hasRainbow_abel_general_27275 c rfl ht H hke he_pos hd2 hd hm⟩

/-! ### 2. `Z_2^d` Vector Space & Exact Edge-Sum Identity -/

/-- The elementary abelian 2-group `Z_2^d`. -/
abbrev Z2Vec (d : ℕ) := Fin d → ZMod 2

lemma z2_add_self {d : ℕ} (x : Z2Vec d) : x + x = 0 := by
  funext i
  change x i + x i = 0
  have h : x i + x i = (2 : ZMod 2) * x i := (two_mul (x i)).symm
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_mul]

lemma z2_eq_of_add_eq_zero {d : ℕ} {x y : Z2Vec d} (h : x + y = 0) : x = y := by
  have := congrArg (· + y) h
  simpa [add_assoc, z2_add_self] using this

lemma z2_sum_univ_eq_zero {d : ℕ} (hd : 2 ≤ d) : ∑ x : Z2Vec d, x = 0 := by
  funext i
  rw [Finset.sum_apply, Pi.zero_apply]
  let j : Fin d := if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hji : j ≠ i := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hi0 : i.val = 0
    · simp [j, hi0] at hv
    · simp [j, hi0] at hv
      exact hi0 hv.symm
  let σ : Z2Vec d → Z2Vec d := fun x => Function.update x j (x j + 1)
  have hσ_inv : ∀ x, σ (σ x) = x := by
    intro x
    funext l
    by_cases hl : l = j
    · subst hl
      simp only [σ, Function.update_self, add_assoc]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, add_zero]
    · simp [σ, hl]
  have hσ_i : ∀ x, σ x i = x i := fun x => Function.update_of_ne hji.symm _ x
  let A : Finset (Z2Vec d) := Finset.univ.filter (fun x => x j = 0)
  let B : Finset (Z2Vec d) := Finset.univ.filter (fun x => x j = 1)
  have hAB : (Finset.univ : Finset (Z2Vec d)) = A ∪ B := by
    ext x
    simp only [A, B, mem_univ, mem_union, mem_filter, true_and, true_iff]
    have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    exact h01 (x j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h0 := (mem_filter.mp hxA).2
    have h1 := (mem_filter.mp hxB).2
    rw [h0] at h1
    exact absurd h1 (by decide)
  rw [hAB, Finset.sum_union hdisj]
  have hbij : ∑ x ∈ B, x i = ∑ x ∈ A, x i := by
    refine (Finset.sum_bij (fun x _ => σ x) ?_ ?_ ?_ ?_).symm
    · intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨mem_univ _, ?_⟩
      simp [σ, hx.2]
    · intro x _ y _ hxy
      have := congrArg σ hxy
      simpa [hσ_inv] using this
    · intro y hy
      refine ⟨σ y, ?_, hσ_inv y⟩
      rw [mem_filter] at hy ⊢
      refine ⟨mem_univ _, ?_⟩
      simp only [σ, Function.update_self, hy.2]
      decide
    · intro x _
      exact (hσ_i x).symm
  rw [hbij]
  have : (∑ x ∈ A, x i) + (∑ x ∈ A, x i) = 0 := by
    have h := (two_mul (∑ x ∈ A, x i)).symm
    rw [h]
    change (2 : ZMod 2) * (∑ x ∈ A, x i) = 0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]
  exact this

/-- Odd-degree vertices of a finite simple graph `H`. -/
def oddVerts {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] : Finset (Fin v) :=
  Finset.univ.filter (fun u => Odd (H.degree u))

/-- Symmetric edge weight `L u + L w` lifted to `Sym2 (Fin v)`. -/
def edgeZ2Sum {v d : ℕ} (L : Fin v → Z2Vec d) : Sym2 (Fin v) → Z2Vec d :=
  Sym2.lift ⟨fun a b => L a + L b, fun a b => add_comm (L a) (L b)⟩

lemma z2_nsmul_eq {d : ℕ} (x : Z2Vec d) (n : ℕ) :
    n • x = if Odd n then x else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ih]
    by_cases h : Odd n
    · have hnot : ¬ Odd (n + 1) := by
        rcases h with ⟨r, rfl⟩
        intro ⟨s, hs⟩; omega
      simp [h, hnot, z2_add_self]
    · have hodd : Odd (n + 1) := by
        rw [Nat.not_odd_iff_even] at h
        rcases h with ⟨r, rfl⟩
        exact ⟨r, by omega⟩
      simp [h, hodd]

/-- **Graph Edge-XOR Identity**: for any graph `H` and labeling `L : Fin v → Z_2^d`,
the sum of `L u + L w` over all undirected edges equals the sum of `L u` over all
odd-degree vertices. -/
theorem sum_edges_z2Vec_eq_sum_oddVerts {v d : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (L : Fin v → Z2Vec d) :
    ∑ e ∈ H.edgeFinset, edgeZ2Sum L e = ∑ u ∈ oddVerts H, L u := by
  -- Show both sides equal ∑ u, ∑ w ∈ H.neighborFinset u, L u
  have hRHS : ∑ u : Fin v, ∑ _w ∈ H.neighborFinset u, L u = ∑ u ∈ oddVerts H, L u := by
    have : ∀ u : Fin v, ∑ _w ∈ H.neighborFinset u, L u = if Odd (H.degree u) then L u else 0 := by
      intro u
      rw [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, z2_nsmul_eq]
    simp_rw [this, oddVerts, Finset.sum_filter]
  rw [← hRHS]
  -- Now prove ∑ e ∈ H.edgeFinset, edgeZ2Sum L e = ∑ u, ∑ w ∈ H.neighborFinset u, L u
  have hsplit : ∀ e ∈ H.edgeFinset, edgeZ2Sum L e =
      ∑ p ∈ (Finset.univ : Finset (Fin v × Fin v)).filter (fun p => s(p.1, p.2) = e), L p.1 := by
    intro e he
    refine Sym2.ind (fun a b hab => ?_) e he
    have hne : a ≠ b := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp hab)
    have hset : (Finset.univ : Finset (Fin v × Fin v)).filter (fun p => s(p.1, p.2) = s(a, b)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Prod.mk.injEq,
        Sym2.eq_iff]
    rw [hset, Finset.sum_pair (fun h => hne (congrArg Prod.fst h))]
    rfl
  rw [Finset.sum_congr rfl hsplit]
  have hpart : ∑ e ∈ H.edgeFinset,
      ∑ p ∈ (Finset.univ : Finset (Fin v × Fin v)).filter (fun p => s(p.1, p.2) = e), L p.1 =
      ∑ p ∈ (Finset.univ : Finset (Fin v × Fin v)).filter (fun p => H.Adj p.1 p.2), L p.1 := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [mem_biUnion, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeFinset]
      constructor
      · rintro ⟨e, he, rfl⟩
        exact he
      · intro hxy
        exact ⟨s(x, y), hxy, rfl⟩
    · intro e₁ _ e₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      exact hne ((mem_filter.mp hp₁).2.symm.trans (mem_filter.mp hp₂).2)
  rw [hpart]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  congr 1
  funext u
  rw [← Finset.sum_filter]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

/-! ### 3. Explicit Exactly-Balanced `Latin(Z_2^d)` Realization on `K_{2^d * (2^d * k) + 1}` -/

/-- Vertex type for the exact balanced `2^d`-coloring of `K_{2^d * (2^d * k) + 1}`. -/
abbrev Z2Vert (d k : ℕ) := Option (Z2Vec d × Fin k × Z2Vec d)

lemma card_Z2Vec (d : ℕ) : Fintype.card (Z2Vec d) = 2 ^ d := by
  simp [Z2Vec]

lemma card_Z2Vert (d k : ℕ) : Fintype.card (Z2Vert d k) = 2 ^ d * (2 ^ d * k) + 1 := by
  simp only [Z2Vert, Fintype.card_option, Fintype.card_prod, card_Z2Vec, Fintype.card_fin]
  ring

/-- Group label `L : Z2Vert d k → Z_2^d` (`none ↦ 0`, `some (a, q, r) ↦ a`). -/
def z2Label {d k : ℕ} : Z2Vert d k → Z2Vec d
  | none => 0
  | some (a, _, _) => a

/-- Exact `2^d`-coloring on `Z2Vert d k` repairing `Latin(Z_2^d)` with `F_2^d` blocks inside `V_0`
and matchings `M_a` between `V_0` and `V_a` (`a ≠ 0`). -/
def z2Col {d k : ℕ} : Z2Vert d k → Z2Vert d k → Z2Vec d
  | none, none => 0
  | none, some (a, _, _) => a
  | some (a, _, _), none => a
  | some (a, q₁, r₁), some (b, q₂, r₂) =>
    if a = b then
      if a = 0 ∧ q₁ = q₂ then r₁ + r₂ else 0
    else if (a = 0 ∨ b = 0) ∧ q₁ = q₂ ∧ r₁ = r₂ then 0
    else a + b

lemma z2Col_symm {d k : ℕ} (u v : Z2Vert d k) : z2Col u v = z2Col v u := by
  cases u with
  | none => cases v <;> rfl
  | some x =>
    rcases x with ⟨a, q₁, r₁⟩
    cases v with
    | none => rfl
    | some y =>
      rcases y with ⟨b, q₂, r₂⟩
      simp only [z2Col]
      by_cases hab : a = b
      · subst hab
        by_cases h0q : a = 0 ∧ q₁ = q₂
        · rcases h0q with ⟨rfl, rfl⟩; simp [add_comm]
        · have h0q' : ¬(a = 0 ∧ q₂ = q₁) := fun ⟨ha, hq⟩ => h0q ⟨ha, hq.symm⟩
          simp [h0q, h0q']
      · have hba : b ≠ a := Ne.symm hab
        simp only [hab, hba, ↓reduceIte]
        have hcond : ((a = 0 ∨ b = 0) ∧ q₁ = q₂ ∧ r₁ = r₂) ↔
            ((b = 0 ∨ a = 0) ∧ q₂ = q₁ ∧ r₂ = r₁) := by
          constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1.symm, h2.symm, h3.symm⟩
        by_cases hc : (a = 0 ∨ b = 0) ∧ q₁ = q₂ ∧ r₁ = r₂
        · rw [if_pos hc, if_pos (hcond.mp hc)]
        · rw [if_neg hc, if_neg (mt hcond.mpr hc), add_comm]

/-- Whether an ordered pair `(u, v)` is a repair edge where `z2Col u v` may differ from `z2Label u + z2Label v`. -/
def isZ2Repair {d k : ℕ} : Z2Vert d k → Z2Vert d k → Prop
  | some (a, q₁, r₁), some (b, q₂, r₂) =>
    (a = 0 ∧ b = 0 ∧ q₁ = q₂ ∧ r₁ ≠ r₂) ∨
    (((a = 0 ∧ b ≠ 0) ∨ (a ≠ 0 ∧ b = 0)) ∧ q₁ = q₂ ∧ r₁ = r₂)
  | _, _ => False

instance {d k : ℕ} (u v : Z2Vert d k) : Decidable (isZ2Repair u v) := by
  cases u <;> cases v <;> simp only [isZ2Repair] <;> infer_instance

lemma z2Col_eq_add_of_not_repair {d k : ℕ} {u v : Z2Vert d k}
    (hrep : ¬ isZ2Repair u v) : z2Col u v = z2Label u + z2Label v := by
  cases u with
  | none => cases v <;> simp [z2Col, z2Label]
  | some x =>
    rcases x with ⟨a, q₁, r₁⟩
    cases v with
    | none => simp [z2Col, z2Label]
    | some y =>
      rcases y with ⟨b, q₂, r₂⟩
      simp only [isZ2Repair] at hrep
      simp only [z2Col, z2Label]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, z2_add_self]
        split_ifs with h
        · rcases h with ⟨rfl, rfl⟩
          by_cases hr : r₁ = r₂
          · subst hr; exact z2_add_self r₁
          · exact (hrep (Or.inl ⟨rfl, rfl, rfl, hr⟩)).elim
        · rfl
      · rw [if_neg hab]
        split_ifs with h
        · rcases h with ⟨h0, hq, hr⟩
          exfalso; apply hrep; right
          rcases h0 with rfl | rfl
          · exact ⟨Or.inl ⟨rfl, Ne.symm hab⟩, hq, hr⟩
          · exact ⟨Or.inr ⟨hab, rfl⟩, hq, hr⟩
        · rfl

/-- Exact color-degree `2^d * k` at every vertex `u : Z2Vert d k` and every color `c : Z2Vec d`. -/
lemma z2Col_deg_eq {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (u : Z2Vert d k) (c : Z2Vec d) :
    (Finset.univ.filter (fun v : Z2Vert d k => v ≠ u ∧ z2Col u v = c)).card = 2 ^ d * k := by
  have hm_pos : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  cases u with
  | none =>
    have hbij : (Finset.univ.filter (fun v : Z2Vert d k => v ≠ none ∧ z2Col none v = c)).card =
        (Finset.univ : Finset (Fin k × Z2Vec d)).card := by
      refine Finset.card_bij (fun v hv => match v with
        | none => (⟨0, hk⟩, 0)
        | some (_, q, r) => (q, r)) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro v₁ hv₁ v₂ hv₂ heq
        have h₁ := (mem_filter.mp hv₁).2
        have h₂ := (mem_filter.mp hv₂).2
        cases v₁ with
        | none => exact (h₁.1 rfl).elim
        | some x₁ =>
          cases v₂ with
          | none => exact (h₂.1 rfl).elim
          | some x₂ =>
            rcases x₁ with ⟨a₁, q₁, r₁⟩
            rcases x₂ with ⟨a₂, q₂, r₂⟩
            simp only [z2Col] at h₁ h₂
            simp only [Prod.mk.injEq] at heq
            rw [h₁.2, h₂.2, heq.1, heq.2]
      · intro ⟨q, r⟩ _
        exact ⟨some (c, q, r), mem_filter.mpr ⟨mem_univ _, by simp [z2Col]⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_Z2Vec, mul_comm]
  | some x =>
    rcases x with ⟨a₀, q₀, r₀⟩
    by_cases ha0 : a₀ = 0
    · subst ha0
      by_cases hc0 : c = 0
      · subst hc0
        -- Split into: {none} ∪ {some (0,q,r) | q ≠ q₀} ∪ {some (b,q₀,r₀) | b ≠ 0}
        let S1 : Finset (Z2Vert d k) := {none}
        let S2 : Finset (Z2Vert d k) :=
          (Finset.univ.filter (fun p : Fin k × Z2Vec d => p.1 ≠ q₀)).image (fun p => some (0, p.1, p.2))
        let S3 : Finset (Z2Vert d k) :=
          (Finset.univ.filter (fun b : Z2Vec d => b ≠ 0)).image (fun b => some (b, q₀, r₀))
        have hpart : Finset.univ.filter (fun v : Z2Vert d k => v ≠ some (0, q₀, r₀) ∧ z2Col (some (0, q₀, r₀)) v = 0) =
            S1 ∪ (S2 ∪ S3) := by
          ext v
          simp only [S1, S2, S3, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image, Prod.exists]
          cases v with
          | none => simp [z2Col]
          | some y =>
            rcases y with ⟨b, q, r⟩
            constructor
            · rintro ⟨hne, hcol⟩
              by_cases hb0 : b = 0
              · subst hb0
                simp only [z2Col, ↓reduceIte, true_and] at hcol
                by_cases hq : q = q₀
                · subst hq
                  rw [if_pos rfl] at hcol
                  exact absurd (z2_eq_of_add_eq_zero hcol).symm (fun hr => hne (by rw [hr]))
                · right; left; exact ⟨q, r, hq, rfl⟩
              · simp only [z2Col, Ne.symm hb0, ↓reduceIte, true_or, true_and] at hcol
                split_ifs at hcol with hqr
                · rcases hqr with ⟨hq, hr⟩
                  right; right; exact ⟨b, hb0, by rw [hq, hr]⟩
                · exact (hb0 (by simpa using hcol)).elim
            · rintro (h | ⟨q, r, hq, heq⟩ | ⟨b, hb0, heq⟩)
              · cases h
              · cases heq; exact ⟨fun h => hq (by injection h with h'; exact (Prod.mk.inj (Prod.mk.inj h').2).1),
                  by simp [z2Col, Ne.symm hq]⟩
              · cases heq; exact ⟨fun h => hb0 (by injection h with h'; exact (Prod.mk.inj h').1),
                  by simp [z2Col, Ne.symm hb0]⟩
        have hd1 : Disjoint S1 (S2 ∪ S3) := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [S1, S2, S3, mem_singleton, mem_union, mem_image] at hv1 hv2
          subst hv1
          rcases hv2 with ⟨_, _, h⟩ | ⟨_, _, h⟩ <;> cases h
        have hd2 : Disjoint S2 S3 := by
          rw [Finset.disjoint_left]
          intro v hv2 hv3
          simp only [S2, S3, mem_image, mem_filter, mem_univ, true_and] at hv2 hv3
          rcases hv2 with ⟨⟨q, r⟩, _, rfl⟩
          rcases hv3 with ⟨b, hb, heq⟩
          cases heq; exact hb rfl
        rw [hpart, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2]
        have hc1 : S1.card = 1 := Finset.card_singleton _
        have hc2 : S2.card = (k - 1) * 2 ^ d := by
          rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
            injection h with h'; exact (Prod.mk.inj h').2)]
          have hsub : (Finset.univ.filter (fun p : Fin k × Z2Vec d => p.1 ≠ q₀)) =
              (Finset.univ.erase q₀) ×ˢ Finset.univ := by ext ⟨q, r⟩; simp
          rw [hsub, Finset.card_product, Finset.card_erase_of_mem (mem_univ q₀),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, card_Z2Vec]
        have hc3 : S3.card = 2 ^ d - 1 := by
          rw [Finset.card_image_of_injective _ (fun b₁ b₂ h => by
            injection h with h'; exact (Prod.mk.inj h').1)]
          have hsub : (Finset.univ.filter (fun b : Z2Vec d => b ≠ 0)) = Finset.univ.erase 0 := by
            ext b; simp
          rw [hsub, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, card_Z2Vec]
        rw [hc1, hc2, hc3]
        have hmul : (k - 1) * 2 ^ d + 2 ^ d = k * 2 ^ d := by
          cases k with
          | zero => omega
          | succ k' => simp [add_mul]
        rw [mul_comm (2 ^ d) k]
        omega
      · -- c ≠ 0, u = some (0, q₀, r₀)
        let S1 : Finset (Z2Vert d k) := {some (0, q₀, r₀ + c)}
        let S2 : Finset (Z2Vert d k) :=
          (Finset.univ.erase (q₀, r₀)).image (fun p => some (c, p.1, p.2))
        have hpart : Finset.univ.filter (fun v : Z2Vert d k => v ≠ some (0, q₀, r₀) ∧ z2Col (some (0, q₀, r₀)) v = c) =
            S1 ∪ S2 := by
          ext v
          simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image, mem_erase, Prod.exists]
          cases v with
          | none => simp [z2Col, Ne.symm hc0]
          | some y =>
            rcases y with ⟨b, q, r⟩
            constructor
            · rintro ⟨hne, hcol⟩
              by_cases hb0 : b = 0
              · subst hb0
                simp only [z2Col, ↓reduceIte, true_and] at hcol
                split_ifs at hcol with hq
                · subst hq; left
                  have : r = r₀ + c := by
                    have h1 := congrArg (r₀ + ·) hcol
                    rw [← add_assoc, z2_add_self, zero_add] at h1
                    exact h1
                  rw [this]
                · exact (hc0 hcol.symm).elim
              · simp only [z2Col, Ne.symm hb0, ↓reduceIte, true_or, true_and] at hcol
                split_ifs at hcol with hqr
                · exact (hc0 hcol.symm).elim
                · have hbc : b = c := by simpa using hcol
                  subst hbc
                  right; exact ⟨q, r, ⟨fun hp => hqr ⟨(Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩, trivial⟩, rfl⟩
            · rintro (heq | ⟨q, r, hp, heq⟩)
              · cases heq
                refine ⟨fun h => ?_, by simp [z2Col, ← add_assoc, z2_add_self]⟩
                injection h with h'
                have hr := (Prod.mk.inj (Prod.mk.inj h').2).2
                have : r₀ + c = r₀ + 0 := by simpa using hr
                exact hc0 (add_left_cancel this)
              · cases heq
                have hqr : ¬(q₀ = q ∧ r₀ = r) := fun ⟨h1, h2⟩ => hp.1 (Prod.ext h1.symm h2.symm)
                exact ⟨fun h => hc0 (by injection h with h'; exact (Prod.mk.inj h').1),
                  by simp [z2Col, Ne.symm hc0, hqr]⟩
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [S1, S2, mem_singleton, mem_image] at hv1 hv2
          subst hv1
          rcases hv2 with ⟨_, _, heq⟩
          injection heq with h'
          exact hc0 (Prod.mk.inj h').1
        rw [hpart, Finset.card_union_of_disjoint hd12, Finset.card_singleton]
        rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
          injection h with h'; exact (Prod.mk.inj h').2)]
        rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, card_Z2Vec]
        have : 1 ≤ k * 2 ^ d := Nat.mul_pos hk (by omega)
        rw [mul_comm (2 ^ d) k]; omega
    · -- a₀ ≠ 0
      by_cases hc0 : c = 0
      · subst hc0
        let S1 : Finset (Z2Vert d k) := {some (0, q₀, r₀)}
        let S2 : Finset (Z2Vert d k) :=
          (Finset.univ.erase (q₀, r₀)).image (fun p => some (a₀, p.1, p.2))
        have hpart : Finset.univ.filter (fun v : Z2Vert d k => v ≠ some (a₀, q₀, r₀) ∧ z2Col (some (a₀, q₀, r₀)) v = 0) =
            S1 ∪ S2 := by
          ext v
          simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image, mem_erase, Prod.exists]
          cases v with
          | none => simp [z2Col, ha0]
          | some y =>
            rcases y with ⟨b, q, r⟩
            constructor
            · rintro ⟨hne, hcol⟩
              by_cases hab : a₀ = b
              · subst hab
                right
                refine ⟨q, r, ⟨fun hp => hne ?_, trivial⟩, rfl⟩
                rw [(Prod.mk.inj hp).1, (Prod.mk.inj hp).2]
              · simp only [z2Col, hab, ↓reduceIte] at hcol
                split_ifs at hcol with h
                · rcases h with ⟨hb, hq, hr⟩
                  have hb0 : b = 0 := hb.resolve_left ha0
                  subst hb0 hq hr; left; rfl
                · exact (hab (z2_eq_of_add_eq_zero hcol)).elim
            · rintro (heq | ⟨q, r, hp, heq⟩)
              · cases heq
                exact ⟨fun h => ha0 (by injection h with h'; exact (Prod.mk.inj h').1.symm),
                  by simp [z2Col, ha0]⟩
              · cases heq
                exact ⟨fun h => hp.1 (by injection h with h'; exact (Prod.mk.inj h').2),
                  by simp [z2Col, ha0]⟩
        have hd12 : Disjoint S1 S2 := by
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          simp only [S1, S2, mem_singleton, mem_image] at hv1 hv2
          subst hv1; rcases hv2 with ⟨_, _, heq⟩; cases heq; exact ha0 rfl
        rw [hpart, Finset.card_union_of_disjoint hd12, Finset.card_singleton]
        rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
          injection h with h'; exact (Prod.mk.inj h').2)]
        rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, card_Z2Vec]
        have : 1 ≤ k * 2 ^ d := Nat.mul_pos hk (by omega)
        rw [mul_comm (2 ^ d) k]; omega
      · by_cases hca : c = a₀
        · rw [hca]
          let S1 : Finset (Z2Vert d k) := {none}
          let S2 : Finset (Z2Vert d k) :=
            (Finset.univ.erase (q₀, r₀)).image (fun p => some (0, p.1, p.2))
          have hpart : Finset.univ.filter (fun v : Z2Vert d k => v ≠ some (a₀, q₀, r₀) ∧ z2Col (some (a₀, q₀, r₀)) v = a₀) =
              S1 ∪ S2 := by
            ext v
            simp only [S1, S2, mem_filter, mem_univ, true_and, mem_union, mem_singleton, mem_image, mem_erase, Prod.exists]
            cases v with
            | none => simp [z2Col]
            | some y =>
              rcases y with ⟨b, q, r⟩
              constructor
              · rintro ⟨hne, hcol⟩
                by_cases hab : a₀ = b
                · subst hab; simp [z2Col, ha0, Ne.symm ha0] at hcol
                · simp only [z2Col, hab, ↓reduceIte] at hcol
                  split_ifs at hcol with h
                  · exact (ha0 hcol.symm).elim
                  · have hb0 : b = 0 := by simpa using hcol
                    subst hb0; right
                    exact ⟨q, r, ⟨fun hp => h ⟨Or.inr rfl, (Prod.mk.inj hp).1.symm, (Prod.mk.inj hp).2.symm⟩, trivial⟩, rfl⟩
              · rintro (heq | ⟨q, r, hp, heq⟩)
                · cases heq
                · cases heq
                  have hqr : ¬(q₀ = q ∧ r₀ = r) := fun ⟨h1, h2⟩ => hp.1 (Prod.ext h1.symm h2.symm)
                  exact ⟨fun h => ha0 (by injection h with h'; exact (Prod.mk.inj h').1.symm),
                    by simp [z2Col, ha0, hqr]⟩
          have hd12 : Disjoint S1 S2 := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            simp only [S1, S2, mem_singleton, mem_image] at hv1 hv2
            subst hv1; rcases hv2 with ⟨_, _, heq⟩; cases heq
          rw [hpart, Finset.card_union_of_disjoint hd12, Finset.card_singleton]
          rw [Finset.card_image_of_injective _ (fun p₁ p₂ h => by
            injection h with h'; exact (Prod.mk.inj h').2)]
          rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_prod,
            Fintype.card_fin, card_Z2Vec]
          have : 1 ≤ k * 2 ^ d := Nat.mul_pos hk (by omega)
          rw [mul_comm (2 ^ d) k]; omega
        · -- c ≠ 0 and c ≠ a₀
          have hne_ac : a₀ + c ≠ 0 := fun h => hca (z2_eq_of_add_eq_zero h).symm
          have hne_aa : a₀ ≠ a₀ + c := fun h => hc0 (by simpa using h.symm)
          have hbij : (Finset.univ.filter (fun v : Z2Vert d k => v ≠ some (a₀, q₀, r₀) ∧ z2Col (some (a₀, q₀, r₀)) v = c)).card =
              (Finset.univ : Finset (Fin k × Z2Vec d)).card := by
            refine Finset.card_bij (fun v _ => match v with
              | none => (q₀, r₀)
              | some (_, q, r) => (q, r)) ?_ ?_ ?_
            · intro _ _; exact mem_univ _
            · intro v₁ hv₁ v₂ hv₂ heq
              have h₁ := (mem_filter.mp hv₁).2.2
              have h₂ := (mem_filter.mp hv₂).2.2
              cases v₁ with
              | none => exact absurd h₁.symm hca
              | some x₁ =>
                cases v₂ with
                | none => exact absurd h₂.symm hca
                | some x₂ =>
                  rcases x₁ with ⟨b₁, q₁, r₁⟩
                  rcases x₂ with ⟨b₂, q₂, r₂⟩
                  simp only [Prod.mk.injEq] at heq
                  have hb1 : b₁ = a₀ + c := by
                    by_cases hab : a₀ = b₁
                    · subst hab; simp [z2Col, ha0, Ne.symm hc0] at h₁
                    · simp only [z2Col, hab, ↓reduceIte] at h₁
                      split_ifs at h₁ with h
                      · exact absurd h₁.symm hc0
                      · have := congrArg (a₀ + ·) h₁
                        simpa [← add_assoc, z2_add_self] using this
                  have hb2 : b₂ = a₀ + c := by
                    by_cases hab : a₀ = b₂
                    · subst hab; simp [z2Col, ha0, Ne.symm hc0] at h₂
                    · simp only [z2Col, hab, ↓reduceIte] at h₂
                      split_ifs at h₂ with h
                      · exact absurd h₂.symm hc0
                      · have := congrArg (a₀ + ·) h₂
                        simpa [← add_assoc, z2_add_self] using this
                  rw [hb1, hb2, heq.1, heq.2]
            · intro ⟨q, r⟩ _
              refine ⟨some (a₀ + c, q, r), ?_, rfl⟩
              refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
              · intro h; injection h with h'; exact hne_aa (Prod.mk.inj h').1.symm
              · simp [z2Col, hne_aa, ha0, hne_ac, ← add_assoc, z2_add_self]
          rw [hbij, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_Z2Vec, mul_comm]

/-- Cardinality of ordered repair pairs is bounded by `3 * k * 2^d * (2^d - 1)`. -/
lemma card_z2Repair_le (d k : ℕ) :
    ((Finset.univ : Finset (Z2Vert d k × Z2Vert d k)).filter (fun p => isZ2Repair p.1 p.2)).card ≤
      3 * (2 ^ d * k) * (2 ^ d - 1) := by
  classical
  let dom : Finset (Fin k × Z2Vec d × Z2Vec d) :=
    (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Z2Vec d)) ×ˢ
      ((Finset.univ : Finset (Z2Vec d)).erase 0)
  let R1 : Finset (Z2Vert d k × Z2Vert d k) :=
    dom.image (fun ⟨q, r, δ⟩ => (some (0, q, r), some (0, q, r + δ)))
  let R2 : Finset (Z2Vert d k × Z2Vert d k) :=
    dom.image (fun ⟨q, r, b⟩ => (some (0, q, r), some (b, q, r)))
  let R3 : Finset (Z2Vert d k × Z2Vert d k) :=
    dom.image (fun ⟨q, r, a⟩ => (some (a, q, r), some (0, q, r)))
  have hsub : (Finset.univ : Finset (Z2Vert d k × Z2Vert d k)).filter (fun p => isZ2Repair p.1 p.2) ⊆
      R1 ∪ (R2 ∪ R3) := by
    rintro ⟨u, v⟩ h
    have hr := (mem_filter.mp h).2
    cases u with
    | none => simp [isZ2Repair] at hr
    | some x =>
      rcases x with ⟨a, q₁, r₁⟩
      cases v with
      | none => simp [isZ2Repair] at hr
      | some y =>
        rcases y with ⟨b, q₂, r₂⟩
        simp only [isZ2Repair] at hr
        simp only [R1, R2, R3, dom, mem_union, mem_image, mem_product, mem_univ, mem_erase, true_and, and_true]
        rcases hr with ⟨rfl, rfl, rfl, hne⟩ | ⟨⟨rfl, hb⟩ | ⟨ha, rfl⟩, rfl, rfl⟩
        · left
          refine ⟨(q₁, r₁, r₁ + r₂), ?_, ?_⟩
          · intro h0; exact hne (z2_eq_of_add_eq_zero h0)
          · simp [← add_assoc, z2_add_self]
        · right; left; exact ⟨(q₁, r₁, b), hb, rfl⟩
        · right; right; exact ⟨(q₁, r₁, a), ha, rfl⟩
  have hcard_dom : dom.card = 2 ^ d * k * (2 ^ d - 1) := by
    simp only [dom, Finset.card_product, Finset.card_erase_of_mem (mem_univ (0 : Z2Vec d)),
      Finset.card_univ, Fintype.card_fin, card_Z2Vec]
    ring
  calc _ ≤ (R1 ∪ (R2 ∪ R3)).card := Finset.card_le_card hsub
    _ ≤ R1.card + (R2 ∪ R3).card := Finset.card_union_le _ _
    _ ≤ R1.card + (R2.card + R3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ dom.card + (dom.card + dom.card) :=
        Nat.add_le_add Finset.card_image_le (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    _ = 3 * (2 ^ d * k) * (2 ^ d - 1) := by rw [hcard_dom]; ring

/-- Exact balanced `2^d`-coloring of `K_{2^d * (2^d * k) + 1}` realizing `Latin(Z_2^d)`. -/
noncomputable def latinZ2dColoring (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    BalancedColoring (2 ^ d * (2 ^ d * k) + 1) (2 ^ d) (2 ^ d * k) :=
  let eV : Z2Vert d k ≃ Fin (2 ^ d * (2 ^ d * k) + 1) :=
    Fintype.equivFinOfCardEq (card_Z2Vert d k)
  let eC : Z2Vec d ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (card_Z2Vec d)
  { color := fun u v => eC (z2Col (eV.symm u) (eV.symm v))
    symm := fun u v => congrArg eC (z2Col_symm _ _)
    deg_eq := fun u col => by
      have hcard := z2Col_deg_eq hd hk (eV.symm u) (eC.symm col)
      have heq_card : (Finset.univ.filter (fun v : Fin (2 ^ d * (2 ^ d * k) + 1) =>
          v ≠ u ∧ eC (z2Col (eV.symm u) (eV.symm v)) = col)).card =
          (Finset.univ.filter (fun v : Z2Vert d k =>
            v ≠ eV.symm u ∧ z2Col (eV.symm u) v = eC.symm col)).card := by
        refine Finset.card_bij (fun v _ => eV.symm v) ?_ ?_ ?_
        · intro v hv
          rw [mem_filter] at hv ⊢
          refine ⟨mem_univ _, fun h => hv.2.1 (eV.symm.injective h), ?_⟩
          exact eC.injective (by simpa using hv.2.2)
        · intro v₁ _ v₂ _ h; exact eV.symm.injective h
        · intro w hw
          rw [mem_filter] at hw
          refine ⟨eV w, mem_filter.mpr ⟨mem_univ _, fun h => hw.2.1 (by simpa using congrArg eV.symm h), ?_⟩,
            eV.symm_apply_apply w⟩
          simpa using congrArg eC hw.2.2
      exact heq_card.trans hcard }

/-! ### 4. Zero-Density Barrier Theorem & Concrete `m = 8` Corollaries -/

/-- Set of injective rainbow embeddings `f : Fin v → Fin n` of `H` in `c`. -/
def rainbowEmbeddings {n m t v : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] : Finset (Fin v → Fin n) :=
  Finset.univ.filter (fun f =>
    Function.Injective f ∧
    ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂))

/-- `H` has positive rainbow density if there exists `ε > 0` such that every sufficiently
large balanced `e(H)`-coloring of `K_{mt+1}` contains at least `ε * n^{v(H)}` rainbow copies. -/
def HasPositiveRainbowDensity {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ c : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t,
      ε * ((H.edgeFinset.card * t + 1 : ℕ) : ℝ) ^ v ≤ ((rainbowEmbeddings c H).card : ℝ)

/-- Every rainbow embedding of a `2^d`-edge graph avoiding all repair edges has
`∑ u ∈ oddVerts H, L (f u) = 0`. -/
private lemma sum_oddVerts_eq_zero_of_no_repair {d k v : ℕ} (hd : 2 ≤ d)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d)
    (g : Fin v → Z2Vert d k)
    (hrain : ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hnorep : ∀ u w : Fin v, H.Adj u w → ¬ isZ2Repair (g u) (g w)) :
    ∑ u ∈ oddVerts H, z2Label (g u) = 0 := by
  let colEdge : Sym2 (Fin v) → Z2Vec d :=
    Sym2.lift ⟨fun a b => z2Col (g a) (g b), fun a b => z2Col_symm (g a) (g b)⟩
  have hinj : Set.InjOn colEdge (H.edgeFinset : Set (Sym2 (Fin v))) := by
    intro e₁ he₁ e₂ he₂ hc
    refine Sym2.ind (fun a₁ b₁ h₁ => Sym2.ind (fun a₂ b₂ h₂ hcol => ?_) e₂ he₂) e₁ he₁ hc
    exact hrain a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂)
      (by simpa [colEdge] using hcol)
  have himg_eq : H.edgeFinset.image colEdge = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_image_of_injOn hinj, he, card_Z2Vec]
  have hsum_eq : ∑ e ∈ H.edgeFinset, edgeZ2Sum (fun u => z2Label (g u)) e =
      ∑ e ∈ H.edgeFinset, colEdge e := by
    refine Finset.sum_congr rfl fun e he_mem => ?_
    refine Sym2.ind (fun a b h => ?_) e he_mem
    exact (z2Col_eq_add_of_not_repair (hnorep a b (SimpleGraph.mem_edgeFinset.mp h))).symm
  have hsum_img : ∑ e ∈ H.edgeFinset, colEdge e = ∑ z ∈ H.edgeFinset.image colEdge, z :=
    (Finset.sum_image (f := id) fun x hx y hy h => hinj hx hy h).symm
  rw [← sum_edges_z2Vec_eq_sum_oddVerts H (fun u => z2Label (g u)), hsum_eq, hsum_img, himg_eq]
  exact z2_sum_univ_eq_zero hd

/-- Upper bound `#(rainbowEmbeddings (latinZ2dColoring d k) H) ≤ 6 * 2^d * n^(v - 1)`
whenever every rainbow embedding into `z2Col` must use at least one repair edge. -/
private lemma card_rainbowEmbeddings_le_of_hits_repair {d k v : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d)
    (hhits : ∀ g : Fin v → Z2Vert d k,
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u w : Fin v, H.Adj u w ∧ isZ2Repair (g u) (g w)) :
    (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      6 * 2 ^ d * (2 ^ d * (2 ^ d * k) + 1) ^ (v - 1) := by
  let n := 2 ^ d * (2 ^ d * k) + 1
  let m := 2 ^ d
  let s := 2 ^ d * k
  let eV : Z2Vert d k ≃ Fin n := Fintype.equivFinOfCardEq (card_Z2Vert d k)
  let eC : Z2Vec d ≃ Fin m := Fintype.equivFinOfCardEq (card_Z2Vec d)
  let R : Finset (Z2Vert d k × Z2Vert d k) :=
    Finset.univ.filter (fun p => isZ2Repair p.1 p.2)
  let E_ord : Finset (Fin v × Fin v) :=
    Finset.univ.filter (fun p => H.Adj p.1 p.2)
  -- Each bad g is covered by choosing an ordered edge (u, w) in E_ord and a pair p in R
  have hcov : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      ∑ uw ∈ E_ord, ∑ p ∈ R,
        (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card := by
    have hmap : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card =
        ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card := by
      symm
      refine Finset.card_image_of_injective _ (fun f₁ f₂ h => ?_)
      funext u
      exact eV.symm.injective (congrFun h u)
    rw [hmap]
    let bigU : Finset (Fin v → Z2Vert d k) :=
      E_ord.biUnion (fun uw => R.biUnion (fun p =>
        Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)))
    have hsub : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u)) ⊆ bigU := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      have hrain := (mem_filter.mp hf).2.2
      have hrain_g : ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
          z2Col (eV.symm (f u₁)) (eV.symm (f v₁)) = z2Col (eV.symm (f u₂)) (eV.symm (f v₂)) →
          s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h₁ h₂ hc =>
        hrain u₁ v₁ u₂ v₂ h₁ h₂ (congrArg eC hc)
      rcases hhits (fun u => eV.symm (f u)) hrain_g with ⟨u, w, huw, hrep⟩
      refine mem_biUnion.mpr ⟨(u, w), mem_filter.mpr ⟨mem_univ _, huw⟩, ?_⟩
      refine mem_biUnion.mpr ⟨(eV.symm (f u), eV.symm (f w)), mem_filter.mpr ⟨mem_univ _, hrep⟩, ?_⟩
      simp
    calc ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card
        ≤ bigU.card := Finset.card_le_card hsub
      _ ≤ ∑ uw ∈ E_ord, (R.biUnion (fun p =>
            Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ uw ∈ E_ord, ∑ p ∈ R,
            (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  -- Bound each fiber card by n^(v - 2)
  have hfib : ∀ uw ∈ E_ord, ∀ p ∈ R,
      (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        n ^ (v - 2) := by
    intro uw huw p _
    have hne : uw.1 ≠ uw.2 := H.ne_of_adj (mem_filter.mp huw).2
    let rem : Finset (Fin v) := (Finset.univ.erase uw.1).erase uw.2
    have hrem_card : rem.card = v - 2 := by
      have h2 : uw.2 ∈ Finset.univ.erase uw.1 := Finset.mem_erase.mpr ⟨hne.symm, mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_eq : (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        Fintype.card ({x : Fin v // x ∈ rem} → Z2Vert d k) := by
      refine Finset.card_le_card_of_injOn (fun g x => g x.1) (fun _ _ => mem_univ _) ?_
      intro g₁ hg₁ g₂ hg₂ heq
      have h₁ := (mem_filter.mp hg₁).2
      have h₂ := (mem_filter.mp hg₂).2
      funext u
      by_cases h_u1 : u = uw.1
      · subst h_u1; exact h₁.1.trans h₂.1.symm
      · by_cases h_u2 : u = uw.2
        · subst h_u2; exact h₁.2.trans h₂.2.symm
        · have hmem : u ∈ rem := Finset.mem_erase.mpr ⟨h_u2, Finset.mem_erase.mpr ⟨h_u1, mem_univ _⟩⟩
          exact congrFun heq ⟨u, hmem⟩
    refine le_trans hcard_eq (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_coe, hrem_card, card_Z2Vert d k]
  -- Bound |E_ord| = 2 * |E| = 2 * m
  have hEord_card : E_ord.card = 2 * m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have : E_ord.card = ∑ u : Fin v, H.degree u := by
      simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
      change (Finset.univ.filter (fun p : Fin v × Fin v => H.Adj p.1 p.2)).card = _
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1; funext u
      rw [← Finset.card_filter]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [this, hhand, he]
  have hR_card : R.card ≤ 3 * s * (m - 1) := card_z2Repair_le d k
  have hsm_le : s * (m - 1) ≤ n := by
    calc s * (m - 1) ≤ s * m := Nat.mul_le_mul_left s (Nat.sub_le _ _)
      _ = m * s := mul_comm _ _
      _ ≤ m * s + 1 := Nat.le_succ _
  calc (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card
      ≤ ∑ uw ∈ E_ord, ∑ _p ∈ R, n ^ (v - 2) :=
        le_trans hcov (Finset.sum_le_sum fun uw huw => Finset.sum_le_sum fun p hp => hfib uw huw p hp)
    _ = E_ord.card * (R.card * n ^ (v - 2)) := by simp [Finset.sum_const, smul_eq_mul]
    _ = (2 * m) * R.card * n ^ (v - 2) := by rw [hEord_card]; ring
    _ ≤ (2 * m) * (3 * n) * n ^ (v - 2) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_)
        calc R.card ≤ 3 * (s * (m - 1)) := by linarith
          _ ≤ 3 * n := Nat.mul_le_mul_left 3 hsm_le
    _ = 6 * m * (n * n ^ (v - 2)) := by ring
    _ = 6 * m * n ^ (v - 1) := by
        congr 1
        have hv_eq : v - 1 = (v - 2) + 1 := by omega
        rw [hv_eq, pow_succ']

/-- Helper turning the `O(n^(v-1))` bound on `latinZ2dColoring` into `¬ HasPositiveRainbowDensity H`. -/
private lemma not_pos_density_of_linear_Z2d {d v : ℕ} (hd : 2 ≤ d) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d)
    (hhits : ∀ (k : ℕ) (g : Fin v → Z2Vert d k),
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u w : Fin v, H.Adj u w ∧ isZ2Repair (g u) (g w)) :
    ¬ HasPositiveRainbowDensity H := by
  rintro ⟨ε, hε, t₀, ht₀⟩
  let m := 2 ^ d
  have hm_pos : 0 < m := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((6 : ℝ) / ε)
  let k := max 1 (max t₀ k0)
  have hk1 : 1 ≤ k := le_max_left _ _
  have ht_ge : t₀ ≤ m * k := by
    calc t₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = 1 * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hm_pos
  have hk_ge_k0 : k0 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := m * (m * k) + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlb : ε * (n : ℝ) ^ v ≤ ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) := by
    have hcard_eq : (rainbowEmbeddings (castBalancedColoring he (latinZ2dColoring d k (by omega) hk1)) H).card =
        (rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card := by
      refine Finset.card_bij (fun f _ u => Fin.cast (by rw [he]) (f u)) ?_ ?_ ?_
      · intro f hf
        rw [rainbowEmbeddings, mem_filter] at hf ⊢
        refine ⟨mem_univ _, fun a b hab => hf.2.1 (Fin.ext (by simpa using congrArg Fin.val hab)), ?_⟩
        intro u₁ v₁ u₂ v₂ ha₁ ha₂ hcol
        exact hf.2.2 u₁ v₁ u₂ v₂ ha₁ ha₂ (by
          rw [castBalancedColoring_color, castBalancedColoring_color]
          exact congrArg (Fin.cast he.symm) hcol)
      · intro f₁ _ f₂ _ h
        funext u; exact Fin.ext (by simpa using congrArg Fin.val (congrFun h u))
      · intro g hg
        rw [rainbowEmbeddings, mem_filter] at hg
        refine ⟨fun u => Fin.cast (by rw [he] : m * (m * k) + 1 = H.edgeFinset.card * (m * k) + 1) (g u),
          mem_filter.mpr ⟨mem_univ _,
            fun a b hab => hg.2.1 (Fin.ext (by simpa using congrArg Fin.val hab)),
            fun u₁ v₁ u₂ v₂ ha₁ ha₂ hcol => hg.2.2 u₁ v₁ u₂ v₂ ha₁ ha₂ (by
              rw [castBalancedColoring_color, castBalancedColoring_color] at hcol
              exact Fin.ext (by simpa using congrArg Fin.val hcol))⟩,
          by funext u; simp⟩
    have h0 := ht₀ (m * k) ht_ge (castBalancedColoring he (latinZ2dColoring d k (by omega) hk1))
    rw [hcard_eq] at h0
    simpa [he, n, m] using h0
  have hub_nat := card_rainbowEmbeddings_le_of_hits_repair (by omega : 1 ≤ d) hk1 hv H he (hhits k)
  have hub : ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) ≤
      (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := by
    exact_mod_cast hub_nat
  have hcomb : ε * (n : ℝ) ^ v ≤ (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := le_trans hlb hub
  have hpow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow, ← mul_assoc] at hcomb
  have hlin : ε * (n : ℝ) ≤ (6 * m : ℝ) := le_of_mul_le_mul_right hcomb (by positivity)
  have hgt : (6 * m : ℝ) < ε * (n : ℝ) := by
    have h1 : (6 : ℝ) < ε * (k : ℝ) := by
      have : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_k0
      have : (6 : ℝ) / ε < (k : ℝ) := lt_of_lt_of_le hk0 this
      have := (div_lt_iff₀ hε).mp this
      linarith
    have h2 : (m : ℝ) * (k : ℝ) < (n : ℝ) := by
      have : m * k < n := by
        calc m * k = 1 * (m * k) := by ring
          _ ≤ m * (m * k) := Nat.mul_le_mul_right _ hm_pos
          _ < m * (m * k) + 1 := Nat.lt_succ_self _
      exact_mod_cast this
    nlinarith
  linarith

/-- **Main Theorem A (`Latin(Z_2^d)` Two-Odd Barrier)**: Every `2^d`-edge graph (`d ≥ 2`)
with exactly two odd-degree vertices `u ≠ w` sharing a common neighbor `z` has
**zero rainbow density** (no positive-density Flag Algebra proof can exist!). -/
theorem not_hasPositiveRainbowDensity_of_two_odd {d v : ℕ} (hd : 2 ≤ d) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d)
    (u w z : Fin v) (huw : u ≠ w) (hodd : oddVerts H = {u, w})
    (huz : H.Adj u z) (hwz : H.Adj w z) :
    ¬ HasPositiveRainbowDensity H := by
  refine not_pos_density_of_linear_Z2d hd hv H he fun k g hrain => ?_
  by_contra hno
  push Not at hno
  have hsum := sum_oddVerts_eq_zero_of_no_repair hd H he g hrain hno
  rw [hodd, Finset.sum_pair huw] at hsum
  have hLab : z2Label (g u) = z2Label (g w) := z2_eq_of_add_eq_zero hsum
  have hcol : z2Col (g u) (g z) = z2Col (g w) (g z) := by
    rw [z2Col_eq_add_of_not_repair (hno u z huz), z2Col_eq_add_of_not_repair (hno w z hwz), hLab]
  have hs := hrain u z w z huz hwz hcol
  rcases Sym2.eq_iff.mp hs with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact huw h1
  · exact H.ne_of_adj huz h1

/-- **Main Theorem B (`Latin(Z_2^d)` Four-Odd Barrier)**: Every `2^d`-edge graph (`d ≥ 2`)
with exactly four odd-degree vertices `{o₁, o₂, o₃, o₄}` containing two vertex-disjoint
edges `o₁o₂` and `o₃o₄` has **zero rainbow density**! -/
theorem not_hasPositiveRainbowDensity_of_four_odd {d v : ℕ} (hd : 2 ≤ d) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = 2 ^ d)
    (o₁ o₂ o₃ o₄ : Fin v)
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h14 : o₁ ≠ o₄)
    (h23 : o₂ ≠ o₃) (h24 : o₂ ≠ o₄) (h34 : o₃ ≠ o₄)
    (hodd : oddVerts H = {o₁, o₂, o₃, o₄})
    (hadj12 : H.Adj o₁ o₂) (hadj34 : H.Adj o₃ o₄) :
    ¬ HasPositiveRainbowDensity H := by
  refine not_pos_density_of_linear_Z2d hd hv H he fun k g hrain => ?_
  by_contra hno
  push Not at hno
  have hsum := sum_oddVerts_eq_zero_of_no_repair hd H he g hrain hno
  rw [hodd] at hsum
  have hsum4 : z2Label (g o₁) + (z2Label (g o₂) + (z2Label (g o₃) + z2Label (g o₄))) = 0 := by
    rwa [Finset.sum_insert (by simp [h12, h13, h14]),
         Finset.sum_insert (by simp [h23, h24]),
         Finset.sum_pair h34] at hsum
  have hpair : z2Label (g o₁) + z2Label (g o₂) = z2Label (g o₃) + z2Label (g o₄) :=
    z2_eq_of_add_eq_zero (by simpa [add_assoc] using hsum4)
  have hcol : z2Col (g o₁) (g o₂) = z2Col (g o₃) (g o₄) := by
    rw [z2Col_eq_add_of_not_repair (hno o₁ o₂ hadj12),
        z2Col_eq_add_of_not_repair (hno o₃ o₄ hadj34), hpair]
  have hs := hrain o₁ o₂ o₃ o₄ hadj12 hadj34 hcol
  rcases Sym2.eq_iff.mp hs with ⟨h, _⟩ | ⟨h, _⟩
  · exact h13 h
  · exact h14 h

/-! ### 5. Concrete `m = 8` (`d = 3`) Barrier Corollaries -/

/-- The 4-wheel (square pyramid) `W_4` on 5 vertices and 8 edges (planar, `K_4`-free, 2-percolating). -/
abbrev graphW4 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0,1),(0,2),(0,3),(0,4),(1,2),(2,3),(3,4),(4,1)]

/-- `K_5 - P_3` on 5 vertices and 8 edges (2-percolating). -/
abbrev graphK5MinusP3 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0,1),(0,2),(0,3),(0,4),(2,3),(2,4),(3,4),(1,2)]

/-- `K_{3,3} - e` on 6 vertices and 8 edges (bipartite, planar). -/
abbrev graphK33MinusE : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4)]

/-- Theta graph `Θ(2, 2, 4)` on 7 vertices and 8 edges (series-parallel, treewidth 2). -/
abbrev graphTheta224 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0,2),(2,1),(0,3),(3,1),(0,4),(4,5),(5,6),(6,1)]

private lemma card_edges_eq_half_sum_deg {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    {m : ℕ} (h : ∑ u : Fin v, H.degree u = 2 * m) : H.edgeFinset.card = m := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  omega

private lemma deg_eq_filter_card {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (u : Fin v) :
    H.degree u = (Finset.univ.filter (fun w : Fin v => H.Adj u w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

theorem not_hasPositiveRainbowDensity_W4 : ¬ HasPositiveRainbowDensity graphW4 := by
  have hdeg : ∀ u : Fin 5, graphW4.degree u =
      (match u.val with | 0 => 4 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphW4.edgeFinset.card = 2 ^ 3 :=
    card_edges_eq_half_sum_deg graphW4 (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphW4 = {1, 2, 3, 4} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_four_odd (d := 3) (by omega) (by omega) graphW4
    he 1 2 3 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hodd (by decide) (by decide)

theorem not_hasPositiveRainbowDensity_K5_minus_P3 : ¬ HasPositiveRainbowDensity graphK5MinusP3 := by
  have hdeg : ∀ u : Fin 5, graphK5MinusP3.degree u =
      (match u.val with | 0 => 4 | 1 => 2 | 2 => 4 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphK5MinusP3.edgeFinset.card = 2 ^ 3 :=
    card_edges_eq_half_sum_deg graphK5MinusP3 (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphK5MinusP3 = {3, 4} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_two_odd (d := 3) (by omega) (by omega) graphK5MinusP3
    he 3 4 0 (by decide) hodd (by decide) (by decide)

theorem not_hasPositiveRainbowDensity_K33_minus_e : ¬ HasPositiveRainbowDensity graphK33MinusE := by
  have hdeg : ∀ u : Fin 6, graphK33MinusE.degree u =
      (match u.val with | 2 => 2 | 5 => 2 | _ => 3) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphK33MinusE.edgeFinset.card = 2 ^ 3 :=
    card_edges_eq_half_sum_deg graphK33MinusE (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphK33MinusE = {0, 1, 3, 4} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_four_odd (d := 3) (by omega) (by omega) graphK33MinusE
    he 0 3 1 4
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by rw [hodd]; ext u; fin_cases u <;> decide) (by decide) (by decide)

theorem not_hasPositiveRainbowDensity_Theta224 : ¬ HasPositiveRainbowDensity graphTheta224 := by
  have hdeg : ∀ u : Fin 7, graphTheta224.degree u =
      (match u.val with | 0 => 3 | 1 => 3 | _ => 2) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  have he : graphTheta224.edgeFinset.card = 2 ^ 3 :=
    card_edges_eq_half_sum_deg graphTheta224 (by simp_rw [hdeg]; decide)
  have hodd : oddVerts graphTheta224 = {0, 1} := by
    ext u; simp only [oddVerts, mem_filter, mem_univ, true_and, hdeg]
    fin_cases u <;> decide
  exact not_hasPositiveRainbowDensity_of_two_odd (d := 3) (by omega) (by omega) graphTheta224
    he 0 1 2 (by decide) hodd (by decide) (by decide)

end Erdos811.ZeroDensityBarriers
