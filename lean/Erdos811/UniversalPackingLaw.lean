import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.TheoryOf811
import Erdos811.CkUniform
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Universal Packing Law for Erdős Problem #811 (`UniversalPackingLaw.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Proves **universal, regularity-lemma-free, citation-free** balanced-rainbow packing laws for
`r F = F ⊔ ... ⊔ F` (`r` vertex-disjoint copies of ANY finite graph `F`):
1. **Heavy-Color-Set Hypergraph Matching Lifting** (`hasRainbow_disjointCopies_of_heavy_matching`,
   `exists_colorSubset_no_heavy_of_no_disjointCopies`).
2. **Universal Non-Rainbow Edge-Collision Counting** in the `|Y| * t`-regular subgraph `G_Y`
   (`card_nonInjective_le`, `card_nonRainbow_inj_in_Y_le`, `hasRainbow_disjointCopies_of_hom_lb`).
3. **Elementary Homomorphism Lower Bounds** (zero eigenvalues, zero regularity lemma):
   - **Jensen for `K_{a,b}`:** `n^{a+b} (d/n)^{ab} ≤ hom(K_{a,b}, G)`.
   - **Cauchy–Schwarz for `C_{2k}`:** `d^{2k} ≤ hom(C_{2k}, G)`.
   - **Moon–Moser for `K_χ`:** `∏_{j<χ} (n - j(n - d)) ≤ hom(K_χ, G)`.
   - **Iterated Jensen Blow-Up:** `(hom(K_χ, G) / n^χ)^{∏ a_i} ≤ hom(K_{a_0,...,a_{χ-1}}, G) / n^{∑ a_i}`.
4. **Main Theorems:**
   - **Theorem P1a:** `r K_{a,b}` exact asymptotic slope `1` (`(m - (r-1)e)^{e-1} > C(e,2) m^{e-2}`).
   - **Theorem P1b:** `r C_{2k}` exact asymptotic slope `1` (`m = 2kr + O(r^{1 - 1/(2k-1)})`,
     e.g. `r C_4` at `m = 4r + O(r^{2/3})`).
   - **Theorem P1c:** **ALL bipartite graphs `F`** (`e ≥ 2`): `lim_{r → ∞} m₀(r F) / e(r F) = 1`.
   - **Theorem P2a:** **ALL cliques `r K_k`** (`k ≥ 3, r ≥ 1`) with additive constant slack above
     `(k - 1) C(k, 2) r` — including **`r K_4` at `m ≥ 18r + 50`** and **`r K_5` at `m ≥ 40r + 441`**!
   - **Theorem P2b:** **ALL `χ`-chromatic graphs `r F`** (`χ ≥ 3, r ≥ 1`) at `(χ - 1 + o(1)) e r`.
   - Direct DeepMind `FormalConjectures` `TopEdgeLabeling` bridges (`fc_*`).
-/

namespace Erdos811.UniversalPackingLaw

open Finset SimpleGraph Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.TheoryOf811
open scoped BigOperators

/-! ### 1. Disjoint Copies Graph `graphDisjointCopies r F` -/

/-- `r` vertex-disjoint copies of `F` on `Fin (r * v)`. -/
def graphDisjointCopies (r : ℕ) {v : ℕ} (F : SimpleGraph (Fin v)) : SimpleGraph (Fin (r * v)) where
  Adj x y :=
    if hv : 0 < v then
      x.val / v = y.val / v ∧ F.Adj ⟨x.val % v, Nat.mod_lt _ hv⟩ ⟨y.val % v, Nat.mod_lt _ hv⟩
    else False
  symm := ⟨fun x y h => by
    by_cases hv : 0 < v
    · simp only [dif_pos hv] at h ⊢
      exact ⟨h.1.symm, F.symm.symm _ _ h.2⟩
    · simp [dif_neg hv] at h⟩
  loopless := ⟨fun x h => by
    by_cases hv : 0 < v
    · simp only [dif_pos hv] at h
      exact F.loopless.irrefl _ h.2
    · simp [dif_neg hv] at h⟩

instance instDecidableRelDisjointCopies (r : ℕ) {v : ℕ} (F : SimpleGraph (Fin v))
    [DecidableRel F.Adj] : DecidableRel (graphDisjointCopies r F).Adj := fun x y => by
  unfold graphDisjointCopies
  dsimp only
  split_ifs with hv
  · exact inferInstanceAs (Decidable (x.val / v = y.val / v ∧
      F.Adj ⟨x.val % v, Nat.mod_lt _ hv⟩ ⟨y.val % v, Nat.mod_lt _ hv⟩))
  · exact inferInstanceAs (Decidable False)

private lemma copy_vertex_lt {r v : ℕ} (j : Fin r) (u : Fin v) : j.val * v + u.val < r * v := by
  have h1 : j.val + 1 ≤ r := j.isLt
  have h2 : u.val < v := u.isLt
  have h3 : (j.val + 1) * v ≤ r * v := Nat.mul_le_mul_right v h1
  rw [add_mul, one_mul] at h3
  omega

private lemma div_lt_r_of_lt_rv {r v k : ℕ} (h : k < r * v) : k / v < r :=
  Nat.div_lt_of_lt_mul (by linarith)

/-- Exact edge count: `e(r F) = r * e(F)`. -/
lemma card_edges_graphDisjointCopies (r : ℕ) {v : ℕ} (F : SimpleGraph (Fin v))
    [DecidableRel F.Adj] :
    (graphDisjointCopies r F).edgeFinset.card = r * F.edgeFinset.card := by
  by_cases hv : 0 < v
  · have hdeg : ∀ x : Fin (r * v),
        (graphDisjointCopies r F).degree x = F.degree ⟨x.val % v, Nat.mod_lt _ hv⟩ := by
      intro x
      rw [SimpleGraph.degree, SimpleGraph.degree]
      refine Finset.card_bij
        (fun y _ => (⟨y.val % v, Nat.mod_lt _ hv⟩ : Fin v))
        (fun y hy => by
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hy
          simp only [graphDisjointCopies, dif_pos hv] at hadj
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj.2)
        (fun y₁ hy₁ y₂ hy₂ heq => by
          have h1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₁
          have h2 := (SimpleGraph.mem_neighborFinset _ _ _).mp hy₂
          simp only [graphDisjointCopies, dif_pos hv] at h1 h2
          apply Fin.ext
          have hd : y₁.val / v = y₂.val / v := h1.1.symm.trans h2.1
          have hm : y₁.val % v = y₂.val % v := congrArg Fin.val heq
          have e1 := Nat.div_add_mod y₁.val v
          have e2 := Nat.div_add_mod y₂.val v
          rw [hd, hm] at e1; omega)
        (fun u hu => by
          have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
          have hj : x.val / v < r := div_lt_r_of_lt_rv x.isLt
          let y : Fin (r * v) := ⟨(x.val / v) * v + u.val, copy_vertex_lt ⟨x.val / v, hj⟩ u⟩
          have hy_div : y.val / v = x.val / v := by
            dsimp [y]
            rw [Nat.mul_comm (x.val / v) v, Nat.mul_add_div hv, Nat.div_eq_of_lt u.isLt, add_zero]
          have hy_mod : y.val % v = u.val := by
            dsimp [y]
            rw [Nat.mul_comm (x.val / v) v, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
          refine ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, Fin.ext hy_mod⟩
          change if hv' : 0 < v then
              x.val / v = y.val / v ∧ F.Adj ⟨x.val % v, Nat.mod_lt _ hv'⟩ ⟨y.val % v, Nat.mod_lt _ hv'⟩
            else False
          rw [dif_pos hv]
          refine ⟨hy_div.symm, ?_⟩
          have heq_u : (⟨y.val % v, Nat.mod_lt _ hv⟩ : Fin v) = u := Fin.ext hy_mod
          rw [heq_u]; exact hadj)
    have hsum1 := (graphDisjointCopies r F).sum_degrees_eq_twice_card_edges
    have hsum2 := F.sum_degrees_eq_twice_card_edges
    have hsum_eq : ∑ x : Fin (r * v), (graphDisjointCopies r F).degree x =
        r * ∑ u : Fin v, F.degree u := by
      simp_rw [hdeg]
      let e : Fin r × Fin v ≃ Fin (r * v) := {
        toFun := fun p => ⟨p.1.val * v + p.2.val, copy_vertex_lt p.1 p.2⟩
        invFun := fun x => (⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩, ⟨x.val % v, Nat.mod_lt _ hv⟩)
        left_inv := fun ⟨j, u⟩ => by
          apply Prod.ext
          · apply Fin.ext; dsimp
            rw [Nat.mul_comm j.val v, Nat.mul_add_div hv, Nat.div_eq_of_lt u.isLt, add_zero]
          · apply Fin.ext; dsimp
            rw [Nat.mul_comm j.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
        right_inv := fun x => by
          apply Fin.ext; dsimp
          have := Nat.div_add_mod x.val v
          linarith
      }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hinner : ∀ j : Fin r,
          ∑ u : Fin v, F.degree ⟨(e (j, u)).val % v, Nat.mod_lt _ hv⟩ =
          ∑ u : Fin v, F.degree u := fun j =>
        Finset.sum_congr rfl fun u _ => by
          have hmod : (⟨(e (j, u)).val % v, Nat.mod_lt _ hv⟩ : Fin v) = u := by
            apply Fin.ext; dsimp [e]
            rw [Nat.mul_comm j.val v, Nat.mul_add_mod, Nat.mod_eq_of_lt u.isLt]
          rw [hmod]
      rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hsum_eq, hsum2] at hsum1
    have hmul : 2 * (r * F.edgeFinset.card) = r * (2 * F.edgeFinset.card) := by ring
    omega
  · have hv0 : v = 0 := by omega
    subst hv0
    have h1 : (graphDisjointCopies r F).edgeFinset = ∅ := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, notMem_empty, iff_false]
      intro he; exact Fin.elim0 (by simpa using e.out.1)
    have h2 : F.edgeFinset = ∅ := by
      ext e; simp only [SimpleGraph.mem_edgeFinset, notMem_empty, iff_false]
      intro he; exact Fin.elim0 e.out.1
    simp [h1, h2]

/-! ### 2. Heavy-Color-Set Hypergraph Matching Lifting -/

/-- Set of color labels assigned to edges of `F` by `f`. -/
def edgeColorSet {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (f : Fin v → Fin n) : Finset (Fin m) :=
  F.edgeFinset.image (fun e => Sym2.lift ⟨c.color, c.symm⟩ (e.map f))

/-- Injective rainbow embeddings of `F` whose edge color set equals `S`. -/
def rainbowEmbsWithColors {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (S : Finset (Fin m)) : Finset (Fin v → Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    (∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
    edgeColorSet c F f = S

/-- Injective rainbow embeddings of `F` using only colors from `Y`. -/
def rainbowEmbsInY {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (Y : Finset (Fin m)) : Finset (Fin v → Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    (∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
    edgeColorSet c F f ⊆ Y

private lemma card_edgeColorSet_of_rainbow {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (f : Fin v → Fin n)
    (hrain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)) :
    (edgeColorSet c F f).card = F.edgeFinset.card := by
  unfold edgeColorSet
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ heq
  have h1 : s(e₁.out.1, e₁.out.2) = e₁ := Quot.out_eq e₁
  have h2 : s(e₂.out.1, e₂.out.2) = e₂ := Quot.out_eq e₂
  have ha1 : F.Adj e₁.out.1 e₁.out.2 := by
    have : e₁ ∈ F.edgeSet := (SimpleGraph.mem_edgeFinset).mp he₁
    rw [← h1] at this; exact this
  have ha2 : F.Adj e₂.out.1 e₂.out.2 := by
    have : e₂ ∈ F.edgeSet := (SimpleGraph.mem_edgeFinset).mp he₂
    rw [← h2] at this; exact this
  rw [← h1, ← h2] at heq ⊢
  exact hrain _ _ _ _ ha1 ha2 heq

private lemma edgeColor_mem_edgeColorSet {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (f : Fin v → Fin n)
    {u w : Fin v} (hadj : F.Adj u w) :
    c.color (f u) (f w) ∈ edgeColorSet c F f := by
  unfold edgeColorSet
  exact Finset.mem_image.mpr ⟨s(u, w), (SimpleGraph.mem_edgeFinset).mpr hadj, rfl⟩

private lemma card_embs_hitting_le {n v : ℕ} (U : Finset (Fin n)) (_hv : 1 ≤ v) :
    (Finset.univ.filter fun f : Fin v → Fin n => ∃ u : Fin v, f u ∈ U).card ≤
      v * U.card * n ^ (v - 1) := by
  have hsub : (Finset.univ.filter fun f : Fin v → Fin n => ∃ u : Fin v, f u ∈ U) ⊆
      Finset.univ.biUnion (fun u : Fin v => U.biUnion (fun x : Fin n =>
        Finset.univ.filter fun f : Fin v → Fin n => f u = x)) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨u, hu⟩
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨f u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
  have hfix : ∀ (u : Fin v) (x : Fin n),
      (Finset.univ.filter fun f : Fin v → Fin n => f u = x).card = n ^ (v - 1) := by
    intro u x
    let e : {f : Fin v → Fin n // f u = x} ≃ ({w : Fin v // w ≠ u} → Fin n) := {
      toFun := fun f w => f.1 w.1
      invFun := fun g => ⟨fun w => if h : w = u then x else g ⟨w, h⟩, by simp⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext w
        by_cases h : w = u
        · subst h; simp [hf]
        · simp [h]
      right_inv := fun g => by funext ⟨w, hw⟩; simp [hw]
    }
    have hcard_eq : (Finset.univ.filter fun f : Fin v → Fin n => f u = x).card =
        Fintype.card {f : Fin v → Fin n // f u = x} := by
      rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc (Finset.univ.filter fun f : Fin v → Fin n => ∃ u : Fin v, f u ∈ U).card
      ≤ ∑ u : Fin v, ∑ x ∈ U, (Finset.univ.filter fun f : Fin v → Fin n => f u = x).card :=
          (Finset.card_le_card hsub).trans
            (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun u _ => Finset.card_biUnion_le))
    _ = ∑ _u : Fin v, ∑ _x ∈ U, n ^ (v - 1) := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => hfix u x
    _ = v * U.card * n ^ (v - 1) := by
          simp [Finset.sum_const, smul_eq_mul, mul_assoc]

/-- **Lemma 1 (Heavy-Color-Set Matching Lifting):**
If there exist `r` pairwise disjoint color sets `S_0, ..., S_{r-1}` each supporting at least
`r * v * v * n^(v-1) + 1` injective rainbow embeddings of `F`, then `c` contains a rainbow
copy of `r F`. -/
theorem hasRainbow_disjointCopies_of_heavy_matching {n m t v r : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (hv : 1 ≤ v) (S : Fin r → Finset (Fin m))
    (hdisj : ∀ i j : Fin r, i ≠ j → Disjoint (S i) (S j))
    (hheavy : ∀ i : Fin r, r * v * v * n ^ (v - 1) + 1 ≤ (rainbowEmbsWithColors c F (S i)).card) :
    HasRainbow c (graphDisjointCopies r F) := by
  have hbuild : ∀ j : ℕ, (hj : j ≤ r) →
      ∃ fs : Fin j → (Fin v → Fin n),
        (∀ i : Fin j, fs i ∈ rainbowEmbsWithColors c F (S ⟨i.val, lt_of_lt_of_le i.isLt hj⟩)) ∧
        (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → ∀ u₁ u₂ : Fin v, fs i₁ u₁ ≠ fs i₂ u₂) := by
    intro j hj
    induction j with
    | zero =>
      exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨fs, hmem, hdisj_v⟩
      let U : Finset (Fin n) := Finset.univ.biUnion fun p : Fin j × Fin v => {fs p.1 p.2}
      have hU_card : U.card ≤ j * v := by
        calc U.card ≤ ∑ p : Fin j × Fin v, ({fs p.1 p.2} : Finset (Fin n)).card :=
              Finset.card_biUnion_le
          _ = j * v := by simp [Finset.sum_const, Fintype.card_prod]
      let bad := Finset.univ.filter fun f : Fin v → Fin n => ∃ u : Fin v, f u ∈ U
      have hbad_le : bad.card < (rainbowEmbsWithColors c F (S ⟨j, by omega⟩)).card := by
        have hb1 := card_embs_hitting_le U hv
        have hb2 : v * U.card * n ^ (v - 1) ≤ v * (j * v) * n ^ (v - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU_card)
        have hb3 : v * (j * v) * n ^ (v - 1) ≤ r * v * v * n ^ (v - 1) := by
          have h1 : v * (j * v) = j * v * v := by ring
          rw [h1]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        have hh := hheavy ⟨j, by omega⟩
        exact Nat.lt_of_le_of_lt (hb1.trans (hb2.trans hb3)) (Nat.lt_of_succ_le hh)
      have hne : (rainbowEmbsWithColors c F (S ⟨j, by omega⟩) \ bad).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : rainbowEmbsWithColors c F (S ⟨j, by omega⟩) ⊆ bad :=
          Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      rcases hne with ⟨g, hg⟩
      rcases Finset.mem_sdiff.mp hg with ⟨hg_mem, hg_good⟩
      have hg_avoid : ∀ u : Fin v, g u ∉ U := fun u hu =>
        hg_good (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu⟩)
      let fs' : Fin (j + 1) → (Fin v → Fin n) := fun i =>
        if h : i.val < j then fs ⟨i.val, h⟩ else g
      refine ⟨fs', ?_, ?_⟩
      · intro i
        by_cases h : i.val < j
        · simp only [fs', dif_pos h]; exact hmem ⟨i.val, h⟩
        · have heq : i.val = j := by omega
          simp only [fs', dif_neg h, heq]; exact hg_mem
      · intro i₁ i₂ hne u₁ u₂
        by_cases h1 : i₁.val < j <;> by_cases h2 : i₂.val < j
        · simp only [fs', dif_pos h1, dif_pos h2]
          exact hdisj_v ⟨i₁.val, h1⟩ ⟨i₂.val, h2⟩ (fun heq => hne (Fin.ext (by
            have := congrArg Fin.val heq; exact this))) u₁ u₂
        · simp only [fs', dif_pos h1, dif_neg h2]
          intro heq
          apply hg_avoid u₂
          rw [← heq]
          exact Finset.mem_biUnion.mpr ⟨(⟨i₁.val, h1⟩, u₁), Finset.mem_univ _, Finset.mem_singleton_self _⟩
        · simp only [fs', dif_neg h1, dif_pos h2]
          intro heq
          apply hg_avoid u₁
          rw [heq]
          exact Finset.mem_biUnion.mpr ⟨(⟨i₂.val, h2⟩, u₂), Finset.mem_univ _, Finset.mem_singleton_self _⟩
        · exact (hne (Fin.ext (by omega))).elim
  rcases hbuild r le_rfl with ⟨fs, hmem, hdisj_v⟩
  let f : Fin (r * v) → Fin n := fun x =>
    fs ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩ ⟨x.val % v, Nat.mod_lt _ hv⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    by_cases hd : x.val / v = y.val / v
    · have hmem_x := (Finset.mem_filter.mp (hmem ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩)).2.1
      have hxy' : fs ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩ ⟨x.val % v, Nat.mod_lt _ hv⟩ =
          fs ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩ ⟨y.val % v, Nat.mod_lt _ hv⟩ := by
        dsimp only [f] at hxy
        have hi : (⟨y.val / v, div_lt_r_of_lt_rv y.isLt⟩ : Fin r) =
            ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩ := Fin.ext hd.symm
        rwa [hi] at hxy
      have hmod := congrArg Fin.val (hmem_x hxy')
      dsimp at hmod
      apply Fin.ext
      have e1 := Nat.div_add_mod x.val v
      have e2 := Nat.div_add_mod y.val v
      rw [hd, hmod] at e1; omega
    · exfalso
      exact hdisj_v ⟨x.val / v, div_lt_r_of_lt_rv x.isLt⟩ ⟨y.val / v, div_lt_r_of_lt_rv y.isLt⟩
        (fun h => hd (congrArg Fin.val h))
        ⟨x.val % v, Nat.mod_lt _ hv⟩ ⟨y.val % v, Nat.mod_lt _ hv⟩ hxy
  refine ⟨⟨f, hfinj⟩, ?_⟩
  intro x₁ y₁ x₂ y₂ h1 h2 hcol
  change c.color (f x₁) (f y₁) = c.color (f x₂) (f y₂) at hcol
  dsimp only [graphDisjointCopies] at h1 h2
  have hv0 : 0 < v := by omega
  rw [dif_pos hv0] at h1 h2
  let i₁ : Fin r := ⟨x₁.val / v, div_lt_r_of_lt_rv x₁.isLt⟩
  let i₂ : Fin r := ⟨x₂.val / v, div_lt_r_of_lt_rv x₂.isLt⟩
  have hiy1 : (⟨y₁.val / v, div_lt_r_of_lt_rv y₁.isLt⟩ : Fin r) = i₁ := Fin.ext h1.1.symm
  have hiy2 : (⟨y₂.val / v, div_lt_r_of_lt_rv y₂.isLt⟩ : Fin r) = i₂ := Fin.ext h2.1.symm
  have hcol_eq : c.color (fs i₁ ⟨x₁.val % v, Nat.mod_lt _ hv⟩)
      (fs i₁ ⟨y₁.val % v, Nat.mod_lt _ hv⟩) =
      c.color (fs i₂ ⟨x₂.val % v, Nat.mod_lt _ hv⟩)
      (fs i₂ ⟨y₂.val % v, Nat.mod_lt _ hv⟩) := by
    dsimp only [f] at hcol
    rw [hiy1, hiy2] at hcol
    exact hcol
  have hS1 : c.color (fs i₁ ⟨x₁.val % v, Nat.mod_lt _ hv⟩)
      (fs i₁ ⟨y₁.val % v, Nat.mod_lt _ hv⟩) ∈ S i₁ := by
    have hs := (Finset.mem_filter.mp (hmem i₁)).2.2.2
    rw [← hs]; exact edgeColor_mem_edgeColorSet c F (fs i₁) h1.2
  have hS2 : c.color (fs i₂ ⟨x₂.val % v, Nat.mod_lt _ hv⟩)
      (fs i₂ ⟨y₂.val % v, Nat.mod_lt _ hv⟩) ∈ S i₂ := by
    have hs := (Finset.mem_filter.mp (hmem i₂)).2.2.2
    rw [← hs]; exact edgeColor_mem_edgeColorSet c F (fs i₂) h2.2
  have hi : i₁ = i₂ := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj i₁ i₂ hne) hS1 (hcol_eq ▸ hS2)
  have hrain1 := (Finset.mem_filter.mp (hmem i₁)).2.2.1
  have hcol_eq' : c.color (fs i₁ ⟨x₁.val % v, Nat.mod_lt _ hv⟩)
      (fs i₁ ⟨y₁.val % v, Nat.mod_lt _ hv⟩) =
      c.color (fs i₁ ⟨x₂.val % v, Nat.mod_lt _ hv⟩)
      (fs i₁ ⟨y₂.val % v, Nat.mod_lt _ hv⟩) := by
    rwa [← hi] at hcol_eq
  have hsym := hrain1 _ _ _ _ h1.2 h2.2 hcol_eq'
  have hdi : x₁.val / v = x₂.val / v := congrArg Fin.val hi
  have hdy1 : y₁.val / v = x₁.val / v := h1.1.symm
  have hdy2 : y₂.val / v = x₂.val / v := h2.1.symm
  rw [Sym2.eq_iff] at hsym ⊢
  rcases hsym with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    have hma := congrArg Fin.val ha; have hmb := congrArg Fin.val hb; dsimp at hma hmb
    exact ⟨Fin.ext (by rw [← Nat.div_add_mod x₁.val v, ← Nat.div_add_mod x₂.val v, hdi, hma]),
           Fin.ext (by rw [← Nat.div_add_mod y₁.val v, ← Nat.div_add_mod y₂.val v, hdy1, hdy2, hdi, hmb])⟩
  · right
    have hma := congrArg Fin.val ha; have hmb := congrArg Fin.val hb; dsimp at hma hmb
    exact ⟨Fin.ext (by rw [← Nat.div_add_mod x₁.val v, ← Nat.div_add_mod y₂.val v, hdy2, hdi, hma]),
           Fin.ext (by rw [← Nat.div_add_mod y₁.val v, ← Nat.div_add_mod x₂.val v, hdy1, hdi, hmb])⟩

/-- **Lemma 2 (Maximal Heavy-Set Deletion):**
If `c` avoids `r F` (`r ≥ 1`), deleting a maximal pairwise-disjoint family of heavy `e`-color sets
yields `Y ⊆ Fin m` of size `≥ m - (r - 1) * e` with at most `C(|Y|, e) * r * v² * n^(v-1)`
rainbow embeddings of `F`. -/
theorem exists_colorSubset_no_heavy_of_no_disjointCopies {n m t v r : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (hv : 1 ≤ v) (hr : 1 ≤ r) (hno : ¬ HasRainbow c (graphDisjointCopies r F)) :
    ∃ Y : Finset (Fin m),
      m - (r - 1) * F.edgeFinset.card ≤ Y.card ∧
      (rainbowEmbsInY c F Y).card ≤ Y.card.choose F.edgeFinset.card * (r * v * v * n ^ (v - 1)) := by
  let e := F.edgeFinset.card
  let L := r * v * v * n ^ (v - 1)
  let heavy (S : Finset (Fin m)) : Prop := S.card = e ∧ L + 1 ≤ (rainbowEmbsWithColors c F S).card
  let valid (j : ℕ) : Prop :=
    ∃ S : Fin j → Finset (Fin m),
      (∀ i : Fin j, heavy (S i)) ∧
      (∀ i₁ i₂ : Fin j, i₁ ≠ i₂ → Disjoint (S i₁) (S i₂))
  have h0 : valid 0 := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hnot_r : ¬ valid r := by
    rintro ⟨S, hh, hdisj⟩
    exact hno (hasRainbow_disjointCopies_of_heavy_matching c F hv S hdisj (fun i => (hh i).2))
  have hmax : ∃ j : ℕ, j ≤ r - 1 ∧ valid j ∧ ¬ valid (j + 1) := by
    have haux : ∀ k : ℕ, (∀ j, k < j → ¬ valid j) → valid k ∨ ∃ j < k, valid j ∧ ¬ valid (j + 1) := by
      intro k
      induction k with
      | zero => intro _; left; exact h0
      | succ k ih =>
        intro hgt
        by_cases hk : valid (k + 1)
        · left; exact hk
        · have hgt' : ∀ j, k < j → ¬ valid j := fun j hj => by
            by_cases hjeq : j = k + 1
            · subst hjeq; exact hk
            · exact hgt j (by omega)
          rcases ih hgt' with hvk | hex
          · right; exact ⟨k, Nat.lt_succ_self k, hvk, hk⟩
          · right; exact ⟨hex.choose, by omega, hex.choose_spec.2.1, hex.choose_spec.2.2⟩
    have hall_gt : ∀ j, r - 1 < j → ¬ valid j := fun j hj ⟨S, hh, hdisj⟩ =>
      hnot_r ⟨fun i => S ⟨i.val, by omega⟩,
        fun i => hh ⟨i.val, by omega⟩,
        fun i₁ i₂ hne => hdisj _ _ (fun h => hne (Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)))⟩
    rcases haux (r - 1) hall_gt with hv_last | ⟨j, hj, hvj, hnj⟩
    · exact ⟨r - 1, le_rfl, hv_last, by rw [show r - 1 + 1 = r by omega]; exact hnot_r⟩
    · exact ⟨j, by omega, hvj, hnj⟩
  rcases hmax with ⟨j, hj_le, ⟨S, hh, hdisj⟩, hno_succ⟩
  let X : Finset (Fin m) := Finset.univ.biUnion S
  have hX_card : X.card ≤ (r - 1) * e := by
    calc X.card ≤ ∑ i : Fin j, (S i).card := Finset.card_biUnion_le
      _ = ∑ _i : Fin j, e := Finset.sum_congr rfl fun i _ => (hh i).1
      _ = j * e := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (r - 1) * e := Nat.mul_le_mul_right e hj_le
  let Y : Finset (Fin m) := Finset.univ \ X
  have hY_card : m - (r - 1) * e ≤ Y.card := by
    have : Y.card = m - X.card := by
      rw [show Y = Finset.univ \ X from rfl, Finset.card_sdiff,
          Finset.inter_eq_left.mpr (Finset.subset_univ X), Finset.card_univ, Fintype.card_fin]
    omega
  refine ⟨Y, hY_card, ?_⟩
  have hsub : rainbowEmbsInY c F Y ⊆
      (Y.powersetCard e).biUnion (fun T => rainbowEmbsWithColors c F T) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, hrain, hcolY⟩
    refine Finset.mem_biUnion.mpr ⟨edgeColorSet c F f, ?_, ?_⟩
    · exact Finset.mem_powersetCard.mpr ⟨hcolY, card_edgeColorSet_of_rainbow c F f hrain⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hrain, rfl⟩
  have hno_heavy_Y : ∀ T ∈ Y.powersetCard e, (rainbowEmbsWithColors c F T).card ≤ L := by
    intro T hT
    by_contra hgt; push Not at hgt
    have hTsub : T ⊆ Y := (Finset.mem_powersetCard.mp hT).1
    have hTcard : T.card = e := (Finset.mem_powersetCard.mp hT).2
    let S' : Fin (j + 1) → Finset (Fin m) := fun i =>
      if h : i.val < j then S ⟨i.val, h⟩ else T
    apply hno_succ
    refine ⟨S', ?_, ?_⟩
    · intro i
      by_cases h : i.val < j
      · simp only [S', dif_pos h]; exact hh ⟨i.val, h⟩
      · simp only [S', dif_neg h]; exact ⟨hTcard, hgt⟩
    · intro i₁ i₂ hne
      by_cases h1 : i₁.val < j <;> by_cases h2 : i₂.val < j
      · simp only [S', dif_pos h1, dif_pos h2]
        exact hdisj _ _ (fun h => hne (Fin.ext (by simp only [Fin.mk.injEq] at h; exact h)))
      · simp only [S', dif_pos h1, dif_neg h2]
        rw [Finset.disjoint_left]; intro col hcol1 hcolT
        exact (Finset.mem_sdiff.mp (hTsub hcolT)).2
          (Finset.mem_biUnion.mpr ⟨⟨i₁.val, h1⟩, Finset.mem_univ _, hcol1⟩)
      · simp only [S', dif_neg h1, dif_pos h2]
        rw [Finset.disjoint_left]; intro col hcolT hcol2
        exact (Finset.mem_sdiff.mp (hTsub hcolT)).2
          (Finset.mem_biUnion.mpr ⟨⟨i₂.val, h2⟩, Finset.mem_univ _, hcol2⟩)
      · exact (hne (Fin.ext (by omega))).elim
  calc (rainbowEmbsInY c F Y).card
      ≤ ∑ T ∈ Y.powersetCard e, (rainbowEmbsWithColors c F T).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _T ∈ Y.powersetCard e, L := Finset.sum_le_sum hno_heavy_Y
    _ = Y.card.choose e * L := by simp [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

/-! ### 3. Regular Subgraph `G_Y` & Universal Non-Rainbow Collision Bound -/

/-- The subgraph of `K_n` formed by edges whose color lies in `Y`. -/
def colorSubgraph {n m t : ℕ} (c : BalancedColoring n m t) (Y : Finset (Fin m)) :
    SimpleGraph (Fin n) where
  Adj u w := u ≠ w ∧ c.color u w ∈ Y
  symm := ⟨fun u w ⟨hne, hc⟩ => ⟨hne.symm, by rw [c.symm]; exact hc⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelColorSubgraph {n m t : ℕ} (c : BalancedColoring n m t)
    (Y : Finset (Fin m)) : DecidableRel (colorSubgraph c Y).Adj :=
  fun u w => inferInstanceAs (Decidable (u ≠ w ∧ c.color u w ∈ Y))

/-- `colorSubgraph c Y` is exactly `(Y.card * t)`-regular. -/
lemma card_neighborFinset_colorSubgraph {n m t : ℕ} (c : BalancedColoring n m t)
    (Y : Finset (Fin m)) (u : Fin n) :
    ((colorSubgraph c Y).neighborFinset u).card = Y.card * t := by
  have heq : (colorSubgraph c Y).neighborFinset u =
      Y.biUnion (fun col => c.colorNeighbors u col) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset]
    simp only [colorSubgraph, mem_biUnion, BalancedColoring.mem_colorNeighbors]
    constructor
    · rintro ⟨hne, hmem⟩; exact ⟨c.color u w, hmem, hne.symm, rfl⟩
    · rintro ⟨col, hmem, hne, hc⟩; exact ⟨hne.symm, hc ▸ hmem⟩
  have hdisj : (Y : Set (Fin m)).PairwiseDisjoint (fun col => c.colorNeighbors u col) := by
    intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro w h1 h2
    exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
      (BalancedColoring.mem_colorNeighbors.mp h2).2)
  rw [heq, Finset.card_biUnion hdisj]
  simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]

/-- The set of graph homomorphisms `f : Fin v → Fin n` from `F` into `G`. -/
def graphHoms {v n : ℕ} (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Finset (Fin v → Fin n) :=
  Finset.univ.filter fun f => ∀ u w : Fin v, F.Adj u w → G.Adj (f u) (f w)

/-- **Lemma 3:** At most `C(v, 2) * n^(v-1)` maps `Fin v → Fin n` fail to be injective. -/
lemma card_nonInjective_le {v n : ℕ} (_hv : 1 ≤ v) :
    (Finset.univ.filter fun f : Fin v → Fin n => ¬ Function.Injective f).card ≤
      v.choose 2 * n ^ (v - 1) := by
  let P := (Finset.univ : Finset (Fin v)).powersetCard 2
  have hsub : (Finset.univ.filter fun f : Fin v → Fin n => ¬ Function.Injective f) ⊆
      P.biUnion (fun S => Finset.univ.filter fun f : Fin v → Fin n =>
        ∃ a b : Fin v, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ f a = f b) := by
    intro f hf
    have hni := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hni; push Not at hni
    rcases hni with ⟨a, b, hab, hne⟩
    refine Finset.mem_biUnion.mpr ⟨{a, b},
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, by simp, by simp, hne, hab⟩⟩
  have hpair_le : ∀ S ∈ P,
      (Finset.univ.filter fun f : Fin v → Fin n =>
        ∃ a b : Fin v, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ f a = f b).card ≤ n ^ (v - 1) := by
    intro S hS
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
    have heq_set : (Finset.univ.filter fun f : Fin v → Fin n =>
        ∃ x y : Fin v, x ∈ ({a, b} : Finset (Fin v)) ∧ y ∈ ({a, b} : Finset (Fin v)) ∧
          x ≠ y ∧ f x = f y) =
        Finset.univ.filter (fun f : Fin v → Fin n => f a = f b) := by
      ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
      constructor
      · rintro ⟨x, y, hx, hy, hxy, hfe⟩
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact (hxy rfl).elim
        · exact hfe
        · exact hfe.symm
        · exact (hxy rfl).elim
      · intro hfe; exact ⟨a, b, Or.inl rfl, Or.inr rfl, hab, hfe⟩
    rw [heq_set]
    let e : {f : Fin v → Fin n // f a = f b} ≃ ({w : Fin v // w ≠ a} → Fin n) := {
      toFun := fun f w => f.1 w.1
      invFun := fun g => ⟨fun w => if h : w = a then g ⟨b, hab.symm⟩ else g ⟨w, h⟩, by simp [hab.symm]⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext; funext w
        by_cases h : w = a
        · subst h; simp [hf]
        · simp [h]
      right_inv := fun g => by funext ⟨w, hw⟩; simp [hw]
    }
    have hcard_eq : (Finset.univ.filter fun f : Fin v → Fin n => f a = f b).card =
        Fintype.card {f : Fin v → Fin n // f a = f b} := by rw [Fintype.card_subtype]
    rw [hcard_eq, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  calc (Finset.univ.filter fun f : Fin v → Fin n => ¬ Function.Injective f).card
      ≤ ∑ S ∈ P, (Finset.univ.filter fun f : Fin v → Fin n =>
          ∃ a b : Fin v, a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ f a = f b).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _S ∈ P, n ^ (v - 1) := Finset.sum_le_sum hpair_le
    _ = v.choose 2 * n ^ (v - 1) := by simp [P, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

private lemma card_pair_collision_le {n m t v : ℕ} (c : BalancedColoring n m t)
    (Y : Finset (Fin m)) (_hv : 2 ≤ v)
    {a b p q : Fin v} (hab : a ≠ b) (hpq : p ≠ q) (hne_edge : s(a, b) ≠ s(p, q)) :
    (Finset.univ.filter fun f : Fin v → Fin n =>
      Function.Injective f ∧ c.color (f a) (f b) ∈ Y ∧ c.color (f a) (f b) = c.color (f p) (f q)).card ≤
      Y.card * t ^ 2 * n ^ (v - 2) := by
  have hex_free : ∃ (x₀ x₁ y₀ y₁ : Fin v),
      s(x₀, x₁) = s(a, b) ∧ s(y₀, y₁) = s(p, q) ∧ y₁ ≠ x₀ ∧ y₁ ≠ x₁ ∧ y₁ ≠ y₀ := by
    by_cases hpa : p = a
    · exact ⟨a, b, a, q, rfl, by rw [hpa], by rw [← hpa]; exact hpq.symm,
        fun h => hne_edge (by rw [hpa, h]), by rw [← hpa]; exact hpq.symm⟩
    · by_cases hpb : p = b
      · exact ⟨a, b, b, q, rfl, by rw [hpb], fun h => hne_edge (by rw [hpb, h, Sym2.eq_swap]),
          by rw [← hpb]; exact hpq.symm, by rw [← hpb]; exact hpq.symm⟩
      · by_cases hqa : q = a
        · exact ⟨a, b, a, p, rfl, by rw [hqa, Sym2.eq_swap], hpa, hpb, by rw [← hqa]; exact hpq⟩
        · by_cases hqb : q = b
          · exact ⟨a, b, b, p, rfl, by rw [hqb, Sym2.eq_swap], hpa, hpb, by rw [← hqb]; exact hpq⟩
          · exact ⟨a, b, p, q, rfl, rfl, hqa, hqb, hpq.symm⟩
  rcases hex_free with ⟨x₀, x₁, y₀, y₁, hs1, hs2, hy1_x0, hy1_x1, hy1_y0⟩
  have hcol_eq : ∀ f : Fin v → Fin n,
      c.color (f a) (f b) = c.color (f x₀) (f x₁) ∧
      c.color (f p) (f q) = c.color (f y₀) (f y₁) := fun f => by
    constructor
    · rcases Sym2.eq_iff.mp hs1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, c.symm]
    · rcases Sym2.eq_iff.mp hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, c.symm]
  have hx01 : x₀ ≠ x₁ := by
    intro h; rw [h] at hs1; rcases Sym2.eq_iff.mp hs1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hab (h1.symm.trans h2)
    · exact hab (h2.symm.trans h1)
  have hrest_card : Fintype.card {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} = v - 2 := by
    let S : Finset (Fin v) := {x₁, y₁}
    have heq : Fintype.card {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} = (Finset.univ \ S).card := by
      rw [Fintype.card_subtype]; congr 1; ext w; simp [S, not_or]
    rw [heq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, Finset.card_pair hy1_x1.symm]
  let Bad := Finset.univ.filter fun f : Fin v → Fin n =>
    Function.Injective f ∧ c.color (f a) (f b) ∈ Y ∧ c.color (f a) (f b) = c.color (f p) (f q)
  have hcov : Bad.card ≤ ∑ g : {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} → Fin n,
      (Bad.filter fun f => ∀ w, f w.1 = g w).card := by
    have hpart : Bad = Finset.univ.biUnion fun g : {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} → Fin n =>
        Bad.filter fun f => ∀ w, f w.1 = g w := by
      ext f; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun hf => ⟨fun w => f w.1, hf, fun _ => rfl⟩, fun ⟨_, hf, _⟩ => hf⟩
    calc Bad.card = (Finset.univ.biUnion fun g : {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} → Fin n =>
            Bad.filter fun f => ∀ w, f w.1 = g w).card := by rw [← hpart]
      _ ≤ _ := Finset.card_biUnion_le
  have hfib_le : ∀ g : {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} → Fin n,
      (Bad.filter fun f => ∀ w, f w.1 = g w).card ≤ Y.card * t ^ 2 := by
    intro g
    let g_x0 := g ⟨x₀, hx01, hy1_x0.symm⟩
    have hinj : Set.InjOn (fun f : Fin v → Fin n => (f x₁, f y₁))
        (Bad.filter fun f => ∀ w, f w.1 = g w : Set (Fin v → Fin n)) := by
      intro f1 hf1 f2 hf2 heq
      have hfg1 := (Finset.mem_filter.mp hf1).2
      have hfg2 := (Finset.mem_filter.mp hf2).2
      funext w
      by_cases h1 : w = x₁
      · subst h1; exact congrArg Prod.fst heq
      · by_cases h2 : w = y₁
        · subst h2; exact congrArg Prod.snd heq
        · exact (hfg1 ⟨w, h1, h2⟩).trans (hfg2 ⟨w, h1, h2⟩).symm
    by_cases hy0x1 : y₀ = x₁
    · let T : Finset (Fin n × Fin n) :=
        Y.biUnion fun col => (c.colorNeighbors g_x0 col).biUnion fun u1 =>
          (c.colorNeighbors u1 col).image fun z1 => (u1, z1)
      have hT_card : T.card ≤ Y.card * t ^ 2 := by
        calc T.card ≤ ∑ col ∈ Y, ∑ u1 ∈ c.colorNeighbors g_x0 col,
                ((c.colorNeighbors u1 col).image fun z1 => (u1, z1)).card :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
          _ ≤ ∑ col ∈ Y, ∑ u1 ∈ c.colorNeighbors g_x0 col, (c.colorNeighbors u1 col).card :=
              Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ = Y.card * t ^ 2 := by
              simp only [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
      have hmaps : (Bad.filter fun f => ∀ w, f w.1 = g w).image (fun f => (f x₁, f y₁)) ⊆ T := by
        intro ⟨u1, z1⟩ hp
        rcases Finset.mem_image.mp hp with ⟨f, hf, heq_p⟩
        have ⟨hf_bad, hfg⟩ := Finset.mem_filter.mp hf
        have ⟨hinjf, hmemY, hceq⟩ := (Finset.mem_filter.mp hf_bad).2
        have ⟨hce1, hce2⟩ := hcol_eq f
        rw [hce1] at hmemY hceq; rw [hce2, hy0x1] at hceq
        have fx0_eq : f x₀ = g_x0 := hfg ⟨x₀, hx01, hy1_x0.symm⟩
        have fu1 : f x₁ = u1 := congrArg Prod.fst heq_p
        have hz1 : f y₁ = z1 := congrArg Prod.snd heq_p
        exact Finset.mem_biUnion.mpr ⟨c.color (f x₀) (f x₁), hmemY,
          Finset.mem_biUnion.mpr ⟨u1,
            BalancedColoring.mem_colorNeighbors.mpr ⟨by rw [← fu1, ← fx0_eq]; exact hinjf.ne hx01.symm,
              by rw [← fx0_eq, ← fu1]⟩,
            Finset.mem_image.mpr ⟨z1,
              BalancedColoring.mem_colorNeighbors.mpr ⟨by rw [← hz1, ← fu1]; exact hinjf.ne (hy0x1 ▸ hy1_y0),
                by rw [← fu1, ← hz1]; exact hceq.symm⟩, rfl⟩⟩⟩
      calc _ = ((Bad.filter fun f => ∀ w, f w.1 = g w).image (fun f => (f x₁, f y₁))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ T.card := Finset.card_le_card hmaps
        _ ≤ Y.card * t ^ 2 := hT_card
    · let g_y0 := g ⟨y₀, hy0x1, hy1_y0.symm⟩
      let T : Finset (Fin n × Fin n) :=
        Y.biUnion fun col => (c.colorNeighbors g_x0 col) ×ˢ (c.colorNeighbors g_y0 col)
      have hT_card : T.card ≤ Y.card * t ^ 2 := by
        calc T.card ≤ ∑ col ∈ Y, ((c.colorNeighbors g_x0 col) ×ˢ (c.colorNeighbors g_y0 col)).card :=
              Finset.card_biUnion_le
          _ = Y.card * t ^ 2 := by
              simp only [Finset.card_product, c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
      have hmaps : (Bad.filter fun f => ∀ w, f w.1 = g w).image (fun f => (f x₁, f y₁)) ⊆ T := by
        intro ⟨u1, z1⟩ hp
        rcases Finset.mem_image.mp hp with ⟨f, hf, heq_p⟩
        have ⟨hf_bad, hfg⟩ := Finset.mem_filter.mp hf
        have ⟨hinjf, hmemY, hceq⟩ := (Finset.mem_filter.mp hf_bad).2
        have ⟨hce1, hce2⟩ := hcol_eq f
        rw [hce1] at hmemY hceq; rw [hce2] at hceq
        have fx0_eq : f x₀ = g_x0 := hfg ⟨x₀, hx01, hy1_x0.symm⟩
        have fy0_eq : f y₀ = g_y0 := hfg ⟨y₀, hy0x1, hy1_y0.symm⟩
        have fu1 : f x₁ = u1 := congrArg Prod.fst heq_p
        have hz1 : f y₁ = z1 := congrArg Prod.snd heq_p
        exact Finset.mem_biUnion.mpr ⟨c.color (f x₀) (f x₁), hmemY,
          Finset.mem_product.mpr
            ⟨BalancedColoring.mem_colorNeighbors.mpr ⟨by rw [← fu1, ← fx0_eq]; exact hinjf.ne hx01.symm,
                by rw [← fx0_eq, ← fu1]⟩,
             BalancedColoring.mem_colorNeighbors.mpr ⟨by rw [← hz1, ← fy0_eq]; exact hinjf.ne hy1_y0,
                by rw [← fy0_eq, ← hz1]; exact hceq.symm⟩⟩⟩
      calc _ = ((Bad.filter fun f => ∀ w, f w.1 = g w).image (fun f => (f x₁, f y₁))).card :=
              (Finset.card_image_of_injOn hinj).symm
        _ ≤ T.card := Finset.card_le_card hmaps
        _ ≤ Y.card * t ^ 2 := hT_card
  calc Bad.card ≤ ∑ _g : {w : Fin v // w ≠ x₁ ∧ w ≠ y₁} → Fin n, Y.card * t ^ 2 :=
          hcov.trans (Finset.sum_le_sum fun g _ => hfib_le g)
    _ = n ^ (v - 2) * (Y.card * t ^ 2) := by
          simp [Finset.sum_const, smul_eq_mul, Fintype.card_fin, hrest_card]
    _ = Y.card * t ^ 2 * n ^ (v - 2) := by ring

/-- **Lemma 4 (Universal Non-Rainbow Collision Bound):**
At most `C(e, 2) * |Y| * t^2 * n^(v-2)` injective homomorphisms `F → G_Y` fail to be rainbow. -/
lemma card_nonRainbow_inj_in_Y_le {n m t v : ℕ} (c : BalancedColoring n m t)
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (Y : Finset (Fin m)) (hv : 2 ≤ v) :
    ((graphHoms F (colorSubgraph c Y)).filter fun f =>
      Function.Injective f ∧ ¬ (∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
        c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂))).card ≤
      F.edgeFinset.card.choose 2 * (Y.card * t ^ 2 * n ^ (v - 2)) := by
  let EP := F.edgeFinset.powersetCard 2
  have hsub : ((graphHoms F (colorSubgraph c Y)).filter fun f =>
      Function.Injective f ∧ ¬ (∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
        c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂))) ⊆
      EP.biUnion (fun P => Finset.univ.filter fun f : Fin v → Fin n =>
        Function.Injective f ∧
        ∃ e₁ ∈ P, ∃ e₂ ∈ P, e₁ ≠ e₂ ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) ∈ Y ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f)) := by
    intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hhom, hinj, hnr⟩
    push Not at hnr
    rcases hnr with ⟨u₁, v₁, u₂, v₂, h1, h2, hceq, hne⟩
    have hmY : c.color (f u₁) (f v₁) ∈ Y := ((Finset.mem_filter.mp hhom).2 u₁ v₁ h1).2
    refine Finset.mem_biUnion.mpr ⟨{s(u₁, v₁), s(u₂, v₂)}, ?_, ?_⟩
    · refine Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩
      intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (SimpleGraph.mem_edgeFinset).mpr h1
      · exact (SimpleGraph.mem_edgeFinset).mpr h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj,
        s(u₁, v₁), by simp, s(u₂, v₂), by simp, hne, hmY, hceq⟩
  have hP_le : ∀ P ∈ EP,
      (Finset.univ.filter fun f : Fin v → Fin n =>
        Function.Injective f ∧
        ∃ e₁ ∈ P, ∃ e₂ ∈ P, e₁ ≠ e₂ ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) ∈ Y ∧
          Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f)).card ≤
      Y.card * t ^ 2 * n ^ (v - 2) := by
    intro P hP
    have hPsub : P ⊆ F.edgeFinset := (Finset.mem_powersetCard.mp hP).1
    rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2 with ⟨e₁, e₂, he12, rfl⟩
    have ha1 : F.Adj e₁.out.1 e₁.out.2 := by
      have : e₁ ∈ F.edgeSet := (SimpleGraph.mem_edgeFinset).mp (hPsub (by simp))
      rwa [← Quot.out_eq e₁] at this
    have ha2 : F.Adj e₂.out.1 e₂.out.2 := by
      have : e₂ ∈ F.edgeSet := (SimpleGraph.mem_edgeFinset).mp (hPsub (by simp))
      rwa [← Quot.out_eq e₂] at this
    have hne_s : s(e₁.out.1, e₁.out.2) ≠ s(e₂.out.1, e₂.out.2) := by
      have h1 : s(e₁.out.1, e₁.out.2) = e₁ := Quot.out_eq e₁
      have h2 : s(e₂.out.1, e₂.out.2) = e₂ := Quot.out_eq e₂
      rwa [h1, h2]
    have hsub_pair : (Finset.univ.filter fun f : Fin v → Fin n =>
        Function.Injective f ∧
        ∃ x ∈ ({e₁, e₂} : Finset (Sym2 (Fin v))), ∃ y ∈ ({e₁, e₂} : Finset (Sym2 (Fin v))),
          x ≠ y ∧ Sym2.lift ⟨c.color, c.symm⟩ (x.map f) ∈ Y ∧
          Sym2.lift ⟨c.color, c.symm⟩ (x.map f) = Sym2.lift ⟨c.color, c.symm⟩ (y.map f)) ⊆
        Finset.univ.filter fun f : Fin v → Fin n =>
          Function.Injective f ∧ c.color (f e₁.out.1) (f e₁.out.2) ∈ Y ∧
          c.color (f e₁.out.1) (f e₁.out.2) = c.color (f e₂.out.1) (f e₂.out.2) := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨hinj, x, hx, y, hy, hxy, hxm, heq⟩
      simp only [mem_insert, mem_singleton] at hx hy
      have ho1 : Sym2.lift ⟨c.color, c.symm⟩ (e₁.map f) = c.color (f e₁.out.1) (f e₁.out.2) := by
        have hm1 : e₁.map f = s(f e₁.out.1, f e₁.out.2) := by
          conv_lhs => rw [← Quot.out_eq e₁]
          rfl
        rw [hm1]; rfl
      have ho2 : Sym2.lift ⟨c.color, c.symm⟩ (e₂.map f) = c.color (f e₂.out.1) (f e₂.out.2) := by
        have hm2 : e₂.map f = s(f e₂.out.1, f e₂.out.2) := by
          conv_lhs => rw [← Quot.out_eq e₂]
          rfl
        rw [hm2]; rfl
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, ?_, ?_⟩
      · rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · rw [hx, ho1] at hxm; exact hxm
        · rw [hx] at heq hxm; rw [hy] at heq; rw [heq, ho1] at hxm; exact hxm
        · exact (hxy (hx.trans hy.symm)).elim
      · rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact (hxy (hx.trans hy.symm)).elim
        · rw [hx, hy, ho1, ho2] at heq; exact heq
        · rw [hx, hy, ho1, ho2] at heq; exact heq.symm
        · exact (hxy (hx.trans hy.symm)).elim
    exact (Finset.card_le_card hsub_pair).trans
      (card_pair_collision_le c Y hv (F.ne_of_adj ha1) (F.ne_of_adj ha2) hne_s)
  calc _ ≤ ∑ P ∈ EP, _ := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ EP, (Y.card * t ^ 2 * n ^ (v - 2)) := Finset.sum_le_sum hP_le
    _ = F.edgeFinset.card.choose 2 * (Y.card * t ^ 2 * n ^ (v - 2)) := by
          simp [EP, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

/-- **Master Reduction Lemma (`hasRainbow_disjointCopies_of_hom_lb`):** -/
theorem hasRainbow_disjointCopies_of_hom_lb {n m t v r : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (hv : 2 ≤ v) (hr : 1 ≤ r)
    (hhom : ∀ Y : Finset (Fin m), m - (r - 1) * F.edgeFinset.card ≤ Y.card →
      v.choose 2 * n ^ (v - 1) +
        F.edgeFinset.card.choose 2 * (Y.card * t ^ 2 * n ^ (v - 2)) +
        Y.card.choose F.edgeFinset.card * (r * v * v * n ^ (v - 1)) <
      (graphHoms F (colorSubgraph c Y)).card) :
    HasRainbow c (graphDisjointCopies r F) := by
  by_contra hno
  rcases exists_colorSubset_no_heavy_of_no_disjointCopies c F (by omega) hr hno with ⟨Y, hYcard, hYrain⟩
  have hsplit : graphHoms F (colorSubgraph c Y) ⊆
      (Finset.univ.filter fun f : Fin v → Fin n => ¬ Function.Injective f) ∪
      ((graphHoms F (colorSubgraph c Y)).filter fun f =>
        Function.Injective f ∧ ¬ (∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
          c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂))) ∪
      rainbowEmbsInY c F Y := by
    intro f hf
    by_cases hinj : Function.Injective f
    · by_cases hrain : ∀ u₁ v₁ u₂ v₂ : Fin v, F.Adj u₁ v₁ → F.Adj u₂ v₂ →
          c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, hrain, ?_⟩)
        intro col hcol
        rcases Finset.mem_image.mp hcol with ⟨e, he, rfl⟩
        have hadj : F.Adj e.out.1 e.out.2 := by
          have : e ∈ F.edgeSet := (SimpleGraph.mem_edgeFinset).mp he
          rwa [← Quot.out_eq e] at this
        rw [← Quot.out_eq e]
        exact ((Finset.mem_filter.mp hf).2 e.out.1 e.out.2 hadj).2
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hf, hinj, hrain⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩))
  have hle1 := card_nonInjective_le (v := v) (n := n) (by omega)
  have hle2 := card_nonRainbow_inj_in_Y_le c F Y hv
  have htot := (Finset.card_le_card hsplit).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hgt := hhom Y hYcard
  omega

/-! ### 4. Elementary Homomorphism Lower Bounds (Zero Eigenvalues, Zero Regularity) -/

/-- **Lemma 5 (2-Line Jensen for `K_{a, b}`):**
In ANY `d`-regular graph `G` on `n` vertices, `((d : ℝ) / n) ^ (a * b) ≤ hom(K_{a,b}, G) / n^{a+b}`. -/
theorem card_hom_Kab_regular_ge {n d a b : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (n : ℝ) ^ (a + b) * ((d : ℝ) / n) ^ (a * b) ≤ ((graphHoms (graphKab a b) G).card : ℝ) := by
  by_cases hn : n = 0
  · subst hn; simp [zero_pow (show a + b ≠ 0 by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn)
  let cn (x : Fin a → Fin n) : Finset (Fin n) :=
    Finset.univ.filter fun w : Fin n => ∀ i : Fin a, G.Adj (x i) w
  have hhom_eq : (graphHoms (graphKab a b) G).card = ∑ x : Fin a → Fin n, (cn x).card ^ b := by
    let e : (Fin (a + b) → Fin n) ≃ (Fin a → Fin n) × (Fin b → Fin n) := {
      toFun := fun f => (fun i => f ⟨i.val, by omega⟩, fun j => f ⟨a + j.val, by omega⟩)
      invFun := fun ⟨x, y⟩ k => if h : k.val < a then x ⟨k.val, h⟩ else y ⟨k.val - a, by omega⟩
      left_inv := fun f => by
        funext k; by_cases h : k.val < a
        · simp [h]
        · simp [h, show a + (k.val - a) = k.val by omega]
      right_inv := fun ⟨x, y⟩ => by
        apply Prod.ext <;> funext i
        · simp [i.isLt]
        · simp [show ¬ (a + i.val < a) by omega]
    }
    have hmap : (graphHoms (graphKab a b) G).card =
        (Finset.univ.filter fun p : (Fin a → Fin n) × (Fin b → Fin n) =>
          ∀ (i : Fin a) (j : Fin b), G.Adj (p.1 i) (p.2 j)).card := by
      refine Finset.card_bij (fun f _ => e f)
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j =>
          (Finset.mem_filter.mp hf).2 ⟨i.val, by omega⟩ ⟨a + j.val, by omega⟩
            (by change (i.val < a) ≠ (a + j.val < a); simp [i.isLt])⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun ⟨x, y⟩ hp => ⟨e.symm (x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w huw => by
          change (u.val < a) ≠ (w.val < a) at huw
          by_cases hu : u.val < a
          · have hw : ¬ w.val < a := fun h => huw (propext ⟨fun _ => h, fun _ => hu⟩)
            dsimp [e]; simp only [dif_pos hu, dif_neg hw]
            exact (Finset.mem_filter.mp hp).2 ⟨u.val, hu⟩ ⟨w.val - a, by omega⟩
          · have hw : w.val < a := by
              by_contra hwn; exact huw (propext ⟨fun h => absurd h hu, fun h => absurd h hwn⟩)
            dsimp [e]; simp only [dif_neg hu, dif_pos hw]
            exact G.symm.symm _ _ ((Finset.mem_filter.mp hp).2 ⟨w.val, hw⟩ ⟨u.val - a, by omega⟩)⟩,
          e.apply_symm_apply (x, y)⟩)
    rw [hmap, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    have hbij : (Finset.univ.filter fun y : Fin b → Fin n =>
        ∀ (i : Fin a) (j : Fin b), G.Adj (x i) (y j)).card =
        Fintype.card (Fin b → {w : Fin n // w ∈ cn x}) := by
      have heq := Fintype.card_congr
        (α := {y : Fin b → Fin n // ∀ (i : Fin a) (j : Fin b), G.Adj (x i) (y j)})
        (β := Fin b → {w : Fin n // w ∈ cn x}) {
        toFun := fun y j => ⟨y.1 j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => y.2 i j⟩⟩
        invFun := fun g => ⟨fun j => (g j).1, fun i j => (Finset.mem_filter.mp (g j).2).2 i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
      }
      rwa [Fintype.card_subtype] at heq
    rw [hbij, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  have hsum_cn : ∑ x : Fin a → Fin n, (cn x).card = n * d ^ a := by
    simp_rw [cn, Finset.card_filter]
    rw [Finset.sum_comm]
    have hper_w : ∀ w : Fin n,
        (∑ x : Fin a → Fin n, if ∀ i : Fin a, G.Adj (x i) w then 1 else 0) = d ^ a := by
      intro w
      rw [← Finset.card_filter]
      have hcard_eq : (Finset.univ.filter fun x : Fin a → Fin n =>
          ∀ i : Fin a, G.Adj (x i) w).card =
          Fintype.card (Fin a → {u : Fin n // u ∈ G.neighborFinset w}) := by
        have h1 := Fintype.card_congr (α := {x : Fin a → Fin n // ∀ i, G.Adj (x i) w})
          (β := Fin a → {u : Fin n // u ∈ G.neighborFinset w}) {
          toFun := fun x i => ⟨x.1 i, (SimpleGraph.mem_neighborFinset _ _ _).mpr (G.symm.symm _ _ (x.2 i))⟩
          invFun := fun g => ⟨fun i => (g i).1, fun i => G.symm.symm _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp (g i).2)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        rwa [Fintype.card_subtype] at h1
      rw [hcard_eq, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hreg w]
    simp [hper_w]
  rw [hhom_eq]
  have hjen := pow_sum_le_card_mul_sum_pow
    (s := (Finset.univ : Finset (Fin a → Fin n)))
    (f := fun x => ((cn x).card : ℝ))
    (fun _ _ => Nat.cast_nonneg _) (b - 1)
  have hcard_univ : ((Finset.univ : Finset (Fin a → Fin n)).card : ℝ) = (n : ℝ) ^ a := by
    simp
  have hsum_r : ∑ x : Fin a → Fin n, ((cn x).card : ℝ) = (n : ℝ) * (d : ℝ) ^ a := by
    exact_mod_cast hsum_cn
  have hsum_pow_r : ∑ x : Fin a → Fin n, ((cn x).card : ℝ) ^ b =
      ((∑ x : Fin a → Fin n, (cn x).card ^ b : ℕ) : ℝ) := by
    push_cast; rfl
  rw [show b - 1 + 1 = b by omega, hcard_univ, hsum_r, hsum_pow_r, ← pow_mul] at hjen
  have hdiv : ((n : ℝ) * (d : ℝ) ^ a) ^ b =
      (n : ℝ) ^ (a * (b - 1)) * ((n : ℝ) ^ (a + b) * ((d : ℝ) / n) ^ (a * b)) := by
    have hb1 : b = 1 + (b - 1) := by omega
    have hna : (n : ℝ) ^ a * (n : ℝ) ^ (a * (b - 1)) = (n : ℝ) ^ (a * b) := by
      rw [← pow_add]; congr 1
      calc a + a * (b - 1) = a * (1 + (b - 1)) := by ring
        _ = a * b := by rw [← hb1]
    rw [div_pow, mul_pow, ← pow_mul]
    field_simp [hn_pos.ne']
    rw [pow_add]
    calc (n : ℝ) ^ b * (d : ℝ) ^ (a * b) * (n : ℝ) ^ (a * b)
        = (n : ℝ) ^ b * (d : ℝ) ^ (a * b) * ((n : ℝ) ^ a * (n : ℝ) ^ (a * (b - 1))) := by rw [hna]
      _ = (n : ℝ) ^ a * (n : ℝ) ^ b * (d : ℝ) ^ (a * b) * (n : ℝ) ^ (a * (b - 1)) := by ring
      _ = _ := by ring
  exact le_of_mul_le_mul_left (hdiv.symm.trans_le hjen) (pow_pos hn_pos (a * (b - 1)))

/-- Number of `k`-step walks from `u` to `v` in `G`. -/
def walkCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ → Fin n → Fin n → ℕ
  | 0, u, v => if u = v then 1 else 0
  | k + 1, u, v => ∑ w ∈ G.neighborFinset u, walkCount G k w v

private lemma sum_walkCount_row {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) :
    ∀ k u, ∑ v : Fin n, walkCount G k u v = d ^ k
  | 0, u => by simp [walkCount]
  | k + 1, u => by
    simp only [walkCount]; rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun w _ => sum_walkCount_row G hreg k w,
        Finset.sum_const, hreg u, smul_eq_mul]
    ring

private lemma walkCount_eq_card_walks {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ k u v, walkCount G k u v =
      (Finset.univ.filter fun p : Fin (k + 1) → Fin n =>
        p 0 = u ∧ p (Fin.last k) = v ∧ ∀ i : Fin k, G.Adj (p i.castSucc) (p i.succ)).card
  | 0, u, v => by
    by_cases h : u = v
    · subst h; rw [walkCount, if_pos rfl]; symm; rw [Finset.card_eq_one]
      refine ⟨fun _ => u, ?_⟩
      ext p; simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.last_zero,
        IsEmpty.forall_iff, and_true, and_self]
      constructor
      · intro h0; funext i; fin_cases i; exact h0
      · intro hp; rw [hp]
    · rw [walkCount, if_neg h]; symm; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨h0, hl, _⟩; exact h (h0.symm.trans hl)
  | k + 1, u, v => by
    rw [walkCount]
    have hpart : (Finset.univ.filter fun p : Fin (k + 2) → Fin n =>
        p 0 = u ∧ p (Fin.last (k + 1)) = v ∧ ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ)) =
        (G.neighborFinset u).biUnion fun w =>
          Finset.univ.filter fun p : Fin (k + 2) → Fin n =>
            p 0 = u ∧ p ⟨1, by omega⟩ = w ∧ p (Fin.last (k + 1)) = v ∧
            ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ) := by
      ext p; simp only [mem_filter, mem_univ, true_and, mem_biUnion, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h0, hl, hadj⟩
        exact ⟨p ⟨1, by omega⟩, by have := hadj 0; simpa [h0] using this, h0, rfl, hl, hadj⟩
      · rintro ⟨_, _, h0, _, hl, hadj⟩; exact ⟨h0, hl, hadj⟩
    have hdisj : (G.neighborFinset u : Set (Fin n)).PairwiseDisjoint fun w =>
        Finset.univ.filter fun p : Fin (k + 2) → Fin n =>
          p 0 = u ∧ p ⟨1, by omega⟩ = w ∧ p (Fin.last (k + 1)) = v ∧
          ∀ i : Fin (k + 1), G.Adj (p i.castSucc) (p i.succ) := by
      intro w1 _ w2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.1)
    rw [hpart, Finset.card_biUnion hdisj]
    refine Finset.sum_congr rfl fun w hw => ?_
    rw [walkCount_eq_card_walks G k w v]
    refine Finset.card_bij (fun q _ => (Fin.cons (α := fun _ => Fin n) u q : Fin (k + 2) → Fin n))
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨h0, hl, hadj⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Fin.cons_zero], ?_, ?_, ?_⟩
        · change Fin.cons (α := fun _ => Fin n) u q (Fin.succ 0) = w; rw [Fin.cons_succ]; exact h0
        · rw [show Fin.last (k + 1) = (Fin.last k).succ from rfl, Fin.cons_succ]; exact hl
        · intro i; refine Fin.cases ?_ ?_ i
          · change G.Adj (Fin.cons (α := fun _ => Fin n) u q 0) (Fin.cons (α := fun _ => Fin n) u q (Fin.succ 0))
            rw [Fin.cons_zero, Fin.cons_succ, h0]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
          · intro j; change G.Adj (Fin.cons (α := fun _ => Fin n) u q j.castSucc.succ) (Fin.cons (α := fun _ => Fin n) u q j.succ.succ)
            rw [Fin.cons_succ, Fin.cons_succ]; exact hadj j)
      (fun q₁ _ q₂ _ heq => by
        funext i
        have := congrFun heq i.succ
        rwa [Fin.cons_succ, Fin.cons_succ] at this)
      (fun p hp => by
        rcases (Finset.mem_filter.mp hp).2 with ⟨h0, h1, hl, hadj⟩
        refine ⟨Fin.tail p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, hl, fun i => hadj i.succ⟩, ?_⟩
        funext i; refine Fin.cases h0.symm (fun _ => rfl) i)

/-- **Lemma 6 (2-Line Cauchy–Schwarz for `C_{2k}`):**
In ANY `d`-regular graph `G` on `n > 0` vertices and `k ≥ 2`, `d^{2k} ≤ hom(C_{2k}, G)`. -/
theorem card_hom_evenCycle_regular_ge {n d k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (hk : 2 ≤ k) :
    (d : ℝ) ^ (2 * k) ≤ ((graphHoms (graphCycle (2 * k)) G).card : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hhom_eq : ∑ p : Fin n × Fin n, (walkCount G k p.1 p.2) ^ 2 =
      (graphHoms (graphCycle (2 * k)) G).card := by
    let pair (u v : Fin n) := Finset.univ.filter fun q : Fin (k + 1) → Fin n =>
      q 0 = u ∧ q (Fin.last k) = v ∧ ∀ i : Fin k, G.Adj (q i.castSucc) (q i.succ)
    have hsq : ∀ p : Fin n × Fin n, (walkCount G k p.1 p.2) ^ 2 = (pair p.1 p.2 ×ˢ pair p.1 p.2).card := by
      intro p; rw [walkCount_eq_card_walks G k p.1 p.2, Finset.card_product, sq]
    simp_rw [hsq]
    rw [← Finset.card_biUnion]
    · refine Finset.card_bij
        (fun x _ i => if h : i.val < k then x.1 ⟨i.val, by omega⟩ else x.2 ⟨2 * k - i.val, by omega⟩)
        (fun ⟨q1, q2⟩ hx => by
          rcases Finset.mem_biUnion.mp hx with ⟨⟨u, v⟩, _, hmem⟩
          rcases Finset.mem_product.mp hmem with ⟨hq1, hq2⟩
          rcases (Finset.mem_filter.mp hq1).2 with ⟨h10, h1l, h1a⟩
          rcases (Finset.mem_filter.mp hq2).2 with ⟨h20, h2l, h2a⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
          have hstep : ∀ i : Fin (2 * k),
              G.Adj (if h : i.val < k then q1 ⟨i.val, by omega⟩ else q2 ⟨2 * k - i.val, by omega⟩)
                    (if h : ((i.val + 1) % (2 * k)) < k then q1 ⟨(i.val + 1) % (2 * k), by omega⟩
                     else q2 ⟨2 * k - (i.val + 1) % (2 * k), by omega⟩) := by
            intro i
            by_cases hi1 : i.val + 1 < k
            · have hi0 : i.val < k := by omega
              have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt (by omega)
              simp only [dif_pos hi0, hmod, dif_pos hi1]; exact h1a ⟨i.val, by omega⟩
            · by_cases hi2 : i.val + 1 = k
              · have hi0 : i.val < k := by omega
                have hmod : (i.val + 1) % (2 * k) = k := by rw [hi2, Nat.mod_eq_of_lt (by omega)]
                simp only [dif_pos hi0, hmod, dif_neg (show ¬ k < k by omega)]
                have heqv : q2 ⟨2 * k - k, by omega⟩ = q1 (Fin.last k) := by
                  have hlk : (⟨2 * k - k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
                  rw [hlk]; exact (h2l.trans h1l.symm)
                rw [heqv]
                have ha := h1a ⟨i.val, by omega⟩
                have hi_eq : (⟨i.val, by omega⟩ : Fin k).succ = Fin.last k := Fin.ext (by dsimp; omega)
                rwa [hi_eq] at ha
              · by_cases hi3 : i.val + 1 < 2 * k
                · have hmod : (i.val + 1) % (2 * k) = i.val + 1 := Nat.mod_eq_of_lt hi3
                  simp only [dif_neg (show ¬ i.val < k by omega), hmod, dif_neg (show ¬ i.val + 1 < k by omega)]
                  apply G.symm.symm
                  have ha := h2a ⟨2 * k - (i.val + 1), by omega⟩
                  have hsucc : (⟨2 * k - (i.val + 1), by omega⟩ : Fin k).succ = ⟨2 * k - i.val, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [hsucc] at ha
                · have hmod : (i.val + 1) % (2 * k) = 0 := by
                    rw [show i.val + 1 = 2 * k by omega, Nat.mod_self]
                  simp only [dif_neg (show ¬ i.val < k by omega), hmod, dif_pos (show 0 < k by omega)]
                  have hq10 : q1 ⟨0, by omega⟩ = q2 0 := h10.trans h20.symm
                  rw [hq10]; apply G.symm.symm
                  have ha := h2a ⟨0, by omega⟩
                  have hsucc : (⟨0, by omega⟩ : Fin k).succ = ⟨2 * k - i.val, by omega⟩ :=
                    Fin.ext (by dsimp; omega)
                  rwa [hsucc] at ha
          rcases hab.2 with hnext | hprev
          · have hs := hstep a
            have hb_eq : b.val = (a.val + 1) % (2 * k) := hnext.symm
            simp only [← hb_eq] at hs; exact hs
          · apply G.symm.symm
            have hs := hstep b
            have ha_eq : a.val = (b.val + 1) % (2 * k) := hprev.symm
            simp only [← ha_eq] at hs; exact hs)
        (fun ⟨q1, q2⟩ hx ⟨q1', q2'⟩ hx' heq => by
          rcases Finset.mem_biUnion.mp hx with ⟨⟨u, v⟩, _, hm⟩
          rcases Finset.mem_product.mp hm with ⟨hq1, hq2⟩
          rcases Finset.mem_biUnion.mp hx' with ⟨⟨u', v'⟩, _, hm'⟩
          rcases Finset.mem_product.mp hm' with ⟨hq1', hq2'⟩
          have hq1e : q1 = q1' := by
            funext i
            by_cases hi : i.val < k
            · have := congrFun heq ⟨i.val, by omega⟩; simpa [hi] using this
            · have hl : i = Fin.last k := Fin.ext (by dsimp; omega)
              subst hl
              have h1 := congrFun heq ⟨k, by omega⟩
              simp only [show ¬ k < k by omega, dite_false] at h1
              have h2 : q2 ⟨2 * k - k, by omega⟩ = q1 (Fin.last k) := by
                have hlk : (⟨2 * k - k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
                rw [hlk]; exact ((Finset.mem_filter.mp hq2).2.2.1.trans (Finset.mem_filter.mp hq1).2.2.1.symm)
              have h3 : q2' ⟨2 * k - k, by omega⟩ = q1' (Fin.last k) := by
                have hlk : (⟨2 * k - k, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by dsimp; omega)
                rw [hlk]; exact ((Finset.mem_filter.mp hq2').2.2.1.trans (Finset.mem_filter.mp hq1').2.2.1.symm)
              rw [← h2, ← h3]; exact h1
          have hq2e : q2 = q2' := by
            funext i
            by_cases hi : i.val = 0
            · have h0 : i = 0 := Fin.ext hi
              subst h0
              have h20 : q2 0 = q1 0 := (Finset.mem_filter.mp hq2).2.1.trans (Finset.mem_filter.mp hq1).2.1.symm
              have h20' : q2' 0 = q1' 0 := (Finset.mem_filter.mp hq2').2.1.trans (Finset.mem_filter.mp hq1').2.1.symm
              rw [h20, hq1e, h20']
            · have := congrFun heq ⟨2 * k - i.val, by omega⟩
              simp only [show ¬ (2 * k - i.val < k) by omega, dite_false,
                show 2 * k - (2 * k - i.val) = i.val by omega] at this
              exact this
          exact Prod.ext hq1e hq2e)
        (fun f hf => by
          let q1 : Fin (k + 1) → Fin n := fun i => f ⟨i.val, by omega⟩
          let q2 : Fin (k + 1) → Fin n := fun i =>
            if h0 : i.val = 0 then f ⟨0, by omega⟩ else f ⟨2 * k - i.val, by have := i.isLt; omega⟩
          have hf_adj := (Finset.mem_filter.mp hf).2
          refine ⟨(q1, q2), Finset.mem_biUnion.mpr ⟨(f ⟨0, by omega⟩, f ⟨k, by omega⟩),
            Finset.mem_univ _, Finset.mem_product.mpr ⟨?_, ?_⟩⟩, ?_⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, rfl, fun i => ?_⟩
            exact hf_adj _ _ ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
              Or.inl (by dsimp; rw [Nat.mod_eq_of_lt (by omega)])⟩
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q2],
              by simp [q2, show k ≠ 0 by omega, show 2 * k - k = k by omega], fun i => ?_⟩
            by_cases hi : i.val = 0
            · simp only [q2, Fin.val_castSucc, hi, Fin.val_succ, zero_add, Nat.one_ne_zero, ↓reduceDIte]
              exact hf_adj _ _ ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Or.inr (by dsimp; rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self])⟩
            · simp only [q2, Fin.val_castSucc, hi, Fin.val_succ, show i.val + 1 ≠ 0 by omega, ↓reduceDIte]
              exact hf_adj _ _ ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega,
                Or.inr (by dsimp; rw [show 2 * k - (i.val + 1) + 1 = 2 * k - i.val by omega,
                  Nat.mod_eq_of_lt (by omega)])⟩
          · funext i
            by_cases hi : i.val < k
            · simp [q1, hi]
            · simp [q2, hi, show 2 * k - i.val ≠ 0 by omega,
                show 2 * k - (2 * k - i.val) = i.val by omega])
    · intro ⟨u1, v1⟩ _ ⟨u2, v2⟩ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨q1, q2⟩ h1 h2
      rcases (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2 with ⟨h10, h1l, _⟩
      rcases (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2 with ⟨h20, h2l, _⟩
      exact hne (Prod.ext (h10.symm.trans h20) (h1l.symm.trans h2l))
  have hsum_w : ∑ p : Fin n × Fin n, walkCount G k p.1 p.2 = n * d ^ k := by
    rw [Fintype.sum_prod_type]; simp [sum_walkCount_row G hreg k]
  have hcs := pow_sum_le_card_mul_sum_pow
    (s := (Finset.univ : Finset (Fin n × Fin n)))
    (f := fun p => (walkCount G k p.1 p.2 : ℝ))
    (fun _ _ => Nat.cast_nonneg _) 1
  have hcard_p : ((Finset.univ : Finset (Fin n × Fin n)).card : ℝ) = (n : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hsum_r : ∑ p : Fin n × Fin n, (walkCount G k p.1 p.2 : ℝ) = (n : ℝ) * (d : ℝ) ^ k := by
    exact_mod_cast hsum_w
  have hsum2_r : ∑ p : Fin n × Fin n, (walkCount G k p.1 p.2 : ℝ) ^ 2 =
      ((graphHoms (graphCycle (2 * k)) G).card : ℝ) := by
    rw [← hhom_eq]; push_cast; rfl
  simp only [show 1 + 1 = 2 by rfl, pow_one, hcard_p, hsum_r, hsum2_r] at hcs
  have hrew : ((n : ℝ) * (d : ℝ) ^ k) ^ 2 = (n : ℝ) ^ 2 * (d : ℝ) ^ (2 * k) := by
    rw [mul_pow, ← pow_mul, mul_comm k 2]
  rw [hrew] at hcs
  exact le_of_mul_le_mul_left hcs (pow_pos hn_pos 2)

/-- **Lemma 7 (Elementary Moon–Moser for `K_χ`):**
In ANY `d`-regular graph `G` on `n` vertices, `∏_{j < χ} (n - j*(n - d)) ≤ hom(K_χ, G)`. -/
theorem card_labeledCliques_regular_ge {n d : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hreg : ∀ u : Fin n, (G.neighborFinset u).card = d) (χ : ℕ) :
    ∏ j ∈ Finset.range χ, (n - j * (n - d)) ≤ (graphHoms (⊤ : SimpleGraph (Fin χ)) G).card := by
  induction χ with
  | zero => simp [graphHoms]
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hstep : (graphHoms (⊤ : SimpleGraph (Fin k)) G).card * (n - k * (n - d)) ≤
        (graphHoms (⊤ : SimpleGraph (Fin (k + 1))) G).card := by
      let ext (f : Fin k → Fin n) := Finset.univ.filter fun w : Fin n => ∀ i : Fin k, G.Adj (f i) w
      have hcard_ext : ∀ f : Fin k → Fin n, n - k * (n - d) ≤ (ext f).card := by
        intro f
        have hbad_sub : Finset.univ \ ext f ⊆
            Finset.univ.biUnion fun i : Fin k => Finset.univ \ G.neighborFinset (f i) := by
          intro w hw
          have hnot := (Finset.mem_sdiff.mp hw).2
          simp only [ext, mem_filter, mem_univ, true_and, not_forall] at hnot
          rcases hnot with ⟨i, hi⟩
          exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
              hi ((SimpleGraph.mem_neighborFinset _ _ _).mp hmem)⟩⟩
        have hbad_le : (Finset.univ \ ext f).card ≤ k * (n - d) := by
          calc (Finset.univ \ ext f).card
              ≤ ∑ i : Fin k, (Finset.univ \ G.neighborFinset (f i)).card :=
                  (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
            _ = ∑ _i : Fin k, (n - d) := Finset.sum_congr rfl fun i _ => by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
                      Finset.card_univ, Fintype.card_fin, hreg (f i)]
            _ = k * (n - d) := by simp [Finset.sum_const, smul_eq_mul]
        have hsdiff : (Finset.univ \ ext f).card = n - (ext f).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
        omega
      let S := (graphHoms (⊤ : SimpleGraph (Fin k)) G).sigma fun f => ext f
      have hcard_S : (graphHoms (⊤ : SimpleGraph (Fin k)) G).card * (n - k * (n - d)) ≤ S.card := by
        rw [Finset.card_sigma]
        calc _ = ∑ _f ∈ graphHoms (⊤ : SimpleGraph (Fin k)) G, (n - k * (n - d)) := by
                simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ f ∈ graphHoms (⊤ : SimpleGraph (Fin k)) G, (ext f).card :=
                Finset.sum_le_sum fun f _ => hcard_ext f
      have hS_le : S.card ≤ (graphHoms (⊤ : SimpleGraph (Fin (k + 1))) G).card := by
        refine Finset.card_le_card_of_injOn (fun p : (f : Fin k → Fin n) × Fin n => Fin.snoc p.1 p.2)
          (fun p hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hf, hw⟩
            have hfa := (Finset.mem_filter.mp hf).2
            have hwa := (Finset.mem_filter.mp hw).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b hab => ?_⟩
            rw [SimpleGraph.top_adj] at hab
            revert hab
            refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b <;> intro hab
            · exact (hab rfl).elim
            · dsimp only; rw [Fin.snoc_last, Fin.snoc_castSucc]; exact G.symm.symm _ _ (hwa b')
            · dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hwa a'
            · dsimp only; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
              exact hfa a' b' (fun h => hab (congrArg Fin.castSucc h)))
          (fun p1 _ p2 _ heq => by
            have h1 : p1.1 = p2.1 := by
              funext i; have := congrFun heq i.castSucc; simpa [Fin.snoc_castSucc] using this
            have h2 : p1.2 = p2.2 := by
              have := congrFun heq (Fin.last k); simpa [Fin.snoc_last] using this
            exact Sigma.ext h1 (heq_of_eq h2))
      exact hcard_S.trans hS_le
    exact (Nat.mul_le_mul_right _ ih).trans hstep

/-- Normalized Moon–Moser lower bound for `K_χ`:
if `Δ = m - (χ - 1) * X > 0` (`X ≤ m`), then
`((χ - 2)! * Δ) / ((χ - 1)^(χ - 2) * m) ≤ ∏_{j<χ} (m - j * X) / m^χ`. -/
lemma moon_moser_ratio_lb {χ m X Δ : ℕ} (hχ : 2 ≤ χ) (hm : 0 < m)
    (_hΔ : Δ ≤ m) (hgap : (χ - 1) * X + Δ ≤ m) :
    (((χ - 2).factorial * Δ : ℕ) : ℝ) / (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ) ≤
      ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hχ1_pos : (0 : ℝ) < ((χ - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < χ - 1)
  have hfactor : ∀ j ∈ Finset.range (χ - 1),
      ((χ - 1 - j : ℕ) : ℝ) * (m : ℝ) ≤ ((χ - 1 : ℕ) : ℝ) * ((m - j * X : ℕ) : ℝ) := by
    intro j hj
    have hj_lt : j < χ - 1 := Finset.mem_range.mp hj
    have hnat : (χ - 1 - j) * m ≤ (χ - 1) * (m - j * X) := by
      have hjX : j * X ≤ m := by
        calc j * X ≤ (χ - 1) * X := Nat.mul_le_mul_right X (by omega)
          _ ≤ m := by omega
      have h1 : (χ - 1) * j * X ≤ j * m := by
        have := Nat.mul_le_mul_left j (show (χ - 1) * X ≤ m by omega)
        linarith
      zify [hjX, show j ≤ χ - 1 by omega] at h1 ⊢
      linarith
    exact_mod_cast hnat
  have hlast : Δ ≤ m - (χ - 1) * X := by omega
  have hprod_fact : ∏ j ∈ Finset.range (χ - 1), (χ - 1 - j) = (χ - 1).factorial := by
    have : ∀ k : ℕ, ∏ j ∈ Finset.range k, (k - j) = k.factorial := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.factorial_succ]
        rw [mul_comm, ← ih]
        congr 1; exact Finset.prod_congr rfl fun j _ => by omega
    exact this (χ - 1)
  have hprod_le : (∏ j ∈ Finset.range (χ - 1), ((χ - 1 - j : ℕ) : ℝ) * (m : ℝ)) ≤
      ∏ j ∈ Finset.range (χ - 1), ((χ - 1 : ℕ) : ℝ) * ((m - j * X : ℕ) : ℝ) :=
    Finset.prod_le_prod (fun _ _ => by positivity) hfactor
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
      Finset.card_range, ← Nat.cast_prod, hprod_fact] at hprod_le
  have hfact_eq : (χ - 1).factorial = (χ - 1) * (χ - 2).factorial := by
    conv_lhs => rw [show χ - 1 = (χ - 2) + 1 by omega, Nat.factorial_succ]
    rw [show (χ - 2) + 1 = χ - 1 by omega]
  have hprod_cancel : (((χ - 2).factorial : ℕ) : ℝ) * (m : ℝ) ^ (χ - 1) ≤
      ((χ - 1 : ℕ) : ℝ) ^ (χ - 2) * ∏ j ∈ Finset.range (χ - 1), ((m - j * X : ℕ) : ℝ) := by
    rw [hfact_eq, Nat.cast_mul] at hprod_le
    have hpow_sp : ((χ - 1 : ℕ) : ℝ) ^ (χ - 1) = ((χ - 1 : ℕ) : ℝ) * ((χ - 1 : ℕ) : ℝ) ^ (χ - 2) := by
      have hsub : χ - 1 = (χ - 2) + 1 := by omega
      calc ((χ - 1 : ℕ) : ℝ) ^ (χ - 1) = ((χ - 1 : ℕ) : ℝ) ^ ((χ - 2) + 1) := by rw [hsub]
        _ = ((χ - 1 : ℕ) : ℝ) * ((χ - 1 : ℕ) : ℝ) ^ (χ - 2) := by rw [pow_succ']
    rw [hpow_sp] at hprod_le
    have : ((χ - 1 : ℕ) : ℝ) * (((χ - 2).factorial : ℕ) : ℝ) * (m : ℝ) ^ (χ - 1) ≤
        ((χ - 1 : ℕ) : ℝ) * (((χ - 1 : ℕ) : ℝ) ^ (χ - 2) *
          ∏ j ∈ Finset.range (χ - 1), ((m - j * X : ℕ) : ℝ)) := by linarith
    exact le_of_mul_le_mul_left (by linarith) hχ1_pos
  have hprod_full : ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) =
      (∏ j ∈ Finset.range (χ - 1), ((m - j * X : ℕ) : ℝ)) * ((m - (χ - 1) * X : ℕ) : ℝ) := by
    conv_lhs => rw [show χ = (χ - 1) + 1 by omega, Finset.prod_range_succ, Nat.cast_mul, Nat.cast_prod]
  rw [hprod_full]
  push_cast
  rw [div_le_div_iff₀ (mul_pos (pow_pos hχ1_pos _) hm_r) (pow_pos hm_r _)]
  have hpow_m : (m : ℝ) ^ χ = (m : ℝ) ^ (χ - 1) * (m : ℝ) := by
    conv_lhs => rw [show χ = (χ - 1) + 1 by omega, pow_succ]
  rw [hpow_m]
  have hlast_r : (Δ : ℝ) ≤ ((m - (χ - 1) * X : ℕ) : ℝ) := by exact_mod_cast hlast
  calc ((χ - 2).factorial : ℝ) * (Δ : ℝ) * ((m : ℝ) ^ (χ - 1) * (m : ℝ))
      = (((χ - 2).factorial : ℝ) * (m : ℝ) ^ (χ - 1)) * (Δ : ℝ) * (m : ℝ) := by ring
    _ ≤ (((χ - 1 : ℕ) : ℝ) ^ (χ - 2) * ∏ j ∈ Finset.range (χ - 1), ((m - j * X : ℕ) : ℝ)) *
          ((m - (χ - 1) * X : ℕ) : ℝ) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hprod_cancel hlast_r (Nat.cast_nonneg _) (by positivity)) hm_r.le
    _ = _ := by ring

/-- Complete multipartite homomorphism set in dependent-function form. -/
def depMultipartiteHoms {n χ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (a : Fin χ → ℕ) : Finset (∀ i : Fin χ, Fin (a i) → Fin n) :=
  Finset.univ.filter fun f => ∀ i j : Fin χ, i ≠ j → ∀ (x : Fin (a i)) (y : Fin (a j)),
    G.Adj (f i x) (f j y)

/-- **Lemma 8 (Iterated Jensen Blow-Up — Normalized Density Form):**
`(hom(K_χ, G) / n^χ)^{∏ a_i} ≤ depMultipartiteHoms G a / n^{∑ a_i}` for ALL `a i ≥ 1`! -/
theorem depMultipartite_density_ge {n χ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hn : 0 < n) (a : Fin χ → ℕ) (ha : ∀ i : Fin χ, 1 ≤ a i) :
    (((graphHoms (⊤ : SimpleGraph (Fin χ)) G).card : ℝ) / (n : ℝ) ^ χ) ^ (∏ i : Fin χ, a i) ≤
      ((depMultipartiteHoms G a).card : ℝ) / (n : ℝ) ^ (∑ i : Fin χ, a i) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hstep : ∀ (b : Fin χ → ℕ) (k : Fin χ) (s : ℕ), 1 ≤ s →
      (((depMultipartiteHoms G (Function.update b k 1)).card : ℝ) /
        (n : ℝ) ^ (∑ i : Fin χ, Function.update b k 1 i)) ^ s ≤
      ((depMultipartiteHoms G (Function.update b k s)).card : ℝ) /
        (n : ℝ) ^ (∑ i : Fin χ, Function.update b k s i) := by
    intro b k s hs
    let Base := Finset.univ.filter fun g : (∀ i : {j : Fin χ // j ≠ k}, Fin (b i.1) → Fin n) =>
      ∀ (i₁ i₂ : {j : Fin χ // j ≠ k}), i₁ ≠ i₂ →
        ∀ (x : Fin (b i₁.1)) (y : Fin (b i₂.1)), G.Adj (g i₁ x) (g i₂ y)
    let cn (g : ∀ i : {j : Fin χ // j ≠ k}, Fin (b i.1) → Fin n) : Finset (Fin n) :=
      Finset.univ.filter fun w : Fin n =>
        ∀ (i : {j : Fin χ // j ≠ k}) (x : Fin (b i.1)), G.Adj w (g i x)
    have hcard_dep : ∀ tv : ℕ, (depMultipartiteHoms G (Function.update b k tv)).card =
        ∑ g ∈ Base, (cn g).card ^ tv := by
      intro tv
      let e : (∀ i : Fin χ, Fin (Function.update b k tv i) → Fin n) ≃
          ((∀ i : {j : Fin χ // j ≠ k}, Fin (b i.1) → Fin n) × (Fin tv → Fin n)) := {
        toFun := fun f =>
          (fun i x => f i.1 (cast (by simp [Function.update, i.2]) x),
           fun y => f k (cast (by simp [Function.update]) y))
        invFun := fun ⟨g, h⟩ i x =>
          if hi : i = k then h (cast (by subst hi; simp [Function.update]) x)
          else g ⟨i, hi⟩ (cast (by simp [Function.update, hi]) x)
        left_inv := fun f => by
          funext i x; by_cases hi : i = k
          · subst hi; simp
          · simp [hi]
        right_inv := fun ⟨g, h⟩ => by
          apply Prod.ext
          · funext ⟨i, hi⟩ x; simp [hi]
          · funext y; simp
      }
      have hcard_sigma : (depMultipartiteHoms G (Function.update b k tv)).card =
          (Base.sigma fun g => Finset.univ.filter fun h : Fin tv → Fin n =>
            ∀ y i x, G.Adj (h y) (g i x)).card := by
        refine Finset.card_bij
          (fun f hf => ⟨(e f).1, (e f).2⟩)
          (fun f hf => Finset.mem_sigma.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ hne x y =>
                (Finset.mem_filter.mp hf).2 i₁.1 i₂.1 (fun h => hne (Subtype.ext h)) _ _⟩,
             Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun y i x =>
                (Finset.mem_filter.mp hf).2 k i.1 i.2.symm _ _⟩⟩)
          (fun f₁ _ f₂ _ heq => e.injective (Prod.ext (congrArg Sigma.fst heq) (by
            have h := congrArg Sigma.snd heq; simpa using h)))
          (fun ⟨g, h⟩ hp => by
            rcases Finset.mem_sigma.mp hp with ⟨hg, hh⟩
            have h1 := (Finset.mem_filter.mp hg).2
            have h2 := (Finset.mem_filter.mp hh).2
            refine ⟨e.symm (g, h), Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ hne x y => ?_⟩,
              by have he := e.apply_symm_apply (g, h); exact Sigma.ext (congrArg Prod.fst he) (heq_of_eq (congrArg Prod.snd he))⟩
            by_cases h1k : i₁ = k
            · subst h1k; dsimp [e]; simp only [dif_neg hne.symm]; exact h2 _ ⟨i₂, hne.symm⟩ _
            · by_cases h2k : i₂ = k
              · subst h2k; dsimp [e]; simp only [dif_neg h1k]; exact G.symm.symm _ _ (h2 _ ⟨i₁, h1k⟩ _)
              · dsimp [e]; simp only [dif_neg h1k, dif_neg h2k]
                exact h1 ⟨i₁, h1k⟩ ⟨i₂, h2k⟩ (fun heq => hne (congrArg Subtype.val heq)) _ _)
      rw [hcard_sigma, Finset.card_sigma]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hc : (Finset.univ.filter fun h : Fin tv → Fin n =>
          ∀ y i x, G.Adj (h y) (g i x)).card =
          Fintype.card (Fin tv → {w : Fin n // w ∈ cn g}) := by
        have := Fintype.card_congr
          (α := {h : Fin tv → Fin n // ∀ y i x, G.Adj (h y) (g i x)})
          (β := Fin tv → {w : Fin n // w ∈ cn g}) {
          toFun := fun h y => ⟨h.1 y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i x => h.2 y i x⟩⟩
          invFun := fun f => ⟨fun y => (f y).1, fun y i x => (Finset.mem_filter.mp (f y).2).2 i x⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
        }
        rwa [Fintype.card_subtype] at this
      rw [hc, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    let R := ∑ i : {j : Fin χ // j ≠ k}, b i.1
    have hBase_le : Base.card ≤ n ^ R := by
      calc Base.card ≤ Fintype.card (∀ i : {j : Fin χ // j ≠ k}, Fin (b i.1) → Fin n) :=
              Finset.card_le_univ _
        _ = ∏ i : {j : Fin χ // j ≠ k}, n ^ b i.1 := by simp [Fintype.card_pi]
        _ = n ^ R := Finset.prod_pow_eq_pow_sum _ _ _
    have hsum_eq : ∀ tv : ℕ, ∑ i : Fin χ, Function.update b k tv i = tv + R := fun tv => by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [Function.update_self]; congr 1
      exact Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun ⟨i, hi⟩ _ => ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi => by simp [Function.update, (Finset.mem_erase.mp hi).1])
    have hjen := pow_sum_le_card_mul_sum_pow
      (s := Base) (f := fun g => ((cn g).card : ℝ)) (fun _ _ => Nat.cast_nonneg _) (s - 1)
    have h1 : ((depMultipartiteHoms G (Function.update b k 1)).card : ℝ) = ∑ g ∈ Base, ((cn g).card : ℝ) := by
      rw [hcard_dep 1]; simp
    have hs_eq : ((depMultipartiteHoms G (Function.update b k s)).card : ℝ) =
        ∑ g ∈ Base, ((cn g).card : ℝ) ^ s := by
      rw [hcard_dep s]; push_cast; rfl
    rw [show s - 1 + 1 = s by omega, ← h1, ← hs_eq] at hjen
    have hBase_r : (Base.card : ℝ) ^ (s - 1) ≤ (n : ℝ) ^ (R * (s - 1)) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hBase_le) _
    have hL_le : ((depMultipartiteHoms G (Function.update b k 1)).card : ℝ) ^ s ≤
        (n : ℝ) ^ (R * (s - 1)) * ((depMultipartiteHoms G (Function.update b k s)).card : ℝ) :=
      hjen.trans (mul_le_mul_of_nonneg_right hBase_r (Nat.cast_nonneg _))
    rw [hsum_eq 1, hsum_eq s, div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← pow_mul]
    have hexp : (1 + R) * s = R * (s - 1) + (s + R) := by
      have hs1 : s = 1 + (s - 1) := by omega
      calc (1 + R) * s = s + R * s := by ring
        _ = s + R * (1 + (s - 1)) := congrArg (fun x => s + R * x) hs1
        _ = R * (s - 1) + (s + R) := by ring
    calc ((depMultipartiteHoms G (Function.update b k 1)).card : ℝ) ^ s * (n : ℝ) ^ (s + R)
        ≤ ((n : ℝ) ^ (R * (s - 1)) * ((depMultipartiteHoms G (Function.update b k s)).card : ℝ)) *
            (n : ℝ) ^ (s + R) := mul_le_mul_of_nonneg_right hL_le (by positivity)
      _ = ((depMultipartiteHoms G (Function.update b k s)).card : ℝ) *
            ((n : ℝ) ^ (R * (s - 1)) * (n : ℝ) ^ (s + R)) := by ring
      _ = _ := by rw [← pow_add, ← hexp]
  -- Induct on prefix `T : Finset (Fin χ)` updating entries in `T` from `1` to `a i`
  have hprefix : ∀ T : Finset (Fin χ),
      let b : Fin χ → ℕ := fun i => if i ∈ T then a i else 1
      (((graphHoms (⊤ : SimpleGraph (Fin χ)) G).card : ℝ) / (n : ℝ) ^ χ) ^ (∏ i ∈ T, a i) ≤
      ((depMultipartiteHoms G b).card : ℝ) / (n : ℝ) ^ (∑ i : Fin χ, b i) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      dsimp only; simp only [Finset.notMem_empty, ↓reduceIte, Finset.prod_empty, pow_one,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      have hcard_eq : (graphHoms (⊤ : SimpleGraph (Fin χ)) G).card =
          (depMultipartiteHoms G (fun _ : Fin χ => 1)).card := by
        refine Finset.card_bij (fun f _ i _ => f i)
          (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne _ _ =>
            (Finset.mem_filter.mp hf).2 i j hne⟩)
          (fun _ _ _ _ heq => by funext i; exact congrFun (congrFun heq i) 0)
          (fun g hg => ⟨fun i => g i 0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne =>
            (Finset.mem_filter.mp hg).2 i j hne 0 0⟩, by funext i x; fin_cases x; rfl⟩)
      rw [hcard_eq]
      exact le_of_eq (by
        have hfe : (depMultipartiteHoms G (fun _ : Fin χ => 1)).card =
            (depMultipartiteHoms G (fun i : Fin χ => if i ∈ (∅ : Finset (Fin χ)) then a i else 1)).card :=
          Finset.card_bij (fun f _ i x => f i x)
            (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne x y =>
              (Finset.mem_filter.mp hf).2 i j hne x y⟩)
            (fun _ _ _ _ heq => by funext i x; exact congrFun (congrFun heq i) x)
            (fun g hg => ⟨fun i x => g i x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne x y =>
              (Finset.mem_filter.mp hg).2 i j hne x y⟩, rfl⟩)
        rw [hfe])
    | @insert k S hk ih =>
      dsimp only at ih ⊢
      let bS : Fin χ → ℕ := fun i => if i ∈ S then a i else 1
      have h1 : Function.update bS k 1 = bS := by
        funext i; by_cases hi : i = k
        · subst hi; simp [bS, hk]
        · simp [Function.update, hi]
      have h2 : Function.update bS k (a k) = fun i => if i ∈ insert k S then a i else 1 := by
        funext i; by_cases hi : i = k
        · subst hi; simp [Function.update]
        · simp [Function.update, bS, hi]
      rw [Finset.prod_insert hk, mul_comm (a k), pow_mul]
      have hpow := pow_le_pow_left₀ (by positivity) ih (a k)
      have hst := hstep bS k (a k) (ha k)
      rw [h1, h2] at hst
      exact hpow.trans hst
  have hfin := hprefix Finset.univ
  dsimp only at hfin
  have hcard_eq : (depMultipartiteHoms G (fun i : Fin χ => if i ∈ (Finset.univ : Finset (Fin χ)) then a i else 1)).card =
      (depMultipartiteHoms G a).card :=
    Finset.card_bij
      (fun f _ i x => f i (cast (by simp) x))
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne x y =>
        (Finset.mem_filter.mp hf).2 i j hne _ _⟩)
      (fun f₁ _ f₂ _ heq => by
        funext i x
        have := congrFun (congrFun heq i) (cast (by simp) x)
        simpa using this)
      (fun g hg => ⟨fun i x => g i (cast (by simp) x),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hne x y =>
          (Finset.mem_filter.mp hg).2 i j hne _ _⟩,
        by funext i x; simp⟩)
  have hsum_eq' : ∑ i : Fin χ, (if i ∈ (Finset.univ : Finset (Fin χ)) then a i else 1) = ∑ i : Fin χ, a i := by
    simp
  rw [hcard_eq, hsum_eq'] at hfin
  exact hfin

/-! ### 5. Exact Collision-Margin Real Helpers -/

private lemma bernoulli_ratio_lb {Y m t n P : ℕ}
    (hn : n = m * t + 1) (hm : 0 < m) (_ht : 0 < t) :
    (1 - (P : ℝ) / n) * ((Y : ℝ) / m) ^ P ≤ (((Y * t : ℕ) : ℝ) / n) ^ P := by
  have hnr : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hmr : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hYr : (0 : ℝ) ≤ (Y : ℝ) := Nat.cast_nonneg _
  have h1 : (n : ℝ) - 1 ≤ (m : ℝ) * (t : ℝ) := by
    have hnat : n ≤ m * t + 1 := by omega
    have : (n : ℝ) ≤ (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  have hbase : (1 - (1 : ℝ) / n) * ((Y : ℝ) / m) ≤ ((Y * t : ℕ) : ℝ) / n := by
    push_cast
    rw [show (1 - (1 : ℝ) / n) * ((Y : ℝ) / m) = (Y : ℝ) * (n - 1) / (n * m) by
      field_simp [hnr.ne', hmr.ne']]
    rw [div_le_div_iff₀ (mul_pos hnr hmr) hnr]
    have h2 : (Y : ℝ) * ((n : ℝ) - 1) ≤ (Y : ℝ) * ((m : ℝ) * (t : ℝ)) :=
      mul_le_mul_of_nonneg_left h1 hYr
    have h3 := mul_le_mul_of_nonneg_right h2 hnr.le
    linarith
  have hpow := pow_le_pow_left₀ (by
    apply mul_nonneg
    · rw [sub_nonneg, div_le_one hnr]; exact_mod_cast (by omega : 1 ≤ n)
    · positivity) hbase P
  rw [mul_pow] at hpow
  have hbern : 1 - (P : ℝ) / n ≤ (1 - (1 : ℝ) / n) ^ P := by
    have h1n_nonneg : (0 : ℝ) ≤ (1 : ℝ) / n := by positivity
    have h1n_le1 : (1 : ℝ) / n ≤ 1 := by rw [div_le_one hnr]; exact_mod_cast (by omega : 1 ≤ n)
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 : ℝ) / n by
      rw [neg_div]; linarith) P
    simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using this
  exact (mul_le_mul_of_nonneg_right hbern (by positivity)).trans hpow

private lemma final_margin_contra {n m t v r e Y P : ℕ}
    (hn : n = m * t + 1) (hm : 0 < m) (hv : 2 ≤ v)
    (ht : 2 * m ^ P * (v.choose 2 + P + m ^ e * (r * v * v) + 1) ≤ t)
    (hY_le : Y ≤ m)
    (hdens : (1 : ℝ) / (m : ℝ) ^ P ≤ (Y : ℝ) ^ P / (m : ℝ) ^ P - (e.choose 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 2)
    (hpow_lb : (1 - (P : ℝ) / n) * ((Y : ℝ) / m) ^ P ≤ (((Y * t : ℕ) : ℝ) / n) ^ P) :
    ((v.choose 2 * n ^ (v - 1) + e.choose 2 * (Y * t ^ 2 * n ^ (v - 2)) +
      Y.choose e * (r * v * v * n ^ (v - 1)) : ℕ) : ℝ) <
    (n : ℝ) ^ v * (((Y * t : ℕ) : ℝ) / n) ^ P := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 1 ≤ t := by
    have : 1 ≤ 2 * m ^ P * (v.choose 2 + P + m ^ e * (r * v * v) + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hm _)) (by omega)
    omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hY_div_le1 : ((Y : ℝ) / m) ^ P ≤ 1 :=
    pow_le_one₀ (by positivity) ((div_le_one hm_r).mpr (by exact_mod_cast hY_le))
  have hLHS_lb : (n : ℝ) ^ v * ((Y : ℝ) ^ P / (m : ℝ) ^ P) - (P : ℝ) * (n : ℝ) ^ (v - 1) ≤
      (n : ℝ) ^ v * (((Y * t : ℕ) : ℝ) / n) ^ P := by
    rw [← div_pow]
    have h1 := mul_le_mul_of_nonneg_left hpow_lb (pow_nonneg hn_r.le v)
    have hn_eq : (n : ℝ) ^ v / n = (n : ℝ) ^ (v - 1) := by
      rw [div_eq_iff hn_r.ne']
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
    have h2 : (n : ℝ) ^ v * ((P : ℝ) / n) * ((Y : ℝ) / m) ^ P ≤ (P : ℝ) * (n : ℝ) ^ (v - 1) := by
      rw [show (n : ℝ) ^ v * ((P : ℝ) / n) = (P : ℝ) * ((n : ℝ) ^ v / n) by ring, hn_eq]
      exact mul_le_of_le_one_right (by positivity) hY_div_le1
    have hrew : (n : ℝ) ^ v * ((1 - (P : ℝ) / n) * ((Y : ℝ) / m) ^ P) =
        (n : ℝ) ^ v * ((Y : ℝ) ^ P / (m : ℝ) ^ P) -
        (n : ℝ) ^ v * ((P : ℝ) / n) * ((Y : ℝ) / m) ^ P := by rw [div_pow]; ring
    linarith
  have hcoll_ub : (e.choose 2 : ℝ) * ((Y : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (v - 2)) ≤
      (n : ℝ) ^ v * ((e.choose 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 2) := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ hm_r]; exact_mod_cast (by have := mul_comm t m; omega : t * m ≤ n)
    have ht2 : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ ht_r.le ht_le 2; rwa [div_pow] at this
    have hn_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (v - 2) = (n : ℝ) ^ v := by
      rw [← pow_add]; congr 1; omega
    calc (e.choose 2 : ℝ) * ((Y : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (v - 2))
        ≤ (e.choose 2 : ℝ) * ((Y : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (n : ℝ) ^ (v - 2)) := by
            gcongr
      _ = (n : ℝ) ^ v * ((e.choose 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 2) := by
            rw [← hn_eq]; ring
  have hYc : (Y.choose e : ℝ) ≤ (m : ℝ) ^ e := by
    have hnat : Y.choose e ≤ m ^ e := by
      calc Y.choose e ≤ Y ^ e := Nat.choose_le_pow Y e
        _ ≤ m ^ e := Nat.pow_le_pow_left hY_le e
    exact_mod_cast hnat
  have hgap_n : ((v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v)) * (n : ℝ) ^ (v - 1) <
      (n : ℝ) ^ v / (m : ℝ) ^ P := by
    have hn_eq : (n : ℝ) ^ v = (n : ℝ) ^ (v - 1) * (n : ℝ) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
    rw [hn_eq, mul_div_assoc]
    have hcoeff : ((v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v)) < (n : ℝ) / (m : ℝ) ^ P := by
      rw [lt_div_iff₀ (pow_pos hm_r P)]
      have ht_r' : (2 : ℝ) * (m : ℝ) ^ P * ((v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v) + 1) ≤ (t : ℝ) := by
        exact_mod_cast ht
      have hn_eq_r : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hmt : (t : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
        have := mul_le_mul_of_nonneg_right hm1 ht_r.le; linarith
      have h1 : (v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v) <
          2 * ((v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v) + 1) := by
        have : 0 ≤ (v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v) := by positivity
        linarith
      have hmul := mul_lt_mul_of_pos_right h1 (pow_pos hm_r P)
      linarith
    rw [mul_comm _ ((n : ℝ) ^ (v - 1))]
    exact mul_lt_mul_of_pos_left hcoeff (pow_pos hn_r (v - 1))
  have hdiff_mul := mul_le_mul_of_nonneg_left hdens (pow_nonneg hn_r.le v)
  have hdiff_eq : (n : ℝ) ^ v * ((1 : ℝ) / (m : ℝ) ^ P) = (n : ℝ) ^ v / (m : ℝ) ^ P := by ring
  have hexp_d : (n : ℝ) ^ v * ((Y : ℝ) ^ P / (m : ℝ) ^ P - (e.choose 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 2) =
      (n : ℝ) ^ v * ((Y : ℝ) ^ P / (m : ℝ) ^ P) -
      (n : ℝ) ^ v * ((e.choose 2 : ℝ) * (Y : ℝ) / (m : ℝ) ^ 2) := by ring
  have hYc_mul := mul_le_mul_of_nonneg_right hYc
    (by positivity : (0 : ℝ) ≤ (r : ℝ) * v * v * (n : ℝ) ^ (v - 1))
  push_cast at hLHS_lb ⊢
  have hsum_eq : ((v.choose 2 : ℝ) + P + (m : ℝ) ^ e * (r * v * v)) * (n : ℝ) ^ (v - 1) =
      (v.choose 2 : ℝ) * (n : ℝ) ^ (v - 1) + (P : ℝ) * (n : ℝ) ^ (v - 1) +
      (m : ℝ) ^ e * ((r : ℝ) * v * v * (n : ℝ) ^ (v - 1)) := by ring
  linarith

/-! ### 6. Main Theorem P1: Universal Bipartite & Even-Cycle Packing Law (Slope `1`) -/

/-- **Theorem P1c (Universal Bipartite Packing Law):**
For EVERY bipartite graph `F` on `Fin v` with proper 2-coloring part sizes `a, b ≥ 1` (`P = a * b`,
`a + b = v`, `2 ≤ a * b`), whenever `m > (r - 1) * e` and
`C(e, 2) * m^{P - 2} < (m - (r - 1) * e)^{P - 1}`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m` holds with explicit `t₀`! -/
theorem hasRainbow_r_bipartite_exact_asymptotic {n m t v r a b : ℕ}
    (c : BalancedColoring n m t) (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (hpart : ∃ col : Fin v → Bool, (∀ u w, F.Adj u w → col u ≠ col w) ∧
      (Finset.univ.filter fun u => col u = true).card = a ∧
      (Finset.univ.filter fun u => col u = false).card = b)
    (hn : n = m * t + 1) (ha : 1 ≤ a) (hb : 1 ≤ b) (hP2 : 2 ≤ a * b) (hr : 1 ≤ r)
    (hm_gt : (r - 1) * F.edgeFinset.card < m)
    (hgap : F.edgeFinset.card.choose 2 * m ^ (a * b - 2) <
      (m - (r - 1) * F.edgeFinset.card) ^ (a * b - 1))
    (ht : 2 * m ^ (a * b) * (v.choose 2 + a * b + m ^ F.edgeFinset.card * (r * v * v) + 1) ≤ t) :
    HasRainbow c (graphDisjointCopies r F) := by
  have hab_eq : a + b = v := by
    rcases hpart with ⟨col, _, hca, hcb⟩
    have hd : Disjoint (Finset.univ.filter fun u => col u = true)
        (Finset.univ.filter fun u => col u = false) :=
      Finset.disjoint_left.mpr fun u h1 h2 => by
        have := (Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2; cases this
    have hun : (Finset.univ.filter fun u => col u = true) ∪
        (Finset.univ.filter fun u => col u = false) = Finset.univ := by
      ext u; cases h : col u <;> simp [h]
    have := Finset.card_union_of_disjoint hd
    rw [hun, Finset.card_univ, Fintype.card_fin, hca, hcb] at this
    exact this.symm
  have hv : 2 ≤ v := by omega
  have hm_pos : 0 < m := by omega
  have ht_pos : 0 < t := by
    have : 1 ≤ 2 * m ^ (a * b) * (v.choose 2 + a * b + m ^ F.edgeFinset.card * (r * v * v) + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hm_pos _)) (by omega)
    omega
  refine hasRainbow_disjointCopies_of_hom_lb c F hv hr fun Y hYcard => ?_
  have hY_le : Y.card ≤ m := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin m)
  have hY_ge1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y.card)
  let G := colorSubgraph c Y
  have hreg : ∀ u : Fin n, (G.neighborFinset u).card = Y.card * t :=
    card_neighborFinset_colorSubgraph c Y
  have hhom_lb : (n : ℝ) ^ v * (((Y.card * t : ℕ) : ℝ) / n) ^ (a * b) ≤
      ((graphHoms F G).card : ℝ) := by
    rcases hpart with ⟨col, hcol_adj, hca, hcb⟩
    let eT := (Finset.univ.filter fun u => col u = true).equivFinOfCardEq hca
    let eF := (Finset.univ.filter fun u => col u = false).equivFinOfCardEq hcb
    let φ : Fin (a + b) → Fin v := fun i =>
      if h : i.val < a then (eT.symm ⟨i.val, h⟩).1 else (eF.symm ⟨i.val - a, by omega⟩).1
    have hφ_inj : Function.Injective φ := by
      intro i j hij
      by_cases hi : i.val < a <;> by_cases hj : j.val < a
      · dsimp [φ] at hij; rw [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (by simpa using congrArg Fin.val (eT.symm.injective (Subtype.ext hij)))
      · exfalso; dsimp [φ] at hij; rw [dif_pos hi, dif_neg hj] at hij
        have ht1 := (Finset.mem_filter.mp (eT.symm ⟨i.val, hi⟩).2).2
        have hf1 := (Finset.mem_filter.mp (eF.symm ⟨j.val - a, by omega⟩).2).2
        rw [hij] at ht1; rw [ht1] at hf1; cases hf1
      · exfalso; dsimp [φ] at hij; rw [dif_neg hi, dif_pos hj] at hij
        have hf1 := (Finset.mem_filter.mp (eF.symm ⟨i.val - a, by omega⟩).2).2
        have ht1 := (Finset.mem_filter.mp (eT.symm ⟨j.val, hj⟩).2).2
        rw [hij] at hf1; rw [hf1] at ht1; cases ht1
      · dsimp [φ] at hij; rw [dif_neg hi, dif_neg hj] at hij
        have := congrArg Fin.val (eF.symm.injective (Subtype.ext hij)); dsimp at this; exact Fin.ext (by omega)
    let φ_eq : Fin (a + b) ≃ Fin v :=
      Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hab_eq]⟩)
    have hbool : ∀ x : Fin v, col x = decide ((φ_eq.symm x).val < a) := by
      intro x
      have hx : φ (φ_eq.symm x) = x := φ_eq.apply_symm_apply x
      let idx := φ_eq.symm x
      change col x = decide (idx.val < a)
      by_cases hlt : idx.val < a
      · have hx' : (eT.symm ⟨idx.val, hlt⟩).1 = x := by
          change φ idx = x at hx; dsimp only [φ] at hx; rwa [dif_pos hlt] at hx
        rw [decide_eq_true hlt, ← hx']; exact (Finset.mem_filter.mp (eT.symm _).2).2
      · have hx' : (eF.symm ⟨idx.val - a, by omega⟩).1 = x := by
          change φ idx = x at hx; dsimp only [φ] at hx; rwa [dif_neg hlt] at hx
        rw [decide_eq_false hlt, ← hx']; exact (Finset.mem_filter.mp (eF.symm _).2).2
    have hle_hom : (graphHoms (graphKab a b) G).card ≤ (graphHoms F G).card :=
      Finset.card_le_card_of_injOn (fun f u => f (φ_eq.symm u))
        (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w huw =>
          (Finset.mem_filter.mp hf).2 _ _ (by
            change ((φ_eq.symm u).val < a) ≠ ((φ_eq.symm w).val < a)
            intro heq
            exact hcol_adj u w huw (by rw [hbool u, hbool w]; simp [heq]))⟩)
        (fun _ _ _ _ heq => by funext i; have := congrFun heq (φ_eq i); simpa using this)
    calc (n : ℝ) ^ v * (((Y.card * t : ℕ) : ℝ) / n) ^ (a * b)
        = (n : ℝ) ^ (a + b) * (((Y.card * t : ℕ) : ℝ) / n) ^ (a * b) := by rw [hab_eq]
      _ ≤ ((graphHoms (graphKab a b) G).card : ℝ) := card_hom_Kab_regular_ge G hreg ha hb
      _ ≤ ((graphHoms F G).card : ℝ) := by exact_mod_cast hle_hom
  have hgap_r : (F.edgeFinset.card.choose 2 : ℝ) * (m : ℝ) ^ (a * b - 2) + 1 ≤
      (Y.card : ℝ) ^ (a * b - 1) := by
    exact_mod_cast lt_of_lt_of_le hgap (Nat.pow_le_pow_left hYcard _)
  have hdens : (1 : ℝ) / (m : ℝ) ^ (a * b) ≤
      (Y.card : ℝ) ^ (a * b) / (m : ℝ) ^ (a * b) -
        (F.edgeFinset.card.choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 := by
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hm_eq : (m : ℝ) ^ 2 * (m : ℝ) ^ (a * b - 2) = (m : ℝ) ^ (a * b) := by
      rw [← pow_add]; congr 1; omega
    have hY_eq : (Y.card : ℝ) * (Y.card : ℝ) ^ (a * b - 1) = (Y.card : ℝ) ^ (a * b) := by
      conv_rhs => rw [show a * b = 1 + (a * b - 1) by omega, pow_add, pow_one]
    have hrew : (Y.card : ℝ) ^ (a * b) / (m : ℝ) ^ (a * b) -
        (F.edgeFinset.card.choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 =
        (Y.card : ℝ) * ((Y.card : ℝ) ^ (a * b - 1) -
          (F.edgeFinset.card.choose 2 : ℝ) * (m : ℝ) ^ (a * b - 2)) / (m : ℝ) ^ (a * b) := by
      have : (F.edgeFinset.card.choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 =
          (F.edgeFinset.card.choose 2 : ℝ) * (Y.card : ℝ) * (m : ℝ) ^ (a * b - 2) / (m : ℝ) ^ (a * b) := by
        rw [← hm_eq]; field_simp [hm_r.ne']
      rw [this, ← sub_div, mul_sub, hY_eq]; ring_nf
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [hgap_r, hY_ge1]
  have hlt := final_margin_contra hn hm_pos hv ht hY_le hdens (bernoulli_ratio_lb hn hm_pos ht_pos)
  exact_mod_cast (lt_of_lt_of_le hlt hhom_lb)

/-- **Theorem P1a (`r K_{a,b}` Exact Asymptotic Packing Law, `a, b ≥ 1, 2 ≤ a*b`):** -/
theorem hasBalancedRainbowPropertyAt_r_Kab {a b r m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hP2 : 2 ≤ a * b) (hr : 1 ≤ r)
    (hm_gt : (r - 1) * (a * b) < m)
    (hgap : (a * b).choose 2 * m ^ (a * b - 2) < (m - (r - 1) * (a * b)) ^ (a * b - 1)) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphKab a b)) m := by
  refine ⟨2 * m ^ (a * b) * ((a + b).choose 2 + a * b + m ^ (a * b) * (r * (a + b) * (a + b)) + 1),
    fun t ht c => ?_⟩
  have he : (graphKab a b).edgeFinset.card = a * b := card_edges_graphKab a b
  have hpart : ∃ col : Fin (a + b) → Bool, (∀ u w, (graphKab a b).Adj u w → col u ≠ col w) ∧
      (Finset.univ.filter fun u => col u = true).card = a ∧
      (Finset.univ.filter fun u => col u = false).card = b := by
    refine ⟨fun u => decide (u.val < a), ?_, ?_, ?_⟩
    · intro u w huw heq; exact huw (by simpa using heq)
    · have : (Finset.univ.filter fun u : Fin (a + b) => decide (u.val < a) = true).card =
          (Finset.univ : Finset (Fin a)).card :=
        Finset.card_bij (fun u hu => (⟨u.val, by simpa using (Finset.mem_filter.mp hu).2⟩ : Fin a))
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (congrArg (fun z : Fin a => z.val) h))
          (fun i _ => ⟨⟨i.val, by omega⟩, by simp [i.isLt], Fin.ext rfl⟩)
      simpa using this
    · have : (Finset.univ.filter fun u : Fin (a + b) => decide (u.val < a) = false).card =
          (Finset.univ : Finset (Fin b)).card :=
        Finset.card_bij (fun u hu => (⟨u.val - a, by
            have := by simpa using (Finset.mem_filter.mp hu).2
            have := u.isLt; omega⟩ : Fin b))
          (fun _ _ => Finset.mem_univ _)
          (fun u1 hu1 u2 hu2 h => by
            have h1 : ¬ u1.val < a := by simpa using (Finset.mem_filter.mp hu1).2
            have h2 : ¬ u2.val < a := by simpa using (Finset.mem_filter.mp hu2).2
            have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
          (fun i _ => ⟨⟨a + i.val, by omega⟩, by simp, Fin.ext (by dsimp; omega)⟩)
      simpa using this
  exact hasRainbow_r_bipartite_exact_asymptotic c (graphKab a b) hpart rfl ha hb hP2 hr
    (by rwa [he]) (by rwa [he]) (by rwa [he])

/-- **Theorem P1c Limit Corollary (`lim_{r → ∞} m₀(r F) / e(r F) = 1` for ALL bipartite `F`):**
For every bipartite graph `F` (`a, b ≥ 1, P = a * b ≥ 2`) and every rational `p / q > 1`,
for all sufficiently large `r`, `r F` has the balanced rainbow property at `m = ⌈(p / q) * r * e⌉`
(in fact every `m` with `q * m ≥ p * r * e` and `m` sufficiently large)! -/
theorem bipartite_packing_ratio_limit_one {v a b p q : ℕ}
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj]
    (hpart : ∃ col : Fin v → Bool, (∀ u w, F.Adj u w → col u ≠ col w) ∧
      (Finset.univ.filter fun u => col u = true).card = a ∧
      (Finset.univ.filter fun u => col u = false).card = b)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hP2 : 2 ≤ a * b)
    (he_pos : 1 ≤ F.edgeFinset.card) (hq : 1 ≤ q) (hpq : q < p) :
    ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
      ∀ m : ℕ, p * (r * F.edgeFinset.card) ≤ q * m →
        HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m := by
  let e := F.edgeFinset.card
  let P := a * b
  refine ⟨max 1 (e.choose 2 * p ^ (P - 1) * q / (p - q) ^ (P - 1) + 2), fun r hr m hqm => ?_⟩
  have hr1 : 1 ≤ r := le_trans (le_max_left _ _) hr
  have hge_y : (p - q) * m ≤ p * (m - (r - 1) * e) := by
    have h1 : q * ((r - 1) * e) ≤ q * m := by
      have ha_le : q * ((r - 1) * e) ≤ p * (r * e) :=
        Nat.mul_le_mul (le_of_lt hpq) (Nat.mul_le_mul_right e (Nat.sub_le r 1))
      exact ha_le.trans hqm
    have h2 : (r - 1) * e ≤ m := Nat.le_of_mul_le_mul_left h1 (by omega)
    have hqre : (p - q) * m = p * m - q * m := Nat.sub_mul p q m
    have hpre : p * (m - (r - 1) * e) = p * m - p * ((r - 1) * e) := Nat.mul_sub p m _
    rw [hqre, hpre]
    have hcomp : p * ((r - 1) * e) ≤ q * m :=
      (Nat.mul_le_mul_left p (Nat.mul_le_mul_right e (Nat.sub_le r 1))).trans hqm
    omega
  have hm_gt : (r - 1) * e < m := by
    have hm_pos : 0 < m :=
      Nat.pos_of_mul_pos_left (lt_of_lt_of_le (Nat.mul_pos (by omega) (Nat.mul_pos hr1 he_pos)) hqm)
    have : 0 < p * (m - (r - 1) * e) := lt_of_lt_of_le (Nat.mul_pos (by omega) hm_pos) hge_y
    have : 0 < m - (r - 1) * e := Nat.pos_of_mul_pos_left this
    omega
  have hm_big : e.choose 2 * p ^ (P - 1) < (p - q) ^ (P - 1) * m := by
    have hr_big : e.choose 2 * p ^ (P - 1) * q < (p - q) ^ (P - 1) * r := by
      have hrm := le_trans (le_max_right _ _) hr
      have hpos : 0 < (p - q) ^ (P - 1) := pow_pos (by omega) _
      have hdiv := Nat.div_add_mod (e.choose 2 * p ^ (P - 1) * q) ((p - q) ^ (P - 1))
      have hmod := Nat.mod_lt (e.choose 2 * p ^ (P - 1) * q) hpos
      have hle : (p - q) ^ (P - 1) * (e.choose 2 * p ^ (P - 1) * q / (p - q) ^ (P - 1) + 2) ≤
          (p - q) ^ (P - 1) * r := Nat.mul_le_mul_left _ hrm
      nlinarith
    have hqm_r : r ≤ q * m := by
      calc r ≤ p * (r * e) := by
            have h1 : 1 ≤ p * e := Nat.mul_pos (by omega) he_pos
            have := Nat.mul_le_mul_left r h1; linarith
        _ ≤ q * m := hqm
    have hmul : q * (e.choose 2 * p ^ (P - 1)) < q * ((p - q) ^ (P - 1) * m) := by
      calc q * (e.choose 2 * p ^ (P - 1)) = e.choose 2 * p ^ (P - 1) * q := by ring
        _ < (p - q) ^ (P - 1) * r := hr_big
        _ ≤ (p - q) ^ (P - 1) * (q * m) := Nat.mul_le_mul_left _ hqm_r
        _ = q * ((p - q) ^ (P - 1) * m) := by ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  refine ⟨2 * m ^ P * (v.choose 2 + P + m ^ e * (r * v * v) + 1), fun t ht c =>
    hasRainbow_r_bipartite_exact_asymptotic c F hpart rfl ha hb hP2 hr1 hm_gt ?_ ht⟩
  have hpow : (p - q) ^ (P - 1) * m ^ (P - 1) ≤ p ^ (P - 1) * (m - (r - 1) * e) ^ (P - 1) := by
    rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hge_y _
  have hm_sp : m ^ (P - 1) = m * m ^ (P - 2) := by
    conv_lhs => rw [show P - 1 = 1 + (P - 2) by omega, pow_add, pow_one]
  have hmul : e.choose 2 * p ^ (P - 1) * m ^ (P - 2) <
      p ^ (P - 1) * (m - (r - 1) * e) ^ (P - 1) := by
    calc e.choose 2 * p ^ (P - 1) * m ^ (P - 2)
        < (p - q) ^ (P - 1) * m * m ^ (P - 2) :=
          Nat.mul_lt_mul_of_pos_right hm_big (pow_pos (by omega) _)
      _ = (p - q) ^ (P - 1) * (m * m ^ (P - 2)) := by ring
      _ = (p - q) ^ (P - 1) * m ^ (P - 1) := by rw [← hm_sp]
      _ ≤ p ^ (P - 1) * (m - (r - 1) * e) ^ (P - 1) := hpow
  have hmul' : p ^ (P - 1) * (e.choose 2 * m ^ (P - 2)) <
      p ^ (P - 1) * (m - (r - 1) * e) ^ (P - 1) := by
    have heq : p ^ (P - 1) * (e.choose 2 * m ^ (P - 2)) =
        e.choose 2 * p ^ (P - 1) * m ^ (P - 2) := by ring
    rwa [heq]
  exact Nat.lt_of_mul_lt_mul_left hmul'

/-- **Theorem P1b (`r C_{2k}` Exact Asymptotic Slope-`1` Packing Law):**
For ALL `k ≥ 2, r ≥ 1` (`e = 2k`), whenever `m > (r - 1) * (2k)` and
`C(2k, 2) * m^{2k - 2} < (m - (r - 1) * (2k))^{2k - 1}`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphCycle (2 * k))) m`! -/
theorem hasBalancedRainbowPropertyAt_r_C2k {k r m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hm_gt : (r - 1) * (2 * k) < m)
    (hgap : (2 * k).choose 2 * m ^ (2 * k - 2) < (m - (r - 1) * (2 * k)) ^ (2 * k - 1)) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (graphCycle (2 * k))) m := by
  have he : (graphCycle (2 * k)).edgeFinset.card = 2 * k := by
    have hhand := (graphCycle (2 * k)).sum_degrees_eq_twice_card_edges
    have hdeg : ∀ u : Fin (2 * k), (graphCycle (2 * k)).degree u = 2 := by
      intro u; rw [SimpleGraph.degree]
      let u1 : Fin (2 * k) := ⟨(u.val + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      let u2 : Fin (2 * k) := ⟨(u.val + 2 * k - 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
      have hne12 : u1 ≠ u2 := by
        intro h; have := congrArg Fin.val h; dsimp [u1, u2] at this
        by_cases h0 : u.val = 0
        · rw [h0] at this; norm_num [Nat.mod_eq_of_lt (by omega : 1 < 2 * k),
            Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k)] at this; omega
        · by_cases hl : u.val = 2 * k - 1
          · rw [hl] at this
            rw [show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self,
                show 2 * k - 1 + 2 * k - 1 = 2 * k + (2 * k - 2) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
          · rw [Nat.mod_eq_of_lt (by omega),
                show u.val + 2 * k - 1 = 2 * k + (u.val - 1) by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega
      have hset : (graphCycle (2 * k)).neighborFinset u = {u1, u2} := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hne, h | h⟩
          · left; exact Fin.ext (by dsimp [u1]; exact h.symm)
          · right; apply Fin.ext; dsimp [u2]
            by_cases hv : v.val + 1 < 2 * k
            · rw [Nat.mod_eq_of_lt hv] at h
              rw [show u.val + 2 * k - 1 = 2 * k + v.val by omega, Nat.add_mod_left, Nat.mod_eq_of_lt v.isLt]
            · have hv' : v.val = 2 * k - 1 := by omega
              rw [hv', show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self] at h
              rw [← h, hv', zero_add, Nat.mod_eq_of_lt (by omega)]
        · rintro (rfl | rfl)
          · exact ⟨by intro h; have := congrArg Fin.val h; dsimp [u1] at this
                      by_cases hl : u.val + 1 < 2 * k
                      · rw [Nat.mod_eq_of_lt hl] at this; omega
                      · rw [show u.val + 1 = 2 * k by omega, Nat.mod_self] at this; omega,
                   Or.inl rfl⟩
          · refine ⟨by intro h; have := congrArg Fin.val h; dsimp [u2] at this
                       by_cases h0 : u.val = 0
                       · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k)] at this; omega
                       · rw [show u.val + 2 * k - 1 = 2 * k + (u.val - 1) by omega,
                             Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at this; omega,
                    Or.inr ?_⟩
            dsimp [u2]
            by_cases h0 : u.val = 0
            · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : 2 * k - 1 < 2 * k),
                  show 2 * k - 1 + 1 = 2 * k by omega, Nat.mod_self]
            · rw [show u.val + 2 * k - 1 = 2 * k + (u.val - 1) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (show u.val - 1 < 2 * k by omega),
                  show u.val - 1 + 1 = u.val by omega, Nat.mod_eq_of_lt u.isLt]
      rw [hset, Finset.card_pair hne12]
    simp [hdeg, Finset.sum_const, smul_eq_mul] at hhand; omega
  have hm_pos : 0 < m := by omega
  refine ⟨2 * m ^ (2 * k) * ((2 * k).choose 2 + 2 * k + m ^ (2 * k) * (r * (2 * k) * (2 * k)) + 1),
    fun t ht c => ?_⟩
  have ht_pos : 0 < t := by
    have : 1 ≤ 2 * m ^ (2 * k) * ((2 * k).choose 2 + 2 * k + m ^ (2 * k) * (r * (2 * k) * (2 * k)) + 1) :=
      Nat.mul_pos (Nat.mul_pos (by decide) (pow_pos hm_pos _)) (by omega)
    omega
  refine hasRainbow_disjointCopies_of_hom_lb c (graphCycle (2 * k)) (by omega) hr fun Y hYcard => ?_
  rw [he] at hYcard ⊢
  have hY_le : Y.card ≤ m := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin m)
  have hY_ge1 : (1 : ℝ) ≤ (Y.card : ℝ) := by exact_mod_cast (by omega : 1 ≤ Y.card)
  let G := colorSubgraph c Y
  have hcs := card_hom_evenCycle_regular_ge G (by omega : 0 < m * t + 1)
    (card_neighborFinset_colorSubgraph c Y) hk
  have hcs' : ((m * t + 1 : ℕ) : ℝ) ^ (2 * k) * (((Y.card * t : ℕ) : ℝ) / (m * t + 1 : ℕ)) ^ (2 * k) ≤
      ((graphHoms (graphCycle (2 * k)) G).card : ℝ) := by
    rw [div_pow, mul_div_cancel₀ _ (by positivity)]; exact hcs
  have hgap_r : ((2 * k).choose 2 : ℝ) * (m : ℝ) ^ (2 * k - 2) + 1 ≤ (Y.card : ℝ) ^ (2 * k - 1) := by
    exact_mod_cast lt_of_lt_of_le hgap (Nat.pow_le_pow_left hYcard _)
  have hdens : (1 : ℝ) / (m : ℝ) ^ (2 * k) ≤
      (Y.card : ℝ) ^ (2 * k) / (m : ℝ) ^ (2 * k) -
        ((2 * k).choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 := by
    have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have hm_eq : (m : ℝ) ^ 2 * (m : ℝ) ^ (2 * k - 2) = (m : ℝ) ^ (2 * k) := by
      rw [← pow_add]; congr 1; omega
    have hY_eq : (Y.card : ℝ) * (Y.card : ℝ) ^ (2 * k - 1) = (Y.card : ℝ) ^ (2 * k) := by
      conv_rhs => rw [show 2 * k = 1 + (2 * k - 1) by omega, pow_add, pow_one]
    have hrew : (Y.card : ℝ) ^ (2 * k) / (m : ℝ) ^ (2 * k) -
        ((2 * k).choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 =
        (Y.card : ℝ) * ((Y.card : ℝ) ^ (2 * k - 1) -
          ((2 * k).choose 2 : ℝ) * (m : ℝ) ^ (2 * k - 2)) / (m : ℝ) ^ (2 * k) := by
      have : ((2 * k).choose 2 : ℝ) * (Y.card : ℝ) / (m : ℝ) ^ 2 =
          ((2 * k).choose 2 : ℝ) * (Y.card : ℝ) * (m : ℝ) ^ (2 * k - 2) / (m : ℝ) ^ (2 * k) := by
        rw [← hm_eq]; field_simp [hm_r.ne']
      rw [this, ← sub_div, mul_sub, hY_eq]; ring_nf
    rw [hrew]; refine div_le_div_of_nonneg_right ?_ (by positivity)
    nlinarith [hgap_r, hY_ge1]
  have hlt := final_margin_contra (rfl : m * t + 1 = m * t + 1) hm_pos (by omega : 2 ≤ 2 * k)
    ht hY_le hdens (bernoulli_ratio_lb rfl hm_pos ht_pos)
  exact_mod_cast (lt_of_lt_of_le hlt hcs')

/-! ### 7. Main Theorem P2: Cliques `r K_k` (Additive Constant!) & General `χ`-Chromatic Packing -/

/-- Shared elementary Moon–Moser density lower bound for `K_χ` inside `colorSubgraph c Y`,
using explicit `mul_le_mul` (zero `gcongr`, zero `maxHeartbeats`). -/
private lemma clique_hom_density_lb {n m t χ r e : ℕ}
    (c : BalancedColoring n m t) (Y : Finset (Fin m))
    (hn : n = m * t + 1) (hχ : 3 ≤ χ) (hm_gt : (χ - 1) * e * (r - 1) < m)
    (hYcard : m - (r - 1) * e ≤ Y.card) (hχ_le_t : χ ≤ t) (ht_sq : χ * χ ≤ t) :
    (1 - 2 * ((χ : ℝ) * χ) / t) *
      ((((χ - 2).factorial * (m - (χ - 1) * e * (r - 1)) : ℕ) : ℝ) /
        (((χ - 1) ^ (χ - 2) * m : ℕ) : ℝ)) ≤
      ((graphHoms (⊤ : SimpleGraph (Fin χ)) (colorSubgraph c Y)).card : ℝ) / (n : ℝ) ^ χ := by
  let Δ := m - (χ - 1) * e * (r - 1)
  let D := (χ - 1) ^ (χ - 2) * m
  let X := m - Y.card
  have hm_pos : 0 < m := by omega
  have ht_pos : 0 < t := by omega
  have hn_pos : 0 < n := by omega
  have hY_le : Y.card ≤ m := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin m)
  have hX_le : X ≤ (r - 1) * e := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast Nat.mul_pos (pow_pos (by omega) (χ - 2)) hm_pos
  have hreg : ∀ u : Fin n, ((colorSubgraph c Y).neighborFinset u).card = Y.card * t :=
    card_neighborFinset_colorSubgraph c Y
  have hn_sub_d : n - Y.card * t = X * t + 1 := by
    have : Y.card + X = m := by omega
    have hmul : Y.card * t + X * t = m * t := by rw [← add_mul, this]
    omega
  have hmm_ratio : (((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ) ≤
      ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ :=
    moon_moser_ratio_lb (χ := χ) (m := m) (X := X) (Δ := Δ) (by omega) hm_pos (Nat.sub_le _ _) (by
      have h1 : (χ - 1) * X ≤ (χ - 1) * e * (r - 1) := by
        calc (χ - 1) * X ≤ (χ - 1) * ((r - 1) * e) := Nat.mul_le_mul_left _ hX_le
          _ = (χ - 1) * e * (r - 1) := by ring
      have h2 : (χ - 1) * e * (r - 1) + Δ = m := Nat.add_sub_cancel' (le_of_lt hm_gt)
      omega)
  have hfac_lb : ∀ j ∈ Finset.range χ,
      (t - χ) * (m - j * X) ≤ n - j * (n - Y.card * t) := by
    intro j hj
    have hj_lt : j < χ := Finset.mem_range.mp hj
    have hjX_le : j * X ≤ (χ - 1) * e * (r - 1) := by
      calc j * X ≤ (χ - 1) * ((r - 1) * e) := Nat.mul_le_mul (by omega) hX_le
        _ = (χ - 1) * e * (r - 1) := by ring
    have hmjX_ge1 : 1 ≤ m - j * X := by
      have : (χ - 1) * e * (r - 1) < m := hm_gt
      omega
    have hkj : j ≤ χ * (m - j * X) :=
      (le_of_lt hj_lt).trans (Nat.le_mul_of_pos_right χ hmjX_ge1)
    have hle_m : j * X ≤ m := hjX_le.trans (le_of_lt hm_gt)
    have h1 : (t - χ) * (m - j * X) = t * (m - j * X) - χ * (m - j * X) := Nat.sub_mul _ _ _
    have h2 : t * (m - j * X) = m * t - j * X * t := by
      rw [Nat.mul_comm t (m - j * X), Nat.sub_mul, Nat.mul_comm m t, Nat.mul_comm (j * X) t]
    have h3 : j * (n - Y.card * t) = j * X * t + j := by rw [hn_sub_d]; ring
    have h4 : j * X * t ≤ m * t := Nat.mul_le_mul_right t hle_m
    rw [h1, h2, h3, hn]
    omega
  have hprod_nat : (t - χ) ^ χ * ∏ j ∈ Finset.range χ, (m - j * X) ≤
      (graphHoms (⊤ : SimpleGraph (Fin χ)) (colorSubgraph c Y)).card := by
    calc (t - χ) ^ χ * ∏ j ∈ Finset.range χ, (m - j * X)
        = ∏ j ∈ Finset.range χ, ((t - χ) * (m - j * X)) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ ∏ j ∈ Finset.range χ, (n - j * (n - Y.card * t)) := Finset.prod_le_prod' hfac_lb
      _ ≤ _ := card_labeledCliques_regular_ge (colorSubgraph c Y) hreg χ
  have htχ_pow : (1 - (χ : ℝ) * χ / t) * (t : ℝ) ^ χ ≤ ((t - χ : ℕ) : ℝ) ^ χ := by
    have h1 : ((t - χ : ℕ) : ℝ) = (1 - (χ : ℝ) / t) * (t : ℝ) := by
      rw [Nat.cast_sub hχ_le_t]; field_simp [ht_r.ne']
    rw [h1, mul_pow]
    have hχt_le1 : (χ : ℝ) / t ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast hχ_le_t)
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(χ : ℝ) / t by rw [neg_div]; linarith) χ
    have hb' : 1 - (χ : ℝ) * χ / t ≤ (1 - (χ : ℝ) / t) ^ χ := by
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    exact mul_le_mul_of_nonneg_right hb' (pow_nonneg ht_r.le χ)
  have htn_pow : (1 - (χ : ℝ) / n) * ((n : ℝ) ^ χ / (m : ℝ) ^ χ) ≤ (t : ℝ) ^ χ := by
    have hn_r_eq : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have hbase : (1 - (1 : ℝ) / n) * ((n : ℝ) / m) ≤ (t : ℝ) := by
      rw [show (1 - (1 : ℝ) / n) * ((n : ℝ) / m) = ((n : ℝ) - 1) / m by field_simp [hn_r.ne', hm_r.ne'],
          show (n : ℝ) - 1 = (m : ℝ) * (t : ℝ) by linarith]
      field_simp [hm_r.ne']; exact le_rfl
    have hpow := pow_le_pow_left₀ (by
      apply mul_nonneg
      · rw [sub_nonneg, div_le_one hn_r]; exact_mod_cast (by omega : 1 ≤ n)
      · positivity) hbase χ
    rw [mul_pow, div_pow] at hpow
    have h1n_le1 : (1 : ℝ) / n ≤ 1 := (div_le_one hn_r).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 : ℝ) / n by rw [neg_div]; linarith) χ
    have hb' : 1 - (χ : ℝ) / n ≤ (1 - (1 : ℝ) / n) ^ χ := by
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    exact (mul_le_mul_of_nonneg_right hb' (by positivity)).trans hpow
  have hχt_nn : 0 ≤ 1 - (χ : ℝ) * χ / t := by
    have : (χ : ℝ) * χ / t ≤ 1 := (div_le_one ht_r).mpr (by exact_mod_cast ht_sq)
    linarith
  have hχn_nn : 0 ≤ 1 - (χ : ℝ) / n := by
    rw [sub_nonneg, div_le_one hn_r]
    exact_mod_cast (hχ_le_t.trans (by have := Nat.le_mul_of_pos_left t hm_pos; omega : t ≤ n))
  have h1_2 : 1 - 2 * ((χ : ℝ) * χ) / t ≤ (1 - (χ : ℝ) * χ / t) * (1 - (χ : ℝ) / n) := by
    have htn : (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by have := Nat.le_mul_of_pos_left t hm_pos; omega : t ≤ n)
    have hχχ : (χ : ℝ) ≤ (χ : ℝ) * χ := by
      exact_mod_cast Nat.le_mul_self χ
    have h1 : (χ : ℝ) / n ≤ (χ : ℝ) * χ / t :=
      (div_le_div_of_nonneg_left (Nat.cast_nonneg χ) ht_r htn).trans
        (div_le_div_of_nonneg_right hχχ ht_r.le)
    have hprod_nn : 0 ≤ (χ : ℝ) * χ / t * ((χ : ℝ) / n) := by positivity
    have h2x : 2 * ((χ : ℝ) * χ) / t = (χ : ℝ) * χ / t + (χ : ℝ) * χ / t := by ring
    have hexp : (1 - (χ : ℝ) * χ / t) * (1 - (χ : ℝ) / n) =
        1 - (χ : ℝ) * χ / t - (χ : ℝ) / n + (χ : ℝ) * χ / t * ((χ : ℝ) / n) := by ring
    linarith
  rw [le_div_iff₀ (pow_pos hn_r χ)]
  have hprod_r : ((t - χ : ℕ) : ℝ) ^ χ * ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) ≤
      ((graphHoms (⊤ : SimpleGraph (Fin χ)) (colorSubgraph c Y)).card : ℝ) := by
    exact_mod_cast hprod_nat
  have hstep1 := mul_le_mul h1_2 hmm_ratio (by positivity) (mul_nonneg hχt_nn hχn_nn)
  have hstep2 := mul_le_mul_of_nonneg_right hstep1 (pow_nonneg hn_r.le χ)
  have hstep3 := mul_le_mul_of_nonneg_left htn_pow hχt_nn
  have hstep4 := mul_le_mul_of_nonneg_right (hstep3.trans htχ_pow)
    (by positivity : (0 : ℝ) ≤ ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ))
  calc (1 - 2 * ((χ : ℝ) * χ) / t) * ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) * (n : ℝ) ^ χ
      ≤ (1 - (χ : ℝ) * χ / t) * (1 - (χ : ℝ) / n) *
          (((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ) * (n : ℝ) ^ χ := hstep2
    _ = (1 - (χ : ℝ) * χ / t) * ((1 - (χ : ℝ) / n) * ((n : ℝ) ^ χ / (m : ℝ) ^ χ)) *
          ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) := by ring
    _ ≤ ((t - χ : ℕ) : ℝ) ^ χ * ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) := hstep4
    _ ≤ _ := hprod_r

/-- **Theorem P2a (`r K_k` Additive-Constant Packing Law, ALL `k ≥ 3, r ≥ 1`):**
Whenever `m > (k - 1) * C(k, 2) * (r - 1)` and
`(k - 2)! * (m - (k - 1) * C(k, 2) * (r - 1)) > (k - 1)^{k - 2} * C(C(k, 2), 2)`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r K_k) m` holds! -/
theorem hasBalancedRainbowPropertyAt_r_Kk_additive_const {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hm_gt : (k - 1) * k.choose 2 * (r - 1) < m)
    (hgap : (k - 1) ^ (k - 2) * (k.choose 2).choose 2 <
      (k - 2).factorial * (m - (k - 1) * k.choose 2 * (r - 1))) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))) m := by
  let e := k.choose 2
  let Δ := m - (k - 1) * e * (r - 1)
  have he : (⊤ : SimpleGraph (Fin k)).edgeFinset.card = e := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
  have hm_pos : 0 < m := by omega
  let D_den := (k - 1) ^ (k - 2)
  have hD_den_pos : 0 < D_den := pow_pos (by omega) _
  have hmD_pos : 0 < m * D_den := Nat.mul_pos hm_pos hD_den_pos
  refine ⟨4 * m * D_den * (e + k * k + m ^ e * (r * k * k) + 1), fun t ht c => ?_⟩
  have h4mD : 4 ≤ 4 * m * D_den := by
    calc 4 = 4 * 1 := by ring
      _ ≤ 4 * (m * D_den) := Nat.mul_le_mul_left 4 hmD_pos
      _ = 4 * m * D_den := by ring
  have hkk_le_t : k * k ≤ t := by
    calc k * k ≤ 1 * (e + k * k + m ^ e * (r * k * k) + 1) := by omega
      _ ≤ (4 * m * D_den) * (e + k * k + m ^ e * (r * k * k) + 1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ t := ht
  have hk_le_t : k ≤ t := (Nat.le_mul_self k).trans hkk_le_t
  have ht_pos : 0 < t := lt_of_lt_of_le (by omega : 0 < k) hk_le_t
  let n := m * t + 1
  have hn_pos : 0 < n := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hDd_r : (0 : ℝ) < (D_den : ℝ) := by exact_mod_cast hD_den_pos
  refine hasRainbow_disjointCopies_of_hom_lb c (⊤ : SimpleGraph (Fin k)) (by omega) hr fun Y hYcard => ?_
  rw [he] at hYcard ⊢
  have hY_le : Y.card ≤ m := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin m)
  let X := m - Y.card
  have hX_le : X ≤ (r - 1) * e := by
    have hYc : m - (r - 1) * e ≤ Y.card := hYcard
    omega
  have hd_lb := clique_hom_density_lb c Y (rfl : n = m * t + 1) hk hm_gt hYcard hk_le_t hkk_le_t
  have hmm_ratio : (((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ) ≤
      ((∏ j ∈ Finset.range k, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ k :=
    moon_moser_ratio_lb (χ := k) (m := m) (X := X) (Δ := Δ) (by omega) hm_pos (Nat.sub_le _ _) (by
      have h1 : (k - 1) * X ≤ (k - 1) * e * (r - 1) := by
        calc (k - 1) * X ≤ (k - 1) * ((r - 1) * e) := Nat.mul_le_mul_left _ hX_le
          _ = (k - 1) * e * (r - 1) := by ring
      have h2 : (k - 1) * e * (r - 1) + Δ = m := Nat.add_sub_cancel' (le_of_lt hm_gt)
      omega)
  have hcoeff_le1 : (((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ) ≤ 1 := by
    refine hmm_ratio.trans ((div_le_one (pow_pos hm_r k)).mpr ?_)
    have hnat : ∏ j ∈ Finset.range k, (m - j * X) ≤ m ^ k := by
      calc _ ≤ ∏ _j ∈ Finset.range k, m := Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
        _ = m ^ k := by simp
    exact_mod_cast hnat
  have hhom_lb : (n : ℝ) ^ k * ((((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ) -
      2 * ((k : ℝ) * k) / t) ≤
      ((graphHoms (⊤ : SimpleGraph (Fin k)) (colorSubgraph c Y)).card : ℝ) := by
    have h1 := (le_div_iff₀ (pow_pos hn_r k)).mp hd_lb
    have hloss_nn : 0 ≤ 2 * ((k : ℝ) * k) / t := by positivity
    have hsub : (((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ) -
        2 * ((k : ℝ) * k) / t ≤
        (1 - 2 * ((k : ℝ) * k) / t) *
        ((((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ)) := by
      have hm1 := mul_le_mul_of_nonneg_left hcoeff_le1 hloss_nn
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsub (pow_nonneg hn_r.le k)
    linarith
  have hcoll_ub : (e.choose 2 : ℝ) * ((Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2)) ≤
      (n : ℝ) ^ k * ((e.choose 2 : ℝ) / m) := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ hm_r]; exact_mod_cast (by have := mul_comm t m; omega : t * m ≤ n)
    have ht2 : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ ht_r.le ht_le 2; rwa [div_pow] at this
    have hYr : (Y.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hY_le
    have hn_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) = (n : ℝ) ^ k := by
      rw [← pow_add]; congr 1; omega
    have hprod_le : (Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2) ≤
        (m : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (n : ℝ) ^ (k - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hYr ht2 (by positivity) hm_r.le) (by positivity)
    calc (e.choose 2 : ℝ) * ((Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (k - 2))
        ≤ (e.choose 2 : ℝ) * ((m : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (n : ℝ) ^ (k - 2)) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ k * ((e.choose 2 : ℝ) / m) := by
            rw [← hn_eq]; field_simp [hm_r.ne']
  have hgap_r : (1 : ℝ) / ((D_den * m : ℕ) : ℝ) ≤
      (((k - 2).factorial * Δ : ℕ) : ℝ) / ((D_den * m : ℕ) : ℝ) - (e.choose 2 : ℝ) / m := by
    have h1 : D_den * e.choose 2 + 1 ≤ (k - 2).factorial * Δ := hgap
    have h1r : (D_den : ℝ) * (e.choose 2 : ℝ) + 1 ≤ (((k - 2).factorial * Δ : ℕ) : ℝ) := by exact_mod_cast h1
    rw [show (((D_den * m : ℕ) : ℝ)) = (D_den : ℝ) * m by push_cast; ring,
        show (e.choose 2 : ℝ) / m = (D_den : ℝ) * (e.choose 2 : ℝ) / ((D_den : ℝ) * m) by
          field_simp [hDd_r.ne', hm_r.ne'], ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (mul_pos hDd_r hm_r).le
  have hYc : (Y.card.choose e : ℝ) ≤ (m : ℝ) ^ e := by
    exact_mod_cast (Nat.choose_le_pow Y.card e).trans (Nat.pow_le_pow_left hY_le e)
  have hloss : ((k.choose 2 : ℝ) + 2 * ((k : ℝ) * k) + (m : ℝ) ^ e * (r * k * k)) / t <
      (1 : ℝ) / ((D_den * m : ℕ) : ℝ) := by
    rw [div_lt_div_iff₀ ht_r (by positivity)]
    have ht_r' : (4 : ℝ) * (m : ℝ) * (D_den : ℝ) * ((e : ℝ) + k * k + (m : ℝ) ^ e * (r * k * k) + 1) ≤ (t : ℝ) := by
      exact_mod_cast ht
    have hnum_le : (e : ℝ) + 2 * ((k : ℝ) * k) + (m : ℝ) ^ e * (r * k * k) <
        4 * ((e : ℝ) + k * k + (m : ℝ) ^ e * (r * k * k) + 1) := by
      have : (0 : ℝ) ≤ (e : ℝ) + (m : ℝ) ^ e * (r * k * k) := by positivity
      have : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
      linarith
    have hmul := mul_lt_mul_of_pos_right hnum_le (mul_pos hDd_r hm_r)
    have hhe : (k.choose 2 : ℝ) = (e : ℝ) := rfl
    push_cast; rw [hhe]; linarith
  have htn_nk : (n : ℝ) ^ (k - 1) ≤ (n : ℝ) ^ k / t := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by have := Nat.le_mul_of_pos_left t hm_pos; omega : t ≤ n)
    rw [le_div_iff₀ ht_r]
    have hn_eq : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * (n : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
    rw [hn_eq]; exact mul_le_mul_of_nonneg_left ht_le (pow_nonneg hn_r.le (k - 1))
  have hstrict : ((k.choose 2 * n ^ (k - 1) + e.choose 2 * (Y.card * t ^ 2 * n ^ (k - 2)) +
      Y.card.choose e * (r * k * k * n ^ (k - 1)) : ℕ) : ℝ) <
      ((graphHoms (⊤ : SimpleGraph (Fin k)) (colorSubgraph c Y)).card : ℝ) := by
    push_cast
    have hsum_n : ((k.choose 2 : ℝ) + (m : ℝ) ^ e * (r * k * k)) * (n : ℝ) ^ (k - 1) ≤
        (n : ℝ) ^ k * (((k.choose 2 : ℝ) + (m : ℝ) ^ e * (r * k * k)) / t) := by
      calc _ ≤ ((k.choose 2 : ℝ) + (m : ℝ) ^ e * (r * k * k)) * ((n : ℝ) ^ k / t) :=
              mul_le_mul_of_nonneg_left htn_nk (by positivity)
        _ = _ := by ring
    have hYc_mul := mul_le_mul_of_nonneg_right hYc
      (by positivity : (0 : ℝ) ≤ (r : ℝ) * k * k * (n : ℝ) ^ (k - 1))
    have hdiff := mul_le_mul_of_nonneg_left hgap_r (pow_nonneg hn_r.le k)
    have hloss_mul := mul_lt_mul_of_pos_left hloss (pow_pos hn_r k)
    have hexp_l : (n : ℝ) ^ k * (((k.choose 2 : ℝ) + 2 * ((k : ℝ) * k) + (m : ℝ) ^ e * (r * k * k)) / t) =
        (n : ℝ) ^ k * (((k.choose 2 : ℝ) + (m : ℝ) ^ e * (r * k * k)) / t) +
        (n : ℝ) ^ k * (2 * ((k : ℝ) * k) / t) := by ring
    linarith
  exact_mod_cast hstrict

/-- **Theorem P2b (Universal `χ`-Chromatic Packing Law, ALL `χ ≥ 3, r ≥ 1`):**
For EVERY finite `χ`-chromatic graph `F` on `Fin v` with color-class sizes `a i ≥ 1`
(`P = ∏ a i`), whenever `m > (χ - 1) * e * (r - 1)` and
`C(e, 2) * ((χ - 1)^{χ - 2} * m)^P < m * ((χ - 2)! * (m - (χ - 1) * e * (r - 1)))^P`,
`HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m` holds! -/
theorem hasBalancedRainbowPropertyAt_r_general_chromatic {v χ r m : ℕ}
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (a : Fin χ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ, (∀ u w, F.Adj u w → col u ≠ col w) ∧
      ∀ i : Fin χ, (Finset.univ.filter fun u => col u = i).card = a i)
    (hχ : 3 ≤ χ) (ha : ∀ i : Fin χ, 1 ≤ a i) (hr : 1 ≤ r)
    (hm_gt : (χ - 1) * F.edgeFinset.card * (r - 1) < m)
    (hgap : F.edgeFinset.card.choose 2 * ((χ - 1) ^ (χ - 2) * m) ^ (∏ i : Fin χ, a i) <
      m * ((χ - 2).factorial * (m - (χ - 1) * F.edgeFinset.card * (r - 1))) ^ (∏ i : Fin χ, a i)) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r F) m := by
  let e := F.edgeFinset.card
  let P := ∏ i : Fin χ, a i
  let Δ := m - (χ - 1) * e * (r - 1)
  let D := (χ - 1) ^ (χ - 2) * m
  have hsum_a : ∑ i : Fin χ, a i = v := by
    rcases hpart with ⟨col, _, hca⟩
    calc ∑ i : Fin χ, a i
        = ∑ i : Fin χ, (Finset.univ.filter fun u : Fin v => col u = i).card :=
            Finset.sum_congr rfl fun i _ => (hca i).symm
      _ = (Finset.univ.biUnion fun i : Fin χ => Finset.univ.filter fun u : Fin v => col u = i).card := by
            rw [Finset.card_biUnion]
            intro i _ j _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro u h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ = v := by
            have : (Finset.univ.biUnion fun i : Fin χ => Finset.univ.filter fun u : Fin v => col u = i) =
                Finset.univ := by ext u; simp
            rw [this, Finset.card_univ, Fintype.card_fin]
  have hv : 2 ≤ v := by
    have : χ ≤ ∑ i : Fin χ, a i := by
      calc χ = ∑ _i : Fin χ, 1 := by simp
        _ ≤ ∑ i : Fin χ, a i := Finset.sum_le_sum fun i _ => ha i
    omega
  have hP_pos : 1 ≤ P := Finset.one_le_prod' fun i _ => ha i
  have hm_pos : 0 < m := by omega
  have hD_pos : 0 < D := Nat.mul_pos (pow_pos (by omega) _) hm_pos
  have hDP_pos : 0 < D ^ P := pow_pos hD_pos P
  have hmDP_pos : 0 < m * D ^ P := Nat.mul_pos hm_pos hDP_pos
  refine ⟨4 * m * D ^ P * (v.choose 2 + P * (χ * χ) + m ^ e * (r * v * v) + 1), fun t ht c => ?_⟩
  have h4mDP : 4 ≤ 4 * m * D ^ P := by
    calc 4 = 4 * 1 := by ring
      _ ≤ 4 * (m * D ^ P) := Nat.mul_le_mul_left 4 hmDP_pos
      _ = 4 * m * D ^ P := by ring
  have h2χ2_le_t : 2 * (χ * χ) ≤ t := by
    have h1 : χ * χ ≤ P * (χ * χ) := Nat.le_mul_of_pos_left _ hP_pos
    calc 2 * (χ * χ) ≤ 2 * (v.choose 2 + P * (χ * χ) + m ^ e * (r * v * v) + 1) := by omega
      _ ≤ (4 * m * D ^ P) * (v.choose 2 + P * (χ * χ) + m ^ e * (r * v * v) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ ≤ t := ht
  have hχ2_le_t : χ * χ ≤ t := by omega
  have hχ_le_t : χ ≤ t := (Nat.le_mul_self χ).trans hχ2_le_t
  have ht_pos : 0 < t := lt_of_lt_of_le (by omega : 0 < χ) hχ_le_t
  let n := m * t + 1
  have hn_pos : 0 < n := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hD_r : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  refine hasRainbow_disjointCopies_of_hom_lb c F hv hr fun Y hYcard => ?_
  have hY_le : Y.card ≤ m := (Finset.card_le_univ Y).trans_eq (Fintype.card_fin m)
  let X := m - Y.card
  have hX_le : X ≤ (r - 1) * e := by
    have hYc : m - (r - 1) * e ≤ Y.card := hYcard
    omega
  let G := colorSubgraph c Y
  have hbase_dens := clique_hom_density_lb c Y (rfl : n = m * t + 1) hχ hm_gt hYcard hχ_le_t hχ2_le_t
  have hmm_ratio : (((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ) ≤
      ((∏ j ∈ Finset.range χ, (m - j * X) : ℕ) : ℝ) / (m : ℝ) ^ χ :=
    moon_moser_ratio_lb (χ := χ) (m := m) (X := X) (Δ := Δ) (by omega) hm_pos (Nat.sub_le _ _) (by
      have h1 : (χ - 1) * X ≤ (χ - 1) * e * (r - 1) := by
        calc (χ - 1) * X ≤ (χ - 1) * ((r - 1) * e) := Nat.mul_le_mul_left _ hX_le
          _ = (χ - 1) * e * (r - 1) := by ring
      have h2 : (χ - 1) * e * (r - 1) + Δ = m := Nat.add_sub_cancel' (le_of_lt hm_gt)
      omega)
  have h2χ_le1 : 2 * ((χ : ℝ) * χ) / t ≤ 1 :=
    (div_le_one ht_r).mpr (by exact_mod_cast h2χ2_le_t)
  have hratio_le1 : ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P ≤ 1 := by
    refine pow_le_one₀ (by positivity) (hmm_ratio.trans ((div_le_one (pow_pos hm_r χ)).mpr ?_))
    have hnat : ∏ j ∈ Finset.range χ, (m - j * X) ≤ m ^ χ := by
      calc _ ≤ ∏ _j ∈ Finset.range χ, m := Finset.prod_le_prod' fun _ _ => Nat.sub_le _ _
        _ = m ^ χ := by simp
    exact_mod_cast hnat
  have hdep_le_hom : (depMultipartiteHoms G a).card ≤ (graphHoms F G).card := by
    rcases hpart with ⟨col, hcol_adj, hca⟩
    let eqv (i : Fin χ) := (Finset.univ.filter fun u : Fin v => col u = i).equivFinOfCardEq (hca i)
    let ψ : Fin v → (Σ i : Fin χ, Fin (a i)) := fun u =>
      ⟨col u, eqv (col u) ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩⟩
    have hψ_inj : Function.Injective ψ := fun u₁ u₂ h => by
      have hc : col u₁ = col u₂ := congrArg Sigma.fst h
      have hval : (eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val =
          (eqv (col u₂) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩).val :=
        congrArg (fun s : Σ i : Fin χ, Fin (a i) => s.2.val) h
      have heq_f : ∀ (i j : Fin χ) (hij : i = j) (h1 : col u₁ = i) (h2 : col u₂ = j),
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv j ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩⟩).val →
          (eqv i ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩).val =
          (eqv i ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.trans hij.symm⟩⟩).val :=
        fun i j hij h1 h2 hv => by subst hij; exact hv
      have hs : eqv (col u₁) ⟨u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ =
          eqv (col u₁) ⟨u₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc.symm⟩⟩ :=
        Fin.ext (heq_f (col u₁) (col u₂) hc rfl rfl hval)
      exact congrArg Subtype.val ((eqv (col u₁)).injective hs)
    have hψ_bij : Function.Bijective ψ :=
      (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by simp [Fintype.card_sigma, hsum_a]⟩
    let ψ_eq := Equiv.ofBijective ψ hψ_bij
    refine Finset.card_le_card_of_injOn (fun f u => f (ψ u).1 (ψ u).2)
      (fun f hf => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w huw =>
        (Finset.mem_filter.mp hf).2 (col u) (col w) (hcol_adj u w huw) _ _⟩)
      (fun f₁ _ f₂ _ heq => by
        funext i x
        have := congrFun heq (ψ_eq.symm ⟨i, x⟩)
        have hback : ψ (ψ_eq.symm ⟨i, x⟩) = ⟨i, x⟩ := ψ_eq.apply_symm_apply ⟨i, x⟩
        change f₁ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 =
          f₂ (ψ (ψ_eq.symm ⟨i, x⟩)).1 (ψ (ψ_eq.symm ⟨i, x⟩)).2 at this
        rw [hback] at this; exact this)
  have hhom_lb : (n : ℝ) ^ v * (((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P -
      2 * (P : ℝ) * ((χ : ℝ) * χ) / t) ≤ ((graphHoms F G).card : ℝ) := by
    have hbernP : 1 - 2 * (P : ℝ) * ((χ : ℝ) * χ) / t ≤ (1 - 2 * ((χ : ℝ) * χ) / t) ^ P := by
      have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(2 * ((χ : ℝ) * χ) / t) by linarith) P
      simpa [sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc, div_eq_mul_inv] using hb
    have hpow := pow_le_pow_left₀ (by
      have : 0 ≤ 1 - 2 * ((χ : ℝ) * χ) / t := by linarith
      exact mul_nonneg this (by positivity)) hbase_dens P
    rw [mul_pow] at hpow
    have hdep := depMultipartite_density_ge G hn_pos a ha
    rw [hsum_a] at hdep
    have hd_le_r : ((depMultipartiteHoms G a).card : ℝ) ≤ ((graphHoms F G).card : ℝ) := by
      exact_mod_cast hdep_le_hom
    have hcomb : ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P -
        2 * (P : ℝ) * ((χ : ℝ) * χ) / t ≤
        ((graphHoms F G).card : ℝ) / (n : ℝ) ^ v := by
      have hm1 := mul_le_mul_of_nonneg_left hratio_le1 (show (0 : ℝ) ≤ 2 * (P : ℝ) * ((χ : ℝ) * χ) / t by positivity)
      calc _ ≤ (1 - 2 * (P : ℝ) * ((χ : ℝ) * χ) / t) *
              ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P := by linarith
        _ ≤ (1 - 2 * ((χ : ℝ) * χ) / t) ^ P *
              ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P :=
              mul_le_mul_of_nonneg_right hbernP (by positivity)
        _ ≤ (((graphHoms (⊤ : SimpleGraph (Fin χ)) G).card : ℝ) / (n : ℝ) ^ χ) ^ P := hpow
        _ ≤ ((depMultipartiteHoms G a).card : ℝ) / (n : ℝ) ^ v := hdep
        _ ≤ ((graphHoms F G).card : ℝ) / (n : ℝ) ^ v :=
              div_le_div_of_nonneg_right hd_le_r (by positivity)
    have hm := (le_div_iff₀ (pow_pos hn_r v)).mp hcomb
    linarith
  have hcoll_ub : (e.choose 2 : ℝ) * ((Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (v - 2)) ≤
      (n : ℝ) ^ v * ((e.choose 2 : ℝ) / m) := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) / m := by
      rw [le_div_iff₀ hm_r]; exact_mod_cast (by have := mul_comm t m; omega : t * m ≤ n)
    have ht2 : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ ht_r.le ht_le 2; rwa [div_pow] at this
    have hYr : (Y.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hY_le
    have hn_eq : (n : ℝ) ^ 2 * (n : ℝ) ^ (v - 2) = (n : ℝ) ^ v := by
      rw [← pow_add]; congr 1; omega
    have hprod_le : (Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (v - 2) ≤
        (m : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (n : ℝ) ^ (v - 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hYr ht2 (by positivity) hm_r.le) (by positivity)
    calc (e.choose 2 : ℝ) * ((Y.card : ℝ) * (t : ℝ) ^ 2 * (n : ℝ) ^ (v - 2))
        ≤ (e.choose 2 : ℝ) * ((m : ℝ) * ((n : ℝ) ^ 2 / (m : ℝ) ^ 2) * (n : ℝ) ^ (v - 2)) :=
            mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg _)
      _ = (n : ℝ) ^ v * ((e.choose 2 : ℝ) / m) := by
            rw [← hn_eq]; field_simp [hm_r.ne']
  have hgap_r : (1 : ℝ) / ((m : ℝ) * (D : ℝ) ^ P) ≤
      ((((χ - 2).factorial * Δ : ℕ) : ℝ) / (D : ℝ)) ^ P - (e.choose 2 : ℝ) / m := by
    have h1 : e.choose 2 * D ^ P + 1 ≤ m * ((χ - 2).factorial * Δ) ^ P := hgap
    have h1r : (e.choose 2 : ℝ) * (D : ℝ) ^ P + 1 ≤ (m : ℝ) * (((χ - 2).factorial * Δ : ℕ) : ℝ) ^ P := by
      exact_mod_cast h1
    rw [div_pow, show (((χ - 2).factorial * Δ : ℕ) : ℝ) ^ P / (D : ℝ) ^ P =
        (m : ℝ) * (((χ - 2).factorial * Δ : ℕ) : ℝ) ^ P / ((m : ℝ) * (D : ℝ) ^ P) by
          field_simp [hm_r.ne', (pow_pos hD_r P).ne'],
      show (e.choose 2 : ℝ) / m = (e.choose 2 : ℝ) * (D : ℝ) ^ P / ((m : ℝ) * (D : ℝ) ^ P) by
          field_simp [hm_r.ne', (pow_pos hD_r P).ne'], ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hYc : (Y.card.choose e : ℝ) ≤ (m : ℝ) ^ e := by
    exact_mod_cast (Nat.choose_le_pow Y.card e).trans (Nat.pow_le_pow_left hY_le e)
  have hloss : ((v.choose 2 : ℝ) + 2 * (P : ℝ) * ((χ : ℝ) * χ) + (m : ℝ) ^ e * (r * v * v)) / t <
      (1 : ℝ) / ((m : ℝ) * (D : ℝ) ^ P) := by
    rw [div_lt_div_iff₀ ht_r (by positivity)]
    have ht_r' : (4 : ℝ) * (m : ℝ) * (D : ℝ) ^ P *
        ((v.choose 2 : ℝ) + (P : ℝ) * ((χ : ℝ) * χ) + (m : ℝ) ^ e * (r * v * v) + 1) ≤ (t : ℝ) := by
      exact_mod_cast ht
    have hnum_le : (v.choose 2 : ℝ) + 2 * (P : ℝ) * ((χ : ℝ) * χ) + (m : ℝ) ^ e * (r * v * v) <
        4 * ((v.choose 2 : ℝ) + (P : ℝ) * ((χ : ℝ) * χ) + (m : ℝ) ^ e * (r * v * v) + 1) := by
      have : (0 : ℝ) ≤ (v.choose 2 : ℝ) + (m : ℝ) ^ e * (r * v * v) := by positivity
      have : (0 : ℝ) ≤ (P : ℝ) * ((χ : ℝ) * χ) := by positivity
      linarith
    have hmul := mul_lt_mul_of_pos_right hnum_le (mul_pos hm_r (pow_pos hD_r P))
    linarith
  have htn_nv : (n : ℝ) ^ (v - 1) ≤ (n : ℝ) ^ v / t := by
    have ht_le : (t : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by have := Nat.le_mul_of_pos_left t hm_pos; omega : t ≤ n)
    rw [le_div_iff₀ ht_r]
    have hn_eq : (n : ℝ) ^ v = (n : ℝ) ^ (v - 1) * (n : ℝ) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ]
    rw [hn_eq]; exact mul_le_mul_of_nonneg_left ht_le (pow_nonneg hn_r.le (v - 1))
  have hstrict : ((v.choose 2 * n ^ (v - 1) + e.choose 2 * (Y.card * t ^ 2 * n ^ (v - 2)) +
      Y.card.choose e * (r * v * v * n ^ (v - 1)) : ℕ) : ℝ) <
      ((graphHoms F G).card : ℝ) := by
    push_cast
    have hsum_n : ((v.choose 2 : ℝ) + (m : ℝ) ^ e * (r * v * v)) * (n : ℝ) ^ (v - 1) ≤
        (n : ℝ) ^ v * (((v.choose 2 : ℝ) + (m : ℝ) ^ e * (r * v * v)) / t) := by
      calc _ ≤ ((v.choose 2 : ℝ) + (m : ℝ) ^ e * (r * v * v)) * ((n : ℝ) ^ v / t) :=
              mul_le_mul_of_nonneg_left htn_nv (by positivity)
        _ = _ := by ring
    have hYc_mul := mul_le_mul_of_nonneg_right hYc
      (by positivity : (0 : ℝ) ≤ (r : ℝ) * v * v * (n : ℝ) ^ (v - 1))
    have hdiff := mul_le_mul_of_nonneg_left hgap_r (pow_nonneg hn_r.le v)
    have hloss_mul := mul_lt_mul_of_pos_left hloss (pow_pos hn_r v)
    have hexp_l : (n : ℝ) ^ v * (((v.choose 2 : ℝ) + 2 * (P : ℝ) * ((χ : ℝ) * χ) + (m : ℝ) ^ e * (r * v * v)) / t) =
        (n : ℝ) ^ v * (((v.choose 2 : ℝ) + (m : ℝ) ^ e * (r * v * v)) / t) +
        (n : ℝ) ^ v * (2 * (P : ℝ) * ((χ : ℝ) * χ) / t) := by ring
    linarith
  exact_mod_cast hstrict

/-- **Concrete Corollary (`r K_4` for ALL `r ≥ 1`):** `m ≥ 18r + 50`! -/
theorem hasBalancedRainbowPropertyAt_r_K4_18r_add_50 {r m : ℕ} (hr : 1 ≤ r) (hm : 18 * r + 50 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))) m :=
  hasBalancedRainbowPropertyAt_r_Kk_additive_const (k := 4) (by decide) hr
    (by change 3 * 6 * (r - 1) < m; omega)
    (by change 3 ^ 2 * 15 < 2 * (m - 3 * 6 * (r - 1)); omega)

/-- **Concrete Corollary (`r K_5` for ALL `r ≥ 1`):** `m ≥ 40r + 441`! -/
theorem hasBalancedRainbowPropertyAt_r_K5_40r_add_441 {r m : ℕ} (hr : 1 ≤ r) (hm : 40 * r + 441 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))) m :=
  hasBalancedRainbowPropertyAt_r_Kk_additive_const (k := 5) (by decide) hr
    (by change 4 * 10 * (r - 1) < m; omega)
    (by change 4 ^ 3 * 45 < 6 * (m - 4 * 10 * (r - 1)); omega)

/-! ### 8. Direct DeepMind `FormalConjectures` `TopEdgeLabeling` Bridges -/

/-- Direct `FormalConjectures` bridge for `r K_{a,b}`. -/
theorem fc_hasRainbow_r_Kab {a b r m : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hP2 : 2 ≤ a * b) (hr : 1 ≤ r)
    (hm_gt : (r - 1) * (a * b) < m)
    (hgap : (a * b).choose 2 * m ^ (a * b - 2) < (m - (r - 1) * (a * b)) ^ (a * b - 1)) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (graphKab a b)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_Kab ha hb hP2 hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- Direct `FormalConjectures` bridge for `r C_{2k}`. -/
theorem fc_hasRainbow_r_C2k {k r m : ℕ}
    (hk : 2 ≤ k) (hr : 1 ≤ r)
    (hm_gt : (r - 1) * (2 * k) < m)
    (hgap : (2 * k).choose 2 * m ^ (2 * k - 2) < (m - (r - 1) * (2 * k)) ^ (2 * k - 1)) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (graphCycle (2 * k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_C2k hk hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- Direct `FormalConjectures` bridge for `r K_k` (additive constant slack). -/
theorem fc_hasRainbow_r_Kk_additive_const {k r m : ℕ}
    (hk : 3 ≤ k) (hr : 1 ≤ r)
    (hm_gt : (k - 1) * k.choose 2 * (r - 1) < m)
    (hgap : (k - 1) ^ (k - 2) * (k.choose 2).choose 2 <
      (k - 2).factorial * (m - (k - 1) * k.choose 2 * (r - 1))) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin k))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_Kk_additive_const hk hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- Direct `FormalConjectures` bridge for `r K_4` at `m ≥ 18r + 50`. -/
theorem fc_hasRainbow_r_K4_18r_add_50 {r m : ℕ} (hr : 1 ≤ r) (hm : 18 * r + 50 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 4))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K4_18r_add_50 hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- Direct `FormalConjectures` bridge for `r K_5` at `m ≥ 40r + 441`. -/
theorem fc_hasRainbow_r_K5_40r_add_441 {r m : ℕ} (hr : 1 ≤ r) (hm : 40 * r + 441 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r (⊤ : SimpleGraph (Fin 5))).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_K5_40r_add_441 hr hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

/-- Direct `FormalConjectures` bridge for general `χ`-chromatic `r F`. -/
theorem fc_hasRainbow_r_general_chromatic {v χ r m : ℕ}
    (F : SimpleGraph (Fin v)) [DecidableRel F.Adj] (a : Fin χ → ℕ)
    (hpart : ∃ col : Fin v → Fin χ, (∀ u w, F.Adj u w → col u ≠ col w) ∧
      ∀ i : Fin χ, (Finset.univ.filter fun u => col u = i).card = a i)
    (hχ : 3 ≤ χ) (ha : ∀ i : Fin χ, 1 ≤ a i) (hr : 1 ≤ r)
    (hm_gt : (χ - 1) * F.edgeFinset.card * (r - 1) < m)
    (hgap : F.edgeFinset.card.choose 2 * ((χ - 1) ^ (χ - 2) * m) ^ (∏ i : Fin χ, a i) <
      m * ((χ - 2).factorial * (m - (χ - 1) * F.edgeFinset.card * (r - 1))) ^ (∏ i : Fin χ, a i)) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCopies r F).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_r_general_chromatic F a hpart hχ ha hr hm_gt hgap with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by omega) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by omega) rfl C hbal))⟩

end Erdos811.UniversalPackingLaw
