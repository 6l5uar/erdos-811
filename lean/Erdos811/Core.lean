import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Positivity

namespace Erdos811

open Finset

/-!
# Core Definitions, Greedy Forest Extension, and Theorem A (Rainbow $K_3$)

This file establishes the foundational definitions for Erdős Problem #811:
- `BalancedColoring n m t`: symmetric $m$-edge-coloring of $K_n$ where every vertex
  has exact degree $t$ in every color (hence $n = mt + 1$).
- `IsRainbowEmbedding`, `HasRainbow`, `HasBalancedRainbowProperty`, and concrete template graphs.
- The **Greedy Forest-Extension Lemma** (2-core reduction with threshold $t \ge v(H) - 1$).
- **Theorem A**: the exact integer identity
  `orderedRainbowTri c = m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) + 2 * orderedMonoTri c`,
  forcing a rainbow $K_3$ for all $m \ge 3$ and $t \ge 1$.
-/

/-- A balanced $m$-edge-coloring of $K_n$ with exact color-degree $t$ at every vertex. -/
structure BalancedColoring (n m t : ℕ) where
  color : Fin n → Fin n → Fin m
  symm : ∀ u v, color u v = color v u
  deg_eq : ∀ u (col : Fin m), (Finset.univ.filter (fun v => v ≠ u ∧ color u v = col)).card = t

namespace BalancedColoring

variable {n m t : ℕ}

/-- The set of neighbors of `u` joined to `u` by an edge of color `col`. -/
def colorNeighbors (c : BalancedColoring n m t) (u : Fin n) (col : Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun v => v ≠ u ∧ c.color u v = col)

lemma mem_colorNeighbors {c : BalancedColoring n m t} {u v : Fin n} {col : Fin m} :
    v ∈ c.colorNeighbors u col ↔ v ≠ u ∧ c.color u v = col := by
  simp [colorNeighbors]

lemma card_colorNeighbors (c : BalancedColoring n m t) (u : Fin n) (col : Fin m) :
    (c.colorNeighbors u col).card = t :=
  c.deg_eq u col

lemma not_mem_colorNeighbors_self (c : BalancedColoring n m t) (u : Fin n) (col : Fin m) :
    u ∉ c.colorNeighbors u col := by
  simp [colorNeighbors]

/-- Every nonempty balanced $m$-coloring with degree $t$ has exact order $n = mt + 1$. -/
theorem order_eq (c : BalancedColoring n m t) (hn : 0 < n) : n = m * t + 1 := by
  let u0 : Fin n := ⟨0, hn⟩
  have hpart : (Finset.univ.erase u0) =
      Finset.univ.biUnion (fun col : Fin m => c.colorNeighbors u0 col) := by
    ext v
    simp only [mem_erase, mem_univ, and_true, mem_biUnion, true_and, mem_colorNeighbors]
    constructor
    · intro hne
      exact ⟨c.color u0 v, hne, rfl⟩
    · rintro ⟨_, hne, _⟩
      exact hne
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin m))
      (fun col => c.colorNeighbors u0 col) := by
    intro col1 _ col2 _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [mem_colorNeighbors] at hv1 hv2
    exact hne (hv1.2.symm.trans hv2.2)
  have hcard : (Finset.univ.erase u0).card = ∑ col : Fin m, (c.colorNeighbors u0 col).card := by
    rw [hpart, Finset.card_biUnion hdisj]
  simp only [Finset.card_erase_of_mem (Finset.mem_univ u0), Finset.card_univ, Fintype.card_fin,
    card_colorNeighbors, Finset.sum_const, smul_eq_mul] at hcard
  omega

/-- Handshaking lemma on color 0: `n * t` is even whenever `m > 0`. -/
theorem even_mul_t (c : BalancedColoring n m t) (hm : 0 < m) : Even (n * t) := by
  let c0 : Fin m := ⟨0, hm⟩
  let G0 : SimpleGraph (Fin n) := {
    Adj := fun u v => u ≠ v ∧ c.color u v = c0
    symm := ⟨fun u v ⟨hne, hcol⟩ => ⟨hne.symm, by rw [c.symm]; exact hcol⟩⟩
    loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩
  }
  let _ : DecidableRel G0.Adj := fun u v => inferInstanceAs (Decidable (u ≠ v ∧ c.color u v = c0))
  have hdeg : ∀ u : Fin n, G0.degree u = t := by
    intro u
    rw [SimpleGraph.degree]
    have hset : G0.neighborFinset u = c.colorNeighbors u c0 := by
      ext v
      simp only [SimpleGraph.mem_neighborFinset, mem_colorNeighbors, G0]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
    rw [hset, card_colorNeighbors]
  have hhand := G0.sum_degrees_eq_twice_card_edges
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  exact ⟨G0.edgeFinset.card, by omega⟩

/-- Parity admissibility: when `m` is even (so `n = mt + 1` is odd), `t` must be even. -/
theorem even_t_of_even_m (c : BalancedColoring n m t) (hn : 0 < n) (hm : 0 < m)
    (heven : Even m) : Even t := by
  have hnt := c.even_mul_t hm
  have hord := c.order_eq hn
  rcases heven with ⟨k, hk⟩
  rcases hnt with ⟨r, hr⟩
  rw [hord, hk] at hr
  have : Even ((k + k) * t * t + t) := ⟨r, by nlinarith⟩
  have h1 : Even ((k + k) * t * t) := ⟨k * t * t, by ring⟩
  exact (Nat.even_add.mp this).mp h1

end BalancedColoring

/-! ### Rainbow Embeddings and Concrete Graphs -/

/-- An injective map `f : Fin k ↪ Fin n` is a rainbow embedding of `H` in `c` if
distinct undirected edges of `H` receive distinct colors. -/
def IsRainbowEmbedding {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) (f : Fin k ↪ Fin n) : Prop :=
  ∀ ⦃u₁ v₁ u₂ v₂ : Fin k⦄, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
    c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) →
    s(u₁, v₁) = s(u₂, v₂)

/-- `c` contains a rainbow copy of `H`. -/
def HasRainbow {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) : Prop :=
  ∃ f : Fin k ↪ Fin n, IsRainbowEmbedding c H f

/-- Erdős Problem #811 property for a finite graph `H` with `m = e(H)` edges. -/
def HasBalancedRainbowProperty {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    ∀ c : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t, HasRainbow c H

/-- Helper to construct a `SimpleGraph (Fin k)` from a symmetric irreflexive boolean relation. -/
def mkGraph {k : ℕ} (r : Fin k → Fin k → Bool)
    (hsym : ∀ u v, r u v = r v u) (hirr : ∀ u, r u u = false) : SimpleGraph (Fin k) where
  Adj u v := r u v = true
  symm := ⟨fun u v h => by rw [hsym]; exact h⟩
  loopless := ⟨fun u h => by rw [hirr] at h; cases h⟩

instance mkGraphDecidable {k : ℕ} (r : Fin k → Fin k → Bool)
    (hsym : ∀ u v, r u v = r v u) (hirr : ∀ u, r u u = false) :
    DecidableRel (mkGraph r hsym hirr).Adj :=
  fun u v => inferInstanceAs (Decidable (r u v = true))

/-- Helper: build an undirected graph on `Fin k` from a list of undirected pairs `(a, b)`. -/
def adjOfEdges (k : ℕ) (es : List (ℕ × ℕ)) (u v : Fin k) : Bool :=
  u.val != v.val && es.any (fun e => (e.1 == u.val && e.2 == v.val) || (e.1 == v.val && e.2 == u.val))

lemma adjOfEdges_symm (k : ℕ) (es : List (ℕ × ℕ)) (u v : Fin k) :
    adjOfEdges k es u v = adjOfEdges k es v u := by
  unfold adjOfEdges
  by_cases h : u.val = v.val
  · simp [h]
  · have h1 : (u.val != v.val) = true := by simp [h]
    have h2 : (v.val != u.val) = true := by simp [Ne.symm h]
    rw [h1, h2, Bool.true_and, Bool.true_and]
    congr 1
    funext e
    exact Bool.or_comm _ _

lemma adjOfEdges_irr (k : ℕ) (es : List (ℕ × ℕ)) (u : Fin k) :
    adjOfEdges k es u u = false := by
  simp [adjOfEdges]

abbrev graphOfEdges (k : ℕ) (es : List (ℕ × ℕ)) : SimpleGraph (Fin k) :=
  mkGraph (adjOfEdges k es) (adjOfEdges_symm k es) (adjOfEdges_irr k es)

/-- Complete graph $K_3$ on `Fin 3`. -/
abbrev graphK3 : SimpleGraph (Fin 3) := graphOfEdges 3 [(0, 1), (0, 2), (1, 2)]

/-- 4-cycle $C_4$ on `Fin 4`: edges `0-1-2-3-0`. -/
abbrev graphC4 : SimpleGraph (Fin 4) := graphOfEdges 4 [(0, 1), (1, 2), (2, 3), (3, 0)]

/-- Diamond graph $K_4^-$ on `Fin 4`: $K_4$ minus edge `(2, 3)`. -/
abbrev graphK4Minus : SimpleGraph (Fin 4) :=
  graphOfEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]

/-- Complete graph $K_4$ on `Fin 4`. -/
abbrev graphK4 : SimpleGraph (Fin 4) :=
  graphOfEdges 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- 5-cycle $C_5$ on `Fin 5`: edges `0-1-2-3-4-0`. -/
abbrev graphC5 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]

/-- House graph on `Fin 5`: 4-cycle `0-1-2-3-0` plus triangle roof `0-4-1`. -/
abbrev graphHouse : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (1, 4)]

/-- Complete bipartite graph $K_{2,3}$ on `Fin 5`: parts `{0, 1}` and `{2, 3, 4}`. -/
abbrev graphK23 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)]

/-- 6-cycle $C_6$ on `Fin 6`: edges `0-1-2-3-4-5-0`. -/
abbrev graphC6 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)]

/-- Two vertex-disjoint triangles $2K_3$ on `Fin 6`: `{0,1,2}` and `{3,4,5}`. -/
abbrev graph2K3 : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5)]

/-- Bowtie graph on `Fin 5`: two triangles `{0,1,2}` and `{0,3,4}` sharing vertex `0`. -/
abbrev graphBowtie : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4)]

/-- Complete tripartite graph $K_{a,a,a}$ on `Fin (3 * a)`. -/
def graphKaaa (a : ℕ) : SimpleGraph (Fin (3 * a)) where
  Adj u v := u.val / a ≠ v.val / a
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (a : ℕ) : DecidableRel (graphKaaa a).Adj :=
  fun u v => inferInstanceAs (Decidable (u.val / a ≠ v.val / a))

/-- Fast edge count lemma via handshaking (`2 * |E| = ∑ deg`), avoiding slow `Sym2` enumeration. -/
private lemma card_edgeFinset_of_sum_deg {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (e : ℕ) (h : ∑ v : Fin k, (Finset.univ.filter (H.Adj v)).card = 2 * e) :
    H.edgeFinset.card = e := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin k, H.degree v = (Finset.univ.filter (H.Adj v)).card := by
    intro v; rw [SimpleGraph.degree]; congr 1; ext w; simp
  simp_rw [hdeg] at hhand
  omega

lemma card_edges_K3 : graphK3.edgeFinset.card = 3 :=
  card_edgeFinset_of_sum_deg graphK3 3 (by decide)
lemma card_edges_C4 : graphC4.edgeFinset.card = 4 :=
  card_edgeFinset_of_sum_deg graphC4 4 (by decide)
lemma card_edges_K4Minus : graphK4Minus.edgeFinset.card = 5 :=
  card_edgeFinset_of_sum_deg graphK4Minus 5 (by decide)
lemma card_edges_K4 : graphK4.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graphK4 6 (by decide)
lemma card_edges_C5 : graphC5.edgeFinset.card = 5 :=
  card_edgeFinset_of_sum_deg graphC5 5 (by decide)
lemma card_edges_House : graphHouse.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graphHouse 6 (by decide)
lemma card_edges_K23 : graphK23.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graphK23 6 (by decide)
lemma card_edges_C6 : graphC6.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graphC6 6 (by decide)
lemma card_edges_2K3 : graph2K3.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graph2K3 6 (by decide)
lemma card_edges_Bowtie : graphBowtie.edgeFinset.card = 6 :=
  card_edgeFinset_of_sum_deg graphBowtie 6 (by decide)

/-! ### Greedy Forest-Extension Lemma (2-Core Reduction) -/

/-- A partial rainbow embedding of the induced subgraph `H[T]` into `c`. -/
def HasRainbowOn {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) (T : Finset (Fin k)) : Prop :=
  ∃ f : Fin k → Fin n,
    Set.InjOn f (T : Set (Fin k)) ∧
    ∀ ⦃u₁ v₁ u₂ v₂ : Fin k⦄, u₁ ∈ T → v₁ ∈ T → u₂ ∈ T → v₂ ∈ T →
      H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) →
      s(u₁, v₁) = s(u₂, v₂)

/-- `PeelsFrom H S T` asserts that `T` can be built starting from `S` by repeatedly
adjoining a vertex with at most one neighbor in the already-built vertex set. -/
inductive PeelsFrom {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) : Finset (Fin k) → Prop where
  | refl : PeelsFrom H S S
  | add_deg_le_one {T : Finset (Fin k)} (v : Fin k) (hv : v ∉ T)
      (hdeg : (T.filter (H.Adj v)).card ≤ 1) :
      PeelsFrom H S T → PeelsFrom H S (insert v T)

/-- A graph `H` is a forest if `Finset.univ` peels completely down to `∅`. -/
def IsForest {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  PeelsFrom H ∅ Finset.univ

/-- **Greedy Forest-Extension Lemma**: If `T` peels down to `S`, `t ≥ k - 1`, and `m ≥ e(H)`
(with `m ≥ 1`), then any rainbow copy of `H[S]` extends greedily to a rainbow copy of `H[T]`. -/
theorem greedy_forest_extension {n m t k : ℕ}
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hn : n = m * t + 1) (hm_ge : H.edgeFinset.card ≤ m) (hm_pos : 0 < m)
    (ht : k - 1 ≤ t) {S T : Finset (Fin k)}
    (hpeel : PeelsFrom H S T) (hbase : HasRainbowOn c H S) :
    HasRainbowOn c H T := by
  induction hpeel with
  | refl => exact hbase
  | @add_deg_le_one T v hv hdeg _ ih =>
    rcases ih with ⟨f, hinj, hrain⟩
    have hT_lt : T.card < k := by
      have hsub : insert v T ⊆ Finset.univ := Finset.subset_univ _
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin] at hcard
      omega
    by_cases h0 : (T.filter (H.Adj v)).card = 0
    · have hn_gt : (T.image f).card < n := by
        have h1 : (T.image f).card ≤ T.card := Finset.card_image_le
        have h2 : k ≤ n := by
          rw [hn]
          have : 1 * (k - 1) ≤ m * t := Nat.mul_le_mul hm_pos ht
          omega
        omega
      have hex : (Finset.univ \ T.image f).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ T.image f := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      rcases hex with ⟨x, hx⟩
      rw [Finset.mem_sdiff] at hx
      let f' : Fin k → Fin n := Function.update f v x
      have hf'_self : f' v = x := Function.update_self v x f
      have hf'_of_mem : ∀ w, w ∈ T → f' w = f w := fun w hw => by
        have hne : w ≠ v := fun h => hv (h ▸ hw)
        exact Function.update_of_ne hne x f
      refine ⟨f', ?_, ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exfalso
          rw [hf'_self, hf'_of_mem b hb] at hab
          exact hx.2 (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
        · exfalso
          rw [hf'_of_mem a ha, hf'_self] at hab
          exact hx.2 (Finset.mem_image.mpr ⟨a, ha, hab⟩)
        · rw [hf'_of_mem a ha, hf'_of_mem b hb] at hab
          exact hinj ha hb hab
      · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hadj₁ hadj₂ hcol
        have hno_v : ∀ w ∈ T, ¬ H.Adj v w := by
          intro w hw hvw
          have hmem : w ∈ T.filter (H.Adj v) := Finset.mem_filter.mpr ⟨hw, hvw⟩
          have hpos := Finset.card_pos.mpr ⟨w, hmem⟩
          omega
        have hu₁T : u₁ ∈ T := by
          rcases Finset.mem_insert.mp hu₁ with rfl | h
          · rcases Finset.mem_insert.mp hv₁ with rfl | hv₁'
            · exact (H.ne_of_adj hadj₁ rfl).elim
            · exact (hno_v _ hv₁' hadj₁).elim
          · exact h
        have hv₁T : v₁ ∈ T := by
          rcases Finset.mem_insert.mp hv₁ with rfl | h
          · exact (hno_v _ hu₁T hadj₁.symm).elim
          · exact h
        have hu₂T : u₂ ∈ T := by
          rcases Finset.mem_insert.mp hu₂ with rfl | h
          · rcases Finset.mem_insert.mp hv₂ with rfl | hv₂'
            · exact (H.ne_of_adj hadj₂ rfl).elim
            · exact (hno_v _ hv₂' hadj₂).elim
          · exact h
        have hv₂T : v₂ ∈ T := by
          rcases Finset.mem_insert.mp hv₂ with rfl | h
          · exact (hno_v _ hu₂T hadj₂.symm).elim
          · exact h
        rw [hf'_of_mem u₁ hu₁T, hf'_of_mem v₁ hv₁T, hf'_of_mem u₂ hu₂T, hf'_of_mem v₂ hv₂T] at hcol
        exact hrain hu₁T hv₁T hu₂T hv₂T hadj₁ hadj₂ hcol
    · have h1 : (T.filter (H.Adj v)).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
      have hu_mem : u ∈ T ∧ H.Adj v u := by
        have : u ∈ T.filter (H.Adj v) := by rw [hu_eq]; exact Finset.mem_singleton_self u
        exact Finset.mem_filter.mp this
      have huT : u ∈ T := hu_mem.1
      have hvu : H.Adj v u := hu_mem.2
      have hT_pos : 1 ≤ T.card := Finset.card_pos.mpr ⟨u, huT⟩
      have huniq : ∀ w ∈ T, H.Adj v w → w = u := by
        intro w hw hvw
        have : w ∈ T.filter (H.Adj v) := Finset.mem_filter.mpr ⟨hw, hvw⟩
        rw [hu_eq, Finset.mem_singleton] at this
        exact this
      let E_T : Finset (Sym2 (Fin k)) :=
        H.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ T)
      have hET_lt : E_T.card < m := by
        have hsub : E_T ⊂ H.edgeFinset := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hmem : s(v, u) ∈ H.edgeFinset := SimpleGraph.mem_edgeFinset.mpr hvu
          rw [← heq, Finset.mem_filter] at hmem
          exact hv (hmem.2 v (Sym2.mem_mk_left v u))
        have hlt := Finset.card_lt_card hsub
        omega
      let edgeCol : Sym2 (Fin k) → Fin m :=
        Sym2.lift ⟨fun a b => c.color (f a) (f b), fun a b => c.symm (f a) (f b)⟩
      let usedCols : Finset (Fin m) := E_T.image edgeCol
      have hused_lt : usedCols.card < m := lt_of_le_of_lt Finset.card_image_le hET_lt
      have hfresh_ne : (Finset.univ \ usedCols).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : Finset.univ ⊆ usedCols := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have hle := Finset.card_le_card hsub
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      rcases hfresh_ne with ⟨col, hcol_mem⟩
      rw [Finset.mem_sdiff] at hcol_mem
      have hcol_fresh : col ∉ usedCols := hcol_mem.2
      have hfree_ne : (c.colorNeighbors (f u) col \ T.image f).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : c.colorNeighbors (f u) col ⊆ (T.erase u).image f := by
          intro x hx
          have hx' : x ∈ T.image f := (Finset.sdiff_eq_empty_iff_subset.mp hemp) hx
          rcases Finset.mem_image.mp hx' with ⟨w, hwT, rfl⟩
          refine Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨?_, hwT⟩, rfl⟩
          intro hwu
          subst hwu
          exact c.not_mem_colorNeighbors_self (f w) col hx
        have hle := Finset.card_le_card hsub
        rw [c.card_colorNeighbors] at hle
        have h1 : ((T.erase u).image f).card ≤ (T.erase u).card := Finset.card_image_le
        have h2 : (T.erase u).card = T.card - 1 := Finset.card_erase_of_mem huT
        omega
      rcases hfree_ne with ⟨x, hx⟩
      rw [Finset.mem_sdiff, c.mem_colorNeighbors] at hx
      let f' : Fin k → Fin n := Function.update f v x
      have hf'_self : f' v = x := Function.update_self v x f
      have hf'_of_mem : ∀ w, w ∈ T → f' w = f w := fun w hw => by
        have hne : w ≠ v := fun h => hv (h ▸ hw)
        exact Function.update_of_ne hne x f
      refine ⟨f', ?_, ?_⟩
      · intro a ha b hb hab
        rw [Finset.mem_coe, Finset.mem_insert] at ha hb
        rcases ha with rfl | ha <;> rcases hb with rfl | hb
        · rfl
        · exfalso
          rw [hf'_self, hf'_of_mem b hb] at hab
          exact hx.2 (Finset.mem_image.mpr ⟨b, hb, hab.symm⟩)
        · exfalso
          rw [hf'_of_mem a ha, hf'_self] at hab
          exact hx.2 (Finset.mem_image.mpr ⟨a, ha, hab⟩)
        · rw [hf'_of_mem a ha, hf'_of_mem b hb] at hab
          exact hinj ha hb hab
      · intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hadj₁ hadj₂ hce
        have hne_col : ∀ a b, a ∈ T → b ∈ T → H.Adj a b → c.color (f a) (f b) ≠ col := by
          intro a b ha hb hab hEq
          apply hcol_fresh
          refine Finset.mem_image.mpr ⟨s(a, b), ?_, ?_⟩
          · rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
            refine ⟨hab, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
          · exact hEq
        have hclass : ∀ a b, a ∈ insert v T → b ∈ insert v T → H.Adj a b →
            (a ∈ T ∧ b ∈ T ∧ c.color (f' a) (f' b) = c.color (f a) (f b)) ∨
            (s(a, b) = s(v, u) ∧ c.color (f' a) (f' b) = col) := by
          intro a b ha hb hab
          rcases Finset.mem_insert.mp ha with rfl | haT
          · rcases Finset.mem_insert.mp hb with rfl | hbT
            · exact (H.ne_of_adj hab rfl).elim
            · have hbu : b = u := huniq b hbT hab
              subst hbu
              right
              refine ⟨rfl, ?_⟩
              rw [hf'_self, hf'_of_mem b hbT, c.symm]
              exact hx.1.2
          · rcases Finset.mem_insert.mp hb with rfl | hbT
            · have hau : a = u := huniq a haT hab.symm
              subst hau
              right
              refine ⟨Sym2.eq_swap, ?_⟩
              rw [hf'_of_mem a haT, hf'_self]
              exact hx.1.2
            · left
              exact ⟨haT, hbT, by rw [hf'_of_mem a haT, hf'_of_mem b hbT]⟩
        rcases hclass u₁ v₁ hu₁ hv₁ hadj₁ with ⟨hu₁T, hv₁T, heq1⟩ | ⟨hs1, hc1⟩ <;>
        rcases hclass u₂ v₂ hu₂ hv₂ hadj₂ with ⟨hu₂T, hv₂T, heq2⟩ | ⟨hs2, hc2⟩
        · rw [heq1, heq2] at hce
          exact hrain hu₁T hv₁T hu₂T hv₂T hadj₁ hadj₂ hce
        · exfalso
          rw [heq1, hc2] at hce
          exact hne_col u₁ v₁ hu₁T hv₁T hadj₁ hce
        · exfalso
          rw [hc1, heq2] at hce
          exact hne_col u₂ v₂ hu₂T hv₂T hadj₂ hce.symm
        · exact hs1.trans hs2.symm

/-- Converting `HasRainbowOn c H Finset.univ` into `HasRainbow c H`. -/
lemma hasRainbow_of_hasRainbowOn_univ {n m t k : ℕ} {c : BalancedColoring n m t}
    {H : SimpleGraph (Fin k)} (h : HasRainbowOn c H Finset.univ) : HasRainbow c H := by
  rcases h with ⟨f, hinj, hrain⟩
  refine ⟨⟨f, fun a b hab => hinj (Finset.mem_coe.mpr (Finset.mem_univ a))
    (Finset.mem_coe.mpr (Finset.mem_univ b)) hab⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ hadj₁ hadj₂ hcol
  exact hrain (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
    hadj₁ hadj₂ hcol

/-- **Corollary (Every Forest Has the Balanced Rainbow Property)**:
For any forest `H` on `k` vertices with `m = e(H) ≥ 1`, every balanced $m$-coloring
of $K_{mt+1}$ with $t \ge k - 1$ contains a rainbow copy of `H`. -/
theorem hasBalancedRainbowProperty_of_isForest {k : ℕ} (H : SimpleGraph (Fin k))
    [DecidableRel H.Adj] (hfor : IsForest H) (hm_pos : 0 < H.edgeFinset.card) :
    HasBalancedRainbowProperty H := by
  refine ⟨k - 1, fun t ht c => ?_⟩
  apply hasRainbow_of_hasRainbowOn_univ
  refine greedy_forest_extension c H rfl le_rfl hm_pos ht hfor ?_
  refine ⟨fun _ => ⟨0, by omega⟩, by simp, ?_⟩
  intro u₁ _ _ _ hu₁
  exact (Finset.notMem_empty u₁ hu₁).elim

/-! ### Theorem A: Exact Integer Triangle Identity and Rainbow $K_3$ -/

/-- Ordered distinct triples `(u, v, w)` in `Fin n`. -/
def orderedTriples (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2)

/-- Count of ordered rainbow triangles `6 * R`. -/
def orderedRainbowTri {n m t : ℕ} (c : BalancedColoring n m t) : ℕ :=
  ((orderedTriples n).filter (fun p =>
    c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
    c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
    c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2)).card

/-- Count of ordered monochromatic triangles `6 * M`. -/
def orderedMonoTri {n m t : ℕ} (c : BalancedColoring n m t) : ℕ :=
  ((orderedTriples n).filter (fun p =>
    c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧
    c.color p.1 p.2.1 = c.color p.2.1 p.2.2)).card

/-- Count of ordered bichromatic triangles `6 * B`. -/
def orderedBiTri {n m t : ℕ} (c : BalancedColoring n m t) : ℕ :=
  ((orderedTriples n).filter (fun p =>
    ¬ (c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧ c.color p.1 p.2.1 = c.color p.2.1 p.2.2) ∧
    ¬ (c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
       c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
       c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2))).card

private lemma card_orderedTriples (n : ℕ) :
    (orderedTriples n).card = n * (n - 1) * (n - 2) := by
  have h1 : orderedTriples n =
      Finset.univ.biUnion (fun u : Fin n =>
        (Finset.univ.erase u).biUnion (fun v =>
          ((Finset.univ.erase u).erase v).image (fun w => (u, v, w)))) := by
    ext ⟨u, v, w⟩
    simp only [orderedTriples, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
      mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨huv, huw, hvw⟩
      exact ⟨u, v, ⟨huv.symm, trivial⟩, w, ⟨hvw.symm, huw.symm, trivial⟩, rfl, rfl, rfl⟩
    · rintro ⟨u', v', ⟨hv'u', _⟩, w', ⟨hw'v', hw'u', _⟩, rfl, rfl, rfl⟩
      exact ⟨hv'u'.symm, hw'u'.symm, hw'v'.symm⟩
  rw [h1, Finset.card_biUnion]
  · have hinner : ∀ u : Fin n,
        ((Finset.univ.erase u).biUnion (fun v =>
          ((Finset.univ.erase u).erase v).image (fun w => (u, v, w)))).card =
        (n - 1) * (n - 2) := by
      intro u
      rw [Finset.card_biUnion]
      · have hterm : ∀ v ∈ Finset.univ.erase u,
            (((Finset.univ.erase u).erase v).image (fun w => (u, v, w))).card = n - 2 := by
          intro v hv
          rw [Finset.card_image_of_injective]
          · rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]
            omega
          · intro w₁ w₂ heq
            exact (Prod.mk.inj (Prod.mk.inj heq).2).2
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
      · intro v₁ _ v₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
    rw [Finset.sum_congr rfl (fun u _ => hinner u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_assoc]
  · intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, h1'⟩
    rcases Finset.mem_image.mp h1' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, h2'⟩
    rcases Finset.mem_image.mp h2' with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private lemma card_mono_cherries_at_first {n m t : ℕ} (c : BalancedColoring n m t) :
    ((orderedTriples n).filter (fun p => c.color p.1 p.2.1 = c.color p.1 p.2.2)).card =
      n * m * t * (t - 1) := by
  let S := Finset.univ.biUnion (fun u : Fin n =>
    Finset.univ.biUnion (fun col : Fin m =>
      (c.colorNeighbors u col).biUnion (fun v =>
        ((c.colorNeighbors u col).erase v).image (fun w => (u, v, w)))))
  have hS : (orderedTriples n).filter (fun p => c.color p.1 p.2.1 = c.color p.1 p.2.2) = S := by
    ext ⟨u, v, w⟩
    simp only [S, orderedTriples, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
      mem_image, c.mem_colorNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, hcol⟩
      exact ⟨u, c.color u v, v, ⟨huv.symm, rfl⟩, w, ⟨hvw.symm, huw.symm, hcol.symm⟩, rfl, rfl, rfl⟩
    · rintro ⟨u', col, v', ⟨hv'u', hcv'⟩, w', ⟨hw'v', hw'u', hcw'⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hv'u'.symm, hw'u'.symm, hw'v'.symm⟩, hcv'.trans hcw'.symm⟩
  rw [hS]
  have h1 : ∀ u : Fin n,
      (Finset.univ.biUnion (fun col : Fin m =>
        (c.colorNeighbors u col).biUnion (fun v =>
          ((c.colorNeighbors u col).erase v).image (fun w => (u, v, w))))).card =
      m * (t * (t - 1)) := by
    intro u
    rw [Finset.card_biUnion]
    · have h2 : ∀ col : Fin m,
          ((c.colorNeighbors u col).biUnion (fun v =>
            ((c.colorNeighbors u col).erase v).image (fun w => (u, v, w)))).card =
          t * (t - 1) := by
        intro col
        rw [Finset.card_biUnion]
        · have h3 : ∀ v ∈ c.colorNeighbors u col,
              (((c.colorNeighbors u col).erase v).image (fun w => (u, v, w))).card = t - 1 := by
            intro v hv
            rw [Finset.card_image_of_injective]
            · rw [Finset.card_erase_of_mem hv, c.card_colorNeighbors]
            · intro w₁ w₂ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
          rw [Finset.sum_congr rfl h3, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
        · intro v₁ _ v₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      rw [Finset.sum_congr rfl (fun col _ => h2 col), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    · intro col₁ _ col₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_biUnion.mp hp1 with ⟨v₁, hv₁, hi1⟩
      rcases Finset.mem_image.mp hi1 with ⟨w₁, _, rfl⟩
      rcases Finset.mem_biUnion.mp hp2 with ⟨v₂, hv₂, hi2⟩
      rcases Finset.mem_image.mp hi2 with ⟨w₂, _, heq⟩
      have hv_eq : v₁ = v₂ := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
      subst hv_eq
      rw [c.mem_colorNeighbors] at hv₁ hv₂
      exact hne (hv₁.2.symm.trans hv₂.2)
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  · intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, h1'⟩
    rcases Finset.mem_biUnion.mp h1' with ⟨_, _, h1''⟩
    rcases Finset.mem_image.mp h1'' with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, h2'⟩
    rcases Finset.mem_biUnion.mp h2' with ⟨_, _, h2''⟩
    rcases Finset.mem_image.mp h2'' with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- **Theorem A (Exact Integer Triangle Identity)**:
In every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 3$,
`orderedRainbowTri c = m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) + 2 * orderedMonoTri c`
(equivalently $6R = m(mt+1)(2t + (m-3)t^2) + 12M$). -/
theorem theorem_A_triangle_identity {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) :
    orderedRainbowTri c =
      m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) + 2 * orderedMonoTri c := by
  have hpart : orderedMonoTri c + orderedBiTri c + orderedRainbowTri c =
      n * (n - 1) * (n - 2) := by
    rw [← card_orderedTriples n]
    have hsum : ∑ _p ∈ orderedTriples n, (1 : ℕ) = (orderedTriples n).card := by simp
    rw [← hsum]
    unfold orderedMonoTri orderedBiTri orderedRainbowTri
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    by_cases h1 : c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧ c.color p.1 p.2.1 = c.color p.2.1 p.2.2
    · have h13 : c.color p.1 p.2.2 = c.color p.2.1 p.2.2 := h1.1.symm.trans h1.2
      simp [h1.1, h13]
    · by_cases h2 : c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
          c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
          c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2
      · simp [h2]
      · simp [h1, h2]
  have hcher : 3 * orderedMonoTri c + orderedBiTri c = 3 * (n * m * t * (t - 1)) := by
    have hc1 := card_mono_cherries_at_first c
    have hshift1 : ((orderedTriples n).filter (fun p => c.color p.2.1 p.1 = c.color p.2.1 p.2.2)).card =
        n * m * t * (t - 1) := by
      rw [← hc1]
      refine Finset.card_bij (fun p _ => (p.2.1, p.2.2, p.1)) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ hp
        simp only [orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1.2.2, hp.1.1.symm, hp.1.2.1.symm⟩, hp.2.symm⟩
      · intro ⟨u₁, v₁, w₁⟩ _ ⟨u₂, v₂, w₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨v, w, u⟩ hp
        simp only [orderedTriples, mem_filter, mem_univ, true_and] at hp
        refine ⟨(u, v, w), ?_, rfl⟩
        simp only [orderedTriples, mem_filter, mem_univ, true_and]
        exact ⟨⟨hp.1.2.1.symm, hp.1.2.2.symm, hp.1.1⟩, hp.2.symm⟩
    have hshift2 : ((orderedTriples n).filter (fun p => c.color p.2.2 p.1 = c.color p.2.2 p.2.1)).card =
        n * m * t * (t - 1) := by
      rw [← hc1]
      refine Finset.card_bij (fun p _ => (p.2.2, p.1, p.2.1)) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ hp
        simp only [orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        exact ⟨⟨hp.1.2.1.symm, hp.1.2.2.symm, hp.1.1⟩, hp.2⟩
      · intro ⟨u₁, v₁, w₁⟩ _ ⟨u₂, v₂, w₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨w, u, v⟩ hp
        simp only [orderedTriples, mem_filter, mem_univ, true_and] at hp
        refine ⟨(u, v, w), ?_, rfl⟩
        simp only [orderedTriples, mem_filter, mem_univ, true_and]
        exact ⟨⟨hp.1.2.2, hp.1.1.symm, hp.1.2.1.symm⟩, hp.2⟩
    have htot :
        ((orderedTriples n).filter (fun p => c.color p.1 p.2.1 = c.color p.1 p.2.2)).card +
        ((orderedTriples n).filter (fun p => c.color p.2.1 p.1 = c.color p.2.1 p.2.2)).card +
        ((orderedTriples n).filter (fun p => c.color p.2.2 p.1 = c.color p.2.2 p.2.1)).card =
        3 * (n * m * t * (t - 1)) := by omega
    rw [← htot]
    unfold orderedMonoTri orderedBiTri
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    have hs1 : c.color p.2.1 p.1 = c.color p.1 p.2.1 := c.symm _ _
    have hs2 : c.color p.2.2 p.1 = c.color p.1 p.2.2 := c.symm _ _
    have hs3 : c.color p.2.2 p.2.1 = c.color p.2.1 p.2.2 := c.symm _ _
    rw [hs1, hs2, hs3]
    set a := c.color p.1 p.2.1
    set b := c.color p.1 p.2.2
    set d := c.color p.2.1 p.2.2
    by_cases hab : a = b <;> by_cases had : a = d <;> by_cases hbd : b = d
    · simp [hab, hbd]
    · exact (hbd (hab.symm.trans had)).elim
    · exact (had (hab.trans hbd)).elim
    · simp [hab, hbd]
    · exact (hab (had.trans hbd.symm)).elim
    · have hdb : d ≠ b := fun h => hbd h.symm
      simp [had, hbd, hdb]
    · simp [had, hbd]
    · simp [hab, had, hbd]
  by_cases ht0 : t = 0
  · subst ht0
    have hn1 : n = 1 := by omega
    have h1 : n * (n - 1) * (n - 2) = 0 := by rw [hn1]
    omega
  · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
    have hmt : 2 ≤ m * t := by nlinarith
    have hn_ge2 : 2 ≤ n := by omega
    have hn_ge1 : 1 ≤ n := by omega
    have hordZ : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
    have hpartZ : (orderedMonoTri c : ℤ) + (orderedBiTri c : ℤ) + (orderedRainbowTri c : ℤ) =
        ((m : ℤ) * t + 1) * ((m : ℤ) * t) * ((m : ℤ) * t - 1) := by
      have hp : ((orderedMonoTri c + orderedBiTri c + orderedRainbowTri c : ℕ) : ℤ) =
          ((n * (n - 1) * (n - 2) : ℕ) : ℤ) := by exact_mod_cast hpart
      push_cast at hp
      rw [Nat.cast_sub hn_ge1, Nat.cast_sub hn_ge2] at hp
      push_cast at hp
      rw [hordZ] at hp
      linarith
    have hcherZ : 3 * (orderedMonoTri c : ℤ) + (orderedBiTri c : ℤ) =
        3 * (((m : ℤ) * t + 1) * (m : ℤ) * t * ((t : ℤ) - 1)) := by
      have hc : ((3 * orderedMonoTri c + orderedBiTri c : ℕ) : ℤ) =
          ((3 * (n * m * t * (t - 1)) : ℕ) : ℤ) := by exact_mod_cast hcher
      push_cast at hc
      rw [Nat.cast_sub ht1] at hc
      push_cast at hc
      rw [hordZ] at hc
      linarith
    zify [hm]
    linarith

/-- Explicit witness form of rainbow $K_3$: returns three vertices `(a, b, d)` forming a rainbow triangle. -/
theorem exists_rainbow_triangle {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    ∃ a b d : Fin n, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
      c.color a b ≠ c.color a d ∧ c.color a b ≠ c.color b d ∧ c.color a d ≠ c.color b d := by
  have hid := theorem_A_triangle_identity c hn hm
  have hpos : 0 < orderedRainbowTri c := by
    rw [hid]
    have h1 : 0 < m * (m * t + 1) * (2 * t) := by positivity
    have h2 : m * (m * t + 1) * (2 * t) ≤ m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) :=
      Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
    omega
  unfold orderedRainbowTri at hpos
  rcases Finset.card_pos.mp hpos with ⟨⟨a, b, d⟩, hmem⟩
  simp only [orderedTriples, mem_filter, mem_univ, true_and] at hmem
  exact ⟨a, b, d, hmem.1.1, hmem.1.2.1, hmem.1.2.2, hmem.2.1, hmem.2.2.1, hmem.2.2.2⟩

/-- **Corollary (Rainbow $K_3$ for all $m \ge 3, t \ge 1$)**:
Every balanced $m$-coloring of $K_{mt+1}$ ($m \ge 3, t \ge 1$) contains a rainbow triangle. -/
theorem hasRainbow_K3 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK3 := by
  rcases exists_rainbow_triangle c hn hm ht with ⟨u, v, w, huv, huw, hvw, hc1, hc2, hc3⟩
  let fn : Fin 3 → Fin n := fun i => match i with | 0 => u | 1 => v | 2 => w
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 => rfl
    | 0, 1 => exact (huv hij).elim
    | 0, 2 => exact (huw hij).elim
    | 1, 0 => exact (huv hij.symm).elim
    | 1, 2 => exact (hvw hij).elim
    | 2, 0 => exact (huw hij.symm).elim
    | 2, 1 => exact (hvw hij.symm).elim
  have hcol_class : ∀ i j : Fin 3, i ≠ j →
      (s(i, j) = s(0, 1) ∧ c.color (fn i) (fn j) = c.color u v) ∨
      (s(i, j) = s(0, 2) ∧ c.color (fn i) (fn j) = c.color u w) ∨
      (s(i, j) = s(1, 2) ∧ c.color (fn i) (fn j) = c.color v w) := by
    intro i j hij
    match i, j with
    | 0, 1 => left; exact ⟨rfl, rfl⟩
    | 1, 0 => left; exact ⟨Sym2.eq_swap, c.symm v u⟩
    | 0, 2 => right; left; exact ⟨rfl, rfl⟩
    | 2, 0 => right; left; exact ⟨Sym2.eq_swap, c.symm w u⟩
    | 1, 2 => right; right; exact ⟨rfl, rfl⟩
    | 2, 1 => right; right; exact ⟨Sym2.eq_swap, c.symm w v⟩
    | 0, 0 | 1, 1 | 2, 2 => exact (hij rfl).elim
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  rcases hcol_class a b (graphK3.ne_of_adj hab) with ⟨hs1, he1⟩ | ⟨hs1, he1⟩ | ⟨hs1, he1⟩ <;>
  rcases hcol_class d e (graphK3.ne_of_adj hde) with ⟨hs2, he2⟩ | ⟨hs2, he2⟩ | ⟨hs2, he2⟩
  · exact hs1.trans hs2.symm
  · exact (hc1 (he1.symm.trans (hcol.trans he2))).elim
  · exact (hc2 (he1.symm.trans (hcol.trans he2))).elim
  · exact (hc1 (he2.symm.trans (hcol.symm.trans he1))).elim
  · exact hs1.trans hs2.symm
  · exact (hc3 (he1.symm.trans (hcol.trans he2))).elim
  · exact (hc2 (he2.symm.trans (hcol.symm.trans he1))).elim
  · exact (hc3 (he2.symm.trans (hcol.symm.trans he1))).elim
  · exact hs1.trans hs2.symm

end Erdos811
