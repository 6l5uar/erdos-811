import Erdos811.BipartiteSeqEmbed
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Almost-Bipartite Core Embedding & Generic `C₄` Bound (`AlmostBipartiteSeqEmbed.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), `Real.rpow`-free.

Provides:
1. Computable internal edge counting (`edgeInSet`, `internalEdgeCount`) and bipartite
   subgraph extraction (`bipPart`), with exact edge-count & degree-sum decompositions.
2. Universal edge-to-degeneracy ordering (`exists_degeneracy_order_of_edges`):
   any induced subgraph `H[S]` admits a vertex ordering with backward degree
   `≤ Nat.sqrt (2 * internalEdgeCount H S)`.
3. General potential-averaging helper (`hasRainbow_of_pot_A_6le`).
4. Stage 1a rainbow-core sequential random embedding (`seqProbCore`):
   embeds `A = A_core ∪ A_hi_ind ∪ A_lo_ind` injectively, guaranteeing:
   - `H[A]` is **rainbow** (`∀ i₁ j₁ i₂ j₂, H.Adj (eA i₁) (eA j₁) → H.Adj (eA i₂) (eA j₂) → ...`),
   - exact `A_hi`/`A_lo` monochromatic-cherry bounds on `H_bip`,
   - joint injective marginal `≤ (1 / (0.98 * n)) ^ |Q|` for every `Q ⊆ Fin a`.
5. Generic `C₄` expectation bound (`expVal_sum_c4Count_le_of_marginal`) parameterized by
   any distribution satisfying the `(1 / (0.98 * n)) ^ |Q|` marginal bound.
-/

namespace Erdos811.AlmostBipartiteSeqEmbed

open Finset SimpleGraph Erdos811 Erdos811.Slack Erdos811.LinearDegeneracy
open Erdos811.FiniteConcentration Erdos811.LocallySparseNibble Erdos811.BipartiteSeqEmbed
open scoped BigOperators Classical

/-! ### 1. Internal Edge Count, `bipPart`, and Exact Decompositions -/

/-- Computable indicator: both endpoints of an edge lie in `A`. -/
def edgeInSet {k : ℕ} (A : Finset (Fin k)) : Sym2 (Fin k) → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ A ∧ v ∈ A), fun u v => by simp [and_comm]⟩

/-- Number of edges of `H` with both endpoints in `A`. -/
def internalEdgeCount {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A : Finset (Fin k)) : ℕ :=
  (H.edgeFinset.filter fun ed => edgeInSet A ed = true).card

/-- Crossing bipartite subgraph of `H` between `A` and `B`. -/
def bipPart {k : ℕ} (H : SimpleGraph (Fin k)) (A B : Finset (Fin k)) : SimpleGraph (Fin k) where
  Adj u v := H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ ⟨ha, h⟩ => ⟨ha.symm, h.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩)⟩⟩
  loopless := ⟨fun _ ⟨ha, _⟩ => H.loopless.irrefl _ ha⟩

instance instDecidableRelBipPart {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k)) : DecidableRel (bipPart H A B).Adj := fun u v =>
  show Decidable (H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) from inferInstance

lemma bipPart_adj_le {k : ℕ} {H : SimpleGraph (Fin k)} {A B : Finset (Fin k)}
    {u v : Fin k} (h : (bipPart H A B).Adj u v) : H.Adj u v := h.1

lemma card_edgeFinset_eq_internal_add_bipPart {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k)) (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ)
    (hB_ind : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v) :
    H.edgeFinset.card = internalEdgeCount H A + (bipPart H A B).edgeFinset.card := by
  unfold internalEdgeCount
  have hcomp : (bipPart H A B).edgeFinset = H.edgeFinset.filter fun ed => ¬ (edgeInSet A ed = true) := by
    apply Finset.ext
    intro ed
    refine Sym2.ind (fun u v => ?_) ed
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    change (H.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))) ↔
      H.Adj u v ∧ ¬ (decide (u ∈ A ∧ v ∈ A) = true)
    simp only [decide_eq_true_eq, not_and]
    constructor
    · rintro ⟨ha, ⟨huA, hvB⟩ | ⟨huB, hvA⟩⟩
      · exact ⟨ha, fun _ hvA => Finset.disjoint_left.mp hdisj hvA hvB⟩
      · exact ⟨ha, fun huA => (Finset.disjoint_left.mp hdisj huA huB).elim⟩
    · rintro ⟨ha, hnot⟩
      refine ⟨ha, ?_⟩
      rcases mem_union.mp (hun.symm ▸ mem_univ u) with huA | huB
      · rcases mem_union.mp (hun.symm ▸ mem_univ v) with hvA | hvB
        · exact (hnot huA hvA).elim
        · exact Or.inl ⟨huA, hvB⟩
      · rcases mem_union.mp (hun.symm ▸ mem_univ v) with hvA | hvB
        · exact Or.inr ⟨huB, hvA⟩
        · exact (hB_ind u huB v hvB ha).elim
  rw [hcomp]
  exact (Finset.card_filter_add_card_filter_not (s := H.edgeFinset)
    (p := fun ed => edgeInSet A ed = true)).symm

lemma sum_deg_in_eq_twice_internal {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (S : Finset (Fin k)) :
    ∑ u ∈ S, (S.filter (H.Adj u)).card = 2 * internalEdgeCount H S := by
  let Hsub : SimpleGraph {u : Fin k // u ∈ S} := H.induce (S : Set (Fin k))
  have hdeg : ∀ u : {u : Fin k // u ∈ S}, Hsub.degree u = (S.filter (H.Adj u.1)).card := fun u => by
    unfold SimpleGraph.degree
    exact Finset.card_nbij Subtype.val
      (fun v hv => mem_filter.mpr ⟨v.2, (SimpleGraph.mem_neighborFinset Hsub u v).mp hv⟩)
      (fun _ _ _ _ h => Subtype.ext h)
      (fun v hv => ⟨⟨v, (mem_filter.mp hv).1⟩,
        (SimpleGraph.mem_neighborFinset Hsub u ⟨v, (mem_filter.mp hv).1⟩).mpr (mem_filter.mp hv).2, rfl⟩)
  have hedge : Hsub.edgeFinset.card = internalEdgeCount H S := by
    unfold internalEdgeCount
    refine Finset.card_nbij (Sym2.map Subtype.val) ?_ ?_ ?_
    · intro ed hed; refine Sym2.ind (fun u v h => ?_) ed hed
      rw [Sym2.map_mk]
      have ha : H.Adj u.1 v.1 := (SimpleGraph.mem_edgeFinset (G := Hsub)).mp h
      exact Finset.mem_coe.mpr (mem_filter.mpr ⟨(SimpleGraph.mem_edgeFinset (G := H)).mpr ha,
        by simp [edgeInSet, u.2, v.2]⟩)
    · intro _ _ _ _ h; exact (Sym2.map.injective Subtype.val_injective) h
    · intro ed hed; refine Sym2.ind (fun u v h => ?_) ed hed
      rcases mem_filter.mp h with ⟨he, hin⟩
      have ha : H.Adj u v := (SimpleGraph.mem_edgeFinset (G := H)).mp he
      have huv : u ∈ S ∧ v ∈ S := by simpa [edgeInSet] using hin
      exact ⟨s(⟨u, huv.1⟩, ⟨v, huv.2⟩), (SimpleGraph.mem_edgeFinset (G := Hsub)).mpr ha, by simp⟩
  have hhand := Hsub.sum_degrees_eq_twice_card_edges
  rw [hedge] at hhand
  rw [← hhand, ← Finset.sum_coe_sort S]
  exact Finset.sum_congr rfl fun u _ => (hdeg u).symm

lemma sum_deg_bipPart_AB {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (A B : Finset (Fin k)) (hdisj : Disjoint A B) (hun : A ∪ B = Finset.univ) :
    ∑ u ∈ A, ((bipPart H A B).neighborFinset u).card = (bipPart H A B).edgeFinset.card ∧
    ∑ w ∈ B, ((bipPart H A B).neighborFinset w).card = (bipPart H A B).edgeFinset.card := by
  let Hb := bipPart H A B
  have hhand := Hb.sum_degrees_eq_twice_card_edges
  have hsplit : ∑ v : Fin k, Hb.degree v = ∑ u ∈ A, Hb.degree u + ∑ w ∈ B, Hb.degree w := by
    rw [← Finset.sum_union hdisj, hun]
  have hAB : ∑ u ∈ A, Hb.degree u = ∑ w ∈ B, Hb.degree w := by
    simp_rw [SimpleGraph.degree, Finset.card_eq_sum_ones]
    calc ∑ u ∈ A, ∑ w ∈ Hb.neighborFinset u, 1
        = ∑ u ∈ A, ∑ w ∈ B, (if Hb.Adj u w then 1 else 0) :=
          Finset.sum_congr rfl fun u hu => by
            rw [← Finset.sum_filter]; congr 1; ext w
            simp only [SimpleGraph.mem_neighborFinset, mem_filter]
            exact ⟨fun ha => ⟨(ha.2.resolve_right fun h => Finset.disjoint_left.mp hdisj hu h.1).2, ha⟩,
              fun ⟨_, ha⟩ => ha⟩
      _ = ∑ w ∈ B, ∑ u ∈ A, (if Hb.Adj w u then 1 else 0) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            simp [SimpleGraph.adj_comm]
      _ = ∑ w ∈ B, ∑ u ∈ Hb.neighborFinset w, 1 :=
          Finset.sum_congr rfl fun w hw => by
            rw [← Finset.sum_filter]; congr 1; ext u
            simp only [SimpleGraph.mem_neighborFinset, mem_filter]
            exact ⟨fun ⟨_, ha⟩ => ha,
              fun ha => ⟨(ha.2.resolve_left fun h => Finset.disjoint_right.mp hdisj hw h.1).2, ha⟩⟩
  exact ⟨by change ∑ u ∈ A, Hb.degree u = Hb.edgeFinset.card; omega,
    by change ∑ w ∈ B, Hb.degree w = Hb.edgeFinset.card; omega⟩

lemma card_coreVerts_le_twice_internal {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (A : Finset (Fin k)) :
    (A.filter fun u => (A.filter (H.Adj u)).Nonempty).card ≤ 2 * internalEdgeCount H A := by
  rw [← sum_deg_in_eq_twice_internal H A]
  calc (A.filter fun u => (A.filter (H.Adj u)).Nonempty).card
      = ∑ _u ∈ A.filter (fun u => (A.filter (H.Adj u)).Nonempty), 1 := by simp
    _ ≤ ∑ u ∈ A.filter (fun u => (A.filter (H.Adj u)).Nonempty), (A.filter (H.Adj u)).card :=
        Finset.sum_le_sum fun u hu => Finset.card_pos.mpr (mem_filter.mp hu).2
    _ ≤ ∑ u ∈ A, (A.filter (H.Adj u)).card :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-! ### 2. Universal Edge-to-Degeneracy Ordering (`d_S ≤ ⌊√(2 e(S))⌋`) -/

lemma internalEdgeCount_erase {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) {v : Fin k} (hv : v ∈ S) :
    internalEdgeCount H (S.erase v) + (S.filter (H.Adj v)).card = internalEdgeCount H S := by
  have h1 := sum_deg_in_eq_twice_internal H (S.erase v)
  have h2 := sum_deg_in_eq_twice_internal H S
  have hsum : ∑ u ∈ S, (S.filter (H.Adj u)).card =
      (S.filter (H.Adj v)).card + ∑ u ∈ S.erase v, (S.filter (H.Adj u)).card :=
    (Finset.add_sum_erase S (fun u => (S.filter (H.Adj u)).card) hv).symm
  have hstep : ∑ u ∈ S.erase v, (S.filter (H.Adj u)).card =
      ∑ u ∈ S.erase v, ((S.erase v).filter (H.Adj u)).card + (S.filter (H.Adj v)).card := by
    have hpt : ∀ u ∈ S.erase v,
        (S.filter (H.Adj u)).card =
          ((S.erase v).filter (H.Adj u)).card + (if H.Adj v u then 1 else 0) := by
      intro u _
      by_cases ha : H.Adj v u
      · rw [if_pos ha]
        have heq : S.filter (H.Adj u) = insert v ((S.erase v).filter (H.Adj u)) := by
          ext x; simp only [mem_filter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hxS, hax⟩
            by_cases hxv : x = v
            · exact Or.inl hxv
            · exact Or.inr ⟨⟨hxv, hxS⟩, hax⟩
          · rintro (rfl | ⟨⟨_, hxS⟩, hax⟩)
            · exact ⟨hv, ha.symm⟩
            · exact ⟨hxS, hax⟩
        rw [heq, Finset.card_insert_of_notMem (by simp)]
      · rw [if_neg ha, add_zero]
        congr 1; ext x; simp only [mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hxS, hax⟩ => ⟨⟨fun hxv => ha (hxv ▸ hax).symm, hxS⟩, hax⟩,
          fun ⟨⟨_, hxS⟩, hax⟩ => ⟨hxS, hax⟩⟩
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [← Finset.card_filter]
    congr 1; ext u; simp only [mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, huS⟩, ha⟩ => ⟨huS, ha⟩,
      fun ⟨huS, ha⟩ => ⟨⟨fun h => H.loopless.irrefl v (h ▸ ha), huS⟩, ha⟩⟩
  omega

/-- Every induced subgraph `H[S]` admits a vertex ordering whose backward degree is at most
`Nat.sqrt (2 * internalEdgeCount H S)`. -/
lemma exists_degeneracy_order_of_edges {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (S : Finset (Fin k)) :
    ∃ e : Fin S.card → Fin k,
      (∀ i : Fin S.card, e i ∈ S) ∧
      Function.Injective e ∧
      (∀ i : Fin S.card,
        (Finset.univ.filter fun j : Fin S.card => j.val < i.val ∧ H.Adj (e j) (e i)).card ≤
          Nat.sqrt (2 * internalEdgeCount H S)) := by
  suffices hgen : ∀ (m : ℕ) (T : Finset (Fin k)), T.card = m → ∀ (d : ℕ),
      2 * internalEdgeCount H T ≤ (d + 1) ^ 2 - 1 →
      ∃ e : Fin T.card → Fin k,
        (∀ i : Fin T.card, e i ∈ T) ∧
        Function.Injective e ∧
        (∀ i : Fin T.card,
          (Finset.univ.filter fun j : Fin T.card => j.val < i.val ∧ H.Adj (e j) (e i)).card ≤ d) by
    set d := Nat.sqrt (2 * internalEdgeCount H S)
    have hlt : 2 * internalEdgeCount H S < (d + 1) * (d + 1) := Nat.lt_succ_sqrt _
    have hle : 2 * internalEdgeCount H S ≤ (d + 1) ^ 2 - 1 := by
      have : (d + 1) ^ 2 = (d + 1) * (d + 1) := sq (d + 1)
      omega
    exact hgen S.card S rfl d hle
  intro m
  induction m with
  | zero =>
    intro T hT d _
    refine ⟨fun i => False.elim (by have := i.2; omega), ?_, ?_, ?_⟩
    all_goals intro i; exact absurd i.2 (by omega)
  | succ m ih =>
    intro T hT d hbound
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image T (fun u => (T.filter (H.Adj u)).card) hTne with ⟨v, hvT, hvmin⟩
    have hv_deg_le : (T.filter (H.Adj v)).card ≤ d := by
      by_contra hgt; push Not at hgt
      have hsum : (m + 1) * (d + 1) ≤ ∑ u ∈ T, (T.filter (H.Adj u)).card := by
        calc (m + 1) * (d + 1) = ∑ _u ∈ T, (d + 1) := by rw [Finset.sum_const, smul_eq_mul, hT]
          _ ≤ ∑ u ∈ T, (T.filter (H.Adj u)).card :=
              Finset.sum_le_sum fun u hu => (by omega : d + 1 ≤ _).trans (hvmin u hu)
      have hdeg_lt : (T.filter (H.Adj v)).card ≤ m := by
        have hsub : T.filter (H.Adj v) ⊆ T.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hu).2).symm, (mem_filter.mp hu).1⟩
        exact (Finset.card_le_card hsub).trans_eq (by rw [Finset.card_erase_of_mem hvT, hT]; omega)
      have h2e := sum_deg_in_eq_twice_internal H T
      have hsq1 : (m + 1) * (d + 1) ≤ (d + 1) ^ 2 - 1 := by omega
      have h1 : (d + 1) * (d + 1) < (m + 1) * (d + 1) := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      have h2 : (d + 1) ^ 2 = (d + 1) * (d + 1) := sq (d + 1)
      omega
    let T' := T.erase v
    have hT'_card : T'.card = m := by rw [Finset.card_erase_of_mem hvT, hT]; omega
    have he_le : internalEdgeCount H T' ≤ internalEdgeCount H T := by
      have := internalEdgeCount_erase H T hvT; dsimp only [T']; omega
    rcases ih T' hT'_card d (by omega) with ⟨e', he'_mem, he'_inj, he'_bd⟩
    have hTc : T'.card + 1 = T.card := by rw [hT'_card, hT]
    let e : Fin T.card → Fin k := fun i =>
      if h : i.val < T'.card then e' ⟨i.val, h⟩ else v
    refine ⟨e, ?_, ?_, ?_⟩
    · intro i; dsimp [e]; split_ifs with h
      · exact Finset.mem_of_mem_erase (he'_mem ⟨i.val, h⟩)
      · exact hvT
    · intro i j hij; dsimp [e] at hij
      by_cases hi : i.val < T'.card <;> by_cases hj : j.val < T'.card
      · simp only [dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (by simpa using congrArg Fin.val (he'_inj hij))
      · simp only [dif_pos hi, dif_neg hj] at hij
        exact absurd (hij ▸ he'_mem ⟨i.val, hi⟩ : v ∈ T') (Finset.notMem_erase v T)
      · simp only [dif_neg hi, dif_pos hj] at hij
        exact absurd (hij.symm ▸ he'_mem ⟨j.val, hj⟩ : v ∈ T') (Finset.notMem_erase v T)
      · have : i.val = j.val := by omega
        exact Fin.ext this
    · intro i
      by_cases hi : i.val < T'.card
      · have hcard : (Finset.univ.filter fun j : Fin T.card => j.val < i.val ∧ H.Adj (e j) (e i)).card =
            (Finset.univ.filter fun j : Fin T'.card => j.val < i.val ∧ H.Adj (e' j) (e' ⟨i.val, hi⟩)).card := by
          refine Finset.card_nbij (fun j : Fin T.card =>
            if h : j.val < T'.card then ⟨j.val, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_
          · intro j hj; rcases mem_filter.mp hj with ⟨_, hji, ha⟩
            have hjT : j.val < T'.card := lt_trans hji hi
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, dif_pos hjT]
            simp only [e, dif_pos hjT, dif_pos hi] at ha
            exact ⟨hji, ha⟩
          · intro j1 h1 j2 h2 heq
            have h1T : j1.val < T'.card := lt_trans (mem_filter.mp h1).2.1 hi
            have h2T : j2.val < T'.card := lt_trans (mem_filter.mp h2).2.1 hi
            simp only [dif_pos h1T, dif_pos h2T] at heq
            exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj; rcases mem_filter.mp hj with ⟨_, hji, ha⟩
            refine ⟨⟨j.val, by omega⟩, ?_, by simp [j.2]⟩
            simp only [Finset.mem_coe, mem_filter, mem_univ, true_and, e, dif_pos j.2, dif_pos hi]
            exact ⟨hji, ha⟩
        rw [hcard]; exact he'_bd ⟨i.val, hi⟩
      · have hei : e i = v := by dsimp [e]; exact dif_neg hi
        have hcard : (Finset.univ.filter fun j : Fin T.card => j.val < i.val ∧ H.Adj (e j) (e i)).card ≤
            (T.filter (H.Adj v)).card := by
          refine Finset.card_le_card_of_injOn e ?_ (fun j1 hj1 j2 hj2 heq => ?_)
          · intro j hj; rcases mem_filter.mp hj with ⟨_, _, ha⟩
            rw [hei] at ha
            exact mem_filter.mpr ⟨by
              dsimp [e]; split_ifs with h'
              · exact Finset.mem_of_mem_erase (he'_mem ⟨j.val, h'⟩)
              · exact hvT, ha.symm⟩
          · have h1 : j1.val < T'.card := by
              have := (mem_filter.mp hj1).2.1; omega
            have h2 : j2.val < T'.card := by
              have := (mem_filter.mp hj2).2.1; omega
            simp only [e, dif_pos h1, dif_pos h2] at heq
            exact Fin.ext (by simpa using congrArg Fin.val (he'_inj heq))
        exact hcard.trans hv_deg_le

/-! ### 3. General Potential-Averaging Helper (`6 * A_p ≤ m`, ALL `t ≥ 1`) -/

lemma hasRainbow_of_pot_A_6le {n m t k A_p : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (hAp : 1 ≤ A_p) (hk_le : k ≤ 2 * A_p)
    (hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A_p)
    (h2B : 2 * potB H ≤ A_p)
    (hm : 6 * A_p ≤ m) :
    HasRainbow c H := by
  have hM0 : 1 ≤ A_p * t := Nat.mul_pos hAp ht
  have hineq : (A_p * t) * (A_p * t + (k - 1) + A_p * t) + m * t * (t - 1) * potB H ≤
      (A_p * t) * (m * t + 1) := by
    have hmul2 : 2 * ((A_p * t) * (A_p * t + (k - 1) + A_p * t) + m * t * (t - 1) * potB H) ≤
        2 * ((A_p * t) * (m * t + 1)) := by
      have htermB : 2 * (m * t * (t - 1) * potB H) ≤ (A_p * t) * (m * (t - 1)) :=
        calc 2 * (m * t * (t - 1) * potB H)
            = (m * t * (t - 1)) * (2 * potB H) := by ring
          _ ≤ (m * t * (t - 1)) * A_p := Nat.mul_le_mul_left _ h2B
          _ = (A_p * t) * (m * (t - 1)) := by ring
      have ht_sub : m * (t - 1) + m = m * t := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
      have hcore : 4 * A_p * t + 4 * A_p + m * (t - 1) ≤ 2 * m * t + 2 := by nlinarith
      have hlhs : 2 * ((A_p * t) * (A_p * t + (k - 1) + A_p * t)) ≤
          (A_p * t) * (4 * A_p * t + 4 * A_p) := by
        have hk1 : k - 1 ≤ 2 * A_p := (Nat.sub_le k 1).trans hk_le
        have hsum : 2 * (A_p * t + (k - 1) + A_p * t) ≤ 4 * A_p * t + 4 * A_p := by
          have : 2 * (A_p * t + (k - 1) + A_p * t) = 4 * A_p * t + 2 * (k - 1) := by ring
          omega
        calc 2 * ((A_p * t) * (A_p * t + (k - 1) + A_p * t))
            = (A_p * t) * (2 * (A_p * t + (k - 1) + A_p * t)) := by ring
          _ ≤ (A_p * t) * (4 * A_p * t + 4 * A_p) := Nat.mul_le_mul_left _ hsum
      nlinarith
    omega
  exact hasRainbow_of_potential_averaging c hn H hk A_p hA (A_p * t) hM0 hineq

/-! ### 4. Stage 1a: Rainbow-Core Sequential Random Embedding (`seqProbCore`) -/

section CoreSeqEmbed

variable {n m t k : ℕ} (c : BalancedColoring n m t) (H : SimpleGraph (Fin k))
variable (H_bip : SimpleGraph (Fin k))
variable {d d_A' e_A a a_core a_hi : ℕ} (eA : Fin a → Fin k)

/-- Backward neighbors of step `r` inside `A_core` (under `H`). -/
noncomputable def coreBack (r : ℕ) (hr : r < a) : Finset (Fin r) :=
  Finset.univ.filter fun j : Fin r => H.Adj (eA ⟨j.1, by omega⟩) (eA ⟨r, hr⟩)

/-- Colors already used by edges of `H` inside `{0, ..., r-1}`. -/
noncomputable def coreUsedColors (r : ℕ) (hr : r < a) (φ : Fin r → Fin n) : Finset (Fin m) :=
  (Finset.univ.filter fun p : Fin r × Fin r =>
      p.1.val < p.2.val ∧ H.Adj (eA ⟨p.1.1, by omega⟩) (eA ⟨p.2.1, by omega⟩)).image
    fun p => c.color (φ p.1) (φ p.2)

/-- Step-`r` forbidden vertices for the rainbow-core sequential embedding. -/
noncomputable def forbSetCore (r : ℕ) (hr : r < a) (φ : Fin r → Fin n) : Finset (Fin n) :=
  let used := Finset.univ.image φ
  let badCherry :=
    if r < a_core then
      Finset.univ.filter fun v : Fin n =>
        200 * a_core * t < ∑ j : Fin r, same c (φ j) v
    else if r < a_hi then
      Finset.univ.filter fun v : Fin n =>
        200 * a_hi * t < ∑ j : Fin r, same c (φ j) v
    else
      (H_bip.neighborFinset (eA ⟨r, hr⟩)).biUnion fun w =>
        Finset.univ.filter fun v : Fin n =>
          m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (φ j) v
  let badCoreCol :=
    if r < a_core then
      (coreBack H eA r hr).biUnion fun j =>
        (coreUsedColors c H eA r hr φ).biUnion fun col =>
          c.colorNeighbors (φ j) col
    else ∅
  let badCoreCherry :=
    if r < a_core then
      (coreBack H eA r hr).biUnion fun j₂ =>
        ((coreBack H eA r hr).filter fun j₁ => j₁.val < j₂.val).biUnion fun j₁ =>
          Finset.univ.filter fun v : Fin n =>
            v ≠ φ j₁ ∧ v ≠ φ j₂ ∧ c.color (φ j₁) v = c.color (φ j₂) v
    else ∅
  used ∪ badCherry ∪ badCoreCol ∪ badCoreCherry

/-- Step-`r` available candidate vertices for the rainbow-core sequential embedding. -/
noncomputable def availSetCore (r : ℕ) (hr : r < a) (φ : Fin r → Fin n) : Finset (Fin n) :=
  Finset.univ \ forbSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ

private lemma card_coreUsedColors_le (r : ℕ) (hr : r < a) (φ : Fin r → Fin n)
    (heA_inj : Function.Injective eA)
    (hA_core_edges : ∀ i j : Fin a, H.Adj (eA i) (eA j) → i.val < a_core ∧ j.val < a_core)
    (hcore_eA : (Finset.univ.filter fun p : Fin a × Fin a =>
      p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).card ≤ e_A) :
    (coreUsedColors c H eA r hr φ).card ≤ e_A := by
  let _ := hA_core_edges
  let _ := heA_inj
  unfold coreUsedColors
  refine Finset.card_image_le.trans ?_
  refine (Finset.card_le_card_of_injOn
    (fun p : Fin r × Fin r => ((⟨p.1.1, by omega⟩ : Fin a), (⟨p.2.1, by omega⟩ : Fin a)))
    (fun p hp => by
      rcases mem_filter.mp hp with ⟨_, hlt, ha⟩
      exact mem_filter.mpr ⟨mem_univ _, hlt, ha⟩)
    (fun p1 _ p2 _ heq => by
      have h1 := congrArg (fun q : Fin a × Fin a => q.1.1) heq
      have h2 := congrArg (fun q : Fin a × Fin a => q.2.1) heq
      exact Prod.ext (Fin.ext h1) (Fin.ext h2))).trans hcore_eA

lemma availSetCore_card_ge (hn : n = m * t + 1) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (heA_inj : Function.Injective eA)
    (hcore_le_hi : a_core ≤ a_hi) (hhi_le_a : a_hi ≤ a)
    (hcore_deg : ∀ r : ℕ, (hr : r < a_core) → (coreBack H eA r (by omega)).card ≤ d_A')
    (hA_core_edges : ∀ i j : Fin a, H.Adj (eA i) (eA j) → i.val < a_core ∧ j.val < a_core)
    (hcore_eA : (Finset.univ.filter fun p : Fin a × Fin a =>
      p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).card ≤ e_A)
    (hdegB : ∀ w : Fin k, (∃ j : Fin a, H_bip.Adj (eA j) w) → (H_bip.neighborFinset w).card ≤ d)
    (hA_lo : ∀ i : Fin a, a_hi ≤ i.val → (H_bip.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m)
    (hsize_a : 200 * a ≤ n) (hmt_n : m * t ≤ n)
    (hcore_pot : 200000 * d_A' * e_A ≤ m)
    (ha_core_le_2e : a_core ≤ 2 * e_A)
    (r : ℕ) (hr : r < a) (φ : Fin r → Fin n)
    (hhi_core : ∀ i : Fin r, i.val < a_core →
      ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), same c (φ j) (φ i) ≤ 200 * a_core * t) :
    98 * n ≤ 100 * (availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ).card := by
  let _ := hd
  let used := Finset.univ.image φ
  have hused_le : 200 * used.card ≤ n := by
    have hc : used.card ≤ r := Finset.card_image_le.trans (by simp)
    omega
  have hbd_cherry :
      let badCherry :=
        if r < a_core then
          Finset.univ.filter fun v : Fin n => 200 * a_core * t < ∑ j : Fin r, same c (φ j) v
        else if r < a_hi then
          Finset.univ.filter fun v : Fin n => 200 * a_hi * t < ∑ j : Fin r, same c (φ j) v
        else
          (H_bip.neighborFinset (eA ⟨r, hr⟩)).biUnion fun w =>
            Finset.univ.filter fun v : Fin n =>
              m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
                same c (φ j) v
      100 * (badCherry \ used).card ≤ m * t := by
    intro badCherry
    by_cases hrc : r < a_core
    · dsimp [badCherry]; rw [if_pos hrc]
      set B1 := (Finset.univ.filter fun v : Fin n => 200 * a_core * t < ∑ j : Fin r, same c (φ j) v) \ used
      have hsum_le : ∑ v ∈ B1, ∑ j : Fin r, same c (φ j) v ≤ a_core * (m * t * t) := by
        rw [Finset.sum_comm]
        calc ∑ j : Fin r, ∑ v ∈ B1, same c (φ j) v
            ≤ ∑ j : Fin r, ∑ v ∈ Finset.univ.erase (φ j), same c (φ j) v :=
              Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset fun v hv =>
                Finset.mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hv).2 (heq ▸ Finset.mem_image_of_mem _ (mem_univ j)), mem_univ v⟩
          _ = r * (m * t * (t - 1)) := by simp [sum_same_ne_eq c hn]
          _ ≤ a_core * (m * t * t) := Nat.mul_le_mul hrc.le (Nat.mul_le_mul_left _ (Nat.sub_le t 1))
      have hlb : B1.card * (200 * a_core * t) ≤ ∑ v ∈ B1, ∑ j : Fin r, same c (φ j) v := by
        calc B1.card * (200 * a_core * t) = ∑ _v ∈ B1, (200 * a_core * t) := by simp
          _ ≤ _ := Finset.sum_le_sum fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.le
      have hpos : 0 < a_core * t := Nat.mul_pos (by omega) ht
      nlinarith
    · by_cases hrh : r < a_hi
      · dsimp [badCherry]; rw [if_neg hrc, if_pos hrh]
        set B1 := (Finset.univ.filter fun v : Fin n => 200 * a_hi * t < ∑ j : Fin r, same c (φ j) v) \ used
        have hsum_le : ∑ v ∈ B1, ∑ j : Fin r, same c (φ j) v ≤ a_hi * (m * t * t) := by
          rw [Finset.sum_comm]
          calc ∑ j : Fin r, ∑ v ∈ B1, same c (φ j) v
              ≤ ∑ j : Fin r, ∑ v ∈ Finset.univ.erase (φ j), same c (φ j) v :=
                Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset fun v hv =>
                  Finset.mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hv).2 (heq ▸ Finset.mem_image_of_mem _ (mem_univ j)), mem_univ v⟩
            _ = r * (m * t * (t - 1)) := by simp [sum_same_ne_eq c hn]
            _ ≤ a_hi * (m * t * t) := Nat.mul_le_mul hrh.le (Nat.mul_le_mul_left _ (Nat.sub_le t 1))
        have hlb : B1.card * (200 * a_hi * t) ≤ ∑ v ∈ B1, ∑ j : Fin r, same c (φ j) v := by
          calc B1.card * (200 * a_hi * t) = ∑ _v ∈ B1, (200 * a_hi * t) := by simp
            _ ≤ _ := Finset.sum_le_sum fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.le
        have hpos : 0 < a_hi * t := Nat.mul_pos (by omega) ht
        nlinarith
      · dsimp [badCherry]; rw [if_neg hrc, if_neg hrh]
        have hlo := hA_lo ⟨r, hr⟩ (Nat.le_of_not_lt hrh)
        have hbi : ∀ U : Finset (Fin k),
            ((U.biUnion fun w => Finset.univ.filter fun v : Fin n =>
              m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
                same c (φ j) v) \ used).card ≤
            ∑ w ∈ U, ((Finset.univ.filter fun v : Fin n =>
              m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
                same c (φ j) v) \ used).card := by
          intro U; induction U using Finset.induction_on with
          | empty => simp
          | @insert w U hw ihU =>
            rw [Finset.biUnion_insert, Finset.union_sdiff_distrib, Finset.sum_insert hw]
            exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ihU _)
        have hper : ∀ w ∈ H_bip.neighborFinset (eA ⟨r, hr⟩),
            ((Finset.univ.filter fun v : Fin n =>
              m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
                same c (φ j) v) \ used).card ≤ 200 * d ^ 2 * t := by
          intro w hw
          set Bw := (Finset.univ.filter fun v : Fin n =>
            m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
              same c (φ j) v) \ used
          set Jw := Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w)
          have hJw_card : Jw.card ≤ d :=
            (Finset.card_le_card_of_injOn (fun j : Fin r => eA ⟨j.1, by omega⟩)
              (fun j hj => (SimpleGraph.mem_neighborFinset H_bip w _).mpr ((mem_filter.mp hj).2 : H_bip.Adj _ w).symm)
              (fun _ _ _ _ heq => Fin.ext (by simpa using congrArg Fin.val (heA_inj heq)))).trans
              (hdegB w ⟨⟨r, hr⟩, (SimpleGraph.mem_neighborFinset _ _ _).mp hw⟩)
          have hsum_le : ∑ v ∈ Bw, ∑ j ∈ Jw, same c (φ j) v ≤ d * (m * t * t) := by
            rw [Finset.sum_comm]
            calc ∑ j ∈ Jw, ∑ v ∈ Bw, same c (φ j) v
                ≤ ∑ j ∈ Jw, ∑ v ∈ Finset.univ.erase (φ j), same c (φ j) v :=
                  Finset.sum_le_sum fun j _ => Finset.sum_le_sum_of_subset fun v hv =>
                    Finset.mem_erase.mpr ⟨fun heq => (mem_sdiff.mp hv).2 (heq ▸ Finset.mem_image_of_mem _ (mem_univ j)), mem_univ v⟩
              _ = Jw.card * (m * t * (t - 1)) := by simp [sum_same_ne_eq c hn]
              _ ≤ d * (m * t * t) := Nat.mul_le_mul hJw_card (Nat.mul_le_mul_left _ (Nat.sub_le t 1))
          have hlb : Bw.card * (m * t) ≤ 200 * d * ∑ v ∈ Bw, ∑ j ∈ Jw, same c (φ j) v := by
            calc Bw.card * (m * t) = ∑ _v ∈ Bw, (m * t) := by simp
              _ ≤ ∑ v ∈ Bw, 200 * d * ∑ j ∈ Jw, same c (φ j) v :=
                  Finset.sum_le_sum fun v hv => (mem_filter.mp (mem_sdiff.mp hv).1).2.le
              _ = 200 * d * ∑ v ∈ Bw, ∑ j ∈ Jw, same c (φ j) v := (Finset.mul_sum _ _ _).symm
          have hmt_pos : 0 < m * t := by
            by_cases hm0 : m = 0
            · subst hm0; omega
            · exact Nat.mul_pos (Nat.pos_of_ne_zero hm0) ht
          nlinarith
        calc 100 * ((H_bip.neighborFinset (eA ⟨r, hr⟩)).biUnion _ \ used).card
            ≤ 100 * ∑ w ∈ H_bip.neighborFinset (eA ⟨r, hr⟩), 200 * d ^ 2 * t :=
              Nat.mul_le_mul_left 100 ((hbi _).trans (Finset.sum_le_sum hper))
          _ = (H_bip.neighborFinset (eA ⟨r, hr⟩)).card * (20000 * d ^ 2) * t := by
              rw [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ m * t := Nat.mul_le_mul_right t hlo
  have hbd_col :
      let badCoreCol :=
        if r < a_core then
          (coreBack H eA r hr).biUnion fun j =>
            (coreUsedColors c H eA r hr φ).biUnion fun col => c.colorNeighbors (φ j) col
        else ∅
      badCoreCol.card ≤ d_A' * e_A * t := by
    intro badCoreCol
    by_cases hrc : r < a_core
    · simp only [badCoreCol, if_pos hrc]
      have hc1 := hcore_deg r hrc
      have hc2 := card_coreUsedColors_le c H eA r hr φ heA_inj hA_core_edges hcore_eA
      calc _ ≤ ∑ j ∈ coreBack H eA r hr, ∑ col ∈ coreUsedColors c H eA r hr φ,
              (c.colorNeighbors (φ j) col).card :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        _ = (coreBack H eA r hr).card * (coreUsedColors c H eA r hr φ).card * t := by
            simp [c.card_colorNeighbors, mul_assoc]
        _ ≤ d_A' * e_A * t := Nat.mul_le_mul_right t (Nat.mul_le_mul hc1 hc2)
    · simp [badCoreCol, if_neg hrc]
  have hbd_cch :
      let badCoreCherry :=
        if r < a_core then
          (coreBack H eA r hr).biUnion fun j₂ =>
            ((coreBack H eA r hr).filter fun j₁ => j₁.val < j₂.val).biUnion fun j₁ =>
              Finset.univ.filter fun v : Fin n =>
                v ≠ φ j₁ ∧ v ≠ φ j₂ ∧ c.color (φ j₁) v = c.color (φ j₂) v
        else ∅
      badCoreCherry.card ≤ d_A' * (200 * a_core * t) := by
    intro badCoreCherry
    by_cases hrc : r < a_core
    · simp only [badCoreCherry, if_pos hrc]
      have hc1 := hcore_deg r hrc
      calc _ ≤ ∑ j₂ ∈ coreBack H eA r hr,
              ∑ j₁ ∈ (coreBack H eA r hr).filter (fun j₁ => j₁.val < j₂.val),
                same c (φ j₁) (φ j₂) :=
            Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
        _ ≤ ∑ j₂ ∈ coreBack H eA r hr,
              ∑ j₁ ∈ Finset.univ.filter (fun j₁ : Fin r => j₁.val < j₂.val),
                same c (φ j₁) (φ j₂) :=
            Finset.sum_le_sum fun j₂ _ => Finset.sum_le_sum_of_subset fun j₁ h =>
              mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩
        _ ≤ ∑ _j₂ ∈ coreBack H eA r hr, (200 * a_core * t) :=
            Finset.sum_le_sum fun j₂ _ => hhi_core j₂ (lt_trans j₂.2 hrc)
        _ = (coreBack H eA r hr).card * (200 * a_core * t) := by simp
        _ ≤ d_A' * (200 * a_core * t) := Nat.mul_le_mul_right _ hc1
    · simp [badCoreCherry, if_neg hrc]
  have hcol_sum : 200 * (d_A' * e_A * t + d_A' * (200 * a_core * t)) ≤ m * t := by
    have h1 : 200 * (d_A' * e_A + d_A' * (200 * a_core)) ≤ 200000 * d_A' * e_A := by
      have : d_A' * (200 * a_core) ≤ d_A' * (400 * e_A) :=
        Nat.mul_le_mul_left d_A' (by omega)
      nlinarith
    have h2 : 200 * (d_A' * e_A + d_A' * (200 * a_core)) * t ≤ m * t :=
      Nat.mul_le_mul_right t (h1.trans hcore_pot)
    linarith
  have hforb_le : (forbSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ).card ≤
      used.card +
      ((if r < a_core then Finset.univ.filter fun v : Fin n => 200 * a_core * t < ∑ j : Fin r, same c (φ j) v
        else if r < a_hi then Finset.univ.filter fun v : Fin n => 200 * a_hi * t < ∑ j : Fin r, same c (φ j) v
        else (H_bip.neighborFinset (eA ⟨r, hr⟩)).biUnion fun w =>
          Finset.univ.filter fun v : Fin n =>
            m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
              same c (φ j) v) \ used).card +
      (if r < a_core then (coreBack H eA r hr).biUnion fun j =>
          (coreUsedColors c H eA r hr φ).biUnion fun col => c.colorNeighbors (φ j) col else ∅).card +
      (if r < a_core then (coreBack H eA r hr).biUnion fun j₂ =>
          ((coreBack H eA r hr).filter fun j₁ => j₁.val < j₂.val).biUnion fun j₁ =>
            Finset.univ.filter fun v : Fin n =>
              v ≠ φ j₁ ∧ v ≠ φ j₂ ∧ c.color (φ j₁) v = c.color (φ j₂) v else ∅).card := by
    unfold forbSetCore
    set S1 := used
    set S2 := if r < a_core then Finset.univ.filter fun v : Fin n => 200 * a_core * t < ∑ j : Fin r, same c (φ j) v
      else if r < a_hi then Finset.univ.filter fun v : Fin n => 200 * a_hi * t < ∑ j : Fin r, same c (φ j) v
      else (H_bip.neighborFinset (eA ⟨r, hr⟩)).biUnion fun w =>
        Finset.univ.filter fun v : Fin n =>
          m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (φ j) v
    set S3 := if r < a_core then (coreBack H eA r hr).biUnion fun j =>
        (coreUsedColors c H eA r hr φ).biUnion fun col => c.colorNeighbors (φ j) col else ∅
    set S4 := if r < a_core then (coreBack H eA r hr).biUnion fun j₂ =>
        ((coreBack H eA r hr).filter fun j₁ => j₁.val < j₂.val).biUnion fun j₁ =>
          Finset.univ.filter fun v : Fin n =>
            v ≠ φ j₁ ∧ v ≠ φ j₂ ∧ c.color (φ j₁) v = c.color (φ j₂) v else ∅
    have hu12 : S1 ∪ S2 = S1 ∪ (S2 \ S1) := by ext v; by_cases hv : v ∈ S1 <;> simp [hv]
    calc (S1 ∪ S2 ∪ S3 ∪ S4).card
        ≤ (S1 ∪ S2 ∪ S3).card + S4.card := Finset.card_union_le _ _
      _ ≤ (S1 ∪ S2).card + S3.card + S4.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ (S1.card + (S2 \ S1).card) + S3.card + S4.card := by
            rw [hu12]; exact Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hsd : (availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ).card +
      (forbSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ).card = n := by
    unfold availSetCore
    have := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (forbSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r hr φ))
    simpa [Finset.card_univ, Fintype.card_fin] using this
  omega

/-- Inductive sequential distribution for the rainbow-core embedding (uses `univ` fallback
only off the support, so `sum_eq_one` and `marginal_le` hold unconditionally). -/
noncomputable def seqProbCore (hn : n = m * t + 1) :
    (r : ℕ) → r ≤ a → FinProb (Fin r → Fin n)
  | 0, _ =>
    { w := fun _ => 1
      nonneg := fun _ => by norm_num
      sum_eq_one := by
        have : (Finset.univ : Finset (Fin 0 → Fin n)).card = 1 := by simp
        rw [Finset.sum_const, this]; norm_num }
  | r + 1, hr =>
    let prev := seqProbCore hn r (by omega)
    let av : (Fin r → Fin n) → Finset (Fin n) :=
      fun φ =>
        let raw := availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r (by omega) φ
        if 98 * n ≤ 100 * raw.card then raw else Finset.univ
    { w := fun ψ =>
        prev.w (Fin.init ψ) *
          if ψ (Fin.last r) ∈ av (Fin.init ψ) then 1 / ((av (Fin.init ψ)).card : ℝ) else 0
      nonneg := fun ψ => mul_nonneg (prev.nonneg _) (by split_ifs <;> positivity)
      sum_eq_one := by
        rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) => Fin n))]
        rw [Fintype.sum_prod_type]
        calc ∑ x : Fin n, ∑ φ : Fin r → Fin n,
                prev.w (Fin.init (Fin.snoc (α := fun _ => Fin n) φ x)) *
                  (if Fin.snoc (α := fun _ => Fin n) φ x (Fin.last r) ∈
                      av (Fin.init (Fin.snoc (α := fun _ => Fin n) φ x))
                   then 1 / ((av (Fin.init (Fin.snoc (α := fun _ => Fin n) φ x))).card : ℝ) else 0)
            = ∑ φ : Fin r → Fin n, prev.w φ *
                ∑ x : Fin n, (if x ∈ av φ then 1 / ((av φ).card : ℝ) else 0) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun φ _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by simp only [Fin.init_snoc, Fin.snoc_last]
          _ = ∑ φ : Fin r → Fin n, prev.w φ * 1 := by
              refine Finset.sum_congr rfl fun φ _ => ?_
              congr 1
              have hcard_ge : 98 * n ≤ 100 * (av φ).card := by
                dsimp [av]; split_ifs with h
                · exact h
                · simp only [Finset.card_univ, Fintype.card_fin]; omega
              have hpos : 0 < (av φ).card := by omega
              have hposR : (0 : ℝ) < ((av φ).card : ℝ) := by exact_mod_cast hpos
              rw [← Finset.sum_filter,
                show Finset.univ.filter (fun x : Fin n => x ∈ av φ) = av φ from
                  Finset.ext fun x => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ x),
                Finset.sum_const, nsmul_eq_mul]
              exact mul_one_div_cancel hposR.ne'
          _ = 1 := by simp only [mul_one, prev.sum_eq_one] }

/-- Every positive-weight embedding in `seqProbCore` is injective, **rainbow on `H[A]`**,
and satisfies the exact `A_hi`/`A_lo` monochromatic-cherry bounds on `H_bip`. -/
lemma seqProbCore_support_good (hn : n = m * t + 1) (ht : 1 ≤ t) (hd : 1 ≤ d)
    (heA_inj : Function.Injective eA)
    (hcore_le_hi : a_core ≤ a_hi) (hhi_le_a : a_hi ≤ a)
    (hcore_deg : ∀ r : ℕ, (hr : r < a_core) → (coreBack H eA r (by omega)).card ≤ d_A')
    (hA_core_edges : ∀ i j : Fin a, H.Adj (eA i) (eA j) → i.val < a_core ∧ j.val < a_core)
    (hcore_eA : (Finset.univ.filter fun p : Fin a × Fin a =>
      p.1.val < p.2.val ∧ H.Adj (eA p.1) (eA p.2)).card ≤ e_A)
    (hdegB : ∀ w : Fin k, (∃ j : Fin a, H_bip.Adj (eA j) w) → (H_bip.neighborFinset w).card ≤ d)
    (hA_lo : ∀ i : Fin a, a_hi ≤ i.val → (H_bip.neighborFinset (eA i)).card * (20000 * d ^ 2) ≤ m)
    (hsize_a : 200 * a ≤ n) (hmt_n : m * t ≤ n)
    (hcore_pot : 200000 * d_A' * e_A ≤ m)
    (ha_core_le_2e : a_core ≤ 2 * e_A) :
    ∀ (r : ℕ) (hr : r ≤ a) (φ : Fin r → Fin n),
      0 < (seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn r hr).w φ →
      Function.Injective φ ∧
      (∀ i₁ j₁ i₂ j₂ : Fin r, i₁.val < j₁.val → i₂.val < j₂.val →
        H.Adj (eA ⟨i₁.1, by omega⟩) (eA ⟨j₁.1, by omega⟩) →
        H.Adj (eA ⟨i₂.1, by omega⟩) (eA ⟨j₂.1, by omega⟩) →
        c.color (φ i₁) (φ j₁) = c.color (φ i₂) (φ j₂) →
        i₁ = i₂ ∧ j₁ = j₂) ∧
      (∀ i : Fin r, i.val < a_core →
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), same c (φ j) (φ i) ≤ 200 * a_core * t) ∧
      (∀ i : Fin r, i.val < a_hi →
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val), same c (φ j) (φ i) ≤ 200 * a_hi * t) ∧
      (∀ i : Fin r, a_hi ≤ i.val → ∀ w ∈ H_bip.neighborFinset (eA ⟨i.1, by omega⟩),
        200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i.val ∧ H_bip.Adj (eA ⟨j.1, by omega⟩) w),
          same c (φ j) (φ i) ≤ m * t)
  | 0, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, hr, ψ, hpos => by
    unfold seqProbCore at hpos; dsimp only at hpos
    have hprev_pos : 0 < (seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn r (by omega)).w (Fin.init ψ) := by
      by_contra h; push Not at h
      have h0 := le_antisymm h ((seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn r (by omega)).nonneg _)
      simp [h0] at hpos
    rcases seqProbCore_support_good hn ht hd heA_inj hcore_le_hi hhi_le_a hcore_deg hA_core_edges hcore_eA
        hdegB hA_lo hsize_a hmt_n hcore_pot ha_core_le_2e r (by omega) (Fin.init ψ) hprev_pos
      with ⟨hinj, hrain, hhi_c, hhi, hlo⟩
    have hraw_ge : 98 * n ≤ 100 * (availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi)
        eA r (by omega) (Fin.init ψ)).card :=
      availSetCore_card_ge c H H_bip eA hn ht hd heA_inj hcore_le_hi hhi_le_a hcore_deg hA_core_edges hcore_eA
        hdegB hA_lo hsize_a hmt_n hcore_pot ha_core_le_2e r (by omega) (Fin.init ψ) hhi_c
    have hmem : ψ (Fin.last r) ∈ availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi)
        eA r (by omega) (Fin.init ψ) := by
      by_contra h; simp [hraw_ge, h] at hpos
    have hnf : ψ (Fin.last r) ∉ forbSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi)
        eA r (by omega) (Fin.init ψ) := (mem_sdiff.mp hmem).2
    have hsum_cast : ∀ (i' : Fin r),
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i'.castSucc.val), same c (ψ j) (ψ i'.castSucc) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i'.val), same c (Fin.init ψ j) (Fin.init ψ i') := by
      intro i'
      cases r with
      | zero => exact i'.elim0
      | succ r' =>
        refine Finset.sum_nbij'
          (fun j : Fin (r' + 2) => if h : j.1 < r' + 1 then ⟨j.1, h⟩ else ⟨0, by omega⟩)
          (fun j : Fin (r' + 1) => j.castSucc) ?_ ?_ ?_ ?_ ?_
        · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2
          have hr' : j.1 < r' + 1 := lt_trans hlt i'.2
          simp only [mem_filter, mem_univ, true_and, dif_pos hr']; exact hlt
        · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2⟩
        · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2
          have hr' : j.1 < r' + 1 := lt_trans hlt i'.2; simp [hr']
        · intro j _; simp [j.2]
        · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2
          have hr' : j.1 < r' + 1 := lt_trans hlt i'.2; simp [hr', Fin.init]
    have hsum_last :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < (Fin.last r).val), same c (ψ j) (ψ (Fin.last r)) =
        ∑ j : Fin r, same c (Fin.init ψ j) (ψ (Fin.last r)) := by
      cases r with
      | zero => simp
      | succ r' =>
        refine Finset.sum_nbij'
          (fun j : Fin (r' + 2) => if h : j.1 < r' + 1 then ⟨j.1, h⟩ else ⟨0, by omega⟩)
          (fun j : Fin (r' + 1) => j.castSucc) ?_ ?_ ?_ ?_ ?_
        · intro j _; exact mem_univ _
        · intro j _; exact mem_filter.mpr ⟨mem_univ _, by simp [j.2]⟩
        · intro j hj; have hlt : j.1 < r' + 1 := (mem_filter.mp hj).2; simp [hlt]
        · intro j _; simp [j.2]
        · intro j hj; have hlt : j.1 < r' + 1 := (mem_filter.mp hj).2; simp [hlt, Fin.init]
    have hinj' : Function.Injective ψ := by
      intro i j hij
      refine Fin.lastCases (motive := fun i => ∀ j, ψ i = ψ j → i = j) ?_ (fun i' => ?_) i j hij
      · intro j hij
        refine Fin.lastCases (motive := fun j => ψ (Fin.last r) = ψ j → Fin.last r = j) (fun _ => rfl) (fun j' hij' => ?_) j hij
        exfalso; apply hnf; unfold forbSetCore
        refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
        have : Fin.init ψ j' = ψ (Fin.last r) := by simpa [Fin.init] using hij'.symm
        exact this ▸ Finset.mem_image_of_mem _ (mem_univ j')
      · intro j hij
        refine Fin.lastCases (motive := fun j => ψ i'.castSucc = ψ j → i'.castSucc = j) (fun hij' => ?_) (fun j' hij' => ?_) j hij
        · exfalso; apply hnf; unfold forbSetCore
          refine mem_union_left _ (mem_union_left _ (mem_union_left _ ?_))
          have : Fin.init ψ i' = ψ (Fin.last r) := by simpa [Fin.init] using hij'
          exact this ▸ Finset.mem_image_of_mem _ (mem_univ i')
        · exact congrArg Fin.castSucc (hinj (by simpa [Fin.init] using hij'))
    refine ⟨hinj', ?_, ?_, ?_, ?_⟩
    · -- Rainbow on `H[A]`
      intro i1 j1 i2 j2 h1 h2 ha1 ha2 hc
      by_cases hj1 : j1.val = r <;> by_cases hj2 : j2.val = r
      · have hj_eq : j1 = j2 := Fin.ext (hj1.trans hj2.symm)
        subst hj_eq
        refine ⟨?_, rfl⟩
        by_contra hne
        have hrc : r < a_core := hj1 ▸ (hA_core_edges ⟨i1.1, by omega⟩ ⟨j1.1, by omega⟩ ha1).2
        have hni1 : i1.val < r := by omega
        have hni2 : i2.val < r := by omega
        let k1 : Fin r := ⟨i1.1, hni1⟩
        let k2 : Fin r := ⟨i2.1, hni2⟩
        have hk1_mem : k1 ∈ coreBack H eA r (by omega) :=
          mem_filter.mpr ⟨mem_univ _, by simpa [k1, hj1] using ha1⟩
        have hk2_mem : k2 ∈ coreBack H eA r (by omega) :=
          mem_filter.mpr ⟨mem_univ _, by simpa [k2, hj1] using ha2⟩
        have hv1 : ψ (Fin.last r) ≠ Fin.init ψ k1 :=
          hinj'.ne (fun he => by have := congrArg Fin.val he; simp [k1] at this; omega)
        have hv2 : ψ (Fin.last r) ≠ Fin.init ψ k2 :=
          hinj'.ne (fun he => by have := congrArg Fin.val he; simp [k2] at this; omega)
        have hcol_eq : c.color (Fin.init ψ k1) (ψ (Fin.last r)) = c.color (Fin.init ψ k2) (ψ (Fin.last r)) := by
          have e1 : ψ j1 = ψ (Fin.last r) := congrArg ψ (Fin.ext hj1)
          have e2 : ψ i1 = Fin.init ψ k1 := rfl
          have e3 : ψ i2 = Fin.init ψ k2 := rfl
          rw [e1, e2, e3] at hc; exact hc
        apply hnf; unfold forbSetCore
        apply mem_union_right; rw [if_pos hrc]
        rcases lt_or_gt_of_ne (show k1.1 ≠ k2.1 from fun h => hne (Fin.ext h)) with hlt | hgt
        · exact Finset.mem_biUnion.mpr ⟨k2, hk2_mem,
            Finset.mem_biUnion.mpr ⟨k1, mem_filter.mpr ⟨hk1_mem, hlt⟩,
              mem_filter.mpr ⟨mem_univ _, hv1, hv2, hcol_eq⟩⟩⟩
        · exact Finset.mem_biUnion.mpr ⟨k1, hk1_mem,
            Finset.mem_biUnion.mpr ⟨k2, mem_filter.mpr ⟨hk2_mem, hgt⟩,
              mem_filter.mpr ⟨mem_univ _, hv2, hv1, hcol_eq.symm⟩⟩⟩
      · exfalso
        have hrc : r < a_core := hj1 ▸ (hA_core_edges ⟨i1.1, by omega⟩ ⟨j1.1, by omega⟩ ha1).2
        let k1 : Fin r := ⟨i1.1, by omega⟩
        let k2 : Fin r := ⟨i2.1, by omega⟩
        let l2 : Fin r := ⟨j2.1, by omega⟩
        have hk1_mem : k1 ∈ coreBack H eA r (by omega) :=
          mem_filter.mpr ⟨mem_univ _, by simpa [k1, hj1] using ha1⟩
        have hcol_used : c.color (Fin.init ψ k2) (Fin.init ψ l2) ∈ coreUsedColors c H eA r (by omega) (Fin.init ψ) :=
          Finset.mem_image.mpr ⟨(k2, l2), mem_filter.mpr ⟨mem_univ _, h2, ha2⟩, rfl⟩
        have heq_c : c.color (ψ (Fin.last r)) (Fin.init ψ k1) = c.color (Fin.init ψ k2) (Fin.init ψ l2) := by
          have e1 : ψ j1 = ψ (Fin.last r) := congrArg ψ (Fin.ext hj1)
          rw [c.symm]; rw [e1] at hc; exact hc
        apply hnf; unfold forbSetCore
        refine mem_union_left _ (mem_union_right _ ?_)
        rw [if_pos hrc]
        exact Finset.mem_biUnion.mpr ⟨k1, hk1_mem,
          Finset.mem_biUnion.mpr ⟨c.color (Fin.init ψ k2) (Fin.init ψ l2), hcol_used,
            BalancedColoring.mem_colorNeighbors.mpr
              ⟨hinj'.ne (fun he => by have := congrArg Fin.val he; simp [k1] at this; omega),
               by rw [c.symm]; exact heq_c⟩⟩⟩
      · exfalso
        have hrc : r < a_core := hj2 ▸ (hA_core_edges ⟨i2.1, by omega⟩ ⟨j2.1, by omega⟩ ha2).2
        let k2 : Fin r := ⟨i2.1, by omega⟩
        let k1 : Fin r := ⟨i1.1, by omega⟩
        let l1 : Fin r := ⟨j1.1, by omega⟩
        have hk2_mem : k2 ∈ coreBack H eA r (by omega) :=
          mem_filter.mpr ⟨mem_univ _, by simpa [k2, hj2] using ha2⟩
        have hcol_used : c.color (Fin.init ψ k1) (Fin.init ψ l1) ∈ coreUsedColors c H eA r (by omega) (Fin.init ψ) :=
          Finset.mem_image.mpr ⟨(k1, l1), mem_filter.mpr ⟨mem_univ _, h1, ha1⟩, rfl⟩
        have heq_c : c.color (ψ (Fin.last r)) (Fin.init ψ k2) = c.color (Fin.init ψ k1) (Fin.init ψ l1) := by
          have e2 : ψ j2 = ψ (Fin.last r) := congrArg ψ (Fin.ext hj2)
          rw [c.symm]; rw [e2] at hc; exact hc.symm
        apply hnf; unfold forbSetCore
        refine mem_union_left _ (mem_union_right _ ?_)
        rw [if_pos hrc]
        exact Finset.mem_biUnion.mpr ⟨k2, hk2_mem,
          Finset.mem_biUnion.mpr ⟨c.color (Fin.init ψ k1) (Fin.init ψ l1), hcol_used,
            BalancedColoring.mem_colorNeighbors.mpr
              ⟨hinj'.ne (fun he => by have := congrArg Fin.val he; simp [k2] at this; omega),
               by rw [c.symm]; exact heq_c⟩⟩⟩
      · rcases hrain ⟨i1.1, by omega⟩ ⟨j1.1, by omega⟩ ⟨i2.1, by omega⟩ ⟨j2.1, by omega⟩
          h1 h2 ha1 ha2 hc with ⟨he1, he2⟩
        exact ⟨Fin.ext (by simpa using congrArg Fin.val he1), Fin.ext (by simpa using congrArg Fin.val he2)⟩
    · -- `hhi_c`
      intro i hi
      refine Fin.lastCases (motive := fun i => i.val < a_core →
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i.val), same c (ψ j) (ψ i) ≤ 200 * a_core * t)
        (fun hi' => ?_) (fun i' hi' => ?_) i hi
      · have hrc : r < a_core := by simpa using hi'
        have hnbad : ¬ (200 * a_core * t < ∑ j : Fin r, same c (Fin.init ψ j) (ψ (Fin.last r))) := by
          intro hlt; apply hnf; unfold forbSetCore
          exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [hrc, hlt])))
        rw [hsum_last]; exact Nat.le_of_not_lt hnbad
      · rw [hsum_cast i']; exact hhi_c i' (by simpa using hi')
    · -- `hhi`
      intro i hi
      refine Fin.lastCases (motive := fun i => i.val < a_hi →
          ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i.val), same c (ψ j) (ψ i) ≤ 200 * a_hi * t)
        (fun hi' => ?_) (fun i' hi' => ?_) i hi
      · have hrh : r < a_hi := by simpa using hi'
        rw [hsum_last]
        by_cases hrc : r < a_core
        · have hnbad : ¬ (200 * a_core * t < ∑ j : Fin r, same c (Fin.init ψ j) (ψ (Fin.last r))) := by
            intro hlt; apply hnf; unfold forbSetCore
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [hrc, hlt])))
          exact (Nat.le_of_not_lt hnbad).trans (by nlinarith)
        · have hnbad : ¬ (200 * a_hi * t < ∑ j : Fin r, same c (Fin.init ψ j) (ψ (Fin.last r))) := by
            intro hlt; apply hnf; unfold forbSetCore
            exact mem_union_left _ (mem_union_left _ (mem_union_right _ (by simp [hrc, hrh, hlt])))
          exact Nat.le_of_not_lt hnbad
      · rw [hsum_cast i']; exact hhi i' (by simpa using hi')
    · -- `hlo`
      intro i hi w hw
      refine Fin.lastCases (motive := fun i => a_hi ≤ i.val → ∀ w ∈ H_bip.neighborFinset (eA ⟨i.1, by omega⟩),
          200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i.val ∧ H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (ψ j) (ψ i) ≤ m * t)
        (fun hi' w hw => ?_) (fun i' hi' w hw => ?_) i hi w hw
      · have hrh : ¬ r < a_hi := by simpa using Nat.not_lt.mpr hi'
        have hrc : ¬ r < a_core := fun h => hrh (lt_of_lt_of_le h hcore_le_hi)
        have hnbad : ¬ (m * t < 200 * d * ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (Fin.init ψ j) (ψ (Fin.last r))) := by
          intro hlt; apply hnf; unfold forbSetCore
          refine mem_union_left _ (mem_union_left _ (mem_union_right _ ?_))
          rw [if_neg hrc, if_neg hrh]
          exact Finset.mem_biUnion.mpr ⟨w, hw, mem_filter.mpr ⟨mem_univ _, hlt⟩⟩
        have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < (Fin.last r).val ∧ H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (ψ j) (ψ (Fin.last r)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => H_bip.Adj (eA ⟨j.1, by omega⟩) w),
              same c (Fin.init ψ j) (ψ (Fin.last r)) := by
          cases r with
          | zero => simp
          | succ r' =>
            refine Finset.sum_nbij'
              (fun j : Fin (r' + 2) => if h : j.1 < r' + 1 then ⟨j.1, h⟩ else ⟨0, by omega⟩)
              (fun j : Fin (r' + 1) => j.castSucc) ?_ ?_ ?_ ?_ ?_
            · intro j hj; have hlt : j.1 < r' + 1 := (mem_filter.mp hj).2.1
              have ha := (mem_filter.mp hj).2.2; simp [hlt, ha]
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, by simp [j.2], (mem_filter.mp hj).2⟩
            · intro j hj; have hlt : j.1 < r' + 1 := (mem_filter.mp hj).2.1; simp [hlt]
            · intro j _; simp [j.2]
            · intro j hj; have hlt : j.1 < r' + 1 := (mem_filter.mp hj).2.1; simp [hlt, Fin.init]
        rw [heq]; exact Nat.le_of_not_lt hnbad
      · have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (r + 1) => j.val < i'.castSucc.val ∧ H_bip.Adj (eA ⟨j.1, by omega⟩) w),
            same c (ψ j) (ψ i'.castSucc) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin r => j.val < i'.val ∧ H_bip.Adj (eA ⟨j.1, by omega⟩) w),
              same c (Fin.init ψ j) (Fin.init ψ i') := by
          cases r with
          | zero => exact i'.elim0
          | succ r' =>
            refine Finset.sum_nbij'
              (fun j : Fin (r' + 2) => if h : j.1 < r' + 1 then ⟨j.1, h⟩ else ⟨0, by omega⟩)
              (fun j : Fin (r' + 1) => j.castSucc) ?_ ?_ ?_ ?_ ?_
            · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2.1
              have hr' : j.1 < r' + 1 := lt_trans hlt i'.2
              have ha := (mem_filter.mp hj).2.2
              simp only [mem_filter, mem_univ, true_and, dif_pos hr']; exact ⟨hlt, ha⟩
            · intro j hj; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hj).2.1, (mem_filter.mp hj).2.2⟩
            · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2.1
              have hr' : j.1 < r' + 1 := lt_trans hlt i'.2; simp [hr']
            · intro j _; simp [j.2]
            · intro j hj; have hlt : j.1 < i'.1 := (mem_filter.mp hj).2.1
              have hr' : j.1 < r' + 1 := lt_trans hlt i'.2; simp [hr', Fin.init]
        rw [hsum_eq]; exact hlo i' (by simpa using hi') w (by simpa using hw)

/-- Joint injective marginal bound for `seqProbCore`. -/
lemma seqProbCore_marginal_le (hn : n = m * t + 1) (hm_pos : 0 < m) (ht : 1 ≤ t) :
    ∀ (r : ℕ) (hr : r ≤ a) (Q : Finset (Fin r)) (x : Fin r → Fin n),
      cprob (seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn r hr)
        (fun φ => ∀ i ∈ Q, φ i = x i) ≤ (1 / ((98 / 100 : ℝ) * n)) ^ Q.card
  | 0, _, Q, _ => by
    have hQ : Q = ∅ := Finset.eq_empty_of_isEmpty Q
    subst hQ; simp [cprob, ind, expVal_const]
  | r + 1, hr, Q, x => by
    let prev := seqProbCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA hn r (by omega)
    let av : (Fin r → Fin n) → Finset (Fin n) := fun φ =>
      let raw := availSetCore c H H_bip (d := d) (a_core := a_core) (a_hi := a_hi) eA r (by omega) φ
      if 98 * n ≤ 100 * raw.card then raw else Finset.univ
    let Q' : Finset (Fin r) := Finset.univ.filter fun i : Fin r => i.castSucc ∈ Q
    have hiff : ∀ (φ : Fin r → Fin n) (v : Fin n),
        (∀ i ∈ Q, Fin.snoc (α := fun _ => Fin n) φ v i = x i) ↔
        ((∀ i ∈ Q', φ i = Fin.init x i) ∧ (Fin.last r ∈ Q → v = x (Fin.last r))) := by
      intro φ v; constructor
      · intro h
        refine ⟨fun i hi => by simpa [Fin.init] using h i.castSucc (mem_filter.mp hi).2,
          fun hl => by simpa using h (Fin.last r) hl⟩
      · rintro ⟨h1, h2⟩ i hi
        refine Fin.lastCases (motive := fun i => i ∈ Q → Fin.snoc (α := fun _ => Fin n) φ v i = x i)
          (fun hi' => by simpa using h2 hi')
          (fun i' hi' => by simpa [Fin.init] using h1 i' (mem_filter.mpr ⟨mem_univ _, hi'⟩)) i hi
    have hcard_split : Q.card = Q'.card + (if Fin.last r ∈ Q then 1 else 0) := by
      have hc' : Q'.card = (Q.erase (Fin.last r)).card :=
        Finset.card_nbij (fun i : Fin r => i.castSucc)
          (fun i hi => Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, (mem_filter.mp hi).2⟩)
          (fun _ _ _ _ h => Fin.castSucc_injective r h)
          (fun j hj => by
            rcases Finset.mem_erase.mp hj with ⟨hne, hjQ⟩
            have hlt : j.1 < r := by
              have hne' : j.1 ≠ r := fun h => hne (Fin.ext h)
              have hjlt : j.1 < r + 1 := j.2; omega
            exact ⟨⟨j.1, hlt⟩, mem_filter.mpr ⟨mem_univ _, by
              have hcast : (⟨j.1, hlt⟩ : Fin r).castSucc = j := Fin.ext rfl
              rwa [hcast]⟩, Fin.ext rfl⟩)
      rw [hc']
      by_cases hl : Fin.last r ∈ Q
      · rw [if_pos hl, Finset.card_erase_add_one hl]
      · rw [if_neg hl, Finset.erase_eq_of_notMem hl, add_zero]
    unfold cprob expVal seqProbCore; dsimp only
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (r + 1) => Fin n)), Fintype.sum_prod_type]
    have hsnoc : ∀ (v : Fin n) (φ : Fin r → Fin n),
        Fin.snocEquiv (fun _ : Fin (r + 1) => Fin n) (v, φ) = Fin.snoc (α := fun _ => Fin n) φ v :=
      fun v φ => funext (Fin.snocEquiv_apply (fun _ : Fin (r + 1) => Fin n) (v, φ))
    simp_rw [hsnoc]
    have hsum_eq : ∑ v : Fin n, ∑ φ : Fin r → Fin n,
          (prev.w (Fin.init (Fin.snoc (α := fun _ => Fin n) φ v)) *
            if Fin.snoc (α := fun _ => Fin n) φ v (Fin.last r) ∈
                av (Fin.init (Fin.snoc (α := fun _ => Fin n) φ v))
            then 1 / ((av (Fin.init (Fin.snoc (α := fun _ => Fin n) φ v))).card : ℝ) else 0) *
          ind (∀ i ∈ Q, Fin.snoc (α := fun _ => Fin n) φ v i = x i) =
        ∑ φ : Fin r → Fin n, prev.w φ * ind (∀ i ∈ Q', φ i = Fin.init x i) *
          ∑ v : Fin n, (if v ∈ av φ then 1 / ((av φ).card : ℝ) else 0) *
            ind (Fin.last r ∈ Q → v = x (Fin.last r)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun φ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [Fin.init_snoc, Fin.snoc_last]
      rw [ind_congr (hiff φ v), ind_and]; ring
    rw [hsum_eq]
    have hinner : ∀ φ : Fin r → Fin n,
        ∑ v : Fin n, (if v ∈ av φ then 1 / ((av φ).card : ℝ) else 0) *
          ind (Fin.last r ∈ Q → v = x (Fin.last r)) ≤
        if Fin.last r ∈ Q then 1 / ((98 / 100 : ℝ) * n) else 1 := by
      intro φ
      have hcard_ge : 98 * n ≤ 100 * (av φ).card := by
        dsimp [av]; split_ifs with h
        · exact h
        · simp only [Finset.card_univ, Fintype.card_fin]; omega
      have hpos_n : 0 < n := by have := Nat.mul_pos hm_pos ht; omega
      have hpos : 0 < (av φ).card := by omega
      have hposR : (0 : ℝ) < ((av φ).card : ℝ) := by exact_mod_cast hpos
      have hlb : (98 / 100 : ℝ) * (n : ℝ) ≤ ((av φ).card : ℝ) := by
        have : (98 : ℝ) * (n : ℝ) ≤ 100 * ((av φ).card : ℝ) := by exact_mod_cast hcard_ge
        linarith only [this]
      by_cases hl : Fin.last r ∈ Q
      · rw [if_pos hl]
        calc _ = (if x (Fin.last r) ∈ av φ then 1 / ((av φ).card : ℝ) else 0) := by
                rw [Finset.sum_eq_single (x (Fin.last r)) (fun v _ hv => by
                  have h0 : ind (Fin.last r ∈ Q → v = x (Fin.last r)) = 0 := if_neg (fun h => hv (h hl))
                  rw [h0, mul_zero])
                  (fun h => absurd (mem_univ _) h)]
                have h1 : ind (Fin.last r ∈ Q → x (Fin.last r) = x (Fin.last r)) = 1 := if_pos (fun _ => rfl)
                rw [h1, mul_one]
          _ ≤ 1 / ((av φ).card : ℝ) := by
                by_cases hm : x (Fin.last r) ∈ av φ
                · rw [if_pos hm]
                · rw [if_neg hm]; exact one_div_nonneg.mpr hposR.le
          _ ≤ 1 / ((98 / 100 : ℝ) * n) := one_div_le_one_div_of_le (by positivity) hlb
      · rw [if_neg hl]
        have heq1 : ∑ v : Fin n, (if v ∈ av φ then 1 / ((av φ).card : ℝ) else 0) *
              ind (Fin.last r ∈ Q → v = x (Fin.last r)) = 1 := by
          calc _ = ∑ v : Fin n, (if v ∈ av φ then 1 / ((av φ).card : ℝ) else 0) :=
                  Finset.sum_congr rfl fun v _ => by unfold ind; rw [if_pos (fun h => absurd h hl), mul_one]
            _ = 1 := by
                  rw [← Finset.sum_filter,
                    show Finset.univ.filter (fun v : Fin n => v ∈ av φ) = av φ from
                      Finset.ext fun v => by rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ v),
                    Finset.sum_const, nsmul_eq_mul]
                  exact mul_one_div_cancel hposR.ne'
        exact heq1.le
    have hih := seqProbCore_marginal_le hn hm_pos ht r (by omega) Q' (Fin.init x)
    calc _ ≤ ∑ φ : Fin r → Fin n, prev.w φ * ind (∀ i ∈ Q', φ i = Fin.init x i) *
              (if Fin.last r ∈ Q then 1 / ((98 / 100 : ℝ) * n) else 1) :=
            Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (hinner φ)
              (mul_nonneg (prev.nonneg φ) (ind_nonneg _))
      _ = (∑ φ : Fin r → Fin n, prev.w φ * ind (∀ i ∈ Q', φ i = Fin.init x i)) *
            (if Fin.last r ∈ Q then 1 / ((98 / 100 : ℝ) * n) else 1) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / ((98 / 100 : ℝ) * n)) ^ Q'.card *
            (if Fin.last r ∈ Q then 1 / ((98 / 100 : ℝ) * n) else 1) :=
            mul_le_mul_of_nonneg_right hih (by split_ifs <;> positivity)
      _ = (1 / ((98 / 100 : ℝ) * n)) ^ Q.card := by
            rw [hcard_split]
            by_cases hl : Fin.last r ∈ Q
            · simp only [if_pos hl, pow_succ]
            · simp only [if_neg hl, add_zero, mul_one]

/-! ### 5. Generic `C₄` Expectation Bound (Parameterized by Marginal Hypothesis) -/

private lemma sum_sum_ind_eq_card' {α β : Type*} [Fintype α] [Fintype β] (R : α → β → Prop) :
    (∑ a : α, ∑ b : β, ind (R a b)) =
      (((Finset.univ.filter fun p : α × β => R p.1 p.2).card : ℕ) : ℝ) := by
  rw [Finset.card_filter, Fintype.sum_prod_type, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun b _ => by unfold ind; split_ifs <;> simp

private lemma expVal_cycle4_slot0_le_of_marginal (P : FinProb (Fin a → Fin n))
    (hn_pos : 0 < n)
    (hmarg_raw : ∀ (Q : Finset (Fin a)) (x : Fin a → Fin n),
      cprob P (fun φ => ∀ i ∈ Q, φ i = x i) ≤ (1 / ((98 / 100 : ℝ) * n)) ^ Q.card)
    (y : Fin 8 → Fin a) (huniq : ∀ i : Fin 8, i ≠ 0 → y i ≠ y 0) :
    expVal P (fun φ =>
      ∑ u : Fin 4 → Fin n,
        ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
             c.color (u 0) (φ (y 0)) = c.color (u 1) (φ (y 1)) ∧
             c.color (u 1) (φ (y 2)) = c.color (u 2) (φ (y 3)) ∧
             c.color (u 2) (φ (y 4)) = c.color (u 3) (φ (y 5)) ∧
             c.color (u 3) (φ (y 6)) = c.color (u 0) (φ (y 7)))) ≤
      2 * (t : ℝ) ^ 4 := by
  let Q : Finset (Fin a) := Finset.univ.image y
  let Qrest : Finset (Fin a) := Q.erase (y 0)
  have hQ0 : y 0 ∈ Q := Finset.mem_image_of_mem y (mem_univ 0)
  have hQ_card : Q.card = Qrest.card + 1 := (Finset.card_erase_add_one hQ0).symm
  have hQ_le8 : Q.card ≤ 8 := Finset.card_image_le.trans (by simp)
  have hmarg : ∀ x : Fin a → Fin n, cprob P (fun φ => ∀ i ∈ Q, φ i = x i) ≤ 2 / (n : ℝ) ^ Q.card := by
    intro x
    have h1 := hmarg_raw Q x
    have hfac : ((100 / 98 : ℝ) ^ Q.card) ≤ 2 := by
      calc (100 / 98 : ℝ) ^ Q.card ≤ (100 / 98 : ℝ) ^ 8 :=
            pow_le_pow_right₀ (by norm_num) hQ_le8
        _ ≤ 2 := by norm_num
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
    calc cprob P (fun φ => ∀ i ∈ Q, φ i = x i)
        ≤ (1 / ((98 / 100 : ℝ) * n)) ^ Q.card := h1
      _ = (100 / 98 : ℝ) ^ Q.card / (n : ℝ) ^ Q.card := by
            rw [div_pow, one_pow, mul_pow, show ((98 / 100 : ℝ) ^ Q.card) = ((100 / 98 : ℝ) ^ Q.card)⁻¹ by
              rw [← inv_pow]; norm_num]
            field_simp [hnR.ne']
      _ ≤ 2 / (n : ℝ) ^ Q.card := div_le_div_of_nonneg_right hfac (pow_nonneg hnR.le _)
  let valid (fQ : Fin a → Fin n) (u : Fin 4 → Fin n) : Prop :=
    (∀ r : Fin 4, ∀ i ∈ Q, u r ≠ fQ i) ∧
    c.color (u 0) (fQ (y 0)) = c.color (u 1) (fQ (y 1)) ∧
    c.color (u 1) (fQ (y 2)) = c.color (u 2) (fQ (y 3)) ∧
    c.color (u 2) (fQ (y 4)) = c.color (u 3) (fQ (y 5)) ∧
    c.color (u 3) (fQ (y 6)) = c.color (u 0) (fQ (y 7))
  let dflt : Fin n := ⟨0, hn_pos⟩
  let extQ (g : {i : Fin a // i ∈ Q} → Fin n) : Fin a → Fin n := fun i =>
    if hi : i ∈ Q then g ⟨i, hi⟩ else dflt
  have hpart : ∀ φ : Fin a → Fin n,
      (∑ u : Fin 4 → Fin n,
        ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
             c.color (u 0) (φ (y 0)) = c.color (u 1) (φ (y 1)) ∧
             c.color (u 1) (φ (y 2)) = c.color (u 2) (φ (y 3)) ∧
             c.color (u 2) (φ (y 4)) = c.color (u 3) (φ (y 5)) ∧
             c.color (u 3) (φ (y 6)) = c.color (u 0) (φ (y 7)))) ≤
      ∑ g : {i : Fin a // i ∈ Q} → Fin n,
        ind (∀ i ∈ Q, φ i = extQ g i) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u) := by
    intro φ
    let gφ : {i : Fin a // i ∈ Q} → Fin n := fun i => φ i.1
    have hsingle := Finset.single_le_sum (f := fun g : {i : Fin a // i ∈ Q} → Fin n =>
        ind (∀ i ∈ Q, φ i = extQ g i) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u))
      (fun g _ => mul_nonneg (ind_nonneg _) (Finset.sum_nonneg fun _ _ => ind_nonneg _))
      (mem_univ gφ)
    have h1 : ind (∀ i ∈ Q, φ i = extQ gφ i) = 1 := by
      unfold ind; exact if_pos fun i hi => by simp [extQ, gφ, hi]
    rw [h1, one_mul] at hsingle
    refine (Finset.sum_le_sum fun u _ => ?_).trans hsingle
    have hyQ : ∀ i : Fin 8, y i ∈ Q := fun i => Finset.mem_image_of_mem y (mem_univ i)
    unfold ind; split_ifs with hL hR
    · exact le_refl _
    · exfalso; apply hR
      refine ⟨fun r i hi => ?_, ?_, ?_, ?_, ?_⟩
      · simp only [extQ, dif_pos hi, gφ]
        exact fun he => hL.1 r (he ▸ Finset.mem_image_of_mem _ (mem_univ i))
      · change c.color (u 0) (if h : y 0 ∈ Q then φ (y 0) else dflt) =
          c.color (u 1) (if h : y 1 ∈ Q then φ (y 1) else dflt)
        rw [dif_pos (hyQ 0), dif_pos (hyQ 1)]; exact hL.2.1
      · change c.color (u 1) (if h : y 2 ∈ Q then φ (y 2) else dflt) =
          c.color (u 2) (if h : y 3 ∈ Q then φ (y 3) else dflt)
        rw [dif_pos (hyQ 2), dif_pos (hyQ 3)]; exact hL.2.2.1
      · change c.color (u 2) (if h : y 4 ∈ Q then φ (y 4) else dflt) =
          c.color (u 3) (if h : y 5 ∈ Q then φ (y 5) else dflt)
        rw [dif_pos (hyQ 4), dif_pos (hyQ 5)]; exact hL.2.2.2.1
      · change c.color (u 3) (if h : y 6 ∈ Q then φ (y 6) else dflt) =
          c.color (u 0) (if h : y 7 ∈ Q then φ (y 7) else dflt)
        rw [dif_pos (hyQ 6), dif_pos (hyQ 7)]; exact hL.2.2.2.2
    · norm_num
    · norm_num
  have hcnt : ((Finset.univ : Finset (({i : Fin a // i ∈ Q} → Fin n) × (Fin 4 → Fin n))).filter
      (fun p => valid (extQ p.1) p.2)).card ≤ n ^ Q.card * t ^ 4 := by
    let mk_g (gr : {i : Fin a // i ∈ Qrest} → Fin n) (x0 : Fin n) : {i : Fin a // i ∈ Q} → Fin n :=
      fun i => if hi : i.1 = y 0 then x0 else gr ⟨i.1, Finset.mem_erase.mpr ⟨hi, i.2⟩⟩
    have hcard_gr : ∀ gr : {i : Fin a // i ∈ Qrest} → Fin n,
        ((Finset.univ : Finset (Fin n × (Fin 4 → Fin n))).filter
          (fun p => valid (extQ (mk_g gr p.1)) p.2)).card ≤ n * t ^ 4 := by
      intro gr
      let fQ (i : Fin a) : Fin n :=
        if hi : i ∈ Qrest then gr ⟨i, hi⟩ else dflt
      have hm_ne : ∀ (x0 : Fin n) (j : Fin 8), j ≠ 0 → extQ (mk_g gr x0) (y j) = fQ (y j) := by
        intro x0 j hj
        have hyj : y j ∈ Q := Finset.mem_image_of_mem y (mem_univ j)
        have hne0 : y j ≠ y 0 := huniq j hj
        have hmem_r : y j ∈ Qrest := Finset.mem_erase.mpr ⟨hne0, hyj⟩
        simp [extQ, mk_g, fQ, hyj, hne0, hmem_r]
      let S_all : Finset (Fin n × (Fin 4 → Fin n)) :=
        Finset.univ.biUnion fun u1 : Fin n =>
          (c.colorNeighbors (fQ (y 3)) (c.color u1 (fQ (y 2)))).biUnion fun u2 =>
            (c.colorNeighbors (fQ (y 5)) (c.color u2 (fQ (y 4)))).biUnion fun u3 =>
              (c.colorNeighbors (fQ (y 7)) (c.color u3 (fQ (y 6)))).biUnion fun u0 =>
                (c.colorNeighbors u0 (c.color u1 (fQ (y 1)))).image fun x0 =>
                  (x0, ![u0, u1, u2, u3])
      have hsub : (Finset.univ.filter fun p : Fin n × (Fin 4 → Fin n) =>
          valid (extQ (mk_g gr p.1)) p.2) ⊆ S_all := by
        rintro ⟨x0, u⟩ hp
        rcases (mem_filter.mp hp).2 with ⟨hne_u, hc0, hc1, hc2, hc3⟩
        have hne_all : ∀ (r : Fin 4) (j : Fin 8), j ≠ 0 → u r ≠ fQ (y j) := fun r j hj => by
          have := hne_u r (y j) (Finset.mem_image_of_mem y (mem_univ j))
          rwa [hm_ne x0 j hj] at this
        have h0_eq : extQ (mk_g gr x0) (y 0) = x0 := by simp [extQ, mk_g, hQ0]
        rw [h0_eq, hm_ne x0 1 (by decide)] at hc0
        rw [hm_ne x0 2 (by decide), hm_ne x0 3 (by decide)] at hc1
        rw [hm_ne x0 4 (by decide), hm_ne x0 5 (by decide)] at hc2
        rw [hm_ne x0 6 (by decide), hm_ne x0 7 (by decide)] at hc3
        refine Finset.mem_biUnion.mpr ⟨u 1, mem_univ _,
          Finset.mem_biUnion.mpr ⟨u 2, (BalancedColoring.mem_colorNeighbors).mpr
              ⟨hne_all 2 3 (by decide), by rw [c.symm (fQ (y 3)) (u 2)]; exact hc1.symm⟩,
            Finset.mem_biUnion.mpr ⟨u 3, (BalancedColoring.mem_colorNeighbors).mpr
                ⟨hne_all 3 5 (by decide), by rw [c.symm (fQ (y 5)) (u 3)]; exact hc2.symm⟩,
              Finset.mem_biUnion.mpr ⟨u 0, (BalancedColoring.mem_colorNeighbors).mpr
                  ⟨hne_all 0 7 (by decide), by rw [c.symm (fQ (y 7)) (u 0)]; exact hc3.symm⟩,
                Finset.mem_image.mpr ⟨x0, (BalancedColoring.mem_colorNeighbors).mpr
                    ⟨(by have := hne_u 0 (y 0) hQ0; rw [h0_eq] at this; exact this.symm),
                     hc0⟩, Prod.ext rfl (funext fun r => by fin_cases r <;> rfl)⟩⟩⟩⟩⟩
      have hS_le : S_all.card ≤ n * t ^ 4 := by
        calc S_all.card
            ≤ ∑ u1 : Fin n, ∑ u2 ∈ c.colorNeighbors (fQ (y 3)) (c.color u1 (fQ (y 2))),
                ∑ u3 ∈ c.colorNeighbors (fQ (y 5)) (c.color u2 (fQ (y 4))),
                  ∑ u0 ∈ c.colorNeighbors (fQ (y 7)) (c.color u3 (fQ (y 6))),
                    ((c.colorNeighbors u0 (c.color u1 (fQ (y 1)))).image fun x0 => (x0, ![u0, u1, u2, u3])).card :=
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                      Finset.card_biUnion_le)))
          _ ≤ ∑ u1 : Fin n, ∑ u2 ∈ c.colorNeighbors (fQ (y 3)) (c.color u1 (fQ (y 2))),
                ∑ u3 ∈ c.colorNeighbors (fQ (y 5)) (c.color u2 (fQ (y 4))),
                  ∑ u0 ∈ c.colorNeighbors (fQ (y 7)) (c.color u3 (fQ (y 6))), t :=
                Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                  Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
                    Finset.card_image_le.trans (by rw [c.card_colorNeighbors])
          _ = n * t ^ 4 := by
                simp only [c.card_colorNeighbors, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
                ring
      exact (Finset.card_le_card hsub).trans hS_le
    let eQ : ({i : Fin a // i ∈ Q} → Fin n) ≃ ({i : Fin a // i ∈ Qrest} → Fin n) × Fin n :=
      { toFun := fun g => (fun i => g ⟨i.1, Finset.mem_of_mem_erase i.2⟩, g ⟨y 0, hQ0⟩)
        invFun := fun p => mk_g p.1 p.2
        left_inv := fun g => by funext ⟨i, hi⟩; dsimp [mk_g]; split_ifs with h <;> subst_vars <;> rfl
        right_inv := fun ⟨gr, x0⟩ => Prod.ext
          (funext fun ⟨i, hi⟩ => by simp [mk_g, (Finset.mem_erase.mp hi).1])
          (by simp [mk_g]) }
    have hsplit : ((Finset.univ : Finset (({i : Fin a // i ∈ Q} → Fin n) × (Fin 4 → Fin n))).filter
        (fun p => valid (extQ p.1) p.2)).card =
        ∑ gr : {i : Fin a // i ∈ Qrest} → Fin n,
          ((Finset.univ : Finset (Fin n × (Fin 4 → Fin n))).filter
            (fun p => valid (extQ (mk_g gr p.1)) p.2)).card := by
      let eAll : ({i : Fin a // i ∈ Q} → Fin n) × (Fin 4 → Fin n) ≃
          ({i : Fin a // i ∈ Qrest} → Fin n) × (Fin n × (Fin 4 → Fin n)) :=
        { toFun := fun p => ((eQ p.1).1, ((eQ p.1).2, p.2))
          invFun := fun q => (eQ.symm (q.1, q.2.1), q.2.2)
          left_inv := fun ⟨g, u⟩ => Prod.ext (eQ.left_inv g) rfl
          right_inv := fun ⟨gr, x0, u⟩ => by dsimp only; rw [eQ.apply_symm_apply (gr, x0)] }
      have hcard_e : ((Finset.univ : Finset (({i : Fin a // i ∈ Q} → Fin n) × (Fin 4 → Fin n))).filter
          (fun p => valid (extQ p.1) p.2)).card =
          ((Finset.univ : Finset (({i : Fin a // i ∈ Qrest} → Fin n) × (Fin n × (Fin 4 → Fin n)))).filter
            (fun q => valid (extQ (mk_g q.1 q.2.1)) q.2.2)).card := by
        rw [Finset.card_filter, Finset.card_filter, ← Equiv.sum_comp eAll.symm]
        refine Finset.sum_congr rfl fun q _ => rfl
      rw [hcard_e, Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun gr _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc _ ≤ ∑ _gr : {i : Fin a // i ∈ Qrest} → Fin n, (n * t ^ 4) := Finset.sum_le_sum fun gr _ => hcard_gr gr
      _ = n ^ Qrest.card * (n * t ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, smul_eq_mul]
      _ = n ^ Q.card * t ^ 4 := by rw [hQ_card, pow_succ]; ring
  calc expVal P _ ≤ expVal P (fun φ => ∑ g : {i : Fin a // i ∈ Q} → Fin n,
          ind (∀ i ∈ Q, φ i = extQ g i) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u)) :=
          expVal_mono P hpart
    _ = ∑ g : {i : Fin a // i ∈ Q} → Fin n,
          cprob P (fun φ => ∀ i ∈ Q, φ i = extQ g i) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u) := by
          unfold expVal cprob
          trans ∑ φ : Fin a → Fin n, ∑ g : {i : Fin a // i ∈ Q} → Fin n,
              (P.w φ * ind (∀ i ∈ Q, φ i = extQ g i)) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u)
          · refine Finset.sum_congr rfl fun φ _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun g _ => by ring
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun g _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ g : {i : Fin a // i ∈ Q} → Fin n,
          (2 / (n : ℝ) ^ Q.card) * ∑ u : Fin 4 → Fin n, ind (valid (extQ g) u) :=
          Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_right (hmarg (extQ g))
            (Finset.sum_nonneg fun _ _ => ind_nonneg _)
    _ = (2 / (n : ℝ) ^ Q.card) *
          (((Finset.univ.filter fun p : ({i : Fin a // i ∈ Q} → Fin n) × (Fin 4 → Fin n) =>
            valid (extQ p.1) p.2).card : ℕ) : ℝ) := by
          rw [← Finset.mul_sum, sum_sum_ind_eq_card' (fun g u => valid (extQ g) u)]
          exact congrArg (fun s : Finset _ => (2 / (n : ℝ) ^ Q.card) * (s.card : ℝ))
            (Finset.ext fun _ => by simp)
    _ ≤ (2 / (n : ℝ) ^ Q.card) * ((n ^ Q.card * t ^ 4 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hcnt) (by positivity)
    _ = 2 * (t : ℝ) ^ 4 := by
          have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
          have hposQ : (n : ℝ) ^ Q.card ≠ 0 := pow_ne_zero Q.card hnR.ne'
          calc (2 / (n : ℝ) ^ Q.card) * ((n ^ Q.card * t ^ 4 : ℕ) : ℝ)
              = (2 / (n : ℝ) ^ Q.card) * (n : ℝ) ^ Q.card * (t : ℝ) ^ 4 := by push_cast; ring
            _ = 2 * (t : ℝ) ^ 4 := by rw [div_mul_cancel₀ _ hposQ]

/-- **Generic `C₄` Expectation Bound (parameterized by marginal bound):**
Applies verbatim to `seqProbCore` on the crossing bipartite subgraph `H_bip`! -/
theorem expVal_sum_c4Count_le_of_marginal {b_hi : ℕ} (eB : Fin b_hi → Fin k)
    (P : FinProb (Fin a → Fin n)) (hn_pos : 0 < n) (hd : 1 ≤ d)
    (heA_inj : Function.Injective eA)
    (hdegB_hi : ∀ w : Fin b_hi, (H_bip.neighborFinset (eB w)).card ≤ d)
    (hsum_degB : ∑ w' : Fin b_hi, (Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w'))).card ≤
      H_bip.edgeFinset.card)
    (hmarg_raw : ∀ (Q : Finset (Fin a)) (x : Fin a → Fin n),
      cprob P (fun φ => ∀ i ∈ Q, φ i = x i) ≤ (1 / ((98 / 100 : ℝ) * n)) ^ Q.card) :
    let D0 := d * H_bip.edgeFinset.card * t + b_hi
    expVal P (fun φ =>
      ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0,
        (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ)) ≤
      6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D0 : ℝ) ^ 2 +
      16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (H_bip.edgeFinset.card : ℝ) ^ 3 * (t : ℝ) ^ 4 +
      65536 * (b_hi : ℝ) ^ 4 * (d : ℝ) ^ 4 * (n : ℝ) * (t : ℝ) ^ 3 := by
  intro D0
  set e := H_bip.edgeFinset.card
  have hslot_any : ∀ (s0 : Fin 8) (y : Fin 8 → Fin a),
      (∀ i : Fin 8, i ≠ s0 → y i ≠ y s0) →
      expVal P (fun φ =>
        ∑ u : Fin 4 → Fin n,
          ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
               c.color (u 0) (φ (y 0)) = c.color (u 1) (φ (y 1)) ∧
               c.color (u 1) (φ (y 2)) = c.color (u 2) (φ (y 3)) ∧
               c.color (u 2) (φ (y 4)) = c.color (u 3) (φ (y 5)) ∧
               c.color (u 3) (φ (y 6)) = c.color (u 0) (φ (y 7)))) ≤
        2 * (t : ℝ) ^ 4 := by
    intro s0 y huniq
    let πy : Fin 8 ≃ Fin 8 :=
      match s0 with
      | ⟨0, _⟩ => Equiv.refl _
      | ⟨1, _⟩ => ⟨![1, 0, 7, 6, 5, 4, 3, 2], ![1, 0, 7, 6, 5, 4, 3, 2], by decide, by decide⟩
      | ⟨2, _⟩ => ⟨![2, 3, 4, 5, 6, 7, 0, 1], ![6, 7, 0, 1, 2, 3, 4, 5], by decide, by decide⟩
      | ⟨3, _⟩ => ⟨![3, 2, 1, 0, 7, 6, 5, 4], ![3, 2, 1, 0, 7, 6, 5, 4], by decide, by decide⟩
      | ⟨4, _⟩ => ⟨![4, 5, 6, 7, 0, 1, 2, 3], ![4, 5, 6, 7, 0, 1, 2, 3], by decide, by decide⟩
      | ⟨5, _⟩ => ⟨![5, 4, 3, 2, 1, 0, 7, 6], ![5, 4, 3, 2, 1, 0, 7, 6], by decide, by decide⟩
      | ⟨6, _⟩ => ⟨![6, 7, 0, 1, 2, 3, 4, 5], ![2, 3, 4, 5, 6, 7, 0, 1], by decide, by decide⟩
      | ⟨7, _⟩ => ⟨![7, 6, 5, 4, 3, 2, 1, 0], ![7, 6, 5, 4, 3, 2, 1, 0], by decide, by decide⟩
    let πu : Fin 4 ≃ Fin 4 :=
      match s0 with
      | ⟨0, _⟩ => ⟨![0, 1, 2, 3], ![0, 1, 2, 3], by decide, by decide⟩
      | ⟨1, _⟩ => ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩
      | ⟨2, _⟩ => ⟨![3, 0, 1, 2], ![1, 2, 3, 0], by decide, by decide⟩
      | ⟨3, _⟩ => ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
      | ⟨4, _⟩ => ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
      | ⟨5, _⟩ => ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
      | ⟨6, _⟩ => ⟨![1, 2, 3, 0], ![3, 0, 1, 2], by decide, by decide⟩
      | ⟨7, _⟩ => ⟨![0, 3, 2, 1], ![0, 3, 2, 1], by decide, by decide⟩
    have hπ0 : πy 0 = s0 := by fin_cases s0 <;> rfl
    have huniq' : ∀ i : Fin 8, i ≠ 0 → y (πy i) ≠ y (πy 0) := fun i hi => by
      rw [hπ0]; exact huniq (πy i) (fun he => hi (πy.injective (he.trans hπ0.symm)))
    have hrew : ∀ φ : Fin a → Fin n,
        (∑ u : Fin 4 → Fin n,
          ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
               c.color (u 0) (φ (y 0)) = c.color (u 1) (φ (y 1)) ∧
               c.color (u 1) (φ (y 2)) = c.color (u 2) (φ (y 3)) ∧
               c.color (u 2) (φ (y 4)) = c.color (u 3) (φ (y 5)) ∧
               c.color (u 3) (φ (y 6)) = c.color (u 0) (φ (y 7)))) =
        (∑ u : Fin 4 → Fin n,
          ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
               c.color (u 0) (φ (y (πy 0))) = c.color (u 1) (φ (y (πy 1))) ∧
               c.color (u 1) (φ (y (πy 2))) = c.color (u 2) (φ (y (πy 3))) ∧
               c.color (u 2) (φ (y (πy 4))) = c.color (u 3) (φ (y (πy 5))) ∧
               c.color (u 3) (φ (y (πy 6))) = c.color (u 0) (φ (y (πy 7))))) := by
      intro φ
      refine Fintype.sum_equiv (Equiv.arrowCongr πu (Equiv.refl (Fin n))) _ _ fun u => ind_congr ?_
      have hni : (∀ r : Fin 4, u r ∉ Finset.univ.image φ) ↔
          (∀ r : Fin 4, u (πu.symm r) ∉ Finset.univ.image φ) :=
        ⟨fun h r => h (πu.symm r), fun h r => by simpa using h (πu r)⟩
      refine and_congr hni ?_
      fin_cases s0
      · exact Iff.rfl
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h1.symm, h4.symm, h3.symm, h2.symm⟩
        · exact ⟨h1.symm, h4.symm, h3.symm, h2.symm⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h2, h3, h4, h1⟩
        · exact ⟨h4, h1, h2, h3⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h2.symm, h1.symm, h4.symm, h3.symm⟩
        · exact ⟨h2.symm, h1.symm, h4.symm, h3.symm⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h3, h4, h1, h2⟩
        · exact ⟨h3, h4, h1, h2⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h3.symm, h2.symm, h1.symm, h4.symm⟩
        · exact ⟨h3.symm, h2.symm, h1.symm, h4.symm⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h4, h1, h2, h3⟩
        · exact ⟨h2, h3, h4, h1⟩
      · constructor <;> rintro ⟨h1, h2, h3, h4⟩
        · exact ⟨h4.symm, h3.symm, h2.symm, h1.symm⟩
        · exact ⟨h4.symm, h3.symm, h2.symm, h1.symm⟩
    calc expVal P _ = expVal P (fun φ => ∑ u : Fin 4 → Fin n,
            ind ((∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
                 c.color (u 0) (φ (y (πy 0))) = c.color (u 1) (φ (y (πy 1))) ∧
                 c.color (u 1) (φ (y (πy 2))) = c.color (u 2) (φ (y (πy 3))) ∧
                 c.color (u 2) (φ (y (πy 4))) = c.color (u 3) (φ (y (πy 5))) ∧
                 c.color (u 3) (φ (y (πy 6))) = c.color (u 0) (φ (y (πy 7))))) :=
            congrArg (expVal P) (funext hrew)
      _ ≤ 2 * (t : ℝ) ^ 4 :=
            expVal_cycle4_slot0_le_of_marginal c P hn_pos hmarg_raw (y ∘ πy) huniq'
  let J (w : Fin b_hi) : Finset (Fin a) := Finset.univ.filter (fun j : Fin a => H_bip.Adj (eA j) (eB w))
  have hdeg_le : ∀ w : Fin b_hi, (J w).card ≤ d := fun w =>
    (Finset.card_le_card_of_injOn eA
      (fun j hj => (SimpleGraph.mem_neighborFinset _ _ _).mpr (mem_filter.mp hj).2.symm)
      (fun _ _ _ _ h => heA_inj h)).trans (hdegB_hi w)
  let WY : Finset ((Fin 4 → Fin b_hi) × (Fin 8 → Fin a)) :=
    Finset.univ.filter fun q =>
      q.2 0 ∈ J (q.1 0) ∧ q.2 1 ∈ J (q.1 1) ∧
      q.2 2 ∈ J (q.1 1) ∧ q.2 3 ∈ J (q.1 2) ∧
      q.2 4 ∈ J (q.1 2) ∧ q.2 5 ∈ J (q.1 3) ∧
      q.2 6 ∈ J (q.1 3) ∧ q.2 7 ∈ J (q.1 0)
  let c4col (φ : Fin a → Fin n) (y : Fin 8 → Fin a) (u : Fin 4 → Fin n) : Prop :=
    (∀ r : Fin 4, u r ∉ Finset.univ.image φ) ∧
    c.color (u 0) (φ (y 0)) = c.color (u 1) (φ (y 1)) ∧
    c.color (u 1) (φ (y 2)) = c.color (u 2) (φ (y 3)) ∧
    c.color (u 2) (φ (y 4)) = c.color (u 3) (φ (y 5)) ∧
    c.color (u 3) (φ (y 6)) = c.color (u 0) (φ (y 7))
  let WY_I := WY.filter fun q => ∃ s0 : Fin 8, ∀ i : Fin 8, i ≠ s0 → q.2 i ≠ q.2 s0
  let WY_II := WY.filter fun q => ∀ s0 : Fin 8, ∃ i : Fin 8, i ≠ s0 ∧ q.2 i = q.2 s0
  have hpt : ∀ φ : Fin a → Fin n,
      (∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0,
        (c4Count (conflictGraph c H_bip eA eB φ) (Finset.univ.biUnion (P_raw c H_bip eA eB φ)) p : ℝ)) ≤
      6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D0 : ℝ) ^ 2 +
      (∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) +
      (∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) := by
    intro φ
    let U := Finset.univ.biUnion (P_raw c H_bip eA eB φ)
    let Gc := conflictGraph c H_bip eA eB φ
    let C4All := (U ×ˢ U ×ˢ U ×ˢ U).filter fun t =>
      t.1 ≠ t.2.2.1 ∧ t.2.2.2 ≠ t.1 ∧
      Gc.Adj t.1 t.2.1 ∧ Gc.Adj t.1 t.2.2.2 ∧
      Gc.Adj t.2.1 t.2.2.1 ∧ Gc.Adj t.2.2.2 t.2.2.1
    have hsum_eq_all : ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0, c4Count Gc U p ≤ C4All.card := by
      have hU_eq : ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0, c4Count Gc U p =
          ∑ p ∈ U, c4Count Gc U p := by
        symm
        exact Finset.sum_biUnion fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
          rcases Finset.mem_map.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_map.mp h2 with ⟨_, _, heq⟩
          exact hne (congrArg Prod.fst heq).symm
      rw [hU_eq]; unfold c4Count C4All
      have hsig : ∑ p ∈ U, ((U ×ˢ U ×ˢ U).filter fun q =>
          q.1 ≠ q.2.1 ∧ q.2.2 ≠ p ∧ Gc.Adj p q.1 ∧ Gc.Adj p q.2.1 ∧ Gc.Adj q.1 q.2.2 ∧ Gc.Adj q.2.1 q.2.2).card =
          (U.sigma fun p => (U ×ˢ U ×ˢ U).filter fun q =>
            q.1 ≠ q.2.1 ∧ q.2.2 ≠ p ∧ Gc.Adj p q.1 ∧ Gc.Adj p q.2.1 ∧ Gc.Adj q.1 q.2.2 ∧ Gc.Adj q.2.1 q.2.2).card :=
        (Finset.card_sigma _ _).symm
      rw [hsig]
      refine Finset.card_le_card_of_injOn (fun x => (x.1, (x.2.1, (x.2.2.2, x.2.2.1)))) ?_ ?_
      · rintro ⟨p0, p1, p3, p2⟩ hx
        simp only [Finset.mem_coe, Finset.mem_sigma, mem_filter, Finset.mem_product] at hx ⊢
        rcases hx with ⟨h0, ⟨h1, h3, h2⟩, h13, h20, h01, h03, h12, h32⟩
        exact ⟨⟨h0, h1, h2, h3⟩, h20.symm, h03.ne.symm, h01, h03, h12, h32⟩
      · rintro ⟨a0, a1, a3, a2⟩ _ ⟨b0, b1, b3, b2⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl, rfl, rfl⟩; rfl
    let C4Deg := C4All.filter fun t =>
      t.1.2 = t.2.1.2 ∨ t.1.2 = t.2.2.1.2 ∨ t.1.2 = t.2.2.2.2 ∨
      t.2.1.2 = t.2.2.1.2 ∨ t.2.1.2 = t.2.2.2.2 ∨ t.2.2.1.2 = t.2.2.2.2
    have hdeg_le_6 : C4Deg.card ≤ 6 * b_hi ^ 2 * n * D0 ^ 2 := by
      let T4 := (Fin b_hi × Fin n) × (Fin b_hi × Fin n) × (Fin b_hi × Fin n) × (Fin b_hi × Fin n)
      let diagSet : Finset T4 :=
        Finset.univ.biUnion fun (w1 : Fin b_hi) =>
          Finset.univ.biUnion fun (w2 : Fin b_hi) =>
            Finset.univ.biUnion fun (u0 : Fin n) =>
              ((U.filter (Gc.Adj (w1, u0))) ×ˢ (U.filter (Gc.Adj (w2, u0)))).image
                fun r => ((w1, u0), (w2, u0), r.1, r.2)
      have hcard_diag : diagSet.card ≤ b_hi ^ 2 * n * D0 ^ 2 := by
        calc diagSet.card
            ≤ ∑ w1 : Fin b_hi, ∑ w2 : Fin b_hi, ∑ u0 : Fin n,
                (U.filter (Gc.Adj (w1, u0))).card * (U.filter (Gc.Adj (w2, u0))).card := by
              refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                    Finset.card_image_le.trans (by rw [Finset.card_product]))))
          _ ≤ ∑ _w1 : Fin b_hi, ∑ _w2 : Fin b_hi, ∑ _u0 : Fin n, D0 * D0 :=
              Finset.sum_le_sum fun w1 _ => Finset.sum_le_sum fun w2 _ => Finset.sum_le_sum fun u0 _ =>
                Nat.mul_le_mul (degIn_conflictGraph_le c H_bip eA eB heA_inj hdegB_hi hsum_degB φ w1 u0)
                  (degIn_conflictGraph_le c H_bip eA eB heA_inj hdegB_hi hsum_degB φ w2 u0)
          _ = b_hi ^ 2 * n * D0 ^ 2 := by simp [sq, mul_assoc]
      have hbound_via : ∀ (S : Finset T4) (f : T4 → T4),
          Function.Injective f →
          (∀ t ∈ S, (f t).1.2 = (f t).2.1.2 ∧
            (f t).2.2.1 ∈ U ∧ Gc.Adj (f t).1 (f t).2.2.1 ∧
            (f t).2.2.2 ∈ U ∧ Gc.Adj (f t).2.1 (f t).2.2.2) →
          S.card ≤ b_hi ^ 2 * n * D0 ^ 2 := by
        intro S f hfinj hfmem
        refine (Finset.card_le_card_of_injOn f (fun t ht => ?_) (fun a _ b _ h => hfinj h)).trans hcard_diag
        rcases hfmem t ht with ⟨heq, hp3, ha13, hp4, ha24⟩
        refine Finset.mem_biUnion.mpr ⟨(f t).1.1, mem_univ _,
          Finset.mem_biUnion.mpr ⟨(f t).2.1.1, mem_univ _,
            Finset.mem_biUnion.mpr ⟨(f t).1.2, mem_univ _,
              Finset.mem_image.mpr ⟨((f t).2.2.1, (f t).2.2.2),
                Finset.mem_product.mpr ⟨mem_filter.mpr ⟨hp3, ha13⟩,
                  mem_filter.mpr ⟨hp4, by rw [← Prod.mk.eta (p := (f t).2.1), heq]; exact ha24⟩⟩,
                by ext <;> simp [heq]⟩⟩⟩⟩
      have hsub6 : C4Deg ⊆
          (C4All.filter fun t => t.1.2 = t.2.1.2) ∪
          (C4All.filter fun t => t.1.2 = t.2.2.1.2) ∪
          (C4All.filter fun t => t.1.2 = t.2.2.2.2) ∪
          (C4All.filter fun t => t.2.1.2 = t.2.2.1.2) ∪
          (C4All.filter fun t => t.2.1.2 = t.2.2.2.2) ∪
          (C4All.filter fun t => t.2.2.1.2 = t.2.2.2.2) := by
        intro t ht; rcases mem_filter.mp ht with ⟨ha, h⟩
        rcases h with h | h | h | h | h | h <;> simp [ha, h]
      have h01 : (C4All.filter fun t => t.1.2 = t.2.1.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, _, h03, h12, _⟩
            rcases Finset.mem_product.mp hU with ⟨_, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨_, hU''⟩
            rcases Finset.mem_product.mp hU'' with ⟨hp2, hp3⟩
            exact ⟨heq, hp3, h03, hp2, h12⟩)
      have h02 : (C4All.filter fun t => t.1.2 = t.2.2.1.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, h01', _, _, h32⟩
            rcases Finset.mem_product.mp hU with ⟨_, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨hp1, hU''⟩
            rcases Finset.mem_product.mp hU'' with ⟨_, hp3⟩
            exact ⟨heq, hp1, h01', hp3, h32.symm⟩)
      have h03 : (C4All.filter fun t => t.1.2 = t.2.2.2.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.1, t.2.2.2, t.2.1, t.2.2.1))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, h01', _, _, h32⟩
            rcases Finset.mem_product.mp hU with ⟨_, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨hp1, hU''⟩
            rcases Finset.mem_product.mp hU'' with ⟨hp2, _⟩
            exact ⟨heq, hp1, h01', hp2, h32⟩)
      have h12 : (C4All.filter fun t => t.2.1.2 = t.2.2.1.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.2.1, t.2.2.1, t.1, t.2.2.2))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, h01', _, _, h32⟩
            rcases Finset.mem_product.mp hU with ⟨hp0, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨_, hU''⟩
            rcases Finset.mem_product.mp hU'' with ⟨_, hp3⟩
            exact ⟨heq, hp0, h01'.symm, hp3, h32.symm⟩)
      have h13 : (C4All.filter fun t => t.2.1.2 = t.2.2.2.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.2.1, t.2.2.2, t.1, t.2.2.1))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, h01', _, _, h32⟩
            rcases Finset.mem_product.mp hU with ⟨hp0, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨_, hU''⟩
            rcases Finset.mem_product.mp hU'' with ⟨hp2, _⟩
            exact ⟨heq, hp0, h01'.symm, hp2, h32⟩)
      have h23 : (C4All.filter fun t => t.2.2.1.2 = t.2.2.2.2).card ≤ b_hi ^ 2 * n * D0 ^ 2 :=
        hbound_via _ (fun t => (t.2.2.1, t.2.2.2, t.2.1, t.1))
          (fun a b h => by rcases a with ⟨_,_,_,_⟩; rcases b with ⟨_,_,_,_⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, h⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; rfl)
          (fun t ht => by
            rcases mem_filter.mp ht with ⟨ha, heq⟩
            rcases mem_filter.mp ha with ⟨hU, _, _, _, h03', h12', _⟩
            rcases Finset.mem_product.mp hU with ⟨hp0, hU'⟩
            rcases Finset.mem_product.mp hU' with ⟨hp1, _⟩
            exact ⟨heq, hp1, h12'.symm, hp0, h03'.symm⟩)
      have hcu := Finset.card_le_card hsub6
      have hu1 := Finset.card_union_le
        ((C4All.filter fun t => t.1.2 = t.2.1.2) ∪ (C4All.filter fun t => t.1.2 = t.2.2.1.2) ∪
         (C4All.filter fun t => t.1.2 = t.2.2.2.2) ∪ (C4All.filter fun t => t.2.1.2 = t.2.2.1.2) ∪
         (C4All.filter fun t => t.2.1.2 = t.2.2.2.2))
        (C4All.filter fun t => t.2.2.1.2 = t.2.2.2.2)
      have hu2 := Finset.card_union_le
        ((C4All.filter fun t => t.1.2 = t.2.1.2) ∪ (C4All.filter fun t => t.1.2 = t.2.2.1.2) ∪
         (C4All.filter fun t => t.1.2 = t.2.2.2.2) ∪ (C4All.filter fun t => t.2.1.2 = t.2.2.1.2))
        (C4All.filter fun t => t.2.1.2 = t.2.2.2.2)
      have hu3 := Finset.card_union_le
        ((C4All.filter fun t => t.1.2 = t.2.1.2) ∪ (C4All.filter fun t => t.1.2 = t.2.2.1.2) ∪
         (C4All.filter fun t => t.1.2 = t.2.2.2.2))
        (C4All.filter fun t => t.2.1.2 = t.2.2.1.2)
      have hu4 := Finset.card_union_le
        ((C4All.filter fun t => t.1.2 = t.2.1.2) ∪ (C4All.filter fun t => t.1.2 = t.2.2.1.2))
        (C4All.filter fun t => t.1.2 = t.2.2.2.2)
      have hu5 := Finset.card_union_le
        (C4All.filter fun t => t.1.2 = t.2.1.2)
        (C4All.filter fun t => t.1.2 = t.2.2.1.2)
      linarith
    have hnd_le : (C4All \ C4Deg).card ≤
        (∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) +
        (∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) := by
      have hU_ni : ∀ p ∈ U, p.2 ∉ Finset.univ.image φ := by
        intro p hp; rcases Finset.mem_biUnion.mp hp with ⟨w, _, hpP⟩
        rcases Finset.mem_map.mp hpP with ⟨v, hv, rfl⟩
        exact fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
      have hcov : (C4All \ C4Deg).card ≤ ∑ q ∈ WY, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0) := by
        let S_rhs := WY.sigma fun q => Finset.univ.filter (fun u : Fin 4 → Fin n => c4col φ q.2 u)
        have hrhs : S_rhs.card = ∑ q ∈ WY, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0) := by
          simp [S_rhs, Finset.card_sigma, Finset.card_filter]
        rw [← hrhs]
        have hpick : ∀ t ∈ C4All \ C4Deg,
            ∃ q ∈ WY, q.1 = ![t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1] ∧
              c4col φ q.2 ![t.1.2, t.2.1.2, t.2.2.1.2, t.2.2.2.2] := by
          intro t ht
          rcases mem_sdiff.mp ht with ⟨ha, hnd⟩
          rcases mem_filter.mp ha with ⟨hmemU, _, _, h01, h03, h12, h32⟩
          simp only [Finset.mem_product] at hmemU
          rcases hmemU with ⟨hp0, hp1, hp2, hp3⟩
          have hne_u : ¬ (t.1.2 = t.2.1.2 ∨ t.1.2 = t.2.2.1.2 ∨ t.1.2 = t.2.2.2.2 ∨
              t.2.1.2 = t.2.2.1.2 ∨ t.2.1.2 = t.2.2.2.2 ∨ t.2.2.1.2 = t.2.2.2.2) :=
            fun h => hnd (mem_filter.mpr ⟨ha, h⟩)
          rcases h01.2.resolve_left (fun h => hne_u (Or.inl h)) with ⟨y0, y1, hy0, hy1, hc0⟩
          rcases h12.2.resolve_left (fun h => hne_u (Or.inr (Or.inr (Or.inr (Or.inl h))))) with ⟨y2, y3, hy2, hy3, hc1⟩
          rcases h32.symm.2.resolve_left (fun h => hne_u (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))) with ⟨y4, y5, hy4, hy5, hc2⟩
          rcases h03.symm.2.resolve_left (fun h => hne_u (Or.inr (Or.inr (Or.inl h.symm)))) with ⟨y6, y7, hy6, hy7, hc3⟩
          let q : (Fin 4 → Fin b_hi) × (Fin 8 → Fin a) :=
            (![t.1.1, t.2.1.1, t.2.2.1.1, t.2.2.2.1], ![y0, y1, y2, y3, y4, y5, y6, y7])
          refine ⟨q, mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, ?_, hc0, hc1, hc2, hc3⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy0⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy1⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy2⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy3⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy4⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy5⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy6⟩
          · exact mem_filter.mpr ⟨mem_univ _, hy7⟩
          · intro r; fin_cases r
            · exact hU_ni _ hp0
            · exact hU_ni _ hp1
            · exact hU_ni _ hp2
            · exact hU_ni _ hp3
        by_cases hne_nd : (C4All \ C4Deg).Nonempty
        · rcases hne_nd with ⟨t0, ht0⟩
          let dflt : Σ _ : (Fin 4 → Fin b_hi) × (Fin 8 → Fin a), (Fin 4 → Fin n) :=
            ⟨(hpick t0 ht0).choose, ![t0.1.2, t0.2.1.2, t0.2.2.1.2, t0.2.2.2.2]⟩
          refine Finset.card_le_card_of_injOn
            (fun t => if ht : t ∈ C4All \ C4Deg then
              ⟨(hpick t ht).choose, ![t.1.2, t.2.1.2, t.2.2.1.2, t.2.2.2.2]⟩
             else dflt) ?_ ?_
          · intro t ht
            have ht' : t ∈ C4All \ C4Deg := ht
            simp only [dif_pos ht', S_rhs, Finset.mem_coe, Finset.mem_sigma, mem_filter, mem_univ, true_and]
            exact ⟨(hpick t ht').choose_spec.1, (hpick t ht').choose_spec.2.2⟩
          · intro a ha b hb heq
            have ha' : a ∈ C4All \ C4Deg := ha
            have hb' : b ∈ C4All \ C4Deg := hb
            simp only [dif_pos ha', dif_pos hb', Sigma.mk.injEq, heq_eq_eq] at heq
            have hw : ![a.1.1, a.2.1.1, a.2.2.1.1, a.2.2.2.1] = ![b.1.1, b.2.1.1, b.2.2.1.1, b.2.2.2.1] := by
              rw [← (hpick a ha').choose_spec.2.1, ← (hpick b hb').choose_spec.2.1, heq.1]
            have hu : ![a.1.2, a.2.1.2, a.2.2.1.2, a.2.2.2.2] = ![b.1.2, b.2.1.2, b.2.2.1.2, b.2.2.2.2] := heq.2
            have hw0 := congrFun hw 0; have hw1 := congrFun hw 1; have hw2 := congrFun hw 2; have hw3 := congrFun hw 3
            have hu0 := congrFun hu 0; have hu1 := congrFun hu 1; have hu2 := congrFun hu 2; have hu3 := congrFun hu 3
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three] at hw0 hw1 hw2 hw3 hu0 hu1 hu2 hu3
            exact Prod.ext (Prod.ext hw0 hu0) (Prod.ext (Prod.ext hw1 hu1) (Prod.ext (Prod.ext hw2 hu2) (Prod.ext hw3 hu3)))
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne_nd, Finset.card_empty]
          exact Nat.zero_le _
      have hsp := (Finset.sum_filter_add_sum_filter_not WY
        (fun q => ∃ s0 : Fin 8, ∀ i : Fin 8, i ≠ s0 → q.2 i ≠ q.2 s0)
        (fun q => ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0))).symm
      have hnot : WY.filter (fun q => ¬ ∃ s0 : Fin 8, ∀ i : Fin 8, i ≠ s0 → q.2 i ≠ q.2 s0) = WY_II := by
        ext q; simp [WY_II]
      rw [hsp, hnot] at hcov; exact hcov
    have htot_nat : ∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0, c4Count Gc U p ≤
        6 * b_hi ^ 2 * n * D0 ^ 2 +
        (∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) +
        (∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) := by
      have hsub_deg : C4Deg ⊆ C4All := Finset.filter_subset _ C4All
      have hsd := Finset.card_sdiff_add_card_eq_card hsub_deg
      omega
    have htot_R : ((∑ w0 : Fin b_hi, ∑ p ∈ P_raw c H_bip eA eB φ w0, c4Count Gc U p : ℕ) : ℝ) ≤
        ((6 * b_hi ^ 2 * n * D0 ^ 2 +
          (∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) +
          (∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0)) : ℕ) : ℝ) := by
      exact_mod_cast htot_nat
    have hsum_cast : ∀ (S : Finset ((Fin 4 → Fin b_hi) × (Fin 8 → Fin a))),
        ((∑ q ∈ S, ∑ u : Fin 4 → Fin n, (if c4col φ q.2 u then 1 else 0) : ℕ) : ℝ) =
        ∑ q ∈ S, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u) := fun S => by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun u _ => by unfold ind; split_ifs <;> simp
    rw [Nat.cast_add, Nat.cast_add, hsum_cast WY_I, hsum_cast WY_II] at htot_R
    simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using htot_R
  have hWY_I_card : WY_I.card ≤ b_hi * d ^ 5 * e ^ 3 := by
    have hW_tot : WY.card ≤ b_hi * d ^ 5 * e ^ 3 := by
      have heq : WY.card = (∑ w : Fin b_hi, (J w).card ^ 2) ^ 4 := by
        have h1 : WY.card = ∑ w : Fin 4 → Fin b_hi, ∏ r : Fin 4, (J (w r)).card ^ 2 := by
          have hsp : WY.card = ∑ w : Fin 4 → Fin b_hi,
              (Finset.univ.filter fun y : Fin 8 → Fin a => (w, y) ∈ WY).card := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.card_filter]
            exact Finset.sum_congr rfl fun y _ => by simp only [WY, mem_filter, mem_univ, true_and]
          rw [hsp]
          refine Finset.sum_congr rfl fun w _ => ?_
          have hbij : (Finset.univ.filter fun y : Fin 8 → Fin a => (w, y) ∈ WY).card =
              (((J (w 0) ×ˢ J (w 0)) ×ˢ (J (w 1) ×ˢ J (w 1))) ×ˢ
               ((J (w 2) ×ˢ J (w 2)) ×ˢ (J (w 3) ×ˢ J (w 3)))).card := by
            refine Finset.card_nbij (fun y => (((y 0, y 7), (y 1, y 2)), ((y 3, y 4), (y 5, y 6)))) ?_ ?_ ?_
            · intro y hy
              rcases (mem_filter.mp (mem_filter.mp hy).2).2 with ⟨h0, h1', h2, h3, h4, h5, h6, h7⟩
              simp [h0, h1', h2, h3, h4, h5, h6, h7]
            · intro y1 _ y2 _ heq
              simp only [Prod.mk.injEq] at heq
              rcases heq with ⟨⟨⟨e0, e7⟩, ⟨e1, e2⟩⟩, ⟨⟨e3, e4⟩, ⟨e5, e6⟩⟩⟩
              funext i; fin_cases i <;> assumption
            · rintro ⟨⟨⟨a0, a7⟩, ⟨a1, a2⟩⟩, ⟨⟨a3, a4⟩, ⟨a5, a6⟩⟩⟩ hmem
              simp only [Finset.mem_coe, Finset.mem_product] at hmem
              rcases hmem with ⟨⟨⟨h0, h7⟩, ⟨h1', h2⟩⟩, ⟨⟨h3, h4⟩, ⟨h5, h6⟩⟩⟩
              refine ⟨![a0, a1, a2, a3, a4, a5, a6, a7], ?_, by simp⟩
              exact mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, h0, h1', h2, h3, h4, h5, h6, h7⟩⟩
          rw [hbij]
          simp only [Finset.card_product, Fin.prod_univ_four, sq]
          ring
        rw [h1]
        have h2 := (Fintype.prod_sum (fun (_ : Fin 4) (w : Fin b_hi) => (J w).card ^ 2)).symm
        simpa [pow_succ] using h2
      rw [heq]
      have hs1 : ∑ w : Fin b_hi, (J w).card ^ 2 ≤ b_hi * d ^ 2 := by
        calc _ ≤ ∑ _w : Fin b_hi, d ^ 2 := Finset.sum_le_sum fun w _ => Nat.pow_le_pow_left (hdeg_le w) 2
          _ = b_hi * d ^ 2 := by simp
      have hs2 : ∑ w : Fin b_hi, (J w).card ^ 2 ≤ d * e := by
        calc _ ≤ ∑ w : Fin b_hi, d * (J w).card := Finset.sum_le_sum fun w _ => by
                have := hdeg_le w; nlinarith
          _ = d * ∑ w : Fin b_hi, (J w).card := (Finset.mul_sum _ _ _).symm
          _ ≤ d * e := Nat.mul_le_mul_left d hsum_degB
      calc (∑ w : Fin b_hi, (J w).card ^ 2) ^ 4
          = (∑ w : Fin b_hi, (J w).card ^ 2) * (∑ w : Fin b_hi, (J w).card ^ 2) ^ 3 := by ring
        _ ≤ (b_hi * d ^ 2) * (d * e) ^ 3 := Nat.mul_le_mul hs1 (Nat.pow_le_pow_left hs2 3)
        _ = b_hi * d ^ 5 * e ^ 3 := by ring
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans hW_tot
  have hWY_II_card : WY_II.card ≤ 65536 * b_hi ^ 4 * d ^ 4 := by
    have hper_pat : ∀ σ : Fin 8 → Fin 4,
        (WY_II.filter fun q => ∀ i j : Fin 8, σ i = σ j → q.2 i = q.2 j).card ≤ b_hi ^ 4 * d ^ 4 := by
      intro σ
      let imgs := Finset.univ.image σ
      have himgs_le : imgs.card ≤ 4 := (Finset.card_le_univ imgs).trans (by simp)
      have hcard_w : ∀ w : Fin 4 → Fin b_hi,
          ((Finset.univ : Finset (Fin 8 → Fin a)).filter fun y =>
            (w, y) ∈ WY ∧ ∀ i j : Fin 8, σ i = σ j → y i = y j).card ≤ d ^ 4 := by
        intro w
        let rep (c : {x : Fin 4 // x ∈ imgs}) : Fin 8 := (Finset.mem_image.mp c.2).choose
        have hrep : ∀ c : {x : Fin 4 // x ∈ imgs}, σ (rep c) = c.1 := fun c => (Finset.mem_image.mp c.2).choose_spec.2
        let slotW (i : Fin 8) : Fin 4 :=
          match i with
          | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 2 | 5 => 3 | 6 => 3 | 7 => 0
        have hy_mem : ∀ y, (w, y) ∈ WY → ∀ i : Fin 8, y i ∈ J (w (slotW i)) := by
          intro y hy i; rcases (mem_filter.mp hy).2 with ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
          fin_cases i <;> assumption
        have hprod_le : (Finset.univ.pi fun c : {x : Fin 4 // x ∈ imgs} => J (w (slotW (rep c)))).card ≤ d ^ 4 := by
          rw [Finset.card_pi]
          calc ∏ c : {x : Fin 4 // x ∈ imgs}, (J (w (slotW (rep c)))).card
              ≤ ∏ _c : {x : Fin 4 // x ∈ imgs}, d := Finset.prod_le_prod' fun c _ => hdeg_le _
            _ = d ^ imgs.card := by simp
            _ ≤ d ^ 4 := Nat.pow_le_pow_right hd himgs_le
        refine (Finset.card_le_card_of_injOn
          (fun y c _ => y (rep c))
          (fun y hy => Finset.mem_pi.mpr fun c _ => hy_mem y (mem_filter.mp hy).2.1 (rep c))
          (fun y₁ hy₁ y₂ hy₂ heq => funext fun i => by
            let c : {x : Fin 4 // x ∈ imgs} := ⟨σ i, Finset.mem_image_of_mem σ (mem_univ i)⟩
            have h1 := (mem_filter.mp hy₁).2.2 (rep c) i (hrep c)
            have h2 := (mem_filter.mp hy₂).2.2 (rep c) i (hrep c)
            rw [← h1, ← h2]
            exact congrFun (congrFun heq c) (mem_univ c))).trans hprod_le
      calc _ ≤ ∑ w : Fin 4 → Fin b_hi,
              ((Finset.univ : Finset (Fin 8 → Fin a)).filter fun y =>
                (w, y) ∈ WY ∧ ∀ i j : Fin 8, σ i = σ j → y i = y j).card := by
            have hsub : (WY_II.filter fun q => ∀ i j : Fin 8, σ i = σ j → q.2 i = q.2 j) ⊆
                Finset.univ.biUnion fun w : Fin 4 → Fin b_hi =>
                  ((Finset.univ : Finset (Fin 8 → Fin a)).filter fun y =>
                    (w, y) ∈ WY ∧ ∀ i j : Fin 8, σ i = σ j → y i = y j).image (fun y => (w, y)) := by
              intro q hq
              rcases mem_filter.mp hq with ⟨hq2, hσ⟩
              exact Finset.mem_biUnion.mpr ⟨q.1, mem_univ _,
                Finset.mem_image.mpr ⟨q.2, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hq2).1, hσ⟩, Prod.ext rfl rfl⟩⟩
            exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
        _ ≤ ∑ _w : Fin 4 → Fin b_hi, d ^ 4 := Finset.sum_le_sum fun w _ => hcard_w w
        _ = b_hi ^ 4 * d ^ 4 := by simp
    let patOf (q : (Fin 4 → Fin b_hi) × (Fin 8 → Fin a)) (i : Fin 8) : Fin 4 :=
      let rk := ((Finset.univ.image q.2).filter (fun v => v < q.2 i)).card
      if h : rk < 4 then ⟨rk, h⟩ else ⟨0, by decide⟩
    have hpat_inj : ∀ q ∈ WY_II, ∀ i j : Fin 8, patOf q i = patOf q j → q.2 i = q.2 j := by
      intro q hq i j hij
      let imgs := Finset.univ.image q.2
      have hcard_imgs : imgs.card ≤ 4 := by
        have hsum : ∑ v ∈ imgs, (Finset.univ.filter fun r : Fin 8 => q.2 r = v).card = 8 := by
          have := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (t := imgs) (f := q.2)
            (fun r _ => Finset.mem_image_of_mem q.2 (mem_univ r))
          simpa [Fintype.card_fin] using this.symm
        have hge2 : ∀ v ∈ imgs, 2 ≤ (Finset.univ.filter fun r : Fin 8 => q.2 r = v).card := by
          intro v hv; rcases Finset.mem_image.mp hv with ⟨r, _, rfl⟩
          rcases (mem_filter.mp hq).2 r with ⟨s, hne, heq⟩
          have hsub : ({r, s} : Finset (Fin 8)) ⊆ Finset.univ.filter fun u => q.2 u = q.2 r := by
            intro u hu; rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
            · rw [Finset.mem_singleton.mp hu']; exact mem_filter.mpr ⟨mem_univ _, heq⟩
          calc 2 = ({r, s} : Finset (Fin 8)).card := (Finset.card_pair hne.symm).symm
            _ ≤ _ := Finset.card_le_card hsub
        have : 2 * imgs.card ≤ 8 := by
          rw [← hsum]
          calc 2 * imgs.card = ∑ _v ∈ imgs, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum hge2
        omega
      have hrk_lt : ∀ r : Fin 8, (imgs.filter fun v => v < q.2 r).card < 4 := by
        intro r
        have hss : imgs.filter (fun v => v < q.2 r) ⊂ imgs := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
          have hmem : q.2 r ∈ imgs.filter (fun v => v < q.2 r) := heq.symm ▸ Finset.mem_image_of_mem q.2 (mem_univ r)
          exact lt_irrefl _ (mem_filter.mp hmem).2
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hcard_imgs
      have hcard_eq : (imgs.filter fun v => v < q.2 i).card = (imgs.filter fun v => v < q.2 j).card := by
        have h1 : (patOf q i).val = (imgs.filter fun v => v < q.2 i).card := by
          dsimp [patOf]; rw [dif_pos (hrk_lt i)]
        have h2 : (patOf q j).val = (imgs.filter fun v => v < q.2 j).card := by
          dsimp [patOf]; rw [dif_pos (hrk_lt j)]
        rw [← h1, ← h2, hij]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hss : imgs.filter (fun v => v < q.2 i) ⊂ imgs.filter (fun v => v < q.2 j) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans (mem_filter.mp hv).2 hlt⟩, fun heq => ?_⟩
          have hmem : q.2 i ∈ imgs.filter (fun v => v < q.2 i) :=
            heq.symm ▸ mem_filter.mpr ⟨Finset.mem_image_of_mem q.2 (mem_univ i), hlt⟩
          exact lt_irrefl _ (mem_filter.mp hmem).2
        exact (Finset.card_lt_card hss).ne hcard_eq
      · have hss : imgs.filter (fun v => v < q.2 j) ⊂ imgs.filter (fun v => v < q.2 i) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, lt_trans (mem_filter.mp hv).2 hgt⟩, fun heq => ?_⟩
          have hmem : q.2 j ∈ imgs.filter (fun v => v < q.2 j) :=
            heq.symm ▸ mem_filter.mpr ⟨Finset.mem_image_of_mem q.2 (mem_univ j), hgt⟩
          exact lt_irrefl _ (mem_filter.mp hmem).2
        exact (Finset.card_lt_card hss).ne hcard_eq.symm
    have hfib := Finset.card_eq_sum_card_fiberwise (f := patOf) (s := WY_II) (t := (Finset.univ : Finset (Fin 8 → Fin 4)))
      (fun _ _ => mem_univ _)
    calc WY_II.card
        = ∑ σ : Fin 8 → Fin 4, (WY_II.filter fun q => patOf q = σ).card := hfib
      _ ≤ ∑ σ : Fin 8 → Fin 4, (WY_II.filter fun q => ∀ i j : Fin 8, σ i = σ j → q.2 i = q.2 j).card :=
            Finset.sum_le_sum fun σ _ => Finset.card_le_card fun q hq => by
              rcases mem_filter.mp hq with ⟨hq2, hσ⟩
              exact mem_filter.mpr ⟨hq2, fun i j hij => hpat_inj q hq2 i j (by rw [hσ, hij])⟩
      _ ≤ ∑ _σ : Fin 8 → Fin 4, (b_hi ^ 4 * d ^ 4) := Finset.sum_le_sum fun σ _ => hper_pat σ
      _ = 65536 * b_hi ^ 4 * d ^ 4 := by simp [mul_assoc]
  have hcaseII_det : ∀ (φ : Fin a → Fin n) (y : Fin 8 → Fin a),
      (∑ u : Fin 4 → Fin n, ind (c4col φ y u)) ≤ (n : ℝ) * (t : ℝ) ^ 3 := by
    intro φ y
    let Sall : Finset (Fin 4 → Fin n) :=
      Finset.univ.biUnion fun u0 : Fin n =>
        (c.colorNeighbors (φ (y 1)) (c.color u0 (φ (y 0)))).biUnion fun u1 =>
          (c.colorNeighbors (φ (y 3)) (c.color u1 (φ (y 2)))).biUnion fun u2 =>
            (c.colorNeighbors (φ (y 5)) (c.color u2 (φ (y 4)))).image fun u3 => ![u0, u1, u2, u3]
    have hsub : (Finset.univ.filter fun u : Fin 4 → Fin n => c4col φ y u) ⊆ Sall := by
      intro u hu; rcases (mem_filter.mp hu).2 with ⟨hni, hc0, hc1, hc2, _⟩
      have hne1 : u 1 ≠ φ (y 1) := fun h => hni 1 (h ▸ Finset.mem_image_of_mem _ (mem_univ _))
      have hne2 : u 2 ≠ φ (y 3) := fun h => hni 2 (h ▸ Finset.mem_image_of_mem _ (mem_univ _))
      have hne3 : u 3 ≠ φ (y 5) := fun h => hni 3 (h ▸ Finset.mem_image_of_mem _ (mem_univ _))
      refine Finset.mem_biUnion.mpr ⟨u 0, mem_univ _,
        Finset.mem_biUnion.mpr ⟨u 1, (BalancedColoring.mem_colorNeighbors).mpr
            ⟨hne1, by rw [c.symm (φ (y 1)) (u 1)]; exact hc0.symm⟩,
          Finset.mem_biUnion.mpr ⟨u 2, (BalancedColoring.mem_colorNeighbors).mpr
              ⟨hne2, by rw [c.symm (φ (y 3)) (u 2)]; exact hc1.symm⟩,
            Finset.mem_image.mpr ⟨u 3, (BalancedColoring.mem_colorNeighbors).mpr
                ⟨hne3, by rw [c.symm (φ (y 5)) (u 3)]; exact hc2.symm⟩,
              funext fun r => by fin_cases r <;> rfl⟩⟩⟩⟩
    have hS_le : Sall.card ≤ n * t ^ 3 := by
      calc Sall.card ≤ ∑ u0 : Fin n, ∑ u1 ∈ c.colorNeighbors (φ (y 1)) (c.color u0 (φ (y 0))),
              ∑ u2 ∈ c.colorNeighbors (φ (y 3)) (c.color u1 (φ (y 2))),
                (c.colorNeighbors (φ (y 5)) (c.color u2 (φ (y 4)))).card :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ =>
                  Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)))
        _ = n * t ^ 3 := by
              simp only [c.card_colorNeighbors, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              ring
    have heq : (∑ u : Fin 4 → Fin n, ind (c4col φ y u)) =
        (((Finset.univ.filter fun u : Fin 4 → Fin n => c4col φ y u).card : ℕ) : ℝ) := by
      unfold ind; convert Finset.sum_boole (s := Finset.univ) (p := fun u : Fin 4 → Fin n => c4col φ y u)
    rw [heq]; exact_mod_cast (Finset.card_le_card hsub).trans hS_le
  have hE1 : expVal P (fun φ => ∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) ≤
      16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 := by
    have hswap : expVal P (fun φ => ∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) =
        ∑ q ∈ WY_I, expVal P (fun φ => ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) := by
      unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ q ∈ WY_I, expVal P (fun φ => ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) ≤ 2 * (t : ℝ) ^ 4 := by
      intro q hq; rcases (mem_filter.mp hq).2 with ⟨s0, huniq⟩
      exact hslot_any s0 q.2 huniq
    calc _ ≤ ∑ _q ∈ WY_I, (2 * (t : ℝ) ^ 4) := Finset.sum_le_sum hterm
      _ = (WY_I.card : ℝ) * (2 * (t : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((b_hi * d ^ 5 * e ^ 3 : ℕ) : ℝ) * (2 * (t : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hWY_I_card) (by positivity)
      _ = 2 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 := by push_cast; ring
      _ ≤ 16 * (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 := by
          nlinarith [show (0 : ℝ) ≤ (b_hi : ℝ) * (d : ℝ) ^ 5 * (e : ℝ) ^ 3 * (t : ℝ) ^ 4 by positivity]
  have hE2 : expVal P (fun φ => ∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) ≤
      65536 * (b_hi : ℝ) ^ 4 * (d : ℝ) ^ 4 * (n : ℝ) * (t : ℝ) ^ 3 := by
    calc _ ≤ expVal P (fun _ => (WY_II.card : ℝ) * ((n : ℝ) * (t : ℝ) ^ 3)) :=
            expVal_mono P fun φ =>
              (Finset.sum_le_sum fun q _ => hcaseII_det φ q.2).trans (by rw [Finset.sum_const, nsmul_eq_mul])
      _ = (WY_II.card : ℝ) * ((n : ℝ) * (t : ℝ) ^ 3) := expVal_const _ _
      _ ≤ ((65536 * b_hi ^ 4 * d ^ 4 : ℕ) : ℝ) * ((n : ℝ) * (t : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hWY_II_card) (by positivity)
      _ = _ := by push_cast; ring
  calc _ ≤ expVal P (fun φ => 6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D0 : ℝ) ^ 2 +
            (∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) +
            (∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u))) := expVal_mono P hpt
    _ = 6 * (b_hi : ℝ) ^ 2 * (n : ℝ) * (D0 : ℝ) ^ 2 +
          expVal P (fun φ => ∑ q ∈ WY_I, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) +
          expVal P (fun φ => ∑ q ∈ WY_II, ∑ u : Fin 4 → Fin n, ind (c4col φ q.2 u)) := by
        rw [expVal_add, expVal_add, expVal_const]
    _ ≤ _ := by linarith

end CoreSeqEmbed

end Erdos811.AlmostBipartiteSeqEmbed
