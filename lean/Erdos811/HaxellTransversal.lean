import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Haxell's Independent Transversal Theorem (`HaxellTransversal.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Proves Haxell's (1995/2001) classic independent transversal theorem:
if `G` is a simple graph with maximum degree `≤ D` and `P : Fin b → Finset V` are pairwise
disjoint parts each of size at least `max 1 (2 * D)`, then there exists an independent
transversal `f : Fin b → V` with `f i ∈ P i` and `¬ G.Adj (f i) (f j)` for all `i ≠ j`.

The proof follows Haxell's elementary augmenting-sequence argument using a single
`ℕ`-valued lexicographic base-`(b + 2)` measure and `Nat.strong_induction_on`.
-/

namespace Erdos811.HaxellTransversal

open Finset SimpleGraph
open scoped BigOperators

section Helpers

open scoped Classical

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V)
variable {b : ℕ} (P : Fin b → Finset V)

/-- Parts whose currently chosen vertex in partial IT `M` is adjacent to `v`. -/
noncomputable def Q_M (M : Fin b → Option V) (v : V) : Finset (Fin b) :=
  Finset.univ.filter fun i =>
    match M i with
    | some mv => G.Adj v mv
    | none => False

/-- Union of `r` and `Q_M (F[i])` for all `i < k`. -/
noncomputable def prefixParts (r : Fin b) (M : Fin b → Option V) (F : List V) (k : ℕ) : Finset (Fin b) :=
  insert r ((F.take k).toFinset.biUnion (Q_M G M))

/-- Base-`(b + 2)` prefix sum over indices `j < k` (strictly dominates all shorter tails). -/
noncomputable def prefixSum (M : Fin b → Option V) (F : List V) (k : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k,
    ((F[j]?.map (fun v => (Q_M G M v).card)).getD 0) * (b + 2) ^ (b - 1 - j)

/-- Exact Haxell termination measure for state `(M, F)`. -/
noncomputable def haxellMeasure (M : Fin b → Option V) (F : List V) : ℕ :=
  prefixSum G M F F.length + (b + 1) * (b + 2) ^ (b - 1 - F.length)

/-- A valid partial independent transversal covering exact part set `S_cov`. -/
structure ValidPIT (S_cov : Finset (Fin b)) (M : Fin b → Option V) : Prop where
  isSome_iff : ∀ i, (M i).isSome ↔ i ∈ S_cov
  mem_part : ∀ i mv, M i = some mv → mv ∈ P i
  indep : ∀ i j mi mj, i ≠ j → M i = some mi → M j = some mj → ¬ G.Adj mi mj

/-- Valid Haxell augmenting state `(M, F)` for uncovered part `r ∉ S_cov`. -/
structure ValidState (S_cov : Finset (Fin b)) (r : Fin b)
    (M : Fin b → Option V) (F : List V) : Prop where
  pit : ValidPIT G P S_cov M
  nodup : F.Nodup
  f_indep : ∀ i j : Fin F.length, i ≠ j → ¬ G.Adj (F.get i) (F.get j)
  f_mem : ∀ j : Fin F.length, ∃ p ∈ prefixParts G r M F j.1, F.get j ∈ P p
  f_disj : ∀ j : Fin F.length, Disjoint (Q_M G M (F.get j)) (prefixParts G r M F j.1)
  f_nonempty : ∀ j : Fin F.length, (Q_M G M (F.get j)).Nonempty

private lemma mem_take_mono {α : Type*} {F : List α} {x : α} {k₁ k₂ : ℕ}
    (h : x ∈ F.take k₁) (hk : k₁ ≤ k₂) : x ∈ F.take k₂ := by
  rw [List.mem_iff_getElem] at h ⊢
  rcases h with ⟨i, hi, rfl⟩
  rw [List.length_take] at hi
  refine ⟨i, ?_, by rw [List.getElem_take, List.getElem_take]⟩
  rw [List.length_take]; omega

private lemma length_take_le_len {α : Type*} (m : ℕ) (F : List α) :
    (F.take m).length ≤ F.length := by
  rw [List.length_take]
  exact Nat.min_le_right _ _

omit [DecidableEq V] in
lemma mem_Q_M_iff (M : Fin b → Option V) (v : V) (i : Fin b) :
    i ∈ Q_M G M v ↔ ∃ mv, M i = some mv ∧ G.Adj v mv := by
  unfold Q_M
  simp only [mem_filter, mem_univ, true_and]
  cases M i with
  | none => simp
  | some mv => simp

omit [DecidableEq V] in
lemma Q_M_subset_Scov {S_cov : Finset (Fin b)} {M : Fin b → Option V}
    (hpit : ValidPIT G P S_cov M) (v : V) :
    Q_M G M v ⊆ S_cov := by
  intro i hi
  rw [mem_Q_M_iff] at hi
  rcases hi with ⟨mv, hMi, _⟩
  exact (hpit.isSome_iff i).mp (by simp [hMi])

lemma prefixParts_subset_insert {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} (hpit : ValidPIT G P S_cov M) (F : List V) (k : ℕ) :
    prefixParts G r M F k ⊆ insert r S_cov := by
  intro i hi
  unfold prefixParts at hi
  rcases Finset.mem_insert.mp hi with rfl | hbi
  · exact Finset.mem_insert_self _ _
  · rcases Finset.mem_biUnion.mp hbi with ⟨f, _, hf⟩
    exact Finset.mem_insert_of_mem (Q_M_subset_Scov G P hpit f hf)

lemma prefixParts_mono (r : Fin b) (M : Fin b → Option V) (F : List V)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixParts G r M F k₁ ⊆ prefixParts G r M F k₂ := by
  intro i hi
  unfold prefixParts at hi ⊢
  rcases Finset.mem_insert.mp hi with rfl | hbi
  · exact Finset.mem_insert_self _ _
  · apply Finset.mem_insert_of_mem
    rcases Finset.mem_biUnion.mp hbi with ⟨f, hf, hQ⟩
    refine Finset.mem_biUnion.mpr ⟨f, ?_, hQ⟩
    simp only [List.mem_toFinset] at hf ⊢
    exact mem_take_mono hf hk

lemma r_mem_prefixParts (r : Fin b) (M : Fin b → Option V) (F : List V) (k : ℕ) :
    r ∈ prefixParts G r M F k :=
  Finset.mem_insert_self _ _

lemma Q_M_get_subset_prefixParts (r : Fin b) (M : Fin b → Option V) (F : List V)
    {i k : ℕ} (hi : i < F.length) (hik : i < k) :
    Q_M G M (F[i]) ⊆ prefixParts G r M F k := by
  intro p hp
  unfold prefixParts
  apply Finset.mem_insert_of_mem
  refine Finset.mem_biUnion.mpr ⟨F[i], ?_, hp⟩
  rw [List.mem_toFinset, List.mem_iff_getElem]
  refine ⟨i, ?_, by rw [List.getElem_take]⟩
  rw [List.length_take]
  omega

lemma prefixParts_succ (r : Fin b) (M : Fin b → Option V) (F : List V)
    {k : ℕ} (hk : k < F.length) :
    prefixParts G r M F (k + 1) = prefixParts G r M F k ∪ Q_M G M (F[k]) := by
  ext p
  unfold prefixParts
  simp only [mem_insert, mem_biUnion, List.mem_toFinset, mem_union]
  constructor
  · rintro (rfl | ⟨f, hf, hQ⟩)
    · exact Or.inl (Or.inl rfl)
    · rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append] at hf
      rcases hf with h1 | h2
      · exact Or.inl (Or.inr ⟨f, h1, hQ⟩)
      · simp only [List.mem_singleton] at h2
        subst h2
        exact Or.inr hQ
  · rintro ((rfl | ⟨f, hf, hQ⟩) | hQ)
    · exact Or.inl rfl
    · refine Or.inr ⟨f, ?_, hQ⟩
      exact mem_take_mono hf (Nat.le_succ k)
    · refine Or.inr ⟨F[k], ?_, hQ⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.mem_append]
      exact Or.inr (List.mem_singleton_self _)

lemma prefixParts_take_eq (r : Fin b) (M : Fin b → Option V) (F : List V)
    {m k : ℕ} (hkm : k ≤ m) :
    prefixParts G r M (F.take m) k = prefixParts G r M F k := by
  unfold prefixParts
  rw [List.take_take, Nat.min_eq_left hkm]

lemma prefixParts_append_eq (r : Fin b) (M : Fin b → Option V) (F : List V) (x : V)
    {k : ℕ} (hk : k ≤ F.length) :
    prefixParts G r M (F ++ [x]) k = prefixParts G r M F k := by
  unfold prefixParts
  rw [List.take_append_of_le_length hk]

lemma length_lt_card_prefixParts {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F) :
    ∀ k ≤ F.length, k + 1 ≤ (prefixParts G r M F k).card := by
  intro k
  induction k with
  | zero =>
    intro _
    exact Finset.card_pos.mpr ⟨r, r_mem_prefixParts G r M F 0⟩
  | succ k ih =>
    intro hk
    have hlt : k < F.length := by omega
    rw [prefixParts_succ G r M F hlt]
    have hdisj : Disjoint (prefixParts G r M F k) (Q_M G M (F[k])) := by
      simpa [List.get_eq_getElem] using (hS.f_disj ⟨k, hlt⟩).symm
    rw [Finset.card_union_of_disjoint hdisj]
    have hne : 1 ≤ (Q_M G M (F[k])).card := Finset.card_pos.mpr (hS.f_nonempty ⟨k, hlt⟩)
    have hih := ih (by omega)
    omega

lemma validState_length_lt {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F) :
    F.length < b := by
  have h1 := length_lt_card_prefixParts G P hS F.length (le_refl _)
  have h2 : (prefixParts G r M F F.length).card ≤ Fintype.card (Fin b) :=
    Finset.card_le_univ _
  rw [Fintype.card_fin] at h2
  omega

lemma validState_take {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F) (m : ℕ) :
    ValidState G P S_cov r M (F.take m) where
  pit := hS.pit
  nodup := hS.nodup.take
  f_indep i j hij := by
    have hi : i.1 < F.length := lt_of_lt_of_le i.2 (length_take_le_len m F)
    have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len m F)
    have hne : (⟨i.1, hi⟩ : Fin F.length) ≠ ⟨j.1, hj⟩ := by
      intro h; apply hij; ext; exact congrArg (fun x : Fin F.length => x.val) h
    have := hS.f_indep ⟨i.1, hi⟩ ⟨j.1, hj⟩ hne
    simpa [List.get_eq_getElem, List.getElem_take] using this
  f_mem j := by
    have hjm : j.1 < m := lt_of_lt_of_le j.2 (List.length_take_le m F)
    have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len m F)
    rw [prefixParts_take_eq G r M F (le_of_lt hjm)]
    simpa [List.get_eq_getElem, List.getElem_take] using hS.f_mem ⟨j.1, hj⟩
  f_disj j := by
    have hjm : j.1 < m := lt_of_lt_of_le j.2 (List.length_take_le m F)
    have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len m F)
    rw [prefixParts_take_eq G r M F (le_of_lt hjm)]
    simpa [List.get_eq_getElem, List.getElem_take] using hS.f_disj ⟨j.1, hj⟩
  f_nonempty j := by
    have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len m F)
    simpa [List.get_eq_getElem, List.getElem_take] using hS.f_nonempty ⟨j.1, hj⟩

lemma Q_M_pairwise_disjoint {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F)
    {i j : ℕ} (hi : i < F.length) (hj : j < F.length) (hij : i ≠ j) :
    Disjoint (Q_M G M (F[i])) (Q_M G M (F[j])) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact (hS.f_disj ⟨j, hj⟩).symm.mono_left (Q_M_get_subset_prefixParts G r M F hi hlt)
  · exact (hS.f_disj ⟨i, hi⟩).mono_right (Q_M_get_subset_prefixParts G r M F hj hgt)

omit [DecidableEq V] in
lemma Q_M_update_eq_of_notMem (M : Fin b → Option V) {k : Fin b} {cand : V} {v : V}
    (hk : k ∉ Q_M G M v) (hcand : ¬ G.Adj v cand) :
    Q_M G (Function.update M k (some cand)) v = Q_M G M v := by
  ext i
  rw [mem_Q_M_iff, mem_Q_M_iff]
  by_cases hik : i = k
  · subst hik
    simp only [Function.update_self, Option.some.injEq, exists_eq_left', hcand, false_iff]
    intro ⟨mv, hMk, hadj⟩
    exact hk ((mem_Q_M_iff G M v i).mpr ⟨mv, hMk, hadj⟩)
  · simp [Function.update_of_ne hik]

omit [DecidableEq V] in
lemma Q_M_update_eq_erase (M : Fin b → Option V) {k : Fin b} {cand : V} {v : V}
    (hcand : ¬ G.Adj v cand) :
    Q_M G (Function.update M k (some cand)) v = (Q_M G M v).erase k := by
  ext i
  rw [Finset.mem_erase, mem_Q_M_iff, mem_Q_M_iff]
  by_cases hik : i = k
  · subst hik
    simp [Function.update_self, hcand]
  · simp [hik]

lemma prefixParts_update_eq {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F)
    {j0 : ℕ} (hj0 : j0 < F.length) {k : Fin b} (hk : k ∈ Q_M G M (F[j0]))
    {cand : V} (hcand_F : ∀ i : Fin F.length, ¬ G.Adj (F.get i) cand)
    {m : ℕ} (hm : m ≤ j0) :
    prefixParts G r (Function.update M k (some cand)) F m = prefixParts G r M F m := by
  unfold prefixParts
  congr 1
  refine Finset.biUnion_congr rfl fun f hf => ?_
  rw [List.mem_toFinset, List.mem_iff_getElem] at hf
  rcases hf with ⟨i, hi, rfl⟩
  rw [List.length_take] at hi
  have hij0 : i < j0 := by omega
  have hiF : i < F.length := by omega
  have hnotk : k ∉ Q_M G M (F[i]) := by
    have hd := Q_M_pairwise_disjoint G P hS hiF hj0 (by omega)
    exact Finset.disjoint_right.mp hd hk
  have hnc : ¬ G.Adj (F[i]) cand := by
    simpa [List.get_eq_getElem] using hcand_F ⟨i, hiF⟩
  have hget : (F.take m)[i] = F[i] := List.getElem_take
  rw [hget]
  exact Q_M_update_eq_of_notMem G M hnotk hnc

lemma prefixSum_update_eq {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F)
    {j0 : ℕ} (hj0 : j0 < F.length) {k : Fin b} (hk : k ∈ Q_M G M (F[j0]))
    {cand : V} (hcand_F : ∀ i : Fin F.length, ¬ G.Adj (F.get i) cand)
    {m : ℕ} (hm : m ≤ j0) :
    prefixSum G (Function.update M k (some cand)) F m = prefixSum G M F m := by
  unfold prefixSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hiF : i < F.length := by omega
  rw [List.getElem?_eq_getElem hiF]
  have hnotk : k ∉ Q_M G M (F[i]) := by
    have hd := Q_M_pairwise_disjoint G P hS hiF hj0 (by omega)
    exact Finset.disjoint_right.mp hd hk
  have hnc : ¬ G.Adj (F[i]) cand := by
    simpa [List.get_eq_getElem] using hcand_F ⟨i, hiF⟩
  simp [Q_M_update_eq_of_notMem G M hnotk hnc]

omit [DecidableEq V] in
lemma prefixSum_take_eq (M : Fin b → Option V) (F : List V) {m k : ℕ} (hkm : k ≤ m) :
    prefixSum G M (F.take m) k = prefixSum G M F k := by
  unfold prefixSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [List.getElem?_take_of_lt (by omega : i < m)]

omit [DecidableEq V] in
lemma prefixSum_mono (M : Fin b → Option V) (F : List V) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    prefixSum G M F k₁ ≤ prefixSum G M F k₂ := by
  unfold prefixSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) fun _ _ _ => Nat.zero_le _

omit [DecidableEq V] in
lemma prefixSum_succ (M : Fin b → Option V) (F : List V) {k : ℕ} (hk : k < F.length) :
    prefixSum G M F (k + 1) =
      prefixSum G M F k + (Q_M G M (F[k])).card * (b + 2) ^ (b - 1 - k) := by
  unfold prefixSum
  rw [Finset.sum_range_succ, List.getElem?_eq_getElem hk]
  simp

/-- Base-`(b + 2)` strict decrease when position `j0` drops by `1` and the list is truncated at `j0 + 1`. -/
lemma haxellMeasure_drop_at {S_cov : Finset (Fin b)} {r : Fin b}
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F)
    {j0 : ℕ} (hj0 : j0 < F.length) {k : Fin b} (hk : k ∈ Q_M G M (F[j0]))
    {cand : V} (hcand_F : ∀ i : Fin F.length, ¬ G.Adj (F.get i) cand) :
    haxellMeasure G (Function.update M k (some cand)) (F.take (j0 + 1)) <
      prefixSum G M F (j0 + 1) := by
  have hlen_lt : F.length < b := validState_length_lt G P hS
  have hlen_take : (F.take (j0 + 1)).length = j0 + 1 := by
    rw [List.length_take]; omega
  unfold haxellMeasure
  rw [hlen_take, prefixSum_take_eq G (Function.update M k (some cand)) F (le_refl _)]
  rw [prefixSum_succ G (Function.update M k (some cand)) F hj0, prefixSum_succ G M F hj0]
  rw [prefixSum_update_eq G P hS hj0 hk hcand_F (le_refl j0)]
  have hnc : ¬ G.Adj (F[j0]) cand := by
    simpa [List.get_eq_getElem] using hcand_F ⟨j0, hj0⟩
  rw [Q_M_update_eq_erase G M hnc, Finset.card_erase_of_mem hk]
  have hqpos : 1 ≤ (Q_M G M (F[j0])).card := Finset.card_pos.mpr ⟨k, hk⟩
  have hpow_pos : 0 < (b + 2) ^ (b - 1 - (j0 + 1)) := by positivity
  have hexp : b - 1 - j0 = (b - 1 - (j0 + 1)) + 1 := by omega
  have htail : (b + 1) * (b + 2) ^ (b - 1 - (j0 + 1)) < (b + 2) ^ (b - 1 - j0) := by
    rw [hexp, pow_succ]
    nlinarith
  have hmul : ((Q_M G M (F[j0])).card - 1) * (b + 2) ^ (b - 1 - j0) + (b + 2) ^ (b - 1 - j0) =
      (Q_M G M (F[j0])).card * (b + 2) ^ (b - 1 - j0) := by
    calc ((Q_M G M (F[j0])).card - 1) * (b + 2) ^ (b - 1 - j0) + (b + 2) ^ (b - 1 - j0)
        = (((Q_M G M (F[j0])).card - 1) + 1) * (b + 2) ^ (b - 1 - j0) := by ring
      _ = (Q_M G M (F[j0])).card * (b + 2) ^ (b - 1 - j0) := by rw [Nat.sub_add_cancel hqpos]
  calc prefixSum G M F j0 + ((Q_M G M (F[j0])).card - 1) * (b + 2) ^ (b - 1 - j0) +
          (b + 1) * (b + 2) ^ (b - 1 - (j0 + 1))
      < prefixSum G M F j0 + ((Q_M G M (F[j0])).card - 1) * (b + 2) ^ (b - 1 - j0) +
          (b + 2) ^ (b - 1 - j0) := by omega
    _ = prefixSum G M F j0 + (((Q_M G M (F[j0])).card - 1) * (b + 2) ^ (b - 1 - j0) +
          (b + 2) ^ (b - 1 - j0)) := by omega
    _ = prefixSum G M F j0 + (Q_M G M (F[j0])).card * (b + 2) ^ (b - 1 - j0) := by rw [hmul]

/-- Counting lemma: for `D ≥ 1` and `∀ i, 2 * D ≤ |P i|`, there is a vertex in `V(S_L)`
outside `N(F) ∪ N(M(S_L \ {r}))` (hence automatically outside `F` and `M`). -/
lemma exists_cand_outside [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcard : ∀ i : Fin b, max 1 (2 * D) ≤ (P i).card)
    {S_cov : Finset (Fin b)} {r : Fin b} (hr : r ∉ S_cov)
    {M : Fin b → Option V} {F : List V} (hS : ValidState G P S_cov r M F) :
    let SL := prefixParts G r M F F.length
    ∃ cand : V,
      (∃ p ∈ SL, cand ∈ P p) ∧
      (∀ i : Fin F.length, ¬ G.Adj (F.get i) cand) ∧
      (∀ i ∈ SL, ∀ mv, M i = some mv → ¬ G.Adj cand mv) ∧
      cand ∉ F := by
  intro SL
  let V_SL : Finset V := SL.biUnion P
  let M_SL : Finset V := (SL.erase r).biUnion (fun i => (M i).toFinset)
  let bad : Finset V :=
    F.toFinset.biUnion (fun v => G.neighborFinset v) ∪
    M_SL.biUnion (fun v => G.neighborFinset v)
  have hcard_VSL : 2 * D * SL.card ≤ V_SL.card := by
    have hpw : (SL : Set (Fin b)).PairwiseDisjoint P := by
      intro i _ j _ hij
      exact hdisj i j hij
    rw [Finset.card_biUnion hpw]
    calc 2 * D * SL.card = ∑ _i ∈ SL, 2 * D := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ SL, (P i).card :=
          Finset.sum_le_sum fun i _ => le_trans (le_max_right _ _) (hcard i)
  have hcard_MSL : M_SL.card ≤ SL.card - 1 := by
    calc M_SL.card ≤ ∑ i ∈ SL.erase r, ((M i).toFinset).card := Finset.card_biUnion_le
      _ ≤ ∑ _i ∈ SL.erase r, 1 := Finset.sum_le_sum fun i _ => by cases M i <;> simp
      _ = (SL.erase r).card := by simp
      _ = SL.card - 1 := Finset.card_erase_of_mem (r_mem_prefixParts G r M F F.length)
  have hF_le : F.toFinset.card ≤ SL.card - 1 := by
    have h1 : F.length + 1 ≤ SL.card := length_lt_card_prefixParts G P hS F.length (le_refl _)
    have h2 : F.toFinset.card = F.length := List.toFinset_card_of_nodup hS.nodup
    omega
  have hbad_le : bad.card ≤ 2 * D * (SL.card - 1) := by
    have h1 : (F.toFinset.biUnion (fun v => G.neighborFinset v)).card ≤ F.toFinset.card * D := by
      calc _ ≤ ∑ v ∈ F.toFinset, (G.neighborFinset v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ F.toFinset, D := Finset.sum_le_sum fun v _ => hdeg v
        _ = F.toFinset.card * D := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : (M_SL.biUnion (fun v => G.neighborFinset v)).card ≤ M_SL.card * D := by
      calc _ ≤ ∑ v ∈ M_SL, (G.neighborFinset v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ M_SL, D := Finset.sum_le_sum fun v _ => hdeg v
        _ = M_SL.card * D := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : bad.card ≤ (F.toFinset.biUnion (fun v => G.neighborFinset v)).card +
        (M_SL.biUnion (fun v => G.neighborFinset v)).card := Finset.card_union_le _ _
    have h4 : F.toFinset.card * D ≤ (SL.card - 1) * D := Nat.mul_le_mul_right D hF_le
    have h5 : M_SL.card * D ≤ (SL.card - 1) * D := Nat.mul_le_mul_right D hcard_MSL
    nlinarith
  have hSL_pos : 1 ≤ SL.card := Finset.card_pos.mpr ⟨r, r_mem_prefixParts G r M F F.length⟩
  have hlt : bad.card < V_SL.card := by
    calc bad.card ≤ 2 * D * (SL.card - 1) := hbad_le
      _ < 2 * D * SL.card := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ ≤ V_SL.card := hcard_VSL
  have hne : (V_SL \ bad).Nonempty := Finset.card_pos.mp (by
    have hsd := Finset.card_sdiff_add_card_inter V_SL bad
    have hint : (V_SL ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
    omega)
  rcases hne with ⟨cand, hcand⟩
  rw [Finset.mem_sdiff] at hcand
  rcases hcand with ⟨hc_V, hc_nb⟩
  rcases Finset.mem_biUnion.mp hc_V with ⟨p, hp, hcp⟩
  refine ⟨cand, ⟨p, hp, hcp⟩, ?_, ?_, ?_⟩
  · intro i hadj
    apply hc_nb
    apply Finset.mem_union_left
    refine Finset.mem_biUnion.mpr ⟨F.get i, ?_, ?_⟩
    · exact List.mem_toFinset.mpr (List.get_mem F i)
    · rw [SimpleGraph.mem_neighborFinset]; exact hadj
  · intro i hi mv hMi hadj
    apply hc_nb
    apply Finset.mem_union_right
    have hir : i ≠ r := by
      rintro rfl
      exact hr ((hS.pit.isSome_iff i).mp (by simp [hMi]))
    refine Finset.mem_biUnion.mpr ⟨mv, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hir, hi⟩, ?_⟩
      simp [hMi]
    · rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm
  · intro hmemF
    -- Every f ∈ F has a nonempty Q_M, hence a neighbor mv ∈ M_SL!
    rw [List.mem_iff_get] at hmemF
    rcases hmemF with ⟨j, rfl⟩
    rcases hS.f_nonempty j with ⟨i, hi⟩
    rw [mem_Q_M_iff] at hi
    rcases hi with ⟨mv, hMi, hadj⟩
    have hi_SL : i ∈ SL :=
      Q_M_get_subset_prefixParts G r M F j.2 (by omega) ((mem_Q_M_iff G M (F.get j) i).mpr ⟨mv, hMi, hadj⟩)
    have hir : i ≠ r := by
      rintro rfl
      exact hr ((hS.pit.isSome_iff i).mp (by simp [hMi]))
    apply hc_nb
    apply Finset.mem_union_right
    refine Finset.mem_biUnion.mpr ⟨mv, ?_, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_erase.mpr ⟨hir, hi_SL⟩, ?_⟩
      simp [hMi]
    · rw [SimpleGraph.mem_neighborFinset]; exact hadj.symm

/-- Inner Haxell swap-down recursion: given a valid state `(M, F)` and a vertex `cand` in
`V(S_L)` non-adjacent to all of `F` and all of `M`, either extend `M` to cover `insert r S_cov`,
or produce a new valid state `(M', F')` with `haxellMeasure M' F' < prefixSum M F F.length`. -/
lemma swap_down
    {S_cov : Finset (Fin b)} {r : Fin b} (hr : r ∉ S_cov) :
    ∀ (L : ℕ) (M : Fin b → Option V) (F : List V),
      F.length = L →
      ValidState G P S_cov r M F →
      ∀ (cand : V),
        (∃ p ∈ prefixParts G r M F F.length, cand ∈ P p) →
        (∀ i : Fin F.length, ¬ G.Adj (F.get i) cand) →
        (∀ i mv, M i = some mv → ¬ G.Adj cand mv) →
        (∃ M', ValidPIT G P (insert r S_cov) M') ∨
        (∃ M' F', ValidState G P S_cov r M' F' ∧
          haxellMeasure G M' F' < prefixSum G M F F.length) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro M F hlen hS cand ⟨p, hpSL, hcand_P⟩ hcand_F hcand_M
    by_cases hpr : p = r
    · -- Base win: place `cand` directly into uncovered part `r`!
      left
      refine ⟨Function.update M r (some cand), ?_⟩
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hir : i = r
        · subst hir; simp
        · simp [hir, hS.pit.isSome_iff i]
      · intro i mv hmv
        by_cases hir : i = r
        · subst hir
          simp only [Function.update_self, Option.some.injEq] at hmv
          subst hmv; exact hpr ▸ hcand_P
        · rw [Function.update_of_ne hir] at hmv
          exact hS.pit.mem_part i mv hmv
      · intro i j mi mj hij hmi hmj
        by_cases hir : i = r
        · subst hir
          simp only [Function.update_self, Option.some.injEq] at hmi
          subst hmi
          rw [Function.update_of_ne hij.symm] at hmj
          exact hcand_M j mj hmj
        · by_cases hjr : j = r
          · subst hjr
            simp only [Function.update_self, Option.some.injEq] at hmj
            subst hmj
            rw [Function.update_of_ne hij] at hmi
            exact fun h => hcand_M i mi hmi h.symm
          · rw [Function.update_of_ne hir] at hmi
            rw [Function.update_of_ne hjr] at hmj
            exact hS.pit.indep i j mi mj hij hmi hmj
    · -- `p ∈ SL \ {r}`: find the unique `j0 < F.length` with `p ∈ Q_M(F[j0])`.
      unfold prefixParts at hpSL
      have hpbi := (Finset.mem_insert.mp hpSL).resolve_left hpr
      rcases Finset.mem_biUnion.mp hpbi with ⟨f0, hf0, hpQ0⟩
      rw [List.mem_toFinset, List.mem_iff_getElem] at hf0
      rcases hf0 with ⟨j0, hj0_take, rfl⟩
      have hj0 : j0 < F.length := by rw [List.length_take] at hj0_take; omega
      have hpQ : p ∈ Q_M G M (F[j0]) := by simpa [List.getElem_take] using hpQ0
      have hp_Scov : p ∈ S_cov := Q_M_subset_Scov G P hS.pit (F[j0]) hpQ
      let M' : Fin b → Option V := Function.update M p (some cand)
      have hpit' : ValidPIT G P S_cov M' := by
        refine ⟨?_, ?_, ?_⟩
        · intro i
          by_cases hip : i = p
          · subst hip; simp [M', hp_Scov]
          · simp [M', Function.update_of_ne hip, hS.pit.isSome_iff i]
        · intro i mv hmv
          by_cases hip : i = p
          · subst hip
            simp only [M', Function.update_self, Option.some.injEq] at hmv
            subst hmv; exact hcand_P
          · simp only [M', Function.update_of_ne hip] at hmv
            exact hS.pit.mem_part i mv hmv
        · intro i j mi mj hij hmi hmj
          by_cases hip : i = p
          · subst hip
            simp only [M', Function.update_self, Option.some.injEq] at hmi
            subst hmi
            simp only [M', Function.update_of_ne hij.symm] at hmj
            exact hcand_M j mj hmj
          · by_cases hjp : j = p
            · subst hjp
              simp only [M', Function.update_self, Option.some.injEq] at hmj
              subst hmj
              simp only [M', Function.update_of_ne hij] at hmi
              exact fun h => hcand_M i mi hmi h.symm
            · simp only [M', Function.update_of_ne hip] at hmi
              simp only [M', Function.update_of_ne hjp] at hmj
              exact hS.pit.indep i j mi mj hij hmi hmj
      have hnc_j0 : ¬ G.Adj (F[j0]) cand := by
        simpa [List.get_eq_getElem] using hcand_F ⟨j0, hj0⟩
      by_cases hne' : (Q_M G M' (F[j0])).Nonempty
      · -- Case A: `F[j0]` still hits another part in `M'`, so truncate to `F.take (j0 + 1)`!
        right
        refine ⟨M', F.take (j0 + 1), ?_, ?_⟩
        · refine ⟨hpit', hS.nodup.take, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            have hi : i.1 < F.length := lt_of_lt_of_le i.2 (length_take_le_len (j0 + 1) F)
            have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len (j0 + 1) F)
            have := hS.f_indep ⟨i.1, hi⟩ ⟨j.1, hj⟩
              (by intro h; apply hij; ext; exact congrArg (fun x : Fin F.length => x.val) h)
            simpa [List.get_eq_getElem, List.getElem_take] using this
          · intro j
            have hj_lt : j.1 < j0 + 1 := lt_of_lt_of_le j.2 (List.length_take_le (j0 + 1) F)
            have hj_le : j.1 ≤ j0 := Nat.lt_succ_iff.mp hj_lt
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len (j0 + 1) F)
            rw [prefixParts_take_eq G r M' F (by omega),
              prefixParts_update_eq G P hS hj0 hpQ hcand_F hj_le]
            simpa [List.get_eq_getElem, List.getElem_take] using hS.f_mem ⟨j.1, hjF⟩
          · intro j
            have hj_lt : j.1 < j0 + 1 := lt_of_lt_of_le j.2 (List.length_take_le (j0 + 1) F)
            have hj_le : j.1 ≤ j0 := Nat.lt_succ_iff.mp hj_lt
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len (j0 + 1) F)
            rw [prefixParts_take_eq G r M' F (by omega),
              prefixParts_update_eq G P hS hj0 hpQ hcand_F hj_le]
            have hsub : Q_M G M' ((F.take (j0 + 1)).get j) ⊆ Q_M G M (F.get ⟨j.1, hjF⟩) := by
              intro q hq
              simp only [List.get_eq_getElem, List.getElem_take] at hq ⊢
              rw [Q_M_update_eq_erase G M (by simpa [List.get_eq_getElem] using hcand_F ⟨j.1, hjF⟩)] at hq
              exact Finset.mem_of_mem_erase hq
            exact (hS.f_disj ⟨j.1, hjF⟩).mono_left hsub
          · intro j
            have hj_lt : j.1 < j0 + 1 := lt_of_lt_of_le j.2 (List.length_take_le (j0 + 1) F)
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len (j0 + 1) F)
            simp only [List.get_eq_getElem, List.getElem_take]
            by_cases heq : j.1 = j0
            · simpa [heq] using hne'
            · have hnotp : p ∉ Q_M G M (F[j.1]) :=
                Finset.disjoint_right.mp (Q_M_pairwise_disjoint G P hS hjF hj0 heq) hpQ
              have hncj : ¬ G.Adj (F[j.1]) cand := by
                simpa [List.get_eq_getElem] using hcand_F ⟨j.1, hjF⟩
              rw [Q_M_update_eq_of_notMem G M hnotp hncj]
              simpa [List.get_eq_getElem] using hS.f_nonempty ⟨j.1, hjF⟩
        · exact lt_of_lt_of_le (haxellMeasure_drop_at G P hS hj0 hpQ hcand_F)
            (prefixSum_mono G M F (by omega : j0 + 1 ≤ F.length))
      · -- Case B: `Q_M'(F[j0]) = ∅`, so `F[j0]` has NO neighbor in `M'` at all; recurse on `F.take j0`!
        have hSt : ValidState G P S_cov r M' (F.take j0) := by
          refine ⟨hpit', hS.nodup.take, ?_, ?_, ?_, ?_⟩
          · intro i j hij
            have hi : i.1 < F.length := lt_of_lt_of_le i.2 (length_take_le_len j0 F)
            have hj : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len j0 F)
            have := hS.f_indep ⟨i.1, hi⟩ ⟨j.1, hj⟩
              (by intro h; apply hij; ext; exact congrArg (fun x : Fin F.length => x.val) h)
            simpa [List.get_eq_getElem, List.getElem_take] using this
          · intro j
            have hj_lt : j.1 < j0 := lt_of_lt_of_le j.2 (List.length_take_le j0 F)
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len j0 F)
            rw [prefixParts_take_eq G r M' F (le_of_lt hj_lt),
              prefixParts_update_eq G P hS hj0 hpQ hcand_F (le_of_lt hj_lt)]
            simpa [List.get_eq_getElem, List.getElem_take] using hS.f_mem ⟨j.1, hjF⟩
          · intro j
            have hj_lt : j.1 < j0 := lt_of_lt_of_le j.2 (List.length_take_le j0 F)
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len j0 F)
            rw [prefixParts_take_eq G r M' F (le_of_lt hj_lt),
              prefixParts_update_eq G P hS hj0 hpQ hcand_F (le_of_lt hj_lt)]
            have hnotp : p ∉ Q_M G M (F[j.1]) :=
              Finset.disjoint_right.mp (Q_M_pairwise_disjoint G P hS hjF hj0 (by omega)) hpQ
            have hncj : ¬ G.Adj (F[j.1]) cand := by
              simpa [List.get_eq_getElem] using hcand_F ⟨j.1, hjF⟩
            simp only [List.get_eq_getElem, List.getElem_take]
            rw [Q_M_update_eq_of_notMem G M hnotp hncj]
            simpa [List.get_eq_getElem] using hS.f_disj ⟨j.1, hjF⟩
          · intro j
            have hj_lt : j.1 < j0 := lt_of_lt_of_le j.2 (List.length_take_le j0 F)
            have hjF : j.1 < F.length := lt_of_lt_of_le j.2 (length_take_le_len j0 F)
            have hnotp : p ∉ Q_M G M (F[j.1]) :=
              Finset.disjoint_right.mp (Q_M_pairwise_disjoint G P hS hjF hj0 (by omega)) hpQ
            have hncj : ¬ G.Adj (F[j.1]) cand := by
              simpa [List.get_eq_getElem] using hcand_F ⟨j.1, hjF⟩
            simp only [List.get_eq_getElem, List.getElem_take]
            rw [Q_M_update_eq_of_notMem G M hnotp hncj]
            simpa [List.get_eq_getElem] using hS.f_nonempty ⟨j.1, hjF⟩
        have hlen_t : (F.take j0).length = j0 := by rw [List.length_take]; omega
        have hmem_t : ∃ p' ∈ prefixParts G r M' (F.take j0) (F.take j0).length, F[j0] ∈ P p' := by
          rw [hlen_t, prefixParts_take_eq G r M' F (le_refl j0),
            prefixParts_update_eq G P hS hj0 hpQ hcand_F (le_refl j0)]
          simpa [List.get_eq_getElem] using hS.f_mem ⟨j0, hj0⟩
        have hF_t : ∀ i : Fin (F.take j0).length, ¬ G.Adj ((F.take j0).get i) (F[j0]) := by
          intro i
          have hi : i.1 < j0 := lt_of_lt_of_eq i.2 hlen_t
          have hiF : i.1 < F.length := by omega
          simpa [List.get_eq_getElem, List.getElem_take] using
            hS.f_indep ⟨i.1, hiF⟩ ⟨j0, hj0⟩
              (by intro h; have heq : i.1 = j0 := congrArg (fun x : Fin F.length => x.val) h; omega)
        have hM_t : ∀ i mv, M' i = some mv → ¬ G.Adj (F[j0]) mv := by
          intro i mv hmi hadj
          exact hne' ⟨i, (mem_Q_M_iff G M' (F[j0]) i).mpr ⟨mv, hmi, hadj⟩⟩
        have hrec := ih j0 (by rw [← hlen]; exact hj0) M' (F.take j0) hlen_t hSt (F[j0]) hmem_t hF_t hM_t
        rcases hrec with hwin | ⟨M'', F'', hS'', hlt⟩
        · exact Or.inl hwin
        · right
          refine ⟨M'', F'', hS'', ?_⟩
          rw [hlen_t, prefixSum_take_eq G M' F (le_refl j0),
            prefixSum_update_eq G P hS hj0 hpQ hcand_F (le_refl j0)] at hlt
          exact lt_of_lt_of_le hlt (prefixSum_mono G M F (by omega : j0 ≤ F.length))

/-- Extend any valid partial IT covering `S_cov` to cover `insert r S_cov` (`r ∉ S_cov`). -/
lemma haxell_extend_one [Fintype V] [DecidableRel G.Adj] {D : ℕ} (hD : 1 ≤ D)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcard : ∀ i : Fin b, max 1 (2 * D) ≤ (P i).card)
    {S_cov : Finset (Fin b)} {r : Fin b} (hr : r ∉ S_cov)
    {M0 : Fin b → Option V} (hpit0 : ValidPIT G P S_cov M0) :
    ∃ M', ValidPIT G P (insert r S_cov) M' := by
  suffices h : ∀ (μ : ℕ) (M : Fin b → Option V) (F : List V),
      haxellMeasure G M F = μ → ValidState G P S_cov r M F →
      ∃ M', ValidPIT G P (insert r S_cov) M' by
    refine h (haxellMeasure G M0 []) M0 [] rfl ?_
    refine ⟨hpit0, List.nodup_nil, ?_, ?_, ?_, ?_⟩ <;> intro j <;> exact absurd j.2 (by simp)
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro M F hμ hS
    rcases exists_cand_outside G P hD hdisj hdeg hcard hr hS with
      ⟨cand, hcand_SL, hcand_F, hcand_M, hcand_notF⟩
    by_cases hQ : (Q_M G M cand).Nonempty
    · -- Extend `F` by appending `cand`: strict decrease of `haxellMeasure`!
      have hlen_lt : F.length < b := validState_length_lt G P hS
      have hdisj_cand : Disjoint (Q_M G M cand) (prefixParts G r M F F.length) := by
        rw [Finset.disjoint_left]
        intro i hiQ hiSL
        rw [mem_Q_M_iff] at hiQ
        rcases hiQ with ⟨mv, hMi, hadj⟩
        exact hcand_M i hiSL mv hMi hadj
      have hS_ext : ValidState G P S_cov r M (F ++ [cand]) := by
        refine ⟨hS.pit, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hS.nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy
          subst hy; intro heq; subst heq; exact hcand_notF hx
        · intro i j hij
          have hi : i.1 < F.length + 1 := by simpa using i.2
          have hj : j.1 < F.length + 1 := by simpa using j.2
          by_cases hiF : i.1 < F.length
          · by_cases hjF : j.1 < F.length
            · have := hS.f_indep ⟨i.1, hiF⟩ ⟨j.1, hjF⟩
                (by intro h; apply hij; ext; exact congrArg (fun x : Fin F.length => x.val) h)
              simpa [List.get_eq_getElem, List.getElem_append_left hiF,
                List.getElem_append_left hjF] using this
            · have hjeq : j.1 = F.length := by omega
              simpa [List.get_eq_getElem, List.getElem_append_left hiF, hjeq] using
                hcand_F ⟨i.1, hiF⟩
          · have hieq : i.1 = F.length := by omega
            have hjF : j.1 < F.length := by
              have : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
              omega
            intro hadj
            exact hcand_F ⟨j.1, hjF⟩
              (by simpa [List.get_eq_getElem, hieq, List.getElem_append_left hjF] using hadj.symm)
        · intro j
          have hj : j.1 < F.length + 1 := by simpa using j.2
          by_cases hjF : j.1 < F.length
          · rw [prefixParts_append_eq G r M F cand (le_of_lt hjF)]
            simpa [List.get_eq_getElem, List.getElem_append_left hjF] using hS.f_mem ⟨j.1, hjF⟩
          · have hjeq : j.1 = F.length := by omega
            rw [hjeq, prefixParts_append_eq G r M F cand (le_refl _)]
            simpa [List.get_eq_getElem, hjeq] using hcand_SL
        · intro j
          have hj : j.1 < F.length + 1 := by simpa using j.2
          by_cases hjF : j.1 < F.length
          · rw [prefixParts_append_eq G r M F cand (le_of_lt hjF)]
            simpa [List.get_eq_getElem, List.getElem_append_left hjF] using hS.f_disj ⟨j.1, hjF⟩
          · have hjeq : j.1 = F.length := by omega
            rw [hjeq, prefixParts_append_eq G r M F cand (le_refl _)]
            simpa [List.get_eq_getElem, hjeq] using hdisj_cand
        · intro j
          have hj : j.1 < F.length + 1 := by simpa using j.2
          by_cases hjF : j.1 < F.length
          · simpa [List.get_eq_getElem, List.getElem_append_left hjF] using hS.f_nonempty ⟨j.1, hjF⟩
          · have hjeq : j.1 = F.length := by omega
            simpa [List.get_eq_getElem, hjeq] using hQ
      have hμ_lt : haxellMeasure G M (F ++ [cand]) < μ := by
        rw [← hμ]
        unfold haxellMeasure
        have hlen_app : (F ++ [cand]).length = F.length + 1 := by simp
        rw [hlen_app, prefixSum_succ G M (F ++ [cand]) (by omega)]
        have hpref_eq : prefixSum G M (F ++ [cand]) F.length = prefixSum G M F F.length := by
          unfold prefixSum
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi
          rw [List.getElem?_append_left hi]
        rw [hpref_eq]
        have hget_last : (F ++ [cand])[F.length]'(by omega) = cand := by simp
        rw [hget_last]
        have hq_le : (Q_M G M cand).card ≤ b := by
          have := Finset.card_le_univ (Q_M G M cand)
          rwa [Fintype.card_fin] at this
        have hlen_ext : F.length + 1 < b := by
          have := validState_length_lt G P hS_ext
          rwa [hlen_app] at this
        have hpow_pos : 0 < (b + 2) ^ (b - 1 - (F.length + 1)) := by positivity
        have hexp : b - 1 - F.length = (b - 1 - (F.length + 1)) + 1 := by omega
        -- `q * B^e + (b + 1) * B^{e-1} < (b + 1) * B^e` since `q <= b` and `b + 1 < b + 2`!
        have hstep : (Q_M G M cand).card * (b + 2) ^ (b - 1 - F.length) +
            (b + 1) * (b + 2) ^ (b - 1 - (F.length + 1)) <
            (b + 1) * (b + 2) ^ (b - 1 - F.length) := by
          have h1 : (b + 1) * (b + 2) ^ (b - 1 - (F.length + 1)) < (b + 2) ^ (b - 1 - F.length) := by
            rw [hexp, pow_succ]
            nlinarith
          have h2 : (Q_M G M cand).card * (b + 2) ^ (b - 1 - F.length) +
              (b + 2) ^ (b - 1 - F.length) ≤ (b + 1) * (b + 2) ^ (b - 1 - F.length) := by
            rw [show (Q_M G M cand).card * (b + 2) ^ (b - 1 - F.length) +
                (b + 2) ^ (b - 1 - F.length) =
                ((Q_M G M cand).card + 1) * (b + 2) ^ (b - 1 - F.length) by ring]
            exact Nat.mul_le_mul_right _ (by omega)
          omega
        omega
      exact ih _ hμ_lt M (F ++ [cand]) rfl hS_ext
    · -- `Q_M M cand = ∅`: `cand` has NO neighbor in `M` at all! Invoke `swap_down`!
      have hcand_allM : ∀ i mv, M i = some mv → ¬ G.Adj cand mv := by
        intro i mv hMi hadj
        exact hQ ⟨i, (mem_Q_M_iff G M cand i).mpr ⟨mv, hMi, hadj⟩⟩
      rcases swap_down G P hr F.length M F rfl hS cand hcand_SL hcand_F hcand_allM with
        hwin | ⟨M', F', hS', hlt⟩
      · exact hwin
      · have hμ_lt : haxellMeasure G M' F' < μ := by
          rw [← hμ]
          exact lt_of_lt_of_le hlt (Nat.le_add_right _ _)
        exact ih _ hμ_lt M' F' rfl hS'

end Helpers

/-- **Haxell's Independent Transversal Theorem (1995/2001):**
If every vertex of `G` has degree at most `D`, and `P : Fin b → Finset V` are pairwise disjoint
parts each of size at least `max 1 (2 * D)`, then `G` admits an independent transversal selecting
one vertex from each part. -/
theorem haxell_independent_transversal
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {b D : ℕ} (P : Fin b → Finset V)
    (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (hdeg : ∀ v : V, (G.neighborFinset v).card ≤ D)
    (hcard : ∀ i : Fin b, max 1 (2 * D) ≤ (P i).card) :
    ∃ f : Fin b → V, (∀ i, f i ∈ P i) ∧ (∀ i j, i ≠ j → ¬ G.Adj (f i) (f j)) := by
  by_cases hD0 : D = 0
  · subst hD0
    have hne : ∀ i : Fin b, (P i).Nonempty := fun i =>
      Finset.card_pos.mp (lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) (hcard i)))
    refine ⟨fun i => (hne i).choose, fun i => (hne i).choose_spec, fun i j _ hadj => ?_⟩
    have hmem : (hne j).choose ∈ G.neighborFinset (hne i).choose := by
      rw [SimpleGraph.mem_neighborFinset]; exact hadj
    have hpos : 0 < (G.neighborFinset (hne i).choose).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have := hdeg (hne i).choose
    omega
  · have hD : 1 ≤ D := by omega
    have hbuild : ∀ (S : Finset (Fin b)), ∃ M : Fin b → Option V, ValidPIT G P S M := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        refine ⟨fun _ => none, ?_, ?_, ?_⟩ <;> simp
      | @insert r S hr ih =>
        rcases ih with ⟨M, hM⟩
        exact haxell_extend_one G P hD hdisj hdeg hcard hr hM
    rcases hbuild Finset.univ with ⟨M, hM⟩
    have hsome : ∀ i : Fin b, ∃ v, M i = some v := fun i =>
      Option.isSome_iff_exists.mp ((hM.isSome_iff i).mpr (Finset.mem_univ i))
    refine ⟨fun i => (hsome i).choose,
      fun i => hM.mem_part i _ (hsome i).choose_spec,
      fun i j hij => hM.indep i j _ _ hij (hsome i).choose_spec (hsome j).choose_spec⟩

end Erdos811.HaxellTransversal
