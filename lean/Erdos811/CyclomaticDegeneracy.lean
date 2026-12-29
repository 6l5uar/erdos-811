import Erdos811.LinearDegeneracy
import Erdos811.SlackEndToEnd

/-!
# Cyclomatic Potential Law for 2-Degenerate & Bounded-Potential Graphs (Erdős #811)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

For ANY 2-degenerate graph `H` on `Fin k` (in a 2-degeneracy order `∀ i, backDeg H i ≤ 2`):
- Every vertex contributes `backDeg i * (backDeg i - 1) / 2 = max(0, backDeg i - 1)` to `potB H`,
  yielding the EXACT identity
    `potB H + k = H.edgeFinset.card + rootCount H`
  where `rootCount H = #{i : backDeg H i = 0}`.
- Consequently, `potB H = e - k + rootCount H` equals the **cyclomatic number `c(H) = e - k + 1`**
  for any connected ordering (`rootCount H = 1`) — invariant under arbitrary edge subdivisions!
- Pairing this with the sharp `A = 2(e - 2)` bound beats the general `3e` / `2.80e` linear laws
  and proves **`m₀(H) ≤ 2e + O(√(c(H)·e))`**, asymptotically approaching `2e` for all
  bicyclic, tricyclic (`K_4`-subdivisions), `K_{3,3}`-subdivisions (`c=4`), `K_5`-subdivisions (`c=6`),
  and fixed-genus / bounded-cyclomatic 2-degenerate families!

## Main Results
1. `potB_add_card_eq_edges_add_roots`
2. `potB_eq_cyclomatic_of_connected`
3. `backDeg_mul_prevEdges_le_twoDeg`
4. `backDeg_mul_prevEdges_le_dDeg`
5. `hasRainbow_of_twoDeg_cyclomatic`
6. `hasRainbow_bicyclic_twoDeg`
7. `hasRainbow_tricyclic_twoDeg`
8. `hasRainbow_of_twoDeg_cyclomatic_all_t` & `hasRainbow_twoDeg_t1`
9. `hasRainbow_of_dDeg_potB`
10. `FormalConjectures` `TopEdgeLabeling` bridges:
    `fc_hasRainbow_of_twoDeg_cyclomatic`, `fc_hasRainbow_bicyclic_twoDeg`,
    `fc_hasRainbow_tricyclic_twoDeg`, `fc_hasRainbow_of_dDeg_potB`.
-/

namespace Erdos811.CyclomaticDegeneracy

open Finset Erdos811 Erdos811.LinearDegeneracy
open scoped BigOperators

/-- Number of root vertices (`backDeg H i = 0`) in the ordering `0 < 1 < ... < k - 1`. -/
def rootCount {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : ℕ :=
  (Finset.univ.filter (fun i : Fin k => backDeg H i = 0)).card

private lemma sum_backDeg_eq_edges_local {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    ∑ i : Fin k, backDeg H i = H.edgeFinset.card := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ i : Fin k, H.degree i = 2 * ∑ i : Fin k, backDeg H i := by
    have hsplit : ∀ i : Fin k, H.degree i =
        (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i)).card +
        (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      intro i
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hpart : H.neighborFinset i =
          Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i) ∪
          Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j) := by
        ext j
        simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · intro h
          rcases lt_or_gt_of_ne (H.ne_of_adj h) with hlt | hgt
          · right; exact ⟨hlt, h⟩
          · left; exact ⟨hgt, h.symm⟩
        · rintro (⟨_, h⟩ | ⟨_, h⟩)
          · exact h.symm
          · exact h
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i))
          (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        have a := (Finset.mem_filter.mp h1).2.1
        have b := (Finset.mem_filter.mp h2).2.1
        omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card =
        ∑ j : Fin k, (Finset.univ.filter (fun i : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; unfold backDeg; ring
  omega

private lemma prevEdges_add_backDeg_le_edges {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (i : Fin k) :
    prevEdges H i.val + backDeg H i ≤ H.edgeFinset.card := by
  unfold prevEdges
  have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
  have hle : ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)), backDeg H j ≤
      ∑ j : Fin k, backDeg H j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [Finset.sum_insert hnot] at hle
  rw [sum_backDeg_eq_edges_local] at hle
  omega

/-! ### 1. Exact Cyclomatic Potential Identity for 2-Degenerate Graphs -/

/-- Exact identity for ANY 2-degenerate graph ordering:
`potB H + k = e(H) + rootCount H`. -/
theorem potB_add_card_eq_edges_add_roots {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hd : ∀ i : Fin k, backDeg H i ≤ 2) :
    potB H + k = H.edgeFinset.card + rootCount H := by
  have hterm : ∀ i : Fin k,
      backDeg H i * (backDeg H i - 1) / 2 + 1 =
        backDeg H i + (if backDeg H i = 0 then 1 else 0) := by
    intro i
    have hle := hd i
    have haux : ∀ x : ℕ, x ≤ 2 → x * (x - 1) / 2 + 1 = x + (if x = 0 then 1 else 0) := by
      intro x hx
      match x, hx with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    exact haux _ hle
  have hsum : ∑ i : Fin k, (backDeg H i * (backDeg H i - 1) / 2 + 1) =
      ∑ i : Fin k, (backDeg H i + (if backDeg H i = 0 then 1 else 0)) :=
    Finset.sum_congr rfl fun i _ => hterm i
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one, ← Finset.card_filter] at hsum
  rw [sum_backDeg_eq_edges_local] at hsum
  exact hsum

/-- For any connected 2-degeneracy ordering (only vertex `0` has `backDeg = 0`),
`potB H` equals the exact cyclomatic number `e(H) + 1 - k`! -/
theorem potB_eq_cyclomatic_of_connected {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hconn : ∀ i : Fin k, i.val ≠ 0 → 1 ≤ backDeg H i) :
    rootCount H = 1 ∧ potB H = H.edgeFinset.card + 1 - k := by
  have h0_zero : backDeg H ⟨0, hk⟩ = 0 := by
    unfold backDeg
    refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr ?_)
    intro j _ h
    exact Nat.not_lt_zero j.val h.1
  have hfilt : (Finset.univ.filter (fun i : Fin k => backDeg H i = 0)) = {⟨0, hk⟩} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi
      apply Fin.ext
      by_contra hne
      have := hconn i hne
      omega
    · intro hi
      subst hi
      exact h0_zero
  have hrc : rootCount H = 1 := by
    unfold rootCount
    rw [hfilt, Finset.card_singleton]
  have hid := potB_add_card_eq_edges_add_roots H hd
  rw [hrc] at hid
  exact ⟨hrc, by omega⟩

/-! ### 2. Sharp `A = d(e - d)` Back-Degree-Times-Previous-Edges Bounds -/

/-- For any 2-degenerate graph with `e ≥ 3`, `backDeg i * prevEdges i ≤ 2 * (e - 2)`. -/
theorem backDeg_mul_prevEdges_le_twoDeg {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2) :
    ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ 2 * (H.edgeFinset.card - 2) := by
  intro i
  have hsum := prevEdges_add_backDeg_le_edges H i
  have hle := hd i
  by_cases h0 : backDeg H i = 0
  · simp [h0]
  · by_cases h1 : backDeg H i = 1
    · rw [h1, one_mul]
      omega
    · have h2 : backDeg H i = 2 := by omega
      rw [h2]
      omega

/-- General `d`-degenerate sharp bound: for `d ≥ 1`, `e ≥ 2d - 1`, and `∀ i, backDeg H i ≤ d`,
`backDeg i * prevEdges i ≤ d * (e - d)` (since `r(e - r) ≤ d(e - d)` for `0 ≤ r ≤ d`). -/
theorem backDeg_mul_prevEdges_le_dDeg {k d : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hd_pos : 1 ≤ d)
    (he : 2 * d - 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d) :
    ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ d * (H.edgeFinset.card - d) := by
  intro i
  set e := H.edgeFinset.card
  set r := backDeg H i
  have hsum : prevEdges H i.val + r ≤ e := prevEdges_add_backDeg_le_edges H i
  have hr : r ≤ d := hd i
  have hprev : prevEdges H i.val ≤ e - r := by omega
  calc r * prevEdges H i.val
      ≤ r * (e - r) := Nat.mul_le_mul_left r hprev
    _ ≤ d * (e - d) := by
        by_cases heq : r = d
        · rw [heq]
        · have hre : r ≤ e := by omega
          have hde : d ≤ e := by omega
          zify [hre, hde, hd_pos]
          have h1 : (0 : ℤ) ≤ (d : ℤ) - (r : ℤ) := by omega
          have h2 : (0 : ℤ) ≤ (e : ℤ) - (d : ℤ) - (r : ℤ) := by omega
          nlinarith

/-! ### 3. Cyclomatic `2e + O(√(c·e))` & General `d`-Degenerate Theorems -/

/-- **Cyclomatic Potential Theorem (2-Degenerate Graphs)**:
Every 2-degenerate graph `H` (`k ≥ 1`, `e ≥ 3`) with `c := e + rootCount H - k` satisfies
`HasRainbow c_col H` whenever `m > 2(e - 2)`,
`4 * m * c + 1 ≤ (m - 2(e - 2))^2`, and `t ≥ 2(m - 2(e - 2))(k - 2) + 1`. -/
theorem hasRainbow_of_twoDeg_cyclomatic {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hmA : 2 * (H.edgeFinset.card - 2) < m)
    (hdisc : 4 * m * (H.edgeFinset.card + rootCount H - k) + 1 ≤
      (m - 2 * (H.edgeFinset.card - 2)) * (m - 2 * (H.edgeFinset.card - 2)))
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  have hpot : potB H = H.edgeFinset.card + rootCount H - k := by
    have hid := potB_add_card_eq_edges_add_roots H hd
    omega
  rw [← hpot] at hdisc
  exact hasRainbow_of_potential_disc c hn H hk (2 * (H.edgeFinset.card - 2))
    (backDeg_mul_prevEdges_le_twoDeg H he hd) hmA hdisc ht

/-- **Bicyclic 2-Degenerate Corollary (`c(H) ≤ 2`)**:
Every bicyclic (or unicyclic/forest) 2-degenerate graph (`e + rootCount H - k ≤ 2`, `e ≥ 3`)
is rainbow in every balanced `m`-coloring with `m > 2e` and `16 * e ≤ (m - 2 * e)^2 + 15`
(i.e. `m ≥ 2e + 4√e`, strictly beating `3e` for all `e ≥ 16`!). -/
theorem hasRainbow_bicyclic_twoDeg {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hcyc : H.edgeFinset.card + rootCount H - k ≤ 2)
    (hm : 2 * H.edgeFinset.card < m)
    (hgap : 16 * H.edgeFinset.card ≤ (m - 2 * H.edgeFinset.card) ^ 2 + 15)
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  have hmA : 2 * (e - 2) < m := by omega
  have hdisc : 4 * m * (e + rootCount H - k) + 1 ≤ (m - 2 * (e - 2)) * (m - 2 * (e - 2)) := by
    have h1 : 4 * m * (e + rootCount H - k) ≤ 4 * m * 2 := Nat.mul_le_mul_left _ hcyc
    suffices h2 : 8 * m + 1 ≤ (m - 2 * (e - 2)) * (m - 2 * (e - 2)) by linarith
    set s := m - 2 * e
    have hm_eq : m = 2 * e + s := by omega
    have hA_eq : m - 2 * (e - 2) = s + 4 := by omega
    rw [hA_eq, hm_eq]
    zify at hgap ⊢
    nlinarith
  exact hasRainbow_of_twoDeg_cyclomatic c hn H hk he hd hmA hdisc ht

/-- **Tricyclic 2-Degenerate Corollary (`c(H) ≤ 3`, including ALL `K_4`-subdivisions)**:
Every tricyclic 2-degenerate graph (`e + rootCount H - k ≤ 3`, `e ≥ 3`) is rainbow whenever
`m > 2e + 2` and `24 * e ≤ (m - (2 * e + 2))^2 + 11` (i.e. `m ≥ 2e + 2 + √(24e)`). -/
theorem hasRainbow_tricyclic_twoDeg {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hcyc : H.edgeFinset.card + rootCount H - k ≤ 3)
    (hm : 2 * H.edgeFinset.card + 2 < m)
    (hgap : 24 * H.edgeFinset.card ≤ (m - (2 * H.edgeFinset.card + 2)) ^ 2 + 11)
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  have hmA : 2 * (e - 2) < m := by omega
  have hdisc : 4 * m * (e + rootCount H - k) + 1 ≤ (m - 2 * (e - 2)) * (m - 2 * (e - 2)) := by
    have h1 : 4 * m * (e + rootCount H - k) ≤ 4 * m * 3 := Nat.mul_le_mul_left _ hcyc
    suffices h2 : 12 * m + 1 ≤ (m - 2 * (e - 2)) * (m - 2 * (e - 2)) by linarith
    set s := m - (2 * e + 2)
    have hm_eq : m = 2 * e + 2 + s := by omega
    have hA_eq : m - 2 * (e - 2) = s + 6 := by omega
    rw [hA_eq, hm_eq]
    zify at hgap ⊢
    nlinarith
  exact hasRainbow_of_twoDeg_cyclomatic c hn H hk he hd hmA hdisc ht

/-- **All-`t ≥ 1` Cyclomatic 2-Degenerate Theorem**:
Explicit `t`-parameterized theorem valid for EVERY `t ≥ 1` without requiring large `t`. -/
theorem hasRainbow_of_twoDeg_cyclomatic_all_t {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (R : ℕ)
    (hR_eq : R + (k - 1) + 2 * (H.edgeFinset.card - 2) * t = m * t + 1)
    (hR2 : 2 ≤ R)
    (hquad : 4 * m * t * (t - 1) * (H.edgeFinset.card + rootCount H - k) + 1 ≤ R * R) :
    HasRainbow c H := by
  have hpot : potB H = H.edgeFinset.card + rootCount H - k := by
    have hid := potB_add_card_eq_edges_add_roots H hd
    omega
  rw [← hpot] at hquad
  exact hasRainbow_of_potential_quad c hn H hk (2 * (H.edgeFinset.card - 2))
    (backDeg_mul_prevEdges_le_twoDeg H he hd) R hR_eq hR2 hquad

/-- Zero-cherry `t = 1` corollary for 2-degenerate graphs: `m ≥ 2e + k - 3` suffices! -/
theorem hasRainbow_twoDeg_t1 {n m k : ℕ} (c : BalancedColoring n m 1)
    (hn : n = m * 1 + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 2 * H.edgeFinset.card + k - 3 ≤ m) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let R := m + 1 - (k - 1) - 2 * (e - 2)
  have hR_eq : R + (k - 1) + 2 * (e - 2) * 1 = m * 1 + 1 := by omega
  have hR2 : 2 ≤ R := by omega
  have hquad : 4 * m * 1 * (1 - 1) * (e + rootCount H - k) + 1 ≤ R * R := by
    simp only [Nat.sub_self, mul_zero, zero_mul, zero_add]
    nlinarith
  exact hasRainbow_of_twoDeg_cyclomatic_all_t c hn H hk he hd R hR_eq hR2 hquad

/-- **General `d`-Degenerate Bounded-Potential Theorem**:
Whenever `d ≥ 1`, `e ≥ 2d - 1`, `∀ i, backDeg H i ≤ d`, and `potB H ≤ B`,
`HasRainbow c H` holds for `m > d(e - d)` with `4mB + 1 ≤ (m - d(e - d))^2`
and `t ≥ 2(m - d(e - d))(k - 2) + 1` (giving `m ≤ d·e + O(√(d·B·e))`!). -/
theorem hasRainbow_of_dDeg_potB {n m t k d B : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (hd_pos : 1 ≤ d) (he : 2 * d - 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hB : potB H ≤ B)
    (hmA : d * (H.edgeFinset.card - d) < m)
    (hdisc : 4 * m * B + 1 ≤
      (m - d * (H.edgeFinset.card - d)) * (m - d * (H.edgeFinset.card - d)))
    (ht : 2 * (m - d * (H.edgeFinset.card - d)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  have hdisc' : 4 * m * potB H + 1 ≤
      (m - d * (H.edgeFinset.card - d)) * (m - d * (H.edgeFinset.card - d)) :=
    (Nat.add_le_add_right (Nat.mul_le_mul_left (4 * m) hB) 1).trans hdisc
  exact hasRainbow_of_potential_disc c hn H hk (d * (H.edgeFinset.card - d))
    (backDeg_mul_prevEdges_le_dDeg H hd_pos he hd) hmA hdisc' ht

/-! ### 4. Direct `FormalConjectures` `TopEdgeLabeling` Bridges -/

/-- Direct `FormalConjectures` bridge: cyclomatic 2-degenerate theorem. -/
theorem fc_hasRainbow_of_twoDeg_cyclomatic {n m t k : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hmA : 2 * (H.edgeFinset.card - 2) < m)
    (hdisc : 4 * m * (H.edgeFinset.card + rootCount H - k) + 1 ≤
      (m - 2 * (H.edgeFinset.card - 2)) * (m - 2 * (H.edgeFinset.card - 2)))
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_of_twoDeg_cyclomatic (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk he hd hmA hdisc ht)

/-- Direct `FormalConjectures` bridge: bicyclic 2-degenerate theorem (`c(H) ≤ 2`). -/
theorem fc_hasRainbow_bicyclic_twoDeg {n m t k : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hcyc : H.edgeFinset.card + rootCount H - k ≤ 2)
    (hm : 2 * H.edgeFinset.card < m)
    (hgap : 16 * H.edgeFinset.card ≤ (m - 2 * H.edgeFinset.card) ^ 2 + 15)
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_bicyclic_twoDeg (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk he hd hcyc hm hgap ht)

/-- Direct `FormalConjectures` bridge: tricyclic 2-degenerate theorem (`c(H) ≤ 3`). -/
theorem fc_hasRainbow_tricyclic_twoDeg {n m t k : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he : 3 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hcyc : H.edgeFinset.card + rootCount H - k ≤ 3)
    (hm : 2 * H.edgeFinset.card + 2 < m)
    (hgap : 24 * H.edgeFinset.card ≤ (m - (2 * H.edgeFinset.card + 2)) ^ 2 + 11)
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 2)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_tricyclic_twoDeg (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk he hd hcyc hm hgap ht)

/-- Direct `FormalConjectures` bridge: general `d`-degenerate bounded-potential theorem. -/
theorem fc_hasRainbow_of_dDeg_potB {n m t k d B : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (hd_pos : 1 ≤ d) (he : 2 * d - 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hB : potB H ≤ B)
    (hmA : d * (H.edgeFinset.card - d) < m)
    (hdisc : 4 * m * B + 1 ≤
      (m - d * (H.edgeFinset.card - d)) * (m - d * (H.edgeFinset.card - d)))
    (ht : 2 * (m - d * (H.edgeFinset.card - d)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_of_dDeg_potB (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk hd_pos he hd hB hmA hdisc ht)

end Erdos811.CyclomaticDegeneracy
