import Erdos811.AbelPotential

/-!
# Consumption-Subtracted Unused-Color Potential Law

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

Eliminates double-charging consumed cherries via a 3-line pure-rational convexity
identity combined with unused-color cherry restriction (`Ū_i = [m] \ U_i`).
Strengthens `Erdos811.AbelPotential` across ALL degeneracy classes for **ALL `t ≥ 1`**, `k ≤ e`:

- General `d ≥ 2`:  `m ≥ 1.78 d e` (vs `2.7275 d e`, `-34.7%`)
- `d ≤ 2`:          `m ≥ 3 e` (vs `3.8052 e`, `-21.2%`; and `m ≥ 2.80 e` for `t ≥ 10`)
- `d ≤ 3`:          `m ≥ 4.50 e` (vs `6.4650 e`, `-30.4%`)
- `d ≤ 4`:          `m ≥ 6.25 e` (vs `9.1852 e`, `-32.0%`)
- `d ≤ 5` (planar): `m ≥ 8 e` (vs `11.9085 e`, `-32.8%`, `41.3×` vs v2.0 `330 e`)
-/

namespace Erdos811.ConsumptionSubtractedAbel

open Finset Erdos811 Erdos811.LinearDegeneracy Erdos811.AbelPotential
open scoped BigOperators

/-! ### 1. Unused-Color Cherry Count & Exact Identity -/

/-- Number of common neighbors `w ∉ {u, v}` where `c(u, w) = c(v, w) ∈ S`. -/
def sameUnused {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin m))
    (u v : Fin n) : ℕ :=
  (Finset.univ.filter fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ S).card

lemma sameUnused_mono {n m t : ℕ} (c : BalancedColoring n m t) {S₁ S₂ : Finset (Fin m)}
    (hsub : S₁ ⊆ S₂) (u v : Fin n) :
    sameUnused c S₁ u v ≤ sameUnused c S₂ u v :=
  Finset.card_le_card fun w hw => by
    rcases mem_filter.mp hw with ⟨hu, h1, h2, h3, h4⟩
    exact mem_filter.mpr ⟨hu, h1, h2, h3, hsub h4⟩

lemma sameUnused_symm {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin m))
    (u v : Fin n) :
    sameUnused c S u v = sameUnused c S v u := by
  unfold sameUnused
  congr 1; ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, h3 ▸ h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h3.symm, h3 ▸ h4⟩

/-- Exact unused-color cherry identity: `∑_{x ≠ u} sameUnused c S u x = |S| * t * (t - 1)`. -/
theorem sum_sameUnused_ne_eq {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin m))
    (u : Fin n) :
    ∑ x ∈ Finset.univ.erase u, sameUnused c S u x = S.card * t * (t - 1) := by
  classical
  have hswap : ∑ x ∈ Finset.univ.erase u, sameUnused c S u x =
      ∑ w ∈ Finset.univ.erase u,
        if c.color u w ∈ S then
          ((Finset.univ.erase u).filter fun x : Fin n => x ≠ w ∧ c.color w x = c.color u w).card
        else 0 := by
    simp only [sameUnused, Finset.card_filter]
    rw [Finset.sum_comm]
    have hwu_drop : ∑ w : Fin n, ∑ x ∈ Finset.univ.erase u,
          (if w ≠ u ∧ w ≠ x ∧ c.color u w = c.color x w ∧ c.color u w ∈ S then 1 else 0) =
        ∑ w ∈ Finset.univ.erase u, ∑ x ∈ Finset.univ.erase u,
          (if w ≠ u ∧ w ≠ x ∧ c.color u w = c.color x w ∧ c.color u w ∈ S then 1 else 0) := by
      symm
      exact Finset.sum_subset (Finset.erase_subset u Finset.univ) fun w _ hw =>
        by
          have hwu : w = u := by simpa using hw
          subst hwu; simp
    rw [hwu_drop]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := (mem_erase.mp hw).1
    by_cases hmem : c.color u w ∈ S
    · rw [if_pos hmem]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hiff : (w ≠ u ∧ w ≠ x ∧ c.color u w = c.color x w ∧ c.color u w ∈ S) ↔
          (x ≠ w ∧ c.color w x = c.color u w) := by
        constructor
        · rintro ⟨_, hwx, hcol, _⟩; exact ⟨hwx.symm, (c.symm w x).trans hcol.symm⟩
        · rintro ⟨hxw, hcol⟩; exact ⟨hwu, hxw.symm, hcol.symm.trans (c.symm w x), hmem⟩
      exact if_congr hiff rfl rfl
    · rw [if_neg hmem]
      exact Finset.sum_eq_zero fun x _ => if_neg (fun h => hmem h.2.2.2)
  rw [hswap]
  have hterm : ∀ w ∈ Finset.univ.erase u,
      ((Finset.univ.erase u).filter fun x : Fin n => x ≠ w ∧ c.color w x = c.color u w).card = t - 1 := by
    intro w hw
    have hwu : w ≠ u := (mem_erase.mp hw).1
    have hset : ((Finset.univ.erase u).filter fun x : Fin n => x ≠ w ∧ c.color w x = c.color u w) =
        (c.colorNeighbors w (c.color u w)).erase u := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true, BalancedColoring.mem_colorNeighbors]
    have hu_mem : u ∈ c.colorNeighbors w (c.color u w) :=
      (BalancedColoring.mem_colorNeighbors (c := c) (u := w) (v := u) (col := c.color u w)).mpr
        ⟨hwu.symm, c.symm w u⟩
    rw [hset, Finset.card_erase_of_mem hu_mem, c.card_colorNeighbors]
  have hsum_eq : ∑ w ∈ Finset.univ.erase u,
        (if c.color u w ∈ S then
          ((Finset.univ.erase u).filter fun x : Fin n => x ≠ w ∧ c.color w x = c.color u w).card
        else 0) =
      ((Finset.univ.erase u).filter fun w : Fin n => c.color u w ∈ S).card * (t - 1) := by
    calc _ = ∑ w ∈ Finset.univ.erase u, (if c.color u w ∈ S then t - 1 else 0) :=
          Finset.sum_congr rfl fun w hw => by split_ifs <;> [exact hterm w hw; rfl]
      _ = ∑ _w ∈ (Finset.univ.erase u).filter fun w : Fin n => c.color u w ∈ S, (t - 1) := by
          rw [Finset.sum_filter]
      _ = _ := by simp
  rw [hsum_eq]
  have hcardS : ((Finset.univ.erase u).filter fun w : Fin n => c.color u w ∈ S).card = S.card * t := by
    have hbi : ((Finset.univ.erase u).filter fun w : Fin n => c.color u w ∈ S) =
        S.biUnion (fun col => c.colorNeighbors u col) := by
      ext w
      simp only [mem_filter, mem_erase, mem_univ, and_true, mem_biUnion, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, hmem⟩; exact ⟨c.color u w, hmem, hwu, rfl⟩
      · rintro ⟨col, hmem, huw, hcol⟩; exact ⟨huw, hcol ▸ hmem⟩
    rw [hbi, Finset.card_biUnion]
    · simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
    · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2
      have e1 := ((BalancedColoring.mem_colorNeighbors (c := c) (u := u) (v := w) (col := c1)).mp h1).2
      have e2 := ((BalancedColoring.mem_colorNeighbors (c := c) (u := u) (v := w) (col := c2)).mp h2).2
      exact hne (e1.symm.trans e2)
  rw [hcardS]

/-! ### 2. Pure-Rational 3-Line Convexity Identity -/

/-- Whenever `0 ≤ y ≤ P < S` and `0 ≤ A ≤ S * (S - P)`, subtracting consumed potential `y`
strictly beats leaving it in: `(P - y) + A / (S - y) ≤ P + A / S`. -/
theorem convexity_consumption_step {P S A y : ℚ}
    (hy_nn : 0 ≤ y) (hyP : y ≤ P) (hPS : P < S) (hA_le : A ≤ S * (S - P)) :
    (P - y) + A / (S - y) ≤ P + A / S := by
  have hS_pos : 0 < S := by linarith
  have hSy_pos : 0 < S - y := by linarith
  have hA_le' : A ≤ S * (S - y) := hA_le.trans (mul_le_mul_of_nonneg_left (by linarith) hS_pos.le)
  have hnum : y * (A - S * (S - y)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hy_nn (by linarith)
  have hident : ((P - y) + A / (S - y)) - (P + A / S) = y * (A - S * (S - y)) / (S * (S - y)) := by
    field_simp [hS_pos.ne', hSy_pos.ne']; ring
  have hle : y * (A - S * (S - y)) / (S * (S - y)) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hnum (mul_pos hS_pos hSy_pos).le
  linarith

/-! ### 3. Graph Weight Helpers (`futureWeight`, `W_single_le`, `abel_W_weighted_le`) -/

private lemma sum_backDeg_eq_edges' {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    ∑ i : Fin k, backDeg H i = H.edgeFinset.card := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ i : Fin k, H.degree i = 2 * ∑ i : Fin k, backDeg H i := by
    have hsplit : ∀ i : Fin k, H.degree i =
        (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i)).card +
        (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      intro i; rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hpart : H.neighborFinset i =
          Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i) ∪
          Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j) := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun h => (lt_or_gt_of_ne (H.ne_of_adj h)).elim (fun hlt => Or.inr ⟨hlt, h⟩) (fun hgt => Or.inl ⟨hgt, h.symm⟩),
          fun h => h.elim (fun ⟨_, ha⟩ => ha.symm) (fun ⟨_, ha⟩ => ha)⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i))
          (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card =
        ∑ j : Fin k, (Finset.univ.filter (fun i : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; unfold backDeg; ring
  omega

private lemma prevEdges_mono' {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    Monotone (prevEdges H) := by
  intro a b hab; unfold prevEdges
  exact Finset.sum_le_sum_of_subset fun j hj =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hab⟩

private lemma prevEdges_succ' {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (j : Fin k) : prevEdges H (j.val + 1) = prevEdges H j.val + backDeg H j := by
  unfold prevEdges
  have hnot : j ∉ Finset.univ.filter (fun x : Fin k => x.val < j.val) := by simp
  have heq : Finset.univ.filter (fun x : Fin k => x.val < j.val + 1) =
      insert j (Finset.univ.filter (fun x : Fin k => x.val < j.val)) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [heq, Finset.sum_insert hnot, add_comm]

private lemma prevEdges_le_edges' {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (i : ℕ) :
    prevEdges H i ≤ H.edgeFinset.card := by
  rw [← sum_backDeg_eq_edges' H]; unfold prevEdges
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

private lemma tail_backDeg_eq {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (i : ℕ) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val), backDeg H l =
    H.edgeFinset.card - prevEdges H i := by
  have htot := sum_backDeg_eq_edges' H
  have hpart : (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), backDeg H l) +
      (∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val), backDeg H l) =
      ∑ l : Fin k, backDeg H l := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
    congr 1; ext l; simp only [mem_union, mem_filter, mem_univ, true_and]
    exact iff_of_true (lt_or_ge l.val i) trivial
  change prevEdges H i + _ = _ at hpart
  omega

/-- Number of future common neighbors `l ≥ i` of `a` and `b`. -/
def futureWt {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (i : ℕ) (a b : Fin k) : ℕ :=
  (Finset.univ.filter fun l : Fin k => i ≤ l.val ∧ H.Adj a l ∧ H.Adj b l).card

/-- Total newly created future-pair weight when placing vertex `j`:
`∑_{a < j} futureWt (j + 1) a j = ∑_{l > j, jl ∈ E} |{a < j : al ∈ E}|`. -/
def birthWt {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (j : Fin k) : ℕ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < j.val), futureWt H (j.val + 1) a j

lemma birthWt_eq_sum_future {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (j : Fin k) :
    birthWt H j = ∑ l ∈ Finset.univ.filter (fun l : Fin k => j.val < l.val ∧ H.Adj j l),
      (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card := by
  unfold birthWt futureWt
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : j.val < l.val ∧ H.Adj j l
  · rw [if_pos hl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < j.val
    · have hlt_jl : j < l := hl.1
      by_cases hadj : H.Adj a l <;> simp [ha, hlt_jl, hadj, hl.2]
    · simp [ha]
  · rw [if_neg hl]
    exact Finset.sum_eq_zero fun a _ => by
      by_cases h1 : j < l <;> by_cases h2 : H.Adj a l <;> by_cases h3 : H.Adj j l
      · exact absurd ⟨h1, h3⟩ hl
      all_goals simp [h1, h2, h3]

lemma prevEdges_lt_of_active {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {i : Fin k} (hact : backDeg H i ≠ 0 ∨ birthWt H i ≠ 0) :
    prevEdges H i.val < H.edgeFinset.card := by
  have htail := tail_backDeg_eq H i.val
  have hpos : 0 < ∑ l ∈ Finset.univ.filter (fun l : Fin k => i.val ≤ l.val), backDeg H l := by
    rcases hact with hb | hw
    · refine lt_of_lt_of_le (Nat.pos_of_ne_zero hb) ?_
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ _, le_rfl⟩)
    · rw [birthWt_eq_sum_future] at hw
      have hne : (Finset.univ.filter fun l : Fin k => i.val < l.val ∧ H.Adj i l).Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he
        exact hw (by rw [he]; simp)
      rcases hne with ⟨l, hl⟩
      rcases (mem_filter.mp hl).2 with ⟨hlt, hadj⟩
      have hdl : 0 < backDeg H l := Finset.card_pos.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, hlt, hadj⟩⟩
      exact lt_of_lt_of_le hdl (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (mem_filter.mpr ⟨mem_univ _, hlt.le⟩))
  omega

/-- **Single-Step Birth Weight Bound:** `d * birthWt H j ≤ (d - 1) * (e - prevEdges H j)`. -/
theorem birthWt_single_le {k d : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hd : ∀ l : Fin k, backDeg H l ≤ d) (j : Fin k) :
    d * birthWt H j ≤ (d - 1) * (H.edgeFinset.card - prevEdges H j.val) := by
  rw [birthWt_eq_sum_future, Finset.mul_sum, ← tail_backDeg_eq H j.val, Finset.mul_sum]
  have hsub : Finset.univ.filter (fun l : Fin k => j.val < l.val ∧ H.Adj j l) ⊆
      Finset.univ.filter (fun l : Fin k => j.val ≤ l.val) := fun l hl =>
    mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hl).2.1.le⟩
  refine (Finset.sum_le_sum fun l hl => ?_).trans (Finset.sum_le_sum_of_subset hsub)
  rcases (mem_filter.mp hl).2 with ⟨hlt, hadj⟩
  let r_l := (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card
  have hr_succ : r_l + 1 ≤ backDeg H l := by
    have hnot : j ∉ Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ H.Adj a l) := by simp
    have hinc : insert j (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l) ⊆
        Finset.univ.filter (fun a : Fin k => a.val < l.val ∧ H.Adj a l) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · exact mem_filter.mpr ⟨mem_univ _, hlt, hadj⟩
      · rcases (mem_filter.mp ha').2 with ⟨h1, h2⟩
        exact mem_filter.mpr ⟨mem_univ _, lt_trans h1 hlt, h2⟩
    have hc := Finset.card_le_card hinc
    rwa [Finset.card_insert_of_notMem hnot] at hc
  have hdl : backDeg H l ≤ d := hd l
  have hstep : d * r_l ≤ (d - 1) * backDeg H l := by
    have h1 : d * r_l ≤ (d - 1) * (r_l + 1) := by
      have : r_l + 1 ≤ d := hr_succ.trans hdl
      cases d with
      | zero => omega
      | succ d' => simp only [Nat.add_sub_cancel]; nlinarith
    exact h1.trans (Nat.mul_le_mul_left _ hr_succ)
  exact hstep

/-- **Abel Summation Bound for Exact Birth Weights:**
`2 * ∑_{j < i} birthWt H j * g j ≤ (d - 1) * (∑_{l < i} backDeg H l * g l + (e - prevEdges H i) * g (i - 1))`. -/
theorem abel_birthWt_weighted_le {k d : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hd : ∀ l : Fin k, backDeg H l ≤ d) (g : ℕ → ℚ) (hg_nn : ∀ x, 0 ≤ g x) (hg_mono : Monotone g)
    {i : ℕ} (hi : 1 ≤ i) :
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (birthWt H j : ℚ) * g j.val ≤
    (d - 1 : ℚ) * (((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) * g (i - 1) +
      ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), (backDeg H l : ℚ) * g l.val) := by
  classical
  have hswap : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (birthWt H j : ℚ) * g j.val =
      ∑ l : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i ∧ j.val < l.val ∧ H.Adj j l),
        ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val := by
    have h1 : ∀ j : Fin k, (birthWt H j : ℚ) * g j.val =
        ∑ l : Fin k, if j.val < l.val ∧ H.Adj j l then
          ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val
        else 0 := by
      intro j
      rw [birthWt_eq_sum_future]; push_cast; rw [Finset.sum_mul, Finset.sum_filter]
    rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> first | rfl | omega | tauto
  rw [hswap]
  have hper_l : ∀ l : Fin k,
      2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i ∧ j.val < l.val ∧ H.Adj j l),
        ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val ≤
      (d - 1 : ℚ) * (backDeg H l : ℚ) * (if l.val < i then g l.val else g (i - 1)) := by
    intro l
    let Bl := Finset.univ.filter fun j : Fin k => j.val < l.val ∧ H.Adj j l
    let S := Finset.univ.filter fun j : Fin k => j.val < i ∧ j.val < l.val ∧ H.Adj j l
    have hS_sub : S ⊆ Bl := fun j hj => by
      rcases (mem_filter.mp hj).2 with ⟨_, h1, h2⟩; exact mem_filter.mpr ⟨mem_univ _, h1, h2⟩
    have hS_g : ∀ j ∈ S, g j.val ≤ (if l.val < i then g l.val else g (i - 1)) := by
      intro j hj
      rcases (mem_filter.mp hj).2 with ⟨hji, hjl, _⟩
      split_ifs with hli
      · exact hg_mono hjl.le
      · exact hg_mono (by omega)
    have hsum_card : 2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card ≤
        backDeg H l * (backDeg H l - 1) := by
      have hcard_eq : ∑ j ∈ Bl, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card * 2 =
          Bl.card * (Bl.card - 1) := by
        -- Count ordered pairs (a, b) ∈ Bl × Bl with a ≠ b, split by a < b and b < a
        have hpair : ∑ j ∈ Bl, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card =
            (Bl.offDiag.filter fun p => p.1.val < p.2.val).card := by
          have hbi : (Bl.offDiag.filter fun p => p.1.val < p.2.val) =
              Bl.biUnion fun j => (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).image (·, j) := by
            ext ⟨a, b⟩
            simp only [mem_filter, mem_offDiag, mem_biUnion, mem_image, Prod.mk.injEq, Bl, mem_univ, true_and]
            constructor
            · rintro ⟨⟨⟨ha1, ha2⟩, ⟨hb1, hb2⟩, _⟩, hab⟩
              exact ⟨b, ⟨hb1, hb2⟩, a, ⟨hab, ha2⟩, rfl, rfl⟩
            · rintro ⟨j, ⟨hj1, hj2⟩, a', ⟨ha'1, ha'2⟩, rfl, rfl⟩
              exact ⟨⟨⟨lt_trans ha'1 hj1, ha'2⟩, ⟨hj1, hj2⟩, fun h => by have := congrArg Fin.val h; omega⟩, ha'1⟩
          rw [hbi, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun j _ =>
              (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)).symm
          · intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro ⟨x, y⟩ h1 h2
            rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
            exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
        have hsplit : (Bl.offDiag.filter fun p => p.1.val < p.2.val).card * 2 = Bl.offDiag.card := by
          let L := Bl.offDiag.filter fun p => p.1.val < p.2.val
          have hdisj : Disjoint L (L.image Prod.swap) := by
            rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
            rcases mem_image.mp h2 with ⟨⟨c, d⟩, hcd, heq⟩
            simp only [Prod.swap, Prod.mk.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            have hcd' : c.val < d.val := (mem_filter.mp hcd).2
            have h1' : d.val < c.val := (mem_filter.mp h1).2
            omega
          have hun : L ∪ L.image Prod.swap = Bl.offDiag := by
            ext ⟨a, b⟩
            simp only [mem_union, mem_image, Prod.swap, Prod.mk.injEq, L, mem_filter, mem_offDiag]
            constructor
            · rintro (⟨h, _⟩ | ⟨⟨c, d⟩, ⟨⟨hc, hd, hne⟩, _⟩, rfl, rfl⟩)
              · exact h
              · exact ⟨hd, hc, hne.symm⟩
            · rintro ⟨ha, hb, hne⟩
              rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
              · left; exact ⟨⟨ha, hb, hne⟩, h⟩
              · right; exact ⟨(b, a), ⟨⟨hb, ha, hne.symm⟩, h⟩, rfl, rfl⟩
          have hc := congrArg Finset.card hun
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Prod.swap_injective] at hc
          change L.card * 2 = Bl.offDiag.card; omega
        rw [← Finset.sum_mul, hpair, hsplit, Finset.offDiag_card]
        cases Bl.card with
        | zero => simp
        | succ c => simp [Nat.add_mul, Nat.mul_add]
      have hsub_sum := Finset.sum_le_sum_of_subset (f := fun j : Fin k =>
        (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card) hS_sub
      change 2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card ≤
        Bl.card * (Bl.card - 1)
      calc 2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card
          ≤ 2 * ∑ j ∈ Bl, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card :=
            Nat.mul_le_mul_left 2 hsub_sum
        _ = (∑ j ∈ Bl, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card) * 2 := Nat.mul_comm _ _
        _ = Bl.card * (Bl.card - 1) := by rwa [Finset.sum_mul]
    have hbd_nat : 2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card ≤
        (d - 1) * backDeg H l :=
      hsum_card.trans ((Nat.mul_le_mul_left _ (by have := hd l; omega : backDeg H l - 1 ≤ d - 1)).trans_eq (mul_comm _ _))
    have hbd_q : 2 * ∑ j ∈ S, ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) ≤
        (d - 1 : ℚ) * (backDeg H l : ℚ) := by
      by_cases hd0 : d = 0
      · have h0 : backDeg H l = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hd l)
        have hS0 : S = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
          have := Finset.card_pos.mpr ⟨j, hS_sub hj⟩; change 0 < backDeg H l at this; omega
        simp [hd0, h0, hS0]
      · have hz : ((2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℕ) : ℤ) ≤
            ((d - 1 : ℕ) : ℤ) * (backDeg H l : ℤ) := by exact_mod_cast hbd_nat
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hz
        have hq : (((2 * ∑ j ∈ S, (Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℕ) : ℤ) : ℚ) ≤
            (((d : ℤ) - 1) * (backDeg H l : ℤ) : ℚ) := by exact_mod_cast hz
        push_cast at hq; exact hq
    let G := if l.val < i then g l.val else g (i - 1)
    have hG_nn : 0 ≤ G := by dsimp [G]; split_ifs <;> exact hg_nn _
    calc 2 * ∑ j ∈ S, ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val
        ≤ 2 * ∑ j ∈ S, ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * G :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
            mul_le_mul_of_nonneg_left (hS_g j hj) (Nat.cast_nonneg _)) (by norm_num)
      _ = (2 * ∑ j ∈ S, ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ)) * G := by
          rw [← Finset.sum_mul]; ring
      _ ≤ ((d - 1 : ℚ) * (backDeg H l : ℚ)) * G :=
          mul_le_mul_of_nonneg_right hbd_q hG_nn
  calc 2 * ∑ l : Fin k, ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i ∧ j.val < l.val ∧ H.Adj j l),
        ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val
      = ∑ l : Fin k, 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i ∧ j.val < l.val ∧ H.Adj j l),
        ((Finset.univ.filter fun a : Fin k => a.val < j.val ∧ H.Adj a l).card : ℚ) * g j.val := by
        rw [Finset.mul_sum]
    _ ≤ ∑ l : Fin k, (d - 1 : ℚ) * (backDeg H l : ℚ) * (if l.val < i then g l.val else g (i - 1)) :=
        Finset.sum_le_sum fun l _ => hper_l l
    _ = (d - 1 : ℚ) * ∑ l : Fin k, (backDeg H l : ℚ) * (if l.val < i then g l.val else g (i - 1)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ = (d - 1 : ℚ) * (((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) * g (i - 1) +
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), (backDeg H l : ℚ) * g l.val) := by
        congr 1
        have hpart : ∀ l : Fin k, (backDeg H l : ℚ) * (if l.val < i then g l.val else g (i - 1)) =
            (if l.val < i then (backDeg H l : ℚ) * g l.val else 0) +
            (if i ≤ l.val then (backDeg H l : ℚ) * g (i - 1) else 0) := by
          intro l; by_cases h : l.val < i
          · simp [h, not_le.mpr h]
          · simp [h, not_lt.mp h]
        simp_rw [hpart, Finset.sum_add_distrib, ← Finset.sum_filter]
        rw [add_comm, ← Finset.sum_mul]
        congr 2
        have ht := tail_backDeg_eq H i
        exact_mod_cast (by rw [ht] : ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val), backDeg H l = H.edgeFinset.card - prevEdges H i)

/-! ### 4. Core Consumption-Subtracted Unused-Color Potential Embedding Theorem -/

private lemma futureWt_split {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {i : ℕ} (hi : i < k) (a b : Fin k) :
    futureWt H i a b = (if H.Adj a ⟨i, hi⟩ ∧ H.Adj b ⟨i, hi⟩ then 1 else 0) + futureWt H (i + 1) a b := by
  let vi : Fin k := ⟨i, hi⟩
  unfold futureWt
  by_cases h : H.Adj a vi ∧ H.Adj b vi
  · rw [if_pos h]
    have hnot : vi ∉ Finset.univ.filter (fun l : Fin k => i + 1 ≤ l.val ∧ H.Adj a l ∧ H.Adj b l) := by
      simp [vi]
    have heq : Finset.univ.filter (fun l : Fin k => i ≤ l.val ∧ H.Adj a l ∧ H.Adj b l) =
        insert vi (Finset.univ.filter fun l : Fin k => i + 1 ≤ l.val ∧ H.Adj a l ∧ H.Adj b l) := by
      ext l; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vi]
      constructor
      · rintro ⟨hl, h1, h2⟩
        by_cases he : l.val = i
        · left; exact he
        · right; exact ⟨by omega, h1, h2⟩
      · rintro (he | ⟨hl, h1, h2⟩)
        · have hlvi : l = vi := Fin.ext he
          exact ⟨by omega, hlvi ▸ h.1, hlvi ▸ h.2⟩
        · exact ⟨by omega, h1, h2⟩
    rw [heq, Finset.card_insert_of_notMem hnot, add_comm]
  · rw [if_neg h, zero_add]
    congr 1; ext l; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hl, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hlt
      have he : l = vi := Fin.ext (by dsimp [vi]; omega)
      exact h ⟨he ▸ h1, he ▸ h2⟩
    · rintro ⟨hl, h1, h2⟩; exact ⟨by omega, h1, h2⟩

private lemma pot_sum_succ {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {i : ℕ} (hi : i < k) (f : Fin k → Fin k → ℚ) :
    (∑ a : Fin k, ∑ b : Fin k,
      if a.val < b.val ∧ b.val < i + 1 then (futureWt H (i + 1) a b : ℚ) * f a b else 0) =
    (∑ a : Fin k, ∑ b : Fin k,
      if a.val < b.val ∧ b.val < i then (futureWt H (i + 1) a b : ℚ) * f a b else 0) +
    (∑ a : Fin k, if a.val < i then (futureWt H (i + 1) a ⟨i, hi⟩ : ℚ) * f a ⟨i, hi⟩ else 0) := by
  let vi : Fin k := ⟨i, hi⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i + 1 then (futureWt H (i + 1) a b : ℚ) * f a b else 0)
    (Finset.mem_univ vi)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i then (futureWt H (i + 1) a b : ℚ) * f a b else 0)
    (Finset.mem_univ vi)
  rw [← h1, ← h2]
  have hvi0 : (if a.val < vi.val ∧ vi.val < i then (futureWt H (i + 1) a vi : ℚ) * f a vi else 0) = 0 := by simp [vi]
  have hrest : ∑ b ∈ Finset.univ.erase vi,
        (if a.val < b.val ∧ b.val < i + 1 then (futureWt H (i + 1) a b : ℚ) * f a b else 0) =
      ∑ b ∈ Finset.univ.erase vi,
        (if a.val < b.val ∧ b.val < i then (futureWt H (i + 1) a b : ℚ) * f a b else 0) :=
    Finset.sum_congr rfl fun b hb => by
      have hne : b.val ≠ i := fun h => (mem_erase.mp hb).1 (Fin.ext h)
      have hiff : (a.val < b.val ∧ b.val < i + 1) ↔ (a.val < b.val ∧ b.val < i) := by
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
      simp only [hiff]
  rw [hvi0, hrest]; simp [vi]; ring

/-- **Consumption-Subtracted Unused-Color Potential Embedding Theorem (ALL `t ≥ 1`).** -/
theorem hasRainbow_of_consumption_potential {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hkn : k ≤ n)
    (S P : Fin k → ℚ)
    (hS_def : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 →
      S i ≤ (n : ℚ) - (i.val : ℚ) - (backDeg H i * prevEdges H i.val * t : ℚ))
    (hP_def : ∀ i : Fin k,
      P i = (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
        (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j)
    (hP_lt_S : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 → P i < S i)
    (hS_pos : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 → 0 < S i)
    (hconv : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 →
      ((m - prevEdges H i.val : ℕ) : ℚ) * (t : ℚ) * (t - 1 : ℚ) * (birthWt H i : ℚ) ≤
      S i * (S i - P i)) :
    HasRainbow c H := by
  classical
  have ht1_nn : (0 : ℚ) ≤ (t : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (t : ℤ) - 1)
  have ht1_q : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by exact_mod_cast (by omega : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1)
  have hind : ∀ i ≤ k, ∃ φ : Fin k → Fin n,
      (∀ a b : Fin k, a.val < i → b.val < i → φ a = φ b → a = b) ∧
      (∀ a1 b1 a2 b2 : Fin k, a1.val < i → b1.val < i → a2.val < i → b2.val < i →
        H.Adj a1 b1 → H.Adj a2 b2 → c.color (φ a1) (φ b1) = c.color (φ a2) (φ b2) →
        s(a1, b1) = s(a2, b2)) ∧
      let prevE : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 p.2)
      let Ubar : Finset (Fin m) := Finset.univ \ prevE.image (fun p => c.color (φ p.1) (φ p.2))
      (∑ a : Fin k, ∑ b : Fin k,
          if a.val < b.val ∧ b.val < i
          then (futureWt H i a b : ℚ) * (sameUnused c Ubar (φ a) (φ b) : ℚ) else 0) ≤
        (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
          (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j := by
    intro i hi
    induction i with
    | zero =>
      have hn_pos : 0 < n := by omega
      exact ⟨fun _ => ⟨0, hn_pos⟩,
        fun _ _ ha => by omega, fun _ _ _ _ ha => by omega, by simp⟩
    | succ i ih =>
      rcases ih (by omega) with ⟨φ, hinj, hrain, hpot⟩
      have hi_lt : i < k := by omega
      let vi : Fin k := ⟨i, hi_lt⟩
      let prevV : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i)
      let usedV : Finset (Fin n) := prevV.image φ
      let prevE : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 p.2)
      let usedCols : Finset (Fin m) := prevE.image (fun p => c.color (φ p.1) (φ p.2))
      let Ubar : Finset (Fin m) := Finset.univ \ usedCols
      let bn : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i ∧ H.Adj a vi)
      let badUsed : Finset (Fin n) := bn.biUnion (fun a => usedCols.biUnion (fun col => c.colorNeighbors (φ a) col))
      let collPairs : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k =>
          p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 vi ∧ H.Adj p.2 vi)
      let badColl : Finset (Fin n) :=
        collPairs.biUnion (fun p =>
          Finset.univ.filter (fun x => x ≠ φ p.1 ∧ x ≠ φ p.2 ∧
            c.color (φ p.1) x = c.color (φ p.2) x ∧ c.color (φ p.1) x ∈ Ubar))
      let good : Finset (Fin n) := ((Finset.univ \ usedV) \ badUsed) \ badColl
      have hcard_usedV : usedV.card ≤ i := by
        calc usedV.card ≤ prevV.card := Finset.card_image_le
          _ = i := by
              have hbij : prevV.card = (Finset.range i).card :=
                Finset.card_bij (fun a _ => a.val)
                  (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun r hr => ⟨⟨r, lt_trans (mem_range.mp hr) hi_lt⟩,
                    mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩)
              rw [hbij, Finset.card_range]
      have hcard_prevE : prevE.card = prevEdges H i := by
        unfold prevEdges backDeg
        have hpart : prevE = prevV.biUnion (fun j =>
            (Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ H.Adj a j)).image (·, j)) := by
          ext ⟨a, b⟩
          simp only [prevE, prevV, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
          exact ⟨fun h => ⟨b, h.2.1, a, ⟨h.1, h.2.2⟩, rfl, rfl⟩,
            fun ⟨j, hj, a', ⟨ha', hadj⟩, h1, h2⟩ => by subst h1; subst h2; exact ⟨ha', hj, hadj⟩⟩
        rw [hpart, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun j _ =>
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
      -- Key unused-color cardinality: since φ is rainbow on prevE, |usedCols| = prevEdges H i!
      have hcard_usedCols : usedCols.card = prevEdges H i := by
        rw [Finset.card_image_of_injOn, hcard_prevE]
        intro p1 hp1 p2 hp2 hcol
        rcases (mem_filter.mp hp1).2 with ⟨h11, h12, ha1⟩
        rcases (mem_filter.mp hp2).2 with ⟨h21, h22, ha2⟩
        have hs := hrain p1.1 p1.2 p2.1 p2.2 (lt_trans h11 h12) h12 (lt_trans h21 h22) h22 ha1 ha2 hcol
        rw [Sym2.eq_iff] at hs
        rcases hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext e1 e2
        · exfalso; have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega
      have hcard_Ubar : Ubar.card = m - prevEdges H i := by
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedCols)
        rw [Finset.card_univ, Fintype.card_fin, hcard_usedCols] at hsd
        change Ubar.card + prevEdges H i = m at hsd; omega
      have hcard_badUsed : badUsed.card ≤ backDeg H vi * prevEdges H i * t := by
        calc badUsed.card
            ≤ ∑ a ∈ bn, (usedCols.biUnion (fun col => c.colorNeighbors (φ a) col)).card := Finset.card_biUnion_le
          _ ≤ ∑ a ∈ bn, ∑ col ∈ usedCols, (c.colorNeighbors (φ a) col).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ = bn.card * (usedCols.card * t) := by
              simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ = backDeg H vi * prevEdges H i * t := by
              rw [hcard_usedCols, ← mul_assoc]
              exact congrArg (· * t) (congrArg (· * prevEdges H i) rfl)
      -- Consumed potential C_i
      let Ci : ℚ := ∑ a : Fin k, ∑ b : Fin k,
        if a.val < b.val ∧ b.val < i ∧ H.Adj a vi ∧ H.Adj b vi
        then (sameUnused c Ubar (φ a) (φ b) : ℚ) else 0
      have hcard_badColl_q : (badColl.card : ℚ) ≤ Ci := by
        have hnat : badColl.card ≤ ∑ p ∈ collPairs, sameUnused c Ubar (φ p.1) (φ p.2) :=
          Finset.card_biUnion_le
        have heq : (∑ p ∈ collPairs, sameUnused c Ubar (φ p.1) (φ p.2) : ℚ) = Ci := by
          dsimp [Ci]; rw [Finset.sum_filter, Fintype.sum_prod_type]
        calc (badColl.card : ℚ) ≤ _ := by exact_mod_cast hnat
          _ = Ci := heq
      -- Split Ψ_i = Ci + R_i
      let Psi_i : ℚ := ∑ a : Fin k, ∑ b : Fin k,
        if a.val < b.val ∧ b.val < i
        then (futureWt H i a b : ℚ) * (sameUnused c Ubar (φ a) (φ b) : ℚ) else 0
      let R_i : ℚ := ∑ a : Fin k, ∑ b : Fin k,
        if a.val < b.val ∧ b.val < i
        then (futureWt H (i + 1) a b : ℚ) * (sameUnused c Ubar (φ a) (φ b) : ℚ) else 0
      have hPsi_split : Psi_i = Ci + R_i := by
        dsimp [Psi_i, Ci, R_i]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hab : a.val < b.val ∧ b.val < i
        · have hs := futureWt_split H hi_lt a b
          have hs_q : (futureWt H i a b : ℚ) = (if H.Adj a vi ∧ H.Adj b vi then (1 : ℚ) else 0) +
              (futureWt H (i + 1) a b : ℚ) := by
            exact_mod_cast hs
          by_cases hadj : H.Adj a vi ∧ H.Adj b vi
          · rw [if_pos hab, if_pos ⟨hab.1, hab.2, hadj.1, hadj.2⟩, if_pos hab]
            rw [if_pos hadj] at hs_q; rw [hs_q]; ring
          · have hne' : ¬(a.val < b.val ∧ b.val < i ∧ H.Adj a vi ∧ H.Adj b vi) :=
              fun h => hadj ⟨h.2.2.1, h.2.2.2⟩
            rw [if_pos hab, if_neg hne', if_pos hab, zero_add]
            rw [if_neg hadj, zero_add] at hs_q; rw [hs_q]
        · have hne : ¬(a.val < b.val ∧ b.val < i ∧ H.Adj a vi ∧ H.Adj b vi) :=
            fun h => hab ⟨h.1, h.2.1⟩
          rw [if_neg hab, if_neg hne, if_neg hab, zero_add]
      have hCi_nn : 0 ≤ Ci := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity
      have hR_nn : 0 ≤ R_i := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs <;> positivity
      have hgood_lb : n ≤ good.card + usedV.card + badUsed.card + badColl.card := by
        have h1 : n ≤ (Finset.univ \ usedV).card + usedV.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedV)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
        have h2 : (Finset.univ \ usedV).card ≤ ((Finset.univ \ usedV) \ badUsed).card + badUsed.card :=
          (Finset.card_le_card fun x hx => by
            by_cases hb : x ∈ badUsed
            · exact mem_union_right _ hb
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (Finset.card_union_le _ _)
        have h3 : ((Finset.univ \ usedV) \ badUsed).card ≤ good.card + badColl.card :=
          (Finset.card_le_card fun x hx => by
            by_cases hb : x ∈ badColl
            · exact mem_union_right _ hb
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (Finset.card_union_le _ _)
        omega
      -- Helper closing injectivity, rainbow property, and Ubar' ⊆ Ubar monotonicity for any x ∈ good
      have hfinish : ∀ x ∈ good,
          let φ' := Function.update φ vi x
          let prevE' : Finset (Fin k × Fin k) :=
            Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i + 1 ∧ H.Adj p.1 p.2)
          let Ubar' : Finset (Fin m) := Finset.univ \ prevE'.image (fun p => c.color (φ' p.1) (φ' p.2))
          (∀ a b : Fin k, a.val < i + 1 → b.val < i + 1 → φ' a = φ' b → a = b) ∧
          (∀ a1 b1 a2 b2 : Fin k, a1.val < i + 1 → b1.val < i + 1 → a2.val < i + 1 → b2.val < i + 1 →
            H.Adj a1 b1 → H.Adj a2 b2 → c.color (φ' a1) (φ' b1) = c.color (φ' a2) (φ' b2) →
            s(a1, b1) = s(a2, b2)) ∧
          Ubar' ⊆ Ubar := by
        intro x hxgood
        have hx_not_usedV : x ∉ usedV := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hxgood).1).1).2
        have hx_not_badUsed : x ∉ badUsed := (mem_sdiff.mp (mem_sdiff.mp hxgood).1).2
        have hx_not_badColl : x ∉ badColl := (mem_sdiff.mp hxgood).2
        have hx_ne : ∀ a : Fin k, a.val < i → x ≠ φ a := fun a ha heq =>
          hx_not_usedV (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, heq.symm⟩)
        let φ' : Fin k → Fin n := Function.update φ vi x
        have hφ'_old : ∀ a : Fin k, a.val < i → φ' a = φ a := fun a ha =>
          Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ
        have hφ'_vi : φ' vi = x := Function.update_self vi x φ
        refine ⟨?_, ?_, ?_⟩
        · intro a b ha hb heq
          change φ' a = φ' b at heq
          by_cases ha' : a.val < i <;> by_cases hb' : b.val < i
          · rw [hφ'_old a ha', hφ'_old b hb'] at heq; exact hinj a b ha' hb' heq
          · have hbi : b = vi := Fin.ext (by dsimp [vi]; omega)
            rw [hφ'_old a ha', hbi, hφ'_vi] at heq; exact absurd heq.symm (hx_ne a ha')
          · have hai : a = vi := Fin.ext (by dsimp [vi]; omega)
            rw [hai, hφ'_vi, hφ'_old b hb'] at heq; exact absurd heq (hx_ne b hb')
          · exact Fin.ext (by omega)
        · have hnot_used_new : ∀ a : Fin k, a.val < i → H.Adj a vi →
              ∀ p ∈ prevE, c.color (φ a) x ≠ c.color (φ p.1) (φ p.2) := by
            intro a ha hadj p hp heq; apply hx_not_badUsed
            refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hadj⟩,
              mem_biUnion.mpr ⟨c.color (φ p.1) (φ p.2), mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩⟩
            exact (BalancedColoring.mem_colorNeighbors (c := c) (u := φ a) (v := x)
              (col := c.color (φ p.1) (φ p.2))).mpr ⟨hx_ne a ha, heq⟩
          have hdist_new : ∀ a b : Fin k, a.val < i → b.val < i →
              H.Adj a vi → H.Adj b vi → c.color (φ a) x = c.color (φ b) x → a = b := by
            intro a b ha hb hadja hadjb heq
            by_contra hne
            have hnotin_used : c.color (φ a) x ∈ Ubar :=
              mem_sdiff.mpr ⟨mem_univ _, fun hmem => by
                rcases mem_image.mp hmem with ⟨p, hp, hpe⟩
                exact hnot_used_new a ha hadja p hp hpe.symm⟩
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
            · exact hx_not_badColl (mem_biUnion.mpr ⟨(a, b),
                mem_filter.mpr ⟨mem_univ _, hlt, hb, hadja, hadjb⟩,
                mem_filter.mpr ⟨mem_univ _, hx_ne a ha, hx_ne b hb, heq, hnotin_used⟩⟩)
            · exact hx_not_badColl (mem_biUnion.mpr ⟨(b, a),
                mem_filter.mpr ⟨mem_univ _, hlt, ha, hadjb, hadja⟩,
                mem_filter.mpr ⟨mem_univ _, hx_ne b hb, hx_ne a ha, heq.symm, heq ▸ hnotin_used⟩⟩)
          intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hadj1 hadj2 hcol
          have hnorm : ∀ u w : Fin k, u.val < i + 1 → w.val < i + 1 → H.Adj u w →
              (u.val < i ∧ w.val < i ∧ c.color (φ' u) (φ' w) = c.color (φ u) (φ w)) ∨
              (∃ a : Fin k, a.val < i ∧ H.Adj a vi ∧ s(u, w) = s(a, vi) ∧
                c.color (φ' u) (φ' w) = c.color (φ a) x) := by
            intro u w hu hw hadj
            by_cases hu' : u.val < i <;> by_cases hw' : w.val < i
            · left; exact ⟨hu', hw', by rw [hφ'_old u hu', hφ'_old w hw']⟩
            · right; have hwi : w = vi := Fin.ext (by dsimp [vi]; omega)
              refine ⟨u, hu', hwi ▸ hadj, by rw [hwi], by rw [hφ'_old u hu', hwi, hφ'_vi]⟩
            · right; have hui : u = vi := Fin.ext (by dsimp [vi]; omega)
              refine ⟨w, hw', (hui ▸ hadj).symm, by rw [hui, Sym2.eq_swap],
                by rw [hui, hφ'_vi, hφ'_old w hw', c.symm]⟩
            · exfalso; exact H.ne_of_adj hadj (Fin.ext (by omega))
          have hmem_prev : ∀ u w : Fin k, u.val < i → w.val < i → H.Adj u w →
              ∃ p ∈ prevE, c.color (φ u) (φ w) = c.color (φ p.1) (φ p.2) := by
            intro u w hu hw hadj
            rcases lt_or_gt_of_ne (fun h => H.ne_of_adj hadj (Fin.ext h)) with hlt | hlt
            · exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, hlt, hw, hadj⟩, rfl⟩
            · exact ⟨(w, u), mem_filter.mpr ⟨mem_univ _, hlt, hu, hadj.symm⟩, c.symm _ _⟩
          rcases hnorm a1 b1 ha1 hb1 hadj1 with ⟨hu1, hw1, hc1⟩ | ⟨a, ha, hadja, hs1, hc1⟩
          · rcases hnorm a2 b2 ha2 hb2 hadj2 with ⟨hu2, hw2, hc2⟩ | ⟨b, hb, hadjb, _, hc2⟩
            · rw [hc1, hc2] at hcol; exact hrain a1 b1 a2 b2 hu1 hw1 hu2 hw2 hadj1 hadj2 hcol
            · exfalso; rw [hc1, hc2] at hcol
              rcases hmem_prev a1 b1 hu1 hw1 hadj1 with ⟨p, hp, hpe⟩
              exact hnot_used_new b hb hadjb p hp (hcol.symm.trans hpe)
          · rcases hnorm a2 b2 ha2 hb2 hadj2 with ⟨hu2, hw2, hc2⟩ | ⟨b, hb, hadjb, hs2, hc2⟩
            · exfalso; rw [hc1, hc2] at hcol
              rcases hmem_prev a2 b2 hu2 hw2 hadj2 with ⟨p, hp, hpe⟩
              exact hnot_used_new a ha hadja p hp (hcol.trans hpe)
            · rw [hc1, hc2] at hcol; rw [hs1, hs2, hdist_new a b ha hb hadja hadjb hcol]
        · -- Ubar' ⊆ Ubar because usedCols ⊆ usedCols'
          refine Finset.sdiff_subset_sdiff (Subset.refl _) ?_
          intro col hcol
          rcases mem_image.mp hcol with ⟨p, hp, rfl⟩
          rcases (mem_filter.mp hp).2 with ⟨h1, h2, ha⟩
          refine mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, h1, by omega, ha⟩, ?_⟩
          show c.color (φ' p.1) (φ' p.2) = c.color (φ p.1) (φ p.2)
          rw [hφ'_old p.1 (lt_trans h1 h2), hφ'_old p.2 h2]
      have hsum_j_succ :
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i + 1),
            (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
            (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j) +
          (birthWt H vi : ℚ) * ((m - prevEdges H i : ℕ) : ℚ) * (t : ℚ) / S vi := by
        have hnot : vi ∉ Finset.univ.filter (fun j : Fin k => j.val < i) := by simp [vi]
        have heq : Finset.univ.filter (fun j : Fin k => j.val < i + 1) =
            insert vi (Finset.univ.filter (fun j : Fin k => j.val < i)) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vi]; omega
        rw [heq, Finset.sum_insert hnot, add_comm]
      -- Case split on whether vi is completely inactive (backDeg = 0 ∧ birthWt = 0)
      by_cases hiso : backDeg H vi = 0 ∧ birthWt H vi = 0
      · have hbu0 : badUsed.card = 0 := by rw [hiso.1] at hcard_badUsed; omega
        have hbc0 : badColl.card = 0 := by
          have : collPairs = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
            rcases (mem_filter.mp hp).2 with ⟨h1, h2, ha, _⟩
            have : 0 < backDeg H vi := Finset.card_pos.mpr
              ⟨p.1, mem_filter.mpr ⟨mem_univ _, lt_trans h1 h2, ha⟩⟩
            omega
          simp [badColl, this]
        have hgood_ne : good.Nonempty := Finset.card_pos.mp (by omega)
        rcases hgood_ne with ⟨x, hxgood⟩
        rcases hfinish x hxgood with ⟨hinj', hrain', hUsub⟩
        let prevE' : Finset (Fin k × Fin k) :=
          Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i + 1 ∧ H.Adj p.1 p.2)
        let Ubar' : Finset (Fin m) :=
          Finset.univ \ prevE'.image (fun p => c.color (Function.update φ vi x p.1) (Function.update φ vi x p.2))
        refine ⟨Function.update φ vi x, hinj', hrain', ?_⟩
        dsimp only []
        rw [pot_sum_succ H hi_lt (fun a b => (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x b) : ℚ))]
        have hzero : ∑ a : Fin k, (if a.val < i then
            (futureWt H (i + 1) a vi : ℚ) * (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x vi) : ℚ)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · have hfw0 : futureWt H (i + 1) a vi = 0 := by
              have hle : futureWt H (i + 1) a vi ≤ birthWt H vi :=
                Finset.single_le_sum (f := fun x : Fin k => futureWt H (i + 1) x vi)
                  (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨mem_univ a, ha⟩)
              omega
            simp [hfw0]
          · rfl
        have hold_le : (∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i
            then (futureWt H (i + 1) a b : ℚ) * (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x b) : ℚ)
            else 0) ≤ Psi_i := by
          calc _ ≤ R_i := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
                split_ifs with hab
                · rw [Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
                      Function.update_of_ne (fun h : b = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ]
                  exact mul_le_mul_of_nonneg_left (by exact_mod_cast sameUnused_mono c hUsub (φ a) (φ b)) (Nat.cast_nonneg _)
                · exact le_rfl
            _ ≤ Ci + R_i := by linarith only [hCi_nn]
            _ = Psi_i := hPsi_split.symm
        rw [hzero, add_zero, hsum_j_succ, hiso.2]; simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
        exact hold_le.trans hpot
      · -- Active vertex: apply convexity_consumption_step!
        have hact : backDeg H vi ≠ 0 ∨ birthWt H vi ≠ 0 := by tauto
        have hSi_pos : 0 < S vi := hS_pos vi hact
        have hPi_lt_Si : P vi < S vi := hP_lt_S vi hact
        have hPi_eq : P vi = (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
            (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j := hP_def vi
        have hPsi_le_P : Psi_i ≤ P vi := by rw [hPi_eq]; exact hpot
        have hCi_le_P : Ci ≤ P vi := by linarith only [hPsi_split, hPsi_le_P, hR_nn]
        have hSi_le_good_Ci : S vi - Ci ≤ (good.card : ℚ) := by
          have hlb_q : (n : ℚ) ≤ (good.card : ℚ) + (i : ℚ) + (backDeg H vi * prevEdges H i * t : ℚ) + (badColl.card : ℚ) := by
            have : n ≤ good.card + i + backDeg H vi * prevEdges H i * t + badColl.card := by omega
            exact_mod_cast this
          have hSd := hS_def vi hact
          change S vi ≤ (n : ℚ) - (i : ℚ) - (backDeg H vi * prevEdges H i * t : ℚ) at hSd
          linarith only [hlb_q, hSd, hcard_badColl_q]
        have hgood_pos_q : (0 : ℚ) < (good.card : ℚ) := by linarith only [hSi_le_good_Ci, hCi_le_P, hPi_lt_Si]
        have hgood_ne : good.Nonempty := Finset.card_pos.mp (by exact_mod_cast hgood_pos_q)
        let potAdd : Fin n → ℕ := fun x =>
          ∑ a : Fin k, if a.val < i then futureWt H (i + 1) a vi * sameUnused c Ubar (φ a) x else 0
        have hsum_potAdd : ∑ x ∈ good, potAdd x ≤ (m - prevEdges H i) * t * (t - 1) * birthWt H vi := by
          change ∑ x ∈ good, ∑ a : Fin k, (if a.val < i then futureWt H (i + 1) a vi * sameUnused c Ubar (φ a) x else 0) ≤ _
          rw [Finset.sum_comm]
          calc _ = ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < i),
                  futureWt H (i + 1) a vi * ∑ x ∈ good, sameUnused c Ubar (φ a) x := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun a _ => ?_
                split_ifs
                · rw [Finset.mul_sum]
                · simp
            _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < i),
                  futureWt H (i + 1) a vi * (Ubar.card * t * (t - 1)) :=
                Finset.sum_le_sum fun a ha => Nat.mul_le_mul_left _ (by
                  have hsub : good ⊆ Finset.univ.erase (φ a) := fun x hx =>
                    mem_erase.mpr ⟨fun heq =>
                      (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).2
                        (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩, heq.symm⟩),
                      mem_univ x⟩
                  exact (Finset.sum_le_sum_of_subset hsub).trans_eq (sum_sameUnused_ne_eq c Ubar (φ a)))
            _ = (∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < i), futureWt H (i + 1) a vi) *
                  (Ubar.card * t * (t - 1)) := (Finset.sum_mul _ _ _).symm
            _ = (m - prevEdges H i) * t * (t - 1) * birthWt H vi := by
                rw [hcard_Ubar, Nat.mul_comm]; rfl
        rcases Finset.exists_min_image good potAdd hgood_ne with ⟨x, hxgood, hxmin⟩
        let A_i : ℚ := ((m - prevEdges H i : ℕ) : ℚ) * (t : ℚ) * (t - 1 : ℚ) * (birthWt H vi : ℚ)
        have hadd_le : (potAdd x : ℚ) ≤ A_i / (S vi - Ci) := by
          have hsc : (good.card : ℚ) * (potAdd x : ℚ) ≤ A_i := by
            have hnat : good.card * potAdd x ≤ (m - prevEdges H i) * t * (t - 1) * birthWt H vi :=
              (calc good.card * potAdd x = ∑ _y ∈ good, potAdd x := by rw [Finset.sum_const, smul_eq_mul]
                _ ≤ ∑ y ∈ good, potAdd y := Finset.sum_le_sum fun y hy => hxmin y hy).trans hsum_potAdd
            have hq : ((good.card * potAdd x : ℕ) : ℚ) ≤ (((m - prevEdges H i) * t * (t - 1) * birthWt H vi : ℕ) : ℚ) := by
              exact_mod_cast hnat
            push_cast at hq; rw [ht1_q] at hq; exact hq
          have hSC_pos : 0 < S vi - Ci := by linarith only [hCi_le_P, hPi_lt_Si]
          rw [le_div_iff₀ hSC_pos]
          calc (potAdd x : ℚ) * (S vi - Ci) ≤ (potAdd x : ℚ) * (good.card : ℚ) :=
                mul_le_mul_of_nonneg_left hSi_le_good_Ci (Nat.cast_nonneg _)
            _ = (good.card : ℚ) * (potAdd x : ℚ) := mul_comm _ _
            _ ≤ A_i := hsc
        have hconv_i : (P vi - Ci) + A_i / (S vi - Ci) ≤ P vi + A_i / S vi :=
          convexity_consumption_step hCi_nn hCi_le_P hPi_lt_Si (hconv vi hact)
        rcases hfinish x hxgood with ⟨hinj', hrain', hUsub⟩
        let prevE' : Finset (Fin k × Fin k) :=
          Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i + 1 ∧ H.Adj p.1 p.2)
        let Ubar' : Finset (Fin m) :=
          Finset.univ \ prevE'.image (fun p => c.color (Function.update φ vi x p.1) (Function.update φ vi x p.2))
        refine ⟨Function.update φ vi x, hinj', hrain', ?_⟩
        dsimp only []
        rw [pot_sum_succ H hi_lt (fun a b => (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x b) : ℚ))]
        have h1 : (∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i
            then (futureWt H (i + 1) a b : ℚ) * (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x b) : ℚ)
            else 0) ≤ R_i :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
            split_ifs with hab
            · rw [Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
                  Function.update_of_ne (fun h : b = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ]
              exact mul_le_mul_of_nonneg_left (by exact_mod_cast sameUnused_mono c hUsub (φ a) (φ b)) (Nat.cast_nonneg _)
            · exact le_rfl
        have h2 : (∑ a : Fin k, if a.val < i then
            (futureWt H (i + 1) a vi : ℚ) * (sameUnused c Ubar' (Function.update φ vi x a) (Function.update φ vi x vi) : ℚ)
            else 0) ≤ (potAdd x : ℚ) := by
          unfold potAdd; push_cast
          refine Finset.sum_le_sum fun a _ => ?_
          split_ifs with ha
          · rw [Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
                Function.update_self vi x φ]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast sameUnused_mono c hUsub (φ a) x) (Nat.cast_nonneg _)
          · exact le_rfl
        have hA_eq : A_i / S vi = (t - 1 : ℚ) * ((birthWt H vi : ℚ) * ((m - prevEdges H i : ℕ) : ℚ) * (t : ℚ) / S vi) := by
          dsimp [A_i]; ring
        rw [hsum_j_succ, mul_add, ← hPi_eq, ← hA_eq]
        have hR_le : R_i ≤ P vi - Ci := by linarith only [hPsi_split, hPsi_le_P]
        linarith only [h1, h2, hadd_le, hR_le, hconv_i]
  rcases hind k le_rfl with ⟨φ, hinj, hrain, _⟩
  refine ⟨⟨φ, fun a b heq => hinj a b a.isLt b.isLt heq⟩, ?_⟩
  intro u1 v1 u2 v2 h1 h2 hc
  exact hrain u1 v1 u2 v2 u1.isLt v1.isLt u2.isLt v2.isLt h1 h2 hc

/-! ### 5. Pure-`ℚ` Bin-Integral Cancellation for Monotone `g` -/

theorem mono_bin_sum_cancel_le {k K : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hK : 1 ≤ K) (he : 1 ≤ H.edgeFinset.card)
    (g : ℕ → ℚ) (_hg_nn : ∀ b, b < K → 0 ≤ g b)
    (hg_mono : ∀ a b, a ≤ b → b < K → g a ≤ g b)
    {i : ℕ} (hx : prevEdges H i < H.edgeFinset.card) :
    let e := H.edgeFinset.card
    let x := prevEdges H i
    let bk := K * x / e
    ((e - x : ℕ) : ℚ) * g bk +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) * g (K * prevEdges H j.val / e) ≤
    (e : ℚ) * ((∑ b ∈ Finset.range bk, g b / (K : ℚ)) +
      ((K - bk : ℕ) : ℚ) * g bk / (K : ℚ)) := by
  intro e x bk
  have hbk_lt : bk < K := (Nat.div_lt_iff_lt_mul he).mpr (Nat.mul_lt_mul_of_pos_left hx hK)
  have hstep_mono : ∀ t1 t2, t1 ≤ t2 → t2 < e → g (K * t1 / e) ≤ g (K * t2 / e) := by
    intro t1 t2 h12 h2
    exact hg_mono _ _ (Nat.div_le_div_right (Nat.mul_le_mul_left K h12))
      ((Nat.div_lt_iff_lt_mul he).mpr (Nat.mul_lt_mul_of_pos_left h2 hK))
  have hsum_range : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
      (backDeg H j : ℚ) * g (K * prevEdges H j.val / e) ≤
      ∑ t ∈ Finset.range x, g (K * t / e) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) * g (K * prevEdges H j.val / e) ≤
        ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), g (K * t / e) := by
      intro j hj
      have hjlt : j.val + 1 ≤ i := (mem_filter.mp hj).2
      have he_j : prevEdges H (j.val + 1) ≤ x := prevEdges_mono' H hjlt
      calc (backDeg H j : ℚ) * g (K * prevEdges H j.val / e)
          = ∑ _t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), g (K * prevEdges H j.val / e) := by
            simp [prevEdges_succ' H j]
        _ ≤ ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), g (K * t / e) :=
            Finset.sum_le_sum fun t ht => hstep_mono _ _ (mem_Ico.mp ht).1 (lt_of_lt_of_le (mem_Ico.mp ht).2 (he_j.trans hx.le))
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsub : ∀ n : ℕ, n ≤ i →
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < n),
          ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), g (K * t / e) =
        ∑ t ∈ Finset.range (prevEdges H n), g (K * t / e) := by
      intro n hn
      induction n with
      | zero => simp [prevEdges]
      | succ n ih =>
        have ih' := ih (by omega)
        by_cases hnk : n < k
        · let vn : Fin k := ⟨n, hnk⟩
          have hnot : vn ∉ Finset.univ.filter (fun j : Fin k => j.val < n) := by simp [vn]
          have heq : Finset.univ.filter (fun j : Fin k => j.val < n + 1) =
              insert vn (Finset.univ.filter (fun j : Fin k => j.val < n)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vn]; omega
          rw [heq, Finset.sum_insert hnot, ih', add_comm]
          simpa [vn] using Finset.sum_range_add_sum_Ico (fun t => g (K * t / e)) (prevEdges_mono' H (Nat.le_succ n))
        · have hno : Finset.univ.filter (fun j : Fin k => j.val < n + 1) =
              Finset.univ.filter (fun j : Fin k => j.val < n) := by
            ext j; simp only [mem_filter, mem_univ, true_and]; have := j.isLt; omega
          have hp : prevEdges H (n + 1) = prevEdges H n := by unfold prevEdges; rw [hno]
          rw [hno, hp, ih']
    exact le_of_eq (hsub i le_rfl)
  have hsubdiv : (K : ℚ) * ∑ t ∈ Finset.range x, g (K * t / e) ≤
      ∑ s ∈ Finset.range (K * x), g (s / e) := by
    have hsplit_s : ∑ s ∈ Finset.range (K * x), g (s / e) =
        ∑ t ∈ Finset.range x, ∑ r ∈ Finset.range K, g ((K * t + r) / e) := by
      have hind : ∀ m : ℕ, ∑ s ∈ Finset.range (K * m), g (s / e) =
          ∑ t ∈ Finset.range m, ∑ r ∈ Finset.range K, g ((K * t + r) / e) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [show K * (m + 1) = K * m + K by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      exact hind x
    rw [hsplit_s, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htl : t < x := mem_range.mp ht
    calc (K : ℚ) * g (K * t / e)
        = ∑ _r ∈ Finset.range K, g (K * t / e) := by simp
      _ ≤ ∑ r ∈ Finset.range K, g ((K * t + r) / e) :=
          Finset.sum_le_sum fun r hr => hg_mono _ _ (Nat.div_le_div_right (Nat.le_add_right _ _))
            ((Nat.div_lt_iff_lt_mul he).mpr (by
              have hrk : r < K := mem_range.mp hr
              nlinarith [htl, hx, hrk]))
  have hblocks : ∑ s ∈ Finset.range (K * x), g (s / e) =
      (e : ℚ) * ∑ b ∈ Finset.range bk, g b + ((K * x - bk * e : ℕ) : ℚ) * g bk := by
    have hle_kx : bk * e ≤ K * x := by simpa [bk] using Nat.div_mul_le_self (K * x) e
    have hrem : K * x - bk * e < e := by
      have hdm : e * bk + (K * x) % e = K * x := Nat.div_add_mod (K * x) e
      have hsub_eq : K * x - bk * e = (K * x) % e := by have := Nat.mul_comm bk e; omega
      rw [hsub_eq]; exact Nat.mod_lt (K * x) he
    have heq_kx : K * x = bk * e + (K * x - bk * e) := by omega
    conv_lhs => rw [heq_kx]
    rw [Finset.sum_range_add]
    have hfull : ∀ m : ℕ, ∑ s ∈ Finset.range (m * e), g (s / e) =
        (e : ℚ) * ∑ b ∈ Finset.range m, g b := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        calc ∑ r ∈ Finset.range e, g ((m * e + r) / e)
            = ∑ _r ∈ Finset.range e, g m := Finset.sum_congr rfl fun r hr => by
                congr 1
                rw [Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt (mem_range.mp hr), add_zero]
          _ = (e : ℚ) * g m := by simp
    have htail : ∑ r ∈ Finset.range (K * x - bk * e), g ((bk * e + r) / e) =
        ((K * x - bk * e : ℕ) : ℚ) * g bk := by
      calc _ = ∑ _r ∈ Finset.range (K * x - bk * e), g bk :=
            Finset.sum_congr rfl fun r hr => by
              congr 1
              rw [Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt (lt_trans (mem_range.mp hr) hrem), add_zero]
        _ = ((K * x - bk * e : ℕ) : ℚ) * g bk := by simp
    rw [hfull bk, htail]
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hcancel : (K : ℚ) * (((e - x : ℕ) : ℚ) * g bk) + ((K * x - bk * e : ℕ) : ℚ) * g bk =
      (e : ℚ) * ((K - bk : ℕ) : ℚ) * g bk := by
    have hle1 : x ≤ e := hx.le
    have hle2 : bk * e ≤ K * x := by simpa [bk] using Nat.div_mul_le_self (K * x) e
    have hle3 : bk ≤ K := hbk_lt.le
    have hnat : K * (e - x) + (K * x - bk * e) = e * (K - bk) := by zify [hle1, hle2, hle3]; ring
    have hq : (K : ℚ) * ((e - x : ℕ) : ℚ) + ((K * x - bk * e : ℕ) : ℚ) = (e : ℚ) * ((K - bk : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hmul_eq := congrArg (· * g bk) hq
    rw [add_mul] at hmul_eq
    linarith only [hmul_eq]
  have hmul : (K : ℚ) * (((e - x : ℕ) : ℚ) * g bk +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (backDeg H j : ℚ) * g (K * prevEdges H j.val / e)) ≤
      (K : ℚ) * ((e : ℚ) * ((∑ b ∈ Finset.range bk, g b / (K : ℚ)) +
        ((K - bk : ℕ) : ℚ) * g bk / (K : ℚ))) := by
    have hstep_rng := (mul_le_mul_of_nonneg_left hsum_range hK_pos.le).trans (hsubdiv.trans_eq hblocks)
    have hsum_eq : (K : ℚ) * ((e : ℚ) * ∑ b ∈ Finset.range bk, g b / (K : ℚ)) =
        (e : ℚ) * ∑ b ∈ Finset.range bk, g b := by
      rw [← mul_assoc, mul_comm (K : ℚ) (e : ℚ), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by field_simp [hK_pos.ne']
    have htail_eq : (K : ℚ) * ((e : ℚ) * (((K - bk : ℕ) : ℚ) * g bk / (K : ℚ))) =
        (e : ℚ) * ((K - bk : ℕ) : ℚ) * g bk := by field_simp [hK_pos.ne']
    calc (K : ℚ) * (((e - x : ℕ) : ℚ) * g bk +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (backDeg H j : ℚ) * g (K * prevEdges H j.val / e))
        = (K : ℚ) * (((e - x : ℕ) : ℚ) * g bk) +
            (K : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (backDeg H j : ℚ) * g (K * prevEdges H j.val / e) :=
          mul_add _ _ _
      _ ≤ (K : ℚ) * (((e - x : ℕ) : ℚ) * g bk) +
            ((e : ℚ) * ∑ b ∈ Finset.range bk, g b + ((K * x - bk * e : ℕ) : ℚ) * g bk) := by
          linarith only [hstep_rng]
      _ = (e : ℚ) * ∑ b ∈ Finset.range bk, g b + (e : ℚ) * ((K - bk : ℕ) : ℚ) * g bk := by
          linarith only [hcancel]
      _ = (K : ℚ) * ((e : ℚ) * ∑ b ∈ Finset.range bk, g b / (K : ℚ)) +
            (K : ℚ) * ((e : ℚ) * (((K - bk : ℕ) : ℚ) * g bk / (K : ℚ))) := by
          rw [hsum_eq, htail_eq]
      _ = (K : ℚ) * ((e : ℚ) * ((∑ b ∈ Finset.range bk, g b / (K : ℚ)) +
            ((K - bk : ℕ) : ℚ) * g bk / (K : ℚ))) := by
          rw [← mul_add, ← mul_add]
  exact le_of_mul_le_mul_left hmul hK_pos

/-! ### 6. Pure-`ℕ` `K`-Bin Consumption Checker & Soundness -/

private def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Pure-`ℕ` checker for the `K`-bin Consumption-Subtracted Unused-Color Potential Law.
Uses structural recursion on `fuel` so Lean 4's kernel reduces `by decide` directly. -/
def consBinLoop (K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv : ℕ)
    (useUnused : Bool) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | fuel + 1, k, prevU, prevS, I_k =>
    let sNum_raw := K * cNum * epsDen
    let sSub := dPen * (k + 1) * cDen * epsDen + epsNum * K * cNum
    let okSPos0 := decide (sSub < sNum_raw)
    let sD := ((sNum_raw - sSub) * D) / sNum_raw
    let okSPos := decide (0 < sD)
    let uD := if useUnused then cdiv ((K * cNum - k * cDen) * D) (K * cNum) else D
    let okUPos := decide (k * cDen < K * cNum)
    let okMono := decide (k = 0 ∨ prevU * sD ≤ uD * prevS)
    let pNum := tauNum * betaNum * cDen * (I_k * K * sD + (K - k) * uD * D)
    let pDen := tauDen * betaDen * cNum * K * sD
    let pD := cdiv pNum pDen
    let okPLtS := decide (pD < sD)
    let okConv := decide (
      tauNum * uD * wNum * (K - k) * cDen * D ≤
      sD * (sD - pD) * (tauDen * wDen * K * cNum * aDiv))
    let I_next := I_k + cdiv (uD * D) (K * sD)
    okSPos0 && okSPos && okUPos && okMono && okPLtS && okConv &&
      consBinLoop K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv
        useUnused fuel (k + 1) uD sD I_next

def consBinCheck (K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv : ℕ)
    (useUnused : Bool) : Bool :=
  decide (0 < K ∧ 0 < D ∧ 0 < cNum ∧ 0 < cDen ∧ 0 < betaDen ∧ 0 < wDen ∧ 0 < epsDen ∧ 0 < tauDen ∧ 0 < aDiv) &&
  consBinLoop K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv useUnused K 0 0 1 0

/-- Per-bin extracted rational bounds from `consBinLoop`. -/
private def sDAt (K D cNum cDen dPen epsNum epsDen k : ℕ) : ℕ :=
  ((K * cNum * epsDen - (dPen * (k + 1) * cDen * epsDen + epsNum * K * cNum)) * D) / (K * cNum * epsDen)

private def uDAt (K D cNum cDen : ℕ) (useUnused : Bool) (k : ℕ) : ℕ :=
  if useUnused then cdiv ((K * cNum - k * cDen) * D) (K * cNum) else D

private def IAt (K D cNum cDen dPen epsNum epsDen : ℕ) (useUnused : Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    IAt K D cNum cDen dPen epsNum epsDen useUnused k +
      cdiv (uDAt K D cNum cDen useUnused k * D) (K * sDAt K D cNum cDen dPen epsNum epsDen k)

private lemma cdiv_ge_mul (a b : ℕ) (hb : 0 < b) : a ≤ b * cdiv a b := by
  unfold cdiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

private lemma p_frac_eq {tN tD bN bD cN cD Ik K sK Kmk uK D : ℚ}
    (htD : tD ≠ 0) (hbD : bD ≠ 0) (hcN : cN ≠ 0) (hcD : cD ≠ 0) (hK : K ≠ 0) (hsK : sK ≠ 0) (hD : D ≠ 0) :
    (tN / tD * (bN / bD) / (cN / cD)) * (Ik / D + Kmk * (uK / sK) / K) =
    (tN * bN * cD * (Ik * K * sK + Kmk * uK * D)) / ((tD * bD * cN * K * sK) * D) := by
  field_simp

private lemma conv_frac_eq {tN tD uK D wN wD Kmk K cN cD aD : ℚ}
    (htD : tD ≠ 0) (hwD : wD ≠ 0) (haD : aD ≠ 0) (hD : D ≠ 0) (hK : K ≠ 0) (hcN : cN ≠ 0) (hcD : cD ≠ 0) :
    (tN / tD) * (uK / D) * (wN / wD) * Kmk / (K * (cN / cD) * aD) =
    (tN * uK * wN * Kmk * cD) / (D * (tD * wD * K * cN * aD)) := by
  field_simp

private lemma s_frac_eq {K cN cD epsN epsD dP k : ℚ}
    (hK : K ≠ 0) (hcN : cN ≠ 0) (_hcD : cD ≠ 0) (heD : epsD ≠ 0) :
    1 - dP * (k + 1) / (K * (cN / cD)) - epsN / epsD =
    (K * cN * epsD - (dP * (k + 1) * cD * epsD + epsN * K * cN)) / (K * cN * epsD) := by
  field_simp; ring

private lemma consBinLoop_sound (K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv : ℕ)
    (useUnused : Bool)
    (hK : 0 < K) (hD : 0 < D) (hcN : 0 < cNum) (hcD : 0 < cDen) (hbD : 0 < betaDen) (hwD : 0 < wDen)
    (heD : 0 < epsDen) (htD : 0 < tauDen) (haD : 0 < aDiv) :
    ∀ fuel k prevU prevS I_k : ℕ,
      k + fuel = K →
      I_k = IAt K D cNum cDen dPen epsNum epsDen useUnused k →
      (∀ r, r < k → 0 < sDAt K D cNum cDen dPen epsNum epsDen r) →
      (k = 0 ∨ (prevU = uDAt K D cNum cDen useUnused (k - 1) ∧
                prevS = sDAt K D cNum cDen dPen epsNum epsDen (k - 1))) →
      consBinLoop K D cNum cDen dPen betaNum betaDen wNum wDen epsNum epsDen tauNum tauDen aDiv
        useUnused fuel k prevU prevS I_k = true →
      ∀ j, k ≤ j → j < K →
        let sD := sDAt K D cNum cDen dPen epsNum epsDen j
        let uD := uDAt K D cNum cDen useUnused j
        let s := (sD : ℚ) / D
        let u := (uD : ℚ) / D
        let c : ℚ := (cNum : ℚ) / cDen
        let eps : ℚ := (epsNum : ℚ) / epsDen
        let tau : ℚ := (tauNum : ℚ) / tauDen
        let beta : ℚ := (betaNum : ℚ) / betaDen
        let w : ℚ := (wNum : ℚ) / wDen
        0 < sD ∧
        s ≤ 1 - (dPen : ℚ) * ((j + 1 : ℕ) : ℚ) / ((K : ℚ) * c) - eps ∧
        (if useUnused then 1 - (j : ℚ) / ((K : ℚ) * c) else 1) ≤ u ∧
        (k < j → (uDAt K D cNum cDen useUnused (j - 1) : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen (j - 1) : ℚ) ≤
          (uD : ℚ) / (sD : ℚ)) ∧
        (j = k → k ≠ 0 →
          (uDAt K D cNum cDen useUnused (k - 1) : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen (k - 1) : ℚ) ≤
          (uD : ℚ) / (sD : ℚ)) ∧
        (∃ p : ℚ,
          (tau * beta / c) * ((∑ r ∈ Finset.range j,
            (uDAt K D cNum cDen useUnused r : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen r : ℚ) / (K : ℚ)) +
            ((K - j : ℕ) : ℚ) * ((uD : ℚ) / (sD : ℚ)) / (K : ℚ)) ≤ p ∧
          p < s ∧
          tau * u * w * ((K - j : ℕ) : ℚ) / ((K : ℚ) * c * (aDiv : ℚ)) ≤ s * (s - p)) := by
  intro fuel
  induction fuel with
  | zero => intro k _ _ _ hfk _ _ _ _ j hkj hjK; omega
  | succ fuel ih =>
    intro k prevU prevS I_k hfk hI hs_prev hprev hok
    have hkK : k < K := by omega
    simp only [consBinLoop, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨⟨hs0, hsP⟩, huP⟩, hmono⟩, hpLt⟩, hconv⟩, hrest⟩
    have hsK_pos : 0 < sDAt K D cNum cDen dPen epsNum epsDen k := by simpa [sDAt] using hsP
    have hI_succ : I_k + cdiv (uDAt K D cNum cDen useUnused k * D) (K * sDAt K D cNum cDen dPen epsNum epsDen k) =
        IAt K D cNum cDen dPen epsNum epsDen useUnused (k + 1) := by
      simp [IAt, hI]
    have hs_prev_succ : ∀ m, m < k + 1 → 0 < sDAt K D cNum cDen dPen epsNum epsDen m := fun m hm =>
      (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm)).elim (hs_prev m) (fun h => h ▸ hsK_pos)
    have hrest_ih := ih (k + 1)
      (uDAt K D cNum cDen useUnused k) (sDAt K D cNum cDen dPen epsNum epsDen k)
      (I_k + cdiv (uDAt K D cNum cDen useUnused k * D) (K * sDAt K D cNum cDen dPen epsNum epsDen k))
      (by omega) hI_succ hs_prev_succ (Or.inr ⟨rfl, rfl⟩) hrest
    intro j hkj hjK
    by_cases heq : j = k
    · subst j
      have hD_q : (0 : ℚ) < D := by exact_mod_cast hD
      have hK_q : (0 : ℚ) < K := by exact_mod_cast hK
      have hcN_q : (0 : ℚ) < cNum := by exact_mod_cast hcN
      have hcD_q : (0 : ℚ) < cDen := by exact_mod_cast hcD
      have hsD_q : (0 : ℚ) < sDAt K D cNum cDen dPen epsNum epsDen k := by exact_mod_cast hsK_pos
      have hI_bound : ∀ m, m ≤ k →
          ∑ r ∈ Finset.range m,
            (uDAt K D cNum cDen useUnused r : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen r : ℚ) / (K : ℚ) ≤
          (IAt K D cNum cDen dPen epsNum epsDen useUnused m : ℚ) / D := by
        intro m hm
        induction m with
        | zero => simp [IAt]
        | succ m ihm =>
          rw [Finset.sum_range_succ, IAt, Nat.cast_add, add_div]
          have hs_m : 0 < sDAt K D cNum cDen dPen epsNum epsDen m := hs_prev m (by omega)
          have hstep_m := ihm (by omega)
          have hcd : (uDAt K D cNum cDen useUnused m : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen m : ℚ) / (K : ℚ) ≤
              (cdiv (uDAt K D cNum cDen useUnused m * D) (K * sDAt K D cNum cDen dPen epsNum epsDen m) : ℚ) / D := by
            have hsm_q : (0 : ℚ) < sDAt K D cNum cDen dPen epsNum epsDen m := by exact_mod_cast hs_m
            have hcm := cdiv_ge_mul (uDAt K D cNum cDen useUnused m * D)
              (K * sDAt K D cNum cDen dPen epsNum epsDen m) (Nat.mul_pos hK hs_m)
            have hcq : (uDAt K D cNum cDen useUnused m : ℚ) * D ≤
                (K : ℚ) * (sDAt K D cNum cDen dPen epsNum epsDen m : ℚ) *
                  (cdiv (uDAt K D cNum cDen useUnused m * D) (K * sDAt K D cNum cDen dPen epsNum epsDen m) : ℚ) := by
              exact_mod_cast hcm
            rw [div_div, div_le_div_iff₀ (mul_pos hsm_q hK_q) hD_q]
            linarith only [hcq]
          linarith only [hstep_m, hcd]
      refine ⟨hsK_pos, ?_, ?_, fun h => by omega, ?_, ?_⟩
      · have hden_pos : (0 : ℚ) < (K : ℚ) * cNum * epsDen := by positivity
        have hdiv_le : ((sDAt K D cNum cDen dPen epsNum epsDen k : ℕ) : ℚ) * ((K : ℚ) * cNum * epsDen) ≤
            ((K * cNum * epsDen - (dPen * (k + 1) * cDen * epsDen + epsNum * K * cNum) : ℕ) : ℚ) * D := by
          unfold sDAt
          have := Nat.div_mul_le_self ((K * cNum * epsDen - (dPen * (k + 1) * cDen * epsDen + epsNum * K * cNum)) * D) (K * cNum * epsDen)
          exact_mod_cast this
        rw [Nat.cast_sub hs0.le] at hdiv_le
        push_cast at hdiv_le
        have h_eq : 1 - (dPen : ℚ) * ((k + 1 : ℕ) : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen)) - (epsNum : ℚ) / epsDen =
            ((K : ℚ) * cNum * epsDen - ((dPen : ℚ) * (k + 1) * cDen * epsDen + (epsNum : ℚ) * K * cNum)) / ((K : ℚ) * cNum * epsDen) := by
          rw [Nat.cast_add, Nat.cast_one]
          exact s_frac_eq hK_q.ne' hcN_q.ne' hcD_q.ne' (by exact_mod_cast heD.ne')
        rw [h_eq, div_le_div_iff₀ hD_q hden_pos]
        linarith only [hdiv_le]
      · by_cases hu : useUnused = true
        · simp only [hu, ite_true, uDAt]
          have hc_le : k * cDen ≤ K * cNum := huP.le
          have hcm := cdiv_ge_mul ((K * cNum - k * cDen) * D) (K * cNum) (Nat.mul_pos hK hcN)
          have hcq : ((K * cNum - k * cDen : ℕ) : ℚ) * D ≤
              (K : ℚ) * cNum * (cdiv ((K * cNum - k * cDen) * D) (K * cNum) : ℚ) := by exact_mod_cast hcm
          rw [Nat.cast_sub hc_le] at hcq; push_cast at hcq
          have h_eq : 1 - (k : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen)) =
              ((K : ℚ) * cNum - (k : ℚ) * cDen) / ((K : ℚ) * cNum) := by
            field_simp [hK_q.ne', hcN_q.ne', hcD_q.ne']
          rw [h_eq, div_le_div_iff₀ (mul_pos hK_q hcN_q) hD_q]; linarith only [hcq]
        · simp [hu, uDAt, hD_q.ne']
      · intro _ hkne
        rcases hprev with h0 | ⟨hpU, hpS⟩
        · exact absurd h0 hkne
        · have hm_nat : prevU * sDAt K D cNum cDen dPen epsNum epsDen k ≤
              uDAt K D cNum cDen useUnused k * prevS := by
            simpa [sDAt, uDAt] using hmono.resolve_left hkne
          rw [hpU, hpS] at hm_nat
          have hs_p : (0 : ℚ) < sDAt K D cNum cDen dPen epsNum epsDen (k - 1) := by
            exact_mod_cast hs_prev (k - 1) (by omega)
          rw [div_le_div_iff₀ hs_p hsD_q]
          exact_mod_cast hm_nat
      · let pNum := tauNum * betaNum * cDen * (I_k * K * sDAt K D cNum cDen dPen epsNum epsDen k +
          (K - k) * uDAt K D cNum cDen useUnused k * D)
        let pDen := tauDen * betaDen * cNum * K * sDAt K D cNum cDen dPen epsNum epsDen k
        let pD := cdiv pNum pDen
        refine ⟨(pD : ℚ) / D, ?_, ?_, ?_⟩
        · have hpDen_pos : 0 < pDen := by
            dsimp [pDen]; exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos htD hbD) hcN) hK) hsK_pos
          have hp_cm := cdiv_ge_mul pNum pDen hpDen_pos
          have hp_q : (pNum : ℚ) ≤ (pDen : ℚ) * (pD : ℚ) := by exact_mod_cast hp_cm
          have hIb := hI_bound k le_rfl
          rw [← hI] at hIb
          have hLHS_le : ((tauNum : ℚ) / tauDen * ((betaNum : ℚ) / betaDen) / ((cNum : ℚ) / cDen)) *
              ((∑ r ∈ Finset.range k, (uDAt K D cNum cDen useUnused r : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen r : ℚ) / (K : ℚ)) +
                ((K - k : ℕ) : ℚ) * ((uDAt K D cNum cDen useUnused k : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen k : ℚ)) / (K : ℚ)) ≤
              ((tauNum : ℚ) / tauDen * ((betaNum : ℚ) / betaDen) / ((cNum : ℚ) / cDen)) *
              ((I_k : ℚ) / D + ((K - k : ℕ) : ℚ) * ((uDAt K D cNum cDen useUnused k : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen k : ℚ)) / (K : ℚ)) := by
            have hcoef : (0 : ℚ) ≤ (tauNum : ℚ) / tauDen * ((betaNum : ℚ) / betaDen) / ((cNum : ℚ) / cDen) := by positivity
            exact mul_le_mul_of_nonneg_left (add_le_add hIb le_rfl) hcoef
          refine hLHS_le.trans ?_
          have hpD_q : (pNum : ℚ) / ((pDen : ℚ) * D) ≤ (pD : ℚ) / D := by
            rw [div_le_div_iff₀ (mul_pos (by exact_mod_cast hpDen_pos) hD_q) hD_q]; nlinarith only [hp_q, hD_q]
          have h_eq : ((tauNum : ℚ) / tauDen * ((betaNum : ℚ) / betaDen) / ((cNum : ℚ) / cDen)) *
              ((I_k : ℚ) / D + ((K - k : ℕ) : ℚ) * ((uDAt K D cNum cDen useUnused k : ℚ) / (sDAt K D cNum cDen dPen epsNum epsDen k : ℚ)) / (K : ℚ)) =
              (pNum : ℚ) / ((pDen : ℚ) * D) := by
            dsimp only [pNum, pDen]; push_cast
            exact p_frac_eq (by exact_mod_cast htD.ne') (by exact_mod_cast hbD.ne')
              hcN_q.ne' hcD_q.ne' hK_q.ne' hsD_q.ne' hD_q.ne'
          rw [h_eq]; exact hpD_q
        · exact div_lt_div_of_pos_right (by exact_mod_cast (by simpa [pD, pNum, pDen, sDAt, uDAt] using hpLt : pD < sDAt K D cNum cDen dPen epsNum epsDen k)) hD_q
        · have hconv_q : (tauNum : ℚ) * (uDAt K D cNum cDen useUnused k : ℚ) * wNum * ((K - k : ℕ) : ℚ) * cDen * D ≤
              (sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) *
              ((sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) - (pD : ℚ)) *
              ((tauDen : ℚ) * wDen * K * cNum * aDiv) := by
            have hle_sp : pD ≤ sDAt K D cNum cDen dPen epsNum epsDen k :=
              by simpa [pD, pNum, pDen, sDAt, uDAt] using hpLt.le
            have hnat_q : ((tauNum * uDAt K D cNum cDen useUnused k * wNum * (K - k) * cDen * D : ℕ) : ℚ) ≤
                ((sDAt K D cNum cDen dPen epsNum epsDen k * (sDAt K D cNum cDen dPen epsNum epsDen k - pD) *
                  (tauDen * wDen * K * cNum * aDiv) : ℕ) : ℚ) := by
              exact_mod_cast (by simpa [pD, pNum, pDen, sDAt, uDAt] using hconv)
            calc (tauNum : ℚ) * (uDAt K D cNum cDen useUnused k : ℚ) * wNum * ((K - k : ℕ) : ℚ) * cDen * D
                = ((tauNum * uDAt K D cNum cDen useUnused k * wNum * (K - k) * cDen * D : ℕ) : ℚ) := by
                  simp only [Nat.cast_mul]
              _ ≤ ((sDAt K D cNum cDen dPen epsNum epsDen k * (sDAt K D cNum cDen dPen epsNum epsDen k - pD) *
                    (tauDen * wDen * K * cNum * aDiv) : ℕ) : ℚ) := hnat_q
              _ = _ := by simp only [Nat.cast_mul, Nat.cast_sub hle_sp]
          have hden_pos : (0 : ℚ) < (tauDen : ℚ) * wDen * K * cNum * aDiv := by positivity
          have htD_ne : (tauDen : ℚ) ≠ 0 := by exact_mod_cast htD.ne'
          have hwD_ne : (wDen : ℚ) ≠ 0 := by exact_mod_cast hwD.ne'
          have haD_ne : (aDiv : ℚ) ≠ 0 := by exact_mod_cast haD.ne'
          have h_eqL : ((tauNum : ℚ) / tauDen) * ((uDAt K D cNum cDen useUnused k : ℚ) / D) * ((wNum : ℚ) / wDen) *
              ((K - k : ℕ) : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen) * (aDiv : ℚ)) =
              ((tauNum : ℚ) * (uDAt K D cNum cDen useUnused k : ℚ) * wNum * ((K - k : ℕ) : ℚ) * cDen) /
              (D * ((tauDen : ℚ) * wDen * K * cNum * aDiv)) :=
            conv_frac_eq htD_ne hwD_ne haD_ne hD_q.ne' hK_q.ne' hcN_q.ne' hcD_q.ne'
          have h_eqR : ((sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) / D) *
              ((sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) / D - (pD : ℚ) / D) =
              ((sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) *
              ((sDAt K D cNum cDen dPen epsNum epsDen k : ℚ) - (pD : ℚ))) / (D * D) := by ring
          rw [h_eqL, h_eqR, div_le_div_iff₀ (mul_pos hD_q hden_pos) (mul_pos hD_q hD_q)]
          nlinarith only [hconv_q, hD_q]
    · have hlt : k + 1 ≤ j := by omega
      rcases hrest_ih j hlt hjK with ⟨h1, h2, h3, h4, h5, h6⟩
      refine ⟨h1, h2, h3, ?_, fun h => by omega, h6⟩
      intro _
      by_cases hj1 : j = k + 1
      · subst hj1; exact h5 rfl (by omega)
      · exact h4 (by omega)

/-! ### 7. Bridge from `consBinCheck` to `HasRainbow` (`t = 1`, finite `t`, and uniform `t ≥ T₀`) -/

/-- Base `t = 1` theorem: for ALL `d`-degenerate graphs with `k ≤ e` and `(d + 1) * e ≤ m`,
`HasRainbow c H` holds at `t = 1`. -/
theorem hasRainbow_consumption_t1 {n m k d : ℕ} (c : BalancedColoring n m 1)
    (hn : n = m * 1 + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : (d + 1) * H.edgeFinset.card ≤ m) :
    HasRainbow c H := by
  have he_le : H.edgeFinset.card ≤ m := by nlinarith
  refine hasRainbow_of_consumption_potential c hn le_rfl H (by omega)
    (fun _ => 1) (fun _ => 0) ?_ (fun _ => by simp) (fun _ => by norm_num) (fun _ => by norm_num) (fun _ => by simp)
  intro i _
  have hi_le : i.val ≤ H.edgeFinset.card := by omega
  have hde : backDeg H i * prevEdges H i.val ≤ d * H.edgeFinset.card :=
    Nat.mul_le_mul (hd i) (prevEdges_le_edges' H i.val)
  have hdm : d * H.edgeFinset.card + H.edgeFinset.card ≤ m := by linarith
  have hnat : 1 + i.val + backDeg H i * prevEdges H i.val ≤ n := by
    have hi_e : i.val ≤ H.edgeFinset.card := hi_le
    omega
  have hq : (1 : ℚ) + (i.val : ℚ) + (backDeg H i * prevEdges H i.val * 1 : ℚ) ≤ (n : ℚ) := by
    have hnat' : 1 + i.val + backDeg H i * prevEdges H i.val * 1 ≤ n := by simpa using hnat
    exact_mod_cast hnat'
  push_cast at hq ⊢; linarith

private lemma coeff_beta_le {d dPen betaNum betaDen : ℕ} {e m cQ : ℚ}
    (hbD : 0 < betaDen) (hd_pos : 0 < d) (he_pos : 0 < e) (hcQ_pos : 0 < cQ)
    (hbeta : ((d - 1 : ℕ) : ℚ) * (betaDen : ℚ) ≤ 2 * (betaNum : ℚ) * (if dPen = 1 then (d : ℚ) else 1))
    (hm_lb : cQ * (if dPen = 1 then (d : ℚ) * e else e) ≤ m) :
    ((d - 1 : ℕ) : ℚ) / 2 * e / m ≤ ((betaNum : ℚ) / betaDen) / cQ := by
  have hbD_q : (0 : ℚ) < betaDen := by exact_mod_cast hbD
  have hd_q : (0 : ℚ) < d := by exact_mod_cast hd_pos
  by_cases h1 : dPen = 1
  · rw [if_pos h1] at hbeta hm_lb
    have hbq : ((d - 1 : ℕ) : ℚ) / 2 ≤ ((betaNum : ℚ) / betaDen) * d := by
      rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 2),
          show ((betaNum : ℚ) / betaDen) * d * 2 = (2 * (betaNum : ℚ) * d) / betaDen by ring,
          le_div_iff₀ hbD_q]
      exact hbeta
    calc ((d - 1 : ℕ) : ℚ) / 2 * e / m
        ≤ (((betaNum : ℚ) / betaDen) * d) * e / (cQ * ((d : ℚ) * e)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hbq he_pos.le)
            (mul_pos hcQ_pos (mul_pos hd_q he_pos)) hm_lb
      _ = ((betaNum : ℚ) / betaDen) / cQ := by field_simp
  · rw [if_neg h1] at hbeta hm_lb
    have hbq : ((d - 1 : ℕ) : ℚ) / 2 ≤ (betaNum : ℚ) / betaDen := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hbD_q]; linarith only [hbeta]
    calc ((d - 1 : ℕ) : ℚ) / 2 * e / m
        ≤ ((betaNum : ℚ) / betaDen) * e / (cQ * e) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hbq he_pos.le)
            (mul_pos hcQ_pos he_pos) hm_lb
      _ = ((betaNum : ℚ) / betaDen) / cQ := by field_simp

private lemma g_ratio_le_ref {x y z p eps : ℚ}
    (_hy_nn : 0 ≤ y) (hyz : y ≤ z) (_hp_nn : 0 ≤ p) (_heps_nn : 0 ≤ eps)
    (hxp : x ≤ p + eps)
    (hsY_pos : 0 < 1 - p * y - eps * y) (hsZ_pos : 0 < 1 - p * z - eps * z) :
    (1 - x * y) / (1 - p * y - eps * y) ≤ (1 - x * z) / (1 - p * z - eps * z) := by
  rw [div_le_div_iff₀ hsY_pos hsZ_pos]
  have hdiff : (1 - x * y) * (1 - p * z - eps * z) - (1 - x * z) * (1 - p * y - eps * y) =
      (z - y) * (x - p - eps) := by ring
  nlinarith only [hdiff, hyz, hxp]

private lemma g_step_le_C {y invC K dPen b eps0 sCb uCb : ℚ} {useUnused : Bool}
    (hy_nn : 0 ≤ y) (hy_le : y ≤ invC) (hK_pos : 0 < K) (hb_nn : 0 ≤ b) (hbK : b ≤ K)
    (heps0_pos : 0 < eps0) (hd_nn : 0 ≤ dPen)
    (hd_ge1 : useUnused = true → 1 ≤ dPen)
    (hinvC_half : useUnused = true → invC ≤ 1 / 2)
    (hsC_pos : 0 < sCb)
    (hsC_le : sCb ≤ 1 - dPen * (b + 1) / K * invC - eps0 * invC)
    (huC_ge : (if useUnused = true then 1 - b / K * invC else 1) ≤ uCb) :
    (if useUnused = true then 1 - b / K * y else 1) / (1 - dPen * (b + 1) / K * y - eps0 * y) ≤ uCb / sCb := by
  have hsRef_pos : 0 < 1 - dPen * (b + 1) / K * invC - eps0 * invC := lt_of_lt_of_le hsC_pos hsC_le
  have hsY_pos : 0 < 1 - dPen * (b + 1) / K * y - eps0 * y := by
    have : (dPen * (b + 1) / K + eps0) * y ≤ (dPen * (b + 1) / K + eps0) * invC :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    linarith only [hsRef_pos, this]
  have hstep1 :
      (if useUnused = true then 1 - b / K * y else 1) / (1 - dPen * (b + 1) / K * y - eps0 * y) ≤
      (if useUnused = true then 1 - b / K * invC else 1) / (1 - dPen * (b + 1) / K * invC - eps0 * invC) := by
    cases hu : useUnused with
    | true =>
      have hd1 := hd_ge1 hu
      have hxp : b / K ≤ dPen * (b + 1) / K + eps0 := by
        have h1 : b / K ≤ (b + 1) / K := div_le_div_of_nonneg_right (by linarith) hK_pos.le
        have h2 : (b + 1) / K ≤ dPen * (b + 1) / K := div_le_div_of_nonneg_right (by nlinarith) hK_pos.le
        linarith only [h1, h2, heps0_pos]
      simpa using g_ratio_le_ref (x := b / K) (y := y) (z := invC)
        (p := dPen * (b + 1) / K) (eps := eps0) hy_nn hy_le (by positivity) heps0_pos.le hxp hsY_pos hsRef_pos
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      rw [div_le_div_iff₀ hsY_pos hsRef_pos]
      have : (dPen * (b + 1) / K + eps0) * y ≤ (dPen * (b + 1) / K + eps0) * invC :=
        mul_le_mul_of_nonneg_left hy_le (by positivity)
      linarith only [this]
  have huRef_nn : 0 ≤ (if useUnused = true then 1 - b / K * invC else 1) := by
    cases hu : useUnused with
    | true =>
      have hh := hinvC_half hu
      have h1 : b / K ≤ 1 := div_le_one_of_le₀ hbK hK_pos.le
      have h2 : b / K * invC ≤ 1 * (1 / 2) :=
        mul_le_mul h1 hh (le_trans hy_nn hy_le) (by norm_num)
      simp only [ite_true]; linarith only [h2]
    | false => norm_num
  exact hstep1.trans (div_le_div₀ (huRef_nn.trans huC_ge) huC_ge hsC_pos hsC_le)

private lemma g_ratio_mono_x {xa xb y dPen eps K : ℚ}
    (hd : 1 ≤ dPen) (hy_nn : 0 ≤ y) (hK_pos : 0 < K) (heps_nn : 0 ≤ eps)
    (hxab : xa ≤ xb)
    (hsA : 0 < 1 - dPen * (xa + 1) / K * y - eps * y)
    (hsB : 0 < 1 - dPen * (xb + 1) / K * y - eps * y) :
    (1 - xa / K * y) / (1 - dPen * (xa + 1) / K * y - eps * y) ≤
    (1 - xb / K * y) / (1 - dPen * (xb + 1) / K * y - eps * y) := by
  rw [div_le_div_iff₀ hsA hsB]
  let dt := (xb - xa) / K * y
  have hdt_nn : 0 ≤ dt := mul_nonneg (div_nonneg (by linarith) hK_pos.le) hy_nn
  have hdiff : (1 - xa / K * y) * (1 - dPen * (xb + 1) / K * y - eps * y) -
      (1 - xb / K * y) * (1 - dPen * (xa + 1) / K * y - eps * y) =
      dt * ((1 - dPen) - dPen * y / K - eps * y) := by dsimp [dt]; ring
  have hneg : (1 - dPen) - dPen * y / K - eps * y ≤ 0 := by
    have : 0 ≤ dPen * y / K := div_nonneg (mul_nonneg (by linarith) hy_nn) hK_pos.le
    have : 0 ≤ eps * y := mul_nonneg heps_nn hy_nn
    linarith
  nlinarith only [hdiff, hdt_nn, hneg]

private lemma s_avail_hi_term {i e m t T_lo aDiv d : ℕ} {dPen : ℕ} {eps0 y : ℚ}
    (hm_pos : 0 < m) (ht_pos : 0 < t) (hT_pos : 0 < T_lo) (haD_pos : 0 < aDiv)
    (hi_le : i ≤ e) (hT_le : T_lo ≤ t)
    (haDiv_ok : dPen = 1 → aDiv ≤ d) (haDiv_one : dPen ≠ 1 → aDiv = 1)
    (heps : eps0 = 1 / ((T_lo : ℚ) * aDiv))
    (hy_eq : y = (if dPen = 1 then (d : ℚ) * e else (e : ℚ)) / m) :
    (i : ℚ) / ((m : ℚ) * t) ≤ eps0 * y := by
  have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have ht_q : (0 : ℚ) < t := by exact_mod_cast ht_pos
  have hT_q : (0 : ℚ) < T_lo := by exact_mod_cast hT_pos
  have haD_q : (0 : ℚ) < aDiv := by exact_mod_cast haD_pos
  have hi_q : (i : ℚ) ≤ e := by exact_mod_cast hi_le
  have hT_le_q : (T_lo : ℚ) ≤ t := by exact_mod_cast hT_le
  let eEff : ℚ := if dPen = 1 then (d : ℚ) * e else (e : ℚ)
  have h1 : (aDiv : ℚ) * e ≤ eEff := by
    dsimp [eEff]; split_ifs with h1
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast haDiv_ok h1) (Nat.cast_nonneg e)
    · rw [haDiv_one h1]; simp
  have h2 : (T_lo : ℚ) * aDiv * e ≤ (t : ℚ) * eEff := by
    rw [mul_assoc]
    exact mul_le_mul hT_le_q h1 (mul_nonneg haD_q.le (Nat.cast_nonneg e)) ht_q.le
  rw [heps, hy_eq, show 1 / ((T_lo : ℚ) * aDiv) * (eEff / m) = eEff / ((T_lo : ℚ) * aDiv * m) by ring]
  rw [div_le_div_iff₀ (mul_pos hm_q ht_q) (mul_pos (mul_pos hT_q haD_q) hm_q)]
  have h3 : (i : ℚ) * ((T_lo : ℚ) * aDiv) ≤ (t : ℚ) * eEff :=
    (mul_le_mul_of_nonneg_right hi_q (mul_nonneg hT_q.le haD_q.le)).trans (by linarith only [h2])
  have h4 := mul_le_mul_of_nonneg_right h3 hm_q.le
  linarith only [h4]

private lemma u_bound_step {pe e m K : ℕ} {dPen d : ℕ} {useUnused : Bool} {y : ℚ}
    (he_pos : 0 < e) (hm_pos : 0 < m) (hK_pos : 0 < K) (hpe_le_m : pe ≤ m)
    (hu_ok : useUnused = true → dPen ≠ 1)
    (hy_eq : y = (if dPen = 1 then (d : ℚ) * e else (e : ℚ)) / m) :
    ((m - pe : ℕ) : ℚ) / m ≤ if useUnused = true then 1 - ((K * pe / e : ℕ) : ℚ) / K * y else 1 := by
  have he_q : (0 : ℚ) < e := by exact_mod_cast he_pos
  have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have hK_q : (0 : ℚ) < K := by exact_mod_cast hK_pos
  by_cases hu : useUnused = true
  · have hdp : dPen ≠ 1 := hu_ok hu
    rw [if_pos hu, hy_eq, if_neg hdp]
    have hx_ge : ((K * pe / e : ℕ) : ℚ) / K ≤ (pe : ℚ) / e := by
      rw [div_le_div_iff₀ hK_q he_q]
      exact_mod_cast (by have := Nat.div_mul_le_self (K * pe) e; nlinarith : K * pe / e * e ≤ pe * K)
    have hdiv_le : ((K * pe / e : ℕ) : ℚ) / K * ((e : ℚ) / m) ≤ (pe : ℚ) / m := by
      calc _ ≤ ((pe : ℚ) / e) * ((e : ℚ) / m) :=
            mul_le_mul_of_nonneg_right hx_ge (div_nonneg he_q.le hm_q.le)
        _ = (pe : ℚ) / m := by field_simp
    have hsub_eq : ((m - pe : ℕ) : ℚ) / m = 1 - (pe : ℚ) / m := by
      rw [Nat.cast_sub hpe_le_m]; field_simp
    linarith only [hsub_eq, hdiv_le]
  · rw [if_neg hu, div_le_one hm_q]; exact_mod_cast Nat.sub_le m pe

private lemma s_avail_step {bd pe e m n t i d dPen K : ℕ} {eps0 y : ℚ}
    (he_pos : 0 < e) (hm_pos : 0 < m) (ht_pos : 0 < t) (hK_pos : 0 < K)
    (hn : n = m * t + 1) (hbd : bd ≤ d) (hd_pen : dPen = 1 ∨ d ≤ dPen)
    (hy_eq : y = (if dPen = 1 then (d : ℚ) * e else (e : ℚ)) / m)
    (hi_term : (i : ℚ) / ((m : ℚ) * t) ≤ eps0 * y) :
    (m : ℚ) * t * (1 - (dPen : ℚ) * ((K * pe / e + 1 : ℕ) : ℚ) / K * y - eps0 * y) ≤
    (n : ℚ) - (i : ℚ) - (bd * pe * t : ℚ) := by
  have he_q : (0 : ℚ) < e := by exact_mod_cast he_pos
  have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have ht_q : (0 : ℚ) < t := by exact_mod_cast ht_pos
  have hK_q : (0 : ℚ) < K := by exact_mod_cast hK_pos
  have h1_nat : K * pe < e * (K * pe / e + 1) := by
    have hdm := Nat.div_add_mod (K * pe) e
    have hrm := Nat.mod_lt (K * pe) he_pos
    nlinarith
  have hx_le : (pe : ℚ) / e ≤ ((K * pe / e + 1 : ℕ) : ℚ) / K := by
    rw [div_le_div_iff₀ he_q hK_q]
    exact_mod_cast (by nlinarith [h1_nat] : pe * K ≤ (K * pe / e + 1) * e)
  have hbd_pen : (bd : ℚ) * (pe : ℚ) / m ≤ (dPen : ℚ) * ((K * pe / e + 1 : ℕ) : ℚ) / K * y := by
    have hbd_q : (bd : ℚ) ≤ d := by exact_mod_cast hbd
    by_cases h1 : dPen = 1
    · rw [hy_eq, if_pos h1, h1, Nat.cast_one, one_mul]
      calc (bd : ℚ) * pe / m
          ≤ (d : ℚ) * pe / m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hbd_q (Nat.cast_nonneg _)) hm_q.le
        _ = (pe : ℚ) / e * ((d : ℚ) * e / m) := by field_simp
        _ ≤ ((K * pe / e + 1 : ℕ) : ℚ) / K * ((d : ℚ) * e / m) :=
            mul_le_mul_of_nonneg_right hx_le (by positivity)
    · have hdd : (d : ℚ) ≤ dPen := by exact_mod_cast (hd_pen.resolve_left h1)
      rw [hy_eq, if_neg h1]
      calc (bd : ℚ) * pe / m
          ≤ (dPen : ℚ) * pe / m := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hbd_q.trans hdd) (Nat.cast_nonneg _)) hm_q.le
        _ = (dPen : ℚ) * ((pe : ℚ) / e) * ((e : ℚ) / m) := by field_simp
        _ ≤ (dPen : ℚ) * (((K * pe / e + 1 : ℕ) : ℚ) / K) * ((e : ℚ) / m) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _)) (by positivity)
        _ = (dPen : ℚ) * ((K * pe / e + 1 : ℕ) : ℚ) / K * ((e : ℚ) / m) := by ring
  have hfrac : 1 - (dPen : ℚ) * ((K * pe / e + 1 : ℕ) : ℚ) / K * y - eps0 * y ≤
      1 - (i : ℚ) / ((m : ℚ) * t) - (bd : ℚ) * (pe : ℚ) / m := by linarith only [hbd_pen, hi_term]
  have hmul := mul_le_mul_of_nonneg_left hfrac (show 0 ≤ (m : ℚ) * t by positivity)
  have hn_q : (n : ℚ) = (m : ℚ) * t + 1 := by exact_mod_cast hn
  have hR_eq : (m : ℚ) * t * (1 - (i : ℚ) / ((m : ℚ) * t) - (bd : ℚ) * (pe : ℚ) / m) =
      (m : ℚ) * t - (i : ℚ) - (bd * pe * t : ℚ) := by field_simp
  rw [hR_eq] at hmul; linarith only [hmul, hn_q]

private lemma consBin_conv_step {m t d dPen K bk aDiv pe bwi e : ℕ}
    {cQ wQ tauQ sYbk uYbk sCbk uCbk p Pi : ℚ} {useUnused : Bool}
    (hm_pos : 0 < m) (ht_pos : 0 < t) (hd_pos : 0 < d) (hK_pos : 0 < K) (he_pos : 0 < e) (haD_pos : 0 < aDiv)
    (hcQ_pos : 0 < cQ) (hwQ_nn : 0 ≤ wQ) (htauQ_nn : 0 ≤ tauQ)
    (hbK : bk < K) (hpe_lt : pe < e) (hbk_def : bk = K * pe / e)
    (hsY_pos : 0 < sYbk) (huY_nn : 0 ≤ uYbk) (hsC_sY : sCbk ≤ sYbk)
    (hP_le_p : Pi / ((m : ℚ) * t) ≤ p) (hp_lt_sC : p < sCbk)
    (hconv_b : tauQ * uCbk * wQ * ((K - bk : ℕ) : ℚ) / ((K : ℚ) * cQ * aDiv) ≤ sCbk * (sCbk - p))
    (htau_le : (t - 1 : ℚ) / t ≤ tauQ)
    (hbw_le : (bwi : ℚ) ≤ wQ * ((e - pe : ℕ) : ℚ))
    (hu_b : ((m - pe : ℕ) : ℚ) / m ≤ uYbk)
    (hcQ_ge_2_of_u : useUnused = true → 2 ≤ cQ)
    (hu_ok : useUnused = true → dPen ≠ 1)
    (haDiv_ok : dPen = 1 → aDiv ≤ d)
    (haDiv_one : dPen ≠ 1 → aDiv = 1)
    (hm_lb : cQ * (if dPen = 1 then (d : ℚ) * e else e) ≤ m)
    (huY_eq : uYbk = if useUnused = true then 1 - (bk : ℚ) / K * ((if dPen = 1 then (d : ℚ) * e else e) / m) else 1)
    (huc_b : (if useUnused = true then 1 - (bk : ℚ) / K / cQ else 1) ≤ uCbk) :
    (((m - pe : ℕ) : ℚ) * (t : ℚ) * (t - 1 : ℚ) * (bwi : ℚ)) ≤
      ((m : ℚ) * t * sYbk) * ((m : ℚ) * t * sYbk - Pi) := by
  have hm_q : (0 : ℚ) < m := by exact_mod_cast hm_pos
  have ht_q : (0 : ℚ) < t := by exact_mod_cast ht_pos
  have hd_q : (0 : ℚ) < d := by exact_mod_cast hd_pos
  have hK_q : (0 : ℚ) < K := by exact_mod_cast hK_pos
  have he_q : (0 : ℚ) < e := by exact_mod_cast he_pos
  have haD_q : (0 : ℚ) < aDiv := by exact_mod_cast haD_pos
  have hmt_pos : 0 < (m : ℚ) * t := mul_pos hm_q ht_q
  have hRHS_lb : sCbk * (sCbk - p) ≤ sYbk * (sYbk - Pi / ((m : ℚ) * t)) :=
    mul_le_mul hsC_sY (by linarith only [hsC_sY, hP_le_p]) (by linarith only [hp_lt_sC]) hsY_pos.le
  have hrem_le : ((e - pe : ℕ) : ℚ) / e ≤ ((K - bk : ℕ) : ℚ) / K := by
    have hbk_le : bk * e ≤ K * pe := by rw [hbk_def]; exact Nat.div_mul_le_self _ _
    have hnat : K * (e - pe) ≤ e * (K - bk) := by zify [hpe_lt.le, hbK.le, hbk_le]; linarith
    rw [div_le_div_iff₀ he_q hK_q]
    exact_mod_cast (by nlinarith [hnat] : (e - pe) * K ≤ (K - bk) * e)
  have hem_pos : 0 ≤ (e : ℚ) / m := div_nonneg he_q.le hm_q.le
  have hu_y_le_u_c : (e : ℚ) / m * uYbk ≤ (1 / cQ) * uCbk := by
    by_cases hu : useUnused = true
    · have hdp : dPen ≠ 1 := hu_ok hu
      rw [if_neg hdp] at hm_lb
      rw [if_pos hu, if_neg hdp] at huY_eq
      rw [if_pos hu] at huc_b
      have hy_le : (e : ℚ) / m ≤ 1 / cQ := by
        rw [div_le_div_iff₀ hm_q hcQ_pos]; linarith only [hm_lb]
      have h1 : (e : ℚ) / m * (1 - (bk : ℚ) / K * ((e : ℚ) / m)) ≤
          (1 / cQ) * (1 - (bk : ℚ) / K * (1 / cQ)) := by
        have hbk_le_1 : (bk : ℚ) / K ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hbK.le) hK_q.le
        have hhalf : 1 / cQ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (hcQ_ge_2_of_u hu)
        have hsum_le_1 : (e : ℚ) / m + 1 / cQ ≤ 1 := by linarith only [hy_le, hhalf]
        have hbk_nn : 0 ≤ (bk : ℚ) / K := div_nonneg (Nat.cast_nonneg bk) hK_q.le
        have h2y_le_1 : (bk : ℚ) / K * ((e : ℚ) / m + 1 / cQ) ≤ 1 := by
          nlinarith only [hbk_le_1, hsum_le_1, hbk_nn]
        nlinarith only [hy_le, h2y_le_1]
      rw [huY_eq]
      exact h1.trans (mul_le_mul_of_nonneg_left (by
        have : (bk : ℚ) / K * (1 / cQ) = (bk : ℚ) / K / cQ := by ring
        linarith only [huc_b, this]) (div_nonneg zero_le_one hcQ_pos.le))
    · rw [if_neg hu] at huY_eq huc_b
      rw [huY_eq, mul_one]
      have hem_le : (e : ℚ) / m ≤ 1 / cQ := by
        rw [div_le_div_iff₀ hm_q hcQ_pos]
        by_cases h1 : dPen = 1
        · rw [if_pos h1] at hm_lb
          have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast hd_pos
          have hde : (e : ℚ) ≤ (d : ℚ) * e := by nlinarith only [he_q, hd1]
          nlinarith only [hm_lb, hde, hcQ_pos]
        · rw [if_neg h1] at hm_lb; linarith only [hm_lb]
      exact hem_le.trans (by nlinarith only [huc_b, div_pos one_pos hcQ_pos])
  have ha_div_le : (e : ℚ) / m * uYbk ≤ (1 / (cQ * aDiv)) * uCbk := by
    by_cases h1 : dPen = 1
    · have ha_d : (aDiv : ℚ) ≤ d := by exact_mod_cast haDiv_ok h1
      have hu_f : useUnused = false := by cases hu : useUnused; rfl; exact absurd h1 (hu_ok hu)
      rw [hu_f] at huY_eq huc_b
      rw [if_neg (by decide)] at huY_eq huc_b
      rw [huY_eq, mul_one]
      rw [if_pos h1] at hm_lb
      have hle : (e : ℚ) / m ≤ 1 / (cQ * aDiv) := by
        rw [div_le_div_iff₀ hm_q (mul_pos hcQ_pos haD_q)]
        have h1' : (e : ℚ) * (cQ * aDiv) ≤ cQ * ((d : ℚ) * e) := calc
          (e : ℚ) * (cQ * aDiv) = (aDiv : ℚ) * (cQ * e) := by ring
          _ ≤ (d : ℚ) * (cQ * e) := mul_le_mul_of_nonneg_right ha_d (mul_nonneg hcQ_pos.le he_q.le)
          _ = cQ * ((d : ℚ) * e) := by ring
        linarith only [h1', hm_lb]
      exact hle.trans (by nlinarith only [huc_b, div_pos one_pos (mul_pos hcQ_pos haD_q)])
    · rw [haDiv_one h1, Nat.cast_one, mul_one]; exact hu_y_le_u_c
  have hLHS_ub : (((m - pe : ℕ) : ℚ) * (t : ℚ) * (t - 1 : ℚ) * (bwi : ℚ)) /
      (((m : ℚ) * t) * ((m : ℚ) * t)) ≤
      tauQ * uCbk * wQ * ((K - bk : ℕ) : ℚ) / ((K : ℚ) * cQ * aDiv) := by
    have h1 : (((m - pe : ℕ) : ℚ) * (t : ℚ) * (t - 1 : ℚ) * (bwi : ℚ)) /
        (((m : ℚ) * t) * ((m : ℚ) * t)) =
        ((t - 1 : ℚ) / t) * (((m - pe : ℕ) : ℚ) / m) * ((bwi : ℚ) / m) := by field_simp
    rw [h1]
    have hb1 : (bwi : ℚ) / m ≤ wQ * ((e : ℚ) / m) * (((K - bk : ℕ) : ℚ) / K) := by
      calc (bwi : ℚ) / m
          ≤ (wQ * ((e - pe : ℕ) : ℚ)) / m := div_le_div_of_nonneg_right hbw_le hm_q.le
        _ = wQ * ((e : ℚ) / m) * (((e - pe : ℕ) : ℚ) / e) := by field_simp
        _ ≤ wQ * ((e : ℚ) / m) * (((K - bk : ℕ) : ℚ) / K) :=
            mul_le_mul_of_nonneg_left hrem_le (mul_nonneg hwQ_nn hem_pos)
    have h2 : ((m - pe : ℕ) : ℚ) / m * ((bwi : ℚ) / m) ≤
        uYbk * (wQ * ((e : ℚ) / m) * (((K - bk : ℕ) : ℚ) / K)) :=
      mul_le_mul hu_b hb1 (div_nonneg (Nat.cast_nonneg bwi) hm_q.le) huY_nn
    have ht1_nn : 0 ≤ (t - 1 : ℚ) / t := by
      have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast ht_pos
      exact div_nonneg (by linarith) ht_q.le
    have h4 := mul_le_mul_of_nonneg_left h2 ht1_nn
    have h3 : ((t - 1 : ℚ) / t) * (uYbk * (wQ * ((e : ℚ) / m) * (((K - bk : ℕ) : ℚ) / K))) =
        (((t - 1 : ℚ) / t) * ((e : ℚ) / m * uYbk)) * (wQ * (((K - bk : ℕ) : ℚ) / K)) := by ring
    have hwK_nn : 0 ≤ wQ * (((K - bk : ℕ) : ℚ) / K) :=
      mul_nonneg hwQ_nn (div_nonneg (Nat.cast_nonneg _) hK_q.le)
    have h5 := mul_le_mul
      (mul_le_mul htau_le ha_div_le (mul_nonneg hem_pos huY_nn) htauQ_nn)
      (le_rfl : wQ * (((K - bk : ℕ) : ℚ) / K) ≤ _) hwK_nn
      (mul_nonneg htauQ_nn (le_trans (mul_nonneg hem_pos huY_nn) ha_div_le))
    have hcomb : (((t - 1 : ℚ) / t) * (((m - pe : ℕ) : ℚ) / m) * ((bwi : ℚ) / m)) ≤
        tauQ * (1 / (cQ * aDiv) * uCbk) * (wQ * (((K - bk : ℕ) : ℚ) / K)) := by
      have : ((t - 1 : ℚ) / t) * (((m - pe : ℕ) : ℚ) / m * ((bwi : ℚ) / m)) =
          ((t - 1 : ℚ) / t) * (((m - pe : ℕ) : ℚ) / m) * ((bwi : ℚ) / m) := by ring
      linarith only [h4, h3, h5, this]
    exact hcomb.trans_eq (by ring)
  have htotal := (hLHS_ub.trans hconv_b).trans hRHS_lb
  have hmt2_pos : 0 < ((m : ℚ) * t) * ((m : ℚ) * t) := mul_pos hmt_pos hmt_pos
  have hmul := mul_le_mul_of_nonneg_right htotal hmt2_pos.le
  rw [div_mul_cancel₀ _ hmt2_pos.ne'] at hmul
  have hR_eq : sYbk * (sYbk - Pi / ((m : ℚ) * t)) * (((m : ℚ) * t) * ((m : ℚ) * t)) =
      ((m : ℚ) * t * sYbk) * ((m : ℚ) * t * sYbk - Pi) := by field_simp [hmt_pos.ne']
  rw [hR_eq] at hmul; exact hmul

/-- Master bridge from a verified `consBinCheck` to `HasRainbow c H`.
Uses exact monotonicity in `y = e / m ≤ 1 / c` (1 line each for `g`, `p`, and `a_norm`). -/
theorem hasRainbow_of_consBinCheck {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 2 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ d) (hd2 : 2 ≤ d)
    (K D cNum cDen dPen betaNum betaDen wNum wDen T_lo tauNum tauDen aDiv : ℕ)
    (useUnused : Bool)
    (hT_lo : T_lo ≤ t) (hT_pos : 1 ≤ T_lo)
    (hc_ge_1 : cDen ≤ cNum)
    (hc_unused_ge_2 : useUnused = true → 2 * cDen ≤ cNum)
    (hc_lb : cNum * (if dPen = 1 then d * H.edgeFinset.card else H.edgeFinset.card) ≤ cDen * m)
    (hd_pen : dPen = 1 ∨ d ≤ dPen)
    (hbeta : ((d - 1 : ℕ) : ℚ) * (betaDen : ℚ) ≤ 2 * (betaNum : ℚ) * (if dPen = 1 then (d : ℚ) else 1))
    (hw : ((d - 1 : ℕ) : ℚ) * (wDen : ℚ) ≤ (wNum : ℚ) * (d : ℚ))
    (htau : (t - 1 : ℚ) * (tauDen : ℚ) ≤ (t : ℚ) * (tauNum : ℚ))
    (hu_ok : useUnused = true → dPen ≠ 1)
    (haDiv_ok : dPen = 1 → aDiv ≤ d)
    (haDiv_one : dPen ≠ 1 → aDiv = 1)
    (hchk : consBinCheck K D cNum cDen dPen betaNum betaDen wNum wDen cDen (T_lo * aDiv * cNum) tauNum tauDen aDiv useUnused = true) :
    HasRainbow c H := by
  by_cases he0 : H.edgeFinset.card = 0
  · have hk0 : k = 0 := by omega
    subst hk0
    exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, fun a => a.elim0⟩
  have he_pos : 1 ≤ H.edgeFinset.card := Nat.pos_of_ne_zero he0
  simp only [consBinCheck, Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨hK, hD, hcN, hcD, hbD, hwD, heD, htD, haD⟩, hloop⟩
  have hsound := consBinLoop_sound K D cNum cDen dPen betaNum betaDen wNum wDen cDen (T_lo * aDiv * cNum) tauNum tauDen aDiv
    useUnused hK hD hcN hcD hbD hwD heD htD haD K 0 0 1 0 (by omega) rfl (fun _ h => by omega) (Or.inl rfl) hloop
  let e := H.edgeFinset.card
  let cQ : ℚ := (cNum : ℚ) / cDen
  let betaQ : ℚ := (betaNum : ℚ) / betaDen
  let wQ : ℚ := (wNum : ℚ) / wDen
  let tauQ : ℚ := (tauNum : ℚ) / tauDen
  have hD_q : (0 : ℚ) < D := by exact_mod_cast hD
  have hK_q : (0 : ℚ) < K := by exact_mod_cast hK
  have hcN_q : (0 : ℚ) < cNum := by exact_mod_cast hcN
  have hcD_q : (0 : ℚ) < cDen := by exact_mod_cast hcD
  have hcQ_pos : 0 < cQ := div_pos hcN_q hcD_q
  have hcQ_ge_1 : (1 : ℚ) ≤ cQ := by
    dsimp [cQ]; rw [le_div_iff₀ hcD_q]; simpa using (by exact_mod_cast hc_ge_1 : (cDen : ℚ) ≤ cNum)
  have hcQ_ge_2_of_u : useUnused = true → (2 : ℚ) ≤ cQ := fun hu => by
    dsimp [cQ]; rw [le_div_iff₀ hcD_q]; exact_mod_cast hc_unused_ge_2 hu
  have he_q : (0 : ℚ) < e := by exact_mod_cast he_pos
  have ht_q : (0 : ℚ) < t := by exact_mod_cast (by omega : 0 < t)
  have hd_q : (0 : ℚ) < d := by exact_mod_cast (by omega : 0 < d)
  have hT_q : (0 : ℚ) < T_lo := by exact_mod_cast hT_pos
  have haD_q : (0 : ℚ) < aDiv := by exact_mod_cast haD
  have hT_le_t : (T_lo : ℚ) ≤ t := by exact_mod_cast hT_lo
  have hmul_den_pos : (0 : ℚ) < (T_lo : ℚ) * aDiv := mul_pos hT_q haD_q
  -- Actual normalized ratio y = (if dPen=1 then d*e else e) / m ≤ 1 / cQ
  let eEff : ℚ := if dPen = 1 then (d : ℚ) * e else (e : ℚ)
  have heEff_pos : 0 < eEff := by dsimp [eEff]; split_ifs <;> positivity
  have hm_lb : cQ * eEff ≤ (m : ℚ) := by
    have hq : (cNum : ℚ) * eEff ≤ (cDen : ℚ) * m := by
      dsimp [eEff]
      split_ifs with h1 <;> [simp only [h1, ite_true] at hc_lb; simp only [h1, ite_false] at hc_lb] <;> exact_mod_cast hc_lb
    dsimp [cQ]; rw [div_mul_eq_mul_div, div_le_iff₀ hcD_q]; linarith only [hq]
  have hm_pos_q : (0 : ℚ) < m := lt_of_lt_of_le (mul_pos hcQ_pos heEff_pos) hm_lb
  have hm_pos : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm_pos_q
    omega
  have hkn : k ≤ n := by
    have : k ≤ m := by
      have h1 : (e : ℚ) ≤ (m : ℚ) := by
        dsimp [eEff] at hm_lb
        by_cases hdp1 : dPen = 1
        · simp only [hdp1, ite_true] at hm_lb
          have hd_ge1 : (1 : ℚ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          have h1' : (e : ℚ) ≤ (d : ℚ) * e := by nlinarith only [he_q, hd_ge1]
          nlinarith only [hm_lb, h1', hcQ_ge_1]
        · simp only [hdp1, ite_false] at hm_lb
          have : 1 * (e : ℚ) ≤ cQ * e := by nlinarith only [hcQ_ge_1, he_q]
          linarith only [this, hm_lb]
      exact_mod_cast ((by exact_mod_cast hke : (k : ℚ) ≤ e).trans h1)
    nlinarith
  let y : ℚ := eEff / (m : ℚ)
  have hy_pos : 0 < y := div_pos heEff_pos hm_pos_q
  have hy_le : y ≤ 1 / cQ := by
    dsimp [y]; rw [div_le_div_iff₀ hm_pos_q hcQ_pos]; linarith only [hm_lb]
  -- Define actual per-bin bounds sY(b), uY(b), gY(b) at actual y, and reference sC(b), uC(b), gC(b) at 1/cQ
  let eps0 : ℚ := 1 / ((T_lo : ℚ) * aDiv)
  have heps0_pos : 0 < eps0 := div_pos one_pos hmul_den_pos
  let sY (b : ℕ) : ℚ := 1 - (dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / K * y - eps0 * y
  let uY (b : ℕ) : ℚ := if useUnused then 1 - (b : ℚ) / K * y else 1
  let gY (b : ℕ) : ℚ := uY b / sY b
  let sC (b : ℕ) : ℚ := (sDAt K D cNum cDen dPen cDen (T_lo * aDiv * cNum) b : ℚ) / D
  let uC (b : ℕ) : ℚ := (uDAt K D cNum cDen useUnused b : ℚ) / D
  let gC (b : ℕ) : ℚ := (uDAt K D cNum cDen useUnused b : ℚ) / (sDAt K D cNum cDen dPen cDen (T_lo * aDiv * cNum) b : ℚ)
  have hgC_eq : ∀ b, gC b = uC b / sC b := fun b => by
    dsimp [gC, uC, sC]; field_simp [hD_q.ne']
  have hsC_pos : ∀ b, b < K → 0 < sC b := fun b hbK =>
    div_pos (by exact_mod_cast (hsound b (Nat.zero_le _) hbK).1) hD_q
  have hsC_le_sY : ∀ b, b < K → sC b ≤ sY b := fun b hbK => by
    have h1 := (hsound b (Nat.zero_le _) hbK).2.1
    have heps_eq : (cDen : ℚ) / ((T_lo * aDiv * cNum : ℕ) : ℚ) = eps0 * (1 / cQ) := by
      dsimp [eps0, cQ]; push_cast
      field_simp [hT_q.ne', haD_q.ne', hcN_q.ne', hcD_q.ne']
    have hterm_eq : (dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / ((K : ℚ) * cQ) =
        (dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / K * (1 / cQ) := by ring
    have hmono_y : ((dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / K + eps0) * y ≤
        ((dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / K + eps0) * (1 / cQ) :=
      mul_le_mul_of_nonneg_left hy_le (by positivity)
    dsimp [sC, sY]; dsimp [cQ] at heps_eq hterm_eq hmono_y
    linarith only [h1, heps_eq, hterm_eq, hmono_y]
  have hsY_pos : ∀ b, b < K → 0 < sY b := fun b hbK => lt_of_lt_of_le (hsC_pos b hbK) (hsC_le_sY b hbK)
  have huY_nn : ∀ b, b < K → 0 ≤ uY b := fun b hbK => by
    dsimp [uY]; split_ifs with hu
    · have : (b : ℚ) / K * y ≤ 1 * (1 / 2) :=
        mul_le_mul (div_le_one_of_le₀ (by exact_mod_cast hbK.le) hK_q.le)
          (hy_le.trans (one_div_le_one_div_of_le (by norm_num) (hcQ_ge_2_of_u hu))) hy_pos.le (by norm_num)
      linarith only [this]
    · norm_num
  -- KEY 1-LINE MONOTONICITY IN y: gY(b) ≤ gC(b) for ALL y ≤ 1/cQ!
  have hgY_le_gC : ∀ b, b < K → gY b ≤ gC b := fun b hbK => by
    rw [hgC_eq]
    have hsc := (hsound b (Nat.zero_le _) hbK).2.1
    have huc := (hsound b (Nat.zero_le _) hbK).2.2.1
    have heps_eq : (cDen : ℚ) / ((T_lo * aDiv * cNum : ℕ) : ℚ) = eps0 * (1 / cQ) := by
      dsimp [eps0, cQ]; push_cast
      field_simp [hT_q.ne', haD_q.ne', hcN_q.ne', hcD_q.ne']
    have hsC_le : sC b ≤ 1 - (dPen : ℚ) * ((b : ℚ) + 1) / K * (1 / cQ) - eps0 * (1 / cQ) := by
      have : (dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen)) =
          (dPen : ℚ) * ((b : ℚ) + 1) / K * (1 / ((cNum : ℚ) / cDen)) := by push_cast; ring
      dsimp [sC]; dsimp [cQ] at heps_eq ⊢; linarith only [hsc, heps_eq, this]
    have huC_ge : (if useUnused = true then 1 - (b : ℚ) / K * (1 / cQ) else 1) ≤ uC b := by
      have hrew : (b : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen)) =
          (b : ℚ) / K * (1 / ((cNum : ℚ) / cDen)) := by ring
      dsimp [uC]; dsimp [cQ] at ⊢
      by_cases hu : useUnused = true
      · rw [if_pos hu]; rw [if_pos hu] at huc; rw [← hrew]; exact huc
      · rw [if_neg hu]; rw [if_neg hu] at huc; exact huc
    have h := g_step_le_C hy_pos.le hy_le hK_q (Nat.cast_nonneg b) (by exact_mod_cast hbK.le)
      heps0_pos (Nat.cast_nonneg dPen)
      (fun hu => by rcases hd_pen with h1 | hle; exact absurd h1 (hu_ok hu); exact_mod_cast (by omega : 1 ≤ dPen))
      (fun hu => one_div_le_one_div_of_le (by norm_num) (hcQ_ge_2_of_u hu))
      (hsC_pos b hbK) hsC_le huC_ge
    simpa only [gY, uY, sY, Nat.cast_add, Nat.cast_one] using h
  -- Monotonicity of gY in b
  have hgY_mono : ∀ a b, a ≤ b → b < K → gY a ≤ gY b := by
    intro a b hab hbK
    have haK : a < K := lt_of_le_of_lt hab hbK
    by_cases hu : useUnused = true
    · have hd_ge1 : (1 : ℚ) ≤ dPen := by
        rcases hd_pen with h1 | hle
        · exact absurd h1 (hu_ok hu)
        · exact_mod_cast (by omega : 1 ≤ dPen)
      have hsYa : 0 < 1 - (dPen : ℚ) * ((a : ℚ) + 1) / K * y - eps0 * y := by
        have := hsY_pos a haK; dsimp only [sY] at this; rwa [Nat.cast_add, Nat.cast_one] at this
      have hsYb : 0 < 1 - (dPen : ℚ) * ((b : ℚ) + 1) / K * y - eps0 * y := by
        have := hsY_pos b hbK; dsimp only [sY] at this; rwa [Nat.cast_add, Nat.cast_one] at this
      have heq_a : gY a = (1 - (a : ℚ) / K * y) / (1 - (dPen : ℚ) * ((a : ℚ) + 1) / K * y - eps0 * y) := by
        dsimp only [gY, uY, sY]; rw [if_pos hu, Nat.cast_add, Nat.cast_one]
      have heq_b : gY b = (1 - (b : ℚ) / K * y) / (1 - (dPen : ℚ) * ((b : ℚ) + 1) / K * y - eps0 * y) := by
        dsimp only [gY, uY, sY]; rw [if_pos hu, Nat.cast_add, Nat.cast_one]
      rw [heq_a, heq_b]
      exact g_ratio_mono_x hd_ge1 hy_pos.le hK_q heps0_pos.le (by exact_mod_cast hab) hsYa hsYb
    · have heq_a : gY a = 1 / sY a := by dsimp only [gY, uY]; rw [if_neg hu]
      have heq_b : gY b = 1 / sY b := by dsimp only [gY, uY]; rw [if_neg hu]
      rw [heq_a, heq_b]
      refine one_div_le_one_div_of_le (hsY_pos b hbK) ?_
      dsimp only [sY]
      have h1 : (dPen : ℚ) * ((a + 1 : ℕ) : ℚ) / K ≤ (dPen : ℚ) * ((b + 1 : ℕ) : ℚ) / K :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.succ_le_succ hab) (Nat.cast_nonneg dPen)) hK_q.le
      nlinarith only [h1, hy_pos]
  -- Wait: rewrite the 3-line gY_mono cleanly using exact identity!
  have _ := hgY_mono
  -- Instantiate S and P at actual y!
  let S (i : Fin k) : ℚ := (m : ℚ) * t * sY (K * prevEdges H i.val / e)
  let P (i : Fin k) : ℚ := (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
    (birthWt H j : ℚ) * ((m - prevEdges H j.val : ℕ) : ℚ) * (t : ℚ) / S j
  have hbin_lt : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 → K * prevEdges H i.val / e < K := fun i ha =>
    (Nat.div_lt_iff_lt_mul he_pos).mpr (Nat.mul_lt_mul_of_pos_left (prevEdges_lt_of_active H ha) hK)
  have hS_pos : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 → 0 < S i := fun i ha => by
    dsimp [S]; have := hsY_pos (K * prevEdges H i.val / e) (hbin_lt i ha); positivity
  have hS_def : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 →
      S i ≤ (n : ℚ) - (i.val : ℚ) - (backDeg H i * prevEdges H i.val * t : ℚ) := by
    intro i _
    have hi_term : (i.val : ℚ) / ((m : ℚ) * t) ≤ eps0 * y :=
      s_avail_hi_term hm_pos (by omega) hT_pos haD (by omega : i.val ≤ e) hT_lo haDiv_ok haDiv_one rfl rfl
    exact s_avail_step he_pos hm_pos (by omega) hK hn (hd i) hd_pen rfl hi_term
  have hu_bound : ∀ j : Fin k, backDeg H j ≠ 0 ∨ birthWt H j ≠ 0 →
      ((m - prevEdges H j.val : ℕ) : ℚ) / m ≤ uY (K * prevEdges H j.val / e) := fun j _ => by
    have he_le_m : e ≤ m := by
      have h1 : (e : ℚ) ≤ (m : ℚ) := by
        dsimp [eEff] at hm_lb
        by_cases hdp1 : dPen = 1
        · rw [if_pos hdp1] at hm_lb
          have hd1 : (1 : ℚ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
          have hde : (e : ℚ) ≤ (d : ℚ) * e := by nlinarith only [he_q, hd1]
          nlinarith only [hm_lb, hde, hcQ_ge_1]
        · rw [if_neg hdp1] at hm_lb; nlinarith only [hm_lb, he_q, hcQ_ge_1]
      exact_mod_cast h1
    exact u_bound_step he_pos hm_pos hK ((prevEdges_le_edges' H j.val).trans he_le_m) hu_ok rfl
  -- Bound P i / (m * t) ≤ p_i using abel_birthWt_weighted_le + mono_bin_sum_cancel_le + hgY_le_gC!
  have hP_bound : ∀ i : Fin k, backDeg H i ≠ 0 ∨ birthWt H i ≠ 0 →
      let bk := K * prevEdges H i.val / e
      P i / ((m : ℚ) * t) ≤
        (tauQ * betaQ / cQ) * ((∑ r ∈ Finset.range bk, gC r / (K : ℚ)) +
          ((K - bk : ℕ) : ℚ) * gC bk / (K : ℚ)) := by
    intro i ha bk
    have hbK : bk < K := hbin_lt i ha
    have htau_le : (t - 1 : ℚ) / t ≤ tauQ := by
      dsimp [tauQ]; rw [div_le_div_iff₀ ht_q (by exact_mod_cast htD)]; linarith only [htau]
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
        (birthWt H j : ℚ) * (((m - prevEdges H j.val : ℕ) : ℚ) / m) / sY (K * prevEdges H j.val / e) ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
        (birthWt H j : ℚ) * gY (K * prevEdges H j.val / e) := by
      refine Finset.sum_le_sum fun j hj => ?_
      by_cases hj0 : birthWt H j = 0
      · simp [hj0]
      · have hja : backDeg H j ≠ 0 ∨ birthWt H j ≠ 0 := Or.inr hj0
        dsimp [gY]
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hu_bound j hja) (hsY_pos _ (hbin_lt j hja)).le) (Nat.cast_nonneg _)
    have hP_eq : P i / ((m : ℚ) * t) =
        ((t - 1 : ℚ) / t) * ((1 : ℚ) / m) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
          (birthWt H j : ℚ) * (((m - prevEdges H j.val : ℕ) : ℚ) / m) / sY (K * prevEdges H j.val / e) := by
      dsimp only [P, S]
      rw [mul_div_assoc, div_eq_mul_inv (∑ j ∈ _, _), Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj0 : birthWt H j = 0
      · simp [hj0]
      · have hs_ne : sY (K * prevEdges H j.val / e) ≠ 0 := (hsY_pos _ (hbin_lt j (Or.inr hj0))).ne'
        field_simp [hm_pos_q.ne', ht_q.ne', hs_ne]
    rw [hP_eq]
    by_cases hi0 : i.val = 0
    · have hem : Finset.univ.filter (fun j : Fin k => j.val < i.val) = ∅ := by ext j; simp [hi0]
      rw [hem]; simp only [Finset.sum_empty, mul_zero]
      have hterm_nn : ∀ r ∈ Finset.range bk, 0 ≤ gC r / (K : ℚ) := fun r _ =>
        div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hK_q.le
      have hsum_nn := Finset.sum_nonneg hterm_nn
      have hgbk_nn : 0 ≤ gC bk := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hcoef_nn : 0 ≤ tauQ * betaQ / cQ :=
        div_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hcQ_pos.le
      exact mul_nonneg hcoef_nn (add_nonneg hsum_nn (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hgbk_nn) hK_q.le))
    · -- Clamp gY to K-1 so it is globally monotone on ℕ
      let gNat (x : ℕ) : ℚ := gY (min (K - 1) (K * prevEdges H x / e))
      have hgNat_nn : ∀ x, 0 ≤ gNat x := fun x =>
        div_nonneg (huY_nn _ (by omega)) (hsY_pos _ (by omega)).le
      have hgNat_mono : Monotone gNat := fun x1 x2 h12 =>
        hgY_mono _ _ (min_le_min_left _ (Nat.div_le_div_right (Nat.mul_le_mul_left K (prevEdges_mono' H h12)))) (by omega)
      have habel := abel_birthWt_weighted_le H hd gNat hgNat_nn hgNat_mono (by omega : 1 ≤ i.val)
      have hsum_eq_gNat : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
          (birthWt H j : ℚ) * gY (K * prevEdges H j.val / e) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
          (birthWt H j : ℚ) * gNat j.val := by
        refine Finset.sum_congr rfl fun j hj => ?_
        by_cases hj0 : birthWt H j = 0
        · simp [hj0]
        · have hjK := hbin_lt j (Or.inr hj0)
          dsimp [gNat]; rw [Nat.min_eq_right (by omega)]
      have hgi1_le : gNat (i.val - 1) ≤ gY bk :=
        hgY_mono _ _ ((min_le_right _ _).trans (Nat.div_le_div_right (Nat.mul_le_mul_left K (prevEdges_mono' H (by omega))))) hbK
      have hsum_l_le : ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i.val),
          (backDeg H l : ℚ) * gNat l.val ≤
          ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i.val),
          (backDeg H l : ℚ) * gY (K * prevEdges H l.val / e) := by
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl0 : backDeg H l = 0
        · simp [hl0]
        · have hlK := hbin_lt l (Or.inl hl0)
          dsimp [gNat]; rw [Nat.min_eq_right (by omega)]
      have hcancel := mono_bin_sum_cancel_le H hK he_pos gY
        (fun b hb => div_nonneg (huY_nn b hb) (hsY_pos b hb).le) hgY_mono (prevEdges_lt_of_active H ha)
      have hcomb_Y : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
          (birthWt H j : ℚ) * gY (K * prevEdges H j.val / e) ≤
          ((d - 1 : ℕ) : ℚ) / 2 * (e : ℚ) *
          ((∑ r ∈ Finset.range bk, gY r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gY bk / (K : ℚ)) := by
        have hdm1 : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by exact_mod_cast (by omega : ((d - 1 : ℕ) : ℤ) = (d : ℤ) - 1)
        have h2 : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
            (birthWt H j : ℚ) * gY (K * prevEdges H j.val / e) ≤
            ((d - 1 : ℕ) : ℚ) * ((e : ℚ) * ((∑ r ∈ Finset.range bk, gY r / (K : ℚ)) +
              ((K - bk : ℕ) : ℚ) * gY bk / (K : ℚ))) := by
          rw [hsum_eq_gNat, hdm1]
          have h1 : (((e - prevEdges H i.val : ℕ) : ℚ) * gNat (i.val - 1) +
              ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i.val), (backDeg H l : ℚ) * gNat l.val) ≤
              (((e - prevEdges H i.val : ℕ) : ℚ) * gY bk +
              ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i.val), (backDeg H l : ℚ) * gY (K * prevEdges H l.val / e)) :=
            add_le_add (mul_le_mul_of_nonneg_left hgi1_le (Nat.cast_nonneg _)) hsum_l_le
          exact habel.trans ((mul_le_mul_of_nonneg_left h1 (by linarith)).trans (mul_le_mul_of_nonneg_left hcancel (by linarith)))
        linarith only [h2]
      have hcomb_C : ((∑ r ∈ Finset.range bk, gY r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gY bk / (K : ℚ)) ≤
          ((∑ r ∈ Finset.range bk, gC r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gC bk / (K : ℚ)) :=
        add_le_add
          (Finset.sum_le_sum fun r hr => div_le_div_of_nonneg_right (hgY_le_gC r (lt_trans (mem_range.mp hr) hbK)) hK_q.le)
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hgY_le_gC bk hbK) (Nat.cast_nonneg _)) hK_q.le)
      have hcoeff : ((d - 1 : ℕ) : ℚ) / 2 * (e : ℚ) / m ≤ betaQ / cQ :=
        coeff_beta_le hbD (by omega) he_q hcQ_pos hbeta hm_lb
      have hsum_nn : 0 ≤ (∑ r ∈ Finset.range bk, gC r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gC bk / (K : ℚ) :=
        add_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hK_q.le)
          (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) hK_q.le)
      have hdm1_nn : (0 : ℚ) ≤ ((d - 1 : ℕ) : ℚ) / 2 * (e : ℚ) :=
        mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by norm_num)) he_q.le
      have h1 := hsum_le.trans (hcomb_Y.trans (mul_le_mul_of_nonneg_left hcomb_C hdm1_nn))
      have h2 : ((t - 1 : ℚ) / t) * ((1 : ℚ) / m) *
          (((d - 1 : ℕ) : ℚ) / 2 * (e : ℚ) *
            ((∑ r ∈ Finset.range bk, gC r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gC bk / (K : ℚ))) =
          ((t - 1 : ℚ) / t) * (((d - 1 : ℕ) : ℚ) / 2 * (e : ℚ) / m) *
          ((∑ r ∈ Finset.range bk, gC r / (K : ℚ)) + ((K - bk : ℕ) : ℚ) * gC bk / (K : ℚ)) := by ring
      have ht1_nn : (0 : ℚ) ≤ (t - 1 : ℚ) / t := by
        have ht1 : (1 : ℚ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
        exact div_nonneg (by linarith) ht_q.le
      have htauQ_nn : (0 : ℚ) ≤ tauQ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg ht1_nn (div_nonneg zero_le_one hm_pos_q.le))
      refine h3.trans ?_
      rw [h2]
      have hgoal := mul_le_mul_of_nonneg_right
        (mul_le_mul htau_le hcoeff (div_nonneg hdm1_nn hm_pos_q.le) htauQ_nn) hsum_nn
      rw [mul_div_assoc tauQ betaQ cQ]
      exact hgoal
  refine hasRainbow_of_consumption_potential c hn (by omega) H hkn S P hS_def (fun _ => rfl) ?_ hS_pos ?_
  · -- P i < S i
    intro i ha
    let bk := K * prevEdges H i.val / e
    have hbK : bk < K := hbin_lt i ha
    rcases (hsound bk (Nat.zero_le _) hbK).2.2.2.2.2 with ⟨p, hp_lb, hp_lt_sC, _⟩
    have hPb := hP_bound i ha
    have hmt_pos : 0 < (m : ℚ) * t := mul_pos hm_pos_q ht_q
    have hP_lt_sC : P i / ((m : ℚ) * t) < sC bk := (hPb.trans hp_lb).trans_lt hp_lt_sC
    have hsC_sY := hsC_le_sY bk hbK
    rw [div_lt_iff₀ hmt_pos] at hP_lt_sC
    dsimp [S]
    nlinarith only [hP_lt_sC, hsC_sY, hmt_pos]
  · -- convexity step: A_i ≤ S_i * (S_i - P_i)
    intro i ha
    let bk := K * prevEdges H i.val / e
    have hbK : bk < K := hbin_lt i ha
    rcases (hsound bk (Nat.zero_le _) hbK).2.2.2.2.2 with ⟨p, hp_lb, hp_lt_sC, hconv_b⟩
    have huc_raw := (hsound bk (Nat.zero_le _) hbK).2.2.1
    have huc_b : (if useUnused = true then 1 - (bk : ℚ) / K / cQ else 1) ≤ uC bk := by
      have hrew : (bk : ℚ) / ((K : ℚ) * ((cNum : ℚ) / cDen)) = (bk : ℚ) / K / ((cNum : ℚ) / cDen) := by ring
      dsimp only [uC, cQ] at huc_raw ⊢
      by_cases hu : useUnused = true
      · rw [if_pos hu] at huc_raw ⊢; rw [← hrew]; exact huc_raw
      · rw [if_neg hu] at huc_raw ⊢; exact huc_raw
    have htau_le : (t - 1 : ℚ) / t ≤ tauQ := by
      dsimp [tauQ]; rw [div_le_div_iff₀ ht_q (by exact_mod_cast htD)]; linarith only [htau]
    have hbw_le : (birthWt H i : ℚ) ≤ wQ * ((e - prevEdges H i.val : ℕ) : ℚ) := by
      have hq : (d : ℚ) * birthWt H i ≤ ((d - 1 : ℕ) : ℚ) * ((e - prevEdges H i.val : ℕ) : ℚ) := by
        exact_mod_cast birthWt_single_le H hd i
      have hwq : ((d - 1 : ℕ) : ℚ) / d ≤ wQ := by
        dsimp [wQ]; rw [div_le_div_iff₀ hd_q (by exact_mod_cast hwD)]; exact hw
      have h1 : (birthWt H i : ℚ) ≤ ((d - 1 : ℕ) : ℚ) / d * ((e - prevEdges H i.val : ℕ) : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hd_q]; linarith only [hq]
      exact h1.trans (mul_le_mul_of_nonneg_right hwq (Nat.cast_nonneg _))
    exact consBin_conv_step hm_pos (by omega) (by omega) hK he_pos haD
      hcQ_pos (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      hbK (prevEdges_lt_of_active H ha) rfl
      (hsY_pos bk hbK) (huY_nn bk hbK) (hsC_le_sY bk hbK)
      ((hP_bound i ha).trans hp_lb) hp_lt_sC hconv_b
      htau_le hbw_le (hu_bound i ha)
      hcQ_ge_2_of_u hu_ok haDiv_ok haDiv_one hm_lb rfl huc_b

/-! ### 8. Five Headline Zero-Exception Theorems (ALL `t ≥ 1`, `k ≤ e`) -/

private lemma tau_unif_le (t T : ℕ) (_hT : 1 ≤ T) : (t - 1 : ℚ) * (1 : ℚ) ≤ (t : ℚ) * (1 : ℚ) := by linarith
private lemma tau_exact_le (t : ℕ) : (t - 1 : ℚ) * (t : ℚ) ≤ (t : ℚ) * ((t - 1 : ℕ) : ℚ) := by
  by_cases h : 1 ≤ t
  · have : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by exact_mod_cast (by omega : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1)
    rw [this]; ring_nf; rfl
  · have ht0 : t = 0 := by omega
    simp [ht0]

/-- **Headline 1 (General `d ≥ 2`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 1.89 d e` (vs v2.5 `2.7275 d e`, `-30.7%`). -/
theorem hasRainbow_consumption_general_189 {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 189 * d * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1
    exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 50 100000 189 100 1 1 2 1 1 100 (T_lo * 2 * 189) tauN tauD 2 false = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd hd2 50 100000 189 100 1 1 2 1 1 T_lo tauN tauD 2 false
      hTl hTp (by norm_num) (fun h => by cases h) (by simpa [mul_assoc] using hm) (Or.inl rfl)
      (by have h1 : ((d - 1 : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          change ((d - 1 : ℕ) : ℚ) * 2 ≤ 2 * 1 * (d : ℚ); linarith)
      (by have h1 : ((d - 1 : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          change ((d - 1 : ℕ) : ℚ) * 1 ≤ 1 * (d : ℚ); linarith)
      htau (fun h => by cases h) (fun _ => hd2) (fun h => absurd rfl h) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | 5 => exact hrun 5 4 5 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 6 => exact hrun 6 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Headline 2 (`d ≤ 2`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 3.01 e` (vs v2.5 `3.8052 e`, `-20.9%`). -/
theorem hasRainbow_consumption_2deg_301 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 301 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 50 100000 301 100 2 1 2 1 2 100 (T_lo * 1 * 301) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd le_rfl 50 100000 301 100 2 1 2 1 2 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | 5 => exact hrun 5 4 5 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 6 => exact hrun 6 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Headline 3 (`d ≤ 3`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 4.71 e` (vs v2.5 `6.4650 e`, `-27.1%`). -/
theorem hasRainbow_consumption_3deg_471 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 3)
    (hm : 471 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 50 100000 471 100 3 2 2 2 3 100 (T_lo * 1 * 471) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 50 100000 471 100 3 2 2 2 3 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | 5 => exact hrun 5 4 5 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 6 => exact hrun 6 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Headline 4 (`d ≤ 4`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 6.46 e` (vs v2.5 `9.1852 e`, `-29.7%`). -/
theorem hasRainbow_consumption_4deg_646 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 4)
    (hm : 646 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 50 100000 646 100 4 3 2 3 4 100 (T_lo * 1 * 646) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 50 100000 646 100 4 3 2 3 4 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | 5 => exact hrun 5 4 5 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 6 => exact hrun 6 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Headline 5 (PLANAR `d ≤ 5`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 8.21 e` (vs v2.5 `11.9085 e`, `-31.1%`!). -/
theorem hasRainbow_consumption_planar_821 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 821 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 50 100000 821 100 5 4 2 4 5 100 (T_lo * 1 * 821) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 50 100000 821 100 5 4 2 4 5 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | 5 => exact hrun 5 4 5 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 6 => exact hrun 6 1 1 (by omega) (by omega) (by linarith) (by decide)

/-! ### 9. Upgraded Sharp Pure-Kernel Headlines (Chunked `τ` Certificates) -/

private lemma tau_chunk_le {t hi : ℕ} (_ht : 1 ≤ t) (hhi : 1 ≤ hi) (hle : t ≤ hi) :
    (t - 1 : ℚ) * (hi : ℚ) ≤ (t : ℚ) * ((hi - 1 : ℕ) : ℚ) := by
  have h1 : ((hi - 1 : ℕ) : ℚ) = (hi : ℚ) - 1 := by
    exact_mod_cast (by omega : ((hi - 1 : ℕ) : ℤ) = (hi : ℤ) - 1)
  rw [h1]; nlinarith [show (t : ℚ) ≤ hi by exact_mod_cast hle]

/-- **Upgraded Headline 1 (General `d ≥ 2`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 1.78 d e` (`-34.7%` vs v2.5 `2.7275 d e`). -/
theorem hasRainbow_consumption_general_178 {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 178 * d * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 100 100000 178 100 1 1 2 1 1 100 (T_lo * 2 * 178) tauN tauD 2 false = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd hd2 100 100000 178 100 1 1 2 1 1 T_lo tauN tauD 2 false
      hTl hTp (by norm_num) (fun h => by cases h) (by simpa [mul_assoc] using hm) (Or.inl rfl)
      (by have h1 : ((d - 1 : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          change ((d - 1 : ℕ) : ℚ) * 2 ≤ 2 * 1 * (d : ℚ); linarith)
      (by have h1 : ((d - 1 : ℕ) : ℚ) ≤ d := by exact_mod_cast Nat.sub_le d 1
          change ((d - 1 : ℕ) : ℚ) * 1 ≤ 1 * (d : ℚ); linarith)
      htau (fun h => by cases h) (fun _ => hd2) (fun h => absurd rfl h) hchk
  by_cases h2 : t ≤ 2
  · exact hrun 2 1 2 (by omega) (by omega) (tau_chunk_le ht (by omega) h2) (by decide)
  by_cases h3 : t ≤ 3
  · exact hrun 3 2 3 (by omega) (by omega) (tau_chunk_le ht (by omega) h3) (by decide)
  by_cases h4 : t ≤ 4
  · exact hrun 4 3 4 (by omega) (by omega) (tau_chunk_le ht (by omega) h4) (by decide)
  by_cases h5 : t ≤ 5
  · exact hrun 5 4 5 (by omega) (by omega) (tau_chunk_le ht (by omega) h5) (by decide)
  by_cases h7 : t ≤ 7
  · exact hrun 6 6 7 (by omega) (by omega) (tau_chunk_le ht (by omega) h7) (by decide)
  by_cases h10 : t ≤ 10
  · exact hrun 8 9 10 (by omega) (by omega) (tau_chunk_le ht (by omega) h10) (by decide)
  by_cases h16 : t ≤ 16
  · exact hrun 11 15 16 (by omega) (by omega) (tau_chunk_le ht (by omega) h16) (by decide)
  by_cases h37 : t ≤ 37
  · exact hrun 17 36 37 (by omega) (by omega) (tau_chunk_le ht (by omega) h37) (by decide)
  exact hrun 38 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Upgraded Headline 2 (`d ≤ 2` TW2/outerplanar, ALL `t ≥ 1`, `k ≤ e`):** EXACT `m ≥ 3 e` (`-21.2%` vs v2.5 `3.8052 e`). -/
theorem hasRainbow_consumption_2deg_3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 3 * H.edgeFinset.card ≤ m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 80 100000 3 1 2 1 2 1 2 1 (T_lo * 1 * 3) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd le_rfl 80 100000 3 1 2 1 2 1 2 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  match t with
  | 2 => exact hrun 2 1 2 le_rfl (by omega) (by norm_num) (by decide)
  | 3 => exact hrun 3 2 3 le_rfl (by omega) (by norm_num) (by decide)
  | 4 => exact hrun 4 3 4 le_rfl (by omega) (by norm_num) (by decide)
  | t' + 5 => exact hrun 5 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Upgraded Headline 3 (`d ≤ 2`, ALL `t ≥ 10`, `k ≤ e`):** `m ≥ 2.80 e` (breaks `3e` in pure-kernel Lean 4!). -/
theorem hasRainbow_consumption_2deg_280_t10 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 10 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 280 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  have ht2 : 2 ≤ t := by omega
  have ht1 : 1 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 60 100000 280 100 2 1 2 1 2 100 (T_lo * 1 * 280) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd le_rfl 60 100000 280 100 2 1 2 1 2 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  by_cases h10 : t ≤ 10
  · exact hrun 10 9 10 (by omega) (by omega) (tau_chunk_le ht1 (by omega) h10) (by decide)
  by_cases h13 : t ≤ 13
  · exact hrun 11 12 13 (by omega) (by omega) (tau_chunk_le ht1 (by omega) h13) (by decide)
  by_cases h27 : t ≤ 27
  · exact hrun 14 26 27 (by omega) (by omega) (tau_chunk_le ht1 (by omega) h27) (by decide)
  exact hrun 28 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Upgraded Headline 4 (`d ≤ 3`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 4.50 e` (`-30.4%` vs v2.5 `6.4650 e`). -/
theorem hasRainbow_consumption_3deg_450 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 3)
    (hm : 450 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 100 100000 450 100 3 1 1 2 3 100 (T_lo * 1 * 450) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 100 100000 450 100 3 1 1 2 3 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  by_cases h2 : t ≤ 2
  · exact hrun 2 1 2 (by omega) (by omega) (tau_chunk_le ht (by omega) h2) (by decide)
  by_cases h3 : t ≤ 3
  · exact hrun 3 2 3 (by omega) (by omega) (tau_chunk_le ht (by omega) h3) (by decide)
  by_cases h4 : t ≤ 4
  · exact hrun 4 3 4 (by omega) (by omega) (tau_chunk_le ht (by omega) h4) (by decide)
  by_cases h5 : t ≤ 5
  · exact hrun 5 4 5 (by omega) (by omega) (tau_chunk_le ht (by omega) h5) (by decide)
  by_cases h6 : t ≤ 6
  · exact hrun 6 5 6 (by omega) (by omega) (tau_chunk_le ht (by omega) h6) (by decide)
  by_cases h8 : t ≤ 8
  · exact hrun 7 7 8 (by omega) (by omega) (tau_chunk_le ht (by omega) h8) (by decide)
  by_cases h11 : t ≤ 11
  · exact hrun 9 10 11 (by omega) (by omega) (tau_chunk_le ht (by omega) h11) (by decide)
  by_cases h16 : t ≤ 16
  · exact hrun 12 15 16 (by omega) (by omega) (tau_chunk_le ht (by omega) h16) (by decide)
  by_cases h28 : t ≤ 28
  · exact hrun 17 27 28 (by omega) (by omega) (tau_chunk_le ht (by omega) h28) (by decide)
  by_cases h110 : t ≤ 110
  · exact hrun 29 109 110 (by omega) (by omega) (tau_chunk_le ht (by omega) h110) (by decide)
  exact hrun 111 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Upgraded Headline 5 (`d ≤ 4`, ALL `t ≥ 1`, `k ≤ e`):** `m ≥ 6.25 e` (`-32.0%` vs v2.5 `9.1852 e`). -/
theorem hasRainbow_consumption_4deg_625 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 4)
    (hm : 625 * H.edgeFinset.card ≤ 100 * m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 100 100000 625 100 4 3 2 3 4 100 (T_lo * 1 * 625) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 100 100000 625 100 4 3 2 3 4 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  by_cases h3 : t ≤ 3
  · exact hrun 2 2 3 (by omega) (by omega) (tau_chunk_le ht (by omega) h3) (by decide)
  by_cases h6 : t ≤ 6
  · exact hrun 4 5 6 (by omega) (by omega) (tau_chunk_le ht (by omega) h6) (by decide)
  by_cases h12 : t ≤ 12
  · exact hrun 7 11 12 (by omega) (by omega) (tau_chunk_le ht (by omega) h12) (by decide)
  by_cases h28 : t ≤ 28
  · exact hrun 13 27 28 (by omega) (by omega) (tau_chunk_le ht (by omega) h28) (by decide)
  by_cases h119 : t ≤ 119
  · exact hrun 29 118 119 (by omega) (by omega) (tau_chunk_le ht (by omega) h119) (by decide)
  exact hrun 120 1 1 (by omega) (by omega) (by linarith) (by decide)

/-- **Upgraded Headline 6 (ALL PLANAR GRAPHS `d ≤ 5`, ALL `t ≥ 1`, `k ≤ e`):** EXACT `m ≥ 8 e`
(`-32.8%` vs v2.5 `11.9085 e`, **`41.3×`** vs v2.0 `330 e`!). -/
theorem hasRainbow_consumption_planar_8 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 8 * H.edgeFinset.card ≤ m) :
    HasRainbow c H := by
  by_cases ht1 : t = 1
  · subst ht1; exact hasRainbow_consumption_t1 c hn H hke hd (by nlinarith)
  have ht2 : 2 ≤ t := by omega
  have hrun : ∀ (T_lo tauN tauD : ℕ), T_lo ≤ t → 1 ≤ T_lo → (t - 1 : ℚ) * tauD ≤ t * tauN →
      consBinCheck 100 100000 8 1 5 2 1 4 5 1 (T_lo * 1 * 8) tauN tauD 1 true = true →
      HasRainbow c H := fun T_lo tauN tauD hTl hTp htau hchk =>
    hasRainbow_of_consBinCheck c hn ht2 H hke hd (by omega) 100 100000 8 1 5 2 1 4 5 T_lo tauN tauD 1 true
      hTl hTp (by norm_num) (fun _ => by norm_num) (by simpa using hm) (Or.inr le_rfl)
      (by norm_num) (by norm_num) htau (fun _ => by norm_num) (fun h => by norm_num at h) (fun _ => rfl) hchk
  by_cases h4 : t ≤ 4
  · exact hrun 2 3 4 (by omega) (by omega) (tau_chunk_le ht (by omega) h4) (by decide)
  by_cases h11 : t ≤ 11
  · exact hrun 5 10 11 (by omega) (by omega) (tau_chunk_le ht (by omega) h11) (by decide)
  by_cases h35 : t ≤ 35
  · exact hrun 12 34 35 (by omega) (by omega) (tau_chunk_le ht (by omega) h35) (by decide)
  exact hrun 36 1 1 (by omega) (by omega) (by linarith) (by decide)

/-! ### Direct `FormalConjectures` `TopEdgeLabeling` Bridges -/

theorem fc_hasRainbow_consumption_general_178 {n m t k d : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 178 * d * H.edgeFinset.card ≤ 100 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_general_178 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd2 hd hm)

theorem fc_hasRainbow_consumption_2deg_3 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 3 * H.edgeFinset.card ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_2deg_3 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd hm)

theorem fc_hasRainbow_consumption_2deg_280_t10 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 10 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 280 * H.edgeFinset.card ≤ 100 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_2deg_280_t10 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd hm)

theorem fc_hasRainbow_consumption_3deg_450 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 3)
    (hm : 450 * H.edgeFinset.card ≤ 100 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_3deg_450 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd hm)

theorem fc_hasRainbow_consumption_4deg_625 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 4)
    (hm : 625 * H.edgeFinset.card ≤ 100 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_4deg_625 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd hm)

theorem fc_hasRainbow_consumption_planar_8 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 8 * H.edgeFinset.card ≤ m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_consumption_planar_8 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke hd hm)

end Erdos811.ConsumptionSubtractedAbel

