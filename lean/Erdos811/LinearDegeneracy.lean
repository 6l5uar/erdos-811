import Erdos811.Core
import Erdos811.SlackTheorems
import Erdos811.SlackEndToEnd

/-!
# Linear-Degeneracy O(d·e) Theorem (Track C1) & End-to-End `r K_3` (Track C2)

Pure-kernel Lean 4.33.1 formalizations (0 `sorry`, 0 `native_decide`, standard axioms only):
1. `sum_same_ne_eq`: exact per-vertex monochromatic-cherry sum `∑ x ≠ u, same c u x = m * t * (t - 1)`.
2. `hasRainbow_of_potential_averaging`: general potential-averaging embedding theorem for any
   finite graph `H` on `Fin k` (pure `ℕ` invariant with fixed future-common-neighbor weights).
3. `hasRainbow_of_potential_quad`: clean quadratic sufficient condition on `R = m*t + 2 - k - A*t`.
4. `hasRainbow_of_degeneracy_linear_O_de`: universal `Δ`-free bound `1000 * m ≥ 3733 * d * e`
   (plus `hasRainbow_planar_1649` for `d ≤ 5`, `100 * m ≥ 1649 * e`,
    `hasRainbow_4deg_1275` for `d ≤ 4`, `100 * m ≥ 1275 * e`,
    `hasRainbow_3deg_9e` for `d ≤ 3`, `m ≥ 9 * e`,
    `hasRainbow_2deg_5237` for `d ≤ 2`, `1000 * m ≥ 5237 * e`, and
    `hasRainbow_clique_3_2_k3` for `K_k` at `2 * m ≥ 3 * k^3`, `k ≥ 2`).
5. `sum_triCount_pair_le`, `sum_triCount_subset_ge`, `hasRainbow_rK3_of_heavy_matching`,
   `hasRainbow_rK3_linear`: exact Weighted-3-Graph Subset Reduction & end-to-end linear `r K_3`
   theorem (`m ≥ 4 * r + 8`, `t ≥ 9 * r * m + 18 * r`).
6. Direct `FormalConjectures` `TopEdgeLabeling` bridges (`fc_hasRainbow_*`).
-/

namespace Erdos811.LinearDegeneracy

open Finset Erdos811 Erdos811.Slack

/-! ### 1. Exact Per-Vertex Monochromatic-Cherry Sum -/

/-- For every vertex `u`, the sum of monochromatic cherry counts `same c u x` over `x ≠ u`
equals `m * t * (t - 1)` (since `n - 1 = m * t`). -/
theorem sum_same_ne_eq {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (u : Fin n) :
    ∑ x ∈ Finset.univ.erase u, same c u x = m * t * (t - 1) := by
  have h1 : ∑ x ∈ Finset.univ.erase u, same c u x =
      ∑ w ∈ Finset.univ.erase u, ((c.colorNeighbors w (c.color w u)).erase u).card := by
    unfold same
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsplit : ∑ w : Fin n, ∑ x ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ x ∧ c.color u w = c.color x w then 1 else 0) =
      ∑ w ∈ Finset.univ.erase u, ∑ x ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ x ∧ c.color u w = c.color x w then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.erase_subset u _) ?_
      intro w _ hw
      have hwu : w = u := by simpa using hw
      subst hwu; simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    rw [← Finset.card_filter]
    congr 1; ext x
    simp only [mem_filter, mem_erase, mem_univ, and_true,
      BalancedColoring.mem_colorNeighbors, c.symm u w, c.symm x w]
    constructor
    · rintro ⟨hxu, _, hxw, heq⟩; exact ⟨hxu, hxw.symm, heq.symm⟩
    · rintro ⟨hxu, hxw, heq⟩; exact ⟨hxu, hwu, hxw.symm, heq.symm⟩
  rw [h1]
  have hterm : ∀ w ∈ Finset.univ.erase u,
      ((c.colorNeighbors w (c.color w u)).erase u).card = t - 1 := by
    intro w hw
    have huw : u ≠ w := (Finset.mem_erase.mp hw).1.symm
    have hmem : u ∈ c.colorNeighbors w (c.color w u) := by
      simp [BalancedColoring.mem_colorNeighbors, huw]
    rw [Finset.card_erase_of_mem hmem, c.card_colorNeighbors]
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [hn, Nat.add_sub_cancel]

/-! ### 2. Potential-Averaging Degeneracy Theorem (Track C1) -/

/-- Back-degree of vertex `i` in the natural ordering `0 < 1 < ... < k - 1` of `Fin k`. -/
def backDeg {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i)).card

/-- Number of edges of `H` strictly inside `{0, ..., i - 1}`. -/
def prevEdges {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), backDeg H j

/-- Fixed future-common-neighbor weight `w(a, b) = #{l : max(a, b) < l ∧ H.Adj a l ∧ H.Adj b l}`. -/
def pairWeight {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (a b : Fin k) : ℕ :=
  (Finset.univ.filter (fun l : Fin k => max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l)).card

/-- Potential sum parameter `B = ∑_l C(backDeg l, 2)`. -/
def potB {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : ℕ :=
  ∑ l : Fin k, backDeg H l * (backDeg H l - 1) / 2

private lemma ordered_pairs_card_eq_choose2 {α : Type*} [LinearOrder α] (S : Finset α) :
    S.card * (S.card - 1) / 2 = ∑ a ∈ S, (S.filter (fun b => a < b)).card := by
  have hoff : S.offDiag.card = S.card * (S.card - 1) := by
    rw [Finset.offDiag_card]
    rcases S.card with _ | c
    · simp
    · simp [Nat.add_mul, Nat.mul_add]
  have hsym : S.offDiag.card = 2 * ∑ a ∈ S, (S.filter (fun b => a < b)).card := by
    have hsplit : S.offDiag = (S.biUnion fun a => (S.filter (fun b => a < b)).image (a, ·)) ∪
        (S.biUnion fun a => (S.filter (fun b => a < b)).image (·, a)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · left; exact ⟨a, ha, b, ⟨hb, h⟩, rfl, rfl⟩
        · right; exact ⟨b, hb, a, ⟨ha, h⟩, rfl, rfl⟩
      · rintro (⟨a', ha', b', ⟨hb', hlt⟩, rfl, rfl⟩ | ⟨b', hb', a', ⟨ha', hlt⟩, rfl, rfl⟩)
        · exact ⟨ha', hb', ne_of_lt hlt⟩
        · exact ⟨ha', hb', ne_of_gt hlt⟩
    have hdisj : Disjoint (S.biUnion fun a => (S.filter (fun b => a < b)).image (a, ·))
        (S.biUnion fun a => (S.filter (fun b => a < b)).image (·, a)) := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, ⟨_, hlt1⟩, rfl, rfl⟩
      rcases h2 with ⟨_, _, _, ⟨_, hlt2⟩, rfl, rfl⟩
      exact lt_asymm hlt1 hlt2
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    have hc1 : (S.biUnion fun a => (S.filter (fun b => a < b)).image (a, ·)).card =
        ∑ a ∈ S, (S.filter (fun b => a < b)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, he, _⟩; exact hne he.symm
    have hc2 : (S.biUnion fun a => (S.filter (fun b => a < b)).image (·, a)).card =
        ∑ a ∈ S, (S.filter (fun b => a < b)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
      · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, he⟩; exact hne he.symm
    rw [hc1, hc2]; ring
  rw [← hoff, hsym]; omega

private lemma sum_pairWeight_le_potB {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (i : ℕ) :
    ∑ a : Fin k, ∑ b : Fin k,
      (if a.val < b.val ∧ b.val < i then pairWeight H a b else 0) ≤ potB H := by
  have h1 : ∀ a b : Fin k,
      (if a.val < b.val ∧ b.val < i then pairWeight H a b else 0) =
      ∑ l : Fin k, if a.val < b.val ∧ b.val < i ∧ max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l
        then 1 else 0 := by
    intro a b
    by_cases h : a.val < b.val ∧ b.val < i
    · simp only [h, pairWeight, Finset.card_filter]
      refine Finset.sum_congr rfl fun l _ => by by_cases h' : max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l <;> simp [h']
    · simp only [h, ite_false]
      symm; refine Finset.sum_eq_zero fun l _ => by simp only [ite_eq_right_iff]; intro hc; exact absurd ⟨hc.1, hc.2.1⟩ h
  simp_rw [h1]
  trans ∑ l : Fin k, ∑ a : Fin k, ∑ b : Fin k,
      (if a.val < b.val ∧ b.val < i ∧ max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l then 1 else 0)
  · refine le_of_eq ?_
    trans ∑ a : Fin k, ∑ l : Fin k, ∑ b : Fin k,
        (if a.val < b.val ∧ b.val < i ∧ max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l then 1 else 0)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  · unfold potB
    refine Finset.sum_le_sum fun l _ => ?_
    set Sl := Finset.univ.filter (fun j : Fin k => j.val < l.val ∧ H.Adj j l)
    have hcard : Sl.card = backDeg H l := rfl
    rw [← hcard, ordered_pairs_card_eq_choose2 Sl]
    have hinner : ∑ a ∈ Sl, (Sl.filter (fun b => a < b)).card =
        ∑ a : Fin k, ∑ b : Fin k,
          (if a.val < b.val ∧ b.val < l.val ∧ H.Adj a l ∧ H.Adj b l then 1 else 0) := by
      simp_rw [Finset.card_filter]
      trans ∑ a ∈ Sl, ∑ b : Fin k, if b ∈ Sl ∧ a < b then 1 else 0
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter]; symm; rw [← Finset.sum_filter]
        congr 1; ext b; simp [and_comm]
      · rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha : a.val < l.val ∧ H.Adj a l
        · simp only [ha]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Sl, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          by_cases hc : a.val < b.val ∧ b.val < l.val ∧ H.Adj b l
          · rw [if_pos ⟨⟨hc.2.1, hc.2.2⟩, hc.1⟩, if_pos hc]
          · rw [if_neg (fun h => hc ⟨h.2, h.1.1, h.1.2⟩), if_neg hc]
        · simp only [ha, ite_false]
          symm; refine Finset.sum_eq_zero fun b _ => ?_
          simp only [ite_eq_right_iff]; intro hcond
          exact absurd ⟨lt_trans hcond.1 hcond.2.1, hcond.2.2.1⟩ ha
    rw [hinner]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
    split_ifs with c1 c2
    · exact le_rfl
    · exfalso; exact c2 ⟨c1.1, (Nat.max_lt.mp c1.2.2.1).2, c1.2.2.2.1, c1.2.2.2.2⟩
    · exact Nat.zero_le _
    · exact le_rfl

private lemma one_le_pairWeight_of_common {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {a b l : Fin k} (hab : a.val < b.val) (hbl : b.val < l.val)
    (ha : H.Adj a l) (hb : H.Adj b l) :
    1 ≤ pairWeight H a b := by
  unfold pairWeight
  refine Finset.card_pos.mpr ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ha, hb⟩⟩
  exact Nat.max_lt.mpr ⟨lt_trans hab hbl, hbl⟩

private lemma sum_lt_succ_split {k : ℕ} (i : ℕ) (hi : i < k) (f : Fin k → Fin k → ℕ) :
    (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val ∧ b.val < i + 1 then f a b else 0) =
    (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val ∧ b.val < i then f a b else 0) +
    (∑ a : Fin k, if a.val < i then f a ⟨i, hi⟩ else 0) := by
  let vi : Fin k := ⟨i, hi⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hadd := Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i + 1 then f a b else 0)
    (Finset.mem_univ vi)
  rw [← hadd, add_comm]
  refine congrArg₂ (· + ·) ?_ (by simp [vi])
  rw [← Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i then f a b else 0)
    (Finset.mem_univ vi)]
  have hvi0 : (if a.val < vi.val ∧ vi.val < i then f a vi else 0) = 0 := by simp [vi]
  rw [hvi0, zero_add]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hne : b.val ≠ i := fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h)
  by_cases h1 : a.val < b.val ∧ b.val < i
  · rw [if_pos h1, if_pos ⟨h1.1, Nat.lt_succ_of_lt h1.2⟩]
  · rw [if_neg h1, if_neg (fun h2 => h1 ⟨h2.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp h2.2) hne⟩)]

private lemma sum_lt_succ_congr {k : ℕ} (i : ℕ) (_hi : i < k) (f g : Fin k → Fin k → ℕ)
    (hold : ∀ a b : Fin k, a.val < b.val → b.val < i → f a b = g a b) :
    (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val ∧ b.val < i then f a b else 0) =
    (∑ a : Fin k, ∑ b : Fin k, if a.val < b.val ∧ b.val < i then g a b else 0) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases h : a.val < b.val ∧ b.val < i
  · rw [if_pos h, if_pos h, hold a b h.1 h.2]
  · rw [if_neg h, if_neg h]

/-- **Track C1 Core Theorem (Potential-Averaging Degeneracy)**:
For any finite graph `H` on `Fin k` (`k ≥ 1`) with `A ≥ max_i backDeg(i) * prevEdges(i)` and
`B = ∑_i C(backDeg(i), 2)`, if there exists `M0 ≥ 1` such that
`M0 * (M0 + (k - 1) + A * t) + m * t * (t - 1) * B ≤ M0 * (m * t + 1)`,
then every balanced `m`-coloring of `K_{mt+1}` contains a rainbow copy of `H`. -/
theorem hasRainbow_of_potential_averaging {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (A : ℕ)
    (hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A)
    (M0 : ℕ) (hM0 : 1 ≤ M0)
    (hineq : M0 * (M0 + (k - 1) + A * t) + m * t * (t - 1) * potB H ≤ M0 * (m * t + 1)) :
    HasRainbow c H := by
  have hn_pos : 0 < n := by omega
  let dflt : Fin n := ⟨0, hn_pos⟩
  have hbuild : ∀ i : ℕ, i ≤ k →
      ∃ φ : Fin k → Fin n,
        (∀ a b : Fin k, a.val < i → b.val < i → φ a = φ b → a = b) ∧
        (∀ a b p q : Fin k, a.val < i → b.val < i → p.val < i → q.val < i →
          H.Adj a b → H.Adj p q → c.color (φ a) (φ b) = c.color (φ p) (φ q) →
          s(a, b) = s(p, q)) ∧
        M0 * ∑ a : Fin k, ∑ b : Fin k,
          (if a.val < b.val ∧ b.val < i then pairWeight H a b * same c (φ a) (φ b) else 0) ≤
        m * t * (t - 1) * ∑ a : Fin k, ∑ b : Fin k,
          (if a.val < b.val ∧ b.val < i then pairWeight H a b else 0) := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨fun _ => dflt, ?_, ?_, ?_⟩
      · intro a _ ha; omega
      · intro a _ _ _ ha; omega
      · simp
    | succ i ih =>
      rcases ih (by omega) with ⟨φ, hinj, hrain, hpot⟩
      have hi_lt : i < k := by omega
      let vi : Fin k := ⟨i, hi_lt⟩
      let prevV : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i)
      let usedV : Finset (Fin n) := prevV.image φ
      let bn : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i ∧ H.Adj a vi)
      let prevE : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 p.2)
      let usedCols : Finset (Fin m) := prevE.image (fun p => c.color (φ p.1) (φ p.2))
      let badUsed : Finset (Fin n) :=
        bn.biUnion (fun a => usedCols.biUnion (fun col => c.colorNeighbors (φ a) col))
      let collPairs : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k =>
          p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 vi ∧ H.Adj p.2 vi)
      let badColl : Finset (Fin n) :=
        collPairs.biUnion (fun p =>
          Finset.univ.filter (fun x => x ≠ φ p.1 ∧ x ≠ φ p.2 ∧ c.color (φ p.1) x = c.color (φ p.2) x))
      let good : Finset (Fin n) := ((Finset.univ \ usedV) \ badUsed) \ badColl
      have hcard_usedV : usedV.card ≤ k - 1 := by
        calc usedV.card ≤ prevV.card := Finset.card_image_le
          _ = i := by
              have hbij : prevV.card = (Finset.range i).card := by
                refine Finset.card_bij (fun a _ => a.val) ?_ ?_ ?_
                · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
                · intro a1 _ a2 _ h; exact Fin.ext h
                · intro r hr
                  have hri : r < i := Finset.mem_range.mp hr
                  exact ⟨⟨r, lt_trans hri hi_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩, rfl⟩
              rw [hbij, Finset.card_range]
          _ ≤ k - 1 := by omega
      have hcard_prevE : prevE.card ≤ prevEdges H i := by
        unfold prevEdges backDeg
        have hpart : prevE = prevV.biUnion (fun j =>
            (Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ H.Adj a j)).image (·, j)) := by
          ext ⟨a, b⟩
          simp only [prevE, prevV, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
          constructor
          · intro h; exact ⟨b, h.2.1, a, ⟨h.1, h.2.2⟩, rfl, rfl⟩
          · rintro ⟨j, hj, a', ⟨ha', hadj⟩, rfl, rfl⟩; exact ⟨ha', hj, hadj⟩
        refine le_of_eq ?_
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)]
        · intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
          rcases h1 with ⟨_, _, _, rfl⟩; rcases h2 with ⟨_, _, _, he⟩; exact hne he.symm
      have hcard_badUsed : badUsed.card ≤ A * t := by
        calc badUsed.card
            ≤ ∑ a ∈ bn, (usedCols.biUnion (fun col => c.colorNeighbors (φ a) col)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ a ∈ bn, ∑ col ∈ usedCols, (c.colorNeighbors (φ a) col).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ = bn.card * (usedCols.card * t) := by
              simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ = (backDeg H vi * usedCols.card) * t := by rw [← mul_assoc]; rfl
          _ ≤ (backDeg H vi * prevEdges H i) * t :=
              Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ (Finset.card_image_le.trans hcard_prevE))
          _ ≤ A * t := Nat.mul_le_mul_right t (hA vi)
      have hcard_badColl : badColl.card ≤
          ∑ a : Fin k, ∑ b : Fin k,
            (if a.val < b.val ∧ b.val < i then pairWeight H a b * same c (φ a) (φ b) else 0) := by
        calc badColl.card
            ≤ ∑ p ∈ collPairs, same c (φ p.1) (φ p.2) :=
              Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => le_rfl)
          _ = ∑ a : Fin k, ∑ b : Fin k,
                (if a.val < b.val ∧ b.val < i ∧ H.Adj a vi ∧ H.Adj b vi then same c (φ a) (φ b) else 0) := by
              rw [Finset.sum_filter, Fintype.sum_prod_type]
          _ ≤ ∑ a : Fin k, ∑ b : Fin k,
                (if a.val < b.val ∧ b.val < i then pairWeight H a b * same c (φ a) (φ b) else 0) := by
              refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
              by_cases h : a.val < b.val ∧ b.val < i
              · by_cases hadj : H.Adj a vi ∧ H.Adj b vi
                · simp only [h, hadj, and_self, ite_true]
                  have h1w : 1 ≤ pairWeight H a b :=
                    one_le_pairWeight_of_common H h.1 h.2 hadj.1 hadj.2
                  calc same c (φ a) (φ b) = 1 * same c (φ a) (φ b) := (one_mul _).symm
                    _ ≤ pairWeight H a b * same c (φ a) (φ b) := Nat.mul_le_mul_right _ h1w
                · simp [h, hadj]
              · simp only [h, ite_false]; split_ifs <;> simp_all
      have hbadColl_mul : M0 * badColl.card ≤ m * t * (t - 1) * potB H :=
        (Nat.mul_le_mul_left M0 hcard_badColl).trans
          (hpot.trans (Nat.mul_le_mul_left _ (sum_pairWeight_le_potB H i)))
      have hgood_lb : n ≤ good.card + usedV.card + badUsed.card + badColl.card := by
        have h1 : n ≤ (Finset.univ \ usedV).card + usedV.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedV)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
        have h2 : (Finset.univ \ usedV).card ≤ ((Finset.univ \ usedV) \ badUsed).card + badUsed.card := by
          have hcov : Finset.univ \ usedV ⊆ ((Finset.univ \ usedV) \ badUsed) ∪ badUsed := by
            intro x hx; by_cases hb : x ∈ badUsed
            · exact Finset.mem_union_right _ hb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩)
          exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        have h3 : ((Finset.univ \ usedV) \ badUsed).card ≤ good.card + badColl.card := by
          have hcov : (Finset.univ \ usedV) \ badUsed ⊆ good ∪ badColl := by
            intro x hx; by_cases hb : x ∈ badColl
            · exact Finset.mem_union_right _ hb
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hb⟩)
          exact (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
        omega
      have hM0_le_good : M0 ≤ good.card := by
        have hmul : M0 * M0 ≤ M0 * good.card := by
          have hle : m * t + 1 ≤ good.card + (k - 1) + A * t + badColl.card := by
            rw [← hn]; omega
          have hM : M0 * (m * t + 1) ≤ M0 * (good.card + (k - 1) + A * t + badColl.card) :=
            Nat.mul_le_mul_left M0 hle
          nlinarith
        exact Nat.le_of_mul_le_mul_left hmul (by omega : 0 < M0)
      have hgood_ne : good.Nonempty := Finset.card_pos.mp (by omega)
      -- Average potential added by choosing x ∈ good
      let potAdd : Fin n → ℕ := fun x =>
        ∑ a : Fin k, if a.val < i then pairWeight H a vi * same c (φ a) x else 0
      have hsum_potAdd : ∑ x ∈ good, potAdd x ≤
          m * t * (t - 1) * ∑ a : Fin k, if a.val < i then pairWeight H a vi else 0 := by
        change ∑ x ∈ good, ∑ a : Fin k, (if a.val < i then pairWeight H a vi * same c (φ a) x else 0) ≤ _
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_le_sum fun a _ => ?_
        by_cases ha : a.val < i
        · simp only [ha, ite_true, ← Finset.mul_sum]
          have hsub : good ⊆ Finset.univ.erase (φ a) := by
            intro x hx
            have h2 : x ∉ usedV :=
              (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).2
            refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
            intro heq; subst heq
            exact h2 (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
          calc pairWeight H a vi * ∑ x ∈ good, same c (φ a) x
              ≤ pairWeight H a vi * ∑ x ∈ Finset.univ.erase (φ a), same c (φ a) x :=
                Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset hsub)
            _ = pairWeight H a vi * (m * t * (t - 1)) := by
                rw [sum_same_ne_eq c hn (φ a)]
            _ = m * t * (t - 1) * pairWeight H a vi := by ring
        · simp [ha]
      rcases Finset.exists_min_image good potAdd hgood_ne with ⟨x, hxgood, hxmin⟩
      have hx_avg : good.card * potAdd x ≤ ∑ y ∈ good, potAdd y := by
        calc good.card * potAdd x = ∑ _y ∈ good, potAdd x := by simp [mul_comm]
          _ ≤ ∑ y ∈ good, potAdd y := Finset.sum_le_sum fun y hy => hxmin y hy
      have hx_potAdd : M0 * potAdd x ≤
          m * t * (t - 1) * ∑ a : Fin k, if a.val < i then pairWeight H a vi else 0 :=
        (Nat.mul_le_mul_right _ hM0_le_good).trans (hx_avg.trans hsum_potAdd)
      have hx_not_usedV : x ∉ usedV :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxgood).1).1).2
      have hx_not_badUsed : x ∉ badUsed :=
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hxgood).1).2
      have hx_not_badColl : x ∉ badColl := (Finset.mem_sdiff.mp hxgood).2
      have hx_ne : ∀ a : Fin k, a.val < i → x ≠ φ a := by
        intro a ha heq; subst heq
        exact hx_not_usedV (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩)
      let φ' : Fin k → Fin n := Function.update φ vi x
      have hφ'_old : ∀ a : Fin k, a.val < i → φ' a = φ a := by
        intro a ha
        have hne : a ≠ vi := fun h => by have := congrArg Fin.val h; dsimp [vi] at this; omega
        exact Function.update_of_ne hne x φ
      have hφ'_vi : φ' vi = x := Function.update_self vi x φ
      refine ⟨φ', ?_, ?_, ?_⟩
      · intro a b ha hb heq
        by_cases ha_eq : a.val = i
        · have havi : a = vi := Fin.ext ha_eq; subst havi
          by_cases hb_eq : b.val = i
          · exact Fin.ext hb_eq.symm
          · rw [hφ'_vi, hφ'_old b (by omega)] at heq
            exact absurd heq (hx_ne b (by omega))
        · by_cases hb_eq : b.val = i
          · have hbvi : b = vi := Fin.ext hb_eq; subst hbvi
            rw [hφ'_old a (by omega), hφ'_vi] at heq
            exact absurd heq.symm (hx_ne a (by omega))
          · rw [hφ'_old a (by omega), hφ'_old b (by omega)] at heq
            exact hinj a b (by omega) (by omega) heq
      · intro a b p q ha hb hp hq hab hpq hcol
        have hnew_old : ∀ u v r s : Fin k, u.val < i → v.val = i → r.val < i → s.val < i →
            H.Adj u v → H.Adj r s → c.color (φ' u) (φ' v) = c.color (φ' r) (φ' s) → False := by
          intro u v r s hu hv hr hs huv hrs hc
          have hvvi : v = vi := Fin.ext hv; subst hvvi
          rw [hφ'_old u hu, hφ'_vi, hφ'_old r hr, hφ'_old s hs] at hc
          apply hx_not_badUsed; rw [Finset.mem_biUnion]
          refine ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, huv⟩, ?_⟩
          rw [Finset.mem_biUnion]
          rcases lt_or_gt_of_ne (H.ne_of_adj hrs) with hlt | hgt
          · refine ⟨c.color (φ r) (φ s),
              Finset.mem_image.mpr ⟨(r, s), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hs, hrs⟩, rfl⟩,
              BalancedColoring.mem_colorNeighbors.mpr ⟨hx_ne u hu, hc⟩⟩
          · refine ⟨c.color (φ s) (φ r),
              Finset.mem_image.mpr ⟨(s, r), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hr, hrs.symm⟩, rfl⟩,
              BalancedColoring.mem_colorNeighbors.mpr ⟨hx_ne u hu, hc.trans (c.symm _ _)⟩⟩
        have hnew_new : ∀ u w : Fin k, u.val < i → w.val < i →
            H.Adj u vi → H.Adj w vi → c.color (φ u) x = c.color (φ w) x → u = w := by
          intro u w hu hw huv hwv hc
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · apply hx_not_badColl; rw [Finset.mem_biUnion]
            refine ⟨(u, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hw, huv, hwv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne u hu, hx_ne w hw, hc⟩⟩
          · apply hx_not_badColl; rw [Finset.mem_biUnion]
            refine ⟨(w, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt, hu, hwv, huv⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_ne w hw, hx_ne u hu, hc.symm⟩⟩
        by_cases ha_eq : a.val = i
        · have hb_lt : b.val < i := by by_contra h; exact H.ne_of_adj hab (Fin.ext (by omega))
          have havi : a = vi := Fin.ext ha_eq; subst havi
          by_cases hp_eq : p.val = i
          · have hq_lt : q.val < i := by by_contra h; exact H.ne_of_adj hpq (Fin.ext (by omega))
            have hpvi : p = vi := Fin.ext hp_eq; subst hpvi
            rw [hφ'_vi, hφ'_old b hb_lt, hφ'_old q hq_lt, c.symm x (φ b), c.symm x (φ q)] at hcol
            have hbq := hnew_new b q hb_lt hq_lt hab.symm hpq.symm hcol
            subst hbq; rfl
          · by_cases hq_eq : q.val = i
            · have hqvi : q = vi := Fin.ext hq_eq; subst hqvi
              rw [hφ'_vi, hφ'_old b hb_lt, hφ'_old p (by omega), c.symm x (φ b)] at hcol
              have hbp := hnew_new b p hb_lt (by omega) hab.symm hpq hcol
              subst hbp; exact Sym2.eq_swap
            · exact (hnew_old b vi p q hb_lt rfl (by omega) (by omega) hab.symm hpq
                (by rw [hφ'_old b hb_lt, hφ'_vi, c.symm (φ b) x, hφ'_old p (by omega), hφ'_old q (by omega)]
                    rw [hφ'_vi, hφ'_old b hb_lt, hφ'_old p (by omega), hφ'_old q (by omega)] at hcol
                    exact hcol)).elim
        · by_cases hb_eq : b.val = i
          · have hbvi : b = vi := Fin.ext hb_eq; subst hbvi
            by_cases hp_eq : p.val = i
            · have hq_lt : q.val < i := by by_contra h; exact H.ne_of_adj hpq (Fin.ext (by omega))
              have hpvi : p = vi := Fin.ext hp_eq; subst hpvi
              rw [hφ'_old a (by omega), hφ'_vi, hφ'_old q hq_lt, c.symm x (φ q)] at hcol
              have haq := hnew_new a q (by omega) hq_lt hab hpq.symm hcol
              subst haq; exact Sym2.eq_swap
            · by_cases hq_eq : q.val = i
              · have hqvi : q = vi := Fin.ext hq_eq; subst hqvi
                rw [hφ'_old a (by omega), hφ'_vi, hφ'_old p (by omega)] at hcol
                have hap := hnew_new a p (by omega) (by omega) hab hpq hcol
                subst hap; rfl
              · exact (hnew_old a vi p q (by omega) rfl (by omega) (by omega) hab hpq hcol).elim
          · by_cases hp_eq : p.val = i
            · have hq_lt : q.val < i := by by_contra h; exact H.ne_of_adj hpq (Fin.ext (by omega))
              have hpvi : p = vi := Fin.ext hp_eq; subst hpvi
              exact (hnew_old q vi a b hq_lt rfl (by omega) (by omega) hpq.symm hab
                (by rw [hφ'_old q hq_lt, hφ'_vi, c.symm (φ q) x, hφ'_old a (by omega), hφ'_old b (by omega)]
                    rw [hφ'_old a (by omega), hφ'_old b (by omega), hφ'_vi, hφ'_old q hq_lt] at hcol
                    exact hcol.symm)).elim
            · by_cases hq_eq : q.val = i
              · have hqvi : q = vi := Fin.ext hq_eq; subst hqvi
                exact (hnew_old p vi a b (by omega) rfl (by omega) (by omega) hpq hab
                  (by rw [hφ'_old p (by omega), hφ'_vi, hφ'_old a (by omega), hφ'_old b (by omega)]
                      rw [hφ'_old a (by omega), hφ'_old b (by omega), hφ'_old p (by omega), hφ'_vi] at hcol
                      exact hcol.symm)).elim
              · rw [hφ'_old a (by omega), hφ'_old b (by omega), hφ'_old p (by omega), hφ'_old q (by omega)] at hcol
                exact hrain a b p q (by omega) (by omega) (by omega) (by omega) hab hpq hcol
      · -- Potential invariant at step `i + 1` (direct sum split!)
        have hlhs_eq : ∑ a : Fin k, ∑ b : Fin k,
              (if a.val < b.val ∧ b.val < i + 1 then pairWeight H a b * same c (φ' a) (φ' b) else 0) =
            (∑ a : Fin k, ∑ b : Fin k,
              (if a.val < b.val ∧ b.val < i then pairWeight H a b * same c (φ a) (φ b) else 0)) +
            potAdd x := by
          rw [sum_lt_succ_split i hi (fun a b => pairWeight H a b * same c (φ' a) (φ' b))]
          refine congrArg₂ (· + ·) ?_ ?_
          · exact sum_lt_succ_congr i hi _ _ fun a b h1 h2 => by
              rw [hφ'_old a (lt_trans h1 h2), hφ'_old b h2]
          · refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : a.val < i
            · rw [if_pos ha, if_pos ha, hφ'_old a ha, hφ'_vi]
            · rw [if_neg ha, if_neg ha]
        rw [hlhs_eq, sum_lt_succ_split i hi (pairWeight H), mul_add, mul_add]
        exact add_le_add hpot hx_potAdd
  rcases hbuild k le_rfl with ⟨φ, hinj, hrain, _⟩
  exact ⟨⟨φ, fun a b h => hinj a b a.isLt b.isLt h⟩,
    fun a b p q hab hpq hcol => hrain a b p q a.isLt b.isLt p.isLt q.isLt hab hpq hcol⟩

/-- Quadratic sufficient condition on `R = m * t + 2 - k - A * t` using `M0 = R / 2`. -/
theorem hasRainbow_of_potential_quad {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (A : ℕ)
    (hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A)
    (R : ℕ) (hR_eq : R + (k - 1) + A * t = m * t + 1)
    (hR2 : 2 ≤ R)
    (hquad : 4 * m * t * (t - 1) * potB H + 1 ≤ R * R) :
    HasRainbow c H := by
  let M0 := R / 2
  have hM0 : 1 ≤ M0 := by omega
  have hfloor : R * R ≤ 4 * M0 * (R - M0) + 1 := by
    have hdiv := Nat.div_add_mod R 2
    have hmod : R % 2 = 0 ∨ R % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · have : R = 2 * M0 := by omega
      have : R - M0 = M0 := by omega
      nlinarith
    · have : R = 2 * M0 + 1 := by omega
      have : R - M0 = M0 + 1 := by omega
      nlinarith
  have hcore : m * t * (t - 1) * potB H ≤ M0 * (R - M0) := by nlinarith
  have hineq : M0 * (M0 + (k - 1) + A * t) + m * t * (t - 1) * potB H ≤ M0 * (m * t + 1) := by
    rw [← hR_eq]
    have hsplit : M0 * (R + (k - 1) + A * t) = M0 * (M0 + (k - 1) + A * t) + M0 * (R - M0) := by
      have : R + (k - 1) + A * t = (M0 + (k - 1) + A * t) + (R - M0) := by omega
      rw [this, mul_add]
    rw [hsplit]
    exact Nat.add_le_add_left hcore _
  exact hasRainbow_of_potential_averaging c hn H hk A hA M0 hM0 hineq

/-- Asymptotic-sharp wrapper: `(m - A)^2 ≥ 4 * m * B + 1` with explicit linear `t₀`. -/
theorem hasRainbow_of_potential_disc {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (A : ℕ)
    (hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A)
    (hmA : A < m)
    (hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A))
    (ht : 2 * (m - A) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  have ht1 : 1 ≤ t := by omega
  have hD : 1 ≤ m - A := by omega
  have hmt_split : (m - A) * t + A * t = m * t := by rw [← add_mul, Nat.sub_add_cancel hmA.le]
  have hk_le : k - 2 + 1 ≤ (m - A) * t := by
    have h1 : 2 * (m - A) * (k - 2) + 1 ≤ t := ht
    have h2 : (m - A) * (2 * (m - A) * (k - 2) + 1) ≤ (m - A) * t := Nat.mul_le_mul_left _ h1
    have h3 : k - 2 ≤ (m - A) * (k - 2) := Nat.le_mul_of_pos_left _ hD
    have h4 : (m - A) * (k - 2) ≤ (m - A) * (2 * (m - A) * (k - 2)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    nlinarith
  let R := m * t + 1 - (k - 1) - A * t
  have hR_eq : R + (k - 1) + A * t = m * t + 1 := by
    have hsub_le : k - 1 ≤ (m - A) * t := by omega
    have htot : (k - 1) + A * t ≤ m * t := by omega
    omega
  have hR_ge_sub : (m - A) * t ≤ R + (k - 2) := by omega
  by_cases hR2 : 2 ≤ R
  · have hquad : 4 * m * t * (t - 1) * potB H + 1 ≤ R * R := by
      zify [ht1] at hdisc hR_ge_sub ht ⊢
      have hD_pos : (1 : ℤ) ≤ (m - A : ℕ) := by exact_mod_cast hD
      have hk_leZ : ((k - 2 : ℕ) : ℤ) ≤ ((m - A : ℕ) : ℤ) * t := by
        exact_mod_cast (show k - 2 ≤ (m - A) * t by omega)
      have hR_ge : ((m - A : ℕ) : ℤ) * t - ((k - 2 : ℕ) : ℤ) ≤ (R : ℤ) := by linarith
      have hR_nn : (0 : ℤ) ≤ ((m - A : ℕ) : ℤ) * t - ((k - 2 : ℕ) : ℤ) := by linarith
      have hR_sq : (((m - A : ℕ) : ℤ) * t - ((k - 2 : ℕ) : ℤ)) ^ 2 ≤ (R : ℤ) * R := by nlinarith
      have hB_nn : (0 : ℤ) ≤ (potB H : ℤ) := by positivity
      have hm_nn : (0 : ℤ) ≤ (m : ℤ) := by positivity
      have ht_nn : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht1
      have h1 : (t : ℤ) * (2 * ((m - A : ℕ) : ℤ) * ((k - 2 : ℕ) : ℤ) + 1) ≤ (t : ℤ) ^ 2 := by nlinarith
      have hsq_t : (4 * (m : ℤ) * (potB H : ℤ) + 1) * t ^ 2 ≤ ((m - A : ℕ) : ℤ) ^ 2 * t ^ 2 := by
        nlinarith [sq_nonneg (t : ℤ)]
      have hsub_t : 4 * (m : ℤ) * t * (t - 1) * potB H ≤ 4 * (m : ℤ) * potB H * t ^ 2 := by
        have : 0 ≤ 4 * (m : ℤ) * potB H * t := by positivity
        linarith
      nlinarith [sq_nonneg ((k - 2 : ℕ) : ℤ)]
    exact hasRainbow_of_potential_quad c hn H hk A hA R hR_eq hR2 hquad
  · -- Remaining tiny case: R ≤ 1 forces k = 2, n ≥ 2 (single possible edge, always rainbow!)
    have hk_eq2 : k = 2 := by
      by_contra hne
      by_cases hk1 : k = 1
      · subst hk1; simp at hR_eq; nlinarith
      · have hk2 : 1 ≤ k - 2 := by omega
        have hmt_le : 2 * (k - 2) + 1 ≤ t := by
          have : 2 * (k - 2) ≤ 2 * (m - A) * (k - 2) := by
            have := Nat.mul_le_mul_right (k - 2) (show 2 ≤ 2 * (m - A) by omega)
            exact this
          omega
        have hmt_big : 2 * (k - 2) + 1 ≤ (m - A) * t :=
          hmt_le.trans (Nat.le_mul_of_pos_left t hD)
        omega
    subst hk_eq2
    have hn2 : 2 ≤ n := by nlinarith
    refine ⟨Fin.castLEEmb hn2, ?_⟩
    intro u1 v1 u2 v2 h1 h2 _
    have hu1 : u1 ≠ v1 := H.ne_of_adj h1
    have hu2 : u2 ≠ v2 := H.ne_of_adj h2
    fin_cases u1 <;> fin_cases v1 <;> fin_cases u2 <;> fin_cases v2 <;>
      first | exact (hu1 rfl).elim | exact (hu2 rfl).elim | rfl | exact Sym2.eq_swap

private lemma sum_backDeg_eq_edges {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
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
        ext j; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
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

private lemma prevEdges_lt_of_backDeg_pos {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {i : Fin k} (hd : 1 ≤ backDeg H i) :
    prevEdges H i.val ≤ H.edgeFinset.card - 1 := by
  have hsub : prevEdges H i.val + backDeg H i ≤ ∑ j : Fin k, backDeg H j := by
    unfold prevEdges
    have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    have hle : ∑ j ∈ insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)), backDeg H j ≤
        ∑ j : Fin k, backDeg H j := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [Finset.sum_insert hnot] at hle
    omega
  rw [sum_backDeg_eq_edges] at hsub
  omega

private lemma two_mul_potB_le {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (d : ℕ) (hd : ∀ i : Fin k, backDeg H i ≤ d) :
    2 * potB H ≤ (d - 1) * H.edgeFinset.card := by
  unfold potB
  rw [Finset.mul_sum, ← sum_backDeg_eq_edges H, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdi : backDeg H i ≤ d := hd i
  have hmul : 2 * (backDeg H i * (backDeg H i - 1) / 2) ≤ backDeg H i * (backDeg H i - 1) :=
    Nat.mul_div_le _ 2
  have hle : backDeg H i * (backDeg H i - 1) ≤ (d - 1) * backDeg H i := by
    calc backDeg H i * (backDeg H i - 1)
        = (backDeg H i - 1) * backDeg H i := by ring
      _ ≤ (d - 1) * backDeg H i := Nat.mul_le_mul_right _ (by omega)
  exact hmul.trans hle

/-- **Track C1 Headline Theorem (Universal `Δ`-free `O(d·e)` Bound)**:
Every `d`-degenerate finite graph `H` (`d ≥ 1`, `e = e(H) ≥ 1`, vertices ordered in a
`d`-degeneracy order) satisfies the balanced rainbow property whenever
`1000 * m ≥ 3733 * d * e` (since `3.733 > 2 + √3`) and `t ≥ 2 * (m - d * (e - 1)) * (k - 2) + 1`! -/
theorem hasRainbow_of_degeneracy_linear_O_de {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (hd_pos : 1 ≤ d) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 3733 * d * H.edgeFinset.card ≤ 1000 * m)
    (ht : 2 * (m - d * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let A := d * (e - 1)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i
    by_cases h0 : backDeg H i = 0
    · simp [h0]
    · exact Nat.mul_le_mul (hd i) (prevEdges_lt_of_backDeg_pos H (by omega))
  have hmA : A < m := by
    have h1 : A ≤ d * e := Nat.mul_le_mul_left d (Nat.sub_le e 1)
    have h2 : 1 ≤ d * e := Nat.mul_le_mul hd_pos he_pos
    have h3 : 1000 * (d * e) < 3733 * d * e := by
      have : 1000 * (d * e) = 1000 * d * e := by ring
      have : 3733 * d * e = 3733 * (d * e) := by ring
      omega
    have h4 : 3733 * (d * e) ≤ 1000 * m := by
      have : 3733 * d * e = 3733 * (d * e) := by ring
      omega
    omega
  have hB : 2 * potB H ≤ (d - 1) * e := two_mul_potB_le H d hd
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    have h4mB : 4 * m * potB H ≤ 2 * m * (d - 1) * e := by
      have h1 := Nat.mul_le_mul_left (2 * m) hB
      have h2 : 2 * m * (2 * potB H) = 4 * m * potB H := by ring
      have h3 : 2 * m * ((d - 1) * e) = 2 * m * (d - 1) * e := by ring
      omega
    suffices h : 2 * m * (d - 1) * e + 1 ≤ (m - A) * (m - A) from by linarith
    have hm_de : d * e ≤ m := by nlinarith
    have hsub : m - d * e ≤ m - A := by
      have : A ≤ d * e := Nat.mul_le_mul_left d (Nat.sub_le e 1)
      omega
    suffices h2 : 2 * m * (d - 1) * e + 1 ≤ (m - d * e) * (m - d * e) from
      h2.trans (Nat.mul_le_mul hsub hsub)
    -- Pure ℤ proof: (1000*m - 1000*d*e)^2 - 2000000*m*(d-1)*e ≥ 1000000
    zify [hm_de, hd_pos]
    have hmZ : (3733 : ℤ) * d * e ≤ 1000 * m := by exact_mod_cast hm
    have hdZ : (1 : ℤ) ≤ d := by exact_mod_cast hd_pos
    have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
    -- Write u = 1000*m - 3733*d*e ≥ 0; expand in u, d, e!
    set u : ℤ := 1000 * m - 3733 * d * e with hu_def
    have hu_nn : 0 ≤ u := by linarith
    have hscale : 1000000 * (((m : ℤ) - d * e) ^ 2 - 2 * m * (d - 1) * e) =
        u ^ 2 + 3466 * d * e * u + 2000 * e * u +
        3289 * d ^ 2 * e ^ 2 + 7466000 * d * e ^ 2 := by
      have hm_eq : 1000 * (m : ℤ) = u + 3733 * d * e := by linarith
      calc 1000000 * (((m : ℤ) - d * e) ^ 2 - 2 * m * (d - 1) * e)
          = (1000 * (m : ℤ) - 1000 * d * e) ^ 2 - 2000 * (1000 * m) * (d - 1) * e := by ring
        _ = (u + 3733 * d * e - 1000 * d * e) ^ 2 - 2000 * (u + 3733 * d * e) * (d - 1) * e := by
            rw [hm_eq]
        _ = u ^ 2 + 3466 * d * e * u + 2000 * e * u +
            3289 * d ^ 2 * e ^ 2 + 7466000 * d * e ^ 2 := by ring
    have hpos : 0 ≤ u ^ 2 + 3466 * d * e * u + 2000 * e * u +
        3289 * d ^ 2 * e ^ 2 + 7466000 * d * e ^ 2 := by positivity
    nlinarith
  exact hasRainbow_of_potential_disc c hn H hk A hA hmA hdisc ht

/-- **Track C1 Planar Corollary (`d ≤ 5`)**: `100 * m ≥ 1649 * e` (vs `v2.0`'s `330 * e` — 20× better!). -/
theorem hasRainbow_planar_1649 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 1649 * H.edgeFinset.card ≤ 100 * m)
    (ht : 2 * (m - 5 * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let A := 5 * (e - 1)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i; by_cases h0 : backDeg H i = 0
    · simp [h0]
    · exact Nat.mul_le_mul (hd i) (prevEdges_lt_of_backDeg_pos H (by omega))
  have hmA : A < m := by
    have h1 : A ≤ 5 * e := Nat.mul_le_mul_left 5 (Nat.sub_le e 1)
    omega
  have hB : 2 * potB H ≤ 4 * e := two_mul_potB_le H 5 hd
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    have h4mB : 4 * m * potB H ≤ 8 * m * e := by
      have h1 := Nat.mul_le_mul_left (2 * m) hB
      have h2 : 2 * m * (2 * potB H) = 4 * m * potB H := by ring
      have h3 : 2 * m * (4 * e) = 8 * m * e := by ring
      omega
    suffices h : 8 * m * e + 1 ≤ (m - A) * (m - A) from by linarith
    have hm5e : 5 * e ≤ m := by nlinarith
    have hsub : m - 5 * e ≤ m - A := by omega
    suffices h2 : 8 * m * e + 1 ≤ (m - 5 * e) * (m - 5 * e) from
      h2.trans (Nat.mul_le_mul hsub hsub)
    zify [hm5e]
    have hmZ : (1649 : ℤ) * e ≤ 100 * m := by exact_mod_cast hm
    have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
    set u : ℤ := 100 * m - 1649 * e
    have hu_nn : 0 ≤ u := by linarith
    have : 10000 * (((m : ℤ) - 5 * e) ^ 2 - 8 * m * e) =
        u ^ 2 + 1498 * e * u + 1001 * e ^ 2 := by
      have : 100 * (m : ℤ) = u + 1649 * e := by linarith
      nlinarith
    nlinarith [sq_nonneg u]
  exact hasRainbow_of_potential_disc c hn H hk A hA hmA hdisc ht

/-- **Track C1 2-Degenerate Corollary (`d ≤ 2`)**: `1000 * m ≥ 5237 * e` (since `5.237 > 3 + √5`). -/
theorem hasRainbow_2deg_5237 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 5237 * H.edgeFinset.card ≤ 1000 * m)
    (ht : 2 * (m - 2 * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let A := 2 * (e - 1)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i; by_cases h0 : backDeg H i = 0
    · simp [h0]
    · exact Nat.mul_le_mul (hd i) (prevEdges_lt_of_backDeg_pos H (by omega))
  have hmA : A < m := by
    have h1 : A ≤ 2 * e := Nat.mul_le_mul_left 2 (Nat.sub_le e 1)
    omega
  have hB : 2 * potB H ≤ e := by simpa using two_mul_potB_le H 2 hd
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    have h4mB : 4 * m * potB H ≤ 2 * m * e := by
      have h1 := Nat.mul_le_mul_left (2 * m) hB
      have h2 : 2 * m * (2 * potB H) = 4 * m * potB H := by ring
      omega
    suffices h : 2 * m * e + 1 ≤ (m - A) * (m - A) from by linarith
    have hm2e : 2 * e ≤ m := by nlinarith
    have hsub : m - 2 * e ≤ m - A := by omega
    suffices h2 : 2 * m * e + 1 ≤ (m - 2 * e) * (m - 2 * e) from
      h2.trans (Nat.mul_le_mul hsub hsub)
    zify [hm2e]
    have hmZ : (5237 : ℤ) * e ≤ 1000 * m := by exact_mod_cast hm
    have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
    set u : ℤ := 1000 * m - 5237 * e
    have hu_nn : 0 ≤ u := by linarith
    have : 1000000 * (((m : ℤ) - 2 * e) ^ 2 - 2 * m * e) =
        u ^ 2 + 4474 * e * u + 4169 * e ^ 2 := by
      have : 1000 * (m : ℤ) = u + 5237 * e := by linarith
      nlinarith
    nlinarith [sq_nonneg u]
  exact hasRainbow_of_potential_disc c hn H hk A hA hmA hdisc ht

/-- **Track C1 Clique Corollary (`K_k`, `2 * m ≥ 3 * k^3`)**:
3.16× better than BFPS CE-LLL's `4.74 * k^3`! -/
theorem hasRainbow_clique_3_2_k3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 2 ≤ k)
    (hm : 3 * k ^ 3 ≤ 2 * m)
    (ht : 2 * (m - (k - 1) * ((k - 1) * (k - 2) / 2)) * (k - 2) + 1 ≤ t) :
    HasRainbow c (⊤ : SimpleGraph (Fin k)) := by
  let H : SimpleGraph (Fin k) := ⊤
  have hbd : ∀ i : Fin k, backDeg H i = i.val := by
    intro i; unfold backDeg
    have hbij : (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i)).card =
        (Finset.range i.val).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2.1
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro r hr
        have hri : r < i.val := Finset.mem_range.mp hr
        refine ⟨⟨r, lt_trans hri i.isLt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri, ?_⟩, rfl⟩
        exact fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rw [hbij, Finset.card_range]
  have hpe : ∀ i : ℕ, i ≤ k → prevEdges H i = i * (i - 1) / 2 := by
    intro i hi; unfold prevEdges
    have : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), backDeg H j =
        ∑ r ∈ Finset.range i, r := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
      · intro j1 _ j2 _ h; exact Fin.ext h
      · intro r hr
        have hri : r < i := Finset.mem_range.mp hr
        exact ⟨⟨r, lt_of_lt_of_le hri hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hri⟩, rfl⟩
      · intro j _; exact hbd j
    rw [this]
    clear hn hm ht c
    have htri : ∀ q : ℕ, 2 * ∑ r ∈ Finset.range q, r = q * (q - 1) := by
      intro q
      induction q with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases j with
        | zero => simp
        | succ j =>
          change (j + 1) * j + 2 * (j + 1) = (j + 2) * (j + 1)
          ring
    have hq := htri i
    omega
  let A := (k - 1) * ((k - 1) * (k - 2) / 2)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i
    rw [hbd i, hpe i.val i.isLt.le]
    have h1 : i.val ≤ k - 1 := by omega
    have h2 : i.val * (i.val - 1) / 2 ≤ (k - 1) * (k - 2) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul h1 (by omega))
    exact Nat.mul_le_mul h1 h2
  have hB_ub : 6 * potB H ≤ k * (k - 1) * (k - 2) := by
    have : 2 * potB H = ∑ r ∈ Finset.range k, r * (r - 1) := by
      unfold potB
      have h1 : ∑ l : Fin k, backDeg H l * (backDeg H l - 1) / 2 =
          ∑ r ∈ Finset.range k, r * (r - 1) / 2 := by
        refine Finset.sum_bij (fun l _ => l.val) ?_ ?_ ?_ ?_
        · intro l _; exact Finset.mem_range.mpr l.isLt
        · intro l1 _ l2 _ h; exact Fin.ext h
        · intro r hr; exact ⟨⟨r, Finset.mem_range.mp hr⟩, Finset.mem_univ _, rfl⟩
        · intro l _; rw [hbd l]
      rw [h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hev : 2 ∣ r * (r - 1) := Nat.even_mul_pred_self r |>.two_dvd
      exact Nat.mul_div_cancel' hev
    have hsum : ∀ q : ℕ, 3 * ∑ r ∈ Finset.range q, r * (r - 1) = q * (q - 1) * (q - 2) := by
      intro q
      induction q with
      | zero => simp
      | succ j ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases j with
        | zero => simp
        | succ j =>
          cases j with
          | zero => simp
          | succ j =>
            change (j + 2) * (j + 1) * j + 3 * ((j + 2) * (j + 1)) = (j + 3) * (j + 2) * (j + 1)
            ring
    have h2pot : 2 * potB H = ∑ r ∈ Finset.range k, r * (r - 1) := this
    have hk_sum := hsum k
    omega
  have h2A : 2 * A ≤ (k - 1) * (k - 1) * (k - 2) := by
    have h1 := Nat.mul_div_le ((k - 1) * (k - 2)) 2
    have h2 := Nat.mul_le_mul_left (k - 1) h1
    dsimp [A]
    have h3 : (k - 1) * (2 * ((k - 1) * (k - 2) / 2)) = 2 * ((k - 1) * ((k - 1) * (k - 2) / 2)) := by ring
    have h4 : (k - 1) * ((k - 1) * (k - 2)) = (k - 1) * (k - 1) * (k - 2) := by ring
    omega
  have hmA : A < m := by
    have h1 : (k - 1) * (k - 1) * (k - 2) ≤ k ^ 3 := by
      have a : k - 1 ≤ k := Nat.sub_le k 1
      have b : k - 2 ≤ k := Nat.sub_le k 2
      calc (k - 1) * (k - 1) * (k - 2) ≤ k * k * k := Nat.mul_le_mul (Nat.mul_le_mul a a) b
        _ = k ^ 3 := by ring
    have h2 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
    nlinarith
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    suffices h : 12 * ((m - A) * (m - A)) ≥ 8 * m * (k * (k - 1) * (k - 2)) + 12 by
      have hmul : 4 * m * (6 * potB H) ≤ 4 * m * (k * (k - 1) * (k - 2)) :=
        Nat.mul_le_mul_left (4 * m) hB_ub
      linarith
    zify [hmA.le, hk, (show 1 ≤ k by omega)] at hm h2A ⊢
    set u : ℤ := k - 2
    have hu_nn : 0 ≤ u := by linarith
    set d : ℤ := 2 * m - 3 * k ^ 3
    have hd_nn : 0 ≤ d := by linarith
    have hk_eq : (k : ℤ) = u + 2 := by linarith
    have h2A_poly : 2 * (A : ℤ) ≤ k ^ 3 - 4 * k ^ 2 + 5 * k - 2 := by linarith
    set s : ℤ := 2 * m - 2 * A - (2 * k ^ 3 + 4 * k ^ 2 - 5 * k + 2 + d)
    have hs_nn : 0 ≤ s := by linarith
    have h2m_eq : 2 * (m : ℤ) = 3 * (u + 2) ^ 3 + d := by rw [← hk_eq]; linarith
    have h2mA_eq : 2 * ((m : ℤ) - A) = (2 * (u + 2) ^ 3 + 4 * (u + 2) ^ 2 - 5 * (u + 2) + 2 + d) + s := by
      rw [← hk_eq]; linarith
    rw [show 12 * (((m : ℤ) - A) * ((m : ℤ) - A)) = 3 * (2 * ((m : ℤ) - A)) ^ 2 by ring,
        show 8 * (m : ℤ) = 4 * (2 * (m : ℤ)) by ring, h2mA_eq, h2m_eq, hk_eq]
    have hkey : 3 * ((2 * (u + 2) ^ 3 + 4 * (u + 2) ^ 2 - 5 * (u + 2) + 2 + d) + s) ^ 2 -
        4 * (3 * (u + 2) ^ 3 + d) * ((u + 2) * (u + 2 - 1) * (u + 2 - 2)) - 12 =
        3 * s ^ 2 + 6 * s * (2 * u ^ 3 + 16 * u ^ 2 + 35 * u + 24 + d) +
        3 * d ^ 2 + d * (8 * u ^ 3 + 84 * u ^ 2 + 202 * u + 144) +
        (84 * u ^ 5 + 804 * u ^ 4 + 2976 * u ^ 3 + 5403 * u ^ 2 + 4848 * u + 1716) := by ring
    have hpos : 0 ≤ 3 * s ^ 2 + 6 * s * (2 * u ^ 3 + 16 * u ^ 2 + 35 * u + 24 + d) +
        3 * d ^ 2 + d * (8 * u ^ 3 + 84 * u ^ 2 + 202 * u + 144) +
        (84 * u ^ 5 + 804 * u ^ 4 + 2976 * u ^ 3 + 5403 * u ^ 2 + 4848 * u + 1716) := by positivity
    linarith
  exact hasRainbow_of_potential_disc c hn H (by omega) A hA hmA hdisc ht

/-! ### 3. Weighted-3-Graph Subset Reduction for `r K_3` (Track C2a) -/

/-- Disjoint union of `r` triangles `r K_3` on `Fin (3 * r)`. -/
def graph_rK3 (r : ℕ) : SimpleGraph (Fin (3 * r)) where
  Adj u v := u ≠ v ∧ u.val / 3 = v.val / 3
  symm := ⟨fun _ _ ⟨hne, heq⟩ => ⟨hne.symm, heq.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (r : ℕ) : DecidableRel (graph_rK3 r).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val / 3 = v.val / 3))

/-- Exact count of ordered triples `(u, v, w)` of distinct vertices with
`c(u, v) = a`, `c(v, w) = b`, `c(u, w) = g`. When `a, b, g` are pairwise distinct,
this equals the exact number of unordered rainbow `{a, b, g}`-triangles! -/
def triCount {n m t : ℕ} (c : BalancedColoring n m t) (a b g : Fin m) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
    p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
    c.color p.1 p.2.1 = a ∧ c.color p.2.1 p.2.2 = b ∧ c.color p.1 p.2.2 = g)).card

private lemma sum_triCount_pair_all_eq {n m t : ℕ} (c : BalancedColoring n m t)
    {a b : Fin m} (hab : a ≠ b) :
    ∑ g : Fin m, triCount c a b g = n * t * t := by
  let S : Finset (Fin n × Fin n × Fin n) :=
    Finset.univ.filter (fun p =>
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
      c.color p.1 p.2.1 = a ∧ c.color p.2.1 p.2.2 = b)
  have hpart : ∑ g : Fin m, triCount c a b g = S.card := by
    unfold triCount
    rw [← Finset.card_biUnion]
    · congr 1; ext p
      simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨_, h1, h2, h3, ha, hb, _⟩; exact ⟨h1, h2, h3, ha, hb⟩
      · rintro ⟨h1, h2, h3, ha, hb⟩; exact ⟨c.color p.1 p.2.2, h1, h2, h3, ha, hb, rfl⟩
    · intro g1 _ g2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      have c1 := (Finset.mem_filter.mp h1).2.2.2.2.2.2
      have c2 := (Finset.mem_filter.mp h2).2.2.2.2.2.2
      exact hne (c1.symm.trans c2)
  rw [hpart]
  have hcard : S.card = ∑ v : Fin n, (c.colorNeighbors v a).card * (c.colorNeighbors v b).card := by
    have hS : S = Finset.univ.biUnion (fun v : Fin n =>
        (c.colorNeighbors v a).biUnion (fun u =>
          (c.colorNeighbors v b).image (fun w => (u, v, w)))) := by
      ext ⟨u, v, w⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq, BalancedColoring.mem_colorNeighbors]
      constructor
      · rintro ⟨huv, hvw, _, ha, hb⟩
        exact ⟨v, u, ⟨huv, by rwa [c.symm v u]⟩, w, ⟨hvw.symm, hb⟩, rfl, rfl, rfl⟩
      · rintro ⟨v', u', ⟨huv, ha⟩, w', ⟨hwv, hb⟩, rfl, rfl, rfl⟩
        refine ⟨huv, hwv.symm, ?_, by rwa [c.symm u' v'], hb⟩
        intro huw; subst huw
        exact hab (ha.symm.trans hb)
    rw [hS, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_biUnion]
      · simp_rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2)]
        simp [Finset.sum_const, smul_eq_mul]
      · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y, z⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _, _⟩; rcases h2 with ⟨_, _, he, _, _⟩; exact hne he.symm
    · intro v1 _ v2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y, z⟩ h1 h2; simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, _, _, _, rfl, _⟩; rcases h2 with ⟨_, _, _, _, _, he, _⟩; exact hne he.symm
  rw [hcard]
  simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul, mul_assoc]

/-- Pair upper bound: for distinct colors `a ≠ b`, the sum of rainbow triangle counts
over all third colors `g ∉ {a, b}` is at most `n * t^2`. -/
theorem sum_triCount_pair_le {n m t : ℕ} (c : BalancedColoring n m t)
    {a b : Fin m} (hab : a ≠ b) :
    ∑ g ∈ (Finset.univ.erase a).erase b, triCount c a b g ≤ n * t ^ 2 := by
  calc ∑ g ∈ (Finset.univ.erase a).erase b, triCount c a b g
      ≤ ∑ g : Fin m, triCount c a b g :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ = n * t * t := sum_triCount_pair_all_eq c hab
    _ = n * t ^ 2 := by ring

/-- Exact finite subset identity (lower bound): for any color subset `C0` of size `m0`,
`∑ (a,b) ∈ C0.offDiag, ∑ g ∉ {a,b}, triCount c a b g ≥ n * m0 * (m0 - 1) * t^2 - 2 * n * m0 * t * (t - 1)`. -/
theorem sum_triCount_subset_ge {n m t : ℕ} (c : BalancedColoring n m t) (C0 : Finset (Fin m)) :
    n * C0.card * (C0.card - 1) * t ^ 2 ≤
      (∑ p ∈ C0.offDiag, ∑ g ∈ (Finset.univ.erase p.1).erase p.2, triCount c p.1 p.2 g) +
      2 * n * C0.card * t * (t - 1) := by
  have hsplit : ∀ p ∈ C0.offDiag,
      (∑ g ∈ (Finset.univ.erase p.1).erase p.2, triCount c p.1 p.2 g) +
      triCount c p.1 p.2 p.1 + triCount c p.1 p.2 p.2 = n * t ^ 2 := by
    intro p hp
    have hab : p.1 ≠ p.2 := (Finset.mem_offDiag.mp hp).2.2
    have h1 := Finset.add_sum_erase Finset.univ (triCount c p.1 p.2) (Finset.mem_univ p.1)
    have hp2_mem : p.2 ∈ Finset.univ.erase p.1 := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
    have h2 := Finset.add_sum_erase (Finset.univ.erase p.1) (triCount c p.1 p.2) hp2_mem
    have htot := sum_triCount_pair_all_eq c hab
    have : n * t * t = n * t ^ 2 := by ring
    omega
  have hsum_all :
      (∑ p ∈ C0.offDiag, ∑ g ∈ (Finset.univ.erase p.1).erase p.2, triCount c p.1 p.2 g) +
      (∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.1) +
      (∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.2) =
      C0.offDiag.card * (n * t ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit]
    simp [Finset.sum_const, smul_eq_mul]
  have hdiag_a : ∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.1 ≤ n * C0.card * t * (t - 1) := by
    have hbound : ∀ a ∈ C0, ∑ b ∈ C0.erase a, triCount c a b a ≤ n * t * (t - 1) := by
      intro a _
      unfold triCount
      rw [← Finset.card_biUnion]
      · let T : Finset (Fin n × Fin n × Fin n) :=
          Finset.univ.biUnion (fun u : Fin n =>
            (c.colorNeighbors u a).biUnion (fun v =>
              ((c.colorNeighbors u a).erase v).image (fun w => (u, v, w))))
        have hsub : (C0.erase a).biUnion (fun b =>
            Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
              p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
              c.color p.1 p.2.1 = a ∧ c.color p.2.1 p.2.2 = b ∧ c.color p.1 p.2.2 = a)) ⊆ T := by
          intro ⟨u, v, w⟩ hp
          simp only [T, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_image, Prod.mk.injEq, BalancedColoring.mem_colorNeighbors,
            Finset.mem_erase] at hp ⊢
          rcases hp with ⟨_, _, huv, hvw, huw, ha1, _, ha2⟩
          exact ⟨u, v, ⟨huv.symm, ha1⟩, w, ⟨hvw.symm, huw.symm, ha2⟩, rfl, rfl, rfl⟩
        have hcardT : T.card = n * t * (t - 1) := by
          rw [Finset.card_biUnion]
          · have hper : ∀ u : Fin n,
                ((c.colorNeighbors u a).biUnion (fun v =>
                  ((c.colorNeighbors u a).erase v).image (fun w => (u, v, w)))).card =
                t * (t - 1) := by
              intro u
              rw [Finset.card_biUnion]
              · have h1 : ∀ v ∈ c.colorNeighbors u a,
                    (((c.colorNeighbors u a).erase v).image (fun w => (u, v, w))).card = t - 1 := by
                  intro v hv
                  rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                    Finset.card_erase_of_mem hv, c.card_colorNeighbors]
                rw [Finset.sum_congr rfl h1]
                simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
              · intro v1 _ v2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro ⟨x, y, z⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
                rcases h1 with ⟨_, _, _, rfl, _⟩; rcases h2 with ⟨_, _, _, he, _⟩; exact hne he.symm
            rw [Finset.sum_congr rfl (fun u _ => hper u)]
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
          · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro ⟨x, y, z⟩ h1 h2; simp only [Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq] at h1 h2
            rcases h1 with ⟨_, _, _, _, rfl, _, _⟩; rcases h2 with ⟨_, _, _, _, he, _, _⟩; exact hne he.symm
        exact (Finset.card_le_card hsub).trans (le_of_eq hcardT)
      · intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.2.2.2.1.symm.trans (Finset.mem_filter.mp h2).2.2.2.2.2.1)
    have hrewrite : ∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.1 =
        ∑ a ∈ C0, ∑ b ∈ C0.erase a, triCount c a b a := by
      have hpart : C0.offDiag = C0.biUnion (fun a => (C0.erase a).image (a, ·)) := by
        ext ⟨a, b⟩; simp only [Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_erase, Prod.mk.injEq]
        constructor
        · rintro ⟨ha, hb, hne⟩; exact ⟨a, ha, b, ⟨hne.symm, hb⟩, rfl, rfl⟩
        · rintro ⟨a', ha', b', ⟨hne, hb'⟩, rfl, rfl⟩; exact ⟨ha', hb', hne.symm⟩
      rw [hpart, Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
      · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, he, _⟩; exact hne he.symm
    rw [hrewrite]
    calc ∑ a ∈ C0, ∑ b ∈ C0.erase a, triCount c a b a
        ≤ ∑ _a ∈ C0, (n * t * (t - 1)) := Finset.sum_le_sum hbound
      _ = C0.card * (n * t * (t - 1)) := by simp [Finset.sum_const, smul_eq_mul]
      _ = n * C0.card * t * (t - 1) := by ring
  have hdiag_b : ∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.2 ≤ n * C0.card * t * (t - 1) := by
    have hswap : ∀ a b : Fin m, triCount c a b b = triCount c b a b := by
      intro a b; unfold triCount
      refine Finset.card_bij (fun p _ => (p.2.2, p.2.1, p.1)) ?_ ?_ ?_
      · intro ⟨u, v, w⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨huv, hvw, huw, ha, hb1, hb2⟩
        exact ⟨hvw.symm, huv.symm, huw.symm, by rwa [c.symm w v], by rwa [c.symm v u], by rwa [c.symm w u]⟩
      · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
      · intro ⟨w, v, u⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hwv, hvu, hwu, hb1, ha, hb2⟩
        refine ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hvu.symm, hwv.symm, hwu.symm, by rwa [c.symm u v], by rwa [c.symm v w], by rwa [c.symm u w]⟩, rfl⟩
    have hsym : ∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.2 = ∑ p ∈ C0.offDiag, triCount c p.1 p.2 p.1 := by
      refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_offDiag] at hp ⊢; exact ⟨hp.2.1, hp.1, hp.2.2.symm⟩
      · intro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
      · intro ⟨b, a⟩ hp; simp only [Finset.mem_offDiag] at hp
        exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨hp.2.1, hp.1, hp.2.2.symm⟩, rfl⟩
      · intro ⟨a, b⟩ _; exact hswap a b
    rw [hsym]; exact hdiag_a
  have hoff_card : C0.offDiag.card = C0.card * (C0.card - 1) := by
    rw [Finset.offDiag_card]
    rcases C0.card with _ | k
    · simp
    · simp [Nat.add_mul, Nat.mul_add]
  have hgoal_eq : C0.offDiag.card * (n * t ^ 2) = n * C0.card * (C0.card - 1) * t ^ 2 := by
    rw [hoff_card]; ring
  linarith

/-- Each vertex `x` lies in at most `3 * t^2` ordered triangles of any fixed color-triple `(a, b, g)`. -/
private lemma card_tri_containing_le {n m t : ℕ} (c : BalancedColoring n m t)
    (a b g : Fin m) (x : Fin n) :
    (Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
      (p.1 = x ∨ p.2.1 = x ∨ p.2.2 = x) ∧
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
      c.color p.1 p.2.1 = a ∧ c.color p.2.1 p.2.2 = b ∧ c.color p.1 p.2.2 = g)).card ≤ 3 * t ^ 2 := by
  let S1 := (c.colorNeighbors x a).biUnion fun v => (c.colorNeighbors x g).image fun w => (x, v, w)
  let S2 := (c.colorNeighbors x a).biUnion fun u => (c.colorNeighbors x b).image fun w => (u, x, w)
  let S3 := (c.colorNeighbors x g).biUnion fun u => (c.colorNeighbors x b).image fun v => (u, v, x)
  have hsub : Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
      (p.1 = x ∨ p.2.1 = x ∨ p.2.2 = x) ∧
      p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
      c.color p.1 p.2.1 = a ∧ c.color p.2.1 p.2.2 = b ∧ c.color p.1 p.2.2 = g) ⊆ S1 ∪ S2 ∪ S3 := by
    intro ⟨u, v, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      S1, S2, S3, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq,
      BalancedColoring.mem_colorNeighbors] at hp ⊢
    rcases hp with ⟨hux, huv, hvw, huw, ha, hb, hg⟩
    rcases hux with rfl | rfl | rfl
    · left; left; exact ⟨v, ⟨huv.symm, ha⟩, w, ⟨huw.symm, hg⟩, rfl, rfl, rfl⟩
    · left; right; exact ⟨u, ⟨huv, by rwa [c.symm v u]⟩, w, ⟨hvw.symm, hb⟩, rfl, rfl, rfl⟩
    · right; exact ⟨u, ⟨huw, by rwa [c.symm w u]⟩, v, ⟨hvw, by rwa [c.symm w v]⟩, rfl, rfl, rfl⟩
  have hcard_pair : ∀ (f : Fin n → Fin n → Fin n × Fin n × Fin n) (c1 c2 : Fin m),
      (∀ u1 u2 v1 v2, f u1 v1 = f u2 v2 → u1 = u2 ∧ v1 = v2) →
      ((c.colorNeighbors x c1).biUnion fun u => (c.colorNeighbors x c2).image fun v => f u v).card ≤
      t ^ 2 := by
    intro f c1 c2 hfinj
    calc _ ≤ ∑ u ∈ c.colorNeighbors x c1, ((c.colorNeighbors x c2).image fun v => f u v).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ u ∈ c.colorNeighbors x c1, (c.colorNeighbors x c2).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = t ^ 2 := by simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul, sq]
  calc _ ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
    _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ t ^ 2 + t ^ 2 + t ^ 2 := by
        refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
        · exact hcard_pair (fun v w => (x, v, w)) a g (fun _ _ _ _ h => by simpa using h)
        · exact hcard_pair (fun u w => (u, x, w)) a b (fun _ _ _ _ h => by simpa using h)
        · exact hcard_pair (fun u v => (u, v, x)) g b (fun _ _ _ _ h => by simpa using h)
    _ = 3 * t ^ 2 := by ring

/-- **Track C2a Heavy-Triple Lifting Theorem**:
If there exist `r` pairwise color-disjoint triples `(a i, b i, g i)` (all `3r` colors distinct),
each with `triCount c (a i) (b i) (g i) > 9 * (r - 1) * t^2`, then `c` contains a rainbow `r K_3`! -/
theorem hasRainbow_rK3_of_heavy_matching {n m t r : ℕ} (c : BalancedColoring n m t)
    (a b g : Fin r → Fin m)
    (hdistinct : ∀ i : Fin r, a i ≠ b i ∧ b i ≠ g i ∧ a i ≠ g i)
    (hdisj : ∀ i j : Fin r, i ≠ j →
      Disjoint ({a i, b i, g i} : Finset (Fin m)) {a j, b j, g j})
    (hheavy : ∀ i : Fin r, 9 * (r - 1) * t ^ 2 < triCount c (a i) (b i) (g i)) :
    HasRainbow c (graph_rK3 r) := by
  have hbuild : ∀ s : ℕ, s ≤ r →
      ∃ (u v w : Fin r → Fin n),
        (∀ i : Fin r, i.val < s → u i ≠ v i ∧ v i ≠ w i ∧ u i ≠ w i) ∧
        (∀ i : Fin r, i.val < s →
          c.color (u i) (v i) = a i ∧ c.color (v i) (w i) = b i ∧ c.color (u i) (w i) = g i) ∧
        (∀ i j : Fin r, i.val < s → j.val < s → i ≠ j →
          Disjoint ({u i, v i, w i} : Finset (Fin n)) {u j, v j, w j}) := by
    intro s hs
    induction s with
    | zero =>
      by_cases hn0 : 0 < n
      · refine ⟨fun _ => ⟨0, hn0⟩, fun _ => ⟨0, hn0⟩, fun _ => ⟨0, hn0⟩, ?_, ?_, ?_⟩
        · intro i hi; omega
        · intro i hi; omega
        · intro i _ hi; omega
      · have hr0 : r = 0 := by
          by_contra hne
          have hpos : 0 < triCount c (a ⟨0, by omega⟩) (b ⟨0, by omega⟩) (g ⟨0, by omega⟩) :=
            lt_of_le_of_lt (Nat.zero_le _) (hheavy ⟨0, by omega⟩)
          rcases Finset.card_pos.mp hpos with ⟨p, _⟩
          exact hn0 (Fin.pos p.1)
        subst hr0
        exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ s ih =>
      rcases ih (by omega) with ⟨u, v, w, hne_tri, hcol_tri, hdisj_tri⟩
      let idx : Fin r := ⟨s, by omega⟩
      let prevIdx : Finset (Fin r) := Finset.univ.filter (fun i : Fin r => i.val < s)
      let W : Finset (Fin n) := prevIdx.biUnion (fun i => {u i, v i, w i})
      have hcard_prev : prevIdx.card = s := by
        have hbij : prevIdx.card = (Finset.range s).card := by
          refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
          · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i1 _ i2 _ h; exact Fin.ext h
          · intro q hq
            have hqs : q < s := Finset.mem_range.mp hq
            exact ⟨⟨q, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqs⟩, rfl⟩
        rw [hbij, Finset.card_range]
      have hcard_W : W.card ≤ 3 * (r - 1) := by
        calc W.card ≤ ∑ i ∈ prevIdx, ({u i, v i, w i} : Finset (Fin n)).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ prevIdx, 3 := Finset.sum_le_sum fun i _ =>
              (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
                ((Finset.card_insert_le _ _).trans (by simp)) 1)
          _ = 3 * s := by simp [hcard_prev, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ 3 * (r - 1) := by omega
      let allT := Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
        p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
        c.color p.1 p.2.1 = a idx ∧ c.color p.2.1 p.2.2 = b idx ∧ c.color p.1 p.2.2 = g idx)
      let badT := W.biUnion fun x => Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
        (p.1 = x ∨ p.2.1 = x ∨ p.2.2 = x) ∧
        p.1 ≠ p.2.1 ∧ p.2.1 ≠ p.2.2 ∧ p.1 ≠ p.2.2 ∧
        c.color p.1 p.2.1 = a idx ∧ c.color p.2.1 p.2.2 = b idx ∧ c.color p.1 p.2.2 = g idx)
      have hcard_bad : badT.card ≤ 9 * (r - 1) * t ^ 2 := by
        calc badT.card
            ≤ ∑ x ∈ W, 3 * t ^ 2 :=
              Finset.card_biUnion_le.trans
                (Finset.sum_le_sum fun x _ => card_tri_containing_le c (a idx) (b idx) (g idx) x)
          _ = W.card * (3 * t ^ 2) := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ (3 * (r - 1)) * (3 * t ^ 2) := Nat.mul_le_mul_right _ hcard_W
          _ = 9 * (r - 1) * t ^ 2 := by ring
      have hex : (allT \ badT).Nonempty := by
        refine Finset.card_pos.mp ?_
        have hlt : badT.card < allT.card := lt_of_le_of_lt hcard_bad (hheavy idx)
        have hle := Finset.card_sdiff_add_card_inter allT badT
        have hi_le : (allT ∩ badT).card ≤ badT.card := Finset.card_le_card Finset.inter_subset_right
        omega
      rcases hex with ⟨⟨ux, vx, wx⟩, hmem⟩
      have hall := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
      have hnotbad := (Finset.mem_sdiff.mp hmem).2
      have havoid : ∀ x ∈ W, ux ≠ x ∧ vx ≠ x ∧ wx ≠ x := by
        intro x hx
        refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> apply hnotbad <;> rw [Finset.mem_biUnion]
        · exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl heq, hall⟩⟩
        · exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inl heq), hall⟩⟩
        · exact ⟨x, hx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (Or.inr heq), hall⟩⟩
      let u' := Function.update u idx ux
      let v' := Function.update v idx vx
      let w' := Function.update w idx wx
      have hold : ∀ i : Fin r, i.val < s → u' i = u i ∧ v' i = v i ∧ w' i = w i := by
        intro i hi
        have hne : i ≠ idx := fun h => by have := congrArg Fin.val h; dsimp [idx] at this; omega
        exact ⟨Function.update_of_ne hne ux u, Function.update_of_ne hne vx v, Function.update_of_ne hne wx w⟩
      have hnew_self : u' idx = ux ∧ v' idx = vx ∧ w' idx = wx :=
        ⟨Function.update_self idx ux u, Function.update_self idx vx v, Function.update_self idx wx w⟩
      have hdisj_new : ∀ i : Fin r, i.val < s →
          Disjoint ({ux, vx, wx} : Finset (Fin n)) {u i, v i, w i} := by
        intro i hi
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have hyW : y ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, hy2⟩
        have ⟨h1, h2, h3⟩ := havoid y hyW
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with rfl | rfl | rfl
        · exact h1 rfl
        · exact h2 rfl
        · exact h3 rfl
      refine ⟨u', v', w', ?_, ?_, ?_⟩
      · intro i hi
        by_cases h : i.val = s
        · have heq : i = idx := Fin.ext h; subst heq
          rw [hnew_self.1, hnew_self.2.1, hnew_self.2.2]; exact ⟨hall.1, hall.2.1, hall.2.2.1⟩
        · have ⟨h1, h2, h3⟩ := hold i (by omega)
          rw [h1, h2, h3]; exact hne_tri i (by omega)
      · intro i hi
        by_cases h : i.val = s
        · have heq : i = idx := Fin.ext h; subst heq
          rw [hnew_self.1, hnew_self.2.1, hnew_self.2.2]; exact hall.2.2.2
        · have ⟨h1, h2, h3⟩ := hold i (by omega)
          rw [h1, h2, h3]; exact hcol_tri i (by omega)
      · intro i j hi hj hij
        by_cases hi_eq : i.val = s
        · have hidx : i = idx := Fin.ext hi_eq; subst hidx
          have hj_lt : j.val < s := by
            by_contra h; exact hij (Fin.ext (by omega))
          have ⟨h1, h2, h3⟩ := hold j hj_lt
          rw [hnew_self.1, hnew_self.2.1, hnew_self.2.2, h1, h2, h3]
          exact hdisj_new j hj_lt
        · by_cases hj_eq : j.val = s
          · have hidx : j = idx := Fin.ext hj_eq; subst hidx
            have ⟨h1, h2, h3⟩ := hold i (by omega)
            rw [h1, h2, h3, hnew_self.1, hnew_self.2.1, hnew_self.2.2]
            exact (hdisj_new i (by omega)).symm
          · have ⟨h1, h2, h3⟩ := hold i (by omega)
            have ⟨h4, h5, h6⟩ := hold j (by omega)
            rw [h1, h2, h3, h4, h5, h6]
            exact hdisj_tri i j (by omega) (by omega) hij
  rcases hbuild r le_rfl with ⟨u, v, w, hne_tri, hcol_tri, hdisj_tri⟩
  let φ : Fin (3 * r) → Fin n := fun x =>
    let i : Fin r := ⟨x.val / 3, by omega⟩
    match x.val % 3 with
    | 0 => u i
    | 1 => v i
    | _ => w i
  have hmem_tri : ∀ x : Fin (3 * r),
      φ x ∈ ({u ⟨x.val / 3, by omega⟩, v ⟨x.val / 3, by omega⟩, w ⟨x.val / 3, by omega⟩} : Finset (Fin n)) := by
    intro x; dsimp [φ]
    have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]
  have hcol_edge : ∀ x y : Fin (3 * r), (graph_rK3 r).Adj x y →
      c.color (φ x) (φ y) ∈ ({a ⟨x.val / 3, by omega⟩, b ⟨x.val / 3, by omega⟩, g ⟨x.val / 3, by omega⟩} : Finset (Fin m)) := by
    intro x y ⟨hne, hdiv⟩
    let i : Fin r := ⟨x.val / 3, by omega⟩
    have hj : (⟨y.val / 3, by omega⟩ : Fin r) = i := Fin.ext hdiv.symm
    have hcols := hcol_tri i i.isLt
    have hmx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    have hmy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
    have hmn : x.val % 3 ≠ y.val % 3 := fun he => hne (Fin.ext (by omega))
    dsimp [φ]
    rw [hj]
    rcases hmx with hx | hx | hx <;> rcases hmy with hy | hy | hy
    · omega
    · simp [hx, hy, i, hcols.1]
    · simp [hx, hy, i, hcols.2.2]
    · simp [hx, hy, i, c.symm (v i) (u i), hcols.1]
    · omega
    · simp [hx, hy, i, hcols.2.1]
    · simp [hx, hy, i, c.symm (w i) (u i), hcols.2.2]
    · simp [hx, hy, i, c.symm (w i) (v i), hcols.2.1]
    · omega
  have hinj : Function.Injective φ := by
    intro x y hxy
    let ix : Fin r := ⟨x.val / 3, by omega⟩
    let iy : Fin r := ⟨y.val / 3, by omega⟩
    by_cases hij : ix = iy
    · have hdiv : x.val / 3 = y.val / 3 := congrArg Fin.val hij
      have hnt := hne_tri ix ix.isLt
      have hmx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      have hmy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      dsimp [φ] at hxy
      rw [show (⟨y.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hdiv.symm] at hxy
      rcases hmx with hx | hx | hx <;> rcases hmy with hy | hy | hy
      · exact Fin.ext (by omega)
      · simp [hx, hy] at hxy; exact absurd hxy hnt.1
      · simp [hx, hy] at hxy; exact absurd hxy hnt.2.2
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.1
      · exact Fin.ext (by omega)
      · simp [hx, hy] at hxy; exact absurd hxy hnt.2.1
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.2.2
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.2.1
      · exact Fin.ext (by omega)
    · exfalso
      have hd := hdisj_tri ix iy ix.isLt iy.isLt hij
      exact Finset.disjoint_left.mp hd (hmem_tri x) (hxy ▸ hmem_tri y)
  refine ⟨⟨φ, hinj⟩, ?_⟩
  intro x y p q hxy hpq hcol
  let ix : Fin r := ⟨x.val / 3, by omega⟩
  let ip : Fin r := ⟨p.val / 3, by omega⟩
  have hsame_tri : ix = ip := by
    by_contra hne
    have hd := hdisj ix ip hne
    exact Finset.disjoint_left.mp hd (hcol_edge x y hxy) (hcol ▸ hcol_edge p q hpq)
  have hdiv_xp : x.val / 3 = p.val / 3 := congrArg Fin.val hsame_tri
  have hdiv_xy : x.val / 3 = y.val / 3 := hxy.2
  have hdiv_pq : p.val / 3 = q.val / 3 := hpq.2
  have hcols := hcol_tri ix ix.isLt
  have hdist := hdistinct ix
  have hmx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
  have hmy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
  have hmp : p.val % 3 = 0 ∨ p.val % 3 = 1 ∨ p.val % 3 = 2 := by omega
  have hmq : q.val % 3 = 0 ∨ q.val % 3 = 1 ∨ q.val % 3 = 2 := by omega
  have hn_xy : x.val % 3 ≠ y.val % 3 := fun he => hxy.1 (Fin.ext (by omega))
  have hn_pq : p.val % 3 ≠ q.val % 3 := fun he => hpq.1 (Fin.ext (by omega))
  have hval_pair : ∀ (x' y' : Fin (3 * r)), x'.val / 3 = ix.val → y'.val / 3 = ix.val →
      (x'.val % 3 = 0 ∧ y'.val % 3 = 1 ∨ x'.val % 3 = 1 ∧ y'.val % 3 = 0 → c.color (φ x') (φ y') = a ix) ∧
      (x'.val % 3 = 1 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 1 → c.color (φ x') (φ y') = b ix) ∧
      (x'.val % 3 = 0 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 0 → c.color (φ x') (φ y') = g ix) := by
    intro x' y' hx' hy'
    dsimp [φ]
    rw [show (⟨x'.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hx',
        show (⟨y'.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hy']
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hcols.1, c.symm (v ix) (u ix)]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hcols.2.1, c.symm (w ix) (v ix)]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hcols.2.2, c.symm (w ix) (u ix)]
  have hxyp := hval_pair x y rfl hdiv_xy.symm
  have hpqp := hval_pair p q hdiv_xp.symm (hdiv_pq.symm.trans hdiv_xp.symm)
  -- Classify each edge by its color (a ix / b ix / g ix) -> 3 cases instead of 81!
  have hclass : ∀ (x' y' : Fin (3 * r)), x'.val / 3 = ix.val → y'.val / 3 = ix.val →
      x'.val % 3 ≠ y'.val % 3 →
      (c.color (φ x') (φ y') = a ix ∧ (x'.val % 3 = 0 ∧ y'.val % 3 = 1 ∨ x'.val % 3 = 1 ∧ y'.val % 3 = 0)) ∨
      (c.color (φ x') (φ y') = b ix ∧ (x'.val % 3 = 1 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 1)) ∨
      (c.color (φ x') (φ y') = g ix ∧ (x'.val % 3 = 0 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 0)) := by
    intro x' y' hx' hy' hnm
    have hp := hval_pair x' y' hx' hy'
    have h1 : x'.val % 3 = 0 ∨ x'.val % 3 = 1 ∨ x'.val % 3 = 2 := by
      have := Nat.mod_lt x'.val (show 0 < 3 by decide); exact by omega
    have h2 : y'.val % 3 = 0 ∨ y'.val % 3 = 1 ∨ y'.val % 3 = 2 := by
      have := Nat.mod_lt y'.val (show 0 < 3 by decide); exact by omega
    rcases h1 with h1 | h1 | h1
    · rcases h2 with h2 | h2 | h2
      · exact absurd (h1.trans h2.symm) hnm
      · exact Or.inl ⟨hp.1 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩
      · exact Or.inr (Or.inr ⟨hp.2.2 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩)
    · rcases h2 with h2 | h2 | h2
      · exact Or.inl ⟨hp.1 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩
      · exact absurd (h1.trans h2.symm) hnm
      · exact Or.inr (Or.inl ⟨hp.2.1 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩)
    · rcases h2 with h2 | h2 | h2
      · exact Or.inr (Or.inr ⟨hp.2.2 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩)
      · exact Or.inr (Or.inl ⟨hp.2.1 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩)
      · exact absurd (h1.trans h2.symm) hnm
  have hmk_eq : ∀ (u1 u2 : ℕ),
      (x.val % 3 = u1 ∧ y.val % 3 = u2 ∨ x.val % 3 = u2 ∧ y.val % 3 = u1) →
      (p.val % 3 = u1 ∧ q.val % 3 = u2 ∨ p.val % 3 = u2 ∧ q.val % 3 = u1) →
      s(x, y) = s(p, q) := by
    intro u1 u2 hxy' hpq'
    rcases hxy' with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩ <;> rcases hpq' with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
    · rw [show x = p from Fin.ext (by omega), show y = q from Fin.ext (by omega)]
    · rw [show x = q from Fin.ext (by omega), show y = p from Fin.ext (by omega), Sym2.eq_swap]
    · rw [show x = q from Fin.ext (by omega), show y = p from Fin.ext (by omega), Sym2.eq_swap]
    · rw [show x = p from Fin.ext (by omega), show y = q from Fin.ext (by omega)]
  rcases hclass x y rfl hdiv_xy.symm hn_xy with ⟨hc1, hp1⟩ | ⟨hc1, hp1⟩ | ⟨hc1, hp1⟩ <;>
    rcases hclass p q hdiv_xp.symm (hdiv_pq.symm.trans hdiv_xp.symm) hn_pq with ⟨hc2, hp2⟩ | ⟨hc2, hp2⟩ | ⟨hc2, hp2⟩
  · exact hmk_eq 0 1 hp1 hp2
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdist.1
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdist.2.2
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdist.1
  · exact hmk_eq 1 2 hp1 hp2
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdist.2.1
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdist.2.2
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdist.2.1
  · exact hmk_eq 0 2 hp1 hp2

/-! ### 4. Additional Sharp Degeneracy Corollaries (`d ≤ 3`, `d ≤ 4`) -/

/-- **Track C1 3-Degenerate Corollary (`d ≤ 3`)**: `m ≥ 9 * e` (exact integer bound!). -/
theorem hasRainbow_3deg_9e {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 3)
    (hm : 9 * H.edgeFinset.card ≤ m)
    (ht : 2 * (m - 3 * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let A := 3 * (e - 1)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i; by_cases h0 : backDeg H i = 0
    · simp [h0]
    · exact Nat.mul_le_mul (hd i) (prevEdges_lt_of_backDeg_pos H (by omega))
  have hmA : A < m := by
    have h1 : A ≤ 3 * e := Nat.mul_le_mul_left 3 (Nat.sub_le e 1)
    omega
  have hB : 2 * potB H ≤ 2 * e := by
    have h1 := two_mul_potB_le H 3 hd
    change 2 * potB H ≤ (3 - 1) * e at h1
    omega
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    have h4mB : 4 * m * potB H ≤ 4 * m * e := by
      have h1 : potB H ≤ e := by omega
      exact Nat.mul_le_mul_left (4 * m) h1
    suffices h : 4 * m * e + 1 ≤ (m - A) * (m - A) from by linarith
    have hm3e : 3 * (e - 1) ≤ m := hmA.le
    change 4 * m * e + 1 ≤ (m - 3 * (e - 1)) * (m - 3 * (e - 1))
    zify [hm3e, he_pos]
    have hmZ : (9 : ℤ) * e ≤ m := by exact_mod_cast hm
    have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
    set u : ℤ := m - 9 * e
    have hu_nn : 0 ≤ u := by linarith
    have hm_eq : (m : ℤ) = u + 9 * e := by linarith
    have hpoly : ((m : ℤ) - 3 * (e - 1)) ^ 2 - 4 * m * e =
        u ^ 2 + 8 * e * u + 6 * u + 36 * e + 9 := by
      rw [hm_eq]; ring
    have hpos : 0 ≤ u ^ 2 + 8 * e * u + 6 * u := by
      have h1 : 0 ≤ u ^ 2 := sq_nonneg u
      have h2 : 0 ≤ e * u := mul_nonneg (by linarith) hu_nn
      linarith
    nlinarith
  exact hasRainbow_of_potential_disc c hn H hk A hA hmA hdisc ht

/-- **Track C1 4-Degenerate Corollary (`d ≤ 4`)**: `100 * m ≥ 1275 * e` (since `12.75 > 7 + √33`). -/
theorem hasRainbow_4deg_1275 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 4)
    (hm : 1275 * H.edgeFinset.card ≤ 100 * m)
    (ht : 2 * (m - 4 * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t) :
    HasRainbow c H := by
  set e := H.edgeFinset.card
  let A := 4 * (e - 1)
  have hA : ∀ i : Fin k, backDeg H i * prevEdges H i.val ≤ A := by
    intro i; by_cases h0 : backDeg H i = 0
    · simp [h0]
    · exact Nat.mul_le_mul (hd i) (prevEdges_lt_of_backDeg_pos H (by omega))
  have hmA : A < m := by
    have h1 : A ≤ 4 * e := Nat.mul_le_mul_left 4 (Nat.sub_le e 1)
    omega
  have hB : 2 * potB H ≤ 3 * e := two_mul_potB_le H 4 hd
  have hdisc : 4 * m * potB H + 1 ≤ (m - A) * (m - A) := by
    have h4mB : 4 * m * potB H ≤ 6 * m * e := by
      have h1 := Nat.mul_le_mul_left (2 * m) hB
      have h2 : 2 * m * (2 * potB H) = 4 * m * potB H := by ring
      have h3 : 2 * m * (3 * e) = 6 * m * e := by ring
      omega
    suffices h : 6 * m * e + 1 ≤ (m - A) * (m - A) from by linarith
    have hm4e : 4 * (e - 1) ≤ m := hmA.le
    change 6 * m * e + 1 ≤ (m - 4 * (e - 1)) * (m - 4 * (e - 1))
    zify [hm4e, he_pos]
    have hmZ : (1275 : ℤ) * e ≤ 100 * m := by exact_mod_cast hm
    have heZ : (1 : ℤ) ≤ e := by exact_mod_cast he_pos
    set u : ℤ := 100 * m - 1275 * e
    have hu_nn : 0 ≤ u := by linarith
    have hpoly : 10000 * (((m : ℤ) - 4 * (e - 1)) ^ 2 - 6 * m * e) =
        u ^ 2 + 1150 * e * u + 800 * u + 625 * e ^ 2 + 700000 * e + 160000 := by
      have hm_eq : 100 * (m : ℤ) = u + 1275 * e := by linarith
      calc 10000 * (((m : ℤ) - 4 * (e - 1)) ^ 2 - 6 * m * e)
          = (100 * (m : ℤ) - 400 * e + 400) ^ 2 - 600 * (100 * m) * e := by ring
        _ = (u + 1275 * e - 400 * e + 400) ^ 2 - 600 * (u + 1275 * e) * e := by rw [hm_eq]
        _ = u ^ 2 + 1150 * e * u + 800 * u + 625 * e ^ 2 + 700000 * e + 160000 := by ring
    have hpos : 0 ≤ u ^ 2 + 1150 * e * u + 800 * u + 625 * e ^ 2 + 700000 * e := by positivity
    nlinarith
  exact hasRainbow_of_potential_disc c hn H hk A hA hmA hdisc ht

/-! ### 5. End-to-End Tier A Linear `r K_3` Theorem (Track C2) -/

/-- Ordered rainbow triangles with legs in `C0` and base color `g` (all three colors distinct). -/
def F0 {n m t : ℕ} (c : BalancedColoring n m t) (C0 : Finset (Fin m)) (g : Fin m) : ℕ :=
  ∑ p ∈ C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g), triCount c p.1 p.2 g

private lemma triCount_swap12 {n m t : ℕ} (c : BalancedColoring n m t) (a b g : Fin m) :
    triCount c a b g = triCount c b a g := by
  unfold triCount
  refine Finset.card_bij (fun p _ => (p.2.2, p.2.1, p.1)) ?_ ?_ ?_
  · intro ⟨u, v, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨huv, hvw, huw, ha, hb, hg⟩
    exact ⟨hvw.symm, huv.symm, huw.symm, by rwa [c.symm w v], by rwa [c.symm v u], by rwa [c.symm w u]⟩
  · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨w, v, u⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hwv, hvu, hwu, hb, ha, hg⟩
    refine ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hvu.symm, hwv.symm, hwu.symm, by rwa [c.symm u v], by rwa [c.symm v w], by rwa [c.symm u w]⟩, rfl⟩

private lemma triCount_swap23 {n m t : ℕ} (c : BalancedColoring n m t) (a b g : Fin m) :
    triCount c a b g = triCount c a g b := by
  unfold triCount
  refine Finset.card_bij (fun p _ => (p.2.1, p.1, p.2.2)) ?_ ?_ ?_
  · intro ⟨u, v, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rcases hp with ⟨huv, hvw, huw, ha, hb, hg⟩
    exact ⟨huv.symm, huw, hvw, by rwa [c.symm v u], hg, hb⟩
  · intro ⟨u1, v1, w1⟩ _ ⟨u2, v2, w2⟩ _ h
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl
  · intro ⟨v, u, w⟩ hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rcases hp with ⟨hvu, huw, hvw, ha, hg, hb⟩
    refine ⟨(u, v, w), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hvu.symm, hvw, huw, by rwa [c.symm u v], hb, hg⟩, rfl⟩

private lemma sum_union_le_nat {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℕ) :
    ∑ x ∈ s ∪ t, f x ≤ (∑ x ∈ s, f x) + ∑ x ∈ t, f x := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  omega

private lemma sum_biUnion_le_nat {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℕ) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_nat _ _ f).trans (Nat.add_le_add_left ih _)

private lemma sum_F0_eq {n m t : ℕ} (c : BalancedColoring n m t) (C0 : Finset (Fin m)) :
    ∑ g : Fin m, F0 c C0 g =
      ∑ p ∈ C0.offDiag, ∑ g ∈ (Finset.univ.erase p.1).erase p.2, triCount c p.1 p.2 g := by
  unfold F0
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hsub : (Finset.univ.erase p.1).erase p.2 = Finset.univ.filter (fun g : Fin m => p.1 ≠ g ∧ p.2 ≠ g) := by
    ext g; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and, ne_comm]
    exact and_comm
  rw [hsub, Finset.sum_filter]

private lemma sum_F0_fix_first_le {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) {a g : Fin m} (hag : a ≠ g) :
    ∑ b ∈ (C0.erase a).erase g, triCount c a b g ≤ n * t ^ 2 := by
  calc ∑ b ∈ (C0.erase a).erase g, triCount c a b g
      = ∑ b ∈ (C0.erase a).erase g, triCount c a g b :=
        Finset.sum_congr rfl fun b _ => triCount_swap23 c a b g
    _ ≤ ∑ b ∈ (Finset.univ.erase a).erase g, triCount c a g b := by
        refine Finset.sum_le_sum_of_subset fun b hb => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hb ⊢
        exact ⟨hb.1, hb.2.1⟩
    _ ≤ n * t ^ 2 := sum_triCount_pair_le c hag

private lemma sum_F0_fix_second_le {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) {b g : Fin m} (hbg : b ≠ g) :
    ∑ a ∈ (C0.erase b).erase g, triCount c a b g ≤ n * t ^ 2 := by
  calc ∑ a ∈ (C0.erase b).erase g, triCount c a b g
      = ∑ a ∈ (C0.erase b).erase g, triCount c b a g :=
        Finset.sum_congr rfl fun a _ => triCount_swap12 c a b g
    _ ≤ n * t ^ 2 := sum_F0_fix_first_le c C0 hbg

private lemma F0_le_mul_n_t_sq {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (g : Fin m) :
    F0 c C0 g ≤ C0.card * (n * t ^ 2) := by
  unfold F0
  have hrew : ∑ p ∈ C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g), triCount c p.1 p.2 g ≤
      ∑ a ∈ C0.erase g, ∑ b ∈ (C0.erase a).erase g, triCount c a b g := by
    have hpart : C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g) =
        (C0.erase g).biUnion (fun a => ((C0.erase a).erase g).image (a, ·)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_biUnion, Finset.mem_erase,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb, hab⟩, hag, hbg⟩
        exact ⟨a, ⟨hag, ha⟩, b, ⟨hbg, hab.symm, hb⟩, rfl, rfl⟩
      · rintro ⟨a', ⟨hag, ha'⟩, b', ⟨hbg, hab, hb'⟩, rfl, rfl⟩
        exact ⟨⟨ha', hb', hab.symm⟩, hag, hbg⟩
    rw [hpart, Finset.sum_biUnion]
    · apply le_of_eq
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    · intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2; simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h1 with ⟨_, _, rfl, _⟩; rcases h2 with ⟨_, _, he, _⟩; exact hne he.symm
  refine hrew.trans ?_
  calc ∑ a ∈ C0.erase g, ∑ b ∈ (C0.erase a).erase g, triCount c a b g
      ≤ ∑ _a ∈ C0.erase g, (n * t ^ 2) :=
        Finset.sum_le_sum fun a ha => sum_F0_fix_first_le c C0 (Finset.mem_erase.mp ha).1
    _ = (C0.erase g).card * (n * t ^ 2) := by simp [Finset.sum_const, smul_eq_mul]
    _ ≤ C0.card * (n * t ^ 2) := Nat.mul_le_mul_right _ (Finset.card_erase_le)

private lemma F0_using_color_le {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (g col : Fin m) :
    ∑ p ∈ (C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g)).filter (fun p => p.1 = col ∨ p.2 = col),
      triCount c p.1 p.2 g ≤ 2 * (n * t ^ 2) := by
  by_cases hcg : col = g
  · subst hcg
    have hemp : (C0.offDiag.filter (fun p => p.1 ≠ col ∧ p.2 ≠ col)).filter
        (fun p => p.1 = col ∨ p.2 = col) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, h1, h2⟩, rfl | rfl⟩ <;> [exact h1 rfl; exact h2 rfl]
    simp [hemp]
  · set S := C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g)
    have hsub : S.filter (fun p => p.1 = col ∨ p.2 = col) ⊆
        ((C0.erase col).erase g).image (col, ·) ∪ ((C0.erase col).erase g).image (·, col) := by
      intro ⟨a, b⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_union, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq] at hp ⊢
      rcases hp with ⟨⟨⟨ha, hb, hab⟩, hag, hbg⟩, rfl | rfl⟩
      · left; exact ⟨b, ⟨hbg, hab.symm, hb⟩, rfl, rfl⟩
      · right; exact ⟨a, ⟨hag, hab, ha⟩, rfl, rfl⟩
    calc ∑ p ∈ S.filter (fun p => p.1 = col ∨ p.2 = col), triCount c p.1 p.2 g
        ≤ ∑ p ∈ ((C0.erase col).erase g).image (col, ·) ∪ ((C0.erase col).erase g).image (·, col),
            triCount c p.1 p.2 g := Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ p ∈ ((C0.erase col).erase g).image (col, ·), triCount c p.1 p.2 g) +
          (∑ p ∈ ((C0.erase col).erase g).image (·, col), triCount c p.1 p.2 g) :=
          sum_union_le_nat _ _ _
      _ = (∑ b ∈ (C0.erase col).erase g, triCount c col b g) +
          (∑ a ∈ (C0.erase col).erase g, triCount c a col g) := by
          rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
              Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
      _ ≤ n * t ^ 2 + n * t ^ 2 :=
          Nat.add_le_add (sum_F0_fix_first_le c C0 hcg) (sum_F0_fix_second_le c C0 hcg)
      _ = 2 * (n * t ^ 2) := by ring

private lemma F0_containing_vertex_le {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 : Finset (Fin m)) (g : Fin m) (x : Fin n) :
    ∑ p ∈ C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g),
      (Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
        (q.1 = x ∨ q.2.1 = x ∨ q.2.2 = x) ∧
        q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
        c.color q.1 q.2.1 = p.1 ∧ c.color q.2.1 q.2.2 = p.2 ∧ c.color q.1 q.2.2 = g)).card ≤
      2 * C0.card * t ^ 2 + n * t := by
  let P := C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g)
  let Q (p : Fin m × Fin m) := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
    (q.1 = x ∨ q.2.1 = x ∨ q.2.2 = x) ∧
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
    c.color q.1 q.2.1 = p.1 ∧ c.color q.2.1 q.2.2 = p.2 ∧ c.color q.1 q.2.2 = g)
  have hsum_eq : ∑ p ∈ P, (Q p).card = (P.biUnion Q).card := by
    symm
    refine Finset.card_biUnion fun p1 _ p2 _ hne => ?_
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro q h1 h2
    have a1 := (Finset.mem_filter.mp h1).2.2.2.2.2.1
    have b1 := (Finset.mem_filter.mp h1).2.2.2.2.2.2.1
    have a2 := (Finset.mem_filter.mp h2).2.2.2.2.2.1
    have b2 := (Finset.mem_filter.mp h2).2.2.2.2.2.2.1
    exact hne (Prod.ext (a1.symm.trans a2) (b1.symm.trans b2))
  rw [hsum_eq]
  let S1 := (C0.biUnion fun a => c.colorNeighbors x a).biUnion fun v =>
    (c.colorNeighbors x g).image fun w => (x, v, w)
  let S2 := (C0.biUnion fun b => c.colorNeighbors x b).biUnion fun u =>
    (c.colorNeighbors x g).image fun w => (w, u, x)
  let S3 := Finset.univ.biUnion fun u : Fin n =>
    (c.colorNeighbors u g).image fun w => (u, x, w)
  have hsub : P.biUnion Q ⊆ S1 ∪ S2 ∪ S3 := by
    intro ⟨u, v, w⟩ hq
    simp only [Finset.mem_biUnion, Q, Finset.mem_filter, Finset.mem_univ, true_and,
      P, Finset.mem_offDiag, Finset.mem_union, S1, S2, S3, Finset.mem_image,
      Prod.mk.injEq, BalancedColoring.mem_colorNeighbors] at hq ⊢
    rcases hq with ⟨⟨a, b⟩, ⟨⟨ha, hb, _⟩, _, _⟩, hx, huv, hvw, huw, hca, hcb, hcg⟩
    rcases hx with hx | hx | hx
    · subst hx; left; left
      exact ⟨v, ⟨a, ha, huv.symm, hca⟩, w, ⟨huw.symm, hcg⟩, rfl, rfl, rfl⟩
    · subst hx; right
      exact ⟨u, w, ⟨huw.symm, hcg⟩, rfl, rfl, rfl⟩
    · subst hx; left; right
      exact ⟨v, ⟨b, hb, hvw, by rwa [c.symm w v]⟩, u, ⟨huw, by rwa [c.symm w u]⟩, rfl, rfl, rfl⟩
  have hS1 : S1.card ≤ C0.card * t ^ 2 := by
    calc S1.card ≤ ∑ v ∈ C0.biUnion (fun a => c.colorNeighbors x a),
            ((c.colorNeighbors x g).image fun w => (x, v, w)).card := Finset.card_biUnion_le
      _ ≤ ∑ _v ∈ C0.biUnion (fun a => c.colorNeighbors x a), t :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [c.card_colorNeighbors])
      _ = (C0.biUnion (fun a => c.colorNeighbors x a)).card * t := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ a ∈ C0, (c.colorNeighbors x a).card) * t :=
          Nat.mul_le_mul_right t Finset.card_biUnion_le
      _ = C0.card * t ^ 2 := by
          simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
  have hS2 : S2.card ≤ C0.card * t ^ 2 := by
    calc S2.card ≤ ∑ u ∈ C0.biUnion (fun b => c.colorNeighbors x b),
            ((c.colorNeighbors x g).image fun w => (w, u, x)).card := Finset.card_biUnion_le
      _ ≤ ∑ _u ∈ C0.biUnion (fun b => c.colorNeighbors x b), t :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [c.card_colorNeighbors])
      _ = (C0.biUnion (fun b => c.colorNeighbors x b)).card * t := by
          simp [Finset.sum_const, smul_eq_mul]
      _ ≤ (∑ b ∈ C0, (c.colorNeighbors x b).card) * t :=
          Nat.mul_le_mul_right t Finset.card_biUnion_le
      _ = C0.card * t ^ 2 := by
          simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]; ring
  have hS3 : S3.card ≤ n * t := by
    calc S3.card ≤ ∑ u : Fin n, ((c.colorNeighbors u g).image fun w => (u, x, w)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _u : Fin n, t :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans (by rw [c.card_colorNeighbors])
      _ = n * t := by simp [Finset.sum_const, smul_eq_mul]
  calc (P.biUnion Q).card
      ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
    _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
    _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ C0.card * t ^ 2 + C0.card * t ^ 2 + n * t :=
        Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3
    _ = 2 * C0.card * t ^ 2 + n * t := by ring

/-- Extract a rainbow `(C0, C0, g)`-triangle avoiding vertex set `W` and color set `forbC`
whenever `F0 c C0 g` strictly exceeds the union-bound loss from `W` and `forbC`. -/
private lemma exists_F0_tri_avoiding {n m t : ℕ} (c : BalancedColoring n m t)
    (C0 forbC : Finset (Fin m)) (g : Fin m) (W : Finset (Fin n))
    (hgt : forbC.card * (2 * (n * t ^ 2)) + W.card * (2 * C0.card * t ^ 2 + n * t) < F0 c C0 g) :
    ∃ (a b : Fin m) (u v w : Fin n),
      a ∈ C0 ∧ b ∈ C0 ∧ a ≠ b ∧ a ≠ g ∧ b ≠ g ∧ a ∉ forbC ∧ b ∉ forbC ∧
      u ≠ v ∧ v ≠ w ∧ u ≠ w ∧ u ∉ W ∧ v ∉ W ∧ w ∉ W ∧
      c.color u v = a ∧ c.color v w = b ∧ c.color u w = g := by
  let P := C0.offDiag.filter (fun p => p.1 ≠ g ∧ p.2 ≠ g)
  let Pgood := P.filter (fun p => p.1 ∉ forbC ∧ p.2 ∉ forbC)
  let Pbad := P.filter (fun p => p.1 ∈ forbC ∨ p.2 ∈ forbC)
  have hPsplit : F0 c C0 g = (∑ p ∈ Pgood, triCount c p.1 p.2 g) +
      (∑ p ∈ Pbad, triCount c p.1 p.2 g) := by
    unfold F0
    have := Finset.sum_filter_add_sum_filter_not P (fun p => p.1 ∉ forbC ∧ p.2 ∉ forbC)
      (fun p => triCount c p.1 p.2 g)
    have hnot : P.filter (fun p => ¬(p.1 ∉ forbC ∧ p.2 ∉ forbC)) = Pbad := by
      ext p; simp only [Pbad, Finset.mem_filter]; tauto
    rw [hnot] at this; exact this.symm
  have hPbad_le : ∑ p ∈ Pbad, triCount c p.1 p.2 g ≤ forbC.card * (2 * (n * t ^ 2)) := by
    have hsub : Pbad ⊆ forbC.biUnion (fun col => P.filter (fun p => p.1 = col ∨ p.2 = col)) := by
      intro p hp
      simp only [Pbad, Finset.mem_filter, Finset.mem_biUnion] at hp ⊢
      rcases hp.2 with h1 | h2
      · exact ⟨p.1, h1, hp.1, Or.inl rfl⟩
      · exact ⟨p.2, h2, hp.1, Or.inr rfl⟩
    calc ∑ p ∈ Pbad, triCount c p.1 p.2 g
        ≤ ∑ p ∈ forbC.biUnion (fun col => P.filter (fun p => p.1 = col ∨ p.2 = col)),
            triCount c p.1 p.2 g := Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ col ∈ forbC, ∑ p ∈ P.filter (fun p => p.1 = col ∨ p.2 = col),
            triCount c p.1 p.2 g := sum_biUnion_le_nat _ _ _
      _ ≤ ∑ _col ∈ forbC, 2 * (n * t ^ 2) :=
          Finset.sum_le_sum fun col _ => F0_using_color_le c C0 g col
      _ = forbC.card * (2 * (n * t ^ 2)) := by simp [Finset.sum_const, smul_eq_mul]
  let Q (p : Fin m × Fin m) := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
    (q.1 ∈ W ∨ q.2.1 ∈ W ∨ q.2.2 ∈ W) ∧
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
    c.color q.1 q.2.1 = p.1 ∧ c.color q.2.1 q.2.2 = p.2 ∧ c.color q.1 q.2.2 = g)
  have hWbad_le : ∑ p ∈ Pgood, (Q p).card ≤ W.card * (2 * C0.card * t ^ 2 + n * t) := by
    let Qx (x : Fin n) (p : Fin m × Fin m) := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      (q.1 = x ∨ q.2.1 = x ∨ q.2.2 = x) ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
      c.color q.1 q.2.1 = p.1 ∧ c.color q.2.1 q.2.2 = p.2 ∧ c.color q.1 q.2.2 = g)
    have hpt : ∀ p ∈ Pgood, (Q p).card ≤ ∑ x ∈ W, (Qx x p).card := by
      intro p _
      have hsub : Q p ⊆ W.biUnion (fun x => Qx x p) := by
        intro q hq
        simp only [Q, Qx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hq ⊢
        rcases hq.1 with h1 | h2 | h3
        · exact ⟨q.1, h1, Or.inl rfl, hq.2⟩
        · exact ⟨q.2.1, h2, Or.inr (Or.inl rfl), hq.2⟩
        · exact ⟨q.2.2, h3, Or.inr (Or.inr rfl), hq.2⟩
      exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    calc ∑ p ∈ Pgood, (Q p).card
        ≤ ∑ p ∈ Pgood, ∑ x ∈ W, (Qx x p).card := Finset.sum_le_sum hpt
      _ = ∑ x ∈ W, ∑ p ∈ Pgood, (Qx x p).card := Finset.sum_comm
      _ ≤ ∑ x ∈ W, ∑ p ∈ P, (Qx x p).card :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ ∑ _x ∈ W, (2 * C0.card * t ^ 2 + n * t) :=
          Finset.sum_le_sum fun x _ => F0_containing_vertex_le c C0 g x
      _ = W.card * (2 * C0.card * t ^ 2 + n * t) := by simp [Finset.sum_const, smul_eq_mul]
  have hlt : ∑ p ∈ Pgood, (Q p).card < ∑ p ∈ Pgood, triCount c p.1 p.2 g := by omega
  have hex_p : ∃ p ∈ Pgood, (Q p).card < triCount c p.1 p.2 g := by
    by_contra hall
    push Not at hall
    exact absurd (Finset.sum_le_sum hall) (not_le_of_gt hlt)
  rcases hex_p with ⟨⟨a, b⟩, hp_mem, hq_lt⟩
  dsimp only at hq_lt
  let Tall := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
    q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
    c.color q.1 q.2.1 = a ∧ c.color q.2.1 q.2.2 = b ∧ c.color q.1 q.2.2 = g)
  have hnonemp : (Tall \ Q (a, b)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have h1 := Finset.card_sdiff_add_card_inter Tall (Q (a, b))
    have h2 : (Tall ∩ Q (a, b)).card ≤ (Q (a, b)).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hTall : Tall.card = triCount c a b g := rfl
    omega
  rcases hnonemp with ⟨⟨u, v, w⟩, hmem⟩
  have ha_all := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
  have hnotQ := (Finset.mem_sdiff.mp hmem).2
  have hnotW : u ∉ W ∧ v ∉ W ∧ w ∉ W := by
    refine ⟨?_, ?_, ?_⟩ <;> intro hW <;> apply hnotQ <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by tauto, ha_all⟩
  simp only [Pgood, P, Finset.mem_filter, Finset.mem_offDiag] at hp_mem
  exact ⟨a, b, u, v, w, hp_mem.1.1.1, hp_mem.1.1.2.1, hp_mem.1.1.2.2,
    hp_mem.1.2.1, hp_mem.1.2.2, hp_mem.2.1, hp_mem.2.2,
    ha_all.1, ha_all.2.1, ha_all.2.2.1, hnotW.1, hnotW.2.1, hnotW.2.2,
    ha_all.2.2.2.1, ha_all.2.2.2.2.1, ha_all.2.2.2.2.2⟩

/-- A valid packing of `s` vertex-disjoint, color-disjoint rainbow triangles in `c`. -/
def HasDisjointRainbowTriangles {n m t : ℕ} (c : BalancedColoring n m t) (s : ℕ) : Prop :=
  ∃ (a b g : Fin s → Fin m) (u v w : Fin s → Fin n),
    (∀ i : Fin s, a i ≠ b i ∧ b i ≠ g i ∧ a i ≠ g i) ∧
    (∀ i j : Fin s, i ≠ j → Disjoint ({a i, b i, g i} : Finset (Fin m)) {a j, b j, g j}) ∧
    (∀ i : Fin s, u i ≠ v i ∧ v i ≠ w i ∧ u i ≠ w i) ∧
    (∀ i j : Fin s, i ≠ j → Disjoint ({u i, v i, w i} : Finset (Fin n)) {u j, v j, w j}) ∧
    (∀ i : Fin s, c.color (u i) (v i) = a i ∧ c.color (v i) (w i) = b i ∧ c.color (u i) (w i) = g i)

private lemma hasRainbow_rK3_of_hasDisjoint {n m t r : ℕ} (c : BalancedColoring n m t)
    (h : HasDisjointRainbowTriangles c r) : HasRainbow c (graph_rK3 r) := by
  rcases h with ⟨a, b, g, u, v, w, hdist, hdisjC, hneV, hdisjV, hcols⟩
  let φ : Fin (3 * r) → Fin n := fun x =>
    let i : Fin r := ⟨x.val / 3, by omega⟩
    match x.val % 3 with
    | 0 => u i
    | 1 => v i
    | _ => w i
  have hmem_tri : ∀ x : Fin (3 * r),
      φ x ∈ ({u ⟨x.val / 3, by omega⟩, v ⟨x.val / 3, by omega⟩, w ⟨x.val / 3, by omega⟩} : Finset (Fin n)) := by
    intro x; dsimp [φ]
    have hmod : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    rcases hmod with h | h | h <;> simp [h]
  have hcol_edge : ∀ x y : Fin (3 * r), (graph_rK3 r).Adj x y →
      c.color (φ x) (φ y) ∈ ({a ⟨x.val / 3, by omega⟩, b ⟨x.val / 3, by omega⟩, g ⟨x.val / 3, by omega⟩} : Finset (Fin m)) := by
    intro x y ⟨hne, hdiv⟩
    let i : Fin r := ⟨x.val / 3, by omega⟩
    have hj : (⟨y.val / 3, by omega⟩ : Fin r) = i := Fin.ext hdiv.symm
    have hc := hcols i
    have hmx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
    have hmy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
    have hmn : x.val % 3 ≠ y.val % 3 := fun he => hne (Fin.ext (by omega))
    dsimp [φ]; rw [hj]
    rcases hmx with hx | hx | hx <;> rcases hmy with hy | hy | hy
    · omega
    · simp [hx, hy, i, hc.1]
    · simp [hx, hy, i, hc.2.2]
    · simp [hx, hy, i, c.symm (v i) (u i), hc.1]
    · omega
    · simp [hx, hy, i, hc.2.1]
    · simp [hx, hy, i, c.symm (w i) (u i), hc.2.2]
    · simp [hx, hy, i, c.symm (w i) (v i), hc.2.1]
    · omega
  have hinj : Function.Injective φ := by
    intro x y hxy
    let ix : Fin r := ⟨x.val / 3, by omega⟩
    let iy : Fin r := ⟨y.val / 3, by omega⟩
    by_cases hij : ix = iy
    · have hdiv : x.val / 3 = y.val / 3 := congrArg Fin.val hij
      have hnt := hneV ix
      have hmx : x.val % 3 = 0 ∨ x.val % 3 = 1 ∨ x.val % 3 = 2 := by omega
      have hmy : y.val % 3 = 0 ∨ y.val % 3 = 1 ∨ y.val % 3 = 2 := by omega
      dsimp [φ] at hxy
      rw [show (⟨y.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hdiv.symm] at hxy
      rcases hmx with hx | hx | hx <;> rcases hmy with hy | hy | hy
      · exact Fin.ext (by omega)
      · simp [hx, hy] at hxy; exact absurd hxy hnt.1
      · simp [hx, hy] at hxy; exact absurd hxy hnt.2.2
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.1
      · exact Fin.ext (by omega)
      · simp [hx, hy] at hxy; exact absurd hxy hnt.2.1
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.2.2
      · simp [hx, hy] at hxy; exact absurd hxy.symm hnt.2.1
      · exact Fin.ext (by omega)
    · exfalso
      exact Finset.disjoint_left.mp (hdisjV ix iy hij) (hmem_tri x) (hxy ▸ hmem_tri y)
  refine ⟨⟨φ, hinj⟩, ?_⟩
  intro x y p q hxy hpq hcol
  let ix : Fin r := ⟨x.val / 3, by omega⟩
  let ip : Fin r := ⟨p.val / 3, by omega⟩
  have hsame : ix = ip := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisjC ix ip hne) (hcol_edge x y hxy) (hcol ▸ hcol_edge p q hpq)
  have hdiv_xp : x.val / 3 = p.val / 3 := congrArg Fin.val hsame
  have hdiv_xy : x.val / 3 = y.val / 3 := hxy.2
  have hdiv_pq : p.val / 3 = q.val / 3 := hpq.2
  have hci := hcols ix
  have hdi := hdist ix
  have hn_xy : x.val % 3 ≠ y.val % 3 := fun he => hxy.1 (Fin.ext (by omega))
  have hn_pq : p.val % 3 ≠ q.val % 3 := fun he => hpq.1 (Fin.ext (by omega))
  have hval_pair : ∀ (x' y' : Fin (3 * r)), x'.val / 3 = ix.val → y'.val / 3 = ix.val →
      (x'.val % 3 = 0 ∧ y'.val % 3 = 1 ∨ x'.val % 3 = 1 ∧ y'.val % 3 = 0 → c.color (φ x') (φ y') = a ix) ∧
      (x'.val % 3 = 1 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 1 → c.color (φ x') (φ y') = b ix) ∧
      (x'.val % 3 = 0 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 0 → c.color (φ x') (φ y') = g ix) := by
    intro x' y' hx' hy'
    dsimp [φ]
    rw [show (⟨x'.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hx',
        show (⟨y'.val / 3, by omega⟩ : Fin r) = ix from Fin.ext hy']
    refine ⟨?_, ?_, ?_⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hci.1, c.symm (v ix) (u ix)]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hci.2.1, c.symm (w ix) (v ix)]
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> simp [h1, h2, hci.2.2, c.symm (w ix) (u ix)]
  have hclass : ∀ (x' y' : Fin (3 * r)), x'.val / 3 = ix.val → y'.val / 3 = ix.val →
      x'.val % 3 ≠ y'.val % 3 →
      (c.color (φ x') (φ y') = a ix ∧ (x'.val % 3 = 0 ∧ y'.val % 3 = 1 ∨ x'.val % 3 = 1 ∧ y'.val % 3 = 0)) ∨
      (c.color (φ x') (φ y') = b ix ∧ (x'.val % 3 = 1 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 1)) ∨
      (c.color (φ x') (φ y') = g ix ∧ (x'.val % 3 = 0 ∧ y'.val % 3 = 2 ∨ x'.val % 3 = 2 ∧ y'.val % 3 = 0)) := by
    intro x' y' hx' hy' hnm
    have hp := hval_pair x' y' hx' hy'
    have h1 : x'.val % 3 = 0 ∨ x'.val % 3 = 1 ∨ x'.val % 3 = 2 := by omega
    have h2 : y'.val % 3 = 0 ∨ y'.val % 3 = 1 ∨ y'.val % 3 = 2 := by omega
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
    · exact absurd (h1.trans h2.symm) hnm
    · exact Or.inl ⟨hp.1 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩
    · exact Or.inr (Or.inr ⟨hp.2.2 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inl ⟨hp.1 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩
    · exact absurd (h1.trans h2.symm) hnm
    · exact Or.inr (Or.inl ⟨hp.2.1 (Or.inl ⟨h1, h2⟩), Or.inl ⟨h1, h2⟩⟩)
    · exact Or.inr (Or.inr ⟨hp.2.2 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩)
    · exact Or.inr (Or.inl ⟨hp.2.1 (Or.inr ⟨h1, h2⟩), Or.inr ⟨h1, h2⟩⟩)
    · exact absurd (h1.trans h2.symm) hnm
  have hmk_eq : ∀ (u1 u2 : ℕ),
      (x.val % 3 = u1 ∧ y.val % 3 = u2 ∨ x.val % 3 = u2 ∧ y.val % 3 = u1) →
      (p.val % 3 = u1 ∧ q.val % 3 = u2 ∨ p.val % 3 = u2 ∧ q.val % 3 = u1) →
      s(x, y) = s(p, q) := by
    intro u1 u2 hxy' hpq'
    rcases hxy' with ⟨hx1, hy2⟩ | ⟨hx2, hy1⟩ <;> rcases hpq' with ⟨hp1, hq2⟩ | ⟨hp2, hq1⟩
    · rw [show x = p from Fin.ext (by omega), show y = q from Fin.ext (by omega)]
    · rw [show x = q from Fin.ext (by omega), show y = p from Fin.ext (by omega), Sym2.eq_swap]
    · rw [show x = q from Fin.ext (by omega), show y = p from Fin.ext (by omega), Sym2.eq_swap]
    · rw [show x = p from Fin.ext (by omega), show y = q from Fin.ext (by omega)]
  rcases hclass x y rfl hdiv_xy.symm hn_xy with ⟨hc1, hp1⟩ | ⟨hc1, hp1⟩ | ⟨hc1, hp1⟩ <;>
    rcases hclass p q hdiv_xp.symm (hdiv_pq.symm.trans hdiv_xp.symm) hn_pq with ⟨hc2, hp2⟩ | ⟨hc2, hp2⟩ | ⟨hc2, hp2⟩
  · exact hmk_eq 0 1 hp1 hp2
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdi.1
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdi.2.2
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdi.1
  · exact hmk_eq 1 2 hp1 hp2
  · exact absurd (hc1.symm.trans (hcol.trans hc2)) hdi.2.1
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdi.2.2
  · exact absurd (hc2.symm.trans (hcol.symm.trans hc1)) hdi.2.1
  · exact hmk_eq 0 2 hp1 hp2

/-- Extend a packing of `s` disjoint rainbow triangles by 1 triangle (keeping all `s` old ones). -/
private lemma extend_disjoint_rainbow {n m t s : ℕ} (c : BalancedColoring n m t)
    (a b g : Fin s → Fin m) (u v w : Fin s → Fin n)
    (hdist : ∀ i, a i ≠ b i ∧ b i ≠ g i ∧ a i ≠ g i)
    (hdisjC : ∀ i j, i ≠ j → Disjoint ({a i, b i, g i} : Finset (Fin m)) {a j, b j, g j})
    (hneV : ∀ i, u i ≠ v i ∧ v i ≠ w i ∧ u i ≠ w i)
    (hdisjV : ∀ i j, i ≠ j → Disjoint ({u i, v i, w i} : Finset (Fin n)) {u j, v j, w j})
    (hcols : ∀ i, c.color (u i) (v i) = a i ∧ c.color (v i) (w i) = b i ∧ c.color (u i) (w i) = g i)
    (an bn gn : Fin m) (un vn wn : Fin n)
    (hnd : an ≠ bn ∧ bn ≠ gn ∧ an ≠ gn)
    (hnC : ∀ i, Disjoint ({an, bn, gn} : Finset (Fin m)) {a i, b i, g i})
    (hnv : un ≠ vn ∧ vn ≠ wn ∧ un ≠ wn)
    (hnV : ∀ i, Disjoint ({un, vn, wn} : Finset (Fin n)) {u i, v i, w i})
    (hnc : c.color un vn = an ∧ c.color vn wn = bn ∧ c.color un wn = gn) :
    HasDisjointRainbowTriangles c (s + 1) := by
  let a' : Fin (s + 1) → Fin m := Fin.snoc a an
  let b' : Fin (s + 1) → Fin m := Fin.snoc b bn
  let g' : Fin (s + 1) → Fin m := Fin.snoc g gn
  let u' : Fin (s + 1) → Fin n := Fin.snoc u un
  let v' : Fin (s + 1) → Fin n := Fin.snoc v vn
  let w' : Fin (s + 1) → Fin n := Fin.snoc w wn
  refine ⟨a', b', g', u', v', w', ?_, ?_, ?_, ?_, ?_⟩
  · intro i; refine Fin.lastCases ?_ ?_ i
    · simpa [a', b', g'] using hnd
    · intro j; simpa [a', b', g'] using hdist j
  · intro i j hij
    by_cases hi : i = Fin.last s
    · subst hi
      by_cases hj : j = Fin.last s
      · exact absurd hj hij.symm
      · let j0 : Fin s := ⟨j.val, by have := j.isLt; have : j.val ≠ s := fun h => hj (Fin.ext h); omega⟩
        have hjeq : j = j0.castSucc := Fin.ext rfl
        rw [hjeq]; simpa [a', b', g'] using hnC j0
    · let i0 : Fin s := ⟨i.val, by have := i.isLt; have : i.val ≠ s := fun h => hi (Fin.ext h); omega⟩
      have hieq : i = i0.castSucc := Fin.ext rfl
      rw [hieq]
      by_cases hj : j = Fin.last s
      · subst hj; simpa [a', b', g'] using (hnC i0).symm
      · let j0 : Fin s := ⟨j.val, by have := j.isLt; have : j.val ≠ s := fun h => hj (Fin.ext h); omega⟩
        have hjeq : j = j0.castSucc := Fin.ext rfl
        rw [hjeq]
        have hne : i0 ≠ j0 := fun h => hij (by rw [hieq, hjeq, h])
        simpa [a', b', g'] using hdisjC i0 j0 hne
  · intro i; refine Fin.lastCases ?_ ?_ i
    · simpa [u', v', w'] using hnv
    · intro j; simpa [u', v', w'] using hneV j
  · intro i j hij
    by_cases hi : i = Fin.last s
    · subst hi
      by_cases hj : j = Fin.last s
      · exact absurd hj hij.symm
      · let j0 : Fin s := ⟨j.val, by have := j.isLt; have : j.val ≠ s := fun h => hj (Fin.ext h); omega⟩
        have hjeq : j = j0.castSucc := Fin.ext rfl
        rw [hjeq]; simpa [u', v', w'] using hnV j0
    · let i0 : Fin s := ⟨i.val, by have := i.isLt; have : i.val ≠ s := fun h => hi (Fin.ext h); omega⟩
      have hieq : i = i0.castSucc := Fin.ext rfl
      rw [hieq]
      by_cases hj : j = Fin.last s
      · subst hj; simpa [u', v', w'] using (hnV i0).symm
      · let j0 : Fin s := ⟨j.val, by have := j.isLt; have : j.val ≠ s := fun h => hj (Fin.ext h); omega⟩
        have hjeq : j = j0.castSucc := Fin.ext rfl
        rw [hjeq]
        have hne : i0 ≠ j0 := fun h => hij (by rw [hieq, hjeq, h])
        simpa [u', v', w'] using hdisjV i0 j0 hne
  · intro i; refine Fin.lastCases ?_ ?_ i
    · simpa [a', b', g', u', v', w'] using hnc
    · intro j; simpa [a', b', g', u', v', w'] using hcols j

/-- Replace triangle `i0` with two vertex- and color-disjoint rainbow triangles using only
`i0`'s colors plus colors from `C0` (1-to-2 swap!). -/
private lemma swap_one_to_two_disjoint {n m t s : ℕ} (c : BalancedColoring n m t)
    (a b g : Fin s → Fin m) (u v w : Fin s → Fin n)
    (hdist : ∀ i, a i ≠ b i ∧ b i ≠ g i ∧ a i ≠ g i)
    (hdisjC : ∀ i j, i ≠ j → Disjoint ({a i, b i, g i} : Finset (Fin m)) {a j, b j, g j})
    (hneV : ∀ i, u i ≠ v i ∧ v i ≠ w i ∧ u i ≠ w i)
    (hdisjV : ∀ i j, i ≠ j → Disjoint ({u i, v i, w i} : Finset (Fin n)) {u j, v j, w j})
    (hcols : ∀ i, c.color (u i) (v i) = a i ∧ c.color (v i) (w i) = b i ∧ c.color (u i) (w i) = g i)
    (i0 : Fin s)
    (g1 g2 : Fin m) (hg1 : g1 ∈ ({a i0, b i0, g i0} : Finset (Fin m)))
    (hg2 : g2 ∈ ({a i0, b i0, g i0} : Finset (Fin m))) (_hg12 : g1 ≠ g2)
    (a1 b1 a2 b2 : Fin m) (u1 v1 w1 u2 v2 w2 : Fin n)
    (hC0_disj : ∀ col, col ∈ ({a1, b1, a2, b2} : Finset (Fin m)) →
      ∀ j : Fin s, col ∉ ({a j, b j, g j} : Finset (Fin m)))
    (hnd1 : a1 ≠ b1 ∧ b1 ≠ g1 ∧ a1 ≠ g1)
    (hnd2 : a2 ≠ b2 ∧ b2 ≠ g2 ∧ a2 ≠ g2)
    (hd12C : Disjoint ({a1, b1, g1} : Finset (Fin m)) {a2, b2, g2})
    (hnv1 : u1 ≠ v1 ∧ v1 ≠ w1 ∧ u1 ≠ w1)
    (hnv2 : u2 ≠ v2 ∧ v2 ≠ w2 ∧ u2 ≠ w2)
    (hd12V : Disjoint ({u1, v1, w1} : Finset (Fin n)) {u2, v2, w2})
    (hW1 : ∀ j : Fin s, j ≠ i0 → Disjoint ({u1, v1, w1} : Finset (Fin n)) {u j, v j, w j})
    (hW2 : ∀ j : Fin s, j ≠ i0 → Disjoint ({u2, v2, w2} : Finset (Fin n)) {u j, v j, w j})
    (hc1 : c.color u1 v1 = a1 ∧ c.color v1 w1 = b1 ∧ c.color u1 w1 = g1)
    (hc2 : c.color u2 v2 = a2 ∧ c.color v2 w2 = b2 ∧ c.color u2 w2 = g2) :
    HasDisjointRainbowTriangles c (s + 1) := by
  let a' : Fin (s + 1) → Fin m := Function.update (Fin.snoc a a2) i0.castSucc a1
  let b' : Fin (s + 1) → Fin m := Function.update (Fin.snoc b b2) i0.castSucc b1
  let g' : Fin (s + 1) → Fin m := Function.update (Fin.snoc g g2) i0.castSucc g1
  let u' : Fin (s + 1) → Fin n := Function.update (Fin.snoc u u2) i0.castSucc u1
  let v' : Fin (s + 1) → Fin n := Function.update (Fin.snoc v v2) i0.castSucc v1
  let w' : Fin (s + 1) → Fin n := Function.update (Fin.snoc w w2) i0.castSucc w1
  have hmem_old : ∀ (k : Fin (s + 1)), k ≠ i0.castSucc → k ≠ Fin.last s →
      ∃ j : Fin s, j ≠ i0 ∧ k = j.castSucc := by
    intro k hk1 hk2
    refine ⟨⟨k.val, by have := k.isLt; have : k.val ≠ s := fun h => hk2 (Fin.ext h); omega⟩, ?_, ?_⟩
    · intro h; apply hk1; exact Fin.ext (by simpa using congrArg Fin.val h)
    · exact Fin.ext rfl
  have hC_old : ∀ j : Fin s, j ≠ i0 →
      Disjoint ({a1, b1, g1} : Finset (Fin m)) {a j, b j, g j} ∧
      Disjoint ({a2, b2, g2} : Finset (Fin m)) {a j, b j, g j} := by
    intro j hj
    have hd_ij := hdisjC i0 j hj.symm
    constructor <;> rw [Finset.disjoint_left] <;> intro x hx1 hx2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with hx1 | hx1 | hx1
      · exact hC0_disj x (by simp [hx1]) j hx2
      · exact hC0_disj x (by simp [hx1]) j hx2
      · exact Finset.disjoint_left.mp hd_ij (hx1 ▸ hg1) hx2
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with hx1 | hx1 | hx1
      · exact hC0_disj x (by simp [hx1]) j hx2
      · exact hC0_disj x (by simp [hx1]) j hx2
      · exact Finset.disjoint_left.mp hd_ij (hx1 ▸ hg2) hx2
  have hne_last : i0.castSucc ≠ Fin.last s := fun h => by
    have := congrArg Fin.val h; dsimp at this; omega
  refine ⟨a', b', g', u', v', w', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    by_cases h1 : k = i0.castSucc
    · subst h1; simpa [a', b', g'] using hnd1
    · by_cases h2 : k = Fin.last s
      · subst h2; simp [a', b', g', Function.update_of_ne hne_last.symm, hnd2]
      · rcases hmem_old k h1 h2 with ⟨j, _, rfl⟩
        simp [a', b', g', Function.update_of_ne h1, hdist j]
  · intro k1 k2 hne
    by_cases h1a : k1 = i0.castSucc
    · subst h1a
      by_cases h2b : k2 = Fin.last s
      · subst h2b; simp [a', b', g', Function.update_of_ne hne_last.symm, hd12C]
      · rcases hmem_old k2 hne.symm h2b with ⟨j, hj, rfl⟩
        simp [a', b', g', Function.update_of_ne hne.symm, (hC_old j hj).1]
    · by_cases h1b : k1 = Fin.last s
      · subst h1b
        by_cases h2a : k2 = i0.castSucc
        · subst h2a; simp [a', b', g', Function.update_of_ne hne_last.symm, hd12C.symm]
        · rcases hmem_old k2 h2a hne.symm with ⟨j, hj, rfl⟩
          simp [a', b', g', Function.update_of_ne hne_last.symm, Function.update_of_ne h2a, (hC_old j hj).2]
      · rcases hmem_old k1 h1a h1b with ⟨j1, hj1, rfl⟩
        by_cases h2a : k2 = i0.castSucc
        · subst h2a; simp [a', b', g', Function.update_of_ne h1a, (hC_old j1 hj1).1.symm]
        · by_cases h2b : k2 = Fin.last s
          · subst h2b
            simp [a', b', g', Function.update_of_ne h1a, Function.update_of_ne hne_last.symm, (hC_old j1 hj1).2.symm]
          · rcases hmem_old k2 h2a h2b with ⟨j2, _, rfl⟩
            have hjne : j1 ≠ j2 := fun h => hne (by subst h; rfl)
            simp [a', b', g', Function.update_of_ne h1a, Function.update_of_ne h2a, hdisjC j1 j2 hjne]
  · intro k
    by_cases h1 : k = i0.castSucc
    · subst h1; simpa [u', v', w'] using hnv1
    · by_cases h2 : k = Fin.last s
      · subst h2; simp [u', v', w', Function.update_of_ne hne_last.symm, hnv2]
      · rcases hmem_old k h1 h2 with ⟨j, _, rfl⟩
        simp [u', v', w', Function.update_of_ne h1, hneV j]
  · intro k1 k2 hne
    by_cases h1a : k1 = i0.castSucc
    · subst h1a
      by_cases h2b : k2 = Fin.last s
      · subst h2b; simp [u', v', w', Function.update_of_ne hne_last.symm, hd12V]
      · rcases hmem_old k2 hne.symm h2b with ⟨j, hj, rfl⟩
        simp [u', v', w', Function.update_of_ne hne.symm, hW1 j hj]
    · by_cases h1b : k1 = Fin.last s
      · subst h1b
        by_cases h2a : k2 = i0.castSucc
        · subst h2a; simp [u', v', w', Function.update_of_ne hne_last.symm, hd12V.symm]
        · rcases hmem_old k2 h2a hne.symm with ⟨j, hj, rfl⟩
          simp [u', v', w', Function.update_of_ne hne_last.symm, Function.update_of_ne h2a, hW2 j hj]
      · rcases hmem_old k1 h1a h1b with ⟨j1, hj1, rfl⟩
        by_cases h2a : k2 = i0.castSucc
        · subst h2a; simp [u', v', w', Function.update_of_ne h1a, (hW1 j1 hj1).symm]
        · by_cases h2b : k2 = Fin.last s
          · subst h2b
            simp [u', v', w', Function.update_of_ne h1a, Function.update_of_ne hne_last.symm, (hW2 j1 hj1).symm]
          · rcases hmem_old k2 h2a h2b with ⟨j2, _, rfl⟩
            have hjne : j1 ≠ j2 := fun h => hne (by subst h; rfl)
            simp [u', v', w', Function.update_of_ne h1a, Function.update_of_ne h2a, hdisjV j1 j2 hjne]
  · intro k
    by_cases h1 : k = i0.castSucc
    · subst h1; simpa [a', b', g', u', v', w'] using hc1
    · by_cases h2 : k = Fin.last s
      · subst h2; simp [a', b', g', u', v', w', Function.update_of_ne hne_last.symm, hc2]
      · rcases hmem_old k h1 h2 with ⟨j, _, rfl⟩
        simp [a', b', g', u', v', w', Function.update_of_ne h1, hcols j]

/-- **Track C2 End-to-End Tier A Linear `r K_3` Theorem**:
For every `r ≥ 1`, `m ≥ 4 * r + 8`, and `t ≥ 9 * r * m + 18 * r`, every balanced
`m`-coloring of `K_{mt+1}` contains a rainbow `r K_3`!
(Zero axioms, zero `sorry`, zero external assumptions — 1-to-2 swap + `sum_triCount_subset_ge`.) -/
theorem hasRainbow_rK3_linear {n m t r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hm : 4 * r + 8 ≤ m) (ht : 9 * r * m + 18 * r ≤ t) :
    HasRainbow c (graph_rK3 r) := by
  by_contra hno
  -- Pick maximal s < r with HasDisjointRainbowTriangles c s
  have h0 : HasDisjointRainbowTriangles c 0 :=
    ⟨Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
     fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  have hnot_r : ¬ HasDisjointRainbowTriangles c r := fun h => hno (hasRainbow_rK3_of_hasDisjoint c h)
  have hex_max : ∃ s < r, HasDisjointRainbowTriangles c s ∧ ¬ HasDisjointRainbowTriangles c (s + 1) := by
    have haux : ∀ k ≤ r, HasDisjointRainbowTriangles c k →
        ∃ s < r, HasDisjointRainbowTriangles c s ∧ ¬ HasDisjointRainbowTriangles c (s + 1) := by
      intro k hk hck
      induction hrem : r - k generalizing k with
      | zero =>
        have hkr : k = r := by omega
        subst hkr; exact absurd hck hnot_r
      | succ d ih =>
        by_cases hsucc : HasDisjointRainbowTriangles c (k + 1)
        · exact ih (k + 1) (by omega) hsucc (by omega)
        · exact ⟨k, by omega, hck, hsucc⟩
    exact haux 0 (by omega) h0
  rcases hex_max with ⟨s, hs_lt, ⟨a, b, g, u, v, w, hdist, hdisjC, hneV, hdisjV, hcols⟩, hmax⟩
  let Cused : Finset (Fin m) := Finset.univ.biUnion fun i : Fin s => {a i, b i, g i}
  let C0 : Finset (Fin m) := Finset.univ \ Cused
  let W : Finset (Fin n) := Finset.univ.biUnion fun i : Fin s => {u i, v i, w i}
  have hcard_Cused : Cused.card = 3 * s := by
    rw [Finset.card_biUnion]
    · have h3 : ∀ i : Fin s, ({a i, b i, g i} : Finset (Fin m)).card = 3 := by
        intro i; rcases hdist i with ⟨hab, hbg, hag⟩
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hbg]
        · simp [hab, hag]
      simp [h3, Finset.sum_const, smul_eq_mul, mul_comm]
    · intro i _ j _ hne; exact hdisjC i j hne
  have hcard_W : W.card ≤ 3 * s := by
    calc W.card ≤ ∑ i : Fin s, ({u i, v i, w i} : Finset (Fin n)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin s, 3 := Finset.sum_le_sum fun i _ =>
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)
      _ = 3 * s := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
  set m0 := C0.card
  have hm0_eq : m0 = m - 3 * s := by
    have h := Finset.card_sdiff_add_card_inter Finset.univ Cused
    have hsub : Finset.univ ∩ Cused = Cused := Finset.univ_inter Cused
    rw [hsub, hcard_Cused, Finset.card_univ, Fintype.card_fin] at h
    exact Nat.eq_sub_of_add_eq h
  have hm0_lb : s + 12 ≤ m0 := by omega
  have hm0_ub : m0 ≤ m := by omega
  -- Lower bound from sum_triCount_subset_ge
  have hLB : n * t ^ 2 * (m0 * (m0 - 3)) ≤ ∑ col : Fin m, F0 c C0 col := by
    have h1 := sum_triCount_subset_ge c C0
    rw [← sum_F0_eq] at h1
    change n * m0 * (m0 - 1) * t ^ 2 ≤ (∑ col : Fin m, F0 c C0 col) + 2 * n * m0 * t * (t - 1) at h1
    have h2 : 2 * n * m0 * t * (t - 1) ≤ 2 * n * m0 * t ^ 2 := by
      have hts : t * (t - 1) ≤ t ^ 2 := by
        calc t * (t - 1) ≤ t * t := Nat.mul_le_mul_left t (Nat.sub_le t 1)
          _ = t ^ 2 := by ring
      calc 2 * n * m0 * t * (t - 1) = (2 * n * m0) * (t * (t - 1)) := by ring
        _ ≤ (2 * n * m0) * t ^ 2 := Nat.mul_le_mul_left (2 * n * m0) hts
        _ = 2 * n * m0 * t ^ 2 := by ring
    have h3 : n * m0 * (m0 - 1) * t ^ 2 = n * t ^ 2 * (m0 * (m0 - 3)) + 2 * n * m0 * t ^ 2 := by
      zify [(show 1 ≤ m0 by omega), (show 3 ≤ m0 by omega)]; ring
    linarith
  -- Split ∑ col, F0 c C0 col = ∑ col ∈ C0, F0 + ∑ col ∈ Cused, F0
  have hsplit_F0 : ∑ col : Fin m, F0 c C0 col =
      (∑ col ∈ C0, F0 c C0 col) + (∑ col ∈ Cused, F0 c C0 col) := by
    have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun col => col ∈ C0) (F0 c C0)
    have h1 : Finset.univ.filter (fun col => col ∈ C0) = C0 := by ext x; simp
    have h2 : Finset.univ.filter (fun col => col ∉ C0) = Cused := by
      ext x; simp [C0]
    rw [h1, h2] at this; exact this.symm
  -- Bound 1: No triple in C0 has triCount > 9 * s * t^2
  have hC0_pt : ∀ (x y z : Fin m), x ∈ C0 → y ∈ C0 → z ∈ C0 →
      x ≠ y → y ≠ z → x ≠ z → triCount c x y z ≤ 9 * s * t ^ 2 := by
    intro x y z hx hy hz hxy hyz hxz
    by_contra hgt
    push Not at hgt
    let Tall := Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
      c.color q.1 q.2.1 = x ∧ c.color q.2.1 q.2.2 = y ∧ c.color q.1 q.2.2 = z)
    let Tbad := W.biUnion fun vx => Finset.univ.filter (fun q : Fin n × Fin n × Fin n =>
      (q.1 = vx ∨ q.2.1 = vx ∨ q.2.2 = vx) ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 ∧
      c.color q.1 q.2.1 = x ∧ c.color q.2.1 q.2.2 = y ∧ c.color q.1 q.2.2 = z)
    have hbad_le : Tbad.card ≤ 9 * s * t ^ 2 := by
      calc Tbad.card ≤ ∑ vx ∈ W, 3 * t ^ 2 :=
            Finset.card_biUnion_le.trans
              (Finset.sum_le_sum fun vx _ => card_tri_containing_le c x y z vx)
        _ = W.card * (3 * t ^ 2) := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (3 * s) * (3 * t ^ 2) := Nat.mul_le_mul_right _ hcard_W
        _ = 9 * s * t ^ 2 := by ring
    have hne : (Tall \ Tbad).Nonempty := by
      refine Finset.card_pos.mp ?_
      have h1 := Finset.card_sdiff_add_card_inter Tall Tbad
      have h2 : (Tall ∩ Tbad).card ≤ Tbad.card := Finset.card_le_card Finset.inter_subset_right
      have hT : Tall.card = triCount c x y z := rfl
      omega
    rcases hne with ⟨⟨un, vn, wn⟩, hmem⟩
    have ha := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hmem).1).2
    have hnb := (Finset.mem_sdiff.mp hmem).2
    have hdisjC_new : ∀ i : Fin s, Disjoint ({x, y, z} : Finset (Fin m)) {a i, b i, g i} := by
      intro i; rw [Finset.disjoint_left]; intro col h1 h2
      have hmemU : col ∈ Cused := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h2⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl
      · exact (Finset.mem_sdiff.mp hx).2 hmemU
      · exact (Finset.mem_sdiff.mp hy).2 hmemU
      · exact (Finset.mem_sdiff.mp hz).2 hmemU
    have hdisjV_new : ∀ i : Fin s, Disjoint ({un, vn, wn} : Finset (Fin n)) {u i, v i, w i} := by
      intro i; rw [Finset.disjoint_left]; intro vx h1 h2
      have hvW : vx ∈ W := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, h2⟩
      apply hnb; rw [Finset.mem_biUnion]
      refine ⟨vx, hvW, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ha⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl | rfl <;> tauto
    exact hmax (extend_disjoint_rainbow c a b g u v w hdist hdisjC hneV hdisjV hcols
      x y z un vn wn ⟨hxy, hyz, hxz⟩ hdisjC_new ⟨ha.1, ha.2.1, ha.2.2.1⟩ hdisjV_new ha.2.2.2)
  have hC0_sum_le : ∑ col ∈ C0, F0 c C0 col ≤ 9 * s * m0 ^ 3 * t ^ 2 := by
    calc ∑ col ∈ C0, F0 c C0 col
        ≤ ∑ col ∈ C0, ∑ _p ∈ C0.offDiag.filter (fun p => p.1 ≠ col ∧ p.2 ≠ col), (9 * s * t ^ 2) := by
          refine Finset.sum_le_sum fun col hcol => Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter, Finset.mem_offDiag] at hp
          exact hC0_pt p.1 p.2 col hp.1.1 hp.1.2.1 hcol hp.1.2.2 hp.2.2 hp.2.1
      _ ≤ ∑ _col ∈ C0, (m0 * m0 * (9 * s * t ^ 2)) := by
          refine Finset.sum_le_sum fun col _ => ?_
          simp only [Finset.sum_const, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          calc (C0.offDiag.filter (fun p => p.1 ≠ col ∧ p.2 ≠ col)).card
              ≤ C0.offDiag.card := Finset.card_filter_le _ _
            _ ≤ (C0 ×ˢ C0).card := Finset.card_le_card (fun p hp => by
                simp only [Finset.mem_offDiag, Finset.mem_product] at hp ⊢
                exact ⟨hp.1, hp.2.1⟩)
            _ = m0 * m0 := Finset.card_product C0 C0
      _ = 9 * s * m0 ^ 3 * t ^ 2 := by
          simp [Finset.sum_const, smul_eq_mul]; ring
  -- Bound 2: For each triangle T_i, at most 1 of its 3 colors exceeds threshold τ
  let τ := 4 * (n * t ^ 2) + 3 * (s + 1) * (2 * m0 * t ^ 2 + n * t)
  have hTi_le : ∀ i : Fin s,
      F0 c C0 (a i) + F0 c C0 (b i) + F0 c C0 (g i) ≤ m0 * (n * t ^ 2) + 2 * τ := by
    intro i
    have hno_two : ∀ g1 g2 : Fin m,
        g1 ∈ ({a i, b i, g i} : Finset (Fin m)) →
        g2 ∈ ({a i, b i, g i} : Finset (Fin m)) → g1 ≠ g2 →
        ¬ (τ < F0 c C0 g1 ∧ τ < F0 c C0 g2) := by
      intro g1 g2 hg1 hg2 hg12 ⟨h1gt, h2gt⟩
      -- Pick T1 using g1 avoiding W (no forbidden colors yet!)
      have hW_le : (∅ : Finset (Fin m)).card * (2 * (n * t ^ 2)) +
          W.card * (2 * m0 * t ^ 2 + n * t) ≤ τ := by
        simp only [Finset.card_empty, zero_mul, zero_add]
        have h1 : W.card ≤ 3 * (s + 1) := hcard_W.trans (by linarith)
        exact (Nat.mul_le_mul_right _ h1).trans (Nat.le_add_left _ _)
      rcases exists_F0_tri_avoiding c C0 ∅ g1 W (lt_of_le_of_lt hW_le h1gt) with
        ⟨a1, b1, u1, v1, w1, ha1, hb1, hab1, ha1g1, hb1g1, _, _,
         huv1, hvw1, huw1, hu1W, hv1W, hw1W, hc1a, hc1b, hc1g⟩
      -- Pick T2 using g2 avoiding W ∪ {u1, v1, w1} and {a1, b1}
      let W2 : Finset (Fin n) := W ∪ {u1, v1, w1}
      let F2 : Finset (Fin m) := {a1, b1}
      have hF2_card : F2.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      have hW2_card : W2.card ≤ 3 * (s + 1) := by
        have h1 : ({u1, v1, w1} : Finset (Fin n)).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)
        calc W2.card ≤ W.card + ({u1, v1, w1} : Finset (Fin n)).card := Finset.card_union_le _ _
          _ ≤ 3 * s + 3 := Nat.add_le_add hcard_W h1
          _ = 3 * (s + 1) := by ring
      have hτ2 : F2.card * (2 * (n * t ^ 2)) + W2.card * (2 * m0 * t ^ 2 + n * t) ≤ τ := by
        refine Nat.add_le_add ?_ (Nat.mul_le_mul_right _ hW2_card)
        calc F2.card * (2 * (n * t ^ 2)) ≤ 2 * (2 * (n * t ^ 2)) := Nat.mul_le_mul_right _ hF2_card
          _ = 4 * (n * t ^ 2) := by ring
      rcases exists_F0_tri_avoiding c C0 F2 g2 W2 (lt_of_le_of_lt hτ2 h2gt) with
        ⟨a2, b2, u2, v2, w2, ha2, hb2, hab2, ha2g2, hb2g2, ha2n, hb2n,
         huv2, hvw2, huw2, hu2W, hv2W, hw2W, hc2a, hc2b, hc2g⟩
      have hC0_disj : ∀ col ∈ ({a1, b1, a2, b2} : Finset (Fin m)),
          ∀ j : Fin s, col ∉ ({a j, b j, g j} : Finset (Fin m)) := by
        intro col hcol j hj
        have hmemU : col ∈ Cused := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcol
        rcases hcol with rfl | rfl | rfl | rfl
        · exact (Finset.mem_sdiff.mp ha1).2 hmemU
        · exact (Finset.mem_sdiff.mp hb1).2 hmemU
        · exact (Finset.mem_sdiff.mp ha2).2 hmemU
        · exact (Finset.mem_sdiff.mp hb2).2 hmemU
      have hg2_notC0 : g2 ∉ C0 := by
        have : g2 ∈ Cused := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg2⟩
        intro h; exact (Finset.mem_sdiff.mp h).2 this
      have hg1_notC0 : g1 ∉ C0 := by
        have : g1 ∈ Cused := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hg1⟩
        intro h; exact (Finset.mem_sdiff.mp h).2 this
      have hd12C : Disjoint ({a1, b1, g1} : Finset (Fin m)) {a2, b2, g2} := by
        rw [Finset.disjoint_left]; intro col h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        simp only [F2, Finset.mem_insert, Finset.mem_singleton, not_or] at ha2n hb2n
        rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
        · exact ha2n.1 rfl
        · exact hb2n.1 rfl
        · exact hg2_notC0 ha1
        · exact ha2n.2 rfl
        · exact hb2n.2 rfl
        · exact hg2_notC0 hb1
        · exact hg1_notC0 ha2
        · exact hg1_notC0 hb2
        · exact hg12 rfl
      have hd12V : Disjoint ({u1, v1, w1} : Finset (Fin n)) {u2, v2, w2} := by
        rw [Finset.disjoint_left]; intro vx h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h2
        rcases h2 with rfl | rfl | rfl
        · exact hu2W (Finset.mem_union_right W h1)
        · exact hv2W (Finset.mem_union_right W h1)
        · exact hw2W (Finset.mem_union_right W h1)
      have hW1 : ∀ j : Fin s, j ≠ i → Disjoint ({u1, v1, w1} : Finset (Fin n)) {u j, v j, w j} := by
        intro j _ ; rw [Finset.disjoint_left]; intro vx h1 h2
        have hvW : vx ∈ W := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h2⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hu1W hvW
        · exact hv1W hvW
        · exact hw1W hvW
      have hW2 : ∀ j : Fin s, j ≠ i → Disjoint ({u2, v2, w2} : Finset (Fin n)) {u j, v j, w j} := by
        intro j _; rw [Finset.disjoint_left]; intro vx h1 h2
        have hvW : vx ∈ W2 := Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, h2⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl | rfl
        · exact hu2W hvW
        · exact hv2W hvW
        · exact hw2W hvW
      exact hmax (swap_one_to_two_disjoint c a b g u v w hdist hdisjC hneV hdisjV hcols
        i g1 g2 hg1 hg2 hg12 a1 b1 a2 b2 u1 v1 w1 u2 v2 w2
        hC0_disj ⟨hab1, hb1g1, ha1g1⟩ ⟨hab2, hb2g2, ha2g2⟩ hd12C
        ⟨huv1, hvw1, huw1⟩ ⟨huv2, hvw2, huw2⟩ hd12V hW1 hW2
        ⟨hc1a, hc1b, hc1g⟩ ⟨hc2a, hc2b, hc2g⟩)
    have hda : F0 c C0 (a i) ≤ m0 * (n * t ^ 2) := F0_le_mul_n_t_sq c C0 (a i)
    have hdb : F0 c C0 (b i) ≤ m0 * (n * t ^ 2) := F0_le_mul_n_t_sq c C0 (b i)
    have hdg : F0 c C0 (g i) ≤ m0 * (n * t ^ 2) := F0_le_mul_n_t_sq c C0 (g i)
    rcases hdist i with ⟨hab, hbg, hag⟩
    by_cases h1 : τ < F0 c C0 (a i)
    · have h2 : F0 c C0 (b i) ≤ τ := by
        by_contra h2; push Not at h2
        exact hno_two (a i) (b i) (by simp) (by simp) hab ⟨h1, h2⟩
      have h3 : F0 c C0 (g i) ≤ τ := by
        by_contra h3; push Not at h3
        exact hno_two (a i) (g i) (by simp) (by simp) hag ⟨h1, h3⟩
      linarith
    · by_cases h2 : τ < F0 c C0 (b i)
      · have h3 : F0 c C0 (g i) ≤ τ := by
          by_contra h3; push Not at h3
          exact hno_two (b i) (g i) (by simp) (by simp) hbg ⟨h2, h3⟩
        linarith
      · linarith
  have hCused_sum_le : ∑ col ∈ Cused, F0 c C0 col ≤ s * (m0 * (n * t ^ 2) + 2 * τ) := by
    have hrew : ∑ col ∈ Cused, F0 c C0 col =
        ∑ i : Fin s, (F0 c C0 (a i) + F0 c C0 (b i) + F0 c C0 (g i)) := by
      rw [show Cused = Finset.univ.biUnion (fun i : Fin s => {a i, b i, g i}) from rfl,
          Finset.sum_biUnion (fun i _ j _ hne => hdisjC i j hne)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases hdist i with ⟨hab, hbg, hag⟩
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · ring
      · simp [hbg]
      · simp [hab, hag]
    rw [hrew]
    calc ∑ i : Fin s, (F0 c C0 (a i) + F0 c C0 (b i) + F0 c C0 (g i))
        ≤ ∑ _i : Fin s, (m0 * (n * t ^ 2) + 2 * τ) := Finset.sum_le_sum fun i _ => hTi_le i
      _ = s * (m0 * (n * t ^ 2) + 2 * τ) := by simp [Finset.sum_const, smul_eq_mul]
  -- Combine lower and upper bounds and derive exact arithmetic contradiction
  have hineq : n * t ^ 2 * (m0 * (m0 - 3)) ≤
      9 * s * m0 ^ 3 * t ^ 2 + s * (m0 * (n * t ^ 2) + 2 * τ) := by
    omega
  -- Handle s = 0 separately
  by_cases hs0 : s = 0
  · subst hs0
    have ht_pos : 0 < t := by nlinarith
    have hn_pos : 0 < n := by omega
    have hpos : 0 < n * t ^ 2 * (m0 * (m0 - 3)) := by
      have : 0 < m0 - 3 := by omega
      positivity
    simp at hineq
    omega
  · -- s ≥ 1: expand 2 * τ = 8*n*t^2 + 12*(s+1)*m0*t^2 + 6*(s+1)*n*t
    have hexpand : 9 * s * m0 ^ 3 * t ^ 2 + s * (m0 * (n * t ^ 2) + 2 * τ) =
        s * (m0 + 8) * (n * t ^ 2) + 6 * s * (s + 1) * n * t +
        (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t ^ 2 := by
      dsimp [τ]; ring
    rw [hexpand] at hineq
    -- Cancel one factor of t > 0
    have ht_pos : 0 < t := by nlinarith
    have hineq_t : n * t * (m0 * (m0 - 3)) ≤
        s * (m0 + 8) * (n * t) + 6 * s * (s + 1) * n +
        (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t := by
      have : t * (n * t * (m0 * (m0 - 3))) ≤
          t * (s * (m0 + 8) * (n * t) + 6 * s * (s + 1) * n +
               (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t) := by
        linarith
      exact Nat.le_of_mul_le_mul_left this ht_pos
    -- Show m0 + 1 ≤ m0*(m0 - 3) - s*(m0 + 8) (since m0 ≥ s + 12)
    have hcoef : s * (m0 + 8) + m0 + 1 ≤ m0 * (m0 - 3) := by
      have hs_le : 8 * s + 1 ≤ 8 * m0 := by omega
      have h1 : s * (m0 + 8) + m0 + 1 = m0 * s + m0 + (8 * s + 1) := by ring
      have h2 : m0 * s + m0 + (8 * s + 1) ≤ m0 * s + m0 + 8 * m0 := Nat.add_le_add_left hs_le _
      have h3 : m0 * s + m0 + 8 * m0 = m0 * (s + 9) := by ring
      have h4 : m0 * (s + 9) ≤ m0 * (m0 - 3) := Nat.mul_le_mul_left m0 (by omega)
      exact (h1 ▸ h2).trans (h3 ▸ h4)
    -- Show 6 * s * (s + 1) ≤ t
    have h6s : 6 * s * (s + 1) ≤ t := by
      have hr_le_m : r ≤ m := by omega
      have hs_le_r : s ≤ r := Nat.le_of_lt hs_lt
      have hs1_le_r : s + 1 ≤ r := hs_lt
      have h1 : s * (s + 1) ≤ r * r := Nat.mul_le_mul hs_le_r hs1_le_r
      have h2 : r * r ≤ r * m := Nat.mul_le_mul_left r hr_le_m
      have h3 : 6 * (r * m) ≤ 9 * (r * m) := Nat.mul_le_mul_right (r * m) (by decide)
      calc 6 * s * (s + 1) = 6 * (s * (s + 1)) := by ring
        _ ≤ 6 * (r * m) := Nat.mul_le_mul_left 6 (h1.trans h2)
        _ ≤ 9 * (r * m) := h3
        _ = 9 * r * m := by ring
        _ ≤ 9 * r * m + 18 * r := Nat.le_add_right _ _
        _ ≤ t := ht
    -- Show 9 * s * m0^2 + 12 * s * (s + 1) < n
    have hbig : 9 * s * m0 ^ 2 + 12 * s * (s + 1) < n := by
      have hr_le_m : r ≤ m := by omega
      have hs_le_r : s ≤ r := Nat.le_of_lt hs_lt
      have hs1_le_r : s + 1 ≤ r := hs_lt
      have h1 : 9 * s * m0 ^ 2 ≤ 9 * r * m ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 9 hs_le_r) (Nat.pow_le_pow_left hm0_ub 2)
      have ha : s * (s + 1) ≤ r * r := Nat.mul_le_mul hs_le_r hs1_le_r
      have hb : r * r ≤ r * m := Nat.mul_le_mul_left r hr_le_m
      have h2 : 12 * s * (s + 1) ≤ 18 * r * m := by
        calc 12 * s * (s + 1) = 12 * (s * (s + 1)) := by ring
          _ ≤ 12 * (r * m) := Nat.mul_le_mul_left 12 (ha.trans hb)
          _ ≤ 18 * (r * m) := Nat.mul_le_mul_right (r * m) (by decide)
          _ = 18 * r * m := by ring
      have h3 : 9 * r * m ^ 2 + 18 * r * m ≤ m * t := by
        have hmht := Nat.mul_le_mul_left m ht
        have heq : m * (9 * r * m + 18 * r) = 9 * r * m ^ 2 + 18 * r * m := by ring
        exact heq ▸ hmht
      exact Nat.lt_of_le_of_lt ((Nat.add_le_add h1 h2).trans h3) (by rw [hn]; exact Nat.lt_succ_self _)
    have hLHS : (s * (m0 + 8) + m0 + 1) * (n * t) ≤ n * t * (m0 * (m0 - 3)) := by
      rw [mul_comm (n * t)]; exact Nat.mul_le_mul_right (n * t) hcoef
    have hterm1 : 6 * s * (s + 1) * n ≤ n * t := by
      rw [mul_comm n t]; exact Nat.mul_le_mul_right n h6s
    have hterm2 : (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t < m0 * (n * t) := by
      have hm0_pos : 0 < m0 := by omega
      have h1 : m0 * (9 * s * m0 ^ 2 + 12 * s * (s + 1)) < m0 * n :=
        Nat.mul_lt_mul_of_pos_left hbig hm0_pos
      have h2 : (m0 * (9 * s * m0 ^ 2 + 12 * s * (s + 1))) * t < (m0 * n) * t :=
        Nat.mul_lt_mul_of_pos_right h1 ht_pos
      have heq1 : (m0 * (9 * s * m0 ^ 2 + 12 * s * (s + 1))) * t =
          (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t := by ring
      have heq2 : (m0 * n) * t = m0 * (n * t) := by ring
      rw [← heq1, ← heq2]; exact h2
    have hsum_eq : (s * (m0 + 8) + m0 + 1) * (n * t) =
        s * (m0 + 8) * (n * t) + n * t + m0 * (n * t) := by ring
    have hstrict : s * (m0 + 8) * (n * t) + 6 * s * (s + 1) * n +
        (9 * s * m0 ^ 3 + 12 * s * (s + 1) * m0) * t <
        (s * (m0 + 8) + m0 + 1) * (n * t) := by
      rw [hsum_eq]
      exact Nat.add_lt_add_of_le_of_lt (Nat.add_le_add_left hterm1 _) hterm2
    exact not_le_of_gt (lt_of_lt_of_le hstrict hLHS) hineq_t

/-! ### 6. Direct `FormalConjectures` `TopEdgeLabeling` Bridges -/

/-- Direct `FormalConjectures` bridge: universal `Δ`-free `O(d·e)` degeneracy theorem. -/
theorem fc_hasRainbow_of_degeneracy_linear_O_de {n m t k d : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (hd_pos : 1 ≤ d) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 3733 * d * H.edgeFinset.card ≤ 1000 * m)
    (ht : 2 * (m - d * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_of_degeneracy_linear_O_de (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk hd_pos he_pos hd hm ht)

/-- Direct `FormalConjectures` bridge: planar graphs (`d ≤ 5`, `100 * m ≥ 1649 * e`). -/
theorem fc_hasRainbow_planar_1649 {n m t k : ℕ}
    (hn : n = m * t + 1) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk : 1 ≤ k) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 1649 * H.edgeFinset.card ≤ 100 * m)
    (ht : 2 * (m - 5 * (H.edgeFinset.card - 1)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_planar_1649 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn H hk he_pos hd hm ht)

/-- Direct `FormalConjectures` bridge: cliques `K_k` (`2 * m ≥ 3 * k^3`). -/
theorem fc_hasRainbow_clique_3_2_k3 {n m t k : ℕ}
    (hn : n = m * t + 1) (hk : 2 ≤ k) (hm : 3 * k ^ 3 ≤ 2 * m)
    (ht : 2 * (m - (k - 1) * ((k - 1) * (k - 2) / 2)) * (k - 2) + 1 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (⊤ : SimpleGraph (Fin k)).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith [Nat.one_le_pow 3 k (by omega)]
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal ⊤).mp
    (hasRainbow_clique_3_2_k3 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn hk hm ht)

/-- Direct `FormalConjectures` bridge: end-to-end linear `r K_3` (`m ≥ 4 * r + 8`). -/
theorem fc_hasRainbow_rK3_linear {n m t r : ℕ}
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hm : 4 * r + 8 ≤ m) (ht : 9 * r * m + 18 * r ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : (graph_rK3 r).Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by omega
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal (graph_rK3 r)).mp
    (hasRainbow_rK3_linear (EndToEnd.balancedColoringOfFC hm_pos hn C hbal) hn hr hm ht)

end Erdos811.LinearDegeneracy
