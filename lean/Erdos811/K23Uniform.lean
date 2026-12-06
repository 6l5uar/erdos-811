import Erdos811.Elementary

namespace Erdos811

open Finset

/-!
# Complete Elementary Proof of Rainbow $K_{2,3}$ for ALL $m \ge 7, t \ge 1$ (Zero Exceptions!)

This file establishes the complete, self-contained elementary theorem that EVERY balanced
$m$-coloring of $K_{mt+1}$ with $m \ge 7$ and $t \ge 1$ contains a rainbow $K_{2,3}$ —
with **zero finite exceptions** and **without Euler–Tarry**:
1. `no_3matching_nonloop_bound`: Direct augmenting-path proof of the $\nu(H) \le 2$
   Tutte–Berge bound `E_nonloop(u, v) ≤ 6 * t`, together with the exact equality
   characterization `H(u, v) ⊆ A ⊔ B` (`|A| = |B| = 3`, `c(u, v) ∉ A ∪ B`).
2. `hasRainbow_K23_ge8`: $m \ge 8, t \ge 1$ ($(m - 1)t \ge 7t > 6t$).
3. `hasRainbow_K23_m7_ge3`: $m = 7, t \ge 3$ (3-line Pigeonhole on $N_{c_1}(u)$ into $A \setminus \{c_1\}$,
   eliminating $t = 5$ / $K_{36}$ without Euler–Tarry!).
4. `hasRainbow_K23_m7_t2`: $m = 7, t = 2$ ($K_{15}$, 6-line split-invariance forcing $18 \le 15$ edges in $W_B$).
5. `hasRainbow_K23_m7_t1`: $m = 7, t = 1$ ($K_8$, 6-line forced-matching proof producing an alternating 4-cycle).
6. `hasRainbow_K23_ge7`: Master unified theorem for ALL $m \ge 7, t \ge 1$.
-/

/-! ### Part 1: Direct Augmenting-Path Proof of the $\nu(H) \le 2$ Bound (`≤ 6 * t`) -/

/-- Exact degree bound for color `col` inside `S ⊆ V \ {u, v}` (public reuse of incidence bound). -/
private lemma deg_S_le {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (S : Finset (Fin n))
    (hS : ∀ w ∈ S, w ≠ u ∧ w ≠ v) (col : Fin m) :
    (S.filter (fun w => c.color u w = col)).card +
    (S.filter (fun w => c.color v w = col)).card ≤
      if col = c.color u v then 2 * t - 2 else 2 * t := by
  have h1 : S.filter (fun w => c.color u w = col) ⊆
      if col = c.color u v then (c.colorNeighbors u col).erase v else c.colorNeighbors u col := by
    intro w hw; rw [mem_filter] at hw
    have hwu := (hS w hw.1).1; have hwv := (hS w hw.1).2
    split_ifs with heq
    · exact mem_erase.mpr ⟨hwv, c.mem_colorNeighbors.mpr ⟨hwu, hw.2⟩⟩
    · exact c.mem_colorNeighbors.mpr ⟨hwu, hw.2⟩
  have h2 : S.filter (fun w => c.color v w = col) ⊆
      if col = c.color u v then (c.colorNeighbors v col).erase u else c.colorNeighbors v col := by
    intro w hw; rw [mem_filter] at hw
    have hwu := (hS w hw.1).1; have hwv := (hS w hw.1).2
    split_ifs with heq
    · exact mem_erase.mpr ⟨hwu, c.mem_colorNeighbors.mpr ⟨hwv, hw.2⟩⟩
    · exact c.mem_colorNeighbors.mpr ⟨hwv, hw.2⟩
  have c1 := Finset.card_le_card h1
  have c2 := Finset.card_le_card h2
  split_ifs at c1 c2 ⊢ with heq
  · have hv_mem : v ∈ c.colorNeighbors u col := c.mem_colorNeighbors.mpr ⟨huv.symm, heq.symm⟩
    have hu_mem : u ∈ c.colorNeighbors v col :=
      c.mem_colorNeighbors.mpr ⟨huv, by rw [c.symm]; exact heq.symm⟩
    rw [Finset.card_erase_of_mem hv_mem, c.card_colorNeighbors] at c1
    rw [Finset.card_erase_of_mem hu_mem, c.card_colorNeighbors] at c2
    omega
  · rw [c.card_colorNeighbors] at c1 c2
    omega

/-- Bound on a set of cherries whose colors both lie inside a color subset `K`. -/
private lemma card_supported_in_set {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (S : Finset (Fin n))
    (hS : ∀ w ∈ S, w ≠ u ∧ w ≠ v) (K : Finset (Fin m))
    (hK : ∀ w ∈ S, c.color u w ∈ K ∧ c.color v w ∈ K) :
    2 * S.card ≤ ∑ col ∈ K, (if col = c.color u v then 2 * t - 2 else 2 * t) := by
  have hsu : S.card = ∑ col ∈ K, (S.filter (fun w => c.color u w = col)).card := by
    have hp : S = K.biUnion (fun col => S.filter (fun w => c.color u w = col)) := by
      ext w; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hw => ⟨c.color u w, (hK w hw).1, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    conv_lhs => rw [hp]
    rw [Finset.card_biUnion]
    intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro w h1 h2; rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hsv : S.card = ∑ col ∈ K, (S.filter (fun w => c.color v w = col)).card := by
    have hp : S = K.biUnion (fun col => S.filter (fun w => c.color v w = col)) := by
      ext w; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hw => ⟨c.color v w, (hK w hw).2, hw, rfl⟩, fun ⟨_, _, hw, _⟩ => hw⟩
    conv_lhs => rw [hp]
    rw [Finset.card_biUnion]
    intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro w h1 h2; rw [mem_filter] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hadd : 2 * S.card =
      ∑ col ∈ K, ((S.filter (fun w => c.color u w = col)).card +
                  (S.filter (fun w => c.color v w = col)).card) := by
    rw [Finset.sum_add_distrib, ← hsu, ← hsv]; ring
  rw [hadd]
  exact Finset.sum_le_sum (fun col _ => deg_S_le c huv S hS col)

/-- Bound on cherries hitting a color `a`: at most `2 * t`. -/
private lemma card_hitting_color {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (S : Finset (Fin n))
    (hS : ∀ w ∈ S, w ≠ u ∧ w ≠ v) (a : Fin m)
    (ha : ∀ w ∈ S, c.color u w = a ∨ c.color v w = a) :
    S.card ≤ 2 * t := by
  have hsub : S ⊆ S.filter (fun w => c.color u w = a) ∪ S.filter (fun w => c.color v w = a) := by
    intro w hw
    rcases ha w hw with h1 | h2
    · exact mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := deg_S_le c huv S hS a
  split_ifs at h2 <;> omega

set_option maxHeartbeats 400000 in
/-- **Core $\nu(H) \le 2$ Structural Bound (Tutte–Berge at matching size $\le 2$)**:
If `c` avoids rainbow $K_{2,3}$, then for EVERY pair `u ≠ v`, the non-loop cherry set
`S = {w | w ≠ u ∧ w ≠ v ∧ c(u,w) ≠ c(v,w)}` has `S.card ≤ 6 * t`.
Moreover, if `S.card = 6 * t` and `1 ≤ t`, then there exist TWO disjoint 3-element color sets
`A, B ⊆ Fin m \ {c(u, v)}` such that EVERY `w ∈ S` has both colors in `A` or both in `B`! -/
theorem no_K23_pair_bound {n m t : ℕ} (c : BalancedColoring n m t)
    (hno : ¬ HasRainbow c graphK23) {u v : Fin n} (huv : u ≠ v) :
    let S := Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)
    S.card ≤ 6 * t ∧
    (S.card = 6 * t → 1 ≤ t →
      ∃ A B : Finset (Fin m), A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
        c.color u v ∉ A ∧ c.color u v ∉ B ∧
        ∀ w ∈ S, (c.color u w ∈ A ∧ c.color v w ∈ A) ∨ (c.color u w ∈ B ∧ c.color v w ∈ B)) := by
  intro S
  have hS_uv : ∀ w ∈ S, w ≠ u ∧ w ≠ v := fun w hw => ⟨(mem_filter.mp hw).2.1, (mem_filter.mp hw).2.2.1⟩
  have hS_ne : ∀ w ∈ S, c.color u w ≠ c.color v w := fun w hw => (mem_filter.mp hw).2.2.2
  -- Adjacency relation of the simple non-loop color graph H(u, v) on Fin m
  let adj (x y : Fin m) : Prop :=
    ∃ w ∈ S, (c.color u w = x ∧ c.color v w = y) ∨ (c.color u w = y ∧ c.color v w = x)
  have hadj_symm : ∀ x y, adj x y → adj y x := by
    rintro x y ⟨w, hw, h | h⟩
    · exact ⟨w, hw, Or.inr h⟩
    · exact ⟨w, hw, Or.inl h⟩
  have hadj_ne : ∀ x y, adj x y → x ≠ y := by
    rintro x y ⟨w, hw, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact hS_ne w hw
    · exact (hS_ne w hw).symm
  -- No 3-matching in H(u, v) (else rainbow K_{2,3}!)
  have hno3 : ∀ a1 b1 a2 b2 a3 b3 : Fin m,
      adj a1 b1 → adj a2 b2 → adj a3 b3 →
      List.Nodup [a1, b1, a2, b2, a3, b3] → False := by
    rintro a1 b1 a2 b2 a3 b3 ⟨w1, hw1, h1⟩ ⟨w2, hw2, h2⟩ ⟨w3, hw3, h3⟩ hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    have hdisj : ∀ (x y p q : Fin m),
        ((x = a1 ∧ y = b1) ∨ (x = b1 ∧ y = a1)) →
        ((p = a2 ∧ q = b2) ∨ (p = b2 ∧ q = a2)) →
        x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
      rintro x y p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hnd.1.2.1, hnd.1.2.2.1, hnd.2.1.1, hnd.2.1.2.1⟩
      · exact ⟨hnd.1.2.2.1, hnd.1.2.1, hnd.2.1.2.1, hnd.2.1.1⟩
      · exact ⟨hnd.2.1.1, hnd.2.1.2.1, hnd.1.2.1, hnd.1.2.2.1⟩
      · exact ⟨hnd.2.1.2.1, hnd.2.1.1, hnd.1.2.2.1, hnd.1.2.1⟩
    have hdisj13 : ∀ (x y p q : Fin m),
        ((x = a1 ∧ y = b1) ∨ (x = b1 ∧ y = a1)) →
        ((p = a3 ∧ q = b3) ∨ (p = b3 ∧ q = a3)) →
        x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
      rintro x y p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hnd.1.2.2.2.1, hnd.1.2.2.2.2, hnd.2.1.2.2.1, hnd.2.1.2.2.2⟩
      · exact ⟨hnd.1.2.2.2.2, hnd.1.2.2.2.1, hnd.2.1.2.2.2, hnd.2.1.2.2.1⟩
      · exact ⟨hnd.2.1.2.2.1, hnd.2.1.2.2.2, hnd.1.2.2.2.1, hnd.1.2.2.2.2⟩
      · exact ⟨hnd.2.1.2.2.2, hnd.2.1.2.2.1, hnd.1.2.2.2.2, hnd.1.2.2.2.1⟩
    have hdisj23 : ∀ (x y p q : Fin m),
        ((x = a2 ∧ y = b2) ∨ (x = b2 ∧ y = a2)) →
        ((p = a3 ∧ q = b3) ∨ (p = b3 ∧ q = a3)) →
        x ≠ p ∧ x ≠ q ∧ y ≠ p ∧ y ≠ q := by
      rintro x y p q (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨hnd.2.2.1.2.1, hnd.2.2.1.2.2, hnd.2.2.2.1.1, hnd.2.2.2.1.2⟩
      · exact ⟨hnd.2.2.1.2.2, hnd.2.2.1.2.1, hnd.2.2.2.1.2, hnd.2.2.2.1.1⟩
      · exact ⟨hnd.2.2.2.1.1, hnd.2.2.2.1.2, hnd.2.2.1.2.1, hnd.2.2.1.2.2⟩
      · exact ⟨hnd.2.2.2.1.2, hnd.2.2.2.1.1, hnd.2.2.1.2.2, hnd.2.2.1.2.1⟩
    have d12 := hdisj _ _ _ _ h1 h2
    have d13 := hdisj13 _ _ _ _ h1 h3
    have d23 := hdisj23 _ _ _ _ h2 h3
    have hw12 : w1 ≠ w2 := by intro h; subst h; exact d12.1 rfl
    have hw13 : w1 ≠ w3 := by intro h; subst h; exact d13.1 rfl
    have hw23 : w2 ≠ w3 := by intro h; subst h; exact d23.1 rfl
    apply hno
    exact hasRainbow_K23_of_witness c u v w1 w2 w3 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨huv, (hS_uv w1 hw1).1.symm, (hS_uv w2 hw2).1.symm, (hS_uv w3 hw3).1.symm⟩,
             ⟨(hS_uv w1 hw1).2.symm, (hS_uv w2 hw2).2.symm, (hS_uv w3 hw3).2.symm⟩,
             ⟨hw12, hw13⟩, hw23⟩) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨d12.1, d13.1, hS_ne w1 hw1, d12.2.1, d13.2.1⟩,
             ⟨d23.1, d12.2.2.1.symm, hS_ne w2 hw2, d23.2.1⟩,
             ⟨d13.2.2.1.symm, d23.2.2.1.symm, hS_ne w3 hw3⟩,
             ⟨d12.2.2.2, d13.2.2.2⟩, d23.2.2.2⟩)
  -- Helper lemmas for the 4 structural upper bounds
  have h5_of_K5 : ∀ K : Finset (Fin m), K.card ≤ 5 →
      (∀ w ∈ S, c.color u w ∈ K ∧ c.color v w ∈ K) → S.card ≤ 5 * t := by
    intro K hKc hK
    have h1 := card_supported_in_set c huv S hS_uv K hK
    have h2 : ∑ col ∈ K, (if col = c.color u v then 2 * t - 2 else 2 * t) ≤ K.card * (2 * t) := by
      calc _ ≤ ∑ _col ∈ K, (2 * t) := Finset.sum_le_sum (fun col _ => by split_ifs <;> omega)
        _ = K.card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
    have h3 : K.card * (2 * t) ≤ 5 * (2 * t) := Nat.mul_le_mul_right _ hKc
    omega
  have h5_of_cover2 : ∀ a b : Fin m,
      (∀ w ∈ S, c.color u w = a ∨ c.color v w = a ∨ c.color u w = b ∨ c.color v w = b) →
      S.card ≤ 4 * t := by
    intro a b hab
    let Sa := S.filter (fun w => c.color u w = a ∨ c.color v w = a)
    let Sb := S.filter (fun w => c.color u w = b ∨ c.color v w = b)
    have hsub : S ⊆ Sa ∪ Sb := by
      intro w hw
      rcases hab w hw with h | h | h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, Or.inl h⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, Or.inr h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, Or.inl h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, Or.inr h⟩)
    have ha := card_hitting_color c huv Sa (fun w hw => hS_uv w (mem_filter.mp hw).1) a
      (fun w hw => (mem_filter.mp hw).2)
    have hb := card_hitting_color c huv Sb (fun w hw => hS_uv w (mem_filter.mp hw).1) b
      (fun w hw => (mem_filter.mp hw).2)
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  have h5_of_v_tri : ∀ (a : Fin m) (T : Finset (Fin m)), T.card ≤ 3 →
      (∀ w ∈ S, (c.color u w = a ∨ c.color v w = a) ∨ (c.color u w ∈ T ∧ c.color v w ∈ T)) →
      S.card ≤ 5 * t := by
    intro a T hTc hcov
    let Sa := S.filter (fun w => c.color u w = a ∨ c.color v w = a)
    let ST := S.filter (fun w => c.color u w ∈ T ∧ c.color v w ∈ T)
    have hsub : S ⊆ Sa ∪ ST := by
      intro w hw
      rcases hcov w hw with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, h⟩)
    have ha := card_hitting_color c huv Sa (fun w hw => hS_uv w (mem_filter.mp hw).1) a
      (fun w hw => (mem_filter.mp hw).2)
    have hT := card_supported_in_set c huv ST (fun w hw => hS_uv w (mem_filter.mp hw).1) T
      (fun w hw => (mem_filter.mp hw).2)
    have hT2 : ∑ col ∈ T, (if col = c.color u v then 2 * t - 2 else 2 * t) ≤ T.card * (2 * t) := by
      calc _ ≤ ∑ _col ∈ T, (2 * t) := Finset.sum_le_sum (fun col _ => by split_ifs <;> omega)
        _ = T.card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
    have hT3 : T.card * (2 * t) ≤ 3 * (2 * t) := Nat.mul_le_mul_right _ hTc
    have hu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  -- Helper: from S.card ≤ 5 * t, conclude the whole conjunction immediately!
  have finish_le5 : S.card ≤ 5 * t →
      S.card ≤ 6 * t ∧
      (S.card = 6 * t → 1 ≤ t →
        ∃ A B : Finset (Fin m), A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
          c.color u v ∉ A ∧ c.color u v ∉ B ∧
          ∀ w ∈ S, (c.color u w ∈ A ∧ c.color v w ∈ A) ∨ (c.color u w ∈ B ∧ c.color v w ∈ B)) :=
    fun h => ⟨by omega, fun heq ht => by omega⟩
  -- Case 0: Does H(u, v) contain a 2-matching?
  by_cases h2m : ∃ a1 b1 a2 b2 : Fin m,
      adj a1 b1 ∧ adj a2 b2 ∧ List.Nodup [a1, b1, a2, b2]
  swap
  · -- No 2-matching => S is an intersecting family => S.card ≤ 3 * t ≤ 5 * t!
    apply finish_le5
    have hint : ∀ w1 ∈ S, ∀ w2 ∈ S,
        c.color u w1 = c.color u w2 ∨ c.color u w1 = c.color v w2 ∨
        c.color v w1 = c.color u w2 ∨ c.color v w1 = c.color v w2 := by
      intro w1 hw1 w2 hw2
      by_contra hdisj; push Not at hdisj
      apply h2m
      refine ⟨c.color u w1, c.color v w1, c.color u w2, c.color v w2,
        ⟨w1, hw1, Or.inl ⟨rfl, rfl⟩⟩, ⟨w2, hw2, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hS_ne w1 hw1, hdisj.1, hdisj.2.1⟩, ⟨hdisj.2.2.1, hdisj.2.2.2⟩, hS_ne w2 hw2⟩
    have hle := (intersecting_family_bound c huv S (fun w hw => (mem_filter.mp hw).2) hint).1
    omega
  -- Case 1: H(u, v) has a 2-matching {a1 b1, a2 b2}!
  rcases h2m with ⟨a1, b1, a2, b2, h1, h2, hnd4⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd4
  rcases hnd4 with ⟨⟨ha1b1, ha1a2, ha1b2⟩, ⟨hb1a2, hb1b2⟩, ha2b2⟩
  let M4 : Finset (Fin m) := {a1, b1, a2, b2}
  -- No edge lies completely outside M4
  have hno_out : ∀ x y : Fin m, adj x y → x ∈ M4 ∨ y ∈ M4 := by
    intro x y hxy
    by_contra hnot; push Not at hnot
    simp only [M4, mem_insert, mem_singleton, not_or] at hnot
    exact hno3 a1 b1 a2 b2 x y h1 h2 hxy (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨ha1b1, ha1a2, ha1b2, Ne.symm hnot.1.1, Ne.symm hnot.2.1⟩,
             ⟨hb1a2, hb1b2, Ne.symm hnot.1.2.1, Ne.symm hnot.2.2.1⟩,
             ⟨ha2b2, Ne.symm hnot.1.2.2.1, Ne.symm hnot.2.2.2.1⟩,
             ⟨Ne.symm hnot.1.2.2.2, Ne.symm hnot.2.2.2.2⟩, hadj_ne x y hxy⟩)
  -- For any matching pair (p, q) in M4 (with partner pair (r, s)), classify outside neighbors into:
  --   (A) no outside vertex hits q, OR (B) no outside vertex hits p, OR
  --   (C) a unique x ∉ M4 hits both p and q (and no other outside vertex hits p or q).
  have hclass_pair : ∀ p q r s : Fin m,
      adj p q → adj r s → List.Nodup [p, q, r, s] →
      (∀ x, x ∉ ({p, q, r, s} : Finset (Fin m)) → ¬ adj x q) ∨
      (∀ x, x ∉ ({p, q, r, s} : Finset (Fin m)) → ¬ adj x p) ∨
      (∃ x, x ∉ ({p, q, r, s} : Finset (Fin m)) ∧ adj x p ∧ adj x q ∧
        ∀ y, y ∉ ({p, q, r, s} : Finset (Fin m)) → (adj y p ∨ adj y q) → y = x) := by
    intro p q r s hpq hrs hnd
    by_cases hq : ∃ x, x ∉ ({p, q, r, s} : Finset (Fin m)) ∧ adj x q
    · by_cases hp : ∃ y, y ∉ ({p, q, r, s} : Finset (Fin m)) ∧ adj y p
      · right; right
        rcases hq with ⟨x, hxM, hxq⟩
        rcases hp with ⟨y, hyM, hyp⟩
        -- Show any y' ∉ M4 hitting p equals x (else {(x,q), (y',p), (r,s)} is a 3-matching!)
        have hno_diff : ∀ x' y', x' ∉ ({p, q, r, s} : Finset (Fin m)) →
            y' ∉ ({p, q, r, s} : Finset (Fin m)) → adj x' q → adj y' p → x' = y' := by
          intro x' y' hx' hy' hxq' hyp'
          by_contra hne
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true] at hnd
          simp only [mem_insert, mem_singleton, not_or] at hx' hy'
          exact hno3 x' q y' p r s hxq' hyp' hrs (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hx'.2.1, hne, hx'.1, hx'.2.2.1, hx'.2.2.2⟩,
                   ⟨Ne.symm hy'.2.1, Ne.symm hnd.1.1, hnd.2.1.1, hnd.2.1.2⟩,
                   ⟨hy'.1, hy'.2.2.1, hy'.2.2.2⟩,
                   ⟨hnd.1.2.1, hnd.1.2.2⟩, hnd.2.2⟩)
        have hxy : x = y := hno_diff x y hxM hyM hxq hyp
        subst hxy
        refine ⟨x, hxM, hyp, hxq, fun z hzM hz => ?_⟩
        rcases hz with hzp | hzq
        · exact (hno_diff x z hxM hzM hxq hzp).symm
        · exact hno_diff z x hzM hxM hzq hyp
      · push Not at hp; exact Or.inr (Or.inl hp)
    · push Not at hq; exact Or.inl hq
  -- Helper: handle (1a) + (2a), i.e., NO outside vertex hits q1 and NO outside vertex hits q2
  have hcase_aa : ∀ p1 q1 p2 q2 : Fin m,
      adj p1 q1 → adj p2 q2 → List.Nodup [p1, q1, p2, q2] →
      (∀ x, x ∉ ({p1, q1, p2, q2} : Finset (Fin m)) → ¬ adj x q1) →
      (∀ x, x ∉ ({p1, q1, p2, q2} : Finset (Fin m)) → ¬ adj x q2) →
      (∀ x y, adj x y → x ∈ ({p1, q1, p2, q2} : Finset (Fin m)) ∨ y ∈ ({p1, q1, p2, q2} : Finset (Fin m))) →
      S.card ≤ 5 * t := by
    intro p1 q1 p2 q2 hp1q1 hp2q2 hnd hnoq1 hnoq2 hout
    let M : Finset (Fin m) := {p1, q1, p2, q2}
    by_cases hq12 : adj q1 q2
    · -- Since adj q1 q2, no two distinct x ≠ y ∉ M can have adj x p1 ∧ adj y p2!
      by_cases hex1 : ∃ x, x ∉ M ∧ adj x p1
      · by_cases hex2 : ∃ y, y ∉ M ∧ adj y p2
        · rcases hex1 with ⟨x, hxM, hxp1⟩
          rcases hex2 with ⟨y, hyM, hyp2⟩
          have hno_diff : ∀ x' y', x' ∉ M → y' ∉ M → adj x' p1 → adj y' p2 → x' = y' := by
            intro x' y' hx' hy' h1' h2'
            by_contra hne
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true] at hnd
            simp only [M, mem_insert, mem_singleton, not_or] at hx' hy'
            exact hno3 x' p1 y' p2 q1 q2 h1' h2' hq12 (by
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨hx'.1, hne, hx'.2.2.1, hx'.2.1, hx'.2.2.2⟩,
                     ⟨Ne.symm hy'.1, hnd.1.2.1, hnd.1.1, hnd.1.2.2⟩,
                     ⟨hy'.2.2.1, hy'.2.1, hy'.2.2.2⟩,
                     ⟨Ne.symm hnd.2.1.1, hnd.2.2⟩, hnd.2.1.2⟩)
          have hxy : x = y := hno_diff x y hxM hyM hxp1 hyp2
          subst hxy
          -- Every edge lies inside the 5-set {p1, q1, p2, q2, x}!
          apply h5_of_K5 (insert x M) (by
            have hM : M.card ≤ 4 := by
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
              refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            exact (Finset.card_insert_le _ _).trans (by omega))
          intro w hw
          have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
          have hmem : ∀ a b : Fin m, adj a b → a ∈ insert x M := by
            intro a b hab
            by_cases haM : a ∈ M
            · exact mem_insert_of_mem haM
            · rcases hout a b hab with ha | hb
              · exact (haM ha).elim
              · simp only [mem_insert, mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl
                · exact mem_insert.mpr (Or.inl (hno_diff a x haM hxM hab hyp2))
                · exact (hnoq1 a haM hab).elim
                · exact mem_insert.mpr (Or.inl (hno_diff x a hxM haM hxp1 hab).symm)
                · exact (hnoq2 a haM hab).elim
          exact ⟨hmem _ _ hadj_w, hmem _ _ (hadj_symm _ _ hadj_w)⟩
        · -- No outside vertex hits p2 (or q2) => every edge hits p1 or lies in {q1, p2, q2}!
          push Not at hex2
          apply h5_of_v_tri p1 {q1, p2, q2} (by
            exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
          intro w hw
          have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
          by_cases h1 : c.color u w = p1 ∨ c.color v w = p1
          · exact Or.inl h1
          · push Not at h1
            right
            have hmem : ∀ a b : Fin m, adj a b → a ≠ p1 → b ≠ p1 → a ∈ ({q1, p2, q2} : Finset (Fin m)) := by
              intro a b hab hap1 hbp1
              by_cases haM : a ∈ M
              · simp only [M, mem_insert, mem_singleton] at haM
                rcases haM with rfl | h | h | h
                · exact (hap1 rfl).elim
                · simp [h]
                · simp [h]
                · simp [h]
              · rcases hout a b hab with ha | hb
                · exact (haM ha).elim
                · simp only [mem_insert, mem_singleton] at hb
                  rcases hb with rfl | rfl | rfl | rfl
                  · exact (hbp1 rfl).elim
                  · exact (hnoq1 a haM hab).elim
                  · exact (hex2 a haM hab).elim
                  · exact (hnoq2 a haM hab).elim
            exact ⟨hmem _ _ hadj_w h1.1 h1.2, hmem _ _ (hadj_symm _ _ hadj_w) h1.2 h1.1⟩
      · -- No outside vertex hits p1 (or q1) => every edge hits p2 or lies in {p1, q1, q2}!
        push Not at hex1
        apply h5_of_v_tri p2 {p1, q1, q2} (by
          exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
        intro w hw
        have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
        by_cases h2' : c.color u w = p2 ∨ c.color v w = p2
        · exact Or.inl h2'
        · push Not at h2'
          right
          have hmem : ∀ a b : Fin m, adj a b → a ≠ p2 → b ≠ p2 → a ∈ ({p1, q1, q2} : Finset (Fin m)) := by
            intro a b hab hap2 hbp2
            by_cases haM : a ∈ M
            · simp only [M, mem_insert, mem_singleton] at haM
              rcases haM with h | h | rfl | h
              · simp [h]
              · simp [h]
              · exact (hap2 rfl).elim
              · simp [h]
            · rcases hout a b hab with ha | hb
              · exact (haM ha).elim
              · simp only [mem_insert, mem_singleton] at hb
                rcases hb with rfl | rfl | rfl | rfl
                · exact (hex1 a haM hab).elim
                · exact (hnoq1 a haM hab).elim
                · exact (hbp2 rfl).elim
                · exact (hnoq2 a haM hab).elim
          exact ⟨hmem _ _ hadj_w h2'.1 h2'.2, hmem _ _ (hadj_symm _ _ hadj_w) h2'.2 h2'.1⟩
    · -- ¬ adj q1 q2 => every edge hits {p1, p2} => S.card ≤ 4 * t ≤ 5 * t!
      have h4 := h5_of_cover2 p1 p2 (by
        intro w hw
        have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
        by_contra hnot; push Not at hnot
        rcases hnot with ⟨hup1, hvp1, hup2, hvp2⟩
        rcases hout _ _ hadj_w with huM | hvM
        · simp only [mem_insert, mem_singleton] at huM
          rcases huM with rfl | huq1 | rfl | huq2
          · exact hup1 rfl
          · by_cases hvM : c.color v w ∈ M
            · simp only [M, mem_insert, mem_singleton] at hvM
              rcases hvM with rfl | hvq1 | rfl | hvq2
              · exact hvp1 rfl
              · exact hS_ne w hw (huq1.trans hvq1.symm)
              · exact hvp2 rfl
              · rw [huq1, hvq2] at hadj_w; exact hq12 hadj_w
            · rw [huq1] at hadj_w; exact hnoq1 _ hvM (hadj_symm _ _ hadj_w)
          · exact hup2 rfl
          · by_cases hvM : c.color v w ∈ M
            · simp only [M, mem_insert, mem_singleton] at hvM
              rcases hvM with rfl | hvq1 | rfl | hvq2
              · exact hvp1 rfl
              · rw [huq2, hvq1] at hadj_w; exact hq12 (hadj_symm _ _ hadj_w)
              · exact hvp2 rfl
              · exact hS_ne w hw (huq2.trans hvq2.symm)
            · rw [huq2] at hadj_w; exact hnoq2 _ hvM (hadj_symm _ _ hadj_w)
        · simp only [mem_insert, mem_singleton] at hvM
          rcases hvM with rfl | hvq1 | rfl | hvq2
          · exact hvp1 rfl
          · by_cases huM : c.color u w ∈ M
            · simp only [M, mem_insert, mem_singleton] at huM
              rcases huM with rfl | huq1 | rfl | huq2
              · exact hup1 rfl
              · exact hS_ne w hw (huq1.trans hvq1.symm)
              · exact hup2 rfl
              · rw [huq2, hvq1] at hadj_w; exact hq12 (hadj_symm _ _ hadj_w)
            · rw [hvq1] at hadj_w; exact hnoq1 _ huM hadj_w
          · exact hvp2 rfl
          · by_cases huM : c.color u w ∈ M
            · simp only [M, mem_insert, mem_singleton] at huM
              rcases huM with rfl | huq1 | rfl | huq2
              · exact hup1 rfl
              · rw [huq1, hvq2] at hadj_w; exact hq12 hadj_w
              · exact hup2 rfl
              · exact hS_ne w hw (huq2.trans hvq2.symm)
            · rw [hvq2] at hadj_w; exact hnoq2 _ huM hadj_w)
      omega
  -- Helper: handle (1c) + (2a), i.e., triangle {p1, q1, x1} and no outside vertex hits q2
  have hcase_ca : ∀ p1 q1 p2 q2 x1 : Fin m,
      adj p1 q1 → adj p2 q2 → List.Nodup [p1, q1, p2, q2] →
      x1 ∉ ({p1, q1, p2, q2} : Finset (Fin m)) → adj x1 p1 → adj x1 q1 →
      (∀ y, y ∉ ({p1, q1, p2, q2} : Finset (Fin m)) → (adj y p1 ∨ adj y q1) → y = x1) →
      (∀ y, y ∉ ({p1, q1, p2, q2} : Finset (Fin m)) → ¬ adj y q2) →
      (∀ x y, adj x y → x ∈ ({p1, q1, p2, q2} : Finset (Fin m)) ∨ y ∈ ({p1, q1, p2, q2} : Finset (Fin m))) →
      S.card ≤ 5 * t := by
    intro p1 q1 p2 q2 x1 hp1q1 hp2q2 hnd hx1M hx1p1 hx1q1 huniq1 hnoq2 hout
    let M : Finset (Fin m) := {p1, q1, p2, q2}
    by_cases hex2 : ∃ y, y ∉ M ∧ y ≠ x1 ∧ adj y p2
    · -- y ∉ M ∪ {x1} hits p2 => q2 CANNOT hit p1, q1, or x1 => every edge hits p2 or lies in {p1, q1, x1}!
      rcases hex2 with ⟨y, hyM, hyx1, hyp2⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnd
      simp only [M, mem_insert, mem_singleton, not_or] at hx1M hyM
      have hno_p1q2 : ¬ adj p1 q2 := fun h => hno3 y p2 p1 q2 q1 x1 hyp2 h (hadj_symm _ _ hx1q1) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyM.2.2.1, hyM.1, hyM.2.2.2, hyM.2.1, hyx1⟩,
               ⟨Ne.symm hnd.1.2.1, hnd.2.2, Ne.symm hnd.2.1.1, Ne.symm hx1M.2.2.1⟩,
               ⟨hnd.1.2.2, hnd.1.1, Ne.symm hx1M.1⟩,
               ⟨Ne.symm hnd.2.1.2, Ne.symm hx1M.2.2.2⟩, Ne.symm hx1M.2.1⟩)
      have hno_q1q2 : ¬ adj q1 q2 := fun h => hno3 y p2 q1 q2 p1 x1 hyp2 h (hadj_symm _ _ hx1p1) (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyM.2.2.1, hyM.2.1, hyM.2.2.2, hyM.1, hyx1⟩,
               ⟨Ne.symm hnd.2.1.1, hnd.2.2, Ne.symm hnd.1.2.1, Ne.symm hx1M.2.2.1⟩,
               ⟨hnd.2.1.2, Ne.symm hnd.1.1, Ne.symm hx1M.2.1⟩,
               ⟨Ne.symm hnd.1.2.2, Ne.symm hx1M.2.2.2⟩, Ne.symm hx1M.1⟩)
      have hno_x1q2 : ¬ adj x1 q2 := fun h => hno3 y p2 x1 q2 p1 q1 hyp2 h hp1q1 (by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hyM.2.2.1, hyx1, hyM.2.2.2, hyM.1, hyM.2.1⟩,
               ⟨Ne.symm hx1M.2.2.1, hnd.2.2, Ne.symm hnd.1.2.1, Ne.symm hnd.2.1.1⟩,
               ⟨hx1M.2.2.2, hx1M.1, hx1M.2.1⟩,
               ⟨Ne.symm hnd.1.2.2, Ne.symm hnd.2.1.2⟩, hnd.1.1⟩)
      apply h5_of_v_tri p2 {p1, q1, x1} (by
        exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
      intro w hw
      have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
      by_cases hp2 : c.color u w = p2 ∨ c.color v w = p2
      · exact Or.inl hp2
      · push Not at hp2
        right
        have hmem : ∀ a b : Fin m, adj a b → a ≠ p2 → b ≠ p2 → a ∈ ({p1, q1, x1} : Finset (Fin m)) := by
          intro a b hab hap2 hbp2
          by_cases haM : a ∈ M
          · simp only [M, mem_insert, mem_singleton] at haM
            rcases haM with rfl | rfl | rfl | rfl
            · simp
            · simp
            · exact (hap2 rfl).elim
            · -- a = q2, b ≠ p2: impossible since q2 has no edges to p1, q1, x1, or outside M!
              by_cases hbM : b ∈ M
              · simp only [M, mem_insert, mem_singleton] at hbM
                rcases hbM with rfl | rfl | rfl | rfl
                · exact (hno_p1q2 (hadj_symm _ _ hab)).elim
                · exact (hno_q1q2 (hadj_symm _ _ hab)).elim
                · exact (hbp2 rfl).elim
                · exact (hadj_ne _ _ hab rfl).elim
              · exact (hnoq2 b hbM (hadj_symm _ _ hab)).elim
          · rcases hout a b hab with ha | hb
            · exact (haM ha).elim
            · simp only [mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · have := huniq1 a haM (Or.inl hab); simp [this]
              · have := huniq1 a haM (Or.inr hab); simp [this]
              · exact (hbp2 rfl).elim
              · exact (hnoq2 a haM hab).elim
        exact ⟨hmem _ _ hadj_w hp2.1 hp2.2, hmem _ _ (hadj_symm _ _ hadj_w) hp2.2 hp2.1⟩
    · -- No y ∉ M ∪ {x1} hits p2 => ALL edges lie inside the 5-set insert x1 M!
      push Not at hex2
      apply h5_of_K5 (insert x1 M) (by
        have hM : M.card ≤ 4 := by
          refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
          refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
        exact (Finset.card_insert_le _ _).trans (by omega))
      intro w hw
      have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
      have hmem : ∀ a b : Fin m, adj a b → a ∈ insert x1 M := by
        intro a b hab
        by_cases haM : a ∈ M
        · exact mem_insert_of_mem haM
        · rcases hout a b hab with ha | hb
          · exact (haM ha).elim
          · simp only [mem_insert, mem_singleton] at hb
            rcases hb with rfl | rfl | rfl | rfl
            · exact mem_insert.mpr (Or.inl (huniq1 a haM (Or.inl hab)))
            · exact mem_insert.mpr (Or.inl (huniq1 a haM (Or.inr hab)))
            · by_cases hax : a = x1
              · exact mem_insert.mpr (Or.inl hax)
              · exact (hex2 a haM hax hab).elim
            · exact (hnoq2 a haM hab).elim
      exact ⟨hmem _ _ hadj_w, hmem _ _ (hadj_symm _ _ hadj_w)⟩
  -- Now apply hclass_pair to BOTH (a1, b1) and (a2, b2)!
  have hnd_12 : List.Nodup [a1, b1, a2, b2] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha1b1, ha1a2, ha1b2⟩, ⟨hb1a2, hb1b2⟩, ha2b2⟩
  have hnd_21 : List.Nodup [a2, b2, a1, b1] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨ha2b2, Ne.symm ha1a2, Ne.symm hb1a2⟩, ⟨Ne.symm ha1b2, Ne.symm hb1b2⟩, ha1b1⟩
  have hM_eq1 : ({a2, b2, a1, b1} : Finset (Fin m)) = M4 := by
    ext x; simp only [M4, mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hM_eq2 : ({b1, a1, a2, b2} : Finset (Fin m)) = M4 := by
    ext x; simp only [M4, mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hM_eq3 : ({a1, b1, b2, a2} : Finset (Fin m)) = M4 := by
    ext x; simp only [M4, mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hM_eq4 : ({b1, a1, b2, a2} : Finset (Fin m)) = M4 := by
    ext x; simp only [M4, mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hM_eq5 : ({b2, a2, a1, b1} : Finset (Fin m)) = M4 := by
    ext x; simp only [M4, mem_insert, mem_singleton]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hc1 := hclass_pair a1 b1 a2 b2 h1 h2 hnd_12
  have hc2 := hclass_pair a2 b2 a1 b1 h2 h1 hnd_21
  rw [hM_eq1] at hc2
  rcases hc1 with hnob1 | hnoa1 | ⟨x1, hx1M, hx1a1, hx1b1, huniq1⟩
  · rcases hc2 with hnob2 | hnoa2 | ⟨x2, hx2M, hx2a2, hx2b2, huniq2⟩
    · exact finish_le5 (hcase_aa a1 b1 a2 b2 h1 h2 hnd_12 hnob1 hnob2 hno_out)
    · refine finish_le5 (hcase_aa a1 b1 b2 a2 h1 (hadj_symm _ _ h2) ?_ ?_ ?_ ?_)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha1b1, ha1b2, ha1a2⟩, ⟨hb1b2, hb1a2⟩, Ne.symm ha2b2⟩
      · rw [hM_eq3]; exact hnob1
      · rw [hM_eq3]; exact hnoa2
      · rw [hM_eq3]; exact hno_out
    · refine finish_le5 (hcase_ca a2 b2 a1 b1 x2 h2 h1 hnd_21 ?_ hx2a2 hx2b2 ?_ ?_ ?_)
      · rw [hM_eq1]; exact hx2M
      · rw [hM_eq1]; exact huniq2
      · rw [hM_eq1]; exact hnob1
      · rw [hM_eq1]; exact hno_out
  · rcases hc2 with hnob2 | hnoa2 | ⟨x2, hx2M, hx2a2, hx2b2, huniq2⟩
    · refine finish_le5 (hcase_aa b1 a1 a2 b2 (hadj_symm _ _ h1) h2 ?_ ?_ ?_ ?_)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨Ne.symm ha1b1, hb1a2, hb1b2⟩, ⟨ha1a2, ha1b2⟩, ha2b2⟩
      · rw [hM_eq2]; exact hnoa1
      · rw [hM_eq2]; exact hnob2
      · rw [hM_eq2]; exact hno_out
    · refine finish_le5 (hcase_aa b1 a1 b2 a2 (hadj_symm _ _ h1) (hadj_symm _ _ h2) ?_ ?_ ?_ ?_)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨Ne.symm ha1b1, hb1b2, hb1a2⟩, ⟨ha1b2, ha1a2⟩, Ne.symm ha2b2⟩
      · rw [hM_eq4]; exact hnoa1
      · rw [hM_eq4]; exact hnoa2
      · rw [hM_eq4]; exact hno_out
    · have hM_eq6 : ({a2, b2, b1, a1} : Finset (Fin m)) = M4 := by
        ext x; simp only [M4, mem_insert, mem_singleton]
        exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
      refine finish_le5 (hcase_ca a2 b2 b1 a1 x2 h2 (hadj_symm _ _ h1) ?_ ?_ hx2a2 hx2b2 ?_ ?_ ?_)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha2b2, Ne.symm hb1a2, Ne.symm ha1a2⟩, ⟨Ne.symm hb1b2, Ne.symm ha1b2⟩, Ne.symm ha1b1⟩
      · rw [hM_eq6]; exact hx2M
      · rw [hM_eq6]; exact huniq2
      · rw [hM_eq6]; exact hnoa1
      · rw [hM_eq6]; exact hno_out
  · rcases hc2 with hnob2 | hnoa2 | ⟨x2, hx2M, hx2a2, hx2b2, huniq2⟩
    · exact finish_le5 (hcase_ca a1 b1 a2 b2 x1 h1 h2 hnd_12 hx1M hx1a1 hx1b1 huniq1 hnob2 hno_out)
    · refine finish_le5 (hcase_ca a1 b1 b2 a2 x1 h1 (hadj_symm _ _ h2) ?_ ?_ hx1a1 hx1b1 ?_ ?_ ?_)
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨ha1b1, ha1b2, ha1a2⟩, ⟨hb1b2, hb1a2⟩, Ne.symm ha2b2⟩
      · rw [hM_eq3]; exact hx1M
      · rw [hM_eq3]; exact huniq1
      · rw [hM_eq3]; exact hnoa2
      · rw [hM_eq3]; exact hno_out
    · -- Case (1c) + (2c): Two triangles T1 = {a1, b1, x1} and T2 = {a2, b2, x2}!
      by_cases hx12 : x1 = x2
      · -- Shared vertex x1 = x2 => ALL edges inside 5-set insert x1 M4 => ≤ 5 * t!
        subst hx12
        apply finish_le5
        apply h5_of_K5 (insert x1 M4) (by
          have hM : M4.card ≤ 4 := by
            refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
            refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          exact (Finset.card_insert_le _ _).trans (by omega))
        intro w hw
        have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
        have hmem : ∀ a b : Fin m, adj a b → a ∈ insert x1 M4 := by
          intro a b hab
          by_cases haM : a ∈ M4
          · exact mem_insert_of_mem haM
          · rcases hno_out a b hab with ha | hb
            · exact (haM ha).elim
            · simp only [M4, mem_insert, mem_singleton] at hb
              rcases hb with rfl | rfl | rfl | rfl
              · exact mem_insert.mpr (Or.inl (huniq1 a haM (Or.inl hab)))
              · exact mem_insert.mpr (Or.inl (huniq1 a haM (Or.inr hab)))
              · exact mem_insert.mpr (Or.inl (huniq2 a haM (Or.inl hab)))
              · exact mem_insert.mpr (Or.inl (huniq2 a haM (Or.inr hab)))
        exact ⟨hmem _ _ hadj_w, hmem _ _ (hadj_symm _ _ hadj_w)⟩
      · -- Disjoint triangles A = {a1, b1, x1} and B = {a2, b2, x2}!
        let A : Finset (Fin m) := {a1, b1, x1}
        let B : Finset (Fin m) := {a2, b2, x2}
        simp only [M4, mem_insert, mem_singleton, not_or] at hx1M hx2M
        have hAc : A.card = 3 := by
          simp [A, ha1b1, Ne.symm hx1M.1, Ne.symm hx1M.2.1]
        have hBc : B.card = 3 := by
          simp [B, ha2b2, Ne.symm hx2M.2.2.1, Ne.symm hx2M.2.2.2]
        have hAB_disj : Disjoint A B := by
          rw [Finset.disjoint_left]
          intro z hzA hzB
          simp only [A, mem_insert, mem_singleton] at hzA
          simp only [B, mem_insert, mem_singleton] at hzB
          rcases hzA with rfl | rfl | rfl <;> rcases hzB with h | h | h
          · exact ha1a2 h
          · exact ha1b2 h
          · exact hx2M.1 h.symm
          · exact hb1a2 h
          · exact hb1b2 h
          · exact hx2M.2.1 h.symm
          · exact hx1M.2.2.1 h
          · exact hx1M.2.2.2 h
          · exact hx12 h
        -- Helper: every vertex in A has an opposite edge in A; same for B; so NO edge crosses A to B!
        have hoppA : ∀ p ∈ A, ∃ q r, q ∈ A ∧ r ∈ A ∧ p ≠ q ∧ p ≠ r ∧ adj q r := by
          intro p hp
          simp only [A, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨b1, x1, by simp [A], by simp [A], ha1b1, Ne.symm hx1M.1, hadj_symm _ _ hx1b1⟩
          · exact ⟨a1, x1, by simp [A], by simp [A], Ne.symm ha1b1, Ne.symm hx1M.2.1, hadj_symm _ _ hx1a1⟩
          · exact ⟨a1, b1, by simp [A], by simp [A], hx1M.1, hx1M.2.1, h1⟩
        have hoppB : ∀ p ∈ B, ∃ q r, q ∈ B ∧ r ∈ B ∧ p ≠ q ∧ p ≠ r ∧ adj q r := by
          intro p hp
          simp only [B, mem_insert, mem_singleton] at hp
          rcases hp with rfl | rfl | rfl
          · exact ⟨b2, x2, by simp [B], by simp [B], ha2b2, Ne.symm hx2M.2.2.1, hadj_symm _ _ hx2b2⟩
          · exact ⟨a2, x2, by simp [B], by simp [B], Ne.symm ha2b2, Ne.symm hx2M.2.2.2, hadj_symm _ _ hx2a2⟩
          · exact ⟨a2, b2, by simp [B], by simp [B], hx2M.2.2.1, hx2M.2.2.2, h2⟩
        have hno_cross : ∀ p ∈ A, ∀ q ∈ B, ¬ adj p q := by
          intro p hp q hq hpq
          rcases hoppA p hp with ⟨p', p'', hp', hp'', hpp', hpp'', hp'p''⟩
          rcases hoppB q hq with ⟨q', q'', hq', hq'', hqq', hqq'', hq'q''⟩
          have hdisj_el : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy hxy =>
            Finset.disjoint_left.mp hAB_disj hx (hxy ▸ hy)
          exact hno3 p q p' p'' q' q'' hpq hp'p'' hq'q'' (by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, not_false_eq_true, and_true]
            exact ⟨⟨hdisj_el p hp q hq, hpp', hpp'', hdisj_el p hp q' hq', hdisj_el p hp q'' hq''⟩,
                   ⟨(hdisj_el p' hp' q hq).symm, (hdisj_el p'' hp'' q hq).symm, hqq', hqq''⟩,
                   ⟨hadj_ne _ _ hp'p'', hdisj_el p' hp' q' hq', hdisj_el p' hp' q'' hq''⟩,
                   ⟨hdisj_el p'' hp'' q' hq', hdisj_el p'' hp'' q'' hq''⟩, hadj_ne _ _ hq'q''⟩)
        -- Every w ∈ S has BOTH colors in A OR BOTH colors in B!
        have hsplit : ∀ w ∈ S,
            (c.color u w ∈ A ∧ c.color v w ∈ A) ∨ (c.color u w ∈ B ∧ c.color v w ∈ B) := by
          intro w hw
          have hadj_w : adj (c.color u w) (c.color v w) := ⟨w, hw, Or.inl ⟨rfl, rfl⟩⟩
          have hmem_AB : ∀ p q : Fin m, adj p q → p ∈ A ∪ B := by
            intro p q hpq
            by_cases hpM : p ∈ M4
            · simp only [M4, mem_insert, mem_singleton] at hpM
              rcases hpM with rfl | rfl | rfl | rfl <;> simp [A, B]
            · rcases hno_out p q hpq with hp | hq
              · exact (hpM hp).elim
              · simp only [M4, mem_insert, mem_singleton] at hq
                rcases hq with rfl | rfl | rfl | rfl
                · have := huniq1 p hpM (Or.inl hpq); simp [A, this]
                · have := huniq1 p hpM (Or.inr hpq); simp [A, this]
                · have := huniq2 p hpM (Or.inl hpq); simp [B, this]
                · have := huniq2 p hpM (Or.inr hpq); simp [B, this]
          rcases mem_union.mp (hmem_AB _ _ hadj_w) with huA | huB <;>
          rcases mem_union.mp (hmem_AB _ _ (hadj_symm _ _ hadj_w)) with hvA | hvB
          · exact Or.inl ⟨huA, hvA⟩
          · exact (hno_cross _ huA _ hvB hadj_w).elim
          · exact (hno_cross _ hvA _ huB (hadj_symm _ _ hadj_w)).elim
          · exact Or.inr ⟨huB, hvB⟩
        -- Apply card_supported_in_set on K = A ∪ B (size 6)!
        have hK6 : (A ∪ B).card = 6 := by
          rw [Finset.card_union_of_disjoint hAB_disj, hAc, hBc]
        have hbound6 := card_supported_in_set c huv S hS_uv (A ∪ B) (fun w hw => by
          rcases hsplit w hw with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
          · exact ⟨mem_union_left _ h1', mem_union_left _ h2'⟩
          · exact ⟨mem_union_right _ h1', mem_union_right _ h2'⟩)
        constructor
        · have hsum_le : ∑ col ∈ A ∪ B, (if col = c.color u v then 2 * t - 2 else 2 * t) ≤ 12 * t := by
            calc _ ≤ ∑ _col ∈ A ∪ B, (2 * t) := Finset.sum_le_sum (fun col _ => by split_ifs <;> omega)
              _ = (A ∪ B).card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
              _ = 12 * t := by rw [hK6]; ring
          omega
        · intro heq ht
          have hnot_uv : c.color u v ∉ A ∪ B := by
            intro hmem
            have hsum_er : ∑ col ∈ A ∪ B, (if col = c.color u v then 2 * t - 2 else 2 * t) =
                (2 * t - 2) + ∑ col ∈ (A ∪ B).erase (c.color u v), (if col = c.color u v then 2 * t - 2 else 2 * t) := by
              rw [← Finset.add_sum_erase _ _ hmem, if_pos rfl]
            have hrest : ∑ col ∈ (A ∪ B).erase (c.color u v),
                (if col = c.color u v then 2 * t - 2 else 2 * t) ≤ 5 * (2 * t) := by
              calc _ ≤ ∑ _col ∈ (A ∪ B).erase (c.color u v), (2 * t) :=
                    Finset.sum_le_sum (fun col _ => by split_ifs <;> omega)
                _ = ((A ∪ B).erase (c.color u v)).card * (2 * t) := by rw [Finset.sum_const, smul_eq_mul]
                _ = 5 * (2 * t) := by rw [Finset.card_erase_of_mem hmem, hK6]
            omega
          exact ⟨A, B, hAc, hBc, hAB_disj,
            fun h => hnot_uv (mem_union_left _ h),
            fun h => hnot_uv (mem_union_right _ h), hsplit⟩

/-! ### Part 2: Uniform $K_{2,3}$ for $m \ge 8, t \ge 1$ -/

/-- **Uniform $K_{2,3}$ Theorem ($m \ge 8, t \ge 1$)**: Every balanced $m$-coloring of $K_{mt+1}$
with $m \ge 8$ and $t \ge 1$ contains a rainbow $K_{2,3}$. -/
theorem hasRainbow_K23_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK23 := by
  by_contra hno
  have hsum_le : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      n * (n - 1) * (6 * t) := by
    calc _ ≤ ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (6 * t) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv =>
            (no_K23_pair_bound c hno (Finset.mem_erase.mp hv).1.symm).1))
      _ = n * (n - 1) * (6 * t) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, mul_assoc]
  rw [sum_pair_nonloop_eq c (by omega)] at hsum_le
  have hnm : n - 1 = m * t := by omega
  rw [hnm] at hsum_le
  have hpos : 0 < n * m * t ^ 2 := by
    have : 0 < n := by omega
    positivity
  have h7 : n * m * (7 * t ^ 2) ≤ n * m * ((m - 1) * t ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))
  nlinarith

/-! ### Part 3: Equality Structure at $m = 7$ (`K_3 ⊔ K_3 ⊔ K_1` on every pair) -/

/-- At $m = 7$, avoiding rainbow $K_{2,3}$ forces EVERY pair `u ≠ v` to achieve equality
`E_nonloop(u, v) = 6 * t`, hence:
1. Every color class is transitive (disjoint union of $K_{t+1}$ cliques);
2. For every `u ≠ v`, `[7] \ {c(u, v)}` splits into two disjoint triples `A ⊔ B` such that
   `N_A(u) = N_A(v)`, `N_B(u) = N_B(v)`, and for every `w ∈ N_A(u)`, `c(u, w) ≠ c(v, w)`! -/
private lemma m7_equality_structure {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : 1 ≤ t) (hno : ¬ HasRainbow c graphK23) :
    (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      c.color u v = c.color u w → c.color v w = c.color u v) ∧
    (∀ u v : Fin n, u ≠ v →
      ∃ A B : Finset (Fin 7), A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
        c.color u v ∉ A ∧ c.color u v ∉ B ∧
        (∀ w : Fin n, w ≠ u → c.color u w ∈ A → w ≠ v ∧ c.color v w ∈ A ∧ c.color u w ≠ c.color v w) ∧
        (∀ w : Fin n, w ≠ u → c.color u w ∈ B → w ≠ v ∧ c.color v w ∈ B ∧ c.color u w ≠ c.color v w)) := by
  let S (u v : Fin n) := Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)
  have hsum_eq : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (S u v).card =
      ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (6 * t) := by
    have hs := sum_pair_nonloop_eq c (by decide)
    have hnm : n - 1 = 7 * t := by omega
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (S u v).card
        = n * 7 * (7 - 1) * t ^ 2 := hs
      _ = n * (n - 1) * (6 * t) := by rw [hnm]; ring
      _ = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (6 * t) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, mul_assoc]
  have hall_eq : ∀ u v : Fin n, u ≠ v → (S u v).card = 6 * t := by
    have h1 := (Finset.sum_eq_sum_iff_of_le (fun u _ =>
      Finset.sum_le_sum (fun v hv => (no_K23_pair_bound c hno (mem_erase.mp hv).1.symm).1))).mp hsum_eq
    intro u v huv
    have hv : v ∈ Finset.univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    exact (Finset.sum_eq_sum_iff_of_le (fun v' hv' =>
      (no_K23_pair_bound c hno (mem_erase.mp hv').1.symm).1)).mp (h1 u (mem_univ u)) v hv
  -- Extract split (A, B) for every pair u ≠ v
  have hpair_split : ∀ u v : Fin n, u ≠ v →
      ∃ A B : Finset (Fin 7), A.card = 3 ∧ B.card = 3 ∧ Disjoint A B ∧
        c.color u v ∉ A ∧ c.color u v ∉ B ∧
        (∀ w ∈ S u v, (c.color u w ∈ A ∧ c.color v w ∈ A) ∨ (c.color u w ∈ B ∧ c.color v w ∈ B)) := by
    intro u v huv
    exact (no_K23_pair_bound c hno huv).2 (hall_eq u v huv) ht
  -- Prove transitivity of every color class first!
  have htrans : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      c.color u v = c.color u w → c.color v w = c.color u v := by
    intro u v w huv huw hvw heq
    by_contra hne
    rcases hpair_split u v huv with ⟨A, B, _, _, _, hA, hB, hsp⟩
    have hwS : w ∈ S u v := mem_filter.mpr ⟨mem_univ w, huw.symm, hvw.symm, by rw [← heq]; exact Ne.symm hne⟩
    rcases hsp w hwS with ⟨huA, _⟩ | ⟨huB, _⟩
    · exact hA (heq ▸ huA)
    · exact hB (heq ▸ huB)
  refine ⟨htrans, fun u v huv => ?_⟩
  rcases hpair_split u v huv with ⟨A, B, hAc, hBc, hAB, hA_uv, hB_uv, hsp⟩
  -- For EVERY col ∈ A ∪ B, EVERY w ∈ colorNeighbors u col lies in S u v!
  -- Because total |S u v| = 6 * t and S u v ⊆ biUnion_{col ∈ A ∪ B} colorNeighbors u col (size 6 * t)!
  have hsub_u : S u v ⊆ (A ∪ B).biUnion (fun col => c.colorNeighbors u col) := by
    intro w hw
    rcases hsp w hw with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact mem_biUnion.mpr ⟨c.color u w, mem_union_left _ h1,
        c.mem_colorNeighbors.mpr ⟨(mem_filter.mp hw).2.1, rfl⟩⟩
    · exact mem_biUnion.mpr ⟨c.color u w, mem_union_right _ h1,
        c.mem_colorNeighbors.mpr ⟨(mem_filter.mp hw).2.1, rfl⟩⟩
  have hcard_rhs : ((A ∪ B).biUnion (fun col => c.colorNeighbors u col)).card = 6 * t := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun col _ => c.card_colorNeighbors u col), Finset.sum_const,
        Finset.card_union_of_disjoint hAB, hAc, hBc, smul_eq_mul]
    · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hEq : S u v = (A ∪ B).biUnion (fun col => c.colorNeighbors u col) :=
    Finset.eq_of_subset_of_card_le hsub_u (by rw [hcard_rhs, hall_eq u v huv])
  refine ⟨A, B, hAc, hBc, hAB, hA_uv, hB_uv, ?_, ?_⟩
  · intro w hwu hwA
    have hwS : w ∈ S u v := by
      rw [hEq]
      exact mem_biUnion.mpr ⟨c.color u w, mem_union_left _ hwA, c.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩
    rcases (mem_filter.mp hwS).2 with ⟨_, hwv, hne⟩
    rcases hsp w hwS with ⟨_, hvA⟩ | ⟨huB, _⟩
    · exact ⟨hwv, hvA, hne⟩
    · exact (Finset.disjoint_left.mp hAB hwA huB).elim
  · intro w hwu hwB
    have hwS : w ∈ S u v := by
      rw [hEq]
      exact mem_biUnion.mpr ⟨c.color u w, mem_union_right _ hwB, c.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩
    rcases (mem_filter.mp hwS).2 with ⟨_, hwv, hne⟩
    rcases hsp w hwS with ⟨huA, _⟩ | ⟨_, hvB⟩
    · exact (Finset.disjoint_left.mp hAB huA hwB).elim
    · exact ⟨hwv, hvB, hne⟩

/-! ### Part 4: $m = 7, t \ge 3$ (3-Line Pigeonhole, No Euler–Tarry Needed!) -/

/-- **3-Line Elementary Proof of Rainbow $K_{2,3}$ for ALL $m = 7, t \ge 3$**
(eliminating $t = 5$ / $K_{36}$ directly without Euler–Tarry!). -/
theorem hasRainbow_K23_m7_ge3 {n t : ℕ} (c : BalancedColoring n 7 t)
    (hn : n = 7 * t + 1) (ht : 3 ≤ t) :
    HasRainbow c graphK23 := by
  by_contra hno
  rcases m7_equality_structure c hn (by omega) hno with ⟨htrans, hsplit⟩
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
  rcases hsplit u v huv with ⟨A, _, hAc, _, _, _, _, hA, _⟩
  rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨c1, hc1⟩
  -- Map w ∈ N_{c1}(u) (size t ≥ 3) to c(v, w) ∈ A.erase c1 (size 2) => Pigeonhole collision!
  have hmaps : ∀ w ∈ c.colorNeighbors u c1, c.color v w ∈ A.erase c1 := by
    intro w hw
    rcases c.mem_colorNeighbors.mp hw with ⟨hwu, hcol⟩
    rcases hA w hwu (hcol ▸ hc1) with ⟨_, hvA, hne⟩
    exact mem_erase.mpr ⟨by rw [← hcol]; exact hne.symm, hvA⟩
  have hlt : (A.erase c1).card < (c.colorNeighbors u c1).card := by
    rw [Finset.card_erase_of_mem hc1, hAc, c.card_colorNeighbors]; omega
  rcases Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmaps with
    ⟨w1, hw1, w2, hw2, hw12, hcol_eq⟩
  rcases c.mem_colorNeighbors.mp hw1 with ⟨hw1u, h1c1⟩
  rcases c.mem_colorNeighbors.mp hw2 with ⟨hw2u, h2c1⟩
  rcases hA w1 hw1u (h1c1 ▸ hc1) with ⟨hw1v, _, h1ne⟩
  rcases hA w2 hw2u (h2c1 ▸ hc1) with ⟨hw2v, _, _⟩
  -- Transitivity of color c1 gives c(w1, w2) = c1; transitivity of color c(v, w1) gives c(w1, w2) = c(v, w1)!
  have heq1 : c.color w1 w2 = c1 := by
    have := htrans u w1 w2 hw1u.symm hw2u.symm hw12 (h1c1.trans h2c1.symm)
    exact this.trans h1c1
  have heq2 : c.color w1 w2 = c.color v w1 :=
    htrans v w1 w2 hw1v.symm hw2v.symm hw12 hcol_eq
  exact h1ne (h1c1.trans (heq1.symm.trans heq2))

/-! ### Part 5: $m = 7, t = 2$ ($K_{15}$, 6-Line Split-Invariance Proof!) -/

/-- **6-Line Elementary Proof of Rainbow $K_{2,3}$ on $K_{15}$ ($m = 7, t = 2$)**. -/
theorem hasRainbow_K23_m7_t2 (c : BalancedColoring 15 7 2) :
    HasRainbow c graphK23 := by
  by_contra hno
  rcases m7_equality_structure c (by decide) (by decide) hno with ⟨htrans, hsplit⟩
  -- Pick any vertex u = 0 and its color-0 triangle T0 = {u, v, z}
  let u : Fin 15 := ⟨0, by decide⟩
  let c0 : Fin 7 := ⟨0, by decide⟩
  have hcard2 : (c.colorNeighbors u c0).card = 2 := c.card_colorNeighbors u c0
  rcases Finset.card_eq_two.mp hcard2 with ⟨v, z, hvz, hN0_eq⟩
  have hv_mem : v ∈ c.colorNeighbors u c0 := by rw [hN0_eq]; simp
  have hz_mem : z ∈ c.colorNeighbors u c0 := by rw [hN0_eq]; simp
  rcases c.mem_colorNeighbors.mp hv_mem with ⟨hvu, hcuv⟩
  rcases c.mem_colorNeighbors.mp hz_mem with ⟨hzu, hcuz⟩
  have hcvz : c.color v z = c0 := (htrans u v z hvu.symm hzu.symm hvz (hcuv.trans hcuz.symm)).trans hcuv
  -- Splits for (u, v), (u, z), and (v, z)
  rcases hsplit u v hvu.symm with ⟨A, B, hAc, hBc, hAB, hA0, hB0, hA_uv, hB_uv⟩
  rcases hsplit u z hzu.symm with ⟨A', B', hA'c, hB'c, hA'B', hA'0, hB'0, hA_uz, hB_uz⟩
  rcases hsplit v z hvz with ⟨A'', B'', hA''c, hB''c, hA''B'', hA''0, hB''0, hA_vz, hB_vz⟩
  rw [hcuv] at hA0 hB0
  rw [hcuz] at hA'0 hB'0
  rw [hcvz] at hA''0 hB''0
  -- Notice A ∪ B = univ.erase c0, and A' ∪ B' = univ.erase c0, and A'' ∪ B'' = univ.erase c0
  have hAB_all : A ∪ B = Finset.univ.erase c0 := Finset.eq_of_subset_of_card_le
    (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
    (by rw [Finset.card_union_of_disjoint hAB, hAc, hBc, Finset.card_erase_of_mem (mem_univ c0), Finset.card_univ, Fintype.card_fin])
  have hA'B'_all : A' ∪ B' = Finset.univ.erase c0 := Finset.eq_of_subset_of_card_le
    (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
    (by rw [Finset.card_union_of_disjoint hA'B', hA'c, hB'c, Finset.card_erase_of_mem (mem_univ c0), Finset.card_univ, Fintype.card_fin])
  -- Helper: given any col ∈ Fin 7 and vertices a ≠ b with c(a, b) ≠ col, the 2 vertices of N_col(a)
  -- see 2 DISTINCT colors at b!
  have htwo_cols : ∀ (a b : Fin 15) (col : Fin 7), a ≠ b → c.color a b ≠ col →
      ∃ w1 w2, w1 ∈ c.colorNeighbors a col ∧ w2 ∈ c.colorNeighbors a col ∧
        w1 ≠ w2 ∧ c.color b w1 ≠ c.color b w2 := by
    intro a b col hab hcab
    rcases Finset.card_eq_two.mp (c.card_colorNeighbors a col) with ⟨w1, w2, hw12, hEq⟩
    have hw1 : w1 ∈ c.colorNeighbors a col := by rw [hEq]; simp
    have hw2 : w2 ∈ c.colorNeighbors a col := by rw [hEq]; simp
    refine ⟨w1, w2, hw1, hw2, hw12, fun hsame => ?_⟩
    rcases c.mem_colorNeighbors.mp hw1 with ⟨hw1a, hc1⟩
    rcases c.mem_colorNeighbors.mp hw2 with ⟨hw2a, hc2⟩
    have hw1b : w1 ≠ b := by intro h; subst h; exact hcab hc1
    have hw2b : w2 ≠ b := by intro h; subst h; exact hcab hc2
    have h1 := (htrans a w1 w2 hw1a.symm hw2a.symm hw12 (hc1.trans hc2.symm)).trans hc1
    have h2 := htrans b w1 w2 hw1b.symm hw2b.symm hw12 hsame
    have hcb : c.color b w1 = col := h2.symm.trans h1
    have hba : c.color a b = col := by
      have := htrans w1 a b hw1a hw1b hab (by rw [c.symm w1 a, c.symm w1 b]; exact hc1.trans hcb.symm)
      exact this.trans (by rw [c.symm]; exact hc1)
    exact hcab hba
  -- Step 1: Prove A' = A ∨ A' = B (split invariance on T0 = {u, v, z}!)
  have hsame_split : A' = A ∨ A' = B := by
    by_contra hdiff
    push Not at hdiff
    -- Since A, A' are 3-subsets of univ.erase c0 (size 6) and A' ≠ A and A' ≠ B,
    -- we have |A ∩ A'| ∈ {1, 2}. Pick a color k ∈ A \ A' (when |A ∩ A'| = 2) or swap A' ↔ B' so |A ∩ A'| = 2!
    have h_inter_ne0 : (A ∩ A').card ≠ 0 := by
      intro h0
      have hdisj : Disjoint A A' := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)
      have hsub : A' ⊆ B := by
        intro x hx
        have hmem : x ∈ A ∪ B := by rw [hAB_all, ← hA'B'_all]; exact mem_union_left _ hx
        rcases mem_union.mp hmem with hA' | hB'
        · exact (Finset.disjoint_left.mp hdisj hA' hx).elim
        · exact hB'
      exact hdiff.2 (Finset.eq_of_subset_of_card_le hsub (by rw [hA'c, hBc]))
    have h_inter_ne3 : (A ∩ A').card ≠ 3 := by
      intro h3
      have : A ∩ A' = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, hAc])
      have hsub : A ⊆ A' := by rw [← this]; exact Finset.inter_subset_right
      exact hdiff.1 (Finset.eq_of_subset_of_card_le hsub (by rw [hAc, hA'c])).symm
    -- Helper: if |X ∩ Y| = 2 and |X| = |Y| = 3 (with X ⊔ Xc = Y ⊔ Yc = univ.erase c0,
    -- X = A, Y ∈ {A', B'}), derive contradiction on color k ∈ X \ Y in H(v, z)!
    have hcontra_2 : ∀ (Y Yc : Finset (Fin 7)),
        Y.card = 3 → Yc.card = 3 → Disjoint Y Yc → c0 ∉ Y → c0 ∉ Yc →
        (∀ w : Fin 15, w ≠ u → c.color u w ∈ Y → w ≠ z ∧ c.color z w ∈ Y ∧ c.color u w ≠ c.color z w) →
        (∀ w : Fin 15, w ≠ u → c.color u w ∈ Yc → w ≠ z ∧ c.color z w ∈ Yc ∧ c.color u w ≠ c.color z w) →
        (A ∩ Y).card = 2 → False := by
      intro Y Yc hYc hYcc hYYc hY0 hYc0 hY_uz hYc_uz hI2
      -- Pick the unique color k ∈ A \ Y (size 1)
      have hsdiff : (A \ Y).card = 1 := by
        have := Finset.card_sdiff_add_card_inter A Y; omega
      rcases Finset.card_eq_one.mp hsdiff with ⟨k, hk_eq⟩
      have hk_mem : k ∈ A \ Y := by rw [hk_eq]; simp
      rcases mem_sdiff.mp hk_mem with ⟨hkA, hk_nY⟩
      have hk0 : k ≠ c0 := fun h => hA0 (h ▸ hkA)
      -- 1. N_k(v) (size 2) lies in N_A(v) = N_A(u), and avoids N_k(u) (since c(u,v)=c0≠k),
      --    so EVERY w ∈ N_k(v) has c(u, w) ∈ A \ {k} = A ∩ Y ⊆ Y, hence c(z, w) ∈ Y!
      rcases htwo_cols v z k hvz (by rw [hcvz]; exact hk0.symm) with
        ⟨w1, w2, hw1v, hw2v, _, hzw12⟩
      have hzw_Y : ∀ w ∈ c.colorNeighbors v k, w ≠ z ∧ c.color z w ∈ Y ∧ c.color v w = k := by
        intro w hw
        rcases c.mem_colorNeighbors.mp hw with ⟨hwv, hcvw⟩
        have hwu : w ≠ u := by intro h; subst h; rw [c.symm v u, hcuv] at hcvw; exact hk0 hcvw.symm
        have huA : c.color u w ∈ A := by
          have : c.color u w ∈ A ∪ B := by
            rw [hAB_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
            intro heq
            have := (htrans u v w hvu.symm hwu.symm hwv.symm (hcuv.trans heq.symm)).trans hcuv
            exact hk0 (hcvw.symm.trans this)
          rcases mem_union.mp this with h | h
          · exact h
          · rcases hB_uv w hwu h with ⟨_, hvB, _⟩
            rw [hcvw] at hvB; exact (Finset.disjoint_left.mp hAB hkA hvB).elim
        have huk_ne : c.color u w ≠ k := by
          intro heq
          have := (htrans w u v hwu hwv hvu.symm (by rw [c.symm w u, c.symm w v]; exact heq.trans hcvw.symm)).trans ((c.symm w u).trans heq)
          exact hk0 (this.symm.trans hcuv)
        have huY : c.color u w ∈ Y := by
          by_contra hnot
          have hmem_s : c.color u w ∈ A \ Y := mem_sdiff.mpr ⟨huA, hnot⟩
          rw [hk_eq, mem_singleton] at hmem_s
          exact huk_ne hmem_s
        rcases hY_uz w hwu huY with ⟨hwz, hzwY, _⟩
        exact ⟨hwz, hzwY, hcvw⟩
      rcases hzw_Y w1 hw1v with ⟨hw1z, h1Y, h1vk⟩
      rcases hzw_Y w2 hw2v with ⟨hw2z, h2Y, h2vk⟩
      -- 2. N_k(z) (size 2) lies in N_{Yc}(z) = N_{Yc}(u) \ N_k(u) ⊆ N_B(u) (since Yc \ {k} ⊆ B!),
      --    so EVERY w ∈ N_k(z) has c(u, w) ∈ B, hence c(v, w) ∈ B!
      rcases htwo_cols z v k hvz.symm (by rw [c.symm, hcvz]; exact hk0.symm) with
        ⟨x1, x2, hx1z, hx2z, _, hvx12⟩
      have hYYc_all : Y ∪ Yc = Finset.univ.erase c0 := Finset.eq_of_subset_of_card_le
        (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
        (by rw [Finset.card_union_of_disjoint hYYc, hYc, hYcc, Finset.card_erase_of_mem (mem_univ c0), Finset.card_univ, Fintype.card_fin])
      have hkYc : k ∈ Yc := by
        have : k ∈ Y ∪ Yc := by rw [hYYc_all]; exact mem_erase.mpr ⟨hk0, mem_univ _⟩
        rcases mem_union.mp this with h | h
        · exact (hk_nY h).elim
        · exact h
      have hvx_B : ∀ x ∈ c.colorNeighbors z k, x ≠ v ∧ c.color v x ∈ B ∧ c.color z x = k := by
        intro x hx
        rcases c.mem_colorNeighbors.mp hx with ⟨hxz, hczx⟩
        have hxu : x ≠ u := by intro h; subst h; rw [c.symm z u, hcuz] at hczx; exact hk0 hczx.symm
        have huYc : c.color u x ∈ Yc := by
          have : c.color u x ∈ Y ∪ Yc := by
            rw [hYYc_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
            intro heq
            have := (htrans u z x hzu.symm hxu.symm hxz.symm (hcuz.trans heq.symm)).trans hcuz
            exact hk0 (hczx.symm.trans this)
          rcases mem_union.mp this with h | h
          · rcases hY_uz x hxu h with ⟨_, hzY, _⟩
            rw [hczx] at hzY; exact (Finset.disjoint_left.mp hYYc hzY hkYc).elim
          · exact h
        have huk_ne : c.color u x ≠ k := by
          intro heq
          have := (htrans x u z hxu hxz hzu.symm (by rw [c.symm x u, c.symm x z]; exact heq.trans hczx.symm)).trans ((c.symm x u).trans heq)
          exact hk0 (this.symm.trans hcuz)
        have huB : c.color u x ∈ B := by
          have hmem : c.color u x ∈ A ∪ B := by
            rw [hAB_all, ← hYYc_all]; exact mem_union_right _ huYc
          rcases mem_union.mp hmem with huA | huB
          · have hnotY : c.color u x ∉ Y := fun h => Finset.disjoint_left.mp hYYc h huYc
            have hs : c.color u x ∈ A \ Y := mem_sdiff.mpr ⟨huA, hnotY⟩
            rw [hk_eq, mem_singleton] at hs
            exact (huk_ne hs).elim
          · exact huB
        rcases hB_uv x hxu huB with ⟨hxv, hvB, _⟩
        exact ⟨hxv, hvB, hczx⟩
      rcases hvx_B x1 hx1z with ⟨hx1v, h1B, h1zk⟩
      rcases hvx_B x2 hx2z with ⟨hx2v, h2B, h2zk⟩
      -- 3. Now look at the split (A'', B'') of H(v, z) on color k!
      --    Let T'' be the triple of {A'', B''} containing k (size 3, so T''.erase k has size 2).
      --    Both c(z, w1) ≠ c(z, w2) lie in (T''.erase k) ∩ Y, AND both c(v, x1) ≠ c(v, x2) lie in (T''.erase k) ∩ B!
      --    Since |Y ∩ B| = 1 (because |Y| = 3 and |Y ∩ A| = 2!), |(T''.erase k) ∩ Y| + |(T''.erase k) ∩ B| ≤ 2 + 1 = 3 < 4!
      have hA''B''_all : A'' ∪ B'' = Finset.univ.erase c0 := Finset.eq_of_subset_of_card_le
        (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
        (by rw [Finset.card_union_of_disjoint hA''B'', hA''c, hB''c, Finset.card_erase_of_mem (mem_univ c0), Finset.card_univ, Fintype.card_fin])
      have hk_in : k ∈ A'' ∪ B'' := by rw [hA''B''_all]; exact mem_erase.mpr ⟨hk0, mem_univ _⟩
      -- Both w1, w2 have c(v, wi) = k, and both x1, x2 have c(z, xi) = k.
      -- So all 4 colors {c(z,w1), c(z,w2), c(v,x1), c(v,x2)} lie in T''.erase k (size 2)!
      have h4_in_T : ∀ T'' : Finset (Fin 7), T''.card = 3 → k ∈ T'' →
          (∀ w : Fin 15, w ≠ v → c.color v w ∈ T'' → w ≠ z ∧ c.color z w ∈ T'' ∧ c.color v w ≠ c.color z w) →
          (∀ x : Fin 15, x ≠ z → c.color z x ∈ T'' → x ≠ v ∧ c.color v x ∈ T'' ∧ c.color z x ≠ c.color v x) →
          False := by
        intro T'' hTc hkT hTv hTz
        have h1T : c.color z w1 ∈ T''.erase k := by
          rcases hTv w1 (c.mem_colorNeighbors.mp hw1v).1 (h1vk ▸ hkT) with ⟨_, hzT, hne⟩
          exact mem_erase.mpr ⟨by rw [← h1vk]; exact hne.symm, hzT⟩
        have h2T : c.color z w2 ∈ T''.erase k := by
          rcases hTv w2 (c.mem_colorNeighbors.mp hw2v).1 (h2vk ▸ hkT) with ⟨_, hzT, hne⟩
          exact mem_erase.mpr ⟨by rw [← h2vk]; exact hne.symm, hzT⟩
        have h3T : c.color v x1 ∈ T''.erase k := by
          rcases hTz x1 (c.mem_colorNeighbors.mp hx1z).1 (h1zk ▸ hkT) with ⟨_, hvT, hne⟩
          exact mem_erase.mpr ⟨by rw [← h1zk]; exact hne.symm, hvT⟩
        have h4T : c.color v x2 ∈ T''.erase k := by
          rcases hTz x2 (c.mem_colorNeighbors.mp hx2z).1 (h2zk ▸ hkT) with ⟨_, hvT, hne⟩
          exact mem_erase.mpr ⟨by rw [← h2zk]; exact hne.symm, hvT⟩
        -- Since |(T''.erase k)| = 2 and c(z,w1) ≠ c(z,w2) are both in T''.erase k, T''.erase k = {c(z,w1), c(z,w2)} ⊆ Y!
        -- And similarly T''.erase k = {c(v,x1), c(v,x2)} ⊆ B!
        -- Therefore T''.erase k ⊆ Y ∩ B, so 2 ≤ |Y ∩ B|!
        -- Wait: Y ⊆ A ∪ B and A ∩ B = ∅ => |Y ∩ A| + |Y ∩ B| = |Y| = 3 => |Y ∩ B| = 1 < 2, CONTRADICTION!
        have hsubY : T''.erase k ⊆ Y := by
          have hpair_sub : ({c.color z w1, c.color z w2} : Finset (Fin 7)) ⊆ T''.erase k := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have hpair_card : ({c.color z w1, c.color z w2} : Finset (Fin 7)).card = 2 := by
            simp [hzw12]
          have heq_pair : ({c.color z w1, c.color z w2} : Finset (Fin 7)) = T''.erase k :=
            Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_erase_of_mem hkT, hTc, hpair_card])
          rw [← heq_pair]
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        have hsubB : T''.erase k ⊆ B := by
          have hpair_sub : ({c.color v x1, c.color v x2} : Finset (Fin 7)) ⊆ T''.erase k := by
            intro q hq; simp only [mem_insert, mem_singleton] at hq
            rcases hq with rfl | rfl <;> assumption
          have hpair_card : ({c.color v x1, c.color v x2} : Finset (Fin 7)).card = 2 := by
            simp [hvx12]
          have heq_pair : ({c.color v x1, c.color v x2} : Finset (Fin 7)) = T''.erase k :=
            Finset.eq_of_subset_of_card_le hpair_sub (by rw [Finset.card_erase_of_mem hkT, hTc, hpair_card])
          rw [← heq_pair]
          intro q hq; simp only [mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl <;> assumption
        have hsubYB : T''.erase k ⊆ Y ∩ B := Finset.subset_inter hsubY hsubB
        have hYB_ge2 : 2 ≤ (Y ∩ B).card := by
          have := Finset.card_le_card hsubYB
          rw [Finset.card_erase_of_mem hkT, hTc] at this; exact this
        have hY_part : Y = (Y ∩ A) ∪ (Y ∩ B) := by
          ext q; simp only [mem_union, mem_inter]
          constructor
          · intro hq
            have hqAB : q ∈ A ∪ B := by rw [hAB_all, ← hYYc_all]; exact mem_union_left _ hq
            rcases mem_union.mp hqAB with h | h
            · exact Or.inl ⟨hq, h⟩
            · exact Or.inr ⟨hq, h⟩
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        have hY_card_sum : Y.card = (Y ∩ A).card + (Y ∩ B).card := by
          conv_lhs => rw [hY_part]
          rw [Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; intro q h1 h2
          exact Finset.disjoint_left.mp hAB (mem_inter.mp h1).2 (mem_inter.mp h2).2
        have hcomm : (Y ∩ A).card = 2 := by rw [Finset.inter_comm]; exact hI2
        omega
      -- Helper to lift hA_vz / hB_vz to z-side by symmetry of v and z!
      have hA_zv : ∀ x : Fin 15, x ≠ z → c.color z x ∈ A'' → x ≠ v ∧ c.color v x ∈ A'' ∧ c.color z x ≠ c.color v x := by
        intro x hxz hzxA
        have hxv : x ≠ v := by intro h; subst h; rw [c.symm z x, hcvz] at hzxA; exact hA''0 hzxA
        have hv_in : c.color v x ∈ A'' ∪ B'' := by
          rw [hA''B''_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro heq
          have := (htrans v z x hvz hxv.symm hxz.symm (hcvz.trans heq.symm)).trans hcvz
          exact hA''0 (this ▸ hzxA)
        rcases mem_union.mp hv_in with hvA'' | hvB''
        · rcases hA_vz x hxv hvA'' with ⟨_, _, hne⟩
          exact ⟨hxv, hvA'', hne.symm⟩
        · rcases hB_vz x hxv hvB'' with ⟨_, hzB'', _⟩
          exact (Finset.disjoint_left.mp hA''B'' hzxA hzB'').elim
      have hB_zv : ∀ x : Fin 15, x ≠ z → c.color z x ∈ B'' → x ≠ v ∧ c.color v x ∈ B'' ∧ c.color z x ≠ c.color v x := by
        intro x hxz hzxB
        have hxv : x ≠ v := by intro h; subst h; rw [c.symm z x, hcvz] at hzxB; exact hB''0 hzxB
        have hv_in : c.color v x ∈ A'' ∪ B'' := by
          rw [hA''B''_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro heq
          have := (htrans v z x hvz hxv.symm hxz.symm (hcvz.trans heq.symm)).trans hcvz
          exact hB''0 (this ▸ hzxB)
        rcases mem_union.mp hv_in with hvA'' | hvB''
        · rcases hA_vz x hxv hvA'' with ⟨_, hzA'', _⟩
          exact (Finset.disjoint_left.mp hA''B'' hzA'' hzxB).elim
        · rcases hB_vz x hxv hvB'' with ⟨_, _, hne⟩
          exact ⟨hxv, hvB'', hne.symm⟩
      rcases mem_union.mp hk_in with hkA'' | hkB''
      · exact h4_in_T A'' hA''c hkA'' hA_vz hA_zv
      · exact h4_in_T B'' hB''c hkB'' hB_vz hB_zv
    -- Now |A ∩ A'| ∈ {1, 2}! If 2, apply hcontra_2 to (A', B'); if 1, then |A ∩ B'| = 2, apply to (B', A')!
    have hle3 : (A ∩ A').card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans (le_of_eq hAc)
    have hcase : (A ∩ A').card = 2 ∨ (A ∩ A').card = 1 := by omega
    rcases hcase with h2 | h1
    · exact hcontra_2 A' B' hA'c hB'c hA'B' hA'0 hB'0 hA_uz hB_uz h2
    · have hA_part : A = (A ∩ A') ∪ (A ∩ B') := by
        ext q; simp only [mem_union, mem_inter]
        constructor
        · intro hq
          have hq' : q ∈ A' ∪ B' := by rw [hA'B'_all, ← hAB_all]; exact mem_union_left _ hq
          rcases mem_union.mp hq' with h | h
          · exact Or.inl ⟨hq, h⟩
          · exact Or.inr ⟨hq, h⟩
        · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      have hAB'_card : (A ∩ B').card = 2 := by
        have hsum : A.card = (A ∩ A').card + (A ∩ B').card := by
          conv_lhs => rw [hA_part]
          rw [Finset.card_union_of_disjoint]
          rw [Finset.disjoint_left]; intro q ha1 ha2
          exact Finset.disjoint_left.mp hA'B' (mem_inter.mp ha1).2 (mem_inter.mp ha2).2
        omega
      exact hcontra_2 B' A' hB'c hA'c hA'B'.symm hB'0 hA'0 hB_uz hA_uz hAB'_card
  -- Step 2: Now A' = A or A' = B, so N_A(u) = N_A(v) = N_A(z) and N_B(u) = N_B(v) = N_B(z)!
  have hB'_eq_B : A' = A → B' = B := by
    intro hAA
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by rw [hB'c, hBc])
    have hq_in : q ∈ A ∪ B := by rw [hAB_all, ← hA'B'_all]; exact mem_union_right _ hq
    rcases mem_union.mp hq_in with hA_q | hB_q
    · exact (Finset.disjoint_left.mp hA'B' (hAA.symm ▸ hA_q) hq).elim
    · exact hB_q
  have hB'_eq_A : A' = B → B' = A := by
    intro hAB'
    refine Finset.eq_of_subset_of_card_le (fun q hq => ?_) (by rw [hB'c, hAc])
    have hq_in : q ∈ A ∪ B := by rw [hAB_all, ← hA'B'_all]; exact mem_union_right _ hq
    rcases mem_union.mp hq_in with hA_q | hB_q
    · exact hA_q
    · exact (Finset.disjoint_left.mp hA'B' (hAB'.symm ▸ hB_q) hq).elim
  have hA_uz' : ∀ w : Fin 15, w ≠ u → c.color u w ∈ A → w ≠ z ∧ c.color z w ∈ A ∧ c.color u w ≠ c.color z w := by
    rcases hsame_split with h1 | h2
    · rw [← h1]; exact hA_uz
    · rw [← hB'_eq_A h2]; exact hB_uz
  have hB_uz' : ∀ w : Fin 15, w ≠ u → c.color u w ∈ B → w ≠ z ∧ c.color z w ∈ B ∧ c.color u w ≠ c.color z w := by
    rcases hsame_split with h1 | h2
    · rw [← hB'_eq_B h1]; exact hB_uz
    · rw [← h2]; exact hA_uz
  -- Define W_B := biUnion_{col ∈ B} N_col(u) (exact size 3 * 2 = 6)!
  let W_B : Finset (Fin 15) := B.biUnion (fun col => c.colorNeighbors u col)
  have hWB_card : W_B.card = 6 := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun col _ => c.card_colorNeighbors u col), Finset.sum_const, hBc, smul_eq_mul]
    · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  -- For EVERY x ∈ W_B and EVERY col ∈ A, BOTH colorNeighbors of x in col lie INSIDE W_B!
  have hWB_closed : ∀ x ∈ W_B, ∀ col ∈ A, c.colorNeighbors x col ⊆ W_B := by
    intro x hx col hcolA y hy
    rcases c.mem_colorNeighbors.mp hy with ⟨hyx, hcxy⟩
    rcases mem_biUnion.mp hx with ⟨bx, hbxB, hxu_mem⟩
    rcases c.mem_colorNeighbors.mp hxu_mem with ⟨hxu, hcux⟩
    have hcol0 : col ≠ c0 := fun h => hA0 (h ▸ hcolA)
    -- y cannot be u, v, or z (else x would have an A-edge to u, v, or z, contradicting x ∈ W_B!)
    have hyu : y ≠ u := by
      intro h; rw [h, c.symm x u, hcux] at hcxy
      exact Finset.disjoint_left.mp hAB hcolA (hcxy ▸ hbxB)
    have hyv : y ≠ v := by
      intro h
      rcases hB_uv x hxu (hcux ▸ hbxB) with ⟨_, hxvB, _⟩
      rw [h, c.symm x v] at hcxy
      exact Finset.disjoint_left.mp hAB hcolA (hcxy ▸ hxvB)
    have hyz : y ≠ z := by
      intro h
      rcases hB_uz' x hxu (hcux ▸ hbxB) with ⟨_, hxzB, _⟩
      rw [h, c.symm x z] at hcxy
      exact Finset.disjoint_left.mp hAB hcolA (hcxy ▸ hxzB)
    have hy_not_A : c.color u y ∉ A := by
      intro huyA
      let W_A : Finset (Fin 15) := A.biUnion (fun a => c.colorNeighbors u a)
      have hWA_card : W_A.card = 6 := by
        rw [Finset.card_biUnion]
        · rw [Finset.sum_congr rfl (fun a _ => c.card_colorNeighbors u a), Finset.sum_const, hAc, smul_eq_mul]
        · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2; exact hne (h1.2.symm.trans h2.2)
      -- N_col(u), N_col(v), N_col(z) are 3 pairwise disjoint 2-subsets of W_A, hence their union IS W_A!
      have hNu_sub : c.colorNeighbors u col ⊆ W_A := fun w hw => mem_biUnion.mpr ⟨col, hcolA, hw⟩
      have hNv_sub : c.colorNeighbors v col ⊆ W_A := by
        intro w hw
        rcases c.mem_colorNeighbors.mp hw with ⟨hwv, hcvw⟩
        have hwu : w ≠ u := by intro h; rw [h, c.symm v u, hcuv] at hcvw; exact hcol0 hcvw.symm
        have huAB : c.color u w ∈ A ∪ B := by
          rw [hAB_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro heq
          have := (htrans u v w hvu.symm hwu.symm hwv.symm (hcuv.trans heq.symm)).trans hcuv
          exact hcol0 (hcvw.symm.trans this)
        rcases mem_union.mp huAB with h | h
        · exact mem_biUnion.mpr ⟨c.color u w, h, c.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩
        · rcases hB_uv w hwu h with ⟨_, hvB, _⟩
          exact (Finset.disjoint_left.mp hAB hcolA (hcvw ▸ hvB)).elim
      have hNz_sub : c.colorNeighbors z col ⊆ W_A := by
        intro w hw
        rcases c.mem_colorNeighbors.mp hw with ⟨hwz, hczw⟩
        have hwu : w ≠ u := by intro h; rw [h, c.symm z u, hcuz] at hczw; exact hcol0 hczw.symm
        have huAB : c.color u w ∈ A ∪ B := by
          rw [hAB_all]; refine mem_erase.mpr ⟨?_, mem_univ _⟩
          intro heq
          have := (htrans u z w hzu.symm hwu.symm hwz.symm (hcuz.trans heq.symm)).trans hcuz
          exact hcol0 (hczw.symm.trans this)
        rcases mem_union.mp huAB with h | h
        · exact mem_biUnion.mpr ⟨c.color u w, h, c.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩
        · rcases hB_uz' w hwu h with ⟨_, hzB, _⟩
          exact (Finset.disjoint_left.mp hAB hcolA (hczw ▸ hzB)).elim
      have hdisj_uv : Disjoint (c.colorNeighbors u col) (c.colorNeighbors v col) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rcases c.mem_colorNeighbors.mp h1 with ⟨hwu, hcuw⟩
        rcases c.mem_colorNeighbors.mp h2 with ⟨hwv, hcvw⟩
        have := (htrans w u v hwu hwv hvu.symm (by rw [c.symm w u, c.symm w v]; exact hcuw.trans hcvw.symm)).trans ((c.symm w u).trans hcuw)
        exact hcol0 (this.symm.trans hcuv)
      have hdisj_uz : Disjoint (c.colorNeighbors u col) (c.colorNeighbors z col) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rcases c.mem_colorNeighbors.mp h1 with ⟨hwu, hcuw⟩
        rcases c.mem_colorNeighbors.mp h2 with ⟨hwz, hczw⟩
        have := (htrans w u z hwu hwz hzu.symm (by rw [c.symm w u, c.symm w z]; exact hcuw.trans hczw.symm)).trans ((c.symm w u).trans hcuw)
        exact hcol0 (this.symm.trans hcuz)
      have hdisj_vz : Disjoint (c.colorNeighbors v col) (c.colorNeighbors z col) := by
        rw [Finset.disjoint_left]; intro w h1 h2
        rcases c.mem_colorNeighbors.mp h1 with ⟨hwv, hcvw⟩
        rcases c.mem_colorNeighbors.mp h2 with ⟨hwz, hczw⟩
        have := (htrans w v z hwv hwz hvz (by rw [c.symm w v, c.symm w z]; exact hcvw.trans hczw.symm)).trans ((c.symm w v).trans hcvw)
        exact hcol0 (this.symm.trans hcvz)
      have hWA_eq : c.colorNeighbors u col ∪ c.colorNeighbors v col ∪ c.colorNeighbors z col = W_A := by
        refine Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.union_subset hNu_sub hNv_sub) hNz_sub) ?_
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_uz, hdisj_vz⟩),
            Finset.card_union_of_disjoint hdisj_uv,
            c.card_colorNeighbors, c.card_colorNeighbors, c.card_colorNeighbors, hWA_card]
      have hyWA : y ∈ W_A := mem_biUnion.mpr ⟨c.color u y, huyA, c.mem_colorNeighbors.mpr ⟨hyu, rfl⟩⟩
      rw [← hWA_eq, mem_union, mem_union] at hyWA
      rcases hyWA with (hyu_c | hyv_c) | hyz_c
      · rcases c.mem_colorNeighbors.mp hyu_c with ⟨_, hcuy⟩
        have h1 := (htrans y x u hyx hyu hxu (by rw [c.symm y x, c.symm y u]; exact hcxy.trans hcuy.symm)).trans ((c.symm y x).trans hcxy)
        rw [c.symm x u, hcux] at h1
        exact Finset.disjoint_left.mp hAB hcolA (h1 ▸ hbxB)
      · rcases c.mem_colorNeighbors.mp hyv_c with ⟨_, hcvy⟩
        rcases hB_uv x hxu (hcux ▸ hbxB) with ⟨hxv, hxvB, _⟩
        have h1 := (htrans y x v hyx hyv hxv (by rw [c.symm y x, c.symm y v]; exact hcxy.trans hcvy.symm)).trans ((c.symm y x).trans hcxy)
        rw [c.symm x v] at h1
        exact Finset.disjoint_left.mp hAB hcolA (h1 ▸ hxvB)
      · rcases c.mem_colorNeighbors.mp hyz_c with ⟨_, hczy⟩
        rcases hB_uz' x hxu (hcux ▸ hbxB) with ⟨hxz, hxzB, _⟩
        have h1 := (htrans y x z hyx hyz hxz (by rw [c.symm y x, c.symm y z]; exact hcxy.trans hczy.symm)).trans ((c.symm y x).trans hcxy)
        rw [c.symm x z] at h1
        exact Finset.disjoint_left.mp hAB hcolA (h1 ▸ hxzB)
    -- Also c(u, y) ≠ c0 (since u's ONLY c0-neighbors are v and z, and y ≠ v, y ≠ z!)
    have hy0 : c.color u y ≠ c0 := by
      intro heq
      have : y ∈ c.colorNeighbors u c0 := c.mem_colorNeighbors.mpr ⟨hyu, heq⟩
      rw [hN0_eq, mem_insert, mem_singleton] at this
      rcases this with rfl | rfl
      · exact hyv rfl
      · exact hyz rfl
    have hyB : c.color u y ∈ B := by
      have : c.color u y ∈ A ∪ B := by rw [hAB_all]; exact mem_erase.mpr ⟨hy0, mem_univ _⟩
      rcases mem_union.mp this with h | h
      · exact (hy_not_A h).elim
      · exact h
    exact mem_biUnion.mpr ⟨c.color u y, hyB, c.mem_colorNeighbors.mpr ⟨hyu, rfl⟩⟩
  -- Step 3: Count ordered distinct pairs (x, y) inside W_B!
  -- Total ordered distinct pairs in W_B is 6 * 5 = 30.
  -- Ordered pairs of colors in A inside W_B is 6 * (3 * 2) = 36 > 30, CONTRADICTION!
  let OrdWB := W_B.biUnion (fun x => (W_B.erase x).image (fun y => (x, y)))
  let A_pairs := W_B.biUnion (fun x => A.biUnion (fun col => (c.colorNeighbors x col).image (fun y => (x, y))))
  have hsub : A_pairs ⊆ OrdWB := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨x, hx, h1⟩
    rcases mem_biUnion.mp h1 with ⟨col, hcol, h2⟩
    rcases mem_image.mp h2 with ⟨y, hy, rfl⟩
    have hyWB : y ∈ W_B := hWB_closed x hx col hcol hy
    have hyx : y ≠ x := (c.mem_colorNeighbors.mp hy).1
    exact mem_biUnion.mpr ⟨x, hx, mem_image.mpr ⟨y, mem_erase.mpr ⟨hyx, hyWB⟩, rfl⟩⟩
  have hOrd_card : OrdWB.card = 30 := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ x ∈ W_B, ((W_B.erase x).image (fun y => (x, y))).card = 5 := by
        intro x hx
        rw [Finset.card_image_of_injective, Finset.card_erase_of_mem hx, hWB_card]
        intro a b heq; exact (Prod.mk.inj heq).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hWB_card, smul_eq_mul]
    · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hAp_card : A_pairs.card = 36 := by
    rw [Finset.card_biUnion]
    · have h1 : ∀ x ∈ W_B, (A.biUnion (fun col => (c.colorNeighbors x col).image (fun y => (x, y)))).card = 6 := by
        intro x _
        rw [Finset.card_biUnion]
        · have h2 : ∀ col ∈ A, ((c.colorNeighbors x col).image (fun y => (x, y))).card = 2 := by
            intro col _
            rw [Finset.card_image_of_injective, c.card_colorNeighbors]
            intro a b heq; exact (Prod.mk.inj heq).2
          rw [Finset.sum_congr rfl h2, Finset.sum_const, hAc, smul_eq_mul]
        · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          rcases mem_image.mp h1 with ⟨y1, hy1, rfl⟩
          rcases mem_image.mp h2 with ⟨y2, hy2, heq⟩
          have hy : y1 = y2 := (Prod.mk.inj heq).2.symm
          subst hy
          rw [c.mem_colorNeighbors] at hy1 hy2
          exact hne (hy1.2.symm.trans hy2.2)
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hWB_card, smul_eq_mul]
    · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p h1 h2
      rcases mem_biUnion.mp h1 with ⟨_, _, hi1⟩; rcases mem_image.mp hi1 with ⟨_, _, rfl⟩
      rcases mem_biUnion.mp h2 with ⟨_, _, hi2⟩; rcases mem_image.mp hi2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hle := Finset.card_le_card hsub
  omega

/-! ### Part 6:  = 7, t = 1$ ($, 6-Line Forced-Matching Proof!) -/

/-- **6-Line Elementary Proof of Rainbow {2,3}$ on $ ( = 7, t = 1$)**. -/
theorem hasRainbow_K23_m7_t1 (c : BalancedColoring 8 7 1) :
    HasRainbow c graphK23 := by
  by_contra hno
  rcases m7_equality_structure c (by decide) (by decide) hno with ⟨_, hsplit⟩
  have hdeg1 : ∀ u (col : Fin 7), ∃! v, v ≠ u ∧ c.color u v = col := by
    intro u col
    rcases Finset.card_eq_one.mp (c.card_colorNeighbors u col) with ⟨v, hv⟩
    refine ⟨v, c.mem_colorNeighbors.mp (by rw [hv]; simp), fun w hw => ?_⟩
    have : w ∈ c.colorNeighbors u col := c.mem_colorNeighbors.mpr hw
    rw [hv, mem_singleton] at this; exact this
  have hno_c4_alt : ∀ (p q w1 w2 : Fin 8), p ≠ q → w1 ≠ w2 →
      w1 ≠ p → w1 ≠ q → w2 ≠ p → w2 ≠ q →
      c.color p w1 = c.color q w2 → c.color q w1 = c.color p w2 → False := by
    intro p q w1 w2 hpq hw12 h1p h1q h2p h2q he1 he2
    rcases hsplit p q hpq with ⟨A, B, hAc, hBc, hAB, hA_pq, hB_pq, hA, hB⟩
    have hAB_all : A ∪ B = Finset.univ.erase (c.color p q) := Finset.eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
      (by rw [Finset.card_union_of_disjoint hAB, hAc, hBc, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin])
    have hcol_ne : c.color p w1 ≠ c.color p q := by
      intro h
      exact h1q ((hdeg1 p (c.color p q)).unique ⟨h1p, h⟩ ⟨hpq.symm, rfl⟩)
    have hmem : c.color p w1 ∈ A ∪ B := by rw [hAB_all]; exact mem_erase.mpr ⟨hcol_ne, mem_univ _⟩
    have hcontra_T : ∀ T : Finset (Fin 7), T.card = 3 → c.color p w1 ∈ T →
        (∀ w : Fin 8, w ≠ p → c.color p w ∈ T → w ≠ q ∧ c.color q w ∈ T ∧ c.color p w ≠ c.color q w) → False := by
      intro T hTc h1T hT
      rcases hT w1 h1p h1T with ⟨_, hq1T, h1ne⟩
      have hpair_card : ({c.color p w1, c.color q w1} : Finset (Fin 7)).card = 2 := by simp [h1ne]
      have hpair_sub : ({c.color p w1, c.color q w1} : Finset (Fin 7)) ⊆ T := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hrem_pos : 0 < (T \ {c.color p w1, c.color q w1}).card := by
        have := Finset.card_sdiff_add_card_eq_card hpair_sub; omega
      rcases Finset.card_pos.mp hrem_pos with ⟨c3, hc3⟩
      rcases mem_sdiff.mp hc3 with ⟨hc3T, hc3_not⟩
      simp only [mem_insert, mem_singleton, not_or] at hc3_not
      rcases (hdeg1 p c3).exists with ⟨w3, hw3p, hpw3⟩
      rcases hT w3 hw3p (hpw3 ▸ hc3T) with ⟨hw3q, hqw3T, h3ne⟩
      have hT_eq : ({c.color p w1, c.color q w1, c3} : Finset (Fin 7)) = T :=
        Finset.eq_of_subset_of_card_le
          (fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption)
          (by
            have : ({c.color p w1, c.color q w1, c3} : Finset (Fin 7)).card = 3 := by
              simp [h1ne, Ne.symm hc3_not.1, Ne.symm hc3_not.2]
            omega)
      rw [← hT_eq, mem_insert, mem_insert, mem_singleton] at hqw3T
      rcases hqw3T with h | h | h
      · have hw32 : w3 = w2 := (hdeg1 q (c.color p w1)).unique ⟨hw3q, h⟩ ⟨h2q, he1.symm⟩
        subst hw32
        exact hc3_not.2 (hpw3.symm.trans he2.symm)
      · have hw31 : w3 = w1 := (hdeg1 q (c.color q w1)).unique ⟨hw3q, h⟩ ⟨h1q, rfl⟩
        subst hw31
        exact hc3_not.1 hpw3.symm
      · exact h3ne (hpw3.trans h.symm)
    rcases mem_union.mp hmem with h1A | h1B
    · exact hcontra_T A hAc h1A hA
    · exact hcontra_T B hBc h1B hB
  -- Helper: if w1, w2 witness (c1, c2) and (c2, c3) on pair (p, q), then {c1, c2, c3} is a split triple for (p, q)!
  have hpair_triple : ∀ (p q w1 w2 : Fin 8) (c1 c2 c3 : Fin 7),
      p ≠ q → w1 ≠ p → w1 ≠ q → w2 ≠ p → w2 ≠ q →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      c.color p w1 = c1 → c.color q w1 = c2 →
      c.color p w2 = c2 → c.color q w2 = c3 →
      ∀ w : Fin 8, w ≠ p → c.color p w ∈ ({c1, c2, c3} : Finset (Fin 7)) →
        w ≠ q ∧ c.color q w ∈ ({c1, c2, c3} : Finset (Fin 7)) ∧ c.color p w ≠ c.color q w := by
    intro p q w1 w2 c1 c2 c3 hpq h1p h1q h2p h2q hc12 hc13 hc23 hp1 hq1 hp2 hq2
    rcases hsplit p q hpq with ⟨A', B', hA'c, hB'c, hA'B', hA'pq, hB'pq, hA', hB'⟩
    have hAB'_all : A' ∪ B' = Finset.univ.erase (c.color p q) := Finset.eq_of_subset_of_card_le
      (fun x hx => mem_erase.mpr ⟨by rcases mem_union.mp hx with h | h <;> intro heq <;> subst heq <;> contradiction, mem_univ _⟩)
      (by rw [Finset.card_union_of_disjoint hA'B', hA'c, hB'c, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin])
    have hc1_ne_pq : c1 ≠ c.color p q := fun h =>
      h1q ((hdeg1 p c1).unique ⟨h1p, hp1⟩ ⟨hpq.symm, h.symm⟩)
    have hc1_mem : c1 ∈ A' ∪ B' := by rw [hAB'_all]; exact mem_erase.mpr ⟨hc1_ne_pq, mem_univ _⟩
    have hofT : ∀ T : Finset (Fin 7), T.card = 3 → c1 ∈ T →
        (∀ w : Fin 8, w ≠ p → c.color p w ∈ T → w ≠ q ∧ c.color q w ∈ T ∧ c.color p w ≠ c.color q w) →
        ∀ w : Fin 8, w ≠ p → c.color p w ∈ ({c1, c2, c3} : Finset (Fin 7)) →
          w ≠ q ∧ c.color q w ∈ ({c1, c2, c3} : Finset (Fin 7)) ∧ c.color p w ≠ c.color q w := by
      intro T hTc hc1T hT
      have hc2T : c2 ∈ T := hq1 ▸ (hT w1 h1p (hp1 ▸ hc1T)).2.1
      have hc3T : c3 ∈ T := hq2 ▸ (hT w2 h2p (hp2 ▸ hc2T)).2.1
      have hTeq : ({c1, c2, c3} : Finset (Fin 7)) = T := Finset.eq_of_subset_of_card_le
        (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
        (by
          have : ({c1, c2, c3} : Finset (Fin 7)).card = 3 := by simp [hc12, hc13, hc23]
          omega)
      rw [hTeq]; exact hT
    rcases mem_union.mp hc1_mem with h1A' | h1B'
    · exact hofT A' hA'c h1A' hA'
    · exact hofT B' hB'c h1B' hB'
  -- Main 6-step argument from a 3-cycle (a1, a2, a3) on (u, v)
  have hcycle : ∀ (u v x1 x2 x3 : Fin 8) (a1 a2 a3 : Fin 7),
      u ≠ v → a1 ≠ a2 → a1 ≠ a3 → a2 ≠ a3 →
      x1 ≠ u → x1 ≠ v → x2 ≠ u → x2 ≠ v → x3 ≠ u → x3 ≠ v →
      x1 ≠ x2 → x1 ≠ x3 → x2 ≠ x3 →
      c.color u x1 = a1 → c.color v x1 = a2 →
      c.color u x2 = a2 → c.color v x2 = a3 →
      c.color u x3 = a3 → c.color v x3 = a1 → False := by
    intro u v x1 x2 x3 a1 a2 a3 huv ha12 ha13 ha23 h1u h1v h2u h2v h3u h3v h12 h13 h23 hu1 hv1 hu2 hv2 hu3 hv3
    -- Step 1: Pair (x1, x2) has split triple {a1, a2, a3} witnessed by u and v!
    have hsp12 := hpair_triple x1 x2 u v a1 a2 a3 h12 h1u.symm h2u.symm h1v.symm h2v.symm
      ha12 ha13 ha23 (by rw [c.symm]; exact hu1) (by rw [c.symm]; exact hu2)
      (by rw [c.symm]; exact hv1) (by rw [c.symm]; exact hv2)
    -- Step 2: Unique a3-neighbor y of x1 satisfies c(x2, y) = a1 and y ∉ {u, v, x1, x2, x3}!
    rcases (hdeg1 x1 a3).exists with ⟨y, hy1, h1y⟩
    rcases hsp12 y hy1 (by rw [h1y]; simp) with ⟨hy2, h2y_mem, h12y_ne⟩
    have h2y_ne3 : c.color x2 y ≠ a3 := by rw [← h1y]; exact h12y_ne.symm
    have h2y_ne2 : c.color x2 y ≠ a2 := by
      intro heq
      have hyu : y = u := (hdeg1 x2 a2).unique ⟨hy2, heq⟩ ⟨h2u.symm, by rw [c.symm]; exact hu2⟩
      subst hyu; rw [c.symm x1 y, hu1] at h1y; exact ha13 h1y
    have h2y : c.color x2 y = a1 := by
      simp only [mem_insert, mem_singleton] at h2y_mem
      rcases h2y_mem with h | h | h
      · exact h
      · exact (h2y_ne2 h).elim
      · exact (h2y_ne3 h).elim
    have hyu : y ≠ u := fun h => ha13 ((hu1.symm.trans (c.symm u x1)).trans (h ▸ h1y))
    have hyv : y ≠ v := fun h => ha23 ((hv1.symm.trans (c.symm v x1)).trans (h ▸ h1y))
    have hy3 : y ≠ x3 := by
      intro h; subst h
      exact h1u ((hdeg1 y a3).unique ⟨hy1.symm, by rw [c.symm]; exact h1y⟩ ⟨h3u.symm, by rw [c.symm]; exact hu3⟩)
    -- Step 3: Pair (x2, x3) has split triple {a2, a3, a1} witnessed by u and v, forcing c(x3, y) = a2!
    have hsp23 := hpair_triple x2 x3 u v a2 a3 a1 h23 h2u.symm h3u.symm h2v.symm h3v.symm
      ha23 ha12.symm ha13.symm (by rw [c.symm]; exact hu2) (by rw [c.symm]; exact hu3)
      (by rw [c.symm]; exact hv2) (by rw [c.symm]; exact hv3)
    rcases hsp23 y hy2 (by rw [h2y]; simp) with ⟨_, h3y_mem, h23y_ne⟩
    have h3y_ne1 : c.color x3 y ≠ a1 := by rw [← h2y]; exact h23y_ne.symm
    have h3y_ne3 : c.color x3 y ≠ a3 := by
      intro heq
      exact hyu ((hdeg1 x3 a3).unique ⟨hy3, heq⟩ ⟨h3u.symm, by rw [c.symm]; exact hu3⟩)
    have h3y : c.color x3 y = a2 := by
      simp only [mem_insert, mem_singleton] at h3y_mem
      rcases h3y_mem with h | h | h
      · exact h
      · exact (h3y_ne3 h).elim
      · exact (h3y_ne1 h).elim
    -- Step 4: S6 = {u, v, y, x1, x2, x3} has card 6; its complement R has card 2!
    let S6 : Finset (Fin 8) := {u, v, y, x1, x2, x3}
    have hS6_card : S6.card = 6 := by
      have hnd : [u, v, y, x1, x2, x3].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨huv, hyu.symm, h1u.symm, h2u.symm, h3u.symm⟩,
               ⟨hyv.symm, h1v.symm, h2v.symm, h3v.symm⟩,
               ⟨hy1, hy2, hy3⟩, ⟨h12, h13⟩, h23⟩
      have hto : S6 = [u, v, y, x1, x2, x3].toFinset := by ext w; simp [S6]
      rw [hto, List.toFinset_card_of_nodup hnd]; rfl
    let R : Finset (Fin 8) := Finset.univ \ S6
    have hR_card : R.card = 2 := by
      have hsum : R.card + S6.card = (Finset.univ : Finset (Fin 8)).card :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S6)
      rw [Finset.card_univ, Fintype.card_fin, hS6_card] at hsum; omega
    rcases Finset.card_pos.mp (by omega : 0 < R.card) with ⟨z1, hz1R⟩
    have hz1S : z1 ∉ S6 := (mem_sdiff.mp hz1R).2
    -- Both z1's a1-neighbor z2 and a2-neighbor z2' must lie in R.erase z1 (card 1)!
    rcases (hdeg1 z1 a1).exists with ⟨z2, hz21, hc12z⟩
    have hz2_nS : z2 ∉ S6 := by
      intro hmem
      simp only [S6, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨h1u, hu1⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨h3v, hv3⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨hy2.symm, by rw [c.symm]; exact h2y⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨h1u.symm, by rw [c.symm]; exact hu1⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨hy2, h2y⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2 a1).unique ⟨hz21.symm, by rw [c.symm]; exact hc12z⟩ ⟨h3v.symm, by rw [c.symm]; exact hv3⟩; subst this; simp [S6])
    rcases (hdeg1 z1 a2).exists with ⟨z2', hz2'1, hc22z⟩
    have hz2'_nS : z2' ∉ S6 := by
      intro hmem
      simp only [S6, mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨h2u, hu2⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨h1v, hv1⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨hy3.symm, by rw [c.symm]; exact h3y⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨h1v.symm, by rw [c.symm]; exact hv1⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨h2u.symm, by rw [c.symm]; exact hu2⟩; subst this; simp [S6])
      · exact hz1S (by have := (hdeg1 z2' a2).unique ⟨hz2'1.symm, by rw [c.symm]; exact hc22z⟩ ⟨hy3, h3y⟩; subst this; simp [S6])
    have hRe_card : (R.erase z1).card = 1 := by rw [Finset.card_erase_of_mem hz1R, hR_card]
    rcases Finset.card_eq_one.mp hRe_card with ⟨w, hw_eq⟩
    have hz2_eq : z2 = w := by
      have : z2 ∈ R.erase z1 := mem_erase.mpr ⟨hz21, mem_sdiff.mpr ⟨mem_univ _, hz2_nS⟩⟩
      rw [hw_eq, mem_singleton] at this; exact this
    have hz2'_eq : z2' = w := by
      have : z2' ∈ R.erase z1 := mem_erase.mpr ⟨hz2'1, mem_sdiff.mpr ⟨mem_univ _, hz2'_nS⟩⟩
      rw [hw_eq, mem_singleton] at this; exact this
    exact ha12 (hc12z.symm.trans (by rw [hz2_eq, ← hz2'_eq]; exact hc22z))
  -- Instantiate on u = 0, v = 1 and split A = {a1, a2, a3}
  let u : Fin 8 := ⟨0, by decide⟩
  let v : Fin 8 := ⟨1, by decide⟩
  have huv : u ≠ v := by decide
  rcases hsplit u v huv with ⟨A, _, hAc, _, _, _, _, hA, _⟩
  rcases Finset.card_eq_three.mp hAc with ⟨a1, a2, a3, ha12, ha13, ha23, hA_eq⟩
  have ha1A : a1 ∈ A := by rw [hA_eq]; simp
  have ha2A : a2 ∈ A := by rw [hA_eq]; simp
  have ha3A : a3 ∈ A := by rw [hA_eq]; simp
  rcases (hdeg1 u a1).exists with ⟨x1, h1u, hu1⟩
  rcases (hdeg1 u a2).exists with ⟨x2, h2u, hu2⟩
  rcases (hdeg1 u a3).exists with ⟨x3, h3u, hu3⟩
  rcases hA x1 h1u (hu1 ▸ ha1A) with ⟨h1v, hv1A, h1ne⟩
  rcases hA x2 h2u (hu2 ▸ ha2A) with ⟨h2v, hv2A, h2ne⟩
  rcases hA x3 h3u (hu3 ▸ ha3A) with ⟨h3v, hv3A, h3ne⟩
  have h12 : x1 ≠ x2 := fun h => ha12 (hu1.symm.trans (h ▸ hu2))
  have h13 : x1 ≠ x3 := fun h => ha13 (hu1.symm.trans (h ▸ hu3))
  have h23 : x2 ≠ x3 := fun h => ha23 (hu2.symm.trans (h ▸ hu3))
  have hv12 : c.color v x1 ≠ c.color v x2 := fun h => h12 ((hdeg1 v (c.color v x1)).unique ⟨h1v, rfl⟩ ⟨h2v, h.symm⟩)
  have hv13 : c.color v x1 ≠ c.color v x3 := fun h => h13 ((hdeg1 v (c.color v x1)).unique ⟨h1v, rfl⟩ ⟨h3v, h.symm⟩)
  have hv23 : c.color v x2 ≠ c.color v x3 := fun h => h23 ((hdeg1 v (c.color v x2)).unique ⟨h2v, rfl⟩ ⟨h3v, h.symm⟩)
  rw [hA_eq, mem_insert, mem_insert, mem_singleton] at hv1A hv2A hv3A
  rcases hv1A with hv1_1 | hv1_2 | hv1_3
  · exact h1ne (hu1.trans hv1_1.symm)
  · -- c(v, x1) = a2 forces c(v, x2) = a3 and c(v, x3) = a1
    have hv2_3 : c.color v x2 = a3 := by
      rcases hv2A with h | h | h
      · exact (hno_c4_alt u v x1 x2 huv h12 h1u h1v h2u h2v (hu1.trans h.symm) (hv1_2.trans hu2.symm)).elim
      · exact (h2ne (hu2.trans h.symm)).elim
      · exact h
    have hv3_1 : c.color v x3 = a1 := by
      rcases hv3A with h | h | h
      · exact h
      · exact (hv13 (hv1_2.trans h.symm)).elim
      · exact (h3ne (hu3.trans h.symm)).elim
    exact hcycle u v x1 x2 x3 a1 a2 a3 huv ha12 ha13 ha23 h1u h1v h2u h2v h3u h3v h12 h13 h23 hu1 hv1_2 hu2 hv2_3 hu3 hv3_1
  · -- c(v, x1) = a3 forces c(v, x3) = a2 and c(v, x2) = a1
    have hv3_2 : c.color v x3 = a2 := by
      rcases hv3A with h | h | h
      · exact (hno_c4_alt u v x1 x3 huv h13 h1u h1v h3u h3v (hu1.trans h.symm) (hv1_3.trans hu3.symm)).elim
      · exact h
      · exact (h3ne (hu3.trans h.symm)).elim
    have hv2_1 : c.color v x2 = a1 := by
      rcases hv2A with h | h | h
      · exact h
      · exact (h2ne (hu2.trans h.symm)).elim
      · exact (hv12 (hv1_3.trans h.symm)).elim
    exact hcycle u v x1 x3 x2 a1 a3 a2 huv ha13 ha12 ha23.symm h1u h1v h3u h3v h2u h2v h13 h12 h23.symm hu1 hv1_3 hu3 hv3_2 hu2 hv2_1

/-! ### Part 7: Unified Master Theorem — Rainbow $K_{2,3}$ for ALL $m \ge 7, t \ge 1$ (ZERO EXCEPTIONS!) -/

/-- **Complete Uniform $K_{2,3}$ Theorem ($m \ge 7, t \ge 1$, ZERO EXCEPTIONS)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 7$ and $t \ge 1$ contains a rainbow $K_{2,3}$. -/
theorem hasRainbow_K23_ge7 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 7 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK23 := by
  by_cases hm8 : 8 ≤ m
  · exact hasRainbow_K23_ge8 c hn hm8 ht
  · have hm7 : m = 7 := by omega
    subst hm7
    by_cases ht3 : 3 ≤ t
    · exact hasRainbow_K23_m7_ge3 c hn ht3
    · by_cases ht2 : t = 2
      · subst ht2
        have hn15 : n = 15 := by omega
        subst hn15
        exact hasRainbow_K23_m7_t2 c
      · have ht1 : t = 1 := by omega
        subst ht1
        have hn8 : n = 8 := by omega
        subst hn8
        exact hasRainbow_K23_m7_t1 c

end Erdos811
