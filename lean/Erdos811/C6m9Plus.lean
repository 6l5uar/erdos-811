import Erdos811.Core
import Erdos811.TwoK3Bowtie
import Erdos811.CkUniform

namespace Erdos811

open Finset

/-!
# Rainbow $C_6$ for ALL $m \ge 9$ (`C6m9Plus.lean`)

Formalizes purely in Lean 4.33.1 (0 `sorry`, 0 `native_decide`, 0 custom axioms):
- `walk3Set c u v T`: ordered simple rainbow 3-paths from `u` to `v` using color set `T`.
- `walk3_overlap_le_4t`: if `¬ HasRainbow c graphC6` and `T₁, T₂` are disjoint, then
  `(walk3Set c u v T₁).Nonempty → (walk3Set c u v T₂).card ≤ 4 * t`.
- Case `τ(Heavy) ≤ 2` and Case `τ(Heavy) = 3` (via `erdos_lovasz_tau3_card_le_7`).
- `hasRainbow_C6_ge9`: holds for ALL `m ≥ 9` and `t ≥ t0_C6_ge9 m`
  (`m=9 ↦ 42`, `10 ↦ 26`, `11 ↦ 22`, `12 ↦ 21`, `13..17 ↦ 20`, `m ≥ 18 ↦ m + 3`).
-/

/-- Explicit pure-kernel threshold `t0_C6_ge9 m` for rainbow $C_6$ across ALL $m \ge 9$. -/
def t0_C6_ge9 (m : ℕ) : ℕ :=
  if m = 9 then 42
  else if m = 10 then 26
  else if m = 11 then 22
  else if m = 12 then 21
  else if m ≤ 17 then 20
  else m + 3

/-- Ordered simple rainbow 3-walks `(x₁, x₂)` from `u` to `v` using exact color set `T`. -/
def walk3Set {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) (T : Finset (Fin m)) :
    Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p =>
    p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ p.1 ≠ v ∧ p.2 ≠ u ∧
    let a := c.color u p.1
    let b := c.color p.1 p.2
    let d := c.color p.2 v
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ ({a, b, d} : Finset (Fin m)) = T)

/-- Stitch two vertex-disjoint 3-paths in disjoint color sets into a rainbow `C_6`. -/
lemma hasRainbow_C6_of_disjoint_walk3 {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) {T₁ T₂ : Finset (Fin m)} (hdisj : Disjoint T₁ T₂)
    {p₁ p₂ : Fin n × Fin n} (hp₁ : p₁ ∈ walk3Set c u v T₁) (hp₂ : p₂ ∈ walk3Set c u v T₂)
    (hx_disj : p₁.1 ≠ p₂.1 ∧ p₁.1 ≠ p₂.2 ∧ p₁.2 ≠ p₂.1 ∧ p₁.2 ≠ p₂.2) :
    HasRainbow c graphC6 := by
  rw [← hasRainbow_graphCycle6_iff]
  rcases (Finset.mem_filter.mp hp₁).2 with ⟨h1u, h12, h2v, h1v, h2u, ha1, ha2, hb2, hT1⟩
  rcases (Finset.mem_filter.mp hp₂).2 with ⟨k1u, k12, k2v, k1v, k2u, ka1, ka2, kb2, hT2⟩
  let q : Fin 4 → Fin n := fun i =>
    if i.val = 0 then u else if i.val = 1 then p₁.1 else if i.val = 2 then p₁.2 else v
  have hq_inj : Function.Injective q := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [q] at hij ⊢
    all_goals first | rfl | exact (huv hij).elim | exact (h1u hij.symm).elim |
      exact (h2u hij.symm).elim | exact (h1v hij).elim | exact (h2v hij).elim |
      exact (h12 hij.symm).elim | exact (h12 hij).elim | exact (huv hij.symm).elim |
      exact (h1u hij).elim | exact (h2u hij).elim | exact (h1v hij.symm).elim |
      exact (h2v hij.symm).elim
  have hq_col : ∀ i j : Fin 3,
      c.color (q i.castSucc) (q i.succ) = c.color (q j.castSucc) (q j.succ) → i = j := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [q] at hij ⊢
    all_goals first | rfl | exact (ha1 hij).elim | exact (ha2 hij).elim | exact (hb2 hij).elim |
      exact (ha1 hij.symm).elim | exact (ha2 hij.symm).elim | exact (hb2 hij.symm).elim
  have hq_mem : ∀ i : Fin 3, c.color (q i.castSucc) (q i.succ) ∈ T₁ := by
    intro i; fin_cases i <;> dsimp [q] <;> rw [← hT1] <;> simp
  have hc_not : ∀ col, col ∈ T₂ → col ∉ T₁ := fun col hc h1 =>
    Finset.disjoint_left.mp hdisj h1 hc
  have hq0 : q 0 = u := rfl
  have hq3 : q (Fin.last 3) = v := rfl
  apply hasRainbow_graphCycle_of_disjoint_paths c (r := 3) (le_refl 3) T₁ q hq_inj hq_col hq_mem k12
  · rw [hq0]; exact hc_not _ (by rw [← hT2]; simp)
  · exact hc_not _ (by rw [← hT2]; simp)
  · rw [hq3]; exact hc_not _ (by rw [← hT2]; simp)
  · rw [hq0]; exact ka1
  · rw [hq0, hq3]; exact ka2
  · rw [hq3]; exact kb2
  · intro j; fin_cases j <;> simp only [q]
    · exact k1u.symm
    · exact hx_disj.1
    · exact hx_disj.2.2.1
    · exact k1v.symm
  · intro j; fin_cases j <;> simp only [q]
    · exact k2u.symm
    · exact hx_disj.2.1
    · exact hx_disj.2.2.2
    · exact k2v.symm

/-- Overlap bound `P_4^ord(u, v; T₂) ≤ 4 * t` whenever `T₁, T₂` are disjoint and `walk3Set c u v T₁` is nonempty. -/
lemma walk3_overlap_le_4t {n m t : ℕ} (c : BalancedColoring n m t)
    (hno : ¬ HasRainbow c graphC6) {u v : Fin n} (huv : u ≠ v)
    {T₁ T₂ : Finset (Fin m)} (hT2 : T₂.card = 3) (hdisj : Disjoint T₁ T₂)
    (hne : (walk3Set c u v T₁).Nonempty) :
    (walk3Set c u v T₂).card ≤ 4 * t := by
  rcases hne with ⟨⟨x₁, x₂⟩, hx⟩
  have hx' := (Finset.mem_filter.mp hx).2
  let c1 := c.color x₁ v
  let c2 := c.color u x₂
  let CaseA : Finset (Fin n × Fin n) :=
    if c1 ∈ T₂ then (T₂.erase c1).biUnion (fun a => (c.colorNeighbors u a).image (fun y₁ => (y₁, x₁)))
    else ∅
  let CaseB : Finset (Fin n × Fin n) :=
    if c2 ∈ T₂ then (T₂.erase c2).biUnion (fun d => (c.colorNeighbors v d).image (fun y₂ => (x₂, y₂)))
    else ∅
  have hsub : walk3Set c u v T₂ ⊆ CaseA ∪ CaseB := by
    intro ⟨y₁, y₂⟩ hy
    have hy' := (Finset.mem_filter.mp hy).2
    have hhit : x₁ = y₁ ∨ x₁ = y₂ ∨ x₂ = y₁ ∨ x₂ = y₂ := by
      by_contra hnone
      push Not at hnone
      exact hno (hasRainbow_C6_of_disjoint_walk3 c huv hdisj hx hy hnone)
    rcases hhit with h | h | h | h
    · exfalso
      have hc1 : c.color u x₁ ∈ T₁ := by rw [← hx'.2.2.2.2.2.2.2.2]; simp
      have hc2 : c.color u y₁ ∈ T₂ := by rw [← hy'.2.2.2.2.2.2.2.2]; simp
      rw [← h] at hc2
      exact Finset.disjoint_left.mp hdisj hc1 hc2
    · refine Finset.mem_union_left _ ?_
      subst h
      have hc1T2 : c1 ∈ T₂ := by
        dsimp [c1]
        rw [← hy'.2.2.2.2.2.2.2.2]
        simp
      have haT2 : c.color u y₁ ∈ T₂ := by rw [← hy'.2.2.2.2.2.2.2.2]; simp
      have hne_c1 : c.color u y₁ ≠ c1 := hy'.2.2.2.2.2.2.1
      simp only [CaseA, hc1T2, ↓reduceIte]
      exact Finset.mem_biUnion.mpr ⟨c.color u y₁, Finset.mem_erase.mpr ⟨hne_c1, haT2⟩,
        Finset.mem_image.mpr ⟨y₁, c.mem_colorNeighbors.mpr ⟨hy'.1, rfl⟩, rfl⟩⟩
    · refine Finset.mem_union_right _ ?_
      subst h
      have hc2T2 : c2 ∈ T₂ := by
        dsimp [c2]
        rw [← hy'.2.2.2.2.2.2.2.2]
        simp
      have hdT2 : c.color y₂ v ∈ T₂ := by rw [← hy'.2.2.2.2.2.2.2.2]; simp
      have hne_c2 : c.color y₂ v ≠ c2 := hy'.2.2.2.2.2.2.1.symm
      simp only [CaseB, hc2T2, ↓reduceIte]
      exact Finset.mem_biUnion.mpr ⟨c.color y₂ v, Finset.mem_erase.mpr ⟨hne_c2, hdT2⟩,
        Finset.mem_image.mpr ⟨y₂, c.mem_colorNeighbors.mpr ⟨hy'.2.2.1, c.symm v y₂⟩, rfl⟩⟩
    · exfalso
      have hc1 : c.color x₂ v ∈ T₁ := by rw [← hx'.2.2.2.2.2.2.2.2]; simp
      have hc2 : c.color y₂ v ∈ T₂ := by rw [← hy'.2.2.2.2.2.2.2.2]; simp
      rw [← h] at hc2
      exact Finset.disjoint_left.mp hdisj hc1 hc2
  have hcA : CaseA.card ≤ 2 * t := by
    by_cases hc1 : c1 ∈ T₂
    · simp only [CaseA, hc1, ↓reduceIte]
      calc _ ≤ ∑ a ∈ T₂.erase c1, ((c.colorNeighbors u a).image (fun y₁ => (y₁, x₁))).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ T₂.erase c1, t := Finset.sum_le_sum (fun a _ =>
            (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
        _ = (T₂.erase c1).card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * t := by rw [Finset.card_erase_of_mem hc1, hT2]
    · simp [CaseA, hc1]
  have hcB : CaseB.card ≤ 2 * t := by
    by_cases hc2 : c2 ∈ T₂
    · simp only [CaseB, hc2, ↓reduceIte]
      calc _ ≤ ∑ d ∈ T₂.erase c2, ((c.colorNeighbors v d).image (fun y₂ => (x₂, y₂))).card := Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ T₂.erase c2, t := Finset.sum_le_sum (fun d _ =>
            (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
        _ = (T₂.erase c2).card * t := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * t := by rw [Finset.card_erase_of_mem hc2, hT2]
    · simp [CaseB, hc2]
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

/-- Identity `6 * Nat.choose k 3 = k * (k - 1) * (k - 2)` for `ℕ`. -/
lemma six_mul_choose_three (k : ℕ) : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose k 3
  have h3 : Nat.descFactorial k 3 = k * (k - 1) * (k - 2) := by
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.sub_zero]
    ring
  have hf3 : Nat.factorial 3 = 6 := by decide
  rw [h3, hf3] at h
  omega

/-- Pure algebraic contradiction for Case `τ ≤ 2` when `m ≥ 9` and `t ≥ t0_C6_ge9 m`. -/
lemma c6_tau2_arith {m t : ℕ} (hm : 9 ≤ m) (ht : t0_C6_ge9 m ≤ t)
    (hle : ((m - 2) * t - 1) ^ 2 ≤ Nat.choose (m - 2) 3 * (4 * t) + (m - 2) * t + 5 * (m - 2) * t ^ 2) :
    False := by
  have hcho := six_mul_choose_three (m - 2)
  have ht20 : 20 ≤ t := by
    unfold t0_C6_ge9 at ht
    split_ifs at ht <;> omega
  have h6 : 6 * ((m - 2) * t - 1) ^ 2 ≤
      (m - 2) * (m - 3) * (m - 4) * (4 * t) + 6 * (m - 2) * t + 30 * (m - 2) * t ^ 2 := by
    have hsub1 : m - 2 - 1 = m - 3 := by omega
    have hsub2 : m - 2 - 2 = m - 4 := by omega
    rw [hsub1, hsub2] at hcho
    calc 6 * ((m - 2) * t - 1) ^ 2
        ≤ 6 * (Nat.choose (m - 2) 3 * (4 * t) + (m - 2) * t + 5 * (m - 2) * t ^ 2) :=
          Nat.mul_le_mul_left 6 hle
      _ = 6 * Nat.choose (m - 2) 3 * (4 * t) + 6 * (m - 2) * t + 30 * (m - 2) * t ^ 2 := by ring
      _ = (m - 2) * (m - 3) * (m - 4) * (4 * t) + 6 * (m - 2) * t + 30 * (m - 2) * t ^ 2 := by rw [hcho]
  have hmt1 : 1 ≤ (m - 2) * t := Nat.mul_pos (by omega) (by omega)
  have hz : (6 : ℤ) * (((m : ℤ) - 2) * t - 1) ^ 2 ≤
      ((m : ℤ) - 2) * (m - 3) * (m - 4) * (4 * t) + 6 * (m - 2) * t + 30 * (m - 2) * (t : ℤ) ^ 2 := by
    zify [show 2 ≤ m by omega, show 3 ≤ m by omega, show 4 ≤ m by omega, hmt1] at h6
    exact h6
  by_cases hm17 : m ≤ 17
  · have ht20z : (20 : ℤ) ≤ t := by omega
    rcases (show m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (norm_num at hz; nlinarith only [hz, ht20z])
  · have ht_lin : m + 3 ≤ t := by
      unfold t0_C6_ge9 at ht
      have h1 : m ≠ 9 := by omega
      have h2 : m ≠ 10 := by omega
      have h3 : m ≠ 11 := by omega
      have h4 : m ≠ 12 := by omega
      simp [h1, h2, h3, h4, hm17] at ht
      exact ht
    have hm18 : 18 ≤ m := by omega
    have hdiff : (4 : ℤ) * (m - 3) * (m - 4) + 18 < 6 * (m - 7) * t := by
      have hm7_pos : (0 : ℤ) ≤ 6 * ((m : ℤ) - 7) := by omega
      have hsub_t : (6 : ℤ) * (m - 7) * (m + 3) ≤ 6 * (m - 7) * t :=
        mul_le_mul_of_nonneg_left (by omega) hm7_pos
      have hpoly : (6 : ℤ) * (m - 7) * (m + 3) - (4 * (m - 3) * (m - 4) + 18) =
          2 * ((m : ℤ) - 18) * ((m : ℤ) + 20) + 528 := by ring
      have hpos : (0 : ℤ) < 2 * ((m : ℤ) - 18) * ((m : ℤ) + 20) + 528 := by nlinarith only [hm18]
      linarith only [hsub_t, hpoly, hpos]
    have hm2_pos : (0 : ℤ) < m - 2 := by omega
    have ht_pos : (0 : ℤ) < t := by omega
    have hmul : (0 : ℤ) < (6 * ((m : ℤ) - 7) * t - (4 * (m - 3) * (m - 4) + 18)) * ((m - 2) * t) + 6 := by
      have hm := mul_pos (mul_pos (sub_pos.mpr hdiff) (mul_pos hm2_pos ht_pos)) (by norm_num : (0 : ℤ) < 1)
      linarith only [hm]
    have hid : (6 : ℤ) * (((m : ℤ) - 2) * t - 1) ^ 2 -
        (((m : ℤ) - 2) * (m - 3) * (m - 4) * (4 * t) + 6 * (m - 2) * t + 30 * (m - 2) * (t : ℤ) ^ 2) =
        (6 * ((m : ℤ) - 7) * t - (4 * (m - 3) * (m - 4) + 18)) * ((m - 2) * t) + 6 := by ring
    linarith only [hz, hmul, hid]

/-- Pure algebraic contradiction for Case `τ = 3` when `m ≥ 9` and `t ≥ t0_C6_ge9 m`. -/
lemma c6_tau3_arith {m t : ℕ} (hm : 9 ≤ m) (ht : t0_C6_ge9 m ≤ t)
    (h35 : 35 ≤ Nat.choose m 3)
    (hle : ((m - 7) * t - 1) * (m * t - 1) ≤
      (Nat.choose m 3 - 35) * (4 * t) + (m - 7) * t + 2 * (m - 7) * t ^ 2 + m * t ^ 2) :
    False := by
  have hcho := six_mul_choose_three m
  have ht20 : 20 ≤ t := by
    unfold t0_C6_ge9 at ht
    split_ifs at ht <;> omega
  have h6 : 6 * (((m - 7) * t - 1) * (m * t - 1)) ≤
      (m * (m - 1) * (m - 2) - 210) * (4 * t) + 6 * (m - 7) * t + 12 * (m - 7) * t ^ 2 + 6 * m * t ^ 2 := by
    calc 6 * (((m - 7) * t - 1) * (m * t - 1))
        ≤ 6 * ((Nat.choose m 3 - 35) * (4 * t) + (m - 7) * t + 2 * (m - 7) * t ^ 2 + m * t ^ 2) :=
          Nat.mul_le_mul_left 6 hle
      _ = (6 * Nat.choose m 3 - 210) * (4 * t) + 6 * (m - 7) * t + 12 * (m - 7) * t ^ 2 + 6 * m * t ^ 2 := by
          zify [h35, show 210 ≤ 6 * Nat.choose m 3 by omega]; ring
      _ = (m * (m - 1) * (m - 2) - 210) * (4 * t) + 6 * (m - 7) * t + 12 * (m - 7) * t ^ 2 + 6 * m * t ^ 2 := by
          rw [hcho]
  have h210 : 210 ≤ m * (m - 1) * (m - 2) := by
    calc 210 = 6 * 35 := by decide
      _ ≤ 6 * Nat.choose m 3 := Nat.mul_le_mul_left 6 h35
      _ = m * (m - 1) * (m - 2) := hcho
  have hm7t1 : 1 ≤ (m - 7) * t := Nat.mul_pos (by omega) (by omega)
  have hmt1 : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
  have hz : (6 : ℤ) * ((((m : ℤ) - 7) * t - 1) * (m * t - 1)) ≤
      ((m : ℤ) * (m - 1) * (m - 2) - 210) * (4 * t) + 6 * (m - 7) * t +
        12 * (m - 7) * (t : ℤ) ^ 2 + 6 * m * (t : ℤ) ^ 2 := by
    zify [show 7 ≤ m by omega, show 1 ≤ m by omega, show 2 ≤ m by omega, h210, hm7t1, hmt1] at h6
    exact h6
  by_cases hm17 : m ≤ 17
  · have ht20z : (20 : ℤ) ≤ t := by omega
    rcases (show m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ m = 15 ∨ m = 16 ∨ m = 17 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ht42z : (42 : ℤ) ≤ t := by simp [t0_C6_ge9] at ht; omega
      norm_num at hz; nlinarith only [hz, ht42z]
    · have ht26z : (26 : ℤ) ≤ t := by simp [t0_C6_ge9] at ht; omega
      norm_num at hz; nlinarith only [hz, ht26z]
    · have ht22z : (22 : ℤ) ≤ t := by simp [t0_C6_ge9] at ht; omega
      norm_num at hz; nlinarith only [hz, ht22z]
    · have ht21z : (21 : ℤ) ≤ t := by simp [t0_C6_ge9] at ht; omega
      norm_num at hz; nlinarith only [hz, ht21z]
    · norm_num at hz; nlinarith only [hz, ht20z]
    · norm_num at hz; nlinarith only [hz, ht20z]
    · norm_num at hz; nlinarith only [hz, ht20z]
    · norm_num at hz; nlinarith only [hz, ht20z]
    · norm_num at hz; nlinarith only [hz, ht20z]
  · have ht_lin : m + 3 ≤ t := by
      unfold t0_C6_ge9 at ht
      have h1 : m ≠ 9 := by omega
      have h2 : m ≠ 10 := by omega
      have h3 : m ≠ 11 := by omega
      have h4 : m ≠ 12 := by omega
      simp [h1, h2, h3, h4, hm17] at ht
      exact ht
    have hm18 : 18 ≤ m := by omega
    have hcoeff_pos : (0 : ℤ) ≤ 6 * ((m : ℤ) ^ 2 - 10 * m + 14) := by nlinarith only [hm18]
    have hlin_t : (6 : ℤ) * ((m : ℤ) ^ 2 - 10 * m + 14) * (m + 3) ≤
        6 * ((m : ℤ) ^ 2 - 10 * m + 14) * t :=
      mul_le_mul_of_nonneg_left (by omega) hcoeff_pos
    have hquad : (0 : ℤ) < 2 * (m : ℤ) ^ 2 + 6 * m - 14 := by nlinarith only [hm18]
    have hfac : (6 : ℤ) * ((m : ℤ) ^ 2 - 10 * m + 14) * (m + 3) -
        (4 * ((m : ℤ) * (m - 1) * (m - 2) - 210) + 18 * m - 84) =
        (2 * (m : ℤ) ^ 2 + 6 * m - 14) * (m - 18) + 924 := by ring
    have hm18z : (0 : ℤ) ≤ (m : ℤ) - 18 := by omega
    have hcubic : 4 * ((m : ℤ) * (m - 1) * (m - 2) - 210) + 18 * m - 84 <
        6 * ((m : ℤ) ^ 2 - 10 * m + 14) * t := by
      have hp : (0 : ℤ) < (2 * (m : ℤ) ^ 2 + 6 * m - 14) * (m - 18) + 924 :=
        by have hnm := mul_nonneg hquad.le hm18z; linarith only [hnm]
      linarith only [hlin_t, hfac, hp]
    have ht_pos : (0 : ℤ) < t := by omega
    have hstep : (0 : ℤ) < (6 * ((m : ℤ) ^ 2 - 10 * m + 14) * t -
        (4 * ((m : ℤ) * (m - 1) * (m - 2) - 210) + 18 * m - 84)) * t + 6 := by
      have hm := mul_pos (sub_pos.mpr hcubic) ht_pos
      linarith only [hm]
    have hid : (6 : ℤ) * ((((m : ℤ) - 7) * t - 1) * (m * t - 1)) -
        (((m : ℤ) * (m - 1) * (m - 2) - 210) * (4 * t) + 6 * (m - 7) * t +
          12 * (m - 7) * (t : ℤ) ^ 2 + 6 * m * (t : ℤ) ^ 2) =
        (6 * ((m : ℤ) ^ 2 - 10 * m + 14) * t -
          (4 * ((m : ℤ) * (m - 1) * (m - 2) - 210) + 18 * m - 84)) * t + 6 := by ring
    linarith only [hz, hstep, hid]

/-- **Rainbow $C_6$ for ALL $m \ge 9$ (`hasRainbow_C6_ge9`)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 9$ and $t \ge \mathrm{t0\_C6\_ge9}(m)$
contains a rainbow copy of $C_6$. -/
theorem hasRainbow_C6_ge9 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 9 ≤ m) (ht : t0_C6_ge9 m ≤ t) :
    HasRainbow c graphC6 := by
  by_contra hno
  have ht20 : 20 ≤ t := by
    unfold t0_C6_ge9 at ht
    split_ifs at ht <;> omega
  have hmt_pos : 1 ≤ m * t := Nat.mul_pos (by omega) (by omega)
  have hn_ge2 : 2 ≤ n := by omega
  let u₀ : Fin n := ⟨0, by omega⟩
  let v₀ : Fin n := ⟨1, by omega⟩
  have huv : u₀ ≠ v₀ := by intro h; exact absurd (congrArg Fin.val h) (by simp [u₀, v₀])
  let Heavy := (Finset.powersetCard 3 (Finset.univ : Finset (Fin m))).filter
    (fun T => 4 * t < (walk3Set c u₀ v₀ T).card)
  have hH3 : ∀ T ∈ Heavy, T.card = 3 := fun T hT =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
  have hHint : ∀ T₁ ∈ Heavy, ∀ T₂ ∈ Heavy, (T₁ ∩ T₂).Nonempty := by
    intro T₁ hT1 T₂ hT2
    by_contra hdisj_ne
    have hdisj : Disjoint T₁ T₂ := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hdisj_ne)
    have hne1 : (walk3Set c u₀ v₀ T₁).Nonempty := by
      rw [← Finset.card_pos]
      have := (Finset.mem_filter.mp hT1).2
      omega
    have hov := walk3_overlap_le_4t c hno huv (hH3 T₂ hT2) hdisj hne1
    have := (Finset.mem_filter.mp hT2).2
    omega
  by_cases htau2 : ∃ c₀ c₁ : Fin m, ∀ T ∈ Heavy, c₀ ∈ T ∨ c₁ ∈ T
  · rcases htau2 with ⟨c₀, c₁, hc01⟩
    have hrem : m - 2 ≤ (Finset.univ \ ({c₀, c₁} : Finset (Fin m))).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      have h2 : ({c₀, c₁} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
      omega
    rcases Finset.exists_subset_card_eq hrem with ⟨A, hA_sub, hA_card⟩
    let ATri := Finset.powersetCard 3 A
    have hA_noH : ∀ T ∈ ATri, T ∉ Heavy := by
      intro T hT hTH
      have hTA : T ⊆ A := (Finset.mem_powersetCard.mp hT).1
      rcases hc01 T hTH with hc | hc
      · exact (Finset.mem_sdiff.mp (hA_sub (hTA hc))).2 (by simp)
      · exact (Finset.mem_sdiff.mp (hA_sub (hTA hc))).2 (by simp)
    have hRHS_card : (ATri.biUnion (walk3Set c u₀ v₀)).card ≤ Nat.choose (m - 2) 3 * (4 * t) := by
      have hterm : ∀ T ∈ ATri, (walk3Set c u₀ v₀ T).card ≤ 4 * t := fun T hT => by
        have hnotH := hA_noH T hT
        have h3 : T.card = 3 := (Finset.mem_powersetCard.mp hT).2
        by_contra hgt
        exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩, by omega⟩)
      calc (ATri.biUnion (walk3Set c u₀ v₀)).card
          ≤ ∑ T ∈ ATri, (walk3Set c u₀ v₀ T).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ ATri, 4 * t := Finset.sum_le_sum hterm
        _ = ATri.card * (4 * t) := by rw [Finset.sum_const, smul_eq_mul]
        _ = Nat.choose (m - 2) 3 * (4 * t) := by simp [ATri, hA_card]
    let X₁ := (A.biUnion (fun a => c.colorNeighbors u₀ a)).erase v₀
    let X₂ := (A.biUnion (fun b => c.colorNeighbors v₀ b)).erase u₀
    have hdisjA_u : Set.PairwiseDisjoint (A : Set (Fin m)) (fun a => c.colorNeighbors u₀ a) := by
      intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw1 hw2; exact hne ((c.mem_colorNeighbors.mp hw1).2.symm.trans (c.mem_colorNeighbors.mp hw2).2)
    have hbiA_u : (A.biUnion (fun a => c.colorNeighbors u₀ a)).card = (m - 2) * t := by
      rw [Finset.card_biUnion hdisjA_u]; simp [c.card_colorNeighbors, hA_card]
    have hdisjA_v : Set.PairwiseDisjoint (A : Set (Fin m)) (fun b => c.colorNeighbors v₀ b) := by
      intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw1 hw2; exact hne ((c.mem_colorNeighbors.mp hw1).2.symm.trans (c.mem_colorNeighbors.mp hw2).2)
    have hbiA_v : (A.biUnion (fun b => c.colorNeighbors v₀ b)).card = (m - 2) * t := by
      rw [Finset.card_biUnion hdisjA_v]; simp [c.card_colorNeighbors, hA_card]
    have hX1_lb : (m - 2) * t - 1 ≤ X₁.card := by
      have h := Finset.pred_card_le_card_erase (s := A.biUnion (fun a => c.colorNeighbors u₀ a)) (a := v₀)
      rw [hbiA_u] at h; exact h
    have hX2_lb : (m - 2) * t - 1 ≤ X₂.card := by
      have h := Finset.pred_card_le_card_erase (s := A.biUnion (fun b => c.colorNeighbors v₀ b)) (a := u₀)
      rw [hbiA_v] at h; exact h
    let P_all := X₁ ×ˢ X₂
    let B₁ := P_all.filter (fun p => p.1 = p.2)
    let B₂ := P_all.filter (fun p => c.color u₀ p.1 = c.color p.2 v₀)
    let B₃ := P_all.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = c.color u₀ p.1)
    let B₄ := P_all.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = c.color p.2 v₀)
    let B₅ := P_all.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 ∉ A)
    have hB1 : B₁.card ≤ (m - 2) * t := by
      have hsub : B₁ ⊆ (A.biUnion (fun a => c.colorNeighbors u₀ a)).image (fun x => (x, x)) := by
        intro ⟨x₁, x₂⟩ hp
        have hp' := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hp'.1).1
        have heq : x₁ = x₂ := hp'.2
        subst heq
        exact Finset.mem_image_of_mem _ hx1
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hbiA_u.le
    have hB2 : B₂.card ≤ (m - 2) * t ^ 2 := by
      have hsub : B₂ ⊆ A.biUnion (fun a => c.colorNeighbors u₀ a ×ˢ c.colorNeighbors v₀ a) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hpf.1).1
        have hx2 := Finset.erase_subset u₀ _ (Finset.mem_product.mp hpf.1).2
        rcases Finset.mem_biUnion.mp hx1 with ⟨a, haA, hxa⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        have hx2' : x₂ ≠ v₀ := by
          intro h; subst h
          rcases Finset.mem_biUnion.mp hx2 with ⟨b, _, hxb⟩
          exact (c.mem_colorNeighbors.mp hxb).1 rfl
        refine Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_product.mpr ⟨hxa, c.mem_colorNeighbors.mpr ⟨hx2', ?_⟩⟩⟩
        rw [c.symm, ← hpf.2, hxa'.2]
      calc B₂.card ≤ (A.biUnion (fun a => c.colorNeighbors u₀ a ×ˢ c.colorNeighbors v₀ a)).card := Finset.card_le_card hsub
        _ ≤ ∑ a ∈ A, (c.colorNeighbors u₀ a ×ˢ c.colorNeighbors v₀ a).card := Finset.card_biUnion_le
        _ = ∑ _a ∈ A, t ^ 2 := Finset.sum_congr rfl (fun a _ => by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq])
        _ = (m - 2) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hA_card]
    have hB3 : B₃.card ≤ (m - 2) * t ^ 2 := by
      have hsub : B₃ ⊆ A.biUnion (fun a => (c.colorNeighbors u₀ a).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂)))) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hpf.1).1
        rcases Finset.mem_biUnion.mp hx1 with ⟨a, haA, hxa⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        exact Finset.mem_biUnion.mpr ⟨a, haA, Finset.mem_biUnion.mpr ⟨x₁, hxa,
          Finset.mem_image.mpr ⟨x₂, c.mem_colorNeighbors.mpr ⟨hpf.2.1.symm, hpf.2.2.trans hxa'.2⟩, rfl⟩⟩⟩
      have hterm : ∀ a ∈ A, ((c.colorNeighbors u₀ a).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂)))).card ≤ t ^ 2 := fun a _ =>
        calc _ ≤ ∑ x₁ ∈ c.colorNeighbors u₀ a, ((c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₁ ∈ c.colorNeighbors u₀ a, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, sq]
      calc B₃.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ a ∈ A, ((c.colorNeighbors u₀ a).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ A, t ^ 2 := Finset.sum_le_sum hterm
        _ = (m - 2) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hA_card]
    have hB4 : B₄.card ≤ (m - 2) * t ^ 2 := by
      have hsub : B₄ ⊆ A.biUnion (fun b => (c.colorNeighbors v₀ b).biUnion (fun x₂ =>
          (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx2 := Finset.erase_subset u₀ _ (Finset.mem_product.mp hpf.1).2
        rcases Finset.mem_biUnion.mp hx2 with ⟨b, hbA, hxb⟩
        have hxb' := c.mem_colorNeighbors.mp hxb
        exact Finset.mem_biUnion.mpr ⟨b, hbA, Finset.mem_biUnion.mpr ⟨x₂, hxb,
          Finset.mem_image.mpr ⟨x₁, c.mem_colorNeighbors.mpr ⟨hpf.2.1, by rw [c.symm, hpf.2.2, c.symm]; exact hxb'.2⟩, rfl⟩⟩⟩
      have hterm : ∀ b ∈ A, ((c.colorNeighbors v₀ b).biUnion (fun x₂ =>
          (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 := fun b _ =>
        calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v₀ b, ((c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₂ ∈ c.colorNeighbors v₀ b, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, sq]
      calc B₄.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ b ∈ A, ((c.colorNeighbors v₀ b).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ A, t ^ 2 := Finset.sum_le_sum hterm
        _ = (m - 2) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hA_card]
    have hB5 : B₅.card ≤ 2 * (m - 2) * t ^ 2 := by
      let Ac := Finset.univ \ A
      have hAc : Ac.card = 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hA_card]; omega
      have hsub : B₅ ⊆ (A ×ˢ Ac).biUnion (fun ad => (c.colorNeighbors u₀ ad.1).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ ad.2).image (fun x₂ => (x₁, x₂)))) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hpf.1).1
        rcases Finset.mem_biUnion.mp hx1 with ⟨a, haA, hxa⟩
        exact Finset.mem_biUnion.mpr ⟨(a, c.color x₁ x₂),
          Finset.mem_product.mpr ⟨haA, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hpf.2.2⟩⟩,
          Finset.mem_biUnion.mpr ⟨x₁, hxa, Finset.mem_image.mpr ⟨x₂, c.mem_colorNeighbors.mpr ⟨hpf.2.1.symm, rfl⟩, rfl⟩⟩⟩
      have hterm : ∀ ad ∈ A ×ˢ Ac, ((c.colorNeighbors u₀ ad.1).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ ad.2).image (fun x₂ => (x₁, x₂)))).card ≤ t ^ 2 := fun ad _ =>
        calc _ ≤ ∑ x₁ ∈ c.colorNeighbors u₀ ad.1, ((c.colorNeighbors x₁ ad.2).image (fun x₂ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₁ ∈ c.colorNeighbors u₀ ad.1, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, sq]
      calc B₅.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ ad ∈ A ×ˢ Ac, ((c.colorNeighbors u₀ ad.1).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _ad ∈ A ×ˢ Ac, t ^ 2 := Finset.sum_le_sum hterm
        _ = (A ×ˢ Ac).card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
        _ = 2 * (m - 2) * t ^ 2 := by rw [Finset.card_product, hA_card, hAc]; ring
    have hcov : P_all ⊆ ATri.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ B₅ := by
      intro ⟨x₁, x₂⟩ hp
      by_cases h1 : x₁ = x₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩)))))
      · by_cases h2 : c.color u₀ x₁ = c.color x₂ v₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩))))
        · by_cases h3 : c.color x₁ x₂ = c.color u₀ x₁
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h3⟩)))
          · by_cases h4 : c.color x₁ x₂ = c.color x₂ v₀
            · exact Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h4⟩))
            · by_cases h5 : c.color x₁ x₂ ∉ A
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h5⟩)
              · push Not at h5
                rcases Finset.mem_product.mp hp with ⟨hx1m, hx2m⟩
                have hx1v : x₁ ≠ v₀ := (Finset.mem_erase.mp hx1m).1
                have hx2u : x₂ ≠ u₀ := (Finset.mem_erase.mp hx2m).1
                rcases Finset.mem_biUnion.mp (Finset.erase_subset v₀ _ hx1m) with ⟨a, haA, hxa⟩
                rcases Finset.mem_biUnion.mp (Finset.erase_subset u₀ _ hx2m) with ⟨b, hbA, hxb⟩
                have hxa' := c.mem_colorNeighbors.mp hxa
                have hxb' := c.mem_colorNeighbors.mp hxb
                let T : Finset (Fin m) := {c.color u₀ x₁, c.color x₁ x₂, c.color x₂ v₀}
                have hT_sub : T ⊆ A := by
                  intro z hz; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl <;> first | exact h5 | rwa [hxa'.2] | rwa [c.symm, hxb'.2]
                have hT_card : T.card = 3 := by
                  have h12' : c.color u₀ x₁ ≠ c.color x₁ x₂ := Ne.symm h3
                  have h23' : c.color x₁ x₂ ≠ c.color x₂ v₀ := h4
                  simp [T, h12', h2, h23']
                have hw3 : (x₁, x₂) ∈ walk3Set c u₀ v₀ T :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa'.1, Ne.symm h1, hxb'.1, hx1v, hx2u,
                    Ne.symm h3, h2, h4, rfl⟩
                exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_biUnion.mpr ⟨T, Finset.mem_powersetCard.mpr ⟨hT_sub, hT_card⟩, hw3⟩)))))
    have hP_lb : ((m - 2) * t - 1) ^ 2 ≤ P_all.card := by
      rw [Finset.card_product, sq]
      exact Nat.mul_le_mul hX1_lb hX2_lb
    have hP_ub : P_all.card ≤
        (ATri.biUnion (walk3Set c u₀ v₀)).card + B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := by
      have hu1 := (Finset.card_le_card hcov).trans
        (Finset.card_union_le (ATri.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄) B₅)
      have hu2 := Finset.card_union_le (ATri.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂ ∪ B₃) B₄
      have hu3 := Finset.card_union_le (ATri.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂) B₃
      have hu4 := Finset.card_union_le (ATri.biUnion (walk3Set c u₀ v₀) ∪ B₁) B₂
      have hu5 := Finset.card_union_le (ATri.biUnion (walk3Set c u₀ v₀)) B₁
      omega
    have hchain : ((m - 2) * t - 1) ^ 2 ≤
        Nat.choose (m - 2) 3 * (4 * t) + (m - 2) * t + 5 * (m - 2) * t ^ 2 := by
      calc ((m - 2) * t - 1) ^ 2 ≤ P_all.card := hP_lb
        _ ≤ (ATri.biUnion (walk3Set c u₀ v₀)).card + B₁.card + B₂.card + B₃.card + B₄.card + B₅.card := hP_ub
        _ ≤ Nat.choose (m - 2) 3 * (4 * t) + (m - 2) * t + (m - 2) * t ^ 2 + (m - 2) * t ^ 2 +
              (m - 2) * t ^ 2 + 2 * (m - 2) * t ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              (Nat.add_le_add hRHS_card hB1) hB2) hB3) hB4) hB5
        _ = Nat.choose (m - 2) 3 * (4 * t) + (m - 2) * t + 5 * (m - 2) * t ^ 2 := by ring
    exact c6_tau2_arith hm ht hchain
  · -- Case tau(Heavy) = 3:
    push Not at htau2
    have hV_le : (Heavy.biUnion id).card ≤ 7 := erdos_lovasz_tau3_card_le_7 Heavy hH3 hHint htau2
    have hI_rem : m - 7 ≤ (Finset.univ \ Heavy.biUnion id).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
      omega
    rcases Finset.exists_subset_card_eq hI_rem with ⟨I, hI_sub, hI_card⟩
    let AllTri := Finset.powersetCard 3 (Finset.univ : Finset (Fin m))
    let OutTri := Finset.powersetCard 3 (Finset.univ \ I)
    let MeetI := AllTri.filter (fun T => (T ∩ I).Nonempty)
    have hOut_card : OutTri.card = 35 := by
      have hAc : (Finset.univ \ I).card = 7 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hI_card]; omega
      simp [OutTri, hAc]
      decide
    have hMeet_card : MeetI.card = Nat.choose m 3 - 35 := by
      have hpart : AllTri = MeetI ∪ OutTri := by
        ext T; simp only [AllTri, MeetI, OutTri, Finset.mem_union, Finset.mem_filter,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        constructor
        · intro hT3
          by_cases hi : (T ∩ I).Nonempty
          · left; exact ⟨hT3, hi⟩
          · right; refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxi =>
              hi ⟨x, Finset.mem_inter.mpr ⟨hx, hxi⟩⟩⟩, hT3⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> exact h
      have hdisj_MO : Disjoint MeetI OutTri := by
        rw [Finset.disjoint_left]
        intro T hTM hTO
        rcases (Finset.mem_filter.mp hTM).2 with ⟨x, hx⟩
        have hxT := (Finset.mem_inter.mp hx).1
        have hxI := (Finset.mem_inter.mp hx).2
        have hTO' := (Finset.mem_powersetCard.mp hTO).1 hxT
        exact (Finset.mem_sdiff.mp hTO').2 hxI
      have hsum : AllTri.card = MeetI.card + OutTri.card := by
        rw [hpart, Finset.card_union_of_disjoint hdisj_MO]
      have hAll : AllTri.card = Nat.choose m 3 := by simp [AllTri]
      omega
    have h35 : 35 ≤ Nat.choose m 3 := by
      have hAll : AllTri.card = Nat.choose m 3 := by simp [AllTri]
      have hsubO : OutTri ⊆ AllTri := fun T hT =>
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hT).2⟩
      have := Finset.card_le_card hsubO
      omega
    have hMeet_noH : ∀ T ∈ MeetI, T ∉ Heavy := by
      intro T hT hTH
      rcases (Finset.mem_filter.mp hT).2 with ⟨x, hx⟩
      have hxT := (Finset.mem_inter.mp hx).1
      have hxI := (Finset.mem_inter.mp hx).2
      have hxH : x ∈ Heavy.biUnion id := Finset.mem_biUnion.mpr ⟨T, hTH, hxT⟩
      exact (Finset.mem_sdiff.mp (hI_sub hxI)).2 hxH
    have hRHS_card : (MeetI.biUnion (walk3Set c u₀ v₀)).card ≤ (Nat.choose m 3 - 35) * (4 * t) := by
      have hterm : ∀ T ∈ MeetI, (walk3Set c u₀ v₀ T).card ≤ 4 * t := fun T hT => by
        have hnotH := hMeet_noH T hT
        have h3 : T.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2
        by_contra hgt
        exact hnotH (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h3⟩, by omega⟩)
      calc (MeetI.biUnion (walk3Set c u₀ v₀)).card
          ≤ ∑ T ∈ MeetI, (walk3Set c u₀ v₀ T).card := Finset.card_biUnion_le
        _ ≤ ∑ _T ∈ MeetI, 4 * t := Finset.sum_le_sum hterm
        _ = MeetI.card * (4 * t) := by rw [Finset.sum_const, smul_eq_mul]
        _ = (Nat.choose m 3 - 35) * (4 * t) := by rw [hMeet_card]
    let X₁ := (I.biUnion (fun a => c.colorNeighbors u₀ a)).erase v₀
    let X₂ := (Finset.univ : Finset (Fin n)) \ {u₀, v₀}
    have hdisjI_u : Set.PairwiseDisjoint (I : Set (Fin m)) (fun a => c.colorNeighbors u₀ a) := by
      intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w hw1 hw2; exact hne ((c.mem_colorNeighbors.mp hw1).2.symm.trans (c.mem_colorNeighbors.mp hw2).2)
    have hbiI_u : (I.biUnion (fun a => c.colorNeighbors u₀ a)).card = (m - 7) * t := by
      rw [Finset.card_biUnion hdisjI_u]; simp [c.card_colorNeighbors, hI_card]
    have hX1_lb : (m - 7) * t - 1 ≤ X₁.card := by
      have h := Finset.pred_card_le_card_erase (s := I.biUnion (fun a => c.colorNeighbors u₀ a)) (a := v₀)
      rw [hbiI_u] at h; exact h
    have hX2_lb : m * t - 1 ≤ X₂.card := by
      have hcuv : ({u₀, v₀} : Finset (Fin n)).card = 2 := Finset.card_pair huv
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcuv, hn]
      omega
    let P₃ := X₁ ×ˢ X₂
    let B₁ := P₃.filter (fun p => p.1 = p.2)
    let B₂ := P₃.filter (fun p => c.color u₀ p.1 = c.color p.2 v₀)
    let B₃ := P₃.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = c.color u₀ p.1)
    let B₄ := P₃.filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 p.2 = c.color p.2 v₀)
    have hB1 : B₁.card ≤ (m - 7) * t := by
      have hsub : B₁ ⊆ (I.biUnion (fun a => c.colorNeighbors u₀ a)).image (fun x => (x, x)) := by
        intro ⟨x₁, x₂⟩ hp
        have hp' := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hp'.1).1
        have heq : x₁ = x₂ := hp'.2
        subst heq
        exact Finset.mem_image_of_mem _ hx1
      exact ((Finset.card_le_card hsub).trans Finset.card_image_le).trans hbiI_u.le
    have hB2 : B₂.card ≤ (m - 7) * t ^ 2 := by
      have hsub : B₂ ⊆ I.biUnion (fun a => c.colorNeighbors u₀ a ×ˢ c.colorNeighbors v₀ a) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hpf.1).1
        have hx2v : x₂ ≠ v₀ := fun h => (Finset.mem_sdiff.mp (Finset.mem_product.mp hpf.1).2).2 (by simp [h])
        rcases Finset.mem_biUnion.mp hx1 with ⟨a, haI, hxa⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        refine Finset.mem_biUnion.mpr ⟨a, haI, Finset.mem_product.mpr ⟨hxa, c.mem_colorNeighbors.mpr ⟨hx2v, ?_⟩⟩⟩
        rw [c.symm, ← hpf.2, hxa'.2]
      calc B₂.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ a ∈ I, (c.colorNeighbors u₀ a ×ˢ c.colorNeighbors v₀ a).card := Finset.card_biUnion_le
        _ = ∑ _a ∈ I, t ^ 2 := Finset.sum_congr rfl (fun a _ => by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq])
        _ = (m - 7) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hI_card]
    have hB3 : B₃.card ≤ (m - 7) * t ^ 2 := by
      have hsub : B₃ ⊆ I.biUnion (fun a => (c.colorNeighbors u₀ a).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂)))) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx1 := Finset.erase_subset v₀ _ (Finset.mem_product.mp hpf.1).1
        rcases Finset.mem_biUnion.mp hx1 with ⟨a, haI, hxa⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        exact Finset.mem_biUnion.mpr ⟨a, haI, Finset.mem_biUnion.mpr ⟨x₁, hxa,
          Finset.mem_image.mpr ⟨x₂, c.mem_colorNeighbors.mpr ⟨hpf.2.1.symm, hpf.2.2.trans hxa'.2⟩, rfl⟩⟩⟩
      have hterm : ∀ a ∈ I, ((c.colorNeighbors u₀ a).biUnion (fun x₁ =>
          (c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂)))).card ≤ t ^ 2 := fun a _ =>
        calc _ ≤ ∑ x₁ ∈ c.colorNeighbors u₀ a, ((c.colorNeighbors x₁ a).image (fun x₂ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₁ ∈ c.colorNeighbors u₀ a, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, sq]
      calc B₃.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ a ∈ I, ((c.colorNeighbors u₀ a).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _a ∈ I, t ^ 2 := Finset.sum_le_sum hterm
        _ = (m - 7) * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, hI_card]
    have hB4 : B₄.card ≤ m * t ^ 2 := by
      have hsub : B₄ ⊆ (Finset.univ : Finset (Fin m)).biUnion (fun b => (c.colorNeighbors v₀ b).biUnion (fun x₂ =>
          (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))) := by
        intro ⟨x₁, x₂⟩ hp
        have hpf := Finset.mem_filter.mp hp
        have hx2v : x₂ ≠ v₀ := fun h => (Finset.mem_sdiff.mp (Finset.mem_product.mp hpf.1).2).2 (by simp [h])
        exact Finset.mem_biUnion.mpr ⟨c.color x₂ v₀, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨x₂,
          c.mem_colorNeighbors.mpr ⟨hx2v, c.symm v₀ x₂⟩,
          Finset.mem_image.mpr ⟨x₁, c.mem_colorNeighbors.mpr ⟨hpf.2.1, by rw [c.symm]; exact hpf.2.2⟩, rfl⟩⟩⟩
      have hterm : ∀ b : Fin m, ((c.colorNeighbors v₀ b).biUnion (fun x₂ =>
          (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 := fun b =>
        calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v₀ b, ((c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₂ ∈ c.colorNeighbors v₀ b, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, sq]
      calc B₄.card ≤ _ := Finset.card_le_card hsub
        _ ≤ ∑ b ∈ (Finset.univ : Finset (Fin m)), ((c.colorNeighbors v₀ b).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _b ∈ (Finset.univ : Finset (Fin m)), t ^ 2 := Finset.sum_le_sum (fun b _ => hterm b)
        _ = m * t ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    have hcov : P₃ ⊆ MeetI.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂ ∪ B₃ ∪ B₄ := by
      intro ⟨x₁, x₂⟩ hp
      by_cases h1 : x₁ = x₂
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1⟩))))
      · by_cases h2 : c.color u₀ x₁ = c.color x₂ v₀
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)))
        · by_cases h3 : c.color x₁ x₂ = c.color u₀ x₁
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h3⟩))
          · by_cases h4 : c.color x₁ x₂ = c.color x₂ v₀
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h1, h4⟩)
            · rcases Finset.mem_product.mp hp with ⟨hx1m, hx2m⟩
              have hx1v : x₁ ≠ v₀ := (Finset.mem_erase.mp hx1m).1
              have hx2u : x₂ ≠ u₀ := fun h => (Finset.mem_sdiff.mp hx2m).2 (by simp [h])
              have hx2v : x₂ ≠ v₀ := fun h => (Finset.mem_sdiff.mp hx2m).2 (by simp [h])
              rcases Finset.mem_biUnion.mp (Finset.erase_subset v₀ _ hx1m) with ⟨a, haI, hxa⟩
              have hxa' := c.mem_colorNeighbors.mp hxa
              let T : Finset (Fin m) := {c.color u₀ x₁, c.color x₁ x₂, c.color x₂ v₀}
              have hT_card : T.card = 3 := by simp [T, Ne.symm h3, h2, h4]
              have hT_meet : T ∈ MeetI := Finset.mem_filter.mpr
                ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩,
                 ⟨c.color u₀ x₁, Finset.mem_inter.mpr ⟨by simp [T], by rwa [hxa'.2]⟩⟩⟩
              have hw3 : (x₁, x₂) ∈ walk3Set c u₀ v₀ T :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa'.1, Ne.symm h1, hx2v, hx1v, hx2u,
                  Ne.symm h3, h2, h4, rfl⟩
              exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨T, hT_meet, hw3⟩))))
    have hP_lb : ((m - 7) * t - 1) * (m * t - 1) ≤ P₃.card := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul hX1_lb hX2_lb
    have hP_ub : P₃.card ≤
        (MeetI.biUnion (walk3Set c u₀ v₀)).card + B₁.card + B₂.card + B₃.card + B₄.card := by
      have hu1 := (Finset.card_le_card hcov).trans
        (Finset.card_union_le (MeetI.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂ ∪ B₃) B₄)
      have hu2 := Finset.card_union_le (MeetI.biUnion (walk3Set c u₀ v₀) ∪ B₁ ∪ B₂) B₃
      have hu3 := Finset.card_union_le (MeetI.biUnion (walk3Set c u₀ v₀) ∪ B₁) B₂
      have hu4 := Finset.card_union_le (MeetI.biUnion (walk3Set c u₀ v₀)) B₁
      omega
    have hchain : ((m - 7) * t - 1) * (m * t - 1) ≤
        (Nat.choose m 3 - 35) * (4 * t) + (m - 7) * t + 2 * (m - 7) * t ^ 2 + m * t ^ 2 := by
      calc ((m - 7) * t - 1) * (m * t - 1) ≤ P₃.card := hP_lb
        _ ≤ (MeetI.biUnion (walk3Set c u₀ v₀)).card + B₁.card + B₂.card + B₃.card + B₄.card := hP_ub
        _ ≤ (Nat.choose m 3 - 35) * (4 * t) + (m - 7) * t + (m - 7) * t ^ 2 + (m - 7) * t ^ 2 + m * t ^ 2 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
              hRHS_card hB1) hB2) hB3) hB4
        _ = (Nat.choose m 3 - 35) * (4 * t) + (m - 7) * t + 2 * (m - 7) * t ^ 2 + m * t ^ 2 := by ring
    exact c6_tau3_arith hm ht h35 hchain

end Erdos811
