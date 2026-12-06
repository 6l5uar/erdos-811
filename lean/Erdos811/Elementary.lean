import Erdos811.Core

namespace Erdos811

open Finset

/-!
# Uniform Elementary Theorems: $C_4$, $K_4^-$, $C_5$ ($m \ge 8$), House ($m \ge 9$), and Lexicographic Non-Amplification

This file proves:
1. **Intersecting-Family Bound** (`intersecting_nonloop_bound`): if a pair `(u, v)` avoids
   two disjoint color-pairs among vertices `w ∉ {u, v}`, then the number of non-monochromatic
   cherries `c(u, w) ≠ c(v, w)` is at most `3 * t` (and at equality `3 * t`, `c(u, v)` cannot
   appear among the 3 active colors).
2. **Uniform $C_4$**:
   - `hasRainbow_C4_ge5`: all $m \ge 5, t \ge 1$.
   - `hasRainbow_C4_m4`: $m = 4$, all $t \ge 1$ with $t \ne 2$ (unique sharp exception $AG(2,3)$ on $K_9$).
3. **Uniform $K_4^-$**:
   - `hasRainbow_K4Minus_ge6`: all $m \ge 6, t \ge 1$ (6-line Theorem A + intersecting-family proof).
   - `hasRainbow_K4Minus_K6`: $m = 5, t = 1$ ($K_6$, 1-line specialization of the same bound).
4. **Uniform $C_5$ ($m \ge 8, t \ge 1$)**: 5-line rainbow-$P_5$ double count (`hasRainbow_C5_ge8`).
5. **Sharpened Uniform House ($m \ge 9, t \ge 1$)**: 5-line rainbow-triangle extension (`hasRainbow_House_ge9`).
6. **Lexicographic Power & No-Lexicographic-Amplification for $K_{2,3}$** (`no_lex_amplification_K23`).
-/

/-! ### Reusable Witness Builders for Rainbow Subgraphs -/

lemma hasRainbow_C4_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 : Fin n)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hc1 : c.color v0 v1 ≠ c.color v1 v2) (hc2 : c.color v0 v1 ≠ c.color v2 v3)
    (hc3 : c.color v0 v1 ≠ c.color v3 v0) (hc4 : c.color v1 v2 ≠ c.color v2 v3)
    (hc5 : c.color v1 v2 ≠ c.color v3 v0) (hc6 : c.color v2 v3 ≠ c.color v3 v0) :
    HasRainbow c graphC4 := by
  let fn : Fin 4 → Fin n := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact (h01 hij).elim
    | 0, 2 => exact (h02 hij).elim
    | 0, 3 => exact (h03 hij).elim
    | 1, 0 => exact (h01 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim
    | 1, 3 => exact (h13 hij).elim
    | 2, 0 => exact (h02 hij.symm).elim
    | 2, 1 => exact (h12 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim
    | 3, 0 => exact (h03 hij.symm).elim
    | 3, 1 => exact (h13 hij.symm).elim
    | 3, 2 => exact (h23 hij.symm).elim
  have hcl : ∀ a b : Fin 4, graphC4.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(2, 3) ∧ c.color (fn a) (fn b) = c.color v2 v3) ∨
      (s(a, b) = s(3, 0) ∧ c.color (fn a) (fn b) = c.color v3 v0) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 1, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 1 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩)
    | 2, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 3, 2 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v2⟩))
    | 3, 0 => exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    | 0, 3 => exact Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v0 v3⟩))
    | 0, 0 | 0, 2 | 1, 1 | 1, 3 | 2, 0 | 2, 2 | 3, 1 | 3, 3 =>
      exfalso; revert hab; decide
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  change c.color (fn a) (fn b) = c.color (fn d) (fn e) at hcol
  rcases hcl a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcl d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (exfalso; rw [e1, e2] at hcol; first
        | exact hc1 hcol | exact hc1 hcol.symm
        | exact hc2 hcol | exact hc2 hcol.symm
        | exact hc3 hcol | exact hc3 hcol.symm
        | exact hc4 hcol | exact hc4 hcol.symm
        | exact hc5 hcol | exact hc5 hcol.symm
        | exact hc6 hcol | exact hc6 hcol.symm)

lemma hasRainbow_K4Minus_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 : Fin n)
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hdist : List.Nodup [c.color v0 v1, c.color v0 v2, c.color v0 v3, c.color v1 v2, c.color v1 v3]) :
    HasRainbow c graphK4Minus := by
  let fn : Fin 4 → Fin n := fun i => match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact (h01 hij).elim
    | 0, 2 => exact (h02 hij).elim
    | 0, 3 => exact (h03 hij).elim
    | 1, 0 => exact (h01 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim
    | 1, 3 => exact (h13 hij).elim
    | 2, 0 => exact (h02 hij.symm).elim
    | 2, 1 => exact (h12 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim
    | 3, 0 => exact (h03 hij.symm).elim
    | 3, 1 => exact (h13 hij.symm).elim
    | 3, 2 => exact (h23 hij.symm).elim
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hdist
  rcases hdist with ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩, ⟨h8, h9⟩, h10⟩
  have hcl : ∀ a b : Fin 4, graphK4Minus.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(0, 2) ∧ c.color (fn a) (fn b) = c.color v0 v2) ∨
      (s(a, b) = s(0, 3) ∧ c.color (fn a) (fn b) = c.color v0 v3) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(1, 3) ∧ c.color (fn a) (fn b) = c.color v1 v3) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 0, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 0 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v0⟩)
    | 0, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 3, 0 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v0⟩))
    | 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩)))
    | 1, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v3 v1⟩)))
    | 0, 0 | 1, 1 | 2, 2 | 2, 3 | 3, 2 | 3, 3 => exfalso; revert hab; decide
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  change c.color (fn a) (fn b) = c.color (fn d) (fn e) at hcol
  rcases hcl a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcl d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (exfalso; rw [e1, e2] at hcol; first
        | exact h1 hcol | exact h1 hcol.symm | exact h2 hcol | exact h2 hcol.symm
        | exact h3 hcol | exact h3 hcol.symm | exact h4 hcol | exact h4 hcol.symm
        | exact h5 hcol | exact h5 hcol.symm | exact h6 hcol | exact h6 hcol.symm
        | exact h7 hcol | exact h7 hcol.symm | exact h8 hcol | exact h8 hcol.symm
        | exact h9 hcol | exact h9 hcol.symm | exact h10 hcol | exact h10 hcol.symm)

lemma hasRainbow_C5_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 v4 : Fin n)
    (hv : List.Nodup [v0, v1, v2, v3, v4])
    (hc : List.Nodup [c.color v0 v1, c.color v1 v2, c.color v2 v3, c.color v3 v4, c.color v4 v0]) :
    HasRainbow c graphC5 := by
  let fn : Fin 5 → Fin n := fun i =>
    match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hv hc
  rcases hv with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  rcases hc with ⟨⟨c1, c2, c3, c4⟩, ⟨c5, c6, c7⟩, ⟨c8, c9⟩, c10⟩
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
    | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
    | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
    | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
    | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
    | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
    | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
    | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
  have hcl : ∀ a b : Fin 5, graphC5.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(2, 3) ∧ c.color (fn a) (fn b) = c.color v2 v3) ∨
      (s(a, b) = s(3, 4) ∧ c.color (fn a) (fn b) = c.color v3 v4) ∨
      (s(a, b) = s(4, 0) ∧ c.color (fn a) (fn b) = c.color v4 v0) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 1, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 1 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩)
    | 2, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 3, 2 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v2⟩))
    | 3, 4 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 4, 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v4 v3⟩)))
    | 4, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    | 0, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v0 v4⟩)))
    | 0, 0 | 0, 2 | 0, 3 | 1, 1 | 1, 3 | 1, 4 | 2, 0 | 2, 2 | 2, 4
    | 3, 0 | 3, 1 | 3, 3 | 4, 1 | 4, 2 | 4, 4 => exfalso; revert hab; decide
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  change c.color (fn a) (fn b) = c.color (fn d) (fn e) at hcol
  rcases hcl a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcl d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (exfalso; rw [e1, e2] at hcol; first
        | exact c1 hcol | exact c1 hcol.symm | exact c2 hcol | exact c2 hcol.symm
        | exact c3 hcol | exact c3 hcol.symm | exact c4 hcol | exact c4 hcol.symm
        | exact c5 hcol | exact c5 hcol.symm | exact c6 hcol | exact c6 hcol.symm
        | exact c7 hcol | exact c7 hcol.symm | exact c8 hcol | exact c8 hcol.symm
        | exact c9 hcol | exact c9 hcol.symm | exact c10 hcol | exact c10 hcol.symm)

lemma hasRainbow_House_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 v4 : Fin n)
    (hv : List.Nodup [v0, v1, v2, v3, v4])
    (hc : List.Nodup [c.color v0 v1, c.color v1 v2, c.color v2 v3,
                      c.color v3 v0, c.color v0 v4, c.color v1 v4]) :
    HasRainbow c graphHouse := by
  let fn : Fin 5 → Fin n := fun i =>
    match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hv hc
  rcases hv with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  rcases hc with ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8, c9⟩, ⟨c10, c11, c12⟩, ⟨c13, c14⟩, c15⟩
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
    | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
    | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
    | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
    | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
    | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
    | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
    | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
  have hcl : ∀ a b : Fin 5, graphHouse.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(2, 3) ∧ c.color (fn a) (fn b) = c.color v2 v3) ∨
      (s(a, b) = s(3, 0) ∧ c.color (fn a) (fn b) = c.color v3 v0) ∨
      (s(a, b) = s(0, 4) ∧ c.color (fn a) (fn b) = c.color v0 v4) ∨
      (s(a, b) = s(1, 4) ∧ c.color (fn a) (fn b) = c.color v1 v4) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 1, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 1 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩)
    | 2, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 3, 2 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v2⟩))
    | 3, 0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 0, 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v0 v3⟩)))
    | 0, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 4, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v4 v0⟩))))
    | 1, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    | 4, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v4 v1⟩))))
    | 0, 0 | 0, 2 | 1, 1 | 1, 3 | 2, 0 | 2, 2 | 2, 4 | 3, 1 | 3, 3 | 3, 4 | 4, 2 | 4, 3 | 4, 4 =>
      exfalso; revert hab; decide
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  change c.color (fn a) (fn b) = c.color (fn d) (fn e) at hcol
  rcases hcl a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcl d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (exfalso; rw [e1, e2] at hcol; first
        | exact c1 hcol | exact c1 hcol.symm | exact c2 hcol | exact c2 hcol.symm
        | exact c3 hcol | exact c3 hcol.symm | exact c4 hcol | exact c4 hcol.symm
        | exact c5 hcol | exact c5 hcol.symm | exact c6 hcol | exact c6 hcol.symm
        | exact c7 hcol | exact c7 hcol.symm | exact c8 hcol | exact c8 hcol.symm
        | exact c9 hcol | exact c9 hcol.symm | exact c10 hcol | exact c10 hcol.symm
        | exact c11 hcol | exact c11 hcol.symm | exact c12 hcol | exact c12 hcol.symm
        | exact c13 hcol | exact c13 hcol.symm | exact c14 hcol | exact c14 hcol.symm
        | exact c15 hcol | exact c15 hcol.symm)

lemma hasRainbow_K23_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 v4 : Fin n)
    (hv : List.Nodup [v0, v1, v2, v3, v4])
    (hc : List.Nodup [c.color v0 v2, c.color v0 v3, c.color v0 v4,
                      c.color v1 v2, c.color v1 v3, c.color v1 v4]) :
    HasRainbow c graphK23 := by
  let fn : Fin 5 → Fin n := fun i =>
    match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hv hc
  rcases hv with ⟨⟨h01, h02, h03, h04⟩, ⟨h12, h13, h14⟩, ⟨h23, h24⟩, h34⟩
  rcases hc with ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8, c9⟩, ⟨c10, c11, c12⟩, ⟨c13, c14⟩, c15⟩
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 => rfl
    | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
    | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
    | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
    | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
    | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
    | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
    | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
    | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
  have hcl : ∀ a b : Fin 5, graphK23.Adj a b →
      (s(a, b) = s(0, 2) ∧ c.color (fn a) (fn b) = c.color v0 v2) ∨
      (s(a, b) = s(0, 3) ∧ c.color (fn a) (fn b) = c.color v0 v3) ∨
      (s(a, b) = s(0, 4) ∧ c.color (fn a) (fn b) = c.color v0 v4) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(1, 3) ∧ c.color (fn a) (fn b) = c.color v1 v3) ∨
      (s(a, b) = s(1, 4) ∧ c.color (fn a) (fn b) = c.color v1 v4) := by
    intro a b hab
    match a, b with
    | 0, 2 => exact Or.inl ⟨rfl, rfl⟩
    | 2, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v2 v0⟩
    | 0, 3 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 3, 0 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v0⟩)
    | 0, 4 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 4, 0 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v4 v0⟩))
    | 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩)))
    | 1, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v1⟩))))
    | 1, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    | 4, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v4 v1⟩))))
    | 0, 0 | 0, 1 | 1, 0 | 1, 1 | 2, 2 | 2, 3 | 2, 4 | 3, 2 | 3, 3 | 3, 4 | 4, 2 | 4, 3 | 4, 4 =>
      exfalso; revert hab; decide
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  change c.color (fn a) (fn b) = c.color (fn d) (fn e) at hcol
  rcases hcl a b hab with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcl d e hde with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | (exfalso; rw [e1, e2] at hcol; first
        | exact c1 hcol | exact c1 hcol.symm | exact c2 hcol | exact c2 hcol.symm
        | exact c3 hcol | exact c3 hcol.symm | exact c4 hcol | exact c4 hcol.symm
        | exact c5 hcol | exact c5 hcol.symm | exact c6 hcol | exact c6 hcol.symm
        | exact c7 hcol | exact c7 hcol.symm | exact c8 hcol | exact c8 hcol.symm
        | exact c9 hcol | exact c9 hcol.symm | exact c10 hcol | exact c10 hcol.symm
        | exact c11 hcol | exact c11 hcol.symm | exact c12 hcol | exact c12 hcol.symm
        | exact c13 hcol | exact c13 hcol.symm | exact c14 hcol | exact c14 hcol.symm
        | exact c15 hcol | exact c15 hcol.symm)

/-! ### Reusable Intersecting-Family Lemma for Pairs `(u, v)` -/

/-- Degree of color `col` in the cherry set `S ⊆ V \ {u, v}`: counts `w ∈ S` with `c(u,w)=col`
plus `w ∈ S` with `c(v,w)=col`. Bounded by `2 * t` always, and by `2 * t - 2` when `col = c(u, v)`. -/
private lemma pair_color_incidence_le {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (S : Finset (Fin n))
    (hS : ∀ w ∈ S, w ≠ u ∧ w ≠ v) (col : Fin m) :
    (S.filter (fun w => c.color u w = col)).card +
    (S.filter (fun w => c.color v w = col)).card ≤
      if col = c.color u v then 2 * t - 2 else 2 * t := by
  have h1 : S.filter (fun w => c.color u w = col) ⊆
      if col = c.color u v then (c.colorNeighbors u col).erase v else c.colorNeighbors u col := by
    intro w hw
    rw [mem_filter] at hw
    have hwu := (hS w hw.1).1
    have hwv := (hS w hw.1).2
    split_ifs with heq
    · exact mem_erase.mpr ⟨hwv, c.mem_colorNeighbors.mpr ⟨hwu, hw.2⟩⟩
    · exact c.mem_colorNeighbors.mpr ⟨hwu, hw.2⟩
  have h2 : S.filter (fun w => c.color v w = col) ⊆
      if col = c.color u v then (c.colorNeighbors v col).erase u else c.colorNeighbors v col := by
    intro w hw
    rw [mem_filter] at hw
    have hwu := (hS w hw.1).1
    have hwv := (hS w hw.1).2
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

/-- **Intersecting-Family Bound**:
Let `S ⊆ V \ {u, v}` be a set of vertices `w` with `c(u, w) ≠ c(v, w)` such that for any
two `w₁, w₂ ∈ S`, the 2-element color sets `{c(u, w₁), c(v, w₁)}` and `{c(u, w₂), c(v, w₂)}`
intersect. Then `S.card ≤ 3 * t`.
Moreover, if `S.card = 3 * t` and `t ≥ 1`, then NO `w ∈ S` has `c(u, w) = c(u, v)` or `c(v, w) = c(u, v)`. -/
theorem intersecting_family_bound {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) (S : Finset (Fin n))
    (hS : ∀ w ∈ S, w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)
    (hint : ∀ w₁ ∈ S, ∀ w₂ ∈ S,
      c.color u w₁ = c.color u w₂ ∨ c.color u w₁ = c.color v w₂ ∨
      c.color v w₁ = c.color u w₂ ∨ c.color v w₁ = c.color v w₂) :
    S.card ≤ 3 * t ∧
    (S.card = 3 * t → 1 ≤ t → ∀ w ∈ S, c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v) := by
  have hS_uv : ∀ w ∈ S, w ≠ u ∧ w ≠ v := fun w hw => ⟨(hS w hw).1, (hS w hw).2.1⟩
  -- Helper: if all w ∈ S have at least one endpoint in {a}, then S.card ≤ 2 * t
  have hstar : ∀ a : Fin m, (∀ w ∈ S, c.color u w = a ∨ c.color v w = a) → S.card ≤ 2 * t := by
    intro a ha
    have hsub : S ⊆ S.filter (fun w => c.color u w = a) ∪ S.filter (fun w => c.color v w = a) := by
      intro w hw
      rcases ha w hw with h1 | h2
      · exact mem_union_left _ (mem_filter.mpr ⟨hw, h1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hw, h2⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hinc := pair_color_incidence_le c huv S hS_uv a
    split_ifs at hinc <;> omega
  -- Helper: if all w ∈ S have BOTH endpoints in {a, b, d} (distinct), then
  -- 2 * S.card ≤ deg(a) + deg(b) + deg(d) ≤ 6 * t (and ≤ 6 * t - 2 if c(u,v) ∈ {a, b, d})
  have htri : ∀ a b d : Fin m, a ≠ b → a ≠ d → b ≠ d →
      (∀ w ∈ S, (c.color u w = a ∨ c.color u w = b ∨ c.color u w = d) ∧
                (c.color v w = a ∨ c.color v w = b ∨ c.color v w = d)) →
      2 * S.card ≤
        (if a = c.color u v then 2 * t - 2 else 2 * t) +
        (if b = c.color u v then 2 * t - 2 else 2 * t) +
        (if d = c.color u v then 2 * t - 2 else 2 * t) := by
    intro a b d hab had hbd hmem
    have hsum_u : S.card =
        (S.filter (fun w => c.color u w = a)).card +
        (S.filter (fun w => c.color u w = b)).card +
        (S.filter (fun w => c.color u w = d)).card := by
      have hu : S = (S.filter (fun w => c.color u w = a)) ∪
                    (S.filter (fun w => c.color u w = b)) ∪
                    (S.filter (fun w => c.color u w = d)) := by
        ext w; simp only [mem_union, mem_filter]
        constructor
        · intro hw
          rcases (hmem w hw).1 with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hw, h1⟩)
          · exact Or.inl (Or.inr ⟨hw, h2⟩)
          · exact Or.inr ⟨hw, h3⟩
        · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
      conv_lhs => rw [hu]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)
      · rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_union, mem_filter, mem_filter] at h1; rw [mem_filter] at h2
        rcases h1 with ⟨_, ha⟩ | ⟨_, hb⟩
        · exact had (ha.symm.trans h2.2)
        · exact hbd (hb.symm.trans h2.2)
    have hsum_v : S.card =
        (S.filter (fun w => c.color v w = a)).card +
        (S.filter (fun w => c.color v w = b)).card +
        (S.filter (fun w => c.color v w = d)).card := by
      have hv : S = (S.filter (fun w => c.color v w = a)) ∪
                    (S.filter (fun w => c.color v w = b)) ∪
                    (S.filter (fun w => c.color v w = d)) := by
        ext w; simp only [mem_union, mem_filter]
        constructor
        · intro hw
          rcases (hmem w hw).2 with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨hw, h1⟩)
          · exact Or.inl (Or.inr ⟨hw, h2⟩)
          · exact Or.inr ⟨hw, h3⟩
        · rintro ((⟨hw, _⟩ | ⟨hw, _⟩) | ⟨hw, _⟩) <;> exact hw
      conv_lhs => rw [hv]
      rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint]
      · rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_filter] at h1 h2; exact hab (h1.2.symm.trans h2.2)
      · rw [Finset.disjoint_left]; intro w h1 h2
        rw [mem_union, mem_filter, mem_filter] at h1; rw [mem_filter] at h2
        rcases h1 with ⟨_, ha⟩ | ⟨_, hb⟩
        · exact had (ha.symm.trans h2.2)
        · exact hbd (hb.symm.trans h2.2)
    have ia := pair_color_incidence_le c huv S hS_uv a
    have ib := pair_color_incidence_le c huv S hS_uv b
    have id' := pair_color_incidence_le c huv S hS_uv d
    omega
  -- Now classify the intersecting family on S
  by_cases hemp : S = ∅
  · subst hemp; simp
  · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨w0, hw0⟩
    set a := c.color u w0
    set b := c.color v w0
    have hab : a ≠ b := (hS w0 hw0).2.2
    by_cases hstar_a : ∀ w ∈ S, c.color u w = a ∨ c.color v w = a
    · have hle := hstar a hstar_a
      exact ⟨by omega, fun heq ht => by omega⟩
    · by_cases hstar_b : ∀ w ∈ S, c.color u w = b ∨ c.color v w = b
      · have hle := hstar b hstar_b
        exact ⟨by omega, fun heq ht => by omega⟩
      · -- There exists w1 ∈ S avoiding a (hence touching b) and w2 ∈ S avoiding b (hence touching a)
        push Not at hstar_a hstar_b
        rcases hstar_a with ⟨w1, hw1, h1ua, h1va⟩
        rcases hstar_b with ⟨w2, hw2, h2ub, h2vb⟩
        -- Since w1 intersects {a, b} and avoids a, one of its colors is b; call the other d
        have h1_hits_b : c.color u w1 = b ∨ c.color v w1 = b := by
          rcases hint w0 hw0 w1 hw1 with h | h | h | h
          · exact (h1ua h.symm).elim
          · exact (h1va h.symm).elim
          · exact Or.inl h.symm
          · exact Or.inr h.symm
        have h2_hits_a : c.color u w2 = a ∨ c.color v w2 = a := by
          rcases hint w0 hw0 w2 hw2 with h | h | h | h
          · exact Or.inl h.symm
          · exact Or.inr h.symm
          · exact (h2ub h.symm).elim
          · exact (h2vb h.symm).elim
        -- Let d be the non-b color of w1; since w1 intersects w2 (which avoids b and has a), d must also be in w2!
        let d := if c.color u w1 = b then c.color v w1 else c.color u w1
        have hd_ne_a : d ≠ a := by dsimp [d]; split_ifs <;> assumption
        have hd_ne_b : d ≠ b := by
          dsimp [d]; split_ifs with h
          · exact fun h' => (hS w1 hw1).2.2 (h.trans h'.symm)
          · exact h
        have h1_eq : (c.color u w1 = b ∧ c.color v w1 = d) ∨ (c.color u w1 = d ∧ c.color v w1 = b) := by
          dsimp [d]; rcases h1_hits_b with h | h
          · left; exact ⟨h, by simp [h]⟩
          · right
            have hne : c.color u w1 ≠ b := fun h' => (hS w1 hw1).2.2 (h'.trans h.symm)
            exact ⟨by simp [hne], h⟩
        have h2_eq : (c.color u w2 = a ∧ c.color v w2 = d) ∨ (c.color u w2 = d ∧ c.color v w2 = a) := by
          have h12 := hint w1 hw1 w2 hw2
          rcases h1_eq with ⟨h1u, h1v⟩ | ⟨h1u, h1v⟩ <;> rcases h2_hits_a with h2u | h2v
          · rw [h1u, h1v, h2u] at h12
            rcases h12 with h | h | h | h
            · exact (hab h.symm).elim
            · exact (h2vb h.symm).elim
            · exact (hd_ne_a h).elim
            · exact Or.inl ⟨h2u, h.symm⟩
          · rw [h1u, h1v, h2v] at h12
            rcases h12 with h | h | h | h
            · exact (h2ub h.symm).elim
            · exact (hab h.symm).elim
            · exact Or.inr ⟨h.symm, h2v⟩
            · exact (hd_ne_a h).elim
          · rw [h1u, h1v, h2u] at h12
            rcases h12 with h | h | h | h
            · exact (hd_ne_a h).elim
            · exact Or.inl ⟨h2u, h.symm⟩
            · exact (hab h.symm).elim
            · exact (h2vb h.symm).elim
          · rw [h1u, h1v, h2v] at h12
            rcases h12 with h | h | h | h
            · exact Or.inr ⟨h.symm, h2v⟩
            · exact (hd_ne_a h).elim
            · exact (h2ub h.symm).elim
            · exact (hab h.symm).elim
        -- Every w ∈ S must intersect {a, b}, {b, d}, AND {a, d}, so BOTH colors of w lie in {a, b, d}!
        have hall : ∀ w ∈ S,
            (c.color u w = a ∨ c.color u w = b ∨ c.color u w = d) ∧
            (c.color v w = a ∨ c.color v w = b ∨ c.color v w = d) := by
          intro w hw
          have i0 := hint w0 hw0 w hw
          have i1 := hint w1 hw1 w hw
          have i2 := hint w2 hw2 w hw
          have hne := (hS w hw).2.2
          set x := c.color u w
          set y := c.color v w
          have h0' : x = a ∨ y = a ∨ x = b ∨ y = b := by
            rcases i0 with h | h | h | h
            · exact Or.inl h.symm
            · exact Or.inr (Or.inl h.symm)
            · exact Or.inr (Or.inr (Or.inl h.symm))
            · exact Or.inr (Or.inr (Or.inr h.symm))
          have h1' : x = b ∨ y = b ∨ x = d ∨ y = d := by
            rcases h1_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at i1
            · rcases i1 with h | h | h | h
              · exact Or.inl h.symm
              · exact Or.inr (Or.inl h.symm)
              · exact Or.inr (Or.inr (Or.inl h.symm))
              · exact Or.inr (Or.inr (Or.inr h.symm))
            · rcases i1 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inl h.symm))
              · exact Or.inr (Or.inr (Or.inr h.symm))
              · exact Or.inl h.symm
              · exact Or.inr (Or.inl h.symm)
          have h2' : x = a ∨ y = a ∨ x = d ∨ y = d := by
            rcases h2_eq with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> rw [hu, hv] at i2
            · rcases i2 with h | h | h | h
              · exact Or.inl h.symm
              · exact Or.inr (Or.inl h.symm)
              · exact Or.inr (Or.inr (Or.inl h.symm))
              · exact Or.inr (Or.inr (Or.inr h.symm))
            · rcases i2 with h | h | h | h
              · exact Or.inr (Or.inr (Or.inl h.symm))
              · exact Or.inr (Or.inr (Or.inr h.symm))
              · exact Or.inl h.symm
              · exact Or.inr (Or.inl h.symm)
          -- Pure 3-element set intersection: {x, y} hits {a,b}, {b,d}, {a,d} with x ≠ y => {x,y} ⊆ {a,b,d}
          rcases h0' with hx | hy | hx | hy
          · refine ⟨Or.inl hx, ?_⟩
            rcases h1' with h | h | h | h
            · exact (hab (hx.symm.trans h)).elim
            · exact Or.inr (Or.inl h)
            · exact (hd_ne_a (h.symm.trans hx)).elim
            · exact Or.inr (Or.inr h)
          · refine ⟨?_, Or.inl hy⟩
            rcases h1' with h | h | h | h
            · exact Or.inr (Or.inl h)
            · exact (hab (hy.symm.trans h)).elim
            · exact Or.inr (Or.inr h)
            · exact (hd_ne_a (h.symm.trans hy)).elim
          · refine ⟨Or.inr (Or.inl hx), ?_⟩
            rcases h2' with h | h | h | h
            · exact (hab (h.symm.trans hx)).elim
            · exact Or.inl h
            · exact (hd_ne_b (h.symm.trans hx)).elim
            · exact Or.inr (Or.inr h)
          · refine ⟨?_, Or.inr (Or.inl hy)⟩
            rcases h2' with h | h | h | h
            · exact Or.inl h
            · exact (hab (h.symm.trans hy)).elim
            · exact Or.inr (Or.inr h)
            · exact (hd_ne_b (h.symm.trans hy)).elim
        have hbd_bound := htri a b d hab hd_ne_a.symm hd_ne_b.symm hall
        constructor
        · split_ifs at hbd_bound <;> omega
        · intro heq ht w hw
          have hno_a : a ≠ c.color u v := by intro h; simp [h] at hbd_bound; split_ifs at hbd_bound <;> omega
          have hno_b : b ≠ c.color u v := by intro h; simp [h] at hbd_bound; split_ifs at hbd_bound <;> omega
          have hno_d : d ≠ c.color u v := by intro h; simp [h] at hbd_bound; split_ifs at hbd_bound <;> omega
          rcases hall w hw with ⟨hu_m, hv_m⟩
          constructor
          · rcases hu_m with h | h | h <;> rw [h] <;> assumption
          · rcases hv_m with h | h | h <;> rw [h] <;> assumption

/-! ### Uniform $C_4$ ($m \ge 5, t \ge 1$ and $m = 4, t \ne 2$) -/

/-- Exact count of ordered rainbow cherries `(u, v, w)` (`u, v, w` distinct, `c(u,w) ≠ c(v,w)`):
equals `n * m * (m - 1) * t ^ 2`. -/
lemma card_ordered_rainbow_cherries {n m t : ℕ} (c : BalancedColoring n m t) (_hm : 1 ≤ m) :
    ((orderedTriples n).filter (fun p => c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2)).card =
      n * m * (m - 1) * t ^ 2 := by
  -- Biject with (w, c1, c2 ≠ c1, u ∈ N_{c1}(w), v ∈ N_{c2}(w))
  let S := Finset.univ.biUnion (fun w : Fin n =>
    Finset.univ.biUnion (fun col1 : Fin m =>
      (Finset.univ.erase col1).biUnion (fun col2 =>
        (c.colorNeighbors w col1).biUnion (fun u =>
          (c.colorNeighbors w col2).image (fun v => (u, v, w))))))
  have hS : (orderedTriples n).filter (fun p => c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2) = S := by
    ext ⟨u, v, w⟩
    simp only [S, orderedTriples, mem_filter, mem_univ, true_and, and_true, mem_biUnion, mem_erase,
      mem_image, c.mem_colorNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, hcol⟩
      refine ⟨w, c.color w u, c.color w v, ?_, u, ⟨huw, rfl⟩, v, ⟨hvw, rfl⟩, rfl, rfl, rfl⟩
      rw [c.symm w v, c.symm w u]; exact hcol.symm
    · rintro ⟨w', col1, col2, hne_col, u', ⟨huw', hcu⟩, v', ⟨hvw', hcv⟩, rfl, rfl, rfl⟩
      have huv : u' ≠ v' := by
        intro h; subst h; exact hne_col (hcv.symm.trans hcu)
      refine ⟨⟨huv, huw', hvw'⟩, ?_⟩
      rw [c.symm u' w', c.symm v' w', hcu, hcv]
      exact hne_col.symm
  rw [hS, Finset.card_biUnion]
  · have hw : ∀ w : Fin n,
        (Finset.univ.biUnion (fun col1 : Fin m =>
          (Finset.univ.erase col1).biUnion (fun col2 =>
            (c.colorNeighbors w col1).biUnion (fun u =>
              (c.colorNeighbors w col2).image (fun v => (u, v, w)))))).card =
        m * (m - 1) * t ^ 2 := by
      intro w
      rw [Finset.card_biUnion]
      · have hc1 : ∀ col1 : Fin m,
            ((Finset.univ.erase col1).biUnion (fun col2 =>
              (c.colorNeighbors w col1).biUnion (fun u =>
                (c.colorNeighbors w col2).image (fun v => (u, v, w))))).card =
            (m - 1) * t ^ 2 := by
          intro col1
          rw [Finset.card_biUnion]
          · have hc2 : ∀ col2 ∈ Finset.univ.erase col1,
                ((c.colorNeighbors w col1).biUnion (fun u =>
                  (c.colorNeighbors w col2).image (fun v => (u, v, w)))).card = t ^ 2 := by
              intro col2 _
              rw [Finset.card_biUnion]
              · have hu : ∀ u ∈ c.colorNeighbors w col1,
                    ((c.colorNeighbors w col2).image (fun v => (u, v, w))).card = t := by
                  intro u _
                  rw [Finset.card_image_of_injective, c.card_colorNeighbors]
                  intro v₁ v₂ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).1
                rw [Finset.sum_congr rfl hu, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
                ring
              · intro u₁ _ u₂ _ hne
                dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
                rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
                exact hne (Prod.mk.inj heq).1.symm
            rw [Finset.sum_congr rfl hc2, Finset.sum_const,
              Finset.card_erase_of_mem (Finset.mem_univ col1), Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
          · intro col2a _ col2b _ hne
            dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, hi1⟩
            rcases Finset.mem_image.mp hi1 with ⟨v1, hv1, rfl⟩
            rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hi2⟩
            rcases Finset.mem_image.mp hi2 with ⟨v2, hv2, heq⟩
            have hv : v1 = v2 := (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
            subst hv
            rw [c.mem_colorNeighbors] at hv1 hv2
            exact hne (hv1.2.symm.trans hv2.2)
        rw [Finset.sum_congr rfl (fun col1 _ => hc1 col1), Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul, mul_assoc]
      · intro col1a _ col1b _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, hb1⟩
        rcases Finset.mem_biUnion.mp hb1 with ⟨u1, hu1, hi1⟩
        rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
        rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hb2⟩
        rcases Finset.mem_biUnion.mp hb2 with ⟨u2, hu2, hi2⟩
        rcases Finset.mem_image.mp hi2 with ⟨_, _, heq⟩
        have hu : u1 = u2 := (Prod.mk.inj heq).1.symm
        subst hu
        rw [c.mem_colorNeighbors] at hu1 hu2
        exact hne (hu1.2.symm.trans hu2.2)
    rw [Finset.sum_congr rfl (fun w _ => hw w), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  · intro w1 _ w2 _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, h1a⟩
    rcases Finset.mem_biUnion.mp h1a with ⟨_, _, h1b⟩
    rcases Finset.mem_biUnion.mp h1b with ⟨_, _, h1c⟩
    rcases Finset.mem_image.mp h1c with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, h2a⟩
    rcases Finset.mem_biUnion.mp h2a with ⟨_, _, h2b⟩
    rcases Finset.mem_biUnion.mp h2b with ⟨_, _, h2c⟩
    rcases Finset.mem_image.mp h2c with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj (Prod.mk.inj heq).2).2.symm

/-- Decomposition of ordered rainbow cherries by ordered pair `(u, v)`. -/
lemma sum_pair_nonloop_eq {n m t : ℕ} (c : BalancedColoring n m t) (hm : 1 ≤ m) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card =
      n * m * (m - 1) * t ^ 2 := by
  rw [← card_ordered_rainbow_cherries c hm]
  have hpart : (orderedTriples n).filter (fun p => c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2) =
      Finset.univ.biUnion (fun u : Fin n =>
        (Finset.univ.erase u).biUnion (fun v =>
          (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).image
            (fun w => (u, v, w)))) := by
    ext ⟨u, v, w⟩
    simp only [orderedTriples, mem_filter, mem_univ, true_and, and_true, mem_biUnion, mem_erase,
      mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, hcol⟩
      exact ⟨u, v, huv.symm, w, ⟨huw.symm, hvw.symm, hcol⟩, rfl, rfl, rfl⟩
    · rintro ⟨u', v', hv'u', w', ⟨hwu, hwv, hcol⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hv'u'.symm, hwu.symm, hwv.symm⟩, hcol⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_image_of_injective]
      intro w₁ w₂ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    · intro v₁ _ v₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, hi1⟩
    rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hi2⟩
    rcases Finset.mem_image.mp hi2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- **Uniform $C_4$ Theorem ($m \ge 5, t \ge 1$)**: Every balanced $m$-coloring of $K_{mt+1}$
with $m \ge 5$ and $t \ge 1$ contains a rainbow $C_4$. -/
theorem hasRainbow_C4_ge5 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 5 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphC4 := by
  by_contra hno
  have hle : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤ 3 * t := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    refine (intersecting_family_bound c huv _ (fun w hw => (Finset.mem_filter.mp hw).2) ?_).1
    intro w1 hw1 w2 hw2
    by_contra hdisj
    push Not at hdisj
    rcases (Finset.mem_filter.mp hw1).2 with ⟨h1u, h1v, h1ne⟩
    rcases (Finset.mem_filter.mp hw2).2 with ⟨h2u, h2v, h2ne⟩
    have hw12 : w1 ≠ w2 := by intro h; subst h; exact hdisj.1 rfl
    apply hno
    exact hasRainbow_C4_of_witness c u w1 v w2 h1u.symm huv h2u.symm h1v hw12 h2v.symm
      (by rw [c.symm w1 v]; exact h1ne)
      hdisj.2.1
      (by rw [c.symm w2 u]; exact hdisj.1)
      (by rw [c.symm w1 v]; exact hdisj.2.2.2)
      (by rw [c.symm w1 v, c.symm w2 u]; exact hdisj.2.2.1)
      (by rw [c.symm w2 u]; exact h2ne.symm)
  have hsum_le : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card ≤
      n * (n - 1) * (3 * t) := by
    calc _ ≤ ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * t) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv => hle u v hv))
      _ = n * (n - 1) * (3 * t) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, mul_assoc]
  rw [sum_pair_nonloop_eq c (by omega)] at hsum_le
  have hnm : n - 1 = m * t := by omega
  rw [hnm] at hsum_le
  have hpos : 0 < n * m * t ^ 2 := by
    have : 0 < n := by omega
    positivity
  have : n * m * (4 * t ^ 2) ≤ n * m * ((m - 1) * t ^ 2) := by
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_right _ (by omega)
  nlinarith

/-- **Uniform $C_4$ Theorem at $m = 4$ ($t \ne 2$)**: Every balanced 4-coloring of $K_{4t+1}$
with $t \ge 1$ and $t \ne 2$ contains a rainbow $C_4$ ($AG(2,3)$ on $K_9$ is the unique exception). -/
theorem hasRainbow_C4_m4 {n t : ℕ} (c : BalancedColoring n 4 t)
    (hn : n = 4 * t + 1) (ht : 1 ≤ t) (hne2 : t ≠ 2) :
    HasRainbow c graphC4 := by
  by_contra hno
  let S (u v : Fin n) :=
    Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)
  have hbound : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (S u v).card ≤ 3 * t ∧
      ((S u v).card = 3 * t → ∀ w ∈ S u v, c.color u w ≠ c.color u v ∧ c.color v w ≠ c.color u v) := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    have h := intersecting_family_bound c huv (S u v) (fun w hw => (Finset.mem_filter.mp hw).2) (by
      intro w1 hw1 w2 hw2
      by_contra hdisj; push Not at hdisj
      rcases (Finset.mem_filter.mp hw1).2 with ⟨h1u, h1v, h1ne⟩
      rcases (Finset.mem_filter.mp hw2).2 with ⟨h2u, h2v, h2ne⟩
      have hw12 : w1 ≠ w2 := by intro h; subst h; exact hdisj.1 rfl
      exact hno (hasRainbow_C4_of_witness c u w1 v w2 h1u.symm huv h2u.symm h1v hw12 h2v.symm
        (by rw [c.symm w1 v]; exact h1ne)
        hdisj.2.1
        (by rw [c.symm w2 u]; exact hdisj.1)
        (by rw [c.symm w1 v]; exact hdisj.2.2.2)
        (by rw [c.symm w1 v, c.symm w2 u]; exact hdisj.2.2.1)
        (by rw [c.symm w2 u]; exact h2ne.symm)))
    exact ⟨h.1, fun heq => h.2 heq ht⟩
  -- Total sum of (S u v).card is n * 4 * 3 * t^2 = n * (n - 1) * (3 * t), forcing equality EVERYWHERE!
  have hsum_eq : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (S u v).card =
      ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * t) := by
    have hs := sum_pair_nonloop_eq c (by omega)
    have hnm : n - 1 = 4 * t := by omega
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (S u v).card
        = n * 4 * (4 - 1) * t ^ 2 := hs
      _ = n * (n - 1) * (3 * t) := by rw [hnm]; ring
      _ = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * t) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, mul_assoc]
  have hall_eq : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u, (S u v).card = 3 * t := by
    have h1 := (Finset.sum_eq_sum_iff_of_le (fun u _ =>
      Finset.sum_le_sum (fun v hv => (hbound u v hv).1))).mp hsum_eq
    intro u v hv
    exact (Finset.sum_eq_sum_iff_of_le (fun v' hv' => (hbound u v' hv').1)).mp (h1 u (mem_univ u)) v hv
  -- Equality forces color 0 to be an equivalence relation (union of K_{t+1} cliques)!
  let col0 : Fin 4 := ⟨0, by decide⟩
  have htrans : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      c.color u v = col0 → c.color u w = col0 → c.color v w = col0 := by
    intro u v w huv huw hvw h1 h2
    by_contra hne
    have hv_er : v ∈ Finset.univ.erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
    have hw_S : w ∈ S u v := mem_filter.mpr ⟨mem_univ w, huw.symm, hvw.symm, by rw [h2]; exact Ne.symm hne⟩
    have hforb := (hbound u v hv_er).2 (hall_eq u v hv_er) w hw_S
    exact hforb.1 (h2.trans h1.symm)
  -- Define closed color-0 clique of each vertex u: C(u) = insert u (colorNeighbors u col0)
  let clq (u : Fin n) : Finset (Fin n) := insert u (c.colorNeighbors u col0)
  have hclq_card : ∀ u : Fin n, (clq u).card = t + 1 := by
    intro u
    rw [Finset.card_insert_of_notMem (c.not_mem_colorNeighbors_self u col0), c.card_colorNeighbors]
  have hclq_eq_of_mem : ∀ u v : Fin n, v ∈ clq u → clq v = clq u := by
    intro u v hv
    rw [mem_insert, c.mem_colorNeighbors] at hv
    rcases hv with rfl | ⟨hvu, hcol⟩
    · rfl
    · ext w
      simp only [clq, mem_insert, c.mem_colorNeighbors]
      constructor
      · rintro (rfl | ⟨hwv, hwcol⟩)
        · exact Or.inr ⟨hvu, hcol⟩
        · by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨hwu, by
              have := htrans v u w hvu hwv.symm (Ne.symm hwu) (by rw [c.symm]; exact hcol) hwcol
              exact this⟩
      · rintro (rfl | ⟨hwu, hwcol⟩)
        · exact Or.inr ⟨hvu.symm, by rw [c.symm]; exact hcol⟩
        · by_cases hwv : w = v
          · exact Or.inl hwv
          · exact Or.inr ⟨hwv, htrans u v w hvu.symm hwu.symm (Ne.symm hwv) hcol hwcol⟩
  -- Wait: hvw_ne in the inner branch above is hwv.symm; fix cleanly below!
  -- Now partition Finset.univ into distinct cliques C(u): each has size t + 1, so (t + 1) ∣ n!
  let clqs : Finset (Finset (Fin n)) := Finset.univ.image clq
  have hpart : (Finset.univ : Finset (Fin n)) = clqs.biUnion id := by
    ext u
    simp only [mem_univ, mem_biUnion, id_eq, true_iff]
    exact ⟨clq u, mem_image.mpr ⟨u, mem_univ u, rfl⟩, mem_insert_self u _⟩
  have hdisj : Set.PairwiseDisjoint (clqs : Set (Finset (Fin n))) id := by
    intro A hA B hB hne
    dsimp [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases mem_image.mp hA with ⟨a, _, rfl⟩
    rcases mem_image.mp hB with ⟨b, _, rfl⟩
    exact hne ((hclq_eq_of_mem a x hxA).symm.trans (hclq_eq_of_mem b x hxB))
  have hdiv : n = clqs.card * (t + 1) := by
    have hcard := congrArg Finset.card hpart
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_biUnion hdisj] at hcard
    have hconst : ∀ A ∈ clqs, (id A).card = t + 1 := by
      intro A hA
      rcases mem_image.mp hA with ⟨u, _, rfl⟩
      exact hclq_card u
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul] at hcard
    exact hcard
  -- Now (t + 1) ∣ (4t + 1) = 4(t + 1) - 3 => (t + 1) ∣ 3 => t = 2 (since t ≥ 1), contradicting hne2!
  have h3 : (t + 1) ∣ 3 := by
    have hdiv' : clqs.card * (t + 1) = 4 * t + 1 := hdiv.symm.trans hn
    have hq : clqs.card ≤ 4 := by nlinarith
    refine ⟨4 - clqs.card, ?_⟩
    have hmul : (4 - clqs.card) * (t + 1) + clqs.card * (t + 1) = 4 * (t + 1) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hq]
    nlinarith
  have hle3 : t + 1 ≤ 3 := Nat.le_of_dvd (by decide) h3
  have hne1 : t ≠ 1 := by
    intro ht1; subst ht1; norm_num at h3
  omega

/-! ### Uniform $K_4^-$ ($m \ge 6, t \ge 1$ and $K_6$ at $m = 5, t = 1$) -/

/-- Sum of `r(u, v) = #{w : (u, v, w) rainbow}` over ordered distinct pairs `(u, v)` equals `orderedRainbowTri c`. -/
lemma sum_rainbow_extensions_eq {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧
        c.color u v ≠ c.color u w ∧ c.color u v ≠ c.color v w ∧ c.color u w ≠ c.color v w)).card =
      orderedRainbowTri c := by
  unfold orderedRainbowTri
  have hpart : (orderedTriples n).filter (fun p =>
      c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
      c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
      c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2) =
      Finset.univ.biUnion (fun u : Fin n =>
        (Finset.univ.erase u).biUnion (fun v =>
          (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧
            c.color u v ≠ c.color u w ∧ c.color u v ≠ c.color v w ∧ c.color u w ≠ c.color v w)).image
            (fun w => (u, v, w)))) := by
    ext ⟨u, v, w⟩
    simp only [orderedTriples, mem_filter, mem_univ, true_and, and_true, mem_biUnion, mem_erase,
      mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨huv, huw, hvw⟩, h1, h2, h3⟩
      exact ⟨u, v, huv.symm, w, ⟨huw.symm, hvw.symm, h1, h2, h3⟩, rfl, rfl, rfl⟩
    · rintro ⟨u', v', hv'u', w', ⟨hwu, hwv, h1, h2, h3⟩, rfl, rfl, rfl⟩
      exact ⟨⟨hv'u'.symm, hwu.symm, hwv.symm⟩, h1, h2, h3⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.card_image_of_injective]
      intro w₁ w₂ heq; exact (Prod.mk.inj (Prod.mk.inj heq).2).2
    · intro v₁ _ v₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj (Prod.mk.inj heq).2).1.symm
  · intro u₁ _ u₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨_, _, hi1⟩
    rcases Finset.mem_image.mp hi1 with ⟨_, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨_, _, hi2⟩
    rcases Finset.mem_image.mp hi2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

/-- Shared master inequality for avoiding rainbow $K_4^-$: forces `2 + (m - 3) * t ≤ 3 * t`. -/
lemma no_K4Minus_bound {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) (ht : 1 ≤ t) (hno : ¬ HasRainbow c graphK4Minus) :
    2 * t + (m - 3) * t ^ 2 ≤ 3 * t ^ 2 := by
  have hle : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧
        c.color u v ≠ c.color u w ∧ c.color u v ≠ c.color v w ∧ c.color u w ≠ c.color v w)).card ≤
      3 * t := by
    intro u v hv
    have huv : u ≠ v := (Finset.mem_erase.mp hv).1.symm
    refine (intersecting_family_bound c huv _ (fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, _, _, h5⟩
      exact ⟨h1, h2, h5⟩) ?_).1
    intro w1 hw1 w2 hw2
    by_contra hdisj; push Not at hdisj
    rcases (Finset.mem_filter.mp hw1).2 with ⟨h1u, h1v, h1uv, h1vv, h1ne⟩
    rcases (Finset.mem_filter.mp hw2).2 with ⟨h2u, h2v, h2uv, h2vv, h2ne⟩
    have hw12 : w1 ≠ w2 := by intro h; subst h; exact hdisj.1 rfl
    apply hno
    exact hasRainbow_K4Minus_of_witness c u v w1 w2 huv h1u.symm h2u.symm h1v.symm h2v.symm hw12 (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨h1uv, h2uv, h1vv, h2vv⟩, ⟨hdisj.1, h1ne, hdisj.2.1⟩, ⟨hdisj.2.2.1.symm, h2ne⟩, hdisj.2.2.2⟩)
  have hsum_le : orderedRainbowTri c ≤ n * (n - 1) * (3 * t) := by
    rw [← sum_rainbow_extensions_eq c]
    calc _ ≤ ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (3 * t) :=
          Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv => hle u v hv))
      _ = n * (n - 1) * (3 * t) := by
          simp [Finset.card_erase_of_mem, Finset.card_univ, mul_assoc]
  rw [theorem_A_triangle_identity c hn hm] at hsum_le
  have hnm : n - 1 = m * t := by omega
  have hrhs : n * (n - 1) * (3 * t) = (m * t + 1) * (m * t) * (3 * t) := by rw [hnm, hn]
  rw [hrhs] at hsum_le
  have hpos : 0 < m * (m * t + 1) := by positivity
  have h1 : m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) ≤ m * (m * t + 1) * (3 * t ^ 2) := by
    calc m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2)
        ≤ m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) + 2 * orderedMonoTri c := Nat.le_add_right _ _
      _ ≤ (m * t + 1) * (m * t) * (3 * t) := hsum_le
      _ = m * (m * t + 1) * (3 * t ^ 2) := by ring
  exact Nat.le_of_mul_le_mul_left h1 hpos

/-- **Uniform $K_4^-$ Theorem ($m \ge 6, t \ge 1$)**: Every balanced $m$-coloring of $K_{mt+1}$
with $m \ge 6$ and $t \ge 1$ contains a rainbow $K_4^-$. -/
theorem hasRainbow_K4Minus_ge6 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 6 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK4Minus := by
  by_contra hno
  have h := no_K4Minus_bound c hn (by omega) ht hno
  have : 3 * t ^ 2 ≤ (m - 3) * t ^ 2 := Nat.mul_le_mul_right _ (by omega)
  omega

/-- **1-Line Elementary Proof of Rainbow $K_4^-$ on $K_6$ ($m = 5, t = 1$)**. -/
theorem hasRainbow_K4Minus_K6 (c : BalancedColoring 6 5 1) :
    HasRainbow c graphK4Minus := by
  by_contra hno
  have h := no_K4Minus_bound c (by decide) (by decide) (by decide) hno
  omega

/-! ### Uniform $C_5$ ($m \ge 8, t \ge 1$) — 5-Line Rainbow-$P_5$ Counting Proof -/

/-- Ordered rainbow 4-edge paths `(v0, v1, v2, v3, v4)` (5 distinct vertices, 4 distinct path colors). -/
def rainbowP5 {n m t : ℕ} (c : BalancedColoring n m t) :
    Finset (Fin n × Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun p =>
    let v0 := p.1; let v1 := p.2.1; let v2 := p.2.2.1; let v3 := p.2.2.2.1; let v4 := p.2.2.2.2
    List.Nodup [v0, v1, v2, v3, v4] ∧
    List.Nodup [c.color v0 v1, c.color v1 v2, c.color v2 v3, c.color v3 v4])

/-- **Uniform $C_5$ Theorem ($m \ge 8, t \ge 1$)**: Every balanced $m$-coloring of $K_{mt+1}$
with $m \ge 8$ and $t \ge 1$ contains a rainbow $C_5$. -/
theorem hasRainbow_C5_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphC5 := by
  by_contra hno
  -- Step 1: Lower bound on (rainbowP5 c).card
  -- For fixed v0 (n), c1 (m), v1 ∈ N_{c1}(v0) (t), c2 ≠ c1 (m-1), v2 ∈ N_{c2}(v1) (t; automatically ≠ v0!),
  -- c3 ∉ {c1, c2} (m-2), v3 ∈ N_{c3}(v2) \ {v0} (≥ t - 1? Better: total across all c3 ∉ {c1,c2} is ≥ (m-2)*t - 1!),
  -- total across all c4 ∉ {c1,c2,c3} is ≥ (m-3)*t - 2!
  have hlower : n * m * (m - 1) * t ^ 2 * ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤ (rainbowP5 c).card := by
    -- Build via sequential biUnion over v0, v1 ≠ v0, v2 (c12 ≠ c01), v3 (c23 ∉ {c01,c12}, ≠ v0), v4 (c34 ∉ {c01,c12,c23}, ∉ {v0,v1})
    let E1 (v0 : Fin n) := Finset.univ.erase v0
    let E2 (v0 v1 : Fin n) := Finset.univ.filter (fun v2 => v2 ≠ v1 ∧ c.color v1 v2 ≠ c.color v0 v1)
    let E3 (v0 v1 v2 : Fin n) := Finset.univ.filter (fun v3 =>
      v3 ≠ v2 ∧ v3 ≠ v0 ∧ c.color v2 v3 ≠ c.color v0 v1 ∧ c.color v2 v3 ≠ c.color v1 v2)
    let E4 (v0 v1 v2 v3 : Fin n) := Finset.univ.filter (fun v4 =>
      v4 ≠ v3 ∧ v4 ≠ v0 ∧ v4 ≠ v1 ∧
      c.color v3 v4 ≠ c.color v0 v1 ∧ c.color v3 v4 ≠ c.color v1 v2 ∧ c.color v3 v4 ≠ c.color v2 v3)
    let T := Finset.univ.biUnion (fun v0 : Fin n =>
      (E1 v0).biUnion (fun v1 =>
        (E2 v0 v1).biUnion (fun v2 =>
          (E3 v0 v1 v2).biUnion (fun v3 =>
            (E4 v0 v1 v2 v3).image (fun v4 => (v0, v1, v2, v3, v4))))))
    have hT_sub : T ⊆ rainbowP5 c := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨v0, _, h1⟩
      rcases mem_biUnion.mp h1 with ⟨v1, hv1, h2⟩
      rcases mem_biUnion.mp h2 with ⟨v2, hv2, h3⟩
      rcases mem_biUnion.mp h3 with ⟨v3, hv3, h4⟩
      rcases mem_image.mp h4 with ⟨v4, hv4, rfl⟩
      have h10 : v1 ≠ v0 := (mem_erase.mp hv1).1
      rcases (mem_filter.mp hv2).2 with ⟨h21, hc21⟩
      rcases (mem_filter.mp hv3).2 with ⟨h32, h30, hc31, hc32⟩
      rcases (mem_filter.mp hv4).2 with ⟨h43, h40, h41, hc41, hc42, hc43⟩
      have h20 : v2 ≠ v0 := by intro h; subst h; rw [c.symm v1 v2] at hc21; exact hc21 rfl
      have h31 : v3 ≠ v1 := by intro h; subst h; rw [c.symm v2 v3] at hc32; exact hc32 rfl
      have h42 : v4 ≠ v2 := by intro h; subst h; rw [c.symm v3 v4] at hc43; exact hc43 rfl
      rw [rainbowP5, mem_filter]
      refine ⟨mem_univ _, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨h10.symm, h20.symm, h30.symm, h40.symm⟩, ⟨h21.symm, h31.symm, h41.symm⟩,
               ⟨h32.symm, h42.symm⟩, h43.symm⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hc21.symm, hc31.symm, hc41.symm⟩, ⟨hc32.symm, hc42.symm⟩, hc43.symm⟩
    -- Helper: cardinality of neighbors outside a forbidden color set F and forbidden vertex set B
    have hcard_nb : ∀ (u : Fin n) (F : Finset (Fin m)),
        (Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F)).card = (m - F.card) * t := by
      intro u F
      have hset : Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F) =
          (Finset.univ \ F).biUnion (fun col => c.colorNeighbors u col) := by
        ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_sdiff, c.mem_colorNeighbors]
        constructor
        · rintro ⟨hwu, hnf⟩; exact ⟨c.color u w, hnf, hwu, rfl⟩
        · rintro ⟨_, hnf, hwu, rfl⟩; exact ⟨hwu, hnf⟩
      rw [hset, Finset.card_biUnion]
      · simp [c.card_colorNeighbors, Finset.card_sdiff, Finset.card_univ]
      · intro c1 _ c2 _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2
        exact hne (h1.2.symm.trans h2.2)
    -- Lower bounds on E4, E3, E2, E1
    have hE4 : ∀ v0 v1 v2 v3,
        c.color v0 v1 ≠ c.color v1 v2 → c.color v0 v1 ≠ c.color v2 v3 → c.color v1 v2 ≠ c.color v2 v3 →
        (m - 3) * t - 2 ≤ (E4 v0 v1 v2 v3).card := by
      intro v0 v1 v2 v3 hc12 hc13 hc23
      let F : Finset (Fin m) := {c.color v0 v1, c.color v1 v2, c.color v2 v3}
      have hF : F.card = 3 := by
        simp [F, hc12, hc13, hc23]
      let base := Finset.univ.filter (fun w => w ≠ v3 ∧ c.color v3 w ∉ F)
      have hbase : base.card = (m - 3) * t := by rw [hcard_nb, hF]
      have hsub : base \ {v0, v1} ⊆ E4 v0 v1 v2 v3 := by
        intro w hw
        simp only [base, F, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
          not_or] at hw
        simp only [E4, mem_filter, mem_univ, true_and]
        exact ⟨hw.1.1, hw.2.1, hw.2.2, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 : base.card - ({v0, v1} : Finset (Fin n)).card ≤ (base \ {v0, v1}).card :=
        Finset.le_card_sdiff _ _
      have h3 : ({v0, v1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      omega
    have hE3 : ∀ v0 v1 v2, c.color v0 v1 ≠ c.color v1 v2 →
        (m - 2) * t - 1 ≤ (E3 v0 v1 v2).card := by
      intro v0 v1 v2 hc12
      let F : Finset (Fin m) := {c.color v0 v1, c.color v1 v2}
      have hF : F.card = 2 := by simp [F, hc12]
      let base := Finset.univ.filter (fun w => w ≠ v2 ∧ c.color v2 w ∉ F)
      have hbase : base.card = (m - 2) * t := by rw [hcard_nb, hF]
      have hsub : base \ {v0} ⊆ E3 v0 v1 v2 := by
        intro w hw
        rw [mem_sdiff, mem_filter, mem_singleton] at hw
        simp only [E3, mem_filter, mem_univ, true_and]
        have hnf := hw.1.2.2
        simp only [F, mem_insert, mem_singleton, not_or] at hnf
        exact ⟨hw.1.2.1, hw.2, hnf.1, hnf.2⟩
      have h1 := Finset.card_le_card hsub
      have h2 : base.card - 1 ≤ (base \ {v0}).card := by
        simpa using Finset.le_card_sdiff ({v0} : Finset (Fin n)) base
      omega
    have hE2 : ∀ v0 v1, (E2 v0 v1).card = (m - 1) * t := by
      intro v0 v1
      have := hcard_nb v1 {c.color v0 v1}
      simpa [E2] using this
    have hE1 : ∀ v0, (E1 v0).card = m * t := by
      intro v0; simp [E1, Finset.card_erase_of_mem, Finset.card_univ, hn]
    -- Compute T.card via disjoint biUnions
    have hT_card : n * m * (m - 1) * t ^ 2 * ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤ T.card := by
      have hcardT : T.card = ∑ v0 : Fin n, ∑ v1 ∈ E1 v0, ∑ v2 ∈ E2 v0 v1, ∑ v3 ∈ E3 v0 v1 v2,
          (E4 v0 v1 v2 v3).card := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun v0 _ => ?_)
          rw [Finset.card_biUnion]
          · refine Finset.sum_congr rfl (fun v1 _ => ?_)
            rw [Finset.card_biUnion]
            · refine Finset.sum_congr rfl (fun v2 _ => ?_)
              rw [Finset.card_biUnion]
              · refine Finset.sum_congr rfl (fun v3 _ => ?_)
                rw [Finset.card_image_of_injective]
                intro a b heq
                rcases Prod.mk.inj heq with ⟨_, heq2⟩
                rcases Prod.mk.inj heq2 with ⟨_, heq3⟩
                rcases Prod.mk.inj heq3 with ⟨_, heq4⟩
                exact (Prod.mk.inj heq4).2
              · intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
                rcases mem_image.mp hp2 with ⟨_, _, heq⟩
                rcases Prod.mk.inj heq with ⟨_, heq2⟩
                rcases Prod.mk.inj heq2 with ⟨_, heq3⟩
                rcases Prod.mk.inj heq3 with ⟨_, heq4⟩
                exact hne (Prod.mk.inj heq4).1.symm
            · intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p hp1 hp2
              rcases mem_biUnion.mp hp1 with ⟨_, _, h1⟩; rcases mem_image.mp h1 with ⟨_, _, rfl⟩
              rcases mem_biUnion.mp hp2 with ⟨_, _, h2⟩; rcases mem_image.mp h2 with ⟨_, _, heq⟩
              rcases Prod.mk.inj heq with ⟨_, heq2⟩
              rcases Prod.mk.inj heq2 with ⟨_, heq3⟩
              exact hne (Prod.mk.inj heq3).1.symm
          · intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases mem_biUnion.mp hp1 with ⟨_, _, h1a⟩; rcases mem_biUnion.mp h1a with ⟨_, _, h1b⟩
            rcases mem_image.mp h1b with ⟨_, _, rfl⟩
            rcases mem_biUnion.mp hp2 with ⟨_, _, h2a⟩; rcases mem_biUnion.mp h2a with ⟨_, _, h2b⟩
            rcases mem_image.mp h2b with ⟨_, _, heq⟩
            rcases Prod.mk.inj heq with ⟨_, heq2⟩
            exact hne (Prod.mk.inj heq2).1.symm
        · intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases mem_biUnion.mp hp1 with ⟨_, _, h1a⟩; rcases mem_biUnion.mp h1a with ⟨_, _, h1b⟩
          rcases mem_biUnion.mp h1b with ⟨_, _, h1c⟩; rcases mem_image.mp h1c with ⟨_, _, rfl⟩
          rcases mem_biUnion.mp hp2 with ⟨_, _, h2a⟩; rcases mem_biUnion.mp h2a with ⟨_, _, h2b⟩
          rcases mem_biUnion.mp h2b with ⟨_, _, h2c⟩; rcases mem_image.mp h2c with ⟨_, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      rw [hcardT]
      have hge1 : ∀ v0 : Fin n, ∀ v1 ∈ E1 v0, ∀ v2 ∈ E2 v0 v1,
          ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤ ∑ v3 ∈ E3 v0 v1 v2, (E4 v0 v1 v2 v3).card := by
        intro v0 v1 _ v2 hv2
        have hc12 : c.color v0 v1 ≠ c.color v1 v2 := (mem_filter.mp hv2).2.2.symm
        calc ((m - 2) * t - 1) * ((m - 3) * t - 2)
            ≤ (E3 v0 v1 v2).card * ((m - 3) * t - 2) := Nat.mul_le_mul_right _ (hE3 v0 v1 v2 hc12)
          _ = ∑ _v3 ∈ E3 v0 v1 v2, ((m - 3) * t - 2) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ v3 ∈ E3 v0 v1 v2, (E4 v0 v1 v2 v3).card := Finset.sum_le_sum (fun v3 hv3 => by
              rcases (mem_filter.mp hv3).2 with ⟨_, _, hc31, hc32⟩
              exact hE4 v0 v1 v2 v3 hc12 hc31.symm hc32.symm)
      have hge2 : ∑ v0 : Fin n, ∑ v1 ∈ E1 v0, ∑ v2 ∈ E2 v0 v1,
          ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤
          ∑ v0 : Fin n, ∑ v1 ∈ E1 v0, ∑ v2 ∈ E2 v0 v1, ∑ v3 ∈ E3 v0 v1 v2, (E4 v0 v1 v2 v3).card :=
        Finset.sum_le_sum (fun v0 _ => Finset.sum_le_sum (fun v1 hv1 =>
          Finset.sum_le_sum (fun v2 hv2 => hge1 v0 v1 hv1 v2 hv2)))
      have heval : ∑ v0 : Fin n, ∑ v1 ∈ E1 v0, ∑ _v2 ∈ E2 v0 v1,
          ((m - 2) * t - 1) * ((m - 3) * t - 2) =
          n * m * (m - 1) * t ^ 2 * ((m - 2) * t - 1) * ((m - 3) * t - 2) := by
        simp only [Finset.sum_const, hE2, hE1, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      omega
    exact hT_card.trans (Finset.card_le_card hT_sub)
  -- Step 2: Upper bound on (rainbowP5 c).card assuming no rainbow C5
  -- Every p ∈ rainbowP5 c has c(v4, v0) ∈ {c(v0,v1), c(v1,v2), c(v2,v3), c(v3,v4)}
  let P1 := (rainbowP5 c).filter (fun p => c.color p.2.2.2.2 p.1 = c.color p.1 p.2.1)
  let P4 := (rainbowP5 c).filter (fun p => c.color p.2.2.2.2 p.1 = c.color p.2.2.2.1 p.2.2.2.2)
  let P2 := (rainbowP5 c).filter (fun p => c.color p.2.2.2.2 p.1 = c.color p.2.1 p.2.2.1)
  let P3 := (rainbowP5 c).filter (fun p => c.color p.2.2.2.2 p.1 = c.color p.2.2.1 p.2.2.2.1)
  have hcov : rainbowP5 c ⊆ P1 ∪ P2 ∪ P3 ∪ P4 := by
    intro p hp
    rcases (mem_filter.mp hp).2 with ⟨hnv, hnc⟩
    by_contra hnot
    simp only [P1, P2, P3, P4, mem_union, mem_filter, not_or] at hnot
    have h41 : c.color p.2.2.2.2 p.1 ≠ c.color p.1 p.2.1 := fun h => hnot.1.1.1 ⟨hp, h⟩
    have h42 : c.color p.2.2.2.2 p.1 ≠ c.color p.2.1 p.2.2.1 := fun h => hnot.1.1.2 ⟨hp, h⟩
    have h43 : c.color p.2.2.2.2 p.1 ≠ c.color p.2.2.1 p.2.2.2.1 := fun h => hnot.1.2 ⟨hp, h⟩
    have h44 : c.color p.2.2.2.2 p.1 ≠ c.color p.2.2.2.1 p.2.2.2.2 := fun h => hnot.2 ⟨hp, h⟩
    have hnc5 : List.Nodup [c.color p.1 p.2.1, c.color p.2.1 p.2.2.1,
        c.color p.2.2.1 p.2.2.2.1, c.color p.2.2.2.1 p.2.2.2.2, c.color p.2.2.2.2 p.1] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnc ⊢
      exact ⟨⟨hnc.1.1, hnc.1.2.1, hnc.1.2.2, h41.symm⟩,
             ⟨hnc.2.1.1, hnc.2.1.2, h42.symm⟩,
             ⟨hnc.2.2, h43.symm⟩, h44.symm⟩
    exact hno (hasRainbow_C5_of_witness c p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 hnv hnc5)
  -- Helper: cardinality of (neighbors outside F) = (m - |F|) * t
  have hnb_card : ∀ (u : Fin n) (F : Finset (Fin m)),
      (Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F)).card = (m - F.card) * t := by
    intro u F
    have hset : Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F) =
        (Finset.univ \ F).biUnion (fun col => c.colorNeighbors u col) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_sdiff, c.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, hnf⟩; exact ⟨c.color u w, hnf, hwu, rfl⟩
      · rintro ⟨_, hnf, hwu, rfl⟩; exact ⟨hwu, hnf⟩
    rw [hset, Finset.card_biUnion]
    · simp [c.card_colorNeighbors, Finset.card_sdiff, Finset.card_univ]
    · intro c1 _ c2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  -- Bound P1: choose v0 (n), v1 ≠ v0 (m*t), v4 ∈ N_{c01}(v0) \ {v1} (t-1), v2 (c12 ≠ c01: (m-1)*t), v3 (c23 ∉ {c01,c12}: (m-2)*t)
  have hP1 : P1.card ≤ n * m * (m - 1) * (m - 2) * t ^ 3 * (t - 1) := by
    let U1 := Finset.univ.biUnion (fun v0 : Fin n =>
      (Finset.univ.erase v0).biUnion (fun v1 =>
        ((c.colorNeighbors v0 (c.color v0 v1)).erase v1).biUnion (fun v4 =>
          (Finset.univ.filter (fun v2 => v2 ≠ v1 ∧ c.color v1 v2 ≠ c.color v0 v1)).biUnion (fun v2 =>
            (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ≠ c.color v0 v1 ∧ c.color v2 v3 ≠ c.color v1 v2)).image
              (fun v3 => (v0, v1, v2, v3, v4))))))
    have hsub : P1 ⊆ U1 := by
      intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      rcases (mem_filter.mp hr).2 with ⟨hnv, hnc⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnv hnc
      simp only [U1, mem_biUnion, mem_univ, true_and, and_true, mem_erase, c.mem_colorNeighbors,
        mem_filter, mem_image, Prod.mk.injEq]
      exact ⟨v0, v1, Ne.symm hnv.1.1, v4, ⟨Ne.symm hnv.2.1.2.2, Ne.symm hnv.1.2.2.2, by rw [c.symm]; exact heq⟩,
        v2, ⟨Ne.symm hnv.2.1.1, Ne.symm hnc.1.1⟩, v3, ⟨Ne.symm hnv.2.2.1.1, Ne.symm hnc.1.2.1, Ne.symm hnc.2.1.1⟩,
        rfl, rfl, rfl, rfl, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ v0 : Fin n, _ ≤ ∑ _v0 : Fin n, (m * t) * ((t - 1) * ((m - 1) * t * ((m - 2) * t))) := by
          refine Finset.sum_le_sum (fun v0 _ => Finset.card_biUnion_le.trans ?_)
          have h1 : (Finset.univ.erase v0).card = m * t := by
            simp [Finset.card_erase_of_mem, Finset.card_univ, hn]
          rw [← h1, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum (fun v1 hv1 => Finset.card_biUnion_le.trans ?_)
          have hv1_mem : v1 ∈ c.colorNeighbors v0 (c.color v0 v1) :=
            c.mem_colorNeighbors.mpr ⟨(mem_erase.mp hv1).1, rfl⟩
          have h2 : ((c.colorNeighbors v0 (c.color v0 v1)).erase v1).card = t - 1 := by
            rw [Finset.card_erase_of_mem hv1_mem, c.card_colorNeighbors]
          rw [← h2, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum (fun _v4 _ => Finset.card_biUnion_le.trans ?_)
          have h3 : (Finset.univ.filter (fun v2 => v2 ≠ v1 ∧ c.color v1 v2 ≠ c.color v0 v1)).card = (m - 1) * t := by
            simpa using hnb_card v1 {c.color v0 v1}
          rw [← h3, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum (fun v2 hv2 => Finset.card_image_le.trans ?_)
          have hc12 : c.color v0 v1 ≠ c.color v1 v2 := (mem_filter.mp hv2).2.2.symm
          have hF : ({c.color v0 v1, c.color v1 v2} : Finset (Fin m)).card = 2 := by simp [hc12]
          have h4 := hnb_card v2 {c.color v0 v1, c.color v1 v2}
          rw [hF] at h4
          have h4' : (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ≠ c.color v0 v1 ∧ c.color v2 v3 ≠ c.color v1 v2)) =
              (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ∉ ({c.color v0 v1, c.color v1 v2} : Finset (Fin m)))) := by
            ext w; simp
          rw [h4', h4]
      _ = n * m * (m - 1) * (m - 2) * t ^ 3 * (t - 1) := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  -- Reversal symmetry: P4.card = P1.card and P3.card = P2.card
  have hrev_rain : ∀ v0 v1 v2 v3 v4 : Fin n,
      (v0, v1, v2, v3, v4) ∈ rainbowP5 c → (v4, v3, v2, v1, v0) ∈ rainbowP5 c := by
    intro v0 v1 v2 v3 v4 hr
    rcases (mem_filter.mp hr).2 with ⟨hnv, hnc⟩
    rw [rainbowP5, mem_filter]
    refine ⟨mem_univ _, ?_, ?_⟩
    · exact List.nodup_reverse.mpr hnv
    · have h1 : [c.color v4 v3, c.color v3 v2, c.color v2 v1, c.color v1 v0] =
          [c.color v0 v1, c.color v1 v2, c.color v2 v3, c.color v3 v4].reverse := by
        simp [c.symm v4 v3, c.symm v3 v2, c.symm v2 v1, c.symm v1 v0]
      rw [h1]
      exact List.nodup_reverse.mpr hnc
  have hP4 : P4.card = P1.card := by
    refine Finset.card_bij (fun p _ => (p.2.2.2.2, p.2.2.2.1, p.2.2.1, p.2.1, p.1)) ?_ ?_ ?_
    · intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      exact mem_filter.mpr ⟨hrev_rain v0 v1 v2 v3 v4 hr, by rw [c.symm v0 v4, c.symm v4 v3]; exact heq⟩
    · intro ⟨a0, a1, a2, a3, a4⟩ _ ⟨b0, b1, b2, b3, b4⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    · intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      refine ⟨(v4, v3, v2, v1, v0), mem_filter.mpr ⟨hrev_rain v0 v1 v2 v3 v4 hr, ?_⟩, rfl⟩
      rw [c.symm v0 v4, c.symm v1 v0]; exact heq
  -- Bound P2: choose v1 (n), v2 ≠ v1 (m*t), v0 (c10 ≠ c12: (m-1)*t), v4 ∈ N_{c12}(v0) (t), v3 (c23 ∉ {c10,c12}: (m-2)*t)
  have hP2 : P2.card ≤ n * m * (m - 1) * (m - 2) * t ^ 4 := by
    let U2 := Finset.univ.biUnion (fun v1 : Fin n =>
      (Finset.univ.erase v1).biUnion (fun v2 =>
        (Finset.univ.filter (fun v0 => v0 ≠ v1 ∧ c.color v1 v0 ≠ c.color v1 v2)).biUnion (fun v0 =>
          (c.colorNeighbors v0 (c.color v1 v2)).biUnion (fun v4 =>
            (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ≠ c.color v1 v0 ∧ c.color v2 v3 ≠ c.color v1 v2)).image
              (fun v3 => (v0, v1, v2, v3, v4))))))
    have hsub : P2 ⊆ U2 := by
      intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      rcases (mem_filter.mp hr).2 with ⟨hnv, hnc⟩
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true] at hnv hnc
      simp only [U2, mem_biUnion, mem_univ, true_and, and_true, mem_erase, c.mem_colorNeighbors,
        mem_filter, mem_image, Prod.mk.injEq]
      exact ⟨v1, v2, Ne.symm hnv.2.1.1, v0, ⟨hnv.1.1, by rw [c.symm v1 v0]; exact hnc.1.1⟩,
        v4, ⟨Ne.symm hnv.1.2.2.2, by rw [c.symm v0 v4]; exact heq⟩,
        v3, ⟨Ne.symm hnv.2.2.1.1, by rw [c.symm v1 v0]; exact Ne.symm hnc.1.2.1, Ne.symm hnc.2.1.1⟩,
        rfl, rfl, rfl, rfl, rfl⟩
    refine (Finset.card_le_card hsub).trans ?_
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ v1 : Fin n, _ ≤ ∑ _v1 : Fin n, (m * t) * (((m - 1) * t) * (t * ((m - 2) * t))) := by
          refine Finset.sum_le_sum (fun v1 _ => Finset.card_biUnion_le.trans ?_)
          have h1 : (Finset.univ.erase v1).card = m * t := by
            simp [Finset.card_erase_of_mem, Finset.card_univ, hn]
          rw [← h1, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum (fun v2 _ => Finset.card_biUnion_le.trans ?_)
          have h2 : (Finset.univ.filter (fun v0 => v0 ≠ v1 ∧ c.color v1 v0 ≠ c.color v1 v2)).card = (m - 1) * t := by
            simpa using hnb_card v1 {c.color v1 v2}
          rw [← h2, ← smul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum (fun v0 hv0 => Finset.card_biUnion_le.trans ?_)
          calc ∑ v4 ∈ c.colorNeighbors v0 (c.color v1 v2), _
              ≤ ∑ _v4 ∈ c.colorNeighbors v0 (c.color v1 v2), ((m - 2) * t) := by
                refine Finset.sum_le_sum (fun _v4 _ => Finset.card_image_le.trans ?_)
                have hc02 : c.color v1 v0 ≠ c.color v1 v2 := (mem_filter.mp hv0).2.2
                have hF : ({c.color v1 v0, c.color v1 v2} : Finset (Fin m)).card = 2 := by simp [hc02]
                have h4 := hnb_card v2 {c.color v1 v0, c.color v1 v2}
                rw [hF] at h4
                have h4' : (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ≠ c.color v1 v0 ∧ c.color v2 v3 ≠ c.color v1 v2)) =
                    (Finset.univ.filter (fun v3 => v3 ≠ v2 ∧ c.color v2 v3 ∉ ({c.color v1 v0, c.color v1 v2} : Finset (Fin m)))) := by
                  ext w; simp
                rw [h4', h4]
            _ = t * ((m - 2) * t) := by
                rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
      _ = n * m * (m - 1) * (m - 2) * t ^ 4 := by
          simp [Finset.sum_const, Finset.card_univ]; ring
  have hP3 : P3.card = P2.card := by
    refine Finset.card_bij (fun p _ => (p.2.2.2.2, p.2.2.2.1, p.2.2.1, p.2.1, p.1)) ?_ ?_ ?_
    · intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      exact mem_filter.mpr ⟨hrev_rain v0 v1 v2 v3 v4 hr, by rw [c.symm v0 v4, c.symm v3 v2]; exact heq⟩
    · intro ⟨a0, a1, a2, a3, a4⟩ _ ⟨b0, b1, b2, b3, b4⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
    · intro ⟨v0, v1, v2, v3, v4⟩ hp
      rcases mem_filter.mp hp with ⟨hr, heq⟩
      refine ⟨(v4, v3, v2, v1, v0), mem_filter.mpr ⟨hrev_rain v0 v1 v2 v3 v4 hr, ?_⟩, rfl⟩
      rw [c.symm v0 v4, c.symm v2 v1]; exact heq
  -- Step 3: Compare lower and upper bounds
  have hupper : (rainbowP5 c).card ≤
      2 * (n * m * (m - 1) * (m - 2) * t ^ 3 * (t - 1)) +
      2 * (n * m * (m - 1) * (m - 2) * t ^ 4) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (P1 ∪ P2) P3
    have h3 := Finset.card_union_le P1 P2
    omega
  have hcomb : n * m * (m - 1) * t ^ 2 * ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤
      n * m * (m - 1) * t ^ 2 * ((m - 2) * t * (4 * t - 2)) := by
    have h_eq : 2 * (n * m * (m - 1) * (m - 2) * t ^ 3 * (t - 1)) +
        2 * (n * m * (m - 1) * (m - 2) * t ^ 4) =
        n * m * (m - 1) * t ^ 2 * ((m - 2) * t * (4 * t - 2)) := by
      have ht2 : 2 ≤ 4 * t := by omega
      zify [hm, ht, ht2]; ring
    omega
  have hfac_pos : 0 < n * m * (m - 1) * t ^ 2 := by
    have : 0 < n := by omega
    have : 0 < m - 1 := by omega
    positivity
  have hcancel : ((m - 2) * t - 1) * ((m - 3) * t - 2) ≤ (m - 2) * t * (4 * t - 2) := by
    have : (n * m * (m - 1) * t ^ 2) * (((m - 2) * t - 1) * ((m - 3) * t - 2)) ≤
           (n * m * (m - 1) * t ^ 2) * ((m - 2) * t * (4 * t - 2)) := by
      simpa [mul_assoc] using hcomb
    exact Nat.le_of_mul_le_mul_left this hfac_pos
  have h1 : 1 ≤ (m - 2) * t := by
    have : 6 * 1 ≤ (m - 2) * t := Nat.mul_le_mul (by omega) ht; omega
  have h2 : 2 ≤ (m - 3) * t := by
    have : 5 * 1 ≤ (m - 3) * t := Nat.mul_le_mul (by omega) ht; omega
  have h3 : 2 ≤ 4 * t := by omega
  have hm2 : 2 ≤ m := by omega
  have hm3 : 3 ≤ m := by omega
  zify [hm2, hm3, ht, h1, h2, h3] at hcancel
  have hquad : ((m : ℤ) - 2) * ((m : ℤ) - 7) * (t : ℤ) ^ 2 - ((m : ℤ) - 3) * (t : ℤ) + 2 ≤ 0 := by
    linarith
  have hpos_q : 0 < ((m : ℤ) - 2) * ((m : ℤ) - 7) * (t : ℤ) ^ 2 - ((m : ℤ) - 3) * (t : ℤ) + 2 := by
    have hmZ : (8 : ℤ) ≤ m := by exact_mod_cast hm
    have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
    have hrewrite : ((m : ℤ) - 2) * ((m : ℤ) - 7) * (t : ℤ) ^ 2 - ((m : ℤ) - 3) * (t : ℤ) + 2 =
        ((m : ℤ) - 2) * ((m : ℤ) - 7) * ((t : ℤ) * ((t : ℤ) - 1)) +
        (((m : ℤ) - 5) ^ 2 - 8) * (t : ℤ) + 2 := by ring
    rw [hrewrite]
    have ht1 : 0 ≤ (t : ℤ) * ((t : ℤ) - 1) := mul_nonneg (by omega) (by omega)
    have hm1 : 0 ≤ ((m : ℤ) - 2) * ((m : ℤ) - 7) := mul_nonneg (by omega) (by omega)
    have hm2' : 0 ≤ ((m : ℤ) - 5) ^ 2 - 8 := by nlinarith
    have p1 : 0 ≤ ((m : ℤ) - 2) * ((m : ℤ) - 7) * ((t : ℤ) * ((t : ℤ) - 1)) := mul_nonneg hm1 ht1
    have p2 : 0 ≤ (((m : ℤ) - 5) ^ 2 - 8) * (t : ℤ) := mul_nonneg hm2' (by omega)
    linarith
  linarith

/-! ### Sharpened Uniform House ($m \ge 9, t \ge 1$) — 5-Line Rainbow-Triangle Extension -/

/-- **Sharpened Uniform House Theorem ($m \ge 9, t \ge 1$)**: Every balanced $m$-coloring of
$K_{mt+1}$ with $m \ge 9$ and $t \ge 1$ contains a rainbow House. -/
theorem hasRainbow_House_ge9 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 9 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphHouse := by
  by_contra hno
  -- Fix ANY rainbow triangle (a, b, d) from Theorem A
  rcases exists_rainbow_triangle c hn (by omega) ht with
    ⟨a, b, d, hab, had, hbd, hc12, hc13, hc23⟩
  set c1 := c.color a b
  set c2 := c.color a d
  set c3 := c.color b d
  -- Valid pairs (x, y) outside {a, b, d} with c(a,x) ∉ {c1,c2,c3} and c(x,y) ∉ {c1,c2,c3,c(a,x)}
  let Xset := Finset.univ.filter (fun x =>
    x ≠ a ∧ c.color a x ≠ c1 ∧ c.color a x ≠ c2 ∧ c.color a x ≠ c3)
  let Yset (x : Fin n) := Finset.univ.filter (fun y =>
    y ≠ x ∧ y ≠ b ∧ y ≠ d ∧
    c.color x y ≠ c1 ∧ c.color x y ≠ c2 ∧ c.color x y ≠ c3 ∧ c.color x y ≠ c.color a x)
  let Pairs := Xset.biUnion (fun x => (Yset x).image (fun y => (x, y)))
  -- Helper: cardinality of neighbors outside forbidden color set F
  have hnb_card : ∀ (u : Fin n) (F : Finset (Fin m)),
      (Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F)).card = (m - F.card) * t := by
    intro u F
    have hset : Finset.univ.filter (fun w => w ≠ u ∧ c.color u w ∉ F) =
        (Finset.univ \ F).biUnion (fun col => c.colorNeighbors u col) := by
      ext w; simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_sdiff, c.mem_colorNeighbors]
      constructor
      · rintro ⟨hwu, hnf⟩; exact ⟨c.color u w, hnf, hwu, rfl⟩
      · rintro ⟨_, hnf, hwu, rfl⟩; exact ⟨hwu, hnf⟩
    rw [hset, Finset.card_biUnion]
    · simp [c.card_colorNeighbors, Finset.card_sdiff, Finset.card_univ]
    · intro col1 _ col2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro w h1 h2; rw [c.mem_colorNeighbors] at h1 h2; exact hne (h1.2.symm.trans h2.2)
  have hX_card : Xset.card = (m - 3) * t := by
    have hF : ({c1, c2, c3} : Finset (Fin m)).card = 3 := by simp [hc12, hc13, hc23]
    have h1 := hnb_card a {c1, c2, c3}
    rw [hF] at h1
    have h2 : Xset = Finset.univ.filter (fun w => w ≠ a ∧ c.color a w ∉ ({c1, c2, c3} : Finset (Fin m))) := by
      ext w; simp [Xset]
    rw [h2, h1]
  have hY_ge : ∀ x ∈ Xset, (m - 4) * t - 2 ≤ (Yset x).card := by
    intro x hx
    rcases (mem_filter.mp hx).2 with ⟨_, hx1, hx2, hx3⟩
    let F : Finset (Fin m) := {c1, c2, c3, c.color a x}
    have hF : F.card = 4 := by
      simp [F, hc12, hc13, hc23, hx1.symm, hx2.symm, hx3.symm]
    let base := Finset.univ.filter (fun y => y ≠ x ∧ c.color x y ∉ F)
    have hbase : base.card = (m - 4) * t := by rw [hnb_card, hF]
    have hsub : base \ {b, d} ⊆ Yset x := by
      intro y hy
      simp only [base, F, mem_sdiff, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
        not_or] at hy
      simp only [Yset, mem_filter, mem_univ, true_and]
      exact ⟨hy.1.1, hy.2.1, hy.2.2, hy.1.2.1, hy.1.2.2.1, hy.1.2.2.2.1, hy.1.2.2.2.2⟩
    have h1 := Finset.card_le_card hsub
    have h2 : base.card - ({b, d} : Finset (Fin n)).card ≤ (base \ {b, d}).card :=
      Finset.le_card_sdiff _ _
    have h3 : ({b, d} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
    omega
  -- Lower bound on Pairs.card
  have hlower : (m - 3) * t * ((m - 4) * t - 2) ≤ Pairs.card := by
    have hPcard : Pairs.card = ∑ x ∈ Xset, (Yset x).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [Finset.card_image_of_injective]
        intro y1 y2 heq; exact (Prod.mk.inj heq).2
      · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hPcard]
    calc (m - 3) * t * ((m - 4) * t - 2)
        = ∑ _x ∈ Xset, ((m - 4) * t - 2) := by rw [Finset.sum_const, hX_card, smul_eq_mul]
      _ ≤ ∑ x ∈ Xset, (Yset x).card := Finset.sum_le_sum (fun x hx => hY_ge x hx)
  -- Upper bound on Pairs.card: every (x, y) ∈ Pairs has c(b, y) ∈ {c1, c2, c3, c(a,x), c(x,y)}
  -- Note: for any (x, y) ∈ Pairs, x ∉ {a, b, d} and y ∉ {a, b, d, x}
  have hmem_props : ∀ p ∈ Pairs,
      p.1 ∈ Xset ∧ p.2 ∈ Yset p.1 ∧ p.1 ≠ a ∧ p.1 ≠ b ∧ p.1 ≠ d ∧ p.2 ≠ a ∧ p.2 ≠ b ∧ p.2 ≠ d ∧ p.1 ≠ p.2 := by
    intro ⟨x, y⟩ hp
    rcases mem_biUnion.mp hp with ⟨x', hx', hi⟩
    rcases mem_image.mp hi with ⟨y', hy', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases (mem_filter.mp hx').2 with ⟨hxa, hxc1, hxc2, _⟩
    rcases (mem_filter.mp hy').2 with ⟨hyx, hyb, hyd, _, _, _, hyax⟩
    have hxb : x' ≠ b := by intro h; subst h; exact hxc1 rfl
    have hxd : x' ≠ d := by intro h; subst h; exact hxc2 rfl
    have hya : y' ≠ a := by intro h; subst h; rw [c.symm x' y'] at hyax; exact hyax rfl
    exact ⟨hx', hy', hxa, hxb, hxd, hya, hyb, hyd, hyx.symm⟩
  let Q1 := Pairs.filter (fun p => c.color b p.2 = c1)
  let Q3 := Pairs.filter (fun p => c.color b p.2 = c3)
  let Q2 := Pairs.filter (fun p => c.color b p.2 = c2)
  let Q4 := Pairs.filter (fun p => c.color b p.2 = c.color a p.1)
  let Q5 := Pairs.filter (fun p => c.color b p.2 = c.color p.1 p.2)
  have hcov : Pairs ⊆ Q1 ∪ Q3 ∪ Q2 ∪ Q4 ∪ Q5 := by
    intro ⟨x, y⟩ hp
    by_contra hnot
    simp only [Q1, Q2, Q3, Q4, Q5, mem_union, mem_filter, not_or] at hnot
    have hby1 : c.color b y ≠ c1 := fun h => hnot.1.1.1.1 ⟨hp, h⟩
    have hby3 : c.color b y ≠ c3 := fun h => hnot.1.1.1.2 ⟨hp, h⟩
    have hby2 : c.color b y ≠ c2 := fun h => hnot.1.1.2 ⟨hp, h⟩
    have hby4 : c.color b y ≠ c.color a x := fun h => hnot.1.2 ⟨hp, h⟩
    have hby5 : c.color b y ≠ c.color x y := fun h => hnot.2 ⟨hp, h⟩
    rcases hmem_props (x, y) hp with ⟨hx, hy, hxa, hxb, hxd, hya, hyb, hyd, hxy⟩
    rcases (mem_filter.mp hx).2 with ⟨_, hxc1, hxc2, hxc3⟩
    rcases (mem_filter.mp hy).2 with ⟨_, _, _, hyc1, hyc2, hyc3, hyax⟩
    -- Build rainbow House on (v0=a, v1=b, v2=y, v3=x, v4=d):
    -- edges of graphHouse: (0,1)=ab=c1, (1,2)=by, (2,3)=yx=xy, (3,0)=xa=ax, (0,4)=ad=c2, (1,4)=bd=c3
    apply hno
    exact hasRainbow_House_of_witness c a b y x d (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hab, hya.symm, hxa.symm, had⟩, ⟨hyb.symm, hxb.symm, hbd⟩, ⟨hxy.symm, hyd⟩, hxd⟩) (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      rw [c.symm y x, c.symm x a]
      exact ⟨⟨hby1.symm, hyc1.symm, hxc1.symm, hc12, hc13⟩,
             ⟨hby5, hby4, hby2, hby3⟩,
             ⟨hyax, hyc2, hyc3⟩,
             ⟨hxc2, hxc3⟩, hc23⟩)
  -- Bound each of Q1, Q3, Q2, Q4, Q5
  have hQ1 : Q1.card ≤ (m - 3) * t * (t - 1) := by
    have hsub : Q1 ⊆ Xset ×ˢ ((c.colorNeighbors b c1).erase a) := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hpP, hby⟩
      rcases hmem_props (x, y) hpP with ⟨hx, _, _, _, _, hya, hyb, _, _⟩
      exact mem_product.mpr ⟨hx, mem_erase.mpr ⟨hya, c.mem_colorNeighbors.mpr ⟨hyb, hby⟩⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    have ha_mem : a ∈ c.colorNeighbors b c1 := c.mem_colorNeighbors.mpr ⟨hab, c.symm b a⟩
    rw [Finset.card_product, hX_card, Finset.card_erase_of_mem ha_mem, c.card_colorNeighbors]
  have hQ3 : Q3.card ≤ (m - 3) * t * (t - 1) := by
    have hsub : Q3 ⊆ Xset ×ˢ ((c.colorNeighbors b c3).erase d) := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hpP, hby⟩
      rcases hmem_props (x, y) hpP with ⟨hx, _, _, _, _, _, hyb, hyd, _⟩
      exact mem_product.mpr ⟨hx, mem_erase.mpr ⟨hyd, c.mem_colorNeighbors.mpr ⟨hyb, hby⟩⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    have hd_mem : d ∈ c.colorNeighbors b c3 := c.mem_colorNeighbors.mpr ⟨hbd.symm, rfl⟩
    rw [Finset.card_product, hX_card, Finset.card_erase_of_mem hd_mem, c.card_colorNeighbors]
  have hQ2 : Q2.card ≤ (m - 3) * t * t := by
    have hsub : Q2 ⊆ Xset ×ˢ (c.colorNeighbors b c2) := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hpP, hby⟩
      rcases hmem_props (x, y) hpP with ⟨hx, _, _, _, _, _, hyb, _, _⟩
      exact mem_product.mpr ⟨hx, c.mem_colorNeighbors.mpr ⟨hyb, hby⟩⟩
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, hX_card, c.card_colorNeighbors]
  have hQ4 : Q4.card ≤ (m - 3) * t * t := by
    let F3 : Finset (Fin m) := {c1, c2, c3}
    let U4 := (Finset.univ \ F3).biUnion (fun c4 =>
      (c.colorNeighbors a c4) ×ˢ (c.colorNeighbors b c4))
    have hsub : Q4 ⊆ U4 := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hpP, hby⟩
      rcases hmem_props (x, y) hpP with ⟨hx, _, hxa, _, _, _, hyb, _, _⟩
      rcases (mem_filter.mp hx).2 with ⟨_, hx1, hx2, hx3⟩
      refine mem_biUnion.mpr ⟨c.color a x, ?_, mem_product.mpr ⟨?_, ?_⟩⟩
      · simp [F3, hx1, hx2, hx3]
      · exact c.mem_colorNeighbors.mpr ⟨hxa, rfl⟩
      · exact c.mem_colorNeighbors.mpr ⟨hyb, hby⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (le_of_eq ?_))
    have hF3 : F3.card = 3 := by simp [F3, hc12, hc13, hc23]
    calc ∑ c4 ∈ Finset.univ \ F3, ((c.colorNeighbors a c4) ×ˢ (c.colorNeighbors b c4)).card
        = ∑ _c4 ∈ Finset.univ \ F3, t * t := by
            refine Finset.sum_congr rfl (fun c4 _ => ?_)
            rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]
      _ = (m - 3) * t * t := by
            rw [Finset.sum_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
              Finset.inter_univ, hF3, smul_eq_mul, mul_assoc]
  -- SHARPENED Q5 BOUND: x ∈ N_{c5}(y) \ {b} has size t - 1 (since c(b, y) = c5 and x ≠ b)!
  have hQ5 : Q5.card ≤ (m - 3) * t * (t - 1) := by
    let F3 : Finset (Fin m) := {c1, c2, c3}
    let U5 := (Finset.univ \ F3).biUnion (fun c5 =>
      (c.colorNeighbors b c5).biUnion (fun y =>
        ((c.colorNeighbors y c5).erase b).image (fun x => (x, y))))
    have hsub : Q5 ⊆ U5 := by
      intro ⟨x, y⟩ hp
      rcases mem_filter.mp hp with ⟨hpP, hby⟩
      rcases hmem_props (x, y) hpP with ⟨_, hy, _, hxb, _, _, hyb, _, hxy⟩
      rcases (mem_filter.mp hy).2 with ⟨_, _, _, hy1, hy2, hy3, _⟩
      refine mem_biUnion.mpr ⟨c.color x y, ?_, mem_biUnion.mpr ⟨y, ?_, mem_image.mpr ⟨x, ?_, rfl⟩⟩⟩
      · simp [F3, hy1, hy2, hy3]
      · exact c.mem_colorNeighbors.mpr ⟨hyb, hby⟩
      · exact mem_erase.mpr ⟨hxb, c.mem_colorNeighbors.mpr ⟨hxy, c.symm y x⟩⟩
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
    have hF3 : F3.card = 3 := by simp [F3, hc12, hc13, hc23]
    calc ∑ c5 ∈ Finset.univ \ F3, _
        ≤ ∑ _c5 ∈ Finset.univ \ F3, t * (t - 1) := by
            refine Finset.sum_le_sum (fun c5 _ => Finset.card_biUnion_le.trans ?_)
            calc ∑ y ∈ c.colorNeighbors b c5, _
                ≤ ∑ _y ∈ c.colorNeighbors b c5, (t - 1) := by
                  refine Finset.sum_le_sum (fun y hy => Finset.card_image_le.trans ?_)
                  have hby_c := c.mem_colorNeighbors.mp hy
                  have hb_mem : b ∈ c.colorNeighbors y c5 :=
                    c.mem_colorNeighbors.mpr ⟨hby_c.1.symm, by rw [c.symm]; exact hby_c.2⟩
                  rw [Finset.card_erase_of_mem hb_mem, c.card_colorNeighbors]
              _ = t * (t - 1) := by
                  rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
      _ = (m - 3) * t * (t - 1) := by
            rw [Finset.sum_const, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
              Finset.inter_univ, hF3, smul_eq_mul, mul_assoc]
  -- Compare lower and upper bounds: (m - 4)*t - 2 ≤ 5*t - 3 <=> (m - 9)*t + 1 ≤ 0, contradiction!
  have hupper : Pairs.card ≤
      (m - 3) * t * (t - 1) + (m - 3) * t * (t - 1) + (m - 3) * t * t +
      (m - 3) * t * t + (m - 3) * t * (t - 1) := by
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (Q1 ∪ Q3 ∪ Q2) Q4
    have h3 := Finset.card_union_le (Q1 ∪ Q3) Q2
    have h4 := Finset.card_union_le Q1 Q3
    omega
  have hfac : 0 < (m - 3) * t := by
    have : 0 < m - 3 := by omega
    positivity
  have hcomb : (m - 3) * t * ((m - 4) * t - 2) ≤ (m - 3) * t * (5 * t - 3) := by
    have hrhs : (m - 3) * t * (t - 1) + (m - 3) * t * (t - 1) + (m - 3) * t * t +
        (m - 3) * t * t + (m - 3) * t * (t - 1) = (m - 3) * t * (5 * t - 3) := by
      have ht3 : 3 ≤ 5 * t := by omega
      have hm3 : 3 ≤ m := by omega
      zify [hm3, ht, ht3]; ring
    omega
  have hcancel := Nat.le_of_mul_le_mul_left hcomb hfac
  have h2 : 2 ≤ (m - 4) * t := by
    have : 5 * 1 ≤ (m - 4) * t := Nat.mul_le_mul (by omega) ht; omega
  have h3 : 3 ≤ 5 * t := by omega
  have hm4 : 4 ≤ m := by omega
  zify [hm4, ht, h2, h3] at hcancel
  have hmZ : (9 : ℤ) ≤ m := by exact_mod_cast hm
  have htZ : (1 : ℤ) ≤ t := by exact_mod_cast ht
  nlinarith

/-! ### Lexicographic Square & 4-Line No-Lexicographic-Amplification Theorem for $K_{2,3}$ -/

/-- The lexicographic square `c²` of a balanced $m$-coloring `c` of $K_n$ (`n = m * t + 1`):
vertices are `Fin (n * n)` identified with `Fin n × Fin n` via `(x / n, x % n)`,
color of `(b1, i1)` and `(b2, i2)` is `c(b1, b2)` if `b1 ≠ b2`, else `c(i1, i2)`. -/
def BalancedColoring.lexSquare {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) : BalancedColoring (n * n) m ((n + 1) * t) where
  color x y :=
    if x.val / n = y.val / n then
      c.color ⟨x.val % n, Nat.mod_lt _ (by omega)⟩ ⟨y.val % n, Nat.mod_lt _ (by omega)⟩
    else
      c.color ⟨x.val / n, Nat.div_lt_of_lt_mul x.isLt⟩ ⟨y.val / n, Nat.div_lt_of_lt_mul y.isLt⟩
  symm x y := by
    by_cases h : x.val / n = y.val / n
    · simp [h, c.symm]
    · have h' : y.val / n ≠ x.val / n := Ne.symm h
      simp [h, h', c.symm]
  deg_eq x col := by
    have hn_pos : 0 < n := by omega
    let bx : Fin n := ⟨x.val / n, Nat.div_lt_of_lt_mul x.isLt⟩
    let ix : Fin n := ⟨x.val % n, Nat.mod_lt _ hn_pos⟩
    let mkPt (b i : Fin n) : Fin (n * n) :=
      ⟨b.val * n + i.val, by
        have hb : b.val + 1 ≤ n := b.isLt
        nlinarith [i.isLt]⟩
    have hmk_div : ∀ b i : Fin n, (mkPt b i).val / n = b.val := by
      intro b i
      dsimp [mkPt]
      rw [mul_comm b.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i.isLt, add_zero]
    have hmk_mod : ∀ b i : Fin n, (mkPt b i).val % n = i.val := by
      intro b i
      dsimp [mkPt]
      rw [mul_comm b.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
    -- Split neighbors into same-block (size t) and cross-block (size n * t)
    let Ssame := (c.colorNeighbors ix col).image (fun i => mkPt bx i)
    let Scross := (c.colorNeighbors bx col).biUnion (fun b =>
      Finset.univ.image (fun i : Fin n => mkPt b i))
    have hpart : Finset.univ.filter (fun y : Fin (n * n) => y ≠ x ∧
        (if x.val / n = y.val / n then
          c.color ⟨x.val % n, Nat.mod_lt _ hn_pos⟩ ⟨y.val % n, Nat.mod_lt _ hn_pos⟩
        else
          c.color ⟨x.val / n, Nat.div_lt_of_lt_mul x.isLt⟩ ⟨y.val / n, Nat.div_lt_of_lt_mul y.isLt⟩) = col) =
        Ssame ∪ Scross := by
      ext y
      simp only [mem_filter, mem_univ, true_and, mem_union, Ssame, Scross, mem_image,
        mem_biUnion, c.mem_colorNeighbors]
      constructor
      · rintro ⟨hyx, hcol⟩
        let by' : Fin n := ⟨y.val / n, Nat.div_lt_of_lt_mul y.isLt⟩
        let iy' : Fin n := ⟨y.val % n, Nat.mod_lt _ hn_pos⟩
        have hy_eq : mkPt by' iy' = y := by
          apply Fin.ext; dsimp [mkPt, by', iy']
          rw [mul_comm]; exact Nat.div_add_mod y.val n
        by_cases hdiv : x.val / n = y.val / n
        · rw [if_pos hdiv] at hcol
          left
          have hiy_ne : iy' ≠ ix := by
            intro h
            apply hyx; apply Fin.ext
            have h1 := Nat.div_add_mod y.val n
            have h2 := Nat.div_add_mod x.val n
            have hmod : y.val % n = x.val % n := congrArg Fin.val h
            rw [← h1, ← h2, hdiv, hmod]
          have hbx_eq : bx = by' := Fin.ext hdiv
          refine ⟨iy', ⟨hiy_ne, hcol⟩, ?_⟩
          rw [hbx_eq]; exact hy_eq
        · rw [if_neg hdiv] at hcol
          right
          have hby_ne : by' ≠ bx := fun h => hdiv (congrArg Fin.val h).symm
          exact ⟨by', ⟨hby_ne, hcol⟩, iy', hy_eq⟩
      · rintro (⟨i, ⟨hix, hcol⟩, rfl⟩ | ⟨b, ⟨hbx, hcol⟩, i, rfl⟩)
        · have hdiv : x.val / n = (mkPt bx i).val / n := by rw [hmk_div]
          have hne : mkPt bx i ≠ x := by
            intro h; apply hix; apply Fin.ext
            have := congrArg (fun z : Fin (n * n) => z.val % n) h
            rw [hmk_mod] at this; exact this
          refine ⟨hne, ?_⟩
          rw [if_pos hdiv]
          have hmod : (⟨(mkPt bx i).val % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = i :=
            Fin.ext (hmk_mod bx i)
          rw [hmod]; exact hcol
        · have hdiv : x.val / n ≠ (mkPt b i).val / n := by
            rw [hmk_div]; exact fun h => hbx (Fin.ext h.symm)
          have hne : mkPt b i ≠ x := fun h => hdiv (congrArg (fun z : Fin (n * n) => z.val / n) h).symm
          refine ⟨hne, ?_⟩
          rw [if_neg hdiv]
          have hdv : (⟨(mkPt b i).val / n, Nat.div_lt_of_lt_mul (mkPt b i).isLt⟩ : Fin n) = b :=
            Fin.ext (hmk_div b i)
          rw [hdv]; exact hcol
    rw [hpart, Finset.card_union_of_disjoint]
    · have hs : Ssame.card = t := by
        rw [Finset.card_image_of_injective, c.card_colorNeighbors]
        intro i1 i2 heq
        have := congrArg (fun z : Fin (n * n) => z.val % n) heq
        rw [hmk_mod, hmk_mod] at this; exact Fin.ext this
      have hc : Scross.card = n * t := by
        rw [Finset.card_biUnion]
        · have h1 : ∀ b ∈ c.colorNeighbors bx col, (Finset.univ.image (fun i : Fin n => mkPt b i)).card = n := by
            intro b _
            rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
            intro i1 i2 heq
            have := congrArg (fun z : Fin (n * n) => z.val % n) heq
            rw [hmk_mod, hmk_mod] at this; exact Fin.ext this
          rw [Finset.sum_congr rfl h1, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, mul_comm]
        · intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases mem_image.mp hp1 with ⟨i1, _, rfl⟩
          rcases mem_image.mp hp2 with ⟨i2, _, heq⟩
          have := congrArg (fun z : Fin (n * n) => z.val / n) heq
          rw [hmk_div, hmk_div] at this
          exact hne (Fin.ext this.symm)
      rw [hs, hc]; ring
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases mem_image.mp hp1 with ⟨i1, _, rfl⟩
      rcases mem_biUnion.mp hp2 with ⟨b, hb, hi2⟩
      rcases mem_image.mp hi2 with ⟨i2, _, heq⟩
      have := congrArg (fun z : Fin (n * n) => z.val / n) heq
      rw [hmk_div, hmk_div] at this
      exact (c.mem_colorNeighbors.mp hb).1 (Fin.ext this)

/-- **4-Line No-Lexicographic-Amplification Theorem for $K_{2,3}$**:
For EVERY balanced 6-coloring `c` of $K_{6t+1}$ ($t \ge 1$) — including $AG(2, 5)$ on $K_{25}$ —
its lexicographic square `c.lexSquare` ALWAYS contains a rainbow $K_{2,3}$! -/
theorem no_lex_amplification_K23 {n t : ℕ} (c : BalancedColoring n 6 t)
    (hn : n = 6 * t + 1) (ht : 1 ≤ t) :
    HasRainbow (c.lexSquare hn) graphK23 := by
  have hn_pos : 0 < n := by omega
  -- By our m = 6, t ≥ 1 rainbow K_4^- theorem, c has a rainbow K_4^- on blocks (B0, B1, B2, B3)
  rcases hasRainbow_K4Minus_ge6 c hn (by decide) ht with ⟨f, hrain⟩
  let B0 := f 0; let B1 := f 1; let B2 := f 2; let B3 := f 3
  have hB01 : B0 ≠ B1 := f.injective.ne (by decide)
  have hB02 : B0 ≠ B2 := f.injective.ne (by decide)
  have hB03 : B0 ≠ B3 := f.injective.ne (by decide)
  have hB12 : B1 ≠ B2 := f.injective.ne (by decide)
  have hB13 : B1 ≠ B3 := f.injective.ne (by decide)
  have hB23 : B2 ≠ B3 := f.injective.ne (by decide)
  let col01 := c.color B0 B1
  let col02 := c.color B0 B2
  let col03 := c.color B0 B3
  let col12 := c.color B1 B2
  let col13 := c.color B1 B3
  -- The 5 colors on K_4^- are pairwise distinct, leaving a 6th color col5
  let used5 : Finset (Fin 6) := {col01, col02, col03, col12, col13}
  have hused5_lt : used5.card < 6 := by
    have : used5.card ≤ 5 := by
      refine (Finset.card_insert_le _ _).trans ?_
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right ((Finset.card_insert_le _ _).trans ?_) 1
      refine Nat.add_le_add_right (Finset.card_le_two) 1
    omega
  have hex5 : (Finset.univ \ used5).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    rw [Finset.card_univ, Fintype.card_fin] at hle
    omega
  rcases hex5 with ⟨col5, hcol5_mem⟩
  have hcol5_not : col5 ∉ used5 := (mem_sdiff.mp hcol5_mem).2
  simp only [used5, mem_insert, mem_singleton, not_or] at hcol5_not
  -- Pick inner edge (i0, i1) of color col5 inside block B0
  let i0 : Fin n := ⟨0, hn_pos⟩
  have hne_nb : (c.colorNeighbors i0 col5).Nonempty :=
    Finset.card_pos.mp (by rw [c.card_colorNeighbors]; omega)
  rcases hne_nb with ⟨i1, hi1⟩
  rcases c.mem_colorNeighbors.mp hi1 with ⟨hi10, hcol_i01⟩
  let mkPt (b i : Fin n) : Fin (n * n) :=
    ⟨b.val * n + i.val, by have hb : b.val + 1 ≤ n := b.isLt; nlinarith [i.isLt]⟩
  have hmk_div : ∀ b i : Fin n, (mkPt b i).val / n = b.val := fun b i => by
    dsimp [mkPt]; rw [mul_comm b.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt i.isLt, add_zero]
  have hmk_mod : ∀ b i : Fin n, (mkPt b i).val % n = i.val := fun b i => by
    dsimp [mkPt]; rw [mul_comm b.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  have hmk_col_same : ∀ b i j : Fin n, (c.lexSquare hn).color (mkPt b i) (mkPt b j) = c.color i j := by
    intro b i j
    dsimp [BalancedColoring.lexSquare]
    have hdiv : (mkPt b i).val / n = (mkPt b j).val / n := by rw [hmk_div, hmk_div]
    rw [if_pos hdiv]
    congr 1 <;> exact Fin.ext (hmk_mod _ _)
  have hmk_col_diff : ∀ b1 b2 i j : Fin n, b1 ≠ b2 →
      (c.lexSquare hn).color (mkPt b1 i) (mkPt b2 j) = c.color b1 b2 := by
    intro b1 b2 i j hne
    dsimp [BalancedColoring.lexSquare]
    have hdiv : (mkPt b1 i).val / n ≠ (mkPt b2 j).val / n := by
      rw [hmk_div, hmk_div]; exact fun h => hne (Fin.ext h)
    rw [if_neg hdiv]
    congr 1 <;> exact Fin.ext (hmk_div _ _)
  -- Take u = (B0, i0), v = (B1, i0), w1 = (B0, i1), w2 = (B2, i0), w3 = (B3, i0)!
  have hmk_ne_b : ∀ b1 b2 i1 i2 : Fin n, b1 ≠ b2 → mkPt b1 i1 ≠ mkPt b2 i2 := by
    intro b1 b2 i1 i2 hne heq
    have := congrArg (fun z : Fin (n * n) => z.val / n) heq
    rw [hmk_div, hmk_div] at this; exact hne (Fin.ext this)
  have hmk_ne_i : ∀ b i1 i2 : Fin n, i1 ≠ i2 → mkPt b i1 ≠ mkPt b i2 := by
    intro b i1 i2 hne heq
    have := congrArg (fun z : Fin (n * n) => z.val % n) heq
    rw [hmk_mod, hmk_mod] at this; exact hne (Fin.ext this)
  have hr_ne : ∀ (a1 b1 a2 b2 : Fin 4), graphK4Minus.Adj a1 b1 → graphK4Minus.Adj a2 b2 →
      s(a1, b1) ≠ s(a2, b2) → c.color (f a1) (f b1) ≠ c.color (f a2) (f b2) :=
    fun a1 b1 a2 b2 h1 h2 hne hcol => hne (hrain h1 h2 hcol)
  refine hasRainbow_K23_of_witness (c.lexSquare hn)
    (mkPt B0 i0) (mkPt B1 i0) (mkPt B0 i1) (mkPt B2 i0) (mkPt B3 i0) ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hmk_ne_b _ _ _ _ hB01, hmk_ne_i _ _ _ hi10.symm, hmk_ne_b _ _ _ _ hB02, hmk_ne_b _ _ _ _ hB03⟩,
           ⟨hmk_ne_b _ _ _ _ hB01.symm, hmk_ne_b _ _ _ _ hB12, hmk_ne_b _ _ _ _ hB13⟩,
           ⟨hmk_ne_b _ _ _ _ hB02, hmk_ne_b _ _ _ _ hB03⟩,
           hmk_ne_b _ _ _ _ hB23⟩
  · rw [hmk_col_same, hcol_i01, hmk_col_diff _ _ _ _ hB02, hmk_col_diff _ _ _ _ hB03,
        hmk_col_diff _ _ _ _ hB01.symm, c.symm B1 B0,
        hmk_col_diff _ _ _ _ hB12, hmk_col_diff _ _ _ _ hB13]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    refine ⟨⟨hcol5_not.2.1, hcol5_not.2.2.1, hcol5_not.1, hcol5_not.2.2.2.1, hcol5_not.2.2.2.2⟩,
            ⟨hr_ne 0 2 0 3 (by decide) (by decide) (by decide),
             hr_ne 0 2 0 1 (by decide) (by decide) (by decide),
             hr_ne 0 2 1 2 (by decide) (by decide) (by decide),
             hr_ne 0 2 1 3 (by decide) (by decide) (by decide)⟩,
            ⟨hr_ne 0 3 0 1 (by decide) (by decide) (by decide),
             hr_ne 0 3 1 2 (by decide) (by decide) (by decide),
             hr_ne 0 3 1 3 (by decide) (by decide) (by decide)⟩,
            ⟨hr_ne 0 1 1 2 (by decide) (by decide) (by decide),
             hr_ne 0 1 1 3 (by decide) (by decide) (by decide)⟩,
            hr_ne 1 2 1 3 (by decide) (by decide) (by decide)⟩

end Erdos811
