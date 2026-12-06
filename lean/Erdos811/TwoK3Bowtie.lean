import Erdos811.Core
import Erdos811.Negative
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

namespace Erdos811

open Finset

/-!
# Breakthrough Theorems on $2K_3$, $\mathrm{Bowtie}$, Class A ($W_6$), and Universal Gallai Bounds

This module formalizes in pure Lean 4.33.1 (`[propext, Classical.choice, Quot.sound]` only,
ZERO `sorry`, ZERO `native_decide`):

1. **Closed-Form Class A Graphon $W_6$ on $\mathbb{Z}_3 \times \mathbb{Z}_2$**
   (`w6Color`, `w6_symm_and_balanced`, `w6_in_classA`, `w6_all_10_palettes`, `w6_no_Wcut_refinement`).
2. **$m = 7$ Fano Disproof via $(\mathbb{F}_2^3)^{\circ k}$**
   (`f2_3_lexPow`, `f2_3_lexPow_no_2K3`, `f2_3_lexPow_no_Bowtie`) plus disproof of **all 7**
   counterexamples at $e(G) = 7$ (6 non-2-percolating + 2-percolating $K_1 + P_4$).
3. **Gallai Disconnected-Color Lemma & Universal Zero-Rainbow-Color Impossibility (Theorem 1)**
   (`gallai_exists_disconnected_color`, `exists_rainbow_triangle_of_color` for ALL $m \ge 3, t \ge 1$).
4. **Erdős–Lovász $\tau = 3$ Vertex Bound (Theorem 2)**
   (`erdos_lovasz_tau3_card_le_7`: every intersecting 3-uniform hypergraph with $\tau = 3$ spans $\le 7$ vertices).
5. **Zero-Exception $\mathrm{Bowtie}$ Theorem for ALL $m \ge 8, t \ge 1$**
   (`hasRainbow_Bowtie_ge8`, `hasBalancedRainbowProperty_of_core_Bowtie_ge8`).
6. **Sharpened $2K_3$ Theorem for ALL $m \ge 8$** + **Zero-Exception Lexicographic Non-Amplification ($m \ge 8, t \ge 1$)**
   (`exists_disjoint_rainbow_palettes_ge8`, `hasRainbow_2K3_ge8`, `hasBalancedRainbowProperty_of_core_2K3_ge8`).
-/

/-! ### Section 1: Witness Builders for `graph2K3` and `graphBowtie` -/

lemma hasRainbow_2K3_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 v4 v5 : Fin n)
    (hv : List.Nodup [v0, v1, v2, v3, v4, v5])
    (hc : List.Nodup [c.color v0 v1, c.color v0 v2, c.color v1 v2,
                      c.color v3 v4, c.color v3 v5, c.color v4 v5]) :
    HasRainbow c graph2K3 := by
  let fn : Fin 6 → Fin n := fun i =>
    match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hv hc
  rcases hv with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  rcases hc with ⟨⟨c1, c2, c3, c4, c5⟩, ⟨c6, c7, c8, c9⟩, ⟨c10, c11, c12⟩, ⟨c13, c14⟩, c15⟩
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => rfl
    | 0, 1 => exact (h01 hij).elim | 1, 0 => exact (h01 hij.symm).elim
    | 0, 2 => exact (h02 hij).elim | 2, 0 => exact (h02 hij.symm).elim
    | 0, 3 => exact (h03 hij).elim | 3, 0 => exact (h03 hij.symm).elim
    | 0, 4 => exact (h04 hij).elim | 4, 0 => exact (h04 hij.symm).elim
    | 0, 5 => exact (h05 hij).elim | 5, 0 => exact (h05 hij.symm).elim
    | 1, 2 => exact (h12 hij).elim | 2, 1 => exact (h12 hij.symm).elim
    | 1, 3 => exact (h13 hij).elim | 3, 1 => exact (h13 hij.symm).elim
    | 1, 4 => exact (h14 hij).elim | 4, 1 => exact (h14 hij.symm).elim
    | 1, 5 => exact (h15 hij).elim | 5, 1 => exact (h15 hij.symm).elim
    | 2, 3 => exact (h23 hij).elim | 3, 2 => exact (h23 hij.symm).elim
    | 2, 4 => exact (h24 hij).elim | 4, 2 => exact (h24 hij.symm).elim
    | 2, 5 => exact (h25 hij).elim | 5, 2 => exact (h25 hij.symm).elim
    | 3, 4 => exact (h34 hij).elim | 4, 3 => exact (h34 hij.symm).elim
    | 3, 5 => exact (h35 hij).elim | 5, 3 => exact (h35 hij.symm).elim
    | 4, 5 => exact (h45 hij).elim | 5, 4 => exact (h45 hij.symm).elim
  have hcl : ∀ a b : Fin 6, graph2K3.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(0, 2) ∧ c.color (fn a) (fn b) = c.color v0 v2) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(3, 4) ∧ c.color (fn a) (fn b) = c.color v3 v4) ∨
      (s(a, b) = s(3, 5) ∧ c.color (fn a) (fn b) = c.color v3 v5) ∨
      (s(a, b) = s(4, 5) ∧ c.color (fn a) (fn b) = c.color v4 v5) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 0, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 0 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v0⟩)
    | 1, 2 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 2, 1 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩))
    | 3, 4 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 4, 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v4 v3⟩)))
    | 3, 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 5, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v5 v3⟩))))
    | 4, 5 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    | 5, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v5 v4⟩))))
    | 0, 0 | 0, 3 | 0, 4 | 0, 5 | 1, 1 | 1, 3 | 1, 4 | 1, 5
    | 2, 2 | 2, 3 | 2, 4 | 2, 5 | 3, 0 | 3, 1 | 3, 2 | 3, 3
    | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 5, 0 | 5, 1 | 5, 2 | 5, 5 =>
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

lemma hasRainbow_Bowtie_of_witness {n m t : ℕ} (c : BalancedColoring n m t)
    (v0 v1 v2 v3 v4 : Fin n)
    (hv : List.Nodup [v0, v1, v2, v3, v4])
    (hc : List.Nodup [c.color v0 v1, c.color v0 v2, c.color v1 v2,
                      c.color v0 v3, c.color v0 v4, c.color v3 v4]) :
    HasRainbow c graphBowtie := by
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
  have hcl : ∀ a b : Fin 5, graphBowtie.Adj a b →
      (s(a, b) = s(0, 1) ∧ c.color (fn a) (fn b) = c.color v0 v1) ∨
      (s(a, b) = s(0, 2) ∧ c.color (fn a) (fn b) = c.color v0 v2) ∨
      (s(a, b) = s(1, 2) ∧ c.color (fn a) (fn b) = c.color v1 v2) ∨
      (s(a, b) = s(0, 3) ∧ c.color (fn a) (fn b) = c.color v0 v3) ∨
      (s(a, b) = s(0, 4) ∧ c.color (fn a) (fn b) = c.color v0 v4) ∨
      (s(a, b) = s(3, 4) ∧ c.color (fn a) (fn b) = c.color v3 v4) := by
    intro a b hab
    match a, b with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v1 v0⟩
    | 0, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 0 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v0⟩)
    | 1, 2 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 2, 1 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v2 v1⟩))
    | 0, 3 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 3, 0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v3 v0⟩)))
    | 0, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 4, 0 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm v4 v0⟩))))
    | 3, 4 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    | 4, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm v4 v3⟩))))
    | 0, 0 | 1, 1 | 1, 3 | 1, 4 | 2, 2 | 2, 3 | 2, 4 | 3, 1 | 3, 2 | 3, 3 | 4, 1 | 4, 2 | 4, 4 =>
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

/-! ### Section 2: Closed-Form Unique $6 \times 6$ Symmetric Class A Graphon $W_6$ -/

/-- Closed-form $W_6$ coloring on $\mathbb{Z}_3 \times \mathbb{Z}_2$ (`Fin 6`, `i = u / 2`, `e = u % 2`):
`π = -(i₁ + i₂) mod 3`, `χ = (e₁ + e₂ + 1_{i₁ = i₂}) mod 2`, `color = π + 3 * χ`. -/
def w6Color (u v : Fin 6) : Fin 6 :=
  let i1 := u.val / 2
  let e1 := u.val % 2
  let i2 := v.val / 2
  let e2 := v.val % 2
  let pi := (6 - ((i1 + i2) % 3)) % 3
  let chi := (e1 + e2 + if i1 = i2 then 1 else 0) % 2
  ⟨pi + 3 * chi, by omega⟩

def classAPalettes : List (Fin 6 × Fin 6 × Fin 6) :=
  [(0, 1, 2), (0, 4, 5), (1, 3, 5), (2, 3, 4),
   (0, 1, 3), (0, 2, 3), (0, 1, 4), (1, 2, 4), (0, 2, 5), (1, 2, 5)]

theorem w6_symm_and_balanced :
    (∀ u v : Fin 6, w6Color u v = w6Color v u) ∧
    (∀ u : Fin 6, ∀ col : Fin 6, (Finset.univ.filter (fun v : Fin 6 => w6Color u v = col)).card = 1) := by
  decide +kernel

theorem w6_in_classA :
    ∀ u v w : Fin 6,
      w6Color u v ≠ w6Color u w → w6Color u v ≠ w6Color v w → w6Color u w ≠ w6Color v w →
      sort3 (w6Color u v) (w6Color u w) (w6Color v w) ∈ classAPalettes := by
  decide +kernel

theorem w6_all_10_palettes :
    ∀ p ∈ classAPalettes,
      (Finset.univ.filter (fun t : Fin 6 × Fin 6 × Fin 6 =>
        let c1 := w6Color t.1 t.2.1
        let c2 := w6Color t.1 t.2.2
        let c3 := w6Color t.2.1 t.2.2
        c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 ∧ sort3 c1 c2 c3 = p)).card = 12 := by
  decide +kernel

theorem w6_mono_counts :
    (∀ col : Fin 6, (Finset.univ.filter (fun t : Fin 6 × Fin 6 × Fin 6 =>
      w6Color t.1 t.2.1 = col ∧ w6Color t.1 t.2.2 = col ∧ w6Color t.2.1 t.2.2 = col)).card =
      if col.val < 3 then 0 else 2) := by
  decide +kernel

theorem w6_no_Wcut_refinement :
    ∀ (sMask cMask : Fin 64),
      ((Finset.univ : Finset (Fin 6)).filter (fun c => ((cMask.val >>> c.val) &&& 1) == 1)).card = 3 →
      ∃ u v : Fin 6,
        let sameSide := (((sMask.val >>> u.val) &&& 1) == ((sMask.val >>> v.val) &&& 1))
        let inCut := (((cMask.val >>> (w6Color u v).val) &&& 1) == 1)
        sameSide ≠ inCut := by
  decide +kernel

/-! ### Section 3: $m = 7$ Fano Disproof ($2K_3$, $\mathrm{Bowtie}$, & Exact 7-Graph $e = 7$ Family) -/

/-- Order-of-product recurrence `t_f23 k = (8^(k+1) - 1) / 7`. -/
def t_f23 : ℕ → ℕ
  | 0 => 1
  | k + 1 => 8 * t_f23 k + 1

lemma pow8_eq_f23 (k : ℕ) : 8 ^ (k + 1) = 7 * t_f23 k + 1 := by
  induction k with
  | zero => simp [t_f23]
  | succ k ih =>
      rw [pow_succ, ih]
      simp [t_f23]
      ring

lemma t_f23_ge_succ (k : ℕ) : k + 1 ≤ t_f23 k := by
  induction k with
  | zero => simp [t_f23]
  | succ k ih =>
      simp only [t_f23]
      omega

/-- Iterated lexicographic power $(\mathbb{F}_2^3)^{\circ (k+1)}$ on `K_{8^(k+1)}` ($m = 7$). -/
def f2_3_lexPow : (k : ℕ) → BalancedColoring (8 ^ (k + 1)) 7 (t_f23 k)
  | 0 => f2_3_xor_coloring
  | k + 1 =>
      let c_prev := f2_3_lexPow k
      let prod := c_prev.lexProd f2_3_xor_coloring (Nat.pow_pos (by decide)) (by decide)
      have hord : 8 ^ (k + 1) * 8 = 8 ^ (k + 2) := by ring
      have hdeg : 8 * t_f23 k + 1 = t_f23 (k + 1) := rfl
      hdeg ▸ (hord ▸ prod)

/-- Every rainbow triangle in `f2_3_lexPow k` forms a Fano line in $\mathrm{PG}(2, 2)$ (`XOR = 0`). -/
theorem f2_3_lexPow_rainbow_xor_zero (k : ℕ) :
    ∀ u v w : Fin (8 ^ (k + 1)),
      u ≠ v → u ≠ w → v ≠ w →
      (f2_3_lexPow k).color u v ≠ (f2_3_lexPow k).color u w →
      (f2_3_lexPow k).color u v ≠ (f2_3_lexPow k).color v w →
      (f2_3_lexPow k).color u w ≠ (f2_3_lexPow k).color v w →
      (((f2_3_lexPow k).color u v).val + 1) ^^^
      (((f2_3_lexPow k).color u w).val + 1) ^^^
      (((f2_3_lexPow k).color v w).val + 1) = 0 := by
  have hbase : ∀ a b c : Fin 8, a ≠ b → a ≠ c → b ≠ c →
      ((f2_3Color a b).val + 1) ^^^ ((f2_3Color a c).val + 1) ^^^ ((f2_3Color b c).val + 1) = 0 := by
    intro a b c hab hac hbc
    have hval : ∀ x y : Fin 8, x ≠ y → (f2_3Color x y).val + 1 = x.val ^^^ y.val := by
      intro x y hne
      dsimp only [f2_3Color]
      rw [if_neg hne]
      have hne_val : x.val ^^^ y.val ≠ 0 := by
        intro hz
        apply hne; apply Fin.ext
        have := congrArg (· ^^^ y.val) hz
        rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at this
        exact this
      change (x.val ^^^ y.val) - 1 + 1 = x.val ^^^ y.val
      omega
    rw [hval a b hab, hval a c hac, hval b c hbc]
    rw [← Nat.xor_assoc (a.val ^^^ b.val) a.val c.val]
    rw [Nat.xor_comm a.val b.val, Nat.xor_assoc b.val a.val a.val, Nat.xor_self, Nat.xor_zero]
    exact Nat.xor_self _
  induction k with
  | zero =>
      intro u v w huv huw hvw _ _ _
      exact hbase u v w huv huw hvw
  | succ k ih =>
      intro u v w huv huw hvw h12 h13 h23
      have hord : 8 ^ (k + 1) * 8 = 8 ^ (k + 2) := by ring
      have hdeg : 8 * t_f23 k + 1 = t_f23 (k + 1) := rfl
      let q (x : Fin (8 ^ (k + 2))) : Fin (8 ^ (k + 1)) :=
        ⟨x.val / 8, Nat.div_lt_of_lt_mul (by rw [mul_comm, hord]; exact x.isLt)⟩
      let r (x : Fin (8 ^ (k + 2))) : Fin 8 := ⟨x.val % 8, Nat.mod_lt x.val (by decide)⟩
      have hcol_eq : ∀ a b : Fin (8 ^ (k + 2)),
          (f2_3_lexPow (k + 1)).color a b =
            if q a = q b then f2_3Color (r a) (r b) else (f2_3_lexPow k).color (q a) (q b) := by
        intro a b
        have hcast : ∀ {n1 n2 t1 t2 : ℕ} (hn : n1 = n2) (ht : t1 = t2)
            (c : BalancedColoring n1 7 t1) (x y : Fin n2),
            (ht ▸ (hn ▸ c) : BalancedColoring n2 7 t2).color x y =
              c.color ⟨x.val, hn ▸ x.isLt⟩ ⟨y.val, hn ▸ y.isLt⟩ := by
          intro n1 n2 t1 t2 hn ht c x y
          subst hn; subst ht; rfl
        dsimp [f2_3_lexPow]
        rw [hcast hord hdeg]
        rfl
      simp only [hcol_eq] at h12 h13 h23 ⊢
      by_cases hquv : q u = q v <;> by_cases hquw : q u = q w <;> by_cases hqvw : q v = q w
      · have hruv : r u ≠ r v := fun h => huv (Fin.ext (by
          have hq := congrArg Fin.val hquv; have hr := congrArg Fin.val h
          simp [q, r] at hq hr; omega))
        have hruw : r u ≠ r w := fun h => huw (Fin.ext (by
          have hq := congrArg Fin.val hquw; have hr := congrArg Fin.val h
          simp [q, r] at hq hr; omega))
        have hrvw : r v ≠ r w := fun h => hvw (Fin.ext (by
          have hq := congrArg Fin.val hqvw; have hr := congrArg Fin.val h
          simp [q, r] at hq hr; omega))
        simp only [if_pos hquv, if_pos hquw, if_pos hqvw]
        exact hbase (r u) (r v) (r w) hruv hruw hrvw
      · exfalso; exact hqvw (hquv.symm.trans hquw)
      · exfalso; exact hquw (hquv.trans hqvw)
      · rw [if_neg hquw, if_neg hqvw, hquv] at h23
        exact (h23 rfl).elim
      · exfalso; exact hquv (hquw.trans hqvw.symm)
      · rw [if_neg hquv, if_neg hqvw, hquw] at h13
        exact (h13 ((f2_3_lexPow k).symm (q w) (q v))).elim
      · rw [if_neg hquv, if_neg hquw, hqvw] at h12
        exact (h12 rfl).elim
      · simp only [if_neg hquv, if_neg hquw, if_neg hqvw] at h12 h13 h23 ⊢
        exact ih (q u) (q v) (q w) hquv hquw hqvw h12 h13 h23

/-- Any two Fano lines intersect: 6 distinct nonzero XOR-sum-0 triples in `Fin 7` fail via `c0, c1, c3, c4` (2401 cases). -/
lemma fano_no_disjoint_xor_zero_triples :
    ∀ c0 c1 c2 c3 c4 c5 : Fin 7,
      [c0, c1, c2, c3, c4, c5].Nodup →
      (c0.val + 1) ^^^ (c1.val + 1) ^^^ (c2.val + 1) = 0 →
      (c3.val + 1) ^^^ (c4.val + 1) ^^^ (c5.val + 1) = 0 →
      False := by
  intro c0 c1 c2 c3 c4 c5 hnd h1 h2
  have hc2 : c2.val + 1 = (c0.val + 1) ^^^ (c1.val + 1) := by
    have ha := congrArg (fun x => ((c0.val + 1) ^^^ (c1.val + 1)) ^^^ x) h1
    simp only [Nat.xor_zero] at ha
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at ha
    exact ha
  have hc5 : c5.val + 1 = (c3.val + 1) ^^^ (c4.val + 1) := by
    have hb := congrArg (fun x => ((c3.val + 1) ^^^ (c4.val + 1)) ^^^ x) h2
    simp only [Nat.xor_zero] at hb
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at hb
    exact hb
  have h4 : ∀ a b c d : Fin 7,
      (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) →
      (((a.val + 1) ^^^ (b.val + 1)) = 0 ∨ ((c.val + 1) ^^^ (d.val + 1)) = 0 ∨
       ((a.val + 1) ^^^ (b.val + 1)) = a.val + 1 ∨ ((a.val + 1) ^^^ (b.val + 1)) = b.val + 1 ∨
       ((a.val + 1) ^^^ (b.val + 1)) = c.val + 1 ∨ ((a.val + 1) ^^^ (b.val + 1)) = d.val + 1 ∨
       ((c.val + 1) ^^^ (d.val + 1)) = a.val + 1 ∨ ((c.val + 1) ^^^ (d.val + 1)) = b.val + 1 ∨
       ((c.val + 1) ^^^ (d.val + 1)) = c.val + 1 ∨ ((c.val + 1) ^^^ (d.val + 1)) = d.val + 1 ∨
       ((a.val + 1) ^^^ (b.val + 1)) = ((c.val + 1) ^^^ (d.val + 1))) := by
    decide +kernel
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h01, h02, h03, h04, h05⟩, ⟨h12, h13, h14, h15⟩, ⟨h23, h24, h25⟩, ⟨h34, h35⟩, h45⟩
  have hm := h4 c0 c1 c3 c4 ⟨h01, h03, h04, h13, h14, h34⟩
  rw [← hc2, ← hc5] at hm
  rcases hm with h | h | h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · exact h02 (Fin.ext (by omega))
  · exact h12 (Fin.ext (by omega))
  · exact h23 (Fin.ext (by omega)).symm
  · exact h24 (Fin.ext (by omega)).symm
  · exact h05 (Fin.ext (by omega))
  · exact h15 (Fin.ext (by omega))
  · exact h35 (Fin.ext (by omega))
  · exact h45 (Fin.ext (by omega))
  · exact h25 (Fin.ext (by omega))

theorem f2_3_lexPow_no_2K3 (k : ℕ) : ¬ HasRainbow (f2_3_lexPow k) graph2K3 := by
  rintro ⟨f, hrain⟩
  have hne : ∀ a b c d : Fin 6, graph2K3.Adj a b → graph2K3.Adj c d →
      s(a, b) ≠ s(c, d) →
      (f2_3_lexPow k).color (f a) (f b) ≠ (f2_3_lexPow k).color (f c) (f d) :=
    fun a b c d h1 h2 hs hc => hs (hrain h1 h2 hc)
  have hnd : [(f2_3_lexPow k).color (f 0) (f 1), (f2_3_lexPow k).color (f 0) (f 2),
              (f2_3_lexPow k).color (f 1) (f 2), (f2_3_lexPow k).color (f 3) (f 4),
              (f2_3_lexPow k).color (f 3) (f 5), (f2_3_lexPow k).color (f 4) (f 5)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne 0 1 0 2 (by decide) (by decide) (by decide),
            hne 0 1 1 2 (by decide) (by decide) (by decide),
            hne 0 1 3 4 (by decide) (by decide) (by decide),
            hne 0 1 3 5 (by decide) (by decide) (by decide),
            hne 0 1 4 5 (by decide) (by decide) (by decide)⟩,
           ⟨hne 0 2 1 2 (by decide) (by decide) (by decide),
            hne 0 2 3 4 (by decide) (by decide) (by decide),
            hne 0 2 3 5 (by decide) (by decide) (by decide),
            hne 0 2 4 5 (by decide) (by decide) (by decide)⟩,
           ⟨hne 1 2 3 4 (by decide) (by decide) (by decide),
            hne 1 2 3 5 (by decide) (by decide) (by decide),
            hne 1 2 4 5 (by decide) (by decide) (by decide)⟩,
           ⟨hne 3 4 3 5 (by decide) (by decide) (by decide),
            hne 3 4 4 5 (by decide) (by decide) (by decide)⟩,
           hne 3 5 4 5 (by decide) (by decide) (by decide)⟩
  have hxor1 := f2_3_lexPow_rainbow_xor_zero k (f 0) (f 1) (f 2)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (hne 0 1 0 2 (by decide) (by decide) (by decide))
    (hne 0 1 1 2 (by decide) (by decide) (by decide))
    (hne 0 2 1 2 (by decide) (by decide) (by decide))
  have hxor2 := f2_3_lexPow_rainbow_xor_zero k (f 3) (f 4) (f 5)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (hne 3 4 3 5 (by decide) (by decide) (by decide))
    (hne 3 4 4 5 (by decide) (by decide) (by decide))
    (hne 3 5 4 5 (by decide) (by decide) (by decide))
  exact fano_no_disjoint_xor_zero_triples _ _ _ _ _ _ hnd hxor1 hxor2

theorem f2_3_lexPow_no_Bowtie (k : ℕ) : ¬ HasRainbow (f2_3_lexPow k) graphBowtie := by
  rintro ⟨f, hrain⟩
  have hne : ∀ a b c d : Fin 5, graphBowtie.Adj a b → graphBowtie.Adj c d →
      s(a, b) ≠ s(c, d) →
      (f2_3_lexPow k).color (f a) (f b) ≠ (f2_3_lexPow k).color (f c) (f d) :=
    fun a b c d h1 h2 hs hc => hs (hrain h1 h2 hc)
  have hnd : [(f2_3_lexPow k).color (f 0) (f 1), (f2_3_lexPow k).color (f 0) (f 2),
              (f2_3_lexPow k).color (f 1) (f 2), (f2_3_lexPow k).color (f 0) (f 3),
              (f2_3_lexPow k).color (f 0) (f 4), (f2_3_lexPow k).color (f 3) (f 4)].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    exact ⟨⟨hne 0 1 0 2 (by decide) (by decide) (by decide),
            hne 0 1 1 2 (by decide) (by decide) (by decide),
            hne 0 1 0 3 (by decide) (by decide) (by decide),
            hne 0 1 0 4 (by decide) (by decide) (by decide),
            hne 0 1 3 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 0 2 1 2 (by decide) (by decide) (by decide),
            hne 0 2 0 3 (by decide) (by decide) (by decide),
            hne 0 2 0 4 (by decide) (by decide) (by decide),
            hne 0 2 3 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 1 2 0 3 (by decide) (by decide) (by decide),
            hne 1 2 0 4 (by decide) (by decide) (by decide),
            hne 1 2 3 4 (by decide) (by decide) (by decide)⟩,
           ⟨hne 0 3 0 4 (by decide) (by decide) (by decide),
            hne 0 3 3 4 (by decide) (by decide) (by decide)⟩,
           hne 0 4 3 4 (by decide) (by decide) (by decide)⟩
  have hxor1 := f2_3_lexPow_rainbow_xor_zero k (f 0) (f 1) (f 2)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (hne 0 1 0 2 (by decide) (by decide) (by decide))
    (hne 0 1 1 2 (by decide) (by decide) (by decide))
    (hne 0 2 1 2 (by decide) (by decide) (by decide))
  have hxor2 := f2_3_lexPow_rainbow_xor_zero k (f 0) (f 3) (f 4)
    (f.injective.ne (by decide)) (f.injective.ne (by decide)) (f.injective.ne (by decide))
    (hne 0 3 0 4 (by decide) (by decide) (by decide))
    (hne 0 3 3 4 (by decide) (by decide) (by decide))
    (hne 0 4 3 4 (by decide) (by decide) (by decide))
  exact fano_no_disjoint_xor_zero_triples _ _ _ _ _ _ hnd hxor1 hxor2

/-- Exact set of all 7 supergraphs of `2K_3` or `Bowtie` at $e(G) = 7$. -/
abbrev graph2K3_bridge : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 3)]
abbrev graph2K3_leaf : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (0, 6)]
abbrev graph2K3_disjK2 : SimpleGraph (Fin 8) :=
  graphOfEdges 8 [(0, 1), (0, 2), (1, 2), (3, 4), (3, 5), (4, 5), (6, 7)]
abbrev graphBowtie_centerLeaf : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (0, 5)]
abbrev graphBowtie_wingLeaf : SimpleGraph (Fin 6) :=
  graphOfEdges 6 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 5)]
abbrev graphBowtie_disjK2 : SimpleGraph (Fin 7) :=
  graphOfEdges 7 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (5, 6)]
abbrev graphK1P4 : SimpleGraph (Fin 5) :=
  graphOfEdges 5 [(0, 1), (0, 2), (1, 2), (0, 3), (0, 4), (3, 4), (1, 3)]

private lemma hasRainbow_of_sub {n m t r k : ℕ} {c : BalancedColoring n m t}
    {C : SimpleGraph (Fin r)} {H : SimpleGraph (Fin k)}
    (e : Fin r ↪ Fin k) (hadj : ∀ u v : Fin r, C.Adj u v → H.Adj (e u) (e v))
    (hH : HasRainbow c H) : HasRainbow c C := by
  rcases hH with ⟨f, hrain⟩
  refine ⟨e.trans f, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  have hsym := hrain (hadj u₁ v₁ h1) (hadj u₂ v₂ h2) hcol
  rw [Sym2.eq_iff] at hsym ⊢
  rcases hsym with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inl ⟨e.injective hA, e.injective hB⟩
  · exact Or.inr ⟨e.injective hA, e.injective hB⟩

private theorem not_hasBalancedRainbowProperty_m7_of_sub {k : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hedges : H.edgeFinset.card = 7)
    (hsub : ∀ n t (c : BalancedColoring n 7 t),
      HasRainbow c H → HasRainbow c graph2K3 ∨ HasRainbow c graphBowtie) :
    ¬ HasBalancedRainbowProperty H := by
  rintro ⟨t₀, hall⟩
  have hlt := t_f23_ge_succ t₀
  have hord := pow8_eq_f23 t₀
  generalize hm_eq : H.edgeFinset.card = m at hall
  rw [hedges] at hm_eq
  subst hm_eq
  have hgeneral : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (c : BalancedColoring n1 7 (t_f23 t₀)),
      ¬ HasRainbow c graph2K3 → ¬ HasRainbow c graphBowtie →
      ¬ HasRainbow (hn ▸ c : BalancedColoring n2 7 (t_f23 t₀)) H := by
    intro n1 n2 hn c h1 h2 hH
    subst hn
    rcases hsub _ _ c hH with hk | hb
    · exact h1 hk
    · exact h2 hb
  exact hgeneral hord (f2_3_lexPow t₀) (f2_3_lexPow_no_2K3 t₀) (f2_3_lexPow_no_Bowtie t₀)
    (hall (t_f23 t₀) (by omega) (hord ▸ f2_3_lexPow t₀))

private lemma card_edgeFinset_eq_of_sum_deg {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (e : ℕ) (h : ∑ v : Fin k, (Finset.univ.filter (H.Adj v)).card = 2 * e) :
    H.edgeFinset.card = e := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin k, H.degree v = (Finset.univ.filter (H.Adj v)).card := by
    intro v; rw [SimpleGraph.degree]; congr 1; ext w; simp
  simp_rw [hdeg] at hhand
  omega

theorem not_hasBalancedRainbowProperty_2K3_bridge :
    ¬ HasBalancedRainbowProperty graph2K3_bridge :=
  not_hasBalancedRainbowProperty_m7_of_sub graph2K3_bridge
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inl (hasRainbow_of_sub (Function.Embedding.refl (Fin 6)) (by decide) h)

theorem not_hasBalancedRainbowProperty_2K3_leaf :
    ¬ HasBalancedRainbowProperty graph2K3_leaf :=
  not_hasBalancedRainbowProperty_m7_of_sub graph2K3_leaf
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inl (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

theorem not_hasBalancedRainbowProperty_2K3_disjK2 :
    ¬ HasBalancedRainbowProperty graph2K3_disjK2 :=
  not_hasBalancedRainbowProperty_m7_of_sub graph2K3_disjK2
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inl (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

theorem not_hasBalancedRainbowProperty_Bowtie_centerLeaf :
    ¬ HasBalancedRainbowProperty graphBowtie_centerLeaf :=
  not_hasBalancedRainbowProperty_m7_of_sub graphBowtie_centerLeaf
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inr (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

theorem not_hasBalancedRainbowProperty_Bowtie_wingLeaf :
    ¬ HasBalancedRainbowProperty graphBowtie_wingLeaf :=
  not_hasBalancedRainbowProperty_m7_of_sub graphBowtie_wingLeaf
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inr (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

theorem not_hasBalancedRainbowProperty_Bowtie_disjK2 :
    ¬ HasBalancedRainbowProperty graphBowtie_disjK2 :=
  not_hasBalancedRainbowProperty_m7_of_sub graphBowtie_disjK2
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inr (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

theorem not_hasBalancedRainbowProperty_K1P4 :
    ¬ HasBalancedRainbowProperty graphK1P4 :=
  not_hasBalancedRainbowProperty_m7_of_sub graphK1P4
    (card_edgeFinset_eq_of_sum_deg _ 7 (by decide)) fun _ _ _ h =>
    Or.inr (hasRainbow_of_sub (Fin.castLEEmb (by decide)) (by decide) h)

/-! ### Section 4: Gallai Disconnected-Color Lemma & Universal Zero-Rainbow-Color Impossibility (Theorem 1) -/

/-- Simple graph of edges of color `d` for a symmetric coloring `col : Fin n → Fin n → Fin m`. -/
def colorSimpleGraph {n m : ℕ} (col : Fin n → Fin n → Fin m)
    (hsym : ∀ u v, col u v = col v u) (d : Fin m) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ col u v = d
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [hsym]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma adj_reachable {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.Reachable u v :=
  ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil⟩

private lemma walk_ne_first_adj {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hne : u ≠ v) : ∃ y, G.Adj u y := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons h _ => exact ⟨_, h⟩

private lemma reach_const_to_outside {n m : ℕ} {col : Fin n → Fin n → Fin m}
    (hsym : ∀ u v, col u v = col v u)
    {d : Fin m}
    (hforce : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      col u v = d → col u w ≠ d → col v w ≠ d → col u w = col v w)
    {u₁ u₂ v : Fin n}
    (hreach : (colorSimpleGraph col hsym d).Reachable u₁ u₂)
    (hnot : ¬ (colorSimpleGraph col hsym d).Reachable u₁ v) :
    col u₁ v = col u₂ v := by
  refine hreach.elim fun w => ?_
  have hwalk : ∀ {a c : Fin n} (p : (colorSimpleGraph col hsym d).Walk a c),
      ¬ (colorSimpleGraph col hsym d).Reachable a v → col a v = col c v := by
    intro a c p
    induction p with
    | nil => intro _; rfl
    | @cons a b c hab _ ih =>
        intro hnot_a
        have hnot_b : ¬ (colorSimpleGraph col hsym d).Reachable b v := fun hb =>
          hnot_a ((adj_reachable hab).trans hb)
        have hne_av : a ≠ v := fun h => hnot_a (h ▸ SimpleGraph.Reachable.refl a)
        have hne_bv : b ≠ v := fun h => hnot_b (h ▸ SimpleGraph.Reachable.refl b)
        have hcol_av : col a v ≠ d := fun hc => hnot_a (adj_reachable ⟨hne_av, hc⟩)
        have hcol_bv : col b v ≠ d := fun hc => hnot_b (adj_reachable ⟨hne_bv, hc⟩)
        exact (hforce a b v hab.1 hne_av hne_bv hab.2 hcol_av hcol_bv).trans (ih hnot_b)
  exact hwalk w hnot

private lemma exists_x_adj_in_comp {n' : ℕ} {col : Fin (n' + 1) → Fin (n' + 1) → Fin 3}
    (hsym : ∀ u v, col u v = col v u) {d : Fin 3}
    {col' : Fin n' → Fin n' → Fin 3}
    (hcol' : ∀ a b : Fin n', col' a b = col a.castSucc b.castSucc)
    (hsym' : ∀ a b, col' a b = col' b a)
    {x : Fin (n' + 1)} (hx : x.val = n')
    {z : Fin n'} (hreach : (colorSimpleGraph col hsym d).Reachable z.castSucc x) :
    ∃ w : Fin n', (colorSimpleGraph col' hsym' d).Reachable z w ∧ col w.castSucc x = d := by
  refine hreach.elim fun p => ?_
  have hcast : ∀ {a b : Fin (n' + 1)} (w : (colorSimpleGraph col hsym d).Walk a b)
      (a0 : Fin n') (ha0 : a = a0.castSucc) (hb : b = x),
      ∃ w0 : Fin n', (colorSimpleGraph col' hsym' d).Reachable a0 w0 ∧ col w0.castSucc x = d := by
    intro a b w
    induction w with
    | nil =>
        intro a0 ha0 hb
        have hlt : a0.val < n' := a0.isLt
        have h1 : a0.castSucc.val = a0.val := rfl
        have h2 : x.val = n' := hx
        omega
    | @cons a u b hau q ih =>
        intro a0 ha0 hb
        by_cases hux : u = x
        · refine ⟨a0, SimpleGraph.Reachable.refl a0, ?_⟩
          rw [← ha0, ← hux]; exact hau.2
        · have hu_lt : u.val < n' := by
            have := u.isLt
            have hne : u.val ≠ n' := fun heq => hux (Fin.ext (by omega))
            omega
          let u0 : Fin n' := ⟨u.val, hu_lt⟩
          have hu_eq : u = u0.castSucc := Fin.ext rfl
          have hadj' : (colorSimpleGraph col' hsym' d).Adj a0 u0 := by
            refine ⟨fun h => hau.1 (ha0.trans ((congrArg Fin.castSucc h).trans hu_eq.symm)), ?_⟩
            rw [hcol', ← ha0, ← hu_eq]; exact hau.2
          rcases ih u0 hu_eq hb with ⟨w0, hr, hw⟩
          exact ⟨w0, (adj_reachable hadj').trans hr, hw⟩
  exact hcast p z rfl rfl

private lemma exists_neighbor_of_last {n' : ℕ} {col : Fin (n' + 1) → Fin (n' + 1) → Fin 3}
    (hsym : ∀ u v, col u v = col v u) {d : Fin 3}
    (hx : ∀ u v : Fin (n' + 1), (colorSimpleGraph col hsym d).Reachable u v)
    (hn' : 0 < n') :
    ∃ y : Fin n', col y.castSucc ⟨n', Nat.lt_succ_self n'⟩ = d := by
  let x : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
  let z0 : Fin (n' + 1) := ⟨0, Nat.succ_pos n'⟩
  have hxz : x ≠ z0 := fun h => by
    have := congrArg Fin.val h; simp [x, z0] at this; omega
  refine (hx x z0).elim fun w => ?_
  rcases walk_ne_first_adj w hxz with ⟨y, hxy⟩
  have hyx : y ≠ x := hxy.1.symm
  have hy_lt : y.val < n' := by
    have := y.isLt
    have hne : y.val ≠ n' := fun h => hyx (Fin.ext h)
    omega
  refine ⟨⟨y.val, hy_lt⟩, ?_⟩
  change col (⟨y.val, hy_lt⟩ : Fin n').castSucc x = d
  rw [hsym]; exact hxy.2

/-- **Gallai Disconnected-Color Lemma**: In any symmetric rainbow-triangle-free 3-coloring
of `K_n` (`2 ≤ n`), at least one color graph is disconnected (not all pairs are reachable). -/
theorem gallai_exists_disconnected_color :
    ∀ (n : ℕ) (col : Fin n → Fin n → Fin 3)
      (hsym : ∀ u v, col u v = col v u),
      (∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
        col u v ≠ col u w → col u v ≠ col v w → col u w ≠ col v w → False) →
      2 ≤ n → ∃ d : Fin 3, ∃ u v : Fin n, ¬ (colorSimpleGraph col hsym d).Reachable u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro col hsym hrain hn2
      by_cases hn4 : n ≤ 3
      · -- Base cases n = 2 and n = 3
        have h23 : n = 2 ∨ n = 3 := by omega
        rcases h23 with rfl | rfl
        · -- n = 2: pick d ≠ col 0 1
          let d : Fin 3 := if col 0 1 = 0 then 1 else 0
          have hd : d ≠ col 0 1 := by
            dsimp [d]; split_ifs with h
            · rw [h]; decide
            · exact Ne.symm h
          refine ⟨d, 0, 1, ?_⟩
          intro hreach
          refine hreach.elim fun w => ?_
          rcases walk_ne_first_adj w (by decide : (0 : Fin 2) ≠ 1) with ⟨b, h0b⟩
          have hb1 : b = 1 := by fin_cases b <;> [exact (h0b.1 rfl).elim; rfl]
          subst hb1; exact hd h0b.2.symm
        · -- n = 3: 3 pairs cannot give ≥ 2 edges to all 3 colors
          have hfin3 : ∀ c01 c02 c12 : Fin 3, ∃ d : Fin 3,
              ¬ ((d = c01 ∧ d = c02) ∨ (d = c01 ∧ d = c12) ∨ (d = c02 ∧ d = c12)) := by
            decide +kernel
          rcases hfin3 (col 0 1) (col 0 2) (col 1 2) with ⟨d, hd⟩
          have hno_edge : (colorSimpleGraph col hsym d).Reachable 0 1 →
              (colorSimpleGraph col hsym d).Reachable 0 2 →
              (colorSimpleGraph col hsym d).Reachable 1 2 → False := by
            intro h01 h02 h12
            -- A vertex can reach the others only if it has an incident edge of color d!
            have hdeg_pos : ∀ a : Fin 3, ∃ b : Fin 3, a ≠ b ∧ col a b = d := by
              intro a
              let other : Fin 3 := if a = 0 then 1 else 0
              have ha_ne : a ≠ other := by dsimp [other]; fin_cases a <;> decide
              have hr : (colorSimpleGraph col hsym d).Reachable a other := by
                fin_cases a <;> dsimp [other]
                · exact h01
                · exact h01.symm
                · exact h02.symm
              refine hr.elim fun w => ?_
              rcases walk_ne_first_adj w ha_ne with ⟨b, hab⟩
              exact ⟨b, hab.1, hab.2⟩
            rcases hdeg_pos 0 with ⟨b0, hb0, hc0⟩
            rcases hdeg_pos 1 with ⟨b1, hb1, hc1⟩
            rcases hdeg_pos 2 with ⟨b2, hb2, hc2⟩
            have h0 : col 0 1 = d ∨ col 0 2 = d := by
              fin_cases b0
              · exact (hb0 rfl).elim
              · exact Or.inl hc0
              · exact Or.inr hc0
            have h1 : col 0 1 = d ∨ col 1 2 = d := by
              fin_cases b1
              · rw [hsym] at hc1; exact Or.inl hc1
              · exact (hb1 rfl).elim
              · exact Or.inr hc1
            have h2 : col 0 2 = d ∨ col 1 2 = d := by
              fin_cases b2
              · rw [hsym] at hc2; exact Or.inl hc2
              · rw [hsym] at hc2; exact Or.inr hc2
              · exact (hb2 rfl).elim
            rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
            · exact hd (Or.inl ⟨h0.symm, h2.symm⟩)
            · exact hd (Or.inr (Or.inl ⟨h0.symm, h2.symm⟩))
            · exact hd (Or.inl ⟨h0.symm, h2.symm⟩)
            · exact hd (Or.inr (Or.inl ⟨h0.symm, h1.symm⟩))
            · exact hd (Or.inl ⟨h1.symm, h0.symm⟩)
            · exact hd (Or.inl ⟨h1.symm, h0.symm⟩)
            · exact hd (Or.inr (Or.inr ⟨h0.symm, h1.symm⟩))
            · exact hd (Or.inr (Or.inr ⟨h0.symm, h1.symm⟩))
          by_contra hall
          push Not at hall
          exact hno_edge (hall d 0 1) (hall d 0 2) (hall d 1 2)
      · -- Inductive step: n ≥ 4, write n = n' + 1 with n' ≥ 3
        obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
        have hn'_ge2 : 2 ≤ n' := by omega
        by_contra hall
        push Not at hall
        let col' : Fin n' → Fin n' → Fin 3 := fun a b => col a.castSucc b.castSucc
        have hsym' : ∀ a b, col' a b = col' b a := fun a b => hsym a.castSucc b.castSucc
        have hrain' : ∀ u v w : Fin n', u ≠ v → u ≠ w → v ≠ w →
            col' u v ≠ col' u w → col' u v ≠ col' v w → col' u w ≠ col' v w → False :=
          fun u v w h1 h2 h3 c1 c2 c3 => hrain u.castSucc v.castSucc w.castSucc
            (fun h => h1 (Fin.castSucc_inj.mp h)) (fun h => h2 (Fin.castSucc_inj.mp h))
            (fun h => h3 (Fin.castSucc_inj.mp h)) c1 c2 c3
        rcases ih n' (by omega) col' hsym' hrain' hn'_ge2 with ⟨d, u₀, v₀, hnot_uv⟩
        -- Other two colors d0, d1 distinct from d
        let d0 : Fin 3 := ⟨(d.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
        let d1 : Fin 3 := ⟨(d.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
        have hd0_ne : d0 ≠ d := fun h => by
          have := congrArg Fin.val h; fin_cases d <;> simp [d0] at this
        have hd1_ne : d1 ≠ d := fun h => by
          have := congrArg Fin.val h; fin_cases d <;> simp [d1] at this
        have hd01_ne : d0 ≠ d1 := fun h => by
          have := congrArg Fin.val h; fin_cases d <;> simp [d0, d1] at this
        let x : Fin (n' + 1) := ⟨n', Nat.lt_succ_self n'⟩
        rcases exists_neighbor_of_last hsym (hall d0) (by omega) with ⟨y0, hy0⟩
        rcases exists_neighbor_of_last hsym (hall d1) (by omega) with ⟨y1, hy1⟩
        have hrain_force : ∀ a b e : Fin n', a ≠ b → a ≠ e → b ≠ e →
            col' a b = d → col' a e ≠ d → col' b e ≠ d → col' a e = col' b e := by
          intro a b e h1 h2 h3 hab hae hbe
          by_contra hc; exact hrain' a b e h1 h2 h3 (hab ▸ hae.symm) (hab ▸ hbe.symm) hc
        have hx_ne : ∀ z : Fin n', z.castSucc ≠ x := fun z h => by
          have := congrArg Fin.val h; simp [x] at this; exact Nat.ne_of_lt z.isLt this
        by_cases hy01 : (colorSimpleGraph col' hsym' d).Reachable y0 y1
        · -- Case 1: y0 and y1 are in the same G'_d-component; pick z ∈ {u₀, v₀} outside it
          have hz_ex : ∃ z : Fin n', ¬ (colorSimpleGraph col' hsym' d).Reachable y0 z := by
            by_cases h1 : (colorSimpleGraph col' hsym' d).Reachable y0 u₀
            · exact ⟨v₀, fun h2 => hnot_uv (h1.symm.trans h2)⟩
            · exact ⟨u₀, h1⟩
          rcases hz_ex with ⟨z, hz_not⟩
          rcases exists_x_adj_in_comp hsym (fun _ _ => rfl) hsym' rfl (hall d z.castSucc x) with
            ⟨w, hzw, hwx⟩
          have hw_not_y0 : ¬ (colorSimpleGraph col' hsym' d).Reachable y0 w := fun h =>
            hz_not (h.trans hzw.symm)
          have hw_not_y1 : ¬ (colorSimpleGraph col' hsym' d).Reachable w y1 := fun h =>
            hw_not_y0 (hy01.trans h.symm)
          have hwy0_ne : w.castSucc ≠ y0.castSucc := fun h => by
            have heq := Fin.castSucc_inj.mp h; subst heq; exact hw_not_y0 (SimpleGraph.Reachable.refl _)
          have hwy1_ne : w.castSucc ≠ y1.castSucc := fun h => by
            have heq := Fin.castSucc_inj.mp h; subst heq; exact hw_not_y1 (SimpleGraph.Reachable.refl _)
          have hwy0_nd : col w.castSucc y0.castSucc ≠ d := fun hc =>
            hw_not_y0 (adj_reachable (G := colorSimpleGraph col' hsym' d)
              ⟨fun h => hwy0_ne (congrArg Fin.castSucc h), hc⟩).symm
          have hwy1_nd : col w.castSucc y1.castSucc ≠ d := fun hc =>
            hw_not_y1 (adj_reachable (G := colorSimpleGraph col' hsym' d)
              ⟨fun h => hwy1_ne (congrArg Fin.castSucc h), hc⟩)
          have hcol0 : col w.castSucc y0.castSucc = d0 := by
            by_contra hne
            exact hrain w.castSucc y0.castSucc x hwy0_ne (hx_ne w) (hx_ne y0)
              (by rw [hwx]; exact hwy0_nd)
              (by rw [hy0]; exact hne)
              (by rw [hwx, hy0]; exact hd0_ne.symm)
          have hcol1 : col w.castSucc y1.castSucc = d1 := by
            by_contra hne
            exact hrain w.castSucc y1.castSucc x hwy1_ne (hx_ne w) (hx_ne y1)
              (by rw [hwx]; exact hwy1_nd)
              (by rw [hy1]; exact hne)
              (by rw [hwx, hy1]; exact hd1_ne.symm)
          have hreach_eq : col' y0 w = col' y1 w :=
            reach_const_to_outside hsym' hrain_force hy01 (fun h => hw_not_y0 h)
          have hfin_eq : col w.castSucc y0.castSucc = col w.castSucc y1.castSucc := by
            rw [hsym w.castSucc y0.castSucc, hsym w.castSucc y1.castSucc]
            exact hreach_eq
          exact hd01_ne (hcol0.symm.trans (hfin_eq.trans hcol1))
        · -- Case 2: y0 and y1 are in distinct G'_d-components
          rcases exists_x_adj_in_comp hsym (fun _ _ => rfl) hsym' rfl (hall d y0.castSucc x) with
            ⟨w0, hy0w0, hw0x⟩
          rcases exists_x_adj_in_comp hsym (fun _ _ => rfl) hsym' rfl (hall d y1.castSucc x) with
            ⟨w1, hy1w1, hw1x⟩
          have hw1_not_y0 : ¬ (colorSimpleGraph col' hsym' d).Reachable y0 w1 := fun h =>
            hy01 (h.trans hy1w1.symm)
          have hw0_not_y1 : ¬ (colorSimpleGraph col' hsym' d).Reachable w0 y1 := fun h =>
            hy01 (hy0w0.trans h)
          have hne_w1y0 : w1.castSucc ≠ y0.castSucc := fun h => by
            have heq := Fin.castSucc_inj.mp h; subst heq; exact hw1_not_y0 (SimpleGraph.Reachable.refl _)
          have hne_w0y1 : w0.castSucc ≠ y1.castSucc := fun h => by
            have heq := Fin.castSucc_inj.mp h; subst heq; exact hw0_not_y1 (SimpleGraph.Reachable.refl _)
          have hnd_w1y0 : col w1.castSucc y0.castSucc ≠ d := fun hc =>
            hw1_not_y0 (adj_reachable (G := colorSimpleGraph col' hsym' d)
              ⟨fun h => hne_w1y0 (congrArg Fin.castSucc h), hc⟩).symm
          have hnd_w0y1 : col w0.castSucc y1.castSucc ≠ d := fun hc =>
            hw0_not_y1 (adj_reachable (G := colorSimpleGraph col' hsym' d)
              ⟨fun h => hne_w0y1 (congrArg Fin.castSucc h), hc⟩)
          have hcol0 : col w1.castSucc y0.castSucc = d0 := by
            by_contra hne
            exact hrain w1.castSucc y0.castSucc x hne_w1y0 (hx_ne w1) (hx_ne y0)
              (by rw [hw1x]; exact hnd_w1y0)
              (by rw [hy0]; exact hne)
              (by rw [hw1x, hy0]; exact hd0_ne.symm)
          have hcol1 : col w0.castSucc y1.castSucc = d1 := by
            by_contra hne
            exact hrain w0.castSucc y1.castSucc x hne_w0y1 (hx_ne w0) (hx_ne y1)
              (by rw [hw0x]; exact hnd_w0y1)
              (by rw [hy1]; exact hne)
              (by rw [hw0x, hy1]; exact hd1_ne.symm)
          have h1 : col' y0 w1 = col' w0 w1 :=
            reach_const_to_outside hsym' hrain_force hy0w0 (fun h => hw1_not_y0 h)
          have h2 : col' y1 w0 = col' w1 w0 :=
            reach_const_to_outside hsym' hrain_force hy1w1 (fun h => hw0_not_y1 h.symm)
          have hfin_eq : col w1.castSucc y0.castSucc = col w0.castSucc y1.castSucc := by
            calc col w1.castSucc y0.castSucc = col' y0 w1 := hsym _ _
              _ = col' w0 w1 := h1
              _ = col' w1 w0 := hsym' _ _
              _ = col' y1 w0 := h2.symm
              _ = col w0.castSucc y1.castSucc := hsym _ _
          exact hd01_ne (hcol0.symm.trans (hfin_eq.trans hcol1))

/-- **Theorem 1 (Universal Zero-Rainbow-Color Impossibility, All $m \ge 3, t \ge 1$)**:
In every balanced $m$-coloring of $K_{mt+1}$ ($m \ge 3, t \ge 1$), every color `c0 : Fin m`
appears as an edge of at least one rainbow triangle. -/
theorem exists_rainbow_triangle_of_color {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) (ht : 1 ≤ t) (c0 : Fin m) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      c.color u v = c0 ∧ c.color u w ≠ c0 ∧ c.color v w ≠ c0 ∧ c.color u w ≠ c.color v w := by
  classical
  by_contra hno
  push Not at hno
  -- Helper: any edge of color c0 plus a third vertex not incident to any c0-edge to its endpoints forces equal colors!
  have htri_force : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      c.color u v = c0 → c.color u w ≠ c0 → c.color v w ≠ c0 → c.color u w = c.color v w :=
    fun u v w huv huw hvw hc_uv hc_uw hc_vw => hno u v w huv huw hvw hc_uv hc_uw hc_vw
  let G0 := colorSimpleGraph c.color c.symm c0
  -- Step 1: G0 must be connected on Fin n!
  have hG0_conn : ∀ u v : Fin n, G0.Reachable u v := by
    intro u v
    by_contra hnot_uv
    let C : Finset (Fin n) := Finset.univ.filter (fun w => G0.Reachable u w)
    have hC_ge : t + 1 ≤ C.card := by
      have hsub : insert u (c.colorNeighbors u c0) ⊆ C := by
        intro w hw
        rw [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
        · rcases c.mem_colorNeighbors.mp hw with ⟨hwu, hwc⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, adj_reachable ⟨hwu.symm, hwc⟩⟩
      have hu_not : u ∉ c.colorNeighbors u c0 := fun h => (c.mem_colorNeighbors.mp h).1 rfl
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hu_not, c.card_colorNeighbors] at hcard
      omega
    have hv_not_C : v ∉ C := fun h => hnot_uv (Finset.mem_filter.mp h).2
    have hv_all : ∀ a ∈ C, c.color a v = c.color u v := by
      intro a ha
      have hreach : G0.Reachable u a := (Finset.mem_filter.mp ha).2
      exact (reach_const_to_outside c.symm htri_force hreach hnot_uv).symm
    have hsub_nbr : C ⊆ c.colorNeighbors v (c.color u v) := by
      intro a ha
      have hav_ne : a ≠ v := fun he => hv_not_C (he ▸ ha)
      exact c.mem_colorNeighbors.mpr ⟨hav_ne, by rw [c.symm]; exact hv_all a ha⟩
    have hcard := Finset.card_le_card hsub_nbr
    rw [c.card_colorNeighbors] at hcard
    omega
  -- Step 2: Partition colors into {c0}, {a}, and [m]\{c0, a} (containing b)
  let a : Fin m := if c0.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  let b : Fin m := if c0.val ≤ 1 then ⟨2, by omega⟩ else ⟨1, by omega⟩
  have ha_ne : a ≠ c0 := fun h => by
    have := congrArg Fin.val h; dsimp [a] at this; split_ifs at this <;> simp at this <;> omega
  have hb_ne : b ≠ c0 := fun h => by
    have := congrArg Fin.val h; dsimp [b] at this; split_ifs at this <;> simp at this <;> omega
  have hab_ne : a ≠ b := fun h => by
    have := congrArg Fin.val h; dsimp [a, b] at this; (split_ifs at this <;> simp at this); all_goals omega
  let macroCol (u v : Fin n) : Fin 3 :=
    if c.color u v = c0 then 0 else if c.color u v = a then 1 else 2
  have hmsym : ∀ u v, macroCol u v = macroCol v u := fun u v => by simp [macroCol, c.symm]
  have hmrain : ∀ u v w : Fin n, u ≠ v → u ≠ w → v ≠ w →
      macroCol u v ≠ macroCol u w → macroCol u v ≠ macroCol v w → macroCol u w ≠ macroCol v w → False := by
    intro u v w huv huw hvw m12 m13 m23
    have h0 : macroCol u v = 0 ∨ macroCol u w = 0 ∨ macroCol v w = 0 := by
      have : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z → (x = 0 ∨ y = 0 ∨ z = 0) := by decide +kernel
      exact this _ _ _ m12 m13 m23
    have h0_iff : ∀ p q : Fin n, macroCol p q = 0 ↔ c.color p q = c0 := fun p q => by
      dsimp [macroCol]; split_ifs with h1 h2 <;> simp [h1]
    have hne0_iff : ∀ p q : Fin n, macroCol p q ≠ 0 ↔ c.color p q ≠ c0 := fun p q =>
      not_congr (h0_iff p q)
    rcases h0 with h | h | h
    · exact m23 (by
        have heq := hno u v w huv huw hvw ((h0_iff _ _).mp h)
          ((hne0_iff _ _).mp (by rw [h] at m12; exact m12.symm))
          ((hne0_iff _ _).mp (by rw [h] at m13; exact m13.symm))
        dsimp [macroCol]; rw [heq])
    · exact m13 (by
        have heq := hno u w v huw huv hvw.symm ((h0_iff _ _).mp h)
          ((hne0_iff _ _).mp (by rw [h] at m12; exact m12))
          ((hne0_iff _ _).mp (by rw [hmsym v w, h] at m23; exact m23.symm))
        rw [c.symm w v] at heq
        dsimp [macroCol]; rw [heq])
    · exact m12 (by
        have heq := hno v w u hvw huv.symm huw.symm ((h0_iff _ _).mp h)
          ((hne0_iff _ _).mp (by rw [hmsym v u]; rw [h] at m13; exact m13))
          ((hne0_iff _ _).mp (by rw [hmsym w u]; rw [h] at m23; exact m23))
        rw [c.symm v u, c.symm w u] at heq
        dsimp [macroCol]; rw [heq])
  have hn2 : 2 ≤ n := by nlinarith
  rcases gallai_exists_disconnected_color n macroCol hmsym hmrain hn2 with ⟨d, u₀, v₀, hnot_uv⟩
  have hd_ne0 : d ≠ 0 := by
    intro hd0; subst hd0
    apply hnot_uv
    refine (hG0_conn u₀ v₀).elim fun w => ⟨?_⟩
    have hwalk : ∀ {p q : Fin n}, G0.Walk p q → (colorSimpleGraph macroCol hmsym 0).Walk p q := by
      intro p q path
      induction path with
      | nil => exact SimpleGraph.Walk.nil
      | @cons p q r hpq _ ih =>
          exact SimpleGraph.Walk.cons ⟨hpq.1, by dsimp [macroCol]; rw [if_pos hpq.2]⟩ ih
    exact hwalk w
  let c_rep : Fin m := if d = 1 then a else b
  have hc_rep_ne : c_rep ≠ c0 := by dsimp [c_rep]; split_ifs <;> assumption
  have hmacro_rep : ∀ p q : Fin n, c.color p q = c_rep → macroCol p q = d := by
    intro p q hcol
    dsimp [macroCol, c_rep] at hcol ⊢
    fin_cases d
    · exact (hd_ne0 rfl).elim
    · simp at hcol; rw [hcol, if_neg ha_ne, if_pos rfl]; rfl
    · simp at hcol; rw [hcol, if_neg hb_ne, if_neg hab_ne.symm]; rfl
  let C : Finset (Fin n) := Finset.univ.filter (fun w => (colorSimpleGraph macroCol hmsym d).Reachable u₀ w)
  have hC_ge : t + 1 ≤ C.card := by
    have hsub : insert u₀ (c.colorNeighbors u₀ c_rep) ⊆ C := by
      intro w hw; rw [Finset.mem_insert] at hw
      rcases hw with rfl | hw
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      · rcases c.mem_colorNeighbors.mp hw with ⟨hwu, hwc⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          adj_reachable ⟨hwu.symm, hmacro_rep _ _ hwc⟩⟩
    have hu_not : u₀ ∉ c.colorNeighbors u₀ c_rep := fun h => (c.mem_colorNeighbors.mp h).1 rfl
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, c.card_colorNeighbors] at hcard
    omega
  -- Walk in G0 from u₀ ∈ C to v₀ ∉ C crosses C into Cᶜ via some c0-edge (p, q)
  have hcross : ∃ p ∈ C, ∃ q ∉ C, c.color p q = c0 := by
    refine (hG0_conn u₀ v₀).elim fun w => ?_
    have hwalk : ∀ {p q : Fin n} (path : G0.Walk p q),
        p ∈ C → q ∉ C → ∃ x ∈ C, ∃ y ∉ C, c.color x y = c0 := by
      intro p q path
      induction path with
      | nil => intro hp hq; exact (hq hp).elim
      | @cons x y z hxy _ ih =>
          intro hx hz
          by_cases hy : y ∈ C
          · exact ih hy hz
          · exact ⟨x, hx, y, hy, hxy.2⟩
    exact hwalk w
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩)
      (fun h => hnot_uv (Finset.mem_filter.mp h).2)
  rcases hcross with ⟨p, hpC, q, hqC, hcpq⟩
  have hnot_pq : ¬ (colorSimpleGraph macroCol hmsym d).Reachable p q := fun h =>
    hqC (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hpC).2).trans h⟩)
  have hmacro_force : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z →
      macroCol x y = d → macroCol x z ≠ d → macroCol y z ≠ d → macroCol x z = macroCol y z := by
    intro x y z h1 h2 h3 mxy mxz myz
    by_contra hne
    exact hmrain x y z h1 h2 h3 (mxy ▸ mxz.symm) (mxy ▸ myz.symm) hne
  have hq_all : C ⊆ c.colorNeighbors q c0 := by
    intro z hz
    have hzq : z ≠ q := fun h => hqC (h ▸ hz)
    have hr_pz : (colorSimpleGraph macroCol hmsym d).Reachable p z :=
      ((Finset.mem_filter.mp hpC).2).symm.trans (Finset.mem_filter.mp hz).2
    have hmzq : macroCol z q = macroCol p q :=
      (reach_const_to_outside hmsym hmacro_force hr_pz hnot_pq).symm
    have hmpq : macroCol p q = 0 := by dsimp [macroCol]; rw [if_pos hcpq]
    have hmzq0 : macroCol z q = 0 := hmzq.trans hmpq
    have hc_zq : c.color z q = c0 := by
      by_contra hne
      dsimp [macroCol] at hmzq0
      split_ifs at hmzq0 <;> simp_all
    exact c.mem_colorNeighbors.mpr ⟨hzq, by rw [c.symm]; exact hc_zq⟩
  have hcard := Finset.card_le_card hq_all
  rw [c.card_colorNeighbors] at hcard
  omega

/-! ### Section 5: Erdős–Lovász $\tau = 3 \implies |V(\mathcal{H})| \le 7$ (Theorem 2) -/

private lemma card_insert5_le {α : Type*} [DecidableEq α] (a b c d e : α) :
    ({a, b, c, d, e} : Finset α).card ≤ 5 :=
  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
    (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))))

private lemma card_insert6_le {α : Type*} [DecidableEq α] (a b c d e f : α) :
    ({a, b, c, d, e, f} : Finset α).card ≤ 6 :=
  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (card_insert5_le b c d e f))

private lemma card_insert7_le {α : Type*} [DecidableEq α] (a b c d e f g : α) :
    ({a, b, c, d, e, f, g} : Finset α).card ≤ 7 :=
  le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (card_insert6_le b c d e f g))

private lemma eq_triple_of_mem {α : Type*} [DecidableEq α] {T : Finset α}
    {a b c : α} (hT : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : T = {a, b, c} := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  · rw [hT, Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma third_of_triple {α : Type*} [DecidableEq α] {T : Finset α}
    {a b : α} (hT : T.card = 3) (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ∃ w : α, w ≠ a ∧ w ≠ b ∧ T = {a, b, w} := by
  have hcard1 : ((T.erase a).erase b).card = 1 := by
    have hb_mem : b ∈ T.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem hb_mem, Finset.card_erase_of_mem ha, hT]
  rcases Finset.card_eq_one.mp hcard1 with ⟨w, hw⟩
  have hw_mem : w ∈ (T.erase a).erase b := hw ▸ Finset.mem_singleton_self w
  rw [Finset.mem_erase, Finset.mem_erase] at hw_mem
  exact ⟨w, hw_mem.2.1, hw_mem.1,
    eq_triple_of_mem hT ha hb hw_mem.2.2 hab hw_mem.2.1.symm hw_mem.1.symm⟩

private lemma second_of_pair {α : Type*} [DecidableEq α] {S : Finset α}
    {p : α} (hS : S.card = 2) (hp : p ∈ S) :
    ∃ q : α, q ≠ p ∧ S = {p, q} := by
  have hcard1 : (S.erase p).card = 1 := by
    rw [Finset.card_erase_of_mem hp, hS]
  rcases Finset.card_eq_one.mp hcard1 with ⟨q, hq⟩
  have hq_mem : q ∈ S.erase p := hq ▸ Finset.mem_singleton_self q
  rw [Finset.mem_erase] at hq_mem
  refine ⟨q, hq_mem.1, (Finset.eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> [exact hp; exact hq_mem.2]
  · rw [hS, Finset.card_insert_of_notMem (by simp [hq_mem.1.symm]), Finset.card_singleton]

private lemma not_inter_triple {α : Type*} [DecidableEq α]
    {a₁ a₂ a₃ b₁ b₂ b₃ : α}
    (h11 : a₁ ≠ b₁) (h12 : a₁ ≠ b₂) (h13 : a₁ ≠ b₃)
    (h21 : a₂ ≠ b₁) (h22 : a₂ ≠ b₂) (h23 : a₂ ≠ b₃)
    (h31 : a₃ ≠ b₁) (h32 : a₃ ≠ b₂) (h33 : a₃ ≠ b₃)
    (h : (({a₁, a₂, a₃} : Finset α) ∩ {b₁, b₂, b₃}).Nonempty) : False := by
  rcases h with ⟨q, hq⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;> contradiction

private lemma triple_swap23 {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} :=
  congrArg (insert a) (Finset.pair_comm b c)

private lemma mem_perm6_of_mem {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ x₅ x₆ u : α}
    {S : Finset α} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S)
    (h₄ : x₄ ∈ S) (h₅ : x₅ ∈ S) (h₆ : x₆ ∈ S)
    (hu : u ∈ ({x₁, x₂, x₃, x₄, x₅, x₆} : Finset α)) : u ∈ S := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma mem_perm7_of_mem {α : Type*} [DecidableEq α] {x₁ x₂ x₃ x₄ x₅ x₆ x₇ u : α}
    {S : Finset α} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S)
    (h₄ : x₄ ∈ S) (h₅ : x₅ ∈ S) (h₆ : x₆ ∈ S) (h₇ : x₇ ∈ S)
    (hu : u ∈ ({x₁, x₂, x₃, x₄, x₅, x₆, x₇} : Finset α)) : u ∈ S := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private lemma mem_of_inter_triple_ne {α : Type*} [DecidableEq α]
    {a b c x y z : α}
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z)
    (hbx : b ≠ x) (hby : b ≠ y) (hbz : b ≠ z)
    (h : (({a, b, c} : Finset α) ∩ {x, y, z}).Nonempty) :
    c = x ∨ c = y ∨ c = z := by
  rcases h with ⟨q, hq⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with ⟨hq1, hq2⟩
  rcases hq1 with rfl | rfl | rfl
  · rcases hq2 with rfl | rfl | rfl <;> [exact (hax rfl).elim; exact (hay rfl).elim; exact (haz rfl).elim]
  · rcases hq2 with rfl | rfl | rfl <;> [exact (hbx rfl).elim; exact (hby rfl).elim; exact (hbz rfl).elim]
  · exact hq2

private lemma third_mem_of_inter_not2 {α : Type*} [DecidableEq α]
    {Q : Finset α} {a b c : α} (ha : a ∉ Q) (hb : b ∉ Q)
    (h : (Q ∩ {a, b, c}).Nonempty) : c ∈ Q := by
  rcases h with ⟨q, hq⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with ⟨hqQ, hqeq⟩
  rcases hqeq with rfl | rfl | rfl
  · exact (ha hqQ).elim
  · exact (hb hqQ).elim
  · exact hqQ

private lemma two_mem_of_inter_not1 {α : Type*} [DecidableEq α]
    {Q : Finset α} {a b c : α} (ha : a ∉ Q)
    (h : (Q ∩ {a, b, c}).Nonempty) : b ∈ Q ∨ c ∈ Q := by
  rcases h with ⟨q, hq⟩
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with ⟨hqQ, hqeq⟩
  rcases hqeq with rfl | rfl | rfl
  · exact (ha hqQ).elim
  · exact Or.inl hqQ
  · exact Or.inr hqQ

private lemma inter_triple_or3 {α : Type*} [DecidableEq α]
    {T : Finset α} {x y z : α} (h : (T ∩ {x, y, z}).Nonempty) :
    x ∈ T ∨ y ∈ T ∨ z ∈ T := by
  rcases h with ⟨q, hq⟩
  rw [Finset.mem_inter] at hq
  rcases Finset.mem_insert.mp hq.2 with hqx | hqyz
  · left; exact hqx ▸ hq.1
  · rcases Finset.mem_insert.mp hqyz with hqy | hqz
    · right; left; exact hqy ▸ hq.1
    · right; right; exact (Finset.mem_singleton.mp hqz) ▸ hq.1

private lemma pasch_classify {α : Type*} [DecidableEq α]
    {T : Finset α} {x y z a b c w : α}
    (hT : T.card = 3) (hx : x ∈ T) (hw : w ∈ T)
    (hwU : w ∉ ({x, y, z, a, b, c} : Finset α))
    (hxy : x ≠ y) (hxz : x ≠ z) (hxa : x ≠ a) (hxb : x ≠ b) (hxc : x ≠ c)
    (hyz : y ≠ z) (hyb : y ≠ b) (hcz : c ≠ z) (hcb : c ≠ b)
    (hi1 : (T ∩ {y, a, c}).Nonempty) (hi2 : (T ∩ {z, a, b}).Nonempty) :
    T = {x, a, w} := by
  have hwx : w ≠ x := fun h => hwU (by simp [h])
  rcases third_of_triple hT hx hw hwx.symm with ⟨t, _, _, hT_eq⟩
  have hwy : w ≠ y := fun h => hwU (by simp [h])
  have hwa : w ≠ a := fun h => hwU (by simp [h])
  have hwc : w ≠ c := fun h => hwU (by simp [h])
  have hwz : w ≠ z := fun h => hwU (by simp [h])
  have hwb : w ≠ b := fun h => hwU (by simp [h])
  have ht1 : t = y ∨ t = a ∨ t = c :=
    mem_of_inter_triple_ne hxy hxa hxc hwy hwa hwc (hT_eq ▸ hi1)
  have ht2 : t = z ∨ t = a ∨ t = b :=
    mem_of_inter_triple_ne hxz hxa hxb hwz hwa hwb (hT_eq ▸ hi2)
  have hta : t = a := by
    rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2
    · exact (hyz (h1.symm.trans h2)).elim
    · exact h2
    · exact (hyb (h1.symm.trans h2)).elim
    · exact h1
    · exact h1
    · exact h1
    · exact (hcz (h1.symm.trans h2)).elim
    · exact h2
    · exact (hcb (h1.symm.trans h2)).elim
  subst t
  exact hT_eq.trans (triple_swap23 x w a)

private lemma pasch_no_two {m : ℕ} {F : Finset (Finset (Fin m))}
    (h3 : ∀ T ∈ F, T.card = 3)
    (hint : ∀ T₁ ∈ F, ∀ T₂ ∈ F, (T₁ ∩ T₂).Nonempty)
    (htau3 : ∀ u v : Fin m, ∃ T ∈ F, u ∉ T ∧ v ∉ T)
    {T₀ Ax T₁ T₂ : Finset (Fin m)}
    (hT₀ : T₀ ∈ F) (hAx : Ax ∈ F) (hT₁ : T₁ ∈ F) (hT₂ : T₂ ∈ F)
    {x y z a b c w₁ w₂ : Fin m}
    (hT₀_eq : T₀ = {x, y, z}) (hAx_eq : Ax = {x, b, c})
    (hT₁_eq : T₁ = {x, a, w₁}) (hT₂_eq : T₂ = {x, a, w₂})
    (hw12 : w₁ ≠ w₂)
    (hw1 : w₁ ∉ ({x, y, z, a, b, c} : Finset (Fin m)))
    (hw2 : w₂ ∉ ({x, y, z, a, b, c} : Finset (Fin m)))
    (hyb : y ≠ b) (hyc : y ≠ c) (hzb : z ≠ b) (hzc : z ≠ c) : False := by
  rcases htau3 x a with ⟨Q, hQ, hQx, hQa⟩
  have hw1Q : w₁ ∈ Q := third_mem_of_inter_not2 hQx hQa (hT₁_eq ▸ hint Q hQ T₁ hT₁)
  have hw2Q : w₂ ∈ Q := third_mem_of_inter_not2 hQx hQa (hT₂_eq ▸ hint Q hQ T₂ hT₂)
  have hyzQ : y ∈ Q ∨ z ∈ Q := two_mem_of_inter_not1 hQx (hT₀_eq ▸ hint Q hQ T₀ hT₀)
  have hQ_Ax := hint Q hQ Ax hAx
  rw [hAx_eq] at hQ_Ax
  have hw1x : w₁ ≠ x := fun h => hw1 (by simp [h])
  have hw1b : w₁ ≠ b := fun h => hw1 (by simp [h])
  have hw1c : w₁ ≠ c := fun h => hw1 (by simp [h])
  have hw2x : w₂ ≠ x := fun h => hw2 (by simp [h])
  have hw2b : w₂ ≠ b := fun h => hw2 (by simp [h])
  have hw2c : w₂ ≠ c := fun h => hw2 (by simp [h])
  rcases hyzQ with hyQ | hzQ
  · have hyx : y ≠ x := by intro h; subst h; exact hQx hyQ
    have hQ_eq := eq_triple_of_mem (h3 Q hQ) hw1Q hw2Q hyQ hw12
      (fun h => hw1 (by simp [h])) (fun h => hw2 (by simp [h]))
    rw [hQ_eq] at hQ_Ax
    exact not_inter_triple hw1x hw1b hw1c hw2x hw2b hw2c hyx hyb hyc hQ_Ax
  · have hzx : z ≠ x := by intro h; subst h; exact hQx hzQ
    have hQ_eq := eq_triple_of_mem (h3 Q hQ) hw1Q hw2Q hzQ hw12
      (fun h => hw1 (by simp [h])) (fun h => hw2 (by simp [h]))
    rw [hQ_eq] at hQ_Ax
    exact not_inter_triple hw1x hw1b hw1c hw2x hw2b hw2c hzx hzb hzc hQ_Ax

private lemma star3_contra {m : ℕ} {F : Finset (Finset (Fin m))}
    (h3 : ∀ T ∈ F, T.card = 3)
    (hint : ∀ T₁ ∈ F, ∀ T₂ ∈ F, (T₁ ∩ T₂).Nonempty)
    (htau3 : ∀ u v : Fin m, ∃ T ∈ F, u ∉ T ∧ v ∉ T)
    {T₀ Ax Ay Az T : Finset (Fin m)}
    (hT₀ : T₀ ∈ F) (hAx : Ax ∈ F) (hAy : Ay ∈ F) (hAz : Az ∈ F) (hT : T ∈ F)
    {x y z p a b c w : Fin m}
    (hT₀_eq : T₀ = {x, y, z}) (hAx_eq : Ax = {x, p, a})
    (hAy_eq : Ay = {y, p, b}) (hAz_eq : Az = {z, p, c})
    (hxT : x ∈ T) (hwT : w ∈ T)
    (hwU : w ∉ ({x, y, z, p, a, b, c} : Finset (Fin m)))
    (hxy : x ≠ y) (hxz : x ≠ z) (hxp : x ≠ p)
    (hyz : y ≠ z) (hyp : y ≠ p) (hzp : z ≠ p)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hay : a ≠ y) (haz : a ≠ z) (hap : a ≠ p)
    (hbx : b ≠ x) (hbz : b ≠ z) (_hbp : b ≠ p)
    (hcx : c ≠ x) (hcy : c ≠ y) (_hcp : c ≠ p) : False := by
  have hwx : w ≠ x := fun h => hwU (by simp [h])
  rcases third_of_triple (h3 T hT) hxT hwT hwx.symm with ⟨t, _, _, hT_eq⟩
  have hwy : w ≠ y := fun h => hwU (by simp [h])
  have hwp : w ≠ p := fun h => hwU (by simp [h])
  have hwb : w ≠ b := fun h => hwU (by simp [h])
  have hwz : w ≠ z := fun h => hwU (by simp [h])
  have hwc : w ≠ c := fun h => hwU (by simp [h])
  have ht1 : t = y ∨ t = p ∨ t = b :=
    mem_of_inter_triple_ne hxy hxp hbx.symm hwy hwp hwb (hT_eq ▸ hAy_eq ▸ hint T hT Ay hAy)
  have ht2 : t = z ∨ t = p ∨ t = c :=
    mem_of_inter_triple_ne hxz hxp hcx.symm hwz hwp hwc (hT_eq ▸ hAz_eq ▸ hint T hT Az hAz)
  have htp : t = p := by
    rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2
    · exact (hyz (h1.symm.trans h2)).elim
    · exact h2
    · exact (hcy (h2.symm.trans h1)).elim
    · exact h1
    · exact h1
    · exact h1
    · exact (hbz (h1.symm.trans h2)).elim
    · exact h2
    · exact (hbc (h1.symm.trans h2)).elim
  subst t
  rcases htau3 x p with ⟨Q, hQ, hQx, hQp⟩
  have haQ : a ∈ Q := third_mem_of_inter_not2 hQx hQp (hAx_eq ▸ hint Q hQ Ax hAx)
  have hwQ : w ∈ Q := third_mem_of_inter_not2 hQx hQp ((hT_eq.trans (triple_swap23 x w p)) ▸ hint Q hQ T hT)
  have hyzQ : y ∈ Q ∨ z ∈ Q := two_mem_of_inter_not1 hQx (hT₀_eq ▸ hint Q hQ T₀ hT₀)
  have hwa : w ≠ a := fun h => hwU (by simp [h])
  rcases hyzQ with hyQ | hzQ
  · have hQ_eq := eq_triple_of_mem (h3 Q hQ) haQ hwQ hyQ hwa.symm hay hwy
    have hQAz := hint Q hQ Az hAz
    rw [hQ_eq, hAz_eq] at hQAz
    exact not_inter_triple haz hap hac hwz hwp hwc hyz hyp hcy.symm hQAz
  · have hQ_eq := eq_triple_of_mem (h3 Q hQ) haQ hwQ hzQ hwa.symm haz hwz
    have hQAy := hint Q hQ Ay hAy
    rw [hQ_eq, hAy_eq] at hQAy
    exact not_inter_triple hay hap hab hwy hwp hwb hyz.symm hzp hbz.symm hQAy

private lemma star2_bound {m : ℕ} {F : Finset (Finset (Fin m))}
    (h3 : ∀ T ∈ F, T.card = 3)
    (hint : ∀ T₁ ∈ F, ∀ T₂ ∈ F, (T₁ ∩ T₂).Nonempty)
    (htau3 : ∀ u v : Fin m, ∃ T ∈ F, u ∉ T ∧ v ∉ T)
    {T₀ Ax Ay Az : Finset (Fin m)}
    (hT₀ : T₀ ∈ F) (hAx : Ax ∈ F) (hAy : Ay ∈ F) (hAz : Az ∈ F)
    {x y z p a c : Fin m}
    (hT₀_eq : T₀ = {x, y, z}) (hAx_eq : Ax = {x, p, a})
    (hAy_eq : Ay = {y, p, a}) (hAz_eq : Az = {z, p, c})
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z)
    (hax : a ≠ x) (hay : a ≠ y) (haz : a ≠ z) (hap : a ≠ p)
    (hcx : c ≠ x) (hcy : c ≠ y) (_hcz : c ≠ z) (hcp : c ≠ p) (hac : a ≠ c) :
    (F.biUnion id).card ≤ 7 := by
  let U : Finset (Fin m) := {x, y, z, p, a, c}
  let W : Finset (Fin m) := (F.biUnion id) \ U
  have hsub : F.biUnion id ⊆ U ∪ W := fun w hw => by
    by_cases hwU : w ∈ U
    · exact Finset.mem_union_left _ hwU
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
  have hclass : ∀ T ∈ F, ∀ w ∈ T, w ∉ U →
      (T = {x, p, w} ∨ T = {y, p, w} ∨ T = {z, a, w}) := by
    intro T hT w hwT hwU
    have hwx : w ≠ x := fun h => hwU (by simp [U, h])
    have hwy : w ≠ y := fun h => hwU (by simp [U, h])
    have hwz : w ≠ z := fun h => hwU (by simp [U, h])
    have hwp : w ≠ p := fun h => hwU (by simp [U, h])
    have hwa : w ≠ a := fun h => hwU (by simp [U, h])
    have hwc : w ≠ c := fun h => hwU (by simp [U, h])
    rcases inter_triple_or3 (hT₀_eq ▸ hint T hT T₀ hT₀) with hxT | hyT | hzT
    · rcases third_of_triple (h3 T hT) hxT hwT hwx.symm with ⟨t, _, _, hT_eq⟩
      have ht1 : t = y ∨ t = p ∨ t = a :=
        mem_of_inter_triple_ne hxy hpx.symm hax.symm hwy hwp hwa (hT_eq ▸ hAy_eq ▸ hint T hT Ay hAy)
      have ht2 : t = z ∨ t = p ∨ t = c :=
        mem_of_inter_triple_ne hxz hpx.symm hcx.symm hwz hwp hwc (hT_eq ▸ hAz_eq ▸ hint T hT Az hAz)
      have htp : t = p := by
        rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2
        · exact (hyz (h1.symm.trans h2)).elim
        · exact h2
        · exact (hcy (h2.symm.trans h1)).elim
        · exact h1
        · exact h1
        · exact h1
        · exact (haz (h1.symm.trans h2)).elim
        · exact h2
        · exact (hac (h1.symm.trans h2)).elim
      subst t; left; exact hT_eq.trans (triple_swap23 x w p)
    · rcases third_of_triple (h3 T hT) hyT hwT hwy.symm with ⟨t, _, _, hT_eq⟩
      have ht1 : t = x ∨ t = p ∨ t = a :=
        mem_of_inter_triple_ne hxy.symm hpy.symm hay.symm hwx hwp hwa (hT_eq ▸ hAx_eq ▸ hint T hT Ax hAx)
      have ht2 : t = z ∨ t = p ∨ t = c :=
        mem_of_inter_triple_ne hyz hpy.symm hcy.symm hwz hwp hwc (hT_eq ▸ hAz_eq ▸ hint T hT Az hAz)
      have htp : t = p := by
        rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2
        · exact (hxz (h1.symm.trans h2)).elim
        · exact h2
        · exact (hcx (h2.symm.trans h1)).elim
        · exact h1
        · exact h1
        · exact h1
        · exact (haz (h1.symm.trans h2)).elim
        · exact h2
        · exact (hac (h1.symm.trans h2)).elim
      subst t; right; left; exact hT_eq.trans (triple_swap23 y w p)
    · rcases third_of_triple (h3 T hT) hzT hwT hwz.symm with ⟨t, _, _, hT_eq⟩
      have hne_p : t ≠ p := by
        intro htp; subst t
        rcases htau3 z p with ⟨Q, hQ, hQz, hQp⟩
        have hcQ : c ∈ Q := third_mem_of_inter_not2 hQz hQp (hAz_eq ▸ hint Q hQ Az hAz)
        have hwQ : w ∈ Q := third_mem_of_inter_not2 hQz hQp ((hT_eq.trans (triple_swap23 z w p)) ▸ hint Q hQ T hT)
        have hT0z : T₀ = {z, x, y} := hT₀_eq.trans ((triple_swap23 x y z).trans (Finset.insert_comm x z {y}))
        have hxyQ : x ∈ Q ∨ y ∈ Q := two_mem_of_inter_not1 hQz (hT0z ▸ hint Q hQ T₀ hT₀)
        rcases hxyQ with hxQ | hyQ
        · have hQ_eq := eq_triple_of_mem (h3 Q hQ) hcQ hwQ hxQ hwc.symm hcx hwx
          have hQAy := hint Q hQ Ay hAy; rw [hQ_eq, hAy_eq] at hQAy
          exact not_inter_triple hcy hcp hac.symm hwy hwp hwa hxy hpx.symm hax.symm hQAy
        · have hQ_eq := eq_triple_of_mem (h3 Q hQ) hcQ hwQ hyQ hwc.symm hcy hwy
          have hQAx := hint Q hQ Ax hAx; rw [hQ_eq, hAx_eq] at hQAx
          exact not_inter_triple hcx hcp hac.symm hwx hwp hwa hxy.symm hpy.symm hay.symm hQAx
      have ht1 : t = x ∨ t = p ∨ t = a :=
        mem_of_inter_triple_ne hxz.symm hpz.symm haz.symm hwx hwp hwa (hT_eq ▸ hAx_eq ▸ hint T hT Ax hAx)
      have ht2 : t = y ∨ t = p ∨ t = a :=
        mem_of_inter_triple_ne hyz.symm hpz.symm haz.symm hwy hwp hwa (hT_eq ▸ hAy_eq ▸ hint T hT Ay hAy)
      have hta : t = a := by
        rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2
        · exact (hxy (h1.symm.trans h2)).elim
        · exact (hne_p h2).elim
        · exact h2
        · exact (hne_p h1).elim
        · exact (hne_p h1).elim
        · exact (hne_p h1).elim
        · exact h1
        · exact (hne_p h2).elim
        · exact h1
      subst t; right; right; exact hT_eq.trans (triple_swap23 z w a)
  have hW_le : W.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
    by_contra hne12
    rcases Finset.mem_sdiff.mp hw₁ with ⟨hw1F, hw1U⟩
    rcases Finset.mem_sdiff.mp hw₂ with ⟨hw2F, hw2U⟩
    rcases Finset.mem_biUnion.mp hw1F with ⟨T₁, hT₁, hw1T⟩
    rcases Finset.mem_biUnion.mp hw2F with ⟨T₂, hT₂, hw2T⟩
    have hw1x : w₁ ≠ x := fun h => hw1U (by simp [U, h])
    have hw1y : w₁ ≠ y := fun h => hw1U (by simp [U, h])
    have hw1z : w₁ ≠ z := fun h => hw1U (by simp [U, h])
    have hw1p : w₁ ≠ p := fun h => hw1U (by simp [U, h])
    have hw1a : w₁ ≠ a := fun h => hw1U (by simp [U, h])
    have hw2x : w₂ ≠ x := fun h => hw2U (by simp [U, h])
    have hw2y : w₂ ≠ y := fun h => hw2U (by simp [U, h])
    have hw2z : w₂ ≠ z := fun h => hw2U (by simp [U, h])
    have hw2p : w₂ ≠ p := fun h => hw2U (by simp [U, h])
    have hw2a : w₂ ≠ a := fun h => hw2U (by simp [U, h])
    have hT12 := hint T₁ hT₁ T₂ hT₂
    have same_xp : ∀ {u : Fin m} {Au : Finset (Fin m)}
        (hAu : Au ∈ F) (hAu_eq : Au = {u, p, a})
        (hu1 : T₁ = {u, p, w₁}) (hu2 : T₂ = {u, p, w₂}), False := by
      intro u Au hAu hAu_eq hu1 hu2
      rcases htau3 u p with ⟨Q, hQ, hQu, hQp⟩
      have hw1Q : w₁ ∈ Q := third_mem_of_inter_not2 hQu hQp (hu1 ▸ hint Q hQ T₁ hT₁)
      have hw2Q : w₂ ∈ Q := third_mem_of_inter_not2 hQu hQp (hu2 ▸ hint Q hQ T₂ hT₂)
      have haQ : a ∈ Q := third_mem_of_inter_not2 hQu hQp (hAu_eq ▸ hint Q hQ Au hAu)
      have hQ_eq := eq_triple_of_mem (h3 Q hQ) hw1Q hw2Q haQ hne12 hw1a hw2a
      have hQT0 := hint Q hQ T₀ hT₀; rw [hQ_eq, hT₀_eq] at hQT0
      exact not_inter_triple hw1x hw1y hw1z hw2x hw2y hw2z hax hay haz hQT0
    have xp_yp : ∀ {wa wb : Fin m} {Ta Tb : Finset (Fin m)},
        Ta ∈ F → Tb ∈ F → wa ≠ wb →
        wa ∉ U → wb ∉ U → Ta = {x, p, wa} → Tb = {y, p, wb} → False := by
      intro wa wb Ta Tb hTa hTb hwab hwaU hwbU hTa_eq hTb_eq
      rcases htau3 x p with ⟨Q, hQ, hQx, hQp⟩
      have haQ : a ∈ Q := third_mem_of_inter_not2 hQx hQp (hAx_eq ▸ hint Q hQ Ax hAx)
      have hwaQ : wa ∈ Q := third_mem_of_inter_not2 hQx hQp (hTa_eq ▸ hint Q hQ Ta hTa)
      have hTb' : Tb = {p, y, wb} := hTb_eq.trans (Finset.insert_comm y p {wb})
      have hwb_or_y : y ∈ Q ∨ wb ∈ Q :=
        two_mem_of_inter_not1 hQp (hTb' ▸ hint Q hQ Tb hTb)
      have hwax : wa ≠ x := fun h => hwaU (by simp [U, h])
      have hway : wa ≠ y := fun h => hwaU (by simp [U, h])
      have hwaz : wa ≠ z := fun h => hwaU (by simp [U, h])
      have hwap : wa ≠ p := fun h => hwaU (by simp [U, h])
      have hwaa : wa ≠ a := fun h => hwaU (by simp [U, h])
      have hwac : wa ≠ c := fun h => hwaU (by simp [U, h])
      have hwbx : wb ≠ x := fun h => hwbU (by simp [U, h])
      have hwby : wb ≠ y := fun h => hwbU (by simp [U, h])
      have hwbz : wb ≠ z := fun h => hwbU (by simp [U, h])
      rcases hwb_or_y with hyQ | hwbQ
      · have hQ_eq := eq_triple_of_mem (h3 Q hQ) haQ hwaQ hyQ hwaa.symm hay hway
        have hQAz := hint Q hQ Az hAz; rw [hQ_eq, hAz_eq] at hQAz
        exact not_inter_triple haz hap hac hwaz hwap hwac hyz hpy.symm hcy.symm hQAz
      · have hQ_eq := eq_triple_of_mem (h3 Q hQ) haQ hwaQ hwbQ hwaa.symm
          (fun h => hwbU (by simp [U, h])) hwab
        have hQT0 := hint Q hQ T₀ hT₀; rw [hQ_eq, hT₀_eq] at hQT0
        exact not_inter_triple hax hay haz hwax hway hwaz hwbx hwby hwbz hQT0
    rcases hclass T₁ hT₁ w₁ hw1T hw1U with h1 | h1 | h1 <;>
    rcases hclass T₂ hT₂ w₂ hw2T hw2U with h2 | h2 | h2
    · exact same_xp hAx hAx_eq h1 h2
    · exact xp_yp hT₁ hT₂ hne12 hw1U hw2U h1 h2
    · rw [h1, h2] at hT12
      exact not_inter_triple hxz hax.symm hw2x.symm hpz hap.symm hw2p.symm hw1z hw1a hne12 hT12
    · exact xp_yp hT₂ hT₁ (Ne.symm hne12) hw2U hw1U h2 h1
    · exact same_xp hAy hAy_eq h1 h2
    · rw [h1, h2] at hT12
      exact not_inter_triple hyz hay.symm hw2y.symm hpz hap.symm hw2p.symm hw1z hw1a hne12 hT12
    · rw [h1, h2] at hT12
      exact not_inter_triple hxz.symm hpz.symm hw2z.symm hax hap hw2a.symm hw1x hw1p hne12 hT12
    · rw [h1, h2] at hT12
      exact not_inter_triple hyz.symm hpz.symm hw2z.symm hay hap hw2a.symm hw1y hw1p hne12 hT12
    · rcases htau3 z a with ⟨Q, hQ, hQz, hQa⟩
      have hw1Q : w₁ ∈ Q := third_mem_of_inter_not2 hQz hQa (h1 ▸ hint Q hQ T₁ hT₁)
      have hw2Q : w₂ ∈ Q := third_mem_of_inter_not2 hQz hQa (h2 ▸ hint Q hQ T₂ hT₂)
      have hT0' : T₀ = {z, x, y} := hT₀_eq.trans ((triple_swap23 x y z).trans (Finset.insert_comm x z {y}))
      have hxyQ : x ∈ Q ∨ y ∈ Q := two_mem_of_inter_not1 hQz (hT0' ▸ hint Q hQ T₀ hT₀)
      rcases hxyQ with hxQ | hyQ
      · have hQ_eq := eq_triple_of_mem (h3 Q hQ) hw1Q hw2Q hxQ hne12 hw1x hw2x
        have hQAy := hint Q hQ Ay hAy; rw [hQ_eq, hAy_eq] at hQAy
        exact not_inter_triple hw1y hw1p hw1a hw2y hw2p hw2a hxy hpx.symm hax.symm hQAy
      · have hQ_eq := eq_triple_of_mem (h3 Q hQ) hw1Q hw2Q hyQ hne12 hw1y hw2y
        have hQAx := hint Q hQ Ax hAx; rw [hQ_eq, hAx_eq] at hQAx
        exact not_inter_triple hw1x hw1p hw1a hw2x hw2p hw2a hxy.symm hpy.symm hay.symm hQAx
  have hU_le : U.card ≤ 6 := card_insert6_le x y z p a c
  calc (F.biUnion id).card ≤ (U ∪ W).card := Finset.card_le_card hsub
    _ ≤ U.card + W.card := Finset.card_union_le U W
    _ ≤ 6 + 1 := Nat.add_le_add hU_le hW_le

/-- **Theorem 2 (Erdős–Lovász $\tau = 3 \implies |V(\mathcal{H})| \le 7$)**:
Any 3-uniform intersecting family `F` over `Fin m` with no 2-element hitting set
spans at most 7 colors. -/
theorem erdos_lovasz_tau3_card_le_7 {m : ℕ} (F : Finset (Finset (Fin m)))
    (h3 : ∀ T ∈ F, T.card = 3)
    (hint : ∀ T₁ ∈ F, ∀ T₂ ∈ F, (T₁ ∩ T₂).Nonempty)
    (htau3 : ∀ a b : Fin m, ∃ T ∈ F, a ∉ T ∧ b ∉ T) :
    (F.biUnion id).card ≤ 7 := by
  by_cases hF : F = ∅
  · subst hF; simp
  rcases Finset.nonempty_iff_ne_empty.mpr hF with ⟨T₀, hT₀⟩
  rcases Finset.card_eq_three.mp (h3 T₀ hT₀) with ⟨x, y, z, hxy, hxz, hyz, hT₀_eq⟩
  rcases htau3 y z with ⟨Ax, hAx, hyAx, hzAx⟩
  rcases htau3 x z with ⟨Ay, hAy, hxAy, hzAy⟩
  rcases htau3 x y with ⟨Az, hAz, hxAz, hyAz⟩
  have hxAx : x ∈ Ax := by
    rcases hint Ax hAx T₀ hT₀ with ⟨q, hq⟩
    rw [hT₀_eq] at hq; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨hqAx, rfl | rfl | rfl⟩ <;> [exact hqAx; exact (hyAx hqAx).elim; exact (hzAx hqAx).elim]
  have hyAy : y ∈ Ay := by
    rcases hint Ay hAy T₀ hT₀ with ⟨q, hq⟩
    rw [hT₀_eq] at hq; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨hqAy, rfl | rfl | rfl⟩ <;> [exact (hxAy hqAy).elim; exact hqAy; exact (hzAy hqAy).elim]
  have hzAz : z ∈ Az := by
    rcases hint Az hAz T₀ hT₀ with ⟨q, hq⟩
    rw [hT₀_eq] at hq; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with ⟨hqAz, rfl | rfl | rfl⟩ <;> [exact (hxAz hqAz).elim; exact (hyAz hqAz).elim; exact hqAz]
  let Sx := Ax.erase x
  let Sy := Ay.erase y
  let Sz := Az.erase z
  have hSx_card : Sx.card = 2 := by rw [Finset.card_erase_of_mem hxAx, h3 Ax hAx]
  have hSy_card : Sy.card = 2 := by rw [Finset.card_erase_of_mem hyAy, h3 Ay hAy]
  have hSz_card : Sz.card = 2 := by rw [Finset.card_erase_of_mem hzAz, h3 Az hAz]
  by_cases hstar : ∃ p, p ∈ Sx ∧ p ∈ Sy ∧ p ∈ Sz
  · rcases hstar with ⟨p, hpSx, hpSy, hpSz⟩
    have hpx : p ≠ x := (Finset.mem_erase.mp hpSx).1
    have hpy : p ≠ y := (Finset.mem_erase.mp hpSy).1
    have hpz : p ≠ z := (Finset.mem_erase.mp hpSz).1
    rcases second_of_pair hSx_card hpSx with ⟨a, hap, hSx_eq⟩
    rcases second_of_pair hSy_card hpSy with ⟨b, hbp, hSy_eq⟩
    rcases second_of_pair hSz_card hpSz with ⟨c, hcp, hSz_eq⟩
    have hAx_eq : Ax = {x, p, a} := (Finset.insert_erase hxAx).symm.trans (congrArg (insert x) hSx_eq)
    have hAy_eq : Ay = {y, p, b} := (Finset.insert_erase hyAy).symm.trans (congrArg (insert y) hSy_eq)
    have hAz_eq : Az = {z, p, c} := (Finset.insert_erase hzAz).symm.trans (congrArg (insert z) hSz_eq)
    have haSx : a ∈ Sx := by rw [hSx_eq]; simp
    have hbSy : b ∈ Sy := by rw [hSy_eq]; simp
    have hcSz : c ∈ Sz := by rw [hSz_eq]; simp
    have hax : a ≠ x := (Finset.mem_erase.mp haSx).1
    have hay : a ≠ y := fun h => hyAx (h ▸ (Finset.mem_erase.mp haSx).2)
    have haz : a ≠ z := fun h => hzAx (h ▸ (Finset.mem_erase.mp haSx).2)
    have hbx : b ≠ x := fun h => hxAy (h ▸ (Finset.mem_erase.mp hbSy).2)
    have hby : b ≠ y := (Finset.mem_erase.mp hbSy).1
    have hbz : b ≠ z := fun h => hzAy (h ▸ (Finset.mem_erase.mp hbSy).2)
    have hcx : c ≠ x := fun h => hxAz (h ▸ (Finset.mem_erase.mp hcSz).2)
    have hcy : c ≠ y := fun h => hyAz (h ▸ (Finset.mem_erase.mp hcSz).2)
    have hcz : c ≠ z := (Finset.mem_erase.mp hcSz).1
    by_cases hab : a = b <;> by_cases hac : a = c <;> by_cases hbc : b = c
    · -- Ident: a = b = c
      subst hab; subst hac
      let U : Finset (Fin m) := {x, y, z, p, a}
      let W : Finset (Fin m) := (F.biUnion id) \ U
      have hsub : F.biUnion id ⊆ U ∪ W := fun w hw => by
        by_cases hwU : w ∈ U
        · exact Finset.mem_union_left _ hwU
        · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
      have hmem_pair : ∀ w ∈ W, ∃ u ∈ ({x, y, z} : Finset (Fin m)),
          ∃ v ∈ ({p, a} : Finset (Fin m)), ∃ T ∈ F, T = {u, v, w} := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hwF, hwU⟩
        rcases Finset.mem_biUnion.mp hwF with ⟨T, hT, hwT⟩
        have hwx : w ≠ x := fun h => hwU (by simp [U, h])
        have hwy : w ≠ y := fun h => hwU (by simp [U, h])
        have hwz : w ≠ z := fun h => hwU (by simp [U, h])
        have hwp : w ≠ p := fun h => hwU (by simp [U, h])
        rcases inter_triple_or3 (hT₀_eq ▸ hint T hT T₀ hT₀) with hxT | hyT | hzT
        · rcases third_of_triple (h3 T hT) hxT hwT hwx.symm with ⟨t, _, _, hT_eq⟩
          have ht1 : t = y ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hxy hpx.symm hax.symm hwy hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAy_eq ▸ hint T hT Ay hAy)
          have ht2 : t = z ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hxz hpx.symm hax.symm hwz hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAz_eq ▸ hint T hT Az hAz)
          have htpa : t = p ∨ t = a := by
            rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
              first | exact (hyz (h1.symm.trans h2)).elim | exact Or.inl h1 | exact Or.inr h1 | exact Or.inl h2 | exact Or.inr h2
          refine ⟨x, by simp, t, by rcases htpa with rfl | rfl <;> simp, T, hT, hT_eq.trans (triple_swap23 x w t)⟩
        · rcases third_of_triple (h3 T hT) hyT hwT hwy.symm with ⟨t, _, _, hT_eq⟩
          have ht1 : t = x ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hxy.symm hpy.symm hay.symm hwx hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAx_eq ▸ hint T hT Ax hAx)
          have ht2 : t = z ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hyz hpy.symm hay.symm hwz hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAz_eq ▸ hint T hT Az hAz)
          have htpa : t = p ∨ t = a := by
            rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
              first | exact (hxz (h1.symm.trans h2)).elim | exact Or.inl h1 | exact Or.inr h1 | exact Or.inl h2 | exact Or.inr h2
          refine ⟨y, by simp, t, by rcases htpa with rfl | rfl <;> simp, T, hT, hT_eq.trans (triple_swap23 y w t)⟩
        · rcases third_of_triple (h3 T hT) hzT hwT hwz.symm with ⟨t, _, _, hT_eq⟩
          have ht1 : t = x ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hxz.symm hpz.symm haz.symm hwx hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAx_eq ▸ hint T hT Ax hAx)
          have ht2 : t = y ∨ t = p ∨ t = a :=
            mem_of_inter_triple_ne hyz.symm hpz.symm haz.symm hwy hwp (fun h => hwU (by simp [U, h])) (hT_eq ▸ hAy_eq ▸ hint T hT Ay hAy)
          have htpa : t = p ∨ t = a := by
            rcases ht1 with h1 | h1 | h1 <;> rcases ht2 with h2 | h2 | h2 <;>
              first | exact (hxy (h1.symm.trans h2)).elim | exact Or.inl h1 | exact Or.inr h1 | exact Or.inl h2 | exact Or.inr h2
          refine ⟨z, by simp, t, by rcases htpa with rfl | rfl <;> simp, T, hT, hT_eq.trans (triple_swap23 z w t)⟩
      have hW_le : W.card ≤ 2 := by
        by_contra hgt
        have hpos1 : 0 < W.card := by omega
        rcases Finset.card_pos.mp hpos1 with ⟨w₁, hw₁⟩
        have hpos2 : 0 < (W.erase w₁).card := by rw [Finset.card_erase_of_mem hw₁]; omega
        rcases Finset.card_pos.mp hpos2 with ⟨w₂, hw₂'⟩
        have hne12 : w₁ ≠ w₂ := (Finset.mem_erase.mp hw₂').1.symm
        have hw₂ := (Finset.mem_erase.mp hw₂').2
        have hpos3 : 0 < ((W.erase w₁).erase w₂).card := by
          rw [Finset.card_erase_of_mem hw₂', Finset.card_erase_of_mem hw₁]; omega
        rcases Finset.card_pos.mp hpos3 with ⟨w₃, hw₃''⟩
        have hne23 : w₂ ≠ w₃ := (Finset.mem_erase.mp hw₃'').1.symm
        have hw₃' := (Finset.mem_erase.mp hw₃'').2
        have hne13 : w₁ ≠ w₃ := (Finset.mem_erase.mp hw₃').1.symm
        have hw₃ := (Finset.mem_erase.mp hw₃').2
        rcases hmem_pair w₁ hw₁ with ⟨u₁, hu₁, v₁, hv₁, T₁, hT₁, hT₁_eq⟩
        rcases hmem_pair w₂ hw₂ with ⟨u₂, hu₂, v₂, hv₂, T₂, hT₂, hT₂_eq⟩
        rcases hmem_pair w₃ hw₃ with ⟨u₃, hu₃, v₃, hv₃, T₃, hT₃, hT₃_eq⟩
        have hno_same : ∀ {u va wb wc : Fin m} {Tb Tc : Finset (Fin m)},
            u ∈ ({x, y, z} : Finset (Fin m)) → va ∈ ({p, a} : Finset (Fin m)) →
            Tb ∈ F → Tc ∈ F → wb ≠ wc → wb ∉ U → wc ∉ U →
            Tb = {u, va, wb} → Tc = {u, va, wc} → False := by
          intro u va wb wc Tb Tc hu hva hTb hTc hwbc hwbU hwcU hTb_eq hTc_eq
          rcases htau3 u va with ⟨Q, hQ, hQu, hQva⟩
          have hwbQ : wb ∈ Q := third_mem_of_inter_not2 hQu hQva (hTb_eq ▸ hint Q hQ Tb hTb)
          have hwcQ : wc ∈ Q := third_mem_of_inter_not2 hQu hQva (hTc_eq ▸ hint Q hQ Tc hTc)
          let v' : Fin m := if va = p then a else p
          have hv'Q : v' ∈ Q := by
            have hQAu : (Q ∩ {u, p, a}).Nonempty := by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl | rfl
              · rw [← hAx_eq]; exact hint Q hQ Ax hAx
              · rw [← hAy_eq]; exact hint Q hQ Ay hAy
              · rw [← hAz_eq]; exact hint Q hQ Az hAz
            dsimp [v']
            split_ifs with hvp
            · exact third_mem_of_inter_not2 hQu (hvp ▸ hQva) hQAu
            · have hv_a : va = a := by
                rcases Finset.mem_insert.mp hva with hp | ha
                · exact (hvp hp).elim
                · exact Finset.mem_singleton.mp ha
              exact third_mem_of_inter_not2 hQu (hv_a ▸ hQva) ((triple_swap23 u p a) ▸ hQAu)
          have hv'pa : v' ∈ U := by dsimp [v']; split_ifs <;> simp [U]
          have hwbx : wb ≠ x := fun h => hwbU (by simp [U, h])
          have hwby : wb ≠ y := fun h => hwbU (by simp [U, h])
          have hwbz : wb ≠ z := fun h => hwbU (by simp [U, h])
          have hwcx : wc ≠ x := fun h => hwcU (by simp [U, h])
          have hwcy : wc ≠ y := fun h => hwcU (by simp [U, h])
          have hwcz : wc ≠ z := fun h => hwcU (by simp [U, h])
          have hv'x : v' ≠ x := by dsimp [v']; split_ifs <;> [exact hax; exact hpx]
          have hv'y : v' ≠ y := by dsimp [v']; split_ifs <;> [exact hay; exact hpy]
          have hv'z : v' ≠ z := by dsimp [v']; split_ifs <;> [exact haz; exact hpz]
          have hQ_eq := eq_triple_of_mem (h3 Q hQ) hwbQ hwcQ hv'Q hwbc
            (fun h => hwbU (h ▸ hv'pa)) (fun h => hwcU (h ▸ hv'pa))
          have hQT0 := hint Q hQ T₀ hT₀; rw [hQ_eq, hT₀_eq] at hQT0
          exact not_inter_triple hwbx hwby hwbz hwcx hwcy hwcz hv'x hv'y hv'z hQT0
        have hpair_int : ∀ {wa wb : Fin m} {ua ub va vb : Fin m} {Ta Tb : Finset (Fin m)},
            Ta ∈ F → Tb ∈ F → wa ≠ wb → wa ∉ U → wb ∉ U →
            ua ∈ ({x, y, z} : Finset (Fin m)) → ub ∈ ({x, y, z} : Finset (Fin m)) →
            va ∈ ({p, a} : Finset (Fin m)) → vb ∈ ({p, a} : Finset (Fin m)) →
            Ta = {ua, va, wa} → Tb = {ub, vb, wb} → ua = ub ∨ va = vb := by
          intro wa wb ua ub va vb Ta Tb hTa hTb hwab hwaU hwbU hua hub hva hvb hTa_eq hTb_eq
          have hTab := hint Ta hTa Tb hTb; rw [hTa_eq, hTb_eq] at hTab
          rcases hTab with ⟨q, hq⟩
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hq
          have huaU : ua ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hua; rcases hua with rfl | rfl | rfl <;> simp [U]
          have hubU : ub ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hub; rcases hub with rfl | rfl | rfl <;> simp [U]
          have hvaU : va ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hva; rcases hva with rfl | rfl <;> simp [U]
          have hvbU : vb ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hvb; rcases hvb with rfl | rfl <;> simp [U]
          have huavb : ua ≠ vb := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hua hvb
            rcases hua with rfl | rfl | rfl <;> rcases hvb with rfl | rfl <;> [exact hpx.symm; exact hax.symm; exact hpy.symm; exact hay.symm; exact hpz.symm; exact haz.symm]
          have hvaub : va ≠ ub := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hva hub
            rcases hva with rfl | rfl <;> rcases hub with rfl | rfl | rfl <;> [exact hpx; exact hpy; exact hpz; exact hax; exact hay; exact haz]
          have hwa_ub : wa ≠ ub := fun h => hwaU (h ▸ hubU)
          have hwa_vb : wa ≠ vb := fun h => hwaU (h ▸ hvbU)
          have hwb_ua : wb ≠ ua := fun h => hwbU (h ▸ huaU)
          have hwb_va : wb ≠ va := fun h => hwbU (h ▸ hvaU)
          rcases hq with ⟨hq1, hq2⟩
          rcases hq1 with rfl | rfl | rfl
          · rcases hq2 with rfl | rfl | rfl <;> [exact Or.inl rfl; exact (huavb rfl).elim; exact (hwb_ua rfl).elim]
          · rcases hq2 with rfl | rfl | rfl <;> [exact (hvaub rfl).elim; exact Or.inr rfl; exact (hwb_va rfl).elim]
          · rcases hq2 with rfl | rfl | rfl <;> [exact (hwa_ub rfl).elim; exact (hwa_vb rfl).elim; exact (hwab rfl).elim]
        have hw1U := (Finset.mem_sdiff.mp hw₁).2
        have hw2U := (Finset.mem_sdiff.mp hw₂).2
        have hw3U := (Finset.mem_sdiff.mp hw₃).2
        have hu12 : u₁ ≠ u₂ := by
          intro hu; subst hu
          have hv12 : v₁ ≠ v₂ := fun hv => hno_same hu₁ hv₁ hT₁ hT₂ hne12 hw1U hw2U hT₁_eq (hv ▸ hT₂_eq)
          have hp13 := hpair_int hT₁ hT₃ hne13 hw1U hw3U hu₁ hu₃ hv₁ hv₃ hT₁_eq hT₃_eq
          have hp23 := hpair_int hT₂ hT₃ hne23 hw2U hw3U hu₁ hu₃ hv₂ hv₃ hT₂_eq hT₃_eq
          have hv₁' : v₁ = p ∨ v₁ = a := by rcases Finset.mem_insert.mp hv₁ with h | h; exact Or.inl h; exact Or.inr (Finset.mem_singleton.mp h)
          have hv₂' : v₂ = p ∨ v₂ = a := by rcases Finset.mem_insert.mp hv₂ with h | h; exact Or.inl h; exact Or.inr (Finset.mem_singleton.mp h)
          have hv₃' : v₃ = p ∨ v₃ = a := by rcases Finset.mem_insert.mp hv₃ with h | h; exact Or.inl h; exact Or.inr (Finset.mem_singleton.mp h)
          rcases hp13 with h13 | hv13
          · rw [← h13] at hT₃_eq
            have hv13' : v₁ ≠ v₃ := fun hv => hno_same hu₁ hv₁ hT₁ hT₃ hne13 hw1U hw3U hT₁_eq (hv ▸ hT₃_eq)
            have hv23' : v₂ ≠ v₃ := fun hv => hno_same hu₁ hv₂ hT₂ hT₃ hne23 hw2U hw3U hT₂_eq (hv ▸ hT₃_eq)
            rcases hv₁' with h1 | h1 <;> rcases hv₂' with h2 | h2 <;> rcases hv₃' with h3 | h3 <;>
              (try (rw [h1] at hv13' hv12; rw [h2] at hv12 hv23'; rw [h3] at hv13' hv23'; first | exact (hv13' rfl).elim | exact (hv23' rfl).elim | exact (hv12 rfl).elim))
          · rw [← hv13] at hp23
            rcases hp23 with h23 | hv21
            · rw [← h23] at hT₃_eq
              exact hno_same hu₁ hv₁ hT₁ hT₃ hne13 hw1U hw3U hT₁_eq (hv13 ▸ hT₃_eq)
            · exact hv12 hv21.symm
        have hu13 : u₁ ≠ u₃ := by
          intro hu; subst hu
          have hv13 : v₁ ≠ v₃ := fun hv => hno_same hu₁ hv₁ hT₁ hT₃ hne13 hw1U hw3U hT₁_eq (hv ▸ hT₃_eq)
          have hp12 := hpair_int hT₁ hT₂ hne12 hw1U hw2U hu₁ hu₂ hv₁ hv₂ hT₁_eq hT₂_eq
          have hp32 := hpair_int hT₃ hT₂ hne23.symm hw3U hw2U hu₁ hu₂ hv₃ hv₂ hT₃_eq hT₂_eq
          rcases hp12 with h12 | hv12
          · exact hu12 h12
          · rw [← hv12] at hp32
            rcases hp32 with h32 | hv31
            · exact hu12 h32
            · exact hv13 hv31.symm
        have hu23 : u₂ ≠ u₃ := by
          intro hu; subst hu
          have hv23 : v₂ ≠ v₃ := fun hv => hno_same hu₂ hv₂ hT₂ hT₃ hne23 hw2U hw3U hT₂_eq (hv ▸ hT₃_eq)
          have hp21 := hpair_int hT₂ hT₁ hne12.symm hw2U hw1U hu₂ hu₁ hv₂ hv₁ hT₂_eq hT₁_eq
          have hp31 := hpair_int hT₃ hT₁ hne13.symm hw3U hw1U hu₂ hu₁ hv₃ hv₁ hT₃_eq hT₁_eq
          rcases hp21 with h21 | hv21
          · exact hu12 h21.symm
          · rw [← hv21] at hp31
            rcases hp31 with h31 | hv32
            · exact hu13 h31.symm
            · exact hv23 hv32.symm
        have hv12 : v₁ = v₂ := by
          rcases hpair_int hT₁ hT₂ hne12 hw1U hw2U hu₁ hu₂ hv₁ hv₂ hT₁_eq hT₂_eq with h | h
          · exact (hu12 h).elim
          · exact h
        have hv13 : v₁ = v₃ := by
          rcases hpair_int hT₁ hT₃ hne13 hw1U hw3U hu₁ hu₃ hv₁ hv₃ hT₁_eq hT₃_eq with h | h
          · exact (hu13 h).elim
          · exact h
        subst hv12; subst hv13
        rcases htau3 u₁ v₁ with ⟨Q, hQ, hQu1, hQv1⟩
        let v' : Fin m := if v₁ = p then a else p
        have hv'Q : v' ∈ Q := by
          have hQAu : (Q ∩ {u₁, p, a}).Nonempty := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu₁
            rcases hu₁ with rfl | rfl | rfl
            · rw [← hAx_eq]; exact hint Q hQ Ax hAx
            · rw [← hAy_eq]; exact hint Q hQ Ay hAy
            · rw [← hAz_eq]; exact hint Q hQ Az hAz
          dsimp [v']; split_ifs with hvp
          · exact third_mem_of_inter_not2 hQu1 (hvp ▸ hQv1) hQAu
          · have hva : v₁ = a := by
              rcases Finset.mem_insert.mp hv₁ with hp | ha
              · exact (hvp hp).elim
              · exact Finset.mem_singleton.mp ha
            exact third_mem_of_inter_not2 hQu1 (hva ▸ hQv1) ((triple_swap23 u₁ p a) ▸ hQAu)
        have hw1Q : w₁ ∈ Q := third_mem_of_inter_not2 hQu1 hQv1 (hT₁_eq ▸ hint Q hQ T₁ hT₁)
        have hQ2_ex : ∃ q₂ ∈ Q, q₂ = u₂ ∨ q₂ = w₂ := by
          have hT₂' : T₂ = {v₁, u₂, w₂} := hT₂_eq.trans (Finset.insert_comm u₂ v₁ {w₂})
          rcases two_mem_of_inter_not1 hQv1 (hT₂' ▸ hint Q hQ T₂ hT₂) with hu₂Q | hw₂Q
          · exact ⟨u₂, hu₂Q, Or.inl rfl⟩
          · exact ⟨w₂, hw₂Q, Or.inr rfl⟩
        have hQ3_ex : ∃ q₃ ∈ Q, q₃ = u₃ ∨ q₃ = w₃ := by
          have hT₃' : T₃ = {v₁, u₃, w₃} := hT₃_eq.trans (Finset.insert_comm u₃ v₁ {w₃})
          rcases two_mem_of_inter_not1 hQv1 (hT₃' ▸ hint Q hQ T₃ hT₃) with hu₃Q | hw₃Q
          · exact ⟨u₃, hu₃Q, Or.inl rfl⟩
          · exact ⟨w₃, hw₃Q, Or.inr rfl⟩
        rcases hQ2_ex with ⟨q₂, hq2Q, hq2eq⟩
        rcases hQ3_ex with ⟨q₃, hq3Q, hq3eq⟩
        have hv'pa : v' ∈ U := by dsimp [v']; split_ifs <;> simp [U]
        have hv'u2 : v' ≠ u₂ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂
          dsimp [v']; split_ifs <;> rcases hu₂ with rfl | rfl | rfl <;> [exact hax; exact hay; exact haz; exact hpx; exact hpy; exact hpz]
        have hv'u3 : v' ≠ u₃ := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu₃
          dsimp [v']; split_ifs <;> rcases hu₃ with rfl | rfl | rfl <;> [exact hax; exact hay; exact haz; exact hpx; exact hpy; exact hpz]
        have hu2U : u₂ ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu₂; rcases hu₂ with rfl | rfl | rfl <;> simp [U]
        have hu3U : u₃ ∈ U := by simp only [Finset.mem_insert, Finset.mem_singleton] at hu₃; rcases hu₃ with rfl | rfl | rfl <;> simp [U]
        have h_sub4 : ({v', w₁, q₂, q₃} : Finset (Fin m)) ⊆ Q := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> assumption
        have h_card4 : ({v', w₁, q₂, q₃} : Finset (Fin m)).card = 4 := by
          have hv'w1 : v' ≠ w₁ := fun h => hw1U (h ▸ hv'pa)
          have hv'q2 : v' ≠ q₂ := by rcases hq2eq with rfl | rfl; exact hv'u2; exact fun h => hw2U (h ▸ hv'pa)
          have hv'q3 : v' ≠ q₃ := by rcases hq3eq with rfl | rfl; exact hv'u3; exact fun h => hw3U (h ▸ hv'pa)
          have hw1q2 : w₁ ≠ q₂ := by rcases hq2eq with rfl | rfl; exact fun h => hw1U (h ▸ hu2U); exact hne12
          have hw1q3 : w₁ ≠ q₃ := by rcases hq3eq with rfl | rfl; exact fun h => hw1U (h ▸ hu3U); exact hne13
          have hq2q3 : q₂ ≠ q₃ := by
            rcases hq2eq with rfl | rfl <;> rcases hq3eq with rfl | rfl
            · exact hu23
            · exact fun h => hw3U (h ▸ hu2U)
            · exact fun h => hw2U (h ▸ hu3U)
            · exact hne23
          rw [Finset.card_insert_of_notMem (by simp [hv'w1, hv'q2, hv'q3]),
              Finset.card_insert_of_notMem (by simp [hw1q2, hw1q3]),
              Finset.card_insert_of_notMem (by simp [hq2q3]), Finset.card_singleton]
        have hleQ := Finset.card_le_card h_sub4
        rw [h_card4, h3 Q hQ] at hleQ
        omega
      have hU_le : U.card ≤ 5 := card_insert5_le x y z p a
      calc (F.biUnion id).card ≤ (U ∪ W).card := Finset.card_le_card hsub
        _ ≤ U.card + W.card := Finset.card_union_le U W
        _ ≤ 5 + 2 := Nat.add_le_add hU_le hW_le
    · exact absurd (hab.symm.trans hac) hbc
    · exact absurd (hab.trans hbc) hac
    · -- a = b ≠ c
      subst hab
      exact star2_bound h3 hint htau3 hT₀ hAx hAy hAz hT₀_eq hAx_eq hAy_eq hAz_eq
        hxy hxz hyz hpx hpy hpz hax hay haz hap hcx hcy hcz hcp hac
    · exact absurd (hac.trans hbc.symm) hab
    · -- a = c ≠ b
      subst hac
      have hT₀' : T₀ = {x, z, y} := hT₀_eq.trans (triple_swap23 x y z)
      exact star2_bound h3 hint htau3 hT₀ hAx hAz hAy hT₀' hAx_eq hAz_eq hAy_eq
        hxz hxy hyz.symm hpx hpz hpy hax haz hay hap hbx hbz hby hbp hab
    · -- b = c ≠ a
      subst hbc
      have hT₀' : T₀ = {y, z, x} := hT₀_eq.trans ((Finset.insert_comm x y {z}).trans (triple_swap23 y x z))
      exact star2_bound h3 hint htau3 hT₀ hAy hAz hAx hT₀' hAy_eq hAz_eq hAx_eq
        hyz hxy.symm hxz.symm hpy hpz hpx hby hbz hbx hbp hay haz hax hap (Ne.symm hab)
    · -- Star3: a, b, c pairwise distinct
      let U : Finset (Fin m) := {x, y, z, p, a, b, c}
      have hsub : F.biUnion id ⊆ U := by
        intro w hw
        by_contra hwU
        rcases Finset.mem_biUnion.mp hw with ⟨T, hT, hwT⟩
        rcases inter_triple_or3 (hT₀_eq ▸ hint T hT T₀ hT₀) with hqx | hqy | hqz
        · exact star3_contra h3 hint htau3 hT₀ hAx hAy hAz hT hT₀_eq hAx_eq hAy_eq hAz_eq
            hqx hwT hwU hxy hxz hpx.symm hyz hpy.symm hpz.symm hab hac hbc hay haz hap hbx hbz hbp hcx hcy hcp
        · have hT₀' : T₀ = {y, x, z} := hT₀_eq.trans (Finset.insert_comm x y {z})
          have hwU' : w ∉ ({y, x, z, p, b, a, c} : Finset (Fin m)) := fun h =>
            hwU (mem_perm7_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
          exact star3_contra h3 hint htau3 hT₀ hAy hAx hAz hT hT₀' hAy_eq hAx_eq hAz_eq
            hqy hwT hwU' hxy.symm hyz hpy.symm hxz hpx.symm hpz.symm (Ne.symm hab) hbc hac hbx hbz hbp hay haz hap hcy hcx hcp
        · have hT₀' : T₀ = {z, x, y} := hT₀_eq.trans ((triple_swap23 x y z).trans (Finset.insert_comm x z {y}))
          have hwU' : w ∉ ({z, x, y, p, c, a, b} : Finset (Fin m)) := fun h =>
            hwU (mem_perm7_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
          exact star3_contra h3 hint htau3 hT₀ hAz hAx hAy hT hT₀' hAz_eq hAx_eq hAy_eq
            hqz hwT hwU' hxz.symm hyz.symm hpz.symm hxy hpx.symm hpy.symm (Ne.symm hac) (Ne.symm hbc) hab hcx hcy hcp haz hay hap hbz hbx hbp
      exact le_trans (Finset.card_le_card hsub) (card_insert7_le x y z p a b c)
  · -- Pasch: Sx ∩ Sy ∩ Sz = ∅
    have hmem_Sy_ne : ∀ {q : Fin m}, q ∈ Sx → q ≠ x ∧ q ≠ y ∧ q ≠ z := fun {q} hq =>
      ⟨(Finset.mem_erase.mp hq).1, fun h => hyAx (h ▸ (Finset.mem_erase.mp hq).2),
       fun h => hzAx (h ▸ (Finset.mem_erase.mp hq).2)⟩
    have hc_ex : ∃ c, c ∈ Sx ∧ c ∈ Sy := by
      rcases hint Ax hAx Ay hAy with ⟨c, hc⟩
      rw [Finset.mem_inter] at hc
      have hcx : c ≠ x := fun h => hxAy (h ▸ hc.2)
      have hcy : c ≠ y := fun h => hyAx (h ▸ hc.1)
      exact ⟨c, Finset.mem_erase.mpr ⟨hcx, hc.1⟩, Finset.mem_erase.mpr ⟨hcy, hc.2⟩⟩
    have hb_ex : ∃ b, b ∈ Sx ∧ b ∈ Sz := by
      rcases hint Ax hAx Az hAz with ⟨b, hb⟩
      rw [Finset.mem_inter] at hb
      have hbx : b ≠ x := fun h => hxAz (h ▸ hb.2)
      have hbz : b ≠ z := fun h => hzAx (h ▸ hb.1)
      exact ⟨b, Finset.mem_erase.mpr ⟨hbx, hb.1⟩, Finset.mem_erase.mpr ⟨hbz, hb.2⟩⟩
    have ha_ex : ∃ a, a ∈ Sy ∧ a ∈ Sz := by
      rcases hint Ay hAy Az hAz with ⟨a, ha⟩
      rw [Finset.mem_inter] at ha
      have hay : a ≠ y := fun h => hyAz (h ▸ ha.2)
      have haz : a ≠ z := fun h => hzAy (h ▸ ha.1)
      exact ⟨a, Finset.mem_erase.mpr ⟨hay, ha.1⟩, Finset.mem_erase.mpr ⟨haz, ha.2⟩⟩
    rcases hc_ex with ⟨c, hcSx, hcSy⟩
    rcases hb_ex with ⟨b, hbSx, hbSz⟩
    rcases ha_ex with ⟨a, haSy, haSz⟩
    have hc_not_Sz : c ∉ Sz := fun h => hstar ⟨c, hcSx, hcSy, h⟩
    have hb_not_Sy : b ∉ Sy := fun h => hstar ⟨b, hbSx, h, hbSz⟩
    have ha_not_Sx : a ∉ Sx := fun h => hstar ⟨a, h, haSy, haSz⟩
    have hab : a ≠ b := fun h => ha_not_Sx (h ▸ hbSx)
    have hac : a ≠ c := fun h => ha_not_Sx (h ▸ hcSx)
    have hbc : b ≠ c := fun h => hb_not_Sy (h ▸ hcSy)
    rcases second_of_pair hSx_card hbSx with ⟨c', hc'b, hSx_eq⟩
    have hcc' : c = c' := by
      have hcb : c ∈ ({b, c'} : Finset (Fin m)) := hSx_eq ▸ hcSx
      rcases Finset.mem_insert.mp hcb with h | h
      · exact (hbc.symm h).elim
      · exact Finset.mem_singleton.mp h
    subst hcc'
    rcases second_of_pair hSy_card haSy with ⟨c'', _, hSy_eq⟩
    have hSy_c : c ∈ ({a, c''} : Finset (Fin m)) := hSy_eq ▸ hcSy
    have hc'' : c = c'' := by
      rcases Finset.mem_insert.mp hSy_c with h | h
      · exact (hac.symm h).elim
      · exact Finset.mem_singleton.mp h
    subst hc''
    rcases second_of_pair hSz_card haSz with ⟨b'', _, hSz_eq⟩
    have hSz_b : b ∈ ({a, b''} : Finset (Fin m)) := hSz_eq ▸ hbSz
    have hb'' : b = b'' := by
      rcases Finset.mem_insert.mp hSz_b with h | h
      · exact (hab.symm h).elim
      · exact Finset.mem_singleton.mp h
    subst hb''
    have hAx_eq : Ax = {x, b, c} := (Finset.insert_erase hxAx).symm.trans (congrArg (insert x) hSx_eq)
    have hAy_eq : Ay = {y, a, c} := (Finset.insert_erase hyAy).symm.trans (congrArg (insert y) hSy_eq)
    have hAz_eq : Az = {z, a, b} := (Finset.insert_erase hzAz).symm.trans (congrArg (insert z) hSz_eq)
    have hbx : b ≠ x := (hmem_Sy_ne hbSx).1
    have hby : b ≠ y := (hmem_Sy_ne hbSx).2.1
    have hbz : b ≠ z := (hmem_Sy_ne hbSx).2.2
    have hcx : c ≠ x := (hmem_Sy_ne hcSx).1
    have hcy : c ≠ y := (hmem_Sy_ne hcSx).2.1
    have hcz : c ≠ z := (hmem_Sy_ne hcSx).2.2
    have hax : a ≠ x := fun h => hxAy (h ▸ (Finset.mem_erase.mp haSy).2)
    have hay : a ≠ y := (Finset.mem_erase.mp haSy).1
    have haz : a ≠ z := (Finset.mem_erase.mp haSz).1
    let U : Finset (Fin m) := {x, y, z, a, b, c}
    let W : Finset (Fin m) := (F.biUnion id) \ U
    have hsub : F.biUnion id ⊆ U ∪ W := fun w hw => by
      by_cases hwU : w ∈ U
      · exact Finset.mem_union_left _ hwU
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hw, hwU⟩)
    have hclass : ∀ T ∈ F, ∀ w ∈ T, w ∉ U →
        (T = {x, a, w} ∨ T = {y, b, w} ∨ T = {z, c, w}) := by
      intro T hT w hwT hwU
      rcases inter_triple_or3 (hT₀_eq ▸ hint T hT T₀ hT₀) with hqx | hqy | hqz
      · left
        have hTAy := hint T hT Ay hAy; have hTAz := hint T hT Az hAz
        rw [hAy_eq] at hTAy; rw [hAz_eq] at hTAz
        exact pasch_classify (h3 T hT) hqx hwT hwU hxy hxz hax.symm hbx.symm hcx.symm
          hyz hby.symm hcz hbc.symm hTAy hTAz
      · right; left
        have hwU' : w ∉ ({y, x, z, b, a, c} : Finset (Fin m)) := fun h =>
          hwU (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        have hTAx := hint T hT Ax hAx; have hTAz := hint T hT Az hAz
        rw [hAx_eq] at hTAx; rw [hAz_eq] at hTAz
        have hTAx' : (T ∩ {x, b, c}).Nonempty := hTAx
        have hTAz' : (T ∩ {z, b, a}).Nonempty := by rwa [triple_swap23 z b a]
        exact pasch_classify (h3 T hT) hqy hwT hwU' hxy.symm hyz hby.symm hay.symm hcy.symm
          hxz hax.symm hcz hac.symm hTAx' hTAz'
      · right; right
        have hwU' : w ∉ ({z, x, y, c, a, b} : Finset (Fin m)) := fun h =>
          hwU (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        have hTAx := hint T hT Ax hAx; have hTAy := hint T hT Ay hAy
        rw [hAx_eq] at hTAx; rw [hAy_eq] at hTAy
        have hTAx' : (T ∩ {x, c, b}).Nonempty := by rwa [triple_swap23 x c b]
        have hTAy' : (T ∩ {y, c, a}).Nonempty := by rwa [triple_swap23 y c a]
        exact pasch_classify (h3 T hT) hqz hwT hwU' hxz.symm hyz.symm hcz.symm haz.symm hbz.symm
          hxy hax.symm hby hab.symm hTAx' hTAy'
    have hW_le : W.card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ => ?_
      by_contra hne12
      rcases Finset.mem_sdiff.mp hw₁ with ⟨hw1F, hw1U⟩
      rcases Finset.mem_sdiff.mp hw₂ with ⟨hw2F, hw2U⟩
      rcases Finset.mem_biUnion.mp hw1F with ⟨T₁, hT₁, hw1T⟩
      rcases Finset.mem_biUnion.mp hw2F with ⟨T₂, hT₂, hw2T⟩
      have hw1x : w₁ ≠ x := fun h => hw1U (by simp [U, h])
      have hw1y : w₁ ≠ y := fun h => hw1U (by simp [U, h])
      have hw1z : w₁ ≠ z := fun h => hw1U (by simp [U, h])
      have hw1a : w₁ ≠ a := fun h => hw1U (by simp [U, h])
      have hw1b : w₁ ≠ b := fun h => hw1U (by simp [U, h])
      have hw1c : w₁ ≠ c := fun h => hw1U (by simp [U, h])
      have hw2x : w₂ ≠ x := fun h => hw2U (by simp [U, h])
      have hw2y : w₂ ≠ y := fun h => hw2U (by simp [U, h])
      have hw2z : w₂ ≠ z := fun h => hw2U (by simp [U, h])
      have hw2a : w₂ ≠ a := fun h => hw2U (by simp [U, h])
      have hw2b : w₂ ≠ b := fun h => hw2U (by simp [U, h])
      have hw2c : w₂ ≠ c := fun h => hw2U (by simp [U, h])
      have hT12 := hint T₁ hT₁ T₂ hT₂
      rcases hclass T₁ hT₁ w₁ hw1T hw1U with h1 | h1 | h1 <;>
      rcases hclass T₂ hT₂ w₂ hw2T hw2U with h2 | h2 | h2
      · exact pasch_no_two h3 hint htau3 hT₀ hAx hT₁ hT₂ hT₀_eq hAx_eq h1 h2 hne12
          hw1U hw2U hby.symm hcy.symm hbz.symm hcz.symm
      · rw [h1, h2] at hT12
        exact not_inter_triple hxy hbx.symm hw2x.symm hay hab hw2a.symm hw1y hw1b hne12 hT12
      · rw [h1, h2] at hT12
        exact not_inter_triple hxz hcx.symm hw2x.symm haz hac hw2a.symm hw1z hw1c hne12 hT12
      · rw [h1, h2] at hT12
        exact not_inter_triple hxy.symm hay.symm hw2y.symm hbx hab.symm hw2b.symm hw1x hw1a hne12 hT12
      · have hT₀' : T₀ = {y, x, z} := hT₀_eq.trans (Finset.insert_comm x y {z})
        have hAy' : Ay = {y, a, c} := hAy_eq
        have hw1U' : w₁ ∉ ({y, x, z, b, a, c} : Finset (Fin m)) := fun h =>
          hw1U (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        have hw2U' : w₂ ∉ ({y, x, z, b, a, c} : Finset (Fin m)) := fun h =>
          hw2U (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        exact pasch_no_two h3 hint htau3 hT₀ hAy hT₁ hT₂ hT₀' hAy' h1 h2 hne12
          hw1U' hw2U' hax.symm hcx.symm haz.symm hcz.symm
      · rw [h1, h2] at hT12
        exact not_inter_triple hyz hcy.symm hw2y.symm hbz hbc hw2b.symm hw1z hw1c hne12 hT12
      · rw [h1, h2] at hT12
        exact not_inter_triple hxz.symm haz.symm hw2z.symm hcx hac.symm hw2c.symm hw1x hw1a hne12 hT12
      · rw [h1, h2] at hT12
        exact not_inter_triple hyz.symm hbz.symm hw2z.symm hcy hbc.symm hw2c.symm hw1y hw1b hne12 hT12
      · have hT₀'' : T₀ = {z, x, y} := hT₀_eq.trans ((triple_swap23 x y z).trans (Finset.insert_comm x z {y}))
        have hAz'' : Az = {z, a, b} := hAz_eq
        have hw1U'' : w₁ ∉ ({z, x, y, c, a, b} : Finset (Fin m)) := fun h =>
          hw1U (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        have hw2U'' : w₂ ∉ ({z, x, y, c, a, b} : Finset (Fin m)) := fun h =>
          hw2U (mem_perm6_of_mem (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) (by simp [U]) h)
        exact pasch_no_two h3 hint htau3 hT₀ hAz hT₁ hT₂ hT₀'' hAz'' h1 h2 hne12
          hw1U'' hw2U'' hax.symm hbx.symm hay.symm hby.symm
    have hU_le : U.card ≤ 6 := card_insert6_le x y z a b c
    calc (F.biUnion id).card ≤ (U ∪ W).card := Finset.card_le_card hsub
      _ ≤ U.card + W.card := Finset.card_union_le U W
      _ ≤ 6 + 1 := Nat.add_le_add hU_le hW_le

/-! ### Section 6: Zero-Exception $\mathrm{Bowtie}$ Theorem for ALL $m \ge 8, t \ge 1$ -/

private def orderedPairsAt (n : ℕ) (v : Fin n) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 ≠ v ∧ p.2 ≠ v ∧ p.1 ≠ p.2)

private lemma mem_orderedPairsAt {n : ℕ} {v : Fin n} {p : Fin n × Fin n} :
    p ∈ orderedPairsAt n v ↔ p.1 ≠ v ∧ p.2 ≠ v ∧ p.1 ≠ p.2 := by
  simp [orderedPairsAt]

private lemma card_orderedPairsAt (n : ℕ) (v : Fin n) :
    (orderedPairsAt n v).card = (n - 1) * (n - 2) := by
  have hpart : orderedPairsAt n v =
      (Finset.univ.erase v).biUnion (fun x =>
        ((Finset.univ.erase v).erase x).image (fun y => (x, y))) := by
    ext ⟨x, y⟩
    simp only [orderedPairsAt, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, hy, hxy⟩
      exact ⟨x, ⟨hx, trivial⟩, y, ⟨hxy.symm, hy, trivial⟩, rfl, rfl⟩
    · rintro ⟨a, ⟨ha, _⟩, b, ⟨hba, hb, _⟩, rfl, rfl⟩
      exact ⟨ha, hb, hba.symm⟩
  rw [hpart, Finset.card_biUnion]
  · have h1 : ∀ x ∈ Finset.univ.erase v,
        (((Finset.univ.erase v).erase x).image (fun y => (x, y))).card = n - 2 := by
      intro x hx
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
      rw [Finset.card_erase_of_mem hx, Finset.card_erase_of_mem (Finset.mem_univ v),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [Finset.sum_congr rfl h1, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro x₁ _ x₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
    exact hne (Prod.mk.inj heq).1.symm

private def orderedRainbowAtSet {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) :
    Finset (Fin n × Fin n) :=
  (orderedPairsAt n v).filter (fun p =>
    c.color v p.1 ≠ c.color v p.2 ∧
    c.color v p.1 ≠ c.color p.1 p.2 ∧
    c.color v p.2 ≠ c.color p.1 p.2)

private def orderedRainbowAt {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) : ℕ :=
  (orderedRainbowAtSet c v).card

private def orderedMonoAt {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) : ℕ :=
  ((orderedPairsAt n v).filter (fun p =>
    c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2)).card

private def orderedBiAt {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) : ℕ :=
  ((orderedPairsAt n v).filter (fun p =>
    ¬(c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2) ∧
    ¬(c.color v p.1 ≠ c.color v p.2 ∧ c.color v p.1 ≠ c.color p.1 p.2 ∧
      c.color v p.2 ≠ c.color p.1 p.2))).card

private def orderedMonoColorAt {n m t : ℕ} (c : BalancedColoring n m t)
    (v : Fin n) (d : Fin m) : ℕ :=
  ((orderedPairsAt n v).filter (fun p =>
    c.color v p.1 = d ∧ c.color v p.2 = d ∧ c.color p.1 p.2 = d)).card

private def orderedRainbowAtColor {n m t : ℕ} (c : BalancedColoring n m t)
    (v : Fin n) (d : Fin m) : ℕ :=
  ((orderedRainbowAtSet c v).filter (fun p =>
    c.color v p.1 = d ∨ c.color v p.2 = d ∨ c.color p.1 p.2 = d)).card

private def orderedRainbowAtAvoid {n m t : ℕ} (c : BalancedColoring n m t)
    (v : Fin n) (a b : Fin m) : ℕ :=
  ((orderedRainbowAtSet c v).filter (fun p =>
    c.color v p.1 ≠ a ∧ c.color v p.2 ≠ a ∧ c.color p.1 p.2 ≠ a ∧
    c.color v p.1 ≠ b ∧ c.color v p.2 ≠ b ∧ c.color p.1 p.2 ≠ b)).card

private def orderedMonoTriColor {n m t : ℕ} (c : BalancedColoring n m t) (d : Fin m) : ℕ :=
  ((orderedTriples n).filter (fun p =>
    c.color p.1 p.2.1 = d ∧ c.color p.1 p.2.2 = d ∧ c.color p.2.1 p.2.2 = d)).card

private lemma sum_orderedMonoColorAt {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) :
    ∑ d : Fin m, orderedMonoColorAt c v d = orderedMonoAt c v := by
  unfold orderedMonoColorAt orderedMonoAt
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2
  · rw [if_pos h]
    have hsum : ∑ d : Fin m, (if c.color v p.1 = d ∧ c.color v p.2 = d ∧ c.color p.1 p.2 = d then 1 else 0) =
        ∑ d : Fin m, (if d = c.color v p.1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d = c.color v p.1
      · subst hd; simp [h.1, h.1.symm.trans h.2]
      · simp [hd, Ne.symm hd]
    rw [hsum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    intro hd
    exact h ⟨hd.1.trans hd.2.1.symm, hd.1.trans hd.2.2.symm⟩

private lemma sum_orderedMonoAt {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ v : Fin n, orderedMonoAt c v = orderedMonoTri c := by
  unfold orderedMonoAt orderedMonoTri
  have hbi : ∑ v : Fin n, ((orderedPairsAt n v).filter (fun p =>
        c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2)).card =
      ((Finset.univ : Finset (Fin n)).biUnion (fun v =>
        ((orderedPairsAt n v).filter (fun p =>
          c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2)).image
          (fun p => (v, p)))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hbi]
  refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
  · intro ⟨v, x, y⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨v', _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨⟨x', y'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [Finset.mem_filter, mem_orderedPairsAt] at hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmem.1.1.symm, hmem.1.2.1.symm, hmem.1.2.2⟩, hmem.2⟩
  · intro ⟨v, x, y⟩ hp
    rw [Finset.mem_filter] at hp
    have htr := (Finset.mem_filter.mp hp.1).2
    refine ⟨(v, x, y), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨mem_orderedPairsAt.mpr
        ⟨htr.1.symm, htr.2.1.symm, htr.2.2⟩, hp.2⟩, rfl⟩⟩, rfl⟩

private lemma sum_orderedMonoTriColor {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ d : Fin m, orderedMonoTriColor c d = orderedMonoTri c := by
  unfold orderedMonoTriColor orderedMonoTri
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : c.color p.1 p.2.1 = c.color p.1 p.2.2 ∧ c.color p.1 p.2.1 = c.color p.2.1 p.2.2
  · rw [if_pos h]
    have hsum : ∑ d : Fin m, (if c.color p.1 p.2.1 = d ∧ c.color p.1 p.2.2 = d ∧
          c.color p.2.1 p.2.2 = d then 1 else 0) =
        ∑ d : Fin m, (if d = c.color p.1 p.2.1 then 1 else 0) := by
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hd : d = c.color p.1 p.2.1
      · subst hd; simp [h.1, h.1.symm.trans h.2]
      · simp [hd, Ne.symm hd]
    rw [hsum, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [if_neg]
    intro hd
    exact h ⟨hd.1.trans hd.2.1.symm, hd.1.trans hd.2.2.symm⟩

private lemma card_mono_at_vx_vy {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) :
    ((orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color v p.2)).card =
      m * t * (t - 1) := by
  have hpart : (orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color v p.2) =
      Finset.univ.biUnion (fun col : Fin m =>
        (c.colorNeighbors v col).biUnion (fun x =>
          ((c.colorNeighbors v col).erase x).image (fun y => (x, y)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_orderedPairsAt, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_erase, Finset.mem_image, c.mem_colorNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, heq⟩
      exact ⟨c.color v x, x, ⟨hx, rfl⟩, y, ⟨hxy.symm, hy, heq.symm⟩, rfl, rfl⟩
    · rintro ⟨col, a, ⟨ha, hca⟩, b, ⟨hba, hb, hcb⟩, rfl, rfl⟩
      exact ⟨⟨ha, hb, hba.symm⟩, hca.trans hcb.symm⟩
  rw [hpart, Finset.card_biUnion]
  · have hcol : ∀ col : Fin m,
        ((c.colorNeighbors v col).biUnion (fun x =>
          ((c.colorNeighbors v col).erase x).image (fun y => (x, y)))).card = t * (t - 1) := by
      intro col
      rw [Finset.card_biUnion]
      · have hx : ∀ x ∈ c.colorNeighbors v col,
            (((c.colorNeighbors v col).erase x).image (fun y => (x, y))).card = t - 1 := by
          intro x hx
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_erase_of_mem hx, c.card_colorNeighbors]
        rw [Finset.sum_congr rfl hx, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.sum_congr rfl (fun col _ => hcol col), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  · intro c₁ _ c₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨x₁, hx₁, hi1⟩
    rcases Finset.mem_image.mp hi1 with ⟨y₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨x₂, hx₂, hi2⟩
    rcases Finset.mem_image.mp hi2 with ⟨y₂, _, heq⟩
    have hx_eq : x₁ = x₂ := (Prod.mk.inj heq).1.symm
    subst hx_eq
    rw [c.mem_colorNeighbors] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)

private lemma card_mono_at_vx_xy {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) :
    ((orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color p.1 p.2)).card =
      m * t * (t - 1) := by
  have hpart : (orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color p.1 p.2) =
      Finset.univ.biUnion (fun col : Fin m =>
        (c.colorNeighbors v col).biUnion (fun x =>
          ((c.colorNeighbors x col).erase v).image (fun y => (x, y)))) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_orderedPairsAt, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Finset.mem_erase, Finset.mem_image, c.mem_colorNeighbors, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, heq⟩
      exact ⟨c.color v x, x, ⟨hx, rfl⟩, y, ⟨hy, hxy.symm, heq.symm⟩, rfl, rfl⟩
    · rintro ⟨col, a, ⟨ha, hca⟩, b, ⟨hb, hba, hcb⟩, rfl, rfl⟩
      exact ⟨⟨ha, hb, hba.symm⟩, hca.trans hcb.symm⟩
  rw [hpart, Finset.card_biUnion]
  · have hcol : ∀ col : Fin m,
        ((c.colorNeighbors v col).biUnion (fun x =>
          ((c.colorNeighbors x col).erase v).image (fun y => (x, y)))).card = t * (t - 1) := by
      intro col
      rw [Finset.card_biUnion]
      · have hx : ∀ x ∈ c.colorNeighbors v col,
            (((c.colorNeighbors x col).erase v).image (fun y => (x, y))).card = t - 1 := by
          intro x hx
          rcases c.mem_colorNeighbors.mp hx with ⟨hxv, hcx⟩
          have hvx : v ∈ c.colorNeighbors x col :=
            c.mem_colorNeighbors.mpr ⟨hxv.symm, by rw [c.symm]; exact hcx⟩
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
            Finset.card_erase_of_mem hvx, c.card_colorNeighbors]
        rw [Finset.sum_congr rfl hx, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [Finset.sum_congr rfl (fun col _ => hcol col), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  · intro c₁ _ c₂ _ hne
    dsimp [Function.onFun]; rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases Finset.mem_biUnion.mp hp1 with ⟨x₁, hx₁, hi1⟩
    rcases Finset.mem_image.mp hi1 with ⟨y₁, _, rfl⟩
    rcases Finset.mem_biUnion.mp hp2 with ⟨x₂, hx₂, hi2⟩
    rcases Finset.mem_image.mp hi2 with ⟨y₂, _, heq⟩
    have hx_eq : x₁ = x₂ := (Prod.mk.inj heq).1.symm
    subst hx_eq
    rw [c.mem_colorNeighbors] at hx₁ hx₂
    exact hne (hx₁.2.symm.trans hx₂.2)

private lemma card_mono_at_vy_xy {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) :
    ((orderedPairsAt n v).filter (fun p => c.color v p.2 = c.color p.1 p.2)).card =
      m * t * (t - 1) := by
  rw [← card_mono_at_vx_xy c v]
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro ⟨x, y⟩ hp
    simp only [Finset.mem_filter, mem_orderedPairsAt] at hp ⊢
    exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by rw [c.symm y x]; exact hp.2⟩
  · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩; rfl
  · intro ⟨y, x⟩ hp
    simp only [Finset.mem_filter, mem_orderedPairsAt] at hp
    refine ⟨(x, y), ?_, rfl⟩
    simp only [Finset.mem_filter, mem_orderedPairsAt]
    exact ⟨⟨hp.1.2.1, hp.1.1, hp.1.2.2.symm⟩, by rw [c.symm x y]; exact hp.2⟩

private theorem vertex_rainbow_identity {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 3 ≤ m) (ht : 1 ≤ t) (v : Fin n) :
    orderedRainbowAt c v = m * t * ((m - 3) * t + 2) + 2 * orderedMonoAt c v := by
  have hpart : orderedMonoAt c v + orderedBiAt c v + orderedRainbowAt c v =
      (n - 1) * (n - 2) := by
    rw [← card_orderedPairsAt n v]
    have hsum : ∑ _p ∈ orderedPairsAt n v, (1 : ℕ) = (orderedPairsAt n v).card := by simp
    rw [← hsum]
    unfold orderedMonoAt orderedBiAt orderedRainbowAt orderedRainbowAtSet
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases h1 : c.color v p.1 = c.color v p.2 ∧ c.color v p.1 = c.color p.1 p.2
    · have h23 : c.color v p.2 = c.color p.1 p.2 := h1.1.symm.trans h1.2
      simp [h1.1, h23]
    · by_cases h2 : c.color v p.1 ≠ c.color v p.2 ∧
          c.color v p.1 ≠ c.color p.1 p.2 ∧ c.color v p.2 ≠ c.color p.1 p.2
      · simp [h2]
      · simp [h1, h2]
  have hcher : 3 * orderedMonoAt c v + orderedBiAt c v = 3 * (m * t * (t - 1)) := by
    have h1 := card_mono_at_vx_vy c v
    have h2 := card_mono_at_vx_xy c v
    have h3 := card_mono_at_vy_xy c v
    have htot :
        ((orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color v p.2)).card +
        ((orderedPairsAt n v).filter (fun p => c.color v p.1 = c.color p.1 p.2)).card +
        ((orderedPairsAt n v).filter (fun p => c.color v p.2 = c.color p.1 p.2)).card =
        3 * (m * t * (t - 1)) := by omega
    rw [← htot]
    unfold orderedMonoAt orderedBiAt
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    set a := c.color v p.1
    set b := c.color v p.2
    set d := c.color p.1 p.2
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
  have hn1 : n - 1 = m * t := by omega
  have hmt : 1 ≤ m * t := by nlinarith
  have hn2 : n - 2 = m * t - 1 := by omega
  rw [hn1, hn2] at hpart
  zify [hm, ht, hmt] at hpart hcher ⊢
  linarith

private lemma card_colorNeighbors_ne_count {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 1 ≤ m) (v : Fin n) (d : Fin m) :
    (Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ d)).card = (m - 1) * t := by
  have hpart : Finset.univ.erase v =
      c.colorNeighbors v d ∪ Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ d) := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      c.mem_colorNeighbors, Finset.mem_filter, true_and]
    constructor
    · intro hw
      by_cases hc : c.color v w = d
      · exact Or.inl ⟨hw, hc⟩
      · exact Or.inr ⟨hw, hc⟩
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
  have hdisj : Disjoint (c.colorNeighbors v d)
      (Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ d)) := by
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact (Finset.mem_filter.mp h2).2.2 (c.mem_colorNeighbors.mp h1).2
  have hcard := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, c.card_colorNeighbors,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin] at hcard
  have hsub : t + (Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ d)).card = m * t := by omega
  have hmt : t + (m - 1) * t = m * t := by
    have : 1 + (m - 1) = m := by omega
    calc t + (m - 1) * t = (1 + (m - 1)) * t := by ring
      _ = m * t := by rw [this]
  omega

private def outNeighbors {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) (d : Fin m) :
    Finset (Fin n) :=
  Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ d)

private def dOutEdges {n m t : ℕ} (c : BalancedColoring n m t) (v : Fin n) (d : Fin m) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ∈ c.colorNeighbors v d ∧ p.2 ∈ outNeighbors c v d ∧ c.color p.1 p.2 = d)).card

private lemma card_d_out_plus_mono {n m t : ℕ} (c : BalancedColoring n m t)
    (v : Fin n) (d : Fin m) :
    dOutEdges c v d + orderedMonoColorAt c v d = t * (t - 1) := by
  let Nd := c.colorNeighbors v d
  let Xv := outNeighbors c v d
  let S_all := Nd.biUnion (fun x => ((c.colorNeighbors x d).erase v).image (fun y => (x, y)))
  have hS_card : S_all.card = t * (t - 1) := by
    rw [Finset.card_biUnion]
    · have hx : ∀ x ∈ Nd, (((c.colorNeighbors x d).erase v).image (fun y => (x, y))).card = t - 1 := by
        intro x hx
        rcases c.mem_colorNeighbors.mp hx with ⟨hxv, hcx⟩
        have hvx : v ∈ c.colorNeighbors x d :=
          c.mem_colorNeighbors.mpr ⟨hxv.symm, by rw [c.symm]; exact hcx⟩
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem hvx, c.card_colorNeighbors]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
    · intro x₁ _ x₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hmono_eq : ((orderedPairsAt n v).filter (fun p =>
      c.color v p.1 = d ∧ c.color v p.2 = d ∧ c.color p.1 p.2 = d)) =
      S_all.filter (fun p => c.color v p.2 = d) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, mem_orderedPairsAt, S_all, Finset.mem_biUnion, Finset.mem_erase,
      Finset.mem_image, c.mem_colorNeighbors, Prod.mk.injEq, Nd]
    constructor
    · rintro ⟨⟨hx, hy, hxy⟩, h1, h2, h3⟩
      exact ⟨⟨x, ⟨hx, h1⟩, y, ⟨hy, hxy.symm, h3⟩, rfl, rfl⟩, h2⟩
    · rintro ⟨⟨a, ⟨ha, hca⟩, b, ⟨hb, hba, hcb⟩, rfl, rfl⟩, h2⟩
      exact ⟨⟨ha, hb, hba.symm⟩, hca, h2, hcb⟩
  have hout_eq : Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ c.colorNeighbors v d ∧ p.2 ∈ outNeighbors c v d ∧ c.color p.1 p.2 = d) =
      S_all.filter (fun p => c.color v p.2 ≠ d) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all, Finset.mem_biUnion,
      Finset.mem_erase, Finset.mem_image, c.mem_colorNeighbors, Prod.mk.injEq, Nd, outNeighbors]
    constructor
    · rintro ⟨⟨hx, hcx⟩, ⟨hy, hcy⟩, hxy⟩
      have hne : y ≠ x := fun h => hcy (h ▸ hcx)
      exact ⟨⟨x, ⟨hx, hcx⟩, y, ⟨hy, hne, hxy⟩, rfl, rfl⟩, hcy⟩
    · rintro ⟨⟨a, ⟨ha, hca⟩, b, ⟨hb, _, hcb⟩, rfl, rfl⟩, hne⟩
      exact ⟨⟨ha, hca⟩, ⟨hb, hne⟩, hcb⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S_all)
    (fun p => c.color v p.2 = d)
  rw [← hmono_eq, ← hout_eq, hS_card, add_comm] at hsplit
  exact hsplit

private lemma card_d_edges_Xv {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 2 ≤ m) (ht : 1 ≤ t) (v : Fin n) (d : Fin m) :
    (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ outNeighbors c v d ∧
      p.2 ∈ outNeighbors c v d ∧
      p.1 ≠ p.2 ∧ c.color p.1 p.2 = d)).card =
    t * ((m - 2) * t + 1) + orderedMonoColorAt c v d := by
  let Nd := c.colorNeighbors v d
  let Xv := outNeighbors c v d
  let S_all := Xv.biUnion (fun x => (c.colorNeighbors x d).image (fun y => (x, y)))
  have hS_card : S_all.card = (m - 1) * t * t := by
    rw [Finset.card_biUnion]
    · have hx : ∀ x ∈ Xv, ((c.colorNeighbors x d).image (fun y => (x, y))).card = t := by
        intro x _
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          c.card_colorNeighbors]
      rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul]
      dsimp [Xv, outNeighbors]
      rw [card_colorNeighbors_ne_count c hn (by omega) v d]
    · intro x₁ _ x₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hXv_eq : Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ Xv ∧ p.2 ∈ Xv ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = d) =
      S_all.filter (fun p => c.color v p.2 ≠ d) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all, Finset.mem_biUnion,
      Finset.mem_image, c.mem_colorNeighbors, Prod.mk.injEq, Xv, outNeighbors]
    constructor
    · rintro ⟨⟨hx, hcx⟩, ⟨hy, hcy⟩, hxy, hcol⟩
      exact ⟨⟨x, ⟨hx, hcx⟩, y, ⟨hxy.symm, hcol⟩, rfl, rfl⟩, hcy⟩
    · rintro ⟨⟨a, ⟨ha, hca⟩, b, ⟨hba, hcb⟩, rfl, rfl⟩, hneb⟩
      have hbv : b ≠ v := by
        intro h; subst h
        rw [c.symm] at hcb
        exact hca hcb
      exact ⟨⟨ha, hca⟩, ⟨hbv, hneb⟩, hba.symm, hcb⟩
  have hNd_eq : Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ Nd ∧ p.2 ∈ Xv ∧ c.color p.1 p.2 = d) =
      (S_all.filter (fun p => ¬(c.color v p.2 ≠ d))).image (fun p => (p.2, p.1)) := by
    ext ⟨y, x⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all, Finset.mem_biUnion,
      Finset.mem_image, c.mem_colorNeighbors, Nd, Xv, outNeighbors, not_not]
    constructor
    · rintro ⟨⟨hy, hcy⟩, ⟨hx, hcx⟩, hcol⟩
      have hxy : y ≠ x := fun h => hcx (h ▸ hcy)
      exact ⟨(x, y), ⟨⟨x, ⟨hx, hcx⟩, y, ⟨hxy, by rw [c.symm]; exact hcol⟩, rfl⟩, hcy⟩, rfl⟩
    · rintro ⟨p, ⟨⟨a, ⟨ha, hca⟩, b, ⟨hba, hcb⟩, rfl⟩, hcbv⟩, hp_eq⟩
      rcases Prod.mk.inj hp_eq with ⟨rfl, rfl⟩
      have hbv : b ≠ v := by
        intro h; subst h; rw [c.symm] at hcb; exact hca hcb
      exact ⟨⟨hbv, hcbv⟩, ⟨ha, hca⟩, by rw [c.symm]; exact hcb⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S_all)
    (fun p => c.color v p.2 ≠ d)
  have himg : (S_all.filter (fun p => ¬(c.color v p.2 ≠ d))).card =
      ((S_all.filter (fun p => ¬(c.color v p.2 ≠ d))).image (fun p => (p.2, p.1))).card := by
    rw [Finset.card_image_of_injective _ (fun a b h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)]
  rw [himg, ← hNd_eq, ← hXv_eq, hS_card] at hsplit
  dsimp [Xv] at hsplit
  change _ + dOutEdges c v d = (m - 1) * t * t at hsplit
  have hout := card_d_out_plus_mono c v d
  zify [hm, (show 1 ≤ m by omega), ht] at hsplit hout ⊢
  linarith

private lemma orderedRainbowAtColor_le {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 2 ≤ m) (ht : 1 ≤ t) (v : Fin n) (d : Fin m) :
    orderedRainbowAtColor c v d ≤ 3 * t * ((m - 2) * t + 1) + 3 * orderedMonoColorAt c v d := by
  let Nd := c.colorNeighbors v d
  let Xv := outNeighbors c v d
  let A1 := (orderedRainbowAtSet c v).filter (fun p => c.color v p.1 = d)
  let A2 := (orderedRainbowAtSet c v).filter (fun p => c.color v p.2 = d)
  let A3 := (orderedRainbowAtSet c v).filter (fun p => c.color p.1 p.2 = d)
  have hcov : (orderedRainbowAtSet c v).filter
      (fun p => c.color v p.1 = d ∨ c.color v p.2 = d ∨ c.color p.1 p.2 = d) ⊆
      A1 ∪ (A2 ∪ A3) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    rcases hp.2 with h1 | h2 | h3
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, h3⟩))
  have h123 : orderedRainbowAtColor c v d ≤ A1.card + A2.card + A3.card := by
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    change orderedRainbowAtColor c v d ≤ _ at hcard
    omega
  have hKout := card_d_out_plus_mono c v d
  have hA1_le : A1.card ≤ t * ((m - 2) * t + 1) + orderedMonoColorAt c v d := by
    let S_all := Nd.biUnion (fun x => Xv.image (fun y => (x, y)))
    have hS_card : S_all.card = t * ((m - 1) * t) := by
      rw [Finset.card_biUnion]
      · have hx : ∀ x ∈ Nd, (Xv.image (fun y => (x, y))).card = (m - 1) * t := by
          intro x _
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          exact card_colorNeighbors_ne_count c hn (by omega) v d
        rw [Finset.sum_congr rfl hx, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
      · intro x₁ _ x₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hA1_sub : A1 ⊆ S_all.filter (fun p => c.color p.1 p.2 ≠ d) := by
      intro ⟨x, y⟩ hp
      simp only [A1, orderedRainbowAtSet, Finset.mem_filter, mem_orderedPairsAt] at hp
      rcases hp with ⟨⟨⟨hx, hy, _⟩, ⟨h1, h2, _⟩⟩, hc1⟩
      have hcy : c.color v y ≠ d := fun h => h1 (hc1.trans h.symm)
      have hxy : c.color x y ≠ d := fun h => h2 (hc1.trans h.symm)
      refine Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨x, c.mem_colorNeighbors.mpr ⟨hx, hc1⟩,
        Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hcy⟩, rfl⟩⟩, hxy⟩
    have hKout_eq : S_all.filter (fun p => c.color p.1 p.2 = d) =
        Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ Nd ∧ p.2 ∈ Xv ∧ c.color p.1 p.2 = d) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_all,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, ha, b, hb, rfl, rfl⟩, hcol⟩
        exact ⟨ha, hb, hcol⟩
      · rintro ⟨hx, hy, hcol⟩
        exact ⟨⟨x, hx, y, hy, rfl, rfl⟩, hcol⟩
    have hsplit := Finset.card_filter_add_card_filter_not (s := S_all)
      (fun p => c.color p.1 p.2 = d)
    rw [hKout_eq, hS_card, add_comm] at hsplit
    change (S_all.filter (fun p => c.color p.1 p.2 ≠ d)).card + dOutEdges c v d =
      t * ((m - 1) * t) at hsplit
    have hcard_le := Finset.card_le_card hA1_sub
    zify [hm, (show 1 ≤ m by omega), ht] at hcard_le hsplit hKout ⊢
    linarith
  have hA2_le : A2.card ≤ t * ((m - 2) * t + 1) + orderedMonoColorAt c v d := by
    have h21 : A2.card = A1.card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro ⟨x, y⟩ hp
        simp only [A1, A2, orderedRainbowAtSet, Finset.mem_filter, mem_orderedPairsAt] at hp ⊢
        exact ⟨⟨⟨hp.1.1.2.1, hp.1.1.1, hp.1.1.2.2.symm⟩,
          ⟨hp.1.2.1.symm, by rw [c.symm y x]; exact hp.1.2.2.2,
           by rw [c.symm y x]; exact hp.1.2.2.1⟩⟩, hp.2⟩
      · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩; rfl
      · intro ⟨y, x⟩ hp
        simp only [A1, orderedRainbowAtSet, Finset.mem_filter, mem_orderedPairsAt] at hp
        refine ⟨(x, y), ?_, rfl⟩
        simp only [A2, orderedRainbowAtSet, Finset.mem_filter, mem_orderedPairsAt]
        exact ⟨⟨⟨hp.1.1.2.1, hp.1.1.1, hp.1.1.2.2.symm⟩,
          ⟨hp.1.2.1.symm, by rw [c.symm x y]; exact hp.1.2.2.2,
           by rw [c.symm x y]; exact hp.1.2.2.1⟩⟩, hp.2⟩
    omega
  have hA3_le : A3.card ≤ t * ((m - 2) * t + 1) + orderedMonoColorAt c v d := by
    have hsub : A3 ⊆ Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ∈ outNeighbors c v d ∧ p.2 ∈ outNeighbors c v d ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = d) := by
      intro ⟨x, y⟩ hp
      simp only [A3, orderedRainbowAtSet, Finset.mem_filter, mem_orderedPairsAt, outNeighbors] at hp ⊢
      rcases hp with ⟨⟨⟨hx, hy, hxy⟩, ⟨_, h2, h3⟩⟩, hc3⟩
      exact ⟨Finset.mem_univ _, ⟨Finset.mem_univ _, hx, fun h => h2 (h.trans hc3.symm)⟩,
        ⟨Finset.mem_univ _, hy, fun h => h3 (h.trans hc3.symm)⟩, hxy, hc3⟩
    exact (Finset.card_le_card hsub).trans (card_d_edges_Xv c hn hm ht v d).le
  have hmul3 : 3 * (t * ((m - 2) * t + 1)) = 3 * t * ((m - 2) * t + 1) := by ring
  omega

private lemma orderedRainbowAt_avoid_two_ge {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) (v : Fin n) {a b : Fin m} (hab : a ≠ b) :
    ((m - 8) * (m - 1) + 2) * t ^ 2 + (2 * m - 4) * t ≤ orderedRainbowAtAvoid c v a b := by
  have hcov : orderedRainbowAtSet c v ⊆
      (orderedRainbowAtSet c v).filter (fun p =>
        c.color v p.1 ≠ a ∧ c.color v p.2 ≠ a ∧ c.color p.1 p.2 ≠ a ∧
        c.color v p.1 ≠ b ∧ c.color v p.2 ≠ b ∧ c.color p.1 p.2 ≠ b) ∪
      ((orderedRainbowAtSet c v).filter (fun p => c.color v p.1 = a ∨ c.color v p.2 = a ∨ c.color p.1 p.2 = a) ∪
       (orderedRainbowAtSet c v).filter (fun p => c.color v p.1 = b ∨ c.color v p.2 = b ∨ c.color p.1 p.2 = b)) := by
    intro p hp
    by_cases hA : c.color v p.1 = a ∨ c.color v p.2 = a ∨ c.color p.1 p.2 = a
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA⟩))
    · by_cases hB : c.color v p.1 = b ∨ c.color v p.2 = b ∨ c.color p.1 p.2 = b
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hB⟩))
      · push Not at hA hB
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, hA.1, hA.2.1, hA.2.2, hB.1, hB.2.1, hB.2.2⟩)
  have hle : orderedRainbowAt c v ≤
      orderedRainbowAtAvoid c v a b + orderedRainbowAtColor c v a + orderedRainbowAtColor c v b := by
    have hcard := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    change orderedRainbowAt c v ≤ orderedRainbowAtAvoid c v a b +
      (orderedRainbowAtColor c v a + orderedRainbowAtColor c v b) at hcard
    omega
  have hid := vertex_rainbow_identity c hn (by omega) ht v
  have hca := orderedRainbowAtColor_le c hn (by omega) ht v a
  have hcb := orderedRainbowAtColor_le c hn (by omega) ht v b
  have hsum_ab : orderedMonoColorAt c v a + orderedMonoColorAt c v b ≤ orderedMonoAt c v := by
    rw [← sum_orderedMonoColorAt c v]
    have h2 : orderedMonoColorAt c v a + orderedMonoColorAt c v b =
        ∑ d ∈ ({a, b} : Finset (Fin m)), orderedMonoColorAt c v d := by
      rw [Finset.sum_pair hab]
    rw [h2]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hma : orderedMonoColorAt c v a ≤ t * (t - 1) := by
    have := card_d_out_plus_mono c v a; omega
  have hmb : orderedMonoColorAt c v b ≤ t * (t - 1) := by
    have := card_d_out_plus_mono c v b; omega
  zify [hm, (show 2 ≤ m by omega), (show 3 ≤ m by omega), (show 4 ≤ 2 * m by omega),
    (show 1 ≤ m by omega), ht] at hle hid hca hcb hsum_ab hma hmb ⊢
  nlinarith

private lemma finset_cauchy_schwarz_int {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
      2 * ((s.card : ℤ) * ∑ i ∈ s, (f i) ^ 2 - (∑ i ∈ s, f i) ^ 2) := by
    have hsub : ∀ i j : ι, (f i - f j) ^ 2 = f i ^ 2 + f j ^ 2 - 2 * (f i * f j) :=
      fun i j => by ring
    simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma goodman_color_bound_int {n m t : ℕ} (c : BalancedColoring n m t)
    (V : Finset (Fin n)) (d0 : Fin m) :
    let K := (Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = d0)).card
    let T := (Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
      p.1 ∈ V ∧ p.2.1 ∈ V ∧ p.2.2 ∈ V ∧
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      c.color p.1 p.2.1 = d0 ∧ c.color p.1 p.2.2 = d0 ∧ c.color p.2.1 p.2.2 = d0)).card
    2 * (K : ℤ) ^ 2 - (V.card : ℤ) ^ 2 * (K : ℤ) ≤ (V.card : ℤ) * (T : ℤ) := by
  intro K T
  let Kset := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ∈ V ∧ p.2 ∈ V ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = d0)
  let N_V : Fin n → Finset (Fin n) := fun a => V.filter (fun b => b ≠ a ∧ c.color a b = d0)
  let deg : Fin n → ℕ := fun a => (N_V a).card
  have hK_sum : K = ∑ a ∈ V, deg a := by
    dsimp [K, deg, N_V]
    simp only [Finset.card_filter]
    rw [Fintype.sum_prod_type]
    have hs : ∀ a : Fin n,
        ∑ b : Fin n, (if a ∈ V ∧ b ∈ V ∧ a ≠ b ∧ c.color a b = d0 then 1 else 0) =
        if a ∈ V then ∑ b ∈ V, (if b ≠ a ∧ c.color a b = d0 then 1 else 0) else 0 := by
      intro a
      by_cases ha : a ∈ V
      · rw [if_pos ha]
        have hV : ∑ b ∈ V, (if b ≠ a ∧ c.color a b = d0 then 1 else 0) =
            ∑ b : Fin n, if b ∈ V then (if b ≠ a ∧ c.color a b = d0 then 1 else 0) else 0 := by
          rw [Finset.sum_ite_mem, Finset.univ_inter]
        rw [hV]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : b ∈ V
        · by_cases hba : b ≠ a
          · by_cases hc : c.color a b = d0 <;> simp [ha, hb, hba, hba.symm, hc]
          · have heq : b = a := not_not.mp hba
            subst heq; simp
        · simp [hb]
      · rw [if_neg ha]
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
    simp_rw [hs]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hK_deg1 : ∑ p ∈ Kset, deg p.1 = ∑ a ∈ V, deg a * deg a := by
    have hpart : Kset = V.biUnion (fun a => (N_V a).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [Kset, N_V, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨ha, hb, hab, hc⟩
        exact ⟨a, ha, b, ⟨hb, hab.symm, hc⟩, rfl, rfl⟩
      · rintro ⟨x, hx, y, ⟨hy, hyx, hc⟩, rfl, rfl⟩
        exact ⟨hx, hy, hyx.symm, hc⟩
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_image]
      · simp [deg]
      · intro b₁ _ b₂ _ heq; exact (Prod.mk.inj heq).2
    · intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hK_deg2 : ∑ p ∈ Kset, deg p.2 = ∑ p ∈ Kset, deg p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ⟨a, b⟩ hp
      simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.2.1, hp.1, hp.2.2.1.symm, by rw [c.symm]; exact hp.2.2.2⟩
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; rfl
    · intro ⟨b, a⟩ hp
      simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp.2.1, hp.1,
        hp.2.2.1.symm, by rw [c.symm]; exact hp.2.2.2⟩, rfl⟩
  have hT_eq : T = ∑ p ∈ Kset, (N_V p.1 ∩ N_V p.2).card := by
    dsimp [T]
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hr : ∑ x : Fin n, ∑ y : Fin n × Fin n,
          (if x ∈ V ∧ y.1 ∈ V ∧ y.2 ∈ V ∧ x ≠ y.1 ∧ x ≠ y.2 ∧ y.1 ≠ y.2 ∧
              c.color x y.1 = d0 ∧ c.color x y.2 = d0 ∧ c.color y.1 y.2 = d0 then 1 else 0) =
        ∑ p : Fin n × Fin n, ∑ z : Fin n,
          (if p.1 ∈ V ∧ p.2 ∈ V ∧ z ∈ V ∧ p.1 ≠ p.2 ∧ p.1 ≠ z ∧ p.2 ≠ z ∧
              c.color p.1 p.2 = d0 ∧ c.color p.1 z = d0 ∧ c.color p.2 z = d0 then 1 else 0) := by
      simp_rw [Fintype.sum_prod_type]
    rw [hr, Finset.sum_filter]
    have hpt : ∀ p : Fin n × Fin n,
        (∑ z : Fin n, if p.1 ∈ V ∧ p.2 ∈ V ∧ z ∈ V ∧ p.1 ≠ p.2 ∧ p.1 ≠ z ∧ p.2 ≠ z ∧
            c.color p.1 p.2 = d0 ∧ c.color p.1 z = d0 ∧ c.color p.2 z = d0 then 1 else 0) =
        if p ∈ Kset then (N_V p.1 ∩ N_V p.2).card else 0 := by
      intro p
      by_cases hp : p ∈ Kset
      · rw [if_pos hp]
        have hcard_int : (N_V p.1 ∩ N_V p.2).card =
            ∑ z : Fin n, if z ∈ N_V p.1 ∩ N_V p.2 then 1 else 0 := by
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [hcard_int]
        simp only [Kset, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz : z ∈ N_V p.1 ∩ N_V p.2
        · simp only [Finset.mem_inter, N_V, Finset.mem_filter] at hz
          rw [if_pos ⟨hp.1, hp.2.1, hz.1.1, hp.2.2.1, hz.1.2.1.symm, hz.2.2.1.symm,
              hp.2.2.2, hz.1.2.2, hz.2.2.2⟩, if_pos (by simp [N_V, hz])]
        · rw [if_neg, if_neg hz]
          intro h
          apply hz
          simp only [Finset.mem_inter, N_V, Finset.mem_filter]
          exact ⟨⟨h.2.2.1, h.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.1⟩,
            ⟨h.2.2.1, h.2.2.2.2.2.1.symm, h.2.2.2.2.2.2.2.2⟩⟩
      · rw [if_neg hp]
        exact Finset.sum_eq_zero fun z _ => by
          rw [if_neg]
          intro h
          exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩)
    simp_rw [hpt]
    refine Finset.sum_congr rfl fun p _ => by simp [Kset]
  have hinter_bound : ∑ p ∈ Kset, ((deg p.1 : ℤ) + (deg p.2 : ℤ) - (V.card : ℤ)) ≤
      ∑ p ∈ Kset, ((N_V p.1 ∩ N_V p.2).card : ℤ) := by
    refine Finset.sum_le_sum fun p _ => ?_
    have hunion : N_V p.1 ∪ N_V p.2 ⊆ V := by
      intro z hz
      rcases Finset.mem_union.mp hz with h | h <;> exact (Finset.mem_filter.mp h).1
    have hc1 := Finset.card_le_card hunion
    have hc2 := Finset.card_union_add_card_inter (N_V p.1) (N_V p.2)
    dsimp [deg]
    zify at hc1 hc2 ⊢
    linarith
  have hcs := finset_cauchy_schwarz_int V (fun a => (deg a : ℤ))
  have hT_z : (T : ℤ) = ∑ p ∈ Kset, ((N_V p.1 ∩ N_V p.2).card : ℤ) := by exact_mod_cast hT_eq
  have hK1_z : ∑ p ∈ Kset, (deg p.1 : ℤ) = ∑ a ∈ V, (deg a : ℤ) ^ 2 := by
    have : ∑ p ∈ Kset, (deg p.1 : ℤ) = ∑ a ∈ V, ((deg a * deg a : ℕ) : ℤ) := by
      exact_mod_cast hK_deg1
    rw [this]
    refine Finset.sum_congr rfl fun a _ => by push_cast; ring
  have hK2_z : ∑ p ∈ Kset, (deg p.2 : ℤ) = ∑ p ∈ Kset, (deg p.1 : ℤ) := by
    exact_mod_cast hK_deg2
  have hK_z : (K : ℤ) = ∑ a ∈ V, (deg a : ℤ) := by exact_mod_cast hK_sum
  have hconst_z : ∑ _p ∈ Kset, (V.card : ℤ) = (K : ℤ) * (V.card : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hinter_bound
  rw [hconst_z, hK2_z, hK1_z, ← hT_z] at hinter_bound
  rw [← hK_z] at hcs
  have hV_nonneg : (0 : ℤ) ≤ (V.card : ℤ) := Int.natCast_nonneg _
  have hmul_V := mul_le_mul_of_nonneg_left hinter_bound hV_nonneg
  linarith

/-- **Zero-Exception $\mathrm{Bowtie}$ Theorem (ALL $m \ge 8, t \ge 1$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 8$ and $t \ge 1$ contains a rainbow Bowtie! -/
theorem hasRainbow_Bowtie_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphBowtie := by
  by_contra hno
  let palAt : Fin n → Finset (Finset (Fin m)) := fun v =>
    (Finset.univ.powersetCard 3).filter (fun P =>
      ∃ x y : Fin n, (x, y) ∈ orderedRainbowAtSet c v ∧
        ({c.color v x, c.color v y, c.color x y} : Finset (Fin m)) = P)
  have hpal3 : ∀ v, ∀ P ∈ palAt v, P.card = 3 := fun v P hP =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
  have hpal_int : ∀ v, ∀ P₁ ∈ palAt v, ∀ P₂ ∈ palAt v, (P₁ ∩ P₂).Nonempty := by
    intro v P₁ hP₁ P₂ hP₂
    rcases (Finset.mem_filter.mp hP₁).2 with ⟨x₁, y₁, hxy₁, rfl⟩
    rcases (Finset.mem_filter.mp hP₂).2 with ⟨x₂, y₂, hxy₂, rfl⟩
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hdisj' : Disjoint ({c.color v x₁, c.color v y₁, c.color x₁ y₁} : Finset (Fin m))
        ({c.color v x₂, c.color v y₂, c.color x₂ y₂} : Finset (Fin m)) :=
      Finset.disjoint_iff_inter_eq_empty.mpr hdisj
    have h1 := (Finset.mem_filter.mp hxy₁).1
    have h2 := (Finset.mem_filter.mp hxy₂).1
    have hr1 := (Finset.mem_filter.mp hxy₁).2
    have hr2 := (Finset.mem_filter.mp hxy₂).2
    rw [mem_orderedPairsAt] at h1 h2
    have hne : ∀ c₁ ∈ ({c.color v x₁, c.color v y₁, c.color x₁ y₁} : Finset (Fin m)),
        ∀ c₂ ∈ ({c.color v x₂, c.color v y₂, c.color x₂ y₂} : Finset (Fin m)), c₁ ≠ c₂ :=
      fun c₁ hc₁ c₂ hc₂ heq => Finset.disjoint_left.mp hdisj' hc₁ (heq ▸ hc₂)
    have hx12 : x₁ ≠ x₂ := fun h => hne (c.color v x₁) (by simp) (c.color v x₂) (by simp) (congrArg (c.color v) h)
    have hx1y2 : x₁ ≠ y₂ := fun h => hne (c.color v x₁) (by simp) (c.color v y₂) (by simp) (congrArg (c.color v) h)
    have hy1x2 : y₁ ≠ x₂ := fun h => hne (c.color v y₁) (by simp) (c.color v x₂) (by simp) (congrArg (c.color v) h)
    have hy12 : y₁ ≠ y₂ := fun h => hne (c.color v y₁) (by simp) (c.color v y₂) (by simp) (congrArg (c.color v) h)
    have hv_nd : List.Nodup [v, x₁, y₁, x₂, y₂] := by
      simp [h1.1.symm, h1.2.1.symm, h2.1.symm, h2.2.1.symm, h1.2.2, hx12, hx1y2, hy1x2, hy12, h2.2.2]
    have hc_nd : List.Nodup [c.color v x₁, c.color v y₁, c.color x₁ y₁,
        c.color v x₂, c.color v y₂, c.color x₂ y₂] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨hr1.1, hr1.2.1, hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp)⟩,
        ⟨hr1.2.2, hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp)⟩,
        ⟨hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp)⟩,
        ⟨hr2.1, hr2.2.1⟩, hr2.2.2⟩
    exact hno (hasRainbow_Bowtie_of_witness c v x₁ y₁ x₂ y₂ hv_nd hc_nd)
  have hpal_tau3 : ∀ v, ∀ a b : Fin m, ∃ P ∈ palAt v, a ∉ P ∧ b ∉ P := by
    intro v a b
    by_cases hab : a = b
    · subst hab
      have hne_ex : ∃ b' : Fin m, a ≠ b' := by
        rcases Finset.one_lt_card.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega :
            1 < (Finset.univ : Finset (Fin m)).card) with ⟨u₁, _, u₂, _, hu12⟩
        by_cases ha1 : a = u₁
        · exact ⟨u₂, ha1 ▸ hu12⟩
        · exact ⟨u₁, ha1⟩
      rcases hne_ex with ⟨b', hab'⟩
      have hpos : 0 < orderedRainbowAtAvoid c v a b' := by
        have hlb := orderedRainbowAt_avoid_two_ge c hn hm ht v hab'
        have h1 : 0 < (2 * m - 4) * t := by
          have : 1 ≤ 2 * m - 4 := by omega
          exact Nat.mul_pos this ht
        omega
      rcases Finset.card_pos.mp hpos with ⟨⟨x, y⟩, hmem⟩
      rw [Finset.mem_filter] at hmem
      have hr := (Finset.mem_filter.mp hmem.1).2
      refine ⟨{c.color v x, c.color v y, c.color x y},
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, x, y, hmem.1, rfl⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hr.1, hr.2.1]),
          Finset.card_insert_of_notMem (by simp [hr.2.2]), Finset.card_singleton]
      · simp [hmem.2.1.symm, hmem.2.2.1.symm, hmem.2.2.2.1.symm]
      · simp [hmem.2.1.symm, hmem.2.2.1.symm, hmem.2.2.2.1.symm]
    · have hpos : 0 < orderedRainbowAtAvoid c v a b := by
        have hlb := orderedRainbowAt_avoid_two_ge c hn hm ht v hab
        have h1 : 0 < (2 * m - 4) * t := by
          have : 1 ≤ 2 * m - 4 := by omega
          exact Nat.mul_pos this ht
        omega
      rcases Finset.card_pos.mp hpos with ⟨⟨x, y⟩, hmem⟩
      rw [Finset.mem_filter] at hmem
      have hr := (Finset.mem_filter.mp hmem.1).2
      refine ⟨{c.color v x, c.color v y, c.color x y},
        Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, x, y, hmem.1, rfl⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem (by simp [hr.1, hr.2.1]),
          Finset.card_insert_of_notMem (by simp [hr.2.2]), Finset.card_singleton]
      · simp [hmem.2.1.symm, hmem.2.2.1.symm, hmem.2.2.2.1.symm]
      · simp [hmem.2.2.2.2.1.symm, hmem.2.2.2.2.2.1.symm, hmem.2.2.2.2.2.2.symm]
  have hS_le7 : ∀ v, ((palAt v).biUnion id).card ≤ 7 := fun v =>
    erdos_lovasz_tau3_card_le_7 (palAt v) (hpal3 v) (hpal_int v) (hpal_tau3 v)
  by_cases hm9 : 9 ≤ m
  · have hn_pos : 0 < n := by omega
    let v0 : Fin n := ⟨0, hn_pos⟩
    let Sv := (palAt v0).biUnion id
    have hsub : orderedRainbowAtSet c v0 ⊆
        Sv.biUnion (fun a => (Sv.erase a).biUnion (fun b =>
          (c.colorNeighbors v0 a).biUnion (fun x =>
            (c.colorNeighbors v0 b).image (fun y => (x, y))))) := by
      intro ⟨x, y⟩ hp
      have h1 := (Finset.mem_filter.mp hp).1
      have h2 := (Finset.mem_filter.mp hp).2
      rw [mem_orderedPairsAt] at h1
      let P : Finset (Fin m) := {c.color v0 x, c.color v0 y, c.color x y}
      have hP : P ∈ palAt v0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, x, y, hp, rfl⟩
        rw [Finset.card_insert_of_notMem (by simp [h2.1, h2.2.1]),
          Finset.card_insert_of_notMem (by simp [h2.2.2]), Finset.card_singleton]
      have haS : c.color v0 x ∈ Sv := Finset.mem_biUnion.mpr ⟨P, hP, by simp [P]⟩
      have hbS : c.color v0 y ∈ Sv := Finset.mem_biUnion.mpr ⟨P, hP, by simp [P]⟩
      exact Finset.mem_biUnion.mpr ⟨c.color v0 x, haS, Finset.mem_biUnion.mpr ⟨c.color v0 y,
        Finset.mem_erase.mpr ⟨h2.1.symm, hbS⟩, Finset.mem_biUnion.mpr ⟨x,
          c.mem_colorNeighbors.mpr ⟨h1.1, rfl⟩, Finset.mem_image.mpr ⟨y,
            c.mem_colorNeighbors.mpr ⟨h1.2.1, rfl⟩, rfl⟩⟩⟩⟩
    have hcard_ub : orderedRainbowAt c v0 ≤ Sv.card * (Sv.card - 1) * t * t := by
      have hle := Finset.card_le_card hsub
      have hbi : (Sv.biUnion (fun a => (Sv.erase a).biUnion (fun b =>
          (c.colorNeighbors v0 a).biUnion (fun x =>
            (c.colorNeighbors v0 b).image (fun y => (x, y)))))).card ≤
          ∑ a ∈ Sv, ∑ b ∈ Sv.erase a, ∑ _x ∈ c.colorNeighbors v0 a,
            (c.colorNeighbors v0 b).card := by
        refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun a _ =>
          le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun b _ =>
            le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun _ _ =>
              Finset.card_image_le)))
      have hsimp : (∑ a ∈ Sv, ∑ b ∈ Sv.erase a, ∑ _x ∈ c.colorNeighbors v0 a,
          (c.colorNeighbors v0 b).card) = Sv.card * (Sv.card - 1) * t * t := by
        have h1 : ∀ a ∈ Sv, (∑ b ∈ Sv.erase a, ∑ _x ∈ c.colorNeighbors v0 a,
            (c.colorNeighbors v0 b).card) = (Sv.card - 1) * t * t := by
          intro a ha
          have h2 : ∀ b ∈ Sv.erase a, (∑ _x ∈ c.colorNeighbors v0 a,
              (c.colorNeighbors v0 b).card) = t * t := by
            intro b _
            rw [c.card_colorNeighbors, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
          rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_erase_of_mem ha, smul_eq_mul]
          ring
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
        ring
      exact le_trans hle (le_trans hbi hsimp.le)
    have h7 : Sv.card ≤ 7 := hS_le7 v0
    have hmul : Sv.card * (Sv.card - 1) * t * t ≤ 42 * t * t := by
      have h1 : Sv.card * (Sv.card - 1) ≤ 7 * 6 := Nat.mul_le_mul h7 (by omega)
      calc Sv.card * (Sv.card - 1) * t * t
          = (Sv.card * (Sv.card - 1) * t) * t := rfl
        _ ≤ (42 * t) * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_right t h1)
        _ = 42 * t * t := rfl
    have hid := vertex_rainbow_identity c hn (by omega) ht v0
    zify [hm9, (show 3 ≤ m by omega)] at hid hcard_ub hmul
    have hm9_z : (9 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm9
    have ht1_z : (1 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht
    have hdiff : (m : ℤ) * (t : ℤ) * (((m : ℤ) - 3) * (t : ℤ) + 2) -
        (54 * (t : ℤ) ^ 2 + 18 * (t : ℤ)) =
        ((m : ℤ) - 9) * ((m : ℤ) + 6) * (t : ℤ) ^ 2 + 2 * ((m : ℤ) - 9) * (t : ℤ) := by ring
    have hnonneg : 0 ≤ ((m : ℤ) - 9) * ((m : ℤ) + 6) * (t : ℤ) ^ 2 +
        2 * ((m : ℤ) - 9) * (t : ℤ) := by
      have h1 : 0 ≤ (m : ℤ) - 9 := by linarith
      have h2 : 0 ≤ (m : ℤ) + 6 := by linarith
      have h3 : 0 ≤ (t : ℤ) := by linarith
      positivity
    linarith
  · have hm8 : m = 8 := by omega
    subst hm8
    have hmiss_ex : ∀ v : Fin n, ∃ c0 : Fin 8, c0 ∉ (palAt v).biUnion id := by
      intro v
      by_contra hall
      push Not at hall
      have hle : (Finset.univ : Finset (Fin 8)).card ≤ ((palAt v).biUnion id).card :=
        Finset.card_le_card (fun c0 _ => hall c0)
      rw [Finset.card_univ, Fintype.card_fin] at hle
      have := hS_le7 v
      omega
    choose miss hmiss using hmiss_ex
    have hper_v : ∀ v : Fin n,
        (orderedMonoAt c v : ℤ) + 8 * t ≤ (t : ℤ) ^ 2 ∧
        30 * (t : ℤ) ^ 4 + 17 * (t : ℤ) ^ 3 + 2 * (t : ℤ) ^ 2 ≤
          7 * (t : ℤ) * (orderedMonoTriColor c (miss v) : ℤ) := by
      intro v
      let c0 := miss v
      let Xv := Finset.univ.filter (fun w => w ≠ v ∧ c.color v w ≠ c0)
      let cols7 := Finset.univ.erase c0
      let K_in : Fin 8 → ℕ := fun d => (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ∈ c.colorNeighbors v d ∧ p.2 ∈ c.colorNeighbors v d ∧
        p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0)).card
      let T_in : Fin 8 → ℕ := fun d => (Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
        p.1 ∈ c.colorNeighbors v d ∧ p.2.1 ∈ c.colorNeighbors v d ∧ p.2.2 ∈ c.colorNeighbors v d ∧
        p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
        c.color p.1 p.2.1 = c0 ∧ c.color p.1 p.2.2 = c0 ∧ c.color p.2.1 p.2.2 = c0)).card
      have hno_cross : ∀ x y : Fin n, x ∈ Xv → y ∈ Xv → x ≠ y → c.color x y = c0 →
          c.color v x = c.color v y := by
        intro x y hx hy hxy hcol
        by_contra hdiff
        have hxv := (Finset.mem_filter.mp hx).2.1
        have hxc := (Finset.mem_filter.mp hx).2.2
        have hyv := (Finset.mem_filter.mp hy).2.1
        have hyc := (Finset.mem_filter.mp hy).2.2
        have hp : (x, y) ∈ orderedRainbowAtSet c v :=
          Finset.mem_filter.mpr ⟨mem_orderedPairsAt.mpr ⟨hxv, hyv, hxy⟩,
            hdiff, hcol ▸ hxc, hcol ▸ hyc⟩
        let P : Finset (Fin 8) := {c.color v x, c.color v y, c.color x y}
        have hP : P ∈ palAt v := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, x, y, hp, rfl⟩
          rw [Finset.card_insert_of_notMem (by simp [hdiff, hcol ▸ hxc]),
            Finset.card_insert_of_notMem (by simp [hcol ▸ hyc]), Finset.card_singleton]
        exact hmiss v (Finset.mem_biUnion.mpr ⟨P, hP, by simp [P, hcol, c0]⟩)
      have hK_part : Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 ∈ Xv ∧ p.2 ∈ Xv ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0) =
          cols7.biUnion (fun d => Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ∈ c.colorNeighbors v d ∧ p.2 ∈ c.colorNeighbors v d ∧
            p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0)) := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_erase, c.mem_colorNeighbors, Xv, cols7]
        constructor
        · rintro ⟨⟨hx, hxc⟩, ⟨hy, hyc⟩, hxy, hcol⟩
          refine ⟨c.color v x, ⟨hxc, trivial⟩, ⟨hx, rfl⟩,
            ⟨hy, (hno_cross x y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hxc⟩)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hyc⟩) hxy hcol).symm⟩, hxy, hcol⟩
        · rintro ⟨d, ⟨hd0, _⟩, ⟨hx, hcx⟩, ⟨hy, hcy⟩, hxy, hcol⟩
          exact ⟨⟨hx, hcx.symm ▸ hd0⟩, ⟨hy, hcy.symm ▸ hd0⟩, hxy, hcol⟩
      have hK_sum : ∑ d ∈ cols7, K_in d = 6 * t ^ 2 + t + orderedMonoColorAt c v c0 := by
        have hdisj : Set.PairwiseDisjoint (cols7 : Set (Fin 8)) (fun d =>
            Finset.univ.filter (fun p : Fin n × Fin n =>
              p.1 ∈ c.colorNeighbors v d ∧ p.2 ∈ c.colorNeighbors v d ∧
              p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0)) := by
          intro d₁ _ d₂ _ hne
          dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne ((c.mem_colorNeighbors.mp h1.2.1).2.symm.trans (c.mem_colorNeighbors.mp h2.2.1).2)
        have hcard := congrArg Finset.card hK_part
        change (Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 ∈ outNeighbors c v c0 ∧ p.2 ∈ outNeighbors c v c0 ∧
          p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0)).card = _ at hcard
        rw [Finset.card_biUnion hdisj, card_d_edges_Xv c hn (by omega) ht v c0] at hcard
        change _ = ∑ d ∈ cols7, K_in d at hcard
        have : 8 - 2 = 6 := rfl
        zify at hcard ⊢
        linarith
      have hper_d : ∀ d ∈ cols7, orderedMonoColorAt c v d + K_in d ≤ t * (t - 1) := by
        intro d hd
        have hdc : d ≠ c0 := (Finset.mem_erase.mp hd).1
        let Nd := c.colorNeighbors v d
        let PairsNd := Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 ∈ Nd ∧ p.2 ∈ Nd ∧ p.1 ≠ p.2)
        have hP_card : PairsNd.card = t * (t - 1) := by
          have hp : PairsNd = Nd.biUnion (fun x => (Nd.erase x).image (fun y => (x, y))) := by
            ext ⟨x, y⟩
            simp only [PairsNd, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨hx, hy, hxy⟩; exact ⟨x, hx, y, ⟨hxy.symm, hy⟩, rfl, rfl⟩
            · rintro ⟨a, ha, b, ⟨hba, hb⟩, rfl, rfl⟩; exact ⟨ha, hb, hba.symm⟩
          rw [hp, Finset.card_biUnion]
          · have hx : ∀ x ∈ Nd, ((Nd.erase x).image (fun y => (x, y))).card = t - 1 := by
              intro x hx
              rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
                Finset.card_erase_of_mem hx, c.card_colorNeighbors]
            rw [Finset.sum_congr rfl hx, Finset.sum_const, c.card_colorNeighbors, smul_eq_mul]
          · intro x₁ _ x₂ _ hne
            dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro p hp1 hp2
            rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
            rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
            exact hne (Prod.mk.inj heq).1.symm
        have hsub1 : (orderedPairsAt n v).filter (fun p =>
            c.color v p.1 = d ∧ c.color v p.2 = d ∧ c.color p.1 p.2 = d) =
            PairsNd.filter (fun p => c.color p.1 p.2 = d) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, mem_orderedPairsAt, PairsNd, Finset.mem_univ,
            true_and, Nd, c.mem_colorNeighbors]
          exact ⟨fun ⟨⟨hx, hy, hxy⟩, c1, c2, c3⟩ => ⟨⟨⟨hx, c1⟩, ⟨hy, c2⟩, hxy⟩, c3⟩,
                 fun ⟨⟨⟨hx, c1⟩, ⟨hy, c2⟩, hxy⟩, c3⟩ => ⟨⟨hx, hy, hxy⟩, c1, c2, c3⟩⟩
        have hsub2 : Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ∈ Nd ∧ p.2 ∈ Nd ∧ p.1 ≠ p.2 ∧ c.color p.1 p.2 = c0) =
            PairsNd.filter (fun p => c.color p.1 p.2 = c0) := by
          ext ⟨x, y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, PairsNd]
          exact ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, h4⟩,
                 fun ⟨⟨h1, h2, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩⟩
        have hdisj : Disjoint (PairsNd.filter (fun p => c.color p.1 p.2 = d))
            (PairsNd.filter (fun p => c.color p.1 p.2 = c0)) := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact hdc ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        have hle : (PairsNd.filter (fun p => c.color p.1 p.2 = d) ∪
            PairsNd.filter (fun p => c.color p.1 p.2 = c0)).card ≤ PairsNd.card :=
          Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [Finset.card_union_of_disjoint hdisj, hP_card, ← hsub1, ← hsub2] at hle
        exact hle
      have hM_bound : (orderedMonoAt c v : ℤ) + 8 * t ≤ (t : ℤ) ^ 2 := by
        have hsum_d := Finset.sum_le_sum hper_d
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c0),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, hK_sum] at hsum_d
        have hsplit_M : orderedMonoAt c v =
            orderedMonoColorAt c v c0 + ∑ d ∈ cols7, orderedMonoColorAt c v d := by
          rw [← sum_orderedMonoColorAt c v, Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
        zify [ht] at hsum_d hsplit_M ⊢
        linarith
      have hT_le : ∑ d ∈ cols7, T_in d ≤ orderedMonoTriColor c c0 := by
        have hpartT : cols7.biUnion (fun d => Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
            p.1 ∈ c.colorNeighbors v d ∧ p.2.1 ∈ c.colorNeighbors v d ∧ p.2.2 ∈ c.colorNeighbors v d ∧
            p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
            c.color p.1 p.2.1 = c0 ∧ c.color p.1 p.2.2 = c0 ∧ c.color p.2.1 p.2.2 = c0)) ⊆
            (orderedTriples n).filter (fun p =>
              c.color p.1 p.2.1 = c0 ∧ c.color p.1 p.2.2 = c0 ∧ c.color p.2.1 p.2.2 = c0) := by
          intro p hp
          rcases Finset.mem_biUnion.mp hp with ⟨d, _, hpf⟩
          rw [Finset.mem_filter] at hpf
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            hpf.2.2.2.2.1, hpf.2.2.2.2.2.1, hpf.2.2.2.2.2.2.1⟩, hpf.2.2.2.2.2.2.2⟩
        have hdisjT : Set.PairwiseDisjoint (cols7 : Set (Fin 8)) (fun d =>
            Finset.univ.filter (fun p : Fin n × Fin n × Fin n =>
              p.1 ∈ c.colorNeighbors v d ∧ p.2.1 ∈ c.colorNeighbors v d ∧ p.2.2 ∈ c.colorNeighbors v d ∧
              p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
              c.color p.1 p.2.1 = c0 ∧ c.color p.1 p.2.2 = c0 ∧ c.color p.2.1 p.2.2 = c0)) := by
          intro d₁ _ d₂ _ hne
          dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          rw [Finset.mem_filter] at h1 h2
          exact hne ((c.mem_colorNeighbors.mp h1.2.1).2.symm.trans (c.mem_colorNeighbors.mp h2.2.1).2)
        have hcT := Finset.card_le_card hpartT
        rw [Finset.card_biUnion hdisjT] at hcT
        exact hcT
      have hgood : 30 * (t : ℤ) ^ 4 + 17 * (t : ℤ) ^ 3 + 2 * (t : ℤ) ^ 2 ≤
          7 * (t : ℤ) * (orderedMonoTriColor c c0 : ℤ) := by
        have hsum_good : ∑ d ∈ cols7, (2 * (K_in d : ℤ) ^ 2 - (t : ℤ) ^ 2 * (K_in d : ℤ)) ≤
            ∑ d ∈ cols7, (t : ℤ) * (T_in d : ℤ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hg := goodman_color_bound_int c (c.colorNeighbors v d) c0
          rw [c.card_colorNeighbors] at hg
          exact hg
        have hcs7 := finset_cauchy_schwarz_int cols7 (fun d => (K_in d : ℤ))
        rw [Finset.card_erase_of_mem (Finset.mem_univ c0), Finset.card_univ, Fintype.card_fin] at hcs7
        norm_num at hcs7
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum_good
        have hK_z : ∑ d ∈ cols7, (K_in d : ℤ) =
            6 * (t : ℤ) ^ 2 + (t : ℤ) + (orderedMonoColorAt c v c0 : ℤ) := by
          exact_mod_cast hK_sum
        have hT_z : ∑ d ∈ cols7, (T_in d : ℤ) ≤ (orderedMonoTriColor c c0 : ℤ) := by
          exact_mod_cast hT_le
        have hT_mul : (t : ℤ) * ∑ d ∈ cols7, (T_in d : ℤ) ≤
            (t : ℤ) * (orderedMonoTriColor c c0 : ℤ) :=
          mul_le_mul_of_nonneg_left hT_z (Int.natCast_nonneg t)
        have hm0 : (0 : ℤ) ≤ (orderedMonoColorAt c v c0 : ℤ) := Int.natCast_nonneg _
        have hpoly : 0 ≤ (orderedMonoColorAt c v c0 : ℤ) *
            (2 * (orderedMonoColorAt c v c0 : ℤ) + 17 * (t : ℤ) ^ 2 + 4 * (t : ℤ)) := by
          positivity
        have h7_sum := mul_le_mul_of_nonneg_left hsum_good (by norm_num : (0 : ℤ) ≤ 7)
        have hsq : 2 * (∑ d ∈ cols7, (K_in d : ℤ)) ^ 2 -
            7 * (t : ℤ) ^ 2 * (∑ d ∈ cols7, (K_in d : ℤ)) ≤
            7 * (t : ℤ) * (orderedMonoTriColor c c0 : ℤ) := by
          linarith
        rw [hK_z] at hsq
        have hexp : 2 * (6 * (t : ℤ) ^ 2 + (t : ℤ) + (orderedMonoColorAt c v c0 : ℤ)) ^ 2 -
            7 * (t : ℤ) ^ 2 * (6 * (t : ℤ) ^ 2 + (t : ℤ) + (orderedMonoColorAt c v c0 : ℤ)) =
            30 * (t : ℤ) ^ 4 + 17 * (t : ℤ) ^ 3 + 2 * (t : ℤ) ^ 2 +
            (orderedMonoColorAt c v c0 : ℤ) *
              (2 * (orderedMonoColorAt c v c0 : ℤ) + 17 * (t : ℤ) ^ 2 + 4 * (t : ℤ)) := by
          ring
        linarith
      exact ⟨hM_bound, hgood⟩
    have hM_ub : 7 * (orderedMonoTri c : ℤ) ≤
        7 * (8 * (t : ℤ) + 1) * ((t : ℤ) ^ 2 - 8 * (t : ℤ)) := by
      have hsum_v : ∑ v : Fin n, ((orderedMonoAt c v : ℤ) + 8 * (t : ℤ)) ≤
          ∑ _v : Fin n, (t : ℤ) ^ 2 :=
        Finset.sum_le_sum fun v _ => (hper_v v).1
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul] at hsum_v
      have hn_z : (n : ℤ) = 8 * (t : ℤ) + 1 := by exact_mod_cast hn
      have hsum_M : ∑ v : Fin n, (orderedMonoAt c v : ℤ) = (orderedMonoTri c : ℤ) := by
        exact_mod_cast sum_orderedMonoAt c
      rw [hsum_M, hn_z] at hsum_v
      linarith
    by_cases hconst : ∀ v₁ v₂ : Fin n, miss v₁ = miss v₂
    · have hn_pos : 0 < n := by omega
      let c0 := miss ⟨0, hn_pos⟩
      rcases exists_rainbow_triangle_of_color c hn (by omega) ht c0 with
        ⟨u, v, w, huv, huw, hvw, hcu, hcv, hcw, hcneq⟩
      have hvw_mem : (v, w) ∈ orderedRainbowAtSet c u := by
        refine Finset.mem_filter.mpr ⟨mem_orderedPairsAt.mpr ⟨huv.symm, huw.symm, hvw⟩, ?_, ?_, hcneq⟩
        · exact fun h => hcv (hcu.symm.trans h).symm
        · exact fun h => hcw (hcu.symm.trans h).symm
      let P : Finset (Fin 8) := {c.color u v, c.color u w, c.color v w}
      have hP : P ∈ palAt u := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, v, w, hvw_mem, rfl⟩
        have h1 : c.color u v ≠ c.color u w := fun h => hcv (hcu.symm.trans h).symm
        have h2 : c.color u v ≠ c.color v w := fun h => hcw (hcu.symm.trans h).symm
        rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
          Finset.card_insert_of_notMem (by simp [hcneq]), Finset.card_singleton]
      have hcmem : miss ⟨0, hn_pos⟩ ∈ (palAt u).biUnion id :=
        Finset.mem_biUnion.mpr ⟨P, hP, by simp [P, hcu, c0]⟩
      rw [hconst ⟨0, hn_pos⟩ u] at hcmem
      exact hmiss u hcmem
    · rcases not_forall.mp hconst with ⟨v₁, hv₁⟩
      rcases not_forall.mp hv₁ with ⟨v₂, hne⟩
      have h1 := (hper_v v₁).2
      have h2 := (hper_v v₂).2
      have hsum2 : (orderedMonoTriColor c (miss v₁) : ℤ) + (orderedMonoTriColor c (miss v₂) : ℤ) ≤
          (orderedMonoTri c : ℤ) := by
        have hs : orderedMonoTriColor c (miss v₁) + orderedMonoTriColor c (miss v₂) ≤
            orderedMonoTri c := by
          rw [← sum_orderedMonoTriColor c]
          have hpair : orderedMonoTriColor c (miss v₁) + orderedMonoTriColor c (miss v₂) =
              ∑ d ∈ ({miss v₁, miss v₂} : Finset (Fin 8)), orderedMonoTriColor c d := by
            rw [Finset.sum_pair hne]
          rw [hpair]
          exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
        exact_mod_cast hs
      have ht_pos : (0 : ℤ) < (t : ℤ) := by exact_mod_cast ht
      nlinarith

/-! ### Section 7: Zero-Exception Lexicographic Non-Amplification & Sharpened $2K_3$ ($m \ge 8$) -/

/-- **Zero-Exception Lexicographic Non-Amplification for ALL $m \ge 8, t \ge 1$**:
Every balanced $m$-coloring of $K_{mt+1}$ ($m \ge 8, t \ge 1$) already contains two rainbow triangles
whose $3$-color palettes are disjoint (hence cannot serve as a $2K_3$/Bowtie-free lexicographic base). -/
theorem exists_disjoint_rainbow_palettes_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) :
    ∃ P₁ P₂ : Finset (Fin m), P₁.card = 3 ∧ P₂.card = 3 ∧ Disjoint P₁ P₂ ∧
      (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ({c.color u v, c.color u w, c.color v w} : Finset (Fin m)) = P₁) ∧
      (∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
        ({c.color u v, c.color u w, c.color v w} : Finset (Fin m)) = P₂) := by
  rcases hasRainbow_Bowtie_ge8 c hn hm ht with ⟨f, hrain⟩
  have hadj : ∀ a b d e : Fin 5, graphBowtie.Adj a b → graphBowtie.Adj d e →
      s(a, b) ≠ s(d, e) → c.color (f a) (f b) ≠ c.color (f d) (f e) :=
    fun _ _ _ _ hab hde hs hcol => hs (hrain hab hde hcol)
  have c01_02 : c.color (f 0) (f 1) ≠ c.color (f 0) (f 2) :=
    hadj 0 1 0 2 (by decide) (by decide) (by decide)
  have c01_12 : c.color (f 0) (f 1) ≠ c.color (f 1) (f 2) :=
    hadj 0 1 1 2 (by decide) (by decide) (by decide)
  have c02_12 : c.color (f 0) (f 2) ≠ c.color (f 1) (f 2) :=
    hadj 0 2 1 2 (by decide) (by decide) (by decide)
  have c03_04 : c.color (f 0) (f 3) ≠ c.color (f 0) (f 4) :=
    hadj 0 3 0 4 (by decide) (by decide) (by decide)
  have c03_34 : c.color (f 0) (f 3) ≠ c.color (f 3) (f 4) :=
    hadj 0 3 3 4 (by decide) (by decide) (by decide)
  have c04_34 : c.color (f 0) (f 4) ≠ c.color (f 3) (f 4) :=
    hadj 0 4 3 4 (by decide) (by decide) (by decide)
  have c01_03 : c.color (f 0) (f 1) ≠ c.color (f 0) (f 3) :=
    hadj 0 1 0 3 (by decide) (by decide) (by decide)
  have c01_04 : c.color (f 0) (f 1) ≠ c.color (f 0) (f 4) :=
    hadj 0 1 0 4 (by decide) (by decide) (by decide)
  have c01_34 : c.color (f 0) (f 1) ≠ c.color (f 3) (f 4) :=
    hadj 0 1 3 4 (by decide) (by decide) (by decide)
  have c02_03 : c.color (f 0) (f 2) ≠ c.color (f 0) (f 3) :=
    hadj 0 2 0 3 (by decide) (by decide) (by decide)
  have c02_04 : c.color (f 0) (f 2) ≠ c.color (f 0) (f 4) :=
    hadj 0 2 0 4 (by decide) (by decide) (by decide)
  have c02_34 : c.color (f 0) (f 2) ≠ c.color (f 3) (f 4) :=
    hadj 0 2 3 4 (by decide) (by decide) (by decide)
  have c12_03 : c.color (f 1) (f 2) ≠ c.color (f 0) (f 3) :=
    hadj 1 2 0 3 (by decide) (by decide) (by decide)
  have c12_04 : c.color (f 1) (f 2) ≠ c.color (f 0) (f 4) :=
    hadj 1 2 0 4 (by decide) (by decide) (by decide)
  have c12_34 : c.color (f 1) (f 2) ≠ c.color (f 3) (f 4) :=
    hadj 1 2 3 4 (by decide) (by decide) (by decide)
  refine ⟨{c.color (f 0) (f 1), c.color (f 0) (f 2), c.color (f 1) (f 2)},
      {c.color (f 0) (f 3), c.color (f 0) (f 4), c.color (f 3) (f 4)}, ?_, ?_, ?_,
      ⟨f 0, f 1, f 2, f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide), rfl⟩,
      ⟨f 0, f 3, f 4, f.injective.ne (by decide), f.injective.ne (by decide),
        f.injective.ne (by decide), rfl⟩⟩
  · rw [Finset.card_insert_of_notMem (by simp [c01_02, c01_12]),
      Finset.card_insert_of_notMem (by simp [c02_12]), Finset.card_singleton]
  · rw [Finset.card_insert_of_notMem (by simp [c03_04, c03_34]),
      Finset.card_insert_of_notMem (by simp [c04_34]), Finset.card_singleton]
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact c01_03 h
    · exact c01_04 h
    · exact c01_34 h
    · exact c02_03 h
    · exact c02_04 h
    · exact c02_34 h
    · exact c12_03 h
    · exact c12_04 h
    · exact c12_34 h

private def orderedRainbowTriAvoid {n m t : ℕ} (c : BalancedColoring n m t) (a b : Fin m) : ℕ :=
  ((orderedTriples n).filter (fun p =>
    c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
    c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
    c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2 ∧
    c.color p.1 p.2.1 ≠ a ∧ c.color p.1 p.2.2 ≠ a ∧ c.color p.2.1 p.2.2 ≠ a ∧
    c.color p.1 p.2.1 ≠ b ∧ c.color p.1 p.2.2 ≠ b ∧ c.color p.2.1 p.2.2 ≠ b)).card

private lemma sum_orderedRainbowAtAvoid {n m t : ℕ} (c : BalancedColoring n m t) (a b : Fin m) :
    ∑ v : Fin n, orderedRainbowAtAvoid c v a b = orderedRainbowTriAvoid c a b := by
  unfold orderedRainbowAtAvoid orderedRainbowTriAvoid orderedRainbowAtSet
  have hbi : ∑ v : Fin n, (((orderedPairsAt n v).filter (fun p =>
        c.color v p.1 ≠ c.color v p.2 ∧ c.color v p.1 ≠ c.color p.1 p.2 ∧
        c.color v p.2 ≠ c.color p.1 p.2)).filter (fun p =>
        c.color v p.1 ≠ a ∧ c.color v p.2 ≠ a ∧ c.color p.1 p.2 ≠ a ∧
        c.color v p.1 ≠ b ∧ c.color v p.2 ≠ b ∧ c.color p.1 p.2 ≠ b)).card =
      ((Finset.univ : Finset (Fin n)).biUnion (fun v =>
        (((orderedPairsAt n v).filter (fun p =>
          c.color v p.1 ≠ c.color v p.2 ∧ c.color v p.1 ≠ c.color p.1 p.2 ∧
          c.color v p.2 ≠ c.color p.1 p.2)).filter (fun p =>
          c.color v p.1 ≠ a ∧ c.color v p.2 ≠ a ∧ c.color p.1 p.2 ≠ a ∧
          c.color v p.1 ≠ b ∧ c.color v p.2 ≠ b ∧ c.color p.1 p.2 ≠ b)).image
          (fun p => (v, p)))).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  rw [hbi]
  refine Finset.card_bij (fun p _ => p) ?_ (fun _ _ _ _ h => h) ?_
  · intro ⟨v, x, y⟩ hp
    rcases Finset.mem_biUnion.mp hp with ⟨v', _, himg⟩
    rcases Finset.mem_image.mp himg with ⟨⟨x', y'⟩, hmem, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl, rfl⟩
    rw [Finset.mem_filter, Finset.mem_filter, mem_orderedPairsAt] at hmem
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hmem.1.1.1.symm, hmem.1.1.2.1.symm, hmem.1.1.2.2⟩,
      hmem.1.2.1, hmem.1.2.2.1, hmem.1.2.2.2, hmem.2⟩
  · intro ⟨v, x, y⟩ hp
    rw [Finset.mem_filter] at hp
    have htr := (Finset.mem_filter.mp hp.1).2
    refine ⟨(v, x, y), Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨mem_orderedPairsAt.mpr ⟨htr.1.symm, htr.2.1.symm, htr.2.2⟩,
         hp.2.1, hp.2.2.1, hp.2.2.2.1⟩, hp.2.2.2.2⟩, rfl⟩⟩, rfl⟩

private lemma orderedRainbowTri_avoid_two_ge {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : 1 ≤ t) {a b : Fin m} (hab : a ≠ b) :
    (m * t + 1) * (((m - 8) * (m - 1) + 2) * t ^ 2 + (2 * m - 4) * t) ≤
      orderedRainbowTriAvoid c a b := by
  have hsum : ∑ _v : Fin n, (((m - 8) * (m - 1) + 2) * t ^ 2 + (2 * m - 4) * t) ≤
      ∑ v : Fin n, orderedRainbowAtAvoid c v a b :=
    Finset.sum_le_sum fun v _ => orderedRainbowAt_avoid_two_ge c hn hm ht v hab
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    sum_orderedRainbowAtAvoid] at hsum
  rwa [← hn]

private def triOfPalette {n m t : ℕ} (c : BalancedColoring n m t) (P : Finset (Fin m)) :
    Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter (fun T =>
    ∃ u ∈ T, ∃ v ∈ T, ∃ w ∈ T, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ({c.color u v, c.color u w, c.color v w} : Finset (Fin m)) = P)

private lemma mem_triOfPalette_card3 {n m t : ℕ} {c : BalancedColoring n m t} {P : Finset (Fin m)}
    {T : Finset (Fin n)} (hT : T ∈ triOfPalette c P) : T.card = 3 :=
  (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hT).1).2

private lemma triOfPalette_mem_at {n m t : ℕ} {c : BalancedColoring n m t} {P : Finset (Fin m)}
    {T : Finset (Fin n)} {v : Fin n} (hT : T ∈ triOfPalette c P) (hv : v ∈ T) :
    ∃ x y : Fin n, x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ T = {v, x, y} ∧
      ({c.color v x, c.color v y, c.color x y} : Finset (Fin m)) = P := by
  have hcard := mem_triOfPalette_card3 hT
  rcases (Finset.mem_filter.mp hT).2 with ⟨u', hu', v', hv', w', hw', h12', h13', h23', rfl⟩
  have hTeq' : T = {u', v', w'} := eq_triple_of_mem hcard hu' hv' hw' h12' h13' h23'
  have hv_mem : v ∈ ({u', v', w'} : Finset (Fin n)) := hTeq' ▸ hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
  rcases hv_mem with rfl | rfl | rfl
  · refine ⟨v', w', h12'.symm, h13'.symm, h23', hTeq', rfl⟩
  · refine ⟨u', w', h12', h23'.symm, h13', hTeq'.trans (Finset.insert_comm u' v {w'}), ?_⟩
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp),
           fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp)⟩
  · refine ⟨u', v', h13', h23', h12',
      hTeq'.trans ((triple_swap23 u' v' v).trans (Finset.insert_comm u' v {v'})), ?_⟩
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp),
           fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp)⟩

private lemma triOfPalette_mem_pair {n m t : ℕ} {c : BalancedColoring n m t} {P : Finset (Fin m)}
    {T : Finset (Fin n)} {u v : Fin n} (hT : T ∈ triOfPalette c P) (hu : u ∈ T) (hv : v ∈ T)
    (huv : u ≠ v) :
    ∃ w : Fin n, w ≠ u ∧ w ≠ v ∧ T = {u, v, w} ∧
      ({c.color u v, c.color u w, c.color v w} : Finset (Fin m)) = P := by
  rcases triOfPalette_mem_at hT hu with ⟨x, y, hxu, hyu, hxy, hTu, hPu⟩
  have hv_mem : v ∈ ({u, x, y} : Finset (Fin n)) := hTu ▸ hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
  rcases hv_mem with rfl | rfl | rfl
  · exact (huv rfl).elim
  · exact ⟨y, hyu, hxy.symm, hTu, hPu⟩
  · refine ⟨x, hxu, hxy, hTu.trans (triple_swap23 u x v), ?_⟩
    rw [← hPu]
    ext q; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp),
           fun h => by rcases h with rfl | rfl | rfl <;> first | simp | (rw [c.symm]; simp)⟩

private lemma card_orderedRainbowTriAvoid_le {n m t : ℕ} (c : BalancedColoring n m t)
    {a b : Fin m} (_hab : a ≠ b) :
    orderedRainbowTriAvoid c a b ≤
      6 * ∑ P ∈ ((Finset.univ.erase a).erase b).powersetCard 3, (triOfPalette c P).card := by
  let AvPals := ((Finset.univ.erase a).erase b).powersetCard 3
  let S := (orderedTriples n).filter (fun p =>
    c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
    c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
    c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2 ∧
    c.color p.1 p.2.1 ≠ a ∧ c.color p.1 p.2.2 ≠ a ∧ c.color p.2.1 p.2.2 ≠ a ∧
    c.color p.1 p.2.1 ≠ b ∧ c.color p.1 p.2.2 ≠ b ∧ c.color p.2.1 p.2.2 ≠ b)
  let ordOf : Finset (Fin n) → Finset (Fin n × Fin n × Fin n) := fun T =>
    T.biUnion (fun x => (T.erase x).biUnion (fun y =>
      ((T.erase x).erase y).image (fun z => (x, y, z))))
  have hord_le : ∀ T : Finset (Fin n), T.card = 3 → (ordOf T).card ≤ 6 := by
    intro T hT
    refine le_trans Finset.card_biUnion_le ?_
    have hx : ∀ x ∈ T, ((T.erase x).biUnion (fun y =>
        ((T.erase x).erase y).image (fun z => (x, y, z)))).card ≤ 2 := by
      intro x hx
      refine le_trans Finset.card_biUnion_le ?_
      have hy : ∀ y ∈ T.erase x, (((T.erase x).erase y).image (fun z => (x, y, z))).card ≤ 1 := by
        intro y hy
        refine le_trans Finset.card_image_le ?_
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hT]
      exact le_trans (Finset.sum_le_sum hy) (by
        rw [Finset.sum_const, Finset.card_erase_of_mem hx, hT, smul_eq_mul])
    exact le_trans (Finset.sum_le_sum hx) (by rw [Finset.sum_const, hT, smul_eq_mul])
  have hsub : S ⊆ AvPals.biUnion (fun P => (triOfPalette c P).biUnion ordOf) := by
    intro ⟨u, v, w⟩ hp
    rw [Finset.mem_filter] at hp
    have htr := (Finset.mem_filter.mp hp.1).2
    rcases hp.2 with ⟨c12, c13, c23, h1a, h2a, h3a, h1b, h2b, h3b⟩
    let P : Finset (Fin m) := {c.color u v, c.color u w, c.color v w}
    let T : Finset (Fin n) := {u, v, w}
    have hP_card : P.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [c12, c13]),
        Finset.card_insert_of_notMem (by simp [c23]), Finset.card_singleton]
    have hT_card : T.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [htr.1, htr.2.1]),
        Finset.card_insert_of_notMem (by simp [htr.2.2]), Finset.card_singleton]
    have hP_av : P ∈ AvPals := by
      refine Finset.mem_powersetCard.mpr ⟨fun q hq => ?_, hP_card⟩
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hq
      rw [Finset.mem_erase, Finset.mem_erase]
      rcases hq with rfl | rfl | rfl
      · exact ⟨h1b, h1a, Finset.mem_univ _⟩
      · exact ⟨h2b, h2a, Finset.mem_univ _⟩
      · exact ⟨h3b, h3a, Finset.mem_univ _⟩
    have hT_mem : T ∈ triOfPalette c P :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hT_card⟩,
        u, by simp [T], v, by simp [T], w, by simp [T], htr.1, htr.2.1, htr.2.2, rfl⟩
    have hord_mem : (u, v, w) ∈ ordOf T :=
      Finset.mem_biUnion.mpr ⟨u, by simp [T], Finset.mem_biUnion.mpr ⟨v,
        Finset.mem_erase.mpr ⟨htr.1.symm, by simp [T]⟩,
        Finset.mem_image.mpr ⟨w, Finset.mem_erase.mpr ⟨htr.2.2.symm,
          Finset.mem_erase.mpr ⟨htr.2.1.symm, by simp [T]⟩⟩, rfl⟩⟩⟩
    exact Finset.mem_biUnion.mpr ⟨P, hP_av, Finset.mem_biUnion.mpr ⟨T, hT_mem, hord_mem⟩⟩
  have hle := Finset.card_le_card hsub
  have hbi1 := le_trans hle Finset.card_biUnion_le
  have hbi2 : ∀ P ∈ AvPals, ((triOfPalette c P).biUnion ordOf).card ≤ 6 * (triOfPalette c P).card := by
    intro P _
    have hs : ((triOfPalette c P).biUnion ordOf).card ≤ ∑ T ∈ triOfPalette c P, (ordOf T).card :=
      Finset.card_biUnion_le
    have ht : ∀ T ∈ triOfPalette c P, (ordOf T).card ≤ 6 := fun T hT =>
      hord_le T (mem_triOfPalette_card3 hT)
    exact le_trans hs (le_trans (Finset.sum_le_sum ht) (by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]))
  have hsum := le_trans hbi1 (Finset.sum_le_sum hbi2)
  rw [← Finset.mul_sum] at hsum
  exact hsum

private lemma deg_triOfPalette_le {n m t : ℕ} (c : BalancedColoring n m t)
    {P : Finset (Fin m)} (hP : P.card = 3) (v : Fin n) :
    ((triOfPalette c P).filter (fun T => v ∈ T)).card ≤ 3 * t ^ 2 := by
  rcases Finset.card_eq_three.mp hP with ⟨c1, c2, c3, hc12, hc13, hc23, rfl⟩
  let B : Fin m → Fin m → Finset (Finset (Fin n)) := fun a b =>
    (c.colorNeighbors v a).biUnion (fun x => (c.colorNeighbors v b).image (fun y => {v, x, y}))
  have hB_le : ∀ a b, (B a b).card ≤ t ^ 2 := by
    intro a b
    refine le_trans Finset.card_biUnion_le ?_
    have hx : ∀ x ∈ c.colorNeighbors v a,
        ((c.colorNeighbors v b).image (fun y => ({v, x, y} : Finset (Fin n)))).card ≤ t := by
      intro x _
      exact le_trans Finset.card_image_le (by rw [c.card_colorNeighbors])
    exact le_trans (Finset.sum_le_sum hx) (by
      rw [Finset.sum_const, c.card_colorNeighbors, smul_eq_mul, ← sq])
  have hsub : (triOfPalette c {c1, c2, c3}).filter (fun T => v ∈ T) ⊆
      B c1 c2 ∪ (B c1 c3 ∪ B c2 c3) := by
    intro T hT
    rw [Finset.mem_filter] at hT
    rcases triOfPalette_mem_at hT.1 hT.2 with ⟨x, y, hxv, hyv, _, hTeq, hPeq⟩
    have hcardP : ({c.color v x, c.color v y, c.color x y} : Finset (Fin m)).card = 3 := by
      rw [hPeq, Finset.card_insert_of_notMem (by simp [hc12, hc13]),
        Finset.card_insert_of_notMem (by simp [hc23]), Finset.card_singleton]
    have hne_c : c.color v x ≠ c.color v y := by
      intro heq
      rw [heq, Finset.insert_idem] at hcardP
      have h2 : ({c.color v y, c.color x y} : Finset (Fin m)).card ≤ 2 :=
        le_trans (Finset.card_insert_le _ _) (by simp)
      omega
    have ha : c.color v x ∈ ({c1, c2, c3} : Finset (Fin m)) := hPeq ▸ (by simp)
    have hb : c.color v y ∈ ({c1, c2, c3} : Finset (Fin m)) := hPeq ▸ (by simp)
    have hmemB : ∀ a b : Fin m, c.color v x = a → c.color v y = b → T ∈ B a b := by
      intro a b hax hby
      exact Finset.mem_biUnion.mpr ⟨x, c.mem_colorNeighbors.mpr ⟨hxv, hax⟩,
        Finset.mem_image.mpr ⟨y, c.mem_colorNeighbors.mpr ⟨hyv, hby⟩, hTeq.symm⟩⟩
    have hmemB' : ∀ a b : Fin m, c.color v x = b → c.color v y = a → T ∈ B a b := by
      intro a b hbx hay
      exact Finset.mem_biUnion.mpr ⟨y, c.mem_colorNeighbors.mpr ⟨hyv, hay⟩,
        Finset.mem_image.mpr ⟨x, c.mem_colorNeighbors.mpr ⟨hxv, hbx⟩,
          (hTeq.trans (triple_swap23 v x y)).symm⟩⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hax | hax | hax <;> rcases hb with hby | hby | hby
    · exact (hne_c (hax.trans hby.symm)).elim
    · exact Finset.mem_union_left _ (hmemB c1 c2 hax hby)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hmemB c1 c3 hax hby))
    · exact Finset.mem_union_left _ (hmemB' c1 c2 hax hby)
    · exact (hne_c (hax.trans hby.symm)).elim
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hmemB c2 c3 hax hby))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (hmemB' c1 c3 hax hby))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (hmemB' c2 c3 hax hby))
    · exact (hne_c (hax.trans hby.symm)).elim
  have hle := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  have h12 := hB_le c1 c2
  have h13 := hB_le c1 c3
  have h23 := hB_le c2 c3
  omega

private lemma codeg_triOfPalette_le {n m t : ℕ} (c : BalancedColoring n m t)
    {P : Finset (Fin m)} (hP : P.card = 3) {u v : Fin n} (huv : u ≠ v) :
    ((triOfPalette c P).filter (fun T => u ∈ T ∧ v ∈ T)).card ≤ 2 * t := by
  by_cases hcuv : c.color u v ∈ P
  · let cols2 := P.erase (c.color u v)
    let B := (cols2.biUnion (fun a => c.colorNeighbors u a)).image
      (fun w => ({u, v, w} : Finset (Fin n)))
    have hB_le : B.card ≤ 2 * t := by
      refine le_trans Finset.card_image_le (le_trans Finset.card_biUnion_le ?_)
      have ha : ∀ a ∈ cols2, (c.colorNeighbors u a).card ≤ t := fun a _ => (c.card_colorNeighbors u a).le
      have hcols2 : cols2.card = 2 := by rw [Finset.card_erase_of_mem hcuv, hP]
      exact le_trans (Finset.sum_le_sum ha) (by
        rw [Finset.sum_const, hcols2, smul_eq_mul, Nat.mul_comm])
    have hsub : (triOfPalette c P).filter (fun T => u ∈ T ∧ v ∈ T) ⊆ B := by
      intro T hT
      rw [Finset.mem_filter] at hT
      rcases triOfPalette_mem_pair hT.1 hT.2.1 hT.2.2 huv with ⟨w, hwu, _, hTeq, hPeq⟩
      have hP3 : ({c.color u v, c.color u w, c.color v w} : Finset (Fin m)).card = 3 := hPeq ▸ hP
      have hne : c.color u v ≠ c.color u w := by
        intro heq
        rw [heq, Finset.insert_idem] at hP3
        have h2 : ({c.color u w, c.color v w} : Finset (Fin m)).card ≤ 2 :=
          le_trans (Finset.card_insert_le _ _) (by simp)
        omega
      have huwP : c.color u w ∈ cols2 :=
        Finset.mem_erase.mpr ⟨hne.symm, hPeq ▸ (by simp)⟩
      exact Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr ⟨c.color u w, huwP,
        c.mem_colorNeighbors.mpr ⟨hwu, rfl⟩⟩, hTeq.symm⟩
    exact (Finset.card_le_card hsub).trans hB_le
  · have h_empty : (triOfPalette c P).filter (fun T => u ∈ T ∧ v ∈ T) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rw [Finset.mem_filter] at hT
      rcases triOfPalette_mem_pair hT.1 hT.2.1 hT.2.2 huv with ⟨_, _, _, _, hPeq⟩
      exact hcuv (hPeq ▸ (by simp))
    rw [h_empty, Finset.card_empty]
    omega

private lemma filter_hit_set_le {n m t : ℕ} (c : BalancedColoring n m t)
    {P : Finset (Fin m)} (hP : P.card = 3) (v : Fin n) {S : Finset (Fin n)}
    (hvS : v ∉ S) (hS : S.card = 3) :
    ((triOfPalette c P).filter (fun X => v ∈ X ∧ (X ∩ S).Nonempty)).card ≤ 6 * t := by
  have hsub : (triOfPalette c P).filter (fun X => v ∈ X ∧ (X ∩ S).Nonempty) ⊆
      S.biUnion (fun y => (triOfPalette c P).filter (fun X => v ∈ X ∧ y ∈ X)) := by
    intro X hX
    rw [Finset.mem_filter] at hX
    rcases hX.2.2 with ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    exact Finset.mem_biUnion.mpr ⟨y, hy.2, Finset.mem_filter.mpr ⟨hX.1, hX.2.1, hy.1⟩⟩
  have hy_le : ∀ y ∈ S, ((triOfPalette c P).filter (fun X => v ∈ X ∧ y ∈ X)).card ≤ 2 * t := by
    intro y hy
    have hvy : v ≠ y := fun h => hvS (h ▸ hy)
    exact codeg_triOfPalette_le c hP hvy
  exact le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le
    (le_trans (Finset.sum_le_sum hy_le) (by rw [Finset.sum_const, hS, smul_eq_mul]; ring_nf; exact le_rfl)))

private lemma tau1_cross_bound {n m t : ℕ} (c : BalancedColoring n m t)
    (ht : 4 ≤ t) {P₁ P₂ : Finset (Fin m)} (hP₁ : P₁.card = 3) (hP₂ : P₂.card = 3)
    (hA : (triOfPalette c P₁).Nonempty) (_hB : (triOfPalette c P₂).Nonempty)
    (hcross : ∀ X ∈ triOfPalette c P₁, ∀ Y ∈ triOfPalette c P₂, (X ∩ Y).Nonempty)
    {v : Fin n} (hv : ∀ X ∈ triOfPalette c P₁, v ∈ X) :
    (triOfPalette c P₁).card + (triOfPalette c P₂).card ≤ 9 * t ^ 2 + 1 := by
  let A := triOfPalette c P₁
  let B := triOfPalette c P₂
  by_cases hBv : ∀ Y ∈ B, v ∈ Y
  · have hA_eq : A = A.filter (fun X => v ∈ X) :=
      (Finset.filter_true_of_mem hv).symm
    have hB_eq : B = B.filter (fun Y => v ∈ Y) :=
      (Finset.filter_true_of_mem hBv).symm
    have hA_le := hA_eq ▸ deg_triOfPalette_le c hP₁ v
    have hB_le := hB_eq ▸ deg_triOfPalette_le c hP₂ v
    dsimp [A, B] at hA_le hB_le
    omega
  · push Not at hBv
    rcases hBv with ⟨Y₀, hY₀, hvY₀⟩
    have hA_eq : A = A.filter (fun X => v ∈ X ∧ (X ∩ Y₀).Nonempty) :=
      (Finset.filter_true_of_mem fun X hX => ⟨hv X hX, hcross X hX Y₀ hY₀⟩).symm
    have hA_le : A.card ≤ 6 * t :=
      hA_eq ▸ filter_hit_set_le c hP₁ v hvY₀ (mem_triOfPalette_card3 hY₀)
    by_cases hA_le1 : A.card ≤ 1
    · rcases hA with ⟨X₀, hX₀⟩
      have hB_sub : B ⊆ X₀.biUnion (fun x => B.filter (fun Y => x ∈ Y)) := by
        intro Y hY
        rcases hcross X₀ hX₀ Y hY with ⟨x, hx⟩
        rw [Finset.mem_inter] at hx
        exact Finset.mem_biUnion.mpr ⟨x, hx.1, Finset.mem_filter.mpr ⟨hY, hx.2⟩⟩
      have hx_le : ∀ x ∈ X₀, (B.filter (fun Y => x ∈ Y)).card ≤ 3 * t ^ 2 := fun x _ =>
        deg_triOfPalette_le c hP₂ x
      have hB_le : B.card ≤ 9 * t ^ 2 := le_trans (Finset.card_le_card hB_sub)
        (le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_sum hx_le)
          (by rw [Finset.sum_const, mem_triOfPalette_card3 hX₀, smul_eq_mul]; ring_nf; exact le_rfl)))
      dsimp [A, B] at hA_le1 hB_le
      omega
    · have hA_gt1 : 1 < A.card := by omega
      rcases Finset.one_lt_card.mp hA_gt1 with ⟨X₁, hX₁, X₂, hX₂, hne12⟩
      have hv1 : v ∈ X₁ := hv X₁ hX₁
      have hv2 : v ∈ X₂ := hv X₂ hX₂
      have hv12 : v ∈ X₁ ∩ X₂ := Finset.mem_inter.mpr ⟨hv1, hv2⟩
      have hU_ge1 : 1 ≤ (X₁ ∩ X₂).card := Finset.card_pos.mpr ⟨v, hv12⟩
      have hU_le3 : (X₁ ∩ X₂).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (mem_triOfPalette_card3 hX₁).le
      have hU_ne3 : (X₁ ∩ X₂).card ≠ 3 := by
        intro h3
        have h1eq : X₁ ∩ X₂ = X₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [h3, mem_triOfPalette_card3 hX₁])
        have h2eq : X₁ ∩ X₂ = X₂ := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [h3, mem_triOfPalette_card3 hX₂])
        exact hne12 (h1eq.symm.trans h2eq)
      rcases (by omega : (X₁ ∩ X₂).card = 1 ∨ (X₁ ∩ X₂).card = 2) with hU1 | hU2
      · have hU_eq : X₁ ∩ X₂ = {v} := (Finset.card_eq_one.mp hU1).elim fun q hq => by
          have hqv : v = q := Finset.mem_singleton.mp (hq ▸ hv12)
          exact hqv ▸ hq
        have hdisj : Disjoint (X₁.erase v) (X₂.erase v) := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          rw [Finset.mem_erase] at hq1 hq2
          have hqU : q ∈ X₁ ∩ X₂ := Finset.mem_inter.mpr ⟨hq1.2, hq2.2⟩
          rw [hU_eq, Finset.mem_singleton] at hqU
          exact hq1.1 hqU
        let B0 := B.filter (fun Y => v ∈ Y)
        let B1 := B.filter (fun Y => v ∉ Y)
        have hB_split : B.card = B0.card + B1.card :=
          (Finset.card_filter_add_card_filter_not (s := B) (fun Y => v ∈ Y)).symm
        have hB0_le : B0.card ≤ 3 * t ^ 2 := deg_triOfPalette_le c hP₂ v
        have hB1_sub : B1 ⊆ (X₁.erase v).biUnion (fun y₁ =>
            (X₂.erase v).biUnion (fun y₂ => B.filter (fun Y => y₁ ∈ Y ∧ y₂ ∈ Y))) := by
          intro Y hY
          rw [Finset.mem_filter] at hY
          rcases hcross X₁ hX₁ Y hY.1 with ⟨y₁, hy₁⟩
          rcases hcross X₂ hX₂ Y hY.1 with ⟨y₂, hy₂⟩
          rw [Finset.mem_inter] at hy₁ hy₂
          have hy1v : y₁ ≠ v := fun h => hY.2 (h ▸ hy₁.2)
          have hy2v : y₂ ≠ v := fun h => hY.2 (h ▸ hy₂.2)
          exact Finset.mem_biUnion.mpr ⟨y₁, Finset.mem_erase.mpr ⟨hy1v, hy₁.1⟩,
            Finset.mem_biUnion.mpr ⟨y₂, Finset.mem_erase.mpr ⟨hy2v, hy₂.1⟩,
              Finset.mem_filter.mpr ⟨hY.1, hy₁.2, hy₂.2⟩⟩⟩
        have hB1_le : B1.card ≤ 8 * t := by
          have hc1 := (Finset.card_le_card hB1_sub).trans Finset.card_biUnion_le
          have hy1_le : ∀ y₁ ∈ X₁.erase v, ((X₂.erase v).biUnion
              (fun y₂ => B.filter (fun Y => y₁ ∈ Y ∧ y₂ ∈ Y))).card ≤ 4 * t := by
            intro y₁ hy₁
            refine le_trans Finset.card_biUnion_le ?_
            have hy2_le : ∀ y₂ ∈ X₂.erase v, (B.filter (fun Y => y₁ ∈ Y ∧ y₂ ∈ Y)).card ≤ 2 * t :=
              fun y₂ hy₂ => codeg_triOfPalette_le c hP₂ (fun h => Finset.disjoint_left.mp hdisj hy₁ (h ▸ hy₂))
            have hc2 : (X₂.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv2, mem_triOfPalette_card3 hX₂]
            exact le_trans (Finset.sum_le_sum hy2_le) (by rw [Finset.sum_const, hc2, smul_eq_mul]; omega)
          have hc1' : (X₁.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv1, mem_triOfPalette_card3 hX₁]
          exact le_trans hc1 (le_trans (Finset.sum_le_sum hy1_le) (by rw [Finset.sum_const, hc1', smul_eq_mul]; omega))
        nlinarith
      · rcases second_of_pair hU2 hv12 with ⟨w, hwv, hU_eq⟩
        have hwU : w ∈ X₁ ∩ X₂ := by
          rw [hU_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
        have hw1 : w ∈ X₁ := (Finset.mem_inter.mp hwU).1
        have hw2 : w ∈ X₂ := (Finset.mem_inter.mp hwU).2
        rcases third_of_triple (mem_triOfPalette_card3 hX₁) hv1 hw1 hwv.symm with ⟨z₁, hz1v, hz1w, hX₁_eq⟩
        rcases third_of_triple (mem_triOfPalette_card3 hX₂) hv2 hw2 hwv.symm with ⟨z₂, hz2v, hz2w, hX₂_eq⟩
        have hz12 : z₁ ≠ z₂ := fun h => hne12 (hX₁_eq.trans (h ▸ hX₂_eq.symm))
        let Bv := B.filter (fun Y => v ∈ Y)
        let Bw := B.filter (fun Y => w ∈ Y)
        let Bz := B.filter (fun Y => z₁ ∈ Y ∧ z₂ ∈ Y)
        have hB_cov : B ⊆ Bv ∪ (Bw ∪ Bz) := by
          intro Y hY
          by_cases hYv : v ∈ Y
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hY, hYv⟩)
          · by_cases hYw : w ∈ Y
            · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hY, hYw⟩))
            · have hz1Y : z₁ ∈ Y := by
                rcases hcross X₁ hX₁ Y hY with ⟨q, hq⟩
                rw [Finset.mem_inter, hX₁_eq] at hq
                rcases Finset.mem_insert.mp hq.1 with rfl | hq'
                · exact (hYv hq.2).elim
                · rcases Finset.mem_insert.mp hq' with rfl | hq''
                  · exact (hYw hq.2).elim
                  · rw [Finset.mem_singleton.mp hq''] at hq; exact hq.2
              have hz2Y : z₂ ∈ Y := by
                rcases hcross X₂ hX₂ Y hY with ⟨q, hq⟩
                rw [Finset.mem_inter, hX₂_eq] at hq
                rcases Finset.mem_insert.mp hq.1 with rfl | hq'
                · exact (hYv hq.2).elim
                · rcases Finset.mem_insert.mp hq' with rfl | hq''
                  · exact (hYw hq.2).elim
                  · rw [Finset.mem_singleton.mp hq''] at hq; exact hq.2
              exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hY, hz1Y, hz2Y⟩))
        have hB_le : B.card ≤ Bv.card + Bw.card + Bz.card := by
          have h0 := Finset.card_le_card hB_cov
          have h1 := Finset.card_union_le Bv (Bw ∪ Bz)
          have h2 := Finset.card_union_le Bw Bz
          omega
        have hBv_le : Bv.card ≤ 3 * t ^ 2 := deg_triOfPalette_le c hP₂ v
        have hBw_le : Bw.card ≤ 3 * t ^ 2 := deg_triOfPalette_le c hP₂ w
        have hBz_le : Bz.card ≤ 2 * t := codeg_triOfPalette_le c hP₂ hz12
        nlinarith

private lemma no_tau1_half_bound {n m t : ℕ} (c : BalancedColoring n m t)
    {P₁ P₂ : Finset (Fin m)} (hP₁ : P₁.card = 3)
    (hB : (triOfPalette c P₂).Nonempty)
    (hcross : ∀ X ∈ triOfPalette c P₁, ∀ Y ∈ triOfPalette c P₂, (X ∩ Y).Nonempty)
    (hnoB : ¬ ∃ v : Fin n, ∀ Y ∈ triOfPalette c P₂, v ∈ Y) :
    (triOfPalette c P₁).card ≤ 18 * t := by
  let A := triOfPalette c P₁
  let B := triOfPalette c P₂
  rcases hB with ⟨Y₀, hY₀⟩
  have hA_sub : A ⊆ Y₀.biUnion (fun y => A.filter (fun X => y ∈ X)) := by
    intro X hX
    rcases hcross X hX Y₀ hY₀ with ⟨y, hy⟩
    rw [Finset.mem_inter] at hy
    exact Finset.mem_biUnion.mpr ⟨y, hy.2, Finset.mem_filter.mpr ⟨hX, hy.1⟩⟩
  have hy_le : ∀ y ∈ Y₀, (A.filter (fun X => y ∈ X)).card ≤ 6 * t := by
    intro y _
    have hex : ∃ Yy ∈ B, y ∉ Yy := by
      by_contra hall
      push Not at hall
      exact hnoB ⟨y, hall⟩
    rcases hex with ⟨Yy, hYy, hyYy⟩
    have hsub : A.filter (fun X => y ∈ X) ⊆ A.filter (fun X => y ∈ X ∧ (X ∩ Yy).Nonempty) := by
      intro X hX
      rw [Finset.mem_filter] at hX ⊢
      exact ⟨hX.1, hX.2, hcross X hX.1 Yy hYy⟩
    exact (Finset.card_le_card hsub).trans (filter_hit_set_le c hP₁ y hyYy (mem_triOfPalette_card3 hYy))
  exact le_trans (Finset.card_le_card hA_sub) (le_trans Finset.card_biUnion_le
    (le_trans (Finset.sum_le_sum hy_le) (by
      rw [Finset.sum_const, mem_triOfPalette_card3 hY₀, smul_eq_mul]; omega)))

private lemma cross_intersecting_palettes_le {n m t : ℕ} (c : BalancedColoring n m t)
    (ht : 4 ≤ t) {P₁ P₂ : Finset (Fin m)} (hP₁ : P₁.card = 3) (hP₂ : P₂.card = 3)
    (hA : (triOfPalette c P₁).Nonempty) (hB : (triOfPalette c P₂).Nonempty)
    (hcross : ∀ X ∈ triOfPalette c P₁, ∀ Y ∈ triOfPalette c P₂, (X ∩ Y).Nonempty) :
    (triOfPalette c P₁).card + (triOfPalette c P₂).card ≤ 9 * t ^ 2 + 1 := by
  by_cases htauA : ∃ v : Fin n, ∀ X ∈ triOfPalette c P₁, v ∈ X
  · rcases htauA with ⟨v, hv⟩
    exact tau1_cross_bound c ht hP₁ hP₂ hA hB hcross hv
  · by_cases htauB : ∃ v : Fin n, ∀ Y ∈ triOfPalette c P₂, v ∈ Y
    · rcases htauB with ⟨v, hv⟩
      have hcross' : ∀ Y ∈ triOfPalette c P₂, ∀ X ∈ triOfPalette c P₁, (Y ∩ X).Nonempty :=
        fun Y hY X hX => by rcases hcross X hX Y hY with ⟨q, hq⟩; rw [Finset.mem_inter] at hq; exact ⟨q, Finset.mem_inter.mpr ⟨hq.2, hq.1⟩⟩
      have hsym := tau1_cross_bound c ht hP₂ hP₁ hB hA hcross' hv
      omega
    · have hA18 := no_tau1_half_bound c hP₁ hB hcross htauB
      have hcross' : ∀ Y ∈ triOfPalette c P₂, ∀ X ∈ triOfPalette c P₁, (Y ∩ X).Nonempty :=
        fun Y hY X hX => by rcases hcross X hX Y hY with ⟨q, hq⟩; rw [Finset.mem_inter] at hq; exact ⟨q, Finset.mem_inter.mpr ⟨hq.2, hq.1⟩⟩
      have hB18 := no_tau1_half_bound c hP₂ hA hcross' htauA
      nlinarith

/-- Sharpened threshold $t_0(2K_3, m)$ for $m \ge 8$:
`t0_2K3 8 = 28` (all admissible $t \ge 28 \iff n \ge 225$), `9 -> 9`, `10 -> 7` (admissible $8$),
`11..14 -> 6`, `>=15 -> 5`. -/
def t0_2K3 (m : ℕ) : ℕ :=
  if m = 8 then 28
  else if m = 9 then 9
  else if m = 10 then 7
  else if m ≤ 14 then 6
  else 5

private lemma two_mul_choose_two (k : ℕ) : 2 * Nat.choose k 2 = k * (k - 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      cases k with
      | zero => rfl
      | succ k => simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ih ⊢; linarith

private lemma six_mul_choose_three (k : ℕ) : 6 * Nat.choose k 3 = k * (k - 1) * (k - 2) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [Nat.choose_succ_succ]
      have h2 := two_mul_choose_two k
      rcases k with _ | _ | k
      · rfl
      · rfl
      · simp only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] at ih h2 ⊢; linarith

private lemma cubic_pos_of_coeffs (a b d e t₀ u : ℤ)
    (ha : 0 < a) (h3 : 0 ≤ 3 * a * t₀ + b)
    (h2 : 0 ≤ 3 * a * t₀ ^ 2 + 2 * b * t₀ + d)
    (h0 : 0 < a * t₀ ^ 3 + b * t₀ ^ 2 + d * t₀ + e)
    (hu : t₀ ≤ u) :
    0 < a * u ^ 3 + b * u ^ 2 + d * u + e := by
  let s := u - t₀
  have hs : 0 ≤ s := by linarith
  have hexp : a * u ^ 3 + b * u ^ 2 + d * u + e =
      a * s ^ 3 + (3 * a * t₀ + b) * s ^ 2 + (3 * a * t₀ ^ 2 + 2 * b * t₀ + d) * s +
        (a * t₀ ^ 3 + b * t₀ ^ 2 + d * t₀ + e) := by
    dsimp [s]; ring
  rw [hexp]
  positivity

/-- **Sharpened $2K_3$ Theorem ($m \ge 8$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $m \ge 8$ and $t \ge \mathrm{t0\_2K3}(m)$
contains a rainbow $2K_3$! -/
theorem hasRainbow_2K3_ge8 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 8 ≤ m) (ht : t0_2K3 m ≤ t) :
    HasRainbow c graph2K3 := by
  have ht4 : 4 ≤ t := by
    unfold t0_2K3 at ht
    split_ifs at ht <;> omega
  by_contra hno
  have hcross_disj : ∀ P₁ P₂ : Finset (Fin m), P₁.card = 3 → P₂.card = 3 → Disjoint P₁ P₂ →
      ∀ X ∈ triOfPalette c P₁, ∀ Y ∈ triOfPalette c P₂, (X ∩ Y).Nonempty := by
    intro P₁ P₂ hcP₁ hcP₂ hdisj X hX Y hY
    by_contra hXY
    rw [Finset.not_nonempty_iff_eq_empty] at hXY
    have hdisjV : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr hXY
    rcases (Finset.mem_filter.mp hX).2 with ⟨u0, hu0, u1, hu1, u2, hu2, h01, h02, h12, hP₁⟩
    rcases (Finset.mem_filter.mp hY).2 with ⟨v0, hv0, v1, hv1, v2, hv2, k01, k02, k12, hP₂⟩
    have hndV : List.Nodup [u0, u1, u2, v0, v1, v2] := by
      have hneV : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy h =>
        Finset.disjoint_left.mp hdisjV hx (h ▸ hy)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨h01, h02, hneV _ hu0 _ hv0, hneV _ hu0 _ hv1, hneV _ hu0 _ hv2⟩,
        ⟨h12, hneV _ hu1 _ hv0, hneV _ hu1 _ hv1, hneV _ hu1 _ hv2⟩,
        ⟨hneV _ hu2 _ hv0, hneV _ hu2 _ hv1, hneV _ hu2 _ hv2⟩, ⟨k01, k02⟩, k12⟩
    have hc1 : ({c.color u0 u1, c.color u0 u2, c.color u1 u2} : Finset (Fin m)).card = 3 :=
      hP₁.symm ▸ hcP₁
    have hc2 : ({c.color v0 v1, c.color v0 v2, c.color v1 v2} : Finset (Fin m)).card = 3 :=
      hP₂.symm ▸ hcP₂
    have hneq_tr : ∀ {a b d : Fin m}, ({a, b, d} : Finset (Fin m)).card = 3 →
        a ≠ b ∧ a ≠ d ∧ b ≠ d := by
      intro a b d hcard
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have hsub : ({a, b, d} : Finset (Fin m)) ⊆ {b, d} := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> [exact Or.inl h; exact Or.inl rfl; exact Or.inr rfl]
        have := hcard.symm.trans_le ((Finset.card_le_card hsub).trans (Finset.card_insert_le b {d}))
        simp at this
      · have hsub : ({a, b, d} : Finset (Fin m)) ⊆ {b, d} := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> [exact Or.inr h; exact Or.inl rfl; exact Or.inr rfl]
        have := hcard.symm.trans_le ((Finset.card_le_card hsub).trans (Finset.card_insert_le b {d}))
        simp at this
      · have hsub : ({a, b, d} : Finset (Fin m)) ⊆ {a, d} := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq ⊢
          rcases hq with rfl | rfl | rfl <;> [exact Or.inl rfl; exact Or.inr h; exact Or.inr rfl]
        have := hcard.symm.trans_le ((Finset.card_le_card hsub).trans (Finset.card_insert_le a {d}))
        simp at this
    rcases hneq_tr hc1 with ⟨cu01, cu02, cu12⟩
    rcases hneq_tr hc2 with ⟨cv01, cv02, cv12⟩
    have hneC : ∀ c₁ ∈ ({c.color u0 u1, c.color u0 u2, c.color u1 u2} : Finset (Fin m)),
        ∀ c₂ ∈ ({c.color v0 v1, c.color v0 v2, c.color v1 v2} : Finset (Fin m)), c₁ ≠ c₂ := by
      intro c₁ h₁ c₂ h₂ heq
      rw [hP₁] at h₁; rw [hP₂] at h₂
      exact Finset.disjoint_left.mp hdisj h₁ (heq ▸ h₂)
    have hndC : List.Nodup [c.color u0 u1, c.color u0 u2, c.color u1 u2,
        c.color v0 v1, c.color v0 v2, c.color v1 v2] := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      refine ⟨⟨cu01, cu02, hneC _ (by simp) _ (by simp), hneC _ (by simp) _ (by simp),
          hneC _ (by simp) _ (by simp)⟩,
        ⟨cu12, hneC _ (by simp) _ (by simp), hneC _ (by simp) _ (by simp),
          hneC _ (by simp) _ (by simp)⟩,
        ⟨hneC _ (by simp) _ (by simp), hneC _ (by simp) _ (by simp),
          hneC _ (by simp) _ (by simp)⟩, ⟨cv01, cv02⟩, cv12⟩
    exact hno (hasRainbow_2K3_of_witness c u0 u1 u2 v0 v1 v2 hndV hndC)
  let Fbig := (Finset.univ.powersetCard 3).filter (fun P : Finset (Fin m) =>
    9 * t ^ 2 + 1 < 2 * (triOfPalette c P).card)
  have hF3 : ∀ P ∈ Fbig, P.card = 3 := fun P hP =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
  have hFint : ∀ P₁ ∈ Fbig, ∀ P₂ ∈ Fbig, (P₁ ∩ P₂).Nonempty := by
    intro P₁ hP₁ P₂ hP₂
    by_contra hdisj
    rw [Finset.not_nonempty_iff_eq_empty] at hdisj
    have hdisj' : Disjoint P₁ P₂ := Finset.disjoint_iff_inter_eq_empty.mpr hdisj
    have hc1 := hF3 P₁ hP₁
    have hc2 := hF3 P₂ hP₂
    have hb1 : 9 * t ^ 2 + 1 < 2 * (triOfPalette c P₁).card := (Finset.mem_filter.mp hP₁).2
    have hb2 : 9 * t ^ 2 + 1 < 2 * (triOfPalette c P₂).card := (Finset.mem_filter.mp hP₂).2
    have hne1 : (triOfPalette c P₁).Nonempty := Finset.card_pos.mp (by omega)
    have hne2 : (triOfPalette c P₂).Nonempty := Finset.card_pos.mp (by omega)
    have hsum := cross_intersecting_palettes_le c ht4 hc1 hc2 hne1 hne2
      (hcross_disj P₁ P₂ hc1 hc2 hdisj')
    omega
  have hbound_pair : ∃ b c₀ : Fin m, b ≠ c₀ ∧
      orderedRainbowTriAvoid c b c₀ ≤ 3 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1) := by
    by_cases hhit : ∃ b c₀ : Fin m, b ≠ c₀ ∧ ∀ P ∈ Fbig, b ∈ P ∨ c₀ ∈ P
    · rcases hhit with ⟨b, c₀, hbc, hhit⟩
      refine ⟨b, c₀, hbc, ?_⟩
      let Av := ((Finset.univ.erase b).erase c₀).powersetCard 3
      have hAv_card : Av.card = Nat.choose (m - 2) 3 := by
        dsimp [Av]
        rw [Finset.card_powersetCard,
          Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
          Nat.sub_sub]
      have hterm : ∀ P ∈ Av, 2 * (triOfPalette c P).card ≤ 9 * t ^ 2 + 1 := by
        intro P hP
        by_contra hgt
        have hPF : P ∈ Fbig := Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hP).2⟩, by omega⟩
        rcases hhit P hPF with hbP | hcP
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp
            ((Finset.mem_powersetCard.mp hP).1 hbP)).2).1 rfl
        · exact (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hP).1 hcP)).1 rfl
      have hsum := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum, Finset.sum_const, hAv_card, smul_eq_mul] at hsum
      have hca := card_orderedRainbowTriAvoid_le c hbc
      dsimp [Av] at hsum
      calc orderedRainbowTriAvoid c b c₀
          ≤ 6 * ∑ P ∈ ((Finset.univ.erase b).erase c₀).powersetCard 3, (triOfPalette c P).card := hca
        _ = 3 * (2 * ∑ P ∈ ((Finset.univ.erase b).erase c₀).powersetCard 3, (triOfPalette c P).card) := by ring
        _ ≤ 3 * (Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1)) := Nat.mul_le_mul_left 3 hsum
        _ = 3 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1) := by ring
    · have htau3 : ∀ b c₀ : Fin m, ∃ P ∈ Fbig, b ∉ P ∧ c₀ ∉ P := by
        intro b c₀
        by_cases hbc : b = c₀
        · subst hbc
          have hne_ex : ∃ c₀' : Fin m, b ≠ c₀' := by
            rcases Finset.one_lt_card.mp (by rw [Finset.card_univ, Fintype.card_fin]; omega :
                1 < (Finset.univ : Finset (Fin m)).card) with ⟨u₁, _, u₂, _, hu12⟩
            by_cases hb1 : b = u₁
            · exact ⟨u₂, hb1 ▸ hu12⟩
            · exact ⟨u₁, hb1⟩
          rcases hne_ex with ⟨c₀', hbc'⟩
          have hn := not_exists.mp hhit b
          have hn' := not_exists.mp hn c₀'
          push Not at hn'
          rcases hn' hbc' with ⟨P, hP, hbP, _⟩
          exact ⟨P, hP, hbP, hbP⟩
        · have hn := not_exists.mp hhit b
          have hn' := not_exists.mp hn c₀
          push Not at hn'
          exact hn' hbc
      have hU7 := erdos_lovasz_tau3_card_le_7 Fbig hF3 hFint htau3
      have hex_a : ∃ a : Fin m, a ∉ Fbig.biUnion id := by
        by_contra hall
        push Not at hall
        have hle : (Finset.univ : Finset (Fin m)).card ≤ (Fbig.biUnion id).card :=
          Finset.card_le_card (fun a _ => hall a)
        rw [Finset.card_univ, Fintype.card_fin] at hle
        omega
      rcases hex_a with ⟨a, haU⟩
      rcases exists_rainbow_triangle_of_color c hn (by omega) (by omega) a with
        ⟨u, v, w, huv, huw, hvw, hcuv, hcuw, hcvw, hcw_ne⟩
      let b := c.color u w
      let c₀ := c.color v w
      have hbc : b ≠ c₀ := hcw_ne
      have hab : a ≠ b := fun h => hcuw (h ▸ rfl)
      have hac : a ≠ c₀ := fun h => hcvw (h ▸ rfl)
      let Q : Finset (Fin m) := {a, b, c₀}
      have hQ3 : Q.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
          Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]
      have hQT : ({u, v, w} : Finset (Fin n)) ∈ triOfPalette c Q := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          u, by simp, v, by simp, w, by simp, huv, huw, hvw, by simp [Q, hcuv, b, c₀]⟩
        rw [Finset.card_insert_of_notMem (by simp [huv, huw]),
          Finset.card_insert_of_notMem (by simp [hvw]), Finset.card_singleton]
      have hQne : (triOfPalette c Q).Nonempty := ⟨{u, v, w}, hQT⟩
      let S_bc := (Finset.univ.erase b).erase c₀
      let Av := S_bc.powersetCard 3
      have hS_card : S_bc.card = m - 2 := by
        dsimp [S_bc]
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hbc.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      have hAv_card : Av.card = Nat.choose (m - 2) 3 := by
        dsimp [Av]; rw [Finset.card_powersetCard, hS_card]
      have hle_single : ∀ P ∈ Av, (triOfPalette c P).card ≤ 9 * t ^ 2 + 1 := by
        intro P hP
        by_cases haP : a ∈ P
        · have hnot : P ∉ Fbig := fun h => haU (Finset.mem_biUnion.mpr ⟨P, h, haP⟩)
          have hP3 : P.card = 3 := (Finset.mem_powersetCard.mp hP).2
          have hle2 : 2 * (triOfPalette c P).card ≤ 9 * t ^ 2 + 1 := by
            by_contra hgt
            exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, hP3⟩, by omega⟩)
          omega
        · by_cases hPne : (triOfPalette c P).Nonempty
          · have hPQ_disj : Disjoint P Q := by
              rw [Finset.disjoint_left]
              intro x hxP hxQ
              simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hxQ
              have hxS := (Finset.mem_powersetCard.mp hP).1 hxP
              rcases hxQ with rfl | rfl | rfl
              · exact haP hxP
              · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxS).2).1 rfl
              · exact (Finset.mem_erase.mp hxS).1 rfl
            have hP3 : P.card = 3 := (Finset.mem_powersetCard.mp hP).2
            have hsum := cross_intersecting_palettes_le c ht4 hP3 hQ3 hPne hQne
              (hcross_disj P Q hP3 hQ3 hPQ_disj)
            omega
          · rw [Finset.not_nonempty_iff_eq_empty] at hPne
            rw [hPne, Finset.card_empty]; omega
      let Pairs := (Av ×ˢ Av).filter (fun p => Disjoint p.1 p.2)
      have hpair_le : ∀ p ∈ Pairs, (triOfPalette c p.1).card + (triOfPalette c p.2).card ≤ 9 * t ^ 2 + 1 := by
        intro ⟨P₁, P₂⟩ hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        rcases hp with ⟨⟨hP₁, hP₂⟩, hdisj⟩
        by_cases h1 : (triOfPalette c P₁).Nonempty
        · by_cases h2 : (triOfPalette c P₂).Nonempty
          · exact cross_intersecting_palettes_le c ht4
              (Finset.mem_powersetCard.mp hP₁).2 (Finset.mem_powersetCard.mp hP₂).2 h1 h2
              (hcross_disj P₁ P₂ (Finset.mem_powersetCard.mp hP₁).2
                (Finset.mem_powersetCard.mp hP₂).2 hdisj)
          · rw [Finset.not_nonempty_iff_eq_empty] at h2
            rw [h2, Finset.card_empty, Nat.add_zero]
            exact hle_single P₁ hP₁
        · rw [Finset.not_nonempty_iff_eq_empty] at h1
          rw [h1, Finset.card_empty, Nat.zero_add]
          exact hle_single P₂ hP₂
      let D := Nat.choose (m - 5) 3
      have hD_pos : 0 < D := Nat.choose_pos (by omega)
      have hdegP : ∀ P₁ ∈ Av, (Av.filter (Disjoint P₁)).card = D := by
        intro P₁ hP₁
        have heq : Av.filter (Disjoint P₁) = (S_bc \ P₁).powersetCard 3 := by
          ext P₂
          simp only [Av, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_sdiff]
          exact ⟨fun ⟨⟨h1, h2⟩, hd⟩ => ⟨⟨h1, hd.symm⟩, h2⟩,
            fun ⟨⟨h1, hd⟩, h2⟩ => ⟨⟨h1, h2⟩, hd.symm⟩⟩
        have hdiff_card : (S_bc \ P₁).card = m - 5 := by
          have hsub := (Finset.mem_powersetCard.mp hP₁).1
          have hP₁3 : P₁.card = 3 := (Finset.mem_powersetCard.mp hP₁).2
          have hu : (S_bc \ P₁).card + P₁.card = S_bc.card := by
            rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
              Finset.sdiff_union_of_subset hsub]
          omega
        rw [heq, Finset.card_powersetCard, hdiff_card]
      have hpart : Pairs = Av.biUnion (fun P₁ => (Av.filter (Disjoint P₁)).image (fun P₂ => (P₁, P₂))) := by
        ext ⟨P₁, P₂⟩
        simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨h1, h2⟩, hd⟩
          exact ⟨P₁, h1, P₂, ⟨h2, hd⟩, rfl, rfl⟩
        · rintro ⟨Q₁, h1, Q₂, ⟨h2, hd⟩, rfl, rfl⟩
          exact ⟨⟨h1, h2⟩, hd⟩
      have hdisj_part : Set.PairwiseDisjoint (Av : Set (Finset (Fin m)))
          (fun P₁ => (Av.filter (Disjoint P₁)).image (fun P₂ => (P₁, P₂))) := by
        intro P₁ _ P₂ _ hne
        dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
      have hPairs_card : Pairs.card = D * Av.card := by
        rw [hpart, Finset.card_biUnion hdisj_part]
        have hx : ∀ P₁ ∈ Av, ((Av.filter (Disjoint P₁)).image (fun P₂ => (P₁, P₂))).card = D := by
          intro P₁ hP₁
          rw [Finset.card_image_of_injective _ (fun x y h => (Prod.mk.inj h).2), hdegP P₁ hP₁]
        rw [Finset.sum_congr rfl hx, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      have hsum1 : ∑ p ∈ Pairs, (triOfPalette c p.1).card =
          D * ∑ P₁ ∈ Av, (triOfPalette c P₁).card := by
        rw [hpart, Finset.sum_biUnion hdisj_part]
        have hx : ∀ P₁ ∈ Av, ∑ p ∈ (Av.filter (Disjoint P₁)).image (fun P₂ => (P₁, P₂)),
            (triOfPalette c p.1).card = D * (triOfPalette c P₁).card := by
          intro P₁ hP₁
          rw [Finset.sum_image (fun x _ y _ h => (Prod.mk.inj h).2)]
          change ∑ _x ∈ Av.filter (Disjoint P₁), (triOfPalette c P₁).card = D * (triOfPalette c P₁).card
          rw [Finset.sum_const, hdegP P₁ hP₁, smul_eq_mul]
        rw [Finset.sum_congr rfl hx, ← Finset.mul_sum]
      have hsum2 : ∑ p ∈ Pairs, (triOfPalette c p.2).card = ∑ p ∈ Pairs, (triOfPalette c p.1).card := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro ⟨P₁, P₂⟩ hp
          simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
        · intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
          rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; rfl
        · intro ⟨P₂, P₁⟩ hp
          simp only [Pairs, Finset.mem_filter, Finset.mem_product] at hp
          exact ⟨(P₁, P₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩
      have hsum_tot := Finset.sum_le_sum hpair_le
      rw [Finset.sum_add_distrib, hsum2, hsum1, Finset.sum_const, hPairs_card, smul_eq_mul] at hsum_tot
      have hmul : D * (2 * ∑ P₁ ∈ Av, (triOfPalette c P₁).card) ≤
          D * (Av.card * (9 * t ^ 2 + 1)) := by
        calc D * (2 * ∑ P₁ ∈ Av, (triOfPalette c P₁).card)
            = D * ∑ P₁ ∈ Av, (triOfPalette c P₁).card + D * ∑ P₁ ∈ Av, (triOfPalette c P₁).card := by ring
          _ ≤ D * Av.card * (9 * t ^ 2 + 1) := hsum_tot
          _ = D * (Av.card * (9 * t ^ 2 + 1)) := by ring
      have hcancel := Nat.le_of_mul_le_mul_left hmul hD_pos
      rw [hAv_card] at hcancel
      dsimp [Av, S_bc] at hcancel
      have hca := card_orderedRainbowTriAvoid_le c hbc
      refine ⟨b, c₀, hbc, ?_⟩
      calc orderedRainbowTriAvoid c b c₀
          ≤ 6 * ∑ P ∈ ((Finset.univ.erase b).erase c₀).powersetCard 3, (triOfPalette c P).card := hca
        _ = 3 * (2 * ∑ P ∈ ((Finset.univ.erase b).erase c₀).powersetCard 3, (triOfPalette c P).card) := by ring
        _ ≤ 3 * (Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1)) := Nat.mul_le_mul_left 3 hcancel
        _ = 3 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1) := by ring
  rcases hbound_pair with ⟨b, c₀, hbc, hub⟩
  have hlb := orderedRainbowTri_avoid_two_ge c hn hm (by omega) hbc
  have hcomb : 2 * ((m * t + 1) * (((m - 8) * (m - 1) + 2) * t ^ 2 + (2 * m - 4) * t)) ≤
      6 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1) := by
    calc 2 * ((m * t + 1) * (((m - 8) * (m - 1) + 2) * t ^ 2 + (2 * m - 4) * t))
        ≤ 2 * orderedRainbowTriAvoid c b c₀ := Nat.mul_le_mul_left 2 hlb
      _ ≤ 2 * (3 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1)) := Nat.mul_le_mul_left 2 hub
      _ = 6 * Nat.choose (m - 2) 3 * (9 * t ^ 2 + 1) := by ring
  rw [six_mul_choose_three (m - 2)] at hcomb
  have hm_eq2 : m - 2 - 1 = m - 3 := by omega
  have hm_eq3 : m - 2 - 2 = m - 4 := by omega
  rw [hm_eq2, hm_eq3] at hcomb
  have hm_z : 2 * (((m : ℤ) * (t : ℤ) + 1) *
      ((((m : ℤ) - 8) * ((m : ℤ) - 1) + 2) * (t : ℤ) ^ 2 + (2 * (m : ℤ) - 4) * (t : ℤ))) ≤
      ((m : ℤ) - 2) * ((m : ℤ) - 3) * ((m : ℤ) - 4) * (9 * (t : ℤ) ^ 2 + 1) := by
    zify [hm, (show 1 ≤ m by omega), (show 2 ≤ m by omega), (show 3 ≤ m by omega),
      (show 4 ≤ m by omega), (show 4 ≤ 2 * m by omega)] at hcomb
    exact hcomb
  have hlt0 : 0 < 2 * (((m : ℤ) * (t : ℤ) + 1) *
      ((((m : ℤ) - 8) * ((m : ℤ) - 1) + 2) * (t : ℤ) ^ 2 + (2 * (m : ℤ) - 4) * (t : ℤ))) -
      ((m : ℤ) - 2) * ((m : ℤ) - 3) * ((m : ℤ) - 4) * (9 * (t : ℤ) ^ 2 + 1) := by
    rcases (by omega : m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 ∨ m = 13 ∨ m = 14 ∨ 15 ≤ m) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | hm15
    · have ht' : (28 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 32 * (t : ℤ) ^ 3 + (-884) * (t : ℤ) ^ 2 + 24 * (t : ℤ) + (-120) :=
        cubic_pos_of_coeffs 32 (-884) 24 (-120) 28 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (9 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 180 * (t : ℤ) ^ 3 + (-1618) * (t : ℤ) ^ 2 + 28 * (t : ℤ) + (-210) :=
        cubic_pos_of_coeffs 180 (-1618) 28 (-210) 9 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (7 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 400 * (t : ℤ) ^ 3 + (-2664) * (t : ℤ) ^ 2 + 32 * (t : ℤ) + (-336) :=
        cubic_pos_of_coeffs 400 (-2664) 32 (-336) 7 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (6 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 704 * (t : ℤ) ^ 3 + (-4076) * (t : ℤ) ^ 2 + 36 * (t : ℤ) + (-504) :=
        cubic_pos_of_coeffs 704 (-4076) 36 (-504) 6 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (6 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 1104 * (t : ℤ) ^ 3 + (-5908) * (t : ℤ) ^ 2 + 40 * (t : ℤ) + (-720) :=
        cubic_pos_of_coeffs 1104 (-5908) 40 (-720) 6 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (6 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 1612 * (t : ℤ) ^ 3 + (-8214) * (t : ℤ) ^ 2 + 44 * (t : ℤ) + (-990) :=
        cubic_pos_of_coeffs 1612 (-8214) 44 (-990) 6 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht' : (6 : ℤ) ≤ (t : ℤ) := by unfold t0_2K3 at ht; norm_num at ht; exact_mod_cast ht
      have hpos : 0 < 2240 * (t : ℤ) ^ 3 + (-11048) * (t : ℤ) ^ 2 + 48 * (t : ℤ) + (-1320) :=
        cubic_pos_of_coeffs 2240 (-11048) 48 (-1320) 6 (t : ℤ)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht'
      norm_num; linarith
    · have ht5 : 5 ≤ t := by
        unfold t0_2K3 at ht
        have h8 : m ≠ 8 := by omega
        have h9 : m ≠ 9 := by omega
        have h10 : m ≠ 10 := by omega
        have h14 : ¬ m ≤ 14 := by omega
        simp [h8, h9, h10, h14] at ht
        exact ht
      let k : ℤ := (m : ℤ) - 15
      let s : ℤ := (t : ℤ) - 5
      have hk : 0 ≤ k := by dsimp [k]; omega
      have hs : 0 ≤ s := by dsimp [s]; omega
      have hexp : 2 * (((m : ℤ) * (t : ℤ) + 1) *
            ((((m : ℤ) - 8) * ((m : ℤ) - 1) + 2) * (t : ℤ) ^ 2 + (2 * (m : ℤ) - 4) * (t : ℤ))) -
            ((m : ℤ) - 2) * ((m : ℤ) - 3) * ((m : ℤ) - 4) * (9 * (t : ℤ) ^ 2 + 1) =
          (2 * k ^ 3 + 72 * k ^ 2 + 830 * k + 3000) * s ^ 3 +
          (21 * k ^ 3 + 762 * k ^ 2 + 8725 * k + 30536) * s ^ 2 +
          (60 * k ^ 3 + 2220 * k ^ 2 + 25004 * k + 80412) * s +
          (24 * k ^ 3 + 1014 * k ^ 2 + 10214 * k + 11944) := by
        dsimp [k, s]; ring
      rw [hexp]
      positivity
  linarith

end Erdos811
