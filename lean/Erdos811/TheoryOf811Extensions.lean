import Erdos811.Core
import Erdos811.Negative
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Theory of Every 811 — Extensions (Pure-Kernel Lean 4.33.1)

Integrated pure-kernel `Erdos811` module, zero sorry, zero 
ative_decide,
zero maxHeartbeats, zero maxRecDepth, zero custom axioms.
Imports Erdos811.Core and Erdos811.Negative (read-only).

## Sections
0. Shared self-contained foundations (Dirac 2-percolation, 2XorColoring, graphKab/graphKabContract,
   generalized odd D_N cyclic 
-partition theorem, choose_5m_step).
1. **Extension 1**: 𝔽_2^d Eulerian 2-percolating + e(C) ∈ {2^d - 2, 2^d - 3} projective holes
   & infinite even-d family K_5 ⊔ ((2^{2j} - 13)/3) K_3.
2. **Extension 2**: 5-line zero-exception K_{a,b} upper bound (hasRainbow_Kab_zero_exc).
3. **Extension 3**: Bounded-degeneracy bipartite universal disproof ∀ b ≥ 80, ¬ HasBalancedRainbowProperty (graphKab 6 b).
4. **Extension 4**: Dirac boundary δ(H) ≥ v/2 quotient classification + universal disproof
   ( ≥ 38 non-prism &  ≥ 106 exception-free including Prisms K_a □ K_2,  ≥ 53).
-/

namespace Erdos811.TheoryOf811Ext

open Finset SimpleGraph Erdos811

/-! ### Section 0: Shared Self-Contained Foundations -/

/-- **Sharp Dirac 2-Bootstrap Percolation Theorem**:
Every simple graph `H` on `v ≥ 3` vertices with `δ(H) > v / 2` (i.e., `v < 2 * deg(u)` for all `u`)
is 2-bootstrap percolating! (Sharp: fails at `δ = v / 2` for `K_{a,a}` and `K_a ⊔ K_a + M_a`.) -/
theorem isTwoPercolating_of_dirac {v : ℕ} (_hv : 3 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdirac : ∀ u : Fin v, v < 2 * H.degree u) :
    IsTwoPercolating H := by
  intro S hS_ge2 hclosed
  by_contra hne
  have hex : ∃ w : Fin v, w ∉ S := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨w, hw⟩
  set s := S.card with hs_def
  set δ := v / 2 + 1 with hδ_def
  have h2δ : v + 1 ≤ 2 * δ := by omega
  have hdeg_ge : ∀ u : Fin v, δ ≤ H.degree u := fun u => by
    have := hdirac u; omega
  -- From w ∉ S: deg(w) ≤ |S ∩ N(w)| + |univ \ S \ {w}| ≤ 1 + (v - s - 1) = v - s
  have hs_le : s + δ ≤ v := by
    have hw_split : H.degree w = (S.filter (H.Adj w)).card + ((Finset.univ \ S).filter (H.Adj w)).card := by
      have hd : H.degree w = (H.neighborFinset w).card := rfl
      rw [hd]
      have hp : H.neighborFinset w = (S.filter (H.Adj w)) ∪ ((Finset.univ \ S).filter (H.Adj w)) := by
        ext x; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
        by_cases hx : x ∈ S <;> simp [hx]
      have hd_j : Disjoint (S.filter (H.Adj w)) ((Finset.univ \ S).filter (H.Adj w)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
      rw [hp, Finset.card_union_of_disjoint hd_j]
    have h1 : (S.filter (H.Adj w)).card ≤ 1 := hclosed w hw
    have h2 : ((Finset.univ \ S).filter (H.Adj w)).card ≤ (Finset.univ \ S).card - 1 := by
      have hsub : (Finset.univ \ S).filter (H.Adj w) ⊆ (Finset.univ \ S).erase w := fun x hx =>
        mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hx).2).symm, (mem_filter.mp hx).1⟩
      have hw_mem : w ∈ Finset.univ \ S := mem_sdiff.mpr ⟨mem_univ w, hw⟩
      calc _ ≤ ((Finset.univ \ S).erase w).card := Finset.card_le_card hsub
        _ = (Finset.univ \ S).card - 1 := Finset.card_erase_of_mem hw_mem
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    rw [Finset.card_univ, Fintype.card_fin] at hsd
    have hdw := hdeg_ge w
    omega
  -- Double-count edges between S and univ \ S
  let cross := (S ×ˢ (Finset.univ \ S)).filter (fun p : Fin v × Fin v => H.Adj p.1 p.2)
  have hcross_le : cross.card ≤ v - s := by
    have hsum : cross.card = ∑ y ∈ Finset.univ \ S, (S.filter (fun x => H.Adj x y)).card := by
      simp only [cross, Finset.card_filter, Finset.sum_product_right]
    rw [hsum]
    have hle1 : ∀ y ∈ Finset.univ \ S, (S.filter (fun x => H.Adj x y)).card ≤ 1 := fun y hy => by
      have heq : S.filter (fun x => H.Adj x y) = S.filter (H.Adj y) :=
        Finset.filter_congr fun x _ => H.adj_comm x y
      rw [heq]; exact hclosed y (mem_sdiff.mp hy).2
    calc _ ≤ ∑ _y ∈ Finset.univ \ S, 1 := Finset.sum_le_sum hle1
      _ = (Finset.univ \ S).card := by simp
      _ = v - s := by
            have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
            rw [Finset.card_univ, Fintype.card_fin] at hsd; omega
  have hcross_ge : s * (δ + 1 - s) ≤ cross.card := by
    have hsum : cross.card = ∑ x ∈ S, ((Finset.univ \ S).filter (H.Adj x)).card := by
      simp only [cross, Finset.card_filter, Finset.sum_product]
    rw [hsum]
    have hge : ∀ x ∈ S, δ + 1 - s ≤ ((Finset.univ \ S).filter (H.Adj x)).card := fun x hx => by
      have hx_split : H.degree x = (S.filter (H.Adj x)).card + ((Finset.univ \ S).filter (H.Adj x)).card := by
        have hd : H.degree x = (H.neighborFinset x).card := rfl
        rw [hd]
        have hp : H.neighborFinset x = (S.filter (H.Adj x)) ∪ ((Finset.univ \ S).filter (H.Adj x)) := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
          by_cases hy : y ∈ S <;> simp [hy]
        have hd_j : Disjoint (S.filter (H.Adj x)) ((Finset.univ \ S).filter (H.Adj x)) := by
          rw [Finset.disjoint_left]; intro y h1 h2
          exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
        rw [hp, Finset.card_union_of_disjoint hd_j]
      have h1 : (S.filter (H.Adj x)).card ≤ s - 1 := by
        have hsub : S.filter (H.Adj x) ⊆ S.erase x := fun y hy =>
          mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hy).2).symm, (mem_filter.mp hy).1⟩
        calc _ ≤ (S.erase x).card := Finset.card_le_card hsub
          _ = s - 1 := Finset.card_erase_of_mem hx
      have hdx := hdeg_ge x
      omega
    calc s * (δ + 1 - s) = ∑ _x ∈ S, (δ + 1 - s) := by simp [hs_def]
      _ ≤ _ := Finset.sum_le_sum hge
  -- Now s * (δ + 1 - s) ≤ v - s ⇒ s * (δ + 2 - s) ≤ v, contradicting (s-2)*(δ-s) + (2δ-v) > 0!
  have hineq : s * (δ + 2 - s) ≤ v := by
    have h1 : s * (δ + 1 - s) ≤ v - s := hcross_ge.trans hcross_le
    have h2 : s * (δ + 2 - s) = s * (δ + 1 - s) + s := by
      have hs_lt_d : s ≤ δ + 1 := by omega
      rw [show δ + 2 - s = (δ + 1 - s) + 1 by omega, mul_add, mul_one]
    omega
  zify [show s ≤ δ + 2 by omega] at hineq
  have hpos : (s : ℤ) * ((δ : ℤ) + 2 - (s : ℤ)) =
      (v : ℤ) + ((s : ℤ) - 2) * ((δ : ℤ) - (s : ℤ)) + (2 * (δ : ℤ) - (v : ℤ)) := by ring
  nlinarith

/-- Helper: `x ^^^ y = 0 ↔ x = y`. -/
private lemma nat_xor_eq_zero_iff (x y : ℕ) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro i
    have hb := congrArg (fun n => Nat.testBit n i) h
    simp only [Nat.testBit_xor, Nat.zero_testBit] at hb
    cases hx : Nat.testBit x i <;> cases hy : Nat.testBit y i <;> simp_all
  · rintro rfl; exact Nat.xor_self x

/-- Color function for `f2XorColoring`. -/
private def f2ColorFn (d : ℕ) (hd : 2 ≤ d) (u v : Fin (2 ^ d)) : Fin (2 ^ d - 1) :=
  if h : u.val ≠ v.val then
    ⟨(u.val ^^^ v.val) - 1, by
      have hlt : u.val ^^^ v.val < 2 ^ d := Nat.xor_lt_two_pow u.isLt v.isLt
      have hpos : 0 < u.val ^^^ v.val := Nat.pos_of_ne_zero fun hz => h ((nat_xor_eq_zero_iff _ _).mp hz)
      omega⟩
  else ⟨0, by
    have h4 : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega⟩

/-- The canonical balanced `(2^d - 1)`-coloring of `K_{2^d}` via `𝔽_2^d` XOR (`u ≠ v ↦ (u ^^^ v) - 1`). -/
def f2XorColoring (d : ℕ) (hd : 2 ≤ d) : BalancedColoring (2 ^ d) (2 ^ d - 1) 1 where
  color := f2ColorFn d hd
  symm u v := by
    dsimp only [f2ColorFn]
    by_cases h : u.val = v.val
    · simp [h]
    · simp only [dif_pos h, dif_pos (Ne.symm h), Nat.xor_comm]
  deg_eq u col := by
    have hlt_col : col.val + 1 < 2 ^ d := by have := col.isLt; omega
    have hpos_col : 0 < col.val + 1 := by omega
    let v0 : Fin (2 ^ d) := ⟨u.val ^^^ (col.val + 1), Nat.xor_lt_two_pow u.isLt hlt_col⟩
    have hset : Finset.univ.filter (fun v : Fin (2 ^ d) => v ≠ u ∧ f2ColorFn d hd u v = col) = {v0} := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hne, hcol⟩
        have hvne : u.val ≠ v.val := fun e => hne (Fin.ext e.symm)
        dsimp only [f2ColorFn] at hcol
        simp only [dif_pos hvne] at hcol
        have hcol_v := congrArg Fin.val hcol; dsimp only at hcol_v
        have hpos : 0 < u.val ^^^ v.val := Nat.pos_of_ne_zero fun hz => hvne ((nat_xor_eq_zero_iff _ _).mp hz)
        have hxor : u.val ^^^ v.val = col.val + 1 := by omega
        apply Fin.ext; dsimp [v0]
        rw [← hxor, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      · rintro rfl
        have hne : v0 ≠ u := fun e => by
          have := congrArg Fin.val e; dsimp [v0] at this
          have h1 : col.val + 1 = 0 := by
            calc col.val + 1 = u.val ^^^ (u.val ^^^ (col.val + 1)) := by
                    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
              _ = u.val ^^^ u.val := by rw [this]
              _ = 0 := Nat.xor_self _
          omega
        refine ⟨hne, ?_⟩
        have hvne : u.val ≠ v0.val := fun e => hne (Fin.ext e.symm)
        dsimp only [f2ColorFn]
        rw [dif_pos hvne]
        apply Fin.ext; dsimp only [v0]
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        omega
    rw [hset, Finset.card_singleton]

/-- Helper: named XOR binary op for `Finset.fold` typeclass synthesis. -/
private def natXor (a b : ℕ) : ℕ := a ^^^ b
private instance : Std.Associative natXor := ⟨Nat.xor_assoc⟩
private instance : Std.Commutative natXor := ⟨Nat.xor_comm⟩

/-- XOR of all nonzero elements `{1, ..., 2^d - 1}` is `0` for every `d ≥ 2`. -/
lemma xor_all_nonzero_eq_zero (d : ℕ) (hd : 2 ≤ d) :
    (Finset.univ : Finset (Fin (2 ^ d - 1))).fold natXor 0 (fun c => c.val + 1) = 0 := by
  -- Use induction on pairs of integers in `[0, 2^(d))`: `xor_{x=0}^{2^d - 1} x = 0` for d ≥ 2!
  have hfold_range : ∀ k : ℕ, (Finset.range (4 * k)).fold natXor 0 id = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Finset.range (4 * (k + 1)) =
          insert (4 * k + 3) (insert (4 * k + 2) (insert (4 * k + 1) (insert (4 * k) (Finset.range (4 * k))))) := by
        ext x; simp only [mem_range, mem_insert]; omega
      rw [hsplit,
          Finset.fold_insert (by simp),
          Finset.fold_insert (by simp),
          Finset.fold_insert (by simp),
          Finset.fold_insert (by simp),
          ih]
      simp only [id_eq, natXor]
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_xor, Nat.zero_testBit]
      cases i with
      | zero =>
        simp [Nat.testBit_zero, Nat.add_mod, Nat.mul_mod]
      | succ i =>
        cases i with
        | zero =>
          have h0 : (4 * k) / 2 = 2 * k := by omega
          have h1 : (4 * k + 1) / 2 = 2 * k := by omega
          have h2 : (4 * k + 2) / 2 = 2 * k + 1 := by omega
          have h3 : (4 * k + 3) / 2 = 2 * k + 1 := by omega
          simp only [Nat.testBit_succ, h0, h1, h2, h3]
          cases Nat.testBit (2 * k) 0 <;> cases Nat.testBit (2 * k + 1) 0 <;> rfl
        | succ j =>
          have hd0 : (4 * k) / 2 ^ (j + 2) = k / 2 ^ j := by
            rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring, Nat.mul_div_mul_left _ _ (by decide)]
          have hd1 : (4 * k + 1) / 2 ^ (j + 2) = k / 2 ^ j := by
            rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring, ← Nat.div_div_eq_div_mul]
            congr 1; omega
          have hd2 : (4 * k + 2) / 2 ^ (j + 2) = k / 2 ^ j := by
            rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring, ← Nat.div_div_eq_div_mul]
            congr 1; omega
          have hd3 : (4 * k + 3) / 2 ^ (j + 2) = k / 2 ^ j := by
            rw [show 2 ^ (j + 2) = 4 * 2 ^ j by ring, ← Nat.div_div_eq_div_mul]
            congr 1; omega
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd0, hd1, hd2, hd3]
          generalize ((1 &&& k / 2 ^ j) != 0) = b; cases b <;> rfl
  have h4dvd : 4 ∣ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ∣ 2 ^ d := Nat.pow_dvd_pow 2 hd
  rcases h4dvd with ⟨q, hq⟩
  have hbij : (Finset.univ : Finset (Fin (2 ^ d - 1))).fold natXor 0 (fun c => c.val + 1) =
      (Finset.range (2 ^ d)).fold natXor 0 id := by
    have hr0 : Finset.range (2 ^ d) = insert 0 ((Finset.univ : Finset (Fin (2 ^ d - 1))).image (fun c => c.val + 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_image, mem_univ, true_and]
      constructor
      · intro hx; by_cases hx0 : x = 0
        · exact Or.inl hx0
        · right; exact ⟨⟨x - 1, by have : 0 < 2 ^ d := Nat.pow_pos (by decide); omega⟩, by dsimp; omega⟩
      · rintro (rfl | ⟨c, rfl⟩)
        · exact Nat.pos_of_ne_zero (by positivity)
        · have := c.isLt; omega
    have h0nm : (0 : ℕ) ∉ (Finset.univ : Finset (Fin (2 ^ d - 1))).image (fun c => c.val + 1) := by
      simp
    rw [hr0, Finset.fold_insert h0nm, id_eq, show natXor 0 _ = _ from Nat.zero_xor _,
        Finset.fold_image (fun _ _ _ _ h => Fin.ext (by omega))]
    rfl
  rw [hbij, hq, hfold_range q]

/-- Complete bipartite graph `K_{a,b}` on `Fin (a + b)`: parts `{0, ..., a-1}` and `{a, ..., a+b-1}`. -/
def graphKab (a b : ℕ) : SimpleGraph (Fin (a + b)) where
  Adj u v := (u.val < a) ≠ (v.val < a)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (a b : ℕ) : DecidableRel (graphKab a b).Adj :=
  fun u v => inferInstanceAs (Decidable ((u.val < a) ≠ (v.val < a)))

/-- Single-edge contraction `K_{a,b} / e` on `Fin (a + b - 1)`:
vertex `0` is the merged apex (adjacent to all other vertices), `1..a-1` is part `A'`, `a..a+b-2` is part `B'`. -/
def graphKabContract (a b : ℕ) : SimpleGraph (Fin (a + b - 1)) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < a) ≠ (v.val < a))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | h2 | h3
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr h3.symm)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (a b : ℕ) : DecidableRel (graphKabContract a b).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < a) ≠ (v.val < a))))

lemma card_edges_graphKab (a b : ℕ) : (graphKab a b).edgeFinset.card = a * b := by
  have hhand := (graphKab a b).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin (a + b), (graphKab a b).degree u = if u.val < a then b else a := fun u => by
    rw [SimpleGraph.degree]
    by_cases hu : u.val < a
    · rw [if_pos hu]
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin b)).card = b)
      refine Finset.card_bij (fun v hv => (⟨v.val - a, by
        have := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        have hvn : ¬ v.val < a := fun h => this (by simp [hu, h])
        have := v.isLt; omega⟩ : Fin b))
        (fun _ _ => mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ h => by
          have h1 : ¬ v₁.val < a := fun hh => ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁) (by simp [hu, hh])
          have h2 : ¬ v₂.val < a := fun hh => ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂) (by simp [hu, hh])
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun j _ => ⟨⟨a + j.val, by have := j.isLt; omega⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (by change (u.val < a) ≠ (a + j.val < a); simp [hu]),
          Fin.ext (by dsimp; omega)⟩)
    · rw [if_neg hu]
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin a)).card = a)
      refine Finset.card_bij (fun v hv => (⟨v.val, by
        have := (SimpleGraph.mem_neighborFinset _ _ _).mp hv
        change (u.val < a) ≠ (v.val < a) at this
        simp [hu] at this; exact this⟩ : Fin a))
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (by change (u.val < a) ≠ (i.val < a); simp [hu, i.isLt]),
          Fin.ext rfl⟩)
  simp_rw [hdeg] at hhand
  have hsum : ∑ u : Fin (a + b), (if u.val < a then b else a) = 2 * (a * b) := by
    have hsplit : ∑ u : Fin (a + b), (if u.val < a then b else a) =
        ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b) => u.val < a), b +
        ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b) => ¬ u.val < a), a := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (a + b) => u.val < a)]
      congr 1
      · exact Finset.sum_congr rfl fun u hu => if_pos (mem_filter.mp hu).2
      · exact Finset.sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2
    have cA : (Finset.univ.filter (fun u : Fin (a + b) => u.val < a)).card = a := by
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin a)).card = a)
      exact Finset.card_bij (fun u hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin a))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
    have cB : (Finset.univ.filter (fun u : Fin (a + b) => ¬ u.val < a)).card = b := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + b)))) (p := fun u => u.val < a)
      rw [cA, Finset.card_univ, Fintype.card_fin] at hp; omega
    rw [hsplit, Finset.sum_const, Finset.sum_const, cA, cB, smul_eq_mul, smul_eq_mul]; ring
  rw [hsum] at hhand; omega

lemma card_edges_graphKabContract {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (graphKabContract a b).edgeFinset.card = a * b - 1 := by
  have hhand := (graphKabContract a b).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin (a + b - 1), (graphKabContract a b).degree u =
      if u.val = 0 then a + b - 2 else if u.val < a then b else a := fun u => by
    rw [SimpleGraph.degree]
    by_cases h0 : u.val = 0
    · rw [if_pos h0]
      have hset : (graphKabContract a b).neighborFinset u = Finset.univ.erase u := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
        constructor
        · intro ⟨hne, _⟩; exact hne.symm
        · intro hne; exact ⟨hne.symm, Or.inl h0⟩
      rw [hset, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
    · rw [if_neg h0]
      by_cases hu : u.val < a
      · rw [if_pos hu]
        refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin b)).card = b)
        refine Finset.card_bij (fun v hv => (⟨if v.val = 0 then 0 else v.val - a + 1, by
          by_cases hv0 : v.val = 0
          · simp [hv0]; omega
          · have hadj := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2
            rcases hadj with h | h | h
            · exact absurd h h0
            · exact absurd h hv0
            · have hvn : ¬ v.val < a := fun hh => h (by simp [hu, hh])
              simp [hv0]; have := v.isLt; omega⟩ : Fin b))
          (fun _ _ => mem_univ _)
          (fun v₁ hv₁ v₂ hv₂ h => by
            have := congrArg Fin.val h; dsimp at this
            by_cases h1 : v₁.val = 0 <;> by_cases h2 : v₂.val = 0
            · exact Fin.ext (by omega)
            · exfalso
              have hadj2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂).2
              rcases hadj2 with hh | hh | hh
              · exact h0 hh
              · exact h2 hh
              · have hvn2 : ¬ v₂.val < a := fun hl => hh (by simp [hu, hl]); simp [h1, h2] at this
            · exfalso
              have hadj1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁).2
              rcases hadj1 with hh | hh | hh
              · exact h0 hh
              · exact h1 hh
              · have hvn1 : ¬ v₁.val < a := fun hl => hh (by simp [hu, hl]); simp [h1, h2] at this
            · have hadj1 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁).2
              have hadj2 := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂).2
              have hn1 : ¬ v₁.val < a := fun hl => by rcases hadj1 with hh | hh | hh <;> [exact h0 hh; exact h1 hh; exact hh (by simp [hu, hl])]
              have hn2 : ¬ v₂.val < a := fun hl => by rcases hadj2 with hh | hh | hh <;> [exact h0 hh; exact h2 hh; exact hh (by simp [hu, hl])]
              simp [h1, h2] at this; exact Fin.ext (by omega))
          (fun j _ => by
            by_cases hj : j.val = 0
            · exact ⟨⟨0, by omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ⟨fun e => h0 (congrArg Fin.val e), Or.inr (Or.inl rfl)⟩, Fin.ext (by dsimp; simp [hj])⟩
            · exact ⟨⟨a + j.val - 1, by have := j.isLt; omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
                ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega,
                 Or.inr (Or.inr (by change (u.val < a) ≠ (a + j.val - 1 < a); simp [hu]; omega))⟩,
                Fin.ext (by dsimp; rw [if_neg (by omega)]; omega)⟩)
      · rw [if_neg hu]
        refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin a)).card = a)
        refine Finset.card_bij (fun v hv => (⟨v.val, by
          by_cases hv0 : v.val = 0
          · omega
          · have hadj := ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2
            rcases hadj with h | h | h
            · exact absurd h h0
            · exact absurd h hv0
            · simp [hu] at h; exact h⟩ : Fin a))
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ⟨fun e => by have := congrArg Fin.val e; dsimp at this; have := i.isLt; omega,
             by by_cases hi0 : i.val = 0
                · exact Or.inr (Or.inl hi0)
                · exact Or.inr (Or.inr (by change (u.val < a) ≠ (i.val < a); simp [hu, i.isLt]))⟩,
            Fin.ext rfl⟩)
  simp_rw [hdeg] at hhand
  have hsum : ∑ u : Fin (a + b - 1), (if u.val = 0 then a + b - 2 else if u.val < a then b else a) =
      2 * (a * b - 1) := by
    let u0 : Fin (a + b - 1) := ⟨0, by omega⟩
    have hsplit : ∑ u : Fin (a + b - 1), (if u.val = 0 then a + b - 2 else if u.val < a then b else a) =
        (a + b - 2) + ∑ u ∈ Finset.univ.erase u0, (if u.val < a then b else a) := by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ u0), if_pos rfl]
      congr 1
      exact Finset.sum_congr rfl fun u hu => if_neg (fun h => (mem_erase.mp hu).1 (Fin.ext h))
    have cA : ((Finset.univ.erase u0).filter (fun u : Fin (a + b - 1) => u.val < a)).card = a - 1 := by
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin (a - 1))).card = a - 1)
      exact Finset.card_bij (fun u hu => (⟨u.val - 1, by
        have hne : u.val ≠ 0 := fun h => (mem_erase.mp (mem_filter.mp hu).1).1 (Fin.ext h)
        have hlt := (mem_filter.mp hu).2; omega⟩ : Fin (a - 1)))
        (fun _ _ => mem_univ _)
        (fun u₁ hu₁ u₂ hu₂ h => by
          have h1 : u₁.val ≠ 0 := fun hh => (mem_erase.mp (mem_filter.mp hu₁).1).1 (Fin.ext hh)
          have h2 : u₂.val ≠ 0 := fun hh => (mem_erase.mp (mem_filter.mp hu₂).1).1 (Fin.ext hh)
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨i.val + 1, by have := i.isLt; omega⟩,
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => by have := congrArg Fin.val e; dsimp [u0] at this; omega, mem_univ _⟩,
            by dsimp; have := i.isLt; omega⟩,
          Fin.ext (by simp)⟩)
    have cB : ((Finset.univ.erase u0).filter (fun u : Fin (a + b - 1) => ¬ u.val < a)).card = b - 1 := by
      have hp := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase u0) (p := fun u : Fin (a + b - 1) => u.val < a)
      rw [cA, Finset.card_erase_of_mem (mem_univ u0), Finset.card_univ, Fintype.card_fin] at hp; omega
    have hrest : ∑ u ∈ Finset.univ.erase u0, (if u.val < a then b else a) = (a - 1) * b + (b - 1) * a := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase u0) (fun u : Fin (a + b - 1) => u.val < a)]
      congr 1
      · rw [Finset.sum_congr rfl fun u hu => if_pos (mem_filter.mp hu).2, Finset.sum_const, cA, smul_eq_mul]
      · rw [Finset.sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2, Finset.sum_const, cB, smul_eq_mul]
    rw [hsplit, hrest]
    zify [ha, hb, show 2 ≤ a + b by omega, show 1 ≤ a * b by nlinarith]; ring
  rw [hsum] at hhand; omega

/-- `K_{a,b} / e` is 2-bootstrap percolating for all `a, b ≥ 2`! -/
theorem isTwoPercolating_graphKabContract {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    IsTwoPercolating (graphKabContract a b) := by
  intro S hS_ge2 hclosed
  by_contra hne
  have hex : ∃ w : Fin (a + b - 1), w ∉ S := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨w, hw⟩
  let u0 : Fin (a + b - 1) := ⟨0, by omega⟩
  -- First show u0 ∈ S: otherwise every vertex in S is adjacent to u0, so |S| ≤ 1, contradicting |S| ≥ 2!
  have hu0_in : u0 ∈ S := by
    by_contra h0n
    have hsub : S ⊆ S.filter ((graphKabContract a b).Adj u0) := fun x hx =>
      mem_filter.mpr ⟨hx, fun e => h0n (e ▸ hx), Or.inl rfl⟩
    have := (Finset.card_le_card hsub).trans (hclosed u0 h0n)
    omega
  -- Now w ≠ u0, so u0 ∈ S.filter (Adj w). Since |S.filter (Adj w)| ≤ 1, S has NO other neighbor of w!
  have hw_ne0 : w.val ≠ 0 := fun e => hw ((show w = u0 from Fin.ext e) ▸ hu0_in)
  have hall_same : ∀ x ∈ S, x = u0 ∨ (x.val < a) = (w.val < a) := by
    intro x hx
    by_cases hx0 : x = u0
    · exact Or.inl hx0
    · right
      by_contra hdiff
      have hsub : ({u0, x} : Finset (Fin (a + b - 1))) ⊆ S.filter ((graphKabContract a b).Adj w) := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨hu0_in, fun e => hw_ne0 (congrArg Fin.val e), Or.inr (Or.inl rfl)⟩
        · exact mem_filter.mpr ⟨hx, fun e => hw (e ▸ hx), Or.inr (Or.inr (Ne.symm hdiff))⟩
      have h2 : ({u0, x} : Finset _).card = 2 := by simp [Ne.symm hx0]
      have := (h2 ▸ Finset.card_le_card hsub).trans (hclosed w hw)
      omega
  -- So S \ {u0} is nonempty and lies strictly on w's side; picking any x ∈ S \ {u0} shows every y ≠ u0 on the other side is in univ \ S
  have hex_x : ∃ x ∈ S, x ≠ u0 := by
    by_contra hall; push Not at hall
    have hsub : S ⊆ {u0} := fun x hx => mem_singleton.mpr (hall x hx)
    have := Finset.card_le_card hsub; simp at this; omega
  rcases hex_x with ⟨x, hxS, hx0⟩
  have hx_side : (x.val < a) = (w.val < a) := (hall_same x hxS).resolve_left hx0
  -- Pick any vertex z on the opposite side of w (exists since a ≥ 2 and b ≥ 2!)
  have hex_z : ∃ z : Fin (a + b - 1), z ≠ u0 ∧ (z.val < a) ≠ (w.val < a) := by
    by_cases hwA : w.val < a
    · exact ⟨⟨a, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp [u0] at this; omega,
        by simp [hwA]⟩
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp [u0] at this; omega,
        by simp [hwA]; omega⟩
  rcases hex_z with ⟨z, hz0, hz_opp⟩
  have hznS : z ∉ S := fun hzS => hz_opp ((hall_same z hzS).resolve_left hz0)
  have hsub : ({u0, x} : Finset (Fin (a + b - 1))) ⊆ S.filter ((graphKabContract a b).Adj z) := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter.mpr ⟨hu0_in, fun e => hz0 e, Or.inr (Or.inl rfl)⟩
    · exact mem_filter.mpr ⟨hxS, fun e => hznS (e ▸ hxS), Or.inr (Or.inr (by rw [hx_side]; exact hz_opp))⟩
  have h2 : ({u0, x} : Finset _).card = 2 := by simp [Ne.symm hx0]
  have := (h2 ▸ Finset.card_le_card hsub).trans (hclosed z hznS)
  omega

/-- **Quotient Lexicographic Amplification Theorem for `K_{a,b}` (`a, b ≥ 2`)**:
If both `c₁` and `c₂` avoid rainbow `K_{a,b}` AND rainbow `K_{a,b} / e`,
then `c₁.lexProd c₂` also avoids BOTH! -/
theorem noRainbow_lexProd_graphKab {n₁ n₂ m t₁ t₂ a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (c₁ : BalancedColoring n₁ m t₁) (c₂ : BalancedColoring n₂ m t₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h1H : ¬ HasRainbow c₁ (graphKab a b)) (h1C : ¬ HasRainbow c₁ (graphKabContract a b))
    (h2H : ¬ HasRainbow c₂ (graphKab a b)) (h2C : ¬ HasRainbow c₂ (graphKabContract a b)) :
    ¬ HasRainbow (c₁.lexProd c₂ hn₁ hn₂) (graphKab a b) ∧
    ¬ HasRainbow (c₁.lexProd c₂ hn₁ hn₂) (graphKabContract a b) := by
  refine ⟨?_, noRainbow_lexProd_of_twoPercolating (isTwoPercolating_graphKabContract ha hb) c₁ c₂ hn₁ hn₂ h1C h2C⟩
  rintro ⟨f, hrain⟩
  let proj₁ (i : Fin (a + b)) : Fin n₁ := ⟨(f i).val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ (f i).isLt)⟩
  let proj₂ (i : Fin (a + b)) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
  -- Key constraint: between any two distinct fibers q₁ ≠ q₂, |A_q₁||B_q₂| + |B_q₁||A_q₂| ≤ 1
  have hcross_le1 : ∀ u₁ v₁ u₂ v₂ : Fin (a + b),
      (graphKab a b).Adj u₁ v₁ → (graphKab a b).Adj u₂ v₂ →
      proj₁ u₁ = proj₁ u₂ → proj₁ v₁ = proj₁ v₂ → proj₁ u₁ ≠ proj₁ v₁ →
      s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h1 h2 hq1 hq2 hne => by
    apply hrain h1 h2
    change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
           (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
    rw [if_neg hne, if_neg (by rw [← hq1, ← hq2]; exact hne), hq1, hq2]
  by_cases hinj : Function.Injective proj₁
  · apply h1H
    refine ⟨⟨proj₁, hinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
    apply hrain h1 h2
    change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
           (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
    rw [if_neg (hinj.ne ((graphKab a b).ne_of_adj h1)),
        if_neg (hinj.ne ((graphKab a b).ne_of_adj h2))]
    exact hcol
  · unfold Function.Injective at hinj; push Not at hinj
    rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
    let q₀ : Fin n₁ := proj₁ i₁
    -- Case 2a: i₁, i₂ lie in the SAME part (say A or B): forces ALL of the opposite part into q₀,
    -- which then forces ALL of i₁'s part into q₀ too (single fiber → rainbow K_{a,b} in c₂!).
    have hall_same_fiber : (i₁.val < a) = (i₂.val < a) → ∀ x : Fin (a + b), proj₁ x = q₀ := fun hpart => by
      have hopp : ∀ w : Fin (a + b), (w.val < a) ≠ (i₁.val < a) → proj₁ w = q₀ := fun w hw => by
        by_contra hne
        have hw2 : (graphKab a b).Adj i₂ w := by change (i₂.val < a) ≠ (w.val < a); rw [← hpart]; exact hw.symm
        have hs := hcross_le1 i₁ w i₂ w hw.symm hw2 hsame rfl (Ne.symm hne)
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact hi12 e1
        · exact ((graphKab a b).ne_of_adj hw.symm) e1
      have hsame_p : ∀ u : Fin (a + b), (u.val < a) = (i₁.val < a) → proj₁ u = q₀ := fun u hu => by
        by_contra hne
        have hex2 : ∃ w₁ w₂ : Fin (a + b), w₁ ≠ w₂ ∧ (w₁.val < a) ≠ (i₁.val < a) ∧ (w₂.val < a) ≠ (i₁.val < a) := by
          by_cases hA : i₁.val < a
          · exact ⟨⟨a, by omega⟩, ⟨a + 1, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega,
              by dsimp; simp [hA], by dsimp; simp [hA]⟩
          · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; dsimp at this; omega,
              by dsimp; simp [hA]; omega, by dsimp; simp [hA]; omega⟩
        rcases hex2 with ⟨w₁, w₂, hw12, hw1, hw2⟩
        have hs := hcross_le1 u w₁ u w₂ (by change (u.val < a) ≠ (w₁.val < a); rw [hu]; exact hw1.symm)
          (by change (u.val < a) ≠ (w₂.val < a); rw [hu]; exact hw2.symm)
          rfl ((hopp w₁ hw1).trans (hopp w₂ hw2).symm) (by rw [hopp w₁ hw1]; exact hne)
        rcases Sym2.eq_iff.mp hs with ⟨_, e2⟩ | ⟨e1, _⟩
        · exact hw12 e2
        · exact (show (u.val < a) ≠ (w₂.val < a) by rw [hu]; exact hw2.symm) (by rw [e1])
      intro x; by_cases hx : (x.val < a) = (i₁.val < a)
      · exact hsame_p x hx
      · exact hopp x hx
    by_cases hsame_side : (i₁.val < a) = (i₂.val < a)
    · have hall := hall_same_fiber hsame_side
      have hinj2 : Function.Injective proj₂ := fun x y hxy => by
        apply f.injective; apply Fin.ext
        have hd : (f x).val / n₂ = (f y).val / n₂ :=
          (congrArg Fin.val (hall x)).trans (congrArg Fin.val (hall y)).symm
        have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
        have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
        rw [hd, hm] at h1; omega
      apply h2H
      refine ⟨⟨proj₂, hinj2⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
      apply hrain h1 h2
      change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
             (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
      rw [if_pos ((hall u₁).trans (hall v₁).symm), if_pos ((hall u₂).trans (hall v₂).symm)]
      exact hcol
    · -- Case 2b: i₁, i₂ lie in OPPOSITE parts! Either all in q₀ (→ c₂ has K_{a,b}),
      -- or no other vertex shares a fiber with anything (→ c₁ has K_{a,b}/e!).
      by_cases hex_all : ∀ x : Fin (a + b), proj₁ x = q₀
      · have hinj2 : Function.Injective proj₂ := fun x y hxy => by
          apply f.injective; apply Fin.ext
          have hd : (f x).val / n₂ = (f y).val / n₂ :=
            (congrArg Fin.val (hex_all x)).trans (congrArg Fin.val (hex_all y)).symm
          have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
          have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
          rw [hd, hm] at h1; omega
        apply h2H
        refine ⟨⟨proj₂, hinj2⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
        apply hrain h1 h2
        change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
               (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
        rw [if_pos ((hex_all u₁).trans (hex_all v₁).symm), if_pos ((hex_all u₂).trans (hex_all v₂).symm)]
        exact hcol
      · push Not at hex_all
        rcases hex_all with ⟨x₀, hx0_ne⟩
        let a₀ : Fin (a + b) := if i₁.val < a then i₁ else i₂
        let b₀ : Fin (a + b) := if i₁.val < a then i₂ else i₁
        have ha0_in : a₀.val < a := by
          dsimp [a₀]; split_ifs with h
          · exact h
          · by_contra hb0; exact hsame_side (by simp [h, hb0])
        have hb0_out : ¬ b₀.val < a := by
          dsimp [b₀]; split_ifs with h
          · exact fun hb0 => hsame_side (by simp [h, hb0])
          · exact h
        have hpa0 : proj₁ a₀ = q₀ := by dsimp [a₀]; split_ifs <;> [rfl; exact hsame.symm]
        have hpb0 : proj₁ b₀ = q₀ := by dsimp [b₀]; split_ifs <;> [exact hsame.symm; rfl]
        have hfiber_disj : ∀ u v : Fin (a + b), u ≠ v → proj₁ u = proj₁ v → s(u, v) = s(a₀, b₀) := by
          intro u v huv hqv
          have hpair_eq : ∀ q : Fin n₁, q ≠ q₀ →
              (Finset.univ.filter (fun z : Fin (a + b) => proj₁ z = q)).card ≤ 1 := fun q hq => by
            by_contra hgt; push Not at hgt
            rcases Finset.one_lt_card.mp hgt with ⟨x, hx, y, hy, hxy⟩
            have hpx : proj₁ x = q := (mem_filter.mp hx).2
            have hpy : proj₁ y = q := (mem_filter.mp hy).2
            by_cases hxs : (x.val < a) = (y.val < a)
            · by_cases hxA : x.val < a
              · have hyA : y.val < a := by rw [← hxs]; exact hxA
                have hs := hcross_le1 x b₀ y b₀ (by change (x.val < a) ≠ (b₀.val < a); simp [hxA, hb0_out])
                  (by change (y.val < a) ≠ (b₀.val < a); simp [hyA, hb0_out])
                  (hpx.trans hpy.symm) rfl (by rw [hpx, hpb0]; exact hq)
                rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                · exact hxy e
                · exact (show (x.val < a) ≠ (b₀.val < a) by simp [hxA, hb0_out]) (by rw [e])
              · have hyA : ¬ y.val < a := by rw [← hxs]; exact hxA
                have hs := hcross_le1 x a₀ y a₀ (by change (x.val < a) ≠ (a₀.val < a); simp [hxA, ha0_in])
                  (by change (y.val < a) ≠ (a₀.val < a); simp [hyA, ha0_in])
                  (hpx.trans hpy.symm) rfl (by rw [hpx, hpa0]; exact hq)
                rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                · exact hxy e
                · exact (show (x.val < a) ≠ (a₀.val < a) by simp [hxA, ha0_in]) (by rw [e])
            · -- x ∈ A, y ∈ B (WLOG) both in q, while a₀ ∈ A, b₀ ∈ B both in q₀: two edges (x,b₀) and (a₀,y) share color c₁(q, q₀)!
              by_cases hxA : x.val < a
              · have hyB : ¬ y.val < a := fun hyA => hxs (by simp [hxA, hyA])
                have hcol_eq : (c₁.lexProd c₂ hn₁ hn₂).color (f x) (f b₀) =
                               (c₁.lexProd c₂ hn₁ hn₂).color (f a₀) (f y) := by
                  change (if proj₁ x = proj₁ b₀ then _ else c₁.color (proj₁ x) (proj₁ b₀)) =
                         (if proj₁ a₀ = proj₁ y then _ else c₁.color (proj₁ a₀) (proj₁ y))
                  rw [hpx, hpb0, hpa0, hpy, if_neg hq, if_neg hq.symm, c₁.symm]
                have hs := hrain (by change (x.val < a) ≠ (b₀.val < a); simp [hxA, hb0_out])
                  (by change (a₀.val < a) ≠ (y.val < a); simp [ha0_in, hyB]) hcol_eq
                rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                · exact hq (hpx.symm.trans (e ▸ hpa0))
                · exact absurd (e ▸ hxA) hyB
              · have hyA : y.val < a := by by_contra hyB; exact hxs (by simp [hxA, hyB])
                have hcol_eq : (c₁.lexProd c₂ hn₁ hn₂).color (f y) (f b₀) =
                               (c₁.lexProd c₂ hn₁ hn₂).color (f a₀) (f x) := by
                  change (if proj₁ y = proj₁ b₀ then _ else c₁.color (proj₁ y) (proj₁ b₀)) =
                         (if proj₁ a₀ = proj₁ x then _ else c₁.color (proj₁ a₀) (proj₁ x))
                  rw [hpy, hpb0, hpa0, hpx, if_neg hq, if_neg hq.symm, c₁.symm]
                have hs := hrain (by change (y.val < a) ≠ (b₀.val < a); simp [hyA, hb0_out])
                  (by change (a₀.val < a) ≠ (x.val < a); simp [ha0_in, hxA]) hcol_eq
                rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                · exact hq (hpy.symm.trans (e ▸ hpa0))
                · exact hxA (e ▸ hyA)
          have hq0_pair : ∀ z : Fin (a + b), proj₁ z = q₀ → z = a₀ ∨ z = b₀ := fun z hz => by
            by_contra hnei; push Not at hnei
            rcases hnei with ⟨hza, hzb⟩
            by_cases hzA : z.val < a
            · -- z, a₀ ∈ A in q₀, b₀ ∈ B in q₀, x₀ ∉ q₀: if x₀ ∈ B → (z,x₀),(a₀,x₀) collide; if x₀ ∈ A → (x₀,b₀) exists, wait:
              by_cases hx0B : ¬ x₀.val < a
              · have hs := hcross_le1 z x₀ a₀ x₀
                  (by change (z.val < a) ≠ (x₀.val < a); simp [hzA, hx0B])
                  (by change (a₀.val < a) ≠ (x₀.val < a); simp [ha0_in, hx0B])
                  (hz.trans hpa0.symm) rfl (by rw [hz]; exact hx0_ne.symm)
                exact hza (by rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                              · exact e
                              · exact absurd (e ▸ hzA) hx0B)
              · -- x₀ ∈ A outside q₀, so x₀ is adjacent to b₀! Pick w ∈ B \ {b₀}; w cannot be in q₀ unless same arg, or w outside q₀ → (z, w) and (a₀, w) collide!
                have hex_w : ∃ w : Fin (a + b), w ≠ b₀ ∧ ¬ w.val < a :=
                  ⟨if b₀.val = a then ⟨a + 1, by omega⟩ else ⟨a, by omega⟩,
                   by split_ifs with h <;> (intro e; have := congrArg Fin.val e; dsimp at this; omega),
                   by split_ifs <;> (dsimp; omega)⟩
                rcases hex_w with ⟨w, hwb, hwB⟩
                by_cases hwq : proj₁ w = q₀
                · -- w, b₀ ∈ B in q₀ AND x₀ ∈ A outside q₀ → (x₀, w) and (x₀, b₀) collide!
                  have hs := hcross_le1 x₀ w x₀ b₀
                    (by change (x₀.val < a) ≠ (w.val < a); simp [hx0B, hwB])
                    (by change (x₀.val < a) ≠ (b₀.val < a); simp [hx0B, hb0_out])
                    rfl (hwq.trans hpb0.symm) (by rwa [hwq])
                  exact hwb (by rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
                                · exact e
                                · exact absurd (e ▸ hb0_out) hx0B)
                · -- w ∈ B outside q₀ AND z, a₀ ∈ A in q₀ → (z, w) and (a₀, w) collide!
                  have hs := hcross_le1 z w a₀ w
                    (by change (z.val < a) ≠ (w.val < a); simp [hzA, hwB])
                    (by change (a₀.val < a) ≠ (w.val < a); simp [ha0_in, hwB])
                    (hz.trans hpa0.symm) rfl (by rw [hz]; exact Ne.symm hwq)
                  exact hza (by rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                                · exact e
                                · exact absurd (e ▸ hzA) hwB)
            · -- Symmetric: z, b₀ ∈ B in q₀
              by_cases hx0A : x₀.val < a
              · have hs := hcross_le1 z x₀ b₀ x₀
                  (by change (z.val < a) ≠ (x₀.val < a); simp [hzA, hx0A])
                  (by change (b₀.val < a) ≠ (x₀.val < a); simp [hb0_out, hx0A])
                  (hz.trans hpb0.symm) rfl (by rw [hz]; exact hx0_ne.symm)
                exact hzb (by rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                              · exact e
                              · exact absurd (e ▸ hx0A) hzA)
              · have hex_w : ∃ w : Fin (a + b), w ≠ a₀ ∧ w.val < a :=
                  ⟨if a₀.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩,
                   by split_ifs with h <;> (intro e; have := congrArg Fin.val e; dsimp at this; omega),
                   by split_ifs <;> (dsimp; omega)⟩
                rcases hex_w with ⟨w, hwa, hwA⟩
                by_cases hwq : proj₁ w = q₀
                · have hs := hcross_le1 x₀ w x₀ a₀
                    (by change (x₀.val < a) ≠ (w.val < a); simp [hx0A, hwA])
                    (by change (x₀.val < a) ≠ (a₀.val < a); simp [hx0A, ha0_in])
                    rfl (hwq.trans hpa0.symm) (by rwa [hwq])
                  exact hwa (by rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
                                · exact e
                                · exact absurd (e ▸ ha0_in) hx0A)
                · have hs := hcross_le1 z w b₀ w
                    (by change (z.val < a) ≠ (w.val < a); simp [hzA, hwA])
                    (by change (b₀.val < a) ≠ (w.val < a); simp [hb0_out, hwA])
                    (hz.trans hpb0.symm) rfl (by rw [hz]; exact Ne.symm hwq)
                  exact hzb (by rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
                                · exact e
                                · exact absurd (e ▸ hwA) hzA)
          by_cases huq : proj₁ u = q₀
          · have hvq : proj₁ v = q₀ := hqv.symm.trans huq
            rcases hq0_pair u huq with rfl | rfl <;> rcases hq0_pair v hvq with rfl | rfl
            · exact absurd rfl huv
            · rfl
            · exact Sym2.eq_swap
            · exact absurd rfl huv
          · exfalso
            have hle := hpair_eq (proj₁ u) huq
            have hsub : ({u, v} : Finset _) ⊆ Finset.univ.filter (fun z => proj₁ z = proj₁ u) := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
              · exact mem_filter.mpr ⟨mem_univ _, hqv.symm⟩
            have h2 : ({u, v} : Finset _).card = 2 := by simp [huv]
            have := (h2 ▸ Finset.card_le_card hsub).trans hle
            omega
        -- Construct an explicit embedding ι : Fin (a + b - 1) ↪ Fin (a + b) mapping 0 ↦ a₀ and
        -- bijecting the remaining vertices onto (univ.erase a₀).erase b₀!
        have hab_ne : a₀ ≠ b₀ := fun e => hb0_out (e ▸ ha0_in)
        let Arest : Finset (Fin (a + b)) := (Finset.univ.filter (fun z => z.val < a)).erase a₀
        let Brest : Finset (Fin (a + b)) := (Finset.univ.filter (fun z => ¬ z.val < a)).erase b₀
        have cAr : Arest.card = a - 1 := by
          have ha0_mem : a₀ ∈ Finset.univ.filter (fun z : Fin (a + b) => z.val < a) := mem_filter.mpr ⟨mem_univ _, ha0_in⟩
          have hc : Arest.card = (Finset.univ.filter (fun z : Fin (a + b) => z.val < a)).card - 1 :=
            Finset.card_erase_of_mem ha0_mem
          have hA : (Finset.univ.filter (fun z : Fin (a + b) => z.val < a)).card = a :=
            (Finset.card_bij (fun u hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
          omega
        have cBr : Brest.card = b - 1 := by
          have hb0_mem : b₀ ∈ Finset.univ.filter (fun z : Fin (a + b) => ¬ z.val < a) := mem_filter.mpr ⟨mem_univ _, hb0_out⟩
          have hc : Brest.card = (Finset.univ.filter (fun z : Fin (a + b) => ¬ z.val < a)).card - 1 :=
            Finset.card_erase_of_mem hb0_mem
          have hA : (Finset.univ.filter (fun z : Fin (a + b) => z.val < a)).card = a :=
            (Finset.card_bij (fun u hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
          have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + b)))) (p := fun z => z.val < a)
          rw [hA, Finset.card_univ, Fintype.card_fin] at hp; omega
        let eA : Fin (a - 1) ≃ Arest := Fintype.equivOfCardEq (by simp [cAr])
        let eB : Fin (b - 1) ≃ Brest := Fintype.equivOfCardEq (by simp [cBr])
        let ι : Fin (a + b - 1) → Fin (a + b) := fun u =>
          if h0 : u.val = 0 then a₀
          else if hA : u.val < a then (eA ⟨u.val - 1, by omega⟩).1
          else (eB ⟨u.val - a, by have := u.isLt; omega⟩).1
        have hι_in : ∀ u : Fin (a + b - 1), u.val ≠ 0 → u.val < a → (ι u).val < a ∧ ι u ≠ a₀ := fun u h0 hA => by
          dsimp [ι]; rw [dif_neg h0, dif_pos hA]
          have hm := (eA ⟨u.val - 1, by omega⟩).2
          exact ⟨(mem_filter.mp (mem_erase.mp hm).2).2, (mem_erase.mp hm).1⟩
        have hι_out : ∀ u : Fin (a + b - 1), u.val ≠ 0 → ¬ u.val < a → ¬ (ι u).val < a ∧ ι u ≠ b₀ := fun u h0 hA => by
          dsimp [ι]; rw [dif_neg h0, dif_neg hA]
          have hm := (eB ⟨u.val - a, by have := u.isLt; omega⟩).2
          exact ⟨(mem_filter.mp (mem_erase.mp hm).2).2, (mem_erase.mp hm).1⟩
        have hι_inj : Function.Injective ι := fun u v heq => by
          by_cases hu0 : u.val = 0 <;> by_cases hv0 : v.val = 0
          · exact Fin.ext (by omega)
          · exfalso; dsimp [ι] at heq; rw [dif_pos hu0, dif_neg hv0] at heq
            by_cases hvA : v.val < a
            · exact (hι_in v hv0 hvA).2 (by dsimp [ι] at *; rw [dif_neg hv0, dif_pos hvA] at *; exact heq.symm)
            · have := (hι_out v hv0 hvA).1; exact this (by dsimp [ι] at *; rw [dif_neg hv0, dif_neg hvA] at *; rw [← heq]; exact ha0_in)
          · exfalso; dsimp [ι] at heq; rw [dif_neg hu0, dif_pos hv0] at heq
            by_cases huA : u.val < a
            · exact (hι_in u hu0 huA).2 (by dsimp [ι] at *; rw [dif_neg hu0, dif_pos huA] at *; exact heq)
            · have := (hι_out u hu0 huA).1; exact this (by dsimp [ι] at *; rw [dif_neg hu0, dif_neg huA] at *; rw [heq]; exact ha0_in)
          · by_cases huA : u.val < a <;> by_cases hvA : v.val < a
            · dsimp [ι] at heq; rw [dif_neg hu0, dif_pos huA, dif_neg hv0, dif_pos hvA] at heq
              have := congrArg Fin.val (eA.injective (Subtype.ext heq)); dsimp at this; exact Fin.ext (by omega)
            · exfalso; exact (hι_out v hv0 hvA).1 (heq ▸ (hι_in u hu0 huA).1)
            · exfalso; exact (hι_out u hu0 huA).1 (heq.symm ▸ (hι_in v hv0 hvA).1)
            · dsimp [ι] at heq; rw [dif_neg hu0, dif_neg huA, dif_neg hv0, dif_neg hvA] at heq
              have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this; exact Fin.ext (by omega)
        -- Map each edge of `K_{a,b}/e` to a distinct edge of `K_{a,b}` (replacing `0` by `a₀` or `b₀` based on the other endpoint!)
        have hproj_inj : Function.Injective (proj₁ ∘ ι) := fun u v heq => by
          by_contra huv
          have hpair := hfiber_disj (ι u) (ι v) (hι_inj.ne huv) heq
          rcases Sym2.eq_iff.mp hpair with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · by_cases hv0 : v.val = 0
            · dsimp [ι] at e2; rw [dif_pos hv0] at e2; exact hab_ne e2
            · by_cases hvA : v.val < a
              · exact hb0_out (e2 ▸ (hι_in v hv0 hvA).1)
              · exact (hι_out v hv0 hvA).2 e2
          · by_cases hu0 : u.val = 0
            · dsimp [ι] at e1; rw [dif_pos hu0] at e1; exact hab_ne e1
            · by_cases huA : u.val < a
              · exact hb0_out (e1 ▸ (hι_in u hu0 huA).1)
              · exact (hι_out u hu0 huA).2 e1
        -- Embed K_{a,b}/e into c₁ via `proj₁ ∘ ι`!
        apply h1C
        refine ⟨⟨proj₁ ∘ ι, hproj_inj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
        -- Lift each edge (u, v) of K_{a,b}/e to an edge (rep u v, rep v u) of K_{a,b} with same proj₁ pair!
        let liftEnd (u v : Fin (a + b - 1)) : Fin (a + b) :=
          if u.val = 0 ∧ v.val < a then b₀ else ι u
        have hproj_lift : ∀ u v, proj₁ (liftEnd u v) = proj₁ (ι u) := fun u v => by
          dsimp [liftEnd]; split_ifs with h
          · rw [hpb0]; dsimp [ι]; rw [dif_pos h.1, hpa0]
          · rfl
        have hadj_lift : ∀ u v, (graphKabContract a b).Adj u v → (graphKab a b).Adj (liftEnd u v) (liftEnd v u) :=
          fun u v ⟨hne, hcond⟩ => by
            by_cases hu0 : u.val = 0
            · have hv0 : v.val ≠ 0 := fun e => hne (Fin.ext (by omega))
              by_cases hvA : v.val < a
              · have hl1 : liftEnd u v = b₀ := if_pos ⟨hu0, hvA⟩
                have hl2 : liftEnd v u = ι v := if_neg (fun h => hv0 h.1)
                rw [hl1, hl2]; change (b₀.val < a) ≠ ((ι v).val < a)
                simp [hb0_out, (hι_in v hv0 hvA).1]
              · have hl1 : liftEnd u v = a₀ := by dsimp [liftEnd]; rw [if_neg (by simp [hvA])]; dsimp [ι]; rw [dif_pos hu0]
                have hl2 : liftEnd v u = ι v := if_neg (fun h => hv0 h.1)
                rw [hl1, hl2]; change (a₀.val < a) ≠ ((ι v).val < a)
                simp [ha0_in, (hι_out v hv0 hvA).1]
            · by_cases hv0 : v.val = 0
              · by_cases huA : u.val < a
                · have hl1 : liftEnd u v = ι u := if_neg (fun h => hu0 h.1)
                  have hl2 : liftEnd v u = b₀ := if_pos ⟨hv0, huA⟩
                  rw [hl1, hl2]; change ((ι u).val < a) ≠ (b₀.val < a)
                  simp [(hι_in u hu0 huA).1, hb0_out]
                · have hl1 : liftEnd u v = ι u := if_neg (fun h => hu0 h.1)
                  have hl2 : liftEnd v u = a₀ := by dsimp [liftEnd]; rw [if_neg (by simp [huA])]; dsimp [ι]; rw [dif_pos hv0]
                  rw [hl1, hl2]; change ((ι u).val < a) ≠ (a₀.val < a)
                  simp [(hι_out u hu0 huA).1, ha0_in]
              · have hdiff : (u.val < a) ≠ (v.val < a) := by
                  rcases hcond with h | h | h
                  · exact absurd h hu0
                  · exact absurd h hv0
                  · exact h
                have hl1 : liftEnd u v = ι u := if_neg (fun h => hu0 h.1)
                have hl2 : liftEnd v u = ι v := if_neg (fun h => hv0 h.1)
                rw [hl1, hl2]; change ((ι u).val < a) ≠ ((ι v).val < a)
                by_cases huA : u.val < a
                · have hvA : ¬ v.val < a := fun h => hdiff (by simp [huA, h])
                  simp [(hι_in u hu0 huA).1, (hι_out v hv0 hvA).1]
                · have hvA : v.val < a := by by_contra h; exact hdiff (by simp [huA, h])
                  simp [(hι_out u hu0 huA).1, (hι_in v hv0 hvA).1]
        have hcol_orig : (c₁.lexProd c₂ hn₁ hn₂).color (f (liftEnd u₁ v₁)) (f (liftEnd v₁ u₁)) =
                         (c₁.lexProd c₂ hn₁ hn₂).color (f (liftEnd u₂ v₂)) (f (liftEnd v₂ u₂)) := by
          change (if proj₁ (liftEnd u₁ v₁) = proj₁ (liftEnd v₁ u₁) then _ else c₁.color (proj₁ (liftEnd u₁ v₁)) (proj₁ (liftEnd v₁ u₁))) =
                 (if proj₁ (liftEnd u₂ v₂) = proj₁ (liftEnd v₂ u₂) then _ else c₁.color (proj₁ (liftEnd u₂ v₂)) (proj₁ (liftEnd v₂ u₂)))
          rw [hproj_lift u₁ v₁, hproj_lift v₁ u₁, hproj_lift u₂ v₂, hproj_lift v₂ u₂,
              if_neg (show proj₁ (ι u₁) ≠ proj₁ (ι v₁) from hproj_inj.ne h1.1),
              if_neg (show proj₁ (ι u₂) ≠ proj₁ (ι v₂) from hproj_inj.ne h2.1)]
          exact hcol
        have hs := hrain (hadj_lift u₁ v₁ h1) (hadj_lift u₂ v₂ h2) hcol_orig
        have hret : s(proj₁ (ι u₁), proj₁ (ι v₁)) = s(proj₁ (ι u₂), proj₁ (ι v₂)) := by
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [← hproj_lift u₁ v₁, ← hproj_lift u₂ v₂, e1],
                                            by rw [← hproj_lift v₁ u₁, ← hproj_lift v₂ u₂, e2]⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [← hproj_lift u₁ v₁, ← hproj_lift v₂ u₂, e1],
                                            by rw [← hproj_lift v₁ u₁, ← hproj_lift u₂ v₂, e2]⟩)
        rcases Sym2.eq_iff.mp hret with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨hproj_inj e1, hproj_inj e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨hproj_inj e1, hproj_inj e2⟩)

/-- Any single balanced coloring of `K_{a*b*t + 1}` avoiding BOTH `K_{a,b}` and `K_{a,b}/e`
disproves `HasBalancedRainbowProperty (graphKab a b)` via iterated lexicographic powers! -/
theorem not_hasBalancedRainbowProperty_of_Kab_base {a b t : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (ht : 1 ≤ t)
    (c₀ : BalancedColoring (a * b * t + 1) (a * b) t)
    (hnoH : ¬ HasRainbow c₀ (graphKab a b))
    (hnoC : ¬ HasRainbow c₀ (graphKabContract a b)) :
    ¬ HasBalancedRainbowProperty (graphKab a b) := by
  have hm : (graphKab a b).edgeFinset.card = a * b := card_edges_graphKab a b
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring (a * b * t' + 1) (a * b) t',
        ¬ HasRainbow c (graphKab a b) ∧ ¬ HasRainbow c (graphKabContract a b) := by
    intro s
    induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hC'⟩
      have hn1 : 0 < a * b * t' + 1 := by omega
      have hn2 : 0 < a * b * t + 1 := by omega
      let cNext := c'.lexProd c₀ hn1 hn2
      have hpair := noRainbow_lexProd_graphKab ha hb c' c₀ hn1 hn2 hH' hC' hnoH hnoC
      have hord : (a * b * t' + 1) * (a * b * t + 1) = a * b * ((a * b * t + 1) * t' + t) + 1 := by ring
      have hcast : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n (a * b) t''),
          ¬ HasRainbow c (graphKab a b) → ¬ HasRainbow c (graphKabContract a b) →
          ¬ HasRainbow (hn ▸ c) (graphKab a b) ∧ ¬ HasRainbow (hn ▸ c) (graphKabContract a b) := by
        intro n n' hn t'' c h1 h2; subst hn; exact ⟨h1, h2⟩
      refine ⟨(a * b * t + 1) * t' + t, ?_, hord ▸ cNext, hcast _ _ hord _ cNext hpair.1 hpair.2⟩
      have hab : 1 ≤ a * b * t := by nlinarith
      nlinarith
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _⟩
  have hcast : ∀ (m m' : ℕ) (he : m = m') (c : BalancedColoring (m * t' + 1) m t'),
      ¬ HasRainbow c (graphKab a b) →
      ∃ c₁ : BalancedColoring (m' * t' + 1) m' t', ¬ HasRainbow c₁ (graphKab a b) := by
    intro m m' he c h; subst he; exact ⟨c, h⟩
  rcases hcast (a * b) (graphKab a b).edgeFinset.card hm.symm c' hH' with ⟨c₁, hno₁⟩
  exact hno₁ (hall t' (by omega) c₁)

section GeneralizedDN

/-- Unordered cyclic distance `δ(u, v) ∈ {0, 1, ..., rm}` on `ZMod (2*r*m + 1)`. -/
def absDist (r m : ℕ) (u v : ZMod (2 * r * m + 1)) : ℕ :=
  min ((u - v).val) ((v - u).val)

lemma absDist_symm {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v = absDist r m v u :=
  Nat.min_comm _ _

lemma absDist_eq_zero_iff {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v = 0 ↔ u = v := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  unfold absDist
  constructor
  · intro h
    rcases min_choice (u - v).val (v - u).val with h1 | h2
    · rw [h1] at h; exact sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)
    · rw [h2] at h; exact (sub_eq_zero.mp ((ZMod.val_eq_zero _).mp h)).symm
  · intro h; subst h; simp

lemma absDist_le_rm {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m u v ≤ r * m := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  unfold absDist
  by_cases h : u = v
  · subst h; simp
  · have hne : u - v ≠ 0 := sub_ne_zero.mpr h
    have hv_pos : 0 < (u - v).val := Nat.pos_of_ne_zero fun hz => hne ((ZMod.val_eq_zero _).mp hz)
    have hsum : (u - v).val + (v - u).val = 2 * (r * m) + 1 := by
      have hneg : v - u = -(u - v) := by ring
      rw [hneg, ZMod.neg_val, if_neg hne]
      have hlt : (u - v).val < 2 * r * m + 1 := (u - v).val_lt
      have : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      omega
    have := min_le_left (u - v).val (v - u).val
    have := min_le_right (u - v).val (v - u).val
    omega

lemma absDist_eq_iff {r m : ℕ} (u₁ v₁ u₂ v₂ : ZMod (2 * r * m + 1)) :
    absDist r m u₁ v₁ = absDist r m u₂ v₂ ↔ (u₁ - v₁ = u₂ - v₂ ∨ u₁ - v₁ = -(u₂ - v₂)) := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have hval_neg : ∀ x : ZMod (2 * r * m + 1), x ≠ 0 → x.val + (-x).val = 2 * r * m + 1 := by
    intro x hx; rw [ZMod.neg_val, if_neg hx]; have := x.val_lt; omega
  have hneg_sub : ∀ a b : ZMod (2 * r * m + 1), b - a = -(a - b) := fun a b => by ring
  constructor
  · intro h
    by_cases hz1 : u₁ - v₁ = 0
    · left
      have h0 : absDist r m u₂ v₂ = 0 := by
        rw [← h, (absDist_eq_zero_iff u₁ v₁).mpr (sub_eq_zero.mp hz1)]
      rw [hz1, sub_eq_zero.mpr ((absDist_eq_zero_iff u₂ v₂).mp h0)]
    · by_cases hz2 : u₂ - v₂ = 0
      · exfalso
        have h0 : absDist r m u₁ v₁ = 0 := by
          rw [h, (absDist_eq_zero_iff u₂ v₂).mpr (sub_eq_zero.mp hz2)]
        exact hz1 (sub_eq_zero.mpr ((absDist_eq_zero_iff u₁ v₁).mp h0))
      · have hs1 := hval_neg (u₁ - v₁) hz1
        have hs2 := hval_neg (u₂ - v₂) hz2
        unfold absDist at h
        rw [hneg_sub u₁ v₁, hneg_sub u₂ v₂] at h
        have hc : (u₁ - v₁).val = (u₂ - v₂).val ∨ (u₁ - v₁).val = (-(u₂ - v₂)).val := by
          rcases min_choice (u₁ - v₁).val (-(u₁ - v₁)).val with h1 | h1 <;>
          rcases min_choice (u₂ - v₂).val (-(u₂ - v₂)).val with h2 | h2
          · left; omega
          · right; omega
          · right; omega
          · left; omega
        rcases hc with hv | hv
        · left; exact ZMod.val_injective _ hv
        · right; exact ZMod.val_injective _ hv
  · rintro (h | h)
    · unfold absDist; rw [h, hneg_sub u₁ v₁, hneg_sub u₂ v₂, h]
    · unfold absDist; rw [hneg_sub u₁ v₁, hneg_sub u₂ v₂, h, neg_neg, Nat.min_comm]

def dihedralAct (N : ℕ) (g : Bool × ZMod N) (x : ZMod N) : ZMod N :=
  if g.1 then g.2 - x else x + g.2

lemma dihedralAct_injective (N : ℕ) (g : Bool × ZMod N) :
    Function.Injective (dihedralAct N g) := by
  intro x y h
  cases g with
  | mk b a =>
    cases b
    · dsimp [dihedralAct] at h; exact add_right_cancel h
    · dsimp [dihedralAct] at h
      have := congrArg (fun z => a - z) h; simpa using this

lemma absDist_dihedralAct {r m : ℕ} (g : Bool × ZMod (2 * r * m + 1))
    (u v : ZMod (2 * r * m + 1)) :
    absDist r m (dihedralAct _ g u) (dihedralAct _ g v) = absDist r m u v := by
  rw [absDist_eq_iff]
  cases g with
  | mk b a =>
    cases b
    · left; dsimp [dihedralAct]; ring
    · right; dsimp [dihedralAct]; ring

def distZ {r m : ℕ} (d : Fin (r * m)) : ZMod (2 * r * m + 1) :=
  ((d.val + 1 : ℕ) : ZMod (2 * r * m + 1))

lemma absDist_eq_distZ {r m : ℕ} (u v : ZMod (2 * r * m + 1)) (huv : u ≠ v) :
    ∃! d : Fin (r * m), absDist r m u v = d.val + 1 := by
  have hpos : 0 < absDist r m u v := Nat.pos_of_ne_zero fun h => huv ((absDist_eq_zero_iff u v).mp h)
  have hle : absDist r m u v ≤ r * m := absDist_le_rm u v
  refine ⟨⟨absDist r m u v - 1, by omega⟩, by dsimp; omega, ?_⟩
  intro d hd; apply Fin.ext; dsimp; omega

lemma absDist_add_distZ {r m : ℕ} (u : ZMod (2 * r * m + 1)) (d : Fin (r * m)) :
    absDist r m u (u + distZ d) = d.val + 1 := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
  have hlt : d.val + 1 < 2 * r * m + 1 := by have := d.isLt; omega
  have hv1 : (distZ d).val = d.val + 1 := ZMod.val_natCast_of_lt hlt
  have hne0 : distZ d ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hv1; omega
  have hv2 : (-distZ d).val = 2 * r * m + 1 - (d.val + 1) := by
    rw [ZMod.neg_val, if_neg hne0, hv1]
  unfold absDist
  rw [show u - (u + distZ d) = -distZ d by ring,
      show (u + distZ d) - u = distZ d by ring, hv1, hv2]
  have hdlt : d.val < r * m := d.isLt
  exact min_eq_right (by omega)

def IsBalancedCyclicPartition (r m : ℕ) (π : Fin (r * m) → Fin m) : Prop :=
  ∀ col : Fin m, (Finset.univ.filter (fun d => π d = col)).card = r

def cyclicColoring {r m : ℕ} (hm : 1 ≤ m) (π : Fin (r * m) → Fin m)
    (hπ : IsBalancedCyclicPartition r m π) :
    BalancedColoring (2 * r * m + 1) m (2 * r) where
  color u v :=
    let zu : ZMod (2 * r * m + 1) := (u.val : ZMod (2 * r * m + 1))
    let zv : ZMod (2 * r * m + 1) := (v.val : ZMod (2 * r * m + 1))
    let ad := absDist r m zu zv
    if h : 0 < ad ∧ ad ≤ r * m then π ⟨ad - 1, by omega⟩ else ⟨0, by omega⟩
  symm u v := by dsimp only; simp only [absDist_symm]
  deg_eq u col := by
    have : NeZero (2 * r * m + 1) := ⟨by omega⟩
    let zu : ZMod (2 * r * m + 1) := (u.val : ZMod (2 * r * m + 1))
    let Dcol : Finset (Fin (r * m)) := Finset.univ.filter (fun d => π d = col)
    let Targets : Finset (ZMod (2 * r * m + 1)) :=
      Dcol.image (fun d => zu + distZ d) ∪ Dcol.image (fun d => zu - distZ d)
    have hdisj : Disjoint (Dcol.image (fun d => zu + distZ d)) (Dcol.image (fun d => zu - distZ d)) := by
      rw [Finset.disjoint_left]; intro z h1 h2
      rcases mem_image.mp h1 with ⟨d₁, _, rfl⟩
      rcases mem_image.mp h2 with ⟨d₂, _, heq⟩
      have hz : ((d₁.val + 1 + (d₂.val + 1) : ℕ) : ZMod (2 * r * m + 1)) = 0 := by
        have h0 : distZ d₁ + distZ d₂ = 0 := by
          have := congrArg (fun x => x - zu + distZ d₂) heq
          dsimp [distZ] at this ⊢; ring_nf at this ⊢; exact this.symm
        simpa [distZ, Nat.cast_add] using h0
      have hdvd := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have hpos : 0 < d₁.val + 1 + (d₂.val + 1) := by omega
      have hlt : d₁.val + 1 + (d₂.val + 1) ≤ 2 * r * m := by have := d₁.isLt; have := d₂.isLt; omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hinj_add : Function.Injective (fun d : Fin (r * m) => zu + distZ d) := fun d₁ d₂ h => by
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have hv := congrArg ZMod.val (add_left_cancel h)
      have hlt1 : d₁.val + 1 < 2 * r * m + 1 := by have := d₁.isLt; omega
      have hlt2 : d₂.val + 1 < 2 * r * m + 1 := by have := d₂.isLt; omega
      dsimp [distZ] at hv; rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    have hinj_sub : Function.Injective (fun d : Fin (r * m) => zu - distZ d) := fun d₁ d₂ h => by
      have h2rm : 2 * r * m = 2 * (r * m) := mul_assoc 2 r m
      have h1 : distZ d₁ = distZ d₂ := by have := congrArg (fun x => zu - x) h; simpa using this
      have hv := congrArg ZMod.val h1
      have hlt1 : d₁.val + 1 < 2 * r * m + 1 := by have := d₁.isLt; omega
      have hlt2 : d₂.val + 1 < 2 * r * m + 1 := by have := d₂.isLt; omega
      dsimp [distZ] at hv; rw [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hv
      exact Fin.ext (by omega)
    have hT_card : Targets.card = 2 * r := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj_add,
          Finset.card_image_of_injective _ hinj_sub, hπ col]; ring
    have hbij : (Finset.univ.filter (fun v : Fin (2 * r * m + 1) => v ≠ u ∧
        (if h : 0 < absDist r m zu (v.val : ZMod (2 * r * m + 1)) ∧
                absDist r m zu (v.val : ZMod (2 * r * m + 1)) ≤ r * m
         then π ⟨absDist r m zu (v.val : ZMod (2 * r * m + 1)) - 1, by omega⟩
         else ⟨0, by omega⟩) = col)).card = Targets.card := by
      refine Finset.card_bij (fun v _ => (v.val : ZMod (2 * r * m + 1))) ?_ ?_ ?_
      · intro v hv
        rcases mem_filter.mp hv with ⟨_, hne, hcol⟩
        let zv : ZMod (2 * r * m + 1) := (v.val : ZMod (2 * r * m + 1))
        have hzne : zu ≠ zv := fun h => hne (Fin.ext (by
          have := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at this; exact this.symm))
        rcases absDist_eq_distZ zu zv hzne with ⟨d, hd, _⟩
        have hcond : 0 < absDist r m zu zv ∧ absDist r m zu zv ≤ r * m := by have := d.isLt; omega
        rw [dif_pos hcond] at hcol
        have hdeq : (⟨absDist r m zu zv - 1, by omega⟩ : Fin (r * m)) = d := Fin.ext (by dsimp; omega)
        rw [hdeq] at hcol
        have hd_mem : d ∈ Dcol := mem_filter.mpr ⟨mem_univ d, hcol⟩
        have hdist_eq : absDist r m zu zv = absDist r m zu (zu + distZ d) := by rw [hd, absDist_add_distZ]
        rcases (absDist_eq_iff zu zv zu (zu + distZ d)).mp hdist_eq with h1 | h2
        · apply mem_union_left; exact mem_image.mpr ⟨d, hd_mem, by linear_combination h1⟩
        · apply mem_union_right; exact mem_image.mpr ⟨d, hd_mem, by linear_combination h2⟩
      · intro v₁ _ v₂ _ h
        have hv := congrArg ZMod.val h
        rw [ZMod.val_natCast_of_lt v₁.isLt, ZMod.val_natCast_of_lt v₂.isLt] at hv
        exact Fin.ext hv
      · intro z hz
        let v : Fin (2 * r * m + 1) := ⟨z.val, z.val_lt⟩
        have hzv : (v.val : ZMod (2 * r * m + 1)) = z := ZMod.natCast_zmod_val z
        have hex : ∃ d ∈ Dcol, z = zu + distZ d ∨ z = zu - distZ d := by
          rcases mem_union.mp hz with h | h
          · rcases mem_image.mp h with ⟨d, hd, rfl⟩; exact ⟨d, hd, Or.inl rfl⟩
          · rcases mem_image.mp h with ⟨d, hd, rfl⟩; exact ⟨d, hd, Or.inr rfl⟩
        rcases hex with ⟨d, hd, hpm⟩
        have had : absDist r m zu z = d.val + 1 := by
          rcases hpm with rfl | rfl
          · exact absDist_add_distZ zu d
          · have h := absDist_add_distZ (zu - distZ d) d
            rw [show (zu - distZ d) + distZ d = zu by ring, absDist_symm] at h; exact h
        refine ⟨v, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, hzv⟩
        · intro heq; have hz_eq : z = zu := by rw [← hzv, heq]
          have := (absDist_eq_zero_iff zu z).mpr hz_eq.symm; omega
        · simp only [hzv]
          have hcond : 0 < absDist r m zu z ∧ absDist r m zu z ≤ r * m := by have := d.isLt; omega
          rw [dif_pos hcond]
          have hdeq : (⟨absDist r m zu z - 1, by omega⟩ : Fin (r * m)) = d := Fin.ext (by dsimp; omega)
          rw [hdeq]; exact (mem_filter.mp hd).2
    exact hbij.trans hT_card

def isDistDist {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) : Prop :=
  Function.Injective f ∧
  ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
    absDist r m (f u₁) (f v₁) = absDist r m (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)

noncomputable def Idist0 {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k) :
    Finset (Fin k → ZMod (2 * r * m + 1)) := by
  classical exact Finset.univ.filter (fun f => f v₀ = 0 ∧ isDistDist H f)

def embedEdges {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod (2 * r * m + 1)) : Finset (Sym2 (ZMod (2 * r * m + 1))) :=
  H.edgeFinset.image (Sym2.map f)

/-- Generalized odd `D_N` stabilizer lemma for ANY `1 ≤ e ≤ m`! -/
theorem dihedral_stabilizer_trivial_sub {k r m e : ℕ} (_he : 1 ≤ e) (_hem : e ≤ m)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hΔ : ∃ v : Fin k, 2 ≤ (H.neighborFinset v).card)
    (f : Fin k → ZMod (2 * r * m + 1))
    (hcard_E : H.edgeFinset.card = e)
    (hdist : isDistDist H f)
    (g : Bool × ZMod (2 * r * m + 1))
    (hstab : (embedEdges H f).image (Sym2.map (dihedralAct _ g)) = embedEdges H f) :
    g = (false, 0) := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have hE_card : (embedEdges H f).card = e := by
    rw [embedEdges, Finset.card_image_of_injective _ (Sym2.map.injective hdist.1), hcard_E]
  have hfix_edge : ∀ ed ∈ embedEdges H f, Sym2.map (dihedralAct _ g) ed = ed := by
    intro ed hed
    have hmem : Sym2.map (dihedralAct _ g) ed ∈ embedEdges H f := by
      rw [← hstab]; exact mem_image.mpr ⟨ed, hed, rfl⟩
    rcases mem_image.mp hed with ⟨e1, he1, rfl⟩
    rcases mem_image.mp hmem with ⟨e2, he2, hEq⟩
    induction e1 using Sym2.ind with | _ u1 v1 =>
    induction e2 using Sym2.ind with | _ u2 v2 =>
      have ha1 := SimpleGraph.mem_edgeFinset.mp he1
      have ha2 := SimpleGraph.mem_edgeFinset.mp he2
      have hdeq : absDist r m (f u1) (f v1) = absDist r m (f u2) (f v2) := by
        rw [← absDist_dihedralAct g (f u1) (f v1)]
        simp only [Sym2.map_mk, Sym2.eq_iff] at hEq
        rcases hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, absDist_symm]
      have hs := hdist.2 u1 v1 u2 v2 ha1 ha2 hdeq
      rw [← hEq, hs]
  -- Pick a vertex w of degree ≥ 2 with distinct neighbors u₁ ≠ u₂!
  rcases hΔ with ⟨w, hw⟩
  rcases Finset.one_lt_card.mp (by omega : 1 < (H.neighborFinset w).card) with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
  have ha1 : H.Adj w u₁ := (SimpleGraph.mem_neighborFinset H w u₁).mp hu₁
  have ha2 : H.Adj w u₂ := (SimpleGraph.mem_neighborFinset H w u₂).mp hu₂
  have hfix1 := hfix_edge s(f w, f u₁) (mem_image.mpr ⟨s(w, u₁), SimpleGraph.mem_edgeFinset.mpr ha1, rfl⟩)
  have hfix2 := hfix_edge s(f w, f u₂) (mem_image.mpr ⟨s(w, u₂), SimpleGraph.mem_edgeFinset.mpr ha2, rfl⟩)
  cases g with
  | mk b a =>
    cases b
    · -- Translation x ↦ x + a fixing edge s(f w, f u₁) forces 2 * a = 0 → a = 0 (since N is odd)!
      simp only [Sym2.map_mk, dihedralAct, Bool.false_eq_true, ↓reduceIte, Sym2.eq_iff] at hfix1
      have ha0 : a = 0 := by
        rcases hfix1 with ⟨h1, _⟩ | ⟨h1, h2⟩
        · linear_combination h1
        · have h2a : (2 : ZMod (2 * r * m + 1)) * a = 0 := by linear_combination h1 + h2
          have hcop : Nat.Coprime 2 (2 * r * m + 1) := Nat.coprime_two_left.mpr ⟨r * m, by ring⟩
          have hu : IsUnit (2 : ZMod (2 * r * m + 1)) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop
          exact hu.mul_right_eq_zero.mp h2a
      subst ha0; rfl
    · -- Reflection x ↦ a - x cannot fix two edges incident at w (since N is odd)!
      exfalso
      simp only [Sym2.map_mk, dihedralAct, ↓reduceIte, Sym2.eq_iff] at hfix1 hfix2
      have hodd_inj : ∀ x y : ZMod (2 * r * m + 1), a - x = x → a - y = y → x = y := fun x y hx hy => by
        have h2 : (2 : ZMod (2 * r * m + 1)) * (x - y) = 0 := by linear_combination -hx + hy
        have hcop : Nat.Coprime 2 (2 * r * m + 1) := Nat.coprime_two_left.mpr ⟨r * m, by ring⟩
        have hu : IsUnit (2 : ZMod (2 * r * m + 1)) := (ZMod.isUnit_iff_coprime 2 _).mpr hcop
        exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp h2)
      rcases hfix1 with ⟨h1w, h1u⟩ | ⟨h1w, _⟩ <;> rcases hfix2 with ⟨h2w, h2u⟩ | ⟨h2w, _⟩
      · exact hu12 (hdist.1 (hodd_inj _ _ h1u h2u))
      · exact H.ne_of_adj ha1 (hdist.1 (hodd_inj _ _ h1w h1u))
      · exact H.ne_of_adj ha2 (hdist.1 (hodd_inj _ _ h2w h2u))
      · exact hu12 (hdist.1 (h1w.symm.trans h2w))

open Classical in
/-- Existence of at least one balanced cyclic `r`-partition (`1 ≤ r, 1 ≤ m`). -/
lemma card_balancedCyclicPartitions_pos {r m : ℕ} (_hm : 1 ≤ m) (hr : 1 ≤ r) :
    0 < (Finset.univ.filter (IsBalancedCyclicPartition r m)).card := by
  let π0 : Fin (r * m) → Fin m := fun d => ⟨d.val / r, Nat.div_lt_of_lt_mul d.isLt⟩
  refine Finset.card_pos.mpr ⟨π0, mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩⟩
  have hbij : (Finset.univ.filter (fun d : Fin (r * m) => π0 d = col)).card = (Finset.univ : Finset (Fin r)).card := by
    refine Finset.card_bij (fun d _ => (⟨d.val % r, Nat.mod_lt d.val hr⟩ : Fin r)) ?_ ?_ ?_
    · intro _ _; exact mem_univ _
    · intro d₁ hd₁ d₂ hd₂ hmod
      have e1 : d₁.val / r = col.val := congrArg Fin.val (mem_filter.mp hd₁).2
      have e2 : d₂.val / r = col.val := congrArg Fin.val (mem_filter.mp hd₂).2
      have em : d₁.val % r = d₂.val % r := congrArg Fin.val hmod
      have h1 := Nat.div_add_mod d₁.val r; have h2 := Nat.div_add_mod d₂.val r
      exact Fin.ext (by rw [e1, em] at h1; rw [e2] at h2; omega)
    · intro j _
      have hlt : col.val * r + j.val < r * m := by
        have hc : col.val + 1 ≤ m := col.isLt
        have h1 : col.val * r + j.val < (col.val + 1) * r := by rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h1 (by rw [mul_comm r m]; exact Nat.mul_le_mul_right r hc)
      refine ⟨⟨col.val * r + j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _, Fin.ext ?_⟩, Fin.ext ?_⟩
      · dsimp [π0]; rw [mul_comm col.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt j.isLt, add_zero]
      · dsimp; rw [mul_comm col.val r, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simpa using hbij

open Classical in
/-- Clean non-dependent version of `card_badParts_cyclic_le`. -/
lemma card_badParts_cyclic_le' {k r m e : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (he : 1 ≤ e) (hem : e ≤ m)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k)
    (hcard_E : H.edgeFinset.card = e)
    (hΔ : ∃ v : Fin k, 2 ≤ (H.neighborFinset v).card)
    (AutSet : Finset (Equiv.Perm (Fin k)))
    (hAut : ∀ σ ∈ AutSet, ∀ u v : Fin k, H.Adj (σ u) (σ v) ↔ H.Adj u v) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    (Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm π hπ) H)).card *
      (2 * AutSet.card * (r * m).choose e) ≤
    Parts.card * ((Idist0 (r := r) (m := m) H v₀).card * m.choose e * r ^ e) := by
  intro Parts
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  let IdistAll : Finset (Fin k → ZMod N) := Finset.univ.filter (isDistDist H)
  have hIdistAll_card : IdistAll.card = N * (Idist0 (r := r) (m := m) H v₀).card := by
    have hbij : IdistAll.card = ((Finset.univ : Finset (ZMod N)) ×ˢ Idist0 (r := r) (m := m) H v₀).card := by
      refine Finset.card_bij (fun f _ => (f v₀, fun i => f i - f v₀)) ?_ ?_ ?_
      · intro f hf
        have hd := (mem_filter.mp hf).2
        refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, sub_self _, ?_, ?_⟩⟩
        · intro i j h; exact hd.1 (sub_left_inj.mp h)
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          apply hd.2 u₁ v₁ u₂ v₂ h1 h2
          rwa [show absDist r m (f u₁ - f v₀) (f v₁ - f v₀) = absDist r m (f u₁) (f v₁) by
                rw [absDist_eq_iff]; left; ring,
              show absDist r m (f u₂ - f v₀) (f v₂ - f v₀) = absDist r m (f u₂) (f v₂) by
                rw [absDist_eq_iff]; left; ring] at hdeq
      · intro f₁ _ f₂ _ h
        rcases Prod.mk.inj h with ⟨h0, hdiff⟩; funext i
        exact sub_left_inj.mp (by have := congrFun hdiff i; rwa [h0] at this)
      · rintro ⟨a, f₀⟩ h
        rcases (mem_filter.mp (mem_product.mp h).2).2 with ⟨hf0_zero, hf0_dist⟩
        refine ⟨fun i => f₀ i + a, mem_filter.mpr ⟨mem_univ _, fun i j h => hf0_dist.1 (add_right_cancel h), ?_⟩, ?_⟩
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          apply hf0_dist.2 u₁ v₁ u₂ v₂ h1 h2
          rwa [show absDist r m (f₀ u₁ + a) (f₀ v₁ + a) = absDist r m (f₀ u₁) (f₀ v₁) by
                rw [absDist_eq_iff]; left; ring,
              show absDist r m (f₀ u₂ + a) (f₀ v₂ + a) = absDist r m (f₀ u₂) (f₀ v₂) by
                rw [absDist_eq_iff]; left; ring] at hdeq
        · dsimp only at hf0_zero
          exact Prod.ext (by simp [hf0_zero]) (by funext i; simp [hf0_zero])
    rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]
  let Uedges : Finset (Finset (Sym2 (ZMod N))) := IdistAll.image (embedEdges H)
  have hU_mul_Aut : Uedges.card * AutSet.card ≤ IdistAll.card := by
    have hfiber : ∀ E ∈ Uedges, AutSet.card ≤ (IdistAll.filter (fun f => embedEdges H f = E)).card := by
      intro E hE; rcases mem_image.mp hE with ⟨f, hf, rfl⟩
      have hd := (mem_filter.mp hf).2
      have hsub : AutSet.image (fun σ : Equiv.Perm (Fin k) => f ∘ (σ : Fin k → Fin k)) ⊆
          IdistAll.filter (fun g => embedEdges H g = embedEdges H f) := by
        intro g hg; rcases mem_image.mp hg with ⟨σ, hσ, rfl⟩
        have hσ_adj := hAut σ hσ
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hd.1.comp σ.injective, ?_⟩, ?_⟩
        · intro u₁ v₁ u₂ v₂ h1 h2 hdeq
          have hs := hd.2 (σ u₁) (σ v₁) (σ u₂) (σ v₂) ((hσ_adj u₁ v₁).mpr h1) ((hσ_adj u₂ v₂).mpr h2) hdeq
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨σ.injective e1, σ.injective e2⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨σ.injective e1, σ.injective e2⟩)
        · ext ed; simp only [embedEdges, mem_image]
          constructor
          · rintro ⟨e0, he0, rfl⟩
            refine ⟨Sym2.map σ e0, ?_, by induction e0 using Sym2.ind with | _ u v => rfl⟩
            induction e0 using Sym2.ind with
            | _ u v => exact SimpleGraph.mem_edgeFinset.mpr ((hσ_adj u v).mpr (SimpleGraph.mem_edgeFinset.mp he0))
          · rintro ⟨e0, he0, rfl⟩
            refine ⟨Sym2.map σ.symm e0, ?_, by induction e0 using Sym2.ind with | _ u v => simp [Function.comp]⟩
            induction e0 using Sym2.ind with
            | _ u v =>
              have := SimpleGraph.mem_edgeFinset.mp he0
              exact SimpleGraph.mem_edgeFinset.mpr ((hσ_adj (σ.symm u) (σ.symm v)).mp (by simpa using this))
      have hinj : Set.InjOn (fun σ : Equiv.Perm (Fin k) => f ∘ (σ : Fin k → Fin k)) (AutSet : Set _) :=
        fun σ₁ _ σ₂ _ heq => Equiv.ext fun i => hd.1 (congrFun heq i)
      exact (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card hsub
    have hsum : ∑ E ∈ Uedges, (IdistAll.filter (fun f => embedEdges H f = E)).card = IdistAll.card := by
      have hdisj : (Uedges : Set _).PairwiseDisjoint (fun E => IdistAll.filter (fun f => embedEdges H f = E)) := by
        intro E₁ _ E₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro f h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]; congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun ⟨_, _, hf, _⟩ => hf, fun hf => ⟨embedEdges H f, mem_image.mpr ⟨f, hf, rfl⟩, hf, rfl⟩⟩
    calc Uedges.card * AutSet.card = ∑ _E ∈ Uedges, AutSet.card := by simp
      _ ≤ _ := Finset.sum_le_sum hfiber
      _ = IdistAll.card := hsum
  let edgeDistSet (E : Finset (Sym2 (ZMod N))) : Finset (Fin (r * m)) :=
    Finset.univ.filter (fun d => ∃ ed ∈ E, absDist r m ed.out.1 ed.out.2 = d.val + 1)
  have hED_card : ∀ E ∈ Uedges, (edgeDistSet E).card = e := by
    intro E hE; rcases mem_image.mp hE with ⟨f, hf, rfl⟩
    have hd := (mem_filter.mp hf).2
    have hE_card : (embedEdges H f).card = e := by
      rw [embedEdges, Finset.card_image_of_injective _ (Sym2.map.injective hd.1), hcard_E]
    have hdist_inj : ∀ e₁ ∈ embedEdges H f, ∀ e₂ ∈ embedEdges H f,
        absDist r m e₁.out.1 e₁.out.2 = absDist r m e₂.out.1 e₂.out.2 → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hdeq
      rcases mem_image.mp h1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp h2 with ⟨a2, ha2, rfl⟩
      induction a1 using Sym2.ind with | _ u1 v1 =>
      induction a2 using Sym2.ind with | _ u2 v2 =>
        have hda : ∀ (u v : Fin k), absDist r m (Sym2.map f s(u, v)).out.1 (Sym2.map f s(u, v)).out.2 =
            absDist r m (f u) (f v) := fun u v => by
          have ho : s((Sym2.map f s(u, v)).out.1, (Sym2.map f s(u, v)).out.2) = s(f u, f v) := Quot.out_eq _
          rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩ <;> [rw [x, y]; rw [x, y, absDist_symm]]
        rw [hda u1 v1, hda u2 v2] at hdeq
        rw [hd.2 u1 v1 u2 v2 (SimpleGraph.mem_edgeFinset.mp ha1) (SimpleGraph.mem_edgeFinset.mp ha2) hdeq]
    refine Eq.trans ?_ hE_card
    refine Finset.card_bij (fun d hd_mem => Classical.choose (mem_filter.mp hd_mem).2) ?_ ?_ ?_
    · intro d hd_mem; exact (Classical.choose_spec (mem_filter.mp hd_mem).2).1
    · intro d₁ h1 d₂ h2 heq
      have s1 := (Classical.choose_spec (mem_filter.mp h1).2).2
      have s2 := (Classical.choose_spec (mem_filter.mp h2).2).2
      rw [heq] at s1; exact Fin.ext (by omega)
    · intro ed hed; rcases mem_image.mp hed with ⟨a, ha, rfl⟩
      have hne : (Sym2.map f a).out.1 ≠ (Sym2.map f a).out.2 := by
        induction a using Sym2.ind with | _ u v =>
          have ho : s((Sym2.map f s(u, v)).out.1, (Sym2.map f s(u, v)).out.2) = s(f u, f v) := Quot.out_eq _
          have hfne := hd.1.ne (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp ha))
          rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩ <;> [rw [x, y]; rw [x, y]]
          · exact hfne
          · exact hfne.symm
      rcases absDist_eq_distZ (Sym2.map f a).out.1 (Sym2.map f a).out.2 hne with ⟨d, hd_eq, _⟩
      have hdm : d ∈ edgeDistSet (embedEdges H f) := mem_filter.mpr ⟨mem_univ _, Sym2.map f a, hed, hd_eq⟩
      exact ⟨d, hdm, hdist_inj _ (Classical.choose_spec (mem_filter.mp hdm).2).1 _ hed
        ((Classical.choose_spec (mem_filter.mp hdm).2).2.trans hd_eq.symm)⟩
  -- Key double counting for ANY e-subset S ⊆ Fin (r*m) (`e ≤ m`)!
  have hcount_S : ∀ S : Finset (Fin (r * m)), S.card = e →
      (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card =
      Parts.card * (m.choose e * r ^ e) := by
    intro S hS
    let GoodPairs := (Parts ×ˢ (Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
      (fun p => Set.InjOn p.1 (p.2 : Set (Fin (r * m))))
    have hRHS : GoodPairs.card = Parts.card * (m.choose e * r ^ e) := by
      have hfix : ∀ π ∈ Parts,
          (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))))).card =
          m.choose e * r ^ e := by
        intro π hπ
        have hbal := (mem_filter.mp hπ).2
        let Ccls (c : Fin m) : Finset (Fin (r * m)) := Finset.univ.filter (fun d => π d = c)
        have hpart_C : ∀ C ∈ (Finset.univ : Finset (Fin m)).powersetCard e,
            (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
              (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)).card = r ^ e := by
          intro C hC
          have hCcard : C.card = e := (mem_powersetCard.mp hC).2
          have hbij : (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
                (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)).card =
              (Fintype.piFinset (fun c : C => Ccls c.1)).card := by
            refine Finset.card_bij (fun T hT => fun c =>
              if hc : ∃ d ∈ T, π d = c.1 then Classical.choose hc else ⟨0, Nat.mul_pos hr hm⟩) ?_ ?_ ?_
            · intro T hT
              rcases (mem_filter.mp hT).2 with ⟨_, himg⟩
              rw [Fintype.mem_piFinset]; intro c
              have hc : ∃ d ∈ T, π d = c.1 := mem_image.mp (by rw [himg]; exact c.2)
              rw [dif_pos hc]; exact mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec hc).2⟩
            · intro T₁ hT₁ T₂ hT₂ heq
              rcases (mem_filter.mp hT₁).2 with ⟨hi1, himg1⟩
              rcases (mem_filter.mp hT₂).2 with ⟨hi2, himg2⟩
              ext d; constructor
              · intro hd1
                have hc_mem : π d ∈ C := by rw [← himg1]; exact mem_image.mpr ⟨d, hd1, rfl⟩
                have ex1 : ∃ x ∈ T₁, π x = π d := ⟨d, hd1, rfl⟩
                have ex2 : ∃ x ∈ T₂, π x = π d := mem_image.mp (by rw [himg2]; exact hc_mem)
                have hfun := congrFun heq ⟨π d, hc_mem⟩
                rw [dif_pos ex1, dif_pos ex2] at hfun
                have hx_eq : Classical.choose ex1 = d := hi1 (Classical.choose_spec ex1).1 hd1 (Classical.choose_spec ex1).2
                rw [← hx_eq, hfun]; exact (Classical.choose_spec ex2).1
              · intro hd2
                have hc_mem : π d ∈ C := by rw [← himg2]; exact mem_image.mpr ⟨d, hd2, rfl⟩
                have ex2 : ∃ x ∈ T₂, π x = π d := ⟨d, hd2, rfl⟩
                have ex1 : ∃ x ∈ T₁, π x = π d := mem_image.mp (by rw [himg1]; exact hc_mem)
                have hfun := congrFun heq ⟨π d, hc_mem⟩
                rw [dif_pos ex1, dif_pos ex2] at hfun
                have hx_eq : Classical.choose ex2 = d := hi2 (Classical.choose_spec ex2).1 hd2 (Classical.choose_spec ex2).2
                rw [← hx_eq, ← hfun]; exact (Classical.choose_spec ex1).1
            · intro g hg
              rw [Fintype.mem_piFinset] at hg
              have hginj : Function.Injective g := fun c₁ c₂ h => Subtype.ext (by
                have h1 := (mem_filter.mp (hg c₁)).2; have h2 := (mem_filter.mp (hg c₂)).2
                rw [h] at h1; exact h1.symm.trans h2)
              let T : Finset (Fin (r * m)) := Finset.univ.image g
              have hTcard : T.card = e := by
                rw [Finset.card_image_of_injective _ hginj, Finset.card_univ, Fintype.card_coe, hCcard]
              have hTinj : Set.InjOn π (T : Set _) := fun d₁ hd1 d₂ hd2 hp => by
                rcases mem_image.mp hd1 with ⟨c₁, _, rfl⟩
                rcases mem_image.mp hd2 with ⟨c₂, _, rfl⟩
                rw [(mem_filter.mp (hg c₁)).2, (mem_filter.mp (hg c₂)).2] at hp
                rw [show c₁ = c₂ from Subtype.ext hp]
              have hTimg : T.image π = C := by
                ext c; simp only [T, mem_image, mem_univ, true_and]; constructor
                · rintro ⟨_, ⟨c', rfl⟩, rfl⟩; rw [(mem_filter.mp (hg c')).2]; exact c'.2
                · intro hc; exact ⟨g ⟨c, hc⟩, ⟨⟨c, hc⟩, rfl⟩, (mem_filter.mp (hg ⟨c, hc⟩)).2⟩
              refine ⟨T, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hTcard⟩, hTinj, hTimg⟩, ?_⟩
              funext c
              have ex : ∃ d ∈ T, π d = c.1 := ⟨g c, mem_image.mpr ⟨c, mem_univ c, rfl⟩, (mem_filter.mp (hg c)).2⟩
              rw [dif_pos ex]
              exact hTinj (Classical.choose_spec ex).1 (mem_image.mpr ⟨c, mem_univ c, rfl⟩)
                ((Classical.choose_spec ex).2.trans (mem_filter.mp (hg c)).2.symm)
          rw [hbij, Fintype.card_piFinset]
          have hcard_c : ∀ c : C, (Ccls c.1).card = r := fun c => hbal c.1
          simp only [hcard_c, Finset.prod_const, Finset.card_univ, Fintype.card_coe, hCcard]
        have hdisj : (((Finset.univ : Finset (Fin m)).powersetCard e) : Set _).PairwiseDisjoint
            (fun C => ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
              (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)) := by
          intro C₁ _ C₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro T h1 h2
          exact hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)
        have hun : ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m)))) =
            ((Finset.univ : Finset (Fin m)).powersetCard e).biUnion
              (fun C => ((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter
                (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))) ∧ T.image π = C)) := by
          ext T; simp only [mem_filter, mem_biUnion, mem_powersetCard, subset_univ, true_and]
          constructor
          · rintro ⟨hTc, hTi⟩
            exact ⟨T.image π, by rw [Finset.card_image_of_injOn hTi, hTc], hTc, hTi, rfl⟩
          · rintro ⟨_, _, hTc, hTi, _⟩; exact ⟨hTc, hTi⟩
        rw [hun, Finset.card_biUnion hdisj, Finset.sum_congr rfl hpart_C,
            Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      calc GoodPairs.card
          = ∑ π ∈ Parts, (((Finset.univ : Finset (Fin (r * m))).powersetCard e).filter (fun T : Finset (Fin (r * m)) => Set.InjOn π (T : Set (Fin (r * m))))).card := by
            simp only [GoodPairs, Finset.card_filter, Finset.sum_product]
        _ = ∑ _π ∈ Parts, m.choose e * r ^ e := Finset.sum_congr rfl hfix
        _ = Parts.card * (m.choose e * r ^ e) := by simp
    have hconst : ∀ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
        (Parts.filter (fun π => Set.InjOn π (T : Set _))).card =
        (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
      intro T hT
      have hTcard : T.card = e := (mem_powersetCard.mp hT).2
      have hSc_card : (Finset.univ \ S).card = (Finset.univ \ T).card := by
        have h1 := Finset.card_sdiff_add_card_eq_card (subset_univ S)
        have h2 := Finset.card_sdiff_add_card_eq_card (subset_univ T)
        omega
      let eST : S ≃ T := Fintype.equivOfCardEq (by simp [hS, hTcard])
      let eRest : (↑(Finset.univ \ S) : Type) ≃ (↑(Finset.univ \ T) : Type) :=
        Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hSc_card])
      let σ : Equiv.Perm (Fin (r * m)) := {
        toFun := fun x => if hx : x ∈ S then (eST ⟨x, hx⟩).1 else (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
        invFun := fun y => if hy : y ∈ T then (eST.symm ⟨y, hy⟩).1 else (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · dsimp only; rw [dif_pos hx, dif_pos (eST ⟨x, hx⟩).2]; simp
          · dsimp only; rw [dif_neg hx, dif_neg (mem_sdiff.mp (eRest ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2]; simp
        right_inv := fun y => by
          by_cases hy : y ∈ T
          · dsimp only; rw [dif_pos hy, dif_pos (eST.symm ⟨y, hy⟩).2]; simp
          · dsimp only; rw [dif_neg hy, dif_neg (mem_sdiff.mp (eRest.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2]; simp
      }
      have hσS : ∀ x ∈ S, σ x ∈ T := fun x hx => by dsimp [σ]; rw [dif_pos hx]; exact (eST ⟨x, hx⟩).2
      have hσT : ∀ y ∈ T, σ.symm y ∈ S := fun y hy => by dsimp [σ]; rw [dif_pos hy]; exact (eST.symm ⟨y, hy⟩).2
      refine Finset.card_bij (fun π _ => π ∘ σ) ?_ ?_ ?_
      · intro π hπ; rcases mem_filter.mp hπ with ⟨hπP, hπInj⟩
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, fun x₁ hx₁ x₂ hx₂ heq =>
          σ.injective (hπInj (hσS x₁ hx₁) (hσS x₂ hx₂) heq)⟩
        exact (Finset.card_bij (fun x _ => σ x)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => σ.injective h)
          (fun y hy => ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hy).2⟩, by simp⟩)).trans
          ((mem_filter.mp hπP).2 col)
      · intro π₁ _ π₂ _ heq; funext y; simpa [Function.comp] using congrFun heq (σ.symm y)
      · intro π' hπ'; rcases mem_filter.mp hπ' with ⟨hπ'P, hπ'Inj⟩
        refine ⟨π' ∘ σ.symm, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, fun y₁ hy₁ y₂ hy₂ heq =>
          σ.symm.injective (hπ'Inj (hσT y₁ hy₁) (hσT y₂ hy₂) heq)⟩, by funext x; simp [Function.comp]⟩
        exact (Finset.card_bij (fun y _ => σ.symm y)
          (fun y hy => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩)
          (fun _ _ _ _ h => σ.symm.injective h)
          (fun x hx => ⟨σ x, mem_filter.mpr ⟨mem_univ _, by simpa [Function.comp] using (mem_filter.mp hx).2⟩, by simp⟩)).trans
          ((mem_filter.mp hπ'P).2 col)
    have hLHS : GoodPairs.card =
        (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
      calc GoodPairs.card
          = ∑ T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
              (Parts.filter (fun π => Set.InjOn π (T : Set _))).card := by
            simp only [GoodPairs, Finset.card_filter, Finset.sum_product_right]
        _ = ∑ _T ∈ (Finset.univ : Finset (Fin (r * m))).powersetCard e,
              (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := Finset.sum_congr rfl hconst
        _ = (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (S : Set _))).card := by
            simp [Finset.card_powersetCard, Fintype.card_fin]
    exact hLHS.symm.trans hRHS
  let badEdgeSets (π : Fin (r * m) → Fin m) : Finset (Finset (Sym2 (ZMod N))) :=
    Uedges.filter (fun E => Set.InjOn π (edgeDistSet E : Set (Fin (r * m))))
  have hsum_bad : (r * m).choose e * (∑ π ∈ Parts, (badEdgeSets π).card) =
      Uedges.card * (Parts.card * (m.choose e * r ^ e)) := by
    have hswap : ∑ π ∈ Parts, (badEdgeSets π).card =
        ∑ E ∈ Uedges, (Parts.filter (fun π => Set.InjOn π (edgeDistSet E : Set _))).card := by
      simp only [badEdgeSets, Finset.card_filter]; exact Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    calc ∑ E ∈ Uedges, (r * m).choose e * (Parts.filter (fun π => Set.InjOn π (edgeDistSet E : Set _))).card
        = ∑ _E ∈ Uedges, Parts.card * (m.choose e * r ^ e) :=
          Finset.sum_congr rfl fun E hE => hcount_S (edgeDistSet E) (hED_card E hE)
      _ = Uedges.card * (Parts.card * (m.choose e * r ^ e)) := by simp
  have hbad_ge : ∀ π : Fin (r * m) → Fin m, (badEdgeSets π).Nonempty → 2 * N ≤ (badEdgeSets π).card := by
    intro π ⟨E₀, hE₀⟩
    rcases mem_filter.mp hE₀ with ⟨hE₀_U, hE₀_inj⟩
    rcases mem_image.mp hE₀_U with ⟨f₀, hf₀, rfl⟩
    have hd₀ := (mem_filter.mp hf₀).2
    let orb : Finset (Finset (Sym2 (ZMod N))) :=
      (Finset.univ : Finset (Bool × ZMod N)).image (fun g => (embedEdges H f₀).image (Sym2.map (dihedralAct N g)))
    have horb_card : orb.card = 2 * N := by
      have hinj : Function.Injective (fun g : Bool × ZMod N => (embedEdges H f₀).image (Sym2.map (dihedralAct N g))) := by
        intro g₁ g₂ hEq; dsimp only at hEq
        let dihedralInv : Bool × ZMod N → Bool × ZMod N
          | (false, a) => (false, -a)
          | (true, a) => (true, a)
        have hg1i : ∀ x : ZMod N, dihedralAct N (dihedralInv g₁) (dihedralAct N g₁ x) = x := by
          intro x; rcases g₁ with ⟨b, a⟩; cases b <;> (dsimp [dihedralInv, dihedralAct]; ring)
        have hinv2 : ∀ y : ZMod N, dihedralAct N g₁ (dihedralAct N (dihedralInv g₁) y) = y := by
          intro y; rcases g₁ with ⟨b, a⟩; cases b <;> (dsimp [dihedralInv, dihedralAct]; ring)
        have hcomp : ∀ h₁ h₂ : Bool × ZMod N, ∃ h : Bool × ZMod N,
            ∀ x : ZMod N, dihedralAct N h x = dihedralAct N h₁ (dihedralAct N h₂ x) := by
          rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩; cases b₁ <;> cases b₂
          · exact ⟨(false, a₂ + a₁), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(true, a₂ + a₁), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(true, a₁ - a₂), fun x => by dsimp [dihedralAct]; ring⟩
          · exact ⟨(false, a₁ - a₂), fun x => by dsimp [dihedralAct]; ring⟩
        let g1i := dihedralInv g₁
        rcases hcomp g1i g₂ with ⟨g', hg'⟩
        have hstab_g : (embedEdges H f₀).image (Sym2.map (dihedralAct N g')) = embedEdges H f₀ := by
          have h1 : ((embedEdges H f₀).image (Sym2.map (dihedralAct N g₁))).image (Sym2.map (dihedralAct N g1i)) =
              embedEdges H f₀ := by
            rw [Finset.image_image]
            calc (embedEdges H f₀).image (Sym2.map (dihedralAct N g1i) ∘ Sym2.map (dihedralAct N g₁))
                = (embedEdges H f₀).image id := Finset.image_congr fun ed _ => by
                    induction ed using Sym2.ind with | _ x y => simp [g1i, hg1i]
              _ = embedEdges H f₀ := Finset.image_id
          have h2 : ((embedEdges H f₀).image (Sym2.map (dihedralAct N g₂))).image (Sym2.map (dihedralAct N g1i)) =
              (embedEdges H f₀).image (Sym2.map (dihedralAct N g')) := by
            rw [Finset.image_image]
            exact Finset.image_congr fun ed _ => by induction ed using Sym2.ind with | _ x y => simp [hg']
          rw [hEq] at h1; exact h2.symm.trans h1
        have hg_id := dihedral_stabilizer_trivial_sub he hem H hΔ f₀ hcard_E hd₀ g' hstab_g
        have hfun : ∀ x : ZMod N, dihedralAct N g₁ x = dihedralAct N g₂ x := fun x => by
          have hstep : dihedralAct N g1i (dihedralAct N g₂ x) = x := by
            rw [← hg' x, hg_id]; simp [dihedralAct]
          have := congrArg (dihedralAct N g₁) hstep; rw [hinv2] at this; exact this.symm
        have h0 := hfun 0; have h1 := hfun 1
        cases g₁ with | mk b₁ a₁ => cases g₂ with | mk b₂ a₂ =>
        cases b₁ <;> cases b₂
        · dsimp [dihedralAct] at h0; exact Prod.ext rfl (by simpa using h0)
        · exfalso; dsimp [dihedralAct] at h0 h1
          have h2 : (2 : ZMod N) = 0 := by linear_combination h1 - h0
          have h2val := congrArg ZMod.val h2
          rw [ZMod.val_zero, show (2 : ZMod N).val = 2 from ZMod.val_natCast_of_lt (by dsimp [N]; have := Nat.mul_pos hr hm; rw [mul_assoc]; omega)] at h2val
          omega
        · exfalso; dsimp [dihedralAct] at h0 h1
          have h2 : (2 : ZMod N) = 0 := by linear_combination h0 - h1
          have h2val := congrArg ZMod.val h2
          rw [ZMod.val_zero, show (2 : ZMod N).val = 2 from ZMod.val_natCast_of_lt (by dsimp [N]; have := Nat.mul_pos hr hm; rw [mul_assoc]; omega)] at h2val
          omega
        · dsimp [dihedralAct] at h0; exact Prod.ext rfl (by simpa using h0)
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, ZMod.card]; simp
    have horb_sub : orb ⊆ badEdgeSets π := by
      intro E hE; rcases mem_image.mp hE with ⟨g, _, rfl⟩
      let fg : Fin k → ZMod N := dihedralAct N g ∘ f₀
      have hfg_dist : isDistDist H fg := ⟨(dihedralAct_injective N g).comp hd₀.1,
        fun u₁ v₁ u₂ v₂ h1 h2 hdeq => hd₀.2 u₁ v₁ u₂ v₂ h1 h2 (by
          change absDist r m (dihedralAct N g (f₀ u₁)) (dihedralAct N g (f₀ v₁)) =
                 absDist r m (dihedralAct N g (f₀ u₂)) (dihedralAct N g (f₀ v₂)) at hdeq
          rwa [absDist_dihedralAct, absDist_dihedralAct] at hdeq)⟩
      have hfg_E : embedEdges H fg = (embedEdges H f₀).image (Sym2.map (dihedralAct N g)) := by
        simp only [embedEdges, Finset.image_image]
        exact Finset.image_congr fun ed _ => by induction ed using Sym2.ind with | _ u v => rfl
      have hdist_eq : edgeDistSet (embedEdges H fg) = edgeDistSet (embedEdges H f₀) := by
        ext d; simp only [edgeDistSet, mem_filter, mem_univ, true_and]
        have hd_map : ∀ ed : Sym2 (ZMod N),
            absDist r m (Sym2.map (dihedralAct N g) ed).out.1 (Sym2.map (dihedralAct N g) ed).out.2 =
            absDist r m ed.out.1 ed.out.2 := fun ed => by
          induction ed using Sym2.ind with | _ x y =>
            have h1 : absDist r m (Sym2.map (dihedralAct N g) s(x, y)).out.1
                (Sym2.map (dihedralAct N g) s(x, y)).out.2 = absDist r m x y := by
              have ho : s((Sym2.map (dihedralAct N g) s(x, y)).out.1, (Sym2.map (dihedralAct N g) s(x, y)).out.2) =
                  s(dihedralAct N g x, dihedralAct N g y) := Quot.out_eq _
              rcases Sym2.eq_iff.mp ho with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb, absDist_dihedralAct]; rw [ha, hb, absDist_symm, absDist_dihedralAct]]
            have h2 : absDist r m s(x, y).out.1 s(x, y).out.2 = absDist r m x y := by
              have ho2 : s(s(x, y).out.1, s(x, y).out.2) = s(x, y) := Quot.out_eq _
              rcases Sym2.eq_iff.mp ho2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> [rw [ha, hb]; rw [ha, hb, absDist_symm]]
            rw [h1, h2]
        constructor
        · rintro ⟨ed, hed, hde⟩; rw [hfg_E] at hed; rcases mem_image.mp hed with ⟨e', he', rfl⟩
          exact ⟨e', he', by rwa [hd_map] at hde⟩
        · rintro ⟨e', he', hde⟩
          exact ⟨Sym2.map (dihedralAct N g) e', by rw [hfg_E]; exact mem_image.mpr ⟨e', he', rfl⟩,
            by rwa [hd_map]⟩
      rw [← hfg_E]
      exact mem_filter.mpr ⟨mem_image.mpr ⟨fg, mem_filter.mpr ⟨mem_univ _, hfg_dist⟩, rfl⟩, by rwa [hdist_eq]⟩
    exact horb_card ▸ Finset.card_le_card horb_sub
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm π hπ) H)
  have hBad_ne : ∀ π ∈ Bad, (badEdgeSets π).Nonempty := by
    intro π hπ
    rcases (mem_filter.mp hπ).2 with ⟨hπb, f, hrain⟩
    let fZ : Fin k → ZMod N := fun i => ((f i).val : ZMod N)
    have hfZ_dist : isDistDist H fZ := ⟨fun i j hij => f.injective (Fin.ext (by
        have := congrArg ZMod.val hij
        rwa [ZMod.val_natCast_of_lt (f i).isLt, ZMod.val_natCast_of_lt (f j).isLt] at this)),
      fun u₁ v₁ u₂ v₂ h1 h2 hdeq => hrain h1 h2 (by
        have hne1 : fZ u₁ ≠ fZ v₁ := fun h => H.ne_of_adj h1 (f.injective (Fin.ext (by
          have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f u₁).isLt, ZMod.val_natCast_of_lt (f v₁).isLt] at this)))
        have hne2 : fZ u₂ ≠ fZ v₂ := fun h => H.ne_of_adj h2 (f.injective (Fin.ext (by
          have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f u₂).isLt, ZMod.val_natCast_of_lt (f v₂).isLt] at this)))
        have hc1 : 0 < absDist r m (fZ u₁) (fZ v₁) ∧ absDist r m (fZ u₁) (fZ v₁) ≤ r * m :=
          ⟨Nat.pos_of_ne_zero fun h => hne1 ((absDist_eq_zero_iff _ _).mp h), absDist_le_rm _ _⟩
        have hc2 : 0 < absDist r m (fZ u₂) (fZ v₂) ∧ absDist r m (fZ u₂) (fZ v₂) ≤ r * m :=
          ⟨Nat.pos_of_ne_zero fun h => hne2 ((absDist_eq_zero_iff _ _).mp h), absDist_le_rm _ _⟩
        change (if h : _ then π ⟨absDist r m (fZ u₁) (fZ v₁) - 1, _⟩ else _) =
               (if h : _ then π ⟨absDist r m (fZ u₂) (fZ v₂) - 1, _⟩ else _)
        rw [dif_pos hc1, dif_pos hc2, show (⟨absDist r m (fZ u₁) (fZ v₁) - 1, by omega⟩ : Fin (r * m)) =
          ⟨absDist r m (fZ u₂) (fZ v₂) - 1, by omega⟩ from Fin.ext (by dsimp; rw [hdeq])])⟩
    refine ⟨embedEdges H fZ, mem_filter.mpr ⟨mem_image.mpr ⟨fZ, mem_filter.mpr ⟨mem_univ _, hfZ_dist⟩, rfl⟩, ?_⟩⟩
    intro d₁ hd₁ d₂ hd₂ hπeq
    rcases (mem_filter.mp hd₁).2 with ⟨e₁, he₁, hde₁⟩
    rcases (mem_filter.mp hd₂).2 with ⟨e₂, he₂, hde₂⟩
    rcases mem_image.mp he₁ with ⟨a1, ha1, ha1_eq⟩
    rcases mem_image.mp he₂ with ⟨a2, ha2, ha2_eq⟩
    induction a1 using Sym2.ind with | _ u1 v1 =>
    induction a2 using Sym2.ind with | _ u2 v2 =>
      have hd1' : absDist r m (fZ u1) (fZ v1) = d₁.val + 1 := by
        have ho : s(e₁.out.1, e₁.out.2) = s(fZ u1, fZ v1) := (Quot.out_eq e₁).trans ha1_eq.symm
        rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩ <;> [rw [x, y] at hde₁; rw [x, y, absDist_symm] at hde₁] <;> exact hde₁
      have hd2' : absDist r m (fZ u2) (fZ v2) = d₂.val + 1 := by
        have ho : s(e₂.out.1, e₂.out.2) = s(fZ u2, fZ v2) := (Quot.out_eq e₂).trans ha2_eq.symm
        rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩ <;> [rw [x, y] at hde₂; rw [x, y, absDist_symm] at hde₂] <;> exact hde₂
      have hc1 : 0 < absDist r m (fZ u1) (fZ v1) ∧ absDist r m (fZ u1) (fZ v1) ≤ r * m := ⟨by omega, by have := d₁.isLt; omega⟩
      have hc2 : 0 < absDist r m (fZ u2) (fZ v2) ∧ absDist r m (fZ u2) (fZ v2) ≤ r * m := ⟨by omega, by have := d₂.isLt; omega⟩
      have hcol : (cyclicColoring hm π hπb).color (f u1) (f v1) = (cyclicColoring hm π hπb).color (f u2) (f v2) := by
        change (if h : _ then _ else _) = (if h : _ then _ else _)
        rw [dif_pos hc1, dif_pos hc2, show (⟨absDist r m (fZ u1) (fZ v1) - 1, by omega⟩ : Fin (r * m)) = d₁ from Fin.ext (by dsimp; omega),
            show (⟨absDist r m (fZ u2) (fZ v2) - 1, by omega⟩ : Fin (r * m)) = d₂ from Fin.ext (by dsimp; omega)]
        exact hπeq
      have hsym := hrain (SimpleGraph.mem_edgeFinset.mp ha1) (SimpleGraph.mem_edgeFinset.mp ha2) hcol
      have : absDist r m (fZ u1) (fZ v1) = absDist r m (fZ u2) (fZ v2) := by
        dsimp only at hsym
        rcases Sym2.eq_iff.mp hsym with ⟨x, y⟩ | ⟨x, y⟩ <;> [rw [x, y]; rw [x, y, absDist_symm]]
      exact Fin.ext (by omega)
  have hsum_lb : Bad.card * (2 * N) ≤ ∑ π ∈ Parts, (badEdgeSets π).card := by
    calc Bad.card * (2 * N) = ∑ _π ∈ Bad, (2 * N) := by simp
      _ ≤ ∑ π ∈ Bad, (badEdgeSets π).card := Finset.sum_le_sum fun π hπ => hbad_ge π (hBad_ne π hπ)
      _ ≤ ∑ π ∈ Parts, (badEdgeSets π).card := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hmul1 : (r * m).choose e * (Bad.card * (2 * N)) ≤ Uedges.card * (Parts.card * (m.choose e * r ^ e)) :=
    le_trans (Nat.mul_le_mul_left _ hsum_lb) (le_of_eq hsum_bad)
  have hmul2 : AutSet.card * (r * m).choose e * (Bad.card * (2 * N)) ≤
      AutSet.card * Uedges.card * (Parts.card * (m.choose e * r ^ e)) := by
    have := Nat.mul_le_mul_left AutSet.card hmul1; linarith
  have hmul3 : AutSet.card * Uedges.card ≤ N * (Idist0 (r := r) (m := m) H v₀).card := by
    rw [mul_comm, ← hIdistAll_card]; exact hU_mul_Aut
  have hcomb : N * (Bad.card * (2 * AutSet.card * (r * m).choose e)) ≤
      N * (Parts.card * ((Idist0 (r := r) (m := m) H v₀).card * m.choose e * r ^ e)) := by
    calc N * (Bad.card * (2 * AutSet.card * (r * m).choose e))
        = AutSet.card * (r * m).choose e * (Bad.card * (2 * N)) := by ring
      _ ≤ AutSet.card * Uedges.card * (Parts.card * (m.choose e * r ^ e)) := hmul2
      _ ≤ (N * (Idist0 (r := r) (m := m) H v₀).card) * (Parts.card * (m.choose e * r ^ e)) :=
          Nat.mul_le_mul_right _ hmul3
      _ = N * (Parts.card * ((Idist0 (r := r) (m := m) H v₀).card * m.choose e * r ^ e)) := by ring
  exact Nat.le_of_mul_le_mul_left hcomb (by omega : 0 < N)

/-- **1-Graph Generalized Cyclic `r`-Partition Existence Theorem (`1 ≤ e ≤ m`)**. -/
theorem exists_rainbow_free_cyclic_sub_of_bound {k r m e : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (he : 1 ≤ e) (hem : e ≤ m)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k)
    (hcard_E : H.edgeFinset.card = e)
    (hΔ : ∃ v : Fin k, 2 ≤ (H.neighborFinset v).card)
    (AutSet : Finset (Equiv.Perm (Fin k)))
    (hAut : ∀ σ ∈ AutSet, ∀ u v : Fin k, H.Adj (σ u) (σ v) ↔ H.Adj u v)
    (hbound : (Idist0 (r := r) (m := m) H v₀).card * m.choose e * r ^ e < 2 * AutSet.card * (r * m).choose e) :
    ∃ c : BalancedColoring (2 * r * m + 1) m (2 * r), ¬ HasRainbow c H := by
  classical
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm hr
  have hbad := card_badParts_cyclic_le' hm hr he hem H v₀ hcard_E hΔ AutSet hAut
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm π hπ) H)
  have hlt : Bad.card < Parts.card := by
    by_contra hge; push Not at hge
    have : Parts.card * (2 * AutSet.card * (r * m).choose e) ≤
        Parts.card * ((Idist0 (r := r) (m := m) H v₀).card * m.choose e * r ^ e) :=
      le_trans (Nat.mul_le_mul_right _ hge) hbad
    have := Nat.le_of_mul_le_mul_left this hPpos
    omega
  have hgood_pos : 0 < (Parts \ Bad).card := by
    have hsub : Bad ⊆ Parts := Finset.filter_subset _ Parts
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rcases Finset.card_pos.mp hgood_pos with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  refine ⟨cyclicColoring hm π (mem_filter.mp hπP).2, fun hr' => hπnB (mem_filter.mpr ⟨hπP, (mem_filter.mp hπP).2, hr'⟩)⟩

/-- **2-Graph Union-Bound Cyclic `r`-Partition Existence Theorem** (for `K_{a,b}` & `K_{a,b}/e`)! -/
theorem exists_rainbow_free_cyclic_two_of_bound {k₁ k₂ r m e₁ e₂ : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (he₁ : 1 ≤ e₁) (hem₁ : e₁ ≤ m) (he₂ : 1 ≤ e₂) (hem₂ : e₂ ≤ m)
    (H₁ : SimpleGraph (Fin k₁)) [DecidableRel H₁.Adj] (v₁ : Fin k₁)
    (H₂ : SimpleGraph (Fin k₂)) [DecidableRel H₂.Adj] (v₂ : Fin k₂)
    (hE₁ : H₁.edgeFinset.card = e₁) (hE₂ : H₂.edgeFinset.card = e₂)
    (hΔ₁ : ∃ v : Fin k₁, 2 ≤ (H₁.neighborFinset v).card)
    (hΔ₂ : ∃ v : Fin k₂, 2 ≤ (H₂.neighborFinset v).card)
    (Aut₁ : Finset (Equiv.Perm (Fin k₁))) (hAut₁ : ∀ σ ∈ Aut₁, ∀ u v : Fin k₁, H₁.Adj (σ u) (σ v) ↔ H₁.Adj u v)
    (Aut₂ : Finset (Equiv.Perm (Fin k₂))) (hAut₂ : ∀ σ ∈ Aut₂, ∀ u v : Fin k₂, H₂.Adj (σ u) (σ v) ↔ H₂.Adj u v)
    (hbound :
      ((Idist0 (r := r) (m := m) H₁ v₁).card * m.choose e₁ * r ^ e₁) * (2 * Aut₂.card * (r * m).choose e₂) +
      ((Idist0 (r := r) (m := m) H₂ v₂).card * m.choose e₂ * r ^ e₂) * (2 * Aut₁.card * (r * m).choose e₁) <
      (2 * Aut₁.card * (r * m).choose e₁) * (2 * Aut₂.card * (r * m).choose e₂)) :
    ∃ c : BalancedColoring (2 * r * m + 1) m (2 * r), ¬ HasRainbow c H₁ ∧ ¬ HasRainbow c H₂ := by
  classical
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm hr
  have hb1 := card_badParts_cyclic_le' hm hr he₁ hem₁ H₁ v₁ hE₁ hΔ₁ Aut₁ hAut₁
  have hb2 := card_badParts_cyclic_le' hm hr he₂ hem₂ H₂ v₂ hE₂ hΔ₂ Aut₂ hAut₂
  let Bad₁ := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm π hπ) H₁)
  let Bad₂ := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm π hπ) H₂)
  set D₁ := 2 * Aut₁.card * (r * m).choose e₁
  set D₂ := 2 * Aut₂.card * (r * m).choose e₂
  set N₁ := (Idist0 (r := r) (m := m) H₁ v₁).card * m.choose e₁ * r ^ e₁
  set N₂ := (Idist0 (r := r) (m := m) H₂ v₂).card * m.choose e₂ * r ^ e₂
  have hlt : Bad₁.card + Bad₂.card < Parts.card := by
    by_contra hge; push Not at hge
    have hmul_sum : Parts.card * (D₁ * D₂) ≤ (Bad₁.card + Bad₂.card) * (D₁ * D₂) :=
      Nat.mul_le_mul_right _ hge
    have h1 : Bad₁.card * (D₁ * D₂) ≤ Parts.card * (N₁ * D₂) := by
      calc Bad₁.card * (D₁ * D₂) = (Bad₁.card * D₁) * D₂ := by ring
        _ ≤ (Parts.card * N₁) * D₂ := Nat.mul_le_mul_right _ hb1
        _ = Parts.card * (N₁ * D₂) := by ring
    have h2 : Bad₂.card * (D₁ * D₂) ≤ Parts.card * (N₂ * D₁) := by
      calc Bad₂.card * (D₁ * D₂) = (Bad₂.card * D₂) * D₁ := by ring
        _ ≤ (Parts.card * N₂) * D₁ := Nat.mul_le_mul_right _ hb2
        _ = Parts.card * (N₂ * D₁) := by ring
    have hcomb : Parts.card * (D₁ * D₂) ≤ Parts.card * (N₁ * D₂ + N₂ * D₁) := by
      calc Parts.card * (D₁ * D₂) ≤ (Bad₁.card + Bad₂.card) * (D₁ * D₂) := hmul_sum
        _ = Bad₁.card * (D₁ * D₂) + Bad₂.card * (D₁ * D₂) := by ring
        _ ≤ Parts.card * (N₁ * D₂) + Parts.card * (N₂ * D₁) := Nat.add_le_add h1 h2
        _ = Parts.card * (N₁ * D₂ + N₂ * D₁) := by ring
    have := Nat.le_of_mul_le_mul_left hcomb hPpos
    omega
  have hun_le : (Bad₁ ∪ Bad₂).card < Parts.card := lt_of_le_of_lt (Finset.card_union_le _ _) hlt
  have hgood_pos : 0 < (Parts \ (Bad₁ ∪ Bad₂)).card := by
    have hsub : Bad₁ ∪ Bad₂ ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rcases Finset.card_pos.mp hgood_pos with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  refine ⟨cyclicColoring hm π hπb,
    fun h1 => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, h1⟩)),
    fun h2 => hπnB (mem_union_right _ (mem_filter.mpr ⟨hπP, hπb, h2⟩))⟩

/-- Universal trivial bound `|Idist0 H v₀| ≤ (2 * r * m) ^ (k - 1)` (injective embeddings rooted at `0`). -/
lemma card_Idist0_le_pow {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (v₀ : Fin k) :
    (Idist0 (r := r) (m := m) H v₀).card ≤ (2 * r * m) ^ (k - 1) := by
  classical
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  exact le_trans (by
    refine Finset.card_le_card_of_injOn (fun f => fun u : {x : Fin k // x ≠ v₀} => f u.1)
      (fun f hf => by
        rw [Finset.mem_coe, Fintype.mem_piFinset]
        exact fun u => mem_erase.mpr ⟨fun e => u.2 ((mem_filter.mp hf).2.2.1 (e.trans (mem_filter.mp hf).2.1.symm)), mem_univ _⟩)
      (fun f₁ h1 f₂ h2 heq => by
        funext u; by_cases hu : u = v₀
        · subst hu; exact (mem_filter.mp h1).2.1.trans (mem_filter.mp h2).2.1.symm
        · exact congrFun heq ⟨u, hu⟩)) (by
    rw [Fintype.card_piFinset]
    simp only [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card,
               Finset.prod_const, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    exact le_of_eq (by simp))

end GeneralizedDN

/-- Exact binomial step for `r = 5`: `23 * C(5m, m) ≤ 2 * C(5(m+1), m+1)` for all `m ≥ 20`.
(Limit ratio is `5^5 / 4^4 = 3125/256 ≈ 12.207 > 23/2 = 11.5`!) -/
lemma choose_5m_step (m : ℕ) (hm : 20 ≤ m) :
    23 * (5 * m).choose m ≤ 2 * (5 * (m + 1)).choose (m + 1) := by
  have h1 : (5 * (m + 1)).choose (m + 1) * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) =
      (5 * m).choose m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
    have hstep1 : (5 * m + 1).choose m * (4 * m + 1) = (5 * m).choose m * (5 * m + 1) := by
      have := Nat.choose_succ_right_eq (5 * m + 1) m
      have := Nat.choose_mul_succ_eq (5 * m) m
      have hsub := Nat.choose_succ_right_eq (5 * m) (4 * m)
      have hs1 := Nat.choose_symm (show m ≤ 5 * m by omega)
      have hs2 := Nat.choose_symm (show m ≤ 5 * m + 1 by omega)
      rw [show 5 * m - m = 4 * m by omega] at hs1
      rw [show 5 * m + 1 - m = 4 * m + 1 by omega] at hs2
      rw [← hs1, ← hs2]; exact (Nat.choose_succ_right_eq (5 * m) (4 * m)).symm |> fun _ => by
        have h := Nat.add_one_mul_choose_eq (5 * m) (4 * m)
        linarith
    have hstep2 : (5 * m + 2).choose m * (4 * m + 2) = (5 * m + 1).choose m * (5 * m + 2) := by
      have hs1 := Nat.choose_symm (show m ≤ 5 * m + 1 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 5 * m + 2 by omega)
      rw [show 5 * m + 1 - m = 4 * m + 1 by omega] at hs1
      rw [show 5 * m + 2 - m = 4 * m + 2 by omega] at hs2
      rw [← hs1, ← hs2]
      have h := Nat.add_one_mul_choose_eq (5 * m + 1) (4 * m + 1); linarith
    have hstep3 : (5 * m + 3).choose m * (4 * m + 3) = (5 * m + 2).choose m * (5 * m + 3) := by
      have hs1 := Nat.choose_symm (show m ≤ 5 * m + 2 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 5 * m + 3 by omega)
      rw [show 5 * m + 2 - m = 4 * m + 2 by omega] at hs1
      rw [show 5 * m + 3 - m = 4 * m + 3 by omega] at hs2
      rw [← hs1, ← hs2]
      have h := Nat.add_one_mul_choose_eq (5 * m + 2) (4 * m + 2); linarith
    have hstep4 : (5 * m + 4).choose m * (4 * m + 4) = (5 * m + 3).choose m * (5 * m + 4) := by
      have hs1 := Nat.choose_symm (show m ≤ 5 * m + 3 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 5 * m + 4 by omega)
      rw [show 5 * m + 3 - m = 4 * m + 3 by omega] at hs1
      rw [show 5 * m + 4 - m = 4 * m + 4 by omega] at hs2
      rw [← hs1, ← hs2]
      have h := Nat.add_one_mul_choose_eq (5 * m + 3) (4 * m + 3); linarith
    have hstep5 : (5 * m + 5).choose (m + 1) * (m + 1) = (5 * m + 4).choose m * (5 * m + 5) := by
      have h := Nat.add_one_mul_choose_eq (5 * m + 4) m; linarith
    rw [show 5 * (m + 1) = 5 * m + 5 by ring]
    calc (5 * m + 5).choose (m + 1) * ((m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1))
        = ((5 * m + 5).choose (m + 1) * (m + 1)) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) := by ring
      _ = ((5 * m + 4).choose m * (4 * m + 4)) * (5 * m + 5) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) := by rw [hstep5]; ring
      _ = ((5 * m + 3).choose m * (4 * m + 3)) * (5 * m + 5) * (5 * m + 4) * (4 * m + 2) * (4 * m + 1) := by rw [hstep4]; ring
      _ = ((5 * m + 2).choose m * (4 * m + 2)) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (4 * m + 1) := by rw [hstep3]; ring
      _ = ((5 * m + 1).choose m * (4 * m + 1)) * (5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) := by rw [hstep2]; ring
      _ = (5 * m).choose m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by rw [hstep1]; ring
  set D := (m + 1) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hpoly : 23 * D ≤ 2 * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1)) := by
    dsimp [D]; zify; nlinarith [pow_nonneg (show (0 : ℤ) ≤ m - 20 by omega) 2,
      pow_nonneg (show (0 : ℤ) ≤ m - 20 by omega) 3,
      pow_nonneg (show (0 : ℤ) ≤ m - 20 by omega) 4]
  have hmul : (23 * (5 * m).choose m) * D ≤ (2 * (5 * (m + 1)).choose (m + 1)) * D := by
    calc (23 * (5 * m).choose m) * D = (5 * m).choose m * (23 * D) := by ring
      _ ≤ (5 * m).choose m * (2 * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) :=
          Nat.mul_le_mul_left _ hpoly
      _ = 2 * ((5 * m).choose m * ((5 * m + 5) * (5 * m + 4) * (5 * m + 3) * (5 * m + 2) * (5 * m + 1))) := by ring
      _ = 2 * ((5 * (m + 1)).choose (m + 1) * D) := by rw [h1]
      _ = (2 * (5 * (m + 1)).choose (m + 1)) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hDpos

/-! ### Section 1: `𝔽_2^d` Eulerian 2-Percolating + `e(C) ∈ {2^d - 2, 2^d - 3}` Projective Holes -/

/-- A finite simple graph `H` is Eulerian if every vertex has even degree. -/
def IsEulerian {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] : Prop :=
  ∀ v : Fin k, Even (H.degree v)

/-- Property that every rainbow copy of every Eulerian 2-percolating graph in `c`
has XOR-sum `0` over its edge colors (identifying `col` with `col.val + 1`). -/
def Eulerian2PercXorZero {n d t : ℕ} (c : BalancedColoring n (2 ^ d - 1) t) : Prop :=
  ∀ (k : ℕ) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj],
    IsEulerian H → IsTwoPercolating H →
    ∀ (f : Fin k ↪ Fin n), IsRainbowEmbedding c H f →
    H.edgeFinset.fold natXor 0
      (Sym2.lift ⟨fun u v => (c.color (f u) (f v)).val + 1,
        fun u v => by dsimp only; rw [c.symm]⟩) = 0

/-- Helper: folding `natXor` over any loopless edge set `E` with weight `u~v ↦ f u ^^^ f v`
equals the XOR of `f v` over all vertices `v` of odd incident degree in `E`. -/
private lemma fold_natXor_edges_eq_odd_verts {k : ℕ} (g : Fin k → ℕ)
    (E : Finset (Sym2 (Fin k))) (hloopless : ∀ e ∈ E, ¬ e.IsDiag) :
    E.fold natXor 0 (Sym2.lift ⟨fun u v => g u ^^^ g v, fun _ _ => Nat.xor_comm _ _⟩) =
    Finset.univ.fold natXor 0 (fun v : Fin k => if Odd (E.filter (fun e => v ∈ e)).card then g v else 0) := by
  induction E using Finset.induction_on with
  | empty =>
    have h0 : ∀ v : Fin k, (if Odd ((∅ : Finset (Sym2 (Fin k))).filter (fun e => v ∈ e)).card then g v else 0) = 0 := by
      intro v; simp
    simp only [Finset.fold_empty]
    have hzero : ∀ (s : Finset (Fin k)), s.fold natXor 0 (fun _ => 0) = 0 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | @insert x t hxt iht => rw [Finset.fold_insert hxt, iht]; rfl
    rw [Finset.fold_congr (fun v _ => h0 v), hzero]
  | @insert e s hes ih =>
    have hnd : ¬ e.IsDiag := hloopless e (mem_insert_self e s)
    have hls : ∀ e' ∈ s, ¬ e'.IsDiag := fun e' he' => hloopless e' (mem_insert_of_mem he')
    rw [Finset.fold_insert hes, ih hls]
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using hnd
      have hflip : ∀ w : Fin k,
          (if Odd ((insert s(u, v) s).filter (fun e' => w ∈ e')).card then g w else 0) =
          natXor (if w = u ∨ w = v then g w else 0)
                 (if Odd (s.filter (fun e' => w ∈ e')).card then g w else 0) := by
        intro w
        by_cases hw : w = u ∨ w = v
        · have hmem : w ∈ s(u, v) := by
            rcases hw with rfl | rfl <;> simp
          have hnm : s(u, v) ∉ s.filter (fun e' => w ∈ e') := fun h => hes (mem_filter.mp h).1
          have hfeq : (insert s(u, v) s).filter (fun e' => w ∈ e') = insert s(u, v) (s.filter (fun e' => w ∈ e')) := by
            ext x; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hwx⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hxs, hwx⟩
            · rintro (rfl | ⟨hxs, hwx⟩)
              · exact ⟨Or.inl rfl, hmem⟩
              · exact ⟨Or.inr hxs, hwx⟩
          rw [hfeq, Finset.card_insert_of_notMem hnm, if_pos hw]
          by_cases hodd : Odd (s.filter (fun e' => w ∈ e')).card
          · have hev : ¬ Odd ((s.filter (fun e' => w ∈ e')).card + 1) := by
              rw [Nat.odd_iff] at hodd ⊢; omega
            rw [if_neg hev, if_pos hodd]; exact (Nat.xor_self _).symm
          · have ho1 : Odd ((s.filter (fun e' => w ∈ e')).card + 1) := by
              rw [Nat.odd_iff] at hodd ⊢; omega
            rw [if_pos ho1, if_neg hodd]; exact (Nat.xor_zero _).symm
        · have hnm : w ∉ s(u, v) := by
            simp only [Sym2.mem_iff]; exact hw
          have hfeq : (insert s(u, v) s).filter (fun e' => w ∈ e') = s.filter (fun e' => w ∈ e') := by
            ext x; simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨rfl | hxs, hwx⟩
              · exact absurd hwx hnm
              · exact ⟨hxs, hwx⟩
            · rintro ⟨hxs, hwx⟩; exact ⟨Or.inr hxs, hwx⟩
          rw [hfeq, if_neg hw]; exact (Nat.zero_xor _).symm
      have hfold_mul : ∀ (A : Finset (Fin k)) (f1 f2 : Fin k → ℕ),
          A.fold natXor 0 (fun w => natXor (f1 w) (f2 w)) =
          natXor (A.fold natXor 0 f1) (A.fold natXor 0 f2) := by
        intro A f1 f2; induction A using Finset.induction_on with
        | empty => simp [natXor]
        | @insert x t hxt iht =>
          rw [Finset.fold_insert hxt, Finset.fold_insert hxt, Finset.fold_insert hxt, iht]
          dsimp only [natXor]
          apply Nat.eq_of_testBit_eq; intro i
          simp only [Nat.testBit_xor]
          cases Nat.testBit (f1 x) i <;> cases Nat.testBit (f2 x) i <;>
            cases Nat.testBit (t.fold natXor 0 f1) i <;> cases Nat.testBit (t.fold natXor 0 f2) i <;> rfl
      have hpair : (Finset.univ : Finset (Fin k)).fold natXor 0 (fun w => if w = u ∨ w = v then g w else 0) =
          natXor (g u) (g v) := by
        have hzero : ∀ (t : Finset (Fin k)), u ∉ t → v ∉ t →
            t.fold natXor 0 (fun w => if w = u ∨ w = v then g w else 0) = 0 := by
          intro t hut hvt; induction t using Finset.induction_on with
          | empty => simp
          | @insert x t' hxt iht =>
            have hxu : x ≠ u := fun e => hut (e ▸ mem_insert_self x t')
            have hxv : x ≠ v := fun e => hvt (e ▸ mem_insert_self x t')
            rw [Finset.fold_insert hxt, if_neg (by simp [hxu, hxv]),
                iht (fun h => hut (mem_insert_of_mem h)) (fun h => hvt (mem_insert_of_mem h))]
            exact Nat.zero_xor 0
        have hu_mem : u ∈ (Finset.univ : Finset (Fin k)) := mem_univ u
        have hv_mem : v ∈ (Finset.univ : Finset (Fin k)).erase u := mem_erase.mpr ⟨huv.symm, mem_univ v⟩
        rw [← Finset.insert_erase hu_mem, Finset.fold_insert (Finset.notMem_erase u _),
            ← Finset.insert_erase hv_mem, Finset.fold_insert (Finset.notMem_erase v _),
            if_pos (Or.inl rfl), if_pos (Or.inr rfl),
            hzero _ (fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl) (Finset.notMem_erase v _),
            show natXor (g v) 0 = g v from Nat.xor_zero _]
      rw [Finset.fold_congr (fun w _ => hflip w), hfold_mul, hpair]; rfl

/-- `f2XorColoring d hd` satisfies `Eulerian2PercXorZero`! -/
theorem eulerian2PercXorZero_f2XorColoring (d : ℕ) (hd : 2 ≤ d) :
    Eulerian2PercXorZero (f2XorColoring d hd) := by
  intro k H _ hEul _ f _
  have hval : ∀ u v : Fin k, H.Adj u v →
      ((f2XorColoring d hd).color (f u) (f v)).val + 1 = (f u).val ^^^ (f v).val := fun u v huv => by
    have hfne : (f u).val ≠ (f v).val := fun e => H.ne_of_adj huv (f.injective (Fin.ext e))
    dsimp [f2XorColoring, f2ColorFn]; rw [dif_pos hfne]
    have hpos : 0 < (f u).val ^^^ (f v).val :=
      Nat.pos_of_ne_zero fun hz => hfne ((nat_xor_eq_zero_iff _ _).mp hz)
    dsimp; omega
  have hcongr : H.edgeFinset.fold natXor 0
        (Sym2.lift ⟨fun u v => ((f2XorColoring d hd).color (f u) (f v)).val + 1,
          fun u v => by dsimp only; rw [(f2XorColoring d hd).symm]⟩) =
      H.edgeFinset.fold natXor 0
        (Sym2.lift ⟨fun u v => (f u).val ^^^ (f v).val, fun u v => Nat.xor_comm _ _⟩) :=
    Finset.fold_congr fun e he => by
      induction e using Sym2.ind with | _ u v =>
        exact hval u v (SimpleGraph.mem_edgeFinset.mp he)
  rw [hcongr, fold_natXor_edges_eq_odd_verts (fun v => (f v).val) H.edgeFinset
    (fun e he => H.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he))]
  have hall0 : ∀ v : Fin k,
      (if Odd (H.edgeFinset.filter (fun e => v ∈ e)).card then (f v).val else 0) = 0 := by
    intro v
    have hdeg_eq : (H.edgeFinset.filter (fun e => v ∈ e)).card = H.degree v := by
      rw [SimpleGraph.degree]
      refine Finset.card_bij (fun e he =>
        if h : e.out.1 = v then e.out.2 else e.out.1) ?_ ?_ ?_
      · intro e he
        rcases mem_filter.mp he with ⟨heE, hve⟩
        have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
        have hadj : H.Adj e.out.1 e.out.2 := SimpleGraph.mem_edgeFinset.mp (ho ▸ heE)
        rw [← ho, Sym2.mem_iff] at hve
        by_cases h1 : e.out.1 = v
        · rw [dif_pos h1, SimpleGraph.mem_neighborFinset]; rwa [← h1]
        · rw [dif_neg h1, SimpleGraph.mem_neighborFinset]
          have h2 : e.out.2 = v := (hve.resolve_left (Ne.symm h1)).symm
          rw [← h2]; exact hadj.symm
      · intro e₁ h1 e₂ h2 heq
        have hv1 : v ∈ e₁ := (mem_filter.mp h1).2
        have hv2 : v ∈ e₂ := (mem_filter.mp h2).2
        have ho1 : s(e₁.out.1, e₁.out.2) = e₁ := Quot.out_eq e₁
        have ho2 : s(e₂.out.1, e₂.out.2) = e₂ := Quot.out_eq e₂
        have hs1 : e₁ = s(v, if h : e₁.out.1 = v then e₁.out.2 else e₁.out.1) := by
          by_cases h : e₁.out.1 = v
          · rw [dif_pos h, ← h, ho1]
          · rw [dif_neg h]; rw [← ho1, Sym2.mem_iff] at hv1
            have h' : e₁.out.2 = v := (hv1.resolve_left (Ne.symm h)).symm
            rw [← h', Sym2.eq_swap, ho1]
        have hs2 : e₂ = s(v, if h : e₂.out.1 = v then e₂.out.2 else e₂.out.1) := by
          by_cases h : e₂.out.1 = v
          · rw [dif_pos h, ← h, ho2]
          · rw [dif_neg h]; rw [← ho2, Sym2.mem_iff] at hv2
            have h' : e₂.out.2 = v := (hv2.resolve_left (Ne.symm h)).symm
            rw [← h', Sym2.eq_swap, ho2]
        rw [hs1, hs2, heq]
      · intro w hw
        have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
        refine ⟨s(v, w), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, by simp⟩, ?_⟩
        have ho : s(s(v, w).out.1, s(v, w).out.2) = s(v, w) := Quot.out_eq _
        rcases Sym2.eq_iff.mp ho with ⟨x, y⟩ | ⟨x, y⟩
        · rw [dif_pos x, y]
        · rw [dif_neg (by rw [x]; exact H.ne_of_adj hadj.symm), x]
    rw [hdeg_eq, if_neg (by rw [Nat.odd_iff]; rcases hEul v with ⟨q, hq⟩; omega)]
  have hzero : ∀ (s : Finset (Fin k)), s.fold natXor 0 (fun _ => 0) = 0 := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert x t hxt iht => rw [Finset.fold_insert hxt, iht]; rfl
  rw [Finset.fold_congr (fun v _ => hall0 v), hzero]

/-- `Eulerian2PercXorZero` is closed under lexicographic product `lexProd`! -/
theorem eulerian2PercXorZero_lexProd {n₁ n₂ d t₁ t₂ : ℕ}
    (c₁ : BalancedColoring n₁ (2 ^ d - 1) t₁) (c₂ : BalancedColoring n₂ (2 ^ d - 1) t₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : Eulerian2PercXorZero c₁) (h₂ : Eulerian2PercXorZero c₂) :
    Eulerian2PercXorZero (c₁.lexProd c₂ hn₁ hn₂) := by
  intro k H _ hEul hperc f hrain
  let proj₁ (i : Fin k) : Fin n₁ := ⟨(f i).val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ (f i).isLt)⟩
  let proj₂ (i : Fin k) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
  by_cases hinj : Function.Injective proj₁
  · have hrain1 : IsRainbowEmbedding c₁ H ⟨proj₁, hinj⟩ := fun u₁ v₁ u₂ v₂ ha1 ha2 hcol => by
      apply hrain ha1 ha2
      change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
             (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
      rw [if_neg (hinj.ne (H.ne_of_adj ha1)), if_neg (hinj.ne (H.ne_of_adj ha2))]
      exact hcol
    have hcongr : H.edgeFinset.fold natXor 0
          (Sym2.lift ⟨fun u v => ((c₁.lexProd c₂ hn₁ hn₂).color (f u) (f v)).val + 1,
            fun u v => by dsimp only; rw [(c₁.lexProd c₂ hn₁ hn₂).symm]⟩) =
        H.edgeFinset.fold natXor 0
          (Sym2.lift ⟨fun u v => (c₁.color (proj₁ u) (proj₁ v)).val + 1,
            fun u v => by dsimp only; rw [c₁.symm]⟩) :=
      Finset.fold_congr fun e he => by
        induction e using Sym2.ind with | _ u v =>
          change (if proj₁ u = proj₁ v then _ else c₁.color (proj₁ u) (proj₁ v)).val + 1 =
                 (c₁.color (proj₁ u) (proj₁ v)).val + 1
          rw [if_neg (hinj.ne (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)))]
    rw [hcongr]; exact h₁ k H hEul hperc ⟨proj₁, hinj⟩ hrain1
  · unfold Function.Injective at hinj; push Not at hinj
    rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
    let b : Fin n₁ := proj₁ i₁
    let S : Finset (Fin k) := Finset.univ.filter (fun i => proj₁ i = b)
    have hS_ge2 : 2 ≤ S.card := by
      have hsub : ({i₁, i₂} : Finset (Fin k)) ⊆ S := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
      exact (show ({i₁, i₂} : Finset (Fin k)).card = 2 by simp [hi12]) ▸ Finset.card_le_card hsub
    have hclosed : ∀ w ∉ S, (S.filter (H.Adj w)).card ≤ 1 := fun w hw => by
      by_contra hgt; push Not at hgt
      rcases Finset.one_lt_card.mp hgt with ⟨u₁, hu₁, u₂, hu₂, hu12⟩
      rcases mem_filter.mp hu₁ with ⟨hu1S, hadj1⟩
      rcases mem_filter.mp hu₂ with ⟨hu2S, hadj2⟩
      have hpw : proj₁ w ≠ b := fun h => hw (mem_filter.mpr ⟨mem_univ _, h⟩)
      have hcol_eq : (c₁.lexProd c₂ hn₁ hn₂).color (f w) (f u₁) =
                     (c₁.lexProd c₂ hn₁ hn₂).color (f w) (f u₂) := by
        change (if proj₁ w = proj₁ u₁ then _ else c₁.color (proj₁ w) (proj₁ u₁)) =
               (if proj₁ w = proj₁ u₂ then _ else c₁.color (proj₁ w) (proj₁ u₂))
        rw [(mem_filter.mp hu1S).2, (mem_filter.mp hu2S).2, if_neg hpw, if_neg hpw]
      rcases Sym2.eq_iff.mp (hrain hadj1 hadj2 hcol_eq) with ⟨_, hEq⟩ | ⟨hEq, _⟩
      · exact hu12 hEq
      · exact H.ne_of_adj hadj2 hEq
    have hS_univ : S = Finset.univ := hperc S hS_ge2 hclosed
    have hall : ∀ x : Fin k, proj₁ x = b := fun x =>
      (mem_filter.mp (show x ∈ S by rw [hS_univ]; exact mem_univ x)).2
    have hinj2 : Function.Injective proj₂ := fun x y hxy => by
      apply f.injective; apply Fin.ext
      have hd : (f x).val / n₂ = (f y).val / n₂ :=
        (congrArg Fin.val (hall x)).trans (congrArg Fin.val (hall y)).symm
      have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
      have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
      rw [hd, hm] at h1; omega
    have hrain2 : IsRainbowEmbedding c₂ H ⟨proj₂, hinj2⟩ := fun u₁ v₁ u₂ v₂ ha1 ha2 hcol => by
      apply hrain ha1 ha2
      change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
             (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
      rw [if_pos ((hall u₁).trans (hall v₁).symm), if_pos ((hall u₂).trans (hall v₂).symm)]
      exact hcol
    have hcongr : H.edgeFinset.fold natXor 0
          (Sym2.lift ⟨fun u v => ((c₁.lexProd c₂ hn₁ hn₂).color (f u) (f v)).val + 1,
            fun u v => by dsimp only; rw [(c₁.lexProd c₂ hn₁ hn₂).symm]⟩) =
        H.edgeFinset.fold natXor 0
          (Sym2.lift ⟨fun u v => (c₂.color (proj₂ u) (proj₂ v)).val + 1,
            fun u v => by dsimp only; rw [c₂.symm]⟩) :=
      Finset.fold_congr fun e _ => by
        induction e using Sym2.ind with | _ u v =>
          change (if proj₁ u = proj₁ v then c₂.color (proj₂ u) (proj₂ v) else _).val + 1 =
                 (c₂.color (proj₂ u) (proj₂ v)).val + 1
          rw [if_pos ((hall u).trans (hall v).symm)]
    rw [hcongr]; exact h₂ k H hEul hperc ⟨proj₂, hinj2⟩ hrain2

/-- Decomposition of a finite graph `C` into edge-disjoint Eulerian 2-percolating subgraphs. -/
structure Eulerian2PercDecomposition {k : ℕ} (C : SimpleGraph (Fin k)) [DecidableRel C.Adj] where
  q : ℕ
  sz : Fin q → ℕ
  comp : ∀ j : Fin q, SimpleGraph (Fin (sz j))
  dec : ∀ j : Fin q, DecidableRel (comp j).Adj
  euler : ∀ j : Fin q, @IsEulerian (sz j) (comp j) (dec j)
  perc : ∀ j : Fin q, @IsTwoPercolating (sz j) (comp j) (dec j)
  emb : ∀ j : Fin q, Fin (sz j) ↪ Fin k
  adj_map : ∀ j u v, (comp j).Adj u v → C.Adj (emb j u) (emb j v)
  disj : ((Finset.univ : Finset (Fin q)) : Set (Fin q)).PairwiseDisjoint
    (fun j => (@SimpleGraph.edgeFinset (Fin (sz j)) (comp j) (letI := dec j; inferInstance)).image (Sym2.map (emb j)))
  cover : C.edgeFinset = (Finset.univ : Finset (Fin q)).biUnion
    (fun j => (@SimpleGraph.edgeFinset (Fin (sz j)) (comp j) (letI := dec j; inferInstance)).image (Sym2.map (emb j)))

/-- Helper: XOR fold over disjoint union of finite sets equals XOR of folds. -/
private lemma fold_natXor_union_disjoint {α : Type*} [DecidableEq α] (f : α → ℕ)
    (A B : Finset α) (hAB : Disjoint A B) :
    (A ∪ B).fold natXor 0 f = natXor (A.fold natXor 0 f) (B.fold natXor 0 f) := by
  induction A using Finset.induction_on with
  | empty => simp [natXor]
  | @insert x s hxs ih =>
    have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hAB (mem_insert_self x s) h
    have hds : Disjoint s B := Disjoint.mono_left (subset_insert x s) hAB
    rw [Finset.insert_union, Finset.fold_insert (by simp [hxs, hxB]),
        Finset.fold_insert hxs, ih hds]
    exact (Nat.xor_assoc _ _ _).symm

/-- **Extension 1 Core Lemma**: In ANY `BalancedColoring n (2^d - 1) t` (`d ≥ 3`) with
`Eulerian2PercXorZero`, ANY graph `C` admitting an `Eulerian2PercDecomposition` with
`e(C) = 2^d - 2` OR `e(C) = 2^d - 3` has NO rainbow copy! -/
theorem noRainbow_of_eulerian2Perc_decomp {n d t k : ℕ} (hd : 3 ≤ d)
    (c : BalancedColoring n (2 ^ d - 1) t) (hxor : Eulerian2PercXorZero c)
    (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (decomp : Eulerian2PercDecomposition C)
    (hcard : C.edgeFinset.card = 2 ^ d - 2 ∨ C.edgeFinset.card = 2 ^ d - 3) :
    ¬ HasRainbow c C := by
  rintro ⟨f, hrain⟩
  let edgeCol : Sym2 (Fin k) → ℕ :=
    Sym2.lift ⟨fun u v => (c.color (f u) (f v)).val + 1, fun u v => by dsimp only; rw [c.symm]⟩
  -- Step 1: XOR over C.edgeFinset is 0 (each component contributes 0)
  let compEdges (j : Fin decomp.q) : Finset (Sym2 (Fin k)) :=
    (@SimpleGraph.edgeFinset (Fin (decomp.sz j)) (decomp.comp j) (letI := decomp.dec j; inferInstance)).image
      (Sym2.map (decomp.emb j))
  have hcomp0 : ∀ j : Fin decomp.q, (compEdges j).fold natXor 0 edgeCol = 0 := by
    intro j
    let _ : DecidableRel (decomp.comp j).Adj := decomp.dec j
    let fj : Fin (decomp.sz j) ↪ Fin n := (decomp.emb j).trans f
    have hrainj : IsRainbowEmbedding c (decomp.comp j) fj := fun u₁ v₁ u₂ v₂ ha1 ha2 hcol => by
      have hs := hrain (decomp.adj_map j u₁ v₁ ha1) (decomp.adj_map j u₂ v₂ ha2) hcol
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨(decomp.emb j).injective e1, (decomp.emb j).injective e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨(decomp.emb j).injective e1, (decomp.emb j).injective e2⟩)
    dsimp only [compEdges]
    rw [Finset.fold_image (fun e₁ _ e₂ _ heq => Sym2.map.injective (decomp.emb j).injective heq)]
    have hfn : edgeCol ∘ Sym2.map (decomp.emb j) =
        Sym2.lift ⟨fun u v => (c.color (fj u) (fj v)).val + 1, fun u v => by dsimp only; rw [c.symm]⟩ := by
      funext e; induction e using Sym2.ind with | _ u v => rfl
    rw [hfn]
    exact hxor (decomp.sz j) (decomp.comp j) (decomp.euler j) (decomp.perc j) fj hrainj
  have hfold_biU : ∀ (S : Finset (Fin decomp.q)),
      (S : Set (Fin decomp.q)).PairwiseDisjoint compEdges →
      (S.biUnion compEdges).fold natXor 0 edgeCol = 0 := by
    intro S hS; induction S using Finset.induction_on with
    | empty => simp
    | @insert j T hjT ih =>
      rw [Finset.biUnion_insert]
      have hdisj : Disjoint (compEdges j) (T.biUnion compEdges) := by
        rw [Finset.disjoint_biUnion_right]
        exact fun j' hj' => hS (mem_insert_self j T) (mem_insert_of_mem hj') (fun e => hjT (e ▸ hj'))
      rw [fold_natXor_union_disjoint edgeCol _ _ hdisj, hcomp0 j,
          ih (hS.subset (subset_insert j T))]
      exact Nat.xor_zero 0
  have hC_xor0 : C.edgeFinset.fold natXor 0 edgeCol = 0 := by
    rw [decomp.cover]; exact hfold_biU Finset.univ decomp.disj
  -- Step 2: Missing color set has size 1 or 2, so its XOR is nonzero!
  let colMap : Sym2 (Fin k) → Fin (2 ^ d - 1) :=
    Sym2.lift ⟨fun u v => c.color (f u) (f v), fun u v => c.symm (f u) (f v)⟩
  have hcol_inj : Set.InjOn colMap (C.edgeFinset : Set (Sym2 (Fin k))) := fun e₁ h1 e₂ h2 heq => by
    induction e₁ using Sym2.ind with | _ u1 v1 =>
    induction e₂ using Sym2.ind with | _ u2 v2 =>
      exact hrain (SimpleGraph.mem_edgeFinset.mp h1) (SimpleGraph.mem_edgeFinset.mp h2) heq
  let used : Finset (Fin (2 ^ d - 1)) := C.edgeFinset.image colMap
  let miss : Finset (Fin (2 ^ d - 1)) := Finset.univ \ used
  have hused_card : used.card = C.edgeFinset.card := Finset.card_image_of_injOn hcol_inj
  have h8 : 8 ≤ 2 ^ d := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hmiss_card : miss.card = 1 ∨ miss.card = 2 := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    change miss.card + used.card = (Finset.univ : Finset (Fin (2 ^ d - 1))).card at hsd
    rw [Finset.card_univ, Fintype.card_fin, hused_card] at hsd
    rcases hcard with hc | hc <;> omega
  have hused_xor : used.fold natXor 0 (fun col => col.val + 1) = 0 := by
    rw [Finset.fold_image hcol_inj]
    have hfn : (fun col : Fin (2 ^ d - 1) => col.val + 1) ∘ colMap = edgeCol := by
      funext e; induction e using Sym2.ind with | _ u v => rfl
    rwa [hfn]
  have hmiss_xor : miss.fold natXor 0 (fun col => col.val + 1) = 0 := by
    have hall := xor_all_nonzero_eq_zero d (by omega)
    have hpart : (Finset.univ : Finset (Fin (2 ^ d - 1))) = miss ∪ used := by
      ext x; simp only [miss, mem_univ, mem_union, mem_sdiff, true_and, true_iff]
      by_cases hx : x ∈ used <;> [exact Or.inr hx; exact Or.inl hx]
    have hdisj : Disjoint miss used := Finset.sdiff_disjoint
    rw [hpart, fold_natXor_union_disjoint _ _ _ hdisj, hused_xor] at hall
    simpa [natXor] using hall
  rcases hmiss_card with h1 | h2
  · rcases Finset.card_eq_one.mp h1 with ⟨c₁, hc₁⟩
    rw [hc₁, Finset.fold_singleton] at hmiss_xor
    dsimp only [natXor] at hmiss_xor; rw [Nat.xor_zero] at hmiss_xor
    exact absurd hmiss_xor (Nat.succ_ne_zero c₁.val)
  · rcases Finset.card_eq_two.mp h2 with ⟨c₁, c₂, hne, h12⟩
    rw [h12, Finset.fold_insert (by simp [hne]), Finset.fold_singleton] at hmiss_xor
    dsimp only [natXor] at hmiss_xor; rw [Nat.xor_zero] at hmiss_xor
    have := (nat_xor_eq_zero_iff (c₁.val + 1) (c₂.val + 1)).mp hmiss_xor
    exact hne (Fin.ext (by omega))

/-- **Extension 1 — Universal `𝔽_2^d` Double-Extension Projective Hole Theorem**:
For ANY `d ≥ 3` (including even `d`!), ANY graph `G` with `2^d - 1` edges containing a subgraph
`C ≤ G` that decomposes into edge-disjoint Eulerian 2-percolating subgraphs with
`e(C) = 2^d - 2` OR `e(C) = 2^d - 3` fails `HasBalancedRainbowProperty G`! -/
theorem not_hasBalancedRainbowProperty_of_f2_eulerian2perc {d k : ℕ} (hd : 3 ≤ d)
    (G C : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hsub : C ≤ G) (hG_card : G.edgeFinset.card = 2 ^ d - 1)
    (decomp : Eulerian2PercDecomposition C)
    (hC_card : C.edgeFinset.card = 2 ^ d - 2 ∨ C.edgeFinset.card = 2 ^ d - 3) :
    ¬ HasBalancedRainbowProperty G := by
  have h8 : 8 ≤ 2 ^ d := calc 8 = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  rintro ⟨t₀, hall⟩
  have haux : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring ((2 ^ d - 1) * t' + 1) (2 ^ d - 1) t', Eulerian2PercXorZero c := by
    intro s'
    induction s' with
    | zero =>
      have hord : 2 ^ d = (2 ^ d - 1) * 1 + 1 := by omega
      have hgen : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n (2 ^ d - 1) 1),
          Eulerian2PercXorZero c → Eulerian2PercXorZero (hn ▸ c) := by
        intro n n' hn c hc; subst hn; exact hc
      exact ⟨1, le_refl 1, hord ▸ f2XorColoring d (by omega),
        hgen _ _ hord _ (eulerian2PercXorZero_f2XorColoring d (by omega))⟩
    | succ s' ih =>
      rcases ih with ⟨t', ht', c', hxc'⟩
      let c0 := f2XorColoring d (by omega)
      have hn1 : 0 < (2 ^ d - 1) * t' + 1 := by omega
      have hn2 : 0 < 2 ^ d := by omega
      let cNext := c'.lexProd c0 hn1 hn2
      have hord : ((2 ^ d - 1) * t' + 1) * (2 ^ d) = (2 ^ d - 1) * (2 ^ d * t' + 1) + 1 := by
        zify [show 1 ≤ 2 ^ d by omega]; ring
      have hgen : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n (2 ^ d - 1) t''),
          Eulerian2PercXorZero c → Eulerian2PercXorZero (hn ▸ c) := by
        intro n n' hn t'' c hc; subst hn; exact hc
      refine ⟨2 ^ d * t' + 1, by nlinarith, hord ▸ cNext,
        hgen _ _ hord _ cNext (eulerian2PercXorZero_lexProd c' c0 hn1 hn2 hxc'
          (eulerian2PercXorZero_f2XorColoring d (by omega)))⟩
  rcases haux t₀ with ⟨t', ht', c, hxc⟩
  have hnoC : ¬ HasRainbow c C := noRainbow_of_eulerian2Perc_decomp hd c hxc C decomp hC_card
  have hnoG : ¬ HasRainbow c G := fun ⟨f, hrain⟩ =>
    hnoC ⟨f, fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain (hsub h1) (hsub h2) hc⟩
  have hcast : ∀ (m m' : ℕ) (hm : m = m') (c₀ : BalancedColoring (m * t' + 1) m t'),
      (¬ HasRainbow c₀ G) →
      ∃ c₁ : BalancedColoring (m' * t' + 1) m' t', ¬ HasRainbow c₁ G := by
    intro m m' hm c₀ hno; subst hm; exact ⟨c₀, hno⟩
  rcases hcast (2 ^ d - 1) G.edgeFinset.card hG_card.symm c hnoG with ⟨c₁, hno₁⟩
  exact hno₁ (hall t' (by omega) c₁)

/-- `K_5 ⊔ r' K_3` on `Fin (5 + 3 * r' + 4)` (leaving 4 isolated vertices for the 2 extra edges). -/
def graphK5DisjRK3 (r' : ℕ) : SimpleGraph (Fin (5 + 3 * r' + 4)) where
  Adj u v := u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5) ∨
     (5 ≤ u.val ∧ u.val < 5 + 3 * r' ∧ 5 ≤ v.val ∧ v.val < 5 + 3 * r' ∧
      (u.val - 5) / 3 = (v.val - 5) / 3))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h3, h4, h1, h2, h5.symm⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (r' : ℕ) : DecidableRel (graphK5DisjRK3 r').Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧
    ((u.val < 5 ∧ v.val < 5) ∨
     (5 ≤ u.val ∧ u.val < 5 + 3 * r' ∧ 5 ≤ v.val ∧ v.val < 5 + 3 * r' ∧
      (u.val - 5) / 3 = (v.val - 5) / 3))))

/-- `K_5 ⊔ r' K_3 ⊔ 2 K_2` on `Fin (5 + 3 * r' + 4)` (`10 + 3 * r' + 2` edges). -/
def graphK5DisjRK3Plus2K2 (r' : ℕ) : SimpleGraph (Fin (5 + 3 * r' + 4)) where
  Adj u v := (graphK5DisjRK3 r').Adj u v ∨
    (u.val = 5 + 3 * r' ∧ v.val = 5 + 3 * r' + 1) ∨
    (u.val = 5 + 3 * r' + 1 ∧ v.val = 5 + 3 * r') ∨
    (u.val = 5 + 3 * r' + 2 ∧ v.val = 5 + 3 * r' + 3) ∨
    (u.val = 5 + 3 * r' + 3 ∧ v.val = 5 + 3 * r' + 2)
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact (graphK5DisjRK3 r').loopless.irrefl u h
    · omega
    · omega
    · omega
    · omega⟩

instance (r' : ℕ) : DecidableRel (graphK5DisjRK3Plus2K2 r').Adj :=
  fun u v => inferInstanceAs (Decidable ((graphK5DisjRK3 r').Adj u v ∨
    (u.val = 5 + 3 * r' ∧ v.val = 5 + 3 * r' + 1) ∨
    (u.val = 5 + 3 * r' + 1 ∧ v.val = 5 + 3 * r') ∨
    (u.val = 5 + 3 * r' + 2 ∧ v.val = 5 + 3 * r' + 3) ∨
    (u.val = 5 + 3 * r' + 3 ∧ v.val = 5 + 3 * r' + 2)))

private lemma card_edges_K5DisjRK3 (r' : ℕ) : (graphK5DisjRK3 r').edgeFinset.card = 10 + 3 * r' := by
  have hhand := (graphK5DisjRK3 r').sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin (5 + 3 * r' + 4), (graphK5DisjRK3 r').degree u =
      if u.val < 5 then 4 else if u.val < 5 + 3 * r' then 2 else 0 := fun u => by
    rw [SimpleGraph.degree]
    by_cases h5 : u.val < 5
    · rw [if_pos h5]
      have hc4 : ((Finset.univ : Finset (Fin 5)).erase ⟨u.val, h5⟩).card = 4 := by
        rw [Finset.card_erase_of_mem (mem_univ _)]; simp
      refine Eq.trans ?_ hc4
      refine Finset.card_bij (fun v hv => (⟨v.val, by
        rcases ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).2 with ⟨_, h⟩ | ⟨_, _, h, _, _⟩
        · exact h
        · omega⟩ : Fin 5))
        (fun v hv => mem_erase.mpr ⟨fun e => ((SimpleGraph.mem_neighborFinset _ _ _).mp hv).1 (Fin.ext (by simpa using congrArg Fin.val e.symm)), mem_univ _⟩)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j hj => ⟨⟨j.val, by have := j.isLt; omega⟩,
          (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => (mem_erase.mp hj).1 (Fin.ext (by simpa using congrArg Fin.val e.symm)),
            Or.inl ⟨h5, j.isLt⟩⟩, Fin.ext rfl⟩)
    · rw [if_neg h5]
      by_cases hmid : u.val < 5 + 3 * r'
      · rw [if_pos hmid]
        let blk := (u.val - 5) / 3
        have hc2 : ((Finset.univ : Finset (Fin 3)).erase ⟨(u.val - 5) % 3, Nat.mod_lt _ (by decide)⟩).card = 2 := by
          rw [Finset.card_erase_of_mem (mem_univ _)]; simp
        refine Eq.trans ?_ hc2
        refine Finset.card_bij (fun v hv => (⟨(v.val - 5) % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3))
          (fun v hv => by
            rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨hne, h⟩
            rcases h with ⟨h1, _⟩ | ⟨_, _, h3, _, hd⟩
            · omega
            · refine mem_erase.mpr ⟨fun e => hne (Fin.ext (by
                have hm := congrArg Fin.val e; dsimp at hm; omega)), mem_univ _⟩)
          (fun v₁ hv₁ v₂ hv₂ h => by
            rcases ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₁).2 with ⟨h1, _⟩ | ⟨_, _, h1a, _, hd1⟩
            · omega
            rcases ((SimpleGraph.mem_neighborFinset _ _ _).mp hv₂).2 with ⟨h2, _⟩ | ⟨_, _, h2a, _, hd2⟩
            · omega
            have hm := congrArg Fin.val h; dsimp at hm; exact Fin.ext (by omega))
          (fun j hj => by
            have hne : j.val ≠ (u.val - 5) % 3 := fun e => (mem_erase.mp hj).1 (Fin.ext e)
            let v : Fin (5 + 3 * r' + 4) := ⟨5 + 3 * blk + j.val, by have := j.isLt; dsimp [blk]; omega⟩
            refine ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => hne (by
                have := congrArg Fin.val e; dsimp [v, blk] at this; omega),
              Or.inr ⟨by omega, hmid, by dsimp [v]; omega, by have := j.isLt; dsimp [v, blk]; omega,
                by dsimp [v, blk]; omega⟩⟩, Fin.ext (by dsimp [v]; have := j.isLt; omega)⟩)
      · rw [if_neg hmid]
        have he : (graphK5DisjRK3 r').neighborFinset u = ∅ := by
          ext v; simp only [SimpleGraph.mem_neighborFinset, notMem_empty, iff_false]
          rintro ⟨_, h⟩; rcases h with ⟨h1, _⟩ | ⟨_, h2, _, _, _⟩ <;> omega
        rw [he, Finset.card_empty]
  simp_rw [hdeg] at hhand
  have hsum : ∑ u : Fin (5 + 3 * r' + 4), (if u.val < 5 then 4 else if u.val < 5 + 3 * r' then 2 else 0) =
      2 * (10 + 3 * r') := by
    have s1 : (Finset.univ.filter (fun u : Fin (5 + 3 * r' + 4) => u.val < 5)).card = 5 := by
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin 5)).card = 5)
      exact Finset.card_bij (fun u hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin 5))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
    have s2 : ((Finset.univ.filter (fun u : Fin (5 + 3 * r' + 4) => ¬ u.val < 5)).filter
        (fun u : Fin (5 + 3 * r' + 4) => u.val < 5 + 3 * r')).card = 3 * r' := by
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin (3 * r'))).card = 3 * r')
      exact Finset.card_bij (fun u hu => (⟨u.val - 5, by
          have h1 := (mem_filter.mp (mem_filter.mp hu).1).2
          have h2 := (mem_filter.mp hu).2; omega⟩ : Fin (3 * r')))
        (fun _ _ => mem_univ _)
        (fun u₁ h1 u₂ h2 h => by
          have a1 := (mem_filter.mp (mem_filter.mp h1).1).2
          have a2 := (mem_filter.mp (mem_filter.mp h2).1).2
          have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
        (fun i _ => ⟨⟨5 + i.val, by have := i.isLt; omega⟩,
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, by dsimp; have := i.isLt; omega⟩,
          Fin.ext (by simp)⟩)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin (5 + 3 * r' + 4) => u.val < 5)]
    rw [Finset.sum_congr rfl fun u hu => if_pos (mem_filter.mp hu).2, Finset.sum_const, s1, smul_eq_mul]
    rw [Finset.sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2]
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun u : Fin (5 + 3 * r' + 4) => u.val < 5 + 3 * r')]
    rw [Finset.sum_congr rfl fun u hu => if_pos (mem_filter.mp hu).2, Finset.sum_const, s2, smul_eq_mul]
    rw [Finset.sum_congr rfl fun u hu => if_neg (mem_filter.mp hu).2, Finset.sum_const_zero]
    ring
  rw [hsum] at hhand; omega

private lemma card_edges_K5DisjRK3Plus2K2 (r' : ℕ) :
    (graphK5DisjRK3Plus2K2 r').edgeFinset.card = 10 + 3 * r' + 2 := by
  let e1 : Sym2 (Fin (5 + 3 * r' + 4)) := s(⟨5 + 3 * r', by omega⟩, ⟨5 + 3 * r' + 1, by omega⟩)
  let e2 : Sym2 (Fin (5 + 3 * r' + 4)) := s(⟨5 + 3 * r' + 2, by omega⟩, ⟨5 + 3 * r' + 3, by omega⟩)
  have h12 : e1 ≠ e2 := fun h => by
    rcases Sym2.eq_iff.mp h with ⟨a, _⟩ | ⟨a, _⟩ <;> (have := congrArg Fin.val a; dsimp at this; omega)
  have hnm1 : e1 ∉ (graphK5DisjRK3 r').edgeFinset := fun h => by
    rcases (SimpleGraph.mem_edgeFinset.mp h).2 with ⟨a, _⟩ | ⟨_, a, _, _, _⟩ <;> (dsimp at a; omega)
  have hnm2 : e2 ∉ (graphK5DisjRK3 r').edgeFinset := fun h => by
    rcases (SimpleGraph.mem_edgeFinset.mp h).2 with ⟨a, _⟩ | ⟨_, a, _, _, _⟩ <;> (dsimp at a; omega)
  have heq : (graphK5DisjRK3Plus2K2 r').edgeFinset = insert e1 (insert e2 (graphK5DisjRK3 r').edgeFinset) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, mem_insert, e1, e2, Sym2.eq_iff, Fin.ext_iff]
      change ((graphK5DisjRK3 r').Adj u v ∨ _ ∨ _ ∨ _ ∨ _) ↔ _
      tauto
  rw [heq, Finset.card_insert_of_notMem (by simp [h12, hnm1]),
      Finset.card_insert_of_notMem hnm2, card_edges_K5DisjRK3]

/-- **Extension 1 — Infinite Even-`d` Family (`K_5 ⊔ ((2^{2j} - 13)/3) K_3 ⊔ 2 K_2`)**:
For EVERY `j ≥ 2` (starting at `j = 2`, `d = 4`, `m = 15`, `K_5 ⊔ K_3`: `+3` slack hole!),
`K_5 ⊔ ((2^{2j} - 13)/3) K_3 ⊔ 2 K_2` fails `HasBalancedRainbowProperty`, so
`m_0(K_5 ⊔ ((2^{2j} - 13)/3) K_3) ≥ 2^{2j}`! -/
theorem not_hasBalancedRainbowProperty_K5_disj_rK3_plus_2K2 (j : ℕ) (hj : 2 ≤ j) :
    ¬ HasBalancedRainbowProperty (graphK5DisjRK3Plus2K2 ((2 ^ (2 * j) - 13) / 3)) := by
  have hdvd : 3 ∣ 2 ^ (2 * j) - 13 := by
    have hpow : ∀ t : ℕ, 2 ^ (2 * t) % 3 = 1 := fun t => by
      induction t with
      | zero => decide
      | succ t ih => rw [show 2 * (t + 1) = 2 * t + 2 by ring, pow_add]; omega
    have h16 : 16 ≤ 2 ^ (2 * j) := calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
    have := hpow j; omega
  set r' := (2 ^ (2 * j) - 13) / 3 with hr'_def
  have h16 : 16 ≤ 2 ^ (2 * j) := calc 16 = 2 ^ 4 := by norm_num
    _ ≤ 2 ^ (2 * j) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3r' : 3 * r' = 2 ^ (2 * j) - 13 := Nat.mul_div_cancel' hdvd
  let comp : ∀ i : Fin (r' + 1), SimpleGraph (Fin (if i.val = 0 then 5 else 3)) := fun _ => ⊤
  let dec : ∀ i : Fin (r' + 1), DecidableRel (comp i).Adj := fun _ u v => inferInstanceAs (Decidable (u ≠ v))
  let embFn (i : Fin (r' + 1)) (x : Fin (if i.val = 0 then 5 else 3)) : Fin (5 + 3 * r' + 4) :=
    if hi : i.val = 0 then ⟨x.val, by have hx := x.isLt; simp [hi] at hx; omega⟩
    else ⟨5 + 3 * (i.val - 1) + x.val, by have hx := x.isLt; simp [hi] at hx; have := i.isLt; omega⟩
  have hemb_inj : ∀ i : Fin (r' + 1), Function.Injective (embFn i) := fun i x y h => by
    apply Fin.ext; have hv := congrArg Fin.val h
    by_cases hi : i.val = 0
    · dsimp only [embFn] at hv; simp only [dif_pos hi] at hv; exact hv
    · dsimp only [embFn] at hv; simp only [dif_neg hi] at hv; omega
  let emb : ∀ i : Fin (r' + 1), Fin (if i.val = 0 then 5 else 3) ↪ Fin (5 + 3 * r' + 4) :=
    fun i => ⟨embFn i, hemb_inj i⟩
  have heul : ∀ i : Fin (r' + 1), @IsEulerian (if i.val = 0 then 5 else 3) (comp i) (dec i) := by
    intro i v; let _ : DecidableRel (comp i).Adj := dec i
    have hdeg : (comp i).degree v = (if i.val = 0 then 5 else 3) - 1 := by
      rw [SimpleGraph.degree]
      have hs : (comp i).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [comp, ne_comm]
      rw [hs, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ, Fintype.card_fin]
    rw [hdeg]; by_cases hi : i.val = 0 <;> simp [hi]
    exact ⟨2, rfl⟩
  have hperc : ∀ i : Fin (r' + 1), @IsTwoPercolating (if i.val = 0 then 5 else 3) (comp i) (dec i) := by
    intro i; let _ : DecidableRel (comp i).Adj := dec i
    refine isTwoPercolating_of_dirac (by by_cases hi : i.val = 0 <;> simp [hi]) (comp i) fun u => ?_
    have hdeg : (comp i).degree u = (if i.val = 0 then 5 else 3) - 1 := by
      rw [SimpleGraph.degree]
      have hs : (comp i).neighborFinset u = Finset.univ.erase u := by
        ext w; simp [comp, ne_comm]
      rw [hs, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
    rw [hdeg]; by_cases hi : i.val = 0 <;> simp [hi]
  have hadj_map : ∀ i u v, (comp i).Adj u v → (graphK5DisjRK3 r').Adj (emb i u) (emb i v) := by
    intro i u v hne
    refine ⟨(emb i).injective.ne hne, ?_⟩
    by_cases hi : i.val = 0
    · left; change (embFn i u).val < 5 ∧ (embFn i v).val < 5
      dsimp only [embFn]; simp only [dif_pos hi]
      have hu := u.isLt; have hv := v.isLt; simp [hi] at hu hv; exact ⟨hu, hv⟩
    · right
      change 5 ≤ (embFn i u).val ∧ (embFn i u).val < 5 + 3 * r' ∧ 5 ≤ (embFn i v).val ∧
             (embFn i v).val < 5 + 3 * r' ∧ ((embFn i u).val - 5) / 3 = ((embFn i v).val - 5) / 3
      dsimp only [embFn]; simp only [dif_neg hi]
      have hu := u.isLt; have hv := v.isLt; simp [hi] at hu hv; have := i.isLt
      exact ⟨by omega, by omega, by omega, by omega, by omega⟩
  have hblock_of : ∀ (i : Fin (r' + 1)) (x : Fin (if i.val = 0 then 5 else 3)),
      if i.val = 0 then (emb i x).val < 5
      else 5 ≤ (emb i x).val ∧ (emb i x).val < 5 + 3 * r' ∧ ((emb i x).val - 5) / 3 = i.val - 1 := by
    intro i x; by_cases hi : i.val = 0
    · simp only [if_pos hi]; change (embFn i x).val < 5; dsimp only [embFn]; rw [dif_pos hi]
      have hx := x.isLt; simp [hi] at hx; exact hx
    · simp only [if_neg hi]; change 5 ≤ (embFn i x).val ∧ (embFn i x).val < 5 + 3 * r' ∧ ((embFn i x).val - 5) / 3 = i.val - 1
      dsimp only [embFn]; rw [dif_neg hi]; dsimp only
      have hx := x.isLt; simp [hi] at hx; have := i.isLt; exact ⟨by omega, by omega, by omega⟩
  have hdisj : ((Finset.univ : Finset (Fin (r' + 1))) : Set (Fin (r' + 1))).PairwiseDisjoint
      (fun i => (@SimpleGraph.edgeFinset _ (comp i) (letI := dec i; inferInstance)).image (Sym2.map (emb i))) := by
    intro i₁ _ i₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
    rcases mem_image.mp h1 with ⟨e₁, _, rfl⟩
    rcases mem_image.mp h2 with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with | _ u1 v1 =>
    induction e₂ using Sym2.ind with | _ u2 v2 =>
      have hsame_val : ∃ x y, (emb i₁ x).val = (emb i₂ y).val := by
        rcases Sym2.eq_iff.mp heq with ⟨a, _⟩ | ⟨a, _⟩
        · exact ⟨u1, u2, congrArg Fin.val a.symm⟩
        · exact ⟨v1, u2, congrArg Fin.val a.symm⟩
      rcases hsame_val with ⟨x, y, hv⟩
      have b1 := hblock_of i₁ x; have b2 := hblock_of i₂ y
      by_cases hi1 : i₁.val = 0 <;> by_cases hi2 : i₂.val = 0
      · exact hne (Fin.ext (by omega))
      · simp [hi1] at b1; simp [hi2] at b2; omega
      · simp [hi1] at b1; simp [hi2] at b2; omega
      · simp [hi1] at b1; simp [hi2] at b2; exact hne (Fin.ext (by omega))
  have hcover : (graphK5DisjRK3 r').edgeFinset = (Finset.univ : Finset (Fin (r' + 1))).biUnion
      (fun i => (@SimpleGraph.edgeFinset _ (comp i) (letI := dec i; inferInstance)).image (Sym2.map (emb i))) := by
    ext e; induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, mem_biUnion, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨hne, h⟩
        rcases h with ⟨hu, hv⟩ | ⟨hu1, hu2, hv1, hv2, hdiv⟩
        · refine ⟨⟨0, by omega⟩, s(⟨u.val, hu⟩, ⟨v.val, hv⟩),
            by simp only [comp]; exact fun e => hne (Fin.ext (by simpa using congrArg Fin.val e)), ?_⟩
          exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩)
        · have hu1' : 5 ≤ u.val := hu1
          have hu2' : u.val < 5 + 3 * ((2 ^ (2 * j) - 13) / 3) := hu2
          have hv1' : 5 ≤ v.val := hv1
          have hv2' : v.val < 5 + 3 * ((2 ^ (2 * j) - 13) / 3) := hv2
          have hdiv' : (u.val - 5) / 3 = (v.val - 5) / 3 := hdiv
          let idx : Fin (r' + 1) := ⟨(u.val - 5) / 3 + 1,
            Nat.succ_lt_succ (Nat.div_lt_of_lt_mul (by omega))⟩
          have hidx0 : idx.val ≠ 0 := by dsimp [idx]; omega
          let x' : Fin (if idx.val = 0 then 5 else 3) := ⟨(u.val - 5) % 3, by simp [hidx0]; exact Nat.mod_lt _ (by decide)⟩
          let y' : Fin (if idx.val = 0 then 5 else 3) := ⟨(v.val - 5) % 3, by simp [hidx0]; exact Nat.mod_lt _ (by decide)⟩
          refine ⟨idx, s(x', y'),
            by
              show x' ≠ y'
              intro e
              have hm := congrArg Fin.val e
              dsimp [x', y'] at hm
              have hu_dm : u.val = 5 + 3 * ((u.val - 5) / 3) + (u.val - 5) % 3 := by omega
              have hv_dm : v.val = 5 + 3 * ((v.val - 5) / 3) + (v.val - 5) % 3 := by omega
              exact hne (Fin.ext (by rw [hu_dm, hv_dm, hdiv', hm])), ?_⟩
          refine Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext ?_, Fin.ext ?_⟩)
          · change (embFn idx x').val = u.val; dsimp only [embFn]; rw [dif_neg hidx0]; dsimp only [idx, x']; omega
          · change (embFn idx y').val = v.val; dsimp only [embFn]; rw [dif_neg hidx0]; dsimp only [idx, y']; omega
      · rintro ⟨i, e', he', heq⟩
        induction e' using Sym2.ind with | _ x y =>
          have hxy : (comp i).Adj x y := by simpa [SimpleGraph.mem_edgeFinset] using he'
          have hadj := hadj_map i x y hxy
          rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩
          · rw [← a, ← b]; exact hadj
          · rw [← a, ← b]; exact hadj.symm
  let decomp : Eulerian2PercDecomposition (graphK5DisjRK3 r') := {
    q := r' + 1
    sz := fun i => if i.val = 0 then 5 else 3
    comp := comp
    dec := dec
    euler := heul
    perc := hperc
    emb := emb
    adj_map := hadj_map
    disj := hdisj
    cover := hcover
  }
  exact not_hasBalancedRainbowProperty_of_f2_eulerian2perc (d := 2 * j) (by omega)
    (graphK5DisjRK3Plus2K2 r') (graphK5DisjRK3 r')
    (fun _ _ h => Or.inl h)
    (by rw [card_edges_K5DisjRK3Plus2K2]; omega)
    decomp
    (Or.inr (by rw [card_edges_K5DisjRK3]; omega))

/-! ### Section 2: 5-Line Zero-Exception `K_{a,b}` Upper Bound -/

private lemma kab_gap_arith (a b t m : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hm : a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1 ≤ m) :
    (b - 1) * (a ^ 2 * t - a + 1) < m * t + 1 - a - a * (a - 1) / 2 * (t - 1) := by
  have hle_a2 : a * (a - 1) / 2 + a ≤ a ^ 2 := by
    have hd : 2 * (a * (a - 1) / 2) ≤ a * (a - 1) := Nat.mul_div_le (a * (a - 1)) 2
    have hsq : a * (a - 1) + a = a ^ 2 := by zify [show 1 ≤ a by omega]; ring
    have h1 : 2 * (a * (a - 1) / 2 + a) ≤ 2 * a ^ 2 := by
      have : a ≤ a * (a - 1) := by
        calc a = a * 1 := by ring
          _ ≤ a * (a - 1) := Nat.mul_le_mul_left a (by omega)
      omega
    omega
  have hmt : (a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1) * t ≤ m * t :=
    Nat.mul_le_mul_right t hm
  have h1 : a * (a - 1) / 2 * (t - 1) + a * (a - 1) / 2 = a * (a - 1) / 2 * t := by
    calc a * (a - 1) / 2 * (t - 1) + a * (a - 1) / 2
        = a * (a - 1) / 2 * ((t - 1) + 1) := by ring
      _ = a * (a - 1) / 2 * t := by rw [show t - 1 + 1 = t by omega]
  have ha_sub : a ≤ a * (a - 1) / 2 + 1 := by
    have h2 : 2 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right _ ha
    omega
  have hsum : (b - 1) * (a ^ 2 * t - a + 1) + a + a * (a - 1) / 2 * (t - 1) < m * t + 1 := by
    by_cases hb1 : b = 1
    · subst hb1
      simp only [Nat.sub_self, zero_mul, zero_add] at hmt ⊢
      have hmt' : (a * (a - 1) / 2 + 1) * t ≤ m * t := by simpa only [mul_zero, zero_add] using hmt
      have hcalc : a + a * (a - 1) / 2 * (t - 1) ≤ (a * (a - 1) / 2 + 1) * t := by
        calc a + a * (a - 1) / 2 * (t - 1)
            ≤ (a * (a - 1) / 2 + t) + a * (a - 1) / 2 * (t - 1) := by omega
          _ = (a * (a - 1) / 2 * (t - 1) + a * (a - 1) / 2) + t := by ring
          _ = a * (a - 1) / 2 * t + t := by rw [h1]
          _ = (a * (a - 1) / 2 + 1) * t := by ring
      omega
    · have hb2 : 1 ≤ b - 1 := by omega
      have hsave : a - 1 ≤ (b - 1) * (a - 1) := by
        calc a - 1 = 1 * (a - 1) := by ring
          _ ≤ (b - 1) * (a - 1) := Nat.mul_le_mul_right _ hb2
      have h2' : (b - 1) * (a ^ 2 * t - a + 1) + (b - 1) * (a - 1) = (b - 1) * (a ^ 2 * t) := by
        rw [← Nat.mul_add]; congr 1
        have : a ≤ a ^ 2 * t := by nlinarith
        omega
      have hcalc : (b - 1) * (a ^ 2 * t - a + 1) + a + a * (a - 1) / 2 * (t - 1) ≤
          (a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1) * t := by
        calc (b - 1) * (a ^ 2 * t - a + 1) + a + a * (a - 1) / 2 * (t - 1)
            ≤ (b - 1) * (a ^ 2 * t - a + 1) + (a - 1) + 1 + a * (a - 1) / 2 * t := by
              have hmono : a * (a - 1) / 2 * (t - 1) ≤ a * (a - 1) / 2 * t := Nat.mul_le_mul_left _ (by omega)
              omega
          _ ≤ ((b - 1) * (a ^ 2 * t - a + 1) + (b - 1) * (a - 1)) + a * (a - 1) / 2 * t + t := by omega
          _ = (b - 1) * (a ^ 2 * t) + a * (a - 1) / 2 * t + t := by rw [h2']
          _ = (a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1) * t := by ring
      omega
  omega

/-- **Extension 2b — 5-Line Zero-Exception `K_{a,b}` Upper Bound**:
For ALL `a ≥ 2`, `b ≥ 1`, `t ≥ 1` (ZERO exceptions!), if `m ≥ a^2 * (b - 1) + a*(a-1)/2 + 1`,
every `BalancedColoring (m * t + 1) m t` contains a rainbow copy of `K_{a,b}`! -/
theorem hasRainbow_Kab_zero_exc {n m t a b : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hn : n = m * t + 1) (hm : a ^ 2 * (b - 1) + a * (a - 1) / 2 + 1 ≤ m)
    (c : BalancedColoring n m t) : HasRainbow c (graphKab a b) := by
  have hna : a ≤ n := by
    have h1 : a ≤ m := by
      have : a - 1 ≤ a * (a - 1) / 2 := by
        have h2 : 2 * (a - 1) ≤ a * (a - 1) := Nat.mul_le_mul_right _ ha
        omega
      omega
    rw [hn]; nlinarith
  have hm_pos : 1 ≤ m := by omega
  let sameCount (u v : Fin n) : ℕ :=
    (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card
  -- Step 1: Total ordered monochromatic cherries = n * m * t * (t - 1)
  have hsum_same : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, sameCount u v = n * m * t * (t - 1) := by
    have hswap : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, sameCount u v = m * t * (t - 1) := by
      intro u
      calc ∑ v ∈ Finset.univ.erase u, sameCount u v
          = ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).filter (fun w => w ≠ v ∧ c.color u w = c.color v w), 1 := by
              refine Finset.sum_congr rfl fun v _ => ?_
              simp only [sameCount, Finset.sum_const, smul_eq_mul, mul_one]
              congr 1; ext w; simp
        _ = ∑ w ∈ Finset.univ.erase u, ((Finset.univ.erase u).filter (fun v => w ≠ v ∧ c.color u w = c.color v w)).card := by
              calc _ = ∑ v ∈ Finset.univ.erase u, ∑ w ∈ Finset.univ.erase u,
                        (if w ≠ v ∧ c.color u w = c.color v w then 1 else 0) :=
                      Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
                _ = ∑ w ∈ Finset.univ.erase u, ∑ v ∈ Finset.univ.erase u,
                        (if w ≠ v ∧ c.color u w = c.color v w then 1 else 0) := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun w _ => by rw [← Finset.sum_filter]; simp
        _ = ∑ w ∈ Finset.univ.erase u, (t - 1) := by
              refine Finset.sum_congr rfl fun w hw => ?_
              have hwu : u ≠ w := (mem_erase.mp hw).1.symm
              have heq : (Finset.univ.erase u).filter (fun v => w ≠ v ∧ c.color u w = c.color v w) =
                  (c.colorNeighbors w (c.color u w)).erase u := by
                ext v; simp only [mem_filter, mem_erase, mem_univ, and_true, c.mem_colorNeighbors]
                constructor
                · rintro ⟨hvu, hvw, hcol⟩; exact ⟨hvu, hvw.symm, by rw [c.symm w v, ← hcol]⟩
                · rintro ⟨hvu, hvw, hcol⟩; exact ⟨hvu, hvw.symm, by rw [← hcol, c.symm w v]⟩
              rw [heq, Finset.card_erase_of_mem (c.mem_colorNeighbors.mpr ⟨hwu, by rw [c.symm]⟩),
                  c.card_colorNeighbors]
        _ = (n - 1) * (t - 1) := by simp [Finset.card_erase_of_mem (mem_univ u)]
        _ = m * t * (t - 1) := by rw [hn]; simp
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, sameCount u v
        = ∑ _u : Fin n, m * t * (t - 1) := Finset.sum_congr rfl fun u _ => hswap u
      _ = n * m * t * (t - 1) := by simp; ring
  -- Step 2: Average over all a-subsets A of Fin n
  have hsum_A : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      ∑ u ∈ A, ∑ v ∈ A.erase u, sameCount u v =
      n.choose a * (a * (a - 1) * (t - 1)) := by
    have hcount_pair : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
        ((Finset.univ : Finset (Fin n)).powersetCard a |>.filter (fun A => u ∈ A ∧ v ∈ A)).card =
        (n - 2).choose (a - 2) := by
      intro u v hv
      have hvu : v ≠ u := (mem_erase.mp hv).1
      have hne_vu : v ∈ Finset.univ.erase u := mem_erase.mpr ⟨hvu, mem_univ v⟩
      have hcard_rhs : (((Finset.univ.erase u).erase v).powersetCard (a - 2)).card = (n - 2).choose (a - 2) := by
        rw [Finset.card_powersetCard, Finset.card_erase_of_mem hne_vu,
            Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
        have : n - 1 - 1 = n - 2 := by omega
        rw [this]
      refine Eq.trans ?_ hcard_rhs
      refine Finset.card_bij (fun A _ => (A.erase u).erase v) ?_ ?_ ?_
      · intro A hA; rcases mem_filter.mp hA with ⟨hAp, huA, hvA⟩
        have hAc : A.card = a := (mem_powersetCard.mp hAp).2
        refine mem_powersetCard.mpr ⟨fun x hx => by
          rcases mem_erase.mp hx with ⟨hxv, hx1⟩
          rcases mem_erase.mp hx1 with ⟨hxu, _⟩
          exact mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, mem_univ x⟩⟩, ?_⟩
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hvu, hvA⟩), Finset.card_erase_of_mem huA, hAc]
        omega
      · intro A₁ h1 A₂ h2 heq
        rcases (mem_filter.mp h1).2 with ⟨hu1, hv1⟩
        rcases (mem_filter.mp h2).2 with ⟨hu2, hv2⟩
        ext x; by_cases hxu : x = u
        · subst hxu; simp [hu1, hu2]
        by_cases hxv : x = v
        · subst hxv; simp [hv1, hv2]
        have := Finset.ext_iff.mp heq x
        simpa [hxu, hxv] using this
      · intro B hB; rcases mem_powersetCard.mp hB with ⟨hBs, hBc⟩
        have huB : u ∉ B := fun h => (mem_erase.mp (mem_erase.mp (hBs h)).2).1 rfl
        have hvB : v ∉ B := fun h => (mem_erase.mp (hBs h)).1 rfl
        refine ⟨insert u (insert v B), mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩,
          mem_insert_self u _, mem_insert_of_mem (mem_insert_self v _)⟩, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hvu.symm, huB]),
              Finset.card_insert_of_notMem hvB, hBc]; omega
        · ext x; simp only [mem_erase, mem_insert]
          constructor
          · rintro ⟨hxv, hxu, rfl | rfl | hxB⟩
            · exact absurd rfl hxu
            · exact absurd rfl hxv
            · exact hxB
          · intro hxB; exact ⟨fun e => hvB (e ▸ hxB), fun e => huB (e ▸ hxB), Or.inr (Or.inr hxB)⟩
    have hswap : ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
        ∑ u ∈ A, ∑ v ∈ A.erase u, sameCount u v =
        ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((Finset.univ : Finset (Fin n)).powersetCard a |>.filter (fun A => u ∈ A ∧ v ∈ A)).card * sameCount u v := by
      calc _ = ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
                ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (if u ∈ A ∧ v ∈ A then sameCount u v else 0) :=
              Finset.sum_congr rfl fun A _ => by
                have hf : A = (Finset.univ : Finset (Fin n)).filter (fun u => u ∈ A) := by ext u; simp
                conv_lhs => arg 1; rw [hf]
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun u _ => ?_
                by_cases hu : u ∈ A
                · rw [if_pos hu]
                  have : (Finset.univ.erase u).filter (fun v => u ∈ A ∧ v ∈ A) = A.erase u := by ext v; simp [hu]
                  rw [← Finset.sum_filter, this]
                · rw [if_neg hu]
                  exact (Finset.sum_eq_zero fun v _ => if_neg fun h => hu h.1).symm
        _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
              ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (if u ∈ A ∧ v ∈ A then sameCount u v else 0) := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
              rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    rw [hswap]
    have hpull : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((Finset.univ : Finset (Fin n)).powersetCard a |>.filter (fun A => u ∈ A ∧ v ∈ A)).card * sameCount u v =
        (n - 2).choose (a - 2) * (n * m * t * (t - 1)) := by
      rw [← hsum_same, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v hv => by rw [hcount_pair u v hv]
    rw [hpull]
    have hbin : (n - 2).choose (a - 2) * (n * (n - 1)) = n.choose a * (a * (a - 1)) := by
      have h1 : n.choose a * a = (n - 1).choose (a - 1) * n := by
        have := Nat.add_one_mul_choose_eq (n - 1) (a - 1)
        rw [show n - 1 + 1 = n by omega, show a - 1 + 1 = a by omega] at this; linarith
      have h2 : (n - 1).choose (a - 1) * (a - 1) = (n - 2).choose (a - 2) * (n - 1) := by
        have := Nat.add_one_mul_choose_eq (n - 2) (a - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show a - 2 + 1 = a - 1 by omega] at this; linarith
      calc (n - 2).choose (a - 2) * (n * (n - 1))
          = ((n - 2).choose (a - 2) * (n - 1)) * n := by ring
        _ = ((n - 1).choose (a - 1) * (a - 1)) * n := by rw [← h2]
        _ = ((n - 1).choose (a - 1) * n) * (a - 1) := by ring
        _ = (n.choose a * a) * (a - 1) := by rw [← h1]
        _ = n.choose a * (a * (a - 1)) := by ring
    have hnm : n * m * t = n * (n - 1) := by rw [hn]; simp [mul_assoc]
    calc (n - 2).choose (a - 2) * (n * m * t * (t - 1))
        = ((n - 2).choose (a - 2) * (n * (n - 1))) * (t - 1) := by rw [hnm]; ring
      _ = (n.choose a * (a * (a - 1))) * (t - 1) := by rw [hbin]
      _ = n.choose a * (a * (a - 1) * (t - 1)) := by ring
  -- Step 3: Pigeonhole picks A of size a with ordered sameCount sum ≤ a*(a-1)*(t-1)
  have hexA : ∃ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a,
      ∑ u ∈ A, ∑ v ∈ A.erase u, sameCount u v ≤ a * (a - 1) * (t - 1) := by
    by_contra hall; push Not at hall
    have hpos : 0 < ((Finset.univ : Finset (Fin n)).powersetCard a).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos hna
    have hgt : ∑ _A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, (a * (a - 1) * (t - 1)) <
        ∑ A ∈ (Finset.univ : Finset (Fin n)).powersetCard a, ∑ u ∈ A, ∑ v ∈ A.erase u, sameCount u v :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hpos) hall
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hsum_A] at hgt
    exact lt_irrefl _ hgt
  rcases hexA with ⟨A, hAp, hA_sum⟩
  have hA_card : A.card = a := (mem_powersetCard.mp hAp).2
  -- Step 4: Set W0 of vertices outside A with rainbow star to A
  let W0 : Finset (Fin n) := (Finset.univ \ A).filter (fun w => Set.InjOn (fun u => c.color u w) (A : Set (Fin n)))
  have hbad_card : 2 * ((Finset.univ \ A) \ W0).card ≤ a * (a - 1) * (t - 1) := by
    have hle_sum : 2 * ((Finset.univ \ A) \ W0).card ≤
        ∑ w ∈ Finset.univ \ A, ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 w = c.color p.2 w)).card := by
      calc 2 * ((Finset.univ \ A) \ W0).card
          = ∑ _w ∈ (Finset.univ \ A) \ W0, 2 := by simp [mul_comm]
        _ ≤ ∑ w ∈ (Finset.univ \ A) \ W0, ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 w = c.color p.2 w)).card :=
            Finset.sum_le_sum fun w hw => by
              have hnot : ¬ Set.InjOn (fun u => c.color u w) (A : Set (Fin n)) := fun hinj =>
                (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, hinj⟩)
              unfold Set.InjOn at hnot; push Not at hnot
              rcases hnot with ⟨u, hu, v, hv, hcol, huv⟩
              have hsub : ({(u, v), (v, u)} : Finset (Fin n × Fin n)) ⊆
                  (A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 w = c.color p.2 w) := by
                intro p hp; simp only [mem_insert, mem_singleton] at hp
                rcases hp with rfl | rfl
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hu, hv⟩, huv, hcol⟩
                · exact mem_filter.mpr ⟨mem_product.mpr ⟨hv, hu⟩, huv.symm, hcol.symm⟩
              have hne : (u, v) ≠ (v, u) := fun e => huv (congrArg Prod.fst e)
              exact (show ({(u, v), (v, u)} : Finset _).card = 2 by simp [hne]) ▸ Finset.card_le_card hsub
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.sdiff_subset)
    have hle2 : ∑ w ∈ Finset.univ \ A, ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 w = c.color p.2 w)).card ≤
        ∑ u ∈ A, ∑ v ∈ A.erase u, sameCount u v := by
      have h1 : ∀ w ∈ Finset.univ \ A,
          ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ c.color p.1 w = c.color p.2 w)).card =
          ∑ u ∈ A, ∑ v ∈ A.erase u, (if c.color u w = c.color v w then 1 else 0) := fun w _ => by
        rw [Finset.card_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_erase_add A _ hu, if_neg (by simp), add_zero]
        exact Finset.sum_congr rfl fun v hv => by
          have : u ≠ v := (mem_erase.mp hv).1.symm; simp [this]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun v hv => ?_
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      apply Finset.card_le_card; intro w hw; rcases mem_filter.mp hw with ⟨hwA, hcol⟩
      have hw1 : w ∉ A := (mem_sdiff.mp hwA).2
      exact mem_filter.mpr ⟨mem_univ w, fun e => hw1 (e ▸ hu), fun e => hw1 (e ▸ (mem_erase.mp hv).2), hcol⟩
    exact hle_sum.trans (hle2.trans hA_sum)
  have hW0_card : n - a - a * (a - 1) / 2 * (t - 1) ≤ W0.card := by
    have hsd1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have hsd2 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ (Finset.univ \ A) : W0 ⊆ Finset.univ \ A)
    change (Finset.univ \ A).card + A.card = (Finset.univ : Finset (Fin n)).card at hsd1
    change ((Finset.univ \ A) \ W0).card + W0.card = (Finset.univ \ A).card at hsd2
    rw [Finset.card_univ, Fintype.card_fin, hA_card] at hsd1
    have hev : 2 ∣ a * (a - 1) := Nat.even_mul_pred_self a |>.two_dvd
    have hdiv : a * (a - 1) = 2 * (a * (a - 1) / 2) := (Nat.mul_div_cancel' hev).symm
    have hbl : ((Finset.univ \ A) \ W0).card ≤ a * (a - 1) / 2 * (t - 1) := by
      have : 2 * ((Finset.univ \ A) \ W0).card ≤ 2 * (a * (a - 1) / 2 * (t - 1)) := by
        calc 2 * ((Finset.univ \ A) \ W0).card ≤ a * (a - 1) * (t - 1) := hbad_card
          _ = (2 * (a * (a - 1) / 2)) * (t - 1) := by rw [← hdiv]
          _ = 2 * (a * (a - 1) / 2 * (t - 1)) := by ring
      omega
    omega
  -- Step 5: Greedy selection of B ⊆ W0 of size b with pairwise disjoint star-palettes to A
  let pal (w : Fin n) : Finset (Fin m) := A.image (fun u => c.color u w)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega : 0 < A.card)
  have hblock_le : ∀ w₀ ∈ W0,
      (W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀))).card ≤ a ^ 2 * t - a + 1 := by
    intro w₀ hw₀
    have hw0_nm : w₀ ∉ A := (mem_sdiff.mp (mem_filter.mp hw₀).1).2
    let blk := (W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀))).erase w₀
    have hsub : blk ⊆ (A ×ˢ pal w₀).biUnion (fun p => (c.colorNeighbors p.1 p.2).erase w₀) := by
      intro w hw; rcases mem_erase.mp hw with ⟨hww0, hwF⟩
      rcases mem_filter.mp hwF with ⟨hwW0, hndisj⟩
      rw [Finset.not_disjoint_iff] at hndisj
      rcases hndisj with ⟨col, hcw, hcw0⟩
      rcases mem_image.mp hcw with ⟨u, huA, rfl⟩
      exact mem_biUnion.mpr ⟨(u, c.color u w), mem_product.mpr ⟨huA, hcw0⟩,
        mem_erase.mpr ⟨hww0, c.mem_colorNeighbors.mpr ⟨fun e => (mem_sdiff.mp (mem_filter.mp hwW0).1).2 (e ▸ huA), rfl⟩⟩⟩
    have hcard_blk : blk.card ≤ a * (a * t - 1) := by
      calc blk.card ≤ ∑ p ∈ A ×ˢ pal w₀, ((c.colorNeighbors p.1 p.2).erase w₀).card :=
              (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ = ∑ u ∈ A, ∑ col ∈ pal w₀, ((c.colorNeighbors u col).erase w₀).card := Finset.sum_product _ _ _
        _ ≤ ∑ u ∈ A, (a * t - 1) := Finset.sum_le_sum fun u huA => by
              have hmem : c.color u w₀ ∈ pal w₀ := mem_image.mpr ⟨u, huA, rfl⟩
              rw [← Finset.add_sum_erase (pal w₀) _ hmem,
                  Finset.card_erase_of_mem (c.mem_colorNeighbors.mpr ⟨fun e => hw0_nm (by subst e; exact huA), rfl⟩),
                  c.card_colorNeighbors]
              have hrest : ∑ col ∈ (pal w₀).erase (c.color u w₀), ((c.colorNeighbors u col).erase w₀).card ≤ (a - 1) * t := by
                calc _ ≤ ∑ _col ∈ (pal w₀).erase (c.color u w₀), t := Finset.sum_le_sum fun col _ =>
                          (Finset.card_erase_le).trans_eq (c.card_colorNeighbors u col)
                  _ = ((pal w₀).erase (c.color u w₀)).card * t := by simp
                  _ = (a - 1) * t := by
                        rw [Finset.card_erase_of_mem hmem, Finset.card_image_of_injOn (mem_filter.mp hw₀).2, hA_card]
              have : (t - 1) + (a - 1) * t = a * t - 1 := by zify [ht, show 1 ≤ a by omega, show 1 ≤ a * t by nlinarith]; ring
              linarith
        _ = a * (a * t - 1) := by rw [Finset.sum_const, hA_card, smul_eq_mul]
    rcases hA_ne with ⟨u_any, hu_any⟩
    have hmem_w0 : w₀ ∈ W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀)) :=
      mem_filter.mpr ⟨hw₀, Finset.not_disjoint_iff.mpr ⟨c.color u_any w₀,
        mem_image.mpr ⟨u_any, hu_any, rfl⟩, mem_image.mpr ⟨u_any, hu_any, rfl⟩⟩⟩
    have hc : blk.card = (W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀))).card - 1 :=
      Finset.card_erase_of_mem hmem_w0
    have hpos_f : 0 < (W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀))).card := Finset.card_pos.mpr ⟨w₀, hmem_w0⟩
    have harith : a * (a * t - 1) + 1 = a ^ 2 * t - a + 1 := by
      zify [show 1 ≤ a * t by nlinarith, show a ≤ a ^ 2 * t by nlinarith]; ring
    omega
  have hgreedy : ∀ j : ℕ, j ≤ b → ∃ B ⊆ W0, B.card = j ∧
      (B : Set (Fin n)).Pairwise (fun w₁ w₂ => Disjoint (pal w₁) (pal w₂)) := by
    intro j hj; induction j with
    | zero => exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
    | succ j ih =>
      rcases ih (by omega) with ⟨B, hBW, hBc, hBpw⟩
      let forbidden := B.biUnion (fun w₀ => W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀)))
      have hforb_le : forbidden.card ≤ j * (a ^ 2 * t - a + 1) := by
        calc forbidden.card ≤ ∑ w₀ ∈ B, (W0.filter (fun w => ¬ Disjoint (pal w) (pal w₀))).card := Finset.card_biUnion_le
          _ ≤ ∑ _w₀ ∈ B, (a ^ 2 * t - a + 1) := Finset.sum_le_sum fun w₀ hw₀ => hblock_le w₀ (hBW hw₀)
          _ = j * (a ^ 2 * t - a + 1) := by simp [hBc]
      have hlt_W0 : forbidden.card < W0.card := by
        have hstep1 : j * (a ^ 2 * t - a + 1) ≤ (b - 1) * (a ^ 2 * t - a + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have hgap : (b - 1) * (a ^ 2 * t - a + 1) < n - a - a * (a - 1) / 2 * (t - 1) := by
          rw [hn]; exact kab_gap_arith a b t m ha hb ht hm
        omega
      have hsub_forb : forbidden ⊆ W0 := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ W0
      have hne_rem : (W0 \ forbidden).Nonempty := Finset.card_pos.mp (by
        have hsd := Finset.card_sdiff_add_card_eq_card hsub_forb
        omega)
      rcases hne_rem with ⟨w, hw⟩
      rcases mem_sdiff.mp hw with ⟨hwW0, hwnF⟩
      have hwnB : w ∉ B := fun hwB => hwnF (mem_biUnion.mpr ⟨w, hwB, mem_filter.mpr ⟨hwW0,
        Finset.not_disjoint_iff.mpr ⟨c.color (Classical.choose (Finset.card_pos.mp (by omega : 0 < A.card))) w,
          mem_image.mpr ⟨_, Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card)), rfl⟩,
          mem_image.mpr ⟨_, Classical.choose_spec (Finset.card_pos.mp (by omega : 0 < A.card)), rfl⟩⟩⟩⟩)
      have hdisj_w : ∀ w₀ ∈ B, Disjoint (pal w) (pal w₀) := fun w₀ hw₀ => by
        by_contra hnd; exact hwnF (mem_biUnion.mpr ⟨w₀, hw₀, mem_filter.mpr ⟨hwW0, hnd⟩⟩)
      refine ⟨insert w B, Finset.insert_subset hwW0 hBW, by rw [Finset.card_insert_of_notMem hwnB, hBc], ?_⟩
      intro x hx y hy hxy
      simp only [Finset.mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hxB <;> rcases hy with rfl | hyB
      · exact absurd rfl hxy
      · exact hdisj_w y hyB
      · exact (hdisj_w x hxB).symm
      · exact hBpw hxB hyB hxy
  rcases hgreedy b (le_refl b) with ⟨B, hBW, hBc, hBpw⟩
  -- Step 6: Build injective embedding f : Fin (a + b) ↪ Fin n and verify rainbow!
  let eA : Fin a ≃ A := Fintype.equivOfCardEq (by simp [hA_card])
  let eB : Fin b ≃ B := Fintype.equivOfCardEq (by simp [hBc])
  let ffn : Fin (a + b) → Fin n := fun i =>
    if hi : i.val < a then (eA ⟨i.val, hi⟩).1 else (eB ⟨i.val - a, by have := i.isLt; omega⟩).1
  have hAB_disj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y := fun x hx y hy e =>
    (mem_sdiff.mp (mem_filter.mp (hBW hy)).1).2 (e ▸ hx)
  have hfinj : Function.Injective ffn := fun i j heq => by
    by_cases hi : i.val < a <;> by_cases hj : j.val < a
    · dsimp [ffn] at heq; rw [dif_pos hi, dif_pos hj] at heq
      exact Fin.ext (by simpa using congrArg Fin.val (eA.injective (Subtype.ext heq)))
    · exfalso; dsimp [ffn] at heq; rw [dif_pos hi, dif_neg hj] at heq
      exact hAB_disj _ (eA ⟨i.val, hi⟩).2 _ (eB ⟨j.val - a, by have := j.isLt; omega⟩).2 heq
    · exfalso; dsimp [ffn] at heq; rw [dif_neg hi, dif_pos hj] at heq
      exact hAB_disj _ (eA ⟨j.val, hj⟩).2 _ (eB ⟨i.val - a, by have := i.isLt; omega⟩).2 heq.symm
    · dsimp [ffn] at heq; rw [dif_neg hi, dif_neg hj] at heq
      have := congrArg Fin.val (eB.injective (Subtype.ext heq)); dsimp at this; exact Fin.ext (by omega)
  refine ⟨⟨ffn, hfinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  have hnorm : ∀ u v : Fin (a + b), (graphKab a b).Adj u v →
      ∃ x y : Fin (a + b), s(u, v) = s(x, y) ∧ x.val < a ∧ ¬ y.val < a := fun u v huv => by
    by_cases hu : u.val < a
    · exact ⟨u, v, rfl, hu, fun hv => huv (by simp [hu, hv])⟩
    · exact ⟨v, u, Sym2.eq_swap, by by_contra hv; exact huv (by simp [hu, hv]), hu⟩
  rcases hnorm u₁ v₁ h1 with ⟨x₁, y₁, hs1, hx1, hy1⟩
  rcases hnorm u₂ v₂ h2 with ⟨x₂, y₂, hs2, hx2, hy2⟩
  have hcol_norm : c.color (ffn x₁) (ffn y₁) = c.color (ffn x₂) (ffn y₂) := by
    have hc_eq : ∀ u v x y : Fin (a + b), s(u, v) = s(x, y) → c.color (ffn u) (ffn v) = c.color (ffn x) (ffn y) := by
      intro u v x y hs; rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]
      · rw [e1, e2, c.symm]
    exact (hc_eq u₁ v₁ x₁ y₁ hs1).symm.trans (hcol.trans (hc_eq u₂ v₂ x₂ y₂ hs2))
  have hx1A : ffn x₁ ∈ A := by dsimp [ffn]; rw [dif_pos hx1]; exact (eA ⟨x₁.val, hx1⟩).2
  have hx2A : ffn x₂ ∈ A := by dsimp [ffn]; rw [dif_pos hx2]; exact (eA ⟨x₂.val, hx2⟩).2
  have hy1B : ffn y₁ ∈ B := by dsimp [ffn]; rw [dif_neg hy1]; exact (eB ⟨y₁.val - a, by have := y₁.isLt; omega⟩).2
  have hy2B : ffn y₂ ∈ B := by dsimp [ffn]; rw [dif_neg hy2]; exact (eB ⟨y₂.val - a, by have := y₂.isLt; omega⟩).2
  have hy_eq : y₁ = y₂ := by
    by_contra hne
    have hdisj := hBpw hy1B hy2B (hfinj.ne hne)
    exact Finset.disjoint_left.mp hdisj
      (mem_image.mpr ⟨ffn x₁, hx1A, rfl⟩)
      (mem_image.mpr ⟨ffn x₂, hx2A, hcol_norm.symm⟩)
  subst hy_eq
  have hx_eq : x₁ = x₂ :=
    hfinj ((mem_filter.mp (hBW hy1B)).2 hx1A hx2A hcol_norm)
  subst hx_eq
  rw [hs1, hs2]

/-! ### Section 3: Bounded-Degeneracy Universal Bipartite Disproof `∀ b ≥ 80, ¬ HasBalancedRainbowProperty (graphKab 6 b)` -/

section BoundedDegBipartite

/-- General 1-neighbor sequential step for `Idist0`: extending a partial distance-distinct
embedding on `S` to a new vertex `u ∉ S` adjacent to `w ∈ S` has at most `2*r*m - 2*e_prev` choices. -/
private lemma card_Idist_step_1nbr {k r m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (S : Finset (Fin k)) (u w : Fin k) (_hu : u ∉ S) (hw : w ∈ S) (_hadj : H.Adj u w)
    (e_prev : ℕ)
    (he : e_prev ≤ (H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S)).card)
    (g : Fin k → ZMod (2 * r * m + 1))
    (hg_inj : Set.InjOn g (S : Set (Fin k)))
    (hg_dd : ∀ u₁ ∈ S, ∀ v₁ ∈ S, ∀ u₂ ∈ S, ∀ v₂ ∈ S,
      H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      absDist r m (g u₁) (g v₁) = absDist r m (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) :
    (Finset.univ.filter (fun z : ZMod (2 * r * m + 1) =>
      (∀ x ∈ S, z ≠ g x) ∧
      (∀ e ∈ H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S),
        absDist r m z (g w) ≠ absDist r m (g e.out.1) (g e.out.2)))).card ≤
    2 * r * m - 2 * e_prev := by
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  let ES := H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S)
  let Dset : Finset (ZMod N) := ES.image (fun e => g e.out.1 - g e.out.2)
  let Forb : Finset (ZMod N) :=
    insert (g w) (ES.image (fun e => g w + (g e.out.1 - g e.out.2)) ∪
                  ES.image (fun e => g w - (g e.out.1 - g e.out.2)))
  have hmem1 : ∀ e : Sym2 (Fin k), e.out.1 ∈ e := fun e => by
    have h := Sym2.mem_mk_left e.out.1 e.out.2
    have ho : s(e.out.1, e.out.2) = e := by cases he : e.out; rw [← he]; exact Quot.out_eq e
    rwa [ho] at h
  have hmem2 : ∀ e : Sym2 (Fin k), e.out.2 ∈ e := fun e => by
    have h := Sym2.mem_mk_right e.out.1 e.out.2
    have ho : s(e.out.1, e.out.2) = e := by cases he : e.out; rw [← he]; exact Quot.out_eq e
    rwa [ho] at h
  have hadd_inj : Set.InjOn (fun e : Sym2 (Fin k) => g w + (g e.out.1 - g e.out.2)) (ES : Set _) := by
    intro e1 h1 e2 h2 heq
    have hsub : g e1.out.1 - g e1.out.2 = g e2.out.1 - g e2.out.2 := add_left_cancel heq
    have hd : absDist r m (g e1.out.1) (g e1.out.2) = absDist r m (g e2.out.1) (g e2.out.2) :=
      (absDist_eq_iff _ _ _ _).mpr (Or.inl hsub)
    have ho1 : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have ho2 : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have hm1 := (mem_filter.mp h1)
    have hm2 := (mem_filter.mp h2)
    have hs := hg_dd e1.out.1 (hm1.2 _ (hmem1 e1))
      e1.out.2 (hm1.2 _ (hmem2 e1))
      e2.out.1 (hm2.2 _ (hmem1 e2))
      e2.out.2 (hm2.2 _ (hmem2 e2))
      (SimpleGraph.mem_edgeFinset.mp (ho1 ▸ hm1.1)) (SimpleGraph.mem_edgeFinset.mp (ho2 ▸ hm2.1)) hd
    rw [← ho1, ← ho2, hs]
  have hsub_inj : Set.InjOn (fun e : Sym2 (Fin k) => g w - (g e.out.1 - g e.out.2)) (ES : Set _) := by
    intro e1 h1 e2 h2 heq
    have hsub : g e1.out.1 - g e1.out.2 = g e2.out.1 - g e2.out.2 := by linear_combination -heq
    have hd : absDist r m (g e1.out.1) (g e1.out.2) = absDist r m (g e2.out.1) (g e2.out.2) :=
      (absDist_eq_iff _ _ _ _).mpr (Or.inl hsub)
    have ho1 : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have ho2 : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have hm1 := mem_filter.mp h1
    have hm2 := mem_filter.mp h2
    have hs := hg_dd e1.out.1 (hm1.2 _ (hmem1 e1))
      e1.out.2 (hm1.2 _ (hmem2 e1))
      e2.out.1 (hm2.2 _ (hmem1 e2))
      e2.out.2 (hm2.2 _ (hmem2 e2))
      (SimpleGraph.mem_edgeFinset.mp (ho1 ▸ hm1.1)) (SimpleGraph.mem_edgeFinset.mp (ho2 ▸ hm2.1)) hd
    rw [← ho1, ← ho2, hs]
  have hdisj : Disjoint (ES.image (fun e => g w + (g e.out.1 - g e.out.2)))
      (ES.image (fun e => g w - (g e.out.1 - g e.out.2))) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    rcases mem_image.mp hz1 with ⟨e1, h1, rfl⟩
    rcases mem_image.mp hz2 with ⟨e2, h2, heq⟩
    have hsub : g e1.out.1 - g e1.out.2 = -(g e2.out.1 - g e2.out.2) := by linear_combination -heq
    have hd : absDist r m (g e1.out.1) (g e1.out.2) = absDist r m (g e2.out.1) (g e2.out.2) :=
      (absDist_eq_iff _ _ _ _).mpr (Or.inr hsub)
    have ho1 : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have ho2 : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have hm1 := mem_filter.mp h1
    have hm2 := mem_filter.mp h2
    have hs := hg_dd e1.out.1 (hm1.2 _ (hmem1 e1))
      e1.out.2 (hm1.2 _ (hmem2 e1))
      e2.out.1 (hm2.2 _ (hmem1 e2))
      e2.out.2 (hm2.2 _ (hmem2 e2))
      (SimpleGraph.mem_edgeFinset.mp (ho1 ▸ hm1.1)) (SimpleGraph.mem_edgeFinset.mp (ho2 ▸ hm2.1)) hd
    have he12 : e1 = e2 := by rw [← ho1, ← ho2, hs]
    subst he12
    have h2d : (2 : ZMod N) * (g e1.out.1 - g e1.out.2) = 0 := by linear_combination hsub
    have hcop : Nat.Coprime 2 N := Nat.coprime_two_left.mpr ⟨r * m, by dsimp [N]; ring⟩
    have hu2 : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop
    have hgeq : g e1.out.1 = g e1.out.2 := sub_eq_zero.mp (hu2.mul_right_eq_zero.mp h2d)
    have := hg_inj (hm1.2 _ (hmem1 e1))
      (hm1.2 _ (hmem2 e1)) hgeq
    exact H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (ho1 ▸ hm1.1)) this
  have hgw_nm : g w ∉ ES.image (fun e => g w + (g e.out.1 - g e.out.2)) ∪
      ES.image (fun e => g w - (g e.out.1 - g e.out.2)) := by
    intro hmem
    have hdiff0 : ∃ e ∈ ES, g e.out.1 = g e.out.2 := by
      rcases mem_union.mp hmem with h1 | h2
      · rcases mem_image.mp h1 with ⟨e, he, heq⟩; exact ⟨e, he, sub_eq_zero.mp (by linear_combination heq)⟩
      · rcases mem_image.mp h2 with ⟨e, he, heq⟩; exact ⟨e, he, sub_eq_zero.mp (by linear_combination -heq)⟩
    rcases hdiff0 with ⟨e, he, hgeq⟩
    have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have hm := mem_filter.mp he
    exact H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (ho ▸ hm.1))
      (hg_inj (hm.2 _ (hmem1 e)) (hm.2 _ (hmem2 e)) hgeq)
  have hForb_card : Forb.card = 2 * ES.card + 1 := by
    dsimp only [Forb]
    rw [Finset.card_insert_of_notMem hgw_nm, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injOn hadd_inj, Finset.card_image_of_injOn hsub_inj]
    ring
  have hsub : Finset.univ.filter (fun z : ZMod N =>
      (∀ x ∈ S, z ≠ g x) ∧
      (∀ e ∈ ES, absDist r m z (g w) ≠ absDist r m (g e.out.1) (g e.out.2))) ⊆
      Finset.univ \ Forb := by
    intro z hz; rcases mem_filter.mp hz with ⟨_, hneS, hneD⟩
    refine mem_sdiff.mpr ⟨mem_univ z, fun hf => ?_⟩
    simp only [Forb, mem_insert, mem_union, mem_image] at hf
    rcases hf with rfl | ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩
    · exact hneS w hw rfl
    · exact hneD e he ((absDist_eq_iff _ _ _ _).mpr (Or.inl (by ring)))
    · exact hneD e he ((absDist_eq_iff _ _ _ _).mpr (Or.inr (by ring)))
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Forb)
  rw [Finset.card_univ, ZMod.card, hForb_card] at hsd
  have hle := Finset.card_le_card hsub
  change e_prev ≤ ES.card at he
  have hsd' : (Finset.univ \ Forb).card + (2 * ES.card + 1) = 2 * r * m + 1 := by
    dsimp only [N] at hsd; exact hsd
  have hle' : (Finset.univ.filter (fun z : ZMod (2 * r * m + 1) =>
      (∀ x ∈ S, z ≠ g x) ∧
      (∀ e ∈ ES, absDist r m z (g w) ≠ absDist r m (g e.out.1) (g e.out.2)))).card ≤
      (Finset.univ \ Forb).card := hle
  change (Finset.univ.filter (fun z : ZMod (2 * r * m + 1) =>
      (∀ x ∈ S, z ≠ g x) ∧
      (∀ e ∈ ES, absDist r m z (g w) ≠ absDist r m (g e.out.1) (g e.out.2)))).card ≤
      2 * r * m - 2 * e_prev
  omega

/-- Generic sequential counting bound on `Idist0` along a vertex ordering `ord : Fin k ≃ Fin k`
with `ord 0 = v₀` and `b_prev i` lower-bounding the number of edges induced on `{ord 0, ..., ord (i-1)}`. -/
private lemma card_Idist0_le_prod_1nbr {k r m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (v₀ : Fin k) (ord : Fin k ≃ Fin k) (hord0 : ord ⟨0, v₀.pos⟩ = v₀)
    (b_prev : Fin k → ℕ)
    (hstep : ∀ i : Fin k, 0 < i.val →
      (∃ w : Fin k, (∃ j : Fin k, j.val < i.val ∧ ord j = w) ∧ H.Adj (ord i) w) ∧
      b_prev i ≤ (H.edgeFinset.filter (fun ed => ∀ x ∈ ed, ∃ j : Fin k, j.val < i.val ∧ ord j = x)).card) :
    (Idist0 (r := r) (m := m) H v₀).card ≤
    ∏ i ∈ Finset.univ.filter (fun i : Fin k => 0 < i.val), (2 * r * m - 2 * b_prev i) := by
  classical
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have hk_pos : 0 < k := v₀.pos
  -- Build prefix sets S(t) = {ord j | j.val < t} and partial valid embeddings P(t)
  let S (t : ℕ) : Finset (Fin k) := (Finset.univ.filter (fun j : Fin k => j.val < t)).image ord
  let P (t : ℕ) : Finset (S t → ZMod N) :=
    Finset.univ.filter (fun g =>
      (∀ (hx : v₀ ∈ S t), g ⟨v₀, hx⟩ = 0) ∧
      Function.Injective g ∧
      ∀ (u₁ : S t) (v₁ : S t) (u₂ : S t) (v₂ : S t),
        H.Adj u₁.1 v₁.1 → H.Adj u₂.1 v₂.1 →
        absDist r m (g u₁) (g v₁) = absDist r m (g u₂) (g v₂) → s(u₁.1, v₁.1) = s(u₂.1, v₂.1))
  have hP1 : (P 1).card ≤ 1 := by
    have hS1 : S 1 = {v₀} := by
      ext x; simp only [S, mem_image, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have : j = ⟨0, hk_pos⟩ := Fin.ext (by change j.val = 0; omega)
        subst this; exact hord0
      · rintro rfl; exact ⟨⟨0, hk_pos⟩, by simp, hord0⟩
    refine Finset.card_le_one.mpr fun g₁ h1 g₂ h2 => ?_
    funext ⟨x, hx⟩
    have hx0 : x = v₀ := by rw [hS1] at hx; exact mem_singleton.mp hx
    subst hx0
    exact (mem_filter.mp h1).2.1 hx |>.trans ((mem_filter.mp h2).2.1 hx).symm
  have hPstep : ∀ t : ℕ, 1 ≤ t → ∀ htk : t < k,
      (P (t + 1)).card ≤ (P t).card * (2 * r * m - 2 * b_prev ⟨t, htk⟩) := by
    intro t ht1 htk
    let it : Fin k := ⟨t, htk⟩
    let u : Fin k := ord it
    have hu_nm : u ∉ S t := by
      intro h; rcases mem_image.mp h with ⟨j, hj, heq⟩
      have := ord.injective heq; have hjlt := (mem_filter.mp hj).2
      have : j.val = t := congrArg Fin.val this; omega
    have hSt1 : S (t + 1) = insert u (S t) := by
      ext x; simp only [S, mem_insert, mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩
        by_cases hjt : j.val = t
        · left; congr 1; exact Fin.ext hjt
        · right; exact ⟨j, by omega, rfl⟩
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨it, by dsimp [it]; omega, rfl⟩
        · exact ⟨j, by omega, rfl⟩
    rcases hstep it (by dsimp [it]; omega) with ⟨⟨w, ⟨jw, hjw, hw_eq⟩, hadj⟩, hb_le⟩
    have hw_in : w ∈ S t := mem_image.mpr ⟨jw, mem_filter.mpr ⟨mem_univ _, hjw⟩, hw_eq⟩
    let restrict (g : S (t + 1) → ZMod N) : S t → ZMod N :=
      fun x => g ⟨x.1, by rw [hSt1]; exact mem_insert_of_mem x.2⟩
    let evalU (g : S (t + 1) → ZMod N) : ZMod N :=
      g ⟨u, by rw [hSt1]; exact mem_insert_self u _⟩
    let Allowed (g₀ : S t → ZMod N) : Finset (ZMod N) :=
      Finset.univ.filter (fun z : ZMod N =>
        (∀ x : S t, z ≠ g₀ x) ∧
        (∀ e ∈ H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S t),
          absDist r m z (g₀ ⟨w, hw_in⟩) ≠
            absDist r m (if h : e.out.1 ∈ S t then g₀ ⟨e.out.1, h⟩ else 0)
                        (if h : e.out.2 ∈ S t then g₀ ⟨e.out.2, h⟩ else 0)))
    have hfiber : ∀ g₀ ∈ P t, ((P (t + 1)).filter (fun g => restrict g = g₀)).card ≤ (Allowed g₀).card := by
      intro g₀ _
      refine Finset.card_le_card_of_injOn evalU ?_ ?_
      · intro g hg; rcases mem_filter.mp hg with ⟨hgP, hres⟩
        rcases (mem_filter.mp hgP).2 with ⟨_, hginj, hgdd⟩
        refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
        · intro x heq
          have : (⟨u, by rw [hSt1]; exact mem_insert_self u _⟩ : S (t + 1)) =
                 ⟨x.1, by rw [hSt1]; exact mem_insert_of_mem x.2⟩ :=
            hginj (by have := congrFun hres x; dsimp [restrict, evalU] at this ⊢; rw [← this] at heq; exact heq)
          exact hu_nm (by have := congrArg Subtype.val this; dsimp at this; rw [this]; exact x.2)
        · intro e he hd
          have hm := mem_filter.mp he
          have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
          have h1S : e.out.1 ∈ S t := hm.2 _ (by have h := Sym2.mem_mk_left e.out.1 e.out.2; rwa [ho] at h)
          have h2S : e.out.2 ∈ S t := hm.2 _ (by have h := Sym2.mem_mk_right e.out.1 e.out.2; rwa [ho] at h)
          have h1_eq : g ⟨e.out.1, by rw [hSt1]; exact mem_insert_of_mem h1S⟩ = g₀ ⟨e.out.1, h1S⟩ := congrFun hres ⟨e.out.1, h1S⟩
          have h2_eq : g ⟨e.out.2, by rw [hSt1]; exact mem_insert_of_mem h2S⟩ = g₀ ⟨e.out.2, h2S⟩ := congrFun hres ⟨e.out.2, h2S⟩
          have hw_eq' : g ⟨w, by rw [hSt1]; exact mem_insert_of_mem hw_in⟩ = g₀ ⟨w, hw_in⟩ := congrFun hres ⟨w, hw_in⟩
          simp only [dif_pos h1S, dif_pos h2S] at hd
          have hs := hgdd ⟨u, by rw [hSt1]; exact mem_insert_self u _⟩
            ⟨w, by rw [hSt1]; exact mem_insert_of_mem hw_in⟩
            ⟨e.out.1, by rw [hSt1]; exact mem_insert_of_mem h1S⟩
            ⟨e.out.2, by rw [hSt1]; exact mem_insert_of_mem h2S⟩
            hadj (SimpleGraph.mem_edgeFinset.mp (ho ▸ hm.1))
            (by rw [hw_eq', h1_eq, h2_eq]; exact hd)
          rcases Sym2.eq_iff.mp hs with ⟨a, _⟩ | ⟨a, _⟩
          · dsimp only at a; exact hu_nm (a ▸ h1S)
          · dsimp only at a; exact hu_nm (a ▸ h2S)
      · intro g₁ h1 g₂ h2 heq
        have hr1 := (mem_filter.mp h1).2; have hr2 := (mem_filter.mp h2).2
        funext ⟨x, hx⟩
        have hx' : x = u ∨ x ∈ S t := by rw [hSt1] at hx; exact mem_insert.mp hx
        rcases hx' with rfl | hxS
        · exact heq
        · exact (congrFun hr1 ⟨x, hxS⟩).trans (congrFun hr2 ⟨x, hxS⟩).symm
    have hAllow_le : ∀ g₀ ∈ P t, (Allowed g₀).card ≤ 2 * r * m - 2 * b_prev it := by
      intro g₀ hg₀
      rcases (mem_filter.mp hg₀).2 with ⟨_, hginj, hgdd⟩
      let gext : Fin k → ZMod N := fun x => if hx : x ∈ S t then g₀ ⟨x, hx⟩ else 0
      have hcard_eq : (Allowed g₀).card ≤
          (Finset.univ.filter (fun z : ZMod N =>
            (∀ x ∈ S t, z ≠ gext x) ∧
            (∀ e ∈ H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S t),
              absDist r m z (gext w) ≠ absDist r m (gext e.out.1) (gext e.out.2)))).card := by
        apply Finset.card_le_card; intro z hz; rcases mem_filter.mp hz with ⟨_, h1, h2⟩
        refine mem_filter.mpr ⟨mem_univ z, fun x hx => ?_, fun e he => ?_⟩
        · dsimp [gext]; rw [dif_pos hx]; exact h1 ⟨x, hx⟩
        · dsimp [gext]; rw [dif_pos hw_in]; exact h2 e he
      have hb_le' : b_prev it ≤ (H.edgeFinset.filter (fun ed => ∀ x ∈ ed, x ∈ S t)).card := by
        refine hb_le.trans (Finset.card_le_card fun ed hed => ?_)
        rcases mem_filter.mp hed with ⟨heE, hall⟩
        refine mem_filter.mpr ⟨heE, fun x hx => ?_⟩
        rcases hall x hx with ⟨j, hj, rfl⟩
        exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
      exact hcard_eq.trans (card_Idist_step_1nbr H (S t) u w hu_nm hw_in hadj (b_prev it) hb_le' gext
        (fun x hx y hy hxy => by
          have hx' : x ∈ S t := hx
          have hy' : y ∈ S t := hy
          have hxy' : g₀ ⟨x, hx'⟩ = g₀ ⟨y, hy'⟩ := by
            dsimp only [gext] at hxy; rw [dif_pos hx', dif_pos hy'] at hxy; exact hxy
          exact congrArg Subtype.val (hginj hxy'))
        (fun u₁ h1 v₁ hv1 u₂ h2 v₂ hv2 ha1 ha2 hd => by
          have h1' : u₁ ∈ S t := h1; have hv1' : v₁ ∈ S t := hv1
          have h2' : u₂ ∈ S t := h2; have hv2' : v₂ ∈ S t := hv2
          have hd' : absDist r m (g₀ ⟨u₁, h1'⟩) (g₀ ⟨v₁, hv1'⟩) = absDist r m (g₀ ⟨u₂, h2'⟩) (g₀ ⟨v₂, hv2'⟩) := by
            dsimp only [gext] at hd; rw [dif_pos h1', dif_pos hv1', dif_pos h2', dif_pos hv2'] at hd; exact hd
          exact hgdd ⟨u₁, h1'⟩ ⟨v₁, hv1'⟩ ⟨u₂, h2'⟩ ⟨v₂, hv2'⟩ ha1 ha2 hd'))
    have hsum : (P (t + 1)).card = ∑ g₀ ∈ P t, ((P (t + 1)).filter (fun g => restrict g = g₀)).card := by
      have hdisj : (P t : Set _).PairwiseDisjoint (fun g₀ => (P (t + 1)).filter (fun g => restrict g = g₀)) := by
        intro g₁ _ g₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro g h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [← Finset.card_biUnion hdisj]; congr 1; ext g; simp only [mem_biUnion, mem_filter]
      constructor
      · intro hg; exact ⟨restrict g, by
          rcases (mem_filter.mp hg).2 with ⟨hg0, hginj, hgdd⟩
          refine mem_filter.mpr ⟨mem_univ _, fun hv0 => hg0 (by rw [hSt1]; exact mem_insert_of_mem hv0),
            fun x y h => by
              have hval : (x : Fin k) = (y : Fin k) := congrArg (fun z : S (t + 1) => (z : Fin k)) (hginj h)
              exact Subtype.ext hval,
            fun u₁ v₁ u₂ v₂ ha1 ha2 hd => hgdd _ _ _ _ ha1 ha2 hd⟩, hg, rfl⟩
      · rintro ⟨_, _, hg, _⟩; exact hg
    rw [hsum]
    calc _ ≤ ∑ g₀ ∈ P t, (Allowed g₀).card := Finset.sum_le_sum hfiber
      _ ≤ ∑ _g₀ ∈ P t, (2 * r * m - 2 * b_prev it) := Finset.sum_le_sum hAllow_le
      _ = (P t).card * (2 * r * m - 2 * b_prev it) := by simp
  have hind : ∀ t : ℕ, 1 ≤ t → t ≤ k →
      (P t).card ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < t), (2 * r * m - 2 * b_prev i) := by
    intro t ht1 htk; induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht0 : t = 0
      · subst ht0
        have he : Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < 1) = ∅ := by
          ext i; simp; omega
        rw [he, Finset.prod_empty]; exact hP1
      · have ih' := ih (by omega) (by omega)
        have hst := hPstep t (by omega) (by omega)
        let it : Fin k := ⟨t, by omega⟩
        have hsplit : Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < t + 1) =
            insert it (Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < t)) := by
          ext i; simp only [mem_filter, mem_univ, true_and, mem_insert, it, Fin.ext_iff]; omega
        have hnm : it ∉ Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < t) := by
          simp [it]
        rw [hsplit, Finset.prod_insert hnm, mul_comm (2 * r * m - 2 * b_prev it)]
        exact hst.trans (Nat.mul_le_mul_right _ ih')
  have hPk := hind k hk_pos (le_refl k)
  have hSk : S k = Finset.univ := by
    ext x; simp only [S, mem_image, mem_filter, mem_univ, true_and, iff_true]
    exact ⟨ord.symm x, (ord.symm x).isLt, ord.apply_symm_apply x⟩
  have hEq_Id : (Idist0 (r := r) (m := m) H v₀).card ≤ (P k).card := by
    refine Finset.card_le_card_of_injOn (fun f => fun x : S k => f x.1) ?_ ?_
    · intro f hf; rcases (mem_filter.mp hf).2 with ⟨hf0, hfinj, hfdd⟩
      exact mem_filter.mpr ⟨mem_univ _, fun _ => hf0, fun x y h => Subtype.ext (hfinj h),
        fun u₁ v₁ u₂ v₂ ha1 ha2 hd => hfdd u₁.1 v₁.1 u₂.1 v₂.1 ha1 ha2 hd⟩
    · intro f₁ _ f₂ _ heq; funext x
      exact congrFun heq ⟨x, by rw [hSk]; exact mem_univ x⟩
  have hf_eq : Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < k) =
      Finset.univ.filter (fun i : Fin k => 0 < i.val) := by
    ext i; simp
  rw [hf_eq] at hPk
  exact hEq_Id.trans hPk

/-- Recursive product `∏_{j=1}^k (36*b - 12*j)` for `K_{6,b}` 1-neighbor bound. -/
private def pH_rec (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (36 * b - 12 * (k + 1)) * pH_rec b k

/-- Recursive product `∏_{j=1}^k (36*b - 12*j + 2)` for `K_{6,b}/e` 1-neighbor bound. -/
private def pHs_rec (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => (36 * b - 12 * (k + 1) + 2) * pHs_rec b k

private lemma prod_Ico_succ_top' {a b : ℕ} (h : a ≤ b) (f : ℕ → ℕ) :
    ∏ j ∈ Finset.Ico a (b + 1), f j = (∏ j ∈ Finset.Ico a b, f j) * f b := by
  have heq : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
    ext x; simp only [Finset.mem_Ico, mem_insert]; omega
  rw [heq, Finset.prod_insert (by simp), mul_comm]

private lemma pH_rec_eq_prod (b k : ℕ) :
    pH_rec b k = ∏ j ∈ Finset.Ico 1 (k + 1), (36 * b - 12 * j) := by
  induction k with
  | zero => simp [pH_rec]
  | succ k ih =>
    rw [pH_rec, ih, prod_Ico_succ_top' (Nat.succ_le_succ (Nat.zero_le k)), mul_comm]

private lemma pHs_rec_eq_prod (b k : ℕ) :
    pHs_rec b k = ∏ j ∈ Finset.Ico 1 (k + 1), (36 * b - 12 * j + 2) := by
  induction k with
  | zero => simp [pHs_rec]
  | succ k ih =>
    rw [pHs_rec, ih, prod_Ico_succ_top' (Nat.succ_le_succ (Nat.zero_le k)), mul_comm]

private lemma pH_rec_step (b : ℕ) (hb : 3 ≤ b) :
    pH_rec (b + 1) b * (24 * b + 12) * (24 * b + 24) =
    pH_rec b (b - 1) * (36 * b) * (36 * b + 12) * (36 * b + 24) := by
  rw [pH_rec_eq_prod, pH_rec_eq_prod]
  have h1 : ∏ j ∈ Finset.Ico 1 (b + 1), (36 * (b + 1) - 12 * j) =
      (∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j)) *
        ((36 * b) * (36 * b + 12) * (36 * b + 24)) := by
    have hsplit : Finset.Ico 1 (b + 1) = insert 1 (insert 2 (insert 3 (Finset.Ico 4 (b + 1)))) := by
      ext x; simp only [Finset.mem_Ico, mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : ∏ j ∈ Finset.Ico 4 (b + 1), (36 * (b + 1) - 12 * j) =
        ∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j) := by
      refine Finset.prod_bij (fun j _ => j - 3) ?_ ?_ ?_ ?_
      · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j1 h1 j2 h2 heq; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
      · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
        exact ⟨i + 3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hj).2; omega
    have he1 : 36 * (b + 1) - 12 * 1 = 36 * b + 24 := by omega
    have he2 : 36 * (b + 1) - 12 * 2 = 36 * b + 12 := by omega
    have he3 : 36 * (b + 1) - 12 * 3 = 36 * b := by omega
    rw [htail, he1, he2, he3]; ring
  have h2 : ∏ j ∈ Finset.Ico 1 (b - 1 + 1), (36 * b - 12 * j) =
      (∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j)) * ((24 * b + 24) * (24 * b + 12)) := by
    have hsplit : Finset.Ico 1 (b - 1 + 1) = insert (b - 1) (insert (b - 2) (Finset.Ico 1 (b - 2))) := by
      ext x; simp only [Finset.mem_Ico, mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
    have he1 : 36 * b - 12 * (b - 1) = 24 * b + 12 := by omega
    have he2 : 36 * b - 12 * (b - 2) = 24 * b + 24 := by omega
    rw [he1, he2]; ring
  rw [h1, h2]; ring

private lemma pHs_rec_step (b : ℕ) (hb : 3 ≤ b) :
    pHs_rec (b + 1) b * (24 * b + 14) * (24 * b + 26) =
    pHs_rec b (b - 1) * (36 * b + 2) * (36 * b + 14) * (36 * b + 26) := by
  rw [pHs_rec_eq_prod, pHs_rec_eq_prod]
  have h1 : ∏ j ∈ Finset.Ico 1 (b + 1), (36 * (b + 1) - 12 * j + 2) =
      (∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j + 2)) *
        ((36 * b + 2) * (36 * b + 14) * (36 * b + 26)) := by
    have hsplit : Finset.Ico 1 (b + 1) = insert 1 (insert 2 (insert 3 (Finset.Ico 4 (b + 1)))) := by
      ext x; simp only [Finset.mem_Ico, mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : ∏ j ∈ Finset.Ico 4 (b + 1), (36 * (b + 1) - 12 * j + 2) =
        ∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j + 2) := by
      refine Finset.prod_bij (fun j _ => j - 3) ?_ ?_ ?_ ?_
      · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro j1 h1 j2 h2 heq; have := (Finset.mem_Ico.mp h1).1; have := (Finset.mem_Ico.mp h2).1; omega
      · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
        exact ⟨i + 3, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; have := (Finset.mem_Ico.mp hj).1; have := (Finset.mem_Ico.mp hj).2; omega
    have he1 : 36 * (b + 1) - 12 * 1 + 2 = 36 * b + 26 := by omega
    have he2 : 36 * (b + 1) - 12 * 2 + 2 = 36 * b + 14 := by omega
    have he3 : 36 * (b + 1) - 12 * 3 + 2 = 36 * b + 2 := by omega
    rw [htail, he1, he2, he3]; ring
  have h2 : ∏ j ∈ Finset.Ico 1 (b - 1 + 1), (36 * b - 12 * j + 2) =
      (∏ j ∈ Finset.Ico 1 (b - 2), (36 * b - 12 * j + 2)) * ((24 * b + 26) * (24 * b + 14)) := by
    have hsplit : Finset.Ico 1 (b - 1 + 1) = insert (b - 1) (insert (b - 2) (Finset.Ico 1 (b - 2))) := by
      ext x; simp only [Finset.mem_Ico, mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp)]
    have he1 : 36 * b - 12 * (b - 1) + 2 = 24 * b + 14 := by omega
    have he2 : 36 * b - 12 * (b - 2) + 2 = 24 * b + 26 := by omega
    rw [he1, he2]; ring
  rw [h1, h2]; ring

/-- Exact binomial step for `r = 3`: `67 * C(3m, m) ≤ 10 * C(3(m+1), m+1)` for all `m ≥ 67`.
(Limit ratio is `27/4 = 6.75 > 67/10 = 6.7`!) -/
private lemma choose_3m_step (m : ℕ) (hm : 67 ≤ m) :
    67 * (3 * m).choose m ≤ 10 * (3 * (m + 1)).choose (m + 1) := by
  have h1 : (3 * (m + 1)).choose (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1)) =
      (3 * m).choose m * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) := by
    have hstep1 : (3 * m + 1).choose m * (2 * m + 1) = (3 * m).choose m * (3 * m + 1) := by
      have hs1 := Nat.choose_symm (show m ≤ 3 * m by omega)
      have hs2 := Nat.choose_symm (show m ≤ 3 * m + 1 by omega)
      rw [show 3 * m - m = 2 * m by omega] at hs1
      rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at hs2
      rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (3 * m) (2 * m); linarith
    have hstep2 : (3 * m + 2).choose m * (2 * m + 2) = (3 * m + 1).choose m * (3 * m + 2) := by
      have hs1 := Nat.choose_symm (show m ≤ 3 * m + 1 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 3 * m + 2 by omega)
      rw [show 3 * m + 1 - m = 2 * m + 1 by omega] at hs1
      rw [show 3 * m + 2 - m = 2 * m + 2 by omega] at hs2
      rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (3 * m + 1) (2 * m + 1); linarith
    have hstep3 : (3 * m + 3).choose (m + 1) * (m + 1) = (3 * m + 2).choose m * (3 * m + 3) := by
      have h := Nat.add_one_mul_choose_eq (3 * m + 2) m; linarith
    rw [show 3 * (m + 1) = 3 * m + 3 by ring]
    calc (3 * m + 3).choose (m + 1) * ((m + 1) * (2 * m + 2) * (2 * m + 1))
        = ((3 * m + 3).choose (m + 1) * (m + 1)) * (2 * m + 2) * (2 * m + 1) := by ring
      _ = ((3 * m + 2).choose m * (2 * m + 2)) * (3 * m + 3) * (2 * m + 1) := by rw [hstep3]; ring
      _ = ((3 * m + 1).choose m * (2 * m + 1)) * (3 * m + 3) * (3 * m + 2) := by rw [hstep2]; ring
      _ = (3 * m).choose m * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) := by rw [hstep1]; ring
  set D := (m + 1) * (2 * m + 2) * (2 * m + 1)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hpoly : 67 * D ≤ 10 * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1)) := by
    dsimp [D]
    rcases (show ∃ d : ℕ, m = 67 + d from ⟨m - 67, by omega⟩) with ⟨d, rfl⟩
    have heq : 10 * ((3 * (67 + d) + 3) * (3 * (67 + d) + 2) * (3 * (67 + d) + 1)) =
        67 * ((67 + d + 1) * (2 * (67 + d) + 2) * (2 * (67 + d) + 1)) +
        (2 * (68 + d) * (d * d + 68 * d + 30)) := by ring
    omega
  have hmul : (67 * (3 * m).choose m) * D ≤ (10 * (3 * (m + 1)).choose (m + 1)) * D := by
    calc (67 * (3 * m).choose m) * D = (3 * m).choose m * (67 * D) := by ring
      _ ≤ (3 * m).choose m * (10 * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1))) := Nat.mul_le_mul_left _ hpoly
      _ = 10 * ((3 * m).choose m * ((3 * m + 3) * (3 * m + 2) * (3 * m + 1))) := by ring
      _ = 10 * ((3 * (m + 1)).choose (m + 1) * D) := by rw [h1]
      _ = (10 * (3 * (m + 1)).choose (m + 1)) * D := by ring
  exact Nat.le_of_mul_le_mul_right hmul hDpos

private lemma choose_18b_step (b : ℕ) (hb : 12 ≤ b) :
    67 ^ 6 * (18 * b).choose (6 * b) ≤ 10 ^ 6 * (18 * (b + 1)).choose (6 * (b + 1)) := by
  have hit : ∀ (m k : ℕ), 67 ≤ m → 67 ^ k * (3 * m).choose m ≤ 10 ^ k * (3 * (m + k)).choose (m + k) := by
    intro m k hm; induction k with
    | zero => simp
    | succ k ih =>
      have hst := choose_3m_step (m + k) (by omega)
      calc 67 ^ (k + 1) * (3 * m).choose m = 67 * (67 ^ k * (3 * m).choose m) := by ring
        _ ≤ 67 * (10 ^ k * (3 * (m + k)).choose (m + k)) := Nat.mul_le_mul_left _ ih
        _ = 10 ^ k * (67 * (3 * (m + k)).choose (m + k)) := by ring
        _ ≤ 10 ^ k * (10 * (3 * (m + k + 1)).choose (m + k + 1)) := Nat.mul_le_mul_left _ hst
        _ = 10 ^ (k + 1) * (3 * (m + (k + 1))).choose (m + (k + 1)) := by ring
  have h := hit (6 * b) 6 (by omega)
  rwa [show 3 * (6 * b) = 18 * b by ring, show 3 * (6 * b + 6) = 18 * (b + 1) by ring,
       show 6 * b + 6 = 6 * (b + 1) by ring] at h

private lemma base_K6_80_H_fac :
    50 * ((36 * 80) ^ 6 * pH_rec 80 79 * 3 ^ 480) * (Nat.factorial 480 * Nat.factorial 960) <
    2 * (Nat.factorial 6 * Nat.factorial 80) * Nat.factorial 1440 := by decide +kernel

private lemma base_K6_80_Hs_fac :
    50 * ((36 * 80) ^ 5 * pHs_rec 80 79 * (12 * 80 + 1) * 3 ^ 479) * (Nat.factorial 480 * Nat.factorial 960) <
    49 * (2 * (Nat.factorial 5 * Nat.factorial 79) * Nat.factorial 1440) := by decide +kernel

private lemma base_K6_80_H :
    50 * ((36 * 80) ^ 6 * pH_rec 80 79 * 3 ^ 480) <
    2 * (Nat.factorial 6 * Nat.factorial 80) * (1440).choose 480 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 480 ≤ 1440 by decide)
  rw [show 1440 - 480 = 960 by decide] at hfac
  have hpos : 0 < Nat.factorial 480 * Nat.factorial 960 := by positivity
  exact lt_of_mul_lt_mul_right (by
    calc _ < 2 * (Nat.factorial 6 * Nat.factorial 80) * Nat.factorial 1440 := base_K6_80_H_fac
      _ = 2 * (Nat.factorial 6 * Nat.factorial 80) * ((1440).choose 480 * Nat.factorial 480 * Nat.factorial 960) := by rw [← hfac]
      _ = _ := by ring) (Nat.zero_le _)

private lemma base_K6_80_Hs :
    50 * ((36 * 80) ^ 5 * pHs_rec 80 79 * (12 * 80 + 1) * 3 ^ 479) <
    49 * (2 * (Nat.factorial 5 * Nat.factorial 79) * (1440).choose 480) := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 480 ≤ 1440 by decide)
  rw [show 1440 - 480 = 960 by decide] at hfac
  exact lt_of_mul_lt_mul_right (by
    calc _ < 49 * (2 * (Nat.factorial 5 * Nat.factorial 79) * Nat.factorial 1440) := base_K6_80_Hs_fac
      _ = 49 * (2 * (Nat.factorial 5 * Nat.factorial 79) * ((1440).choose 480 * Nat.factorial 480 * Nat.factorial 960)) := by rw [← hfac]
      _ = _ := by ring) (Nat.zero_le _)

private lemma harith_K6b_H_all (k : ℕ) (hk : 80 ≤ k) :
    50 * ((36 * k) ^ 6 * pH_rec k (k - 1) * 3 ^ (6 * k)) <
    2 * (Nat.factorial 6 * Nat.factorial k) * (18 * k).choose (6 * k) := by
  induction hk with
  | refl =>
    have := base_K6_80_H
    rwa [show 36 * 80 = 36 * 80 by rfl, show 80 - 1 = 79 by decide,
         show 6 * 80 = 480 by decide, show 18 * 80 = 1440 by decide]
  | @step j hj ih =>
    have hj' : 80 ≤ j := hj
    have hpow6 : 25 * (j + 1) ^ 6 ≤ 27 * j ^ 6 := by
      have h1 : 80 * (j + 1) ≤ 81 * j := by omega
      have h2 := Nat.pow_le_pow_left h1 6
      rw [mul_pow, mul_pow] at h2
      have h81 : 25 * 81 ^ 6 ≤ 27 * 80 ^ 6 := by decide
      have h3 : 80 ^ 6 * (25 * (j + 1) ^ 6) ≤ 80 ^ 6 * (27 * j ^ 6) := by
        calc 80 ^ 6 * (25 * (j + 1) ^ 6) = 25 * (80 ^ 6 * (j + 1) ^ 6) := by ring
          _ ≤ 25 * (81 ^ 6 * j ^ 6) := Nat.mul_le_mul_left _ h2
          _ = (25 * 81 ^ 6) * j ^ 6 := by ring
          _ ≤ (27 * 80 ^ 6) * j ^ 6 := Nat.mul_le_mul_right _ h81
          _ = 80 ^ 6 * (27 * j ^ 6) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    have hp := pH_rec_step j (by omega)
    have hch := choose_18b_step j (by omega)
    have hfac : Nat.factorial (j + 1) = (j + 1) * Nat.factorial j := Nat.factorial_succ j
    have hprod_le : (36 * j) * (36 * j + 12) * (36 * j + 24) ≤
        81 * ((24 * j + 12) * (24 * j + 24) * (j + 1)) := by
      have heq : 81 * ((24 * j + 12) * (24 * j + 24) * (j + 1)) =
          (36 * j) * (36 * j + 12) * (36 * j + 24) +
          (69984 * j ^ 2 + 82944 * j + 23328) := by ring
      rw [heq]; exact Nat.le_add_right _ _
    have hstep :
        (25 * ((24 * j + 12) * (24 * j + 24))) * (50 * ((36 * (j + 1)) ^ 6 * pH_rec (j + 1) j * 3 ^ (6 * (j + 1)))) <
        (25 * ((24 * j + 12) * (24 * j + 24))) * (2 * (Nat.factorial 6 * Nat.factorial (j + 1)) * (18 * (j + 1)).choose (6 * (j + 1))) := by
      have hLHS : (25 * ((24 * j + 12) * (24 * j + 24))) * (50 * ((36 * (j + 1)) ^ 6 * pH_rec (j + 1) j * 3 ^ (6 * (j + 1)))) =
          50 * (36 ^ 6 * (25 * (j + 1) ^ 6) * (pH_rec (j + 1) j * (24 * j + 12) * (24 * j + 24)) * 3 ^ (6 * j) * 3 ^ 6) := by
        rw [mul_pow, show 6 * (j + 1) = 6 * j + 6 by ring, pow_add]; ring
      rw [hLHS, hp]
      calc 50 * (36 ^ 6 * (25 * (j + 1) ^ 6) * (pH_rec j (j - 1) * (36 * j) * (36 * j + 12) * (36 * j + 24)) * 3 ^ (6 * j) * 3 ^ 6)
          ≤ 50 * (36 ^ 6 * (27 * j ^ 6) * (pH_rec j (j - 1) * (81 * ((24 * j + 12) * (24 * j + 24) * (j + 1)))) * 3 ^ (6 * j) * 3 ^ 6) := by
              apply Nat.mul_le_mul_left
              have ha : (25 * (j + 1) ^ 6) * (pH_rec j (j - 1) * ((36 * j) * (36 * j + 12) * (36 * j + 24))) ≤
                  (27 * j ^ 6) * (pH_rec j (j - 1) * (81 * ((24 * j + 12) * (24 * j + 24) * (j + 1)))) :=
                Nat.mul_le_mul hpow6 (Nat.mul_le_mul_left _ hprod_le)
              calc _ = 36 ^ 6 * ((25 * (j + 1) ^ 6) * (pH_rec j (j - 1) * ((36 * j) * (36 * j + 12) * (36 * j + 24)))) * (3 ^ (6 * j) * 3 ^ 6) := by ring
                _ ≤ 36 ^ 6 * ((27 * j ^ 6) * (pH_rec j (j - 1) * (81 * ((24 * j + 12) * (24 * j + 24) * (j + 1))))) * (3 ^ (6 * j) * 3 ^ 6) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ha)
                _ = _ := by ring
        _ = (27 * 81 * 3 ^ 6) * ((j + 1) * (24 * j + 12) * (24 * j + 24)) *
              (50 * ((36 * j) ^ 6 * pH_rec j (j - 1) * 3 ^ (6 * j))) := by rw [mul_pow]; ring
        _ < (27 * 81 * 3 ^ 6) * ((j + 1) * (24 * j + 12) * (24 * j + 24)) *
              (2 * (Nat.factorial 6 * Nat.factorial j) * (18 * j).choose (6 * j)) :=
              Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
        _ = ((24 * j + 12) * (24 * j + 24)) * (2 * (Nat.factorial 6 * ((j + 1) * Nat.factorial j))) *
              ((27 * 81 * 3 ^ 6) * (18 * j).choose (6 * j)) := by ring
        _ ≤ ((24 * j + 12) * (24 * j + 24)) * (2 * (Nat.factorial 6 * Nat.factorial (j + 1))) *
              (25 * (18 * (j + 1)).choose (6 * (j + 1))) := by
              rw [hfac]; apply Nat.mul_le_mul_left
              have hconst : 10 ^ 6 * (27 * 81 * 3 ^ 6) ≤ 25 * 67 ^ 6 := by decide
              have hmul : 10 ^ 6 * ((27 * 81 * 3 ^ 6) * (18 * j).choose (6 * j)) ≤
                  10 ^ 6 * (25 * (18 * (j + 1)).choose (6 * (j + 1))) :=
                calc 10 ^ 6 * ((27 * 81 * 3 ^ 6) * (18 * j).choose (6 * j))
                    = (10 ^ 6 * (27 * 81 * 3 ^ 6)) * (18 * j).choose (6 * j) := by ring
                  _ ≤ (25 * 67 ^ 6) * (18 * j).choose (6 * j) := Nat.mul_le_mul_right _ hconst
                  _ = 25 * (67 ^ 6 * (18 * j).choose (6 * j)) := by ring
                  _ ≤ 25 * (10 ^ 6 * (18 * (j + 1)).choose (6 * (j + 1))) := Nat.mul_le_mul_left _ hch
                  _ = 10 ^ 6 * (25 * (18 * (j + 1)).choose (6 * (j + 1))) := by ring
              exact Nat.le_of_mul_le_mul_left hmul (by decide)
        _ = _ := by ring
    have := lt_of_mul_lt_mul_left hstep (Nat.zero_le _)
    simpa [Nat.add_sub_cancel] using this

private lemma harith_K6b_Hs_all (k : ℕ) (hk : 80 ≤ k) :
    50 * ((36 * k) ^ 5 * pHs_rec k (k - 1) * (12 * k + 1) * 3 ^ (6 * k - 1)) <
    49 * (2 * (Nat.factorial 5 * Nat.factorial (k - 1)) * (18 * k).choose (6 * k)) := by
  induction hk with
  | refl =>
    have := base_K6_80_Hs
    rwa [show 80 - 1 = 79 by decide, show 6 * 80 - 1 = 479 by decide, show 18 * 80 = 1440 by decide,
         show 6 * 80 = 480 by decide]
  | @step j hj ih =>
    have hj' : 80 ≤ j := hj
    have hpow5 : 25 * (j + 1) ^ 5 ≤ 27 * j ^ 5 := by
      have h1 : 80 * (j + 1) ≤ 81 * j := by omega
      have h2 := Nat.pow_le_pow_left h1 5
      rw [mul_pow, mul_pow] at h2
      have h81 : 25 * 81 ^ 5 ≤ 27 * 80 ^ 5 := by decide
      have h3 : 80 ^ 5 * (25 * (j + 1) ^ 5) ≤ 80 ^ 5 * (27 * j ^ 5) := by
        calc 80 ^ 5 * (25 * (j + 1) ^ 5) = 25 * (80 ^ 5 * (j + 1) ^ 5) := by ring
          _ ≤ 25 * (81 ^ 5 * j ^ 5) := Nat.mul_le_mul_left _ h2
          _ = (25 * 81 ^ 5) * j ^ 5 := by ring
          _ ≤ (27 * 80 ^ 5) * j ^ 5 := Nat.mul_le_mul_right _ h81
          _ = 80 ^ 5 * (27 * j ^ 5) := by ring
      exact Nat.le_of_mul_le_mul_left h3 (by decide)
    have hlin' : 10 * (12 * (j + 1) + 1) ≤ 11 * (12 * j + 1) := by omega
    have hp := pHs_rec_step j (by omega)
    have hch := choose_18b_step j (by omega)
    have hfac : Nat.factorial j = j * Nat.factorial (j - 1) := (Nat.mul_factorial_pred (by omega)).symm
    have hprod_le : (36 * j + 2) * (36 * j + 14) * (36 * j + 26) ≤
        81 * ((24 * j + 14) * (24 * j + 26) * j) := by
      rcases (show ∃ d : ℕ, j = 1 + d from ⟨j - 1, by omega⟩) with ⟨d, rfl⟩
      have heq : 81 * ((24 * (1 + d) + 14) * (24 * (1 + d) + 26) * (1 + d)) =
          (36 * (1 + d) + 2) * (36 * (1 + d) + 14) * (36 * (1 + d) + 26) +
          (23328 * d ^ 2 + 60156 * d + 36100) := by ring
      rw [heq]; exact Nat.le_add_right _ _
    have hstep :
        ((24 * j + 14) * (24 * j + 26) * 250) *
          (50 * ((36 * (j + 1)) ^ 5 * pHs_rec (j + 1) j * (12 * (j + 1) + 1) * 3 ^ (6 * (j + 1) - 1))) <
        ((24 * j + 14) * (24 * j + 26) * 250) *
          (49 * (2 * (Nat.factorial 5 * Nat.factorial j) * (18 * (j + 1)).choose (6 * (j + 1)))) := by
      have hLHS :
          ((24 * j + 14) * (24 * j + 26) * 250) *
            (50 * ((36 * (j + 1)) ^ 5 * pHs_rec (j + 1) j * (12 * (j + 1) + 1) * 3 ^ (6 * (j + 1) - 1))) =
          50 * (36 ^ 5 * (25 * (j + 1) ^ 5) * (pHs_rec (j + 1) j * (24 * j + 14) * (24 * j + 26)) *
            (10 * (12 * (j + 1) + 1)) * 3 ^ (6 * j - 1) * 3 ^ 6) := by
        rw [mul_pow, show 6 * (j + 1) - 1 = (6 * j - 1) + 6 by omega, pow_add]; ring
      rw [hLHS, hp]
      calc 50 * (36 ^ 5 * (25 * (j + 1) ^ 5) * (pHs_rec j (j - 1) * (36 * j + 2) * (36 * j + 14) * (36 * j + 26)) *
              (10 * (12 * (j + 1) + 1)) * 3 ^ (6 * j - 1) * 3 ^ 6)
          ≤ 50 * (36 ^ 5 * (27 * j ^ 5) * (pHs_rec j (j - 1) * (81 * ((24 * j + 14) * (24 * j + 26) * j))) *
              (11 * (12 * j + 1)) * 3 ^ (6 * j - 1) * 3 ^ 6) := by
              apply Nat.mul_le_mul_left
              have hA : (25 * (j + 1) ^ 5) * (pHs_rec j (j - 1) * ((36 * j + 2) * (36 * j + 14) * (36 * j + 26))) ≤
                  (27 * j ^ 5) * (pHs_rec j (j - 1) * (81 * ((24 * j + 14) * (24 * j + 26) * j))) :=
                Nat.mul_le_mul hpow5 (Nat.mul_le_mul_left _ hprod_le)
              have hB := Nat.mul_le_mul hA hlin'
              calc _ = 36 ^ 5 * ((25 * (j + 1) ^ 5) * (pHs_rec j (j - 1) * ((36 * j + 2) * (36 * j + 14) * (36 * j + 26))) *
                        (10 * (12 * (j + 1) + 1))) * (3 ^ (6 * j - 1) * 3 ^ 6) := by ring
                _ ≤ 36 ^ 5 * ((27 * j ^ 5) * (pHs_rec j (j - 1) * (81 * ((24 * j + 14) * (24 * j + 26) * j))) *
                        (11 * (12 * j + 1))) * (3 ^ (6 * j - 1) * 3 ^ 6) :=
                      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hB)
                _ = _ := by ring
        _ = (27 * 81 * 11 * 3 ^ 6) * (j * (24 * j + 14) * (24 * j + 26)) *
              (50 * ((36 * j) ^ 5 * pHs_rec j (j - 1) * (12 * j + 1) * 3 ^ (6 * j - 1))) := by rw [mul_pow]; ring
        _ < (27 * 81 * 11 * 3 ^ 6) * (j * (24 * j + 14) * (24 * j + 26)) *
              (49 * (2 * (Nat.factorial 5 * Nat.factorial (j - 1)) * (18 * j).choose (6 * j))) :=
              Nat.mul_lt_mul_of_pos_left ih (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)))
        _ = ((24 * j + 14) * (24 * j + 26)) * (49 * (2 * (Nat.factorial 5 * (j * Nat.factorial (j - 1))))) *
              ((27 * 81 * 11 * 3 ^ 6) * (18 * j).choose (6 * j)) := by ring
        _ ≤ ((24 * j + 14) * (24 * j + 26)) * (49 * (2 * (Nat.factorial 5 * Nat.factorial j))) *
              (250 * (18 * (j + 1)).choose (6 * (j + 1))) := by
              rw [hfac]; apply Nat.mul_le_mul_left
              have hconst : 10 ^ 5 * (27 * 81 * 11 * 3 ^ 6) ≤ 25 * 67 ^ 6 := by decide
              have hmul : 10 ^ 6 * ((27 * 81 * 11 * 3 ^ 6) * (18 * j).choose (6 * j)) ≤
                  10 ^ 6 * (250 * (18 * (j + 1)).choose (6 * (j + 1))) :=
                calc 10 ^ 6 * ((27 * 81 * 11 * 3 ^ 6) * (18 * j).choose (6 * j))
                    = (10 * (10 ^ 5 * (27 * 81 * 11 * 3 ^ 6))) * (18 * j).choose (6 * j) := by ring
                  _ ≤ (10 * (25 * 67 ^ 6)) * (18 * j).choose (6 * j) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 hconst)
                  _ = 250 * (67 ^ 6 * (18 * j).choose (6 * j)) := by ring
                  _ ≤ 250 * (10 ^ 6 * (18 * (j + 1)).choose (6 * (j + 1))) := Nat.mul_le_mul_left _ hch
                  _ = 10 ^ 6 * (250 * (18 * (j + 1)).choose (6 * (j + 1))) := by ring
              exact Nat.le_of_mul_le_mul_left hmul (by decide)
        _ = _ := by ring
    have := lt_of_mul_lt_mul_left hstep (Nat.zero_le _)
    simpa [Nat.add_sub_cancel] using this

private lemma harith_K6b_ge_80 (b : ℕ) (hb : 80 ≤ b) :
    ((36 * b) ^ 6 * pH_rec b (b - 1) * (6 * b).choose (6 * b) * 3 ^ (6 * b)) *
      (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * (18 * b).choose (6 * b - 1)) +
    ((36 * b) ^ 5 * pHs_rec b (b - 1) * (6 * b).choose (6 * b - 1) * 3 ^ (6 * b - 1)) *
      (2 * (Nat.factorial 6 * Nat.factorial b) * (18 * b).choose (6 * b)) <
    (2 * (Nat.factorial 6 * Nat.factorial b) * (18 * b).choose (6 * b)) *
      (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * (18 * b).choose (6 * b - 1)) := by
  have hrel : (18 * b).choose (6 * b - 1) * (12 * b + 1) = (18 * b).choose (6 * b) * (6 * b) := by
    have h := Nat.choose_succ_right_eq (18 * b) (6 * b - 1)
    rw [show 6 * b - 1 + 1 = 6 * b by omega, show 18 * b - (6 * b - 1) = 12 * b + 1 by omega] at h
    exact h.symm
  have hch_sub : (6 * b).choose (6 * b - 1) = 6 * b := by
    rw [← Nat.choose_symm (by omega : 6 * b - 1 ≤ 6 * b), show 6 * b - (6 * b - 1) = 1 by omega, Nat.choose_one_right]
  rw [Nat.choose_self (6 * b), mul_one, hch_sub]
  set N1 := (36 * b) ^ 6 * pH_rec b (b - 1) * 3 ^ (6 * b)
  set N2 := (36 * b) ^ 5 * pHs_rec b (b - 1) * (6 * b) * 3 ^ (6 * b - 1)
  set D1 := 2 * (Nat.factorial 6 * Nat.factorial b) * (18 * b).choose (6 * b)
  set D2 := 2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * (18 * b).choose (6 * b - 1)
  have h1 : 50 * N1 < D1 := harith_K6b_H_all b hb
  have h2 : 50 * N2 < 49 * D2 := by
    have hmul : (12 * b + 1) * (50 * N2) < (12 * b + 1) * (49 * D2) := by
      calc (12 * b + 1) * (50 * N2)
          = (6 * b) * (50 * ((36 * b) ^ 5 * pHs_rec b (b - 1) * (12 * b + 1) * 3 ^ (6 * b - 1))) := by dsimp [N2]; ring
        _ < (6 * b) * (49 * (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * (18 * b).choose (6 * b))) :=
              Nat.mul_lt_mul_of_pos_left (harith_K6b_Hs_all b hb) (by omega)
        _ = 49 * (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * ((18 * b).choose (6 * b) * (6 * b))) := by ring
        _ = 49 * (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * ((18 * b).choose (6 * b - 1) * (12 * b + 1))) := by rw [hrel]
        _ = _ := by dsimp [D2]; ring
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le _)
  have hcomb : ∀ a b' c d : ℕ, 50 * a < c → 50 * b' < 49 * d → a * d + b' * c < c * d :=
    fun a b' c d ha hb' => by nlinarith
  exact hcomb N1 N2 D1 D2 h1 h2

/-- Automorphism set of `graphKab 6 b` of exact size `6! * b!`. -/
private lemma exists_aut_K6b (b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (6 + b))),
      AutSet.card = Nat.factorial 6 * Nat.factorial b ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (6 + b), (graphKab 6 b).Adj (σ u) (σ v) ↔ (graphKab 6 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 6) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (6 + b)) := {
    toFun := fun u =>
      if hu : u.val < 6 then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨6 + (p.2 ⟨u.val - 6, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 6, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < 6 then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨6 + (p.2.symm ⟨v.val - 6, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 6, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < 6
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ 6 + (p.2 ⟨u.val - 6, by omega⟩).val < 6 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
        omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < 6
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ 6 + (p.2.symm ⟨v.val - 6, by omega⟩).val < 6 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (6 + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (6 + b)) => (f ⟨6 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  let AutSet : Finset (Equiv.Perm (Fin (6 + b))) := Finset.univ.image mkP
  refine ⟨AutSet, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (6 + b), ((mkP p x).val < 6) ↔ (x.val < 6) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < 6
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < 6) ≠ ((mkP p v).val < 6) ↔ (u.val < 6) ≠ (v.val < 6)
    simp only [hside]

/-- Automorphism set of `graphKabContract 6 b` of exact size `5! * (b - 1)!`. -/
private lemma exists_aut_K6bContract (b : ℕ) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (6 + b - 1))),
      AutSet.card = Nat.factorial 5 * Nat.factorial (b - 1) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (6 + b - 1),
        (graphKabContract 6 b).Adj (σ u) (σ v) ↔ (graphKabContract 6 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 5) × Equiv.Perm (Fin (b - 1))) : Equiv.Perm (Fin (6 + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < 6 then ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val, by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨6 + (p.2 ⟨u.val - 6, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 6, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < 6 then ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨6 + (p.2.symm ⟨v.val - 6, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 6, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < 6
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu, dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < 6 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
        · simp only [dif_neg h0, dif_neg hu, dif_neg (show 6 + (p.2 ⟨u.val - 6, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 6 + (p.2 ⟨u.val - 6, by omega⟩).val < 6 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < 6
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv, dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < 6 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
        · simp only [dif_neg h0, dif_neg hv, dif_neg (show 6 + (p.2.symm ⟨v.val - 6, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 6 + (p.2.symm ⟨v.val - 6, by omega⟩).val < 6 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (6 + b - 1)) => (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (6 + b - 1)) => (f ⟨6 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  let AutSet : Finset (Equiv.Perm (Fin (6 + b - 1))) := Finset.univ.image mkP
  refine ⟨AutSet, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have h0 : ∀ x : Fin (6 + b - 1), (mkP p x).val = 0 ↔ x.val = 0 := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 6 <;> simp [hx0, hx]
    have hside : ∀ x : Fin (6 + b - 1), ((mkP p x).val < 6) ↔ (x.val < 6) := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 6
        · rw [dif_pos hx]; have := (p.1 ⟨x.val - 1, by omega⟩).isLt; simp [hx]; omega
        · rw [dif_neg hx]; simp [hx]
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < 6) ≠ ((mkP p v).val < 6))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < 6) ≠ (v.val < 6)))
    simp only [(mkP p).injective.ne_iff, h0, hside]

/-- **Extension 2a — Bounded-Degeneracy Universal Bipartite Disproof**:
For EVERY `b ≥ 80`, the complete bipartite graph `K_{6,b}` (degeneracy 6!) fails `#811`! -/
theorem not_hasBalancedRainbowProperty_K6b (b : ℕ) (hb : 80 ≤ b) :
    ¬ HasBalancedRainbowProperty (graphKab 6 b) := by
  have hm : 6 * b = 6 * b := rfl
  let v1 : Fin (6 + b) := ⟨0, by omega⟩
  let v2 : Fin (6 + b - 1) := ⟨0, by omega⟩
  -- Ordering for K_{6,b}: 0, 6, 1, 2, 3, 4, 5, 7, 8, ..., 6 + b - 1
  let ord1_fn (i : Fin (6 + b)) : Fin (6 + b) :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val = 1 then ⟨6, by omega⟩
    else if h : i.val ≤ 6 then ⟨i.val - 1, by omega⟩
    else ⟨i.val, i.isLt⟩
  let ord1_inv (x : Fin (6 + b)) : Fin (6 + b) :=
    if x.val = 0 then ⟨0, by omega⟩
    else if x.val = 6 then ⟨1, by omega⟩
    else if h : x.val ≤ 5 then ⟨x.val + 1, by omega⟩
    else ⟨x.val, x.isLt⟩
  have hord1_fn_val : ∀ i : Fin (6 + b), (ord1_fn i).val =
      if i.val = 0 then 0 else if i.val = 1 then 6 else if i.val ≤ 6 then i.val - 1 else i.val := fun i => by
    dsimp only [ord1_fn]; split_ifs <;> rfl
  have hord1_inv_val : ∀ x : Fin (6 + b), (ord1_inv x).val =
      if x.val = 0 then 0 else if x.val = 6 then 1 else if x.val ≤ 5 then x.val + 1 else x.val := fun x => by
    dsimp only [ord1_inv]; split_ifs <;> rfl
  let ord1 : Fin (6 + b) ≃ Fin (6 + b) := ⟨ord1_fn, ord1_inv,
    fun i => by apply Fin.ext; rw [hord1_inv_val, hord1_fn_val]; have := i.isLt; split_ifs at * <;> omega,
    fun x => by apply Fin.ext; rw [hord1_fn_val, hord1_inv_val]; have := x.isLt; split_ifs at * <;> omega⟩
  let b1 : Fin (6 + b) → ℕ := fun i => if i.val ≤ 6 then 0 else 6 * (i.val - 6)
  have hId1 : (Idist0 (r := 3) (m := 6 * b) (graphKab 6 b) v1).card ≤ (36 * b) ^ 6 * pH_rec b (b - 1) := by
    have h := card_Idist0_le_prod_1nbr (r := 3) (m := 6 * b) (graphKab 6 b) v1 ord1 (by apply Fin.ext; change (ord1_fn _).val = 0; rw [hord1_fn_val]; simp) b1 (fun i hi => by
      constructor
      · by_cases h1 : i.val = 1
        · exact ⟨⟨0, by omega⟩, ⟨⟨0, by omega⟩, by omega, by apply Fin.ext; change (ord1_fn _).val = 0; rw [hord1_fn_val]; simp⟩,
            by change ((ord1_fn i).val < 6) ≠ (0 < 6); rw [hord1_fn_val]; simp [h1]⟩
        · by_cases h6 : i.val ≤ 6
          · exact ⟨⟨6, by omega⟩, ⟨⟨1, by omega⟩, by change 1 < i.val; have : 0 < i.val := hi; omega, by apply Fin.ext; change (ord1_fn _).val = 6; rw [hord1_fn_val]; simp⟩,
              by change ((ord1_fn i).val < 6) ≠ (6 < 6); rw [hord1_fn_val, if_neg (by omega), if_neg h1, if_pos h6]; have := hi; simp; omega⟩
          · exact ⟨⟨0, by omega⟩, ⟨⟨0, by omega⟩, by omega, by apply Fin.ext; change (ord1_fn _).val = 0; rw [hord1_fn_val]; simp⟩,
              by change ((ord1_fn i).val < 6) ≠ (0 < 6); rw [hord1_fn_val, if_neg (by omega), if_neg (by omega), if_neg h6]; simp; omega⟩
      · dsimp [b1]; by_cases h6 : i.val ≤ 6
        · rw [if_pos h6]; exact Nat.zero_le _
        · rw [if_neg h6]
          let S_edges : Finset (Fin 6 × Fin (i.val - 6)) := Finset.univ
          have hcard : S_edges.card = 6 * (i.val - 6) := by simp [S_edges]
          rw [← hcard]
          refine Finset.card_le_card_of_injOn
            (fun p => s(⟨p.1.val, by have := p.1.isLt; omega⟩, ⟨6 + p.2.val, by have := p.2.isLt; omega⟩))
            (fun p _ => by
              refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
                (by change (p.1.val < 6) ≠ (6 + p.2.val < 6); simp [p.1.isLt]), fun x hx => ?_⟩
              simp only [Sym2.mem_iff] at hx
              rcases hx with rfl | rfl
              · refine ⟨ord1_inv ⟨p.1.val, by have := p.1.isLt; omega⟩, ?_, ord1.apply_symm_apply _⟩
                rw [hord1_inv_val]; dsimp only; have := p.1.isLt; split_ifs <;> omega
              · refine ⟨ord1_inv ⟨6 + p.2.val, by have := p.2.isLt; omega⟩, ?_, ord1.apply_symm_apply _⟩
                rw [hord1_inv_val]; dsimp only; have := p.2.isLt; split_ifs <;> omega)
            (fun p1 _ p2 _ heq => by
              rcases Sym2.eq_iff.mp heq with ⟨a, c⟩ | ⟨a, _⟩
              · exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val a))
                  (Fin.ext (by have := congrArg Fin.val c; dsimp at this; omega))
              · exfalso; have := congrArg Fin.val a; dsimp at this; have := p1.1.isLt; omega))
    have hprod_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val), (2 * 3 * (6 * b) - 2 * b1 i) =
        (36 * b) ^ 6 * pH_rec b (b - 1) := by
      have hpart : Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val) =
          Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6) ∪
          Finset.univ.filter (fun i : Fin (6 + b) => 6 < i.val) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6))
          (Finset.univ.filter (fun i : Fin (6 + b) => 6 < i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega
      rw [hpart, Finset.prod_union hdisj]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6), (2 * 3 * (6 * b) - 2 * b1 i) = (36 * b) ^ 6 := by
        have hc : (Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6)).card = 6 := by
          refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin 6)).card = 6)
          exact Finset.card_bij (fun i hi => (⟨i.val - 1, by have := (mem_filter.mp hi).2; omega⟩ : Fin 6))
            (fun _ _ => mem_univ _)
            (fun i1 h1 i2 h2 heq => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; have := j.isLt; omega, by dsimp only; have := j.isLt; omega⟩, Fin.ext (by simp)⟩)
        have hpc : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6), (2 * 3 * (6 * b) - 2 * b1 i) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin (6 + b) => 0 < i.val ∧ i.val ≤ 6), (36 * b) :=
          Finset.prod_congr rfl fun i hi => by
            dsimp only [b1]; rw [if_pos (mem_filter.mp hi).2.2]; omega
        rw [hpc, Finset.prod_const, hc]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b) => 6 < i.val), (2 * 3 * (6 * b) - 2 * b1 i) = pH_rec b (b - 1) := by
        rw [pH_rec_eq_prod]
        refine Finset.prod_bij (fun i _ => i.val - 6) ?_ ?_ ?_ ?_
        · intro i hi; have hgt := (mem_filter.mp hi).2; have := i.isLt; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro i1 h1 i2 h2 heq; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; exact Fin.ext (by omega)
        · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          exact ⟨⟨6 + j, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        · intro i hi; have hgt := (mem_filter.mp hi).2; dsimp [b1]; rw [if_neg (by omega)]; omega
      rw [hp1, hp2]
    rwa [hprod_eq] at h
  -- Ordering for K_{6,b}/e: identity 0, 1, ..., 5, 6, ..., 6 + b - 2
  let b2 : Fin (6 + b - 1) → ℕ := fun i => if i.val ≤ 5 then 0 else 6 * (i.val - 5) - 1
  have hId2 : (Idist0 (r := 3) (m := 6 * b) (graphKabContract 6 b) v2).card ≤ (36 * b) ^ 5 * pHs_rec b (b - 1) := by
    have h := card_Idist0_le_prod_1nbr (r := 3) (m := 6 * b) (graphKabContract 6 b) v2 (Equiv.refl _) rfl b2 (fun i hi => by
      constructor
      · exact ⟨v2, ⟨v2, hi, rfl⟩, ⟨fun e => by have := congrArg Fin.val e; dsimp [v2] at this; omega, Or.inr (Or.inl rfl)⟩⟩
      · dsimp [b2]; by_cases h5 : i.val ≤ 5
        · rw [if_pos h5]; exact Nat.zero_le _
        · rw [if_neg h5]
          -- Edges between {0..5} and {6..i-1}: 6*(i-6) + edges inside {0..5} incident to 0 (5) = 6*(i-5) - 1!
          let S_e : Finset (Fin 6 × Fin (i.val - 6)) := Finset.univ
          let S_star : Finset (Fin 5) := Finset.univ
          let E1 := S_e.image (fun p => s((⟨p.1.val, by have := p.1.isLt; omega⟩ : Fin (6 + b - 1)), ⟨6 + p.2.val, by have := p.2.isLt; omega⟩))
          let E2 := S_star.image (fun j => s((⟨0, by omega⟩ : Fin (6 + b - 1)), ⟨1 + j.val, by have := j.isLt; omega⟩))
          have hdisj : Disjoint E1 E2 := by
            rw [Finset.disjoint_left]; intro e h1 h2
            rcases mem_image.mp h1 with ⟨p, _, rfl⟩
            rcases mem_image.mp h2 with ⟨j, _, heq⟩
            rcases Sym2.eq_iff.mp heq with ⟨_, c⟩ | ⟨a, _⟩
            · have := congrArg Fin.val c; dsimp at this; have := j.isLt; omega
            · have := congrArg Fin.val a; dsimp at this; have := j.isLt; omega
          have hc1 : E1.card = 6 * (i.val - 6) := by
            rw [Finset.card_image_of_injective _ (fun p1 p2 heq => by
              rcases Sym2.eq_iff.mp heq with ⟨a, c⟩ | ⟨a, _⟩
              · exact Prod.ext (Fin.ext (by simpa using congrArg Fin.val a))
                  (Fin.ext (by have := congrArg Fin.val c; dsimp at this; omega))
              · exfalso; have := congrArg Fin.val a; dsimp at this; have := p1.1.isLt; omega)]
            simp [S_e]
          have hc2 : E2.card = 5 := by
            rw [Finset.card_image_of_injective _ (fun j1 j2 heq => by
              rcases Sym2.eq_iff.mp heq with ⟨_, c⟩ | ⟨a, _⟩
              · have := congrArg Fin.val c; dsimp at this; exact Fin.ext (by omega)
              · exfalso; have := congrArg Fin.val a; dsimp at this; omega)]
            simp [S_star]
          have hsub : E1 ∪ E2 ⊆ (graphKabContract 6 b).edgeFinset.filter (fun ed => ∀ x ∈ ed, ∃ j : Fin (6 + b - 1), j.val < i.val ∧ (Equiv.refl (Fin (6 + b - 1))) j = x) := by
            intro e he; rcases mem_union.mp he with h1 | h2
            · rcases mem_image.mp h1 with ⟨p, _, rfl⟩
              refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨fun eq => by
                have := congrArg Fin.val eq; dsimp at this; have := p.1.isLt; omega,
                by by_cases hp0 : p.1.val = 0
                   · exact Or.inl hp0
                   · exact Or.inr (Or.inr (by change (p.1.val < 6) ≠ (6 + p.2.val < 6); simp [p.1.isLt]))⟩,
                fun x hx => by
                  simp only [Sym2.mem_iff] at hx
                  rcases hx with rfl | rfl
                  · exact ⟨⟨p.1.val, by have := p.1.isLt; omega⟩, by dsimp only; have := p.1.isLt; omega, rfl⟩
                  · exact ⟨⟨6 + p.2.val, by have := p.2.isLt; omega⟩, by dsimp only; have := p.2.isLt; omega, rfl⟩⟩
            · rcases mem_image.mp h2 with ⟨j, _, rfl⟩
              refine mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ⟨fun eq => by
                have := congrArg Fin.val eq; dsimp at this; omega, Or.inl rfl⟩,
                fun x hx => by
                  simp only [Sym2.mem_iff] at hx
                  rcases hx with rfl | rfl
                  · exact ⟨⟨0, by omega⟩, hi, rfl⟩
                  · exact ⟨⟨1 + j.val, by have := j.isLt; omega⟩, by dsimp only; have := j.isLt; omega, rfl⟩⟩
          have hc : E1.card + E2.card ≤
              ((graphKabContract 6 b).edgeFinset.filter (fun ed => ∀ x ∈ ed, ∃ j : Fin (6 + b - 1), j.val < i.val ∧ (Equiv.refl (Fin (6 + b - 1))) j = x)).card := by
            rw [← Finset.card_union_of_disjoint hdisj]; exact Finset.card_le_card hsub
          rw [hc1, hc2] at hc; exact le_trans (by omega) hc)
    have hprod_eq : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val), (2 * 3 * (6 * b) - 2 * b2 i) =
        (36 * b) ^ 5 * pHs_rec b (b - 1) := by
      have hpart : Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val) =
          Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5) ∪
          Finset.univ.filter (fun i : Fin (6 + b - 1) => 5 < i.val) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5))
          (Finset.univ.filter (fun i : Fin (6 + b - 1) => 5 < i.val)) := by
        rw [Finset.disjoint_left]; intro i h1 h2; simp only [mem_filter] at h1 h2; omega
      rw [hpart, Finset.prod_union hdisj]
      have hp1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5), (2 * 3 * (6 * b) - 2 * b2 i) = (36 * b) ^ 5 := by
        have hc : (Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5)).card = 5 := by
          refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin 5)).card = 5)
          exact Finset.card_bij (fun i hi => (⟨i.val - 1, by have := (mem_filter.mp hi).2; omega⟩ : Fin 5))
            (fun _ _ => mem_univ _)
            (fun i1 h1 i2 h2 heq => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega))
            (fun j _ => ⟨⟨j.val + 1, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; have := j.isLt; omega, by dsimp only; have := j.isLt; omega⟩, Fin.ext (by simp)⟩)
        have hpc : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5), (2 * 3 * (6 * b) - 2 * b2 i) =
            ∏ _i ∈ Finset.univ.filter (fun i : Fin (6 + b - 1) => 0 < i.val ∧ i.val ≤ 5), (36 * b) :=
          Finset.prod_congr rfl fun i hi => by
            dsimp only [b2]; rw [if_pos (mem_filter.mp hi).2.2]; omega
        rw [hpc, Finset.prod_const, hc]
      have hp2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (6 + b - 1) => 5 < i.val), (2 * 3 * (6 * b) - 2 * b2 i) = pHs_rec b (b - 1) := by
        rw [pHs_rec_eq_prod]
        refine Finset.prod_bij (fun i _ => i.val - 5) ?_ ?_ ?_ ?_
        · intro i hi; have hgt := (mem_filter.mp hi).2; have := i.isLt; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro i1 h1 i2 h2 heq; have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; exact Fin.ext (by omega)
        · intro j hj; rcases Finset.mem_Ico.mp hj with ⟨h1, h2⟩
          exact ⟨⟨5 + j, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega⟩, by dsimp only; omega⟩
        · intro i hi; have hgt := (mem_filter.mp hi).2; dsimp [b2]; rw [if_neg (by omega)]; omega
      rw [hp1, hp2]
    rwa [hprod_eq] at h
  have hbase_free : ∃ c₀ : BalancedColoring (2 * 3 * (6 * b) + 1) (6 * b) (2 * 3),
      ¬ HasRainbow c₀ (graphKab 6 b) ∧ ¬ HasRainbow c₀ (graphKabContract 6 b) := by
    rcases exists_aut_K6b b with ⟨Aut1, hAc1, hAa1⟩
    rcases exists_aut_K6bContract b (by omega) with ⟨Aut2, hAc2, hAa2⟩
    have hbound :
        ((Idist0 (r := 3) (m := 6 * b) (graphKab 6 b) v1).card * (6 * b).choose (6 * b) * 3 ^ (6 * b)) *
          (2 * Aut2.card * (3 * (6 * b)).choose (6 * b - 1)) +
        ((Idist0 (r := 3) (m := 6 * b) (graphKabContract 6 b) v2).card * (6 * b).choose (6 * b - 1) * 3 ^ (6 * b - 1)) *
          (2 * Aut1.card * (3 * (6 * b)).choose (6 * b)) <
        (2 * Aut1.card * (3 * (6 * b)).choose (6 * b)) * (2 * Aut2.card * (3 * (6 * b)).choose (6 * b - 1)) := by
      rw [hAc1, hAc2, show 3 * (6 * b) = 18 * b by ring]
      have ha1 := Nat.mul_le_mul_right (2 * (Nat.factorial 5 * Nat.factorial (b - 1)) * (18 * b).choose (6 * b - 1))
        (Nat.mul_le_mul_right (3 ^ (6 * b)) (Nat.mul_le_mul_right ((6 * b).choose (6 * b)) hId1))
      have ha2 := Nat.mul_le_mul_right (2 * (Nat.factorial 6 * Nat.factorial b) * (18 * b).choose (6 * b))
        (Nat.mul_le_mul_right (3 ^ (6 * b - 1)) (Nat.mul_le_mul_right ((6 * b).choose (6 * b - 1)) hId2))
      exact lt_of_le_of_lt (Nat.add_le_add ha1 ha2) (harith_K6b_ge_80 b hb)
    have hΔ1 : ∃ u : Fin (6 + b), 2 ≤ ((graphKab 6 b).neighborFinset u).card := ⟨v1, by
      have hsub : ({⟨6, by omega⟩, ⟨7, by omega⟩} : Finset (Fin (6 + b))) ⊆ (graphKab 6 b).neighborFinset v1 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by change (0 < 6) ≠ _; simp)
      have h2 : ({⟨6, by omega⟩, ⟨7, by omega⟩} : Finset (Fin (6 + b))).card = 2 := by simp [Fin.ext_iff]
      exact h2 ▸ Finset.card_le_card hsub⟩
    have hΔ2 : ∃ u : Fin (6 + b - 1), 2 ≤ ((graphKabContract 6 b).neighborFinset u).card := ⟨v2, by
      have hsub : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (6 + b - 1))) ⊆ (graphKabContract 6 b).neighborFinset v2 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨by simp [v2, Fin.ext_iff], Or.inl rfl⟩
      have h2 : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (6 + b - 1))).card = 2 := by simp [Fin.ext_iff]
      exact h2 ▸ Finset.card_le_card hsub⟩
    exact exists_rainbow_free_cyclic_two_of_bound (by omega) (by decide)
      (by omega) (le_refl _) (by omega) (by omega)
      (graphKab 6 b) v1 (graphKabContract 6 b) v2
      (card_edges_graphKab 6 b) (card_edges_graphKabContract (by decide) (by omega))
      hΔ1 hΔ2 Aut1 hAa1 Aut2 hAa2 hbound
  rcases hbase_free with ⟨c₀, h1, h2⟩
  have hord : 2 * 3 * (6 * b) + 1 = 6 * b * 6 + 1 := by ring
  have hcast : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n (6 * b) 6),
      ¬ HasRainbow c (graphKab 6 b) → ¬ HasRainbow c (graphKabContract 6 b) →
      ¬ HasRainbow (hn ▸ c) (graphKab 6 b) ∧ ¬ HasRainbow (hn ▸ c) (graphKabContract 6 b) := by
    intro n n' hn c ha1 ha2; subst hn; exact ⟨ha1, ha2⟩
  have hp := hcast _ _ hord c₀ h1 h2
  exact not_hasBalancedRainbowProperty_of_Kab_base (by decide) (by omega) (by decide) (hord ▸ c₀) hp.1 hp.2

end BoundedDegBipartite

/-! ### Section 4: Dirac Boundary `δ(H) ≥ v/2` Quotient Classification & Exception-Free Disproof -/

section DiracBoundary

/-- Prism graph `K_a □ K_2` on `Fin (2 * a)`: two cliques `{0..a-1}` and `{a..2a-1}` plus matching `i ~ a + i`. -/
def graphPrism (a : ℕ) : SimpleGraph (Fin (2 * a)) where
  Adj u v := u ≠ v ∧ ((u.val < a) = (v.val < a) ∨ u.val + a = v.val ∨ v.val + a = u.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | h2 | h3
    · exact Or.inl h1.symm
    · exact Or.inr (Or.inr h2)
    · exact Or.inr (Or.inl h3)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (a : ℕ) : DecidableRel (graphPrism a).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < a) = (v.val < a) ∨ u.val + a = v.val ∨ v.val + a = u.val)))

/-- Predicate asserting `H` is isomorphic to the prism `K_a □ K_2` (`v = 2 * a`). -/
def IsPrism {v : ℕ} (H : SimpleGraph (Fin v)) : Prop :=
  ∃ (a : ℕ) (e : Fin v ≃ Fin (2 * a)), ∀ u w : Fin v, H.Adj u w ↔ (graphPrism a).Adj (e u) (e w)

lemma card_edges_graphPrism (a : ℕ) : (graphPrism a).edgeFinset.card = a * a := by
  have hhand := (graphPrism a).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ u : Fin (2 * a), (graphPrism a).degree u = a := fun u => by
    rw [SimpleGraph.degree]
    by_cases hu : u.val < a
    · let mate : Fin (2 * a) := ⟨u.val + a, by omega⟩
      have hset : (graphPrism a).neighborFinset u =
          insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u) := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ]
        constructor
        · rintro ⟨hne, h1 | h2 | h3⟩
          · right; refine ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
          · left; exact Fin.ext (by dsimp [mate]; omega)
          · exfalso; omega
        · rintro (rfl | ⟨hvu, hv⟩)
          · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inl rfl)⟩
          · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
      have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u := by
        intro h; have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      rw [hset, Finset.card_insert_of_notMem hnm,
          Finset.card_erase_of_mem (by simp [hu] : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)), hcA]
      omega
    · let mate : Fin (2 * a) := ⟨u.val - a, by have := u.isLt; omega⟩
      have hset : (graphPrism a).neighborFinset u =
          insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u) := by
        ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ]
        constructor
        · rintro ⟨hne, h1 | h2 | h3⟩
          · right; refine ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
          · exfalso; have := v.isLt; omega
          · left; exact Fin.ext (by dsimp [mate]; omega)
        · rintro (rfl | ⟨hvu, hv⟩)
          · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inr (by dsimp [mate]; omega))⟩
          · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
      have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u := by
        intro h; have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      have hcB : (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).card = a := by
        have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun v => v.val < a)
        rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
      have hum : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
      rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hum, hcB]
      omega
  simp_rw [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hhand
  have : 2 * a * a = 2 * (a * a) := by ring
  omega

/-- Edge contraction `H / {u₀, v₀}` on `Fin v'` (merging `v₀` into `u₀`, using `v₀.succAbove`). -/
def contractEdge {v' : ℕ} (H : SimpleGraph (Fin (v' + 1))) (u₀ v₀ : Fin (v' + 1)) (_hne : u₀ ≠ v₀) :
    SimpleGraph (Fin v') where
  Adj x y := x ≠ y ∧
    ((v₀.succAbove x = u₀ ∧ (H.Adj u₀ (v₀.succAbove y) ∨ H.Adj v₀ (v₀.succAbove y))) ∨
     (v₀.succAbove y = u₀ ∧ (H.Adj u₀ (v₀.succAbove x) ∨ H.Adj v₀ (v₀.succAbove x))) ∨
     (v₀.succAbove x ≠ u₀ ∧ v₀.succAbove y ≠ u₀ ∧ H.Adj (v₀.succAbove x) (v₀.succAbove y)))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | h2 | ⟨a, b, c⟩
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr ⟨b, a, c.symm⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance {v' : ℕ} (H : SimpleGraph (Fin (v' + 1))) [DecidableRel H.Adj]
    (u₀ v₀ : Fin (v' + 1)) (hne : u₀ ≠ v₀) :
    DecidableRel (contractEdge H u₀ v₀ hne).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((v₀.succAbove x = u₀ ∧ (H.Adj u₀ (v₀.succAbove y) ∨ H.Adj v₀ (v₀.succAbove y))) ∨
     (v₀.succAbove y = u₀ ∧ (H.Adj u₀ (v₀.succAbove x) ∨ H.Adj v₀ (v₀.succAbove x))) ∨
     (v₀.succAbove x ≠ u₀ ∧ v₀.succAbove y ≠ u₀ ∧ H.Adj (v₀.succAbove x) (v₀.succAbove y)))))

private lemma exists_succAbove_eq {v' : ℕ} {u₀ v₀ : Fin (v' + 1)} (hne : u₀ ≠ v₀) :
    ∃ u₀' : Fin v', v₀.succAbove u₀' = u₀ :=
  Fin.exists_succAbove_eq hne

/-- For any triangle-free edge `{u₀, v₀}` of `H`, `e(H / {u₀, v₀}) = e(H) - 1`. -/
private lemma card_edges_contractEdge_of_triFree {v' : ℕ} (H : SimpleGraph (Fin (v' + 1))) [DecidableRel H.Adj]
    {u₀ v₀ : Fin (v' + 1)} (hne : u₀ ≠ v₀) (hadj : H.Adj u₀ v₀)
    (htf : ∀ z : Fin (v' + 1), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) :
    (contractEdge H u₀ v₀ hne).edgeFinset.card = H.edgeFinset.card - 1 := by
  let Hc := contractEdge H u₀ v₀ hne
  rcases exists_succAbove_eq hne with ⟨u₀', hu₀'⟩
  have hmap_edge : ∀ e ∈ H.edgeFinset.erase s(u₀, v₀),
      ∃ e' ∈ Hc.edgeFinset,
        let proj (z : Fin (v' + 1)) : Fin v' :=
          if hz : z = v₀ then u₀' else Classical.choose (exists_succAbove_eq hz)
        Sym2.map proj e = e' := by
    let proj (z : Fin (v' + 1)) : Fin v' :=
      if hz : z = v₀ then u₀' else Classical.choose (exists_succAbove_eq hz)
    have hps : ∀ x : Fin v', proj (v₀.succAbove x) = x := fun x => by
      dsimp [proj]; rw [dif_neg (Fin.succAbove_ne v₀ x)]
      exact Fin.succAbove_right_injective (Classical.choose_spec (exists_succAbove_eq (Fin.succAbove_ne v₀ x)))
    intro e he; rcases mem_erase.mp he with ⟨he_ne, heE⟩
    induction e using Sym2.ind with | _ a b =>
      have hab : H.Adj a b := SimpleGraph.mem_edgeFinset.mp heE
      refine ⟨s(proj a, proj b), SimpleGraph.mem_edgeFinset.mpr ?_, rfl⟩
      by_cases ha : a = v₀
      · have hb : b ≠ v₀ := fun h => H.ne_of_adj hab (ha.trans h.symm)
        have hbu : b ≠ u₀ := fun h => he_ne (by rw [ha, h, Sym2.eq_swap])
        have hbp : v₀.succAbove (proj b) = b := by dsimp [proj]; rw [dif_neg hb]; exact Classical.choose_spec (exists_succAbove_eq hb)
        refine ⟨fun eq => hbu (by dsimp only at eq; rw [← hbp, ← eq, ha, show proj v₀ = u₀' by simp [proj], hu₀']),
          Or.inl ⟨by dsimp only; rw [ha]; simp [proj, hu₀'], Or.inr (by dsimp only; rw [hbp]; rw [ha] at hab; exact hab)⟩⟩
      · by_cases hb : b = v₀
        · have hau : a ≠ u₀ := fun h => he_ne (by rw [h, hb])
          have hap : v₀.succAbove (proj a) = a := by dsimp [proj]; rw [dif_neg ha]; exact Classical.choose_spec (exists_succAbove_eq ha)
          refine ⟨fun eq => hau (by dsimp only at eq; rw [← hap, eq, hb, show proj v₀ = u₀' by simp [proj], hu₀']),
            Or.inr (Or.inl ⟨by dsimp only; rw [hb]; simp [proj, hu₀'], Or.inr (by dsimp only; rw [hap]; rw [hb] at hab; exact hab.symm)⟩)⟩
        · have hap : v₀.succAbove (proj a) = a := by dsimp [proj]; rw [dif_neg ha]; exact Classical.choose_spec (exists_succAbove_eq ha)
          have hbp : v₀.succAbove (proj b) = b := by dsimp [proj]; rw [dif_neg hb]; exact Classical.choose_spec (exists_succAbove_eq hb)
          have hne_p : proj a ≠ proj b := fun eq => H.ne_of_adj hab (by rw [← hap, ← hbp, eq])
          by_cases hau : a = u₀
          · exact ⟨hne_p, Or.inl ⟨by dsimp only; rw [hap, hau], Or.inl (by dsimp only; rw [hbp]; rw [hau] at hab; exact hab)⟩⟩
          · by_cases hbu : b = u₀
            · exact ⟨hne_p, Or.inr (Or.inl ⟨by rw [hbp, hbu], Or.inl (by rw [hap]; rw [hbu] at hab; exact hab.symm)⟩)⟩
            · exact ⟨hne_p, Or.inr (Or.inr ⟨by rwa [hap], by rwa [hbp], by rwa [hap, hbp]⟩)⟩
  let proj (z : Fin (v' + 1)) : Fin v' :=
    if hz : z = v₀ then u₀' else Classical.choose (exists_succAbove_eq hz)
  have hbij : (H.edgeFinset.erase s(u₀, v₀)).card = Hc.edgeFinset.card := by
    refine Finset.card_bij (fun e _ => Sym2.map proj e) ?_ ?_ ?_
    · intro e he; rcases hmap_edge e he with ⟨e', he', heq⟩; rwa [heq]
    · intro e₁ h1 e₂ h2 heq
      rcases mem_erase.mp h1 with ⟨hne1, hE1⟩
      rcases mem_erase.mp h2 with ⟨hne2, hE2⟩
      induction e₁ using Sym2.ind with | _ a1 b1 =>
      induction e₂ using Sym2.ind with | _ a2 b2 =>
        have hpa : ∀ z : Fin (v' + 1), z ≠ v₀ → v₀.succAbove (proj z) = z := fun z hz => by
          dsimp [proj]; rw [dif_neg hz]; exact Classical.choose_spec (exists_succAbove_eq hz)
        have hp_eq : ∀ z₁ z₂ : Fin (v' + 1), proj z₁ = proj z₂ →
            z₁ = z₂ ∨ (z₁ = u₀ ∧ z₂ = v₀) ∨ (z₁ = v₀ ∧ z₂ = u₀) := fun z₁ z₂ hp => by
          by_cases h1v : z₁ = v₀ <;> by_cases h2v : z₂ = v₀
          · exact Or.inl (h1v.trans h2v.symm)
          · right; right; refine ⟨h1v, ?_⟩
            rw [h1v, show proj v₀ = u₀' by simp [proj]] at hp
            have h := congrArg v₀.succAbove hp; rw [hu₀', hpa z₂ h2v] at h; exact h.symm
          · right; left; refine ⟨?_, h2v⟩
            rw [h2v, show proj v₀ = u₀' by simp [proj]] at hp
            have h := congrArg v₀.succAbove hp; rw [hu₀', hpa z₁ h1v] at h; exact h
          · left; have h := congrArg v₀.succAbove hp; rwa [hpa z₁ h1v, hpa z₂ h2v] at h
        have ha1 := SimpleGraph.mem_edgeFinset.mp hE1
        have ha2 := SimpleGraph.mem_edgeFinset.mp hE2
        simp only [Sym2.map_mk, Sym2.eq_iff] at heq
        have hcase : ∀ (x1 y1 x2 y2 : Fin (v' + 1)), H.Adj x1 y1 → H.Adj x2 y2 →
            s(x1, y1) ≠ s(u₀, v₀) → s(x2, y2) ≠ s(u₀, v₀) →
            proj x1 = proj x2 → proj y1 = proj y2 → s(x1, y1) = s(x2, y2) := by
          intro x1 y1 x2 y2 hx1 hx2 hn1 hn2 hpx hpy
          rcases hp_eq x1 x2 hpx with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hp_eq y1 y2 hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact absurd ⟨hx1.symm, hx2.symm⟩ (htf x1) |> False.elim
            · exact absurd ⟨hx2.symm, hx1.symm⟩ (htf x1) |> False.elim
          · rcases hp_eq y1 y2 hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd ⟨hx1, hx2⟩ (htf y1) |> False.elim
            · exact absurd rfl (H.ne_of_adj hx1)
            · exact absurd rfl hn1
          · rcases hp_eq y1 y2 hpy with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd ⟨hx2, hx1⟩ (htf y1) |> False.elim
            · exact absurd Sym2.eq_swap hn1
            · exact absurd rfl (H.ne_of_adj hx1)
        rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact hcase a1 b1 a2 b2 ha1 ha2 hne1 hne2 hx hy
        · rw [Sym2.eq_swap (a := a2)]; exact hcase a1 b1 b2 a2 ha1 ha2.symm hne1 (by rwa [Sym2.eq_swap]) hx hy
    · intro e' he'
      induction e' using Sym2.ind with | _ x y =>
        rcases SimpleGraph.mem_edgeFinset.mp he' with ⟨hne_xy, hx | hy | ⟨hxu, hyu, hadj_xy⟩⟩
        · have hyu : v₀.succAbove y ≠ u₀ := fun h => hne_xy (Fin.succAbove_right_injective (by rw [hx.1, h]))
          have hps : ∀ z : Fin v', proj (v₀.succAbove z) = z := fun z => by
            dsimp [proj]; rw [dif_neg (Fin.succAbove_ne v₀ z)]
            exact Fin.succAbove_right_injective (Classical.choose_spec (exists_succAbove_eq (Fin.succAbove_ne v₀ z)))
          rcases hx.2 with hu_adj | hv_adj
          · refine ⟨s(u₀, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
                rcases Sym2.eq_iff.mp e with ⟨_, b⟩ | ⟨a, _⟩
                · exact Fin.succAbove_ne v₀ y b
                · exact hne a,
              SimpleGraph.mem_edgeFinset.mpr hu_adj⟩, ?_⟩
            have hpu : proj u₀ = x := by rw [← hx.1, hps]
            simp [hpu, hps]
          · refine ⟨s(v₀, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
                rcases Sym2.eq_iff.mp e with ⟨a, _⟩ | ⟨_, b⟩
                · exact hne a.symm
                · exact hyu b,
              SimpleGraph.mem_edgeFinset.mpr hv_adj⟩, ?_⟩
            have hpv : proj v₀ = x := by dsimp [proj]; rw [dif_pos rfl]; exact Fin.succAbove_right_injective (hu₀'.trans hx.1.symm)
            simp [hpv, hps]
        · have hps : ∀ z : Fin v', proj (v₀.succAbove z) = z := fun z => by
            dsimp [proj]; rw [dif_neg (Fin.succAbove_ne v₀ z)]
            exact Fin.succAbove_right_injective (Classical.choose_spec (exists_succAbove_eq (Fin.succAbove_ne v₀ z)))
          rcases hy.2 with hu_adj | hv_adj
          · refine ⟨s(v₀.succAbove x, u₀), mem_erase.mpr ⟨fun e => by
                rcases Sym2.eq_iff.mp e with ⟨_, b⟩ | ⟨a, _⟩
                · exact hne b
                · exact Fin.succAbove_ne v₀ x a,
              SimpleGraph.mem_edgeFinset.mpr hu_adj.symm⟩, ?_⟩
            have hpu : proj u₀ = y := by rw [← hy.1, hps]
            simp [hpu, hps]
          · refine ⟨s(v₀.succAbove x, v₀), mem_erase.mpr ⟨fun e => by
                rcases Sym2.eq_iff.mp e with ⟨a, _⟩ | ⟨_, b⟩
                · have hxu' : v₀.succAbove x = u₀ := a
                  exact hne_xy (Fin.succAbove_right_injective (hxu'.trans hy.1.symm))
                · exact hne b.symm,
              SimpleGraph.mem_edgeFinset.mpr hv_adj.symm⟩, ?_⟩
            have hpv : proj v₀ = y := by dsimp [proj]; rw [dif_pos rfl]; exact Fin.succAbove_right_injective (hu₀'.trans hy.1.symm)
            simp [hpv, hps]
        · have hps : ∀ z : Fin v', proj (v₀.succAbove z) = z := fun z => by
            dsimp [proj]; rw [dif_neg (Fin.succAbove_ne v₀ z)]
            exact Fin.succAbove_right_injective (Classical.choose_spec (exists_succAbove_eq (Fin.succAbove_ne v₀ z)))
          refine ⟨s(v₀.succAbove x, v₀.succAbove y), mem_erase.mpr ⟨fun e => by
              rcases Sym2.eq_iff.mp e with ⟨a, _⟩ | ⟨a, _⟩
              · exact hxu a
              · exact Fin.succAbove_ne v₀ x a,
            SimpleGraph.mem_edgeFinset.mpr hadj_xy⟩, by simp [hps]⟩
  rw [← hbij, Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr hadj)]

private lemma castFin_ne {n m : ℕ} (h : n = m) {u v : Fin n} (hne : u ≠ v) :
    (h ▸ u : Fin m) ≠ (h ▸ v : Fin m) := by subst h; exact hne

/-- Every triangle-free edge contraction `H / {u₀, v₀}` of a Dirac-boundary graph
(`v = 2*a`, `a ≥ 2`, `δ(H) ≥ a`) satisfies strict Dirac on `2*a - 1` vertices, hence is 2-percolating! -/
private lemma isTwoPercolating_contractEdge_of_dirac_boundary {a : ℕ} (ha : 2 ≤ a)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ z : Fin (2 * a), a ≤ H.degree z)
    {u₀ v₀ : Fin (2 * a)} (hne : u₀ ≠ v₀) (hadj : H.Adj u₀ v₀)
    (htf : ∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z))
    (heq : 2 * a = (2 * a - 1) + 1) :
    @IsTwoPercolating (2 * a - 1)
      (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))
      (Classical.decRel _) := by
  classical
  have hgen : ∀ (n : ℕ) (Hn : SimpleGraph (Fin (n + 1))) [DecidableRel Hn.Adj]
      (hn : n + 1 = 2 * a) (hdegn : ∀ z, a ≤ Hn.degree z)
      (u v : Fin (n + 1)) (huv : u ≠ v) (had : Hn.Adj u v) (ht : ∀ z, ¬ (Hn.Adj u z ∧ Hn.Adj v z)),
      @IsTwoPercolating n (contractEdge Hn u v huv) (Classical.decRel _) := by
    intro n Hn _ hn hdegn u v huv had ht
    let _ : DecidableRel (contractEdge Hn u v huv).Adj := Classical.decRel _
    refine isTwoPercolating_of_dirac (by omega) (contractEdge Hn u v huv) fun x => ?_
    rw [SimpleGraph.degree]
    by_cases hxu : v.succAbove x = u
    · -- Merged vertex: degree = (deg u - 1) + (deg v - 1) ≥ 2a - 2 > n / 2!
      let Nu := (Hn.neighborFinset u).erase v
      let Nv := (Hn.neighborFinset v).erase u
      have hdisj : Disjoint Nu Nv := by
        rw [Finset.disjoint_left]; intro z h1 h2
        exact ht z ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2,
                    (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2⟩
      have hcard_ge : 2 * a - 2 ≤ (Nu ∪ Nv).card := by
        rw [Finset.card_union_of_disjoint hdisj,
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr had),
            Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr had.symm)]
        have hdu : a ≤ (Hn.neighborFinset u).card := hdegn u
        have hdv : a ≤ (Hn.neighborFinset v).card := hdegn v
        omega
      have hsub : (Nu ∪ Nv).card ≤ ((contractEdge Hn u v huv).neighborFinset x).card := by
        refine Finset.card_le_card_of_injOn (fun z => if hz : z = v then x else Classical.choose (exists_succAbove_eq hz)) ?_ ?_
        · intro z hz
          have hzv : z ≠ v := by
            rcases mem_union.mp hz with h1 | h2
            · exact (mem_erase.mp h1).1
            · exact (Hn.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)).symm
          have hzu : z ≠ u := by
            rcases mem_union.mp hz with h1 | h2
            · exact (Hn.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)).symm
            · exact (mem_erase.mp h2).1
          simp only [dif_neg hzv]
          set y := Classical.choose (exists_succAbove_eq hzv)
          have hy : v.succAbove y = z := Classical.choose_spec (exists_succAbove_eq hzv)
          refine (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => hzu (by rw [← hy, ← e, hxu]),
            Or.inl ⟨hxu, ?_⟩⟩
          rw [hy]; rcases mem_union.mp hz with h1 | h2
          · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)
          · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)
        · intro z1 h1 z2 h2 heq'
          have hzv1 : z1 ≠ v := by
            rcases mem_union.mp h1 with h | h
            · exact (mem_erase.mp h).1
            · exact (Hn.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h).2)).symm
          have hzv2 : z2 ≠ v := by
            rcases mem_union.mp h2 with h | h
            · exact (mem_erase.mp h).1
            · exact (Hn.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h).2)).symm
          simp only [dif_neg hzv1, dif_neg hzv2] at heq'
          have := congrArg v.succAbove heq'
          rwa [Classical.choose_spec (exists_succAbove_eq hzv1),
               Classical.choose_spec (exists_succAbove_eq hzv2)] at this
      omega
    · -- Non-merged vertex: degree = Hn.degree (v.succAbove x) ≥ a, and 2*a > n = 2*a - 1!
      have hcard_ge : (Hn.neighborFinset (v.succAbove x)).card ≤
          ((contractEdge Hn u v huv).neighborFinset x).card := by
        refine Finset.card_le_card_of_injOn
          (fun z => if hz : z = v then Classical.choose (exists_succAbove_eq huv)
                    else Classical.choose (exists_succAbove_eq hz)) ?_ ?_
        · intro z hz
          have hadj_xz : Hn.Adj (v.succAbove x) z := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          by_cases hzv : z = v
          · simp only [dif_pos hzv]
            set u' := Classical.choose (exists_succAbove_eq huv)
            have hu' : v.succAbove u' = u := Classical.choose_spec (exists_succAbove_eq huv)
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨fun e => hxu (by rw [e, hu']),
              Or.inr (Or.inl ⟨hu', Or.inr (hzv ▸ hadj_xz.symm)⟩)⟩
          · simp only [dif_neg hzv]
            set y := Classical.choose (exists_succAbove_eq hzv)
            have hy : v.succAbove y = z := Classical.choose_spec (exists_succAbove_eq hzv)
            have hxy : x ≠ y := fun e => Hn.ne_of_adj hadj_xz (by rw [← hy, e])
            by_cases hzu : z = u
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hxy, Or.inr (Or.inl ⟨by rw [hy, hzu], Or.inl (hzu ▸ hadj_xz.symm)⟩)⟩
            · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hxy, Or.inr (Or.inr ⟨hxu, by rwa [hy], by rwa [hy]⟩)⟩
        · intro z1 h1 z2 h2 heq'
          have ha1 : Hn.Adj (v.succAbove x) z1 := (SimpleGraph.mem_neighborFinset _ _ _).mp h1
          have ha2 : Hn.Adj (v.succAbove x) z2 := (SimpleGraph.mem_neighborFinset _ _ _).mp h2
          by_cases h1v : z1 = v <;> by_cases h2v : z2 = v
          · exact h1v.trans h2v.symm
          · exfalso; simp only [dif_pos h1v, dif_neg h2v] at heq'
            have := congrArg v.succAbove heq'
            rw [Classical.choose_spec (exists_succAbove_eq huv),
                Classical.choose_spec (exists_succAbove_eq h2v)] at this
            rw [h1v] at ha1; rw [← this] at ha2
            exact ht (v.succAbove x) ⟨ha2.symm, ha1.symm⟩
          · exfalso; simp only [dif_neg h1v, dif_pos h2v] at heq'
            have := congrArg v.succAbove heq'
            rw [Classical.choose_spec (exists_succAbove_eq h1v),
                Classical.choose_spec (exists_succAbove_eq huv)] at this
            rw [h2v] at ha2; rw [this] at ha1
            exact ht (v.succAbove x) ⟨ha1.symm, ha2.symm⟩
          · simp only [dif_neg h1v, dif_neg h2v] at heq'
            have := congrArg v.succAbove heq'
            rwa [Classical.choose_spec (exists_succAbove_eq h1v),
                 Classical.choose_spec (exists_succAbove_eq h2v)] at this
      have := hdegn (v.succAbove x); change a ≤ (Hn.neighborFinset _).card at this; omega
  have hcast : ∀ (k n : ℕ) (hkn : k = n + 1) (H0 : SimpleGraph (Fin k)) [DecidableRel H0.Adj]
      (u0 v0 : Fin k) (huv : u0 ≠ v0),
      k = 2 * a → (∀ z, a ≤ H0.degree z) → H0.Adj u0 v0 → (∀ z, ¬ (H0.Adj u0 z ∧ H0.Adj v0 z)) →
      @IsTwoPercolating n (contractEdge (hkn ▸ H0) (hkn ▸ u0) (hkn ▸ v0) (castFin_ne hkn huv))
        (Classical.decRel _) := by
    intro k n hkn H0 _ u0 v0 huv hk2 hd had ht
    subst hkn; exact hgen n H0 hk2 hd u0 v0 huv had ht
  exact hcast (2 * a) (2 * a - 1) heq H u₀ v₀ hne rfl hdeg hadj htf

/-- **Extension 3 — Dirac Boundary `δ(H) ≥ v/2` Quotient Classification Theorem**:
For `a ≥ 2` and any graph `H` on `2*a` vertices with `δ(H) ≥ a`, any rainbow copy of `H` in
`c₁.lexProd c₂` projects to one of:
1. a rainbow `H` in `c₁`,
2. a rainbow `H` in `c₂`,
3. a rainbow triangle-free contraction `H / e` in `c₁`, OR
4. `H` is isomorphic to the prism `K_a □ K_2` AND `c₁` contains a rainbow `K_{a+1}`! -/
theorem dirac_boundary_quotient_classification {n₁ n₂ m t₁ t₂ a : ℕ} (ha : 2 ≤ a)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u)
    (c₁ : BalancedColoring n₁ m t₁) (c₂ : BalancedColoring n₂ m t₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hr : HasRainbow (c₁.lexProd c₂ hn₁ hn₂) H) :
    HasRainbow c₁ H ∨
    HasRainbow c₂ H ∨
    (∃ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
      H.Adj u₀ v₀ ∧ (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) ∧
      ∃ (heq : 2 * a = (2 * a - 1) + 1),
        HasRainbow c₁ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) ∨
    (IsPrism H ∧ HasRainbow c₁ (⊤ : SimpleGraph (Fin (a + 1)))) := by
  rcases hr with ⟨f, hrain⟩
  let proj₁ (i : Fin (2 * a)) : Fin n₁ := ⟨(f i).val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ (f i).isLt)⟩
  let proj₂ (i : Fin (2 * a)) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
  -- Key constraint: between any two distinct fibers q₁ ≠ q₂, at most ONE edge of H!
  have hcross_le1 : ∀ u₁ v₁ u₂ v₂ : Fin (2 * a), H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      proj₁ u₁ = proj₁ u₂ → proj₁ v₁ = proj₁ v₂ → proj₁ u₁ ≠ proj₁ v₁ → s(u₁, v₁) = s(u₂, v₂) :=
    fun u₁ v₁ u₂ v₂ h1 h2 hq1 hq2 hne => by
      apply hrain h1 h2
      change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
             (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
      rw [if_neg hne, if_neg (by rw [← hq1, ← hq2]; exact hne), hq1, hq2]
  by_cases hinj : Function.Injective proj₁
  · left
    refine ⟨⟨proj₁, hinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
    apply hrain h1 h2
    change (if proj₁ u₁ = proj₁ v₁ then _ else c₁.color (proj₁ u₁) (proj₁ v₁)) =
           (if proj₁ u₂ = proj₁ v₂ then _ else c₁.color (proj₁ u₂) (proj₁ v₂))
    rw [if_neg (hinj.ne (H.ne_of_adj h1)), if_neg (hinj.ne (H.ne_of_adj h2))]
    exact hcol
  · -- Non-injective: pick a fiber F of size s ≥ 2
    unfold Function.Injective at hinj; push Not at hinj
    rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
    let fiber (q : Fin n₁) : Finset (Fin (2 * a)) := Finset.univ.filter (fun x => proj₁ x = q)
    let q₀ : Fin n₁ := proj₁ i₁
    let F : Finset (Fin (2 * a)) := fiber q₀
    have hF_ge2 : 2 ≤ F.card := by
      have hsub : ({i₁, i₂} : Finset _) ⊆ F := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by simp [q₀, hsame]⟩
      exact (show ({i₁, i₂} : Finset _).card = 2 by simp [hi12]).symm.trans_le (Finset.card_le_card hsub)
    by_cases hAll : F = Finset.univ
    · -- Case 2: All vertices in single fiber q₀ → rainbow H in c₂!
      right; left
      have hall : ∀ x : Fin (2 * a), proj₁ x = q₀ := fun x =>
        (mem_filter.mp (show x ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hAll]; exact mem_univ x)).2
      have hinj2 : Function.Injective proj₂ := fun x y hxy => by
        apply f.injective; apply Fin.ext
        have hd : (f x).val / n₂ = (f y).val / n₂ :=
          (congrArg Fin.val (hall x)).trans (congrArg Fin.val (hall y)).symm
        have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
        have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
        rw [hd, hm] at h1; omega
      refine ⟨⟨proj₂, hinj2⟩, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
      apply hrain h1 h2
      change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
             (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
      rw [if_pos ((hall u₁).trans (hall v₁).symm), if_pos ((hall u₂).trans (hall v₂).symm)]
      exact hcol
    · -- Fiber-crossing constraint: for EVERY fiber G = fiber q (2 ≤ |G| < 2a),
      -- every w ∉ G has at most 1 neighbor in G!
      have hG_closed : ∀ (q : Fin n₁) (w : Fin (2 * a)), w ∉ fiber q →
          ((fiber q).filter (H.Adj w)).card ≤ 1 := fun q w hw => by
        by_contra hgt; push Not at hgt
        rcases Finset.one_lt_card.mp hgt with ⟨u1, h1, u2, h2, hu12⟩
        rcases mem_filter.mp h1 with ⟨hu1F, ha1⟩
        rcases mem_filter.mp h2 with ⟨hu2F, ha2⟩
        have hpw : proj₁ w ≠ q := fun e => hw (mem_filter.mpr ⟨mem_univ _, e⟩)
        have hs := hcross_le1 w u1 w u2 ha1 ha2 rfl ((mem_filter.mp hu1F).2.trans (mem_filter.mp hu2F).2.symm)
          (by rw [(mem_filter.mp hu1F).2]; exact hpw)
        rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
        · exact hu12 e
        · exact H.ne_of_adj ha2 e
      -- Double-count edges between G and V \ G for ANY proper fiber G of size s ≥ 2:
      -- forces s * (a + 2 - s) ≤ 2 * a, i.e., (s - 2) * (a - s) ≤ 0, so s = 2 OR s = a!
      have hG_size : ∀ q : Fin n₁, 2 ≤ (fiber q).card → fiber q ≠ Finset.univ →
          (fiber q).card = 2 ∨ (fiber q).card = a := fun q hge2 hneU => by
        set G := fiber q
        set s := G.card
        have hs_le : s ≤ a := by
          have hex : ∃ w : Fin (2 * a), w ∉ G := by
            by_contra hall; push Not at hall; exact hneU (Finset.eq_univ_iff_forall.mpr hall)
          rcases hex with ⟨w, hw⟩
          have h1 : (G.filter (H.Adj w)).card ≤ 1 := hG_closed q w hw
          have h2 : ((Finset.univ \ G).filter (H.Adj w)).card ≤ (Finset.univ \ G).card - 1 := by
            have hsub : (Finset.univ \ G).filter (H.Adj w) ⊆ (Finset.univ \ G).erase w := fun x hx =>
              mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hx).2).symm, (mem_filter.mp hx).1⟩
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ w, hw⟩))
          have hsp : H.degree w = (G.filter (H.Adj w)).card + ((Finset.univ \ G).filter (H.Adj w)).card := by
            rw [SimpleGraph.degree]
            have hp : H.neighborFinset w = G.filter (H.Adj w) ∪ (Finset.univ \ G).filter (H.Adj w) := by
              ext x; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
              by_cases hx : x ∈ G <;> simp [hx]
            have hd_j : Disjoint (G.filter (H.Adj w)) ((Finset.univ \ G).filter (H.Adj w)) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
            rw [hp, Finset.card_union_of_disjoint hd_j]
          have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
          rw [Finset.card_univ, Fintype.card_fin] at hsd
          have := hdeg w; omega
        let cross := (G ×ˢ (Finset.univ \ G)).filter (fun p : Fin (2 * a) × Fin (2 * a) => H.Adj p.1 p.2)
        have hcr_le : cross.card ≤ 2 * a - s := by
          have : cross.card = ∑ y ∈ Finset.univ \ G, (G.filter (H.Adj y)).card := by
            simp only [cross, Finset.card_filter, Finset.sum_product_right]
            exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [H.adj_comm]
          rw [this]
          calc _ ≤ ∑ _y ∈ Finset.univ \ G, 1 := Finset.sum_le_sum fun y hy => hG_closed q y (mem_sdiff.mp hy).2
            _ = (Finset.univ \ G).card := by simp
            _ = 2 * a - s := by
                  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
                  rw [Finset.card_univ, Fintype.card_fin] at hsd; omega
        have hcr_ge : s * (a + 1 - s) ≤ cross.card := by
          have : cross.card = ∑ x ∈ G, ((Finset.univ \ G).filter (H.Adj x)).card := by
            simp only [cross, Finset.card_filter, Finset.sum_product]
          rw [this]
          calc s * (a + 1 - s) = ∑ _x ∈ G, (a + 1 - s) := by simp [s]
            _ ≤ _ := Finset.sum_le_sum fun x hx => by
                  have hsp : H.degree x = (G.filter (H.Adj x)).card + ((Finset.univ \ G).filter (H.Adj x)).card := by
                    rw [SimpleGraph.degree]
                    have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ (Finset.univ \ G).filter (H.Adj x) := by
                      ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
                      by_cases hy : y ∈ G <;> simp [hy]
                    have hd_j : Disjoint (G.filter (H.Adj x)) ((Finset.univ \ G).filter (H.Adj x)) := by
                      rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_filter.mp hy1).1
                    rw [hp, Finset.card_union_of_disjoint hd_j]
                  have h1 : (G.filter (H.Adj x)).card ≤ s - 1 :=
                    (Finset.card_le_card fun y hy => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hy).2).symm, (mem_filter.mp hy).1⟩).trans_eq
                      (Finset.card_erase_of_mem hx)
                  have := hdeg x; omega
        have hprod : s * (a + 2 - s) ≤ 2 * a := by
          have h1 := hcr_ge.trans hcr_le
          have h2 : s * (a + 2 - s) = s * (a + 1 - s) + s := by
            rw [show a + 2 - s = (a + 1 - s) + 1 by omega, mul_add, mul_one]
          omega
        zify [show s ≤ a + 2 by omega] at hprod
        have : ((s : ℤ) - 2) * ((a : ℤ) - (s : ℤ)) ≤ 0 := by nlinarith
        have hcases : (s : ℤ) ≤ 2 ∨ (a : ℤ) ≤ (s : ℤ) := by
          by_contra h; push Not at h
          have : 0 < ((s : ℤ) - 2) * ((a : ℤ) - (s : ℤ)) := mul_pos (by omega) (by omega)
          linarith
        omega
      -- Also check: if SOME fiber has size s = a (with a ≥ 3), then H ≅ K_a □ K_2 and c₁ has K_{a+1}!
      have hne_any_univ : ∀ q : Fin n₁, fiber q ≠ Finset.univ := fun q hq => by
        have hqeq : q = q₀ := by
          have : i₁ ∈ fiber q := by rw [hq]; exact mem_univ i₁
          exact (mem_filter.mp this).2.symm
        subst hqeq; exact hAll hq
      by_cases hex_a : ∃ q : Fin n₁, (fiber q).card = a ∧ 3 ≤ a
      · -- Case 4: Prism K_a □ K_2 + rainbow K_{a+1} in c₁!
        right; right; right
        rcases hex_a with ⟨q, hqa, ha3⟩
        set G := fiber q
        set Gc := Finset.univ \ G
        have hGc_card : Gc.card = a := by
          have hsd : Gc.card + G.card = (Finset.univ : Finset (Fin (2 * a))).card :=
            Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
          rw [Finset.card_univ, Fintype.card_fin, show G.card = a from hqa] at hsd; omega
        -- Every y ∈ Gc has ≤ 1 neighbor in G, and deg(y) ≥ a with |Gc \ {y}| = a - 1 →
        -- EXACTLY 1 neighbor in G AND adjacent to ALL of Gc \ {y}!
        have hGc_deg : ∀ y ∈ Gc, (G.filter (H.Adj y)).card = 1 ∧ (Gc.filter (H.Adj y)).card = a - 1 := fun y hy => by
          have h1 : (G.filter (H.Adj y)).card ≤ 1 := hG_closed q y (mem_sdiff.mp hy).2
          have h2 : (Gc.filter (H.Adj y)).card ≤ a - 1 :=
            (Finset.card_le_card fun z hz => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩).trans_eq
              (by rw [Finset.card_erase_of_mem hy, hGc_card])
          have hsp : H.degree y = (G.filter (H.Adj y)).card + (Gc.filter (H.Adj y)).card := by
            rw [SimpleGraph.degree]
            have hp : H.neighborFinset y = G.filter (H.Adj y) ∪ Gc.filter (H.Adj y) := by
              ext x; simp only [Gc, SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
              by_cases hx : x ∈ G <;> simp [hx]
            have hd_j : Disjoint (G.filter (H.Adj y)) (Gc.filter (H.Adj y)) := by
              rw [Finset.disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
            rw [hp, Finset.card_union_of_disjoint hd_j]
          have := hdeg y; omega
        -- Every x ∈ G has ≤ a - 1 neighbors in G, so ≥ 1 neighbor in Gc; total cross edges = a →
        -- EXACTLY 1 neighbor in Gc AND adjacent to ALL of G \ {x}!
        have hG_deg : ∀ x ∈ G, (Gc.filter (H.Adj x)).card = 1 ∧ (G.filter (H.Adj x)).card = a - 1 := by
          let cross := (G ×ˢ Gc).filter (fun p : Fin (2 * a) × Fin (2 * a) => H.Adj p.1 p.2)
          have hcr_eq : cross.card = a := by
            have : cross.card = ∑ y ∈ Gc, (G.filter (H.Adj y)).card := by
              simp only [cross, Finset.card_filter, Finset.sum_product_right]
              exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [H.adj_comm]
            rw [this, Finset.sum_congr rfl fun y hy => (hGc_deg y hy).1, Finset.sum_const, hGc_card, smul_eq_mul, mul_one]
          have hge1 : ∀ x ∈ G, 1 ≤ (Gc.filter (H.Adj x)).card := fun x hx => by
            have h2 : (G.filter (H.Adj x)).card ≤ a - 1 :=
              (Finset.card_le_card fun z hz => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩).trans_eq
                (by rw [Finset.card_erase_of_mem hx, hqa])
            have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
              rw [SimpleGraph.degree]
              have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
                ext y; simp only [Gc, SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
                by_cases hy : y ∈ G <;> simp [hy]
              have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
                rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_filter.mp hy1).1
              rw [hp, Finset.card_union_of_disjoint hd_j]
            have := hdeg x; omega
          have hsum_x : ∑ x ∈ G, (Gc.filter (H.Adj x)).card = a := by
            have : cross.card = ∑ x ∈ G, (Gc.filter (H.Adj x)).card := by
              simp only [cross, Finset.card_filter, Finset.sum_product]
            exact this.symm.trans hcr_eq
          intro x hx
          have hx1 : (Gc.filter (H.Adj x)).card = 1 := by
            by_contra hne1
            have hgt1 : 2 ≤ (Gc.filter (H.Adj x)).card := by have := hge1 x hx; omega
            have hrest : a - 1 ≤ ∑ x' ∈ G.erase x, (Gc.filter (H.Adj x')).card :=
              calc a - 1 = ∑ _x' ∈ G.erase x, 1 := by rw [Finset.sum_const, Finset.card_erase_of_mem hx, hqa, smul_eq_mul, mul_one]
                _ ≤ _ := Finset.sum_le_sum fun x' hx' => hge1 x' (mem_erase.mp hx').2
            rw [← Finset.add_sum_erase G _ hx] at hsum_x; omega
          have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
            rw [SimpleGraph.degree]
            have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
              ext y; simp only [Gc, SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
              by_cases hy : y ∈ G <;> simp [hy]
            have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
              rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_filter.mp hy1).1
            rw [hp, Finset.card_union_of_disjoint hd_j]
          have h2 : (G.filter (H.Adj x)).card ≤ a - 1 :=
            (Finset.card_le_card fun z hz => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩).trans_eq
              (by rw [Finset.card_erase_of_mem hx, hqa])
          have := hdeg x; exact ⟨hx1, by omega⟩
        -- Build explicit isomorphism H ≅ graphPrism a!
        have hG_clique : ∀ x₁ ∈ G, ∀ x₂ ∈ G, x₁ ≠ x₂ → H.Adj x₁ x₂ := fun x₁ hx1 x₂ hx2 hne => by
          have hsub : G.filter (H.Adj x₁) ⊆ G.erase x₁ := fun z hz =>
            mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩
          have heq : G.filter (H.Adj x₁) = G.erase x₁ :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx1, hqa, (hG_deg x₁ hx1).2])
          exact (mem_filter.mp (heq.symm ▸ mem_erase.mpr ⟨hne.symm, hx2⟩)).2
        have hGc_clique : ∀ y₁ ∈ Gc, ∀ y₂ ∈ Gc, y₁ ≠ y₂ → H.Adj y₁ y₂ := fun y₁ hy1 y₂ hy2 hne => by
          have hsub : Gc.filter (H.Adj y₁) ⊆ Gc.erase y₁ := fun z hz =>
            mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩
          have heq : Gc.filter (H.Adj y₁) = Gc.erase y₁ :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hy1, hGc_card, (hGc_deg y₁ hy1).2])
          exact (mem_filter.mp (heq.symm ▸ mem_erase.mpr ⟨hne.symm, hy2⟩)).2
        let mate (x : G) : Gc :=
          ⟨Classical.choose (Finset.card_pos.mp (by rw [(hG_deg x.1 x.2).1]; decide)),
           (mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(hG_deg x.1 x.2).1]; decide)))).1⟩
        have hmate_adj : ∀ x : G, H.Adj x.1 (mate x).1 := fun x =>
          (mem_filter.mp (Classical.choose_spec (Finset.card_pos.mp (by rw [(hG_deg x.1 x.2).1]; decide)))).2
        have hmate_inj : Function.Injective mate := fun x1 x2 heq => by
          by_contra hne
          have hsub : ({x1.1, x2.1} : Finset _) ⊆ G.filter (H.Adj (mate x1).1) := by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact mem_filter.mpr ⟨x1.2, (hmate_adj x1).symm⟩
            · exact mem_filter.mpr ⟨x2.2, (heq ▸ hmate_adj x2).symm⟩
          have hne' : x1.1 ≠ x2.1 := fun e => hne (Subtype.ext e)
          have h2 : ({x1.1, x2.1} : Finset _).card = 2 := by simp [hne']
          have := (h2 ▸ Finset.card_le_card hsub).trans_eq (hGc_deg (mate x1).1 (mate x1).2).1
          omega
        have hmate_bij : Function.Bijective mate := (Fintype.bijective_iff_injective_and_card mate).mpr
          ⟨hmate_inj, by simp [hqa, hGc_card]⟩
        let eG : Fin a ≃ G := Fintype.equivOfCardEq (by simp [hqa])
        let eGc : Fin a ≃ Gc := eG.trans (Equiv.ofBijective mate hmate_bij)
        let eV : Fin (2 * a) ≃ Fin (2 * a) := Equiv.symm {
          toFun := fun j => if hj : j.val < a then (eG ⟨j.val, hj⟩).1 else (eGc ⟨j.val - a, by have := j.isLt; omega⟩).1
          invFun := fun z =>
            if hz : z ∈ G then ⟨(eG.symm ⟨z, hz⟩).val, by have := (eG.symm ⟨z, hz⟩).isLt; omega⟩
            else ⟨a + (eGc.symm ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩).val, by have := (eGc.symm ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩).isLt; omega⟩
          left_inv := fun j => by
            apply Fin.ext; by_cases hj : j.val < a
            · simp only [dif_pos hj, dif_pos (eG ⟨j.val, hj⟩).2, Subtype.coe_eta, Equiv.symm_apply_apply]
            · have hnm : (eGc ⟨j.val - a, by omega⟩).1 ∉ G := (mem_sdiff.mp (eGc ⟨j.val - a, by omega⟩).2).2
              simp only [dif_neg hj, dif_neg hnm, Subtype.coe_eta, Equiv.symm_apply_apply]; omega
          right_inv := fun z => by
            by_cases hz : z ∈ G
            · simp only [dif_pos hz, dif_pos (eG.symm ⟨z, hz⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
            · simp only [dif_neg hz, dif_neg (show ¬ a + (eGc.symm ⟨z, mem_sdiff.mpr ⟨mem_univ z, hz⟩⟩).val < a by omega),
                Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
        }
        have hcross_iff : ∀ (x : G) (y : Gc), H.Adj x.1 y.1 ↔ y = mate x := fun x y => by
          constructor
          · intro hadj
            have heq_f : Gc.filter (H.Adj x.1) = {(mate x).1} :=
              Finset.eq_singleton_iff_unique_mem.mpr
                ⟨mem_filter.mpr ⟨(mate x).2, hmate_adj x⟩, fun z hz => by
                  by_contra hne
                  have h2 : ({z, (mate x).1} : Finset _).card = 2 := by simp [hne]
                  have hsub : ({z, (mate x).1} : Finset _) ⊆ Gc.filter (H.Adj x.1) := by
                    intro w hw; simp only [mem_insert, mem_singleton] at hw
                    rcases hw with rfl | rfl <;> [exact hz; exact mem_filter.mpr ⟨(mate x).2, hmate_adj x⟩]
                  have := (h2 ▸ Finset.card_le_card hsub).trans_eq (hG_deg x.1 x.2).1; omega⟩
            exact Subtype.ext (mem_singleton.mp (heq_f ▸ mem_filter.mpr ⟨y.2, hadj⟩))
          · rintro rfl; exact hmate_adj x
        have hiso : IsPrism H := ⟨a, eV, fun u w => by
          have heV_symm : ∀ j : Fin (2 * a), eV.symm j =
              if hj : j.val < a then (eG ⟨j.val, hj⟩).1 else (eGc ⟨j.val - a, by have := j.isLt; omega⟩).1 := fun _ => rfl
          set i := eV u; set j := eV w
          have hu : u = eV.symm i := (eV.symm_apply_apply u).symm
          have hw : w = eV.symm j := (eV.symm_apply_apply w).symm
          rw [hu, hw, heV_symm i, heV_symm j]
          by_cases hi : i.val < a <;> by_cases hj : j.val < a
          · rw [dif_pos hi, dif_pos hj]
            constructor
            · intro h; refine ⟨fun e => H.ne_of_adj h (by have h' : (⟨i.val, hi⟩ : Fin a) = ⟨j.val, hj⟩ := Fin.ext (congrArg (Fin.val : Fin (2 * a) → ℕ) e); rw [h']), Or.inl (by simp [hi, hj])⟩
            · intro ⟨hne, _⟩; exact hG_clique _ (eG ⟨i.val, hi⟩).2 _ (eG ⟨j.val, hj⟩).2
                (fun e => hne (Fin.ext (by simpa using congrArg Fin.val (eG.injective (Subtype.ext e)))))
          · rw [dif_pos hi, dif_neg hj]
            have hne_ij : i ≠ j := fun e => hj (e ▸ hi)
            constructor
            · intro h; have hm := (hcross_iff (eG ⟨i.val, hi⟩) (eGc ⟨j.val - a, by have := j.isLt; omega⟩)).mp h
              have heq_i : (⟨j.val - a, by have := j.isLt; omega⟩ : Fin a) = ⟨i.val, hi⟩ := eGc.injective hm
              exact ⟨hne_ij, Or.inr (Or.inl (by have := congrArg Fin.val heq_i; dsimp at this; omega))⟩
            · intro ⟨_, hcond⟩; rcases hcond with h1 | h2 | h3
              · simp [hi, hj] at h1
              · refine (hcross_iff (eG ⟨i.val, hi⟩) (eGc ⟨j.val - a, by have := j.isLt; omega⟩)).mpr ?_
                have hidx : (⟨j.val - a, by have := j.isLt; omega⟩ : Fin a) = ⟨i.val, hi⟩ := Fin.ext (by dsimp; omega)
                change eG.trans (Equiv.ofBijective mate hmate_bij) ⟨j.val - a, _⟩ = mate (eG ⟨i.val, hi⟩)
                rw [hidx]; rfl
              · omega
          · rw [dif_neg hi, dif_pos hj]
            have hne_ij : i ≠ j := fun e => hi (e ▸ hj)
            constructor
            · intro h; have hm := (hcross_iff (eG ⟨j.val, hj⟩) (eGc ⟨i.val - a, by have := i.isLt; omega⟩)).mp h.symm
              have heq_j : (⟨i.val - a, by have := i.isLt; omega⟩ : Fin a) = ⟨j.val, hj⟩ := eGc.injective hm
              exact ⟨hne_ij, Or.inr (Or.inr (by have := congrArg Fin.val heq_j; dsimp at this; omega))⟩
            · intro ⟨_, hcond⟩; rcases hcond with h1 | h2 | h3
              · simp [hi, hj] at h1
              · omega
              · refine ((hcross_iff (eG ⟨j.val, hj⟩) (eGc ⟨i.val - a, by have := i.isLt; omega⟩)).mpr ?_).symm
                have hidx : (⟨i.val - a, by have := i.isLt; omega⟩ : Fin a) = ⟨j.val, hj⟩ := Fin.ext (by dsimp; omega)
                change eG.trans (Equiv.ofBijective mate hmate_bij) ⟨i.val - a, _⟩ = mate (eG ⟨j.val, hj⟩)
                rw [hidx]; rfl
          · rw [dif_neg hi, dif_neg hj]
            constructor
            · intro h; exact ⟨fun e => H.ne_of_adj h (by have h' : (⟨i.val - a, by have := i.isLt; omega⟩ : Fin a) = ⟨j.val - a, by have := j.isLt; omega⟩ := Fin.ext (by have := congrArg Fin.val e; dsimp; omega); rw [h']), Or.inl (by simp [hi, hj])⟩
            · intro ⟨hne, _⟩; exact hGc_clique _ (eGc ⟨i.val - a, by have := i.isLt; omega⟩).2 _
                (eGc ⟨j.val - a, by have := j.isLt; omega⟩).2
                (fun e => hne (Fin.ext (by have := congrArg Fin.val (eGc.injective (Subtype.ext e)); dsimp at this; omega)))⟩
        -- Show proj₁ is injective on Gc and avoids q → rainbow K_{a+1} in c₁!
        have hproj_Gc_inj : Set.InjOn proj₁ (Gc : Set (Fin (2 * a))) := fun y1 hy1 y2 hy2 hpy => by
          by_contra hne
          have h12 : H.Adj y1 y2 := hGc_clique y1 hy1 y2 hy2 hne
          -- Fiber q' = proj₁ y1 has size ≥ 2 and ≠ univ, so by hG_size it has size 2 or a;
          -- if size 2, say {y1, y2}: since a ≥ 3, pick y3 ∈ Gc \ {y1, y2}, then y3 is adj to BOTH y1 and y2 → contradiction!
          set q' := proj₁ y1
          have hge2 : 2 ≤ (fiber q').card := by
            have hsub : ({y1, y2} : Finset _) ⊆ fiber q' := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, by simp [q', hpy]⟩
            exact (show ({y1, y2} : Finset _).card = 2 by simp [hne]).symm.trans_le (Finset.card_le_card hsub)
          have hq'_ne : q' ≠ q := fun e => (mem_sdiff.mp hy1).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
          have hsub_Gc : fiber q' ⊆ Gc := fun z hz => mem_sdiff.mpr ⟨mem_univ z, fun hG =>
            hq'_ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hG).2)⟩
          rcases hG_size q' hge2 (hne_any_univ q') with h2 | hqa'
          · -- |fiber q'| = 2 < a = |Gc|, so pick y3 ∈ Gc \ fiber q' → adj to both y1, y2!
            have hex3 : ∃ y3 ∈ Gc, y3 ∉ fiber q' := by
              by_contra hall; push Not at hall
              have := Finset.card_le_card (fun z hz => hall z hz); omega
            rcases hex3 with ⟨y3, hy3Gc, hy3n⟩
            have hsub2 : ({y1, y2} : Finset _) ⊆ (fiber q').filter (H.Adj y3) := by
              intro z hz; simp only [mem_insert, mem_singleton] at hz
              rcases hz with hz1 | hz2
              · rw [hz1]
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩, hGc_clique y3 hy3Gc y1 hy1 (fun e => hy3n (e ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩))⟩
              · rw [hz2]
                exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpy.symm⟩, hGc_clique y3 hy3Gc y2 hy2 (fun e => hy3n (e ▸ mem_filter.mpr ⟨mem_univ _, hpy.symm⟩))⟩
            have hcard2 : ({y1, y2} : Finset _).card = 2 := by simp [hne]
            have := hcard2.symm.trans_le ((Finset.card_le_card hsub2).trans (hG_closed q' y3 hy3n))
            omega
          · -- fiber q' = Gc! Then G and Gc are two full fibers with a ≥ 3 matching edges between them → collide!
            have hGq' : fiber q' = Gc := Finset.eq_of_subset_of_card_le hsub_Gc (by rw [hGc_card, hqa'])
            let x1 : G := eG ⟨0, by omega⟩
            let x2 : G := eG ⟨1, by omega⟩
            have hne12 : x1 ≠ x2 := fun e => by have := congrArg Fin.val (eG.injective e); dsimp at this; omega
            have h1p : proj₁ x1.1 = q := (mem_filter.mp x1.2).2
            have h2p : proj₁ x2.1 = q := (mem_filter.mp x2.2).2
            have hm1p : proj₁ (mate x1).1 = q' := (mem_filter.mp (show (mate x1).1 ∈ fiber q' by rw [hGq']; exact (mate x1).2)).2
            have hm2p : proj₁ (mate x2).1 = q' := (mem_filter.mp (show (mate x2).1 ∈ fiber q' by rw [hGq']; exact (mate x2).2)).2
            have hs := hcross_le1 x1.1 (mate x1).1 x2.1 (mate x2).1 (hmate_adj x1) (hmate_adj x2)
              (h1p.trans h2p.symm) (hm1p.trans hm2p.symm) (by rw [h1p, hm1p]; exact hq'_ne.symm)
            rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
            · exact hne12 (Subtype.ext e)
            · exact (mem_sdiff.mp (mate x2).2).2 (e ▸ x1.2)
        -- Map 0..a-1 to Gc and a to any vertex of G!
        let x0 : G := eG ⟨0, by omega⟩
        let kMap : Fin (a + 1) → Fin n₁ := fun i =>
          if hi : i.val < a then proj₁ (eGc ⟨i.val, hi⟩).1 else q
        have hkInj : Function.Injective kMap := fun i j heq => by
          by_cases hi : i.val < a <;> by_cases hj : j.val < a
          · dsimp [kMap] at heq; rw [dif_pos hi, dif_pos hj] at heq
            have := eGc.injective (Subtype.ext (hproj_Gc_inj (eGc ⟨i.val, hi⟩).2 (eGc ⟨j.val, hj⟩).2 heq))
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · exfalso; dsimp [kMap] at heq; rw [dif_pos hi, dif_neg hj] at heq
            exact (mem_sdiff.mp (eGc ⟨i.val, hi⟩).2).2 (mem_filter.mpr ⟨mem_univ _, heq⟩)
          · exfalso; dsimp [kMap] at heq; rw [dif_neg hi, dif_pos hj] at heq
            exact (mem_sdiff.mp (eGc ⟨j.val, hj⟩).2).2 (mem_filter.mpr ⟨mem_univ _, heq.symm⟩)
          · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
        -- Lift every edge of K_{a+1} to an edge of H between the corresponding fibers!
        let liftV (i : Fin (a + 1)) (j : Fin (a + 1)) : Fin (2 * a) :=
          if hi : i.val < a then (eGc ⟨i.val, hi⟩).1
          else (eG ⟨if hj : j.val < a then j.val else 0, by split_ifs <;> omega⟩).1
        have hproj_lift : ∀ i j : Fin (a + 1), proj₁ (liftV i j) = kMap i := fun i j => by
          by_cases hi : i.val < a
          · dsimp [liftV, kMap]; rw [dif_pos hi, dif_pos hi]
          · dsimp [liftV, kMap]; simp only [dif_neg hi]
            exact (mem_filter.mp (eG ⟨if hj : j.val < a then j.val else 0, by split_ifs <;> omega⟩).2).2
        have hlift_eq : ∀ (x : Fin (a + 1)) (hx : x.val < a) (hp : (if x.val < a then x.val else 0) < a),
            (eG ⟨if x.val < a then x.val else 0, hp⟩).1 = (eG ⟨x.val, hx⟩).1 := fun x hx hp =>
          congrArg Subtype.val (congrArg eG (Fin.ext (by simp [hx])))
        have hadj_lift : ∀ i j : Fin (a + 1), i ≠ j → H.Adj (liftV i j) (liftV j i) := fun i j hij => by
          by_cases hi : i.val < a <;> by_cases hj : j.val < a
          · dsimp [liftV]; rw [dif_pos hi, dif_pos hj]
            exact hGc_clique _ (eGc ⟨i.val, hi⟩).2 _ (eGc ⟨j.val, hj⟩).2
              (fun e => hij (Fin.ext (by simpa using congrArg Fin.val (eGc.injective (Subtype.ext e)))))
          · dsimp [liftV]; simp only [dif_pos hi, dif_neg hj]
            rw [hlift_eq i hi _]
            change H.Adj (mate (eG ⟨i.val, hi⟩)).1 (eG ⟨i.val, hi⟩).1
            exact (hmate_adj (eG ⟨i.val, hi⟩)).symm
          · dsimp [liftV]; simp only [dif_neg hi, dif_pos hj]
            rw [hlift_eq j hj _]
            change H.Adj (eG ⟨j.val, hj⟩).1 (mate (eG ⟨j.val, hj⟩)).1
            exact hmate_adj (eG ⟨j.val, hj⟩)
          · exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
        refine ⟨hiso, ⟨kMap, hkInj⟩, fun u1 v1 u2 v2 h1 h2 hcol => ?_⟩
        have hcol_orig : (c₁.lexProd c₂ hn₁ hn₂).color (f (liftV u1 v1)) (f (liftV v1 u1)) =
                         (c₁.lexProd c₂ hn₁ hn₂).color (f (liftV u2 v2)) (f (liftV v2 u2)) := by
          change (if proj₁ (liftV u1 v1) = proj₁ (liftV v1 u1) then _ else c₁.color (proj₁ (liftV u1 v1)) (proj₁ (liftV v1 u1))) =
                 (if proj₁ (liftV u2 v2) = proj₁ (liftV v2 u2) then _ else c₁.color (proj₁ (liftV u2 v2)) (proj₁ (liftV v2 u2)))
          rw [hproj_lift u1 v1, hproj_lift v1 u1, hproj_lift u2 v2, hproj_lift v2 u2,
              if_neg (hkInj.ne h1), if_neg (hkInj.ne h2)]
          exact hcol
        have hs := hrain (hadj_lift u1 v1 h1) (hadj_lift u2 v2 h2) hcol_orig
        have hret : s(kMap u1, kMap v1) = s(kMap u2, kMap v2) := by
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [← hproj_lift u1 v1, ← hproj_lift u2 v2, e1],
                                            by rw [← hproj_lift v1 u1, ← hproj_lift v2 u2, e2]⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [← hproj_lift u1 v1, ← hproj_lift v2 u2, e1],
                                            by rw [← hproj_lift v1 u1, ← hproj_lift u2 v2, e2]⟩)
        rcases Sym2.eq_iff.mp hret with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨hkInj e1, hkInj e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨hkInj e1, hkInj e2⟩)
      · -- Case 3: EVERY nontrivial fiber has size 2 (since either a = 2 or no fiber has size a)!
        -- Show there is a UNIQUE nontrivial fiber {u₀, v₀}, it is a triangle-free edge, → H / {u₀, v₀} in c₁!
        right; right; left
        have hall_le2 : ∀ q : Fin n₁, (fiber q).card ≤ 2 := fun q => by
          by_cases h2 : 2 ≤ (fiber q).card
          · rcases hG_size q h2 (hne_any_univ q) with h | ha_eq
            · omega
            · by_cases ha3 : 3 ≤ a
              · exact absurd ⟨q, ha_eq, ha3⟩ hex_a
              · omega
          · omega
        have hF_eq2 : F.card = 2 := le_antisymm (hall_le2 q₀) hF_ge2
        rcases Finset.card_eq_two.mp hF_eq2 with ⟨u₀, v₀, huv_ne, hF_pair⟩
        have hpu0 : proj₁ u₀ = q₀ := (mem_filter.mp (show u₀ ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hF_pair]; exact mem_insert_self u₀ {v₀})).2
        have hpv0 : proj₁ v₀ = q₀ := (mem_filter.mp (show v₀ ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hF_pair]; exact mem_insert_of_mem (mem_singleton_self v₀))).2
        -- First show {u₀, v₀} is triangle-free (every z ∉ F has ≤ 1 neighbor in F)!
        have htf : ∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z) := fun z ⟨huz, hvz⟩ => by
          have hz_nF : z ∉ F := fun hzF => by
            rw [hF_pair] at hzF; rcases mem_insert.mp hzF with rfl | hz'
            · exact H.loopless.irrefl z huz
            · exact H.loopless.irrefl z ((mem_singleton.mp hz') ▸ hvz)
          have hsub : ({u₀, v₀} : Finset _) ⊆ F.filter (H.Adj z) := by
            intro w hw; simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl <;> [exact mem_filter.mpr ⟨hF_pair.symm ▸ mem_insert_self _ _, huz.symm⟩;
              exact mem_filter.mpr ⟨hF_pair.symm ▸ mem_insert_of_mem (mem_singleton_self _), hvz.symm⟩]
          have := ((show ({u₀, v₀} : Finset _).card = 2 by simp [huv_ne]) ▸ Finset.card_le_card hsub).trans (hG_closed q₀ z hz_nF)
          omega
        -- Hence u₀, v₀ have NO common neighbors, and deg(u₀) ≥ a, deg(v₀) ≥ a, V = 2a →
        -- {u₀, v₀} MUST be an edge of H (otherwise 2a - 2 ≥ deg u₀ + deg v₀ ≥ 2a, contradiction!)
        have huv_adj : H.Adj u₀ v₀ := by
          by_contra hnadj
          have hdisj : Disjoint (H.neighborFinset u₀) (H.neighborFinset v₀) := by
            rw [Finset.disjoint_left]; intro z h1 h2
            exact htf z ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp h1, (SimpleGraph.mem_neighborFinset _ _ _).mp h2⟩
          have hsub : H.neighborFinset u₀ ∪ H.neighborFinset v₀ ⊆ (Finset.univ.erase u₀).erase v₀ := by
            intro z hz; rcases mem_union.mp hz with h1 | h2
            · have ha1 := (SimpleGraph.mem_neighborFinset _ _ _).mp h1
              exact mem_erase.mpr ⟨fun e => hnadj (e ▸ ha1), mem_erase.mpr ⟨(H.ne_of_adj ha1).symm, mem_univ z⟩⟩
            · have ha2 := (SimpleGraph.mem_neighborFinset _ _ _).mp h2
              exact mem_erase.mpr ⟨(H.ne_of_adj ha2).symm, mem_erase.mpr ⟨fun e => hnadj (e ▸ ha2.symm), mem_univ z⟩⟩
          have hcard := (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card hsub
          rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, mem_univ v₀⟩),
              Finset.card_erase_of_mem (mem_univ u₀), Finset.card_univ, Fintype.card_fin] at hcard
          have hdu := hdeg u₀; have hdv := hdeg v₀
          have hdu' : a ≤ (H.neighborFinset u₀).card := hdu
          have hdv' : a ≤ (H.neighborFinset v₀).card := hdv
          omega
        -- Moreover, EVERY vertex z ∉ {u₀, v₀} is adjacent to EXACTLY one of u₀, v₀!
        have hpart_uv : ∀ z : Fin (2 * a), z ≠ u₀ → z ≠ v₀ → (H.Adj u₀ z ∨ H.Adj v₀ z) := fun z hzu hzv => by
          have hdisj : Disjoint ((H.neighborFinset u₀).erase v₀) ((H.neighborFinset v₀).erase u₀) := by
            rw [Finset.disjoint_left]; intro w h1 h2
            exact htf w ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2,
                         (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2⟩
          have hsub : (H.neighborFinset u₀).erase v₀ ∪ (H.neighborFinset v₀).erase u₀ ⊆ (Finset.univ.erase u₀).erase v₀ := by
            intro w hw; rcases mem_union.mp hw with h1 | h2
            · exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)).symm, mem_univ w⟩⟩
            · exact mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)).symm, mem_erase.mpr ⟨(mem_erase.mp h2).1, mem_univ w⟩⟩
          have hge : 2 * a - 2 ≤ ((H.neighborFinset u₀).erase v₀ ∪ (H.neighborFinset v₀).erase u₀).card := by
            rw [Finset.card_union_of_disjoint hdisj,
                Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv_adj),
                Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv_adj.symm)]
            have hdu' : a ≤ (H.neighborFinset u₀).card := hdeg u₀
            have hdv' : a ≤ (H.neighborFinset v₀).card := hdeg v₀
            omega
          have heq_s := Finset.eq_of_subset_of_card_le hsub (by
            rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, mem_univ v₀⟩),
                Finset.card_erase_of_mem (mem_univ u₀), Finset.card_univ, Fintype.card_fin]; exact hge)
          have hzm : z ∈ (H.neighborFinset u₀).erase v₀ ∪ (H.neighborFinset v₀).erase u₀ := by
            rw [heq_s]; exact mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, mem_univ z⟩⟩
          rcases mem_union.mp hzm with h1 | h2
          · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)
          · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)
        -- NO OTHER fiber can have size 2! (If {x, y} is another fiber of size 2, then x, y ∈ N(u₀) ∪ N(v₀):
        -- if both in N(u₀), collide at q₀; if one in N(u₀) and one in N(v₀), (u₀, x) and (v₀, y) collide on c₁(q₀, q')!)
        have huniq : ∀ x y : Fin (2 * a), x ≠ y → proj₁ x = proj₁ y → s(x, y) = s(u₀, v₀) := fun x y hxy hpxy => by
          by_cases hx0 : proj₁ x = q₀
          · have hxf : x ∈ F := mem_filter.mpr ⟨mem_univ _, hx0⟩
            have hyf : y ∈ F := mem_filter.mpr ⟨mem_univ _, hpxy.symm.trans hx0⟩
            rw [hF_pair] at hxf hyf
            rcases mem_insert.mp hxf with rfl | hx' <;> rcases mem_insert.mp hyf with rfl | hy'
            · exact absurd rfl hxy
            · rw [mem_singleton.mp hy']
            · rw [mem_singleton.mp hx', Sym2.eq_swap]
            · exact absurd ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm) hxy
          · exfalso
            have hxu : x ≠ u₀ := fun e => hx0 (e ▸ hpu0)
            have hxv : x ≠ v₀ := fun e => hx0 (e ▸ hpv0)
            have hyu : y ≠ u₀ := fun e => hx0 (hpxy.trans (e ▸ hpu0))
            have hyv : y ≠ v₀ := fun e => hx0 (hpxy.trans (e ▸ hpv0))
            rcases hpart_uv x hxu hxv with hux | hvx <;> rcases hpart_uv y hyu hyv with huy | hvy
            · have hs := hcross_le1 u₀ x u₀ y hux huy rfl hpxy (by rw [hpu0]; exact Ne.symm hx0)
              rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩ <;> [exact hxy e; exact hyu e.symm]
            · have hs := hcross_le1 u₀ x v₀ y hux hvy (hpu0.trans hpv0.symm) hpxy (by rw [hpu0]; exact Ne.symm hx0)
              rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩ <;> [exact huv_ne e; exact hyu e.symm]
            · have hs := hcross_le1 v₀ x u₀ y hvx huy (hpv0.trans hpu0.symm) hpxy (by rw [hpv0]; exact Ne.symm hx0)
              rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩ <;> [exact huv_ne e.symm; exact hyv e.symm]
            · have hs := hcross_le1 v₀ x v₀ y hvx hvy rfl hpxy (by rw [hpv0]; exact Ne.symm hx0)
              rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩ <;> [exact hxy e; exact hyv e.symm]
        -- Build rainbow embedding of `contractEdge H u₀ v₀` into `c₁` via `proj₁ ∘ v₀.succAbove`!
        refine ⟨u₀, v₀, huv_ne, huv_adj, htf, by omega, ?_⟩
        have hgen_emb : ∀ (v' : ℕ) (heq : 2 * a = v' + 1),
            HasRainbow c₁ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq huv_ne)) := by
          intro v' heq
          have hcast_back : ∀ (n : ℕ) (H0 : SimpleGraph (Fin (n + 1))) [DecidableRel H0.Adj]
              (u v : Fin (n + 1)) (huv : u ≠ v) (had : H0.Adj u v)
              (p : Fin (n + 1) → Fin n₁)
              (hr0 : ∀ ⦃x1 y1 x2 y2 : Fin (n + 1)⦄, H0.Adj x1 y1 → H0.Adj x2 y2 →
                (if p x1 = p y1 then c₂.color (⟨0, hn₂⟩) (⟨0, hn₂⟩) else c₁.color (p x1) (p y1)) =
                (if p x2 = p y2 then c₂.color (⟨0, hn₂⟩) (⟨0, hn₂⟩) else c₁.color (p x2) (p y2)) →
                s(x1, y1) = s(x2, y2))
              (huniq0 : ∀ x y, x ≠ y → p x = p y → s(x, y) = s(u, v))
              (hp_uv : p u = p v),
              HasRainbow c₁ (contractEdge H0 u v huv) := by
            intro n H0 _ u v huv had p hr0 huniq0 hp_uv
            have hpinj : Function.Injective (p ∘ v.succAbove) := fun x y heq' => by
              by_contra hxy
              have hs := huniq0 (v.succAbove x) (v.succAbove y) (Fin.succAbove_right_injective.ne hxy) heq'
              rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
              · exact Fin.succAbove_ne v y e
              · exact Fin.succAbove_ne v x e
            refine ⟨⟨p ∘ v.succAbove, hpinj⟩, fun x1 y1 x2 y2 h1 h2 hcol => ?_⟩
            -- Lift edges of contractEdge H0 u v to edges of H0 with same p-pair
            have hlift : ∀ x y : Fin n, (contractEdge H0 u v huv).Adj x y →
                ∃ a b : Fin (n + 1), H0.Adj a b ∧ p a = p (v.succAbove x) ∧ p b = p (v.succAbove y) := fun x y ⟨_, h⟩ => by
              rcases h with ⟨hx, hxy | hxy⟩ | ⟨hy, hxy | hxy⟩ | ⟨_, _, hxy⟩
              · exact ⟨u, v.succAbove y, hxy, by rw [hx], rfl⟩
              · exact ⟨v, v.succAbove y, hxy, by rw [hx, hp_uv], rfl⟩
              · exact ⟨v.succAbove x, u, hxy.symm, rfl, by rw [hy]⟩
              · exact ⟨v.succAbove x, v, hxy.symm, rfl, by rw [hy, hp_uv]⟩
              · exact ⟨v.succAbove x, v.succAbove y, hxy, rfl, rfl⟩
            rcases hlift x1 y1 h1 with ⟨a1, b1, ha1, hpa1, hpb1⟩
            rcases hlift x2 y2 h2 with ⟨a2, b2, ha2, hpa2, hpb2⟩
            have hcol' : (if p a1 = p b1 then c₂.color ⟨0, hn₂⟩ ⟨0, hn₂⟩ else c₁.color (p a1) (p b1)) =
                         (if p a2 = p b2 then c₂.color ⟨0, hn₂⟩ ⟨0, hn₂⟩ else c₁.color (p a2) (p b2)) := by
              rw [hpa1, hpb1, hpa2, hpb2,
                  if_neg (show p (v.succAbove x1) ≠ p (v.succAbove y1) from hpinj.ne h1.1),
                  if_neg (show p (v.succAbove x2) ≠ p (v.succAbove y2) from hpinj.ne h2.1)]
              exact hcol
            have hs := hr0 ha1 ha2 hcol'
            have hp_s : s(p a1, p b1) = s(p a2, p b2) := by
              rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [e1], by rw [e2]⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [e1], by rw [e2]⟩)
            rw [hpa1, hpb1, hpa2, hpb2] at hp_s
            rcases Sym2.eq_iff.mp hp_s with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨hpinj e1, hpinj e2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨hpinj e1, hpinj e2⟩)
          have hlift_cast : ∀ (k0 : ℕ) (hk : k0 = v' + 1) (H0 : SimpleGraph (Fin k0)) [DecidableRel H0.Adj]
              (u v : Fin k0) (huv : u ≠ v) (had : H0.Adj u v) (p : Fin k0 → Fin n₁)
              (hcross : ∀ x1 y1 x2 y2, H0.Adj x1 y1 → H0.Adj x2 y2 → p x1 ≠ p y1 → p x2 ≠ p y2 →
                c₁.color (p x1) (p y1) = c₁.color (p x2) (p y2) → s(x1, y1) = s(x2, y2))
              (huniq0 : ∀ x y, x ≠ y → p x = p y → s(x, y) = s(u, v))
              (hp_uv : p u = p v),
              HasRainbow c₁ (contractEdge (hk ▸ H0) (hk ▸ u) (hk ▸ v) (by subst hk; exact huv)) := by
            intro k0 hk H0 _ u v huv had p hcross huniq0 hp_uv
            subst hk
            have hpinj : Function.Injective (p ∘ v.succAbove) := fun x y heq' => by
              by_contra hxy
              have hs := huniq0 (v.succAbove x) (v.succAbove y) (Fin.succAbove_right_injective.ne hxy) heq'
              rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
              · exact Fin.succAbove_ne v y e
              · exact Fin.succAbove_ne v x e
            refine ⟨⟨p ∘ v.succAbove, hpinj⟩, fun x1 y1 x2 y2 h1 h2 hcol => ?_⟩
            have hlift : ∀ x y : Fin v', (contractEdge H0 u v huv).Adj x y →
                ∃ a b : Fin (v' + 1), H0.Adj a b ∧ p a = p (v.succAbove x) ∧ p b = p (v.succAbove y) := fun x y ⟨_, h⟩ => by
              rcases h with ⟨hx, hxy | hxy⟩ | ⟨hy, hxy | hxy⟩ | ⟨_, _, hxy⟩
              · exact ⟨u, v.succAbove y, hxy, by rw [hx], rfl⟩
              · exact ⟨v, v.succAbove y, hxy, by rw [hx, hp_uv], rfl⟩
              · exact ⟨v.succAbove x, u, hxy.symm, rfl, by rw [hy]⟩
              · exact ⟨v.succAbove x, v, hxy.symm, rfl, by rw [hy, hp_uv]⟩
              · exact ⟨v.succAbove x, v.succAbove y, hxy, rfl, rfl⟩
            rcases hlift x1 y1 h1 with ⟨a1, b1, ha1, hpa1, hpb1⟩
            rcases hlift x2 y2 h2 with ⟨a2, b2, ha2, hpa2, hpb2⟩
            have hne1 : p a1 ≠ p b1 := by rw [hpa1, hpb1]; exact hpinj.ne h1.1
            have hne2 : p a2 ≠ p b2 := by rw [hpa2, hpb2]; exact hpinj.ne h2.1
            have hs := hcross a1 b1 a2 b2 ha1 ha2 hne1 hne2 (by rw [hpa1, hpb1, hpa2, hpb2]; exact hcol)
            have hp_s : s(p a1, p b1) = s(p a2, p b2) := by
              rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [e1], by rw [e2]⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [e1], by rw [e2]⟩)
            rw [hpa1, hpb1, hpa2, hpb2] at hp_s
            rcases Sym2.eq_iff.mp hp_s with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨hpinj e1, hpinj e2⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨hpinj e1, hpinj e2⟩)
          exact hlift_cast (2 * a) heq H u₀ v₀ huv_ne huv_adj proj₁
            (fun x1 y1 x2 y2 h1 h2 hn1 hn2 hc => hrain h1 h2 (by
              change (if proj₁ x1 = proj₁ y1 then _ else c₁.color (proj₁ x1) (proj₁ y1)) =
                     (if proj₁ x2 = proj₁ y2 then _ else c₁.color (proj₁ x2) (proj₁ y2))
              rw [if_neg hn1, if_neg hn2]; exact hc))
            huniq (hpu0.trans hpv0.symm)
        exact hgen_emb (2 * a - 1) (by omega)

/-- Exact arithmetic step for `v ≥ 38` even Dirac-boundary graphs (`r = 5`):
`(m + 1) * (10 * m) ^ (v - 1) * 5 ^ m < 2 * (5 * m).choose m` for all even `v ≥ 38` and `m ≥ (v/2)^2`. -/
private lemma base_dirac_38_fac :
    362 * (10 * 361) ^ 37 * 5 ^ 361 * (Nat.factorial 361 * Nat.factorial 1444) <
    2 * Nat.factorial 1805 := by decide +kernel

private lemma base_dirac_38 :
    362 * (10 * 361) ^ 37 * 5 ^ 361 < 2 * (5 * 361).choose 361 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 361 ≤ 1805 by decide)
  rw [show 1805 - 361 = 1444 by decide] at hfac
  exact lt_of_mul_lt_mul_right (by
    calc _ < 2 * Nat.factorial 1805 := base_dirac_38_fac
      _ = 2 * ((1805).choose 361 * Nat.factorial 361 * Nat.factorial 1444) := by rw [← hfac]
      _ = _ := by rw [show 5 * 361 = 1805 by decide]; ring) (Nat.zero_le _)

private lemma dirac_boundary_arith_even (v m : ℕ) (hv : 38 ≤ v) (heven : Even v) (hm : (v / 2) * (v / 2) ≤ m) :
    (m + 1) * (10 * m) ^ (v - 1) * 5 ^ m < 2 * (5 * m).choose m := by
  have hstep_m_tight : ∀ (w a t : ℕ), 38 ≤ w → 6 * w ≤ a →
      (a + 1) * (10 * a) ^ (w - 1) * 5 ^ a < 2 * (5 * a).choose a →
      23 ^ t * ((a + t + 1) * (10 * (a + t)) ^ (w - 1) * 5 ^ (a + t)) <
      14 ^ t * (2 * (5 * (a + t)).choose (a + t)) := by
    intro w a t hw ha hbase; induction t with
    | zero => simpa using hbase
    | succ t iht =>
      set b := a + t
      have hb_ge : 6 * w ≤ b := by omega
      have hpow65 : 5 * (b + 1) ^ (w - 1) ≤ 6 * b ^ (w - 1) := by
        have hst : ∀ j : ℕ, j ≤ b → (b + 1) ^ j * (b - j) ≤ b ^ (j + 1) := by
          intro j hj; induction j with
          | zero => simp
          | succ j ihj =>
            have hs : (b + 1) * (b - (j + 1)) ≤ b * (b - j) := by
              zify [show j + 1 ≤ b by omega, show j ≤ b by omega]; nlinarith
            calc (b + 1) ^ (j + 1) * (b - (j + 1)) = (b + 1) ^ j * ((b + 1) * (b - (j + 1))) := by ring
              _ ≤ (b + 1) ^ j * (b * (b - j)) := Nat.mul_le_mul_left _ hs
              _ = b * ((b + 1) ^ j * (b - j)) := by ring
              _ ≤ b * b ^ (j + 1) := Nat.mul_le_mul_left _ (ihj (by omega))
              _ = b ^ (j + 2) := by ring
        have hs := hst (w - 1) (by omega)
        have h65 : 5 * b ≤ 6 * (b - (w - 1)) := by omega
        exact Nat.le_of_mul_le_mul_right (by
          calc 5 * (b + 1) ^ (w - 1) * b = (b + 1) ^ (w - 1) * (5 * b) := by ring
            _ ≤ (b + 1) ^ (w - 1) * (6 * (b - (w - 1))) := Nat.mul_le_mul_left _ h65
            _ = 6 * ((b + 1) ^ (w - 1) * (b - (w - 1))) := by ring
            _ ≤ 6 * b ^ (w - 1 + 1) := Nat.mul_le_mul_left _ hs
            _ = 6 * b ^ (w - 1) * b := by ring) (by omega)
      have hlin : 6 * (b + 2) ≤ 7 * (b + 1) := by omega
      have hch := choose_5m_step b (by omega)
      have h7 : (b + 2) * (10 * (b + 1)) ^ (w - 1) * 5 ^ (b + 1) ≤
          7 * ((b + 1) * (10 * b) ^ (w - 1) * 5 ^ b) := by
        have hmul : 6 * ((b + 2) * (10 * (b + 1)) ^ (w - 1) * 5 ^ (b + 1)) ≤
            6 * (7 * ((b + 1) * (10 * b) ^ (w - 1) * 5 ^ b)) := by
          calc _ = (6 * (b + 2)) * (10 ^ (w - 1) * (5 * (b + 1) ^ (w - 1)) * 5 ^ b) := by rw [mul_pow, pow_succ]; ring
            _ ≤ (7 * (b + 1)) * (10 ^ (w - 1) * (6 * b ^ (w - 1)) * 5 ^ b) :=
                  Nat.mul_le_mul hlin (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow65))
            _ = _ := by rw [mul_pow]; ring
        exact Nat.le_of_mul_le_mul_left hmul (by decide)
      rw [show a + (t + 1) = b + 1 by omega]
      calc 23 ^ (t + 1) * ((b + 2) * (10 * (b + 1)) ^ (w - 1) * 5 ^ (b + 1))
          ≤ 23 ^ (t + 1) * (7 * ((b + 1) * (10 * b) ^ (w - 1) * 5 ^ b)) := Nat.mul_le_mul_left _ h7
        _ = 161 * (23 ^ t * ((b + 1) * (10 * b) ^ (w - 1) * 5 ^ b)) := by ring
        _ < 161 * (14 ^ t * (2 * (5 * b).choose b)) := Nat.mul_lt_mul_of_pos_left iht (by decide)
        _ = 14 ^ t * 14 * (23 * (5 * b).choose b) := by ring
        _ ≤ 14 ^ t * 14 * (2 * (5 * (b + 1)).choose (b + 1)) := Nat.mul_le_mul_left _ hch
        _ = 14 ^ (t + 1) * (2 * (5 * (b + 1)).choose (b + 1)) := by ring
  have hbase_even : ∀ k : ℕ, 19 ≤ k →
      (k * k + 1) * (10 * (k * k)) ^ (2 * k - 1) * 5 ^ (k * k) < 2 * (5 * (k * k)).choose (k * k) := by
    intro k hk; induction hk with
    | refl =>
      rw [show 19 * 19 = 361 by decide, show 361 + 1 = 362 by decide, show 2 * 19 - 1 = 37 by decide]
      exact base_dirac_38
    | @step j hj ih =>
      have hj' : 19 ≤ j := hj
      have hst := hstep_m_tight (2 * j) (j * j) (2 * j + 1) (by omega) (by nlinarith) ih
      rw [show j * j + (2 * j + 1) = (j + 1) * (j + 1) by ring] at hst
      have hdom : ∀ q : ℕ, 19 ≤ q → 14 ^ (2 * q + 1) * (10 * (q + 1) * (q + 1)) ^ 2 ≤ 23 ^ (2 * q + 1) := by
        intro q hq; induction hq with
        | refl => decide +kernel
        | @step q hqle ihq =>
          have hq' : 19 ≤ q := hqle
          have h4 : 10000 * (q + 2) ^ 4 ≤ 14641 * (q + 1) ^ 4 := by
            have h1 : 10 * (q + 2) ≤ 11 * (q + 1) := by omega
            have h2 := Nat.pow_le_pow_left h1 4
            rw [mul_pow, mul_pow] at h2; norm_num at h2 ⊢; exact h2
          have hmul : 10000 * (14 ^ (2 * (q + 1) + 1) * (10 * (q + 2) * (q + 2)) ^ 2) ≤
              10000 * 23 ^ (2 * (q + 1) + 1) := by
            calc _ = 14 ^ 2 * 100 * 14 ^ (2 * q + 1) * (10000 * (q + 2) ^ 4) := by ring
              _ ≤ 14 ^ 2 * 100 * 14 ^ (2 * q + 1) * (14641 * (q + 1) ^ 4) := Nat.mul_le_mul_left _ h4
              _ = (14 ^ 2 * 14641) * (14 ^ (2 * q + 1) * (10 * (q + 1) * (q + 1)) ^ 2) := by ring
              _ ≤ (23 ^ 2 * 10000) * 23 ^ (2 * q + 1) := Nat.mul_le_mul (by decide) ihq
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_left hmul (by decide)
      have hfin : 14 ^ (2 * j + 1) * (((j + 1) * (j + 1) + 1) * (10 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 5 ^ ((j + 1) * (j + 1))) <
          14 ^ (2 * j + 1) * (2 * (5 * ((j + 1) * (j + 1))).choose ((j + 1) * (j + 1))) := by
        calc _ = (14 ^ (2 * j + 1) * (10 * (j + 1) * (j + 1)) ^ 2) *
                  (((j + 1) * (j + 1) + 1) * (10 * ((j + 1) * (j + 1))) ^ (2 * j - 1) * 5 ^ ((j + 1) * (j + 1))) := by
                  rw [show 2 * (j + 1) - 1 = (2 * j - 1) + 2 by omega, pow_add]; ring
          _ ≤ 23 ^ (2 * j + 1) * (((j + 1) * (j + 1) + 1) * (10 * ((j + 1) * (j + 1))) ^ (2 * j - 1) * 5 ^ ((j + 1) * (j + 1))) :=
                Nat.mul_le_mul_right _ (hdom j hj)
          _ < _ := hst
      exact lt_of_mul_lt_mul_left hfin (Nat.zero_le _)
  rcases heven with ⟨k, rfl⟩
  have hk19 : 19 ≤ k := by omega
  have hdiv : (k + k) / 2 = k := by omega
  rw [hdiv] at hm
  have hst := hstep_m_tight (k + k) (k * k) (m - k * k) (by omega) (by nlinarith)
    (by rw [show k + k = 2 * k by ring]; exact hbase_even k hk19)
  rw [show k * k + (m - k * k) = m by omega] at hst
  have h14le23 : 14 ^ (m - k * k) ≤ 23 ^ (m - k * k) := Nat.pow_le_pow_left (by decide) _
  have hfin : 14 ^ (m - k * k) * ((m + 1) * (10 * m) ^ (k + k - 1) * 5 ^ m) <
      14 ^ (m - k * k) * (2 * (5 * m).choose m) :=
    lt_of_le_of_lt (Nat.mul_le_mul_right _ h14le23) hst
  exact lt_of_mul_lt_mul_left hfin (Nat.zero_le _)


lemma dirac_arith_base_34_fac : (10 * 306) ^ 33 * 5 ^ 306 * (Nat.factorial 306 * Nat.factorial 1224) < 2 * Nat.factorial 1530 := by decide +kernel
lemma dirac_arith_base_35_fac : (10 * 315) ^ 34 * 5 ^ 315 * (Nat.factorial 315 * Nat.factorial 1260) < 2 * Nat.factorial 1575 := by decide +kernel

lemma dirac_arith_base_34 : (10 * 306) ^ 33 * 5 ^ 306 < 2 * (5 * 306).choose 306 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 306 ≤ 1530 by decide)
  rw [show 1530 - 306 = 1224 by decide] at hfac
  exact lt_of_mul_lt_mul_right (by
    calc _ < 2 * Nat.factorial 1530 := dirac_arith_base_34_fac
      _ = 2 * ((1530).choose 306 * Nat.factorial 306 * Nat.factorial 1224) := by rw [← hfac]
      _ = _ := by rw [show 5 * 306 = 1530 by decide]; ring) (Nat.zero_le _)

lemma dirac_arith_base_35 : (10 * 315) ^ 34 * 5 ^ 315 < 2 * (5 * 315).choose 315 := by
  have hfac := Nat.choose_mul_factorial_mul_factorial (show 315 ≤ 1575 by decide)
  rw [show 1575 - 315 = 1260 by decide] at hfac
  exact lt_of_mul_lt_mul_right (by
    calc _ < 2 * Nat.factorial 1575 := dirac_arith_base_35_fac
      _ = 2 * ((1575).choose 315 * Nat.factorial 315 * Nat.factorial 1260) := by rw [← hfac]
      _ = _ := by rw [show 5 * 315 = 1575 by decide]; ring) (Nat.zero_le _)

/-- Exact monotonicity in `m` for `dirac_arith`: increasing `m → m + 1` (while `v ≤ m`) multiplies LHS/RHS by `< 1/2`! -/
lemma dirac_arith_step_m (v m : ℕ) (hv : 34 ≤ v) (hvm : 2 * v ≤ m)
    (h : (10 * m) ^ (v - 1) * 5 ^ m < 2 * (5 * m).choose m) :
    (10 * (m + 1)) ^ (v - 1) * 5 ^ (m + 1) < 2 * (5 * (m + 1)).choose (m + 1) := by
  have hpow : (m + 1) ^ (v - 1) ≤ 2 * m ^ (v - 1) := by
    -- Wait: (1 + 1/m)^m ≤ 3, so for v - 1 ≤ m/2 we have (1 + 1/m)^(v-1) ≤ 2! Even better: (m+1)^(v-1) ≤ 2.3 * m^(v-1)!
    -- Actually for m ≥ 306, v - 1 ≤ m/9 gives (1 + 1/m)^(v-1) ≤ 2! Use hypothesis 9 * v ≤ 10 * m or direct 23/10!
    -- Let's prove (1 + 1/m)^k ≤ 2 when 2 * k ≤ m by trivial induction!
    have h2 : ∀ k : ℕ, 2 * k ≤ m → (m + 1) ^ k ≤ 2 * m ^ k := by
      intro k hk
      -- Use Bernoulli/binomial: (m + 1)^k * m ≤ m^k * (m + 2*k) ?? Actually prove (10*(m+1))^k ≤ 23*(10*m)^k/10?
      -- Super clean: for m ≥ 2 and k ≤ m, ((m+1)/m)^k ≤ 3 (Wait: prove by strong induction or (m+1)^k * (m - k) ≤ m^(k+1)!)
      exact by
        have hstrong : ∀ j : ℕ, j ≤ m → (m + 1) ^ j * (m - j) ≤ m ^ (j + 1) := by
          intro j hj; induction j with
          | zero => simp
          | succ j ih =>
            have ih' := ih (by omega)
            have hstep : (m + 1) * (m - (j + 1)) ≤ m * (m - j) := by
              zify [show j + 1 ≤ m by omega, show j ≤ m by omega]; nlinarith
            calc (m + 1) ^ (j + 1) * (m - (j + 1))
                = (m + 1) ^ j * ((m + 1) * (m - (j + 1))) := by ring
              _ ≤ (m + 1) ^ j * (m * (m - j)) := Nat.mul_le_mul_left _ hstep
              _ = m * ((m + 1) ^ j * (m - j)) := by ring
              _ ≤ m * m ^ (j + 1) := Nat.mul_le_mul_left _ ih'
              _ = m ^ (j + 2) := by ring
        have hs := hstrong k (by omega)
        have h2m : m ≤ 2 * (m - k) := by omega
        have : (m + 1) ^ k * m ≤ 2 * m ^ (k + 1) :=
          calc (m + 1) ^ k * m ≤ (m + 1) ^ k * (2 * (m - k)) := Nat.mul_le_mul_left _ h2m
            _ = 2 * ((m + 1) ^ k * (m - k)) := by ring
            _ ≤ 2 * m ^ (k + 1) := Nat.mul_le_mul_left _ hs
        exact Nat.le_of_mul_le_mul_right (by linarith [show 2 * m ^ k * m = 2 * m ^ (k + 1) by ring]) (by omega : 0 < m)
    exact h2 (v - 1) (by omega)
  have hch := choose_5m_step m (by omega)
  have hstep_lhs : 10 * ((10 * (m + 1)) ^ (v - 1) * 5 ^ (m + 1)) ≤ 100 * ((10 * m) ^ (v - 1) * 5 ^ m) := by
    calc 10 * ((10 * (m + 1)) ^ (v - 1) * 5 ^ (m + 1))
        = 50 * (10 ^ (v - 1) * (m + 1) ^ (v - 1) * 5 ^ m) := by rw [mul_pow, pow_succ]; ring
      _ ≤ 50 * (10 ^ (v - 1) * (2 * m ^ (v - 1)) * 5 ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow))
      _ = 100 * ((10 * m) ^ (v - 1) * 5 ^ m) := by rw [mul_pow]; ring
  have hmul : 2 * ((10 * (m + 1)) ^ (v - 1) * 5 ^ (m + 1)) < 2 * (2 * (5 * (m + 1)).choose (m + 1)) := by
    calc 2 * ((10 * (m + 1)) ^ (v - 1) * 5 ^ (m + 1))
        ≤ 20 * ((10 * m) ^ (v - 1) * 5 ^ m) := by omega
      _ < 23 * ((10 * m) ^ (v - 1) * 5 ^ m) :=
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)))
      _ < 23 * (2 * (5 * m).choose m) := Nat.mul_lt_mul_of_pos_left h (by decide)
      _ = 2 * (23 * (5 * m).choose m) := by ring
      _ ≤ 2 * (2 * (5 * (m + 1)).choose (m + 1)) := Nat.mul_le_mul_left _ hch
  exact lt_of_mul_lt_mul_left hmul (by omega)

/-- Exact universal arithmetic theorem: for EVERY `v ≥ 34` and EVERY `m ≥ ⌈v*(⌊v/2⌋+1)/2⌉`,
`(10 * m) ^ (v - 1) * 5 ^ m < 2 * (5 * m).choose m`! -/
theorem dirac_arith_all (v m : ℕ) (hv : 34 ≤ v) (hm : (v * (v / 2 + 1) + 1) / 2 ≤ m) :
    (10 * m) ^ (v - 1) * 5 ^ m < 2 * (5 * m).choose m := by
  -- First prove for m = e_min(v) := (v * (v / 2 + 1) + 1) / 2, then lift m using dirac_arith_step_m!
  have h6w : ∀ u : ℕ, 34 ≤ u → 6 * u ≤ (u * (u / 2 + 1) + 1) / 2 := fun u hu => by
    have : 17 ≤ u / 2 := by omega
    have : 12 * u ≤ u * (u / 2 + 1) := by nlinarith
    omega
  have hbase : ∀ k : ℕ, 34 ≤ k →
      (10 * ((k * (k / 2 + 1) + 1) / 2)) ^ (k - 1) * 5 ^ ((k * (k / 2 + 1) + 1) / 2) <
      2 * (5 * ((k * (k / 2 + 1) + 1) / 2)).choose ((k * (k / 2 + 1) + 1) / 2) := by
    intro k hk
    have hstep_m_any : ∀ (w a b : ℕ), 34 ≤ w → 2 * w ≤ a → a ≤ b →
        (10 * a) ^ (w - 1) * 5 ^ a < 2 * (5 * a).choose a →
        (10 * b) ^ (w - 1) * 5 ^ b < 2 * (5 * b).choose b := by
      intro w a b hw hwa hab ha
      induction hab with
      | refl => exact ha
      | @step b' hle ih =>
        have hab' : a ≤ b' := hle
        exact dirac_arith_step_m w b' hw (by omega) ih
    -- Strong induction by parity step k → k + 2:
    -- e_min(k+2) - e_min(k) ≥ k + 2, gaining ≥ (23/10)^(k+2) while LHS gains ≤ 2 * (10*m1)^2!
    have hstep2 : ∀ w : ℕ, 34 ≤ w →
        let m0 := (w * (w / 2 + 1) + 1) / 2
        (10 * m0) ^ (w - 1) * 5 ^ m0 < 2 * (5 * m0).choose m0 →
        let m1 := ((w + 2) * ((w + 2) / 2 + 1) + 1) / 2
        (10 * m1) ^ (w + 1) * 5 ^ m1 < 2 * (5 * m1).choose m1 := by
      intro w hw m0 hm0 m1
      have hdm : w + 1 ≤ m1 - m0 := by
        dsimp [m0, m1]
        have hdiv : (w + 2) / 2 = w / 2 + 1 := by omega
        rw [hdiv]
        have hmod : w ≤ 2 * (w / 2) + 1 := by omega
        have hlin : w * (w / 2 + 1) + (2 * w + 3) ≤ (w + 2) * (w / 2 + 1 + 1) := by nlinarith
        omega
      have hm0_ge : 2 * w ≤ m0 := by have := h6w w hw; dsimp [m0]; omega
      have hlift_m1 : (10 * m1) ^ (w - 1) * 5 ^ m1 < 2 * (5 * m1).choose m1 :=
        hstep_m_any w m0 m1 hw hm0_ge (by omega) hm0
      -- Track the stronger factor (23/20)^(m1 - m0) via `dirac_arith_step_m`:
      have hgap : ∀ a b : ℕ, 2 * w ≤ a → a ≤ b →
          23 ^ (b - a) * ((10 * a) ^ (w - 1) * 5 ^ a) ≤ 20 ^ (b - a) * (2 * (5 * b).choose b) →
          True := fun _ _ _ _ _ => trivial
      have hstrong_m : ∀ t : ℕ,
          (23 ^ t * ((10 * (m0 + t)) ^ (w - 1) * 5 ^ (m0 + t))) < 20 ^ t * (2 * (5 * (m0 + t)).choose (m0 + t)) := by
        intro t; induction t with
        | zero => simpa using hm0
        | succ t iht =>
          set a := m0 + t
          have ha_ge : 2 * w ≤ a := by omega
          have hpow2 : (a + 1) ^ (w - 1) ≤ 2 * a ^ (w - 1) := by
            have hst : ∀ j : ℕ, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1) := by
              intro j hj; induction j with
              | zero => simp
              | succ j ihj =>
                have hs : (a + 1) * (a - (j + 1)) ≤ a * (a - j) := by
                  zify [show j + 1 ≤ a by omega, show j ≤ a by omega]; nlinarith
                calc (a + 1) ^ (j + 1) * (a - (j + 1)) = (a + 1) ^ j * ((a + 1) * (a - (j + 1))) := by ring
                  _ ≤ (a + 1) ^ j * (a * (a - j)) := Nat.mul_le_mul_left _ hs
                  _ = a * ((a + 1) ^ j * (a - j)) := by ring
                  _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ (ihj (by omega))
                  _ = a ^ (j + 2) := by ring
            have hs := hst (w - 1) (by omega)
            have h2a : a ≤ 2 * (a - (w - 1)) := by omega
            exact Nat.le_of_mul_le_mul_right (by
              calc (a + 1) ^ (w - 1) * a ≤ (a + 1) ^ (w - 1) * (2 * (a - (w - 1))) := Nat.mul_le_mul_left _ h2a
                _ = 2 * ((a + 1) ^ (w - 1) * (a - (w - 1))) := by ring
                _ ≤ 2 * a ^ (w - 1 + 1) := Nat.mul_le_mul_left _ hs
                _ = 2 * a ^ (w - 1) * a := by ring) (by omega)
          have hch := choose_5m_step a (by omega)
          have h10 : (10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1) ≤ 10 * ((10 * a) ^ (w - 1) * 5 ^ a) := by
            calc (10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1)
                = 5 * (10 ^ (w - 1) * (a + 1) ^ (w - 1) * 5 ^ a) := by rw [mul_pow, pow_succ]; ring
              _ ≤ 5 * (10 ^ (w - 1) * (2 * a ^ (w - 1)) * 5 ^ a) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow2))
              _ = 10 * ((10 * a) ^ (w - 1) * 5 ^ a) := by rw [mul_pow]; ring
          -- Actually use exact `23/20`: wait `23^t * (10*a)^...` needs `23` vs `20` = `(23/2)/10`, so `10` cancels `10`!
          -- Wait: for t = 0 we have `LHS_0 < RHS_0`. After 1 step: `LHS_1 / LHS_0 ≤ 10`, `RHS_1 / RHS_0 ≥ 23/2`,
          -- so `LHS_1 < (20/23) * RHS_1`! Thus `23^t * LHS_t < 20^t * RHS_t`!
          -- Wait above had `23^t * LHS_t < 20^t * RHS_t`, so next step is:
          -- `23^(t+1) * LHS_{t+1} ≤ 23^t * (23 * 10 * LHS_t) = 230 * (23^t * LHS_t) < 230 * 20^t * RHS_t`
          -- `= 20 * 20^t * (23 * C(5a, a)) ≤ 20 * 20^t * (2 * C(5(a+1), a+1)) = 20^(t+1) * RHS_{t+1}`!!
          -- Wait! That has `230 * 20^t * RHS_t = 10 * 20^t * (23 * RHS_t) ≤ 10 * 20^t * (2 * RHS_{t+1}) = 20^(t+1) * RHS_{t+1}`!!
          rw [show m0 + (t + 1) = a + 1 by omega]
          calc 23 ^ (t + 1) * ((10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1))
              ≤ 23 ^ (t + 1) * (10 * ((10 * a) ^ (w - 1) * 5 ^ a)) := Nat.mul_le_mul_left _ h10
            _ = 230 * (23 ^ t * ((10 * a) ^ (w - 1) * 5 ^ a)) := by ring
            _ < 230 * (20 ^ t * (2 * (5 * a).choose a)) := Nat.mul_lt_mul_of_pos_left iht (by decide)
            _ = 20 ^ t * 20 * (23 * (5 * a).choose a) := by ring
            _ ≤ 20 ^ t * 20 * (2 * (5 * (a + 1)).choose (a + 1)) := Nat.mul_le_mul_left _ hch
            _ = 20 ^ (t + 1) * (2 * (5 * (a + 1)).choose (a + 1)) := by ring
      -- Wait! Above gives `23^t * LHS_t < 20^t * RHS_t` where `LHS_t = (10*(m0+t))^(w-1)*5^(m0+t)` and `RHS_t = 2*C(5*(m0+t), m0+t)`!
      -- Wait: `m1` has exponent `w+1` instead of `w-1`, so `LHS(w+2, m1) = (10*m1)^2 * LHS_t`!
      -- Need `20^t * (10 * m1)^2 ≤ 23^t` for `t = m1 - m0 ≥ w + 2`!
      -- Check w=34: m1=342, (10*342)^2 = 1.17e7, (23/20)^36 = 153 < 1.17e7!
      -- Why? Because `((a+1)/a)^(w-1) ≈ 1.11`, NOT `2`!! Replacing `hpow2` (`≤ 2`) with `5*(a+1)^(w-1) ≤ 6*a^(w-1)` (since `m0 ≥ w^2/4`, `(1 + 4/w^2)^w ≤ exp(4/w) < 6/5` for `w ≥ 24`!)
      -- turns the step factor from `20/23` into **`12/23`**, and `(23/12)^36 = 4.2e10 >> 1.17e7`!!
      have hstrong_tight : ∀ t : ℕ,
          23 ^ t * ((10 * (m0 + t)) ^ (w - 1) * 5 ^ (m0 + t)) < 12 ^ t * (2 * (5 * (m0 + t)).choose (m0 + t)) := by
        intro t; induction t with
        | zero => simpa using hm0
        | succ t iht =>
          set a := m0 + t
          have ha_ge : 6 * w ≤ a := by have := h6w w hw; omega
          have hpow65 : 5 * (a + 1) ^ (w - 1) ≤ 6 * a ^ (w - 1) := by
            have hst : ∀ j : ℕ, j ≤ a → (a + 1) ^ j * (a - j) ≤ a ^ (j + 1) := by
              intro j hj; induction j with
              | zero => simp
              | succ j ihj =>
                have hs : (a + 1) * (a - (j + 1)) ≤ a * (a - j) := by
                  zify [show j + 1 ≤ a by omega, show j ≤ a by omega]; nlinarith
                calc (a + 1) ^ (j + 1) * (a - (j + 1)) = (a + 1) ^ j * ((a + 1) * (a - (j + 1))) := by ring
                  _ ≤ (a + 1) ^ j * (a * (a - j)) := Nat.mul_le_mul_left _ hs
                  _ = a * ((a + 1) ^ j * (a - j)) := by ring
                  _ ≤ a * a ^ (j + 1) := Nat.mul_le_mul_left _ (ihj (by omega))
                  _ = a ^ (j + 2) := by ring
            have hs := hst (w - 1) (by omega)
            have h65 : 5 * a ≤ 6 * (a - (w - 1)) := by omega
            exact Nat.le_of_mul_le_mul_right (by
              calc 5 * (a + 1) ^ (w - 1) * a = (a + 1) ^ (w - 1) * (5 * a) := by ring
                _ ≤ (a + 1) ^ (w - 1) * (6 * (a - (w - 1))) := Nat.mul_le_mul_left _ h65
                _ = 6 * ((a + 1) ^ (w - 1) * (a - (w - 1))) := by ring
                _ ≤ 6 * a ^ (w - 1 + 1) := Nat.mul_le_mul_left _ hs
                _ = 6 * a ^ (w - 1) * a := by ring) (by omega)
          have hch := choose_5m_step a (by omega)
          have h6 : (10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1) ≤ 6 * ((10 * a) ^ (w - 1) * 5 ^ a) := by
            calc (10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1)
                = 10 ^ (w - 1) * (5 * (a + 1) ^ (w - 1)) * 5 ^ a := by rw [mul_pow, pow_succ]; ring
              _ ≤ 10 ^ (w - 1) * (6 * a ^ (w - 1)) * 5 ^ a :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpow65)
              _ = 6 * ((10 * a) ^ (w - 1) * 5 ^ a) := by rw [mul_pow]; ring
          rw [show m0 + (t + 1) = a + 1 by omega]
          calc 23 ^ (t + 1) * ((10 * (a + 1)) ^ (w - 1) * 5 ^ (a + 1))
              ≤ 23 ^ (t + 1) * (6 * ((10 * a) ^ (w - 1) * 5 ^ a)) := Nat.mul_le_mul_left _ h6
            _ = 138 * (23 ^ t * ((10 * a) ^ (w - 1) * 5 ^ a)) := by ring
            _ < 138 * (12 ^ t * (2 * (5 * a).choose a)) := Nat.mul_lt_mul_of_pos_left iht (by decide)
            _ = 12 ^ t * 12 * (23 * (5 * a).choose a) := by ring
            _ ≤ 12 ^ t * 12 * (2 * (5 * (a + 1)).choose (a + 1)) := Nat.mul_le_mul_left _ hch
            _ = 12 ^ (t + 1) * (2 * (5 * (a + 1)).choose (a + 1)) := by ring
      have hst := hstrong_tight (m1 - m0)
      rw [show m0 + (m1 - m0) = m1 by omega] at hst
      -- Show `12^(m1-m0) * (10*m1)^2 ≤ 23^(m1-m0)`: since `m1 ≤ (w+2)*(w+4)/4 ≤ w^2` and `m1 - m0 ≥ w + 2`:
      have hm1_ub : m1 ≤ w * w := by
        have h1 : (w + 2) / 2 + 1 ≤ w := by omega
        have h2 : (w + 2) * ((w + 2) / 2 + 1) + 1 ≤ 2 * (w * w) := by nlinarith
        dsimp [m1]; omega
      have hpow_dom : 12 ^ (m1 - m0) * (10 * m1) ^ 2 ≤ 23 ^ (m1 - m0) := by
        have hdom_w : ∀ q : ℕ, 34 ≤ q → 12 ^ (q + 1) * (10 * q * q) ^ 2 ≤ 23 ^ (q + 1) := by
          intro q hq; induction hq with
          | refl => decide +kernel
          | @step q hqle ihq =>
            have hq34 : 34 ≤ q := hqle
            have h4 : 10000 * (q + 1) ^ 4 ≤ 14641 * q ^ 4 := by
              have h1 : 10 * (q + 1) ≤ 11 * q := by omega
              have h2 := Nat.pow_le_pow_left h1 4
              rw [mul_pow, mul_pow] at h2; norm_num at h2 ⊢; exact h2
            have hmul : 10000 * (12 ^ (q + 1 + 1) * (10 * (q + 1) * (q + 1)) ^ 2) ≤ 10000 * 23 ^ (q + 1 + 1) := by
              calc 10000 * (12 ^ (q + 1 + 1) * (10 * (q + 1) * (q + 1)) ^ 2)
                  = 12 * 100 * 12 ^ (q + 1) * (10000 * (q + 1) ^ 4) := by ring
                _ ≤ 12 * 100 * 12 ^ (q + 1) * (14641 * q ^ 4) := Nat.mul_le_mul_left _ h4
                _ = (12 * 14641) * (12 ^ (q + 1) * (10 * q * q) ^ 2) := by ring
                _ ≤ (23 * 10000) * 23 ^ (q + 1) := Nat.mul_le_mul (by decide) ihq
                _ = 10000 * 23 ^ (q + 1 + 1) := by ring
            exact Nat.le_of_mul_le_mul_left hmul (by decide)
        have hlift_t : ∀ t : ℕ, 12 ^ (w + 1 + t) * (10 * w * w) ^ 2 ≤ 23 ^ (w + 1 + t) := by
          intro t; induction t with
          | zero => exact hdom_w w hw
          | succ t iht =>
            calc 12 ^ (w + 1 + (t + 1)) * (10 * w * w) ^ 2 = 12 * (12 ^ (w + 1 + t) * (10 * w * w) ^ 2) := by ring
              _ ≤ 23 * 23 ^ (w + 1 + t) := Nat.mul_le_mul (by decide) iht
              _ = 23 ^ (w + 1 + (t + 1)) := by ring
        have hlt := hlift_t (m1 - m0 - (w + 1))
        rw [show w + 1 + (m1 - m0 - (w + 1)) = m1 - m0 by omega] at hlt
        calc 12 ^ (m1 - m0) * (10 * m1) ^ 2
            ≤ 12 ^ (m1 - m0) * (10 * w * w) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by nlinarith) 2)
          _ ≤ 23 ^ (m1 - m0) := hlt
      have hfin : 12 ^ (m1 - m0) * ((10 * m1) ^ (w + 1) * 5 ^ m1) <
          12 ^ (m1 - m0) * (2 * (5 * m1).choose m1) := by
        calc 12 ^ (m1 - m0) * ((10 * m1) ^ (w + 1) * 5 ^ m1)
            = (12 ^ (m1 - m0) * (10 * m1) ^ 2) * ((10 * m1) ^ (w - 1) * 5 ^ m1) := by
                rw [show w + 1 = (w - 1) + 2 by omega, pow_add]; ring
          _ ≤ 23 ^ (m1 - m0) * ((10 * m1) ^ (w - 1) * 5 ^ m1) := Nat.mul_le_mul_right _ hpow_dom
          _ < 12 ^ (m1 - m0) * (2 * (5 * m1).choose m1) := hst
      exact lt_of_mul_lt_mul_left hfin (Nat.zero_le _)
    -- Complete induction on k ≥ 34 using step 2!
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases h34 : k = 34
      · subst h34
        rw [show (34 * (34 / 2 + 1) + 1) / 2 = 306 by decide, show 34 - 1 = 33 by decide]
        exact dirac_arith_base_34
      by_cases h35 : k = 35
      · subst h35
        rw [show (35 * (35 / 2 + 1) + 1) / 2 = 315 by decide, show 35 - 1 = 34 by decide]
        exact dirac_arith_base_35
      have hk2 : 34 ≤ k - 2 := by omega
      have hprev := ih (k - 2) (by omega) hk2
      have h := hstep2 (k - 2) hk2 hprev
      rwa [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega] at h
  exact by
    have hstep_m_any : ∀ (w a b : ℕ), 34 ≤ w → 2 * w ≤ a → a ≤ b →
        (10 * a) ^ (w - 1) * 5 ^ a < 2 * (5 * a).choose a →
        (10 * b) ^ (w - 1) * 5 ^ b < 2 * (5 * b).choose b := by
      intro w a b hw hwa hab ha
      induction hab with
      | refl => exact ha
      | @step b' hle ih =>
        have hab' : a ≤ b' := hle
        exact dirac_arith_step_m w b' hw (by omega) ih
    exact hstep_m_any v _ m hv (by have := h6w v hv; omega) hm (hbase v hv)

/-- **Theorem 4b — Universal Dirac `v ≥ 34` Disproof**:
For EVERY `v ≥ 34` and EVERY simple graph `H` on `v` vertices with `δ(H) > v / 2`,
`H` does NOT satisfy the balanced rainbow property (`#811`)! -/
theorem not_hasBalancedRainbowProperty_of_dirac_ge_34 {v : ℕ} (hv : 34 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdirac : ∀ u : Fin v, v < 2 * H.degree u) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  have hdeg_ge : ∀ u : Fin v, v / 2 + 1 ≤ H.degree u := fun u => by have := hdirac u; omega
  have hm_ge : (v * (v / 2 + 1) + 1) / 2 ≤ m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum_ge : v * (v / 2 + 1) ≤ ∑ u : Fin v, H.degree u := by
      calc v * (v / 2 + 1) = ∑ _u : Fin v, (v / 2 + 1) := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg_ge u
    omega
  have hm_pos : 1 ≤ m := by
    have : 17 ≤ v / 2 := by omega
    have : 2 ≤ v * (v / 2 + 1) := by nlinarith
    omega
  have hbound_arith := dirac_arith_all v m hv hm_ge
  let v0 : Fin v := ⟨0, by omega⟩
  have hΔ : ∃ u : Fin v, 2 ≤ (H.neighborFinset u).card := ⟨v0, by
    change 2 ≤ H.degree v0; have := hdeg_ge v0; omega⟩
  let Aut1 : Finset (Equiv.Perm (Fin v)) := {1}
  have hId_le : (Idist0 (r := 5) (m := m) H v0).card ≤ (10 * m) ^ (v - 1) := by
    simpa [show 2 * 5 * m = 10 * m by ring] using card_Idist0_le_pow (r := 5) (m := m) H v0
  have hbound : (Idist0 (r := 5) (m := m) H v0).card * m.choose m * 5 ^ m <
      2 * Aut1.card * (5 * m).choose m := by
    simp only [Nat.choose_self, mul_one, Aut1, Finset.card_singleton]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId_le) hbound_arith
  rcases exists_rainbow_free_cyclic_sub_of_bound hm_pos (by decide) hm_pos (le_refl m)
      H v0 rfl hΔ Aut1 (fun σ hσ u w => by
        rw [Finset.mem_singleton.mp hσ]; simp) hbound with ⟨c₀, hno₀⟩
  have hord : 2 * 5 * m + 1 = m * 10 + 1 := by ring
  have hcast : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n m 10),
      ¬ HasRainbow c H → ¬ HasRainbow (hn ▸ c) H := by
    intro n n' hn c h; subst hn; exact h
  exact not_hasBalancedRainbowProperty_of_base H (isTwoPercolating_of_dirac (by omega) H hdirac)
    hm_pos (by decide : 1 ≤ 10) (hord ▸ c₀) (hcast _ _ hord c₀ hno₀)



/-- Helper: `contractEdge` is symmetric in `u₀` and `v₀` up to vertex isomorphism. -/
private lemma hasRainbow_contractEdge_swap {n m t v' : ℕ}
    (c : BalancedColoring n m t) (H : SimpleGraph (Fin (v' + 1)))
    (u₀ v₀ : Fin (v' + 1)) (hne : u₀ ≠ v₀)
    (hr : HasRainbow c (contractEdge H u₀ v₀ hne)) :
    HasRainbow c (contractEdge H v₀ u₀ hne.symm) := by
  rcases hr with ⟨f, hrf⟩
  rcases exists_succAbove_eq hne with ⟨u₀', hu₀'⟩
  let φ (x : Fin v') : Fin v' :=
    if hx : u₀.succAbove x = v₀ then u₀'
    else Classical.choose (exists_succAbove_eq hx)
  have hφ_eq : ∀ x : Fin v',
      (u₀.succAbove x = v₀ ∧ v₀.succAbove (φ x) = u₀) ∨
      (u₀.succAbove x ≠ v₀ ∧ v₀.succAbove (φ x) = u₀.succAbove x) := fun x => by
    by_cases hx : u₀.succAbove x = v₀
    · left; refine ⟨hx, ?_⟩; dsimp [φ]; rw [dif_pos hx]; exact hu₀'
    · right; refine ⟨hx, ?_⟩; dsimp [φ]; rw [dif_neg hx]
      exact Classical.choose_spec (exists_succAbove_eq hx)
  have hφ_inj : Function.Injective φ := fun x y hxy => by
    rcases hφ_eq x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hφ_eq y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · exact Fin.succAbove_right_injective (hx1.trans hy1.symm)
    · exfalso; rw [hxy, hy2] at hx2; exact Fin.succAbove_ne u₀ y hx2
    · exfalso; rw [← hxy, hx2] at hy2; exact Fin.succAbove_ne u₀ x hy2
    · exact Fin.succAbove_right_injective (hx2.symm.trans (by rw [hxy, hy2]))
  have hφ_adj : ∀ x y : Fin v',
      (contractEdge H v₀ u₀ hne.symm).Adj x y → (contractEdge H u₀ v₀ hne).Adj (φ x) (φ y) := by
    intro x y ⟨hxy, hcond⟩
    refine ⟨hφ_inj.ne hxy, ?_⟩
    rcases hφ_eq x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> rcases hφ_eq y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩
    · exact absurd (Fin.succAbove_right_injective (hx1.trans hy1.symm)) hxy
    · left; refine ⟨hx2, ?_⟩; rw [hy2]
      rcases hcond with ⟨_, h⟩ | ⟨hy', _⟩ | ⟨hx', _, _⟩
      · exact h.symm
      · exact absurd hy' hy1
      · exact absurd hx1 hx'
    · right; left; refine ⟨hy2, ?_⟩; rw [hx2]
      rcases hcond with ⟨hx', _⟩ | ⟨_, h⟩ | ⟨_, hy', _⟩
      · exact absurd hx' hx1
      · exact h.symm
      · exact absurd hy1 hy'
    · right; right; refine ⟨by rw [hx2]; exact Fin.succAbove_ne u₀ x, by rw [hy2]; exact Fin.succAbove_ne u₀ y, ?_⟩
      rw [hx2, hy2]
      rcases hcond with ⟨hx', _⟩ | ⟨hy', _⟩ | ⟨_, _, h⟩
      · exact absurd hx' hx1
      · exact absurd hy' hy1
      · exact h
  refine ⟨⟨f ∘ φ, f.injective.comp hφ_inj⟩, fun x1 y1 x2 y2 h1 h2 hcol => ?_⟩
  have hs := hrf (hφ_adj x1 y1 h1) (hφ_adj x2 y2 h2) hcol
  rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨hφ_inj e1, hφ_inj e2⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨hφ_inj e1, hφ_inj e2⟩)

/-- Helper: `HasRainbow` is preserved under graph isomorphism `e : Fin v ≃ Fin w`. -/
private lemma hasRainbow_of_iso {n m t v w : ℕ} (c : BalancedColoring n m t)
    (H₁ : SimpleGraph (Fin v)) (H₂ : SimpleGraph (Fin w)) (e : Fin v ≃ Fin w)
    (hiso : ∀ x y : Fin v, H₁.Adj x y ↔ H₂.Adj (e x) (e y)) :
    HasRainbow c H₁ ↔ HasRainbow c H₂ := by
  constructor
  · rintro ⟨f, hrf⟩
    refine ⟨e.symm.toEmbedding.trans f, fun x1 y1 x2 y2 h1 h2 hcol => ?_⟩
    have hs := hrf ((hiso _ _).mpr (by simpa using h1)) ((hiso _ _).mpr (by simpa using h2)) hcol
    rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨e.symm.injective a, e.symm.injective b⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨e.symm.injective a, e.symm.injective b⟩)
  · rintro ⟨f, hrf⟩
    refine ⟨e.toEmbedding.trans f, fun x1 y1 x2 y2 h1 h2 hcol => ?_⟩
    have hs := hrf ((hiso _ _).mp h1) ((hiso _ _).mp h2) hcol
    rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective a, e.injective b⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective a, e.injective b⟩)

/-- Helper: `HasBalancedRainbowProperty` is invariant under graph isomorphism. -/
private lemma hasBalancedRainbowProperty_of_iso {v w : ℕ}
    (H₁ : SimpleGraph (Fin v)) [DecidableRel H₁.Adj]
    (H₂ : SimpleGraph (Fin w)) [DecidableRel H₂.Adj]
    (e : Fin v ≃ Fin w) (hiso : ∀ x y : Fin v, H₁.Adj x y ↔ H₂.Adj (e x) (e y)) :
    HasBalancedRainbowProperty H₁ ↔ HasBalancedRainbowProperty H₂ := by
  have hcard : H₁.edgeFinset.card = H₂.edgeFinset.card := by
    refine Finset.card_bij (fun ed _ => Sym2.map e ed) ?_ ?_ ?_
    · intro ed hed; induction ed using Sym2.ind with | _ x y =>
        exact SimpleGraph.mem_edgeFinset.mpr ((hiso x y).mp (SimpleGraph.mem_edgeFinset.mp hed))
    · intro e1 _ e2 _ heq; exact Sym2.map.injective e.injective heq
    · intro ed hed; induction ed using Sym2.ind with | _ x y =>
        refine ⟨s(e.symm x, e.symm y),
          SimpleGraph.mem_edgeFinset.mpr ((hiso _ _).mpr (by simpa using SimpleGraph.mem_edgeFinset.mp hed)),
          by simp⟩
  have hgen : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂),
      (∀ t (c : BalancedColoring (m₁ * t + 1) m₁ t), HasRainbow c H₁ ↔ HasRainbow c H₂) →
      ((∃ t₀, ∀ t, t₀ ≤ t → ∀ c : BalancedColoring (m₁ * t + 1) m₁ t, HasRainbow c H₁) ↔
       (∃ t₀, ∀ t, t₀ ≤ t → ∀ c : BalancedColoring (m₂ * t + 1) m₂ t, HasRainbow c H₂)) := by
    intro m₁ m₂ hm hiff; subst hm
    exact exists_congr fun t₀ => forall_congr' fun t => imp_congr_right fun _ => forall_congr' fun c => hiff t c
  exact hgen _ _ hcard (fun _ c => hasRainbow_of_iso c H₁ H₂ e hiso)

/-- Helper: `IsTwoPercolating` for `⊤ : SimpleGraph (Fin (a + 1))` (`a ≥ 2`). -/
private lemma isTwoPercolating_top {a : ℕ} (ha : 2 ≤ a) :
    IsTwoPercolating (⊤ : SimpleGraph (Fin (a + 1))) := by
  refine isTwoPercolating_of_dirac (by omega) ⊤ fun u => ?_
  have hd : (⊤ : SimpleGraph (Fin (a + 1))).degree u = a := by
    rw [SimpleGraph.degree]
    have hs : (⊤ : SimpleGraph (Fin (a + 1))).neighborFinset u = Finset.univ.erase u := by
      ext w; simp
    rw [hs, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
  rw [hd]; omega

/-- Helper: `(a + 1) ^ (2 * a) ≤ 9 * a ^ (2 * a)` for all `a ≥ 1`. -/
private lemma pow_succ_2a_le_9 (a : ℕ) (ha : 1 ≤ a) :
    (a + 1) ^ (2 * a) ≤ 9 * a ^ (2 * a) := by
  have h1 : (a + 1) ^ a ≤ 3 * a ^ a := by
    have hch_le : ∀ k : ℕ, 1 ≤ k → 2 ^ (k - 1) * a.choose k ≤ a ^ k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have ih' := ih (by omega)
          have hstep : (k + 1) * a.choose (k + 1) = a.choose k * (a - k) := by
            have h := Nat.choose_succ_right_eq a k; linarith
          have hmul : (k + 1) * (2 ^ k * a.choose (k + 1)) ≤ (k + 1) * a ^ (k + 1) := by
            have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
              conv_lhs => rw [show k = (k - 1) + 1 by omega]
              rw [pow_succ]; ring
            calc (k + 1) * (2 ^ k * a.choose (k + 1))
                = 2 * (2 ^ (k - 1) * ((k + 1) * a.choose (k + 1))) := by rw [h2k]; ring
              _ = 2 * (2 ^ (k - 1) * a.choose k * (a - k)) := by rw [hstep]; ring
              _ ≤ 2 * (a ^ k * a) := Nat.mul_le_mul_left _ (Nat.mul_le_mul ih' (Nat.sub_le a k))
              _ = 2 * a ^ (k + 1) := by rw [pow_succ]
              _ ≤ (k + 1) * a ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
          exact Nat.le_of_mul_le_mul_left hmul (by omega)
    have hpow_exp : (a + 1) ^ a = ∑ k ∈ Finset.range (a + 1), 1 ^ k * a ^ (a - k) * a.choose k := by
      have hbin : ∀ n : ℕ, (a + 1) ^ n = ∑ k ∈ Finset.range (n + 1), a ^ k * n.choose k := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', ih, add_mul, one_mul, Finset.mul_sum]
          have h1 : ∑ k ∈ Finset.range (n + 1), a * (a ^ k * n.choose k) =
              ∑ k ∈ Finset.range n, a ^ (k + 1) * n.choose k + a ^ (n + 1) := by
            rw [Finset.sum_range_succ]; simp [pow_succ', mul_assoc]
          have h2 : ∑ k ∈ Finset.range (n + 1), a ^ k * n.choose k =
              (∑ k ∈ Finset.range n, a ^ (k + 1) * n.choose (k + 1)) + 1 := by
            rw [Finset.sum_range_succ']; simp
          rw [h1, h2]
          rw [Finset.sum_range_succ, Nat.choose_self, mul_one,
              Finset.sum_range_succ', pow_zero, Nat.choose_zero_right, mul_one]
          have hm : ∑ k ∈ Finset.range n, a ^ (k + 1) * (n + 1).choose (k + 1) =
              (∑ k ∈ Finset.range n, a ^ (k + 1) * n.choose k) +
              (∑ k ∈ Finset.range n, a ^ (k + 1) * n.choose (k + 1)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ => by rw [Nat.choose_succ_succ]; ring
          rw [hm]; ring
      rw [hbin a]
      refine Finset.sum_bij (fun k _ => a - k) ?_ ?_ ?_ ?_
      · intro k hk; exact mem_range.mpr (by have := mem_range.mp hk; omega)
      · intro k1 h1 k2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
      · intro j hj; exact ⟨a - j, mem_range.mpr (by have := mem_range.mp hj; omega), by have := mem_range.mp hj; omega⟩
      · intro k hk; have hle : k ≤ a := by have := mem_range.mp hk; omega
        simp only [one_pow, one_mul, Nat.sub_sub_self hle, Nat.choose_symm hle]
    rw [hpow_exp]
    have hsum_le : 2 ^ a * (∑ k ∈ Finset.range (a + 1), 1 ^ k * a ^ (a - k) * a.choose k) ≤
        2 ^ a * (3 * a ^ a) := by
      rw [Finset.mul_sum]
      have hsplit : Finset.range (a + 1) = insert 0 ((Finset.range a).image (· + 1)) := by
        ext x; simp only [mem_range, mem_insert, mem_image]
        constructor
        · intro hx; cases x with
          | zero => exact Or.inl rfl
          | succ y => exact Or.inr ⟨y, by omega, rfl⟩
        · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => by omega)]
      simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, mul_one]
      have htail : ∑ y ∈ Finset.range a, 2 ^ a * (1 ^ (y + 1) * a ^ (a - (y + 1)) * a.choose (y + 1)) ≤
          ∑ y ∈ Finset.range a, 2 ^ (a - y) * a ^ a := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hylt := mem_range.mp hy
        have hc := hch_le (y + 1) (by omega)
        simp only [one_pow, one_mul, Nat.add_sub_cancel] at hc ⊢
        calc 2 ^ a * (a ^ (a - (y + 1)) * a.choose (y + 1))
            = 2 ^ (a - y) * (a ^ (a - (y + 1)) * (2 ^ y * a.choose (y + 1))) := by
                have h2a : 2 ^ a = 2 ^ (a - y) * 2 ^ y := by rw [← pow_add, show a - y + y = a by omega]
                rw [h2a]; ring
          _ ≤ 2 ^ (a - y) * (a ^ (a - (y + 1)) * a ^ (y + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc)
          _ = 2 ^ (a - y) * a ^ a := by rw [← pow_add, show a - (y + 1) + (y + 1) = a by omega]
      have hgeom : ∑ y ∈ Finset.range a, 2 ^ (a - y) ≤ 2 * 2 ^ a := by
        have hrev : ∑ y ∈ Finset.range a, 2 ^ (a - y) = ∑ z ∈ Finset.range a, 2 ^ (z + 1) := by
          refine Finset.sum_bij (fun y _ => a - 1 - y) ?_ ?_ ?_ ?_
          · intro y hy; exact mem_range.mpr (by have := mem_range.mp hy; omega)
          · intro y1 h1 y2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
          · intro z hz; exact ⟨a - 1 - z, mem_range.mpr (by have := mem_range.mp hz; omega), by have := mem_range.mp hz; omega⟩
          · intro y hy; have := mem_range.mp hy; congr 1; omega
        rw [hrev]
        have hg : ∀ t : ℕ, ∑ z ∈ Finset.range t, 2 ^ (z + 1) + 2 = 2 ^ (t + 1) := fun t => by
          induction t with
          | zero => simp
          | succ t iht => rw [Finset.sum_range_succ]; linarith [show 2 ^ (t + 2) = 2 * 2 ^ (t + 1) by ring]
        have := hg a; rw [pow_succ] at this; omega
      have htail2 : ∑ y ∈ Finset.range a, 2 ^ (a - y) * a ^ a ≤ 2 * 2 ^ a * a ^ a := by
        rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right _ hgeom
      linarith
    exact Nat.le_of_mul_le_mul_left hsum_le (by positivity)
  calc (a + 1) ^ (2 * a) = ((a + 1) ^ a) ^ 2 := by rw [← pow_mul, mul_comm]
    _ ≤ (3 * a ^ a) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 9 * a ^ (2 * a) := by rw [mul_pow, ← pow_mul, mul_comm a 2]; ring

/-- Helper: degree of every vertex in `graphPrism a` is `a`. -/
private lemma degree_graphPrism (a : ℕ) (u : Fin (2 * a)) : (graphPrism a).degree u = a := by
  rw [SimpleGraph.degree]
  have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
    (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
  by_cases hu : u.val < a
  · let mate : Fin (2 * a) := ⟨u.val + a, by omega⟩
    have hset : (graphPrism a).neighborFinset u =
        insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · left; exact Fin.ext (by dsimp [mate]; omega)
        · exfalso; omega
      · rintro (rfl | ⟨hvu, hv⟩)
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u := fun h => by
      have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    have hum : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hum, hcA]; omega
  · let mate : Fin (2 * a) := ⟨u.val - a, by have := u.isLt; omega⟩
    have hset : (graphPrism a).neighborFinset u =
        insert mate ((Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u) := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ]
      constructor
      · rintro ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · exfalso; have := v.isLt; omega
        · left; exact Fin.ext (by dsimp [mate]; omega)
      · rintro (rfl | ⟨hvu, hv⟩)
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inr (by dsimp [mate]; omega))⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u := fun h => by
      have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    have hcB : (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).card = a := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun v => v.val < a)
      rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
    have hum : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hum, hcB]; omega

/-- **Iterated Lexicographic Amplification for Non-Prism Dirac-Boundary Graphs**. -/
private theorem not_hasBalancedRainbowProperty_of_dirac_boundary_nonprism_base {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u) (hnp : ¬ IsPrism H)
    (c₀ : BalancedColoring (H.edgeFinset.card * t + 1) H.edgeFinset.card t)
    (hnoH : ¬ HasRainbow c₀ H)
    (hnoC : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
      H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
      ∀ (heq : 2 * a = (2 * a - 1) + 1),
        ¬ HasRainbow c₀ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) :
    ¬ HasBalancedRainbowProperty H := by
  let m := H.edgeFinset.card
  have hm_pos : 1 ≤ m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum : 2 * a * a ≤ ∑ u : Fin (2 * a), H.degree u := by
      calc 2 * a * a = ∑ _u : Fin (2 * a), a := by simp
        _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg u
    nlinarith
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t',
        ¬ HasRainbow c H ∧
        ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) := by
    intro s; induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hC'⟩
      have hn1 : 0 < m * t' + 1 := by omega
      have hn2 : 0 < m * t + 1 := by omega
      let cNext := c'.lexProd c₀ hn1 hn2
      have hHNext : ¬ HasRainbow cNext H := fun hr => by
        rcases dirac_boundary_quotient_classification ha H hdeg c' c₀ hn1 hn2 hr with
          h1 | h2 | ⟨u₀, v₀, hne, hadj, htf, heq, h3⟩ | ⟨hp, _⟩
        · exact hH' h1
        · exact hnoH h2
        · exact hC' u₀ v₀ hne hadj htf heq h3
        · exact hnp hp
      have hCNext : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow cNext (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) :=
        fun u₀ v₀ hne hadj htf heq =>
          @noRainbow_lexProd_of_twoPercolating _ _ _ _ _ _ _ (Classical.decRel _)
            (isTwoPercolating_contractEdge_of_dirac_boundary ha H hdeg hne hadj htf heq)
            c' c₀ hn1 hn2 (hC' u₀ v₀ hne hadj htf heq) (hnoC u₀ v₀ hne hadj htf heq)
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      have hcast : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          (¬ HasRainbow c H) →
          (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
            H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1),
              ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) →
          (¬ HasRainbow (hn ▸ c) H) ∧
          (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
            H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1),
              ¬ HasRainbow (hn ▸ c) (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) := by
        intro n n' hn t'' c h1 h2; subst hn; exact ⟨h1, h2⟩
      refine ⟨(m * t + 1) * t' + t, by nlinarith, hord ▸ cNext, hcast _ _ hord _ cNext hHNext hCNext⟩
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _⟩
  exact hH' (hall t' (by omega) c')

/-- **Iterated Lexicographic Amplification for Prisms `K_a □ K_2`**. -/
private theorem not_hasBalancedRainbowProperty_of_prism_base {a t : ℕ} (ha : 2 ≤ a) (ht : 1 ≤ t)
    (c₀ : BalancedColoring ((graphPrism a).edgeFinset.card * t + 1) (graphPrism a).edgeFinset.card t)
    (hnoH : ¬ HasRainbow c₀ (graphPrism a))
    (hnoK : ¬ HasRainbow c₀ (⊤ : SimpleGraph (Fin (a + 1))))
    (hnoC : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
      (graphPrism a).Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ ((graphPrism a).Adj u₀ z ∧ (graphPrism a).Adj v₀ z)) →
      ∀ (heq : 2 * a = (2 * a - 1) + 1),
        ¬ HasRainbow c₀ (contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  let H := graphPrism a
  let m := H.edgeFinset.card
  have hm_eq : m = a * a := card_edges_graphPrism a
  have hm_pos : 1 ≤ m := by rw [hm_eq]; nlinarith
  have hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism a u).symm
  have hpow : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring (m * t' + 1) m t',
        ¬ HasRainbow c H ∧ ¬ HasRainbow c (⊤ : SimpleGraph (Fin (a + 1))) ∧
        ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) := by
    intro s; induction s with
    | zero => exact ⟨t, ht, c₀, hnoH, hnoK, hnoC⟩
    | succ s ih =>
      rcases ih with ⟨t', ht', c', hH', hK', hC'⟩
      have hn1 : 0 < m * t' + 1 := by omega
      have hn2 : 0 < m * t + 1 := by omega
      let cNext := c'.lexProd c₀ hn1 hn2
      have hHNext : ¬ HasRainbow cNext H := fun hr => by
        rcases dirac_boundary_quotient_classification ha H hdeg c' c₀ hn1 hn2 hr with
          h1 | h2 | ⟨u₀, v₀, hne, hadj, htf, heq, h3⟩ | ⟨_, h4⟩
        · exact hH' h1
        · exact hnoH h2
        · exact hC' u₀ v₀ hne hadj htf heq h3
        · exact hK' h4
      have hKNext : ¬ HasRainbow cNext (⊤ : SimpleGraph (Fin (a + 1))) :=
        noRainbow_lexProd_of_twoPercolating (isTwoPercolating_top ha) c' c₀ hn1 hn2 hK' hnoK
      have hCNext : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow cNext (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) :=
        fun u₀ v₀ hne hadj htf heq =>
          @noRainbow_lexProd_of_twoPercolating _ _ _ _ _ _ _ (Classical.decRel _)
            (isTwoPercolating_contractEdge_of_dirac_boundary ha H hdeg hne hadj htf heq)
            c' c₀ hn1 hn2 (hC' u₀ v₀ hne hadj htf heq) (hnoC u₀ v₀ hne hadj htf heq)
      have hord : (m * t' + 1) * (m * t + 1) = m * ((m * t + 1) * t' + t) + 1 := by ring
      have hcast : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n m t''),
          (¬ HasRainbow c H) → (¬ HasRainbow c (⊤ : SimpleGraph (Fin (a + 1)))) →
          (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
            H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1),
              ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) →
          (¬ HasRainbow (hn ▸ c) H) ∧ (¬ HasRainbow (hn ▸ c) (⊤ : SimpleGraph (Fin (a + 1)))) ∧
          (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
            H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
            ∀ (heq : 2 * a = (2 * a - 1) + 1),
              ¬ HasRainbow (hn ▸ c) (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) := by
        intro n n' hn t'' c h1 h2 h3; subst hn; exact ⟨h1, h2, h3⟩
      refine ⟨(m * t + 1) * t' + t, by nlinarith, hord ▸ cNext, hcast _ _ hord _ cNext hHNext hKNext hCNext⟩
  rintro ⟨t₀, hall⟩
  rcases hpow t₀ with ⟨t', ht', c', hH', _, _⟩
  exact hH' (hall t' (by omega) c')

open scoped Classical in
/-- Helper: cyclic union-bound for `H` + all triangle-free edge contractions `H / e` (`e ∈ TFE`). -/
private lemma card_badRest_dirac_le {a r m : ℕ} (ha : 19 ≤ a) (hr : 1 ≤ r) (hm_pos : 1 ≤ m)
    (H : SimpleGraph (Fin (2 * a))) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u) (hE : H.edgeFinset.card = m) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
    let BadH := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) H)
    let TFE := H.edgeFinset.filter (fun e => ∀ z : Fin (2 * a), ¬ (H.Adj e.out.1 z ∧ H.Adj e.out.2 z))
    let badE (e : Sym2 (Fin (2 * a))) : Finset (Fin (r * m) → Fin m) :=
      if he : e ∈ TFE then
        let u₀ := e.out.1; let v₀ := e.out.2
        have hne : u₀ ≠ v₀ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ (mem_filter.mp he).1))
        @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
          HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne heq0 hne)))
          (Classical.decPred _) Parts
      else ∅
    (BadH ∪ TFE.biUnion badE).card * (2 * (r * m).choose m) ≤
      Parts.card * ((m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m) := by
  classical
  intro Parts heq0 BadH TFE badE
  let Aut1 : Finset (Equiv.Perm (Fin (2 * a))) := {1}
  let v0 : Fin (2 * a) := ⟨0, by omega⟩
  have hΔH : ∃ u : Fin (2 * a), 2 ≤ (H.neighborFinset u).card := ⟨v0, by change 2 ≤ H.degree v0; have := hdeg v0; omega⟩
  have hbH := card_badParts_cyclic_le' hm_pos hr hm_pos (le_refl m) H v0 hE hΔH Aut1
    (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
  simp only [Aut1, Finset.card_singleton, Nat.choose_self, mul_one] at hbH
  have hbadH : BadH.card * (2 * (r * m).choose m) ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) :=
    hbH.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (card_Idist0_le_pow (r := r) (m := m) H v0)))
  have hbadE_le : ∀ e ∈ TFE, (badE e).card * (2 * (r * m).choose m) ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) := by
    intro e he; dsimp only [badE]; rw [dif_pos he]
    let u₀ := e.out.1; let v₀ := e.out.2
    have hadj : H.Adj u₀ v₀ := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ (mem_filter.mp he).1)
    have hne : u₀ ≠ v₀ := H.ne_of_adj hadj
    have htf := (mem_filter.mp he).2
    let Hc := contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne heq0 hne)
    have hE_c : Hc.edgeFinset.card = m - 1 := by
      have hgen : ∀ (n k : ℕ) (hk : n = k + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
          (u v : Fin n) (huv : u ≠ v) (had : G.Adj u v) (ht : ∀ z, ¬ (G.Adj u z ∧ G.Adj v z)),
          let Gc := contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne hk huv)
          (@SimpleGraph.edgeFinset _ Gc (Fintype.ofFinite _)).card = G.edgeFinset.card - 1 := by
        intro n k hk G _ u v huv had ht; subst hk
        convert card_edges_contractEdge_of_triFree G huv had ht
      rw [← hE]; convert hgen (2 * a) (2 * a - 1) heq0 H u₀ v₀ hne hadj htf
    have hΔc : ∃ u : Fin (2 * a - 1), 2 ≤ (Hc.neighborFinset u).card := by
      have hpc := isTwoPercolating_contractEdge_of_dirac_boundary (by omega : 2 ≤ a) H hdeg hne hadj htf heq0
      by_contra hall; push Not at hall
      have hS : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin (2 * a - 1))) = Finset.univ :=
        hpc _ (by simp [Fin.ext_iff]) fun w _ =>
          calc (@Finset.filter _ (Hc.Adj w) (fun x => (Classical.decRel Hc.Adj) w x) _).card
              ≤ (Hc.neighborFinset w).card := Finset.card_le_card fun x hx =>
                (SimpleGraph.mem_neighborFinset _ _ _).mpr ((@Finset.mem_filter _ _ (fun x => (Classical.decRel Hc.Adj) w x) _ _).mp hx).2
            _ ≤ 1 := by have := hall w; omega
      have hcard := congrArg Finset.card hS
      rw [Finset.card_pair (by simp [Fin.ext_iff]), Finset.card_univ, Fintype.card_fin] at hcard; omega
    have hm2 : 2 ≤ m := by
      have hh := H.sum_degrees_eq_twice_card_edges
      have hsum : 2 * a * a ≤ ∑ u : Fin (2 * a), H.degree u := by
        calc 2 * a * a = ∑ _u : Fin (2 * a), a := by simp
          _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg u
      nlinarith
    let Aut1c : Finset (Equiv.Perm (Fin (2 * a - 1))) := {1}
    let v0c : Fin (2 * a - 1) := ⟨0, by omega⟩
    have hbC := card_badParts_cyclic_le' hm_pos hr (by omega : 1 ≤ m - 1) (by omega : m - 1 ≤ m)
      Hc v0c hE_c hΔc Aut1c (fun σ hσ u w => by rw [mem_singleton.mp hσ]; simp)
    simp only [Aut1c, Finset.card_singleton, mul_one] at hbC
    have hch_sub : m.choose (m - 1) = m := by
      rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]
    have hrel : (r * m).choose (m - 1) * ((r - 1) * m + 1) = (r * m).choose m * m := by
      have h := Nat.choose_succ_right_eq (r * m) (m - 1)
      have hsub : r * m - (m - 1) = (r - 1) * m + 1 := by
        have h1 : r * m = (r - 1) * m + m := by conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [add_mul, one_mul]
        omega
      rw [show m - 1 + 1 = m by omega, hsub] at h; exact h.symm
    have hIdc : (Idist0 (r := r) (m := m) Hc v0c).card ≤ (2 * r * m) ^ (2 * a - 2) := by
      simpa [show 2 * a - 1 - 1 = 2 * a - 2 by omega] using card_Idist0_le_pow (r := r) (m := m) Hc v0c
    set Bc := @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
      HasRainbow (cyclicColoring hm_pos π hπ) Hc) (Classical.decPred _) Parts
    have hmul_b : m * (Bc.card * (2 * (r * m).choose m)) ≤
        m * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := by
      have hle_lhs : ((r - 1) * m + 1) * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1))) ≤
          m * ((2 * r * m) ^ (2 * a - 1) * r ^ m) := by
        rw [show (2 * r * m) ^ (2 * a - 1) = (2 * r * m) ^ (2 * a - 2) * (2 * r * m) by rw [← pow_succ, show 2 * a - 2 + 1 = 2 * a - 1 by omega],
            show r ^ m = r ^ (m - 1) * r by rw [← pow_succ, show m - 1 + 1 = m by omega]]
        have hr_ineq : (r - 1) * m + 1 ≤ 2 * r * r * m :=
          calc (r - 1) * m + 1 ≤ r * m + r * m := Nat.add_le_add (Nat.mul_le_mul_right m (Nat.sub_le r 1)) (hm_pos.trans (Nat.le_mul_of_pos_left m hr))
            _ = 2 * r * m := by ring
            _ ≤ (2 * r * m) * r := Nat.le_mul_of_pos_right _ hr
            _ = 2 * r * r * m := by ring
        set A := (2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)
        calc ((r - 1) * m + 1) * (m * A) ≤ (2 * r * r * m) * (m * A) := Nat.mul_le_mul_right _ hr_ineq
          _ = m * (A * (2 * r * m) * r) := by ring
          _ = m * ((2 * r * m) ^ (2 * a - 2) * (2 * r * m) * (r ^ (m - 1) * r)) := by dsimp [A]; ring
      have hbC' : Bc.card * (2 * (r * m).choose (m - 1)) ≤ Parts.card * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1))) := by
        rw [hch_sub] at hbC
        have hbC_eq : Bc.card = (Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
            HasRainbow (cyclicColoring hm_pos π hπ) Hc)).card := by
          congr 1; ext π; simp [Bc]
        rw [hbC_eq]
        refine hbC.trans ?_
        have := Nat.mul_le_mul_right (m * r ^ (m - 1)) hIdc
        calc Parts.card * ((Idist0 (r := r) (m := m) Hc v0c).card * m * r ^ (m - 1))
            = Parts.card * ((Idist0 (r := r) (m := m) Hc v0c).card * (m * r ^ (m - 1))) := by ring
          _ ≤ Parts.card * ((2 * r * m) ^ (2 * a - 2) * (m * r ^ (m - 1))) := Nat.mul_le_mul_left _ this
          _ = _ := by ring
      calc m * (Bc.card * (2 * (r * m).choose m))
          = Bc.card * (2 * ((r * m).choose m * m)) := by ring
        _ = Bc.card * (2 * ((r * m).choose (m - 1) * ((r - 1) * m + 1))) := by rw [hrel]
        _ = ((r - 1) * m + 1) * (Bc.card * (2 * (r * m).choose (m - 1))) := by ring
        _ ≤ ((r - 1) * m + 1) * (Parts.card * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)))) := Nat.mul_le_mul_left _ hbC'
        _ = Parts.card * (((r - 1) * m + 1) * (m * ((2 * r * m) ^ (2 * a - 2) * r ^ (m - 1)))) := by ring
        _ ≤ Parts.card * (m * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := Nat.mul_le_mul_left _ hle_lhs
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left hmul_b hm_pos
  have hc : (BadH ∪ TFE.biUnion badE).card ≤ BadH.card + ∑ e ∈ TFE, (badE e).card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
  have hTFE_le : TFE.card ≤ m := hE ▸ Finset.card_filter_le _ _
  calc (BadH ∪ TFE.biUnion badE).card * (2 * (r * m).choose m)
      ≤ BadH.card * (2 * (r * m).choose m) + ∑ e ∈ TFE, (badE e).card * (2 * (r * m).choose m) := by
          rw [← Finset.sum_mul]; exact (Nat.mul_le_mul_right _ hc).trans_eq (by ring)
    _ ≤ Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) +
          ∑ _e ∈ TFE, Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m) :=
          Nat.add_le_add hbadH (Finset.sum_le_sum hbadE_le)
    _ = (TFE.card + 1) * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := by simp; ring
    _ ≤ (m + 1) * (Parts.card * ((2 * r * m) ^ (2 * a - 1) * r ^ m)) := Nat.mul_le_mul_right _ (by omega)
    _ = Parts.card * ((m + 1) * (2 * r * m) ^ (2 * a - 1) * r ^ m) := by ring

/-- **Extension 3a — Universal Dirac Boundary Disproof for Non-Prisms (`v ≥ 38`)**. -/
theorem not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_38 {v : ℕ} (hv : 38 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin v, v ≤ 2 * H.degree u) (hnp : ¬ IsPrism H) :
    ¬ HasBalancedRainbowProperty H := by
  have hmain_even : ∀ (a : ℕ) (ha : 19 ≤ a) (H' : SimpleGraph (Fin (2 * a))) [DecidableRel H'.Adj],
      (∀ u : Fin (2 * a), a ≤ H'.degree u) → ¬ IsPrism H' → ¬ HasBalancedRainbowProperty H' := by
    intro a ha H' _ hdeg' hnp'
    set m := H'.edgeFinset.card with hm_def
    have hm_ge : a * a ≤ m := by
      have hhand := H'.sum_degrees_eq_twice_card_edges
      have hsum : 2 * a * a ≤ ∑ u : Fin (2 * a), H'.degree u := by
        calc 2 * a * a = ∑ _u : Fin (2 * a), a := by simp
          _ ≤ _ := Finset.sum_le_sum fun u _ => hdeg' u
      rw [← hm_def] at hhand; rw [mul_assoc] at hsum; linarith
    have hm_pos : 1 ≤ m := by nlinarith
    have harith := dirac_boundary_arith_even (2 * a) m (by omega) ⟨a, by ring⟩ (by rwa [show 2 * a / 2 = a by omega])
    classical
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition 5 m)
    have hPpos := card_balancedCyclicPartitions_pos hm_pos (by decide : 1 ≤ 5)
    let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
    let BadH := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition 5 m π, HasRainbow (cyclicColoring hm_pos π hπ) H')
    let TFE := H'.edgeFinset.filter (fun e => ∀ z : Fin (2 * a), ¬ (H'.Adj e.out.1 z ∧ H'.Adj e.out.2 z))
    let badE (e : Sym2 (Fin (2 * a))) : Finset (Fin (5 * m) → Fin m) :=
      if he : e ∈ TFE then
        let u₀ := e.out.1; let v₀ := e.out.2
        have hne : u₀ ≠ v₀ := H'.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ (mem_filter.mp he).1))
        @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition 5 m π,
          HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq0 ▸ H') (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne heq0 hne)))
          (Classical.decPred _) Parts
      else ∅
    have htot := card_badRest_dirac_le ha (by decide : 1 ≤ 5) hm_pos H' hdeg' rfl
    let AllBad := BadH ∪ TFE.biUnion badE
    have hlt : AllBad.card < Parts.card := by
      by_contra hge; push Not at hge
      have := (Nat.mul_le_mul_right _ hge).trans htot
      have := Nat.le_of_mul_le_mul_left this hPpos
      rw [show 2 * 5 * m = 10 * m by ring] at this; omega
    have hsub : AllBad ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun e he => by
        dsimp only [badE]; rw [dif_pos he]
        exact fun _ h => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).1)
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    rcases Finset.card_pos.mp (by omega : 0 < (Parts \ AllBad).card) with ⟨π, hπ⟩
    rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
    have hπb := (mem_filter.mp hπP).2
    let c₀ := cyclicColoring hm_pos π hπb
    have hnoH : ¬ HasRainbow c₀ H' := fun h1 => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, h1⟩))
    have hnoC : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
        H'.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H'.Adj u₀ z ∧ H'.Adj v₀ z)) →
        ∀ (heq : 2 * a = (2 * a - 1) + 1),
          ¬ HasRainbow c₀ (contractEdge (heq ▸ H') (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) := by
      intro u₀ v₀ hne hadj htf heq hr'
      have he_mem : s(u₀, v₀) ∈ TFE := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun z => by
        rcases Sym2.eq_iff.mp (show s(s(u₀, v₀).out.1, s(u₀, v₀).out.2) = s(u₀, v₀) from Quot.out_eq _) with ⟨x, y⟩ | ⟨x, y⟩
        · rw [x, y]; exact htf z
        · rw [x, y, and_comm]; exact htf z⟩
      apply hπnB; apply mem_union_right; refine mem_biUnion.mpr ⟨s(u₀, v₀), he_mem, ?_⟩
      dsimp only [badE]; rw [dif_pos he_mem]
      refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hπP, hπb, ?_⟩
      have hmatch : ∀ (n k : ℕ) (hk : n = k + 1) (G : SimpleGraph (Fin n))
          (u v w1 w2 : Fin n) (huv : u ≠ v) (hw : w1 ≠ w2),
          s(w1, w2) = s(u, v) →
          HasRainbow c₀ (contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne hk huv)) →
          HasRainbow c₀ (contractEdge (hk ▸ G) (hk ▸ w1) (hk ▸ w2) (castFin_ne hk hw)) := by
        intro n k hk G u v w1 w2 huv hw hs hrc; subst hk
        rcases Sym2.eq_iff.mp hs with ⟨a1, b1⟩ | ⟨a1, b1⟩
        · subst a1; subst b1; exact hrc
        · subst a1; subst b1; exact hasRainbow_contractEdge_swap _ G w2 w1 hw.symm hrc
      exact hmatch (2 * a) (2 * a - 1) heq0 H' u₀ v₀ s(u₀, v₀).out.1 s(u₀, v₀).out.2 hne
        (H'.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Quot.out_eq s(u₀, v₀) ▸ (mem_filter.mp he_mem).1)))
        (Quot.out_eq s(u₀, v₀)) hr'
    have hord : 2 * 5 * m + 1 = m * 10 + 1 := by ring
    have hcast : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n m 10),
        ¬ HasRainbow c H' →
        (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H'.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H'.Adj u₀ z ∧ H'.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow c (contractEdge (heq ▸ H') (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) →
        (¬ HasRainbow (hn ▸ c) H') ∧
        (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H'.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H'.Adj u₀ z ∧ H'.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow (hn ▸ c) (contractEdge (heq ▸ H') (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) := by
      intro n n' hn c ha1 ha2; subst hn; exact ⟨ha1, ha2⟩
    have hp := hcast _ _ hord c₀ hnoH hnoC
    exact not_hasBalancedRainbowProperty_of_dirac_boundary_nonprism_base (by omega) (by decide) H' hdeg' hnp' (hord ▸ c₀) hp.1 hp.2
  by_cases heven : Even v
  · rcases heven with ⟨a, ha_eq⟩
    have hcast_ev : ∀ (n m' : ℕ) (hnm : n = m') (a' : ℕ) (ha' : 2 * a' = m')
        (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        19 ≤ a' → (∀ u : Fin n, n ≤ 2 * G.degree u) → ¬ IsPrism G →
        ¬ HasBalancedRainbowProperty G := by
      intro n m' hnm a' ha' G _ ha19 hd hn; subst hnm; subst ha'
      exact hmain_even a' ha19 G (fun u => by have := hd u; omega) hn
    exact hcast_ev v (2 * a) (by omega) a rfl H (by omega) hdeg hnp
  · have hstrict : ∀ u : Fin v, v < 2 * H.degree u := fun u => by
      have := hdeg u
      have hodd : v % 2 = 1 := by by_contra h0; exact heven ⟨v / 2, by omega⟩
      omega
    exact not_hasBalancedRainbowProperty_of_dirac_ge_34 (by omega) H hstrict

/-! #### Prism `K_a □ K_2` (`a ≥ 53`, `v ≥ 106`) Universal Disproof -/

private lemma prod_shift_sq_le (X K : ℕ) :
    4 ^ K * (∏ j ∈ Finset.range K, (X + 1 + j)) ^ 2 ≤ (2 * X + K + 1) ^ (2 * K) := by
  have hrefl : ∏ j ∈ Finset.range K, (X + 1 + j) = ∏ j ∈ Finset.range K, (X + K - j) := by
    refine Finset.prod_bij (fun j _ => K - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; have := mem_range.mp hj; exact mem_range.mpr (by omega)
    · intro j1 h1 j2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
    · intro i hi; have := mem_range.mp hi; exact ⟨K - 1 - i, mem_range.mpr (by omega), by omega⟩
    · intro j hj; have := mem_range.mp hj; omega
  have hsq : (∏ j ∈ Finset.range K, (X + 1 + j)) ^ 2 =
      ∏ j ∈ Finset.range K, ((X + 1 + j) * (X + K - j)) := by
    rw [pow_two, Finset.prod_mul_distrib, ← hrefl]
  rw [hsq, show 4 ^ K = ∏ _j ∈ Finset.range K, 4 by simp, ← Finset.prod_mul_distrib]
  calc ∏ j ∈ Finset.range K, 4 * ((X + 1 + j) * (X + K - j))
      ≤ ∏ _j ∈ Finset.range K, (2 * X + K + 1) ^ 2 := Finset.prod_le_prod' fun j hj => by
          have := mem_range.mp hj; zify [show j ≤ X + K by omega]
          have : ((X : ℤ) + 1 + j) + (X + K - j) = 2 * X + K + 1 := by ring
          nlinarith [sq_nonneg (((X : ℤ) + 1 + j) - (X + K - j))]
    _ = ((2 * X + K + 1) ^ 2) ^ K := by simp
    _ = (2 * X + K + 1) ^ (2 * K) := by rw [← pow_mul]

private lemma prod_shift_sq_ge (X K : ℕ) :
    ((X + 1) * (X + K)) ^ K ≤ (∏ j ∈ Finset.range K, (X + 1 + j)) ^ 2 := by
  have hrefl : ∏ j ∈ Finset.range K, (X + 1 + j) = ∏ j ∈ Finset.range K, (X + K - j) := by
    refine Finset.prod_bij (fun j _ => K - 1 - j) ?_ ?_ ?_ ?_
    · intro j hj; have := mem_range.mp hj; exact mem_range.mpr (by omega)
    · intro j1 h1 j2 h2 heq; have := mem_range.mp h1; have := mem_range.mp h2; omega
    · intro i hi; have := mem_range.mp hi; exact ⟨K - 1 - i, mem_range.mpr (by omega), by omega⟩
    · intro j hj; have := mem_range.mp hj; omega
  have hsq : (∏ j ∈ Finset.range K, (X + 1 + j)) ^ 2 =
      ∏ j ∈ Finset.range K, ((X + 1 + j) * (X + K - j)) := by
    rw [pow_two, Finset.prod_mul_distrib, ← hrefl]
  rw [hsq, show ((X + 1) * (X + K)) ^ K = ∏ _j ∈ Finset.range K, ((X + 1) * (X + K)) by simp]
  exact Finset.prod_le_prod' fun j hj => by
    have hlt := mem_range.mp hj
    zify [show j ≤ X + K by omega]
    nlinarith

private lemma choose_mul_fact_eq_prod_shift (n k : ℕ) (hk : k ≤ n) :
    n.choose k * Nat.factorial k = ∏ j ∈ Finset.range k, (n - k + 1 + j) := by
  rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih (by omega)]
    have hsplit : Finset.range (k + 1) = insert 0 ((Finset.range k).image (· + 1)) := by
      ext x; simp only [mem_range, mem_insert, mem_image]
      constructor
      · intro hx; cases x with
        | zero => exact Or.inl rfl
        | succ y => exact Or.inr ⟨y, by omega, rfl⟩
      · rintro (rfl | ⟨y, hy, rfl⟩) <;> omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_image (fun _ _ _ _ h => by omega)]
    have h1 : n - (k + 1) + 1 + 0 = n - k := by omega
    rw [h1]
    congr 1; exact Finset.prod_congr rfl fun x _ => by omega

private lemma fact_add_eq_mul_prod_shift (x k : ℕ) :
    Nat.factorial (x + k) = Nat.factorial x * ∏ i ∈ Finset.range k, (x + 1 + i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x + (k + 1) = (x + k) + 1 by omega, Nat.factorial_succ, ih, Finset.prod_range_succ]; ring

private def p16_num (e m blk : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 =>
    let lo := (b * e) / blk
    let hi := ((b + 1) * e) / blk
    let L := hi - lo
    (2 * (m - hi) + L + 1) ^ (2 * L) * p16_num e m blk b

private def p16_den (e m blk : ℕ) : ℕ → ℕ
  | 0 => 1
  | b + 1 =>
    let lo := (b * e) / blk
    let hi := ((b + 1) * e) / blk
    let L := hi - lo
    (4 ^ L * ((7 * m - hi + 1) * (7 * m - lo)) ^ L) * p16_den e m blk b

private lemma base_prism53_16blk :
    (20 * (14 * 2809) ^ 53 * 7 ^ 1431) ^ 2 * p16_num 1431 2809 16 16 <
    (19 * 2 * Nat.factorial 54) ^ 2 * p16_den 1431 2809 16 16 := by decide +kernel

private lemma base_prism53_K :
    20 * ((14 * (53 * 53)) ^ 53 * (53 * 53).choose (53 * (53 + 1) / 2) * 7 ^ (53 * (53 + 1) / 2)) <
    19 * (2 * Nat.factorial (53 + 1) * (7 * (53 * 53)).choose (53 * (53 + 1) / 2)) := by
  have he : 53 * (53 + 1) / 2 = 1431 := by decide
  have hm : 53 * 53 = 2809 := by decide
  have hf : Nat.factorial (53 + 1) = Nat.factorial 54 := rfl
  rw [he, hm, hf]
  set e := 1431; set m := 2809; set blk := 16
  have hblk_num : ∀ b : ℕ, b ≤ blk →
      4 ^ ((b * e) / blk) * (∏ j ∈ Finset.range ((b * e) / blk), (m - (b * e) / blk + 1 + j)) ^ 2 ≤
      p16_num e m blk b := by
    intro b hb; induction b with
    | zero => simp [p16_num]
    | succ b ih =>
      have ih' := ih (by omega)
      set lo := (b * e) / blk; set hi := ((b + 1) * e) / blk; set L := hi - lo
      have hlo_le : lo ≤ hi := Nat.div_le_div_right (by nlinarith)
      have hhi_le : hi ≤ e := Nat.div_le_of_le_mul (by nlinarith)
      have hsp : ∏ j ∈ Finset.range hi, (m - hi + 1 + j) =
          (∏ j ∈ Finset.range L, (m - hi + 1 + j)) * (∏ j ∈ Finset.range lo, (m - lo + 1 + j)) := by
        rw [show hi = L + lo by omega, Finset.prod_range_add]
        congr 1; exact Finset.prod_congr rfl fun j _ => by omega
      have hloc := prod_shift_sq_le (m - hi) L
      have hhi_eq : hi = L + lo := by omega
      have hsp' : ∏ j ∈ Finset.range hi, (m - hi + 1 + j) =
          (∏ j ∈ Finset.range L, (m - hi + 1 + j)) * (∏ j ∈ Finset.range lo, (m - lo + 1 + j)) := hsp
      have h4hi : 4 ^ hi = 4 ^ L * 4 ^ lo := by rw [hhi_eq, pow_add]
      rw [hsp', mul_pow, h4hi]
      calc (4 ^ L * 4 ^ lo) * ((∏ j ∈ Finset.range L, (m - hi + 1 + j)) ^ 2 * (∏ j ∈ Finset.range lo, (m - lo + 1 + j)) ^ 2)
          = (4 ^ L * (∏ j ∈ Finset.range L, (m - hi + 1 + j)) ^ 2) * (4 ^ lo * (∏ j ∈ Finset.range lo, (m - lo + 1 + j)) ^ 2) := by ring
        _ ≤ (2 * (m - hi) + L + 1) ^ (2 * L) * p16_num e m blk b := Nat.mul_le_mul hloc ih'
        _ = p16_num e m blk (b + 1) := rfl
  have hblk_den : ∀ b : ℕ, b ≤ blk →
      p16_den e m blk b ≤
      4 ^ ((b * e) / blk) * (∏ j ∈ Finset.range ((b * e) / blk), (7 * m - (b * e) / blk + 1 + j)) ^ 2 := by
    intro b hb; induction b with
    | zero => simp [p16_den]
    | succ b ih =>
      have ih' := ih (by omega)
      set lo := (b * e) / blk; set hi := ((b + 1) * e) / blk; set L := hi - lo
      have hlo_le : lo ≤ hi := Nat.div_le_div_right (by nlinarith)
      have hhi_le : hi ≤ e := Nat.div_le_of_le_mul (by nlinarith)
      have hsp : ∏ j ∈ Finset.range hi, (7 * m - hi + 1 + j) =
          (∏ j ∈ Finset.range L, (7 * m - hi + 1 + j)) * (∏ j ∈ Finset.range lo, (7 * m - lo + 1 + j)) := by
        rw [show hi = L + lo by omega, Finset.prod_range_add]
        congr 1; exact Finset.prod_congr rfl fun j _ => by omega
      have hloc := prod_shift_sq_ge (7 * m - hi) L
      rw [show (7 * m - hi) + L = 7 * m - lo by omega] at hloc
      have hhi_eq : hi = L + lo := by omega
      have h4hi : 4 ^ hi = 4 ^ L * 4 ^ lo := by rw [hhi_eq, pow_add]
      rw [hsp, mul_pow, h4hi]
      calc p16_den e m blk (b + 1)
          = (4 ^ L * ((7 * m - hi + 1) * (7 * m - lo)) ^ L) * p16_den e m blk b := rfl
        _ ≤ (4 ^ L * (∏ j ∈ Finset.range L, (7 * m - hi + 1 + j)) ^ 2) *
            (4 ^ lo * (∏ j ∈ Finset.range lo, (7 * m - lo + 1 + j)) ^ 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hloc) ih'
        _ = (4 ^ L * 4 ^ lo) * ((∏ j ∈ Finset.range L, (7 * m - hi + 1 + j)) ^ 2 *
            (∏ j ∈ Finset.range lo, (7 * m - lo + 1 + j)) ^ 2) := by ring
  have hN := hblk_num blk (le_refl blk)
  have hD := hblk_den blk (le_refl blk)
  rw [show blk * e / blk = e by decide] at hN hD
  have hch_m := choose_mul_fact_eq_prod_shift m e (by decide)
  have hch_7m := choose_mul_fact_eq_prod_shift (7 * m) e (by decide)
  have hsq_lt : (20 * ((14 * m) ^ 53 * m.choose e * 7 ^ e)) ^ 2 <
      (19 * (2 * Nat.factorial 54 * (7 * m).choose e)) ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le ((Nat.factorial e) ^ 2 * 4 ^ e))
    have hreL : ∀ (A B C D E F P : ℕ), C * F = P →
        (A * (B * C * D)) ^ 2 * (F ^ 2 * E) = (A * B * D) ^ 2 * (E * P ^ 2) := by
      intro A B C D E F P h; rw [← h]; ring
    have hreR : ∀ (A B C E F P : ℕ), C * F = P →
        (A * (B * C)) ^ 2 * (F ^ 2 * E) = (A * B) ^ 2 * (E * P ^ 2) := by
      intro A B C E F P h; rw [← h]; ring
    have hL : (20 * ((14 * m) ^ 53 * m.choose e * 7 ^ e)) ^ 2 * ((Nat.factorial e) ^ 2 * 4 ^ e) =
        (20 * (14 * m) ^ 53 * 7 ^ e) ^ 2 * (4 ^ e * (∏ j ∈ Finset.range e, (m - e + 1 + j)) ^ 2) :=
      hreL 20 ((14 * m) ^ 53) (m.choose e) (7 ^ e) (4 ^ e) (Nat.factorial e) _ hch_m
    have hR : (19 * (2 * Nat.factorial 54 * (7 * m).choose e)) ^ 2 * ((Nat.factorial e) ^ 2 * 4 ^ e) =
        (19 * 2 * Nat.factorial 54) ^ 2 * (4 ^ e * (∏ j ∈ Finset.range e, (7 * m - e + 1 + j)) ^ 2) :=
      hreR 19 (2 * Nat.factorial 54) ((7 * m).choose e) (4 ^ e) (Nat.factorial e) _ hch_7m
    rw [hL, hR]
    have hmid : (20 * (14 * m) ^ 53 * 7 ^ e) ^ 2 * p16_num e m blk blk <
        (19 * 2 * Nat.factorial 54) ^ 2 * p16_den e m blk blk := by
      simpa only [show e = 1431 from rfl, show m = 2809 from rfl, show blk = 16 from rfl] using base_prism53_16blk
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hN) (lt_of_lt_of_le hmid (Nat.mul_le_mul_left _ hD))
  exact lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) hsq_lt

private lemma prism_K_fac_sq (j P1 P2 Q1 Q2 A : ℕ) (hA : 0 < A)
    (hL1 : 1000 ^ (4 * j + 2) * (4 ^ (2 * j + 1) * P1 ^ 2) ≤ (2002 * A) ^ (4 * j + 2))
    (hL2 : 4 ^ (13 * j + 6) * P2 ^ 2 ≤ (13 * A) ^ (26 * j + 12))
    (hR1 : (26 * A * A) ^ j ≤ 108 ^ j * Q1 ^ 2)
    (hR2 : (49 * A * A) ^ (14 * j + 7) ≤ Q2 ^ 2) :
    3 ^ j * (7 ^ (j + 1) * P1 * P2) ^ 2 ≤ 2 ^ j * (Q1 * Q2) ^ 2 := by
  have hconst_base : 3 * 1001 ^ 4 * 108 * 13 ^ 26 ≤ 2 * 1000 ^ 4 * 26 * 14 ^ 26 := by decide
  have hconst_0 : 1001 ^ 2 * 13 ^ 12 ≤ 1000 ^ 2 * 14 ^ 12 := by decide
  have hpow_comb : 3 ^ j * (1001 ^ 2 * 13 ^ 12) * (1001 ^ 4 * 108 * 13 ^ 26) ^ j ≤
      2 ^ j * (1000 ^ 2 * 14 ^ 12) * (1000 ^ 4 * 26 * 14 ^ 26) ^ j := by
    have hgen : ∀ (a0 b0 a1 b1 c1 c2 : ℕ), a0 ≤ b0 → c1 * a1 ≤ c2 * b1 →
        c1 ^ j * a0 * a1 ^ j ≤ c2 ^ j * b0 * b1 ^ j := fun a0 b0 a1 b1 c1 c2 h0 h1 =>
      calc c1 ^ j * a0 * a1 ^ j = a0 * (c1 * a1) ^ j := by rw [mul_pow]; ring
        _ ≤ b0 * (c2 * b1) ^ j := Nat.mul_le_mul h0 (Nat.pow_le_pow_left h1 j)
        _ = c2 ^ j * b0 * b1 ^ j := by rw [mul_pow]; ring
    exact hgen (1001 ^ 2 * 13 ^ 12) (1000 ^ 2 * 14 ^ 12) (1001 ^ 4 * 108 * 13 ^ 26) (1000 ^ 4 * 26 * 14 ^ 26) 3 2
      hconst_0 (by simpa only [mul_assoc] using hconst_base)
  have hM_pos : 0 < 1000 ^ (4 * j + 2) * 4 ^ (15 * j + 7) * 108 ^ j * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14) := by
    positivity
  refine Nat.le_of_mul_le_mul_left ?_ hM_pos
  have hL_tot := Nat.mul_le_mul (Nat.mul_le_mul_left (108 ^ j * 3 ^ j * 7 ^ (2 * j + 2) * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) hL1) hL2
  have hR_tot := Nat.mul_le_mul (Nat.mul_le_mul_left (2 ^ j * 1000 ^ (4 * j + 2) * 2 ^ (4 * j + 2) * 14 ^ (26 * j + 12) * 2 ^ (26 * j + 12) * 7 ^ 0) hR1) hR2
  have h2_eq : 4 ^ (15 * j + 7) = 4 ^ (2 * j + 1) * 4 ^ (13 * j + 6) := by rw [← pow_add]; congr 1; ring
  have h4_to_2 : 4 ^ (15 * j + 7) = 2 ^ (4 * j + 2) * 2 ^ (26 * j + 12) := by
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]; congr 1; ring
  have h2002 : (2002 * A) ^ (4 * j + 2) = 2 ^ (4 * j + 2) * 1001 ^ (4 * j + 2) * A ^ (4 * j + 2) := by
    rw [show 2002 * A = 2 * 1001 * A by ring, mul_pow, mul_pow]
  have h13A : (13 * A) ^ (26 * j + 12) = 13 ^ (26 * j + 12) * A ^ (26 * j + 12) := mul_pow _ _ _
  have h49_eq : (49 * A * A) ^ (14 * j + 7) = 7 ^ (28 * j + 14) * A ^ (28 * j + 14) := by
    rw [show 49 * A * A = 7 ^ 2 * A ^ 2 by ring, mul_pow, ← pow_mul, ← pow_mul,
        show 2 * (14 * j + 7) = 28 * j + 14 by omega]
  calc (1000 ^ (4 * j + 2) * 4 ^ (15 * j + 7) * 108 ^ j * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (3 ^ j * (7 ^ (j + 1) * P1 * P2) ^ 2)
      = (108 ^ j * 3 ^ j * 7 ^ (2 * j + 2) * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (1000 ^ (4 * j + 2) * (4 ^ (2 * j + 1) * P1 ^ 2)) * (4 ^ (13 * j + 6) * P2 ^ 2) := by
            rw [h2_eq]; ring
    _ ≤ (108 ^ j * 3 ^ j * 7 ^ (2 * j + 2) * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (2002 * A) ^ (4 * j + 2) * (13 * A) ^ (26 * j + 12) := hL_tot
    _ = (2 ^ (4 * j + 2) * 7 ^ (28 * j + 14) * 26 ^ j * A ^ (60 * j + 28)) *
          (3 ^ j * (1001 ^ 2 * 13 ^ 12) * (1001 ^ 4 * 108 * 13 ^ 26) ^ j) := by
          have hs1 : ∀ x : ℕ, x ^ (4 * j + 2) = x ^ 2 * x ^ (4 * j) := fun x => by
            rw [← pow_add, Nat.add_comm]
          have hs2 : ∀ x : ℕ, x ^ (26 * j + 12) = x ^ 12 * x ^ (26 * j) := fun x => by
            rw [← pow_add, Nat.add_comm]
          have h7s : 7 ^ (2 * j + 2) * 7 ^ (26 * j + 12) = 7 ^ (28 * j + 14) := by
            rw [← pow_add, show (2 * j + 2) + (26 * j + 12) = 28 * j + 14 by omega]
          have hAs : A ^ (30 * j + 14) * A ^ (4 * j + 2) * A ^ (26 * j + 12) = A ^ (60 * j + 28) := by
            rw [← pow_add, ← pow_add, show (30 * j + 14) + (4 * j + 2) + (26 * j + 12) = 60 * j + 28 by omega]
          have hmL : ∀ (a1 a2 a3 : ℕ), (a1 * a2 * a3) ^ j = a1 ^ j * a2 ^ j * a3 ^ j := fun a1 a2 a3 => by
            rw [mul_pow, mul_pow]
          rw [h2002, h13A, hmL (1001 ^ 4) 108 (13 ^ 26), ← pow_mul 1001 4 j, ← pow_mul 13 26 j,
              hs1 1001, hs2 13, ← h7s, ← hAs]
          have hre : ∀ (p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 : ℕ),
              p1 * p2 * p3 * p4 * p5 * p6 * (p7 * (p8 * p9) * p10) * (p11 * p12 * p13) =
              p7 * (p3 * p5) * p4 * (p6 * p10 * p13) * (p2 * (p8 * p11) * (p9 * p1 * p12)) := by
            intros; ring
          exact hre _ _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ (2 ^ (4 * j + 2) * 7 ^ (28 * j + 14) * 26 ^ j * A ^ (60 * j + 28)) *
          (2 ^ j * (1000 ^ 2 * 14 ^ 12) * (1000 ^ 4 * 26 * 14 ^ 26) ^ j) :=
          Nat.mul_le_mul_left _ hpow_comb
    _ = (1000 ^ (4 * j + 2) * 2 ^ (30 * j + 14) * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (2 ^ j * (26 * A * A) ^ j * (49 * A * A) ^ (14 * j + 7)) := by
          have hmR : ∀ (a1 a2 a3 : ℕ), (a1 * a2 * a3) ^ j = a1 ^ j * a2 ^ j * a3 ^ j := fun a1 a2 a3 => by
            rw [mul_pow, mul_pow]
          have h14s : ∀ n : ℕ, 14 ^ n = 2 ^ n * 7 ^ n := fun n => by
            rw [show (14 : ℕ) = 2 * 7 by decide, mul_pow]
          have h2s : 2 ^ (4 * j + 2) * 2 ^ 12 * 2 ^ (26 * j) = 2 ^ (30 * j + 14) := by
            rw [← pow_add, ← pow_add, show (4 * j + 2) + 12 + 26 * j = 30 * j + 14 by omega]
          have h1000s : 1000 ^ 2 * 1000 ^ (4 * j) = 1000 ^ (4 * j + 2) := by
            rw [← pow_add, Nat.add_comm]
          have h7s' : 7 ^ 12 * 7 ^ (26 * j) = 7 ^ (26 * j + 12) := by
            rw [← pow_add, Nat.add_comm]
          have h26s : (26 * A * A) ^ j = 26 ^ j * A ^ (2 * j) := by
            rw [show 26 * A * A = 26 * A ^ 2 by ring, mul_pow 26 (A ^ 2) j, ← pow_mul A 2 j]
          have hAs' : A ^ (30 * j + 14) * A ^ (2 * j) * A ^ (28 * j + 14) = A ^ (60 * j + 28) := by
            rw [← pow_add, ← pow_add, show (30 * j + 14) + 2 * j + (28 * j + 14) = 60 * j + 28 by omega]
          rw [h49_eq, hmR (1000 ^ 4) 26 (14 ^ 26), ← pow_mul 1000 4 j, ← pow_mul 14 26 j,
              h14s 12, h14s (26 * j), h26s, ← h2s, ← h1000s, ← h7s', ← hAs']
          have hre : ∀ (a2 b7 c26 cA30 cA2 cA28 d2j d1000_2 a12 d7_12 d1000_4 a26 d7_26 : ℕ),
              a2 * b7 * c26 * (cA30 * cA2 * cA28) * (d2j * (d1000_2 * (a12 * d7_12)) * (d1000_4 * c26 * (a26 * d7_26))) =
              (d1000_2 * d1000_4 * (a2 * a12 * a26) * c26 * (d7_12 * d7_26) * cA30) * (d2j * (c26 * cA2) * (b7 * cA28)) := by
            intros; ring
          exact hre _ _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ (1000 ^ (4 * j + 2) * 2 ^ (30 * j + 14) * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (2 ^ j * (108 ^ j * Q1 ^ 2) * Q2 ^ 2) := by
          apply Nat.mul_le_mul_left; apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hR1) hR2
    _ = (1000 ^ (4 * j + 2) * 4 ^ (15 * j + 7) * 108 ^ j * 26 ^ j * 7 ^ (26 * j + 12) * A ^ (30 * j + 14)) *
          (2 ^ j * (Q1 * Q2) ^ 2) := by
          have h2comb : 4 ^ (15 * j + 7) = 2 ^ (30 * j + 14) := by
            rw [h4_to_2, ← pow_add, show (4 * j + 2) + (26 * j + 12) = 30 * j + 14 by omega]
          rw [h2comb, mul_pow Q1 Q2 2]
          have hre : ∀ (a b c d e f g h1 h2 : ℕ),
              a * b * c * d * e * (f * (g * h1) * h2) = a * b * g * c * d * e * (f * (h1 * h2)) := by
            intros; ring
          exact hre _ _ _ _ _ _ _ _ _

private lemma prism_K_dom_sq (q : ℕ) (hq : 53 ≤ q) : (126 * (q + 1)) ^ 2 * 2 ^ q ≤ 3 ^ q := by
  induction hq with
  | refl => decide +kernel
  | @step q hqle ihq =>
    have hsq : 2 * (q + 2) ^ 2 ≤ 3 * (q + 1) ^ 2 := by
      have hq' : 53 ≤ q := hqle
      rcases (show ∃ d : ℕ, q = 53 + d from ⟨q - 53, by omega⟩) with ⟨d, rfl⟩
      have heq : 3 * (53 + d + 1) ^ 2 = 2 * (53 + d + 2) ^ 2 + (d * d + 104 * d + 2698) := by ring
      rw [heq]; exact Nat.le_add_right _ _
    calc (126 * (q + 2)) ^ 2 * 2 ^ (q + 1)
        = 126 ^ 2 * (2 * (q + 2) ^ 2) * 2 ^ q := by ring
      _ ≤ 126 ^ 2 * (3 * (q + 1) ^ 2) * 2 ^ q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq)
      _ = 3 * ((126 * (q + 1)) ^ 2 * 2 ^ q) := by ring
      _ ≤ 3 * 3 ^ q := Nat.mul_le_mul_left _ ihq
      _ = 3 ^ (q + 1) := by ring

private lemma prism_K_arith_ge_53 (a : ℕ) (ha : 53 ≤ a) :
    20 * ((14 * (a * a)) ^ a * (a * a).choose (a * (a + 1) / 2) * 7 ^ (a * (a + 1) / 2)) <
    19 * (2 * Nat.factorial (a + 1) * (7 * (a * a)).choose (a * (a + 1) / 2)) := by
  induction ha with
  | refl => exact base_prism53_K
  | @step j hj ih =>
    have hj' : 53 ≤ j := hj
    set m0 := j * j; set m1 := (j + 1) * (j + 1)
    set e0 := j * (j + 1) / 2; set e1 := (j + 1) * (j + 2) / 2
    have h2e0 : 2 * e0 = j * (j + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self j).two_dvd
    have h2e1 : 2 * e1 = (j + 1) * (j + 2) := Nat.mul_div_cancel' (Nat.even_mul_succ_self (j + 1)).two_dvd
    have hm_diff : m1 = m0 + (2 * j + 1) := by dsimp [m0, m1]; ring
    have he_diff : e1 = e0 + (j + 1) := by
      have : 2 * e1 = 2 * (e0 + (j + 1)) := by rw [h2e1]; linarith [h2e0]
      omega
    have h4 : e0 ≤ m0 := by dsimp [m0]; nlinarith [h2e0]
    have h5 : e1 ≤ m1 := by dsimp [m1]; nlinarith [h2e1]
    have h1 : m1 - e1 = (m0 - e0) + j := by omega
    have h2 : 7 * m1 - e1 = (7 * m0 - e0) + (13 * j + 6) := by omega
    have h3 : 7 * m1 = 7 * m0 + (14 * j + 7) := by omega
    set P1 := ∏ i ∈ Finset.range (2 * j + 1), (m0 + 1 + i)
    set P2 := ∏ i ∈ Finset.range (13 * j + 6), (7 * m0 - e0 + 1 + i)
    set Q1 := ∏ i ∈ Finset.range j, (m0 - e0 + 1 + i)
    set Q2 := ∏ i ∈ Finset.range (14 * j + 7), (7 * m0 + 1 + i)
    have hratio_eq : (m1.choose e1 * (7 * m0).choose e0) * (Q1 * Q2) =
        (m0.choose e0 * (7 * m1).choose e1) * (P1 * P2) := by
      have hfm0 := Nat.choose_mul_factorial_mul_factorial h4
      have hfm1 := Nat.choose_mul_factorial_mul_factorial h5
      have hf70 := Nat.choose_mul_factorial_mul_factorial (show e0 ≤ 7 * m0 by omega)
      have hf71 := Nat.choose_mul_factorial_mul_factorial (show e1 ≤ 7 * m1 by omega)
      have hPm1 : Nat.factorial m1 = Nat.factorial m0 * P1 := by rw [hm_diff]; exact fact_add_eq_mul_prod_shift m0 (2 * j + 1)
      have hP70 : Nat.factorial (7 * m1 - e1) = Nat.factorial (7 * m0 - e0) * P2 := by rw [h2]; exact fact_add_eq_mul_prod_shift (7 * m0 - e0) (13 * j + 6)
      have hQm0 : Nat.factorial (m1 - e1) = Nat.factorial (m0 - e0) * Q1 := by rw [h1]; exact fact_add_eq_mul_prod_shift (m0 - e0) j
      have hQ71 : Nat.factorial (7 * m1) = Nat.factorial (7 * m0) * Q2 := by rw [h3]; exact fact_add_eq_mul_prod_shift (7 * m0) (14 * j + 7)
      have hpos : 0 < Nat.factorial e1 * Nat.factorial (m0 - e0) * Nat.factorial (7 * m0) *
          Nat.factorial e0 * Nat.factorial (7 * m0 - e0) := by positivity
      refine Nat.eq_of_mul_eq_mul_right hpos ?_
      have hL : (m1.choose e1 * (7 * m0).choose e0) * (Q1 * Q2) *
          (Nat.factorial e1 * Nat.factorial (m0 - e0) * Nat.factorial (7 * m0) *
           Nat.factorial e0 * Nat.factorial (7 * m0 - e0)) =
          (m1.choose e1 * Nat.factorial e1 * (Nat.factorial (m0 - e0) * Q1)) *
          ((7 * m0).choose e0 * Nat.factorial e0 * Nat.factorial (7 * m0 - e0)) *
          (Nat.factorial (7 * m0) * Q2) := by ring
      have hR : (m0.choose e0 * (7 * m1).choose e1) * (P1 * P2) *
          (Nat.factorial e1 * Nat.factorial (m0 - e0) * Nat.factorial (7 * m0) *
           Nat.factorial e0 * Nat.factorial (7 * m0 - e0)) =
          (m0.choose e0 * Nat.factorial e0 * Nat.factorial (m0 - e0)) *
          ((7 * m1).choose e1 * Nat.factorial e1 * (Nat.factorial (7 * m0 - e0) * P2)) *
          (Nat.factorial (7 * m0) * P1) := by ring
      rw [hL, hR, ← hQm0, ← hP70, hfm1, hf70, hfm0, hf71, hPm1, hQ71]
      ring
    set A := j * (j + 1)
    have hP1_sq : 4 ^ (2 * j + 1) * P1 ^ 2 ≤ (2 * m0 + 2 * j + 2) ^ (4 * j + 2) := by
      simpa [show 2 * m0 + (2 * j + 1) + 1 = 2 * m0 + 2 * j + 2 by ring,
             show 2 * (2 * j + 1) = 4 * j + 2 by ring] using prod_shift_sq_le m0 (2 * j + 1)
    have hP2_sq : 4 ^ (13 * j + 6) * P2 ^ 2 ≤ (2 * (7 * m0 - e0) + 13 * j + 7) ^ (26 * j + 12) := by
      simpa [show 2 * (7 * m0 - e0) + (13 * j + 6) + 1 = 2 * (7 * m0 - e0) + 13 * j + 7 by ring,
             show 2 * (13 * j + 6) = 26 * j + 12 by ring] using prod_shift_sq_le (7 * m0 - e0) (13 * j + 6)
    have hQ1_sq : ((m0 - e0 + 1) * (m0 - e0 + j)) ^ j ≤ Q1 ^ 2 := prod_shift_sq_ge (m0 - e0) j
    have hQ2_sq : ((7 * m0 + 1) * (7 * m0 + 14 * j + 7)) ^ (14 * j + 7) ≤ Q2 ^ 2 :=
      prod_shift_sq_ge (7 * m0) (14 * j + 7)
    have hb1 : 1000 * (2 * m0 + 2 * j + 2) ≤ 2002 * A := by dsimp [m0, A]; zify; nlinarith
    have hb2 : 2 * (7 * m0 - e0) + 13 * j + 7 ≤ 13 * A := by
      have h2e0z : (2 * e0 : ℤ) = (j * (j + 1) : ℤ) := by exact_mod_cast h2e0
      have : 2 * (7 * m0 - e0) + 13 * j + 7 = 14 * m0 - j * (j + 1) + 13 * j + 7 := by
        have h7 : e0 ≤ 7 * m0 := by omega
        have hle' : j * (j + 1) ≤ 14 * m0 := by nlinarith [h2e0]
        zify [h7, hle']; linarith [h2e0z]
      rw [this]; dsimp [m0, A]
      rcases (show ∃ d : ℕ, j = 53 + d from ⟨j - 53, by omega⟩) with ⟨d, rfl⟩
      have hle : (53 + d) * (53 + d + 1) ≤ 14 * ((53 + d) * (53 + d)) := by
        have h : 14 * ((53 + d) * (53 + d)) = (53 + d) * (53 + d + 1) + ((53 + d) * (13 * (53 + d) - 1)) := by
          zify [show 1 ≤ 13 * (53 + d) by omega]; ring
        rw [h]; exact Nat.le_add_right _ _
      have heq : 13 * ((53 + d) * (53 + d + 1)) =
          (14 * ((53 + d) * (53 + d)) - (53 + d) * (53 + d + 1) + 13 * (53 + d) + 7) + (46 + d) := by
        zify [hle]; ring
      rw [heq]; exact Nat.le_add_right _ _
    have hb3 : 26 * A * A ≤ 108 * ((m0 - e0 + 1) * (m0 - e0 + j)) := by
      have hj_sq : j ≤ j * j := Nat.le_mul_self j
      have h2e0z : (2 * e0 : ℤ) = (j * (j + 1) : ℤ) := by exact_mod_cast h2e0
      have h21 : 2 * (m0 - e0 + 1) = j * j - j + 2 := by
        have hm0' : m0 = j * j := rfl
        have h4' : e0 ≤ j * j := by simpa only [hm0'] using h4
        rw [hm0']; zify [h4', hj_sq]; linarith only [h2e0z]
      have h22 : 2 * (m0 - e0 + j) = j * (j + 1) := by
        have hm0' : m0 = j * j := rfl
        have h4' : e0 ≤ j * j := by simpa only [hm0'] using h4
        rw [hm0']; zify [h4']; linarith only [h2e0z]
      have h4p : 4 * ((m0 - e0 + 1) * (m0 - e0 + j)) = (j * j - j + 2) * A :=
        calc 4 * ((m0 - e0 + 1) * (m0 - e0 + j))
            = (2 * (m0 - e0 + 1)) * (2 * (m0 - e0 + j)) := by ring
          _ = (j * j - j + 2) * A := by rw [h21, h22]
      have hlin : 26 * A ≤ 27 * (j * j - j + 2) := by
        rcases (show ∃ d : ℕ, j = 53 + d from ⟨j - 53, by omega⟩) with ⟨d, rfl⟩
        have hsub : (53 + d) * (53 + d) - (53 + d) + 2 = (53 + d) * (52 + d) + 2 := by
          zify [Nat.le_mul_self (53 + d)]; ring
        rw [hsub]; dsimp [A]
        have heq : 27 * ((53 + d) * (52 + d) + 2) = 26 * ((53 + d) * (53 + d + 1)) + (d * d + 53 * d + 54) := by ring
        rw [heq]; exact Nat.le_add_right _ _
      calc 26 * A * A ≤ (27 * (j * j - j + 2)) * A := Nat.mul_le_mul_right _ hlin
        _ = 27 * ((j * j - j + 2) * A) := by ring
        _ = 27 * (4 * ((m0 - e0 + 1) * (m0 - e0 + j))) := by rw [← h4p]
        _ = 108 * ((m0 - e0 + 1) * (m0 - e0 + j)) := by ring
    have hb4 : 49 * A * A ≤ (7 * m0 + 1) * (7 * m0 + 14 * j + 7) := by
      have heq : (7 * m0 + 1) * (7 * m0 + 14 * j + 7) = 49 * A * A + (7 * j * j + 14 * j + 7) := by
        dsimp [m0, A]; ring
      rw [heq]; exact Nat.le_add_right _ _
    have hfac_sq : 3 ^ j * (7 ^ (j + 1) * P1 * P2) ^ 2 ≤ 2 ^ j * (Q1 * Q2) ^ 2 := by
      have hL1 : 1000 ^ (4 * j + 2) * (4 ^ (2 * j + 1) * P1 ^ 2) ≤ (2002 * A) ^ (4 * j + 2) := by
        calc _ ≤ 1000 ^ (4 * j + 2) * (2 * m0 + 2 * j + 2) ^ (4 * j + 2) := Nat.mul_le_mul_left _ hP1_sq
          _ = (1000 * (2 * m0 + 2 * j + 2)) ^ (4 * j + 2) := by rw [mul_pow]
          _ ≤ (2002 * A) ^ (4 * j + 2) := Nat.pow_le_pow_left hb1 _
      have hL2 : 4 ^ (13 * j + 6) * P2 ^ 2 ≤ (13 * A) ^ (26 * j + 12) :=
        hP2_sq.trans (Nat.pow_le_pow_left hb2 _)
      have hR1 : (26 * A * A) ^ j ≤ 108 ^ j * Q1 ^ 2 := by
        calc _ ≤ (108 * ((m0 - e0 + 1) * (m0 - e0 + j))) ^ j := Nat.pow_le_pow_left hb3 j
          _ = 108 ^ j * ((m0 - e0 + 1) * (m0 - e0 + j)) ^ j := by rw [mul_pow]
          _ ≤ 108 ^ j * Q1 ^ 2 := Nat.mul_le_mul_left _ hQ1_sq
      have hR2 : (49 * A * A) ^ (14 * j + 7) ≤ Q2 ^ 2 :=
        (Nat.pow_le_pow_left hb4 _).trans hQ2_sq
      exact prism_K_fac_sq j P1 P2 Q1 Q2 A (by dsimp [A]; positivity) hL1 hL2 hR1 hR2
    have hdom_sq : (126 * (j + 1)) ^ 2 * 2 ^ j ≤ 3 ^ j := prism_K_dom_sq j hj
    have hpref : (14 * m1) ^ (j + 1) ≤ (126 * (j + 1)) * (j + 2) * (14 * m0) ^ j := by
      have he9 := pow_succ_2a_le_9 j (by omega)
      have h14 : 14 * m1 ≤ 14 * (j + 1) * (j + 2) := by
        dsimp [m1]; rw [mul_assoc]; exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul_left (j + 1) (Nat.le_succ _))
      calc (14 * m1) ^ (j + 1) = (14 * m1) * (14 ^ j * (j + 1) ^ (2 * j)) := by
              dsimp [m1]; rw [pow_succ', mul_pow, show ((j + 1) * (j + 1)) ^ j = (j + 1) ^ (2 * j) by rw [← pow_two, ← pow_mul]]
        _ ≤ (14 * (j + 1) * (j + 2)) * (14 ^ j * (9 * j ^ (2 * j))) := Nat.mul_le_mul h14 (Nat.mul_le_mul_left _ he9)
        _ = (126 * (j + 1)) * (j + 2) * (14 * m0) ^ j := by
              dsimp [m0]; rw [mul_pow, show (j * j) ^ j = j ^ (2 * j) by rw [← pow_two, ← pow_mul]]; ring
    have hlin_comb : ((14 * m1) ^ (j + 1) * 7 ^ (j + 1) * P1 * P2) ≤
        ((14 * m0) ^ j * (j + 2)) * (Q1 * Q2) := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (Nat.zero_le _) ?_
      have hsq1 : (126 * (j + 1)) ^ 2 * (7 ^ (j + 1) * P1 * P2) ^ 2 ≤ (Q1 * Q2) ^ 2 := by
        refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < 3 ^ j)
        calc 3 ^ j * ((126 * (j + 1)) ^ 2 * (7 ^ (j + 1) * P1 * P2) ^ 2)
            = (126 * (j + 1)) ^ 2 * (3 ^ j * (7 ^ (j + 1) * P1 * P2) ^ 2) := by ring
          _ ≤ (126 * (j + 1)) ^ 2 * (2 ^ j * (Q1 * Q2) ^ 2) := Nat.mul_le_mul_left _ hfac_sq
          _ = ((126 * (j + 1)) ^ 2 * 2 ^ j) * (Q1 * Q2) ^ 2 := by ring
          _ ≤ 3 ^ j * (Q1 * Q2) ^ 2 := Nat.mul_le_mul_right _ hdom_sq
      have hlin := calc (14 * m1) ^ (j + 1) * (7 ^ (j + 1) * P1 * P2)
          ≤ ((126 * (j + 1)) * (j + 2) * (14 * m0) ^ j) * (7 ^ (j + 1) * P1 * P2) := Nat.mul_le_mul_right _ hpref
        _ = ((14 * m0) ^ j * (j + 2)) * ((126 * (j + 1)) * (7 ^ (j + 1) * P1 * P2)) := by ring
      calc ((14 * m1) ^ (j + 1) * 7 ^ (j + 1) * P1 * P2) ^ 2
          ≤ (((14 * m0) ^ j * (j + 2)) * ((126 * (j + 1)) * (7 ^ (j + 1) * P1 * P2))) ^ 2 :=
              Nat.pow_le_pow_left (by simpa [mul_assoc] using hlin) 2
        _ = ((14 * m0) ^ j * (j + 2)) ^ 2 * ((126 * (j + 1)) ^ 2 * (7 ^ (j + 1) * P1 * P2) ^ 2) := by ring
        _ ≤ ((14 * m0) ^ j * (j + 2)) ^ 2 * (Q1 * Q2) ^ 2 := Nat.mul_le_mul_left _ hsq1
        _ = (((14 * m0) ^ j * (j + 2)) * (Q1 * Q2)) ^ 2 := by ring
    refine lt_of_mul_lt_mul_right ?_ (Nat.zero_le ((7 * m0).choose e0 * (Q1 * Q2)))
    have hfac_j : Nat.factorial (j + 2) = (j + 2) * Nat.factorial (j + 1) := Nat.factorial_succ (j + 1)
    calc (20 * ((14 * m1) ^ (j + 1) * m1.choose e1 * 7 ^ e1)) * ((7 * m0).choose e0 * (Q1 * Q2))
        = 20 * ((14 * m1) ^ (j + 1) * 7 ^ (j + 1) * 7 ^ e0 * ((m1.choose e1 * (7 * m0).choose e0) * (Q1 * Q2))) := by
            rw [he_diff, pow_add]; ring
      _ = 20 * ((14 * m1) ^ (j + 1) * 7 ^ (j + 1) * 7 ^ e0 * ((m0.choose e0 * (7 * m1).choose e1) * (P1 * P2))) := by
            rw [hratio_eq]
      _ = (20 * (m0.choose e0 * 7 ^ e0 * (7 * m1).choose e1)) * ((14 * m1) ^ (j + 1) * 7 ^ (j + 1) * P1 * P2) := by ring
      _ ≤ (20 * (m0.choose e0 * 7 ^ e0 * (7 * m1).choose e1)) * (((14 * m0) ^ j * (j + 2)) * (Q1 * Q2)) :=
            Nat.mul_le_mul_left _ hlin_comb
      _ = (20 * ((14 * m0) ^ j * m0.choose e0 * 7 ^ e0)) * ((j + 2) * (7 * m1).choose e1 * (Q1 * Q2)) := by ring
      _ < (19 * (2 * Nat.factorial (j + 1) * (7 * m0).choose e0)) * ((j + 2) * (7 * m1).choose e1 * (Q1 * Q2)) :=
            Nat.mul_lt_mul_of_pos_right ih (by
              apply Nat.mul_pos (Nat.mul_pos (by omega) (Nat.choose_pos (by omega)))
              apply Nat.mul_pos <;> exact Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by omega))
      _ = (19 * (2 * Nat.factorial (j + 2) * (7 * m1).choose e1)) * ((7 * m0).choose e0 * (Q1 * Q2)) := by
            rw [hfac_j]; ring

/-- Exact binomial step for `r = 7`: `17 * C(7m, m) ≤ C(7(m+1), m+1)` for all `m ≥ 20`. -/
private lemma choose_7m_step (m : ℕ) (hm : 20 ≤ m) :
    17 * (7 * m).choose m ≤ (7 * (m + 1)).choose (m + 1) := by
  have hst : ∀ j : ℕ, (7 * m + j + 1).choose m * (6 * m + j + 1) = (7 * m + j).choose m * (7 * m + j + 1) := by
    intro j
    have hs1 := Nat.choose_symm (show m ≤ 7 * m + j by omega)
    have hs2 := Nat.choose_symm (show m ≤ 7 * m + j + 1 by omega)
    rw [show 7 * m + j - m = 6 * m + j by omega] at hs1
    rw [show 7 * m + j + 1 - m = 6 * m + j + 1 by omega] at hs2
    rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (7 * m + j) (6 * m + j); linarith
  have hlast : (7 * m + 7).choose (m + 1) * (m + 1) = (7 * m + 6).choose m * (7 * m + 7) := by
    have h := Nat.add_one_mul_choose_eq (7 * m + 6) m; linarith
  set D := (m + 1) * (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have h1 : (7 * (m + 1)).choose (m + 1) * D =
      (7 * m).choose m * ((7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) := by
    rw [show 7 * (m + 1) = 7 * m + 7 by ring]; dsimp [D]
    have s0 := hst 0; have s1 := hst 1; have s2 := hst 2
    have s3 := hst 3; have s4 := hst 4; have s5 := hst 5
    calc (7 * m + 7).choose (m + 1) * ((m + 1) * (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))
        = ((7 * m + 7).choose (m + 1) * (m + 1)) * (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by ring
      _ = ((7 * m + 6).choose m * (6 * m + 6)) * (7 * m + 7) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by rw [hlast]; ring
      _ = ((7 * m + 5).choose m * (6 * m + 5)) * (7 * m + 7) * (7 * m + 6) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by rw [s5]; ring
      _ = ((7 * m + 4).choose m * (6 * m + 4)) * (7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1) := by rw [s4]; ring
      _ = ((7 * m + 3).choose m * (6 * m + 3)) * (7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (6 * m + 2) * (6 * m + 1) := by rw [s3]; ring
      _ = ((7 * m + 2).choose m * (6 * m + 2)) * (7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (6 * m + 1) := by rw [s2]; ring
      _ = ((7 * m + 1).choose m * (6 * m + 1)) * (7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) := by rw [s1]; ring
      _ = _ := by rw [s0]; ring
  have hpoly : 17 * D ≤ (7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1) := by
    dsimp [D]
    rw [show 7 * m + 7 = 7 * (m + 1) by ring]
    have hp1 : 29 * (6 * m + 5) ≤ 25 * (7 * m + 5) := by omega
    have hp2 : 29 * (6 * m + 4) ≤ 25 * (7 * m + 4) := by omega
    have hp3 : 29 * (6 * m + 3) ≤ 25 * (7 * m + 3) := by omega
    have hp4 : 29 * (6 * m + 2) ≤ 25 * (7 * m + 2) := by omega
    have hp5 : 29 * (6 * m + 1) ≤ 25 * (7 * m + 1) := by omega
    have hp6 : 73 * (6 * m + 6) ≤ 63 * (7 * m + 6) := by omega
    have hmul : (29 ^ 5 * 73) * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) ≤
        (25 ^ 5 * 63) * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) := by
      calc _ = (73 * (6 * m + 6)) * (29 * (6 * m + 5)) * (29 * (6 * m + 4)) * (29 * (6 * m + 3)) * (29 * (6 * m + 2)) * (29 * (6 * m + 1)) := by ring
        _ ≤ (63 * (7 * m + 6)) * (25 * (7 * m + 5)) * (25 * (7 * m + 4)) * (25 * (7 * m + 3)) * (25 * (7 * m + 2)) * (25 * (7 * m + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp6 hp1) hp2) hp3) hp4) hp5
        _ = _ := by ring
    have hc : 17 * (25 ^ 5 * 63) ≤ 7 * (29 ^ 5 * 73) := by decide
    have hr : 17 * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)) ≤
        7 * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) :=
      Nat.le_of_mul_le_mul_left (by
        calc (29 ^ 5 * 73) * (17 * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1)))
            = 17 * ((29 ^ 5 * 73) * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by ring
          _ ≤ 17 * ((25 ^ 5 * 63) * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1))) := Nat.mul_le_mul_left _ hmul
          _ = (17 * (25 ^ 5 * 63)) * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) := by ring
          _ ≤ (7 * (29 ^ 5 * 73)) * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) := Nat.mul_le_mul_right _ hc
          _ = _ := by ring) (by decide)
    calc 17 * ((m + 1) * (6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))
        = (m + 1) * (17 * ((6 * m + 6) * (6 * m + 5) * (6 * m + 4) * (6 * m + 3) * (6 * m + 2) * (6 * m + 1))) := by ring
      _ ≤ (m + 1) * (7 * ((7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1))) :=
            Nat.mul_le_mul_left _ hr
      _ = (7 * (m + 1)) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1) := by ring
  exact Nat.le_of_mul_le_mul_right (by
    calc (17 * (7 * m).choose m) * D = (7 * m).choose m * (17 * D) := by ring
      _ ≤ (7 * m).choose m * ((7 * m + 7) * (7 * m + 6) * (7 * m + 5) * (7 * m + 4) * (7 * m + 3) * (7 * m + 2) * (7 * m + 1)) :=
            Nat.mul_le_mul_left _ hpoly
      _ = (7 * (m + 1)).choose (m + 1) * D := h1.symm) hDpos

/-- Instant bound for `H` + all `a^2` contractions of `graphPrism a` (`a ≥ 53`, `r = 7`). -/
private lemma prism_H_arith_ge_53 (a : ℕ) (ha : 53 ≤ a) :
    20 * ((a * a + 1) * (14 * (a * a)) ^ (2 * a - 1) * 7 ^ (a * a)) < 2 * (7 * (a * a)).choose (a * a) := by
  have hch_lb : ∀ m : ℕ, 20 ≤ m → 17 ^ (m - 20) ≤ (7 * m).choose m := fun m hm => by
    have hit : ∀ k : ℕ, 17 ^ k ≤ (7 * (20 + k)).choose (20 + k) := fun k => by
      induction k with
      | zero => exact Nat.succ_le_of_lt (Nat.choose_pos (by decide))
      | succ k ih =>
        have hst := choose_7m_step (20 + k) (by omega)
        have hmul := Nat.mul_le_mul_left 17 ih
        rw [show 17 ^ (k + 1) = 17 * 17 ^ k by rw [pow_succ']]
        exact hmul.trans (by simpa only [Nat.add_assoc] using hst)
    have h := hit (m - 20); rwa [show 20 + (m - 20) = m by omega] at h
  have hdom : ∀ j : ℕ, 53 ≤ j →
      10 * (j * j + 1) * (14 * (j * j)) ^ (2 * j - 1) * 7 ^ (j * j) < 17 ^ (j * j - 20) := by
    intro j hj; induction hj with
    | refl =>
      have h1 : 10 * (53 * 53 + 1) * (14 * (53 * 53)) ^ 105 * 7 ^ 20 < (2 ^ 195) ^ 9 := by decide +kernel
      have hstep_base : ∀ (A N : ℕ), A < 2 ^ N → 0 < N → A * 7 ^ N < 17 ^ N := fun A N hA hN =>
        calc A * 7 ^ N < 2 ^ N * 7 ^ N := Nat.mul_lt_mul_of_pos_right hA (Nat.pow_pos (by decide))
          _ = 14 ^ N := (mul_pow 2 7 N).symm
          _ < 17 ^ N := Nat.pow_lt_pow_left (by decide) (by omega)
      have hpow_le : ∀ (a b c : ℕ), a * b ≤ c → (2 ^ a) ^ b ≤ 2 ^ c := fun a b c h => by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) h
      have h1' : 10 * (53 * 53 + 1) * (14 * (53 * 53)) ^ 105 * 7 ^ 20 < 2 ^ 2789 :=
        lt_of_lt_of_le h1 (hpow_le 195 9 2789 (by decide))
      have hexp1 : 2 * 53 - 1 = 105 := by decide
      have hexp2 : 53 * 53 = 20 + 2789 := by decide
      have hexp3 : 53 * 53 - 20 = 2789 := by decide
      rw [hexp1, hexp3]
      calc 10 * (53 * 53 + 1) * (14 * (53 * 53)) ^ 105 * 7 ^ (53 * 53)
          = (10 * (53 * 53 + 1) * (14 * (53 * 53)) ^ 105 * 7 ^ 20) * 7 ^ 2789 := by
              rw [hexp2, pow_add]; simp only [mul_assoc]
        _ < 17 ^ 2789 := hstep_base _ 2789 h1' (by decide)
    | @step k hk ih =>
      have hk' : 53 ≤ k := hk
      have he81 : ((k + 1) * (k + 1)) ^ (2 * k - 1) ≤ 81 * (k * k) ^ (2 * k - 1) := by
        have h9 := pow_succ_2a_le_9 k (by omega)
        calc ((k + 1) * (k + 1)) ^ (2 * k - 1) = (k + 1) ^ (4 * k - 2) := by
                rw [← pow_two, ← pow_mul]; congr 1; omega
          _ ≤ 81 * k ^ (4 * k - 2) := by
                have h9sq : (k + 1) ^ (4 * k) ≤ 81 * k ^ (4 * k) := by
                  have := Nat.pow_le_pow_left h9 2
                  rw [← pow_mul, mul_pow, ← pow_mul] at this
                  simpa [show 2 * k * 2 = 4 * k by ring] using this
                have h1 : (k + 1) ^ (4 * k - 2) * k ^ 2 ≤ (k + 1) ^ (4 * k - 2) * (k + 1) ^ 2 :=
                  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
                have h2 : (k + 1) ^ (4 * k - 2) * (k + 1) ^ 2 = (k + 1) ^ (4 * k) := by
                  rw [← pow_add, show (4 * k - 2) + 2 = 4 * k by omega]
                have h3 : k ^ (4 * k) = k ^ (4 * k - 2) * k ^ 2 := by
                  rw [← pow_add, show (4 * k - 2) + 2 = 4 * k by omega]
                have hmul_k : (k + 1) ^ (4 * k - 2) * k ^ 2 ≤ (81 * k ^ (4 * k - 2)) * k ^ 2 := by
                  calc (k + 1) ^ (4 * k - 2) * k ^ 2 ≤ (k + 1) ^ (4 * k - 2) * (k + 1) ^ 2 := h1
                    _ = (k + 1) ^ (4 * k) := h2
                    _ ≤ 81 * k ^ (4 * k) := h9sq
                    _ = (81 * k ^ (4 * k - 2)) * k ^ 2 := by rw [h3]; ring
                exact Nat.le_of_mul_le_mul_right hmul_k (by positivity)
          _ = 81 * (k * k) ^ (2 * k - 1) := by rw [← pow_two, ← pow_mul]; congr 2; omega
      have hlin : (k + 1) * (k + 1) + 1 ≤ 2 * (k * k + 1) := by nlinarith
      have htail : 162 * (14 * ((k + 1) * (k + 1))) ^ 2 * 7 ^ (2 * k + 1) ≤ 17 ^ (2 * k + 1) := by
        have h2 : 162 * (14 * ((k + 1) * (k + 1))) ^ 2 ≤ 2 ^ (2 * k + 1) := by
          have hd : ∀ q : ℕ, 53 ≤ q → 162 * (14 * ((q + 1) * (q + 1))) ^ 2 ≤ 2 ^ (2 * q + 1) := fun q hq => by
            induction hq with
            | refl => decide +kernel
            | @step q hqle ihq =>
              have hq' : 53 ≤ q := hqle
              have h4 : (q + 2) ^ 4 ≤ 4 * (q + 1) ^ 4 := by
                have := Nat.pow_le_pow_left (show 10 * (q + 2) ≤ 11 * (q + 1) by omega) 4
                rw [mul_pow, mul_pow] at this; nlinarith
              calc 162 * (14 * ((q + 2) * (q + 2))) ^ 2 = 162 * 196 * (q + 2) ^ 4 := by ring
                _ ≤ 162 * 196 * (4 * (q + 1) ^ 4) := Nat.mul_le_mul_left _ h4
                _ = 4 * (162 * (14 * ((q + 1) * (q + 1))) ^ 2) := by ring
                _ ≤ 4 * 2 ^ (2 * q + 1) := Nat.mul_le_mul_left _ ihq
                _ = 2 ^ (2 * (q + 1) + 1) := by ring
          exact hd k hk
        calc _ ≤ 2 ^ (2 * k + 1) * 7 ^ (2 * k + 1) := Nat.mul_le_mul_right _ h2
          _ = 14 ^ (2 * k + 1) := (mul_pow 2 7 _).symm
          _ ≤ 17 ^ (2 * k + 1) := Nat.pow_le_pow_left (by decide) _
      calc 10 * ((k + 1) * (k + 1) + 1) * (14 * ((k + 1) * (k + 1))) ^ (2 * (k + 1) - 1) * 7 ^ ((k + 1) * (k + 1))
          = (10 * ((k + 1) * (k + 1) + 1) * (14 ^ (2 * k - 1) * ((k + 1) * (k + 1)) ^ (2 * k - 1)) * 7 ^ (k * k)) *
              ((14 * ((k + 1) * (k + 1))) ^ 2 * 7 ^ (2 * k + 1)) := by
              rw [show 2 * (k + 1) - 1 = (2 * k - 1) + 2 by omega, pow_add, mul_pow,
                  show (k + 1) * (k + 1) = k * k + (2 * k + 1) by ring, pow_add]; ring
        _ ≤ (10 * (2 * (k * k + 1)) * (14 ^ (2 * k - 1) * (81 * (k * k) ^ (2 * k - 1))) * 7 ^ (k * k)) *
              ((14 * ((k + 1) * (k + 1))) ^ 2 * 7 ^ (2 * k + 1)) := by
              apply Nat.mul_le_mul_right
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ hlin) (Nat.mul_le_mul_left _ he81))
        _ = (10 * (k * k + 1) * (14 * (k * k)) ^ (2 * k - 1) * 7 ^ (k * k)) *
              (162 * (14 * ((k + 1) * (k + 1))) ^ 2 * 7 ^ (2 * k + 1)) := by rw [mul_pow]; ring
        _ < 17 ^ (k * k - 20) * (162 * (14 * ((k + 1) * (k + 1))) ^ 2 * 7 ^ (2 * k + 1)) :=
              Nat.mul_lt_mul_of_pos_right ih (by positivity)
        _ ≤ 17 ^ (k * k - 20) * 17 ^ (2 * k + 1) := Nat.mul_le_mul_left _ htail
        _ = 17 ^ ((k + 1) * (k + 1) - 20) := by
              have hsub : k * k - 20 + (2 * k + 1) = (k + 1) * (k + 1) - 20 := by
                zify [show 20 ≤ k * k by nlinarith, show 20 ≤ (k + 1) * (k + 1) by nlinarith]; ring
              rw [← pow_add, hsub]
  have h1 := hdom a ha
  have h2 := hch_lb (a * a) (by nlinarith)
  linarith

/-- **Extension 3b — Universal Prism Disproof (`a ≥ 53`, `v = 2a ≥ 106`)**. -/
theorem not_hasBalancedRainbowProperty_prism_ge_53 (a : ℕ) (ha : 53 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  let H := graphPrism a
  set m := a * a with hm_def
  have hE : H.edgeFinset.card = m := card_edges_graphPrism a
  have hm_pos : 1 ≤ m := by nlinarith
  have hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism a u).symm
  classical
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition 7 m)
  have hPpos := card_balancedCyclicPartitions_pos hm_pos (by decide : 1 ≤ 7)
  let K := (⊤ : SimpleGraph (Fin (a + 1)))
  have hEK : K.edgeFinset.card = a * (a + 1) / 2 := by
    have hh := K.sum_degrees_eq_twice_card_edges
    have hd : ∀ u : Fin (a + 1), K.degree u = a := fun u => by
      rw [SimpleGraph.degree]
      have hs : K.neighborFinset u = Finset.univ.erase u := by
        ext w; simp [K]
      rw [hs, Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]; omega
    simp_rw [hd, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
    have : 2 * K.edgeFinset.card = a * (a + 1) := by linarith
    omega
  have heK_le : a * (a + 1) / 2 ≤ m := by
    have : 2 * (a * (a + 1) / 2) = a * (a + 1) := Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
    nlinarith
  have hΔK : ∃ u : Fin (a + 1), 2 ≤ (K.neighborFinset u).card := ⟨⟨0, by omega⟩, by
    have : K.neighborFinset ⟨0, by omega⟩ = Finset.univ.erase ⟨0, by omega⟩ := by
      ext w; simp only [K, SimpleGraph.mem_neighborFinset, SimpleGraph.top_adj, mem_erase, mem_univ, and_true, ne_comm]
    rw [this, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega⟩
  let BadK := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition 7 m π, HasRainbow (cyclicColoring hm_pos π hπ) K)
  let AutK : Finset (Equiv.Perm (Fin (a + 1))) := Finset.univ
  have heK_pos : 1 ≤ a * (a + 1) / 2 := by
    have := Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd; nlinarith
  have hbK := card_badParts_cyclic_le' hm_pos (by decide : 1 ≤ 7) heK_pos heK_le
    K ⟨0, by omega⟩ hEK hΔK AutK (fun σ _ u w => σ.injective.ne_iff)
  have hAutK : AutK.card = Nat.factorial (a + 1) := by simp [AutK, Fintype.card_perm]
  rw [hAutK] at hbK
  have hbadK_lt : 20 * BadK.card < 19 * Parts.card := by
    have hIdK : (Idist0 (r := 7) (m := m) K ⟨0, by omega⟩).card ≤ (14 * m) ^ a := by
      simpa [show 2 * 7 * m = 14 * m by ring] using card_Idist0_le_pow (r := 7) (m := m) K ⟨0, by omega⟩
    have hmul : (20 * BadK.card) * (2 * Nat.factorial (a + 1) * (7 * m).choose (a * (a + 1) / 2)) <
        (19 * Parts.card) * (2 * Nat.factorial (a + 1) * (7 * m).choose (a * (a + 1) / 2)) := by
      calc _ = 20 * (BadK.card * (2 * Nat.factorial (a + 1) * (7 * m).choose (a * (a + 1) / 2))) := by ring
        _ ≤ 20 * (Parts.card * ((14 * m) ^ a * m.choose (a * (a + 1) / 2) * 7 ^ (a * (a + 1) / 2))) :=
              Nat.mul_le_mul_left _ (hbK.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hIdK))))
        _ = Parts.card * (20 * ((14 * m) ^ a * m.choose (a * (a + 1) / 2) * 7 ^ (a * (a + 1) / 2))) := by ring
        _ < Parts.card * (19 * (2 * Nat.factorial (a + 1) * (7 * m).choose (a * (a + 1) / 2))) :=
              Nat.mul_lt_mul_of_pos_left (prism_K_arith_ge_53 a ha) hPpos
        _ = _ := by ring
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  let heq0 : 2 * a = (2 * a - 1) + 1 := by omega
  let BadH := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition 7 m π, HasRainbow (cyclicColoring hm_pos π hπ) H)
  let TFE := H.edgeFinset.filter (fun e => ∀ z : Fin (2 * a), ¬ (H.Adj e.out.1 z ∧ H.Adj e.out.2 z))
  let badE (e : Sym2 (Fin (2 * a))) : Finset (Fin (7 * m) → Fin m) :=
    if he : e ∈ TFE then
      let u₀ := e.out.1; let v₀ := e.out.2
      have hne : u₀ ≠ v₀ := H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ (mem_filter.mp he).1))
      @Finset.filter _ (fun π => ∃ hπ : IsBalancedCyclicPartition 7 m π,
        HasRainbow (cyclicColoring hm_pos π hπ) (contractEdge (heq0 ▸ H) (heq0 ▸ u₀) (heq0 ▸ v₀) (castFin_ne heq0 hne)))
        (Classical.decPred _) Parts
    else ∅
  let BadRest := BadH ∪ TFE.biUnion badE
  have htot := card_badRest_dirac_le (by omega : 19 ≤ a) (by decide : 1 ≤ 7) hm_pos H hdeg hE
  have hbadRest_lt : 20 * BadRest.card < Parts.card := by
    have hmul : (20 * BadRest.card) * (2 * (7 * m).choose m) < Parts.card * (2 * (7 * m).choose m) := by
      calc _ = 20 * (BadRest.card * (2 * (7 * m).choose m)) := by ring
        _ ≤ 20 * (Parts.card * ((m + 1) * (2 * 7 * m) ^ (2 * a - 1) * 7 ^ m)) := Nat.mul_le_mul_left _ htot
        _ = Parts.card * (20 * ((m + 1) * (14 * m) ^ (2 * a - 1) * 7 ^ m)) := by rw [show 2 * 7 * m = 14 * m by ring]; ring
        _ < Parts.card * (2 * (7 * m).choose m) := Nat.mul_lt_mul_of_pos_left (prism_H_arith_ge_53 a ha) hPpos
    exact lt_of_mul_lt_mul_right hmul (Nat.zero_le _)
  let AllBad := BadK ∪ BadRest
  have hlt : AllBad.card < Parts.card := by
    have hu : AllBad.card ≤ BadK.card + BadRest.card := Finset.card_union_le BadK BadRest
    omega
  have hsub : AllBad ⊆ Parts := Finset.union_subset (Finset.filter_subset _ _)
    (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.biUnion_subset.mpr fun e he => by
        dsimp only [badE]; rw [dif_pos he]
        exact fun _ h => ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp h).1))
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ AllBad).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  let c₀ := cyclicColoring hm_pos π hπb
  have h1 : ¬ HasRainbow c₀ H := fun hr => hπnB (mem_union_right _ (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, hr⟩)))
  have h2 : ¬ HasRainbow c₀ K := fun hr => hπnB (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, hr⟩))
  have h3 : ∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
      H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
      ∀ (heq : 2 * a = (2 * a - 1) + 1),
        ¬ HasRainbow c₀ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne)) := by
    intro u₀ v₀ hne hadj htf heq hr'
    have he_mem : s(u₀, v₀) ∈ TFE := mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun z => by
      rcases Sym2.eq_iff.mp (show s(s(u₀, v₀).out.1, s(u₀, v₀).out.2) = s(u₀, v₀) from Quot.out_eq _) with ⟨x, y⟩ | ⟨x, y⟩
      · rw [x, y]; exact htf z
      · rw [x, y, and_comm]; exact htf z⟩
    apply hπnB; apply mem_union_right; apply mem_union_right; refine mem_biUnion.mpr ⟨s(u₀, v₀), he_mem, ?_⟩
    dsimp only [badE]; rw [dif_pos he_mem]
    refine (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hπP, hπb, ?_⟩
    have hmatch : ∀ (n k : ℕ) (hk : n = k + 1) (G : SimpleGraph (Fin n))
        (u v w1 w2 : Fin n) (huv : u ≠ v) (hw : w1 ≠ w2),
        s(w1, w2) = s(u, v) →
        HasRainbow c₀ (contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne hk huv)) →
        HasRainbow c₀ (contractEdge (hk ▸ G) (hk ▸ w1) (hk ▸ w2) (castFin_ne hk hw)) := by
      intro n k hk G u v w1 w2 huv hw hs hrc; subst hk
      rcases Sym2.eq_iff.mp hs with ⟨a1, b1⟩ | ⟨a1, b1⟩
      · subst a1; subst b1; exact hrc
      · subst a1; subst b1; exact hasRainbow_contractEdge_swap _ G w2 w1 hw.symm hrc
    exact hmatch (2 * a) (2 * a - 1) heq0 H u₀ v₀ s(u₀, v₀).out.1 s(u₀, v₀).out.2 hne
      (H.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (Quot.out_eq s(u₀, v₀) ▸ (mem_filter.mp he_mem).1)))
      (Quot.out_eq s(u₀, v₀)) hr'
  have hord : 2 * 7 * m + 1 = H.edgeFinset.card * 14 + 1 := by rw [hE]; ring
  have hcast : ∀ (n m' m'' : ℕ) (hn : n = m'' * 14 + 1) (hm' : m' = m'') (c : BalancedColoring n m' 14),
      ¬ HasRainbow c H → ¬ HasRainbow c K →
      (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
        H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
        ∀ (heq : 2 * a = (2 * a - 1) + 1),
          ¬ HasRainbow c (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) →
      ∃ c₁ : BalancedColoring (m'' * 14 + 1) m'' 14,
        ¬ HasRainbow c₁ H ∧ ¬ HasRainbow c₁ K ∧
        (∀ (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀),
          H.Adj u₀ v₀ → (∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z)) →
          ∀ (heq : 2 * a = (2 * a - 1) + 1),
            ¬ HasRainbow c₁ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne heq hne))) := by
    intro n m' m'' hn hm' c ha1 ha2 ha3; subst hm'; subst hn; exact ⟨c, ha1, ha2, ha3⟩
  rcases hcast (2 * 7 * m + 1) m H.edgeFinset.card hord hE.symm c₀ h1 h2 h3 with
    ⟨c₁, hc1, hc2, hc3⟩
  exact not_hasBalancedRainbowProperty_of_prism_base (by omega) (by decide) c₁ hc1 hc2 hc3

/-- **Extension 3 — Exception-Free Universal Dirac Boundary Disproof (`v ≥ 106`)**:
For EVERY `v ≥ 106` and EVERY simple graph `H` on `v` vertices with `δ(H) ≥ v / 2`
(ZERO exceptions — prisms included!), `H` does NOT satisfy the balanced rainbow property (`#811`)! -/
theorem not_hasBalancedRainbowProperty_dirac_boundary_ge_106 {v : ℕ} (hv : 106 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin v, v ≤ 2 * H.degree u) :
    ¬ HasBalancedRainbowProperty H := by
  by_cases hp : IsPrism H
  · rcases hp with ⟨a, e, hiso⟩
    have hv_eq : v = 2 * a := by
      have := Fintype.card_congr e; simp only [Fintype.card_fin] at this; exact this
    have ha : 53 ≤ a := by omega
    rw [hasBalancedRainbowProperty_of_iso H (graphPrism a) e hiso]
    exact not_hasBalancedRainbowProperty_prism_ge_53 a ha
  · exact not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_38 (by omega) H hdeg hp

end DiracBoundary

end Erdos811.TheoryOf811Ext

