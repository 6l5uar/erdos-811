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
# Theory of Every 811 — Pure-Kernel Lean 4.33.1 Formalization

Integrated pure-kernel `Erdos811` module, zero `sorry`, zero `native_decide`,
zero `maxHeartbeats`, zero `maxRecDepth`, zero custom axioms.
Imports `Erdos811.Core` and `Erdos811.Negative` (read-only).

## Sections
1. **Sharp Dirac 2-Bootstrap Percolation** (`isTwoPercolating_of_dirac`)
2. **Universal `𝔽_2^d` Triangle-Decomposable Projective Holes**
   (`f2XorColoring`, `triangleXorZero_f2XorColoring`, `triangleXorZero_lexProd`,
    `xor_all_nonzero_eq_zero`, `noRainbow_of_triangleXorZero_triDecomp`,
    `not_hasBalancedRainbowProperty_of_f2_tri_decomp`)
3. **`K_{a,b}` Quotient Lexicographic Amplification**
   (`graphKab`, `graphKabContract`, `isTwoPercolating_graphKabContract`,
    `noRainbow_lexProd_graphKab`, `not_hasBalancedRainbowProperty_of_Kab_base`)
4. **Generalized Multi-Graph Odd `D_N` Cyclic `r`-Partition Theorem (arbitrary `e ≤ m`)**
   (`card_badParts_cyclic_le`, `exists_rainbow_free_cyclic_sub_of_bound`,
    `exists_rainbow_free_cyclic_two_of_bound`, `card_Idist0_le_pow`)
5. **Universal Dirac `v ≥ 34` Disproof Theorem**
   (`choose_5m_step`, `dirac_arith_base_34`, `dirac_arith_base_35`, `dirac_arith_all`,
    `not_hasBalancedRainbowProperty_of_dirac_ge_34`)
6. **Universal Bipartite Disproof `∀ a ≥ 12, ¬ HasBalancedRainbowProperty (graphKab a a)`**
   (`not_hasBalancedRainbowProperty_Kaa_ge_13`, `not_hasBalancedRainbowProperty_K12_12`,
    `not_hasBalancedRainbowProperty_Kaa_ge_12`)
-/

namespace Erdos811.TheoryOf811

open Finset SimpleGraph Erdos811

/-! ### Section 1: Sharp Dirac 2-Bootstrap Percolation (Theorem 4a) -/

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

/-! ### Section 2: Universal `𝔽_2^d` Triangle-Decomposable Projective Holes (Theorem 5) -/

/-- Property that every rainbow triangle in a `(2^d - 1)`-coloring has XOR-sum `0`
(identifying colors `col : Fin (2^d - 1)` with nonzero vectors `col.val + 1 ∈ {1, ..., 2^d - 1}`). -/
def TriangleXorZero {n d t : ℕ} (c : BalancedColoring n (2 ^ d - 1) t) : Prop :=
  ∀ u v w : Fin n,
    c.color u v ≠ c.color v w → c.color v w ≠ c.color u w → c.color u v ≠ c.color u w →
    ((c.color u v).val + 1) ^^^ ((c.color v w).val + 1) ^^^ ((c.color u w).val + 1) = 0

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

/-- `f2XorColoring d hd` satisfies `TriangleXorZero`! -/
theorem triangleXorZero_f2XorColoring (d : ℕ) (hd : 2 ≤ d) :
    TriangleXorZero (f2XorColoring d hd) := by
  intro u v w h12 h23 h13
  have huv' : u.val ≠ v.val := fun e => h23 (by rw [show u = v from Fin.ext e])
  have hvw' : v.val ≠ w.val := fun e => h13 (by rw [show v = w from Fin.ext e])
  have huw' : u.val ≠ w.val := fun e => h12 (by rw [show u = w from Fin.ext e, (f2XorColoring d hd).symm])
  have hval : ∀ x y : Fin (2 ^ d), x.val ≠ y.val →
      ((f2XorColoring d hd).color x y).val + 1 = x.val ^^^ y.val := fun x y hxy => by
    dsimp [f2XorColoring, f2ColorFn]; rw [dif_pos hxy]
    have hpos : 0 < x.val ^^^ y.val := Nat.pos_of_ne_zero fun hz => hxy ((nat_xor_eq_zero_iff _ _).mp hz)
    dsimp; omega
  rw [hval u v huv', hval v w hvw', hval u w huw']
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.zero_testBit]
  cases Nat.testBit u.val i <;> cases Nat.testBit v.val i <;> cases Nat.testBit w.val i <;> rfl

/-- `TriangleXorZero` is closed under lexicographic product `lexProd`! -/
theorem triangleXorZero_lexProd {n₁ n₂ d t₁ t₂ : ℕ}
    (c₁ : BalancedColoring n₁ (2 ^ d - 1) t₁) (c₂ : BalancedColoring n₂ (2 ^ d - 1) t₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (h₁ : TriangleXorZero c₁) (h₂ : TriangleXorZero c₂) :
    TriangleXorZero (c₁.lexProd c₂ hn₁ hn₂) := by
  intro u v w h12 h23 h13
  let qu : Fin n₁ := ⟨u.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ u.isLt)⟩
  let qv : Fin n₁ := ⟨v.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ v.isLt)⟩
  let qw : Fin n₁ := ⟨w.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ w.isLt)⟩
  let ru : Fin n₂ := ⟨u.val % n₂, Nat.mod_lt u.val hn₂⟩
  let rv : Fin n₂ := ⟨v.val % n₂, Nat.mod_lt v.val hn₂⟩
  let rw' : Fin n₂ := ⟨w.val % n₂, Nat.mod_lt w.val hn₂⟩
  have hcol : ∀ (x y : Fin (n₁ * n₂)),
      (c₁.lexProd c₂ hn₁ hn₂).color x y =
      if (⟨x.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ x.isLt)⟩ : Fin n₁) =
         ⟨y.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ y.isLt)⟩
      then c₂.color ⟨x.val % n₂, Nat.mod_lt x.val hn₂⟩ ⟨y.val % n₂, Nat.mod_lt y.val hn₂⟩
      else c₁.color ⟨x.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ x.isLt)⟩
                    ⟨y.val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₁ n₂ ▸ y.isLt)⟩ :=
    fun _ _ => rfl
  simp only [hcol] at h12 h23 h13 ⊢
  change (if qu = qv then c₂.color ru rv else c₁.color qu qv) ≠
         (if qv = qw then c₂.color rv rw' else c₁.color qv qw) at h12
  change (if qv = qw then c₂.color rv rw' else c₁.color qv qw) ≠
         (if qu = qw then c₂.color ru rw' else c₁.color qu qw) at h23
  change (if qu = qv then c₂.color ru rv else c₁.color qu qv) ≠
         (if qu = qw then c₂.color ru rw' else c₁.color qu qw) at h13
  change ((if qu = qv then c₂.color ru rv else c₁.color qu qv).val + 1) ^^^
         ((if qv = qw then c₂.color rv rw' else c₁.color qv qw).val + 1) ^^^
         ((if qu = qw then c₂.color ru rw' else c₁.color qu qw).val + 1) = 0
  by_cases e12 : qu = qv <;> by_cases e23 : qv = qw
  · have e13 : qu = qw := e12.trans e23
    simp only [if_pos e12, if_pos e23, if_pos e13] at h12 h23 h13 ⊢
    exact h₂ ru rv rw' h12 h23 h13
  · have e13 : qu ≠ qw := fun h => e23 (e12.symm.trans h)
    exfalso; apply h23
    simp only [if_neg e23, e12]
  · have e13 : qu ≠ qw := fun h => e12 (h.trans e23.symm)
    exfalso; apply h13
    simp only [if_neg e13, e23]
  · by_cases e13 : qu = qw
    · exfalso; apply h12
      simp only [if_neg e23, if_neg (Ne.symm e23), e13, c₁.symm]
    · simp only [if_neg e12, if_neg e23, if_neg e13] at h12 h23 h13 ⊢
      exact h₁ qu qv qw h12 h23 h13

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

/-- A finite triangle decomposition of a simple graph `C`: a list of triangles `(a, b, c)`
whose edge triples are pairwise disjoint and cover `C.edgeFinset`. -/
structure TriangleDecomposition {k : ℕ} (C : SimpleGraph (Fin k)) [DecidableRel C.Adj] where
  tris : List (Fin k × Fin k × Fin k)
  adj_ab : ∀ t ∈ tris, C.Adj t.1 t.2.1
  adj_bc : ∀ t ∈ tris, C.Adj t.2.1 t.2.2
  adj_ac : ∀ t ∈ tris, C.Adj t.1 t.2.2
  disj : tris.Pairwise (fun t₁ t₂ =>
    Disjoint ({s(t₁.1, t₁.2.1), s(t₁.2.1, t₁.2.2), s(t₁.1, t₁.2.2)} : Finset (Sym2 (Fin k)))
             ({s(t₂.1, t₂.2.1), s(t₂.2.1, t₂.2.2), s(t₂.1, t₂.2.2)} : Finset (Sym2 (Fin k))))
  cover : ∀ e ∈ C.edgeFinset, ∃ t ∈ tris,
    e ∈ ({s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)} : Finset (Sym2 (Fin k)))

/-- In ANY `BalancedColoring n (2^d - 1) t` with `TriangleXorZero`, any triangle-decomposable
graph `C` with `2^d - 2` edges has NO rainbow copy! -/
theorem noRainbow_of_triangleXorZero_triDecomp {n d t k : ℕ} (hd : 2 ≤ d)
    (c : BalancedColoring n (2 ^ d - 1) t) (hxor : TriangleXorZero c)
    (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (td : TriangleDecomposition C) (hcard : C.edgeFinset.card = 2 ^ d - 2) :
    ¬ HasRainbow c C := by
  rintro ⟨f, hrain⟩
  let edgeCol : Sym2 (Fin k) → ℕ :=
    Sym2.lift ⟨fun u v => (c.color (f u) (f v)).val + 1, fun u v => by dsimp only; rw [c.symm]⟩
  -- Step 1: XOR over C.edgeFinset is 0 (because each triangle contributes 0)
  have hfold_list : ∀ (ls : List (Fin k × Fin k × Fin k)),
      (∀ tr ∈ ls, C.Adj tr.1 tr.2.1 ∧ C.Adj tr.2.1 tr.2.2 ∧ C.Adj tr.1 tr.2.2) →
      ls.Pairwise (fun t₁ t₂ =>
        Disjoint ({s(t₁.1, t₁.2.1), s(t₁.2.1, t₁.2.2), s(t₁.1, t₁.2.2)} : Finset (Sym2 (Fin k)))
                 ({s(t₂.1, t₂.2.1), s(t₂.2.1, t₂.2.2), s(t₂.1, t₂.2.2)} : Finset (Sym2 (Fin k)))) →
      (ls.foldr (fun tr acc => ({s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅).fold
        natXor 0 edgeCol = 0 := by
    intro ls
    induction ls with
    | nil => intro _ _; simp
    | cons tr rest ih =>
      intro hadj hpw
      rcases List.pairwise_cons.mp hpw with ⟨hdisj_hd, hpw_rest⟩
      rcases hadj tr (by simp) with ⟨hab, hbc, hac⟩
      let E1 : Finset (Sym2 (Fin k)) := {s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)}
      let E2 := rest.foldr (fun tr acc => ({s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅
      have hdisj : Disjoint E1 E2 := by
        rw [Finset.disjoint_left]; intro e he1 he2
        have hmem_rest : ∀ (rs : List (Fin k × Fin k × Fin k)),
            (∀ r ∈ rs, Disjoint E1 ({s(r.1, r.2.1), s(r.2.1, r.2.2), s(r.1, r.2.2)} : Finset (Sym2 (Fin k)))) →
            e ∈ rs.foldr (fun tr acc => ({s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅ →
            False := by
          intro rs; induction rs with
          | nil => intro _ h; simp at h
          | cons r rs' ihr =>
            intro hd' h
            simp only [List.foldr_cons, mem_union] at h
            rcases h with h1 | h2
            · exact Finset.disjoint_left.mp (hd' r (by simp)) he1 h1
            · exact ihr (fun r' hr' => hd' r' (by simp [hr'])) h2
        exact hmem_rest rest hdisj_hd he2
      have hfold_E1 : E1.fold natXor 0 edgeCol = 0 := by
        have n12 : s(tr.1, tr.2.1) ≠ s(tr.2.1, tr.2.2) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact C.ne_of_adj hab e1
          · exact C.ne_of_adj hac e1
        have n13 : s(tr.1, tr.2.1) ≠ s(tr.1, tr.2.2) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨_, e2⟩ | ⟨e1, _⟩
          · exact C.ne_of_adj hbc e2
          · exact C.ne_of_adj hac e1
        have n23 : s(tr.2.1, tr.2.2) ≠ s(tr.1, tr.2.2) := fun h => by
          rcases Sym2.eq_iff.mp h with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact C.ne_of_adj hab e1.symm
          · exact C.ne_of_adj hbc e1
        have hc12 : c.color (f tr.1) (f tr.2.1) ≠ c.color (f tr.2.1) (f tr.2.2) := fun h => n12 (hrain hab hbc h)
        have hc23 : c.color (f tr.2.1) (f tr.2.2) ≠ c.color (f tr.1) (f tr.2.2) := fun h => n23 (hrain hbc hac h)
        have hc13 : c.color (f tr.1) (f tr.2.1) ≠ c.color (f tr.1) (f tr.2.2) := fun h => n13 (hrain hab hac h)
        dsimp only [E1]
        rw [Finset.fold_insert (by simp [n12, n13]),
            Finset.fold_insert (by simp [n23]),
            Finset.fold_singleton]
        dsimp only [natXor, edgeCol, Sym2.lift_mk]
        rw [Nat.xor_zero, ← Nat.xor_assoc]
        exact hxor (f tr.1) (f tr.2.1) (f tr.2.2) hc12 hc23 hc13
      have hfold_E2 : E2.fold natXor 0 edgeCol = 0 :=
        ih (fun r hr => hadj r (by simp [hr])) hpw_rest
      have hfold_union_zero : ∀ (A B : Finset (Sym2 (Fin k))),
          Disjoint A B → B.fold natXor 0 edgeCol = 0 →
          (A ∪ B).fold natXor 0 edgeCol = A.fold natXor 0 edgeCol := by
        intro A B hAB hB0
        induction A using Finset.induction_on with
        | empty => simpa using hB0
        | @insert x s hxs ihA =>
          have hdisj' : Disjoint s B := Disjoint.mono_left (Finset.subset_insert _ _) hAB
          have hxB : x ∉ B := fun h => Finset.disjoint_left.mp hAB (Finset.mem_insert_self x s) h
          rw [Finset.insert_union, Finset.fold_insert (by simp [hxs, hxB]),
              Finset.fold_insert hxs, ihA hdisj']
      simp only [List.foldr_cons]
      change (E1 ∪ E2).fold natXor 0 edgeCol = 0
      rw [hfold_union_zero E1 E2 hdisj hfold_E2, hfold_E1]
  have hcover_eq : td.tris.foldr (fun tr acc => ({s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅ =
      C.edgeFinset := by
    ext e; constructor
    · intro he
      have hsub : ∀ (ls : List (Fin k × Fin k × Fin k)),
          (∀ tr ∈ ls, C.Adj tr.1 tr.2.1 ∧ C.Adj tr.2.1 tr.2.2 ∧ C.Adj tr.1 tr.2.2) →
          e ∈ ls.foldr (fun tr acc => ({s(tr.1, tr.2.1), s(tr.2.1, tr.2.2), s(tr.1, tr.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅ →
          e ∈ C.edgeFinset := by
        intro ls; induction ls with
        | nil => intro _ h; simp at h
        | cons tr rest ihr =>
          intro ha h; simp only [List.foldr_cons, mem_union, mem_insert, mem_singleton] at h
          rcases h with ((rfl | rfl | rfl) | h2)
          · exact C.mem_edgeFinset.mpr (ha tr (by simp)).1
          · exact C.mem_edgeFinset.mpr (ha tr (by simp)).2.1
          · exact C.mem_edgeFinset.mpr (ha tr (by simp)).2.2
          · exact ihr (fun r hr => ha r (by simp [hr])) h2
      exact hsub td.tris (fun tr htr => ⟨td.adj_ab tr htr, td.adj_bc tr htr, td.adj_ac tr htr⟩) he
    · intro he
      rcases td.cover e he with ⟨tr, htr, hmem⟩
      have hin : ∀ (ls : List (Fin k × Fin k × Fin k)), tr ∈ ls →
          e ∈ ls.foldr (fun t acc => ({s(t.1, t.2.1), s(t.2.1, t.2.2), s(t.1, t.2.2)} : Finset (Sym2 (Fin k))) ∪ acc) ∅ := by
        intro ls; induction ls with
        | nil => intro h; cases h
        | cons t rest ihr =>
          intro h; simp only [List.foldr_cons, mem_union]
          rcases List.mem_cons.mp h with rfl | hr
          · exact Or.inl hmem
          · exact Or.inr (ihr hr)
      exact hin td.tris htr
  have hC_xor0 : C.edgeFinset.fold natXor 0 edgeCol = 0 := by
    rw [← hcover_eq]
    exact hfold_list td.tris (fun tr htr => ⟨td.adj_ab tr htr, td.adj_bc tr htr, td.adj_ac tr htr⟩) td.disj
  -- Step 2: Rainbow embedding sends C.edgeFinset injectively onto Fin (2^d - 1) \ {missing},
  -- so its XOR equals missing.val + 1 ≠ 0!
  let colMap : Sym2 (Fin k) → Fin (2 ^ d - 1) :=
    Sym2.lift ⟨fun u v => c.color (f u) (f v), fun u v => c.symm (f u) (f v)⟩
  have hcol_inj : Set.InjOn colMap (C.edgeFinset : Set (Sym2 (Fin k))) := by
    intro e₁ h1 e₂ h2 heq
    induction e₁ using Sym2.ind with | _ u1 v1 =>
    induction e₂ using Sym2.ind with | _ u2 v2 =>
      exact hrain (C.mem_edgeFinset.mp h1) (C.mem_edgeFinset.mp h2) heq
  let used : Finset (Fin (2 ^ d - 1)) := C.edgeFinset.image colMap
  have hused_card : used.card = 2 ^ d - 2 := by
    rw [Finset.card_image_of_injOn hcol_inj, hcard]
  have hcomp_card : (Finset.univ \ used).card = 1 := by
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
    rw [Finset.card_univ, Fintype.card_fin, hused_card] at hsd
    have h4 : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    omega
  rcases Finset.card_eq_one.mp hcomp_card with ⟨miss, hmiss⟩
  have hmiss_nm : miss ∉ used := (mem_sdiff.mp (hmiss.symm ▸ mem_singleton_self miss)).2
  have huniv_eq : (Finset.univ : Finset (Fin (2 ^ d - 1))) = insert miss used := by
    ext x; simp only [mem_univ, mem_insert, true_iff]
    by_cases hx : x ∈ used
    · exact Or.inr hx
    · left; have : x ∈ Finset.univ \ used := mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hmiss] at this; exact mem_singleton.mp this
  have hsum_all := xor_all_nonzero_eq_zero d hd
  rw [huniv_eq, Finset.fold_insert hmiss_nm] at hsum_all
  have hused_xor : used.fold natXor 0 (fun col => col.val + 1) = 0 := by
    rw [Finset.fold_image hcol_inj]
    have hfn : (fun col : Fin (2 ^ d - 1) => col.val + 1) ∘ colMap = edgeCol := by
      funext e; induction e using Sym2.ind with | _ u v => rfl
    rwa [hfn]
  rw [hused_xor] at hsum_all
  dsimp only [natXor] at hsum_all
  rw [Nat.xor_zero] at hsum_all
  omega

/-- **Theorem 5 — Universal `𝔽_2^d` Triangle-Decomposable Projective Holes**:
For any `d ≥ 2`, ANY graph `G` with `e(G) = 2^d - 1` containing a subgraph `C ≤ G` admitting a
triangle decomposition with `e(C) = 2^d - 2` fails `HasBalancedRainbowProperty G`!
(In particular, for odd `d = 2j + 1 ≥ 3`, `r_j = (2^d - 2)/3 ∈ {2, 10, 42, 170, 682, ...}`
gives `r_j K_3 ∪ {e}` failing #811, hence `m_0(r_j K_3) ≥ 3*r_j + 2`!) -/
theorem not_hasBalancedRainbowProperty_of_f2_tri_decomp {d k : ℕ} (hd : 2 ≤ d)
    (G C : SimpleGraph (Fin k)) [DecidableRel G.Adj] [DecidableRel C.Adj]
    (hsub : C ≤ G) (hG_card : G.edgeFinset.card = 2 ^ d - 1)
    (td : TriangleDecomposition C) (hC_card : C.edgeFinset.card = 2 ^ d - 2) :
    ¬ HasBalancedRainbowProperty G := by
  have h4 : 4 ≤ 2 ^ d := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  rintro ⟨t₀, hall⟩
  -- Build a TriangleXorZero coloring directly at size (2^d - 1) * t' + 1 with t' ≥ t₀
  have haux : ∀ s : ℕ, ∃ t' : ℕ, s + 1 ≤ t' ∧
      ∃ c : BalancedColoring ((2 ^ d - 1) * t' + 1) (2 ^ d - 1) t', TriangleXorZero c := by
    intro s'
    induction s' with
    | zero =>
      have hord : 2 ^ d = (2 ^ d - 1) * 1 + 1 := by omega
      have hgen : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n (2 ^ d - 1) 1),
          TriangleXorZero c → TriangleXorZero (hn ▸ c) := by
        intro n n' hn c hc; subst hn; exact hc
      exact ⟨1, le_refl 1, hord ▸ f2XorColoring d hd, hgen _ _ hord _ (triangleXorZero_f2XorColoring d hd)⟩
    | succ s' ih =>
      rcases ih with ⟨t', ht', c', hxc'⟩
      let c0 := f2XorColoring d hd
      have hn1 : 0 < (2 ^ d - 1) * t' + 1 := by omega
      have hn2 : 0 < 2 ^ d := by omega
      let cNext := c'.lexProd c0 hn1 hn2
      have hord : ((2 ^ d - 1) * t' + 1) * (2 ^ d) = (2 ^ d - 1) * (2 ^ d * t' + 1) + 1 := by
        zify [show 1 ≤ 2 ^ d by omega]; ring
      have hgen : ∀ (n n' : ℕ) (hn : n = n') (t'' : ℕ) (c : BalancedColoring n (2 ^ d - 1) t''),
          TriangleXorZero c → TriangleXorZero (hn ▸ c) := by
        intro n n' hn t'' c hc; subst hn; exact hc
      refine ⟨2 ^ d * t' + 1, by nlinarith, hord ▸ cNext,
        hgen _ _ hord _ cNext (triangleXorZero_lexProd c' c0 hn1 hn2 hxc' (triangleXorZero_f2XorColoring d hd))⟩
  rcases haux t₀ with ⟨t', ht', c, hxc⟩
  have hnoC : ¬ HasRainbow c C := noRainbow_of_triangleXorZero_triDecomp hd c hxc C td hC_card
  have hnoG : ¬ HasRainbow c G := fun ⟨f, hrain⟩ =>
    hnoC ⟨f, fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain (hsub h1) (hsub h2) hc⟩
  have hcast : ∀ (m m' : ℕ) (hm : m = m') (c₀ : BalancedColoring (m * t' + 1) m t'),
      (¬ HasRainbow c₀ G) →
      ∃ c₁ : BalancedColoring (m' * t' + 1) m' t', ¬ HasRainbow c₁ G := by
    intro m m' hm c₀ hno; subst hm; exact ⟨c₀, hno⟩
  rcases hcast (2 ^ d - 1) G.edgeFinset.card hG_card.symm c hnoG with ⟨c₁, hno₁⟩
  exact hno₁ (hall t' (by omega) c₁)

/-! ### Section 3: `K_{a,b}` Quotient Lexicographic Amplification (Theorem 2a) -/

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

/-! ### Section 4: Generalized Multi-Graph Odd `D_N` Cyclic `r`-Partition Theorem (arbitrary `e ≤ m`) -/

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

/-! ### Section 5: Universal Dirac `v ≥ 34` Disproof Theorem (Theorem 4b) -/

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

lemma dirac_arith_base_34 : (10 * 306) ^ 33 * 5 ^ 306 < 2 * (5 * 306).choose 306 := by decide +kernel
lemma dirac_arith_base_35 : (10 * 315) ^ 34 * 5 ^ 315 < 2 * (5 * 315).choose 315 := by decide +kernel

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

/-! ### Section 6: Universal Bipartite Disproof `∀ a ≥ 12, ¬ HasBalancedRainbowProperty (graphKab a a)` -/

/-- Helper: automorphism set of `K_{a,a}` of exact size `2 * (a!)^2` (via `Finset.map` inside `∃`!). -/
def autKaaMap (a : ℕ) (p : Bool × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)) : Equiv.Perm (Fin (a + a)) where
  toFun u :=
    if hu : u.val < a then
      if p.1 then ⟨a + (p.2.1 ⟨u.val, hu⟩).val, by have := (p.2.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨(p.2.1 ⟨u.val, hu⟩).val, by have := (p.2.1 ⟨u.val, hu⟩).isLt; omega⟩
    else
      if p.1 then ⟨(p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
      else ⟨a + (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
  invFun v :=
    if hv : v.val < a then
      if p.1 then ⟨a + (p.2.2.symm ⟨v.val, hv⟩).val, by have := (p.2.2.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨(p.2.1.symm ⟨v.val, hv⟩).val, by have := (p.2.1.symm ⟨v.val, hv⟩).isLt; omega⟩
    else
      if p.1 then ⟨(p.2.1.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.1.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
      else ⟨a + (p.2.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
  left_inv u := by
    apply Fin.ext
    cases hb : p.1 <;> by_cases hu : u.val < a
    · simp only [dif_pos hu, Bool.false_eq_true, ↓reduceIte, dif_pos (p.2.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
    · simp only [dif_neg hu, Bool.false_eq_true, ↓reduceIte, dif_neg (show ¬ a + (p.2.2 ⟨u.val - a, by omega⟩).val < a by omega)]
      have : a + (p.2.2 ⟨u.val - a, by omega⟩).val - a = (p.2.2 ⟨u.val - a, by omega⟩).val := by omega
      simp only [this, Fin.eta, Equiv.symm_apply_apply]; omega
    · simp only [dif_pos hu, ↓reduceIte, dif_neg (show ¬ a + (p.2.1 ⟨u.val, hu⟩).val < a by omega)]
      have : a + (p.2.1 ⟨u.val, hu⟩).val - a = (p.2.1 ⟨u.val, hu⟩).val := by omega
      simp only [this, Fin.eta, Equiv.symm_apply_apply]
    · simp only [dif_neg hu, ↓reduceIte, dif_pos (p.2.2 ⟨u.val - a, by omega⟩).isLt, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv v := by
    apply Fin.ext
    cases hb : p.1 <;> by_cases hv : v.val < a
    · simp only [dif_pos hv, Bool.false_eq_true, ↓reduceIte, dif_pos (p.2.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
    · simp only [dif_neg hv, Bool.false_eq_true, ↓reduceIte, dif_neg (show ¬ a + (p.2.2.symm ⟨v.val - a, by omega⟩).val < a by omega)]
      have : a + (p.2.2.symm ⟨v.val - a, by omega⟩).val - a = (p.2.2.symm ⟨v.val - a, by omega⟩).val := by omega
      simp only [this, Fin.eta, Equiv.apply_symm_apply]; omega
    · simp only [dif_pos hv, ↓reduceIte, dif_neg (show ¬ a + (p.2.2.symm ⟨v.val, hv⟩).val < a by omega)]
      have : a + (p.2.2.symm ⟨v.val, hv⟩).val - a = (p.2.2.symm ⟨v.val, hv⟩).val := by omega
      simp only [this, Fin.eta, Equiv.apply_symm_apply]
    · simp only [dif_neg hv, ↓reduceIte, dif_pos (p.2.1.symm ⟨v.val - a, by omega⟩).isLt, Fin.eta, Equiv.apply_symm_apply]; omega

lemma exists_aut_Kaa (a : ℕ) (ha : 1 ≤ a) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + a))),
      AutSet.card = 2 * (Nat.factorial a) ^ 2 ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + a), (graphKab a a).Adj (σ u) (σ v) ↔ (graphKab a a).Adj u v := by
  have hinj : Function.Injective (autKaaMap a) := by
    rintro ⟨b₁, τ₁, ρ₁⟩ ⟨b₂, τ₂, ρ₂⟩ heq
    have h0 := congrArg (fun σ : Equiv.Perm (Fin (a + a)) => (σ ⟨0, by omega⟩).val) heq
    dsimp [autKaaMap] at h0
    have hbeq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; simp only [dif_pos (by omega : 0 < a), Bool.false_eq_true, ↓reduceIte] at h0
        have := (τ₁ ⟨0, by omega⟩).isLt; omega
      · exfalso; simp only [dif_pos (by omega : 0 < a), Bool.false_eq_true, ↓reduceIte] at h0
        have := (τ₂ ⟨0, by omega⟩).isLt; omega
      · rfl
    subst hbeq
    have hτ : τ₁ = τ₂ := Equiv.ext fun i => Fin.ext (by
      have hi := congrArg (fun σ : Equiv.Perm (Fin (a + a)) => (σ ⟨i.val, by omega⟩).val) heq
      dsimp [autKaaMap] at hi; rw [dif_pos i.isLt, dif_pos i.isLt] at hi
      cases b₁ <;> simp at hi <;> omega)
    have hρ : ρ₁ = ρ₂ := Equiv.ext fun i => Fin.ext (by
      have hi := congrArg (fun σ : Equiv.Perm (Fin (a + a)) => (σ ⟨a + i.val, by omega⟩).val) heq
      dsimp [autKaaMap] at hi; rw [dif_neg (by omega), dif_neg (by omega)] at hi
      cases b₁ <;> simp at hi <;> omega)
    subst hτ hρ; rfl
  have h_all : ∀ (s : Finset (Bool × Equiv.Perm (Fin a) × Equiv.Perm (Fin a)))
      (σ : Equiv.Perm (Fin (a + a))),
      σ ∈ s.map ⟨autKaaMap a, hinj⟩ →
      ∀ u v : Fin (a + a), (graphKab a a).Adj (σ u) (σ v) ↔ (graphKab a a).Adj u v := by
    intro s σ hσ u v
    rw [Finset.mem_map] at hσ; rcases hσ with ⟨⟨b, τ, ρ⟩, _, rfl⟩
    have hside : ∀ w : Fin (a + a), ((autKaaMap a (b, τ, ρ) w).val < a) ↔ (if b then ¬ w.val < a else w.val < a) := fun w => by
      dsimp [autKaaMap]
      cases b <;> by_cases hw : w.val < a
      · simp [hw, (τ ⟨w.val, hw⟩).isLt]
      · simp [hw]
      · simp [hw]
      · simp [hw, (ρ ⟨w.val - a, by omega⟩).isLt]
    change ((autKaaMap a (b, τ, ρ) u).val < a) ≠ ((autKaaMap a (b, τ, ρ) v).val < a) ↔ (u.val < a) ≠ (v.val < a)
    rw [hside u, hside v]
    cases b <;> by_cases hu : u.val < a <;> by_cases hv : v.val < a <;> simp [hu, hv]
  refine ⟨Finset.univ.map ⟨autKaaMap a, hinj⟩, ?_, h_all Finset.univ⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]; ring

/-- Automorphism set of `K_{a,a} / e` of exact size `2 * ((a - 1)!)^2` (fixing apex `0`, swapping parts `A'`, `B'`). -/
def autKaaCMap (a : ℕ) (ha : 2 ≤ a) (p : Bool × Equiv.Perm (Fin (a - 1)) × Equiv.Perm (Fin (a - 1))) :
    Equiv.Perm (Fin (a + a - 1)) where
  toFun u :=
    if h0 : u.val = 0 then ⟨0, by omega⟩
    else if hu : u.val < a then
      if p.1 then ⟨a + (p.2.1 ⟨u.val - 1, by omega⟩).val, by have := (p.2.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨1 + (p.2.1 ⟨u.val - 1, by omega⟩).val, by have := (p.2.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
    else
      if p.1 then ⟨1 + (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
      else ⟨a + (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
  invFun v :=
    if h0 : v.val = 0 then ⟨0, by omega⟩
    else if hv : v.val < a then
      if p.1 then ⟨a + (p.2.2.symm ⟨v.val - 1, by omega⟩).val, by have := (p.2.2.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨1 + (p.2.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.2.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
    else
      if p.1 then ⟨1 + (p.2.1.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.1.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
      else ⟨a + (p.2.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
  left_inv u := by
    apply Fin.ext
    by_cases h0 : u.val = 0
    · simp [h0]
    · cases hb : p.1 <;> by_cases hu : u.val < a
      · have hlt := (p.2.1 ⟨u.val - 1, by omega⟩).isLt
        simp only [dif_neg h0, dif_pos hu, Bool.false_eq_true, ↓reduceIte,
                   dif_neg (show 1 + (p.2.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
                   dif_pos (show 1 + (p.2.1 ⟨u.val - 1, by omega⟩).val < a by omega)]
        have : 1 + (p.2.1 ⟨u.val - 1, by omega⟩).val - 1 = (p.2.1 ⟨u.val - 1, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.symm_apply_apply]; omega
      · have hlt := (p.2.2 ⟨u.val - a, by omega⟩).isLt
        simp only [dif_neg h0, dif_neg hu, Bool.false_eq_true, ↓reduceIte,
                   dif_neg (show a + (p.2.2 ⟨u.val - a, by omega⟩).val ≠ 0 by omega),
                   dif_neg (show ¬ a + (p.2.2 ⟨u.val - a, by omega⟩).val < a by omega)]
        have : a + (p.2.2 ⟨u.val - a, by omega⟩).val - a = (p.2.2 ⟨u.val - a, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.symm_apply_apply]; omega
      · have hlt := (p.2.1 ⟨u.val - 1, by omega⟩).isLt
        simp only [dif_neg h0, dif_pos hu, ↓reduceIte,
                   dif_neg (show a + (p.2.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
                   dif_neg (show ¬ a + (p.2.1 ⟨u.val - 1, by omega⟩).val < a by omega)]
        have : a + (p.2.1 ⟨u.val - 1, by omega⟩).val - a = (p.2.1 ⟨u.val - 1, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.symm_apply_apply]; omega
      · have hlt := (p.2.2 ⟨u.val - a, by omega⟩).isLt
        simp only [dif_neg h0, dif_neg hu, ↓reduceIte,
                   dif_neg (show 1 + (p.2.2 ⟨u.val - a, by omega⟩).val ≠ 0 by omega),
                   dif_pos (show 1 + (p.2.2 ⟨u.val - a, by omega⟩).val < a by omega)]
        have : 1 + (p.2.2 ⟨u.val - a, by omega⟩).val - 1 = (p.2.2 ⟨u.val - a, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.symm_apply_apply]; omega
  right_inv v := by
    apply Fin.ext
    by_cases h0 : v.val = 0
    · simp [h0]
    · cases hb : p.1 <;> by_cases hv : v.val < a
      · have hlt := (p.2.1.symm ⟨v.val - 1, by omega⟩).isLt
        simp only [dif_neg h0, dif_pos hv, Bool.false_eq_true, ↓reduceIte,
                   dif_neg (show 1 + (p.2.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
                   dif_pos (show 1 + (p.2.1.symm ⟨v.val - 1, by omega⟩).val < a by omega)]
        have : 1 + (p.2.1.symm ⟨v.val - 1, by omega⟩).val - 1 = (p.2.1.symm ⟨v.val - 1, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.apply_symm_apply]; omega
      · have hlt := (p.2.2.symm ⟨v.val - a, by omega⟩).isLt
        simp only [dif_neg h0, dif_neg hv, Bool.false_eq_true, ↓reduceIte,
                   dif_neg (show a + (p.2.2.symm ⟨v.val - a, by omega⟩).val ≠ 0 by omega),
                   dif_neg (show ¬ a + (p.2.2.symm ⟨v.val - a, by omega⟩).val < a by omega)]
        have : a + (p.2.2.symm ⟨v.val - a, by omega⟩).val - a = (p.2.2.symm ⟨v.val - a, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.apply_symm_apply]; omega
      · have hlt := (p.2.2.symm ⟨v.val - 1, by omega⟩).isLt
        simp only [dif_neg h0, dif_pos hv, ↓reduceIte,
                   dif_neg (show a + (p.2.2.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
                   dif_neg (show ¬ a + (p.2.2.symm ⟨v.val - 1, by omega⟩).val < a by omega)]
        have : a + (p.2.2.symm ⟨v.val - 1, by omega⟩).val - a = (p.2.2.symm ⟨v.val - 1, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.apply_symm_apply]; omega
      · have hlt := (p.2.1.symm ⟨v.val - a, by omega⟩).isLt
        simp only [dif_neg h0, dif_neg hv, ↓reduceIte,
                   dif_neg (show 1 + (p.2.1.symm ⟨v.val - a, by omega⟩).val ≠ 0 by omega),
                   dif_pos (show 1 + (p.2.1.symm ⟨v.val - a, by omega⟩).val < a by omega)]
        have : 1 + (p.2.1.symm ⟨v.val - a, by omega⟩).val - 1 = (p.2.1.symm ⟨v.val - a, by omega⟩).val := by omega
        simp only [this, Fin.eta, Equiv.apply_symm_apply]; omega

lemma exists_aut_KaaContract (a : ℕ) (ha : 2 ≤ a) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + a - 1))),
      AutSet.card = 2 * (Nat.factorial (a - 1)) ^ 2 ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + a - 1), (graphKabContract a a).Adj (σ u) (σ v) ↔ (graphKabContract a a).Adj u v := by
  have hinj : Function.Injective (autKaaCMap a ha) := by
    rintro ⟨b₁, τ₁, ρ₁⟩ ⟨b₂, τ₂, ρ₂⟩ heq
    have h1 := congrArg (fun σ : Equiv.Perm (Fin (a + a - 1)) => (σ ⟨1, by omega⟩).val) heq
    dsimp [autKaaCMap] at h1
    have hbeq : b₁ = b₂ := by
      cases b₁ <;> cases b₂
      · rfl
      · exfalso; simp only [dif_pos (by omega : 1 < a), Bool.false_eq_true, ↓reduceIte] at h1
        have := (τ₁ ⟨0, by omega⟩).isLt; omega
      · exfalso; simp only [dif_pos (by omega : 1 < a), Bool.false_eq_true, ↓reduceIte] at h1
        have := (τ₂ ⟨0, by omega⟩).isLt; omega
      · rfl
    subst hbeq
    have hτ : τ₁ = τ₂ := Equiv.ext fun i => Fin.ext (by
      have hi := congrArg (fun σ : Equiv.Perm (Fin (a + a - 1)) => (σ ⟨1 + i.val, by omega⟩).val) heq
      dsimp [autKaaCMap] at hi; rw [dif_neg (by omega), dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)] at hi
      cases b₁ <;> simp at hi <;> omega)
    have hρ : ρ₁ = ρ₂ := Equiv.ext fun i => Fin.ext (by
      have hi := congrArg (fun σ : Equiv.Perm (Fin (a + a - 1)) => (σ ⟨a + i.val, by omega⟩).val) heq
      dsimp [autKaaCMap] at hi; rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at hi
      cases b₁ <;> simp at hi <;> omega)
    subst hτ hρ; rfl
  have h_all : ∀ (s : Finset (Bool × Equiv.Perm (Fin (a - 1)) × Equiv.Perm (Fin (a - 1))))
      (σ : Equiv.Perm (Fin (a + a - 1))),
      σ ∈ s.map ⟨autKaaCMap a ha, hinj⟩ →
      ∀ u v : Fin (a + a - 1), (graphKabContract a a).Adj (σ u) (σ v) ↔ (graphKabContract a a).Adj u v := by
    intro s σ hσ u v
    rw [Finset.mem_map] at hσ; rcases hσ with ⟨⟨b, τ, ρ⟩, _, rfl⟩
    have hzero : ∀ w : Fin (a + a - 1), (autKaaCMap a ha (b, τ, ρ) w).val = 0 ↔ w.val = 0 := fun w => by
      dsimp [autKaaCMap]
      cases b <;> by_cases hw0 : w.val = 0 <;> by_cases hwA : w.val < a <;> simp [hw0, hwA] <;> omega
    have hside : ∀ w : Fin (a + a - 1), w.val ≠ 0 →
        (((autKaaCMap a ha (b, τ, ρ) w).val < a) ↔ (if b then ¬ w.val < a else w.val < a)) := fun w hw0 => by
      dsimp [autKaaCMap]
      cases b <;> by_cases hwA : w.val < a
      · simp [hw0, hwA]; have := (τ ⟨w.val - 1, by omega⟩).isLt; omega
      · simp [hw0, hwA]
      · simp [hw0, hwA]
      · simp [hw0, hwA]; have := (ρ ⟨w.val - a, by omega⟩).isLt; omega
    constructor
    · rintro ⟨hne, hcond⟩
      refine ⟨fun e => hne (by rw [e]), ?_⟩
      rcases hcond with h | h | h
      · exact Or.inl ((hzero u).mp h)
      · exact Or.inr (Or.inl ((hzero v).mp h))
      · by_cases hu0 : u.val = 0
        · exact Or.inl hu0
        · by_cases hv0 : v.val = 0
          · exact Or.inr (Or.inl hv0)
          · right; right
            change ((autKaaCMap a ha (b, τ, ρ) u).val < a) ≠ ((autKaaCMap a ha (b, τ, ρ) v).val < a) at h
            rw [hside u hu0, hside v hv0] at h
            cases b <;> by_cases hu : u.val < a <;> by_cases hv : v.val < a <;> simp_all
    · rintro ⟨hne, hcond⟩
      refine ⟨(autKaaCMap a ha (b, τ, ρ)).injective.ne hne, ?_⟩
      rcases hcond with h | h | h
      · exact Or.inl ((hzero u).mpr h)
      · exact Or.inr (Or.inl ((hzero v).mpr h))
      · by_cases hu0 : u.val = 0
        · exact Or.inl ((hzero u).mpr hu0)
        · by_cases hv0 : v.val = 0
          · exact Or.inr (Or.inl ((hzero v).mpr hv0))
          · right; right
            change ((autKaaCMap a ha (b, τ, ρ) u).val < a) ≠ ((autKaaCMap a ha (b, τ, ρ) v).val < a)
            rw [hside u hu0, hside v hv0]
            cases b <;> by_cases hu : u.val < a <;> by_cases hv : v.val < a <;> simp_all
  refine ⟨Finset.univ.map ⟨autKaaCMap a ha, hinj⟩, ?_, h_all Finset.univ⟩
  rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]; ring

/-- Exact binomial step for `r = 4`: `9 * C(4m, m) ≤ C(4(m+1), m+1)` for all `m ≥ 20`. -/
lemma choose_4m_step (m : ℕ) (hm : 20 ≤ m) :
    9 * (4 * m).choose m ≤ (4 * (m + 1)).choose (m + 1) := by
  have h1 : (4 * (m + 1)).choose (m + 1) * ((m + 1) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1)) =
      (4 * m).choose m * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := by
    have hstep1 : (4 * m + 1).choose m * (3 * m + 1) = (4 * m).choose m * (4 * m + 1) := by
      have hs1 := Nat.choose_symm (show m ≤ 4 * m by omega)
      have hs2 := Nat.choose_symm (show m ≤ 4 * m + 1 by omega)
      rw [show 4 * m - m = 3 * m by omega] at hs1
      rw [show 4 * m + 1 - m = 3 * m + 1 by omega] at hs2
      rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (4 * m) (3 * m); linarith
    have hstep2 : (4 * m + 2).choose m * (3 * m + 2) = (4 * m + 1).choose m * (4 * m + 2) := by
      have hs1 := Nat.choose_symm (show m ≤ 4 * m + 1 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 4 * m + 2 by omega)
      rw [show 4 * m + 1 - m = 3 * m + 1 by omega] at hs1
      rw [show 4 * m + 2 - m = 3 * m + 2 by omega] at hs2
      rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (4 * m + 1) (3 * m + 1); linarith
    have hstep3 : (4 * m + 3).choose m * (3 * m + 3) = (4 * m + 2).choose m * (4 * m + 3) := by
      have hs1 := Nat.choose_symm (show m ≤ 4 * m + 2 by omega)
      have hs2 := Nat.choose_symm (show m ≤ 4 * m + 3 by omega)
      rw [show 4 * m + 2 - m = 3 * m + 2 by omega] at hs1
      rw [show 4 * m + 3 - m = 3 * m + 3 by omega] at hs2
      rw [← hs1, ← hs2]; have h := Nat.add_one_mul_choose_eq (4 * m + 2) (3 * m + 2); linarith
    have hstep4 : (4 * m + 4).choose (m + 1) * (m + 1) = (4 * m + 3).choose m * (4 * m + 4) := by
      have h := Nat.add_one_mul_choose_eq (4 * m + 3) m; linarith
    rw [show 4 * (m + 1) = 4 * m + 4 by ring]
    calc (4 * m + 4).choose (m + 1) * ((m + 1) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1))
        = ((4 * m + 4).choose (m + 1) * (m + 1)) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1) := by ring
      _ = ((4 * m + 3).choose m * (3 * m + 3)) * (4 * m + 4) * (3 * m + 2) * (3 * m + 1) := by rw [hstep4]; ring
      _ = ((4 * m + 2).choose m * (3 * m + 2)) * (4 * m + 4) * (4 * m + 3) * (3 * m + 1) := by rw [hstep3]; ring
      _ = ((4 * m + 1).choose m * (3 * m + 1)) * (4 * m + 4) * (4 * m + 3) * (4 * m + 2) := by rw [hstep2]; ring
      _ = (4 * m).choose m * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := by rw [hstep1]; ring
  set D := (m + 1) * (3 * m + 3) * (3 * m + 2) * (3 * m + 1)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hpoly : 9 * D ≤ (4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1) := by
    dsimp [D]; zify; nlinarith [pow_nonneg (show (0 : ℤ) ≤ m - 20 by omega) 2,
      pow_nonneg (show (0 : ℤ) ≤ m - 20 by omega) 3]
  have hmul : (9 * (4 * m).choose m) * D ≤ (4 * (m + 1)).choose (m + 1) * D := by
    calc (9 * (4 * m).choose m) * D = (4 * m).choose m * (9 * D) := by ring
      _ ≤ (4 * m).choose m * ((4 * m + 4) * (4 * m + 3) * (4 * m + 2) * (4 * m + 1)) := Nat.mul_le_mul_left _ hpoly
      _ = (4 * (m + 1)).choose (m + 1) * D := h1.symm
  exact Nat.le_of_mul_le_mul_right hmul hDpos

lemma arith_Kaa_r4_base :
    ((8 * (13 * 13)) ^ 25 * 4 ^ (13 * 13)) * (2 * (2 * (Nat.factorial 12) ^ 2) * (4 * (13 * 13)).choose (13 * 13 - 1)) +
    ((8 * (13 * 13)) ^ 24 * (13 * 13) * 4 ^ (13 * 13 - 1)) * (2 * (2 * (Nat.factorial 13) ^ 2) * (4 * (13 * 13)).choose (13 * 13)) <
    (2 * (2 * (Nat.factorial 13) ^ 2) * (4 * (13 * 13)).choose (13 * 13)) *
    (2 * (2 * (Nat.factorial 12) ^ 2) * (4 * (13 * 13)).choose (13 * 13 - 1)) := by
  decide +kernel

/-- Split-out arithmetic bound for `K_{k,k}` at `r = 4` (`k ≥ 13`), keeping heartbeat count small. -/
private lemma harith_Kaa_ge_13 (k : ℕ) (hk : 13 ≤ k) :
    ((8 * (k * k)) ^ (2 * k - 1) * 4 ^ (k * k)) * (2 * (2 * (Nat.factorial (k - 1)) ^ 2) * (4 * (k * k)).choose (k * k - 1)) +
    ((8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1)) * (2 * (2 * (Nat.factorial k) ^ 2) * (4 * (k * k)).choose (k * k)) <
    (2 * (2 * (Nat.factorial k) ^ 2) * (4 * (k * k)).choose (k * k)) *
    (2 * (2 * (Nat.factorial (k - 1)) ^ 2) * (4 * (k * k)).choose (k * k - 1)) := by
    -- Use separate stronger bounds: H ratio < 1/4 AND H* ratio < 3/4 (in fact both < 1/200!)
    have hH : ∀ j : ℕ, 13 ≤ j →
        2 * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j)) <
        2 * (2 * (Nat.factorial j) ^ 2) * (4 * (j * j)).choose (j * j) := by
      intro j hj
      induction hj with
      | refl => decide +kernel
      | @step j hle ih =>
        have hj13 : 13 ≤ j := hle
        have hch_lift : ∀ n t : ℕ, 20 ≤ n →
            9 ^ t * (4 * n).choose n ≤ (4 * (n + t)).choose (n + t) := by
          intro n t hn; induction t with
          | zero => simp
          | succ t iht =>
            calc 9 ^ (t + 1) * (4 * n).choose n
                = 9 * (9 ^ t * (4 * n).choose n) := by ring
              _ ≤ 9 * (4 * (n + t)).choose (n + t) := Nat.mul_le_mul_left _ iht
              _ ≤ (4 * (n + t + 1)).choose (n + t + 1) := choose_4m_step (n + t) (by omega)
              _ = (4 * (n + (t + 1))).choose (n + (t + 1)) := by ring_nf
        have hm_eq : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by ring
        have hch : 9 ^ (2 * j + 1) * (4 * (j * j)).choose (j * j) ≤ (4 * ((j + 1) * (j + 1))).choose ((j + 1) * (j + 1)) := by
          rw [hm_eq]; exact hch_lift (j * j) (2 * j + 1) (by nlinarith)
        have hfac : (Nat.factorial (j + 1)) ^ 2 = (j + 1) ^ 2 * (Nat.factorial j) ^ 2 := by
          rw [Nat.factorial_succ]; ring
        -- Compare LHS growth: ((j+1)/j)^(2*(2j-1)) * (8*(j+1)^2)^2 * 4^(2j+1) vs RHS growth: (j+1)^2 * 9^(2j+1)!
        -- Simplify: ((j+1)/j)^(4j-2) * 64 * (j+1)^2 * (4/9)^(2j+1) ≤ 1!
        have hratio_j : (8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1)) ≤
            ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) := by
          have h512 : (j + 1) ^ (4 * j - 2) ≤ 512 * j ^ (4 * j - 2) := by
            have he : ∀ t : ℕ, 2 * t ≤ j → (j + 1) ^ t ≤ 2 * j ^ t := fun t ht => by
              have hstrong : ∀ s : ℕ, s ≤ j → (j + 1) ^ s * (j - s) ≤ j ^ (s + 1) := by
                intro s hs; induction s with
                | zero => simp
                | succ s ihs =>
                  have hst : (j + 1) * (j - (s + 1)) ≤ j * (j - s) := by
                    zify [show s + 1 ≤ j by omega, show s ≤ j by omega]; nlinarith
                  calc (j + 1) ^ (s + 1) * (j - (s + 1)) = (j + 1) ^ s * ((j + 1) * (j - (s + 1))) := by ring
                    _ ≤ (j + 1) ^ s * (j * (j - s)) := Nat.mul_le_mul_left _ hst
                    _ = j * ((j + 1) ^ s * (j - s)) := by ring
                    _ ≤ j * j ^ (s + 1) := Nat.mul_le_mul_left _ (ihs (by omega))
                    _ = j ^ (s + 2) := by ring
              have hs := hstrong t (by omega)
              have h2j : j ≤ 2 * (j - t) := by omega
              exact Nat.le_of_mul_le_mul_right (by
                calc (j + 1) ^ t * j ≤ (j + 1) ^ t * (2 * (j - t)) := Nat.mul_le_mul_left _ h2j
                  _ = 2 * ((j + 1) ^ t * (j - t)) := by ring
                  _ ≤ 2 * j ^ (t + 1) := Nat.mul_le_mul_left _ hs
                  _ = 2 * j ^ t * j := by ring) (by omega)
            have hhalf_pos : 0 < j / 2 := by omega
            have hchunk := he (j / 2) (by omega)
            have hmod_le := he ((4 * j - 2) % (j / 2)) (by have := Nat.mod_lt (4 * j - 2) hhalf_pos; omega)
            have hdiv_le : (4 * j - 2) / (j / 2) ≤ 8 := by
              have : 4 * j - 2 < 9 * (j / 2) := by omega
              exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hhalf_pos).mpr this)
            have hsplit : (j + 1) ^ (4 * j - 2) =
                ((j + 1) ^ (j / 2)) ^ ((4 * j - 2) / (j / 2)) * (j + 1) ^ ((4 * j - 2) % (j / 2)) := by
              rw [← pow_mul, ← pow_add, Nat.div_add_mod]
            calc (j + 1) ^ (4 * j - 2) = _ := hsplit
              _ ≤ (2 * j ^ (j / 2)) ^ ((4 * j - 2) / (j / 2)) * (2 * j ^ ((4 * j - 2) % (j / 2))) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left hchunk _) hmod_le
              _ = 2 ^ ((4 * j - 2) / (j / 2) + 1) * j ^ (4 * j - 2) := by
                  rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ ((4 * j - 2) / (j / 2)) * j ^ (j / 2 * ((4 * j - 2) / (j / 2))) *
                    (2 * j ^ ((4 * j - 2) % (j / 2))) = (2 ^ ((4 * j - 2) / (j / 2)) * 2) *
                    (j ^ (j / 2 * ((4 * j - 2) / (j / 2))) * j ^ ((4 * j - 2) % (j / 2))) by ring,
                    ← pow_succ, ← pow_add, Nat.div_add_mod]
              _ ≤ 512 * j ^ (4 * j - 2) := Nat.mul_le_mul_right _
                  (by calc 2 ^ ((4 * j - 2) / (j / 2) + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                        _ = 512 := by norm_num)
          have h32768 : 64 * 512 * (j + 1) ^ 2 * 4 ^ (2 * j + 1) ≤ 9 ^ (2 * j + 1) := by
            have hgrow : ∀ t : ℕ, 13 ≤ t → 64 * 512 * (t + 1) ^ 2 * 4 ^ (2 * t + 1) ≤ 9 ^ (2 * t + 1) := by
              intro t ht; induction ht with
              | refl => decide +kernel
              | @step t htle iht =>
                have ht13 : 13 ≤ t := htle
                have hsq : (t + 2) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
                calc 64 * 512 * (t + 1 + 1) ^ 2 * 4 ^ (2 * (t + 1) + 1)
                    = 16 * (64 * 512 * (t + 2) ^ 2 * 4 ^ (2 * t + 1)) := by ring
                  _ ≤ 16 * (64 * 512 * (2 * (t + 1) ^ 2) * 4 ^ (2 * t + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq))
                  _ = 32 * (64 * 512 * (t + 1) ^ 2 * 4 ^ (2 * t + 1)) := by ring
                  _ ≤ 81 * 9 ^ (2 * t + 1) := Nat.mul_le_mul (by decide) iht
                  _ = 9 ^ (2 * (t + 1) + 1) := by ring
            exact hgrow j hj13
          have hlhs : (8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1)) =
              (8 ^ (2 * j - 1) * 4 ^ (j * j)) * (64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (j + 1) ^ (4 * j - 2)) := by
            have hp : ((j + 1) * (j + 1)) ^ (2 * j - 1) = (j + 1) ^ (4 * j - 2) := by
              rw [← pow_two, ← pow_mul]; congr 1; omega
            rw [show 2 * (j + 1) - 1 = (2 * j - 1) + 2 by omega, pow_add, mul_pow, hp, hm_eq, pow_add]
            ring
          rw [hlhs]
          have hrhs_eq : ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) =
              (8 ^ (2 * j - 1) * 4 ^ (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1) * j ^ (4 * j - 2)) := by
            rw [mul_pow, show (j * j) ^ (2 * j - 1) = j ^ (4 * j - 2) by rw [← pow_two, ← pow_mul]; congr 1; omega]; ring
          rw [hrhs_eq]
          apply Nat.mul_le_mul_left
          calc 64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (j + 1) ^ (4 * j - 2)
              ≤ 64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (512 * j ^ (4 * j - 2)) := Nat.mul_le_mul_left _ h512
            _ = (j + 1) ^ 2 * (64 * 512 * (j + 1) ^ 2 * 4 ^ (2 * j + 1)) * j ^ (4 * j - 2) := by ring
            _ ≤ (j + 1) ^ 2 * 9 ^ (2 * j + 1) * j ^ (4 * j - 2) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h32768)
        calc 2 * ((8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1)))
            ≤ (2 * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j))) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) := by
                calc 2 * _ ≤ 2 * (((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1))) := Nat.mul_le_mul_left _ hratio_j
                  _ = _ := by ring
          _ < (2 * (2 * (Nat.factorial j) ^ 2) * (4 * (j * j)).choose (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) :=
              Nat.mul_lt_mul_of_pos_right ih (by positivity)
          _ = 2 * (2 * ((j + 1) ^ 2 * (Nat.factorial j) ^ 2)) * (9 ^ (2 * j + 1) * (4 * (j * j)).choose (j * j)) := by ring
          _ ≤ 2 * (2 * (Nat.factorial (j + 1)) ^ 2) * (4 * ((j + 1) * (j + 1))).choose ((j + 1) * (j + 1)) := by
              rw [hfac]; exact Nat.mul_le_mul_left _ hch
    have hHs : 2 * ((8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1)) <
        2 * (2 * (Nat.factorial (k - 1)) ^ 2) * (4 * (k * k)).choose (k * k - 1) := by
      -- Prove the slightly stronger bound with factor `8 * k^2` on `hH`'s LHS so `hHs` drops out in 3 lines!
      have hH_strong : ∀ j : ℕ, 13 ≤ j →
          2 * (j * j * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j))) <
          2 * (2 * (Nat.factorial j) ^ 2) * (4 * (j * j)).choose (j * j) := by
        intro j hj; induction hj with
        | refl => decide +kernel
        | @step j hle ih =>
          have hj13 : 13 ≤ j := hle
          have hch_lift : ∀ n t : ℕ, 20 ≤ n →
              9 ^ t * (4 * n).choose n ≤ (4 * (n + t)).choose (n + t) := by
            intro n t hn; induction t with
            | zero => simp
            | succ t iht =>
              calc 9 ^ (t + 1) * (4 * n).choose n = 9 * (9 ^ t * (4 * n).choose n) := by ring
                _ ≤ 9 * (4 * (n + t)).choose (n + t) := Nat.mul_le_mul_left _ iht
                _ ≤ (4 * (n + t + 1)).choose (n + t + 1) := choose_4m_step (n + t) (by omega)
                _ = (4 * (n + (t + 1))).choose (n + (t + 1)) := by ring_nf
          have hm_eq : (j + 1) * (j + 1) = j * j + (2 * j + 1) := by ring
          have hch : 9 ^ (2 * j + 1) * (4 * (j * j)).choose (j * j) ≤ (4 * ((j + 1) * (j + 1))).choose ((j + 1) * (j + 1)) := by
            rw [hm_eq]; exact hch_lift (j * j) (2 * j + 1) (by nlinarith)
          have hfac : (Nat.factorial (j + 1)) ^ 2 = (j + 1) ^ 2 * (Nat.factorial j) ^ 2 := by
            rw [Nat.factorial_succ]; ring
          have h512 : (j + 1) ^ (4 * j - 2) ≤ 512 * j ^ (4 * j - 2) := by
            have he : ∀ t : ℕ, 2 * t ≤ j → (j + 1) ^ t ≤ 2 * j ^ t := fun t ht => by
              have hstrong : ∀ s : ℕ, s ≤ j → (j + 1) ^ s * (j - s) ≤ j ^ (s + 1) := by
                intro s hs; induction s with
                | zero => simp
                | succ s ihs =>
                  have hst : (j + 1) * (j - (s + 1)) ≤ j * (j - s) := by
                    zify [show s + 1 ≤ j by omega, show s ≤ j by omega]; nlinarith
                  calc (j + 1) ^ (s + 1) * (j - (s + 1)) = (j + 1) ^ s * ((j + 1) * (j - (s + 1))) := by ring
                    _ ≤ (j + 1) ^ s * (j * (j - s)) := Nat.mul_le_mul_left _ hst
                    _ = j * ((j + 1) ^ s * (j - s)) := by ring
                    _ ≤ j * j ^ (s + 1) := Nat.mul_le_mul_left _ (ihs (by omega))
                    _ = j ^ (s + 2) := by ring
              have hs := hstrong t (by omega)
              have h2j : j ≤ 2 * (j - t) := by omega
              exact Nat.le_of_mul_le_mul_right (by
                calc (j + 1) ^ t * j ≤ (j + 1) ^ t * (2 * (j - t)) := Nat.mul_le_mul_left _ h2j
                  _ = 2 * ((j + 1) ^ t * (j - t)) := by ring
                  _ ≤ 2 * j ^ (t + 1) := Nat.mul_le_mul_left _ hs
                  _ = 2 * j ^ t * j := by ring) (by omega)
            have hhalf_pos : 0 < j / 2 := by omega
            have hchunk := he (j / 2) (by omega)
            have hmod_le := he ((4 * j - 2) % (j / 2)) (by have := Nat.mod_lt (4 * j - 2) hhalf_pos; omega)
            have hdiv_le : (4 * j - 2) / (j / 2) ≤ 8 :=
              Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hhalf_pos).mpr (by omega))
            calc (j + 1) ^ (4 * j - 2)
                = ((j + 1) ^ (j / 2)) ^ ((4 * j - 2) / (j / 2)) * (j + 1) ^ ((4 * j - 2) % (j / 2)) := by
                    rw [← pow_mul, ← pow_add, Nat.div_add_mod]
              _ ≤ (2 * j ^ (j / 2)) ^ ((4 * j - 2) / (j / 2)) * (2 * j ^ ((4 * j - 2) % (j / 2))) :=
                  Nat.mul_le_mul (Nat.pow_le_pow_left hchunk _) hmod_le
              _ = 2 ^ ((4 * j - 2) / (j / 2) + 1) * j ^ (4 * j - 2) := by
                  rw [mul_pow, ← pow_mul, show (2 : ℕ) ^ ((4 * j - 2) / (j / 2)) * j ^ (j / 2 * ((4 * j - 2) / (j / 2))) *
                    (2 * j ^ ((4 * j - 2) % (j / 2))) = (2 ^ ((4 * j - 2) / (j / 2)) * 2) *
                    (j ^ (j / 2 * ((4 * j - 2) / (j / 2))) * j ^ ((4 * j - 2) % (j / 2))) by ring,
                    ← pow_succ, ← pow_add, Nat.div_add_mod]
              _ ≤ 512 * j ^ (4 * j - 2) := Nat.mul_le_mul_right _
                  (by calc 2 ^ ((4 * j - 2) / (j / 2) + 1) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) (by omega)
                        _ = 512 := by norm_num)
          have h65536 : 128 * 512 * (j + 1) ^ 2 * 4 ^ (2 * j + 1) ≤ 9 ^ (2 * j + 1) := by
            have hgrow : ∀ t : ℕ, 13 ≤ t → 128 * 512 * (t + 1) ^ 2 * 4 ^ (2 * t + 1) ≤ 9 ^ (2 * t + 1) := by
              intro t ht; induction ht with
              | refl => decide +kernel
              | @step t htle iht =>
                have ht13 : 13 ≤ t := htle
                have hsq : (t + 2) ^ 2 ≤ 2 * (t + 1) ^ 2 := by nlinarith
                calc 128 * 512 * (t + 1 + 1) ^ 2 * 4 ^ (2 * (t + 1) + 1)
                    = 16 * (128 * 512 * (t + 2) ^ 2 * 4 ^ (2 * t + 1)) := by ring
                  _ ≤ 16 * (128 * 512 * (2 * (t + 1) ^ 2) * 4 ^ (2 * t + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsq))
                  _ = 32 * (128 * 512 * (t + 1) ^ 2 * 4 ^ (2 * t + 1)) := by ring
                  _ ≤ 81 * 9 ^ (2 * t + 1) := Nat.mul_le_mul (by decide) iht
                  _ = 9 ^ (2 * (t + 1) + 1) := by ring
            exact hgrow j hj13
          have hjj : (j + 1) * (j + 1) ≤ 2 * (j * j) := by nlinarith
          have hratio : ((j + 1) * (j + 1)) * ((8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1))) ≤
              (j * j * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j))) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) := by
            have hlhs : ((j + 1) * (j + 1)) * ((8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1))) =
                (8 ^ (2 * j - 1) * 4 ^ (j * j)) * (((j + 1) * (j + 1)) * (64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (j + 1) ^ (4 * j - 2))) := by
              have hp : ((j + 1) * (j + 1)) ^ (2 * j - 1) = (j + 1) ^ (4 * j - 2) := by
                rw [← pow_two, ← pow_mul]; congr 1; omega
              rw [show 2 * (j + 1) - 1 = (2 * j - 1) + 2 by omega, pow_add, mul_pow, hp, hm_eq, pow_add]
              ring
            have hrhs_eq : (j * j * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j))) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) =
                (8 ^ (2 * j - 1) * 4 ^ (j * j)) * ((j * j) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1) * j ^ (4 * j - 2))) := by
              rw [mul_pow, show (j * j) ^ (2 * j - 1) = j ^ (4 * j - 2) by rw [← pow_two, ← pow_mul]; congr 1; omega]; ring
            rw [hlhs, hrhs_eq]; apply Nat.mul_le_mul_left
            calc ((j + 1) * (j + 1)) * (64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (j + 1) ^ (4 * j - 2))
                ≤ (2 * (j * j)) * (64 * (j + 1) ^ 4 * 4 ^ (2 * j + 1) * (512 * j ^ (4 * j - 2))) :=
                  Nat.mul_le_mul hjj (Nat.mul_le_mul_left _ h512)
              _ = (j * j) * ((j + 1) ^ 2 * (128 * 512 * (j + 1) ^ 2 * 4 ^ (2 * j + 1)) * j ^ (4 * j - 2)) := by ring
              _ ≤ (j * j) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1) * j ^ (4 * j - 2)) :=
                  Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h65536))
          calc 2 * (((j + 1) * (j + 1)) * ((8 * ((j + 1) * (j + 1))) ^ (2 * (j + 1) - 1) * 4 ^ ((j + 1) * (j + 1))))
              ≤ (2 * (j * j * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j)))) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) := by
                  calc 2 * _ ≤ 2 * ((j * j * ((8 * (j * j)) ^ (2 * j - 1) * 4 ^ (j * j))) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1))) := Nat.mul_le_mul_left _ hratio
                    _ = _ := by ring
            _ < (2 * (2 * (Nat.factorial j) ^ 2) * (4 * (j * j)).choose (j * j)) * ((j + 1) ^ 2 * 9 ^ (2 * j + 1)) :=
                Nat.mul_lt_mul_of_pos_right ih (by positivity)
            _ = 2 * (2 * ((j + 1) ^ 2 * (Nat.factorial j) ^ 2)) * (9 ^ (2 * j + 1) * (4 * (j * j)).choose (j * j)) := by ring
            _ ≤ 2 * (2 * (Nat.factorial (j + 1)) ^ 2) * (4 * ((j + 1) * (j + 1))).choose ((j + 1) * (j + 1)) := by
                rw [hfac]; exact Nat.mul_le_mul_left _ hch
      -- Deduce hHs directly from hH_strong!
      have hkk1 : 1 ≤ k * k := by nlinarith
      have hrel : (4 * (k * k)).choose (k * k - 1) * (3 * (k * k) + 1) = (4 * (k * k)).choose (k * k) * (k * k) := by
        have h := Nat.choose_succ_right_eq (4 * (k * k)) (k * k - 1)
        rw [show k * k - 1 + 1 = k * k by omega, show 4 * (k * k) - (k * k - 1) = 3 * (k * k) + 1 by omega] at h
        exact h.symm
      have hfac_k : (Nat.factorial k) ^ 2 = k ^ 2 * (Nat.factorial (k - 1)) ^ 2 := by
        have hkfac : Nat.factorial k = k * Nat.factorial (k - 1) := (Nat.mul_factorial_pred (show k ≠ 0 by omega)).symm
        rw [hkfac]; ring
      have hlhs_rel : (3 * (k * k) + 1) * (2 * ((8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1))) ≤
          2 * (k * k * ((8 * (k * k)) ^ (2 * k - 1) * 4 ^ (k * k))) := by
        have h8 : (8 * (k * k)) ^ (2 * k - 1) = (8 * (k * k)) ^ (2 * k - 2) * (8 * (k * k)) := by
          rw [← pow_succ, show 2 * k - 2 + 1 = 2 * k - 1 by omega]
        have h4 : 4 ^ (k * k) = 4 ^ (k * k - 1) * 4 := by
          rw [← pow_succ, show k * k - 1 + 1 = k * k by omega]
        rw [h8, h4]
        set A := (8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1)
        calc (3 * (k * k) + 1) * (2 * A)
            ≤ (32 * (k * k)) * (2 * A) := Nat.mul_le_mul_right _ (by nlinarith)
          _ = 2 * (k * k * ((8 * (k * k)) ^ (2 * k - 2) * (8 * (k * k)) * (4 ^ (k * k - 1) * 4))) := by dsimp [A]; ring
      have hmul : (3 * (k * k) + 1) * (2 * ((8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1))) <
          (3 * (k * k) + 1) * (2 * (2 * (Nat.factorial (k - 1)) ^ 2) * (4 * (k * k)).choose (k * k - 1)) := by
        calc _ ≤ 2 * (k * k * ((8 * (k * k)) ^ (2 * k - 1) * 4 ^ (k * k))) := hlhs_rel
          _ < 2 * (2 * (Nat.factorial k) ^ 2) * (4 * (k * k)).choose (k * k) := hH_strong k hk
          _ = 2 * (2 * (Nat.factorial (k - 1)) ^ 2) * ((4 * (k * k)).choose (k * k) * (k * k)) := by rw [hfac_k]; ring
          _ = 2 * (2 * (Nat.factorial (k - 1)) ^ 2) * ((4 * (k * k)).choose (k * k - 1) * (3 * (k * k) + 1)) := by rw [hrel]
          _ = _ := by ring
      exact lt_of_mul_lt_mul_left hmul (by omega)
    -- Combine hH and hHs: N1 * D2 + N2 * D1 < D1 * D2!
    set N1 := (8 * (k * k)) ^ (2 * k - 1) * 4 ^ (k * k)
    set N2 := (8 * (k * k)) ^ (2 * k - 2) * (k * k) * 4 ^ (k * k - 1)
    set D1 := 2 * (2 * (Nat.factorial k) ^ 2) * (4 * (k * k)).choose (k * k)
    set D2 := 2 * (2 * (Nat.factorial (k - 1)) ^ 2) * (4 * (k * k)).choose (k * k - 1)
    have h1 : 2 * N1 < D1 := hH k hk
    have h2 : 2 * N2 < D2 := hHs
    nlinarith

/-- **Universal Bipartite Disproof for all `a ≥ 13`** (pure `D_N` at `r = 4`!). -/
theorem not_hasBalancedRainbowProperty_Kaa_ge_13 (a : ℕ) (ha : 13 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphKab a a) := by
  -- Apply exists_rainbow_free_cyclic_two_of_bound + not_hasBalancedRainbowProperty_of_Kab_base!
  have hbase_free : ∃ c₀ : BalancedColoring (2 * 4 * (a * a) + 1) (a * a) (2 * 4),
      ¬ HasRainbow c₀ (graphKab a a) ∧ ¬ HasRainbow c₀ (graphKabContract a a) := by
    rcases exists_aut_Kaa a (by omega) with ⟨Aut1, hAc1, hAa1⟩
    rcases exists_aut_KaaContract a (by omega) with ⟨Aut2, hAc2, hAa2⟩
    let v1 : Fin (a + a) := ⟨0, by omega⟩
    let v2 : Fin (a + a - 1) := ⟨0, by omega⟩
    have hId1 : (Idist0 (r := 4) (m := a * a) (graphKab a a) v1).card ≤ (8 * (a * a)) ^ (2 * a - 1) := by
      have := card_Idist0_le_pow (r := 4) (m := a * a) (graphKab a a) v1
      simpa [show a + a = 2 * a by omega, show 2 * 4 * (a * a) = 8 * (a * a) by ring] using this
    have hId2 : (Idist0 (r := 4) (m := a * a) (graphKabContract a a) v2).card ≤ (8 * (a * a)) ^ (2 * a - 2) := by
      have := card_Idist0_le_pow (r := 4) (m := a * a) (graphKabContract a a) v2
      simpa [show a + a - 1 - 1 = 2 * a - 2 by omega, show 2 * 4 * (a * a) = 8 * (a * a) by ring] using this
    have hch_sub : (a * a).choose (a * a - 1) = a * a := by
      have haa : 1 ≤ a * a := by nlinarith
      rw [← Nat.choose_symm (by omega : a * a - 1 ≤ a * a), show a * a - (a * a - 1) = 1 by omega, Nat.choose_one_right]
    have hbound :
        ((Idist0 (r := 4) (m := a * a) (graphKab a a) v1).card * (a * a).choose (a * a) * 4 ^ (a * a)) *
          (2 * Aut2.card * (4 * (a * a)).choose (a * a - 1)) +
        ((Idist0 (r := 4) (m := a * a) (graphKabContract a a) v2).card * (a * a).choose (a * a - 1) * 4 ^ (a * a - 1)) *
          (2 * Aut1.card * (4 * (a * a)).choose (a * a)) <
        (2 * Aut1.card * (4 * (a * a)).choose (a * a)) * (2 * Aut2.card * (4 * (a * a)).choose (a * a - 1)) := by
      rw [hAc1, hAc2, Nat.choose_self, mul_one, hch_sub]
      have ha1 := Nat.mul_le_mul_right (2 * (2 * (Nat.factorial (a - 1)) ^ 2) * (4 * (a * a)).choose (a * a - 1))
        (Nat.mul_le_mul_right (4 ^ (a * a)) hId1)
      have ha2 := Nat.mul_le_mul_right (2 * (2 * (Nat.factorial a) ^ 2) * (4 * (a * a)).choose (a * a))
        (Nat.mul_le_mul_right (4 ^ (a * a - 1)) (Nat.mul_le_mul_right (a * a) hId2))
      exact lt_of_le_of_lt (Nat.add_le_add ha1 ha2) (harith_Kaa_ge_13 a ha)
    have hΔ1 : ∃ u : Fin (a + a), 2 ≤ ((graphKab a a).neighborFinset u).card := ⟨v1, by
      have : ({⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin (a + a))) ⊆ (graphKab a a).neighborFinset v1 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by change (0 < a) ≠ _; simp [show 0 < a by omega])
      have h2 : ({⟨a, by omega⟩, ⟨a + 1, by omega⟩} : Finset (Fin (a + a))).card = 2 := by
        simp [Fin.ext_iff]
      exact h2 ▸ Finset.card_le_card this⟩
    have hΔ2 : ∃ u : Fin (a + a - 1), 2 ≤ ((graphKabContract a a).neighborFinset u).card := ⟨v2, by
      have : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (a + a - 1))) ⊆ (graphKabContract a a).neighborFinset v2 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨by simp [v2, Fin.ext_iff], Or.inl rfl⟩
      have h2 : ({⟨1, by omega⟩, ⟨2, by omega⟩} : Finset (Fin (a + a - 1))).card = 2 := by
        simp [Fin.ext_iff]
      exact h2 ▸ Finset.card_le_card this⟩
    have haa2 : 2 ≤ a * a := by nlinarith
    exact exists_rainbow_free_cyclic_two_of_bound (by omega) (by decide)
      (by omega) (le_refl _) (by omega) (by omega)
      (graphKab a a) v1 (graphKabContract a a) v2
      (card_edges_graphKab a a) (card_edges_graphKabContract (by omega) (by omega))
      hΔ1 hΔ2 Aut1 hAa1 Aut2 hAa2 hbound
  rcases hbase_free with ⟨c₀, h1, h2⟩
  have hord : 2 * 4 * (a * a) + 1 = a * a * 8 + 1 := by ring
  have hcast : ∀ (n n' : ℕ) (hn : n = n') (c : BalancedColoring n (a * a) 8),
      ¬ HasRainbow c (graphKab a a) → ¬ HasRainbow c (graphKabContract a a) →
      ¬ HasRainbow (hn ▸ c) (graphKab a a) ∧ ¬ HasRainbow (hn ▸ c) (graphKabContract a a) := by
    intro n n' hn c ha1 ha2; subst hn; exact ⟨ha1, ha2⟩
  have hp := hcast _ _ hord c₀ h1 h2
  exact not_hasBalancedRainbowProperty_of_Kab_base (by omega) (by omega) (by decide) (hord ▸ c₀) hp.1 hp.2

/-! ### Section 6b: `K_{12,12}` via Pair `N2Bound` & Universal Bipartite Disproof `∀ a ≥ 12` -/

section K12_12

/-- Finite Bonferroni inequality: `∑_i |T_i| ≤ |⋃_i T_i| + ∑_{i < j} |T_i ∩ T_j|`. -/
theorem finset_bonferroni_le {α : Type*} [DecidableEq α] (p : ℕ) (T : Fin p → Finset α) :
    ∑ i : Fin p, (T i).card ≤
      (Finset.univ.biUnion T).card +
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T i ∩ T j).card := by
  induction p with
  | zero => simp
  | succ p ih =>
    let T' : Fin p → Finset α := fun i => T i.castSucc
    let last := T (Fin.last p)
    have hih := ih T'
    have hun : Finset.univ.biUnion T = Finset.univ.biUnion T' ∪ last := by
      ext x; simp only [mem_biUnion, mem_univ, true_and, mem_union, T', last]
      constructor
      · rintro ⟨i, hi⟩
        cases i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast j => exact Or.inl ⟨j, hi⟩
      · rintro (⟨j, hj⟩ | hl)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last p, hl⟩
    have hsumT : ∑ i : Fin (p + 1), (T i).card = ∑ i : Fin p, (T' i).card + last.card :=
      Fin.sum_univ_castSucc _
    have hinter_last : (Finset.univ.biUnion T' ∩ last).card ≤ ∑ i : Fin p, (T' i ∩ last).card := by
      rw [Finset.biUnion_inter]
      exact Finset.card_biUnion_le
    have hpair_split :
        ∑ i : Fin (p + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => i < j), (T i ∩ T j).card =
        (∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T' i ∩ T' j).card) +
        ∑ i : Fin p, (T' i ∩ last).card := by
      rw [Fin.sum_univ_castSucc]
      have hlast0 : ∑ j ∈ Finset.univ.filter (fun j : Fin (p + 1) => Fin.last p < j), (T (Fin.last p) ∩ T j).card = 0 := by
        have : Finset.univ.filter (fun j : Fin (p + 1) => Fin.last p < j) = ∅ := by
          ext j; simp [not_lt.mpr (Fin.le_last j)]
        rw [this, Finset.sum_empty]
      rw [hlast0, add_zero, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : Finset.univ.filter (fun j : Fin (p + 1) => i.castSucc < j) =
          insert (Fin.last p) ((Finset.univ.filter (fun j : Fin p => i < j)).image Fin.castSucc) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_image]
        cases j using Fin.lastCases with
        | last => simp [Fin.castSucc_lt_last]
        | cast k =>
          simp only [Fin.castSucc_ne_last, false_or, Fin.castSucc_lt_castSucc_iff]
          constructor
          · intro h; exact ⟨k, h, rfl⟩
          · rintro ⟨k', h, heq⟩; exact (Fin.castSucc_injective _ heq) ▸ h
      rw [hfilt, Finset.sum_insert (by simp [Fin.castSucc_ne_last]),
          Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_injective _ h), add_comm]
    have hcard_un := Finset.card_union_add_card_inter (Finset.univ.biUnion T') last
    rw [← hun] at hcard_un
    rw [hsumT, hpair_split]
    omega

/-- Corollary: `|univ \ ⋃_i T i| ≤ N - ∑_i |T i| + ∑_{i<j} |T i ∩ T j|` (when `∑_i |T i| ≤ N`). -/
lemma card_compl_biUnion_le {α : Type*} [Fintype α] [DecidableEq α] {p : ℕ}
    (T : Fin p → Finset α) (sum_lb : ℕ) (hsum : sum_lb ≤ ∑ i : Fin p, (T i).card)
    (hle : sum_lb ≤ Fintype.card α) :
    (Finset.univ \ Finset.univ.biUnion T).card ≤
      Fintype.card α - sum_lb +
      ∑ i : Fin p, ∑ j ∈ Finset.univ.filter (fun j : Fin p => i < j), (T i ∩ T j).card := by
  have hbon := finset_bonferroni_le p T
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.biUnion T))
  rw [Finset.card_univ] at hsd
  omega

/-- Closed-form Pair `(y, z)` upper bound (for `¬ 2 ∣ N ∧ ¬ 3 ∣ N`). -/
def N2Bound (N f0 d : ℕ) : ℕ :=
  (N - f0) * (N - 2 * f0 - 2 * d) + (f0 * f0 - 3 * f0 + 2) + 2 * d * (f0 - 1) + d * d

/-- Helper: unique solution to `c * x = b` in `ZMod N` when `Nat.Coprime c N`. -/
lemma unique_sol_mul_zmod {N c : ℕ} (hcop : Nat.Coprime c N) (b : ZMod N) :
    ∀ x y : ZMod N, (c : ZMod N) * x = b → (c : ZMod N) * y = b → x = y := by
  have hu : IsUnit ((c : ℕ) : ZMod N) := (ZMod.isUnit_iff_coprime c N).mpr hcop
  intro x y hx hy
  have : (c : ZMod N) * (x - y) = 0 := by linear_combination hx - hy
  exact sub_eq_zero.mp (hu.mul_right_eq_zero.mp this)

lemma coprime_two_of_odd {N : ℕ} (h2 : ¬ 2 ∣ N) : Nat.Coprime 2 N :=
  (Nat.prime_two.coprime_iff_not_dvd).mpr h2

lemma coprime_three_of_not_dvd {N : ℕ} (h3 : ¬ 3 ∣ N) : Nat.Coprime 3 N :=
  (Nat.prime_three.coprime_iff_not_dvd).mpr h3

/-- **Block 0 Exact Upper Bound**: For `N = 2*r*m + 1` with `¬ 3 ∣ N`, the number of pairs
`(B0, C0)` forming a distinct-distance triangle `(0, B0, C0)` is `≤ (N - 1) * (N - 5)`. -/
theorem card_block0_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1)) :
    (Finset.univ.filter (fun p : ZMod (2 * r * m + 1) × ZMod (2 * r * m + 1) =>
      p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
      absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
      absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
      absDist r m 0 p.2 ≠ absDist r m p.1 p.2)).card ≤
    (2 * r * m + 1 - 1) * (2 * r * m + 1 - 5) := by
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have h2 : ¬ 2 ∣ N := by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega
  have hcop2 := coprime_two_of_odd h2
  have hcop3 := coprime_three_of_not_dvd h3
  by_cases hN_ge5 : 5 ≤ N
  swap
  · have hN_eq1 : N = 1 := by
      have : N = 1 ∨ N = 3 := by dsimp [N] at hN_ge5 ⊢; omega
      rcases this with h | h
      · exact h
      · exfalso; have : 2 * r * m + 1 = 3 := h; rw [this] at h3; exact h3 (by decide)
    have hempty : Finset.univ.filter (fun p : ZMod N × ZMod N =>
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
        absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
        absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
        absDist r m 0 p.2 ≠ absDist r m p.1 p.2) = ∅ := by
      ext p; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, _⟩; apply h1
      have : Subsingleton (ZMod N) := by rw [hN_eq1]; infer_instance
      exact Subsingleton.elim p.1 0
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  let S := Finset.univ.filter (fun p : ZMod N × ZMod N =>
    p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
    absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
    absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
    absDist r m 0 p.2 ≠ absDist r m p.1 p.2)
  have hsplit : S.card = ∑ B ∈ Finset.univ.erase (0 : ZMod N),
      (Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C)).card := by
    have h1 : S = (Finset.univ.erase (0 : ZMod N)).biUnion (fun B =>
        (Finset.univ.filter (fun C : ZMod N =>
          C ≠ 0 ∧ C ≠ B ∧
          absDist r m 0 B ≠ absDist r m 0 C ∧
          absDist r m 0 B ≠ absDist r m B C ∧
          absDist r m 0 C ≠ absDist r m B C)).image (fun C => (B, C))) := by
      ext ⟨B, C⟩; simp only [S, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase, ne_eq,
        and_true, mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨B, h.1, C, h.2, rfl, rfl⟩
      · rintro ⟨B', hB', C', hC', rfl, rfl⟩; exact ⟨hB', hC'⟩
    rw [h1, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun B _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro B1 _ B2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      rcases mem_image.mp h1 with ⟨_, _, e1⟩
      rcases mem_image.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj (e1.trans e2.symm)).1)
  have hfix : ∀ B ∈ Finset.univ.erase (0 : ZMod N),
      (Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C)).card ≤ N - 5 := by
    intro B hB
    have hB0 : B ≠ 0 := (mem_erase.mp hB).1
    let halfB : ZMod N := ((2 : ZMod N)⁻¹) * B
    have h2half : (2 : ZMod N) * halfB = B := by
      have hu : IsUnit (2 : ZMod N) := (ZMod.isUnit_iff_coprime 2 N).mpr hcop2
      dsimp [halfB]; rw [← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul]
    let Forb : Finset (ZMod N) := {0, B, -B, 2 * B, halfB}
    have hF_card : Forb.card = 5 := by
      have hne_0B : (0 : ZMod N) ≠ B := hB0.symm
      have hne_0nB : (0 : ZMod N) ≠ -B := fun h => hB0 (neg_eq_zero.mp h.symm)
      have hne_02B : (0 : ZMod N) ≠ 2 * B := fun h =>
        hB0 (unique_sol_mul_zmod hcop2 0 B 0 (by simpa using h.symm) (by simp))
      have hne_0h : (0 : ZMod N) ≠ halfB := fun h => hB0 (by rw [← h2half, ← h, mul_zero])
      have hne_BnB : B ≠ -B := fun h =>
        hB0 (unique_sol_mul_zmod hcop2 0 B 0 (by linear_combination h) (by simp))
      have hne_B2B : B ≠ 2 * B := fun h => hB0 (by linear_combination -h)
      have hne_Bh : B ≠ halfB := fun h =>
        hB0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination this)
      have hne_nB2B : -B ≠ 2 * B := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by linear_combination -h) (by simp))
      have hne_nBh : -B ≠ halfB := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination -this) (by simp))
      have hne_2Bh : 2 * B ≠ halfB := fun h =>
        hB0 (unique_sol_mul_zmod hcop3 0 B 0 (by have := congrArg (2 * ·) h; rw [h2half] at this; linear_combination this) (by simp))
      have hcard5 : ∀ (a b c d e : ZMod N),
          a ≠ b → a ≠ c → a ≠ d → a ≠ e →
          b ≠ c → b ≠ d → b ≠ e →
          c ≠ d → c ≠ e → d ≠ e →
          ({a, b, c, d, e} : Finset (ZMod N)).card = 5 := by
        intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, hac, had, hae⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hbc, hbd, hbe⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hcd, hce⟩)]
        rw [Finset.card_insert_of_notMem (by simp only [mem_singleton]; exact hde)]
        rw [Finset.card_singleton]
      exact hcard5 0 B (-B) (2 * B) halfB hne_0B hne_0nB hne_02B hne_0h hne_BnB hne_B2B hne_Bh hne_nB2B hne_nBh hne_2Bh
    have hsub : Finset.univ.filter (fun C : ZMod N =>
        C ≠ 0 ∧ C ≠ B ∧
        absDist r m 0 B ≠ absDist r m 0 C ∧
        absDist r m 0 B ≠ absDist r m B C ∧
        absDist r m 0 C ≠ absDist r m B C) ⊆ Finset.univ \ Forb := by
      intro C hC
      rcases (mem_filter.mp hC).2 with ⟨hC0, hCB, hd1, hd2, hd3⟩
      refine mem_sdiff.mpr ⟨mem_univ C, ?_⟩
      simp only [Forb, mem_insert, mem_singleton, not_or]
      refine ⟨hC0, hCB, ?_, ?_, ?_⟩
      · intro h; apply hd1; rw [absDist_eq_iff]; right; rw [h]; ring
      · intro h; apply hd2; rw [absDist_eq_iff]; left; rw [h]; ring
      · intro h; apply hd3; rw [absDist_eq_iff]; right; rw [h]; linear_combination -h2half
    calc _ ≤ (Finset.univ \ Forb).card := Finset.card_le_card hsub
      _ = N - 5 := by rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card, hF_card]
  rw [hsplit]
  calc ∑ B ∈ Finset.univ.erase (0 : ZMod N), _
      ≤ ∑ _B ∈ Finset.univ.erase (0 : ZMod N), (N - 5) := Finset.sum_le_sum hfix
    _ = (N - 1) * (N - 5) := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card, smul_eq_mul]

open Classical in
/-- **Pair `(y, z)` Inclusion–Exclusion Upper Bound (`N2Bound`)**. -/
theorem card_valid_pair_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (F₀ : Finset (ZMod (2 * r * m + 1))) (h0F : (0 : ZMod (2 * r * m + 1)) ∈ F₀)
    (hFsym : ∀ u ∈ F₀, -u ∈ F₀)
    (B : Finset (ZMod (2 * r * m + 1))) (c₁ : ZMod (2 * r * m + 1)) (hc₁ : c₁ ∈ B)
    (hN_ge : 2 * F₀.card + 2 * B.card ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (Finset.univ.filter (fun p : ZMod N × ZMod N =>
      (∀ b ∈ B, p.1 - b ∉ F₀) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2 - c₁ ∉ F₀) ∧ (p.2 - p.1 ∉ F₀) ∧
      (∀ b ∈ B, p.2 ≠ c₁ + b - p.1) ∧ (∀ b ∈ B, p.2 ≠ 2 * p.1 - b))).card ≤
    N2Bound (2 * r * m + 1) F₀.card B.card := by
  intro N
  have : NeZero N := ⟨by omega⟩
  have hcop2 := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega : ¬ 2 ∣ N)
  have hcop3 := coprime_three_of_not_dvd h3
  set f0 := F₀.card
  set d := B.card
  have hf0_pos : 1 ≤ f0 := Finset.card_pos.mpr ⟨0, h0F⟩
  let Y : Finset (ZMod N) := Finset.univ.filter (fun y =>
    (∀ b ∈ B, y - b ∉ F₀) ∧
    (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b'))
  have hY_le : Y.card ≤ N - f0 := by
    have hsub : Y ⊆ Finset.univ \ F₀.image (fun u => c₁ + u) := fun y hy => by
      refine mem_sdiff.mpr ⟨mem_univ y, ?_⟩
      rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩
      exact (mem_filter.mp hy).2.1 c₁ hc₁ (by simpa using hu)
    calc Y.card ≤ (Finset.univ \ F₀.image (fun u => c₁ + u)).card := Finset.card_le_card hsub
      _ = N - f0 := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_image_of_injective _ (add_right_injective c₁)]
  let S1 : Finset (ZMod N) := F₀.image (fun u => c₁ + u)
  let S2 (y : ZMod N) : Finset (ZMod N) := F₀.image (fun u => y + u)
  let S3 (y : ZMod N) : Finset (ZMod N) := B.image (fun b => c₁ + b - y)
  let S4 (y : ZMod N) : Finset (ZMod N) := B.image (fun b => 2 * y - b)
  have hcard_S1 : S1.card = f0 := Finset.card_image_of_injective _ (add_right_injective c₁)
  have hcard_S2 : ∀ y, (S2 y).card = f0 := fun y => Finset.card_image_of_injective _ (add_right_injective y)
  have hcard_S3 : ∀ y, (S3 y).card = d := fun y => Finset.card_image_of_injective _ fun b₁ b₂ h => by
    linear_combination h
  have hcard_S4 : ∀ y, (S4 y).card = d := fun y => Finset.card_image_of_injective _ fun b₁ b₂ h => by
    linear_combination -h
  have hper_y : ∀ y ∈ Y,
      (Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b))).card ≤
      (N - 2 * f0 - 2 * d) + (S1 ∩ S2 y).card + (S1 ∩ S4 y).card + (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card := by
    intro y hy
    have hynF := (mem_filter.mp hy).2.1
    let T : Fin 4 → Finset (ZMod N)
      | ⟨0, _⟩ => S1
      | ⟨1, _⟩ => S2 y
      | ⟨2, _⟩ => S3 y
      | ⟨3, _⟩ => S4 y
    have hsumT : ∑ i : Fin 4, (T i).card = 2 * f0 + 2 * d := by
      simp [Fin.sum_univ_four, T, hcard_S1, hcard_S2 y, hcard_S3 y, hcard_S4 y]; ring
    have h13 : S1 ∩ S3 y = ∅ := by
      ext z; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro h1 h3
      rcases mem_image.mp h1 with ⟨u, hu, rfl⟩
      rcases mem_image.mp h3 with ⟨b, hb, heq⟩
      exact hynF b hb (by have h := hFsym u hu; rwa [show y - b = -u by linear_combination -heq])
    have h24 : S2 y ∩ S4 y = ∅ := by
      ext z; simp only [mem_inter, Finset.notMem_empty, iff_false, not_and]
      intro h2 h4
      rcases mem_image.mp h2 with ⟨u, hu, rfl⟩
      rcases mem_image.mp h4 with ⟨b, hb, heq⟩
      exact hynF b hb (by rwa [show y - b = u by linear_combination heq])
    have hpairs : ∑ i : Fin 4, ∑ j ∈ Finset.univ.filter (fun j : Fin 4 => i < j), (T i ∩ T j).card =
        (S1 ∩ S2 y).card + (S1 ∩ S4 y).card + (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card := by
      rw [Fin.sum_univ_four]
      have f0' : Finset.univ.filter (fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
      have f1' : Finset.univ.filter (fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
      have f2' : Finset.univ.filter (fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
      have f3' : Finset.univ.filter (fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
      rw [f0', f1', f2', f3']
      simp [T, h13, h24]
    have hsub : Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) ⊆
        Finset.univ \ Finset.univ.biUnion T := by
      intro z hz
      rcases (mem_filter.mp hz).2 with ⟨h1, h2, h3, h4⟩
      refine mem_sdiff.mpr ⟨mem_univ z, ?_⟩
      simp only [mem_biUnion, mem_univ, true_and, not_exists]
      intro i; fin_cases i
      · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h1 (by simpa using hu)
      · rintro hm; rcases mem_image.mp hm with ⟨u, hu, rfl⟩; exact h2 (by simpa using hu)
      · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h3 b hb rfl
      · rintro hm; rcases mem_image.mp hm with ⟨b, hb, rfl⟩; exact h4 b hb rfl
    have hcompl := card_compl_biUnion_le T (2 * f0 + 2 * d) (le_of_eq hsumT.symm)
      (by rwa [ZMod.card])
    rw [ZMod.card, hpairs] at hcompl
    have hres := (Finset.card_le_card hsub).trans hcompl
    omega
  have hsum_12 : ∑ y ∈ Y, (S1 ∩ S2 y).card ≤ f0 * f0 - 3 * f0 + 2 := by
    let Pairs := ((F₀.erase 0) ×ˢ (F₀.erase 0)).filter (fun p => p.1 ≠ p.2)
    have hP_card : Pairs.card ≤ f0 * f0 - 3 * f0 + 2 := by
      have h1 : Pairs.card = (F₀.erase 0).card * ((F₀.erase 0).card - 1) := by
        have hsp : Pairs.card = ∑ u ∈ F₀.erase 0, ((F₀.erase 0).erase u).card := by
          have heq : Pairs = (F₀.erase 0).biUnion (fun u => ((F₀.erase 0).erase u).image (fun v => (u, v))) := by
            ext ⟨u, v⟩; simp only [Pairs, mem_filter, mem_product, mem_biUnion, mem_image, mem_erase, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨hu, hv⟩, hne⟩; exact ⟨u, hu, v, ⟨hne.symm, hv⟩, rfl, rfl⟩
            · rintro ⟨u', hu', v', ⟨hne, hv'⟩, rfl, rfl⟩; exact ⟨⟨hu', hv'⟩, hne.symm⟩
          rw [heq, Finset.card_biUnion]
          · exact Finset.sum_congr rfl fun u _ => Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
          · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
            rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
            exact hne (Prod.mk.inj (e1.trans e2.symm)).1
        rw [hsp]
        have : ∀ u ∈ F₀.erase 0, ((F₀.erase 0).erase u).card = (F₀.erase 0).card - 1 :=
          fun u hu => Finset.card_erase_of_mem hu
        rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
      rw [h1, Finset.card_erase_of_mem h0F]
      have h_alg : ∀ n : ℕ, 1 ≤ n → (n - 1) * (n - 1 - 1) ≤ n * n - 3 * n + 2 := by
        intro n hn
        match n with
        | 0 => exact absurd hn (by decide)
        | 1 => decide
        | 2 => decide
        | n + 3 =>
          apply le_of_eq
          simp only [show n + 3 - 1 = n + 2 by omega, show n + 2 - 1 = n + 1 by omega]
          zify [(show 3 * (n + 3) ≤ (n + 3) * (n + 3) by nlinarith)]
          ring
      exact h_alg f0 hf0_pos
    have hsum_eq : ∑ y ∈ Y, (S1 ∩ S2 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S1 ∧ p.2 ∈ S2 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    refine le_trans ?_ hP_card
    rw [hsum_eq]
    refine Finset.card_le_card_of_injOn (fun p => (p.2 - c₁, p.2 - p.1)) ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, h1, h2⟩
      have hy := (mem_product.mp hprod).1
      have hynF := (mem_filter.mp hy).2.1 c₁ hc₁
      have hu1 : z - c₁ ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, heq⟩; rw [show z - c₁ = u by linear_combination -heq]; exact hu
      have hu2 : z - y ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, heq⟩; rw [show z - y = u by linear_combination -heq]; exact hu
      have hne1 : z - c₁ ≠ 0 := fun h => hynF (by
        have : y - c₁ = -(z - y) := by linear_combination h
        rw [this]; exact hFsym _ hu2)
      have hne2 : z - y ≠ 0 := fun h => hynF (by
        have : y - c₁ = z - c₁ := by linear_combination -h
        rw [this]; exact hu1)
      have hne12 : z - c₁ ≠ z - y := fun h => hynF (by
        have : y - c₁ = 0 := by linear_combination h
        rw [this]; exact h0F)
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_erase.mpr ⟨hne1, hu1⟩, mem_erase.mpr ⟨hne2, hu2⟩⟩, hne12⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have hz : z₁ = z₂ := by linear_combination e1
      have hy : y₁ = y₂ := by linear_combination e1 - e2
      exact Prod.ext hy hz
  have hsum_14 : ∑ y ∈ Y, (S1 ∩ S4 y).card ≤ d * (f0 - 1) := by
    have hsum_eq : ∑ y ∈ Y, (S1 ∩ S4 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S1 ∧ p.2 ∈ S4 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq]
    have hbd : (B ×ˢ F₀.erase 0).card = d * (f0 - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem h0F]
    rw [← hbd]
    let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (2 * p.1 - p.2, p.2 - c₁)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, h1, h4⟩
      have hy := (mem_product.mp hprod).1
      have hynF := (mem_filter.mp hy).2.1
      have hdist := (mem_filter.mp hy).2.2
      have hu : z - c₁ ∈ F₀ := by rcases mem_image.mp h1 with ⟨u, hu, heq⟩; rw [show z - c₁ = u by linear_combination -heq]; exact hu
      have hb : 2 * y - z ∈ B := by rcases mem_image.mp h4 with ⟨b, hb, heq⟩; rw [show 2 * y - z = b by linear_combination heq]; exact hb
      have hu0 : z - c₁ ≠ 0 := fun h => by
        have hz : z = c₁ := sub_eq_zero.mp h
        by_cases hbc : 2 * y - z = c₁
        · have : y = c₁ := unique_sol_mul_zmod hcop2 (2 * c₁) y c₁ (by linear_combination hbc + hz) (by ring)
          exact hynF c₁ hc₁ (by rw [this, sub_self]; exact h0F)
        · apply hdist c₁ hc₁ (2 * y - z) hb (Ne.symm hbc)
          rw [absDist_eq_iff]; right; linear_combination hz
      exact mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨eb, eu⟩
      have hz : z₁ = z₂ := by linear_combination eu
      have hy : y₁ = y₂ := unique_sol_mul_zmod hcop2 (2 * y₂) y₁ y₂ (by linear_combination eb + hz) (by ring)
      exact Prod.ext hy hz
  have hsum_23 : ∑ y ∈ Y, (S2 y ∩ S3 y).card ≤ d * (f0 - 1) := by
    have hsum_eq : ∑ y ∈ Y, (S2 y ∩ S3 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S2 p.1 ∧ p.2 ∈ S3 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq]
    have hbd : (B ×ˢ F₀.erase 0).card = d * (f0 - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem h0F]
    rw [← hbd]
    let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.2 + p.1 - c₁, p.2 - p.1)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨hprod, h2, h3⟩
      have hy := (mem_product.mp hprod).1
      have hynF := (mem_filter.mp hy).2.1
      have hdist := (mem_filter.mp hy).2.2
      have hu : z - y ∈ F₀ := by rcases mem_image.mp h2 with ⟨u, hu, heq⟩; rw [show z - y = u by linear_combination -heq]; exact hu
      have hb : z + y - c₁ ∈ B := by rcases mem_image.mp h3 with ⟨b, hb, heq⟩; rw [show z + y - c₁ = b by linear_combination -heq]; exact hb
      have hu0 : z - y ≠ 0 := fun h => by
        have hz : z = y := sub_eq_zero.mp h
        by_cases hbc : z + y - c₁ = c₁
        · have : y = c₁ := unique_sol_mul_zmod hcop2 (2 * c₁) y c₁ (by linear_combination hbc - hz) (by ring)
          exact hynF c₁ hc₁ (by rw [this, sub_self]; exact h0F)
        · apply hdist c₁ hc₁ (z + y - c₁) hb (Ne.symm hbc)
          rw [absDist_eq_iff]; right; linear_combination -hz
      exact mem_product.mpr ⟨hb, mem_erase.mpr ⟨hu0, hu⟩⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨eb, eu⟩
      have hy : y₁ = y₂ := unique_sol_mul_zmod hcop2 (2 * y₂) y₁ y₂ (by linear_combination eb - eu) (by ring)
      have hz : z₁ = z₂ := by linear_combination eu + hy
      exact Prod.ext hy hz
  have hsum_34 : ∑ y ∈ Y, (S3 y ∩ S4 y).card ≤ d * d := by
    have hsum_eq : ∑ y ∈ Y, (S3 y ∩ S4 y).card =
        ((Y ×ˢ Finset.univ).filter (fun p : ZMod N × ZMod N => p.2 ∈ S3 p.1 ∧ p.2 ∈ S4 p.1)).card := by
      simp only [Finset.card_filter, Finset.sum_product]
      exact Finset.sum_congr rfl fun y _ => by
        rw [← Finset.card_filter]; congr 1; ext z; simp [mem_inter]
    rw [hsum_eq, show d * d = (B ×ˢ B).card by rw [Finset.card_product]]
    let f : ZMod N × ZMod N → ZMod N × ZMod N := fun p => (p.2 + p.1 - c₁, 2 * p.1 - p.2)
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro ⟨y, z⟩ hp
      rcases mem_filter.mp hp with ⟨_, h3, h4⟩
      have hb1 : z + y - c₁ ∈ B := by rcases mem_image.mp h3 with ⟨b, hb, heq⟩; rw [show z + y - c₁ = b by linear_combination -heq]; exact hb
      have hb2 : 2 * y - z ∈ B := by rcases mem_image.mp h4 with ⟨b, hb, heq⟩; rw [show 2 * y - z = b by linear_combination heq]; exact hb
      exact mem_product.mpr ⟨hb1, hb2⟩
    · intro ⟨y₁, z₁⟩ _ ⟨y₂, z₂⟩ _ heq
      rcases Prod.mk.inj heq with ⟨e1, e2⟩
      have hy : y₁ = y₂ := unique_sol_mul_zmod hcop3 (3 * y₂) y₁ y₂ (by linear_combination e1 + e2) (by ring)
      have hz : z₁ = z₂ := by linear_combination e1 - hy
      exact Prod.ext hy hz
  have hsplit : (Finset.univ.filter (fun p : ZMod N × ZMod N =>
      (∀ b ∈ B, p.1 - b ∉ F₀) ∧
      (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m p.1 b ≠ absDist r m p.1 b') ∧
      (p.2 - c₁ ∉ F₀) ∧ (p.2 - p.1 ∉ F₀) ∧
      (∀ b ∈ B, p.2 ≠ c₁ + b - p.1) ∧ (∀ b ∈ B, p.2 ≠ 2 * p.1 - b))).card =
      ∑ y ∈ Y, (Finset.univ.filter (fun z : ZMod N =>
        z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b))).card := by
    rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    simp only [Finset.card_filter]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : (∀ b ∈ B, y - b ∉ F₀) ∧ (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b')
    · rw [if_pos hy]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hiff : ((∀ b ∈ B, y - b ∉ F₀) ∧
          (∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → absDist r m y b ≠ absDist r m y b') ∧
          z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) ↔
          (z - c₁ ∉ F₀ ∧ z - y ∉ F₀ ∧ (∀ b ∈ B, z ≠ c₁ + b - y) ∧ (∀ b ∈ B, z ≠ 2 * y - b)) :=
        ⟨fun ⟨_, _, r⟩ => r, fun r => ⟨hy.1, hy.2, r⟩⟩
      simp only [hiff]
    · rw [if_neg hy]
      refine Finset.sum_eq_zero fun z _ => if_neg fun h => hy ⟨h.1, h.2.1⟩
  rw [hsplit]
  calc ∑ y ∈ Y, _
      ≤ ∑ y ∈ Y, ((N - 2 * f0 - 2 * d) + (S1 ∩ S2 y).card + (S1 ∩ S4 y).card +
          (S2 y ∩ S3 y).card + (S3 y ∩ S4 y).card) := Finset.sum_le_sum hper_y
    _ = Y.card * (N - 2 * f0 - 2 * d) + ∑ y ∈ Y, (S1 ∩ S2 y).card + ∑ y ∈ Y, (S1 ∩ S4 y).card +
          ∑ y ∈ Y, (S2 y ∩ S3 y).card + ∑ y ∈ Y, (S3 y ∩ S4 y).card := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ (N - f0) * (N - 2 * f0 - 2 * d) + (f0 * f0 - 3 * f0 + 2) + d * (f0 - 1) +
          d * (f0 - 1) + d * d := by gcongr
    _ = N2Bound N f0 d := by unfold N2Bound; ring

open Classical in
/-- Shared helper: for an injective distinct-distance map `g : Fin t → ZMod (2*r*m+1)` and any
set `E` of ordered pairs `(u, v)` with `u < v` and pairwise distinct edge distances,
the symmetric forbidden difference set `F₀ = {0} ∪ {±(g u - g v) | (u, v) ∈ E}` has exact size `2*|E| + 1`. -/
private lemma card_forbidden_F0_eq {r m t : ℕ}
    (g : Fin t → ZMod (2 * r * m + 1)) (hinj : Function.Injective g)
    (E : Finset (Fin t × Fin t))
    (hord : ∀ p ∈ E, p.1.val < p.2.val)
    (hdist : ∀ p ∈ E, ∀ q ∈ E, absDist r m (g p.1) (g p.2) = absDist r m (g q.1) (g q.2) → p = q) :
    let F₀ : Finset (ZMod (2 * r * m + 1)) :=
      insert 0 (E.image (fun p => g p.1 - g p.2) ∪ E.image (fun p => g p.2 - g p.1))
    F₀.card = 2 * E.card + 1 ∧ (0 : ZMod (2 * r * m + 1)) ∈ F₀ ∧ (∀ u ∈ F₀, -u ∈ F₀) := by
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have hcop2 : Nat.Coprime 2 N := coprime_two_of_odd (by intro ⟨q, hq⟩; dsimp [N] at hq; rw [mul_assoc] at hq; omega)
  let posS : Finset (ZMod N) := E.image (fun p => g p.1 - g p.2)
  let negS : Finset (ZMod N) := E.image (fun p => g p.2 - g p.1)
  have hpos_card : posS.card = E.card := Finset.card_image_of_injOn fun p hp q hq heq =>
    hdist p hp q hq ((absDist_eq_iff _ _ _ _).mpr (Or.inl heq))
  have hneg_card : negS.card = E.card := Finset.card_image_of_injOn fun p hp q hq heq =>
    hdist p hp q hq ((absDist_eq_iff _ _ _ _).mpr (Or.inl (by linear_combination -heq)))
  have hdisj : Disjoint posS negS := by
    rw [Finset.disjoint_left]; intro u hp hn
    rcases mem_image.mp hp with ⟨p, hpE, rfl⟩
    rcases mem_image.mp hn with ⟨q, hqE, heq⟩
    have hpq : p = q := hdist p hpE q hqE ((absDist_eq_iff _ _ _ _).mpr (Or.inr (by linear_combination -heq)))
    subst hpq
    have heq' : g p.1 = g p.2 := unique_sol_mul_zmod hcop2 (2 * g p.2) (g p.1) (g p.2)
      (by linear_combination -heq) (by ring)
    have hlt := hord p hpE
    have := congrArg Fin.val (hinj heq'); omega
  have h0nm : (0 : ZMod N) ∉ posS ∪ negS := by
    intro hm; rcases mem_union.mp hm with hp | hn
    · rcases mem_image.mp hp with ⟨p, hpE, heq⟩
      have hlt := hord p hpE
      have := congrArg Fin.val (hinj (sub_eq_zero.mp heq)); omega
    · rcases mem_image.mp hn with ⟨p, hpE, heq⟩
      have hlt := hord p hpE
      have := congrArg Fin.val (hinj (sub_eq_zero.mp heq).symm); omega
  refine ⟨?_, mem_insert_self _ _, ?_⟩
  · change (insert 0 (posS ∪ negS)).card = 2 * E.card + 1
    rw [Finset.card_insert_of_notMem h0nm, Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card]; ring
  · intro u hu; simp only [mem_insert, mem_union, mem_image] at hu ⊢
    rcases hu with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inr ⟨p, hp, by ring⟩)
    · exact Or.inr (Or.inl ⟨p, hp, by ring⟩)

/-! #### Part A: Parametric 1-neighbor prefix bound for `graphKab 12 12` -/

open Classical in
private def goodPrefK12 (r m t : ℕ) : Finset (Fin t → ZMod (2 * r * m + 1)) :=
  Finset.univ.filter fun g =>
    (∀ h : 0 < t, g ⟨0, h⟩ = 0) ∧
    Function.Injective g ∧
    ∀ u₁ v₁ u₂ v₂ : Fin t, u₁.val % 2 ≠ v₁.val % 2 → u₂.val % 2 ≠ v₂.val % 2 →
      absDist r m (g u₁) (g v₁) = absDist r m (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)

private def ePrevK12 (t : ℕ) : Finset (Fin t × Fin t) :=
  Finset.univ.filter fun p => p.1.val < p.2.val ∧ p.1.val % 2 ≠ p.2.val % 2

private lemma card_ePrevK12 (t : ℕ) : (ePrevK12 t).card = (t / 2) * ((t + 1) / 2) := by
  induction t with
  | zero => simp [ePrevK12]
  | succ t ih =>
    have hsplit : (ePrevK12 (t + 1)).card = (ePrevK12 t).card +
        (Finset.univ.filter (fun u : Fin t => u.val % 2 ≠ t % 2)).card := by
      let oldS : Finset (Fin (t + 1) × Fin (t + 1)) := (ePrevK12 t).image (fun p => (p.1.castSucc, p.2.castSucc))
      let newS : Finset (Fin (t + 1) × Fin (t + 1)) :=
        (Finset.univ.filter (fun u : Fin t => u.val % 2 ≠ t % 2)).image (fun u => (u.castSucc, Fin.last t))
      have hun : ePrevK12 (t + 1) = oldS ∪ newS := by
        ext ⟨u, v⟩; simp only [ePrevK12, oldS, newS, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hpar⟩
          cases v using Fin.lastCases with
          | last =>
            have hu : u.val < t := by simpa using hlt
            exact Or.inr ⟨⟨u.val, hu⟩, hpar, Fin.ext rfl, rfl⟩
          | cast v' =>
            have hu : u.val < t := by have := v'.isLt; dsimp at hlt; omega
            exact Or.inl ⟨(⟨u.val, hu⟩, v'), ⟨hlt, hpar⟩, Fin.ext rfl, rfl⟩
        · rintro (⟨⟨a, b⟩, ⟨hab, hp⟩, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
          · exact ⟨hab, hp⟩
          · exact ⟨a.isLt, ha⟩
      have hdisj : Disjoint oldS newS := by
        rw [Finset.disjoint_left]; intro p ho hn
        rcases mem_image.mp ho with ⟨⟨_, b⟩, _, rfl⟩
        rcases mem_image.mp hn with ⟨_, _, heq⟩
        exact Fin.castSucc_ne_last b (Prod.mk.inj heq).2.symm
      rw [hun, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Fin.castSucc_injective _ (Prod.mk.inj h).2)),
          Finset.card_image_of_injective _ (fun _ _ h => Fin.castSucc_injective _ (Prod.mk.inj h).1)]
    have hcnt : (Finset.univ.filter (fun u : Fin t => u.val % 2 ≠ t % 2)).card =
        if t % 2 = 0 then t / 2 else (t + 1) / 2 := by
      split_ifs with hpar
      · refine (Finset.card_bij (fun u _ => (⟨u.val / 2, by have := u.isLt; omega⟩ : Fin (t / 2)))
          (fun _ _ => mem_univ _)
          (fun u₁ h1 u₂ h2 heq => by
            have := congrArg Fin.val heq; dsimp at this
            have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨2 * j.val + 1, by have := j.isLt; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
      · refine (Finset.card_bij (fun u _ => (⟨u.val / 2, by have := u.isLt; omega⟩ : Fin ((t + 1) / 2)))
          (fun _ _ => mem_univ _)
          (fun u₁ h1 u₂ h2 heq => by
            have := congrArg Fin.val heq; dsimp at this
            have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
            exact Fin.ext (by omega))
          (fun j _ => ⟨⟨2 * j.val, by have := j.isLt; omega⟩,
            mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
    rw [hsplit, ih, hcnt]
    by_cases hp : t % 2 = 0
    · rw [if_pos hp]
      have h1 : (t + 1) / 2 = t / 2 := by omega
      have h2 : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      rw [h1, h2]; ring
    · rw [if_neg hp]
      have h1 : (t + 1) / 2 = t / 2 + 1 := by omega
      have h2 : (t + 1 + 1) / 2 = t / 2 + 1 := by omega
      rw [h1, h2]; ring

open Classical in
private lemma card_goodPrefK12_step {r m t : ℕ} (ht1 : 1 ≤ t) :
    let N := 2 * r * m + 1
    (goodPrefK12 r m (t + 1)).card ≤ (goodPrefK12 r m t).card * (N - (2 * ((t / 2) * ((t + 1) / 2)) + 1)) := by
  intro N
  have : NeZero N := ⟨by omega⟩
  let restrict : (Fin (t + 1) → ZMod N) → (Fin t → ZMod N) := fun g' i => g' i.castSucc
  have hrest_mem : ∀ g' ∈ goodPrefK12 r m (t + 1), restrict g' ∈ goodPrefK12 r m t := fun g' hg' => by
    rcases (mem_filter.mp hg').2 with ⟨h0, hinj, hdist⟩
    refine mem_filter.mpr ⟨mem_univ _, fun h => h0 (by omega),
      fun i j h => Fin.castSucc_injective _ (hinj h),
      fun u₁ v₁ u₂ v₂ hp1 hp2 hd => by
        have hs := hdist u₁.castSucc v₁.castSucc u₂.castSucc v₂.castSucc hp1 hp2 hd
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.castSucc_injective _ e1, Fin.castSucc_injective _ e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.castSucc_injective _ e1, Fin.castSucc_injective _ e2⟩)⟩
  have hfib : ∀ g ∈ goodPrefK12 r m t,
      ((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)).card ≤
      N - (2 * ((t / 2) * ((t + 1) / 2)) + 1) := by
    intro g hg
    rcases (mem_filter.mp hg).2 with ⟨_, hinj, hdist⟩
    have hF := card_forbidden_F0_eq g hinj (ePrevK12 t)
      (fun p hp => (mem_filter.mp hp).2.1)
      (fun p hp q hq hd => by
        have hp1 := (mem_filter.mp hp).2
        have hq1 := (mem_filter.mp hq).2
        have hs := hdist p.1 p.2 q.1 q.2 hp1.2 hq1.2 hd
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext e1 e2
        · exfalso; have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega)
    let F₀ : Finset (ZMod N) :=
      insert 0 ((ePrevK12 t).image (fun p => g p.1 - g p.2) ∪ (ePrevK12 t).image (fun p => g p.2 - g p.1))
    let anchorIdx : Fin t := if h : t % 2 = 0 ∧ 1 < t then ⟨1, h.2⟩ else ⟨0, by omega⟩
    have hanc_par : anchorIdx.val % 2 ≠ t % 2 := by
      dsimp [anchorIdx]; split_ifs with h
      · simp [h.1]
      · by_cases ht2 : t = 1
        · subst ht2; simp
        · have : t % 2 ≠ 0 := fun e => h ⟨e, by omega⟩
          simp; omega
    let anchor : ZMod N := g anchorIdx
    have hsub : ((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)).image (fun g' => g' (Fin.last t)) ⊆
        Finset.univ \ F₀.image (fun u => anchor + u) := by
      intro x hx; rcases mem_image.mp hx with ⟨g', hg'f, rfl⟩
      rcases mem_filter.mp hg'f with ⟨hg'm, hres⟩
      rcases (mem_filter.mp hg'm).2 with ⟨_, hinj', hdist'⟩
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      rintro hm; rcases mem_image.mp hm with ⟨u, hu, heq⟩
      have hres_eq : ∀ i : Fin t, g' i.castSucc = g i := fun i => congrFun hres i
      simp only [F₀, mem_insert, mem_union, mem_image] at hu
      rcases hu with rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · have : g' (Fin.last t) = g' anchorIdx.castSucc := by rw [hres_eq]; simpa [anchor] using heq.symm
        exact Fin.castSucc_ne_last anchorIdx (hinj' this).symm
      · have hp' := (mem_filter.mp hp).2
        have hdeq : absDist r m (g' (Fin.last t)) (g' anchorIdx.castSucc) =
            absDist r m (g' p.1.castSucc) (g' p.2.castSucc) := by
          rw [hres_eq, hres_eq, hres_eq]; rw [absDist_eq_iff]; left; dsimp [anchor] at heq; linear_combination -heq
        have hs := hdist' (Fin.last t) anchorIdx.castSucc p.1.castSucc p.2.castSucc
          (Ne.symm hanc_par) hp'.2 hdeq
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact Fin.castSucc_ne_last p.1 e1.symm
        · exact Fin.castSucc_ne_last p.2 e1.symm
      · have hp' := (mem_filter.mp hp).2
        have hdeq : absDist r m (g' (Fin.last t)) (g' anchorIdx.castSucc) =
            absDist r m (g' p.1.castSucc) (g' p.2.castSucc) := by
          rw [hres_eq, hres_eq, hres_eq]; rw [absDist_eq_iff]; right; dsimp [anchor] at heq; linear_combination -heq
        have hs := hdist' (Fin.last t) anchorIdx.castSucc p.1.castSucc p.2.castSucc
          (Ne.symm hanc_par) hp'.2 hdeq
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact Fin.castSucc_ne_last p.1 e1.symm
        · exact Fin.castSucc_ne_last p.2 e1.symm
    have hinj_last : Set.InjOn (fun g' : Fin (t + 1) → ZMod N => g' (Fin.last t))
        (((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)) : Set _) :=
      fun g₁ h1 g₂ h2 heq => by
        funext i; cases i using Fin.lastCases with
        | last => exact heq
        | cast j => exact (congrFun (mem_filter.mp h1).2 j).trans (congrFun (mem_filter.mp h2).2 j).symm
    calc ((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)).card
        = (((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)).image (fun g' => g' (Fin.last t))).card :=
          (Finset.card_image_of_injOn hinj_last).symm
      _ ≤ (Finset.univ \ F₀.image (fun u => anchor + u)).card := Finset.card_le_card hsub
      _ = N - F₀.card := by
          rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card,
              Finset.card_image_of_injective _ (add_right_injective anchor)]
      _ = N - (2 * ((t / 2) * ((t + 1) / 2)) + 1) := by rw [hF.1, card_ePrevK12]
  have hpart : (goodPrefK12 r m (t + 1)).card =
      ∑ g ∈ goodPrefK12 r m t, ((goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)).card := by
    have hdisj : (goodPrefK12 r m t : Set _).PairwiseDisjoint
        (fun g => (goodPrefK12 r m (t + 1)).filter (fun g' => restrict g' = g)) := by
      intro g₁ _ g₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro g' h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]; congr 1; ext g'; simp only [mem_biUnion, mem_filter]
    exact ⟨fun h => ⟨restrict g', hrest_mem g' h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart]
  calc ∑ g ∈ goodPrefK12 r m t, _
      ≤ ∑ _g ∈ goodPrefK12 r m t, (N - (2 * ((t / 2) * ((t + 1) / 2)) + 1)) := Finset.sum_le_sum hfib
    _ = (goodPrefK12 r m t).card * (N - (2 * ((t / 2) * ((t + 1) / 2)) + 1)) := by simp

private def ord12 (i : Fin 24) : Fin 24 :=
  if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩ else ⟨12 + i.val / 2, by omega⟩

private lemma ord12_injective : Function.Injective ord12 := by
  intro i j h; have hv := congrArg Fin.val h; dsimp [ord12] at hv
  split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))

private lemma ord12_adj_iff (i j : Fin 24) :
    (graphKab 12 12).Adj (ord12 i) (ord12 j) ↔ i.val % 2 ≠ j.val % 2 := by
  change ((ord12 i).val < 12) ≠ ((ord12 j).val < 12) ↔ _
  have hlt : ∀ x : Fin 24, (ord12 x).val < 12 ↔ x.val % 2 = 0 := fun x => by
    dsimp [ord12]; split_ifs with hp <;> (dsimp; omega)
  rw [hlt i, hlt j]
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0 <;> simp [hi, hj] <;> omega

/-- Parametric 1-neighbor prefix bound on `|Idist0 (graphKab 12 12) 0|` (works for ALL `r, m`). -/
private lemma card_Idist0_K12_12_le {r m : ℕ} :
    let N := 2 * r * m + 1
    (Idist0 (r := r) (m := m) (graphKab 12 12) 0).card ≤
      (N - 1) * (N - 3) * (N - 5) * (N - 9) * (N - 13) * (N - 19) * (N - 25) * (N - 33) *
      (N - 41) * (N - 51) * (N - 61) * (N - 73) * (N - 85) * (N - 99) * (N - 113) * (N - 129) *
      (N - 145) * (N - 163) * (N - 181) * (N - 201) * (N - 221) * (N - 243) * (N - 265) := by
  classical
  intro N
  have h1 : (goodPrefK12 r m 1).card ≤ 1 := by
    calc (goodPrefK12 r m 1).card ≤ ({(fun _ : Fin 1 => (0 : ZMod N))} : Finset _).card :=
          Finset.card_le_card fun g hg => mem_singleton.mpr (funext fun i => by
            have h0 : g ⟨0, by decide⟩ = 0 := (mem_filter.mp hg).2.1 (by decide)
            rw [show i = ⟨0, by decide⟩ from Fin.ext (by omega)]; exact h0)
      _ = 1 := Finset.card_singleton _
  have h24 : (Idist0 (r := r) (m := m) (graphKab 12 12) 0).card ≤ (goodPrefK12 r m 24).card := by
    refine Finset.card_le_card_of_injOn (fun f => f ∘ ord12) ?_ ?_
    · intro f hf
      rcases (mem_filter.mp hf).2 with ⟨h0, hinj, hdist⟩
      refine mem_filter.mpr ⟨mem_univ _, fun _ => by simpa [ord12] using h0, hinj.comp ord12_injective,
        fun u₁ v₁ u₂ v₂ hp1 hp2 hd => ?_⟩
      have hs := hdist (ord12 u₁) (ord12 v₁) (ord12 u₂) (ord12 v₂)
        ((ord12_adj_iff _ _).mpr hp1) ((ord12_adj_iff _ _).mpr hp2) hd
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨ord12_injective e1, ord12_injective e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨ord12_injective e1, ord12_injective e2⟩)
    · intro f₁ _ f₂ _ heq; funext x
      have hsurj : ∃ i : Fin 24, ord12 i = x := by
        by_cases hx : x.val < 12
        · exact ⟨⟨2 * x.val, by omega⟩, Fin.ext (by dsimp [ord12]; rw [if_pos (by omega)]; dsimp; omega)⟩
        · exact ⟨⟨2 * (x.val - 12) + 1, by have := x.isLt; omega⟩, Fin.ext (by dsimp [ord12]; rw [if_neg (by omega)]; dsimp; omega)⟩
      rcases hsurj with ⟨i, rfl⟩
      exact congrFun heq i
  have hchain : ∀ (t : ℕ) (prod : ℕ), 1 ≤ t → (goodPrefK12 r m t).card ≤ prod →
      (goodPrefK12 r m (t + 1)).card ≤ prod * (N - (2 * ((t / 2) * ((t + 1) / 2)) + 1)) :=
    fun t _ ht hp => (card_goodPrefK12_step (r := r) (m := m) ht).trans (Nat.mul_le_mul_right _ hp)
  have h2 := hchain 1 1 (by decide) h1; norm_num at h2
  have h3 := hchain 2 _ (by decide) h2; norm_num at h3
  have h4 := hchain 3 _ (by decide) h3; norm_num at h4
  have h5 := hchain 4 _ (by decide) h4; norm_num at h5
  have h6 := hchain 5 _ (by decide) h5; norm_num at h6
  have h7 := hchain 6 _ (by decide) h6; norm_num at h7
  have h8 := hchain 7 _ (by decide) h7; norm_num at h8
  have h9 := hchain 8 _ (by decide) h8; norm_num at h9
  have h10 := hchain 9 _ (by decide) h9; norm_num at h10
  have h11 := hchain 10 _ (by decide) h10; norm_num at h11
  have h12 := hchain 11 _ (by decide) h11; norm_num at h12
  have h13 := hchain 12 _ (by decide) h12; norm_num at h13
  have h14 := hchain 13 _ (by decide) h13; norm_num at h14
  have h15 := hchain 14 _ (by decide) h14; norm_num at h15
  have h16 := hchain 15 _ (by decide) h15; norm_num at h16
  have h17 := hchain 16 _ (by decide) h16; norm_num at h17
  have h18 := hchain 17 _ (by decide) h17; norm_num at h18
  have h19 := hchain 18 _ (by decide) h18; norm_num at h19
  have h20 := hchain 19 _ (by decide) h19; norm_num at h20
  have h21 := hchain 20 _ (by decide) h20; norm_num at h21
  have h22 := hchain 21 _ (by decide) h21; norm_num at h22
  have h23 := hchain 22 _ (by decide) h22; norm_num at h23
  have h24' := hchain 23 _ (by decide) h23; norm_num at h24'
  exact h24.trans h24'

/-! #### Part B: Parametric Pair `N2Bound` recursion for `graphKabContract 12 12` -/

open Classical in
private def goodPrefK12C (r m n : ℕ) : Finset (Fin n → ZMod (2 * r * m + 1)) :=
  Finset.univ.filter fun g =>
    (∀ h : 0 < n, g ⟨0, h⟩ = 0) ∧
    Function.Injective g ∧
    ∀ u₁ v₁ u₂ v₂ : Fin n,
      (u₁ ≠ v₁ ∧ (u₁.val = 0 ∨ v₁.val = 0 ∨ u₁.val % 2 ≠ v₁.val % 2)) →
      (u₂ ≠ v₂ ∧ (u₂.val = 0 ∨ v₂.val = 0 ∨ u₂.val % 2 ≠ v₂.val % 2)) →
      absDist r m (g u₁) (g v₁) = absDist r m (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)

private def ePrevK12C (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1.val < p.2.val ∧ (p.1.val = 0 ∨ p.1.val % 2 ≠ p.2.val % 2)

private lemma card_ePrevK12C_odd (b : ℕ) : (ePrevK12C (2 * b + 1)).card = b * b + 2 * b := by
  induction b with
  | zero => simp [ePrevK12C]
  | succ b ih =>
    have hstep1 : (ePrevK12C (2 * b + 2)).card = (ePrevK12C (2 * b + 1)).card + (b + 1) := by
      let oldS : Finset (Fin (2 * b + 2) × Fin (2 * b + 2)) :=
        (ePrevK12C (2 * b + 1)).image (fun p => (p.1.castSucc, p.2.castSucc))
      let newS : Finset (Fin (2 * b + 2) × Fin (2 * b + 2)) :=
        (Finset.univ.filter (fun u : Fin (2 * b + 1) => u.val = 0 ∨ u.val % 2 = 0)).image
          (fun u => (u.castSucc, Fin.last (2 * b + 1)))
      have hun : ePrevK12C (2 * b + 2) = oldS ∪ newS := by
        ext ⟨u, v⟩; simp only [ePrevK12C, oldS, newS, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hcond⟩
          cases v using Fin.lastCases with
          | last =>
            have hu : u.val < 2 * b + 1 := by simpa using hlt
            refine Or.inr ⟨⟨u.val, hu⟩, ?_, Fin.ext rfl, rfl⟩
            rcases hcond with h | h
            · exact Or.inl h
            · right; dsimp at h ⊢; omega
          | cast v' =>
            have hu : u.val < 2 * b + 1 := by have := v'.isLt; dsimp at hlt; omega
            exact Or.inl ⟨(⟨u.val, hu⟩, v'), ⟨hlt, hcond⟩, Fin.ext rfl, rfl⟩
        · rintro (⟨⟨a, c⟩, ⟨hac, hc⟩, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
          · exact ⟨hac, hc⟩
          · exact ⟨a.isLt, by rcases ha with h | h <;> [exact Or.inl h; (right; dsimp; omega)]⟩
      have hdisj : Disjoint oldS newS := by
        rw [Finset.disjoint_left]; intro p ho hn
        rcases mem_image.mp ho with ⟨⟨_, c⟩, _, rfl⟩
        rcases mem_image.mp hn with ⟨_, _, heq⟩
        exact Fin.castSucc_ne_last c (Prod.mk.inj heq).2.symm
      have hnew : (Finset.univ.filter (fun u : Fin (2 * b + 1) => u.val = 0 ∨ u.val % 2 = 0)).card = b + 1 := by
        have hbij : (Finset.univ.filter (fun u : Fin (2 * b + 1) => u.val = 0 ∨ u.val % 2 = 0)).card =
            (Finset.univ : Finset (Fin (b + 1))).card :=
          Finset.card_bij (fun (u : Fin (2 * b + 1)) _ => (⟨u.val / 2, by have := u.isLt; omega⟩ : Fin (b + 1)))
            (fun _ _ => mem_univ _)
            (fun u₁ h1 u₂ h2 heq => by
              have hval := congrArg Fin.val heq; dsimp at hval
              have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
              exact Fin.ext (by omega))
            (fun j _ => ⟨⟨2 * j.val, by have := j.isLt; omega⟩,
              mem_filter.mpr ⟨mem_univ _, Or.inr (by dsimp; omega)⟩, Fin.ext (by dsimp; omega)⟩)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      rw [hun, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Fin.castSucc_injective _ (Prod.mk.inj h).2)),
          Finset.card_image_of_injective _ (fun _ _ h => Fin.castSucc_injective _ (Prod.mk.inj h).1), hnew]
    have hstep2 : (ePrevK12C (2 * b + 3)).card = (ePrevK12C (2 * b + 2)).card + (b + 2) := by
      let oldS : Finset (Fin (2 * b + 3) × Fin (2 * b + 3)) :=
        (ePrevK12C (2 * b + 2)).image (fun p => (p.1.castSucc, p.2.castSucc))
      let newS : Finset (Fin (2 * b + 3) × Fin (2 * b + 3)) :=
        (Finset.univ.filter (fun u : Fin (2 * b + 2) => u.val = 0 ∨ u.val % 2 = 1)).image
          (fun u => (u.castSucc, Fin.last (2 * b + 2)))
      have hun : ePrevK12C (2 * b + 3) = oldS ∪ newS := by
        ext ⟨u, v⟩; simp only [ePrevK12C, oldS, newS, mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨hlt, hcond⟩
          cases v using Fin.lastCases with
          | last =>
            have hu : u.val < 2 * b + 2 := by simpa using hlt
            refine Or.inr ⟨⟨u.val, hu⟩, ?_, Fin.ext rfl, rfl⟩
            rcases hcond with h | h
            · exact Or.inl h
            · right; dsimp at h ⊢; omega
          | cast v' =>
            have hu : u.val < 2 * b + 2 := by have := v'.isLt; dsimp at hlt; omega
            exact Or.inl ⟨(⟨u.val, hu⟩, v'), ⟨hlt, hcond⟩, Fin.ext rfl, rfl⟩
        · rintro (⟨⟨a, c⟩, ⟨hac, hc⟩, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩)
          · exact ⟨hac, hc⟩
          · exact ⟨a.isLt, by rcases ha with h | h <;> [exact Or.inl h; (right; dsimp; omega)]⟩
      have hdisj : Disjoint oldS newS := by
        rw [Finset.disjoint_left]; intro p ho hn
        rcases mem_image.mp ho with ⟨⟨_, c⟩, _, rfl⟩
        rcases mem_image.mp hn with ⟨_, _, heq⟩
        exact Fin.castSucc_ne_last c (Prod.mk.inj heq).2.symm
      have hnew : (Finset.univ.filter (fun u : Fin (2 * b + 2) => u.val = 0 ∨ u.val % 2 = 1)).card = b + 2 := by
        refine (Finset.card_bij (fun u _ => (⟨if u.val = 0 then 0 else u.val / 2 + 1, by
            split_ifs <;> (have := u.isLt; omega)⟩ : Fin (b + 2)))
          (fun _ _ => mem_univ _)
          (fun u₁ h1 u₂ h2 heq => by
            have := congrArg Fin.val heq; dsimp at this
            have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
            split_ifs at this <;> exact Fin.ext (by omega))
          (fun j _ => by
            by_cases hj : j.val = 0
            · exact ⟨⟨0, by omega⟩, mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩, Fin.ext (by dsimp; simp [hj])⟩
            · exact ⟨⟨2 * j.val - 1, by have := j.isLt; omega⟩,
                mem_filter.mpr ⟨mem_univ _, Or.inr (by dsimp; omega)⟩,
                Fin.ext (by dsimp; rw [if_neg (by omega)]; omega)⟩)).trans (by simp)
      rw [hun, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => Prod.ext (Fin.castSucc_injective _ (Prod.mk.inj h).1) (Fin.castSucc_injective _ (Prod.mk.inj h).2)),
          Finset.card_image_of_injective _ (fun _ _ h => Fin.castSucc_injective _ (Prod.mk.inj h).1), hnew]
    rw [show 2 * (b + 1) + 1 = 2 * b + 3 by ring, hstep2, hstep1, ih]; ring

open Classical in
private lemma card_goodPrefK12C_3_le {r m : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1)) :
    (goodPrefK12C r m 3).card ≤ (2 * r * m + 1 - 1) * (2 * r * m + 1 - 5) := by
  let N := 2 * r * m + 1
  have hsub : (goodPrefK12C r m 3).image (fun g => (g ⟨1, by decide⟩, g ⟨2, by decide⟩)) ⊆
      Finset.univ.filter (fun p : ZMod N × ZMod N =>
        p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.2 ≠ p.1 ∧
        absDist r m 0 p.1 ≠ absDist r m 0 p.2 ∧
        absDist r m 0 p.1 ≠ absDist r m p.1 p.2 ∧
        absDist r m 0 p.2 ≠ absDist r m p.1 p.2) := by
    intro p hp; rcases mem_image.mp hp with ⟨g, hg, rfl⟩
    rcases (mem_filter.mp hg).2 with ⟨h0f, hinj, hdist⟩
    have h0 : g ⟨0, by decide⟩ = 0 := h0f (by decide)
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro e; exact absurd (hinj (e.trans h0.symm)) (by decide)
    · intro e; exact absurd (hinj (e.trans h0.symm)) (by decide)
    · intro e; exact absurd (hinj e) (by decide)
    · intro hd; rw [← h0] at hd
      have hs := hdist ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) hd
      exact absurd hs (by decide)
    · intro hd; rw [← h0] at hd
      have hs := hdist ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) hd
      exact absurd hs (by decide)
    · intro hd; rw [← h0] at hd
      have hs := hdist ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide) (by decide) hd
      exact absurd hs (by decide)
  have hinj_map : Set.InjOn (fun g : Fin 3 → ZMod N => (g ⟨1, by decide⟩, g ⟨2, by decide⟩))
      (goodPrefK12C r m 3 : Set _) := fun g₁ h1 g₂ h2 heq => by
    rcases Prod.mk.inj heq with ⟨e1, e2⟩
    funext i; fin_cases i
    · exact ((mem_filter.mp h1).2.1 (by decide)).trans ((mem_filter.mp h2).2.1 (by decide)).symm
    · exact e1
    · exact e2
  calc (goodPrefK12C r m 3).card
      = ((goodPrefK12C r m 3).image (fun g => (g ⟨1, by decide⟩, g ⟨2, by decide⟩))).card :=
        (Finset.card_image_of_injOn hinj_map).symm
    _ ≤ _ := (Finset.card_le_card hsub).trans (card_block0_le h3)

open Classical in
private lemma card_goodPrefK12C_step {r m b : ℕ} (h3 : ¬ 3 ∣ (2 * r * m + 1))
    (hN_ge : 2 * (2 * b * b + 4 * b + 1) + 2 * (b + 1) ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (goodPrefK12C r m (2 * (b + 1) + 1)).card ≤
      (goodPrefK12C r m (2 * b + 1)).card * N2Bound N (2 * b * b + 4 * b + 1) (b + 1) := by
  intro N
  let n := 2 * b + 1
  have hn_eq : 2 * (b + 1) + 1 = n + 2 := by dsimp [n]; ring
  rw [hn_eq]
  let restrict : (Fin (n + 2) → ZMod N) → (Fin n → ZMod N) := fun g' i => g' ⟨i.val, by omega⟩
  have hrest_mem : ∀ g' ∈ goodPrefK12C r m (n + 2), restrict g' ∈ goodPrefK12C r m n := fun g' hg' => by
    rcases (mem_filter.mp hg').2 with ⟨h0, hinj, hdist⟩
    refine mem_filter.mpr ⟨mem_univ _, fun h => h0 (by omega),
      fun i j h => Fin.ext (by have := congrArg Fin.val (hinj h); simpa using this),
      fun u₁ v₁ u₂ v₂ ha1 ha2 hd => by
        have hs := hdist ⟨u₁.val, by omega⟩ ⟨v₁.val, by omega⟩ ⟨u₂.val, by omega⟩ ⟨v₂.val, by omega⟩
          ⟨fun e => ha1.1 (Fin.ext (by have := congrArg Fin.val e; simpa using this)), ha1.2⟩
          ⟨fun e => ha2.1 (Fin.ext (by have := congrArg Fin.val e; simpa using this)), ha2.2⟩ hd
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val e1), Fin.ext (by simpa using congrArg Fin.val e2)⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val e1), Fin.ext (by simpa using congrArg Fin.val e2)⟩)⟩
  have hfib : ∀ g ∈ goodPrefK12C r m n,
      ((goodPrefK12C r m (n + 2)).filter (fun g' => restrict g' = g)).card ≤
      N2Bound N (2 * b * b + 4 * b + 1) (b + 1) := by
    intro g hg
    rcases (mem_filter.mp hg).2 with ⟨h0f, hinj, hdist⟩
    have hF := card_forbidden_F0_eq g hinj (ePrevK12C n)
      (fun p hp => (mem_filter.mp hp).2.1)
      (fun p hp q hq hd => by
        have hp1 := (mem_filter.mp hp).2
        have hq1 := (mem_filter.mp hq).2
        have hs := hdist p.1 p.2 q.1 q.2
          ⟨fun e => by have := congrArg Fin.val e; omega, hp1.2.elim Or.inl (fun h => Or.inr (Or.inr h))⟩
          ⟨fun e => by have := congrArg Fin.val e; omega, hq1.2.elim Or.inl (fun h => Or.inr (Or.inr h))⟩ hd
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Prod.ext e1 e2
        · exfalso; have := congrArg Fin.val e1; have := congrArg Fin.val e2; omega)
    let F₀ : Finset (ZMod N) :=
      insert 0 ((ePrevK12C n).image (fun p => g p.1 - g p.2) ∪ (ePrevK12C n).image (fun p => g p.2 - g p.1))
    have hF_card : F₀.card = 2 * b * b + 4 * b + 1 := by
      have hc : F₀.card = 2 * (ePrevK12C n).card + 1 := hF.1
      rw [card_ePrevK12C_odd b] at hc
      rw [hc]; ring
    let Bidx : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => u.val % 2 = 0)
    let B : Finset (ZMod N) := Bidx.image g
    have hB_card : B.card = b + 1 := by
      rw [Finset.card_image_of_injective _ hinj]
      refine (Finset.card_bij (fun u _ => (⟨u.val / 2, by have := u.isLt; dsimp [n] at *; omega⟩ : Fin (b + 1)))
        (fun _ _ => mem_univ _)
        (fun u₁ h1 u₂ h2 heq => by
          have := congrArg Fin.val heq; dsimp at this
          have hp1 := (mem_filter.mp h1).2; have hp2 := (mem_filter.mp h2).2
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨2 * j.val, by have := j.isLt; dsimp [n]; omega⟩,
          mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
    let i0 : Fin n := ⟨0, by dsimp [n]; omega⟩
    have hc₁ : g i0 ∈ B := mem_image.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, by simp [i0]⟩, rfl⟩
    let iy : Fin (n + 2) := ⟨n, by omega⟩
    let iz : Fin (n + 2) := ⟨n + 1, by omega⟩
    have hsub : ((goodPrefK12C r m (n + 2)).filter (fun g' => restrict g' = g)).image (fun g' => (g' iy, g' iz)) ⊆
        Finset.univ.filter (fun p : ZMod N × ZMod N =>
          (∀ x ∈ B, p.1 - x ∉ F₀) ∧
          (∀ x ∈ B, ∀ x' ∈ B, x ≠ x' → absDist r m p.1 x ≠ absDist r m p.1 x') ∧
          (p.2 - g i0 ∉ F₀) ∧ (p.2 - p.1 ∉ F₀) ∧
          (∀ x ∈ B, p.2 ≠ g i0 + x - p.1) ∧ (∀ x ∈ B, p.2 ≠ 2 * p.1 - x)) := by
      intro p hp; rcases mem_image.mp hp with ⟨g', hg'f, rfl⟩
      rcases mem_filter.mp hg'f with ⟨hg'm, hres⟩
      rcases (mem_filter.mp hg'm).2 with ⟨_, hinj', hdist'⟩
      have hres_eq : ∀ i : Fin n, g' ⟨i.val, by omega⟩ = g i := fun i => congrFun hres i
      have hadj_y : ∀ u ∈ Bidx, iy ≠ ⟨u.val, by omega⟩ ∧
          (iy.val = 0 ∨ u.val = 0 ∨ iy.val % 2 ≠ u.val % 2) := fun u hu => by
        have hpar := (mem_filter.mp hu).2
        exact ⟨fun e => by have hval := congrArg Fin.val e; have hlt := u.isLt; simp only [iy] at hval; omega,
          Or.inr (Or.inr (by dsimp [iy, n]; omega))⟩
      have hadj_z0 : iz ≠ ⟨0, by omega⟩ ∧ (iz.val = 0 ∨ (0 : ℕ) = 0 ∨ iz.val % 2 ≠ 0 % 2) :=
        ⟨fun e => by have := congrArg Fin.val e; simp only [iz] at this; omega, Or.inr (Or.inl rfl)⟩
      have hadj_zy : iz ≠ iy ∧ (iz.val = 0 ∨ iy.val = 0 ∨ iz.val % 2 ≠ iy.val % 2) :=
        ⟨fun e => by have := congrArg Fin.val e; simp only [iz, iy] at this; omega,
          Or.inr (Or.inr (by dsimp [iz, iy, n]; omega))⟩
      have hnotF0 : ∀ (a c : Fin (n + 2)), a ≠ c → (a.val = 0 ∨ c.val = 0 ∨ a.val % 2 ≠ c.val % 2) →
          n ≤ a.val → g' a - g' c ∉ F₀ := fun a c hac hpar hna hmem => by
        simp only [F₀, mem_insert, mem_union, mem_image] at hmem
        rcases hmem with hz | ⟨q, _, heq⟩ | ⟨q, _, heq⟩
        · exact hac (hinj' (sub_eq_zero.mp hz))
        · have hdeq : absDist r m (g' a) (g' c) = absDist r m (g' ⟨q.1.val, by omega⟩) (g' ⟨q.2.val, by omega⟩) := by
            rw [hres_eq, hres_eq, absDist_eq_iff]; left; linear_combination -heq
          have hq' := (mem_filter.mp ‹q ∈ ePrevK12C n›).2
          have hs := hdist' a c ⟨q.1.val, by omega⟩ ⟨q.2.val, by omega⟩ ⟨hac, hpar⟩
            ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega,
             hq'.2.elim Or.inl (fun h => Or.inr (Or.inr h))⟩ hdeq
          rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
          · have hval := congrArg Fin.val e1; have hlt := q.1.isLt; dsimp at hval; omega
          · have hval := congrArg Fin.val e1; have hlt := q.2.isLt; dsimp at hval; omega
        · have hdeq : absDist r m (g' a) (g' c) = absDist r m (g' ⟨q.1.val, by omega⟩) (g' ⟨q.2.val, by omega⟩) := by
            rw [hres_eq, hres_eq, absDist_eq_iff]; right; linear_combination -heq
          have hq' := (mem_filter.mp ‹q ∈ ePrevK12C n›).2
          have hs := hdist' a c ⟨q.1.val, by omega⟩ ⟨q.2.val, by omega⟩ ⟨hac, hpar⟩
            ⟨fun e => by have := congrArg Fin.val e; dsimp at this; omega,
             hq'.2.elim Or.inl (fun h => Or.inr (Or.inr h))⟩ hdeq
          rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
          · have hval := congrArg Fin.val e1; have hlt := q.1.isLt; dsimp at hval; omega
          · have hval := congrArg Fin.val e1; have hlt := q.2.isLt; dsimp at hval; omega
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rcases mem_image.mp hx with ⟨u, hu, rfl⟩
        rw [← hres_eq u]; exact hnotF0 iy ⟨u.val, by omega⟩ (hadj_y u hu).1 (hadj_y u hu).2 (by simp [iy])
      · intro x hx x' hx' hxx hd
        rcases mem_image.mp hx with ⟨u, hu, rfl⟩
        rcases mem_image.mp hx' with ⟨u', hu', rfl⟩
        rw [← hres_eq u, ← hres_eq u'] at hd
        have hs := hdist' iy ⟨u.val, by omega⟩ iy ⟨u'.val, by omega⟩ (hadj_y u hu) (hadj_y u' hu') hd
        rcases Sym2.eq_iff.mp hs with ⟨_, e2⟩ | ⟨e1, _⟩
        · exact hxx (by congr 1; exact Fin.ext (by simpa using congrArg Fin.val e2))
        · exact (hadj_y u' hu').1 e1
      · rw [← hres_eq i0]; exact hnotF0 iz ⟨0, by omega⟩ hadj_z0.1 hadj_z0.2 (by dsimp [iz]; omega)
      · exact hnotF0 iz iy hadj_zy.1 hadj_zy.2 (by dsimp [iz]; omega)
      · intro x hx heq; rcases mem_image.mp hx with ⟨u, hu, rfl⟩
        have hdeq : absDist r m (g' iz) (g' ⟨0, by omega⟩) = absDist r m (g' iy) (g' ⟨u.val, by omega⟩) := by
          rw [hres_eq i0, hres_eq u] at *; rw [absDist_eq_iff]; right; linear_combination heq
        have hs := hdist' iz ⟨0, by omega⟩ iy ⟨u.val, by omega⟩ hadj_z0 (hadj_y u hu) hdeq
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · have hval := congrArg Fin.val e1; simp only [iz, iy] at hval; omega
        · have hval := congrArg Fin.val e1; have hlt := u.isLt; simp only [iz] at hval; omega
      · intro x hx heq; rcases mem_image.mp hx with ⟨u, hu, rfl⟩
        have hdeq : absDist r m (g' iz) (g' iy) = absDist r m (g' iy) (g' ⟨u.val, by omega⟩) := by
          rw [hres_eq u] at *; rw [absDist_eq_iff]; left; linear_combination heq
        have hs := hdist' iz iy iy ⟨u.val, by omega⟩ hadj_zy (hadj_y u hu) hdeq
        rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, _⟩
        · have hval := congrArg Fin.val e1; simp only [iz, iy] at hval; omega
        · have hval := congrArg Fin.val e1; have hlt := u.isLt; simp only [iz] at hval; omega
    have hinj_pair : Set.InjOn (fun g' : Fin (n + 2) → ZMod N => (g' iy, g' iz))
        (((goodPrefK12C r m (n + 2)).filter (fun g' => restrict g' = g)) : Set _) :=
      fun g₁ h1 g₂ h2 heq => by
        rcases Prod.mk.inj heq with ⟨ey, ez⟩
        funext i
        by_cases hi : i.val < n
        · exact (congrFun (mem_filter.mp h1).2 ⟨i.val, hi⟩).trans (congrFun (mem_filter.mp h2).2 ⟨i.val, hi⟩).symm
        · have hi' : i = iy ∨ i = iz := by
            have := i.isLt; by_cases he : i.val = n
            · exact Or.inl (Fin.ext he)
            · exact Or.inr (Fin.ext (by dsimp [iz]; omega))
          rcases hi' with rfl | rfl <;> assumption
    have hcard_le := (Finset.card_le_card hsub).trans
      (card_valid_pair_le h3 F₀ hF.2.1 hF.2.2 B (g i0) hc₁ (by rw [hF_card, hB_card]; exact hN_ge))
    rw [hF_card, hB_card] at hcard_le
    exact (Finset.card_image_of_injOn hinj_pair).symm ▸ hcard_le
  have hpart : (goodPrefK12C r m (n + 2)).card =
      ∑ g ∈ goodPrefK12C r m n, ((goodPrefK12C r m (n + 2)).filter (fun g' => restrict g' = g)).card := by
    have hdisj : (goodPrefK12C r m n : Set _).PairwiseDisjoint
        (fun g => (goodPrefK12C r m (n + 2)).filter (fun g' => restrict g' = g)) := by
      intro g₁ _ g₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro g' h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hdisj]; congr 1; ext g'; simp only [mem_biUnion, mem_filter]
    exact ⟨fun h => ⟨restrict g', hrest_mem g' h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
  rw [hpart]
  calc ∑ g ∈ goodPrefK12C r m n, _
      ≤ ∑ _g ∈ goodPrefK12C r m n, N2Bound N (2 * b * b + 4 * b + 1) (b + 1) := Finset.sum_le_sum hfib
    _ = (goodPrefK12C r m n).card * N2Bound N (2 * b * b + 4 * b + 1) (b + 1) := by simp

private def ord12C (i : Fin 23) : Fin 23 :=
  if i.val = 0 then ⟨0, by decide⟩
  else if i.val % 2 = 1 then ⟨(i.val + 1) / 2, by omega⟩
  else ⟨11 + i.val / 2, by omega⟩

private lemma ord12C_injective : Function.Injective ord12C := by
  intro i j h; have hv := congrArg Fin.val h; dsimp [ord12C] at hv
  split_ifs at hv <;> (dsimp at hv; exact Fin.ext (by omega))

private lemma ord12C_adj_iff (i j : Fin 23) :
    (graphKabContract 12 12).Adj (ord12C i) (ord12C j) ↔
      i ≠ j ∧ (i.val = 0 ∨ j.val = 0 ∨ i.val % 2 ≠ j.val % 2) := by
  have hzero : ∀ x : Fin 23, (ord12C x).val = 0 ↔ x.val = 0 := fun x => by
    dsimp [ord12C]; split_ifs <;> (dsimp; omega)
  have hlt : ∀ x : Fin 23, x.val ≠ 0 → ((ord12C x).val < 12 ↔ x.val % 2 = 1) := fun x hx => by
    dsimp [ord12C]; rw [if_neg hx]; split_ifs <;> (dsimp; omega)
  change (ord12C i ≠ ord12C j ∧ ((ord12C i).val = 0 ∨ (ord12C j).val = 0 ∨ ((ord12C i).val < 12) ≠ ((ord12C j).val < 12))) ↔ _
  constructor
  · rintro ⟨hne, h⟩; refine ⟨fun e => hne (by rw [e]), ?_⟩
    rcases h with h | h | h
    · exact Or.inl ((hzero i).mp h)
    · exact Or.inr (Or.inl ((hzero j).mp h))
    · by_cases hi0 : i.val = 0
      · exact Or.inl hi0
      · by_cases hj0 : j.val = 0
        · exact Or.inr (Or.inl hj0)
        · right; right; rw [hlt i hi0, hlt j hj0] at h
          intro hp; exact h (by simp [hp])
  · rintro ⟨hne, h⟩; refine ⟨ord12C_injective.ne hne, ?_⟩
    rcases h with h | h | h
    · exact Or.inl ((hzero i).mpr h)
    · exact Or.inr (Or.inl ((hzero j).mpr h))
    · by_cases hi0 : i.val = 0
      · exact Or.inl ((hzero i).mpr hi0)
      · by_cases hj0 : j.val = 0
        · exact Or.inr (Or.inl ((hzero j).mpr hj0))
        · right; right; rw [hlt i hi0, hlt j hj0]
          intro heq; apply h; by_cases hi1 : i.val % 2 = 1 <;> by_cases hj1 : j.val % 2 = 1 <;> simp_all

/-- Parametric Pair `N2Bound` bound on `|Idist0 (graphKabContract 12 12) 0|` (`N = 2*r*m + 1 ≥ 504`, `¬ 3 ∣ N`). -/
private lemma card_Idist0_K12_12_contract_le {r m : ℕ}
    (h3 : ¬ 3 ∣ (2 * r * m + 1)) (hN504 : 504 ≤ 2 * r * m + 1) :
    let N := 2 * r * m + 1
    (Idist0 (r := r) (m := m) (graphKabContract 12 12) 0).card ≤
      (N - 1) * (N - 5) *
      N2Bound N 7 2 * N2Bound N 17 3 * N2Bound N 31 4 * N2Bound N 49 5 * N2Bound N 71 6 *
      N2Bound N 97 7 * N2Bound N 127 8 * N2Bound N 161 9 * N2Bound N 199 10 * N2Bound N 241 11 := by
  classical
  intro N
  have h23 : (Idist0 (r := r) (m := m) (graphKabContract 12 12) 0).card ≤ (goodPrefK12C r m 23).card := by
    refine Finset.card_le_card_of_injOn (fun f => f ∘ ord12C) ?_ ?_
    · intro f hf
      rcases (mem_filter.mp hf).2 with ⟨h0, hinj, hdist⟩
      refine mem_filter.mpr ⟨mem_univ _, fun _ => h0, hinj.comp ord12C_injective,
        fun u₁ v₁ u₂ v₂ ha1 ha2 hd => ?_⟩
      have hs := hdist (ord12C u₁) (ord12C v₁) (ord12C u₂) (ord12C v₂)
        ((ord12C_adj_iff _ _).mpr ha1) ((ord12C_adj_iff _ _).mpr ha2) hd
      rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨ord12C_injective e1, ord12C_injective e2⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨ord12C_injective e1, ord12C_injective e2⟩)
    · intro f₁ _ f₂ _ heq; funext x
      have hsurj : ∃ i : Fin 23, ord12C i = x := by
        by_cases hx0 : x.val = 0
        · exact ⟨⟨0, by decide⟩, Fin.ext (by dsimp [ord12C]; omega)⟩
        · by_cases hx : x.val < 12
          · exact ⟨⟨2 * x.val - 1, by omega⟩, Fin.ext (by dsimp [ord12C]; rw [if_neg (by omega), if_pos (by omega)]; dsimp; omega)⟩
          · exact ⟨⟨2 * (x.val - 11), by have := x.isLt; omega⟩, Fin.ext (by dsimp [ord12C]; rw [if_neg (by omega), if_neg (by omega)]; dsimp; omega)⟩
      rcases hsurj with ⟨i, rfl⟩
      exact congrFun heq i
  have h1 := card_goodPrefK12C_3_le (r := r) (m := m) h3
  have s1 := card_goodPrefK12C_step (r := r) (m := m) (b := 1) h3 (by omega)
  have s2 := card_goodPrefK12C_step (r := r) (m := m) (b := 2) h3 (by omega)
  have s3 := card_goodPrefK12C_step (r := r) (m := m) (b := 3) h3 (by omega)
  have s4 := card_goodPrefK12C_step (r := r) (m := m) (b := 4) h3 (by omega)
  have s5 := card_goodPrefK12C_step (r := r) (m := m) (b := 5) h3 (by omega)
  have s6 := card_goodPrefK12C_step (r := r) (m := m) (b := 6) h3 (by omega)
  have s7 := card_goodPrefK12C_step (r := r) (m := m) (b := 7) h3 (by omega)
  have s8 := card_goodPrefK12C_step (r := r) (m := m) (b := 8) h3 (by omega)
  have s9 := card_goodPrefK12C_step (r := r) (m := m) (b := 9) h3 (by omega)
  have s10 := card_goodPrefK12C_step (r := r) (m := m) (b := 10) h3 (by omega)
  norm_num at s1 s2 s3 s4 s5 s6 s7 s8 s9 s10
  calc (Idist0 (r := r) (m := m) (graphKabContract 12 12) 0).card
      ≤ (goodPrefK12C r m 23).card := h23
    _ ≤ (goodPrefK12C r m 21).card * N2Bound N 241 11 := s10
    _ ≤ ((goodPrefK12C r m 19).card * N2Bound N 199 10) * N2Bound N 241 11 := Nat.mul_le_mul_right _ s9
    _ ≤ (((goodPrefK12C r m 17).card * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ ((((goodPrefK12C r m 15).card * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ (((((goodPrefK12C r m 13).card * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ ((((((goodPrefK12C r m 11).card * N2Bound N 71 6) * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ (((((((goodPrefK12C r m 9).card * N2Bound N 49 5) * N2Bound N 71 6) * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ ((((((((goodPrefK12C r m 7).card * N2Bound N 31 4) * N2Bound N 49 5) * N2Bound N 71 6) * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ (((((((((goodPrefK12C r m 5).card * N2Bound N 17 3) * N2Bound N 31 4) * N2Bound N 49 5) * N2Bound N 71 6) * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ ((((((((((goodPrefK12C r m 3).card * N2Bound N 7 2) * N2Bound N 17 3) * N2Bound N 31 4) * N2Bound N 49 5) * N2Bound N 71 6) * N2Bound N 97 7) * N2Bound N 127 8) * N2Bound N 161 9) * N2Bound N 199 10) * N2Bound N 241 11 := by gcongr
    _ ≤ _ := by gcongr

private lemma arith_K12_12_H_N865 :
    4 * (((865 - 1) * (865 - 3) * (865 - 5) * (865 - 9) * (865 - 13) * (865 - 19) * (865 - 25) * (865 - 33) *
          (865 - 41) * (865 - 51) * (865 - 61) * (865 - 73) * (865 - 85) * (865 - 99) * (865 - 113) * (865 - 129) *
          (865 - 145) * (865 - 163) * (865 - 181) * (865 - 201) * (865 - 221) * (865 - 243) * (865 - 265)) *
         3 ^ 144) <
    2 * (2 * (Nat.factorial 12) ^ 2) * (432).choose 144 := by
  decide +kernel

private lemma arith_K12_12_C_N865 :
    4 * (((865 - 1) * (865 - 5) *
          N2Bound 865 7 2 * N2Bound 865 17 3 * N2Bound 865 31 4 * N2Bound 865 49 5 * N2Bound 865 71 6 *
          N2Bound 865 97 7 * N2Bound 865 127 8 * N2Bound 865 161 9 * N2Bound 865 199 10 * N2Bound 865 241 11) *
         144 * 3 ^ 143) <
    3 * (2 * (2 * (Nat.factorial 11) ^ 2) * (432).choose 143) := by
  decide +kernel

end K12_12

/-- **Disproof of `K_{12,12}`** via 1-neighbor `H` (`0.11127`) + Pair `N2Bound` `H*` (`0.58572`)
at `r = 3, m = 144, N = 865` (total `0.69699 < 1`, +30.3% margin!). -/
theorem not_hasBalancedRainbowProperty_K12_12 :
    ¬ HasBalancedRainbowProperty (graphKab 12 12) := by
  have hbase : ∃ c₀ : BalancedColoring (2 * 3 * 144 + 1) 144 (2 * 3),
      ¬ HasRainbow c₀ (graphKab 12 12) ∧ ¬ HasRainbow c₀ (graphKabContract 12 12) := by
    rcases exists_aut_Kaa 12 (by decide) with ⟨Aut1, hAc1, hAa1⟩
    rcases exists_aut_KaaContract 12 (by decide) with ⟨Aut2, hAc2, hAa2⟩
    have hId1 := card_Idist0_K12_12_le (r := 3) (m := 144)
    have hId2 := card_Idist0_K12_12_contract_le (r := 3) (m := 144) (by decide) (by decide)
    have h1 := arith_K12_12_H_N865
    have h2 := arith_K12_12_C_N865
    have hbound :
        ((Idist0 (r := 3) (m := 144) (graphKab 12 12) 0).card * (144).choose 144 * 3 ^ 144) *
          (2 * Aut2.card * (3 * 144).choose 143) +
        ((Idist0 (r := 3) (m := 144) (graphKabContract 12 12) 0).card * (144).choose 143 * 3 ^ 143) *
          (2 * Aut1.card * (3 * 144).choose 144) <
        (2 * Aut1.card * (3 * 144).choose 144) * (2 * Aut2.card * (3 * 144).choose 143) := by
      have hch143 : Nat.choose 144 143 = 144 := by
        have h := Nat.choose_symm (by decide : 1 ≤ 144)
        rw [show 144 - 1 = 143 by decide, Nat.choose_one_right] at h
        exact h
      rw [show 12 - 1 = 11 by decide] at hAc2
      rw [hAc1, hAc2, Nat.choose_self 144, hch143, show 3 * 144 = 432 by decide]
      set D1 := 2 * (2 * (Nat.factorial 12) ^ 2) * (432).choose 144
      set D2 := 2 * (2 * (Nat.factorial 11) ^ 2) * (432).choose 143
      set P1 := (865 - 1) * (865 - 3) * (865 - 5) * (865 - 9) * (865 - 13) * (865 - 19) * (865 - 25) * (865 - 33) *
          (865 - 41) * (865 - 51) * (865 - 61) * (865 - 73) * (865 - 85) * (865 - 99) * (865 - 113) * (865 - 129) *
          (865 - 145) * (865 - 163) * (865 - 181) * (865 - 201) * (865 - 221) * (865 - 243) * (865 - 265)
      set P2 := (865 - 1) * (865 - 5) *
          N2Bound 865 7 2 * N2Bound 865 17 3 * N2Bound 865 31 4 * N2Bound 865 49 5 * N2Bound 865 71 6 *
          N2Bound 865 97 7 * N2Bound 865 127 8 * N2Bound 865 161 9 * N2Bound 865 199 10 * N2Bound 865 241 11
      have hId1' : (Idist0 (r := 3) (m := 144) (graphKab 12 12) 0).card ≤ P1 :=
        hId1.trans_eq (by dsimp only [P1])
      have hId2' : (Idist0 (r := 3) (m := 144) (graphKabContract 12 12) 0).card ≤ P2 :=
        hId2.trans_eq (by dsimp only [P2])
      have ha1 : (Idist0 (r := 3) (m := 144) (graphKab 12 12) 0).card * 1 * 3 ^ 144 ≤ P1 * 3 ^ 144 := by
        rw [mul_one]; exact Nat.mul_le_mul_right _ hId1'
      have ha2 : (Idist0 (r := 3) (m := 144) (graphKabContract 12 12) 0).card * 144 * 3 ^ 143 ≤ P2 * 144 * 3 ^ 143 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hId2')
      have hsum_le : ((Idist0 (r := 3) (m := 144) (graphKab 12 12) 0).card * 1 * 3 ^ 144) * D2 +
          ((Idist0 (r := 3) (m := 144) (graphKabContract 12 12) 0).card * 144 * 3 ^ 143) * D1 ≤
          (P1 * 3 ^ 144) * D2 + (P2 * 144 * 3 ^ 143) * D1 :=
        Nat.add_le_add (Nat.mul_le_mul_right _ ha1) (Nat.mul_le_mul_right _ ha2)
      have hcomb : ∀ a b c d : ℕ, 4 * a < c → 4 * b < 3 * d → a * d + b * c < c * d :=
        fun a b c d ha hb => by nlinarith
      have hstrict : (P1 * 3 ^ 144) * D2 + (P2 * 144 * 3 ^ 143) * D1 < D1 * D2 :=
        hcomb (P1 * 3 ^ 144) (P2 * 144 * 3 ^ 143) D1 D2 h1 h2
      exact lt_of_le_of_lt hsum_le hstrict
    have hΔ1 : ∃ u : Fin (12 + 12), 2 ≤ ((graphKab 12 12).neighborFinset u).card := ⟨0, by
      have hsub : ({⟨12, by decide⟩, ⟨13, by decide⟩} : Finset (Fin 24)) ⊆ (graphKab 12 12).neighborFinset 0 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by decide)
      exact (Finset.card_pair (by decide : (12 : Fin 24) ≠ 13)) ▸ Finset.card_le_card hsub⟩
    have hΔ2 : ∃ u : Fin (12 + 12 - 1), 2 ≤ ((graphKabContract 12 12).neighborFinset u).card := ⟨0, by
      have hsub : ({⟨1, by decide⟩, ⟨2, by decide⟩} : Finset (Fin 23)) ⊆ (graphKabContract 12 12).neighborFinset 0 := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset _ _ _).mpr (by decide)
      exact (Finset.card_pair (by decide : (1 : Fin 23) ≠ 2)) ▸ Finset.card_le_card hsub⟩
    exact exists_rainbow_free_cyclic_two_of_bound (r := 3) (m := 144) (e₁ := 144) (e₂ := 143)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (graphKab 12 12) 0 (graphKabContract 12 12) 0
      (show (graphKab 12 12).edgeFinset.card = 144 from card_edges_graphKab 12 12)
      (show (graphKabContract 12 12).edgeFinset.card = 143 from card_edges_graphKabContract (by decide) (by decide))
      hΔ1 hΔ2 Aut1 hAa1 Aut2 hAa2 hbound
  rcases hbase with ⟨c₀, h1, h2⟩
  exact not_hasBalancedRainbowProperty_of_Kab_base (a := 12) (b := 12) (t := 6) (by decide) (by decide) (by decide) c₀ h1 h2

/-- **Theorem 2b — Universal Bipartite Disproof**:
For EVERY `a ≥ 12`, the complete bipartite graph `K_{a,a}` fails the balanced rainbow property (`#811`)! -/
theorem not_hasBalancedRainbowProperty_Kaa_ge_12 (a : ℕ) (ha : 12 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphKab a a) := by
  by_cases h12 : a = 12
  · subst h12; exact not_hasBalancedRainbowProperty_K12_12
  · exact not_hasBalancedRainbowProperty_Kaa_ge_13 a (by omega)

end Erdos811.TheoryOf811

