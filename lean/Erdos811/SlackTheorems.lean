import Erdos811.Core
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.NormNum

/-!
# General Slack Color Theorems for Erdős Problem #811 (Pure-Kernel Lean 4.33.1)

Integrated pure-kernel `Erdos811` module, zero `sorry`, zero `native_decide`, zero custom axioms:
1. `sum_same_eq`, `sum_card_badNbrs_mul_le`, `exists_low_deg_set` (`B_α` pair-sum & Markov pruning)
2. `hasRainbow_K4_ge12` & `hasRainbow_K4_ge13` (Theorem 3: 10-line Cauchy-Schwarz proof, zero exceptions!)
3. `sum_adj_coll_eq`, `sum_disj_coll_eq` (exact Union Bound collision identities)
4. `hasRainbow_2regular_ge_2e_sub_2` (Theorem 1: all 2-regular 2-cores, `m ≥ 2e - 2`, `t ≥ e*(e-2)+1`)
5. `hasRainbow_degenerate_linear` (Theorem 2: `d`-degenerate linear bound, `η = 1/2`)
-/

namespace Erdos811.Slack

open Finset Erdos811

/-! ### 0. Monochromatic-Cherry Pair Count `same` and `B_α` Markov Pruning -/

/-- Number of common-color neighbors `w ∉ {u, v}` forming a monochromatic cherry `(u, w, v)`. -/
def same {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun w => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)).card

lemma same_symm {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) :
    same c u v = same c v u := by
  unfold same
  congr 1; ext w
  simp only [mem_filter, mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, h3.symm⟩

/-- Exact pair-sum identity:
`∑ u, ∑ v ≠ u, same c u v = n * (n - 1) * (t - 1)`. -/
theorem sum_same_eq {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, same c u v = n * (n - 1) * (t - 1) := by
  have h1 : ∀ u : Fin n, ∑ v ∈ Finset.univ.erase u, same c u v =
      ∑ w ∈ Finset.univ.erase u, ((c.colorNeighbors w (c.color w u)).erase u).card := by
    intro u
    unfold same
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hsplit : ∑ w : Fin n, ∑ v ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w then 1 else 0) =
      ∑ w ∈ Finset.univ.erase u, ∑ v ∈ Finset.univ.erase u,
        (if w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w then 1 else 0) := by
      symm
      refine Finset.sum_subset (Finset.erase_subset u _) ?_
      intro w _ hw
      have hwu : w = u := by simpa using hw
      subst hwu; simp
    rw [hsplit]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwu : w ≠ u := (Finset.mem_erase.mp hw).1
    rw [← Finset.card_filter]
    congr 1; ext v
    simp only [mem_filter, mem_erase, mem_univ, and_true,
      BalancedColoring.mem_colorNeighbors, c.symm u w, c.symm v w]
    constructor
    · rintro ⟨hvu, _, hvw, heq⟩; exact ⟨hvu, hvw.symm, heq.symm⟩
    · rintro ⟨hvu, hvw, heq⟩; exact ⟨hvu, hwu, hvw.symm, heq.symm⟩
  simp_rw [h1]
  have h2 : ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u,
      ((c.colorNeighbors w (c.color w u)).erase u).card =
    ∑ w : Fin n, ∑ _u ∈ Finset.univ.erase w, (t - 1) := by
    have hswap : ∀ (p : Fin n → Fin n → ℕ),
        ∑ u : Fin n, ∑ w ∈ Finset.univ.erase u, p u w =
        ∑ w : Fin n, ∑ u ∈ Finset.univ.erase w, p u w := by
      intro p
      trans ∑ u : Fin n, ∑ w : Fin n, if w ≠ u then p u w else 0
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext w; simp
      trans ∑ w : Fin n, ∑ u : Fin n, if w ≠ u then p u w else 0
      · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.sum_filter]; congr 1; ext u; simp [ne_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun u hu => ?_
    have huw : u ≠ w := (Finset.mem_erase.mp hu).1
    have hmem : u ∈ c.colorNeighbors w (c.color w u) := by
      simp [BalancedColoring.mem_colorNeighbors, huw]
    rw [Finset.card_erase_of_mem hmem, c.card_colorNeighbors]
  rw [h2]
  simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]

/-- Bad-pair neighborhood of `u` in `B_τ := {uv : τ ≤ same c u v}` (integer threshold `τ`). -/
def badNbrs {n m t : ℕ} (c : BalancedColoring n m t) (τ : ℕ) (u : Fin n) : Finset (Fin n) :=
  (Finset.univ.erase u).filter (fun v => τ ≤ same c u v)

/-- Markov bound on the sum of degrees in `B_τ`. -/
theorem sum_card_badNbrs_mul_le {n m t : ℕ} (c : BalancedColoring n m t) (τ : ℕ) :
    τ * ∑ u : Fin n, (badNbrs c τ u).card ≤ n * (n - 1) * (t - 1) := by
  rw [← sum_same_eq c, Finset.mul_sum]
  refine Finset.sum_le_sum fun u _ => ?_
  calc τ * (badNbrs c τ u).card
      = ∑ _v ∈ badNbrs c τ u, τ := by simp [mul_comm]
    _ ≤ ∑ v ∈ badNbrs c τ u, same c u v :=
        Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
    _ ≤ ∑ v ∈ Finset.univ.erase u, same c u v :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- Existence of `r` vertices of small degree:
each `s ∈ S` satisfies `(n - r + 1) * d s ≤ ∑ u, d u`. -/
lemma exists_low_deg_set {n : ℕ} (d : Fin n → ℕ) {r : ℕ} (hr : r ≤ n) :
    ∃ S : Finset (Fin n), S.card = r ∧
      ∀ s ∈ S, (n - r + 1) * d s ≤ ∑ u : Fin n, d u := by
  induction r with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ r ih =>
    rcases ih (by omega) with ⟨S, hScard, hSdeg⟩
    have hcard_rem : (Finset.univ \ S).card = n - r := by
      have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
      rw [Finset.card_univ, Fintype.card_fin, hScard] at this
      omega
    have hne : (Finset.univ \ S).Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.exists_min_image (Finset.univ \ S) d hne with ⟨x, hxmem, hxmin⟩
    have hx_not : x ∉ S := (Finset.mem_sdiff.mp hxmem).2
    refine ⟨insert x S, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not, hScard]
    · intro s hs
      have hxbound : (n - r) * d x ≤ ∑ u : Fin n, d u := by
        calc (n - r) * d x
            = ∑ _u ∈ Finset.univ \ S, d x := by rw [Finset.sum_const, smul_eq_mul, hcard_rem]
          _ ≤ ∑ u ∈ Finset.univ \ S, d u := Finset.sum_le_sum fun u hu => hxmin u hu
          _ ≤ ∑ u : Fin n, d u := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · rwa [show n - (r + 1) + 1 = n - r by omega]
      · exact le_trans (Nat.mul_le_mul_right _ (by omega : n - (r + 1) + 1 ≤ n - r + 1)) (hSdeg s hsS)

/-! ### 1. Theorem 3: `K_4` for All `m ≥ 12, t ≥ 1` (Zero Exceptions!) -/

private def monoE {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun z => z ≠ u ∧ z ≠ v ∧
    c.color u z = c.color u v ∧ c.color v z = c.color u v)).card

private def b0E {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun z => z ≠ u ∧ z ≠ v ∧
    c.color u z = c.color v z ∧ c.color u z ≠ c.color u v)).card

private def rainE {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) : ℕ :=
  (Finset.univ.filter (fun z => z ≠ u ∧ z ≠ v ∧
    c.color u z ≠ c.color v z ∧ c.color u z ≠ c.color u v ∧ c.color v z ≠ c.color u v)).card

private lemma pair_tri_identity {n m t : ℕ} (c : BalancedColoring n m t)
    {u v : Fin n} (huv : u ≠ v) :
    rainE c u v + b0E c u v + 2 * (t - 1) = (n - 2) + monoE c u v := by
  set c0 := c.color u v
  set Rset := (Finset.univ.erase u).erase v
  have hRcard : Rset.card = n - 2 := by
    have hv_in : v ∈ Finset.univ.erase u := by simp [huv.symm]
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin]
    omega
  have hu_card : (Rset.filter (fun z => c.color u z = c0)).card = t - 1 := by
    have heq : Rset.filter (fun z => c.color u z = c0) = (c.colorNeighbors u c0).erase v := by
      ext z; simp only [Rset, mem_filter, mem_erase, mem_univ, and_true,
        BalancedColoring.mem_colorNeighbors]; tauto
    have hv_in : v ∈ c.colorNeighbors u c0 := by
      simp [BalancedColoring.mem_colorNeighbors, huv.symm, c0]
    rw [heq, Finset.card_erase_of_mem hv_in, c.card_colorNeighbors]
  have hv_card : (Rset.filter (fun z => c.color v z = c0)).card = t - 1 := by
    have heq : Rset.filter (fun z => c.color v z = c0) = (c.colorNeighbors v c0).erase u := by
      ext z; simp only [Rset, mem_filter, mem_erase, mem_univ, and_true,
        BalancedColoring.mem_colorNeighbors, c0, c.symm u v]; tauto
    have hu_in : u ∈ c.colorNeighbors v c0 := by
      simp [BalancedColoring.mem_colorNeighbors, huv, c0, c.symm u v]
    rw [heq, Finset.card_erase_of_mem hu_in, c.card_colorNeighbors]
  have hsum : ∑ z ∈ Rset,
      ((if c.color u z ≠ c.color v z ∧ c.color u z ≠ c0 ∧ c.color v z ≠ c0 then 1 else 0) +
       (if c.color u z = c.color v z ∧ c.color u z ≠ c0 then 1 else 0) +
       (if c.color u z = c0 then 1 else 0) +
       (if c.color v z = c0 then 1 else 0)) =
      ∑ z ∈ Rset, (1 + if c.color u z = c0 ∧ c.color v z = c0 then 1 else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    set a := c.color u z; set b := c.color v z
    by_cases ha : a = c0 <;> by_cases hb : b = c0 <;> by_cases hab : a = b <;> simp [ha, hb, hab]
  simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
    ← Finset.card_filter] at hsum
  have hm : (Rset.filter (fun z => c.color u z = c0 ∧ c.color v z = c0)).card = monoE c u v := by
    unfold monoE; congr 1; ext z; simp only [Rset, mem_filter, mem_erase, mem_univ, and_true, c0]; tauto
  have hb : (Rset.filter (fun z => c.color u z = c.color v z ∧ c.color u z ≠ c0)).card = b0E c u v := by
    unfold b0E; congr 1; ext z; simp only [Rset, mem_filter, mem_erase, mem_univ, and_true, c0]; tauto
  have hr : (Rset.filter (fun z => c.color u z ≠ c.color v z ∧ c.color u z ≠ c0 ∧ c.color v z ≠ c0)).card = rainE c u v := by
    unfold rainE; congr 1; ext z; simp only [Rset, mem_filter, mem_erase, mem_univ, and_true, c0]; tauto
  omega

/-- Fast rainbow `K_4` builder from 4 distinct vertices with 6 distinct edge colors. -/
private lemma hasRainbow_K4_of_four {n m t : ℕ} (c : BalancedColoring n m t)
    (u v w z : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z) (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (hc1 : c.color u v ≠ c.color u w) (hc2 : c.color u v ≠ c.color u z)
    (hc3 : c.color u v ≠ c.color v w) (hc4 : c.color u v ≠ c.color v z)
    (hc5 : c.color u v ≠ c.color w z) (hc6 : c.color u w ≠ c.color u z)
    (hc7 : c.color u w ≠ c.color v w) (hc8 : c.color u w ≠ c.color v z)
    (hc9 : c.color u w ≠ c.color w z) (hc10 : c.color u z ≠ c.color v w)
    (hc11 : c.color u z ≠ c.color v z) (hc12 : c.color u z ≠ c.color w z)
    (hc13 : c.color v w ≠ c.color v z) (hc14 : c.color v w ≠ c.color w z)
    (hc15 : c.color v z ≠ c.color w z) :
    HasRainbow c graphK4 := by
  let fn : Fin 4 → Fin n := fun i => match i with | 0 => u | 1 => v | 2 => w | 3 => z
  have hinj : Function.Injective fn := by
    intro i j hij
    match i, j with
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => rfl
    | 0, 1 => exact (huv hij).elim | 1, 0 => exact (huv hij.symm).elim
    | 0, 2 => exact (huw hij).elim | 2, 0 => exact (huw hij.symm).elim
    | 0, 3 => exact (huz hij).elim | 3, 0 => exact (huz hij.symm).elim
    | 1, 2 => exact (hvw hij).elim | 2, 1 => exact (hvw hij.symm).elim
    | 1, 3 => exact (hvz hij).elim | 3, 1 => exact (hvz hij.symm).elim
    | 2, 3 => exact (hwz hij).elim | 3, 2 => exact (hwz hij.symm).elim
  have hcls : ∀ i j : Fin 4, i ≠ j →
      (s(i, j) = s(0, 1) ∧ c.color (fn i) (fn j) = c.color u v) ∨
      (s(i, j) = s(0, 2) ∧ c.color (fn i) (fn j) = c.color u w) ∨
      (s(i, j) = s(0, 3) ∧ c.color (fn i) (fn j) = c.color u z) ∨
      (s(i, j) = s(1, 2) ∧ c.color (fn i) (fn j) = c.color v w) ∨
      (s(i, j) = s(1, 3) ∧ c.color (fn i) (fn j) = c.color v z) ∨
      (s(i, j) = s(2, 3) ∧ c.color (fn i) (fn j) = c.color w z) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact Or.inl ⟨rfl, rfl⟩
    | 1, 0 => exact Or.inl ⟨Sym2.eq_swap, c.symm v u⟩
    | 0, 2 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | 2, 0 => exact Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm w u⟩)
    | 0, 3 => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | 3, 0 => exact Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm z u⟩))
    | 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    | 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm w v⟩)))
    | 1, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    | 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Sym2.eq_swap, c.symm z v⟩))))
    | 2, 3 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
    | 3, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Sym2.eq_swap, c.symm z w⟩))))
    | 0, 0 | 1, 1 | 2, 2 | 3, 3 => exact (hij rfl).elim
  refine ⟨⟨fn, hinj⟩, ?_⟩
  intro a b d e hab hde hcol
  have contra : ∀ {p q : Fin m}, p ≠ q → p = q → False := fun h1 h2 => h1 h2
  rcases hcls a b (graphK4.ne_of_adj hab) with ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ | ⟨s1, e1⟩ <;>
  rcases hcls d e (graphK4.ne_of_adj hde) with ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩ | ⟨s2, e2⟩
  all_goals first
    | exact s1.trans s2.symm
    | exact (hc1 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc1 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc2 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc2 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc3 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc3 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc4 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc4 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc5 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc5 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc6 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc6 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc7 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc7 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc8 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc8 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc9 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc9 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc10 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc10 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc11 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc11 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc12 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc12 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc13 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc13 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc14 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc14 (e2.symm.trans (hcol.symm.trans e1))).elim
    | exact (hc15 (e1.symm.trans (hcol.trans e2))).elim
    | exact (hc15 (e2.symm.trans (hcol.symm.trans e1))).elim

private lemma k4_tri_bound {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 12 ≤ m) (ht : 1 ≤ t) (hno : ¬HasRainbow c graphK4)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hc12 : c.color u v ≠ c.color u w) (hc13 : c.color u v ≠ c.color v w)
    (hc23 : c.color u w ≠ c.color v w) :
    rainE c u v + rainE c u w + rainE c v w ≤ (2 * m + 3) * t - 1 := by
  have h := True
  · set c1 := c.color u v
    set c2 := c.color u w
    set c3 := c.color v w
    set Rest := ((Finset.univ.erase u).erase v).erase w
    have hRest_card : Rest.card = n - 3 := by
      have hw_in : w ∈ (Finset.univ.erase u).erase v := by simp [hvw.symm, huw.symm]
      have hv_in : v ∈ Finset.univ.erase u := by simp [huv.symm]
      rw [Finset.card_erase_of_mem hw_in, Finset.card_erase_of_mem hv_in,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    have hpoint : ∀ z ∈ Rest,
        1 + (if c.color u z = c1 ∧ c.color v z = c1 then 1 else 0)
          + (if c.color u z = c2 ∧ c.color w z = c2 then 1 else 0)
          + (if c.color v z = c3 ∧ c.color w z = c3 then 1 else 0)
        ≤ (if c.color u z = c1 ∨ c.color u z = c2 ∨ c.color u z = c3 then 1 else 0)
        + (if c.color v z = c1 ∨ c.color v z = c2 ∨ c.color v z = c3 then 1 else 0)
        + (if c.color w z = c1 ∨ c.color w z = c2 ∨ c.color w z = c3 then 1 else 0)
        + (if c.color u z = c.color v z ∧ c.color u z ≠ c1 then 1 else 0)
        + (if c.color u z = c.color w z ∧ c.color u z ≠ c2 then 1 else 0)
        + (if c.color v z = c.color w z ∧ c.color v z ≠ c3 then 1 else 0) := by
      intro z hz
      simp only [Rest, mem_erase, mem_univ, and_true] at hz
      rcases hz with ⟨hzw, hzv, hzu⟩
      by_cases h1 : c.color u z = c1 ∨ c.color u z = c2 ∨ c.color u z = c3 <;>
      by_cases h2 : c.color v z = c1 ∨ c.color v z = c2 ∨ c.color v z = c3 <;>
      by_cases h3 : c.color w z = c1 ∨ c.color w z = c2 ∨ c.color w z = c3
      · -- all 3 hit old colors: LHS ≤ 4, RHS ≥ 3; show impossible to have ≥ 2 mono hits!
        simp only [h1, h2, h3, ↓reduceIte]
        have h12 : ¬((c.color u z = c1 ∧ c.color v z = c1) ∧ (c.color u z = c2 ∧ c.color w z = c2)) :=
          fun ⟨a, b⟩ => hc12 (a.1.symm.trans b.1)
        have h13 : ¬((c.color u z = c1 ∧ c.color v z = c1) ∧ (c.color v z = c3 ∧ c.color w z = c3)) :=
          fun ⟨a, b⟩ => hc13 (a.2.symm.trans b.1)
        have h23 : ¬((c.color u z = c2 ∧ c.color w z = c2) ∧ (c.color v z = c3 ∧ c.color w z = c3)) :=
          fun ⟨a, b⟩ => hc23 (a.2.symm.trans b.2)
        by_cases m1 : c.color u z = c1 ∧ c.color v z = c1
        · have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun b => h12 ⟨m1, b⟩
          have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun b => h13 ⟨m1, b⟩
          rw [if_pos m1, if_neg m2, if_neg m3]; omega
        · by_cases m2 : c.color u z = c2 ∧ c.color w z = c2
          · have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun b => h23 ⟨m2, b⟩
            rw [if_neg m1, if_pos m2, if_neg m3]; omega
          · by_cases m3 : c.color v z = c3 ∧ c.color w z = c3
            · rw [if_neg m1, if_neg m2, if_pos m3]; omega
            · rw [if_neg m1, if_neg m2, if_neg m3]; omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨_, b⟩ => h3 (Or.inr (Or.inl b))
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨_, b⟩ => h3 (Or.inr (Or.inr b))
        simp [m2, m3]; by_cases m1 : c.color u z = c1 ∧ c.color v z = c1 <;> simp [m1] <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨_, b⟩ => h2 (Or.inl b)
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨a, _⟩ => h2 (Or.inr (Or.inr a))
        simp [m1, m3]; by_cases m2 : c.color u z = c2 ∧ c.color w z = c2 <;> simp [m2] <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨_, b⟩ => h2 (Or.inl b)
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨_, b⟩ => h3 (Or.inr (Or.inl b))
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨a, _⟩ => h2 (Or.inr (Or.inr a))
        simp [m1, m2, m3]; omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨a, _⟩ => h1 (Or.inl a)
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨a, _⟩ => h1 (Or.inr (Or.inl a))
        simp [m1, m2]; by_cases m3 : c.color v z = c3 ∧ c.color w z = c3 <;> simp [m3] <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨a, _⟩ => h1 (Or.inl a)
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨a, _⟩ => h1 (Or.inr (Or.inl a))
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨_, b⟩ => h3 (Or.inr (Or.inr b))
        simp [m1, m2, m3]; omega
      · simp only [h1, h2, h3, ↓reduceIte]
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨a, _⟩ => h1 (Or.inl a)
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨a, _⟩ => h1 (Or.inr (Or.inl a))
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨a, _⟩ => h2 (Or.inr (Or.inr a))
        simp [m1, m2, m3]; omega
      · -- none hit {c1, c2, c3}: two of c(uz), c(vz), c(wz) must coincide, else rainbow K_4!
        have m1 : ¬(c.color u z = c1 ∧ c.color v z = c1) := fun ⟨a, _⟩ => h1 (Or.inl a)
        have m2 : ¬(c.color u z = c2 ∧ c.color w z = c2) := fun ⟨a, _⟩ => h1 (Or.inr (Or.inl a))
        have m3 : ¬(c.color v z = c3 ∧ c.color w z = c3) := fun ⟨a, _⟩ => h2 (Or.inr (Or.inr a))
        simp only [h1, h2, h3, m1, m2, m3, ↓reduceIte]
        push Not at h1 h2 h3
        by_cases e1 : c.color u z = c.color v z
        · have h1' : (if c.color u z = c.color v z ∧ c.color u z ≠ c1 then 1 else 0) = 1 :=
            if_pos ⟨e1, h1.1⟩
          omega
        · by_cases e2 : c.color u z = c.color w z
          · have h2' : (if c.color u z = c.color w z ∧ c.color u z ≠ c2 then 1 else 0) = 1 :=
              if_pos ⟨e2, h1.2.1⟩
            omega
          · by_cases e3 : c.color v z = c.color w z
            · have h3' : (if c.color v z = c.color w z ∧ c.color v z ≠ c3 then 1 else 0) = 1 :=
                if_pos ⟨e3, h2.2.2⟩
              omega
            · exfalso; apply hno
              exact hasRainbow_K4_of_four c u v w z huv huw hzu.symm hvw hzv.symm hzw.symm
                hc12 h1.1.symm hc13 h2.1.symm h3.1.symm h1.2.1.symm hc23 h2.2.1.symm h3.2.1.symm
                h1.2.2 e1 e2 h2.2.2.symm h3.2.2.symm e3
    have hsum := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.card_filter] at hsum
    have hcorner : ∀ (x y1 y2 : Fin n) (a b d : Fin m),
        x ≠ y1 → x ≠ y2 →
        c.color x y1 = a → c.color x y2 = b →
        (((Finset.univ.erase x).erase y1).erase y2 |>.filter
          (fun z => c.color x z = a ∨ c.color x z = b ∨ c.color x z = d)).card ≤ 3 * t - 2 := by
      intro x y1 y2 a b d hxy1 hxy2 hca hcb
      set S := ((Finset.univ.erase x).erase y1).erase y2
      have h1 : (S.filter (fun z => c.color x z = a)).card ≤ t - 1 := by
        have hsub : S.filter (fun z => c.color x z = a) ⊆ (c.colorNeighbors x a).erase y1 := by
          intro z hz; simp only [S, mem_filter, mem_erase, mem_univ, and_true,
            BalancedColoring.mem_colorNeighbors] at hz ⊢; exact ⟨hz.1.2.1, hz.1.2.2, hz.2⟩
        have hy_in : y1 ∈ c.colorNeighbors x a := by
          simp [BalancedColoring.mem_colorNeighbors, hxy1.symm, hca]
        calc _ ≤ ((c.colorNeighbors x a).erase y1).card := Finset.card_le_card hsub
          _ = t - 1 := by rw [Finset.card_erase_of_mem hy_in, c.card_colorNeighbors]
      have h2 : (S.filter (fun z => c.color x z = b)).card ≤ t - 1 := by
        have hsub : S.filter (fun z => c.color x z = b) ⊆ (c.colorNeighbors x b).erase y2 := by
          intro z hz; simp only [S, mem_filter, mem_erase, mem_univ, and_true,
            BalancedColoring.mem_colorNeighbors] at hz ⊢; exact ⟨hz.1.1, hz.1.2.2, hz.2⟩
        have hy_in : y2 ∈ c.colorNeighbors x b := by
          simp [BalancedColoring.mem_colorNeighbors, hxy2.symm, hcb]
        calc _ ≤ ((c.colorNeighbors x b).erase y2).card := Finset.card_le_card hsub
          _ = t - 1 := by rw [Finset.card_erase_of_mem hy_in, c.card_colorNeighbors]
      have h3 : (S.filter (fun z => c.color x z = d)).card ≤ t := by
        have hsub : S.filter (fun z => c.color x z = d) ⊆ c.colorNeighbors x d := by
          intro z hz; simp only [S, mem_filter, mem_erase, mem_univ, and_true,
            BalancedColoring.mem_colorNeighbors] at hz ⊢; exact ⟨hz.1.2.2, hz.2⟩
        calc _ ≤ (c.colorNeighbors x d).card := Finset.card_le_card hsub
          _ = t := c.card_colorNeighbors x d
      have hu : (S.filter (fun z => c.color x z = a ∨ c.color x z = b ∨ c.color x z = d)).card ≤
          (S.filter (fun z => c.color x z = a)).card +
          (S.filter (fun z => c.color x z = b)).card +
          (S.filter (fun z => c.color x z = d)).card := by
        calc _ = ((S.filter (fun z => c.color x z = a) ∪ S.filter (fun z => c.color x z = b)) ∪
                  S.filter (fun z => c.color x z = d)).card := by
                  congr 1; ext z; simp only [mem_union, mem_filter]; tauto
          _ ≤ (S.filter (fun z => c.color x z = a) ∪ S.filter (fun z => c.color x z = b)).card +
              (S.filter (fun z => c.color x z = d)).card := Finset.card_union_le _ _
          _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
      omega
    have hc_u : (Rest.filter (fun z => c.color u z = c1 ∨ c.color u z = c2 ∨ c.color u z = c3)).card ≤ 3 * t - 2 :=
      hcorner u v w c1 c2 c3 huv huw rfl rfl
    have hc_v : (Rest.filter (fun z => c.color v z = c1 ∨ c.color v z = c2 ∨ c.color v z = c3)).card ≤ 3 * t - 2 := by
      have hperm : Rest = ((Finset.univ.erase v).erase u).erase w := by
        ext z; simp only [Rest, mem_erase, mem_univ, and_true]; tauto
      rw [hperm]
      have h := hcorner v u w c1 c3 c2 huv.symm hvw (c.symm v u) rfl
      convert h using 2; ext z; simp only [mem_filter]; tauto
    have hc_w : (Rest.filter (fun z => c.color w z = c1 ∨ c.color w z = c2 ∨ c.color w z = c3)).card ≤ 3 * t - 2 := by
      have hperm : Rest = ((Finset.univ.erase w).erase u).erase v := by
        ext z; simp only [Rest, mem_erase, mem_univ, and_true]; tauto
      rw [hperm]
      have h := hcorner w u v c2 c3 c1 huw.symm hvw.symm (c.symm w u) (c.symm w v)
      convert h using 2; ext z; simp only [mem_filter]; tauto
    have hm_uv : (Rest.filter (fun z => c.color u z = c1 ∧ c.color v z = c1)).card = monoE c u v := by
      unfold monoE; congr 1; ext z; simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c1]
      exact ⟨fun ⟨⟨_, hzv, hzu⟩, h⟩ => ⟨hzu, hzv, h⟩,
             fun ⟨hzu, hzv, ha, hb⟩ => ⟨⟨by rintro rfl; exact hc12 ha.symm, hzv, hzu⟩, ha, hb⟩⟩
    have hm_uw : (Rest.filter (fun z => c.color u z = c2 ∧ c.color w z = c2)).card = monoE c u w := by
      unfold monoE; congr 1; ext z; simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c2]
      exact ⟨fun ⟨⟨hzw, _, hzu⟩, h⟩ => ⟨hzu, hzw, h⟩,
             fun ⟨hzu, hzw, ha, hb⟩ => ⟨⟨hzw, by rintro rfl; exact hc12 ha, hzu⟩, ha, hb⟩⟩
    have hm_vw : (Rest.filter (fun z => c.color v z = c3 ∧ c.color w z = c3)).card = monoE c v w := by
      unfold monoE; congr 1; ext z; simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c3]
      exact ⟨fun ⟨⟨hzw, hzv, _⟩, h⟩ => ⟨hzv, hzw, h⟩,
             fun ⟨hzv, hzw, ha, hb⟩ => ⟨⟨hzw, hzv, by intro hzu; exact hc13 (by change c.color u v = c.color v w; rw [← hzu, c.symm z v]; exact ha)⟩, ha, hb⟩⟩
    have hb_uv : (Rest.filter (fun z => c.color u z = c.color v z ∧ c.color u z ≠ c1)).card ≤ b0E c u v := by
      unfold b0E; refine Finset.card_le_card fun z hz => ?_
      simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c1] at hz ⊢; exact ⟨hz.1.2.2, hz.1.2.1, hz.2⟩
    have hb_uw : (Rest.filter (fun z => c.color u z = c.color w z ∧ c.color u z ≠ c2)).card ≤ b0E c u w := by
      unfold b0E; refine Finset.card_le_card fun z hz => ?_
      simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c2] at hz ⊢; exact ⟨hz.1.2.2, hz.1.1, hz.2⟩
    have hb_vw : (Rest.filter (fun z => c.color v z = c.color w z ∧ c.color v z ≠ c3)).card ≤ b0E c v w := by
      unfold b0E; refine Finset.card_le_card fun z hz => ?_
      simp only [Rest, mem_filter, mem_erase, mem_univ, true_and, and_true, c3] at hz ⊢; exact ⟨hz.1.2.1, hz.1.1, hz.2⟩
    have hi_uv := pair_tri_identity c huv
    have hi_uw := pair_tri_identity c huw
    have hi_vw := pair_tri_identity c hvw
    have hmt_le : 12 * t ≤ m * t := Nat.mul_le_mul_right t hm
    have hsub_t : (3 * t - 2) + 2 = 3 * t := by omega
    have hsub_n2 : (n - 2) + 2 = n := by omega
    have hsub_n3 : (n - 3) + 3 = n := by omega
    have hsub_t1 : (t - 1) + 1 = t := by omega
    have hsub_rhs : ((2 * m + 3) * t - 1) + 1 = (2 * m + 3) * t := by
      have : 1 ≤ (2 * m + 3) * t := Nat.mul_pos (by omega) ht; omega
    linarith [hRest_card, hsum, hc_u, hc_v, hc_w, hm_uv, hm_uw, hm_vw, hb_uv, hb_uw, hb_vw, hi_uv, hi_uw, hi_vw]

/-- **Theorem 3 (`K_4` for all `m ≥ 12, t ≥ 1`, zero exceptions!)**:
Every balanced `m`-coloring of `K_{mt+1}` with `m ≥ 12` and `t ≥ 1` contains a rainbow `K_4`. -/
theorem hasRainbow_K4_ge12 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 12 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK4 := by
  by_contra hno
  set Rset := (orderedTriples n).filter (fun p =>
      c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
      c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
      c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2)
  have htri_bound : ∀ p ∈ Rset,
      rainE c p.1 p.2.1 + rainE c p.1 p.2.2 + rainE c p.2.1 p.2.2 ≤ (2 * m + 3) * t - 1 := by
    intro ⟨u, v, w⟩ hp
    simp only [Rset, orderedTriples, mem_filter, mem_univ, true_and] at hp
    rcases hp with ⟨⟨huv, huw, hvw⟩, hc12, hc13, hc23⟩
    exact k4_tri_bound c hn hm ht hno huv huw hvw hc12 hc13 hc23
  have hsum_ub : ∑ p ∈ Rset, (rainE c p.1 p.2.1 + rainE c p.1 p.2.2 + rainE c p.2.1 p.2.2) ≤
      orderedRainbowTri c * ((2 * m + 3) * t - 1) := by
    calc _ ≤ ∑ _p ∈ Rset, ((2 * m + 3) * t - 1) := Finset.sum_le_sum htri_bound
      _ = Rset.card * ((2 * m + 3) * t - 1) := by simp [Finset.sum_const, smul_eq_mul]
      _ = orderedRainbowTri c * ((2 * m + 3) * t - 1) := rfl
  set Pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun q => q.1 ≠ q.2)
  have hPairs_card : Pairs.card = n * (n - 1) := by
    have : Pairs.card = ∑ u : Fin n, (Finset.univ.erase u).card := by
      have hbi : Pairs = Finset.univ.biUnion (fun u : Fin n =>
          (Finset.univ.erase u).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩) := by
        ext ⟨u, v⟩
        simp only [Pairs, mem_filter, mem_univ, true_and, and_true, mem_biUnion, mem_map, mem_erase]
        exact ⟨fun h => ⟨u, v, h.symm, rfl⟩,
               by rintro ⟨a, b, hba, hab⟩; rcases Prod.mk.inj hab with ⟨rfl, rfl⟩; exact hba.symm⟩
      rw [hbi, Finset.card_biUnion]
      · simp
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
        simp only [mem_map] at h1 h2
        rcases h1 with ⟨_, _, h1e⟩; rcases h2 with ⟨_, _, h2e⟩
        exact hne ((Prod.mk.inj h1e).1.trans (Prod.mk.inj h2e).1.symm)
    rw [this]; simp [Finset.card_erase_of_mem]
  have hsum_R_eq : ∑ q ∈ Pairs, rainE c q.1 q.2 = orderedRainbowTri c := by
    symm
    calc orderedRainbowTri c
        = ∑ p : Fin n × Fin n × Fin n,
            (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
                c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
                c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
                c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2 then 1 else 0) := by
          unfold orderedRainbowTri; rw [Finset.card_filter]; unfold orderedTriples; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨u, v, w⟩ _ => by
            by_cases h1 : u ≠ v ∧ u ≠ w ∧ v ≠ w <;>
            by_cases h2 : c.color u v ≠ c.color u w ∧ c.color u v ≠ c.color v w ∧ c.color u w ≠ c.color v w <;>
            simp [h1, h2]
      _ = ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            (if u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ c.color u v ≠ c.color u z ∧
                c.color u v ≠ c.color v z ∧ c.color u z ≠ c.color v z then 1 else 0) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
      _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then rainE c u v else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases huv : u = v
          · subst huv; simp
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
            unfold rainE; rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun z _ => ?_
            refine if_congr ?_ rfl rfl
            exact ⟨fun ⟨huz, hvz, h1, h2, h3⟩ => ⟨Ne.symm huz, Ne.symm hvz, h3, Ne.symm h1, Ne.symm h2⟩,
                   fun ⟨hzu, hzv, h3, h1, h2⟩ => ⟨Ne.symm hzu, Ne.symm hzv, Ne.symm h1, Ne.symm h2, h3⟩⟩
      _ = ∑ q ∈ Pairs, rainE c q.1 q.2 := by
          symm
          calc ∑ q ∈ Pairs, rainE c q.1 q.2
              = ∑ q : Fin n × Fin n, if q.1 ≠ q.2 then rainE c q.1 q.2 else 0 := Finset.sum_filter _ _
            _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then rainE c u v else 0 := Fintype.sum_prod_type _
  have hsq1 : ∑ p ∈ Rset, rainE c p.1 p.2.1 = ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2 := by
    calc ∑ p ∈ Rset, rainE c p.1 p.2.1
        = ∑ p : Fin n × Fin n × Fin n,
            (if p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
                c.color p.1 p.2.1 ≠ c.color p.1 p.2.2 ∧
                c.color p.1 p.2.1 ≠ c.color p.2.1 p.2.2 ∧
                c.color p.1 p.2.2 ≠ c.color p.2.1 p.2.2 then rainE c p.1 p.2.1 else 0) := by
          unfold Rset; rw [Finset.sum_filter]; unfold orderedTriples; rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun ⟨u, v, w⟩ _ => by
            by_cases h1 : u ≠ v ∧ u ≠ w ∧ v ≠ w <;>
            by_cases h2 : c.color u v ≠ c.color u w ∧ c.color u v ≠ c.color v w ∧ c.color u w ≠ c.color v w <;>
            simp [h1, h2]
      _ = ∑ u : Fin n, ∑ v : Fin n, ∑ z : Fin n,
            (if u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ c.color u v ≠ c.color u z ∧
                c.color u v ≠ c.color v z ∧ c.color u z ≠ c.color v z then rainE c u v else 0) := by
          rw [Fintype.sum_prod_type]
          simp_rw [Fintype.sum_prod_type]
      _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (rainE c u v) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases huv : u = v
          · subst huv; simp
          · simp only [huv, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
            have hcnt : (Finset.univ.filter (fun z : Fin n =>
                u ≠ z ∧ v ≠ z ∧ c.color u v ≠ c.color u z ∧
                c.color u v ≠ c.color v z ∧ c.color u z ≠ c.color v z)).card = rainE c u v := by
              unfold rainE; congr 1; ext z; simp only [mem_filter, mem_univ, true_and]
              exact ⟨fun ⟨huz, hvz, h1, h2, h3⟩ => ⟨Ne.symm huz, Ne.symm hvz, h3, Ne.symm h1, Ne.symm h2⟩,
                     fun ⟨hzu, hzv, h3, h1, h2⟩ => ⟨Ne.symm hzu, Ne.symm hzv, Ne.symm h1, Ne.symm h2, h3⟩⟩
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hcnt, sq]
      _ = ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2 := by
          symm
          calc ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2
              = ∑ q : Fin n × Fin n, if q.1 ≠ q.2 then (rainE c q.1 q.2) ^ 2 else 0 := Finset.sum_filter _ _
            _ = ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then (rainE c u v) ^ 2 else 0 := Fintype.sum_prod_type _
  have hsq2 : ∑ p ∈ Rset, rainE c p.1 p.2.2 = ∑ p ∈ Rset, rainE c p.1 p.2.1 := by
    refine Finset.sum_bij (fun p _ => (p.1, p.2.2, p.2.1))
      (fun ⟨u, v, w⟩ hp => by
        simp only [Rset, orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨huv, huw, hvw⟩, h1, h2, h3⟩
        exact ⟨⟨huw, huv, hvw.symm⟩, Ne.symm h1, by rw [c.symm w v]; exact h3, by rw [c.symm w v]; exact h2⟩)
      (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun ⟨u, w, v⟩ hp => ⟨(u, v, w), by
        simp only [Rset, orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨huw, huv, hwv⟩, h1, h2, h3⟩
        exact ⟨⟨huv, huw, hwv.symm⟩, Ne.symm h1, by rw [c.symm v w]; exact h3, by rw [c.symm v w]; exact h2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hsq3 : ∑ p ∈ Rset, rainE c p.2.1 p.2.2 = ∑ p ∈ Rset, rainE c p.1 p.2.1 := by
    refine Finset.sum_bij (fun p _ => (p.2.1, p.2.2, p.1))
      (fun ⟨u, v, w⟩ hp => by
        simp only [Rset, orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨huv, huw, hvw⟩, h1, h2, h3⟩
        exact ⟨⟨hvw, huv.symm, huw.symm⟩, by rw [c.symm v u]; exact Ne.symm h2, by rw [c.symm w u]; exact Ne.symm h3, by rw [c.symm v u, c.symm w u]; exact h1⟩)
      (fun ⟨_, _, _⟩ _ ⟨_, _, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      (fun ⟨v, w, u⟩ hp => ⟨(u, v, w), by
        simp only [Rset, orderedTriples, mem_filter, mem_univ, true_and] at hp ⊢
        rcases hp with ⟨⟨hvw, hvu, hwu⟩, h1, h2, h3⟩
        exact ⟨⟨hvu.symm, hwu.symm, hvw⟩, by rw [c.symm u v, c.symm u w]; exact h3, by rw [c.symm u v]; exact Ne.symm h1, by rw [c.symm u w]; exact Ne.symm h2⟩, rfl⟩)
      (fun _ _ => rfl)
  have hsum_3sq : 3 * ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2 ≤
      orderedRainbowTri c * ((2 * m + 3) * t - 1) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hsq2, hsq3, hsq1] at hsum_ub
    omega
  have hcs : (orderedRainbowTri c) ^ 2 ≤ (n * (n - 1)) * ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2 := by
    rw [← hsum_R_eq, ← hPairs_card]
    zify
    have hnonneg : (0 : ℤ) ≤ ∑ x ∈ Pairs, ∑ y ∈ Pairs,
        ((rainE c x.1 x.2 : ℤ) - (rainE c y.1 y.2 : ℤ)) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ x ∈ Pairs, ∑ y ∈ Pairs,
        ((rainE c x.1 x.2 : ℤ) - (rainE c y.1 y.2 : ℤ)) ^ 2 =
        2 * (Pairs.card : ℤ) * ∑ x ∈ Pairs, (rainE c x.1 x.2 : ℤ) ^ 2 -
        2 * (∑ x ∈ Pairs, (rainE c x.1 x.2 : ℤ)) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  have hA := theorem_A_triangle_identity c hn (by omega)
  have hR_pos : 0 < orderedRainbowTri c := by
    rw [hA]
    exact Nat.add_pos_left (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) _
  have hcomb : 3 * (orderedRainbowTri c) ^ 2 ≤
      (n * (n - 1)) * (orderedRainbowTri c * ((2 * m + 3) * t - 1)) := by
    calc 3 * (orderedRainbowTri c) ^ 2
        ≤ 3 * ((n * (n - 1)) * ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2) := Nat.mul_le_mul_left 3 hcs
      _ = (n * (n - 1)) * (3 * ∑ q ∈ Pairs, (rainE c q.1 q.2) ^ 2) := by ring
      _ ≤ (n * (n - 1)) * (orderedRainbowTri c * ((2 * m + 3) * t - 1)) :=
          Nat.mul_le_mul_left _ hsum_3sq
  have hcancel : 3 * orderedRainbowTri c ≤ (n * (n - 1)) * ((2 * m + 3) * t - 1) :=
    Nat.le_of_mul_le_mul_left (by linarith : orderedRainbowTri c * (3 * orderedRainbowTri c) ≤
      orderedRainbowTri c * ((n * (n - 1)) * ((2 * m + 3) * t - 1))) hR_pos
  have hnn_pos : 0 < n * (n - 1) := by
    rw [hn, show m * t + 1 - 1 = m * t by omega]
    exact Nat.mul_pos (by omega) (Nat.mul_pos (by omega) ht)
  have hlb : (n * (n - 1)) * (3 * (2 + (m - 3) * t)) ≤ 3 * orderedRainbowTri c := by
    have hnn : n * (n - 1) = (m * t + 1) * (m * t) := by
      rw [hn, show m * t + 1 - 1 = m * t by omega]
    rw [hA, hnn]
    have hmul_eq : t * (2 + (m - 3) * t) = 2 * t + (m - 3) * t ^ 2 := by ring
    calc (m * t + 1) * (m * t) * (3 * (2 + (m - 3) * t))
        = 3 * (m * (m * t + 1) * (t * (2 + (m - 3) * t))) := by ring
      _ = 3 * (m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2)) := by rw [hmul_eq]
      _ ≤ 3 * (m * (m * t + 1) * (2 * t + (m - 3) * t ^ 2) + 2 * orderedMonoTri c) := by omega
  have hfin : 3 * (2 + (m - 3) * t) ≤ (2 * m + 3) * t - 1 :=
    Nat.le_of_mul_le_mul_left (le_trans hlb hcancel) hnn_pos
  have hpos_rhs : 1 ≤ (2 * m + 3) * t := Nat.mul_pos (by omega) ht
  have h12 : 12 * t ≤ m * t := Nat.mul_le_mul_right t hm
  have hm3 : (m - 3) * t + 3 * t = m * t := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
  have h2mt : (2 * m + 3) * t = 2 * (m * t) + 3 * t := by ring
  omega

/-- Immediate corollary: `K_4` for all `m ≥ 13, t ≥ 1` (zero exceptions!). -/
theorem hasRainbow_K4_ge13 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 13 ≤ m) (ht : 1 ≤ t) :
    HasRainbow c graphK4 :=
  hasRainbow_K4_ge12 c hn (by omega) ht

/-! ### 2. Exact Union Bound Collision Identities -/

/-- Total ordered adjacent colliding pairs: `n * (n - 1) * (t - 1)`. -/
theorem sum_adj_coll_eq {n m t : ℕ} (c : BalancedColoring n m t) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
      (if c.color u v = c.color u w then 1 else 0) = n * (n - 1) * (t - 1) := by
  have hinner : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      ∑ w ∈ (Finset.univ.erase u).erase v, (if c.color u v = c.color u w then 1 else 0) = t - 1 := by
    intro u v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    rw [← Finset.card_filter]
    have heq : ((Finset.univ.erase u).erase v).filter (fun w => c.color u v = c.color u w) =
        (c.colorNeighbors u (c.color u v)).erase v := by
      ext w; simp only [mem_filter, mem_erase, mem_univ, and_true,
        BalancedColoring.mem_colorNeighbors]
      exact ⟨fun ⟨⟨hwv, hwu⟩, hc⟩ => ⟨hwv, hwu, hc.symm⟩, fun ⟨hwv, hwu, hc⟩ => ⟨⟨hwv, hwu⟩, hc.symm⟩⟩
    have hv_in : v ∈ c.colorNeighbors u (c.color u v) := by
      simp [BalancedColoring.mem_colorNeighbors, hvu]
    rw [heq, Finset.card_erase_of_mem hv_in, c.card_colorNeighbors]
  calc _ = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (t - 1) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl (hinner u)
    _ = n * (n - 1) * (t - 1) := by simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]

/-- Total ordered disjoint colliding 4-tuples: `n * (n - 1) * ((n - 4) * t + 2)` (for `n ≥ 4, t ≥ 1`). -/
theorem sum_disj_coll_eq {n m t : ℕ} (c : BalancedColoring n m t) (hn4 : 4 ≤ n) (ht1 : 1 ≤ t) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      ∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
        (if c.color u v = c.color x y then 1 else 0) =
      n * (n - 1) * ((n - 4) * t + 2) := by
  have hinner : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      ∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
        (if c.color u v = c.color x y then 1 else 0) = (n - 4) * t + 2 := by
    intro u v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    set col := c.color u v
    have hx_cnt : ∀ x ∈ (Finset.univ.erase u).erase v,
        ∑ y ∈ ((Finset.univ.erase u).erase v).erase x, (if col = c.color x y then 1 else 0) +
          (if c.color u x = col then 1 else 0) + (if c.color v x = col then 1 else 0) = t := by
      intro x hx
      simp only [mem_erase, mem_univ, and_true] at hx
      rcases hx with ⟨hxv, hxu⟩
      rw [← Finset.card_filter]
      have heq_f : ∀ y : Fin n,
          (if y ∈ c.colorNeighbors x col then 1 else 0) =
          (if y ≠ x ∧ y ≠ u ∧ y ≠ v ∧ col = c.color x y then 1 else 0) +
          (if y = u ∧ c.color u x = col then 1 else 0) +
          (if y = v ∧ c.color v x = col then 1 else 0) := by
        intro y
        simp only [BalancedColoring.mem_colorNeighbors, c.symm u x, c.symm v x]
        by_cases hyu : y = u
        · rw [hyu]; by_cases h1 : c.color x u = col <;> simp [hxu.symm, hvu.symm, h1, eq_comm]
        · by_cases hyv : y = v
          · rw [hyv]; by_cases h2 : c.color x v = col <;> simp [hxv.symm, hvu, h2, eq_comm]
          · by_cases hyx : y = x
            · rw [hyx]; simp [hxu, hxv]
            · by_cases h3 : col = c.color x y <;> simp [hyu, hyv, hyx, h3, eq_comm]
      calc (((Finset.univ.erase u).erase v).erase x |>.filter (fun y => col = c.color x y)).card +
            (if c.color u x = col then 1 else 0) + (if c.color v x = col then 1 else 0)
          = ∑ y : Fin n, ((if y ≠ x ∧ y ≠ u ∧ y ≠ v ∧ col = c.color x y then 1 else 0) +
                          (if y = u ∧ c.color u x = col then 1 else 0) +
                          (if y = v ∧ c.color v x = col then 1 else 0)) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.card_filter]
            have hA : (Finset.univ.filter (fun y : Fin n => y ≠ x ∧ y ≠ u ∧ y ≠ v ∧ col = c.color x y)) =
                (((Finset.univ.erase u).erase v).erase x).filter (fun y => col = c.color x y) := by
              ext y; simp only [mem_filter, mem_erase, mem_univ, true_and, and_true]; tauto
            have hB : ∑ y : Fin n, (if y = u ∧ c.color u x = col then 1 else 0) =
                if c.color u x = col then 1 else 0 := by by_cases h : c.color u x = col <;> simp [h]
            have hC : ∑ y : Fin n, (if y = v ∧ c.color v x = col then 1 else 0) =
                if c.color v x = col then 1 else 0 := by by_cases h : c.color v x = col <;> simp [h]
            rw [hA, hB, hC]
        _ = ∑ y : Fin n, (if y ∈ c.colorNeighbors x col then 1 else 0) :=
            Finset.sum_congr rfl fun y _ => (heq_f y).symm
        _ = (c.colorNeighbors x col).card := by rw [← Finset.card_filter]; simp
        _ = t := c.card_colorNeighbors x col
    have hsum_x : ∑ x ∈ (Finset.univ.erase u).erase v,
        (∑ y ∈ ((Finset.univ.erase u).erase v).erase x, (if col = c.color x y then 1 else 0) +
          (if c.color u x = col then 1 else 0) + (if c.color v x = col then 1 else 0)) =
        ∑ _x ∈ (Finset.univ.erase u).erase v, t := Finset.sum_congr rfl hx_cnt
    simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter] at hsum_x
    have hRcard : ((Finset.univ.erase u).erase v).card = n - 2 := by
      have hv_in : v ∈ Finset.univ.erase u := by simp [hvu]
      rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]; omega
    have hux : (((Finset.univ.erase u).erase v).filter (fun x => c.color u x = col)).card = t - 1 := by
      have heq : ((Finset.univ.erase u).erase v).filter (fun x => c.color u x = col) =
          (c.colorNeighbors u col).erase v := by
        ext x; simp only [mem_filter, mem_erase, mem_univ, and_true, BalancedColoring.mem_colorNeighbors]; tauto
      have hv_in : v ∈ c.colorNeighbors u col := by simp [BalancedColoring.mem_colorNeighbors, hvu, col]
      rw [heq, Finset.card_erase_of_mem hv_in, c.card_colorNeighbors]
    have hvx : (((Finset.univ.erase u).erase v).filter (fun x => c.color v x = col)).card = t - 1 := by
      have heq : ((Finset.univ.erase u).erase v).filter (fun x => c.color v x = col) =
          (c.colorNeighbors v col).erase u := by
        ext x; simp only [mem_filter, mem_erase, mem_univ, and_true, BalancedColoring.mem_colorNeighbors]; tauto
      have hu_in : u ∈ c.colorNeighbors v col := by
        simp [BalancedColoring.mem_colorNeighbors, hvu.symm, col, c.symm u v]
      rw [heq, Finset.card_erase_of_mem hu_in, c.card_colorNeighbors]
    rw [hRcard, hux, hvx] at hsum_x
    have hsplit : (n - 2) * t = (n - 4) * t + 2 * t := by
      rw [show n - 2 = (n - 4) + 2 by omega, add_mul]
    have ht2 : (t - 1) + (t - 1) + 2 = 2 * t := by omega
    simp_rw [Finset.card_filter] at hsum_x
    dsimp only [col] at hsum_x
    linarith
  calc _ = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, ((n - 4) * t + 2) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl (hinner u)
    _ = n * (n - 1) * ((n - 4) * t + 2) := by simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]

/-! ### 3. Theorem 1: All 2-Regular 2-Cores (`m ≥ 2e - 2, t ≥ e*(e - 2) + 1`) -/

private lemma stepB_arith_int {E M T r : ℤ}
    (he : 3 ≤ E) (hm : 0 ≤ M) (_hr1 : 1 ≤ r) (h3r : 3 * r ≤ E)
    (ht : E * (E - 2) + 1 ≤ T) :
    E * ((2 * E - 2 + M) * T + 1) * (2 * E - 2 + M) * (T - 1) <
    (2 * E - 1) * (((2 * E - 2 + M) * T + 1) - r + 1) * ((E + 1 + M) * T - (E - 2)) := by
  have hT_ge_E : E ≤ T := by nlinarith
  have hM0 : 4 ≤ 2 * E - 2 + M := by linarith
  have hnr : 3 * (((2 * E - 2 + M) * T + 1) - r + 1) ≥ 3 * (2 * E - 2 + M) * T - E := by linarith
  have hlin : (2 * E - 1) * ((E + 1 + M) * T - (E - 2)) ≥ E * (2 * E - 2 + M) * T + 2 * E * T := by
    have h1 : (2 * E - 1) * (E - 2) ≤ (E - 1) * T := by nlinarith
    have h2 : 0 ≤ (E - 1) * M * T := mul_nonneg (mul_nonneg (by linarith) hm) (by linarith)
    nlinarith
  have hA : 0 ≤ 3 * (2 * E - 2 + M) * T - E := by nlinarith
  have hB : 0 ≤ E * (2 * E - 2 + M) * T + 2 * E * T := by nlinarith
  have hprod : 3 * ((2 * E - 1) * (((2 * E - 2 + M) * T + 1) - r + 1) * ((E + 1 + M) * T - (E - 2))) ≥
      (3 * (2 * E - 2 + M) * T - E) * (E * (2 * E - 2 + M) * T + 2 * E * T) := by
    have hmul := mul_le_mul hnr hlin hB (by linarith)
    linarith
  have hdiff : (3 * (2 * E - 2 + M) * T - E) * (E * (2 * E - 2 + M) * T + 2 * E * T) -
      3 * E * ((2 * E - 2 + M) * T + 1) * (2 * E - 2 + M) * (T - 1) =
      E * T * ((2 * E - 2 + M) * (6 * T - E + 3 * (2 * E - 2 + M) - 3) - 2 * E) +
      3 * E * (2 * E - 2 + M) := by ring
  have hpos1 : (2 * E - 2 + M) * (6 * T - E + 3 * (2 * E - 2 + M) - 3) ≥ 2 * E := by
    have : 6 * T - E + 3 * (2 * E - 2 + M) - 3 ≥ 6 * E := by nlinarith
    nlinarith
  have hpos2 : 0 ≤ E * T * ((2 * E - 2 + M) * (6 * T - E + 3 * (2 * E - 2 + M) - 3) - 2 * E) := by
    exact mul_nonneg (by nlinarith) (by linarith)
  have h3pos : 0 < 3 * E * (2 * E - 2 + M) := by nlinarith
  linarith

private lemma stepC_arith_int {E M T S : ℤ}
    (he : 3 ≤ E) (hm : 2 * E - 2 ≤ M) (ht : E * (E - 2) + 1 ≤ T) (hs : E * S < (2 * E - 1) * T) :
    2 * (E - 2) * T + S + (E - 1) < M * T + 1 := by
  have hT : 0 < T := by nlinarith
  have h1 : E * (E - 1) < T + E := by nlinarith
  have h2 : (2 * E - 2) * T ≤ M * T := mul_le_mul_of_nonneg_right hm (le_of_lt hT)
  have h3 : E * (2 * (E - 2) * T + S + (E - 1)) < E * (M * T + 1) := by nlinarith
  exact lt_of_mul_lt_mul_left h3 (by linarith)

/-- Directed edge list of the path `a - b₁ - b₂ - ... - bᵣ`. -/
def pathEdges {n : ℕ} : Fin n → List (Fin n) → List (Fin n × Fin n)
  | _, [] => []
  | a, b :: rest => (a, b) :: pathEdges b rest

/-- Directed edge list of the cycle `v₀ - v₁ - ... - v_{k-1} - v₀`. -/
def cycleEdges {n : ℕ} : List (Fin n) → List (Fin n × Fin n)
  | [] => []
  | a :: rest => pathEdges a (rest ++ [a])

lemma pathEdges_length {n : ℕ} (a : Fin n) (xs : List (Fin n)) :
    (pathEdges a xs).length = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => simp [pathEdges, ih b]

lemma pathEdges_append {n : ℕ} (a : Fin n) (xs ys : List (Fin n)) :
    pathEdges a (xs ++ ys) = pathEdges a xs ++ pathEdges ((a :: xs).getLast (by simp)) ys := by
  induction xs generalizing a with
  | nil => simp [pathEdges]
  | cons b rest ih =>
    simp only [List.cons_append, pathEdges, ih b, List.getLast_cons (List.cons_ne_nil b rest)]

lemma cycleEdges_build {n : ℕ} (sj pen z : Fin n) (pts : List (Fin n)) :
    cycleEdges (sj :: (pts ++ [pen, z])) =
      pathEdges sj pts ++ [((sj :: pts).getLast (by simp), pen), (pen, z), (z, sj)] := by
  change pathEdges sj (pts ++ [pen, z] ++ [sj]) =
    pathEdges sj pts ++ [((sj :: pts).getLast (by simp), pen), (pen, z), (z, sj)]
  rw [List.append_assoc, pathEdges_append]
  simp [pathEdges]

private lemma embed_rainbow_path {n m t e : ℕ} (c : BalancedColoring n m t)
    (he3 : 3 ≤ e) (hm : 2 * e - 2 ≤ m) (ht : e * (e - 2) + 1 ≤ t) :
    ∀ (steps : ℕ) (cur : Fin n) (forbid : Finset (Fin n)) (usedC : Finset (Fin m)),
      cur ∈ forbid →
      forbid.card + steps ≤ e - 2 →
      usedC.card + steps ≤ e - 3 →
      ∃ (pts : List (Fin n)),
        pts.Nodup ∧ pts.length = steps ∧
        (∀ x ∈ pts, x ∉ forbid) ∧
        (∀ p ∈ pathEdges cur pts, p.1 ≠ p.2) ∧
        (∀ p ∈ pathEdges cur pts, c.color p.1 p.2 ∉ usedC) ∧
        ((pathEdges cur pts).map (fun p => c.color p.1 p.2)).Nodup := by
  intro steps
  induction steps with
  | zero =>
    intro cur _ _ _ _ _
    exact ⟨[], by simp, rfl, by simp, by simp [pathEdges], by simp [pathEdges], by simp [pathEdges]⟩
  | succ s ih =>
    intro cur forbid usedC _ hf hc
    have hcol_avail : ∃ col : Fin m, col ∉ usedC := by
      have hlt : usedC.card < m := by omega
      by_contra hall; push Not at hall
      have : usedC = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ, Fintype.card_fin] at hlt; omega
    rcases hcol_avail with ⟨col, hcol_not⟩
    have hnbr_pos : 0 < (c.colorNeighbors cur col \ forbid).card := by
      have h1 : (c.colorNeighbors cur col).card = t := c.card_colorNeighbors cur col
      have h2 := Finset.le_card_sdiff forbid (c.colorNeighbors cur col)
      have h4 : e - 2 ≤ e * (e - 2) := Nat.le_mul_of_pos_left (e - 2) (by omega)
      have : forbid.card < t := by omega
      omega
    rcases Finset.card_pos.mp hnbr_pos with ⟨nxt, hnxt⟩
    have hnxt_in := (Finset.mem_sdiff.mp hnxt).1
    have hnxt_nf := (Finset.mem_sdiff.mp hnxt).2
    have hnxt_ne : nxt ≠ cur := (BalancedColoring.mem_colorNeighbors.mp hnxt_in).1
    have hnxt_col : c.color cur nxt = col := (BalancedColoring.mem_colorNeighbors.mp hnxt_in).2
    rcases ih nxt (insert nxt forbid) (insert col usedC) (by simp)
      (by rw [Finset.card_insert_of_notMem hnxt_nf]; omega)
      (by rw [Finset.card_insert_of_notMem hcol_not]; omega) with
      ⟨pts, hnd, hpl, hpts, hes, hec, hec_nd⟩
    refine ⟨nxt :: pts,
      List.nodup_cons.mpr ⟨fun hmem => hpts nxt hmem (by simp), hnd⟩,
      by simp [hpl], ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hnxt_nf
      · exact fun h => hpts x hx' (by simp [h])
    · intro p hp
      simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact hnxt_ne.symm
      · exact hes p hp'
    · intro p hp
      simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · rwa [hnxt_col]
      · exact fun hm' => hec p hp' (by simp [hm'])
    · simp only [pathEdges, List.map_cons, List.nodup_cons]
      refine ⟨?_, hec_nd⟩
      intro hm'
      rcases List.mem_map.mp hm' with ⟨p, hp', hpc⟩
      exact hec p hp' (by rw [← hnxt_col, hpc]; simp)

private lemma two_reg_setup {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ks : List ℕ)
    (hne : ks ≠ []) (hlen : ∀ l ∈ ks, 3 ≤ l)
    (hm : 2 * ks.sum - 2 ≤ m) (ht : ks.sum * (ks.sum - 2) + 1 ≤ t) :
    ∃ (τ : ℕ) (S : Finset (Fin n)),
      S.card = ks.length ∧
      (∀ s ∈ S, (badNbrs c τ s).card + (ks.sum - 2) < (m - (ks.sum - 3)) * t) ∧
      (∀ s p : Fin n, p ≠ s → p ∉ badNbrs c τ s → 2 * (ks.sum - 2) * t + same c s p + (ks.sum - 1) < n) := by
  classical
  set e := ks.sum with he_def
  set r := ks.length with hr_def
  have he3 : 3 ≤ e := by
    match ks with
    | [] => exact (hne rfl).elim
    | k :: _ =>
      have hk := hlen k (by simp)
      simp only [List.sum_cons, he_def] at *; omega
  have hr_pos : 1 ≤ r := List.length_pos_iff.mpr hne
  have h3r_le_e : 3 * r ≤ e := by
    have : ∀ ls : List ℕ, (∀ l ∈ ls, 3 ≤ l) → 3 * ls.length ≤ ls.sum := by
      intro ls hls; induction ls with
      | nil => simp
      | cons a rest ih =>
        have ha := hls a (by simp)
        have hr := ih (fun x hx => hls x (by simp [hx]))
        simp only [List.length_cons, List.sum_cons]; omega
    exact this ks hlen
  have hr_le_n : r ≤ n := by
    have hm_ge : 4 ≤ m := by omega
    have ht1 : 1 ≤ t := by nlinarith
    have : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
    omega
  have ht_pos : 1 ≤ t := by nlinarith
  set τ := ((2 * e - 1) * t + e - 1) / e with hτ_def
  have hτ_lb : (2 * e - 1) * t ≤ e * τ := by
    have hdm := Nat.div_add_mod ((2 * e - 1) * t + e - 1) e
    have hmod := Nat.mod_lt ((2 * e - 1) * t + e - 1) (by omega : 0 < e)
    have hadd : (2 * e - 1) * t + e - 1 + 1 = (2 * e - 1) * t + e := by
      have : 1 ≤ (2 * e - 1) * t := Nat.mul_pos (by omega) ht_pos; omega
    rw [← hτ_def] at hdm
    linarith
  have hτ_ub : e * (τ - 1) < (2 * e - 1) * t := by
    have hdm := Nat.div_add_mod ((2 * e - 1) * t + e - 1) e
    rw [← hτ_def] at hdm
    have hτ_pos : 1 ≤ τ := by
      have h1 : 1 ≤ (2 * e - 1) * t := Nat.mul_pos (by omega) ht_pos
      exact Nat.div_pos (by omega) (by omega)
    have heτ : e * (τ - 1) + e = e * τ := by
      rw [← mul_add_one, Nat.sub_add_cancel hτ_pos]
    have hle : (2 * e - 1) * t + e - 1 < (2 * e - 1) * t + e := by
      have : 1 ≤ (2 * e - 1) * t := Nat.mul_pos (by omega) ht_pos; omega
    have hle2 : e * τ ≤ (2 * e - 1) * t + e - 1 := by omega
    linarith [heτ, hle, hle2]
  rcases exists_low_deg_set (fun u => (badNbrs c τ u).card) hr_le_n with ⟨S, hScard, hSdeg⟩
  have hStepB : ∀ s ∈ S, (badNbrs c τ s).card + (e - 2) < (m - (e - 3)) * t := by
    intro s hs
    have hmark := sum_card_badNbrs_mul_le c τ
    have hdeg := hSdeg s hs
    have h1 : (2 * e - 1) * t * (n - r + 1) * (badNbrs c τ s).card ≤ e * n * m * t * (t - 1) := by
      calc (2 * e - 1) * t * (n - r + 1) * (badNbrs c τ s).card
          ≤ e * τ * ((n - r + 1) * (badNbrs c τ s).card) := by
            simpa [mul_assoc] using Nat.mul_le_mul_right ((n - r + 1) * (badNbrs c τ s).card) hτ_lb
        _ ≤ e * (τ * ∑ u : Fin n, (badNbrs c τ u).card) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left e (Nat.mul_le_mul_left τ hdeg)
        _ ≤ e * (n * (n - 1) * (t - 1)) := Nat.mul_le_mul_left e hmark
        _ = e * n * m * t * (t - 1) := by rw [hn, show m * t + 1 - 1 = m * t by omega]; ring
    have h2 : (2 * e - 1) * (n - r + 1) * (badNbrs c τ s).card ≤ e * n * m * (t - 1) :=
      Nat.le_of_mul_le_mul_left (by linarith : t * ((2 * e - 1) * (n - r + 1) * (badNbrs c τ s).card) ≤
        t * (e * n * m * (t - 1))) ht_pos
    have h3 : e * n * m * (t - 1) < (2 * e - 1) * (n - r + 1) * ((m - (e - 3)) * t - (e - 2)) := by
      set m0 := m - (2 * e - 2)
      have hm_eq : m = 2 * e - 2 + m0 := by omega
      have hm_sub : m - (e - 3) = e + 1 + m0 := by omega
      rw [hm_sub]
      have hcast_Z : ((e : ℤ) * n * m * ((t : ℤ) - 1)) <
          ((2 * (e : ℤ) - 1) * ((n : ℤ) - r + 1) * (((e : ℤ) + 1 + m0) * t - (e - 2))) := by
        have heZ : (3 : ℤ) ≤ e := by exact_mod_cast he3
        have hr1Z : (1 : ℤ) ≤ r := by exact_mod_cast hr_pos
        have h3rZ : 3 * (r : ℤ) ≤ e := by exact_mod_cast h3r_le_e
        have hm0Z : (0 : ℤ) ≤ m0 := by positivity
        have hmZ : (m : ℤ) = 2 * (e : ℤ) - 2 + m0 := by
          have := congrArg (Nat.cast : ℕ → ℤ) hm_eq
          push_cast [(show 2 ≤ 2 * e by omega)] at this; exact this
        have hnZ : (n : ℤ) = (2 * (e : ℤ) - 2 + m0) * t + 1 := by
          have : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
          rw [this, hmZ]
        have htZ : (e : ℤ) * (e - 2) + 1 ≤ t := by
          have : ((e * (e - 2) + 1 : ℕ) : ℤ) ≤ t := by exact_mod_cast ht
          push_cast [(show 2 ≤ e by omega)] at this; exact this
        rw [hnZ, hmZ]
        exact stepB_arith_int heZ hm0Z hr1Z h3rZ htZ
      have hsub1 : e - 2 ≤ (e + 1 + m0) * t := by nlinarith
      have hsub2 : r ≤ n := hr_le_n
      have hsub3 : 1 ≤ t := ht_pos
      have hsub4 : 1 ≤ 2 * e := by omega
      have hsub5 : 2 ≤ e := by omega
      exact_mod_cast (by
        have h := hcast_Z
        push_cast [hsub1, hsub2, hsub3, hsub4, hsub5] at *
        linarith : ((e * n * m * (t - 1) : ℕ) : ℤ) <
          (((2 * e - 1) * (n - r + 1) * ((e + 1 + m0) * t - (e - 2)) : ℕ) : ℤ))
    have hlt_mul : (2 * e - 1) * (n - r + 1) * (badNbrs c τ s).card <
        (2 * e - 1) * (n - r + 1) * ((m - (e - 3)) * t - (e - 2)) := lt_of_le_of_lt h2 h3
    have hlt := Nat.lt_of_mul_lt_mul_left hlt_mul
    omega
  have hStepC : ∀ s p : Fin n, p ≠ s → p ∉ badNbrs c τ s →
      2 * (e - 2) * t + same c s p + (e - 1) < n := by
    intro s p hps hp_not
    have hlt_τ : same c s p < τ := by
      by_contra hge; push Not at hge
      exact hp_not (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hps, Finset.mem_univ p⟩, hge⟩)
    have hmul : e * same c s p < (2 * e - 1) * t :=
      lt_of_le_of_lt (Nat.mul_le_mul_left e (by omega)) hτ_ub
    have hZ : (2 * ((e : ℤ) - 2) * t + same c s p + (e - 1)) < n := by
      have he3Z : (3 : ℤ) ≤ e := by exact_mod_cast he3
      have htZ : (e : ℤ) * ((e : ℤ) - 2) + 1 ≤ t := by
        have : ((e * (e - 2) + 1 : ℕ) : ℤ) ≤ t := by exact_mod_cast ht
        push_cast [(show 2 ≤ e by omega)] at this; exact this
      have hmZ : 2 * (e : ℤ) - 2 ≤ m := by
        have : ((2 * e - 2 : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
        push_cast [(show 2 ≤ 2 * e by omega)] at this; exact this
      have hnZ : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
      have hmulZ : (e : ℤ) * same c s p < (2 * (e : ℤ) - 1) * t := by
        have : ((e * same c s p : ℕ) : ℤ) < (((2 * e - 1) * t : ℕ) : ℤ) := by exact_mod_cast hmul
        push_cast [(show 1 ≤ 2 * e by omega)] at this; exact this
      rw [hnZ]
      exact stepC_arith_int he3Z hmZ htZ hmulZ
    exact_mod_cast (by
      push_cast [(show 2 ≤ e by omega), (show 1 ≤ e by omega)] at *
      linarith : ((2 * (e - 2) * t + same c s p + (e - 1) : ℕ) : ℤ) < n)
  exact ⟨τ, S, hScard, hStepB, hStepC⟩

/-- **Theorem 1 (All 2-Regular 2-Cores, `m ≥ 2e - 2, t ≥ e*(e - 2) + 1`)**:
For any nonempty list of cycle lengths `ks` with every `k_j ≥ 3` and `e = ks.sum`,
every balanced `m`-coloring of `K_{mt+1}` with `m ≥ 2 * e - 2` and `t ≥ e * (e - 2) + 1`
contains a rainbow disjoint union of cycles of lengths `ks`. -/
theorem hasRainbow_2regular_ge_2e_sub_2 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ks : List ℕ)
    (hne : ks ≠ []) (hlen : ∀ l ∈ ks, 3 ≤ l)
    (hm : 2 * ks.sum - 2 ≤ m) (ht : ks.sum * (ks.sum - 2) + 1 ≤ t) :
    ∃ cycs : List (List (Fin n)),
      cycs.map List.length = ks ∧
      cycs.flatten.Nodup ∧
      ((cycs.flatMap cycleEdges).map (fun p => c.color p.1 p.2)).Nodup := by
  classical
  set e := ks.sum with he_def
  have he3 : 3 ≤ e := by
    match ks with
    | [] => exact (hne rfl).elim
    | k :: _ =>
      have hk := hlen k (by simp)
      simp only [List.sum_cons, he_def] at *; omega
  rcases two_reg_setup c hn ks hne hlen hm ht with ⟨τ, S, hScard, hStepB, hStepC⟩
  have hstep_path := embed_rainbow_path c he3 hm ht
  have hbuild : ∀ (rem : List ℕ) (res : Finset (Fin n)) (placed : Finset (Fin n)) (usedC : Finset (Fin m)),
      (∀ l ∈ rem, 3 ≤ l) →
      res ⊆ S →
      res.card = rem.length →
      Disjoint res placed →
      placed.card + rem.sum = e →
      usedC.card + rem.sum = e →
      ∃ cycs : List (List (Fin n)),
        cycs.map List.length = rem ∧
        cycs.flatten.Nodup ∧
        (∀ x ∈ cycs.flatten, x ∉ placed) ∧
        (∀ p ∈ cycs.flatMap cycleEdges, c.color p.1 p.2 ∉ usedC) ∧
        ((cycs.flatMap cycleEdges).map (fun p => c.color p.1 p.2)).Nodup := by
    intro rem
    induction rem with
    | nil =>
      intro _ _ _ _ _ _ _ _ _
      exact ⟨[], rfl, by simp, by simp, by simp, by simp⟩
    | cons kj rest ih =>
      intro res placed usedC hrem hres_sub hres_card hdisj hp_sum hc_sum
      have hkj3 : 3 ≤ kj := hrem kj (by simp)
      have hrest3 : ∀ l ∈ rest, 3 ≤ l := fun l hl => hrem l (by simp [hl])
      have hsum_eq : (kj :: rest).sum = kj + rest.sum := List.sum_cons
      rcases Finset.card_pos.mp (by rw [hres_card]; simp : 0 < res.card) with ⟨sj, hsj⟩
      set res' := res.erase sj
      set forb0 := placed ∪ res
      have hforb0_card : forb0.card = placed.card + res.card := Finset.card_union_of_disjoint hdisj.symm
      have hsj_in_forb0 : sj ∈ forb0 := Finset.mem_union_right _ hsj
      have hlen_le : rest.length ≤ rest.sum := by
        have : ∀ ls : List ℕ, (∀ l ∈ ls, 3 ≤ l) → ls.length ≤ ls.sum := by
          intro ls hls; induction ls with
          | nil => simp
          | cons a b ihb =>
            have := hls a (by simp)
            have := ihb (fun x hx => hls x (by simp [hx]))
            simp only [List.length_cons, List.sum_cons]; omega
        exact this rest hrest3
      have hforb0_le : forb0.card + (kj - 3) ≤ e - 2 := by
        rw [hforb0_card, hres_card]; simp only [List.length_cons] at *; omega
      have hc0_le : usedC.card + (kj - 3) ≤ e - 3 := by omega
      rcases hstep_path (kj - 3) sj forb0 usedC hsj_in_forb0 hforb0_le hc0_le with
        ⟨ptsA, hndA, hlenA, hptsA, _, hecA, hndcA⟩
      set esA := pathEdges sj ptsA
      set last := (sj :: ptsA).getLast (by simp)
      have helA : esA.length = kj - 3 := by rw [pathEdges_length, hlenA]
      set forb1 := forb0 ∪ ptsA.toFinset
      set usedC1 := usedC ∪ (esA.map (fun p => c.color p.1 p.2)).toFinset
      have hforb1_card : forb1.card ≤ e - 2 := by
        calc forb1.card ≤ forb0.card + ptsA.toFinset.card := Finset.card_union_le _ _
          _ = forb0.card + (kj - 3) := by rw [List.toFinset_card_of_nodup hndA, hlenA]
          _ ≤ e - 2 := hforb0_le
      have husedC1_card : usedC1.card ≤ e - 3 := by
        calc usedC1.card ≤ usedC.card + (esA.map (fun p => c.color p.1 p.2)).toFinset.card := Finset.card_union_le _ _
          _ ≤ usedC.card + (esA.map (fun p => c.color p.1 p.2)).length := Nat.add_le_add_left (List.toFinset_card_le _) _
          _ = usedC.card + (kj - 3) := by rw [List.length_map, helA]
          _ ≤ e - 3 := hc0_le
      have hB_avail : ∃ (colB : Fin m) (pen : Fin n),
          colB ∉ usedC1 ∧ pen ≠ last ∧ c.color last pen = colB ∧
          pen ∉ forb1 ∧ pen ∉ badNbrs c τ sj := by
        set AvailC := Finset.univ \ usedC1
        have hAC_card : m - (e - 3) ≤ AvailC.card := by
          have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedC1)
          rw [Finset.card_univ, Fintype.card_fin] at h
          change AvailC.card + usedC1.card = m at h
          omega
        set UnionNbr := AvailC.biUnion (fun col => c.colorNeighbors last col)
        have hUN_card : UnionNbr.card = AvailC.card * t := by
          rw [Finset.card_biUnion]
          · simp [c.card_colorNeighbors]
          · intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
            exact hne ((BalancedColoring.mem_colorNeighbors.mp hx1).2.symm.trans
              (BalancedColoring.mem_colorNeighbors.mp hx2).2)
        have hrem_pos : 0 < (UnionNbr \ (forb1 ∪ badNbrs c τ sj)).card := by
          have hsb := hStepB sj (hres_sub hsj)
          rw [← he_def] at hsb
          have hfb := le_trans (Finset.card_union_le forb1 (badNbrs c τ sj)) (Nat.add_le_add_right hforb1_card _)
          have hmul : (m - (e - 3)) * t ≤ UnionNbr.card := by rw [hUN_card]; exact Nat.mul_le_mul_right t hAC_card
          have hsd := Finset.le_card_sdiff (forb1 ∪ badNbrs c τ sj) UnionNbr
          omega
        rcases Finset.card_pos.mp hrem_pos with ⟨pen, hpen⟩
        rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hpen).1 with ⟨colB, hcolB, hpn⟩
        have hpen_not := (Finset.mem_sdiff.mp hpen).2
        exact ⟨colB, pen, (Finset.mem_sdiff.mp hcolB).2,
          (BalancedColoring.mem_colorNeighbors.mp hpn).1,
          (BalancedColoring.mem_colorNeighbors.mp hpn).2,
          fun h => hpen_not (Finset.mem_union_left _ h),
          fun h => hpen_not (Finset.mem_union_right _ h)⟩
      rcases hB_avail with ⟨colB, pen, hcolB_not, _, hcolB_eq, hpen_nf1, hpen_nb⟩
      have hpen_ne_sj : pen ≠ sj := fun h => hpen_nf1 (Finset.mem_union_left _ (h ▸ hsj_in_forb0))
      set forb2 := insert pen forb1
      set usedC2 := insert colB usedC1
      have hforb2_card : forb2.card ≤ e - 1 := by
        calc forb2.card ≤ forb1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (e - 2) + 1 := Nat.add_le_add_right hforb1_card 1
          _ = e - 1 := by omega
      have husedC2_card : usedC2.card ≤ e - 2 := by
        calc usedC2.card ≤ usedC1.card + 1 := Finset.card_insert_le _ _
          _ ≤ (e - 3) + 1 := Nat.add_le_add_right husedC1_card 1
          _ = e - 2 := by omega
      set BadS := usedC2.biUnion (fun col => c.colorNeighbors sj col)
      set BadP := usedC2.biUnion (fun col => c.colorNeighbors pen col)
      set BadSame := Finset.univ.filter (fun z => z ≠ sj ∧ z ≠ pen ∧ c.color sj z = c.color pen z)
      have hBadS_card : BadS.card ≤ (e - 2) * t :=
        le_trans Finset.card_biUnion_le (by simp [c.card_colorNeighbors]; exact Nat.mul_le_mul_right t husedC2_card)
      have hBadP_card : BadP.card ≤ (e - 2) * t :=
        le_trans Finset.card_biUnion_le (by simp [c.card_colorNeighbors]; exact Nat.mul_le_mul_right t husedC2_card)
      have hC_pos : 0 < (Finset.univ \ (forb2 ∪ BadS ∪ BadP ∪ BadSame)).card := by
        have hsc := hStepC sj pen hpen_ne_sj hpen_nb
        rw [← he_def] at hsc
        have h1 := Finset.card_union_le (forb2 ∪ BadS ∪ BadP) BadSame
        have h2 := Finset.card_union_le (forb2 ∪ BadS) BadP
        have h3 := Finset.card_union_le forb2 BadS
        have hsd := Finset.le_card_sdiff (forb2 ∪ BadS ∪ BadP ∪ BadSame) (Finset.univ : Finset (Fin n))
        rw [Finset.card_univ, Fintype.card_fin] at hsd
        have : BadSame.card = same c sj pen := rfl
        have h2t : 2 * (e - 2) * t = (e - 2) * t + (e - 2) * t := by ring
        omega
      rcases Finset.card_pos.mp hC_pos with ⟨z, hz⟩
      have hz_not := (Finset.mem_sdiff.mp hz).2
      have hz_nf2 : z ∉ forb2 := fun h => hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h)))
      have hz_ne_sj : z ≠ sj := fun h => hz_nf2 (h ▸ Finset.mem_insert_of_mem (Finset.mem_union_left _ hsj_in_forb0))
      have hz_ne_pen : z ≠ pen := fun h => hz_nf2 (h ▸ Finset.mem_insert_self pen forb1)
      have hc1_not : c.color sj z ∉ usedC2 := fun hc =>
        hz_not (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c.color sj z, hc, BalancedColoring.mem_colorNeighbors.mpr ⟨hz_ne_sj, rfl⟩⟩))))
      have hc2_not : c.color pen z ∉ usedC2 := fun hc =>
        hz_not (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨c.color pen z, hc, BalancedColoring.mem_colorNeighbors.mpr ⟨hz_ne_pen, rfl⟩⟩)))
      have hc1_ne_c2 : c.color sj z ≠ c.color pen z := fun heq =>
        hz_not (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz_ne_sj, hz_ne_pen, heq⟩))
      set cycV := sj :: (ptsA ++ [pen, z])
      set cycE := cycleEdges cycV
      have hcycE_eq : cycE = esA ++ [(last, pen), (pen, z), (z, sj)] :=
        cycleEdges_build sj pen z ptsA
      set placed' := placed ∪ cycV.toFinset
      set usedC' := usedC ∪ (cycE.map (fun p => c.color p.1 p.2)).toFinset
      have hcycV_nd : cycV.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hndA, ?_, ?_⟩⟩
        · intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hptsA sj h1 hsj_in_forb0
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl
            · exact hpen_ne_sj rfl
            · exact hz_ne_sj rfl
        · simp [hz_ne_pen.symm]
        · intro x hx y hy hxy; subst hxy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl
          · exact hpen_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
          · exact hz_nf2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hx)))
      have hcycE_nd : (cycE.map (fun p => c.color p.1 p.2)).Nodup := by
        rw [hcycE_eq, List.map_append, List.nodup_append]
        refine ⟨hndcA, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, hcolB_eq, c.symm z sj, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true]
          refine ⟨?_, by simp [hc1_ne_c2.symm]⟩
          push Not
          exact ⟨fun h => hc2_not (h ▸ Finset.mem_insert_self colB usedC1),
                 fun h => hc1_not (h ▸ Finset.mem_insert_self colB usedC1)⟩
        · intro col1 hc1 col2 hc2 heq; subst heq
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with he1 | he2 | he3
          · rw [hcolB_eq] at he1; exact hcolB_not (Finset.mem_union_right _ (List.mem_toFinset.mpr (he1 ▸ hc1)))
          · exact hc2_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr (he2 ▸ hc1))))
          · rw [c.symm z sj] at he3
            exact hc1_not (Finset.mem_insert_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr (he3 ▸ hc1))))
      have hcycV_len : cycV.length = kj := by
        change (sj :: (ptsA ++ [pen, z])).length = kj
        simp only [List.length_cons, List.length_append, List.length_nil, hlenA]; omega
      have hcycE_len : cycE.length = kj := by
        rw [hcycE_eq, List.length_append, helA]; simp only [List.length_cons, List.length_nil]; omega
      have hcycV_disj : ∀ x ∈ cycV, x ∉ placed := by
        intro x hx hp
        simp only [cycV, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | hx' | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj hsj hp
        · exact hptsA x hx' (Finset.mem_union_left _ hp)
        · exact hpen_nf1 (Finset.mem_union_left _ (Finset.mem_union_left _ hp))
        · exact hz_nf2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hp)))
      have hcycE_disj : ∀ p ∈ cycE, c.color p.1 p.2 ∉ usedC := by
        intro p hp hu
        rw [hcycE_eq, List.mem_append] at hp
        rcases hp with hp' | hp'
        · exact hecA p hp' hu
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp'
          rcases hp' with rfl | rfl | rfl
          · exact hcolB_not (Finset.mem_union_left _ (hcolB_eq ▸ hu))
          · exact hc2_not (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
          · rw [c.symm z sj] at hu
            exact hc1_not (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu))
      have hres'_disj : Disjoint res' placed' := by
        rw [Finset.disjoint_left]; intro x hx hp
        have hxs : x ≠ sj := (Finset.mem_erase.mp hx).1
        have hxr : x ∈ res := (Finset.mem_erase.mp hx).2
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact Finset.disjoint_left.mp hdisj hxr hp1
        · have hxmem := List.mem_toFinset.mp hp2
          simp only [cycV, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hxmem
          rcases hxmem with rfl | hx' | rfl | rfl
          · exact hxs rfl
          · exact hptsA x hx' (Finset.mem_union_right _ hxr)
          · exact hpen_nf1 (Finset.mem_union_left _ (Finset.mem_union_right _ hxr))
          · exact hz_nf2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _ hxr)))
      have hp'_sum : placed'.card + rest.sum = e := by
        have hdp : Disjoint placed cycV.toFinset := by
          rw [Finset.disjoint_left]; intro x hx1 hx2; exact hcycV_disj x (List.mem_toFinset.mp hx2) hx1
        rw [Finset.card_union_of_disjoint hdp, List.toFinset_card_of_nodup hcycV_nd, hcycV_len]; omega
      have hc'_sum : usedC'.card + rest.sum = e := by
        have hdc : Disjoint usedC (cycE.map (fun p => c.color p.1 p.2)).toFinset := by
          rw [Finset.disjoint_left]; intro col hc1 hc2
          rcases List.mem_map.mp (List.mem_toFinset.mp hc2) with ⟨p, hp, rfl⟩
          exact hcycE_disj p hp hc1
        rw [Finset.card_union_of_disjoint hdc, List.toFinset_card_of_nodup hcycE_nd, List.length_map, hcycE_len]; omega
      rcases ih res' placed' usedC' hrest3
        (subset_trans (Finset.erase_subset _ _) hres_sub)
        (by rw [Finset.card_erase_of_mem hsj, hres_card]; simp)
        hres'_disj hp'_sum hc'_sum with
        ⟨cycsR, hlenR, hndVR, hVR_np, hER_nc, hndCR⟩
      refine ⟨cycV :: cycsR, by simp [hcycV_len, hlenR], ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons]
        exact List.nodup_append.mpr ⟨hcycV_nd, hndVR, fun x hx1 y hx2 hxy => by
          subst hxy; exact hVR_np x hx2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx1))⟩
      · intro x hx; simp only [List.flatten_cons, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hcycV_disj x h1
        · exact fun hp => hVR_np x h2 (Finset.mem_union_left _ hp)
      · intro p hp; simp only [List.flatMap_cons, List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hcycE_disj p h1
        · exact fun hu => hER_nc p h2 (Finset.mem_union_left _ hu)
      · simp only [List.flatMap_cons, List.map_append]
        exact List.nodup_append.mpr ⟨hcycE_nd, hndCR, fun _ h1 _ h2 heq => by
          subst heq; rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
          exact hER_nc p hp (Finset.mem_union_right _ (List.mem_toFinset.mpr h1))⟩
  exact (hbuild ks S ∅ ∅ hlen (Subset.refl S) hScard (by simp) (by simp [he_def]) (by simp [he_def])).imp
    fun cycs ⟨h1, h2, _, _, h5⟩ => ⟨h1, h2, h5⟩

/-! ### 4. Theorem 2: Bounded-Degeneracy Linear Slack Color Theorem (`η = 1/2`) -/

/-- **Theorem 2 (Bounded-Degeneracy Linear Slack Color Theorem, `η = 1/2`)**:
Let `C` be a graph on `Fin k` with `e = C.edgeFinset.card`, backward degree `≤ d`,
and co-parent backward degree `≤ Γ₂` (`Γ₂ ≥ 1`).
If `m > 2 * d * (e - 1) + 32 * (d * (d - 1) / 2) * Γ₂` and `t ≥ max 1 (2 * k)`,
then every balanced `m`-coloring of `K_{mt+1}` contains a rainbow copy of `C`. -/
theorem hasRainbow_degenerate_linear {n m t k d Γ2 : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (hdeg : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => j < i ∧ C.Adj i j)).card ≤ d)
    (hcop : ∀ i : Fin k, (Finset.univ.filter (fun w : Fin k => w < i ∧
      ∃ j : Fin k, i < j ∧ C.Adj j i ∧ C.Adj j w)).card ≤ Γ2)
    (hΓ : 1 ≤ Γ2)
    (hm : 2 * d * (C.edgeFinset.card - 1) + 32 * (d * (d - 1) / 2) * Γ2 < m)
    (ht : max 1 (2 * k) ≤ t) :
    HasRainbow c C := by
  classical
  set e := C.edgeFinset.card
  set τ := 16 * Γ2 * t
  set U := Finset.univ.filter (fun u : Fin n => 4 * Γ2 * (badNbrs c τ u).card ≤ m * (t - 1))
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have h2k : 2 * k ≤ t := le_trans (le_max_right _ _) ht
  have hU_card : 4 * (Finset.univ \ U).card ≤ n := by
    by_cases ht_eq : t = 1
    · subst ht_eq
      have hbad0 : ∀ u : Fin n, (badNbrs c τ u).card = 0 := by
        intro u
        have hsum := sum_same_eq c
        simp only [Nat.sub_self, mul_zero] at hsum
        have hu0 : ∀ v ∈ Finset.univ.erase u, same c u v = 0 := fun v hv =>
          Finset.sum_eq_zero_iff.mp (Finset.sum_eq_zero_iff.mp hsum u (Finset.mem_univ u)) v hv
        unfold badNbrs
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v hv; rw [hu0 v hv]; dsimp [τ]; omega
      have hU_eq : U = Finset.univ := by
        ext u; simp only [U, mem_filter, mem_univ, true_and, iff_true]; rw [hbad0 u]; simp
      simp [hU_eq]
    · have ht2 : 2 ≤ t := by omega
      have hm_pos : 0 < m := by omega
      have hmark := sum_card_badNbrs_mul_le c τ
      have hbad_sum : m * (t - 1) * (Finset.univ \ U).card ≤
          4 * Γ2 * ∑ u : Fin n, (badNbrs c τ u).card := by
        calc m * (t - 1) * (Finset.univ \ U).card
            = ∑ _u ∈ Finset.univ \ U, (m * (t - 1)) := by simp [mul_comm]
          _ ≤ ∑ u ∈ Finset.univ \ U, (4 * Γ2 * (badNbrs c τ u).card) :=
              Finset.sum_le_sum fun u hu => by
                have hnot : ¬(4 * Γ2 * (badNbrs c τ u).card ≤ m * (t - 1)) := by
                  simpa [U] using (Finset.mem_sdiff.mp hu).2
                omega
          _ ≤ ∑ u : Fin n, (4 * Γ2 * (badNbrs c τ u).card) :=
              Finset.sum_le_sum_of_subset (Finset.subset_univ _)
          _ = 4 * Γ2 * ∑ u : Fin n, (badNbrs c τ u).card := by rw [← Finset.mul_sum]
      have hmul : (m * t * (t - 1)) * (4 * (Finset.univ \ U).card) ≤ (m * t * (t - 1)) * n := by
        calc (m * t * (t - 1)) * (4 * (Finset.univ \ U).card)
            = 4 * t * (m * (t - 1) * (Finset.univ \ U).card) := by ring
          _ ≤ 4 * t * (4 * Γ2 * ∑ u : Fin n, (badNbrs c τ u).card) := Nat.mul_le_mul_left _ hbad_sum
          _ = τ * ∑ u : Fin n, (badNbrs c τ u).card := by dsimp [τ]; ring
          _ ≤ n * (n - 1) * (t - 1) := hmark
          _ = (m * t * (t - 1)) * n := by rw [hn, show m * t + 1 - 1 = m * t by omega]; ring
      exact Nat.le_of_mul_le_mul_left hmul (by
        have ht_sub : 0 < t - 1 := by omega
        exact Nat.mul_pos (Nat.mul_pos hm_pos (by omega)) ht_sub)
  have hbuild : ∀ i : ℕ, i ≤ k →
      ∃ f : Fin k → Fin n,
        (∀ a b : Fin k, a.val < i → b.val < i → f a = f b → a = b) ∧
        (∀ a : Fin k, a.val < i → f a ∈ U) ∧
        (∀ u₁ v₁ u₂ v₂ : Fin k, u₁.val < i → v₁.val < i → u₂.val < i → v₂.val < i →
          C.Adj u₁ v₁ → C.Adj u₂ v₂ →
          c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
        (∀ l a b : Fin k, a.val < i → b.val < i → i ≤ l.val →
          C.Adj l a → C.Adj l b → a ≠ b → f b ∉ badNbrs c τ (f a)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨fun _ => ⟨0, by rw [hn]; positivity⟩, by simp, by simp, by simp, by simp⟩
    | succ i ih =>
      intro hik
      rcases ih (by omega) with ⟨f, hinj, hinU, hrain, hgood⟩
      let cur : Fin k := ⟨i, hik⟩
      set Prev : Finset (Fin k) := Finset.univ.filter (fun j => j.val < i)
      set Pcur : Finset (Fin k) := Finset.univ.filter (fun j => j < cur ∧ C.Adj cur j)
      set CoP : Finset (Fin k) := Finset.univ.filter (fun w => w < cur ∧ ∃ j : Fin k, cur < j ∧ C.Adj j cur ∧ C.Adj j w)
      set UsedV : Finset (Fin n) := Prev.image f
      set UsedE : Finset (Sym2 (Fin k)) := C.edgeFinset.filter (fun ed => ∀ v ∈ ed, v.val < i)
      set UsedC : Finset (Fin m) := UsedE.image (fun ed => Sym2.lift ⟨fun a b => c.color (f a) (f b), fun _ _ => c.symm _ _⟩ ed)
      have hPcur_card : Pcur.card ≤ d := hdeg cur
      have hCoP_card : CoP.card ≤ Γ2 := hcop cur
      have hUsedV_card : UsedV.card ≤ k - 1 := by
        calc UsedV.card ≤ Prev.card := Finset.card_image_le
          _ = i := by
              have : Prev.card = (Finset.range i).card :=
                Finset.card_bij (fun j _ => j.val)
                  (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) (by omega)⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩)
              rw [this, Finset.card_range]
          _ ≤ k - 1 := by omega
      have hUsedC_card : UsedC.card ≤ e - Pcur.card := by
        have hP_edges : (Pcur.image (fun j => s(cur, j))).card = Pcur.card :=
          Finset.card_image_of_injOn fun a _ b _ h => by
            rw [Sym2.eq_iff] at h
            rcases h with ⟨_, h⟩ | ⟨h1, h2⟩
            · exact h
            · exact h2.trans h1
        have hdisjE : Disjoint UsedE (Pcur.image (fun j => s(cur, j))) := by
          rw [Finset.disjoint_left]; intro ed he1 he2
          rcases Finset.mem_image.mp he2 with ⟨j, _, rfl⟩
          exact Nat.lt_irrefl i ((Finset.mem_filter.mp he1).2 cur (Sym2.mem_mk_left cur j))
        have hsumE : UsedE.card + Pcur.card ≤ e := by
          rw [← hP_edges, ← Finset.card_union_of_disjoint hdisjE]
          exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) fun ed hed => by
            rcases Finset.mem_image.mp hed with ⟨j, hj, rfl⟩
            exact SimpleGraph.mem_edgeFinset.mpr (Finset.mem_filter.mp hj).2.2)
        have hUC : UsedC.card ≤ UsedE.card := Finset.card_image_le
        omega
      set BadCol := Pcur.biUnion (fun p => UsedC.biUnion (fun col => c.colorNeighbors (f p) col))
      set POrd := Pcur.offDiag.filter (fun pq => pq.1 < pq.2)
      set BadPair := POrd.biUnion (fun pq =>
        Finset.univ.filter (fun x => x ≠ f pq.1 ∧ x ≠ f pq.2 ∧ c.color (f pq.1) x = c.color (f pq.2) x))
      set BadCoP := CoP.biUnion (fun w => badNbrs c τ (f w))
      set AllBad := (Finset.univ \ U) ∪ UsedV ∪ BadCol ∪ BadPair ∪ BadCoP
      have hBC_card : BadCol.card ≤ d * (e - 1) * t := by
        by_cases hp0 : Pcur.card = 0
        · simp [BadCol, Finset.card_eq_zero.mp hp0]
        · have hp1 : 1 ≤ Pcur.card := Nat.pos_of_ne_zero hp0
          calc BadCol.card
              ≤ ∑ p ∈ Pcur, (UsedC.biUnion (fun col => c.colorNeighbors (f p) col)).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ Pcur, (UsedC.card * t) := Finset.sum_le_sum fun p _ =>
                le_trans Finset.card_biUnion_le (by simp [c.card_colorNeighbors])
            _ = Pcur.card * (UsedC.card * t) := by simp [Finset.sum_const, smul_eq_mul]
            _ ≤ d * ((e - 1) * t) := Nat.mul_le_mul hPcur_card (Nat.mul_le_mul_right t (by omega))
            _ = d * (e - 1) * t := by ring
      have hBP_card : BadPair.card ≤ (d * (d - 1) / 2) * (16 * Γ2 * t) := by
        have hPOrd_card : 2 * POrd.card = Pcur.card * (Pcur.card - 1) := by
          have hrev : (Pcur.offDiag.filter (fun pq => pq.2 < pq.1)).card = POrd.card :=
            Finset.card_bij (fun pq _ => (pq.2, pq.1))
              (fun ⟨p, q⟩ h => by simp only [POrd, mem_filter, mem_offDiag] at h ⊢; exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩)
              (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => by simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl)
              (fun ⟨q, p⟩ h => ⟨(p, q), by simp only [POrd, mem_filter, mem_offDiag] at h ⊢; exact ⟨⟨h.1.2.1, h.1.1, h.1.2.2.symm⟩, h.2⟩, rfl⟩)
          have hdisj : Disjoint POrd (Pcur.offDiag.filter (fun pq => pq.2 < pq.1)) := by
            rw [Finset.disjoint_left]; intro ⟨p, q⟩ h1 h2
            exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hun : POrd ∪ Pcur.offDiag.filter (fun pq => pq.2 < pq.1) = Pcur.offDiag := by
            ext ⟨p, q⟩; simp only [POrd, mem_union, mem_filter, mem_offDiag]
            constructor
            · rintro (h | h) <;> exact h.1
            · rintro ⟨hp, hq, hne⟩; exact (lt_or_gt_of_ne hne).elim (fun h => Or.inl ⟨⟨hp, hq, hne⟩, h⟩) (fun h => Or.inr ⟨⟨hp, hq, hne⟩, h⟩)
          have hoff : Pcur.offDiag.card = Pcur.card * (Pcur.card - 1) := by
            rw [Finset.offDiag_card, Nat.mul_sub_one]
          rw [← hoff, ← hun, Finset.card_union_of_disjoint hdisj, hrev]; omega
        have hPOrd_le : POrd.card ≤ d * (d - 1) / 2 := by
          have := Nat.mul_le_mul hPcur_card (Nat.sub_le_sub_right hPcur_card 1)
          omega
        calc BadPair.card ≤ ∑ pq ∈ POrd, same c (f pq.1) (f pq.2) := Finset.card_biUnion_le
          _ ≤ ∑ _pq ∈ POrd, τ := Finset.sum_le_sum fun ⟨p, q⟩ hpq => by
              have h1 := Finset.mem_offDiag.mp (Finset.mem_filter.mp hpq).1
              have hpm := Finset.mem_filter.mp h1.1
              have hqm := Finset.mem_filter.mp h1.2.1
              have hnb := hgood cur p q hpm.2.1 hqm.2.1 (le_refl i) hpm.2.2 hqm.2.2 h1.2.2
              by_contra hgt; push Not at hgt
              exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
                ⟨fun heq => h1.2.2 (hinj _ _ hpm.2.1 hqm.2.1 heq.symm), Finset.mem_univ _⟩, le_of_lt hgt⟩)
          _ = POrd.card * τ := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ (d * (d - 1) / 2) * (16 * Γ2 * t) := Nat.mul_le_mul_right τ hPOrd_le
      have hBCoP_card : 4 * BadCoP.card ≤ m * (t - 1) := by
        calc 4 * BadCoP.card
            ≤ 4 * ∑ w ∈ CoP, (badNbrs c τ (f w)).card := Nat.mul_le_mul_left 4 Finset.card_biUnion_le
          _ = ∑ w ∈ CoP, (4 * (badNbrs c τ (f w)).card) := by rw [Finset.mul_sum]
          _ ≤ ∑ w ∈ CoP, (m * (t - 1) / Γ2) := Finset.sum_le_sum fun w hw => by
              have hwin := hinU w (Finset.mem_filter.mp hw).2.1
              have hbd := (Finset.mem_filter.mp hwin).2
              exact Nat.le_div_iff_mul_le (by omega : 0 < Γ2) |>.mpr (by linarith)
          _ = CoP.card * (m * (t - 1) / Γ2) := by simp
          _ ≤ Γ2 * (m * (t - 1) / Γ2) := Nat.mul_le_mul_right _ hCoP_card
          _ ≤ m * (t - 1) := Nat.mul_div_le _ _
      have hBad_lt : AllBad.card < n := by
        have h1 := Finset.card_union_le ((Finset.univ \ U) ∪ UsedV ∪ BadCol ∪ BadPair) BadCoP
        have h2 := Finset.card_union_le ((Finset.univ \ U) ∪ UsedV ∪ BadCol) BadPair
        have h3 := Finset.card_union_le ((Finset.univ \ U) ∪ UsedV) BadCol
        have h4 := Finset.card_union_le (Finset.univ \ U) UsedV
        have hsum_le : AllBad.card ≤ (Finset.univ \ U).card + UsedV.card + BadCol.card + BadPair.card + BadCoP.card := by
          dsimp [AllBad]; linarith
        have h4n : 4 * n = 4 * m * t + 4 := by
          have : 4 * n = 4 * (m * t + 1) := congrArg (4 * ·) hn
          linarith
        have hcoef : 4 * (d * (e - 1) + (d * (d - 1) / 2) * (16 * Γ2)) + 2 ≤ 2 * m := by
          have : 2 * d * (e - 1) + 32 * (d * (d - 1) / 2) * Γ2 + 1 ≤ m := hm
          linarith
        have hBP_BC : 4 * BadCol.card + 4 * BadPair.card + 2 * t ≤ 2 * m * t := by
          have h1' : 4 * BadCol.card + 4 * BadPair.card + 2 * t ≤
              (4 * (d * (e - 1) + (d * (d - 1) / 2) * (16 * Γ2)) + 2) * t := by
            calc 4 * BadCol.card + 4 * BadPair.card + 2 * t
                ≤ 4 * (d * (e - 1) * t) + 4 * ((d * (d - 1) / 2) * (16 * Γ2 * t)) + 2 * t := by linarith
              _ = (4 * (d * (e - 1) + (d * (d - 1) / 2) * (16 * Γ2)) + 2) * t := by ring
          exact le_trans h1' (by simpa [mul_assoc] using Nat.mul_le_mul_right t hcoef)
        have h4k : 4 * UsedV.card ≤ 2 * t := by omega
        have hmt_le : m * (t - 1) ≤ m * t := Nat.mul_le_mul_left m (Nat.sub_le t 1)
        have h4m : 4 * AllBad.card < 4 * n := by linarith
        exact Nat.lt_of_mul_lt_mul_left h4m
      have hrem_pos : 0 < (Finset.univ \ AllBad).card := by
        have := Finset.le_card_sdiff AllBad (Finset.univ : Finset (Fin n))
        rw [Finset.card_univ, Fintype.card_fin] at this; omega
      rcases Finset.card_pos.mp hrem_pos with ⟨x, hx⟩
      have hx_n := (Finset.mem_sdiff.mp hx).2
      have hx_U : x ∈ U := by
        by_contra hnu; exact hx_n (by simp [AllBad, hnu])
      have hx_nUsed : ∀ a : Fin k, a.val < i → x ≠ f a := fun a ha heq =>
        hx_n (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, heq.symm⟩)))))
      have hx_nCol : ∀ p ∈ Pcur, c.color (f p) x ∉ UsedC := fun p hp hc =>
        hx_n (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨c.color (f p) x, hc,
            BalancedColoring.mem_colorNeighbors.mpr ⟨hx_nUsed p (Finset.mem_filter.mp hp).2.1, rfl⟩⟩⟩))))
      have hx_nPair : ∀ p q : Fin k, p ∈ Pcur → q ∈ Pcur → p ≠ q → c.color (f p) x ≠ c.color (f q) x := by
        intro p q hp hq hpq heq
        rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact hx_n (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(p, q),
            Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hp, hq, hpq⟩, hlt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_nUsed p (Finset.mem_filter.mp hp).2.1,
              hx_nUsed q (Finset.mem_filter.mp hq).2.1, heq⟩⟩)))
        · exact hx_n (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(q, p),
            Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr ⟨hq, hp, hpq.symm⟩, hgt⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx_nUsed q (Finset.mem_filter.mp hq).2.1,
              hx_nUsed p (Finset.mem_filter.mp hp).2.1, heq.symm⟩⟩)))
      have hx_nCoP : ∀ w ∈ CoP, x ∉ badNbrs c τ (f w) := fun w hw hb =>
        hx_n (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, hb⟩))
      let f' : Fin k → Fin n := fun j => if j = cur then x else f j
      refine ⟨f', ?_, ?_, ?_, ?_⟩
      · intro a b ha hb heq
        by_cases ha' : a = cur <;> by_cases hb' : b = cur
        · exact ha'.trans hb'.symm
        · subst ha'; simp [f', hb'] at heq
          exact (hx_nUsed b (by have : b.val ≠ i := fun h => hb' (Fin.ext h); omega) heq).elim
        · subst hb'; simp [f', ha'] at heq
          exact (hx_nUsed a (by have : a.val ≠ i := fun h => ha' (Fin.ext h); omega) heq.symm).elim
        · simp [f', ha', hb'] at heq
          exact hinj a b (by have : a.val ≠ i := fun h => ha' (Fin.ext h); omega)
            (by have : b.val ≠ i := fun h => hb' (Fin.ext h); omega) heq
      · intro a ha
        by_cases ha' : a = cur
        · subst ha'; simp [f', hx_U]
        · simp [f', ha']; exact hinU a (by have : a.val ≠ i := fun h => ha' (Fin.ext h); omega)
      · intro u₁ v₁ u₂ v₂ hu1 hv1 hu2 hv2 hadj1 hadj2 hcol
        have hlt_i : ∀ a : Fin k, a.val < i + 1 → a ≠ cur → a.val < i := fun a ha hne =>
          by have : a.val ≠ i := fun h => hne (Fin.ext h); omega
        by_cases u1c : u₁ = cur
        · subst u1c
          have v1ne : v₁ ≠ cur := (C.ne_of_adj hadj1).symm
          have hv1p : v₁ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i v₁ hv1 v1ne, hadj1⟩
          by_cases u2c : u₂ = cur
          · subst u2c
            have v2ne : v₂ ≠ cur := (C.ne_of_adj hadj2).symm
            have hv2p : v₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i v₂ hv2 v2ne, hadj2⟩
            simp only [f', ↓reduceIte, v1ne, v2ne] at hcol
            have hveq : v₁ = v₂ := by
              by_contra hne; exact hx_nPair v₁ v₂ hv1p hv2p hne (by rw [c.symm _ x, c.symm _ x]; exact hcol)
            rw [hveq]
          · by_cases v2c : v₂ = cur
            · subst v2c
              have hv2p : u₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i u₂ hu2 u2c, hadj2.symm⟩
              simp only [f', ↓reduceIte, v1ne, u2c] at hcol
              have hveq : v₁ = u₂ := by
                by_contra hne; exact hx_nPair v₁ u₂ hv1p hv2p hne (by rw [c.symm _ x]; exact hcol)
              rw [hveq, Sym2.eq_swap]
            · simp only [f', ↓reduceIte, v1ne, u2c, v2c] at hcol
              exfalso; refine hx_nCol v₁ hv1p ?_
              rw [c.symm (f v₁) x, hcol]
              exact Finset.mem_image.mpr ⟨s(u₂, v₂), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj2,
                fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hlt_i _ hu2 u2c; exact hlt_i _ hv2 v2c]⟩, rfl⟩
        · by_cases v1c : v₁ = cur
          · subst v1c
            have hu1p : u₁ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i u₁ hu1 u1c, hadj1.symm⟩
            by_cases u2c : u₂ = cur
            · subst u2c
              have v2ne : v₂ ≠ cur := (C.ne_of_adj hadj2).symm
              have hv2p : v₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i v₂ hv2 v2ne, hadj2⟩
              simp only [f', ↓reduceIte, u1c, v2ne] at hcol
              have hveq : u₁ = v₂ := by
                by_contra hne; exact hx_nPair u₁ v₂ hu1p hv2p hne (by rw [c.symm (f v₂) x]; exact hcol)
              rw [hveq, Sym2.eq_swap]
            · by_cases v2c : v₂ = cur
              · subst v2c
                have hu2p : u₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i u₂ hu2 u2c, hadj2.symm⟩
                simp only [f', ↓reduceIte, u1c, u2c] at hcol
                have hveq : u₁ = u₂ := by
                  by_contra hne; exact hx_nPair u₁ u₂ hu1p hu2p hne hcol
                rw [hveq]
              · simp only [f', ↓reduceIte, u1c, u2c, v2c] at hcol
                exfalso; refine hx_nCol u₁ hu1p ?_
                rw [hcol]
                exact Finset.mem_image.mpr ⟨s(u₂, v₂), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj2,
                  fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hlt_i _ hu2 u2c; exact hlt_i _ hv2 v2c]⟩, rfl⟩
          · by_cases u2c : u₂ = cur
            · subst u2c
              have v2ne : v₂ ≠ cur := (C.ne_of_adj hadj2).symm
              have hv2p : v₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i v₂ hv2 v2ne, hadj2⟩
              simp only [f', ↓reduceIte, u1c, v1c, v2ne] at hcol
              exfalso; refine hx_nCol v₂ hv2p ?_
              rw [c.symm (f v₂) x, ← hcol]
              exact Finset.mem_image.mpr ⟨s(u₁, v₁), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj1,
                fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hlt_i _ hu1 u1c; exact hlt_i _ hv1 v1c]⟩, rfl⟩
            · by_cases v2c : v₂ = cur
              · subst v2c
                have hu2p : u₂ ∈ Pcur := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_i u₂ hu2 u2c, hadj2.symm⟩
                simp only [f', ↓reduceIte, u1c, v1c, u2c] at hcol
                exfalso; refine hx_nCol u₂ hu2p ?_
                rw [← hcol]
                exact Finset.mem_image.mpr ⟨s(u₁, v₁), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj1,
                  fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> [exact hlt_i _ hu1 u1c; exact hlt_i _ hv1 v1c]⟩, rfl⟩
              · simp only [f', u1c, v1c, u2c, v2c, ↓reduceIte] at hcol
                exact hrain u₁ v₁ u₂ v₂ (hlt_i u₁ hu1 u1c) (hlt_i v₁ hv1 v1c)
                  (hlt_i u₂ hu2 u2c) (hlt_i v₂ hv2 v2c) hadj1 hadj2 hcol
      · intro l a b ha hb hl hadja hadjb hab
        have hlt_i : ∀ w : Fin k, w.val < i + 1 → w ≠ cur → w.val < i := fun w hw hne =>
          by have : w.val ≠ i := fun h => hne (Fin.ext h); omega
        by_cases ha' : a = cur
        · subst ha'
          have hbne : b ≠ cur := hab.symm
          have hblt : b < cur := hlt_i b hb hbne
          have hclt : cur < l := Nat.lt_of_succ_le hl
          have hcop_b : b ∈ CoP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hblt, l, hclt, hadja, hadjb⟩
          simp only [f', ↓reduceIte, hbne]
          intro hmem; exact hx_nCoP b hcop_b (by
            have : same c (f b) x = same c x (f b) := same_symm c _ _
            simp only [badNbrs, mem_filter, mem_erase, mem_univ, and_true] at hmem ⊢
            exact ⟨hmem.1.symm, this.symm ▸ hmem.2⟩)
        · by_cases hb' : b = cur
          · subst hb'
            have halt : a < cur := hlt_i a ha ha'
            have hclt : cur < l := Nat.lt_of_succ_le hl
            have hcop_a : a ∈ CoP := Finset.mem_filter.mpr ⟨Finset.mem_univ _, halt, l, hclt, hadjb, hadja⟩
            simp only [f', ↓reduceIte, ha']
            exact hx_nCoP a hcop_a
          · simp only [f', ha', hb', ↓reduceIte]
            exact hgood l a b (hlt_i a ha ha') (hlt_i b hb hb') (by omega) hadja hadjb hab
  rcases hbuild k (le_refl k) with ⟨f, hinj, _, hrain, _⟩
  exact ⟨⟨f, fun a b h => hinj a b a.isLt b.isLt h⟩,
    fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain u₁ v₁ u₂ v₂ u₁.isLt v₁.isLt u₂.isLt v₂.isLt h1 h2 hc⟩

/-! ### 6. Weapon 4: Δ-Free Linear `B_α` Corollary (`Γ₂ ≤ k - 2`) -/

/-- **Weapon 4 (`Δ`-Free Linear `B_α` Theorem 2, `η = 1/2`)**:
Eliminates the maximum degree `Δ` completely using `Γ₂ ≤ k - 2`. -/
theorem hasRainbow_degenerate_linear_no_delta {n m t k d : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (hk : 2 ≤ k)
    (hdeg : ∀ i : Fin k, (Finset.univ.filter (fun j : Fin k => j < i ∧ C.Adj i j)).card ≤ d)
    (hm : 2 * d * (C.edgeFinset.card - 1) + 32 * (d * (d - 1) / 2) * (k - 2) < m)
    (ht : max 1 (2 * k) ≤ t) :
    HasRainbow c C := by
  by_cases hk2 : k = 2
  · subst hk2
    -- For k = 2, C has at most 1 edge; directly embed if e = 1 or 0
    by_cases h01 : C.Adj 0 1
    · have hm1 : 1 ≤ m := by omega
      have hcol0 : ∃ col : Fin m, True := ⟨⟨0, by omega⟩, trivial⟩
      rcases hcol0 with ⟨col, _⟩
      have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have h0 : Fin n := ⟨0, by rw [hn]; nlinarith⟩
      have hne_nbr : (c.colorNeighbors h0 col).Nonempty := by
        rw [← Finset.card_pos, c.card_colorNeighbors]; omega
      rcases hne_nbr with ⟨h1, hh1⟩
      have h1ne : h1 ≠ h0 := (BalancedColoring.mem_colorNeighbors.mp hh1).1
      let fn : Fin 2 → Fin n := fun x => if x = 0 then h0 else h1
      refine ⟨⟨fn, fun a b hab => by
        fin_cases a <;> fin_cases b
        · rfl
        · simp [fn] at hab; exact (h1ne hab.symm).elim
        · simp [fn] at hab; exact (h1ne hab).elim
        · rfl⟩, ?_⟩
      intro u1 v1 u2 v2 h1a h2a _
      have he1 : s(u1, v1) = s(0, 1) := by
        fin_cases u1 <;> fin_cases v1
        · exact (C.loopless.irrefl 0 h1a).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (C.loopless.irrefl 1 h1a).elim
      have he2 : s(u2, v2) = s(0, 1) := by
        fin_cases u2 <;> fin_cases v2
        · exact (C.loopless.irrefl 0 h2a).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (C.loopless.irrefl 1 h2a).elim
      exact he1.trans he2.symm
    · have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
      have hm1 : 1 ≤ m := by omega
      have h2n : 2 ≤ n := by rw [hn]; nlinarith
      let fn : Fin 2 → Fin n := fun x => ⟨x.val, by omega⟩
      refine ⟨⟨fn, fun a b hab => Fin.ext (by have := congrArg Fin.val hab; exact this)⟩, ?_⟩
      intro u1 v1 _ _ h1a _ _
      fin_cases u1 <;> fin_cases v1
      · exact (C.loopless.irrefl 0 h1a).elim
      · exact (h01 h1a).elim
      · exact (h01 h1a.symm).elim
      · exact (C.loopless.irrefl 1 h1a).elim
  · have hk3 : 3 ≤ k := by omega
    have hcop : ∀ i : Fin k, (Finset.univ.filter (fun w : Fin k => w < i ∧
        ∃ j : Fin k, i < j ∧ C.Adj j i ∧ C.Adj j w)).card ≤ k - 2 := by
      intro i
      by_cases hi : i.val + 1 = k
      · have hemp : Finset.univ.filter (fun w : Fin k => w < i ∧
            ∃ j : Fin k, i < j ∧ C.Adj j i ∧ C.Adj j w) = ∅ := by
          ext w; simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨_, j, hij, _, _⟩
          have hj := j.isLt
          exact absurd hij (by show ¬i.val < j.val; omega)
        rw [hemp]; simp
      · let last : Fin k := ⟨k - 1, by omega⟩
        have hli : last ≠ i := fun h => hi (by have := congrArg Fin.val h; dsimp [last] at this; omega)
        have hsub : Finset.univ.filter (fun w : Fin k => w < i ∧
            ∃ j : Fin k, i < j ∧ C.Adj j i ∧ C.Adj j w) ⊆
            (Finset.univ.erase i).erase last := by
          intro w hw
          simp only [mem_filter, mem_univ, true_and] at hw
          rcases hw with ⟨hwi, _, _, _, _⟩
          have hne_i : w ≠ i := Fin.ne_of_lt hwi
          have hne_l : w ≠ last := fun h => by
            have := congrArg Fin.val h; dsimp [last] at this
            have : w.val < i.val := hwi
            have := i.isLt; omega
          exact Finset.mem_erase.mpr ⟨hne_l, Finset.mem_erase.mpr ⟨hne_i, Finset.mem_univ w⟩⟩
        calc _ ≤ ((Finset.univ.erase i).erase last).card := Finset.card_le_card hsub
          _ = k - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hli, Finset.mem_univ last⟩),
              Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
            omega
    exact hasRainbow_degenerate_linear c hn C hdeg hcop (by omega) hm ht

/-! ### 7. Zero-Exception Union Bound (`m ≥ C(e, 2), t ≥ 1` for Every Nonempty 2-Core) -/

/-- Universal exact count of injective maps Fin k ↪ Fin n agreeing with a fixed
injective map g on a subset A ⊆ Fin k (replaces separate 2/3/4-vertex lemmas). -/
private lemma card_emb_fix_finset {k n : ℕ} (A : Finset (Fin k)) (g : Fin k → Fin n)
    (hg : Set.InjOn g (A : Set (Fin k))) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => ∀ a ∈ A, f a = g a)).card =
    (n - A.card).descFactorial (k - A.card) := by
  classical
  let S : Finset (Fin k) := Finset.univ \ A
  let T : Finset (Fin n) := Finset.univ \ A.image g
  have hScard : S.card = k - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]
  have hTcard : T.card = n - A.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injOn hg]
  have hbij : (Finset.univ.filter (fun f : Fin k ↪ Fin n => ∀ a ∈ A, f a = g a)).card =
      Fintype.card (S ↪ T) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf => ⟨fun s => ⟨f s.1, by
        have hfa := (Finset.mem_filter.mp hf).2
        have hsA : s.1 ∉ A := (Finset.mem_sdiff.mp s.2).2
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => ?_⟩
        rcases Finset.mem_image.mp hm with ⟨a, haA, hag⟩
        exact hsA (f.injective (hfa a haA |>.trans hag) ▸ haA)⟩,
        fun _ _ h => Subtype.ext (f.injective (congrArg Subtype.val h))⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun f1 hf1 f2 hf2 heq => by
        have h1 := (Finset.mem_filter.mp hf1).2
        have h2 := (Finset.mem_filter.mp hf2).2
        ext v
        by_cases hv : v ∈ A
        · exact congrArg Fin.val ((h1 v hv).trans (h2 v hv).symm)
        · have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          have he : f1 v = f2 v := congrArg Subtype.val (congrArg (fun e : S ↪ T => e ⟨v, hvS⟩) heq)
          exact congrArg Fin.val he)
      (fun h _ => by
        let fn : Fin k → Fin n := fun v =>
          if hv : v ∈ A then g v
          else (h ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).1
        have hinj : Function.Injective fn := by
          intro u v huv
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · simp only [fn, hu, hv, ↓reduceDIte] at huv; exact hg hu hv huv
          · simp only [fn, hu, hv, ↓reduceDIte] at huv
            have hmem := (h ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩).2
            exact ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨u, hu, huv⟩)).elim
          · simp only [fn, hu, hv, ↓reduceDIte] at huv
            have hmem := (h ⟨u, Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu⟩⟩).2
            exact ((Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨v, hv, huv.symm⟩)).elim
          · simp only [fn, hu, hv, ↓reduceDIte] at huv
            exact congrArg Subtype.val (h.injective (Subtype.ext huv))
        refine ⟨⟨fn, hinj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => by simp [fn, ha]⟩, ?_⟩
        ext s
        have hsA : s.1 ∉ A := (Finset.mem_sdiff.mp s.2).2
        simp [fn, hsA])
  rw [hbij, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hScard, hTcard]

private lemma card_emb_fix2 {k n : ℕ} {a b : Fin k} (hab : a ≠ b) {x y : Fin n} (hxy : x ≠ y) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y)).card =
    (n - 2).descFactorial (k - 2) := by
  let A : Finset (Fin k) := {a, b}
  let g : Fin k → Fin n := fun v => if v = a then x else y
  have hAc : A.card = 2 := Finset.card_pair hab
  have hg : Set.InjOn g (A : Set (Fin k)) := by
    intro u hu v hv huv
    simp only [A, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · rfl
    · simp [g, hab.symm, hxy] at huv
    · simp [g, hab.symm, hxy.symm] at huv
    · rfl
  have heq : Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y) =
      Finset.univ.filter (fun f : Fin k ↪ Fin n => ∀ v ∈ A, f v = g v) := by
    ext f; simp only [mem_filter, mem_univ, true_and, A, mem_insert, mem_singleton, g]
    constructor
    · rintro ⟨h1, h2⟩ v (rfl | rfl)
      · simp [h1]
      · simp [hab.symm, h2]
    · intro h; exact ⟨by simpa using h a (Or.inl rfl), by simpa [hab.symm] using h b (Or.inr rfl)⟩
  rw [heq, card_emb_fix_finset A g hg, hAc]

private lemma card_emb_fix3 {k n : ℕ} {a b c0 : Fin k}
    (hab : a ≠ b) (hac : a ≠ c0) (hbc : b ≠ c0)
    {x y z : Fin n} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y ∧ f c0 = z)).card =
    (n - 3).descFactorial (k - 3) := by
  let A : Finset (Fin k) := {a, b, c0}
  let g : Fin k → Fin n := fun v => if v = a then x else if v = b then y else z
  have hAc : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hg : Set.InjOn g (A : Set (Fin k)) := by
    intro u hu v hv huv
    simp only [A, Finset.mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      first | rfl | (simp [g, hab.symm, hac.symm, hbc.symm, hxy, hxy.symm, hxz, hxz.symm, hyz, hyz.symm] at huv)
  have heq : Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y ∧ f c0 = z) =
      Finset.univ.filter (fun f : Fin k ↪ Fin n => ∀ v ∈ A, f v = g v) := by
    ext f; simp only [mem_filter, mem_univ, true_and, A, mem_insert, mem_singleton, g]
    constructor
    · rintro ⟨h1, h2, h3⟩ v (rfl | rfl | rfl)
      · simp [h1]
      · simp [hab.symm, h2]
      · simp [hac.symm, hbc.symm, h3]
    · intro h
      exact ⟨by simpa using h a (Or.inl rfl),
             by simpa [hab.symm] using h b (Or.inr (Or.inl rfl)),
             by simpa [hac.symm, hbc.symm] using h c0 (Or.inr (Or.inr rfl))⟩
  rw [heq, card_emb_fix_finset A g hg, hAc]

private lemma card_emb_fix4 {k n : ℕ} {a b c0 d0 : Fin k}
    (hab : a ≠ b) (hac : a ≠ c0) (had : a ≠ d0) (hbc : b ≠ c0) (hbd : b ≠ d0) (hcd : c0 ≠ d0)
    {x y z w : Fin n}
    (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y ∧ f c0 = z ∧ f d0 = w)).card =
    (n - 4).descFactorial (k - 4) := by
  let A : Finset (Fin k) := {a, b, c0, d0}
  let g : Fin k → Fin n := fun v => if v = a then x else if v = b then y else if v = c0 then z else w
  have hAc : A.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hg : Set.InjOn g (A : Set (Fin k)) := by
    intro u hu v hv huv
    simp only [A, Finset.mem_coe, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl <;>
      first | rfl | (simp [g, hab.symm, hac.symm, had.symm, hbc.symm, hbd.symm, hcd.symm,
        hxy, hxy.symm, hxz, hxz.symm, hxw, hxw.symm, hyz, hyz.symm, hyw, hyw.symm, hzw, hzw.symm] at huv)
  have heq : Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = x ∧ f b = y ∧ f c0 = z ∧ f d0 = w) =
      Finset.univ.filter (fun f : Fin k ↪ Fin n => ∀ v ∈ A, f v = g v) := by
    ext f; simp only [mem_filter, mem_univ, true_and, A, mem_insert, mem_singleton, g]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩ v (rfl | rfl | rfl | rfl)
      · simp [h1]
      · simp [hab.symm, h2]
      · simp [hac.symm, hbc.symm, h3]
      · simp [had.symm, hbd.symm, hcd.symm, h4]
    · intro h
      exact ⟨by simpa using h a (Or.inl rfl),
             by simpa [hab.symm] using h b (Or.inr (Or.inl rfl)),
             by simpa [hac.symm, hbc.symm] using h c0 (Or.inr (Or.inr (Or.inl rfl))),
             by simpa [had.symm, hbd.symm, hcd.symm] using h d0 (Or.inr (Or.inr (Or.inr rfl)))⟩
  rw [heq, card_emb_fix_finset A g hg, hAc]

private lemma descFactorial_succ_left_eq (a b : ℕ) :
    a.descFactorial (b + 1) = a * (a - 1).descFactorial b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.descFactorial_succ, ih, show a - (b + 1) = (a - 1) - b by omega,
      mul_left_comm, ← Nat.descFactorial_succ]

private lemma card_emb_coll_adj {n m t k : ℕ} (c : BalancedColoring n m t)
    {a b c0 : Fin k} (hab : a ≠ b) (hac : a ≠ c0) (hbc : b ≠ c0) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => c.color (f a) (f b) = c.color (f a) (f c0))).card =
    n * (n - 1) * (t - 1) * (n - 3).descFactorial (k - 3) := by
  have hpart : (Finset.univ.filter (fun f : Fin k ↪ Fin n => c.color (f a) (f b) = c.color (f a) (f c0))).card =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
        if c.color u v = c.color u w then (n - 3).descFactorial (k - 3) else 0 := by
    let Tset := (Finset.univ : Finset (Fin n)).biUnion (fun u =>
      (Finset.univ.erase u).biUnion (fun v =>
        ((Finset.univ.erase u).erase v).map ⟨fun w => (u, v, w), fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2⟩))
    have hmap : ∀ f : Fin k ↪ Fin n, (f a, f b, f c0) ∈ Tset := fun f => by
      simp only [Tset, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase]
      exact ⟨f a, f b, (f.injective.ne hab).symm, f c0,
        ⟨(f.injective.ne hbc).symm, (f.injective.ne hac).symm⟩, rfl⟩
    calc _ = ∑ p ∈ Tset.filter (fun p => c.color p.1 p.2.1 = c.color p.1 p.2.2),
              (Finset.univ.filter (fun f : Fin k ↪ Fin n => f a = p.1 ∧ f b = p.2.1 ∧ f c0 = p.2.2)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext f
              simp only [mem_filter, mem_univ, true_and, mem_biUnion]
              constructor
              · intro hc; exact ⟨(f a, f b, f c0), ⟨hmap f, hc⟩, rfl, rfl, rfl⟩
              · rintro ⟨⟨x, y, z⟩, ⟨_, hc⟩, rfl, rfl, rfl⟩; exact hc
            · intro p1 _ p2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro f h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
              exact hne (Prod.ext (h1.1.symm.trans h2.1) (Prod.ext (h1.2.1.symm.trans h2.2.1) (h1.2.2.symm.trans h2.2.2)))
      _ = ∑ p ∈ Tset, if c.color p.1 p.2.1 = c.color p.1 p.2.2 then (n - 3).descFactorial (k - 3) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ⟨x, y, z⟩ hp => ?_
            simp only [Tset, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase] at hp
            rcases hp with ⟨u, v, hvu, w, ⟨hwv, hwu⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, heq2⟩; rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
            by_cases hc : c.color u v = c.color u w
            · simp [hc, card_emb_fix3 hab hac hbc hvu.symm hwu.symm hwv.symm]
            · simp [hc]
      _ = _ := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun v _ => ?_; rw [Finset.sum_map]; rfl
              · intro v1 _ v2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro ⟨a1, b1, c1⟩ h1 h2; simp only [mem_map] at h1 h2
                rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩
                exact hne ((Prod.mk.inj (Prod.mk.inj e1).2).1.trans (Prod.mk.inj (Prod.mk.inj e2).2).1.symm)
            · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro ⟨a1, b1, c1⟩ h1 h2
              simp only [mem_biUnion, mem_map] at h1 h2
              rcases h1 with ⟨_, _, _, _, e1⟩; rcases h2 with ⟨_, _, _, _, e2⟩
              exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  rw [hpart]
  have hmul : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u, ∀ w ∈ (Finset.univ.erase u).erase v,
      (if c.color u v = c.color u w then (n - 3).descFactorial (k - 3) else 0) =
      (if c.color u v = c.color u w then 1 else 0) * (n - 3).descFactorial (k - 3) :=
    fun _ _ _ _ _ => by split_ifs <;> simp
  calc _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
            (if c.color u v = c.color u w then 1 else 0) * (n - 3).descFactorial (k - 3) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv => Finset.sum_congr rfl fun w hw => hmul u v hv w hw
    _ = (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ∑ w ∈ (Finset.univ.erase u).erase v,
          if c.color u v = c.color u w then 1 else 0) * (n - 3).descFactorial (k - 3) := by
          simp_rw [← Finset.sum_mul]
    _ = _ := by rw [sum_adj_coll_eq c]

private lemma card_emb_coll_disj {n m t k : ℕ} (c : BalancedColoring n m t) (hn4 : 4 ≤ n) (ht1 : 1 ≤ t)
    {a b c0 d0 : Fin k}
    (hab : a ≠ b) (hac : a ≠ c0) (had : a ≠ d0) (hbc : b ≠ c0) (hbd : b ≠ d0) (hcd : c0 ≠ d0) :
    (Finset.univ.filter (fun f : Fin k ↪ Fin n => c.color (f a) (f b) = c.color (f c0) (f d0))).card =
    n * (n - 1) * ((n - 4) * t + 2) * (n - 4).descFactorial (k - 4) := by
  have hpart : (Finset.univ.filter (fun f : Fin k ↪ Fin n => c.color (f a) (f b) = c.color (f c0) (f d0))).card =
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        ∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
          if c.color u v = c.color x y then (n - 4).descFactorial (k - 4) else 0 := by
    let Qset := (Finset.univ : Finset (Fin n)).biUnion (fun u =>
      (Finset.univ.erase u).biUnion (fun v =>
        ((Finset.univ.erase u).erase v).biUnion (fun x =>
          (((Finset.univ.erase u).erase v).erase x).map
            ⟨fun y => (u, v, x, y), fun _ _ h => (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj h).2).2).2⟩)))
    have hmap : ∀ f : Fin k ↪ Fin n, (f a, f b, f c0, f d0) ∈ Qset := fun f => by
      simp only [Qset, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase]
      exact ⟨f a, f b, (f.injective.ne hab).symm,
        f c0, ⟨(f.injective.ne hbc).symm, (f.injective.ne hac).symm⟩,
        f d0, ⟨(f.injective.ne hcd).symm, (f.injective.ne hbd).symm, (f.injective.ne had).symm⟩, rfl⟩
    calc _ = ∑ p ∈ Qset.filter (fun p => c.color p.1 p.2.1 = c.color p.2.2.1 p.2.2.2),
              (Finset.univ.filter (fun f : Fin k ↪ Fin n =>
                f a = p.1 ∧ f b = p.2.1 ∧ f c0 = p.2.2.1 ∧ f d0 = p.2.2.2)).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext f
              simp only [mem_filter, mem_univ, true_and, mem_biUnion]
              constructor
              · intro hc; exact ⟨(f a, f b, f c0, f d0), ⟨hmap f, hc⟩, rfl, rfl, rfl, rfl⟩
              · rintro ⟨⟨x1, y1, z1, w1⟩, ⟨_, hc⟩, rfl, rfl, rfl, rfl⟩; exact hc
            · intro p1 _ p2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro f h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
              exact hne (Prod.ext (h1.1.symm.trans h2.1) (Prod.ext (h1.2.1.symm.trans h2.2.1)
                (Prod.ext (h1.2.2.1.symm.trans h2.2.2.1) (h1.2.2.2.symm.trans h2.2.2.2))))
      _ = ∑ p ∈ Qset, if c.color p.1 p.2.1 = c.color p.2.2.1 p.2.2.2 then (n - 4).descFactorial (k - 4) else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun ⟨x1, y1, z1, w1⟩ hp => ?_
            simp only [Qset, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase] at hp
            rcases hp with ⟨u, v, hvu, x, ⟨hxv, hxu⟩, y, ⟨hyx, hyv, hyu⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, e1⟩; rcases Prod.mk.inj e1 with ⟨rfl, e2⟩
            rcases Prod.mk.inj e2 with ⟨rfl, rfl⟩
            by_cases hc : c.color u v = c.color x y
            · simp [hc, card_emb_fix4 hab hac had hbc hbd hcd hvu.symm hxu.symm hyu.symm hxv.symm hyv.symm hyx.symm]
            · simp [hc]
      _ = _ := by
            rw [Finset.sum_biUnion]
            · refine Finset.sum_congr rfl fun u _ => ?_
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun v _ => ?_
                rw [Finset.sum_biUnion]
                · refine Finset.sum_congr rfl fun x _ => ?_; rw [Finset.sum_map]; rfl
                · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                  intro p h1 h2; simp only [mem_map] at h1 h2
                  rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩
                  exact hne ((Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e1).2).2).1.trans
                    (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj e2).2).2).1.symm)
              · intro v1 _ v2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro p h1 h2; simp only [mem_biUnion, mem_map] at h1 h2
                rcases h1 with ⟨_, _, _, _, e1⟩; rcases h2 with ⟨_, _, _, _, e2⟩
                exact hne ((Prod.mk.inj (Prod.mk.inj e1).2).1.trans (Prod.mk.inj (Prod.mk.inj e2).2).1.symm)
            · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro p h1 h2; simp only [mem_biUnion, mem_map] at h1 h2
              rcases h1 with ⟨_, _, _, _, _, _, e1⟩; rcases h2 with ⟨_, _, _, _, _, _, e2⟩
              exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  rw [hpart]
  have hmul : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      ∀ x ∈ (Finset.univ.erase u).erase v, ∀ y ∈ ((Finset.univ.erase u).erase v).erase x,
      (if c.color u v = c.color x y then (n - 4).descFactorial (k - 4) else 0) =
      (if c.color u v = c.color x y then 1 else 0) * (n - 4).descFactorial (k - 4) :=
    fun _ _ _ _ _ _ _ => by split_ifs <;> simp
  calc _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
            ∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
              (if c.color u v = c.color x y then 1 else 0) * (n - 4).descFactorial (k - 4) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v hv =>
            Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hmul u v hv x hx y hy
    _ = (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ∑ x ∈ (Finset.univ.erase u).erase v, ∑ y ∈ ((Finset.univ.erase u).erase v).erase x,
            if c.color u v = c.color x y then 1 else 0) * (n - 4).descFactorial (k - 4) := by
          simp_rw [← Finset.sum_mul]
    _ = _ := by rw [sum_disj_coll_eq c hn4 ht1]

private lemma union_bound_core_arith {n m t e aP dP : ℕ}
    (hn : n = m * t + 1) (hm3 : 3 ≤ m) (ht : 1 ≤ t) (hn4 : 4 ≤ n)
    (hsum_PD : aP + dP = e * (e - 1)) (hle_2m : e * (e - 1) ≤ 2 * m) (hP2_ge : 6 ≤ aP) :
    aP * (n - 3) * (t - 1) + dP * ((n - 4) * t + 2) < 2 * (n - 2) * (n - 3) := by
  zify [ht, (show 2 ≤ n by omega), (show 3 ≤ n by omega), hn4]
  have hP2Z : (6 : ℤ) ≤ aP := by exact_mod_cast hP2_ge
  have hDZ : (0 : ℤ) ≤ dP := by positivity
  have hPDZ : (aP : ℤ) + dP ≤ 2 * m := by exact_mod_cast (hsum_PD.symm ▸ hle_2m)
  have hDZ_ub : (dP : ℤ) ≤ 2 * m - 6 := by linarith
  have hnZ : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
  have hm3Z : (3 : ℤ) ≤ m := by exact_mod_cast hm3
  have ht1Z : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have hstep1 : (aP : ℤ) * (n - 3) * (t - 1) + dP * ((n - 4) * t + 2) =
      (aP + dP) * ((n - 3) * (t - 1)) + dP * (n - t - 1) := by ring
  have hnt_nn : (0 : ℤ) ≤ n - t - 1 := by rw [hnZ]; nlinarith
  have hnt2_nn : (0 : ℤ) ≤ (n - 3) * (t - 1) := mul_nonneg (by linarith) (by linarith)
  have hstep2 : ((aP : ℤ) + dP) * (((n : ℤ) - 3) * (t - 1)) + dP * ((n : ℤ) - t - 1) ≤
      (2 * (m : ℤ)) * (((n : ℤ) - 3) * (t - 1)) + (2 * (m : ℤ) - 6) * ((n : ℤ) - t - 1) := by
    exact add_le_add (mul_le_mul_of_nonneg_right hPDZ hnt2_nn) (mul_le_mul_of_nonneg_right hDZ_ub hnt_nn)
  have hident : 2 * ((n : ℤ) - 2) * (n - 3) -
      ((2 * (m : ℤ)) * (((n : ℤ) - 3) * (t - 1)) + (2 * (m : ℤ) - 6) * ((n : ℤ) - t - 1)) =
      2 * (3 * t - 2) * (m - 1) := by rw [hnZ]; ring
  have hpos : (0 : ℤ) < 2 * (3 * t - 2) * (m - 1) := by nlinarith
  have htot : (aP : ℤ) * (n - 3) * (t - 1) + dP * ((n - 4) * t + 2) ≤
      (2 * (m : ℤ)) * (((n : ℤ) - 3) * (t - 1)) + (2 * (m : ℤ) - 6) * ((n : ℤ) - t - 1) := by
    exact hstep1.le.trans hstep2
  linarith

private lemma out_fst_mem {α : Type*} (e : Sym2 α) : e.out.1 ∈ e :=
  Eq.mp (congrArg (fun x => e.out.1 ∈ x) (Quot.out_eq e : s(e.out.1, e.out.2) = e))
    (Sym2.mem_mk_left e.out.1 e.out.2)

private lemma out_snd_mem {α : Type*} (e : Sym2 α) : e.out.2 ∈ e :=
  Eq.mp (congrArg (fun x => e.out.2 ∈ x) (Quot.out_eq e : s(e.out.1, e.out.2) = e))
    (Sym2.mem_mk_right e.out.1 e.out.2)

/-- **Zero-Exception Union Bound**: Every nonempty 2-core `C` (`∀ v, 2 ≤ deg v`)
satisfies the balanced rainbow property for ALL `m ≥ C(e, 2)` and ALL `t ≥ 1` (`t₀ = 1`)! -/
theorem hasRainbow_of_union_bound {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (h2core : ∀ v : Fin k, 2 ≤ (C.neighborFinset v).card)
    (hne : 0 < C.edgeFinset.card)
    (hm : C.edgeFinset.card * (C.edgeFinset.card - 1) / 2 ≤ m)
    (ht : 1 ≤ t) :
    HasRainbow c C := by
  classical
  set e := C.edgeFinset.card
  -- Nonempty 2-core implies k ≥ 3 and e ≥ 3
  have hsum_deg : ∑ v : Fin k, (C.neighborFinset v).card = 2 * e := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree, e] using C.sum_degrees_eq_twice_card_edges
  have hk3 : 3 ≤ k := by
    have hpos : 0 < e := hne
    rcases Finset.card_pos.mp hpos with ⟨ep, hep⟩
    rcases ep with ⟨u, v⟩
    have huv : C.Adj u v := SimpleGraph.mem_edgeFinset.mp hep
    have hdu := h2core u
    have hsub : 2 ≤ (C.neighborFinset u).card := hdu
    rcases Finset.exists_mem_ne (by omega : 1 < (C.neighborFinset u).card) v with ⟨w, hw, hwv⟩
    have huw : C.Adj u w := (SimpleGraph.mem_neighborFinset C u w).mp hw
    have huv_ne : u ≠ v := C.ne_of_adj huv
    have huw_ne : u ≠ w := C.ne_of_adj huw
    have : ({u, v, w} : Finset (Fin k)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
    have hle := Finset.card_le_univ ({u, v, w} : Finset (Fin k))
    rw [Fintype.card_fin] at hle; omega
  have he3 : 3 ≤ e := by
    have h1 : 2 * k ≤ ∑ v : Fin k, (C.neighborFinset v).card := by
      calc 2 * k = ∑ _v : Fin k, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun v _ => h2core v
    omega
  have hm3 : 3 ≤ m := by
    have : 3 ≤ e * (e - 1) / 2 := by
      have he1 : 2 ≤ e - 1 := by omega
      have : 6 ≤ e * (e - 1) := Nat.mul_le_mul he3 he1
      omega
    omega
  have hn4 : 4 ≤ n := by rw [hn]; nlinarith
  have hk_le_n : k ≤ n := by
    have h1 : 2 * k ≤ 2 * e := by
      calc 2 * k = ∑ _v : Fin k, 2 := by simp [mul_comm]
        _ ≤ ∑ v : Fin k, (C.neighborFinset v).card := Finset.sum_le_sum fun v _ => h2core v
        _ = 2 * e := hsum_deg
    have h2 : e ≤ e * (e - 1) / 2 := by
      have he1 : 2 ≤ e - 1 := by omega
      have : 2 * e ≤ e * (e - 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left e he1
      omega
    have h3 : m ≤ m * t := Nat.le_mul_of_pos_right m ht
    omega
  -- Count ordered pairs of distinct edges
  let E := C.edgeFinset
  let EPairs := E.offDiag
  have hEP_card : EPairs.card = e * (e - 1) := by
    rw [Finset.offDiag_card, mul_tsub, mul_one]
  let AdjP := EPairs.filter (fun p => ∃ v : Fin k, v ∈ p.1 ∧ v ∈ p.2)
  let DisjP := EPairs.filter (fun p => ∀ v : Fin k, v ∈ p.1 → v ∉ p.2)
  have hpart_EP : AdjP.card + DisjP.card = EPairs.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext p; simp only [AdjP, DisjP, mem_union, mem_filter]
      by_cases h : ∃ v : Fin k, v ∈ p.1 ∧ v ∈ p.2
      · simp [h]
      · have h' : ∀ v : Fin k, v ∈ p.1 → v ∉ p.2 := fun v hv1 hv2 => h ⟨v, hv1, hv2⟩
        exact ⟨fun hx => hx.elim (fun h1 => h1.1) (fun h2 => h2.1), fun hp => Or.inr ⟨hp, h'⟩⟩
    · rw [Finset.disjoint_left]; intro p h1 h2
      simp only [AdjP, DisjP, mem_filter] at h1 h2
      rcases h1.2 with ⟨v, hv1, hv2⟩; exact h2.2 v hv1 hv2
  -- Show 2 * e ≤ AdjP.card (since P2(C) = ∑ v, C(deg v, 2) ≥ ∑ v, deg(v)/2 = e!)
  have hP2_ge : 2 * e ≤ AdjP.card := by
    have hsum_adj : ∑ v : Fin k, ((C.neighborFinset v).offDiag).card ≤ AdjP.card := by
      have hsub : (Finset.univ.biUnion (fun v : Fin k =>
          (C.neighborFinset v).offDiag.map
            ⟨fun q => (s(v, q.1), s(v, q.2)), fun q1 q2 h => by
              have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
              have e1 : q1.1 = q2.1 := by
                rcases Sym2.eq_iff.mp h1 with ⟨_, a⟩ | ⟨a, b⟩
                · exact a
                · exact b.trans a
              have e2 : q1.2 = q2.2 := by
                rcases Sym2.eq_iff.mp h2 with ⟨_, a⟩ | ⟨a, b⟩
                · exact a
                · exact b.trans a
              exact Prod.ext e1 e2⟩)) ⊆ AdjP := by
        intro p hp
        simp only [mem_biUnion, mem_univ, true_and, mem_map, Finset.mem_offDiag] at hp
        rcases hp with ⟨v, ⟨u, w⟩, ⟨hu, hw, huw⟩, rfl⟩
        have huv := (SimpleGraph.mem_neighborFinset C v u).mp hu
        have hvw := (SimpleGraph.mem_neighborFinset C v w).mp hw
        have he_ne : s(v, u) ≠ s(v, w) := fun heq => by
          rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨_, h2⟩
          · exact huw h
          · exact C.ne_of_adj huv h2.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_offDiag.mpr
          ⟨SimpleGraph.mem_edgeFinset.mpr huv, SimpleGraph.mem_edgeFinset.mpr hvw, he_ne⟩,
          v, Sym2.mem_mk_left v u, Sym2.mem_mk_left v w⟩
      calc ∑ v : Fin k, ((C.neighborFinset v).offDiag).card
          = (Finset.univ.biUnion (fun v : Fin k =>
              (C.neighborFinset v).offDiag.map
                ⟨fun q => (s(v, q.1), s(v, q.2)), fun q1 q2 h => by
                  have h1 := (Prod.mk.inj h).1; have h2 := (Prod.mk.inj h).2
                  have e1 : q1.1 = q2.1 := by
                    rcases Sym2.eq_iff.mp h1 with ⟨_, a⟩ | ⟨a, b⟩ <;> [exact a; exact b.trans a]
                  have e2 : q1.2 = q2.2 := by
                    rcases Sym2.eq_iff.mp h2 with ⟨_, a⟩ | ⟨a, b⟩ <;> [exact a; exact b.trans a]
                  exact Prod.ext e1 e2⟩)).card := by
              rw [Finset.card_biUnion]
              · simp [Finset.card_map]
              · intro v1 _ v2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro ⟨e1, e2⟩ h1 h2
                simp only [mem_map, Finset.mem_offDiag] at h1 h2
                rcases h1 with ⟨⟨u1, w1⟩, ⟨hu1, hw1, huw1⟩, e1⟩
                rcases h2 with ⟨⟨u2, w2⟩, ⟨hu2, hw2, huw2⟩, e2⟩
                have heq := e1.trans e2.symm
                have he1 := (Prod.mk.inj heq).1; have he2 := (Prod.mk.inj heq).2
                have hv1_in1 : v1 ∈ s(v2, u2) := he1 ▸ Sym2.mem_mk_left v1 u1
                have hv1_in2 : v1 ∈ s(v2, w2) := he2 ▸ Sym2.mem_mk_left v1 w1
                rcases Sym2.mem_iff.mp hv1_in1 with rfl | h1u
                · exact hne rfl
                · rcases Sym2.mem_iff.mp hv1_in2 with rfl | h1w
                  · exact hne rfl
                  · exact huw2 (h1u.symm.trans h1w)
        _ ≤ AdjP.card := Finset.card_le_card hsub
    have hdeg_le : ∀ v : Fin k, (C.neighborFinset v).card ≤ ((C.neighborFinset v).offDiag).card := fun v => by
      rw [Finset.offDiag_card]
      have hd := h2core v
      have : (C.neighborFinset v).card * (C.neighborFinset v).card - (C.neighborFinset v).card =
          (C.neighborFinset v).card * ((C.neighborFinset v).card - 1) := by rw [mul_tsub, mul_one]
      rw [this]
      exact Nat.le_mul_of_pos_right _ (by omega)
    calc 2 * e = ∑ v : Fin k, (C.neighborFinset v).card := hsum_deg.symm
      _ ≤ ∑ v : Fin k, ((C.neighborFinset v).offDiag).card := Finset.sum_le_sum fun v _ => hdeg_le v
      _ ≤ AdjP.card := hsum_adj
  -- Bound the union of bad embeddings over unordered edge pairs (or ordered edge pairs, dividing by 2)
  -- Since each colliding embedding contributes ≥ 2 ordered colliding edge pairs,
  -- 2 * (#colliding embeddings) ≤ ∑_{(e1,e2) ∈ EPairs} #coll(e1, e2)
  let Emb := (Finset.univ : Finset (Fin k ↪ Fin n))
  let Bad := Emb.filter (fun f => ∃ p ∈ EPairs, c.color (f p.1.out.1) (f p.1.out.2) = c.color (f p.2.out.1) (f p.2.out.2))
  let collSet (p : Sym2 (Fin k) × Sym2 (Fin k)) :=
    Emb.filter (fun f => c.color (f p.1.out.1) (f p.1.out.2) = c.color (f p.2.out.1) (f p.2.out.2))
  have hBad_mul : 2 * Bad.card ≤ ∑ p ∈ EPairs, (collSet p).card := by
    have hswap : ∀ p ∈ EPairs, ∀ f ∈ collSet p, (p.2, p.1) ∈ EPairs ∧ f ∈ collSet (p.2, p.1) ∧ (p.2, p.1) ≠ p := by
      intro p hp f hf
      refine ⟨Finset.mem_offDiag.mpr ⟨(Finset.mem_offDiag.mp hp).2.1, (Finset.mem_offDiag.mp hp).1,
        (Finset.mem_offDiag.mp hp).2.2.symm⟩, ?_, fun h => (Finset.mem_offDiag.mp hp).2.2 (Prod.mk.inj h).1.symm⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, (Finset.mem_filter.mp hf).2.symm⟩
    calc 2 * Bad.card = ∑ _f ∈ Bad, 2 := by simp [mul_comm]
      _ ≤ ∑ f ∈ Bad, (EPairs.filter (fun p => f ∈ collSet p)).card := by
          refine Finset.sum_le_sum fun f hf => ?_
          rcases (Finset.mem_filter.mp hf).2 with ⟨p, hp, hc⟩
          have hf_in : f ∈ collSet p := Finset.mem_filter.mpr ⟨Finset.mem_univ f, hc⟩
          rcases hswap p hp f hf_in with ⟨hsp, hsf, hne_p⟩
          have : ({p, (p.2, p.1)} : Finset _) ⊆ EPairs.filter (fun q => f ∈ collSet q) := by
            intro q hq; rcases Finset.mem_insert.mp hq with rfl | hq2
            · exact Finset.mem_filter.mpr ⟨hp, hf_in⟩
            · rw [Finset.mem_singleton.mp hq2]; exact Finset.mem_filter.mpr ⟨hsp, hsf⟩
          calc 2 = ({p, (p.2, p.1)} : Finset _).card := by rw [Finset.card_pair hne_p.symm]
            _ ≤ _ := Finset.card_le_card this
      _ ≤ ∑ f ∈ Emb, (EPairs.filter (fun p => f ∈ collSet p)).card :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = ∑ p ∈ EPairs, (collSet p).card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.card_filter]
          refine Finset.sum_congr rfl fun f _ => ?_
          simp only [collSet, Emb, Finset.mem_filter, Finset.mem_univ, true_and]
  have hcoll_adj_val : ∀ p ∈ AdjP, (collSet p).card =
      n * (n - 1) * (t - 1) * (n - 3).descFactorial (k - 3) := by
    intro ⟨e1, e2⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, v, hv1, hv2⟩
    rcases Finset.mem_offDiag.mp hpE with ⟨he1, he2, hne_e⟩
    have he1_out : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have he2_out : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have h1adj : C.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (he1_out.symm ▸ he1)
    have h2adj : C.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (he2_out.symm ▸ he2)
    have hv1' := he1_out ▸ hv1; have hv2' := he2_out ▸ hv2
    rcases Sym2.mem_iff.mp hv1' with hv1e | hv1e <;> rcases Sym2.mem_iff.mp hv2' with hv2e | hv2e
    · have hEq : e1.out.1 = e2.out.1 := hv1e.symm.trans hv2e
      have hne12 : e1.out.2 ≠ e2.out.2 := fun h => hne_e (by rw [← he1_out, ← he2_out, hEq, h])
      have hset : collSet (e1, e2) = Emb.filter (fun f => c.color (f e1.out.1) (f e1.out.2) = c.color (f e1.out.1) (f e2.out.2)) := by
        ext f; simp only [collSet, mem_filter, hEq]
      rw [hset]; exact card_emb_coll_adj c (C.ne_of_adj h1adj) (hEq ▸ C.ne_of_adj h2adj) hne12
    · have hEq : e1.out.1 = e2.out.2 := hv1e.symm.trans hv2e
      have hne12 : e1.out.2 ≠ e2.out.1 := fun h => hne_e (by rw [← he1_out, ← he2_out, hEq, h, Sym2.eq_swap])
      have hset : collSet (e1, e2) = Emb.filter (fun f => c.color (f e1.out.1) (f e1.out.2) = c.color (f e1.out.1) (f e2.out.1)) := by
        ext f; simp only [collSet, mem_filter, c.symm (f e2.out.1) (f e2.out.2), hEq]
      rw [hset]; exact card_emb_coll_adj c (C.ne_of_adj h1adj) (hEq ▸ (C.ne_of_adj h2adj).symm) hne12
    · have hEq : e1.out.2 = e2.out.1 := hv1e.symm.trans hv2e
      have hne12 : e1.out.1 ≠ e2.out.2 := fun h => hne_e (by rw [← he1_out, ← he2_out, hEq, h, Sym2.eq_swap])
      have hset : collSet (e1, e2) = Emb.filter (fun f => c.color (f e1.out.2) (f e1.out.1) = c.color (f e1.out.2) (f e2.out.2)) := by
        ext f; simp only [collSet, mem_filter]
        rw [c.symm (f e1.out.1) (f e1.out.2), hEq]
      rw [hset]; exact card_emb_coll_adj c (C.ne_of_adj h1adj).symm (hEq ▸ C.ne_of_adj h2adj) hne12
    · have hEq : e1.out.2 = e2.out.2 := hv1e.symm.trans hv2e
      have hne12 : e1.out.1 ≠ e2.out.1 := fun h => hne_e (by rw [← he1_out, ← he2_out, hEq, h])
      have hset : collSet (e1, e2) = Emb.filter (fun f => c.color (f e1.out.2) (f e1.out.1) = c.color (f e1.out.2) (f e2.out.1)) := by
        ext f; simp only [collSet, mem_filter]
        rw [c.symm (f e1.out.1) (f e1.out.2), c.symm (f e2.out.1) (f e2.out.2), hEq]
      rw [hset]; exact card_emb_coll_adj c (C.ne_of_adj h1adj).symm (hEq ▸ (C.ne_of_adj h2adj).symm) hne12
  have hcoll_disj_val : ∀ p ∈ DisjP, (collSet p).card =
      n * (n - 1) * ((n - 4) * t + 2) * (n - 4).descFactorial (k - 4) := by
    intro ⟨e1, e2⟩ hp
    rcases Finset.mem_filter.mp hp with ⟨hpE, hdisj⟩
    rcases Finset.mem_offDiag.mp hpE with ⟨he1, he2, _⟩
    have he1_out : s(e1.out.1, e1.out.2) = e1 := Quot.out_eq e1
    have he2_out : s(e2.out.1, e2.out.2) = e2 := Quot.out_eq e2
    have h1adj : C.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (he1_out.symm ▸ he1)
    have h2adj : C.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (he2_out.symm ▸ he2)
    have ha_in1 : e1.out.1 ∈ e1 := out_fst_mem e1
    have hb_in1 : e1.out.2 ∈ e1 := out_snd_mem e1
    have ha_nm : e1.out.1 ∉ e2 := hdisj _ ha_in1
    have hb_nm : e1.out.2 ∉ e2 := hdisj _ hb_in1
    have hc_in2 : e2.out.1 ∈ e2 := out_fst_mem e2
    have hd_in2 : e2.out.2 ∈ e2 := out_snd_mem e2
    have hac : e1.out.1 ≠ e2.out.1 := fun h => ha_nm (h ▸ hc_in2)
    have had : e1.out.1 ≠ e2.out.2 := fun h => ha_nm (h ▸ hd_in2)
    have hbc : e1.out.2 ≠ e2.out.1 := fun h => hb_nm (h ▸ hc_in2)
    have hbd : e1.out.2 ≠ e2.out.2 := fun h => hb_nm (h ▸ hd_in2)
    exact card_emb_coll_disj c hn4 ht (C.ne_of_adj h1adj) hac had hbc hbd (C.ne_of_adj h2adj)
  have hsum_coll : ∑ p ∈ EPairs, (collSet p).card =
      AdjP.card * (n * (n - 1) * (t - 1) * (n - 3).descFactorial (k - 3)) +
      DisjP.card * (n * (n - 1) * ((n - 4) * t + 2) * (n - 4).descFactorial (k - 4)) := by
    have hunion : EPairs = AdjP ∪ DisjP := by
      ext p; simp only [AdjP, DisjP, mem_union, mem_filter]
      by_cases h : ∃ v : Fin k, v ∈ p.1 ∧ v ∈ p.2
      · simp [h]
      · have h' : ∀ v : Fin k, v ∈ p.1 → v ∉ p.2 := fun v hv1 hv2 => h ⟨v, hv1, hv2⟩
        exact ⟨fun hp => Or.inr ⟨hp, h'⟩, fun hx => hx.elim (fun h1 => h1.1) (fun h2 => h2.1)⟩
    have hd : Disjoint AdjP DisjP := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [AdjP, DisjP, mem_filter] at h1 h2
      rcases h1.2 with ⟨v, hv1, hv2⟩; exact h2.2 v hv1 hv2
    rw [hunion, Finset.sum_union hd, Finset.sum_congr rfl hcoll_adj_val, Finset.sum_congr rfl hcoll_disj_val]
    simp [Finset.sum_const, smul_eq_mul]
  -- Core arithmetic: ∑ coll < 2 * I
  have hI_eq : Emb.card = n.descFactorial k := by
    rw [Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin]
  have hlt : Bad.card < Emb.card := by
    by_cases hk3' : k = 3
    · -- For k = 3, DisjP = ∅ and AdjP.card = 6, I = n*(n-1)*(n-2), coll_adj = n*(n-1)*(t-1)!
      subst hk3'
      have hDisj0 : DisjP.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro ⟨e1, e2⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨hpE, hdisj⟩
        rcases Finset.mem_offDiag.mp hpE with ⟨he1, he2, _⟩
        have h1a : C.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
        have h2a : C.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
        have h4 : ({e1.out.1, e1.out.2, e2.out.1, e2.out.2} : Finset (Fin 3)).card = 4 := by
          have ha := hdisj e1.out.1 (out_fst_mem e1)
          have hb := hdisj e1.out.2 (out_snd_mem e1)
          have hc_in : e2.out.1 ∈ e2 := out_fst_mem e2
          have hd_in : e2.out.2 ∈ e2 := out_snd_mem e2
          have h1 : e1.out.1 ≠ e2.out.1 := fun h => ha (h ▸ hc_in)
          have h2 : e1.out.1 ≠ e2.out.2 := fun h => ha (h ▸ hd_in)
          have h3 : e1.out.2 ≠ e2.out.1 := fun h => hb (h ▸ hc_in)
          have h4' : e1.out.2 ≠ e2.out.2 := fun h => hb (h ▸ hd_in)
          rw [Finset.card_insert_of_notMem (by simp [C.ne_of_adj h1a, h1, h2]),
            Finset.card_insert_of_notMem (by simp [h3, h4']),
            Finset.card_insert_of_notMem (by simp [C.ne_of_adj h2a]), Finset.card_singleton]
        have hle := Finset.card_le_univ ({e1.out.1, e1.out.2, e2.out.1, e2.out.2} : Finset (Fin 3))
        rw [Fintype.card_fin] at hle; omega
      have hsum_deg3 : e = 3 := by
        have hle : e ≤ 3 := by
          calc e = C.edgeFinset.card := rfl
            _ ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := Finset.card_le_card (SimpleGraph.edgeFinset_mono le_top)
            _ = 3 := by decide
        omega
      have hI3 : Emb.card = n * (n - 1) * (n - 2) := by
        rw [hI_eq]; simp [Nat.descFactorial_succ]; ring
      have hsum3 : ∑ p ∈ EPairs, (collSet p).card = 6 * (n * (n - 1) * (t - 1)) := by
        rw [hsum_coll, hDisj0, zero_mul, add_zero]
        have hA6 : AdjP.card = 6 := by rw [hDisj0, add_zero] at hpart_EP; rw [hpart_EP, hEP_card, hsum_deg3]
        rw [hA6]; simp
      have : 2 * Bad.card < 2 * Emb.card := by
        rw [hI3]
        have hnn : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
        have hcmp : 6 * (t - 1) < 2 * (n - 2) := by
          have : 3 * t ≤ m * t := Nat.mul_le_mul_right t hm3; omega
        calc 2 * Bad.card ≤ 6 * (n * (n - 1) * (t - 1)) := by linarith [hBad_mul, hsum3]
          _ = n * (n - 1) * (6 * (t - 1)) := by ring
          _ < n * (n - 1) * (2 * (n - 2)) := Nat.mul_lt_mul_of_pos_left hcmp hnn
          _ = 2 * (n * (n - 1) * (n - 2)) := by ring
      omega
    · have hk4 : 4 ≤ k := by omega
      have hI_lb : n * (n - 1) * (n - 2) * (n - 3) * (n - 4).descFactorial (k - 4) ≤ Emb.card := by
        have hstep : n.descFactorial k = n * (n - 1) * (n - 2) * (n - 3) * (n - 4).descFactorial (k - 4) := by
          have hk_eq : k = (k - 4) + 4 := by omega
          rw [hk_eq, descFactorial_succ_left_eq n ((k - 4) + 3),
            descFactorial_succ_left_eq (n - 1) ((k - 4) + 2),
            show n - 1 - 1 = n - 2 by omega,
            show (k - 4) + 2 = (k - 4) + 1 + 1 from rfl,
            descFactorial_succ_left_eq (n - 2) ((k - 4) + 1),
            show n - 2 - 1 = n - 3 by omega,
            descFactorial_succ_left_eq (n - 3) (k - 4),
            show n - 3 - 1 = n - 4 by omega,
            show (k - 4) + 4 - 4 = k - 4 by omega]
          ring
        rw [hI_eq, hstep]
      have hdf_pos : 0 < (n - 4).descFactorial (k - 4) := Nat.descFactorial_pos.mpr (by omega)
      have hcore_lt : AdjP.card * (n - 3) * (t - 1) + DisjP.card * ((n - 4) * t + 2) <
          2 * (n - 2) * (n - 3) :=
        union_bound_core_arith hn hm3 ht hn4 (by rw [hpart_EP, hEP_card])
          (by have : e * (e - 1) = 2 * (e * (e - 1) / 2) := (Nat.mul_div_cancel' (Nat.even_mul_pred_self e).two_dvd).symm; omega)
          (by omega)
      have hdesc3_eq : (n - 3).descFactorial (k - 3) = (n - 3) * (n - 4).descFactorial (k - 4) := by
        rw [show k - 3 = (k - 4) + 1 by omega, descFactorial_succ_left_eq]
        simp [Nat.sub_sub]
      have hnn_pos : 0 < n * (n - 1) * (n - 4).descFactorial (k - 4) :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hdf_pos
      have : 2 * Bad.card < 2 * Emb.card := by
        calc 2 * Bad.card
            ≤ AdjP.card * (n * (n - 1) * (t - 1) * (n - 3).descFactorial (k - 3)) +
              DisjP.card * (n * (n - 1) * ((n - 4) * t + 2) * (n - 4).descFactorial (k - 4)) := by
                rw [← hsum_coll]; exact hBad_mul
          _ = (n * (n - 1) * (n - 4).descFactorial (k - 4)) *
              (AdjP.card * (n - 3) * (t - 1) + DisjP.card * ((n - 4) * t + 2)) := by
                rw [hdesc3_eq]; ring
          _ < (n * (n - 1) * (n - 4).descFactorial (k - 4)) * (2 * (n - 2) * (n - 3)) :=
                Nat.mul_lt_mul_of_pos_left hcore_lt hnn_pos
          _ = 2 * (n * (n - 1) * (n - 2) * (n - 3) * (n - 4).descFactorial (k - 4)) := by ring
          _ ≤ 2 * Emb.card := Nat.mul_le_mul_left 2 hI_lb
      omega
  have hgood_ne : (Emb \ Bad).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff Bad Emb
    omega
  rcases hgood_ne with ⟨f, hf⟩
  have hf_nbad := (Finset.mem_sdiff.mp hf).2
  refine ⟨f, ?_⟩
  intro u1 v1 u2 v2 h1 h2 hc
  by_contra hne_e
  have hpE : (s(u1, v1), s(u2, v2)) ∈ EPairs :=
    Finset.mem_offDiag.mpr ⟨SimpleGraph.mem_edgeFinset.mpr h1, SimpleGraph.mem_edgeFinset.mpr h2, hne_e⟩
  apply hf_nbad
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ f, (s(u1, v1), s(u2, v2)), hpE, ?_⟩
  have ho1 : c.color (f s(u1, v1).out.1) (f s(u1, v1).out.2) = c.color (f u1) (f v1) := by
    have heq : s(s(u1, v1).out.1, s(u1, v1).out.2) = s(u1, v1) := Quot.out_eq _
    rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, c.symm]
  have ho2 : c.color (f s(u2, v2).out.1) (f s(u2, v2).out.2) = c.color (f u2) (f v2) := by
    have heq : s(s(u2, v2).out.1, s(u2, v2).out.2) = s(u2, v2) := Quot.out_eq _
    rcases Sym2.eq_iff.mp heq with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, c.symm]
  rw [ho1, ho2, hc]

/-! ### 8. Weapon 1: Universal Multiplicative Vertex-Peeling Recurrence -/

/-- Backward degree of vertex `i` in the natural ordering `0, 1, ..., k - 1`. -/
def bdeg {k : ℕ} (C : SimpleGraph (Fin k)) [DecidableRel C.Adj] (i : ℕ) : ℕ :=
  if h : i < k then (Finset.univ.filter (fun j : Fin k => j.val < i ∧ C.Adj ⟨i, h⟩ j)).card else 0

/-- Cumulative edge count `e_i = ∑_{j < i} bdeg C j`. -/
def cumE {k : ℕ} (C : SimpleGraph (Fin k)) [DecidableRel C.Adj] : ℕ → ℕ
  | 0 => 0
  | i + 1 => cumE C i + bdeg C i

/-- Exact integer lower bound for the number of rainbow embeddings of the induced
subgraph `C_i` on `{0, ..., i - 1}` (Weapon 1). -/
def peelLB (n t : ℕ) {k : ℕ} (C : SimpleGraph (Fin k)) [DecidableRel C.Adj] : ℕ → ℤ
  | 0 => 1
  | i + 1 =>
      let d := bdeg C i
      peelLB n t C i * ((n : ℤ) - i - d * cumE C i * t) -
      (d * (d - 1) / 2 : ℤ) * (n.descFactorial i : ℤ) * ((t : ℤ) - 1)

/-- **Weapon 1 (Universal Multiplicative Vertex-Peeling Theorem)**:
If every intermediate factor `n - i - bdeg C i * cumE C i * t ≥ 0` and `0 < peelLB n t C k`,
then every balanced `m`-coloring of `K_n` (`n = m * t + 1`) contains a rainbow copy of `C`. -/
theorem hasRainbow_of_vertex_peeling {n m t k : ℕ} (c : BalancedColoring n m t)
    (C : SimpleGraph (Fin k)) [DecidableRel C.Adj]
    (ht : 1 ≤ t)
    (hfac : ∀ i : ℕ, i < k → (bdeg C i * cumE C i * t + i : ℕ) ≤ n)
    (hpos : 0 < peelLB n t C k) :
    HasRainbow c C := by
  classical
  -- Inductively lower-bound rainbow injective maps `f : Fin i → Fin n` on `C_i`
  let rainSet (i : ℕ) (hi : i ≤ k) : Finset (Fin i ↪ Fin n) :=
    Finset.univ.filter (fun f =>
      ∀ a b u v : Fin i,
        C.Adj ⟨a.val, lt_of_lt_of_le a.isLt hi⟩ ⟨b.val, lt_of_lt_of_le b.isLt hi⟩ →
        C.Adj ⟨u.val, lt_of_lt_of_le u.isLt hi⟩ ⟨v.val, lt_of_lt_of_le v.isLt hi⟩ →
        c.color (f a) (f b) = c.color (f u) (f v) →
        s(a, b) = s(u, v))
  have hbound : ∀ i : ℕ, (hi : i ≤ k) → peelLB n t C i ≤ ((rainSet i hi).card : ℤ) := by
    intro i hi
    induction i with
    | zero =>
      have : (rainSet 0 hi).card = 1 := by
        have : rainSet 0 hi = Finset.univ := by ext f; simp [rainSet]
        rw [this, Finset.card_univ, Fintype.card_embedding_eq]; simp
      simp [peelLB, this]
    | succ i ih =>
      have hi' : i ≤ k := le_of_lt hi
      have hprev := ih hi'
      let cur : Fin k := ⟨i, hi⟩
      let P : Finset (Fin i) := Finset.univ.filter (fun j : Fin i => C.Adj cur ⟨j.val, lt_of_lt_of_le j.isLt hi'⟩)
      have hP_card : P.card = bdeg C i := by
        unfold bdeg; rw [dif_pos (Nat.lt_of_succ_le hi)]
        refine Finset.card_bij (fun j _ => ⟨j.val, lt_of_lt_of_le j.isLt hi'⟩)
          (fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
          (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2.1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2.2⟩, rfl⟩)
      -- Count edges in C_i
      let Ei := (C.edgeFinset).filter (fun e => ∀ w ∈ e, w.val < i)
      have hEi_card : Ei.card = cumE C i := by
        have hrec : ∀ j : ℕ, (hj : j ≤ k) → (C.edgeFinset.filter (fun e => ∀ w ∈ e, w.val < j)).card = cumE C j := by
          intro j hj; induction j with
          | zero =>
            rw [cumE, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro e he; rcases Finset.mem_filter.mp he with ⟨_, h⟩
            exact absurd (h e.out.1 (out_fst_mem e)) (Nat.not_lt_zero _)
          | succ j ihj =>
            have hj' : j ≤ k := le_of_lt hj
            let Ej := C.edgeFinset.filter (fun e => ∀ w ∈ e, w.val < j)
            let Wj := Finset.univ.filter (fun w : Fin k => w.val < j ∧ C.Adj ⟨j, hj⟩ w)
            let newE := Wj.image (fun w => s(⟨j, hj⟩, w))
            have hnew_card : newE.card = bdeg C j := by
              rw [Finset.card_image_of_injOn]
              · unfold bdeg; rw [dif_pos (Nat.lt_of_succ_le hj)]
              · intro w1 hw1 w2 _ heq
                have h1lt : w1.val < j := (Finset.mem_filter.mp hw1).2.1
                rcases Sym2.eq_iff.mp heq with ⟨_, a⟩ | ⟨a, _⟩
                · exact a
                · have := congrArg Fin.val a; dsimp at this; exact absurd this (by omega)
            have hdisj : Disjoint Ej newE := by
              rw [Finset.disjoint_left]; intro e h1 h2
              rcases Finset.mem_image.mp h2 with ⟨w, _, rfl⟩
              exact Nat.lt_irrefl j ((Finset.mem_filter.mp h1).2 ⟨j, hj⟩ (Sym2.mem_mk_left ⟨j, hj⟩ w))
            have hun : C.edgeFinset.filter (fun e => ∀ w ∈ e, w.val < j + 1) = Ej ∪ newE := by
              ext e; simp only [mem_union, Ej, newE, Wj, mem_filter, mem_image, mem_univ, true_and]
              constructor
              · intro ⟨he, hall⟩
                by_cases hjm : ⟨j, hj⟩ ∈ e
                · right
                  have ho : s(e.out.1, e.out.2) = e := Quot.out_eq e
                  have hadj : C.Adj e.out.1 e.out.2 := SimpleGraph.mem_edgeFinset.mp (ho ▸ he)
                  have hm1 : e.out.1 ∈ e := out_fst_mem e
                  have hm2 : e.out.2 ∈ e := out_snd_mem e
                  rcases Sym2.mem_iff.mp (ho ▸ hjm) with h1 | h2
                  · refine ⟨e.out.2, ⟨?_, h1 ▸ hadj⟩, by rw [h1, ho]⟩
                    have hne : e.out.2 ≠ ⟨j, hj⟩ := h1 ▸ (C.ne_of_adj hadj).symm
                    have hlt2 := hall e.out.2 hm2
                    have hne2 : e.out.2.val ≠ j := fun hh => hne (Fin.ext hh); omega
                  · refine ⟨e.out.1, ⟨?_, (h2 ▸ hadj).symm⟩, by rw [h2, Sym2.eq_swap, ho]⟩
                    have hne : e.out.1 ≠ ⟨j, hj⟩ := h2 ▸ C.ne_of_adj hadj
                    have hlt1 := hall e.out.1 hm1
                    have hne1 : e.out.1.val ≠ j := fun hh => hne (Fin.ext hh); omega
                · left; refine ⟨he, fun w hw => ?_⟩
                  have hlt := hall w hw
                  have hne_w : w.val ≠ j := fun hh => hjm ((Fin.ext hh : w = ⟨j, hj⟩) ▸ hw)
                  omega
              · rintro (⟨he, hall⟩ | ⟨w, ⟨hwlt, hadj⟩, rfl⟩)
                · exact ⟨he, fun w hw => Nat.lt_succ_of_lt (hall w hw)⟩
                · exact ⟨SimpleGraph.mem_edgeFinset.mpr hadj, fun x hx => by
                    rcases Sym2.mem_iff.mp hx with rfl | rfl
                    · exact Nat.lt_succ_self j
                    · exact Nat.lt_succ_of_lt hwlt⟩
            rw [hun, Finset.card_union_of_disjoint hdisj, ihj hj', hnew_card, cumE]
        exact hrec i hi'
      -- For each f ∈ rainSet i, count valid extensions x ∈ Fin n
      have hsum_same_emb : ∀ (p1 p2 : Fin i), p1 ≠ p2 →
          ∑ f ∈ (Finset.univ : Finset (Fin i ↪ Fin n)), same c (f p1) (f p2) =
          n.descFactorial i * (t - 1) := by
        intro p1 p2 hp12
        let P2 := (Finset.univ : Finset (Fin n)).biUnion (fun u =>
          (Finset.univ.erase u).map ⟨fun v => (u, v), fun _ _ h => (Prod.mk.inj h).2⟩)
        have hmap : ∀ f : Fin i ↪ Fin n, (f p1, f p2) ∈ P2 := fun f => by
          simp only [P2, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase]
          exact ⟨f p1, f p2, (f.injective.ne hp12).symm, rfl⟩
        have hun : P2.biUnion (fun q => Finset.univ.filter (fun f : Fin i ↪ Fin n => f p1 = q.1 ∧ f p2 = q.2)) = Finset.univ := by
          ext f; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨(f p1, f p2), hmap f, rfl, rfl⟩
        calc ∑ f ∈ (Finset.univ : Finset (Fin i ↪ Fin n)), same c (f p1) (f p2)
            = ∑ f ∈ P2.biUnion (fun q => Finset.univ.filter (fun f : Fin i ↪ Fin n => f p1 = q.1 ∧ f p2 = q.2)),
                same c (f p1) (f p2) := by rw [hun]
          _ = ∑ q ∈ P2, ∑ _f ∈ Finset.univ.filter (fun f : Fin i ↪ Fin n => f p1 = q.1 ∧ f p2 = q.2),
                same c q.1 q.2 := by
              rw [Finset.sum_biUnion]
              · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun f hf => ?_
                simp only [mem_filter, mem_univ, true_and] at hf; rw [hf.1, hf.2]
              · intro q1 _ q2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro f h1 h2; simp only [mem_filter, mem_univ, true_and] at h1 h2
                exact hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
          _ = ∑ q ∈ P2, same c q.1 q.2 * (n - 2).descFactorial (i - 2) := by
              refine Finset.sum_congr rfl fun ⟨u, v⟩ hq => ?_
              simp only [P2, mem_biUnion, mem_univ, true_and, and_true, mem_map, mem_erase] at hq
              rcases hq with ⟨a, b, hba, heq⟩
              rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
              rw [Finset.sum_const, smul_eq_mul, mul_comm, card_emb_fix2 hp12 hba.symm]
          _ = (∑ q ∈ P2, same c q.1 q.2) * (n - 2).descFactorial (i - 2) := (Finset.sum_mul _ _ _).symm
          _ = (n * (n - 1) * (t - 1)) * (n - 2).descFactorial (i - 2) := by
              congr 1
              rw [Finset.sum_biUnion]
              · simp_rw [Finset.sum_map]; exact sum_same_eq c
              · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
                intro q h1 h2; simp only [mem_map] at h1 h2
                rcases h1 with ⟨_, _, e1⟩; rcases h2 with ⟨_, _, e2⟩
                exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
          _ = n.descFactorial i * (t - 1) := by
              have hi2 : 2 ≤ i := by
                have := p1.isLt; have := p2.isLt
                have : p1.val ≠ p2.val := fun h => hp12 (Fin.ext h); omega
              have hnd : n.descFactorial i = n * (n - 1) * (n - 2).descFactorial (i - 2) := by
                rw [show i = (i - 2) + 2 by omega, descFactorial_succ_left_eq n ((i - 2) + 1),
                  descFactorial_succ_left_eq (n - 1) (i - 2)]
                simp [Nat.sub_sub, mul_assoc]
              rw [hnd]; ring
      have hmem1 : ∀ e : Sym2 (Fin k), e.out.1 ∈ e := out_fst_mem
      have hmem2 : ∀ e : Sym2 (Fin k), e.out.2 ∈ e := out_snd_mem
      let usedCols (f : Fin i ↪ Fin n) : Finset (Fin m) :=
        Ei.attach.image (fun ⟨e, he⟩ => c.color
          (f ⟨e.out.1.val, (Finset.mem_filter.mp he).2 _ (hmem1 e)⟩)
          (f ⟨e.out.2.val, (Finset.mem_filter.mp he).2 _ (hmem2 e)⟩))
      let valid (f : Fin i ↪ Fin n) : Finset (Fin n) :=
        (Finset.univ \ Finset.univ.image f).filter (fun x =>
          (∀ p ∈ P, c.color (f p) x ∉ usedCols f) ∧
          (∀ p1 ∈ P, ∀ p2 ∈ P, p1 ≠ p2 → c.color (f p1) x ≠ c.color (f p2) x))
      let PairP := Finset.univ.filter (fun q : Fin i × Fin i => q.1 ∈ P ∧ q.2 ∈ P ∧ q.1 < q.2)
      have hPairP_card : PairP.card = bdeg C i * (bdeg C i - 1) / 2 := by
        have h2 : 2 * PairP.card = P.offDiag.card := by
          have hun : P.offDiag = PairP ∪ PairP.image Prod.swap := by
            ext ⟨a, b⟩
            simp only [Finset.mem_offDiag, mem_union, PairP, mem_filter, mem_univ, true_and, mem_image, Prod.swap]
            constructor
            · rintro ⟨ha, hb, hab⟩
              rcases lt_or_gt_of_ne hab with hlt | hgt
              · exact Or.inl ⟨ha, hb, hlt⟩
              · exact Or.inr ⟨(b, a), ⟨hb, ha, hgt⟩, rfl⟩
            · rintro (⟨ha, hb, hlt⟩ | ⟨⟨a', b'⟩, ⟨ha', hb', hlt'⟩, heq⟩)
              · exact ⟨ha, hb, ne_of_lt hlt⟩
              · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
                exact ⟨hb', ha', ne_of_gt hlt'⟩
          have hd : Disjoint PairP (PairP.image Prod.swap) := by
            rw [Finset.disjoint_left]; intro ⟨a, b⟩ h1 h2
            simp only [PairP, mem_filter, mem_univ, true_and, mem_image, Prod.swap] at h1 h2
            rcases h2 with ⟨⟨a', b'⟩, ⟨_, _, hlt'⟩, heq⟩
            rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
            exact lt_asymm h1.2.2 hlt'
          have hinj : (PairP.image Prod.swap).card = PairP.card :=
            Finset.card_image_of_injective _ Prod.swap_injective
          rw [hun, Finset.card_union_of_disjoint hd, hinj]; ring
        rw [Finset.offDiag_card, hP_card] at h2
        have : bdeg C i * bdeg C i - bdeg C i = bdeg C i * (bdeg C i - 1) := by rw [mul_tsub, mul_one]
        omega
      have hvalid_card_lb : ∀ f ∈ rainSet i hi',
          ((n : ℤ) - i - bdeg C i * cumE C i * t) -
          (PairP.sum (fun q => (same c (f q.1) (f q.2) : ℤ))) ≤ ((valid f).card : ℤ) := by
        intro f _
        let Fimg := Finset.univ.image f
        let BadC := P.biUnion (fun p => (usedCols f).biUnion (fun col => c.colorNeighbors (f p) col))
        let BadS := PairP.biUnion (fun q => Finset.univ.filter (fun x => x ≠ f q.1 ∧ x ≠ f q.2 ∧ c.color (f q.1) x = c.color (f q.2) x))
        have hsub : (Finset.univ \ (Fimg ∪ BadC ∪ BadS)) ⊆ valid f := by
          intro x hx
          have hxn := (Finset.mem_sdiff.mp hx).2
          have hxf : x ∉ Fimg := fun h => hxn (Finset.mem_union_left _ (Finset.mem_union_left _ h))
          have hxc : x ∉ BadC := fun h => hxn (Finset.mem_union_left _ (Finset.mem_union_right _ h))
          have hxs : x ∉ BadS := fun h => hxn (Finset.mem_union_right _ h)
          have hxne : ∀ p : Fin i, x ≠ f p := fun p h => hxf (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, h.symm⟩)
          refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxf⟩, ?_, ?_⟩
          · intro p hp hc
            exact hxc (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr
              ⟨c.color (f p) x, hc, BalancedColoring.mem_colorNeighbors.mpr ⟨hxne p, rfl⟩⟩⟩)
          · intro p1 hp1 p2 hp2 hne heq
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact hxs (Finset.mem_biUnion.mpr ⟨(p1, p2),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2, hlt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne p1, hxne p2, heq⟩⟩)
            · exact hxs (Finset.mem_biUnion.mpr ⟨(p2, p1),
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp2, hp1, hgt⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxne p2, hxne p1, heq.symm⟩⟩)
        have hF_card : Fimg.card = i := by
          rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
        have hU_card : (usedCols f).card ≤ cumE C i := by
          calc _ ≤ Ei.attach.card := Finset.card_image_le
            _ = Ei.card := Finset.card_attach
            _ = cumE C i := hEi_card
        have hBC_card : BadC.card ≤ bdeg C i * cumE C i * t := by
          calc _ ≤ ∑ p ∈ P, ((usedCols f).biUnion (fun col => c.colorNeighbors (f p) col)).card := Finset.card_biUnion_le
            _ ≤ ∑ _p ∈ P, (cumE C i * t) := Finset.sum_le_sum fun p _ => by
                calc _ ≤ ∑ col ∈ usedCols f, (c.colorNeighbors (f p) col).card := Finset.card_biUnion_le
                  _ = (usedCols f).card * t := by simp [c.card_colorNeighbors]
                  _ ≤ cumE C i * t := Nat.mul_le_mul_right t hU_card
            _ = bdeg C i * cumE C i * t := by simp [hP_card, mul_assoc]
        have hBS_card : BadS.card ≤ PairP.sum (fun q => same c (f q.1) (f q.2)) := by
          calc _ ≤ ∑ q ∈ PairP, (Finset.univ.filter (fun x => x ≠ f q.1 ∧ x ≠ f q.2 ∧ c.color (f q.1) x = c.color (f q.2) x)).card :=
                Finset.card_biUnion_le
            _ = _ := Finset.sum_congr rfl fun _ _ => rfl
        have h1 := Finset.card_union_le (Fimg ∪ BadC) BadS
        have h2 := Finset.card_union_le Fimg BadC
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Fimg ∪ BadC ∪ BadS))
        rw [Finset.card_univ, Fintype.card_fin] at hsd
        have htot_le : (Fimg ∪ BadC ∪ BadS).card ≤
            i + bdeg C i * cumE C i * t + PairP.sum (fun q => same c (f q.1) (f q.2)) := by
          omega
        have hcard_le : n - (Fimg ∪ BadC ∪ BadS).card ≤ (valid f).card := by
          have := Finset.card_le_card hsub; omega
        zify at htot_le hcard_le
        have hsub_Z : ((n : ℤ) - ((Fimg ∪ BadC ∪ BadS).card : ℤ)) ≤ ((valid f).card : ℤ) := by
          have hle_n : (Fimg ∪ BadC ∪ BadS).card ≤ n := by omega
          zify [hle_n] at hcard_le; exact hcard_le
        linarith
      -- Every pair (f, x) with f ∈ rainSet i and x ∈ valid f yields a distinct element of rainSet (i+1)
      have hsum_valid_le : ∑ f ∈ rainSet i hi', (valid f).card ≤ (rainSet (i + 1) hi).card := by
        let extF (f : Fin i ↪ Fin n) (x : Fin n) (hx : x ∉ Finset.univ.image f) : Fin (i + 1) ↪ Fin n :=
          ⟨fun j => if h : j.val < i then f ⟨j.val, h⟩ else x, fun a b hab => by
            by_cases ha : a.val < i <;> by_cases hb : b.val < i
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact Fin.ext (congrArg (Fin.val : Fin i → ℕ) (f.injective hab))
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact (hx (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
            · simp only [ha, hb, ↓reduceDIte] at hab
              exact (hx (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
            · have := a.isLt; have := b.isLt; exact Fin.ext (by omega)⟩
        have hext_lt : ∀ (f : Fin i ↪ Fin n) (x : Fin n) (hx : x ∉ Finset.univ.image f) (j : Fin (i + 1)) (hj : j.val < i),
            extF f x hx j = f ⟨j.val, hj⟩ := fun _ _ _ _ hj => dif_pos hj
        have hext_ge : ∀ (f : Fin i ↪ Fin n) (x : Fin n) (hx : x ∉ Finset.univ.image f) (j : Fin (i + 1)) (hj : ¬ j.val < i),
            extF f x hx j = x := fun _ _ _ _ hj => dif_neg hj
        have hfin_eq_i : ∀ (j : Fin (i + 1)), ¬ j.val < i → j = ⟨i, Nat.lt_succ_self i⟩ := fun j hj =>
          Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.le_of_not_lt hj))
        let img (f : Fin i ↪ Fin n) : Finset (Fin (i + 1) ↪ Fin n) :=
          (valid f).attach.image (fun p => extF f p.1 (Finset.mem_sdiff.mp (Finset.mem_filter.mp p.2).1).2)
        have hsub_tot : (rainSet i hi').biUnion img ⊆ rainSet (i + 1) hi := by
          intro g hg
          rcases Finset.mem_biUnion.mp hg with ⟨f, hf, hgi⟩
          rcases Finset.mem_image.mp hgi with ⟨⟨x, hx⟩, _, rfl⟩
          have hxn : x ∉ Finset.univ.image f := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
          have hx_col := (Finset.mem_filter.mp hx).2.1
          have hx_pair := (Finset.mem_filter.mp hx).2.2
          have hrain_f := (Finset.mem_filter.mp hf).2
          have hcol_used : ∀ (a b : Fin i),
              C.Adj ⟨a.val, lt_of_lt_of_le a.isLt hi'⟩ ⟨b.val, lt_of_lt_of_le b.isLt hi'⟩ →
              c.color (f a) (f b) ∈ usedCols f := by
            intro a b hab
            let ea : Sym2 (Fin k) := s(⟨a.val, lt_of_lt_of_le a.isLt hi'⟩, ⟨b.val, lt_of_lt_of_le b.isLt hi'⟩)
            have hlt_i_e : ∀ w ∈ ea, w.val < i := fun w hw => by
              rcases Sym2.mem_iff.mp hw with rfl | rfl
              · exact a.isLt
              · exact b.isLt
            have hea : ea ∈ Ei := Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab, hlt_i_e⟩
            refine Finset.mem_image.mpr ⟨⟨ea, hea⟩, Finset.mem_attach _ _, ?_⟩
            have ho_ea : s(ea.out.1, ea.out.2) = ea := Quot.out_eq ea
            rcases Sym2.eq_iff.mp ho_ea with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · have ha1 : (⟨ea.out.1.val, (Finset.mem_filter.mp hea).2 _ (hmem1 ea)⟩ : Fin i) = a :=
                Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1)
              have hb1 : (⟨ea.out.2.val, (Finset.mem_filter.mp hea).2 _ (hmem2 ea)⟩ : Fin i) = b :=
                Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2)
              dsimp; rw [ha1, hb1]
            · have ha1 : (⟨ea.out.1.val, (Finset.mem_filter.mp hea).2 _ (hmem1 ea)⟩ : Fin i) = b :=
                Fin.ext (congrArg (Fin.val : Fin k → ℕ) h1)
              have hb1 : (⟨ea.out.2.val, (Finset.mem_filter.mp hea).2 _ (hmem2 ea)⟩ : Fin i) = a :=
                Fin.ext (congrArg (Fin.val : Fin k → ℕ) h2)
              dsimp; rw [ha1, hb1, c.symm]
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a b u v h1 h2 hc => ?_⟩
          by_cases ha : a.val < i <;> by_cases hb : b.val < i <;>
          by_cases hu : u.val < i <;> by_cases hv : v.val < i
          · rw [hext_lt f x hxn a ha, hext_lt f x hxn b hb, hext_lt f x hxn u hu, hext_lt f x hxn v hv] at hc
            have hs := hrain_f ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨u.val, hu⟩ ⟨v.val, hv⟩ h1 h2 hc
            rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (congrArg (Fin.val : Fin i → ℕ) e1), Fin.ext (congrArg (Fin.val : Fin i → ℕ) e2)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (congrArg (Fin.val : Fin i → ℕ) e1), Fin.ext (congrArg (Fin.val : Fin i → ℕ) e2)⟩)
          · have hveq := hfin_eq_i v hv
            have hup : (⟨u.val, hu⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h2.symm; subst hveq; exact this⟩
            rw [hext_lt f x hxn a ha, hext_lt f x hxn b hb, hext_lt f x hxn u hu, hext_ge f x hxn v hv] at hc
            exact (hx_col _ hup (hc ▸ hcol_used ⟨a.val, ha⟩ ⟨b.val, hb⟩ h1)).elim
          · have hueq := hfin_eq_i u hu
            have hvp : (⟨v.val, hv⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst hueq; exact h2⟩
            rw [hext_lt f x hxn a ha, hext_lt f x hxn b hb, hext_ge f x hxn u hu, hext_lt f x hxn v hv] at hc
            rw [c.symm x (f ⟨v.val, hv⟩)] at hc
            exact (hx_col _ hvp (hc ▸ hcol_used ⟨a.val, ha⟩ ⟨b.val, hb⟩ h1)).elim
          · have hueq := hfin_eq_i u hu; have hveq := hfin_eq_i v hv
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst hueq; subst hveq; exact h2)).elim
          · have hbeq := hfin_eq_i b hb
            have hap : (⟨a.val, ha⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h1.symm; subst hbeq; exact this⟩
            rw [hext_lt f x hxn a ha, hext_ge f x hxn b hb, hext_lt f x hxn u hu, hext_lt f x hxn v hv] at hc
            exact (hx_col _ hap (hc.symm ▸ hcol_used ⟨u.val, hu⟩ ⟨v.val, hv⟩ h2)).elim
          · have hbeq := hfin_eq_i b hb; have hveq := hfin_eq_i v hv
            have hap : (⟨a.val, ha⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h1.symm; subst hbeq; exact this⟩
            have hup : (⟨u.val, hu⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h2.symm; subst hveq; exact this⟩
            rw [hext_lt f x hxn a ha, hext_ge f x hxn b hb, hext_lt f x hxn u hu, hext_ge f x hxn v hv] at hc
            have h_au : (⟨a.val, ha⟩ : Fin i) = ⟨u.val, hu⟩ := by
              by_contra hne; exact hx_pair _ hap _ hup hne hc
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (congrArg (Fin.val : Fin i → ℕ) h_au), hbeq.trans hveq.symm⟩)
          · have hbeq := hfin_eq_i b hb; have hueq := hfin_eq_i u hu
            have hap : (⟨a.val, ha⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h1.symm; subst hbeq; exact this⟩
            have hvp : (⟨v.val, hv⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst hueq; exact h2⟩
            rw [hext_lt f x hxn a ha, hext_ge f x hxn b hb, hext_ge f x hxn u hu, hext_lt f x hxn v hv] at hc
            rw [c.symm x (f ⟨v.val, hv⟩)] at hc
            have h_av : (⟨a.val, ha⟩ : Fin i) = ⟨v.val, hv⟩ := by
              by_contra hne; exact hx_pair _ hap _ hvp hne hc
            exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (congrArg (Fin.val : Fin i → ℕ) h_av), hbeq.trans hueq.symm⟩)
          · have hueq := hfin_eq_i u hu; have hveq := hfin_eq_i v hv
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst hueq; subst hveq; exact h2)).elim
          · have haeq := hfin_eq_i a ha
            have hbp : (⟨b.val, hb⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst haeq; exact h1⟩
            rw [hext_ge f x hxn a ha, hext_lt f x hxn b hb, hext_lt f x hxn u hu, hext_lt f x hxn v hv] at hc
            rw [c.symm x (f ⟨b.val, hb⟩)] at hc
            exact (hx_col _ hbp (hc.symm ▸ hcol_used ⟨u.val, hu⟩ ⟨v.val, hv⟩ h2)).elim
          · have haeq := hfin_eq_i a ha; have hveq := hfin_eq_i v hv
            have hbp : (⟨b.val, hb⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst haeq; exact h1⟩
            have hup : (⟨u.val, hu⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have := h2.symm; subst hveq; exact this⟩
            rw [hext_ge f x hxn a ha, hext_lt f x hxn b hb, hext_lt f x hxn u hu, hext_ge f x hxn v hv] at hc
            rw [c.symm x (f ⟨b.val, hb⟩)] at hc
            have h_bu : (⟨b.val, hb⟩ : Fin i) = ⟨u.val, hu⟩ := by
              by_contra hne; exact hx_pair _ hbp _ hup hne hc
            exact Sym2.eq_iff.mpr (Or.inr ⟨haeq.trans hveq.symm, Fin.ext (congrArg (Fin.val : Fin i → ℕ) h_bu)⟩)
          · have haeq := hfin_eq_i a ha; have hueq := hfin_eq_i u hu
            have hbp : (⟨b.val, hb⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst haeq; exact h1⟩
            have hvp : (⟨v.val, hv⟩ : Fin i) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              subst hueq; exact h2⟩
            rw [hext_ge f x hxn a ha, hext_lt f x hxn b hb, hext_ge f x hxn u hu, hext_lt f x hxn v hv] at hc
            rw [c.symm x (f ⟨b.val, hb⟩), c.symm x (f ⟨v.val, hv⟩)] at hc
            have h_bv : (⟨b.val, hb⟩ : Fin i) = ⟨v.val, hv⟩ := by
              by_contra hne; exact hx_pair _ hbp _ hvp hne hc
            exact Sym2.eq_iff.mpr (Or.inl ⟨haeq.trans hueq.symm, Fin.ext (congrArg (Fin.val : Fin i → ℕ) h_bv)⟩)
          · have hueq := hfin_eq_i u hu; have hveq := hfin_eq_i v hv
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst hueq; subst hveq; exact h2)).elim
          · have haeq := hfin_eq_i a ha; have hbeq := hfin_eq_i b hb
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst haeq; subst hbeq; exact h1)).elim
          · have haeq := hfin_eq_i a ha; have hbeq := hfin_eq_i b hb
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst haeq; subst hbeq; exact h1)).elim
          · have haeq := hfin_eq_i a ha; have hbeq := hfin_eq_i b hb
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst haeq; subst hbeq; exact h1)).elim
          · have haeq := hfin_eq_i a ha; have hbeq := hfin_eq_i b hb
            exact (C.loopless.irrefl ⟨i, hi⟩ (by subst haeq; subst hbeq; exact h1)).elim
        calc ∑ f ∈ rainSet i hi', (valid f).card
            = ∑ f ∈ rainSet i hi', (img f).card := by
              refine Finset.sum_congr rfl fun f _ => ?_
              rw [Finset.card_image_of_injective]
              · simp
              · intro ⟨x1, hx1⟩ ⟨x2, hx2⟩ heq
                have h1n : x1 ∉ Finset.univ.image f := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2
                have h2n : x2 ∉ Finset.univ.image f := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
                have := congrFun (congrArg DFunLike.coe heq) ⟨i, Nat.lt_succ_self i⟩
                rw [hext_ge f x1 h1n _ (Nat.lt_irrefl i), hext_ge f x2 h2n _ (Nat.lt_irrefl i)] at this
                exact Subtype.ext this
          _ = ((rainSet i hi').biUnion img).card := by
              rw [Finset.card_biUnion]
              intro f1 _ f2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
              intro g h1 h2
              rcases Finset.mem_image.mp h1 with ⟨⟨x1, hx1⟩, _, e1⟩
              rcases Finset.mem_image.mp h2 with ⟨⟨x2, hx2⟩, _, e2⟩
              have h1n : x1 ∉ Finset.univ.image f1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2
              have h2n : x2 ∉ Finset.univ.image f2 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2
              apply hne; ext j
              have := congrFun (congrArg DFunLike.coe (e1.trans e2.symm)) ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
              rw [hext_lt f1 x1 h1n _ j.isLt, hext_lt f2 x2 h2n _ j.isLt] at this
              exact congrArg Fin.val this
          _ ≤ (rainSet (i + 1) hi).card := Finset.card_le_card hsub_tot
      -- Combine via induction hypothesis!
      have hfac_nn : (0 : ℤ) ≤ (n : ℤ) - i - bdeg C i * cumE C i * t := by
        have := hfac i hi; zify at this; linarith
      have hsum_Z : ((rainSet i hi').card : ℤ) * ((n : ℤ) - i - bdeg C i * cumE C i * t) -
          PairP.sum (fun q => ∑ f ∈ rainSet i hi', (same c (f q.1) (f q.2) : ℤ)) ≤
          ((rainSet (i + 1) hi).card : ℤ) := by
        have h1 : ∑ f ∈ rainSet i hi', (((n : ℤ) - i - bdeg C i * cumE C i * t) -
            PairP.sum (fun q => (same c (f q.1) (f q.2) : ℤ))) ≤
            ∑ f ∈ rainSet i hi', ((valid f).card : ℤ) := Finset.sum_le_sum hvalid_card_lb
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm] at h1
        have h2 : ∑ f ∈ rainSet i hi', ((valid f).card : ℤ) ≤ ((rainSet (i + 1) hi).card : ℤ) := by
          exact_mod_cast hsum_valid_le
        linarith
      have hpair_sum_ub : PairP.sum (fun q => ∑ f ∈ rainSet i hi', (same c (f q.1) (f q.2) : ℤ)) ≤
          (bdeg C i * (bdeg C i - 1) / 2 : ℤ) * (n.descFactorial i : ℤ) * ((t : ℤ) - 1) := by
        calc _ ≤ PairP.sum (fun q => ∑ f ∈ (Finset.univ : Finset (Fin i ↪ Fin n)), (same c (f q.1) (f q.2) : ℤ)) :=
              Finset.sum_le_sum fun q _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Int.natCast_nonneg _)
          _ = PairP.sum (fun _ => (n.descFactorial i : ℤ) * ((t : ℤ) - 1)) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hne : q.1 ≠ q.2 := ne_of_lt (Finset.mem_filter.mp hq).2.2.2
              have heq := hsum_same_emb q.1 q.2 hne
              have : (∑ f ∈ (Finset.univ : Finset (Fin i ↪ Fin n)), (same c (f q.1) (f q.2) : ℤ)) =
                  ((n.descFactorial i * (t - 1) : ℕ) : ℤ) := by exact_mod_cast heq
              push_cast [ht] at this; exact this
          _ = (PairP.card : ℤ) * ((n.descFactorial i : ℤ) * ((t : ℤ) - 1)) := by simp
          _ = (bdeg C i * (bdeg C i - 1) / 2 : ℤ) * (n.descFactorial i : ℤ) * ((t : ℤ) - 1) := by
              have hcast : (PairP.card : ℤ) = (bdeg C i * (bdeg C i - 1) / 2 : ℤ) := by
                have hd : 2 ∣ bdeg C i * (bdeg C i - 1) := by
                  rcases Nat.even_or_odd (bdeg C i) with ⟨r, hr⟩ | ⟨r, hr⟩
                  · exact ⟨r * (bdeg C i - 1), by rw [hr]; ring⟩
                  · exact ⟨bdeg C i * r, by rw [hr, show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
                have hnat : 2 * PairP.card = bdeg C i * (bdeg C i - 1) := by
                  rw [hPairP_card]; exact Nat.mul_div_cancel' hd
                have hint : (2 : ℤ) * PairP.card = (bdeg C i : ℤ) * ((bdeg C i : ℤ) - 1) := by
                  by_cases h0 : bdeg C i = 0
                  · rw [h0] at hnat ⊢; simp at hnat ⊢; exact hnat
                  · have h1 : 1 ≤ bdeg C i := by omega
                    have := congrArg (Nat.cast : ℕ → ℤ) hnat
                    push_cast [h1] at this; exact this
                omega
              rw [hcast]; ring
      have hmul_ih : peelLB n t C i * ((n : ℤ) - i - bdeg C i * cumE C i * t) ≤
          ((rainSet i hi').card : ℤ) * ((n : ℤ) - i - bdeg C i * cumE C i * t) :=
        mul_le_mul_of_nonneg_right hprev hfac_nn
      dsimp only [peelLB]; linarith
  have hrc : 0 < (rainSet k (le_refl k)).card := by
    have := hbound k (le_refl k)
    omega
  rcases Finset.card_pos.mp hrc with ⟨f, hf⟩
  refine ⟨f, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  exact (Finset.mem_filter.mp hf).2 u1 v1 u2 v2 h1 h2 hc

/-! ### 9. Weapon 5: Universal Tutte–Berge Engine (`K_{2,r}` & Book `B_r`) -/

/-- Exact average non-loop pair count identity (3-line corollary of `sum_same_eq`!):
`∑ u, ∑ v ≠ u, nonloop c u v = n * (n - 1) * (m - 1) * t`. -/
theorem sum_nonloop_eq {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) :
    ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card =
    n * (n - 1) * (m - 1) * t := by
  have htot : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card +
      same c u v = n - 2 := by
    intro u v hv
    have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
    unfold same
    rw [← Finset.card_union_of_disjoint]
    · have : (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)) ∪
             (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w)) =
             (Finset.univ.erase u).erase v := by
        ext w; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
        by_cases h1 : c.color u w = c.color v w <;> simp [h1] <;> tauto
      rw [this, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvu, Finset.mem_univ v⟩),
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      omega
    · rw [Finset.disjoint_left]; intro w h1 h2
      simp only [mem_filter, mem_univ, true_and] at h1 h2
      exact h1.2.2 h2.2.2
  have hsum : ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card +
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, same c u v = n * (n - 1) * (n - 2) := by
    simp_rw [← Finset.sum_add_distrib]
    calc ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
          ((Finset.univ.filter (fun w : Fin n => w ≠ u ∧ w ≠ v ∧ c.color u w ≠ c.color v w)).card + same c u v)
        = ∑ u : Fin n, ∑ _v ∈ Finset.univ.erase u, (n - 2) :=
          Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl (htot u)
      _ = n * (n - 1) * (n - 2) := by simp [Finset.sum_const, Finset.card_erase_of_mem, mul_assoc]
  rw [sum_same_eq c] at hsum
  have hsub : (n - 2) - (t - 1) = (m - 1) * t := by
    by_cases ht0 : t = 0
    · subst ht0; subst hn; simp
    · by_cases hm0 : m = 0
      · subst hm0; subst hn; simp at ht0 ⊢
      · have h1 : 1 ≤ m := by omega
        have h2 : 1 ≤ t := by omega
        have hmt : t ≤ m * t := Nat.le_mul_of_pos_left t h1
        have hle_sub : t - 1 ≤ n - 2 := by omega
        have hn2 : 2 ≤ n := by omega
        zify [h1, h2, hn2, hle_sub]
        have hnZ : (n : ℤ) = (m : ℤ) * t + 1 := by exact_mod_cast hn
        rw [hnZ]; ring
  calc _ = n * (n - 1) * (n - 2) - n * (n - 1) * (t - 1) := by omega
    _ = n * (n - 1) * ((n - 2) - (t - 1)) := by rw [← mul_tsub]
    _ = n * (n - 1) * ((m - 1) * t) := by rw [hsub]
    _ = n * (n - 1) * (m - 1) * t := by ring

/-- **Weapon 5 (Weighted Tutte–Berge Upper Bound)**:
Given a Tutte–Berge witness `(S, comps)` of a graph `H` with `ν(H) ≤ k`
(`S.card + ∑ C ∈ comps, C.card / 2 ≤ k`), any symmetric non-loop weight `w` supported on `H`
with vertex degree sum `≤ 2 * t` satisfies `∑ a, ∑ b ≠ a, w a b ≤ 6 * k * t`. -/
theorem tutte_berge_weighted_le {m k t : ℕ}
    (w : Fin m → Fin m → ℕ)
    (hsym : ∀ a b, w a b = w b a)
    (hdeg : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤ 2 * t)
    (S : Finset (Fin m))
    (comps : Finset (Finset (Fin m)))
    (hdisj : (comps : Set (Finset (Fin m))).PairwiseDisjoint id)
    (hno_cross : ∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S → w a b ≠ 0 →
      ∃ C ∈ comps, a ∈ C ∧ b ∈ C)
    (htb : S.card + ∑ C ∈ comps, C.card / 2 ≤ k) :
    ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤ 6 * k * t := by
  -- Every ordered pair (a, b) with w a b ≠ 0 either hits S or lies inside a component C ∈ comps
  have hsplit : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b ≤
      2 * ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
      ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
    have h1 : ∀ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b ≤
        2 * ∑ b ∈ Finset.univ.erase a, w a b := fun _ _ => by omega
    have h2 : ∑ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b ≤
        ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
        ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
      have hterm : ∀ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b =
          ∑ b ∈ S, w a b + ∑ b ∈ (Finset.univ \ S).erase a, w a b := by
        intro a ha
        have haS : a ∉ S := (Finset.mem_sdiff.mp ha).2
        have hun : Finset.univ.erase a = S ∪ (Finset.univ \ S).erase a := by
          ext b; simp only [mem_union, mem_erase, mem_univ, and_true, mem_sdiff, true_and]
          by_cases hba : b = a
          · subst hba; simp [haS]
          · by_cases hbS : b ∈ S <;> simp [hba, hbS]
        have hd : Disjoint S ((Finset.univ \ S).erase a) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb2).2).2 hb1
        rw [hun, Finset.sum_union hd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      refine Nat.add_le_add ?_ ?_
      · rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun b hb => ?_
        calc ∑ a ∈ Finset.univ \ S, w a b
            = ∑ a ∈ Finset.univ \ S, w b a := Finset.sum_congr rfl fun a _ => hsym a b
          _ ≤ ∑ a ∈ Finset.univ.erase b, w b a := Finset.sum_le_sum_of_subset fun a ha =>
              Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb), Finset.mem_univ a⟩
      · have hsub_comp : ∑ a ∈ Finset.univ \ S, ∑ b ∈ (Finset.univ \ S).erase a, w a b ≤
            ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
          calc ∑ a ∈ Finset.univ \ S, ∑ b ∈ (Finset.univ \ S).erase a, w a b
              ≤ ∑ a ∈ Finset.univ \ S, ∑ C ∈ comps, if a ∈ C then ∑ b ∈ C.erase a, w a b else 0 := by
                  refine Finset.sum_le_sum fun a ha => ?_
                  by_cases hex : ∃ C0 ∈ comps, a ∈ C0
                  · rcases hex with ⟨C0, hC0, haC0⟩
                    have huniq : ∀ C ∈ comps, C ≠ C0 → a ∉ C := fun C hC hne haC =>
                      Finset.disjoint_left.mp (hdisj hC hC0 hne) haC haC0
                    have hsum_eq : ∑ C ∈ comps, (if a ∈ C then ∑ b ∈ C.erase a, w a b else 0) =
                        ∑ b ∈ C0.erase a, w a b := by
                      rw [Finset.sum_eq_single C0]
                      · simp [haC0]
                      · intro C hC hne; simp [huniq C hC hne]
                      · intro h; exact (h hC0).elim
                    rw [hsum_eq]
                    have hsub_b : ((Finset.univ \ S).erase a).filter (fun b => w a b ≠ 0) ⊆ C0.erase a := by
                      intro b hb
                      have hba := (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).1
                      have hbS := (Finset.mem_sdiff.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hb).1).2).2
                      have hne0 := (Finset.mem_filter.mp hb).2
                      rcases hno_cross a b hba.symm (Finset.mem_sdiff.mp ha).2 hbS hne0 with ⟨C1, hC1, haC1, hbC1⟩
                      have hCeq : C1 = C0 := by by_contra hne; exact huniq C1 hC1 hne haC1
                      exact Finset.mem_erase.mpr ⟨hba, hCeq ▸ hbC1⟩
                    calc ∑ b ∈ (Finset.univ \ S).erase a, w a b
                        = ∑ b ∈ ((Finset.univ \ S).erase a).filter (fun b => w a b ≠ 0), w a b := by
                            symm; exact Finset.sum_subset (Finset.filter_subset _ _) (fun b hb1 hb2 => by
                              simp only [mem_filter, hb1, true_and, not_not] at hb2; exact hb2)
                      _ ≤ ∑ b ∈ C0.erase a, w a b := Finset.sum_le_sum_of_subset hsub_b
                  · push Not at hex
                    have hz : ∀ b ∈ (Finset.univ \ S).erase a, w a b = 0 := fun b hb => by
                      by_contra hne0
                      rcases hno_cross a b (Finset.mem_erase.mp hb).1.symm
                        (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2 hne0
                        with ⟨C1, hC1, haC1, _⟩
                      exact hex C1 hC1 haC1
                    rw [Finset.sum_eq_zero hz]; exact Nat.zero_le _
            _ = ∑ C ∈ comps, ∑ a ∈ Finset.univ \ S, if a ∈ C then ∑ b ∈ C.erase a, w a b else 0 :=
                  Finset.sum_comm
            _ ≤ ∑ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b := by
                  refine Finset.sum_le_sum fun C _ => ?_
                  rw [← Finset.sum_filter]
                  exact Finset.sum_le_sum_of_subset fun a ha => (Finset.mem_filter.mp ha).2
        exact hsub_comp
    have hsplit_all : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w a b =
        ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b +
        ∑ a ∈ Finset.univ \ S, ∑ b ∈ Finset.univ.erase a, w a b := by
      rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    omega
  have hS_ub : ∑ a ∈ S, ∑ b ∈ Finset.univ.erase a, w a b ≤ S.card * (2 * t) := by
    calc _ ≤ ∑ _a ∈ S, (2 * t) := Finset.sum_le_sum fun a _ => hdeg a
      _ = S.card * (2 * t) := by simp
  have hC_ub : ∀ C ∈ comps, ∑ a ∈ C, ∑ b ∈ C.erase a, w a b ≤ 6 * (C.card / 2) * t := by
    intro C _
    have hcard_le : C.card ≤ 3 * (C.card / 2) ∨ C.card ≤ 1 := by omega
    rcases hcard_le with h3 | h1
    · calc _ ≤ ∑ a ∈ C, ∑ b ∈ Finset.univ.erase a, w a b :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum_of_subset (fun b hb => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hb).1, Finset.mem_univ b⟩)
        _ ≤ ∑ _a ∈ C, (2 * t) := Finset.sum_le_sum fun a _ => hdeg a
        _ = C.card * (2 * t) := by simp
        _ ≤ (3 * (C.card / 2)) * (2 * t) := Nat.mul_le_mul_right _ h3
        _ = 6 * (C.card / 2) * t := by ring
    · have hz : ∀ a ∈ C, ∑ b ∈ C.erase a, w a b = 0 := fun a ha => by
        have hemp : C.erase a = ∅ := Finset.card_eq_zero.mp (by rw [Finset.card_erase_of_mem ha]; omega)
        simp [hemp]
      rw [Finset.sum_eq_zero hz]; exact Nat.zero_le _
  calc _ ≤ 2 * (S.card * (2 * t)) + ∑ C ∈ comps, (6 * (C.card / 2) * t) := by
        exact le_trans hsplit (Nat.add_le_add (Nat.mul_le_mul_left 2 hS_ub) (Finset.sum_le_sum hC_ub))
    _ ≤ 6 * S.card * t + 6 * (∑ C ∈ comps, C.card / 2) * t := by
        have h1 : 2 * (S.card * (2 * t)) ≤ 6 * S.card * t := by nlinarith
        have h2 : ∑ C ∈ comps, 6 * (C.card / 2) * t = 6 * (∑ C ∈ comps, C.card / 2) * t := by
          rw [Finset.mul_sum, Finset.sum_mul]
        omega
    _ = 6 * (S.card + ∑ C ∈ comps, C.card / 2) * t := by ring
    _ ≤ 6 * k * t := by nlinarith

/-! ### 10. Weapon 6b Round-1: `r K_3` for ALL `r ≥ 9, m ≥ 4r, t ≥ max 27 (6r - 7)` -/

/-- Exact arithmetic contradiction behind the "pick `A_2` first" 1-to-2 swap proof for `r K_3`. -/
lemma rK3_round1_arith {r m t s : ℕ}
    (hr : 9 ≤ r) (hm : 4 * r ≤ m) (ht : max 27 (6 * r - 7) ≤ t)
    (hs1 : 1 ≤ s) (hsr : s < r) :
    s * max ((m * t + 1) * (m - 3 * s)) (12 * (m * t + 1) + 36 * (m - 3 * s)) <
    ((m * t + 1) - 9 * s) * (m - 3 * s) * (m - 3 * s - 1) := by
  have hm0_ge : r + 3 ≤ m - 3 * s := by omega
  have h12_le_m0 : 12 ≤ m - 3 * s := by omega
  set m0 := m - 3 * s
  set n := m * t + 1
  have hn_ge : 4 * r * t + 1 ≤ n := by have := Nat.mul_le_mul_right t hm; omega
  have h9s_le : 9 * s ≤ n := by have : 27 ≤ t := le_trans (le_max_left _ _) ht; nlinarith
  have hmax_eq : max (n * m0) (12 * n + 36 * m0) = n * m0 ∨
      max (n * m0) (12 * n + 36 * m0) = 12 * n + 36 * m0 := max_choice _ _
  -- Check both branches directly!
  have hbranchA : s * (n * m0) < (n - 9 * s) * m0 * (m0 - 1) := by
    -- Cancel m0 > 0: need s * n < (n - 9 * s) * (m0 - 1)
    -- <=> 9 * s * (m0 - 1) < n * (m0 - 1 - s)
    -- Since m0 - 1 - s >= 3 (as m0 >= r + 3 and s <= r - 1), and m0 - 1 <= m:
    have hdiff : 3 ≤ m0 - 1 - s := by omega
    have h1 : 9 * s * (m0 - 1) < n * 3 := by
      have ht_ge : 6 * r - 7 ≤ t := le_trans (le_max_right _ _) ht
      have hm0_le : m0 ≤ m := Nat.sub_le _ _
      have hmt : m * (6 * r - 7) ≤ m * t := Nat.mul_le_mul_left m ht_ge
      have h3s : 3 * s < 6 * r - 7 := by omega
      have h3sm : 3 * s * (m0 - 1) ≤ 3 * s * m := Nat.mul_le_mul_left _ (by omega)
      have hlt_mt : 3 * s * m < m * (6 * r - 7) := by
        rw [mul_comm (3 * s) m]; exact Nat.mul_lt_mul_of_pos_left h3s (by omega)
      have hlt_final : 3 * s * (m0 - 1) < m * t := lt_of_le_of_lt h3sm (lt_of_lt_of_le hlt_mt hmt)
      have h9 : 9 * s * (m0 - 1) = 3 * (3 * s * (m0 - 1)) := by ring
      have h3n : n * 3 = 3 * (m * t) + 3 := by change (m * t + 1) * 3 = _; ring
      omega
    have h2 : n * 3 ≤ n * (m0 - 1 - s) := Nat.mul_le_mul_left n hdiff
    have hm0_pos : 0 < m0 := by omega
    have hcore : s * n < (n - 9 * s) * (m0 - 1) := by
      zify [h9s_le, (show 1 ≤ m0 by omega), (show s ≤ m0 - 1 by omega)] at h1 h2 ⊢
      nlinarith
    calc s * (n * m0) = (s * n) * m0 := by ring
      _ < ((n - 9 * s) * (m0 - 1)) * m0 := Nat.mul_lt_mul_of_pos_right hcore hm0_pos
      _ = (n - 9 * s) * m0 * (m0 - 1) := by ring
  have hbranchB : s * (12 * n + 36 * m0) < (n - 9 * s) * m0 * (m0 - 1) := by
    -- Since m0 >= 12, m0 >= 12 => 12 * n <= n * m0.
    -- Better: check (n - 9*s)*m0*(m0 - 1) - s*(12*n + 36*m0) directly for r >= 9, m0 >= 12!
    -- At m0 = 12 (worst case r = 9, s = 8): m0*(m0-1) = 132, 12*s = 96, gap = 36*n!
    -- And 9*s*132 + 36*s*12 = 15336 vs 36*n; with t >= 27, m >= 36, n >= 973 => 36*973 = 35028 > 15336!
    have ht_ge27 : 27 ≤ t := le_trans (le_max_left _ _) ht
    have ht_ge6r : 6 * r - 7 ≤ t := le_trans (le_max_right _ _) ht
    zify [h9s_le, (show 1 ≤ m0 by omega)]
    have hm0Z : (12 : ℤ) ≤ m0 := by exact_mod_cast h12_le_m0
    have hrZ : (9 : ℤ) ≤ r := by exact_mod_cast hr
    have hs1Z : (1 : ℤ) ≤ s := by exact_mod_cast hs1
    have hsrZ : (s : ℤ) ≤ r - 1 := by omega
    have hm0rZ : (r : ℤ) + 3 ≤ m0 := by exact_mod_cast hm0_ge
    have hnZ : 4 * (r : ℤ) * t + 1 ≤ n := by exact_mod_cast hn_ge
    have ht27Z : (27 : ℤ) ≤ t := by exact_mod_cast ht_ge27
    have ht6Z : 6 * (r : ℤ) - 7 ≤ t := by omega
    -- Factor: n * (m0*(m0 - 1) - 12*s) - 9*s*m0*(m0 - 1) - 36*s*m0
    -- Notice: m0*(m0 - 1) >= m0 * (s + 3) = m0*s + 3*m0 >= 12*s + 3*m0!
    -- So m0*(m0 - 1) - 12*s >= 3*m0!
    -- And 9*s*m0*(m0 - 1) + 36*s*m0 = 9*s*m0*(m0 + 3)!
    -- Compare 3*m0*n vs 9*s*m0*(m0 + 3) <=> n vs 3*s*(m0 + 3) = 3*s*m0 + 9*s!
    -- Since s*m0 <= s*(m - 3*s) <= (r-1)*(m - 3*(r-1)): wait, m0 could be large (up to m - 3)!
    -- Even better: for ANY m0 >= 12,
    --   m0*(m0 - 1) - 12*s >= (1/4) * m0 * (m0 + 3)? Check at m0 = 12, s = 8: 132 - 96 = 36, (1/4)*12*15 = 45 (almost: 1/5 * 180 = 36!).
    -- Exact! At m0 >= s + 4 and m0 >= 12:
    --   LHS = 5*(m0*(m0 - 1) - 12*s) = 5*m0^2 - 5*m0 - 60*s
    --   Since s <= m0 - 4: >= 5*m0^2 - 5*m0 - 60*(m0 - 4) = 5*m0^2 - 65*m0 + 240
    --   Compare with m0*(m0 + 3) = m0^2 + 3*m0:
    --   diff = 4*m0^2 - 68*m0 + 240 = 4*(m0 - 5)*(m0 - 12) >= 0 FOR ALL m0 >= 12!!
    have hkey : (m0 : ℤ) * (m0 + 3) ≤ 5 * ((m0 : ℤ) * (m0 - 1) - 12 * s) := by
      have hs_m0 : (s : ℤ) ≤ m0 - 4 := by linarith
      nlinarith
    have hcoef_pos : 0 < (m0 : ℤ) * (m0 + 3) := by nlinarith
    have hn_big : 45 * (s : ℤ) < n := by nlinarith
    nlinarith
  rcases hmax_eq with hA | hB
  · rw [hA]; exact hbranchA
  · rw [hB]; exact hbranchB

/-! ### 11. Breakthrough 1: 6-Line Reverse-Markov Long-Ear Theorem -/

/-- Number of vertices `x ∉ {a, v}` forming a rainbow cherry `(a, x, v)` with both edge colors in `U`. -/
def rainbowCherriesInSet {n m t : ℕ} (c : BalancedColoring n m t)
    (U : Finset (Fin m)) (a v : Fin n) : ℕ :=
  (Finset.univ.filter (fun x : Fin n =>
    x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x)).card

/-- **Exact Reverse-Markov Sum Identity**:
For any fixed vertex `a` and color subset `U`,
`∑ v ≠ a, rainbowCherriesInSet c U a v = |U| * (|U| - 1) * t ^ 2`. -/
theorem sum_rainbow_cherries_in_set_eq {n m t : ℕ} (c : BalancedColoring n m t)
    (U : Finset (Fin m)) (a : Fin n) :
    ∑ v ∈ Finset.univ.erase a, rainbowCherriesInSet c U a v =
      U.card * (U.card - 1) * t ^ 2 := by
  let NU : Finset (Fin n) := U.biUnion (fun col => c.colorNeighbors a col)
  have hNU_card : NU.card = U.card * t := by
    rw [Finset.card_biUnion]
    · simp [c.card_colorNeighbors]
    · intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
  have hswap : ∑ v ∈ Finset.univ.erase a, rainbowCherriesInSet c U a v =
      ∑ x ∈ NU, ((Finset.univ.erase a).filter (fun v =>
        x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x)).card := by
    unfold rainbowCherriesInSet
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    symm
    refine Finset.sum_subset (Finset.subset_univ NU) fun x _ hx => ?_
    refine Finset.sum_eq_zero fun v _ => ?_
    have : ¬ (x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x) := by
      rintro ⟨hxa, _, hcax, _, _⟩
      exact hx (Finset.mem_biUnion.mpr ⟨c.color a x, hcax,
        BalancedColoring.mem_colorNeighbors.mpr ⟨hxa, rfl⟩⟩)
    simp [this]
  rw [hswap]
  have hinner : ∀ x ∈ NU,
      ((Finset.univ.erase a).filter (fun v =>
        x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x)).card =
      (U.card - 1) * t := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨col0, hcol0, hx_nb⟩
    rcases BalancedColoring.mem_colorNeighbors.mp hx_nb with ⟨hxa, hcax⟩
    let Sx : Finset (Fin n) := (U.erase col0).biUnion (fun col' => c.colorNeighbors x col')
    have hset_eq : (Finset.univ.erase a).filter (fun v =>
        x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x) = Sx := by
      ext v
      simp only [Sx, mem_filter, mem_erase, mem_univ, and_true, mem_biUnion,
        BalancedColoring.mem_colorNeighbors, hcax, c.symm v x]
      constructor
      · rintro ⟨_, _, hxv, _, hcU, hne⟩
        exact ⟨c.color x v, ⟨hne.symm, hcU⟩, hxv.symm, rfl⟩
      · rintro ⟨col', ⟨hcol'_ne, hcol'_U⟩, hvx, hcxv⟩
        have hva : v ≠ a := by
          intro h; subst v; rw [c.symm x a, hcax] at hcxv; exact hcol'_ne hcxv.symm
        exact ⟨hva, hxa, hvx.symm, hcol0, hcxv ▸ hcol'_U, hcxv ▸ hcol'_ne.symm⟩
    rw [hset_eq, Finset.card_biUnion]
    · simp [c.card_colorNeighbors, Finset.card_erase_of_mem hcol0]
    · intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro v h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, hNU_card]
  ring

/-- Pointwise upper bound `rainbowCherriesInSet c U a v ≤ |U| * t`. -/
lemma rainbowCherriesInSet_le {n m t : ℕ} (c : BalancedColoring n m t)
    (U : Finset (Fin m)) (a v : Fin n) :
    rainbowCherriesInSet c U a v ≤ U.card * t := by
  let NU : Finset (Fin n) := U.biUnion (fun col => c.colorNeighbors a col)
  have hsub : Finset.univ.filter (fun x : Fin n =>
      x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x) ⊆ NU := by
    intro x hx
    rcases (Finset.mem_filter.mp hx).2 with ⟨hxa, _, hcax, _, _⟩
    exact Finset.mem_biUnion.mpr ⟨c.color a x, hcax,
      BalancedColoring.mem_colorNeighbors.mpr ⟨hxa, rfl⟩⟩
  calc rainbowCherriesInSet c U a v ≤ NU.card := Finset.card_le_card hsub
    _ ≤ ∑ col ∈ U, (c.colorNeighbors a col).card := Finset.card_biUnion_le
    _ = U.card * t := by simp [c.card_colorNeighbors]

private lemma reverse_markov_arith {m e u t : ℕ}
    (he : 3 ≤ e) (hm : 2 * e - 2 ≤ m) (hu : m - (e - 3) ≤ u) (hu_le : u ≤ m)
    (ht : max 1 (2 * e - 4) ≤ t) :
    u * (m - u + 1) * t ^ 2 < (u * t - (e - 1)) * ((u - 2) * t - (e - 2)) := by
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * e - 4 ≤ t := le_trans (le_max_right _ _) ht
  have hm_ge : 4 ≤ m := by omega
  have he_le_u : e + 1 ≤ u := by omega
  have hu2 : 2 ≤ u := by omega
  have hsub1 : e - 1 ≤ u * t :=
    calc e - 1 ≤ u := by omega
      _ = u * 1 := (mul_one u).symm
      _ ≤ u * t := Nat.mul_le_mul_left u ht1
  have hsub2 : e - 2 ≤ (u - 2) * t :=
    calc e - 2 ≤ u - 2 := by omega
      _ = (u - 2) * 1 := (mul_one (u - 2)).symm
      _ ≤ (u - 2) * t := Nat.mul_le_mul_left (u - 2) ht1
  zify [hsub1, hsub2, hu2, hu_le, (show 1 ≤ e by omega), (show 2 ≤ e by omega)]
  have heZ : (3 : ℤ) ≤ e := by exact_mod_cast he
  have hmZ : 2 * (e : ℤ) - 2 ≤ m := by
    have : ((2 * e - 2 : ℕ) : ℤ) ≤ m := by exact_mod_cast hm
    push_cast [(show 2 ≤ 2 * e by omega)] at this; exact this
  have huZ : (m : ℤ) - (e : ℤ) + 3 ≤ u := by
    have : ((m - (e - 3) : ℕ) : ℤ) ≤ u := by exact_mod_cast hu
    push_cast [(show e - 3 ≤ m by omega), (show 3 ≤ e by omega)] at this; linarith
  have huleZ : (u : ℤ) ≤ m := by exact_mod_cast hu_le
  have htZ : 2 * (e : ℤ) - 4 ≤ t := by
    have : ((2 * e - 4 : ℕ) : ℤ) ≤ t := by exact_mod_cast ht2
    push_cast [(show 4 ≤ 2 * e by omega)] at this; exact this
  let D : ℤ → ℤ → ℤ → ℤ := fun m' u' t' =>
    (u' * t' - ((e : ℤ) - 1)) * ((u' - 2) * t' - ((e : ℤ) - 2)) - u' * (m' - u' + 1) * t' ^ 2
  have hmono_u : D m ((m : ℤ) - e + 3) t ≤ D m u t := by
    have hdiff : D m u t - D m ((m : ℤ) - e + 3) t =
        ((u : ℤ) - ((m : ℤ) - e + 3)) *
          ((2 * (u : ℤ) + 2 * ((m : ℤ) - e + 3) - m - 3) * t ^ 2 - (2 * e - 3) * t) := by
      dsimp [D]; ring
    have hcoef_nn : (0 : ℤ) ≤
        (2 * (u : ℤ) + 2 * ((m : ℤ) - e + 3) - m - 3) * t ^ 2 - (2 * e - 3) * t := by
      have h1 : 2 * (e : ℤ) + 3 ≤ 2 * (u : ℤ) + 2 * ((m : ℤ) - e + 3) - m - 3 := by linarith
      have ht2Z : (2 : ℤ) ≤ t := by linarith
      nlinarith
    have hmul_nn : (0 : ℤ) ≤ D m u t - D m ((m : ℤ) - e + 3) t := by
      rw [hdiff]; exact mul_nonneg (by linarith) hcoef_nn
    linarith
  have hmono_m : D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t ≤ D m ((m : ℤ) - e + 3) t := by
    have hdiff : D m ((m : ℤ) - e + 3) t - D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t =
        ((m : ℤ) - (2 * e - 2)) *
          (((m : ℤ) - (2 * e - 2) + e + 2) * t ^ 2 - (2 * e - 3) * t) := by
      dsimp [D]; ring
    have hmul_nn : (0 : ℤ) ≤ D m ((m : ℤ) - e + 3) t - D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t := by
      rw [hdiff]
      have ht2Z : (2 : ℤ) ≤ t := by linarith
      exact mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hmono_t : D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) (2 * (e : ℤ) - 4) ≤
      D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t := by
    have hdiff : D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t -
        D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) (2 * (e : ℤ) - 4) =
        ((t : ℤ) - (2 * e - 4)) * (((e : ℤ) + 1) * t + (e - 3)) := by
      dsimp [D]; ring
    have hmul_nn : (0 : ℤ) ≤ D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) t -
        D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) (2 * (e : ℤ) - 4) := by
      rw [hdiff]; exact mul_nonneg (by linarith) (by nlinarith)
    linarith
  have hbase : 0 < D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) (2 * (e : ℤ) - 4) := by
    have hfact : D (2 * (e : ℤ) - 2) ((e : ℤ) + 1) (2 * (e : ℤ) - 4) =
        ((e : ℤ) - 2) * (3 * (e : ℤ) - 7) := by dsimp [D]; ring
    rw [hfact]; nlinarith
  have : 0 < D m u t := by linarith
  dsimp [D] at this
  linarith

/-- **Breakthrough 1 (6-Line Reverse-Markov Ear-Closing Lemma)**:
With NO `B_α`, NO `α`, NO `η`, and NO minimum-degree reservation, whenever `m ≥ 2e - 2`,
`t ≥ max 1 (2e - 4)`, at least `m - (e - 3)` unused colors remain in `U`, and at most
`e - 2` vertices are used in `Vused` (containing `a`), there exists a fresh pair `(v, x)`
closing any ear of length `≥ 3` between `last` and `a` with 3 fresh distinct colors in `U`. -/
theorem exists_good_closing_vertex_of_reverse_markov {n m t e : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (he : 3 ≤ e)
    (hm : 2 * e - 2 ≤ m) (ht : max 1 (2 * e - 4) ≤ t)
    (U : Finset (Fin m)) (hU : m - (e - 3) ≤ U.card)
    (Vused : Finset (Fin n)) (hV : Vused.card ≤ e - 2)
    (a last : Fin n) (ha : a ∈ Vused) :
    ∃ v x : Fin n,
      v ∉ Vused ∧ x ∉ Vused ∧ x ≠ v ∧
      c.color last v ∈ U ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧
      c.color last v ≠ c.color a x ∧ c.color last v ≠ c.color v x ∧
      c.color a x ≠ c.color v x := by
  have hU_le : U.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ U
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht2 : 2 * e - 4 ≤ t := le_trans (le_max_right _ _) ht
  have hu_ge : e + 1 ≤ U.card := by omega
  have he_le_ut : e - 1 ≤ U.card * t :=
    calc e - 1 ≤ U.card := by omega
      _ = U.card * 1 := (mul_one U.card).symm
      _ ≤ U.card * t := Nat.mul_le_mul_left U.card ht1
  have he_le_u2t : e - 2 ≤ (U.card - 2) * t :=
    calc e - 2 ≤ U.card - 2 := by omega
      _ = (U.card - 2) * 1 := (mul_one (U.card - 2)).symm
      _ ≤ (U.card - 2) * t := Nat.mul_le_mul_left (U.card - 2) ht1
  let B : Finset (Fin n) :=
    (Finset.univ.erase a).filter (fun v => rainbowCherriesInSet c U a v < 2 * t + e - 1)
  have hB_markov : B.card * ((U.card - 2) * t - (e - 2)) ≤ U.card * (m - U.card + 1) * t ^ 2 := by
    have hpt : ∀ v ∈ B, (U.card - 2) * t - (e - 2) ≤ U.card * t - rainbowCherriesInSet c U a v := by
      intro v hv
      have hlt : rainbowCherriesInSet c U a v < 2 * t + e - 1 := (Finset.mem_filter.mp hv).2
      have hU2 : (U.card - 2) * t + 2 * t = U.card * t := by
        rw [← add_mul, Nat.sub_add_cancel (by omega : 2 ≤ U.card)]
      omega
    have hsum_le : ∑ v ∈ Finset.univ.erase a, (U.card * t - rainbowCherriesInSet c U a v) =
        U.card * (m - U.card + 1) * t ^ 2 := by
      have hadd : ∑ v ∈ Finset.univ.erase a, (U.card * t - rainbowCherriesInSet c U a v) +
          ∑ v ∈ Finset.univ.erase a, rainbowCherriesInSet c U a v =
          (n - 1) * (U.card * t) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ v ∈ Finset.univ.erase a,
              ((U.card * t - rainbowCherriesInSet c U a v) + rainbowCherriesInSet c U a v)
            = ∑ _v ∈ Finset.univ.erase a, (U.card * t) :=
              Finset.sum_congr rfl fun v _ => Nat.sub_add_cancel (rainbowCherriesInSet_le c U a v)
          _ = (n - 1) * (U.card * t) := by simp [Finset.card_erase_of_mem]
      rw [sum_rainbow_cherries_in_set_eq c U a] at hadd
      have hn1 : n - 1 = m * t := by omega
      rw [hn1] at hadd
      have hmul_le : U.card * (U.card - 1) * t ^ 2 ≤ m * t * (U.card * t) := by
        have h1 : U.card - 1 ≤ m := by omega
        calc U.card * (U.card - 1) * t ^ 2 = (U.card - 1) * (U.card * t ^ 2) := by ring
          _ ≤ m * (U.card * t ^ 2) := Nat.mul_le_mul_right _ h1
          _ = m * t * (U.card * t) := by ring
      zify [hU_le, (show 1 ≤ U.card by omega)] at hadd ⊢
      have : ((U.card * (U.card - 1) * t ^ 2 : ℕ) : ℤ) =
          (U.card : ℤ) * ((U.card : ℤ) - 1) * t ^ 2 := by
        push_cast [(show 1 ≤ U.card by omega)]; ring
      linarith
    calc B.card * ((U.card - 2) * t - (e - 2))
        = ∑ _v ∈ B, ((U.card - 2) * t - (e - 2)) := by simp
      _ ≤ ∑ v ∈ B, (U.card * t - rainbowCherriesInSet c U a v) := Finset.sum_le_sum hpt
      _ ≤ ∑ v ∈ Finset.univ.erase a, (U.card * t - rainbowCherriesInSet c U a v) :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ = U.card * (m - U.card + 1) * t ^ 2 := hsum_le
  have hB_lt : B.card < U.card * t - (e - 1) := by
    have har := reverse_markov_arith he hm hU hU_le ht
    have hmul_lt : B.card * ((U.card - 2) * t - (e - 2)) <
        (U.card * t - (e - 1)) * ((U.card - 2) * t - (e - 2)) := lt_of_le_of_lt hB_markov har
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  let NUlast : Finset (Fin n) := U.biUnion (fun col => c.colorNeighbors last col)
  have hNUlast_card : NUlast.card = U.card * t := by
    rw [Finset.card_biUnion]
    · simp [c.card_colorNeighbors]
    · intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
  have hv_pos : 0 < ((NUlast \ Vused) \ B).card := by
    have h1 := Finset.le_card_sdiff Vused NUlast
    have h2 := Finset.le_card_sdiff B (NUlast \ Vused)
    omega
  rcases Finset.card_pos.mp hv_pos with ⟨v, hv⟩
  have hv_nu : v ∈ NUlast := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).1
  have hv_nV : v ∉ Vused := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hv).1).2
  have hv_nB : v ∉ B := (Finset.mem_sdiff.mp hv).2
  have hv_ne_a : v ≠ a := fun h => hv_nV (h ▸ ha)
  rcases Finset.mem_biUnion.mp hv_nu with ⟨colB, hcolB_U, hv_nb⟩
  have hcolB_eq : c.color last v = colB := (BalancedColoring.mem_colorNeighbors.mp hv_nb).2
  have hg_ge : 2 * t + e - 1 ≤ rainbowCherriesInSet c U a v := by
    by_contra hlt; push Not at hlt
    exact hv_nB (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv_ne_a, Finset.mem_univ v⟩, hlt⟩)
  let Gset : Finset (Fin n) := Finset.univ.filter (fun x : Fin n =>
    x ≠ a ∧ x ≠ v ∧ c.color a x ∈ U ∧ c.color v x ∈ U ∧ c.color a x ≠ c.color v x)
  let ForbX : Finset (Fin n) := Vused ∪ c.colorNeighbors a colB ∪ c.colorNeighbors v colB
  have hForbX_card : ForbX.card ≤ 2 * t + e - 2 := by
    have h1 : ForbX.card ≤ (Vused ∪ c.colorNeighbors a colB).card + (c.colorNeighbors v colB).card :=
      Finset.card_union_le _ _
    have h2 : (Vused ∪ c.colorNeighbors a colB).card ≤ Vused.card + (c.colorNeighbors a colB).card :=
      Finset.card_union_le _ _
    rw [c.card_colorNeighbors] at h1 h2
    omega
  have hx_pos : 0 < (Gset \ ForbX).card := by
    have hsd := Finset.le_card_sdiff ForbX Gset
    have hle_G : 2 * t + e - 1 ≤ Gset.card := hg_ge
    have hlt_F : ForbX.card < Gset.card := by omega
    exact lt_of_lt_of_le (Nat.sub_pos_of_lt hlt_F) hsd
  rcases Finset.card_pos.mp hx_pos with ⟨x, hx⟩
  have hx_G := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have hx_nF := (Finset.mem_sdiff.mp hx).2
  have hx_nV : x ∉ Vused := fun h => hx_nF (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have hx_na : c.color a x ≠ colB := fun hc =>
    hx_nF (Finset.mem_union_left _ (Finset.mem_union_right _
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hx_G.1, hc⟩)))
  have hx_nv : c.color v x ≠ colB := fun hc =>
    hx_nF (Finset.mem_union_right _ (BalancedColoring.mem_colorNeighbors.mpr ⟨hx_G.2.1, hc⟩))
  exact ⟨v, x, hv_nV, hx_nV, hx_G.2.1, hcolB_eq ▸ hcolB_U, hx_G.2.2.1, hx_G.2.2.2.1,
    hcolB_eq ▸ hx_na.symm, hcolB_eq ▸ hx_nv.symm, hx_G.2.2.2.2⟩

/-- Greedy rainbow path extension requiring ONLY `t ≥ 1` (helper for `hasRainbow_2regular_linear_t0`
and `hasRainbow_of_longEarDecomp`). -/
private lemma embed_rainbow_path_ge1 {n m t e : ℕ} (c : BalancedColoring n m t)
    (he3 : 3 ≤ e) (hm : 2 * e - 2 ≤ m) (ht1 : 1 ≤ t) :
    ∀ (steps : ℕ) (start : Fin n) (forb : Finset (Fin n)) (usedC : Finset (Fin m)),
      start ∈ forb →
      forb.card + steps ≤ e - 2 →
      usedC.card + steps ≤ e - 3 →
      ∃ (newV : List (Fin n)),
        newV.Nodup ∧ newV.length = steps ∧
        (∀ x ∈ newV, x ∉ forb) ∧
        (∀ p ∈ pathEdges start newV, p.1 ≠ p.2) ∧
        (∀ p ∈ pathEdges start newV, c.color p.1 p.2 ∉ usedC) ∧
        ((pathEdges start newV).map (fun p => c.color p.1 p.2)).Nodup := by
  intro steps
  induction steps with
  | zero =>
    intro start _ _ _ _ _
    exact ⟨[], by simp, rfl, by simp, by simp [pathEdges], by simp [pathEdges], by simp [pathEdges]⟩
  | succ s ih =>
    intro start forb usedC hstart hforb hused
    set availC := Finset.univ \ usedC
    have havail_card : m - usedC.card ≤ availC.card := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedC)
      rw [Finset.card_univ, Fintype.card_fin] at h
      change availC.card + usedC.card = m at h
      omega
    set unionNbr := availC.biUnion (fun col => c.colorNeighbors start col)
    have hunion_card : unionNbr.card = availC.card * t := by
      rw [Finset.card_biUnion]
      · simp [c.card_colorNeighbors]
      · intro c₁ _ c₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
          (BalancedColoring.mem_colorNeighbors.mp h2).2)
    have hrem_pos : 0 < (unionNbr \ forb).card := by
      have hsd := Finset.le_card_sdiff forb unionNbr
      have hm_sub : e + 1 ≤ m - usedC.card := by omega
      have hmul : (e + 1) * t ≤ unionNbr.card := by
        rw [hunion_card]; exact Nat.mul_le_mul_right t (le_trans hm_sub havail_card)
      have hmul1 : e + 1 ≤ (e + 1) * t := Nat.le_mul_of_pos_right (e + 1) ht1
      omega
    rcases Finset.card_pos.mp hrem_pos with ⟨nxt, hnxt⟩
    rcases Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hnxt).1 with ⟨col, hcol, hnb⟩
    have hnxt_nf : nxt ∉ forb := (Finset.mem_sdiff.mp hnxt).2
    have hcol_nu : col ∉ usedC := (Finset.mem_sdiff.mp hcol).2
    have hnxt_ne : nxt ≠ start := (BalancedColoring.mem_colorNeighbors.mp hnb).1
    have hcol_eq : c.color start nxt = col := (BalancedColoring.mem_colorNeighbors.mp hnb).2
    have hforb' : (insert nxt forb).card + s ≤ e - 2 := by
      have := Finset.card_insert_of_notMem hnxt_nf; omega
    have hused' : (insert col usedC).card + s ≤ e - 3 := by
      have := Finset.card_insert_of_notMem hcol_nu; omega
    rcases ih nxt (insert nxt forb) (insert col usedC)
        (Finset.mem_insert_self nxt forb) hforb' hused' with
      ⟨newV, hndV, hlenV, hnewV, hnewE, hnewEC, hndC⟩
    refine ⟨nxt :: newV,
      List.nodup_cons.mpr ⟨fun hm => hnewV nxt hm (Finset.mem_insert_self nxt forb), hndV⟩,
      by simp [hlenV], ?_, ?_, ?_, ?_⟩
    · intro x hx; rcases List.mem_cons.mp hx with rfl | hm
      · exact hnxt_nf
      · exact fun hf => hnewV x hm (Finset.mem_insert_of_mem hf)
    · intro p hp; simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact hnxt_ne.symm
      · exact hnewE p hm
    · intro p hp; simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact hcol_eq ▸ hcol_nu
      · exact fun hc => hnewEC p hm (Finset.mem_insert_of_mem hc)
    · simp only [pathEdges, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hndC⟩
      rcases List.mem_map.mp hm with ⟨p, hp, hpeq⟩
      exact hnewEC p hp (by rw [hpeq, hcol_eq]; exact Finset.mem_insert_self col usedC)

/-- **Breakthrough 1 (All 2-Regular 2-Cores with LINEAR Threshold `t ≥ max 1 (2e - 4)`)**:
Replaces the quadratic threshold `t ≥ e*(e - 2) + 1` of `hasRainbow_2regular_ge_2e_sub_2`
with the sharp linear threshold `t ≥ max 1 (2 * e - 4)` — zero `B_α`, zero reservation! -/
theorem hasRainbow_2regular_linear_t0 {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ks : List ℕ)
    (hne : ks ≠ []) (hlen : ∀ l ∈ ks, 3 ≤ l)
    (hm : 2 * ks.sum - 2 ≤ m) (ht : max 1 (2 * ks.sum - 4) ≤ t) :
    ∃ cycs : List (List (Fin n)),
      cycs.map List.length = ks ∧
      cycs.flatten.Nodup ∧
      ((cycs.flatMap cycleEdges).map (fun p => c.color p.1 p.2)).Nodup := by
  classical
  set e := ks.sum with he_def
  have he3 : 3 ≤ e := by
    match ks with
    | [] => exact (hne rfl).elim
    | k :: _ =>
      have hk := hlen k (by simp)
      simp only [List.sum_cons, he_def] at *; omega
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hn_pos : 0 < n := by rw [hn]; omega
  have hstep_path := embed_rainbow_path_ge1 c he3 hm ht1
  have hbuild : ∀ (rem : List ℕ) (placed : Finset (Fin n)) (usedC : Finset (Fin m)),
      (∀ l ∈ rem, 3 ≤ l) →
      placed.card + rem.sum = e →
      usedC.card + rem.sum = e →
      ∃ cycs : List (List (Fin n)),
        cycs.map List.length = rem ∧
        cycs.flatten.Nodup ∧
        (∀ x ∈ cycs.flatten, x ∉ placed) ∧
        (∀ p ∈ cycs.flatMap cycleEdges, c.color p.1 p.2 ∉ usedC) ∧
        ((cycs.flatMap cycleEdges).map (fun p => c.color p.1 p.2)).Nodup := by
    intro rem
    induction rem with
    | nil =>
      intro _ _ _ _ _
      exact ⟨[], rfl, by simp, by simp, by simp, by simp⟩
    | cons kj rest ih =>
      intro placed usedC hrem hp_sum hc_sum
      have hkj3 : 3 ≤ kj := hrem kj (by simp)
      have hrest3 : ∀ l ∈ rest, 3 ≤ l := fun l hl => hrem l (by simp [hl])
      have hsum_eq : (kj :: rest).sum = kj + rest.sum := List.sum_cons
      have hplaced_lt_n : placed.card < n := by
        have : e ≤ m := by omega
        have : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
        omega
      have hfresh_ne : (Finset.univ \ placed).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ placed)
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      rcases hfresh_ne with ⟨sj, hsj⟩
      have hsj_np : sj ∉ placed := (Finset.mem_sdiff.mp hsj).2
      set forb0 := insert sj placed
      have hforb0_card : forb0.card = placed.card + 1 := Finset.card_insert_of_notMem hsj_np
      have hforb0_le : forb0.card + (kj - 3) ≤ e - 2 := by omega
      have hc0_le : usedC.card + (kj - 3) ≤ e - 3 := by omega
      rcases hstep_path (kj - 3) sj forb0 usedC (Finset.mem_insert_self sj placed) hforb0_le hc0_le with
        ⟨ptsA, hndA, hlenA, hptsA, _, hecA, hndcA⟩
      set esA := pathEdges sj ptsA
      set last := (sj :: ptsA).getLast (by simp)
      have helA : esA.length = kj - 3 := by rw [pathEdges_length, hlenA]
      set forb1 := forb0 ∪ ptsA.toFinset
      set usedC1 := usedC ∪ (esA.map (fun p => c.color p.1 p.2)).toFinset
      have hforb1_card : forb1.card ≤ e - 2 := by
        calc forb1.card ≤ forb0.card + ptsA.toFinset.card := Finset.card_union_le _ _
          _ = forb0.card + (kj - 3) := by rw [List.toFinset_card_of_nodup hndA, hlenA]
          _ ≤ e - 2 := hforb0_le
      have husedC1_card : usedC1.card ≤ e - 3 := by
        calc usedC1.card ≤ usedC.card + (esA.map (fun p => c.color p.1 p.2)).toFinset.card := Finset.card_union_le _ _
          _ ≤ usedC.card + (esA.map (fun p => c.color p.1 p.2)).length := Nat.add_le_add_left (List.toFinset_card_le _) _
          _ = usedC.card + (kj - 3) := by rw [List.length_map, helA]
          _ ≤ e - 3 := hc0_le
      set U := Finset.univ \ usedC1
      have hU_card : m - (e - 3) ≤ U.card := by
        have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedC1)
        rw [Finset.card_univ, Fintype.card_fin] at h
        change U.card + usedC1.card = m at h
        omega
      rcases exists_good_closing_vertex_of_reverse_markov c hn he3 hm ht U hU_card forb1 hforb1_card sj last
          (Finset.mem_union_left _ (Finset.mem_insert_self sj placed)) with
        ⟨pen, z, hpen_nf1, hz_nf1, hz_ne_pen, hc1_U, hc2_U, hc3_U, hc12, hc13, hc23⟩
      have hpen_ne_sj : pen ≠ sj := fun h => hpen_nf1 (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self sj placed))
      have hz_ne_sj : z ≠ sj := fun h => hz_nf1 (Finset.mem_union_left _ (h ▸ Finset.mem_insert_self sj placed))
      set cycV := sj :: (ptsA ++ [pen, z])
      set cycE := cycleEdges cycV
      have hcycE_eq : cycE = esA ++ [(last, pen), (pen, z), (z, sj)] :=
        cycleEdges_build sj pen z ptsA
      set placed' := placed ∪ cycV.toFinset
      set usedC' := usedC ∪ (cycE.map (fun p => c.color p.1 p.2)).toFinset
      have hcycV_nd : cycV.Nodup := by
        refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hndA, ?_, ?_⟩⟩
        · intro hm
          rcases List.mem_append.mp hm with h1 | h2
          · exact hptsA sj h1 (Finset.mem_insert_self sj placed)
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h2
            rcases h2 with rfl | rfl
            · exact hpen_ne_sj rfl
            · exact hz_ne_sj rfl
        · simp [hz_ne_pen.symm]
        · intro x hx y hy hxy; subst hxy
          simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
          rcases hy with rfl | rfl
          · exact hpen_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
          · exact hz_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr hx))
      have hc1_nu1 : c.color last pen ∉ usedC1 := (Finset.mem_sdiff.mp hc1_U).2
      have hc2_nu1 : c.color sj z ∉ usedC1 := (Finset.mem_sdiff.mp hc2_U).2
      have hc3_nu1 : c.color pen z ∉ usedC1 := (Finset.mem_sdiff.mp hc3_U).2
      have hcycE_nd : (cycE.map (fun p => c.color p.1 p.2)).Nodup := by
        rw [hcycE_eq, List.map_append, List.nodup_append]
        refine ⟨hndcA, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, c.symm z sj, List.nodup_cons, List.mem_cons,
            List.not_mem_nil, or_false, List.nodup_nil, and_true]
          exact ⟨by push Not; exact ⟨hc13, hc12⟩, by simp [hc23.symm]⟩
        · intro col1 hc1 col2 hc2 heq; subst heq
          simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc2
          rcases hc2 with he1 | he2 | he3
          · exact hc1_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he1 ▸ hc1)))
          · exact hc3_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he2 ▸ hc1)))
          · rw [c.symm z sj] at he3
            exact hc2_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he3 ▸ hc1)))
      have hcycV_disj : ∀ x ∈ cycV, x ∉ placed := by
        intro x hx; simp only [cycV, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hx
        rcases hx with rfl | hm | rfl | rfl
        · exact hsj_np
        · exact fun h => hptsA x hm (Finset.mem_insert_of_mem h)
        · exact fun h => hpen_nf1 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
        · exact fun h => hz_nf1 (Finset.mem_union_left _ (Finset.mem_insert_of_mem h))
      have hcycE_nc : ∀ p ∈ cycE, c.color p.1 p.2 ∉ usedC := by
        intro p hp; rw [hcycE_eq, List.mem_append] at hp
        rcases hp with hm | hp'
        · exact hecA p hm
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp'
          rcases hp' with rfl | rfl | rfl
          · exact fun h => hc1_nu1 (Finset.mem_union_left _ h)
          · exact fun h => hc3_nu1 (Finset.mem_union_left _ h)
          · exact fun h => hc2_nu1 (Finset.mem_union_left _ (c.symm z sj ▸ h))
      have hcycV_len : cycV.length = kj := by
        change (sj :: (ptsA ++ [pen, z])).length = kj
        simp only [List.length_cons, List.length_append, List.length_nil, hlenA]; omega
      have hcycE_len : cycE.length = kj := by
        rw [hcycE_eq, List.length_append, helA]; simp only [List.length_cons, List.length_nil]; omega
      have hp_sum' : placed'.card + rest.sum = e := by
        have hd : Disjoint placed cycV.toFinset := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact hcycV_disj x (List.mem_toFinset.mp hx2) hx1
        change (placed ∪ cycV.toFinset).card + rest.sum = e
        rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hcycV_nd, hcycV_len,
          add_assoc, ← hsum_eq]
        exact hp_sum
      have hc_sum' : usedC'.card + rest.sum = e := by
        have hd : Disjoint usedC (cycE.map (fun p => c.color p.1 p.2)).toFinset := by
          rw [Finset.disjoint_left]; intro col hc1 hc2
          rcases List.mem_map.mp (List.mem_toFinset.mp hc2) with ⟨p, hp, rfl⟩
          exact hcycE_nc p hp hc1
        change (usedC ∪ (cycE.map (fun p => c.color p.1 p.2)).toFinset).card + rest.sum = e
        rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hcycE_nd,
          List.length_map, hcycE_len, add_assoc, ← hsum_eq]
        exact hc_sum
      rcases ih placed' usedC' hrest3 hp_sum' hc_sum' with
        ⟨cycsR, hlenR, hndVR, hdisjVR, hecR, hndcR⟩
      refine ⟨cycV :: cycsR, by simp [hcycV_len, hlenR], ?_, ?_, ?_, ?_⟩
      · simp only [List.flatten_cons, List.nodup_append]
        exact ⟨hcycV_nd, hndVR, fun x hx1 y hx2 hxy =>
          hdisjVR y hx2 (Finset.mem_union_right _ (List.mem_toFinset.mpr (hxy ▸ hx1)))⟩
      · intro x hx; simp only [List.flatten_cons, List.mem_append] at hx
        rcases hx with h1 | h2
        · exact hcycV_disj x h1
        · exact fun hp => hdisjVR x h2 (Finset.mem_union_left _ hp)
      · intro p hp; simp only [List.flatMap_cons, List.mem_append] at hp
        rcases hp with h1 | h2
        · exact hcycE_nc p h1
        · exact fun hc => hecR p h2 (Finset.mem_union_left _ hc)
      · simp only [List.flatMap_cons, List.map_append, List.nodup_append]
        refine ⟨hcycE_nd, hndcR, fun col1 hc1 col2 hc2 heq => ?_⟩
        rcases List.mem_map.mp hc2 with ⟨p, hp, hpeq⟩
        exact hecR p hp (Finset.mem_union_right _ (List.mem_toFinset.mpr (hpeq.trans heq.symm ▸ hc1)))
  exact (hbuild ks ∅ ∅ hlen (by simp [he_def]) (by simp [he_def])).imp
    fun cycs ⟨h1, h2, _, _, h5⟩ => ⟨h1, h2, h5⟩

/-- Inductive length-`≥ 3` ear decomposition of a finite simple graph `H` (covers all
2-regular graphs, cacti, ladders `P_ℓ □ K_2`, Domino, `C_{≥4}`-books, and `(≥3)`-subdivisions).
Every step adds either a disjoint cycle of length `≥ 3` (`addCycle`) or an open/closed ear of
length `≥ 3` between already-placed vertices `a, b ∈ V` (`addEar`, allowing `a = b`). -/
inductive LongEarDecomp {k : ℕ} (H : SimpleGraph (Fin k)) :
    Finset (Fin k) → Finset (Sym2 (Fin k)) → Prop where
  | empty : LongEarDecomp H ∅ ∅
  | addCycle {V : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
      (hprev : LongEarDecomp H V E)
      (a : Fin k) (mid : List (Fin k))
      (ha : a ∉ V) (hmid_nd : mid.Nodup) (hmid_len : 2 ≤ mid.length)
      (hmid_disj : ∀ x ∈ mid, x ∉ insert a V)
      (hE_disj : ∀ p ∈ cycleEdges (a :: mid), s(p.1, p.2) ∉ E)
      (hE_sub : ∀ p ∈ cycleEdges (a :: mid), H.Adj p.1 p.2) :
      LongEarDecomp H (insert a V ∪ mid.toFinset)
        (E ∪ ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).toFinset)
  | addEar {V : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
      (hprev : LongEarDecomp H V E)
      (a b : Fin k) (mid : List (Fin k))
      (ha : a ∈ V) (hb : b ∈ V) (hmid_nd : mid.Nodup) (hmid_len : 2 ≤ mid.length)
      (hmid_disj : ∀ x ∈ mid, x ∉ V)
      (hE_disj : ∀ p ∈ pathEdges b (mid ++ [a]), s(p.1, p.2) ∉ E)
      (hE_sub : ∀ p ∈ pathEdges b (mid ++ [a]), H.Adj p.1 p.2) :
      LongEarDecomp H (V ∪ mid.toFinset)
        (E ∪ ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset)

lemma pathEdges_mem_pair {n : ℕ} (a : Fin n) (xs : List (Fin n)) :
    ∀ p ∈ pathEdges a xs, p.1 ∈ a :: xs ∧ p.2 ∈ xs := by
  induction xs generalizing a with
  | nil => simp [pathEdges]
  | cons b rest ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact ⟨by simp, by simp⟩
    · rcases ih b p hp' with ⟨h1, h2⟩
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem b h2⟩

private lemma pathEdges_sym2_nodup_fresh {k : ℕ} (b : Fin k) (xs : List (Fin k))
    (hnd : xs.Nodup) (hb : b ∉ xs) :
    ((pathEdges b xs).map (fun p => s(p.1, p.2))).Nodup := by
  induction xs generalizing b with
  | nil => simp [pathEdges]
  | cons u rest ih =>
    have hnd_r := (List.nodup_cons.mp hnd).2
    have hu_nr := (List.nodup_cons.mp hnd).1
    have hbu : b ≠ u := fun h => hb (h ▸ List.mem_cons_self ..)
    have hbr : b ∉ rest := fun h => hb (List.mem_cons_of_mem u h)
    simp only [pathEdges, List.map_cons, List.nodup_cons]
    refine ⟨?_, ih u hnd_r hu_nr⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨p, hp, hpeq⟩
    rcases pathEdges_mem_pair u rest p hp with ⟨hp1, hp2⟩
    rcases Sym2.eq_iff.mp hpeq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact hb (by rcases List.mem_cons.mp (h1 ▸ hp1) with rfl | hr
                   · exact List.mem_cons_self ..
                   · exact List.mem_cons_of_mem u hr)
    · exact hbr (h2 ▸ hp2)

private lemma pathEdges_ear_sym2_nodup {k : ℕ} (a b : Fin k) (mid : List (Fin k))
    (hnd : mid.Nodup) (hlen : 2 ≤ mid.length) (hnot : ∀ x ∈ mid, x ≠ a ∧ x ≠ b) :
    ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).Nodup := by
  have hmid_ne : mid ≠ [] := by intro h; rw [h] at hlen; simp at hlen
  have hb_nm : b ∉ mid := fun hm => (hnot b hm).2 rfl
  have ha_nm : a ∉ mid := fun hm => (hnot a hm).1 rfl
  rw [pathEdges_append, pathEdges, pathEdges, List.map_append, List.nodup_append]
  refine ⟨pathEdges_sym2_nodup_fresh b mid hnd hb_nm, by simp, ?_⟩
  intro e1 he1 e2 he2 heq
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at he2
  subst he2; subst heq
  rcases List.mem_map.mp he1 with ⟨p, hp, hpeq⟩
  set last := (b :: mid).getLast (by simp)
  have hlast_eq : last = mid.getLast hmid_ne := by
    simp [last, List.getLast_cons hmid_ne]
  have hlast_in_mid : last ∈ mid := hlast_eq ▸ List.getLast_mem hmid_ne
  rcases pathEdges_mem_pair b mid p hp with ⟨hp1, hp2⟩
  rcases Sym2.eq_iff.mp hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ha_nm (h2 ▸ hp2)
  · -- p.1 = a and p.2 = last; so p.1 ∈ b :: mid forces a = b
    have hab : a = b := by
      rcases List.mem_cons.mp (h1 ▸ hp1) with rfl | hm
      · rfl
      · exact (ha_nm hm).elim
    -- Now p = (b, last) ∈ pathEdges b mid; since mid.Nodup, first edge is (b, mid.head)
    cases mid with
    | nil => exact (hmid_ne rfl).elim
    | cons u rest =>
      have hrest_ne : rest ≠ [] := by
        intro h; rw [h] at hlen; simp at hlen
      have hu_nr := (List.nodup_cons.mp hnd).1
      have hlast_rest : last ∈ rest := by
        rw [hlast_eq, List.getLast_cons hrest_ne]; exact List.getLast_mem hrest_ne
      simp only [pathEdges, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · dsimp at h2; exact hu_nr (h2 ▸ hlast_rest)
      · rcases pathEdges_mem_pair u rest p hp' with ⟨hq1, _⟩
        have hb_ur : b ∈ u :: rest := (hab ▸ h1) ▸ hq1
        exact hb_nm hb_ur

private lemma LongEarDecomp_card_le {k : ℕ} {H : SimpleGraph (Fin k)}
    {V : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
    (hd : LongEarDecomp H V E) : V.card ≤ E.card := by
  induction hd with
  | empty => simp
  | @addCycle V0 E0 _ a mid ha hnd hlen hdisj hEd _ ih =>
    have hV : (insert a V0 ∪ mid.toFinset).card = V0.card + 1 + mid.length := by
      have hd_m : Disjoint (insert a V0) mid.toFinset := by
        rw [Finset.disjoint_left]; intro x h1 h2; exact hdisj x (List.mem_toFinset.mp h2) h1
      rw [Finset.card_union_of_disjoint hd_m, Finset.card_insert_of_notMem ha, List.toFinset_card_of_nodup hnd]
    have hE_nd : ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).Nodup :=
      pathEdges_ear_sym2_nodup a a mid hnd hlen fun x hx =>
        ⟨fun h => hdisj x hx (h ▸ Finset.mem_insert_self a V0),
         fun h => hdisj x hx (h ▸ Finset.mem_insert_self a V0)⟩
    have hE_disj : Disjoint E0 ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases List.mem_map.mp (List.mem_toFinset.mp he2) with ⟨p, hp, rfl⟩
      exact hEd p hp he1
    have hE_card : (E0 ∪ ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).toFinset).card =
        E0.card + (mid.length + 1) := by
      rw [Finset.card_union_of_disjoint hE_disj, List.toFinset_card_of_nodup hE_nd, List.length_map]
      simp [cycleEdges, pathEdges_length]
    omega
  | @addEar V0 E0 _ a b mid ha hb hnd hlen hdisj hEd _ ih =>
    have hV : (V0 ∪ mid.toFinset).card = V0.card + mid.length := by
      have hd_m : Disjoint V0 mid.toFinset := by
        rw [Finset.disjoint_left]; intro x h1 h2; exact hdisj x (List.mem_toFinset.mp h2) h1
      rw [Finset.card_union_of_disjoint hd_m, List.toFinset_card_of_nodup hnd]
    have hE_nd : ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).Nodup :=
      pathEdges_ear_sym2_nodup a b mid hnd hlen fun x hx =>
        ⟨fun h => hdisj x hx (h ▸ ha), fun h => hdisj x hx (h ▸ hb)⟩
    have hE_disj : Disjoint E0 ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset := by
      rw [Finset.disjoint_left]; intro e he1 he2
      rcases List.mem_map.mp (List.mem_toFinset.mp he2) with ⟨p, hp, rfl⟩
      exact hEd p hp he1
    have hE_card : (E0 ∪ ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset).card =
        E0.card + (mid.length + 1) := by
      rw [Finset.card_union_of_disjoint hE_disj, List.toFinset_card_of_nodup hE_nd, List.length_map,
        pathEdges_length, List.length_append]
      simp
    omega

private lemma LongEarDecomp_subset {k : ℕ} {H : SimpleGraph (Fin k)} [DecidableRel H.Adj]
    {V : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
    (hd : LongEarDecomp H V E) : E ⊆ H.edgeFinset := by
  induction hd with
  | empty => exact Finset.empty_subset _
  | addCycle _ a mid _ _ _ _ _ hsub ih =>
    refine Finset.union_subset ih fun e he => ?_
    rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (hsub p hp)
  | addEar _ a b mid _ _ _ _ _ _ hsub ih =>
    refine Finset.union_subset ih fun e he => ?_
    rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
    exact SimpleGraph.mem_edgeFinset.mpr (hsub p hp)

private lemma pathEdges_map_pair {k n : ℕ} (f : Fin k → Fin n) (a : Fin k) (xs : List (Fin k)) :
    (pathEdges a xs).map (fun p => (f p.1, f p.2)) = pathEdges (f a) (xs.map f) := by
  induction xs generalizing a with
  | nil => rfl
  | cons b rest ih => simp [pathEdges, ih b]

/-- Shared step for both `addEar` and `addCycle`: embeds the internal vertices `mid` of a
length-`≥ 3` ear from `b ∈ V` to `a ∈ V` (possibly `a = b`) avoiding `V.image f` and `usedC`. -/
private lemma embed_rainbow_ear_step {n m t k e : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (he3 : 3 ≤ e) (hm : 2 * e - 2 ≤ m) (ht : max 1 (2 * e - 4) ≤ t)
    (V : Finset (Fin k)) (E : Finset (Sym2 (Fin k)))
    (f : Fin k → Fin n)
    (hinj : Set.InjOn f (V : Set (Fin k)))
    (hrain : ∀ e₁ ∈ E, ∀ e₂ ∈ E,
      Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩ e₁ =
      Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩ e₂ → e₁ = e₂)
    (a b : Fin k) (mid : List (Fin k))
    (ha : a ∈ V) (hb : b ∈ V)
    (hmid_nd : mid.Nodup) (hmid_len : 2 ≤ mid.length)
    (hmid_disj : ∀ x ∈ mid, x ∉ V)
    (hV_bound : V.card + (mid.length - 2) ≤ e - 2)
    (hE_bound : E.card + (mid.length - 2) ≤ e - 3)
    (hE_in_V : ∀ ed ∈ E, ∀ x ∈ ed, x ∈ V)
    (_hE_disj : ∀ p ∈ pathEdges b (mid ++ [a]), s(p.1, p.2) ∉ E) :
    ∃ f' : Fin k → Fin n,
      Set.InjOn f' ((V ∪ mid.toFinset : Finset (Fin k)) : Set (Fin k)) ∧
      (∀ e₁ ∈ E ∪ ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset,
       ∀ e₂ ∈ E ∪ ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset,
        Sym2.lift ⟨fun u v => c.color (f' u) (f' v), fun _ _ => c.symm _ _⟩ e₁ =
        Sym2.lift ⟨fun u v => c.color (f' u) (f' v), fun _ _ => c.symm _ _⟩ e₂ → e₁ = e₂) := by
  classical
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  set prefK := mid.take (mid.length - 2)
  set tailK := mid.drop (mid.length - 2)
  have hmid_split : mid = prefK ++ tailK := (List.take_append_drop _ _).symm
  have hpref_len : prefK.length = mid.length - 2 := by simp [prefK]
  have htail_len : tailK.length = 2 := by simp [tailK]; omega
  have htail_cases : ∃ penK zK : Fin k, tailK = [penK, zK] := by
    match tailK with
    | [x, y] => exact ⟨x, y, rfl⟩
    | [] => simp at htail_len
    | [_] => simp at htail_len
    | _ :: _ :: _ :: _ => simp at htail_len
  rcases htail_cases with ⟨penK, zK, htail_eq⟩
  have hmid_eq : mid = prefK ++ [penK, zK] := by rw [hmid_split, htail_eq]
  have hmid_nd' : (prefK ++ [penK, zK]).Nodup := hmid_eq ▸ hmid_nd
  have hpref_nd : prefK.Nodup := (List.nodup_append.mp hmid_nd').1
  have hpen_ne_z : penK ≠ zK := by
    have := (List.nodup_append.mp hmid_nd').2.1; simp at this; exact this
  have hpen_np : penK ∉ prefK := fun h =>
    (List.nodup_append.mp hmid_nd').2.2 penK h penK (by simp) rfl
  have hz_np : zK ∉ prefK := fun h =>
    (List.nodup_append.mp hmid_nd').2.2 zK h zK (by simp) rfl
  let ec : Sym2 (Fin k) → Fin m := Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩
  set usedV := V.image f
  set usedC := E.image ec
  have husedV_le : usedV.card + (mid.length - 2) ≤ e - 2 :=
    le_trans (Nat.add_le_add_right Finset.card_image_le _) hV_bound
  have husedC_le : usedC.card + (mid.length - 2) ≤ e - 3 :=
    le_trans (Nat.add_le_add_right Finset.card_image_le _) hE_bound
  rcases embed_rainbow_path_ge1 c he3 hm ht1 (mid.length - 2) (f b) usedV usedC
      (Finset.mem_image_of_mem f hb) husedV_le husedC_le with
    ⟨ptsN, hptsN_nd, hptsN_len, hptsN_disj, _, hptsN_nc, hptsN_cnd⟩
  set esN := pathEdges (f b) ptsN
  set lastN := (f b :: ptsN).getLast (by simp)
  set forb1 := usedV ∪ ptsN.toFinset
  set usedC1 := usedC ∪ (esN.map (fun p => c.color p.1 p.2)).toFinset
  have hforb1_le : forb1.card ≤ e - 2 := by
    calc forb1.card ≤ usedV.card + ptsN.toFinset.card := Finset.card_union_le _ _
      _ = usedV.card + (mid.length - 2) := by rw [List.toFinset_card_of_nodup hptsN_nd, hptsN_len]
      _ ≤ e - 2 := husedV_le
  have husedC1_le : usedC1.card ≤ e - 3 := by
    calc usedC1.card ≤ usedC.card + (esN.map (fun p => c.color p.1 p.2)).toFinset.card := Finset.card_union_le _ _
      _ ≤ usedC.card + (esN.map (fun p => c.color p.1 p.2)).length := Nat.add_le_add_left (List.toFinset_card_le _) _
      _ = usedC.card + (mid.length - 2) := by rw [List.length_map, pathEdges_length, hptsN_len]
      _ ≤ e - 3 := husedC_le
  set U := Finset.univ \ usedC1
  have hU_card : m - (e - 3) ≤ U.card := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedC1)
    rw [Finset.card_univ, Fintype.card_fin] at h
    change U.card + usedC1.card = m at h
    omega
  rcases exists_good_closing_vertex_of_reverse_markov c hn he3 hm ht U hU_card forb1 hforb1_le (f a) lastN
      (Finset.mem_union_left _ (Finset.mem_image_of_mem f ha)) with
    ⟨penN, zN, hpen_nf1, hz_nf1, hz_ne_pen, hc1_U, hc2_U, hc3_U, hc12, hc13, hc23⟩
  -- Define f' mapping prefK -> ptsN, penK -> penN, zK -> zN, and unchanged elsewhere
  let f' : Fin k → Fin n := fun x =>
    if hx : x ∈ prefK then ptsN.get ⟨prefK.idxOf x, by
      rw [hptsN_len, ← hpref_len]; exact List.idxOf_lt_length_of_mem hx⟩
    else if x = penK then penN
    else if x = zK then zN
    else f x
  have hf'_V : ∀ x ∈ V, f' x = f x := fun x hx => by
    have h1 : x ∉ prefK := fun hp => hmid_disj x (hmid_eq ▸ List.mem_append_left _ hp) hx
    have h2 : x ≠ penK := fun he => hmid_disj penK (hmid_eq ▸ List.mem_append_right _ (by simp)) (he ▸ hx)
    have h3 : x ≠ zK := fun he => hmid_disj zK (hmid_eq ▸ List.mem_append_right _ (by simp)) (he ▸ hx)
    simp [f', h1, h2, h3]
  have hf'_pen : f' penK = penN := by simp [f', hpen_np]
  have hf'_z : f' zK = zN := by simp [f', hz_np, hpen_ne_z.symm]
  have hf'_pref_map : prefK.map f' = ptsN := by
    apply List.ext_get
    · rw [List.length_map, hpref_len, hptsN_len]
    · intro i h1 h2
      have hi_p : i < prefK.length := by rw [← List.length_map f']; exact h1
      have hmem : prefK.get ⟨i, hi_p⟩ ∈ prefK := List.get_mem _ _
      simp only [List.get_eq_getElem, List.getElem_map, f']
      rw [dif_pos (List.getElem_mem hi_p)]
      have hidx : prefK.idxOf prefK[i] = i := List.Nodup.idxOf_getElem hpref_nd i hi_p
      simp only [hidx]
  have hf'_pref_mem : ∀ x ∈ prefK, f' x ∈ ptsN := fun x hx => by
    rw [← hf'_pref_map]; exact List.mem_map_of_mem hx
  have hf'_pref_inj : ∀ x ∈ prefK, ∀ y ∈ prefK, f' x = f' y → x = y := fun x hx y hy he => by
    have hget : ∀ z (hz : z ∈ prefK), f' z = ptsN.get ⟨prefK.idxOf z, by rw [hptsN_len, ← hpref_len]; exact List.idxOf_lt_length_of_mem hz⟩ :=
      fun z hz => by simp [f', hz]
    rw [hget x hx, hget y hy] at he
    have hidx : prefK.idxOf x = prefK.idxOf y :=
      congrArg Fin.val ((List.nodup_iff_injective_get.mp hptsN_nd) he)
    have hx_lt := List.idxOf_lt_length_of_mem hx
    have hy_lt := List.idxOf_lt_length_of_mem hy
    calc x = prefK[prefK.idxOf x]'hx_lt := (List.getElem_idxOf hx_lt).symm
      _ = prefK[prefK.idxOf y]'hy_lt := by simp [hidx]
      _ = y := List.getElem_idxOf hy_lt
  have hmid_img : ∀ x ∈ mid, f' x ∉ usedV := fun x hx => by
    rw [hmid_eq, List.mem_append] at hx
    rcases hx with hp | ht
    · exact hptsN_disj _ (hf'_pref_mem x hp)
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
      rcases ht with rfl | rfl
      · rw [hf'_pen]; exact fun h => hpen_nf1 (Finset.mem_union_left _ h)
      · rw [hf'_z]; exact fun h => hz_nf1 (Finset.mem_union_left _ h)
  have hmid_inj : ∀ x ∈ mid, ∀ y ∈ mid, f' x = f' y → x = y := fun x hx y hy he => by
    rw [hmid_eq, List.mem_append] at hx hy
    rcases hx with hxp | hxt <;> rcases hy with hyp | hyt
    · exact hf'_pref_inj x hxp y hyp he
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hyt
      rcases hyt with rfl | rfl
      · exfalso; rw [hf'_pen] at he
        exact hpen_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he ▸ hf'_pref_mem x hxp)))
      · exfalso; rw [hf'_z] at he
        exact hz_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he ▸ hf'_pref_mem x hxp)))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxt
      rcases hxt with rfl | rfl
      · exfalso; rw [hf'_pen] at he
        exact hpen_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he.symm ▸ hf'_pref_mem y hyp)))
      · exfalso; rw [hf'_z] at he
        exact hz_nf1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he.symm ▸ hf'_pref_mem y hyp)))
    · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hxt hyt
      rcases hxt with rfl | rfl <;> rcases hyt with rfl | rfl
      · rfl
      · exfalso; rw [hf'_pen, hf'_z] at he; exact hz_ne_pen he.symm
      · exfalso; rw [hf'_z, hf'_pen] at he; exact hz_ne_pen he
      · rfl
  have hinj' : Set.InjOn f' ((V ∪ mid.toFinset : Finset (Fin k)) : Set (Fin k)) := by
    intro x hx y hy he
    simp only [Finset.mem_coe, Finset.mem_union, List.mem_toFinset] at hx hy
    rcases hx with hxV | hxm <;> rcases hy with hyV | hym
    · rw [hf'_V x hxV, hf'_V y hyV] at he; exact hinj hxV hyV he
    · exfalso; exact hmid_img y hym (he.symm ▸ hf'_V x hxV ▸ Finset.mem_image_of_mem f hxV)
    · exfalso; exact hmid_img x hxm (he ▸ hf'_V y hyV ▸ Finset.mem_image_of_mem f hyV)
    · exact hmid_inj x hxm y hym he
  -- Color list of the new ear equals esN.map color ++ [color lastN penN, color penN zN, color zN (f a)]
  set earK := pathEdges b (mid ++ [a])
  have hear_map : earK.map (fun p => c.color (f' p.1) (f' p.2)) =
      esN.map (fun p => c.color p.1 p.2) ++ [c.color lastN penN, c.color penN zN, c.color zN (f a)] := by
    have h1 : earK.map (fun p => (f' p.1, f' p.2)) = pathEdges (f' b) ((mid ++ [a]).map f') :=
      pathEdges_map_pair f' b (mid ++ [a])
    have h2 : earK.map (fun p => c.color (f' p.1) (f' p.2)) =
        (earK.map (fun p => (f' p.1, f' p.2))).map (fun p => c.color p.1 p.2) := by
      simp [List.map_map]
    rw [h2, h1, hf'_V b hb, hmid_eq, List.append_assoc, List.map_append, hf'_pref_map,
      pathEdges_append]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      hf'_pen, hf'_z, hf'_V a ha, List.map_append, esN, lastN]
    rfl
  have hc1_nu1 : c.color lastN penN ∉ usedC1 := (Finset.mem_sdiff.mp hc1_U).2
  have hc2_nu1 : c.color (f a) zN ∉ usedC1 := (Finset.mem_sdiff.mp hc2_U).2
  have hc3_nu1 : c.color penN zN ∉ usedC1 := (Finset.mem_sdiff.mp hc3_U).2
  have hear_cnd : (earK.map (fun p => c.color (f' p.1) (f' p.2))).Nodup := by
    rw [hear_map, List.nodup_append]
    refine ⟨hptsN_cnd, ?_, ?_⟩
    · simp only [c.symm zN (f a), List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, and_true]
      exact ⟨by push Not; exact ⟨hc13, hc12⟩, by simp [hc23.symm]⟩
    · intro col1 hc1 col2 hc2 heq; subst heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc2
      rcases hc2 with he1 | he2 | he3
      · exact hc1_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he1 ▸ hc1)))
      · exact hc3_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he2 ▸ hc1)))
      · rw [c.symm zN (f a)] at he3
        exact hc2_nu1 (Finset.mem_union_right _ (List.mem_toFinset.mpr (he3 ▸ hc1)))
  have hear_nc : ∀ p ∈ earK, c.color (f' p.1) (f' p.2) ∉ usedC := by
    intro p hp hu
    have hmem : c.color (f' p.1) (f' p.2) ∈ earK.map (fun q => c.color (f' q.1) (f' q.2)) :=
      List.mem_map_of_mem hp
    rw [hear_map, List.mem_append] at hmem
    rcases hmem with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, hqeq⟩
      exact hptsN_nc q hq (hqeq ▸ hu)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with h2 | h2 | h2
      · exact hc1_nu1 (Finset.mem_union_left _ (h2 ▸ hu))
      · exact hc3_nu1 (Finset.mem_union_left _ (h2 ▸ hu))
      · exact hc2_nu1 (Finset.mem_union_left _ (c.symm zN (f a) ▸ h2 ▸ hu))
  have hear_sym2_nd : (earK.map (fun p => s(p.1, p.2))).Nodup :=
    pathEdges_ear_sym2_nodup a b mid hmid_nd hmid_len fun x hx =>
      ⟨fun h => hmid_disj x hx (h ▸ ha), fun h => hmid_disj x hx (h ▸ hb)⟩
  let ec' : Sym2 (Fin k) → Fin m := Sym2.lift ⟨fun u v => c.color (f' u) (f' v), fun _ _ => c.symm _ _⟩
  have hec'_E : ∀ ed ∈ E, ec' ed = ec ed := fun ed hed => by
    induction ed using Sym2.ind with
    | _ u v =>
      change c.color (f' u) (f' v) = c.color (f u) (f v)
      rw [hf'_V u (hE_in_V s(u, v) hed u (Sym2.mem_mk_left u v)),
          hf'_V v (hE_in_V s(u, v) hed v (Sym2.mem_mk_right u v))]
  refine ⟨f', hinj', ?_⟩
  intro e1 he1 e2 he2 hcol
  simp only [Finset.mem_union, List.mem_toFinset] at he1 he2
  rcases he1 with h1 | h1 <;> rcases he2 with h2 | h2
  · change ec' e1 = ec' e2 at hcol
    rw [hec'_E e1 h1, hec'_E e2 h2] at hcol
    exact hrain e1 h1 e2 h2 hcol
  · exfalso
    rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
    change ec' e1 = ec' s(p.1, p.2) at hcol
    exact hear_nc p hp (by rw [show c.color (f' p.1) (f' p.2) = ec' s(p.1, p.2) from rfl, ← hcol, hec'_E e1 h1]; exact Finset.mem_image_of_mem ec h1)
  · exfalso
    rcases List.mem_map.mp h1 with ⟨p, hp, rfl⟩
    change ec' s(p.1, p.2) = ec' e2 at hcol
    exact hear_nc p hp (by rw [show c.color (f' p.1) (f' p.2) = ec' s(p.1, p.2) from rfl, hcol, hec'_E e2 h2]; exact Finset.mem_image_of_mem ec h2)
  · rcases List.mem_map.mp h1 with ⟨p1, hp1, rfl⟩
    rcases List.mem_map.mp h2 with ⟨p2, hp2, rfl⟩
    have hidx_inj : ∀ i j (hi : i < earK.length) (hj : j < earK.length),
        c.color (f' earK[i].1) (f' earK[i].2) = c.color (f' earK[j].1) (f' earK[j].2) → i = j :=
      fun i j hi hj h => by
        have := List.nodup_iff_injective_getElem.mp hear_cnd
        exact congrArg Fin.val (this (a₁ := ⟨i, by simpa using hi⟩) (a₂ := ⟨j, by simpa using hj⟩) (by simpa using h))
    rcases List.getElem_of_mem hp1 with ⟨i, hi, rfl⟩
    rcases List.getElem_of_mem hp2 with ⟨j, hj, rfl⟩
    have hij := hidx_inj i j hi hj hcol
    subst hij; rfl

private lemma LongEarDecomp_edges_in_V {k : ℕ} {H : SimpleGraph (Fin k)}
    {V : Finset (Fin k)} {E : Finset (Sym2 (Fin k))}
    (hd : LongEarDecomp H V E) : ∀ ed ∈ E, ∀ x ∈ ed, x ∈ V := by
  induction hd with
  | empty => intro _ h; exact (Finset.notMem_empty _ h).elim
  | addCycle _ a mid _ _ _ _ _ _ ih =>
    intro ed hed x hx
    simp only [Finset.mem_union, List.mem_toFinset] at hed ⊢
    rcases hed with h1 | h2
    · exact Or.inl (Finset.mem_insert_of_mem (ih ed h1 x hx))
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      rcases pathEdges_mem_pair a (mid ++ [a]) p hp with ⟨hp1, hp2⟩
      have hx' : x = p.1 ∨ x = p.2 := Sym2.mem_iff.mp hx
      rcases hx' with rfl | rfl
      · simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hp1
        rcases hp1 with rfl | hm | rfl
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr hm
        · exact Or.inl (Finset.mem_insert_self _ _)
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp2
        rcases hp2 with hm | rfl
        · exact Or.inr hm
        · exact Or.inl (Finset.mem_insert_self _ _)
  | addEar _ a b mid ha hb _ _ _ _ _ ih =>
    intro ed hed x hx
    simp only [Finset.mem_union, List.mem_toFinset] at hed ⊢
    rcases hed with h1 | h2
    · exact Or.inl (ih ed h1 x hx)
    · rcases List.mem_map.mp h2 with ⟨p, hp, rfl⟩
      rcases pathEdges_mem_pair b (mid ++ [a]) p hp with ⟨hp1, hp2⟩
      have hx' : x = p.1 ∨ x = p.2 := Sym2.mem_iff.mp hx
      rcases hx' with rfl | rfl
      · simp only [List.mem_cons, List.mem_append, List.mem_nil_iff, or_false] at hp1
        rcases hp1 with rfl | hm | rfl
        · exact Or.inl hb
        · exact Or.inr hm
        · exact Or.inl ha
      · simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hp2
        rcases hp2 with hm | rfl
        · exact Or.inr hm
        · exact Or.inl ha

/-- **Breakthrough 1 — General Reverse-Markov Long-Ear Theorem (Tier A, End-to-End `HasRainbow`)**:
Every finite simple graph `H` on `Fin k` with `e = H.edgeFinset.card ≥ 3` admitting a
length-`≥ 3` ear decomposition (`LongEarDecomp H Finset.univ H.edgeFinset` — covering all
2-regular graphs, cacti, ladders `P_ℓ □ K_2`, Domino, `C_{≥4}`-books, and `(≥3)`-subdivisions)
embeds rainbow into every balanced `m`-coloring of `K_{mt+1}` whenever
`m ≥ 2 * e - 2` and `t ≥ max 1 (2 * e - 4)`. -/
theorem hasRainbow_of_longEarDecomp {n m t k : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (he3 : 3 ≤ H.edgeFinset.card)
    (hm : 2 * H.edgeFinset.card - 2 ≤ m)
    (ht : max 1 (2 * H.edgeFinset.card - 4) ≤ t)
    (hdecomp : LongEarDecomp H Finset.univ H.edgeFinset) :
    HasRainbow c H := by
  classical
  set e := H.edgeFinset.card with he_def
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have hn_pos : 0 < n := by rw [hn]; omega
  have hrec : ∀ (V : Finset (Fin k)) (E : Finset (Sym2 (Fin k))),
      LongEarDecomp H V E →
      ∃ f : Fin k → Fin n,
        Set.InjOn f (V : Set (Fin k)) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E,
          Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩ e₁ =
          Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩ e₂ → e₁ = e₂) := by
    intro V E hd
    induction hd with
    | empty =>
      exact ⟨fun _ => ⟨0, hn_pos⟩, by simp, by simp⟩
    | @addCycle V0 E0 hprev a mid ha hmid_nd hmid_len hmid_disj hE_disj _ ih =>
      rcases ih with ⟨f, hinj, hrain⟩
      have hcard_le : V0.card ≤ E0.card := LongEarDecomp_card_le hprev
      have hE_in_V0 : ∀ ed ∈ E0, ∀ x ∈ ed, x ∈ V0 := LongEarDecomp_edges_in_V hprev
      have hE_step_nd : ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).Nodup :=
        pathEdges_ear_sym2_nodup a a mid hmid_nd hmid_len fun x hx =>
          ⟨fun h => hmid_disj x hx (h ▸ Finset.mem_insert_self a V0),
           fun h => hmid_disj x hx (h ▸ Finset.mem_insert_self a V0)⟩
      have hdisj_E : Disjoint E0 ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).toFinset := by
        rw [Finset.disjoint_left]; intro ed h1 h2
        rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨p, hp, rfl⟩
        exact hE_disj p hp h1
      have hE_sum : E0.card + (mid.length + 1) ≤ e := by
        have hsub : E0 ∪ ((cycleEdges (a :: mid)).map (fun p => s(p.1, p.2))).toFinset ⊆ H.edgeFinset :=
          LongEarDecomp_subset (LongEarDecomp.addCycle hprev a mid ha hmid_nd hmid_len hmid_disj hE_disj (by assumption))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_E, List.toFinset_card_of_nodup hE_step_nd, List.length_map] at hle
        simpa [cycleEdges, pathEdges_length] using hle
      have hV0_lt_n : (V0.image f).card < n := by
        have h1 : (V0.image f).card ≤ V0.card := Finset.card_image_le
        have h2 : e ≤ m := by omega
        have h3 : m ≤ m * t := Nat.le_mul_of_pos_right m ht1
        omega
      have hfresh_ne : (Finset.univ \ V0.image f).Nonempty := by
        rw [← Finset.card_pos]
        have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (V0.image f))
        rw [Finset.card_univ, Fintype.card_fin] at this
        omega
      rcases hfresh_ne with ⟨fa, hfa⟩
      have hfa_not : fa ∉ V0.image f := (Finset.mem_sdiff.mp hfa).2
      let f0 : Fin k → Fin n := fun x => if x = a then fa else f x
      have hinj0 : Set.InjOn f0 ((insert a V0 : Finset (Fin k)) : Set (Fin k)) := by
        intro x hx y hy he
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exfalso
          have hya : y ≠ x := fun h => ha (h ▸ hy)
          have he' : fa = f y := by simpa [f0, hya] using he
          exact hfa_not (he' ▸ Finset.mem_image_of_mem f hy)
        · exfalso
          have hxa : x ≠ y := fun h => ha (h ▸ hx)
          have he' : f x = fa := by simpa [f0, hxa] using he
          exact hfa_not (he'.symm ▸ Finset.mem_image_of_mem f hx)
        · have hxa : x ≠ a := fun h => ha (h ▸ hx)
          have hya : y ≠ a := fun h => ha (h ▸ hy)
          simp only [f0, if_neg hxa, if_neg hya] at he
          exact hinj hx hy he
      have hrain0 : ∀ e₁ ∈ E0, ∀ e₂ ∈ E0,
          Sym2.lift ⟨fun u v => c.color (f0 u) (f0 v), fun _ _ => c.symm _ _⟩ e₁ =
          Sym2.lift ⟨fun u v => c.color (f0 u) (f0 v), fun _ _ => c.symm _ _⟩ e₂ → e₁ = e₂ := by
        have heq_f0 : ∀ ed ∈ E0,
            Sym2.lift ⟨fun u v => c.color (f0 u) (f0 v), fun _ _ => c.symm _ _⟩ ed =
            Sym2.lift ⟨fun u v => c.color (f u) (f v), fun _ _ => c.symm _ _⟩ ed := fun ed hed => by
          induction ed using Sym2.ind with
          | _ u v =>
            have hu : u ≠ a := fun h => ha (h ▸ hE_in_V0 s(u, v) hed u (Sym2.mem_mk_left u v))
            have hv : v ≠ a := fun h => ha (h ▸ hE_in_V0 s(u, v) hed v (Sym2.mem_mk_right u v))
            change c.color (f0 u) (f0 v) = c.color (f u) (f v)
            simp [f0, hu, hv]
        intro e1 h1 e2 h2 hcol
        rw [heq_f0 e1 h1, heq_f0 e2 h2] at hcol
        exact hrain e1 h1 e2 h2 hcol
      have hV_bound : (insert a V0).card + (mid.length - 2) ≤ e - 2 := by
        rw [Finset.card_insert_of_notMem ha]; omega
      have hE_bound : E0.card + (mid.length - 2) ≤ e - 3 := by omega
      exact embed_rainbow_ear_step c hn he3 hm ht (insert a V0) E0 f0 hinj0 hrain0 a a mid
        (Finset.mem_insert_self a V0) (Finset.mem_insert_self a V0) hmid_nd hmid_len hmid_disj
        hV_bound hE_bound (fun ed hed x hx => Finset.mem_insert_of_mem (hE_in_V0 ed hed x hx)) hE_disj
    | @addEar V0 E0 hprev a b mid ha hb hmid_nd hmid_len hmid_disj hE_disj _ ih =>
      rcases ih with ⟨f, hinj, hrain⟩
      have hcard_le : V0.card ≤ E0.card := LongEarDecomp_card_le hprev
      have hE_in_V0 : ∀ ed ∈ E0, ∀ x ∈ ed, x ∈ V0 := LongEarDecomp_edges_in_V hprev
      have hE_step_nd : ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).Nodup :=
        pathEdges_ear_sym2_nodup a b mid hmid_nd hmid_len fun x hx =>
          ⟨fun h => hmid_disj x hx (h ▸ ha), fun h => hmid_disj x hx (h ▸ hb)⟩
      have hdisj_E : Disjoint E0 ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset := by
        rw [Finset.disjoint_left]; intro ed h1 h2
        rcases List.mem_map.mp (List.mem_toFinset.mp h2) with ⟨p, hp, rfl⟩
        exact hE_disj p hp h1
      have hE_sum : E0.card + (mid.length + 1) ≤ e := by
        have hsub : E0 ∪ ((pathEdges b (mid ++ [a])).map (fun p => s(p.1, p.2))).toFinset ⊆ H.edgeFinset :=
          LongEarDecomp_subset (LongEarDecomp.addEar hprev a b mid ha hb hmid_nd hmid_len hmid_disj hE_disj (by assumption))
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj_E, List.toFinset_card_of_nodup hE_step_nd, List.length_map,
          pathEdges_length, List.length_append] at hle
        simpa using hle
      have hV_bound : V0.card + (mid.length - 2) ≤ e - 2 := by omega
      have hE_bound : E0.card + (mid.length - 2) ≤ e - 3 := by omega
      exact embed_rainbow_ear_step c hn he3 hm ht V0 E0 f hinj hrain a b mid ha hb
        hmid_nd hmid_len hmid_disj hV_bound hE_bound hE_in_V0 hE_disj
  rcases hrec Finset.univ H.edgeFinset hdecomp with ⟨f, hinj, hrain⟩
  refine ⟨⟨f, fun x y hxy => hinj (Finset.mem_coe.mpr (Finset.mem_univ x))
    (Finset.mem_coe.mpr (Finset.mem_univ y)) hxy⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  exact hrain s(u₁, v₁) (SimpleGraph.mem_edgeFinset.mpr h1) s(u₂, v₂) (SimpleGraph.mem_edgeFinset.mpr h2) hcol

/-! ### 12. Breakthrough 2: Sparse-`C_0` Tutte–Berge Engine for `r K_{2,q}` -/

/-- **Breakthrough 2 (5-Line Sparse-`C_0` Tutte–Berge Contradiction for `r K_{2,q}`)**:
Outside a vertex set `W` of size `≤ (q + 2) * s` and inside a color set `C0` of size `m0`,
if every pair `u ≠ v` in `V \ W` admits a Tutte–Berge witness with `ν ≤ q - 1` on the
bichromatic `C0`-cherry graph, then `(n - 3*(q+2)*s) * m0 * (m0 - 1) ≤ 3 * (q - 1) * n * m`. -/
theorem rK2q_sparse_C0_contra {n m t q s m0 : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t) (_hq : 2 ≤ q)
    (W : Finset (Fin n)) (hW : W.card ≤ (q + 2) * s)
    (C0 : Finset (Fin m)) (hC0 : C0.card = m0)
    (_hns : 3 * (q + 2) * s ≤ n)
    (hineq : 3 * (q - 1) * n * m < (n - 3 * (q + 2) * s) * m0 * (m0 - 1))
    (hTB : ∀ u ∈ Finset.univ \ W, ∀ v ∈ (Finset.univ \ W).erase u,
      ∃ (S : Finset (Fin m)) (comps : Finset (Finset (Fin m))),
        (comps : Set (Finset (Fin m))).PairwiseDisjoint id ∧
        (∀ a b : Fin m, a ≠ b → a ∉ S → b ∉ S →
          (Finset.univ.filter (fun x : Fin n =>
            x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
            ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
            a ∈ C0 ∧ b ∈ C0)).card ≠ 0 →
          ∃ C ∈ comps, a ∈ C ∧ b ∈ C) ∧
        S.card + ∑ C ∈ comps, C.card / 2 ≤ q - 1) :
    False := by
  classical
  let w (u v : Fin n) (a b : Fin m) : ℕ :=
    (Finset.univ.filter (fun x : Fin n =>
      x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
      ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
      a ∈ C0 ∧ b ∈ C0)).card
  have hw_sym : ∀ u v a b, w u v a b = w u v b a := fun u v a b => by
    unfold w; congr 1; ext x; simp only [mem_filter, mem_univ, true_and]; tauto
  have hw_deg : ∀ u v a, ∑ b ∈ Finset.univ.erase a, w u v a b ≤ 2 * t := by
    intro u v a
    let S1 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ c.color u x = a ∧ c.color v x = b)
    let S2 (b : Fin m) := Finset.univ.filter (fun x : Fin n => x ≠ v ∧ c.color v x = a ∧ c.color u x = b)
    have hpt : ∀ b ∈ Finset.univ.erase a, w u v a b ≤ (S1 b).card + (S2 b).card := fun b _ => by
      have hsub : Finset.univ.filter (fun x : Fin n =>
          x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
          ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
          a ∈ C0 ∧ b ∈ C0) ⊆ S1 b ∪ S2 b := by
        intro x hx
        rcases (Finset.mem_filter.mp hx).2 with ⟨_, hxu, hxv, hor, _, _⟩
        rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxu, h1, h2⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxv, h2, h1⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    have hsum1 : ∑ b ∈ Finset.univ.erase a, (S1 b).card ≤ t := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S1 := by
        intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      rw [← Finset.card_biUnion hdisj]
      calc _ ≤ (c.colorNeighbors u a).card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx1⟩
            rcases (Finset.mem_filter.mp hx1).2 with ⟨hxu, hcux, _⟩
            exact BalancedColoring.mem_colorNeighbors.mpr ⟨hxu, hcux⟩
        _ = t := c.card_colorNeighbors u a
    have hsum2 : ∑ b ∈ Finset.univ.erase a, (S2 b).card ≤ t := by
      have hdisj : Set.PairwiseDisjoint ((Finset.univ.erase a) : Set (Fin m)) S2 := by
        intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2)
      rw [← Finset.card_biUnion hdisj]
      calc _ ≤ (c.colorNeighbors v a).card := Finset.card_le_card fun x hx => by
            rcases Finset.mem_biUnion.mp hx with ⟨_, _, hx2⟩
            rcases (Finset.mem_filter.mp hx2).2 with ⟨hxv, hcvx, _⟩
            exact BalancedColoring.mem_colorNeighbors.mpr ⟨hxv, hcvx⟩
        _ = t := c.card_colorNeighbors v a
    calc ∑ b ∈ Finset.univ.erase a, w u v a b
        ≤ ∑ b ∈ Finset.univ.erase a, ((S1 b).card + (S2 b).card) := Finset.sum_le_sum hpt
      _ = ∑ b ∈ Finset.univ.erase a, (S1 b).card + ∑ b ∈ Finset.univ.erase a, (S2 b).card :=
          Finset.sum_add_distrib
      _ ≤ 2 * t := by omega
  let VW := Finset.univ \ W
  -- Upper bound via `tutte_berge_weighted_le`
  have hUB : ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b ≤
      6 * (q - 1) * n * m * t ^ 2 := by
    have hpair_ub : ∀ u ∈ VW, ∀ v ∈ VW.erase u,
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b ≤ 6 * (q - 1) * t := by
      intro u hu v hv
      rcases hTB u hu v hv with ⟨S, comps, hdisj, hnc, htb⟩
      exact tutte_berge_weighted_le (w u v) (hw_sym u v) (hw_deg u v) S comps hdisj hnc htb
    have hcard_pairs : (∑ u ∈ VW, (VW.erase u).card) ≤ n * (n - 1) := by
      calc _ ≤ ∑ u ∈ (Finset.univ : Finset (Fin n)), (Finset.univ.erase u).card := by
            calc ∑ u ∈ VW, (VW.erase u).card
                ≤ ∑ u ∈ VW, (Finset.univ.erase u).card :=
                  Finset.sum_le_sum fun u _ => Finset.card_le_card (Finset.erase_subset_erase u (Finset.subset_univ VW))
              _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ VW)
        _ = n * (n - 1) := by simp [Finset.card_erase_of_mem]
    calc ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b
        ≤ ∑ u ∈ VW, ∑ _v ∈ VW.erase u, (6 * (q - 1) * t) :=
          Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hpair_ub u hu v hv
      _ = (∑ u ∈ VW, (VW.erase u).card) * (6 * (q - 1) * t) := by
          simp_rw [Finset.sum_const, smul_eq_mul, ← Finset.sum_mul]
      _ ≤ (n * (n - 1)) * (6 * (q - 1) * t) := Nat.mul_le_mul_right _ hcard_pairs
      _ = 6 * (q - 1) * n * m * t ^ 2 := by
          have hn1 : n - 1 = m * t := by omega
          rw [hn1]; ring
  -- Lower bound via ordered bichromatic C0-cherries (x, u, v) avoiding W
  let AllT : Finset (Fin n × Fin n × Fin n) := Finset.univ.filter (fun p =>
    p.2.1 ≠ p.1 ∧ p.2.2 ≠ p.1 ∧ p.2.1 ≠ p.2.2 ∧
    c.color p.1 p.2.1 ∈ C0 ∧ c.color p.1 p.2.2 ∈ C0 ∧
    c.color p.1 p.2.1 ≠ c.color p.1 p.2.2)
  let GoodT : Finset (Fin n × Fin n × Fin n) :=
    AllT.filter (fun p => p.1 ∉ W ∧ p.2.1 ∉ W ∧ p.2.2 ∉ W)
  have hGood_sum : 2 * GoodT.card ≤
      ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b := by
    have hpair_eq : ∀ u ∈ VW, ∀ v ∈ VW.erase u,
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b =
        2 * (Finset.univ.filter (fun x : Fin n =>
          x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
          c.color u x ≠ c.color v x)).card := by
      intro u _ v _
      unfold w
      simp_rw [Finset.card_filter]
      have hfix : ∀ (x : Fin n),
          ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
            (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
              a ∈ C0 ∧ b ∈ C0 then 1 else 0) =
          2 * (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
              c.color u x ≠ c.color v x then 1 else 0) := by
        intro x
        by_cases hx : x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
            c.color u x ≠ c.color v x
        · rcases hx with ⟨hxW, hxu, hxv, hc1, hc2, hne⟩
          have hx' : x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
              c.color u x ≠ c.color v x := ⟨hxW, hxu, hxv, hc1, hc2, hne⟩
          rw [if_pos hx', mul_one]
          let c1 := c.color u x; let c2 := c.color v x
          have hsub : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) ∧ a ∈ C0 ∧ b ∈ C0 then 1 else 0) =
              ∑ a ∈ ({c1, c2} : Finset (Fin m)), ∑ b ∈ Finset.univ.erase a,
                (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                  ((c1 = a ∧ c2 = b) ∨ (c1 = b ∧ c2 = a)) ∧ a ∈ C0 ∧ b ∈ C0 then 1 else 0) := by
            symm; refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
            simp only [mem_insert, mem_singleton, not_or] at ha
            exact Finset.sum_eq_zero fun b _ => by simp [Ne.symm ha.1, Ne.symm ha.2]
          rw [hsub, Finset.sum_pair hne]
          have ht1 : ∑ b ∈ Finset.univ.erase c1,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c1 = c1 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c1)) ∧ c1 ∈ C0 ∧ b ∈ C0 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c2]
            · exact if_pos ⟨hxW, hxu, hxv, Or.inl ⟨rfl, rfl⟩, hc1, hc2⟩
            · intro b hb hbc2
              have hbc1 : b ≠ c1 := (Finset.mem_erase.mp hb).1
              simp [Ne.symm hbc2, Ne.symm hbc1]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ c2⟩)).elim
          have ht2 : ∑ b ∈ Finset.univ.erase c2,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c1 = c2 ∧ c2 = b) ∨ (c1 = b ∧ c2 = c2)) ∧ c2 ∈ C0 ∧ b ∈ C0 then 1 else 0) = 1 := by
            rw [Finset.sum_eq_single c1]
            · exact if_pos ⟨hxW, hxu, hxv, Or.inr ⟨rfl, rfl⟩, hc2, hc1⟩
            · intro b hb hbc1
              have hbc2 : b ≠ c2 := (Finset.mem_erase.mp hb).1
              simp [Ne.symm hbc1, Ne.symm hbc2]
            · intro h; exact (h (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ c1⟩)).elim
          exact (congrArg₂ (· + ·) ht1 ht2).trans rfl
        · rw [if_neg hx, mul_zero]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
          have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
          have hf : ¬ (x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
              ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
              a ∈ C0 ∧ b ∈ C0) := by
            rintro ⟨hxW, hxu, hxv, hor, ha0, hb0⟩
            rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hx ⟨hxW, hxu, hxv, ha0, hb0, hab⟩
            · exact hx ⟨hxW, hxu, hxv, hb0, ha0, hab.symm⟩
          simp [hf]
      have hmid := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun x _ => hfix x
      calc _ = ∑ x : Fin n, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
              (if x ∉ W ∧ x ≠ u ∧ x ≠ v ∧
                ((c.color u x = a ∧ c.color v x = b) ∨ (c.color u x = b ∧ c.color v x = a)) ∧
                a ∈ C0 ∧ b ∈ C0 then 1 else 0) := by
            calc _ = ∑ a : Fin m, ∑ x : Fin n, ∑ b ∈ Finset.univ.erase a, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = _ := Finset.sum_comm
        _ = _ := hmid.trans (Finset.mul_sum Finset.univ _ 2).symm
    have hsum_eq : ∑ u ∈ VW, ∑ v ∈ VW.erase u, ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, w u v a b =
        2 * ∑ u ∈ VW, ∑ v ∈ VW.erase u,
          (Finset.univ.filter (fun x : Fin n =>
            x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
            c.color u x ≠ c.color v x)).card := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => hpair_eq u hu v hv
    rw [hsum_eq]
    refine Nat.mul_le_mul_left 2 ?_
    have hG_eq : GoodT.card = ∑ u ∈ VW, ∑ v ∈ VW.erase u,
        (Finset.univ.filter (fun x : Fin n =>
          x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
          c.color u x ≠ c.color v x)).card := by
      let S_uv (u v : Fin n) : Finset (Fin n × Fin n × Fin n) :=
        (Finset.univ.filter (fun x : Fin n =>
          x ∉ W ∧ x ≠ u ∧ x ≠ v ∧ c.color u x ∈ C0 ∧ c.color v x ∈ C0 ∧
          c.color u x ≠ c.color v x)).image (fun x => (x, u, v))
      have hun : GoodT = VW.biUnion (fun u => (VW.erase u).biUnion (fun v => S_uv u v)) := by
        ext ⟨x, u, v⟩
        simp only [GoodT, AllT, S_uv, VW, mem_filter, mem_univ, true_and, mem_biUnion,
          mem_sdiff, mem_erase, mem_image, Prod.mk.injEq, c.symm x u, c.symm x v]
        constructor
        · rintro ⟨⟨hux, hvx, huv, h1, h2, hne⟩, hxW, huW, hvW⟩
          exact ⟨u, huW, v, ⟨huv.symm, hvW⟩, x, ⟨hxW, hux.symm, hvx.symm, h1, h2, hne⟩, rfl, rfl, rfl⟩
        · rintro ⟨u', huW, v', ⟨hvu, hvW⟩, x', ⟨hxW, hxu, hxv, h1, h2, hne⟩, rfl, rfl, rfl⟩
          exact ⟨⟨hxu.symm, hxv.symm, hvu.symm, h1, h2, hne⟩, hxW, huW, hvW⟩
      rw [hun, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun v _ =>
            Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
        · intro v₁ _ v₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne ((Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2)
      · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p h1 h2
        rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
        rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
        rcases Finset.mem_image.mp hp1 with ⟨_, _, e1⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, e2⟩
        exact hne ((Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).1)
    exact le_of_eq hG_eq
  -- Count AllT = n * m0 * (m0 - 1) * t^2 and each bad slice ≤ W.card * m0 * (m0 - 1) * t^2
  have hslice_x : ∀ x : Fin n,
      (AllT.filter (fun p => p.1 = x)).card = m0 * (m0 - 1) * t ^ 2 := by
    intro x
    let img := C0.biUnion (fun a => (C0.erase a).biUnion (fun b =>
      (c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2))))
    have heq : AllT.filter (fun p => p.1 = x) = img := by
      ext ⟨x', u, v⟩
      simp only [AllT, img, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
        mem_image, Finset.mem_product, BalancedColoring.mem_colorNeighbors, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hux, hvx, _, h1, h2, hne⟩, hx_eq⟩
        subst x'
        exact ⟨c.color x u, h1, c.color x v, ⟨hne.symm, h2⟩, (u, v), ⟨⟨hux, rfl⟩, ⟨hvx, rfl⟩⟩, rfl, rfl, rfl⟩
      · rintro ⟨a, ha0, b, ⟨hba, hb0⟩, ⟨u', v'⟩, ⟨⟨hu', hcu⟩, ⟨hv', hcv⟩⟩, rfl, rfl, rfl⟩
        have huv : u' ≠ v' := fun h => hba (by rw [← hcv, ← h, hcu])
        exact ⟨⟨hu', hv', huv, hcu ▸ ha0, hcv ▸ hb0, by rw [hcu, hcv]; exact hba.symm⟩, rfl⟩
    rw [heq, Finset.card_biUnion]
    · have hterm : ∀ a ∈ C0,
          ((C0.erase a).biUnion (fun b =>
            (c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2)))).card =
          (m0 - 1) * t ^ 2 := by
        intro a ha0
        rw [Finset.card_biUnion]
        · have : ∀ b ∈ C0.erase a,
              ((c.colorNeighbors x a ×ˢ c.colorNeighbors x b).image (fun q => (x, q.1, q.2))).card = t ^ 2 := by
            intro b _
            rw [Finset.card_image_of_injective _ (fun q1 q2 h => (Prod.mk.inj h).2),
              Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]; ring
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem ha0, hC0]
        · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_image.mp h1 with ⟨⟨u1, v1⟩, hq1, e1⟩
          rcases Finset.mem_image.mp h2 with ⟨⟨u2, v2⟩, hq2, e2⟩
          have hv_eq : v1 = v2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2
          have hb1 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq1).2).2
          have hb2 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq2).2).2
          exact hne (hb1.symm.trans (hv_eq ▸ hb2))
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hC0]; ring
    · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
      rcases Finset.mem_image.mp hp1 with ⟨⟨u1, v1⟩, hq1, e1⟩
      rcases Finset.mem_image.mp hp2 with ⟨⟨u2, v2⟩, hq2, e2⟩
      have hu_eq : u1 = u2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).1
      have ha1 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq1).1).2
      have ha2 := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_product.mp hq2).1).2
      exact hne (ha1.symm.trans (hu_eq ▸ ha2))
  have hslice_u : ∀ u : Fin n,
      (AllT.filter (fun p => p.2.1 = u)).card = m0 * (m0 - 1) * t ^ 2 := by
    intro u
    let img := C0.biUnion (fun a => (C0.erase a).biUnion (fun b =>
      (c.colorNeighbors u a).biUnion (fun x =>
        (c.colorNeighbors x b).image (fun v => (x, u, v)))))
    have heq : AllT.filter (fun p => p.2.1 = u) = img := by
      ext ⟨x, u', v⟩
      simp only [AllT, img, mem_filter, mem_univ, true_and, mem_biUnion, mem_erase,
        mem_image, BalancedColoring.mem_colorNeighbors, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hux, hvx, _, h1, h2, hne⟩, hu_eq⟩
        subst u'
        exact ⟨c.color x u, h1, c.color x v, ⟨hne.symm, h2⟩, x, ⟨hux.symm, c.symm u x⟩,
          v, ⟨hvx, rfl⟩, rfl, rfl, rfl⟩
      · rintro ⟨a, ha0, b, ⟨hba, hb0⟩, x', ⟨hx', hcx⟩, v', ⟨hv', hcv⟩, rfl, rfl, rfl⟩
        have hcx' : c.color x' u = a := (c.symm x' u).trans hcx
        have huv : u ≠ v' := by
          intro h; subst v'; rw [c.symm x' u] at hcv; exact hba (hcv.symm.trans hcx)
        exact ⟨⟨hx'.symm, hv', huv, hcx' ▸ ha0, hcv ▸ hb0, by rw [hcx', hcv]; exact hba.symm⟩, rfl⟩
    rw [heq, Finset.card_biUnion]
    · have hterm : ∀ a ∈ C0,
          ((C0.erase a).biUnion (fun b =>
            (c.colorNeighbors u a).biUnion (fun x =>
              (c.colorNeighbors x b).image (fun v => (x, u, v))))).card = (m0 - 1) * t ^ 2 := by
        intro a ha0
        rw [Finset.card_biUnion]
        · have htb : ∀ b ∈ C0.erase a,
              ((c.colorNeighbors u a).biUnion (fun x =>
                (c.colorNeighbors x b).image (fun v => (x, u, v)))).card = t ^ 2 := by
            intro b _
            rw [Finset.card_biUnion]
            · have : ∀ x ∈ c.colorNeighbors u a,
                  ((c.colorNeighbors x b).image (fun v => (x, u, v))).card = t := fun x _ => by
                rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj (Prod.mk.inj h).2).2),
                  c.card_colorNeighbors]
              rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, c.card_colorNeighbors]; ring
            · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
              rcases Finset.mem_image.mp h1 with ⟨_, _, e1⟩
              rcases Finset.mem_image.mp h2 with ⟨_, _, e2⟩
              exact hne ((Prod.mk.inj (e1.trans e2.symm)).1)
          rw [Finset.sum_congr rfl htb, Finset.sum_const, smul_eq_mul,
            Finset.card_erase_of_mem ha0, hC0]
        · intro b₁ _ b₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
          rcases Finset.mem_biUnion.mp h1 with ⟨x1, _, hp1⟩
          rcases Finset.mem_biUnion.mp h2 with ⟨x2, _, hp2⟩
          rcases Finset.mem_image.mp hp1 with ⟨v1, hv1, e1⟩
          rcases Finset.mem_image.mp hp2 with ⟨v2, hv2, e2⟩
          have hx_eq : x1 = x2 := (Prod.mk.inj (e1.trans e2.symm)).1
          have hv_eq : v1 = v2 := (Prod.mk.inj (Prod.mk.inj (e1.trans e2.symm)).2).2
          subst hx_eq; subst hv_eq
          exact hne ((BalancedColoring.mem_colorNeighbors.mp hv1).2.symm.trans
            (BalancedColoring.mem_colorNeighbors.mp hv2).2)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hC0]; ring
    · intro a₁ _ a₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_biUnion.mp h1 with ⟨_, _, hp1⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨_, _, hp2⟩
      rcases Finset.mem_biUnion.mp hp1 with ⟨x1, hx1, hpp1⟩
      rcases Finset.mem_biUnion.mp hp2 with ⟨x2, hx2, hpp2⟩
      rcases Finset.mem_image.mp hpp1 with ⟨_, _, e1⟩
      rcases Finset.mem_image.mp hpp2 with ⟨_, _, e2⟩
      have hx_eq : x1 = x2 := (Prod.mk.inj (e1.trans e2.symm)).1
      subst hx_eq
      exact hne ((BalancedColoring.mem_colorNeighbors.mp hx1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp hx2).2)
  have hAll_card : AllT.card = n * (m0 * (m0 - 1) * t ^ 2) := by
    have hun : AllT = Finset.univ.biUnion (fun x => AllT.filter (fun p => p.1 = x)) := by
      ext p; simp [mem_biUnion]
    rw [hun, Finset.card_biUnion]
    · simp [hslice_x]
    · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hBadX : (AllT.filter (fun p => p.1 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
    have hun : AllT.filter (fun p => p.1 ∈ W) = W.biUnion (fun x => AllT.filter (fun p => p.1 = x)) := by
      ext p; simp only [mem_filter, mem_biUnion]; constructor
      · rintro ⟨hp, hx⟩; exact ⟨p.1, hx, hp, rfl⟩
      · rintro ⟨x, hx, hp, rfl⟩; exact ⟨hp, hx⟩
    rw [hun, Finset.card_biUnion]
    · simp [hslice_x]
    · intro x₁ _ x₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hBadU : (AllT.filter (fun p => p.2.1 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
    have hun : AllT.filter (fun p => p.2.1 ∈ W) = W.biUnion (fun u => AllT.filter (fun p => p.2.1 = u)) := by
      ext p; simp only [mem_filter, mem_biUnion]; constructor
      · rintro ⟨hp, hu⟩; exact ⟨p.2.1, hu, hp, rfl⟩
      · rintro ⟨u, hu, hp, rfl⟩; exact ⟨hp, hu⟩
    rw [hun, Finset.card_biUnion]
    · simp [hslice_u]
    · intro u₁ _ u₂ _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hBadV : (AllT.filter (fun p => p.2.2 ∈ W)).card = W.card * (m0 * (m0 - 1) * t ^ 2) := by
    have hbij : (AllT.filter (fun p => p.2.2 ∈ W)).card = (AllT.filter (fun p => p.2.1 ∈ W)).card := by
      refine Finset.card_bij (fun p _ => (p.1, p.2.2, p.2.1)) ?_ ?_ ?_
      · intro ⟨x, u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨ha, hvW⟩
        rcases (Finset.mem_filter.mp ha).2 with ⟨hux, hvx, huv, h1, h2, hne⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hvx, hux, huv.symm, h2, h1, hne.symm⟩, hvW⟩
      · intro ⟨x1, u1, v1⟩ _ ⟨x2, u2, v2⟩ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        rcases Prod.mk.inj h2 with ⟨h21, h22⟩
        exact Prod.ext h1 (Prod.ext h22 h21)
      · intro ⟨x, u, v⟩ hp
        rcases Finset.mem_filter.mp hp with ⟨ha, huW⟩
        rcases (Finset.mem_filter.mp ha).2 with ⟨hux, hvx, huv, h1, h2, hne⟩
        exact ⟨(x, v, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hvx, hux, huv.symm, h2, h1, hne.symm⟩, huW⟩, rfl⟩
    rw [hbij, hBadU]
  have hGood_lb : (n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2 ≤ GoodT.card := by
    have hsub : AllT \ GoodT ⊆
        AllT.filter (fun p => p.1 ∈ W) ∪ AllT.filter (fun p => p.2.1 ∈ W) ∪
        AllT.filter (fun p => p.2.2 ∈ W) := by
      intro p hp
      rcases Finset.mem_sdiff.mp hp with ⟨hA, hG⟩
      by_cases h1 : p.1 ∈ W
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, h1⟩))
      · by_cases h2 : p.2.1 ∈ W
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h2⟩))
        · have h3 : p.2.2 ∈ W := by
            by_contra h3; exact hG (Finset.mem_filter.mpr ⟨hA, h1, h2, h3⟩)
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, h3⟩)
    have h1 := Finset.card_union_le (AllT.filter (fun p => p.1 ∈ W) ∪ AllT.filter (fun p => p.2.1 ∈ W))
      (AllT.filter (fun p => p.2.2 ∈ W))
    have h2 := Finset.card_union_le (AllT.filter (fun p => p.1 ∈ W)) (AllT.filter (fun p => p.2.1 ∈ W))
    have hbad_le := le_trans (Finset.card_le_card hsub) (le_trans h1 (Nat.add_le_add_right h2 _))
    rw [hBadX, hBadU, hBadV] at hbad_le
    have hsd := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ AllT : GoodT ⊆ AllT)
    rw [hAll_card] at hsd
    have h3W : 3 * W.card ≤ 3 * (q + 2) * s := by nlinarith
    have hmul : (3 * W.card) * (m0 * (m0 - 1) * t ^ 2) ≤ (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) :=
      Nat.mul_le_mul_right _ h3W
    have hdiff_eq : (n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2 =
        n * (m0 * (m0 - 1) * t ^ 2) - (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) := by
      have : (n - 3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) =
          n * (m0 * (m0 - 1) * t ^ 2) - (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) :=
        Nat.sub_mul n (3 * (q + 2) * s) (m0 * (m0 - 1) * t ^ 2)
      calc (n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2
          = (n - 3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) := by ring
        _ = _ := this
    rw [hdiff_eq]
    have : W.card * (m0 * (m0 - 1) * t ^ 2) + W.card * (m0 * (m0 - 1) * t ^ 2) +
        W.card * (m0 * (m0 - 1) * t ^ 2) = (3 * W.card) * (m0 * (m0 - 1) * t ^ 2) := by ring
    have hbad3 : (AllT \ GoodT).card ≤ (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) :=
      le_trans hbad_le (by rw [this]; exact hmul)
    have hsub_eq : n * (m0 * (m0 - 1) * t ^ 2) - (3 * (q + 2) * s) * (m0 * (m0 - 1) * t ^ 2) ≤
        GoodT.card := by
      have hsd' : (AllT \ GoodT).card + GoodT.card = n * (m0 * (m0 - 1) * t ^ 2) := by
        exact hsd
      omega
    exact hsub_eq
  have hcomb : 2 * t ^ 2 * ((n - 3 * (q + 2) * s) * m0 * (m0 - 1)) ≤
      2 * t ^ 2 * (3 * (q - 1) * n * m) := by
    calc _ = 2 * ((n - 3 * (q + 2) * s) * m0 * (m0 - 1) * t ^ 2) := by ring
      _ ≤ 2 * GoodT.card := Nat.mul_le_mul_left 2 hGood_lb
      _ ≤ _ := hGood_sum
      _ ≤ 6 * (q - 1) * n * m * t ^ 2 := hUB
      _ = 2 * t ^ 2 * (3 * (q - 1) * n * m) := by ring
  have hcancel := Nat.le_of_mul_le_mul_left hcomb (by positivity : 0 < 2 * t ^ 2)
  omega

/-! ### 13. Breakthrough 3: Linear-Branching Mixed Cherry Cascade (`r^{2/3} → √(r log r)`) -/

/-- **Breakthrough 3 (Exact Closed-Form Unrolling for Repaired Linear-Branching Mixed Cherry Cascade)**:
Accounting for all `3 * S l - 2 * S (l - 1)` closing colors in `B_l` (`C(W) \ C_{l-1}`), for any sequence `S`
with `S 0 = 0` satisfying
`3 * m0 * S l ≥ m0 * (4 * S (l - 1) + m0 - 3) - 3 * (12 * (L - l) + 16) * s` for `1 ≤ l ≤ L`,
we have
`3^L * m0 * S L ≥ (4^L - 3^L) * m0 * (m0 - 3) - 3 * ((12 * L - 32) * 4^L + 32 * 3^L) * s`. -/
theorem mixed_cherry_cascade_unroll {m0 s L : ℕ} (S : ℕ → ℤ)
    (hS0 : S 0 = 0)
    (hstep : ∀ l : ℕ, 1 ≤ l → l ≤ L →
      (m0 : ℤ) * (4 * S (l - 1) + (m0 : ℤ) - 3) - 3 * (12 * ((L - l : ℕ) : ℤ) + 16) * (s : ℤ) ≤
      3 * (m0 : ℤ) * S l) :
    ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * (m0 : ℤ) * ((m0 : ℤ) - 3) -
      3 * ((12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L) * (s : ℤ) ≤
      (3 : ℤ) ^ L * (m0 : ℤ) * S L := by
  have hind : ∀ j : ℕ, j ≤ L →
      ((4 : ℤ) ^ j - (3 : ℤ) ^ j) * (m0 : ℤ) * ((m0 : ℤ) - 3) -
        3 * ((12 * ((L - j : ℕ) : ℤ) + 16) * ((4 : ℤ) ^ j - (3 : ℤ) ^ j) +
          12 * (((j : ℤ) - 4) * (4 : ℤ) ^ j + 4 * (3 : ℤ) ^ j)) * (s : ℤ) ≤
        (3 : ℤ) ^ j * (m0 : ℤ) * S j := by
    intro j
    induction j with
    | zero =>
      intro _; simp [hS0]
    | succ j ih =>
      intro hjL
      have hprev := ih (Nat.le_of_succ_le hjL)
      have hs := hstep (j + 1) (Nat.succ_pos j) hjL
      simp only [Nat.add_sub_cancel] at hs
      have hLj : ((L - j : ℕ) : ℤ) = ((L - (j + 1) : ℕ) : ℤ) + 1 := by
        exact_mod_cast (show L - j = L - (j + 1) + 1 by omega)
      have hpow4 : (4 : ℤ) ^ (j + 1) = 4 * (4 : ℤ) ^ j := by ring
      have hpow3 : (3 : ℤ) ^ (j + 1) = 3 * (3 : ℤ) ^ j := by ring
      have h3nn : (0 : ℤ) ≤ (3 : ℤ) ^ j := by positivity
      have hprev4 := mul_le_mul_of_nonneg_left hprev (by norm_num : (0 : ℤ) ≤ 4)
      have hs3 := mul_le_mul_of_nonneg_left hs h3nn
      have hident :
          4 * (((4 : ℤ) ^ j - (3 : ℤ) ^ j) * (m0 : ℤ) * ((m0 : ℤ) - 3) -
            3 * ((12 * ((L - j : ℕ) : ℤ) + 16) * ((4 : ℤ) ^ j - (3 : ℤ) ^ j) +
              12 * (((j : ℤ) - 4) * (4 : ℤ) ^ j + 4 * (3 : ℤ) ^ j)) * (s : ℤ)) +
          (3 : ℤ) ^ j * ((m0 : ℤ) * ((m0 : ℤ) - 3) - 3 * (12 * ((L - (j + 1) : ℕ) : ℤ) + 16) * (s : ℤ)) =
          ((4 : ℤ) ^ (j + 1) - (3 : ℤ) ^ (j + 1)) * (m0 : ℤ) * ((m0 : ℤ) - 3) -
            3 * ((12 * ((L - (j + 1) : ℕ) : ℤ) + 16) * ((4 : ℤ) ^ (j + 1) - (3 : ℤ) ^ (j + 1)) +
              12 * ((((j + 1 : ℕ) : ℤ) - 4) * (4 : ℤ) ^ (j + 1) + 4 * (3 : ℤ) ^ (j + 1))) * (s : ℤ) := by
        push_cast; rw [hLj, hpow4, hpow3]; ring
      have hrhs : 4 * ((3 : ℤ) ^ j * (m0 : ℤ) * S j) +
          (3 : ℤ) ^ j * ((m0 : ℤ) * ((m0 : ℤ) - 3) - 3 * (12 * ((L - (j + 1) : ℕ) : ℤ) + 16) * (s : ℤ)) =
          (3 : ℤ) ^ j * ((m0 : ℤ) * (4 * S j + (m0 : ℤ) - 3) - 3 * (12 * ((L - (j + 1) : ℕ) : ℤ) + 16) * (s : ℤ)) := by
        ring
      have hrhs2 : (3 : ℤ) ^ j * (3 * (m0 : ℤ) * S (j + 1)) = (3 : ℤ) ^ (j + 1) * (m0 : ℤ) * S (j + 1) := by
        rw [hpow3]; ring
      linarith
  have hfin := hind L (le_refl L)
  simp only [Nat.sub_self, CharP.cast_eq_zero, mul_zero, zero_add] at hfin
  have hsimp : (16 * ((4 : ℤ) ^ L - (3 : ℤ) ^ L) + 12 * (((L : ℤ) - 4) * (4 : ℤ) ^ L + 4 * (3 : ℤ) ^ L)) =
      (12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L := by ring
  rw [hsimp] at hfin
  exact hfin

/-- **Breakthrough 3 Contradiction Corollary**: under the closed-form threshold, `S L ≤ s` is impossible. -/
theorem mixed_cherry_cascade_contra {m0 s L : ℕ} (S : ℕ → ℤ)
    (hS0 : S 0 = 0)
    (hstep : ∀ l : ℕ, 1 ≤ l → l ≤ L →
      (m0 : ℤ) * (4 * S (l - 1) + (m0 : ℤ) - 3) - 3 * (12 * ((L - l : ℕ) : ℤ) + 16) * (s : ℤ) ≤
      3 * (m0 : ℤ) * S l)
    (hSL : S L ≤ (s : ℤ))
    (hcond : (3 * ((12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L) + (3 : ℤ) ^ L * (m0 : ℤ)) * (s : ℤ) <
      ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * (m0 : ℤ) * ((m0 : ℤ) - 3)) :
    False := by
  have hun := mixed_cherry_cascade_unroll S hS0 hstep
  have hcoeff_nn : (0 : ℤ) ≤ (3 : ℤ) ^ L * (m0 : ℤ) := by positivity
  have hSLm : (3 : ℤ) ^ L * (m0 : ℤ) * S L ≤ (3 : ℤ) ^ L * (m0 : ℤ) * (s : ℤ) :=
    mul_le_mul_of_nonneg_left hSL hcoeff_nn
  linarith

/-- **Breakthrough 3 `O(√(r log r))` Sufficient Condition**:
If `m0 ≥ 4`, `s ≥ 1`, `L ≥ 3`, `4 * 3^L * s < 4^L * (m0 - 3)`, and `72 * L * s < m0 * (m0 - 3)`,
then the exact closed-form condition of `mixed_cherry_cascade_contra` holds automatically. -/
lemma mixed_cherry_cascade_sqrt_log_sufficient {m0 s L : ℕ}
    (hm0 : 4 ≤ m0) (hs : 1 ≤ s) (hL : 3 ≤ L)
    (hpow_big : 4 * 3 ^ L * s < 4 ^ L * (m0 - 3))
    (hquad : 72 * L * s < m0 * (m0 - 3)) :
    (3 * ((12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L) + (3 : ℤ) ^ L * (m0 : ℤ)) * (s : ℤ) <
      ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * (m0 : ℤ) * ((m0 : ℤ) - 3) := by
  have h234 : ∀ k : ℕ, 3 ≤ k → 2 * 3 ^ k ≤ 4 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 2
      · subst hk2; norm_num
      · have hprev := ih (by omega)
        have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        omega
  have hL_pow : ∀ k : ℕ, 3 ≤ k → 36 * k * 3 ^ k ≤ 96 * (4 ^ k - 3 ^ k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk2 : k = 2
      · subst hk2; norm_num
      · have hk3 : 3 ≤ k := by omega
        have hprev := ih hk3
        have h23 := h234 k hk3
        have hle_k : 3 ^ k ≤ 4 ^ k := by omega
        have hle_k1 : 3 ^ (k + 1) ≤ 4 ^ (k + 1) := by
          have := h234 (k + 1) (by omega); omega
        have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
        have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by ring
        zify [hle_k, hle_k1] at hprev ⊢
        have h23Z : (2 : ℤ) * (3 : ℤ) ^ k ≤ (4 : ℤ) ^ k := by exact_mod_cast h23
        nlinarith
  have h3le4 : 3 ^ L ≤ 4 ^ L := by have := h234 L hL; omega
  have h23Z : (2 : ℤ) * (3 : ℤ) ^ L ≤ (4 : ℤ) ^ L := by exact_mod_cast h234 L hL
  have h36_le : 3 * ((12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L) ≤
      36 * (L : ℤ) * ((4 : ℤ) ^ L - (3 : ℤ) ^ L) := by
    have hZ := hL_pow L hL
    zify [h3le4] at hZ
    linarith
  have hpowZ : 4 * (3 : ℤ) ^ L * (s : ℤ) < (4 : ℤ) ^ L * ((m0 : ℤ) - 3) := by
    have : ((4 * 3 ^ L * s : ℕ) : ℤ) < ((4 ^ L * (m0 - 3) : ℕ) : ℤ) := by exact_mod_cast hpow_big
    push_cast [(show 3 ≤ m0 by omega)] at this; exact this
  have hquadZ : 72 * (L : ℤ) * (s : ℤ) < (m0 : ℤ) * ((m0 : ℤ) - 3) := by
    have : ((72 * L * s : ℕ) : ℤ) < ((m0 * (m0 - 3) : ℕ) : ℤ) := by exact_mod_cast hquad
    push_cast [(show 3 ≤ m0 by omega)] at this; exact this
  have hsZ : (0 : ℤ) ≤ s := by positivity
  have hm0p : (0 : ℤ) < m0 := by exact_mod_cast (by omega : 0 < m0)
  have hm03p : (0 : ℤ) < (m0 : ℤ) - 3 := by
    have : (4 : ℤ) ≤ m0 := by exact_mod_cast hm0
    linarith
  have hdiff_pos : (0 : ℤ) < (4 : ℤ) ^ L - (3 : ℤ) ^ L := by
    have h3p : (0 : ℤ) < (3 : ℤ) ^ L := by positivity
    linarith
  have hterm1 : 2 * (3 * ((12 * (L : ℤ) - 32) * (4 : ℤ) ^ L + 32 * (3 : ℤ) ^ L) * (s : ℤ)) <
      ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * (m0 : ℤ) * ((m0 : ℤ) - 3) := by
    have hmul1 := mul_le_mul_of_nonneg_right h36_le hsZ
    have hmul2 := mul_lt_mul_of_pos_left hquadZ hdiff_pos
    linarith
  have hterm2 : 2 * ((3 : ℤ) ^ L * (m0 : ℤ) * (s : ℤ)) <
      ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * (m0 : ℤ) * ((m0 : ℤ) - 3) := by
    have h4le : (4 : ℤ) ^ L ≤ 2 * ((4 : ℤ) ^ L - (3 : ℤ) ^ L) := by linarith
    have hstep1 : 4 * (3 : ℤ) ^ L * (s : ℤ) < 2 * ((4 : ℤ) ^ L - (3 : ℤ) ^ L) * ((m0 : ℤ) - 3) :=
      lt_of_lt_of_le hpowZ (mul_le_mul_of_nonneg_right h4le (le_of_lt hm03p))
    nlinarith
  linarith

/-! ### 14. Breakthrough 4: Independent Maps Collision Bound & Cluster-Expansion LLL -/

/-- **Breakthrough 4 (Zero-Error Independent-Map Collision Bound)**:
In the space of all functions `f : Fin k → Fin n`, for any two distinct graph edges
`s(u1, v1) ≠ s(u2, v2)` (`u1 ≠ v1`, `u2 ≠ v2`), the number of functions whose images
assign the same color to both edges (with distinct endpoints for each edge) is at most
`m * n ^ (k - 2) * t ^ 2` — exact, unified, and holding for ALL `t ≥ 1` with zero error term! -/
theorem card_fun_color_coll_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (u1 v1 u2 v2 : Fin k) (h1 : u1 ≠ v1) (h2 : u2 ≠ v2) (hne : s(u1, v1) ≠ s(u2, v2)) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter (fun f =>
      f u1 ≠ f v1 ∧ f u2 ≠ f v2 ∧ c.color (f u1) (f v1) = c.color (f u2) (f v2))).card ≤
      m * n ^ (k - 2) * t ^ 2 := by
  classical
  -- In all cases (disjoint or adjacent), choose distinct p, q with anchors p', q' ∉ {p, q}
  have hex : ∃ (p p' q q' : Fin k),
      p ≠ q ∧ p ≠ p' ∧ p ≠ q' ∧ q ≠ p' ∧ q ≠ q' ∧
      s(u1, v1) = s(p', p) ∧ s(u2, v2) = s(q', q) := by
    by_cases h1a : u1 = u2
    · subst u2
      have hv : v1 ≠ v2 := fun h => hne (by rw [h])
      exact ⟨v1, u1, v2, u1, hv, h1.symm, h1.symm, h2.symm, h2.symm, rfl, rfl⟩
    · by_cases h1b : u1 = v2
      · subst v2
        have hv : v1 ≠ u2 := fun h => hne (by rw [h, Sym2.eq_swap])
        exact ⟨v1, u1, u2, u1, hv, h1.symm, h1.symm, h2, h2, rfl, Sym2.eq_swap⟩
      · by_cases h2a : v1 = u2
        · subst u2
          exact ⟨u1, v1, v2, v1, h1b, h1, h1, h2.symm, h2.symm, Sym2.eq_swap, rfl⟩
        · by_cases h2b : v1 = v2
          · subst v2
            exact ⟨u1, v1, u2, v1, h1a, h1, h1, h2, h2, Sym2.eq_swap, Sym2.eq_swap⟩
          · exact ⟨u1, v1, u2, v2, h1a, h1, h1b, Ne.symm h2a, h2, Sym2.eq_swap, Sym2.eq_swap⟩
  rcases hex with ⟨p, p', q, q', hpq, hpp', hpq', hqp', hqq', he1, he2⟩
  let Rest := {x : Fin k // x ≠ p ∧ x ≠ q}
  have hRest_card : Fintype.card Rest = k - 2 := by
    have hset : (Finset.univ.filter (fun x : Fin k => x ≠ p ∧ x ≠ q)) =
        (Finset.univ.erase p).erase q := by
      ext x; simp [and_comm]
    rw [Fintype.card_subtype, hset,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ, Fintype.card_fin]
    omega
  let Bad := (Finset.univ : Finset (Fin k → Fin n)).filter (fun f =>
    f u1 ≠ f v1 ∧ f u2 ≠ f v2 ∧ c.color (f u1) (f v1) = c.color (f u2) (f v2))
  let Target := (Finset.univ : Finset (Fin m × (Rest → Fin n))).biUnion (fun z =>
    (c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
      c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).image
      (fun ab => (z.1, z.2, ab.1, ab.2)))
  have hBad_sym : ∀ f : Fin k → Fin n,
      f ∈ Bad → f p ≠ f p' ∧ f q ≠ f q' ∧ c.color (f p') (f p) = c.color (f q') (f q) := by
    intro f hf
    rcases (Finset.mem_filter.mp hf).2 with ⟨hne1, hne2, hcol⟩
    have hc1 : f p ≠ f p' ∧ c.color (f p') (f p) = c.color (f u1) (f v1) := by
      rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne1.symm, rfl⟩
      · exact ⟨hne1, c.symm _ _⟩
    have hc2 : f q ≠ f q' ∧ c.color (f q') (f q) = c.color (f u2) (f v2) := by
      rcases Sym2.eq_iff.mp he2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hne2.symm, rfl⟩
      · exact ⟨hne2, c.symm _ _⟩
    exact ⟨hc1.1, hc2.1, hc1.2.trans (hcol.trans hc2.2.symm)⟩
  have hle_T : Bad.card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn
      (fun f => (c.color (f p') (f p), (fun x : Rest => f x.1), f p, f q)) ?_ ?_
    · intro f hf
      rcases hBad_sym f hf with ⟨hfp, hfq, hcol⟩
      refine Finset.mem_biUnion.mpr ⟨(c.color (f p') (f p), fun x : Rest => f x.1), Finset.mem_univ _, ?_⟩
      refine Finset.mem_image.mpr ⟨(f p, f q), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact BalancedColoring.mem_colorNeighbors.mpr ⟨hfp, rfl⟩
      · exact BalancedColoring.mem_colorNeighbors.mpr ⟨hfq, hcol.symm⟩
    · intro f1 _ f2 _ heq
      have hrest : (fun x : Rest => f1 x.1) = (fun x : Rest => f2 x.1) := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hp_eq : f1 p = f2 p := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      have hq_eq : f1 q = f2 q := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
      funext x
      by_cases hxp : x = p
      · subst hxp; exact hp_eq
      · by_cases hxq : x = q
        · subst hxq; exact hq_eq
        · exact congrFun hrest ⟨x, hxp, hxq⟩
  have hT_card : Target.card ≤ m * n ^ (k - 2) * t ^ 2 := by
    calc Target.card
        ≤ ∑ z : Fin m × (Rest → Fin n),
            ((c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
              c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).image
              (fun ab => (z.1, z.2, ab.1, ab.2))).card := Finset.card_biUnion_le
      _ ≤ ∑ z : Fin m × (Rest → Fin n), t ^ 2 := Finset.sum_le_sum fun z _ => by
            calc _ ≤ (c.colorNeighbors (z.2 ⟨p', hpp'.symm, hqp'.symm⟩) z.1 ×ˢ
                      c.colorNeighbors (z.2 ⟨q', hpq'.symm, hqq'.symm⟩) z.1).card :=
                    Finset.card_image_le
              _ = t * t := by rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]
              _ = t ^ 2 := by ring
      _ = m * n ^ (k - 2) * t ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              Fintype.card_fun, Fintype.card_fin, hRest_card, smul_eq_mul]
  exact le_trans hle_T hT_card

/-- **Breakthrough 4 (Cluster-Expansion LLL Exact Arithmetic Condition)**:
Whenever `256 * M_B < 27 * m` (`m > (256/27) * M_B ≈ 9.4815 * M_B`) and `t ≥ 188 * (v - 1) + 1`,
with `μ_A = 2 / n`, `μ_B = 1 / (3 * M_B)`, and `Z = 1 + (v - 1) * μ_A + M_B * μ_B`,
both Bissacot–Fernández–Procacci–Scoppola Cluster-Expansion LLL inequalities hold exactly! -/
theorem cluster_expansion_lll_arith {v M_B m t : ℕ}
    (_hv : 2 ≤ v) (hM : 1 ≤ M_B) (hm : 256 * M_B < 27 * m) (ht : 188 * (v - 1) + 1 ≤ t) :
    let n : ℚ := ((m * t + 1 : ℕ) : ℚ)
    let μA : ℚ := 2 / n
    let μB : ℚ := 1 / (3 * (M_B : ℚ))
    let Z : ℚ := 1 + ((v - 1 : ℕ) : ℚ) * μA + (M_B : ℚ) * μB
    (1 / n ≤ μA / Z ^ 2) ∧ ((m : ℚ) * (t : ℚ) ^ 2 / n ^ 2 ≤ μB / Z ^ 4) := by
  intro n μA μB Z
  have hm_ge : 10 ≤ m := by omega
  have hm_pos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  have hM_pos : (0 : ℚ) < M_B := by exact_mod_cast (by omega : 0 < M_B)
  have hn_pos : (0 : ℚ) < n := by
    dsimp [n]
    exact_mod_cast (by omega : 0 < m * t + 1)
  have hZ_pos : (0 : ℚ) < Z := by
    dsimp [Z, μA, μB]; positivity
  set ε : ℚ := ((v - 1 : ℕ) : ℚ) * μA
  have hZ_eq : Z = 4 / 3 + ε := by
    dsimp [Z, μB, ε]
    have : (M_B : ℚ) * (1 / (3 * (M_B : ℚ))) = 1 / 3 := by
      rw [mul_one_div, div_eq_div_iff (by positivity) (by norm_num)]
      ring
    rw [this]; ring
  have hε_nn : (0 : ℚ) ≤ ε := by dsimp [ε, μA]; positivity
  have h1782 : 1782 * (v - 1) * M_B ≤ m * t + 1 := by
    have h1 : 256 * M_B * (188 * (v - 1)) ≤ 27 * m * t :=
      Nat.mul_le_mul (le_of_lt hm) (by omega)
    nlinarith
  have h1782Q : (1782 : ℚ) * ((v - 1 : ℕ) : ℚ) * (M_B : ℚ) ≤ n := by
    dsimp [n]
    exact_mod_cast h1782
  have hε_ub : ε ≤ 1 / (891 * (M_B : ℚ)) := by
    dsimp [ε, μA]
    rw [mul_div_assoc', div_le_div_iff₀ hn_pos (by positivity)]
    linarith
  have hε_small : ε ≤ 1 / 891 := by
    have h1M : (1 : ℚ) ≤ M_B := by exact_mod_cast hM
    refine le_trans hε_ub ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  constructor
  · -- First CE-LLL inequality: 1/n ≤ μA / Z^2 <=> Z^2 ≤ 2
    have hZ_ub : Z ≤ 55 / 39 := by rw [hZ_eq]; linarith
    have hZ2_le : Z ^ 2 ≤ 2 := by nlinarith
    dsimp [μA]
    rw [div_div, div_le_div_iff₀ hn_pos (mul_pos hn_pos (pow_pos hZ_pos 2))]
    nlinarith
  · -- Second CE-LLL inequality: m * t^2 / n^2 ≤ μB / Z^4
    have h11ε : (4 / 3 + ε) ^ 4 ≤ (4 / 3) ^ 4 + 11 * ε := by
      have hdiff : ((4 / 3) ^ 4 + 11 * ε) - (4 / 3 + ε) ^ 4 =
          ε * (41 / 27 - 32 / 3 * ε - 16 / 3 * ε ^ 2 - ε ^ 3) := by ring
      have hpos_f : (0 : ℚ) ≤ 41 / 27 - 32 / 3 * ε - 16 / 3 * ε ^ 2 - ε ^ 3 := by nlinarith
      have : (0 : ℚ) ≤ ((4 / 3) ^ 4 + 11 * ε) - (4 / 3 + ε) ^ 4 := by
        rw [hdiff]; exact mul_nonneg hε_nn hpos_f
      linarith
    have hZ4_ub : Z ^ 4 ≤ (m : ℚ) / (3 * (M_B : ℚ)) := by
      rw [hZ_eq]
      have h11_le : 11 * ε ≤ 1 / (81 * (M_B : ℚ)) := by
        have := mul_le_mul_of_nonneg_left hε_ub (by norm_num : (0 : ℚ) ≤ 11)
        have hEq : (11 : ℚ) * (1 / (891 * (M_B : ℚ))) = 1 / (81 * (M_B : ℚ)) := by
          have hne : (M_B : ℚ) ≠ 0 := ne_of_gt hM_pos
          rw [mul_one_div, div_eq_div_iff (by positivity) (by positivity)]
          ring
        linarith
      have hmQ : (256 : ℚ) * (M_B : ℚ) + 1 ≤ 27 * (m : ℚ) := by
        have : 256 * M_B + 1 ≤ 27 * m := hm
        exact_mod_cast this
      have hmid : (4 / 3 : ℚ) ^ 4 + 1 / (81 * (M_B : ℚ)) ≤ (m : ℚ) / (3 * (M_B : ℚ)) := by
        have hsum : (4 / 3 : ℚ) ^ 4 + 1 / (81 * (M_B : ℚ)) =
            (256 * (M_B : ℚ) + 1) / (81 * (M_B : ℚ)) := by
          rw [show (4 / 3 : ℚ) ^ 4 = 256 / 81 by norm_num, div_add_div _ _ (by norm_num) (by positivity)]
          have hne : (M_B : ℚ) ≠ 0 := ne_of_gt hM_pos
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring
        rw [hsum, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hmt_lt : (m : ℚ) * (t : ℚ) ^ 2 / n ^ 2 ≤ 1 / (m : ℚ) := by
      have hn_def : n = (m : ℚ) * (t : ℚ) + 1 := by
        dsimp [n]; push_cast; ring
      rw [div_le_div_iff₀ (pow_pos hn_pos 2) hm_pos, hn_def]
      have ht_nn : (0 : ℚ) ≤ t := by positivity
      nlinarith
    have h1m_le : 1 / (m : ℚ) ≤ μB / Z ^ 4 := by
      dsimp [μB]
      rw [div_div, div_le_div_iff₀ hm_pos (mul_pos (by positivity) (pow_pos hZ_pos 4))]
      have hmul := mul_le_mul_of_nonneg_left hZ4_ub (by positivity : (0 : ℚ) ≤ 3 * (M_B : ℚ))
      have hne : (3 * (M_B : ℚ)) ≠ 0 := by positivity
      have hcancel : (3 * (M_B : ℚ)) * ((m : ℚ) / (3 * (M_B : ℚ))) = (m : ℚ) := by
        exact mul_div_cancel₀ (m : ℚ) hne
      linarith
    exact le_trans hmt_lt h1m_le

end Erdos811.Slack
