import Erdos811.PolygonWave6b

/-!
# Wave 7 + Wave 8: Restricted-Domain Dawson–Sankoff, Tripartite/Dirac/Prism Improvements, and Airtight `r K_3` Cascade

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`, `0 admit`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).

1. **Restricted-Domain Integer-Root Dawson–Sankoff Theorem (`Section 1`)**
   - `dawson_sankoff_nat`, `card_avoid_restricted_ds`, `chooseRm_exact`, `prob_rain_mul_eq`.
2. **Polygon 1-Factorization Restricted-Domain Engine & 5 New Odd-`m` Tripartite Disproofs (`Section 2`)**
   - Sound `M * ub(a,b,c) + M * (a*ub(a-1,b,c) + b*ub(a,b-1,c) + c*ub(a,b,c-1))` bound.
   - `not_hasBalancedRainbowProperty_K5_5_7`, `_K3_6_9`, `_K4_5_9`, `_K5_5_8`, `_K3_7_9` + `fc_` bridges.
3. **Airtight Weighted-3-Graph Linear-Branching Cascade (`Section 4`, repairs `v2.0` Theorem 5.1)**
   - `airtight_cascade_unroll`, `airtight_cascade_contra`, `airtight_cascade_benchmarks`.
   (Note: Cyclic/Prism/Dirac restricted-domain results live in `Erdos811.CantelliCyclicWave78`.)
-/

namespace Erdos811.CantelliWave78

open Finset
open scoped BigOperators
open Erdos811 Erdos811.DegeneracyTransition Erdos811.TheoryOf811 Erdos811.TheoryOf811Ext
open Erdos811.PolygonExtensions Erdos811.PolygonCC Erdos811.PolygonWave6b

/-! ### Section 1: Pure-`ℕ` Restricted-Domain Integer-Root Dawson–Sankoff Theorem -/

/-- Pure-`ℕ` integer-root Dawson–Sankoff inequality:
`r(r+1)·1[s=0] + 2r·s ≤ r(r+1) + s(s-1)` for all `r, s : ℕ`. -/
theorem dawson_sankoff_nat (r s : ℕ) :
    r * (r + 1) * (if s = 0 then 1 else 0) + 2 * r * s ≤ r * (r + 1) + s * (s - 1) := by
  by_cases hs : s = 0
  · subst hs; simp
  · simp only [hs, ↓reduceIte, mul_zero, zero_add]
    have h1 : 1 ≤ s := Nat.pos_of_ne_zero hs
    zify [h1]
    have hnn : (0 : ℤ) ≤ ((r : ℤ) - s) * ((r : ℤ) + 1 - s) := by
      rcases le_or_gt (s : ℤ) r with hle | hgt
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    nlinarith

/-- **Restricted-Domain Integer-Root Dawson–Sankoff Theorem**:
For any finite universe `U`, index set `N`, and forbidden sets `S : ι → Finset Ω`:
`r(r+1) · #{x ∈ U : ∀ i ∈ N, x ∉ S i} + 2r · ∑_{i ∈ N} |S i ∩ U|
  ≤ r(r+1) · |U| + ∑_{(i,j) ∈ N.offDiag} |S i ∩ S j ∩ U|`. -/
theorem card_avoid_restricted_ds {Ω ι : Type*} [DecidableEq Ω] [DecidableEq ι]
    (U : Finset Ω) (N : Finset ι) (S : ι → Finset Ω) (r : ℕ) :
    r * (r + 1) * (U.filter (fun x => ∀ i ∈ N, x ∉ S i)).card +
      2 * r * (∑ i ∈ N, (S i ∩ U).card) ≤
    r * (r + 1) * U.card + ∑ p ∈ N.offDiag, ((S p.1 ∩ S p.2) ∩ U).card := by
  let deg (x : Ω) : ℕ := (N.filter (fun i => x ∈ S i)).card
  have hsum_deg : ∑ x ∈ U, deg x = ∑ i ∈ N, (S i ∩ U).card := by
    calc ∑ x ∈ U, (N.filter (fun i => x ∈ S i)).card
        = ∑ x ∈ U, ∑ i ∈ N, if x ∈ S i then 1 else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = ∑ i ∈ N, ∑ x ∈ U, if x ∈ S i then 1 else 0 := Finset.sum_comm
      _ = ∑ i ∈ N, (U.filter (fun x => x ∈ S i)).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ = ∑ i ∈ N, (S i ∩ U).card :=
            Finset.sum_congr rfl fun i _ => by congr 1; ext x; simp [and_comm]
  have hsum_pair : ∑ x ∈ U, deg x * (deg x - 1) = ∑ p ∈ N.offDiag, ((S p.1 ∩ S p.2) ∩ U).card := by
    have hpt : ∀ x : Ω, deg x * (deg x - 1) = (N.offDiag.filter (fun p => x ∈ S p.1 ∧ x ∈ S p.2)).card := by
      intro x
      have heq : N.offDiag.filter (fun p => x ∈ S p.1 ∧ x ∈ S p.2) =
          (N.filter (fun i => x ∈ S i)).offDiag := by
        ext ⟨i, j⟩; simp only [mem_filter, mem_offDiag]; tauto
      rw [heq, Finset.offDiag_card, ← Nat.mul_sub_one]
    calc ∑ x ∈ U, deg x * (deg x - 1)
        = ∑ x ∈ U, ∑ p ∈ N.offDiag, if x ∈ S p.1 ∧ x ∈ S p.2 then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => (hpt x).trans (Finset.card_filter _ _)
      _ = ∑ p ∈ N.offDiag, ∑ x ∈ U, if x ∈ S p.1 ∧ x ∈ S p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ p ∈ N.offDiag, (U.filter (fun x => x ∈ S p.1 ∧ x ∈ S p.2)).card :=
            Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
      _ = ∑ p ∈ N.offDiag, ((S p.1 ∩ S p.2) ∩ U).card :=
            Finset.sum_congr rfl fun p _ => by congr 1; ext x; simp [and_comm, and_left_comm]
  have hsum_zero : ∑ x ∈ U, (if deg x = 0 then 1 else 0) =
      (U.filter (fun x => ∀ i ∈ N, x ∉ S i)).card := by
    rw [← Finset.card_filter]
    congr 1; ext x
    simp [deg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  have hpt_sum := Finset.sum_le_sum (s := U) (fun x _ => dawson_sankoff_nat r (deg x))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hpt_sum
  rw [hsum_zero, hsum_deg, hsum_pair] at hpt_sum
  linarith

open Classical in
/-- Generic summed restricted-domain Dawson–Sankoff inequality (uses `Classical.propDecidable` uniformly). -/
theorem sum_card_avoid_restricted_ds {α Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] [DecidableEq ι]
    (I0 : Finset α) (V : α → Finset Ω) (N : Finset ι) (S : α → ι → Finset Ω)
    (r cardU cardN cardS : ℕ)
    (hU : ∀ f ∈ I0, (Finset.univ \ V f).card = cardU)
    (hN : N.card = cardN)
    (hS : ∀ f ∈ I0, ∀ i ∈ N, (S f i).card = cardS) :
    r * (r + 1) * (∑ f ∈ I0, ((Finset.univ \ V f).filter (fun x => ∀ i ∈ N, x ∉ S f i)).card) +
      2 * r * (cardN * cardS * I0.card) ≤
    r * (r + 1) * cardU * I0.card +
      2 * r * (∑ f ∈ I0, ∑ i ∈ N, (S f i ∩ V f).card) +
      ∑ f ∈ I0, ∑ p ∈ N.offDiag, ((S f p.1 ∩ S f p.2) \ V f).card := by
  have hpt := Finset.sum_le_sum (s := I0) fun f _ =>
    card_avoid_restricted_ds (Finset.univ \ V f) N (S f) r
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hpt
  have hU_sum : ∑ f ∈ I0, (Finset.univ \ V f).card = cardU * I0.card := by
    rw [Finset.sum_congr rfl hU, Finset.sum_const, smul_eq_mul, mul_comm]
  have hpe : ∀ f ∈ I0, ∑ p ∈ N.offDiag, ((S f p.1 ∩ S f p.2) ∩ (Finset.univ \ V f)).card =
      ∑ p ∈ N.offDiag, ((S f p.1 ∩ S f p.2) \ V f).card :=
    fun f _ => Finset.sum_congr rfl fun p _ => congrArg Finset.card (by
      ext x; simp only [mem_inter, mem_sdiff, mem_univ, true_and])
  have hpart : (∑ f ∈ I0, ∑ i ∈ N, (S f i ∩ (Finset.univ \ V f)).card) +
      (∑ f ∈ I0, ∑ i ∈ N, (S f i ∩ V f).card) = cardN * cardS * I0.card := by
    rw [← Finset.sum_add_distrib]
    calc _ = ∑ f ∈ I0, ∑ i ∈ N, ((S f i ∩ (Finset.univ \ V f)).card + (S f i ∩ V f).card) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_add_distrib.symm
      _ = ∑ _f ∈ I0, ∑ _i ∈ N, cardS := Finset.sum_congr rfl fun f hf =>
            Finset.sum_congr rfl fun i hi => by
              have hd : Disjoint (S f i ∩ (Finset.univ \ V f)) (S f i ∩ V f) :=
                Finset.disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
              have hu : (S f i ∩ (Finset.univ \ V f)) ∪ (S f i ∩ V f) = S f i := by
                ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; tauto
              rw [← Finset.card_union_of_disjoint hd, hu, hS f hf i hi]
      _ = cardN * cardS * I0.card := by
            simp only [Finset.sum_const, smul_eq_mul, hN]; ring
  rw [hU_sum, Finset.sum_congr rfl hpe] at hpt
  have hmul : 2 * r * (∑ f ∈ I0, ∑ i ∈ N, (S f i ∩ (Finset.univ \ V f)).card) +
      2 * r * (∑ f ∈ I0, ∑ i ∈ N, (S f i ∩ V f).card) = 2 * r * (cardN * cardS * I0.card) := by
    rw [← mul_add, hpart]
  linarith

/-- Ceiling division in `ℕ` (`b > 0`). -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

lemma le_ceilDiv_of_mul_le {x a b : ℕ} (hb : 0 < b) (h : b * x ≤ a) : x ≤ ceilDiv a b := by
  unfold ceilDiv
  have h1 : x * b ≤ a + b - 1 := by rw [mul_comm]; omega
  have h2 := Nat.div_le_div_right h1 (c := b)
  rwa [Nat.mul_div_cancel x hb] at h2

/-- Modular inverse of `2` in odd `ZMod M`. -/
lemma two_mul_invTwo_odd {M : ℕ} (hodd : M % 2 = 1) :
    (2 : ZMod M) * invTwoZ M = 1 := by
  have : NeZero M := ⟨by omega⟩
  unfold invTwoZ
  have h2 : 2 * ((M + 1) / 2) = M + 1 := by omega
  calc (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)
      = ((2 * ((M + 1) / 2) : ℕ) : ZMod M) := by push_cast; ring
    _ = ((M + 1 : ℕ) : ZMod M) := by rw [h2]
    _ = 1 := by push_cast; simp

lemma two_mul_cancel_odd' {M : ℕ} (hodd : M % 2 = 1) {x y : ZMod M}
    (h : (2 : ZMod M) * x = (2 : ZMod M) * y) : x = y := by
  have hinv := two_mul_invTwo_odd hodd
  calc x = 1 * x := (one_mul x).symm
    _ = ((2 : ZMod M) * invTwoZ M) * x := by rw [hinv]
    _ = invTwoZ M * ((2 : ZMod M) * x) := by ring
    _ = invTwoZ M * ((2 : ZMod M) * y) := by rw [h]
    _ = ((2 : ZMod M) * invTwoZ M) * y := by ring
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

/-- At most `Nat.gcd 3 N` solutions `z ∈ ZMod N` to `3 * z = c` (for `N ≥ 1`). -/
lemma card_mul3_eq_le_gcd {N : ℕ} [NeZero N] (c : ZMod N) :
    (Finset.univ.filter (fun z : ZMod N => (3 : ZMod N) * z = c)).card ≤ Nat.gcd 3 N := by
  let S := Finset.univ.filter (fun z : ZMod N => (3 : ZMod N) * z = c)
  by_cases hne : S.Nonempty
  · rcases hne with ⟨z0, hz0⟩
    have hc0 : (3 : ZMod N) * z0 = c := (mem_filter.mp hz0).2
    let Z0 := Finset.univ.filter (fun w : ZMod N => (3 : ZMod N) * w = 0)
    have hbij : S.card = Z0.card :=
      Finset.card_bij (fun z _ => z - z0)
        (fun z hz => mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hz).2; linear_combination this - hc0⟩)
        (fun _ _ _ _ h => by linear_combination h)
        (fun w hw => ⟨w + z0, mem_filter.mpr ⟨mem_univ _, by
          have := (mem_filter.mp hw).2; linear_combination this + hc0⟩, by ring⟩)
    rw [hbij]
    have hpos : 0 < N := NeZero.pos N
    by_cases h3 : 3 ∣ N
    · rcases h3 with ⟨q, hq⟩
      have hgcd : Nat.gcd 3 N = 3 := Nat.gcd_eq_left ⟨q, hq⟩
      rw [hgcd]
      have hsub : Z0 ⊆ ({0, (q : ZMod N), (2 * q : ZMod N)} : Finset (ZMod N)) := by
        intro w hw
        have hmul : (3 * w.val) % N = 0 := by
          have h0 : ((3 * w.val : ℕ) : ZMod N) = 0 := by
            push_cast; simpa [ZMod.natCast_zmod_val] using (mem_filter.mp hw).2
          have hv := congrArg ZMod.val h0
          rwa [ZMod.val_natCast, ZMod.val_zero] at hv
        have hdvd : 3 * q ∣ 3 * w.val := hq ▸ Nat.dvd_of_mod_eq_zero hmul
        have hq_dvd : q ∣ w.val := (Nat.mul_dvd_mul_iff_left (by decide : 0 < 3)).mp hdvd
        rcases hq_dvd with ⟨t, ht⟩
        have hlt : w.val < 3 * q := hq ▸ w.val_lt
        have htlt : t < 3 := by nlinarith
        have hw_eq : w = (w.val : ZMod N) := (ZMod.natCast_zmod_val w).symm
        rw [hw_eq, ht]
        interval_cases t <;> simp [mul_comm]
      exact (Finset.card_le_card hsub).trans Finset.card_le_three
    · have hcop : Nat.Coprime 3 N := (Nat.prime_three.coprime_iff_not_dvd).mpr h3
      rw [hcop.gcd_eq_one]
      have hu : IsUnit (3 : ZMod N) := (ZMod.isUnit_iff_coprime 3 N).mpr hcop
      have hsub : Z0 ⊆ ({0} : Finset (ZMod N)) := fun w hw =>
        mem_singleton.mpr (hu.mul_right_eq_zero.mp (mem_filter.mp hw).2)
      exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)
  · change S.card ≤ Nat.gcd 3 N
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-! #### Exact Binomial Helpers -/

lemma choose3m_exact' (m : ℕ) : (3 * m).choose m * choose3mDen m = choose3mNum m := by
  induction m with
  | zero => simp [choose3mNum, choose3mDen]
  | succ m ih =>
    calc (3 * (m + 1)).choose (m + 1) * (choose3mDen m * (2 * (m + 1) * (2 * m + 1)))
        = ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) * choose3mDen m := by ring
      _ = ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) * choose3mDen m := by
            rw [choose_3m_step_eq m]
      _ = ((3 * m).choose m * choose3mDen m) * (3 * (3 * m + 2) * (3 * m + 1)) := by ring
      _ = choose3mNum m * (3 * (3 * m + 2) * (3 * m + 1)) := by rw [ih]

lemma lt_choose3m_of_exact' {A B m : ℕ}
    (h : A * choose3mDen m < B * choose3mNum m) :
    A < B * (3 * m).choose m := by
  have hmul : A * choose3mDen m < (B * (3 * m).choose m) * choose3mDen m := by
    calc A * choose3mDen m < B * choose3mNum m := h
      _ = B * ((3 * m).choose m * choose3mDen m) := by rw [choose3m_exact' m]
      _ = (B * (3 * m).choose m) * choose3mDen m := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma desc_prod_eq_desc (n r : ℕ) :
    ∏ j ∈ Finset.range r, (n - j) = n.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, mul_comm]

lemma prob_rain_mul_eq {m r e : ℕ} :
    (m.choose e * r ^ e) * (∏ j ∈ Finset.range e, (r * m - j)) =
    (r * m).choose e * (∏ j ∈ Finset.range e, ((m - j) * r)) := by
  have hd1 : m.descFactorial e = m.choose e * e.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  have hd2 : (r * m).descFactorial e = (r * m).choose e * e.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm]
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos e) ?_
  calc _ = (m.choose e * e.factorial) * r ^ e * (r * m).descFactorial e := by
              rw [desc_prod_eq_desc (r * m) e]; ring
    _ = m.descFactorial e * r ^ e * ((r * m).choose e * e.factorial) := by rw [← hd1, hd2]
    _ = (r * m).choose e * (m.descFactorial e * r ^ e) * e.factorial := by ring
    _ = (r * m).choose e * (∏ j ∈ Finset.range e, ((m - j) * r)) * e.factorial := by
          rw [Finset.prod_mul_distrib, desc_prod_eq_desc m e, Finset.prod_const, Finset.card_range]

private lemma choose_rm_step_eq (r m : ℕ) (hr : 1 ≤ r) :
    (r * (m + 1)).choose (m + 1) * ((m + 1) * ((r - 1) * (m + 1)).descFactorial (r - 1)) =
    (r * m).choose m * (r * (m + 1)).descFactorial r := by
  have hsub1 : r * (m + 1) - (m + 1) = (r - 1) * (m + 1) := by
    have : r * (m + 1) = (r - 1) * (m + 1) + (m + 1) := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [add_mul, one_mul]
    omega
  have hsub0 : r * m - m = (r - 1) * m := by
    have : r * m = (r - 1) * m + m := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]; rw [add_mul, one_mul]
    omega
  have hfac1 := Nat.choose_mul_factorial_mul_factorial (show m + 1 ≤ r * (m + 1) from Nat.le_mul_of_pos_left _ hr)
  rw [hsub1] at hfac1
  have hfac0 := Nat.choose_mul_factorial_mul_factorial (show m ≤ r * m from Nat.le_mul_of_pos_left _ hr)
  rw [hsub0] at hfac0
  have hA : (r * (m + 1)).factorial = (r * (m + 1)).descFactorial r * (r * m).factorial := by
    rw [show r * m = r * (m + 1) - r by rw [Nat.mul_succ]; omega]
    exact (Nat.factorial_mul_descFactorial (show r ≤ r * (m + 1) by nlinarith)).symm.trans (mul_comm _ _)
  have hB : ((r - 1) * (m + 1)).factorial =
      ((r - 1) * (m + 1)).descFactorial (r - 1) * ((r - 1) * m).factorial := by
    rw [show (r - 1) * m = (r - 1) * (m + 1) - (r - 1) by rw [Nat.mul_succ]; omega]
    exact (Nat.factorial_mul_descFactorial (show r - 1 ≤ (r - 1) * (m + 1) by nlinarith)).symm.trans (mul_comm _ _)
  refine Nat.eq_of_mul_eq_mul_right (by positivity : 0 < m.factorial * ((r - 1) * m).factorial) ?_
  calc _ = (r * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) *
            (((r - 1) * (m + 1)).descFactorial (r - 1) * ((r - 1) * m).factorial) := by ring
    _ = (r * (m + 1)).choose (m + 1) * (m + 1).factorial * ((r - 1) * (m + 1)).factorial := by
          rw [← Nat.factorial_succ m, ← hB]
    _ = (r * (m + 1)).factorial := hfac1
    _ = (r * (m + 1)).descFactorial r * (r * m).factorial := hA
    _ = (r * (m + 1)).descFactorial r * ((r * m).choose m * m.factorial * ((r - 1) * m).factorial) := by
          rw [← hfac0]
    _ = _ := by ring

/-- Exact numerator/denominator recursion for `C(r * m, m)`. -/
def chooseRmNum (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => chooseRmNum r m * (∏ j ∈ Finset.range r, (r * m + r - j))

def chooseRmDen (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => chooseRmDen r m * ((m + 1) * ∏ j ∈ Finset.range (r - 1), ((r - 1) * m + (r - 1) - j))

lemma chooseRm_exact {r : ℕ} (hr : 1 ≤ r) (m : ℕ) :
    (r * m).choose m * chooseRmDen r m = chooseRmNum r m := by
  induction m with
  | zero => simp [chooseRmNum, chooseRmDen]
  | succ m ih =>
    unfold chooseRmNum chooseRmDen
    rw [show r * m + r = r * (m + 1) by ring, desc_prod_eq_desc,
        show (r - 1) * m + (r - 1) = (r - 1) * (m + 1) by ring, desc_prod_eq_desc]
    calc _ = ((r * (m + 1)).choose (m + 1) * ((m + 1) * ((r - 1) * (m + 1)).descFactorial (r - 1))) *
              chooseRmDen r m := by ring
      _ = ((r * m).choose m * (r * (m + 1)).descFactorial r) * chooseRmDen r m := by
              rw [choose_rm_step_eq r m hr]
      _ = ((r * m).choose m * chooseRmDen r m) * (r * (m + 1)).descFactorial r := by ring
      _ = chooseRmNum r m * (r * (m + 1)).descFactorial r := by rw [ih]

lemma lt_chooseRm_of_exact {A B r m : ℕ} (hr : 1 ≤ r)
    (h : A * chooseRmDen r m < B * chooseRmNum r m) :
    A < B * (r * m).choose m := by
  have hmul : A * chooseRmDen r m < (B * (r * m).choose m) * chooseRmDen r m := by
    calc A * chooseRmDen r m < B * chooseRmNum r m := h
      _ = B * ((r * m).choose m * chooseRmDen r m) := by rw [chooseRm_exact hr m]
      _ = (B * (r * m).choose m) * chooseRmDen r m := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

lemma card_triPart_eq' {a b c : ℕ} (p : Fin 3) :
    (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p)).card =
      match p with | 0 => a | 1 => b | 2 => c := by
  fin_cases p
  · refine Eq.trans (Finset.card_bij (fun u hu => (⟨u.val, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩ : Fin a))
      (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp [triPart]; simp [i.isLt]⟩,
        Fin.ext rfl⟩)) (by simp)
  · refine Eq.trans (Finset.card_bij (fun u hu => (⟨u.val - a, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩ : Fin b))
      (fun _ _ => mem_univ _)
      (fun u1 h1 u2 h2 h => by
        have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
        dsimp [triPart] at p1 p2
        have hv := congrArg Fin.val h; dsimp at hv
        apply Fin.ext; split_ifs at p1 p2 <;> omega)
      (fun i _ => ⟨⟨a + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        dsimp [triPart]; simp [show a + i.val < a + b by omega]⟩,
        Fin.ext (by dsimp; omega)⟩)) (by simp)
  · refine Eq.trans (Finset.card_bij (fun u hu => (⟨u.val - (a + b), by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩ : Fin c))
      (fun _ _ => mem_univ _)
      (fun u1 h1 u2 h2 h => by
        have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
        dsimp [triPart] at p1 p2
        have hv := congrArg Fin.val h; dsimp at hv
        apply Fin.ext; split_ifs at p1 p2 <;> omega)
      (fun i _ => ⟨⟨a + b + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
        dsimp [triPart]; rw [if_neg (by omega), if_neg (by omega)]⟩,
        Fin.ext (by dsimp; omega)⟩)) (by simp)

lemma degree_tripartite' {a b c : ℕ} (u : Fin (a + b + c)) :
    (graphTripartite a b c).degree u =
      match triPart a b c u with | 0 => b + c | 1 => a + c | 2 => a + b := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v))
      (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u)) :=
    Finset.disjoint_left.mpr fun v h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm
  have hunion : Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v) ∪
      Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u) = univ := by
    ext v; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
  have hsum : (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v)).card +
      (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u)).card =
      a + b + c := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hcp := card_triPart_eq' (a := a) (b := b) (c := c) (triPart a b c u)
  have hnf : ((graphTripartite a b c).neighborSet u).toFinset =
      Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v) := by
    ext v; simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, mem_filter, mem_univ, true_and]; rfl
  rw [hnf]
  have hfin : triPart a b c u = 0 ∨ triPart a b c u = 1 ∨ triPart a b c u = 2 := by
    have := (triPart a b c u).isLt; rcases triPart a b c u with ⟨v, hv⟩; interval_cases v <;> simp
  rcases hfin with hp | hp | hp
  · rw [hp] at hsum ⊢; change (Finset.univ.filter (fun v => (0 : Fin 3) ≠ triPart a b c v)).card = b + c
    have hc : (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = 0)).card = a := card_triPart_eq' 0
    linarith
  · rw [hp] at hsum ⊢; change (Finset.univ.filter (fun v => (1 : Fin 3) ≠ triPart a b c v)).card = a + c
    have hc : (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = 1)).card = b := card_triPart_eq' 1
    linarith
  · rw [hp] at hsum ⊢; change (Finset.univ.filter (fun v => (2 : Fin 3) ≠ triPart a b c v)).card = a + b
    have hc : (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = 2)).card = c := card_triPart_eq' 2
    linarith

lemma card_edges_tripartite' (a b c : ℕ) :
    (graphTripartite a b c).edgeFinset.card = a * b + b * c + c * a := by
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (graphTripartite a b c)
  have hsum : ∑ u : Fin (a + b + c), (graphTripartite a b c).degree u = 2 * (a * b + b * c + c * a) := by
    have hsplit : ∑ u : Fin (a + b + c), (graphTripartite a b c).degree u =
        ∑ p : Fin 3, ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p),
          (graphTripartite a b c).degree u := by
      have : (Finset.univ : Finset (Fin (a + b + c))) =
          Finset.univ.biUnion (fun p : Fin 3 => Finset.univ.filter (fun u => triPart a b c u = p)) := by
        ext u; simp
      conv_lhs => rw [this]
      exact Finset.sum_biUnion fun p1 _ p2 _ hne =>
        Finset.disjoint_left.mpr fun u h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hsplit, Fin.sum_univ_three]
    have s0 : ∑ u ∈ univ.filter (fun u => triPart a b c u = 0), (graphTripartite a b c).degree u = a * (b + c) := by
      rw [Finset.sum_congr rfl fun u hu => by rw [degree_tripartite' u, (mem_filter.mp hu).2],
          Finset.sum_const, smul_eq_mul, card_triPart_eq']
    have s1 : ∑ u ∈ univ.filter (fun u => triPart a b c u = 1), (graphTripartite a b c).degree u = b * (a + c) := by
      rw [Finset.sum_congr rfl fun u hu => by rw [degree_tripartite' u, (mem_filter.mp hu).2],
          Finset.sum_const, smul_eq_mul, card_triPart_eq']
    have s2 : ∑ u ∈ univ.filter (fun u => triPart a b c u = 2), (graphTripartite a b c).degree u = c * (a + b) := by
      rw [Finset.sum_congr rfl fun u hu => by rw [degree_tripartite' u, (mem_filter.mp hu).2],
          Finset.sum_const, smul_eq_mul, card_triPart_eq']
    rw [s0, s1, s2]; ring
  omega

private lemma exists_aut_tripartite' (a b c : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b + c))),
      AutSet.card = Nat.factorial a * Nat.factorial b * Nat.factorial c ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b + c),
        (graphTripartite a b c).Adj (σ u) (σ v) ↔ (graphTripartite a b c).Adj u v := by
  classical
  let mkP (p : (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) × Equiv.Perm (Fin c)) :
      Equiv.Perm (Fin (a + b + c)) := {
    toFun := fun u =>
      if h1 : u.val < a then ⟨(p.1.1 ⟨u.val, h1⟩).val, by have := (p.1.1 ⟨u.val, h1⟩).isLt; omega⟩
      else if h2 : u.val < a + b then
        ⟨a + (p.1.2 ⟨u.val - a, by omega⟩).val, by have := (p.1.2 ⟨u.val - a, by omega⟩).isLt; omega⟩
      else ⟨a + b + (p.2 ⟨u.val - (a + b), by omega⟩).val, by have := (p.2 ⟨u.val - (a + b), by omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h1 : v.val < a then ⟨(p.1.1.symm ⟨v.val, h1⟩).val, by have := (p.1.1.symm ⟨v.val, h1⟩).isLt; omega⟩
      else if h2 : v.val < a + b then
        ⟨a + (p.1.2.symm ⟨v.val - a, by omega⟩).val, by have := (p.1.2.symm ⟨v.val - a, by omega⟩).isLt; omega⟩
      else ⟨a + b + (p.2.symm ⟨v.val - (a + b), by omega⟩).val, by have := (p.2.symm ⟨v.val - (a + b), by omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h1 : u.val < a
      · simp only [dif_pos h1, dif_pos (p.1.1 ⟨u.val, h1⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · by_cases h2 : u.val < a + b
        · simp only [dif_neg h1, dif_pos h2,
            dif_neg (show ¬ a + (p.1.2 ⟨u.val - a, by omega⟩).val < a by omega),
            dif_pos (show a + (p.1.2 ⟨u.val - a, by omega⟩).val < a + b by have := (p.1.2 ⟨u.val - a, by omega⟩).isLt; omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
        · simp only [dif_neg h1, dif_neg h2,
            dif_neg (show ¬ a + b + (p.2 ⟨u.val - (a + b), by omega⟩).val < a by omega),
            dif_neg (show ¬ a + b + (p.2 ⟨u.val - (a + b), by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h1 : v.val < a
      · simp only [dif_pos h1, dif_pos (p.1.1.symm ⟨v.val, h1⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · by_cases h2 : v.val < a + b
        · simp only [dif_neg h1, dif_pos h2,
            dif_neg (show ¬ a + (p.1.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
            dif_pos (show a + (p.1.2.symm ⟨v.val - a, by omega⟩).val < a + b by have := (p.1.2.symm ⟨v.val - a, by omega⟩).isLt; omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
        · simp only [dif_neg h1, dif_neg h2,
            dif_neg (show ¬ a + b + (p.2.symm ⟨v.val - (a + b), by omega⟩).val < a by omega),
            dif_neg (show ¬ a + b + (p.2.symm ⟨v.val - (a + b), by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext; apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := j.isLt; omega),
          dif_neg (by omega), dif_pos (by have := j.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext l
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨a + b + l.val, by have := l.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hp : ∀ x : Fin (a + b + c), triPart a b c (mkP p x) = triPart a b c x := fun x => by
      dsimp [triPart, mkP]; by_cases h1 : x.val < a
      · rw [dif_pos h1]; simp [h1, (p.1.1 ⟨x.val, h1⟩).isLt]
      · by_cases h2 : x.val < a + b
        · rw [dif_neg h1, dif_pos h2]; have := (p.1.2 ⟨x.val - a, by omega⟩).isLt
          simp [h1, h2, show ¬ a + (p.1.2 ⟨x.val - a, by omega⟩).val < a by omega,
            show a + (p.1.2 ⟨x.val - a, by omega⟩).val < a + b by omega]
        · rw [dif_neg h1, dif_neg h2]
          simp [h1, h2, show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a by omega,
            show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a + b by omega]
    simp only [graphTripartite, hp]

/-! ### Section 4: Airtight Weighted-3-Graph Linear-Branching Cascade (Repairs `v2.0` Thm 5.1) -/

/-- Closed-form unrolling of the Airtight Weighted-3-Graph Linear-Branching Cascade recurrence:
`6 * u0 * M l ≥ (9 * u0 - 24) * M (l - 1) + 3 * u0 * (u0 - 3) - 18 * (4 * (L - l) + 8) * s - 1`
(valid for all `1 ≤ l ≤ L` with `M 0 = 0`, `u0 ≥ 11`).
In exact rational form:
`M l ≥ (3/2 - 4/u0) * M (l - 1) + (u0 - 3)/2 - 3 * (4*(L-l)+8) * s / u0 - 1/(6*u0)`. -/
theorem airtight_cascade_unroll {u0 s L : ℕ} (hu0 : 3 ≤ u0) (M : ℕ → ℚ)
    (hM0 : M 0 = 0)
    (hstep : ∀ l : ℕ, 1 ≤ l → l ≤ L →
      ((3 : ℚ) / 2 - 4 / u0) * M (l - 1) + ((u0 : ℚ) - 3) / 2 -
        3 * (4 * ((L - l : ℕ) : ℚ) + 8) * s / u0 - 1 / (6 * u0) ≤ M l) :
    let α : ℚ := (3 : ℚ) / 2 - 4 / u0
    let c₀ : ℚ := ((u0 : ℚ) - 3) / 2 - 1 / (6 * u0)
    (∑ j ∈ Finset.range L, α ^ (L - 1 - j) * (c₀ - 3 * (4 * ((L - (j + 1) : ℕ) : ℚ) + 8) * s / u0)) ≤
      M L := by
  intro α c₀
  have hα_nn : 0 ≤ α := by
    dsimp [α]
    have hu : (0 : ℚ) < u0 := Nat.cast_pos.mpr (by omega)
    rw [sub_nonneg, div_le_div_iff₀ hu (by norm_num : (0 : ℚ) < 2)]
    have : (3 : ℚ) ≤ u0 := by exact_mod_cast hu0
    linarith
  have hind : ∀ k : ℕ, k ≤ L →
      (∑ j ∈ Finset.range k, α ^ (k - 1 - j) * (c₀ - 3 * (4 * ((L - (j + 1) : ℕ) : ℚ) + 8) * s / u0)) ≤
        M k := by
    intro k
    induction k with
    | zero => intro _; simp [hM0]
    | succ k ih =>
      intro hkL
      have hprev := ih (Nat.le_of_succ_le hkL)
      have hs := hstep (k + 1) (Nat.succ_pos k) hkL
      simp only [Nat.add_sub_cancel] at hs
      have hmul := mul_le_mul_of_nonneg_left hprev hα_nn
      rw [Finset.mul_sum] at hmul
      rw [Finset.sum_range_succ]
      have hrew : ∑ j ∈ Finset.range k, α * (α ^ (k - 1 - j) * (c₀ - 3 * (4 * ((L - (j + 1) : ℕ) : ℚ) + 8) * s / u0)) =
          ∑ j ∈ Finset.range k, α ^ (k - j) * (c₀ - 3 * (4 * ((L - (j + 1) : ℕ) : ℚ) + 8) * s / u0) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hlt : j < k := Finset.mem_range.mp hj
        rw [← mul_assoc, ← pow_succ', show k - 1 - j + 1 = k - j by omega]
      rw [hrew] at hmul
      have hlast : α ^ (k + 1 - 1 - k) * (c₀ - 3 * (4 * ((L - (k + 1) : ℕ) : ℚ) + 8) * s / u0) =
          c₀ - 3 * (4 * ((L - (k + 1) : ℕ) : ℚ) + 8) * s / u0 := by simp
      rw [hlast]
      simp only [Nat.add_sub_cancel]
      dsimp only [α, c₀] at hmul hs ⊢
      linarith
  exact hind L (le_refl L)

/-- Airtight Weighted-3-Graph Cascade contradiction: if the unrolled lower bound exceeds `3 * s`,
then `M L ≤ 3 * s` is impossible. -/
theorem airtight_cascade_contra {u0 s L : ℕ} (hu0 : 3 ≤ u0) (M : ℕ → ℚ)
    (hM0 : M 0 = 0)
    (hstep : ∀ l : ℕ, 1 ≤ l → l ≤ L →
      ((3 : ℚ) / 2 - 4 / u0) * M (l - 1) + ((u0 : ℚ) - 3) / 2 -
        3 * (4 * ((L - l : ℕ) : ℚ) + 8) * s / u0 - 1 / (6 * u0) ≤ M l)
    (hML : M L ≤ 3 * s)
    (hbig : (3 * s : ℚ) < ∑ j ∈ Finset.range L,
      ((3 : ℚ) / 2 - 4 / u0) ^ (L - 1 - j) *
        (((u0 : ℚ) - 3) / 2 - 1 / (6 * u0) - 3 * (4 * ((L - (j + 1) : ℕ) : ℚ) + 8) * s / u0)) :
    False := by
  have h1 := airtight_cascade_unroll hu0 M hM0 hstep
  linarith

/-- Executable clamped rational check of the Airtight Weighted-3-Graph Cascade recurrence
(exact match to `verify_wave7_master_exact.py` Front B). -/
def checkAirtightCascade (r m L : ℕ) : Bool :=
  let s : ℕ := r - 1
  let u0 : ℕ := m - 3 * s
  if u0 ≤ 10 then false
  else
    let rec go (l : ℕ) (acc : ℚ) : ℚ :=
      if l = 0 then acc
      else
        let prev := go (l - 1) acc
        let Kl : ℚ := 4 * ((L - l : ℕ) : ℚ) + 8
        let nxt := ((3 : ℚ) / 2 - 4 / (u0 : ℚ)) * prev + ((u0 : ℚ) - 3) / 2 -
          3 * Kl * (s : ℚ) / (u0 : ℚ) - 1 / (6 * (u0 : ℚ))
        if nxt < 0 then 0 else nxt
    decide ((3 * s : ℚ) < go L 0)

/-- Exact pure-kernel verification of all 8 Airtight Weighted-3-Graph Cascade benchmarks
(`r ∈ {50, 100, 200, 500, 1000, 10^4, 10^6, 10^9}`). -/
theorem airtight_cascade_benchmarks :
    checkAirtightCascade 50 237 5 = true ∧
    checkAirtightCascade 100 430 6 = true ∧
    checkAirtightCascade 200 795 6 = true ∧
    checkAirtightCascade 500 1828 8 = true ∧
    checkAirtightCascade 1000 3485 8 = true ∧
    checkAirtightCascade 10000 31745 11 = true ∧
    checkAirtightCascade 1000000 3021191 17 = true ∧
    checkAirtightCascade 1000000000 3000815224 26 = true := by
  decide +kernel

/-! ### Section 2: Polygon 1-Factorization Restricted-Domain Engine & Odd-`m` Tripartite Disproofs -/

/-- Edge-sum function on `Sym2 (Fin k)`. -/
def edgeSum {M k : ℕ} (f : Fin k → ZMod M) (e : Sym2 (Fin k)) : ZMod M :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm (f u) (f v)⟩ e

@[simp] lemma edgeSum_mk {M k : ℕ} (f : Fin k → ZMod M) (u v : Fin k) :
    edgeSum f s(u, v) = f u + f v := rfl

/-- Distinct-sum embedding of a graph `H` into `ZMod M` (all finite vertices `< M`). -/
def isDistPolyFin (M : ℕ) {k : ℕ} (H : SimpleGraph (Fin k)) (f : Fin k → ZMod M) : Prop :=
  Function.Injective f ∧
    ∀ u₁ v₁ u₂ v₂ : Fin k, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      f u₁ + f v₁ = f u₂ + f v₂ → s(u₁, v₁) = s(u₂, v₂)

open Classical in
/-- Finset of all distinct-sum embeddings of `H` into `ZMod M`. -/
noncomputable def IdistPolyFin (M : ℕ) [NeZero M] {k : ℕ} (H : SimpleGraph (Fin k)) :
    Finset (Fin k → ZMod M) :=
  Finset.univ.filter (isDistPolyFin M H)

open Classical in
/-- Finset of distinct-sum embeddings of `H` into `ZMod M` anchored at `v₀ ↦ 0`. -/
noncomputable def IdistPolyFin0 (M : ℕ) [NeZero M] {k : ℕ} (H : SimpleGraph (Fin k)) (v₀ : Fin k) :
    Finset (Fin k → ZMod M) :=
  Finset.univ.filter (fun f => f v₀ = 0 ∧ isDistPolyFin M H f)

/-- Translation bijection: `|IdistPolyFin M H| = M * |IdistPolyFin0 M H v₀|`. -/
lemma card_IdistPolyFin_eq {M k : ℕ} [NeZero M] (H : SimpleGraph (Fin k)) (v₀ : Fin k) :
    (IdistPolyFin M H).card = M * (IdistPolyFin0 M H v₀).card := by
  classical
  have hbij : (IdistPolyFin M H).card =
      ((Finset.univ : Finset (ZMod M)) ×ˢ IdistPolyFin0 M H v₀).card := by
    refine Finset.card_bij (fun f _ => (f v₀, fun i => f i - f v₀)) ?_ ?_ ?_
    · intro f hf
      have hd := (mem_filter.mp hf).2
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, sub_self _, ?_, ?_⟩⟩
      · intro i j h; exact hd.1 (sub_left_inj.mp h)
      · intro u₁ v₁ u₂ v₂ h1 h2 heq
        exact hd.2 u₁ v₁ u₂ v₂ h1 h2 (by linear_combination heq)
    · intro f₁ _ f₂ _ h
      rcases Prod.mk.inj h with ⟨h0, hsub⟩
      funext i
      have hi : f₁ i - f₁ v₀ = f₂ i - f₂ v₀ := congrFun hsub i
      linear_combination hi + h0
    · rintro ⟨t, g⟩ htg
      rcases mem_product.mp htg with ⟨_, hg⟩
      rcases (mem_filter.mp hg).2 with ⟨hg0, hginj, hgd⟩
      refine ⟨fun i => g i + t, mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩, ?_⟩
      · intro i j h; exact hginj (add_right_cancel h)
      · intro u₁ v₁ u₂ v₂ h1 h2 heq
        exact hgd u₁ v₁ u₂ v₂ h1 h2 (by linear_combination heq)
      · have hg0' : g v₀ = 0 := hg0
        refine Prod.ext ?_ (funext fun i => ?_)
        · change g v₀ + t = t; rw [hg0', zero_add]
        · change (g i + t) - (g v₀ + t) = g i; rw [hg0', zero_add]; ring
  rw [hbij, Finset.card_product, Finset.card_univ, ZMod.card]

/-- Equivalence between `polyFacIdx` equality and `ZMod M` sum equality on finite vertices `< M`. -/
lemma polyFacIdx_eq_iff_add {M : ℕ} (hM : 1 ≤ M) (hodd : M % 2 = 1)
    {u₁ v₁ u₂ v₂ : Fin (M + 1)}
    (hu₁ : u₁.val < M) (hv₁ : v₁.val < M) (hu₂ : u₂.val < M) (hv₂ : v₂.val < M) :
    polyFacIdx M hM u₁ v₁ = polyFacIdx M hM u₂ v₂ ↔
      ((u₁.val : ZMod M) + (v₁.val : ZMod M)) = ((u₂.val : ZMod M) + (v₂.val : ZMod M)) := by
  have : NeZero M := ⟨by omega⟩
  have hcast : ∀ (u v : Fin (M + 1)), u.val < M → v.val < M →
      ((polyFacIdx M hM u v).val : ZMod M) = ((u.val : ZMod M) + (v.val : ZMod M)) * invTwoZ M := by
    intro u v hu hv
    unfold polyFacIdx invTwoZ
    have hnu : u.val ≠ M := by omega
    have hnv : v.val ≠ M := by omega
    simp only [dif_neg hnu, dif_neg hnv]
    rw [ZMod.natCast_mod]; push_cast; rfl
  constructor
  · intro heq
    have hz : ((polyFacIdx M hM u₁ v₁).val : ZMod M) = ((polyFacIdx M hM u₂ v₂).val : ZMod M) := by
      rw [heq]
    rw [hcast u₁ v₁ hu₁ hv₁, hcast u₂ v₂ hu₂ hv₂] at hz
    refine two_mul_cancel_odd' hodd ?_
    have hinv := two_mul_invTwo_odd hodd
    calc (2 : ZMod M) * ((u₁.val : ZMod M) + (v₁.val : ZMod M))
        = 2 * ((u₁.val : ZMod M) + (v₁.val : ZMod M)) * 1 := (mul_one _).symm
      _ = 2 * (((u₁.val : ZMod M) + (v₁.val : ZMod M)) * invTwoZ M) * 2 := by
            rw [← hinv]; ring
      _ = 2 * (((u₂.val : ZMod M) + (v₂.val : ZMod M)) * invTwoZ M) * 2 := by rw [hz]
      _ = 2 * ((u₂.val : ZMod M) + (v₂.val : ZMod M)) * (2 * invTwoZ M) := by ring
      _ = (2 : ZMod M) * ((u₂.val : ZMod M) + (v₂.val : ZMod M)) := by rw [hinv, mul_one]
  · intro hz
    have hval : ((polyFacIdx M hM u₁ v₁).val : ZMod M) = ((polyFacIdx M hM u₂ v₂).val : ZMod M) := by
      rw [hcast u₁ v₁ hu₁ hv₁, hcast u₂ v₂ hu₂ hv₂, hz]
    apply Fin.ext
    have := congrArg ZMod.val hval
    rwa [ZMod.val_natCast_of_lt (polyFacIdx M hM u₁ v₁).isLt,
         ZMod.val_natCast_of_lt (polyFacIdx M hM u₂ v₂).isLt] at this

/-- Delete vertex `w` from a graph on `Fin (k + 1)`. -/
def delV {k : ℕ} (H : SimpleGraph (Fin (k + 1))) (w : Fin (k + 1)) : SimpleGraph (Fin k) where
  Adj i j := H.Adj (w.succAbove i) (w.succAbove j)
  symm := ⟨fun _ _ h => H.symm.symm _ _ h⟩
  loopless := ⟨fun i => H.loopless.irrefl (w.succAbove i)⟩

/-- Distinct-sum embedding restriction to `H - w` (for `w ≠ v₀`). -/
lemma restrict_delV_isDistPolyFin {M k : ℕ} (H : SimpleGraph (Fin (k + 1)))
    (w : Fin (k + 1)) {f : Fin (k + 1) → ZMod M} (hf : isDistPolyFin M H f) :
    isDistPolyFin M (delV H w) (f ∘ w.succAbove) := by
  refine ⟨hf.1.comp (Fin.succAbove_right_injective), fun u₁ v₁ u₂ v₂ h1 h2 heq => ?_⟩
  have hs := hf.2 (w.succAbove u₁) (w.succAbove v₁) (w.succAbove u₂) (w.succAbove v₂) h1 h2 heq
  rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
  · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b]
  · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b, Sym2.eq_swap]

/-- Sound `place-∞-last` bound for `IdistFac` on `r * m` (odd):
`|IdistFac H| ≤ |IdistPolyFin M H| + ∑_w |IdistPolyFin M (delV H w)|`. -/
lemma card_IdistFac_le_polyFin {k r m : ℕ} [NeZero (r * m)] (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : (r * m) % 2 = 1)
    (H : SimpleGraph (Fin (k + 1))) :
    (IdistFac hm hr H).card ≤
      (IdistPolyFin (r * m) H).card + ∑ w : Fin (k + 1), (IdistPolyFin (r * m) (delV H w)).card := by
  classical
  set M := r * m
  have hM : 1 ≤ M := Nat.mul_pos hr hm
  have : NeZero M := ⟨by omega⟩
  let infV : Fin (M + 1) := ⟨M, Nat.lt_succ_self M⟩
  let FinSet := (IdistFac hm hr H).filter (fun g => ∀ u : Fin (k + 1), g u ≠ infV)
  let InfSet (w : Fin (k + 1)) := (IdistFac hm hr H).filter (fun g => g w = infV)
  have hcov : IdistFac hm hr H ⊆ FinSet ∪ Finset.univ.biUnion InfSet := by
    intro g hg
    by_cases h : ∃ w, g w = infV
    · rcases h with ⟨w, hw⟩
      exact mem_union_right _ (mem_biUnion.mpr ⟨w, mem_univ _, mem_filter.mpr ⟨hg, hw⟩⟩)
    · push Not at h
      exact mem_union_left _ (mem_filter.mpr ⟨hg, h⟩)
  have hfin_le : FinSet.card ≤ (IdistPolyFin M H).card := by
    refine Finset.card_le_card_of_injOn (fun g u => ((g u).val : ZMod M)) ?_ ?_
    · intro g hg
      rcases mem_filter.mp hg with ⟨hd, hninf⟩
      have hd' := (mem_filter.mp hd).2
      have hlt : ∀ u, (g u).val < M := fun u => by
        have h1 := (g u).isLt; have h2 : (g u).val ≠ M := fun h => hninf u (Fin.ext h); omega
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
      · intro u v heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hlt u), ZMod.val_natCast_of_lt (hlt v)] at hv
        exact hd'.1 (Fin.ext hv)
      · intro u₁ v₁ u₂ v₂ h1 h2 heq
        have hfeq := (polyFacIdx_eq_iff_add hM hodd (hlt u₁) (hlt v₁) (hlt u₂) (hlt v₂)).mpr heq
        exact hd'.2 u₁ v₁ u₂ v₂ h1 h2 hfeq
    · intro g₁ hg₁ g₂ hg₂ heq
      have hlt₁ : ∀ u, (g₁ u).val < M := fun u => by
        have h1 := (g₁ u).isLt; have h2 : (g₁ u).val ≠ M := fun h => (mem_filter.mp hg₁).2 u (Fin.ext h); omega
      have hlt₂ : ∀ u, (g₂ u).val < M := fun u => by
        have h1 := (g₂ u).isLt; have h2 : (g₂ u).val ≠ M := fun h => (mem_filter.mp hg₂).2 u (Fin.ext h); omega
      funext u
      have hv := congrArg ZMod.val (congrFun heq u)
      rw [ZMod.val_natCast_of_lt (hlt₁ u), ZMod.val_natCast_of_lt (hlt₂ u)] at hv
      exact Fin.ext hv
  have hinf_le : ∀ w : Fin (k + 1), (InfSet w).card ≤ (IdistPolyFin M (delV H w)).card := by
    intro w
    refine Finset.card_le_card_of_injOn (fun g i => ((g (w.succAbove i)).val : ZMod M)) ?_ ?_
    · intro g hg
      rcases mem_filter.mp hg with ⟨hd, hw⟩
      have hd' := (mem_filter.mp hd).2
      have hlt : ∀ i : Fin k, (g (w.succAbove i)).val < M := fun i => by
        have h1 := (g (w.succAbove i)).isLt
        have hne : g (w.succAbove i) ≠ infV := fun h =>
          Fin.succAbove_ne w i (hd'.1 (h.trans hw.symm))
        have h2 : (g (w.succAbove i)).val ≠ M := fun h => hne (Fin.ext h)
        omega
      refine Finset.mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩)
      · intro i j heq
        have hv := congrArg ZMod.val heq
        rw [ZMod.val_natCast_of_lt (hlt i), ZMod.val_natCast_of_lt (hlt j)] at hv
        exact Fin.succAbove_right_injective (hd'.1 (Fin.ext hv))
      · intro u₁ v₁ u₂ v₂ h1 h2 heq
        have hfeq := (polyFacIdx_eq_iff_add hM hodd (hlt u₁) (hlt v₁) (hlt u₂) (hlt v₂)).mpr heq
        have hs := hd'.2 (w.succAbove u₁) (w.succAbove v₁) (w.succAbove u₂) (w.succAbove v₂) h1 h2 hfeq
        rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
        · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b]
        · rw [Fin.succAbove_right_injective a, Fin.succAbove_right_injective b, Sym2.eq_swap]
    · intro g₁ hg₁ g₂ hg₂ heq
      rcases mem_filter.mp hg₁ with ⟨hd₁, hw₁⟩
      rcases mem_filter.mp hg₂ with ⟨hd₂, hw₂⟩
      funext u
      by_cases hu : u = w
      · subst hu; exact hw₁.trans hw₂.symm
      · rcases Fin.exists_succAbove_eq hu with ⟨i, rfl⟩
        have hlt₁ : (g₁ (w.succAbove i)).val < M := by
          have h1 := (g₁ (w.succAbove i)).isLt
          have hne : g₁ (w.succAbove i) ≠ infV := fun h =>
            Fin.succAbove_ne w i ((mem_filter.mp hd₁).2.1 (h.trans hw₁.symm))
          have h2 : (g₁ (w.succAbove i)).val ≠ M := fun h => hne (Fin.ext h); omega
        have hlt₂ : (g₂ (w.succAbove i)).val < M := by
          have h1 := (g₂ (w.succAbove i)).isLt
          have hne : g₂ (w.succAbove i) ≠ infV := fun h =>
            Fin.succAbove_ne w i ((mem_filter.mp hd₂).2.1 (h.trans hw₂.symm))
          have h2 : (g₂ (w.succAbove i)).val ≠ M := fun h => hne (Fin.ext h); omega
        have hv := congrArg ZMod.val (congrFun heq i)
        rw [ZMod.val_natCast_of_lt hlt₁, ZMod.val_natCast_of_lt hlt₂] at hv
        exact Fin.ext hv
  calc (IdistFac hm hr H).card
      ≤ (FinSet ∪ Finset.univ.biUnion InfSet).card := Finset.card_le_card hcov
    _ ≤ FinSet.card + (Finset.univ.biUnion InfSet).card := Finset.card_union_le _ _
    _ ≤ FinSet.card + ∑ w : Fin (k + 1), (InfSet w).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ (IdistPolyFin M H).card + ∑ w : Fin (k + 1), (IdistPolyFin M (delV H w)).card :=
          Nat.add_le_add hfin_le (Finset.sum_le_sum fun w _ => hinf_le w)

/-- Graph isomorphism invariance of `|IdistPolyFin M H|`. -/
lemma card_IdistPolyFin_congr {M k₁ k₂ : ℕ} [NeZero M] {H₁ : SimpleGraph (Fin k₁)} {H₂ : SimpleGraph (Fin k₂)}
    (e : H₁ ≃g H₂) :
    (IdistPolyFin M H₁).card = (IdistPolyFin M H₂).card := by
  classical
  refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
  · intro f hf
    have hd := (mem_filter.mp hf).2
    refine mem_filter.mpr ⟨mem_univ _, hd.1.comp e.symm.injective, fun u₁ v₁ u₂ v₂ h1 h2 heq => ?_⟩
    have hs := hd.2 (e.symm u₁) (e.symm v₁) (e.symm u₂) (e.symm v₂)
      (e.symm.map_rel_iff.mpr h1) (e.symm.map_rel_iff.mpr h2) heq
    rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
    · rw [e.symm.injective a, e.symm.injective b]
    · rw [e.symm.injective a, e.symm.injective b, Sym2.eq_swap]
  · intro f₁ _ f₂ _ h
    funext u
    have := congrFun h (e u); simpa using this
  · intro g hg
    have hd := (mem_filter.mp hg).2
    refine ⟨g ∘ e, mem_filter.mpr ⟨mem_univ _, hd.1.comp e.injective, fun u₁ v₁ u₂ v₂ h1 h2 heq => ?_⟩, ?_⟩
    · have hs := hd.2 (e u₁) (e u₂ |> fun _ => e v₁) (e u₂) (e v₂)
        (e.map_rel_iff.mpr h1) (e.map_rel_iff.mpr h2) heq
      rcases Sym2.eq_iff.mp hs with ⟨a, b⟩ | ⟨a, b⟩
      · rw [e.injective a, e.injective b]
      · rw [e.injective a, e.injective b, Sym2.eq_swap]
    · funext u; simp

/-- Helper: every `x : Fin 3` is `0`, `1`, or `2`. -/
private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> simp

/-- Helper: `val` of `succAbove` across a length equality cast. -/
private lemma val_cast_succAbove {n m : ℕ} (hn : n = m + 1) (x : Fin n) (j : Fin m) :
    (hn.symm ▸ (hn ▸ x).succAbove j).val = if j.val < x.val then j.val else j.val + 1 := by
  subst hn
  by_cases h : j.val < x.val
  · rw [if_pos h]
    have hlt : j.castSucc < x := by simpa [Fin.lt_def] using h
    simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
  · rw [if_neg h]
    have hge : x ≤ j.castSucc := by simp [Fin.le_def]; omega
    simp [Fin.succAbove_of_le_castSucc _ _ hge]

/-- Deleting a vertex of part `p` from `graphTripartite a b c` yields `graphTripartite` with part `p` decremented. -/
def delVTriIso {a b c : ℕ} (w : Fin (a + b + c)) (p : Fin 3) (hp : triPart a b c w = p)
    (a' b' c' : ℕ)
    (ha' : a' = if p = 0 then a - 1 else a)
    (hb' : b' = if p = 1 then b - 1 else b)
    (hc' : c' = if p = 2 then c - 1 else c)
    (hlen : a + b + c = (a' + b' + c') + 1) :
    delV (hlen ▸ graphTripartite a b c) (hlen ▸ w) ≃g graphTripartite a' b' c' := by
  have hpart : ∀ i : Fin (a' + b' + c'),
      triPart a b c (hlen.symm ▸ (hlen ▸ w).succAbove i) = triPart a' b' c' i := by
    intro i
    unfold triPart
    rw [val_cast_succAbove hlen w i]
    have hpw := hp; unfold triPart at hpw
    rcases fin3_cases p with rfl | rfl | rfl
    · simp only [↓reduceIte, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide] at ha' hb' hc'
      have hwa : w.val < a := by split_ifs at hpw <;> omega
      subst ha' hb' hc'; split_ifs <;> omega
    · simp only [show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, show (1 : Fin 3) ≠ 2 by decide] at ha' hb' hc'
      have hwb : a ≤ w.val ∧ w.val < a + b := by split_ifs at hpw <;> omega
      subst ha' hb' hc'; split_ifs <;> omega
    · simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at ha' hb' hc'
      have hwc : a + b ≤ w.val := by split_ifs at hpw <;> omega
      subst ha' hb' hc'; split_ifs <;> omega
  exact {
    toEquiv := Equiv.refl _
    map_rel_iff' := fun {i j} => by
      change (graphTripartite a' b' c').Adj i j ↔
        (hlen ▸ graphTripartite a b c).Adj ((hlen ▸ w).succAbove i) ((hlen ▸ w).succAbove j)
      have hcast_adj : ∀ (n m : ℕ) (hn : n = m + 1) (G : SimpleGraph (Fin n)) (x y : Fin (m + 1)),
          (hn ▸ G).Adj x y ↔ G.Adj (hn.symm ▸ x) (hn.symm ▸ y) := by
        intro n m hn G x y; subst hn; rfl
      rw [hcast_adj (a + b + c) (a' + b' + c') hlen (graphTripartite a b c) _ _]
      change triPart a' b' c' i ≠ triPart a' b' c' j ↔
        triPart a b c (hlen.symm ▸ (hlen ▸ w).succAbove i) ≠
        triPart a b c (hlen.symm ▸ (hlen ▸ w).succAbove j)
      rw [hpart i, hpart j]
  }

/-- Forbidden edge-sum shift set `S i := {sum(e) - f i : e ∈ E(H₀)}` for vertex `i`. -/
def polyForbSet {M k : ℕ} [NeZero M] (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (f : Fin k → ZMod M) (i : Fin k) : Finset (ZMod M) :=
  (H.edgeFinset.image (edgeSum f)).image (fun s => s - f i)

/-- Helper: `Sym2` existential unpacking. -/
private lemma sym2_exists_mk {α : Type*} (e : Sym2 α) : ∃ u v : α, e = s(u, v) := by
  induction e using Sym2.ind with | _ u v => exact ⟨u, v, rfl⟩

lemma card_polyForbSet_eq {M k : ℕ} [NeZero M] (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {f : Fin k → ZMod M} (hf : isDistPolyFin M H f) (i : Fin k) :
    (polyForbSet H f i).card = H.edgeFinset.card := by
  unfold polyForbSet
  rw [Finset.card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h),
      Finset.card_image_of_injOn]
  intro e₁ h₁ e₂ h₂ heq
  rcases sym2_exists_mk e₁ with ⟨u₁, v₁, rfl⟩
  rcases sym2_exists_mk e₂ with ⟨u₂, v₂, rfl⟩
  exact hf.2 u₁ v₁ u₂ v₂ (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂) heq

open Classical in
/-- For `f ∈ IdistPolyFin0 H w_new` extending `f₀ ∈ IdistPolyFin0 (delV H w_new) v₀`,
the new vertex value `x = f w_new` avoids `image f₀` and all `polyForbSet H₀ f₀ i` for `i ∈ N(w_new)`. -/
lemma mem_restricted_avoid_of_isDistPolyFin {M k : ℕ} [NeZero M] (H : SimpleGraph (Fin (k + 1)))
    [DecidableRel H.Adj] (w : Fin (k + 1)) (f : Fin (k + 1) → ZMod M)
    (hf : isDistPolyFin M H f) :
    let U := Finset.univ \ (Finset.univ.image (f ∘ w.succAbove))
    let N := Finset.univ.filter (fun i : Fin k => H.Adj w (w.succAbove i))
    f w ∈ U.filter (fun x => ∀ i ∈ N, x ∉ polyForbSet (delV H w) (f ∘ w.succAbove) i) := by
  intro U N
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩, fun i hi hforb => ?_⟩
  · rcases mem_image.mp hmem with ⟨i, _, hi⟩
    exact Fin.succAbove_ne w i (hf.1 hi)
  · have hadj_i : H.Adj w (w.succAbove i) := (mem_filter.mp hi).2
    unfold polyForbSet at hforb
    rcases mem_image.mp hforb with ⟨s, hs, hsub⟩
    rcases mem_image.mp hs with ⟨e, he, rfl⟩
    rcases sym2_exists_mk e with ⟨u, v, rfl⟩
    have hadj_uv : H.Adj (w.succAbove u) (w.succAbove v) := SimpleGraph.mem_edgeFinset.mp he
    have heq : f (w.succAbove u) + f (w.succAbove v) = f w + f (w.succAbove i) := by
      change f (w.succAbove u) + f (w.succAbove v) - f (w.succAbove i) = f w at hsub
      linear_combination hsub
    have hs_eq := hf.2 (w.succAbove u) (w.succAbove v) w (w.succAbove i) hadj_uv hadj_i heq
    rcases Sym2.eq_iff.mp hs_eq with ⟨a, _⟩ | ⟨_, b⟩
    · exact Fin.succAbove_ne w u a
    · exact Fin.succAbove_ne w v b

/-- **Exact Polygon Restricted-Domain Pair-Out Lemma**:
For odd `M`, non-anchor vertex `p ≠ v₀`, any `q ≠ p`,
`∑_{f ∈ IdistPolyFin0 M H₀ v₀} |((polyForbSet H₀ f p ∩ polyForbSet H₀ f q) \ image f)|
  ≤ (|E(H₀)| - deg(p)) * (|E(H₀)| - 1) * |IdistPolyFin0 M (delV H₀ p) v₀'|`. -/
lemma poly_restricted_pair_out_le {M k : ℕ} [NeZero M] (hodd : M % 2 = 1)
    (H₀ : SimpleGraph (Fin (k + 1))) [DecidableRel H₀.Adj]
    (v₀ p q : Fin (k + 1)) (hp0 : p ≠ v₀) (hpq : p ≠ q) :
    ∑ f ∈ IdistPolyFin0 M H₀ v₀,
      ((polyForbSet H₀ f p ∩ polyForbSet H₀ f q) \ (Finset.univ.image f)).card ≤
    (H₀.edgeFinset.card - H₀.degree p) * (H₀.edgeFinset.card - 1) *
      (IdistPolyFin0 M (delV H₀ p) (Classical.choose (Fin.exists_succAbove_eq hp0.symm))).card := by
  classical
  have : NeZero M := ⟨by omega⟩
  let v₀' : Fin k := Classical.choose (Fin.exists_succAbove_eq hp0.symm)
  have hv₀' : p.succAbove v₀' = v₀ := Classical.choose_spec (Fin.exists_succAbove_eq hp0.symm)
  let E_np := H₀.edgeFinset.filter (fun e => p ∉ e)
  have hE_np_card : E_np.card = H₀.edgeFinset.card - H₀.degree p := by
    have hinc : (H₀.edgeFinset.filter (fun e => p ∈ e)).card = H₀.degree p := by
      have heq : H₀.edgeFinset.filter (fun e => p ∈ e) = H₀.incidenceFinset p := by
        ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
      rw [heq, SimpleGraph.card_incidenceFinset_eq_degree]
    have hpart := Finset.card_filter_add_card_filter_not (s := H₀.edgeFinset) (p := fun e => p ∈ e)
    rw [hinc] at hpart
    dsimp [E_np]; omega
  let BadTriples := (IdistPolyFin0 M H₀ v₀).biUnion (fun f =>
    (((polyForbSet H₀ f p ∩ polyForbSet H₀ f q) \ (Finset.univ.image f))).image (fun x => (f, x)))
  have hLHS : ∑ f ∈ IdistPolyFin0 M H₀ v₀,
      ((polyForbSet H₀ f p ∩ polyForbSet H₀ f q) \ (Finset.univ.image f)).card = BadTriples.card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun f _ => (Finset.card_image_of_injective _ ?_).symm
      intro x₁ x₂ h; exact (Prod.mk.inj h).2
    · intro f₁ _ f₂ _ hne
      refine Finset.disjoint_left.mpr fun ⟨g, x⟩ h1 h2 => ?_
      rcases mem_image.mp h1 with ⟨_, _, e1⟩
      rcases mem_image.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  let Targets := E_np.biUnion (fun e₁ =>
    ((H₀.edgeFinset.erase e₁) ×ˢ IdistPolyFin0 M (delV H₀ p) v₀').image (fun t => (e₁, t.1, t.2)))
  have hTargets_card : Targets.card ≤
      (H₀.edgeFinset.card - H₀.degree p) * (H₀.edgeFinset.card - 1) *
        (IdistPolyFin0 M (delV H₀ p) v₀').card := by
    calc Targets.card
        ≤ ∑ e₁ ∈ E_np, (((H₀.edgeFinset.erase e₁) ×ˢ IdistPolyFin0 M (delV H₀ p) v₀').image
            (fun t => (e₁, t.1, t.2))).card := Finset.card_biUnion_le
      _ ≤ ∑ e₁ ∈ E_np, (H₀.edgeFinset.erase e₁).card * (IdistPolyFin0 M (delV H₀ p) v₀').card :=
            Finset.sum_le_sum fun e₁ _ => (Finset.card_image_le).trans_eq (Finset.card_product _ _)
      _ = ∑ _e₁ ∈ E_np, (H₀.edgeFinset.card - 1) * (IdistPolyFin0 M (delV H₀ p) v₀').card :=
            Finset.sum_congr rfl fun e₁ he₁ => by
              rw [Finset.card_erase_of_mem (mem_filter.mp he₁).1]
      _ = E_np.card * ((H₀.edgeFinset.card - 1) * (IdistPolyFin0 M (delV H₀ p) v₀').card) := by
            rw [Finset.sum_const, smul_eq_mul]
      _ = _ := by rw [hE_np_card]; ring
  -- Choose witness (e₁, e₂) for each (f, x) ∈ BadTriples
  have hwit : ∀ t : (Fin (k + 1) → ZMod M) × ZMod M, t ∈ BadTriples →
      ∃ e₁ ∈ E_np, ∃ e₂ ∈ H₀.edgeFinset.erase e₁,
        edgeSum t.1 e₁ - t.1 p = t.2 ∧ edgeSum t.1 e₂ - t.1 q = t.2 := by
    intro ⟨f, x⟩ hmem
    rcases mem_biUnion.mp hmem with ⟨f', hf', hfx⟩
    rcases mem_image.mp hfx with ⟨x', hx', heq⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rcases mem_sdiff.mp hx' with ⟨hinter, hx_not_img⟩
    rcases mem_inter.mp hinter with ⟨hxp, hxq⟩
    rcases (mem_filter.mp hf').2 with ⟨_, hfinj, _⟩
    rcases mem_image.mp hxp with ⟨s₁, hs₁, hs₁e⟩
    rcases mem_image.mp hs₁ with ⟨e₁, he₁, rfl⟩
    rcases mem_image.mp hxq with ⟨s₂, hs₂, hs₂e⟩
    rcases mem_image.mp hs₂ with ⟨e₂, he₂, rfl⟩
    have hp_not_e₁ : p ∉ e₁ := by
      intro hpe₁
      rcases sym2_exists_mk e₁ with ⟨u, v, rfl⟩
      rcases Sym2.mem_iff.mp hpe₁ with rfl | rfl
      · apply hx_not_img; refine mem_image.mpr ⟨v, mem_univ _, ?_⟩
        rw [edgeSum_mk] at hs₁e; linear_combination hs₁e
      · apply hx_not_img; refine mem_image.mpr ⟨u, mem_univ _, ?_⟩
        rw [edgeSum_mk] at hs₁e; linear_combination hs₁e
    have hene : e₂ ≠ e₁ := by
      intro heq
      subst heq
      have : f' p = f' q := by linear_combination hs₂e - hs₁e
      exact hpq (hfinj this)
    exact ⟨e₁, mem_filter.mpr ⟨he₁, hp_not_e₁⟩, e₂, mem_erase.mpr ⟨hene, he₂⟩, hs₁e, hs₂e⟩
  let pick (t : (Fin (k + 1) → ZMod M) × ZMod M) :
      Sym2 (Fin (k + 1)) × Sym2 (Fin (k + 1)) × (Fin k → ZMod M) :=
    if ht : t ∈ BadTriples then
      let e₁ := Classical.choose (hwit t ht)
      let e₂ := Classical.choose (Classical.choose_spec (hwit t ht)).2
      (e₁, e₂, t.1 ∘ p.succAbove)
    else (s(p, p), s(p, p), fun _ => 0)
  have hmaps : ∀ t ∈ BadTriples, pick t ∈ Targets := by
    intro ⟨f, x⟩ ht
    dsimp only [pick]; rw [dif_pos ht]
    have h1 := Classical.choose_spec (hwit (f, x) ht)
    have h2 := Classical.choose_spec h1.2
    rcases mem_biUnion.mp ht with ⟨f', hf', hfx⟩
    rcases mem_image.mp hfx with ⟨_, _, heq⟩
    have hfeq : f' = f := (Prod.mk.inj heq).1
    subst hfeq
    rcases (mem_filter.mp hf').2 with ⟨hfv0, hfd⟩
    have hg : f' ∘ p.succAbove ∈ IdistPolyFin0 M (delV H₀ p) v₀' :=
      mem_filter.mpr ⟨mem_univ _, by dsimp; rw [hv₀', hfv0], restrict_delV_isDistPolyFin H₀ p hfd⟩
    exact Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, h1.1, mem_image.mpr ⟨(_, _), mem_product.mpr ⟨h2.1, hg⟩, rfl⟩⟩)
  have hinj : Set.InjOn pick (BadTriples : Set _) := by
    intro ⟨f₁, x₁⟩ h1 ⟨f₂, x₂⟩ h2 heq
    dsimp only [pick] at heq; rw [dif_pos (Finset.mem_coe.mp h1), dif_pos (Finset.mem_coe.mp h2)] at heq
    rcases Prod.mk.inj heq with ⟨he₁, hrest⟩
    rcases Prod.mk.inj hrest with ⟨he₂, hg⟩
    set e₁ := Classical.choose (hwit (f₁, x₁) h1)
    set e₂ := Classical.choose (Classical.choose_spec (hwit (f₁, x₁) h1)).2
    have hs1 := Classical.choose_spec (hwit (f₁, x₁) h1)
    have hs1' := Classical.choose_spec hs1.2
    have hs2 := Classical.choose_spec (hwit (f₂, x₂) h2)
    have hs2' := Classical.choose_spec hs2.2
    have he1_np : p ∉ e₁ := (mem_filter.mp hs1.1).2
    have heq_off : ∀ u : Fin (k + 1), u ≠ p → f₁ u = f₂ u := fun u hu => by
      rcases Fin.exists_succAbove_eq hu with ⟨i, rfl⟩
      exact congrFun hg i
    have hsum_e1 : edgeSum f₁ e₁ = edgeSum f₂ e₁ := by
      rcases sym2_exists_mk e₁ with ⟨u, v, he1_eq⟩
      rw [he1_eq] at he1_np ⊢
      have hu : u ≠ p := fun h => he1_np (by rw [h]; exact Sym2.mem_mk_left _ _)
      have hv : v ≠ p := fun h => he1_np (by rw [h]; exact Sym2.mem_mk_right _ _)
      simp only [edgeSum_mk]; rw [heq_off u hu, heq_off v hv]
    have hfp_eq : f₁ p = f₂ p := by
      have eq1a : edgeSum f₁ e₁ - f₁ p = x₁ := hs1'.2.1
      have eq1b : edgeSum f₁ e₂ - f₁ q = x₁ := hs1'.2.2
      have eq2a : edgeSum f₂ e₁ - f₂ p = x₂ := by rw [he₁]; exact hs2'.2.1
      have eq2b : edgeSum f₂ e₂ - f₂ q = x₂ := by rw [he₂]; exact hs2'.2.2
      have hfq : f₁ q = f₂ q := heq_off q hpq.symm
      by_cases hpe₂ : p ∈ e₂
      · rcases sym2_exists_mk e₂ with ⟨u, v, he2_eq⟩
        have hs1'_e : s(u, v) ∈ H₀.edgeFinset.erase e₁ := by rw [← he2_eq]; exact hs1'.1
        rw [he2_eq] at hpe₂ eq1b eq2b
        rcases Sym2.mem_iff.mp hpe₂ with rfl | rfl
        · have hv : v ≠ p := (H₀.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (mem_erase.mp hs1'_e).2)).symm
          have hfv := heq_off v hv
          simp only [edgeSum_mk] at eq1b eq2b
          refine two_mul_cancel_odd' hodd ?_
          linear_combination eq1b - eq1a - eq2b + eq2a + hsum_e1 + hfq - hfv
        · have hu : u ≠ p := H₀.ne_of_adj (SimpleGraph.mem_edgeFinset.mp (mem_erase.mp hs1'_e).2)
          have hfu := heq_off u hu
          simp only [edgeSum_mk] at eq1b eq2b
          refine two_mul_cancel_odd' hodd ?_
          linear_combination eq1b - eq1a - eq2b + eq2a + hsum_e1 + hfq - hfu
      · have hsum_e2 : edgeSum f₁ e₂ = edgeSum f₂ e₂ := by
          rcases sym2_exists_mk e₂ with ⟨u, v, he2_eq⟩
          rw [he2_eq] at hpe₂ ⊢
          have hu : u ≠ p := fun h => hpe₂ (by rw [h]; exact Sym2.mem_mk_left _ _)
          have hv : v ≠ p := fun h => hpe₂ (by rw [h]; exact Sym2.mem_mk_right _ _)
          simp only [edgeSum_mk]; rw [heq_off u hu, heq_off v hv]
        linear_combination eq1b - eq1a - eq2b + eq2a + hsum_e1 - hsum_e2 + hfq
    have hfeq : f₁ = f₂ := funext fun u => if hu : u = p then hu ▸ hfp_eq else heq_off u hu
    have hxeq : x₁ = x₂ := by
      have eq1a : edgeSum f₁ e₁ - f₁ p = x₁ := hs1'.2.1
      have eq2a : edgeSum f₂ e₁ - f₂ p = x₂ := by rw [he₁]; exact hs2'.2.1
      rw [hfeq] at eq1a; exact eq1a.symm.trans eq2a
    exact Prod.ext hfeq hxeq
  rw [hLHS]
  exact (Finset.card_le_card_of_injOn pick hmaps hinj).trans hTargets_card

/-- **Exact Polygon `V₀`-Hit Lemma** for a non-adjacent pair `(i, w)` (or `i = w ≠ v₀`):
`#{f ∈ IdistPolyFin0 M H₀ v₀ : f w ∈ polyForbSet H₀ f i}
  ≤ (|E(H₀)| - deg(p)) * |IdistPolyFin0 M (delV H₀ p) v₀'|`,
where `p ∈ {i, w}` is non-anchor and `¬ H₀.Adj i w`. -/
lemma poly_restricted_v0_pair_le {M k : ℕ} [NeZero M] (hodd : M % 2 = 1)
    (H₀ : SimpleGraph (Fin (k + 1))) [DecidableRel H₀.Adj]
    (v₀ i w : Fin (k + 1)) (hnadj : ¬ H₀.Adj i w)
    (p : Fin (k + 1)) (hp_mem : p = i ∨ p = w) (hp0 : p ≠ v₀) :
    ((IdistPolyFin0 M H₀ v₀).filter (fun f => f w ∈ polyForbSet H₀ f i)).card ≤
      (H₀.edgeFinset.card - H₀.degree p) *
        (IdistPolyFin0 M (delV H₀ p) (Classical.choose (Fin.exists_succAbove_eq hp0.symm))).card := by
  classical
  have : NeZero M := ⟨by omega⟩
  let v₀' : Fin k := Classical.choose (Fin.exists_succAbove_eq hp0.symm)
  have hv₀' : p.succAbove v₀' = v₀ := Classical.choose_spec (Fin.exists_succAbove_eq hp0.symm)
  let E_np := H₀.edgeFinset.filter (fun e => p ∉ e)
  have hE_np_card : E_np.card = H₀.edgeFinset.card - H₀.degree p := by
    have hinc : (H₀.edgeFinset.filter (fun e => p ∈ e)).card = H₀.degree p := by
      have heq : H₀.edgeFinset.filter (fun e => p ∈ e) = H₀.incidenceFinset p := by
        ext e; simp [SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet]
      rw [heq, SimpleGraph.card_incidenceFinset_eq_degree]
    have hpart := Finset.card_filter_add_card_filter_not (s := H₀.edgeFinset) (p := fun e => p ∈ e)
    rw [hinc] at hpart; dsimp [E_np]; omega
  let Bad := (IdistPolyFin0 M H₀ v₀).filter (fun f => f w ∈ polyForbSet H₀ f i)
  have hwit : ∀ f ∈ Bad, ∃ e ∈ E_np, edgeSum f e = f i + f w := by
    intro f hf
    rcases (mem_filter.mp (mem_filter.mp hf).1).2 with ⟨_, hfinj, _⟩
    have hforb := (mem_filter.mp hf).2
    rcases mem_image.mp hforb with ⟨s, hs, hsub⟩
    rcases mem_image.mp hs with ⟨e, he, rfl⟩
    have hsum : edgeSum f e = f i + f w := by linear_combination hsub
    have hnot : p ∉ e := by
      intro hpe
      rcases sym2_exists_mk e with ⟨u, v, rfl⟩
      have hadj_uv : H₀.Adj u v := SimpleGraph.mem_edgeFinset.mp he
      rcases hp_mem with rfl | rfl <;> rcases Sym2.mem_iff.mp hpe with rfl | rfl
      · have : f v = f w := by simp only [edgeSum_mk] at hsum; linear_combination hsum
        exact hnadj (hfinj this ▸ hadj_uv)
      · have : f u = f w := by simp only [edgeSum_mk] at hsum; linear_combination hsum
        exact hnadj (hfinj this ▸ hadj_uv.symm)
      · have : f v = f i := by simp only [edgeSum_mk] at hsum; linear_combination hsum
        exact hnadj (hfinj this ▸ hadj_uv.symm)
      · have : f u = f i := by simp only [edgeSum_mk] at hsum; linear_combination hsum
        exact hnadj (hfinj this ▸ hadj_uv)
    exact ⟨e, mem_filter.mpr ⟨he, hnot⟩, hsum⟩
  let pick (f : Fin (k + 1) → ZMod M) : Sym2 (Fin (k + 1)) × (Fin k → ZMod M) :=
    if hf : f ∈ Bad then (Classical.choose (hwit f hf), f ∘ p.succAbove)
    else (s(p, p), fun _ => 0)
  have hmaps : ∀ f ∈ Bad, pick f ∈ E_np ×ˢ IdistPolyFin0 M (delV H₀ p) v₀' := by
    intro f hf
    dsimp only [pick]; rw [dif_pos hf]
    rcases (mem_filter.mp (mem_filter.mp hf).1).2 with ⟨hfv0, hfd⟩
    exact Finset.mem_coe.mpr (mem_product.mpr ⟨(Classical.choose_spec (hwit f hf)).1,
      mem_filter.mpr ⟨mem_univ _, by dsimp; rw [hv₀', hfv0], restrict_delV_isDistPolyFin H₀ p hfd⟩⟩)
  have hinj : Set.InjOn pick (Bad : Set _) := by
    intro f₁ h1 f₂ h2 heq
    dsimp only [pick] at heq; rw [dif_pos (Finset.mem_coe.mp h1), dif_pos (Finset.mem_coe.mp h2)] at heq
    rcases Prod.mk.inj heq with ⟨he, hg⟩
    set e := Classical.choose (hwit f₁ h1)
    have h1s := Classical.choose_spec (hwit f₁ h1)
    have h2s := Classical.choose_spec (hwit f₂ h2)
    have he2 : edgeSum f₂ e = f₂ i + f₂ w := by rw [he]; exact h2s.2
    have heq_off : ∀ u : Fin (k + 1), u ≠ p → f₁ u = f₂ u := fun u hu => by
      rcases Fin.exists_succAbove_eq hu with ⟨j, rfl⟩; exact congrFun hg j
    have hsum_eq : edgeSum f₁ e = edgeSum f₂ e := by
      have he_np : p ∉ e := (mem_filter.mp h1s.1).2
      rcases sym2_exists_mk e with ⟨u, v, he_eq⟩
      rw [he_eq] at he_np ⊢
      have hu : u ≠ p := fun h => he_np (by rw [h]; exact Sym2.mem_mk_left _ _)
      have hv : v ≠ p := fun h => he_np (by rw [h]; exact Sym2.mem_mk_right _ _)
      simp only [edgeSum_mk]; rw [heq_off u hu, heq_off v hv]
    have hfp_eq : f₁ p = f₂ p := by
      by_cases hiw : i = w
      · subst hiw
        have hp_eq : p = i := by rcases hp_mem with rfl | rfl <;> rfl
        subst hp_eq
        exact two_mul_cancel_odd' hodd (by linear_combination h1s.2.symm + hsum_eq + he2)
      · rcases hp_mem with rfl | rfl
        · have hfw := heq_off w (Ne.symm hiw)
          linear_combination h1s.2.symm + hsum_eq + he2 - hfw
        · have hfi := heq_off i hiw
          linear_combination h1s.2.symm + hsum_eq + he2 - hfi
    exact funext fun u => if hu : u = p then hu ▸ hfp_eq else heq_off u hu
  calc Bad.card
      ≤ (E_np ×ˢ IdistPolyFin0 M (delV H₀ p) v₀').card := Finset.card_le_card_of_injOn pick hmaps hinj
    _ = E_np.card * (IdistPolyFin0 M (delV H₀ p) v₀').card := Finset.card_product _ _
    _ = _ := by rw [hE_np_card]

/-- Helper: `hdel_le` for deleting a non-anchor vertex of `graphTripartite sa sb sc`. -/
private lemma card_IdistPolyFin0_delV_tri_le {M sa sb sc ubA ubB ubC : ℕ} [NeZero M]
    (hsa : 1 ≤ sa) (pt : Fin 3)
    (hsubA : pt ≠ 0 → ∀ (h2 : 2 ≤ sa), (IdistPolyFin0 M (graphTripartite (sa - 1) sb sc) ⟨0, by omega⟩).card ≤ ubA)
    (hsubB : pt ≠ 1 → 1 ≤ sb → (IdistPolyFin0 M (graphTripartite sa (sb - 1) sc) ⟨0, by omega⟩).card ≤ ubB)
    (hsubC : pt ≠ 2 → 1 ≤ sc → (IdistPolyFin0 M (graphTripartite sa sb (sc - 1)) ⟨0, by omega⟩).card ≤ ubC)
    (hv0_eq : sa + sb + sc = (sa + sb + sc - 1) + 1)
    (p : Fin (sa + sb + sc)) (hp0 : p ≠ ⟨0, by omega⟩) (hpp : triPart sa sb sc p ≠ pt) :
    (IdistPolyFin0 M (delV (hv0_eq ▸ graphTripartite sa sb sc) (hv0_eq ▸ p))
      (Classical.choose (Fin.exists_succAbove_eq (show hv0_eq ▸ p ≠ hv0_eq ▸ (⟨0, by omega⟩ : Fin (sa + sb + sc)) from
        fun h => hp0 (by
          have hc' : ∀ (n m : ℕ) (hn : n = m) (x y : Fin n), (hn ▸ x) = (hn ▸ y) → x = y := by
            intro n m hn x y hh; subst hn; exact hh
          exact hc' _ _ hv0_eq _ _ h)).symm))).card ≤
      match triPart sa sb sc p with | 0 => ubA | 1 => ubB | 2 => ubC := by
  classical
  let v0_idx : Fin (sa + sb + sc) := ⟨0, by omega⟩
  let hp0' : hv0_eq ▸ p ≠ hv0_eq ▸ v0_idx := fun h => hp0 (by
    have hc' : ∀ (n m : ℕ) (hn : n = m) (x y : Fin n), (hn ▸ x) = (hn ▸ y) → x = y := by
      intro n m hn x y hh; subst hn; exact hh
    exact hc' _ _ hv0_eq _ _ h)
  let v0' := Classical.choose (Fin.exists_succAbove_eq hp0'.symm)
  have hv0' : (hv0_eq ▸ p).succAbove v0' = hv0_eq ▸ v0_idx :=
    Classical.choose_spec (Fin.exists_succAbove_eq hp0'.symm)
  have hv0'_val : v0'.val = 0 := by
    have hlt : 0 < p.val := Nat.pos_of_ne_zero fun h => hp0 (Fin.ext h)
    have h := congrArg Fin.val hv0'
    have hcast_v : ∀ (n m : ℕ) (hn : n = m) (x : Fin n), (hn ▸ x).val = x.val := by
      intro n m hn x; subst hn; rfl
    have hval_s := val_cast_succAbove hv0_eq p v0'
    have h_eq : (hv0_eq.symm ▸ (hv0_eq ▸ p).succAbove v0').val = (hv0_eq.symm ▸ hv0_eq ▸ v0_idx).val :=
      congrArg (fun x => (hv0_eq.symm ▸ x).val) hv0'
    have h_rhs : (hv0_eq.symm ▸ hv0_eq ▸ v0_idx).val = 0 := by
      rw [hcast_v _ _ hv0_eq.symm _, hcast_v _ _ hv0_eq _]
    rw [hval_s, h_rhs] at h_eq; split_ifs at h_eq; omega
  have hsub_of_iso : ∀ (sa' sb' sc' : ℕ) (hsa' : 1 ≤ sa')
      (ha' : sa' = if triPart sa sb sc p = 0 then sa - 1 else sa)
      (hb' : sb' = if triPart sa sb sc p = 1 then sb - 1 else sb)
      (hc' : sc' = if triPart sa sb sc p = 2 then sc - 1 else sc)
      (hlen' : sa + sb + sc = (sa' + sb' + sc') + 1),
      (IdistPolyFin0 M (delV (hv0_eq ▸ graphTripartite sa sb sc) (hv0_eq ▸ p)) v0').card =
        (IdistPolyFin0 M (graphTripartite sa' sb' sc') ⟨0, by omega⟩).card := by
    intro sa' sb' sc' hsa' ha' hb' hc' hlen'
    have h1 : (IdistPolyFin0 M (delV (hlen' ▸ graphTripartite sa sb sc) (hlen' ▸ p)) ⟨0, by omega⟩).card =
        (IdistPolyFin0 M (graphTripartite sa' sb' sc') ⟨0, by omega⟩).card := by
      let e := delVTriIso p (triPart sa sb sc p) rfl sa' sb' sc' ha' hb' hc' hlen'
      refine Finset.card_bij (fun f _ => f ∘ e.symm) ?_ ?_ ?_
      · intro f hf
        rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
        have he0 : e.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
        refine mem_filter.mpr ⟨mem_univ _, by change f (e.symm ⟨0, _⟩) = 0; rw [he0, hf0],
          hfd.1.comp e.symm.injective, fun u₁ v₁ u₂ v₂ h1 h2 heq => ?_⟩
        have hs := hfd.2 _ _ _ _ (e.symm.map_rel_iff.mpr h1) (e.symm.map_rel_iff.mpr h2) heq
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e.symm.injective e1, e.symm.injective e2]
        · rw [e.symm.injective e1, e.symm.injective e2, Sym2.eq_swap]
      · intro f₁ _ f₂ _ h; funext u; have := congrFun h (e u); simpa using this
      · intro g hg
        rcases (mem_filter.mp hg).2 with ⟨hg0, hgd⟩
        refine ⟨g ∘ e, mem_filter.mpr ⟨mem_univ _, by change g (e ⟨0, _⟩) = 0; exact hg0,
          hgd.1.comp e.injective, fun u₁ v₁ u₂ v₂ h1 h2 heq => ?_⟩, funext fun _ => rfl⟩
        have hs := hgd.2 _ _ _ _ (e.map_rel_iff.mpr h1) (e.map_rel_iff.mpr h2) heq
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · rw [e.injective e1, e.injective e2]
        · rw [e.injective e1, e.injective e2, Sym2.eq_swap]
    have hv0'_eq : v0' = ⟨0, by omega⟩ := Fin.ext hv0'_val
    rw [hv0'_eq]
    have hc_eq : ∀ (n m1 m2 : ℕ) (h1' : n = m1 + 1) (h2' : n = m2 + 1) (G : SimpleGraph (Fin n)) (x : Fin n)
        (hp1 : 0 < m1) (hp2 : 0 < m2),
        (IdistPolyFin0 M (delV (h1' ▸ G) (h1' ▸ x)) ⟨0, hp1⟩).card =
        (IdistPolyFin0 M (delV (h2' ▸ G) (h2' ▸ x)) ⟨0, hp2⟩).card := by
      intro n m1 m2 h1' h2' G x hp1 hp2; subst h1'; cases (Nat.succ.inj h2'); rfl
    exact (hc_eq _ _ _ hv0_eq hlen' _ _ (by omega) (by omega)).trans h1
  rcases fin3_cases (triPart sa sb sc p) with h0 | h1 | h2
  · rw [h0] at hpp ⊢
    have hp_lt : p.val < sa := by unfold triPart at h0; split_ifs at h0 <;> omega
    have hsa2 : 2 ≤ sa := by have : 0 < p.val := Nat.pos_of_ne_zero fun h => hp0 (Fin.ext h); omega
    rw [hsub_of_iso (sa - 1) sb sc (by omega) (by simp [h0]) (by simp [h0]) (by simp [h0]) (by omega)]
    exact hsubA hpp.symm hsa2
  · rw [h1] at hpp ⊢
    have hsb1 : 1 ≤ sb := by unfold triPart at h1; split_ifs at h1 <;> omega
    rw [hsub_of_iso sa (sb - 1) sc hsa (by simp [h1]) (by simp [h1]) (by simp [h1]) (by omega)]
    exact hsubB hpp.symm hsb1
  · rw [h2] at hpp ⊢
    have hsc1 : 1 ≤ sc := by unfold triPart at h2; split_ifs at h2 <;> omega
    rw [hsub_of_iso sa sb (sc - 1) hsa (by simp [h2]) (by simp [h2]) (by simp [h2]) (by omega)]
    exact hsubC hpp.symm hsc1

/-- Helper: cardinality of each part restricted to `N = {i | triPart i ≠ pt}`. -/
private lemma card_N_filter_tri {sa sb sc : ℕ} (pt q : Fin 3) :
    ((Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)).filter
      (fun i => triPart sa sb sc i = q)).card =
      if q = pt then 0 else match q with | 0 => sa | 1 => sb | 2 => sc := by
  by_cases hqp : q = pt
  · rw [if_pos hqp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi hq; exact (mem_filter.mp hi).2 (hq.trans hqp)
  · rw [if_neg hqp]
    have heq : (Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)).filter
        (fun i => triPart sa sb sc i = q) = Finset.univ.filter (fun i => triPart sa sb sc i = q) := by
      ext i; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]; intro h; rw [h]; exact hqp
    rw [heq, card_triPart_eq']

/-- Helper: `2 * n.choose 2 = n * (n - 1)`. -/
private lemma two_mul_choose2 (n : ℕ) : n * (n - 1) = 2 * n.choose 2 := by
  have hdvd : 2 ∣ n * (n - 1) := by
    cases Nat.even_or_odd n with
    | inl he => rcases he with ⟨t, rfl⟩; exact ⟨t * (t + t - 1), by ring⟩
    | inr ho => rcases ho with ⟨t, rfl⟩; exact ⟨(2 * t + 1) * t, by rw [show 2 * t + 1 - 1 = 2 * t by omega]; ring⟩
  rw [Nat.choose_two_right, Nat.mul_div_cancel' hdvd]

/-- Helper: exact evaluation of `∑ p ∈ N.offDiag, g p.1 p.2` for tripartite neighbor set `N`. -/
private lemma sum_eq_zero_of_card_zero {α : Type*} {s : Finset α} (h : s.card = 0) (f : α → ℕ) :
    ∑ x ∈ s, f x = 0 := by
  have he : s = ∅ := Finset.card_eq_zero.mp h
  rw [he, Finset.sum_empty]

private lemma sum_offDiag_tri_eq {sa sb sc pA pB pC : ℕ} (hsa : 1 ≤ sa) (pt : Fin 3) :
    let v0 := sa + sb + sc
    let v0_idx : Fin v0 := ⟨0, by omega⟩
    let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
    let pv (i : Fin v0) := match triPart sa sb sc i with | 0 => pA | 1 => pB | 2 => pC
    let g (i j : Fin v0) := if i = v0_idx then pv j else if j = v0_idx then pv i else min (pv i) (pv j)
    ∑ p ∈ N.offDiag, g p.1 p.2 =
      2 * (match pt with
        | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
        | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
        | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB) := by
  intro v0 v0_idx N pv g
  let NA := N.filter (fun i => triPart sa sb sc i = 0)
  let NB := N.filter (fun i => triPart sa sb sc i = 1)
  let NC := N.filter (fun i => triPart sa sb sc i = 2)
  have h0_tp : triPart sa sb sc v0_idx = 0 := by dsimp [triPart, v0_idx]; rw [if_pos (by omega)]
  have hNA_c : NA.card = if pt = 0 then 0 else sa := by
    have h : NA.card = if (0 : Fin 3) = pt then 0 else sa := card_N_filter_tri pt 0
    rw [h]; by_cases h0 : pt = 0 <;> simp [h0, eq_comm]
  have hNB_c : NB.card = if pt = 1 then 0 else sb := by
    have h : NB.card = if (1 : Fin 3) = pt then 0 else sb := card_N_filter_tri pt 1
    rw [h]; by_cases h1 : pt = 1 <;> simp [h1, eq_comm]
  have hNC_c : NC.card = if pt = 2 then 0 else sc := by
    have h : NC.card = if (2 : Fin 3) = pt then 0 else sc := card_N_filter_tri pt 2
    rw [h]; by_cases h2 : pt = 2 <;> simp [h2, eq_comm]
  have hsplit_off : ∑ p ∈ N.offDiag, g p.1 p.2 = ∑ i ∈ N, ∑ j ∈ N.erase i, g i j := by
    have heq : N.offDiag = N.biUnion (fun i => (N.erase i).image (fun j => (i, j))) := by
      ext ⟨i, j⟩; simp [mem_offDiag, mem_biUnion, mem_erase, and_comm, and_left_comm, ne_comm]
    rw [heq, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ => ?_
      exact Finset.sum_image (f := fun p : Fin v0 × Fin v0 => g p.1 p.2) (g := fun j => (i, j)) (fun _ _ _ _ h => (Prod.mk.inj h).2)
    · intro i₁ _ i₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
        exact hne ((Prod.mk.inj e1).1.trans (Prod.mk.inj e2).1.symm)
  have hpart_N : ∀ (fn : Fin v0 → ℕ), ∑ x ∈ N, fn x =
      (∑ x ∈ NA, fn x) + (∑ x ∈ NB, fn x) + (∑ x ∈ NC, fn x) := fun fn => by
    have hNeq : N = NA ∪ NB ∪ NC := by
      ext i; simp only [NA, NB, NC, mem_union, mem_filter]
      constructor
      · intro hi; rcases fin3_cases (triPart sa sb sc i) with h | h | h
        · exact Or.inl (Or.inl ⟨hi, h⟩)
        · exact Or.inl (Or.inr ⟨hi, h⟩)
        · exact Or.inr ⟨hi, h⟩
      · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
    have dAB : Disjoint NA NB := Finset.disjoint_left.mpr fun i h1 h2 =>
      absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
    have dABC : Disjoint (NA ∪ NB) NC := Finset.disjoint_left.mpr fun i h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1'
      · have h02 : (0 : Fin 3) = 2 := (mem_filter.mp h1').2.symm.trans (mem_filter.mp h2).2; exact absurd h02 (by decide)
      · have h12 : (1 : Fin 3) = 2 := (mem_filter.mp h1').2.symm.trans (mem_filter.mp h2).2; exact absurd h12 (by decide)
    rw [hNeq, Finset.sum_union dABC, Finset.sum_union dAB]
  have hne_B : ∀ j ∈ NB, j ≠ v0_idx := fun j hj h => by
    have h2 := (mem_filter.mp hj).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
  have hne_C : ∀ j ∈ NC, j ≠ v0_idx := fun j hj h => by
    have h2 := (mem_filter.mp hj).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
  have hsum_j_0 : v0_idx ∈ N → ∑ j ∈ N.erase v0_idx, g v0_idx j =
      (if pt = 0 then 0 else (sa - 1) * pA) + (if pt = 1 then 0 else sb * pB) +
      (if pt = 2 then 0 else sc * pC) := by
    intro hv0N
    have hpt0 : pt ≠ 0 := fun h => (mem_filter.mp hv0N).2 (h0_tp.trans h.symm)
    have hadd : pv v0_idx + ∑ j ∈ N.erase v0_idx, pv j = ∑ j ∈ N, pv j := Finset.add_sum_erase N pv hv0N
    have htot : ∑ j ∈ N, pv j = sa * pA + (if pt = 1 then 0 else sb * pB) + (if pt = 2 then 0 else sc * pC) := by
      rw [hpart_N]
      have sA : ∑ j ∈ NA, pv j = sa * pA := by
        calc ∑ j ∈ NA, pv j = ∑ _j ∈ NA, pA := Finset.sum_congr rfl fun j hj => by simp [pv, (mem_filter.mp hj).2]
          _ = NA.card * pA := by rw [Finset.sum_const, smul_eq_mul]
          _ = sa * pA := by rw [hNA_c, if_neg hpt0]
      have sB : ∑ j ∈ NB, pv j = if pt = 1 then 0 else sb * pB := by
        calc ∑ j ∈ NB, pv j = ∑ _j ∈ NB, pB := Finset.sum_congr rfl fun j hj => by simp [pv, (mem_filter.mp hj).2]
          _ = NB.card * pB := by rw [Finset.sum_const, smul_eq_mul]
          _ = _ := by rw [hNB_c]; split_ifs <;> simp
      have sC : ∑ j ∈ NC, pv j = if pt = 2 then 0 else sc * pC := by
        calc ∑ j ∈ NC, pv j = ∑ _j ∈ NC, pC := Finset.sum_congr rfl fun j hj => by simp [pv, (mem_filter.mp hj).2]
          _ = NC.card * pC := by rw [Finset.sum_const, smul_eq_mul]
          _ = _ := by rw [hNC_c]; split_ifs <;> simp
      rw [sA, sB, sC]
    have hcg : ∑ j ∈ N.erase v0_idx, g v0_idx j = ∑ j ∈ N.erase v0_idx, pv j :=
      Finset.sum_congr rfl fun j _ => by simp [g]
    have hpv0 : pv v0_idx = pA := by simp [pv, h0_tp]
    have hsap : sa * pA = (sa - 1) * pA + pA := by
      conv_lhs => rw [show sa = (sa - 1) + 1 by omega]
      rw [add_mul, one_mul]
    rw [hcg, if_neg hpt0]
    rw [hpv0, htot, hsap] at hadd; omega
  have hsum_j_non0 : ∀ (i : Fin v0), i ∈ N → i ≠ v0_idx →
      (∑ j ∈ N.erase i, g i j) + pv i =
        (if pt = 0 then 0 else pv i + (sa - 1) * min (pv i) pA) +
        (if pt = 1 then 0 else sb * min (pv i) pB) +
        (if pt = 2 then 0 else sc * min (pv i) pC) := by
    intro i hi hi0
    let fi (j : Fin v0) := if j = v0_idx then pv i else min (pv i) (pv j)
    have hcg : ∑ j ∈ N.erase i, g i j = ∑ j ∈ N.erase i, fi j :=
      Finset.sum_congr rfl fun j _ => by simp [g, fi, hi0]
    have hadd : fi i + ∑ j ∈ N.erase i, fi j = ∑ j ∈ N, fi j := Finset.add_sum_erase N fi hi
    have hfii : fi i = pv i := by simp [fi, hi0]
    rw [hcg, ← hfii, add_comm, hadd, hpart_N]
    have sA : ∑ j ∈ NA, fi j = if pt = 0 then 0 else pv i + (sa - 1) * min (pv i) pA := by
      by_cases hpt0 : pt = 0
      · rw [if_pos hpt0]; exact sum_eq_zero_of_card_zero (by rw [hNA_c, if_pos hpt0]) fi
      · rw [if_neg hpt0]
        have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; exact Ne.symm hpt0⟩, h0_tp⟩
        rw [← Finset.add_sum_erase NA fi hm0]
        have h1 : fi v0_idx = pv i := by simp [fi]
        have h2 : ∑ j ∈ NA.erase v0_idx, fi j = (sa - 1) * min (pv i) pA := by
          calc ∑ j ∈ NA.erase v0_idx, fi j = ∑ _j ∈ NA.erase v0_idx, min (pv i) pA :=
                Finset.sum_congr rfl fun j hj => by simp [fi, (mem_erase.mp hj).1, pv, (mem_filter.mp (mem_erase.mp hj).2).2]
            _ = (NA.erase v0_idx).card * min (pv i) pA := by rw [Finset.sum_const, smul_eq_mul]
            _ = (sa - 1) * min (pv i) pA := by rw [Finset.card_erase_of_mem hm0, hNA_c, if_neg hpt0]
        rw [h1, h2]
    have sB : ∑ j ∈ NB, fi j = if pt = 1 then 0 else sb * min (pv i) pB := by
      calc ∑ j ∈ NB, fi j = ∑ _j ∈ NB, min (pv i) pB :=
            Finset.sum_congr rfl fun j hj => by simp [fi, hne_B j hj, pv, (mem_filter.mp hj).2]
        _ = NB.card * min (pv i) pB := by rw [Finset.sum_const, smul_eq_mul]
        _ = _ := by rw [hNB_c]; split_ifs <;> simp
    have sC : ∑ j ∈ NC, fi j = if pt = 2 then 0 else sc * min (pv i) pC := by
      calc ∑ j ∈ NC, fi j = ∑ _j ∈ NC, min (pv i) pC :=
            Finset.sum_congr rfl fun j hj => by simp [fi, hne_C j hj, pv, (mem_filter.mp hj).2]
        _ = NC.card * min (pv i) pC := by rw [Finset.sum_const, smul_eq_mul]
        _ = _ := by rw [hNC_c]; split_ifs <;> simp
    rw [sA, sB, sC, hfii]
  have hsa_add : (sa - 1) * pA + (sa - 1) * ((sa - 1) * pA) =
      2 * (sa - 1) * pA + ((sa - 1) * (sa - 1 - 1)) * pA := by
    cases h : sa - 1 with
    | zero => simp
    | succ t => simp only [Nat.add_sub_cancel]; ring
  have hmul_sub : ∀ (m x : ℕ), m * (m - 1) * x + m * x = m * (m * x) := fun m x => by
    cases m with | zero => simp | succ t => simp only [Nat.add_sub_cancel]; ring
  have hsum_const_add : ∀ (S : Finset (Fin v0)) (x rhs : ℕ),
      (∀ i ∈ S, (∑ j ∈ N.erase i, g i j) + x = rhs) →
      (∑ i ∈ S, ∑ j ∈ N.erase i, g i j) + S.card * x = S.card * rhs := by
    intro S x rhs h
    calc (∑ i ∈ S, ∑ j ∈ N.erase i, g i j) + S.card * x
        = ∑ i ∈ S, ((∑ j ∈ N.erase i, g i j) + x) := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
      _ = ∑ _i ∈ S, rhs := Finset.sum_congr rfl h
      _ = S.card * rhs := by rw [Finset.sum_const, smul_eq_mul]
  rw [hsplit_off, hpart_N]
  rcases fin3_cases pt with rfl | rfl | rfl
  · have hA0 : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j = 0 := sum_eq_zero_of_card_zero (by rw [hNA_c]; simp) _
    have hB_s := hsum_const_add NB pB (sb * pB + sc * min pB pC) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_B i hi)
      have hpi : pv i = pB := by simp [pv, (mem_filter.mp hi).2]
      rw [hpi] at hs; simp only [↓reduceIte, zero_add, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, min_self] at hs; exact hs
    rw [hNB_c, if_neg (by decide : (0 : Fin 3) ≠ 1)] at hB_s
    have hC_s := hsum_const_add NC pC (sb * min pB pC + sc * pC) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_C i hi)
      have hpi : pv i = pC := by simp [pv, (mem_filter.mp hi).2]
      rw [hpi] at hs; simp only [↓reduceIte, zero_add, show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide, min_self, min_comm pC pB] at hs; exact hs
    rw [hNC_c, if_neg (by decide : (0 : Fin 3) ≠ 2)] at hC_s
    have hB : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = (sb * (sb - 1)) * pB + sb * sc * min pB pC := by
      have hm := hmul_sub sb pB
      have he : sb * (sb * pB + sc * min pB pC) = (sb * (sb - 1)) * pB + sb * sc * min pB pC + sb * pB := by
        calc sb * (sb * pB + sc * min pB pC) = sb * (sb * pB) + sb * sc * min pB pC := by ring
          _ = (sb * (sb - 1) * pB + sb * pB) + sb * sc * min pB pC := by rw [← hm]
          _ = _ := by ring
      exact Nat.add_right_cancel (hB_s.trans he)
    have hC : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = (sc * (sc - 1)) * pC + sb * sc * min pB pC := by
      have hm := hmul_sub sc pC
      have he : sc * (sb * min pB pC + sc * pC) = (sc * (sc - 1)) * pC + sb * sc * min pB pC + sc * pC := by
        calc sc * (sb * min pB pC + sc * pC) = sc * (sc * pC) + sb * sc * min pB pC := by ring
          _ = (sc * (sc - 1) * pC + sc * pC) + sb * sc * min pB pC := by rw [← hm]
          _ = _ := by ring
      exact Nat.add_right_cancel (hC_s.trans he)
    rw [hA0, hB, hC, two_mul_choose2 sb, two_mul_choose2 sc]; ring
  · have hB0 : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = 0 := sum_eq_zero_of_card_zero (by rw [hNB_c]; simp) _
    have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; decide⟩, h0_tp⟩
    have hA_s := hsum_const_add (NA.erase v0_idx) pA (pA + (sa - 1) * pA + sc * min pA pC) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
      have hpi : pv i = pA := by simp [pv, (mem_filter.mp (mem_erase.mp hi).2).2]
      rw [hpi] at hs; simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero, min_self] at hs; exact hs
    rw [Finset.card_erase_of_mem hm0, hNA_c, if_neg (by decide : (1 : Fin 3) ≠ 0)] at hA_s
    have hA : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j =
        ((sa - 1) * pA + sc * pC) + (sa - 1) * ((sa - 1) * pA + sc * min pA pC) := by
      rw [← Finset.add_sum_erase NA _ hm0, hsum_j_0 (mem_filter.mp hm0).1]
      simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero]
      have he : (sa - 1) * (pA + (sa - 1) * pA + sc * min pA pC) =
          (sa - 1) * ((sa - 1) * pA + sc * min pA pC) + (sa - 1) * pA := by ring
      rw [Nat.add_right_cancel (hA_s.trans he)]
    have hC_s := hsum_const_add NC pC (pC + (sa - 1) * min pA pC + sc * pC) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_C i hi)
      have hpi : pv i = pC := by simp [pv, (mem_filter.mp hi).2]
      rw [hpi] at hs; simp only [show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte, add_zero, min_self, min_comm pC pA] at hs; exact hs
    rw [hNC_c, if_neg (by decide : (1 : Fin 3) ≠ 2)] at hC_s
    have hC : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1)) * pC := by
      have hm := hmul_sub sc pC
      have he : sc * (pC + (sa - 1) * min pA pC + sc * pC) =
          sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1)) * pC + sc * pC := by
        calc sc * (pC + (sa - 1) * min pA pC + sc * pC) = sc * pC + (sa - 1) * sc * min pA pC + sc * (sc * pC) := by ring
          _ = sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1) * pC + sc * pC) := by rw [← hm]
          _ = _ := by ring
      exact Nat.add_right_cancel (hC_s.trans he)
    rw [hB0, hA, hC]; dsimp only
    calc ((sa - 1) * pA + sc * pC) + (sa - 1) * ((sa - 1) * pA + sc * min pA pC) + 0 +
          (sc * pC + (sa - 1) * sc * min pA pC + (sc * (sc - 1)) * pC)
        = ((sa - 1) * pA + (sa - 1) * ((sa - 1) * pA)) + 2 * sc * pC +
          (sc * (sc - 1)) * pC + 2 * (sa - 1) * sc * min pA pC := by ring
      _ = _ := by rw [hsa_add, two_mul_choose2 (sa - 1), two_mul_choose2 sc]; ring
  · have hC0 : ∑ i ∈ NC, ∑ j ∈ N.erase i, g i j = 0 := sum_eq_zero_of_card_zero (by rw [hNC_c]; simp) _
    have hm0 : v0_idx ∈ NA := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; decide⟩, h0_tp⟩
    have hA_s := hsum_const_add (NA.erase v0_idx) pA (pA + (sa - 1) * pA + sb * min pA pB) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp (mem_erase.mp hi).2).1 (mem_erase.mp hi).1
      have hpi : pv i = pA := by simp [pv, (mem_filter.mp (mem_erase.mp hi).2).2]
      rw [hpi] at hs; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, add_zero, min_self] at hs; exact hs
    rw [Finset.card_erase_of_mem hm0, hNA_c, if_neg (by decide : (2 : Fin 3) ≠ 0)] at hA_s
    have hA : ∑ i ∈ NA, ∑ j ∈ N.erase i, g i j =
        ((sa - 1) * pA + sb * pB) + (sa - 1) * ((sa - 1) * pA + sb * min pA pB) := by
      rw [← Finset.add_sum_erase NA _ hm0, hsum_j_0 (mem_filter.mp hm0).1]
      simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, add_zero]
      have he : (sa - 1) * (pA + (sa - 1) * pA + sb * min pA pB) =
          (sa - 1) * ((sa - 1) * pA + sb * min pA pB) + (sa - 1) * pA := by ring
      rw [Nat.add_right_cancel (hA_s.trans he)]
    have hB_s := hsum_const_add NB pB (pB + (sa - 1) * min pA pB + sb * pB) fun i hi => by
      have hs := hsum_j_non0 i (mem_filter.mp hi).1 (hne_B i hi)
      have hpi : pv i = pB := by simp [pv, (mem_filter.mp hi).2]
      rw [hpi] at hs; simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte, add_zero, min_self, min_comm pB pA] at hs; exact hs
    rw [hNB_c, if_neg (by decide : (2 : Fin 3) ≠ 1)] at hB_s
    have hB : ∑ i ∈ NB, ∑ j ∈ N.erase i, g i j = sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1)) * pB := by
      have hm := hmul_sub sb pB
      have he : sb * (pB + (sa - 1) * min pA pB + sb * pB) =
          sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1)) * pB + sb * pB := by
        calc sb * (pB + (sa - 1) * min pA pB + sb * pB) = sb * pB + (sa - 1) * sb * min pA pB + sb * (sb * pB) := by ring
          _ = sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1) * pB + sb * pB) := by rw [← hm]
          _ = _ := by ring
      exact Nat.add_right_cancel (hB_s.trans he)
    rw [hC0, hA, hB]; dsimp only
    calc ((sa - 1) * pA + sb * pB) + (sa - 1) * ((sa - 1) * pA + sb * min pA pB) +
          (sb * pB + (sa - 1) * sb * min pA pB + (sb * (sb - 1)) * pB) + 0
        = ((sa - 1) * pA + (sa - 1) * ((sa - 1) * pA)) + 2 * sb * pB +
          (sb * (sb - 1)) * pB + 2 * (sa - 1) * sb * min pA pB := by ring
      _ = _ := by rw [hsa_add, two_mul_choose2 (sa - 1), two_mul_choose2 sb]; ring

/-- Helper: exact evaluation of `∑ i ∈ N` for `V₀`-hit terms in `poly_tri_ds_step`. -/
private lemma sum_V0_tri_eq {sa sb sc ubA ubB ubC cI0 : ℕ} (hsa : 1 ≤ sa) (pt : Fin 3) :
    let v0 := sa + sb + sc
    let v0_idx : Fin v0 := ⟨0, by omega⟩
    let f0 := sa * sb + sb * sc + sc * sa
    let dA := sb + sc
    let dB := sa + sc
    let dC := sa + sb
    let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
    let H₀ := graphTripartite sa sb sc
    ∑ i ∈ N, ((H₀.degree i + (if i = v0_idx then 1 else 0)) * cI0 +
      (match triPart sa sb sc i with
        | 0 => if i = v0_idx then (sa - 1) * (f0 - dA) * ubA else sa * (f0 - dA) * ubA
        | 1 => sb * (f0 - dB) * ubB | 2 => sc * (f0 - dC) * ubC)) =
    (match pt with | 0 => sb * dB + sc * dC | 1 => sa * dA + 1 + sc * dC | 2 => sa * dA + 1 + sb * dB) * cI0 +
    (match pt with
      | 0 => sb * sb * (f0 - dB) * ubB + sc * sc * (f0 - dC) * ubC
      | 1 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sc * sc * (f0 - dC) * ubC
      | 2 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sb * sb * (f0 - dB) * ubB) := by
  intro v0 v0_idx f0 dA dB dC N H₀
  have h0_tp : triPart sa sb sc v0_idx = 0 := by dsimp [triPart, v0_idx]; rw [if_pos (by omega)]
  have hpart_s : ∀ (fn : Fin v0 → ℕ), ∑ i ∈ N, fn i =
      ∑ q : Fin 3, ∑ i ∈ N.filter (fun i => triPart sa sb sc i = q), fn i := fun fn => by
    have hNeq : N = Finset.univ.biUnion (fun q : Fin 3 => N.filter (fun i => triPart sa sb sc i = q)) := by
      ext i; simp
    conv_lhs => rw [hNeq]
    exact Finset.sum_biUnion fun q1 _ q2 _ hne =>
      Finset.disjoint_left.mpr fun i h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  · congr 1
    rw [hpart_s, Fin.sum_univ_three]
    have sA : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 0), (H₀.degree i + if i = v0_idx then 1 else 0) =
        if pt = 0 then 0 else sa * dA + 1 := by
      by_cases hpt0 : pt = 0
      · rw [if_pos hpt0]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 0, if_pos hpt0.symm]) _
      · rw [if_neg hpt0, Finset.sum_add_distrib]
        have hm0 : v0_idx ∈ N.filter (fun i => triPart sa sb sc i = 0) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; exact Ne.symm hpt0⟩, h0_tp⟩
        have ha1 : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 0), H₀.degree i = sa * dA := by
          rw [Finset.sum_congr rfl fun i hi => by rw [degree_tripartite' i, (mem_filter.mp hi).2],
              Finset.sum_const, smul_eq_mul, card_N_filter_tri pt 0, if_neg (Ne.symm hpt0)]
        rw [ha1]; simp [hm0]
    have sB : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 1), (H₀.degree i + if i = v0_idx then 1 else 0) =
        if pt = 1 then 0 else sb * dB := by
      by_cases hpt1 : pt = 1
      · rw [if_pos hpt1]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 1, if_pos hpt1.symm]) _
      · rw [if_neg hpt1, Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ v0_idx := fun h => by
            have h2 := (mem_filter.mp hi).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
          rw [if_neg hne, add_zero, degree_tripartite' i, (mem_filter.mp hi).2],
          Finset.sum_const, smul_eq_mul, show (N.filter (fun i => triPart sa sb sc i = 1)).card = sb from by rw [card_N_filter_tri pt 1, if_neg (Ne.symm hpt1)]]
    have sC : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 2), (H₀.degree i + if i = v0_idx then 1 else 0) =
        if pt = 2 then 0 else sc * dC := by
      by_cases hpt2 : pt = 2
      · rw [if_pos hpt2]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 2, if_pos hpt2.symm]) _
      · rw [if_neg hpt2, Finset.sum_congr rfl fun i hi => by
          have hne : i ≠ v0_idx := fun h => by
            have h2 := (mem_filter.mp hi).2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
          rw [if_neg hne, add_zero, degree_tripartite' i, (mem_filter.mp hi).2],
          Finset.sum_const, smul_eq_mul, show (N.filter (fun i => triPart sa sb sc i = 2)).card = sc from by rw [card_N_filter_tri pt 2, if_neg (Ne.symm hpt2)]]
    rw [sA, sB, sC]; rcases fin3_cases pt with rfl | rfl | rfl <;> simp
  · rw [hpart_s, Fin.sum_univ_three]
    have sA : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 0), (match triPart sa sb sc i with
        | 0 => if i = v0_idx then (sa - 1) * (f0 - dA) * ubA else sa * (f0 - dA) * ubA
        | 1 => sb * (f0 - dB) * ubB | 2 => sc * (f0 - dC) * ubC) =
        if pt = 0 then 0 else (sa - 1) * (sa + 1) * (f0 - dA) * ubA := by
      by_cases hpt0 : pt = 0
      · rw [if_pos hpt0]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 0, if_pos hpt0.symm]) _
      · rw [if_neg hpt0]
        have hm0 : v0_idx ∈ N.filter (fun i => triPart sa sb sc i = 0) :=
          mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [h0_tp]; exact Ne.symm hpt0⟩, h0_tp⟩
        rw [Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],
            ← Finset.add_sum_erase _ _ hm0, if_pos rfl,
            Finset.sum_congr rfl fun i hi => if_neg (mem_erase.mp hi).1,
            Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hm0,
            card_N_filter_tri pt 0, if_neg (Ne.symm hpt0)]; ring
    have sB : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 1), (match triPart sa sb sc i with
        | 0 => if i = v0_idx then (sa - 1) * (f0 - dA) * ubA else sa * (f0 - dA) * ubA
        | 1 => sb * (f0 - dB) * ubB | 2 => sc * (f0 - dC) * ubC) =
        if pt = 1 then 0 else sb * sb * (f0 - dB) * ubB := by
      by_cases hpt1 : pt = 1
      · rw [if_pos hpt1]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 1, if_pos hpt1.symm]) _
      · rw [if_neg hpt1, Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],
            Finset.sum_const, smul_eq_mul, show (N.filter (fun i => triPart sa sb sc i = 1)).card = sb from by rw [card_N_filter_tri pt 1, if_neg (Ne.symm hpt1)]]; ring
    have sC : ∑ i ∈ N.filter (fun i => triPart sa sb sc i = 2), (match triPart sa sb sc i with
        | 0 => if i = v0_idx then (sa - 1) * (f0 - dA) * ubA else sa * (f0 - dA) * ubA
        | 1 => sb * (f0 - dB) * ubB | 2 => sc * (f0 - dC) * ubC) =
        if pt = 2 then 0 else sc * sc * (f0 - dC) * ubC := by
      by_cases hpt2 : pt = 2
      · rw [if_pos hpt2]; exact sum_eq_zero_of_card_zero (by rw [card_N_filter_tri pt 2, if_pos hpt2.symm]) _
      · rw [if_neg hpt2, Finset.sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2],
            Finset.sum_const, smul_eq_mul, show (N.filter (fun i => triPart sa sb sc i = 2)).card = sc from by rw [card_N_filter_tri pt 2, if_neg (Ne.symm hpt2)]]; ring
    rw [sA, sB, sC]; rcases fin3_cases pt with rfl | rfl | rfl <;> simp

/-- Helper: pair-collision sum bound for a Polygon tripartite neighbor set `N`. -/
private lemma poly_tri_pair_total_le {M sa sb sc ubA ubB ubC : ℕ} [NeZero M]
    (hodd : M % 2 = 1) (hsa_pos : 1 ≤ sa) (pt : Fin 3)
    (hdel :
      let v0 := sa + sb + sc
      let v0_idx : Fin v0 := ⟨0, by omega⟩
      let hv0_eq : v0 = (v0 - 1) + 1 := by omega
      ∀ (p : Fin v0) (hp0 : p ≠ v0_idx), triPart sa sb sc p ≠ pt →
        (IdistPolyFin0 M (delV (hv0_eq ▸ graphTripartite sa sb sc) (hv0_eq ▸ p))
          (Classical.choose (Fin.exists_succAbove_eq (show hv0_eq ▸ p ≠ hv0_eq ▸ v0_idx from fun hh => hp0 (by
            have hc' : ∀ (a' b' : ℕ) (he : a' = b') (x y : Fin a'), (he ▸ x) = (he ▸ y) → x = y := by
              intro a' b' he x y h'; subst he; exact h'
            exact hc' _ _ hv0_eq _ _ hh)).symm))).card ≤
          match triPart sa sb sc p with | 0 => ubA | 1 => ubB | 2 => ubC) :
    let v0 := sa + sb + sc
    let f0 := sa * sb + sb * sc + sc * sa
    let dA := sb + sc; let dB := sa + sc; let dC := sa + sb
    let pA := (f0 - dA) * (f0 - 1) * ubA
    let pB := (f0 - dB) * (f0 - 1) * ubB
    let pC := (f0 - dC) * (f0 - 1) * ubC
    let H₀ := graphTripartite sa sb sc
    let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
    let I0 := IdistPolyFin0 M H₀ ⟨0, by omega⟩
    let pair_out := match pt with
      | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
      | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
      | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
    ∑ f ∈ I0, ∑ p ∈ N.offDiag,
      ((polyForbSet H₀ f p.1 ∩ polyForbSet H₀ f p.2) \ (Finset.univ.image f)).card ≤ 2 * pair_out := by
  classical
  intro v0 f0 dA dB dC pA pB pC H₀ N I0 pair_out
  let v0_idx : Fin v0 := ⟨0, by omega⟩
  have hv0_eq_v0 : v0 = (v0 - 1) + 1 := by omega
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_tripartite' sa sb sc
  have hsingle : ∀ (p q : Fin v0), p ∈ N → p ≠ v0_idx → p ≠ q →
      ∑ f ∈ I0, ((polyForbSet H₀ f p ∩ polyForbSet H₀ f q) \ (Finset.univ.image f)).card ≤
        match triPart sa sb sc p with | 0 => pA | 1 => pB | 2 => pC := by
    intro p q hp hp0 hpq
    have hcp : ∀ (n m : ℕ) (hn : n = m + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
        (v0x px qx : Fin n) (hpx0 : px ≠ v0x) (hpxq : px ≠ qx),
        ∑ f ∈ IdistPolyFin0 M G v0x,
          ((polyForbSet G f px ∩ polyForbSet G f qx) \ (Finset.univ.image f)).card ≤
        (G.edgeFinset.card - G.degree px) * (G.edgeFinset.card - 1) *
          (IdistPolyFin0 M (delV (hn ▸ G) (hn ▸ px))
            (Classical.choose (Fin.exists_succAbove_eq (show hn ▸ px ≠ hn ▸ v0x from fun hh => hpx0 (by
              have hc' : ∀ (a' b' : ℕ) (he : a' = b') (x y : Fin a'), (he ▸ x) = (he ▸ y) → x = y := by
                intro a' b' he x y h'; subst he; exact h'
              exact hc' _ _ hn _ _ hh)).symm))).card := by
      intro n m hn G _ v0x px qx hpx0 hpxq; subst hn
      exact poly_restricted_pair_out_le hodd G v0x px qx hpx0 hpxq
    have h1 := (hcp v0 (v0 - 1) hv0_eq_v0 H₀ v0_idx p q hp0 hpq).trans
      (Nat.mul_le_mul_left _ (hdel p hp0 (mem_filter.mp hp).2))
    rw [hE0, degree_tripartite' p] at h1
    rcases fin3_cases (triPart sa sb sc p) with hh | hh | hh <;> (rw [hh] at h1 ⊢; exact h1)
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun p hp => ?_).trans
    (le_of_eq (sum_offDiag_tri_eq (pA := pA) (pB := pB) (pC := pC) hsa_pos pt))
  rcases mem_offDiag.mp hp with ⟨hi, hj, hij⟩
  dsimp only
  by_cases hi0 : p.1 = v0_idx
  · rw [if_pos hi0]; simpa only [Finset.inter_comm] using hsingle p.2 p.1 hj (hi0 ▸ hij.symm) hij.symm
  · rw [if_neg hi0]; by_cases hj0 : p.2 = v0_idx
    · rw [if_pos hj0]; exact hsingle p.1 p.2 hi hi0 hij
    · rw [if_neg hj0]; exact le_min (hsingle p.1 p.2 hi hi0 hij)
        (by simpa only [Finset.inter_comm] using hsingle p.2 p.1 hj hj0 hij.symm)

/-- Helper: `V₀`-hit sum bound for a Polygon tripartite neighbor set `N`. -/
private lemma poly_tri_v0_total_le {M sa sb sc ubA ubB ubC : ℕ} [NeZero M]
    (hodd : M % 2 = 1) (hsa_pos : 1 ≤ sa) (pt : Fin 3)
    (hdel :
      let v0 := sa + sb + sc
      let v0_idx : Fin v0 := ⟨0, by omega⟩
      let hv0_eq : v0 = (v0 - 1) + 1 := by omega
      ∀ (p : Fin v0) (hp0 : p ≠ v0_idx), triPart sa sb sc p ≠ pt →
        (IdistPolyFin0 M (delV (hv0_eq ▸ graphTripartite sa sb sc) (hv0_eq ▸ p))
          (Classical.choose (Fin.exists_succAbove_eq (show hv0_eq ▸ p ≠ hv0_eq ▸ v0_idx from fun hh => hp0 (by
            have hc' : ∀ (a' b' : ℕ) (he : a' = b') (x y : Fin a'), (he ▸ x) = (he ▸ y) → x = y := by
              intro a' b' he x y h'; subst he; exact h'
            exact hc' _ _ hv0_eq _ _ hh)).symm))).card ≤
          match triPart sa sb sc p with | 0 => ubA | 1 => ubB | 2 => ubC) :
    let v0 := sa + sb + sc
    let f0 := sa * sb + sb * sc + sc * sa
    let dA := sb + sc; let dB := sa + sc; let dC := sa + sb
    let H₀ := graphTripartite sa sb sc
    let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
    let I0 := IdistPolyFin0 M H₀ ⟨0, by omega⟩
    let v0_h0_c := match pt with
      | 0 => sb * dB + sc * dC | 1 => sa * dA + 1 + sc * dC | 2 => sa * dA + 1 + sb * dB
    let v0_sub := match pt with
      | 0 => sb * sb * (f0 - dB) * ubB + sc * sc * (f0 - dC) * ubC
      | 1 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sc * sc * (f0 - dC) * ubC
      | 2 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sb * sb * (f0 - dB) * ubB
    ∑ f ∈ I0, ∑ i ∈ N, (polyForbSet H₀ f i ∩ Finset.univ.image f).card ≤
      v0_h0_c * I0.card + v0_sub := by
  classical
  intro v0 f0 dA dB dC H₀ N I0 v0_h0_c v0_sub
  let v0_idx : Fin v0 := ⟨0, by omega⟩
  have hv0_eq_v0 : v0 = (v0 - 1) + 1 := by omega
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_tripartite' sa sb sc
  have h0_tp : triPart sa sb sc v0_idx = 0 := by dsimp [triPart, v0_idx]; rw [if_pos (by omega)]
  have hV0_single : ∀ i ∈ N,
      ∑ f ∈ I0, (polyForbSet H₀ f i ∩ Finset.univ.image f).card ≤
        (H₀.degree i + (if i = v0_idx then 1 else 0)) * I0.card +
        (match triPart sa sb sc i with
          | 0 => if i = v0_idx then (sa - 1) * (f0 - dA) * ubA else sa * (f0 - dA) * ubA
          | 1 => sb * (f0 - dB) * ubB | 2 => sc * (f0 - dC) * ubC) := by
    intro i hi
    have hsplit : ∑ f ∈ I0, (polyForbSet H₀ f i ∩ Finset.univ.image f).card ≤
        ∑ w : Fin v0, (I0.filter (fun f => f w ∈ polyForbSet H₀ f i)).card := by
      calc _ ≤ ∑ f ∈ I0, (Finset.univ.filter (fun w : Fin v0 => f w ∈ polyForbSet H₀ f i)).card :=
              Finset.sum_le_sum fun f _ => by
                have hsub : polyForbSet H₀ f i ∩ Finset.univ.image f ⊆
                    (Finset.univ.filter (fun w : Fin v0 => f w ∈ polyForbSet H₀ f i)).image f := fun x hx => by
                  rcases mem_inter.mp hx with ⟨hxf, hxi⟩; rcases mem_image.mp hxi with ⟨w, _, rfl⟩
                  exact mem_image.mpr ⟨w, mem_filter.mpr ⟨mem_univ _, hxf⟩, rfl⟩
                exact (Finset.card_le_card hsub).trans Finset.card_image_le
        _ = ∑ f ∈ I0, ∑ w : Fin v0, if f w ∈ polyForbSet H₀ f i then 1 else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
        _ = ∑ w : Fin v0, ∑ f ∈ I0, if f w ∈ polyForbSet H₀ f i then 1 else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun _ _ => (Finset.card_filter _ _).symm
    refine hsplit.trans ?_
    have hterm : ∀ w : Fin v0,
        (I0.filter (fun f => f w ∈ polyForbSet H₀ f i)).card ≤
          if H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx) then I0.card
          else (f0 - H₀.degree i) * (match triPart sa sb sc i with | 0 => ubA | 1 => ubB | 2 => ubC) := by
      intro w; split_ifs with h
      · exact Finset.card_le_card (Finset.filter_subset _ _)
      · push Not at h; rcases h with ⟨hnadj, hnot0⟩
        have hcp : ∀ (n m : ℕ) (hn : n = m + 1) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
            (v0x ix wx px : Fin n) (hna : ¬ G.Adj ix wx) (hpm : px = ix ∨ px = wx) (hp0 : px ≠ v0x),
            ((IdistPolyFin0 M G v0x).filter (fun f => f wx ∈ polyForbSet G f ix)).card ≤
            (G.edgeFinset.card - G.degree px) *
              (IdistPolyFin0 M (delV (hn ▸ G) (hn ▸ px))
                (Classical.choose (Fin.exists_succAbove_eq (show hn ▸ px ≠ hn ▸ v0x from fun hh => hp0 (by
                  have hc' : ∀ (a' b' : ℕ) (he : a' = b') (x y : Fin a'), (he ▸ x) = (he ▸ y) → x = y := by
                    intro a' b' he x y h'; subst he; exact h'
                  exact hc' _ _ hn _ _ hh)).symm))).card := by
          intro n m hn G _ v0x ix wx px hna hpm hp0; subst hn
          exact poly_restricted_v0_pair_le hodd G v0x ix wx hna px hpm hp0
        by_cases hi0 : i = v0_idx
        · have hw0 : w ≠ v0_idx := hnot0 hi0
          have hpw : triPart sa sb sc w = triPart sa sb sc i := by
            change ¬ triPart sa sb sc i ≠ triPart sa sb sc w at hnadj; push Not at hnadj; exact hnadj.symm
          have h1 := (hcp v0 (v0 - 1) hv0_eq_v0 H₀ v0_idx i w w hnadj (Or.inr rfl) hw0).trans
            (Nat.mul_le_mul_left _ (hdel w hw0 (hpw.symm ▸ (mem_filter.mp hi).2)))
          rwa [hE0, degree_tripartite' w, hpw, ← degree_tripartite' i] at h1
        · have h1 := (hcp v0 (v0 - 1) hv0_eq_v0 H₀ v0_idx i w i hnadj (Or.inl rfl) hi0).trans
            (Nat.mul_le_mul_left _ (hdel i hi0 (mem_filter.mp hi).2))
          rwa [hE0] at h1
    refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul]
    have hsame_card : (Finset.univ.filter (fun w : Fin v0 => triPart sa sb sc w = triPart sa sb sc i)).card =
        match triPart sa sb sc i with | 0 => sa | 1 => sb | 2 => sc := card_triPart_eq' _
    have hS_adj : (Finset.univ.filter (fun w : Fin v0 => H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx))).card =
        H₀.degree i + (if i = v0_idx then 1 else 0) := by
      by_cases hi0 : i = v0_idx
      · rw [if_pos hi0]
        have heq : Finset.univ.filter (fun w : Fin v0 => H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx)) =
            insert v0_idx (H₀.neighborFinset i) := by
          ext w; simp [hi0, SimpleGraph.mem_neighborFinset, or_comm]
        rw [heq, Finset.card_insert_of_notMem (by simp [hi0, SimpleGraph.mem_neighborFinset]),
            SimpleGraph.card_neighborFinset_eq_degree]
      · rw [if_neg hi0, add_zero]
        have heq : Finset.univ.filter (fun w : Fin v0 => H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx)) =
            H₀.neighborFinset i := by ext w; simp [hi0, SimpleGraph.mem_neighborFinset]
        rw [heq, SimpleGraph.card_neighborFinset_eq_degree]
    have hS_non : (Finset.univ.filter (fun w : Fin v0 => ¬ (H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx)))).card =
        (match triPart sa sb sc i with | 0 => sa | 1 => sb | 2 => sc) - (if i = v0_idx then 1 else 0) := by
      by_cases hi0 : i = v0_idx
      · rw [if_pos hi0]
        have heq : Finset.univ.filter (fun w : Fin v0 => ¬ (H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx))) =
            (Finset.univ.filter (fun w : Fin v0 => triPart sa sb sc w = triPart sa sb sc i)).erase v0_idx := by
          ext w; simp only [mem_filter, mem_univ, true_and, mem_erase, hi0, not_or]
          constructor
          · rintro ⟨hna, hwne⟩; refine ⟨hwne, ?_⟩
            change ¬ triPart sa sb sc v0_idx ≠ triPart sa sb sc w at hna; push Not at hna; exact hna.symm
          · rintro ⟨hwne, hpw⟩; refine ⟨?_, hwne⟩
            change ¬ triPart sa sb sc v0_idx ≠ triPart sa sb sc w; push Not; exact hpw.symm
        rw [heq, Finset.card_erase_of_mem (by simp [hi0]), hsame_card]
      · rw [if_neg hi0, Nat.sub_zero]
        have heq : Finset.univ.filter (fun w : Fin v0 => ¬ (H₀.Adj i w ∨ (i = v0_idx ∧ w = v0_idx))) =
            Finset.univ.filter (fun w : Fin v0 => triPart sa sb sc w = triPart sa sb sc i) := by
          ext w; simp only [mem_filter, mem_univ, true_and, hi0, false_and, or_false]
          change (¬ triPart sa sb sc i ≠ triPart sa sb sc w) ↔ _; simp [eq_comm]
        rw [heq, hsame_card]
    rw [hS_adj, hS_non, degree_tripartite' i]
    rcases fin3_cases (triPart sa sb sc i) with hp0 | hp1 | hp2
    · rw [hp0]; by_cases hi0 : i = v0_idx <;> simp [hi0, dA, mul_assoc]
    · rw [hp1]
      have hi0 : i ≠ v0_idx := fun h => by
        have h2 := hp1; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
      simp [hi0, dB, mul_assoc]
    · rw [hp2]
      have hi0 : i ≠ v0_idx := fun h => by
        have h2 := hp2; rw [h, h0_tp] at h2; exact absurd h2 (by decide)
      simp [hi0, dC, mul_assoc]
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum hV0_single).trans
    (le_of_eq (sum_V0_tri_eq (ubA := ubA) (ubB := ubB) (ubC := ubC) (cI0 := I0.card) hsa_pos pt))

/-- Helper: injective embedding of `IdistPolyFin0 M K_{a,b,c}` into restricted-domain extensions of `K_{sa,sb,sc}`. -/
private lemma poly_tri_card_le_sum_avoid {M a b c sa sb sc : ℕ} [NeZero M]
    (ha : 1 ≤ a) (pt : Fin 3)
    (hpart_ok : match pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c)
    (hsa_eq : sa = if pt = 0 then a - 1 else a)
    (hsb_eq : sb = if pt = 1 then b - 1 else b)
    (hsc_eq : sc = if pt = 2 then c - 1 else c)
    (hsa_pos : 1 ≤ sa) :
    (IdistPolyFin0 M (graphTripartite a b c) ⟨0, by omega⟩).card ≤
      ∑ f₀ ∈ IdistPolyFin0 M (graphTripartite sa sb sc) ⟨0, by omega⟩,
        ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt),
            x ∉ polyForbSet (graphTripartite sa sb sc) f₀ i)).card := by
  classical
  subst hsa_eq; subst hsb_eq; subst hsc_eq
  set v0 := (if pt = 0 then a - 1 else a) + (if pt = 1 then b - 1 else b) + (if pt = 2 then c - 1 else c)
  set H₀ := graphTripartite (if pt = 0 then a - 1 else a) (if pt = 1 then b - 1 else b) (if pt = 2 then c - 1 else c)
  set N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart _ _ _ i ≠ pt)
  set I0 := IdistPolyFin0 M H₀ ⟨0, by omega⟩
  have hlen : a + b + c = v0 + 1 := by rcases fin3_cases pt with rfl | rfl | rfl <;> dsimp [v0] at hpart_ok ⊢ <;> omega
  let w : Fin (a + b + c) := match pt with
    | 0 => ⟨a - 1, by omega⟩ | 1 => ⟨a + (b - 1), by omega⟩ | 2 => ⟨a + b + (c - 1), by omega⟩
  have hwp : triPart a b c w = pt := by
    rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp [triPart, w] at hpart_ok ⊢; split_ifs <;> omega)
  let H := graphTripartite a b c
  have hpart_succ : ∀ i : Fin v0, triPart a b c (hlen.symm ▸ (hlen ▸ w).succAbove i) = triPart (if pt = 0 then a - 1 else a) (if pt = 1 then b - 1 else b) (if pt = 2 then c - 1 else c) i := by
    intro i; unfold triPart; rw [val_cast_succAbove hlen w i]
    rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp [w] at hpart_ok ⊢; split_ifs <;> omega)
  have hv0_eq : hlen.symm ▸ (hlen ▸ w).succAbove ⟨0, by omega⟩ = (⟨0, by omega⟩ : Fin (a + b + c)) := by
    apply Fin.ext; rw [val_cast_succAbove hlen w ⟨0, by omega⟩]
    have hwpos : 0 < w.val := by rcases fin3_cases pt with rfl | rfl | rfl <;> dsimp [w] at hpart_ok ⊢ <;> omega
    simp [hwpos]
  let Ext := I0.biUnion (fun f₀ =>
    ((Finset.univ \ Finset.univ.image f₀).filter
      (fun x => ∀ i ∈ N, x ∉ polyForbSet H₀ f₀ i)).image (fun x => (f₀, x)))
  have hExt : Ext.card = ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
      (fun x => ∀ i ∈ N, x ∉ polyForbSet H₀ f₀ i)).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun f₀ _ => ?_
      exact Finset.card_image_of_injective _ (f := fun x : ZMod M => (f₀, x)) (fun _ _ h => (Prod.mk.inj h).2)
    · intro f₁ _ f₂ _ hne; exact Finset.disjoint_left.mpr fun ⟨_, _⟩ ha1 hb1 => by
        rcases mem_image.mp ha1 with ⟨_, _, ea⟩; rcases mem_image.mp hb1 with ⟨_, _, eb⟩
        exact hne ((Prod.mk.inj ea).1.trans (Prod.mk.inj eb).1.symm)
  rw [← hExt]
  let toPair (f : Fin (a + b + c) → ZMod M) : (Fin v0 → ZMod M) × ZMod M :=
    (fun i => f (hlen.symm ▸ (hlen ▸ w).succAbove i), f w)
  refine Finset.card_le_card_of_injOn toPair ?_ ?_
  · intro f hf
    rcases (mem_filter.mp hf).2 with ⟨hf0, hfd⟩
    have hinj_s : Function.Injective (fun i : Fin v0 => hlen.symm ▸ (hlen ▸ w).succAbove i) := by
      intro i j hij
      have hc' : ∀ (n m : ℕ) (hn : n = m) (x y : Fin n), (hn ▸ x) = (hn ▸ y) → x = y := by
        intro n m hn x y h; subst hn; exact h
      exact Fin.succAbove_right_injective (hc' _ _ hlen.symm _ _ hij)
    have hf0_in : (fun i => f (hlen.symm ▸ (hlen ▸ w).succAbove i)) ∈ I0 :=
      mem_filter.mpr ⟨mem_univ _, by change f (hlen.symm ▸ (hlen ▸ w).succAbove ⟨0, by omega⟩) = 0; rw [hv0_eq, hf0], hfd.1.comp hinj_s,
        fun u₁ v₁ u₂ v₂ h1 h2 heq => by
          have h1' : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove u₁) (hlen.symm ▸ (hlen ▸ w).succAbove v₁) := by
            change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ u₁, hpart_succ v₁]
          have h2' : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove u₂) (hlen.symm ▸ (hlen ▸ w).succAbove v₂) := by
            change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ u₂, hpart_succ v₂]
          rcases Sym2.eq_iff.mp (hfd.2 _ _ _ _ h1' h2' heq) with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [hinj_s e1, hinj_s e2]
          · rw [hinj_s e1, hinj_s e2, Sym2.eq_swap]⟩
    refine Finset.mem_coe.mpr (mem_biUnion.mpr ⟨_, hf0_in, mem_image.mpr ⟨f w,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩, fun i hi hforb => ?_⟩, rfl⟩⟩)
    · rcases mem_image.mp hmem with ⟨i, _, hi⟩
      have hc' : ∀ (n m : ℕ) (hn : n = m + 1) (x : Fin (m + 1)) (y : Fin n),
          (hn.symm ▸ x) = y → x = hn ▸ y := by intro n m hn x y h; subst hn; exact h
      exact Fin.succAbove_ne (hlen ▸ w) i (hc' _ _ hlen _ _ (hfd.1 hi))
    · have hadj_wi : H.Adj w (hlen.symm ▸ (hlen ▸ w).succAbove i) := by
        change triPart a b c w ≠ triPart a b c _; rw [hwp, hpart_succ i]; exact (mem_filter.mp hi).2.symm
      rcases mem_image.mp hforb with ⟨s, hs, hsub⟩
      rcases mem_image.mp hs with ⟨e, he, rfl⟩
      rcases sym2_exists_mk e with ⟨u, v, rfl⟩
      have hadj_uv : H.Adj (hlen.symm ▸ (hlen ▸ w).succAbove u) (hlen.symm ▸ (hlen ▸ w).succAbove v) := by
        have hh := SimpleGraph.mem_edgeFinset.mp he
        change triPart a b c _ ≠ triPart a b c _; rwa [hpart_succ u, hpart_succ v]
      simp only [edgeSum_mk] at hsub
      have hs_eq := hfd.2 _ _ _ _ hadj_uv hadj_wi (by linear_combination hsub)
      have hne_s : ∀ j : Fin v0, hlen.symm ▸ (hlen ▸ w).succAbove j ≠ w := fun j hj => by
        have hc' : ∀ (n m : ℕ) (hn : n = m + 1) (x : Fin (m + 1)) (y : Fin n),
            (hn.symm ▸ x) = y → x = hn ▸ y := by intro n m hn x y h; subst hn; exact h
        exact Fin.succAbove_ne (hlen ▸ w) j (hc' _ _ hlen _ _ hj)
      rcases Sym2.eq_iff.mp hs_eq with ⟨e1, _⟩ | ⟨_, e2⟩
      · exact hne_s u e1
      · exact hne_s v e2
  · intro f₁ _ f₂ _ heq; rcases Prod.mk.inj heq with ⟨hg, hw⟩
    funext u; by_cases hu : u = w
    · subst hu; exact hw
    · have hu' : hlen ▸ u ≠ hlen ▸ w := fun h => hu (by
        have hc' : ∀ (n m : ℕ) (hn : n = m) (x y : Fin n), (hn ▸ x) = (hn ▸ y) → x = y := by
          intro n m hn x y hh; subst hn; exact hh
        exact hc' _ _ hlen _ _ h)
      rcases Fin.exists_succAbove_eq hu' with ⟨i, hi⟩
      have hc' : ∀ (n m : ℕ) (hn : n = m + 1) (x : Fin (m + 1)) (y : Fin n),
          x = hn ▸ y → hn.symm ▸ x = y := by intro n m hn x y hh; subst hn; exact hh
      have hgi : f₁ (hlen.symm ▸ (hlen ▸ w).succAbove i) = f₂ (hlen.symm ▸ (hlen ▸ w).succAbove i) := congrFun hg i
      rwa [hc' _ _ hlen _ _ hi] at hgi

/-- Helper: cardinality of tripartite neighbor set `N`. -/
private lemma poly_tri_card_N {sa sb sc : ℕ} (pt : Fin 3) :
    (Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)).card =
      match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb := by
  let N := Finset.univ.filter (fun i : Fin (sa + sb + sc) => triPart sa sb sc i ≠ pt)
  have hpart_all : ∀ (q : Fin 3), (N.filter (fun i => triPart sa sb sc i = q)).card =
      if q = pt then 0 else match q with | 0 => sa | 1 => sb | 2 => sc := card_N_filter_tri pt
  have hNeq : N = (N.filter (fun i => triPart sa sb sc i = 0)) ∪
      (N.filter (fun i => triPart sa sb sc i = 1)) ∪
      (N.filter (fun i => triPart sa sb sc i = 2)) := by
    ext i; simp only [mem_union, mem_filter]
    constructor
    · intro hi; rcases fin3_cases (triPart sa sb sc i) with h | h | h
      · exact Or.inl (Or.inl ⟨hi, h⟩)
      · exact Or.inl (Or.inr ⟨hi, h⟩)
      · exact Or.inr ⟨hi, h⟩
    · rintro ((⟨hi, _⟩ | ⟨hi, _⟩) | ⟨hi, _⟩) <;> exact hi
  have dAB : Disjoint (N.filter (fun i => triPart sa sb sc i = 0)) (N.filter (fun i => triPart sa sb sc i = 1)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => absurd ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2) (by decide)
  have dABC : Disjoint ((N.filter (fun i => triPart sa sb sc i = 0)) ∪ (N.filter (fun i => triPart sa sb sc i = 1)))
      (N.filter (fun i => triPart sa sb sc i = 2)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by
      rcases mem_union.mp h1 with h1' | h1' <;>
        exact absurd ((mem_filter.mp h1').2.symm.trans (mem_filter.mp h2).2) (by decide)
  change N.card = _
  rw [hNeq, Finset.card_union_of_disjoint dABC, Finset.card_union_of_disjoint dAB,
      hpart_all 0, hpart_all 1, hpart_all 2]
  rcases fin3_cases pt with rfl | rfl | rfl <;> simp

/-- Pure-`ℕ` algebraic finisher for restricted-domain Dawson–Sankoff step inequalities. -/
lemma ds_nat_step {den r u k f0 v0_h0_c v0_sub pair_out cI0 ub0 ub X S_in P : ℕ}
    (hlin_ok : 2 * r * k * f0 ≤ den * u + 2 * r * v0_h0_c)
    (hcI0 : cI0 ≤ ub0)
    (hds : den * X + 2 * r * (k * f0 * cI0) ≤ den * u * cI0 + 2 * r * S_in + P)
    (hV0 : S_in ≤ v0_h0_c * cI0 + v0_sub)
    (hP : P ≤ 2 * pair_out)
    (hok : (den * u + 2 * r * v0_h0_c - 2 * r * k * f0) * ub0 + 2 * r * v0_sub + 2 * pair_out ≤ den * ub) :
    den * X ≤ den * ub := by
  have hmulV : 2 * r * S_in ≤ 2 * r * v0_h0_c * cI0 + 2 * r * v0_sub := by
    have := Nat.mul_le_mul_left (2 * r) hV0
    rw [mul_add, ← mul_assoc] at this
    exact this
  have h1 : 2 * r * (k * f0 * cI0) = 2 * r * k * f0 * cI0 := by ring
  have h2 : den * u * cI0 + 2 * r * v0_h0_c * cI0 = (den * u + 2 * r * v0_h0_c) * cI0 := by ring
  have h3 : den * X + 2 * r * k * f0 * cI0 ≤
      (den * u + 2 * r * v0_h0_c) * cI0 + 2 * r * v0_sub + 2 * pair_out := by
    rw [h1] at hds
    linarith
  have hsub : (den * u + 2 * r * v0_h0_c - 2 * r * k * f0) * cI0 +
      2 * r * k * f0 * cI0 = (den * u + 2 * r * v0_h0_c) * cI0 := by
    rw [← add_mul, Nat.sub_add_cancel hlin_ok]
  have h4 : den * X ≤ (den * u + 2 * r * v0_h0_c - 2 * r * k * f0) * cI0 + 2 * r * v0_sub + 2 * pair_out := by
    omega
  have h5 : (den * u + 2 * r * v0_h0_c - 2 * r * k * f0) * cI0 + 2 * r * v0_sub + 2 * pair_out ≤
      (den * u + 2 * r * v0_h0_c - 2 * r * k * f0) * ub0 + 2 * r * v0_sub + 2 * pair_out :=
    Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hcI0) _) _
  exact h4.trans (h5.trans hok)

/-- Single recursive step of the Polygon tripartite Restricted-Domain DS bound (modular, zero `maxHeartbeats`). -/
lemma poly_tri_ds_step {M a b c sa sb sc ub ub0 ubA ubB ubC : ℕ} [NeZero M] (_hM : 1 ≤ M) (hodd : M % 2 = 1)
    (ha : 1 ≤ a) (pt : Fin 3) (r : ℕ)
    (hpart_ok : match pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c)
    (hsa_eq : sa = if pt = 0 then a - 1 else a)
    (hsb_eq : sb = if pt = 1 then b - 1 else b)
    (hsc_eq : sc = if pt = 2 then c - 1 else c)
    (hsa_pos : 1 ≤ sa)
    (hsub0 : (IdistPolyFin0 M (graphTripartite sa sb sc) ⟨0, by omega⟩).card ≤ ub0)
    (hsubA : r ≠ 0 → pt ≠ 0 → ∀ (h2 : 2 ≤ sa), (IdistPolyFin0 M (graphTripartite (sa - 1) sb sc) ⟨0, by omega⟩).card ≤ ubA)
    (hsubB : r ≠ 0 → pt ≠ 1 → 1 ≤ sb → (IdistPolyFin0 M (graphTripartite sa (sb - 1) sc) ⟨0, by omega⟩).card ≤ ubB)
    (hsubC : r ≠ 0 → pt ≠ 2 → 1 ≤ sc → (IdistPolyFin0 M (graphTripartite sa sb (sc - 1)) ⟨0, by omega⟩).card ≤ ubC)
    (hcheck :
      let v0 := sa + sb + sc
      let f0 := sa * sb + sb * sc + sc * sa
      let dA := sb + sc
      let dB := sa + sc
      let dC := sa + sb
      let k := match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb
      let v0_h0_c := match pt with
        | 0 => sb * dB + sc * dC
        | 1 => sa * dA + 1 + sc * dC
        | 2 => sa * dA + 1 + sb * dB
      let v0_sub := match pt with
        | 0 => sb * sb * (f0 - dB) * ubB + sc * sc * (f0 - dC) * ubC
        | 1 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sc * sc * (f0 - dC) * ubC
        | 2 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sb * sb * (f0 - dB) * ubB
      let pA := (f0 - dA) * (f0 - 1) * ubA
      let pB := (f0 - dB) * (f0 - 1) * ubB
      let pC := (f0 - dC) * (f0 - 1) * ubC
      let pair_out := match pt with
        | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
        | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
        | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
      if r = 0 then (if k = 0 then M - v0 else M - f0) * ub0 ≤ ub
      else
        let den := r * (r + 1)
        let lhs := den * (M - v0) + 2 * r * v0_h0_c
        let rhs := 2 * r * k * f0
        rhs ≤ lhs ∧ (lhs - rhs) * ub0 + 2 * r * v0_sub + 2 * pair_out ≤ den * ub) :
    (IdistPolyFin0 M (graphTripartite a b c) ⟨0, by omega⟩).card ≤ ub := by
  classical
  let v0 := sa + sb + sc
  let f0 := sa * sb + sb * sc + sc * sa
  let dA := sb + sc
  let dB := sa + sc
  let dC := sa + sb
  let H₀ := graphTripartite sa sb sc
  have hE0 : H₀.edgeFinset.card = f0 := card_edges_tripartite' sa sb sc
  let N : Finset (Fin v0) := Finset.univ.filter (fun i => triPart sa sb sc i ≠ pt)
  let I0 := IdistPolyFin0 M H₀ ⟨0, by omega⟩
  have hmap_card := poly_tri_card_le_sum_avoid (M := M) ha pt hpart_ok hsa_eq hsb_eq hsc_eq hsa_pos
  have hcard_N := poly_tri_card_N (sa := sa) (sb := sb) (sc := sc) pt
  by_cases hr0 : r = 0
  · subst hr0; dsimp only at hcheck; rw [if_pos rfl] at hcheck
    refine hmap_card.trans (le_trans ?_ hcheck)
    by_cases hkn : (match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb) = 0
    · rw [if_pos hkn]
      calc ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter _).card
          ≤ ∑ f₀ ∈ I0, (Finset.univ \ Finset.univ.image f₀).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_le_card (Finset.filter_subset _ _)
        _ = ∑ _f₀ ∈ I0, (M - v0) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  Finset.card_image_of_injective _ (mem_filter.mp hf₀).2.2.1, Finset.card_univ, Fintype.card_fin]
        _ = (M - v0) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hsub0
    · rw [if_neg hkn]
      rcases Finset.card_pos.mp (by rw [hcard_N]; omega : 0 < N.card) with ⟨i0, hi0⟩
      calc ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
              (fun x => ∀ i ∈ N, x ∉ polyForbSet H₀ f₀ i)).card
          ≤ ∑ f₀ ∈ I0, (Finset.univ \ polyForbSet H₀ f₀ i0).card :=
              Finset.sum_le_sum fun f₀ _ => Finset.card_le_card fun x hx =>
                mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hx).2 i0 hi0⟩
        _ = ∑ _f₀ ∈ I0, (M - f0) := Finset.sum_congr rfl fun f₀ hf₀ => by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
                  card_polyForbSet_eq H₀ (mem_filter.mp hf₀).2.2 i0, hE0]
        _ = (M - f0) * I0.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := Nat.mul_le_mul_left _ hsub0
  · dsimp only at hcheck; rw [if_neg hr0] at hcheck
    rcases hcheck with ⟨hlin_ok, hds_ok⟩
    have hv0_eq_v0 : v0 = (v0 - 1) + 1 := by omega
    have hdel := card_IdistPolyFin0_delV_tri_le (M := M) hsa_pos pt (hsubA hr0) (hsubB hr0) (hsubC hr0) hv0_eq_v0
    have hpair_total := poly_tri_pair_total_le (ubA := ubA) (ubB := ubB) (ubC := ubC) hodd hsa_pos pt hdel
    have hV0_total := poly_tri_v0_total_le (ubA := ubA) (ubB := ubB) (ubC := ubC) hodd hsa_pos pt hdel
    have hden_pos : 0 < r * (r + 1) := Nat.mul_pos (Nat.pos_of_ne_zero hr0) (Nat.succ_pos r)
    have hds_comb := sum_card_avoid_restricted_ds I0 (fun f => Finset.univ.image f) N (polyForbSet H₀)
      r (M - v0) N.card f0
      (fun f hf => by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card,
            Finset.card_image_of_injective _ (mem_filter.mp hf).2.2.1, Finset.card_univ, Fintype.card_fin])
      rfl
      (fun f hf i _ => by rw [card_polyForbSet_eq H₀ (mem_filter.mp hf).2.2 i, hE0])
    rw [hcard_N] at hds_comb
    have hsum_le : r * (r + 1) * (∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ N, x ∉ polyForbSet H₀ f₀ i)).card) ≤ r * (r + 1) * ub := by
      dsimp only at hV0_total hpair_total
      set X := ∑ f₀ ∈ I0, ((Finset.univ \ Finset.univ.image f₀).filter
          (fun x => ∀ i ∈ N, x ∉ polyForbSet H₀ f₀ i)).card
      set S_in := ∑ f ∈ I0, ∑ i ∈ N, (polyForbSet H₀ f i ∩ Finset.univ.image f).card
      set P := ∑ f ∈ I0, ∑ p ∈ N.offDiag, ((polyForbSet H₀ f p.1 ∩ polyForbSet H₀ f p.2) \ Finset.univ.image f).card
      have hds_comb' : r * (r + 1) * X + 2 * r * (N.card * f0 * I0.card) ≤
          r * (r + 1) * (M - v0) * I0.card + 2 * r * S_in + P := by
        have h := hds_comb
        rw [← hcard_N] at h
        refine le_trans (le_of_eq ?_) h
        congr 2
        refine Finset.sum_congr rfl fun _ _ => congrArg Finset.card ?_
        ext x; simp only [mem_filter]
      rw [hcard_N] at hds_comb'
      exact ds_nat_step
        (X := X) (S_in := S_in) (P := P)
        hlin_ok hsub0 hds_comb' hV0_total hpair_total hds_ok
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_left _ hmap_card).trans hsum_le) hden_pos

/-- Lookup an upper bound in a certificate row list `(na, nb, nc, ub, pt, r)`. -/
def lookupTriRow (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)) (a b c : ℕ) : Option ℕ :=
  (rows.find? (fun t => t.1 == a && t.2.1 == b && t.2.2.1 == c)).map (fun t => t.2.2.2.1)

/-- Pure-`ℕ` boolean verifier for a single Polygon tripartite DS certificate row. -/
def checkPolyTriRow (M : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ))
    (t : ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) : Bool :=
  let (a, b, c, ub, pt, r) := t
  if a == 1 && b == 0 && c == 0 then decide (1 ≤ ub)
  else
    let partOk := match pt with | 0 => decide (2 ≤ a) | 1 => decide (1 ≤ b) | 2 => decide (1 ≤ c)
    let sa := if pt = 0 then a - 1 else a
    let sb := if pt = 1 then b - 1 else b
    let sc := if pt = 2 then c - 1 else c
    let v0 := sa + sb + sc
    let f0 := sa * sb + sb * sc + sc * sa
    let dA := sb + sc
    let dB := sa + sc
    let dC := sa + sb
    let k := match pt with | 0 => sb + sc | 1 => sa + sc | 2 => sa + sb
    match lookupTriRow rows sa sb sc with
    | none => false
    | some ub0 =>
      if !partOk || !decide (1 ≤ a) then false
      else if r = 0 then
        decide ((if k = 0 then M - v0 else M - f0) * ub0 ≤ ub)
      else
        let ubA? := if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0
        let ubB? := if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0
        let ubC? := if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0
        match ubA?, ubB?, ubC? with
        | some ubA, some ubB, some ubC =>
          let v0_h0_c := match pt with
            | 0 => sb * dB + sc * dC
            | 1 => sa * dA + 1 + sc * dC
            | 2 => sa * dA + 1 + sb * dB
          let v0_sub := match pt with
            | 0 => sb * sb * (f0 - dB) * ubB + sc * sc * (f0 - dC) * ubC
            | 1 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sc * sc * (f0 - dC) * ubC
            | 2 => (sa - 1) * (sa + 1) * (f0 - dA) * ubA + sb * sb * (f0 - dB) * ubB
          let pA := (f0 - dA) * (f0 - 1) * ubA
          let pB := (f0 - dB) * (f0 - 1) * ubB
          let pC := (f0 - dC) * (f0 - 1) * ubC
          let pair_out := match pt with
            | 0 => sb.choose 2 * pB + sc.choose 2 * pC + sb * sc * min pB pC
            | 1 => (sa - 1) * pA + sc * pC + (sa - 1).choose 2 * pA + sc.choose 2 * pC + (sa - 1) * sc * min pA pC
            | 2 => (sa - 1) * pA + sb * pB + (sa - 1).choose 2 * pA + sb.choose 2 * pB + (sa - 1) * sb * min pA pB
          let den := r * (r + 1)
          let lhs := den * (M - v0) + 2 * r * v0_h0_c
          let rhs := 2 * r * k * f0
          decide (rhs ≤ lhs ∧ (lhs - rhs) * ub0 + 2 * r * v0_sub + 2 * pair_out ≤ den * ub)
        | _, _, _ => false

/-- Check every row in a Polygon tripartite DS certificate table. -/
def checkPolyTriCert (M : ℕ) (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)) : Bool :=
  rows.all (fun t => checkPolyTriRow M rows t)

/-- Base case: `|IdistPolyFin0 M K_{1,0,0} 0| ≤ 1`. -/
lemma card_IdistPolyFin0_base {M : ℕ} [NeZero M] :
    (IdistPolyFin0 M (graphTripartite 1 0 0) ⟨0, by decide⟩).card ≤ 1 := by
  classical
  have hsub : IdistPolyFin0 M (graphTripartite 1 0 0) ⟨0, by decide⟩ ⊆ {fun _ => 0} := by
    intro f hf
    rw [mem_singleton]; funext u
    have hu : u = ⟨0, by decide⟩ := Fin.ext (Nat.lt_one_iff.mp u.isLt)
    rw [hu]; exact (mem_filter.mp hf).2.1
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma mem_of_lookupTriRow {rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ)} {a b c ub : ℕ}
    (h : lookupTriRow rows a b c = some ub) :
    ∃ pt r, (a, b, c, ub, pt, r) ∈ rows := by
  unfold lookupTriRow at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨a', b', c', ub', pt, r⟩, hfind, hmap⟩
  have hmem := List.mem_of_find?_eq_some hfind
  have hp := List.find?_some hfind
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  dsimp only at hmap
  subst hmap
  rcases hp with ⟨⟨ha, hb⟩, hc⟩
  exact ⟨pt, r, ha ▸ hb ▸ hc ▸ hmem⟩

private lemma bool_if_false_eq_true {c x : Bool} (h : (if c = true then false else x) = true) :
    c = false ∧ x = true := by
  cases c <;> simp at h ⊢; exact h

/-- Soundness of `checkPolyTriCert`: every row `(a, b, c, ub, _, _)` with `1 ≤ a` yields a verified upper bound. -/
theorem poly_tri_cert_sound {M : ℕ} [NeZero M] (hM : 1 ≤ M) (hodd : M % 2 = 1)
    (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ))
    (hcert : checkPolyTriCert M rows = true) :
    ∀ n a b c ub pt r, a + b + c = n → ∀ (ha : 1 ≤ a),
      (a, b, c, ub, pt, r) ∈ rows →
      (IdistPolyFin0 M (graphTripartite a b c) ⟨0, by omega⟩).card ≤ ub := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a b c ub pt r hsum ha hmem
    have hrow := List.all_eq_true.mp hcert (a, b, c, ub, pt, r) hmem
    unfold checkPolyTriRow at hrow
    dsimp only at hrow
    by_cases hbase : (a == 1 && b == 0 && c == 0) = true
    · rw [if_pos hbase, decide_eq_true_eq] at hrow
      simp only [Bool.and_eq_true, beq_iff_eq] at hbase
      rcases hbase with ⟨⟨rfl, rfl⟩, rfl⟩
      exact card_IdistPolyFin0_base.trans hrow
    · rw [if_neg hbase] at hrow
      set sa := if pt = 0 then a - 1 else a
      set sb := if pt = 1 then b - 1 else b
      set sc := if pt = 2 then c - 1 else c
      cases hlu0 : lookupTriRow rows sa sb sc with
      | none => rw [hlu0] at hrow; simp at hrow
      | some ub0 =>
        rw [hlu0] at hrow
        dsimp only at hrow
        rcases bool_if_false_eq_true hrow with ⟨hok, hrow⟩
        have hpart_ok : match (generalizing := false) pt with | 0 => 2 ≤ a | 1 => 1 ≤ b | 2 => 1 ≤ c := by
          rcases fin3_cases pt with rfl | rfl | rfl <;>
            simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hok ⊢
          · exact hok.1
          · exact hok.1
          · exact hok.1
        have hsa_pos : 1 ≤ sa := by rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp only [sa]; simp at hpart_ok ⊢; omega)
        have hsub_lt : sa + sb + sc < n := by rcases fin3_cases pt with rfl | rfl | rfl <;> (dsimp only [sa, sb, sc]; simp at hpart_ok ⊢; omega)
        rcases mem_of_lookupTriRow hlu0 with ⟨pt0, r0, hmem0⟩
        have hub0 := ih (sa + sb + sc) hsub_lt sa sb sc ub0 pt0 r0 rfl hsa_pos hmem0
        by_cases hr0 : r = 0
        · subst hr0
          rw [if_pos rfl, decide_eq_true_eq] at hrow
          refine poly_tri_ds_step (sa := sa) (sb := sb) (sc := sc) (ubA := 0) (ubB := 0) (ubC := 0)
            hM hodd ha pt 0 hpart_ok rfl rfl rfl hsa_pos hub0
            (fun h => absurd rfl h) (fun h => absurd rfl h) (fun h => absurd rfl h) ?_
          dsimp only; rw [if_pos rfl]; exact hrow
        · rw [if_neg hr0] at hrow
          have hA_some : ∃ u, (if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0) = some u := by
            cases h : (if pt ≠ 0 && 2 ≤ sa then lookupTriRow rows (sa - 1) sb sc else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hA_some with ⟨uA, hA⟩; rw [hA] at hrow
          have hB_some : ∃ u, (if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0) = some u := by
            cases h : (if pt ≠ 1 && 1 ≤ sb then lookupTriRow rows sa (sb - 1) sc else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hB_some with ⟨uB, hB⟩; rw [hB] at hrow
          have hC_some : ∃ u, (if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0) = some u := by
            cases h : (if pt ≠ 2 && 1 ≤ sc then lookupTriRow rows sa sb (sc - 1) else some 0) with
            | none => rw [h] at hrow; simp at hrow
            | some u => exact ⟨u, rfl⟩
          rcases hC_some with ⟨uC, hC⟩; rw [hC] at hrow
          rw [decide_eq_true_eq] at hrow
          refine poly_tri_ds_step (sa := sa) (sb := sb) (sc := sc) (ubA := uA) (ubB := uB) (ubC := uC)
            hM hodd ha pt r hpart_ok rfl rfl rfl hsa_pos hub0 ?_ ?_ ?_ ?_
          · intro _ hpt0 hsa2
            have hc : (pt ≠ 0 && 2 ≤ sa) = true := by simp [hpt0, hsa2]
            rw [if_pos hc] at hA
            rcases mem_of_lookupTriRow hA with ⟨ptA, rA, hmemA⟩
            exact ih (sa - 1 + sb + sc) (by omega) (sa - 1) sb sc uA ptA rA rfl (by omega) hmemA
          · intro _ hpt1 hsb1
            have hc : (pt ≠ 1 && 1 ≤ sb) = true := by simp [hpt1, hsb1]
            rw [if_pos hc] at hB
            rcases mem_of_lookupTriRow hB with ⟨ptB, rB, hmemB⟩
            exact ih (sa + (sb - 1) + sc) (by omega) sa (sb - 1) sc uB ptB rB rfl hsa_pos hmemB
          · intro _ hpt2 hsc1
            have hc : (pt ≠ 2 && 1 ≤ sc) = true := by simp [hpt2, hsc1]
            rw [if_pos hc] at hC
            rcases mem_of_lookupTriRow hC with ⟨ptC, rC, hmemC⟩
            exact ih (sa + sb + (sc - 1)) (by omega) sa sb (sc - 1) uC ptC rC rfl hsa_pos hmemC
          · dsimp only at hrow ⊢; rw [if_neg hr0]; exact hrow

/-- Master theorem: a verified Polygon tripartite DS certificate plus exact choose3m inequality
disproves HasBalancedRainbowProperty (graphTripartite a b c) (
 = 3, M = 3m odd). -/
theorem not_hasBalancedRainbowProperty_Kabc_of_polyTriCert {a b c m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hm_eq : m = a * b + b * c + c * a)
    (hm : 1 ≤ m) (hodd : (3 * m) % 2 = 1)
    (rows : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ))
    (ub0 ubA ubB ubC : ℕ)
    (hcert : checkPolyTriCert (3 * m) rows = true)
    (hlu0 : lookupTriRow rows a b c = some ub0)
    (hluA : lookupTriRow rows (a - 1) b c = some ubA)
    (hluB : lookupTriRow rows a (b - 1) c = some ubB)
    (hluC : lookupTriRow rows a b (c - 1) = some ubC)
    (hnum : (3 * m * (ub0 + a * ubA + b * ubB + c * ubC)) * 3 ^ m * choose3mDen m <
      (Nat.factorial a * Nat.factorial b * Nat.factorial c) * choose3mNum m) :
    ¬ HasBalancedRainbowProperty (graphTripartite a b c) := by
  classical
  have hr : 1 ≤ 3 := by decide
  set M := 3 * m
  have hM : 1 ≤ M := by omega
  have : NeZero M := ⟨by omega⟩
  have hE : (graphTripartite a b c).edgeFinset.card = m :=
    (card_edges_tripartite' a b c).trans hm_eq.symm
  have hub_of : ∀ x y z u, ∀ (hx : 1 ≤ x), lookupTriRow rows x y z = some u →
      (IdistPolyFin0 M (graphTripartite x y z) ⟨0, by omega⟩).card ≤ u := by
    intro x y z u hx hlu
    rcases mem_of_lookupTriRow hlu with ⟨pt, r, hmem⟩
    exact poly_tri_cert_sound hM hodd rows hcert (x + y + z) x y z u pt r rfl hx hmem
  have hId0 : (IdistPolyFin0 M (graphTripartite a b c) ⟨0, by omega⟩).card ≤ ub0 :=
    hub_of a b c ub0 (by omega) hlu0
  have hIdA : (IdistPolyFin0 M (graphTripartite (a - 1) b c) ⟨0, by omega⟩).card ≤ ubA :=
    hub_of (a - 1) b c ubA (by omega) hluA
  have hIdB : (IdistPolyFin0 M (graphTripartite a (b - 1) c) ⟨0, by omega⟩).card ≤ ubB :=
    hub_of a (b - 1) c ubB (by omega) hluB
  have hIdC : (IdistPolyFin0 M (graphTripartite a b (c - 1)) ⟨0, by omega⟩).card ≤ ubC :=
    hub_of a b (c - 1) ubC (by omega) hluC
  have hlen_pos : a + b + c = (a + b + c - 1) + 1 := by omega
  have hId_fac : (IdistFac hm hr (graphTripartite a b c)).card ≤
      M * (ub0 + a * ubA + b * ubB + c * ubC) := by
    have hcast_fac : ∀ (nn kk : ℕ) (he : nn = kk + 1) (H : SimpleGraph (Fin nn)),
        (IdistFac hm hr H).card ≤
          (IdistPolyFin M H).card + ∑ w : Fin nn, (IdistPolyFin M (delV (he ▸ H) (he ▸ w))).card := by
      intro nn kk he H; subst he; exact card_IdistFac_le_polyFin hm hr hodd H
    have h1 := hcast_fac (a + b + c) (a + b + c - 1) hlen_pos (graphTripartite a b c)
    have hfin0 : (IdistPolyFin M (graphTripartite a b c)).card ≤ M * ub0 := by
      rw [card_IdistPolyFin_eq (graphTripartite a b c) ⟨0, by omega⟩]
      exact Nat.mul_le_mul_left M hId0
    have hdel_w : ∀ w : Fin (a + b + c),
        (IdistPolyFin M (delV (hlen_pos ▸ graphTripartite a b c) (hlen_pos ▸ w))).card ≤
          M * (match triPart a b c w with | 0 => ubA | 1 => ubB | 2 => ubC) := by
      intro w
      have hiso_eq : ∀ (a' b' c' : ℕ)
          (ha' : a' = if triPart a b c w = 0 then a - 1 else a)
          (hb' : b' = if triPart a b c w = 1 then b - 1 else b)
          (hc' : c' = if triPart a b c w = 2 then c - 1 else c)
          (he' : a + b + c = (a' + b' + c') + 1),
          (IdistPolyFin M (delV (hlen_pos ▸ graphTripartite a b c) (hlen_pos ▸ w))).card =
          (IdistPolyFin M (graphTripartite a' b' c')).card := by
        intro a' b' c' ha' hb' hc' he'
        have hc_eq : ∀ (nn m1 m2 : ℕ) (h1' : nn = m1 + 1) (h2' : nn = m2 + 1) (G : SimpleGraph (Fin nn)) (x : Fin nn),
            (IdistPolyFin M (delV (h1' ▸ G) (h1' ▸ x))).card =
            (IdistPolyFin M (delV (h2' ▸ G) (h2' ▸ x))).card := by
          intro nn m1 m2 h1' h2' G x; subst h1'; cases (Nat.succ.inj h2'); rfl
        exact (hc_eq _ _ _ hlen_pos he' _ _).trans
          (card_IdistPolyFin_congr (delVTriIso w (triPart a b c w) rfl a' b' c' ha' hb' hc' he'))
      rcases fin3_cases (triPart a b c w) with h0 | h1 | h2
      · rw [h0, hiso_eq (a - 1) b c (by simp [h0]) (by simp [h0]) (by simp [h0]) (by omega),
            card_IdistPolyFin_eq _ ⟨0, by omega⟩]; exact Nat.mul_le_mul_left M hIdA
      · rw [h1, hiso_eq a (b - 1) c (by simp [h1]) (by simp [h1]) (by simp [h1]) (by omega),
            card_IdistPolyFin_eq _ ⟨0, by omega⟩]; exact Nat.mul_le_mul_left M hIdB
      · rw [h2, hiso_eq a b (c - 1) (by simp [h2]) (by simp [h2]) (by simp [h2]) (by omega),
            card_IdistPolyFin_eq _ ⟨0, by omega⟩]; exact Nat.mul_le_mul_left M hIdC
    have hsum_w : ∑ w : Fin (a + b + c),
        (match triPart a b c w with | 0 => ubA | 1 => ubB | 2 => ubC) =
        a * ubA + b * ubB + c * ubC := by
      have hsp : ∀ (g : Fin (a + b + c) → ℕ), ∑ w, g w =
          ∑ p : Fin 3, ∑ w ∈ Finset.univ.filter (fun w => triPart a b c w = p), g w := fun g => by
        have : (Finset.univ : Finset (Fin (a + b + c))) =
            Finset.univ.biUnion (fun p : Fin 3 => Finset.univ.filter (fun w => triPart a b c w = p)) := by
          ext w; simp
        conv_lhs => rw [this]
        exact Finset.sum_biUnion fun p1 _ p2 _ hne =>
          Finset.disjoint_left.mpr fun w h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [hsp, Fin.sum_univ_three]
      rw [Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], Finset.sum_const, smul_eq_mul, card_triPart_eq',
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], Finset.sum_const, smul_eq_mul, card_triPart_eq',
          Finset.sum_congr rfl fun w hw => by rw [(mem_filter.mp hw).2], Finset.sum_const, smul_eq_mul, card_triPart_eq']
    calc (IdistFac hm hr (graphTripartite a b c)).card
        ≤ (IdistPolyFin M (graphTripartite a b c)).card +
            ∑ w : Fin (a + b + c), M * (match triPart a b c w with | 0 => ubA | 1 => ubB | 2 => ubC) :=
            h1.trans (Nat.add_le_add_left (Finset.sum_le_sum fun w _ => hdel_w w) _)
      _ ≤ M * ub0 + M * (a * ubA + b * ubB + c * ubC) := by
            rw [← Finset.mul_sum, hsum_w]; exact Nat.add_le_add_right hfin0 _
      _ = M * (ub0 + a * ubA + b * ubB + c * ubC) := by ring
  rcases exists_aut_tripartite' a b c with ⟨AutSet, hAutCard, hAutAdj⟩
  have hbound : (IdistFac hm hr (graphTripartite a b c)).card * 3 ^ m <
      AutSet.card * (3 * m).choose m := by
    rw [hAutCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId_fac) (lt_choose3m_of_exact' hnum)
  rcases exists_rainbow_free_oneFac_of_bound hm hr hodd (graphTripartite a b c) hE AutSet hAutAdj hbound
    with ⟨c₀, hno₀⟩
  have hcast : ∀ (n n' : ℕ) (he : n = n') (col : BalancedColoring n m 3),
      ¬ HasRainbow col (graphTripartite a b c) →
      ∃ col₁ : BalancedColoring n' m 3, ¬ HasRainbow col₁ (graphTripartite a b c) := by
    intro n n' he col h1; subst he; exact ⟨col, h1⟩
  rcases hcast (3 * m + 1) (m * 3 + 1) (by ring) c₀ hno₀ with ⟨c₁, hno₁⟩
  have hcast2 : ∀ (m' m'' : ℕ) (he : m' = m'') (col : BalancedColoring (m' * 3 + 1) m' 3),
      ¬ HasRainbow col (graphTripartite a b c) →
      ∃ col₂ : BalancedColoring (m'' * 3 + 1) m'' 3, ¬ HasRainbow col₂ (graphTripartite a b c) := by
    intro m' m'' he col h; subst he; exact ⟨col, h⟩
  rcases hcast2 m (graphTripartite a b c).edgeFinset.card hE.symm c₁ hno₁ with ⟨c₂, hno₂⟩
  exact not_hasBalancedRainbowProperty_of_base (graphTripartite a b c)
    (isTwoPercolating_graphTripartite ha hb hc) (by omega) (by decide : 1 ≤ 3) c₂ hno₂

def polyTriCert_5_5_7 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,285,2,0),
  (1,1,0,285,1,0),
  (1,0,2,80940,2,0),
  (1,1,1,80674,1,29),
  (1,2,0,80940,1,0),
  (1,0,3,22906020,2,0),
  (1,1,2,22670249,2,1),
  (1,2,1,22670249,1,1),
  (1,3,0,22906020,1,0),
  (2,0,2,22664625,0,1),
  (2,1,1,22589860,0,1),
  (2,2,0,22664625,0,1),
  (1,0,4,6459497640,2,0),
  (1,1,3,6303138622,2,1),
  (1,2,2,6215520578,1,1),
  (1,3,1,6303138622,1,1),
  (2,0,3,6301583700,0,1),
  (2,1,2,6192371073,0,1),
  (2,2,1,6192371073,0,1),
  (2,3,0,6301583700,0,1),
  (1,2,3,1662377775451,2,1),
  (2,0,4,1733481781560,0,1),
  (2,1,3,1655788445719,0,1),
  (2,2,2,1621702912530,0,1),
  (2,3,1,1655788445719,0,1),
  (3,0,3,1691000235600,0,1),
  (3,1,2,1649773025218,0,1),
  (3,2,1,1649773025218,0,1),
  (1,3,3,419025411221806,1,1),
  (2,2,3,405803296915072,2,1),
  (2,3,2,405803296915072,1,1),
  (3,0,4,444230805425400,0,1),
  (3,1,3,415395437327007,0,1),
  (3,2,2,404226503070126,0,1),
  (3,3,1,415395437327007,0,1),
  (1,3,4,101009634923854395,2,1),
  (2,2,4,97132892973316809,2,1),
  (2,3,3,92761139476704095,1,1),
  (3,1,4,100013819382823309,2,1),
  (3,2,3,92312879155052361,0,1),
  (3,3,2,92312879155052361,0,1),
  (4,0,4,108751813086819600,0,1),
  (4,1,3,99613262967498150,0,1),
  (4,2,2,96367457039594488,0,1),
  (1,4,4,22039919503306115010,1,1),
  (2,3,4,19911492537144676078,2,1),
  (3,2,4,19801343962680405656,2,1),
  (3,3,3,18854410103585658182,1,1),
  (4,1,4,21664614672459661765,0,1),
  (4,2,3,19713783155871174063,0,1),
  (4,3,2,19713783155871174063,0,1),
  (1,4,5,4549504141745726719080,2,1),
  (2,3,5,4070715619350027521597,2,1),
  (2,4,4,3850100500509107755400,1,1),
  (3,2,5,4045828171376480589273,2,1),
  (3,3,4,3637557912327435486845,2,1),
  (4,2,4,3806369795121959218929,0,1),
  (4,3,3,3619098264138337356348,0,1),
  (5,1,4,4439580205048664916460,0,1),
  (5,2,3,4009735436924048931204,0,1),
  (2,4,5,729757647564504424224648,2,1),
  (3,3,5,692952688752262666502632,2,1),
  (3,4,4,674931441442953834196836,1,2),
  (4,3,4,671652369548685298016324,2,2),
  (4,4,3,671652369548685298016324,1,2),
  (5,2,4,718866336789982412815023,0,1),
  (5,3,3,685926757734682107173136,0,1),
  (2,5,5,129255078110035595936754795,1,2),
  (3,4,5,117403958987946722153369309,1,2),
  (4,3,5,117235260733204552030631656,0,2),
  (4,4,4,112311655779888883364621380,1,2),
  (5,2,5,127754829607275061651406443,2,2),
  (5,3,4,116547149281104372890415496,2,2),
  (3,5,5,19887880061453389364612036458,1,2),
  (4,4,5,19069740554202102418144075457,2,3),
  (5,3,5,19750563651868927943573084604,2,2),
  (5,4,4,19013704741812401425529212527,0,3),
  (3,5,6,3257886351370256040607415783493,2,3),
  (4,4,6,3111978629030921717653161436419,2,3),
  (4,5,5,3027820958522722139928373854835,1,3),
  (5,3,6,3247403220326022216920655835892,2,3),
  (5,4,5,3020508571883618628216748727233,2,3),
  (4,5,6,482958606202809113418523270676647,2,4),
  (5,4,6,481971511648052046557017076604424,2,4),
  (5,5,5,471126368263797304941762980769344,1,4),
  (4,5,7,76587312206582101012753910787438426,2,4),
  (5,4,7,76641030954229859919443041529356096,2,4),
  (5,5,6,72127192936951964961866346552046553,2,5),
  (5,5,7,11098600806601317432056645299915441113,2,6)
]

def polyTriCert_3_6_9 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,297,2,0),
  (1,1,0,297,1,0),
  (1,0,2,87912,2,0),
  (1,1,1,87635,1,29),
  (1,2,0,87912,1,0),
  (1,0,3,25934040,2,0),
  (1,1,2,25677946,2,1),
  (1,2,1,25677946,1,1),
  (2,0,2,25671789,0,1),
  (1,0,4,7624607760,2,0),
  (1,1,3,7447483460,2,1),
  (1,2,2,7348099036,1,1),
  (2,0,3,7445706840,0,1),
  (2,1,2,7321900266,0,1),
  (2,2,1,7321900266,0,1),
  (1,1,4,2137972367860,2,1),
  (1,2,3,2053329374294,2,1),
  (2,0,4,2137535444880,0,1),
  (2,1,3,2045555231030,0,1),
  (2,2,2,2005102424292,0,1),
  (3,0,3,2087262406944,0,1),
  (1,2,4,560278090871448,2,1),
  (1,3,3,542028446732900,1,1),
  (2,1,4,558006902896860,2,1),
  (2,2,3,525607859825264,2,1),
  (3,0,4,573313069763280,0,1),
  (3,1,3,537559249654062,0,1),
  (3,2,2,523656092849100,0,1),
  (1,2,5,149301089387295540,2,1),
  (1,3,4,137065639186394862,2,1),
  (2,2,4,132010570822354050,2,1),
  (2,3,3,126271650275731150,1,1),
  (3,1,4,135785079092415266,2,1),
  (3,2,3,125692950572407434,0,1),
  (1,3,5,33265226360836619256,2,1),
  (1,4,4,31473872976028805916,1,1),
  (2,2,5,31837040927835542052,2,1),
  (2,3,4,28529269897316809196,2,1),
  (3,1,5,32908015283568242056,2,1),
  (3,2,4,28379894852093037160,2,1),
  (3,3,3,27044413332744861268,1,1),
  (1,3,6,7776020189727913503468,2,1),
  (1,4,5,6840997773834884350440,2,1),
  (2,3,5,6137121621490371180370,2,1),
  (2,4,4,5803085145793453644016,1,1),
  (3,2,5,6101502518308182140226,2,1),
  (3,3,4,5484530063558025602986,2,1),
  (1,4,6,1430485269259515349572288,2,1),
  (1,5,5,1348608633911550531048000,1,1),
  (2,3,6,1281830818676831915285996,2,1),
  (2,4,5,1150382597802668202364944,2,1),
  (3,2,6,1274109399600383046144356,2,1),
  (3,3,5,1091459719903569220362872,2,1),
  (3,4,4,1071802950476465327002428,1,1),
  (1,4,7,294368797347663047133102696,2,1),
  (1,5,6,263925290628699642829692600,2,1),
  (2,4,6,228320954942135952813290108,2,2),
  (2,5,5,215114209057162945225331766,1,2),
  (3,3,6,215715433120738086610107459,2,2),
  (3,4,5,194901173860995928001190410,1,2),
  (1,5,7,50728490385298474249720110168,1,2),
  (1,6,6,47515807387158819432615423400,1,2),
  (2,4,7,43643683326464644773292491423,2,2),
  (2,5,6,38758387510481351053048864754,2,2),
  (3,3,7,41196413406740087145037997193,2,2),
  (3,4,6,35181863476486373946270392364,2,2),
  (3,5,5,34399487640067765229707782033,1,2),
  (1,6,7,8412985445361189142493631928467,2,2),
  (2,5,7,7084439546522552954074742400194,2,2),
  (2,6,6,6767509590337567739127859159264,1,3),
  (3,4,7,6472328536739326495506786620950,2,3),
  (3,5,6,5945198276294349147976108295479,2,3),
  (1,6,8,1515715214569953336788503231133213,2,3),
  (2,5,8,1275471238995660915208354435662568,2,3),
  (2,6,7,1150895793968244101858466919698084,2,3),
  (3,4,8,1164981829167911146974109264781319,2,3),
  (3,5,7,1016158434448966719184596167560757,2,3),
  (3,6,6,996586729474087921549511269851490,1,4),
  (2,6,8,198492263698102284763809061323469255,2,4),
  (3,5,8,175825078523516838213076528071206291,2,4),
  (3,6,7,164780197353437819213398539659065296,2,4),
  (2,6,9,34086485785731281688572092173243661667,2,4),
  (3,5,9,30505746520481340049206469451005431793,2,4),
  (3,6,8,27170148491260756944170675866147725268,2,5),
  (3,6,9,4538427677911986575131574025655582989297,2,6)
]

def polyTriCert_4_5_9 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,303,2,0),
  (1,1,0,303,1,0),
  (1,0,2,91506,2,0),
  (1,1,1,91223,1,30),
  (1,2,0,91506,1,0),
  (1,0,3,27543306,2,0),
  (1,1,2,27276586,2,1),
  (1,2,1,27276586,1,1),
  (1,3,0,27543306,1,0),
  (2,0,2,27270303,0,1),
  (1,0,4,8262991800,2,0),
  (1,1,3,8074784516,2,1),
  (1,2,2,7969141816,1,1),
  (1,3,1,8074784516,1,1),
  (2,0,3,8072933838,0,1),
  (2,1,2,7941322986,0,1),
  (2,2,1,7941322986,0,1),
  (1,2,3,2274614990810,2,1),
  (2,0,4,2366025072012,0,1),
  (2,1,3,2266191972032,0,1),
  (2,2,2,2222240571348,0,1),
  (2,3,1,2266191972032,0,1),
  (3,0,3,2311477026756,0,1),
  (1,2,4,634264766159988,2,1),
  (1,3,3,613995783819512,1,1),
  (2,1,4,631753363279440,2,1),
  (2,2,3,595759288368392,2,1),
  (2,3,2,595759288368392,1,1),
  (3,0,4,648734225634900,0,1),
  (3,1,3,609052514998044,0,1),
  (3,2,2,593595014614932,0,1),
  (1,3,4,158895856009574190,2,1),
  (2,2,4,153148184347177734,2,1),
  (2,3,3,146602799907438442,1,1),
  (3,1,4,157449338518473392,2,1),
  (3,2,3,145947886696377168,0,1),
  (3,3,2,145947886696377168,0,1),
  (4,0,4,170376768710819928,0,1),
  (1,3,5,39491722841287014324,2,1),
  (1,4,4,37397819350573983840,1,1),
  (2,2,5,37827195985971462072,2,1),
  (2,3,4,33953482301869233884,2,1),
  (3,1,5,39079266429716148784,2,1),
  (3,2,4,33780378837950808160,2,1),
  (3,3,3,32204723686049454784,1,1),
  (4,0,5,43070843764583316144,2,1),
  (4,1,4,36812331349172100656,0,1),
  (1,4,5,8334436559155268483580,2,1),
  (2,3,5,7486806429903000959098,2,1),
  (2,4,4,7079310400321613029024,1,1),
  (3,2,5,7444445817393952252152,2,1),
  (3,3,4,6692270411635188541048,2,1),
  (4,1,5,8184129122796838636576,2,1),
  (4,2,4,7004061565044987539760,0,1),
  (4,3,3,6660875072470867979136,0,1),
  (1,4,6,1785727102869740857529352,2,1),
  (1,5,5,1682911940774041493882520,1,1),
  (2,3,6,1600984176573295684282436,2,1),
  (2,4,5,1434864323813689223243472,2,1),
  (3,2,6,1591540178187403359486944,2,1),
  (3,3,5,1360943510162032175472944,2,1),
  (3,4,4,1332731052081937045387872,1,1),
  (4,1,6,1751336239659658196574128,2,1),
  (4,2,5,1421142356567096061745632,2,1),
  (4,3,4,1326418398811525486905320,0,1),
  (1,5,6,336306951930501094270293660,2,1),
  (2,4,6,292328429423616163609991168,2,2),
  (2,5,5,275457591668337233376316742,1,2),
  (3,3,6,276115878433297029059314419,2,2),
  (3,4,5,249317270985826016744795730,1,2),
  (4,2,6,289852011632102289336055446,2,2),
  (4,3,5,248969670225854032493020928,0,2),
  (4,4,4,239473945032565319637593654,1,2),
  (1,5,7,66403457046803097576596055900,2,2),
  (2,4,7,57295214648593725470855681083,2,2),
  (2,5,6,50801200779689248402963710657,2,2),
  (3,3,7,54059189820504821346878885291,2,2),
  (3,4,6,46032346193469709474912976538,2,2),
  (3,5,5,44836153159448453212054081738,1,2),
  (4,2,7,56914930504051446700570726860,2,2),
  (4,3,6,45960251112338648437486869302,2,2),
  (4,4,5,43179515955616371194200394204,2,2),
  (2,5,7,9466552605727521398984718079759,2,2),
  (3,4,7,8689564178204341961630530703217,2,3),
  (3,5,6,7958472726065146910689046681774,2,3),
  (4,3,7,8680607179762511976573709655335,2,3),
  (4,4,6,7612598537231710471747941624110,2,3),
  (4,5,5,7371027722105887255148084327406,1,3),
  (2,5,8,1749217014162044214836643733224658,2,3),
  (3,4,8,1601916711076313261845920986467841,2,3),
  (3,5,7,1390615705805815254380285569267941,2,3),
  (4,3,8,1602334906824167870613081763832955,2,3),
  (4,4,7,1328179402766920370027996563080735,2,3),
  (4,5,6,1261508259766066055722493898045877,2,4),
  (3,5,8,246513360257251815610870739448766985,2,4),
  (4,4,8,235670148329924961356071802764313517,2,4),
  (4,5,7,213277482326322866489973097458343236,2,4),
  (3,5,9,43708311906397710857952494704027000162,2,4),
  (4,4,9,41899679400415209463434866202711369669,2,4),
  (4,5,8,35964941621751948442307967723329294814,2,5),
  (4,5,9,6154649870315207552538438606170928780145,2,6)
]

def polyTriCert_5_5_8 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,315,2,0),
  (1,1,0,315,1,0),
  (1,0,2,98910,2,0),
  (1,1,1,98616,1,29),
  (1,2,0,98910,1,0),
  (1,0,3,30958830,2,0),
  (1,1,2,30670521,2,1),
  (1,2,1,30670521,1,1),
  (1,3,0,30958830,1,0),
  (2,0,2,30663675,0,1),
  (2,1,1,30572220,0,1),
  (2,2,0,30663675,0,1),
  (1,0,4,9659154960,2,0),
  (1,1,3,9447509568,2,1),
  (1,2,2,9328571952,1,1),
  (1,3,1,9447509568,1,1),
  (2,0,3,9445410450,0,1),
  (2,1,2,9297315027,0,1),
  (2,2,1,9297315027,0,1),
  (2,3,0,9445410450,0,1),
  (1,2,3,2774419684869,2,1),
  (2,0,4,2881585978740,0,1),
  (2,1,3,2764577967501,0,1),
  (2,2,2,2712953496330,0,1),
  (2,3,1,2764577967501,0,1),
  (3,0,3,2817676026900,0,1),
  (3,1,2,2755526540592,0,1),
  (3,2,1,2755526540592,0,1),
  (1,3,3,781986883480824,1,1),
  (2,2,3,759636955340508,2,1),
  (2,3,2,759636955340508,1,1),
  (3,0,4,824539006777500,0,1),
  (3,1,3,775974861564903,0,1),
  (3,2,2,756992128979394,0,1),
  (3,3,1,775974861564903,0,1),
  (1,3,4,211628729227000995,2,1),
  (2,2,4,204257170399962771,2,1),
  (2,3,3,195814537385721765,1,1),
  (3,1,4,209796246542364951,2,1),
  (3,2,3,194981961683782539,0,1),
  (3,3,2,194981961683782539,0,1),
  (4,0,4,226354054751332200,0,1),
  (4,1,3,209045604187946610,0,1),
  (4,2,2,202816379661318192,0,1),
  (1,4,4,52243421535005857380,1,1),
  (2,3,4,47578807944472440342,2,1),
  (3,2,4,47348441895660647154,2,1),
  (3,3,3,45181056559532946108,1,1),
  (3,4,2,47348441895660647154,1,1),
  (4,0,5,59890973383886022000,2,1),
  (4,1,4,51467727349903573065,0,1),
  (4,2,3,47162694236959642887,0,1),
  (4,3,2,47162694236959642887,0,1),
  (1,4,5,12221488310433261987330,2,1),
  (2,3,5,11007666085363862590473,2,1),
  (2,4,4,10410580545044109662400,1,1),
  (3,2,5,10948408293547596653397,2,1),
  (3,3,4,9847149454504231300725,2,1),
  (3,4,3,9847149454504231300725,1,1),
  (4,1,5,12012253902397905435132,2,1),
  (4,2,4,10304643895937054909091,0,1),
  (4,3,3,9803195628422579093592,0,1),
  (5,1,4,11962575924203278730370,0,1),
  (5,2,3,10861536018961826703666,0,1),
  (1,5,5,2586726801525784046715180,1,1),
  (2,4,5,2204614434534883503533352,2,1),
  (3,3,5,2090106887805182902210338,2,1),
  (3,4,4,2036878122008852684779896,1,1),
  (4,2,5,2183926921481574066284298,2,1),
  (4,3,4,2027535688985770018044759,0,1),
  (4,4,3,2027535688985770018044759,0,1),
  (5,1,5,2527658203039507133672580,0,1),
  (5,2,4,2173877790371426513790927,0,1),
  (5,3,3,2071338713615117741046084,0,1),
  (2,5,5,445387673256104335337744072,1,2),
  (3,4,5,402455473331740678349308718,1,2),
  (4,3,5,401890879871483423267935704,0,2),
  (4,4,4,385558803015973918793157080,1,2),
  (5,2,5,440306033932460793192022424,2,2),
  (5,3,4,399740629973101546926471444,2,2),
  (2,5,6,86023881987102203761282073371,2,2),
  (3,4,6,77715561164238530123764356732,2,2),
  (3,5,5,75208185116970851115593152553,1,2),
  (4,3,6,77600407308975890488898357756,2,2),
  (4,4,5,72155393000951006516399846627,2,2),
  (5,2,6,85394891451962264155032872499,2,2),
  (5,3,5,74737315562479734704070547576,2,2),
  (5,4,4,71878429347770496383809983774,0,2),
  (3,5,6,14052120200995855364652794584553,2,3),
  (4,4,6,13405831619495864973854220444891,2,3),
  (4,5,5,12944857111617538668495619351690,1,3),
  (5,3,6,14007292415934222851866001116976,2,3),
  (5,4,5,12907845368037087159680977415563,2,3),
  (3,5,7,2565348346279225890464043308489274,2,3),
  (4,4,7,2443964354964398882133243087832193,2,3),
  (4,5,6,2321269454639321326205236729909928,2,3),
  (5,3,7,2568862510253618757074755705931838,2,3),
  (5,4,6,2316554635217487705077131201958236,2,4),
  (5,5,5,2239350475184973747545949355662068,1,4),
  (4,5,7,409756366303254087130451008995192666,2,4),
  (5,4,7,409872438791271615264080438426575026,2,4),
  (5,5,6,386683815488753085269881867349720933,2,4),
  (4,5,8,72408589808812469285548524711534962450,2,5),
  (5,4,8,72626033317950453384284305474282675123,2,5),
  (5,5,7,66406268418842125910312924002180366938,2,5),
  (5,5,8,11388093866047543354350343395020681685242,2,6)
]

def polyTriCert_3_7_9 : List (ℕ × ℕ × ℕ × ℕ × Fin 3 × ℕ) := [
  (1,0,0,1,0,0),
  (1,0,1,333,2,0),
  (1,1,0,333,1,0),
  (1,0,2,110556,2,0),
  (1,1,1,110245,1,30),
  (1,2,0,110556,1,0),
  (1,0,3,36594036,2,0),
  (1,1,2,36271604,2,1),
  (1,2,1,36271604,1,1),
  (2,0,2,36264033,0,1),
  (1,1,3,11825648464,2,1),
  (1,2,2,11684748248,1,1),
  (2,0,3,11823190308,0,1),
  (2,1,2,11647820772,0,1),
  (2,2,1,11647820772,0,1),
  (1,2,3,3685229648620,2,1),
  (2,1,3,3672933550432,0,1),
  (2,2,2,3607970361384,0,1),
  (3,0,3,3739609484496,0,1),
  (1,2,4,1137865236109392,2,1),
  (1,3,3,1104648416321656,1,1),
  (2,2,3,1074768939795712,2,1),
  (3,1,3,1096694497956456,0,1),
  (3,2,2,1071246766505304,0,1),
  (1,3,4,318594788582210220,2,1),
  (2,2,4,308083093544139684,2,1),
  (2,3,3,295952977740864380,1,1),
  (3,1,4,316025274240827512,2,1),
  (3,2,3,294779887986395616,0,1),
  (1,3,5,88521605751108363936,2,1),
  (1,4,4,84170742643867064520,1,1),
  (2,3,4,76989948849793177528,2,1),
  (3,2,4,76643620942709792384,2,1),
  (3,3,3,73239951247484649152,1,1),
  (1,4,5,21100895077854276601440,2,1),
  (2,3,5,19079912627628800894516,2,1),
  (2,4,4,18056975476000418719904,1,1),
  (3,2,5,18984321846971449114920,2,1),
  (3,3,4,17098274121983558934416,2,1),
  (1,4,6,5076044848458652381181568,2,1),
  (1,5,5,4781508225761687143738560,1,1),
  (2,4,5,4077542044428462901210656,2,1),
  (3,3,5,3864699827431767440916736,2,1),
  (3,4,4,3744620587784976011718432,1,1),
  (1,5,6,1058951145674447234463341280,2,1),
  (2,4,6,918285742731081016605531832,2,1),
  (2,5,5,886118177035360948916710571,1,2),
  (3,3,6,875620923158780784569316408,2,1),
  (3,4,5,799442809725917947078271331,1,2),
  (1,5,7,236829329485666301698633492000,2,2),
  (1,6,6,222072349406139987447618452000,1,2),
  (2,5,6,182192423637659727746163794974,1,2),
  (3,4,6,164933726138519623757663406153,2,2),
  (3,5,5,158463402418891511507763350513,1,2),
  (1,6,7,44787798285894179825771986310774,2,2),
  (2,5,7,37233572484028758937285357249991,2,2),
  (2,6,6,36114501211800932785519725197639,1,2),
  (3,4,7,34031463872308523381834546734076,2,2),
  (3,5,6,31838841780142266344273539055764,2,3),
  (1,6,8,9117655106939875746232343778731572,2,2),
  (1,7,7,8751224738047672244861222397215708,1,2),
  (2,6,7,7043541226710470550601331059023787,1,3),
  (3,5,7,6193233036541627004140602316605725,2,3),
  (3,6,6,5990177831081226790580049299991503,1,3),
  (1,7,8,1659670209945244339480458391858344974,1,3),
  (2,6,8,1360198665013967136831814666255673242,2,3),
  (2,7,7,1331178190747022718087821134016918017,1,3),
  (3,5,8,1211175969255652960666970457244271946,2,3),
  (3,6,7,1135926566251361944536701113653948066,2,4),
  (2,7,8,247461023951987056199217988541185186269,2,4),
  (3,6,8,213502413530157395611840420154016662528,2,4),
  (3,7,7,208542543543103431074840299748757391979,1,5),
  (2,7,9,46234331207601115200235665300559098376061,2,5),
  (3,6,9,40124700434872383318378048426567731745470,2,5),
  (3,7,8,38185569684329129650620225874741568574731,2,5),
  (3,7,9,6953625927719023962125765582549886414100967,2,6)
]


/-- **K_{5,5,7} fails the balanced rainbow property** (m = 95, r = 3, M = 285, N = 286). -/
theorem not_hasBalancedRainbowProperty_K5_5_7 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 5 7) := by
  exact not_hasBalancedRainbowProperty_Kabc_of_polyTriCert (m := 95)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    polyTriCert_5_5_7 11098600806601317432056645299915441113
    76587312206582101012753910787438426 76641030954229859919443041529356096 72127192936951964961866346552046553
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **K_{3,6,9} fails the balanced rainbow property** (m = 99, r = 3, M = 297, N = 298). -/
theorem not_hasBalancedRainbowProperty_K3_6_9 :
    ¬ HasBalancedRainbowProperty (graphTripartite 3 6 9) := by
  exact not_hasBalancedRainbowProperty_Kabc_of_polyTriCert (m := 99)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    polyTriCert_3_6_9 4538427677911986575131574025655582989297
    34086485785731281688572092173243661667 30505746520481340049206469451005431793 27170148491260756944170675866147725268
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **K_{4,5,9} fails the balanced rainbow property** (m = 101, r = 3, M = 303, N = 304). -/
theorem not_hasBalancedRainbowProperty_K4_5_9 :
    ¬ HasBalancedRainbowProperty (graphTripartite 4 5 9) := by
  exact not_hasBalancedRainbowProperty_Kabc_of_polyTriCert (m := 101)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    polyTriCert_4_5_9 6154649870315207552538438606170928780145
    43708311906397710857952494704027000162 41899679400415209463434866202711369669 35964941621751948442307967723329294814
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **K_{5,5,8} fails the balanced rainbow property** (m = 105, r = 3, M = 315, N = 316). -/
theorem not_hasBalancedRainbowProperty_K5_5_8 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 5 8) := by
  exact not_hasBalancedRainbowProperty_Kabc_of_polyTriCert (m := 105)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    polyTriCert_5_5_8 11388093866047543354350343395020681685242
    72408589808812469285548524711534962450 72626033317950453384284305474282675123 66406268418842125910312924002180366938
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- **K_{3,7,9} fails the balanced rainbow property** (m = 111, r = 3, M = 333, N = 334). -/
theorem not_hasBalancedRainbowProperty_K3_7_9 :
    ¬ HasBalancedRainbowProperty (graphTripartite 3 7 9) := by
  exact not_hasBalancedRainbowProperty_Kabc_of_polyTriCert (m := 111)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    polyTriCert_3_7_9 6953625927719023962125765582549886414100967
    46234331207601115200235665300559098376061 40124700434872383318378048426567731745470 38185569684329129650620225874741568574731
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

theorem fc_not_hasBalancedRainbowProperty_K5_5_7 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 5 7) := fun h =>
  not_hasBalancedRainbowProperty_K5_5_7
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 5 7)
      (by rw [card_edges_tripartite']; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K3_6_9 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 3 6 9) := fun h =>
  not_hasBalancedRainbowProperty_K3_6_9
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 3 6 9)
      (by rw [card_edges_tripartite']; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K4_5_9 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 4 5 9) := fun h =>
  not_hasBalancedRainbowProperty_K4_5_9
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 4 5 9)
      (by rw [card_edges_tripartite']; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K5_5_8 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 5 8) := fun h =>
  not_hasBalancedRainbowProperty_K5_5_8
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 5 8)
      (by rw [card_edges_tripartite']; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K3_7_9 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 3 7 9) := fun h =>
  not_hasBalancedRainbowProperty_K3_7_9
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 3 7 9)
      (by rw [card_edges_tripartite']; decide)).mpr h)

end Erdos811.CantelliWave78
