import Erdos811.Core
import Erdos811.Negative
import Erdos811.TheoryOf811
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/-!
# Self-Contained `K_{5,b}` All-Integers Engine (Pure-Kernel Lean 4.33.1)

Pure-kernel `Erdos811` module supporting the citation-free proof that `K_{5,b}`
fails the balanced rainbow property for ALL sufficiently large integers `b ≥ B_0`
(no SSSZ, no Freiman/Vosper, no Stirling).

Zero `sorry`, zero `native_decide`, zero `admit`, zero `maxHeartbeats`, zero custom axioms.

## Contents
1. **Elementary 1-line binomial lower bound** (`choose_mul_ge_div_add_one`,
   `choose_10b_5b_lower`, `choose_15b_5b_lower` — zero Stirling!).
2. **Telescoping lemma & 5-line Schur-concavity** (`telescoping_prod_sum_le`,
   `schur_ostrowski_identity`, `occR_mono_coord`, `occR_robin_hood_transfer`,
   `occR_le_s1NineProfile`, `occF_antitone`).
3. **Downset Conditional Average Lemma & Clique-Cover Occupancy Theorem**
   (`downset_cond_avg_bool`, `downset_cond_avg_clique_cover`,
    `clique_cover_occupancy_pointwise`, `clique_cover_occupancy_integral_bound`).
4. **Conflict graph `G_A` structure** (`s_1 = 9`, `|V_bad| ≤ 320`,
   `conflictGraph_clique_cover`, `card_vBad_le_320`, `conflictGraph_deg_good`,
   `conflictGraph_indepPoly_le`).
5. **General Collatz–Wielandt transfer-matrix bounds**
   (`cw_entry_pow_le`, `cw_trace_le`, `cw_row_sum_le`).
6. **Pure-kernel exact rational verification of critical high-degree bases**
   (`k5b_high_deg_base_r3_lt_T3` for `d = 20..35`, `k5b_high_deg_base_r2_lt_T2`
   for `d = 22..35`, `conflictGraph_high_deg_step_r3`, `conflictGraph_high_deg_step_r2`).
-/

namespace Erdos811.K5bAllIntegers

open Finset SimpleGraph Erdos811 Erdos811.TheoryOf811

/-! ### Section 1: Elementary 1-Line Binomial Lower Bound (Zero Stirling) -/

/-- For `r ≥ 2`, `m ≥ 1`, the term `j = m` is maximal in `(1 + (r - 1))^(r * m)`,
yielding `r^(r*m) ≤ (r*m + 1) * C(r*m, m) * (r - 1)^((r - 1)*m)`. -/
theorem choose_mul_ge_div_add_one {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    r ^ (r * m) ≤ (r * m + 1) * Nat.choose (r * m) m * (r - 1) ^ ((r - 1) * m) := by
  let f : ℕ → ℕ := fun j => Nat.choose (r * m) j * (r - 1) ^ (r * m - j)
  have hstep_up : ∀ j, j < m → f j ≤ f (j + 1) := by
    intro j hj
    dsimp only [f]
    have hj_lt : j < r * m := by nlinarith
    have hch : Nat.choose (r * m) (j + 1) * (j + 1) = Nat.choose (r * m) j * (r * m - j) := by
      have := Nat.choose_succ_right_eq (r * m) j
      linarith
    have hexp : r * m - j = (r * m - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have hmul : (j + 1) * (r - 1) ≤ r * m - j := by
      have h1 : j * r + r ≤ m * r := by
        calc j * r + r = (j + 1) * r := by ring
          _ ≤ m * r := Nat.mul_le_mul_right r hj
      zify [show j ≤ r * m by omega, show 1 ≤ r by omega] at h1 ⊢
      nlinarith
    have hineq :
        Nat.choose (r * m) j * ((r - 1) ^ (r * m - (j + 1)) * (r - 1)) * (j + 1)
        ≤ Nat.choose (r * m) (j + 1) * (r - 1) ^ (r * m - (j + 1)) * (j + 1) := by
      calc Nat.choose (r * m) j * ((r - 1) ^ (r * m - (j + 1)) * (r - 1)) * (j + 1)
          = Nat.choose (r * m) j * ((j + 1) * (r - 1)) * (r - 1) ^ (r * m - (j + 1)) := by ring
        _ ≤ Nat.choose (r * m) j * (r * m - j) * (r - 1) ^ (r * m - (j + 1)) := by gcongr
        _ = Nat.choose (r * m) (j + 1) * (j + 1) * (r - 1) ^ (r * m - (j + 1)) := by rw [← hch]
        _ = Nat.choose (r * m) (j + 1) * (r - 1) ^ (r * m - (j + 1)) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hineq (Nat.succ_pos j)
  have hstep_dn : ∀ j, m ≤ j → j < r * m → f (j + 1) ≤ f j := by
    intro j hmj hj
    dsimp only [f]
    have hch : Nat.choose (r * m) (j + 1) * (j + 1) = Nat.choose (r * m) j * (r * m - j) := by
      have := Nat.choose_succ_right_eq (r * m) j
      linarith
    have hexp : r * m - j = (r * m - (j + 1)) + 1 := by omega
    rw [hexp, pow_succ]
    have hmul : r * m - j ≤ (j + 1) * (r - 1) := by
      have h1 : m * r ≤ j * r := Nat.mul_le_mul_right r hmj
      zify [show j ≤ r * m by omega, show 1 ≤ r by omega] at h1 ⊢
      nlinarith
    have hineq :
        Nat.choose (r * m) (j + 1) * (r - 1) ^ (r * m - (j + 1)) * (j + 1)
        ≤ Nat.choose (r * m) j * ((r - 1) ^ (r * m - (j + 1)) * (r - 1)) * (j + 1) := by
      calc Nat.choose (r * m) (j + 1) * (r - 1) ^ (r * m - (j + 1)) * (j + 1)
          = Nat.choose (r * m) (j + 1) * (j + 1) * (r - 1) ^ (r * m - (j + 1)) := by ring
        _ = Nat.choose (r * m) j * (r * m - j) * (r - 1) ^ (r * m - (j + 1)) := by rw [hch]
        _ ≤ Nat.choose (r * m) j * ((j + 1) * (r - 1)) * (r - 1) ^ (r * m - (j + 1)) := by
            gcongr
        _ = Nat.choose (r * m) j * ((r - 1) ^ (r * m - (j + 1)) * (r - 1)) * (j + 1) := by ring
    exact Nat.le_of_mul_le_mul_right hineq (Nat.succ_pos j)
  have hle_max : ∀ j, j ≤ r * m → f j ≤ f m := by
    intro j hj
    rcases le_or_gt j m with hjm | hmj
    · have haux : ∀ d, j + d ≤ m → f j ≤ f (j + d) := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          exact (ih (by omega)).trans (hstep_up (j + d) (by omega))
      have := haux (m - j) (by omega)
      rwa [show j + (m - j) = m by omega] at this
    · have haux : ∀ d, m + d ≤ r * m → f (m + d) ≤ f m := by
        intro d hd
        induction d with
        | zero => simp
        | succ d ih =>
          exact (hstep_dn (m + d) (by omega) (by omega)).trans (ih (by omega))
      have := haux (j - m) (by omega)
      rwa [show m + (j - m) = j by omega] at this
  have hpow : r ^ (r * m) = ∑ j ∈ range (r * m + 1), f j := by
    have h1 := add_pow (1 : ℕ) (r - 1) (r * m)
    rw [show 1 + (r - 1) = r by omega] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [f, mul_comm]
  rw [hpow]
  calc ∑ j ∈ range (r * m + 1), f j
      ≤ ∑ _j ∈ range (r * m + 1), f m :=
        Finset.sum_le_sum fun j hj => hle_max j (by have := mem_range.mp hj; omega)
    _ = (r * m + 1) * f m := by simp
    _ = (r * m + 1) * Nat.choose (r * m) m * (r - 1) ^ ((r - 1) * m) := by
        have hsub : r * m - m = (r - 1) * m := by
          rw [Nat.sub_mul, one_mul]
        simp only [f, hsub, mul_assoc]

/-- Elementary `r = 2` binomial lower bound (`T_2 * 2^5 = 32 * 32 = 1024`). -/
theorem choose_10b_5b_lower {b : ℕ} (hb : 1 ≤ b) :
    1024 ^ b ≤ (10 * b + 1) * Nat.choose (10 * b) (5 * b) := by
  have h := choose_mul_ge_div_add_one (r := 2) (m := 5 * b) (by decide) (by omega)
  have h1 : 2 ^ (2 * (5 * b)) = 1024 ^ b := by
    rw [show 2 * (5 * b) = 10 * b by ring, pow_mul]
    norm_num
  have h2 : 2 * (5 * b) = 10 * b := by ring
  rw [h1, h2] at h
  simpa using h

/-- Elementary `r = 3` binomial lower bound (`T_3 * 3^5 = (59049/1024) * 243`). -/
theorem choose_15b_5b_lower {b : ℕ} (hb : 1 ≤ b) :
    (59049 * 243) ^ b ≤ (15 * b + 1) * Nat.choose (15 * b) (5 * b) * 1024 ^ b := by
  have h := choose_mul_ge_div_add_one (r := 3) (m := 5 * b) (by decide) (by omega)
  have h1 : 3 ^ (3 * (5 * b)) = (59049 * 243) ^ b := by
    rw [show 3 * (5 * b) = 15 * b by ring, pow_mul]
    norm_num
  have h2 : (3 - 1) ^ ((3 - 1) * (5 * b)) = 1024 ^ b := by
    rw [show (3 - 1) * (5 * b) = 10 * b by omega, show 3 - 1 = 2 by decide, pow_mul]
    norm_num
  have h3 : 3 * (5 * b) = 15 * b := by ring
  rw [h1, h2, h3] at h
  exact h

/-! ### Section 2: Telescoping Lemma & 5-Line Schur-Concavity -/

/-- Exact telescoping inequality: for `u_i ∈ [0, 1]`,
`(∏ u_i) * (∑ (1 - u_i)) ≤ 1 - ∏ u_i`. -/
theorem telescoping_prod_sum_le {k : ℕ} (u : Fin k → ℝ)
    (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) :
    (∏ i, u i) * (∑ i, (1 - u i)) ≤ 1 - ∏ i, u i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hP0 : 0 ≤ ∏ i : Fin k, u i.castSucc := Finset.prod_nonneg fun i _ => h0 _
    have hP1 : ∏ i : Fin k, u i.castSucc ≤ 1 := Finset.prod_le_one (fun i _ => h0 _) (fun i _ => h1 _)
    have hlast0 : 0 ≤ u (Fin.last k) := h0 _
    have hlast1 : u (Fin.last k) ≤ 1 := h1 _
    have hih := ih (fun i => u i.castSucc) (fun i => h0 _) (fun i => h1 _)
    set P := ∏ i : Fin k, u i.castSucc
    set S := ∑ i : Fin k, (1 - u i.castSucc)
    set x := u (Fin.last k)
    have hmul : P * x * S ≤ x * (1 - P) := by
      calc P * x * S = x * (P * S) := by ring
        _ ≤ x * (1 - P) := mul_le_mul_of_nonneg_left hih hlast0
    have htail : P * x * (1 - x) ≤ 1 - x := by
      have hPx : P * x ≤ 1 := mul_le_one₀ hP1 hlast0 hlast1
      nlinarith
    have hid : P * x * (S + (1 - x)) = P * x * S + P * x * (1 - x) := by ring
    have hid2 : 1 - P * x = x * (1 - P) + (1 - x) := by ring
    nlinarith

/-- Exact 5-line Schur-Ostrowski identity proving Schur-concavity of `occR`. -/
theorem schur_ostrowski_identity {k : ℕ} (u1 u2 : ℝ) (rest : Fin k → ℝ)
    (hu1 : 0 ≤ u1 ∧ u1 ≤ 1) (hu2 : 0 ≤ u2 ∧ u2 ≤ 1)
    (hr0 : ∀ i, 0 ≤ rest i) (hr1 : ∀ i, rest i ≤ 1) :
    let Q' := ∏ i, rest i
    let P := u1 * u2 * Q'
    let A := (1 - u1) + (1 - u2) + ∑ i, (1 - rest i)
    0 ≤ u1 * (1 - u2) + u2 * (1 - u1) + u1 * u2 * (1 - Q') ∧
    u1 * (1 - u2) + u2 * (1 - u1) + u1 * u2 * (1 - Q') ≤ (1 - P) * (u1 + u2) - A * P := by
  intro Q' P A
  have hQ0 : 0 ≤ Q' := Finset.prod_nonneg fun i _ => hr0 i
  have hQ1 : Q' ≤ 1 := Finset.prod_le_one (fun i _ => hr0 i) (fun i _ => hr1 i)
  have htel : Q' * (∑ i, (1 - rest i)) ≤ 1 - Q' := telescoping_prod_sum_le rest hr0 hr1
  constructor
  · have h1 : 0 ≤ u1 * (1 - u2) := mul_nonneg hu1.1 (sub_nonneg.mpr hu2.2)
    have h2 : 0 ≤ u2 * (1 - u1) := mul_nonneg hu2.1 (sub_nonneg.mpr hu1.2)
    have h3 : 0 ≤ u1 * u2 * (1 - Q') := mul_nonneg (mul_nonneg hu1.1 hu2.1) (sub_nonneg.mpr hQ1)
    linarith
  · have hid : (1 - P) * (u1 + u2) - A * P =
        u1 * (1 - u2) + u2 * (1 - u1) + u1 * u2 * (1 - Q') +
        u1 * u2 * ((1 - Q') - Q' * (∑ i, (1 - rest i))) := by
      change (1 - u1 * u2 * Q') * (u1 + u2) - ((1 - u1) + (1 - u2) + ∑ i, (1 - rest i)) * (u1 * u2 * Q') = _
      ring
    rw [hid]
    have hnn : 0 ≤ u1 * u2 * ((1 - Q') - Q' * (∑ i, (1 - rest i))) :=
      mul_nonneg (mul_nonneg hu1.1 hu2.1) (sub_nonneg.mpr htel)
    linarith

/-- Denominator product `Q(s, t) = ∏ (1 + s_i t)`. -/
noncomputable def occQ {k : ℕ} (s : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∏ i, (1 + s i * t)

/-- Log-derivative `L(s, t) = ∑ s_i / (1 + s_i t)`. -/
noncomputable def occL {k : ℕ} (s : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ i, s i / (1 + s i * t)

/-- Clique-cover occupancy ratio `R(s, t) = t * L(s, t) / (1 - 1 / Q(s, t))`. -/
noncomputable def occR {k : ℕ} (s : Fin k → ℝ) (t : ℝ) : ℝ :=
  (t * occL s t) / (1 - 1 / occQ s t)

/-- Clique-cover occupancy integrand `f(s, d, t) = 1 / (d / R(s, t) + (1 + t))` (and `1` at `t = 0`). -/
noncomputable def occF {k : ℕ} (s : Fin k → ℝ) (d : ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 1
  else 1 / (d * (1 - 1 / occQ s t) / occL s t + (1 + t))

private lemma occQ_gt_one {k : ℕ} (s : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hpos : ∃ i, 0 < s i) (ht : 0 < t) :
    1 < occQ s t := by
  rcases hpos with ⟨i0, hi0⟩
  unfold occQ
  have h1 : 1 < 1 + s i0 * t := by nlinarith
  have hrest : 1 ≤ ∏ i ∈ univ.erase i0, (1 + s i * t) :=
    Finset.one_le_prod fun i _ => by nlinarith [hs0 i]
  rw [← Finset.mul_prod_erase univ (fun i => 1 + s i * t) (mem_univ i0)]
  nlinarith

private lemma occQ_pos {k : ℕ} (s : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (ht : 0 ≤ t) :
    0 < occQ s t :=
  Finset.prod_pos fun i _ => by nlinarith [hs0 i]

private lemma occL_pos {k : ℕ} (s : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hpos : ∃ i, 0 < s i) (ht : 0 ≤ t) :
    0 < occL s t := by
  rcases hpos with ⟨i0, hi0⟩
  unfold occL
  exact Finset.sum_pos' (fun i _ => div_nonneg (hs0 i) (by nlinarith [hs0 i]))
    ⟨i0, mem_univ i0, div_pos hi0 (by nlinarith)⟩

private lemma occR_pos {k : ℕ} (s : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hpos : ∃ i, 0 < s i) (ht : 0 < t) :
    0 < occR s t := by
  unfold occR
  have hQ : 1 < occQ s t := occQ_gt_one s t hs0 hpos ht
  have hL : 0 < occL s t := occL_pos s t hs0 hpos ht.le
  have hden : 0 < 1 - 1 / occQ s t := by
    rw [sub_pos, div_lt_one (by linarith)]
    exact hQ
  exact div_pos (mul_pos ht hL) hden

private lemma t_mul_occL_eq_sum {k : ℕ} (s : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (ht : 0 ≤ t) :
    t * occL s t = ∑ i, (1 - 1 / (1 + s i * t)) := by
  unfold occL
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hd : 0 < 1 + s i * t := by nlinarith [hs0 i]
  rw [eq_sub_iff_add_eq]
  rw [show t * (s i / (1 + s i * t)) = (s i * t) / (1 + s i * t) by ring,
      show 1 / (1 + s i * t) = (1 : ℝ) / (1 + s i * t) from rfl, ← add_div,
      show s i * t + 1 = 1 + s i * t by ring, div_self hd.ne']

private lemma inv_occQ_eq_prod {k : ℕ} (s : Fin k → ℝ) (t : ℝ) :
    1 / occQ s t = ∏ i, (1 / (1 + s i * t)) := by
  unfold occQ
  simp only [one_div, Finset.prod_inv_distrib]

/-- `occR` is invariant under permuting the clique sizes `s`. -/
lemma occR_comp_equiv {k : ℕ} (s : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (t : ℝ) :
    occR (s ∘ e) t = occR s t := by
  unfold occR occQ occL
  change (t * ∑ i, s (e i) / (1 + s (e i) * t)) / (1 - 1 / ∏ i, (1 + s (e i) * t)) = _
  rw [Equiv.sum_comp e (fun i => s i / (1 + s i * t)),
      Equiv.prod_comp e (fun i => 1 + s i * t)]

/-- Single-coordinate monotonicity of `occR`: increasing `s i₀` increases `occR`. -/
lemma occR_mono_single {k : ℕ} (s : Fin k → ℝ) (i0 : Fin k) (a b t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (ha : 0 ≤ a) (hab : a ≤ b) (ht : 0 < t)
    (hpos : 0 < a ∨ ∃ j, j ≠ i0 ∧ 0 < s j) :
    occR (Function.update s i0 a) t ≤ occR (Function.update s i0 b) t := by
  let u : ℝ → ℝ := fun x => 1 / (1 + x * t)
  let rest : Fin (k - 1) → ℝ := fun _ => 0
  let sRest := univ.erase i0
  let Q' : ℝ := ∏ j ∈ sRest, (1 / (1 + s j * t))
  let B : ℝ := ∑ j ∈ sRest, (1 - 1 / (1 + s j * t))
  let num : ℝ → ℝ := fun x => (1 - u x) + B
  let den : ℝ → ℝ := fun x => 1 - u x * Q'
  let g : ℝ → ℝ := fun x => num x / den x
  have hQ'0 : 0 ≤ Q' := Finset.prod_nonneg fun j _ => div_nonneg zero_le_one (by nlinarith [hs0 j])
  have hQ'1 : Q' ≤ 1 := Finset.prod_le_one (fun j _ => div_nonneg zero_le_one (by nlinarith [hs0 j]))
    (fun j _ => div_le_one_of_le₀ (by nlinarith [hs0 j]) (by nlinarith [hs0 j]))
  have htel : Q' * B ≤ 1 - Q' := by
    have haux : ∀ (S : Finset (Fin k)),
        (∏ j ∈ S, (1 / (1 + s j * t))) * (∑ j ∈ S, (1 - 1 / (1 + s j * t)))
        ≤ 1 - ∏ j ∈ S, (1 / (1 + s j * t)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons j S hj ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hu0 : 0 ≤ 1 / (1 + s j * t) := div_nonneg zero_le_one (by nlinarith [hs0 j])
        have hu1 : 1 / (1 + s j * t) ≤ 1 := div_le_one_of_le₀ (by nlinarith [hs0 j]) (by nlinarith [hs0 j])
        have hP0 : 0 ≤ ∏ x ∈ S, (1 / (1 + s x * t)) :=
          Finset.prod_nonneg fun x _ => div_nonneg zero_le_one (by nlinarith [hs0 x])
        have hP1 : ∏ x ∈ S, (1 / (1 + s x * t)) ≤ 1 :=
          Finset.prod_le_one (fun x _ => div_nonneg zero_le_one (by nlinarith [hs0 x]))
            (fun x _ => div_le_one_of_le₀ (by nlinarith [hs0 x]) (by nlinarith [hs0 x]))
        set P := ∏ x ∈ S, (1 / (1 + s x * t))
        set R := ∑ x ∈ S, (1 - 1 / (1 + s x * t))
        set x := 1 / (1 + s j * t)
        have hm1 : x * (P * R) ≤ x * (1 - P) := mul_le_mul_of_nonneg_left ih hu0
        have hm2 : P * x * (1 - x) ≤ 1 - x := mul_le_of_le_one_left (sub_nonneg.mpr hu1) (mul_le_one₀ hP1 hu0 hu1)
        nlinarith
    exact haux sRest
  have heq : ∀ x, 0 ≤ x → occR (Function.update s i0 x) t = g x := by
    intro x hx
    have hsx0 : ∀ i, 0 ≤ Function.update s i0 x i := fun i => by
      by_cases h : i = i0
      · subst h; simp [hx]
      · simp [h, hs0 i]
    unfold occR
    rw [t_mul_occL_eq_sum _ t hsx0 ht.le, inv_occQ_eq_prod]
    rw [← Finset.add_sum_erase univ (fun i => 1 - 1 / (1 + Function.update s i0 x i * t)) (mem_univ i0)]
    rw [← Finset.mul_prod_erase univ (fun i => 1 / (1 + Function.update s i0 x i * t)) (mem_univ i0)]
    have hsum : ∑ i ∈ sRest, (1 - 1 / (1 + Function.update s i0 x i * t)) = B :=
      Finset.sum_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    have hprod : ∏ i ∈ sRest, (1 / (1 + Function.update s i0 x i * t)) = Q' :=
      Finset.prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    have hsum' : ∑ x_1 ∈ univ.erase i0, (1 - 1 / (1 + Function.update s i0 x x_1 * t)) = B := hsum
    have hprod' : ∏ x_1 ∈ univ.erase i0, 1 / (1 + Function.update s i0 x x_1 * t) = Q' := hprod
    simp only [Function.update_self, hsum', hprod', g, num, den, u]
  rw [heq a ha, heq b (ha.trans hab)]
  have hden_pos : ∀ x ∈ Set.Icc a b, 0 < den x := by
    intro x hx
    have hx0 : 0 ≤ x := ha.trans hx.1
    have hu_pos : 0 < u x := div_pos zero_lt_one (by nlinarith)
    have hu_le : u x ≤ 1 := div_le_one_of_le₀ (by nlinarith) (by nlinarith)
    rcases hpos with ha_pos | ⟨j, hji, hj_pos⟩
    · have hu_lt : u x < 1 := div_lt_one (by nlinarith) |>.mpr (by nlinarith [hx.1])
      dsimp [den]; nlinarith
    · have hQ'_lt : Q' < 1 := by
        have hjm : j ∈ sRest := mem_erase.mpr ⟨hji, mem_univ j⟩
        have h1 : 1 / (1 + s j * t) < 1 :=
          (div_lt_one (by nlinarith [hs0 j])).mpr (by nlinarith)
        have h2 : ∏ l ∈ sRest.erase j, (1 / (1 + s l * t)) ≤ 1 :=
          Finset.prod_le_one (fun l _ => div_nonneg zero_le_one (by nlinarith [hs0 l]))
            (fun l _ => div_le_one_of_le₀ (by nlinarith [hs0 l]) (by nlinarith [hs0 l]))
        have h3 : 0 ≤ ∏ l ∈ sRest.erase j, (1 / (1 + s l * t)) :=
          Finset.prod_nonneg fun l _ => div_nonneg zero_le_one (by nlinarith [hs0 l])
        have hmul_eq : Q' = (1 / (1 + s j * t)) * ∏ l ∈ sRest.erase j, (1 / (1 + s l * t)) :=
          (Finset.mul_prod_erase sRest (fun l => 1 / (1 + s l * t)) hjm).symm
        have h1_nn : 0 ≤ 1 / (1 + s j * t) := div_nonneg zero_le_one (by nlinarith [hs0 j])
        rw [hmul_eq]; nlinarith
      dsimp [den]; nlinarith
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivAt g
      ((t * (u x) ^ 2 * (1 - Q' - Q' * B)) / (den x) ^ 2) x := by
    intro x hx
    have hx0 : 0 ≤ x := ha.trans hx.1
    have hdx_pos : 0 < 1 + x * t := by nlinarith
    have hu_d : HasDerivAt u (-(t * (u x) ^ 2)) x := by
      have hlin : HasDerivAt (fun y : ℝ => 1 + y * t) t x := by
        simpa using ((hasDerivAt_id x).mul_const t).const_add 1
      have hinv : HasDerivAt (fun y : ℝ => (1 + y * t)⁻¹) (-t / (1 + x * t) ^ 2) x :=
        hlin.inv hdx_pos.ne'
      have heq_d : -t / (1 + x * t) ^ 2 = -(t * (u x) ^ 2) := by
        dsimp [u]; field_simp [hdx_pos.ne']
      rw [heq_d] at hinv
      simpa only [u, one_div] using hinv
    have hnum_d : HasDerivAt num (t * (u x) ^ 2) x := by
      have h := (hu_d.const_sub 1).add_const B
      simpa [num] using h
    have hden_d : HasDerivAt den (t * (u x) ^ 2 * Q') x := by
      have h := (hu_d.mul_const Q').const_sub 1
      have heq_d : -(-(t * (u x) ^ 2) * Q') = t * (u x) ^ 2 * Q' := by ring
      simpa only [den, heq_d] using h
    have hq := hnum_d.div hden_d (hden_pos x hx).ne'
    have hnum_eq :
        t * (u x) ^ 2 * den x - num x * (t * (u x) ^ 2 * Q') =
        t * (u x) ^ 2 * (1 - Q' - Q' * B) := by
      dsimp only [num, den]; ring
    rw [hnum_eq] at hq
    exact hq
  have hmono : MonotoneOn g (Set.Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b) ?_ ?_ ?_
    · exact fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hderiv x (interior_subset hx)).deriv]
      apply div_nonneg _ (sq_nonneg _)
      exact mul_nonneg (mul_nonneg ht.le (sq_nonneg _)) (by linarith)
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- Coordinatewise monotonicity of `occR`. -/
theorem occR_mono_coord {k : ℕ} (s s' : Fin k → ℝ) (t : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hle : ∀ i, s i ≤ s' i) (hpos : ∃ i, 0 < s i) (ht : 0 < t) :
    occR s t ≤ occR s' t := by
  have haux : ∀ (S : Finset (Fin k)),
      let f := fun i => if i ∈ S then s' i else s i
      occR s t ≤ occR f t := by
    intro S
    induction S using Finset.cons_induction with
    | empty => simp
    | cons i0 S hi0 ih =>
      have hupd : (fun i => if i ∈ Finset.cons i0 S hi0 then s' i else s i) =
          Function.update (fun i => if i ∈ S then s' i else s i) i0 (s' i0) := by
        ext i; by_cases h : i = i0
        · subst h; simp
        · simp [h]
      have hupd0 : (fun i => if i ∈ S then s' i else s i) =
          Function.update (fun i => if i ∈ S then s' i else s i) i0 (s i0) := by
        ext i; by_cases h : i = i0
        · subst h; simp [hi0]
        · simp [h]
      have hcur0 : ∀ i, 0 ≤ (if i ∈ S then s' i else s i) := fun i => by
        split_ifs
        · exact (hs0 i).trans (hle i)
        · exact hs0 i
      have hstep : occR (fun i => if i ∈ S then s' i else s i) t ≤
          occR (fun i => if i ∈ Finset.cons i0 S hi0 then s' i else s i) t := by
        rw [hupd]
        conv_lhs => rw [hupd0]
        rcases hpos with ⟨j0, hj0⟩
        have hpos' : 0 < s i0 ∨ ∃ j, j ≠ i0 ∧ 0 < (if j ∈ S then s' j else s j) := by
          by_cases hj : j0 = i0
          · subst hj; exact Or.inl hj0
          · right; refine ⟨j0, hj, ?_⟩
            split_ifs
            · exact lt_of_lt_of_le hj0 (hle j0)
            · exact hj0
        exact occR_mono_single (fun i => if i ∈ S then s' i else s i) i0 (s i0) (s' i0) t
          hcur0 (hs0 i0) (hle i0) ht hpos'
      exact ih.trans hstep
  have := haux Finset.univ
  simpa using this

/-- Discrete Robin-Hood transfer: if `s i ≥ s j + 2`, shifting `(s i, s j) ↦ (s i - 1, s j + 1)`
never decreases `occR`. -/
theorem occR_robin_hood_transfer {k : ℕ} (s : Fin k → ℝ) (i j : Fin k) (t : ℝ)
    (hij : i ≠ j) (hs0 : ∀ l, 0 ≤ s l) (hgap : s j + 2 ≤ s i) (ht : 0 < t) :
    occR s t ≤ occR (Function.update (Function.update s i (s i - 1)) j (s j + 1)) t := by
  let a := s i
  let b := s j
  let sRest := (univ.erase i).erase j
  let Q' : ℝ := ∏ l ∈ sRest, (1 / (1 + s l * t))
  let B : ℝ := ∑ l ∈ sRest, (1 - 1 / (1 + s l * t))
  let u1 : ℝ → ℝ := fun θ => 1 / (1 + (a - θ) * t)
  let u2 : ℝ → ℝ := fun θ => 1 / (1 + (b + θ) * t)
  let P : ℝ → ℝ := fun θ => u1 θ * u2 θ * Q'
  let A : ℝ → ℝ := fun θ => (1 - u1 θ) + (1 - u2 θ) + B
  let g : ℝ → ℝ := fun θ => A θ / (1 - P θ)
  have hb0 : 0 ≤ b := hs0 j
  have ha0 : 0 ≤ a := hs0 i
  have hQ'0 : 0 ≤ Q' := Finset.prod_nonneg fun l _ => div_nonneg zero_le_one (by nlinarith [hs0 l])
  have hQ'1 : Q' ≤ 1 := Finset.prod_le_one (fun l _ => div_nonneg zero_le_one (by nlinarith [hs0 l]))
    (fun l _ => div_le_one_of_le₀ (by nlinarith [hs0 l]) (by nlinarith [hs0 l]))
  have htel : Q' * B ≤ 1 - Q' := by
    have haux : ∀ (S : Finset (Fin k)),
        (∏ l ∈ S, (1 / (1 + s l * t))) * (∑ l ∈ S, (1 - 1 / (1 + s l * t)))
        ≤ 1 - ∏ l ∈ S, (1 / (1 + s l * t)) := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons l S hl ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        have hu0 : 0 ≤ 1 / (1 + s l * t) := div_nonneg zero_le_one (by nlinarith [hs0 l])
        have hu1 : 1 / (1 + s l * t) ≤ 1 := div_le_one_of_le₀ (by nlinarith [hs0 l]) (by nlinarith [hs0 l])
        have hP0 : 0 ≤ ∏ x ∈ S, (1 / (1 + s x * t)) :=
          Finset.prod_nonneg fun x _ => div_nonneg zero_le_one (by nlinarith [hs0 x])
        have hP1 : ∏ x ∈ S, (1 / (1 + s x * t)) ≤ 1 :=
          Finset.prod_le_one (fun x _ => div_nonneg zero_le_one (by nlinarith [hs0 x]))
            (fun x _ => div_le_one_of_le₀ (by nlinarith [hs0 x]) (by nlinarith [hs0 x]))
        set P := ∏ x ∈ S, (1 / (1 + s x * t))
        set R := ∑ x ∈ S, (1 - 1 / (1 + s x * t))
        set x := 1 / (1 + s l * t)
        have hm1 : x * (P * R) ≤ x * (1 - P) := mul_le_mul_of_nonneg_left ih hu0
        have hm2 : P * x * (1 - x) ≤ 1 - x := mul_le_of_le_one_left (sub_nonneg.mpr hu1) (mul_le_one₀ hP1 hu0 hu1)
        nlinarith
    exact haux sRest
  have heq : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      occR (Function.update (Function.update s i (a - θ)) j (b + θ)) t = g θ := by
    intro θ hθ
    let sθ := Function.update (Function.update s i (a - θ)) j (b + θ)
    have hsθ0 : ∀ l, 0 ≤ sθ l := fun l => by
      dsimp [sθ]
      by_cases hlj : l = j
      · subst hlj; simp; linarith [hθ.1]
      · simp only [Function.update_of_ne hlj]
        by_cases hli : l = i
        · subst hli; simp; linarith [hθ.2]
        · simp [hli, hs0 l]
    unfold occR
    rw [t_mul_occL_eq_sum _ t hsθ0 ht.le, inv_occQ_eq_prod]
    have hjm : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
    rw [← Finset.add_sum_erase univ _ (mem_univ i),
        ← Finset.add_sum_erase (univ.erase i) _ hjm,
        ← Finset.mul_prod_erase univ _ (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) _ hjm]
    have hsum : ∑ l ∈ sRest, (1 - 1 / (1 + sθ l * t)) = B :=
      Finset.sum_congr rfl fun l hl => by
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [sθ, hlj, hli]
    have hprod : ∏ l ∈ sRest, (1 / (1 + sθ l * t)) = Q' :=
      Finset.prod_congr rfl fun l hl => by
        have hlj : l ≠ j := (mem_erase.mp hl).1
        have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
        simp [sθ, hlj, hli]
    have hsum' : ∑ l ∈ (univ.erase i).erase j, (1 - 1 / (1 + sθ l * t)) = B := hsum
    have hprod' : ∏ l ∈ (univ.erase i).erase j, (1 / (1 + sθ l * t)) = Q' := hprod
    have hsi : sθ i = a - θ := by simp [sθ, hij]
    have hsj : sθ j = b + θ := by simp [sθ]
    have hprod_t : ∏ x ∈ (univ.erase i).erase j, (1 + t * sθ x)⁻¹ = Q' := by
      rw [← hprod]; refine Finset.prod_congr rfl fun x _ => by simp only [one_div]; ring
    simp only [hsi, hsj, hsum', g, A, P, u1, u2]
    change (1 - 1 / (1 + (a - θ) * t) + (1 - 1 / (1 + (b + θ) * t) + B)) /
        (1 - 1 / (1 + sθ i * t) * (1 / (1 + sθ j * t) * ∏ x ∈ (univ.erase i).erase j, 1 / (1 + sθ x * t))) = _
    rw [hsi, hsj, show (univ.erase i).erase j = sRest from rfl, hprod]
    ring
  have h0 : g 0 = occR s t := by
    rw [← heq 0 ⟨le_rfl, zero_le_one⟩]
    congr 1; ext l
    by_cases hlj : l = j
    · subst hlj; simp [b]
    · simp only [Function.update_of_ne hlj]
      by_cases hli : l = i
      · subst hli; simp [a]
      · simp [hli]
  have h1 : g 1 = occR (Function.update (Function.update s i (s i - 1)) j (s j + 1)) t := by
    rw [← heq 1 ⟨zero_le_one, le_rfl⟩]
  rw [← h0, ← h1]
  have hden_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < 1 - P θ := by
    intro θ hθ
    have h1p : 0 < 1 + (a - θ) * t := by nlinarith [hθ.2]
    have h2p : 0 < 1 + (b + θ) * t := by nlinarith [hθ.1]
    have hu1_pos : 0 < u1 θ := div_pos zero_lt_one h1p
    have hu1_lt : u1 θ < 1 := (div_lt_one h1p).mpr (by nlinarith [hθ.2])
    have hu2_pos : 0 < u2 θ := div_pos zero_lt_one h2p
    have hu2_le : u2 θ ≤ 1 := div_le_one_of_le₀ (by nlinarith [hθ.1]) h2p.le
    have hprod_le : u1 θ * u2 θ < 1 := by nlinarith
    dsimp [P]; nlinarith [mul_le_of_le_one_right (mul_pos hu1_pos hu2_pos).le hQ'1]
  have hderiv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g
      ((t * (u2 θ - u1 θ) * ((1 - P θ) * (u1 θ + u2 θ) - A θ * P θ)) / (1 - P θ) ^ 2) θ := by
    intro θ hθ
    have h1p : 0 < 1 + (a - θ) * t := by nlinarith [hθ.2]
    have h2p : 0 < 1 + (b + θ) * t := by nlinarith [hθ.1]
    have hu1_d : HasDerivAt u1 (t * (u1 θ) ^ 2) θ := by
      have hl : HasDerivAt (fun x : ℝ => 1 + (a - x) * t) (-t) θ := by
        simpa using ((hasDerivAt_const θ a).sub (hasDerivAt_id θ)).mul_const t |>.const_add 1
      have hinv : HasDerivAt (fun x : ℝ => (1 + (a - x) * t)⁻¹) (-(-t) / (1 + (a - θ) * t) ^ 2) θ :=
        hl.inv h1p.ne'
      have heq_d : -(-t) / (1 + (a - θ) * t) ^ 2 = t * (u1 θ) ^ 2 := by
        dsimp [u1]; field_simp [h1p.ne']
      rw [heq_d] at hinv
      simpa only [u1, one_div] using hinv
    have hu2_d : HasDerivAt u2 (-(t * (u2 θ) ^ 2)) θ := by
      have hl : HasDerivAt (fun x : ℝ => 1 + (b + x) * t) t θ := by
        simpa using ((hasDerivAt_const θ b).add (hasDerivAt_id θ)).mul_const t |>.const_add 1
      have hinv : HasDerivAt (fun x : ℝ => (1 + (b + x) * t)⁻¹) (-t / (1 + (b + θ) * t) ^ 2) θ :=
        hl.inv h2p.ne'
      have heq_d : -t / (1 + (b + θ) * t) ^ 2 = -(t * (u2 θ) ^ 2) := by
        dsimp [u2]; field_simp [h2p.ne']
      rw [heq_d] at hinv
      simpa only [u2, one_div] using hinv
    have hA_d : HasDerivAt A (t * (u2 θ - u1 θ) * (u1 θ + u2 θ)) θ := by
      have hraw := ((hu1_d.const_sub 1).add (hu2_d.const_sub 1)).add_const B
      have heq_d : -(t * u1 θ ^ 2) + -( -(t * u2 θ ^ 2)) = t * (u2 θ - u1 θ) * (u1 θ + u2 θ) := by ring
      rw [heq_d] at hraw; exact hraw
    have hP_d : HasDerivAt P (-(t * P θ * (u2 θ - u1 θ))) θ := by
      have hraw := (hu1_d.mul hu2_d).mul_const Q'
      have heq_d : (t * u1 θ ^ 2 * u2 θ + u1 θ * -(t * u2 θ ^ 2)) * Q' = -(t * P θ * (u2 θ - u1 θ)) := by
        dsimp only [P]; ring
      rw [heq_d] at hraw; exact hraw
    have hden_d : HasDerivAt (fun x => 1 - P x) (t * P θ * (u2 θ - u1 θ)) θ := by
      have h := hP_d.const_sub 1
      rw [neg_neg] at h; exact h
    have hq := hA_d.div hden_d (hden_pos θ hθ).ne'
    have hnum_eq :
        t * (u2 θ - u1 θ) * (u1 θ + u2 θ) * (1 - P θ) - A θ * (t * P θ * (u2 θ - u1 θ)) =
        t * (u2 θ - u1 θ) * ((1 - P θ) * (u1 θ + u2 θ) - A θ * P θ) := by ring
    rw [hnum_eq] at hq
    exact hq
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun θ hθ => (hderiv θ hθ).continuousAt.continuousWithinAt
    · exact fun θ hθ => (hderiv θ (interior_subset hθ)).differentiableAt.differentiableWithinAt
    · intro θ hθ
      have hθc := interior_subset hθ
      rw [(hderiv θ hθc).deriv]
      apply div_nonneg _ (sq_nonneg _)
      have h1p : 0 < 1 + (a - θ) * t := by nlinarith [hθc.2]
      have h2p : 0 < 1 + (b + θ) * t := by nlinarith [hθc.1]
      have hle_ab : b + θ ≤ a - θ := by linarith [hθc.2]
      have hu1_pos : 0 < u1 θ := div_pos zero_lt_one h1p
      have hu1_le : u1 θ ≤ 1 := div_le_one_of_le₀ (by nlinarith [hθc.2]) h1p.le
      have hu2_pos : 0 < u2 θ := div_pos zero_lt_one h2p
      have hu2_le : u2 θ ≤ 1 := div_le_one_of_le₀ (by nlinarith [hθc.1]) h2p.le
      have hu_diff : 0 ≤ u2 θ - u1 θ := by
        rw [sub_nonneg]
        exact one_div_le_one_div_of_le h2p (by nlinarith)
      have hso : 0 ≤ (1 - P θ) * (u1 θ + u2 θ) - A θ * P θ := by
        have hid : (1 - P θ) * (u1 θ + u2 θ) - A θ * P θ =
            u1 θ * (1 - u2 θ) + u2 θ * (1 - u1 θ) + u1 θ * u2 θ * (1 - Q') +
            u1 θ * u2 θ * ((1 - Q') - Q' * B) := by
          simp only [P, A]; ring
        rw [hid]
        have h1' : 0 ≤ u1 θ * (1 - u2 θ) := mul_nonneg hu1_pos.le (sub_nonneg.mpr hu2_le)
        have h2' : 0 ≤ u2 θ * (1 - u1 θ) := mul_nonneg hu2_pos.le (sub_nonneg.mpr hu1_le)
        have h3' : 0 ≤ u1 θ * u2 θ * (1 - Q') := mul_nonneg (mul_nonneg hu1_pos.le hu2_pos.le) (sub_nonneg.mpr hQ'1)
        have h4' : 0 ≤ u1 θ * u2 θ * ((1 - Q') - Q' * B) :=
          mul_nonneg (mul_nonneg hu1_pos.le hu2_pos.le) (sub_nonneg.mpr htel)
        linarith
      exact mul_nonneg (mul_nonneg ht.le hu_diff) hso
  exact hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one

/-- The sharp worst-case `s_1 = 9` profile `(9, bal_4(d - 9))` for `K_{5,b}`. -/
def s1NineProfile (d : ℕ) : Fin 5 → ℕ :=
  let q := (d - 9) / 4
  let r := (d - 9) % 4
  fun i =>
    if i.val = 0 then 9
    else if i.val - 1 < r then q + 1 else q

/-- Among all `5`-profiles `s` with `s 0 = 9` and `∑ s_i ≤ d` (`d ≥ 9`),
the profile `(9, bal_4(d - 9))` maximizes `occR` pointwise for ALL `t > 0`. -/
theorem occR_le_s1NineProfile {d : ℕ} (hd : 9 ≤ d) (s : Fin 5 → ℕ)
    (hs0 : s 0 = 9) (hsum : ∑ i, s i ≤ d)
    {t : ℝ} (ht : 0 < t) :
    occR (fun i => (s i : ℝ)) t ≤ occR (fun i => (s1NineProfile d i : ℝ)) t := by
  -- Step 1: Pad `s 1` up by `d - ∑ s` so `∑ s_pad = d` and `s_pad 0 = 9`.
  let slack := d - ∑ i, s i
  let sPad : Fin 5 → ℕ := Function.update s 1 (s 1 + slack)
  have hle_pad : occR (fun i => (s i : ℝ)) t ≤ occR (fun i => (sPad i : ℝ)) t := by
    refine occR_mono_coord (fun i => (s i : ℝ)) (fun i => (sPad i : ℝ)) t
      (fun i => Nat.cast_nonneg _) ?_ ⟨0, by simp [hs0]⟩ ht
    intro i; dsimp [sPad]
    by_cases h : i = 1
    · subst h; simp only [Function.update_self]; exact_mod_cast Nat.le_add_right _ _
    · simp [h]
  have hsPad0 : sPad 0 = 9 := by simp [sPad, hs0]
  have hsPad_sum : ∑ i, sPad i = d := by
    have h1 := Finset.add_sum_erase univ s (mem_univ (1 : Fin 5))
    have h2 := Finset.add_sum_erase univ sPad (mem_univ (1 : Fin 5))
    have hrest : ∑ i ∈ univ.erase 1, sPad i = ∑ i ∈ univ.erase 1, s i :=
      Finset.sum_congr rfl fun i hi => by simp [sPad, (mem_erase.mp hi).1]
    have hs1 : sPad 1 = s 1 + slack := by simp [sPad]
    omega
  -- Step 2: Strong induction on potential `Φ(a) = ∑_{i=1..4} (a i)^2` using Robin-Hood transfers.
  have hbal : ∀ (φ : ℕ) (a : Fin 5 → ℕ),
      a 0 = 9 → ∑ i, a i = d → (∑ i : Fin 4, (a i.succ) ^ 2) = φ →
      occR (fun i => (a i : ℝ)) t ≤ occR (fun i => (s1NineProfile d i : ℝ)) t := by
    intro φ
    induction φ using Nat.strong_induction_on with
    | h φ ih =>
      intro a ha0 hasum hφ
      by_cases hex : ∃ i j : Fin 4, a j.succ + 2 ≤ a i.succ
      · rcases hex with ⟨i, j, hgap⟩
        have hij : i ≠ j := by intro e; subst e; omega
        have hij' : i.succ ≠ j.succ := fun e => hij (Fin.succ_injective 4 e)
        let a' : Fin 5 → ℕ := Function.update (Function.update a i.succ (a i.succ - 1)) j.succ (a j.succ + 1)
        have hstep : occR (fun l => (a l : ℝ)) t ≤ occR (fun l => (a' l : ℝ)) t := by
          have htr := occR_robin_hood_transfer (fun l => (a l : ℝ)) i.succ j.succ t hij'
            (fun l => Nat.cast_nonneg _) (by exact_mod_cast hgap) ht
          have heq_fn : (fun l => (a' l : ℝ)) =
              Function.update (Function.update (fun l => (a l : ℝ)) i.succ ((a i.succ : ℝ) - 1))
                j.succ ((a j.succ : ℝ) + 1) := by
            ext l; dsimp [a']
            by_cases hlj : l = j.succ
            · subst hlj; simp
            · simp only [Function.update_of_ne hlj]
              by_cases hli : l = i.succ
              · subst hli; simp; rw [Nat.cast_sub (by omega)]; simp
              · simp [hli]
          rwa [heq_fn]
        have ha'0 : a' 0 = 9 := by
          simp [a', (Fin.succ_ne_zero _).symm, ha0]
        have ha'_sum : ∑ l, a' l = d := by
          have h1 := Finset.add_sum_erase univ a (mem_univ i.succ)
          have h2 := Finset.add_sum_erase univ a' (mem_univ i.succ)
          have hjm : j.succ ∈ univ.erase i.succ := mem_erase.mpr ⟨hij'.symm, mem_univ _⟩
          have h1' := Finset.add_sum_erase (univ.erase i.succ) a hjm
          have h2' := Finset.add_sum_erase (univ.erase i.succ) a' hjm
          have hr : ∑ l ∈ (univ.erase i.succ).erase j.succ, a' l =
              ∑ l ∈ (univ.erase i.succ).erase j.succ, a l :=
            Finset.sum_congr rfl fun l hl => by
              have hlj : l ≠ j.succ := (mem_erase.mp hl).1
              have hli : l ≠ i.succ := (mem_erase.mp (mem_erase.mp hl).2).1
              simp [a', hlj, hli]
          have hai : a' i.succ = a i.succ - 1 := by simp [a', hij']
          have haj : a' j.succ = a j.succ + 1 := by simp [a']
          have hsub_add : a i.succ - 1 + (a j.succ + 1) = a i.succ + a j.succ := by omega
          calc ∑ l, a' l
              = a' i.succ + (a' j.succ + ∑ l ∈ (univ.erase i.succ).erase j.succ, a' l) := by rw [← h2, ← h2']
            _ = (a i.succ - 1) + ((a j.succ + 1) + ∑ l ∈ (univ.erase i.succ).erase j.succ, a l) := by rw [hai, haj, hr]
            _ = a i.succ + (a j.succ + ∑ l ∈ (univ.erase i.succ).erase j.succ, a l) := by omega
            _ = ∑ l, a l := by rw [h1', h1]
            _ = d := hasum
        have hφ_lt : ∑ l : Fin 4, (a' l.succ) ^ 2 < φ := by
          have h1 := Finset.add_sum_erase univ (fun l : Fin 4 => (a l.succ) ^ 2) (mem_univ i)
          have h2 := Finset.add_sum_erase univ (fun l : Fin 4 => (a' l.succ) ^ 2) (mem_univ i)
          have hjm : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
          have h1' := Finset.add_sum_erase (univ.erase i) (fun l : Fin 4 => (a l.succ) ^ 2) hjm
          have h2' := Finset.add_sum_erase (univ.erase i) (fun l : Fin 4 => (a' l.succ) ^ 2) hjm
          have hr : ∑ l ∈ (univ.erase i).erase j, (a' l.succ) ^ 2 =
              ∑ l ∈ (univ.erase i).erase j, (a l.succ) ^ 2 :=
            Finset.sum_congr rfl fun l hl => by
              have hlj : l ≠ j := (mem_erase.mp hl).1
              have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
              simp [a', Fin.succ_injective 4 |>.ne hlj, Fin.succ_injective 4 |>.ne hli]
          have hai : a' i.succ = a i.succ - 1 := by simp [a', hij']
          have haj : a' j.succ = a j.succ + 1 := by simp [a']
          have hsq : (a i.succ - 1) ^ 2 + (a j.succ + 1) ^ 2 < (a i.succ) ^ 2 + (a j.succ) ^ 2 := by
            zify [show 1 ≤ a i.succ by omega]; nlinarith
          have h2'' : a i.succ ^ 2 + a j.succ ^ 2 + ∑ l ∈ (univ.erase i).erase j, a l.succ ^ 2 = φ := by omega
          have h2''' : (a i.succ - 1) ^ 2 + (a j.succ + 1) ^ 2 + ∑ l ∈ (univ.erase i).erase j, a l.succ ^ 2 =
              ∑ l : Fin 4, (a' l.succ) ^ 2 := by
            rw [hai] at h2; rw [haj] at h2'; rw [← h2, ← h2', hr]; ring
          omega
        exact hstep.trans (ih _ hφ_lt a' ha'0 ha'_sum rfl)
      · -- All pairs `i, j : Fin 4` differ by at most 1 ⇒ multiset of `(a 1, a 2, a 3, a 4)`
        -- equals multiset of `bal_4(d - 9)` ⇒ there exists `e : Equiv.Perm (Fin 5)` with `a ∘ e = s1NineProfile d`.
        push Not at hex
        let q := (d - 9) / 4
        let r := (d - 9) % 4
        have hsum4 : ∑ i : Fin 4, a i.succ = d - 9 := by
          have := Fin.sum_univ_succ a; rw [ha0, hasum] at this; omega
        have hbounds : ∀ i : Fin 4, a i.succ = q ∨ a i.succ = q + 1 := by
          intro i
          have hmn : ∀ j : Fin 4, a j.succ ≤ a i.succ + 1 := fun j => by have := hex j i; omega
          have hmx : ∀ j : Fin 4, a i.succ ≤ a j.succ + 1 := fun j => by have := hex i j; omega
          have hsum_lb : 4 * a i.succ ≤ (∑ j : Fin 4, a j.succ) + 3 := by
            have := Finset.sum_le_sum (s := univ.erase i) fun j _ => hmx j
            have he1 := Finset.add_sum_erase univ (fun j : Fin 4 => a j.succ) (mem_univ i)
            have hc : (univ.erase i).card = 3 := by rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
            simp only [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, mul_one] at this
            omega
          have hsum_ub' : ∑ j : Fin 4, a j.succ ≤ 4 * a i.succ + 3 := by
            have := Finset.sum_le_sum (s := univ.erase i) fun j _ => hmn j
            have he1 := Finset.add_sum_erase univ (fun j : Fin 4 => a j.succ) (mem_univ i)
            have hc : (univ.erase i).card = 3 := by rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
            simp only [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, mul_one] at this
            omega
          omega
        let big := univ.filter (fun i : Fin 4 => a i.succ = q + 1)
        let small := univ.filter (fun i : Fin 4 => a i.succ = q)
        have hdisj_bs : Disjoint big small := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hunion_bs : big ∪ small = univ := by
          ext i; simp only [mem_union, big, small, mem_filter, mem_univ, true_and, iff_true]
          exact (hbounds i).symm
        have hcards : big.card + small.card = 4 := by
          rw [← Finset.card_union_of_disjoint hdisj_bs, hunion_bs, Finset.card_univ, Fintype.card_fin]
        have hbig_card : big.card = r := by
          have hs := (Finset.sum_union hdisj_bs (f := fun i : Fin 4 => a i.succ)).symm
          rw [hunion_bs, hsum4] at hs
          have h1 : ∑ i ∈ big, a i.succ = big.card * (q + 1) := by
            rw [Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
          have h2 : ∑ i ∈ small, a i.succ = small.card * q := by
            rw [Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
          have hqr : d - 9 = 4 * q + r := by omega
          have hr_lt : r < 4 := Nat.mod_lt _ (by decide)
          nlinarith
        let bigT := univ.filter (fun i : Fin 4 => i.val < r)
        let smallT := univ.filter (fun i : Fin 4 => r ≤ i.val)
        have hbigT_card : bigT.card = r := by
          have hr_lt : r < 4 := Nat.mod_lt _ (by decide)
          have hfin : ∀ m : ℕ, m < 4 → (univ.filter (fun i : Fin 4 => i.val < m)).card = m := by
            intro m hm; interval_cases m <;> decide
          exact hfin r hr_lt
        have hdisjT : Disjoint bigT smallT := Finset.disjoint_left.mpr fun i h1 h2 => by
          have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
        have hsmallT_card : smallT.card = small.card := by
          have hun : bigT ∪ smallT = univ := by
            ext i; simp only [mem_union, bigT, smallT, mem_filter, mem_univ, true_and, iff_true]; omega
          have hc := Finset.card_union_of_disjoint hdisjT
          rw [hun, Finset.card_univ, Fintype.card_fin, hbigT_card] at hc; omega
        let eBig : bigT ≃ big := Fintype.equivOfCardEq (by simp [hbigT_card, hbig_card])
        let eSmall : smallT ≃ small := Fintype.equivOfCardEq (by simp [hsmallT_card])
        let f4 : Fin 4 → Fin 4 := fun i =>
          if h : i.val < r then (eBig ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).val
          else (eSmall ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt h⟩⟩).val
        have hf4_inj : Function.Injective f4 := by
          intro i j hij
          dsimp [f4] at hij
          by_cases hi : i.val < r <;> by_cases hj : j.val < r
          · simp only [dif_pos hi, dif_pos hj] at hij
            have := eBig.injective (Subtype.ext hij); exact congrArg Subtype.val this
          · simp only [dif_pos hi, dif_neg hj] at hij
            have h1 := (eBig ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).property
            have h2 := (eSmall ⟨j, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hj⟩⟩).property
            exact (Finset.disjoint_left.mp hdisj_bs h1 (hij ▸ h2)).elim
          · simp only [dif_neg hi, dif_pos hj] at hij
            have h1 := (eSmall ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hi⟩⟩).property
            have h2 := (eBig ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).property
            exact (Finset.disjoint_left.mp hdisj_bs h2 (hij.symm ▸ h1)).elim
          · simp only [dif_neg hi, dif_neg hj] at hij
            have := eSmall.injective (Subtype.ext hij); exact congrArg Subtype.val this
        let e4 : Equiv.Perm (Fin 4) := Equiv.ofBijective f4 (Finite.injective_iff_bijective.mp hf4_inj)
        let e5 : Equiv.Perm (Fin 5) :=
          Equiv.ofBijective
            (fun i => Fin.cases 0 (fun j => (e4 j).succ) i)
            (Finite.injective_iff_bijective.mp fun i j hij => by
              cases i using Fin.cases with
              | zero =>
                cases j using Fin.cases with
                | zero => rfl
                | succ j' =>
                  simp only [Fin.cases_zero, Fin.cases_succ] at hij
                  exact absurd hij.symm (Fin.succ_ne_zero _)
              | succ i' =>
                cases j using Fin.cases with
                | zero =>
                  simp only [Fin.cases_zero, Fin.cases_succ] at hij
                  exact absurd hij (Fin.succ_ne_zero _)
                | succ j' =>
                  simp only [Fin.cases_succ] at hij
                  exact congrArg Fin.succ (e4.injective (Fin.succ_injective 4 hij)))
        have hcomp : (fun i => (a i : ℝ)) ∘ e5 = (fun i => (s1NineProfile d i : ℝ)) := by
          ext i
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [e5, s1NineProfile, ha0]
          · simp only [Function.comp_apply, e5, Equiv.ofBijective_apply, Fin.cases_succ, s1NineProfile,
              Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            by_cases hj : j.val < r
            · have hval : a (e4 j).succ = q + 1 := by
                have hm : e4 j ∈ big := by
                  change f4 j ∈ big; dsimp [f4]; rw [dif_pos hj]; exact (eBig _).property
                exact (mem_filter.mp hm).2
              exact_mod_cast (by simpa [hj] using hval : a (e4 j).succ = if j.val < r then q + 1 else q)
            · have hval : a (e4 j).succ = q := by
                have hm : e4 j ∈ small := by
                  change f4 j ∈ small; dsimp [f4]; rw [dif_neg hj]; exact (eSmall _).property
                exact (mem_filter.mp hm).2
              exact_mod_cast (by simpa [hj] using hval : a (e4 j).succ = if j.val < r then q + 1 else q)
        rw [← hcomp, occR_comp_equiv]
  exact hle_pad.trans (hbal _ sPad hsPad0 hsPad_sum rfl)

/-- `occF s d` is antitone on `[0, ∞)` whenever `s_i ≥ 0` and `d ≥ 0`. -/
theorem occF_antitone {k : ℕ} (s : Fin k → ℝ) (d : ℝ)
    (hs0 : ∀ i, 0 ≤ s i) (hpos : ∃ i, 0 < s i) (hd : 0 ≤ d) :
    AntitoneOn (occF s d) (Set.Ici 0) := by
  intro t1 ht1 t2 ht2 hle
  have ht1' : 0 ≤ t1 := ht1
  have ht2' : 0 ≤ t2 := ht2
  by_cases h1 : t1 = 0
  · subst h1
    simp only [occF, ↓reduceIte]
    by_cases h2 : t2 = 0
    · simp [h2]
    · have ht2p : 0 < t2 := lt_of_le_of_ne ht2' (Ne.symm h2)
      simp only [h2, ↓reduceIte]
      have hQ : 1 < occQ s t2 := occQ_gt_one s t2 hs0 hpos ht2p
      have hL : 0 < occL s t2 := occL_pos s t2 hs0 hpos ht2'
      have hden1 : 0 ≤ d * (1 - 1 / occQ s t2) / occL s t2 :=
        div_nonneg (mul_nonneg hd (by rw [sub_nonneg, div_le_one (by linarith)]; linarith)) hL.le
      exact div_le_one_of_le₀ (by linarith) (by linarith)
  · have ht1p : 0 < t1 := lt_of_le_of_ne ht1' (Ne.symm h1)
    have ht2p : 0 < t2 := lt_of_lt_of_le ht1p hle
    have h2 : t2 ≠ 0 := ht2p.ne'
    simp only [occF, h1, h2, ↓reduceIte]
    have hQ1 : 1 < occQ s t1 := occQ_gt_one s t1 hs0 hpos ht1p
    have hQ2 : 1 < occQ s t2 := occQ_gt_one s t2 hs0 hpos ht2p
    have hQ_le : occQ s t1 ≤ occQ s t2 :=
      Finset.prod_le_prod (fun i _ => by nlinarith [hs0 i]) (fun i _ => by nlinarith [hs0 i])
    have hL1 : 0 < occL s t1 := occL_pos s t1 hs0 hpos ht1'
    have hL2 : 0 < occL s t2 := occL_pos s t2 hs0 hpos ht2'
    have hL_le : occL s t2 ≤ occL s t1 :=
      Finset.sum_le_sum fun i _ =>
        div_le_div_of_nonneg_left (hs0 i) (by nlinarith [hs0 i]) (by nlinarith [hs0 i])
    have hnum_le : 1 - 1 / occQ s t1 ≤ 1 - 1 / occQ s t2 := by
      have := one_div_le_one_div_of_le (by linarith) hQ_le
      linarith
    have hnum1_nn : 0 ≤ 1 - 1 / occQ s t1 := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hfrac_le :
        d * (1 - 1 / occQ s t1) / occL s t1 ≤ d * (1 - 1 / occQ s t2) / occL s t2 := by
      calc d * (1 - 1 / occQ s t1) / occL s t1
          ≤ d * (1 - 1 / occQ s t2) / occL s t1 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le hd) hL1.le
        _ ≤ d * (1 - 1 / occQ s t2) / occL s t2 :=
            div_le_div_of_nonneg_left (mul_nonneg hd (hnum1_nn.trans hnum_le)) hL2 hL_le
    have hden1_pos : 0 < d * (1 - 1 / occQ s t1) / occL s t1 + (1 + t1) := by
      have := div_nonneg (mul_nonneg hd hnum1_nn) hL1.le
      linarith
    exact one_div_le_one_div_of_le hden1_pos (by linarith)

/-! ### Section 3: Downset Conditional Average Lemma & Clique-Cover Occupancy -/

/-- Bernoulli product weight `w_p(S) = (∏_{i ∈ S} p_i) * (∏_{i ∉ S} (1 - p_i))`. -/
noncomputable def bernoulliWeight {k : ℕ} (p : Fin k → ℝ) (S : Finset (Fin k)) : ℝ :=
  (∏ i ∈ S, p i) * (∏ i ∈ univ \ S, (1 - p i))

private lemma bernoulliWeight_nonneg {k : ℕ} (p : Fin k → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1) (S : Finset (Fin k)) :
    0 ≤ bernoulliWeight p S :=
  mul_nonneg (Finset.prod_nonneg fun i _ => h0 i)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h1 i))

private lemma sum_bernoulliWeight {k : ℕ} (p : Fin k → ℝ) :
    ∑ S : Finset (Fin k), bernoulliWeight p S = 1 := by
  induction k with
  | zero =>
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim S ∅
    rw [huniv]; simp [bernoulliWeight]
  | succ k ih =>
    let p' : Fin k → ℝ := fun i => p i.castSucc
    have hsplit : ∑ S : Finset (Fin (k + 1)), bernoulliWeight p S =
        (1 - p (Fin.last k)) * ∑ T : Finset (Fin k), bernoulliWeight p' T +
        p (Fin.last k) * ∑ T : Finset (Fin k), bernoulliWeight p' T := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (k + 1))))
        (fun S => Fin.last k ∈ S) (bernoulliWeight p)).symm
      rw [hpart, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
          ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro S1 hS1 S2 hS2 heq
          ext x
          refine Fin.lastCases ?_ ?_ x
          · have h1 : Fin.last k ∉ S1 := (mem_filter.mp hS1).2
            have h2 : Fin.last k ∉ S2 := (mem_filter.mp hS2).2
            simp [h1, h2]
          · intro i
            have := Finset.ext_iff.mp heq i
            simpa using this
        · intro T _
          refine ⟨T.image Fin.castSucc, ?_, ?_⟩
          · simp only [mem_filter, mem_univ, true_and, mem_image, not_exists, not_and]
            intro i _; exact Fin.castSucc_ne_last i
          · ext i; simp [Fin.castSucc_injective k |>.eq_iff]
        · intro S hS
          have hnot : Fin.last k ∉ S := (mem_filter.mp hS).2
          have hS_eq : S = (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp [hnot]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc =
              insert (Fin.last k) ((univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff, Fin.castSucc_ne_last]) x
          rw [hsdiff, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p']; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
          ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro S1 hS1 S2 hS2 heq
          ext x
          refine Fin.lastCases ?_ ?_ x
          · have h1 : Fin.last k ∈ S1 := (mem_filter.mp hS1).2
            have h2 : Fin.last k ∈ S2 := (mem_filter.mp hS2).2
            simp [h1, h2]
          · intro i
            have := Finset.ext_iff.mp heq i
            simpa using this
        · intro T _
          refine ⟨insert (Fin.last k) (T.image Fin.castSucc), ?_, ?_⟩
          · simp
          · ext i; simp [Fin.castSucc_injective k |>.eq_iff]
        · intro S hS
          have hmem : Fin.last k ∈ S := (mem_filter.mp hS).2
          have hS_eq : S = insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp [hmem]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) =
              (univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff]) x
          rw [hsdiff, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p']; ring
    rw [hsplit, ih p']; ring

private lemma sum_card_bernoulliWeight {k : ℕ} (p : Fin k → ℝ) :
    ∑ S : Finset (Fin k), (S.card : ℝ) * bernoulliWeight p S = ∑ i : Fin k, p i := by
  induction k with
  | zero =>
    have huniv : (univ : Finset (Finset (Fin 0))) = {∅} := by
      ext S; simp only [mem_univ, mem_singleton, true_iff]; exact Subsingleton.elim S ∅
    rw [huniv]; simp
  | succ k ih =>
    let p' : Fin k → ℝ := fun i => p i.castSucc
    have hsplit : ∑ S : Finset (Fin (k + 1)), (S.card : ℝ) * bernoulliWeight p S =
        (1 - p (Fin.last k)) * ∑ T : Finset (Fin k), (T.card : ℝ) * bernoulliWeight p' T +
        p (Fin.last k) * ∑ T : Finset (Fin k), ((T.card : ℝ) + 1) * bernoulliWeight p' T := by
      have hpart := (Finset.sum_filter_add_sum_filter_not (univ : Finset (Finset (Fin (k + 1))))
        (fun S => Fin.last k ∈ S) (fun S => (S.card : ℝ) * bernoulliWeight p S)).symm
      rw [hpart, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
          (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro S1 hS1 S2 hS2 heq; ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T _
          exact ⟨T.image Fin.castSucc, by simp [Fin.castSucc_ne_last], by ext i; simp [Fin.castSucc_injective k |>.eq_iff]⟩
        · intro S hS
          have hnot : Fin.last k ∉ S := (mem_filter.mp hS).2
          have hS_eq : S = (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp [hnot]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective k),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc =
              insert (Fin.last k) ((univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff, Fin.castSucc_ne_last]) x
          rw [hsdiff, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p']; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn)
          (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro S1 hS1 S2 hS2 heq; ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T _
          exact ⟨insert (Fin.last k) (T.image Fin.castSucc), by simp, by ext i; simp [Fin.castSucc_injective k |>.eq_iff]⟩
        · intro S hS
          have hmem : Fin.last k ∈ S := (mem_filter.mp hS).2
          have hS_eq : S = insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp [hmem]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
              Finset.card_image_of_injective _ (Fin.castSucc_injective k),
              Nat.cast_add, Nat.cast_one,
              Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) =
              (univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff]) x
          rw [hsdiff, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p']; ring
    rw [hsplit]
    have hadd : ∑ T : Finset (Fin k), ((T.card : ℝ) + 1) * bernoulliWeight p' T =
        (∑ T : Finset (Fin k), (T.card : ℝ) * bernoulliWeight p' T) +
        ∑ T : Finset (Fin k), bernoulliWeight p' T := by
      simp_rw [add_mul, one_mul]; exact Finset.sum_add_distrib
    rw [hadd, ih p', sum_bernoulliWeight p', Fin.sum_univ_castSucc]
    simp only [p']; ring

/-- Upset dual form of the Boolean conditional average lemma (5-line induction + telescoping):
for any upset `U` with `∅ ∉ U`, `(∑ p_i) * W_U ≤ (1 - ∏ (1 - p_i)) * M_U`. -/
theorem upset_cond_avg_bool {k : ℕ} (p : Fin k → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (U : Finset (Finset (Fin k)))
    (hup : ∀ S ∈ U, ∀ T, S ⊆ T → T ∈ U)
    (hne : ∅ ∉ U) :
    (∑ i, p i) * (∑ S ∈ U, bernoulliWeight p S) ≤
    (1 - ∏ i, (1 - p i)) * (∑ S ∈ U, (S.card : ℝ) * bernoulliWeight p S) := by
  induction k with
  | zero =>
    have hU : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro S hS
      have : S = ∅ := Subsingleton.elim S ∅
      exact hne (this ▸ hS)
    simp [hU]
  | succ k ih =>
    let p' : Fin k → ℝ := fun i => p i.castSucc
    let q : ℝ := p (Fin.last k)
    let u : ℝ := 1 - q
    let P' : ℝ := ∏ i : Fin k, (1 - p' i)
    let A' : ℝ := ∑ i : Fin k, p' i
    let U0 : Finset (Finset (Fin k)) := univ.filter (fun T => T.image Fin.castSucc ∈ U)
    let U1 : Finset (Finset (Fin k)) := univ.filter (fun T => insert (Fin.last k) (T.image Fin.castSucc) ∈ U)
    let W0 := ∑ T ∈ U0, bernoulliWeight p' T
    let M0 := ∑ T ∈ U0, (T.card : ℝ) * bernoulliWeight p' T
    let W1 := ∑ T ∈ U1, bernoulliWeight p' T
    let M1 := ∑ T ∈ U1, (T.card : ℝ) * bernoulliWeight p' T
    have hW_split : ∑ S ∈ U, bernoulliWeight p S = u * W0 + q * W1 := by
      have hpart := (Finset.sum_filter_add_sum_filter_not U (fun S => Fin.last k ∈ S) (bernoulliWeight p)).symm
      rw [hpart, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn) ?_ ?_ ?_ ?_
        · intro S hS
          have hmem := (mem_filter.mp hS).1
          have hnot := (mem_filter.mp hS).2
          have hS_eq : (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc = S := by
            ext x; refine Fin.lastCases (by simp [hnot]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          exact mem_filter.mpr ⟨mem_univ _, hS_eq.symm ▸ hmem⟩
        · intro S1 hS1 S2 hS2 heq; ext x
          refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T hT
          refine ⟨T.image Fin.castSucc, mem_filter.mpr ⟨(mem_filter.mp hT).2, by simp [Fin.castSucc_ne_last]⟩, ?_⟩
          ext i; simp [Fin.castSucc_injective k |>.eq_iff]
        · intro S hS
          have hnot : Fin.last k ∉ S := (mem_filter.mp hS).2
          have hS_eq : S = (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp [hnot]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc =
              insert (Fin.last k) ((univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff, Fin.castSucc_ne_last]) x
          rw [hsdiff, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p', u, q]; ring
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn) ?_ ?_ ?_ ?_
        · intro S hS
          have hmem := (mem_filter.mp hS).1
          have hl := (mem_filter.mp hS).2
          have hS_eq : insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) = S := by
            ext x; refine Fin.lastCases (by simp [hl]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          exact mem_filter.mpr ⟨mem_univ _, hS_eq.symm ▸ hmem⟩
        · intro S1 hS1 S2 hS2 heq; ext x
          refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T hT
          refine ⟨insert (Fin.last k) (T.image Fin.castSucc), mem_filter.mpr ⟨(mem_filter.mp hT).2, by simp⟩, ?_⟩
          ext i; simp [Fin.castSucc_injective k |>.eq_iff]
        · intro S hS
          have hl : Fin.last k ∈ S := (mem_filter.mp hS).2
          have hS_eq : S = insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp [hl]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) =
              (univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff]) x
          rw [hsdiff, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p', q]; ring
    have hM_split : ∑ S ∈ U, (S.card : ℝ) * bernoulliWeight p S = u * M0 + q * (W1 + M1) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not U (fun S => Fin.last k ∈ S)
        (fun S => (S.card : ℝ) * bernoulliWeight p S)).symm
      rw [hpart, add_comm]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn) ?_ ?_ ?_ ?_
        · intro S hS
          have hS_eq : (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc = S := by
            ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS).2]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          exact mem_filter.mpr ⟨mem_univ _, hS_eq.symm ▸ (mem_filter.mp hS).1⟩
        · intro S1 hS1 S2 hS2 heq; ext x
          refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T hT
          exact ⟨T.image Fin.castSucc, mem_filter.mpr ⟨(mem_filter.mp hT).2, by simp [Fin.castSucc_ne_last]⟩,
            by ext i; simp [Fin.castSucc_injective k |>.eq_iff]⟩
        · intro S hS
          have hS_eq : S = (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS).2]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.card_image_of_injective _ (Fin.castSucc_injective k),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ (S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc =
              insert (Fin.last k) ((univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff, Fin.castSucc_ne_last]) x
          rw [hsdiff, Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p', u, q]; ring
      · have hw1m1 : W1 + M1 = ∑ T ∈ U1, ((T.card : ℝ) + 1) * bernoulliWeight p' T := by
          dsimp [W1, M1]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun T _ => by ring
        rw [hw1m1, Finset.mul_sum]
        refine Finset.sum_bij (fun S _ => S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn) ?_ ?_ ?_ ?_
        · intro S hS
          have hS_eq : insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) = S := by
            ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS).2]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          exact mem_filter.mpr ⟨mem_univ _, hS_eq.symm ▸ (mem_filter.mp hS).1⟩
        · intro S1 hS1 S2 hS2 heq; ext x
          refine Fin.lastCases (by simp [(mem_filter.mp hS1).2, (mem_filter.mp hS2).2])
            (fun i => by simpa using Finset.ext_iff.mp heq i) x
        · intro T hT
          exact ⟨insert (Fin.last k) (T.image Fin.castSucc), mem_filter.mpr ⟨(mem_filter.mp hT).2, by simp⟩,
            by ext i; simp [Fin.castSucc_injective k |>.eq_iff]⟩
        · intro S hS
          have hS_eq : S = insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) := by
            ext x; refine Fin.lastCases (by simp [(mem_filter.mp hS).2]) (fun i => by simp [Fin.castSucc_injective k |>.eq_iff]) x
          dsimp only [bernoulliWeight]
          conv_lhs => rw [hS_eq]
          rw [Finset.card_insert_of_notMem (by simp [Fin.castSucc_ne_last]),
              Finset.card_image_of_injective _ (Fin.castSucc_injective k),
              Nat.cast_add, Nat.cast_one,
              Finset.prod_insert (by simp [Fin.castSucc_ne_last]),
              Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          have hsdiff : univ \ insert (Fin.last k) ((S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc) =
              (univ \ S.preimage Fin.castSucc (Fin.castSucc_injective k).injOn).image Fin.castSucc := by
            ext x; refine Fin.lastCases (by simp) (fun i => by simp [Fin.castSucc_ne_last, Fin.castSucc_injective k |>.eq_iff]) x
          rw [hsdiff, Finset.prod_image (fun a _ b _ h => Fin.castSucc_injective k h)]
          simp only [p', q]; ring
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc, hW_split, hM_split]
    have hq0 : 0 ≤ q := h0 _
    have hu0 : 0 ≤ u := sub_nonneg.mpr (h1 _)
    have hqu : q + u = 1 := by dsimp [u]; ring
    have hp'0 : ∀ i, 0 ≤ p' i := fun i => h0 _
    have hp'1 : ∀ i, p' i ≤ 1 := fun i => h1 _
    have hP'0 : 0 ≤ P' := Finset.prod_nonneg fun i _ => sub_nonneg.mpr (hp'1 i)
    have hP'1 : P' ≤ 1 := Finset.prod_le_one (fun i _ => sub_nonneg.mpr (hp'1 i)) (fun i _ => by linarith [hp'0 i])
    have hU0_up : ∀ S ∈ U0, ∀ T, S ⊆ T → T ∈ U0 := fun S hS T hST =>
      mem_filter.mpr ⟨mem_univ _, hup _ (mem_filter.mp hS).2 _ (Finset.image_subset_image hST)⟩
    have hU0_ne : ∅ ∉ U0 := fun h => hne (by simpa using (mem_filter.mp h).2)
    have hIH0 : A' * W0 ≤ (1 - P') * M0 := ih p' hp'0 hp'1 U0 hU0_up hU0_ne
    have hM0_ge_W0 : W0 ≤ M0 := Finset.sum_le_sum fun T hT => by
      have hcard : 1 ≤ T.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr fun e => hU0_ne (e ▸ hT))
      have hw0 := bernoulliWeight_nonneg p' hp'0 hp'1 T
      have hc1 : (1 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast hcard
      nlinarith
    have hM1_nn : 0 ≤ M1 := Finset.sum_nonneg fun T _ =>
      mul_nonneg (Nat.cast_nonneg _) (bernoulliWeight_nonneg p' hp'0 hp'1 T)
    have hU0_sub_U1 : U0 ⊆ U1 := fun T hT =>
      mem_filter.mpr ⟨mem_univ _, hup _ (mem_filter.mp hT).2 _ (Finset.subset_insert _ _)⟩
    have hW0_le_W1 : W0 ≤ W1 :=
      Finset.sum_le_sum_of_subset_of_nonneg hU0_sub_U1 (fun T _ _ => bernoulliWeight_nonneg p' hp'0 hp'1 T)
    by_cases hU1_empty : ∅ ∈ U1
    · -- Case 2: ∅ ∈ U1 ⇒ U1 = univ ⇒ W1 = 1, M1 = A'
      have hU1_eq : U1 = univ := by
        ext T; simp only [mem_univ, iff_true]
        exact mem_filter.mpr ⟨mem_univ _, hup _ (mem_filter.mp hU1_empty).2 _ (Finset.insert_subset_insert _ (Finset.empty_subset _))⟩
      have hW1 : W1 = 1 := by simp [W1, hU1_eq, sum_bernoulliWeight]
      have hM1 : M1 = A' := by simp [M1, hU1_eq, sum_card_bernoulliWeight, A']
      rw [hW1, hM1]
      have htel : P' * A' ≤ 1 - P' := by
        have h := telescoping_prod_sum_le (fun i => 1 - p' i)
          (fun i => sub_nonneg.mpr (hp'1 i)) (fun i => by linarith [hp'0 i])
        simpa [P', A'] using h
      have hW0_le : W0 ≤ 1 - P' := by
        have hsum_all := sum_bernoulliWeight p'
        have hsub : U0 ⊆ univ.erase ∅ := fun T hT => mem_erase.mpr ⟨fun e => hU0_ne (e ▸ hT), mem_univ T⟩
        calc W0 ≤ ∑ T ∈ univ.erase ∅, bernoulliWeight p' T :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun T _ _ => bernoulliWeight_nonneg p' hp'0 hp'1 T)
          _ = (∑ T : Finset (Fin k), bernoulliWeight p' T) - bernoulliWeight p' ∅ := by
              rw [Finset.sum_erase_eq_sub (mem_univ ∅)]
          _ = 1 - P' := by
              rw [hsum_all]
              have hP0 : bernoulliWeight p' ∅ = P' := by simp [bernoulliWeight, P']
              rw [hP0]
      have hP'A'_eq : 1 - P' - P' * A' ≥ 0 := by linarith
      -- Show `0 ≤ (1 - u * P') * (u * M0 + q * (1 + A')) - (A' + q) * (u * W0 + q)`
      change (A' + q) * (u * W0 + q * 1) ≤ (1 - P' * u) * (u * M0 + q * (1 + A'))
      have hI : 0 ≤ (1 - P') * M0 - A' * W0 + q * (P' * M0 - W0 + 1 - P' - P' * A') := by
        by_cases hP'eq : P' = 1
        · rw [hP'eq] at hW0_le hIH0 htel ⊢
          have hW00 : W0 = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun T _ => bernoulliWeight_nonneg p' hp'0 hp'1 T)
          have hA'0 : A' = 0 := le_antisymm (by linarith) (Finset.sum_nonneg fun i _ => hp'0 i)
          have hM00 : 0 ≤ M0 := Finset.sum_nonneg fun T _ => mul_nonneg (Nat.cast_nonneg _) (bernoulliWeight_nonneg p' hp'0 hp'1 T)
          nlinarith
        · have h1mP : 0 < 1 - P' := lt_of_le_of_ne (by linarith) (Ne.symm (sub_ne_zero.mpr (Ne.symm hP'eq)))
          have hmul : 0 ≤ (1 - P') * ((1 - P') * M0 - A' * W0 + q * (P' * M0 - W0 + 1 - P' - P' * A')) := by
            have hid : (1 - P') * ((1 - P') * M0 - A' * W0 + q * (P' * M0 - W0 + 1 - P' - P' * A')) =
                (1 - P' + q * P') * ((1 - P') * M0 - A' * W0) +
                q * (1 - P' - P' * A') * (1 - P' - W0) := by ring
            rw [hid]
            have h1' : 0 ≤ (1 - P' + q * P') * ((1 - P') * M0 - A' * W0) :=
              mul_nonneg (by nlinarith) (sub_nonneg.mpr hIH0)
            have h2' : 0 ≤ q * (1 - P' - P' * A') * (1 - P' - W0) :=
              mul_nonneg (mul_nonneg hq0 hP'A'_eq) (sub_nonneg.mpr hW0_le)
            linarith
          exact nonneg_of_mul_nonneg_right hmul h1mP
      have hdecomp : (1 - P' * u) * (u * M0 + q * (1 + A')) - (A' + q) * (u * W0 + q * 1) =
          u * ((1 - P') * M0 - A' * W0 + q * (P' * M0 - W0 + 1 - P' - P' * A')) := by
        have hq_eq : q = 1 - u := by linarith
        rw [hq_eq]; ring
      linarith [mul_nonneg hu0 hI]
    · -- Case 1: ∅ ∉ U1 ⇒ apply IH to both U0 and U1!
      have hU1_up : ∀ S ∈ U1, ∀ T, S ⊆ T → T ∈ U1 := fun S hS T hST =>
        mem_filter.mpr ⟨mem_univ _, hup _ (mem_filter.mp hS).2 _ (Finset.insert_subset_insert _ (Finset.image_subset_image hST))⟩
      have hIH1 : A' * W1 ≤ (1 - P') * M1 := ih p' hp'0 hp'1 U1 hU1_up hU1_empty
      change (A' + q) * (u * W0 + q * W1) ≤ (1 - P' * u) * (u * M0 + q * (W1 + M1))
      have hdecomp : (1 - P' * u) * (u * M0 + q * (W1 + M1)) - (A' + q) * (u * W0 + q * W1) =
          u * ((1 - P') * M0 - A' * W0) +
          q * ((1 - P') * M1 - A' * W1) +
          u * q * (P' * M0 - W0 + (1 - P') * W1) +
          q ^ 2 * P' * M1 := by
        have hq_eq : q = 1 - u := by linarith
        rw [hq_eq]; ring
      have hmid : 0 ≤ P' * M0 - W0 + (1 - P') * W1 := by
        have h1' : 0 ≤ P' * (M0 - W0) := mul_nonneg hP'0 (sub_nonneg.mpr hM0_ge_W0)
        have h2' : 0 ≤ (1 - P') * (W1 - W0) := mul_nonneg (sub_nonneg.mpr hP'1) (sub_nonneg.mpr hW0_le_W1)
        linarith
      have hnn : 0 ≤ u * ((1 - P') * M0 - A' * W0) +
          q * ((1 - P') * M1 - A' * W1) +
          u * q * (P' * M0 - W0 + (1 - P') * W1) +
          q ^ 2 * P' * M1 := by
        have h1' : 0 ≤ u * ((1 - P') * M0 - A' * W0) := mul_nonneg hu0 (sub_nonneg.mpr hIH0)
        have h2' : 0 ≤ q * ((1 - P') * M1 - A' * W1) := mul_nonneg hq0 (sub_nonneg.mpr hIH1)
        have h3' : 0 ≤ u * q * (P' * M0 - W0 + (1 - P') * W1) := mul_nonneg (mul_nonneg hu0 hq0) hmid
        have h4' : 0 ≤ q ^ 2 * P' * M1 := mul_nonneg (mul_nonneg (sq_nonneg q) hP'0) hM1_nn
        linarith
      linarith

/-- Downset conditional average lemma on `{0, 1}^k` (equivalent to `upset_cond_avg_bool`). -/
theorem downset_cond_avg_bool {k : ℕ} (p : Fin k → ℝ)
    (h0 : ∀ i, 0 ≤ p i) (h1 : ∀ i, p i ≤ 1)
    (F : Finset (Finset (Fin k)))
    (hdown : ∀ S ∈ F, ∀ T, T ⊆ S → T ∈ F)
    (hempty : ∅ ∈ F) :
    (∑ S ∈ F, (S.card : ℝ) * bernoulliWeight p S) * (1 - bernoulliWeight p ∅) ≤
    ((∑ S ∈ F, bernoulliWeight p S) - bernoulliWeight p ∅) *
    (∑ S : Finset (Fin k), (S.card : ℝ) * bernoulliWeight p S) := by
  let U := univ \ F
  have hup : ∀ S ∈ U, ∀ T, S ⊆ T → T ∈ U := fun S hS T hST => by
    refine mem_sdiff.mpr ⟨mem_univ _, fun hTF => ?_⟩
    exact (mem_sdiff.mp hS).2 (hdown T hTF S hST)
  have hne : ∅ ∉ U := fun h => (mem_sdiff.mp h).2 hempty
  have hU := upset_cond_avg_bool p h0 h1 U hup hne
  have hWF : (∑ S ∈ F, bernoulliWeight p S) + (∑ S ∈ U, bernoulliWeight p S) = 1 := by
    rw [Finset.sum_union (Finset.disjoint_sdiff) |>.symm, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    exact sum_bernoulliWeight p
  have hMF : (∑ S ∈ F, (S.card : ℝ) * bernoulliWeight p S) +
      (∑ S ∈ U, (S.card : ℝ) * bernoulliWeight p S) = ∑ i, p i := by
    rw [Finset.sum_union (Finset.disjoint_sdiff) |>.symm, Finset.union_sdiff_of_subset (Finset.subset_univ F)]
    exact sum_card_bernoulliWeight p
  have hP : bernoulliWeight p ∅ = ∏ i, (1 - p i) := by simp [bernoulliWeight]
  rw [sum_card_bernoulliWeight, hP]
  have hW_eq : ∑ S ∈ F, bernoulliWeight p S = 1 - ∑ S ∈ U, bernoulliWeight p S := by linarith
  have hM_eq : ∑ S ∈ F, (S.card : ℝ) * bernoulliWeight p S =
      (∑ i, p i) - ∑ S ∈ U, (S.card : ℝ) * bernoulliWeight p S := by linarith
  rw [hW_eq, hM_eq]
  linarith

private lemma sum_div_eq {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i) / c = ∑ i ∈ s, f i / c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

/-- Finset of all independent sets of a simple graph `H` on a finite type `V`. -/
noncomputable def indepSets {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) :
    Finset (Finset V) := by
  classical
  exact univ.powerset.filter (fun I => ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v)

private lemma mem_indepSets_iff {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    {I : Finset V} :
    I ∈ indepSets H ↔ ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v := by
  classical
  simp [indepSets]

/-- Independence polynomial `I(H, t) = ∑_{I indep} t^|I|`. -/
noncomputable def indepPoly {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (t : ℝ) : ℝ :=
  ∑ I ∈ indepSets H, t ^ I.card

/-- Derivative `I'(H, t) = ∑_{I indep} |I| * t^(|I| - 1)`. -/
noncomputable def indepPolyDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (t : ℝ) : ℝ :=
  ∑ I ∈ indepSets H, (I.card : ℝ) * t ^ (I.card - 1)

lemma empty_mem_indepSets {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) :
    (∅ : Finset V) ∈ indepSets H := by
  simp [mem_indepSets_iff]

lemma indepPoly_ge_one {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ indepPoly H t := by
  unfold indepPoly
  calc (1 : ℝ) = t ^ (∅ : Finset V).card := by simp
    _ ≤ ∑ I ∈ indepSets H, t ^ I.card :=
      Finset.single_le_sum (fun I _ => pow_nonneg ht _) (empty_mem_indepSets H)

lemma hasDerivAt_indepPoly {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (t : ℝ) :
    HasDerivAt (indepPoly H) (indepPolyDeriv H t) t := by
  unfold indepPoly indepPolyDeriv
  exact HasDerivAt.fun_sum fun I _ => hasDerivAt_pow I.card t

lemma t_mul_indepPolyDeriv {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (t : ℝ) :
    t * indepPolyDeriv H t = ∑ I ∈ indepSets H, (I.card : ℝ) * t ^ I.card := by
  unfold indepPolyDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  cases hc : I.card with
  | zero => simp
  | succ c => simp [pow_succ]; ring

/-- **Downset Conditional Average Lemma for Clique-Covered Graphs**:
If `V` is covered by `k` pairwise-disjoint cliques `C_i` with `|C_i| ≤ s_i` (and `∑ s_i > 0`),
then for ALL `t > 0`, `t * I'(H, t) ≤ R(s, t) * (I(H, t) - 1)`. -/
theorem downset_cond_avg_clique_cover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V)
    {k : ℕ} (s : Fin k → ℕ) (hpos : ∃ i, 0 < s i)
    (C : Fin k → Finset V)
    (hcover : ∀ v : V, ∃ i, v ∈ C i)
    (hclique : ∀ i, ∀ u ∈ C i, ∀ v ∈ C i, u ≠ v → H.Adj u v)
    (hcard : ∀ i, (C i).card ≤ s i)
    {t : ℝ} (ht : 0 < t) :
    t * indepPolyDeriv H t ≤ occR (fun i => (s i : ℝ)) t * (indepPoly H t - 1) := by
  -- Peel `C` into pairwise disjoint cliques `D_i ⊆ C_i` covering `V`
  classical
  let D : Fin k → Finset V := fun i => C i \ (univ.filter (· < i)).biUnion C
  have hD_sub : ∀ i, D i ⊆ C i := fun i => Finset.sdiff_subset
  have hD_disj : ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (mem_sdiff.mp hvj).2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩, (mem_sdiff.mp hvi).1⟩)
    · exact (mem_sdiff.mp hvi).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hgt⟩, (mem_sdiff.mp hvj).1⟩)
  have hD_cov : ∀ v : V, ∃ i, v ∈ D i := by
    intro v
    let hit := univ.filter (fun i => v ∈ C i)
    have hne : hit.Nonempty := by
      rcases hcover v with ⟨i, hi⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    let i0 := hit.min' hne
    refine ⟨i0, mem_sdiff.mpr ⟨(mem_filter.mp (hit.min'_mem hne)).2, ?_⟩⟩
    intro hmem
    rcases mem_biUnion.mp hmem with ⟨j, hj, hvj⟩
    have hj_lt : j < i0 := (mem_filter.mp hj).2
    have hmin : i0 ≤ j := hit.min'_le j (mem_filter.mpr ⟨mem_univ _, hvj⟩)
    exact not_lt_of_ge hmin hj_lt
  -- Handle `s i = 0` coordinates cleanly: set `s' i = max (s i) 1`? No, if `s i = 0`, `C i = ∅`,
  -- so we drop `s i = 0` indices via subtype `Fin k'`.
  let active : Finset (Fin k) := univ.filter (fun i => 0 < s i)
  obtain ⟨e, _⟩ : ∃ e : Fin active.card ≃ active, True :=
    ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe active)).symm, trivial⟩
  let sa : Fin active.card → ℕ := fun j => s (e j).val
  let Da : Fin active.card → Finset V := fun j => D (e j).val
  have hsa_pos : ∀ j, 0 < sa j := fun j => (mem_filter.mp (e j).property).2
  have hQ_eq : occQ (fun i => (s i : ℝ)) t = occQ (fun j => (sa j : ℝ)) t := by
    unfold occQ
    have h1 : ∏ i : Fin k, (1 + (s i : ℝ) * t) = ∏ i ∈ active, (1 + (s i : ℝ) * t) := by
      symm
      refine Finset.prod_subset (Finset.subset_univ active) fun i _ hi => ?_
      have hsi0 : s i = 0 := by
        have := mt (fun h => mem_filter.mpr ⟨mem_univ i, h⟩) hi; omega
      simp [hsi0]
    rw [h1, ← Finset.prod_coe_sort active]
    exact (Equiv.prod_comp e (fun i : active => 1 + (s i.val : ℝ) * t)).symm
  have hL_eq : occL (fun i => (s i : ℝ)) t = occL (fun j => (sa j : ℝ)) t := by
    unfold occL
    have h1 : ∑ i : Fin k, (s i : ℝ) / (1 + (s i : ℝ) * t) = ∑ i ∈ active, (s i : ℝ) / (1 + (s i : ℝ) * t) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ active) fun i _ hi => ?_
      have hsi0 : s i = 0 := by
        have := mt (fun h => mem_filter.mpr ⟨mem_univ i, h⟩) hi; omega
      simp [hsi0]
    rw [h1, ← Finset.sum_coe_sort active]
    exact (Equiv.sum_comp e (fun i : active => (s i.val : ℝ) / (1 + (s i.val : ℝ) * t))).symm
  have hR_eq : occR (fun i => (s i : ℝ)) t = occR (fun j => (sa j : ℝ)) t := by
    unfold occR; rw [hQ_eq, hL_eq]
  rw [hR_eq]
  -- Embed each `Da j` injectively into `Option (Fin (sa j))` via an opaque bijection `eD`
  obtain ⟨eD, _⟩ : ∃ eD : ∀ j : Fin active.card, Fin (Da j).card ≃ {x // x ∈ Da j}, True :=
    ⟨fun j => (Da j).equivFin.symm, trivial⟩
  let pad : ∀ j : Fin active.card, Fin (sa j) → Option V := fun j idx =>
    if h : idx.val < (Da j).card then
      some (eD j ⟨idx.val, h⟩).val
    else none
  let Tuples := ∀ j : Fin active.card, Fin (sa j)
  let p : Fin active.card → ℝ := fun j => (sa j : ℝ) * t / (1 + (sa j : ℝ) * t)
  have hp0 : ∀ j, 0 ≤ p j := fun j => div_nonneg (mul_nonneg (Nat.cast_nonneg _) ht.le) (by positivity)
  have hp1 : ∀ j, p j ≤ 1 := fun j => div_le_one_of_le₀ (by linarith) (by positivity)
  let Q : ℝ := occQ (fun j => (sa j : ℝ)) t
  have hQ_pos : 0 < Q := occQ_pos (fun j => (sa j : ℝ)) t (fun j => Nat.cast_nonneg _) ht.le
  have hQ_gt1 : 1 < Q := by
    rcases hpos with ⟨i0, hi0⟩
    have hi0_mem : i0 ∈ active := mem_filter.mpr ⟨mem_univ _, hi0⟩
    let j0 : Fin active.card := e.symm ⟨i0, hi0_mem⟩
    refine occQ_gt_one _ t (fun j => Nat.cast_nonneg _) ⟨j0, ?_⟩ ht
    exact_mod_cast hsa_pos j0
  -- For each tuple `tup : Tuples`, define the downset `F tup` of `S ⊆ Fin active.card`
  -- such that `{v | ∃ j ∈ S, pad j (tup j) = some v}` is an independent set of `H`.
  let sel (tup : Tuples) (S : Finset (Fin active.card)) : Finset V :=
    S.biUnion fun j => match pad j (tup j) with | some v => {v} | none => ∅
  let valid (tup : Tuples) (S : Finset (Fin active.card)) : Prop :=
    (∀ j ∈ S, (pad j (tup j)).isSome) ∧ (sel tup S ∈ indepSets H)
  let F (tup : Tuples) : Finset (Finset (Fin active.card)) :=
    univ.filter (fun S => valid tup S)
  -- Check that `bernoulliWeight p S = (∏_{j ∈ S} (sa j)) * t^|S| / Q`
  have hbw_eq : ∀ S : Finset (Fin active.card),
      bernoulliWeight p S = (∏ j ∈ S, (sa j : ℝ)) * t ^ S.card / Q := by
    intro S
    unfold bernoulliWeight
    have hprod_S : ∏ j ∈ S, p j = (∏ j ∈ S, (sa j : ℝ)) * t ^ S.card / ∏ j ∈ S, (1 + (sa j : ℝ) * t) := by
      rw [show (∏ j ∈ S, (sa j : ℝ)) * t ^ S.card = ∏ j ∈ S, ((sa j : ℝ) * t) by
        rw [Finset.prod_mul_distrib, Finset.prod_const]]
      rw [Finset.prod_div_distrib]
    have hprod_c : ∏ j ∈ univ \ S, (1 - p j) = 1 / ∏ j ∈ univ \ S, (1 + (sa j : ℝ) * t) := by
      have heq1 : ∀ j, 1 - p j = 1 / (1 + (sa j : ℝ) * t) := fun j => by
        dsimp [p]; field_simp; ring
      simp_rw [heq1, Finset.prod_div_distrib, Finset.prod_const_one]
    rw [hprod_S, hprod_c, div_mul_div_comm, mul_one]
    congr 1
    unfold Q occQ
    rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  -- For any `tup : Tuples`, `F tup` is a downset containing `∅`, so apply `downset_cond_avg_bool`!
  have hper_tup : ∀ tup : Tuples,
      (∑ S ∈ F tup, (S.card : ℝ) * bernoulliWeight p S) * (1 - 1 / Q) ≤
      ((∑ S ∈ F tup, bernoulliWeight p S) - 1 / Q) * (t * occL (fun j => (sa j : ℝ)) t) := by
    intro tup
    have hdown : ∀ S ∈ F tup, ∀ T, T ⊆ S → T ∈ F tup := fun S hS T hTS => by
      have hv := (mem_filter.mp hS).2
      refine mem_filter.mpr ⟨mem_univ _, fun j hj => hv.1 j (hTS hj), ?_⟩
      refine mem_indepSets_iff.mpr fun u hu v hv' => ?_
      have hsub : sel tup T ⊆ sel tup S := Finset.biUnion_subset_biUnion_of_subset_left _ hTS
      exact (mem_indepSets_iff.mp hv.2) u (hsub hu) v (hsub hv')
    have hempty : ∅ ∈ F tup := by
      refine mem_filter.mpr ⟨mem_univ _, by simp, ?_⟩
      simp [sel, empty_mem_indepSets]
    have h := downset_cond_avg_bool p hp0 hp1 (F tup) hdown hempty
    have hP0 : bernoulliWeight p ∅ = 1 / Q := by simpa using hbw_eq ∅
    have hsum_p : ∑ S : Finset (Fin active.card), (S.card : ℝ) * bernoulliWeight p S =
        t * occL (fun j => (sa j : ℝ)) t := by
      rw [sum_card_bernoulliWeight]; unfold occL; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by dsimp [p]; ring
    rwa [hP0, hsum_p] at h
  -- Sum over all `tup : Tuples`!
  have hsum_tup := Finset.sum_le_sum (s := (univ : Finset Tuples)) fun tup _ => hper_tup tup
  rw [← Finset.sum_mul, ← Finset.sum_mul] at hsum_tup
  simp_rw [Finset.sum_sub_distrib] at hsum_tup
  -- Count `card Tuples = ∏ sa j`
  let Ntup : ℝ := ∏ j : Fin active.card, (sa j : ℝ)
  have hNtup_pos : 0 < Ntup := Finset.prod_pos fun j _ => by exact_mod_cast hsa_pos j
  -- Exact coupling identity: for any `w : Finset (Fin active.card) → ℝ`,
  -- `∑ tup, ∑ S ∈ F tup, w(S) * bernoulliWeight p S = (Ntup / Q) * ∑ I ∈ indepSets H, w(supp I) * t^|I|`
  have hcoupling : ∀ (g : ℕ → ℝ),
      ∑ tup : Tuples, ∑ S ∈ F tup, g S.card * bernoulliWeight p S =
      (Ntup / Q) * ∑ I ∈ indepSets H, g I.card * t ^ I.card := by
    intro g
    have hswap_g : ∑ tup : Tuples, ∑ S ∈ F tup, g S.card * bernoulliWeight p S =
        ∑ S : Finset (Fin active.card), ∑ tup ∈ univ.filter (fun tup : Tuples => S ∈ F tup),
          g S.card * bernoulliWeight p S := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      exact Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩)
        (fun q hq => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_sigma.mp hq).2⟩⟩)
        (fun q1 _ q2 _ h => by cases q1; cases q2; cases h; rfl)
        (fun q hq => ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hq).2).2⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hswap_g]
    -- Map each `I ∈ indepSets H` to `supp I = {j | (I ∩ Da j).Nonempty}`
    let supp (I : Finset V) : Finset (Fin active.card) :=
      univ.filter (fun j => (I ∩ Da j).Nonempty)
    have hI_card_eq : ∀ I ∈ indepSets H, (supp I).card = I.card := by
      intro I hI
      have hInd := mem_indepSets_iff.mp hI
      have hsingle : ∀ j ∈ supp I, (I ∩ Da j).card = 1 := by
        intro j hj
        have hne := (mem_filter.mp hj).2
        refine Finset.card_eq_one.mpr ?_
        rcases hne with ⟨v, hv⟩
        refine ⟨v, Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun u hu => ?_⟩⟩
        by_contra hne_uv
        have h1 : u ∈ C (e j).val := hD_sub _ (mem_inter.mp hu).2
        have h2 : v ∈ C (e j).val := hD_sub _ (mem_inter.mp hv).2
        exact hInd u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 (hclique _ u h1 v h2 hne_uv)
      have hcov_I : I = (supp I).biUnion (fun j => I ∩ Da j) := by
        ext v; simp only [mem_biUnion, mem_inter, supp, mem_filter, mem_univ, true_and]
        constructor
        · intro hv
          rcases hD_cov v with ⟨i, hi⟩
          have hci : 0 < s i := by
            have := hcard i
            have : 0 < (C i).card := Finset.card_pos.mpr ⟨v, hD_sub i hi⟩
            omega
          let j : Fin active.card := e.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
          have hDa : Da j = D i := by simp [Da, j]
          exact ⟨j, ⟨v, mem_inter.mpr ⟨hv, hDa ▸ hi⟩⟩, hv, hDa ▸ hi⟩
        · rintro ⟨_, _, hv, _⟩; exact hv
      have hdisj_I : Set.PairwiseDisjoint (↑(supp I)) (fun j => I ∩ Da j) :=
        fun j1 _ j2 _ hne => (hD_disj _ _ (fun h => hne (e.injective (Subtype.ext h)))).mono
          Finset.inter_subset_right Finset.inter_subset_right
      calc (supp I).card = ∑ _j ∈ supp I, 1 := by simp
        _ = ∑ j ∈ supp I, (I ∩ Da j).card := Finset.sum_congr rfl fun j hj => (hsingle j hj).symm
        _ = ((supp I).biUnion (fun j => I ∩ Da j)).card := (Finset.card_biUnion hdisj_I).symm
        _ = I.card := congrArg Finset.card hcov_I.symm
    -- Re-index `(S, tup)` with `S ∈ F tup` to `(I, tup)` via `I = sel tup S`!
    have hbij : ∑ S : Finset (Fin active.card), ∑ tup ∈ univ.filter (fun tup => S ∈ F tup),
        g S.card * bernoulliWeight p S =
        ∑ I ∈ indepSets H, (∏ j ∈ univ \ supp I, (sa j : ℝ)) *
          (g I.card * ((∏ j ∈ supp I, (sa j : ℝ)) * t ^ I.card / Q)) := by
      have hsel_card : ∀ (tup : Tuples) (S : Finset (Fin active.card)),
          S ∈ F tup → (sel tup S).card = S.card := by
        intro tup S hS
        have hs := (mem_filter.mp hS).2.1
        have hdisj : Set.PairwiseDisjoint (↑S) (fun j => match pad j (tup j) with | some v => ({v} : Finset V) | none => (∅ : Finset V)) := by
          intro j1 hj1 j2 hj2 hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro v hv1 hv2
          rcases h1 : pad j1 (tup j1) with _ | v1 <;> rcases h2 : pad j2 (tup j2) with _ | v2
          · simp [h1] at hv1
          · simp [h1] at hv1
          · simp [h2] at hv2
          · simp only [h1, mem_singleton] at hv1
            simp only [h2, mem_singleton] at hv2
            have hm1 : v1 ∈ Da j1 := by
              dsimp [pad] at h1; split_ifs at h1 with hc1
              · cases h1; exact (eD j1 ⟨(tup j1).val, hc1⟩).property
            have hm2 : v2 ∈ Da j2 := by
              dsimp [pad] at h2; split_ifs at h2 with hc2
              · cases h2; exact (eD j2 ⟨(tup j2).val, hc2⟩).property
            have : v ∈ Da j1 ∧ v ∈ Da j2 := ⟨hv1 ▸ hm1, hv2 ▸ hm2⟩
            exact Finset.disjoint_left.mp (hD_disj _ _ (fun h => hne (e.injective (Subtype.ext h)))) this.1 this.2
        calc (sel tup S).card
            = ∑ j ∈ S, (match pad j (tup j) with | some v => ({v} : Finset V) | none => ∅).card :=
              Finset.card_biUnion hdisj
          _ = ∑ _j ∈ S, 1 := Finset.sum_congr rfl fun j hj => by
              have hsome := hs j hj
              rcases hp : pad j (tup j) with _ | v
              · simp [hp] at hsome
              · simp
          _ = S.card := by simp
      have hsel_supp : ∀ (tup : Tuples) (S : Finset (Fin active.card)),
          S ∈ F tup → supp (sel tup S) = S := by
        intro tup S hS
        have hs := (mem_filter.mp hS).2.1
        ext j; simp only [supp, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨v, hv⟩
          have hv1 := (mem_inter.mp hv).1
          have hv2 := (mem_inter.mp hv).2
          rcases mem_biUnion.mp hv1 with ⟨j', hj', hvj'⟩
          rcases hp : pad j' (tup j') with _ | v'
          · simp [hp] at hvj'
          · simp only [hp, mem_singleton] at hvj'
            have hm' : v' ∈ Da j' := by
              dsimp [pad] at hp; split_ifs at hp with hc'
              · cases hp; exact (eD j' ⟨(tup j').val, hc'⟩).property
            have heq_j : j' = j := by
              by_contra hne
              exact Finset.disjoint_left.mp (hD_disj _ _ (fun h => hne (e.injective (Subtype.ext h))))
                (hvj' ▸ hm') hv2
            exact heq_j ▸ hj'
        · intro hj
          rcases hp : pad j (tup j) with _ | v
          · have := hs j hj; simp [hp] at this
          · have hm : v ∈ Da j := by
              dsimp [pad] at hp; split_ifs at hp with hc
              · cases hp; exact (eD j ⟨(tup j).val, hc⟩).property
            exact ⟨v, mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, hj, by simp [hp]⟩, hm⟩⟩
      -- Flatten LHS to a sigma/product sum and swap to fiber sum over `I ∈ indepSets H`!
      have hfib : ∀ I ∈ indepSets H,
          ((univ.filter (fun tup : Tuples => supp I ∈ F tup ∧ sel tup (supp I) = I)).card : ℝ) =
          ∏ j ∈ univ \ supp I, (sa j : ℝ) := by
        intro I hI
        -- For each `j ∈ supp I`, `tup j` is uniquely forced to be the index of the unique element in `I ∩ Da j`!
        have huniq : ∀ j ∈ supp I, ∃! idx : Fin (sa j), match pad j idx with | some v => v ∈ I ∩ Da j | none => False := by
          intro j hj
          rcases (mem_filter.mp hj).2 with ⟨v, hv⟩
          have hvD : v ∈ Da j := (mem_inter.mp hv).2
          let k0 : Fin (Da j).card := (eD j).symm ⟨v, hvD⟩
          have hk0_lt : k0.val < sa j := lt_of_lt_of_le k0.isLt ((Finset.card_le_card (hD_sub _)).trans (hcard _))
          refine ⟨⟨k0.val, hk0_lt⟩, ?_, ?_⟩
          · dsimp only [pad]
            rw [dif_pos k0.isLt]
            have : eD j k0 = ⟨v, hvD⟩ := (eD j).apply_symm_apply ⟨v, hvD⟩
            simpa [this] using hv
          · intro idx hidx
            dsimp only [pad] at hidx
            split_ifs at hidx with hc
            · set u := (eD j ⟨idx.val, hc⟩).val
              have huI : u ∈ I := (mem_inter.mp hidx).1
              have huD : u ∈ Da j := (mem_inter.mp hidx).2
              have huv : u = v := by
                by_contra hne_uv
                exact (mem_indepSets_iff.mp hI) u huI v (mem_inter.mp hv).1
                  (hclique _ u (hD_sub _ huD) v (hD_sub _ hvD) hne_uv)
              have hfin : (eD j ⟨idx.val, hc⟩ : {x // x ∈ Da j}) = ⟨v, hvD⟩ :=
                Subtype.ext huv
              have := congrArg (eD j).symm hfin
              simp only [Equiv.symm_apply_apply] at this
              exact Fin.ext (by simpa [k0] using congrArg Fin.val this)
            · exact hidx.elim
        let force (j : Fin active.card) (hj : j ∈ supp I) : Fin (sa j) := (huniq j hj).choose
        have hnat : (univ.filter (fun tup : Tuples => supp I ∈ F tup ∧ sel tup (supp I) = I)).card =
            ∏ j ∈ univ \ supp I, sa j := by
          let Free := ∀ j : {j // j ∈ univ \ supp I}, Fin (sa j.val)
          have hcard_free : Fintype.card Free = ∏ j ∈ univ \ supp I, sa j := by
            rw [Fintype.card_pi]
            simp_rw [Fintype.card_fin]
            exact Finset.prod_coe_sort (univ \ supp I) sa
          rw [← hcard_free, ← Finset.card_univ]
          refine Finset.card_bij (fun tup _ j => tup j.val) (fun _ _ => mem_univ _) ?_ ?_
          · intro t1 ht1 t2 ht2 heq
            funext j
            by_cases hj : j ∈ supp I
            · have h1 := (mem_filter.mp ht1).2
              have h2 := (mem_filter.mp ht2).2
              have hm1 : match pad j (t1 j) with | some v => v ∈ I ∩ Da j | none => False := by
                rcases hp : pad j (t1 j) with _ | v
                · have := (mem_filter.mp h1.1).2.1 j hj; simp [hp] at this
                · have hvD : v ∈ Da j := by
                    dsimp [pad] at hp; split_ifs at hp with hc
                    · cases hp; exact (eD j ⟨(t1 j).val, hc⟩).property
                  have hvI : v ∈ I := by
                    rw [← h1.2]; exact mem_biUnion.mpr ⟨j, hj, by simp [hp]⟩
                  exact mem_inter.mpr ⟨hvI, hvD⟩
              have hm2 : match pad j (t2 j) with | some v => v ∈ I ∩ Da j | none => False := by
                rcases hp : pad j (t2 j) with _ | v
                · have := (mem_filter.mp h2.1).2.1 j hj; simp [hp] at this
                · have hvD : v ∈ Da j := by
                    dsimp [pad] at hp; split_ifs at hp with hc
                    · cases hp; exact (eD j ⟨(t2 j).val, hc⟩).property
                  have hvI : v ∈ I := by
                    rw [← h2.2]; exact mem_biUnion.mpr ⟨j, hj, by simp [hp]⟩
                  exact mem_inter.mpr ⟨hvI, hvD⟩
              exact (huniq j hj).unique hm1 hm2
            · exact congrFun heq ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
          · intro fr _
            let tup : Tuples := fun j =>
              if hj : j ∈ supp I then force j hj
              else fr ⟨j, mem_sdiff.mpr ⟨mem_univ _, hj⟩⟩
            have hsel_eq : sel tup (supp I) = I := by
              ext v; simp only [sel, mem_biUnion]
              constructor
              · rintro ⟨j, hj, hvj⟩
                have hf := (huniq j hj).choose_spec.1
                simp only [tup, dif_pos hj] at hvj
                rcases hp : pad j (force j hj) with _ | u
                · simp [hp] at hvj
                · simp only [hp, mem_singleton] at hvj
                  change (match pad j (force j hj) with | some w => w ∈ I ∩ Da j | none => False) at hf
                  simp only [hp] at hf
                  exact hvj ▸ (mem_inter.mp hf).1
              · intro hvI
                rcases hD_cov v with ⟨i, hi⟩
                have hci : 0 < s i := by
                  have := hcard i; have : 0 < (C i).card := Finset.card_pos.mpr ⟨v, hD_sub i hi⟩; omega
                let j : Fin active.card := e.symm ⟨i, mem_filter.mpr ⟨mem_univ _, hci⟩⟩
                have hDa : Da j = D i := by simp [Da, j]
                have hj : j ∈ supp I := mem_filter.mpr ⟨mem_univ _, ⟨v, mem_inter.mpr ⟨hvI, hDa ▸ hi⟩⟩⟩
                refine ⟨j, hj, ?_⟩
                have hf := (huniq j hj).choose_spec.1
                simp only [tup, dif_pos hj]
                rcases hp : pad j (force j hj) with _ | u
                · change (match pad j (force j hj) with | some w => w ∈ I ∩ Da j | none => False) at hf
                  simp only [hp] at hf
                · change (match pad j (force j hj) with | some w => w ∈ I ∩ Da j | none => False) at hf
                  simp only [hp] at hf ⊢
                  have huv : u = v := by
                    by_contra hne_uv
                    have hvDa : v ∈ Da j := by rw [hDa]; exact hi
                    exact (mem_indepSets_iff.mp hI) u (mem_inter.mp hf).1 v hvI
                      (hclique _ u (hD_sub _ (mem_inter.mp hf).2) v (hD_sub _ hvDa) hne_uv)
                  simp [huv]
            have hvalid : supp I ∈ F tup := by
              refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
              · intro j hj
                have hf := (huniq j hj).choose_spec.1
                simp only [tup, dif_pos hj]
                rcases hp : pad j (force j hj) with _ | u
                · change (match pad j (force j hj) with | some w => w ∈ I ∩ Da j | none => False) at hf
                  simp only [hp] at hf
                · simp
              · rw [hsel_eq]; exact hI
            exact ⟨tup, mem_filter.mpr ⟨mem_univ _, hvalid, hsel_eq⟩, funext fun j => by
              have hnot : j.val ∉ supp I := (mem_sdiff.mp j.property).2
              simp [tup, hnot]⟩
        rw [hnat, Nat.cast_prod]
      have hterm : ∑ S ∈ (univ : Finset (Finset (Fin active.card))),
          ∑ tup ∈ univ.filter (fun tup : Tuples => S ∈ F tup), g S.card * bernoulliWeight p S =
          ∑ I ∈ indepSets H, ∑ p_it ∈ ((univ : Finset (Finset (Fin active.card))).sigma
            (fun S => univ.filter (fun tup : Tuples => S ∈ F tup))).filter (fun q => sel q.2 q.1 = I),
            g p_it.1.card * bernoulliWeight p p_it.1 := by
        rw [Finset.sum_sigma']
        exact (Finset.sum_fiberwise_of_maps_to
          (s := (univ : Finset (Finset (Fin active.card))).sigma (fun S => univ.filter (fun tup : Tuples => S ∈ F tup)))
          (t := indepSets H)
          (g := fun q => sel q.2 q.1)
          (f := fun q => g q.1.card * bernoulliWeight p q.1)
          (fun q hq => (mem_filter.mp (mem_filter.mp (mem_sigma.mp hq).2).2).2.2)).symm
      calc ∑ S ∈ (univ : Finset (Finset (Fin active.card))),
              ∑ tup ∈ univ.filter (fun tup : Tuples => S ∈ F tup), g S.card * bernoulliWeight p S
          = ∑ I ∈ indepSets H, ∑ q ∈ ((univ : Finset (Finset (Fin active.card))).sigma
              (fun S => univ.filter (fun tup : Tuples => S ∈ F tup))).filter (fun q => sel q.2 q.1 = I),
              g q.1.card * bernoulliWeight p q.1 := hterm
        _ = ∑ I ∈ indepSets H, (∏ j ∈ univ \ supp I, (sa j : ℝ)) *
              (g I.card * ((∏ j ∈ supp I, (sa j : ℝ)) * t ^ I.card / Q)) := by
            refine Finset.sum_congr rfl fun I hI => ?_
            have hconst : ∀ q ∈ ((univ : Finset (Finset (Fin active.card))).sigma
                (fun S => univ.filter (fun tup : Tuples => S ∈ F tup))).filter (fun q => sel q.2 q.1 = I),
                g q.1.card * bernoulliWeight p q.1 =
                g I.card * ((∏ j ∈ supp I, (sa j : ℝ)) * t ^ I.card / Q) := by
              intro q hq
              have hmemF := (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).2).2
              have hselI := (mem_filter.mp hq).2
              have hS_eq : q.1 = supp I := by rw [← hselI, hsel_supp q.2 q.1 hmemF]
              rw [hS_eq, hbw_eq, hI_card_eq I hI]
            rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
            have hcard_fib : (((univ : Finset (Finset (Fin active.card))).sigma
                (fun S => univ.filter (fun tup : Tuples => S ∈ F tup))).filter (fun q => sel q.2 q.1 = I)).card =
                (univ.filter (fun tup : Tuples => supp I ∈ F tup ∧ sel tup (supp I) = I)).card := by
              refine Finset.card_bij (fun q _ => q.2) ?_ ?_ ?_
              · intro q hq
                have hmemF := (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq).1).2).2
                have hselI := (mem_filter.mp hq).2
                have hS_eq : q.1 = supp I := by rw [← hselI, hsel_supp q.2 q.1 hmemF]
                exact mem_filter.mpr ⟨mem_univ _, by rw [← hS_eq]; exact hmemF, by rw [← hS_eq]; exact hselI⟩
              · intro q1 hq1 q2 hq2 heq
                have h1 : q1.1 = supp I := by
                  have hm := (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq1).1).2).2
                  rw [← (mem_filter.mp hq1).2, hsel_supp q1.2 q1.1 hm]
                have h2 : q2.1 = supp I := by
                  have hm := (mem_filter.mp (mem_sigma.mp (mem_filter.mp hq2).1).2).2
                  rw [← (mem_filter.mp hq2).2, hsel_supp q2.2 q2.1 hm]
                exact Sigma.ext (h1.trans h2.symm) (heq_of_eq heq)
              · intro tup htup
                exact ⟨⟨supp I, tup⟩, mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp htup).2.1⟩⟩, (mem_filter.mp htup).2.2⟩, rfl⟩
            rw [hcard_fib, hfib I hI]
    calc ∑ S : Finset (Fin active.card), ∑ tup ∈ univ.filter (fun tup => S ∈ F tup),
            g S.card * bernoulliWeight p S
        = ∑ I ∈ indepSets H, (∏ j ∈ univ \ supp I, (sa j : ℝ)) *
            (g I.card * ((∏ j ∈ supp I, (sa j : ℝ)) * t ^ I.card / Q)) := hbij
      _ = ∑ I ∈ indepSets H, (Ntup / Q) * (g I.card * t ^ I.card) := by
          refine Finset.sum_congr rfl fun I _ => ?_
          have hprod_all : (∏ j ∈ univ \ supp I, (sa j : ℝ)) * (∏ j ∈ supp I, (sa j : ℝ)) = Ntup := by
            rw [mul_comm, ← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ _)]
          calc (∏ j ∈ univ \ supp I, (sa j : ℝ)) * (g I.card * ((∏ j ∈ supp I, (sa j : ℝ)) * t ^ I.card / Q))
              = ((∏ j ∈ univ \ supp I, (sa j : ℝ)) * (∏ j ∈ supp I, (sa j : ℝ))) / Q * (g I.card * t ^ I.card) := by ring
            _ = (Ntup / Q) * (g I.card * t ^ I.card) := by rw [hprod_all]
      _ = (Ntup / Q) * ∑ I ∈ indepSets H, g I.card * t ^ I.card := (Finset.mul_sum _ _ _).symm
  have hL_sum : ∑ tup : Tuples, ∑ S ∈ F tup, (S.card : ℝ) * bernoulliWeight p S =
      (Ntup / Q) * (t * indepPolyDeriv H t) := by
    rw [t_mul_indepPolyDeriv]
    simpa using hcoupling (fun n => (n : ℝ))
  have hR_sum : ∑ tup : Tuples, ∑ S ∈ F tup, bernoulliWeight p S =
      (Ntup / Q) * indepPoly H t := by
    unfold indepPoly
    simpa using hcoupling (fun _ => 1)
  have h1_sum : ∑ _tup : Tuples, (1 / Q) = Ntup / Q := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard_tup : (Fintype.card Tuples : ℝ) = Ntup := by
      rw [Fintype.card_pi]; simp [Fintype.card_fin, Ntup]
    rw [hcard_tup]; ring
  have hsum_swap : ∑ tup : Tuples, ∑ S ∈ F tup, (S.card : ℝ) * bernoulliWeight p S =
      ∑ S : Finset (Fin active.card), ∑ tup ∈ univ.filter (fun tup => S ∈ F tup), (S.card : ℝ) * bernoulliWeight p S := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    exact Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩)
      (fun q hq => mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, (mem_sigma.mp hq).2⟩⟩)
      (fun q1 _ q2 _ h => by cases q1; cases q2; cases h; rfl)
      (fun q hq => ⟨⟨q.2, q.1⟩, mem_sigma.mpr ⟨mem_univ _, (mem_filter.mp (mem_sigma.mp hq).2).2⟩, rfl⟩)
      (fun _ _ => rfl)
  -- Directly rewrite `hsum_tup` using `hL_sum`, `hR_sum`, `h1_sum` (match `sum_comm` order)!
  have hfinal : ((Ntup / Q) * (t * indepPolyDeriv H t)) * (1 - 1 / Q) ≤
      ((Ntup / Q) * indepPoly H t - Ntup / Q) * (t * occL (fun j => (sa j : ℝ)) t) := by
    rw [hL_sum, hR_sum, h1_sum] at hsum_tup
    exact hsum_tup
  have hpos_NQ : 0 < Ntup / Q := div_pos hNtup_pos hQ_pos
  have hdiv : (t * indepPolyDeriv H t) * (1 - 1 / Q) ≤
      (indepPoly H t - 1) * (t * occL (fun j => (sa j : ℝ)) t) := by
    have : (Ntup / Q) * ((t * indepPolyDeriv H t) * (1 - 1 / Q)) ≤
        (Ntup / Q) * ((indepPoly H t - 1) * (t * occL (fun j => (sa j : ℝ)) t)) := by
      linarith
    exact le_of_mul_le_mul_left this hpos_NQ
  have hden_pos : 0 < 1 - 1 / Q := by rw [sub_pos, div_lt_one hQ_pos]; exact hQ_gt1
  unfold occR
  change t * indepPolyDeriv H t ≤ (t * occL (fun j => (sa j : ℝ)) t) / (1 - 1 / Q) * (indepPoly H t - 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
  linarith

/-- **Pointwise Clique-Cover Occupancy Theorem**:
Let `G` be a simple graph on `Fin N`, `V_bad ⊆ Fin N`, and `d : ℕ`. Suppose every `v ∉ V_bad`
has `G.degree v ≥ d`, every `u ∈ V_bad` has `G.degree u ≤ d`, and for every **good** vertex
`v ∉ V_bad`, every induced subgraph of `G[N(v)]` satisfies `t * I'(H, t) ≤ R(s, t) * (I(H, t) - 1)`.
Then for ALL `t > 0`, `I'(G, t) / I(G, t) ≤ N * occF s d t + 2 * |V_bad| / (1 + t)`. -/
theorem clique_cover_occupancy_pointwise {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V_bad : Finset (Fin N)) (d : ℕ) (s : Fin k → ℕ) (hpos : ∃ i, 0 < s i)
    (hdeg : ∀ v : Fin N, v ∉ V_bad → d ≤ G.degree v)
    (hdeg_bad : ∀ u : Fin N, u ∈ V_bad → G.degree u ≤ d)
    (hcc : ∀ v : Fin N, v ∉ V_bad → ∀ U : Finset (Fin N), U ⊆ G.neighborFinset v →
      ∀ t : ℝ, 0 < t →
      t * indepPolyDeriv (G.induce (↑U : Set (Fin N))) t ≤
      occR (fun i => (s i : ℝ)) t * (indepPoly (G.induce (↑U : Set (Fin N))) t - 1))
    {t : ℝ} (ht : 0 < t) :
    indepPolyDeriv G t / indepPoly G t ≤
    (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) t + (2 * V_bad.card : ℝ) / (1 + t) := by
  let Z := indepPoly G t
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one (indepPoly_ge_one G ht.le)
  let R := occR (fun i => (s i : ℝ)) t
  have hR_pos : 0 < R := occR_pos _ t (fun i => Nat.cast_nonneg _)
    (let ⟨i, hi⟩ := hpos; ⟨i, Nat.cast_pos.mpr hi⟩) ht
  -- Hard-core vertex occupancy: `occ v = (∑_{I ∈ indepSets G, v ∈ I} t^|I|) / Z`
  let W_in (v : Fin N) : ℝ := ∑ I ∈ (indepSets G).filter (v ∈ ·), t ^ I.card
  let occ (v : Fin N) : ℝ := W_in v / Z
  -- Upper bound `W_in v ≤ (t / (1 + t)) * Z` for every `v` (pair `I ↦ I.erase v`!).
  have hW_in_le : ∀ v : Fin N, W_in v * (1 + t) ≤ t * Z := by
    intro v
    have hdisj : Disjoint ((indepSets G).filter (v ∈ ·)) (((indepSets G).filter (v ∈ ·)).image (fun I => I.erase v)) := by
      rw [Finset.disjoint_left]; intro I h1 h2
      rcases mem_image.mp h2 with ⟨J, _, rfl⟩
      exact (mem_erase.mp (by have := (mem_filter.mp h1).2; rwa [show J.erase v = _ from rfl] at this)).1 rfl
    have hsub : ((indepSets G).filter (v ∈ ·)) ∪ (((indepSets G).filter (v ∈ ·)).image (fun I => I.erase v)) ⊆ indepSets G := by
      intro I hI
      rcases mem_union.mp hI with h1 | h2
      · exact (mem_filter.mp h1).1
      · rcases mem_image.mp h2 with ⟨J, hJ, rfl⟩
        exact mem_indepSets_iff.mpr fun a ha b hb =>
          mem_indepSets_iff.mp (mem_filter.mp hJ).1 a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)
    have hsum_er : ∑ I ∈ ((indepSets G).filter (v ∈ ·)).image (fun I => I.erase v), t ^ I.card = W_in v / t := by
      rw [Finset.sum_image (fun I1 h1 I2 h2 heq => by
        rw [← Finset.insert_erase (mem_filter.mp h1).2, ← Finset.insert_erase (mem_filter.mp h2).2, heq])]
      dsimp [W_in]; rw [sum_div_eq]
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.card_erase_of_mem (mem_filter.mp hI).2]
      have hpos_c : 1 ≤ I.card := Finset.card_pos.mpr ⟨v, (mem_filter.mp hI).2⟩
      cases hc : I.card with
      | zero => omega
      | succ c => simp [pow_succ]; field_simp [ht.ne']
    have hle_Z : W_in v + W_in v / t ≤ Z := by
      calc W_in v + W_in v / t
          = ∑ I ∈ ((indepSets G).filter (v ∈ ·)) ∪ (((indepSets G).filter (v ∈ ·)).image (fun I => I.erase v)), t ^ I.card := by
            rw [Finset.sum_union hdisj, hsum_er]
        _ ≤ Z := Finset.sum_le_sum_of_subset_of_nonneg hsub fun I _ _ => pow_nonneg ht.le _
    have hmul := mul_le_mul_of_nonneg_right hle_Z ht.le
    have : (W_in v + W_in v / t) * t = W_in v * (1 + t) := by field_simp [ht.ne']; ring
    linarith
  -- Key per-vertex inequality for GOOD vertices `v ∉ V_bad`
  have hper_v : ∀ v : Fin N, v ∉ V_bad →
      (1 + t) * W_in v / t + (∑ w ∈ G.neighborFinset v, W_in w) / R ≤ Z := by
    intro v hv_good
    let closedN := insert v (G.neighborFinset v)
    let proj : Finset (Fin N) → Finset (Fin N) := fun I => I \ closedN
    let Jset := (indepSets G).image proj
    have hZ_eq : Z = ∑ J ∈ Jset, ∑ I ∈ (indepSets G).filter (fun I => proj I = J), t ^ I.card :=
      (Finset.sum_fiberwise_of_maps_to (fun I hI => mem_image_of_mem proj hI) _).symm
    have hWin_eq : W_in v = ∑ J ∈ Jset, ∑ I ∈ ((indepSets G).filter (v ∈ ·)).filter (fun I => proj I = J), t ^ I.card :=
      (Finset.sum_fiberwise_of_maps_to (fun I hI => mem_image_of_mem proj (mem_filter.mp hI).1) _).symm
    have hN_eq : ∑ w ∈ G.neighborFinset v, W_in w =
        ∑ J ∈ Jset, ∑ I ∈ (indepSets G).filter (fun I => proj I = J), ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card := by
      have hswap : ∀ w ∈ G.neighborFinset v, W_in w =
          ∑ I ∈ indepSets G, (if w ∈ I then (1 : ℝ) else 0) * t ^ I.card := fun w _ => by
        dsimp [W_in]; rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
      calc ∑ w ∈ G.neighborFinset v, W_in w
          = ∑ w ∈ G.neighborFinset v, ∑ I ∈ indepSets G, (if w ∈ I then (1 : ℝ) else 0) * t ^ I.card :=
            Finset.sum_congr rfl hswap
        _ = ∑ I ∈ indepSets G, (∑ w ∈ G.neighborFinset v, if w ∈ I then (1 : ℝ) else 0) * t ^ I.card := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun I _ => (Finset.sum_mul _ _ _).symm
        _ = ∑ I ∈ indepSets G, ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card := by
            refine Finset.sum_congr rfl fun I _ => ?_
            congr 1
            rw [Finset.sum_boole]
            congr 2; ext w; simp [and_comm]
        _ = ∑ J ∈ Jset, ∑ I ∈ (indepSets G).filter (fun I => proj I = J), ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card :=
            (Finset.sum_fiberwise_of_maps_to (fun I hI => mem_image_of_mem proj hI) _).symm
    rw [hZ_eq, hWin_eq, hN_eq, Finset.mul_sum, sum_div_eq, sum_div_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    let U : Finset (Fin N) := (G.neighborFinset v).filter (fun w => ∀ u ∈ J, ¬ G.Adj w u)
    let H := G.induce (↑U : Set (Fin N))
    have hU_sub : U ⊆ G.neighborFinset v := Finset.filter_subset _ _
    have hJ_in : J ∈ indepSets G := by
      rcases mem_image.mp hJ with ⟨I, hI, rfl⟩
      exact mem_indepSets_iff.mpr fun a ha b hb =>
        mem_indepSets_iff.mp hI a (mem_sdiff.mp ha).1 b (mem_sdiff.mp hb).1
    have hJ_disj : Disjoint J closedN := Finset.disjoint_left.mpr fun a ha hcl => by
      rcases mem_image.mp hJ with ⟨I, _, rfl⟩
      exact (mem_sdiff.mp ha).2 hcl
    have hJ_no_nbr : ∀ u ∈ J, ¬ G.Adj v u := by
      intro u hu hadj
      exact Finset.disjoint_left.mp hJ_disj hu (mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hadj))
    -- Case split on whether `v` can be added to `J`, i.e., always yes because `hJ_no_nbr`!
    -- Partition fiber `proj I = J` into `v ∈ I` (unique set `insert v J`!) and `v ∉ I` (bijects with `indepSets H`!).
    have hfib_in : ∑ I ∈ ((indepSets G).filter (v ∈ ·)).filter (fun I => proj I = J), t ^ I.card =
        t * t ^ J.card := by
      have hset : ((indepSets G).filter (v ∈ ·)).filter (fun I => proj I = J) = {insert v J} := by
        ext I; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨⟨hI, hvI⟩, hpI⟩
          ext x
          by_cases hxc : x ∈ closedN
          · rcases mem_insert.mp hxc with rfl | hxn
            · simp [hvI]
            · have hxI : x ∉ I := fun hxI' =>
                (mem_indepSets_iff.mp hI) v hvI x hxI' ((G.mem_neighborFinset v x).mp hxn)
              have hxJ : x ∉ J := fun hxJ' => Finset.disjoint_left.mp hJ_disj hxJ' hxc
              simp [hxI, hxJ, (G.ne_of_adj ((G.mem_neighborFinset v x).mp hxn)).symm]
          · have hx_eq : x ∈ I ↔ x ∈ J := by
              rw [← hpI]; simp [proj, hxc]
            have hxv : x ≠ v := fun e => hxc (e ▸ mem_insert_self v _)
            simp [hx_eq, hxv]
        · rintro rfl
          have hmem : insert v J ∈ indepSets G := by
            refine mem_indepSets_iff.mpr fun a ha b hb => ?_
            rcases mem_insert.mp ha with rfl | haJ <;> rcases mem_insert.mp hb with rfl | hbJ
            · exact G.loopless.irrefl _
            · exact hJ_no_nbr b hbJ
            · exact fun h => hJ_no_nbr a haJ h.symm
            · exact mem_indepSets_iff.mp hJ_in a haJ b hbJ
          have hp : proj (insert v J) = J := by
            ext x; simp only [proj, mem_sdiff, mem_insert]
            constructor
            · rintro ⟨rfl | hxJ, hxc⟩
              · exact (hxc (mem_insert_self x _)).elim
              · exact hxJ
            · intro hxJ; exact ⟨Or.inr hxJ, Finset.disjoint_left.mp hJ_disj hxJ⟩
          exact ⟨⟨hmem, mem_insert_self v J⟩, hp⟩
      rw [hset, Finset.sum_singleton, Finset.card_insert_of_notMem (fun h => Finset.disjoint_left.mp hJ_disj h (mem_insert_self v _)), pow_succ']
    have hfib_out : ∀ (g : ℕ → ℝ),
        ∑ I ∈ ((indepSets G).filter (v ∉ ·)).filter (fun I => proj I = J), g (I ∩ G.neighborFinset v).card * t ^ I.card =
        t ^ J.card * ∑ K ∈ indepSets H, g K.card * t ^ K.card := by
      intro g
      rw [Finset.mul_sum]
      refine Finset.sum_bij
        (fun I _ => (I ∩ U).subtype (· ∈ U)) ?_ ?_ ?_ ?_
      · intro I hI
        have hI_in := (mem_filter.mp (mem_filter.mp hI).1).1
        exact mem_indepSets_iff.mpr fun a ha b hb =>
          mem_indepSets_iff.mp hI_in a.val (mem_inter.mp (mem_subtype.mp ha)).1 b.val (mem_inter.mp (mem_subtype.mp hb)).1
      · intro I1 h1 I2 h2 heq
        have hp1 := (mem_filter.mp h1).2
        have hp2 := (mem_filter.mp h2).2
        have hv1 := (mem_filter.mp (mem_filter.mp h1).1).2
        have hv2 := (mem_filter.mp (mem_filter.mp h2).1).2
        have hI1_in := (mem_filter.mp (mem_filter.mp h1).1).1
        have hI2_in := (mem_filter.mp (mem_filter.mp h2).1).1
        ext x
        by_cases hxN : x ∈ G.neighborFinset v
        · by_cases hxU : x ∈ U
          · have := Finset.ext_iff.mp heq ⟨x, hxU⟩
            simpa [hxU] using this
          · have hnot : ∀ I ∈ indepSets G, proj I = J → x ∉ I := fun I hII hpI hxI => by
              apply hxU; refine mem_filter.mpr ⟨hxN, fun u hu => ?_⟩
              have huI : u ∈ I := by rw [← hpI] at hu; exact (mem_sdiff.mp hu).1
              exact (mem_indepSets_iff.mp hII) x hxI u huI
            simp [hnot I1 hI1_in hp1, hnot I2 hI2_in hp2]
        · by_cases hxv : x = v
          · subst hxv; simp [hv1, hv2]
          · have hxc : x ∉ closedN := fun h => by rcases mem_insert.mp h with rfl | h2; exact hxv rfl; exact hxN h2
            rw [← hp1] at hp2
            have := Finset.ext_iff.mp hp2 x
            simpa [proj, hxc] using this.symm
      · intro K hK
        let KU : Finset (Fin N) := K.image Subtype.val
        have hKU_sub : KU ⊆ U := fun x hx => by
          rcases mem_image.mp hx with ⟨a, _, rfl⟩; exact a.property
        have hKU_disj : Disjoint KU J := Finset.disjoint_left.mpr fun x hxK hxJ =>
          Finset.disjoint_left.mp hJ_disj hxJ (mem_insert_of_mem (hU_sub (hKU_sub hxK)))
        have hI_in : KU ∪ J ∈ indepSets G := by
          refine mem_indepSets_iff.mpr fun a ha b hb => ?_
          rcases mem_union.mp ha with haK | haJ <;> rcases mem_union.mp hb with hbK | hbJ
          · rcases mem_image.mp haK with ⟨a', ha', rfl⟩
            rcases mem_image.mp hbK with ⟨b', hb', rfl⟩
            exact mem_indepSets_iff.mp hK a' ha' b' hb'
          · exact (mem_filter.mp (hKU_sub haK)).2 b hbJ
          · exact fun h => (mem_filter.mp (hKU_sub hbK)).2 a haJ h.symm
          · exact mem_indepSets_iff.mp hJ_in a haJ b hbJ
        have hv_not : v ∉ KU ∪ J := fun h => by
          rcases mem_union.mp h with hK' | hJ'
          · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (hU_sub (hKU_sub hK')))
          · exact Finset.disjoint_left.mp hJ_disj hJ' (mem_insert_self v _)
        have hp_eq : proj (KU ∪ J) = J := by
          ext x; simp only [proj, mem_sdiff, mem_union]
          constructor
          · rintro ⟨hxK | hxJ, hxc⟩
            · exact (hxc (mem_insert_of_mem (hU_sub (hKU_sub hxK)))).elim
            · exact hxJ
          · intro hxJ; exact ⟨Or.inr hxJ, Finset.disjoint_left.mp hJ_disj hxJ⟩
        refine ⟨KU ∪ J, mem_filter.mpr ⟨mem_filter.mpr ⟨hI_in, hv_not⟩, hp_eq⟩, ?_⟩
        ext a; simp only [mem_subtype, mem_inter, mem_union, KU, mem_image]
        constructor
        · rintro ⟨⟨b, hb, hba⟩ | haJ, _⟩
          · exact (Subtype.ext hba) ▸ hb
          · exact (Finset.disjoint_left.mp hJ_disj haJ (mem_insert_of_mem (hU_sub a.property))).elim
        · intro ha; exact ⟨Or.inl ⟨a, ha, rfl⟩, a.property⟩
      · intro I hI
        have hI_in := (mem_filter.mp (mem_filter.mp hI).1).1
        have hpI := (mem_filter.mp hI).2
        have hvI := (mem_filter.mp (mem_filter.mp hI).1).2
        have hIU_eq : I ∩ G.neighborFinset v = I ∩ U := by
          ext x; simp only [mem_inter, U, mem_filter]
          constructor
          · rintro ⟨hxI, hxN⟩
            refine ⟨hxI, hxN, fun u hu => ?_⟩
            have huI : u ∈ I := by rw [← hpI] at hu; exact (mem_sdiff.mp hu).1
            exact mem_indepSets_iff.mp hI_in x hxI u huI
          · rintro ⟨hxI, hxN, _⟩; exact ⟨hxI, hxN⟩
        have hsub_card : ((I ∩ U).subtype (· ∈ U)).card = (I ∩ U).card := by
          rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun x hx => (mem_inter.mp hx).2]
        have hI_split : I = (I ∩ U) ∪ J := by
          ext x; simp only [mem_union, mem_inter]
          by_cases hxc : x ∈ closedN
          · rcases mem_insert.mp hxc with rfl | hxN
            · exact ⟨fun h => (hvI h).elim, fun h => by
                rcases h with h1 | h2
                · exact (hvI h1.1).elim
                · exact (Finset.disjoint_left.mp hJ_disj h2 hxc).elim⟩
            · have hxJ : x ∉ J := fun h => Finset.disjoint_left.mp hJ_disj h hxc
              simp only [hxJ, or_false]
              exact ⟨fun hxI => ⟨hxI, (mem_inter.mp (hIU_eq ▸ mem_inter.mpr ⟨hxI, hxN⟩)).2⟩, fun h => h.1⟩
          · have hxJ : x ∈ I ↔ x ∈ J := by rw [← hpI]; simp [proj, hxc]
            have hxU : x ∉ U := fun h => hxc (mem_insert_of_mem (hU_sub h))
            simp [hxU, hxJ]
        have hdisj_IU : Disjoint (I ∩ U) J :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            Finset.disjoint_left.mp hJ_disj hx2 (mem_insert_of_mem (hU_sub (mem_inter.mp hx1).2))
        have hcard_I : I.card = (I ∩ U).card + J.card := by
          conv_lhs => rw [hI_split]
          exact Finset.card_union_of_disjoint hdisj_IU
        rw [hIU_eq, hsub_card, hcard_I, pow_add]
        ring
    have hZ_fib : ∑ I ∈ (indepSets G).filter (fun I => proj I = J), t ^ I.card =
        t ^ J.card * (t + indepPoly H t) := by
      have hp := (Finset.sum_filter_add_sum_filter_not ((indepSets G).filter (fun I => proj I = J))
        (v ∈ ·) (fun I => t ^ I.card)).symm
      have heq1 : ((indepSets G).filter (fun I => proj I = J)).filter (v ∈ ·) =
          ((indepSets G).filter (v ∈ ·)).filter (fun I => proj I = J) := by
        ext I; simp only [mem_filter]; tauto
      have heq2 : ((indepSets G).filter (fun I => proj I = J)).filter (v ∉ ·) =
          ((indepSets G).filter (v ∉ ·)).filter (fun I => proj I = J) := by
        ext I; simp only [mem_filter]; tauto
      rw [hp, heq1, heq2, hfib_in]
      have ho := hfib_out (fun _ => 1)
      simp only [one_mul] at ho
      rw [ho]; unfold indepPoly; ring
    have hN_fib : ∑ I ∈ (indepSets G).filter (fun I => proj I = J), ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card =
        t ^ J.card * (t * indepPolyDeriv H t) := by
      have hp := (Finset.sum_filter_add_sum_filter_not ((indepSets G).filter (fun I => proj I = J))
        (v ∈ ·) (fun I => ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card)).symm
      have hzero : ∑ I ∈ ((indepSets G).filter (fun I => proj I = J)).filter (v ∈ ·),
          ((I ∩ G.neighborFinset v).card : ℝ) * t ^ I.card = 0 := by
        refine Finset.sum_eq_zero fun I hI => ?_
        have hvI := (mem_filter.mp hI).2
        have hI_in := (mem_filter.mp (mem_filter.mp hI).1).1
        have hem : I ∩ G.neighborFinset v = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          exact (mem_indepSets_iff.mp hI_in) v hvI w (mem_inter.mp hw).1 ((G.mem_neighborFinset v w).mp (mem_inter.mp hw).2)
        simp [hem]
      have heq2 : ((indepSets G).filter (fun I => proj I = J)).filter (v ∉ ·) =
          ((indepSets G).filter (v ∉ ·)).filter (fun I => proj I = J) := by
        ext I; simp only [mem_filter]; tauto
      rw [hp, hzero, zero_add, heq2, hfib_out (fun n => (n : ℝ)), ← t_mul_indepPolyDeriv]
    rw [hfib_in, hZ_fib, hN_fib]
    have hcc_J := hcc v hv_good U hU_sub t ht
    have htJ_nn : 0 ≤ t ^ J.card := pow_nonneg ht.le _
    have hcalc : (1 + t) * (t * t ^ J.card) / t + t ^ J.card * (t * indepPolyDeriv H t) / R =
        t ^ J.card * ((1 + t) + t * indepPolyDeriv H t / R) := by
      field_simp [ht.ne', hR_pos.ne']
    rw [hcalc]
    refine mul_le_mul_of_nonneg_left ?_ htJ_nn
    have hdiv_cc : t * indepPolyDeriv H t / R ≤ indepPoly H t - 1 := by
      rw [div_le_iff₀ hR_pos]; linarith
    linarith
  -- Sum `hper_v` over good vertices `univ \ V_bad`, and add `(1 + t) * W_in v / t ≤ Z` for `v ∈ V_bad`!
  have hsum_good := Finset.sum_le_sum (s := univ \ V_bad) fun v hv => hper_v v (mem_sdiff.mp hv).2
  rw [Finset.sum_add_distrib, ← sum_div_eq, ← sum_div_eq, Finset.sum_const, nsmul_eq_mul] at hsum_good
  have hsum_bad : ∑ v ∈ V_bad, (1 + t) * W_in v / t ≤ (V_bad.card : ℝ) * Z := by
    calc ∑ v ∈ V_bad, (1 + t) * W_in v / t
        ≤ ∑ _v ∈ V_bad, Z := Finset.sum_le_sum fun v _ => by
          rw [div_le_iff₀ ht]; linarith [hW_in_le v]
      _ = (V_bad.card : ℝ) * Z := by simp
  have hcard_split : ((univ \ V_bad).card : ℝ) + (V_bad.card : ℝ) = (N : ℝ) := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V_bad)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact_mod_cast h
  have hsum_Win : ∑ v : Fin N, W_in v = t * indepPolyDeriv G t := by
    rw [t_mul_indepPolyDeriv]
    calc ∑ v : Fin N, W_in v
        = ∑ v : Fin N, ∑ I ∈ indepSets G, (if v ∈ I then (1 : ℝ) else 0) * t ^ I.card :=
          Finset.sum_congr rfl fun v _ => by
            dsimp [W_in]; rw [Finset.sum_filter]
            exact Finset.sum_congr rfl fun I _ => by split_ifs <;> ring
      _ = ∑ I ∈ indepSets G, (∑ v : Fin N, if v ∈ I then (1 : ℝ) else 0) * t ^ I.card := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun I _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ I ∈ indepSets G, (I.card : ℝ) * t ^ I.card := by
          refine Finset.sum_congr rfl fun I _ => ?_
          congr 1; rw [Finset.sum_boole]; simp
  have hsum_nbr_good : ∑ v ∈ univ \ V_bad, ∑ w ∈ G.neighborFinset v, W_in w =
      ∑ w : Fin N, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w := by
    calc ∑ v ∈ univ \ V_bad, ∑ w ∈ G.neighborFinset v, W_in w
        = ∑ v ∈ univ \ V_bad, ∑ w : Fin N, (if G.Adj v w then W_in w else 0) :=
          Finset.sum_congr rfl fun v _ => by
            rw [← Finset.sum_filter]; congr 1; ext w; simp [mem_neighborFinset]
      _ = ∑ w : Fin N, ∑ v ∈ univ \ V_bad, (if G.Adj v w then W_in w else 0) := Finset.sum_comm
      _ = ∑ w : Fin N, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          have hf_eq : (univ \ V_bad).filter (fun v => G.Adj v w) = G.neighborFinset w \ V_bad := by
            ext v; simp [mem_neighborFinset, G.adj_comm, and_comm]
          rw [hf_eq]
  have hcross_le : ∑ w ∈ univ \ V_bad, ((G.neighborFinset w ∩ V_bad).card : ℝ) * W_in w ≤
      (d : ℝ) * (V_bad.card : ℝ) * (t * Z / (1 + t)) := by
    have h1 : ∑ w ∈ univ \ V_bad, ((G.neighborFinset w ∩ V_bad).card : ℝ) * W_in w ≤
        (∑ w ∈ univ \ V_bad, ((G.neighborFinset w ∩ V_bad).card : ℝ)) * (t * Z / (1 + t)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]; exact hW_in_le w
    have h2 : ∑ w ∈ univ \ V_bad, (G.neighborFinset w ∩ V_bad).card ≤ d * V_bad.card := by
      calc ∑ w ∈ univ \ V_bad, (G.neighborFinset w ∩ V_bad).card
          = ∑ w ∈ univ \ V_bad, ∑ u ∈ V_bad, if G.Adj w u then 1 else 0 :=
            Finset.sum_congr rfl fun w _ => by
              rw [← Finset.card_filter]; congr 1; ext u; simp [mem_neighborFinset, and_comm]
        _ = ∑ u ∈ V_bad, ∑ w ∈ univ \ V_bad, if G.Adj w u then 1 else 0 := Finset.sum_comm
        _ ≤ ∑ u ∈ V_bad, G.degree u := by
            refine Finset.sum_le_sum fun u _ => ?_
            rw [← Finset.card_filter]
            exact Finset.card_le_card fun w hw => (G.mem_neighborFinset u w).mpr (mem_filter.mp hw).2.symm
        _ ≤ ∑ _u ∈ V_bad, d := Finset.sum_le_sum fun u hu => hdeg_bad u hu
        _ = d * V_bad.card := by simp [mul_comm]
    calc _ ≤ (∑ w ∈ univ \ V_bad, ((G.neighborFinset w ∩ V_bad).card : ℝ)) * (t * Z / (1 + t)) := h1
      _ ≤ ((d * V_bad.card : ℕ) : ℝ) * (t * Z / (1 + t)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h2) (by positivity)
      _ = (d : ℝ) * (V_bad.card : ℝ) * (t * Z / (1 + t)) := by push_cast; ring
  have hbad_ub : ∑ w ∈ V_bad, W_in w ≤ (V_bad.card : ℝ) * (t * Z / (1 + t)) := by
    calc ∑ w ∈ V_bad, W_in w
        ≤ ∑ _w ∈ V_bad, (t * Z / (1 + t)) :=
          Finset.sum_le_sum fun w _ => by
            rw [le_div_iff₀ (by linarith : (0 : ℝ) < 1 + t)]
            exact hW_in_le w
      _ = (V_bad.card : ℝ) * (t * Z / (1 + t)) := by simp
  have hdeg_lb : (d : ℝ) * (t * indepPolyDeriv G t - 2 * (V_bad.card : ℝ) * (t * Z / (1 + t))) ≤
      ∑ w : Fin N, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w := by
    have h1 : ∑ w ∈ univ \ V_bad, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w ≤
        ∑ w : Fin N, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ => pow_nonneg ht.le _)
    have h2 : ∑ w ∈ univ \ V_bad, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w =
        ∑ w ∈ univ \ V_bad, (G.degree w : ℝ) * W_in w -
        ∑ w ∈ univ \ V_bad, ((G.neighborFinset w ∩ V_bad).card : ℝ) * W_in w := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hsp := Finset.card_sdiff_add_card_inter (G.neighborFinset w) V_bad
      have hsp_r : ((G.neighborFinset w \ V_bad).card : ℝ) + ((G.neighborFinset w ∩ V_bad).card : ℝ) =
          (G.degree w : ℝ) := by exact_mod_cast hsp
      have hsub_r : ((G.neighborFinset w \ V_bad).card : ℝ) =
          (G.degree w : ℝ) - ((G.neighborFinset w ∩ V_bad).card : ℝ) := by linarith
      rw [hsub_r, sub_mul]
    have h3 : (d : ℝ) * ∑ w ∈ univ \ V_bad, W_in w ≤ ∑ w ∈ univ \ V_bad, (G.degree w : ℝ) * W_in w := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_right
        (by exact_mod_cast hdeg w (mem_sdiff.mp hw).2)
        (Finset.sum_nonneg fun _ _ => pow_nonneg ht.le _)
    have h4 : ∑ w ∈ univ \ V_bad, W_in w = t * indepPolyDeriv G t - ∑ w ∈ V_bad, W_in w := by
      have := Finset.sum_union (Finset.disjoint_sdiff (s := V_bad) (t := univ)) (f := W_in)
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ _)] at this
      linarith [hsum_Win]
    have h5 : (d : ℝ) * (t * indepPolyDeriv G t - 2 * (V_bad.card : ℝ) * (t * Z / (1 + t))) =
        (d : ℝ) * (t * indepPolyDeriv G t - (V_bad.card : ℝ) * (t * Z / (1 + t))) -
        (d : ℝ) * (V_bad.card : ℝ) * (t * Z / (1 + t)) := by ring
    have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_left hbad_ub (t * indepPolyDeriv G t)) (Nat.cast_nonneg d)
    rw [h4] at h3
    linarith
  have hsum_in_all : (∑ v ∈ univ \ V_bad, (1 + t) * W_in v) / t + ∑ v ∈ V_bad, (1 + t) * W_in v / t =
      (1 + t) * indepPolyDeriv G t := by
    rw [← sum_div_eq, ← add_div, add_comm, ← Finset.sum_union (Finset.disjoint_sdiff (s := V_bad) (t := univ)),
        Finset.union_sdiff_of_subset (Finset.subset_univ _), ← Finset.mul_sum, hsum_Win]
    field_simp [ht.ne']
  rw [hsum_nbr_good] at hsum_good
  have hcomb : (1 + t) * indepPolyDeriv G t +
      (d : ℝ) * (t * indepPolyDeriv G t - 2 * (V_bad.card : ℝ) * (t * Z / (1 + t))) / R ≤
      (N : ℝ) * Z := by
    have hdiv_lb : (d : ℝ) * (t * indepPolyDeriv G t - 2 * (V_bad.card : ℝ) * (t * Z / (1 + t))) / R ≤
        (∑ w : Fin N, ((G.neighborFinset w \ V_bad).card : ℝ) * W_in w) / R :=
      div_le_div_of_nonneg_right hdeg_lb hR_pos.le
    have : ((univ \ V_bad).card : ℝ) * Z + (V_bad.card : ℝ) * Z = (N : ℝ) * Z := by
      rw [← add_mul, hcard_split]
    linarith
  -- Rearrange: `((d * t / R) + (1 + t)) * I' ≤ N * Z + (d * t / R) * 2 * |V_bad| * Z / (1 + t)`
  have hG_pos : 0 < (d : ℝ) * t / R + (1 + t) := by
    have : 0 ≤ (d : ℝ) * t / R := div_nonneg (mul_nonneg (Nat.cast_nonneg d) ht.le) hR_pos.le
    linarith
  have hdiv_G : ((d : ℝ) * t / R + (1 + t)) * indepPolyDeriv G t ≤
      (N : ℝ) * Z + ((d : ℝ) * t / R) * (2 * (V_bad.card : ℝ) * Z / (1 + t)) := by
    have heq1 : (d : ℝ) * (t * indepPolyDeriv G t - 2 * (V_bad.card : ℝ) * (t * Z / (1 + t))) / R =
        ((d : ℝ) * t / R) * indepPolyDeriv G t - ((d : ℝ) * t / R) * (2 * (V_bad.card : ℝ) * Z / (1 + t)) := by
      field_simp [hR_pos.ne', (by linarith : (1 + t) ≠ 0)]
    linarith
  have hkey : ((d : ℝ) * t / R + (1 + t)) * (indepPolyDeriv G t / Z) ≤
      (N : ℝ) + ((d : ℝ) * t / R + (1 + t)) * ((2 * V_bad.card : ℝ) / (1 + t)) := by
    have hmul : ((d : ℝ) * t / R + (1 + t)) * (indepPolyDeriv G t / Z) ≤
        (N : ℝ) + ((d : ℝ) * t / R) * ((2 * V_bad.card : ℝ) / (1 + t)) := by
      rw [mul_div_assoc', div_le_iff₀ hZ_pos]
      have : ((N : ℝ) + ((d : ℝ) * t / R) * ((2 * V_bad.card : ℝ) / (1 + t))) * Z =
          (N : ℝ) * Z + ((d : ℝ) * t / R) * (2 * (V_bad.card : ℝ) * Z / (1 + t)) := by ring
      linarith
    have hnn : 0 ≤ (1 + t) * ((2 * V_bad.card : ℝ) / (1 + t)) := by positivity
    linarith
  have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) t = 1 / ((d : ℝ) * t / R + (1 + t)) := by
    simp only [occF, ht.ne', ↓reduceIte, R, occR]
    have hQ : 1 < occQ (fun i => (s i : ℝ)) t := occQ_gt_one _ t (fun i => Nat.cast_nonneg _)
      (let ⟨i, hi⟩ := hpos; ⟨i, Nat.cast_pos.mpr hi⟩) ht
    have hL : 0 < occL (fun i => (s i : ℝ)) t := occL_pos _ t (fun i => Nat.cast_nonneg _)
      (let ⟨i, hi⟩ := hpos; ⟨i, Nat.cast_pos.mpr hi⟩) ht.le
    have hden : 0 < 1 - 1 / occQ (fun i => (s i : ℝ)) t := by rw [sub_pos, div_lt_one (by linarith)]; exact hQ
    congr 1; field_simp [ht.ne', hL.ne', hden.ne']
  rw [hoccF_eq, show (N : ℝ) * (1 / ((d : ℝ) * t / R + (1 + t))) = (N : ℝ) / ((d : ℝ) * t / R + (1 + t)) by ring]
  have hkey' : (indepPolyDeriv G t / Z) * ((d : ℝ) * t / R + (1 + t)) ≤
      (N : ℝ) + ((2 * V_bad.card : ℝ) / (1 + t)) * ((d : ℝ) * t / R + (1 + t)) := by
    rw [mul_comm (indepPolyDeriv G t / Z), mul_comm ((2 * V_bad.card : ℝ) / (1 + t))]
    exact hkey
  have := (le_div_iff₀ hG_pos).mpr hkey'
  have hsplit_r : ((N : ℝ) + ((2 * V_bad.card : ℝ) / (1 + t)) * ((d : ℝ) * t / R + (1 + t))) / ((d : ℝ) * t / R + (1 + t)) =
      (N : ℝ) / ((d : ℝ) * t / R + (1 + t)) + (2 * V_bad.card : ℝ) / (1 + t) := by
    field_simp [hG_pos.ne']
  linarith

/-- **Integral Clique-Cover Occupancy Theorem** (left-Riemann bound on `M` subintervals):
For any `lam > 0` and `M ≥ 1` (`h = lam / M`),
`I(G, lam) ≤ (1 + lam)^(2 * |V_bad|) * exp(N * h * ∑_{j=0}^{M-1} occF(s, d, j * h))`. -/
theorem clique_cover_occupancy_integral_bound {N k : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (V_bad : Finset (Fin N)) (d : ℕ) (s : Fin k → ℕ) (hpos : ∃ i, 0 < s i)
    (hdeg : ∀ v : Fin N, v ∉ V_bad → d ≤ G.degree v)
    (hdeg_bad : ∀ u : Fin N, u ∈ V_bad → G.degree u ≤ d)
    (hcc : ∀ v : Fin N, v ∉ V_bad → ∀ U : Finset (Fin N), U ⊆ G.neighborFinset v →
      ∀ t : ℝ, 0 < t →
      t * indepPolyDeriv (G.induce (↑U : Set (Fin N))) t ≤
      occR (fun i => (s i : ℝ)) t * (indepPoly (G.induce (↑U : Set (Fin N))) t - 1))
    {lam : ℝ} (hlam : 0 < lam) {M : ℕ} (hM : 1 ≤ M) :
    indepPoly G lam ≤
    (1 + lam) ^ (2 * V_bad.card) *
    Real.exp ((N : ℝ) * (lam / (M : ℝ)) *
      ∑ j ∈ range M, occF (fun i => (s i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (M : ℝ)))) := by
  let h : ℝ := lam / (M : ℝ)
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh_pos : 0 < h := div_pos hlam hM_pos
  have hstep : ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      Real.log (indepPoly G b) - (2 * V_bad.card : ℝ) * Real.log (1 + b) - (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) a * b ≤
      Real.log (indepPoly G a) - (2 * V_bad.card : ℝ) * Real.log (1 + a) - (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) a * a := by
    intro a b ha hab
    let φ : ℝ → ℝ := fun t =>
      Real.log (indepPoly G t) - (2 * V_bad.card : ℝ) * Real.log (1 + t) -
      (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) a * t
    have hZ_pos : ∀ t ∈ Set.Icc a b, 0 < indepPoly G t := fun t ht =>
      lt_of_lt_of_le zero_lt_one (indepPoly_ge_one G (ha.trans ht.1))
    have h1t_pos : ∀ t ∈ Set.Icc a b, 0 < 1 + t := fun t ht => by linarith [ha.trans ht.1]
    have hderiv : ∀ t ∈ Set.Icc a b, HasDerivAt φ
        (indepPolyDeriv G t / indepPoly G t - (2 * V_bad.card : ℝ) / (1 + t) -
          (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) a) t := by
      intro t ht
      have h1 := (hasDerivAt_indepPoly G t).log (hZ_pos t ht).ne'
      have h2 := ((hasDerivAt_id t).const_add 1).log (h1t_pos t ht).ne' |>.const_mul (2 * V_bad.card : ℝ)
      have h3 := (hasDerivAt_id t).const_mul ((N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) a)
      have hraw := (h1.sub h2).sub h3
      exact (hraw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => by
        dsimp only [φ, Pi.sub_apply, id_eq])).congr_deriv (by
        simp only [id_eq]; ring)
    have hanti : AntitoneOn φ (Set.Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
      · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hti : a < t := by rw [interior_Icc] at ht; exact ht.1
        have ht_pos : 0 < t := lt_of_le_of_lt ha hti
        rw [(hderiv t (interior_subset ht)).deriv]
        have hpt := clique_cover_occupancy_pointwise G V_bad d s hpos hdeg hdeg_bad hcc ht_pos
        have hfa : occF (fun i => (s i : ℝ)) (d : ℝ) t ≤ occF (fun i => (s i : ℝ)) (d : ℝ) a :=
          occF_antitone (fun i => (s i : ℝ)) (d : ℝ) (fun i => Nat.cast_nonneg _)
            (let ⟨i, hi⟩ := hpos; ⟨i, Nat.cast_pos.mpr hi⟩) (Nat.cast_nonneg d)
            ha (ha.trans hti.le) hti.le
        have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
    exact hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have htel : ∀ m : ℕ,
      Real.log (indepPoly G ((m : ℝ) * h)) - (2 * V_bad.card : ℝ) * Real.log (1 + (m : ℝ) * h) ≤
      (N : ℝ) * h * ∑ j ∈ range m, occF (fun i => (s i : ℝ)) (d : ℝ) ((j : ℝ) * h) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, add_zero, Real.log_one, mul_zero, sub_zero, Finset.range_zero, Finset.sum_empty]
      have hI0 : indepPoly G 0 = 1 := by
        unfold indepPoly
        rw [Finset.sum_eq_single ∅]
        · simp
        · intro I _ hIne; simp [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hIne))]
        · intro h; exact (h (empty_mem_indepSets G)).elim
      simp [hI0]
    | succ m ih =>
      have hs := hstep ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)
        (mul_nonneg (Nat.cast_nonneg m) hh_pos.le)
        (by push_cast; linarith)
      rw [Finset.sum_range_succ, mul_add]
      have hdiff : ((m + 1 : ℕ) : ℝ) * h - (m : ℝ) * h = h := by push_cast; ring
      have hmul_sub : (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) ((m : ℝ) * h) * (((m + 1 : ℕ) : ℝ) * h) -
          (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) ((m : ℝ) * h) * ((m : ℝ) * h) =
          (N : ℝ) * h * occF (fun i => (s i : ℝ)) (d : ℝ) ((m : ℝ) * h) := by
        calc _ = (N : ℝ) * occF (fun i => (s i : ℝ)) (d : ℝ) ((m : ℝ) * h) * ((((m + 1 : ℕ) : ℝ) * h) - (m : ℝ) * h) := by ring
          _ = _ := by rw [hdiff]; ring
      linarith
  have hlog := htel M
  have hMh : (M : ℝ) * h = lam := by dsimp [h]; field_simp [hM_pos.ne']
  rw [hMh] at hlog
  have hZ_lam : 0 < indepPoly G lam := lt_of_lt_of_le zero_lt_one (indepPoly_ge_one G hlam.le)
  have h1l_pos : 0 < 1 + lam := by linarith
  have hlog_le : Real.log (indepPoly G lam) ≤
      Real.log ((1 + lam) ^ (2 * V_bad.card) *
        Real.exp ((N : ℝ) * h * ∑ j ∈ range M, occF (fun i => (s i : ℝ)) (d : ℝ) ((j : ℝ) * h))) := by
    rw [Real.log_mul (pow_pos h1l_pos _).ne' (Real.exp_pos _).ne',
        Real.log_pow, Real.log_exp]
    push_cast; linarith
  exact (Real.log_le_log_iff hZ_lam (mul_pos (pow_pos h1l_pos _) (Real.exp_pos _))).mp hlog_le

/-! ### Section 4: Conflict Graph `G_A` Structure (`s_1 = 9`, `|V_bad| ≤ 320`) -/

/-- Difference set `D(A) = {a - b : a, b ∈ A, a ≠ b} ⊆ ZMod N`. -/
def diffSet (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).filter (fun p => p.1 ≠ p.2) |>.image (fun p => p.1 - p.2)

/-- Sum set `S(A) = {a + b : a, b ∈ A} ⊆ ZMod N` (including `2a`). -/
def sumSet (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N) :=
  (A ×ˢ A).image (fun p => p.1 + p.2)

/-- Conflict graph `G_A` on `ZMod N`: `x ~ y` iff `x ≠ y ∧ (x - y ∈ D(A) ∨ x + y ∈ S(A))`. -/
def conflictGraph (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : SimpleGraph (ZMod N) where
  Adj x y := x ≠ y ∧ (x - y ∈ diffSet N A ∨ x + y ∈ sumSet N A)
  symm := ⟨fun x y => by
    rintro ⟨hne, hdiff | hsum⟩
    · refine ⟨hne.symm, Or.inl ?_⟩
      rcases mem_image.mp hdiff with ⟨⟨a, b⟩, hab, hsub⟩
      refine mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2, (mem_product.mp (mem_filter.mp hab).1).1⟩, (mem_filter.mp hab).2.symm⟩, ?_⟩
      have : b - a = -(a - b) := by ring
      rw [this, hsub]; ring
    · exact ⟨hne.symm, Or.inr (by rwa [add_comm])⟩⟩
  loopless := ⟨fun x hx => hx.1 rfl⟩

instance (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : DecidableRel (conflictGraph N A).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ (x - y ∈ diffSet N A ∨ x + y ∈ sumSet N A)))

/-- Clique `C_b(x) = {x + a - b : a ∈ A \ {b}} ∪ {a + b - x : a ∈ A}` (size `≤ 9`). -/
def cliqueCoverA (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (x b : ZMod N) : Finset (ZMod N) :=
  ((A.erase b).image (fun a => x + a - b) ∪ A.image (fun a => a + b - x)).erase x

/-- Bad vertex set `V_bad(A) = A ∪ {x : 2x ∈ S(A)} ∪ {x : 2x ∈ S(A) - D(A)}` (`|V_bad| ≤ 320`). -/
def vBad (N : ℕ) [NeZero N] (A : Finset (ZMod N)) : Finset (ZMod N) :=
  A ∪ univ.filter (fun x => x + x ∈ sumSet N A) ∪
    univ.filter (fun x => ∃ s ∈ sumSet N A, ∃ d ∈ diffSet N A, x + x = s - d)

private lemma eq_of_two_mul_eq_odd {N : ℕ} [NeZero N] (hodd : Odd N) {x y : ZMod N}
    (h : x + x = y + y) : x = y := by
  have h2 : (2 : ZMod N) * (x - y) = 0 := by
    calc (2 : ZMod N) * (x - y) = (x + x) - (y + y) := by ring
      _ = 0 := sub_eq_zero.mpr h
  rcases hodd with ⟨k, rfl⟩
  have hunit : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = 1 := by
    have : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) := by
      push_cast; ring
    rw [this]; simp
  have hzero : x - y = 0 := by
    calc x - y = 1 * (x - y) := (one_mul _).symm
      _ = (((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2) * (x - y) := by rw [hunit]
      _ = ((k + 1 : ℕ) : ZMod (2 * k + 1)) * ((2 : ZMod (2 * k + 1)) * (x - y)) := by ring
      _ = 0 := by rw [h2, mul_zero]
  exact sub_eq_zero.mp hzero

/-- Every `C_b(x)` (`b ∈ A`) is a clique of size `≤ 9` in `G_A`, and `⋃_{b ∈ A} C_b(x) = N(x)`. -/
theorem conflictGraph_clique_cover {N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (hA : A.card = 5) (x : ZMod N) :
    (∀ b ∈ A, (cliqueCoverA N A x b).card ≤ 9) ∧
    (∀ b ∈ A, ∀ u ∈ cliqueCoverA N A x b, ∀ v ∈ cliqueCoverA N A x b, u ≠ v →
      (conflictGraph N A).Adj u v) ∧
    (A.biUnion (cliqueCoverA N A x) = (conflictGraph N A).neighborFinset x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    calc (cliqueCoverA N A x b).card
        ≤ ((A.erase b).image (fun a => x + a - b) ∪ A.image (fun a => a + b - x)).card :=
          Finset.card_erase_le
      _ ≤ ((A.erase b).image (fun a => x + a - b)).card + (A.image (fun a => a + b - x)).card :=
          Finset.card_union_le _ _
      _ ≤ (A.erase b).card + A.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 4 + 5 := by rw [Finset.card_erase_of_mem hb, hA]
      _ = 9 := rfl
  · intro b hb u hu v hv huv
    have hu' := (mem_erase.mp hu).2
    have hv' := (mem_erase.mp hv).2
    refine ⟨huv, ?_⟩
    rcases mem_union.mp hu' with hu1 | hu2 <;> rcases mem_union.mp hv' with hv1 | hv2
    · rcases mem_image.mp hu1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp hv1 with ⟨a2, ha2, rfl⟩
      have ha12 : a1 ≠ a2 := fun e => huv (by simp [e])
      left; refine mem_image.mpr ⟨(a1, a2), mem_filter.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase ha1, mem_of_mem_erase ha2⟩, ha12⟩, by ring⟩
    · rcases mem_image.mp hu1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp hv2 with ⟨a2, ha2, rfl⟩
      right; refine mem_image.mpr ⟨(a1, a2), mem_product.mpr ⟨mem_of_mem_erase ha1, ha2⟩, by ring⟩
    · rcases mem_image.mp hu2 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp hv1 with ⟨a2, ha2, rfl⟩
      right; refine mem_image.mpr ⟨(a2, a1), mem_product.mpr ⟨mem_of_mem_erase ha2, ha1⟩, by ring⟩
    · rcases mem_image.mp hu2 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp hv2 with ⟨a2, ha2, rfl⟩
      have ha12 : a1 ≠ a2 := fun e => huv (by simp [e])
      left; refine mem_image.mpr ⟨(a1, a2), mem_filter.mpr ⟨mem_product.mpr ⟨ha1, ha2⟩, ha12⟩, by ring⟩
  · ext y; simp only [mem_biUnion, cliqueCoverA, mem_erase, mem_union, mem_image,
      SimpleGraph.mem_neighborFinset, ne_eq]
    constructor
    · rintro ⟨b, hb, hyx, ⟨a, ⟨hab, ha⟩, rfl⟩ | ⟨a, ha, rfl⟩⟩
      · refine ⟨Ne.symm hyx, Or.inl ?_⟩
        refine mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, Ne.symm hab⟩, by ring⟩
      · refine ⟨Ne.symm hyx, Or.inr ?_⟩
        refine mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, by ring⟩
    · rintro ⟨hxy, hdiff | hsum⟩
      · rcases mem_image.mp hdiff with ⟨⟨a, b⟩, hab, heq⟩
        have ha : a ∈ A := (mem_product.mp (mem_filter.mp hab).1).1
        have hb : b ∈ A := (mem_product.mp (mem_filter.mp hab).1).2
        have hne : a ≠ b := (mem_filter.mp hab).2
        exact ⟨a, ha, hxy.symm, Or.inl ⟨b, ⟨hne.symm, hb⟩, by linear_combination -heq⟩⟩
      · rcases mem_image.mp hsum with ⟨⟨a, b⟩, hab, heq⟩
        exact ⟨b, (mem_product.mp hab).2, hxy.symm, Or.inr ⟨a, (mem_product.mp hab).1, by linear_combination heq⟩⟩

/-- For odd `N` and any `5`-set `A ⊆ ZMod N`, `|V_bad(A)| ≤ 320`. -/
theorem card_vBad_le_320 {N : ℕ} [NeZero N] (hodd : Odd N) (A : Finset (ZMod N))
    (hA : A.card = 5) :
    (vBad N A).card ≤ 320 := by
  have hD_le : (diffSet N A).card ≤ 20 := by
    calc (diffSet N A).card
        ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := Finset.card_image_le
      _ = (A ×ˢ A).card - ((A ×ˢ A).filter (fun p => p.1 = p.2)).card := by
          have h := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun q => q.1 = q.2)
          have heq : (A ×ˢ A).filter (fun p => p.1 ≠ p.2) = (A ×ˢ A).filter (fun p => ¬ p.1 = p.2) := rfl
          rw [heq]; omega
      _ = 25 - 5 := by
          have hd : (A ×ˢ A).filter (fun p => p.1 = p.2) = A.image (fun a => (a, a)) := by
            ext ⟨a, b⟩; simp only [mem_filter, mem_product, mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
            · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
          rw [Finset.card_product, hA, hd, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hA]
      _ = 20 := rfl
  have hS_le : (sumSet N A).card ≤ 15 := by
    let up := (A ×ˢ A).filter (fun p => p.1.val ≤ p.2.val)
    have hsub : sumSet N A = up.image (fun p => p.1 + p.2) := by
      ext z; simp only [sumSet, up, mem_image, mem_filter, mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
        rcases le_total a.val b.val with h | h
        · exact ⟨(a, b), ⟨⟨ha, hb⟩, h⟩, rfl⟩
        · exact ⟨(b, a), ⟨⟨hb, ha⟩, h⟩, add_comm b a⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, _⟩, rfl⟩; exact ⟨(a, b), ⟨ha, hb⟩, rfl⟩
    have hdup : up.card + ((A ×ˢ A).filter (fun p => p.2.val < p.1.val)).card = 25 := by
      have h := Finset.card_filter_add_card_filter_not (s := A ×ˢ A) (p := fun p => p.1.val ≤ p.2.val)
      have hnot : (A ×ˢ A).filter (fun p => ¬ p.1.val ≤ p.2.val) = (A ×ˢ A).filter (fun p => p.2.val < p.1.val) := by
        ext p; simp [not_le]
      rw [hnot, Finset.card_product, hA] at h; exact h
    have hswap_eq : ((A ×ˢ A).filter (fun p => p.2.val < p.1.val)).card =
        ((A ×ˢ A).filter (fun p => p.1.val < p.2.val)).card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => by simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩)
        (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun p hp => ⟨(p.2, p.1), by simp only [mem_filter, mem_product] at hp ⊢; exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩, rfl⟩)
    have hdiag : up.card = ((A ×ˢ A).filter (fun p => p.1.val < p.2.val)).card + 5 := by
      have hsplit := Finset.card_filter_add_card_filter_not (s := up) (p := fun p => p.1.val = p.2.val)
      have h1 : up.filter (fun p => p.1.val = p.2.val) = A.image (fun a => (a, a)) := by
        ext ⟨a, b⟩; simp only [up, mem_filter, mem_product, mem_image]
        constructor
        · rintro ⟨⟨⟨ha, _⟩, _⟩, hv⟩; exact ⟨a, ha, Prod.ext rfl (ZMod.val_injective N (show a.val = b.val from hv))⟩
        · rintro ⟨a, ha, h⟩; cases h; exact ⟨⟨⟨ha, ha⟩, le_rfl⟩, rfl⟩
      have h2 : up.filter (fun p => ¬ p.1.val = p.2.val) = (A ×ˢ A).filter (fun p => p.1.val < p.2.val) := by
        ext ⟨a, b⟩; simp only [up, mem_filter, mem_product]
        constructor
        · rintro ⟨⟨hab, hle⟩, hne⟩; exact ⟨hab, lt_of_le_of_ne hle hne⟩
        · rintro ⟨hab, hlt⟩; exact ⟨⟨hab, hlt.le⟩, hlt.ne⟩
      rw [h1, h2, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), hA] at hsplit
      omega
    rw [hsub]
    calc (up.image (fun p => p.1 + p.2)).card ≤ up.card := Finset.card_image_le
      _ = 15 := by omega
  have h1 : (univ.filter (fun x : ZMod N => x + x ∈ sumSet N A)).card ≤ (sumSet N A).card := by
    refine Finset.card_le_card_of_injOn (fun x => x + x)
      (fun x hx => (mem_filter.mp hx).2) (fun _ _ _ _ h => eq_of_two_mul_eq_odd hodd h)
  let SD := (sumSet N A ×ˢ diffSet N A).image (fun p => p.1 - p.2)
  have hSD_le : SD.card ≤ (sumSet N A).card * (diffSet N A).card :=
    Finset.card_image_le.trans (by rw [Finset.card_product])
  have h2 : (univ.filter (fun x : ZMod N => ∃ s ∈ sumSet N A, ∃ d ∈ diffSet N A, x + x = s - d)).card ≤ SD.card := by
    refine Finset.card_le_card_of_injOn (fun x => x + x)
      (fun x hx => by
        rcases (mem_filter.mp hx).2 with ⟨s, hs, d, hd, hxsd⟩
        exact mem_image.mpr ⟨(s, d), mem_product.mpr ⟨hs, hd⟩, hxsd.symm⟩)
      (fun _ _ _ _ h => eq_of_two_mul_eq_odd hodd h)
  calc (vBad N A).card
      ≤ A.card + (univ.filter (fun x : ZMod N => x + x ∈ sumSet N A)).card +
          (univ.filter (fun x : ZMod N => ∃ s ∈ sumSet N A, ∃ d ∈ diffSet N A, x + x = s - d)).card := by
        unfold vBad
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    _ ≤ 5 + 15 + 15 * 20 := by
        have h1' : (univ.filter (fun x : ZMod N => x + x ∈ sumSet N A)).card ≤ 15 := h1.trans hS_le
        have h2' : (univ.filter (fun x : ZMod N => ∃ s ∈ sumSet N A, ∃ d ∈ diffSet N A, x + x = s - d)).card ≤ 300 :=
          h2.trans (hSD_le.trans (Nat.mul_le_mul hS_le hD_le))
        omega
    _ = 320 := rfl

/-- For every non-bad vertex `x ∉ V_bad(A)`, every clique `C_b(x)` (`b ∈ A`) has EXACT size `9`,
and `(conflictGraph N A).degree x = |D(A)| + |S(A)|`. -/
theorem conflictGraph_deg_good {N : ℕ} [NeZero N] (A : Finset (ZMod N))
    (hA : A.card = 5) {x : ZMod N} (hx : x ∉ vBad N A) :
    (∀ b ∈ A, (cliqueCoverA N A x b).card = 9) ∧
    (conflictGraph N A).degree x = (diffSet N A).card + (sumSet N A).card := by
  have hx_S : x + x ∉ sumSet N A := fun h =>
    hx (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
  have hx_SD : ∀ s ∈ sumSet N A, ∀ d ∈ diffSet N A, x + x ≠ s - d := fun s hs d hd h =>
    hx (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, s, hs, d, hd, h⟩))
  refine ⟨?_, ?_⟩
  · intro b hb
    let P1 := (A.erase b).image (fun a => x + a - b)
    let P2 := A.image (fun a => a + b - x)
    have h1_not : x ∉ P1 := fun h => by
      rcases mem_image.mp h with ⟨a, ha, heq⟩
      exact (mem_erase.mp ha).1 (by linear_combination heq)
    have h2_not : x ∉ P2 := fun h => by
      rcases mem_image.mp h with ⟨a, ha, heq⟩
      exact hx_S (mem_image.mpr ⟨(a, b), mem_product.mpr ⟨ha, hb⟩, by linear_combination heq⟩)
    have hdisj : Disjoint P1 P2 := Finset.disjoint_left.mpr fun y h1 h2 => by
      rcases mem_image.mp h1 with ⟨a1, ha1, rfl⟩
      rcases mem_image.mp h2 with ⟨a2, ha2, heq⟩
      have hd : a1 - b ∈ diffSet N A :=
        mem_image.mpr ⟨(a1, b), mem_filter.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase ha1, hb⟩, (mem_erase.mp ha1).1⟩, rfl⟩
      have hs : a2 + b ∈ sumSet N A :=
        mem_image.mpr ⟨(a2, b), mem_product.mpr ⟨ha2, hb⟩, rfl⟩
      exact hx_SD (a2 + b) hs (a1 - b) hd (by linear_combination -heq)
    have hP1c : P1.card = 4 := by
      rw [Finset.card_image_of_injective _ (fun a1 a2 h => by linear_combination h), Finset.card_erase_of_mem hb, hA]
    have hP2c : P2.card = 5 := by
      rw [Finset.card_image_of_injective _ (fun a1 a2 h => by linear_combination h), hA]
    have hnot : x ∉ P1 ∪ P2 := by simp [h1_not, h2_not]
    change ((P1 ∪ P2).erase x).card = 9
    rw [Finset.erase_eq_of_notMem hnot, Finset.card_union_of_disjoint hdisj, hP1c, hP2c]
  · let Q1 := (diffSet N A).image (fun d => x + d)
    let Q2 := (sumSet N A).image (fun s => s - x)
    have h1_not : x ∉ Q1 := fun h => by
      rcases mem_image.mp h with ⟨d, hd, heq⟩
      rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
      exact (mem_filter.mp hab).2 (by linear_combination heq)
    have h2_not : x ∉ Q2 := fun h => by
      rcases mem_image.mp h with ⟨s, hs, heq⟩
      have hxx : x + x = s := by linear_combination -heq
      exact hx_S (hxx.symm ▸ hs)
    have hdisj : Disjoint Q1 Q2 := Finset.disjoint_left.mpr fun y h1 h2 => by
      rcases mem_image.mp h1 with ⟨d, hd, rfl⟩
      rcases mem_image.mp h2 with ⟨s, hs, heq⟩
      exact hx_SD s hs d hd (by linear_combination -heq)
    have hnbr : (conflictGraph N A).neighborFinset x = Q1 ∪ Q2 := by
      ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, Q1, Q2, mem_image]
      change (x ≠ y ∧ (x - y ∈ diffSet N A ∨ x + y ∈ sumSet N A)) ↔
        ((∃ d ∈ diffSet N A, x + d = y) ∨ ∃ s ∈ sumSet N A, s - x = y)
      constructor
      · rintro ⟨_, hdiff | hsum⟩
        · left
          rcases mem_image.mp hdiff with ⟨⟨a, b⟩, hab, heq⟩
          refine ⟨b - a, mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2, (mem_product.mp (mem_filter.mp hab).1).1⟩, (mem_filter.mp hab).2.symm⟩, rfl⟩, by linear_combination -heq⟩
        · right; exact ⟨x + y, hsum, by ring⟩
      · rintro (⟨d, hd, rfl⟩ | ⟨s, hs, rfl⟩)
        · refine ⟨fun e => h1_not (e ▸ mem_image_of_mem _ hd), Or.inl ?_⟩
          rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
          refine mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2, (mem_product.mp (mem_filter.mp hab).1).1⟩, (mem_filter.mp hab).2.symm⟩, by ring⟩
        · refine ⟨fun e => h2_not (e ▸ mem_image_of_mem _ hs), Or.inr ?_⟩
          simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hs
    have hd_eq : (conflictGraph N A).degree x = ((conflictGraph N A).neighborFinset x).card := rfl
    rw [hd_eq, hnbr, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun a1 a2 h => by linear_combination h),
        Finset.card_image_of_injective _ (fun a1 a2 h => by linear_combination h)]

/-! ### Section 5: General Collatz–Wielandt Transfer-Matrix Bounds -/

/-- Matrix power `T^m` for `T : Fin n → Fin n → ℝ`. -/
def matPowR {n : ℕ} (T : Fin n → Fin n → ℝ) : ℕ → Fin n → Fin n → ℝ
  | 0, i, j => if i = j then 1 else 0
  | m + 1, i, j => ∑ l : Fin n, T i l * matPowR T m l j

lemma matPowR_nonneg {n : ℕ} (T : Fin n → Fin n → ℝ) (hT : ∀ i j, 0 ≤ T i j) :
    ∀ m i j, 0 ≤ matPowR T m i j
  | 0, i, j => by simp only [matPowR]; split_ifs <;> norm_num
  | m + 1, i, j => Finset.sum_nonneg fun l _ => mul_nonneg (hT i l) (matPowR_nonneg T hT m l j)

/-- Exact Collatz–Wielandt induction: `T v ≤ μ v ⟹ T^m v ≤ μ^m v`. -/
theorem cw_entry_pow_le {n : ℕ} (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (μ : ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hμ : 0 ≤ μ)
    (hcv : ∀ i, ∑ j : Fin n, T i j * v j ≤ μ * v i) :
    ∀ m i, ∑ j : Fin n, matPowR T m i j * v j ≤ μ ^ m * v i
  | 0, i => by simp [matPowR]
  | m + 1, i => by
    simp only [matPowR]
    calc ∑ j : Fin n, (∑ l : Fin n, T i l * matPowR T m l j) * v j
        = ∑ l : Fin n, T i l * ∑ j : Fin n, matPowR T m l j * v j := by
          simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ l : Fin n, T i l * (μ ^ m * v l) :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (cw_entry_pow_le T v μ hT hμ hcv m l) (hT i l)
      _ = μ ^ m * ∑ l : Fin n, T i l * v l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
      _ ≤ μ ^ m * (μ * v i) := mul_le_mul_of_nonneg_left (hcv i) (pow_nonneg hμ m)
      _ = μ ^ (m + 1) * v i := by rw [pow_succ]; ring

/-- 1-line Collatz–Wielandt trace bound: `Tr(T^m) ≤ n * μ^m`. -/
theorem cw_trace_le {n : ℕ} (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (μ : ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hv : ∀ i, 0 < v i) (hμ : 0 ≤ μ)
    (hcv : ∀ i, ∑ j : Fin n, T i j * v j ≤ μ * v i) (m : ℕ) :
    ∑ i : Fin n, matPowR T m i i ≤ (n : ℝ) * μ ^ m := by
  have hdiag : ∀ i : Fin n, matPowR T m i i ≤ μ ^ m := fun i => by
    have h1 : matPowR T m i i * v i ≤ ∑ j : Fin n, matPowR T m i j * v j :=
      Finset.single_le_sum (fun j _ => mul_nonneg (matPowR_nonneg T hT m i j) (hv j).le) (mem_univ i)
    have h2 := cw_entry_pow_le T v μ hT hμ hcv m i
    exact le_of_mul_le_mul_right (h1.trans h2) (hv i)
  calc ∑ i : Fin n, matPowR T m i i
      ≤ ∑ _i : Fin n, μ ^ m := Finset.sum_le_sum fun i _ => hdiag i
    _ = (n : ℝ) * μ ^ m := by simp

/-- 1-line Collatz–Wielandt open-path row-sum bound: `(T^m 1)_{s0} ≤ ((∑ v) / v_{s0}) * μ^m`. -/
theorem cw_row_sum_le {n : ℕ} (T : Fin n → Fin n → ℝ) (v : Fin n → ℝ) (μ : ℝ)
    (hT : ∀ i j, 0 ≤ T i j) (hμ : 0 ≤ μ)
    (hcv : ∀ i, ∑ j : Fin n, T i j * v j ≤ μ * v i)
    (s0 : Fin n) (vmin : ℝ) (hvmin : 0 < vmin) (hle : ∀ j, vmin ≤ v j) (m : ℕ) :
    ∑ j : Fin n, matPowR T m s0 j ≤ (v s0 / vmin) * μ ^ m := by
  have h1 : vmin * ∑ j : Fin n, matPowR T m s0 j ≤ ∑ j : Fin n, matPowR T m s0 j * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => by
      have := mul_le_mul_of_nonneg_left (hle j) (matPowR_nonneg T hT m s0 j)
      linarith
  have h2 := cw_entry_pow_le T v μ hT hμ hcv m s0
  rw [div_mul_eq_mul_div, le_div_iff₀ hvmin]
  linarith

/-! ### Section 6: Exact Pure-Kernel Verification of Critical High-Degree Bases -/

/-- Exact rational upper bound for `Real.exp u` (`0 ≤ u ≤ 2`, using `exp u = exp(u/2)^2`). -/
def expHalfUpperQ (u : ℚ) (n : ℕ) : ℚ :=
  let x := u / 2
  let s := (range n).sum (fun k => x ^ k / (k.factorial : ℚ))
  let tail := x ^ n * (n + 1 : ℚ) / ((n.factorial : ℚ) * (n : ℚ))
  (s + tail) ^ 2

theorem real_exp_le_expHalfUpperQ {u : ℚ} (h0 : 0 ≤ u) (h2 : u ≤ 2) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (u : ℝ) ≤ (expHalfUpperQ u n : ℝ) := by
  have hx0 : (0 : ℝ) ≤ ((u / 2 : ℚ) : ℝ) := by rw [Rat.cast_div]; norm_num; exact_mod_cast (div_nonneg h0 (by norm_num : (0 : ℚ) ≤ 2))
  have hx1 : ((u / 2 : ℚ) : ℝ) ≤ 1 := by rw [Rat.cast_div]; norm_num; exact_mod_cast (show u / 2 ≤ 1 by linarith)
  have hb := Real.exp_bound' hx0 hx1 hn
  have heq : Real.exp (u : ℝ) = Real.exp ((u / 2 : ℚ) : ℝ) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [heq]
  have hr : ((expHalfUpperQ u n : ℚ) : ℝ) =
      ((∑ k ∈ range n, ((u / 2 : ℚ) : ℝ) ^ k / (k.factorial : ℝ)) +
        ((u / 2 : ℚ) : ℝ) ^ n * ((n : ℝ) + 1) / ((n.factorial : ℝ) * (n : ℝ))) ^ 2 := by
    unfold expHalfUpperQ
    push_cast
    rfl
  rw [hr]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hb 2

/-- Pure `Nat` upper bound on `occF (s1NineProfile d) d t` with denominator `D = 10^6`. -/
def occFCeilNum (d : ℕ) (tNum tDen : ℕ) (D : ℕ) : ℕ :=
  let s := s1NineProfile d
  if tNum = 0 then D
  else
    -- Compute `occQ = ∏ (1 + s_i * tNum / tDen) = Qnum / Qden` and `occL = ∑ s_i * tDen / (tDen + s_i * tNum) = Lnum / Lden`
    let Qden := tDen ^ 5
    let Qnum := (tDen + s 0 * tNum) * (tDen + s 1 * tNum) * (tDen + s 2 * tNum) *
      (tDen + s 3 * tNum) * (tDen + s 4 * tNum)
    let p0 := tDen + s 0 * tNum
    let p1 := tDen + s 1 * tNum
    let p2 := tDen + s 2 * tNum
    let p3 := tDen + s 3 * tNum
    let p4 := tDen + s 4 * tNum
    let Lnum := tDen * (s 0 * p1 * p2 * p3 * p4 + s 1 * p0 * p2 * p3 * p4 +
      s 2 * p0 * p1 * p3 * p4 + s 3 * p0 * p1 * p2 * p4 + s 4 * p0 * p1 * p2 * p3)
    -- `g = d * (Qnum - Qden) / Lnum + (tDen + tNum) / tDen` (exact rational: `gNum / gDen`)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    -- Return `⌈D * gDen / gNum⌉`
    (D * gDen + gNum - 1) / gNum

/-- Soundness of `occFCeilNum`: `occF(s1NineProfile d, d, tNum/tDen) ≤ occFCeilNum / D`. -/
lemma occF_le_occFCeilNum {d tNum tDen D : ℕ} (hd : 9 ≤ d) (htd : 1 ≤ tDen) (hD : 1 ≤ D) :
    occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) ≤
    (occFCeilNum d tNum tDen D : ℝ) / (D : ℝ) := by
  have htD_pos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases h0 : tNum = 0
  · subst h0; simp [occFCeilNum, occF, hD_pos.ne']
  · have htn_pos : (0 : ℝ) < (tNum : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have ht_ne : (tNum : ℝ) / (tDen : ℝ) ≠ 0 := (div_pos htn_pos htD_pos).ne'
    let s := s1NineProfile d
    have hs0_eq : s 0 = 9 := by simp [s, s1NineProfile]
    let p0 := tDen + s 0 * tNum
    let p1 := tDen + s 1 * tNum
    let p2 := tDen + s 2 * tNum
    let p3 := tDen + s 3 * tNum
    let p4 := tDen + s 4 * tNum
    let Qden := tDen ^ 5
    let Qnum := p0 * p1 * p2 * p3 * p4
    let Lnum := tDen * (s 0 * p1 * p2 * p3 * p4 + s 1 * p0 * p2 * p3 * p4 +
      s 2 * p0 * p1 * p3 * p4 + s 3 * p0 * p1 * p2 * p4 + s 4 * p0 * p1 * p2 * p3)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    have hQden_le : Qden ≤ Qnum := by
      have hp0 : tDen ≤ p0 := Nat.le_add_right _ _
      have hp1 : tDen ≤ p1 := Nat.le_add_right _ _
      have hp2 : tDen ≤ p2 := Nat.le_add_right _ _
      have hp3 : tDen ≤ p3 := Nat.le_add_right _ _
      have hp4 : tDen ≤ p4 := Nat.le_add_right _ _
      calc tDen ^ 5 = tDen * tDen * tDen * tDen * tDen := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 := by gcongr
    have hLnum_pos : 0 < Lnum := by
      have hp1 : 0 < p1 := by omega
      have hp2 : 0 < p2 := by omega
      have hp3 : 0 < p3 := by omega
      have hp4 : 0 < p4 := by omega
      have hterm : 0 < s 0 * p1 * p2 * p3 * p4 := by rw [hs0_eq]; positivity
      positivity
    have hgNum_pos : 0 < gNum := by positivity
    have hQ_eq : occQ (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Qnum : ℝ) / (Qden : ℝ) := by
      unfold occQ
      rw [Fin.prod_univ_five]
      have hfac : ∀ i : Fin 5, 1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) =
          ((tDen + s i * tNum : ℕ) : ℝ) / (tDen : ℝ) := fun i => by
        push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      simp only [Qnum, Qden, p0, p1, p2, p3, p4]
      push_cast; field_simp [htD_pos.ne']
    have hL_eq : occL (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Lnum : ℝ) / (Qnum : ℝ) := by
      unfold occL
      rw [Fin.sum_univ_five]
      have hfac : ∀ i : Fin 5, (s i : ℝ) / (1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ))) =
          ((s i * tDen : ℕ) : ℝ) / ((tDen + s i * tNum : ℕ) : ℝ) := fun i => by
        push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      have hp_pos : ∀ i : Fin 5, (0 : ℝ) < ((tDen + s i * tNum : ℕ) : ℝ) := fun i =>
        Nat.cast_pos.mpr (by omega)
      simp only [Lnum, Qnum, p0, p1, p2, p3, p4]
      push_cast
      have h0p := (hp_pos 0).ne'; have h1p := (hp_pos 1).ne'; have h2p := (hp_pos 2).ne'
      have h3p := (hp_pos 3).ne'; have h4p := (hp_pos 4).ne'
      field_simp [h0p, h1p, h2p, h3p, h4p]
    have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) =
        (gDen : ℝ) / (gNum : ℝ) := by
      simp only [occF, ht_ne, ↓reduceIte, hQ_eq, hL_eq]
      have hQnum_p : (0 : ℝ) < (Qnum : ℝ) := Nat.cast_pos.mpr (by
        have : 0 < Qden := pow_pos htd 5; omega)
      have hQden_p : (0 : ℝ) < (Qden : ℝ) := Nat.cast_pos.mpr (pow_pos htd 5)
      have hLnum_p : (0 : ℝ) < (Lnum : ℝ) := Nat.cast_pos.mpr hLnum_pos
      have hgNum_p : (0 : ℝ) < (gNum : ℝ) := Nat.cast_pos.mpr hgNum_pos
      have hsub_cast : ((Qnum - Qden : ℕ) : ℝ) = (Qnum : ℝ) - (Qden : ℝ) := Nat.cast_sub hQden_le
      simp only [gDen, gNum, Nat.cast_add, Nat.cast_mul, hsub_cast]
      field_simp [hQnum_p.ne', hQden_p.ne', hLnum_p.ne', htD_pos.ne', hgNum_p.ne']
    rw [show s1NineProfile d = s from rfl, hoccF_eq]
    have hceil : D * gDen ≤ ((D * gDen + gNum - 1) / gNum) * gNum := by
      have hdm := Nat.div_add_mod (D * gDen + gNum - 1) gNum
      have hmod : (D * gDen + gNum - 1) % gNum < gNum := Nat.mod_lt _ hgNum_pos
      have hmul_comm : ((D * gDen + gNum - 1) / gNum) * gNum = gNum * ((D * gDen + gNum - 1) / gNum) := mul_comm _ _
      omega
    have hceil_r : (D : ℝ) * (gDen : ℝ) ≤ ((occFCeilNum d tNum tDen D : ℕ) : ℝ) * (gNum : ℝ) := by
      simp only [occFCeilNum, h0, ↓reduceIte]
      exact_mod_cast hceil
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hgNum_pos) hD_pos]
    linarith

/-- Pure-kernel `Bool` checker certifying `exp(mult * left_riemann(d, lam, M)) < target * lam`. -/
def checkOccBase (d mult lamNum lamDen M K targetNum targetDen : ℕ) : Bool :=
  let D : ℕ := 1000000
  let acc : ℕ := (range M).sum (fun j => occFCeilNum d (j * lamNum) (M * lamDen) D)
  let uQ : ℚ := (mult : ℚ) * (acc : ℚ) * (lamNum : ℚ) / ((D : ℚ) * (M : ℚ) * (lamDen : ℚ))
  decide (uQ ≤ 2 ∧ expHalfUpperQ uQ K < ((targetNum : ℚ) * (lamNum : ℚ)) / ((targetDen : ℚ) * (lamDen : ℚ)))

/-- Exact `r = 3` (`T_3 = 59049/1024`, `lam = 13/200`) high-degree base check for ALL `d ∈ [20, 35]`. -/
theorem k5b_high_deg_base_r3_check :
    checkOccBase 20 30 13 200 100 10 59049 1024 = true ∧
    checkOccBase 21 30 13 200 30  10 59049 1024 = true ∧
    checkOccBase 22 30 13 200 20  10 59049 1024 = true ∧
    checkOccBase 23 30 13 200 15  10 59049 1024 = true ∧
    checkOccBase 24 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 25 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 26 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 27 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 28 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 29 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 30 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 31 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 32 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 33 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 34 30 13 200 10  10 59049 1024 = true ∧
    checkOccBase 35 30 13 200 10  10 59049 1024 = true := by
  decide +kernel

/-- Exact `r = 2` (`T_2 = 32`, `lam = 16/125`) high-degree base check for ALL `d ∈ [22, 35]`. -/
theorem k5b_high_deg_base_r2_check :
    checkOccBase 22 20 16 125 240 10 32 1 = true ∧
    checkOccBase 23 20 16 125 50  10 32 1 = true ∧
    checkOccBase 24 20 16 125 30  10 32 1 = true ∧
    checkOccBase 25 20 16 125 20  10 32 1 = true ∧
    checkOccBase 26 20 16 125 15  10 32 1 = true ∧
    checkOccBase 27 20 16 125 15  10 32 1 = true ∧
    checkOccBase 28 20 16 125 15  10 32 1 = true ∧
    checkOccBase 29 20 16 125 10  10 32 1 = true ∧
    checkOccBase 30 20 16 125 10  10 32 1 = true ∧
    checkOccBase 31 20 16 125 10  10 32 1 = true ∧
    checkOccBase 32 20 16 125 10  10 32 1 = true ∧
    checkOccBase 33 20 16 125 10  10 32 1 = true ∧
    checkOccBase 34 20 16 125 10  10 32 1 = true ∧
    checkOccBase 35 20 16 125 10  10 32 1 = true := by
  decide +kernel

/-- Soundness of `checkOccBase`: turns the pure-kernel `Bool` certificate into the exact real
inequality `exp(mult * left_riemann) < target * lam`. -/
theorem exp_riemann_lt_of_checkOccBase {d mult lamNum lamDen M K targetNum targetDen : ℕ}
    (hd : 9 ≤ d) (hln : 1 ≤ lamNum) (hld : 1 ≤ lamDen) (hM : 1 ≤ M) (hK : 1 ≤ K)
    (hcheck : checkOccBase d mult lamNum lamDen M K targetNum targetDen = true) :
    let lam : ℝ := (lamNum : ℝ) / (lamDen : ℝ)
    let h : ℝ := lam / (M : ℝ)
    Real.exp ((mult : ℝ) * h * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h))
    < ((targetNum : ℝ) / (targetDen : ℝ)) * lam := by
  intro lam h
  unfold checkOccBase at hcheck
  simp only [decide_eq_true_eq] at hcheck
  let D : ℕ := 1000000
  let acc : ℕ := (range M).sum (fun j => occFCeilNum d (j * lamNum) (M * lamDen) D)
  let uQ : ℚ := (mult : ℚ) * (acc : ℚ) * (lamNum : ℚ) / ((D : ℚ) * (M : ℚ) * (lamDen : ℚ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hld_pos : (0 : ℝ) < (lamDen : ℝ) := Nat.cast_pos.mpr hld
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hh_nn : 0 ≤ h := div_nonneg (div_nonneg (Nat.cast_nonneg _) hld_pos.le) hM_pos.le
  have hsum_le : ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (acc : ℝ) / (D : ℝ) := by
    calc ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h)
        ≤ ∑ j ∈ range M, (occFCeilNum d (j * lamNum) (M * lamDen) D : ℝ) / (D : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have harg : (j : ℝ) * h = ((j * lamNum : ℕ) : ℝ) / ((M * lamDen : ℕ) : ℝ) := by
            simp only [h, lam, Nat.cast_mul]; field_simp [hM_pos.ne', hld_pos.ne']
          rw [harg]
          exact occF_le_occFCeilNum hd (Nat.mul_pos hM hld) (by norm_num [D])
      _ = (acc : ℝ) / (D : ℝ) := by rw [← sum_div_eq]; simp [acc]
  have harg_le : (mult : ℝ) * h * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (uQ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg (Nat.cast_nonneg mult) hh_nn)
    calc (mult : ℝ) * h * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h)
        ≤ (mult : ℝ) * h * ((acc : ℝ) / (D : ℝ)) := this
      _ = (uQ : ℝ) := by
          simp only [uQ, h, lam]; push_cast
          field_simp [hD_pos.ne', hM_pos.ne', hld_pos.ne']
  have hexp_le : Real.exp ((mult : ℝ) * h * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) ≤
      Real.exp (uQ : ℝ) := Real.exp_le_exp.mpr harg_le
  have hexp_q := real_exp_le_expHalfUpperQ (u := uQ) (by positivity) hcheck.1 hK
  have hlt_r : ((expHalfUpperQ uQ K : ℚ) : ℝ) <
      (((targetNum : ℚ) * (lamNum : ℚ) / ((targetDen : ℚ) * (lamDen : ℚ)) : ℚ) : ℝ) :=
    Rat.cast_lt.mpr hcheck.2
  have hrhs_eq : (((targetNum : ℚ) * (lamNum : ℚ) / ((targetDen : ℚ) * (lamDen : ℚ)) : ℚ) : ℝ) =
      ((targetNum : ℝ) / (targetDen : ℝ)) * lam := by
    simp only [lam]; push_cast; ring
  exact (hexp_le.trans hexp_q).trans_lt (hrhs_eq ▸ hlt_r)

/-- Master conflict-graph independence-polynomial bound (combining Sections 2–4 & `2 * |V_bad| ≤ 640`).
For ANY odd `N`, ANY 5-set `A ⊆ ZMod N` with `d = |D(A)| + |S(A)| ≥ 9`, any `lam > 0`, and `M ≥ 1`:
`I(G_A, lam) ≤ (1 + lam)^640 * exp(N * (lam / M) * ∑_{j<M} occF(s1NineProfile d, d, j*lam/M))`. -/
theorem conflictGraph_indepPoly_le {N : ℕ} [NeZero N] (hodd : Odd N) (A : Finset (ZMod N))
    (hA : A.card = 5) (hd : 9 ≤ (diffSet N A).card + (sumSet N A).card)
    {lam : ℝ} (hlam : 0 < lam) {M : ℕ} (hM : 1 ≤ M) :
    indepPoly (conflictGraph N A) lam ≤
    (1 + lam) ^ 640 *
    Real.exp ((N : ℝ) * (lam / (M : ℝ)) *
      ∑ j ∈ range M, occF (fun i => (s1NineProfile ((diffSet N A).card + (sumSet N A).card) i : ℝ))
        (((diffSet N A).card + (sumSet N A).card : ℕ) : ℝ) ((j : ℝ) * (lam / (M : ℝ)))) := by
  set d := (diffSet N A).card + (sumSet N A).card with hd_def
  -- Reindex `ZMod N` to `Fin N` via `ZMod.val` equivalence
  let eV : Fin N ≃ ZMod N :=
    { toFun := fun i => (i.val : ZMod N)
      invFun := fun z => ⟨z.val, z.val_lt⟩
      left_inv := fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt)
      right_inv := fun z => ZMod.natCast_zmod_val z }
  let G : SimpleGraph (Fin N) := (conflictGraph N A).comap eV
  let Vb : Finset (Fin N) := (vBad N A).image eV.symm
  have hdeg_le : ∀ u : ZMod N, (conflictGraph N A).degree u ≤ d := by
    intro u
    let Q1 := (diffSet N A).image (fun x => u + x)
    let Q2 := (sumSet N A).image (fun x => x - u)
    have hsub : (conflictGraph N A).neighborFinset u ⊆ Q1 ∪ Q2 := by
      intro y hy
      rcases ((conflictGraph N A).mem_neighborFinset u y |>.mp hy).2 with hdiff | hsum
      · rcases mem_image.mp hdiff with ⟨⟨a, b⟩, hab, heq⟩
        refine mem_union_left _ (mem_image.mpr ⟨b - a, mem_image.mpr ⟨(b, a),
          mem_filter.mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).2, (mem_product.mp (mem_filter.mp hab).1).1⟩,
            (mem_filter.mp hab).2.symm⟩, rfl⟩, by linear_combination -heq⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨u + y, hsum, by ring⟩)
    calc (conflictGraph N A).degree u
        = ((conflictGraph N A).neighborFinset u).card := rfl
      _ ≤ (Q1 ∪ Q2).card := Finset.card_le_card hsub
      _ ≤ Q1.card + Q2.card := Finset.card_union_le _ _
      _ ≤ (diffSet N A).card + (sumSet N A).card := add_le_add Finset.card_image_le Finset.card_image_le
  have hG_deg : ∀ v : Fin N, G.degree v = (conflictGraph N A).degree (eV v) := fun v => by
    have hbij : (G.neighborFinset v).card = ((conflictGraph N A).neighborFinset (eV v)).card :=
      Finset.card_bij (fun w _ => eV w)
        (fun w hw => ((conflictGraph N A).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw))
        (fun _ _ _ _ h => eV.injective h)
        (fun y hy => ⟨eV.symm y, (G.mem_neighborFinset _ _).mpr (by simpa [G] using ((conflictGraph N A).mem_neighborFinset _ _).mp hy), eV.apply_symm_apply y⟩)
    exact hbij
  have hdeg_good : ∀ v : Fin N, v ∉ Vb → d ≤ G.degree v := fun v hv => by
    have hnot : eV v ∉ vBad N A := fun h => hv (mem_image.mpr ⟨eV v, h, eV.symm_apply_apply v⟩)
    rw [hG_deg, (conflictGraph_deg_good A hA hnot).2]
  have hdeg_bad : ∀ u : Fin N, u ∈ Vb → G.degree u ≤ d := fun u _ => by
    rw [hG_deg]; exact hdeg_le (eV u)
  have hcc : ∀ v : Fin N, v ∉ Vb → ∀ U : Finset (Fin N), U ⊆ G.neighborFinset v →
      ∀ t : ℝ, 0 < t →
      t * indepPolyDeriv (G.induce (↑U : Set (Fin N))) t ≤
      occR (fun i => (s1NineProfile d i : ℝ)) t * (indepPoly (G.induce (↑U : Set (Fin N))) t - 1) := by
    intro v hv U hU t ht
    have hnot : eV v ∉ vBad N A := fun h => hv (mem_image.mpr ⟨eV v, h, eV.symm_apply_apply v⟩)
    let eA : Fin 5 ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
    let C5 : Fin 5 → Finset (ZMod N) := fun i => cliqueCoverA N A (eV v) (eA i).val
    let D5 : Fin 5 → Finset (ZMod N) := fun i => C5 i \ (univ.filter (· < i)).biUnion C5
    let s5 : Fin 5 → ℕ := fun i => (D5 i).card
    have hs5_0 : s5 0 = 9 := by
      have hD0 : D5 0 = C5 0 := by simp [D5]
      rw [show s5 0 = (D5 0).card from rfl, hD0]
      exact (conflictGraph_deg_good A hA hnot).1 (eA 0).val (eA 0).property
    have hcc_cov := conflictGraph_clique_cover A hA (eV v)
    have hD5_disj : Set.PairwiseDisjoint (univ : Finset (Fin 5)) D5 := fun i _ j _ hij =>
      Finset.disjoint_left.mpr fun z hzi hzj => by
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · exact (mem_sdiff.mp hzj).2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩, (mem_sdiff.mp hzi).1⟩)
        · exact (mem_sdiff.mp hzi).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hgt⟩, (mem_sdiff.mp hzj).1⟩)
    have hD5_un : univ.biUnion D5 = (conflictGraph N A).neighborFinset (eV v) := by
      ext z; constructor
      · intro hz
        rcases mem_biUnion.mp hz with ⟨i, _, hzi⟩
        rw [← hcc_cov.2.2]
        exact mem_biUnion.mpr ⟨(eA i).val, (eA i).property, (mem_sdiff.mp hzi).1⟩
      · intro hz
        rw [← hcc_cov.2.2] at hz
        rcases mem_biUnion.mp hz with ⟨b, hb, hzb⟩
        let hit := univ.filter (fun i : Fin 5 => z ∈ C5 i)
        have hne : hit.Nonempty := ⟨eA.symm ⟨b, hb⟩, mem_filter.mpr ⟨mem_univ _, by simp [C5, hzb]⟩⟩
        let i0 := hit.min' hne
        refine mem_biUnion.mpr ⟨i0, mem_univ _, mem_sdiff.mpr ⟨(mem_filter.mp (hit.min'_mem hne)).2, ?_⟩⟩
        intro hm; rcases mem_biUnion.mp hm with ⟨j, hj, hzj⟩
        exact not_lt_of_ge (hit.min'_le j (mem_filter.mpr ⟨mem_univ _, hzj⟩)) (mem_filter.mp hj).2
    have hs5_sum : ∑ i : Fin 5, s5 i = d := by
      change ∑ i : Fin 5, (D5 i).card = d
      rw [← Finset.card_biUnion hD5_disj, hD5_un]
      exact (conflictGraph_deg_good A hA hnot).2
    let CU : Fin 5 → Finset (↑U : Set (Fin N)) := fun i => univ.filter (fun u => eV u.val ∈ D5 i)
    have hCU_cov : ∀ u : (↑U : Set (Fin N)), ∃ i : Fin 5, u ∈ CU i := fun u => by
      have hm : eV u.val ∈ (conflictGraph N A).neighborFinset (eV v) :=
        ((conflictGraph N A).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (hU u.property))
      rw [← hD5_un] at hm
      rcases mem_biUnion.mp hm with ⟨i, _, hi⟩
      exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
    have hCU_cl : ∀ i : Fin 5, ∀ u ∈ CU i, ∀ w ∈ CU i, u ≠ w → (G.induce (↑U : Set (Fin N))).Adj u w := by
      intro i u hu w hw huw
      have hne : eV u.val ≠ eV w.val := fun h => huw (Subtype.ext (eV.injective h))
      exact hcc_cov.2.1 (eA i).val (eA i).property (eV u.val) (mem_sdiff.mp (mem_filter.mp hu).2).1
        (eV w.val) (mem_sdiff.mp (mem_filter.mp hw).2).1 hne
    have hCU_card : ∀ i : Fin 5, (CU i).card ≤ s5 i := fun i =>
      Finset.card_le_card_of_injOn (fun u => eV u.val)
        (fun u hu => (mem_filter.mp hu).2)
        (fun _ _ _ _ h => Subtype.ext (eV.injective h))
    have h1 := downset_cond_avg_clique_cover (G.induce (↑U : Set (Fin N))) s5 ⟨0, by omega⟩
      CU hCU_cov hCU_cl hCU_card ht
    have h2 := occR_le_s1NineProfile hd s5 hs5_0 hs5_sum.le ht
    have hI_nn : 0 ≤ indepPoly (G.induce (↑U : Set (Fin N))) t - 1 :=
      sub_nonneg.mpr (indepPoly_ge_one _ ht.le)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hI_nn)
  have hI_eq : indepPoly (conflictGraph N A) lam = indepPoly G lam := by
    unfold indepPoly
    refine Finset.sum_bij (fun I _ => I.image eV.symm) ?_ ?_ ?_ ?_
    · intro I hI
      simp only [indepSets, mem_filter, mem_powerset, subset_univ, true_and] at hI ⊢
      intro a ha b hb
      rcases mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      simpa [G] using hI a' ha' b' hb'
    · intro I1 _ I2 _ heq
      ext z; have := Finset.ext_iff.mp heq (eV.symm z)
      simpa [eV.symm.injective.eq_iff] using this
    · intro J hJ
      refine ⟨J.image eV, ?_, by ext i; simp [eV.symm_apply_apply]⟩
      simp only [indepSets, mem_filter, mem_powerset, subset_univ, true_and] at hJ ⊢
      intro a ha b hb
      rcases mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hJ a' ha' b' hb'
    · intro I _; rw [Finset.card_image_of_injective _ eV.symm.injective]
  have hmain := clique_cover_occupancy_integral_bound G Vb d (s1NineProfile d)
    ⟨0, by simp [s1NineProfile]⟩ hdeg_good hdeg_bad hcc hlam hM
  have hVb_le : Vb.card ≤ 320 := by
    have : Vb.card = (vBad N A).card := Finset.card_image_of_injective _ eV.symm.injective
    rw [this]; exact card_vBad_le_320 hodd A hA
  have hpow_le : (1 + lam) ^ (2 * Vb.card) ≤ (1 + lam) ^ 640 :=
    pow_le_pow_right₀ (by linarith) (by omega)
  rw [hI_eq]
  exact hmain.trans (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le)

/-- Pure-kernel high-degree `r = 3` (`N = 30b + 1, T_3 = 59049/1024`) conflict-graph bound
covering ALL `d = |D(A)| + |S(A)| ∈ [20, 35]` (with `lam = 13/200`)! -/
theorem conflictGraph_high_deg_step_r3 {b : ℕ} (A : Finset (ZMod (30 * b + 1)))
    (hA : A.card = 5) (hd_lo : 20 ≤ (diffSet (30 * b + 1) A).card + (sumSet (30 * b + 1) A).card)
    (hd_hi : (diffSet (30 * b + 1) A).card + (sumSet (30 * b + 1) A).card ≤ 35) :
    let lam : ℝ := (13 : ℝ) / 200
    indepPoly (conflictGraph (30 * b + 1) A) lam ≤
    (1 + lam) ^ 640 * Real.exp lam * (((59049 : ℝ) / 1024) * lam) ^ b := by
  intro lam
  set d := (diffSet (30 * b + 1) A).card + (sumSet (30 * b + 1) A).card with hd_def
  have hck : ∃ M : ℕ, 1 ≤ M ∧ checkOccBase d 30 13 200 M 10 59049 1024 = true := by
    have h := k5b_high_deg_base_r3_check
    interval_cases d
    · exact ⟨100, by decide, h.1⟩
    · exact ⟨30, by decide, h.2.1⟩
    · exact ⟨20, by decide, h.2.2.1⟩
    · exact ⟨15, by decide, h.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rcases hck with ⟨M, hM, hchk⟩
  have hbase := exp_riemann_lt_of_checkOccBase (by omega) (by decide) (by decide) hM (by decide) hchk
  have hodd : Odd (30 * b + 1) := ⟨15 * b, by ring⟩
  have hI := conflictGraph_indepPoly_le hodd A hA (by omega) (by positivity : 0 < lam) hM
  let I_r : ℝ := (lam / (M : ℝ)) * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (M : ℝ)))
  have hIr_le_lam : I_r ≤ lam := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_le : ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (M : ℝ))) ≤ (M : ℝ) := by
      calc _ ≤ ∑ _j ∈ range M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have hj_nn : (0 : ℝ) ≤ (j : ℝ) * (lam / (M : ℝ)) := mul_nonneg (Nat.cast_nonneg j) (div_nonneg (by positivity) (Nat.cast_nonneg M))
            have hle := occF_antitone (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) (fun i => Nat.cast_nonneg _)
              ⟨0, by simp [s1NineProfile]⟩ (Nat.cast_nonneg d) (Set.mem_Ici.mpr le_rfl)
              (Set.mem_Ici.mpr hj_nn) hj_nn
            have h0_eq : occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) 0 = 1 := by simp [occF]
            rwa [h0_eq] at hle
        _ = (M : ℝ) := by simp
    calc I_r ≤ (lam / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = lam := by field_simp [hM_pos.ne']
  have hexp_split : Real.exp (((30 * b + 1 : ℕ) : ℝ) * I_r) =
      Real.exp I_r * (Real.exp ((30 : ℝ) * I_r)) ^ b := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hbound : Real.exp (((30 * b + 1 : ℕ) : ℝ) * I_r) ≤
      Real.exp lam * (((59049 : ℝ) / 1024) * lam) ^ b := by
    rw [hexp_split]
    exact mul_le_mul (Real.exp_le_exp.mpr hIr_le_lam)
      (pow_le_pow_left₀ (Real.exp_pos _).le (by simpa [I_r, lam, mul_assoc] using hbase.le) b)
      (pow_nonneg (Real.exp_pos _).le b) (Real.exp_pos _).le
  rw [mul_assoc]
  exact hI.trans (mul_le_mul_of_nonneg_left (by simpa only [I_r, ← hd_def, Nat.cast_add, mul_assoc] using hbound) (by positivity))

/-- Pure-kernel high-degree `r = 2` (`N = 20b + 1, T_2 = 32`) conflict-graph bound
covering ALL `d = |D(A)| + |S(A)| ∈ [22, 35]` (with `lam = 16/125`)! -/
theorem conflictGraph_high_deg_step_r2 {b : ℕ} (A : Finset (ZMod (20 * b + 1)))
    (hA : A.card = 5) (hd_lo : 22 ≤ (diffSet (20 * b + 1) A).card + (sumSet (20 * b + 1) A).card)
    (hd_hi : (diffSet (20 * b + 1) A).card + (sumSet (20 * b + 1) A).card ≤ 35) :
    let lam : ℝ := (16 : ℝ) / 125
    indepPoly (conflictGraph (20 * b + 1) A) lam ≤
    (1 + lam) ^ 640 * Real.exp lam * ((32 : ℝ) * lam) ^ b := by
  intro lam
  set d := (diffSet (20 * b + 1) A).card + (sumSet (20 * b + 1) A).card with hd_def
  have hck : ∃ M : ℕ, 1 ≤ M ∧ checkOccBase d 20 16 125 M 10 32 1 = true := by
    have h := k5b_high_deg_base_r2_check
    interval_cases d
    · exact ⟨240, by decide, h.1⟩
    · exact ⟨50, by decide, h.2.1⟩
    · exact ⟨30, by decide, h.2.2.1⟩
    · exact ⟨20, by decide, h.2.2.2.1⟩
    · exact ⟨15, by decide, h.2.2.2.2.1⟩
    · exact ⟨15, by decide, h.2.2.2.2.2.1⟩
    · exact ⟨15, by decide, h.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
    · exact ⟨10, by decide, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rcases hck with ⟨M, hM, hchk⟩
  have hbase := exp_riemann_lt_of_checkOccBase (by omega) (by decide) (by decide) hM (by decide) hchk
  have hodd : Odd (20 * b + 1) := ⟨10 * b, by ring⟩
  have hI := conflictGraph_indepPoly_le hodd A hA (by omega) (by positivity : 0 < lam) hM
  let I_r : ℝ := (lam / (M : ℝ)) * ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (M : ℝ)))
  have hIr_le_lam : I_r ≤ lam := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hsum_le : ∑ j ∈ range M, occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (M : ℝ))) ≤ (M : ℝ) := by
      calc _ ≤ ∑ _j ∈ range M, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            have hj_nn : (0 : ℝ) ≤ (j : ℝ) * (lam / (M : ℝ)) := mul_nonneg (Nat.cast_nonneg j) (div_nonneg (by positivity) (Nat.cast_nonneg M))
            have hle := occF_antitone (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) (fun i => Nat.cast_nonneg _)
              ⟨0, by simp [s1NineProfile]⟩ (Nat.cast_nonneg d) (Set.mem_Ici.mpr le_rfl)
              (Set.mem_Ici.mpr hj_nn) hj_nn
            have h0_eq : occF (fun i => (s1NineProfile d i : ℝ)) (d : ℝ) 0 = 1 := by simp [occF]
            rwa [h0_eq] at hle
        _ = (M : ℝ) := by simp
    calc I_r ≤ (lam / (M : ℝ)) * (M : ℝ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = lam := by field_simp [hM_pos.ne']
  have hexp_split : Real.exp (((20 * b + 1 : ℕ) : ℝ) * I_r) =
      Real.exp I_r * (Real.exp ((20 : ℝ) * I_r)) ^ b := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hbound : Real.exp (((20 * b + 1 : ℕ) : ℝ) * I_r) ≤
      Real.exp lam * ((32 : ℝ) * lam) ^ b := by
    rw [hexp_split]
    exact mul_le_mul (Real.exp_le_exp.mpr hIr_le_lam)
      (pow_le_pow_left₀ (Real.exp_pos _).le (by simpa [I_r, lam, mul_assoc] using hbase.le) b)
      (pow_nonneg (Real.exp_pos _).le b) (Real.exp_pos _).le
  rw [mul_assoc]
  exact hI.trans (mul_le_mul_of_nonneg_left (by simpa only [I_r, ← hd_def, Nat.cast_add, mul_assoc] using hbound) (by positivity))

end Erdos811.K5bAllIntegers
