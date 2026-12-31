import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Finite-Product Concentration & Decoupling (`FiniteConcentration.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only), with **zero `MeasureTheory`**.

Provides:
1. `FinProb α`, `expVal`, `probOf`, `markov_exp_upper`, `jensen_exp_finProb`.
2. `hoeffding_lemma`: `E[exp(λ f)] ≤ exp(λ² c² / 8)` for zero-mean `f ∈ [a, a + c]`.
3. `finProdProb`: product distribution on `∀ i : Fin r, Ω i`.
4. `mcdiarmid_mgf_bound`, `mcdiarmid_upper_tail`, `mcdiarmid_lower_tail`:
   exact bounded-differences inequality `P(f - E[f] ≥ δ) ≤ exp(-2 δ² / ∑ c_i²)`.
5. `decouple_4way_mgf`: 4-way random coloring Jensen decoupling (`256×` range/variance factor,
   mean preserved with factor `1`) for nonnegative 4-index sums.
-/

namespace Erdos811.FiniteConcentration

open Finset
open scoped BigOperators

/-! ### 1. Finite Probability Distributions & Basic Inequalities -/

/-- A finite probability distribution on a `Fintype`. -/
structure FinProb (α : Type*) [Fintype α] where
  w : α → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_eq_one : ∑ x : α, w x = 1

/-- Expectation of `f` under `P`. -/
def expVal {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ) : ℝ :=
  ∑ x : α, P.w x * f x

/-- Probability of a decidable event `p` under `P`. -/
def probOf {α : Type*} [Fintype α] (P : FinProb α) (p : α → Prop) [DecidablePred p] : ℝ :=
  ∑ x ∈ Finset.univ.filter p, P.w x

lemma expVal_const {α : Type*} [Fintype α] (P : FinProb α) (c : ℝ) :
    expVal P (fun _ => c) = c := by
  unfold expVal
  rw [← Finset.sum_mul, P.sum_eq_one, one_mul]

lemma expVal_add {α : Type*} [Fintype α] (P : FinProb α) (f g : α → ℝ) :
    expVal P (fun x => f x + g x) = expVal P f + expVal P g := by
  unfold expVal
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma expVal_sub {α : Type*} [Fintype α] (P : FinProb α) (f g : α → ℝ) :
    expVal P (fun x => f x - g x) = expVal P f - expVal P g := by
  unfold expVal
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma expVal_mul_const {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ) (c : ℝ) :
    expVal P (fun x => f x * c) = expVal P f * c := by
  unfold expVal
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma expVal_const_mul {α : Type*} [Fintype α] (P : FinProb α) (c : ℝ) (f : α → ℝ) :
    expVal P (fun x => c * f x) = c * expVal P f := by
  unfold expVal
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => by ring

lemma expVal_mono {α : Type*} [Fintype α] (P : FinProb α) {f g : α → ℝ}
    (h : ∀ x, f x ≤ g x) : expVal P f ≤ expVal P g :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (P.nonneg x)

lemma expVal_nonneg {α : Type*} [Fintype α] (P : FinProb α) {f : α → ℝ}
    (h : ∀ x, 0 ≤ f x) : 0 ≤ expVal P f :=
  Finset.sum_nonneg fun x _ => mul_nonneg (P.nonneg x) (h x)

lemma jensen_exp_finProb {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ) :
    Real.exp (expVal P f) ≤ expVal P (fun x => Real.exp (f x)) := by
  have h := convexOn_exp.map_sum_le (t := Finset.univ) (w := P.w) (p := f)
    (fun x _ => P.nonneg x) P.sum_eq_one (fun _ _ => Set.mem_univ _)
  simpa [expVal, smul_eq_mul] using h

lemma markov_exp_upper {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ)
    (t lam : ℝ) (hlam : 0 < lam) [DecidablePred fun x => t ≤ f x] :
    probOf P (fun x => t ≤ f x) ≤
      Real.exp (-lam * t) * expVal P (fun x => Real.exp (lam * f x)) := by
  unfold probOf expVal
  rw [Finset.mul_sum]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x), P.w x ≤
      ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x),
        Real.exp (-lam * t) * (P.w x * Real.exp (lam * f x)) := by
    refine Finset.sum_le_sum fun x hx => ?_
    have htx : t ≤ f x := (Finset.mem_filter.mp hx).2
    have hge : 1 ≤ Real.exp (-lam * t) * Real.exp (lam * f x) := by
      rw [← Real.exp_add]
      exact Real.one_le_exp (by nlinarith)
    calc P.w x = P.w x * 1 := by ring
      _ ≤ P.w x * (Real.exp (-lam * t) * Real.exp (lam * f x)) :=
          mul_le_mul_of_nonneg_left hge (P.nonneg x)
      _ = Real.exp (-lam * t) * (P.w x * Real.exp (lam * f x)) := by ring
  have h2 : ∑ x ∈ Finset.univ.filter (fun x => t ≤ f x),
        Real.exp (-lam * t) * (P.w x * Real.exp (lam * f x)) ≤
      ∑ x : α, Real.exp (-lam * t) * (P.w x * Real.exp (lam * f x)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => ?_
    have := P.nonneg x
    positivity
  exact h1.trans h2

/-! ### 2. Hoeffding's Lemma -/

/-- Core scalar Hoeffding bound: for `p ∈ [0, 1]` and all `h : ℝ`,
`(1 - p) + p * exp h ≤ exp (p * h + h^2 / 8)`. -/
lemma hoeffding_scalar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (h : ℝ) :
    (1 - p) + p * Real.exp h ≤ Real.exp (p * h + h ^ 2 / 8) := by
  let denom : ℝ → ℝ := fun x => 1 - p + p * Real.exp x
  have hdenom_pos : ∀ x : ℝ, 0 < denom x := by
    intro x
    have he : 0 < Real.exp x := Real.exp_pos x
    dsimp [denom]
    by_cases h0 : p = 0
    · subst h0; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      have h1 : 0 ≤ 1 - p := by linarith
      have h2 : 0 < p * Real.exp x := mul_pos hp_pos he
      linarith
  let g' : ℝ → ℝ := fun x => p * Real.exp x / denom x - p - x / 4
  let g : ℝ → ℝ := fun x => Real.log (denom x) - p * x - x ^ 2 / 8
  have hderiv_denom : ∀ x : ℝ, HasDerivAt denom (p * Real.exp x) x := by
    intro x
    have hd : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hc : HasDerivAt (fun _ : ℝ => (1 - p)) 0 x := hasDerivAt_const x (1 - p)
    exact (hc.add hd).congr_deriv (zero_add _)
  have hderiv_g : ∀ x : ℝ, HasDerivAt g (g' x) x := by
    intro x
    have hlog : HasDerivAt (fun t => Real.log (denom t)) (p * Real.exp x / denom x) x :=
      (hderiv_denom x).log (hdenom_pos x).ne'
    have hlin : HasDerivAt (fun t : ℝ => p * t) p x := by
      simpa using (hasDerivAt_id x).const_mul p
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h1 := ((hasDerivAt_pow 2 x).div_const 8)
      have heq : (2 : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      exact h1.congr_deriv heq
    exact (hlog.sub hlin).sub hsq
  have hderiv_g' : ∀ x : ℝ,
      HasDerivAt g' (p * Real.exp x * (1 - p) / (denom x) ^ 2 - 1 / 4) x := by
    intro x
    have hnum : HasDerivAt (fun t : ℝ => p * Real.exp t) (p * Real.exp x) x :=
      (Real.hasDerivAt_exp x).const_mul p
    have hq := hnum.div (hderiv_denom x) (hdenom_pos x).ne'
    have hsimp : (p * Real.exp x * denom x - p * Real.exp x * (p * Real.exp x)) / (denom x) ^ 2 =
        p * Real.exp x * (1 - p) / (denom x) ^ 2 := by
      dsimp [denom]; ring
    rw [hsimp] at hq
    have hc : HasDerivAt (fun _ : ℝ => p) 0 x := hasDerivAt_const x p
    have hx4 : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact ((hq.sub hc).sub hx4).congr_deriv (by ring)
  have hderiv_g'_nonpos : ∀ x : ℝ, deriv g' x ≤ 0 := by
    intro x
    rw [(hderiv_g' x).deriv]
    have hdp : 0 < (denom x) ^ 2 := sq_pos_of_pos (hdenom_pos x)
    rw [sub_nonpos, div_le_iff₀ hdp]
    dsimp [denom]
    nlinarith [sq_nonneg (1 - p - p * Real.exp x)]
  have hg'_anti : Antitone g' :=
    antitone_of_deriv_nonpos (fun x => (hderiv_g' x).differentiableAt) hderiv_g'_nonpos
  have hg'0 : g' 0 = 0 := by
    dsimp [g', denom]; norm_num
  have hg0 : g 0 = 0 := by
    dsimp [g, denom]; norm_num
  have hgle : g h ≤ 0 := by
    rcases le_total 0 h with hh | hh
    · have hmono : AntitoneOn g (Set.Ici 0) :=
        antitoneOn_of_deriv_nonpos (convex_Ici 0)
          (fun x _ => (hderiv_g x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv_g x).deriv, ← hg'0]
            exact hg'_anti (le_of_lt (by simpa [interior_Ici] using hx)))
      rw [← hg0]
      exact hmono (Set.mem_Ici.mpr (le_refl 0)) hh hh
    · have hmono : MonotoneOn g (Set.Iic 0) :=
        monotoneOn_of_deriv_nonneg (convex_Iic 0)
          (fun x _ => (hderiv_g x).continuousAt.continuousWithinAt)
          (fun x _ => (hderiv_g x).differentiableAt.differentiableWithinAt)
          (fun x hx => by
            rw [(hderiv_g x).deriv, ← hg'0]
            exact hg'_anti (le_of_lt (by simpa [interior_Iic] using hx)))
      rw [← hg0]
      exact hmono hh (Set.mem_Iic.mpr (le_refl 0)) hh
  have hlog_le : Real.log (denom h) ≤ p * h + h ^ 2 / 8 := by
    dsimp [g] at hgle; linarith
  calc denom h = Real.exp (Real.log (denom h)) := (Real.exp_log (hdenom_pos h)).symm
    _ ≤ Real.exp (p * h + h ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- **Hoeffding's Lemma:** For any finite distribution `P`, zero-mean random variable `f`
taking values in `[a, a + c]` (`0 ≤ c`), and any `lam : ℝ`:
`E[exp(lam * f)] ≤ exp(lam^2 * c^2 / 8)`. -/
theorem hoeffding_lemma {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ)
    {a c : ℝ} (hc : 0 ≤ c) (hbd : ∀ x, a ≤ f x ∧ f x ≤ a + c)
    (hmean : expVal P f = 0) (lam : ℝ) :
    expVal P (fun x => Real.exp (lam * f x)) ≤ Real.exp (lam ^ 2 * c ^ 2 / 8) := by
  by_cases hc0 : c = 0
  · subst hc0
    have hconst : ∀ x, f x = a := fun x => le_antisymm (by linarith [(hbd x).2]) (hbd x).1
    have ha0 : a = 0 := by
      have h := expVal_const P a
      rw [show (fun _ : α => a) = f by funext x; exact (hconst x).symm, hmean] at h
      exact h.symm
    have hf0 : ∀ x, f x = 0 := fun x => by rw [hconst x, ha0]
    simp [hf0, expVal_const]
  · have hc_pos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
    have hpt : ∀ x : α, Real.exp (lam * f x) ≤
        ((a + c - f x) / c) * Real.exp (lam * a) +
        ((f x - a) / c) * Real.exp (lam * (a + c)) := by
      intro x
      have hx := hbd x
      have hw0 : 0 ≤ (a + c - f x) / c := div_nonneg (by linarith) hc_pos.le
      have hw1 : 0 ≤ (f x - a) / c := div_nonneg (by linarith) hc_pos.le
      have hws : (a + c - f x) / c + (f x - a) / c = 1 := by field_simp [hc_pos.ne']; ring
      have hlin : ((a + c - f x) / c) * (lam * a) + ((f x - a) / c) * (lam * (a + c)) =
          lam * f x := by field_simp [hc_pos.ne']; ring
      have hconv := convexOn_exp.2 (Set.mem_univ (lam * a)) (Set.mem_univ (lam * (a + c)))
        hw0 hw1 hws
      simp only [smul_eq_mul] at hconv
      rwa [hlin] at hconv
    have hsum_le : expVal P (fun x => Real.exp (lam * f x)) ≤
        ((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c)) := by
      calc expVal P (fun x => Real.exp (lam * f x))
          ≤ expVal P (fun x =>
              ((a + c - f x) / c) * Real.exp (lam * a) +
              ((f x - a) / c) * Real.exp (lam * (a + c))) := expVal_mono P hpt
        _ = ((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c)) := by
            unfold expVal
            have h1 : ∑ x : α, P.w x * (((a + c - f x) / c) * Real.exp (lam * a) +
                  ((f x - a) / c) * Real.exp (lam * (a + c))) =
                (∑ x : α, P.w x) * (((a + c) / c) * Real.exp (lam * a) +
                  (-a / c) * Real.exp (lam * (a + c))) +
                (∑ x : α, P.w x * f x) *
                  ((Real.exp (lam * (a + c)) - Real.exp (lam * a)) / c) := by
              rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun x _ => by ring
            rw [h1, P.sum_eq_one, show ∑ x : α, P.w x * f x = 0 from hmean]
            ring
    -- Derive `a ≤ 0 ≤ a + c` from `hmean` and `hbd`.
    have ha_le : a ≤ 0 := by
      have := expVal_mono P (fun x => (hbd x).1)
      rw [expVal_const, hmean] at this; exact this
    have hac_ge : 0 ≤ a + c := by
      have := expVal_mono P (fun x => (hbd x).2)
      rw [expVal_const, hmean] at this; exact this
    set p : ℝ := -a / c
    have hp0 : 0 ≤ p := div_nonneg (by linarith) hc_pos.le
    have hp1 : p ≤ 1 := by
      dsimp [p]; rw [div_le_one hc_pos]; linarith
    have h1mp : 1 - p = (a + c) / c := by
      dsimp [p]; field_simp [hc_pos.ne']; ring
    have hrew : ((a + c) / c) * Real.exp (lam * a) + (-a / c) * Real.exp (lam * (a + c)) =
        Real.exp (lam * a) * ((1 - p) + p * Real.exp (lam * c)) := by
      rw [← h1mp, show lam * (a + c) = lam * a + lam * c by ring, Real.exp_add]
      ring
    have hsc := hoeffding_scalar hp0 hp1 (lam * c)
    calc expVal P (fun x => Real.exp (lam * f x))
        ≤ Real.exp (lam * a) * ((1 - p) + p * Real.exp (lam * c)) := by rwa [← hrew]
      _ ≤ Real.exp (lam * a) * Real.exp (p * (lam * c) + (lam * c) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hsc (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * c ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          dsimp [p]; field_simp [hc_pos.ne']; ring

/-! ### 3. Finite Product Distributions & McDiarmid's Inequality -/

/-- Product probability distribution on `∀ i : Fin r, Ω i`. -/
def finProdProb {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) : FinProb (∀ i, Ω i) where
  w x := ∏ i : Fin r, (P i).w (x i)
  nonneg x := Finset.prod_nonneg fun i _ => (P i).nonneg (x i)
  sum_eq_one := by
    have h := (Fintype.prod_sum (fun i (a : Ω i) => (P i).w a)).symm
    simp only [(P _).sum_eq_one, Finset.prod_const_one] at h
    exact h

/-- Fubini splitting of `finProdProb` along coordinate `0` via `Fin.consEquiv`. -/
lemma expVal_finProdProb_succ {r : ℕ} {Ω : Fin (r + 1) → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (f : (∀ i, Ω i) → ℝ) :
    expVal (finProdProb P) f =
      expVal (finProdProb (fun i : Fin r => P i.succ))
        (fun y => expVal (P 0) (fun a => f (Fin.cons a y))) := by
  unfold expVal finProdProb
  dsimp only
  rw [← Equiv.sum_comp (Fin.consEquiv Ω)]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hprod : ∏ i : Fin (r + 1), (P i).w (Fin.cons a y i) =
      (P 0).w a * ∏ i : Fin r, (P i.succ).w (y i) := by
    rw [Fin.prod_univ_succ]
    simp
  simp only [Fin.consEquiv_apply, hprod]
  show ((P 0).w a * ∏ i : Fin r, (P i.succ).w (y i)) * f (Fin.cons a y) =
    (∏ i : Fin r, (P i.succ).w (y i)) * ((P 0).w a * f (Fin.cons a y))
  ring

/-- **McDiarmid MGF Bound (Bounded-Differences Inequality):**
If changing coordinate `i` of `x` changes `f x` by at most `c i` (`0 ≤ c i`), then
`E[exp(lam * (f - E[f]))] ≤ exp(lam^2 * (∑ c_i^2) / 8)` for all `lam : ℝ`. -/
theorem mcdiarmid_mgf_bound :
    ∀ {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
      (P : ∀ i, FinProb (Ω i)) (f : (∀ i, Ω i) → ℝ) (c : Fin r → ℝ),
      (∀ i, 0 ≤ c i) →
      (∀ (i : Fin r) (x : ∀ j, Ω j) (a : Ω i),
        |f (Function.update x i a) - f x| ≤ c i) →
      ∀ (lam : ℝ),
      expVal (finProdProb P) (fun x => Real.exp (lam * (f x - expVal (finProdProb P) f))) ≤
        Real.exp (lam ^ 2 * (∑ i : Fin r, (c i) ^ 2) / 8)
  | 0, Ω, _, P, f, c, _, _, lam => by
    have huniq : ∀ x y : ∀ i : Fin 0, Ω i, x = y := fun x y => funext fun i => i.elim0
    let x0 : ∀ i : Fin 0, Ω i := fun i => i.elim0
    have hf : ∀ x, f x = f x0 := fun x => by rw [huniq x x0]
    have hE : expVal (finProdProb P) f = f x0 := by
      rw [show f = fun _ => f x0 by funext x; exact hf x, expVal_const]
    rw [hE]
    have hzero : (fun x : ∀ i : Fin 0, Ω i => Real.exp (lam * (f x - f x0))) = fun _ => 1 := by
      funext x; simp [hf x]
    rw [hzero, expVal_const]
    simp
  | r + 1, Ω, _, P, f, c, hc, hdiff, lam => by
    let Pt := fun i : Fin r => P i.succ
    let g : (∀ i : Fin r, Ω i.succ) → ℝ :=
      fun y => expVal (P 0) (fun a => f (Fin.cons a y))
    have hmean : expVal (finProdProb P) f = expVal (finProdProb Pt) g :=
      expVal_finProdProb_succ P f
    have hΩ0 : Nonempty (Ω 0) := by
      by_contra h
      have := (P 0).sum_eq_one
      have hempty : IsEmpty (Ω 0) := not_nonempty_iff.mp h
      simp at this
    -- Step 1: For every fixed tail `y`, apply `hoeffding_lemma` to `a ↦ f (cons a y) - g y`!
    have hinner : ∀ y : ∀ i : Fin r, Ω i.succ,
        expVal (P 0) (fun a => Real.exp (lam * (f (Fin.cons a y) - g y))) ≤
          Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) := by
      intro y
      let fy : Ω 0 → ℝ := fun a => f (Fin.cons a y) - g y
      have hbd_f : ∀ a₁ a₂ : Ω 0, |f (Fin.cons a₁ y) - f (Fin.cons a₂ y)| ≤ c 0 := by
        intro a₁ a₂
        have hu : Function.update (Fin.cons a₂ y) 0 a₁ = Fin.cons a₁ y := by
          funext i; refine Fin.cases ?_ ?_ i <;> simp
        simpa [hu] using hdiff 0 (Fin.cons a₂ y) a₁
      let fmin : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := Ω 0)) (fun a => f (Fin.cons a y))
      have hmin_le : ∀ a : Ω 0, fmin ≤ f (Fin.cons a y) := fun a =>
        Finset.inf'_le _ (Finset.mem_univ a)
      have hle_max : ∀ a : Ω 0, f (Fin.cons a y) ≤ fmin + c 0 := by
        intro a
        obtain ⟨amin, _, hamin⟩ := Finset.exists_mem_eq_inf'
          (Finset.univ_nonempty (α := Ω 0)) (fun b => f (Fin.cons b y))
        have h := abs_le.mp (hbd_f a amin)
        linarith
      have hbd_fy : ∀ a : Ω 0, fmin - g y ≤ fy a ∧ fy a ≤ (fmin - g y) + c 0 := fun a => by
        dsimp [fy]; constructor <;> linarith [hmin_le a, hle_max a]
      have hmean_fy : expVal (P 0) fy = 0 := by
        dsimp [fy]; rw [expVal_sub, expVal_const]; dsimp [g]; ring
      exact hoeffding_lemma (P 0) fy (hc 0) hbd_fy hmean_fy lam
    -- Step 2: Check coordinate ranges of `g`!
    have hg_diff : ∀ (i : Fin r) (y : ∀ j : Fin r, Ω j.succ) (a : Ω i.succ),
        |g (Function.update y i a) - g y| ≤ c i.succ := by
      intro i y a
      dsimp [g]
      rw [← expVal_sub]
      have hpt : ∀ a0 : Ω 0,
          |f (Fin.cons a0 (Function.update y i a)) - f (Fin.cons a0 y)| ≤ c i.succ := by
        intro a0
        have hu : Function.update (Fin.cons a0 y) i.succ a =
            Fin.cons a0 (Function.update y i a) := by
          funext j
          refine Fin.cases ?_ ?_ j
          · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; rfl
          · intro k
            by_cases hki : k = i
            · subst hki
              rw [Function.update_self, Fin.cons_succ, Function.update_self]
            · rw [Function.update_of_ne (by
                  intro heq; exact hki (Fin.succ_injective _ heq)),
                Fin.cons_succ, Fin.cons_succ, Function.update_of_ne hki]
        have h := hdiff i.succ (Fin.cons a0 y) a
        rwa [hu] at h
      rw [abs_le]
      constructor
      · calc -c i.succ = expVal (P 0) (fun _ => -c i.succ) := (expVal_const _ _).symm
          _ ≤ _ := expVal_mono (P 0) fun a0 => (abs_le.mp (hpt a0)).1
      · calc _ ≤ expVal (P 0) (fun _ => c i.succ) :=
              expVal_mono (P 0) fun a0 => (abs_le.mp (hpt a0)).2
          _ = c i.succ := expVal_const _ _
    -- Step 3: Combine via Fubini + IH!
    rw [expVal_finProdProb_succ, hmean]
    have hsplit : ∀ y : ∀ i : Fin r, Ω i.succ,
        expVal (P 0) (fun a => Real.exp (lam * (f (Fin.cons a y) - expVal (finProdProb Pt) g))) ≤
          Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) *
            Real.exp (lam * (g y - expVal (finProdProb Pt) g)) := by
      intro y
      have hrew : (fun a => Real.exp (lam * (f (Fin.cons a y) - expVal (finProdProb Pt) g))) =
          fun a => Real.exp (lam * (f (Fin.cons a y) - g y)) *
            Real.exp (lam * (g y - expVal (finProdProb Pt) g)) := by
        funext a; rw [← Real.exp_add]; congr 1; ring
      rw [hrew, expVal_mul_const]
      exact mul_le_mul_of_nonneg_right (hinner y) (Real.exp_pos _).le
    have hih := mcdiarmid_mgf_bound Pt g (fun i => c i.succ)
      (fun i => hc i.succ) hg_diff lam
    calc expVal (finProdProb Pt)
          (fun y => expVal (P 0) (fun a =>
            Real.exp (lam * (f (Fin.cons a y) - expVal (finProdProb Pt) g))))
        ≤ expVal (finProdProb Pt) (fun y =>
            Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) *
              Real.exp (lam * (g y - expVal (finProdProb Pt) g))) :=
          expVal_mono _ hsplit
      _ = Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) *
            expVal (finProdProb Pt) (fun y => Real.exp (lam * (g y - expVal (finProdProb Pt) g))) :=
          expVal_const_mul _ _ _
      _ ≤ Real.exp (lam ^ 2 * (c 0) ^ 2 / 8) *
            Real.exp (lam ^ 2 * (∑ i : Fin r, (c i.succ) ^ 2) / 8) :=
          mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (∑ i : Fin (r + 1), (c i) ^ 2) / 8) := by
          rw [← Real.exp_add, Fin.sum_univ_succ]; congr 1; ring

/-- **McDiarmid Upper Tail:** `P(f ≥ E[f] + δ) ≤ exp(-2 δ² / ∑ c_i²)` for `δ ≥ 0`, `∑ c_i² > 0`. -/
theorem mcdiarmid_upper_tail {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (f : (∀ i, Ω i) → ℝ) (c : Fin r → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (i : Fin r) (x : ∀ j, Ω j) (a : Ω i),
      |f (Function.update x i a) - f x| ≤ c i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hV : 0 < ∑ i : Fin r, (c i) ^ 2)
    [DecidablePred fun x => expVal (finProdProb P) f + δ ≤ f x] :
    probOf (finProdProb P) (fun x => expVal (finProdProb P) f + δ ≤ f x) ≤
      Real.exp (-2 * δ ^ 2 / (∑ i : Fin r, (c i) ^ 2)) := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hprob : probOf (finProdProb P) (fun x => expVal (finProdProb P) f + 0 ≤ f x) ≤ 1 := by
      unfold probOf
      calc ∑ x ∈ _, (finProdProb P).w x
          ≤ ∑ x : ∀ i, Ω i, (finProdProb P).w x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
              (finProdProb P).nonneg x
        _ = 1 := (finProdProb P).sum_eq_one
    simpa using hprob
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    set V : ℝ := ∑ i : Fin r, (c i) ^ 2
    set lam : ℝ := 4 * δ / V
    have hlam : 0 < lam := by positivity
    have hev : (fun x => expVal (finProdProb P) f + δ ≤ f x) =
        (fun x => δ ≤ f x - expVal (finProdProb P) f) := by
      funext x; exact propext ⟨by intro h; linarith, by intro h; linarith⟩
    have hm := markov_exp_upper (finProdProb P) (fun x => f x - expVal (finProdProb P) f) δ lam hlam
    have hmgf := mcdiarmid_mgf_bound P f c hc hdiff lam
    calc probOf (finProdProb P) (fun x => expVal (finProdProb P) f + δ ≤ f x)
        = probOf (finProdProb P) (fun x => δ ≤ f x - expVal (finProdProb P) f) := by
            unfold probOf; congr 1; ext x; simp [hev]
      _ ≤ Real.exp (-lam * δ) *
            expVal (finProdProb P) (fun x => Real.exp (lam * (f x - expVal (finProdProb P) f))) := hm
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * V / 8) :=
          mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
      _ = Real.exp (-2 * δ ^ 2 / V) := by
          rw [← Real.exp_add]; congr 1
          dsimp [lam]; field_simp [hV.ne']; ring

/-- **McDiarmid Lower Tail:** `P(f ≤ E[f] - δ) ≤ exp(-2 δ² / ∑ c_i²)` for `δ ≥ 0`, `∑ c_i² > 0`. -/
theorem mcdiarmid_lower_tail {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (f : (∀ i, Ω i) → ℝ) (c : Fin r → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hdiff : ∀ (i : Fin r) (x : ∀ j, Ω j) (a : Ω i),
      |f (Function.update x i a) - f x| ≤ c i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hV : 0 < ∑ i : Fin r, (c i) ^ 2)
    [DecidablePred fun x => f x ≤ expVal (finProdProb P) f - δ] :
    probOf (finProdProb P) (fun x => f x ≤ expVal (finProdProb P) f - δ) ≤
      Real.exp (-2 * δ ^ 2 / (∑ i : Fin r, (c i) ^ 2)) := by
  have hneg_diff : ∀ (i : Fin r) (x : ∀ j, Ω j) (a : Ω i),
      |(-f (Function.update x i a)) - (-f x)| ≤ c i := by
    intro i x a
    rw [show (-f (Function.update x i a)) - (-f x) = -(f (Function.update x i a) - f x) by ring,
      abs_neg]
    exact hdiff i x a
  have hEneg : expVal (finProdProb P) (fun x => -f x) = -expVal (finProdProb P) f := by
    unfold expVal; simp_rw [mul_neg, Finset.sum_neg_distrib]
  have hup := mcdiarmid_upper_tail P (fun x => -f x) c hc hneg_diff hδ hV
  have hev : ∀ x, (f x ≤ expVal (finProdProb P) f - δ) ↔
      (expVal (finProdProb P) (fun y => -f y) + δ ≤ -f x) := by
    intro x; rw [hEneg]; constructor <;> intro h <;> linarith
  calc probOf (finProdProb P) (fun x => f x ≤ expVal (finProdProb P) f - δ)
      = probOf (finProdProb P) (fun x => expVal (finProdProb P) (fun y => -f y) + δ ≤ -f x) := by
          unfold probOf; congr 1; ext x; simp [hev]
    _ ≤ Real.exp (-2 * δ ^ 2 / (∑ i : Fin r, (c i) ^ 2)) := hup

/-! ### 4. Uniform 4-Way Jensen Decoupling -/

/-- Uniform distribution on `Fin b → Fin 4`. -/
noncomputable def unif4 (b : ℕ) : FinProb (Fin b → Fin 4) where
  w _ := 1 / (4 ^ b : ℝ)
  nonneg _ := by positivity
  sum_eq_one := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp

/-- Exact count: for any 4 pairwise distinct indices in `Fin b`, exactly `1 / 256` of all
4-colorings assign them `(0, 1, 2, 3)`. -/
lemma unif4_prob_exact {b : ℕ} (w1 w2 y1 y2 : Fin b)
    (h12 : w1 ≠ w2) (h13 : w1 ≠ y1) (h14 : w1 ≠ y2)
    (h23 : w2 ≠ y1) (h24 : w2 ≠ y2) (h34 : y1 ≠ y2) :
    probOf (unif4 b) (fun col => col w1 = 0 ∧ col w2 = 1 ∧ col y1 = 2 ∧ col y2 = 3) =
      1 / 256 := by
  let S : Finset (Fin b) := {w1, w2, y1, y2}
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have hb4 : 4 ≤ b := by
    calc 4 = S.card := hScard.symm
      _ ≤ Fintype.card (Fin b) := Finset.card_le_univ S
      _ = b := Fintype.card_fin b
  let rest : Finset (Fin b) := Finset.univ \ S
  have hrcard : rest.card = b - 4 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
  let filt := (Finset.univ : Finset (Fin b → Fin 4)).filter
    (fun col => col w1 = 0 ∧ col w2 = 1 ∧ col y1 = 2 ∧ col y2 = 3)
  have hcard_filt : filt.card = 4 ^ (b - 4) := by
    let e : (rest → Fin 4) ≃ {col : Fin b → Fin 4 // col ∈ filt} :=
      { toFun := fun g =>
          ⟨fun i =>
            if hi : i ∈ rest then g ⟨i, hi⟩
            else if i = w1 then 0 else if i = w2 then 1 else if i = y1 then 2 else 3,
          by
            simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and]
            have hw1 : w1 ∉ rest := by simp [rest, S]
            have hw2 : w2 ∉ rest := by simp [rest, S]
            have hy1 : y1 ∉ rest := by simp [rest, S]
            have hy2 : y2 ∉ rest := by simp [rest, S]
            simp [hw1, hw2, hy1, hy2, h12.symm, h13.symm, h23.symm, h14.symm, h24.symm, h34.symm]⟩
        invFun := fun col i => col.1 i.1
        left_inv := fun g => by funext ⟨i, hi⟩; simp [hi]
        right_inv := fun ⟨col, hcol⟩ => by
          ext i
          simp only [filt, Finset.mem_filter, Finset.mem_univ, true_and] at hcol
          by_cases hi : i ∈ rest
          · simp [hi]
          · simp only [hi, ↓reduceDIte]
            have hiS : i ∈ S := by
              by_contra hni; exact hi (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hni⟩)
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hiS
            rcases hiS with rfl | rfl | rfl | rfl
            · simp [hcol.1]
            · simp [h12.symm, hcol.2.1]
            · simp [h13.symm, h23.symm, hcol.2.2.1]
            · simp [h14.symm, h24.symm, h34.symm, hcol.2.2.2] }
    have hc1 := Fintype.card_congr e
    simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at hc1
    rw [← hc1, hrcard]
  unfold probOf unif4
  dsimp only
  rw [Finset.sum_const, nsmul_eq_mul, hcard_filt]
  push_cast
  have hpow : (4 : ℝ) ^ b = (4 : ℝ) ^ (b - 4) * 256 := by
    have : b = (b - 4) + 4 := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  rw [hpow]
  have hp_pos : (0 : ℝ) < (4 : ℝ) ^ (b - 4) := by positivity
  field_simp [hp_pos.ne']

/-- **4-Way Jensen Decoupling MGF Inequality:**
Averaging over uniform `col : Fin b → Fin 4` preserves the mean with factor `1` and multiplies
the MGF parameter `lam` by `256` (zero Talagrand, zero McDiarmid!). -/
theorem decouple_4way_mgf {α : Type*} [Fintype α] {b : ℕ}
    (P : FinProb α) (F : α → Fin b → Fin b → Fin b → Fin b → ℝ) (lam : ℝ) :
    let S_full : α → ℝ := fun x =>
      ∑ t : Fin b × Fin b × Fin b × Fin b,
        if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
           t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2
        then F x t.1 t.2.1 t.2.2.1 t.2.2.2 else 0
    let S_col : (Fin b → Fin 4) → α → ℝ := fun col x =>
      ∑ t : Fin b × Fin b × Fin b × Fin b,
        if col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3
        then F x t.1 t.2.1 t.2.2.1 t.2.2.2 else 0
    expVal P (fun x => Real.exp (lam * S_full x)) ≤
      expVal (unif4 b) (fun col => expVal P (fun x => Real.exp (256 * lam * S_col col x))) := by
  intro S_full S_col
  have hmean_eq : ∀ x : α, S_full x = expVal (unif4 b) (fun col => 256 * S_col col x) := by
    intro x
    unfold expVal
    dsimp only [S_full, S_col]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases hdist : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧
        t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2 ∧ t.2.2.1 ≠ t.2.2.2
    · rw [if_pos hdist]
      have hpr := unif4_prob_exact t.1 t.2.1 t.2.2.1 t.2.2.2
        hdist.1 hdist.2.1 hdist.2.2.1 hdist.2.2.2.1 hdist.2.2.2.2.1 hdist.2.2.2.2.2
      have hsum : ∑ col : Fin b → Fin 4,
          (unif4 b).w col * (256 * if col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3
            then F x t.1 t.2.1 t.2.2.1 t.2.2.2 else 0) =
          256 * F x t.1 t.2.1 t.2.2.1 t.2.2.2 *
            probOf (unif4 b) (fun col =>
              col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3) := by
        unfold probOf
        rw [Finset.mul_sum]
        have hrew : ∀ col : Fin b → Fin 4,
            (unif4 b).w col * (256 * if col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3
              then F x t.1 t.2.1 t.2.2.1 t.2.2.2 else 0) =
            if col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3
            then 256 * F x t.1 t.2.1 t.2.2.1 t.2.2.2 * (unif4 b).w col else 0 := fun col => by
          split_ifs <;> ring
        simp_rw [hrew]
        rw [Finset.sum_filter]
      rw [hsum, hpr]; ring
    · rw [if_neg hdist]
      refine (Finset.sum_eq_zero fun col _ => ?_).symm
      have hno : ¬ (col t.1 = 0 ∧ col t.2.1 = 1 ∧ col t.2.2.1 = 2 ∧ col t.2.2.2 = 3) := by
        intro ⟨h0, h1, h2, h3⟩
        apply hdist
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;>
          simp_all
      rw [if_neg hno]; ring
  calc expVal P (fun x => Real.exp (lam * S_full x))
      = expVal P (fun x => Real.exp (expVal (unif4 b) (fun col => 256 * lam * S_col col x))) := by
          congr 1; funext x; rw [hmean_eq x]
          congr 1; unfold expVal
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun col _ => by ring
    _ ≤ expVal P (fun x => expVal (unif4 b) (fun col => Real.exp (256 * lam * S_col col x))) :=
          expVal_mono P fun x => jensen_exp_finProb (unif4 b) (fun col => 256 * lam * S_col col x)
    _ = expVal (unif4 b) (fun col => expVal P (fun x => Real.exp (256 * lam * S_col col x))) := by
          unfold expVal
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun x _ => by ring

end Erdos811.FiniteConcentration
