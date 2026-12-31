import Erdos811.HaxellTransversal
import Erdos811.FiniteConcentration
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Nibble Probability & Round Setup (`NibbleProb.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Provides a `DecidablePred`-free classical indicator/probability interface (`ind`, `cprob`)
over `FiniteConcentration.FinProb`, elementary analytic bounds, the `RoundData` structure
for a cover-locally-sparse independent transversal nibble round, the non-dependent helper
`chosenAcc`, the two-block McDiarmid lower tail, and exact first-moment bounds
(`cprob_survX`, `expVal_indR`, `expVal_Nprime`, `expVal_indY`, `expVal_term1`).
-/

namespace Erdos811.LocallySparseNibble

open Finset SimpleGraph Erdos811.FiniteConcentration Erdos811.HaxellTransversal
open scoped BigOperators Classical

/-! ### 1. `DecidablePred`-Free Indicator & Probability Interface -/

/-- Classical `{0, 1}` indicator function (avoids `[DecidablePred]` rewrite motives). -/
noncomputable def ind (p : Prop) : ℝ :=
  if p then 1 else 0

/-- Classical probability of an arbitrary predicate under a finite distribution `P`. -/
noncomputable def cprob {α : Type*} [Fintype α] (P : FinProb α) (p : α → Prop) : ℝ :=
  expVal P (fun x => ind (p x))

lemma ind_nonneg (p : Prop) : 0 ≤ ind p := by
  unfold ind; split_ifs <;> norm_num

lemma ind_le_one (p : Prop) : ind p ≤ 1 := by
  unfold ind; split_ifs <;> norm_num

lemma ind_congr {p q : Prop} (h : p ↔ q) : ind p = ind q := by
  unfold ind; by_cases hp : p
  · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

lemma ind_and (p q : Prop) : ind (p ∧ q) = ind p * ind q := by
  unfold ind; by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

lemma ind_sq (p : Prop) : ind p * ind p = ind p := by
  rw [← ind_and]; exact ind_congr (and_self_iff)

lemma ind_forall_fintype {ι : Type*} [Fintype ι] (p : ι → Prop) :
    ind (∀ i, p i) = ∏ i : ι, ind (p i) := by
  by_cases h : ∀ i, p i
  · unfold ind
    rw [if_pos h]
    exact (Finset.prod_eq_one fun i _ => if_pos (h i)).symm
  · unfold ind
    rw [if_neg h]
    push Not at h
    rcases h with ⟨i, hi⟩
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).symm

lemma cprob_nonneg {α : Type*} [Fintype α] (P : FinProb α) (p : α → Prop) :
    0 ≤ cprob P p :=
  expVal_nonneg P fun x => ind_nonneg (p x)

lemma cprob_le_one {α : Type*} [Fintype α] (P : FinProb α) (p : α → Prop) :
    cprob P p ≤ 1 := by
  calc cprob P p ≤ expVal P (fun _ => 1) := expVal_mono P fun x => ind_le_one (p x)
    _ = 1 := expVal_const P 1

lemma cprob_congr {α : Type*} [Fintype α] (P : FinProb α) {p q : α → Prop}
    (h : ∀ x, p x ↔ q x) : cprob P p = cprob P q := by
  unfold cprob
  exact congrArg (expVal P) (funext fun x => ind_congr (h x))

lemma cprob_eq_probOf {α : Type*} [Fintype α] (P : FinProb α) (p : α → Prop)
    [DecidablePred p] : cprob P p = probOf P p := by
  unfold cprob expVal probOf ind
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : p x <;> simp [hx]

lemma cprob_le_expVal_div {α : Type*} [Fintype α] (P : FinProb α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 < t) :
    cprob P (fun x => t < f x) ≤ expVal P f / t := by
  rw [le_div_iff₀ ht]
  unfold cprob expVal
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x _ => ?_
  unfold ind
  dsimp only
  split_ifs with hx
  · nlinarith [P.nonneg x]
  · nlinarith [P.nonneg x, hf x]

lemma cprob_union_le {α : Type*} [Fintype α] (P : FinProb α) (p q : α → Prop) :
    cprob P (fun x => p x ∨ q x) ≤ cprob P p + cprob P q := by
  unfold cprob
  rw [← expVal_add]
  refine expVal_mono P fun x => ?_
  unfold ind
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]

lemma cprob_exists_le {α ι : Type*} [Fintype α] (P : FinProb α)
    (s : Finset ι) (p : ι → α → Prop) :
    cprob P (fun x => ∃ i ∈ s, p i x) ≤ ∑ i ∈ s, cprob P (p i) := by
  unfold cprob expVal
  have hswap : ∑ i ∈ s, ∑ x : α, P.w x * ind (p i x) =
      ∑ x : α, P.w x * ∑ i ∈ s, ind (p i x) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
  rw [hswap]
  refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg x)
  dsimp only
  by_cases hx : ∃ i ∈ s, p i x
  · rcases hx with ⟨i, hi, hpi⟩
    have h1 : ind (∃ j ∈ s, p j x) = 1 := by unfold ind; exact if_pos ⟨i, hi, hpi⟩
    rw [h1]
    have h2 : (1 : ℝ) = ind (p i x) := by unfold ind; exact (if_pos hpi).symm
    rw [h2]
    exact Finset.single_le_sum (fun j _ => ind_nonneg (p j x)) hi
  · have h0 : ind (∃ j ∈ s, p j x) = 0 := by unfold ind; exact if_neg hx
    rw [h0]
    exact Finset.sum_nonneg fun j _ => ind_nonneg (p j x)

lemma exists_of_cprob_lt_one {α : Type*} [Fintype α] (P : FinProb α)
    (p : α → Prop) (hlt : cprob P p < 1) : ∃ x : α, ¬ p x := by
  by_contra h
  push Not at h
  have : cprob P p = 1 := by
    unfold cprob
    have heq : (fun x => ind (p x)) = fun _ => (1 : ℝ) := funext fun x => by
      unfold ind; exact if_pos (h x)
    rw [heq, expVal_const]
  linarith

lemma expVal_ind_sum {α ι : Type*} [Fintype α] (P : FinProb α)
    (s : Finset ι) (p : ι → α → Prop) :
    expVal P (fun x => ∑ i ∈ s, ind (p i x)) = ∑ i ∈ s, cprob P (p i) := by
  unfold cprob expVal
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma expVal_finProdProb_prod {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (g : ∀ i, Ω i → ℝ) :
    expVal (finProdProb P) (fun x => ∏ i : Fin r, g i (x i)) =
      ∏ i : Fin r, expVal (P i) (g i) := by
  unfold expVal finProdProb
  dsimp only
  have h1 : ∀ x : ∀ i, Ω i,
      (∏ i : Fin r, (P i).w (x i)) * (∏ i : Fin r, g i (x i)) =
        ∏ i : Fin r, (P i).w (x i) * g i (x i) := fun _ =>
    Finset.prod_mul_distrib.symm
  simp_rw [h1]
  exact (Fintype.prod_sum (fun i a => (P i).w a * g i a)).symm

lemma cprob_finProdProb_forall {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (p : ∀ i, Ω i → Prop) :
    cprob (finProdProb P) (fun x => ∀ i, p i (x i)) =
      ∏ i : Fin r, cprob (P i) (p i) := by
  unfold cprob
  have heq : (fun x : ∀ i, Ω i => ind (∀ i, p i (x i))) =
      fun x => ∏ i : Fin r, ind (p i (x i)) :=
    funext fun x => ind_forall_fintype (fun i => p i (x i))
  rw [heq]
  exact expVal_finProdProb_prod P (fun i a => ind (p i a))

lemma cprob_finProdProb_eqOn {r : ℕ} {Ω : Fin r → Type*} [∀ i, Fintype (Ω i)]
    (P : ∀ i, FinProb (Ω i)) (Q : Finset (Fin r)) (f : ∀ i : Fin r, Ω i) :
    cprob (finProdProb P) (fun x => ∀ i ∈ Q, x i = f i) =
      ∏ i ∈ Q, (P i).w (f i) := by
  have heq_p : cprob (finProdProb P) (fun x => ∀ i ∈ Q, x i = f i) =
      cprob (finProdProb P) (fun x => ∀ i : Fin r, i ∈ Q → x i = f i) := rfl
  rw [heq_p, cprob_finProdProb_forall P (fun i a => i ∈ Q → a = f i)]
  have hfac : ∀ i : Fin r, cprob (P i) (fun a => i ∈ Q → a = f i) =
      if i ∈ Q then (P i).w (f i) else 1 := by
    intro i
    by_cases hi : i ∈ Q
    · rw [if_pos hi]; unfold cprob expVal ind
      dsimp only
      refine (Finset.sum_congr rfl (g := fun a => if a = f i then (P i).w a else 0) fun a _ => ?_).trans (by simp)
      by_cases ha : a = f i <;> simp [hi, ha]
    · rw [if_neg hi]; unfold cprob
      have heq : (fun a : Ω i => ind (i ∈ Q → a = f i)) = fun _ => (1 : ℝ) :=
        funext fun _ => by unfold ind; exact if_pos (fun h => absurd h hi)
      rw [heq, expVal_const]
  simp_rw [hfac, Finset.prod_ite_mem, Finset.univ_inter]

/-- Product of two independent distributions on `α × β`. -/
def prodProb2 {α β : Type*} [Fintype α] [Fintype β]
    (P : FinProb α) (Q : FinProb β) : FinProb (α × β) where
  w p := P.w p.1 * Q.w p.2
  nonneg p := mul_nonneg (P.nonneg p.1) (Q.nonneg p.2)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, Q.sum_eq_one, mul_one]
    exact P.sum_eq_one

lemma expVal_prodProb2_mul {α β : Type*} [Fintype α] [Fintype β]
    (P : FinProb α) (Q : FinProb β) (f : α → ℝ) (g : β → ℝ) :
    expVal (prodProb2 P Q) (fun p => f p.1 * g p.2) = expVal P f * expVal Q g := by
  unfold expVal prodProb2; dsimp only
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

lemma expVal_prodProb2_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : FinProb α) (Q : FinProb β) (f : α → ℝ) :
    expVal (prodProb2 P Q) (fun p => f p.1) = expVal P f := by
  simpa [expVal_const] using expVal_prodProb2_mul P Q f (fun _ => 1)

lemma cprob_prodProb2_fst {α β : Type*} [Fintype α] [Fintype β]
    (P : FinProb α) (Q : FinProb β) (p : α → Prop) :
    cprob (prodProb2 P Q) (fun x => p x.1) = cprob P p :=
  expVal_prodProb2_fst P Q (fun a => ind (p a))

lemma cprob_markov_exp_upper {α : Type*} [Fintype α] (P : FinProb α) (f : α → ℝ)
    (t lam : ℝ) (hlam : 0 < lam) :
    cprob P (fun x => t ≤ f x) ≤
      Real.exp (-lam * t) * expVal P (fun x => Real.exp (lam * f x)) := by
  rw [cprob_eq_probOf]
  exact markov_exp_upper P f t lam hlam

/-- Two-block McDiarmid lower tail using `cprob`. -/
lemma mcdiarmid_lower_tail_prod2
    {r₁ r₂ : ℕ} {Ω₁ : Fin r₁ → Type*} {Ω₂ : Fin r₂ → Type*}
    [∀ i, Fintype (Ω₁ i)] [∀ j, Fintype (Ω₂ j)]
    (P₁ : ∀ i, FinProb (Ω₁ i)) (P₂ : ∀ j, FinProb (Ω₂ j))
    (f : (∀ i, Ω₁ i) → (∀ j, Ω₂ j) → ℝ)
    (c₁ : Fin r₁ → ℝ) (c₂ : Fin r₂ → ℝ)
    (hc₁ : ∀ i, 0 ≤ c₁ i) (hc₂ : ∀ j, 0 ≤ c₂ j)
    (hd₁ : ∀ i x y a, |f (Function.update x i a) y - f x y| ≤ c₁ i)
    (hd₂ : ∀ j x y a, |f x (Function.update y j a) - f x y| ≤ c₂ j)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hV : 0 < (∑ i : Fin r₁, (c₁ i) ^ 2) + (∑ j : Fin r₂, (c₂ j) ^ 2)) :
    cprob (prodProb2 (finProdProb P₁) (finProdProb P₂))
      (fun p => f p.1 p.2 ≤ expVal (prodProb2 (finProdProb P₁) (finProdProb P₂)) (fun q => f q.1 q.2) - δ) ≤
      Real.exp (-2 * δ ^ 2 / ((∑ i : Fin r₁, (c₁ i) ^ 2) + (∑ j : Fin r₂, (c₂ j) ^ 2))) := by
  let g : (∀ i, Ω₁ i) → ℝ := fun x => expVal (finProdProb P₂) (fun y => -f x y)
  have hE : expVal (finProdProb P₁) g =
      -expVal (prodProb2 (finProdProb P₁) (finProdProb P₂)) (fun q => f q.1 q.2) := by
    unfold expVal prodProb2 g; dsimp only
    rw [Fintype.sum_prod_type]
    have hmulneg : ∀ (x : ∀ i, Ω₁ i),
        (finProdProb P₁).w x * ∑ y : ∀ j, Ω₂ j, (finProdProb P₂).w y * -f x y =
        - ∑ y : ∀ j, Ω₂ j, (finProdProb P₁).w x * (finProdProb P₂).w y * f x y := fun x => by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    calc ∑ x : ∀ i, Ω₁ i, (finProdProb P₁).w x * ∑ y : ∀ j, Ω₂ j, (finProdProb P₂).w y * -f x y
        = ∑ x : ∀ i, Ω₁ i, - ∑ y : ∀ j, Ω₂ j, (finProdProb P₁).w x * (finProdProb P₂).w y * f x y :=
          Finset.sum_congr rfl fun x _ => hmulneg x
      _ = - ∑ x : ∀ i, Ω₁ i, ∑ y : ∀ j, Ω₂ j, (finProdProb P₁).w x * (finProdProb P₂).w y * f x y :=
          Finset.sum_neg_distrib _
  have hgd : ∀ i x a, |g (Function.update x i a) - g x| ≤ c₁ i := by
    intro i x a
    dsimp [g]; rw [← expVal_sub, abs_le]
    have hpt : ∀ y, |(-f (Function.update x i a) y) - (-f x y)| ≤ c₁ i := fun y => by
      rw [show (-f (Function.update x i a) y) - (-f x y) = -(f (Function.update x i a) y - f x y) by ring,
        abs_neg]; exact hd₁ i x y a
    exact ⟨(expVal_const (finProdProb P₂) (-c₁ i)).symm.le.trans
        (expVal_mono _ fun y => (abs_le.mp (hpt y)).1),
      (expVal_mono _ fun y => (abs_le.mp (hpt y)).2).trans
        (expVal_const (finProdProb P₂) (c₁ i)).le⟩
  have hmgf : ∀ lam : ℝ,
      expVal (prodProb2 (finProdProb P₁) (finProdProb P₂))
        (fun p => Real.exp (lam * ((-f p.1 p.2) - expVal (finProdProb P₁) g))) ≤
      Real.exp (lam ^ 2 * ((∑ i, (c₁ i) ^ 2) + (∑ j, (c₂ j) ^ 2)) / 8) := by
    intro lam
    have hinner : ∀ x,
        expVal (finProdProb P₂) (fun y => Real.exp (lam * ((-f x y) - g x))) ≤
          Real.exp (lam ^ 2 * (∑ j, (c₂ j) ^ 2) / 8) := fun x =>
      mcdiarmid_mgf_bound P₂ (fun y => -f x y) c₂ hc₂
        (fun j y a => by
          rw [show (-f x (Function.update y j a)) - (-f x y) =
            -(f x (Function.update y j a) - f x y) by ring, abs_neg]
          exact hd₂ j x y a) lam
    have houter := mcdiarmid_mgf_bound P₁ g c₁ hc₁ hgd lam
    have hsplit : expVal (prodProb2 (finProdProb P₁) (finProdProb P₂))
        (fun p => Real.exp (lam * ((-f p.1 p.2) - expVal (finProdProb P₁) g))) =
        expVal (finProdProb P₁) (fun x =>
          expVal (finProdProb P₂) (fun y => Real.exp (lam * ((-f x y) - g x))) *
          Real.exp (lam * (g x - expVal (finProdProb P₁) g))) := by
      unfold expVal prodProb2; dsimp only
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, mul_assoc, ← Real.exp_add]; congr 3; ring
    rw [hsplit]
    calc _ ≤ expVal (finProdProb P₁) (fun x =>
              Real.exp (lam ^ 2 * (∑ j, (c₂ j) ^ 2) / 8) *
              Real.exp (lam * (g x - expVal (finProdProb P₁) g))) :=
            expVal_mono _ fun x => mul_le_mul_of_nonneg_right (hinner x) (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * (∑ j, (c₂ j) ^ 2) / 8) *
            expVal (finProdProb P₁) (fun x => Real.exp (lam * (g x - expVal (finProdProb P₁) g))) :=
            expVal_const_mul _ _ _
      _ ≤ Real.exp (lam ^ 2 * (∑ j, (c₂ j) ^ 2) / 8) *
            Real.exp (lam ^ 2 * (∑ i, (c₁ i) ^ 2) / 8) :=
            mul_le_mul_of_nonneg_left houter (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 * ((∑ i, (c₁ i) ^ 2) + (∑ j, (c₂ j) ^ 2)) / 8) := by
            rw [← Real.exp_add]; congr 1; ring
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hle := cprob_le_one (prodProb2 (finProdProb P₁) (finProdProb P₂))
      (fun p => f p.1 p.2 ≤ expVal (prodProb2 (finProdProb P₁) (finProdProb P₂)) (fun q => f q.1 q.2) - 0)
    have hexp0 : Real.exp (-2 * (0 : ℝ) ^ 2 / ((∑ i : Fin r₁, (c₁ i) ^ 2) + (∑ j : Fin r₂, (c₂ j) ^ 2))) = 1 := by
      simp
    rw [hexp0]; exact hle
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
    set Vtot : ℝ := (∑ i, (c₁ i) ^ 2) + (∑ j, (c₂ j) ^ 2)
    set lam : ℝ := 4 * δ / Vtot
    have hlam : 0 < lam := by positivity
    have hev : ∀ p : (∀ i, Ω₁ i) × (∀ j, Ω₂ j),
        (f p.1 p.2 ≤ expVal (prodProb2 (finProdProb P₁) (finProdProb P₂)) (fun q => f q.1 q.2) - δ) ↔
        (δ ≤ (-f p.1 p.2) - expVal (finProdProb P₁) g) := by
      intro p; rw [hE]; constructor <;> intro h <;> linarith
    calc cprob (prodProb2 (finProdProb P₁) (finProdProb P₂))
          (fun p => f p.1 p.2 ≤ expVal (prodProb2 (finProdProb P₁) (finProdProb P₂)) (fun q => f q.1 q.2) - δ)
        = cprob (prodProb2 (finProdProb P₁) (finProdProb P₂))
            (fun p => δ ≤ (-f p.1 p.2) - expVal (finProdProb P₁) g) := cprob_congr _ hev
      _ ≤ Real.exp (-lam * δ) *
            expVal (prodProb2 (finProdProb P₁) (finProdProb P₂))
              (fun p => Real.exp (lam * ((-f p.1 p.2) - expVal (finProdProb P₁) g))) :=
            cprob_markov_exp_upper _ _ δ lam hlam
      _ ≤ Real.exp (-lam * δ) * Real.exp (lam ^ 2 * Vtot / 8) :=
          mul_le_mul_of_nonneg_left (hmgf lam) (Real.exp_pos _).le
      _ = Real.exp (-2 * δ ^ 2 / Vtot) := by
          rw [← Real.exp_add]; congr 1; dsimp [lam]; field_simp [hV.ne']; ring

/-! ### 2. Elementary Analytic & 4-Cycle Helpers -/

/-- Number of ordered 4-cycle witnesses `(v₁, v₂, z)` through `u` inside vertex subset `U`. -/
noncomputable def c4Count {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (u : V) : ℕ :=
  ((U ×ˢ U ×ˢ U).filter fun t =>
    t.1 ≠ t.2.1 ∧ t.2.2 ≠ u ∧
    G.Adj u t.1 ∧ G.Adj u t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2).card

lemma c4Count_mono {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {U₁ U₂ : Finset V} (hsub : U₁ ⊆ U₂) (u : V) :
    c4Count G U₁ u ≤ c4Count G U₂ u := by
  unfold c4Count
  exact Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.product_subset_product hsub (Finset.product_subset_product hsub hsub)))

lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have hpos : 0 < 1 - t := by linarith [ht.2]
    have hlog := ((hasDerivAt_id t).const_sub (1 : ℝ)).log hpos.ne'
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    refine ((hlog.add (hasDerivAt_id t)).add hsq).congr_deriv ?_
    dsimp only [id]
    field_simp [hpos.ne']; ring
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht
        rw [(hg_deriv t ht').deriv]
        exact div_nonneg (mul_nonneg ht'.1 (by linarith [ht'.2])) (by linarith [ht'.2]))
  have hle := hmono ⟨le_refl 0, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  dsimp [g] at hle
  simp only [sub_zero, Real.log_one, add_zero, sq, mul_zero] at hle
  linarith

lemma exp_neg_sub_sq_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x :=
  (Real.exp_le_exp.mpr (log_one_sub_ge hx0 hx1)).trans (Real.exp_log (by linarith)).le

lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x :=
  (Real.exp_le_exp.mpr (by nlinarith)).trans (exp_neg_sub_sq_le_one_sub hx0 hx1)

lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ 2 * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    (show 0 ≤ 1 - x by linarith) hx0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hconv
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hxm : x * Real.exp 1 ≤ 3 * x := by nlinarith
  linarith

lemma one_sub_union_le_prod_exp {a b c : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 4) (hb0 : 0 ≤ b) (hb1 : b ≤ 1 / 4) (hc0 : 0 ≤ c) :
    1 - (a + b - c) ≤ (1 - a) * (1 - b) * Real.exp (2 * c) := by
  have h1 : 1 - (a + b - c) ≤ (1 - a) * (1 - b) + c := by nlinarith
  have h2 : (1 - a) * (1 - b) + c ≤ (1 - a) * (1 - b) * (1 + 2 * c) := by nlinarith
  have h3 : 1 + 2 * c ≤ Real.exp (2 * c) := by linarith [Real.add_one_le_exp (2 * c)]
  exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left h3 (by nlinarith))

/-! ### 3. Degree, Codegree & Part-Choice Distributions -/

/-- Degree of `v` into a finite vertex set `U`. -/
noncomputable def degIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (v : V) : ℕ :=
  (U.filter (G.Adj v)).card

/-- Codegree of `v₁, v₂` inside a finite vertex set `U`. -/
noncomputable def codegIn {V : Type*} [DecidableEq V] (G : SimpleGraph V) (U : Finset V) (v₁ v₂ : V) : ℕ :=
  (U.filter (fun z => G.Adj v₁ z ∧ G.Adj v₂ z)).card

/-- Part-choice distribution: `none` w.p. `1 - ε`, `some v` w.p. `ε / |U|`. -/
noncomputable def partChoiceProb {V : Type*} (U : Finset V) (hU : 0 < U.card)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : FinProb (Option {v : V // v ∈ U}) where
  w
    | none => 1 - ε
    | some _ => ε / (U.card : ℝ)
  nonneg x := by
    cases x with
    | none => linarith
    | some _ => positivity
  sum_eq_one := by
    rw [Fintype.sum_option]
    have hcard : (Fintype.card {v : V // v ∈ U} : ℝ) = (U.card : ℝ) := by
      exact_mod_cast Fintype.card_coe U
    have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hpos.ne']; ring

/-- Bernoulli distribution on `Bool`: `true` w.p. `q`, `false` w.p. `1 - q`. -/
def bernProb {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : FinProb Bool where
  w b := if b then q else 1 - q
  nonneg b := by cases b <;> dsimp <;> linarith
  sum_eq_one := by simp

lemma cprob_bern_true {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    cprob (bernProb hq0 hq1) (fun b => b = true) = q := by
  unfold cprob expVal bernProb ind; simp

lemma cprob_partChoice_none {V : Type*} (U : Finset V) (hU : 0 < U.card)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    cprob (partChoiceProb U hU hε0 hε1) (fun ox => ox = none) = 1 - ε := by
  unfold cprob expVal partChoiceProb ind
  rw [Fintype.sum_option]; simp

lemma cprob_partChoice_notAdj {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (hU : 0 < U.card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (v : V) :
    cprob (partChoiceProb U hU hε0 hε1) (fun ox => ∀ u, ox = some u → ¬ G.Adj v u.1) =
      1 - ε * (degIn G U v : ℝ) / (U.card : ℝ) := by
  unfold cprob expVal partChoiceProb ind
  rw [Fintype.sum_option]; dsimp only
  have hnone : (1 - ε) * (if ∀ u, (none : Option {a : V // a ∈ U}) = some u → ¬ G.Adj v u.1 then (1 : ℝ) else 0) =
      1 - ε := by simp
  have hsome : ∑ u : {a : V // a ∈ U},
      (ε / (U.card : ℝ)) * (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' → ¬ G.Adj v u'.1 then (1 : ℝ) else 0) =
      (ε / (U.card : ℝ)) * ((U.card : ℝ) - (degIn G U v : ℝ)) := by
    rw [← Finset.mul_sum]
    congr 1
    have hcnt : ∑ u : {a : V // a ∈ U},
        (if ¬ G.Adj v u.1 then (1 : ℝ) else 0) =
        ((U.filter (fun a => ¬ G.Adj v a)).card : ℝ) := by
      have h1 : ∑ u : {a : V // a ∈ U}, (if ¬ G.Adj v u.1 then (1 : ℝ) else 0) =
          ∑ a ∈ U, (if ¬ G.Adj v a then (1 : ℝ) else 0) :=
        Finset.sum_attach U (fun a => if ¬ G.Adj v a then (1 : ℝ) else 0)
      rw [h1, Finset.sum_boole]
    calc ∑ u : {a : V // a ∈ U},
            (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' → ¬ G.Adj v u'.1 then (1 : ℝ) else 0)
        = ∑ u : {a : V // a ∈ U}, (if ¬ G.Adj v u.1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => by simp
      _ = ((U.filter (fun a => ¬ G.Adj v a)).card : ℝ) := hcnt
      _ = (U.card : ℝ) - (degIn G U v : ℝ) := by
          unfold degIn
          have h := Finset.card_filter_add_card_filter_not (s := U) (p := G.Adj v)
          have hrR : ((U.filter (G.Adj v)).card : ℝ) + ((U.filter (fun a => ¬ G.Adj v a)).card : ℝ) = (U.card : ℝ) := by
            exact_mod_cast h
          linarith
  have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
  have hnone' : (1 - ε) * (if ∀ (u : {a : V // a ∈ U}), (none : Option {a : V // a ∈ U}) = some u → ¬ G.Adj v u.1 then (1 : ℝ) else 0) = 1 - ε := by simp
  have hsum_eq : (1 - ε) * (if ∀ (u : {a : V // a ∈ U}), (none : Option {a : V // a ∈ U}) = some u → ¬ G.Adj v u.1 then (1 : ℝ) else 0) +
      ∑ u : {a : V // a ∈ U}, (ε / (U.card : ℝ)) * (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' → ¬ G.Adj v u'.1 then (1 : ℝ) else 0) =
      1 - ε * (degIn G U v : ℝ) / (U.card : ℝ) := by
    rw [hnone', hsome]; field_simp [hpos.ne']; ring
  convert hsum_eq

lemma cprob_partChoice_notAdj2 {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (U : Finset V) (hU : 0 < U.card) {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (v₁ v₂ : V) :
    cprob (partChoiceProb U hU hε0 hε1)
      (fun ox => ∀ u, ox = some u → ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1) =
      1 - ε * ((degIn G U v₁ : ℝ) + (degIn G U v₂ : ℝ) - (codegIn G U v₁ v₂ : ℝ)) / (U.card : ℝ) := by
  unfold cprob expVal partChoiceProb ind
  rw [Fintype.sum_option]; dsimp only
  have hnone : (1 - ε) * (if ∀ u, (none : Option {a : V // a ∈ U}) = some u →
      ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1 then (1 : ℝ) else 0) = 1 - ε := by simp
  have hsome : ∑ u : {a : V // a ∈ U},
      (ε / (U.card : ℝ)) * (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' →
        ¬ G.Adj v₁ u'.1 ∧ ¬ G.Adj v₂ u'.1 then (1 : ℝ) else 0) =
      (ε / (U.card : ℝ)) * ((U.card : ℝ) - ((degIn G U v₁ : ℝ) + (degIn G U v₂ : ℝ) - (codegIn G U v₁ v₂ : ℝ))) := by
    rw [← Finset.mul_sum]
    congr 1
    have hbad : (U.filter (fun a => G.Adj v₁ a ∨ G.Adj v₂ a)).card +
        (codegIn G U v₁ v₂) = degIn G U v₁ + degIn G U v₂ := by
      unfold degIn codegIn
      have hu : U.filter (fun a => G.Adj v₁ a ∨ G.Adj v₂ a) =
          U.filter (G.Adj v₁) ∪ U.filter (G.Adj v₂) := Finset.filter_or _ _ _
      have hi : U.filter (fun a => G.Adj v₁ a ∧ G.Adj v₂ a) =
          U.filter (G.Adj v₁) ∩ U.filter (G.Adj v₂) := Finset.filter_and _ _ _
      rw [hu, hi]
      exact Finset.card_union_add_card_inter _ _
    have hgood : (U.filter (fun a => ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a)).card +
        (U.filter (fun a => G.Adj v₁ a ∨ G.Adj v₂ a)).card = U.card := by
      have h := Finset.card_filter_add_card_filter_not (s := U)
        (p := fun a => G.Adj v₁ a ∨ G.Adj v₂ a)
      have heq : U.filter (fun a => ¬ (G.Adj v₁ a ∨ G.Adj v₂ a)) =
          U.filter (fun a => ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a) := by
        ext a; simp [not_or]
      rw [heq] at h; omega
    calc ∑ u : {a : V // a ∈ U},
            (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' →
              ¬ G.Adj v₁ u'.1 ∧ ¬ G.Adj v₂ u'.1 then (1 : ℝ) else 0)
        = ∑ u : {a : V // a ∈ U}, (if ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1 then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun u _ => by simp
      _ = ((U.filter (fun a => ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a)).card : ℝ) := by
          have h1 : ∑ u : {a : V // a ∈ U}, (if ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1 then (1 : ℝ) else 0) =
              ∑ a ∈ U, (if ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a then (1 : ℝ) else 0) :=
            Finset.sum_attach U (fun a => if ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a then (1 : ℝ) else 0)
          rw [h1, Finset.sum_boole]
      _ = (U.card : ℝ) - ((degIn G U v₁ : ℝ) + (degIn G U v₂ : ℝ) - (codegIn G U v₁ v₂ : ℝ)) := by
          have hbR : ((U.filter (fun a => G.Adj v₁ a ∨ G.Adj v₂ a)).card : ℝ) + (codegIn G U v₁ v₂ : ℝ) =
              (degIn G U v₁ : ℝ) + (degIn G U v₂ : ℝ) := by exact_mod_cast hbad
          have hgR : ((U.filter (fun a => ¬ G.Adj v₁ a ∧ ¬ G.Adj v₂ a)).card : ℝ) +
              ((U.filter (fun a => G.Adj v₁ a ∨ G.Adj v₂ a)).card : ℝ) = (U.card : ℝ) := by
            exact_mod_cast hgood
          linarith
  have hpos : (0 : ℝ) < (U.card : ℝ) := by exact_mod_cast hU
  have hnone' : (1 - ε) * (if ∀ (u : {a : V // a ∈ U}), (none : Option {a : V // a ∈ U}) = some u →
      ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1 then (1 : ℝ) else 0) = 1 - ε := by simp
  have hsum_eq : (1 - ε) * (if ∀ (u : {a : V // a ∈ U}), (none : Option {a : V // a ∈ U}) = some u →
      ¬ G.Adj v₁ u.1 ∧ ¬ G.Adj v₂ u.1 then (1 : ℝ) else 0) +
      ∑ u : {a : V // a ∈ U}, (ε / (U.card : ℝ)) * (if ∀ u', (some u : Option {a : V // a ∈ U}) = some u' →
        ¬ G.Adj v₁ u'.1 ∧ ¬ G.Adj v₂ u'.1 then (1 : ℝ) else 0) =
      1 - ε * ((degIn G U v₁ : ℝ) + (degIn G U v₂ : ℝ) - (codegIn G U v₁ v₂ : ℝ)) / (U.card : ℝ) := by
    rw [hnone', hsome]; field_simp [hpos.ne']; ring
  convert hsum_eq

/-! ### 4. `RoundData` Structure & Basic Identities -/

/-- State invariant entering a wasteful nibble round. -/
structure RoundData {V : Type*} [DecidableEq V] (G : SimpleGraph V) {b : ℕ}
    (S : Finset (Fin b)) (P : Fin b → Finset V) (N D Δ Q_max : ℕ) where
  hN : 1 ≤ N
  hD : 1 ≤ D
  hdisj : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → Disjoint (P w₁) (P w₂)
  hcard : ∀ w ∈ S, (P w).card = N
  hindep : ∀ w ∈ S, ∀ u ∈ P w, ∀ v ∈ P w, ¬ G.Adj u v
  hdeg : ∀ w ∈ S, ∀ u ∈ P w, degIn G (S.biUnion P) u ≤ D
  hdeg_part : ∀ w ∈ S, ∀ u ∈ P w, ∀ w' ∈ S, degIn G (P w') u ≤ Δ
  hc4 : ∀ w ∈ S, ∀ u ∈ P w, c4Count G (S.biUnion P) u ≤ Q_max

namespace RoundData

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {b : ℕ}
variable {S : Finset (Fin b)} {P : Fin b → Finset V} {N D Δ Q_max : ℕ}
variable (rd : RoundData G S P N D Δ Q_max)

def s (_rd : RoundData G S P N D Δ Q_max) : ℕ := S.card

noncomputable def partEquiv (rd : RoundData G S P N D Δ Q_max) :
    Fin rd.s ≃ {w : Fin b // w ∈ S} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

noncomputable def VS (_rd : RoundData G S P N D Δ Q_max) : Finset V := S.biUnion P

noncomputable def vtxEquiv (rd : RoundData G S P N D Δ Q_max) :
    Fin rd.VS.card ≃ {v : V // v ∈ rd.VS} :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe rd.VS)).symm

noncomputable def partOf (rd : RoundData G S P N D Δ Q_max)
    (v : {v : V // v ∈ rd.VS}) : {w : Fin b // w ∈ S} :=
  ⟨(Finset.mem_biUnion.mp v.2).choose, (Finset.mem_biUnion.mp v.2).choose_spec.1⟩

lemma mem_partOf (v : {v : V // v ∈ rd.VS}) : v.1 ∈ P (rd.partOf v).1 :=
  (Finset.mem_biUnion.mp v.2).choose_spec.2

lemma partOf_eq_of_mem {v : {v : V // v ∈ rd.VS}} {w : Fin b} (hw : w ∈ S) (hv : v.1 ∈ P w) :
    (rd.partOf v).1 = w := by
  by_contra hne
  exact Finset.disjoint_left.mp (rd.hdisj _ (rd.partOf v).2 w hw hne) (rd.mem_partOf v) hv

lemma partIdx_eq_of_mem {v : {v : V // v ∈ rd.VS}} {i : Fin rd.s}
    (hv : v.1 ∈ P (rd.partEquiv i).1) : rd.partEquiv.symm (rd.partOf v) = i := by
  apply rd.partEquiv.injective
  simp only [Equiv.apply_symm_apply]
  exact Subtype.ext (rd.partOf_eq_of_mem (rd.partEquiv i).2 hv)

lemma deg_sum_eq (v : V) :
    degIn G rd.VS v = ∑ w ∈ S, degIn G (P w) v := by
  unfold degIn VS
  have hpw : (S : Set (Fin b)).PairwiseDisjoint (fun w => (P w).filter (G.Adj v)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact (rd.hdisj w₁ hw₁ w₂ hw₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_biUnion, Finset.card_biUnion hpw]

lemma deg_erase_eq (v : {v : V // v ∈ rd.VS}) :
    ∑ w' ∈ S.erase (rd.partOf v).1, degIn G (P w') v.1 = degIn G rd.VS v.1 := by
  rw [rd.deg_sum_eq v.1]
  have h0 : degIn G (P (rd.partOf v).1) v.1 = 0 := by
    unfold degIn
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u hu
    exact rd.hindep _ (rd.partOf v).2 v.1 (rd.mem_partOf v) u hu
  rw [← Finset.add_sum_erase S (fun w' => degIn G (P w') v.1) (rd.partOf v).2, h0, zero_add]

lemma codeg_sum_eq (v₁ v₂ : V) :
    codegIn G rd.VS v₁ v₂ = ∑ w ∈ S, codegIn G (P w) v₁ v₂ := by
  unfold codegIn VS
  have hpw : (S : Set (Fin b)).PairwiseDisjoint (fun w => (P w).filter (fun z => G.Adj v₁ z ∧ G.Adj v₂ z)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    exact (rd.hdisj w₁ hw₁ w₂ hw₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  rw [Finset.filter_biUnion, Finset.card_biUnion hpw]

lemma codeg_erase_eq (v₁ v₂ : {v : V // v ∈ rd.VS}) :
    ∑ w' ∈ (S.erase (rd.partOf v₁).1).erase (rd.partOf v₂).1, codegIn G (P w') v₁.1 v₂.1 =
      codegIn G rd.VS v₁.1 v₂.1 := by
  rw [rd.codeg_sum_eq v₁.1 v₂.1]
  have h0₁ : codegIn G (P (rd.partOf v₁).1) v₁.1 v₂.1 = 0 := by
    unfold codegIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz h; exact rd.hindep _ (rd.partOf v₁).2 v₁.1 (rd.mem_partOf v₁) z hz h.1
  have h0₂ : codegIn G (P (rd.partOf v₂).1) v₁.1 v₂.1 = 0 := by
    unfold codegIn; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z hz h; exact rd.hindep _ (rd.partOf v₂).2 v₂.1 (rd.mem_partOf v₂) z hz h.2
  rw [← Finset.add_sum_erase S (fun w' => codegIn G (P w') v₁.1 v₂.1) (rd.partOf v₁).2, h0₁, zero_add]
  by_cases heq : (rd.partOf v₂).1 = (rd.partOf v₁).1
  · rw [heq, Finset.erase_eq_of_notMem (Finset.notMem_erase _ _)]
  · rw [← Finset.add_sum_erase (S.erase (rd.partOf v₁).1)
        (fun w' => codegIn G (P w') v₁.1 v₂.1) (Finset.mem_erase.mpr ⟨heq, (rd.partOf v₂).2⟩),
      h0₂, zero_add]

lemma part_card_pos (rd : RoundData G S P N D Δ Q_max) (w : {w : Fin b // w ∈ S}) :
    0 < (P w.1).card := by
  rw [rd.hcard w.1 w.2]; exact rd.hN

/-- Sum of codegrees over distinct neighbor pairs `(v₁, v₂)` of `u` is bounded by `deg(u)^2 + c4Count`. -/
lemma sum_codeg_nbr_le (u : V) :
    ∑ v₁ ∈ rd.VS.filter (G.Adj u),
      ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase v₁, codegIn G rd.VS v₁ v₂ ≤
      (degIn G rd.VS u) ^ 2 + c4Count G rd.VS u := by
  let Nu := rd.VS.filter (G.Adj u)
  let c4Set (v₁ v₂ : V) : Finset V := rd.VS.filter (fun z => z ≠ u ∧ G.Adj v₁ z ∧ G.Adj v₂ z)
  have hsplit : ∀ v₁ v₂ : V, codegIn G rd.VS v₁ v₂ ≤ 1 + (c4Set v₁ v₂).card := by
    intro v₁ v₂
    unfold codegIn c4Set
    have hsub : rd.VS.filter (fun z => G.Adj v₁ z ∧ G.Adj v₂ z) ⊆
        insert u (rd.VS.filter (fun z => z ≠ u ∧ G.Adj v₁ z ∧ G.Adj v₂ z)) := by
      intro z hz
      rcases mem_filter.mp hz with ⟨hzV, h1, h2⟩
      by_cases hzu : z = u
      · exact hzu ▸ mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.mpr ⟨hzV, hzu, h1, h2⟩)
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _) |>.trans (by omega)
  have h1 : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, (1 : ℕ) ≤ (degIn G rd.VS u) ^ 2 := by
    calc ∑ v₁ ∈ Nu, ∑ _v₂ ∈ Nu.erase v₁, (1 : ℕ)
        = ∑ v₁ ∈ Nu, (Nu.erase v₁).card := by simp
      _ ≤ ∑ _v₁ ∈ Nu, Nu.card := Finset.sum_le_sum fun v₁ _ => Finset.card_erase_le
      _ = Nu.card * Nu.card := by simp
      _ = (degIn G rd.VS u) ^ 2 := by unfold Nu degIn; ring
  have h2 : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, (c4Set v₁ v₂).card ≤ c4Count G rd.VS u := by
    unfold c4Count
    let T := (rd.VS ×ˢ rd.VS ×ˢ rd.VS).filter fun t =>
      t.1 ≠ t.2.1 ∧ t.2.2 ≠ u ∧ G.Adj u t.1 ∧ G.Adj u t.2.1 ∧ G.Adj t.1 t.2.2 ∧ G.Adj t.2.1 t.2.2
    let P := Nu.sigma fun v₁ => (Nu.erase v₁).sigma fun v₂ => c4Set v₁ v₂
    have hcard_P : P.card = ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, (c4Set v₁ v₂).card := by
      simp [P, Finset.card_sigma]
    rw [← hcard_P]
    refine Finset.card_le_card_of_injOn (fun x => (x.1, x.2.1, x.2.2)) ?_ ?_
    · intro x hx
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Nu, c4Set, mem_filter, mem_erase] at hx
      rcases hx with ⟨⟨hv1V, ha1⟩, ⟨hne, hv2V, ha2⟩, ⟨hzV, hzu, h1z, h2z⟩⟩
      exact mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hv1V, Finset.mem_product.mpr ⟨hv2V, hzV⟩⟩,
        hne.symm, hzu, ha1, ha2, h1z, h2z⟩
    · intro x _ y _ heq
      have h1 : x.1 = y.1 := congrArg Prod.fst heq
      have h2 : x.2.1 = y.2.1 := congrArg (fun t => t.2.1) heq
      have h3 : x.2.2 = y.2.2 := congrArg (fun t => t.2.2) heq
      cases x with
      | mk a x2 =>
        cases x2 with
        | mk b c =>
          cases y with
          | mk a' y2 =>
            cases y2 with
            | mk b' c' =>
              dsimp at h1 h2 h3
              subst h1; subst h2; subst h3; rfl
  calc ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, codegIn G rd.VS v₁ v₂
      ≤ ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, (1 + (c4Set v₁ v₂).card) :=
        Finset.sum_le_sum fun v₁ _ => Finset.sum_le_sum fun v₂ _ => hsplit v₁ v₂
    _ = (∑ v₁ ∈ Nu, ∑ _v₂ ∈ Nu.erase v₁, (1 : ℕ)) +
        (∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, (c4Set v₁ v₂).card) := by
        simp_rw [Finset.sum_add_distrib]
    _ ≤ (degIn G rd.VS u) ^ 2 + c4Count G rd.VS u := Nat.add_le_add h1 h2

/-! ### 5. Round Distributions & Random Variables -/

abbrev XSpace : Type _ := ∀ i : Fin rd.s, Option {v : V // v ∈ P (rd.partEquiv i).1}
abbrev WSpace : Type _ := Fin rd.VS.card → Bool

/-- Target uniform retention probability `q_target = exp(-c_step * (1 + 1/10^6))`. -/
noncomputable def qTarget (c_step : ℝ) : ℝ :=
  Real.exp (-c_step * (1 + 1 / 1000000))

/-- Survival probability of `v ∈ VS` before wasteful thinning. -/
noncomputable def pSurv (rd : RoundData G S P N D Δ Q_max) (ε : ℝ) (v : {v : V // v ∈ rd.VS}) : ℝ :=
  ∏ w' ∈ S.erase (rd.partOf v).1, (1 - ε * (degIn G (P w') v.1 : ℝ) / N)

/-- Nibble activation probability `ε = c_step * N / D` (so `ε * D / N = c_step`). -/
noncomputable def epsOf (_rd : RoundData G S P N D Δ Q_max) (c_step : ℝ) : ℝ :=
  c_step * (N : ℝ) / D

lemma qTarget_pos (c_step : ℝ) : 0 < qTarget c_step := Real.exp_pos _

lemma qTarget_le_one {c_step : ℝ} (hc0 : 0 ≤ c_step) : qTarget c_step ≤ 1 := by
  unfold qTarget; exact Real.exp_le_one_iff.mpr (by linarith)

lemma qTarget_le_pSurv {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) :
    ∀ v : {v : V // v ∈ rd.VS}, qTarget c_step ≤ rd.pSurv (rd.epsOf c_step) v := by
  intro v
  set ε : ℝ := rd.epsOf c_step
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast rd.hD
  have hε0 : 0 ≤ ε := by dsimp [ε, epsOf]; positivity
  have hεΔ : ε * (Δ : ℝ) / N = c_step * (Δ : ℝ) / D := by
    dsimp [ε, epsOf]; field_simp [hN_pos.ne', hD_pos.ne']
  have hεD : ε * (D : ℝ) / N = c_step := by
    dsimp [ε, epsOf]; field_simp [hN_pos.ne', hD_pos.ne']
  have hfact : ∀ w' ∈ S.erase (rd.partOf v).1,
      Real.exp (-(1 + 1 / 1000000) * (ε * (degIn G (P w') v.1 : ℝ) / N)) ≤
        1 - ε * (degIn G (P w') v.1 : ℝ) / N := by
    intro w' hw'
    set x : ℝ := ε * (degIn G (P w') v.1 : ℝ) / N
    have hd_le : (degIn G (P w') v.1 : ℝ) ≤ Δ := by
      exact_mod_cast rd.hdeg_part _ (rd.partOf v).2 _ (rd.mem_partOf v) _ (Finset.mem_of_mem_erase hw')
    have hx0 : 0 ≤ x := by positivity
    have hxΔ : x ≤ 1 / 1000000 := by
      calc x ≤ ε * (Δ : ℝ) / N :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le hε0) hN_pos.le
        _ = c_step * (Δ : ℝ) / D := hεΔ
        _ ≤ 1 / 1000000 := hΔ
    have hx12 : x ≤ 1 / 2 := by linarith
    have hsq_le : x ^ 2 ≤ (1 / 1000000) * x := by nlinarith
    exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_neg_sub_sq_le_one_sub hx0 hx12)
  have hprod_le : ∏ w' ∈ S.erase (rd.partOf v).1,
      Real.exp (-(1 + 1 / 1000000) * (ε * (degIn G (P w') v.1 : ℝ) / N)) ≤
      rd.pSurv ε v :=
    Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hfact
  rw [← Real.exp_sum] at hprod_le
  have hsum : ∑ w' ∈ S.erase (rd.partOf v).1,
      -(1 + 1 / 1000000) * (ε * (degIn G (P w') v.1 : ℝ) / N) =
      -(1 + 1 / 1000000) * (ε * (degIn G rd.VS v.1 : ℝ) / N) := by
    have hds : ∑ w' ∈ S.erase (rd.partOf v).1, (degIn G (P w') v.1 : ℝ) =
        (degIn G rd.VS v.1 : ℝ) := by exact_mod_cast rd.deg_erase_eq v
    calc ∑ w' ∈ S.erase (rd.partOf v).1,
            -(1 + 1 / 1000000) * (ε * (degIn G (P w') v.1 : ℝ) / N)
        = -(1 + 1 / 1000000) * (ε / N) * ∑ w' ∈ S.erase (rd.partOf v).1, (degIn G (P w') v.1 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = -(1 + 1 / 1000000) * (ε * (degIn G rd.VS v.1 : ℝ) / N) := by rw [hds]; ring
  rw [hsum] at hprod_le
  have hdeg_le : (degIn G rd.VS v.1 : ℝ) ≤ D := by
    exact_mod_cast rd.hdeg _ (rd.partOf v).2 _ (rd.mem_partOf v)
  have hle_c : ε * (degIn G rd.VS v.1 : ℝ) / N ≤ c_step := by
    calc ε * (degIn G rd.VS v.1 : ℝ) / N ≤ ε * (D : ℝ) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdeg_le hε0) hN_pos.le
      _ = c_step := hεD
  exact (Real.exp_le_exp.mpr (by nlinarith)).trans hprod_le

lemma pSurv_le_one {ε : ℝ} (hε0 : 0 ≤ ε) (hεΔ : ε * (Δ : ℝ) / N ≤ 1)
    (v : {v : V // v ∈ rd.VS}) :
    rd.pSurv ε v ≤ 1 := by
  unfold pSurv
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  refine Finset.prod_le_one ?_ ?_
  · intro w' hw'
    have hd_le : (degIn G (P w') v.1 : ℝ) ≤ Δ := by
      exact_mod_cast rd.hdeg_part _ (rd.partOf v).2 _ (rd.mem_partOf v) _ (Finset.mem_of_mem_erase hw')
    have : ε * (degIn G (P w') v.1 : ℝ) / N ≤ ε * (Δ : ℝ) / N :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd_le hε0) hN_pos.le
    linarith
  · intro w' _
    have hnn : 0 ≤ ε * (degIn G (P w') v.1 : ℝ) / N :=
      div_nonneg (mul_nonneg hε0 (Nat.cast_nonneg _)) hN_pos.le
    linarith

/-- Part-choice product distribution `P_X`. -/
noncomputable def PX {c_step : ℝ} (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1) :
    FinProb rd.XSpace :=
  finProdProb fun i => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1

/-- Wasteful-thinning coin product distribution `P_W`. -/
noncomputable def PW {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) :
    FinProb rd.WSpace :=
  finProdProb fun j =>
    have hq_le := rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)
    have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) := lt_of_lt_of_le (qTarget_pos c_step) hq_le
    bernProb (div_nonneg (qTarget_pos c_step).le hps_pos.le) ((div_le_one hps_pos).mpr hq_le)

/-- Full round distribution `P_round = P_X × P_W`. -/
noncomputable def PRound {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1) :
    FinProb (rd.XSpace × rd.WSpace) :=
  prodProb2 (rd.PX hε0 hε1) (rd.PW hc0 hΔ)

/-- Non-dependent lookup of the vertex chosen for part `w` in sample `x`. -/
noncomputable def chosenAcc (x : rd.XSpace) (w : Fin b) : Option V :=
  if hw : w ∈ S then (x (rd.partEquiv.symm ⟨w, hw⟩)).map Subtype.val else none

/-- `v ∈ VS` has no conflicting active neighbor in `x`. -/
def survX (x : rd.XSpace) (v : {v : V // v ∈ rd.VS}) : Prop :=
  ∀ i : Fin rd.s, (rd.partEquiv i).1 ≠ (rd.partOf v).1 →
    ∀ u, x i = some u → ¬ G.Adj v.1 u.1

/-- `w ∈ S` is permanently accepted (active and conflict-free against all other active parts). -/
def acceptedPart (x : rd.XSpace) (w : Fin b) : Prop :=
  w ∈ S ∧ ∃ u : V, rd.chosenAcc x w = some u ∧
    ∀ i : Fin rd.s, (rd.partEquiv i).1 ≠ w → ∀ u', x i = some u' → ¬ G.Adj u u'.1

/-- Indicator `Y_v = 1[X_{part(v)} = none ∧ survX v ∧ W_v = true]`. -/
noncomputable def indY (p : rd.XSpace × rd.WSpace) (v : {v : V // v ∈ rd.VS}) : ℝ :=
  ind (p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ survX rd p.1 v ∧ p.2 (rd.vtxEquiv.symm v) = true)

/-- Indicator `R_v = 1[survX v ∧ W_v = true]`. -/
noncomputable def indR (p : rd.XSpace × rd.WSpace) (v : {v : V // v ∈ rd.VS}) : ℝ :=
  ind (survX rd p.1 v ∧ p.2 (rd.vtxEquiv.symm v) = true)

/-- Surviving count `N'_w` of part `w`. -/
noncomputable def Nprime (p : rd.XSpace × rd.WSpace) (w : {w : Fin b // w ∈ S}) : ℝ :=
  ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1), rd.indR p v

/-- One-hop inactive surviving degree `Term1(u)` for `u ∈ P w`. -/
noncomputable def term1 (p : rd.XSpace × rd.WSpace) (w : {w : Fin b // w ∈ S}) (u : V) : ℝ :=
  ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w.1 ∧ G.Adj u v.1), rd.indY p v

/-- Dominating two-hop conflict indicator `Term2_tilde(u)` for `u ∈ P w`. -/
noncomputable def term2Tilde (x : rd.XSpace) (w : {w : Fin b // w ∈ S}) (u : V) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1),
    (degIn G (P (rd.partEquiv i).1) u : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
        ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
          ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
            ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z)

/-- Variance proxy `Z_w = ∑_{u ∈ P w} (Term1(u) - μ_1(u))^2`. -/
noncomputable def Zw (p : rd.XSpace × rd.WSpace) (c_step : ℝ) (w : {w : Fin b // w ∈ S}) : ℝ :=
  ∑ u ∈ P w.1, (rd.term1 p w u - (1 - rd.epsOf c_step) * qTarget c_step * (degIn G rd.VS u : ℝ)) ^ 2

/-- 3rd-moment proxy `T2_3(w) = ∑_{u ∈ P w} Term2_tilde(u)^3`. -/
noncomputable def T2_3 (x : rd.XSpace) (w : {w : Fin b // w ∈ S}) : ℝ :=
  ∑ u ∈ P w.1, (rd.term2Tilde x w u) ^ 3

/-! ### 6. Exact First-Moment Identities -/

lemma cprob_survX {c_step : ℝ} (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (v : {v : V // v ∈ rd.VS}) :
    cprob (rd.PX hε0 hε1) (fun x => survX rd x v) = rd.pSurv (rd.epsOf c_step) v := by
  unfold PX survX pSurv
  have h1 := cprob_finProdProb_forall
    (fun i : Fin rd.s => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
    (fun i ox => (rd.partEquiv i).1 ≠ (rd.partOf v).1 → ∀ u, ox = some u → ¬ G.Adj v.1 u.1)
  rw [h1]
  have hfac : ∀ i : Fin rd.s,
      cprob (partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
        (fun ox => (rd.partEquiv i).1 ≠ (rd.partOf v).1 → ∀ u, ox = some u → ¬ G.Adj v.1 u.1) =
      if (rd.partEquiv i).1 ≠ (rd.partOf v).1
      then 1 - rd.epsOf c_step * (degIn G (P (rd.partEquiv i).1) v.1 : ℝ) / N
      else 1 := by
    intro i
    by_cases hne : (rd.partEquiv i).1 ≠ (rd.partOf v).1
    · rw [if_pos hne]
      have hcon := cprob_congr (partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
        (p := fun ox => (rd.partEquiv i).1 ≠ (rd.partOf v).1 → ∀ u : {a : V // a ∈ P (rd.partEquiv i).1}, ox = some u → ¬ G.Adj v.1 u.1)
        (q := fun ox => ∀ u : {a : V // a ∈ P (rd.partEquiv i).1}, ox = some u → ¬ G.Adj v.1 u.1)
        (fun _ => ⟨fun h => h hne, fun h _ => h⟩)
      rw [hcon, cprob_partChoice_notAdj, rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2]
    · rw [if_neg hne]; unfold cprob
      have heq : (fun ox : Option {a : V // a ∈ P (rd.partEquiv i).1} =>
          ind ((rd.partEquiv i).1 ≠ (rd.partOf v).1 → ∀ u, ox = some u → ¬ G.Adj v.1 u.1)) =
          fun _ => (1 : ℝ) := funext fun _ => by unfold ind; exact if_pos (fun h => absurd h hne)
      rw [heq, expVal_const]
  simp_rw [hfac]
  rw [← Finset.prod_filter]
  refine Finset.prod_nbij (fun i : Fin rd.s => (rd.partEquiv i).1) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_erase.mpr ⟨(mem_filter.mp hi).2, (rd.partEquiv i).2⟩
  · intro i₁ _ i₂ _ h
    exact rd.partEquiv.injective (Subtype.ext h)
  · intro w hw
    rcases Finset.mem_erase.mp hw with ⟨hne, hwS⟩
    refine ⟨rd.partEquiv.symm ⟨w, hwS⟩, ?_, by simp⟩
    exact mem_filter.mpr ⟨mem_univ _, by simpa using hne⟩
  · intro _ _; rfl

lemma cprob_PW_single {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) (v : {v : V // v ∈ rd.VS}) :
    cprob (rd.PW hc0 hΔ) (fun w => w (rd.vtxEquiv.symm v) = true) =
      qTarget c_step / rd.pSurv (rd.epsOf c_step) v := by
  unfold PW
  set j0 := rd.vtxEquiv.symm v
  have hcon : cprob (rd.PW hc0 hΔ) (fun w => w j0 = true) =
      cprob (rd.PW hc0 hΔ) (fun w => ∀ j : Fin rd.VS.card, j = j0 → w j = true) :=
    cprob_congr _ (fun w => ⟨fun h _ heq => heq ▸ h, fun h => h j0 rfl⟩)
  change cprob (rd.PW hc0 hΔ) (fun w => w j0 = true) = _
  rw [hcon]; unfold PW
  have hpr := cprob_finProdProb_forall
    (fun j : Fin rd.VS.card =>
      have hq_le := rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)
      have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) := lt_of_lt_of_le (qTarget_pos c_step) hq_le
      bernProb (div_nonneg (qTarget_pos c_step).le hps_pos.le) ((div_le_one hps_pos).mpr hq_le))
    (fun j b => j = j0 → b = true)
  rw [hpr]
  have hfac : ∀ j : Fin rd.VS.card,
      cprob (bernProb (div_nonneg (qTarget_pos c_step).le
          (lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j))).le)
          ((div_le_one (lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)))).mpr
            (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j))))
        (fun b => j = j0 → b = true) =
      if j = j0 then qTarget c_step / rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) else 1 := by
    intro j
    by_cases hj : j = j0
    · rw [if_pos hj]
      rw [cprob_congr _ (q := fun b => b = true) (fun b => ⟨fun h => h hj, fun h _ => h⟩)]
      exact cprob_bern_true _ _
    · rw [if_neg hj]; unfold cprob
      have heq : (fun b => ind (j = j0 → b = true)) = fun _ => (1 : ℝ) :=
        funext fun _ => by unfold ind; exact if_pos (fun h => absurd h hj)
      rw [heq, expVal_const]
  simp_rw [hfac]
  rw [Finset.prod_ite_eq' Finset.univ j0]
  simp [j0]

lemma expVal_indR {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (v : {v : V // v ∈ rd.VS}) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indR p v) = qTarget c_step := by
  unfold PRound indR
  have hsplit : (fun p : rd.XSpace × rd.WSpace =>
      ind (survX rd p.1 v ∧ p.2 (rd.vtxEquiv.symm v) = true)) =
      fun p => ind (survX rd p.1 v) * ind (p.2 (rd.vtxEquiv.symm v) = true) :=
    funext fun p => ind_and _ _
  rw [hsplit, expVal_prodProb2_mul (rd.PX hε0 hε1) (rd.PW hc0 hΔ)
    (fun x => ind (survX rd x v)) (fun w => ind (w (rd.vtxEquiv.symm v) = true))]
  show cprob (rd.PX hε0 hε1) _ * cprob (rd.PW hc0 hΔ) _ = qTarget c_step
  rw [rd.cprob_survX hε0 hε1 v, rd.cprob_PW_single hc0 hΔ v]
  have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) v :=
    lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v)
  field_simp [hps_pos.ne']

lemma expVal_Nprime {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (w : {w : Fin b // w ∈ S}) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.Nprime p w) = qTarget c_step * (N : ℝ) := by
  unfold Nprime
  have hswap : expVal (rd.PRound hc0 hΔ hε0 hε1)
      (fun p => ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1), rd.indR p v) =
      ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1),
        expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indR p v) := by
    unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  simp_rw [rd.expVal_indR hc0 hΔ hε0 hε1]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1)).card = N := by
    have heq : (rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1)).card = (P w.1).card := by
      refine Finset.card_nbij (fun v => v.1) ?_ ?_ ?_
      · intro v hv
        have := (mem_filter.mp hv).2
        rw [← this]; exact rd.mem_partOf v
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro u hu
        have huV : u ∈ rd.VS := Finset.mem_biUnion.mpr ⟨w.1, w.2, hu⟩
        refine ⟨⟨u, huV⟩, mem_filter.mpr ⟨mem_attach _ _, rd.partOf_eq_of_mem w.2 hu⟩, rfl⟩
    rw [heq, rd.hcard w.1 w.2]
  rw [hcard]; ring

lemma expVal_indY {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (v : {v : V // v ∈ rd.VS}) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indY p v) =
      (1 - rd.epsOf c_step) * qTarget c_step := by
  unfold PRound indY
  have hsplit : (fun p : rd.XSpace × rd.WSpace =>
      ind (p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ survX rd p.1 v ∧ p.2 (rd.vtxEquiv.symm v) = true)) =
      fun p => ind (p.1 (rd.partEquiv.symm (rd.partOf v)) = none ∧ survX rd p.1 v) *
               ind (p.2 (rd.vtxEquiv.symm v) = true) :=
    funext fun p => by rw [← ind_and]; exact ind_congr and_assoc.symm
  rw [hsplit, expVal_prodProb2_mul (rd.PX hε0 hε1) (rd.PW hc0 hΔ)
    (fun x => ind (x (rd.partEquiv.symm (rd.partOf v)) = none ∧ survX rd x v))
    (fun w => ind (w (rd.vtxEquiv.symm v) = true))]
  show cprob (rd.PX hε0 hε1) _ * cprob (rd.PW hc0 hΔ) _ = _
  rw [rd.cprob_PW_single hc0 hΔ v]
  set i0 := rd.partEquiv.symm (rd.partOf v)
  have hX : cprob (rd.PX hε0 hε1) (fun x => x i0 = none ∧ survX rd x v) =
      (1 - rd.epsOf c_step) * rd.pSurv (rd.epsOf c_step) v := by
    unfold PX
    rw [cprob_congr _ (q := fun x => ∀ i : Fin rd.s,
      if i = i0 then x i = none else ∀ u, x i = some u → ¬ G.Adj v.1 u.1) (fun x => by
        constructor
        · rintro ⟨h0, hs⟩ i
          by_cases hi : i = i0
          · subst hi; simp [h0]
          · simp only [hi, ↓reduceIte]
            apply hs i
            intro heq; apply hi; apply rd.partEquiv.injective
            simp only [i0, Equiv.apply_symm_apply]; exact Subtype.ext heq
        · intro h
          refine ⟨by simpa using h i0, fun i hi u hu => ?_⟩
          have hne : i ≠ i0 := by
            intro heq; subst heq; apply hi; simp [i0]
          have := h i; simp only [hne, ↓reduceIte] at this
          exact this u hu)]
    have hprod := cprob_finProdProb_forall
      (fun i : Fin rd.s => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
      (fun i ox => if i = i0 then ox = none else ∀ u, ox = some u → ¬ G.Adj v.1 u.1)
    rw [hprod]
    have hfac : ∀ i : Fin rd.s,
        cprob (partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
          (fun ox => if i = i0 then ox = none else ∀ u, ox = some u → ¬ G.Adj v.1 u.1) =
        if i = i0 then 1 - rd.epsOf c_step
        else 1 - rd.epsOf c_step * (degIn G (P (rd.partEquiv i).1) v.1 : ℝ) / N := by
      intro i
      by_cases hi : i = i0
      · simp [hi, cprob_partChoice_none]
      · rw [if_neg hi]
        rw [cprob_congr _ (q := fun ox => ∀ u, ox = some u → ¬ G.Adj v.1 u.1) (fun _ => by simp [hi])]
        rw [cprob_partChoice_notAdj, rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2]
    simp_rw [hfac]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [↓reduceIte]
    congr 1
    unfold pSurv
    refine Finset.prod_nbij (fun i : Fin rd.s => (rd.partEquiv i).1) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i ≠ i0 := (mem_erase.mp hi).1
      refine Finset.mem_erase.mpr ⟨?_, (rd.partEquiv i).2⟩
      intro heq; apply hne; apply rd.partEquiv.injective
      simp only [i0, Equiv.apply_symm_apply]; exact Subtype.ext heq
    · intro i₁ _ i₂ _ h; exact rd.partEquiv.injective (Subtype.ext h)
    · intro w hw
      rcases Finset.mem_erase.mp hw with ⟨hne, hwS⟩
      refine ⟨rd.partEquiv.symm ⟨w, hwS⟩, Finset.mem_erase.mpr ⟨?_, mem_univ _⟩, by simp⟩
      intro heq; apply hne
      have := congrArg (fun j => (rd.partEquiv j).1) heq
      simpa [i0] using this
    · intro i hi
      rw [if_neg (mem_erase.mp hi).1]
  rw [hX]
  have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) v :=
    lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v)
  field_simp [hps_pos.ne']

lemma expVal_term1 {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (w : {w : Fin b // w ∈ S}) {u : V} (hu : u ∈ P w.1) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.term1 p w u) =
      (1 - rd.epsOf c_step) * qTarget c_step * (degIn G rd.VS u : ℝ) := by
  unfold term1
  have hswap : expVal (rd.PRound hc0 hΔ hε0 hε1)
      (fun p => ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w.1 ∧ G.Adj u v.1), rd.indY p v) =
      ∑ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w.1 ∧ G.Adj u v.1),
        expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indY p v) := by
    unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  simp_rw [rd.expVal_indY hc0 hΔ hε0 hε1]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w.1 ∧ G.Adj u v.1)).card =
      degIn G rd.VS u := by
    unfold degIn
    refine Finset.card_nbij (fun v => v.1) ?_ ?_ ?_
    · intro v hv; exact mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2.2⟩
    · intro v₁ _ v₂ _ h; exact Subtype.ext h
    · intro z hz
      rcases mem_filter.mp hz with ⟨hzV, hadj⟩
      refine ⟨⟨z, hzV⟩, mem_filter.mpr ⟨mem_attach _ _, ?_, hadj⟩, rfl⟩
      intro heq
      exact rd.hindep w.1 w.2 u hu z (heq ▸ rd.mem_partOf ⟨z, hzV⟩) hadj
  rw [hcard]; ring

end RoundData

end Erdos811.LocallySparseNibble
