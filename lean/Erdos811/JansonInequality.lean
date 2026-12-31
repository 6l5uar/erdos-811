import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Self-Contained Finite Harris/FKG & Weighted Janson Inequality (`JansonInequality.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Zero heavy `MeasureTheory` imports: works directly over the finite product Bernoulli
space `Fin N → Bool` via explicit `Finset.univ` weighted sums.

## Main Results
1. `prodProb p f` — expectation over independent `ω i ~ Bernoulli(p i)`.
2. `harris_fkg_increasing` — Harris/FKG inequality for monotone increasing functions.
3. `harris_fkg_decreasing` — Harris/FKG inequality for monotone decreasing functions.
4. `janson_ineq_I` — Boppana–Spencer Janson's inequality:
   `prodProb p (allAvoid A) ≤ Real.exp (-μ + Δ / 2)`
   where `Δ = ∑ i : Fin M, ∑ j ∈ (univ.filter (fun j => j < i ∧ ¬ Disjoint (A j) (A i))), prob(E_i ∧ E_j)`.
   (Note: `Δ` here is the **unordered-pair** sum, so the exponent is `-μ + Δ`!)
5. `janson_ineq_weighted` — Weighted Janson inequality via auxiliary Bernoulli coins:
   for any `q : Fin M → ℝ` with `∀ i, 0 ≤ q i ∧ q i ≤ 1`,
   `prodProb p (allAvoidSupp A q) ≤ Real.exp (-(μ_q ^ 2) / (2 * (μ_q + 2 * Δ_q)))`,
   where `μ_q = ∑ i, q i * prob(E_i)` and
   `Δ_q = ∑ i, ∑ j ∈ univ.filter (fun j => j < i ∧ ¬ Disjoint (A j) (A i)), q i * q j * prob(E_i ∧ E_j)`.
-/

namespace Erdos811.Janson

open Finset
open scoped BigOperators

/-! ### 1. Finite Product Bernoulli Measure on `Fin N → Bool` -/

/-- Weight of an outcome `ω : Fin N → Bool` under independent `Bernoulli(p i)`. -/
def bernWt {N : ℕ} (p : Fin N → ℝ) (ω : Fin N → Bool) : ℝ :=
  ∏ i : Fin N, if ω i then p i else 1 - p i

/-- Expectation of `f : (Fin N → Bool) → ℝ` under independent `Bernoulli(p i)`. -/
def prodProb {N : ℕ} (p : Fin N → ℝ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  ∑ ω : Fin N → Bool, bernWt p ω * f ω

lemma bernWt_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (ω : Fin N → Bool) : 0 ≤ bernWt p ω := by
  apply Finset.prod_nonneg
  intro i _
  by_cases h : ω i = true
  · simp [h, (hp i).1]
  · simp [h]; linarith [(hp i).2]

lemma bernWt_succ {N : ℕ} (p : Fin (N + 1) → ℝ) (b : Bool) (ω : Fin N → Bool) :
    bernWt p (Fin.cons b ω) = (if b then p 0 else 1 - p 0) * bernWt (p ∘ Fin.succ) ω := by
  unfold bernWt
  rw [Fin.prod_univ_succ]
  simp [Fin.cons_zero, Fin.cons_succ]

lemma prodProb_succ {N : ℕ} (p : Fin (N + 1) → ℝ) (f : (Fin (N + 1) → Bool) → ℝ) :
    prodProb p f =
      p 0 * prodProb (p ∘ Fin.succ) (fun ω => f (Fin.cons true ω)) +
      (1 - p 0) * prodProb (p ∘ Fin.succ) (fun ω => f (Fin.cons false ω)) := by
  unfold prodProb
  let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun ⟨b, ω⟩ => Fin.cons b ω
      invFun := fun ω => (ω 0, ω ∘ Fin.succ)
      left_inv := fun ⟨b, ω⟩ => by
        ext
        · simp [Fin.cons_zero]
        · simp [Fin.cons_succ]
      right_inv := fun ω => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hbool : ∀ g : Bool → ℝ, ∑ b : Bool, g b = g true + g false := fun g => by
    simp
  rw [hbool]
  simp only [e, Equiv.coe_fn_mk, bernWt_succ, ↓reduceIte, Bool.false_eq_true,
    Finset.mul_sum, mul_assoc]

lemma prodProb_const {N : ℕ} (p : Fin N → ℝ) (c : ℝ) :
    prodProb p (fun _ => c) = c := by
  induction N with
  | zero =>
    unfold prodProb bernWt
    simp
  | succ N ih =>
    rw [prodProb_succ, ih (p ∘ Fin.succ)]
    ring

lemma prodProb_one {N : ℕ} (p : Fin N → ℝ) : prodProb p (fun _ => 1) = 1 :=
  prodProb_const p 1

lemma prodProb_mono {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : (Fin N → Bool) → ℝ} (hfg : ∀ ω, f ω ≤ g ω) :
    prodProb p f ≤ prodProb p g := by
  apply Finset.sum_le_sum
  intro ω _
  exact mul_le_mul_of_nonneg_left (hfg ω) (bernWt_nonneg hp ω)

lemma prodProb_nonneg {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f : (Fin N → Bool) → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    0 ≤ prodProb p f := by
  apply Finset.sum_nonneg
  intro ω _
  exact mul_nonneg (bernWt_nonneg hp ω) (hf ω)

lemma prodProb_add {N : ℕ} (p : Fin N → ℝ) (f g : (Fin N → Bool) → ℝ) :
    prodProb p (fun ω => f ω + g ω) = prodProb p f + prodProb p g := by
  unfold prodProb
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma prodProb_sub {N : ℕ} (p : Fin N → ℝ) (f g : (Fin N → Bool) → ℝ) :
    prodProb p (fun ω => f ω - g ω) = prodProb p f - prodProb p g := by
  unfold prodProb
  simp_rw [mul_sub, Finset.sum_sub_distrib]

lemma prodProb_const_mul {N : ℕ} (p : Fin N → ℝ) (c : ℝ) (f : (Fin N → Bool) → ℝ) :
    prodProb p (fun ω => c * f ω) = c * prodProb p f := by
  unfold prodProb
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => by ring

/-! ### 2. Harris / FKG Inequality -/

/-- Monotone increasing function on `Fin N → Bool`. -/
def IsIncreasing {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin N → Bool, (∀ i, ω₁ i = true → ω₂ i = true) → f ω₁ ≤ f ω₂

/-- Monotone decreasing function on `Fin N → Bool`. -/
def IsDecreasing {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ ω₁ ω₂ : Fin N → Bool, (∀ i, ω₁ i = true → ω₂ i = true) → f ω₂ ≤ f ω₁

/-- **Harris / FKG Inequality (Increasing):**
For independent Bernoulli random variables and increasing `f, g`,
`E[f * g] ≥ E[f] * E[g]`. -/
theorem harris_fkg_increasing {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : (Fin N → Bool) → ℝ} (hf : IsIncreasing f) (hg : IsIncreasing g) :
    prodProb p f * prodProb p g ≤ prodProb p (fun ω => f ω * g ω) := by
  induction N with
  | zero =>
    have huniq : ∀ ω : Fin 0 → Bool, ω = (fun i => i.elim0) := fun ω => funext fun i => i.elim0
    unfold prodProb bernWt
    have hcard : (Finset.univ : Finset (Fin 0 → Bool)) = {fun i => i.elim0} := by
      ext ω; simp only [mem_univ, mem_singleton, true_iff]; exact huniq ω
    rw [hcard]
    simp
  | succ N ih =>
    let p' : Fin N → ℝ := p ∘ Fin.succ
    have hp' : ∀ i, 0 ≤ p' i ∧ p' i ≤ 1 := fun i => hp i.succ
    let f1 : (Fin N → Bool) → ℝ := fun ω => f (Fin.cons true ω)
    let f0 : (Fin N → Bool) → ℝ := fun ω => f (Fin.cons false ω)
    let g1 : (Fin N → Bool) → ℝ := fun ω => g (Fin.cons true ω)
    let g0 : (Fin N → Bool) → ℝ := fun ω => g (Fin.cons false ω)
    have hf1 : IsIncreasing f1 := fun ω₁ ω₂ h => hf _ _ (Fin.cases (by simp) (fun i hi => by simpa using h i hi))
    have hf0 : IsIncreasing f0 := fun ω₁ ω₂ h => hf _ _ (Fin.cases (by simp) (fun i hi => by simpa using h i hi))
    have hg1 : IsIncreasing g1 := fun ω₁ ω₂ h => hg _ _ (Fin.cases (by simp) (fun i hi => by simpa using h i hi))
    have hg0 : IsIncreasing g0 := fun ω₁ ω₂ h => hg _ _ (Fin.cases (by simp) (fun i hi => by simpa using h i hi))
    have hf01 : ∀ ω, f0 ω ≤ f1 ω := fun ω =>
      hf _ _ (Fin.cases (by simp) (fun i hi => by simpa using hi))
    have hg01 : ∀ ω, g0 ω ≤ g1 ω := fun ω =>
      hg _ _ (Fin.cases (by simp) (fun i hi => by simpa using hi))
    have hE_f : prodProb p' f0 ≤ prodProb p' f1 := prodProb_mono hp' hf01
    have hE_g : prodProb p' g0 ≤ prodProb p' g1 := prodProb_mono hp' hg01
    have hih1 : prodProb p' f1 * prodProb p' g1 ≤ prodProb p' (fun ω => f1 ω * g1 ω) :=
      ih hp' hf1 hg1
    have hih0 : prodProb p' f0 * prodProb p' g0 ≤ prodProb p' (fun ω => f0 ω * g0 ω) :=
      ih hp' hf0 hg0
    rw [prodProb_succ p f, prodProb_succ p g, prodProb_succ p (fun ω => f ω * g ω)]
    have hp0 := (hp 0).1
    have hp1 : 0 ≤ 1 - p 0 := by linarith [(hp 0).2]
    have hcross : 0 ≤ p 0 * (1 - p 0) *
        (prodProb p' f1 - prodProb p' f0) * (prodProb p' g1 - prodProb p' g0) :=
      mul_nonneg (mul_nonneg (mul_nonneg hp0 hp1) (by linarith)) (by linarith)
    nlinarith

/-- **Harris / FKG Inequality (Decreasing).** -/
theorem harris_fkg_decreasing {N : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    {f g : (Fin N → Bool) → ℝ} (hf : IsDecreasing f) (hg : IsDecreasing g) :
    prodProb p f * prodProb p g ≤ prodProb p (fun ω => f ω * g ω) := by
  have hfi : IsIncreasing (fun ω => -f ω) := fun ω₁ ω₂ h => neg_le_neg (hf ω₁ ω₂ h)
  have hgi : IsIncreasing (fun ω => -g ω) := fun ω₁ ω₂ h => neg_le_neg (hg ω₁ ω₂ h)
  have h := harris_fkg_increasing hp hfi hgi
  have h1 : prodProb p (fun ω => -f ω) = -prodProb p f := by
    simpa [neg_mul] using prodProb_const_mul p (-1) f
  have h2 : prodProb p (fun ω => -g ω) = -prodProb p g := by
    simpa [neg_mul] using prodProb_const_mul p (-1) g
  have h3 : (fun ω => -f ω * -g ω) = (fun ω => f ω * g ω) := by funext ω; ring
  rw [h1, h2, h3] at h
  linarith

/-! ### 3. Cylinder Events & Boppana–Spencer Janson's Inequality -/

/-- Indicator of cylinder event `E_S(ω) := ∀ k ∈ S, ω k = true`. -/
def cylInd {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) : ℝ :=
  if ∀ k ∈ S, ω k = true then 1 else 0

/-- Complement indicator `¬ E_S`. -/
def avoidInd {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) : ℝ :=
  1 - cylInd S ω

/-- Indicator that none of `A j` for `j ∈ J` holds. -/
def avoidFamily {N M : ℕ} (A : Fin M → Finset (Fin N)) (J : Finset (Fin M))
    (ω : Fin N → Bool) : ℝ :=
  ∏ j ∈ J, avoidInd (A j) ω

lemma cylInd_eq_one_or_zero {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) :
    cylInd S ω = 0 ∨ cylInd S ω = 1 := by
  unfold cylInd; split_ifs <;> simp

lemma avoidInd_eq_one_or_zero {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) :
    avoidInd S ω = 0 ∨ avoidInd S ω = 1 := by
  unfold avoidInd
  rcases cylInd_eq_one_or_zero S ω with h | h <;> simp [h]

lemma avoidInd_nonneg {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) :
    0 ≤ avoidInd S ω := by
  rcases avoidInd_eq_one_or_zero S ω with h | h <;> linarith

lemma avoidInd_le_one {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) :
    avoidInd S ω ≤ 1 := by
  rcases avoidInd_eq_one_or_zero S ω with h | h <;> linarith

lemma avoidFamily_nonneg {N M : ℕ} (A : Fin M → Finset (Fin N)) (J : Finset (Fin M))
    (ω : Fin N → Bool) : 0 ≤ avoidFamily A J ω :=
  Finset.prod_nonneg fun j _ => avoidInd_nonneg (A j) ω

lemma avoidFamily_le_one {N M : ℕ} (A : Fin M → Finset (Fin N)) (J : Finset (Fin M))
    (ω : Fin N → Bool) : avoidFamily A J ω ≤ 1 :=
  Finset.prod_le_one (fun j _ => avoidInd_nonneg (A j) ω) (fun j _ => avoidInd_le_one (A j) ω)

lemma avoidFamily_isDecreasing {N M : ℕ} (A : Fin M → Finset (Fin N)) (J : Finset (Fin M)) :
    IsDecreasing (avoidFamily A J) := by
  intro ω₁ ω₂ hle
  apply Finset.prod_le_prod (fun j _ => avoidInd_nonneg (A j) ω₂)
  intro j _
  unfold avoidInd cylInd
  by_cases h1 : ∀ k ∈ A j, ω₁ k = true
  · have h2 : ∀ k ∈ A j, ω₂ k = true := fun k hk => hle k (h1 k hk)
    rw [if_pos h1, if_pos h2]
  · rw [if_neg h1]
    split_ifs <;> linarith

/-- Exact probability of a cylinder event `E_S` is `∏ k ∈ S, p k`. -/
lemma prodProb_cylInd {N : ℕ} (p : Fin N → ℝ) (S : Finset (Fin N)) :
    prodProb p (cylInd S) = ∏ k ∈ S, p k := by
  induction N with
  | zero =>
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun k => k.elim0
    subst hS
    simp only [Finset.prod_empty]
    have h1 : cylInd (∅ : Finset (Fin 0)) = fun _ => 1 := by funext ω; simp [cylInd]
    rw [h1, prodProb_one]
  | succ N ih =>
    let S' : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.succ ∈ S)
    rw [prodProb_succ]
    by_cases h0 : (0 : Fin (N + 1)) ∈ S
    · have hf : (fun ω : Fin N → Bool => cylInd S (Fin.cons false ω)) = fun _ => 0 := by
        funext ω; unfold cylInd
        have : ¬ ∀ k ∈ S, (Fin.cons false ω : Fin (N + 1) → Bool) k = true := fun h => by
          have := h 0 h0; simp at this
        simp [this]
      have ht : (fun ω : Fin N → Bool => cylInd S (Fin.cons true ω)) = cylInd S' := by
        funext ω; unfold cylInd
        congr 1; apply propext
        constructor
        · intro h i hi; exact h i.succ (Finset.mem_filter.mp hi).2
        · intro h k hk
          refine Fin.cases (by simp) (fun i => ?_) k hk
          intro his; exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)
      rw [ht, hf, ih (p ∘ Fin.succ) S', prodProb_const]
      simp only [mul_zero, add_zero]
      have hprod : ∏ k ∈ S, p k = p 0 * ∏ i ∈ S', p i.succ := by
        rw [← Finset.mul_prod_erase S p h0]
        congr 1
        refine Finset.prod_bij (fun k hk => k.pred (by
          intro hk0; exact (Finset.mem_erase.mp hk).1 hk0)) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [S', mem_filter, mem_univ, true_and, Fin.succ_pred]
          exact (Finset.mem_erase.mp hk).2
        · intro k₁ hk₁ k₂ hk₂ heq
          have h1 := Fin.succ_pred k₁ (fun h => (Finset.mem_erase.mp hk₁).1 h)
          have h2 := Fin.succ_pred k₂ (fun h => (Finset.mem_erase.mp hk₂).1 h)
          rw [← h1, ← h2, heq]
        · intro i hi
          exact ⟨i.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i, (Finset.mem_filter.mp hi).2⟩,
            Fin.pred_succ i⟩
        · intro k hk; simp [Fin.succ_pred]
      rw [hprod]; rfl
    · have ht : (fun ω : Fin N → Bool => cylInd S (Fin.cons true ω)) = cylInd S' := by
        funext ω; unfold cylInd
        congr 1; apply propext
        constructor
        · intro h i hi; exact h i.succ (Finset.mem_filter.mp hi).2
        · intro h k hk
          refine Fin.cases (fun hh => absurd hh h0) (fun i => ?_) k hk
          intro his; exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)
      have hf : (fun ω : Fin N → Bool => cylInd S (Fin.cons false ω)) = cylInd S' := by
        funext ω; unfold cylInd
        congr 1; apply propext
        constructor
        · intro h i hi; exact h i.succ (Finset.mem_filter.mp hi).2
        · intro h k hk
          refine Fin.cases (fun hh => absurd hh h0) (fun i => ?_) k hk
          intro his; exact h i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, his⟩)
      rw [ht, hf, ih (p ∘ Fin.succ) S']
      have hprod : ∏ k ∈ S, p k = ∏ i ∈ S', p i.succ := by
        refine Finset.prod_bij (fun k hk => k.pred (fun hk0 => h0 (hk0 ▸ hk))) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [S', mem_filter, mem_univ, true_and, Fin.succ_pred]; exact hk
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [← Fin.succ_pred k₁ (fun h => h0 (h ▸ hk₁)),
              ← Fin.succ_pred k₂ (fun h => h0 (h ▸ hk₂)), heq]
        · intro i hi
          exact ⟨i.succ, (Finset.mem_filter.mp hi).2, Fin.pred_succ i⟩
        · intro k hk; simp [Fin.succ_pred]
      rw [hprod]
      change p 0 * ∏ i ∈ S', p i.succ + (1 - p 0) * ∏ i ∈ S', p i.succ = ∏ i ∈ S', p i.succ
      ring

lemma cylInd_mul {N : ℕ} (S₁ S₂ : Finset (Fin N)) (ω : Fin N → Bool) :
    cylInd S₁ ω * cylInd S₂ ω = cylInd (S₁ ∪ S₂) ω := by
  unfold cylInd
  have hiff : (∀ k ∈ S₁ ∪ S₂, ω k = true) ↔ (∀ k ∈ S₁, ω k = true) ∧ (∀ k ∈ S₂, ω k = true) := by
    simp only [Finset.mem_union]
    exact ⟨fun h => ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩,
           fun ⟨h1, h2⟩ k hk => hk.elim (h1 k) (h2 k)⟩
  simp only [hiff]
  by_cases h1 : ∀ k ∈ S₁, ω k = true <;> by_cases h2 : ∀ k ∈ S₂, ω k = true
  · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]; ring
  · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2)]; ring
  · rw [if_neg h1, if_pos h2, if_neg (fun h => h1 h.1)]; ring
  · rw [if_neg h1, if_neg h2, if_neg (fun h => h1 h.1)]; ring

/-- Set coordinates in `S` to `true`. -/
def setTrue {N : ℕ} (S : Finset (Fin N)) (ω : Fin N → Bool) : Fin N → Bool :=
  fun k => if k ∈ S then true else ω k

/-- Conditioning on `E_S`: `E[1_{E_S} * f] = Pr[E_S] * E[f ∘ setTrue S]`. -/
lemma prodProb_cylInd_mul {N : ℕ} (p : Fin N → ℝ) (S : Finset (Fin N))
    (f : (Fin N → Bool) → ℝ) :
    prodProb p (fun ω => cylInd S ω * f ω) =
      (∏ k ∈ S, p k) * prodProb p (fun ω => f (setTrue S ω)) := by
  -- Prove by modifying `p` to `1` on `S`, or directly via factoring `ω = (ω|_S, ω|_{Sᶜ})`.
  have h1 : ∀ g : (Fin N → Bool) → ℝ,
      prodProb p (fun ω => cylInd S ω * g ω) =
      (∏ k ∈ S, p k) * prodProb (fun k => if k ∈ S then 1 else p k) g := by
    intro g
    unfold prodProb
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ∀ k ∈ S, ω k = true
    · dsimp only
      rw [cylInd, if_pos hω, one_mul]
      unfold bernWt
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S),
          ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
      have hS_eq : Finset.univ.filter (· ∈ S) = S := by ext k; simp
      rw [hS_eq]
      have hL : ∏ k ∈ S, (if ω k then p k else 1 - p k) = ∏ k ∈ S, p k :=
        Finset.prod_congr rfl fun k hk => by simp [hω k hk]
      have hR1 : ∏ k ∈ S, (if ω k then (if k ∈ S then 1 else p k) else 1 - (if k ∈ S then 1 else p k)) = 1 :=
        Finset.prod_eq_one fun k hk => by simp [hω k hk, hk]
      have hR2 : ∏ k ∈ Finset.univ.filter (· ∉ S),
            (if ω k then (if k ∈ S then 1 else p k) else 1 - (if k ∈ S then 1 else p k)) =
          ∏ k ∈ Finset.univ.filter (· ∉ S), (if ω k then p k else 1 - p k) :=
        Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [hL, hR1, hR2, one_mul]
      ring
    · push Not at hω
      rcases hω with ⟨k₀, hk₀, hne⟩
      have hfk : ω k₀ = false := by cases h : ω k₀ <;> simp_all
      simp only [cylInd]
      have hnot : ¬ ∀ k ∈ S, ω k = true := fun h => by
        have := h k₀ hk₀; rw [hfk] at this; exact Bool.false_ne_true this
      simp only [hnot, ↓reduceIte, zero_mul, mul_zero]
      have hz : bernWt (fun k => if k ∈ S then 1 else p k) ω = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [hk₀, hfk])
      rw [hz, zero_mul, mul_zero]
  rw [h1 f]
  congr 1
  -- Show `prodProb p1 f = prodProb p1 (f ∘ setTrue S)` (since `bernWt p1 ω = 0` unless `ω = setTrue S ω`)
  -- and `prodProb p1 (f ∘ setTrue S) = prodProb p (f ∘ setTrue S)`.
  let p1 : Fin N → ℝ := fun k => if k ∈ S then 1 else p k
  have hstep : prodProb p1 f = prodProb p1 (fun ω => f (setTrue S ω)) := by
    unfold prodProb
    refine Finset.sum_congr rfl fun ω _ => ?_
    by_cases hω : ∀ k ∈ S, ω k = true
    · have : setTrue S ω = ω := funext fun k => by
        unfold setTrue; split_ifs with hk
        · exact (hω k hk).symm
        · rfl
      dsimp only
      rw [this]
    · push Not at hω
      rcases hω with ⟨k₀, hk₀, hne⟩
      have hfk : ω k₀ = false := by cases h : ω k₀ <;> simp_all
      have hz : bernWt p1 ω = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k₀) (by simp [p1, hk₀, hfk])
      rw [hz, zero_mul, zero_mul]
  rw [hstep]
  -- Now replace `p1` with `p` in `prodProb p1 (f ∘ setTrue S)` by summing over `S` coordinates
  have hgen : ∀ (T : Finset (Fin N)) (g : (Fin N → Bool) → ℝ),
      prodProb (fun k => if k ∈ T then 1 else p k) (fun ω => g (setTrue T ω)) =
      prodProb p (fun ω => g (setTrue T ω)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro g
      have : (fun k => if k ∈ (∅ : Finset (Fin N)) then 1 else p k) = p := by funext k; simp
      rw [this]
    | @insert a T ha ihT =>
      intro g
      have hf_eq : ∀ (r : Fin N → ℝ),
          prodProb r (fun ω => g (setTrue (insert a T) ω)) =
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ω a = true),
            (∏ k ∈ Finset.univ.erase a, if ω k then r k else 1 - r k) *
              g (setTrue (insert a T) ω) := by
        intro r
        unfold prodProb
        have hpart : (Finset.univ : Finset (Fin N → Bool)) =
            Finset.univ.filter (fun ω => ω a = true) ∪
            Finset.univ.filter (fun ω => ω a = false) := by
          ext ω; simp only [mem_univ, mem_union, mem_filter, true_and, true_iff]
          cases ω a <;> simp
        have hdj : Disjoint (Finset.univ.filter (fun ω : Fin N → Bool => ω a = true))
            (Finset.univ.filter (fun ω : Fin N → Bool => ω a = false)) := by
          rw [Finset.disjoint_left]; intro ω h1 h2
          have he := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
          exact Bool.false_ne_true he.symm
        rw [hpart, Finset.sum_union hdj]
        have hbij : ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ω a = false),
              bernWt r ω * g (setTrue (insert a T) ω) =
            ∑ ω ∈ Finset.univ.filter (fun ω : Fin N → Bool => ω a = true),
              (1 - r a) * (∏ k ∈ Finset.univ.erase a, if ω k then r k else 1 - r k) *
                g (setTrue (insert a T) ω) := by
          refine Finset.sum_bij (fun ω _ => Function.update ω a true)
            (fun _ _ => by simp [mem_filter])
            (fun ω₁ h₁ ω₂ h₂ heq => funext fun k => by
              by_cases hk : k = a
              · subst hk; exact (mem_filter.mp h₁).2.trans (mem_filter.mp h₂).2.symm
              · simpa [hk] using congrFun heq k)
            (fun ω hω => ⟨Function.update ω a false, by simp [mem_filter], funext fun k => by
              by_cases hk : k = a
              · subst hk; simp [(mem_filter.mp hω).2]
              · simp [hk]⟩)
            (fun ω hω => by
              have hfa : ω a = false := (mem_filter.mp hω).2
              have hst : setTrue (insert a T) (Function.update ω a true) =
                  setTrue (insert a T) ω := by
                funext k; unfold setTrue; by_cases hk : k = a <;> simp [hk]
              rw [hst]; unfold bernWt
              rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
              simp only [hfa, Bool.false_eq_true, ↓reduceIte]
              have hpeq : (∏ k ∈ Finset.univ.erase a, if ω k = true then r k else 1 - r k) =
                  ∏ k ∈ Finset.univ.erase a,
                    if Function.update ω a true k = true then r k else 1 - r k :=
                Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
              rw [hpeq])
        rw [hbij, ← Finset.sum_add_distrib]
        refine Finset.sum_congr (by ext ω; simp [mem_filter]) fun ω hω => ?_
        have hta : ω a = true := (mem_filter.mp hω).2
        unfold bernWt
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
        simp only [hta, ↓reduceIte]
        ring
      have hstep : prodProb (fun k => if k ∈ insert a T then 1 else p k)
            (fun ω => g (setTrue (insert a T) ω)) =
          prodProb (fun k => if k ∈ T then 1 else p k)
            (fun ω => g (setTrue (insert a T) ω)) := by
        rw [hf_eq, hf_eq]
        refine Finset.sum_congr rfl fun ω _ => ?_
        congr 1
        refine Finset.prod_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      rw [hstep]
      have hnest : (fun ω => g (setTrue (insert a T) ω)) =
          (fun ω => (fun ω' => g (Function.update ω' a true)) (setTrue T ω)) := by
        funext ω; congr 1; funext k; unfold setTrue Function.update
        by_cases hk : k = a <;> simp [hk]
      rw [hnest]
      exact ihT (fun ω' => g (Function.update ω' a true))
  exact hgen S f

/-- Independence of cylinder events on disjoint coordinate sets under `prodProb`. -/
lemma prodProb_cylInd_mul_disjoint {N : ℕ} (p : Fin N → ℝ) (S : Finset (Fin N))
    (g : (Fin N → Bool) → ℝ)
    (hg : ∀ ω, g (setTrue S ω) = g ω) :
    prodProb p (fun ω => cylInd S ω * g ω) = (∏ k ∈ S, p k) * prodProb p g := by
  rw [prodProb_cylInd_mul]
  congr 1
  congr 1
  funext ω
  exact hg ω

/-- **Boppana–Spencer Janson's Inequality (`janson_ineq_I`):**
For any finite family of cylinder events `A : Fin M → Finset (Fin N)`:
  `prodProb p (avoidFamily A univ) ≤ Real.exp (-μ + Δ)`
where `μ = ∑ i, ∏ k ∈ A i, p k` and
`Δ = ∑ i, ∑ j ∈ univ.filter (fun j => j < i ∧ ¬ Disjoint (A j) (A i)), ∏ k ∈ A i ∪ A j, p k`. -/
theorem janson_ineq_I {N M : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A : Fin M → Finset (Fin N)) :
    prodProb p (avoidFamily A Finset.univ) ≤
      Real.exp (-(∑ i : Fin M, ∏ k ∈ A i, p k) +
        ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
          ∏ k ∈ A i ∪ A j, p k) := by
  -- Prove stronger inductive bound on prefixes `pref k = {j | j.val < k}`!
  have hind : ∀ k : ℕ, k ≤ M →
      prodProb p (avoidFamily A (Finset.univ.filter (fun j : Fin M => j.val < k))) ≤
        Real.exp (-(∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k), ∏ x ∈ A i, p x) +
          ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.val < k),
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
              ∏ x ∈ A i ∪ A j, p x) := by
    intro k hk
    induction k with
    | zero =>
      have hempty : Finset.univ.filter (fun j : Fin M => j.val < 0) = ∅ := by ext j; simp
      rw [hempty]
      have h1 : avoidFamily A ∅ = fun _ => 1 := by funext ω; simp [avoidFamily]
      rw [h1, prodProb_one]
      simp
    | succ k ih =>
      have hk_lt : k < M := hk
      let i₀ : Fin M := ⟨k, hk_lt⟩
      let prev := Finset.univ.filter (fun j : Fin M => j.val < k)
      let cur := Finset.univ.filter (fun j : Fin M => j.val < k + 1)
      have hi₀_not : i₀ ∉ prev := by simp [prev, i₀]
      have hcur_eq : cur = insert i₀ prev := by
        ext j; simp only [cur, prev, mem_filter, mem_univ, true_and, mem_insert, i₀]
        constructor
        · intro h
          by_cases he : j.val = k
          · left; exact Fin.ext he
          · right; omega
        · rintro (rfl | h)
          · change k < k + 1; omega
          · omega
      let Di := Finset.univ.filter (fun j : Fin M => j < i₀ ∧ ¬ Disjoint (A j) (A i₀))
      let Ii := Finset.univ.filter (fun j : Fin M => j < i₀ ∧ Disjoint (A j) (A i₀))
      have hprev_eq : prev = Di ∪ Ii := by
        ext j; simp only [prev, Di, Ii, mem_filter, mem_univ, true_and, mem_union, i₀, Fin.lt_def]
        tauto
      have hDI_disj : Disjoint Di Ii := by
        rw [Finset.disjoint_left]; intro j h1 h2
        exact absurd (mem_filter.mp h2).2.2 (mem_filter.mp h1).2.2
      have hsplit_prev : ∀ ω, avoidFamily A prev ω = avoidFamily A Di ω * avoidFamily A Ii ω :=
        fun ω => by unfold avoidFamily; rw [hprev_eq, Finset.prod_union hDI_disj]
      have hstep_cur : ∀ ω, avoidFamily A cur ω =
          avoidFamily A prev ω - cylInd (A i₀) ω * avoidFamily A prev ω := fun ω => by
        unfold avoidFamily
        rw [hcur_eq, Finset.prod_insert hi₀_not]
        unfold avoidInd
        ring
      have hprob_cur : prodProb p (avoidFamily A cur) =
          prodProb p (avoidFamily A prev) -
          prodProb p (fun ω => cylInd (A i₀) ω * avoidFamily A prev ω) := by
        rw [show avoidFamily A cur = fun ω =>
            avoidFamily A prev ω - cylInd (A i₀) ω * avoidFamily A prev ω from funext hstep_cur]
        exact prodProb_sub p _ _
      let p_i := ∏ x ∈ A i₀, p x
      let Δ_i := ∑ j ∈ Di, ∏ x ∈ A i₀ ∪ A j, p x
      -- Key step: `prodProb p (cylInd (A i₀) * avoidFamily A prev) ≥ (p_i - Δ_i) * prodProb p (avoidFamily A prev)`.
      have hkey : (p_i - Δ_i) * prodProb p (avoidFamily A prev) ≤
          prodProb p (fun ω => cylInd (A i₀) ω * avoidFamily A prev ω) := by
        have hI_indep : ∀ ω, avoidFamily A Ii (setTrue (A i₀) ω) = avoidFamily A Ii ω := by
          intro ω
          refine Finset.prod_congr rfl fun j hj => ?_
          have hdj : Disjoint (A j) (A i₀) := (mem_filter.mp hj).2.2
          unfold avoidInd cylInd
          have heq : (∀ x ∈ A j, setTrue (A i₀) ω x = true) ↔ (∀ x ∈ A j, ω x = true) := by
            refine forall₂_congr fun x hx => ?_
            unfold setTrue
            have hnot : x ∉ A i₀ := Finset.disjoint_left.mp hdj hx
            simp [hnot]
          simp [heq]
        have hD_dec : IsDecreasing (fun ω => avoidFamily A Di (setTrue (A i₀) ω)) := by
          intro ω₁ ω₂ hle
          refine avoidFamily_isDecreasing A Di (setTrue (A i₀) ω₁) (setTrue (A i₀) ω₂) ?_
          intro x hx
          unfold setTrue at hx ⊢
          split_ifs at hx ⊢ with hm
          · rfl
          · exact hle x hx
        have hI_dec : IsDecreasing (fun ω => avoidFamily A Ii (setTrue (A i₀) ω)) := by
          intro ω₁ ω₂ hle
          dsimp only
          rw [hI_indep ω₁, hI_indep ω₂]
          exact avoidFamily_isDecreasing A Ii ω₁ ω₂ hle
        have hfkg : prodProb p (fun ω => avoidFamily A Di (setTrue (A i₀) ω)) *
              prodProb p (avoidFamily A Ii) ≤
            prodProb p (fun ω => avoidFamily A prev (setTrue (A i₀) ω)) := by
          have h := harris_fkg_decreasing hp hD_dec hI_dec
          have h1 : prodProb p (fun ω => avoidFamily A Ii (setTrue (A i₀) ω)) =
              prodProb p (avoidFamily A Ii) := by congr 1; funext ω; exact hI_indep ω
          have h2 : (fun ω => avoidFamily A Di (setTrue (A i₀) ω) *
              avoidFamily A Ii (setTrue (A i₀) ω)) =
              (fun ω => avoidFamily A prev (setTrue (A i₀) ω)) := by
            funext ω; exact (hsplit_prev (setTrue (A i₀) ω)).symm
          rw [h1, h2] at h
          exact h
        have hunion : 1 - ∑ j ∈ Di, (∏ x ∈ A j \ A i₀, p x) ≤
            prodProb p (fun ω => avoidFamily A Di (setTrue (A i₀) ω)) := by
          have hpt : ∀ ω, 1 - ∑ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω) ≤
              avoidFamily A Di (setTrue (A i₀) ω) := fun ω => by
            by_cases hex : ∃ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω) = 1
            · rcases hex with ⟨j₀, hj₀, h1⟩
              have hge1 : 1 ≤ ∑ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω) :=
                (Finset.single_le_sum (fun j _ => by
                  rcases cylInd_eq_one_or_zero (A j) (setTrue (A i₀) ω) with h | h <;> linarith) hj₀).trans_eq' h1
              linarith [avoidFamily_nonneg A Di (setTrue (A i₀) ω)]
            · push Not at hex
              have hall0 : ∀ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω) = 0 := fun j hj =>
                (cylInd_eq_one_or_zero (A j) (setTrue (A i₀) ω)).resolve_right (hex j hj)
              have hsum0 : ∑ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω) = 0 :=
                Finset.sum_eq_zero hall0
              have hprod1 : avoidFamily A Di (setTrue (A i₀) ω) = 1 :=
                Finset.prod_eq_one fun j hj => by unfold avoidInd; rw [hall0 j hj]; ring
              linarith
          have hE := prodProb_mono hp hpt
          rw [prodProb_sub, prodProb_one] at hE
          have hEsum : prodProb p (fun ω => ∑ j ∈ Di, cylInd (A j) (setTrue (A i₀) ω)) =
              ∑ j ∈ Di, (∏ x ∈ A j \ A i₀, p x) := by
            unfold prodProb
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcyl : (fun ω => cylInd (A j) (setTrue (A i₀) ω)) = cylInd (A j \ A i₀) := by
              funext ω; unfold cylInd
              congr 1; apply propext
              constructor
              · intro h x hx
                have := h x (Finset.mem_sdiff.mp hx).1
                unfold setTrue at this
                simpa [(Finset.mem_sdiff.mp hx).2] using this
              · intro h x hx
                unfold setTrue
                split_ifs with hm
                · rfl
                · exact h x (Finset.mem_sdiff.mpr ⟨hx, hm⟩)
            change prodProb p (fun ω => cylInd (A j) (setTrue (A i₀) ω)) = _
            rw [hcyl, prodProb_cylInd]
          rwa [hEsum] at hE
        have hpi_nonneg : 0 ≤ p_i := Finset.prod_nonneg fun x _ => (hp x).1
        have hI_nonneg : 0 ≤ prodProb p (avoidFamily A Ii) :=
          prodProb_nonneg hp (avoidFamily_nonneg A Ii)
        have hprev_le_I : prodProb p (avoidFamily A prev) ≤ prodProb p (avoidFamily A Ii) := by
          refine prodProb_mono hp fun ω => ?_
          rw [hsplit_prev ω]
          calc avoidFamily A Di ω * avoidFamily A Ii ω
              ≤ 1 * avoidFamily A Ii ω :=
                mul_le_mul_of_nonneg_right (avoidFamily_le_one A Di ω) (avoidFamily_nonneg A Ii ω)
            _ = avoidFamily A Ii ω := one_mul _
        have hΔ_eq : p_i * ∑ j ∈ Di, (∏ x ∈ A j \ A i₀, p x) = Δ_i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          have hun : A i₀ ∪ A j = A i₀ ∪ (A j \ A i₀) := by
            ext x; simp only [mem_union, mem_sdiff]; tauto
          rw [hun, Finset.prod_union Finset.disjoint_sdiff]
        have hmain := mul_le_mul_of_nonneg_left
          (le_trans (mul_le_mul_of_nonneg_right hunion hI_nonneg) hfkg) hpi_nonneg
        rw [← prodProb_cylInd_mul p (A i₀) (avoidFamily A prev)] at hmain
        by_cases hsign : 0 ≤ p_i - Δ_i
        · calc (p_i - Δ_i) * prodProb p (avoidFamily A prev)
              ≤ (p_i - Δ_i) * prodProb p (avoidFamily A Ii) :=
                mul_le_mul_of_nonneg_left hprev_le_I hsign
            _ = p_i * ((1 - ∑ j ∈ Di, ∏ x ∈ A j \ A i₀, p x) * prodProb p (avoidFamily A Ii)) := by
                rw [← hΔ_eq]; ring
            _ ≤ prodProb p (fun ω => cylInd (A i₀) ω * avoidFamily A prev ω) := hmain
        · have hneg : p_i - Δ_i ≤ 0 := by linarith
          have hlhs_le : (p_i - Δ_i) * prodProb p (avoidFamily A prev) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hneg (prodProb_nonneg hp (avoidFamily_nonneg A prev))
          have hrhs_ge : 0 ≤ prodProb p (fun ω => cylInd (A i₀) ω * avoidFamily A prev ω) :=
            prodProb_nonneg hp fun ω => mul_nonneg
              (by rcases cylInd_eq_one_or_zero (A i₀) ω with h | h <;> linarith)
              (avoidFamily_nonneg A prev ω)
          exact hlhs_le.trans hrhs_ge
      have hfactor : prodProb p (avoidFamily A cur) ≤
          Real.exp (-p_i + Δ_i) * prodProb p (avoidFamily A prev) := by
        have h1 : prodProb p (avoidFamily A cur) ≤
            (1 - (p_i - Δ_i)) * prodProb p (avoidFamily A prev) := by linarith
        have hexp : 1 - (p_i - Δ_i) ≤ Real.exp (-p_i + Δ_i) := by
          linarith [Real.add_one_le_exp (-p_i + Δ_i)]
        exact h1.trans (mul_le_mul_of_nonneg_right hexp (prodProb_nonneg hp (avoidFamily_nonneg A prev)))
      have hih_k := ih (by omega)
      calc prodProb p (avoidFamily A cur)
          ≤ Real.exp (-p_i + Δ_i) * prodProb p (avoidFamily A prev) := hfactor
        _ ≤ Real.exp (-p_i + Δ_i) *
            Real.exp (-(∑ i ∈ prev, ∏ x ∈ A i, p x) +
              ∑ i ∈ prev, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
                ∏ x ∈ A i ∪ A j, p x) :=
            mul_le_mul_of_nonneg_left hih_k (Real.exp_pos _).le
        _ = Real.exp (-(∑ i ∈ cur, ∏ x ∈ A i, p x) +
              ∑ i ∈ cur, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
                ∏ x ∈ A i ∪ A j, p x) := by
            rw [← Real.exp_add, hcur_eq, Finset.sum_insert hi₀_not, Finset.sum_insert hi₀_not]
            congr 1; dsimp [p_i, Δ_i, Di]; ring
  have hM := hind M le_rfl
  have huniv : Finset.univ.filter (fun j : Fin M => j.val < M) = Finset.univ := by
    ext j; simp
  simpa [huniv] using hM

/-- Indicator that no cylinder event `A i` with strictly positive weight `q i > 0` holds. -/
noncomputable def allAvoidSupp {N M : ℕ} (A : Fin M → Finset (Fin N)) (q : Fin M → ℝ)
    (ω : Fin N → Bool) : ℝ :=
  if ∀ i : Fin M, 0 < q i → ¬ ∀ k ∈ A i, ω k = true then 1 else 0

/-- **Weighted Janson Inequality (`janson_ineq_weighted`):**
For any finite family `A : Fin M → Finset (Fin N)` and weights `q : Fin M → ℝ` with
`0 ≤ q i ≤ 1`,
  `prodProb p (allAvoidSupp A q) ≤ Real.exp (-(μ_q^2) / (2 * (μ_q + 2 * Δ_q)))`,
where `μ_q = ∑ i, q i * ∏ k ∈ A i, p k` and
`Δ_q = ∑ i, ∑ j < i, ¬ Disjoint (A j) (A i), q i * q j * ∏ k ∈ A i ∪ A j, p k`. -/
theorem janson_ineq_weighted {N M : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A : Fin M → Finset (Fin N)) {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    let μ_q := ∑ i : Fin M, q i * ∏ k ∈ A i, p k
    let Δ_q := ∑ i : Fin M,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
        q i * q j * ∏ k ∈ A i ∪ A j, p k
    prodProb p (allAvoidSupp A q) ≤ Real.exp (-(μ_q ^ 2) / (2 * (μ_q + 2 * Δ_q))) := by
  intro μ_q Δ_q
  have hμ_nn : 0 ≤ μ_q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hq i).1 (Finset.prod_nonneg fun k _ => (hp k).1)
  have hΔ_nn : 0 ≤ Δ_q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hq i).1 (hq j).1) (Finset.prod_nonneg fun k _ => (hp k).1)
  -- For any `s ∈ [0, 1]`, augment with `M` auxiliary Bernoulli coins of prob `s * q i`!
  have hs_bound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      prodProb p (allAvoidSupp A q) ≤ Real.exp (-s * μ_q + s ^ 2 * Δ_q) := by
    intro s hs0 hs1
    let p' : Fin (N + M) → ℝ := Fin.addCases p (fun i => s * q i)
    have hp' : ∀ x : Fin (N + M), 0 ≤ p' x ∧ p' x ≤ 1 := by
      intro x
      refine Fin.addCases (fun k => by simpa [p'] using hp k) (fun i => ?_) x
      simp only [p', Fin.addCases_right]
      exact ⟨mul_nonneg hs0 (hq i).1, mul_le_one₀ hs1 (hq i).1 (hq i).2⟩
    let A' : Fin M → Finset (Fin (N + M)) := fun i =>
      insert (Fin.natAdd N i) ((A i).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩)
    have hmem_aux : ∀ i : Fin M, Fin.natAdd N i ∉
        (A i).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩ := by
      intro i hm
      rcases Finset.mem_map.mp hm with ⟨k, _, heq⟩
      have := congrArg Fin.val heq
      simp at this; omega
    have hdisj_iff : ∀ i j : Fin M, ¬ Disjoint (A' j) (A' i) ↔
        (j = i ∨ ¬ Disjoint (A j) (A i)) := by
      intro i j
      constructor
      · intro hnd
        rw [Finset.not_disjoint_iff] at hnd
        rcases hnd with ⟨x, hxj, hxi⟩
        simp only [A', mem_insert, mem_map, Function.Embedding.coeFn_mk] at hxj hxi
        rcases hxj with rfl | ⟨kj, hkj, rfl⟩
        · rcases hxi with he | ⟨ki, _, he⟩
          · left; exact Fin.ext (by have := congrArg Fin.val he; simp at this; omega)
          · exfalso; have := congrArg Fin.val he; simp at this; omega
        · rcases hxi with he | ⟨ki, hki, he⟩
          · exfalso; have := congrArg Fin.val he; simp at this; omega
          · right
            have hke : ki = kj := Fin.ext (by have := congrArg Fin.val he; simp at this; omega)
            rw [Finset.not_disjoint_iff]
            exact ⟨kj, hkj, hke ▸ hki⟩
      · rintro (rfl | hnd)
        · rw [Finset.not_disjoint_iff]
          exact ⟨Fin.natAdd N j, mem_insert_self _ _, mem_insert_self _ _⟩
        · rw [Finset.not_disjoint_iff] at hnd ⊢
          rcases hnd with ⟨k, hkj, hki⟩
          exact ⟨Fin.castAdd M k,
            mem_insert_of_mem (mem_map.mpr ⟨k, hkj, rfl⟩),
            mem_insert_of_mem (mem_map.mpr ⟨k, hki, rfl⟩)⟩
    have hμ_eq : ∑ i : Fin M, ∏ x ∈ A' i, p' x = s * μ_q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show A' i = insert (Fin.natAdd N i) _ from rfl,
          Finset.prod_insert (hmem_aux i), Finset.prod_map]
      simp only [p', Fin.addCases_right, Function.Embedding.coeFn_mk, Fin.addCases_left]
      ring
    have hΔ_eq : ∑ i : Fin M,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A' j) (A' i)),
          ∏ x ∈ A' i ∪ A' j, p' x = s ^ 2 * Δ_q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hfilt : Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A' j) (A' i)) =
          Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)) := by
        ext j; simp only [mem_filter, mem_univ, true_and, hdisj_iff]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.resolve_left (ne_of_lt h1)⟩,
               fun ⟨h1, h2⟩ => ⟨h1, Or.inr h2⟩⟩
      rw [hfilt, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j ≠ i := ne_of_lt (mem_filter.mp hj).2.1
      have hna_ne : Fin.natAdd N i ≠ Fin.natAdd N j := fun h => hne (Fin.ext (by
        have := congrArg Fin.val h; simp at this; omega)).symm
      have hun_eq : A' i ∪ A' j = insert (Fin.natAdd N i) (insert (Fin.natAdd N j)
          ((A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩)) := by
        ext x; simp only [A', mem_union, mem_insert, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ((rfl | ⟨a, ha, rfl⟩) | (rfl | ⟨a, ha, rfl⟩))
          · left; rfl
          · right; right; exact ⟨a, Or.inl ha, rfl⟩
          · right; left; rfl
          · right; right; exact ⟨a, Or.inr ha, rfl⟩
        · rintro (rfl | rfl | ⟨a, ha | ha, rfl⟩)
          · left; left; rfl
          · right; left; rfl
          · left; right; exact ⟨a, ha, rfl⟩
          · right; right; exact ⟨a, ha, rfl⟩
      have hnot_i : Fin.natAdd N i ∉ insert (Fin.natAdd N j)
          ((A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩) := by
        simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk, not_or]
        refine ⟨hna_ne, ?_⟩
        rintro ⟨k, _, he⟩; have := congrArg Fin.val he; simp at this; omega
      have hnot_j : Fin.natAdd N j ∉ (A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩ := by
        rintro hm; rcases mem_map.mp hm with ⟨k, _, he⟩
        have := congrArg Fin.val he; simp at this; omega
      rw [hun_eq, Finset.prod_insert hnot_i, Finset.prod_insert hnot_j, Finset.prod_map]
      simp only [p', Fin.addCases_right, Function.Embedding.coeFn_mk, Fin.addCases_left]
      ring
    have hj := janson_ineq_I hp' A'
    rw [hμ_eq, hΔ_eq] at hj
    -- Relate `prodProb p (allAvoidSupp A q)` to `prodProb p' (avoidFamily A' univ)`.
    have hsplit_prob : prodProb p (allAvoidSupp A q) ≤ prodProb p' (avoidFamily A' Finset.univ) := by
      -- Factor `Fin (N + M) → Bool` into `(ω₁ : Fin N → Bool) × (ω₂ : Fin M → Bool)`.
      let e : (Fin N → Bool) × (Fin M → Bool) ≃ (Fin (N + M) → Bool) :=
        { toFun := fun ⟨ω₁, ω₂⟩ => Fin.addCases ω₁ ω₂
          invFun := fun ω => (fun k => ω (Fin.castAdd M k), fun i => ω (Fin.natAdd N i))
          left_inv := fun ⟨ω₁, ω₂⟩ => by
            apply Prod.ext <;> funext x <;> simp
          right_inv := fun ω => by
            funext x
            refine Fin.addCases (fun k => by simp) (fun i => by simp) x }
      have hbw : ∀ ω₁ ω₂, bernWt p' (e (ω₁, ω₂)) = bernWt p ω₁ * bernWt (fun i => s * q i) ω₂ := by
        intro ω₁ ω₂; unfold bernWt
        rw [Fin.prod_univ_add]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by simp [e, p']
        · exact Finset.prod_congr rfl fun i _ => by simp [e, p']
      have hpt_le : ∀ ω₁ ω₂,
          (∀ i : Fin M, q i = 0 → ω₂ i = false) →
          allAvoidSupp A q ω₁ ≤ avoidFamily A' Finset.univ (e (ω₁, ω₂)) := by
        intro ω₁ ω₂ hzero
        unfold allAvoidSupp
        split_ifs with hall
        · refine (Finset.prod_eq_one fun i _ => ?_).symm.le
          by_cases hqi : 0 < q i
          · unfold avoidInd cylInd
            have hnot : ¬ ∀ x ∈ A' i, e (ω₁, ω₂) x = true := by
              intro h; apply hall i hqi
              intro k hk
              have := h (Fin.castAdd M k) (mem_insert_of_mem (mem_map.mpr ⟨k, hk, rfl⟩))
              simpa [e] using this
            simp [hnot]
          · have hqi0 : q i = 0 := le_antisymm (not_lt.mp hqi) (hq i).1
            unfold avoidInd cylInd
            have hnot : ¬ ∀ x ∈ A' i, e (ω₁, ω₂) x = true := by
              intro h
              have := h (Fin.natAdd N i) (mem_insert_self _ _)
              simp [e, hzero i hqi0] at this
            simp [hnot]
        · exact avoidFamily_nonneg A' Finset.univ _
      unfold prodProb
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun ω₁ _ => ?_
      have hsum2 : ∑ ω₂ : Fin M → Bool, bernWt (fun i => s * q i) ω₂ = 1 :=
        by simpa [prodProb] using prodProb_one (fun i : Fin M => s * q i)
      calc bernWt p ω₁ * allAvoidSupp A q ω₁
          = bernWt p ω₁ * (∑ ω₂ : Fin M → Bool, bernWt (fun i => s * q i) ω₂) *
              allAvoidSupp A q ω₁ := by rw [hsum2, mul_one]
        _ = ∑ ω₂ : Fin M → Bool, bernWt p' (e (ω₁, ω₂)) * allAvoidSupp A q ω₁ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun ω₂ _ => by rw [hbw]
        _ ≤ ∑ ω₂ : Fin M → Bool, bernWt p' (e (ω₁, ω₂)) * avoidFamily A' Finset.univ (e (ω₁, ω₂)) := by
              refine Finset.sum_le_sum fun ω₂ _ => ?_
              by_cases hzero : ∀ i : Fin M, q i = 0 → ω₂ i = false
              · exact mul_le_mul_of_nonneg_left (hpt_le ω₁ ω₂ hzero) (bernWt_nonneg hp' _)
              · push Not at hzero
                rcases hzero with ⟨i₀, hi₀, hne⟩
                have htrue : ω₂ i₀ = true := by cases h : ω₂ i₀ <;> simp_all
                have hbw0 : bernWt (fun i => s * q i) ω₂ = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [htrue, hi₀])
                rw [hbw, hbw0, mul_zero, zero_mul, zero_mul]
    exact hsplit_prob.trans (by simpa [neg_mul] using hj)
  -- Optimize `s ∈ [0, 1]`!
  by_cases hμ0 : μ_q = 0
  · rw [hμ0]; norm_num
    have h := hs_bound 0 le_rfl (by norm_num)
    simpa [hμ0] using h
  have hμ_pos : 0 < μ_q := lt_of_le_of_ne hμ_nn (Ne.symm hμ0)
  by_cases hle : 2 * Δ_q ≤ μ_q
  · have h := hs_bound 1 (by norm_num) le_rfl
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hden_pos : 0 < 2 * (μ_q + 2 * Δ_q) := by linarith
    rw [show -1 * μ_q + 1 ^ 2 * Δ_q = -(μ_q - Δ_q) by ring, le_div_iff₀ hden_pos]
    nlinarith
  · push Not at hle
    have hΔ_pos : 0 < 2 * Δ_q := by linarith
    let s := μ_q / (2 * Δ_q)
    have hs0 : 0 ≤ s := div_nonneg hμ_pos.le hΔ_pos.le
    have hs1 : s ≤ 1 := (div_le_one hΔ_pos).mpr hle.le
    have h := hs_bound s hs0 hs1
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hsimp : -s * μ_q + s ^ 2 * Δ_q = -(μ_q ^ 2) / (4 * Δ_q) := by
      dsimp [s]; field_simp [hΔ_pos.ne']; ring
    rw [hsimp]
    have hden1 : 0 < 4 * Δ_q := by linarith
    have hden2 : 0 < 2 * (μ_q + 2 * Δ_q) := by linarith
    rw [div_le_div_iff₀ hden1 hden2]
    nlinarith

end Erdos811.Janson
