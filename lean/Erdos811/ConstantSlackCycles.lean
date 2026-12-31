import Erdos811.Core
import Erdos811.CkUniform
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.SlackTwoZeroDensityBarriers
import Erdos811.ConsumptionSubtractedAbel
import Erdos811.SlackEndToEnd
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Constant-Slack Rainbow Cycles (`m₀(C_k) ≤ k + 3`) & Exact Sharpness at `m = 2^d + 1`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

**ZERO spectral theory. ZERO Janson. ZERO FKG. ZERO Stirling. ZERO external citations.**

Using exact hypergeometric 2nd & 4th trace-moment identities for the zero-sum
centered color matrices `Y_a = Π M_a Π + (1/(mt)) Π` (`∑ a, Y_a = 0`) and
elementary doubly-stochastic Frobenius contraction, we prove:

1. **Exact Non-Commutative Hypergeometric Moments (`sum_powersetCard_tr2`,
   `sum_powersetCard_tr4`, `sum_powersetCard_tr2_sq`)** via a 5-line exact
   cardinality-indicator decomposition.
2. **Symmetric 4th-Trace Submultiplicativity (`mFrob2_mMul_symm_le_sqrt_tr4`):**
   6-line Cauchy–Schwarz proof (zero spectral theorem!).
3. **Exact `F(B, 1)` & `F(A, 2)` Average Bounds (`avg_F1_le`, `avg_F2_le`)** and
   convexity extension (`avg_F_le_of_subset`) covering ALL `m ∈ [k + 3, 3k]`.
4. **Headline Constant-Slack Theorems (`k ≥ 4094`, ALL `t ≥ 8 * k² * m`):**
   - `hasPositiveRainbowDensityAt_Ck_add_3_to_3k`: `HasPositiveRainbowDensityAt (graphCycle k) m`
     for ALL `k ≥ 4094` and ALL `k + 3 ≤ m ≤ 3k`.
   - `hasPositiveRainbowDensityAt_Ck_ge_3k`: elementary cherry-sum proof of
     `HasPositiveRainbowDensityAt (graphCycle k) m` for ALL `k ≥ 3` and ALL `m ≥ 3 * k`.
   - `hasPositiveRainbowDensityAt_Ck_ge_add_3`: `HasPositiveRainbowDensityAt (graphCycle k) m`
     for ALL `k ≥ 4094` and ALL `m ≥ k + 3`.
   - `hasRainbow_Ck_ge_add_3`: `HasRainbow c (graphCycle k)` for ALL `k ≥ 4094`,
     ALL `m ≥ k + 3`, and ALL `t ≥ 8 * k² * m` (combining with
     `ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3` for `m ≥ 3k`).
   - `hasBalancedRainbowPropertyAt_Ck_ge_add_3` & `fc_hasRainbow_Ck_ge_add_3`.
5. **Exact Sharp Positive-Density Phase Transition (`cycle_exact_positive_density_threshold`,
   `cycle_exact_positive_density_threshold_all_m`):**
   For ALL `d ≥ 12` (starting at `C_{4094}`):
   - At `m = 2^d = k + 2`: ZERO rainbow density (`SlackTwoZeroDensityBarriers`).
   - For ALL `m ≥ 2^d + 1 = k + 3`: POSITIVE rainbow density (this module).
   Hence `m₀^+(C_{2^d - 2}) = 2^d + 1` unconditionally in Tier A!
-/

namespace Erdos811.ConstantSlackCycles

open Finset Erdos811 Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.SlackTwoZeroDensityBarriers
open scoped BigOperators

/-! ### Section 1: Elementary Real Matrix Algebra & Doubly-Stochastic Contraction -/

abbrev Mat (n : ℕ) := Fin n → Fin n → ℝ

def mZero (n : ℕ) : Mat n := fun _ _ => 0
def mId (n : ℕ) : Mat n := fun i j => if i = j then 1 else 0
def mAdd {n : ℕ} (A B : Mat n) : Mat n := fun i j => A i j + B i j
def mSub {n : ℕ} (A B : Mat n) : Mat n := fun i j => A i j - B i j
def mSmul {n : ℕ} (r : ℝ) (A : Mat n) : Mat n := fun i j => r * A i j
def mMul {n : ℕ} (A B : Mat n) : Mat n := fun i j => ∑ k : Fin n, A i k * B k j
def mTrans {n : ℕ} (A : Mat n) : Mat n := fun i j => A j i
def mTr {n : ℕ} (A : Mat n) : ℝ := ∑ i : Fin n, A i i
def mInner {n : ℕ} (A B : Mat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, A i j * B i j
def mFrob2 {n : ℕ} (A : Mat n) : ℝ := ∑ i : Fin n, ∑ j : Fin n, (A i j) ^ 2
def mSum {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) : Mat n :=
  fun i j => ∑ x ∈ S, f x i j

lemma mMul_assoc {n : ℕ} (A B C : Mat n) : mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j
  simp only [mMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

lemma mId_mMul {n : ℕ} (A : Mat n) : mMul (mId n) A = A := by
  funext i j; simp [mMul, mId]

lemma mMul_mId {n : ℕ} (A : Mat n) : mMul A (mId n) = A := by
  funext i j; simp [mMul, mId]

lemma mMul_mZero {n : ℕ} (A : Mat n) : mMul A (mZero n) = mZero n := by
  funext i j; simp [mMul, mZero]

lemma mZero_mMul {n : ℕ} (A : Mat n) : mMul (mZero n) A = mZero n := by
  funext i j; simp [mMul, mZero]

lemma mMul_mAdd {n : ℕ} (A B C : Mat n) : mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j; simp only [mMul, mAdd, mul_add, Finset.sum_add_distrib]

lemma mAdd_mMul {n : ℕ} (A B C : Mat n) : mMul (mAdd A B) C = mAdd (mMul A C) (mMul B C) := by
  funext i j; simp only [mMul, mAdd, add_mul, Finset.sum_add_distrib]

lemma mMul_mSmul {n : ℕ} (r : ℝ) (A B : Mat n) : mMul A (mSmul r B) = mSmul r (mMul A B) := by
  funext i j; simp only [mMul, mSmul, Finset.mul_sum]; congr 1; funext k; ring

lemma mSmul_mMul {n : ℕ} (r : ℝ) (A B : Mat n) : mMul (mSmul r A) B = mSmul r (mMul A B) := by
  funext i j; simp only [mMul, mSmul, Finset.mul_sum]; congr 1; funext k; ring

lemma mMul_mSum {α : Type*} {n : ℕ} (S : Finset α) (A : Mat n) (f : α → Mat n) :
    mMul A (mSum S f) = mSum S (fun x => mMul A (f x)) := by
  funext i j
  simp only [mMul, mSum, Finset.mul_sum]
  exact Finset.sum_comm

lemma mSum_mMul {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) (B : Mat n) :
    mMul (mSum S f) B = mSum S (fun x => mMul (f x) B) := by
  funext i j
  simp only [mMul, mSum, Finset.sum_mul]
  exact Finset.sum_comm

lemma mTrans_mTrans {n : ℕ} (A : Mat n) : mTrans (mTrans A) = A := rfl

lemma mTrans_mMul {n : ℕ} (A B : Mat n) : mTrans (mMul A B) = mMul (mTrans B) (mTrans A) := by
  funext i j; simp only [mTrans, mMul]; congr 1; funext k; ring

lemma mTrans_mAdd {n : ℕ} (A B : Mat n) : mTrans (mAdd A B) = mAdd (mTrans A) (mTrans B) := rfl

lemma mTrans_mSmul {n : ℕ} (r : ℝ) (A : Mat n) : mTrans (mSmul r A) = mSmul r (mTrans A) := rfl

lemma mTrans_mSum {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) :
    mTrans (mSum S f) = mSum S (fun x => mTrans (f x)) := rfl

lemma mTr_mAdd {n : ℕ} (A B : Mat n) : mTr (mAdd A B) = mTr A + mTr B := by
  simp only [mTr, mAdd, Finset.sum_add_distrib]

lemma mTr_mSmul {n : ℕ} (r : ℝ) (A : Mat n) : mTr (mSmul r A) = r * mTr A := by
  simp only [mTr, mSmul, Finset.mul_sum]

lemma mTr_mZero {n : ℕ} : mTr (mZero n) = 0 := by simp [mTr, mZero]

lemma mTr_mSum {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) :
    mTr (mSum S f) = ∑ x ∈ S, mTr (f x) := by
  simp only [mTr, mSum]; exact Finset.sum_comm

lemma mTr_mMul_comm {n : ℕ} (A B : Mat n) : mTr (mMul A B) = mTr (mMul B A) := by
  simp only [mTr, mMul]; rw [Finset.sum_comm]; congr 1; funext i; congr 1; funext j; ring

lemma mInner_eq_mTr_mTrans_mMul {n : ℕ} (A B : Mat n) :
    mInner A B = mTr (mMul (mTrans A) B) := by
  simp only [mInner, mTr, mMul, mTrans]; rw [Finset.sum_comm]

lemma mInner_symm {n : ℕ} (A B : Mat n) : mInner A B = mInner B A := by
  simp only [mInner]; congr 1; funext i; congr 1; funext j; ring

lemma mInner_add_left {n : ℕ} (A B C : Mat n) :
    mInner (mAdd A B) C = mInner A C + mInner B C := by
  simp only [mInner, mAdd, add_mul, Finset.sum_add_distrib]

lemma mInner_smul_left {n : ℕ} (r : ℝ) (A B : Mat n) :
    mInner (mSmul r A) B = r * mInner A B := by
  simp only [mInner, mSmul, mul_assoc, Finset.mul_sum]

lemma mInner_smul_right {n : ℕ} (A : Mat n) (r : ℝ) (B : Mat n) :
    mInner A (mSmul r B) = r * mInner A B := by
  rw [mInner_symm, mInner_smul_left, mInner_symm]

lemma mInner_sum_left {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) (B : Mat n) :
    mInner (mSum S f) B = ∑ x ∈ S, mInner (f x) B := by
  simp only [mInner, mSum, Finset.sum_mul]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ S, f x i j * B i j
      = ∑ i : Fin n, ∑ x ∈ S, ∑ j : Fin n, f x i j * B i j :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ x ∈ S, ∑ i : Fin n, ∑ j : Fin n, f x i j * B i j := Finset.sum_comm

lemma mInner_sum_right {α : Type*} {n : ℕ} (A : Mat n) (S : Finset α) (f : α → Mat n) :
    mInner A (mSum S f) = ∑ x ∈ S, mInner A (f x) := by
  rw [mInner_symm, mInner_sum_left]; exact Finset.sum_congr rfl fun x _ => mInner_symm _ _

lemma mFrob2_eq_mInner_self {n : ℕ} (A : Mat n) : mFrob2 A = mInner A A := by
  simp only [mFrob2, mInner, sq]

lemma mFrob2_eq_mTr_sq {n : ℕ} {A : Mat n} (hA : mTrans A = A) :
    mFrob2 A = mTr (mMul A A) := by
  rw [mFrob2_eq_mInner_self, mInner_eq_mTr_mTrans_mMul, hA]

lemma mFrob2_nonneg {n : ℕ} (A : Mat n) : 0 ≤ mFrob2 A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma mFrob2_mTrans {n : ℕ} (A : Mat n) : mFrob2 (mTrans A) = mFrob2 A := by
  simp only [mFrob2, mTrans]; exact Finset.sum_comm

lemma mFrob2_mSmul {n : ℕ} (r : ℝ) (A : Mat n) : mFrob2 (mSmul r A) = r ^ 2 * mFrob2 A := by
  simp only [mFrob2, mSmul, mul_pow, Finset.mul_sum]

lemma mFrob2_mAdd_eq {n : ℕ} (A B : Mat n) :
    mFrob2 (mAdd A B) = mFrob2 A + 2 * mInner A B + mFrob2 B := by
  simp only [mFrob2, mAdd, mInner]
  calc ∑ i : Fin n, ∑ j : Fin n, (A i j + B i j) ^ 2
      = ∑ i : Fin n, ∑ j : Fin n, ((A i j) ^ 2 + 2 * (A i j * B i j) + (B i j) ^ 2) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Young's inequality with `ε = 1/16`: `‖A + B‖_F² ≤ (17/16) ‖A‖_F² + 17 ‖B‖_F²`. -/
lemma mFrob2_mAdd_le_young {n : ℕ} (A B : Mat n) :
    mFrob2 (mAdd A B) ≤ (17 / 16 : ℝ) * mFrob2 A + 17 * mFrob2 B := by
  have h : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, (A i j / 4 - 4 * B i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin n, ∑ j : Fin n, (A i j / 4 - 4 * B i j) ^ 2 =
      (1 / 16 : ℝ) * mFrob2 A - 2 * mInner A B + 16 * mFrob2 B := by
    simp only [mFrob2, mInner]
    calc ∑ i : Fin n, ∑ j : Fin n, (A i j / 4 - 4 * B i j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n,
            ((1 / 16 : ℝ) * (A i j) ^ 2 - 2 * (A i j * B i j) + 16 * (B i j) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [mFrob2_mAdd_eq]; linarith

lemma mFrob2_mSub_le_young {n : ℕ} (A B : Mat n) :
    mFrob2 (mSub A B) ≤ (17 / 16 : ℝ) * mFrob2 A + 17 * mFrob2 B := by
  have heq : mSub A B = mAdd A (mSmul (-1) B) := by funext i j; simp [mSub, mAdd, mSmul]; ring
  rw [heq]
  have h := mFrob2_mAdd_le_young A (mSmul (-1) B)
  rw [mFrob2_mSmul] at h; norm_num at h; exact h

lemma mInner_sq_le {n : ℕ} (A B : Mat n) :
    (mInner A B) ^ 2 ≤ mFrob2 A * mFrob2 B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n × Fin n))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  simpa only [mInner, mFrob2, Fintype.sum_prod_type] using h

lemma mFrob2_mSum_eq {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) :
    mFrob2 (mSum S f) = ∑ x ∈ S, ∑ y ∈ S, mInner (f x) (f y) := by
  rw [mFrob2_eq_mInner_self, mInner_sum_left]
  exact Finset.sum_congr rfl fun x _ => mInner_sum_right _ S f

lemma mFrob2_mSum_le {α : Type*} {n : ℕ} (S : Finset α) (f : α → Mat n) :
    mFrob2 (mSum S f) ≤ (S.card : ℝ) * ∑ x ∈ S, mFrob2 (f x) := by
  simp only [mFrob2, mSum]
  calc ∑ i : Fin n, ∑ j : Fin n, (∑ x ∈ S, f x i j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, ((S.card : ℝ) * ∑ x ∈ S, (f x i j) ^ 2) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun x => f x i j)
          simpa using h
    _ = (S.card : ℝ) * ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ S, (f x i j) ^ 2 := by
        simp only [← Finset.mul_sum]
    _ = (S.card : ℝ) * ∑ x ∈ S, ∑ i : Fin n, ∑ j : Fin n, (f x i j) ^ 2 := by
        congr 1
        calc ∑ i : Fin n, ∑ j : Fin n, ∑ x ∈ S, (f x i j) ^ 2
            = ∑ i : Fin n, ∑ x ∈ S, ∑ j : Fin n, (f x i j) ^ 2 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ x ∈ S, ∑ i : Fin n, ∑ j : Fin n, (f x i j) ^ 2 := Finset.sum_comm

/-- Doubly-stochastic predicate on `Mat n`. -/
structure IsDoublyStoch {n : ℕ} (P : Mat n) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row_sum : ∀ i, ∑ j : Fin n, P i j = 1
  col_sum : ∀ j, ∑ i : Fin n, P i j = 1

lemma isDoublyStoch_mId (n : ℕ) : IsDoublyStoch (mId n) where
  nonneg i j := by unfold mId; split_ifs <;> norm_num
  row_sum i := by simp [mId]
  col_sum j := by simp [mId]

lemma isDoublyStoch_mTrans {n : ℕ} {P : Mat n} (hP : IsDoublyStoch P) :
    IsDoublyStoch (mTrans P) where
  nonneg i j := hP.nonneg j i
  row_sum i := hP.col_sum i
  col_sum j := hP.row_sum j

lemma isDoublyStoch_mMul {n : ℕ} {P Q : Mat n} (hP : IsDoublyStoch P) (hQ : IsDoublyStoch Q) :
    IsDoublyStoch (mMul P Q) where
  nonneg i j := Finset.sum_nonneg fun k _ => mul_nonneg (hP.nonneg i k) (hQ.nonneg k j)
  row_sum i := by
    simp only [mMul]; rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ j : Fin n, P i k * Q k j
        = ∑ k : Fin n, P i k * ∑ j : Fin n, Q k j :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ k : Fin n, P i k := by simp [hQ.row_sum]
      _ = 1 := hP.row_sum i
  col_sum j := by
    simp only [mMul]; rw [Finset.sum_comm]
    calc ∑ k : Fin n, ∑ i : Fin n, P i k * Q k j
        = ∑ k : Fin n, (∑ i : Fin n, P i k) * Q k j :=
          Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm
      _ = ∑ k : Fin n, Q k j := by simp [hP.col_sum]
      _ = 1 := hQ.col_sum j

lemma vec_norm2_mMul_le_of_ds {n : ℕ} {P : Mat n} (hP : IsDoublyStoch P) (v : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, P i j * v j) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
  have hrow : ∀ i : Fin n, (∑ j : Fin n, P i j * v j) ^ 2 ≤ ∑ j : Fin n, P i j * (v j) ^ 2 := by
    intro i
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun j => Real.sqrt (P i j)) (fun j => Real.sqrt (P i j) * v j)
    have hl : (∑ j : Fin n, Real.sqrt (P i j) * (Real.sqrt (P i j) * v j)) =
        ∑ j : Fin n, P i j * v j :=
      Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, Real.mul_self_sqrt (hP.nonneg i j)]
    have hr1 : ∑ j : Fin n, (Real.sqrt (P i j)) ^ 2 = 1 := by
      simp_rw [Real.sq_sqrt (hP.nonneg i _)]; exact hP.row_sum i
    have hr2 : ∑ j : Fin n, (Real.sqrt (P i j) * v j) ^ 2 = ∑ j : Fin n, P i j * (v j) ^ 2 :=
      Finset.sum_congr rfl fun j _ => by rw [mul_pow, Real.sq_sqrt (hP.nonneg i j)]
    rw [hl, hr1, hr2, one_mul] at hcs; exact hcs
  calc ∑ i : Fin n, (∑ j : Fin n, P i j * v j) ^ 2
      ≤ ∑ i : Fin n, ∑ j : Fin n, P i j * (v j) ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = ∑ j : Fin n, ∑ i : Fin n, P i j * (v j) ^ 2 := Finset.sum_comm
    _ = ∑ j : Fin n, (∑ i : Fin n, P i j) * (v j) ^ 2 :=
        Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin n, (v j) ^ 2 := by simp [hP.col_sum]

lemma mFrob2_mMul_left_le_of_ds {n : ℕ} {P : Mat n} (hP : IsDoublyStoch P) (A : Mat n) :
    mFrob2 (mMul P A) ≤ mFrob2 A := by
  simp only [mFrob2, mMul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  calc ∑ j : Fin n, ∑ i : Fin n, (∑ k : Fin n, P i k * A k j) ^ 2
      ≤ ∑ j : Fin n, ∑ k : Fin n, (A k j) ^ 2 :=
        Finset.sum_le_sum fun j _ => vec_norm2_mMul_le_of_ds hP (fun k => A k j)
    _ = ∑ k : Fin n, ∑ j : Fin n, (A k j) ^ 2 := Finset.sum_comm

lemma mFrob2_mMul_right_le_of_ds {n : ℕ} (A : Mat n) {P : Mat n} (hP : IsDoublyStoch P) :
    mFrob2 (mMul A P) ≤ mFrob2 A := by
  rw [← mFrob2_mTrans (mMul A P), mTrans_mMul, ← mFrob2_mTrans A]
  exact mFrob2_mMul_left_le_of_ds (isDoublyStoch_mTrans hP) (mTrans A)

/-- Orthogonal projection `Π = I - (1/n) J`. -/
noncomputable def projPi (n : ℕ) : Mat n :=
  fun i j => (if i = j then 1 else 0) - 1 / (n : ℝ)

lemma mTrans_projPi (n : ℕ) : mTrans (projPi n) = projPi n := by
  funext i j; simp only [mTrans, projPi, eq_comm]

lemma mMul_projPi_self {n : ℕ} (hn : 0 < n) : mMul (projPi n) (projPi n) = projPi n := by
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  funext i j; simp only [mMul, projPi]
  have hexp : ∀ k : Fin n,
      ((if i = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) * ((if k = j then 1 else 0) - 1 / (n : ℝ)) =
      (if i = k then (if k = j then (1 : ℝ) else 0) else 0) -
        (if i = k then (1 : ℝ) / (n : ℝ) else 0) - (if k = j then (1 : ℝ) / (n : ℝ) else 0) +
        1 / (n : ℝ) ^ 2 := by
    intro k; split_ifs <;> ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 : ∑ k : Fin n, (if i = k then (if k = j then (1 : ℝ) else 0) else 0) =
      if i = j then 1 else 0 := by simp
  have h2 : ∑ k : Fin n, (if i = k then (1 : ℝ) / (n : ℝ) else 0) = 1 / (n : ℝ) := by simp
  have h3 : ∑ k : Fin n, (if k = j then (1 : ℝ) / (n : ℝ) else 0) = 1 / (n : ℝ) := by simp
  rw [h1, h2, h3]; field_simp [hn_r]; ring

lemma mMul_ds_projPi {n : ℕ} {P : Mat n} (hP : IsDoublyStoch P) :
    mMul P (projPi n) = mMul (projPi n) P := by
  funext i j
  have hL : ∑ k : Fin n, P i k * ((if k = j then 1 else 0) - 1 / (n : ℝ)) = P i j - 1 / n := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have ha : ∑ k : Fin n, P i k * (if k = j then (1 : ℝ) else 0) = P i j := by simp
    have hb : ∑ k : Fin n, P i k * (1 / (n : ℝ)) = 1 / n := by
      rw [← Finset.sum_mul, hP.row_sum i, one_mul]
    rw [ha, hb]
  have hR : ∑ k : Fin n, ((if i = k then 1 else 0) - 1 / (n : ℝ)) * P k j = P i j - 1 / n := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    have ha : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * P k j = P i j := by simp
    have hb : ∑ k : Fin n, (1 / (n : ℝ)) * P k j = 1 / n := by
      rw [← Finset.mul_sum, hP.col_sum j, mul_one]
    rw [ha, hb]
  simpa [mMul, projPi] using hL.trans hR.symm

lemma vec_norm2_mMul_projPi_le {n : ℕ} (hn : 0 < n) (v : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, projPi n i j * v j) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set s := ∑ j : Fin n, v j
  have hrow : ∀ i : Fin n, ∑ j : Fin n, projPi n i j * v j = v i - s / n := by
    intro i; simp only [projPi, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin n, (if i = j then (1 : ℝ) else 0) * v j = v i := by simp
    have h2 : ∑ j : Fin n, (1 / (n : ℝ)) * v j = s / n := by rw [← Finset.mul_sum]; ring
    rw [h1, h2]
  simp_rw [hrow]
  have hexp : ∑ i : Fin n, (v i - s / n) ^ 2 = (∑ i : Fin n, (v i) ^ 2) - s ^ 2 / n := by
    calc ∑ i : Fin n, (v i - s / n) ^ 2
        = ∑ i : Fin n, ((v i) ^ 2 - 2 * (s / n) * v i + (s / n) ^ 2) :=
          Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ i : Fin n, (v i) ^ 2) - 2 * (s / n) * s + (n : ℝ) * (s / n) ^ 2 := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]
      _ = (∑ i : Fin n, (v i) ^ 2) - s ^ 2 / n := by field_simp [hn_r]; ring
  rw [hexp]
  linarith [div_nonneg (sq_nonneg s) (Nat.cast_nonneg n)]

lemma mFrob2_mMul_projPi_left_le {n : ℕ} (hn : 0 < n) (A : Mat n) :
    mFrob2 (mMul (projPi n) A) ≤ mFrob2 A := by
  simp only [mFrob2, mMul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  calc ∑ j : Fin n, ∑ i : Fin n, (∑ k : Fin n, projPi n i k * A k j) ^ 2
      ≤ ∑ j : Fin n, ∑ k : Fin n, (A k j) ^ 2 :=
        Finset.sum_le_sum fun j _ => vec_norm2_mMul_projPi_le hn (fun k => A k j)
    _ = ∑ k : Fin n, ∑ j : Fin n, (A k j) ^ 2 := Finset.sum_comm

lemma mFrob2_mMul_projPi_right_le {n : ℕ} (hn : 0 < n) (A : Mat n) :
    mFrob2 (mMul A (projPi n)) ≤ mFrob2 A := by
  rw [← mFrob2_mTrans (mMul A (projPi n)), mTrans_mMul, mTrans_projPi, ← mFrob2_mTrans A]
  exact mFrob2_mMul_projPi_left_le hn (mTrans A)

lemma mTr_projPi {n : ℕ} (hn : 0 < n) : mTr (projPi n) = (n : ℝ) - 1 := by
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [mTr, projPi, if_true, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [hn_r]

lemma mFrob2_projPi {n : ℕ} (hn : 0 < n) : mFrob2 (projPi n) = (n : ℝ) - 1 := by
  rw [mFrob2_eq_mTr_sq (mTrans_projPi n), mMul_projPi_self hn, mTr_projPi hn]

/-- **6-line symmetric 4th-trace vector bound (ZERO spectral theorem!)**. -/
lemma vec_norm2_mMul_symm_le_sqrt_tr4 {n : ℕ} {S : Mat n} (hS : mTrans S = S) (v : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, S i j * v j) ^ 2 ≤
      Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) * ∑ j : Fin n, (v j) ^ 2 := by
  let S2 := mMul S S
  have hS2_symm : mTrans S2 = S2 := by simp [S2, mTrans_mMul, hS]
  rw [show mTr (mMul S2 S2) = mFrob2 S2 from (mFrob2_eq_mTr_sq hS2_symm).symm]
  have hquad : ∑ i : Fin n, (∑ j : Fin n, S i j * v j) ^ 2 =
      ∑ j : Fin n, v j * (∑ k : Fin n, S2 j k * v k) := by
    calc ∑ i : Fin n, (∑ j : Fin n, S i j * v j) ^ 2
        = ∑ i : Fin n, (∑ j : Fin n, S i j * v j) * (∑ k : Fin n, S i k * v k) :=
          Finset.sum_congr rfl fun _ _ => sq _
      _ = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, S i j * S i k * v j * v k :=
          Finset.sum_congr rfl fun i _ => by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ j : Fin n, ∑ k : Fin n, (∑ i : Fin n, S j i * S i k) * v j * v k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hji : S j i = S i j := congrFun (congrFun hS i) j
          rw [hji]
      _ = ∑ j : Fin n, v j * (∑ k : Fin n, S2 j k * v k) :=
          Finset.sum_congr rfl fun j _ => by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by simp only [S2, mMul]; ring
  rw [hquad]
  have hcs1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
    v (fun j => ∑ k : Fin n, S2 j k * v k)
  have hcs2 : ∑ j : Fin n, (∑ k : Fin n, S2 j k * v k) ^ 2 ≤
      mFrob2 S2 * (∑ k : Fin n, (v k) ^ 2) := by
    calc ∑ j : Fin n, (∑ k : Fin n, S2 j k * v k) ^ 2
        ≤ ∑ j : Fin n, (∑ k : Fin n, (S2 j k) ^ 2) * (∑ k : Fin n, (v k) ^ 2) :=
          Finset.sum_le_sum fun j _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = mFrob2 S2 * (∑ k : Fin n, (v k) ^ 2) := (Finset.sum_mul _ _ _).symm
  have hvn : 0 ≤ ∑ j : Fin n, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsq : (∑ j : Fin n, v j * (∑ k : Fin n, S2 j k * v k)) ^ 2 ≤
      (Real.sqrt (mFrob2 S2) * ∑ j : Fin n, (v j) ^ 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mFrob2_nonneg S2)]
    calc (∑ j : Fin n, v j * (∑ k : Fin n, S2 j k * v k)) ^ 2
        ≤ (∑ j : Fin n, (v j) ^ 2) * (mFrob2 S2 * ∑ j : Fin n, (v j) ^ 2) :=
          hcs1.trans (mul_le_mul_of_nonneg_left hcs2 hvn)
      _ = mFrob2 S2 * (∑ j : Fin n, (v j) ^ 2) ^ 2 := by ring
  have hnn_lhs : 0 ≤ ∑ j : Fin n, v j * (∑ k : Fin n, S2 j k * v k) := by
    rw [← hquad]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn_rhs : 0 ≤ Real.sqrt (mFrob2 S2) * ∑ j : Fin n, (v j) ^ 2 :=
    mul_nonneg (Real.sqrt_nonneg _) hvn
  exact le_of_sq_le_sq hsq hnn_rhs

lemma mFrob2_mMul_symm_le_sqrt_tr4 {n : ℕ} {S : Mat n} (hS : mTrans S = S) (A : Mat n) :
    mFrob2 (mMul S A) ≤
      Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) * mFrob2 A := by
  simp only [mFrob2, mMul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  calc ∑ j : Fin n, ∑ i : Fin n, (∑ k : Fin n, S i k * A k j) ^ 2
      ≤ ∑ j : Fin n, Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) * ∑ k : Fin n, (A k j) ^ 2 :=
        Finset.sum_le_sum fun j _ => vec_norm2_mMul_symm_le_sqrt_tr4 hS (fun k => A k j)
    _ = Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) * ∑ k : Fin n, ∑ j : Fin n, (A k j) ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

lemma mFrob2_mMul_add_projPi_le {n : ℕ} (hn : 0 < n) {S : Mat n} (hS : mTrans S = S)
    (r : ℝ) (A : Mat n) :
    mFrob2 (mMul (mAdd S (mSmul r (projPi n))) A) ≤
      ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) * mFrob2 A := by
  rw [mAdd_mMul, mSmul_mMul]
  calc mFrob2 (mAdd (mMul S A) (mSmul r (mMul (projPi n) A)))
      ≤ (17 / 16 : ℝ) * mFrob2 (mMul S A) + 17 * mFrob2 (mSmul r (mMul (projPi n) A)) :=
        mFrob2_mAdd_le_young _ _
    _ = (17 / 16 : ℝ) * mFrob2 (mMul S A) + 17 * r ^ 2 * mFrob2 (mMul (projPi n) A) := by
        rw [mFrob2_mSmul]; ring
    _ ≤ (17 / 16 : ℝ) * (Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) * mFrob2 A) +
          17 * r ^ 2 * mFrob2 A := by
        gcongr
        · exact mFrob2_mMul_symm_le_sqrt_tr4 hS A
        · exact mFrob2_mMul_projPi_left_le hn A
    _ = _ := by ring

/-! ### Section 2: Balanced Coloring Matrices `M_a`, `X_a`, and Zero-Sum `Y_a` -/

noncomputable def colorMat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) : Mat n :=
  fun i j => if i ≠ j ∧ c.color i j = a then 1 / (t : ℝ) else 0

lemma mTrans_colorMat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) :
    mTrans (colorMat c a) = colorMat c a := by
  funext i j; simp only [mTrans, colorMat]
  by_cases h : j ≠ i
  · simp [h, h.symm, c.symm j i]
  · simp [h, show ¬ (i ≠ j) from fun h' => h h'.symm]

lemma colorMat_diag_zero {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) (i : Fin n) :
    colorMat c a i i = 0 := by simp [colorMat]

lemma isDoublyStoch_colorMat {n m t : ℕ} (c : BalancedColoring n m t) (ht : 0 < t) (a : Fin m) :
    IsDoublyStoch (colorMat c a) where
  nonneg i j := by unfold colorMat; split_ifs <;> positivity
  row_sum i := by
    have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    simp only [colorMat]
    have hs : (∑ j : Fin n, if i ≠ j ∧ c.color i j = a then 1 / (t : ℝ) else 0) =
        ∑ _j ∈ c.colorNeighbors i a, (1 / (t : ℝ)) := by
      rw [← Finset.sum_filter]; congr 1; ext j
      simp [BalancedColoring.mem_colorNeighbors, eq_comm]
    rw [hs, Finset.sum_const, nsmul_eq_mul, c.card_colorNeighbors]; field_simp [ht_r]
  col_sum j := by
    have h := mTrans_colorMat c a
    have hrow : ∑ i : Fin n, colorMat c a i j = ∑ i : Fin n, colorMat c a j i :=
      Finset.sum_congr rfl fun i _ => congrFun (congrFun h j) i
    rw [hrow]
    have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
    simp only [colorMat]
    have hs : (∑ i : Fin n, if j ≠ i ∧ c.color j i = a then 1 / (t : ℝ) else 0) =
        ∑ _i ∈ c.colorNeighbors j a, (1 / (t : ℝ)) := by
      rw [← Finset.sum_filter]; congr 1; ext i
      simp [BalancedColoring.mem_colorNeighbors, eq_comm]
    rw [hs, Finset.sum_const, nsmul_eq_mul, c.card_colorNeighbors]; field_simp [ht_r]

lemma sum_colorMat {n m t : ℕ} (c : BalancedColoring n m t) :
    mSum Finset.univ (colorMat c) = fun i j => if i ≠ j then 1 / (t : ℝ) else 0 := by
  funext i j; simp only [mSum, colorMat]; by_cases hij : i ≠ j <;> simp [hij]

lemma mFrob2_colorMat {n m t : ℕ} (c : BalancedColoring n m t) (ht : 0 < t) (a : Fin m) :
    mFrob2 (colorMat c a) = (n : ℝ) / (t : ℝ) := by
  have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  simp only [mFrob2, colorMat]
  have hrow : ∀ i : Fin n, ∑ j : Fin n, (if i ≠ j ∧ c.color i j = a then 1 / (t : ℝ) else 0) ^ 2 =
      1 / (t : ℝ) := by
    intro i
    have hsq : ∀ j : Fin n, (if i ≠ j ∧ c.color i j = a then 1 / (t : ℝ) else 0) ^ 2 =
        if j ≠ i ∧ c.color i j = a then (1 / (t : ℝ)) ^ 2 else 0 := by
      intro j; by_cases h : i ≠ j ∧ c.color i j = a
      · simp [h, h.1.symm]
      · simp [h, show ¬ (j ≠ i ∧ c.color i j = a) from fun ⟨h1, h2⟩ => h ⟨h1.symm, h2⟩]
    simp_rw [hsq]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter fun j : Fin n => j ≠ i ∧ c.color i j = a) = c.colorNeighbors i a by
        ext j; simp [BalancedColoring.mem_colorNeighbors, eq_comm],
      c.card_colorNeighbors]
    field_simp [ht_r]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

noncomputable def X_mat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) : Mat n :=
  mMul (projPi n) (mMul (colorMat c a) (projPi n))

noncomputable def Y_mat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) : Mat n :=
  mAdd (X_mat c a) (mSmul (1 / ((m : ℝ) * (t : ℝ))) (projPi n))

lemma X_mat_eq_mul_projPi {n m t : ℕ} (c : BalancedColoring n m t) (hn : 0 < n) (ht : 0 < t)
    (a : Fin m) : X_mat c a = mMul (colorMat c a) (projPi n) := by
  unfold X_mat
  rw [← mMul_assoc, ← mMul_ds_projPi (isDoublyStoch_colorMat c ht a), mMul_assoc, mMul_projPi_self hn]

lemma mTrans_X_mat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) :
    mTrans (X_mat c a) = X_mat c a := by
  simp only [X_mat, mTrans_mMul, mTrans_projPi, mTrans_colorMat, mMul_assoc]

lemma mTrans_Y_mat {n m t : ℕ} (c : BalancedColoring n m t) (a : Fin m) :
    mTrans (Y_mat c a) = Y_mat c a := by
  simp only [Y_mat, mTrans_mAdd, mTrans_X_mat, mTrans_mSmul, mTrans_projPi]

lemma mMul_projPi_X_mat {n m t : ℕ} (c : BalancedColoring n m t) (hn : 0 < n) (a : Fin m) :
    mMul (projPi n) (X_mat c a) = X_mat c a := by
  simp only [X_mat, ← mMul_assoc, mMul_projPi_self hn]

lemma X_mat_mMul_projPi {n m t : ℕ} (c : BalancedColoring n m t) (hn : 0 < n) (a : Fin m) :
    mMul (X_mat c a) (projPi n) = X_mat c a := by
  simp only [X_mat, mMul_assoc, mMul_projPi_self hn]

lemma mTr_X_mat {n m t : ℕ} (c : BalancedColoring n m t) (hn : 0 < n) (ht : 0 < t) (a : Fin m) :
    mTr (X_mat c a) = -1 := by
  rw [X_mat_eq_mul_projPi c hn ht a]; simp only [mTr, mMul, projPi]
  have hrow : ∀ i : Fin n,
      ∑ k : Fin n, colorMat c a i k * ((if k = i then 1 else 0) - 1 / (n : ℝ)) = -1 / (n : ℝ) := by
    intro i; simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, colorMat c a i k * (if k = i then (1 : ℝ) else 0) = 0 := by
      simp [colorMat_diag_zero]
    have h2 : ∑ k : Fin n, colorMat c a i k * (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      rw [← Finset.sum_mul, (isDoublyStoch_colorMat c ht a).row_sum i, one_mul]
    rw [h1, h2]; ring
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

lemma mFrob2_X_mat {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (a : Fin m) : mFrob2 (X_mat c a) = (m : ℝ) + 1 / (t : ℝ) - 1 := by
  have hn_pos : 0 < n := by omega
  have hsub : X_mat c a = fun i j => colorMat c a i j - 1 / (n : ℝ) := by
    rw [X_mat_eq_mul_projPi c hn_pos ht a]
    funext i j; simp only [mMul, projPi, mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ k : Fin n, colorMat c a i k * (if k = j then (1 : ℝ) else 0) = colorMat c a i j := by simp
    have h2 : ∑ k : Fin n, colorMat c a i k * (1 / (n : ℝ)) = 1 / (n : ℝ) := by
      rw [← Finset.sum_mul, (isDoublyStoch_colorMat c ht a).row_sum i, one_mul]
    rw [h1, h2]
  rw [hsub]
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hexp : mFrob2 (fun i j => colorMat c a i j - 1 / (n : ℝ)) = mFrob2 (colorMat c a) - 1 := by
    simp only [mFrob2]
    calc ∑ i : Fin n, ∑ j : Fin n, (colorMat c a i j - 1 / (n : ℝ)) ^ 2
        = ∑ i : Fin n, (∑ j : Fin n, (colorMat c a i j) ^ 2 -
            2 / (n : ℝ) * ∑ j : Fin n, colorMat c a i j + (n : ℝ) * (1 / (n : ℝ)) ^ 2) :=
          Finset.sum_congr rfl fun i _ => by
            calc _ = ∑ j : Fin n, ((colorMat c a i j) ^ 2 - 2 / (n : ℝ) * colorMat c a i j +
                    (1 / (n : ℝ)) ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
              _ = _ := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
                    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ i : Fin n, (∑ j : Fin n, (colorMat c a i j) ^ 2 - 1 / (n : ℝ)) :=
          Finset.sum_congr rfl fun i _ => by
            rw [(isDoublyStoch_colorMat c ht a).row_sum i]; field_simp [hn_r]; ring
      _ = (∑ i : Fin n, ∑ j : Fin n, (colorMat c a i j) ^ 2) - 1 := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]; field_simp [hn_r]
  rw [hexp, mFrob2_colorMat c ht a, hn]; push_cast; field_simp [ht_r]

lemma mFrob2_X_mat_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (a : Fin m) : mFrob2 (X_mat c a) ≤ (m : ℝ) := by
  rw [mFrob2_X_mat c hn ht a]
  linarith [(div_le_one (Nat.cast_pos.mpr ht)).mpr (by exact_mod_cast ht : (1 : ℝ) ≤ t)]

lemma sum_X_mat {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 0 < t) :
    mSum Finset.univ (X_mat c) = mSmul (-1 / (t : ℝ)) (projPi n) := by
  have hn_pos : 0 < n := by omega
  have h1 : mSum Finset.univ (X_mat c) =
      mMul (projPi n) (mMul (mSum Finset.univ (colorMat c)) (projPi n)) := by
    simp only [mMul_mSum, mSum_mMul]; rfl
  rw [h1, sum_colorMat c]
  have hJ : (fun i j : Fin n => if i ≠ j then 1 / (t : ℝ) else 0) =
      mAdd (fun _ _ => 1 / (t : ℝ)) (mSmul (-1 / (t : ℝ)) (mId n)) := by
    funext i j; simp only [mAdd, mSmul, mId]; by_cases hij : i = j <;> simp [hij]; ring
  have hconst_zero : mMul (projPi n) (fun _ _ : Fin n => 1 / (t : ℝ)) = mZero n := by
    have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    funext i j; simp only [mMul, projPi, mZero, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have ha : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (1 / t) = 1 / t := by simp
    rw [ha]; field_simp [hn_r]; ring
  rw [hJ, ← mMul_assoc, mMul_mAdd, hconst_zero, mMul_mSmul, mMul_mId]
  have hadd0 : mAdd (mZero n) (mSmul (-1 / (t : ℝ)) (projPi n)) =
      mSmul (-1 / (t : ℝ)) (projPi n) := by funext i j; simp [mAdd, mZero]
  rw [hadd0, mSmul_mMul, mMul_projPi_self hn_pos]

lemma sum_Y_mat {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm : 0 < m) (ht : 0 < t) : mSum Finset.univ (Y_mat c) = mZero n := by
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  funext i j
  simp only [mSum, Y_mat, mAdd, mSmul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mZero]
  have hs := congrFun (congrFun (sum_X_mat c hn ht) i) j
  simp only [mSum, mSmul] at hs
  rw [hs]; field_simp [hm_r, ht_r]; ring

lemma mFrob2_Y_mat_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm : 0 < m) (ht : 0 < t) (a : Fin m) : mFrob2 (Y_mat c a) ≤ (m : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hm_r : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have ht_r : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have heq : mFrob2 (Y_mat c a) = mFrob2 (X_mat c a) - 1 / ((m : ℝ) * (t : ℝ)) := by
    rw [Y_mat, mFrob2_mAdd_eq, mFrob2_mSmul, mFrob2_projPi hn_pos]
    have hin : mInner (X_mat c a) (mSmul (1 / ((m : ℝ) * (t : ℝ))) (projPi n)) =
        -1 / ((m : ℝ) * (t : ℝ)) := by
      rw [mInner_eq_mTr_mTrans_mMul, mTrans_X_mat, mMul_mSmul, X_mat_mMul_projPi c hn_pos a,
        mTr_mSmul, mTr_X_mat c hn_pos ht a]; ring
    rw [hin, show (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 by exact_mod_cast hn]
    field_simp [hm_r, ht_r]; ring
  rw [heq]; linarith [mFrob2_X_mat_le c hn ht a, show (0 : ℝ) ≤ 1 / ((m : ℝ) * (t : ℝ)) by positivity]

lemma vec_norm2_Y_mat_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm : 0 < m) (ht : 0 < t) (a : Fin m) (v : Fin n → ℝ) :
    ∑ i : Fin n, (∑ j : Fin n, Y_mat c a i j * v j) ^ 2 ≤
      (1 + 1 / (m : ℝ)) ^ 2 * ∑ j : Fin n, (v j) ^ 2 := by
  have hn_pos : 0 < n := by omega
  have hmt : (1 : ℝ) / ((m : ℝ) * (t : ℝ)) ≤ 1 / (m : ℝ) := by
    apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hm)
    nlinarith [show (1 : ℝ) ≤ t by exact_mod_cast ht]
  let u1 : Fin n → ℝ := fun i => ∑ j : Fin n, X_mat c a i j * v j
  let u2 : Fin n → ℝ := fun i => ∑ j : Fin n, projPi n i j * v j
  have hdecomp : ∀ i, ∑ j : Fin n, Y_mat c a i j * v j = u1 i + (1 / ((m : ℝ) * (t : ℝ))) * u2 i :=
    fun i => by simp only [Y_mat, mAdd, mSmul, add_mul, Finset.sum_add_distrib, u1, u2,
      Finset.mul_sum, mul_assoc]
  have hu1 : ∑ i : Fin n, (u1 i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 := by
    have hX_eq : ∀ i, u1 i = ∑ j : Fin n, colorMat c a i j * u2 j := fun i => by
      simp only [u1, u2, X_mat_eq_mul_projPi c hn_pos ht a, mMul, Finset.sum_mul, Finset.mul_sum,
        mul_assoc]
      exact Finset.sum_comm
    simp_rw [hX_eq]
    exact (vec_norm2_mMul_le_of_ds (isDoublyStoch_colorMat c ht a) u2).trans
      (vec_norm2_mMul_projPi_le hn_pos v)
  have hu2 : ∑ i : Fin n, (u2 i) ^ 2 ≤ ∑ j : Fin n, (v j) ^ 2 :=
    vec_norm2_mMul_projPi_le hn_pos v
  have hcross : ∑ i : Fin n, u1 i * u2 i ≤ ∑ j : Fin n, (v j) ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) u1 u2
    have hvn : 0 ≤ ∑ j : Fin n, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul hu1 hu2 (Finset.sum_nonneg fun _ _ => sq_nonneg _) hvn,
      sq_nonneg (∑ i : Fin n, u1 i * u2 i)]
  simp_rw [hdecomp]
  have hexp : ∑ i : Fin n, (u1 i + (1 / ((m : ℝ) * (t : ℝ))) * u2 i) ^ 2 =
      (∑ i : Fin n, (u1 i) ^ 2) + 2 * (1 / ((m : ℝ) * (t : ℝ))) * (∑ i : Fin n, u1 i * u2 i) +
      (1 / ((m : ℝ) * (t : ℝ))) ^ 2 * (∑ i : Fin n, (u2 i) ^ 2) := by
    calc _ = ∑ i : Fin n, ((u1 i) ^ 2 + 2 * (1 / ((m : ℝ) * (t : ℝ))) * (u1 i * u2 i) +
              (1 / ((m : ℝ) * (t : ℝ))) ^ 2 * (u2 i) ^ 2) :=
            Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp]
  have hvn : 0 ≤ ∑ j : Fin n, (v j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hinv_nn : 0 ≤ (1 : ℝ) / ((m : ℝ) * (t : ℝ)) := by positivity
  have hinv_sq : (1 / ((m : ℝ) * (t : ℝ))) ^ 2 ≤ (1 / (m : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hinv_nn hmt 2
  nlinarith

lemma mFrob2_Y_mat_mul_le {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm : 0 < m) (ht : 0 < t) (a : Fin m) (A : Mat n) :
    mFrob2 (mMul (Y_mat c a) A) ≤ (1 + 1 / (m : ℝ)) ^ 2 * mFrob2 A := by
  simp only [mFrob2, mMul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  calc ∑ j : Fin n, ∑ i : Fin n, (∑ k : Fin n, Y_mat c a i k * A k j) ^ 2
      ≤ ∑ j : Fin n, (1 + 1 / (m : ℝ)) ^ 2 * ∑ k : Fin n, (A k j) ^ 2 :=
        Finset.sum_le_sum fun j _ => vec_norm2_Y_mat_le c hn hm ht a (fun k => A k j)
    _ = (1 + 1 / (m : ℝ)) ^ 2 * ∑ k : Fin n, ∑ j : Fin n, (A k j) ^ 2 := by
        rw [← Finset.mul_sum]; congr 1; exact Finset.sum_comm

lemma tr_Y_aabb_eq_frob2 {n m t : ℕ} (c : BalancedColoring n m t) (a b : Fin m) :
    mTr (mMul (mMul (Y_mat c a) (Y_mat c a)) (mMul (Y_mat c b) (Y_mat c b))) =
      mFrob2 (mMul (Y_mat c a) (Y_mat c b)) := by
  rw [mFrob2_eq_mInner_self, mInner_eq_mTr_mTrans_mMul, mTrans_mMul, mTrans_Y_mat, mTrans_Y_mat]
  symm
  calc mTr (mMul (mMul (Y_mat c b) (Y_mat c a)) (mMul (Y_mat c a) (Y_mat c b)))
      = mTr (mMul (Y_mat c b) (mMul (mMul (Y_mat c a) (Y_mat c a)) (Y_mat c b))) := by
        simp only [mMul_assoc]
    _ = mTr (mMul (mMul (mMul (Y_mat c a) (Y_mat c a)) (Y_mat c b)) (Y_mat c b)) :=
        mTr_mMul_comm _ _
    _ = mTr (mMul (mMul (Y_mat c a) (Y_mat c a)) (mMul (Y_mat c b) (Y_mat c b))) := by
        rw [mMul_assoc]

lemma tr_Y_abab_le_aabb {n m t : ℕ} (c : BalancedColoring n m t) (a b : Fin m) :
    mTr (mMul (mMul (Y_mat c a) (Y_mat c b)) (mMul (Y_mat c a) (Y_mat c b))) ≤
      mTr (mMul (mMul (Y_mat c a) (Y_mat c a)) (mMul (Y_mat c b) (Y_mat c b))) := by
  let P := mMul (Y_mat c a) (Y_mat c b)
  rw [tr_Y_aabb_eq_frob2 c a b]
  have hLHS : mTr (mMul P P) = mInner (mTrans P) P := by
    rw [mInner_eq_mTr_mTrans_mMul, mTrans_mTrans]
  rw [hLHS]
  have hcs := mInner_sq_le (mTrans P) P
  rw [mFrob2_mTrans] at hcs
  nlinarith [mFrob2_nonneg P, sq_nonneg (mInner (mTrans P) P)]

/-! ### Section 3: Exact Zero-Sum Hypergeometric 2nd & 4th Moments (5-Line Identity!) -/

lemma card_powersetCard_superset {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {u : ℕ} (hS : S.card ≤ u) :
    ((Finset.univ : Finset α).powersetCard u |>.filter (fun U => S ⊆ U)).card =
      (Fintype.card α - S.card).choose (u - S.card) := by
  have heq : ((Finset.univ : Finset α).powersetCard u |>.filter (fun U => S ⊆ U)).card =
      ((Finset.univ \ S).powersetCard (u - S.card)).card := by
    refine Finset.card_bij (fun U _ => U \ S) ?_ ?_ ?_
    · intro U hU
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hU ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ U) subset_rfl, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU.2, hU.1.2]
    · intro U1 h1 U2 h2 he
      simp only [Finset.mem_filter] at h1 h2
      have := congrArg (fun T => T ∪ S) he
      simpa [Finset.sdiff_union_of_subset h1.2, Finset.sdiff_union_of_subset h2.2] using this
    · intro T hT
      simp only [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T S :=
        Finset.disjoint_left.mpr fun x hxT hxS => (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxS
      refine ⟨T ∪ S, ?_, by simp [Finset.union_sdiff_cancel_right hdisj]⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]; omega
  rw [heq, Finset.card_powersetCard, Finset.card_sdiff,
    Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]

private def wQuad (m u k : ℕ) : ℝ :=
  if k ≤ u then ((m - k).choose (u - k) : ℝ) else 0

private lemma card_filter_subset_quad {m u : ℕ} (a b c d : Fin m) :
    (((Finset.univ : Finset (Fin m)).powersetCard u).filter
      (fun U => ({a, b, c, d} : Finset (Fin m)) ⊆ U)).card =
      if ({a, b, c, d} : Finset (Fin m)).card ≤ u then
        (m - ({a, b, c, d} : Finset (Fin m)).card).choose
          (u - ({a, b, c, d} : Finset (Fin m)).card)
      else 0 := by
  by_cases hle : ({a, b, c, d} : Finset (Fin m)).card ≤ u
  · rw [if_pos hle, card_powersetCard_superset _ hle, Fintype.card_fin]
  · rw [if_neg hle]
    have hemp : ((Finset.univ : Finset (Fin m)).powersetCard u |>.filter
        (fun U => ({a, b, c, d} : Finset (Fin m)) ⊆ U)) = ∅ := by
      ext U; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.notMem_empty,
        iff_false, not_and]
      intro ⟨_, hU⟩ hsub; exact hle (hU ▸ Finset.card_le_card hsub)
    rw [hemp]; simp

private lemma wQuad_decomp_aux (w1 w2 w3 w4 : ℝ) (pab pac pad pbc pbd pcd : Bool)
    (h1 : pab = true → pac = true → pbc = true) (h2 : pab = true → pbc = true → pac = true)
    (h3 : pac = true → pbc = true → pab = true) (h4 : pab = true → pad = true → pbd = true)
    (h5 : pab = true → pbd = true → pad = true) (h6 : pad = true → pbd = true → pab = true)
    (h7 : pac = true → pad = true → pcd = true) (h8 : pac = true → pcd = true → pad = true)
    (h9 : pad = true → pcd = true → pac = true) (h10 : pbc = true → pbd = true → pcd = true)
    (h11 : pbc = true → pcd = true → pbd = true) (h12 : pbd = true → pcd = true → pbc = true) :
    (match ((if pab || pac || pad then 0 else 1) + (if pbc || pbd then 0 else 1) + (if pcd then 0 else 1) + 1) with
      | 1 => w1 | 2 => w2 | 3 => w3 | _ => w4) =
    w4
    + (w3 - w4) * ((if pab then (1 : ℝ) else 0) + (if pac then 1 else 0) + (if pad then 1 else 0)
        + (if pbc then 1 else 0) + (if pbd then 1 else 0) + (if pcd then 1 else 0))
    + (w2 - 2 * w3 + w4) * ((if pab && pcd then 1 else 0)
        + (if pac && pbd then 1 else 0) + (if pad && pbc then 1 else 0))
    + (w2 - 3 * w3 + 2 * w4) * ((if pab && pbc then 1 else 0)
        + (if pab && pbd then 1 else 0) + (if pac && pcd then 1 else 0)
        + (if pbc && pcd then 1 else 0))
    + (w1 - 7 * w2 + 12 * w3 - 6 * w4) * (if pab && pbc && pcd then 1 else 0) := by
  cases pab <;> cases pac <;> cases pad <;> cases pbc <;> cases pbd <;> cases pcd <;>
    first
    | exact absurd (h1 rfl rfl) (by decide)
    | exact absurd (h2 rfl rfl) (by decide)
    | exact absurd (h3 rfl rfl) (by decide)
    | exact absurd (h4 rfl rfl) (by decide)
    | exact absurd (h5 rfl rfl) (by decide)
    | exact absurd (h6 rfl rfl) (by decide)
    | exact absurd (h7 rfl rfl) (by decide)
    | exact absurd (h8 rfl rfl) (by decide)
    | exact absurd (h9 rfl rfl) (by decide)
    | exact absurd (h10 rfl rfl) (by decide)
    | exact absurd (h11 rfl rfl) (by decide)
    | exact absurd (h12 rfl rfl) (by decide)
    | (clear h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12; first | (simp; done) | (simp; ring))

private lemma wQuad_decomp {α : Type*} [DecidableEq α] (w1 w2 w3 w4 : ℝ) (a b c d : α) :
    (match ({a, b, c, d} : Finset α).card with
      | 1 => w1 | 2 => w2 | 3 => w3 | _ => w4) =
    w4
    + (w3 - w4) * ((if a = b then (1 : ℝ) else 0) + (if a = c then 1 else 0) + (if a = d then 1 else 0)
        + (if b = c then 1 else 0) + (if b = d then 1 else 0) + (if c = d then 1 else 0))
    + (w2 - 2 * w3 + w4) * ((if a = b ∧ c = d then 1 else 0)
        + (if a = c ∧ b = d then 1 else 0) + (if a = d ∧ b = c then 1 else 0))
    + (w2 - 3 * w3 + 2 * w4) * ((if a = b ∧ b = c then 1 else 0)
        + (if a = b ∧ b = d then 1 else 0) + (if a = c ∧ c = d then 1 else 0)
        + (if b = c ∧ c = d then 1 else 0))
    + (w1 - 7 * w2 + 12 * w3 - 6 * w4) * (if a = b ∧ b = c ∧ c = d then 1 else 0) := by
  have hc_card : ∀ (x y z w : α),
      ({x, y, z, w} : Finset α).card =
        (if x ∈ ({y, z, w} : Finset α) then 0 else 1) +
        (if y ∈ ({z, w} : Finset α) then 0 else 1) +
        (if z ∈ ({w} : Finset α) then 0 else 1) + 1 := by
    intro x y z w
    have h1 : ({x, y, z, w} : Finset α).card =
        (if x ∈ ({y, z, w} : Finset α) then 0 else 1) + ({y, z, w} : Finset α).card := by
      by_cases hx : x ∈ ({y, z, w} : Finset α)
      · rw [if_pos hx, Finset.insert_eq_of_mem hx, zero_add]
      · rw [if_neg hx, Finset.card_insert_of_notMem hx, add_comm]
    have h2 : ({y, z, w} : Finset α).card =
        (if y ∈ ({z, w} : Finset α) then 0 else 1) + ({z, w} : Finset α).card := by
      by_cases hy : y ∈ ({z, w} : Finset α)
      · rw [if_pos hy, Finset.insert_eq_of_mem hy, zero_add]
      · rw [if_neg hy, Finset.card_insert_of_notMem hy, add_comm]
    have h3 : ({z, w} : Finset α).card =
        (if z ∈ ({w} : Finset α) then 0 else 1) + 1 := by
      by_cases hz : z ∈ ({w} : Finset α)
      · rw [if_pos hz, Finset.insert_eq_of_mem hz, Finset.card_singleton]
      · rw [if_neg hz, Finset.card_insert_of_notMem hz, Finset.card_singleton]
    rw [h1, h2, h3]; omega
  rw [hc_card a b c d]
  have haux := wQuad_decomp_aux w1 w2 w3 w4
    (decide (a = b)) (decide (a = c)) (decide (a = d))
    (decide (b = c)) (decide (b = d)) (decide (c = d))
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.symm.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2.symm)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.symm.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2.symm)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.symm.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2.symm)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.symm.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2)
    (by simp only [decide_eq_true_eq]; exact fun h1 h2 => h1.trans h2.symm)
  simpa only [Finset.mem_insert, Finset.mem_singleton, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc, or_assoc] using haux

private lemma wQuad_match_eq {m u : ℕ} (a b c d : Fin m) :
    (match ({a, b, c, d} : Finset (Fin m)).card with
      | 1 => wQuad m u 1 | 2 => wQuad m u 2 | 3 => wQuad m u 3 | _ => wQuad m u 4) =
    ((((Finset.univ : Finset (Fin m)).powersetCard u).filter
      (fun U => ({a, b, c, d} : Finset (Fin m)) ⊆ U)).card : ℝ) := by
  have h1 : 1 ≤ ({a, b, c, d} : Finset (Fin m)).card :=
    Finset.card_pos.mpr ⟨a, by simp⟩
  have h4 : ({a, b, c, d} : Finset (Fin m)).card ≤ 4 := by
    calc ({a, b, c, d} : Finset (Fin m)).card
        ≤ ({b, c, d} : Finset (Fin m)).card + 1 := Finset.card_insert_le _ _
      _ ≤ ({c, d} : Finset (Fin m)).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ ≤ ({d} : Finset (Fin m)).card + 1 + 1 + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
      _ = 4 := by simp
  rw [card_filter_subset_quad]
  have hcase : ({a, b, c, d} : Finset (Fin m)).card = 1 ∨
      ({a, b, c, d} : Finset (Fin m)).card = 2 ∨
      ({a, b, c, d} : Finset (Fin m)).card = 3 ∨
      ({a, b, c, d} : Finset (Fin m)).card = 4 := by omega
  rcases hcase with h | h | h | h <;> (rw [h]; simp only [wQuad]; split_ifs <;> simp)

private lemma wQuad_2_diff_eq {m u : ℕ} (hm : 4 ≤ m) (hu2 : 2 ≤ u) (hum : u + 2 ≤ m) :
    wQuad m u 2 - 2 * wQuad m u 3 + wQuad m u 4 = ((m - 4).choose (u - 2) : ℝ) := by
  unfold wQuad
  have h2 : 2 ≤ u := hu2
  rw [if_pos h2]
  by_cases h4 : 4 ≤ u
  · have h3 : 3 ≤ u := by omega
    rw [if_pos h3, if_pos h4]
    have p1 : (m - 2).choose (u - 2) = (m - 3).choose (u - 2) + (m - 3).choose (u - 3) := by
      rw [show m - 2 = (m - 3) + 1 by omega, show u - 2 = (u - 3) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    have p2 : (m - 3).choose (u - 2) = (m - 4).choose (u - 2) + (m - 4).choose (u - 3) := by
      rw [show m - 3 = (m - 4) + 1 by omega, show u - 2 = (u - 3) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    have p3 : (m - 3).choose (u - 3) = (m - 4).choose (u - 3) + (m - 4).choose (u - 4) := by
      rw [show m - 3 = (m - 4) + 1 by omega, show u - 3 = (u - 4) + 1 by omega,
        Nat.choose_succ_succ, add_comm]
    have hp1 : ((m - 2).choose (u - 2) : ℝ) = ((m - 3).choose (u - 2) : ℝ) + ((m - 3).choose (u - 3) : ℝ) :=
      by exact_mod_cast p1
    have hp2 : ((m - 3).choose (u - 2) : ℝ) = ((m - 4).choose (u - 2) : ℝ) + ((m - 4).choose (u - 3) : ℝ) :=
      by exact_mod_cast p2
    have hp3 : ((m - 3).choose (u - 3) : ℝ) = ((m - 4).choose (u - 3) : ℝ) + ((m - 4).choose (u - 4) : ℝ) :=
      by exact_mod_cast p3
    linarith
  · by_cases h3 : u = 3
    · subst h3; rw [if_pos (by decide : 3 ≤ 3), if_neg (by decide : ¬ (4 ≤ 3))]
      have p1 : (m - 2).choose 1 = (m - 3).choose 1 + (m - 3).choose 0 := by
        rw [show m - 2 = (m - 3) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have p2 : (m - 3).choose 1 = (m - 4).choose 1 + (m - 4).choose 0 := by
        rw [show m - 3 = (m - 4) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have hp1 : ((m - 2).choose 1 : ℝ) = ((m - 3).choose 1 : ℝ) + 1 := by
        have : ((m - 2).choose 1 : ℝ) = ((m - 3).choose 1 : ℝ) + ((m - 3).choose 0 : ℝ) := by exact_mod_cast p1
        simpa using this
      have hp2 : ((m - 3).choose 1 : ℝ) = ((m - 4).choose 1 : ℝ) + 1 := by
        have : ((m - 3).choose 1 : ℝ) = ((m - 4).choose 1 : ℝ) + ((m - 4).choose 0 : ℝ) := by exact_mod_cast p2
        simpa using this
      have hc0 : ((m - 3).choose 0 : ℝ) = 1 := by simp
      rw [hc0]; linarith
    · have hu_eq : u = 2 := by omega
      subst hu_eq
      rw [if_neg (by decide : ¬ (3 ≤ 2)), if_neg (by decide : ¬ (4 ≤ 2))]
      simp

private lemma wQuad_beta1_le {m u : ℕ} (hm : 5 ≤ m) (hu2 : 2 ≤ u) (hum : u + 2 ≤ m) :
    wQuad m u 1 - 4 * wQuad m u 2 + 6 * wQuad m u 3 - 3 * wQuad m u 4 ≤ ((m - 1).choose (u - 1) : ℝ) := by
  have hβ_eq : wQuad m u 1 - 4 * wQuad m u 2 + 6 * wQuad m u 3 - 3 * wQuad m u 4 =
      ((m - 4).choose (u - 1) : ℝ) - (if 2 ≤ u then ((m - 4).choose (u - 2) : ℝ) else 0) +
      (if 3 ≤ u then ((m - 4).choose (u - 3) : ℝ) else 0) := by
    unfold wQuad
    rw [if_pos (by omega : 1 ≤ u), if_pos hu2, if_pos hu2]
    by_cases h4 : 4 ≤ u
    · rw [if_pos (by omega : 3 ≤ u), if_pos h4, if_pos (by omega : 3 ≤ u)]
      have s1 : (m - 1).choose (u - 1) = (m - 2).choose (u - 1) + (m - 2).choose (u - 2) := by
        rw [show m - 1 = (m - 2) + 1 by omega, show u - 1 = (u - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have s2 : (m - 2).choose (u - 1) = (m - 3).choose (u - 1) + (m - 3).choose (u - 2) := by
        rw [show m - 2 = (m - 3) + 1 by omega, show u - 1 = (u - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have s3 : (m - 2).choose (u - 2) = (m - 3).choose (u - 2) + (m - 3).choose (u - 3) := by
        rw [show m - 2 = (m - 3) + 1 by omega, show u - 2 = (u - 3) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have s4 : (m - 3).choose (u - 1) = (m - 4).choose (u - 1) + (m - 4).choose (u - 2) := by
        rw [show m - 3 = (m - 4) + 1 by omega, show u - 1 = (u - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have s5 : (m - 3).choose (u - 2) = (m - 4).choose (u - 2) + (m - 4).choose (u - 3) := by
        rw [show m - 3 = (m - 4) + 1 by omega, show u - 2 = (u - 3) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have s6 : (m - 3).choose (u - 3) = (m - 4).choose (u - 3) + (m - 4).choose (u - 4) := by
        rw [show m - 3 = (m - 4) + 1 by omega, show u - 3 = (u - 4) + 1 by omega, Nat.choose_succ_succ, add_comm]
      have h1 : ((m - 1).choose (u - 1) : ℝ) = ((m - 2).choose (u - 1) : ℝ) + ((m - 2).choose (u - 2) : ℝ) := by exact_mod_cast s1
      have h2 : ((m - 2).choose (u - 1) : ℝ) = ((m - 3).choose (u - 1) : ℝ) + ((m - 3).choose (u - 2) : ℝ) := by exact_mod_cast s2
      have h3 : ((m - 2).choose (u - 2) : ℝ) = ((m - 3).choose (u - 2) : ℝ) + ((m - 3).choose (u - 3) : ℝ) := by exact_mod_cast s3
      have h4' : ((m - 3).choose (u - 1) : ℝ) = ((m - 4).choose (u - 1) : ℝ) + ((m - 4).choose (u - 2) : ℝ) := by exact_mod_cast s4
      have h5 : ((m - 3).choose (u - 2) : ℝ) = ((m - 4).choose (u - 2) : ℝ) + ((m - 4).choose (u - 3) : ℝ) := by exact_mod_cast s5
      have h6 : ((m - 3).choose (u - 3) : ℝ) = ((m - 4).choose (u - 3) : ℝ) + ((m - 4).choose (u - 4) : ℝ) := by exact_mod_cast s6
      linarith
    · by_cases h3 : u = 3
      · subst h3
        rw [if_pos (by decide : 3 ≤ 3), if_neg (by decide : ¬ (4 ≤ 3)), if_pos (by decide : 3 ≤ 3)]
        have s1 : (m - 1).choose 2 = (m - 2).choose 2 + (m - 2).choose 1 := by
          rw [show m - 1 = (m - 2) + 1 by omega, Nat.choose_succ_succ, add_comm]
        have s2 : (m - 2).choose 2 = (m - 3).choose 2 + (m - 3).choose 1 := by
          rw [show m - 2 = (m - 3) + 1 by omega, Nat.choose_succ_succ, add_comm]
        have s3 : (m - 2).choose 1 = (m - 3).choose 1 + 1 := by
          rw [show m - 2 = (m - 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_zero_right, add_comm]
        have s4 : (m - 3).choose 2 = (m - 4).choose 2 + (m - 4).choose 1 := by
          rw [show m - 3 = (m - 4) + 1 by omega, Nat.choose_succ_succ, add_comm]
        have s5 : (m - 3).choose 1 = (m - 4).choose 1 + 1 := by
          rw [show m - 3 = (m - 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_zero_right, add_comm]
        have h1 : ((m - 1).choose 2 : ℝ) = ((m - 2).choose 2 : ℝ) + ((m - 2).choose 1 : ℝ) := by exact_mod_cast s1
        have h2 : ((m - 2).choose 2 : ℝ) = ((m - 3).choose 2 : ℝ) + ((m - 3).choose 1 : ℝ) := by exact_mod_cast s2
        have h3 : ((m - 2).choose 1 : ℝ) = ((m - 3).choose 1 : ℝ) + 1 := by exact_mod_cast s3
        have h4' : ((m - 3).choose 2 : ℝ) = ((m - 4).choose 2 : ℝ) + ((m - 4).choose 1 : ℝ) := by exact_mod_cast s4
        have h5 : ((m - 3).choose 1 : ℝ) = ((m - 4).choose 1 : ℝ) + 1 := by exact_mod_cast s5
        have h04 : ((m - 1).choose 0 : ℝ) = 1 := by simp
        simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one] at h1 h2 h3 h4' h5 ⊢
        linarith
      · have hu_eq : u = 2 := by omega
        subst hu_eq
        rw [if_neg (by decide : ¬ (3 ≤ 2)), if_neg (by decide : ¬ (4 ≤ 2)), if_neg (by decide : ¬ (3 ≤ 2))]
        have s1 : (m - 1).choose 1 = (m - 2).choose 1 + 1 := by
          rw [show m - 1 = (m - 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_zero_right, add_comm]
        have s2 : (m - 2).choose 1 = (m - 3).choose 1 + 1 := by
          rw [show m - 2 = (m - 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_zero_right, add_comm]
        have s3 : (m - 3).choose 1 = (m - 4).choose 1 + 1 := by
          rw [show m - 3 = (m - 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_zero_right, add_comm]
        have h1 : ((m - 1).choose 1 : ℝ) = ((m - 2).choose 1 : ℝ) + 1 := by exact_mod_cast s1
        have h2 : ((m - 2).choose 1 : ℝ) = ((m - 3).choose 1 : ℝ) + 1 := by exact_mod_cast s2
        have h3 : ((m - 3).choose 1 : ℝ) = ((m - 4).choose 1 : ℝ) + 1 := by exact_mod_cast s3
        simp only [Nat.reduceSub, Nat.choose_zero_right, Nat.cast_one] at h1 h2 h3 ⊢
        linarith
  rw [hβ_eq, if_pos hu2]
  by_cases h3 : 3 ≤ u
  · rw [if_pos h3]
    have h1 : (m - 4).choose (u - 1) + (m - 4).choose (u - 3) ≤ (m - 1).choose (u - 1) := by
      have p1 : (m - 3).choose (u - 1) = (m - 4).choose (u - 2) + (m - 4).choose (u - 1) := by
        rw [show m - 3 = (m - 4) + 1 by omega, show u - 1 = (u - 2) + 1 by omega, Nat.choose_succ_succ]
      have p2 : (m - 3).choose (u - 2) = (m - 4).choose (u - 3) + (m - 4).choose (u - 2) := by
        rw [show m - 3 = (m - 4) + 1 by omega, show u - 2 = (u - 3) + 1 by omega, Nat.choose_succ_succ]
      have p3 : (m - 2).choose (u - 1) = (m - 3).choose (u - 2) + (m - 3).choose (u - 1) := by
        rw [show m - 2 = (m - 3) + 1 by omega, show u - 1 = (u - 2) + 1 by omega, Nat.choose_succ_succ]
      have p4 : (m - 2).choose (u - 1) ≤ (m - 1).choose (u - 1) :=
        Nat.choose_le_choose (u - 1) (by omega)
      omega
    have h1r : ((m - 4).choose (u - 1) : ℝ) + ((m - 4).choose (u - 3) : ℝ) ≤
        ((m - 1).choose (u - 1) : ℝ) := by exact_mod_cast h1
    linarith [Nat.cast_nonneg (α := ℝ) ((m - 4).choose (u - 2))]
  · rw [if_neg h3]
    have hle : (m - 4).choose (u - 1) ≤ (m - 1).choose (u - 1) :=
      Nat.choose_le_choose (u - 1) (by omega)
    linarith [show ((m - 4).choose (u - 1) : ℝ) ≤ ((m - 1).choose (u - 1) : ℝ) by exact_mod_cast hle,
      Nat.cast_nonneg (α := ℝ) ((m - 4).choose (u - 2))]

/-- **Exact 4-Tuple Zero-Sum Theorem (10-line miracle proof!)**:
For ANY `φ : Fin m → Fin m → Fin m → Fin m → ℝ` summing to `0` in each variable,
and ANY `5 ≤ m`, `2 ≤ u`, `u + 2 ≤ m`:
```
∑_{|U|=u} ∑_{a,b,c,d ∈ U} φ(a,b,c,d)
  = β₁ * ∑_a φ(a,a,a,a)
  + C(m-4, u-2) * (∑_{a≠b} φ(a,a,b,b) + ∑_{a≠b} φ(a,b,a,b) + ∑_{a≠b} φ(a,b,b,a))
```
with `0 ≤ β₁ ≤ C(m-1, u-1)`. -/
theorem sum_powersetCard_quad_zeroSum {m u : ℕ} (hm : 5 ≤ m) (hu2 : 2 ≤ u) (hum : u + 2 ≤ m)
    (φ : Fin m → Fin m → Fin m → Fin m → ℝ)
    (hz1 : ∀ b c d, ∑ a : Fin m, φ a b c d = 0)
    (hz2 : ∀ a c d, ∑ b : Fin m, φ a b c d = 0)
    (hz3 : ∀ a b d, ∑ c : Fin m, φ a b c d = 0)
    (hz4 : ∀ a b c, ∑ d : Fin m, φ a b c d = 0) :
    ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
        ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, φ a b c d =
      (wQuad m u 1 - 4 * wQuad m u 2 + 6 * wQuad m u 3 - 3 * wQuad m u 4) *
        (∑ a : Fin m, φ a a a a) +
      ((m - 4).choose (u - 2) : ℝ) *
        ((∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, φ a a b b) +
         (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, φ a b a b) +
         (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, φ a b b a)) := by
  have hswap :
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
          ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, φ a b c d =
      ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (((Finset.univ : Finset (Fin m)).powersetCard u).filter
          (fun U => ({a, b, c, d} : Finset (Fin m)) ⊆ U)).card * φ a b c d := by
    calc _ = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
              ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
                if ({a, b, c, d} : Finset (Fin m)) ⊆ U then φ a b c d else 0 :=
            Finset.sum_congr rfl fun U _ => by
              have hi : ∀ a b c d : Fin m,
                  (({a, b, c, d} : Finset (Fin m)) ⊆ U) ↔ (a ∈ U ∧ b ∈ U ∧ c ∈ U ∧ d ∈ U) := by
                intro a b c d; simp [Finset.insert_subset_iff]
              simp_rw [hi]
              calc ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, φ a b c d
                  = ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d : Fin m, if d ∈ U then φ a b c d else 0 :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                      Finset.sum_congr rfl fun c _ => by
                        rw [← Finset.sum_filter]; congr 1; ext d; simp
                _ = ∑ a ∈ U, ∑ b ∈ U, ∑ c : Fin m, ∑ d : Fin m,
                      if c ∈ U ∧ d ∈ U then φ a b c d else 0 :=
                    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
                      rw [show (∑ c ∈ U, ∑ d : Fin m, if d ∈ U then φ a b c d else 0) =
                          ∑ c : Fin m, if c ∈ U then (∑ d : Fin m, if d ∈ U then φ a b c d else 0) else 0 by
                        rw [← Finset.sum_filter]; congr 1; ext c; simp]
                      refine Finset.sum_congr rfl fun c _ => by by_cases hc : c ∈ U <;> simp [hc]
                _ = ∑ a ∈ U, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
                      if b ∈ U ∧ c ∈ U ∧ d ∈ U then φ a b c d else 0 :=
                    Finset.sum_congr rfl fun a _ => by
                      rw [show (∑ b ∈ U, ∑ c : Fin m, ∑ d : Fin m, if c ∈ U ∧ d ∈ U then φ a b c d else 0) =
                          ∑ b : Fin m, if b ∈ U then (∑ c : Fin m, ∑ d : Fin m, if c ∈ U ∧ d ∈ U then φ a b c d else 0) else 0 by
                        rw [← Finset.sum_filter]; congr 1; ext b; simp]
                      refine Finset.sum_congr rfl fun b _ => by by_cases hb : b ∈ U <;> simp [hb]
                _ = _ := by
                    rw [show (∑ a ∈ U, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, if b ∈ U ∧ c ∈ U ∧ d ∈ U then φ a b c d else 0) =
                        ∑ a : Fin m, if a ∈ U then (∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, if b ∈ U ∧ c ∈ U ∧ d ∈ U then φ a b c d else 0) else 0 by
                      rw [← Finset.sum_filter]; congr 1; ext a; simp]
                    refine Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ U <;> simp [ha]
      _ = ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
            ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
              if ({a, b, c, d} : Finset (Fin m)) ⊆ U then φ a b c d else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  set w1 := wQuad m u 1; set w2 := wQuad m u 2; set w3 := wQuad m u 3; set w4 := wQuad m u 4
  have hrhs : ∀ a b c d : Fin m,
      (((Finset.univ : Finset (Fin m)).powersetCard u).filter
        (fun U => ({a, b, c, d} : Finset (Fin m)) ⊆ U)).card * φ a b c d =
      w4 * φ a b c d
      + (w3 - w4) * ((if a = b then φ a b c d else 0) + (if a = c then φ a b c d else 0)
          + (if a = d then φ a b c d else 0) + (if b = c then φ a b c d else 0)
          + (if b = d then φ a b c d else 0) + (if c = d then φ a b c d else 0))
      + (w2 - 2 * w3 + w4) * ((if a = b ∧ c = d then φ a b c d else 0)
          + (if a = c ∧ b = d then φ a b c d else 0) + (if a = d ∧ b = c then φ a b c d else 0))
      + (w2 - 3 * w3 + 2 * w4) * ((if a = b ∧ b = c then φ a b c d else 0)
          + (if a = b ∧ b = d then φ a b c d else 0) + (if a = c ∧ c = d then φ a b c d else 0)
          + (if b = c ∧ c = d then φ a b c d else 0))
      + (w1 - 7 * w2 + 12 * w3 - 6 * w4) * (if a = b ∧ b = c ∧ c = d then φ a b c d else 0) := by
    intro a b c d
    rw [← wQuad_match_eq, wQuad_decomp w1 w2 w3 w4 a b c d]
    have hite : ∀ P : Prop, ∀ [Decidable P], (if P then (1 : ℝ) else 0) * φ a b c d =
        if P then φ a b c d else 0 := fun P _ => by by_cases h : P <;> simp [h]
    simp only [add_mul, mul_assoc, hite]
  simp_rw [hrhs]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  -- All single, pair, and triple terms vanish by zero-sum!
  have h0 : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, φ a b c d = 0 := by simp [hz4]
  have hp_ab : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b then φ a b c d else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => by by_cases h : a = b <;> simp [h, hz4]
  have hp_ac : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = c then φ a b c d else 0) = 0 :=
    Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun c _ => by by_cases h : a = c <;> simp [h, hz4]
  have hp_ad : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = d then φ a b c d else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    calc ∑ c : Fin m, ∑ d : Fin m, (if a = d then φ a b c d else 0)
        = ∑ c : Fin m, φ a b c a := by simp
      _ = 0 := hz3 a b a
  have hp_bc : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if b = c then φ a b c d else 0) = 0 := by simp [hz4]
  have hp_bd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if b = d then φ a b c d else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    calc ∑ c : Fin m, ∑ d : Fin m, (if b = d then φ a b c d else 0)
        = ∑ c : Fin m, φ a b c b := by simp
      _ = 0 := hz3 a b b
  have hp_cd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if c = d then φ a b c d else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    calc ∑ a : Fin m, ∑ c : Fin m, ∑ d : Fin m, (if c = d then φ a b c d else 0)
        = ∑ c : Fin m, ∑ a : Fin m, φ a b c c := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp
      _ = 0 := Finset.sum_eq_zero fun c _ => hz1 b c c
  have ht_abc : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b ∧ b = c then φ a b c d else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ∀ b c : Fin m, (∑ d : Fin m, if a = b ∧ b = c then φ a b c d else 0) = 0 :=
      fun b c => by by_cases h : a = b ∧ b = c <;> simp [h, hz4]
    simp [this]
  have ht_abd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b ∧ b = d then φ a b c d else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h : a = b
    · subst h; simpa using hz3 a a a
    · simp [h]
  have ht_acd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = c ∧ c = d then φ a b c d else 0) = 0 := by
    refine Finset.sum_eq_zero fun a _ => ?_
    have : ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, (if a = c ∧ c = d then φ a b c d else 0) =
        ∑ b : Fin m, φ a b a a := Finset.sum_congr rfl fun b _ => by
      calc ∑ c : Fin m, ∑ d : Fin m, (if a = c ∧ c = d then φ a b c d else 0)
          = ∑ c : Fin m, (if a = c then φ a b c c else 0) :=
            Finset.sum_congr rfl fun c _ => by by_cases h : a = c <;> simp [h]
        _ = φ a b a a := by simp
    rw [this]; exact hz2 a a a
  have ht_bcd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if b = c ∧ c = d then φ a b c d else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    have : ∑ a : Fin m, ∑ c : Fin m, ∑ d : Fin m, (if b = c ∧ c = d then φ a b c d else 0) =
        ∑ a : Fin m, φ a b b b := Finset.sum_congr rfl fun a _ => by
      calc ∑ c : Fin m, ∑ d : Fin m, (if b = c ∧ c = d then φ a b c d else 0)
          = ∑ c : Fin m, (if b = c then φ a b c c else 0) :=
            Finset.sum_congr rfl fun c _ => by by_cases h : b = c <;> simp [h]
        _ = φ a b b b := by simp
    rw [this]; exact hz1 b b b
  -- Surviving (2,2) and (4) terms!
  have hd_ab_cd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b ∧ c = d then φ a b c d else 0) =
      (∑ a : Fin m, φ a a a a) + ∑ a : Fin m, ∑ c ∈ Finset.univ.erase a, φ a a c c := by
    have : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (if a = b ∧ c = d then φ a b c d else 0) = ∑ c : Fin m, φ a a c c := fun a => by
      have : ∀ b : Fin m, ∑ c : Fin m, ∑ d : Fin m, (if a = b ∧ c = d then φ a b c d else 0) =
          if a = b then ∑ c : Fin m, φ a b c c else 0 := fun b => by
        by_cases h : a = b <;> simp [h]
      simp_rw [this]; simp
    simp_rw [this]
    calc ∑ a : Fin m, ∑ c : Fin m, φ a a c c
        = ∑ a : Fin m, (φ a a a a + ∑ c ∈ Finset.univ.erase a, φ a a c c) :=
          Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      _ = _ := Finset.sum_add_distrib
  have hd_ac_bd : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = c ∧ b = d then φ a b c d else 0) =
      (∑ a : Fin m, φ a a a a) + ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, φ a b a b := by
    have : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (if a = c ∧ b = d then φ a b c d else 0) = ∑ b : Fin m, φ a b a b := fun a =>
      Finset.sum_congr rfl fun b _ => by
        calc ∑ c : Fin m, ∑ d : Fin m, (if a = c ∧ b = d then φ a b c d else 0)
            = ∑ c : Fin m, (if a = c then φ a b c b else 0) :=
              Finset.sum_congr rfl fun c _ => by by_cases h : a = c <;> simp [h]
          _ = φ a b a b := by simp
    simp_rw [this]
    calc ∑ a : Fin m, ∑ b : Fin m, φ a b a b
        = ∑ a : Fin m, (φ a a a a + ∑ b ∈ Finset.univ.erase a, φ a b a b) :=
          Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      _ = _ := Finset.sum_add_distrib
  have hd_ad_bc : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = d ∧ b = c then φ a b c d else 0) =
      (∑ a : Fin m, φ a a a a) + ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, φ a b b a := by
    have : ∀ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
        (if a = d ∧ b = c then φ a b c d else 0) = ∑ b : Fin m, φ a b b a := fun a =>
      Finset.sum_congr rfl fun b _ => by
        calc ∑ c : Fin m, ∑ d : Fin m, (if a = d ∧ b = c then φ a b c d else 0)
            = ∑ c : Fin m, (if b = c then φ a b c a else 0) :=
              Finset.sum_congr rfl fun c _ => by by_cases h : b = c <;> simp [h]
          _ = φ a b b a := by simp
    simp_rw [this]
    calc ∑ a : Fin m, ∑ b : Fin m, φ a b b a
        = ∑ a : Fin m, (φ a a a a + ∑ b ∈ Finset.univ.erase a, φ a b b a) :=
          Finset.sum_congr rfl fun a _ => (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
      _ = _ := Finset.sum_add_distrib
  have h4_eq : ∑ a : Fin m, ∑ b : Fin m, ∑ c : Fin m, ∑ d : Fin m,
      (if a = b ∧ b = c ∧ c = d then φ a b c d else 0) = ∑ a : Fin m, φ a a a a :=
    Finset.sum_congr rfl fun a _ => by
      have hb_eq : ∀ b : Fin m,
          ∑ c : Fin m, ∑ d : Fin m, (if a = b ∧ b = c ∧ c = d then φ a b c d else 0) =
          if a = b then φ a b b b else 0 := by
        intro b; by_cases hab : a = b
        · rw [if_pos hab]; subst hab
          calc ∑ c : Fin m, ∑ d : Fin m, (if a = a ∧ a = c ∧ c = d then φ a a c d else 0)
              = ∑ c : Fin m, (if a = c then φ a a c c else 0) :=
                Finset.sum_congr rfl fun c _ => by
                  by_cases h : a = c
                  · rw [if_pos h]; subst h
                    simp [true_and]
                  · rw [if_neg h]
                    exact Finset.sum_eq_zero fun d _ => by simp [h]
            _ = φ a a a a := by
                rw [Finset.sum_ite_eq Finset.univ a (fun c => φ a a c c), if_pos (Finset.mem_univ a)]
        · rw [if_neg hab]
          exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [hab]
      simp_rw [hb_eq]
      rw [Finset.sum_ite_eq Finset.univ a (fun b => φ a b b b), if_pos (Finset.mem_univ a)]
  rw [h0, hp_ab, hp_ac, hp_ad, hp_bc, hp_bd, hp_cd, ht_abc, ht_abd, ht_acd, ht_bcd,
    hd_ab_cd, hd_ac_bd, hd_ad_bc, h4_eq, ← wQuad_2_diff_eq (by omega) hu2 hum]
  ring

lemma sum_powersetCard_pair_eq {m u : ℕ} (h2 : 2 ≤ u) (f : Fin m → Fin m → ℝ) :
    ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u, ∑ a ∈ U, ∑ b ∈ U, f a b =
      ((m - 1).choose (u - 1) : ℝ) * ∑ a : Fin m, f a a +
      ((m - 2).choose (u - 2) : ℝ) * ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, f a b := by
  have hswap : ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u, ∑ a ∈ U, ∑ b ∈ U, f a b =
      ∑ a : Fin m, ∑ b : Fin m,
        (((Finset.univ : Finset (Fin m)).powersetCard u).filter
          (fun U => ({a, b} : Finset (Fin m)) ⊆ U)).card * f a b := by
    calc _ = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
              ∑ a : Fin m, ∑ b : Fin m, if ({a, b} : Finset (Fin m)) ⊆ U then f a b else 0 :=
            Finset.sum_congr rfl fun U _ => by
              have hi : ∀ a b : Fin m, (({a, b} : Finset (Fin m)) ⊆ U) ↔ (a ∈ U ∧ b ∈ U) :=
                fun a b => by simp [Finset.insert_subset_iff]
              simp_rw [hi]
              calc ∑ a ∈ U, ∑ b ∈ U, f a b
                  = ∑ a ∈ U, ∑ b : Fin m, if b ∈ U then f a b else 0 :=
                    Finset.sum_congr rfl fun a _ => by
                      rw [← Finset.sum_filter]; congr 1; ext b; simp
                _ = ∑ a : Fin m, if a ∈ U then (∑ b : Fin m, if b ∈ U then f a b else 0) else 0 := by
                    rw [← Finset.sum_filter]; congr 1; ext a; simp
                _ = _ := Finset.sum_congr rfl fun a _ => by by_cases ha : a ∈ U <;> simp [ha]
      _ = ∑ a : Fin m, ∑ b : Fin m,
            ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u,
              if ({a, b} : Finset (Fin m)) ⊆ U then f a b else 0 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap]
  have hsplit : ∀ a : Fin m, ∑ b : Fin m,
        (((Finset.univ : Finset (Fin m)).powersetCard u).filter
          (fun U => ({a, b} : Finset (Fin m)) ⊆ U)).card * f a b =
      ((m - 1).choose (u - 1) : ℝ) * f a a +
      ((m - 2).choose (u - 2) : ℝ) * ∑ b ∈ Finset.univ.erase a, f a b := by
    intro a; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    · have hcard := card_powersetCard_superset ({a} : Finset (Fin m)) (u := u) (by simp; omega)
      simp only [Finset.card_singleton, Fintype.card_fin] at hcard
      rw [Finset.pair_eq_singleton, hcard]
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => ?_
      have hc : ({a, b} : Finset (Fin m)).card = 2 :=
        Finset.card_pair (Finset.mem_erase.mp hb).1.symm
      have hcard := card_powersetCard_superset ({a, b} : Finset (Fin m)) (u := u) (by omega)
      simp only [hc, Fintype.card_fin] at hcard
      rw [hcard]
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **Exact 2nd-Moment Hypergeometric Identity** for any zero-sum `Y : Fin m → Mat n`. -/
theorem sum_powersetCard_tr2 {n m u : ℕ} (hm : 2 ≤ m) (hu2 : 2 ≤ u) (_hum : u ≤ m - 1)
    (Y : Fin m → Mat n) (hsum : mSum Finset.univ Y = mZero n) :
    ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u, mFrob2 (mSum U Y) =
      ((m - 2).choose (u - 1) : ℝ) * ∑ a : Fin m, mFrob2 (Y a) := by
  have hsum_eq := sum_powersetCard_pair_eq hu2 (fun a b => mInner (Y a) (Y b))
  have h1_rew : ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u, mFrob2 (mSum U Y) =
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u, ∑ a ∈ U, ∑ b ∈ U, mInner (Y a) (Y b) :=
    Finset.sum_congr rfl fun U _ => mFrob2_mSum_eq U Y
  rw [h1_rew, hsum_eq]
  have hoff : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) =
      -∑ a : Fin m, mFrob2 (Y a) := by
    have hsplit : ∀ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) = -mFrob2 (Y a) := by
      intro a
      have := Finset.add_sum_erase Finset.univ (fun b => mInner (Y a) (Y b)) (Finset.mem_univ a)
      have hz : ∑ b : Fin m, mInner (Y a) (Y b) = 0 := by
        rw [← mInner_sum_right, hsum]; simp [mInner, mZero]
      rw [hz, ← mFrob2_eq_mInner_self] at this; linarith
    simp_rw [hsplit, Finset.sum_neg_distrib]
  simp_rw [← mFrob2_eq_mInner_self]; rw [hoff]
  have hpascal : ((m - 1).choose (u - 1) : ℝ) =
      ((m - 2).choose (u - 1) : ℝ) + ((m - 2).choose (u - 2) : ℝ) := by
    exact_mod_cast (by
      rw [show m - 1 = (m - 2) + 1 by omega, show u - 1 = (u - 2) + 1 by omega,
        Nat.choose_succ_succ, add_comm] :
      (m - 1).choose (u - 1) = (m - 2).choose (u - 1) + (m - 2).choose (u - 2))
  rw [hpascal]; ring

private lemma mTr_quad_zero_sum_eq {n m : ℕ} (Y : Fin m → Mat n)
    (hsum : mSum Finset.univ Y = mZero n) :
    let φ : Fin m → Fin m → Fin m → Fin m → ℝ :=
      fun a b c d => mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d)))
    (∀ b c d, ∑ a : Fin m, φ a b c d = 0) ∧
    (∀ a c d, ∑ b : Fin m, φ a b c d = 0) ∧
    (∀ a b d, ∑ c : Fin m, φ a b c d = 0) ∧
    (∀ a b c, ∑ d : Fin m, φ a b c d = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c d; change ∑ a, mTr _ = 0
    rw [← mTr_mSum, ← mSum_mMul, ← mSum_mMul, hsum, mZero_mMul, mZero_mMul, mTr_mZero]
  · intro a c d; change ∑ b, mTr _ = 0
    rw [← mTr_mSum, ← mSum_mMul, ← mMul_mSum, hsum, mMul_mZero, mZero_mMul, mTr_mZero]
  · intro a b d; change ∑ c, mTr _ = 0
    rw [← mTr_mSum, ← mMul_mSum, ← mSum_mMul, hsum, mZero_mMul, mMul_mZero, mTr_mZero]
  · intro a b c; change ∑ d, mTr _ = 0
    rw [← mTr_mSum, ← mMul_mSum, ← mMul_mSum, hsum, mMul_mZero, mMul_mZero, mTr_mZero]

private lemma mFrob2_sq_zero_sum_eq {n m : ℕ} (Y : Fin m → Mat n)
    (hsum : mSum Finset.univ Y = mZero n) :
    let φ : Fin m → Fin m → Fin m → Fin m → ℝ :=
      fun a b c d => mInner (Y a) (Y b) * mInner (Y c) (Y d)
    (∀ b c d, ∑ a : Fin m, φ a b c d = 0) ∧
    (∀ a c d, ∑ b : Fin m, φ a b c d = 0) ∧
    (∀ a b d, ∑ c : Fin m, φ a b c d = 0) ∧
    (∀ a b c, ∑ d : Fin m, φ a b c d = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b c d; change ∑ a : Fin m, mInner (Y a) (Y b) * mInner (Y c) (Y d) = 0
    rw [← Finset.sum_mul, ← mInner_sum_left, hsum]; simp [mInner, mZero]
  · intro a c d; change ∑ b : Fin m, mInner (Y a) (Y b) * mInner (Y c) (Y d) = 0
    rw [← Finset.sum_mul, ← mInner_sum_right, hsum]; simp [mInner, mZero]
  · intro a b d; change ∑ c : Fin m, mInner (Y a) (Y b) * mInner (Y c) (Y d) = 0
    rw [← Finset.mul_sum, ← mInner_sum_left, hsum]; simp [mInner, mZero]
  · intro a b c; change ∑ d : Fin m, mInner (Y a) (Y b) * mInner (Y c) (Y d) = 0
    rw [← Finset.mul_sum, ← mInner_sum_right, hsum]; simp [mInner, mZero]

/-- Explicit upper bounds on `avg_U mFrob2 (S_U)`, `avg_U mTr (Z_U⁴)`, `avg_U (mFrob2 Z_U)²`
for ALL balanced `m`-colorings and ALL `t ≥ 1` (`5 ≤ m`, `2 ≤ u`, `u + 2 ≤ m`). -/
theorem avg_moments_le {n m t u : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hm : 5 ≤ m) (ht : 0 < t) (hu2 : 2 ≤ u) (hum : u + 2 ≤ m) :
    let powU := (Finset.univ : Finset (Fin m)).powersetCard u
    let Cmu : ℝ := (m.choose u : ℝ)
    let p1 : ℝ := (u : ℝ) / (m : ℝ)
    let p2 : ℝ := ((u : ℝ) * ((u : ℝ) - 1) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
    (∑ U ∈ powU, mFrob2 (mSum U (X_mat c))) / (Cmu * (u : ℝ) ^ 2) ≤
      ((m : ℝ) - (u : ℝ)) * (m : ℝ) / ((u : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) ∧
    (∑ U ∈ powU, mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
        (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) / Cmu ≤
      (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2 ∧
    (∑ U ∈ powU, (mFrob2 (mSum U (Y_mat c))) ^ 2) / Cmu ≤
      p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) := by
  let Y := Y_mat c
  let powU := (Finset.univ : Finset (Fin m)).powersetCard u
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  have hYsum : mSum Finset.univ Y = mZero n := sum_Y_mat c hn hm_pos ht
  have hCmu_pos : (0 : ℝ) < (m.choose u : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : u ≤ m)
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  have hm_r : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hratio1 : ((m - 1).choose (u - 1) : ℝ) / (m.choose u : ℝ) = (u : ℝ) / (m : ℝ) := by
    have hmul : m * (m - 1).choose (u - 1) = u * m.choose u := by
      have := Nat.add_one_mul_choose_eq (m - 1) (u - 1)
      rw [show m - 1 + 1 = m by omega, show u - 1 + 1 = u by omega] at this
      linarith
    have hmul_r : (m : ℝ) * ((m - 1).choose (u - 1) : ℝ) = (u : ℝ) * (m.choose u : ℝ) := by
      exact_mod_cast hmul
    field_simp [hCmu_pos.ne', (show (m : ℝ) ≠ 0 by linarith)]; linarith
  have hratio_c2 : ((m - 2).choose (u - 1) : ℝ) / (m.choose u : ℝ) =
      (u : ℝ) * ((m : ℝ) - (u : ℝ)) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    have h1 : (m - 2).choose (u - 1) * (m - 1) = (m - 1).choose (u - 1) * (m - u) := by
      have := Nat.choose_mul_succ_eq (m - 2) (u - 1)
      rw [show m - 2 + 1 = m - 1 by omega, show m - 1 - (u - 1) = m - u by omega] at this
      exact this
    have h1r : ((m : ℝ) - 1) * ((m - 2).choose (u - 1) : ℝ) =
        ((m : ℝ) - (u : ℝ)) * ((m - 1).choose (u - 1) : ℝ) := by
      have hm_nat : (((m - 2).choose (u - 1) * (m - 1) : ℕ) : ℝ) =
          (((m - 1).choose (u - 1) * (m - u) : ℕ) : ℝ) := by exact_mod_cast h1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : u ≤ m), Nat.cast_one] at hm_nat
      linarith
    have hne1 : (m : ℝ) - 1 ≠ 0 := by linarith
    have hne0 : (m : ℝ) ≠ 0 := by linarith
    calc ((m - 2).choose (u - 1) : ℝ) / (m.choose u : ℝ)
        = ((m : ℝ) - (u : ℝ)) / ((m : ℝ) - 1) *
            (((m - 1).choose (u - 1) : ℝ) / (m.choose u : ℝ)) := by
          field_simp [hne1, hCmu_pos.ne']; linarith
      _ = _ := by rw [hratio1]; field_simp [hne1, hne0]
  have hratio_p2 : ((m - 4).choose (u - 2) : ℝ) / (m.choose u : ℝ) =
      ((u : ℝ) * ((u : ℝ) - 1) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1)) /
        ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3)) := by
    have c1 : (m - 1).choose (u - 1) * m = m.choose u * u := by
      have := Nat.add_one_mul_choose_eq (m - 1) (u - 1)
      rw [show m - 1 + 1 = m by omega, show u - 1 + 1 = u by omega] at this
      linarith
    have c2 : (m - 2).choose (u - 2) * (m - 1) = (m - 1).choose (u - 1) * (u - 1) := by
      have := Nat.add_one_mul_choose_eq (m - 2) (u - 2)
      rw [show m - 2 + 1 = m - 1 by omega, show u - 2 + 1 = u - 1 by omega] at this
      linarith
    have d1 : (m - 3).choose (u - 2) * (m - 2) = (m - 2).choose (u - 2) * (m - u) := by
      have := Nat.choose_mul_succ_eq (m - 3) (u - 2)
      rw [show m - 3 + 1 = m - 2 by omega, show m - 2 - (u - 2) = m - u by omega] at this
      exact this
    have d2 : (m - 4).choose (u - 2) * (m - 3) = (m - 3).choose (u - 2) * (m - u - 1) := by
      have := Nat.choose_mul_succ_eq (m - 4) (u - 2)
      rw [show m - 4 + 1 = m - 3 by omega, show m - 3 - (u - 2) = m - u - 1 by omega] at this
      exact this
    have hc1r : ((m - 1).choose (u - 1) : ℝ) * (m : ℝ) = (m.choose u : ℝ) * (u : ℝ) := by
      exact_mod_cast c1
    have hc2r : ((m - 2).choose (u - 2) : ℝ) * ((m : ℝ) - 1) =
        ((m - 1).choose (u - 1) : ℝ) * ((u : ℝ) - 1) := by
      have h : (((m - 2).choose (u - 2) * (m - 1) : ℕ) : ℝ) =
          (((m - 1).choose (u - 1) * (u - 1) : ℕ) : ℝ) := by exact_mod_cast c2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_one] at h; exact h
    have hd1r : ((m - 3).choose (u - 2) : ℝ) * ((m : ℝ) - 2) =
        ((m - 2).choose (u - 2) : ℝ) * ((m : ℝ) - (u : ℝ)) := by
      have h : (((m - 3).choose (u - 2) * (m - 2) : ℕ) : ℝ) =
          (((m - 2).choose (u - 2) * (m - u) : ℕ) : ℝ) := by exact_mod_cast d1
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ m),
        Nat.cast_sub (by omega : u ≤ m)] at h; simpa using h
    have hd2r : ((m - 4).choose (u - 2) : ℝ) * ((m : ℝ) - 3) =
        ((m - 3).choose (u - 2) : ℝ) * ((m : ℝ) - (u : ℝ) - 1) := by
      have h : (((m - 4).choose (u - 2) * (m - 3) : ℕ) : ℝ) =
          (((m - 3).choose (u - 2) * (m - u - 1) : ℕ) : ℝ) := by exact_mod_cast d2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 3 ≤ m),
        Nat.cast_sub (by omega : 1 ≤ m - u), Nat.cast_sub (by omega : u ≤ m), Nat.cast_one] at h
      simpa using h
    have hstep_r : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) *
        ((m - 4).choose (u - 2) : ℝ) =
        (u : ℝ) * ((u : ℝ) - 1) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1) * (m.choose u : ℝ) := by
      calc (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) * ((m - 4).choose (u - 2) : ℝ)
          = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) *
              (((m - 4).choose (u - 2) : ℝ) * ((m : ℝ) - 3)) := by ring
        _ = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - (u : ℝ) - 1) *
              (((m - 3).choose (u - 2) : ℝ) * ((m : ℝ) - 2)) := by rw [hd2r]; ring
        _ = (m : ℝ) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1) *
              (((m - 2).choose (u - 2) : ℝ) * ((m : ℝ) - 1)) := by rw [hd1r]; ring
        _ = ((u : ℝ) - 1) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1) *
              (((m - 1).choose (u - 1) : ℝ) * (m : ℝ)) := by rw [hc2r]; ring
        _ = _ := by rw [hc1r]; ring
    have hne : (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) ≠ 0 := by
      have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by linarith
      have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by linarith
      have hm3 : (0 : ℝ) < (m : ℝ) - 3 := by linarith
      positivity
    rw [div_eq_div_iff hCmu_pos.ne' hne]
    calc ((m - 4).choose (u - 2) : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
        = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3) *
            ((m - 4).choose (u - 2) : ℝ) := by ring
      _ = (u : ℝ) * ((u : ℝ) - 1) * ((m : ℝ) - (u : ℝ)) * ((m : ℝ) - (u : ℝ) - 1) *
            (m.choose u : ℝ) := hstep_r
  have hβ_bd := wQuad_beta1_le (m := m) (u := u) hm hu2 hum
  have hY_f2 : ∀ a : Fin m, mFrob2 (Y a) ≤ (m : ℝ) :=
    fun a => mFrob2_Y_mat_le c hn hm_pos ht a
  refine ⟨?_, ?_, ?_⟩
  · -- (1) avg_U ||S_U||_F² using exact identity E[||S_U||_F²] = E[||Z_U||_F²]/u² + 1/(mt)!
    have hsum_X : ∑ U ∈ powU, mFrob2 (mSum U (X_mat c)) =
        (∑ U ∈ powU, mFrob2 (mSum U Y)) +
          (m.choose u : ℝ) * ((u : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) := by
      have hterm : ∀ U ∈ powU, mFrob2 (mSum U (X_mat c)) =
          mFrob2 (mSum U Y) - 2 * ((u : ℝ) / ((m : ℝ) * (t : ℝ))) * mTr (mSum U Y) +
          (u : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by
        intro U hU
        have hUc : U.card = u := (Finset.mem_powersetCard.mp hU).2
        have heq : mSum U (X_mat c) =
            mAdd (mSum U Y) (mSmul (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) := by
          funext i j
          simp only [mSum, mAdd, mSmul, Y, Y_mat, Finset.sum_add_distrib, Finset.sum_const,
            hUc, nsmul_eq_mul]
          ring
        rw [heq, mFrob2_mAdd_eq, mFrob2_mSmul, mFrob2_projPi hn_pos]
        have hin : mInner (mSum U Y) (mSmul (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) =
            (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) * mTr (mSum U Y) := by
          rw [mInner_smul_right, mInner_eq_mTr_mTrans_mMul, mTrans_mSum,
            show mSum U (fun a => mTrans (Y a)) = mSum U Y from
              by funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (mTrans_Y_mat c a) i) j,
            mSum_mMul]
          congr 1; rw [mTr_mSum, mTr_mSum]
          refine Finset.sum_congr rfl fun a _ => ?_
          have hYp : mMul (Y a) (projPi n) = Y a := by
            simp only [Y, Y_mat, mAdd_mMul, mSmul_mMul, X_mat_mMul_projPi c hn_pos a,
              mMul_projPi_self hn_pos]
          rw [hYp]
        rw [hin, show (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 by exact_mod_cast hn]
        have hm_ne : (m : ℝ) ≠ 0 := by linarith
        have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
        field_simp [hm_ne, ht_ne]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum]
      have htr_zero : ∑ U ∈ powU, mTr (mSum U Y) = 0 := by
        simp_rw [mTr_mSum]
        calc ∑ U ∈ powU, ∑ a ∈ U, mTr (Y a)
            = ∑ a : Fin m, ∑ U ∈ powU, if a ∈ U then mTr (Y a) else 0 := by
              calc _ = ∑ U ∈ powU, ∑ a : Fin m, if a ∈ U then mTr (Y a) else 0 :=
                      Finset.sum_congr rfl fun U _ => by
                        rw [← Finset.sum_filter]; congr 1; ext a; simp
                _ = _ := Finset.sum_comm
          _ = ∑ a : Fin m, ((m - 1).choose (u - 1) : ℝ) * mTr (Y a) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              congr 2
              have hcs := card_powersetCard_superset ({a} : Finset (Fin m)) (u := u) (by simp; omega)
              simp only [Finset.card_singleton, Fintype.card_fin] at hcs
              have heq_f : powU.filter (fun U => a ∈ U) =
                  ((Finset.univ : Finset (Fin m)).powersetCard u).filter (fun U => {a} ⊆ U) := by
                ext U; simp [powU]
              rw [heq_f, hcs]
          _ = ((m - 1).choose (u - 1) : ℝ) * mTr (mSum Finset.univ Y) := by
              rw [← Finset.mul_sum, mTr_mSum]
          _ = 0 := by rw [hYsum, mTr_mZero, mul_zero]
      rw [htr_zero, mul_zero, sub_zero]
    rw [hsum_X, sum_powersetCard_tr2 (by omega) hu2 (by omega) Y hYsum]
    have hsumY_le : ∑ a : Fin m, mFrob2 (Y a) ≤ (m : ℝ) ^ 2 := by
      calc ∑ a : Fin m, mFrob2 (Y a) ≤ ∑ _a : Fin m, (m : ℝ) := Finset.sum_le_sum fun a _ => hY_f2 a
        _ = (m : ℝ) ^ 2 := by simp [sq]
    have ht_inv : 1 / ((m : ℝ) * (t : ℝ)) ≤ 1 / (m : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith)
        (by nlinarith [show (1 : ℝ) ≤ t by exact_mod_cast ht])
    calc (((m - 2).choose (u - 1) : ℝ) * ∑ a : Fin m, mFrob2 (Y a) +
            (m.choose u : ℝ) * ((u : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)))) /
            ((m.choose u : ℝ) * (u : ℝ) ^ 2)
        = (((m - 2).choose (u - 1) : ℝ) / (m.choose u : ℝ)) *
            (∑ a : Fin m, mFrob2 (Y a)) / (u : ℝ) ^ 2 + 1 / ((m : ℝ) * (t : ℝ)) := by
          field_simp [hCmu_pos.ne', hu_pos.ne']
      _ ≤ (((m - 2).choose (u - 1) : ℝ) / (m.choose u : ℝ)) * (m : ℝ) ^ 2 / (u : ℝ) ^ 2 +
            1 / (m : ℝ) := by
          gcongr
      _ = _ := by rw [hratio_c2]; field_simp [hu_pos.ne', (show (m : ℝ) ≠ 0 by linarith),
            (show (m : ℝ) - 1 ≠ 0 by linarith)]
  · -- (2) avg_U Tr(Z_U^4)
    have hz := mTr_quad_zero_sum_eq Y hYsum
    have hrew : ∀ U ∈ powU,
        mTr (mMul (mMul (mSum U Y) (mSum U Y)) (mMul (mSum U Y) (mSum U Y))) =
        ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U,
          mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) := by
      intro U _
      simp only [mSum_mMul, mMul_mSum, mTr_mSum]
      calc ∑ d ∈ U, ∑ c ∈ U, ∑ b ∈ U, ∑ a ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d)))
          = ∑ d ∈ U, ∑ c ∈ U, ∑ a ∈ U, ∑ b ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d ∈ U, ∑ a ∈ U, ∑ c ∈ U, ∑ b ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ U, ∑ d ∈ U, ∑ c ∈ U, ∑ b ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_comm
        _ = ∑ a ∈ U, ∑ d ∈ U, ∑ b ∈ U, ∑ c ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ U, ∑ b ∈ U, ∑ d ∈ U, ∑ c ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y c) (Y d))) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hrew]
    rw [sum_powersetCard_quad_zeroSum hm hu2 hum _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hA1 : ∑ a : Fin m, mTr (mMul (mMul (Y a) (Y a)) (mMul (Y a) (Y a))) ≤
        (m : ℝ) ^ 2 * (1 + 1 / (m : ℝ)) ^ 2 := by
      calc _ ≤ ∑ a : Fin m, (1 + 1 / (m : ℝ)) ^ 2 * (m : ℝ) := Finset.sum_le_sum fun a _ => by
              rw [tr_Y_aabb_eq_frob2 c a a]
              exact (mFrob2_Y_mat_mul_le c hn hm_pos ht a (Y a)).trans
                (mul_le_mul_of_nonneg_left (hY_f2 a) (sq_nonneg _))
        _ = _ := by simp; ring
    have hA2a : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        mTr (mMul (mMul (Y a) (Y a)) (mMul (Y b) (Y b))) ≤
        (m : ℝ) ^ 2 * ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2 := by
      calc _ ≤ ∑ a : Fin m, ∑ _b ∈ Finset.univ.erase a, (1 + 1 / (m : ℝ)) ^ 2 * (m : ℝ) :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [tr_Y_aabb_eq_frob2 c a b]
              exact (mFrob2_Y_mat_mul_le c hn hm_pos ht a (Y b)).trans
                (mul_le_mul_of_nonneg_left (hY_f2 b) (sq_nonneg _))
        _ = (m : ℝ) * (((m : ℝ) - 1) * ((1 + 1 / (m : ℝ)) ^ 2 * (m : ℝ))) := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
              Nat.cast_one]
        _ = _ := by ring
    have hA2b : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        mTr (mMul (mMul (Y a) (Y b)) (mMul (Y a) (Y b))) ≤
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
          mTr (mMul (mMul (Y a) (Y a)) (mMul (Y b) (Y b))) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => tr_Y_abab_le_aabb c a b
    have hA2a' : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
        mTr (mMul (mMul (Y a) (Y b)) (mMul (Y b) (Y a))) =
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a,
          mTr (mMul (mMul (Y a) (Y a)) (mMul (Y b) (Y b))) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
        rw [mMul_assoc, mTr_mMul_comm, ← mMul_assoc, mMul_assoc, mTr_mMul_comm]
    have hA1_nn : 0 ≤ ∑ a : Fin m, mTr (mMul (mMul (Y a) (Y a)) (mMul (Y a) (Y a))) :=
      Finset.sum_nonneg fun a _ => by rw [tr_Y_aabb_eq_frob2]; exact mFrob2_nonneg _
    rw [hA2a']
    have hnum_ub : (wQuad m u 1 - 4 * wQuad m u 2 + 6 * wQuad m u 3 - 3 * wQuad m u 4) *
          (∑ a : Fin m, mTr (mMul (mMul (Y a) (Y a)) (mMul (Y a) (Y a)))) +
        ((m - 4).choose (u - 2) : ℝ) *
          ((∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mTr (mMul (mMul (Y a) (Y a)) (mMul (Y b) (Y b)))) +
           (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mTr (mMul (mMul (Y a) (Y b)) (mMul (Y a) (Y b)))) +
           (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mTr (mMul (mMul (Y a) (Y a)) (mMul (Y b) (Y b))))) ≤
        ((m - 1).choose (u - 1) : ℝ) * ((m : ℝ) ^ 2 * (1 + 1 / (m : ℝ)) ^ 2) +
        ((m - 4).choose (u - 2) : ℝ) *
          (3 * ((m : ℝ) ^ 2 * ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2)) :=
      add_le_add (mul_le_mul hβ_bd hA1 hA1_nn (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc _ ≤ (((m - 1).choose (u - 1) : ℝ) * ((m : ℝ) ^ 2 * (1 + 1 / (m : ℝ)) ^ 2) +
              ((m - 4).choose (u - 2) : ℝ) *
                (3 * ((m : ℝ) ^ 2 * ((m : ℝ) - 1) * (1 + 1 / (m : ℝ)) ^ 2))) /
              (m.choose u : ℝ) :=
            div_le_div_of_nonneg_right hnum_ub hCmu_pos.le
      _ = _ := by
          rw [add_div, mul_div_right_comm, mul_div_right_comm, hratio1, hratio_p2]; ring
  · -- (3) avg_U (||Z_U||_F²)²
    have hz := mFrob2_sq_zero_sum_eq Y hYsum
    have hrew : ∀ U ∈ powU,
        (mFrob2 (mSum U Y)) ^ 2 =
        ∑ a ∈ U, ∑ b ∈ U, ∑ c ∈ U, ∑ d ∈ U, mInner (Y a) (Y b) * mInner (Y c) (Y d) := by
      intro U _; rw [mFrob2_mSum_eq, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => Finset.mul_sum _ _ _
    rw [Finset.sum_congr rfl hrew]
    rw [sum_powersetCard_quad_zeroSum hm hu2 hum _ hz.1 hz.2.1 hz.2.2.1 hz.2.2.2]
    have hB1 : ∑ a : Fin m, mInner (Y a) (Y a) * mInner (Y a) (Y a) ≤ (m : ℝ) ^ 3 := by
      calc _ ≤ ∑ _a : Fin m, (m : ℝ) ^ 2 := Finset.sum_le_sum fun a _ => by
              rw [← mFrob2_eq_mInner_self]
              nlinarith [mFrob2_nonneg (Y a), hY_f2 a]
        _ = (m : ℝ) ^ 3 := by simp; ring
    have hB2a : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y a) * mInner (Y b) (Y b) ≤
        (m : ℝ) ^ 3 * ((m : ℝ) - 1) := by
      calc _ ≤ ∑ a : Fin m, ∑ _b ∈ Finset.univ.erase a, (m : ℝ) ^ 2 :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
              rw [← mFrob2_eq_mInner_self, ← mFrob2_eq_mInner_self, sq]
              exact mul_le_mul (hY_f2 a) (hY_f2 b) (mFrob2_nonneg _) (by linarith)
        _ = _ := by
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ m),
              Nat.cast_one]; ring
    have hB2b : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) * mInner (Y a) (Y b) ≤
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y a) * mInner (Y b) (Y b) :=
      Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        have := mInner_sq_le (Y a) (Y b)
        simpa only [sq, mFrob2_eq_mInner_self] using this
    have hB2b' : ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) * mInner (Y b) (Y a) =
        ∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) * mInner (Y a) (Y b) :=
      Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [mInner_symm (Y b) (Y a)]
    have hB1_nn : 0 ≤ ∑ a : Fin m, mInner (Y a) (Y a) * mInner (Y a) (Y a) :=
      Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    rw [hB2b']
    have hnum_ub : (wQuad m u 1 - 4 * wQuad m u 2 + 6 * wQuad m u 3 - 3 * wQuad m u 4) *
          (∑ a : Fin m, mInner (Y a) (Y a) * mInner (Y a) (Y a)) +
        ((m - 4).choose (u - 2) : ℝ) *
          ((∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y a) * mInner (Y b) (Y b)) +
           (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) * mInner (Y a) (Y b)) +
           (∑ a : Fin m, ∑ b ∈ Finset.univ.erase a, mInner (Y a) (Y b) * mInner (Y a) (Y b))) ≤
        ((m - 1).choose (u - 1) : ℝ) * (m : ℝ) ^ 3 +
        ((m - 4).choose (u - 2) : ℝ) * (3 * ((m : ℝ) ^ 3 * ((m : ℝ) - 1))) :=
      add_le_add (mul_le_mul hβ_bd hB1 hB1_nn (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))
    calc _ ≤ (((m - 1).choose (u - 1) : ℝ) * (m : ℝ) ^ 3 +
              ((m - 4).choose (u - 2) : ℝ) * (3 * ((m : ℝ) ^ 3 * ((m : ℝ) - 1)))) /
              (m.choose u : ℝ) :=
            div_le_div_of_nonneg_right hnum_ub hCmu_pos.le
      _ = _ := by
          rw [add_div, mul_div_right_comm, mul_div_right_comm, hratio1, hratio_p2]; ring

/-! ### Section 4: Ordered Color Tuples, Slot Insertions, and `F(B,1)` / `F(A,2)` Bounds -/

def ordTuples {m : ℕ} (B : Finset (Fin m)) (k : ℕ) : Finset (Fin k → Fin m) :=
  Finset.univ.filter fun f => Function.Injective f ∧ ∀ i : Fin k, f i ∈ B

lemma card_ordTuples {m k : ℕ} (B : Finset (Fin m)) (hB : B.card = k) :
    (ordTuples B k).card = k.factorial := by
  let e : Fin k ≃ B := Fintype.equivOfCardEq (by simp [hB])
  have heq : (ordTuples B k).card = Fintype.card (Equiv.Perm (Fin k)) := by
    refine Finset.card_bij
      (fun f hf => Equiv.ofBijective (fun i => e.symm ⟨f i, (Finset.mem_filter.mp hf).2.2 i⟩) ?_)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · rw [Fintype.bijective_iff_injective_and_card]; refine ⟨?_, rfl⟩
      intro i j hij
      have h1 := congrArg (fun x => (e x).1) hij
      simp only [Equiv.apply_symm_apply] at h1
      exact (Finset.mem_filter.mp hf).2.1 h1
    · intro f1 h1 f2 h2 h
      funext i
      have := congrArg (fun σ => (e (σ i)).1) h
      simpa [Equiv.apply_symm_apply] using this
    · intro σ _
      refine ⟨fun i => (e (σ i)).1, ?_, ?_⟩
      · simp only [ordTuples, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun i j hij => σ.injective (e.injective (Subtype.ext hij)), fun i => (e (σ i)).2⟩
      · ext i; simp [Equiv.symm_apply_apply]
  rw [heq, Fintype.card_perm, Fintype.card_fin]

noncomputable def walkProd {n m t : ℕ} (c : BalancedColoring n m t) :
    ∀ {k : ℕ}, (Fin k → Fin m) → Mat n
  | 0, _ => mId n
  | _ + 1, f => mMul (colorMat c (f 0)) (walkProd c (fun i => f i.succ))

lemma isDoublyStoch_walkProd {n m t : ℕ} (c : BalancedColoring n m t) (ht : 0 < t) :
    ∀ {k : ℕ} (f : Fin k → Fin m), IsDoublyStoch (walkProd c f)
  | 0, _ => isDoublyStoch_mId n
  | _ + 1, f => isDoublyStoch_mMul (isDoublyStoch_colorMat c ht (f 0))
      (isDoublyStoch_walkProd c ht (fun i => f i.succ))

private lemma walkProd_cast {n m t k₁ k₂ : ℕ} (c : BalancedColoring n m t) (h : k₁ = k₂)
    (g : Fin k₂ → Fin m) : walkProd c (fun i : Fin k₁ => g (i.cast h)) = walkProd c g := by
  subst h; rfl

lemma walkProd_append {n m t : ℕ} (c : BalancedColoring n m t) :
    ∀ {k₁ k₂ : ℕ} (f : Fin k₁ → Fin m) (g : Fin k₂ → Fin m),
      walkProd c (fun i : Fin (k₁ + k₂) =>
        if h : i.val < k₁ then f ⟨i.val, h⟩ else g ⟨i.val - k₁, by omega⟩) =
      mMul (walkProd c f) (walkProd c g)
  | 0, k₂, f, g => by
      simp only [walkProd, mId_mMul]
      have heq : (fun i : Fin (0 + k₂) =>
          if h : i.val < 0 then f ⟨i.val, h⟩ else g ⟨i.val - 0, by omega⟩) =
          fun i : Fin (0 + k₂) => g (i.cast (Nat.zero_add k₂)) := by
        funext i; rw [dif_neg (Nat.not_lt_zero _)]
        exact congrArg g (Fin.ext (Nat.sub_zero _))
      rw [heq]; exact walkProd_cast c (Nat.zero_add k₂) g
  | k₁ + 1, k₂, f, g => by
      have h0 : (if h : (0 : ℕ) < k₁ + 1 then f ⟨0, h⟩ else g ⟨0 - (k₁ + 1), by omega⟩) = f 0 :=
        dif_pos (Nat.zero_lt_succ k₁)
      have htail : (fun i : Fin (k₁ + k₂) =>
          if h : (i.val + 1) < k₁ + 1 then f ⟨i.val + 1, h⟩
          else g ⟨i.val + 1 - (k₁ + 1), by omega⟩) =
          (fun i : Fin (k₁ + k₂) =>
            if h : i.val < k₁ then (fun j : Fin k₁ => f j.succ) ⟨i.val, h⟩
            else g ⟨i.val - k₁, by omega⟩) := by
        funext i; by_cases h : i.val < k₁
        · rw [dif_pos (by omega), dif_pos h]; rfl
        · rw [dif_neg (by omega), dif_neg h]; exact congrArg g (Fin.ext (Nat.succ_sub_succ _ _))
      have hstep : walkProd c (fun i : Fin ((k₁ + k₂) + 1) =>
          if h : i.val < k₁ + 1 then f ⟨i.val, h⟩ else g ⟨i.val - (k₁ + 1), by omega⟩) =
          mMul (colorMat c (f 0))
            (walkProd c (fun i : Fin (k₁ + k₂) =>
              if h : i.val < k₁ then (fun j : Fin k₁ => f j.succ) ⟨i.val, h⟩
              else g ⟨i.val - k₁, by omega⟩)) := by
        show mMul (colorMat c (if h : 0 < k₁ + 1 then f ⟨0, h⟩ else g ⟨0 - (k₁ + 1), by omega⟩))
          (walkProd c (fun i : Fin (k₁ + k₂) =>
            if h : i.val + 1 < k₁ + 1 then f ⟨i.val + 1, h⟩ else g ⟨i.val + 1 - (k₁ + 1), by omega⟩)) = _
        rw [h0, htail]
      have hcast_eq : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := Nat.succ_add k₁ k₂ ▸ rfl
      have hlhs : walkProd c (fun i : Fin (k₁ + 1 + k₂) =>
          if h : i.val < k₁ + 1 then f ⟨i.val, h⟩ else g ⟨i.val - (k₁ + 1), by omega⟩) =
          walkProd c (fun i : Fin ((k₁ + k₂) + 1) =>
            if h : i.val < k₁ + 1 then f ⟨i.val, h⟩ else g ⟨i.val - (k₁ + 1), by omega⟩) := by
        let g' : Fin ((k₁ + k₂) + 1) → Fin m := fun i =>
          if h : i.val < k₁ + 1 then f ⟨i.val, h⟩ else g ⟨i.val - (k₁ + 1), by omega⟩
        exact walkProd_cast c hcast_eq g'
      rw [hlhs, hstep, walkProd_append c (fun i : Fin k₁ => f i.succ) g]
      exact (mMul_assoc _ _ _).symm

lemma mTrans_walkProd {n m t : ℕ} (c : BalancedColoring n m t) :
    ∀ {k : ℕ} (f : Fin k → Fin m),
      mTrans (walkProd c f) = walkProd c (f ∘ Fin.rev)
  | 0, _ => by funext i j; simp [walkProd, mTrans, mId, eq_comm]
  | k + 1, f => by
      simp only [walkProd, mTrans_mMul, mTrans_colorMat, mTrans_walkProd c]
      have h1 := walkProd_append c ((fun j : Fin k => f j.succ) ∘ Fin.rev) (fun _ : Fin 1 => f 0)
      have heq : (f ∘ Fin.rev : Fin (k + 1) → Fin m) =
          (fun i : Fin (k + 1) =>
            if h : i.val < k then ((fun j : Fin k => f j.succ) ∘ Fin.rev) ⟨i.val, h⟩
            else (fun _ : Fin 1 => f 0) ⟨i.val - k, by omega⟩) := by
        funext i; by_cases h : i.val < k
        · rw [dif_pos h]; simp only [Function.comp_apply]; congr 1; apply Fin.ext
          simp only [Fin.val_rev, Fin.val_succ]; omega
        · rw [dif_neg h]; simp only [Function.comp_apply]; congr 1; apply Fin.ext
          simp only [Fin.val_rev, Fin.val_zero]; omega
      calc mMul (walkProd c ((fun i : Fin k => f i.succ) ∘ Fin.rev)) (colorMat c (f 0))
          = mMul (walkProd c ((fun i : Fin k => f i.succ) ∘ Fin.rev))
              (walkProd c (fun _ : Fin 1 => f 0)) := by simp [walkProd, mMul_mId]
        _ = walkProd c (fun i : Fin (k + 1) =>
              if h : i.val < k then ((fun j : Fin k => f j.succ) ∘ Fin.rev) ⟨i.val, h⟩
              else (fun _ : Fin 1 => f 0) ⟨i.val - k, by omega⟩) := h1.symm
        _ = walkProd c (f ∘ Fin.rev) := congrArg (walkProd c) heq.symm

lemma mFrob2_walkProd_le {n m t k : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk : 1 ≤ k) (f : Fin k → Fin m) :
    mFrob2 (walkProd c f) ≤ (m : ℝ) + 1 := by
  cases k with
  | zero => omega
  | succ k' =>
    have h1 : mFrob2 (walkProd c f) ≤ mFrob2 (colorMat c (f 0)) :=
      mFrob2_mMul_right_le_of_ds (colorMat c (f 0))
        (isDoublyStoch_walkProd c ht (fun i => f i.succ))
    have h2 : mFrob2 (colorMat c (f 0)) = (m : ℝ) + 1 / (t : ℝ) := by
      rw [mFrob2_colorMat c ht (f 0), hn]; push_cast
      field_simp [Nat.cast_ne_zero.mpr ht.ne']
    have h3 : (1 : ℝ) / (t : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr ht)).mpr (by exact_mod_cast ht)
    linarith

noncomputable def E_mat {n m t : ℕ} (c : BalancedColoring n m t) (B : Finset (Fin m)) (k : ℕ) :
    Mat n :=
  mSmul (1 / (k.factorial : ℝ)) (mSum (ordTuples B k) (walkProd c))

noncomputable def X_E {n m t : ℕ} (c : BalancedColoring n m t) (B : Finset (Fin m)) (k : ℕ) :
    Mat n :=
  mMul (projPi n) (mMul (E_mat c B k) (projPi n))

noncomputable def S_mat {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin m)) (k : ℕ) :
    Mat n :=
  mSmul (1 / (A.card.choose k : ℝ)) (mSum (A.powersetCard k) (fun B => E_mat c B k))

noncomputable def F_val {n m t : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin m)) (k : ℕ) :
    ℝ :=
  mFrob2 (mMul (projPi n) (mMul (S_mat c A k) (projPi n)))

lemma isDoublyStoch_E_mat {n m t k : ℕ} (c : BalancedColoring n m t) (ht : 0 < t)
    (B : Finset (Fin m)) (hB : B.card = k) : IsDoublyStoch (E_mat c B k) where
  nonneg i j := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun f _ => (isDoublyStoch_walkProd c ht f).nonneg i j)
  row_sum i := by
    simp only [E_mat, mSmul, mSum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [fun f => (isDoublyStoch_walkProd c ht f).row_sum i, Finset.sum_const,
      card_ordTuples B hB, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']
  col_sum j := by
    simp only [E_mat, mSmul, mSum, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [fun f => (isDoublyStoch_walkProd c ht f).col_sum j, Finset.sum_const,
      card_ordTuples B hB, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']

lemma mTrans_E_mat {n m t k : ℕ} (c : BalancedColoring n m t) (B : Finset (Fin m)) :
    mTrans (E_mat c B k) = E_mat c B k := by
  simp only [E_mat, mTrans_mSmul, mTrans_mSum]; congr 1
  funext i j; simp only [mSum]
  refine Finset.sum_bij (fun f _ => f ∘ Fin.rev) ?_ ?_ ?_ ?_
  · intro f hf
    simp only [ordTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
    exact ⟨hf.1.comp Fin.rev_injective, fun r => hf.2 (Fin.rev r)⟩
  · intro f1 _ f2 _ h
    funext r; have := congrFun h (Fin.rev r); simpa using this
  · intro g hg
    refine ⟨g ∘ Fin.rev, ?_, by funext r; simp⟩
    simp only [ordTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    exact ⟨hg.1.comp Fin.rev_injective, fun r => hg.2 (Fin.rev r)⟩
  · intro f _; exact congrFun (congrFun (mTrans_walkProd c f) i) j

lemma mTrans_S_mat {n m t k : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin m)) :
    mTrans (S_mat c A k) = S_mat c A k := by
  simp only [S_mat, mTrans_mSmul, mTrans_mSum, mTrans_E_mat]

lemma isDoublyStoch_S_mat {n m t k : ℕ} (c : BalancedColoring n m t) (ht : 0 < t)
    (A : Finset (Fin m)) (hk : k ≤ A.card) : IsDoublyStoch (S_mat c A k) where
  nonneg i j := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun B hB =>
      (isDoublyStoch_E_mat c ht B (Finset.mem_powersetCard.mp hB).2).nonneg i j)
  row_sum i := by
    simp only [S_mat, mSmul, mSum, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ B ∈ A.powersetCard k, ∑ j : Fin n, E_mat c B k i j = 1 :=
      fun B hB => (isDoublyStoch_E_mat c ht B (Finset.mem_powersetCard.mp hB).2).row_sum i
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne']
  col_sum j := by
    simp only [S_mat, mSmul, mSum, ← Finset.mul_sum]; rw [Finset.sum_comm]
    have h1 : ∀ B ∈ A.powersetCard k, ∑ i : Fin n, E_mat c B k i j = 1 :=
      fun B hB => (isDoublyStoch_E_mat c ht B (Finset.mem_powersetCard.mp hB).2).col_sum j
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_one]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos hk).ne']

lemma mFrob2_X_E_le {n m t k : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk : 1 ≤ k) (B : Finset (Fin m)) (hB : B.card = k) :
    mFrob2 (X_E c B k) ≤ (m : ℝ) + 1 := by
  have hn_pos : 0 < n := by omega
  calc mFrob2 (X_E c B k)
      ≤ mFrob2 (E_mat c B k) :=
        (mFrob2_mMul_projPi_left_le hn_pos _).trans (mFrob2_mMul_projPi_right_le hn_pos _)
    _ = (1 / (k.factorial : ℝ)) ^ 2 * mFrob2 (mSum (ordTuples B k) (walkProd c)) := mFrob2_mSmul _ _
    _ ≤ (1 / (k.factorial : ℝ)) ^ 2 *
          ((ordTuples B k).card * ∑ f ∈ ordTuples B k, mFrob2 (walkProd c f)) :=
        mul_le_mul_of_nonneg_left (mFrob2_mSum_le _ _) (sq_nonneg _)
    _ ≤ (1 / (k.factorial : ℝ)) ^ 2 *
          ((k.factorial : ℝ) * ((k.factorial : ℝ) * ((m : ℝ) + 1))) := by
        rw [card_ordTuples B hB]
        gcongr
        calc ∑ f ∈ ordTuples B k, mFrob2 (walkProd c f)
            ≤ ∑ _f ∈ ordTuples B k, ((m : ℝ) + 1) :=
              Finset.sum_le_sum fun f _ => mFrob2_walkProd_le c hn ht hk f
          _ = (k.factorial : ℝ) * ((m : ℝ) + 1) := by
              rw [Finset.sum_const, card_ordTuples B hB, nsmul_eq_mul]
    _ = (m : ℝ) + 1 := by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos k).ne']

/-- Split `walkProd` at a single index `p : Fin k` into `(left, color_at_p, right)`. -/
def spliceAt {α : Type*} {k : ℕ} (p : Fin (k + 1)) (g : Fin k → α) (a : α) : Fin (k + 1) → α :=
  Fin.insertNth p a g

lemma walkProd_spliceAt {n m t : ℕ} (c : BalancedColoring n m t) :
    ∀ {k : ℕ} (p : Fin (k + 1)) (g : Fin k → Fin m) (a : Fin m),
      walkProd c (spliceAt p g a) =
        mMul (walkProd c (fun i : Fin p.val => g ⟨i.val, by omega⟩))
          (mMul (colorMat c a)
            (walkProd c (fun i : Fin (k - p.val) => g ⟨p.val + i.val, by omega⟩)))
  | 0, p, g, a => by
      have hp : p = 0 := Fin.eq_zero p
      subst hp; simp [spliceAt, walkProd, mId_mMul, mMul_mId]
  | k + 1, p, g, a => by
      refine Fin.cases ?_ ?_ p
      · simp only [spliceAt, Fin.insertNth_zero, Fin.val_zero, walkProd, mId_mMul]
        change mMul (colorMat c a) (walkProd c (fun i : Fin (k + 1) => g i)) =
          mMul (colorMat c a) (walkProd c (fun i : Fin (k + 1 - 0) => g ⟨0 + i.val, by omega⟩))
        exact congrArg (mMul (colorMat c a))
          (congrArg (walkProd c) (funext fun i => congrArg g (Fin.ext (Nat.zero_add _).symm)))
      · intro q
        have h0 : spliceAt q.succ g a 0 = g 0 := by
          unfold spliceAt
          exact @Fin.insertNth_apply_succAbove (k + 1) (fun _ => Fin m) q.succ a g 0
        have htail : (fun i : Fin (k + 1) => spliceAt q.succ g a i.succ) =
            spliceAt q (fun i : Fin k => g i.succ) a := by
          funext i; unfold spliceAt
          by_cases hi : i = q
          · subst hi; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          · rcases Fin.exists_succAbove_eq hi with ⟨s, rfl⟩
            have hss : q.succ.succAbove s.succ = (q.succAbove s).succ := by
              unfold Fin.succAbove
              by_cases hsq : s.castSucc < q
              · rw [if_pos hsq, if_pos (by simpa using hsq)]; rfl
              · rw [if_neg hsq, if_neg (by simpa using hsq)]
            rw [← hss, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hrec := walkProd_spliceAt c q (fun i : Fin k => g i.succ) a
        change mMul (colorMat c (spliceAt q.succ g a 0))
          (walkProd c (fun i : Fin (k + 1) => spliceAt q.succ g a i.succ)) = _
        rw [h0, htail, hrec]
        have hL : walkProd c (fun i : Fin (q.val + 1) => g ⟨i.val, by omega⟩) =
            mMul (colorMat c (g 0)) (walkProd c (fun i : Fin q.val => g ⟨i.val + 1, by omega⟩)) := rfl
        have hR : walkProd c (fun i : Fin (k - q.val) => g ⟨q.val + i.val + 1, by omega⟩) =
            walkProd c (fun i : Fin (k + 1 - (q.val + 1)) => g ⟨q.val + 1 + i.val, by omega⟩) := by
          have he : k - q.val = k + 1 - (q.val + 1) := by omega
          rw [← walkProd_cast c he]
          exact congrArg (walkProd c) (funext fun i => congrArg g (Fin.ext (by dsimp; omega)))
        simp only [Fin.val_succ, hL, mMul_assoc]
        exact congrArg (mMul (colorMat c (g 0)))
          (congrArg (mMul (walkProd c (fun i : Fin q.val => g ⟨i.val + 1, by omega⟩)))
            (congrArg (mMul (colorMat c a)) hR))

private lemma exists_pos_of_mem_ordTuples_insert {m k' : ℕ} {D : Finset (Fin m)} {a : Fin m}
    (hD : D.card = k') {f : Fin (k' + 1) → Fin m} (hf : f ∈ ordTuples (insert a D) (k' + 1)) :
    ∃ p : Fin (k' + 1), f p = a := by
  by_contra hna
  push Not at hna
  have hsub : Finset.image f Finset.univ ⊆ D := by
    intro x hx; rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
    exact (Finset.mem_insert.mp ((Finset.mem_filter.mp hf).2.2 r)).resolve_left (hna r)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf).2.1,
    Finset.card_univ, Fintype.card_fin, hD] at hcard
  omega

/-- Reusable insertion-slot decomposition for `ordTuples (insert a D) (k' + 1)`. -/
private lemma sum_ordTuples_insert {m k' : ℕ} {D : Finset (Fin m)} (hD : D.card = k')
    {a : Fin m} (haD : a ∉ D) (F : (Fin (k' + 1) → Fin m) → ℝ) :
    ∑ f ∈ ordTuples (insert a D) (k' + 1), F f =
      ∑ p : Fin (k' + 1), ∑ g ∈ ordTuples D k', F (spliceAt p g a) := by
  symm
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun (q : Fin (k' + 1) × (Fin k' → Fin m)) _ => spliceAt q.1 q.2 a)
    ?_ ?_ ?_ (fun _ _ => rfl)
  · intro ⟨p, g⟩ hpg
    have hg := (Finset.mem_filter.mp (Finset.mem_product.mp hpg).2).2
    simp only [ordTuples, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, ?_⟩
    · intro x y hxy
      by_cases hx : x = p <;> by_cases hy : y = p
      · rw [hx, hy]
      · rcases Fin.exists_succAbove_eq hy with ⟨s, rfl⟩
        rw [hx, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        exact absurd (hxy ▸ hg.2 s) haD
      · rcases Fin.exists_succAbove_eq hx with ⟨r, rfl⟩
        rw [hy, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hxy
        exact absurd (hxy.symm ▸ hg.2 r) haD
      · rcases Fin.exists_succAbove_eq hx with ⟨r, rfl⟩
        rcases Fin.exists_succAbove_eq hy with ⟨s, rfl⟩
        rw [spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove] at hxy
        rw [hg.1 hxy]
    · intro r
      by_cases hr : r = p
      · rw [hr, spliceAt, Fin.insertNth_apply_same]; exact Finset.mem_insert_self a D
      · rcases Fin.exists_succAbove_eq hr with ⟨s, rfl⟩
        rw [spliceAt, Fin.insertNth_apply_succAbove]; exact Finset.mem_insert_of_mem (hg.2 s)
  · intro ⟨p1, g1⟩ h1 ⟨p2, g2⟩ h2 heq
    have hg1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).2).2
    have hg2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).2).2
    have hp : p1 = p2 := by
      by_contra hne
      have hv := congrFun heq p1
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, spliceAt, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hv
      exact haD (hv ▸ hg2.2 s)
    subst hp
    refine Prod.ext rfl (funext fun r => ?_)
    have hv := congrFun heq (p1.succAbove r)
    simpa only [spliceAt, Fin.insertNth_apply_succAbove] using hv
  · intro f hf
    rcases exists_pos_of_mem_ordTuples_insert hD hf with ⟨p, hfp⟩
    have hf' := (Finset.mem_filter.mp hf).2
    refine ⟨(p, fun r => f (p.succAbove r)), Finset.mem_product.mpr ⟨Finset.mem_univ p, ?_⟩, ?_⟩
    · simp only [ordTuples, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hf'.1.comp Fin.succAbove_right_injective, fun r => ?_⟩
      rcases Finset.mem_insert.mp (hf'.2 (p.succAbove r)) with he | hmem
      · exact absurd (hf'.1 (he.trans hfp.symm)) (Fin.succAbove_ne p r)
      · exact hmem
    · funext r
      by_cases hr : r = p
      · rw [hr, spliceAt, Fin.insertNth_apply_same, hfp]
      · rcases Fin.exists_succAbove_eq hr with ⟨s, rfl⟩
        rw [spliceAt, Fin.insertNth_apply_succAbove]

/-- **1-Slot Insertion Bound:** for `D.card = k - 1` (`1 ≤ k`) and `U = univ \ D`:
`‖∑_{a ∈ U} X_E(D ∪ {a}, k)‖_F² ≤ |U|² * ‖S_U‖_F²`. -/
lemma sum_X_E_insert_le {n m t k : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk : 1 ≤ k) (D : Finset (Fin m)) (hD : D.card = k - 1) :
    let U := (Finset.univ : Finset (Fin m)) \ D
    mFrob2 (mSum U (fun a => X_E c (insert a D) k)) ≤
      ((U.card : ℝ) ^ 2) * mFrob2 (mSmul (1 / (U.card : ℝ)) (mSum U (X_mat c))) := by
  intro U
  have hn_pos : 0 < n := by omega
  cases k with
  | zero => omega
  | succ k' =>
    have hDk' : D.card = k' := by omega
    have hbij : ∀ a ∈ U, mSum (ordTuples (insert a D) (k' + 1)) (walkProd c) =
        mSum (Finset.univ : Finset (Fin (k' + 1))) fun p =>
          mSum (ordTuples D k') fun g => walkProd c (spliceAt p g a) := fun a ha => by
      funext i j; exact sum_ordTuples_insert hDk' (Finset.mem_sdiff.mp ha).2 (fun f => walkProd c f i j)
    -- Rewrite sum_{a in U} X_E(insert a D) = avg_{p, g} P_L * (sum_{a in U} X_a) * P_R!
    have hXsum : mSum U (fun a => X_E c (insert a D) (k' + 1)) =
        mSmul (1 / ((k' + 1).factorial : ℝ))
          (mSum (Finset.univ : Finset (Fin (k' + 1))) fun p =>
            mSum (ordTuples D k') fun g =>
              mMul (walkProd c (fun i : Fin p.val => g ⟨i.val, by omega⟩))
                (mMul (mSum U (X_mat c))
                  (walkProd c (fun i : Fin (k' - p.val) => g ⟨p.val + i.val, by omega⟩)))) := by
      funext i j
      simp only [mSum, X_E, E_mat, mSmul]
      calc ∑ a ∈ U, (mMul (projPi n) (mMul (mSmul (1 / ((k' + 1).factorial : ℝ))
              (mSum (ordTuples (insert a D) (k' + 1)) (walkProd c))) (projPi n))) i j
          = (1 / ((k' + 1).factorial : ℝ)) *
              ∑ a ∈ U, (mMul (projPi n) (mMul (mSum (ordTuples (insert a D) (k' + 1)) (walkProd c))
                (projPi n))) i j := by
            simp only [mMul_mSmul, mSmul_mMul, mSmul, ← Finset.mul_sum]
        _ = (1 / ((k' + 1).factorial : ℝ)) *
              ∑ a ∈ U, ∑ p : Fin (k' + 1), ∑ g ∈ ordTuples D k',
                (mMul (projPi n) (mMul (walkProd c (spliceAt p g a)) (projPi n))) i j := by
            congr 1; refine Finset.sum_congr rfl fun a ha => ?_
            rw [hbij a ha, mSum_mMul, mMul_mSum]
            simp only [mSum, mSum_mMul, mMul_mSum]
        _ = (1 / ((k' + 1).factorial : ℝ)) *
              ∑ p : Fin (k' + 1), ∑ g ∈ ordTuples D k', ∑ a ∈ U,
                (mMul (projPi n) (mMul (walkProd c (spliceAt p g a)) (projPi n))) i j := by
            congr 1; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
            congr 1; refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun g _ => ?_
            have hp_eq : ∑ a ∈ U, (mMul (projPi n) (mMul (walkProd c (spliceAt p g a)) (projPi n))) i j =
                (mMul (walkProd c (fun r : Fin p.val => g ⟨r.val, by omega⟩))
                  (mMul (mSum U (X_mat c))
                    (walkProd c (fun r : Fin (k' - p.val) => g ⟨p.val + r.val, by omega⟩)))) i j := by
              have hinner : ∀ a ∈ U,
                  mMul (projPi n) (mMul (walkProd c (spliceAt p g a)) (projPi n)) =
                  mMul (walkProd c (fun r : Fin p.val => g ⟨r.val, by omega⟩))
                    (mMul (X_mat c a)
                      (walkProd c (fun r : Fin (k' - p.val) => g ⟨p.val + r.val, by omega⟩))) := by
                intro a _
                rw [walkProd_spliceAt c p g a]
                set PL := walkProd c (fun r : Fin p.val => g ⟨r.val, by omega⟩)
                set PR := walkProd c (fun r : Fin (k' - p.val) => g ⟨p.val + r.val, by omega⟩)
                have hPL : IsDoublyStoch PL := isDoublyStoch_walkProd c ht _
                have hPR : IsDoublyStoch PR := isDoublyStoch_walkProd c ht _
                calc mMul (projPi n) (mMul (mMul PL (mMul (colorMat c a) PR)) (projPi n))
                    = mMul (mMul (projPi n) PL) (mMul (colorMat c a) (mMul PR (projPi n))) := by
                      simp only [mMul_assoc]
                  _ = mMul (mMul PL (projPi n)) (mMul (colorMat c a) (mMul (projPi n) PR)) := by
                      rw [mMul_ds_projPi hPL, mMul_ds_projPi hPR]
                  _ = mMul PL (mMul (X_mat c a) PR) := by
                      simp only [X_mat, mMul_assoc]
              have hs := Finset.sum_congr rfl fun a ha => congrFun (congrFun (hinner a ha) i) j
              rw [hs]
              have := congrFun (congrFun (show mSum U (fun a => mMul
                    (walkProd c (fun r : Fin p.val => g ⟨r.val, by omega⟩))
                    (mMul (X_mat c a)
                      (walkProd c (fun r : Fin (k' - p.val) => g ⟨p.val + r.val, by omega⟩)))) =
                  mMul (walkProd c (fun r : Fin p.val => g ⟨r.val, by omega⟩))
                    (mMul (mSum U (X_mat c))
                      (walkProd c (fun r : Fin (k' - p.val) => g ⟨p.val + r.val, by omega⟩))) by
                simp only [mMul_mSum, mSum_mMul]) i) j
              simpa [mSum] using this
            exact hp_eq
    rw [hXsum, mFrob2_mSmul]
    have hcard_prod : (Finset.univ : Finset (Fin (k' + 1))).card * (ordTuples D k').card =
        (k' + 1).factorial := by
      rw [Finset.card_univ, Fintype.card_fin, card_ordTuples D hDk', Nat.factorial_succ]
    have hbound : mFrob2 (mSum (Finset.univ : Finset (Fin (k' + 1))) fun p =>
          mSum (ordTuples D k') fun g =>
            mMul (walkProd c (fun i : Fin p.val => g ⟨i.val, by omega⟩))
              (mMul (mSum U (X_mat c))
                (walkProd c (fun i : Fin (k' - p.val) => g ⟨p.val + i.val, by omega⟩)))) ≤
        ((k' + 1).factorial : ℝ) ^ 2 * mFrob2 (mSum U (X_mat c)) := by
      calc _ ≤ ((k' + 1 : ℕ) : ℝ) * ∑ p : Fin (k' + 1),
                mFrob2 (mSum (ordTuples D k') fun g =>
                  mMul (walkProd c (fun i : Fin p.val => g ⟨i.val, by omega⟩))
                    (mMul (mSum U (X_mat c))
                      (walkProd c (fun i : Fin (k' - p.val) => g ⟨p.val + i.val, by omega⟩)))) := by
              have h := mFrob2_mSum_le (Finset.univ : Finset (Fin (k' + 1)))
                (fun p => mSum (ordTuples D k') fun g =>
                  mMul (walkProd c (fun i : Fin p.val => g ⟨i.val, by omega⟩))
                    (mMul (mSum U (X_mat c))
                      (walkProd c (fun i : Fin (k' - p.val) => g ⟨p.val + i.val, by omega⟩))))
              rw [Finset.card_univ, Fintype.card_fin] at h
              exact h
        _ ≤ ((k' + 1 : ℕ) : ℝ) * ∑ p : Fin (k' + 1),
              ((ordTuples D k').card : ℝ) * ∑ _g ∈ ordTuples D k', mFrob2 (mSum U (X_mat c)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _)
              refine (mFrob2_mSum_le _ _).trans ?_
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_) (Nat.cast_nonneg _)
              exact (mFrob2_mMul_left_le_of_ds (isDoublyStoch_walkProd c ht _) _).trans
                (mFrob2_mMul_right_le_of_ds _ (isDoublyStoch_walkProd c ht _))
        _ = ((k' + 1).factorial : ℝ) ^ 2 * mFrob2 (mSum U (X_mat c)) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                card_ordTuples D hDk', nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]; ring
    calc (1 / ((k' + 1).factorial : ℝ)) ^ 2 * _
        ≤ (1 / ((k' + 1).factorial : ℝ)) ^ 2 *
            (((k' + 1).factorial : ℝ) ^ 2 * mFrob2 (mSum U (X_mat c))) :=
          mul_le_mul_of_nonneg_left hbound (sq_nonneg _)
      _ = mFrob2 (mSum U (X_mat c)) := by
          field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos (k' + 1)).ne']
      _ = _ := by
          rw [mFrob2_mSmul]
          by_cases hU0 : U.card = 0
          · have hUe : U = ∅ := Finset.card_eq_zero.mp hU0
            rw [hUe]; unfold mSum mFrob2; norm_num
          · have hU_ne : (U.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU0
            field_simp [hU_ne]

/-- Reusable forward bijection for ordered pairs `(B1, B2)` of `k`-subsets of `B` with `|B1 ∩ B2| = k - 1`.
Zero `Classical.choose`! -/
private lemma sum_powersetCard_inter_card_sub_one {α : Type*} [DecidableEq α]
    (B : Finset α) {k : ℕ} (hk : 1 ≤ k) (f : Finset α → Finset α → ℝ) :
    ∑ B1 ∈ B.powersetCard k,
      ∑ B2 ∈ (B.powersetCard k).filter (fun B2 => (B1 ∩ B2).card = k - 1), f B1 B2 =
    ∑ D ∈ B.powersetCard (k - 1),
      ∑ a ∈ B \ D, ∑ b ∈ (B \ D).erase a, f (insert a D) (insert b D) := by
  symm
  have hL := Finset.sum_sigma' (B.powersetCard k)
    (fun B1 => (B.powersetCard k).filter (fun B2 => (B1 ∩ B2).card = k - 1)) f
  have hR1 := Finset.sum_sigma' (B.powersetCard (k - 1))
    (fun D => (B \ D).sigma (fun a => (B \ D).erase a))
    (fun D p => f (insert p.1 D) (insert p.2 D))
  have hR2 : ∀ D ∈ B.powersetCard (k - 1),
      ∑ p ∈ (B \ D).sigma (fun a => (B \ D).erase a), f (insert p.1 D) (insert p.2 D) =
      ∑ a ∈ B \ D, ∑ b ∈ (B \ D).erase a, f (insert a D) (insert b D) :=
    fun D _ => (Finset.sum_sigma' (B \ D) (fun a => (B \ D).erase a)
      (fun a b => f (insert a D) (insert b D))).symm
  rw [hL, ← Finset.sum_congr rfl hR2, hR1]
  refine Finset.sum_bij (fun (x : Σ _D : Finset α, Σ _a : α, α) _ =>
      (⟨insert x.2.1 x.1, insert x.2.2 x.1⟩ : Σ _B1 : Finset α, Finset α))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨D, ⟨a, b⟩⟩ hx
    have hD := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).1
    have ha := Finset.mem_sdiff.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1
    have hbe := Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2
    have hb := Finset.mem_sdiff.mp hbe.2
    have hinter : insert a D ∩ insert b D = D := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | h1, rfl | h2⟩
        · exact absurd rfl hbe.1
        · exact h2
        · exact h1
        · exact h1
      · intro hz; exact ⟨Or.inr hz, Or.inr hz⟩
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.insert_subset ha.1 hD.1, by rw [Finset.card_insert_of_notMem ha.2, hD.2]; omega⟩,
       Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset hb.1 hD.1, by rw [Finset.card_insert_of_notMem hb.2, hD.2]; omega⟩,
         by rw [hinter, hD.2]⟩⟩
  · rintro ⟨D1, ⟨a1, b1⟩⟩ hx1 ⟨D2, ⟨a2, b2⟩⟩ hx2 heq
    have ha1 := Finset.mem_sdiff.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx1).2).1
    have hbe1 := Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx1).2).2
    have hb1 := Finset.mem_sdiff.mp hbe1.2
    have ha2 := Finset.mem_sdiff.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx2).2).1
    have hbe2 := Finset.mem_erase.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx2).2).2
    have hb2 := Finset.mem_sdiff.mp hbe2.2
    have hB1 : insert a1 D1 = insert a2 D2 := congrArg Sigma.fst heq
    have hB2 : insert b1 D1 = insert b2 D2 := eq_of_heq (Sigma.mk.inj heq).2
    have hint1 : insert a1 D1 ∩ insert b1 D1 = D1 := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => by
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · exact absurd h2 hbe1.1.symm
        · exact h2
        · exact h1
        · exact h1, fun hz => ⟨Or.inr hz, Or.inr hz⟩⟩
    have hint2 : insert a2 D2 ∩ insert b2 D2 = D2 := by
      ext z; simp only [Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨h1, h2⟩ => by
        rcases h1 with rfl | h1 <;> rcases h2 with h2 | h2
        · exact absurd h2 hbe2.1.symm
        · exact h2
        · exact h1
        · exact h1, fun hz => ⟨Or.inr hz, Or.inr hz⟩⟩
    have hD : D1 = D2 := by rw [← hint1, hB1, hB2, hint2]
    subst hD
    have ha : a1 = a2 := by
      have h : a1 ∈ insert a2 D1 := hB1 ▸ Finset.mem_insert_self a1 D1
      exact (Finset.mem_insert.mp h).resolve_right ha1.2
    have hb : b1 = b2 := by
      have h : b1 ∈ insert b2 D1 := hB2 ▸ Finset.mem_insert_self b1 D1
      exact (Finset.mem_insert.mp h).resolve_right hb1.2
    subst ha; subst hb; rfl
  · rintro ⟨B1, B2⟩ hy
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hy).1
    have hf := Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2
    have h2 := Finset.mem_powersetCard.mp hf.1
    have hDc : (B1 ∩ B2).card = k - 1 := hf.2
    set D := B1 ∩ B2
    have hsa_c : (B1 \ D).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, h1.2, hDc]; omega
    have hsb_c : (B2 \ D).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, h2.2, hDc]; omega
    rcases Finset.card_eq_one.mp hsa_c with ⟨a, ha_eq⟩
    rcases Finset.card_eq_one.mp hsb_c with ⟨b, hb_eq⟩
    have ha_mem : a ∈ B1 \ D := ha_eq ▸ Finset.mem_singleton_self a
    have hb_mem : b ∈ B2 \ D := hb_eq ▸ Finset.mem_singleton_self b
    have hab : b ≠ a := fun h => by
      rw [h] at hb_mem
      exact (Finset.mem_sdiff.mp ha_mem).2
        (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp ha_mem).1, (Finset.mem_sdiff.mp hb_mem).1⟩)
    refine ⟨⟨D, ⟨a, b⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left.trans h1.1, hDc⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_sdiff.mpr ⟨h1.1 (Finset.mem_sdiff.mp ha_mem).1,
          (Finset.mem_sdiff.mp ha_mem).2⟩,
          Finset.mem_erase.mpr ⟨hab, Finset.mem_sdiff.mpr ⟨h2.1 (Finset.mem_sdiff.mp hb_mem).1,
            (Finset.mem_sdiff.mp hb_mem).2⟩⟩⟩⟩, ?_⟩
    have hB1 : insert a D = B1 := by
      rw [← Finset.union_singleton, ← ha_eq, Finset.union_sdiff_of_subset Finset.inter_subset_left]
    have hB2 : insert b D = B2 := by
      rw [← Finset.union_singleton, ← hb_eq, Finset.union_sdiff_of_subset Finset.inter_subset_right]
    dsimp only; rw [hB1, hB2]

/-- Explicit `F(B, 1)` average upper bound (all balanced `m`-colorings, all `t ≥ 1`). -/
noncomputable def ubF1 (m k2 : ℕ) : ℝ :=
  let u1 := m - k2 + 1
  ((m : ℝ) + 1) / ((k2 : ℝ) + 1) +
  ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
    (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))

/-- **Main `F(B, 1)` Average Bound** (valid for ALL balanced `m`-colorings, ALL `t ≥ 1`). -/
theorem avg_F1_le {n m t k2 : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk2 : 3 ≤ k2) (hm : k2 + 3 ≤ m) :
    let powR := (Finset.univ : Finset (Fin m)).powersetCard (k2 + 1)
    (∑ B ∈ powR, F_val c B k2) / (m.choose (k2 + 1) : ℝ) ≤ ubF1 m k2 := by
  intro powR
  set u1 := m - k2 + 1
  have hr2_pos : (0 : ℝ) < (k2 : ℝ) + 1 := by positivity
  have hm5 : 5 ≤ m := by omega
  have hu1_ge : 4 ≤ u1 := by omega
  have hu1_le : u1 + 2 ≤ m := by omega
  -- Expand F_val c B k2 = (1/(k2+1)^2) * sum_{B1, B2 in C(B, k2)} <X_E B1, X_E B2>
  have hF_exp : ∀ B ∈ powR, F_val c B k2 =
      (1 / ((k2 : ℝ) + 1) ^ 2) *
        ((∑ B1 ∈ B.powersetCard k2, mFrob2 (X_E c B1 k2)) +
         ∑ D ∈ B.powersetCard (k2 - 1),
           ∑ a ∈ B \ D, ∑ b ∈ (B \ D).erase a, mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2)) := by
    intro B hB
    have hBc : B.card = k2 + 1 := (Finset.mem_powersetCard.mp hB).2
    have hch : (B.card.choose k2 : ℝ) = (k2 : ℝ) + 1 := by
      rw [hBc, Nat.choose_succ_self_right]; push_cast; rfl
    have hS_eq : mMul (projPi n) (mMul (S_mat c B k2) (projPi n)) =
        mSmul (1 / ((k2 : ℝ) + 1)) (mSum (B.powersetCard k2) (fun B1 => X_E c B1 k2)) := by
      simp only [S_mat, mMul_mSmul, mSmul_mMul, mMul_mSum, mSum_mMul, hch, X_E]
    rw [F_val, hS_eq, mFrob2_mSmul, mFrob2_mSum_eq]
    rw [show (1 / ((k2 : ℝ) + 1)) ^ 2 = 1 / ((k2 : ℝ) + 1) ^ 2 by field_simp]
    congr 1
    calc ∑ B1 ∈ B.powersetCard k2, ∑ B2 ∈ B.powersetCard k2, mInner (X_E c B1 k2) (X_E c B2 k2)
        = ∑ B1 ∈ B.powersetCard k2, (mFrob2 (X_E c B1 k2) +
            ∑ B2 ∈ (B.powersetCard k2).erase B1, mInner (X_E c B1 k2) (X_E c B2 k2)) :=
          Finset.sum_congr rfl fun B1 h1 => by
            rw [← Finset.add_sum_erase _ _ h1, mFrob2_eq_mInner_self]
      _ = (∑ B1 ∈ B.powersetCard k2, mFrob2 (X_E c B1 k2)) +
          ∑ B1 ∈ B.powersetCard k2, ∑ B2 ∈ (B.powersetCard k2).erase B1,
            mInner (X_E c B1 k2) (X_E c B2 k2) := Finset.sum_add_distrib
      _ = _ := by
          congr 1
          have hfilt : ∀ B1 ∈ B.powersetCard k2,
              (B.powersetCard k2).erase B1 =
              (B.powersetCard k2).filter (fun B2 => (B1 ∩ B2).card = k2 - 1) := by
            intro B1 h1
            have h1' := Finset.mem_powersetCard.mp h1
            ext B2; simp only [Finset.mem_erase, Finset.mem_filter]
            constructor
            · rintro ⟨hne, h2⟩
              have h2' := Finset.mem_powersetCard.mp h2
              refine ⟨h2, ?_⟩
              have hun := Finset.card_le_card (Finset.union_subset h1'.1 h2'.1)
              have hinc := Finset.card_union_add_card_inter B1 B2
              rw [hBc] at hun
              rw [h1'.2, h2'.2] at hinc
              have hlt : (B1 ∩ B2).card < k2 := by
                by_contra hge
                have he1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
                  (show B1.card ≤ (B1 ∩ B2).card by rw [h1'.2]; omega)
                have he2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                  (show B2.card ≤ (B1 ∩ B2).card by rw [h2'.2]; omega)
                exact hne (he2.symm.trans he1)
              omega
            · rintro ⟨h2, hcard⟩
              refine ⟨?_, h2⟩
              rintro rfl; rw [Finset.inter_self, h1'.2] at hcard; omega
          rw [Finset.sum_congr rfl fun B1 h1 => by rw [hfilt B1 h1]]
          exact sum_powersetCard_inter_card_sub_one B (by omega)
            (fun B1 B2 => mInner (X_E c B1 k2) (X_E c B2 k2))
  -- Sum over B ∈ powR
  have hdiag_sum : ∑ B ∈ powR, ∑ B1 ∈ B.powersetCard k2, mFrob2 (X_E c B1 k2) ≤
      (m.choose (k2 + 1) : ℝ) * (((k2 : ℝ) + 1) * ((m : ℝ) + 1)) := by
    calc _ ≤ ∑ B ∈ powR, ∑ _B1 ∈ B.powersetCard k2, ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun B _ => Finset.sum_le_sum fun B1 hB1 =>
            mFrob2_X_E_le c hn ht (by omega) B1 (Finset.mem_powersetCard.mp hB1).2
      _ = (m.choose (k2 + 1) : ℝ) * (((k2 : ℝ) + 1) * ((m : ℝ) + 1)) := by
          have : ∀ B ∈ powR, ∑ _B1 ∈ B.powersetCard k2, ((m : ℝ) + 1) =
              ((k2 : ℝ) + 1) * ((m : ℝ) + 1) := fun B hB => by
            rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hB).2,
              Nat.choose_succ_self_right, nsmul_eq_mul]; push_cast; rfl
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff_sum : ∑ B ∈ powR, ∑ D ∈ B.powersetCard (k2 - 1),
        ∑ a ∈ B \ D, ∑ b ∈ (B \ D).erase a,
          mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) =
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
        ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
          mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) := by
    have hB_eq : ∀ D : Finset (Fin m), D.card = k2 - 1 →
        ∀ a ∈ Finset.univ \ D, ∀ b ∈ (Finset.univ \ D).erase a,
          (powR.filter (fun B => D ⊆ B ∧ a ∈ B ∧ b ∈ B)).card = 1 := by
      intro D hDc a ha b hbe
      have hb := Finset.mem_erase.mp hbe
      have haD := (Finset.mem_sdiff.mp ha).2
      have hbD := (Finset.mem_sdiff.mp hb.2).2
      have hset : powR.filter (fun B => D ⊆ B ∧ a ∈ B ∧ b ∈ B) = {insert a (insert b D)} := by
        ext B; simp only [powR, Finset.mem_filter, Finset.mem_powersetCard,
          Finset.subset_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hBc, hDB, haB, hbB⟩
          have hsub : insert a (insert b D) ⊆ B :=
            Finset.insert_subset haB (Finset.insert_subset hbB hDB)
          have hc : (insert a (insert b D)).card = k2 + 1 := by
            rw [Finset.card_insert_of_notMem (by simp [hb.1.symm, haD]),
              Finset.card_insert_of_notMem hbD, hDc]; omega
          exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
        · rintro rfl
          refine ⟨by rw [Finset.card_insert_of_notMem (by simp [hb.1.symm, haD]),
              Finset.card_insert_of_notMem hbD, hDc]; omega,
            (Finset.subset_insert b D).trans (Finset.subset_insert a _),
            Finset.mem_insert_self a _, Finset.mem_insert_of_mem (Finset.mem_insert_self b D)⟩
      rw [hset, Finset.card_singleton]
    -- Swap B to inside
    calc ∑ B ∈ powR, ∑ D ∈ B.powersetCard (k2 - 1),
            ∑ a ∈ B \ D, ∑ b ∈ (B \ D).erase a,
              mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2)
        = ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
            ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
              ((powR.filter (fun B => D ⊆ B ∧ a ∈ B ∧ b ∈ B)).card : ℝ) *
                mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) := by
            calc _ = ∑ B ∈ powR, ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
                      ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
                        if D ⊆ B ∧ a ∈ B ∧ b ∈ B then
                          mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) else 0 := by
                    refine Finset.sum_congr rfl fun B _ => ?_
                    have hsD : B.powersetCard (k2 - 1) =
                        ((Finset.univ : Finset (Fin m)).powersetCard (k2 - 1)).filter (fun D => D ⊆ B) := by
                      ext D; simp [Finset.mem_powersetCard, and_comm]
                    rw [hsD, Finset.sum_filter]
                    refine Finset.sum_congr rfl fun D _ => ?_
                    by_cases hDB : D ⊆ B
                    · rw [if_pos hDB]
                      have h1 : B \ D = (Finset.univ \ D).filter (fun a => a ∈ B) := by
                        ext a; simp [and_comm]
                      have h2 : ∀ a : Fin m, (B \ D).erase a =
                          ((Finset.univ \ D).erase a).filter (fun b => b ∈ B) := fun a => by
                        ext b; simp [and_comm, and_left_comm]
                      simp_rw [h2]
                      rw [h1, Finset.sum_filter]
                      refine Finset.sum_congr rfl fun a _ => ?_
                      by_cases haB : a ∈ B
                      · rw [if_pos haB, Finset.sum_filter]
                        refine Finset.sum_congr rfl fun b _ => by simp [hDB, haB]
                      · rw [if_neg haB]; exact (Finset.sum_eq_zero fun b _ => by simp [hDB, haB]).symm
                    · rw [if_neg hDB]
                      exact (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by simp [hDB]).symm
              _ = ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
                    ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
                      ∑ B ∈ powR, if D ⊆ B ∧ a ∈ B ∧ b ∈ B then
                        mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) else 0 := by
                    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                    Finset.sum_congr rfl fun _ _ => by
                      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun a ha =>
            Finset.sum_congr rfl fun b hb => by
              rw [hB_eq D (Finset.mem_powersetCard.mp hD).2 a ha b hb]; simp
  -- Bound off-diagonal sum using sum_X_E_insert_le and avg_moments_le!
  have hoff_ub : ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
        ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
          mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) ≤
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
        mFrob2 (mSum (Finset.univ \ D) (fun a => X_E c (insert a D) k2)) :=
    Finset.sum_le_sum fun D _ => by
      rw [mFrob2_mSum_eq]
      have hdrop : ∑ a ∈ Finset.univ \ D, ∑ b ∈ Finset.univ \ D,
            mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) =
          (∑ a ∈ Finset.univ \ D, mFrob2 (X_E c (insert a D) k2)) +
          ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
            mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [← Finset.add_sum_erase _ _ ha, mFrob2_eq_mInner_self]
      rw [hdrop]
      linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ \ D) => mFrob2_nonneg (X_E c (insert a D) k2)]
  have hcomp_sum : ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
        mFrob2 (mSum (Finset.univ \ D) (X_mat c)) =
      ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u1, mFrob2 (mSum U (X_mat c)) := by
    refine Finset.sum_bij (fun D _ => Finset.univ \ D) ?_ ?_ ?_ ?_
    · intro D hD
      rw [Finset.mem_powersetCard] at hD ⊢
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
        Finset.card_univ, Fintype.card_fin, hD.2]; omega
    · intro D1 _ D2 _ h
      ext x; have := congrArg (fun S => x ∈ S) h; simpa [not_iff_not] using this
    · intro U hU
      rw [Finset.mem_powersetCard] at hU
      refine ⟨Finset.univ \ U, ?_, by ext x; simp⟩
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
        Finset.card_univ, Fintype.card_fin, hU.2]; omega
    · intro _ _; rfl
  have hoff_fin : ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
        mFrob2 (mSum (Finset.univ \ D) (fun a => X_E c (insert a D) k2)) ≤
      (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) := by
    calc _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
              mFrob2 (mSum (Finset.univ \ D) (X_mat c)) :=
            Finset.sum_le_sum fun D hD => by
              have h := sum_X_E_insert_le c hn ht (by omega) D (Finset.mem_powersetCard.mp hD).2
              have hUc : (Finset.univ \ D).card = u1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                  Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega
              dsimp only at h
              rw [mFrob2_mSmul] at h
              have : (u1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : u1 ≠ 0)
              simpa only [hUc, one_div, inv_pow, ← mul_assoc,
                mul_inv_cancel₀ (pow_ne_zero 2 this), one_mul] using h
      _ = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u1, mFrob2 (mSum U (X_mat c)) := hcomp_sum
      _ ≤ _ := by
          have hm1 := (avg_moments_le c hn hm5 ht (u := u1) (by omega) hu1_le).1
          have hden_pos : (0 : ℝ) < (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 := by
            have : 0 < m.choose u1 := Nat.choose_pos (by omega)
            positivity
          rw [mul_comm]; exact (div_le_iff₀ hden_pos).mp hm1
  -- Combine diagonal + off-diagonal!
  have hcomb_ratio : (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 /
      ((m.choose (k2 + 1) : ℝ) * ((k2 : ℝ) + 1) ^ 2) =
      ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) := by
    have hsym : m.choose u1 = m.choose (k2 - 1) := by
      rw [show u1 = m - (k2 - 1) by omega]; exact Nat.choose_symm (by omega)
    have hrel : (k2 + 1) * k2 * m.choose (k2 + 1) = u1 * (u1 - 1) * m.choose (k2 - 1) := by
      have c1 := Nat.choose_succ_right_eq m k2
      have c2 := Nat.choose_succ_right_eq m (k2 - 1)
      rw [show k2 - 1 + 1 = k2 by omega, show m - (k2 - 1) = u1 by omega] at c2
      rw [show m - k2 = u1 - 1 by omega] at c1
      nlinarith
    have hrel_r : ((k2 : ℝ) + 1) * (k2 : ℝ) * (m.choose (k2 + 1) : ℝ) =
        (u1 : ℝ) * ((u1 : ℝ) - 1) * (m.choose u1 : ℝ) := by
      rw [hsym]
      have hu1sub : ((u1 - 1 : ℕ) : ℝ) = (u1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h : (((k2 + 1) * k2 * m.choose (k2 + 1) : ℕ) : ℝ) =
          ((u1 * (u1 - 1) * m.choose (k2 - 1) : ℕ) : ℝ) := by exact_mod_cast hrel
      push_cast at h; rw [hu1sub] at h; exact h
    have hC_pos : (0 : ℝ) < (m.choose (k2 + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
    have hu1m1 : (0 : ℝ) < (u1 : ℝ) - 1 := by linarith [show (4 : ℝ) ≤ u1 by exact_mod_cast hu1_ge]
    field_simp [hC_pos.ne', hr2_pos.ne', hu1m1.ne']
    have hmul := congrArg (fun x => ((k2 : ℝ) + 1) * (u1 : ℝ) * x) hrel_r
    linarith [hmul]
  have hC_pos : (0 : ℝ) < (m.choose (k2 + 1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  rw [Finset.sum_congr rfl hF_exp, ← Finset.mul_sum, Finset.sum_add_distrib, hoff_sum]
  calc (1 / ((k2 : ℝ) + 1) ^ 2) *
          ((∑ B ∈ powR, ∑ B1 ∈ B.powersetCard k2, mFrob2 (X_E c B1 k2)) +
            ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k2 - 1),
              ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
                mInner (X_E c (insert a D) k2) (X_E c (insert b D) k2)) /
          (m.choose (k2 + 1) : ℝ)
      ≤ (1 / ((k2 : ℝ) + 1) ^ 2) *
          ((m.choose (k2 + 1) : ℝ) * (((k2 : ℝ) + 1) * ((m : ℝ) + 1)) +
            (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 *
              (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) /
          (m.choose (k2 + 1) : ℝ) := by
        gcongr; exact hoff_ub.trans hoff_fin
    _ = ((m : ℝ) + 1) / ((k2 : ℝ) + 1) +
          ((m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 /
            ((m.choose (k2 + 1) : ℝ) * ((k2 : ℝ) + 1) ^ 2)) *
            (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) := by
        field_simp [hC_pos.ne', hr2_pos.ne']
    _ = ubF1 m k2 := by rw [hcomb_ratio]; rfl

/-! ### Section 4b: Matrix-List Products, 2-Slot Insertion, `avg_F2_le`, and `avg_F_le_of_subset` -/

noncomputable def matListProd {n : ℕ} : ∀ {k : ℕ}, (Fin k → Mat n) → Mat n
  | 0, _ => mId n
  | _ + 1, F => mMul (F 0) (matListProd (fun i => F i.succ))

private lemma matListProd_cast {n k₁ k₂ : ℕ} (h : k₁ = k₂) (G : Fin k₂ → Mat n) :
    matListProd (fun i : Fin k₁ => G (i.cast h)) = matListProd G := by
  subst h; rfl

private lemma walkProd_eq_matListProd {n m t : ℕ} (c : BalancedColoring n m t) :
    ∀ {k : ℕ} (f : Fin k → Fin m), walkProd c f = matListProd (fun i => colorMat c (f i))
  | 0, _ => rfl
  | _ + 1, f => by simp only [walkProd, matListProd, walkProd_eq_matListProd c]

private lemma isDoublyStoch_matListProd {n : ℕ} :
    ∀ {k : ℕ} (G : Fin k → Mat n), (∀ i, IsDoublyStoch (G i)) → IsDoublyStoch (matListProd G)
  | 0, _, _ => isDoublyStoch_mId n
  | _ + 1, G, hG => isDoublyStoch_mMul (hG 0) (isDoublyStoch_matListProd (fun i => G i.succ) fun i => hG i.succ)

private lemma mMul_ds_matListProd_projPi {n : ℕ} {k : ℕ} (G : Fin k → Mat n)
    (hG : ∀ i, IsDoublyStoch (G i)) :
    mMul (matListProd G) (projPi n) = mMul (projPi n) (matListProd G) :=
  mMul_ds_projPi (isDoublyStoch_matListProd G hG)

private lemma matListProd_spliceAt {n : ℕ} :
    ∀ {k : ℕ} (p : Fin (k + 1)) (G : Fin k → Mat n) (A : Mat n),
      matListProd (spliceAt p G A) =
        mMul (matListProd (fun i : Fin p.val => G ⟨i.val, by omega⟩))
          (mMul A (matListProd (fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩)))
  | 0, p, G, A => by
      have hp : p = 0 := Fin.eq_zero p
      subst hp; simp [spliceAt, matListProd, mId_mMul, mMul_mId]
  | k + 1, p, G, A => by
      refine Fin.cases ?_ ?_ p
      · simp only [spliceAt, Fin.insertNth_zero, Fin.val_zero, matListProd, mId_mMul]
        change mMul A (matListProd (fun i : Fin (k + 1) => G i)) =
          mMul A (matListProd (fun i : Fin (k + 1 - 0) => G ⟨0 + i.val, by omega⟩))
        exact congrArg (mMul A) (congrArg matListProd (funext fun i => congrArg G (Fin.ext (Nat.zero_add _).symm)))
      · intro q
        have h0 : spliceAt q.succ G A 0 = G 0 := by
          unfold spliceAt
          exact @Fin.insertNth_apply_succAbove (k + 1) (fun _ => Mat n) q.succ A G 0
        have htail : (fun i : Fin (k + 1) => spliceAt q.succ G A i.succ) =
            spliceAt q (fun i : Fin k => G i.succ) A := by
          funext i; unfold spliceAt
          by_cases hi : i = q
          · subst hi; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          · rcases Fin.exists_succAbove_eq hi with ⟨s, rfl⟩
            have hss : q.succ.succAbove s.succ = (q.succAbove s).succ := by
              unfold Fin.succAbove
              by_cases hsq : s.castSucc < q
              · rw [if_pos hsq, if_pos (by simpa using hsq)]; rfl
              · rw [if_neg hsq, if_neg (by simpa using hsq)]
            rw [← hss, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        have hrec := matListProd_spliceAt q (fun i : Fin k => G i.succ) A
        change mMul (spliceAt q.succ G A 0) (matListProd (fun i : Fin (k + 1) => spliceAt q.succ G A i.succ)) = _
        rw [h0, htail, hrec]
        have hL : matListProd (fun i : Fin (q.val + 1) => G ⟨i.val, by omega⟩) =
            mMul (G 0) (matListProd (fun i : Fin q.val => G ⟨i.val + 1, by omega⟩)) := rfl
        have hR : matListProd (fun i : Fin (k - q.val) => G ⟨q.val + i.val + 1, by omega⟩) =
            matListProd (fun i : Fin (k + 1 - (q.val + 1)) => G ⟨q.val + 1 + i.val, by omega⟩) := by
          have he : k - q.val = k + 1 - (q.val + 1) := by omega
          rw [← matListProd_cast he]
          exact congrArg matListProd (funext fun i => congrArg G (Fin.ext (by dsimp; omega)))
        simp only [Fin.val_succ, hL, mMul_assoc]
        exact congrArg (mMul (G 0))
          (congrArg (mMul (matListProd (fun i : Fin q.val => G ⟨i.val + 1, by omega⟩)))
            (congrArg (mMul A) hR))

/-- Commute `Π` through doubly-stochastic factors in a single-slot splice! -/
private lemma mMul_projPi_matListProd_spliceAt {n k : ℕ} (_hn : 0 < n)
    (p : Fin (k + 1)) (G : Fin k → Mat n) (hG : ∀ i, IsDoublyStoch (G i)) (A : Mat n) :
    mMul (projPi n) (mMul (matListProd (spliceAt p G A)) (projPi n)) =
      matListProd (spliceAt p G (mMul (projPi n) (mMul A (projPi n)))) := by
  rw [matListProd_spliceAt p G A, matListProd_spliceAt p G _]
  have hPL := isDoublyStoch_matListProd (fun i : Fin p.val => G ⟨i.val, by omega⟩) (fun _ => hG _)
  have hPR := isDoublyStoch_matListProd (fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩) (fun _ => hG _)
  calc mMul (projPi n) (mMul (mMul (matListProd fun i : Fin p.val => G ⟨i.val, by omega⟩)
          (mMul A (matListProd fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩))) (projPi n))
      = mMul (mMul (projPi n) (matListProd fun i : Fin p.val => G ⟨i.val, by omega⟩))
          (mMul A (mMul (matListProd fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩) (projPi n))) := by
            simp only [mMul_assoc]
    _ = mMul (mMul (matListProd fun i : Fin p.val => G ⟨i.val, by omega⟩) (projPi n))
          (mMul A (mMul (projPi n) (matListProd fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩))) := by
            rw [mMul_ds_projPi hPL, mMul_ds_projPi hPR]
    _ = _ := by simp only [mMul_assoc]

/-- Helper: splitting `spliceAt p G M` on the right segment `[q, k+1)` when `q ≤ p`. -/
private lemma matListProd_spliceAt_right {n k : ℕ} (q : Fin (k + 2)) (p : Fin (k + 1))
    (hqp : q.val ≤ p.val) (G : Fin k → Mat n) (M : Mat n) :
    let p' : Fin (k - q.val + 1) := ⟨p.val - q.val, by omega⟩
    let G' : Fin (k - q.val) → Mat n := fun i => G ⟨q.val + i.val, by omega⟩
    matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G M ⟨q.val + i.val, by omega⟩) =
      matListProd (spliceAt p' G' M) := by
  intro p' G'
  have heq : (fun i : Fin (k + 1 - q.val) => spliceAt p G M ⟨q.val + i.val, by omega⟩) =
      fun i : Fin (k + 1 - q.val) => spliceAt p' G' M (i.cast (by omega)) := by
    funext i
    by_cases hi : i.val = p.val - q.val
    · have h1 : (⟨q.val + i.val, by omega⟩ : Fin (k + 1)) = p := Fin.ext (by change q.val + i.val = p.val; omega)
      have h2 : i.cast (by omega : k + 1 - q.val = k - q.val + 1) = p' := Fin.ext (by change i.val = p.val - q.val; omega)
      rw [h1, h2, spliceAt, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hne1 : (⟨q.val + i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h =>
        hi (by have hv : q.val + i.val = p.val := congrArg Fin.val h; omega)
      have hne2 : i.cast (by omega : k + 1 - q.val = k - q.val + 1) ≠ p' := fun h =>
        hi (by have hv : i.val = p.val - q.val := congrArg Fin.val h; omega)
      rcases Fin.exists_succAbove_eq hne1 with ⟨s1, hs1⟩
      rcases Fin.exists_succAbove_eq hne2 with ⟨s2, hs2⟩
      rw [← hs1, ← hs2, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      refine congrArg G (Fin.ext ?_)
      have hv1 : (p.succAbove s1).val = q.val + i.val := congrArg Fin.val hs1
      have hv2 : (p'.succAbove s2).val = i.val := congrArg Fin.val hs2
      change s1.val = q.val + s2.val
      unfold Fin.succAbove at hv1 hv2
      split_ifs at hv1 hv2 with h1 h2 h2
      · change s1.val = q.val + i.val at hv1; change s2.val = i.val at hv2; omega
      · change s1.val = q.val + i.val at hv1; change s2.val + 1 = i.val at hv2
        change s1.val < p.val at h1; change ¬ (s2.val < p.val - q.val) at h2; omega
      · change s1.val + 1 = q.val + i.val at hv1; change s2.val = i.val at hv2
        change ¬ (s1.val < p.val) at h1; change s2.val < p.val - q.val at h2; omega
      · change s1.val + 1 = q.val + i.val at hv1; change s2.val + 1 = i.val at hv2; omega
  rw [heq]; exact matListProd_cast (by omega) _

/-- Helper: splitting `spliceAt p G M` on the left segment `[0, q)` when `p < q`. -/
private lemma matListProd_spliceAt_left {n k : ℕ} (q : Fin (k + 2)) (p : Fin (k + 1))
    (hpq : p.val < q.val) (G : Fin k → Mat n) (M : Mat n) :
    let p' : Fin ((q.val - 1) + 1) := ⟨p.val, by omega⟩
    let G' : Fin (q.val - 1) → Mat n := fun i => G ⟨i.val, by omega⟩
    matListProd (fun i : Fin q.val => spliceAt p G M ⟨i.val, by omega⟩) =
      matListProd (spliceAt p' G' M) := by
  intro p' G'
  have heq : (fun i : Fin q.val => spliceAt p G M ⟨i.val, by omega⟩) =
      fun i : Fin q.val => spliceAt p' G' M (i.cast (by omega)) := by
    funext i
    by_cases hi : i.val = p.val
    · have h1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = p := Fin.ext hi
      have h2 : i.cast (by omega : q.val = (q.val - 1) + 1) = p' := Fin.ext hi
      rw [h1, h2, spliceAt, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · have hne1 : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => hi (congrArg Fin.val h)
      have hne2 : i.cast (by omega : q.val = (q.val - 1) + 1) ≠ p' := fun h => hi (congrArg Fin.val h)
      rcases Fin.exists_succAbove_eq hne1 with ⟨s1, hs1⟩
      rcases Fin.exists_succAbove_eq hne2 with ⟨s2, hs2⟩
      rw [← hs1, ← hs2, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      refine congrArg G (Fin.ext ?_)
      have hv1 : (p.succAbove s1).val = i.val := congrArg Fin.val hs1
      have hv2 : (p'.succAbove s2).val = i.val := congrArg Fin.val hs2
      change s1.val = s2.val
      unfold Fin.succAbove at hv1 hv2
      split_ifs at hv1 hv2 with h1 h2 h2
      · change s1.val = i.val at hv1; change s2.val = i.val at hv2; omega
      · change s1.val = i.val at hv1; change s2.val + 1 = i.val at hv2
        change s1.val < p.val at h1; change ¬ (s2.val < p.val) at h2; omega
      · change s1.val + 1 = i.val at hv1; change s2.val = i.val at hv2
        change ¬ (s1.val < p.val) at h1; change s2.val < p.val at h2; omega
      · change s1.val + 1 = i.val at hv1; change s2.val + 1 = i.val at hv2; omega
  rw [heq]; exact matListProd_cast (by omega) _

/-- Commute `Π` through doubly-stochastic factors in a 2-slot splice (BOTH slots get projected when `A, B` are DS!). -/
private lemma mMul_projPi_matListProd_spliceAt2 {n k : ℕ} (hn : 0 < n)
    (q : Fin (k + 2)) (p : Fin (k + 1)) (G : Fin k → Mat n) (hG : ∀ i, IsDoublyStoch (G i))
    {A B : Mat n} (hA : IsDoublyStoch A) (hB : IsDoublyStoch B) :
    mMul (projPi n) (mMul (matListProd (spliceAt q (spliceAt p G A) B)) (projPi n)) =
      matListProd (spliceAt q (spliceAt p G (mMul (projPi n) (mMul A (projPi n))))
        (mMul (projPi n) (mMul B (projPi n)))) := by
  have hpiA : mMul (projPi n) (mMul A (projPi n)) = mMul (projPi n) A := by
    rw [mMul_ds_projPi hA, ← mMul_assoc, mMul_projPi_self hn]
  have hpiB : mMul (projPi n) (mMul B (projPi n)) = mMul B (projPi n) := by
    rw [← mMul_assoc, ← mMul_ds_projPi hB, mMul_assoc, mMul_projPi_self hn]
  rw [matListProd_spliceAt q (spliceAt p G A) B,
      matListProd_spliceAt q (spliceAt p G (mMul (projPi n) (mMul A (projPi n))))
        (mMul (projPi n) (mMul B (projPi n)))]
  by_cases hqp : q.val ≤ p.val
  · let PL := matListProd (fun i : Fin q.val => spliceAt p G A ⟨i.val, by omega⟩)
    have hPL_ds : IsDoublyStoch PL := isDoublyStoch_matListProd _ fun i => by
      have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
        have hv : i.val = p.val := congrArg Fin.val h; omega
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG s
    have hL_eq : (fun i : Fin q.val => spliceAt p G A ⟨i.val, by omega⟩) =
        (fun i : Fin q.val => spliceAt p G (mMul (projPi n) (mMul A (projPi n))) ⟨i.val, by omega⟩) := by
      funext i
      have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
        have hv : i.val = p.val := congrArg Fin.val h; omega
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    let p' : Fin (k - q.val + 1) := ⟨p.val - q.val, by omega⟩
    let G' : Fin (k - q.val) → Mat n := fun i => G ⟨q.val + i.val, by omega⟩
    rw [← hL_eq, matListProd_spliceAt_right q p hqp G A,
        matListProd_spliceAt_right q p hqp G (mMul (projPi n) (mMul A (projPi n)))]
    have hmid := mMul_projPi_matListProd_spliceAt hn p' G' (fun _ => hG _) A
    have hpr_ds : IsDoublyStoch (matListProd (spliceAt p' G' A)) :=
      isDoublyStoch_matListProd _ fun r => by
        by_cases hr : r = p'
        · rw [hr, spliceAt, Fin.insertNth_apply_same]; exact hA
        · rcases Fin.exists_succAbove_eq hr with ⟨s, hs⟩
          rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG _
    have hmid_ds : mMul (projPi n) (mMul (matListProd (spliceAt p' G' A)) (projPi n)) =
        mMul (matListProd (spliceAt p' G' A)) (projPi n) := by
      rw [← mMul_assoc, ← mMul_ds_projPi hpr_ds, mMul_assoc, mMul_projPi_self hn]
    calc mMul (projPi n) (mMul (mMul PL (mMul B (matListProd (spliceAt p' G' A)))) (projPi n))
        = mMul PL (mMul (mMul (projPi n) B) (mMul (matListProd (spliceAt p' G' A)) (projPi n))) := by
            simp only [mMul_assoc]; rw [← mMul_assoc (projPi n) PL, ← mMul_ds_projPi hPL_ds]; simp only [mMul_assoc]
      _ = mMul PL (mMul (mMul B (projPi n)) (mMul (projPi n) (mMul (matListProd (spliceAt p' G' A)) (projPi n)))) := by
            rw [hmid_ds, ← mMul_ds_projPi hB, mMul_assoc B (projPi n) _]
      _ = mMul PL (mMul (mMul (projPi n) (mMul B (projPi n)))
            (matListProd (spliceAt p' G' (mMul (projPi n) (mMul A (projPi n)))))) := by
            rw [hpiB, hmid]
  · let PR := matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G A ⟨q.val + i.val, by omega⟩)
    have hPR_ds : IsDoublyStoch PR := isDoublyStoch_matListProd _ fun i => by
      have hne : (⟨q.val + i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
        have hv : q.val + i.val = p.val := congrArg Fin.val h; omega
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG s
    have hR_eq : (fun i : Fin (k + 1 - q.val) => spliceAt p G A ⟨q.val + i.val, by omega⟩) =
        (fun i : Fin (k + 1 - q.val) => spliceAt p G (mMul (projPi n) (mMul A (projPi n))) ⟨q.val + i.val, by omega⟩) := by
      funext i
      have hne : (⟨q.val + i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
        have hv : q.val + i.val = p.val := congrArg Fin.val h; omega
      rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
      rw [← hs, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
    let p' : Fin ((q.val - 1) + 1) := ⟨p.val, by omega⟩
    let G' : Fin (q.val - 1) → Mat n := fun i => G ⟨i.val, by omega⟩
    rw [← hR_eq, matListProd_spliceAt_left q p (by omega) G A,
        matListProd_spliceAt_left q p (by omega) G (mMul (projPi n) (mMul A (projPi n)))]
    have hmid := mMul_projPi_matListProd_spliceAt hn p' G' (fun _ => hG _) A
    have hpl_ds : IsDoublyStoch (matListProd (spliceAt p' G' A)) :=
      isDoublyStoch_matListProd _ fun r => by
        by_cases hr : r = p'
        · rw [hr, spliceAt, Fin.insertNth_apply_same]; exact hA
        · rcases Fin.exists_succAbove_eq hr with ⟨s, hs⟩
          rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG _
    calc mMul (projPi n) (mMul (mMul (matListProd (spliceAt p' G' A)) (mMul B PR)) (projPi n))
        = mMul (mMul (projPi n) (matListProd (spliceAt p' G' A))) (mMul B (mMul PR (projPi n))) := by
            simp only [mMul_assoc]
      _ = mMul (mMul (projPi n) (matListProd (spliceAt p' G' A))) (mMul (mMul B (projPi n)) PR) := by
            rw [mMul_ds_projPi hPR_ds]; simp only [mMul_assoc]
      _ = mMul (mMul (projPi n) (mMul (matListProd (spliceAt p' G' A)) (projPi n))) (mMul (mMul (projPi n) (mMul B (projPi n))) PR) := by
            have h1 : mMul (projPi n) (mMul (matListProd (spliceAt p' G' A)) (projPi n)) =
                mMul (projPi n) (matListProd (spliceAt p' G' A)) := by
              rw [mMul_ds_projPi hpl_ds, ← mMul_assoc, mMul_projPi_self hn]
            rw [h1, hpiB]
      _ = mMul (matListProd (spliceAt p' G' (mMul (projPi n) (mMul A (projPi n)))))
            (mMul (mMul (projPi n) (mMul B (projPi n))) PR) := by
            rw [hmid]

/-- **2-Slot Frobenius Bound (symmetric, zero spectral theory!)**:
works identically whether `q ≤ p` or `p < q`! -/
private lemma mFrob2_matListProd_spliceAt2_le {n k : ℕ} (hn : 0 < n)
    (q : Fin (k + 2)) (p : Fin (k + 1)) (G : Fin k → Mat n) (hG : ∀ i, IsDoublyStoch (G i))
    {S B : Mat n} (hS : mTrans S = S) (hB : mTrans B = B) (r : ℝ) :
    let A := mAdd S (mSmul r (projPi n))
    mFrob2 (matListProd (spliceAt q (spliceAt p G A) B)) ≤
      ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) * mFrob2 B := by
  intro A
  rw [matListProd_spliceAt q (spliceAt p G A) B]
  by_cases hqp : q.val ≤ p.val
  · have hPL_ds : IsDoublyStoch (matListProd (fun i : Fin q.val => spliceAt p G A ⟨i.val, by omega⟩)) :=
      isDoublyStoch_matListProd _ fun i => by
        have hne : (⟨i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
          have hv : i.val = p.val := congrArg Fin.val h; omega
        rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
        rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG s
    let p' : Fin (k + 1 - q.val) := ⟨p.val - q.val, by omega⟩
    have hsplit_R : matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G A ⟨q.val + i.val, by omega⟩) =
        mMul (matListProd (fun i : Fin p'.val => G ⟨q.val + i.val, by omega⟩))
          (mMul A (matListProd (fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩))) := by
      let p'' : Fin (k - q.val + 1) := ⟨p.val - q.val, by omega⟩
      let G'' : Fin (k - q.val) → Mat n := fun i => G ⟨q.val + i.val, by omega⟩
      rw [matListProd_spliceAt_right q p hqp G A, matListProd_spliceAt p'' G'' A]
      congr 1; congr 1
      have he : k - q.val - p''.val = k - p.val := by change k - q.val - (p.val - q.val) = k - p.val; omega
      rw [← matListProd_cast he]
      exact congrArg matListProd (funext fun i => congrArg G (Fin.ext (by change q.val + (p.val - q.val + i.val) = p.val + i.val; omega)))
    rw [hsplit_R]
    set P0 := matListProd (fun i : Fin q.val => spliceAt p G A ⟨i.val, by omega⟩)
    set P1 := matListProd (fun i : Fin p'.val => G ⟨q.val + i.val, by omega⟩)
    set P2 := matListProd (fun i : Fin (k - p.val) => G ⟨p.val + i.val, by omega⟩)
    have hP1 : IsDoublyStoch P1 := isDoublyStoch_matListProd _ fun _ => hG _
    have hP2 : IsDoublyStoch P2 := isDoublyStoch_matListProd _ fun _ => hG _
    have hA_symm : mTrans A = A := by simp only [A, mTrans_mAdd, hS, mTrans_mSmul, mTrans_projPi]
    calc mFrob2 (mMul P0 (mMul B (mMul P1 (mMul A P2))))
        ≤ mFrob2 (mMul B (mMul P1 (mMul A P2))) := mFrob2_mMul_left_le_of_ds hPL_ds _
      _ ≤ mFrob2 (mMul (mMul B P1) A) := by
            rw [show mMul B (mMul P1 (mMul A P2)) = mMul (mMul (mMul B P1) A) P2 by simp only [mMul_assoc]]
            exact mFrob2_mMul_right_le_of_ds _ hP2
      _ = mFrob2 (mMul A (mMul (mTrans P1) B)) := by
            rw [← mFrob2_mTrans, mTrans_mMul, mTrans_mMul, hA_symm, hB]
      _ ≤ ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) *
            mFrob2 (mMul (mTrans P1) B) := mFrob2_mMul_add_projPi_le hn hS r _
      _ ≤ ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) * mFrob2 B :=
            mul_le_mul_of_nonneg_left (mFrob2_mMul_left_le_of_ds (isDoublyStoch_mTrans hP1) B)
              (by positivity)
  · have hPR_ds : IsDoublyStoch (matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G A ⟨q.val + i.val, by omega⟩)) :=
      isDoublyStoch_matListProd _ fun i => by
        have hne : (⟨q.val + i.val, by omega⟩ : Fin (k + 1)) ≠ p := fun h => by
          have hv : q.val + i.val = p.val := congrArg Fin.val h; omega
        rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
        rw [← hs, spliceAt, Fin.insertNth_apply_succAbove]; exact hG s
    let p'' : Fin ((q.val - 1) + 1) := ⟨p.val, by omega⟩
    let G'' : Fin (q.val - 1) → Mat n := fun i => G ⟨i.val, by omega⟩
    have hsplit_L : matListProd (fun i : Fin q.val => spliceAt p G A ⟨i.val, by omega⟩) =
        mMul (matListProd (fun i : Fin p''.val => G ⟨i.val, by omega⟩))
          (mMul A (matListProd (fun i : Fin ((q.val - 1) - p''.val) => G ⟨p''.val + i.val, by omega⟩))) := by
      rw [matListProd_spliceAt_left q p (by omega) G A, matListProd_spliceAt p'' G'' A]
    rw [hsplit_L]
    set P0 := matListProd (fun i : Fin p''.val => G ⟨i.val, by omega⟩)
    set P1 := matListProd (fun i : Fin ((q.val - 1) - p''.val) => G ⟨p''.val + i.val, by omega⟩)
    set P2 := matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G A ⟨q.val + i.val, by omega⟩)
    have hP0 : IsDoublyStoch P0 := isDoublyStoch_matListProd _ fun _ => hG _
    have hP1 : IsDoublyStoch P1 := isDoublyStoch_matListProd _ fun _ => hG _
    calc mFrob2 (mMul (mMul P0 (mMul A P1)) (mMul B P2))
        = mFrob2 (mMul P0 (mMul (mMul A (mMul P1 B)) P2)) := by simp only [mMul_assoc]
      _ ≤ mFrob2 (mMul (mMul A (mMul P1 B)) P2) := mFrob2_mMul_left_le_of_ds hP0 _
      _ ≤ mFrob2 (mMul A (mMul P1 B)) := mFrob2_mMul_right_le_of_ds _ hPR_ds
      _ ≤ ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) *
            mFrob2 (mMul P1 B) := mFrob2_mMul_add_projPi_le hn hS r _
      _ ≤ ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul S S) (mMul S S))) + 17 * r ^ 2) * mFrob2 B :=
            mul_le_mul_of_nonneg_left (mFrob2_mMul_left_le_of_ds hP1 B) (by positivity)

/-- Diagonal 2-slot bound: `‖slot2(G, X_a, X_a)‖_F² ≤ m` for ALL balanced colorings, ALL `t ≥ 1`. -/
private lemma mFrob2_matListProd_spliceAt2_X_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 0 < t) (q : Fin (k + 2)) (p : Fin (k + 1))
    (G : Fin k → Mat n) (hG : ∀ i, IsDoublyStoch (G i)) (a : Fin m) :
    mFrob2 (matListProd (spliceAt q (spliceAt p G (X_mat c a)) (X_mat c a))) ≤ (m : ℝ) := by
  have hn_pos : 0 < n := by omega
  have hvec : ∀ (v : Fin n → ℝ), ∑ i : Fin n, (∑ j : Fin n, X_mat c a i j * v j) ^ 2 ≤
      ∑ j : Fin n, (v j) ^ 2 := fun v => by
    have hX : ∀ i, ∑ j : Fin n, X_mat c a i j * v j =
        ∑ j : Fin n, colorMat c a i j * (∑ l : Fin n, projPi n j l * v l) := fun i => by
      simp only [X_mat_eq_mul_projPi c hn_pos ht a, mMul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp_rw [hX]
    exact (vec_norm2_mMul_le_of_ds (isDoublyStoch_colorMat c ht a) _).trans
      (vec_norm2_mMul_projPi_le hn_pos v)
  have hmul : ∀ M : Mat n, mFrob2 (mMul (X_mat c a) M) ≤ mFrob2 M := fun M => by
    simp only [mFrob2, mMul]; rw [Finset.sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (∑ l : Fin n, X_mat c a i l * M l j) ^ 2
        ≤ ∑ j : Fin n, ∑ l : Fin n, (M l j) ^ 2 :=
          Finset.sum_le_sum fun j _ => hvec (fun l => M l j)
      _ = _ := Finset.sum_comm
  have hmul_r : ∀ M : Mat n, mFrob2 (mMul M (X_mat c a)) ≤ mFrob2 M := fun M => by
    rw [← mFrob2_mTrans, mTrans_mMul, mTrans_X_mat]
    exact (hmul (mTrans M)).trans (by rw [mFrob2_mTrans])
  rw [matListProd_spliceAt q (spliceAt p G (X_mat c a)) (X_mat c a)]
  have hds_skip : ∀ (s : Finset (Fin (k + 1))) (r : Fin (k + 1)), r ≠ p →
      IsDoublyStoch (spliceAt p G (X_mat c a) r) := fun _ r hr => by
    rcases Fin.exists_succAbove_eq hr with ⟨idx, hidx⟩
    rw [← hidx, spliceAt, Fin.insertNth_apply_succAbove]; exact hG idx
  by_cases hqp : q.val ≤ p.val
  · have hPL : IsDoublyStoch (matListProd (fun i : Fin q.val => spliceAt p G (X_mat c a) ⟨i.val, by omega⟩)) :=
      isDoublyStoch_matListProd _ fun i => hds_skip ∅ _ (fun h => by
        have := congrArg Fin.val h; dsimp at this; omega)
    let p'' : Fin (k - q.val + 1) := ⟨p.val - q.val, by omega⟩
    let G'' : Fin (k - q.val) → Mat n := fun i => G ⟨q.val + i.val, by omega⟩
    have hR : matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G (X_mat c a) ⟨q.val + i.val, by omega⟩) =
        matListProd (spliceAt p'' G'' (X_mat c a)) :=
      matListProd_spliceAt_right q p hqp G (X_mat c a)
    rw [hR, matListProd_spliceAt p'' G'' (X_mat c a)]
    calc _ ≤ mFrob2 (mMul (X_mat c a) (mMul (matListProd _) (mMul (X_mat c a) (matListProd _)))) :=
            mFrob2_mMul_left_le_of_ds hPL _
      _ ≤ mFrob2 (mMul (matListProd _) (mMul (X_mat c a) (matListProd _))) := hmul _
      _ ≤ mFrob2 (mMul (X_mat c a) (matListProd _)) :=
            mFrob2_mMul_left_le_of_ds (isDoublyStoch_matListProd _ fun _ => hG _) _
      _ ≤ mFrob2 (X_mat c a) :=
            mFrob2_mMul_right_le_of_ds _ (isDoublyStoch_matListProd _ fun _ => hG _)
      _ ≤ (m : ℝ) := mFrob2_X_mat_le c hn ht a
  · have hPR : IsDoublyStoch (matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G (X_mat c a) ⟨q.val + i.val, by omega⟩)) :=
      isDoublyStoch_matListProd _ fun i => hds_skip ∅ _ (fun h => by
        have := congrArg Fin.val h; dsimp at this; omega)
    let p'' : Fin ((q.val - 1) + 1) := ⟨p.val, by omega⟩
    let G'' : Fin (q.val - 1) → Mat n := fun i => G ⟨i.val, by omega⟩
    have hL : matListProd (fun i : Fin q.val => spliceAt p G (X_mat c a) ⟨i.val, by omega⟩) =
        matListProd (spliceAt p'' G'' (X_mat c a)) :=
      matListProd_spliceAt_left q p (by omega) G (X_mat c a)
    rw [hL, matListProd_spliceAt p'' G'' (X_mat c a)]
    calc _ ≤ mFrob2 (mMul (mMul (matListProd _) (mMul (X_mat c a) (matListProd _))) (X_mat c a)) := by
            have hassoc : mMul (mMul (matListProd (fun i : Fin p''.val => G ⟨i.val, by omega⟩))
                (mMul (X_mat c a) (matListProd (fun i : Fin ((q.val - 1) - p''.val) => G ⟨p''.val + i.val, by omega⟩))))
                (mMul (X_mat c a) (matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G (X_mat c a) ⟨q.val + i.val, by omega⟩))) =
              mMul (mMul (mMul (matListProd (fun i : Fin p''.val => G ⟨i.val, by omega⟩))
                (mMul (X_mat c a) (matListProd (fun i : Fin ((q.val - 1) - p''.val) => G ⟨p''.val + i.val, by omega⟩))))
                (X_mat c a)) (matListProd (fun i : Fin (k + 1 - q.val) => spliceAt p G (X_mat c a) ⟨q.val + i.val, by omega⟩)) := by
              simp only [mMul_assoc]
            rw [hassoc]; exact mFrob2_mMul_right_le_of_ds _ hPR
      _ ≤ mFrob2 (mMul (matListProd _) (mMul (X_mat c a) (matListProd _))) := hmul_r _
      _ ≤ mFrob2 (mMul (X_mat c a) (matListProd _)) :=
            mFrob2_mMul_left_le_of_ds (isDoublyStoch_matListProd _ fun _ => hG _) _
      _ ≤ mFrob2 (X_mat c a) :=
            mFrob2_mMul_right_le_of_ds _ (isDoublyStoch_matListProd _ fun _ => hG _)
      _ ≤ (m : ℝ) := mFrob2_X_mat_le c hn ht a

/-- **3-line 2-Slot Tuple Decomposition** (iterates `sum_ordTuples_insert` twice!). -/
private lemma sum_ordTuples_insert2 {m k'' : ℕ} {D : Finset (Fin m)} (hD : D.card = k'')
    {a b : Fin m} (haD : a ∉ D) (hbD : b ∉ D) (hab : a ≠ b) (F : (Fin (k'' + 2) → Fin m) → ℝ) :
    ∑ f ∈ ordTuples (insert b (insert a D)) (k'' + 2), F f =
      ∑ q : Fin (k'' + 2), ∑ p : Fin (k'' + 1), ∑ g ∈ ordTuples D k'',
        F (spliceAt q (spliceAt p g a) b) := by
  have hb_in : b ∉ insert a D := by simp [hab.symm, hbD]
  have hcard : (insert a D).card = k'' + 1 := by rw [Finset.card_insert_of_notMem haD, hD]
  rw [sum_ordTuples_insert hcard hb_in F]
  exact Finset.sum_congr rfl fun q _ => sum_ordTuples_insert hD haD (fun h => F (spliceAt q h b))

/-- **2-Slot Insertion Bound (Young `q = 16`, ZERO spectral theorem, ZERO 4th roots!)**. -/
private lemma sum_X_E_insert2_le {n m t k1 : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk1 : 2 ≤ k1) (hm : 2 ≤ m) (D : Finset (Fin m)) (hD : D.card = k1 - 2) :
    let U := (Finset.univ : Finset (Fin m)) \ D
    let u := U.card
    let ZU := mSum U (Y_mat c)
    mFrob2 (mSum (U.powersetCard 2) (fun P => X_E c (P ∪ D) k1)) ≤
      (1 / 4 : ℝ) *
        ((17 / 16 : ℝ) *
          (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
              17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2) *
            ((17 / 16 : ℝ) * mFrob2 ZU + 17 * (u : ℝ) ^ 2 / (m : ℝ))) +
          17 * (u : ℝ) ^ 2 * (m : ℝ)) := by
  intro U u ZU
  have hn_pos : 0 < n := by omega
  have hm_pos : 0 < m := by omega
  cases k1 with
  | zero => omega
  | succ k1' =>
  cases k1' with
  | zero => omega
  | succ k'' =>
    have hDk'' : D.card = k'' := by omega
    let L2 : Fin m → Fin m → Mat n := fun a b =>
      mSmul (1 / ((k'' + 2).factorial : ℝ))
        (mSum (Finset.univ : Finset (Fin (k'' + 2))) fun q =>
          mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
            mSum (ordTuples D k'') fun g =>
              matListProd (spliceAt q (spliceAt p (fun i => colorMat c (g i)) (X_mat c a)) (X_mat c b)))
    have hXE_eq : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → X_E c ({a, b} ∪ D) (k'' + 2) = L2 a b := by
      intro a ha b hb hab
      have haD := (Finset.mem_sdiff.mp ha).2
      have hbD := (Finset.mem_sdiff.mp hb).2
      have hset : ({a, b} ∪ D : Finset (Fin m)) = insert b (insert a D) := by
        ext x; simp [Finset.mem_insert]; tauto
      rw [hset]
      funext i j
      simp only [X_E, E_mat, mMul_mSmul, mSmul_mMul, L2, mSmul]
      congr 1
      have hsum_f : (mMul (projPi n) (mMul (mSum (ordTuples (insert b (insert a D)) (k'' + 2)) (walkProd c)) (projPi n))) i j =
          ∑ q : Fin (k'' + 2), ∑ p : Fin (k'' + 1), ∑ g ∈ ordTuples D k'',
            (mMul (projPi n) (mMul (walkProd c (spliceAt q (spliceAt p g a) b)) (projPi n))) i j := by
        simp only [mMul_mSum, mSum_mMul, mSum]
        exact sum_ordTuples_insert2 hDk'' haD hbD hab
          (fun f => (mMul (projPi n) (mMul (walkProd c f) (projPi n))) i j)
      rw [hsum_f]; simp only [mSum]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
        Finset.sum_congr rfl fun g _ => ?_
      rw [walkProd_eq_matListProd]
      have hcomp : (fun r : Fin (k'' + 2) => colorMat c (spliceAt q (spliceAt p g a) b r)) =
          spliceAt q (spliceAt p (fun r => colorMat c (g r)) (colorMat c a)) (colorMat c b) := by
        funext r
        by_cases hrq : r = q
        · rw [hrq]; unfold spliceAt; rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
        · rcases Fin.exists_succAbove_eq hrq with ⟨s, rfl⟩
          unfold spliceAt; rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
          by_cases hsp : s = p
          · rw [hsp, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
          · rcases Fin.exists_succAbove_eq hsp with ⟨idx, rfl⟩
            rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
      rw [hcomp, mMul_projPi_matListProd_spliceAt2 hn_pos q p _ (fun _ => isDoublyStoch_colorMat c ht _)
        (isDoublyStoch_colorMat c ht _) (isDoublyStoch_colorMat c ht _)]
      rfl
    -- Pair sum identity: 2 * ∑_{P ∈ C(U,2)} X_E(P∪D) = ∑_{a,b ∈ U} L2 a b - ∑_{a ∈ U} L2 a a!
    have hpair_id : mSum (U.powersetCard 2) (fun P => X_E c (P ∪ D) (k'' + 2)) =
        mSmul (1 / 2 : ℝ) (mSub (mSum U fun a => mSum U fun b => L2 a b) (mSum U fun a => L2 a a)) := by
      have hdbl : mSmul (2 : ℝ) (mSum (U.powersetCard 2) (fun P => X_E c (P ∪ D) (k'' + 2))) =
          mSub (mSum U fun a => mSum U fun b => L2 a b) (mSum U fun a => L2 a a) := by
        funext i j; simp only [mSmul, mSum, mSub]
        have hoff : ∑ a ∈ U, ∑ b ∈ U, L2 a b i j - ∑ a ∈ U, L2 a a i j =
            ∑ a ∈ U, ∑ b ∈ U.erase a, L2 a b i j := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.add_sum_erase _ _ ha]; ring
        rw [hoff]
        have h2p : ∑ a ∈ U, ∑ b ∈ U.erase a, X_E c ({a, b} ∪ D) (k'' + 2) i j =
            2 * ∑ P ∈ U.powersetCard 2, X_E c (P ∪ D) (k'' + 2) i j := by
          calc ∑ a ∈ U, ∑ b ∈ U.erase a, X_E c ({a, b} ∪ D) (k'' + 2) i j
              = ∑ P ∈ U.powersetCard 2, ∑ a ∈ U, ∑ b ∈ U.erase a,
                  if ({a, b} : Finset (Fin m)) = P then X_E c (P ∪ D) (k'' + 2) i j else 0 := by
                calc _ = ∑ a ∈ U, ∑ b ∈ U.erase a, ∑ P ∈ U.powersetCard 2,
                          if ({a, b} : Finset (Fin m)) = P then X_E c (P ∪ D) (k'' + 2) i j else 0 :=
                        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
                          have hmem : ({a, b} : Finset (Fin m)) ∈ U.powersetCard 2 :=
                            Finset.mem_powersetCard.mpr
                              ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hb).2),
                               Finset.card_pair (Finset.mem_erase.mp hb).1.symm⟩
                          rw [Finset.sum_ite_eq (U.powersetCard 2) {a, b}, if_pos hmem]
                  _ = _ := by
                        rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
            _ = ∑ P ∈ U.powersetCard 2, 2 * X_E c (P ∪ D) (k'' + 2) i j := by
                refine Finset.sum_congr rfl fun P hP => ?_
                have hP' := Finset.mem_powersetCard.mp hP
                rcases Finset.card_eq_two.mp hP'.2 with ⟨x, y, hxy, rfl⟩
                have hx : x ∈ U := hP'.1 (by simp)
                have hy : y ∈ U := hP'.1 (by simp)
                have h1 : ∀ a ∈ U, (∑ b ∈ U.erase a,
                    if ({a, b} : Finset (Fin m)) = {x, y} then X_E c ({x, y} ∪ D) (k'' + 2) i j else 0) =
                    if a = x ∨ a = y then X_E c ({x, y} ∪ D) (k'' + 2) i j else 0 := by
                  intro a ha
                  by_cases hax : a = x
                  · subst hax
                    have : ∀ b ∈ U.erase a, (({a, b} : Finset (Fin m)) = {a, y}) ↔ b = y := fun b hb => by
                      constructor
                      · intro h
                        have hb_in : b ∈ ({a, b} : Finset (Fin m)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                        have hmem : b ∈ ({a, y} : Finset (Fin m)) := h ▸ hb_in
                        exact Finset.mem_singleton.mp ((Finset.mem_insert.mp hmem).resolve_left (Finset.mem_erase.mp hb).1)
                      · rintro rfl; rfl
                    rw [Finset.sum_congr rfl fun b hb => by rw [if_congr (this b hb) rfl rfl]]
                    rw [Finset.sum_ite_eq' (U.erase a) y, if_pos (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), if_pos (Or.inl rfl)]
                  · by_cases hay : a = y
                    · subst hay
                      have : ∀ b ∈ U.erase a, (({a, b} : Finset (Fin m)) = {x, a}) ↔ b = x := fun b hb => by
                        constructor
                        · intro h
                          have hb_in : b ∈ ({a, b} : Finset (Fin m)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
                          have hmem : b ∈ ({x, a} : Finset (Fin m)) := h ▸ hb_in
                          exact (Finset.mem_insert.mp hmem).resolve_right (by simpa using (Finset.mem_erase.mp hb).1)
                        · rintro rfl; exact Finset.pair_comm _ _
                      rw [Finset.sum_congr rfl fun b hb => by rw [if_congr (this b hb) rfl rfl]]
                      rw [Finset.sum_ite_eq' (U.erase a) x, if_pos (Finset.mem_erase.mpr ⟨hxy, hx⟩), if_pos (Or.inr rfl)]
                    · rw [if_neg (by tauto)]
                      exact Finset.sum_eq_zero fun b _ => if_neg fun h => by
                        have hmem : a ∈ ({x, y} : Finset (Fin m)) := h ▸ by simp
                        rcases Finset.mem_insert.mp hmem with rfl | h2
                        · exact hax rfl
                        · exact hay (Finset.mem_singleton.mp h2)
                rw [Finset.sum_congr rfl h1]
                have h2 : ∑ a ∈ U, (if a = x ∨ a = y then X_E c ({x, y} ∪ D) (k'' + 2) i j else 0) =
                    ∑ a ∈ ({x, y} : Finset (Fin m)), X_E c ({x, y} ∪ D) (k'' + 2) i j := by
                  rw [← Finset.sum_filter]; congr 1; ext a
                  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
                rw [h2, Finset.sum_const, Finset.card_pair hxy, nsmul_eq_mul]; ring
            _ = _ := by rw [← Finset.mul_sum]
        rw [← h2p]
        exact Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb =>
          congrFun (congrFun (hXE_eq a ha b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1.symm) i) j
      funext i j; have h := congrFun (congrFun hdbl i) j; simp only [mSmul] at h ⊢; linarith
    -- Helper: cardinality of the (q, p, g) index set equals (k'' + 2)!
    have havg_bound : ∀ (M : Fin (k'' + 2) → Fin (k'' + 1) → (Fin k'' → Fin m) → Mat n) (B : ℝ),
        (∀ q p g, g ∈ ordTuples D k'' → mFrob2 (M q p g) ≤ B) →
        mFrob2 (mSmul (1 / ((k'' + 2).factorial : ℝ))
          (mSum (Finset.univ : Finset (Fin (k'' + 2))) fun q =>
            mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
              mSum (ordTuples D k'') fun g => M q p g)) ≤ B := by
      intro M B hB
      rw [mFrob2_mSmul]
      have h1 : mFrob2 (mSum (Finset.univ : Finset (Fin (k'' + 2))) fun q =>
            mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
              mSum (ordTuples D k'') fun g => M q p g) ≤ ((k'' + 2).factorial : ℝ) ^ 2 * B := by
        calc _ ≤ ((k'' + 2 : ℕ) : ℝ) * ∑ q : Fin (k'' + 2),
                  mFrob2 (mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
                    mSum (ordTuples D k'') fun g => M q p g) := by
                have h := mFrob2_mSum_le (Finset.univ : Finset (Fin (k'' + 2)))
                  (fun q => mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
                    mSum (ordTuples D k'') fun g => M q p g)
                rw [Finset.card_univ, Fintype.card_fin] at h; exact h
          _ ≤ ((k'' + 2 : ℕ) : ℝ) * ∑ q : Fin (k'' + 2),
                ((k'' + 1 : ℕ) : ℝ) * ∑ p : Fin (k'' + 1),
                  ((ordTuples D k'').card : ℝ) * ∑ _g ∈ ordTuples D k'', B := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => ?_) (Nat.cast_nonneg _)
                have h2 := mFrob2_mSum_le (Finset.univ : Finset (Fin (k'' + 1)))
                  (fun p => mSum (ordTuples D k'') fun g => M q p g)
                rw [Finset.card_univ, Fintype.card_fin] at h2
                refine h2.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => ?_) (Nat.cast_nonneg _))
                refine (mFrob2_mSum_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
                exact Finset.sum_le_sum fun g hg => hB q p g hg
          _ = ((k'' + 2).factorial : ℝ) ^ 2 * B := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  card_ordTuples D hDk'', nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]; ring
      calc (1 / ((k'' + 2).factorial : ℝ)) ^ 2 * _
          ≤ (1 / ((k'' + 2).factorial : ℝ)) ^ 2 * (((k'' + 2).factorial : ℝ) ^ 2 * B) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = B := by field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_pos (k'' + 2)).ne']
    -- Bound term 1: ||∑_{a,b ∈ U} L2 a b||_F²
    have hsum_all_eq : (mSum U fun a => mSum U fun b => L2 a b) =
        mSmul (1 / ((k'' + 2).factorial : ℝ))
          (mSum (Finset.univ : Finset (Fin (k'' + 2))) fun q =>
            mSum (Finset.univ : Finset (Fin (k'' + 1))) fun p =>
              mSum (ordTuples D k'') fun g =>
                matListProd (spliceAt q (spliceAt p (fun i => colorMat c (g i)) (mSum U (X_mat c))) (mSum U (X_mat c)))) := by
      have hlin : ∀ (q : Fin (k'' + 2)) (p : Fin (k'' + 1)) (g : Fin k'' → Fin m),
          (mSum U fun a => mSum U fun b =>
            matListProd (spliceAt q (spliceAt p (fun i => colorMat c (g i)) (X_mat c a)) (X_mat c b))) =
          matListProd (spliceAt q (spliceAt p (fun i => colorMat c (g i)) (mSum U (X_mat c))) (mSum U (X_mat c))) := by
        intro q p g
        let G : Fin k'' → Mat n := fun i => colorMat c (g i)
        have h1 : ∀ a, (mSum U fun b => matListProd (spliceAt q (spliceAt p G (X_mat c a)) (X_mat c b))) =
            matListProd (spliceAt q (spliceAt p G (X_mat c a)) (mSum U (X_mat c))) := fun a => by
          simp_rw [matListProd_spliceAt q _ _]
          simp only [← mSum_mMul, ← mMul_mSum]
        have hstep : (mSum U fun a => mSum U fun b =>
                matListProd (spliceAt q (spliceAt p G (X_mat c a)) (X_mat c b))) =
              mSum U fun a => matListProd (spliceAt q (spliceAt p G (X_mat c a)) (mSum U (X_mat c))) := by
          funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (h1 a) i) j
        rw [hstep]
        have h2 : ∀ (M : Fin k'' → Mat n),
            (mSum U fun a => matListProd (spliceAt q (spliceAt p M (X_mat c a)) (mSum U (X_mat c)))) =
            matListProd (spliceAt q (spliceAt p M (mSum U (X_mat c))) (mSum U (X_mat c))) := by
          intro M
          simp_rw [matListProd_spliceAt q _ _]
          by_cases hqp : q.val ≤ p.val
          · have hL_ind : ∀ a, (fun i : Fin q.val => spliceAt p M (X_mat c a) ⟨i.val, by omega⟩) =
                (fun i : Fin q.val => spliceAt p M (mSum U (X_mat c)) ⟨i.val, by omega⟩) := fun a => by
              funext i; have hne : (⟨i.val, by omega⟩ : Fin (k'' + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
              rw [← hs, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            simp_rw [hL_ind, ← mMul_mSum]
            congr 1; congr 1
            let p'' : Fin (k'' - q.val + 1) := ⟨p.val - q.val, by omega⟩
            let M'' : Fin (k'' - q.val) → Mat n := fun i => M ⟨q.val + i.val, by omega⟩
            have hRc : ∀ X, matListProd (fun i : Fin (k'' + 1 - q.val) => spliceAt p M X ⟨q.val + i.val, by omega⟩) =
                matListProd (spliceAt p'' M'' X) := fun X => by
              have : (fun i : Fin (k'' + 1 - q.val) => spliceAt p M X ⟨q.val + i.val, by omega⟩) =
                  fun i : Fin (k'' + 1 - q.val) => spliceAt p'' M'' X (i.cast (by omega)) := by
                funext i; by_cases hi : i.val = p.val - q.val
                · rw [show (⟨q.val + i.val, by omega⟩ : Fin (k'' + 1)) = p from Fin.ext (by dsimp; omega),
                      show i.cast (by omega : k'' + 1 - q.val = k'' - q.val + 1) = p'' from Fin.ext (by dsimp [p'']; omega),
                      spliceAt, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
                · have hne1 : (⟨q.val + i.val, by omega⟩ : Fin (k'' + 1)) ≠ p := fun h => hi (by
                    have := congrArg Fin.val h; dsimp at this; omega)
                  have hne2 : i.cast (by omega : k'' + 1 - q.val = k'' - q.val + 1) ≠ p'' := fun h => hi (by
                    have := congrArg Fin.val h; dsimp [p''] at this; omega)
                  rcases Fin.exists_succAbove_eq hne1 with ⟨s1, hs1⟩
                  rcases Fin.exists_succAbove_eq hne2 with ⟨s2, hs2⟩
                  rw [← hs1, ← hs2, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  refine congrArg M (Fin.ext ?_)
                  have hv1 := congrArg Fin.val hs1; have hv2 := congrArg Fin.val hs2
                  have hsv : ∀ {k : ℕ} (q0 : Fin (k + 1)) (s : Fin k),
                      (q0.succAbove s).val = if s.val < q0.val then s.val else s.val + 1 := fun q0 s => by
                    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp
                  rw [hsv] at hv1 hv2
                  dsimp [M'', p''] at hv1 hv2 ⊢
                  split_ifs at hv1 hv2 <;> omega
              rw [this]; exact matListProd_cast (by omega) _
            simp_rw [hRc, matListProd_spliceAt p'' M'' _, ← mMul_mSum, ← mSum_mMul]
          · have hR_ind : ∀ a, (fun i : Fin (k'' + 1 - q.val) => spliceAt p M (X_mat c a) ⟨q.val + i.val, by omega⟩) =
                (fun i : Fin (k'' + 1 - q.val) => spliceAt p M (mSum U (X_mat c)) ⟨q.val + i.val, by omega⟩) := fun a => by
              funext i; have hne : (⟨q.val + i.val, by omega⟩ : Fin (k'' + 1)) ≠ p := fun h => by
                have := congrArg Fin.val h; dsimp at this; omega
              rcases Fin.exists_succAbove_eq hne with ⟨s, hs⟩
              rw [← hs, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
            simp_rw [hR_ind, ← mSum_mMul]
            congr 1
            let p'' : Fin ((q.val - 1) + 1) := ⟨p.val, by omega⟩
            let M'' : Fin (q.val - 1) → Mat n := fun i => M ⟨i.val, by omega⟩
            have hLc : ∀ X, matListProd (fun i : Fin q.val => spliceAt p M X ⟨i.val, by omega⟩) =
                matListProd (spliceAt p'' M'' X) := fun X => by
              have : (fun i : Fin q.val => spliceAt p M X ⟨i.val, by omega⟩) =
                  fun i : Fin q.val => spliceAt p'' M'' X (i.cast (by omega)) := by
                funext i; by_cases hi : i.val = p.val
                · rw [show (⟨i.val, by omega⟩ : Fin (k'' + 1)) = p from Fin.ext hi,
                      show i.cast (by omega : q.val = (q.val - 1) + 1) = p'' from Fin.ext hi,
                      spliceAt, spliceAt, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
                · have hne1 : (⟨i.val, by omega⟩ : Fin (k'' + 1)) ≠ p := fun h => hi (congrArg Fin.val h)
                  have hne2 : i.cast (by omega : q.val = (q.val - 1) + 1) ≠ p'' := fun h => hi (congrArg Fin.val h)
                  rcases Fin.exists_succAbove_eq hne1 with ⟨s1, hs1⟩
                  rcases Fin.exists_succAbove_eq hne2 with ⟨s2, hs2⟩
                  rw [← hs1, ← hs2, spliceAt, spliceAt, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
                  refine congrArg M (Fin.ext ?_)
                  have hv1 := congrArg Fin.val hs1; have hv2 := congrArg Fin.val hs2
                  have hsv : ∀ {k : ℕ} (q0 : Fin (k + 1)) (s : Fin k),
                      (q0.succAbove s).val = if s.val < q0.val then s.val else s.val + 1 := fun q0 s => by
                    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]; split_ifs <;> simp
                  rw [hsv] at hv1 hv2
                  dsimp [M'', p''] at hv1 hv2 ⊢
                  split_ifs at hv1 hv2 <;> omega
              rw [this]; exact matListProd_cast (by omega) _
            simp_rw [hLc, matListProd_spliceAt p'' M'' _, ← mMul_mSum, ← mSum_mMul]
        exact h2 G
      funext i j; simp only [mSum, L2, mSmul, ← Finset.mul_sum]; congr 1
      calc ∑ a ∈ U, ∑ b ∈ U, ∑ q : Fin (k'' + 2), ∑ p : Fin (k'' + 1), ∑ g ∈ ordTuples D k'',
              matListProd (spliceAt q (spliceAt p (fun r => colorMat c (g r)) (X_mat c a)) (X_mat c b)) i j
          = ∑ q : Fin (k'' + 2), ∑ p : Fin (k'' + 1), ∑ g ∈ ordTuples D k'',
              ∑ a ∈ U, ∑ b ∈ U,
                matListProd (spliceAt q (spliceAt p (fun r => colorMat c (g r)) (X_mat c a)) (X_mat c b)) i j := by
              calc _ = ∑ a ∈ U, ∑ q : Fin (k'' + 2), ∑ p : Fin (k'' + 1), ∑ g ∈ ordTuples D k'', ∑ b ∈ U, _ :=
                    Finset.sum_congr rfl fun _ _ => by
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := by
                      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
                      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
              Finset.sum_congr rfl fun g _ => congrFun (congrFun (hlin q p g) i) j
    have hSU_eq : mSum U (X_mat c) = mAdd ZU (mSmul (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) := by
      funext i j; simp only [mSum, ZU, Y_mat, mAdd, mSmul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, u]
      ring
    have hZU_symm : mTrans ZU = ZU := by
      funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (mTrans_Y_mat c a) i) j
    have hSU_symm : mTrans (mSum U (X_mat c)) = mSum U (X_mat c) := by
      funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (mTrans_X_mat c a) i) j
    have hr2_le : (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 ≤ (u : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      rw [div_pow, neg_sq, mul_pow]
      have hden_le : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (t : ℝ) ^ 2 := by
        have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
        exact le_mul_of_one_le_right (sq_nonneg _) ht2
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden_le
    have hSU_f2 : mFrob2 (mSum U (X_mat c)) ≤ (17 / 16 : ℝ) * mFrob2 ZU + 17 * (u : ℝ) ^ 2 / (m : ℝ) := by
      rw [hSU_eq]
      refine (mFrob2_mAdd_le_young ZU _).trans ?_
      rw [mFrob2_mSmul, mFrob2_projPi hn_pos, show (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 by exact_mod_cast hn]
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      have hterm : (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 * ((m : ℝ) * (t : ℝ) + 1 - 1) ≤ (u : ℝ) ^ 2 / (m : ℝ) := by
        have heq : (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 * ((m : ℝ) * (t : ℝ) + 1 - 1) =
            (u : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by field_simp [hm_ne, ht_ne]; ring
        rw [heq]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (Nat.cast_pos.mpr hm_pos)
          (le_mul_of_one_le_right (Nat.cast_nonneg m) ht1)
      have hmul17 : 17 * ((u : ℝ) ^ 2 / (m : ℝ)) = 17 * (u : ℝ) ^ 2 / (m : ℝ) := by ring
      linarith [hterm, hmul17]
    have hterm1 : mFrob2 (mSum U fun a => mSum U fun b => L2 a b) ≤
        ((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
            17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2) *
          ((17 / 16 : ℝ) * mFrob2 ZU + 17 * (u : ℝ) ^ 2 / (m : ℝ)) := by
      rw [hsum_all_eq]
      refine havg_bound _ _ fun q p g _ => ?_
      rw [hSU_eq]
      have h1 := mFrob2_matListProd_spliceAt2_le hn_pos q p (fun i => colorMat c (g i))
        (fun _ => isDoublyStoch_colorMat c ht _) hZU_symm
        (show mTrans (mAdd ZU (mSmul (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n))) =
            mAdd ZU (mSmul (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) by
          rw [← hSU_eq]; exact hSU_symm)
        (-(u : ℝ) / ((m : ℝ) * (t : ℝ)))
      rw [← hSU_eq] at h1
      dsimp only at h1
      have hr17 : 17 * (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 ≤ 17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hr2_le (by norm_num : (0 : ℝ) ≤ 17)
        linarith [h, show 17 * ((u : ℝ) ^ 2 / (m : ℝ) ^ 2) = 17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2 by ring]
      have hsq_nn : 0 ≤ Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) := Real.sqrt_nonneg _
      have hlhs_nn : 0 ≤ (17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
          17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2 :=
        add_nonneg (mul_nonneg (by norm_num) hsq_nn) (div_nonneg (by positivity) (by positivity))
      have hcoef : (17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
          17 * (-(u : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 ≤
          (17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
          17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2 := by linarith [hr17]
      rw [← hSU_eq]
      exact h1.trans (mul_le_mul hcoef hSU_f2 (mFrob2_nonneg _) hlhs_nn)
    -- Bound term 2: ||∑_{a ∈ U} L2 a a||_F² ≤ u² * m
    have hterm2 : mFrob2 (mSum U fun a => L2 a a) ≤ (u : ℝ) ^ 2 * (m : ℝ) := by
      calc _ ≤ (u : ℝ) * ∑ a ∈ U, mFrob2 (L2 a a) := mFrob2_mSum_le U (fun a => L2 a a)
        _ ≤ (u : ℝ) * ∑ _a ∈ U, (m : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ =>
              havg_bound _ (m : ℝ) fun q p g _ =>
                mFrob2_matListProd_spliceAt2_X_le c hn ht q p _ (fun _ => isDoublyStoch_colorMat c ht _) a)
              (Nat.cast_nonneg _)
        _ = (u : ℝ) ^ 2 * (m : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    rw [hpair_id, mFrob2_mSmul]
    calc (1 / 2 : ℝ) ^ 2 * mFrob2 (mSub _ _)
        ≤ (1 / 4 : ℝ) * ((17 / 16 : ℝ) * mFrob2 (mSum U fun a => mSum U fun b => L2 a b) +
            17 * mFrob2 (mSum U fun a => L2 a a)) := by
          rw [show (1 / 2 : ℝ) ^ 2 = (1 / 4 : ℝ) by norm_num]
          exact mul_le_mul_of_nonneg_left (mFrob2_mSub_le_young _ _) (by norm_num)
      _ ≤ (1 / 4 : ℝ) * ((17 / 16 : ℝ) *
            (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul ZU ZU) (mMul ZU ZU))) +
                17 * (u : ℝ) ^ 2 / (m : ℝ) ^ 2) *
              ((17 / 16 : ℝ) * mFrob2 ZU + 17 * (u : ℝ) ^ 2 / (m : ℝ))) +
            17 * ((u : ℝ) ^ 2 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hterm1 (by norm_num))
            (mul_le_mul_of_nonneg_left hterm2 (by norm_num))) (by norm_num)
      _ = _ := by ring

/-- **Exact 0-Loss Disjoint-Pair Identity:**
`∑_{P1, P2 ∈ C(U,2), P1∩P2=∅} ⟨X P1, X P2⟩ ≤ ‖∑_P X P‖_F² + ∑_P ‖X P‖_F²`. -/
private lemma sum_disjoint_pairs_inner_le {n m : ℕ} (U : Finset (Fin m))
    (X : Finset (Fin m) → Mat n) :
    ∑ P1 ∈ U.powersetCard 2, ∑ P2 ∈ (U.powersetCard 2).filter (Disjoint P1), mInner (X P1) (X P2) ≤
      mFrob2 (mSum (U.powersetCard 2) X) + ∑ P ∈ U.powersetCard 2, mFrob2 (X P) := by
  let P2 := U.powersetCard 2
  have hQ1 : ∑ a ∈ U, mFrob2 (mSum (U.erase a) fun b => X {a, b}) =
      2 * (∑ P ∈ P2, mFrob2 (X P)) +
      ∑ P1 ∈ P2, ∑ P2' ∈ P2.filter (fun Q => (P1 ∩ Q).card = 1), mInner (X P1) (X P2') := by
    simp_rw [mFrob2_mSum_eq]
    have hsplit : ∀ a ∈ U, ∑ b ∈ U.erase a, ∑ c ∈ U.erase a, mInner (X {a, b}) (X {a, c}) =
        (∑ b ∈ U.erase a, mFrob2 (X {a, b})) +
        ∑ b ∈ U.erase a, ∑ c ∈ (U.erase a).erase b, mInner (X {a, b}) (X {a, c}) := fun a _ => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b hb => by
        rw [← Finset.add_sum_erase _ _ hb, mFrob2_eq_mInner_self]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    congr 1
    · -- ∑_a ∑_{b≠a} ‖X {a,b}‖² = 2 ∑_{P ∈ C(U,2)} ‖X P‖²
      calc ∑ a ∈ U, ∑ b ∈ U.erase a, mFrob2 (X {a, b})
          = ∑ P ∈ P2, ∑ a ∈ U, ∑ b ∈ U.erase a, if ({a, b} : Finset (Fin m)) = P then mFrob2 (X P) else 0 := by
            calc _ = ∑ a ∈ U, ∑ b ∈ U.erase a, ∑ P ∈ P2,
                      if ({a, b} : Finset (Fin m)) = P then mFrob2 (X P) else 0 :=
                    Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => by
                      have hm : ({a, b} : Finset (Fin m)) ∈ P2 := Finset.mem_powersetCard.mpr
                        ⟨Finset.insert_subset ha (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mp hb).2),
                         Finset.card_pair (Finset.mem_erase.mp hb).1.symm⟩
                      rw [Finset.sum_ite_eq P2 {a, b}, if_pos hm]
              _ = _ := by
                  rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
        _ = ∑ P ∈ P2, 2 * mFrob2 (X P) := Finset.sum_congr rfl fun P hP => by
            rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2 with ⟨x, y, hxy, rfl⟩
            have hx : x ∈ U := (Finset.mem_powersetCard.mp hP).1 (by simp)
            have hy : y ∈ U := (Finset.mem_powersetCard.mp hP).1 (by simp)
            have h1 : ∀ a ∈ U, (∑ b ∈ U.erase a, if ({a, b} : Finset (Fin m)) = {x, y} then mFrob2 (X {x, y}) else 0) =
                if a = x ∨ a = y then mFrob2 (X {x, y}) else 0 := fun a _ => by
              by_cases hax : a = x
              · subst hax
                have hi : ∀ b ∈ U.erase a, (({a, b} : Finset (Fin m)) = {a, y}) ↔ b = y := fun b hb =>
                  ⟨fun h => Finset.mem_singleton.mp ((Finset.mem_insert.mp
                      (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).resolve_left (Finset.mem_erase.mp hb).1),
                   fun h => by rw [h]⟩
                rw [Finset.sum_congr rfl fun b hb => by rw [if_congr (hi b hb) rfl rfl]]
                rw [Finset.sum_ite_eq' (U.erase a) y, if_pos (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩), if_pos (Or.inl rfl)]
              · by_cases hay : a = y
                · subst hay
                  have hi : ∀ b ∈ U.erase a, (({a, b} : Finset (Fin m)) = {x, a}) ↔ b = x := fun b hb =>
                    ⟨fun h => (Finset.mem_insert.mp
                        (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).resolve_right
                        (by simpa using (Finset.mem_erase.mp hb).1),
                     fun h => by rw [h, Finset.pair_comm]⟩
                  rw [Finset.sum_congr rfl fun b hb => by rw [if_congr (hi b hb) rfl rfl]]
                  rw [Finset.sum_ite_eq' (U.erase a) x, if_pos (Finset.mem_erase.mpr ⟨hxy, hx⟩), if_pos (Or.inr rfl)]
                · rw [if_neg (by tauto)]
                  exact Finset.sum_eq_zero fun b _ => if_neg fun h => by
                    rcases Finset.mem_insert.mp (h ▸ by simp : a ∈ ({x, y} : Finset (Fin m))) with rfl | h2
                    · exact hax rfl
                    · exact hay (Finset.mem_singleton.mp h2)
            rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
            have hf : U.filter (fun a => a = x ∨ a = y) = {x, y} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            rw [hf, Finset.sum_const, Finset.card_pair hxy, nsmul_eq_mul]; ring
        _ = 2 * ∑ P ∈ P2, mFrob2 (X P) := (Finset.mul_sum _ _ _).symm
    · -- ∑_a ∑_{b≠a} ∑_{c≠a,b} ⟨X {a,b}, X {a,c}⟩ = ∑_{P1,P2 ∈ P2, |P1∩P2|=1} ⟨X P1, X P2⟩
      have hsub := sum_powersetCard_inter_card_sub_one U (k := 2) (by decide) (fun Q1 Q2 => mInner (X Q1) (X Q2))
      rw [show (2 - 1 : ℕ) = 1 from rfl] at hsub
      rw [hsub]
      refine Finset.sum_bij (fun (a : Fin m) _ => ({a} : Finset (Fin m))) ?_ ?_ ?_ ?_
      · intro a ha
        exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr ha, Finset.card_singleton a⟩
      · intro _ _ _ _ heq
        exact Finset.singleton_injective heq
      · intro D hD
        rcases Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hD).2 with ⟨a, rfl⟩
        exact ⟨a, (Finset.mem_powersetCard.mp hD).1 (Finset.mem_singleton_self a), rfl⟩
      · intro a _
        have hsd : U \ {a} = U.erase a := by ext x; simp [Finset.mem_sdiff, Finset.mem_erase, and_comm]
        rw [hsd]; refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun c _ => ?_
        have hp : ∀ z, insert z ({a} : Finset (Fin m)) = {a, z} := fun z =>
          Finset.pair_comm z a
        rw [hp b, hp c]
  have hpart : mFrob2 (mSum P2 X) =
      (∑ P ∈ P2, mFrob2 (X P)) +
      (∑ P1 ∈ P2, ∑ Q ∈ P2.filter (fun Q => (P1 ∩ Q).card = 1), mInner (X P1) (X Q)) +
      (∑ P1 ∈ P2, ∑ Q ∈ P2.filter (Disjoint P1), mInner (X P1) (X Q)) := by
    rw [mFrob2_mSum_eq]
    have h1 : ∀ P1 ∈ P2, ∑ Q ∈ P2, mInner (X P1) (X Q) =
        mFrob2 (X P1) + (∑ Q ∈ P2.filter (fun Q => (P1 ∩ Q).card = 1), mInner (X P1) (X Q)) +
        (∑ Q ∈ P2.filter (Disjoint P1), mInner (X P1) (X Q)) := fun P1 hP1 => by
      have hc1 := (Finset.mem_powersetCard.mp hP1).2
      rw [← Finset.add_sum_erase _ _ hP1, mFrob2_eq_mInner_self, add_assoc]
      congr 1
      have hdisj : Disjoint (P2.filter (fun Q => (P1 ∩ Q).card = 1)) (P2.filter (Disjoint P1)) :=
        Finset.disjoint_filter.mpr fun Q _ h1 hd => by
          rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at h1; simp at h1
      have hunion : P2.erase P1 = P2.filter (fun Q => (P1 ∩ Q).card = 1) ∪ P2.filter (Disjoint P1) := by
        ext Q; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, hQ⟩
          have hc2 := (Finset.mem_powersetCard.mp hQ).2
          have hle : (P1 ∩ Q).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans hc1.le
          have hne2 : (P1 ∩ Q).card ≠ 2 := fun h => hne
            ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)).symm.trans
             (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)))
          by_cases h0 : (P1 ∩ Q).card = 0
          · exact Or.inr ⟨hQ, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp h0)⟩
          · exact Or.inl ⟨hQ, by omega⟩
        · rintro (⟨hQ, h1⟩ | ⟨hQ, hd⟩)
          · exact ⟨fun h => by subst h; rw [Finset.inter_self, hc1] at h1; omega, hQ⟩
          · exact ⟨fun h => by subst h; have h0 := disjoint_self.mp hd; simp [h0] at hc1, hQ⟩
      rw [hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hnn : 0 ≤ ∑ a ∈ U, mFrob2 (mSum (U.erase a) fun b => X {a, b}) :=
    Finset.sum_nonneg fun _ _ => mFrob2_nonneg _
  linarith

/-- Reusable forward bijection for ordered pairs `(B1, B2)` of `k`-subsets of `A` with `|B1 ∩ B2| = k - 2`.
Zero `Classical.choose`! -/
private lemma sum_powersetCard_inter_card_sub_two {α : Type*} [DecidableEq α]
    (A : Finset α) {k : ℕ} (hk : 2 ≤ k) (f : Finset α → Finset α → ℝ) :
    ∑ B1 ∈ A.powersetCard k,
      ∑ B2 ∈ (A.powersetCard k).filter (fun B2 => (B1 ∩ B2).card = k - 2), f B1 B2 =
    ∑ D ∈ A.powersetCard (k - 2),
      ∑ P1 ∈ (A \ D).powersetCard 2,
        ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1), f (P1 ∪ D) (P2 ∪ D) := by
  symm
  have hL := Finset.sum_sigma' (A.powersetCard k)
    (fun B1 => (A.powersetCard k).filter (fun B2 => (B1 ∩ B2).card = k - 2)) f
  have hR1 := Finset.sum_sigma' (A.powersetCard (k - 2))
    (fun D => ((A \ D).powersetCard 2).sigma (fun P1 => ((A \ D).powersetCard 2).filter (Disjoint P1)))
    (fun D p => f (p.1 ∪ D) (p.2 ∪ D))
  have hR2 : ∀ D ∈ A.powersetCard (k - 2),
      ∑ p ∈ ((A \ D).powersetCard 2).sigma (fun P1 => ((A \ D).powersetCard 2).filter (Disjoint P1)),
        f (p.1 ∪ D) (p.2 ∪ D) =
      ∑ P1 ∈ (A \ D).powersetCard 2,
        ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1), f (P1 ∪ D) (P2 ∪ D) :=
    fun D _ => (Finset.sum_sigma' ((A \ D).powersetCard 2)
      (fun P1 => ((A \ D).powersetCard 2).filter (Disjoint P1))
      (fun P1 P2 => f (P1 ∪ D) (P2 ∪ D))).symm
  rw [hL, ← Finset.sum_congr rfl hR2, hR1]
  refine Finset.sum_bij (fun (x : Σ _D : Finset α, Σ _P1 : Finset α, Finset α) _ =>
      (⟨x.2.1 ∪ x.1, x.2.2 ∪ x.1⟩ : Σ _B1 : Finset α, Finset α))
    ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨D, ⟨P1, P2⟩⟩ hx
    have hD := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hx).1
    have hP1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).1
    have hP2f := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx).2).2
    have hP2 := Finset.mem_powersetCard.mp hP2f.1
    have hdisj1 : Disjoint P1 D := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP1.1 h1)).2 h2
    have hdisj2 : Disjoint P2 D := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP2.1 h1)).2 h2
    have hinter : (P1 ∪ D) ∩ (P2 ∪ D) = D := by
      rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hP2f.2, Finset.empty_union]
    refine Finset.mem_sigma.mpr
      ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.union_subset (hP1.1.trans Finset.sdiff_subset) hD.1,
         by rw [Finset.card_union_of_disjoint hdisj1, hP1.2, hD.2]; omega⟩,
       Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.union_subset (hP2.1.trans Finset.sdiff_subset) hD.1,
           by rw [Finset.card_union_of_disjoint hdisj2, hP2.2, hD.2]; omega⟩,
         by rw [hinter, hD.2]⟩⟩
  · rintro ⟨D1, ⟨P1, P2⟩⟩ hx1 ⟨D2, ⟨Q1, Q2⟩⟩ hx2 heq
    have hP1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx1).2).1
    have hP2f := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx1).2).2
    have hP2 := Finset.mem_powersetCard.mp hP2f.1
    have hQ1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx2).2).1
    have hQ2f := Finset.mem_filter.mp (Finset.mem_sigma.mp (Finset.mem_sigma.mp hx2).2).2
    have hQ2 := Finset.mem_powersetCard.mp hQ2f.1
    have hB1 : P1 ∪ D1 = Q1 ∪ D2 := congrArg Sigma.fst heq
    have hB2 : P2 ∪ D1 = Q2 ∪ D2 := eq_of_heq (Sigma.mk.inj heq).2
    have hint1 : (P1 ∪ D1) ∩ (P2 ∪ D1) = D1 := by
      rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hP2f.2, Finset.empty_union]
    have hint2 : (Q1 ∪ D2) ∩ (Q2 ∪ D2) = D2 := by
      rw [← Finset.inter_union_distrib_right, Finset.disjoint_iff_inter_eq_empty.mp hQ2f.2, Finset.empty_union]
    have hD : D1 = D2 := by rw [← hint1, hB1, hB2, hint2]
    subst hD
    have hd1 : Disjoint P1 D1 := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP1.1 h1)).2 h2
    have hd2 : Disjoint P2 D1 := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP2.1 h1)).2 h2
    have hdq1 : Disjoint Q1 D1 := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hQ1.1 h1)).2 h2
    have hdq2 : Disjoint Q2 D1 := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hQ2.1 h1)).2 h2
    have h1eq : P1 = Q1 := by
      have := congrArg (fun S => S \ D1) hB1
      simpa [Finset.union_sdiff_cancel_right hd1, Finset.union_sdiff_cancel_right hdq1] using this
    have h2eq : P2 = Q2 := by
      have := congrArg (fun S => S \ D1) hB2
      simpa [Finset.union_sdiff_cancel_right hd2, Finset.union_sdiff_cancel_right hdq2] using this
    subst h1eq; subst h2eq; rfl
  · rintro ⟨B1, B2⟩ hy
    have h1 := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hy).1
    have hf := Finset.mem_filter.mp (Finset.mem_sigma.mp hy).2
    have h2 := Finset.mem_powersetCard.mp hf.1
    set D := B1 ∩ B2
    have hDc : D.card = k - 2 := hf.2
    have hP1c : (B1 \ D).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, h1.2, hDc]; omega
    have hP2c : (B2 \ D).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_right, h2.2, hDc]; omega
    have hdisj : Disjoint (B1 \ D) (B2 \ D) := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      (Finset.mem_sdiff.mp hz1).2 (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz1).1, (Finset.mem_sdiff.mp hz2).1⟩)
    refine ⟨⟨D, ⟨B1 \ D, B2 \ D⟩⟩,
      Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left.trans h1.1, hDc⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff h1.1 subset_rfl, hP1c⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff h2.1 subset_rfl, hP2c⟩, hdisj⟩⟩⟩, ?_⟩
    dsimp only
    rw [Finset.sdiff_union_of_subset Finset.inter_subset_left,
        Finset.sdiff_union_of_subset Finset.inter_subset_right]

/-- Explicit `F(A, 2)` average upper bound (Young `q = 16`, ZERO spectral theorem, ZERO 4th roots!). -/
noncomputable def ubF2 (m k1 : ℕ) : ℝ :=
  let r1 : ℕ := k1 + 2
  let u1 : ℕ := m - k1 + 1
  let u2 : ℕ := m - k1 + 2
  let cr1 : ℝ := (r1.choose 2 : ℝ)
  let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
  let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
  let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
  let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
  let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
  let ez2 : ℝ := ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)
  let a : ℝ := 17 / 16
  let bo : ℝ := 17 / (m : ℝ) ^ 2
  let bf : ℝ := 17 / (m : ℝ)
  let prod_ub : ℝ :=
    a * a * Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 +
    a * bf * Real.sqrt et4 / (u2 : ℝ) ^ 2 +
    a * bo * ez2 +
    bo * bf
  let inner_sq : ℝ :=
    a * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * prod_ub +
    17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2
  let t0 : ℝ := ((m : ℝ) + 1) / cr1
  let t1 : ℝ := (2 * (k1 : ℝ) / cr1) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
    (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))
  let cu2 : ℝ := (u2.choose 2 : ℝ)
  let cu2m2 : ℝ := ((u2 - 2).choose 2 : ℝ)
  let t2 : ℝ := ((k1.choose 2 : ℝ) / cr1) * (((m : ℝ) + 1) / cu2m2 + (cu2 / cu2m2) * inner_sq)
  t0 + t1 + t2

/-- **Main `F(A, 2)` Average Bound** (valid for ALL balanced `m`-colorings, ALL `t ≥ 1`). -/
theorem avg_F2_le {n m t k1 : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (ht : 0 < t) (hk1 : 4 ≤ k1) (hm : k1 + 4 ≤ m) :
    let powR := (Finset.univ : Finset (Fin m)).powersetCard (k1 + 2)
    (∑ A ∈ powR, F_val c A k1) / (m.choose (k1 + 2) : ℝ) ≤ ubF2 m k1 := by
  intro powR
  set r1 := k1 + 2
  set u1 := m - k1 + 1
  set u2 := m - k1 + 2
  have hm5 : 5 ≤ m := by omega
  have hu1_ge : 5 ≤ u1 := by omega
  have hu1_le : u1 + 2 ≤ m := by omega
  have hu2_ge : 6 ≤ u2 := by omega
  have hu2_le : u2 + 2 ≤ m := by omega
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ r1)
  have hC_pos : (0 : ℝ) < (m.choose r1 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r1 ≤ m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hcu2_pos : (0 : ℝ) < (u2.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ u2)
  have hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ u2 - 2)
  -- Expand F_val c A k1 into d = k1, d = k1 - 1, d = k1 - 2!
  have hF_exp : ∀ A ∈ powR, F_val c A k1 =
      (1 / (r1.choose 2 : ℝ) ^ 2) *
        ((∑ B1 ∈ A.powersetCard k1, mFrob2 (X_E c B1 k1)) +
         (∑ D ∈ A.powersetCard (k1 - 1),
            ∑ a ∈ A \ D, ∑ b ∈ (A \ D).erase a, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1)) +
         (∑ D ∈ A.powersetCard (k1 - 2),
            ∑ P1 ∈ (A \ D).powersetCard 2,
              ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1),
                mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1))) := by
    intro A hA
    have hAc : A.card = r1 := (Finset.mem_powersetCard.mp hA).2
    have hch : (A.card.choose k1 : ℝ) = (r1.choose 2 : ℝ) := by
      rw [hAc]; exact_mod_cast (show r1.choose k1 = r1.choose 2 by
        rw [← Nat.choose_symm (by omega : k1 ≤ r1), show r1 - k1 = 2 by omega])
    have hS_eq : mMul (projPi n) (mMul (S_mat c A k1) (projPi n)) =
        mSmul (1 / (r1.choose 2 : ℝ)) (mSum (A.powersetCard k1) (fun B1 => X_E c B1 k1)) := by
      simp only [S_mat, mMul_mSmul, mSmul_mMul, mMul_mSum, mSum_mMul, hch, X_E]
    rw [F_val, hS_eq, mFrob2_mSmul, mFrob2_mSum_eq]
    rw [show (1 / (r1.choose 2 : ℝ)) ^ 2 = 1 / (r1.choose 2 : ℝ) ^ 2 by field_simp]
    congr 1
    have hpart : ∀ B1 ∈ A.powersetCard k1, ∑ B2 ∈ A.powersetCard k1, mInner (X_E c B1 k1) (X_E c B2 k1) =
        mFrob2 (X_E c B1 k1) +
        (∑ B2 ∈ (A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 1), mInner (X_E c B1 k1) (X_E c B2 k1)) +
        (∑ B2 ∈ (A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 2), mInner (X_E c B1 k1) (X_E c B2 k1)) := by
      intro B1 h1
      have h1' := Finset.mem_powersetCard.mp h1
      rw [← Finset.add_sum_erase _ _ h1, mFrob2_eq_mInner_self, add_assoc]
      congr 1
      have hdisj : Disjoint ((A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 1))
          ((A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 2)) :=
        Finset.disjoint_filter.mpr fun _ _ ha hb => by omega
      have hunion : (A.powersetCard k1).erase B1 =
          (A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 1) ∪
          (A.powersetCard k1).filter (fun B2 => (B1 ∩ B2).card = k1 - 2) := by
        ext B2; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hne, h2⟩
          have h2' := Finset.mem_powersetCard.mp h2
          have hun := Finset.card_le_card (Finset.union_subset h1'.1 h2'.1)
          have hinc := Finset.card_union_add_card_inter B1 B2
          rw [hAc] at hun; rw [h1'.2, h2'.2] at hinc
          have hlt : (B1 ∩ B2).card < k1 := by
            by_contra hge
            have e1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
              (show B1.card ≤ (B1 ∩ B2).card by rw [h1'.2]; omega)
            have e2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
              (show B2.card ≤ (B1 ∩ B2).card by rw [h2'.2]; omega)
            exact hne (e2.symm.trans e1)
          by_cases h1c : (B1 ∩ B2).card = k1 - 1
          · exact Or.inl ⟨h2, h1c⟩
          · exact Or.inr ⟨h2, by omega⟩
        · rintro (⟨h2, hc⟩ | ⟨h2, hc⟩) <;>
            exact ⟨fun h => by subst h; rw [Finset.inter_self, h1'.2] at hc; omega, h2⟩
      rw [hunion, Finset.sum_union hdisj]
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib, Finset.sum_add_distrib,
        sum_powersetCard_inter_card_sub_one A (by omega),
        sum_powersetCard_inter_card_sub_two A (by omega)]
  -- (0) d = k1 diagonal bound
  have hS0 : ∑ A ∈ powR, ∑ B1 ∈ A.powersetCard k1, mFrob2 (X_E c B1 k1) ≤
      (m.choose r1 : ℝ) * ((r1.choose 2 : ℝ) * ((m : ℝ) + 1)) := by
    calc _ ≤ ∑ A ∈ powR, ∑ _B1 ∈ A.powersetCard k1, ((m : ℝ) + 1) :=
          Finset.sum_le_sum fun A _ => Finset.sum_le_sum fun B1 hB1 =>
            mFrob2_X_E_le c hn ht (by omega) B1 (Finset.mem_powersetCard.mp hB1).2
      _ = _ := by
          have : ∀ A ∈ powR, ∑ _B1 ∈ A.powersetCard k1, ((m : ℝ) + 1) = (r1.choose 2 : ℝ) * ((m : ℝ) + 1) :=
            fun A hA => by
              rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hA).2, nsmul_eq_mul]
              congr 1; exact_mod_cast (show r1.choose k1 = r1.choose 2 by
                rw [← Nat.choose_symm (by omega : k1 ≤ r1), show r1 - k1 = 2 by omega])
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- (1) d = k1 - 1 bound
  have hS1_swap : ∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 1),
        ∑ a ∈ A \ D, ∑ b ∈ (A \ D).erase a, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) =
      ((u1 - 2 : ℕ) : ℝ) * ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1),
        ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
          mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) := by
    have hcnt : ∀ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1),
        ∀ a ∈ Finset.univ \ D, ∀ b ∈ (Finset.univ \ D).erase a,
          (powR.filter (fun A => D ⊆ A ∧ a ∈ A ∧ b ∈ A)).card = u1 - 2 := by
      intro D hD a ha b hbe
      have hDc := (Finset.mem_powersetCard.mp hD).2
      have hb := Finset.mem_erase.mp hbe
      have haD := (Finset.mem_sdiff.mp ha).2
      have hbD := (Finset.mem_sdiff.mp hb.2).2
      have hS_eq : (powR.filter (fun A => D ⊆ A ∧ a ∈ A ∧ b ∈ A)) =
          powR.filter (fun A => insert a (insert b D) ⊆ A) := by
        ext A; simp only [Finset.mem_filter, Finset.insert_subset_iff]; tauto
      have hSc : (insert a (insert b D)).card = k1 + 1 := by
        rw [Finset.card_insert_of_notMem (by simp [hb.1.symm, haD]), Finset.card_insert_of_notMem hbD, hDc]; omega
      rw [hS_eq, card_powersetCard_superset _ (by omega : (insert a (insert b D)).card ≤ r1)]
      simp only [hSc, Fintype.card_fin]
      rw [show r1 - (k1 + 1) = 1 by omega, Nat.choose_one_right]; omega
    calc _ = ∑ A ∈ powR, ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1),
              ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
                if D ⊆ A ∧ a ∈ A ∧ b ∈ A then mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            have hsD : A.powersetCard (k1 - 1) =
                ((Finset.univ : Finset (Fin m)).powersetCard (k1 - 1)).filter (fun D => D ⊆ A) := by
              ext D; simp [Finset.mem_powersetCard, and_comm]
            rw [hsD, Finset.sum_filter]; refine Finset.sum_congr rfl fun D _ => ?_
            by_cases hDA : D ⊆ A
            · rw [if_pos hDA]
              have h1 : A \ D = (Finset.univ \ D).filter (fun a => a ∈ A) := by ext a; simp [and_comm]
              have h2 : ∀ a : Fin m, (A \ D).erase a = ((Finset.univ \ D).erase a).filter (fun b => b ∈ A) :=
                fun a => by ext b; simp [and_comm, and_left_comm]
              simp_rw [h2]; rw [h1, Finset.sum_filter]; refine Finset.sum_congr rfl fun a _ => ?_
              by_cases haA : a ∈ A
              · rw [if_pos haA, Finset.sum_filter]; exact Finset.sum_congr rfl fun b _ => by simp [hDA, haA]
              · rw [if_neg haA]; exact (Finset.sum_eq_zero fun b _ => by simp [hDA, haA]).symm
            · rw [if_neg hDA]; exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hDA]).symm
      _ = ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1),
            ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a,
              ((powR.filter (fun A => D ⊆ A ∧ a ∈ A ∧ b ∈ A)).card : ℝ) *
                mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun D hD => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b hb => by rw [hcnt D hD a ha b hb]
  have hS1 : ∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 1),
        ∑ a ∈ A \ D, ∑ b ∈ (A \ D).erase a, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) ≤
      ((u1 - 2 : ℕ) : ℝ) * ((m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) := by
    rw [hS1_swap]; refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    calc _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1),
              mFrob2 (mSum (Finset.univ \ D) (fun a => X_E c (insert a D) k1)) :=
            Finset.sum_le_sum fun D _ => by
              rw [mFrob2_mSum_eq]
              have hd : ∑ a ∈ Finset.univ \ D, ∑ b ∈ Finset.univ \ D, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) =
                  (∑ a ∈ Finset.univ \ D, mFrob2 (X_E c (insert a D) k1)) +
                  ∑ a ∈ Finset.univ \ D, ∑ b ∈ (Finset.univ \ D).erase a, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1) := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun a ha => by rw [← Finset.add_sum_erase _ _ ha, mFrob2_eq_mInner_self]
              rw [hd]; linarith [Finset.sum_nonneg fun a (_ : a ∈ Finset.univ \ D) => mFrob2_nonneg (X_E c (insert a D) k1)]
      _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 1), mFrob2 (mSum (Finset.univ \ D) (X_mat c)) :=
            Finset.sum_le_sum fun D hD => by
              have h := sum_X_E_insert_le c hn ht (by omega) D (Finset.mem_powersetCard.mp hD).2
              have hUc : (Finset.univ \ D).card = u1 := by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                    Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega
              dsimp only at h; rw [mFrob2_mSmul] at h
              have hne : (u1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : u1 ≠ 0)
              simpa only [hUc, one_div, inv_pow, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hne), one_mul] using h
      _ = ∑ U ∈ (Finset.univ : Finset (Fin m)).powersetCard u1, mFrob2 (mSum U (X_mat c)) :=
            Finset.sum_bij (fun D _ => Finset.univ \ D)
              (fun D hD => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                    Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega⟩)
              (fun _ _ _ _ h => by ext x; have := congrArg (fun S => x ∈ S) h; simpa [not_iff_not] using this)
              (fun U hU => ⟨Finset.univ \ U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
                    Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2]; omega⟩, by ext x; simp⟩)
              (fun _ _ => rfl)
      _ ≤ _ := by
            have hm1 := (avg_moments_le c hn hm5 ht (u := u1) (by omega) hu1_le).1
            have hd : (0 : ℝ) < (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 := by
              have : 0 < m.choose u1 := Nat.choose_pos (by omega); positivity
            rw [mul_comm]; exact (div_le_iff₀ hd).mp hm1
  -- (2) d = k1 - 2 bound (unique A = D ∪ P1 ∪ P2!)
  have hS2_swap : ∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 2),
        ∑ P1 ∈ (A \ D).powersetCard 2, ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1),
          mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) =
      ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
        ∑ P1 ∈ (Finset.univ \ D).powersetCard 2,
          ∑ P2 ∈ ((Finset.univ \ D).powersetCard 2).filter (Disjoint P1),
            mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) := by
    have huniq : ∀ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
        ∀ P1 ∈ (Finset.univ \ D).powersetCard 2,
        ∀ P2 ∈ ((Finset.univ \ D).powersetCard 2).filter (Disjoint P1),
          (powR.filter (fun A => D ⊆ A ∧ P1 ⊆ A ∧ P2 ⊆ A)).card = 1 := by
      intro D hD P1 hP1 P2 hP2f
      have hDc := (Finset.mem_powersetCard.mp hD).2
      have hP1' := Finset.mem_powersetCard.mp hP1
      have hP2f' := Finset.mem_filter.mp hP2f
      have hP2' := Finset.mem_powersetCard.mp hP2f'.1
      have hd1 : Disjoint P1 D := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP1'.1 h1)).2 h2
      have hd2 : Disjoint P2 D := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP2'.1 h1)).2 h2
      have hcardU : (P1 ∪ P2 ∪ D).card = r1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd1, hd2⟩),
            Finset.card_union_of_disjoint hP2f'.2, hP1'.2, hP2'.2, hDc]; omega
      have hset : powR.filter (fun A => D ⊆ A ∧ P1 ⊆ A ∧ P2 ⊆ A) = {P1 ∪ P2 ∪ D} := by
        ext A; simp only [powR, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨hAc, hDA, h1A, h2A⟩
          exact (Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.union_subset h1A h2A) hDA) (by omega)).symm
        · rintro rfl; exact ⟨hcardU, Finset.subset_union_right,
            Finset.subset_union_left.trans Finset.subset_union_left,
            Finset.subset_union_right.trans Finset.subset_union_left⟩
      rw [hset, Finset.card_singleton]
    calc _ = ∑ A ∈ powR, ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
              ∑ P1 ∈ (Finset.univ \ D).powersetCard 2, ∑ P2 ∈ ((Finset.univ \ D).powersetCard 2).filter (Disjoint P1),
                if D ⊆ A ∧ P1 ⊆ A ∧ P2 ⊆ A then mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) else 0 := by
            refine Finset.sum_congr rfl fun A _ => ?_
            have hsD : A.powersetCard (k1 - 2) =
                ((Finset.univ : Finset (Fin m)).powersetCard (k1 - 2)).filter (fun D => D ⊆ A) := by
              ext D; simp [Finset.mem_powersetCard, and_comm]
            rw [hsD, Finset.sum_filter]; refine Finset.sum_congr rfl fun D _ => ?_
            by_cases hDA : D ⊆ A
            · rw [if_pos hDA]
              have h1 : (A \ D).powersetCard 2 = ((Finset.univ \ D).powersetCard 2).filter (fun P1 => P1 ⊆ A) := by
                ext P1; simp only [Finset.mem_powersetCard, Finset.mem_filter]
                exact ⟨fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.sdiff_subset_sdiff (Finset.subset_univ A) subset_rfl), hc⟩, hs.trans Finset.sdiff_subset⟩,
                       fun ⟨⟨hs, hc⟩, hA⟩ => ⟨fun x hx => Finset.mem_sdiff.mpr ⟨hA hx, (Finset.mem_sdiff.mp (hs hx)).2⟩, hc⟩⟩
              have h2 : ∀ P1, ((A \ D).powersetCard 2).filter (Disjoint P1) =
                  (((Finset.univ \ D).powersetCard 2).filter (Disjoint P1)).filter (fun P2 => P2 ⊆ A) := fun P1 => by
                rw [h1]; ext P2; simp only [Finset.mem_filter]; tauto
              simp_rw [h2]; rw [h1, Finset.sum_filter]; refine Finset.sum_congr rfl fun P1 _ => ?_
              by_cases h1A : P1 ⊆ A
              · rw [if_pos h1A, Finset.sum_filter]; exact Finset.sum_congr rfl fun P2 _ => by simp [hDA, h1A]
              · rw [if_neg h1A]; exact (Finset.sum_eq_zero fun P2 _ => by simp [hDA, h1A]).symm
            · rw [if_neg hDA]; exact (Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hDA]).symm
      _ = ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
            ∑ P1 ∈ (Finset.univ \ D).powersetCard 2, ∑ P2 ∈ ((Finset.univ \ D).powersetCard 2).filter (Disjoint P1),
              ((powR.filter (fun A => D ⊆ A ∧ P1 ⊆ A ∧ P2 ⊆ A)).card : ℝ) *
                mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := Finset.sum_congr rfl fun D hD => Finset.sum_congr rfl fun P1 hP1 =>
            Finset.sum_congr rfl fun P2 hP2 => by rw [huniq D hD P1 hP1 P2 hP2]; simp
  set powU2 := (Finset.univ : Finset (Fin m)).powersetCard u2
  have hS2_comp : ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
        ∑ P1 ∈ (Finset.univ \ D).powersetCard 2, ∑ P2 ∈ ((Finset.univ \ D).powersetCard 2).filter (Disjoint P1),
          mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) ≤
      (m.choose u2 : ℝ) * ((u2.choose 2 : ℝ) * ((m : ℝ) + 1)) +
      (1 / 4 : ℝ) * ((17 / 16 : ℝ) *
        ∑ U ∈ powU2,
          (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
           ((17 / 16 : ℝ) * mFrob2 (mSum U (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ))) +
        (m.choose u2 : ℝ) * (17 * (u2 : ℝ) ^ 2 * (m : ℝ))) := by
    calc _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
              (mFrob2 (mSum ((Finset.univ \ D).powersetCard 2) (fun P => X_E c (P ∪ D) k1)) +
               ∑ P ∈ (Finset.univ \ D).powersetCard 2, mFrob2 (X_E c (P ∪ D) k1)) :=
            Finset.sum_le_sum fun D _ => sum_disjoint_pairs_inner_le (Finset.univ \ D) (fun P => X_E c (P ∪ D) k1)
      _ = (∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
              ∑ P ∈ (Finset.univ \ D).powersetCard 2, mFrob2 (X_E c (P ∪ D) k1)) +
          (∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
              mFrob2 (mSum ((Finset.univ \ D).powersetCard 2) (fun P => X_E c (P ∪ D) k1))) := by
            rw [Finset.sum_add_distrib, add_comm]
      _ ≤ _ := by
            refine add_le_add ?_ ?_
            · have hCeq : (m.choose (k1 - 2) : ℝ) = (m.choose u2 : ℝ) := by
                exact_mod_cast (by rw [show u2 = m - (k1 - 2) by omega]; exact (Nat.choose_symm (by omega)).symm)
              calc _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
                        ∑ _P ∈ (Finset.univ \ D).powersetCard 2, ((m : ℝ) + 1) :=
                      Finset.sum_le_sum fun D hD => Finset.sum_le_sum fun P hP => by
                        have hP' := Finset.mem_powersetCard.mp hP
                        have hd : Disjoint P D := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp (hP'.1 h1)).2 h2
                        have hc : (P ∪ D).card = k1 := by
                          rw [Finset.card_union_of_disjoint hd, hP'.2, (Finset.mem_powersetCard.mp hD).2]; omega
                        exact mFrob2_X_E_le c hn ht (by omega) (P ∪ D) hc
                _ = (m.choose (k1 - 2) : ℝ) * ((u2.choose 2 : ℝ) * ((m : ℝ) + 1)) := by
                      have : ∀ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
                          ∑ _P ∈ (Finset.univ \ D).powersetCard 2, ((m : ℝ) + 1) = (u2.choose 2 : ℝ) * ((m : ℝ) + 1) :=
                        fun D hD => by
                          have hUc : (Finset.univ \ D).card = u2 := by
                            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                                Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega
                          rw [Finset.sum_const, Finset.card_powersetCard, hUc, nsmul_eq_mul]
                      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard,
                          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                _ = _ := by rw [hCeq]
            · calc _ ≤ ∑ D ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 - 2),
                        (1 / 4 : ℝ) * ((17 / 16 : ℝ) *
                          (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum (Finset.univ \ D) (Y_mat c)) (mSum (Finset.univ \ D) (Y_mat c)))
                              (mMul (mSum (Finset.univ \ D) (Y_mat c)) (mSum (Finset.univ \ D) (Y_mat c))))) +
                              17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
                            ((17 / 16 : ℝ) * mFrob2 (mSum (Finset.univ \ D) (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ))) +
                          17 * (u2 : ℝ) ^ 2 * (m : ℝ)) :=
                      Finset.sum_le_sum fun D hD => by
                        have h := sum_X_E_insert2_le c hn ht (by omega) (by omega) D (Finset.mem_powersetCard.mp hD).2
                        have hUc : (Finset.univ \ D).card = u2 := by
                          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega
                        dsimp only at h; simpa only [hUc] using h
                _ = ∑ U ∈ powU2,
                      (1 / 4 : ℝ) * ((17 / 16 : ℝ) *
                        (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
                            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
                         ((17 / 16 : ℝ) * mFrob2 (mSum U (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ))) +
                        17 * (u2 : ℝ) ^ 2 * (m : ℝ)) :=
                      Finset.sum_bij (fun D _ => Finset.univ \ D)
                        (fun D hD => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ D),
                              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hD).2]; omega⟩)
                        (fun _ _ _ _ h => by ext x; have := congrArg (fun S => x ∈ S) h; simpa [not_iff_not] using this)
                        (fun U hU => ⟨Finset.univ \ U, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
                          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ U),
                              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp hU).2]; omega⟩, by ext x; simp⟩)
                        (fun _ _ => rfl)
                _ = _ := by
                      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                          Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
  let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
    ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
  let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
  let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
  let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
  let ez2 : ℝ := ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)
  let prod_ub : ℝ :=
    (17 / 16 : ℝ) * (17 / 16 : ℝ) * Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 +
    (17 / 16 : ℝ) * (17 / (m : ℝ)) * Real.sqrt et4 / (u2 : ℝ) ^ 2 +
    (17 / 16 : ℝ) * (17 / (m : ℝ) ^ 2) * ez2 +
    (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))
  have hS2_U : (∑ U ∈ powU2,
        (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
         ((17 / 16 : ℝ) * mFrob2 (mSum U (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ)))) /
      ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 4) ≤ prod_ub := by
    have hC2_pos : (0 : ℝ) < (m.choose u2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : u2 ≤ m)
    have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by exact_mod_cast (by omega : 0 < u2)
    have hmom := avg_moments_le c hn hm5 ht (u := u2) (by omega) hu2_le
    have htr4_nn : ∀ U : Finset (Fin m), 0 ≤ mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
        (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))) := fun U => by
      have hZ : mTrans (mSum U (Y_mat c)) = mSum U (Y_mat c) := by
        funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (mTrans_Y_mat c a) i) j
      have hsym : mTrans (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))) =
          mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)) := by simp only [mTrans_mMul, hZ]
      rw [← mFrob2_eq_mTr_sq hsym]; exact mFrob2_nonneg _
    have hcard_pow : (powU2.card : ℝ) = (m.choose u2 : ℝ) := by simp [powU2, Finset.card_powersetCard]
    have hcs_1 : (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) / (m.choose u2 : ℝ) ≤
        Real.sqrt ((∑ U ∈ powU2, mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) / (m.choose u2 : ℝ)) *
        Real.sqrt ((∑ U ∈ powU2, (mFrob2 (mSum U (Y_mat c))) ^ 2) / (m.choose u2 : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq powU2
        (fun U => Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
          (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))))
        (fun U => mFrob2 (mSum U (Y_mat c)))
      simp_rw [Real.sq_sqrt (htr4_nn _)] at hcs
      have hsq : ((∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) / (m.choose u2 : ℝ)) ^ 2 ≤
          (Real.sqrt ((∑ U ∈ powU2, mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) / (m.choose u2 : ℝ)) *
           Real.sqrt ((∑ U ∈ powU2, (mFrob2 (mSum U (Y_mat c))) ^ 2) / (m.choose u2 : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun U _ => htr4_nn U) hC2_pos.le),
            Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hC2_pos.le)]
        field_simp [hC2_pos.ne']; exact hcs
      exact le_of_sq_le_sq hsq (by positivity)
    have hcs_2 : (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) / (m.choose u2 : ℝ) ≤
        Real.sqrt ((∑ U ∈ powU2, mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) / (m.choose u2 : ℝ)) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq powU2 (fun _ => (1 : ℝ))
        (fun U => Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
          (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))))
      simp_rw [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul, Real.sq_sqrt (htr4_nn _), hcard_pow] at hcs
      have hsq : ((∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) / (m.choose u2 : ℝ)) ^ 2 ≤
          (Real.sqrt ((∑ U ∈ powU2, mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) / (m.choose u2 : ℝ))) ^ 2 := by
        rw [Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun U _ => htr4_nn U) hC2_pos.le)]
        field_simp [hC2_pos.ne']; linarith [hcs]
      exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
    have hz_le : (∑ U ∈ powU2, mFrob2 (mSum U (Y_mat c))) / ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 2) ≤ ez2 := by
      have hsum_trY : ∑ U ∈ powU2, mTr (mSum U (Y_mat c)) = 0 := by
        simp_rw [mTr_mSum]
        calc _ = ∑ a : Fin m, ∑ U ∈ powU2, if a ∈ U then mTr (Y_mat c a) else 0 := by
              calc _ = ∑ U ∈ powU2, ∑ a : Fin m, if a ∈ U then mTr (Y_mat c a) else 0 :=
                    Finset.sum_congr rfl fun U _ => by rw [← Finset.sum_filter]; congr 1; ext a; simp
                _ = _ := Finset.sum_comm
          _ = ∑ a : Fin m, ((m - 1).choose (u2 - 1) : ℝ) * mTr (Y_mat c a) :=
              Finset.sum_congr rfl fun a _ => by
                rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; congr 2
                have hcs := card_powersetCard_superset ({a} : Finset (Fin m)) (u := u2) (by simp; omega)
                simp only [Finset.card_singleton, Fintype.card_fin] at hcs
                rw [show powU2.filter (fun U => a ∈ U) = powU2.filter (fun U => {a} ⊆ U) by ext U; simp [powU2], hcs]
          _ = ((m - 1).choose (u2 - 1) : ℝ) * mTr (mSum Finset.univ (Y_mat c)) := by rw [← Finset.mul_sum, mTr_mSum]
          _ = 0 := by rw [sum_Y_mat c hn (by omega) ht, mTr_mZero, mul_zero]
      have hX_ge : ∀ U ∈ powU2, mFrob2 (mSum U (Y_mat c)) -
          2 * ((u2 : ℝ) / ((m : ℝ) * (t : ℝ))) * mTr (mSum U (Y_mat c)) ≤ mFrob2 (mSum U (X_mat c)) := by
        intro U hU
        have hUc : U.card = u2 := (Finset.mem_powersetCard.mp hU).2
        have heq : mSum U (X_mat c) = mAdd (mSum U (Y_mat c)) (mSmul (-(u2 : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) := by
          funext i j; simp only [mSum, mAdd, mSmul, Y_mat, Finset.sum_add_distrib, Finset.sum_const, hUc, nsmul_eq_mul]; ring
        rw [heq, mFrob2_mAdd_eq, mFrob2_mSmul]
        have hin : mInner (mSum U (Y_mat c)) (mSmul (-(u2 : ℝ) / ((m : ℝ) * (t : ℝ))) (projPi n)) =
            (-(u2 : ℝ) / ((m : ℝ) * (t : ℝ))) * mTr (mSum U (Y_mat c)) := by
          rw [mInner_smul_right, mInner_eq_mTr_mTrans_mMul, mTrans_mSum,
              show mSum U (fun a => mTrans (Y_mat c a)) = mSum U (Y_mat c) from
                by funext i j; exact Finset.sum_congr rfl fun a _ => congrFun (congrFun (mTrans_Y_mat c a) i) j,
              mSum_mMul]
          congr 1; rw [mTr_mSum, mTr_mSum]; refine Finset.sum_congr rfl fun a _ => ?_
          have hYp : mMul (Y_mat c a) (projPi n) = Y_mat c a := by
            rw [Y_mat, mAdd_mMul, mSmul_mMul, X_mat_mMul_projPi c (by omega) a, mMul_projPi_self (by omega)]
          rw [hYp]
        rw [hin]
        have hnn : 0 ≤ (-(u2 : ℝ) / ((m : ℝ) * (t : ℝ))) ^ 2 * mFrob2 (projPi n) :=
          mul_nonneg (sq_nonneg _) (mFrob2_nonneg _)
        ring_nf at hnn ⊢; linarith [hnn]
      have hle := Finset.sum_le_sum hX_ge
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_trY, mul_zero, sub_zero] at hle
      exact (div_le_div_of_nonneg_right hle (by positivity)).trans hmom.1
    have hexp : ∑ U ∈ powU2,
        (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
         ((17 / 16 : ℝ) * mFrob2 (mSum U (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ))) =
        (17 / 16 : ℝ) * (17 / 16 : ℝ) *
          (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) +
        (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ)) *
          (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) +
        (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
          (∑ U ∈ powU2, mFrob2 (mSum U (Y_mat c))) +
        (m.choose u2 : ℝ) * ((17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ))) := by
      calc _ = ∑ U ∈ powU2,
                ((17 / 16 : ℝ) * (17 / 16 : ℝ) *
                  (Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
                    (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) +
                 (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ)) *
                  Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
                    (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) +
                 (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) * mFrob2 (mSum U (Y_mat c)) +
                 (17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ))) :=
              Finset.sum_congr rfl fun _ _ => by ring
        _ = _ := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcard_pow]
              ring
    rw [hexp]
    have h1 := hcs_1.trans (mul_le_mul (Real.sqrt_le_sqrt hmom.2.1) (Real.sqrt_le_sqrt hmom.2.2)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have h2 := hcs_2.trans (Real.sqrt_le_sqrt hmom.2.1)
    have hrew : ((17 / 16 : ℝ) * (17 / 16 : ℝ) *
          (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) +
          (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ)) *
            (∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
              (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) +
          (17 / 16 : ℝ) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
            (∑ U ∈ powU2, mFrob2 (mSum U (Y_mat c))) +
          (m.choose u2 : ℝ) * ((17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) * (17 * (u2 : ℝ) ^ 2 / (m : ℝ)))) /
        ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 4) =
        (17 / 16 : ℝ) * (17 / 16 : ℝ) *
          ((∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) * mFrob2 (mSum U (Y_mat c))) / (m.choose u2 : ℝ)) / (u2 : ℝ) ^ 4 +
        (17 / 16 : ℝ) * (17 / (m : ℝ)) *
          ((∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) / (m.choose u2 : ℝ)) / (u2 : ℝ) ^ 2 +
        (17 / 16 : ℝ) * (17 / (m : ℝ) ^ 2) *
          ((∑ U ∈ powU2, mFrob2 (mSum U (Y_mat c))) / ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 2)) +
        (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ)) := by
      field_simp [hC2_pos.ne', hu2_pos.ne', hm_pos.ne']
    rw [hrew]
    refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) le_rfl
    · rw [mul_assoc (17 / 16 * (17 / 16) : ℝ)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) (by positivity)
    · have h2' : (17 / 16 : ℝ) * (17 / (m : ℝ)) *
          ((∑ U ∈ powU2, Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
            (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))))) / (m.choose u2 : ℝ)) ≤
          (17 / 16 : ℝ) * (17 / (m : ℝ)) * Real.sqrt et4 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      exact div_le_div_of_nonneg_right h2' (by positivity)
    · exact mul_le_mul_of_nonneg_left hz_le (by positivity)
  have hrat1 : ((u1 - 2 : ℕ) : ℝ) * (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 /
      ((m.choose r1 : ℝ) * (r1.choose 2 : ℝ) ^ 2) =
      (2 * (k1 : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) := by
    have hsym : m.choose u1 = m.choose (k1 - 1) := by
      rw [show u1 = m - (k1 - 1) by omega]; exact Nat.choose_symm (by omega)
    have hrel : r1 * (k1 + 1) * k1 * m.choose r1 = u1 * (u1 - 1) * (u1 - 2) * m.choose (k1 - 1) := by
      have c1 := Nat.choose_succ_right_eq m (k1 + 1)
      have c2 := Nat.choose_succ_right_eq m k1
      have c3 := Nat.choose_succ_right_eq m (k1 - 1)
      rw [show k1 + 1 + 1 = r1 by omega, show m - (k1 + 1) = u1 - 2 by omega] at c1
      rw [show m - k1 = u1 - 1 by omega] at c2
      rw [show k1 - 1 + 1 = k1 by omega, show m - (k1 - 1) = u1 by omega] at c3
      calc r1 * (k1 + 1) * k1 * m.choose r1
          = (k1 + 1) * k1 * (m.choose r1 * r1) := by ring
        _ = (k1 + 1) * k1 * (m.choose (k1 + 1) * (u1 - 2)) := by rw [c1]
        _ = k1 * (u1 - 2) * (m.choose (k1 + 1) * (k1 + 1)) := by ring
        _ = k1 * (u1 - 2) * (m.choose k1 * (u1 - 1)) := by rw [c2]
        _ = (u1 - 1) * (u1 - 2) * (m.choose k1 * k1) := by ring
        _ = (u1 - 1) * (u1 - 2) * (m.choose (k1 - 1) * u1) := by rw [c3]
        _ = u1 * (u1 - 1) * (u1 - 2) * m.choose (k1 - 1) := by ring
    have hrel_r : (r1 : ℝ) * ((k1 : ℝ) + 1) * (k1 : ℝ) * (m.choose r1 : ℝ) =
        (u1 : ℝ) * ((u1 : ℝ) - 1) * ((u1 - 2 : ℕ) : ℝ) * (m.choose u1 : ℝ) := by
      rw [hsym]
      have h1 : ((u1 - 1 : ℕ) : ℝ) = (u1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have h : ((r1 * (k1 + 1) * k1 * m.choose r1 : ℕ) : ℝ) =
          ((u1 * (u1 - 1) * (u1 - 2) * m.choose (k1 - 1) : ℕ) : ℝ) := by exact_mod_cast hrel
      push_cast at h; rw [h1] at h; exact h
    have hcr1_eq : (r1.choose 2 : ℝ) = (r1 : ℝ) * ((k1 : ℝ) + 1) / 2 := by
      have h2 : 2 * r1.choose 2 = r1 * (k1 + 1) := by
        rw [Nat.choose_two_right, show r1 - 1 = k1 + 1 by omega]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r1).two_dvd
      have h2r : 2 * (r1.choose 2 : ℝ) = (r1 : ℝ) * ((k1 : ℝ) + 1) := by exact_mod_cast h2
      linarith
    have hu1m1 : (0 : ℝ) < (u1 : ℝ) - 1 := by linarith [show (5 : ℝ) ≤ u1 by exact_mod_cast hu1_ge]
    rw [hcr1_eq]
    have hr1_ne : (r1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : r1 ≠ 0)
    have hk1p1_ne : (k1 : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hC_pos.ne', hu1m1.ne', hr1_ne, hk1p1_ne]
    have hmul := congrArg (fun x => (u1 : ℝ) * x) hrel_r
    linarith [hmul]
  have hrat2 : (m.choose u2 : ℝ) * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) /
      ((m.choose r1 : ℝ) * (r1.choose 2 : ℝ) ^ 2) =
      (k1.choose 2 : ℝ) / (r1.choose 2 : ℝ) := by
    have hsym : m.choose u2 = m.choose (k1 - 2) := by
      rw [show u2 = m - (k1 - 2) by omega]; exact Nat.choose_symm (by omega)
    have hrel : r1 * (k1 + 1) * k1 * (k1 - 1) * m.choose r1 =
        u2 * (u2 - 1) * (u2 - 2) * (u2 - 3) * m.choose (k1 - 2) := by
      have c1 := Nat.choose_succ_right_eq m (k1 + 1)
      have c2 := Nat.choose_succ_right_eq m k1
      have c3 := Nat.choose_succ_right_eq m (k1 - 1)
      have c4 := Nat.choose_succ_right_eq m (k1 - 2)
      rw [show k1 + 1 + 1 = r1 by omega, show m - (k1 + 1) = u2 - 3 by omega] at c1
      rw [show m - k1 = u2 - 2 by omega] at c2
      rw [show k1 - 1 + 1 = k1 by omega, show m - (k1 - 1) = u2 - 1 by omega] at c3
      rw [show k1 - 2 + 1 = k1 - 1 by omega, show m - (k1 - 2) = u2 by omega] at c4
      calc r1 * (k1 + 1) * k1 * (k1 - 1) * m.choose r1
          = (k1 + 1) * k1 * (k1 - 1) * (m.choose r1 * r1) := by ring
        _ = (k1 + 1) * k1 * (k1 - 1) * (m.choose (k1 + 1) * (u2 - 3)) := by rw [c1]
        _ = k1 * (k1 - 1) * (u2 - 3) * (m.choose (k1 + 1) * (k1 + 1)) := by ring
        _ = k1 * (k1 - 1) * (u2 - 3) * (m.choose k1 * (u2 - 2)) := by rw [c2]
        _ = (k1 - 1) * (u2 - 2) * (u2 - 3) * (m.choose k1 * k1) := by ring
        _ = (k1 - 1) * (u2 - 2) * (u2 - 3) * (m.choose (k1 - 1) * (u2 - 1)) := by rw [c3]
        _ = (u2 - 1) * (u2 - 2) * (u2 - 3) * (m.choose (k1 - 1) * (k1 - 1)) := by ring
        _ = (u2 - 1) * (u2 - 2) * (u2 - 3) * (m.choose (k1 - 2) * u2) := by rw [c4]
        _ = u2 * (u2 - 1) * (u2 - 2) * (u2 - 3) * m.choose (k1 - 2) := by ring
    have hc2 : ∀ x : ℕ, 2 ≤ x → 2 * (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) := fun x hx => by
      have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
      have h' : 2 * x.choose 2 = x * (x - 1) := by rw [Nat.choose_two_right]; exact h
      have h'' : ((2 * x.choose 2 : ℕ) : ℝ) = ((x * (x - 1) : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at h''; rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at h''; exact h''
    have hrel_r : 4 * (r1.choose 2 : ℝ) * (k1.choose 2 : ℝ) * (m.choose r1 : ℝ) =
        4 * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) * (m.choose u2 : ℝ) := by
      rw [hsym, show 4 * (r1.choose 2 : ℝ) * (k1.choose 2 : ℝ) = (2 * (r1.choose 2 : ℝ)) * (2 * (k1.choose 2 : ℝ)) by ring,
          show 4 * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) = (2 * (u2.choose 2 : ℝ)) * (2 * ((u2 - 2).choose 2 : ℝ)) by ring,
          hc2 r1 (by omega), hc2 k1 (by omega), hc2 u2 (by omega), hc2 (u2 - 2) (by omega)]
      have h : ((r1 * (k1 + 1) * k1 * (k1 - 1) * m.choose r1 : ℕ) : ℝ) =
          ((u2 * (u2 - 1) * (u2 - 2) * (u2 - 3) * m.choose (k1 - 2) : ℕ) : ℝ) := by exact_mod_cast hrel
      push_cast at h
      rw [Nat.cast_sub (by omega : 1 ≤ k1), Nat.cast_sub (by omega : 1 ≤ u2),
          Nat.cast_sub (by omega : 2 ≤ u2), Nat.cast_sub (by omega : 3 ≤ u2), Nat.cast_one] at h
      rw [Nat.cast_sub (by omega : 2 ≤ u2)]
      push_cast at h ⊢
      have hr1m : (r1 : ℝ) - 1 = (k1 : ℝ) + 1 := by
        have := congrArg (Nat.cast (R := ℝ)) (by omega : r1 - 1 = k1 + 1)
        rw [Nat.cast_sub (by omega : 1 ≤ r1)] at this; simpa using this
      rw [hr1m]; linarith
    field_simp [hC_pos.ne', hcr1_pos.ne']; linarith [hrel_r]
  let inner_sq : ℝ := (17 / 16 : ℝ) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * prod_ub +
    17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2
  have hS2_ratio : (m.choose u2 : ℝ) * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) *
      (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) + ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) * inner_sq) =
      (m.choose u2 : ℝ) * ((u2.choose 2 : ℝ) * ((m : ℝ) + 1)) +
      (1 / 4 : ℝ) * ((17 / 16 : ℝ) * ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 4 * prod_ub) +
        (m.choose u2 : ℝ) * (17 * (u2 : ℝ) ^ 2 * (m : ℝ))) := by
    have hu2m1_ne : (u2 : ℝ) - 1 ≠ 0 := by linarith [show (6 : ℝ) ≤ u2 by exact_mod_cast hu2_ge]
    have hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 := by
      have h := Nat.mul_div_cancel' (Nat.even_mul_pred_self u2).two_dvd
      have h' : 2 * u2.choose 2 = u2 * (u2 - 1) := by rw [Nat.choose_two_right]; exact h
      have h'' : ((2 * u2.choose 2 : ℕ) : ℝ) = ((u2 * (u2 - 1) : ℕ) : ℝ) := by exact_mod_cast h'
      push_cast at h''; rw [Nat.cast_sub (by omega : 1 ≤ u2), Nat.cast_one] at h''; linarith
    dsimp only [inner_sq]
    field_simp [hcu2m2_pos.ne']; rw [hcu2_eq]; field_simp [hu2m1_ne]; ring
  have hS2_fin : ∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 2),
        ∑ P1 ∈ (A \ D).powersetCard 2, ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1),
          mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1) ≤
      (m.choose u2 : ℝ) * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) *
        (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) + ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) * inner_sq) := by
    rw [hS2_swap]; refine hS2_comp.trans ?_
    have hC2_pos : (0 : ℝ) < (m.choose u2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : u2 ≤ m)
    have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by exact_mod_cast (by omega : 0 < u2)
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < (m.choose u2 : ℝ) * (u2 : ℝ) ^ 4)).mp hS2_U
    have hsum_le : (m.choose u2 : ℝ) * ((u2.choose 2 : ℝ) * ((m : ℝ) + 1)) +
        (1 / 4 : ℝ) * ((17 / 16 : ℝ) *
          ∑ U ∈ powU2,
            (((17 / 16 : ℝ) * Real.sqrt (mTr (mMul (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c)))
                (mMul (mSum U (Y_mat c)) (mSum U (Y_mat c))))) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ) ^ 2) *
             ((17 / 16 : ℝ) * mFrob2 (mSum U (Y_mat c)) + 17 * (u2 : ℝ) ^ 2 / (m : ℝ))) +
          (m.choose u2 : ℝ) * (17 * (u2 : ℝ) ^ 2 * (m : ℝ))) ≤
        (m.choose u2 : ℝ) * ((u2.choose 2 : ℝ) * ((m : ℝ) + 1)) +
        (1 / 4 : ℝ) * ((17 / 16 : ℝ) * ((m.choose u2 : ℝ) * (u2 : ℝ) ^ 4 * prod_ub) +
          (m.choose u2 : ℝ) * (17 * (u2 : ℝ) ^ 2 * (m : ℝ))) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (by linarith [hmul]) (by norm_num)) le_rfl) (by norm_num))
    exact hsum_le.trans_eq hS2_ratio.symm
  rw [Finset.sum_congr rfl hF_exp, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
  calc (1 / (r1.choose 2 : ℝ) ^ 2) *
          ((∑ A ∈ powR, ∑ B1 ∈ A.powersetCard k1, mFrob2 (X_E c B1 k1)) +
           (∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 1),
              ∑ a ∈ A \ D, ∑ b ∈ (A \ D).erase a, mInner (X_E c (insert a D) k1) (X_E c (insert b D) k1)) +
           (∑ A ∈ powR, ∑ D ∈ A.powersetCard (k1 - 2),
              ∑ P1 ∈ (A \ D).powersetCard 2, ∑ P2 ∈ ((A \ D).powersetCard 2).filter (Disjoint P1),
                mInner (X_E c (P1 ∪ D) k1) (X_E c (P2 ∪ D) k1))) / (m.choose r1 : ℝ)
      ≤ (1 / (r1.choose 2 : ℝ) ^ 2) *
          ((m.choose r1 : ℝ) * ((r1.choose 2 : ℝ) * ((m : ℝ) + 1)) +
           ((u1 - 2 : ℕ) : ℝ) * ((m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 *
             (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) +
           (m.choose u2 : ℝ) * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) *
             (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) + ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) * inner_sq)) /
          (m.choose r1 : ℝ) := by
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hS0 hS1) hS2_fin) (by positivity)) hC_pos.le
    _ = ((m : ℝ) + 1) / (r1.choose 2 : ℝ) +
        (((u1 - 2 : ℕ) : ℝ) * (m.choose u1 : ℝ) * (u1 : ℝ) ^ 2 /
          ((m.choose r1 : ℝ) * (r1.choose 2 : ℝ) ^ 2)) *
          (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) +
        ((m.choose u2 : ℝ) * (u2.choose 2 : ℝ) * ((u2 - 2).choose 2 : ℝ) /
          ((m.choose r1 : ℝ) * (r1.choose 2 : ℝ) ^ 2)) *
          (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) + ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) * inner_sq) := by
        field_simp [hC_pos.ne', hcr1_pos.ne']
    _ = ubF2 m k1 := by rw [hrat1, hrat2]; rfl

/-- **Convexity Extension (`avg_F_le_of_subset`):**
for `k ≤ r₀ ≤ r ≤ m`, averaging `F_val c A k` over larger subsets `r` only DECREASES the average! -/
theorem avg_F_le_of_subset {n m t k r₀ r : ℕ} (c : BalancedColoring n m t)
    (hk : k ≤ r₀) (hr₀ : r₀ ≤ r) (hr : r ≤ m) :
    (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r, F_val c A k) / (m.choose r : ℝ) ≤
      (∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀, F_val c A0 k) / (m.choose r₀ : ℝ) := by
  have hpoint : ∀ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
      F_val c A k ≤ (1 / (r.choose r₀ : ℝ)) * ∑ A0 ∈ A.powersetCard r₀, F_val c A0 k := by
    intro A hA
    have hAc : A.card = r := (Finset.mem_powersetCard.mp hA).2
    have hrr0_pos : (0 : ℝ) < (r.choose r₀ : ℝ) := by exact_mod_cast Nat.choose_pos hr₀
    have hS_avg : mMul (projPi n) (mMul (S_mat c A k) (projPi n)) =
        mSmul (1 / (r.choose r₀ : ℝ))
          (mSum (A.powersetCard r₀) (fun A0 => mMul (projPi n) (mMul (S_mat c A0 k) (projPi n)))) := by
      have hcnt : ∀ B ∈ A.powersetCard k, ((A.powersetCard r₀).filter (fun A0 => B ⊆ A0)).card =
          (r - k).choose (r₀ - k) := fun B hB => by
        have hB' := Finset.mem_powersetCard.mp hB
        have heq : ((A.powersetCard r₀).filter (fun A0 => B ⊆ A0)).card = ((A \ B).powersetCard (r₀ - k)).card :=
          Finset.card_bij (fun A0 _ => A0 \ B)
            (fun A0 h0 => by
              have h0' := Finset.mem_filter.mp h0; have hm := Finset.mem_powersetCard.mp h0'.1
              exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff hm.1 subset_rfl,
                by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h0'.2, hm.2, hB'.2]⟩)
            (fun A1 h1 A2 h2 he => by
              have := congrArg (· ∪ B) he
              simpa [Finset.sdiff_union_of_subset (Finset.mem_filter.mp h1).2,
                     Finset.sdiff_union_of_subset (Finset.mem_filter.mp h2).2] using this)
            (fun T hT => by
              have hT' := Finset.mem_powersetCard.mp hT
              have hd : Disjoint T B := Finset.disjoint_left.mpr fun x h1 h2 => (Finset.mem_sdiff.mp (hT'.1 h1)).2 h2
              exact ⟨T ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
                ⟨Finset.union_subset (hT'.1.trans Finset.sdiff_subset) hB'.1,
                 by rw [Finset.card_union_of_disjoint hd, hT'.2, hB'.2]; omega⟩, Finset.subset_union_right⟩,
                Finset.union_sdiff_cancel_right hd⟩)
        rw [heq, Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_eq_left.mpr hB'.1, hAc, hB'.2]
      have hrat : ((r - k).choose (r₀ - k) : ℝ) / ((r.choose r₀ : ℝ) * (r₀.choose k : ℝ)) =
          1 / (r.choose k : ℝ) := by
        have hnat : r.choose r₀ * r₀.choose k = r.choose k * (r - k).choose (r₀ - k) := by
          have d1 := Nat.choose_mul_factorial_mul_factorial (n := r - k) (k := r₀ - k) (by omega)
          have d2 := Nat.choose_mul_factorial_mul_factorial (n := r) (k := k) (by omega)
          have d3 := Nat.choose_mul_factorial_mul_factorial (n := r) (k := r₀) hr₀
          have d4 := Nat.choose_mul_factorial_mul_factorial (n := r₀) (k := k) hk
          have hsub : r - k - (r₀ - k) = r - r₀ := by omega
          rw [hsub] at d1
          have hpos : 0 < k.factorial * (r₀ - k).factorial * (r - r₀).factorial := by positivity
          apply Nat.eq_of_mul_eq_mul_right hpos
          calc r.choose r₀ * r₀.choose k * (k.factorial * (r₀ - k).factorial * (r - r₀).factorial)
              = r.choose r₀ * (r₀.choose k * k.factorial * (r₀ - k).factorial) * (r - r₀).factorial := by ring
            _ = r.choose r₀ * r₀.factorial * (r - r₀).factorial := by rw [d4]
            _ = r.factorial := d3
            _ = r.choose k * k.factorial * (r - k).factorial := d2.symm
            _ = r.choose k * k.factorial * ((r - k).choose (r₀ - k) * (r₀ - k).factorial * (r - r₀).factorial) := by rw [d1]
            _ = r.choose k * (r - k).choose (r₀ - k) * (k.factorial * (r₀ - k).factorial * (r - r₀).factorial) := by ring
        have hr' : (r.choose r₀ : ℝ) * (r₀.choose k : ℝ) = (r.choose k : ℝ) * ((r - k).choose (r₀ - k) : ℝ) := by
          exact_mod_cast hnat
        have hck_pos : (0 : ℝ) < (r.choose k : ℝ) := by exact_mod_cast Nat.choose_pos (hk.trans hr₀)
        have hcr0k_pos : (0 : ℝ) < (r₀.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
        field_simp [hrr0_pos.ne', hcr0k_pos.ne', hck_pos.ne']; linarith
      funext i j
      simp only [S_mat, mMul_mSmul, mSmul_mMul, mMul_mSum, mSum_mMul, mSmul, mSum, hAc]
      have hconst : ∀ A0 ∈ A.powersetCard r₀, (A0.card.choose k : ℝ) = (r₀.choose k : ℝ) :=
        fun A0 h0 => by rw [(Finset.mem_powersetCard.mp h0).2]
      calc (1 / (r.choose k : ℝ)) * ∑ B ∈ A.powersetCard k, (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j
          = ((r - k).choose (r₀ - k) : ℝ) / ((r.choose r₀ : ℝ) * (r₀.choose k : ℝ)) *
              ∑ B ∈ A.powersetCard k, (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j := by rw [hrat]
        _ = (1 / (r.choose r₀ : ℝ)) * ((1 / (r₀.choose k : ℝ)) *
              ∑ B ∈ A.powersetCard k, (((A.powersetCard r₀).filter (fun A0 => B ⊆ A0)).card : ℝ) *
                (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j) := by
            have hsum_in : ∑ B ∈ A.powersetCard k, (((A.powersetCard r₀).filter (fun A0 => B ⊆ A0)).card : ℝ) *
                (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j =
                ((r - k).choose (r₀ - k) : ℝ) *
                  ∑ B ∈ A.powersetCard k, (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B hB => by rw [hcnt B hB]
            rw [hsum_in]; ring
        _ = (1 / (r.choose r₀ : ℝ)) * ∑ A0 ∈ A.powersetCard r₀,
              (1 / (A0.card.choose k : ℝ)) *
                ∑ B ∈ A0.powersetCard k, (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j := by
            congr 1
            have hsw : ∑ B ∈ A.powersetCard k, (((A.powersetCard r₀).filter (fun A0 => B ⊆ A0)).card : ℝ) *
                  (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j =
                ∑ A0 ∈ A.powersetCard r₀, ∑ B ∈ A0.powersetCard k,
                  (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j := by
              calc _ = ∑ B ∈ A.powersetCard k, ∑ A0 ∈ A.powersetCard r₀,
                        if B ⊆ A0 then (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j else 0 :=
                      Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
                _ = ∑ A0 ∈ A.powersetCard r₀, ∑ B ∈ A.powersetCard k,
                      if B ⊆ A0 then (mMul (projPi n) (mMul (E_mat c B k) (projPi n))) i j else 0 := Finset.sum_comm
                _ = _ := Finset.sum_congr rfl fun A0 h0 => by
                      rw [← Finset.sum_filter]; congr 1; ext B
                      simp only [Finset.mem_filter, Finset.mem_powersetCard]
                      exact ⟨fun ⟨⟨_, hc⟩, hs⟩ => ⟨hs, hc⟩,
                             fun ⟨hs, hc⟩ => ⟨⟨hs.trans (Finset.mem_powersetCard.mp h0).1, hc⟩, hs⟩⟩
            rw [hsw, Finset.mul_sum]
            exact Finset.sum_congr rfl fun A0 h0 => by rw [hconst A0 h0]
    rw [F_val, hS_avg, mFrob2_mSmul]
    calc (1 / (r.choose r₀ : ℝ)) ^ 2 * _
        ≤ (1 / (r.choose r₀ : ℝ)) ^ 2 * ((A.powersetCard r₀).card * ∑ A0 ∈ A.powersetCard r₀, F_val c A0 k) :=
          mul_le_mul_of_nonneg_left (mFrob2_mSum_le _ _) (sq_nonneg _)
      _ = (1 / (r.choose r₀ : ℝ)) * ∑ A0 ∈ A.powersetCard r₀, F_val c A0 k := by
          rw [Finset.card_powersetCard, hAc]; field_simp [hrr0_pos.ne']
  have hsum_ub : ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r, F_val c A k ≤
      (1 / (r.choose r₀ : ℝ)) * (((m - r₀).choose (r - r₀) : ℝ) *
        ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀, F_val c A0 k) := by
    calc _ ≤ (1 / (r.choose r₀ : ℝ)) * ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
              ∑ A0 ∈ A.powersetCard r₀, F_val c A0 k := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hpoint
      _ = (1 / (r.choose r₀ : ℝ)) * ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀,
            (((Finset.univ : Finset (Fin m)).powersetCard r).filter (fun A => A0 ⊆ A)).card * F_val c A0 k := by
            congr 1
            calc _ = ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                      ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀,
                        if A0 ⊆ A then F_val c A0 k else 0 :=
                    Finset.sum_congr rfl fun A _ => by
                      rw [← Finset.sum_filter]; congr 1; ext A0; simp [Finset.mem_powersetCard, and_comm]
              _ = ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀,
                    ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard r,
                      if A0 ⊆ A then F_val c A0 k else 0 := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
            congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun A0 h0 => ?_
            have hcs := card_powersetCard_superset A0 (u := r) (by rw [(Finset.mem_powersetCard.mp h0).2]; exact hr₀)
            simp only [(Finset.mem_powersetCard.mp h0).2, Fintype.card_fin] at hcs
            rw [hcs]
  have hcmr_pos : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr
  have hcmr0_pos : (0 : ℝ) < (m.choose r₀ : ℝ) := by exact_mod_cast Nat.choose_pos (hr₀.trans hr)
  have hrr0_pos : (0 : ℝ) < (r.choose r₀ : ℝ) := by exact_mod_cast Nat.choose_pos hr₀
  have hnat : m.choose r * r.choose r₀ = m.choose r₀ * (m - r₀).choose (r - r₀) := by
    have d1 := Nat.choose_mul_factorial_mul_factorial (n := m - r₀) (k := r - r₀) (by omega)
    have d2 := Nat.choose_mul_factorial_mul_factorial (n := m) (k := r₀) (hr₀.trans hr)
    have d3 := Nat.choose_mul_factorial_mul_factorial (n := m) (k := r) hr
    have d4 := Nat.choose_mul_factorial_mul_factorial (n := r) (k := r₀) hr₀
    have hsub : m - r₀ - (r - r₀) = m - r := by omega
    rw [hsub] at d1
    have hpos : 0 < r₀.factorial * (r - r₀).factorial * (m - r).factorial := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc m.choose r * r.choose r₀ * (r₀.factorial * (r - r₀).factorial * (m - r).factorial)
        = m.choose r * (r.choose r₀ * r₀.factorial * (r - r₀).factorial) * (m - r).factorial := by ring
      _ = m.choose r * r.factorial * (m - r).factorial := by rw [d4]
      _ = m.factorial := d3
      _ = m.choose r₀ * r₀.factorial * (m - r₀).factorial := d2.symm
      _ = m.choose r₀ * r₀.factorial * ((m - r₀).choose (r - r₀) * (r - r₀).factorial * (m - r).factorial) := by rw [d1]
      _ = m.choose r₀ * (m - r₀).choose (r - r₀) * (r₀.factorial * (r - r₀).factorial * (m - r).factorial) := by ring
  have hrat : ((m - r₀).choose (r - r₀) : ℝ) / ((m.choose r : ℝ) * (r.choose r₀ : ℝ)) =
      1 / (m.choose r₀ : ℝ) := by
    have h : (m.choose r : ℝ) * (r.choose r₀ : ℝ) = (m.choose r₀ : ℝ) * ((m - r₀).choose (r - r₀) : ℝ) := by
      exact_mod_cast hnat
    field_simp [hcmr_pos.ne', hrr0_pos.ne', hcmr0_pos.ne']; linarith
  calc _ ≤ ((1 / (r.choose r₀ : ℝ)) * (((m - r₀).choose (r - r₀) : ℝ) *
            ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀, F_val c A0 k)) / (m.choose r : ℝ) :=
          div_le_div_of_nonneg_right hsum_ub hcmr_pos.le
    _ = (((m - r₀).choose (r - r₀) : ℝ) / ((m.choose r : ℝ) * (r.choose r₀ : ℝ))) *
          ∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀, F_val c A0 k := by ring
    _ = (∑ A0 ∈ (Finset.univ : Finset (Fin m)).powersetCard r₀, F_val c A0 k) / (m.choose r₀ : ℝ) := by
          rw [hrat]; ring

/-! ### Section 5: Trace-to-Rainbow-Cycle Bridge & Positive-Density Lower Bound -/

private lemma mTr_mMul_ds_ge {n : ℕ} (hn : 0 < n) {P Q : Mat n}
    (hP : IsDoublyStoch P) (hQ : IsDoublyStoch Q) :
    1 - Real.sqrt (mFrob2 (mMul (projPi n) (mMul P (projPi n))) *
      mFrob2 (mMul (projPi n) (mMul Q (projPi n)))) ≤ mTr (mMul P Q) := by
  have hn_r : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  let J : Mat n := fun _ _ => 1 / (n : ℝ)
  let XP := mMul (projPi n) (mMul P (projPi n))
  let XQ := mMul (projPi n) (mMul Q (projPi n))
  have hPi_add_J : mAdd (projPi n) J = mId n := by
    funext i j; simp [mAdd, projPi, J, mId]
  have hJ_J : mMul J J = J := by
    funext i j; simp only [mMul, J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_r]
  have hPi_J : mMul (projPi n) J = mZero n := by
    funext i j; simp only [mMul, projPi, J, mZero, sub_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ k : Fin n, (if i = k then (1 : ℝ) else 0) * (1 / (n : ℝ)) = 1 / (n : ℝ) := by simp
    rw [h1]; field_simp [hn_r]; ring
  have hJ_Pi : mMul J (projPi n) = mZero n := by
    funext i j; simp only [mMul, projPi, J, mZero, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ k : Fin n, (1 / (n : ℝ)) * (if k = j then (1 : ℝ) else 0) = 1 / (n : ℝ) := by simp
    rw [h1]; field_simp [hn_r]; ring
  have hds_eq : ∀ {R : Mat n}, IsDoublyStoch R →
      R = mAdd (mMul (projPi n) (mMul R (projPi n))) J := fun {R} hR => by
    have hRJ : mMul R J = J := by
      funext i j; simp only [mMul, J, ← Finset.sum_mul, hR.row_sum i, one_mul]
    have hJR : mMul J R = J := by
      funext i j; simp only [mMul, J, ← Finset.mul_sum, hR.col_sum j, mul_one]
    calc R = mMul (mId n) (mMul R (mId n)) := by rw [mMul_mId, mId_mMul]
      _ = mMul (mAdd (projPi n) J) (mMul R (mAdd (projPi n) J)) := by rw [hPi_add_J]
      _ = mAdd (mAdd (mMul (projPi n) (mMul R (projPi n))) (mMul (projPi n) (mMul R J)))
            (mAdd (mMul J (mMul R (projPi n))) (mMul J (mMul R J))) := by
            simp only [mMul_mAdd, mAdd_mMul]; funext i j; simp only [mAdd]; ring
      _ = mAdd (mMul (projPi n) (mMul R (projPi n))) J := by
            rw [hRJ, ← mMul_assoc J R (projPi n), hJR, hPi_J, hJ_Pi, hJ_J]
            funext i j; simp [mAdd, mZero]
  have htr_eq : mTr (mMul P Q) = mTr (mMul XP XQ) + 1 := by
    have hmul : mMul P Q = mAdd (mMul XP XQ) J := by
      calc mMul P Q = mMul (mAdd XP J) (mAdd XQ J) := by rw [← hds_eq hP, ← hds_eq hQ]
        _ = mAdd (mAdd (mMul XP XQ) (mMul XP J)) (mAdd (mMul J XQ) (mMul J J)) := by
              simp only [mMul_mAdd, mAdd_mMul]; funext i j; simp only [mAdd]; ring
        _ = mAdd (mMul XP XQ) J := by
              have h1 : mMul XP J = mZero n := by
                simp only [XP, mMul_assoc, hPi_J, mMul_mZero]
              have h2 : mMul J XQ = mZero n := by
                simp only [XQ, ← mMul_assoc, hJ_Pi, mZero_mMul]
              rw [h1, h2, hJ_J]; funext i j; simp [mAdd, mZero]
    have htrJ : mTr J = 1 := by
      simp only [mTr, J, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_r]
    rw [hmul, mTr_mAdd, htrJ]
  have hcs : (mTr (mMul XP XQ)) ^ 2 ≤ mFrob2 XP * mFrob2 XQ := by
    have htr_in : mTr (mMul XP XQ) = mInner XP (mTrans XQ) := by
      simp only [mTr, mMul, mInner, mTrans]
    rw [htr_in, ← mFrob2_mTrans XQ]
    exact mInner_sq_le XP (mTrans XQ)
  have hge : -Real.sqrt (mFrob2 XP * mFrob2 XQ) ≤ mTr (mMul XP XQ) := by
    have habs : |mTr (mMul XP XQ)| ≤ Real.sqrt (mFrob2 XP * mFrob2 XQ) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hcs
    exact (abs_le.mp habs).1
  linarith

theorem mTr_S_mul_S_ge {n m t k1 k2 : ℕ} (c : BalancedColoring n m t) (hn : 0 < n) (ht : 0 < t)
    (A B : Finset (Fin m)) (hA : k1 ≤ A.card) (hB : k2 ≤ B.card) :
    1 - Real.sqrt (F_val c A k1 * F_val c B k2) ≤ mTr (mMul (S_mat c A k1) (S_mat c B k2)) :=
  mTr_mMul_ds_ge hn (isDoublyStoch_S_mat c ht A hA) (isDoublyStoch_S_mat c ht B hB)

theorem exists_partition_tr_gt_half {n m t k1 k2 : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 0 < t) (hk1 : 4 ≤ k1) (hk2 : 3 ≤ k2)
    (hm : k1 + k2 + 3 ≤ m) (hprod : ubF2 m k1 * ubF1 m k2 < 1 / 4) :
    ∃ A ∈ (Finset.univ : Finset (Fin m)).powersetCard (k1 + 2),
      (1 / 2 : ℝ) < mTr (mMul (S_mat c A k1) (S_mat c (Finset.univ \ A) k2)) := by
  let powR := (Finset.univ : Finset (Fin m)).powersetCard (k1 + 2)
  have hC_pos : (0 : ℝ) < (m.choose (k1 + 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : k1 + 2 ≤ m)
  have hcardR : (powR.card : ℝ) = (m.choose (k1 + 2) : ℝ) := by
    simp [powR, Finset.card_powersetCard]
  have hF2 : (∑ A ∈ powR, F_val c A k1) / (m.choose (k1 + 2) : ℝ) ≤ ubF2 m k1 :=
    avg_F2_le c hn ht hk1 (by omega)
  have hcomp_eq : (∑ A ∈ powR, F_val c (Finset.univ \ A) k2) / (m.choose (k1 + 2) : ℝ) =
      (∑ B ∈ (Finset.univ : Finset (Fin m)).powersetCard (m - (k1 + 2)), F_val c B k2) /
        (m.choose (m - (k1 + 2)) : ℝ) := by
    have hch : m.choose (k1 + 2) = m.choose (m - (k1 + 2)) :=
      (Nat.choose_symm (by omega : k1 + 2 ≤ m)).symm
    rw [hch]; congr 1
    refine Finset.sum_bij (fun A _ => Finset.univ \ A) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_powersetCard] at hA ⊢
      exact ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
          Finset.card_univ, Fintype.card_fin, hA.2]⟩
    · intro A1 _ A2 _ h
      ext x; have := congrArg (fun S => x ∈ S) h; simpa [not_iff_not] using this
    · intro B hB
      rw [Finset.mem_powersetCard] at hB
      refine ⟨Finset.univ \ B, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        by ext x; simp⟩
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ B),
        Finset.card_univ, Fintype.card_fin, hB.2]; omega
    · intro _ _; rfl
  have hF1 : (∑ A ∈ powR, F_val c (Finset.univ \ A) k2) / (m.choose (k1 + 2) : ℝ) ≤ ubF1 m k2 := by
    rw [hcomp_eq]
    exact (avg_F_le_of_subset c (by omega : k2 ≤ k2 + 1) (by omega : k2 + 1 ≤ m - (k1 + 2))
      (by omega : m - (k1 + 2) ≤ m)).trans (avg_F1_le c hn ht hk2 (by omega))
  have hcs_sum : (∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2)) ^ 2 ≤
      (∑ A ∈ powR, F_val c A k1) * (∑ A ∈ powR, F_val c (Finset.univ \ A) k2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq powR
      (fun A => Real.sqrt (F_val c A k1))
      (fun A => Real.sqrt (F_val c (Finset.univ \ A) k2))
    have hl : ∑ A ∈ powR, Real.sqrt (F_val c A k1) * Real.sqrt (F_val c (Finset.univ \ A) k2) =
        ∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2) :=
      Finset.sum_congr rfl fun A _ => (Real.sqrt_mul (mFrob2_nonneg _) _).symm
    have hr1 : ∑ A ∈ powR, (Real.sqrt (F_val c A k1)) ^ 2 = ∑ A ∈ powR, F_val c A k1 :=
      Finset.sum_congr rfl fun A _ => Real.sq_sqrt (mFrob2_nonneg _)
    have hr2 : ∑ A ∈ powR, (Real.sqrt (F_val c (Finset.univ \ A) k2)) ^ 2 =
        ∑ A ∈ powR, F_val c (Finset.univ \ A) k2 :=
      Finset.sum_congr rfl fun A _ => Real.sq_sqrt (mFrob2_nonneg _)
    rwa [hl, hr1, hr2] at h
  have hS1_nn : 0 ≤ (∑ A ∈ powR, F_val c A k1) / (m.choose (k1 + 2) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mFrob2_nonneg _) hC_pos.le
  have hS2_nn : 0 ≤ (∑ A ∈ powR, F_val c (Finset.univ \ A) k2) / (m.choose (k1 + 2) : ℝ) :=
    div_nonneg (Finset.sum_nonneg fun _ _ => mFrob2_nonneg _) hC_pos.le
  have havg_sq : ((∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2)) /
      (m.choose (k1 + 2) : ℝ)) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
    calc _ = (∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2)) ^ 2 /
              (m.choose (k1 + 2) : ℝ) ^ 2 := by ring
      _ ≤ ((∑ A ∈ powR, F_val c A k1) * (∑ A ∈ powR, F_val c (Finset.univ \ A) k2)) /
              (m.choose (k1 + 2) : ℝ) ^ 2 := div_le_div_of_nonneg_right hcs_sum (sq_nonneg _)
      _ = ((∑ A ∈ powR, F_val c A k1) / (m.choose (k1 + 2) : ℝ)) *
            ((∑ A ∈ powR, F_val c (Finset.univ \ A) k2) / (m.choose (k1 + 2) : ℝ)) := by ring
      _ ≤ ubF2 m k1 * ubF1 m k2 :=
            mul_le_mul hF2 hF1 hS2_nn (hS1_nn.trans hF2)
      _ < (1 / 2 : ℝ) ^ 2 := by linarith [hprod]
  have havg_lt : ∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2) <
      ∑ _A ∈ powR, (1 / 2 : ℝ) := by
    have hnn : 0 ≤ (∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2)) /
        (m.choose (k1 + 2) : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hC_pos.le
    have hlt : (∑ A ∈ powR, Real.sqrt (F_val c A k1 * F_val c (Finset.univ \ A) k2)) /
        (m.choose (k1 + 2) : ℝ) < 1 / 2 := by nlinarith
    rw [Finset.sum_const, nsmul_eq_mul, hcardR]
    exact (div_lt_iff₀ hC_pos).mp hlt |> fun h => by linarith
  have hne : powR.Nonempty := Finset.card_pos.mp (by
    rw [show powR.card = m.choose (k1 + 2) by simp [powR, Finset.card_powersetCard]]
    exact Nat.choose_pos (by omega))
  rcases Finset.exists_lt_of_sum_lt havg_lt with ⟨A, hA, hAlt⟩
  have hAc : A.card = k1 + 2 := (Finset.mem_powersetCard.mp hA).2
  have hBc : (Finset.univ \ A).card = m - (k1 + 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hAc]
  have htr := mTr_S_mul_S_ge (k1 := k1) (k2 := k2) c (by omega : 0 < n) ht A (Finset.univ \ A) (by omega) (by omega)
  exact ⟨A, hA, by linarith⟩

/-- Cyclic successor on `Fin k` (`k > 0`). -/
def cycNext {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ hk⟩

/-- Open rainbow-colored walks of length `k` from `u` to `v` with step-color sequence `h`. -/
def openWalks {n m t k : ℕ} (c : BalancedColoring n m t) (h : Fin k → Fin m)
    (u v : Fin n) : Finset (Fin (k + 1) → Fin n) :=
  Finset.univ.filter fun w =>
    w 0 = u ∧ w (Fin.last k) = v ∧
    ∀ i : Fin k, w i.castSucc ≠ w i.succ ∧ c.color (w i.castSucc) (w i.succ) = h i

/-- Closed walks of length `k` with step-color sequence `h`. -/
def closedWalks {n m t k : ℕ} (c : BalancedColoring n m t) (hk : 0 < k)
    (h : Fin k → Fin m) : Finset (Fin k → Fin n) :=
  Finset.univ.filter fun w =>
    ∀ i : Fin k, w i ≠ w (cycNext hk i) ∧ c.color (w i) (w (cycNext hk i)) = h i

lemma walkProd_eq_openWalks {n m t : ℕ} (c : BalancedColoring n m t) (ht : 0 < t) :
    ∀ {k : ℕ} (h : Fin k → Fin m) (u v : Fin n),
      walkProd c h u v = (1 / (t : ℝ) ^ k) * ((openWalks c h u v).card : ℝ)
  | 0, h, u, v => by
      simp only [walkProd, mId, pow_zero, div_one, one_mul]
      by_cases huv : u = v
      · subst huv
        have hs : openWalks c h u u = {fun _ => u} := by
          ext w; simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨h0, _, _⟩; funext i; exact (Fin.eq_zero i) ▸ h0
          · rintro rfl; exact ⟨rfl, rfl, fun i => Fin.elim0 i⟩
        rw [if_pos rfl, hs, Finset.card_singleton, Nat.cast_one]
      · have hs : openWalks c h u v = ∅ := by
          ext w; simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨h0, hl, _⟩; exact huv (h0.symm.trans hl)
        rw [if_neg huv, hs, Finset.card_empty, Nat.cast_zero]
  | k + 1, h, u, v => by
      have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
      let htail : Fin k → Fin m := fun i => h i.succ
      have hcard : (openWalks c h u v).card =
          ∑ x ∈ Finset.univ.filter (fun x : Fin n => u ≠ x ∧ c.color u x = h 0),
            (openWalks c htail x v).card := by
        let S := (Finset.univ.filter (fun x : Fin n => u ≠ x ∧ c.color u x = h 0)).sigma
          (fun x => openWalks c htail x v)
        have hbij : (openWalks c h u v).card = S.card := by
          refine Finset.card_bij
            (fun w _ => ⟨w 1, fun i => w i.succ⟩) ?_ ?_ ?_
          · intro w hw
            simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw
            refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hw.2.1, fun i => ?_⟩⟩
            · have h0 := hw.2.2 0; simpa [hw.1] using h0
            · simpa [htail] using hw.2.2 i.succ
          · intro w1 hw1 w2 hw2 heq
            simp only [openWalks, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
            have htail_eq : (fun i : Fin (k + 1) => w1 i.succ) = fun i => w2 i.succ :=
              eq_of_heq (Sigma.mk.inj heq).2
            funext i
            refine Fin.cases ?_ ?_ i
            · rw [hw1.1, hw2.1]
            · intro j; exact congrFun htail_eq j
          · rintro ⟨x, wt⟩ hx
            have hx1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).1).2
            have hx2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
            refine ⟨Fin.cons u wt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, ?_, ?_⟩, ?_⟩
            · change wt (Fin.last k) = v; exact hx2.2.1
            · intro i; refine Fin.cases ?_ ?_ i
              · change u ≠ wt 0 ∧ c.color u (wt 0) = h 0; dsimp only at hx1 hx2; rw [hx2.1]; exact hx1
              · intro j; simpa [htail, Fin.cons_succ] using hx2.2.2 j
            · have h1 : (Fin.cons u wt : Fin (k + 2) → Fin n) 1 = x := by
                change wt 0 = x; exact hx2.1
              have h2 : (fun i : Fin (k + 1) => (Fin.cons u wt : Fin (k + 2) → Fin n) i.succ) = wt := by
                funext i; simp [Fin.cons_succ]
              exact Sigma.ext h1 (heq_of_eq h2)
        rw [hbij, Finset.card_sigma]
      calc walkProd c h u v
          = ∑ x : Fin n, colorMat c (h 0) u x * walkProd c htail x v := rfl
        _ = ∑ x : Fin n, (if u ≠ x ∧ c.color u x = h 0 then (1 / (t : ℝ)) else 0) *
              ((1 / (t : ℝ) ^ k) * ((openWalks c htail x v).card : ℝ)) :=
            Finset.sum_congr rfl fun x _ => by
              rw [colorMat, walkProd_eq_openWalks c ht htail x v]
        _ = (1 / (t : ℝ) ^ (k + 1)) *
              ∑ x ∈ Finset.univ.filter (fun x : Fin n => u ≠ x ∧ c.color u x = h 0),
                ((openWalks c htail x v).card : ℝ) := by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            split_ifs
            · rw [pow_succ]; field_simp [ht_ne]
            · simp
        _ = (1 / (t : ℝ) ^ (k + 1)) * ((openWalks c h u v).card : ℝ) := by
            rw [hcard, Nat.cast_sum]

lemma mTr_walkProd_eq_closedWalks {n m t k : ℕ} (c : BalancedColoring n m t)
    (ht : 0 < t) (hk : 0 < k) (h : Fin k → Fin m) :
    mTr (walkProd c h) = (1 / (t : ℝ) ^ k) * ((closedWalks c hk h).card : ℝ) := by
  have hcard : ∑ u : Fin n, (openWalks c h u u).card = (closedWalks c hk h).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => fun i : Fin k => p.2 i.castSucc) ?_ ?_ ?_
    · rintro ⟨u, w⟩ hp
      have hw := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      simp only [closedWalks, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i
      by_cases hi : i.val + 1 < k
      · have hnxt : cycNext hk i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
        rw [hnxt]; exact hw.2.2 i
      · have heq : i.val + 1 = k := by omega
        have hnxt : cycNext hk i = ⟨0, hk⟩ := Fin.ext (by dsimp [cycNext]; rw [heq, Nat.mod_self])
        have hsucc : i.succ = Fin.last k := Fin.ext (by simp [heq])
        rw [hnxt]
        have hstep := hw.2.2 i
        rw [hsucc, hw.2.1, ← hw.1] at hstep
        exact hstep
    · rintro ⟨u1, w1⟩ hp1 ⟨u2, w2⟩ hp2 heq
      have hw1 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp1).2).2
      have hw2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp2).2).2
      dsimp only at hw1 hw2 heq
      have hu : u1 = u2 := by
        have := congrFun heq ⟨0, hk⟩; exact hw1.1.symm.trans (this.trans hw2.1)
      subst hu
      have hw_eq : w1 = w2 := by
        funext j
        by_cases hj : j.val < k
        · exact congrFun heq ⟨j.val, hj⟩
        · have hj' : j = Fin.last k := Fin.ext (by simp; omega)
          rw [hj', hw1.2.1, hw2.2.1]
      exact Sigma.ext rfl (heq_of_eq hw_eq)
    · intro wc hwc
      have hw := (Finset.mem_filter.mp hwc).2
      let w : Fin (k + 1) → Fin n := fun j =>
        if hj : j.val < k then wc ⟨j.val, hj⟩ else wc ⟨0, hk⟩
      refine ⟨⟨wc ⟨0, hk⟩, w⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [w, hk], by simp [w], fun i => ?_⟩⟩, ?_⟩
      · dsimp only
        by_cases hi : i.val + 1 < k
        · have hnxt : cycNext hk i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)
          have h1 : w i.castSucc = wc i := dif_pos i.isLt
          have h2 : w i.succ = wc (cycNext hk i) := by rw [hnxt]; exact dif_pos hi
          rw [h1, h2]; exact hw i
        · have heq : i.val + 1 = k := by omega
          have hnxt : cycNext hk i = ⟨0, hk⟩ := Fin.ext (by dsimp [cycNext]; rw [heq, Nat.mod_self])
          have h1 : w i.castSucc = wc i := dif_pos i.isLt
          have h2 : w i.succ = wc (cycNext hk i) := by
            rw [hnxt]; exact dif_neg (by dsimp; omega)
          rw [h1, h2]; exact hw i
      · funext i; exact dif_pos i.isLt
  simp only [mTr]
  calc ∑ u : Fin n, walkProd c h u u
      = ∑ u : Fin n, (1 / (t : ℝ) ^ k) * ((openWalks c h u u).card : ℝ) :=
        Finset.sum_congr rfl fun u _ => walkProd_eq_openWalks c ht h u u
    _ = (1 / (t : ℝ) ^ k) * ((∑ u : Fin n, (openWalks c h u u).card : ℕ) : ℝ) := by
        rw [← Finset.mul_sum, Nat.cast_sum]
    _ = (1 / (t : ℝ) ^ k) * ((closedWalks c hk h).card : ℝ) := by rw [hcard]

private lemma card_color_nbrs_le {n m t : ℕ} (c : BalancedColoring n m t) (u : Fin n) (a : Fin m) :
    (Finset.univ.filter (fun v : Fin n => u ≠ v ∧ c.color u v = a)).card ≤ t := by
  have heq : Finset.univ.filter (fun v : Fin n => u ≠ v ∧ c.color u v = a) =
      Finset.univ.filter (fun v : Fin n => v ≠ u ∧ c.color u v = a) := by
    ext v; simp [ne_comm]
  rw [heq]; exact (c.deg_eq u a).le

private lemma card_closedWalks_pair_eq_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (hk : 2 ≤ k) (h : Fin k → Fin m) (i j : Fin k) (hij : i.val < j.val) :
    ((closedWalks c (by omega) h).filter (fun w => w i = w j)).card ≤ n * t ^ (k - 2) := by
  have hk0 : 0 < k := by omega
  let W := (closedWalks c hk0 h).filter (fun w => w i = w j)
  let idx : Fin k → Fin k := fun s => ⟨(i.val + s.val) % k, Nat.mod_lt _ hk0⟩
  let d : ℕ := j.val - i.val
  have hd_pos : 1 ≤ d := by omega
  have hd_lt : d < k := by omega
  have hidx_0 : idx ⟨0, hk0⟩ = i := Fin.ext (by dsimp [idx]; exact Nat.mod_eq_of_lt i.isLt)
  have hidx_d : idx ⟨d, hd_lt⟩ = j := Fin.ext (by
    dsimp [idx, d]; rw [show i.val + (j.val - i.val) = j.val by omega, Nat.mod_eq_of_lt j.isLt])
  have hidx_next : ∀ (s : ℕ) (hs : s + 1 < k),
      cycNext hk0 (idx ⟨s, by omega⟩) = idx ⟨s + 1, hs⟩ := fun s hs => Fin.ext (by
    dsimp [cycNext, idx]; rw [Nat.mod_add_mod, add_assoc])
  let pref : (r : ℕ) → (hr : r ≤ k) → Finset (Fin r → Fin n) :=
    fun r hr => W.image fun w (s : Fin r) => w (idx ⟨s.val, by omega⟩)
  have hpref : ∀ (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ k),
      (pref r hr).card ≤ n * t ^ (if d < r then r - 2 else r - 1) := by
    intro r h1 hr
    induction r with
    | zero => omega
    | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0
          rw [if_neg (by omega : ¬ d < 1)]
          simp only [Nat.sub_self, pow_zero, mul_one]
          calc (pref 1 hr).card ≤ (Finset.univ : Finset (Fin 1 → Fin n)).card :=
                Finset.card_le_card (Finset.subset_univ _)
            _ = n := by simp
        · have hr1 : 1 ≤ r := by omega
          have hrk : r ≤ k := by omega
          let drop : (Fin (r + 1) → Fin n) → (Fin r → Fin n) := fun p s => p s.castSucc
          have hdrop_mem : ∀ p ∈ pref (r + 1) hr, drop p ∈ pref r hrk := by
            intro p hp
            rcases Finset.mem_image.mp hp with ⟨w, hw, rfl⟩
            exact Finset.mem_image.mpr ⟨w, hw, rfl⟩
          by_cases hrd : r = d
          · have hinj : Set.InjOn drop (pref (r + 1) hr : Set (Fin (r + 1) → Fin n)) := by
              intro p1 hp1 p2 hp2 heq
              rcases Finset.mem_image.mp hp1 with ⟨w1, hw1, rfl⟩
              rcases Finset.mem_image.mp hp2 with ⟨w2, hw2, rfl⟩
              have he1 : w1 i = w1 j := (Finset.mem_filter.mp hw1).2
              have he2 : w2 i = w2 j := (Finset.mem_filter.mp hw2).2
              funext s
              by_cases hs : s.val < r
              · exact congrFun heq ⟨s.val, hs⟩
              · have hs_eq : s.val = d := by omega
                have h0 := congrFun heq ⟨0, by omega⟩
                dsimp [drop] at h0
                rw [show idx ⟨s.val, by omega⟩ = j from
                      (congrArg idx (Fin.ext hs_eq)).trans hidx_d,
                    ← he1, ← he2, ← hidx_0]
                exact h0
            have hle : (pref (r + 1) hr).card ≤ (pref r hrk).card :=
              Finset.card_le_card_of_injOn drop hdrop_mem hinj
            have hexp : (if d < r + 1 then r + 1 - 2 else r + 1 - 1) =
                (if d < r then r - 2 else r - 1) := by
              rw [if_pos (by omega), if_neg (by omega)]; omega
            rw [hexp]; exact hle.trans (ih hr1 hrk)
          · have hfib : ∀ q ∈ pref r hrk,
                ((pref (r + 1) hr).filter (fun p => drop p = q)).card ≤ t := by
              intro q _
              let last : Fin r := ⟨r - 1, by omega⟩
              let col0 : Fin m := h (idx ⟨r - 1, by omega⟩)
              have hinj_v : Set.InjOn (fun p : Fin (r + 1) → Fin n => p ⟨r, by omega⟩)
                  (((pref (r + 1) hr).filter (fun p => drop p = q)) : Set (Fin (r + 1) → Fin n)) := by
                intro p1 hp1 p2 hp2 hv
                have hd1 := (Finset.mem_filter.mp hp1).2
                have hd2 := (Finset.mem_filter.mp hp2).2
                funext s
                by_cases hs : s.val < r
                · exact congrFun (hd1.trans hd2.symm) ⟨s.val, hs⟩
                · have hsr : s = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [hsr]; exact hv
              have hmaps : ∀ p ∈ (pref (r + 1) hr).filter (fun p => drop p = q),
                  p ⟨r, by omega⟩ ∈ Finset.univ.filter (fun v : Fin n => q last ≠ v ∧ c.color (q last) v = col0) := by
                intro p hp
                have hp1 := (Finset.mem_filter.mp hp).1
                have hd1 := (Finset.mem_filter.mp hp).2
                rcases Finset.mem_image.mp hp1 with ⟨w, hw, rfl⟩
                have hwc := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
                have hst := hwc (idx ⟨r - 1, by omega⟩)
                have hn_eq : cycNext hk0 (idx ⟨r - 1, by omega⟩) = idx ⟨r, by omega⟩ :=
                  (hidx_next (r - 1) (by omega)).trans (congrArg idx (Fin.ext (by dsimp; omega)))
                rw [hn_eq] at hst
                have hq : q last = w (idx ⟨r - 1, by omega⟩) := by
                  rw [← hd1]; rfl
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hq]; exact hst⟩
              exact (Finset.card_le_card_of_injOn _ hmaps hinj_v).trans (card_color_nbrs_le c (q last) col0)
            have htot : (pref (r + 1) hr).card ≤ (pref r hrk).card * t := by
              calc (pref (r + 1) hr).card
                  = ∑ q ∈ pref r hrk, ((pref (r + 1) hr).filter (fun p => drop p = q)).card := by
                    symm; exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |> fun h => by
                      rw [h, Finset.filter_true_of_mem hdrop_mem]
                _ ≤ ∑ _q ∈ pref r hrk, t := Finset.sum_le_sum hfib
                _ = (pref r hrk).card * t := by rw [Finset.sum_const, smul_eq_mul]
            have hexp : (if d < r + 1 then r + 1 - 2 else r + 1 - 1) =
                (if d < r then r - 2 else r - 1) + 1 := by
              by_cases hlt : d < r
              · rw [if_pos (by omega), if_pos hlt]; omega
              · rw [if_neg (by omega), if_neg hlt]; omega
            rw [hexp, pow_succ, ← mul_assoc]
            exact htot.trans (Nat.mul_le_mul_right t (ih hr1 hrk))
  have hW_eq : W.card = (pref k le_rfl).card := by
    symm
    refine Finset.card_image_of_injOn fun w1 _ w2 _ heq => ?_
    funext s
    let pre : Fin k := ⟨(s.val + k - i.val) % k, Nat.mod_lt _ hk0⟩
    have hinv : idx pre = s := by
      refine Fin.ext ?_
      dsimp [idx, pre]
      rw [Nat.add_mod_mod, show i.val + (s.val + k - i.val) = s.val + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    simpa [hinv] using congrFun heq pre
  rw [hW_eq]
  have h := hpref k (by omega) le_rfl
  rwa [if_pos hd_lt] at h

lemma card_nonSimple_closedWalks_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (hk : 2 ≤ k) (h : Fin k → Fin m) :
    ((closedWalks c (by omega) h).filter (fun w => ¬ Function.Injective w)).card ≤
      k ^ 2 * n * t ^ (k - 2) := by
  let pairs := (Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1.val < p.2.val)
  have hsub : (closedWalks c (by omega) h).filter (fun w => ¬ Function.Injective w) ⊆
      pairs.biUnion fun p => (closedWalks c (by omega) h).filter (fun w => w p.1 = w p.2) := by
    intro w hw
    have hw1 := (Finset.mem_filter.mp hw).1
    have hni := (Finset.mem_filter.mp hw).2
    rw [Function.Injective] at hni; push Not at hni
    rcases hni with ⟨i, j, heq, hne⟩
    have hval_ne : i.val ≠ j.val := fun hv => hne (Fin.ext hv)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
        Finset.mem_filter.mpr ⟨hw1, heq⟩⟩
    · exact Finset.mem_biUnion.mpr ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩,
        Finset.mem_filter.mpr ⟨hw1, heq.symm⟩⟩
  calc _ ≤ (pairs.biUnion fun p =>
              (closedWalks c (by omega) h).filter (fun w => w p.1 = w p.2)).card :=
            Finset.card_le_card hsub
    _ ≤ ∑ p ∈ pairs, ((closedWalks c (by omega) h).filter (fun w => w p.1 = w p.2)).card :=
            Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pairs, n * t ^ (k - 2) :=
            Finset.sum_le_sum fun p hp =>
              card_closedWalks_pair_eq_le c hk h p.1 p.2 (Finset.mem_filter.mp hp).2
    _ = pairs.card * (n * t ^ (k - 2)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ k ^ 2 * (n * t ^ (k - 2)) := by
            apply Nat.mul_le_mul_right
            calc pairs.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card :=
                  Finset.card_le_card (Finset.subset_univ _)
              _ = k ^ 2 := by simp [sq]
    _ = k ^ 2 * n * t ^ (k - 2) := by ring

lemma S_mat_eq_sum_ordTuples {n m t k : ℕ} (c : BalancedColoring n m t) (A : Finset (Fin m)) :
    S_mat c A k = mSmul (1 / ((A.card.choose k : ℝ) * (k.factorial : ℝ)))
      (mSum (ordTuples A k) (walkProd c)) := by
  funext i j
  simp only [S_mat, E_mat, mSmul, mSum]
  rw [← Finset.mul_sum]
  have hpart : ∑ B ∈ A.powersetCard k, ∑ f ∈ ordTuples B k, walkProd c f i j =
      ∑ f ∈ ordTuples A k, walkProd c f i j := by
    have hdisj : (A.powersetCard k : Set (Finset (Fin m))).PairwiseDisjoint
        (fun B => ordTuples B k) := by
      intro B1 h1 B2 h2 hne
      change Disjoint (ordTuples B1 k) (ordTuples B2 k)
      rw [Finset.disjoint_left]
      intro f hf1 hf2
      have hi1 : Finset.univ.image f = B1 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf1).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf1).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h1).2])
      have hi2 : Finset.univ.image f = B2 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf2).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf2).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h2).2])
      exact hne (hi1.symm.trans hi2)
    have hunion : (A.powersetCard k).biUnion (fun B => ordTuples B k) = ordTuples A k := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, ordTuples,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨B, ⟨hBA, _⟩, hinj, hmem⟩; exact ⟨hinj, fun x => hBA (hmem x)⟩
      · rintro ⟨hinj, hmem⟩
        refine ⟨Finset.univ.image f, ⟨Finset.image_subset_iff.mpr fun x _ => hmem x, ?_⟩,
          hinj, fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_biUnion hdisj, hunion]
  rw [hpart]; ring

theorem card_rainbowEmbeddings_cycle_lb {n m t k1 k2 k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk1 : 4 ≤ k1) (hk2 : 3 ≤ k2) (hk : k1 + k2 = k)
    (hm : k + 3 ≤ m) (hprod : ubF2 m k1 * ubF1 m k2 < 1 / 4) (ht : 8 * k ^ 2 * m ≤ t) :
    ((1 : ℝ) / (4 * ((m : ℝ) + 1) ^ k)) * ((n : ℝ) ^ k) ≤
      ((rainbowEmbeddings c (graphCycle k)).card : ℝ) := by
  have hk_ge : 7 ≤ k := by omega
  have hk0 : 0 < k := by omega
  have ht_pos : 0 < t := by nlinarith
  have ht_r_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  rcases exists_partition_tr_gt_half c hn ht_pos hk1 hk2 (by omega) hprod with ⟨A, hA, htr⟩
  let B := Finset.univ \ A
  have hAc : A.card = k1 + 2 := (Finset.mem_powersetCard.mp hA).2
  have hBc : B.card = m - (k1 + 2) := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hAc]
  let N1 : ℕ := A.card.choose k1 * k1.factorial
  let N2 : ℕ := B.card.choose k2 * k2.factorial
  have hN1_pos : 0 < N1 := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
  have hN2_pos : 0 < N2 := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)
  have hcard1 : (ordTuples A k1).card = N1 := by
    have hdisj : (A.powersetCard k1 : Set (Finset (Fin m))).PairwiseDisjoint (fun S => ordTuples S k1) := by
      intro S1 h1 S2 h2 hne; change Disjoint (ordTuples S1 k1) (ordTuples S2 k1); rw [Finset.disjoint_left]; intro f hf1 hf2
      have hi1 : Finset.univ.image f = S1 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf1).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf1).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h1).2])
      have hi2 : Finset.univ.image f = S2 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf2).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf2).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h2).2])
      exact hne (hi1.symm.trans hi2)
    have hunion : (A.powersetCard k1).biUnion (fun S => ordTuples S k1) = ordTuples A k1 := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, ordTuples,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨hSA, _⟩, hinj, hmem⟩; exact ⟨hinj, fun x => hSA (hmem x)⟩
      · rintro ⟨hinj, hmem⟩
        refine ⟨Finset.univ.image f, ⟨Finset.image_subset_iff.mpr fun x _ => hmem x, ?_⟩,
          hinj, fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← hunion, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl fun S hS => card_ordTuples S (Finset.mem_powersetCard.mp hS).2,
        Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  have hcard2 : (ordTuples B k2).card = N2 := by
    have hdisj : (B.powersetCard k2 : Set (Finset (Fin m))).PairwiseDisjoint (fun S => ordTuples S k2) := by
      intro S1 h1 S2 h2 hne; change Disjoint (ordTuples S1 k2) (ordTuples S2 k2); rw [Finset.disjoint_left]; intro f hf1 hf2
      have hi1 : Finset.univ.image f = S1 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf1).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf1).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h1).2])
      have hi2 : Finset.univ.image f = S2 := Finset.eq_of_subset_of_card_le
        (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf2).2.2 x)
        (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf2).2.1,
              Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h2).2])
      exact hne (hi1.symm.trans hi2)
    have hunion : (B.powersetCard k2).biUnion (fun S => ordTuples S k2) = ordTuples B k2 := by
      ext f; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, ordTuples,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨S, ⟨hSB, _⟩, hinj, hmem⟩; exact ⟨hinj, fun x => hSB (hmem x)⟩
      · rintro ⟨hinj, hmem⟩
        refine ⟨Finset.univ.image f, ⟨Finset.image_subset_iff.mpr fun x _ => hmem x, ?_⟩,
          hinj, fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)⟩
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [← hunion, Finset.card_biUnion hdisj]
    rw [Finset.sum_congr rfl fun S hS => card_ordTuples S (Finset.mem_powersetCard.mp hS).2,
        Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
  let cat : (Fin k1 → Fin m) × (Fin k2 → Fin m) → (Fin k → Fin m) :=
    fun p i => if hi : i.val < k1 then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - k1, by omega⟩
  have htr_eq : mTr (mMul (S_mat c A k1) (S_mat c B k2)) =
      (1 / ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k)) *
        ∑ p ∈ ordTuples A k1 ×ˢ ordTuples B k2, ((closedWalks c hk0 (cat p)).card : ℝ) := by
    rw [S_mat_eq_sum_ordTuples c A, S_mat_eq_sum_ordTuples c B]
    simp only [mSmul_mMul, mMul_mSmul, mSum_mMul, mMul_mSum, mTr_mSmul, mTr_mSum, ← Finset.mul_sum]
    have hsw : ∑ y ∈ ordTuples B k2, ∑ x ∈ ordTuples A k1, mTr (mMul (walkProd c x) (walkProd c y)) =
        ∑ p ∈ ordTuples A k1 ×ˢ ordTuples B k2, mTr (mMul (walkProd c p.1) (walkProd c p.2)) := by
      rw [Finset.sum_comm, ← Finset.sum_product']
    rw [hsw]
    have hterm : ∀ p ∈ ordTuples A k1 ×ˢ ordTuples B k2,
        mTr (mMul (walkProd c p.1) (walkProd c p.2)) =
          (1 / (t : ℝ) ^ k) * ((closedWalks c hk0 (cat p)).card : ℝ) := fun p _ => by
      have happ := walkProd_append c p.1 p.2
      rw [← happ]
      have hcast : walkProd c (fun i : Fin (k1 + k2) =>
            if hi : i.val < k1 then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - k1, by omega⟩) =
          walkProd c (cat p) := by
        subst hk; rfl
      rw [hcast, mTr_walkProd_eq_closedWalks c ht_pos hk0 (cat p)]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    push_cast [N1, N2]; ring
  let Pset := ordTuples A k1 ×ˢ ordTuples B k2
  have hsum_walks : ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 2 <
      ∑ p ∈ Pset, ((closedWalks c hk0 (cat p)).card : ℝ) := by
    have hden_pos : (0 : ℝ) < (N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k := by positivity
    rw [htr_eq] at htr
    have hlt' : (1 / 2 : ℝ) < (∑ p ∈ Pset, ((closedWalks c hk0 (cat p)).card : ℝ)) /
        ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) := by
      have := htr; rwa [one_div_mul_eq_div] at this
    have hlt'' := (lt_div_iff₀ hden_pos).mp hlt'
    linarith
  have hns_bound : 4 * (k ^ 2 * n * t ^ (k - 2)) ≤ t ^ k := by
    have hn_le : n ≤ 2 * m * t := by nlinarith
    have h4 : 4 * k ^ 2 * n ≤ t ^ 2 := by nlinarith
    have htk : t ^ k = t ^ 2 * t ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [htk, show 4 * (k ^ 2 * n * t ^ (k - 2)) = (4 * k ^ 2 * n) * t ^ (k - 2) by ring]
    exact Nat.mul_le_mul_right _ h4
  have hsimple_sum : ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 4 ≤
      ∑ p ∈ Pset, (((closedWalks c hk0 (cat p)).filter Function.Injective).card : ℝ) := by
    have hpt : ∀ p ∈ Pset,
        ((closedWalks c hk0 (cat p)).card : ℝ) - ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ) ≤
          (((closedWalks c hk0 (cat p)).filter Function.Injective).card : ℝ) := fun p _ => by
      have hsp := Finset.card_filter_add_card_filter_not (s := closedWalks c hk0 (cat p))
        (p := Function.Injective)
      have hns := card_nonSimple_closedWalks_le c (by omega : 2 ≤ k) (cat p)
      have hnat : (closedWalks c hk0 (cat p)).card ≤
          ((closedWalks c hk0 (cat p)).filter Function.Injective).card +
            k ^ 2 * n * t ^ (k - 2) := by omega
      have hr : ((closedWalks c hk0 (cat p)).card : ℝ) ≤
          (((closedWalks c hk0 (cat p)).filter Function.Injective).card : ℝ) +
            ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hns_r : ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ) ≤ (t : ℝ) ^ k / 4 := by
      have hr : 4 * ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ) ≤ (t : ℝ) ^ k := by
        exact_mod_cast hns_bound
      linarith
    calc ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 4
        = ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 2 -
            (Pset.card : ℝ) * ((t : ℝ) ^ k / 4) := by
            rw [Finset.card_product, hcard1, hcard2]; push_cast; ring
      _ ≤ (∑ p ∈ Pset, ((closedWalks c hk0 (cat p)).card : ℝ)) -
            ∑ _p ∈ Pset, ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ) := by
            refine sub_le_sub hsum_walks.le ?_
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_left hns_r (Nat.cast_nonneg _)
      _ = ∑ p ∈ Pset, (((closedWalks c hk0 (cat p)).card : ℝ) -
            ((k ^ 2 * n * t ^ (k - 2) : ℕ) : ℝ)) := (Finset.sum_sub_distrib _ _).symm
      _ ≤ _ := Finset.sum_le_sum hpt
  have hdisj_walks : (Pset : Set ((Fin k1 → Fin m) × (Fin k2 → Fin m))).PairwiseDisjoint
      (fun p => (closedWalks c hk0 (cat p)).filter Function.Injective) := by
    intro p1 hp1 p2 hp2 hne
    change Disjoint ((closedWalks c hk0 (cat p1)).filter Function.Injective)
      ((closedWalks c hk0 (cat p2)).filter Function.Injective)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hc1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw1).1).2
    have hc2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hw2).1).2
    have hcat_eq : cat p1 = cat p2 := funext fun i => (hc1 i).2.symm.trans (hc2 i).2
    have hp1_eq : p1.1 = p2.1 := funext fun i => by
      have := congrFun hcat_eq ⟨i.val, by omega⟩
      simpa [cat, i.isLt] using this
    have hp2_eq : p1.2 = p2.2 := funext fun i => by
      have := congrFun hcat_eq ⟨k1 + i.val, by omega⟩
      simpa [cat, show ¬ k1 + i.val < k1 by omega, show k1 + i.val - k1 = i.val by omega] using this
    exact hne (Prod.ext hp1_eq hp2_eq)
  have hsub_rain : Pset.biUnion (fun p => (closedWalks c hk0 (cat p)).filter Function.Injective) ⊆
      rainbowEmbeddings c (graphCycle k) := by
    intro w hw
    rcases Finset.mem_biUnion.mp hw with ⟨p, hp, hwp⟩
    have hwc := (Finset.mem_filter.mp (Finset.mem_filter.mp hwp).1).2
    have hwinj := (Finset.mem_filter.mp hwp).2
    have hp1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
    have hp2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).2).2
    have hcat_inj : Function.Injective (cat p) := by
      intro i j hij
      by_cases hi : i.val < k1 <;> by_cases hj : j.val < k1
      · simp only [cat, dif_pos hi, dif_pos hj] at hij
        exact Fin.ext (by simpa using congrArg Fin.val (hp1.1 hij))
      · simp only [cat, dif_pos hi, dif_neg hj] at hij
        exact absurd (hij ▸ hp1.2 ⟨i.val, hi⟩) (Finset.mem_sdiff.mp (hp2.2 ⟨j.val - k1, by omega⟩)).2
      · simp only [cat, dif_neg hi, dif_pos hj] at hij
        exact absurd (hij.symm ▸ hp1.2 ⟨j.val, hj⟩) (Finset.mem_sdiff.mp (hp2.2 ⟨i.val - k1, by omega⟩)).2
      · simp only [cat, dif_neg hi, dif_neg hj] at hij
        have hv := congrArg Fin.val (hp2.1 hij); dsimp at hv; exact Fin.ext (by omega)
    have hcol_edge : ∀ u v : Fin k, (graphCycle k).Adj u v →
        ∃ i : Fin k, s(u, v) = s(i, cycNext hk0 i) ∧ c.color (w u) (w v) = cat p i := by
      rintro u v ⟨_, h | h⟩
      · refine ⟨u, by rw [show v = cycNext hk0 u from Fin.ext h.symm], ?_⟩
        rw [show v = cycNext hk0 u from Fin.ext h.symm]; exact (hwc u).2
      · refine ⟨v, by rw [show u = cycNext hk0 v from Fin.ext h.symm, Sym2.eq_swap], ?_⟩
        rw [show u = cycNext hk0 v from Fin.ext h.symm, c.symm]; exact (hwc v).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwinj, fun u1 v1 u2 v2 ha1 ha2 hc => ?_⟩
    rcases hcol_edge u1 v1 ha1 with ⟨i1, hs1, hce1⟩
    rcases hcol_edge u2 v2 ha2 with ⟨i2, hs2, hce2⟩
    have hi : i1 = i2 := hcat_inj (hce1.symm.trans (hc.trans hce2))
    rw [hs1, hs2, hi]
  have hcard_ge : ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 4 ≤
      ((rainbowEmbeddings c (graphCycle k)).card : ℝ) := by
    calc _ ≤ ∑ p ∈ Pset, (((closedWalks c hk0 (cat p)).filter Function.Injective).card : ℝ) :=
            hsimple_sum
      _ = ((Pset.biUnion fun p => (closedWalks c hk0 (cat p)).filter Function.Injective).card : ℝ) := by
            rw [Finset.card_biUnion hdisj_walks, Nat.cast_sum]
      _ ≤ ((rainbowEmbeddings c (graphCycle k)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_rain
  have hN12_ge1 : (1 : ℝ) ≤ (N1 : ℝ) * (N2 : ℝ) := by
    exact_mod_cast Nat.mul_pos hN1_pos hN2_pos
  have hn_le : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
    have : n ≤ (m + 1) * t := by nlinarith
    exact_mod_cast this
  have htk_ge : (n : ℝ) ^ k / ((m : ℝ) + 1) ^ k ≤ (t : ℝ) ^ k := by
    rw [← div_pow]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (by linarith)) k
  calc ((1 : ℝ) / (4 * ((m : ℝ) + 1) ^ k)) * ((n : ℝ) ^ k)
      = ((n : ℝ) ^ k / ((m : ℝ) + 1) ^ k) / 4 := by ring
    _ ≤ (t : ℝ) ^ k / 4 := div_le_div_of_nonneg_right htk_ge (by norm_num)
    _ ≤ ((N1 : ℝ) * (N2 : ℝ) * (t : ℝ) ^ k) / 4 := by nlinarith [pow_nonneg ht_r_pos.le k]
    _ ≤ _ := hcard_ge

/-! ### Section 6: 8-Interval Exact Certification (`k ≥ 4094`, `m ∈ [k + 3, 3k]`) & Headline Theorems -/

private lemma ratio_div_sub_antitone {c x y : ℝ} (hc : 0 ≤ c) (hx : 0 < x) (hxy : x ≤ y) :
    y / (y + c) ≥ x / (x + c) := by
  have hy : 0 < y + c := by linarith
  have hx' : 0 < x + c := by linarith
  rw [ge_iff_le, div_le_div_iff₀ hx' hy]; nlinarith

private lemma div_sub_antitone {c x y : ℝ} (hc : 0 ≤ c) (hx : c < x) (hxy : x ≤ y) :
    y / (y - c) ≤ x / (x - c) := by
  have hx' : 0 < x - c := by linarith
  have hy' : 0 < y - c := by linarith
  rw [div_le_div_iff₀ hy' hx']; nlinarith

private lemma ez_bd_on_interval {k m : ℕ} {a m_min u : ℝ}
    (ha : 1 ≤ a) (hm_min_ge : 4097 ≤ m_min) (hmm : m_min ≤ (m : ℝ))
    (hu : (a - 1 / 2) * (k : ℝ) ≤ u) (hmu : (m : ℝ) - u ≤ (k : ℝ) / 2)
    (hk_pos : (0 : ℝ) < (k : ℝ)) :
    ((m : ℝ) - u) * (m : ℝ) / (u * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤
      (1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min := by
  have h2a_pos : (0 : ℝ) < 2 * a - 1 := by linarith
  have hu_p : 0 < u := lt_of_lt_of_le (mul_pos (by linarith) hk_pos) hu
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_rat : (m : ℝ) / ((m : ℝ) - 1) ≤ m_min / (m_min - 1) :=
    div_sub_antitone (by norm_num) (by linarith) hmm
  have hinv_m : 1 / (m : ℝ) ≤ 1 / m_min :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith) hmm
  have hq : ((m : ℝ) - u) / u ≤ 1 / (2 * a - 1) := by
    rw [div_le_div_iff₀ hu_p h2a_pos, one_mul]
    calc ((m : ℝ) - u) * (2 * a - 1)
        ≤ ((k : ℝ) / 2) * (2 * a - 1) := mul_le_mul_of_nonneg_right hmu h2a_pos.le
      _ = (a - 1 / 2) * (k : ℝ) := by ring
      _ ≤ u := hu
  rw [show ((m : ℝ) - u) * (m : ℝ) / (u * ((m : ℝ) - 1)) =
      (((m : ℝ) - u) / u) * ((m : ℝ) / ((m : ℝ) - 1)) by rw [div_mul_div_comm]]
  exact add_le_add
    (mul_le_mul hq hm_rat (div_nonneg hm_r.le (by linarith)) (div_nonneg (by norm_num) h2a_pos.le))
    hinv_m

private lemma ubF1_le_on_interval {k m : ℕ} (hk : 4094 ≤ k) (hm_lo : k + 3 ≤ m)
    (a b m_min u1_min : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hm_min_ge : 4097 ≤ m_min) (hu1_min_ge : 2051 ≤ u1_min)
    (ham : a * (k : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b * (k : ℝ)) (hmm : m_min ≤ (m : ℝ))
    (hu1m : u1_min ≤ ((m - (k - k / 2) + 1 : ℕ) : ℝ)) :
    0 ≤ ubF1 m (k - k / 2) ∧
    ubF1 m (k - k / 2) ≤ (2 * b + 1 / 2047) +
      (u1_min / (u1_min - 1)) * ((1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min) := by
  set k1 : ℕ := k / 2
  set k2 : ℕ := k - k1
  set u1 : ℕ := m - k2 + 1
  have hk_r : (4094 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hk2_hi : 2 * k2 ≤ k + 1 := by omega
  have hk2_lo : k ≤ 2 * k2 := by omega
  have hk2_2_r : 2 * (k2 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk2_hi
  have hk2_ge_r : (k : ℝ) ≤ 2 * (k2 : ℝ) := by exact_mod_cast hk2_lo
  have hu1_cast : (u1 : ℝ) = (m : ℝ) - (k2 : ℝ) + 1 := by
    change ((m - k2 + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
  have hm_u1_nn : 0 ≤ (m : ℝ) - (u1 : ℝ) := by
    have : (1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ k2)
    linarith
  have hm_u1_le : (m : ℝ) - (u1 : ℝ) ≤ (k : ℝ) / 2 := by linarith
  have hu1_ge_ak : (a - 1 / 2) * (k : ℝ) ≤ (u1 : ℝ) := by linarith
  have hF1_nn : 0 ≤ ubF1 m k2 := by
    change 0 ≤ ((m : ℝ) + 1) / ((k2 : ℝ) + 1) +
        ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
          (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))
    exact add_nonneg (div_nonneg (by linarith) (by linarith))
      (mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith))
        (div_nonneg hu1_pos.le (by linarith)))
        (add_nonneg (div_nonneg (mul_nonneg hm_u1_nn hm_r.le) (mul_nonneg hu1_pos.le (by linarith)))
          (div_nonneg (by norm_num) hm_r.le)))
  refine ⟨hF1_nn, ?_⟩
  change ((m : ℝ) + 1) / ((k2 : ℝ) + 1) +
      ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) ≤ _
  have ht0 : ((m : ℝ) + 1) / ((k2 : ℝ) + 1) ≤ 2 * b + 1 / 2047 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < (k2 : ℝ) + 1)]
    calc (m : ℝ) + 1 ≤ b * (k : ℝ) + (k : ℝ) / 4094 := by linarith
      _ = (2 * b + 1 / 2047) * ((k : ℝ) / 2) := by ring
      _ ≤ (2 * b + 1 / 2047) * ((k2 : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hkr : (k2 : ℝ) / ((k2 : ℝ) + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hur : (u1 : ℝ) / ((u1 : ℝ) - 1) ≤ u1_min / (u1_min - 1) :=
    div_sub_antitone (by norm_num) (by linarith) hu1m
  have hez := ez_bd_on_interval ha hm_min_ge hmm hu1_ge_ak hm_u1_le (by linarith)
  have h1 : ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) ≤ u1_min / (u1_min - 1) :=
    (mul_le_mul hkr hur (div_nonneg hu1_pos.le (by linarith)) (by norm_num)).trans_eq (one_mul _)
  exact add_le_add ht0 (mul_le_mul h1 hez
    (add_nonneg (div_nonneg (mul_nonneg hm_u1_nn hm_r.le) (mul_nonneg hu1_pos.le (by linarith)))
      (div_nonneg (by norm_num) hm_r.le))
    (div_nonneg (by linarith) (by linarith)))

private lemma ubF2_Q_le_on_interval {m u2 : ℕ} {a b s_m s_b m_min : ℝ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hsm_pos : 0 < s_m) (hsb_pos : 0 < s_b)
    (hm_min_ge : 4097 ≤ m_min) (hmm : m_min ≤ (m : ℝ))
    (hu2_ge : (2052 : ℝ) ≤ (u2 : ℝ)) (hu2_lt : (u2 : ℝ) + 2 ≤ (m : ℝ))
    (hmu_le : (m : ℝ) / (u2 : ℝ) ≤ b / (a - 1 / 2))
    (hmu_m_le : ((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ) ≤ 1 / (2 * a - 1))
    (hsm : 1 / m_min ≤ s_m ^ 2)
    (hsb : (((b / (a - 1 / 2)) ^ 3 / m_min +
        3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))) / m_min) ≤ s_b ^ 2) :
    let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
    let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
    let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
    let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
    let op1 : ℝ := (m_min + 1) / m_min
    let B_c : ℝ := (b / (a - 1 / 2)) ^ 3 / m_min +
      3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))
    Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 ≤ op1 * B_c * s_m ∧
    Real.sqrt et4 / (u2 : ℝ) ^ 2 ≤ op1 * s_b := by
  intro p1 p2 op2 et4 ef4 op1 B_c
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have h2a_pos : (0 : ℝ) < 2 * a - 1 := by linarith
  have hmu_ub_nn : 0 ≤ b / (a - 1 / 2) := div_nonneg (by linarith) (by linarith)
  have hop1_nn : 0 ≤ op1 := div_nonneg (by linarith) (by linarith)
  let Q : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) / (u2 : ℝ) ^ 4
  have hp1_nn : 0 ≤ p1 := div_nonneg hu2_pos.le hm_r.le
  have hp2_nn : 0 ≤ p2 := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hu2_pos.le (by linarith)) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (mul_nonneg hm_r.le (by linarith)) (by linarith)) (by linarith))
  have hQ_nn : 0 ≤ Q := div_nonneg
    (add_nonneg (mul_nonneg hp1_nn (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (sq_nonneg _)) (by linarith)))
    (pow_nonneg hu2_pos.le 4)
  have hQ_le : Q ≤ B_c / (m : ℝ) := by
    have hta : p1 * (m : ℝ) ^ 2 / (u2 : ℝ) ^ 4 ≤ (b / (a - 1 / 2)) ^ 3 / m_min / (m : ℝ) := by
      have heq : p1 * (m : ℝ) ^ 2 / (u2 : ℝ) ^ 4 = ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) / (m : ℝ) := by
        dsimp only [p1]; field_simp [hm_r.ne', hu2_pos.ne']
      rw [heq]
      exact div_le_div_of_nonneg_right
        ((div_le_div_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hm_r.le hu2_pos.le) hmu_le 3) (by linarith)).trans
          (div_le_div_of_nonneg_left (pow_nonneg hmu_ub_nn 3) (by linarith) hmm)) hm_r.le
    have htb : p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 ≤
        (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3))) / (m : ℝ) := by
      have hm2_r : (m : ℝ) / ((m : ℝ) - 2) ≤ m_min / (m_min - 2) :=
        div_sub_antitone (by norm_num) (by linarith) hmm
      have hm3_r : (m : ℝ) / ((m : ℝ) - 3) ≤ m_min / (m_min - 3) :=
        div_sub_antitone (by norm_num) (by linarith) hmm
      have hmu_ne : (m : ℝ) - (u2 : ℝ) ≠ 0 := by linarith
      have heq2 : p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 =
          (((u2 : ℝ) - 1) / (u2 : ℝ)) * (((m : ℝ) - (u2 : ℝ) - 1) / ((m : ℝ) - (u2 : ℝ))) *
          ((((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) - 2)) *
          ((m : ℝ) / ((m : ℝ) - 3)) / (m : ℝ)) := by
        dsimp only [p2]; field_simp [hm_r.ne', hu2_pos.ne', hmu_ne,
          (show (m : ℝ) - 1 ≠ 0 by linarith), (show (m : ℝ) - 2 ≠ 0 by linarith),
          (show (m : ℝ) - 3 ≠ 0 by linarith)]
      have hf12 : (((u2 : ℝ) - 1) / (u2 : ℝ)) *
          (((m : ℝ) - (u2 : ℝ) - 1) / ((m : ℝ) - (u2 : ℝ))) ≤ 1 :=
        (mul_le_mul ((div_le_one hu2_pos).mpr (by linarith))
          ((div_le_one (by linarith)).mpr (by linarith))
          (div_nonneg (by linarith) (by linarith)) (by norm_num)).trans_eq (one_mul 1)
      have htail_nn : 0 ≤ (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) - 2)) *
          ((m : ℝ) / ((m : ℝ) - 3)) / (m : ℝ) :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (div_nonneg hm_r.le (by linarith)))
          (div_nonneg hm_r.le (by linarith))) hm_r.le
      have hst1 : p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 ≤
          (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) - 2)) *
          ((m : ℝ) / ((m : ℝ) - 3)) / (m : ℝ) := by
        rw [heq2]; exact (mul_le_mul_of_nonneg_right hf12 htail_nn).trans_eq (one_mul _)
      refine hst1.trans (div_le_div_of_nonneg_right ?_ hm_r.le)
      have hsq : (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 ≤ 1 / (2 * a - 1) ^ 2 := by
        calc (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2
            ≤ (1 / (2 * a - 1)) ^ 2 := pow_le_pow_left₀ (div_nonneg (by linarith) hu2_pos.le) hmu_m_le 2
          _ = 1 / (2 * a - 1) ^ 2 := by rw [one_div_pow]
      calc (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 * ((m : ℝ) / ((m : ℝ) - 2)) * ((m : ℝ) / ((m : ℝ) - 3))
          ≤ (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2)) * (m_min / (m_min - 3)) :=
            mul_le_mul (mul_le_mul hsq hm2_r (div_nonneg hm_r.le (by linarith))
              (div_nonneg (by norm_num) (sq_nonneg _))) hm3_r
              (div_nonneg hm_r.le (by linarith))
              (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (by linarith) (by linarith)))
        _ = (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3))) := by ring
    dsimp only [Q, B_c]; rw [add_div, add_div]
    refine add_le_add hta ?_
    rw [show 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 =
          3 * (p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4) by ring,
        show 3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3))) / (m : ℝ) =
          3 * ((1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3))) / (m : ℝ)) by ring]
    exact mul_le_mul_of_nonneg_left htb (by norm_num)
  have hop1_le : 1 + 1 / (m : ℝ) ≤ op1 := by
    have : 1 / (m : ℝ) ≤ 1 / m_min := div_le_div_of_nonneg_left (by norm_num) (by linarith) hmm
    dsimp only [op1]
    rw [show (m_min + 1) / m_min = 1 + 1 / m_min by field_simp [(show m_min ≠ 0 by linarith)]]
    linarith
  have hs_et4 : Real.sqrt et4 / (u2 : ℝ) ^ 2 = (1 + 1 / (m : ℝ)) * Real.sqrt Q := by
    have h1p : 0 ≤ (1 + 1 / (m : ℝ)) * (u2 : ℝ) ^ 2 :=
      mul_nonneg (add_nonneg (by norm_num) (div_nonneg (by norm_num) hm_r.le)) (sq_nonneg _)
    have heq : et4 = ((1 + 1 / (m : ℝ)) * (u2 : ℝ) ^ 2) ^ 2 * Q := by
      dsimp only [et4, op2, Q]; field_simp [hu2_pos.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1p]
    field_simp [hu2_pos.ne']
  have hs_ef4 : Real.sqrt ef4 / (u2 : ℝ) ^ 2 = Real.sqrt (m : ℝ) * Real.sqrt Q := by
    have heq : ef4 = (m : ℝ) * ((u2 : ℝ) ^ 2) ^ 2 * Q := by
      dsimp only [ef4, Q]; field_simp [hu2_pos.ne']
    rw [heq, Real.sqrt_mul (mul_nonneg hm_r.le (sq_nonneg _)), Real.sqrt_mul hm_r.le,
        Real.sqrt_sq (sq_nonneg _)]
    field_simp [hu2_pos.ne']
  have hmQ_le : (m : ℝ) * Q ≤ B_c := by
    have := (le_div_iff₀ hm_r).mp hQ_le; linarith
  constructor
  · have hsm_le : 1 / Real.sqrt (m : ℝ) ≤ s_m := by
      have hs1 : 1 / Real.sqrt (m : ℝ) ≤ 1 / Real.sqrt m_min :=
        div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (by linarith)) (Real.sqrt_le_sqrt hmm)
      have hs2 : 1 / Real.sqrt m_min ≤ s_m := by
        have h := Real.sqrt_le_sqrt hsm
        rwa [Real.sqrt_sq hsm_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
      exact hs1.trans hs2
    have h1' : Real.sqrt (m : ℝ) * Q ≤ B_c * s_m := by
      calc Real.sqrt (m : ℝ) * Q = ((m : ℝ) * Q) * (1 / Real.sqrt (m : ℝ)) := by
            have hsr : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_r).ne'
            have hsqm : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_r.le
            field_simp [hsr]; rw [Real.sq_sqrt hm_r.le]; ring
        _ ≤ B_c * s_m := mul_le_mul hmQ_le hsm_le (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
            (le_trans (mul_nonneg hm_r.le hQ_nn) hmQ_le)
    rw [show Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 =
        (Real.sqrt et4 / (u2 : ℝ) ^ 2) * (Real.sqrt ef4 / (u2 : ℝ) ^ 2) by ring, hs_et4, hs_ef4]
    calc (1 + 1 / (m : ℝ)) * Real.sqrt Q * (Real.sqrt (m : ℝ) * Real.sqrt Q)
        = (1 + 1 / (m : ℝ)) * (Real.sqrt (m : ℝ) * (Real.sqrt Q * Real.sqrt Q)) := by ring
      _ = (1 + 1 / (m : ℝ)) * (Real.sqrt (m : ℝ) * Q) := by rw [Real.mul_self_sqrt hQ_nn]
      _ ≤ op1 * (B_c * s_m) := mul_le_mul hop1_le h1'
          (mul_nonneg (Real.sqrt_nonneg _) hQ_nn) hop1_nn
      _ = op1 * B_c * s_m := by ring
  · rw [hs_et4]
    have hsqQ : Real.sqrt Q ≤ s_b := by
      have hle1 : Q ≤ B_c / m_min :=
        hQ_le.trans (div_le_div_of_nonneg_left (le_trans (mul_nonneg hm_r.le hQ_nn) hmQ_le)
          (by linarith) hmm)
      have hle2 := Real.sqrt_le_sqrt (hle1.trans hsb)
      rwa [Real.sqrt_sq hsb_pos.le] at hle2
    exact mul_le_mul hop1_le hsqQ (Real.sqrt_nonneg _) hop1_nn

private lemma ht2_0_bound {k m u2 : ℕ} {a b : ℝ} (hk : 4094 ≤ k)
    (ha : 1 ≤ a) (hab : a ≤ b) (hmb : (m : ℝ) ≤ b * (k : ℝ))
    (hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2)
    (hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ))
    (hu2_ge_ak : (a - 1 / 2) * (k : ℝ) + 2 ≤ (u2 : ℝ)) :
    ((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) ≤
      2 * (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094) := by
  have hk_r : (4094 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ha1 : (0 : ℝ) < a - 1 / 2 := by linarith
  have ha2 : (0 : ℝ) < a - 1 / 2 - 1 / 4094 := by linarith
  have hden_pos : 0 < (a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094 :=
    mul_pos (mul_pos ha1 ha2) (by norm_num)
  have hd1 : (a - 1 / 2) * (k : ℝ) ≤ (u2 : ℝ) - 2 := by linarith
  have hd2 : (a - 1 / 2 - 1 / 4094) * (k : ℝ) ≤ (u2 : ℝ) - 3 := by
    have : (1 : ℝ) ≤ (k : ℝ) / 4094 := by linarith
    linarith
  have hp : (a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * (k : ℝ) ^ 2 ≤ ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) := by
    calc _ = ((a - 1 / 2) * (k : ℝ)) * ((a - 1 / 2 - 1 / 4094) * (k : ℝ)) := by ring
      _ ≤ ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) :=
          mul_le_mul hd1 hd2 (mul_nonneg ha2.le (by linarith))
            (le_trans (mul_nonneg ha1.le (by linarith)) hd1)
  have hprod_d : (a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094 * (k : ℝ) ≤
      ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) := by
    calc _ ≤ (a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * (k : ℝ) * (k : ℝ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk_r (mul_nonneg ha1.le ha2.le)) (by linarith)
      _ = (a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * (k : ℝ) ^ 2 := by ring
      _ ≤ _ := hp
  have hmul_k := mul_le_mul_of_nonneg_left hprod_d
    (div_nonneg (by linarith : 0 ≤ b + 1 / 4094) hden_pos.le)
  have hlhs : (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094) *
        ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094 * (k : ℝ)) = (b + 1 / 4094) * (k : ℝ) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hden_pos.ne']
  rw [hlhs] at hmul_k
  rw [div_le_iff₀ hcu2m2_pos, hcu2m2_eq]
  have hnum : (m : ℝ) + 1 ≤ (b + 1 / 4094) * (k : ℝ) := by linarith
  calc (m : ℝ) + 1 ≤ (b + 1 / 4094) * (k : ℝ) := hnum
    _ ≤ (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094) *
          (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3)) := hmul_k
    _ = 2 * (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094) *
          (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2) := by ring

private lemma hcu_rat_bound {u2 : ℕ} {u2_min : ℝ} (hu2_min_ge : 2052 ≤ u2_min)
    (hu2m : u2_min ≤ (u2 : ℝ))
    (hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2)
    (hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2) :
    (u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ) ≤
      u2_min * (u2_min - 1) / ((u2_min - 2) * (u2_min - 3)) := by
  rw [hcu2_eq, hcu2m2_eq,
      show (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 / (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2) =
        (u2 : ℝ) * ((u2 : ℝ) - 1) / (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3)) by field_simp,
      div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))]
  have hf1 : (u2 : ℝ) * ((u2 : ℝ) - 1) * ((u2_min - 2) * (u2_min - 3)) =
      u2_min * (u2_min - 1) * (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3)) -
      ((u2 : ℝ) - u2_min) * (4 * (u2 : ℝ) * u2_min - 6 * ((u2 : ℝ) + u2_min) + 6) := by ring
  have hge9 : (9 : ℝ) ≤ (2 * (u2 : ℝ) - 3) * (2 * u2_min - 3) :=
    calc (9 : ℝ) = 3 * 3 := by norm_num
      _ ≤ (2 * (u2 : ℝ) - 3) * (2 * u2_min - 3) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
  have hnn : 0 ≤ 4 * (u2 : ℝ) * u2_min - 6 * ((u2 : ℝ) + u2_min) + 6 := by
    have : (2 * (u2 : ℝ) - 3) * (2 * u2_min - 3) =
        4 * (u2 : ℝ) * u2_min - 6 * ((u2 : ℝ) + u2_min) + 9 := by ring
    linarith
  linarith [mul_nonneg (show 0 ≤ (u2 : ℝ) - u2_min by linarith) hnn]

private lemma choose2_cast_eq {x : ℕ} (hx : 2 ≤ x) :
    (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  have h : 2 * x.choose 2 = x * (x - 1) := by
    rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
  have hr : 2 * (x.choose 2 : ℝ) = (x : ℝ) * ((x - 1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1 ≤ x), Nat.cast_one] at hr; linarith

private lemma ubF2_t0t1_bound {k m : ℕ} (hk : 4094 ≤ k) (hm_lo : k + 3 ≤ m)
    {a b m_min u1_min : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hm_min_ge : 4097 ≤ m_min) (hu1_min_ge : 2051 ≤ u1_min)
    (ham : a * (k : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b * (k : ℝ)) (hmm : m_min ≤ (m : ℝ))
    (hu1m : u1_min ≤ ((m - (k - k / 2) + 1 : ℕ) : ℝ)) :
    let k1 : ℕ := k / 2
    let r1 : ℕ := k1 + 2
    let u1 : ℕ := m - k1 + 1
    let ez2_ub := (1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min
    ((m : ℝ) + 1) / (r1.choose 2 : ℝ) +
      (2 * (k1 : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) ≤
      (4 * b + 2 / 2047) / 2049 + (4 / 2049) * (u1_min / (u1_min - 1)) * ez2_ub := by
  intro k1 r1 u1 ez2_ub
  have hk_r : (4094 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hk1_r : (2047 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast (by omega : 2047 ≤ k1)
  have hk1_2_r : 2 * (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * k1 ≤ k)
  have hk1_ge_r : (k : ℝ) ≤ 2 * (k1 : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ 2 * k1 + 1)
  have hu1_cast : (u1 : ℝ) = (m : ℝ) - (k1 : ℝ) + 1 := by
    change ((m - k1 + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hu1_ge_u1m : u1_min ≤ (u1 : ℝ) :=
    hu1m.trans (by exact_mod_cast (by omega : m - (k - k1) + 1 ≤ u1))
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
  have hu1_rat_nn : 0 ≤ u1_min / (u1_min - 1) := div_nonneg (by linarith) (by linarith)
  have hcr1_eq : (r1.choose 2 : ℝ) = ((k1 : ℝ) + 2) * ((k1 : ℝ) + 1) / 2 := by
    have h := choose2_cast_eq (x := r1) (by omega)
    rw [show (r1 : ℝ) = (k1 : ℝ) + 2 by exact_mod_cast (rfl : r1 = k1 + 2)] at h
    linarith
  have hden_pos : (0 : ℝ) < ((k1 : ℝ) + 2) * ((k1 : ℝ) + 1) / 2 :=
    div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have ht0 : ((m : ℝ) + 1) / (r1.choose 2 : ℝ) ≤ (4 * b + 2 / 2047) / 2049 := by
    rw [hcr1_eq, div_le_iff₀ hden_pos]
    have h1 : (2049 : ℝ) * ((k : ℝ) / 2) ≤ ((k1 : ℝ) + 2) * ((k1 : ℝ) + 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc (m : ℝ) + 1 ≤ b * (k : ℝ) + (k : ℝ) / 4094 := by linarith
      _ = (4 * b + 2 / 2047) / 2049 * ((2049 : ℝ) * ((k : ℝ) / 2) / 2) := by ring
      _ ≤ (4 * b + 2 / 2047) / 2049 * (((k1 : ℝ) + 2) * ((k1 : ℝ) + 1) / 2) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (by linarith) (by norm_num))
  have ht1 : (2 * (k1 : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
      (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) ≤
      (4 / 2049) * (u1_min / (u1_min - 1)) * ez2_ub := by
    have hcf : 2 * (k1 : ℝ) / (r1.choose 2 : ℝ) ≤ 4 / 2049 := by
      rw [hcr1_eq, div_le_iff₀ hden_pos]
      have h1 : (k1 : ℝ) * 2049 ≤ ((k1 : ℝ) + 1) * ((k1 : ℝ) + 2) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
      linarith
    have hur : (u1 : ℝ) / ((u1 : ℝ) - 1) ≤ u1_min / (u1_min - 1) :=
      div_sub_antitone (by norm_num) (by linarith) hu1_ge_u1m
    have hez := ez_bd_on_interval (k := k) (u := (u1 : ℝ)) ha hm_min_ge hmm (by linarith) (by linarith) (by linarith)
    exact mul_le_mul (mul_le_mul hcf hur (div_nonneg hu1_pos.le (by linarith)) (by norm_num)) hez
      (add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_r.le) (mul_nonneg hu1_pos.le (by linarith)))
        (div_nonneg (by norm_num) hm_r.le))
      (mul_nonneg (by norm_num) hu1_rat_nn)
  exact add_le_add ht0 ht1

private lemma ubF2_pv_bound {k m : ℕ} (hk : 4094 ≤ k) (hm_lo : k + 3 ≤ m)
    {a b s_m s_b m_min : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hsm_pos : 0 < s_m) (hsb_pos : 0 < s_b)
    (hm_min_ge : 4097 ≤ m_min) (ham : a * (k : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b * (k : ℝ))
    (hmm : m_min ≤ (m : ℝ))
    (hu2_ge : (2052 : ℝ) ≤ ((m - k / 2 + 2 : ℕ) : ℝ))
    (hsm : 1 / m_min ≤ s_m ^ 2)
    (hsb : (((b / (a - 1 / 2)) ^ 3 / m_min +
        3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))) / m_min) ≤ s_b ^ 2) :
    let u2 : ℕ := m - k / 2 + 2
    let op1 := (m_min + 1) / m_min
    let B_c := (b / (a - 1 / 2)) ^ 3 / m_min +
      3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))
    let ez2_ub := (1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min
    let p1v : ℝ := (u2 : ℝ) / (m : ℝ)
    let p2v : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let et4v : ℝ := (p1v * (m : ℝ) ^ 2 + 3 * p2v * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * (1 + 1 / (m : ℝ)) ^ 2
    let ef4v : ℝ := p1v * (m : ℝ) ^ 3 + 3 * p2v * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
    let ez2v : ℝ := ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)
    let pv : ℝ := (17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4v * Real.sqrt ef4v / (u2 : ℝ) ^ 4 +
      (17 / 16) * (17 / (m : ℝ)) * Real.sqrt et4v / (u2 : ℝ) ^ 2 +
      (17 / 16) * (17 / (m : ℝ) ^ 2) * ez2v +
      (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))
    0 ≤ pv ∧ pv ≤ (17 / 16) ^ 2 * op1 * B_c * s_m +
      (17 / 16) * (17 / m_min) * op1 * s_b +
      (17 / 16) * (17 / m_min ^ 2) * ez2_ub +
      289 / m_min ^ 3 := by
  intro u2 op1 B_c ez2_ub p1v p2v et4v ef4v ez2v pv
  set k1 : ℕ := k / 2
  have hk_r : (4094 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hk1_r : (2047 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast (by omega : 2047 ≤ k1)
  have hk1_2_r : 2 * (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * k1 ≤ k)
  have hu2_cast : (u2 : ℝ) = (m : ℝ) - (k1 : ℝ) + 2 := by
    change ((m - k1 + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have h2a_pos : (0 : ℝ) < 2 * a - 1 := by linarith
  have hmu_le : (m : ℝ) / (u2 : ℝ) ≤ b / (a - 1 / 2) := by
    rw [div_le_div_iff₀ hu2_pos (by linarith)]
    calc (m : ℝ) * (a - 1 / 2) ≤ b * (k : ℝ) * (a - 1 / 2) := mul_le_mul_of_nonneg_right hmb (by linarith)
      _ = b * ((a - 1 / 2) * (k : ℝ)) := by ring
      _ ≤ b * (u2 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hmu_m_le : ((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ) ≤ 1 / (2 * a - 1) := by
    rw [div_le_div_iff₀ hu2_pos h2a_pos, one_mul]
    calc ((m : ℝ) - (u2 : ℝ)) * (2 * a - 1) ≤ ((k : ℝ) / 2) * (2 * a - 1) :=
          mul_le_mul_of_nonneg_right (by linarith) h2a_pos.le
      _ = (a - 1 / 2) * (k : ℝ) := by ring
      _ ≤ (u2 : ℝ) := by linarith
  have hQ := ubF2_Q_le_on_interval ha hab hsm_pos hsb_pos hm_min_ge hmm hu2_ge (by linarith)
    hmu_le hmu_m_le hsm hsb
  have hez2_nn : 0 ≤ ez2v :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_r.le) (mul_nonneg hu2_pos.le (by linarith)))
      (div_nonneg (by norm_num) hm_r.le)
  have hp_nn : 0 ≤ pv :=
    add_nonneg (add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) (pow_nonneg hu2_pos.le 4))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hm_r.le)) (Real.sqrt_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _))) hez2_nn))
      (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (by norm_num) hm_r.le))
  refine ⟨hp_nn, ?_⟩
  have h1' := mul_le_mul_of_nonneg_left hQ.1 (by norm_num : (0 : ℝ) ≤ (17 / 16) ^ 2)
  have h17m : 17 / (m : ℝ) ≤ 17 / m_min := div_le_div_of_nonneg_left (by norm_num) (by linarith) hmm
  have h17m2 : 17 / (m : ℝ) ^ 2 ≤ 17 / m_min ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos (by linarith))
      (pow_le_pow_left₀ (by linarith) hmm 2)
  have h2' := mul_le_mul_of_nonneg_left
    (mul_le_mul h17m hQ.2 (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))
      (div_nonneg (by norm_num) (by linarith))) (by norm_num : (0 : ℝ) ≤ 17 / 16)
  have hez2 := ez_bd_on_interval (k := k) (u := (u2 : ℝ)) ha hm_min_ge hmm (by linarith) (by linarith) (by linarith)
  have h3' := mul_le_mul_of_nonneg_left
    (mul_le_mul h17m2 hez2 hez2_nn (div_nonneg (by norm_num) (sq_nonneg _)))
    (by norm_num : (0 : ℝ) ≤ 17 / 16)
  have h4' : (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ)) ≤ 289 / m_min ^ 3 :=
    (mul_le_mul h17m2 h17m (div_nonneg (by norm_num) hm_r.le)
      (div_nonneg (by norm_num) (sq_nonneg _))).trans_eq (by ring)
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) h4'
  · rw [show (17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4v * Real.sqrt ef4v / (u2 : ℝ) ^ 4 =
          (17 / 16) ^ 2 * (Real.sqrt et4v * Real.sqrt ef4v / (u2 : ℝ) ^ 4) by ring,
        show (17 / 16 : ℝ) ^ 2 * op1 * B_c * s_m = (17 / 16) ^ 2 * (op1 * B_c * s_m) by ring]
    exact h1'
  · rw [show (17 / 16 : ℝ) * (17 / (m : ℝ)) * Real.sqrt et4v / (u2 : ℝ) ^ 2 =
          (17 / 16) * (17 / (m : ℝ) * (Real.sqrt et4v / (u2 : ℝ) ^ 2)) by ring,
        show (17 / 16 : ℝ) * (17 / m_min) * op1 * s_b = (17 / 16) * (17 / m_min * (op1 * s_b)) by ring]
    exact h2'
  · rw [mul_assoc (17 / 16 : ℝ), mul_assoc (17 / 16 : ℝ)]; exact h3'

private lemma pb_term_bound {m u2 : ℕ} {mu_ub u2_min : ℝ}
    (hu2_min_ge : 2052 ≤ u2_min) (hu2m : u2_min ≤ (u2 : ℝ))
    (hmu_ub_nn : 0 ≤ mu_ub) (hmu_le : (m : ℝ) / (u2 : ℝ) ≤ mu_ub) :
    17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 ≤ 17 * mu_ub * (u2_min / (u2_min - 1)) ^ 2 / u2_min := by
  have hu2_min_pos : 0 < u2_min := by linarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hu2m1_ne : (u2 : ℝ) - 1 ≠ 0 := by linarith
  have hur2 : ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 ≤ (u2_min / (u2_min - 1)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hu2_pos.le (by linarith))
      (div_sub_antitone (by norm_num) (by linarith) hu2m) 2
  rw [show 17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 =
        17 * ((m : ℝ) / (u2 : ℝ)) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 / (u2 : ℝ) by
      field_simp [hu2_pos.ne', hu2m1_ne]]
  have hnum_le : 17 * ((m : ℝ) / (u2 : ℝ)) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 ≤
      17 * mu_ub * (u2_min / (u2_min - 1)) ^ 2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hmu_le (by norm_num)) hur2
      (sq_nonneg _) (mul_nonneg (by norm_num) hmu_ub_nn)
  exact (div_le_div_of_nonneg_right hnum_le hu2_pos.le).trans
    (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hmu_ub_nn) (sq_nonneg _))
      hu2_min_pos hu2m)

private lemma ubF2_le_on_interval {k m : ℕ} (hk : 4094 ≤ k)
    (hm_lo : k + 3 ≤ m)
    (a b s_m s_b m_min u1_min u2_min : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hsm_pos : 0 < s_m) (hsb_pos : 0 < s_b)
    (hm_min_ge : 4097 ≤ m_min) (hu1_min_ge : 2051 ≤ u1_min) (hu2_min_ge : 2052 ≤ u2_min)
    (ham : a * (k : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b * (k : ℝ))
    (hmm : m_min ≤ (m : ℝ))
    (hu1m : u1_min ≤ ((m - (k - k / 2) + 1 : ℕ) : ℝ))
    (hu2m : u2_min ≤ ((m - k / 2 + 2 : ℕ) : ℝ))
    (hsm : 1 / m_min ≤ s_m ^ 2)
    (hsb : (((b / (a - 1 / 2)) ^ 3 / m_min +
        3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))) / m_min) ≤ s_b ^ 2) :
    let mu_ub := b / (a - 1 / 2)
    let op1 := (m_min + 1) / m_min
    let B_c := mu_ub ^ 3 / m_min +
      3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))
    let u1_rat := u1_min / (u1_min - 1)
    let ez2_ub := (1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min
    let t0_ub := (4 * b + 2 / 2047) / 2049
    let t1_ub := (4 / 2049) * u1_rat * ez2_ub
    let t2_0 := 2 * (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094)
    let cu_rat := u2_min * (u2_min - 1) / ((u2_min - 2) * (u2_min - 3))
    let p_ub := (17 / 16) ^ 2 * op1 * B_c * s_m +
      (17 / 16) * (17 / m_min) * op1 * s_b +
      (17 / 16) * (17 / m_min ^ 2) * ez2_ub +
      289 / m_min ^ 3
    let in_sq := (17 / 16) * (u2_min / (u2_min - 1)) ^ 2 * p_ub +
      17 * mu_ub * (u2_min / (u2_min - 1)) ^ 2 / u2_min
    0 ≤ ubF2 m (k / 2) ∧ ubF2 m (k / 2) ≤ t0_ub + t1_ub + t2_0 + cu_rat * in_sq := by
  intro mu_ub op1 B_c u1_rat ez2_ub t0_ub t1_ub t2_0 cu_rat p_ub in_sq
  set k1 : ℕ := k / 2
  set r1 : ℕ := k1 + 2
  set u1 : ℕ := m - k1 + 1
  set u2 : ℕ := m - k1 + 2
  have hk_r : (4094 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_r : (0 : ℝ) < (m : ℝ) := by linarith
  have hk1_r : (2047 : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast (by omega : 2047 ≤ k1)
  have hk1_2_r : 2 * (k1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 * k1 ≤ k)
  have hu1_cast : (u1 : ℝ) = (m : ℝ) - (k1 : ℝ) + 1 := by
    change ((m - k1 + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hu2_cast : (u2 : ℝ) = (m : ℝ) - (k1 : ℝ) + 2 := by
    change ((m - k1 + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ r1)
  have hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2 := by
    have h := choose2_cast_eq (x := u2 - 2) (by omega)
    rw [Nat.cast_sub (by omega : 2 ≤ u2)] at h; push_cast at h; linarith
  have hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 :=
    choose2_cast_eq (x := u2) (by omega)
  have hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ u2 - 2)
  have hmu_le : (m : ℝ) / (u2 : ℝ) ≤ mu_ub := by
    rw [div_le_div_iff₀ hu2_pos (by linarith)]
    calc (m : ℝ) * (a - 1 / 2) ≤ b * (k : ℝ) * (a - 1 / 2) := mul_le_mul_of_nonneg_right hmb (by linarith)
      _ = b * ((a - 1 / 2) * (k : ℝ)) := by ring
      _ ≤ b * (u2 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have ht01 := ubF2_t0t1_bound hk hm_lo ha hab hm_min_ge hu1_min_ge ham hmb hmm hu1m
  have hpv := ubF2_pv_bound hk hm_lo ha hab hsm_pos hsb_pos hm_min_ge ham hmb hmm (by linarith) hsm hsb
  have hpb := pb_term_bound hu2_min_ge hu2m (div_nonneg (by linarith) (by linarith)) hmu_le
  have hur2 : ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 ≤ (u2_min / (u2_min - 1)) ^ 2 :=
    pow_le_pow_left₀ (div_nonneg hu2_pos.le (by linarith))
      (div_sub_antitone (by norm_num) (by linarith) hu2m) 2
  have ht2_0 := ht2_0_bound hk ha hab hmb hcu2m2_eq hcu2m2_pos (by linarith)
  have hcu := hcu_rat_bound hu2_min_ge hu2m hcu2_eq hcu2m2_eq
  have hin_nn : 0 ≤ (17 / 16 : ℝ) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * _ +
      17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hpv.1)
      (div_nonneg (mul_nonneg (by norm_num) hm_r.le) (sq_nonneg _))
  have hin_le := add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hur2 (by norm_num : (0 : ℝ) ≤ 17 / 16))
    hpv.2 hpv.1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 16) (sq_nonneg _))) hpb
  have hck_rat : (k1.choose 2 : ℝ) / (r1.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one hcr1_pos]; exact_mod_cast Nat.choose_le_choose 2 (by omega : k1 ≤ r1)
  have hcu_rat_nn : 0 ≤ cu_rat := div_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  have ht2 := (mul_le_mul hck_rat (add_le_add ht2_0 (mul_le_mul hcu hin_le hin_nn hcu_rat_nn))
    (add_nonneg (div_nonneg (by linarith) hcu2m2_pos.le)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcu2m2_pos.le) hin_nn)) (by norm_num)).trans_eq (one_mul _)
  have hF2_nn : 0 ≤ ubF2 m k1 :=
    add_nonneg (add_nonneg (div_nonneg (by linarith) hcr1_pos.le)
      (mul_nonneg (mul_nonneg (div_nonneg (by linarith) hcr1_pos.le)
        (div_nonneg hu1_pos.le (by linarith)))
        (add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_r.le)
          (mul_nonneg hu1_pos.le (by linarith))) (div_nonneg (by norm_num) hm_r.le))))
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcr1_pos.le)
        (add_nonneg (div_nonneg (by linarith) hcu2m2_pos.le)
          (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcu2m2_pos.le) hin_nn)))
  refine ⟨hF2_nn, ?_⟩
  rw [add_assoc (t0_ub + t1_ub)]
  exact add_le_add ht01 ht2

private lemma prod_ub_lt_quarter_on_interval {k m : ℕ} (hk : 4094 ≤ k)
    (hm_lo : k + 3 ≤ m) (_hm_hi : m ≤ 3 * k)
    (a b s_m s_b m_min u1_min u2_min : ℝ)
    (ha : 1 ≤ a) (hab : a ≤ b) (hsm_pos : 0 < s_m) (hsb_pos : 0 < s_b)
    (hm_min_ge : 4097 ≤ m_min) (hu1_min_ge : 2051 ≤ u1_min) (hu2_min_ge : 2052 ≤ u2_min)
    (ham : a * (k : ℝ) ≤ (m : ℝ)) (hmb : (m : ℝ) ≤ b * (k : ℝ))
    (hmm : m_min ≤ (m : ℝ))
    (hu1m : u1_min ≤ ((m - (k - k / 2) + 1 : ℕ) : ℝ))
    (hu2m : u2_min ≤ ((m - k / 2 + 2 : ℕ) : ℝ))
    (hsm : 1 / m_min ≤ s_m ^ 2)
    (hsb : (((b / (a - 1 / 2)) ^ 3 / m_min +
        3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))) / m_min) ≤ s_b ^ 2)
    (hfin :
      let mu_ub := b / (a - 1 / 2)
      let op1 := (m_min + 1) / m_min
      let B_c := mu_ub ^ 3 / m_min +
        3 * (1 / (2 * a - 1) ^ 2) * (m_min / (m_min - 2) * (m_min / (m_min - 3)))
      let u1_rat := u1_min / (u1_min - 1)
      let ez2_ub := (1 / (2 * a - 1)) * (m_min / (m_min - 1)) + 1 / m_min
      let f1_ub := (2 * b + 1 / 2047) + u1_rat * ez2_ub
      let t0_ub := (4 * b + 2 / 2047) / 2049
      let t1_ub := (4 / 2049) * u1_rat * ez2_ub
      let t2_0 := 2 * (b + 1 / 4094) / ((a - 1 / 2) * (a - 1 / 2 - 1 / 4094) * 4094)
      let cu_rat := u2_min * (u2_min - 1) / ((u2_min - 2) * (u2_min - 3))
      let p_ub := (17 / 16) ^ 2 * op1 * B_c * s_m +
        (17 / 16) * (17 / m_min) * op1 * s_b +
        (17 / 16) * (17 / m_min ^ 2) * ez2_ub +
        289 / m_min ^ 3
      let in_sq := (17 / 16) * (u2_min / (u2_min - 1)) ^ 2 * p_ub +
        17 * mu_ub * (u2_min / (u2_min - 1)) ^ 2 / u2_min
      f1_ub * (t0_ub + t1_ub + t2_0 + cu_rat * in_sq) < 1 / 4) :
    ubF2 m (k / 2) * ubF1 m (k - k / 2) < 1 / 4 := by
  have h1 := ubF1_le_on_interval hk hm_lo a b m_min u1_min ha hab hm_min_ge hu1_min_ge ham hmb hmm hu1m
  have h2 := ubF2_le_on_interval hk hm_lo a b s_m s_b m_min u1_min u2_min ha hab hsm_pos hsb_pos
    hm_min_ge hu1_min_ge hu2_min_ge ham hmb hmm hu1m hu2m hsm hsb
  calc ubF2 m (k / 2) * ubF1 m (k - k / 2)
      ≤ _ * _ := mul_le_mul h2.2 h1.2 h1.1 (h2.1.trans h2.2)
    _ = _ := mul_comm _ _
    _ < 1 / 4 := hfin

/-- **Full-Interval Exact Certification (`k ≥ 4094`, ALL `m ∈ [k + 3, 3k]`):**
`ubF2 m (k / 2) * ubF1 m (k - k / 2) < 1 / 4` via 8 exact rational subintervals. -/
theorem prod_ub_lt_quarter_of_ge_4094 {k m : ℕ} (hk : 4094 ≤ k)
    (hm_lo : k + 3 ≤ m) (hm_hi : m ≤ 3 * k) :
    ubF2 m (k / 2) * ubF1 m (k - k / 2) < 1 / 4 := by
  by_cases h1 : 100 * m ≤ 101 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi 1 (101 / 100) (2 / 125) (7 / 250) 4097 2051 2052
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : 1 * k ≤ m))
      (by have hh : (100 * m : ℝ) ≤ (101 * k : ℝ) := by exact_mod_cast h1
          linarith)
      (by exact_mod_cast (by omega : 4097 ≤ m))
      (by exact_mod_cast (by omega : 2051 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2052 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : 50 * m ≤ 51 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (101 / 100) (51 / 50) (2 / 125) (27 / 1000) 4135 2088 2089
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (101 * k : ℝ) ≤ (100 * m : ℝ) := by exact_mod_cast (by omega : 101 * k ≤ 100 * m)
          linarith)
      (by have hh : (50 * m : ℝ) ≤ (51 * k : ℝ) := by exact_mod_cast h2
          linarith)
      (by exact_mod_cast (by omega : 4135 ≤ m))
      (by exact_mod_cast (by omega : 2088 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2089 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : 25 * m ≤ 26 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (51 / 50) (26 / 25) (2 / 125) (13 / 500) 4176 2129 2130
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (51 * k : ℝ) ≤ (50 * m : ℝ) := by exact_mod_cast (by omega : 51 * k ≤ 50 * m)
          linarith)
      (by have hh : (25 * m : ℝ) ≤ (26 * k : ℝ) := by exact_mod_cast h3
          linarith)
      (by exact_mod_cast (by omega : 4176 ≤ m))
      (by exact_mod_cast (by omega : 2129 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2130 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h4 : 25 * m ≤ 27 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (26 / 25) (27 / 25) (2 / 125) (1 / 40) 4258 2211 2212
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (26 * k : ℝ) ≤ (25 * m : ℝ) := by exact_mod_cast (by omega : 26 * k ≤ 25 * m)
          linarith)
      (by have hh : (25 * m : ℝ) ≤ (27 * k : ℝ) := by exact_mod_cast h4
          linarith)
      (by exact_mod_cast (by omega : 4258 ≤ m))
      (by exact_mod_cast (by omega : 2211 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2212 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h5 : 5 * m ≤ 6 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (27 / 25) (6 / 5) (2 / 125) (23 / 1000) 4422 2375 2376
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (27 * k : ℝ) ≤ (25 * m : ℝ) := by exact_mod_cast (by omega : 27 * k ≤ 25 * m)
          linarith)
      (by have hh : (5 * m : ℝ) ≤ (6 * k : ℝ) := by exact_mod_cast h5
          linarith)
      (by exact_mod_cast (by omega : 4422 ≤ m))
      (by exact_mod_cast (by omega : 2375 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2376 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h6 : 2 * m ≤ 3 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (6 / 5) (3 / 2) (3 / 200) (9 / 500) 4913 2866 2867
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (6 * k : ℝ) ≤ (5 * m : ℝ) := by exact_mod_cast (by omega : 6 * k ≤ 5 * m)
          linarith)
      (by have hh : (2 * m : ℝ) ≤ (3 * k : ℝ) := by exact_mod_cast h6
          linarith)
      (by exact_mod_cast (by omega : 4913 ≤ m))
      (by exact_mod_cast (by omega : 2866 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 2867 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  by_cases h7 : m ≤ 2 * k
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi (3 / 2) 2 (13 / 1000) (3 / 250) 6141 4094 4096
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by have hh : (3 * k : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : 3 * k ≤ 2 * m)
          linarith)
      (by exact_mod_cast h7)
      (by exact_mod_cast (by omega : 6141 ≤ m))
      (by exact_mod_cast (by omega : 4094 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 4096 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)
  · exact prod_ub_lt_quarter_on_interval hk hm_lo hm_hi 2 3 (3 / 250) (7 / 1000) 8188 6141 6143
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by exact_mod_cast (by omega : 2 * k ≤ m))
      (by exact_mod_cast hm_hi)
      (by exact_mod_cast (by omega : 8188 ≤ m))
      (by exact_mod_cast (by omega : 6141 ≤ m - (k - k / 2) + 1))
      (by exact_mod_cast (by omega : 6143 ≤ m - k / 2 + 2))
      (by norm_num) (by norm_num) (by norm_num)

/-! ### Cycle Graph Degree & Edge-Count Helpers (`k ≥ 3`) -/

private lemma graphCycle_deg_eq_two {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (graphCycle k).degree i = 2 := by
  let nxt : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne_np : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h; dsimp [nxt, prv] at hv
    by_cases h1 : i.val + 1 < k
    · by_cases h0 : i.val = 0
      · rw [h0, Nat.mod_eq_of_lt (by omega : 1 < k), show 0 + k - 1 = k - 1 by omega,
            Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv; omega
      · rw [Nat.mod_eq_of_lt h1, show i.val + k - 1 = (i.val - 1) + k by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv; omega
    · have hi : i.val = k - 1 := by omega
      rw [hi, show k - 1 + 1 = k by omega, Nat.mod_self,
          show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k - 2 < k)] at hv; omega
  have hn_eq : (graphCycle k).neighborFinset i = {nxt, prv} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    change (i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)) ↔ j = nxt ∨ j = prv
    constructor
    · rintro ⟨_, h | h⟩
      · exact Or.inl (Fin.ext h.symm)
      · refine Or.inr (Fin.ext ?_); dsimp [prv]
        by_cases hj : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hj] at h
          rw [show i.val + k - 1 = j.val + k by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        · have hjk : j.val = k - 1 := by omega
          rw [hjk, show k - 1 + 1 = k by omega, Nat.mod_self] at h
          rw [← h, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k), hjk]
    · rintro (rfl | rfl)
      · refine ⟨fun h => ?_, Or.inl rfl⟩
        have hv := congrArg Fin.val h; dsimp [nxt] at hv
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have hi : i.val = k - 1 := by omega
          rw [hi, show k - 1 + 1 = k by omega, Nat.mod_self] at hv; omega
      · refine ⟨fun h => ?_, Or.inr ?_⟩
        · have hv := congrArg Fin.val h; dsimp [prv] at hv
          by_cases h0 : i.val = 0
          · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv; omega
          · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv; omega
        · dsimp [prv]
          by_cases h0 : i.val = 0
          · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : i.val - 1 < k),
                show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn_eq, Finset.card_pair hne_np]

private lemma graphCycle_edgeFinset_card {k : ℕ} (hk : 3 ≤ k) :
    (graphCycle k).edgeFinset.card = k := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (graphCycle k)
  rw [Finset.sum_congr rfl fun i _ => graphCycle_deg_eq_two hk i,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

private lemma graphCycle_backDeg_le_two {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    Erdos811.LinearDegeneracy.backDeg (graphCycle k) i ≤ 2 := by
  calc Erdos811.LinearDegeneracy.backDeg (graphCycle k) i
      ≤ ((graphCycle k).neighborFinset i).card :=
        Finset.card_le_card fun j hj => by
          rw [SimpleGraph.mem_neighborFinset]
          exact ((Finset.mem_filter.mp hj).2.2).symm
    _ = (graphCycle k).degree i := SimpleGraph.card_neighborFinset_eq_degree (graphCycle k) i
    _ = 2 := graphCycle_deg_eq_two hk i

/-! ### Headline Theorems -/

/-- **Headline 1 (Positive Rainbow Density across `[k + 3, 3k]`):**
For every cycle length `k ≥ 4094` and every palette size `m ∈ [k + 3, 3k]`, `C_k` has
**positive rainbow density** at palette size `m`.
Zero spectral theory, zero Janson, zero FKG, zero Stirling, zero external citations. -/
theorem hasPositiveRainbowDensityAt_Ck_add_3_to_3k {k m : ℕ} (hk : 4094 ≤ k)
    (hm_lo : k + 3 ≤ m) (hm_hi : m ≤ 3 * k) :
    HasPositiveRainbowDensityAt (graphCycle k) m := by
  refine ⟨1 / (4 * ((m : ℝ) + 1) ^ k), by positivity, 8 * k ^ 2 * m, fun t ht c => ?_⟩
  exact card_rainbowEmbeddings_cycle_lb c rfl (by omega) (by omega) (by omega) hm_lo
    (prod_ub_lt_quarter_of_ge_4094 hk hm_lo hm_hi) ht

/-- **Headline 2 (Constant-Slack Rainbow Cycles for ALL `m ≥ k + 3`):**
For every `k ≥ 4094`, every `m ≥ k + 3`, and every `t ≥ 8 * k² * m`, every balanced
`m`-coloring of `K_{mt+1}` contains a rainbow `C_k`.
(`m ∈ [k + 3, 3k]` by `hasPositiveRainbowDensityAt_Ck_add_3_to_3k`;
 `m ≥ 3k` for ALL `t ≥ 1` by `ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3`.) -/
theorem hasRainbow_Ck_ge_add_3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 4094 ≤ k) (hm : k + 3 ≤ m) (ht : 8 * k ^ 2 * m ≤ t) :
    HasRainbow c (graphCycle k) := by
  by_cases h3 : m ≤ 3 * k
  · have hlb := card_rainbowEmbeddings_cycle_lb c hn (by omega) (by omega) (by omega) hm
      (prod_ub_lt_quarter_of_ge_4094 hk hm h3) ht
    have hpos : (0 : ℝ) < ((rainbowEmbeddings c (graphCycle k)).card : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact lt_of_lt_of_le (by positivity) hlb
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hpos) with ⟨f, hf⟩
    have hf' := (Finset.mem_filter.mp hf).2
    exact ⟨⟨f, hf'.1⟩, fun u1 v1 u2 v2 ha1 ha2 hc => hf'.2 u1 v1 u2 v2 ha1 ha2 hc⟩
  · have he := graphCycle_edgeFinset_card (by omega : 3 ≤ k)
    exact Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3 c hn
      (by nlinarith : 1 ≤ t) (graphCycle k) (by rw [he]) (graphCycle_backDeg_le_two (by omega))
      (by rw [he]; omega)

/-- **Headline 3 (`HasBalancedRainbowPropertyAt` for ALL `k ≥ 4094, m ≥ k + 3`).** -/
theorem hasBalancedRainbowPropertyAt_Ck_ge_add_3 {k m : ℕ} (hk : 4094 ≤ k) (hm : k + 3 ≤ m) :
    HasBalancedRainbowPropertyAt (graphCycle k) m :=
  ⟨8 * k ^ 2 * m, fun _ ht c => hasRainbow_Ck_ge_add_3 c rfl hk hm ht⟩

/-- **Headline 4 (`FormalConjectures` Bridge for ALL `k ≥ 4094, m ≥ k + 3`).** -/
theorem fc_hasRainbow_Ck_ge_add_3 {n m t k : ℕ} (hk : 4094 ≤ k) (hm : k + 3 ≤ m)
    (ht : 8 * k ^ 2 * m ≤ t) (hn : n = m * t + 1)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : Erdos811.EndToEnd.FCIsBalanced C) :
    ∃ f : (graphCycle k).Copy ⊤, Erdos811.EndToEnd.FCIsRainbow f.toHom C :=
  (Erdos811.EndToEnd.hasRainbow_iff_fc_copy (by omega) hn C hbal (graphCycle k)).mp
    (hasRainbow_Ck_ge_add_3 (Erdos811.EndToEnd.balancedColoringOfFC (by omega) hn C hbal) hn hk hm ht)

/-- **Headline 5 (EXACT Positive-Density Phase Transition for Cycles, ALL `d ≥ 12`):**
Starting at `C_{4094}` (`d = 12`):
- At `m = 2^d = k + 2`: ZERO rainbow density (`SlackTwoZeroDensityBarriers`).
- At `m = 2^d + 1 = k + 3`: POSITIVE rainbow density (this module).
Exact to the single integer! -/
theorem cycle_exact_positive_density_threshold {d : ℕ} (hd : 12 ≤ d) :
    ¬ HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) (2 ^ d) ∧
      HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) (2 ^ d + 1) := by
  have hpow : 4096 ≤ 2 ^ d := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  exact ⟨not_hasPositiveRainbowDensityAt_cycle_slack2 (by omega),
    hasPositiveRainbowDensityAt_Ck_add_3_to_3k (by omega) (by omega) (by omega)⟩

/-! ### Elementary Cherry-Sum Positive Rainbow Density for ALL `m ≥ 3k` -/

private def validRainPaths {n m t : ℕ} (c : BalancedColoring n m t) (r : ℕ) :
    Finset (Fin r → Fin n) :=
  Finset.univ.filter (fun p =>
    Function.Injective p ∧
    ∀ i j : Fin r, (hi : i.val + 1 < r) → (hj : j.val + 1 < r) →
      c.color (p i) (p ⟨i.val + 1, hi⟩) = c.color (p j) (p ⟨j.val + 1, hj⟩) → i = j)

private def pathColors {n m t r : ℕ} (c : BalancedColoring n m t) (p : Fin r → Fin n) :
    Finset (Fin m) :=
  (Finset.univ.filter (fun i : Fin r => i.val + 1 < r)).image (fun i =>
    if hi : i.val + 1 < r then c.color (p i) (p ⟨i.val + 1, hi⟩)
    else c.color (p i) (p i))

private lemma card_pathColors_le {n m t r : ℕ} (c : BalancedColoring n m t) (hr : 1 ≤ r)
    (p : Fin r → Fin n) : (pathColors c p).card ≤ r - 1 := by
  refine (Finset.card_image_le).trans ?_
  have hsub : Finset.univ.filter (fun i : Fin r => i.val + 1 < r) ⊆
      Finset.univ.erase ⟨r - 1, by omega⟩ := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true] at hi ⊢
    intro heq
    have := congrArg Fin.val heq
    dsimp at this
    omega
  calc (Finset.univ.filter (fun i : Fin r => i.val + 1 < r)).card
      ≤ (Finset.univ.erase (⟨r - 1, by omega⟩ : Fin r)).card := Finset.card_le_card hsub
    _ = r - 1 := by simp [Finset.card_erase_of_mem]

private def extPath {n r : ℕ} (p : Fin r → Fin n) (x : Fin n) : Fin (r + 1) → Fin n :=
  fun i => if h : i.val < r then p ⟨i.val, h⟩ else x

private lemma extPath_mem_validRainPaths {n m t r : ℕ} (c : BalancedColoring n m t) (hr : 1 ≤ r)
    {p : Fin r → Fin n} (hp : p ∈ validRainPaths c r) {x : Fin n}
    (hxV : x ∉ Finset.univ.image p)
    (hxC : c.color (p ⟨r - 1, by omega⟩) x ∉ pathColors c p) :
    extPath p x ∈ validRainPaths c (r + 1) := by
  have hp_inj : Function.Injective p := (Finset.mem_filter.mp hp).2.1
  have hp_col := (Finset.mem_filter.mp hp).2.2
  have hmem_col : ∀ i : Fin r, (hi : i.val + 1 < r) →
      c.color (p i) (p ⟨i.val + 1, hi⟩) ∈ pathColors c p := by
    intro i hi
    refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
    simp [hi]
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · intro a b hab
    by_cases ha : a.val < r <;> by_cases hb : b.val < r
    · simp only [extPath, dif_pos ha, dif_pos hb] at hab
      have hidx := hp_inj hab
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · simp only [extPath, dif_pos ha, dif_neg hb] at hab
      exact (hxV (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)).elim
    · simp only [extPath, dif_neg ha, dif_pos hb] at hab
      exact (hxV (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)).elim
    · exact Fin.ext (by omega)
  · intro i j hi hj hcol
    by_cases hi1 : i.val + 1 < r <;> by_cases hj1 : j.val + 1 < r
    · have hc : c.color (p ⟨i.val, by omega⟩) (p ⟨i.val + 1, hi1⟩) =
          c.color (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, hj1⟩) := by
        simpa [extPath, (by omega : i.val < r), hi1, (by omega : j.val < r), hj1] using hcol
      have hidx := hp_col ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hi1 hj1 hc
      exact Fin.ext (by simpa using congrArg Fin.val hidx)
    · exfalso
      have hj_eq : j.val = r - 1 := by omega
      have h1 : extPath p x i = p ⟨i.val, by omega⟩ := by simp [extPath, (by omega : i.val < r)]
      have h2 : extPath p x ⟨i.val + 1, hi⟩ = p ⟨i.val + 1, hi1⟩ := by simp [extPath, hi1]
      have h3 : extPath p x j = p ⟨r - 1, by omega⟩ := by
        simp [extPath, hj_eq, (by omega : r - 1 < r)]
      have h4 : extPath p x ⟨j.val + 1, hj⟩ = x := by
        simp [extPath, (by omega : ¬ j.val + 1 < r)]
      rw [h1, h2, h3, h4] at hcol
      exact hxC (hcol ▸ hmem_col ⟨i.val, by omega⟩ hi1)
    · exfalso
      have hi_eq : i.val = r - 1 := by omega
      have h1 : extPath p x i = p ⟨r - 1, by omega⟩ := by
        simp [extPath, hi_eq, (by omega : r - 1 < r)]
      have h2 : extPath p x ⟨i.val + 1, hi⟩ = x := by
        simp [extPath, (by omega : ¬ i.val + 1 < r)]
      have h3 : extPath p x j = p ⟨j.val, by omega⟩ := by simp [extPath, (by omega : j.val < r)]
      have h4 : extPath p x ⟨j.val + 1, hj⟩ = p ⟨j.val + 1, hj1⟩ := by simp [extPath, hj1]
      rw [h1, h2, h3, h4] at hcol
      exact hxC (hcol.symm ▸ hmem_col ⟨j.val, by omega⟩ hj1)
    · exact Fin.ext (by omega)

private lemma card_validRainPaths_step {n m t k r : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 1 ≤ r) (hrk : r ≤ k - 3) (hm : 3 * k ≤ m) (ht : k ≤ t) :
    2 * m * t * (validRainPaths c r).card ≤ 3 * (validRainPaths c (r + 1)).card := by
  let extSet : (Fin r → Fin n) → Finset (Fin n) := fun p =>
    Finset.univ.filter (fun x =>
      x ∉ Finset.univ.image p ∧ c.color (p ⟨r - 1, by omega⟩) x ∉ pathColors c p)
  have hext_lb : ∀ p ∈ validRainPaths c r, 2 * m * t ≤ 3 * (extSet p).card := by
    intro p _
    let usedV : Finset (Fin n) := Finset.univ.image p
    let usedC : Finset (Fin m) := pathColors c p
    let last : Fin n := p ⟨r - 1, by omega⟩
    have hcov : (Finset.univ : Finset (Fin n)) ⊆
        extSet p ∪ usedV ∪ usedC.biUnion (c.colorNeighbors last) := by
      intro x _
      by_cases hxV : x ∈ usedV
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxV)
      · by_cases hxC : c.color last x ∈ usedC
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c.color last x, hxC, ?_⟩)
          have hne : x ≠ last := fun h =>
            hxV (h ▸ Finset.mem_image.mpr ⟨⟨r - 1, by omega⟩, Finset.mem_univ _, rfl⟩)
          simp [BalancedColoring.mem_colorNeighbors, hne]
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV, hxC⟩))
    have hcard_cov : n ≤ (extSet p).card + usedV.card +
        (usedC.biUnion (c.colorNeighbors last)).card := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (extSet p ∪ usedV ∪ usedC.biUnion (c.colorNeighbors last)).card :=
            Finset.card_le_card hcov
        _ ≤ (extSet p ∪ usedV).card + (usedC.biUnion (c.colorNeighbors last)).card :=
            Finset.card_union_le _ _
        _ ≤ (extSet p).card + usedV.card + (usedC.biUnion (c.colorNeighbors last)).card := by
            have := Finset.card_union_le (extSet p) usedV; omega
    have husedV : usedV.card ≤ r := by
      calc usedV.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
        _ = r := by simp
    have husedC_bi : (usedC.biUnion (c.colorNeighbors last)).card ≤ (r - 1) * t := by
      calc (usedC.biUnion (c.colorNeighbors last)).card
          ≤ ∑ col ∈ usedC, (c.colorNeighbors last col).card := Finset.card_biUnion_le
        _ = ∑ _col ∈ usedC, t := Finset.sum_congr rfl fun col _ => c.card_colorNeighbors last col
        _ = usedC.card * t := by simp [Finset.sum_const, smul_eq_mul]
        _ ≤ (r - 1) * t := Nat.mul_le_mul_right t (card_pathColors_le c hr p)
    have hrt : r ≤ t := by omega
    have hrb : 3 * r ≤ m := by omega
    have hr1 : (r - 1) * t + t = r * t := by
      calc (r - 1) * t + t = ((r - 1) + 1) * t := by ring
        _ = r * t := by rw [Nat.sub_add_cancel hr]
    nlinarith
  have hmap_card : ((validRainPaths c r).sigma extSet).card ≤ (validRainPaths c (r + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun q => extPath q.1 q.2) ?_ ?_
    · intro q hq
      rcases Finset.mem_sigma.mp hq with ⟨hp, hx⟩
      have hx' := (Finset.mem_filter.mp hx).2
      exact extPath_mem_validRainPaths c hr hp hx'.1 hx'.2
    · intro q1 _ q2 _ heq
      have h1 : q1.1 = q2.1 := by
        funext i
        have := congrFun heq ⟨i.val, by omega⟩
        simpa [extPath, i.isLt] using this
      have h2 : q1.2 = q2.2 := by
        have := congrFun heq ⟨r, by omega⟩
        simpa [extPath] using this
      exact Sigma.ext h1 (by simpa [h1] using h2)
  calc 2 * m * t * (validRainPaths c r).card
      = ∑ _p ∈ validRainPaths c r, 2 * m * t := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ validRainPaths c r, 3 * (extSet p).card := Finset.sum_le_sum hext_lb
    _ = 3 * ∑ p ∈ validRainPaths c r, (extSet p).card := (Finset.mul_sum _ _ _).symm
    _ = 3 * ((validRainPaths c r).sigma extSet).card := by rw [Finset.card_sigma]
    _ ≤ 3 * (validRainPaths c (r + 1)).card := Nat.mul_le_mul_left 3 hmap_card

private lemma card_validRainPaths_prefix {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (_hk : 3 ≤ k) (hm : 3 * k ≤ m) (ht : k ≤ t) :
    ∀ j : ℕ, j ≤ k - 3 →
      (2 * m * t) ^ j * (m * t) ≤ 3 ^ j * (validRainPaths c (j + 1)).card := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    have h1 : validRainPaths c 1 = Finset.univ := by
      ext p
      simp only [validRainPaths, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      refine ⟨fun a b _ => Fin.ext (by omega), fun i j hi _ _ => by omega⟩
    rw [h1, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_one, hn]
    omega
  | succ j ih =>
    intro hj
    have hprev := ih (by omega)
    have hstep := card_validRainPaths_step c hn (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ k - 3)
      hm ht
    calc (2 * m * t) ^ (j + 1) * (m * t)
        = (2 * m * t) * ((2 * m * t) ^ j * (m * t)) := by ring
      _ ≤ (2 * m * t) * (3 ^ j * (validRainPaths c (j + 1)).card) := Nat.mul_le_mul_left _ hprev
      _ = 3 ^ j * (2 * m * t * (validRainPaths c (j + 1)).card) := by ring
      _ ≤ 3 ^ j * (3 * (validRainPaths c (j + 2)).card) := Nat.mul_le_mul_left _ hstep
      _ = 3 ^ (j + 1) * (validRainPaths c (j + 2)).card := by ring

private lemma card_rainbowEmbeddings_Ck_ge_3k_nat {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 3 ≤ k) (hm : 3 * k ≤ m) (ht : k ≤ t) :
    2 ^ (k - 2) * (m * t) ^ k ≤ 9 * 3 ^ (k - 3) * (rainbowEmbeddings c (graphCycle k)).card := by
  let S : (Fin (k - 2) → Fin n) → Finset (Fin n) := fun p =>
    Finset.univ.filter (fun x =>
      x ∉ Finset.univ.image p ∧ c.color (p ⟨k - 3, by omega⟩) x ∉ pathColors c p)
  let T : (Fin (k - 2) → Fin n) → Fin n → Finset (Fin n) := fun p x =>
    let usedV := insert x (Finset.univ.image p)
    let Ux := insert (c.color (p ⟨k - 3, by omega⟩) x) (pathColors c p)
    let v0 := p ⟨0, by omega⟩
    Finset.univ.filter (fun y =>
      y ∉ usedV ∧ c.color x y ∉ Ux ∧ c.color v0 y ∉ Ux ∧ c.color x y ≠ c.color v0 y)
  have hclose_p : ∀ p ∈ validRainPaths c (k - 2),
      2 * m ^ 2 * t ^ 2 ≤ 9 * ∑ x ∈ S p, (T p x).card := by
    intro p _
    let v0 : Fin n := p ⟨0, by omega⟩
    let vlast : Fin n := p ⟨k - 3, by omega⟩
    let usedV : Finset (Fin n) := Finset.univ.image p
    let usedC : Finset (Fin m) := pathColors c p
    have husedV_le : usedV.card ≤ k - 2 := by
      calc usedV.card ≤ (Finset.univ : Finset (Fin (k - 2))).card := Finset.card_image_le
        _ = k - 2 := by simp
    have husedC_le : usedC.card ≤ k - 3 := card_pathColors_le c (by omega) p
    have hv0_mem : v0 ∈ usedV := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    have hvlast_mem : vlast ∈ usedV :=
      Finset.mem_image.mpr ⟨⟨k - 3, by omega⟩, Finset.mem_univ _, rfl⟩
    have hS_sub : S p ⊆ Finset.univ.erase v0 := by
      intro x hx
      have hxV := (Finset.mem_filter.mp hx).2.1
      exact Finset.mem_erase.mpr ⟨fun h => hxV (h ▸ hv0_mem), Finset.mem_univ x⟩
    have hS_lb : (2 * m + 6) * t ≤ 3 * (S p).card := by
      have hcov : (Finset.univ : Finset (Fin n)) ⊆
          S p ∪ usedV ∪ usedC.biUnion (c.colorNeighbors vlast) := by
        intro x _
        by_cases hxV : x ∈ usedV
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxV)
        · by_cases hxC : c.color vlast x ∈ usedC
          · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨c.color vlast x, hxC, ?_⟩)
            have hne : x ≠ vlast := fun h => hxV (h ▸ hvlast_mem)
            simp [BalancedColoring.mem_colorNeighbors, hne]
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxV, hxC⟩))
      have hcc : n ≤ (S p).card + usedV.card + (usedC.biUnion (c.colorNeighbors vlast)).card := by
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ ≤ (S p ∪ usedV ∪ usedC.biUnion (c.colorNeighbors vlast)).card := Finset.card_le_card hcov
          _ ≤ (S p ∪ usedV).card + (usedC.biUnion (c.colorNeighbors vlast)).card :=
              Finset.card_union_le _ _
          _ ≤ (S p).card + usedV.card + (usedC.biUnion (c.colorNeighbors vlast)).card := by
              have := Finset.card_union_le (S p) usedV; omega
      have hbi : (usedC.biUnion (c.colorNeighbors vlast)).card ≤ (k - 3) * t := by
        calc (usedC.biUnion (c.colorNeighbors vlast)).card
            ≤ ∑ col ∈ usedC, (c.colorNeighbors vlast col).card := Finset.card_biUnion_le
          _ = usedC.card * t := by
              simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 3) * t := Nat.mul_le_mul_right t husedC_le
      have hkt1 : (k - 3) * t + 3 * t = k * t := by
        calc (k - 3) * t + 3 * t = ((k - 3) + 3) * t := by ring
          _ = k * t := by rw [Nat.sub_add_cancel hk]
      have hkm : k - 2 ≤ t := by omega
      nlinarith
    have hT_lb : ∀ x ∈ S p,
        (m + 9) * t ≤ 3 * (T p x).card + 3 * Erdos811.Slack.same c v0 x := by
      intro x hx
      let Ux : Finset (Fin m) := insert (c.color vlast x) usedC
      let V' : Finset (Fin n) := insert x usedV
      let sameSet : Finset (Fin n) :=
        Finset.univ.filter (fun w => w ≠ v0 ∧ w ≠ x ∧ c.color v0 w = c.color x w)
      have hcov : (Finset.univ : Finset (Fin n)) ⊆
          (T p x ∪ V') ∪ (Ux.biUnion (c.colorNeighbors x) ∪
            (Ux.biUnion (c.colorNeighbors v0) ∪ sameSet)) := by
        intro y _
        by_cases hyV : y ∈ V'
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hyV)
        · have hyx : y ≠ x := fun h => hyV (h ▸ Finset.mem_insert_self x usedV)
          have hyv0 : y ≠ v0 := fun h =>
            hyV (Finset.mem_insert_of_mem (h ▸ hv0_mem))
          by_cases h1 : c.color x y ∈ Ux
          · refine Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨c.color x y, h1, ?_⟩))
            simp [BalancedColoring.mem_colorNeighbors, hyx]
          · by_cases h2 : c.color v0 y ∈ Ux
            · refine Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c.color v0 y, h2, ?_⟩)))
              simp [BalancedColoring.mem_colorNeighbors, hyv0]
            · by_cases h3 : c.color x y = c.color v0 y
              · exact Finset.mem_union_right _ (Finset.mem_union_right _
                  (Finset.mem_union_right _ (Finset.mem_filter.mpr
                    ⟨Finset.mem_univ _, hyv0, hyx, h3.symm⟩)))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyV, h1, h2, h3⟩))
      have hcc : n ≤ (T p x).card + V'.card +
          (Ux.biUnion (c.colorNeighbors x)).card +
          (Ux.biUnion (c.colorNeighbors v0)).card + sameSet.card := by
        have hu1 := Finset.card_le_card hcov
        have hu2 := Finset.card_union_le (T p x ∪ V')
          (Ux.biUnion (c.colorNeighbors x) ∪ (Ux.biUnion (c.colorNeighbors v0) ∪ sameSet))
        have hu3 := Finset.card_union_le (T p x) V'
        have hu4 := Finset.card_union_le (Ux.biUnion (c.colorNeighbors x))
          (Ux.biUnion (c.colorNeighbors v0) ∪ sameSet)
        have hu5 := Finset.card_union_le (Ux.biUnion (c.colorNeighbors v0)) sameSet
        have hnc : (Finset.univ : Finset (Fin n)).card = n := by simp
        omega
      have hV'_le : V'.card ≤ k - 1 := by
        have := Finset.card_insert_le x usedV
        change (insert x usedV).card ≤ k - 1
        omega
      have hUx_le : Ux.card ≤ k - 2 := by
        have := Finset.card_insert_le (c.color vlast x) usedC
        change (insert (c.color vlast x) usedC).card ≤ k - 2
        omega
      have hbi_x : (Ux.biUnion (c.colorNeighbors x)).card ≤ (k - 2) * t := by
        calc (Ux.biUnion (c.colorNeighbors x)).card
            ≤ ∑ col ∈ Ux, (c.colorNeighbors x col).card := Finset.card_biUnion_le
          _ = Ux.card * t := by simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 2) * t := Nat.mul_le_mul_right t hUx_le
      have hbi_v0 : (Ux.biUnion (c.colorNeighbors v0)).card ≤ (k - 2) * t := by
        calc (Ux.biUnion (c.colorNeighbors v0)).card
            ≤ ∑ col ∈ Ux, (c.colorNeighbors v0 col).card := Finset.card_biUnion_le
          _ = Ux.card * t := by simp [c.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ ≤ (k - 2) * t := Nat.mul_le_mul_right t hUx_le
      have hsame_eq : sameSet.card = Erdos811.Slack.same c v0 x := by
        unfold Erdos811.Slack.same sameSet
        rfl
      have hkt2 : (k - 2) * t + 2 * t = k * t := by
        calc (k - 2) * t + 2 * t = ((k - 2) + 2) * t := by ring
          _ = k * t := by rw [Nat.sub_add_cancel (by omega : 2 ≤ k)]
      have hkm1 : k - 1 ≤ t := by omega
      nlinarith
    have hsum_T := Finset.sum_le_sum hT_lb
    rw [Finset.sum_const, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum] at hsum_T
    have hsame_sum : ∑ x ∈ S p, Erdos811.Slack.same c v0 x ≤ m * t * t := by
      calc ∑ x ∈ S p, Erdos811.Slack.same c v0 x
          ≤ ∑ x ∈ Finset.univ.erase v0, Erdos811.Slack.same c v0 x :=
            Finset.sum_le_sum_of_subset hS_sub
        _ = m * t * (t - 1) := Erdos811.LinearDegeneracy.sum_same_ne_eq c hn v0
        _ ≤ m * t * t := Nat.mul_le_mul_left _ (Nat.sub_le t 1)
    nlinarith
  let mkCyc : (Σ p : Fin (k - 2) → Fin n, Σ _x : Fin n, Fin n) → (Fin k → Fin n) :=
    fun ⟨p, x, y⟩ i =>
      if h1 : i.val < k - 2 then p ⟨i.val, h1⟩
      else if i.val = k - 2 then x
      else y
  have hmap_card :
      ((validRainPaths c (k - 2)).sigma (fun p => (S p).sigma (T p))).card ≤
        (rainbowEmbeddings c (graphCycle k)).card := by
    refine Finset.card_le_card_of_injOn mkCyc ?_ ?_
    · intro ⟨p, x, y⟩ hq
      rcases Finset.mem_sigma.mp hq with ⟨hp, hxy⟩
      rcases Finset.mem_sigma.mp hxy with ⟨hx, hy⟩
      have hp_inj : Function.Injective p := (Finset.mem_filter.mp hp).2.1
      have hp_col := (Finset.mem_filter.mp hp).2.2
      have hx' := (Finset.mem_filter.mp hx).2
      have hy' := (Finset.mem_filter.mp hy).2
      have hy_ne_x : y ≠ x := fun h => by
        have hmem : x ∈ insert x (Finset.univ.image p) := Finset.mem_insert_self x _
        exact hy'.1 (h.symm ▸ hmem)
      have hy_not_p : y ∉ Finset.univ.image p := fun h =>
        hy'.1 (Finset.mem_insert_of_mem h)
      have hmem_col : ∀ i : Fin (k - 2), (hi : i.val + 1 < k - 2) →
          c.color (p i) (p ⟨i.val + 1, hi⟩) ∈ pathColors c p := by
        intro i hi
        refine Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, ?_⟩
        simp [hi]
      have hf_inj : Function.Injective (mkCyc ⟨p, x, y⟩) := by
        intro a b hab
        by_cases ha1 : a.val < k - 2 <;> by_cases hb1 : b.val < k - 2
        · simp only [mkCyc, dif_pos ha1, dif_pos hb1] at hab
          exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hab))
        · by_cases hb2 : b.val = k - 2
          · simp only [mkCyc, dif_pos ha1, dif_neg hb1, if_pos hb2] at hab
            exact (hx'.1 (Finset.mem_image.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, hab⟩)).elim
          · simp only [mkCyc, dif_pos ha1, dif_neg hb1, if_neg hb2] at hab
            exact (hy_not_p (Finset.mem_image.mpr ⟨⟨a.val, ha1⟩, Finset.mem_univ _, hab⟩)).elim
        · by_cases ha2 : a.val = k - 2
          · simp only [mkCyc, dif_neg ha1, if_pos ha2, dif_pos hb1] at hab
            exact (hx'.1 (Finset.mem_image.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, hab.symm⟩)).elim
          · simp only [mkCyc, dif_neg ha1, if_neg ha2, dif_pos hb1] at hab
            exact (hy_not_p (Finset.mem_image.mpr ⟨⟨b.val, hb1⟩, Finset.mem_univ _, hab.symm⟩)).elim
        · by_cases ha2 : a.val = k - 2 <;> by_cases hb2 : b.val = k - 2
          · exact Fin.ext (by omega)
          · simp only [mkCyc, dif_neg ha1, if_pos ha2, dif_neg hb1, if_neg hb2] at hab
            exact (hy_ne_x hab.symm).elim
          · simp only [mkCyc, dif_neg ha1, if_neg ha2, dif_neg hb1, if_pos hb2] at hab
            exact (hy_ne_x hab).elim
          · exact Fin.ext (by omega)
      have hcyc_step : ∀ j : Fin k, ∀ u v : Fin k,
          (graphCycle k).Adj u v →
          ∃ j0 : Fin k, s(u, v) = s(j0, ⟨(j0.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
        intro _ u v ⟨_, hor⟩
        rcases hor with h | h
        · exact ⟨u, by rw [show v = ⟨(u.val + 1) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext h.symm]⟩
        · exact ⟨v, by rw [show u = ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext h.symm,
            Sym2.eq_swap]⟩
      have hcol_symm_eq : ∀ a b c' d' : Fin k, s(a, b) = s(c', d') →
          c.color (mkCyc ⟨p, x, y⟩ a) (mkCyc ⟨p, x, y⟩ b) =
            c.color (mkCyc ⟨p, x, y⟩ c') (mkCyc ⟨p, x, y⟩ d') := by
        intro a b c' d' hs
        rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact c.symm _ _
      have hstep_inj : ∀ j1 j2 : Fin k,
          c.color (mkCyc ⟨p, x, y⟩ j1)
              (mkCyc ⟨p, x, y⟩ ⟨(j1.val + 1) % k, Nat.mod_lt _ (by omega)⟩) =
            c.color (mkCyc ⟨p, x, y⟩ j2)
              (mkCyc ⟨p, x, y⟩ ⟨(j2.val + 1) % k, Nat.mod_lt _ (by omega)⟩) →
          j1 = j2 := by
        intro j1 j2 hc
        let colStep : Fin k → Fin m := fun j =>
          c.color (mkCyc ⟨p, x, y⟩ j)
            (mkCyc ⟨p, x, y⟩ ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩)
        change colStep j1 = colStep j2 at hc
        have hcol_eval : ∀ j : Fin k,
            (j.val < k - 3 → ∃ hj1 : j.val + 1 < k - 2,
              colStep j = c.color (p ⟨j.val, by omega⟩) (p ⟨j.val + 1, hj1⟩)) ∧
            (j.val = k - 3 → colStep j = c.color (p ⟨k - 3, by omega⟩) x) ∧
            (j.val = k - 2 → colStep j = c.color x y) ∧
            (j.val = k - 1 → colStep j = c.color (p ⟨0, by omega⟩) y) := by
          intro j
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro hlt
            refine ⟨by omega, ?_⟩
            dsimp [colStep, mkCyc]
            simp only [Nat.mod_eq_of_lt (by omega : j.val + 1 < k),
                dif_pos (by omega : j.val < k - 2), dif_pos (by omega : j.val + 1 < k - 2)]
          · intro heq
            dsimp [colStep, mkCyc]
            simp only [heq, Nat.mod_eq_of_lt (by omega : k - 3 + 1 < k),
                dif_pos (by omega : k - 3 < k - 2), dif_neg (by omega : ¬ k - 3 + 1 < k - 2),
                if_pos (by omega : k - 3 + 1 = k - 2)]
          · intro heq
            dsimp [colStep, mkCyc]
            simp only [Nat.mod_eq_of_lt (by omega : j.val + 1 < k),
                dif_neg (by omega : ¬ j.val < k - 2), if_pos heq,
                dif_neg (by omega : ¬ j.val + 1 < k - 2), if_neg (by omega : j.val + 1 ≠ k - 2)]
          · intro heq
            have hmod : (j.val + 1) % k = 0 := by
              rw [heq, show k - 1 + 1 = k by omega, Nat.mod_self]
            dsimp [colStep, mkCyc]
            simp only [hmod, dif_neg (by omega : ¬ j.val < k - 2), if_neg (by omega : j.val ≠ k - 2),
                dif_pos (by omega : 0 < k - 2)]
            exact c.symm _ _
        have hnot_in_U : ∀ j : Fin k, j.val < k - 3 → colStep j ∈ pathColors c p := by
          intro j hlt
          rcases (hcol_eval j).1 hlt with ⟨hj1, hce⟩
          rw [hce]; exact hmem_col ⟨j.val, by omega⟩ hj1
        have hUx_xy_not : c.color x y ∉ insert (c.color (p ⟨k - 3, by omega⟩) x) (pathColors c p) :=
          hy'.2.1
        have hUx_v0y_not :
            c.color (p ⟨0, by omega⟩) y ∉ insert (c.color (p ⟨k - 3, by omega⟩) x) (pathColors c p) :=
          hy'.2.2.1
        have hne_xy_v0y : c.color x y ≠ c.color (p ⟨0, by omega⟩) y := hy'.2.2.2
        have hcls : ∀ j : Fin k, j.val < k - 3 ∨ j.val = k - 3 ∨ j.val = k - 2 ∨ j.val = k - 1 := by
          intro j; omega
        rcases hcls j1 with h1 | h1 | h1 | h1 <;> rcases hcls j2 with h2 | h2 | h2 | h2
        · rcases (hcol_eval j1).1 h1 with ⟨hj1, hc1⟩
          rcases (hcol_eval j2).1 h2 with ⟨hj2, hc2⟩
          rw [hc1, hc2] at hc
          exact Fin.ext (by simpa using congrArg Fin.val (hp_col ⟨j1.val, by omega⟩ ⟨j2.val, by omega⟩ hj1 hj2 hc))
        · exfalso; rw [(hcol_eval j2).2.1 h2] at hc; exact hx'.2 (hc ▸ hnot_in_U j1 h1)
        · exfalso; rw [(hcol_eval j2).2.2.1 h2] at hc
          exact hUx_xy_not (Finset.mem_insert_of_mem (hc ▸ hnot_in_U j1 h1))
        · exfalso; rw [(hcol_eval j2).2.2.2 h2] at hc
          exact hUx_v0y_not (Finset.mem_insert_of_mem (hc ▸ hnot_in_U j1 h1))
        · exfalso; rw [(hcol_eval j1).2.1 h1] at hc; exact hx'.2 (hc.symm ▸ hnot_in_U j2 h2)
        · exact Fin.ext (by omega)
        · exfalso; rw [(hcol_eval j1).2.1 h1, (hcol_eval j2).2.2.1 h2] at hc
          exact hUx_xy_not (hc ▸ Finset.mem_insert_self _ _)
        · exfalso; rw [(hcol_eval j1).2.1 h1, (hcol_eval j2).2.2.2 h2] at hc
          exact hUx_v0y_not (hc ▸ Finset.mem_insert_self _ _)
        · exfalso; rw [(hcol_eval j1).2.2.1 h1] at hc
          exact hUx_xy_not (Finset.mem_insert_of_mem (hc.symm ▸ hnot_in_U j2 h2))
        · exfalso; rw [(hcol_eval j1).2.2.1 h1, (hcol_eval j2).2.1 h2] at hc
          exact hUx_xy_not (hc.symm ▸ Finset.mem_insert_self _ _)
        · exact Fin.ext (by omega)
        · exfalso; rw [(hcol_eval j1).2.2.1 h1, (hcol_eval j2).2.2.2 h2] at hc
          exact hne_xy_v0y hc
        · exfalso; rw [(hcol_eval j1).2.2.2 h1] at hc
          exact hUx_v0y_not (Finset.mem_insert_of_mem (hc.symm ▸ hnot_in_U j2 h2))
        · exfalso; rw [(hcol_eval j1).2.2.2 h1, (hcol_eval j2).2.1 h2] at hc
          exact hUx_v0y_not (hc.symm ▸ Finset.mem_insert_self _ _)
        · exfalso; rw [(hcol_eval j1).2.2.2 h1, (hcol_eval j2).2.2.1 h2] at hc
          exact hne_xy_v0y hc.symm
        · exact Fin.ext (by omega)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_inj, ?_⟩
      intro u1 v1 u2 v2 ha1 ha2 hc
      rcases hcyc_step u1 u1 v1 ha1 with ⟨j1, hj1⟩
      rcases hcyc_step u2 u2 v2 ha2 with ⟨j2, hj2⟩
      rw [hj1, hj2]
      have hmid := (hcol_symm_eq _ _ _ _ hj1).symm.trans (hc.trans (hcol_symm_eq _ _ _ _ hj2))
      rw [hstep_inj j1 j2 hmid]
    · intro ⟨p1, x1, y1⟩ _ ⟨p2, x2, y2⟩ _ heq
      have hp_eq : p1 = p2 := by
        funext i
        have := congrFun heq ⟨i.val, by omega⟩
        simpa [mkCyc, i.isLt] using this
      have hx_eq : x1 = x2 := by
        have := congrFun heq ⟨k - 2, by omega⟩
        simpa [mkCyc] using this
      have hy_eq : y1 = y2 := by
        have := congrFun heq ⟨k - 1, by omega⟩
        dsimp only [mkCyc] at this
        rw [dif_neg (by omega : ¬ k - 1 < k - 2), if_neg (by omega : k - 1 ≠ k - 2),
            dif_neg (by omega : ¬ k - 1 < k - 2), if_neg (by omega : k - 1 ≠ k - 2)] at this
        exact this
      subst hp_eq hx_eq hy_eq
      rfl
  have hpref := card_validRainPaths_prefix c hn hk hm ht (k - 3) le_rfl
  have hidx_eq : k - 3 + 1 = k - 2 := by omega
  rw [hidx_eq] at hpref
  have hclose_sum : 2 * m ^ 2 * t ^ 2 * (validRainPaths c (k - 2)).card ≤
      9 * (rainbowEmbeddings c (graphCycle k)).card := by
    calc 2 * m ^ 2 * t ^ 2 * (validRainPaths c (k - 2)).card
        = ∑ _p ∈ validRainPaths c (k - 2), 2 * m ^ 2 * t ^ 2 := by
            simp [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ validRainPaths c (k - 2), 9 * ∑ x ∈ S p, (T p x).card :=
            Finset.sum_le_sum hclose_p
      _ = 9 * ∑ p ∈ validRainPaths c (k - 2), ∑ x ∈ S p, (T p x).card :=
            (Finset.mul_sum _ _ _).symm
      _ = 9 * ((validRainPaths c (k - 2)).sigma (fun p => (S p).sigma (T p))).card := by
            simp only [Finset.card_sigma]
      _ ≤ 9 * (rainbowEmbeddings c (graphCycle k)).card := Nat.mul_le_mul_left 9 hmap_card
  have hpow2 : 2 ^ (k - 2) = 2 * 2 ^ (k - 3) := by
    rw [show k - 2 = (k - 3) + 1 by omega, pow_succ']
  have hpowmt : (m * t) ^ k = (m * t) ^ 2 * ((m * t) ^ (k - 3) * (m * t)) := by
    have hk_eq : k = 2 + (k - 3) + 1 := by omega
    conv_lhs => rw [hk_eq]
    ring
  calc 2 ^ (k - 2) * (m * t) ^ k
      = (2 * m ^ 2 * t ^ 2) * ((2 * m * t) ^ (k - 3) * (m * t)) := by
          rw [hpow2, hpowmt, mul_pow]; ring
    _ ≤ (2 * m ^ 2 * t ^ 2) * (3 ^ (k - 3) * (validRainPaths c (k - 2)).card) :=
          Nat.mul_le_mul_left _ hpref
    _ = 3 ^ (k - 3) * (2 * m ^ 2 * t ^ 2 * (validRainPaths c (k - 2)).card) := by ring
    _ ≤ 3 ^ (k - 3) * (9 * (rainbowEmbeddings c (graphCycle k)).card) :=
          Nat.mul_le_mul_left _ hclose_sum
    _ = 9 * 3 ^ (k - 3) * (rainbowEmbeddings c (graphCycle k)).card := by ring

/-- **Elementary Cherry-Sum Positive Rainbow Density (`∀ k ≥ 3, ∀ m ≥ 3k`):**
Every cycle `C_k` (`k ≥ 3`) has positive rainbow density for ALL palette sizes `m ≥ 3k`
with explicit constant `ε = 1 / (36 * 3^(k - 3))` and threshold `t₀ = k`. -/
theorem hasPositiveRainbowDensityAt_Ck_ge_3k {k m : ℕ} (hk : 3 ≤ k) (hm : 3 * k ≤ m) :
    HasPositiveRainbowDensityAt (graphCycle k) m := by
  refine ⟨1 / (36 * (3 : ℝ) ^ (k - 3)), by positivity, k, fun t ht c => ?_⟩
  have hnat := card_rainbowEmbeddings_Ck_ge_3k_nat c rfl hk hm ht
  have hreal : (2 : ℝ) ^ (k - 2) * ((m : ℝ) * (t : ℝ)) ^ k ≤
      9 * (3 : ℝ) ^ (k - 3) * ((rainbowEmbeddings c (graphCycle k)).card : ℝ) := by
    exact_mod_cast hnat
  have hmt_ge1 : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by
    exact_mod_cast (by nlinarith : 1 ≤ m * t)
  have hn_le : ((m * t + 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * (t : ℝ)) := by
    push_cast; linarith
  have hnpow : ((m * t + 1 : ℕ) : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) * (t : ℝ)) ^ k := by
    calc ((m * t + 1 : ℕ) : ℝ) ^ k ≤ (2 * ((m : ℝ) * (t : ℝ))) ^ k :=
          pow_le_pow_left₀ (by positivity) hn_le k
      _ = (2 : ℝ) ^ k * ((m : ℝ) * (t : ℝ)) ^ k := by rw [mul_pow]
  have h2k : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ (k - 2) := by
    have : k = (k - 2) + 2 := by omega
    conv_lhs => rw [this, pow_add]
    ring
  have hden_pos : (0 : ℝ) < 36 * (3 : ℝ) ^ (k - 3) := by positivity
  rw [one_div_mul_eq_div, div_le_iff₀ hden_pos]
  calc ((m * t + 1 : ℕ) : ℝ) ^ k
      ≤ 4 * ((2 : ℝ) ^ (k - 2) * ((m : ℝ) * (t : ℝ)) ^ k) := by
          rw [h2k] at hnpow; linarith
    _ ≤ 4 * (9 * (3 : ℝ) ^ (k - 3) * ((rainbowEmbeddings c (graphCycle k)).card : ℝ)) := by
          gcongr
    _ = ((rainbowEmbeddings c (graphCycle k)).card : ℝ) * (36 * (3 : ℝ) ^ (k - 3)) := by ring

/-- **Positive Rainbow Density for ALL `k ≥ 4094` and ALL `m ≥ k + 3`:**
Combines `hasPositiveRainbowDensityAt_Ck_add_3_to_3k` (`[k + 3, 3k]`) with
`hasPositiveRainbowDensityAt_Ck_ge_3k` (`m > 3k`). -/
theorem hasPositiveRainbowDensityAt_Ck_ge_add_3 {k m : ℕ} (hk : 4094 ≤ k) (hm : k + 3 ≤ m) :
    HasPositiveRainbowDensityAt (graphCycle k) m := by
  by_cases h3 : m ≤ 3 * k
  · exact hasPositiveRainbowDensityAt_Ck_add_3_to_3k hk hm h3
  · exact hasPositiveRainbowDensityAt_Ck_ge_3k (by omega) (by omega)

/-- **End-to-End Exact Positive-Density Threshold (`m₀^+(C_{2^d - 2}) = 2^d + 1`, ALL `d ≥ 12`):**
Starting at `C_{4094}` (`d = 12`):
- At `m = 2^d = k + 2`: ZERO positive rainbow density (`SlackTwoZeroDensityBarriers`).
- For **ALL** `m ≥ 2^d + 1 = k + 3`: POSITIVE rainbow density (this module). -/
theorem cycle_exact_positive_density_threshold_all_m {d : ℕ} (hd : 12 ≤ d) :
    ¬ HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) (2 ^ d) ∧
    ∀ m : ℕ, 2 ^ d + 1 ≤ m → HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) m := by
  have hpow : 4096 ≤ 2 ^ d := by
    calc 4096 = 2 ^ 12 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  exact ⟨not_hasPositiveRainbowDensityAt_cycle_slack2 (by omega),
    fun _ hm => hasPositiveRainbowDensityAt_Ck_ge_add_3 (by omega) (by omega)⟩

end Erdos811.ConstantSlackCycles
