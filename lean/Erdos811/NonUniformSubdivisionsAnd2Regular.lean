import Erdos811.Core
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.SlackTwoZeroDensityBarriers
import Erdos811.ConstantSlackCycles
import Erdos811.ConstantSlackSubdivisions
import Erdos811.CycleJansonExtensions
import Erdos811.ConsumptionSubtractedAbel
import Erdos811.SlackEndToEnd
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Non-Uniform Constant-Slack Subdivisions, Constant-Per-Component Slack 2-Regular Graphs,
# and Universal Positive-Density 2-Core Peeling (`NonUniformSubdivisionsAnd2Regular.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, 0 `Real.rpow`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Three unified pillars lifting `ConstantSlackCycles.lean` and `ConstantSlackSubdivisions.lean`:

1. **Section 1 — Doubly-Stochastic Contraction & Variable-Size Disjoint-Slice Averaging:**
   - `mFrob2_projPi_mMul_ds_le`: `‖Π (P Q) Π‖_F² ≤ ‖Π P Π‖_F²` for doubly-stochastic `P, Q`.
   - `permSlice_avg_eq`: exact marginal averaging for variable-size disjoint contiguous slices
     under `Equiv.Perm (Fin m)`.
   - `catTuple`, `walkProd_catTuple`, `S_mat_mul_S_mat_eq_sum`.

2. **Section 2 (Pillar A) — Universal Non-Uniform Subdivisions `graphSubdivNonUnif`:**
   - `q_mul_ubF2_nonunif_lt_eighth`: `q * ubF2 m (min (L i) (m / q)) < 1 / 8` for ALL `q ≥ 2`,
     `12480 ≤ L i`, `120 * q * E ≤ (L i)^2`, `m ∈ [E + 2q, 3E]`.
   - `hasPositiveRainbowDensityAt_subdivNonUnif`: positive rainbow density across `[E + 2q, 3E]`.
   - `hasRainbow_subdivNonUnif_constant_slack`,
     `hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack`,
     `fc_hasRainbow_subdivNonUnif_constant_slack`: `m₀(F(L₁,…,L_q)) ≤ E + 2q` for ALL `m ≥ E + 2q`.
   - Concrete corollaries (+ `fc_*` bridges): unbalanced `Θ(L₁,L₂,L₃)` (`+6`),
     unbalanced `K₄`-subdivisions (`+12`), unbalanced `K₅`-subdivisions (`+20`).

3. **Section 3 (Pillar B) — Constant-Per-Component Slack `+3s` for 2-Regular Graphs:**
   - `s_sq_mul_ubF2_ubF1_lt_quarter`: `s² * ubF2 m (min k₁ (m/(2s))) * ubF1 m k₂ < 1 / 4`
     for ALL `s ≥ 2`, `3 ≤ ks i`, `2000 * s² * E² ≤ (ks i)³`, `m ∈ [E + 3s, 3E]`.
   - `hasPositiveRainbowDensityAt_disjointCycles_add_3s`: positive rainbow density on `[E + 3s, 3E]`.
   - `hasRainbow_disjointCycles_add_3s`,
     `hasBalancedRainbowPropertyAt_disjointCycles_add_3s`,
     `fc_hasRainbow_disjointCycles_add_3s`: `m₀(C_{k₀} ⊔ … ⊔ C_{k_{s-1}}) ≤ E + 3s` for ALL `m ≥ E + 3s`.
   - `disjointCycles_positive_density_window` & `twoCycles_equal_positive_density_window`:
     exact zero-density barrier at `m = 2^d` vs positive density on `[2^d - 2 + 3s, 3(2^d - 2)]`.

4. **Section 4 (Pillar C) — Universal 2-Core Pendant-Tree Lifting:**
   - `hasBalancedRainbowPropertyAt_of_peelsFrom` & `fc_hasRainbow_of_peelsFrom`.
   - `hasPositiveRainbowDensityAt_of_peelsFrom`: positive rainbow density lifts through `PeelsFrom`.
   - Zero-slack core corollaries for non-uniform subdivisions, 2-regular graphs, and unicyclic
     graphs with `≥ 3` spare edges (`hasPositiveRainbowDensity_of_core_cycle_ge_3_spare`).
-/

namespace Erdos811.NonUniformSubdivisionsAnd2Regular

open Finset SimpleGraph Erdos811 Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.SlackTwoZeroDensityBarriers
open Erdos811.ConstantSlackCycles Erdos811.ConstantSlackSubdivisions
open Erdos811.CycleJansonExt Erdos811.EndToEnd
open scoped BigOperators Classical

/-! ### Section 1: Doubly-Stochastic Contraction & Variable-Size Disjoint-Slice Averaging -/

/-- **Doubly-stochastic centered Frobenius contraction:**
`‖Π (P Q) Π‖_F² ≤ ‖Π P Π‖_F²` for all doubly-stochastic `P, Q`. -/
theorem mFrob2_projPi_mMul_ds_le {n : ℕ} (hn : 0 < n) {P Q : Mat n}
    (hP : IsDoublyStoch P) (hQ : IsDoublyStoch Q) :
    mFrob2 (mMul (projPi n) (mMul (mMul P Q) (projPi n))) ≤
    mFrob2 (mMul (projPi n) (mMul P (projPi n))) := by
  have heq : mMul (projPi n) (mMul (mMul P Q) (projPi n)) =
      mMul (mMul (projPi n) (mMul P (projPi n))) Q := by
    calc mMul (projPi n) (mMul (mMul P Q) (projPi n))
        = mMul (projPi n) (mMul P (mMul Q (projPi n))) := by simp only [mMul_assoc]
      _ = mMul (projPi n) (mMul P (mMul (projPi n) Q)) := by rw [mMul_ds_projPi hQ]
      _ = mMul (projPi n) (mMul (mMul P (projPi n)) Q) := by simp only [mMul_assoc]
      _ = mMul (mMul (projPi n) (mMul P (projPi n))) Q := by simp only [mMul_assoc]
  have _ := hn
  have _ := hP
  rw [heq]
  exact mFrob2_mMul_right_le_of_ds _ hQ

/-- Exact identity: for any doubly-stochastic matrix `P`, `‖Π P Π‖_F² = ∑_{u,v} (P u v - 1/n)²`. -/
private lemma mFrob2_projPi_ds_eq {n : ℕ} (hn : 0 < n) {P : Mat n} (hP : IsDoublyStoch P) :
    mFrob2 (mMul (projPi n) (mMul P (projPi n))) =
    ∑ u : Fin n, ∑ v : Fin n, (P u v - 1 / (n : ℝ)) ^ 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hentry : ∀ u v : Fin n, mMul (projPi n) (mMul P (projPi n)) u v = P u v - 1 / (n : ℝ) := by
    intro u v
    have hright : ∀ x : Fin n, mMul P (projPi n) x v = P x v - 1 / (n : ℝ) := fun x => by
      simp only [mMul, projPi]
      have : ∑ k : Fin n, P x k * ((if k = v then (1 : ℝ) else 0) - 1 / (n : ℝ)) =
          (∑ k : Fin n, P x k * (if k = v then (1 : ℝ) else 0)) -
          (1 / (n : ℝ)) * ∑ k : Fin n, P x k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, hP.row_sum x]; simp
    simp only [mMul, projPi]
    have h1 : ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) *
        ∑ k₁ : Fin n, P k k₁ * ((if k₁ = v then (1 : ℝ) else 0) - 1 / (n : ℝ)) =
        ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) * (P k v - 1 / (n : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by
        rw [show ∑ k₁, P k k₁ * ((if k₁ = v then (1 : ℝ) else 0) - 1 / (n : ℝ)) =
            mMul P (projPi n) k v from rfl, hright k]
    rw [h1]
    have h2 : ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) * (P k v - 1 / (n : ℝ)) =
        (∑ k : Fin n, (if u = k then (1 : ℝ) else 0) * (P k v - 1 / (n : ℝ))) -
        (1 / (n : ℝ)) * (∑ k : Fin n, P k v - ∑ _k : Fin n, (1 / (n : ℝ))) := by
      calc ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) * (P k v - 1 / (n : ℝ))
          = ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) * (P k v - 1 / (n : ℝ)) -
              (1 / (n : ℝ)) * (P k v - 1 / (n : ℝ))) := Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h2, hP.col_sum v]
    simp [hn_ne]
  simp only [mFrob2, hentry]

/-- Trace lower bound for products of doubly-stochastic matrices via Cauchy–Schwarz. -/
private lemma mTr_mMul_ds_ge_local {n : ℕ} (hn : 0 < n) {P Q : Mat n}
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

/-- Prefix offset for variable-size contiguous slices on `Fin s`. -/
def sliceOff {s : ℕ} (sz : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i), sz j

lemma sliceOff_add_le {s : ℕ} (sz : Fin s → ℕ) (i : Fin s) :
    sliceOff sz i + sz i ≤ ∑ j : Fin s, sz j := by
  rw [← Finset.add_sum_erase Finset.univ sz (mem_univ i), add_comm (sz i)]
  exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun j hj =>
    mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ _⟩) _

lemma sliceOff_mono_step {s : ℕ} (sz : Fin s → ℕ) {a b : Fin s} (hab : a < b) :
    sliceOff sz a + sz a ≤ sliceOff sz b := by
  have hsub : insert a (Finset.univ.filter (fun j : Fin s => j < a)) ⊆
      Finset.univ.filter (fun j : Fin s => j < b) := fun j hj => by
    rcases mem_insert.mp hj with rfl | hja
    · exact mem_filter.mpr ⟨mem_univ _, hab⟩
    · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hja).2 hab⟩
  calc sliceOff sz a + sz a
      = ∑ j ∈ insert a (Finset.univ.filter (fun j : Fin s => j < a)), sz j := by
          unfold sliceOff; rw [Finset.sum_insert (by simp), add_comm]
    _ ≤ sliceOff sz b := Finset.sum_le_sum_of_subset hsub

/-- Image of the `i`-th contiguous slice of size `sz i` under `π : Equiv.Perm (Fin m)`. -/
def permSlice {m s : ℕ} (sz : Fin s → ℕ) (hsum : ∑ j : Fin s, sz j ≤ m)
    (i : Fin s) (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin (sz i))).image fun j =>
    π ⟨sliceOff sz i + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _)
      ((sliceOff_add_le sz i).trans hsum)⟩

lemma card_permSlice {m s : ℕ} (sz : Fin s → ℕ) (hsum : ∑ j : Fin s, sz j ≤ m)
    (i : Fin s) (π : Equiv.Perm (Fin m)) :
    (permSlice sz hsum i π).card = sz i := by
  unfold permSlice
  rw [Finset.card_image_of_injective]
  · simp
  · intro j₁ j₂ h
    have hv := congrArg Fin.val (π.injective h)
    dsimp only at hv
    exact Fin.ext (by omega)

lemma disjoint_permSlice {m s : ℕ} (sz : Fin s → ℕ) (hsum : ∑ j : Fin s, sz j ≤ m)
    (π : Equiv.Perm (Fin m)) {i₁ i₂ : Fin s} (hne : i₁ ≠ i₂) :
    Disjoint (permSlice sz hsum i₁ π) (permSlice sz hsum i₂ π) := by
  rw [Finset.disjoint_left]; intro x hx1 hx2
  rcases mem_image.mp hx1 with ⟨j₁, _, rfl⟩
  rcases mem_image.mp hx2 with ⟨j₂, _, h2⟩
  have hv := congrArg Fin.val (π.injective h2); dsimp only at hv
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := sliceOff_mono_step sz hlt; have := j₁.isLt; omega
  · have := sliceOff_mono_step sz hgt; have := j₂.isLt; omega

/-- **Exact Marginal Permutation Averaging for Variable-Size Slices:** -/
theorem permSlice_avg_eq {m s : ℕ} (sz : Fin s → ℕ) (hsum : ∑ j : Fin s, sz j ≤ m)
    (i : Fin s) (f : Finset (Fin m) → ℝ) :
    (∑ π : Equiv.Perm (Fin m), f (permSlice sz hsum i π)) / (m.factorial : ℝ) =
    (∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard (sz i), f A) / (m.choose (sz i) : ℝ) := by
  let r := sz i
  have hr_le : r ≤ m := (le_trans (Nat.le_add_left _ _) (sliceOff_add_le sz i)).trans hsum
  let powR := (Finset.univ : Finset (Fin m)).powersetCard r
  have hfiber_eq : ∀ (A₁ A₂ : Finset (Fin m)), A₁ ∈ powR → A₂ ∈ powR →
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => permSlice sz hsum i π = A₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => permSlice sz hsum i π = A₂).card := by
    intro A₁ A₂ h1 h2
    have hc1 : A₁.card = r := (mem_powersetCard.mp h1).2
    have hc2 : A₂.card = r := (mem_powersetCard.mp h2).2
    have hcc : (Finset.univ \ A₁).card = (Finset.univ \ A₂).card := by
      have s1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₁)
      have s2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₂)
      omega
    let eIn := A₁.equivOfCardEq (hc1.trans hc2.symm)
    let eOut := (Finset.univ \ A₁).equivOfCardEq hcc
    let σ : Equiv.Perm (Fin m) := {
      toFun := fun x => if hx : x ∈ A₁ then (eIn ⟨x, hx⟩).1
                        else (eOut ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
      invFun := fun y => if hy : y ∈ A₂ then (eIn.symm ⟨y, hy⟩).1
                         else (eOut.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A₁
        · simp only [dif_pos hx, dif_pos (eIn ⟨x, hx⟩).2]
          exact congrArg Subtype.val (eIn.symm_apply_apply _)
        · have hy : (eOut ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 ∉ A₂ :=
            (mem_sdiff.mp (eOut ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2
          simp only [dif_neg hx, dif_neg hy]
          exact congrArg Subtype.val (eOut.symm_apply_apply _)
      right_inv := fun y => by
        by_cases hy : y ∈ A₂
        · simp only [dif_pos hy, dif_pos (eIn.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (eIn.apply_symm_apply _)
        · have hx : (eOut.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1 ∉ A₁ :=
            (mem_sdiff.mp (eOut.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).2).2
          simp only [dif_neg hy, dif_neg hx]
          exact congrArg Subtype.val (eOut.apply_symm_apply _)
    }
    have hσ_img : A₁.image σ = A₂ := by
      ext y; simp only [mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp only [σ, Equiv.coe_fn_mk, dif_pos hx]; exact (eIn ⟨x, hx⟩).2
      · intro hy; refine ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, ?_⟩
        simp only [σ, Equiv.coe_fn_mk, dif_pos (eIn.symm ⟨y, hy⟩).2]
        exact congrArg Subtype.val (eIn.apply_symm_apply _)
    refine Finset.card_bij (fun π _ => π.trans σ) ?_ ?_ ?_
    · intro π hπ; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have he : permSlice sz hsum i (π.trans σ) = (permSlice sz hsum i π).image σ := by
        simp only [permSlice, Finset.image_image]; rfl
      rw [he, (mem_filter.mp hπ).2, hσ_img]
    · intro π₁ _ π₂ _ heq; ext x; exact congrArg Fin.val (σ.injective (congrArg (fun p => p x) heq))
    · intro π' hπ'
      refine ⟨π'.trans σ.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext x; simp⟩
      have he : permSlice sz hsum i (π'.trans σ.symm) = (permSlice sz hsum i π').image σ.symm := by
        simp only [permSlice, Finset.image_image]; rfl
      rw [he, (mem_filter.mp hπ').2, ← hσ_img, Finset.image_image]
      simp
  have hpow_ne : powR.Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_pos hr_le)
  rcases hpow_ne with ⟨A0, hA0⟩
  let K := (Finset.univ.filter fun π : Equiv.Perm (Fin m) => permSlice sz hsum i π = A0).card
  have hpart : ∑ π : Equiv.Perm (Fin m), f (permSlice sz hsum i π) =
      ∑ A ∈ powR, (K : ℝ) * f A := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := permSlice sz hsum i) (t := powR)
      (fun π _ => mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permSlice sz hsum i π⟩)]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [Finset.sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2]]
    rw [Finset.sum_const, nsmul_eq_mul, hfiber_eq A A0 hA hA0]
  have hK_mul : (m.choose r : ℝ) * (K : ℝ) = (m.factorial : ℝ) := by
    have hcard : ∑ A ∈ powR,
        (Finset.univ.filter fun π : Equiv.Perm (Fin m) => permSlice sz hsum i π = A).card =
        m.factorial := by
      rw [← Finset.card_biUnion]
      · have : powR.biUnion
            (fun A => Finset.univ.filter fun π : Equiv.Perm (Fin m) => permSlice sz hsum i π = A) =
            Finset.univ := by
          ext π; simp only [mem_biUnion, mem_filter, mem_univ, true_and, iff_true]
          exact ⟨permSlice sz hsum i π,
            mem_powersetCard.mpr ⟨Finset.subset_univ _, card_permSlice sz hsum i π⟩, rfl⟩
        rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      · intro A₁ _ A₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro π h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [Finset.sum_congr rfl fun A hA => hfiber_eq A A0 hA hA0,
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul] at hcard
    exact_mod_cast hcard
  have hc_pos : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos hr_le
  have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hK_pos : (0 : ℝ) < (K : ℝ) := by nlinarith
  rw [hpart, ← Finset.mul_sum, ← hK_mul]
  dsimp only [powR, r] at hc_pos hK_mul ⊢
  field_simp [hK_pos.ne', hc_pos.ne']

/-- Exact cardinality of `ordTuples A a`. -/
private lemma card_ordTuples_eq {m a : ℕ} (A : Finset (Fin m)) (ha : a ≤ A.card) :
    (ordTuples A a).card = A.card.choose a * a.factorial := by
  have _ := ha
  have hdisj : (A.powersetCard a : Set (Finset (Fin m))).PairwiseDisjoint
      (fun B => ordTuples B a) := by
    intro B₁ h1 B₂ h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f hf1 hf2
    have hi1 : Finset.univ.image f = B₁ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun x _ => (mem_filter.mp hf1).2.2 x)
      (by rw [Finset.card_image_of_injective _ (mem_filter.mp hf1).2.1,
              Finset.card_univ, Fintype.card_fin, (mem_powersetCard.mp h1).2])
    have hi2 : Finset.univ.image f = B₂ := Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.mpr fun x _ => (mem_filter.mp hf2).2.2 x)
      (by rw [Finset.card_image_of_injective _ (mem_filter.mp hf2).2.1,
              Finset.card_univ, Fintype.card_fin, (mem_powersetCard.mp h2).2])
    exact hne (hi1.symm.trans hi2)
  have hun : (A.powersetCard a).biUnion (fun B => ordTuples B a) = ordTuples A a := by
    ext f; simp only [mem_biUnion, mem_powersetCard, ordTuples, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨_, ⟨hBA, _⟩, hinj, hmem⟩ => ⟨hinj, fun x => hBA (hmem x)⟩,
      fun ⟨hinj, hmem⟩ => ⟨Finset.univ.image f, ⟨Finset.image_subset_iff.mpr fun x _ => hmem x,
        by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
        hinj, fun x => mem_image_of_mem f (mem_univ x)⟩⟩
  rw [← hun, Finset.card_biUnion hdisj,
      Finset.sum_congr rfl fun B hB => card_ordTuples B (mem_powersetCard.mp hB).2,
      Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Concatenate two color tuples `g₁ : Fin a → Fin m` and `g₂ : Fin b → Fin m` into `Fin L → Fin m`. -/
def catTuple {m a b L : ℕ} (hab : a + b = L)
    (g₁ : Fin a → Fin m) (g₂ : Fin b → Fin m) : Fin L → Fin m :=
  fun s => if hs : s.val < a then g₁ ⟨s.val, hs⟩ else g₂ ⟨s.val - a, by omega⟩

lemma walkProd_catTuple {n m t a b L : ℕ} (c : BalancedColoring n m t) (hab : a + b = L)
    (g₁ : Fin a → Fin m) (g₂ : Fin b → Fin m) :
    walkProd c (catTuple hab g₁ g₂) = mMul (walkProd c g₁) (walkProd c g₂) := by
  subst hab
  exact walkProd_append c g₁ g₂

lemma catTuple_inj_of_disjoint {m a b L : ℕ} (hab : a + b = L)
    {A B : Finset (Fin m)} (hdisj : Disjoint A B)
    {g₁ : Fin a → Fin m} {g₂ : Fin b → Fin m}
    (hg₁ : g₁ ∈ ordTuples A a) (hg₂ : g₂ ∈ ordTuples B b) :
    Function.Injective (catTuple hab g₁ g₂) := by
  have hi₁ := (mem_filter.mp hg₁).2.1
  have hm₁ := (mem_filter.mp hg₁).2.2
  have hi₂ := (mem_filter.mp hg₂).2.1
  have hm₂ := (mem_filter.mp hg₂).2.2
  intro s₁ s₂ heq
  by_cases h1 : s₁.val < a <;> by_cases h2 : s₂.val < a
  · simp only [catTuple, dif_pos h1, dif_pos h2] at heq
    exact Fin.ext (by simpa using congrArg Fin.val (hi₁ heq))
  · exfalso
    simp only [catTuple, dif_pos h1, dif_neg h2] at heq
    exact Finset.disjoint_left.mp hdisj (hm₁ ⟨s₁.val, h1⟩) (heq ▸ hm₂ ⟨s₂.val - a, by omega⟩)
  · exfalso
    simp only [catTuple, dif_neg h1, dif_pos h2] at heq
    exact Finset.disjoint_left.mp hdisj (hm₁ ⟨s₂.val, h2⟩) (heq.symm ▸ hm₂ ⟨s₁.val - a, by omega⟩)
  · simp only [catTuple, dif_neg h1, dif_neg h2] at heq
    have := congrArg Fin.val (hi₂ heq); dsimp only at this; exact Fin.ext (by omega)

lemma catTuple_mem_union {m a b L : ℕ} (hab : a + b = L)
    {A B : Finset (Fin m)} {g₁ : Fin a → Fin m} {g₂ : Fin b → Fin m}
    (hg₁ : g₁ ∈ ordTuples A a) (hg₂ : g₂ ∈ ordTuples B b) (s : Fin L) :
    catTuple hab g₁ g₂ s ∈ A ∪ B := by
  unfold catTuple
  split_ifs with hs
  · exact mem_union_left _ ((mem_filter.mp hg₁).2.2 ⟨s.val, hs⟩)
  · exact mem_union_right _ ((mem_filter.mp hg₂).2.2 ⟨s.val - a, by omega⟩)

lemma catTuple_pair_inj {m a b L : ℕ} (hab : a + b = L)
    {g₁ g₁' : Fin a → Fin m} {g₂ g₂' : Fin b → Fin m}
    (heq : catTuple hab g₁ g₂ = catTuple hab g₁' g₂') :
    g₁ = g₁' ∧ g₂ = g₂' := by
  refine ⟨funext fun s => ?_, funext fun s => ?_⟩
  · have h := congrFun heq ⟨s.val, by omega⟩
    simpa [catTuple, s.isLt] using h
  · have h := congrFun heq ⟨a + s.val, by omega⟩
    have hn : ¬ (a + s.val < a) := by omega
    simp only [catTuple, dif_neg hn] at h
    exact (by simpa [Nat.add_sub_cancel_left] using h)

/-- Exact expansion of `S_mat c A a * S_mat c B b` (with `|B| = b`) over `ordTuples A a ×ˢ ordTuples B b`. -/
lemma S_mat_mul_S_mat_eq_sum {n m t a b : ℕ} (c : BalancedColoring n m t)
    (A B : Finset (Fin m)) (hB : B.card = b) :
    mMul (S_mat c A a) (S_mat c B b) =
    mSmul (1 / ((A.card.choose a * a.factorial * b.factorial : ℕ) : ℝ))
      (mSum (ordTuples A a ×ˢ ordTuples B b) fun p => mMul (walkProd c p.1) (walkProd c p.2)) := by
  rw [S_mat_eq_sum_ordTuples c A, S_mat_eq_sum_ordTuples c B, hB, Nat.choose_self, Nat.cast_one,
      one_mul, mSmul_mMul, mMul_mSmul]
  funext i j
  simp only [mSmul, mMul, mSum]
  have hden : (1 / ((A.card.choose a : ℝ) * (a.factorial : ℝ))) * (1 / (b.factorial : ℝ)) =
      1 / ((A.card.choose a * a.factorial * b.factorial : ℕ) : ℝ) := by
    push_cast; ring
  have hsum : ∑ k : Fin n, (∑ g₁ ∈ ordTuples A a, walkProd c g₁ i k) *
        (∑ g₂ ∈ ordTuples B b, walkProd c g₂ k j) =
      ∑ p ∈ ordTuples A a ×ˢ ordTuples B b,
        ∑ k : Fin n, walkProd c p.1 i k * walkProd c p.2 k j := by
    rw [Finset.sum_product]
    calc ∑ k : Fin n, (∑ g₁ ∈ ordTuples A a, walkProd c g₁ i k) *
            (∑ g₂ ∈ ordTuples B b, walkProd c g₂ k j)
        = ∑ k : Fin n, ∑ g₁ ∈ ordTuples A a, ∑ g₂ ∈ ordTuples B b,
            walkProd c g₁ i k * walkProd c g₂ k j :=
          Finset.sum_congr rfl fun k _ => by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g₁ _ => Finset.mul_sum _ _ _
      _ = ∑ g₁ ∈ ordTuples A a, ∑ k : Fin n, ∑ g₂ ∈ ordTuples B b,
            walkProd c g₁ i k * walkProd c g₂ k j := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hsum, ← mul_assoc, hden]

/-- Universal connected non-injective bound: fixing `φ a = φ b` (`a ≠ b`) and all edge colors
leaves at most `n * t^(V - 2)` homomorphisms of a connected `V`-vertex graph `H`. -/
private lemma card_nonInjective_connected_pair_le {n m t V : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin V)) [DecidableRel H.Adj]
    (hconn : ∀ x y : Fin V, Relation.ReflTransGen H.Adj x y)
    (colE : Fin V → Fin V → Fin m)
    {a b : Fin V} (hab : a ≠ b) :
    (Finset.univ.filter fun φ : Fin V → Fin n =>
      φ a = φ b ∧ ∀ u w : Fin V, H.Adj u w → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colE u w).card ≤
    n * t ^ (V - 2) := by
  let GoodSub (S : Finset (Fin V)) (ha : a ∈ S) (hb : b ∈ S) :=
    Finset.univ.filter fun φ : S → Fin n =>
      φ ⟨a, ha⟩ = φ ⟨b, hb⟩ ∧
      ∀ (u w : S), H.Adj u.1 w.1 → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colE u.1 w.1
  have hgrow_step : ∀ (S : Finset (Fin V)) (ha : a ∈ S) (hb : b ∈ S) (u w : Fin V)
      (hu : u ∈ S) (hw : w ∉ S) (hadj : H.Adj u w),
      (GoodSub (insert w S) (mem_insert_of_mem ha) (mem_insert_of_mem hb)).card ≤
      (GoodSub S ha hb).card * t := by
    intro S ha hb u w hu hw hadj
    let colNbr (x : Fin n) : Finset (Fin n) :=
      Finset.univ.filter fun y => y ≠ x ∧ c.color x y = colE u w
    let Sig := (GoodSub S ha hb).sigma fun φ => colNbr (φ ⟨u, hu⟩)
    have hle : (GoodSub (insert w S) (mem_insert_of_mem ha) (mem_insert_of_mem hb)).card ≤
        Sig.card :=
      Finset.card_le_card_of_injOn
        (fun ψ => ⟨fun x => ψ ⟨x.1, mem_insert_of_mem x.2⟩, ψ ⟨w, mem_insert_self w S⟩⟩)
        (fun ψ hψ => by
          rcases (mem_filter.mp hψ).2 with ⟨heqab, hcol⟩
          have hsub_ok : (fun x : S => ψ ⟨x.1, mem_insert_of_mem x.2⟩) ∈ GoodSub S ha hb :=
            mem_filter.mpr ⟨mem_univ _, heqab, fun x y hxy =>
              hcol ⟨x.1, mem_insert_of_mem x.2⟩ ⟨y.1, mem_insert_of_mem y.2⟩ hxy⟩
          have huw := hcol ⟨u, mem_insert_of_mem hu⟩ ⟨w, mem_insert_self w S⟩ hadj
          exact mem_sigma.mpr ⟨hsub_ok, mem_filter.mpr ⟨mem_univ _, huw.1.symm, huw.2⟩⟩)
        (fun ψ₁ _ ψ₂ _ heq => by
          have h1 := congrArg Sigma.fst heq
          have h2 := eq_of_heq (Sigma.mk.inj heq).2
          funext ⟨x, hx⟩
          rcases mem_insert.mp hx with rfl | hxS
          · exact h2
          · exact congrFun h1 ⟨x, hxS⟩)
    refine hle.trans (le_of_eq ?_)
    rw [Finset.card_sigma]
    have hcn : ∀ φ : S → Fin n, (colNbr (φ ⟨u, hu⟩)).card = t := fun φ => c.deg_eq _ _
    simp_rw [hcn, Finset.sum_const, smul_eq_mul]
  have hrec : ∀ (rem : ℕ) (S : Finset (Fin V)) (ha : a ∈ S) (hb : b ∈ S),
      V - S.card = rem →
      (GoodSub Finset.univ (mem_univ a) (mem_univ b)).card ≤
      (GoodSub S ha hb).card * t ^ rem := by
    intro rem
    induction rem with
    | zero =>
      intro S ha hb hrem
      have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle := Finset.card_le_univ S
        have hab_le : 2 ≤ S.card := by
          have : ({a, b} : Finset (Fin V)) ⊆ S := fun x hx => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          exact (Finset.card_pair hab).symm.trans_le (Finset.card_le_card this)
        have := Fintype.card_fin V; omega)
      subst hSU; simp
    | succ d ih =>
      intro S ha hb hrem
      have hne_u : ∃ y : Fin V, y ∉ S := by
        by_contra h; push Not at h
        have : S = Finset.univ := Finset.eq_univ_iff_forall.mpr h
        rw [this, Finset.card_univ, Fintype.card_fin] at hrem; omega
      rcases hne_u with ⟨y, hy⟩
      have hex_edge : ∃ u w : Fin V, u ∈ S ∧ w ∉ S ∧ H.Adj u w := by
        have hpath := hconn a y
        have : ∀ z : Fin V, Relation.ReflTransGen H.Adj a z → z ∉ S →
            ∃ u w : Fin V, u ∈ S ∧ w ∉ S ∧ H.Adj u w := fun z hz => by
          induction hz with
          | refl => intro h; exact (h ha).elim
          | @tail p q _ hpq ihp =>
            intro hq; by_cases hp : p ∈ S
            · exact ⟨p, q, hp, hq, hpq⟩
            · exact ihp hp
        exact this y hpath hy
      rcases hex_edge with ⟨u, w, hu, hw, hadj⟩
      have hcard' : V - (insert w S).card = d := by rw [Finset.card_insert_of_notMem hw]; omega
      have h1 := ih (insert w S) (mem_insert_of_mem ha) (mem_insert_of_mem hb) hcard'
      have h2 := hgrow_step S ha hb u w hu hw hadj
      calc _ ≤ (GoodSub (insert w S) _ _).card * t ^ d := h1
        _ ≤ ((GoodSub S ha hb).card * t) * t ^ d := Nat.mul_le_mul_right _ h2
        _ = (GoodSub S ha hb).card * t ^ (d + 1) := by ring
  let S0 : Finset (Fin V) := {a, b}
  have hS0_c : S0.card = 2 := Finset.card_pair hab
  have ha0 : a ∈ S0 := mem_insert_self _ _
  have hb0 : b ∈ S0 := mem_insert_of_mem (mem_singleton_self _)
  have hS0_le : (GoodSub S0 ha0 hb0).card ≤ n := by
    refine (Finset.card_le_card_of_injOn (fun φ => φ ⟨a, ha0⟩) (fun _ _ => mem_univ _) ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin])
    intro φ₁ h₁ φ₂ h₂ heq
    funext ⟨x, hx⟩
    simp only [S0, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact heq
    · exact (mem_filter.mp h₁).2.1.symm.trans (heq.trans (mem_filter.mp h₂).2.1)
  have hbij : (Finset.univ.filter fun φ : Fin V → Fin n =>
      φ a = φ b ∧ ∀ u w : Fin V, H.Adj u w → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colE u w).card =
      (GoodSub Finset.univ (mem_univ a) (mem_univ b)).card :=
    Finset.card_bij (fun φ _ x => φ x.1)
      (fun φ hφ => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hφ).2.1,
        fun u w h => (mem_filter.mp hφ).2.2 u.1 w.1 h⟩)
      (fun _ _ _ _ h => funext fun x => congrFun h ⟨x, mem_univ x⟩)
      (fun ψ hψ => ⟨fun x => ψ ⟨x, mem_univ x⟩, mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hψ).2.1,
         fun u w h => (mem_filter.mp hψ).2.2 ⟨u, mem_univ u⟩ ⟨w, mem_univ w⟩ h⟩,
        rfl⟩)
  rw [hbij]
  exact (hrec (V - 2) S0 ha0 hb0 (by omega)).trans (Nat.mul_le_mul_right _ hS0_le)

/-! ### Section 2 (Pillar A): Universal Non-Uniform Subdivisions `graphSubdivNonUnif` -/

/-- Prefix offset for internal vertices along path `i : Fin q`. -/
def intOff {q : ℕ} (L : Fin q → ℕ) (i : Fin q) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin q => j < i), (L j - 1)

/-- Total count of internal vertices `∑ i, (L i - 1)`. -/
def intTot {q : ℕ} (L : Fin q → ℕ) : ℕ :=
  ∑ j : Fin q, (L j - 1)

lemma intTot_add_q {q : ℕ} (L : Fin q → ℕ) (hL : ∀ i, 1 ≤ L i) :
    intTot L + q = ∑ i : Fin q, L i := by
  unfold intTot
  have h1 : (∑ i : Fin q, (L i - 1)) + ∑ _i : Fin q, 1 = ∑ i : Fin q, L i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hL i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin] using h1

lemma intOff_add_le {q : ℕ} (L : Fin q → ℕ) (i : Fin q) :
    intOff L i + (L i - 1) ≤ intTot L :=
  sliceOff_add_le (fun j => L j - 1) i

lemma intOff_mono_step {q : ℕ} (L : Fin q → ℕ) {a b : Fin q} (hab : a < b) :
    intOff L a + (L a - 1) ≤ intOff L b :=
  sliceOff_mono_step (fun j => L j - 1) hab

lemma intOff_unique_block {q : ℕ} (L : Fin q → ℕ) (hq : 0 < q)
    (off : ℕ) (hoff : off < intTot L) :
    ∃! i : Fin q, intOff L i ≤ off ∧ off < intOff L i + (L i - 1) := by
  have hex : ∃ i : Fin q, intOff L i ≤ off ∧ off < intOff L i + (L i - 1) := by
    let S := Finset.univ.filter fun i : Fin q => intOff L i ≤ off
    have hSne : S.Nonempty := ⟨⟨0, hq⟩, mem_filter.mpr ⟨mem_univ _, by
      have h0 : intOff L ⟨0, hq⟩ = 0 := by
        unfold intOff
        have : Finset.univ.filter (fun j : Fin q => j < ⟨0, hq⟩) = ∅ := by
          ext j; simp [Fin.lt_def]
        rw [this, Finset.sum_empty]
      rw [h0]; exact Nat.zero_le _⟩⟩
    let i := S.max' hSne
    refine ⟨i, (mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlast : i.val + 1 = q
    · have htot_eq : intOff L i + (L i - 1) = intTot L := by
        have hf : Finset.univ.filter (fun j : Fin q => j < i) = Finset.univ.erase i := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
          exact ⟨fun h => ⟨ne_of_lt h, trivial⟩, fun ⟨hne, _⟩ => Fin.lt_def.mpr (by
            have := j.isLt; have : j.val ≠ i.val := fun e => hne (Fin.ext e); omega)⟩
        unfold intOff intTot
        rw [hf, add_comm, Finset.add_sum_erase Finset.univ (fun j => L j - 1) (mem_univ i)]
      omega
    · let i1 : Fin q := ⟨i.val + 1, by omega⟩
      have hstep : intOff L i1 = intOff L i + (L i - 1) := by
        have hf : Finset.univ.filter (fun j : Fin q => j < i1) =
            insert i (Finset.univ.filter (fun j : Fin q => j < i)) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h; by_cases he : j = i
            · exact Or.inl he
            · exact Or.inr (Fin.lt_def.mpr (by
                have : j.val < i.val + 1 := h
                have : j.val ≠ i.val := fun e => he (Fin.ext e); omega))
          · rintro (rfl | h)
            · exact Fin.lt_def.mpr (by dsimp [i1]; omega)
            · exact Fin.lt_def.mpr (by have : j.val < i.val := h; dsimp [i1]; omega)
        unfold intOff; rw [hf, Finset.sum_insert (by simp), add_comm]
      have hle := Finset.le_max' S i1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      have : i1.val ≤ i.val := hle; dsimp [i1] at this; omega
  rcases hex with ⟨i, h1, h2⟩
  refine ⟨i, ⟨h1, h2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := intOff_mono_step L hlt; omega
  · have := intOff_mono_step L hgt; omega

/-- Vertex map for the non-uniform subdivision `F(L₀, …, L_{q-1})`. -/
def subdivNonUnifVertex (v₀ q : ℕ) (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (i : Fin q) (j : Fin (L i + 1)) : Fin (v₀ + intTot L) :=
  if h0 : j.val = 0 then ⟨(ep i).1.val, by omega⟩
  else if hL : j.val = L i then ⟨(ep i).2.val, by omega⟩
  else ⟨v₀ + intOff L i + (j.val - 1), by
    have hj : j.val - 1 < L i - 1 := by omega
    have hle := intOff_add_le L i
    omega⟩

lemma subdivNonUnifVertex_zero (v₀ q : ℕ) (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (i : Fin q) :
    (subdivNonUnifVertex v₀ q L ep i ⟨0, by omega⟩).val = (ep i).1.val := by
  simp [subdivNonUnifVertex]

lemma subdivNonUnifVertex_last (v₀ q : ℕ) (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (i : Fin q) (hL : 1 ≤ L i) :
    (subdivNonUnifVertex v₀ q L ep i ⟨L i, by omega⟩).val = (ep i).2.val := by
  simp [subdivNonUnifVertex, show L i ≠ 0 by omega]

lemma subdivNonUnifVertex_internal_val (v₀ q : ℕ) (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀) (i : Fin q) (j : Fin (L i + 1))
    (h0 : 0 < j.val) (hL : j.val < L i) :
    (subdivNonUnifVertex v₀ q L ep i j).val = v₀ + intOff L i + (j.val - 1) := by
  simp [subdivNonUnifVertex, show j.val ≠ 0 by omega, show j.val ≠ L i by omega]

lemma subdivNonUnifVertex_internal_inj {v₀ q : ℕ} (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀)
    {i₁ i₂ : Fin q} {j₁ : Fin (L i₁ + 1)} {j₂ : Fin (L i₂ + 1)}
    (h10 : 0 < j₁.val) (h1L : j₁.val < L i₁)
    (h20 : 0 < j₂.val) (h2L : j₂.val < L i₂)
    (heq : subdivNonUnifVertex v₀ q L ep i₁ j₁ = subdivNonUnifVertex v₀ q L ep i₂ j₂) :
    i₁ = i₂ ∧ j₁.val = j₂.val := by
  have hv := congrArg Fin.val heq
  rw [subdivNonUnifVertex_internal_val v₀ q L ep i₁ j₁ h10 h1L,
      subdivNonUnifVertex_internal_val v₀ q L ep i₂ j₂ h20 h2L] at hv
  have hi : i₁ = i₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := intOff_mono_step L hlt; omega
    · have := intOff_mono_step L hgt; omega
  subst hi
  exact ⟨rfl, by omega⟩

lemma subdivNonUnifVertex_step_ne {v₀ q : ℕ} (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hL : ∀ i, 2 ≤ L i) (i : Fin q) (s : Fin (L i)) :
    subdivNonUnifVertex v₀ q L ep i s.castSucc ≠ subdivNonUnifVertex v₀ q L ep i s.succ := by
  intro heq
  have hv := congrArg Fin.val heq
  have hLi := hL i
  by_cases h0 : s.val = 0
  · have h1 := subdivNonUnifVertex_zero v₀ q L ep i
    have h2 := subdivNonUnifVertex_internal_val v₀ q L ep i s.succ (by simp) (by simp; omega)
    have hs : s.castSucc = ⟨0, by omega⟩ := Fin.ext h0
    rw [hs] at hv; rw [h1, h2] at hv; have := (ep i).1.isLt; omega
  · by_cases hlast : s.val + 1 = L i
    · have h1 := subdivNonUnifVertex_internal_val v₀ q L ep i s.castSucc (by simp; omega) (by simp)
      have h2 := subdivNonUnifVertex_last v₀ q L ep i (by omega)
      have hs : s.succ = ⟨L i, by omega⟩ := Fin.ext (by simp [hlast])
      rw [hs] at hv; rw [h1, h2] at hv; have := (ep i).2.isLt; omega
    · have h1 := subdivNonUnifVertex_internal_val v₀ q L ep i s.castSucc (by simp; omega) (by simp)
      have h2 := subdivNonUnifVertex_internal_val v₀ q L ep i s.succ (by simp) (by simp; omega)
      rw [h1, h2] at hv; simp at hv; omega

/-- **Non-Uniform Subdivision Graph `F(L₀, …, L_{q-1})`** on `Fin (v₀ + intTot L)`. -/
def graphSubdivNonUnif (v₀ q : ℕ) (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hL : ∀ i, 2 ≤ L i) : SimpleGraph (Fin (v₀ + intTot L)) where
  Adj x y := ∃ (i : Fin q) (s : Fin (L i)),
    s(x, y) = s(subdivNonUnifVertex v₀ q L ep i s.castSucc,
                subdivNonUnifVertex v₀ q L ep i s.succ)
  symm := ⟨fun _ _ ⟨i, s, h⟩ => ⟨i, s, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨i, s, h⟩ => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact subdivNonUnifVertex_step_ne L ep hL i s (h1.symm.trans h2)
    · exact subdivNonUnifVertex_step_ne L ep hL i s (h2.symm.trans h1)⟩

instance instDecidableRelGraphSubdivNonUnif (v₀ q : ℕ) (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀) (hL : ∀ i, 2 ≤ L i) :
    DecidableRel (graphSubdivNonUnif v₀ q L ep hL).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ (i : Fin q) (s : Fin (L i)),
    s(x, y) = s(subdivNonUnifVertex v₀ q L ep i s.castSucc,
                subdivNonUnifVertex v₀ q L ep i s.succ)))

private lemma subdivNonUnif_edge_inj {v₀ q : ℕ} (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hL : ∀ i, 2 ≤ L i) (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    {i₁ i₂ : Fin q} {s₁ : Fin (L i₁)} {s₂ : Fin (L i₂)}
    (heq : s(subdivNonUnifVertex v₀ q L ep i₁ s₁.castSucc,
             subdivNonUnifVertex v₀ q L ep i₁ s₁.succ) =
           s(subdivNonUnifVertex v₀ q L ep i₂ s₂.castSucc,
             subdivNonUnifVertex v₀ q L ep i₂ s₂.succ)) :
    i₁ = i₂ ∧ s₁.val = s₂.val := by
  have hbr_lt : ∀ (i : Fin q) (j : Fin (L i + 1)), j.val = 0 ∨ j.val = L i →
      (subdivNonUnifVertex v₀ q L ep i j).val < v₀ := fun i j hj => by
    have hLi := hL i
    rcases hj with h0 | hlast
    · have : j = ⟨0, by omega⟩ := Fin.ext h0
      rw [this, subdivNonUnifVertex_zero]; exact (ep i).1.isLt
    · have : j = ⟨L i, by omega⟩ := Fin.ext hlast
      rw [this, subdivNonUnifVertex_last v₀ q L ep i (by omega)]; exact (ep i).2.isLt
  have hmatch_int : ∀ (a b : Fin q) (j₁ : Fin (L a + 1)) (j₂ : Fin (L b + 1)),
      0 < j₁.val → j₁.val < L a →
      subdivNonUnifVertex v₀ q L ep a j₁ = subdivNonUnifVertex v₀ q L ep b j₂ →
      a = b ∧ j₁.val = j₂.val := fun a b j₁ j₂ h0 hlt he => by
    by_cases h20 : j₂.val = 0
    · have hv := congrArg Fin.val he
      have := hbr_lt b j₂ (Or.inl h20)
      rw [subdivNonUnifVertex_internal_val v₀ q L ep a j₁ h0 hlt] at hv; omega
    · by_cases h2L : j₂.val = L b
      · have hv := congrArg Fin.val he
        have := hbr_lt b j₂ (Or.inr h2L)
        rw [subdivNonUnifVertex_internal_val v₀ q L ep a j₁ h0 hlt] at hv; omega
      · exact subdivNonUnifVertex_internal_inj L ep h0 hlt (by omega) (by omega) he
  have hLi1 := hL i₁
  have hLi2 := hL i₂
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · by_cases h0 : s₁.val = 0
    · have hm := hmatch_int i₁ i₂ s₁.succ s₂.succ (by simp) (by simp; omega) hb
      exact ⟨hm.1, by simp at hm; omega⟩
    · have hm := hmatch_int i₁ i₂ s₁.castSucc s₂.castSucc (by simp; omega) (by simp) ha
      exact ⟨hm.1, by simp at hm; omega⟩
  · by_cases h0 : s₁.val = 0
    · have hm := hmatch_int i₁ i₂ s₁.succ s₂.castSucc (by simp) (by simp; omega) hb
      have hv := congrArg Fin.val ha
      by_cases h2L : s₂.val + 1 = L i₂
      · have h1z : s₁.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [h0])
        have h2l : s₂.succ = ⟨L i₂, by omega⟩ := Fin.ext (by simp [h2L])
        rw [h1z, h2l, subdivNonUnifVertex_zero,
            subdivNonUnifVertex_last v₀ q L ep i₂ (by omega), ← hm.1] at hv
        exact (hloopless i₁ (Fin.ext hv)).elim
      · have hb1 := hbr_lt i₁ s₁.castSucc (Or.inl (by simp [h0]))
        rw [subdivNonUnifVertex_internal_val v₀ q L ep i₂ s₂.succ (by simp) (by simp; omega)] at hv
        omega
    · by_cases h1L : s₁.val + 1 = L i₁
      · have hm := hmatch_int i₁ i₂ s₁.castSucc s₂.succ (by simp; omega) (by simp) ha
        have hv := congrArg Fin.val hb
        by_cases h20 : s₂.val = 0
        · have h1l : s₁.succ = ⟨L i₁, by omega⟩ := Fin.ext (by simp [h1L])
          have h2z : s₂.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [h20])
          rw [h1l, h2z, subdivNonUnifVertex_last v₀ q L ep i₁ (by omega),
              subdivNonUnifVertex_zero, ← hm.1] at hv
          exact (hloopless i₁ (Fin.ext hv.symm)).elim
        · have hb1 := hbr_lt i₁ s₁.succ (Or.inr (by simp [h1L]))
          rw [subdivNonUnifVertex_internal_val v₀ q L ep i₂ s₂.castSucc (by simp; omega) (by simp)] at hv
          omega
      · have hm1 := hmatch_int i₁ i₂ s₁.castSucc s₂.succ (by simp; omega) (by simp) ha
        have hm2 := hmatch_int i₁ i₂ s₁.succ s₂.castSucc (by simp) (by simp; omega) hb
        simp at hm1 hm2; omega

/-- Exact edge count: `e(graphSubdivNonUnif v₀ q L ep hL) = ∑ i, L i`. -/
lemma graphSubdivNonUnif_edgeFinset_card {v₀ q : ℕ} (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀) (hL : ∀ i, 2 ≤ L i)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2) :
    (graphSubdivNonUnif v₀ q L ep hL).edgeFinset.card = ∑ i : Fin q, L i := by
  let idxSet : Finset (Σ i : Fin q, Fin (L i)) := Finset.univ.sigma fun _ => Finset.univ
  have heq : (graphSubdivNonUnif v₀ q L ep hL).edgeFinset =
      idxSet.image fun p =>
        s(subdivNonUnifVertex v₀ q L ep p.1 p.2.castSucc,
          subdivNonUnifVertex v₀ q L ep p.1 p.2.succ) := by
    ext ed; refine Sym2.ind (fun x y => ?_) ed
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [mem_image, idxSet, mem_sigma, mem_univ, true_and, Sigma.exists]
    exact ⟨fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩, fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [idxSet]
  · rintro ⟨i₁, s₁⟩ _ ⟨i₂, s₂⟩ _ h
    rcases subdivNonUnif_edge_inj L ep hL hloopless h with ⟨hi, hs⟩
    subst hi
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hs))

/-- Every vertex of `graphSubdivNonUnif` has back-degree `≤ 2` in the branch-first ordering. -/
lemma graphSubdivNonUnif_backDeg_le_two {v₀ q : ℕ} (hq : 0 < q) (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀) (hL : ∀ i, 2 ≤ L i)
    (x : Fin (v₀ + intTot L)) :
    Erdos811.LinearDegeneracy.backDeg (graphSubdivNonUnif v₀ q L ep hL) x ≤ 2 := by
  by_cases hbr : x.val < v₀
  · have hzero : Erdos811.LinearDegeneracy.backDeg (graphSubdivNonUnif v₀ q L ep hL) x = 0 := by
      unfold Erdos811.LinearDegeneracy.backDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ ⟨hyx, i, s, hs⟩
      have hLi := hL i
      have h1_lt : y.val < v₀ := by omega
      have hbr_edge : ∀ (j : Fin (L i + 1)), 0 < j.val → j.val < L i →
          v₀ ≤ (subdivNonUnifVertex v₀ q L ep i j).val := fun j h0 hlt => by
        rw [subdivNonUnifVertex_internal_val v₀ q L ep i j h0 hlt]; omega
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases h0 : s.val = 0
        · have := hbr_edge s.succ (by simp) (by simp; omega); rw [← hb] at this; omega
        · have := hbr_edge s.castSucc (by simp; omega) (by simp); rw [← ha] at this; omega
      · by_cases h0 : s.val = 0
        · have := hbr_edge s.succ (by simp) (by simp; omega); rw [← ha] at this; omega
        · have := hbr_edge s.castSucc (by simp; omega) (by simp); rw [← hb] at this; omega
    omega
  · have hoff : x.val - v₀ < intTot L := by omega
    rcases (intOff_unique_block L hq (x.val - v₀) hoff).exists with ⟨i₀, hi1, hi2⟩
    have hLi0 := hL i₀
    let j₀ : Fin (L i₀ + 1) := ⟨x.val - v₀ - intOff L i₀ + 1, by omega⟩
    have hj0_pos : 0 < j₀.val := by dsimp [j₀]; omega
    have hj0_lt : j₀.val < L i₀ := by dsimp [j₀]; omega
    have hx_eq : subdivNonUnifVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
      rw [subdivNonUnifVertex_internal_val v₀ q L ep i₀ j₀ hj0_pos hj0_lt]
      dsimp [j₀]; omega)
    let p_prev : Fin (v₀ + intTot L) := subdivNonUnifVertex v₀ q L ep i₀ ⟨j₀.val - 1, by omega⟩
    let p_next : Fin (v₀ + intTot L) := subdivNonUnifVertex v₀ q L ep i₀ ⟨j₀.val + 1, by omega⟩
    have hsub : (graphSubdivNonUnif v₀ q L ep hL).neighborFinset x ⊆ {p_prev, p_next} := by
      intro y hy
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with ⟨i, s, hs⟩
      have hLi := hL i
      rw [mem_insert, mem_singleton]
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h0 : 0 < s.val := by
          by_contra hz; push Not at hz
          have hs0 : s.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
          have := subdivNonUnifVertex_zero v₀ q L ep i
          rw [hs0] at ha; rw [← ha] at this; have := (ep i).1.isLt; omega
        have hm := subdivNonUnifVertex_internal_inj L ep (by simp; omega) (by simp) hj0_pos hj0_lt
          (ha.symm.trans hx_eq.symm)
        rcases hm with ⟨rfl, hj⟩
        refine Or.inr ?_; dsimp only [p_next]; rw [hb]; congr 1; apply Fin.ext
        simp at hj ⊢; omega
      · have hlt : s.val + 1 < L i := by
          by_contra hz; push Not at hz
          have hsL : s.succ = ⟨L i, by omega⟩ := Fin.ext (by simp; omega)
          have := subdivNonUnifVertex_last v₀ q L ep i (by omega)
          rw [hsL] at ha; rw [← ha] at this; have := (ep i).2.isLt; omega
        have hm := subdivNonUnifVertex_internal_inj L ep (by simp) (by simp; omega) hj0_pos hj0_lt
          (ha.symm.trans hx_eq.symm)
        rcases hm with ⟨rfl, hj⟩
        refine Or.inl ?_; dsimp only [p_prev]; rw [hb]; congr 1; apply Fin.ext
        simp at hj ⊢; omega
    calc Erdos811.LinearDegeneracy.backDeg (graphSubdivNonUnif v₀ q L ep hL) x
        ≤ ((graphSubdivNonUnif v₀ q L ep hL).neighborFinset x).card :=
          Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (mem_filter.mp hy).2.2.symm
      _ ≤ ({p_prev, p_next} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

lemma graphSubdivNonUnif_connected_of_base {v₀ q : ℕ} (hq : 0 < q) (L : Fin q → ℕ)
    (ep : Fin q → Fin v₀ × Fin v₀) (hL : ∀ i, 2 ≤ L i)
    (hconn : BaseConnected v₀ q ep) :
    ∀ x y : Fin (v₀ + intTot L),
      Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj x y := by
  have hpath_fwd : ∀ (i : Fin q) (a b : Fin (L i + 1)), a.val ≤ b.val →
      Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj
        (subdivNonUnifVertex v₀ q L ep i a) (subdivNonUnifVertex v₀ q L ep i b) := by
    intro i a b hab
    induction hdiff : b.val - a.val generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact Relation.ReflTransGen.refl
    | succ d ih =>
      let prev : Fin (L i + 1) := ⟨b.val - 1, by omega⟩
      have hstep : (graphSubdivNonUnif v₀ q L ep hL).Adj
          (subdivNonUnifVertex v₀ q L ep i prev) (subdivNonUnifVertex v₀ q L ep i b) :=
        ⟨i, ⟨b.val - 1, by omega⟩, by
          have h1 : (⟨b.val - 1, by omega⟩ : Fin (L i)).castSucc = prev := Fin.ext rfl
          have h2 : (⟨b.val - 1, by omega⟩ : Fin (L i)).succ = b := Fin.ext (by simp; omega)
          rw [h1, h2]⟩
      exact Relation.ReflTransGen.tail (ih prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)) hstep
  have hsym_rtg : ∀ {u w}, Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj u w →
      Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj w u := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih
  have hto_base : ∀ x : Fin (v₀ + intTot L),
      ∃ a : Fin v₀, Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj
        x ⟨a.val, by omega⟩ := by
    intro x
    by_cases hbr : x.val < v₀
    · exact ⟨⟨x.val, hbr⟩, Relation.ReflTransGen.refl⟩
    · rcases (intOff_unique_block L hq (x.val - v₀) (by omega)).exists with ⟨i₀, hi1, hi2⟩
      have hLi0 := hL i₀
      let j₀ : Fin (L i₀ + 1) := ⟨x.val - v₀ - intOff L i₀ + 1, by omega⟩
      have hx_eq : subdivNonUnifVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
        rw [subdivNonUnifVertex_internal_val v₀ q L ep i₀ j₀ (by dsimp [j₀]; omega)
          (by dsimp [j₀]; omega)]
        dsimp [j₀]; omega)
      have hz_eq : subdivNonUnifVertex v₀ q L ep i₀ ⟨0, by omega⟩ = ⟨(ep i₀).1.val, by omega⟩ :=
        Fin.ext (subdivNonUnifVertex_zero v₀ q L ep i₀)
      refine ⟨(ep i₀).1, ?_⟩
      rw [← hx_eq, ← hz_eq]
      exact hsym_rtg (hpath_fwd i₀ ⟨0, by omega⟩ j₀ (by change 0 ≤ _; omega))
  have hbase_rtg : ∀ a b : Fin v₀,
      Relation.ReflTransGen (graphSubdivNonUnif v₀ q L ep hL).Adj
        ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
    intro a b
    induction hconn a b with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w _ hedge ih =>
      rcases hedge with ⟨i, hi | hi⟩
      · have hLi := hL i
        have h0 : subdivNonUnifVertex v₀ q L ep i ⟨0, by omega⟩ = ⟨u.val, by omega⟩ :=
          Fin.ext (by rw [subdivNonUnifVertex_zero, hi])
        have h1 : subdivNonUnifVertex v₀ q L ep i ⟨L i, by omega⟩ = ⟨w.val, by omega⟩ :=
          Fin.ext (by rw [subdivNonUnifVertex_last v₀ q L ep i (by omega), hi])
        exact ih.trans (by
          rw [← h0, ← h1]
          exact hpath_fwd i ⟨0, by omega⟩ ⟨L i, by omega⟩ (by change 0 ≤ L i; omega))
      · have hLi := hL i
        have h0 : subdivNonUnifVertex v₀ q L ep i ⟨0, by omega⟩ = ⟨w.val, by omega⟩ :=
          Fin.ext (by rw [subdivNonUnifVertex_zero, hi])
        have h1 : subdivNonUnifVertex v₀ q L ep i ⟨L i, by omega⟩ = ⟨u.val, by omega⟩ :=
          Fin.ext (by rw [subdivNonUnifVertex_last v₀ q L ep i (by omega), hi])
        exact ih.trans (by
          rw [← h0, ← h1]
          exact hsym_rtg (hpath_fwd i ⟨0, by omega⟩ ⟨L i, by omega⟩ (by change 0 ≤ L i; omega)))
  intro x y
  rcases hto_base x with ⟨a, ha⟩
  rcases hto_base y with ⟨b, hb⟩
  exact (ha.trans (hbase_rtg a b)).trans (hsym_rtg hb)

/-! #### Analytical Bound for Pillar A: `q * ubF2 m a < 1 / 8` -/

private lemma div_sub_anti' {x y : ℝ} (h1 : 1 < y) (hyx : y ≤ x) :
    x / (x - 1) ≤ y / (y - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma ubF2_nonunif_et4_ef4 {q a m : ℕ} (hq : 2 ≤ q) (ha_min : 12480 ≤ a)
    (hm_min : 24964 ≤ m) (h120q2 : 120 * q ^ 2 ≤ a) (hqa_le : q * a ≤ m) :
    let u2 : ℕ := m - a + 2
    let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
    let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
    let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
    let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
    0 ≤ et4 ∧ 0 ≤ ef4 ∧
    Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 ≤ (121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158) ∧
    Real.sqrt et4 / (u2 : ℝ) ^ 2 ≤ (4 : ℝ) / ((q : ℝ) * 158) := by
  intro u2 p1 p2 op2 et4 ef4
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha_r : (12480 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hm_r : (24964 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have ha_le_m : a ≤ m := by nlinarith
  have hqa_r : (q : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqa_le
  have h120q2_r : 120 * (q : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast h120q2
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (a : ℝ) + 2 := by
    change ((m - a + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub ha_le_m]; push_cast; rfl
  have hu2_ge_m2 : (m : ℝ) / 2 ≤ (u2 : ℝ) := by nlinarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hp1_nn : 0 ≤ p1 := div_nonneg hu2_pos.le (by linarith)
  have hp2_nn : 0 ≤ p2 := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hu2_pos.le (by linarith)) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
  have het4_nn : 0 ≤ et4 :=
    mul_nonneg (add_nonneg (mul_nonneg hp1_nn (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (sq_nonneg _)) (by linarith)))
      (sq_nonneg _)
  have hef4_nn : 0 ≤ ef4 :=
    add_nonneg (mul_nonneg hp1_nn (pow_nonneg (by linarith) 3))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (pow_nonneg (by linarith) 3))
        (by linarith))
  have hmu_ratio : (m : ℝ) / (u2 : ℝ) ≤ 2 := by rw [div_le_iff₀ hu2_pos]; linarith
  have hau_ratio : (a : ℝ) / (u2 : ℝ) ≤ 2 / (q : ℝ) := by
    rw [div_le_div_iff₀ hu2_pos (by linarith)]; nlinarith
  have h3p2_ub : 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 ≤
      (12012 / 1000 : ℝ) / (q : ℝ) ^ 2 := by
    have hrew : 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 =
        3 * ((m : ℝ) ^ 2 / (((m : ℝ) - 2) * ((m : ℝ) - 3))) *
        ((((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2) *
        (((u2 : ℝ) - 1) / (u2 : ℝ)) := by
      dsimp [p2]; field_simp [hu2_pos.ne', (show (m : ℝ) ≠ 0 by linarith),
        (show (m : ℝ) - 1 ≠ 0 by linarith), (show (m : ℝ) - 2 ≠ 0 by linarith),
        (show (m : ℝ) - 3 ≠ 0 by linarith)]
    rw [hrew]
    have hf1 : (m : ℝ) ^ 2 / (((m : ℝ) - 2) * ((m : ℝ) - 3)) ≤ 1001 / 1000 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    have hf2 : (((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2 ≤
        4 / (q : ℝ) ^ 2 := by
      have hnum : ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1) ≤ (a : ℝ) ^ 2 := by nlinarith
      calc _ ≤ (a : ℝ) ^ 2 / (u2 : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = ((a : ℝ) / (u2 : ℝ)) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ (2 / (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hau_ratio 2
        _ = 4 / (q : ℝ) ^ 2 := by rw [div_pow]; norm_num
    have hf3 : ((u2 : ℝ) - 1) / (u2 : ℝ) ≤ 1 := by rw [div_le_one hu2_pos]; linarith
    calc _ ≤ 3 * (1001 / 1000) * (4 / (q : ℝ) ^ 2) * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num))
            hf2 (div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) (by norm_num))
            hf3 (div_nonneg (by linarith) hu2_pos.le) (by positivity)
      _ = (12012 / 1000 : ℝ) / (q : ℝ) ^ 2 := by ring
  have hp1_ub : p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 ≤ (8 / 100 : ℝ) / (q : ℝ) ^ 2 := by
    have hrew : p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 = ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) := by
      dsimp [p1]; field_simp [hu2_pos.ne', (show (m : ℝ) ≠ 0 by linarith)]
    rw [hrew]
    have h1 : ((m : ℝ) / (u2 : ℝ)) ^ 3 ≤ 8 :=
      (pow_le_pow_left₀ (by positivity) hmu_ratio 3).trans (by norm_num)
    have hq2m : 100 * (q : ℝ) ^ 2 ≤ (m : ℝ) := by nlinarith
    calc ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) ≤ 8 / (m : ℝ) :=
          div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ 8 / (100 * (q : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hq2m
      _ = (8 / 100 : ℝ) / (q : ℝ) ^ 2 := by ring
  have hef4_tight : ef4 / (u2 : ℝ) ^ 4 ≤ (12092 / 1000 : ℝ) / (q : ℝ) ^ 2 := by
    have hsum : ef4 / (u2 : ℝ) ^ 4 = p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 +
        3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 := by dsimp [ef4]; ring
    rw [hsum]
    exact (add_le_add hp1_ub h3p2_ub).trans (by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hef4_ub : ef4 / (u2 : ℝ) ^ 4 ≤ (121 / 10 : ℝ) / (q : ℝ) ^ 2 :=
    hef4_tight.trans (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hop2_ub : op2 ≤ 1001 / 1000 := by
    dsimp [op2]
    have h1 : 1 / (m : ℝ) ≤ 1 / 24964 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
    have h2 : 0 ≤ 1 / (m : ℝ) := div_nonneg (by norm_num) (by linarith)
    nlinarith
  have het4_eq : et4 = op2 / (m : ℝ) * ef4 := by
    dsimp [et4, ef4]; field_simp [(show (m : ℝ) ≠ 0 by linarith)]
  have hprod_le : Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 ≤
      (121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158) := by
    have h1 : Real.sqrt et4 * Real.sqrt ef4 = Real.sqrt (op2 / (m : ℝ)) * ef4 := by
      rw [het4_eq, Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hef4_nn]
    have h2' : Real.sqrt (op2 / (m : ℝ)) ≤ (10001 / 10000 : ℝ) / 158 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      have h1m : 1 / (m : ℝ) ≤ 1 / 24964 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
      have hop2_tight : op2 ≤ (1 + 1 / 24964 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith)))
          (by linarith) 2
      exact ((div_le_div_of_nonneg_right hop2_tight (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r)).trans (by norm_num)
    rw [h1, show Real.sqrt (op2 / (m : ℝ)) * ef4 / (u2 : ℝ) ^ 4 =
        Real.sqrt (op2 / (m : ℝ)) * (ef4 / (u2 : ℝ) ^ 4) by ring]
    calc _ ≤ ((10001 / 10000 : ℝ) / 158) * ((12092 / 1000 : ℝ) / (q : ℝ) ^ 2) :=
            mul_le_mul h2' hef4_tight (by positivity) (by norm_num)
      _ ≤ (121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158) := by
            rw [show ((10001 / 10000 : ℝ) / 158) * ((12092 / 1000 : ℝ) / (q : ℝ) ^ 2) =
                ((10001 / 10000) * (12092 / 1000)) / ((q : ℝ) ^ 2 * 158) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsingle_le : Real.sqrt et4 / (u2 : ℝ) ^ 2 ≤ 4 / ((q : ℝ) * 158) := by
    have h1 : op2 / (m : ℝ) ≤ (1001 / 1000 : ℝ) / 24964 :=
      (div_le_div_of_nonneg_right hop2_ub (by linarith)).trans
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r)
    have hdiv : et4 / (u2 : ℝ) ^ 4 ≤ (4 / ((q : ℝ) * 158)) ^ 2 := by
      rw [show et4 / (u2 : ℝ) ^ 4 = op2 / (m : ℝ) * (ef4 / (u2 : ℝ) ^ 4) by rw [het4_eq]; ring]
      refine (mul_le_mul h1 hef4_ub (div_nonneg hef4_nn (pow_nonneg hu2_pos.le 4)) (by norm_num)).trans ?_
      rw [show ((1001 / 1000 : ℝ) / 24964) * ((121 / 10 : ℝ) / (q : ℝ) ^ 2) =
            (121121 / 10000 : ℝ) / ((q : ℝ) ^ 2 * 24964) by ring,
          show (4 / ((q : ℝ) * 158)) ^ 2 = (16 : ℝ) / ((q : ℝ) ^ 2 * 24964) by ring]
      exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
    rw [div_le_iff₀ (pow_pos hu2_pos 2)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      have h4 := (div_le_iff₀ (pow_pos hu2_pos 4)).mp hdiv
      rwa [show (4 / ((q : ℝ) * 158) * (u2 : ℝ) ^ 2) ^ 2 =
        (4 / ((q : ℝ) * 158)) ^ 2 * (u2 : ℝ) ^ 4 by ring]⟩
  exact ⟨het4_nn, hef4_nn, hprod_le, hsingle_le⟩

private lemma ubF2_nonunif_t0_t1 {q a m : ℕ}
    (hq : 2 ≤ q) (ha_min : 12480 ≤ a) (hm_min : 24964 ≤ m)
    (h120q2 : 120 * q ^ 2 ≤ a) (hqa_le : q * a ≤ m)
    (hqm_quad : 40 * q * m ≤ a ^ 2) :
    let r1 : ℕ := a + 2
    let u1 : ℕ := m - a + 1
    (q : ℝ) * (((m : ℝ) + 1) / (r1.choose 2 : ℝ)) ≤ 6 / 120 + 1 / 12480 ∧
    (q : ℝ) * ((2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
      (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) ≤ 9 / 12480 := by
  intro r1 u1
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha_r : (12480 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hm_r : (24964 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have h120q2_r : 120 * (q : ℝ) ^ 2 ≤ (a : ℝ) := by exact_mod_cast h120q2
  have hqa_r : (q : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqa_le
  have hqm_quad_r : 40 * (q : ℝ) * (m : ℝ) ≤ (a : ℝ) ^ 2 := by exact_mod_cast hqm_quad
  have ha_le_m : a ≤ m := by nlinarith only [hq, hqa_le]
  have hu1_eq : (u1 : ℝ) = (m : ℝ) - (a : ℝ) + 1 := by
    change ((m - a + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub ha_le_m, Nat.cast_one]
  have hu1_ge_m2 : (m : ℝ) / 2 ≤ (u1 : ℝ) := by nlinarith only [hu1_eq, hq_r, hqa_r]
  have hu1_ge : (12482 : ℝ) ≤ (u1 : ℝ) := by linarith only [hu1_ge_m2, hm_r]
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith only [hu1_ge]
  have hcr1_eq : (r1.choose 2 : ℝ) = ((a : ℝ) + 2) * ((a : ℝ) + 1) / 2 := by
    have h : r1.choose 2 * 2 = r1 * (r1 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self r1).two_dvd]
    have hR : (r1.choose 2 : ℝ) * 2 = (r1 : ℝ) * ((r1 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have hr1 : (r1 : ℝ) = (a : ℝ) + 2 := by change ((a + 2 : ℕ) : ℝ) = _; push_cast; rfl
    have hr1m : ((r1 - 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by change ((a + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hr1, hr1m] at hR; linarith only [hR]
  have hcr1_lb : (a : ℝ) ^ 2 / 2 ≤ (r1.choose 2 : ℝ) := by
    rw [hcr1_eq]
    have hx : ((a : ℝ) + 2) * ((a : ℝ) + 1) = (a : ℝ) ^ 2 + 3 * (a : ℝ) + 2 := by ring
    linarith only [hx, ha_r]
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by
    have ha2 : 0 < (a : ℝ) ^ 2 := sq_pos_of_pos (by linarith only [ha_r])
    linarith only [hcr1_lb, ha2]
  have ht0_ub : (q : ℝ) * (((m : ℝ) + 1) / (r1.choose 2 : ℝ)) ≤ 6 / 120 + 1 / 12480 := by
    have hq_le : (q : ℝ) ≤ (1 / 24960) * (a : ℝ) ^ 2 := by
      have h240q : 240 * (q : ℝ) ≤ (a : ℝ) := by nlinarith only [hq_r, h120q2_r]
      nlinarith only [ha_r, h240q]
    have hnum : (q : ℝ) * ((m : ℝ) + 1) ≤ (6 / 120 + 1 / 12480) * ((a : ℝ) ^ 2 / 2) := by
      linarith only [hqm_quad_r, hq_le]
    rw [mul_div_assoc', div_le_iff₀ hcr1_pos]
    exact hnum.trans (mul_le_mul_of_nonneg_left hcr1_lb (by norm_num))
  have ht1_ub : (q : ℝ) * ((2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
      (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) ≤ 9 / 12480 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith only [ha_r]
    have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_r]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
    have hmu1 : ((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ) ≤ 2 / (q : ℝ) := by
      rw [div_le_div_iff₀ hu1_pos hq_pos]
      nlinarith only [hu1_eq, hqa_r, hu1_ge_m2, hq_r]
    have hm1 : (m : ℝ) / ((m : ℝ) - 1) ≤ 1001 / 1000 :=
      (div_sub_anti' (by norm_num) hm_r).trans (by norm_num)
    have h1 : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) ≤
        (2 / (q : ℝ)) * (1001 / 1000) := by
      rw [show ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) =
          (((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ)) * ((m : ℝ) / ((m : ℝ) - 1)) by rw [div_mul_div_comm]]
      exact mul_le_mul hmu1 hm1 (div_nonneg hm_pos.le (by linarith only [hm_r]))
        (div_nonneg (by norm_num) hq_pos.le)
    have h2 : 1 / (m : ℝ) ≤ 1 / (100 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hm_pos (by linarith only [hq_pos])]
      nlinarith only [ha_r, hqa_r, hq_pos]
    have hez1 : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤
        21 / (10 * (q : ℝ)) := by
      have h3 := mul_le_mul_of_nonneg_right (show (2012 / 1000 : ℝ) ≤ 21 / 10 by norm_num)
        (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hq_pos.le)
      have heql : (2 / (q : ℝ)) * (1001 / 1000) + 1 / (100 * (q : ℝ)) =
          (2012 / 1000 : ℝ) * (1 / (q : ℝ)) := by ring
      have heqr : 21 / (10 * (q : ℝ)) = (21 / 10 : ℝ) * (1 / (q : ℝ)) := by ring
      linarith only [h1, h2, h3, heql, heqr]
    have hrat1 : (u1 : ℝ) / ((u1 : ℝ) - 1) ≤ 1001 / 1000 :=
      (div_sub_anti' (by norm_num) hu1_ge).trans (by norm_num)
    have hcoef : (q : ℝ) * (2 * (a : ℝ) / (r1.choose 2 : ℝ)) ≤ 4 * (q : ℝ) / (a : ℝ) := by
      rw [mul_div_assoc', div_le_div_iff₀ hcr1_pos ha_pos]
      have hcb := mul_le_mul_of_nonneg_left hcr1_lb (show (0 : ℝ) ≤ 4 * (q : ℝ) by linarith only [hq_pos])
      have hce : 4 * (q : ℝ) * ((a : ℝ) ^ 2 / 2) = (q : ℝ) * (2 * (a : ℝ)) * (a : ℝ) := by ring
      linarith only [hcb, hce]
    have hez_nn : 0 ≤ ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) :=
      add_nonneg (div_nonneg (mul_nonneg (by linarith only [hu1_eq, ha_r]) hm_pos.le)
        (mul_pos hu1_pos (by linarith only [hm_r])).le) (div_nonneg (by norm_num) hm_pos.le)
    have hprod1 := mul_le_mul hrat1 hez1 hez_nn (by norm_num)
    have hstep := mul_le_mul hcoef hprod1
      (mul_nonneg (div_nonneg hu1_pos.le (by linarith only [hu1_ge])) hez_nn)
      (div_nonneg (by linarith only [hq_pos]) ha_pos.le)
    rw [show (q : ℝ) * ((2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) =
        ((q : ℝ) * (2 * (a : ℝ) / (r1.choose 2 : ℝ))) * (((u1 : ℝ) / ((u1 : ℝ) - 1)) *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) by ring]
    refine hstep.trans ?_
    rw [show (4 * (q : ℝ) / (a : ℝ)) * ((1001 / 1000) * (21 / (10 * (q : ℝ)))) =
        (4 * (1001 / 1000) * (21 / 10)) / (a : ℝ) by field_simp [hq_pos.ne']]
    exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_r).trans (by norm_num)
  exact ⟨ht0_ub, ht1_ub⟩

private lemma ubF2_nonunif_t2 {q a m : ℕ}
    (hq : 2 ≤ q) (ha_min : 12480 ≤ a) (hm_min : 24964 ≤ m)
    (h120q2 : 120 * q ^ 2 ≤ a) (hqa_le : q * a ≤ m) :
    let r1 : ℕ := a + 2
    let u2 : ℕ := m - a + 2
    let P : ℝ :=
      (17 / 16 : ℝ) * (17 / 16) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) *
        Real.sqrt ((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 3 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 3 * ((m : ℝ) - 1)) /
        (u2 : ℝ) ^ 4 +
        (17 / 16) * (17 / (m : ℝ)) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) / (u2 : ℝ) ^ 2 +
        (17 / 16) * (17 / (m : ℝ) ^ 2) *
          (((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) +
        (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))
    (q : ℝ) * (((a.choose 2 : ℝ) / (r1.choose 2 : ℝ)) *
      (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
       ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
       ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
        17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2))) ≤
      (26 / 12480) + (1001 / 1000) * ((17 / 16) * (1001 / 1000) * (46 / 1000) + 69 / 12480) := by
  intro r1 u2 P
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ha_r : (12480 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hm_r : (24964 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have hqa_r : (q : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast hqa_le
  have ha_le_m : a ≤ m := by nlinarith only [hq, hqa_le]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith only [hq_r]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_r]
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (a : ℝ) + 2 := by
    change ((m - a + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub ha_le_m]; push_cast; rfl
  have hu2_ge_m2 : (m : ℝ) / 2 + 2 ≤ (u2 : ℝ) := by nlinarith only [hu2_eq, hq_r, hqa_r]
  have hu2_ge : (12483 : ℝ) ≤ (u2 : ℝ) := by linarith only [hu2_ge_m2, hm_r]
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith only [hu2_ge]
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ r1 by dsimp [r1]; omega)
  have hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2 := by
    have hu2_3 : 3 ≤ u2 := by
      have : 1 ≤ m - a := Nat.le_sub_of_add_le (by nlinarith only [hq, ha_min, hqa_le])
      exact Nat.add_le_add_right this 2
    have h : (u2 - 2).choose 2 * 2 = (u2 - 2) * (u2 - 2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (u2 - 2)).two_dvd]
    have hR : ((u2 - 2).choose 2 : ℝ) * 2 = ((u2 - 2 : ℕ) : ℝ) * ((u2 - 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    have h1 : ((u2 - 2 : ℕ) : ℝ) = (u2 : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ u2)]; push_cast; rfl
    have h2 : ((u2 - 2 - 1 : ℕ) : ℝ) = (u2 : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u2 - 2), Nat.cast_sub (by omega : 2 ≤ u2)]; push_cast; ring
    rw [h1, h2] at hR; linarith only [hR]
  have hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 := by
    have h : u2.choose 2 * 2 = u2 * (u2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self u2).two_dvd]
    have hR : (u2.choose 2 : ℝ) * 2 = (u2 : ℝ) * ((u2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by dsimp [u2]; omega), Nat.cast_one] at hR; linarith only [hR]
  have hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ) := by
    rw [hcu2m2_eq]; exact div_pos (mul_pos (by linarith only [hu2_ge]) (by linarith only [hu2_ge])) (by norm_num)
  have hmom := ubF2_nonunif_et4_ef4 hq ha_min hm_min h120q2 hqa_le
  have hqm_le : (q : ℝ) * 12480 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left ha_r hq_pos.le).trans hqa_r
  have ht20_ub : (q : ℝ) * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ)) ≤ 26 / 12480 := by
    have h1 : (u2 : ℝ) ^ 2 / 3 ≤ ((u2 - 2).choose 2 : ℝ) := by
      rw [hcu2m2_eq]
      nlinarith only [mul_nonneg (show (0 : ℝ) ≤ (u2 : ℝ) - 15 by linarith only [hu2_ge]) hu2_pos.le]
    have h2 : (m : ℝ) ^ 2 / 4 ≤ (u2 : ℝ) ^ 2 := by
      rw [show (m : ℝ) ^ 2 / 4 = ((m : ℝ) / 2) ^ 2 by ring]
      exact pow_le_pow_left₀ (by linarith only [hm_pos]) (by linarith only [hu2_ge_m2]) 2
    have hcu_lb : (m : ℝ) ^ 2 / 12 ≤ ((u2 - 2).choose 2 : ℝ) := by linarith only [h1, h2]
    have hqm1 : (q : ℝ) * (m : ℝ) * 12480 ≤ (m : ℝ) ^ 2 := by nlinarith only [hqm_le, hm_pos]
    have hqm2 : (q : ℝ) * 12480 ≤ (m : ℝ) ^ 2 := by nlinarith only [hqm_le, hm_r]
    rw [mul_div_assoc', div_le_iff₀ hcu2m2_pos]
    exact (by linarith only [hqm1, hqm2] : (q : ℝ) * ((m : ℝ) + 1) ≤ (26 / 12480) * ((m : ℝ) ^ 2 / 12)).trans
      (mul_le_mul_of_nonneg_left hcu_lb (by norm_num))
  have hez2_nn : 0 ≤ ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith only [hu2_eq, ha_r]) hm_pos.le)
      (mul_pos hu2_pos (by linarith only [hm_r])).le) (div_nonneg (by norm_num) hm_pos.le)
  have hez2_ub : ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤ 3 := by
    have h1 : ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hu2_pos (by linarith only [hm_r]))]
      nlinarith only [hu2_ge_m2, hm_r, hu2_eq, ha_r]
    have h2 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one hm_pos]; linarith only [hm_r]
    linarith only [h1, h2]
  have hprod_nn : 0 ≤ P := by
    dsimp only [P]
    exact add_nonneg (add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
        (pow_nonneg hu2_pos.le 4))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) hm_pos.le))
        (Real.sqrt_nonneg _)) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _))) hez2_nn))
      (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (by norm_num) hm_pos.le))
  have hprod_ub_q : (q : ℝ) * P ≤ 46 / 1000 := by
    have hp1 : (17 / 16 : ℝ) * (17 / 16) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) *
        Real.sqrt ((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 3 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 3 * ((m : ℝ) - 1)) /
        (u2 : ℝ) ^ 4 ≤ (17 / 16) * (17 / 16) * ((121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158)) := by
      have h := mul_le_mul_of_nonneg_left hmom.2.2.1 (by norm_num : (0 : ℝ) ≤ (17 / 16) * (17 / 16))
      dsimp only [u2]
      rw [mul_assoc ((17 / 16 : ℝ) * (17 / 16)), mul_div_assoc]
      exact h
    have hp2 : (17 / 16 : ℝ) * (17 / (m : ℝ)) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) / (u2 : ℝ) ^ 2 ≤
        (17 / 16) * (17 / 24964) * (4 / ((q : ℝ) * 158)) := by
      have h := mul_le_mul
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 17)
          (by norm_num) hm_r) (by norm_num : (0 : ℝ) ≤ 17 / 16))
        hmom.2.2.2 (div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) (by norm_num)
      dsimp only [u2]
      rw [mul_div_assoc]
      exact h
    have hm2q : 24964 * (q : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hqm_le, hm_r]
    have hp3 := mul_le_mul
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 17)
        (by positivity) hm2q) (by norm_num : (0 : ℝ) ≤ 17 / 16))
      hez2_ub hez2_nn (by positivity)
    have hm3q : (24964 : ℝ) ^ 2 * (q : ℝ) ≤ (m : ℝ) ^ 2 * (m : ℝ) :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) hm_r 2) (by linarith only [hqm_le, hm_r, hq_pos])
        hq_pos.le (sq_nonneg _)
    have hp4 : (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ)) ≤ 289 / ((24964 : ℝ) ^ 2 * (q : ℝ)) := by
      rw [show (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ)) = 289 / ((m : ℝ) ^ 2 * (m : ℝ)) by ring]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hm3q
    have hsum : (q : ℝ) * P ≤ (q : ℝ) *
        ((17 / 16) * (17 / 16) * ((121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158)) +
         (17 / 16) * (17 / 24964) * (4 / ((q : ℝ) * 158)) +
         (17 / 16) * (17 / (24964 * (q : ℝ))) * 3 + 289 / ((24964 : ℝ) ^ 2 * (q : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4) hq_pos.le
    have hq_inv : 1 / (q : ℝ) ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_r
    have hrw : (q : ℝ) * ((17 / 16) * (17 / 16) * ((121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158)) +
        (17 / 16) * (17 / 24964) * (4 / ((q : ℝ) * 158)) +
        (17 / 16) * (17 / (24964 * (q : ℝ))) * 3 + 289 / ((24964 : ℝ) ^ 2 * (q : ℝ))) =
        ((17 / 16) * (17 / 16) * (121 / 10) / 158) * (1 / (q : ℝ)) +
        ((17 / 16) * (17 / 24964) * 4 / 158 + (17 / 16) * (17 / 24964) * 3 + 289 / 24964 ^ 2) := by
      field_simp [hq_pos.ne']; ring
    have ha' := mul_le_mul_of_nonneg_left hq_inv
      (by norm_num : (0 : ℝ) ≤ (17 / 16) * (17 / 16) * (121 / 10) / 158)
    linarith only [hsum, hrw, ha']
  have hck_le : (a.choose 2 : ℝ) / (r1.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one hcr1_pos]; exact_mod_cast Nat.choose_le_choose 2 (show a ≤ r1 by dsimp [r1]; omega)
  have hcu_rat : (u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ) ≤ 1001 / 1000 := by
    rw [hcu2_eq, hcu2m2_eq, div_le_iff₀ (div_pos (mul_pos (by linarith only [hu2_ge])
      (by linarith only [hu2_ge])) (by norm_num))]
    have hexp : (1001 / 1000 : ℝ) * (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2) -
        (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 =
        (((u2 : ℝ) - 12483) ^ 2 + 20961 * ((u2 : ℝ) - 12483) + 105836880) / 2000 := by ring
    nlinarith only [hexp, sq_nonneg ((u2 : ℝ) - 12483), hu2_ge]
  have hur2 : ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 ≤ 1001 / 1000 :=
    (pow_le_pow_left₀ (div_nonneg hu2_pos.le (by linarith only [hu2_ge]))
      (div_sub_anti' (by norm_num) hu2_ge) 2).trans (by norm_num)
  have hpb_ub : (q : ℝ) * (17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) ≤ 69 / 12480 := by
    have hu2m1_pos : (0 : ℝ) < (u2 : ℝ) - 1 := by linarith only [hu2_ge]
    have hm_u2 : (m : ℝ) / ((u2 : ℝ) - 1) ≤ 2001 / 1000 := by
      rw [div_le_iff₀ hu2m1_pos]; linarith only [hu2_ge_m2, hm_r]
    have hq_u2 : (q : ℝ) / ((u2 : ℝ) - 1) ≤ 2001 / (1000 * 12480) := by
      rw [div_le_div_iff₀ hu2m1_pos (by norm_num)]; linarith only [hqm_le, hu2_ge_m2, hm_r]
    rw [show (q : ℝ) * (17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) =
        17 * ((m : ℝ) / ((u2 : ℝ) - 1)) * ((q : ℝ) / ((u2 : ℝ) - 1)) by
      field_simp [hu2m1_pos.ne']]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hm_u2 (by norm_num : (0 : ℝ) ≤ 17)) hq_u2
      (div_nonneg hq_pos.le hu2m1_pos.le) (by norm_num)).trans (by norm_num)
  have hq_in : (q : ℝ) * ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
      17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) ≤
      (17 / 16) * (1001 / 1000) * (46 / 1000) + 69 / 12480 := by
    rw [mul_add, show (q : ℝ) * ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P) =
        (17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * ((q : ℝ) * P) by ring]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hur2 (by norm_num)) hprod_ub_q
      (mul_nonneg hq_pos.le hprod_nn) (by norm_num)) hpb_ub
  have hin_nn : 0 ≤ (17 / 16 : ℝ) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
      17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hprod_nn)
      (div_nonneg (mul_nonneg (by norm_num) hm_pos.le) (sq_nonneg _))
  have hbr_nn : 0 ≤ ((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
      ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
      ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
       17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) :=
    add_nonneg (div_nonneg (by linarith only [hm_pos]) hcu2m2_pos.le)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcu2m2_pos.le) hin_nn)
  calc _ ≤ (q : ℝ) * (1 * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
            ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
            ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
             17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hck_le hbr_nn) hq_pos.le
    _ = (q : ℝ) * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ)) +
          ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
          ((q : ℝ) * ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
            17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2)) := by ring
    _ ≤ _ := add_le_add ht20_ub (mul_le_mul hcu_rat hq_in (mul_nonneg hq_pos.le hin_nn) (by norm_num))

private lemma ubF2_nonunif_lt_eighth_of_params {q a m : ℕ}
    (hq : 2 ≤ q) (ha_min : 12480 ≤ a) (hm_min : 24964 ≤ m)
    (h120q2 : 120 * q ^ 2 ≤ a) (hqa_le : q * a ≤ m)
    (hqm_quad : 40 * q * m ≤ a ^ 2) :
    (q : ℝ) * ubF2 m a < 1 / 8 := by
  have h01 := ubF2_nonunif_t0_t1 hq ha_min hm_min h120q2 hqa_le hqm_quad
  have h2 := ubF2_nonunif_t2 hq ha_min hm_min h120q2 hqa_le
  unfold ubF2
  dsimp only at h01 h2
  rw [mul_add, mul_add]
  linarith only [h01.1, h01.2, h2]

/-- **Single-Shot Non-Uniform Closed-Form Bound (Pillar A):**
For ALL `q ≥ 2`, `12480 ≤ L i`, `120 * q * E ≤ (L i)²`, and `m ∈ [E + 2q, 3E]`,
setting `a i := min (L i) (m / q)` gives `q * ubF2 m (a i) < 1 / 8`. -/
theorem q_mul_ubF2_nonunif_lt_eighth {q m : ℕ} (L : Fin q → ℕ)
    (hq : 2 ≤ q) (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hm_lo : (∑ j : Fin q, L j) + 2 * q ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin q, L j) :
    ∀ i : Fin q, (q : ℝ) * ubF2 m (min (L i) (m / q)) < 1 / 8 := by
  set E := ∑ j : Fin q, L j
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ L hne with ⟨im, _, him⟩
  have hqL_le_E : q * L im ≤ E := by
    calc q * L im = ∑ _j : Fin q, L im := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin q, L j := Finset.sum_le_sum fun j _ => him j (mem_univ j)
  have h120q2_im : 120 * q ^ 2 ≤ L im := by
    have h1 : (120 * q ^ 2) * L im ≤ L im * L im := by
      have := hL_quad im
      have h2 : 120 * q * (q * L im) ≤ 120 * q * E := Nat.mul_le_mul_left _ hqL_le_E
      nlinarith
    exact Nat.le_of_mul_le_mul_right h1 (by have := hL_min im; omega)
  have h120q3_E : 120 * q ^ 3 ≤ E := by
    calc 120 * q ^ 3 = q * (120 * q ^ 2) := by ring
      _ ≤ q * L im := Nat.mul_le_mul_left q h120q2_im
      _ ≤ E := hqL_le_E
  have hE_le_qdiv : E ≤ q * (m / q) := by
    have hdm := Nat.div_add_mod m q
    have hmod := Nat.mod_lt m (by omega : 0 < q)
    omega
  have hE_ge : 24960 ≤ E := by
    calc 24960 = 2 * 12480 := by norm_num
      _ ≤ q * L im := Nat.mul_le_mul hq (hL_min im)
      _ ≤ E := hqL_le_E
  have hm_min : 24964 ≤ m := by omega
  intro i
  set a := min (L i) (m / q)
  have h120q2_a : 120 * q ^ 2 ≤ a := by
    refine le_min ?_ ?_
    · exact h120q2_im.trans (him i (mem_univ i))
    · have : q * (120 * q ^ 2) ≤ q * (m / q) := by linarith [h120q3_E, hE_le_qdiv]
      exact Nat.le_of_mul_le_mul_left this (by omega)
  have ha_min : 12480 ≤ a := by
    refine le_min (hL_min i) ?_
    have : q * 12480 ≤ q * (m / q) :=
      (Nat.mul_le_mul_left q (hL_min im)).trans (hqL_le_E.trans hE_le_qdiv)
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have hqa_le : q * a ≤ m :=
    (Nat.mul_le_mul_left q (min_le_right _ _)).trans (Nat.mul_div_le m q)
  have h120qE_a2 : 120 * q * E ≤ a ^ 2 := by
    by_cases hle : L i ≤ m / q
    · rw [show a = L i from min_eq_left hle]; exact hL_quad i
    · rw [show a = m / q from min_eq_right (le_of_not_ge hle)]
      have h1 : q ^ 2 * (120 * q * E) ≤ q ^ 2 * (m / q) ^ 2 := by
        calc q ^ 2 * (120 * q * E) = (120 * q ^ 3) * E := by ring
          _ ≤ E * E := Nat.mul_le_mul_right E h120q3_E
          _ ≤ (q * (m / q)) * (q * (m / q)) := Nat.mul_le_mul hE_le_qdiv hE_le_qdiv
          _ = q ^ 2 * (m / q) ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_left h1 (by positivity)
  have hqm_quad : 40 * q * m ≤ a ^ 2 := by
    calc 40 * q * m ≤ 40 * q * (3 * E) := Nat.mul_le_mul_left _ hm_hi
      _ = 120 * q * E := by ring
      _ ≤ a ^ 2 := h120qE_a2
  exact ubF2_nonunif_lt_eighth_of_params hq ha_min hm_min h120q2_a hqa_le hqm_quad

/-! #### Non-Uniform Subdivision Density & Constant-Slack Theorems -/

/-- Find `2q` disjoint slices `(blkA i, blkB i)` of sizes `(a i + 2, L i - a i)` with
`∑ i, F_val c (blkA i) (a i) < 1 / 8`. -/
private lemma exists_disjoint_subdivNonUnif_slices {n m t q : ℕ} (c : BalancedColoring n m t)
    (L a : Fin q → ℕ) (hq : 2 ≤ q) (ha_ge : ∀ i, 4 ≤ a i) (ha_le : ∀ i, a i ≤ L i)
    (hm_lo : (∑ i : Fin q, L i) + 2 * q ≤ m)
    (hbound : ∑ i : Fin q, ubF2 m (a i) < 1 / 8)
    (hn : n = m * t + 1) (ht : 0 < t) :
    ∃ (A B : Fin q → Finset (Fin m)),
      (∀ i, (A i).card = a i + 2) ∧
      (∀ i, (B i).card = L i - a i) ∧
      (∀ i, Disjoint (A i) (B i)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (B j)) ∧
      ∑ i : Fin q, F_val c (A i) (a i) < 1 / 8 := by
  let sz : Fin (2 * q) → ℕ := fun idx =>
    if h : idx.val < q then a ⟨idx.val, h⟩ + 2 else L ⟨idx.val - q, by omega⟩ - a ⟨idx.val - q, by omega⟩
  have hsum_sz : ∑ idx : Fin (2 * q), sz idx ≤ m := by
    have hsplit : ∑ idx : Fin (2 * q), sz idx =
        (∑ i : Fin q, (a i + 2)) + ∑ i : Fin q, (L i - a i) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun idx : Fin (2 * q) => idx.val < q)]
      congr 1
      · refine Finset.sum_bij (fun idx h => ⟨idx.val, (mem_filter.mp h).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun idx h => by dsimp only [sz]; rw [dif_pos (mem_filter.mp h).2])
      · refine Finset.sum_bij (fun idx h => ⟨idx.val - q, by have := (mem_filter.mp h).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun x hx y hy h => Fin.ext (by
            have h1 := (mem_filter.mp hx).2; have h2 := (mem_filter.mp hy).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun i _ => ⟨⟨q + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by change ¬ (q + i.val < q); omega⟩,
            Fin.ext (by simp)⟩)
          (fun idx h => by dsimp only [sz]; rw [dif_neg (mem_filter.mp h).2])
    rw [hsplit, ← Finset.sum_add_distrib]
    have hadd : ∑ i : Fin q, (a i + 2 + (L i - a i)) = (∑ i : Fin q, L i) + 2 * q := by
      have : ∀ i : Fin q, a i + 2 + (L i - a i) = L i + 2 := fun i => by have := ha_le i; omega
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; ring
    omega
  let idxA (i : Fin q) : Fin (2 * q) := ⟨i.val, by omega⟩
  let idxB (i : Fin q) : Fin (2 * q) := ⟨q + i.val, by omega⟩
  have hszA : ∀ i, sz (idxA i) = a i + 2 := fun i => by dsimp [sz, idxA]; rw [dif_pos i.isLt]
  have hszB : ∀ i, sz (idxB i) = L i - a i := fun i => by
    dsimp [sz, idxB]; rw [dif_neg (by omega)]
    have : (⟨q + i.val - q, by omega⟩ : Fin q) = i := Fin.ext (by dsimp; omega)
    rw [this]
  have hsum_avg : ∑ π : Equiv.Perm (Fin m), ∑ i : Fin q,
        F_val c (permSlice sz hsum_sz (idxA i) π) (a i) < (m.factorial : ℝ) * (1 / 8) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin q, ∑ π : Equiv.Perm (Fin m),
          F_val c (permSlice sz hsum_sz (idxA i) π) (a i) ≤ (m.factorial : ℝ) * ubF2 m (a i) := by
      intro i
      have havg := permSlice_avg_eq sz hsum_sz (idxA i) (fun S => F_val c S (a i))
      have hma : a i + 4 ≤ m := by
        have h1' : a i ≤ ∑ j : Fin q, L j :=
          (ha_le i).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
        omega
      have hub := avg_F2_le c hn ht (ha_ge i) hma
      rw [hszA i] at havg
      rw [(div_eq_iff hfac_pos.ne').mp havg, mul_comm]
      exact mul_le_mul_of_nonneg_left hub hfac_pos.le
    calc ∑ i : Fin q, ∑ π : Equiv.Perm (Fin m), F_val c (permSlice sz hsum_sz (idxA i) π) (a i)
        ≤ ∑ i : Fin q, (m.factorial : ℝ) * ubF2 m (a i) := Finset.sum_le_sum fun i _ => h1 i
      _ = (m.factorial : ℝ) * ∑ i : Fin q, ubF2 m (a i) := (Finset.mul_sum _ _ _).symm
      _ < (m.factorial : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hbound hfac_pos
  have hex : ∃ π : Equiv.Perm (Fin m),
      ∑ i : Fin q, F_val c (permSlice sz hsum_sz (idxA i) π) (a i) < 1 / 8 := by
    by_contra h; push Not at h
    have hlb : ∑ _π : Equiv.Perm (Fin m), (1 / 8 : ℝ) ≤
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin q,
          F_val c (permSlice sz hsum_sz (idxA i) π) (a i) :=
      Finset.sum_le_sum fun π _ => h π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hlb
    linarith
  rcases hex with ⟨π, hπ⟩
  refine ⟨fun i => permSlice sz hsum_sz (idxA i) π,
          fun i => permSlice sz hsum_sz (idxB i) π,
          fun i => by rw [card_permSlice, hszA i],
          fun i => by rw [card_permSlice, hszB i],
          fun i => disjoint_permSlice sz hsum_sz π (fun h => by
            have := congrArg Fin.val h; dsimp [idxA, idxB] at this; omega),
          fun i j hne => disjoint_permSlice sz hsum_sz π (fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; dsimp [idxA] at this; omega))),
          fun i j hne => disjoint_permSlice sz hsum_sz π (fun h => hne (Fin.ext (by
            have := congrArg Fin.val h; dsimp [idxB] at this; omega))),
          fun i j _ => disjoint_permSlice sz hsum_sz π (fun h => by
            have := congrArg Fin.val h; dsimp [idxA, idxB] at this; omega),
          hπ⟩

/-- Exact lower bound on rainbow embeddings of `graphSubdivNonUnif v₀ q L ep` for `m ∈ [E + 2q, 3E]`. -/
theorem card_rainbowEmbeddings_subdivNonUnif_lb {n m t v₀ q : ℕ} (c : BalancedColoring n m t)
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (hm_lo : (∑ j : Fin q, L j) + 2 * q ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin q, L j)
    (hn : n = m * t + 1)
    (ht : 2 ^ (q + 2) * (v₀ + intTot L) ^ 2 * (m + 1) ^ (q + 1 - v₀) ≤ t) :
    ((1 : ℝ) / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (∑ j : Fin q, L j))) *
      (n : ℝ) ^ (v₀ + intTot L) ≤
    ((rainbowEmbeddings c (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega))).card : ℝ) := by
  set E := ∑ j : Fin q, L j
  have hL2 : ∀ i, 2 ≤ L i := fun i => by have := hL_min i; omega
  have hq2 : 2 ≤ q := hv0.trans hvq
  let V := v₀ + intTot L
  let H := graphSubdivNonUnif v₀ q L ep hL2
  have hH_conn := graphSubdivNonUnif_connected_of_base (by omega) L ep hL2 hconn
  let a : Fin q → ℕ := fun i => min (L i) (m / q)
  have hq_bound := q_mul_ubF2_nonunif_lt_eighth L hq2 hL_min hL_quad hm_lo hm_hi
  have hsum_bound : ∑ i : Fin q, ubF2 m (a i) < 1 / 8 := by
    have h1 : (q : ℝ) * ∑ i : Fin q, ubF2 m (a i) < (q : ℝ) * (1 / 8) := by
      rw [Finset.mul_sum]
      calc ∑ i : Fin q, (q : ℝ) * ubF2 m (a i)
          < ∑ _i : Fin q, (1 / 8 : ℝ) :=
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hq_bound i
        _ = (q : ℝ) * (1 / 8) := by simp [Finset.sum_const, nsmul_eq_mul]
    exact lt_of_mul_lt_mul_left h1 (Nat.cast_nonneg q)
  have ha_ge : ∀ i, 4 ≤ a i := fun i => by
    have hE_le : E ≤ q * (m / q) := by
      have := Nat.div_add_mod m q; have := Nat.mod_lt m (by omega : 0 < q); omega
    have h4q : 4 * q ≤ E := by
      calc 4 * q = ∑ _j : Fin q, 4 := by simp [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ j : Fin q, L j := Finset.sum_le_sum fun j _ => by have := hL_min j; omega
    exact le_min (by have := hL_min i; omega)
      (Nat.le_of_mul_le_mul_left (by omega : q * 4 ≤ q * (m / q)) (by omega))
  have ha_le : ∀ i, a i ≤ L i := fun i => min_le_left _ _
  have hm_pos : 0 < m := by
    have := hL_min ⟨0, by omega⟩
    have : L ⟨0, by omega⟩ ≤ E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  have ht_pos : 0 < t := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
    (pow_pos (by omega : 0 < v₀ + intTot L) 2)) (pow_pos (Nat.succ_pos m) _)) ht
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  rcases exists_disjoint_subdivNonUnif_slices c L a hq2 ha_ge ha_le hm_lo hsum_bound hn ht_pos with
    ⟨A, B, hA_card, hB_card, hAB_disj, hAA_disj, hBB_disj, hAB_cross, hsumF⟩
  let Rmat (i : Fin q) : Mat n := mMul (S_mat c (A i) (a i)) (S_mat c (B i) (L i - a i))
  have hR_ds : ∀ i, IsDoublyStoch (Rmat i) := fun i =>
    isDoublyStoch_mMul
      (isDoublyStoch_S_mat c ht_pos (A i) (by rw [hA_card i]; omega))
      (isDoublyStoch_S_mat c ht_pos (B i) (by rw [hB_card i]))
  have hR_Frob_le : ∀ i, mFrob2 (mMul (projPi n) (mMul (Rmat i) (projPi n))) ≤
      F_val c (A i) (a i) := fun i =>
    mFrob2_projPi_mMul_ds_le hn_pos
      (isDoublyStoch_S_mat c ht_pos (A i) (by rw [hA_card i]; omega))
      (isDoublyStoch_S_mat c ht_pos (B i) (by rw [hB_card i]))
  let BadPair (i : Fin q) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => Rmat i p.1 p.2 ≤ 1 / (2 * (n : ℝ))
  have hBadPair_le : ∀ i : Fin q, ((BadPair i).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 * F_val c (A i) (a i) := by
    intro i
    have hF_eq := mFrob2_projPi_ds_eq hn_pos (hR_ds i)
    have hlb : ((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) ≤ F_val c (A i) (a i) := by
      refine (le_trans ?_ (hR_Frob_le i))
      rw [hF_eq, ← Fintype.sum_prod_type']
      calc ((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2))
          = ∑ _p ∈ BadPair i, (1 / (4 * (n : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ BadPair i, (Rmat i p.1 p.2 - 1 / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p hp => by
              have hle := (mem_filter.mp hp).2
              have hdiff : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) - Rmat i p.1 p.2 := by
                have : 1 / (n : ℝ) = 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := by ring
                linarith
              calc 1 / (4 * (n : ℝ) ^ 2) = (1 / (2 * (n : ℝ))) ^ 2 := by ring
                _ ≤ (1 / (n : ℝ) - Rmat i p.1 p.2) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hdiff 2
                _ = (Rmat i p.1 p.2 - 1 / (n : ℝ)) ^ 2 := by ring
        _ ≤ ∑ p : Fin n × Fin n, (Rmat i p.1 p.2 - 1 / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2)
    have hcancel : (4 * (n : ℝ) ^ 2) * (((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2))) =
        ((BadPair i).card : ℝ) := by field_simp [hn_r.ne']
    linarith
  let GoodX : Finset (Fin v₀ → Fin n) :=
    Finset.univ.filter fun x => ∀ i : Fin q, 1 / (2 * (n : ℝ)) < Rmat i (x (ep i).1) (x (ep i).2)
  have hGoodX_lb : (n : ℝ) ^ v₀ / 2 ≤ (GoodX.card : ℝ) := by
    let BadX := (Finset.univ : Finset (Fin q)).biUnion fun i =>
      Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i
    have hBadX_i : ∀ i : Fin q,
        ((Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i).card : ℝ) ≤
        ((BadPair i).card : ℝ) * (n : ℝ) ^ (v₀ - 2) := fun i => by
      let R := (Finset.univ.erase (ep i).1).erase (ep i).2
      have hRc : R.card = v₀ - 2 := by
        have h2 : (ep i).2 ∈ (Finset.univ : Finset (Fin v₀)).erase (ep i).1 :=
          mem_erase.mpr ⟨Ne.symm (hloopless i), mem_univ _⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (mem_univ _),
            Finset.card_univ, Fintype.card_fin]; omega
      have hle : (Finset.univ.filter fun x : Fin v₀ → Fin n =>
            (x (ep i).1, x (ep i).2) ∈ BadPair i).card ≤ (BadPair i).card * n ^ (v₀ - 2) := by
        refine (Finset.card_le_card_of_injOn
          (fun (x : Fin v₀ → Fin n) => ((x (ep i).1, x (ep i).2), fun r : R => x r.1))
          (fun x hx => mem_product.mpr ⟨(mem_filter.mp hx).2, mem_univ _⟩)
          (fun x₁ _ x₂ _ heq => by
            have h1 := congrArg Prod.fst heq; have h2 := congrArg Prod.snd heq
            funext j
            by_cases hj1 : j = (ep i).1
            · exact hj1 ▸ congrArg Prod.fst h1
            · by_cases hj2 : j = (ep i).2
              · exact hj2 ▸ congrArg Prod.snd h1
              · exact congrFun h2 ⟨j, mem_erase.mpr ⟨hj2, mem_erase.mpr ⟨hj1, mem_univ _⟩⟩⟩)).trans_eq ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_coe, hRc]
      exact_mod_cast hle
    have hBadX_le : (BadX.card : ℝ) ≤ (n : ℝ) ^ v₀ / 2 := by
      have hbi : (BadX.card : ℝ) ≤ ∑ i : Fin q,
          ((Finset.univ.filter fun x : Fin v₀ → Fin n =>
            (x (ep i).1, x (ep i).2) ∈ BadPair i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (BadX.card : ℝ)
          ≤ ∑ i : Fin q, ((BadPair i).card : ℝ) * (n : ℝ) ^ (v₀ - 2) :=
            hbi.trans (Finset.sum_le_sum fun i _ => hBadX_i i)
        _ ≤ ∑ i : Fin q, (4 * (n : ℝ) ^ 2 * F_val c (A i) (a i)) * (n : ℝ) ^ (v₀ - 2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hBadPair_le i) (by positivity)
        _ = 4 * (n : ℝ) ^ v₀ * ∑ i : Fin q, F_val c (A i) (a i) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            have : (n : ℝ) ^ 2 * (n : ℝ) ^ (v₀ - 2) = (n : ℝ) ^ v₀ := by
              rw [← pow_add]; congr 1; omega
            rw [← this]; ring
        _ ≤ 4 * (n : ℝ) ^ v₀ * (1 / 8) := mul_le_mul_of_nonneg_left hsumF.le (by positivity)
        _ = (n : ℝ) ^ v₀ / 2 := by ring
    have hcov : (Finset.univ : Finset (Fin v₀ → Fin n)).card ≤ GoodX.card + BadX.card := by
      have hsub : Finset.univ ⊆ GoodX ∪ BadX := fun x _ => by
        by_cases hg : x ∈ GoodX
        · exact mem_union_left _ hg
        · simp only [GoodX, mem_filter, mem_univ, true_and, not_forall, not_lt] at hg
          rcases hg with ⟨i, hi⟩
          exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _,
            mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, hi⟩⟩⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcov_r : (n : ℝ) ^ v₀ ≤ (GoodX.card : ℝ) + (BadX.card : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fun, Fintype.card_fin] using hcov :
        n ^ v₀ ≤ GoodX.card + BadX.card)
    linarith
  have hprod_R_lb : (n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q) ≤
      ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) := by
    calc (n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q)
        = ((n : ℝ) ^ v₀ / 2) * (1 / (2 * (n : ℝ))) ^ q := by rw [div_pow, mul_pow, pow_succ]; ring
      _ ≤ (GoodX.card : ℝ) * (1 / (2 * (n : ℝ))) ^ q :=
          mul_le_mul_of_nonneg_right hGoodX_lb (by positivity)
      _ = ∑ _x ∈ GoodX, ∏ _i : Fin q, (1 / (2 * (n : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ GoodX, ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) :=
          Finset.sum_le_sum fun x hx => Finset.prod_le_prod (fun _ _ => by positivity)
            fun i _ => ((mem_filter.mp hx).2 i).le
      _ ≤ ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ =>
            Finset.prod_nonneg fun i _ => (hR_ds i).nonneg _ _
  -- Expand over `ColFam := Fintype.piFinset fun i => ordTuples (A i) (a i) ×ˢ ordTuples (B i) (L i - a i)`.
  let pairSet (i : Fin q) : Finset ((Fin (a i) → Fin m) × (Fin (L i - a i) → Fin m)) :=
    ordTuples (A i) (a i) ×ˢ ordTuples (B i) (L i - a i)
  let K_i (i : Fin q) : ℕ := (a i + 2).choose (a i) * (a i).factorial * (L i - a i).factorial
  have hK_i_pos : ∀ i, 0 < K_i i := fun i =>
    Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _)) (Nat.factorial_pos _)
  let K_tot : ℕ := ∏ i : Fin q, K_i i
  have hK_tot_pos : 0 < K_tot := Finset.prod_pos fun i _ => hK_i_pos i
  have hK_tot_r : (0 : ℝ) < (K_tot : ℝ) := by exact_mod_cast hK_tot_pos
  let ColFam := Fintype.piFinset pairSet
  have hColFam_card : ColFam.card = K_tot := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_product,
        card_ordTuples_eq (A i) (by rw [hA_card i]; omega),
        card_ordTuples_eq (B i) (by rw [hB_card i]),
        hA_card i, hB_card i, Nat.choose_self, one_mul]
  let tupleOf (i : Fin q) (p : (Fin (a i) → Fin m) × (Fin (L i - a i) → Fin m)) : Fin (L i) → Fin m :=
    catTuple (Nat.add_sub_of_le (ha_le i)) p.1 p.2
  let colOfSym (h : ∀ i : Fin q, (Fin (a i) → Fin m) × (Fin (L i - a i) → Fin m))
      (ed : Sym2 (Fin V)) : Fin m :=
    if hex : ∃ (i : Fin q) (s : Fin (L i)),
        ed = s(subdivNonUnifVertex v₀ q L ep i s.castSucc,
               subdivNonUnifVertex v₀ q L ep i s.succ)
    then tupleOf hex.choose (h hex.choose) hex.choose_spec.choose
    else ⟨0, hm_pos⟩
  let colOf h (u w : Fin V) : Fin m := colOfSym h s(u, w)
  have hcolOf_symm : ∀ h u w, colOf h w u = colOf h u w := fun h u w => by
    dsimp only [colOf]; rw [Sym2.eq_swap]
  have hcolOf_step : ∀ h (i : Fin q) (s : Fin (L i)),
      colOf h (subdivNonUnifVertex v₀ q L ep i s.castSucc)
              (subdivNonUnifVertex v₀ q L ep i s.succ) = tupleOf i (h i) s := by
    intro h i s
    have hex : ∃ (i' : Fin q) (s' : Fin (L i')),
        s(subdivNonUnifVertex v₀ q L ep i s.castSucc, subdivNonUnifVertex v₀ q L ep i s.succ) =
        s(subdivNonUnifVertex v₀ q L ep i' s'.castSucc, subdivNonUnifVertex v₀ q L ep i' s'.succ) :=
      ⟨i, s, rfl⟩
    dsimp only [colOf, colOfSym]; rw [dif_pos hex]
    rcases subdivNonUnif_edge_inj L ep hL2 hloopless hex.choose_spec.choose_spec with ⟨hi, hs⟩
    have hfn : ∀ (i₁ i₂ : Fin q) (_ : i₁ = i₂) (s₁ : Fin (L i₁)) (s₂ : Fin (L i₂)),
        s₁.val = s₂.val → tupleOf i₁ (h i₁) s₁ = tupleOf i₂ (h i₂) s₂ := by
      rintro _ _ rfl s₁ s₂ hv; exact congrArg (tupleOf _ (h _)) (Fin.ext hv)
    exact hfn _ i hi.symm _ s hs.symm
  let HomsCol h : Finset (Fin V → Fin n) :=
    Finset.univ.filter fun φ =>
      ∀ u w : Fin V, H.Adj u w → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colOf h u w
  let RainCol h : Finset (Fin V → Fin n) := (HomsCol h).filter Function.Injective
  have hHoms_eq : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) =
      (t : ℝ) ^ E * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q,
        walkProd c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2) := by
    intro h _
    let Sig := (Finset.univ : Finset (Fin v₀ → Fin n)).sigma fun x =>
      Fintype.piFinset fun i : Fin q => openWalks c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2)
    have hbij : (HomsCol h).card = Sig.card := by
      refine Finset.card_bij
        (fun φ _ => ⟨fun a' => φ ⟨a'.val, by omega⟩, fun i j => φ (subdivNonUnifVertex v₀ q L ep i j)⟩)
        ?_ ?_ ?_
      · intro φ hφ
        have ha := (mem_filter.mp hφ).2
        refine mem_sigma.mpr ⟨mem_univ _, Fintype.mem_piFinset.mpr fun i =>
          mem_filter.mpr ⟨mem_univ _, ?_, ?_, fun s => ?_⟩⟩
        · exact congrArg φ (Fin.ext (subdivNonUnifVertex_zero v₀ q L ep i))
        · exact congrArg φ (Fin.ext (subdivNonUnifVertex_last v₀ q L ep i (by have := hL2 i; omega)))
        · have hs := ha _ _ ⟨i, s, rfl⟩; rwa [hcolOf_step h i s] at hs
      · intro φ₁ _ φ₂ _ heq
        have h1 := congrArg Sigma.fst heq
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        funext x
        by_cases hbr : x.val < v₀
        · exact congrFun h1 ⟨x.val, hbr⟩
        · rcases (intOff_unique_block L (by omega) (x.val - v₀) (by omega)).exists with ⟨i₀, hi1, hi2⟩
          have hLi0 := hL2 i₀
          let j₀ : Fin (L i₀ + 1) := ⟨x.val - v₀ - intOff L i₀ + 1, by omega⟩
          have hx_eq : subdivNonUnifVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
            rw [subdivNonUnifVertex_internal_val v₀ q L ep i₀ j₀ (by dsimp [j₀]; omega)
              (by dsimp [j₀]; omega)]
            dsimp [j₀]; omega)
          rw [← hx_eq]
          exact congrFun (congrFun h2 i₀) j₀
      · intro p hp
        have hwp' := Fintype.mem_piFinset.mp (mem_sigma.mp hp).2
        let φ : Fin V → Fin n := fun x =>
          if hbr : x.val < v₀ then p.1 ⟨x.val, hbr⟩
          else
            let ublk := (intOff_unique_block L (by omega) (x.val - v₀) (by omega)).exists
            let i₀ := ublk.choose
            have hi : intOff L i₀ ≤ x.val - v₀ ∧ x.val - v₀ < intOff L i₀ + (L i₀ - 1) := ublk.choose_spec
            p.2 i₀ ⟨x.val - v₀ - intOff L i₀ + 1, by have := hL2 i₀; have := hi.1; have := hi.2; omega⟩
        have hφ_sub : ∀ (i : Fin q) (j : Fin (L i + 1)),
            φ (subdivNonUnifVertex v₀ q L ep i j) = p.2 i j := fun i j => by
          have hw := (mem_filter.mp (hwp' i)).2
          have hLi := hL2 i
          by_cases h0 : j.val = 0
          · have hj : j = 0 := Fin.ext h0
            rw [hj, hw.1]
            have hbr : (subdivNonUnifVertex v₀ q L ep i 0).val < v₀ := by
              rw [show (0 : Fin (L i + 1)) = ⟨0, by omega⟩ from rfl, subdivNonUnifVertex_zero]
              exact (ep i).1.isLt
            dsimp only [φ]; rw [dif_pos hbr]
            exact congrArg p.1 (Fin.ext (subdivNonUnifVertex_zero v₀ q L ep i))
          · by_cases hlast : j.val = L i
            · have hj : j = Fin.last (L i) := Fin.ext hlast
              rw [hj, hw.2.1]
              have hbr : (subdivNonUnifVertex v₀ q L ep i (Fin.last (L i))).val < v₀ := by
                rw [show Fin.last (L i) = ⟨L i, by omega⟩ from rfl,
                    subdivNonUnifVertex_last v₀ q L ep i (by omega)]
                exact (ep i).2.isLt
              dsimp only [φ]; rw [dif_pos hbr]
              exact congrArg p.1 (Fin.ext (subdivNonUnifVertex_last v₀ q L ep i (by omega)))
            · have hv := subdivNonUnifVertex_internal_val v₀ q L ep i j (by omega) (by omega)
              have hnb : ¬ (subdivNonUnifVertex v₀ q L ep i j).val < v₀ := by omega
              dsimp only [φ]; rw [dif_neg hnb]
              have hoff : (subdivNonUnifVertex v₀ q L ep i j).val - v₀ < intTot L := by
                have := (subdivNonUnifVertex v₀ q L ep i j).isLt; omega
              have huniq := intOff_unique_block L (by omega)
                ((subdivNonUnifVertex v₀ q L ep i j).val - v₀) hoff
              have hi_eq : huniq.exists.choose = i :=
                huniq.unique huniq.exists.choose_spec ⟨by omega, by omega⟩
              have hfn : ∀ (i₁ i₂ : Fin q) (_ : i₁ = i₂) (a₁ : Fin (L i₁ + 1))
                  (a₂ : Fin (L i₂ + 1)), a₁.val = a₂.val → p.2 i₁ a₁ = p.2 i₂ a₂ := by
                rintro _ _ rfl a₁ a₂ ha; exact congrArg (p.2 _) (Fin.ext ha)
              exact hfn _ i hi_eq _ j (by dsimp only; rw [hi_eq]; omega)
        refine ⟨φ, mem_filter.mpr ⟨mem_univ _, fun u w ⟨i, s, hs⟩ => ?_⟩, ?_⟩
        · have hw := (mem_filter.mp (hwp' i)).2.2.2 s
          rw [← hφ_sub i s.castSucc, ← hφ_sub i s.succ] at hw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcolOf_step h i s]; exact hw
          · refine ⟨hw.1.symm, ?_⟩; rw [c.symm, hw.2, hcolOf_symm h, hcolOf_step h i s]
        · refine Sigma.ext (funext fun a' => by dsimp only [φ]; rw [dif_pos a'.isLt]) (heq_of_eq ?_)
          funext i j; exact hφ_sub i j
    rw [hbij, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hprod_eq : ∏ i : Fin q, walkProd c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2) =
        ∏ i : Fin q, ((1 / (t : ℝ) ^ (L i)) *
          ((openWalks c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2)).card : ℝ)) :=
      Finset.prod_congr rfl fun i _ => walkProd_eq_openWalks c ht_pos (tupleOf i (h i)) _ _
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const_one,
        Finset.prod_pow_eq_pow_sum]
    have hcancel : (t : ℝ) ^ E * (1 / (t : ℝ) ^ E) = 1 := by
      field_simp [(pow_pos ht_r E).ne']
    rw [← mul_assoc, hcancel, one_mul]
  have hsum_Homs : (K_tot : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) ≤
      ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) := by
    have hR_prod : ∑ h ∈ ColFam, ∑ x : Fin v₀ → Fin n,
          ∏ i : Fin q, walkProd c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2) =
        (K_tot : ℝ) * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hi_eq : ∀ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) =
          (1 / (K_i i : ℝ)) * ∑ p ∈ pairSet i,
            walkProd c (tupleOf i p) (x (ep i).1) (x (ep i).2) := fun i => by
        have h := congrFun (congrFun (S_mat_mul_S_mat_eq_sum c (A i) (B i) (hB_card i) (a := a i))
          (x (ep i).1)) (x (ep i).2)
        simp only [mSmul, mSum, hA_card i] at h
        refine h.trans ?_
        congr 1; exact Finset.sum_congr rfl fun p _ => by
          rw [show tupleOf i p = catTuple (Nat.add_sub_of_le (ha_le i)) p.1 p.2 from rfl,
              walkProd_catTuple]
      have hprod_R : ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2) =
          (1 / (K_tot : ℝ)) * ∏ i : Fin q, ∑ p ∈ pairSet i,
            walkProd c (tupleOf i p) (x (ep i).1) (x (ep i).2) := by
        rw [Finset.prod_congr rfl fun i _ => hi_eq i, Finset.prod_mul_distrib,
            Finset.prod_div_distrib, Finset.prod_const_one]
        congr 2; dsimp [K_tot]; push_cast; rfl
      rw [hprod_R, ← mul_assoc, mul_one_div_cancel hK_tot_r.ne', one_mul]
      exact (Finset.prod_univ_sum (t := pairSet)
        (f := fun i p => walkProd c (tupleOf i p) (x (ep i).1) (x (ep i).2))).symm
    calc _ ≤ (K_tot : ℝ) * ((t : ℝ) ^ E * ∑ x : Fin v₀ → Fin n,
              ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_R_lb (by positivity))
              (by positivity)
      _ = (t : ℝ) ^ E * ((K_tot : ℝ) * ∑ x : Fin v₀ → Fin n,
              ∏ i : Fin q, Rmat i (x (ep i).1) (x (ep i).2)) := by ring
      _ = (t : ℝ) ^ E * ∑ h ∈ ColFam, ∑ x : Fin v₀ → Fin n,
              ∏ i : Fin q, walkProd c (tupleOf i (h i)) (x (ep i).1) (x (ep i).2) := by
            rw [hR_prod]
      _ = ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h hh => (hHoms_eq h hh).symm
  have hNI_per : ∀ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤
      (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) := by
    intro h _
    let badPair (S : Finset (Fin V)) : Finset (Fin V → Fin n) :=
      (HomsCol h).filter fun φ => ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ φ x = φ y
    have hsub : HomsCol h \ RainCol h ⊆
        ((Finset.univ : Finset (Fin V)).powersetCard 2).biUnion badPair := by
      intro φ hφ
      rcases mem_sdiff.mp hφ with ⟨hH, hNR⟩
      have hni : ¬ Function.Injective φ := fun hinj => hNR (mem_filter.mpr ⟨hH, hinj⟩)
      unfold Function.Injective at hni; push Not at hni
      rcases hni with ⟨x, y, hxy, hne⟩
      exact mem_biUnion.mpr ⟨{x, y},
        mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
        mem_filter.mpr ⟨hH, x, mem_insert_self _ _, y,
          mem_insert_of_mem (mem_singleton_self _), hne, hxy⟩⟩
    have hpair_le : ∀ S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2,
        (badPair S).card ≤ n * t ^ (V - 2) := by
      intro S hS
      rcases Finset.card_eq_two.mp (mem_powersetCard.mp hS).2 with ⟨x, y, hne, rfl⟩
      refine (Finset.card_le_card fun φ hφ => ?_).trans
        (card_nonInjective_connected_pair_le c H hH_conn (colOf h) hne)
      rcases mem_filter.mp hφ with ⟨hH, u, hu, w, hw, huw, hφuw⟩
      simp only [mem_insert, mem_singleton] at hu hw
      refine mem_filter.mpr ⟨mem_univ _, ?_, (mem_filter.mp hH).2⟩
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (huw rfl).elim
      · exact hφuw
      · exact hφuw.symm
      · exact (huw rfl).elim
    have hnat : (HomsCol h \ RainCol h).card ≤ V.choose 2 * (n * t ^ (V - 2)) :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (by
        calc ∑ S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2, (badPair S).card
            ≤ ∑ _S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2, n * t ^ (V - 2) :=
              Finset.sum_le_sum hpair_le
          _ = V.choose 2 * (n * t ^ (V - 2)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
                  Fintype.card_fin, smul_eq_mul]))
    exact_mod_cast (by linarith : (HomsCol h \ RainCol h).card ≤ V.choose 2 * n * t ^ (V - 2))
  have hRain_disj : (ColFam : Set _).PairwiseDisjoint RainCol := by
    intro h₁ _ h₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro φ h1 h2
    apply hne; funext i
    have htup : tupleOf i (h₁ i) = tupleOf i (h₂ i) := funext fun s => by
      have h1' := (mem_filter.mp (mem_filter.mp h1).1).2 _ _ ⟨i, s, rfl⟩
      have h2' := (mem_filter.mp (mem_filter.mp h2).1).2 _ _ ⟨i, s, rfl⟩
      rw [hcolOf_step h₁ i s] at h1'; rw [hcolOf_step h₂ i s] at h2'
      exact h1'.2.symm.trans h2'.2
    rcases catTuple_pair_inj (Nat.add_sub_of_le (ha_le i)) htup with ⟨h1e, h2e⟩
    exact Prod.ext h1e h2e
  have hRain_sub : ColFam.biUnion RainCol ⊆ rainbowEmbeddings c H := by
    intro φ hφ
    rcases mem_biUnion.mp hφ with ⟨h, hh, hφR⟩
    rcases mem_filter.mp hφR with ⟨hφH, hinj⟩
    have hcol := (mem_filter.mp hφH).2
    have hmem_h := Fintype.mem_piFinset.mp hh
    refine mem_filter.mpr ⟨mem_univ _, hinj, fun u₁ v₁ u₂ v₂ ha1 ha2 hce => ?_⟩
    rcases ha1 with ⟨i₁, s₁, hs1⟩
    rcases ha2 with ⟨i₂, s₂, hs2⟩
    have hc1 : c.color (φ u₁) (φ v₁) =
        c.color (φ (subdivNonUnifVertex v₀ q L ep i₁ s₁.castSucc))
                (φ (subdivNonUnifVertex v₀ q L ep i₁ s₁.succ)) := by
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have hc2 : c.color (φ u₂) (φ v₂) =
        c.color (φ (subdivNonUnifVertex v₀ q L ep i₂ s₂.castSucc))
                (φ (subdivNonUnifVertex v₀ q L ep i₂ s₂.succ)) := by
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have he1 := (hcol _ _ ⟨i₁, s₁, rfl⟩).2
    have he2 := (hcol _ _ ⟨i₂, s₂, rfl⟩).2
    rw [hcolOf_step h i₁ s₁] at he1; rw [hcolOf_step h i₂ s₂] at he2
    have hhh : tupleOf i₁ (h i₁) s₁ = tupleOf i₂ (h i₂) s₂ :=
      he1.symm.trans (hc1.symm.trans (hce.trans (hc2.trans he2)))
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have m1 := catTuple_mem_union (Nat.add_sub_of_le (ha_le i₁))
        (mem_product.mp (hmem_h i₁)).1 (mem_product.mp (hmem_h i₁)).2 s₁
      have m2 := catTuple_mem_union (Nat.add_sub_of_le (ha_le i₂))
        (mem_product.mp (hmem_h i₂)).1 (mem_product.mp (hmem_h i₂)).2 s₂
      rw [show catTuple _ (h i₁).1 (h i₁).2 s₁ = tupleOf i₁ (h i₁) s₁ from rfl, hhh] at m1
      rcases mem_union.mp m1 with ha1' | hb1' <;> rcases mem_union.mp m2 with ha2' | hb2'
      · exact Finset.disjoint_left.mp (hAA_disj i₁ i₂ hne) ha1' ha2'
      · exact Finset.disjoint_left.mp (hAB_cross i₁ i₂ hne) ha1' hb2'
      · exact Finset.disjoint_left.mp (hAB_cross i₂ i₁ (Ne.symm hne)) ha2' hb1'
      · exact Finset.disjoint_left.mp (hBB_disj i₁ i₂ hne) hb1' hb2'
    subst hi_eq
    have hinj_i := catTuple_inj_of_disjoint (Nat.add_sub_of_le (ha_le i₁)) (hAB_disj i₁)
      (mem_product.mp (hmem_h i₁)).1 (mem_product.mp (hmem_h i₁)).2
    have hs_eq : s₁ = s₂ := hinj_i hhh
    rw [hs1, hs2, hs_eq]
  have hsum_Rain : ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) -
      (K_tot : ℝ) * ((V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2)) ≤
      ((rainbowEmbeddings c H).card : ℝ) := by
    have h1 : ∑ h ∈ ColFam, ((RainCol h).card : ℝ) ≤ ((rainbowEmbeddings c H).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion hRain_disj).symm.trans_le (Finset.card_le_card hRain_sub)
    have h2 : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) - ((HomsCol h \ RainCol h).card : ℝ) ≤
        ((RainCol h).card : ℝ) := fun h _ => by
      have hsd := Finset.card_sdiff_add_card_inter (HomsCol h) (RainCol h)
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsd
      have : ((HomsCol h \ RainCol h).card : ℝ) + ((RainCol h).card : ℝ) =
          ((HomsCol h).card : ℝ) := by exact_mod_cast hsd
      linarith
    have h3 : ∑ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤
        (K_tot : ℝ) * ((V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2)) :=
      (Finset.sum_le_sum hNI_per).trans_eq (by
        rw [Finset.sum_const, hColFam_card, nsmul_eq_mul])
    have h4 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib] at h4
    linarith
  have hq_E : intTot L + q = E := intTot_add_q L (fun i => by have := hL2 i; omega)
  have hNI_half : (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
    have hexp_t : E = (V - 2) + (q + 2 - v₀) := by dsimp [V]; omega
    have hnt : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
      have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      linarith
    have hpow_n : (n : ℝ) ^ (q + 1 - v₀) ≤ ((m : ℝ) + 1) ^ (q + 1 - v₀) * (t : ℝ) ^ (q + 1 - v₀) := by
      calc _ ≤ (((m : ℝ) + 1) * (t : ℝ)) ^ (q + 1 - v₀) := pow_le_pow_left₀ hn_r.le hnt _
        _ = _ := mul_pow _ _ _
    have hV2 : (V.choose 2 : ℝ) ≤ (V : ℝ) ^ 2 := by
      have : V.choose 2 ≤ V * V := by
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left V (Nat.sub_le V 1))
      exact_mod_cast (by simpa [sq] using this : V.choose 2 ≤ V ^ 2)
    have ht_r' : (2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ (q + 1 - v₀) ≤ (t : ℝ) := by
      exact_mod_cast ht
    have hmain : (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * (n : ℝ) ^ (q + 1 - v₀) ≤
        (t : ℝ) ^ (q + 2 - v₀) := by
      calc _ ≤ (2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 *
              (((m : ℝ) + 1) ^ (q + 1 - v₀) * (t : ℝ) ^ (q + 1 - v₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hV2 (by positivity)) hpow_n
                (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ (q + 1 - v₀)) *
              (t : ℝ) ^ (q + 1 - v₀) := by ring
        _ ≤ (t : ℝ) * (t : ℝ) ^ (q + 1 - v₀) :=
              mul_le_mul_of_nonneg_right ht_r' (by positivity)
        _ = (t : ℝ) ^ (q + 2 - v₀) := by
              rw [show q + 2 - v₀ = (q + 1 - v₀) + 1 by omega, pow_succ']
    have hn_rel : (n : ℝ) ^ q = (n : ℝ) ^ (q - v₀) * (n : ℝ) ^ v₀ := by
      rw [← pow_add]; congr 1; omega
    have h1 := mul_le_mul_of_nonneg_right hmain (pow_nonneg ht_r.le (V - 2))
    rw [show (t : ℝ) ^ (q + 2 - v₀) * (t : ℝ) ^ (V - 2) = (t : ℝ) ^ E by
      rw [← pow_add, add_comm, ← hexp_t]] at h1
    rw [show (1 / 2 : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) =
        (t : ℝ) ^ E / (2 ^ (q + 2) * (n : ℝ) ^ (q - v₀)) by
          rw [hn_rel, show (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) * 2 by rw [pow_succ]]
          field_simp [hn_r.ne']]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (n : ℝ) * (n : ℝ) ^ (q - v₀) = (n : ℝ) ^ (q + 1 - v₀) := by
      rw [show q + 1 - v₀ = (q - v₀) + 1 by omega, pow_succ']
    calc (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) * ((2 : ℝ) ^ (q + 2) * (n : ℝ) ^ (q - v₀))
        = (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (q - v₀)) *
            (t : ℝ) ^ (V - 2) := by ring
      _ = (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * (n : ℝ) ^ (q + 1 - v₀) * (t : ℝ) ^ (V - 2) := by
            rw [h2]
      _ ≤ (t : ℝ) ^ E := h1
  have hK1 : (1 : ℝ) ≤ (K_tot : ℝ) := by exact_mod_cast hK_tot_pos
  have ht_lb : (n : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    linarith
  have hmain_lb : (1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ E)) * (n : ℝ) ^ V ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
    have htp : ((n : ℝ) / ((m : ℝ) + 1)) ^ E ≤ (t : ℝ) ^ E :=
      pow_le_pow_left₀ (by positivity) ht_lb _
    have hexp_n : (n : ℝ) ^ E * (n : ℝ) ^ v₀ = (n : ℝ) ^ V * (n : ℝ) ^ q := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [V]; omega
    calc (1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ E)) * (n : ℝ) ^ V
        = (1 / 2 : ℝ) * (((n : ℝ) / ((m : ℝ) + 1)) ^ E *
            ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
            rw [div_pow, pow_succ]
            have : (1 / 2 : ℝ) * ((n : ℝ) ^ E / ((m : ℝ) + 1) ^ E *
                ((n : ℝ) ^ v₀ / ((2 : ℝ) ^ (q + 1) * (n : ℝ) ^ q))) =
                ((n : ℝ) ^ E * (n : ℝ) ^ v₀) /
                ((2 : ℝ) ^ (q + 1) * 2 * ((m : ℝ) + 1) ^ E * (n : ℝ) ^ q) := by ring
            rw [this, hexp_n]; field_simp [hn_r.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
      _ ≤ (1 / 2 : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp (by positivity)) (by norm_num)
  have hcomb : (1 / 2 : ℝ) * ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) ≤
      ((rainbowEmbeddings c H).card : ℝ) := by
    have hK_mul := mul_le_mul_of_nonneg_right hNI_half hK_tot_r.le
    have h1 := mul_le_mul_of_nonneg_right hK1
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) *
        ((t : ℝ) ^ E * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))))
    linarith [hsum_Homs, hsum_Rain, hK_mul, h1]
  exact hmain_lb.trans hcomb

/-- **Positive Rainbow Density for Non-Uniform Subdivisions across `[E + 2q, 3E]`:** -/
theorem hasPositiveRainbowDensityAt_subdivNonUnif {v₀ q m : ℕ}
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (hm_lo : (∑ j : Fin q, L j) + 2 * q ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin q, L j) :
    HasPositiveRainbowDensityAt
      (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)) m :=
  ⟨1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (∑ j : Fin q, L j)), by positivity,
   2 ^ (q + 2) * (v₀ + intTot L) ^ 2 * (m + 1) ^ (q + 1 - v₀),
   fun _ ht c => card_rainbowEmbeddings_subdivNonUnif_lb c L ep hv0 hvq hloopless
     hL_min hL_quad hconn hm_lo hm_hi rfl ht⟩

/-- **Constant-Slack Non-Uniform Subdivisions for ALL `m ≥ E + 2q`:**
Bridges `m > 3E` via `ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3`. -/
theorem hasRainbow_subdivNonUnif_constant_slack {n m t v₀ q : ℕ} (c : BalancedColoring n m t)
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (hm : (∑ j : Fin q, L j) + 2 * q ≤ m) (hn : n = m * t + 1)
    (ht : 2 ^ (q + 2) * (v₀ + intTot L) ^ 2 * (m + 1) ^ (q + 1 - v₀) ≤ t) :
    HasRainbow c (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)) := by
  have hL2 : ∀ i, 2 ≤ L i := fun i => by have := hL_min i; omega
  by_cases h3 : m ≤ 3 * ∑ j : Fin q, L j
  · have hlb := card_rainbowEmbeddings_subdivNonUnif_lb c L ep hv0 hvq hloopless
      hL_min hL_quad hconn hm h3 hn ht
    have hpos : (0 : ℝ) <
        ((rainbowEmbeddings c (graphSubdivNonUnif v₀ q L ep hL2)).card : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      exact lt_of_lt_of_le (by positivity) hlb
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hpos) with ⟨f, hf⟩
    have hf' := (mem_filter.mp hf).2
    exact ⟨⟨f, hf'.1⟩, fun u1 v1 u2 v2 ha1 ha2 hc => hf'.2 u1 v1 u2 v2 ha1 ha2 hc⟩
  · have he := graphSubdivNonUnif_edgeFinset_card L ep hL2 hloopless
    have hq_E := intTot_add_q L (fun i => by have := hL2 i; omega)
    have ht1 : 1 ≤ t := le_trans (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _)
      (pow_pos (by omega) 2)) (pow_pos (Nat.succ_pos m) _)) ht
    exact Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3 c hn ht1
      (graphSubdivNonUnif v₀ q L ep hL2) (by rw [he]; omega)
      (graphSubdivNonUnif_backDeg_le_two (by omega) L ep hL2)
      (by rw [he]; omega)

theorem hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack {v₀ q m : ℕ}
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (hm : (∑ j : Fin q, L j) + 2 * q ≤ m) :
    HasBalancedRainbowPropertyAt
      (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)) m :=
  ⟨2 ^ (q + 2) * (v₀ + intTot L) ^ 2 * (m + 1) ^ (q + 1 - v₀),
   fun _ ht c => hasRainbow_subdivNonUnif_constant_slack c L ep hv0 hvq hloopless
     hL_min hL_quad hconn hm rfl ht⟩

theorem fc_hasRainbow_subdivNonUnif_constant_slack {v₀ q m : ℕ}
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (hm : (∑ j : Fin q, L j) + 2 * q ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)).Copy ⊤,
          FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L ep hv0 hvq hloopless
      hL_min hL_quad hconn hm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have := hL_min ⟨0, by omega⟩
    have : L ⟨0, by omega⟩ ≤ ∑ j : Fin q, L j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-! #### Concrete Non-Uniform Corollaries: `Θ(L₁,L₂,L₃)`, `K₄`, and `K₅`-Subdivisions -/

/-- **Unbalanced Theta Graph `Θ(L₀, L₁, L₂)` (`m ≥ E + 6`).** -/
theorem hasBalancedRainbowPropertyAt_theta_nonunif_add_6 {m : ℕ} (L : Fin 3 → ℕ)
    (hL_min : ∀ i : Fin 3, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 3, 360 * (∑ j : Fin 3, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 3, L j) + 6 ≤ m) :
    HasBalancedRainbowPropertyAt
      (graphSubdivNonUnif 2 3 L thetaEp (fun i => by have := hL_min i; omega)) m :=
  hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L thetaEp (by decide) (by decide)
    thetaEp_loopless hL_min (fun i => by have := hL_quad i; omega) thetaEp_connected (by omega)

theorem fc_hasRainbow_theta_nonunif_add_6 {m : ℕ} (L : Fin 3 → ℕ)
    (hL_min : ∀ i : Fin 3, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 3, 360 * (∑ j : Fin 3, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 3, L j) + 6 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdivNonUnif 2 3 L thetaEp (fun i => by have := hL_min i; omega)).Copy ⊤,
          FCIsRainbow f.toHom C :=
  fc_hasRainbow_subdivNonUnif_constant_slack L thetaEp (by decide) (by decide)
    thetaEp_loopless hL_min (fun i => by have := hL_quad i; omega) thetaEp_connected (by omega)

/-- **Unbalanced `K₄`-Subdivision (`m ≥ E + 12`).** -/
theorem hasBalancedRainbowPropertyAt_K4Subdiv_nonunif_add_12 {m : ℕ} (L : Fin 6 → ℕ)
    (hL_min : ∀ i : Fin 6, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 6, 720 * (∑ j : Fin 6, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 6, L j) + 12 ≤ m) :
    HasBalancedRainbowPropertyAt
      (graphSubdivNonUnif 4 6 L k4Ep (fun i => by have := hL_min i; omega)) m :=
  hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L k4Ep (by decide) (by decide)
    k4Ep_loopless hL_min (fun i => by have := hL_quad i; omega) k4Ep_connected (by omega)

theorem fc_hasRainbow_K4Subdiv_nonunif_add_12 {m : ℕ} (L : Fin 6 → ℕ)
    (hL_min : ∀ i : Fin 6, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 6, 720 * (∑ j : Fin 6, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 6, L j) + 12 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdivNonUnif 4 6 L k4Ep (fun i => by have := hL_min i; omega)).Copy ⊤,
          FCIsRainbow f.toHom C :=
  fc_hasRainbow_subdivNonUnif_constant_slack L k4Ep (by decide) (by decide)
    k4Ep_loopless hL_min (fun i => by have := hL_quad i; omega) k4Ep_connected (by omega)

/-- Edge list of the `K₅` base graph (all 10 pairs `0 ≤ a < b < 5`). -/
def k5Ep : Fin 10 → Fin 5 × Fin 5
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (0, 4)
  | 4 => (1, 2)
  | 5 => (1, 3)
  | 6 => (1, 4)
  | 7 => (2, 3)
  | 8 => (2, 4)
  | 9 => (3, 4)

lemma k5Ep_loopless : ∀ i : Fin 10, (k5Ep i).1 ≠ (k5Ep i).2 := by
  intro i; fin_cases i <;> decide

lemma k5Ep_connected : BaseConnected 5 10 k5Ep := by
  have h0 : ∀ a : Fin 5, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 10, k5Ep i = (x, y) ∨ k5Ep i = (y, x)) 0 a := fun a => by
    fin_cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨1, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨2, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨3, Or.inl rfl⟩
  have hsym : ∀ {x y : Fin 5}, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 10, k5Ep i = (x, y) ∨ k5Ep i = (y, x)) x y →
      Relation.ReflTransGen
        (fun x y => ∃ i : Fin 10, k5Ep i = (x, y) ∨ k5Ep i = (y, x)) y x := by
    intro x y h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      have hstep : Relation.ReflTransGen
          (fun x y => ∃ i : Fin 10, k5Ep i = (x, y) ∨ k5Ep i = (y, x)) _ _ :=
        match he with
        | ⟨i, Or.inl hi⟩ => Relation.ReflTransGen.single ⟨i, Or.inr hi⟩
        | ⟨i, Or.inr hi⟩ => Relation.ReflTransGen.single ⟨i, Or.inl hi⟩
      exact hstep.trans ih
  intro a b; exact (hsym (h0 a)).trans (h0 b)

/-- **Unbalanced `K₅`-Subdivision (`m ≥ E + 20`).** -/
theorem hasBalancedRainbowPropertyAt_K5Subdiv_nonunif_add_20 {m : ℕ} (L : Fin 10 → ℕ)
    (hL_min : ∀ i : Fin 10, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 10, 1200 * (∑ j : Fin 10, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 10, L j) + 20 ≤ m) :
    HasBalancedRainbowPropertyAt
      (graphSubdivNonUnif 5 10 L k5Ep (fun i => by have := hL_min i; omega)) m :=
  hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L k5Ep (by decide) (by decide)
    k5Ep_loopless hL_min (fun i => by have := hL_quad i; omega) k5Ep_connected (by omega)

theorem fc_hasRainbow_K5Subdiv_nonunif_add_20 {m : ℕ} (L : Fin 10 → ℕ)
    (hL_min : ∀ i : Fin 10, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin 10, 1200 * (∑ j : Fin 10, L j) ≤ (L i) ^ 2)
    (hm : (∑ j : Fin 10, L j) + 20 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdivNonUnif 5 10 L k5Ep (fun i => by have := hL_min i; omega)).Copy ⊤,
          FCIsRainbow f.toHom C :=
  fc_hasRainbow_subdivNonUnif_constant_slack L k5Ep (by decide) (by decide)
    k5Ep_loopless hL_min (fun i => by have := hL_quad i; omega) k5Ep_connected (by omega)

/-! ### Section 3 (Pillar B): Constant-Per-Component Slack `+3s` for 2-Regular Graphs -/

lemma cycleOff_unique_block {s : ℕ} (ks : Fin s → ℕ) (hs : 0 < s)
    (u : Fin (∑ i : Fin s, ks i)) :
    ∃! i : Fin s, cycleOff ks i ≤ u.val ∧ u.val < cycleOff ks i + ks i := by
  have hco : ∀ i : Fin s, cycleOff ks i = sliceOff ks i := fun _ => rfl
  have hex : ∃ i : Fin s, cycleOff ks i ≤ u.val ∧ u.val < cycleOff ks i + ks i := by
    let S := Finset.univ.filter fun i : Fin s => cycleOff ks i ≤ u.val
    have hSne : S.Nonempty := ⟨⟨0, hs⟩, mem_filter.mpr ⟨mem_univ _, by
      have h0 : cycleOff ks ⟨0, hs⟩ = 0 := by
        unfold cycleOff
        have : Finset.univ.filter (fun j : Fin s => j < ⟨0, hs⟩) = ∅ := by
          ext j; simp [Fin.lt_def]
        rw [this, Finset.sum_empty]
      rw [h0]; exact Nat.zero_le _⟩⟩
    let i := S.max' hSne
    refine ⟨i, (mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
    by_contra hge; push Not at hge
    by_cases hlast : i.val + 1 = s
    · have htot_eq : cycleOff ks i + ks i = ∑ j : Fin s, ks j := by
        have hf : Finset.univ.filter (fun j : Fin s => j < i) = Finset.univ.erase i := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
          exact ⟨fun h => ⟨ne_of_lt h, trivial⟩, fun ⟨hne, _⟩ => Fin.lt_def.mpr (by
            have := j.isLt; have : j.val ≠ i.val := fun e => hne (Fin.ext e); omega)⟩
        unfold cycleOff
        rw [hf, add_comm, Finset.add_sum_erase Finset.univ ks (mem_univ i)]
      have := u.isLt; omega
    · let i1 : Fin s := ⟨i.val + 1, by omega⟩
      have hstep : cycleOff ks i1 = cycleOff ks i + ks i := by
        have hf : Finset.univ.filter (fun j : Fin s => j < i1) =
            insert i (Finset.univ.filter (fun j : Fin s => j < i)) := by
          ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
          constructor
          · intro h; by_cases he : j = i
            · exact Or.inl he
            · exact Or.inr (Fin.lt_def.mpr (by
                have : j.val < i.val + 1 := h
                have : j.val ≠ i.val := fun e => he (Fin.ext e); omega))
          · rintro (rfl | h)
            · exact Fin.lt_def.mpr (by dsimp [i1]; omega)
            · exact Fin.lt_def.mpr (by have : j.val < i.val := h; dsimp [i1]; omega)
        unfold cycleOff; rw [hf, Finset.sum_insert (by simp), add_comm]
      have hle := Finset.le_max' S i1 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      have : i1.val ≤ i.val := hle; dsimp [i1] at this; omega
  rcases hex with ⟨i, h1, h2⟩
  refine ⟨i, ⟨h1, h2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := sliceOff_mono_step ks hlt; rw [← hco, ← hco] at this; omega
  · have := sliceOff_mono_step ks hgt; rw [← hco, ← hco] at this; omega

private lemma graphCycle_degree_eq_two' {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (graphCycle k).degree i = 2 := by
  let nxt : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne_np : nxt ≠ prv := by
    intro h; have hv := congrArg Fin.val h; dsimp [nxt, prv] at hv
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
    ext j; rw [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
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
          · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv
            omega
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

lemma graphDisjointCycles_degree_eq_two {s : ℕ} (ks : Fin s → ℕ) (hs : 0 < s)
    (hk : ∀ i : Fin s, 3 ≤ ks i) (u : Fin (∑ i : Fin s, ks i)) :
    (graphDisjointCycles ks).degree u = 2 := by
  have hu := cycleOff_unique_block ks hs u
  rcases hu.exists with ⟨i, hi1, hi2⟩
  let u' : Fin (ks i) := ⟨u.val - cycleOff ks i, Nat.sub_lt_left_of_lt_add hi1 hi2⟩
  have hbij : ((graphDisjointCycles ks).neighborFinset u).card =
      ((graphCycle (ks i)).neighborFinset u').card := by
    refine Finset.card_bij
      (fun v hv => ⟨v.val - cycleOff ks i, by
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨j, hj1, hj2, _, _, _⟩
        have hji : j = i := hu.unique ⟨hj1, hj2⟩ ⟨hi1, hi2⟩
        subst hji; omega⟩) ?_ ?_ ?_
    · intro v hv
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨j, hj1, hj2, hj3, hj4, hadj⟩
      have hji : j = i := hu.unique ⟨hj1, hj2⟩ ⟨hi1, hi2⟩
      subst hji
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
    · intro v₁ hv₁ v₂ hv₂ heq
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv₁ with ⟨j₁, h11, h12, h13, h14, _⟩
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv₂ with ⟨j₂, h21, h22, h23, h24, _⟩
      have hj1 : j₁ = i := hu.unique ⟨h11, h12⟩ ⟨hi1, hi2⟩
      have hj2 : j₂ = i := hu.unique ⟨h21, h22⟩ ⟨hi1, hi2⟩
      subst hj1; subst hj2
      have := congrArg Fin.val heq; dsimp at this; exact Fin.ext (by omega)
    · intro w hw
      have hw_lt : cycleOff ks i + w.val < ∑ j : Fin s, ks j :=
        lt_of_lt_of_le (Nat.add_lt_add_left w.isLt _) (sliceOff_add_le ks i)
      let v : Fin (∑ j : Fin s, ks j) := ⟨cycleOff ks i + w.val, hw_lt⟩
      refine ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr
        ⟨i, hi1, hi2, by dsimp [v]; omega, by dsimp [v]; have := w.isLt; omega, ?_⟩,
        Fin.ext (by dsimp [v]; omega)⟩
      have hweq : (⟨v.val - cycleOff ks i, by dsimp [v]; have := w.isLt; omega⟩ : Fin (ks i)) = w :=
        Fin.ext (by dsimp [v]; omega)
      rw [hweq]; exact (SimpleGraph.mem_neighborFinset _ _ _).mp hw
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
      SimpleGraph.card_neighborFinset_eq_degree, graphCycle_degree_eq_two' (hk i) u']

lemma graphDisjointCycles_edgeFinset_card {s : ℕ} (ks : Fin s → ℕ)
    (hk : ∀ i : Fin s, 3 ≤ ks i) :
    (graphDisjointCycles ks).edgeFinset.card = ∑ i : Fin s, ks i := by
  by_cases hs : s = 0
  · subst hs
    have hbot : graphDisjointCycles ks = ⊥ := by ext u; exact Fin.elim0 (by simpa using u)
    simp [hbot]
  · have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (graphDisjointCycles ks)
    rw [Finset.sum_congr rfl fun u _ => graphDisjointCycles_degree_eq_two ks (by omega) hk u,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    omega

lemma graphDisjointCycles_backDeg_le_two {s : ℕ} (ks : Fin s → ℕ) (hs : 0 < s)
    (hk : ∀ i : Fin s, 3 ≤ ks i) (u : Fin (∑ i : Fin s, ks i)) :
    Erdos811.LinearDegeneracy.backDeg (graphDisjointCycles ks) u ≤ 2 := by
  calc Erdos811.LinearDegeneracy.backDeg (graphDisjointCycles ks) u
      ≤ ((graphDisjointCycles ks).neighborFinset u).card :=
        Finset.card_le_card fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (mem_filter.mp hv).2.2.symm
    _ = (graphDisjointCycles ks).degree u := SimpleGraph.card_neighborFinset_eq_degree _ _
    _ = 2 := graphDisjointCycles_degree_eq_two ks hs hk u

/-! #### Analytical Bound for Pillar B: `s² * ubF2 m a * ubF1 m k₂ < 1 / 4` -/

private lemma ubF1_le_301_200 {m k2 : ℕ} (hm_min : 64006 ≤ m) (hk2_min : 16000 ≤ k2)
    (hk2_hi : 2 * k2 ≤ m) :
    ubF1 m k2 ≤ (301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ)) := by
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have hk2_r : (16000 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_min
  have h2k2_r : 2 * (k2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk2_hi
  unfold ubF1
  set u1 : ℕ := m - k2 + 1
  have hu1_eq : (u1 : ℝ) = (m : ℝ) - (k2 : ℝ) + 1 := by
    change ((m - k2 + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
  have hu1_ge : (32004 : ℝ) ≤ (u1 : ℝ) := by linarith
  have hu1_ge_m2 : (m : ℝ) / 2 ≤ (u1 : ℝ) := by linarith
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
  have ht0 : ((m : ℝ) + 1) / ((k2 : ℝ) + 1) ≤ (m : ℝ) / (k2 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith
  have hk_rat : (k2 : ℝ) / ((k2 : ℝ) + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hu_rat : (u1 : ℝ) / ((u1 : ℝ) - 1) ≤ 1001 / 1000 :=
    (div_sub_anti' (by norm_num) hu1_ge).trans (by norm_num)
  have hez : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤
      1002 / 1000 := by
    have h1 : ((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ) ≤ 1 := by rw [div_le_one hu1_pos]; linarith
    have h2 : (m : ℝ) / ((m : ℝ) - 1) ≤ 1001 / 1000 :=
      (div_sub_anti' (by norm_num) hm_r).trans (by norm_num)
    have h3 : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) ≤ 1001 / 1000 := by
      rw [show ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) =
          (((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ)) * ((m : ℝ) / ((m : ℝ) - 1)) by rw [div_mul_div_comm]]
      exact (mul_le_mul h1 h2 (div_nonneg (by linarith) (by linarith)) (by norm_num)).trans (by norm_num)
    have h4 : 1 / (m : ℝ) ≤ 1 / 1000 := by
      exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r).trans (by norm_num)
    linarith
  have hez_nn : 0 ≤ ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_pos hu1_pos (by linarith)).le) (div_nonneg (by norm_num) (by linarith))
  have ht1 : ((k2 : ℝ) / ((k2 : ℝ) + 1)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
      (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) ≤ 101 / 100 := by
    calc _ ≤ 1 * (1001 / 1000) * (1002 / 1000) :=
          mul_le_mul (mul_le_mul hk_rat hu_rat (div_nonneg hu1_pos.le (by linarith)) (by norm_num))
            hez hez_nn (by norm_num)
      _ ≤ 101 / 100 := by norm_num
  have hhalf : (101 / 100 : ℝ) ≤ (101 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ)) := by
    have : (2 : ℝ) ≤ (m : ℝ) / (k2 : ℝ) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  linarith

private lemma ubF2_2reg_moments {s a m : ℕ} (hs : 2 ≤ s) (ha_min : 16000 ≤ a)
    (hm_min : 64006 ≤ m) (h2sa : 2 * s * a ≤ m) (hm_s3 : 8000 * s ^ 3 ≤ m) :
    let u2 : ℕ := m - a + 2
    let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
    let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
    let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
    let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
    0 ≤ et4 ∧ 0 ≤ ef4 ∧
    ef4 / (u2 : ℝ) ^ 4 ≤ (267 / 200 : ℝ) / (s : ℝ) ^ 2 ∧
    op2 ≤ (1001 / 1000 : ℝ) ^ 2 := by
  intro u2 p1 p2 op2 et4 ef4
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ha_r : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have h2sa_r : 2 * (s : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2sa
  have hm_s3_r : 8000 * (s : ℝ) ^ 3 ≤ (m : ℝ) := by exact_mod_cast hm_s3
  have h4a : 4 * a ≤ m := by nlinarith
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (a : ℝ) + 2 := by
    change ((m - a + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; rfl
  have hu2_ge : 3 * (m : ℝ) / 4 ≤ (u2 : ℝ) := by nlinarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hp1_nn : 0 ≤ p1 := div_nonneg hu2_pos.le (by linarith)
  have hp2_nn : 0 ≤ p2 := div_nonneg
    (mul_nonneg (mul_nonneg (mul_nonneg hu2_pos.le (by linarith)) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
  have het4_nn : 0 ≤ et4 :=
    mul_nonneg (add_nonneg (mul_nonneg hp1_nn (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (sq_nonneg _)) (by linarith)))
      (sq_nonneg _)
  have hef4_nn : 0 ≤ ef4 :=
    add_nonneg (mul_nonneg hp1_nn (pow_nonneg (by linarith) 3))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (pow_nonneg (by linarith) 3))
        (by linarith))
  have hmu : (m : ℝ) / (u2 : ℝ) ≤ 4 / 3 := by rw [div_le_iff₀ hu2_pos]; linarith
  have hmu2_u2 : ((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ) ≤ 2 / (3 * (s : ℝ)) := by
    rw [div_le_div_iff₀ hu2_pos (by linarith)]; nlinarith
  have hp1_ub : p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 ≤ (1 / 3000 : ℝ) / (s : ℝ) ^ 2 := by
    rw [show p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 = ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) by
      dsimp [p1]; field_simp [hu2_pos.ne', (show (m : ℝ) ≠ 0 by linarith)]]
    have h1 : ((m : ℝ) / (u2 : ℝ)) ^ 3 ≤ 64 / 27 :=
      (pow_le_pow_left₀ (by positivity) hmu 3).trans (by norm_num)
    calc ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ)
        ≤ (64 / 27) / (8000 * (s : ℝ) ^ 3) :=
          (div_le_div_of_nonneg_right h1 (by linarith)).trans
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm_s3_r)
      _ ≤ (64 / 27) / (8000 * 2 * (s : ℝ) ^ 2) := by
          refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
          nlinarith [sq_nonneg (s : ℝ)]
      _ ≤ (1 / 3000 : ℝ) / (s : ℝ) ^ 2 := by
          rw [show (64 / 27 : ℝ) / (8000 * 2 * (s : ℝ) ^ 2) =
              ((64 / 27) / 16000) / (s : ℝ) ^ 2 by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
  have h3p2_ub : 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 ≤
      (4004 / 3000 : ℝ) / (s : ℝ) ^ 2 := by
    have hrew : 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 =
        3 * ((m : ℝ) ^ 2 / (((m : ℝ) - 2) * ((m : ℝ) - 3))) *
        ((((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2) *
        (((u2 : ℝ) - 1) / (u2 : ℝ)) := by
      dsimp [p2]; field_simp [hu2_pos.ne', (show (m : ℝ) ≠ 0 by linarith),
        (show (m : ℝ) - 1 ≠ 0 by linarith), (show (m : ℝ) - 2 ≠ 0 by linarith),
        (show (m : ℝ) - 3 ≠ 0 by linarith)]
    rw [hrew]
    have hf1 : (m : ℝ) ^ 2 / (((m : ℝ) - 2) * ((m : ℝ) - 3)) ≤ 1001 / 1000 := by
      rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]; nlinarith
    have hf2 : (((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2 ≤
        4 / (9 * (s : ℝ) ^ 2) := by
      have hnum : ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1) ≤ ((m : ℝ) - (u2 : ℝ)) ^ 2 := by
        nlinarith
      calc _ ≤ ((m : ℝ) - (u2 : ℝ)) ^ 2 / (u2 : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = (((m : ℝ) - (u2 : ℝ)) / (u2 : ℝ)) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ (2 / (3 * (s : ℝ))) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by linarith only [hu2_eq, ha_r]) hu2_pos.le) hmu2_u2 2
        _ = 4 / (9 * (s : ℝ) ^ 2) := by rw [div_pow]; ring
    have hf3 : ((u2 : ℝ) - 1) / (u2 : ℝ) ≤ 1 := by rw [div_le_one hu2_pos]; linarith
    calc _ ≤ 3 * (1001 / 1000) * (4 / (9 * (s : ℝ) ^ 2)) * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num))
            hf2 (div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)) (by norm_num))
            hf3 (div_nonneg (by linarith) hu2_pos.le)
            (mul_nonneg (mul_nonneg (by norm_num) (by norm_num)) (by positivity))
      _ = (4004 / 3000 : ℝ) / (s : ℝ) ^ 2 := by ring
  have hef4_ub : ef4 / (u2 : ℝ) ^ 4 ≤ (267 / 200 : ℝ) / (s : ℝ) ^ 2 := by
    rw [show ef4 / (u2 : ℝ) ^ 4 = p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 +
        3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 by dsimp [ef4]; ring]
    exact (add_le_add hp1_ub h3p2_ub).trans (by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
  have hop2_ub : op2 ≤ (1001 / 1000 : ℝ) ^ 2 := by
    have hinv : (1 : ℝ) / (m : ℝ) ≤ 1 / 64006 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
    exact pow_le_pow_left₀ (add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith only [hm_r])))
      (by linarith only [hinv]) 2
  exact ⟨het4_nn, hef4_nn, hef4_ub, hop2_ub⟩

private lemma ubF2_2reg_prod_piece {s a k2 m : ℕ}
    (hs : 2 ≤ s) (ha_min : 16000 ≤ a) (hk2_min : 16000 ≤ k2) (hm_min : 64006 ≤ m)
    (h2sa : 2 * s * a ≤ m) (h1000s4 : 1000 * s ^ 4 ≤ k2) (hm_s3 : 8000 * s ^ 3 ≤ m)
    (hsqrt_m_k2 : Real.sqrt (m : ℝ) / (k2 : ℝ) ≤ 1 / 31) :
    let u2 : ℕ := m - a + 2
    let p1 : ℝ := (u2 : ℝ) / (m : ℝ)
    let p2 : ℝ := ((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
      ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))
    let op2 : ℝ := (1 + 1 / (m : ℝ)) ^ 2
    let et4 : ℝ := (p1 * (m : ℝ) ^ 2 + 3 * p2 * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) * op2
    let ef4 : ℝ := p1 * (m : ℝ) ^ 3 + 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1)
    let ez2 : ℝ := ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)
    let P : ℝ :=
      (17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 +
      (17 / 16) * (17 / (m : ℝ)) * Real.sqrt et4 / (u2 : ℝ) ^ 2 +
      (17 / 16) * (17 / (m : ℝ) ^ 2) * ez2 +
      (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))
    0 ≤ P ∧ (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * P ≤ 49 / 1000 := by
  intro u2 p1 p2 op2 et4 ef4 ez2 P
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ha_r : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hk2_r : (16000 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_min
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have h2sa_r : 2 * (s : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2sa
  have h1000s4_r : 1000 * (s : ℝ) ^ 4 ≤ (k2 : ℝ) := by exact_mod_cast h1000s4
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (a : ℝ) + 2 := by
    change ((m - a + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by nlinarith)]; push_cast; rfl
  have hu2_ge : 3 * (m : ℝ) / 4 ≤ (u2 : ℝ) := by nlinarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hmom := ubF2_2reg_moments hs ha_min hm_min h2sa hm_s3
  have het4_eq : et4 = op2 / (m : ℝ) * ef4 := by
    dsimp [et4, ef4]; field_simp [(show (m : ℝ) ≠ 0 by linarith)]
  have hs2_k2 : (s : ℝ) ^ 2 / (k2 : ℝ) ≤ 1 / 4000 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith [sq_nonneg (s : ℝ)]
  have hs_k2 : (s : ℝ) / (k2 : ℝ) ≤ 1 / 8000 := by
    have hs3 : (8 : ℝ) ≤ (s : ℝ) ^ 3 := by
      have : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs_r]
      nlinarith only [hs_r, this]
    rw [div_le_div_iff₀ (by linarith only [hk2_r]) (by norm_num)]
    have h1 : 8 * (s : ℝ) ≤ (s : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right hs3 (by linarith only [hs_r] : (0 : ℝ) ≤ (s : ℝ))
      linarith only [this, show (s : ℝ) ^ 3 * (s : ℝ) = (s : ℝ) ^ 4 by ring]
    linarith only [h1, h1000s4_r]
  have hsqrt_op2 : Real.sqrt op2 ≤ 1001 / 1000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, hmom.2.2.2⟩
  have hez2_nn : 0 ≤ ez2 :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_pos hu2_pos (by linarith)).le) (div_nonneg (by norm_num) (by linarith))
  have hez2_ub : ez2 ≤ 2 := by
    have h1 : ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) ≤ 1 := by
      rw [div_le_one (mul_pos hu2_pos (by linarith))]; nlinarith
    have h2 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    dsimp [ez2]; linarith
  have hP_nn : 0 ≤ P := by dsimp [P]; positivity
  -- Part 1: `(s² m / k₂) * (17/16)² * √et4 * √ef4 / u2⁴`
  have hp1 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      ((17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4) ≤
      (17 / 16) * (17 / 16) * (1001 / 1000) * (267 / 200) * (1 / 31) := by
    have hsq : Real.sqrt et4 * Real.sqrt ef4 = Real.sqrt op2 * ef4 / Real.sqrt (m : ℝ) := by
      rw [het4_eq, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity),
          mul_assoc, Real.mul_self_sqrt hmom.2.1]; ring
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hrew : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
        ((17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4) =
        (17 / 16) * (17 / 16) * Real.sqrt op2 * ((s : ℝ) ^ 2 * (ef4 / (u2 : ℝ) ^ 4)) *
        (Real.sqrt (m : ℝ) / (k2 : ℝ)) := by
      rw [show (17 / 16 : ℝ) * (17 / 16) * Real.sqrt et4 * Real.sqrt ef4 =
          (17 / 16) * (17 / 16) * (Real.sqrt et4 * Real.sqrt ef4) by ring, hsq]
      have hms : (m : ℝ) = Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        (Real.mul_self_sqrt (by linarith : (0 : ℝ) ≤ (m : ℝ))).symm
      field_simp [hsqrt_m_pos.ne', (show (k2 : ℝ) ≠ 0 by linarith), hu2_pos.ne']
      rw [sq, ← hms]; ring
    have hsf : (s : ℝ) ^ 2 * (ef4 / (u2 : ℝ) ^ 4) ≤ 267 / 200 := by
      have := mul_le_mul_of_nonneg_left hmom.2.2.1 (sq_nonneg (s : ℝ))
      rwa [mul_div_cancel₀ _ (show (s : ℝ) ^ 2 ≠ 0 by positivity)] at this
    rw [hrew]
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_op2 (by norm_num))
      hsf (mul_nonneg (sq_nonneg _) (div_nonneg hmom.2.1 (by positivity))) (by norm_num))
      hsqrt_m_k2 (div_nonneg (Real.sqrt_nonneg _) (by linarith)) (by norm_num)
  -- Part 2: `(s² m / k₂) * (17/16) * (17/m) * √et4 / u2²`
  have hp2 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      ((17 / 16 : ℝ) * (17 / (m : ℝ)) * Real.sqrt et4 / (u2 : ℝ) ^ 2) ≤
      (17 / 16) * 17 * (12 / 10) * (1 / (8000 * 250)) := by
    have hsqrt_m_ge : (250 : ℝ) ≤ Real.sqrt (m : ℝ) :=
      Real.le_sqrt_of_sq_le (by linarith : (250 : ℝ) ^ 2 ≤ (m : ℝ))
    have hsqrt_m_pos : 0 < Real.sqrt (m : ℝ) := by linarith
    have hse : (s : ℝ) * (Real.sqrt et4 / (u2 : ℝ) ^ 2) ≤ (12 / 10) / Real.sqrt (m : ℝ) := by
      rw [show (s : ℝ) * (Real.sqrt et4 / (u2 : ℝ) ^ 2) =
          Real.sqrt (op2 * ((s : ℝ) ^ 2 * (ef4 / (u2 : ℝ) ^ 4))) / Real.sqrt (m : ℝ) by
        rw [← Real.sqrt_div (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (div_nonneg hmom.2.1 (by positivity)))),
            show op2 * ((s : ℝ) ^ 2 * (ef4 / (u2 : ℝ) ^ 4)) / (m : ℝ) =
              ((s : ℝ) / (u2 : ℝ) ^ 2) ^ 2 * et4 by rw [het4_eq]; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring]
      refine div_le_div_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩) hsqrt_m_pos.le
      have hsf : (s : ℝ) ^ 2 * (ef4 / (u2 : ℝ) ^ 4) ≤ 267 / 200 := by
        have := mul_le_mul_of_nonneg_left hmom.2.2.1 (sq_nonneg (s : ℝ))
        rwa [mul_div_cancel₀ _ (show (s : ℝ) ^ 2 ≠ 0 by positivity)] at this
      exact (mul_le_mul hmom.2.2.2 hsf (mul_nonneg (sq_nonneg _) (div_nonneg hmom.2.1 (by positivity))) (by norm_num)).trans (by norm_num)
    have hrew : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
        ((17 / 16 : ℝ) * (17 / (m : ℝ)) * Real.sqrt et4 / (u2 : ℝ) ^ 2) =
        (17 / 16) * 17 * ((s : ℝ) * (Real.sqrt et4 / (u2 : ℝ) ^ 2)) * ((s : ℝ) / (k2 : ℝ)) := by
      field_simp [(show (m : ℝ) ≠ 0 by linarith), (show (k2 : ℝ) ≠ 0 by linarith), hu2_pos.ne']
    rw [hrew]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hse (by norm_num)) hs_k2
      (by positivity) (by positivity)).trans ?_
    rw [show (17 / 16 : ℝ) * 17 * ((12 / 10) / Real.sqrt (m : ℝ)) * (1 / 8000) =
        (17 / 16) * 17 * (12 / 10) * (1 / (8000 * Real.sqrt (m : ℝ))) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)) (by norm_num)
  -- Part 3: `(s² m / k₂) * (17/16) * (17/m²) * ez2`
  have hp3 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * ((17 / 16 : ℝ) * (17 / (m : ℝ) ^ 2) * ez2) ≤
      (17 / 16) * 34 * (1 / (64000 * 4000)) := by
    rw [show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * ((17 / 16 : ℝ) * (17 / (m : ℝ) ^ 2) * ez2) =
        (17 / 16) * (17 * ez2) * (1 / (m : ℝ)) * ((s : ℝ) ^ 2 / (k2 : ℝ)) by
      field_simp [(show (m : ℝ) ≠ 0 by linarith), (show (k2 : ℝ) ≠ 0 by linarith)]]
    exact (mul_le_mul
      (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : 17 * ez2 ≤ 34) (by norm_num))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith : (64000 : ℝ) ≤ (m : ℝ)))
        (by positivity) (by norm_num))
      hs2_k2 (by positivity) (by norm_num)).trans (by norm_num)
  -- Part 4: `(s² m / k₂) * (17/m²) * (17/m)`
  have hp4 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * ((17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))) ≤
      289 * (1 / (64000 * 64000 * 4000)) := by
    rw [show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * ((17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))) =
        289 * (1 / (m : ℝ) ^ 2) * ((s : ℝ) ^ 2 / (k2 : ℝ)) by
      field_simp [(show (m : ℝ) ≠ 0 by linarith), (show (k2 : ℝ) ≠ 0 by linarith)]; ring]
    have hm2 : (64000 : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm2) (by norm_num))
      hs2_k2 (by positivity) (by norm_num)).trans (by norm_num)
  refine ⟨hP_nn, ?_⟩
  dsimp only [P]
  rw [mul_add, mul_add, mul_add]
  linarith [hp1, hp2, hp3, hp4]

private lemma s_sq_ubF2_t0_t1 {s a k2 m : ℕ}
    (hs : 2 ≤ s) (ha_min : 16000 ≤ a) (hk2_min : 16000 ≤ k2) (hm_min : 64006 ≤ m)
    (h2sa : 2 * s * a ≤ m) (h1000s4 : 1000 * s ^ 4 ≤ k2)
    (hrat_t0 : (s : ℝ) ^ 2 * (m : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (k2 : ℝ)) ≤ 729 / 20000) :
    let r1 : ℕ := a + 2
    let u1 : ℕ := m - a + 1
    (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (((m : ℝ) + 1) / (r1.choose 2 : ℝ)) ≤
      (2001 / 1000) * (729 / 20000) ∧
    (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      ((2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
       (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) ≤
      6 / 4000 := by
  intro r1 u1
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ha_r : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hk2_r : (16000 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_min
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith only [ha_r]
  have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by linarith only [hk2_r]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_r]
  have h2sa_r : 2 * (s : ℝ) * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h2sa
  have h1000s4_r : 1000 * (s : ℝ) ^ 4 ≤ (k2 : ℝ) := by exact_mod_cast h1000s4
  have h4a : 4 * a ≤ m := by nlinarith only [hs, h2sa]
  have hu1_eq : (u1 : ℝ) = (m : ℝ) - (a : ℝ) + 1 := by
    change ((m - a + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega : a ≤ m), Nat.cast_one]
  have hu1_ge : 3 * (m : ℝ) / 4 ≤ (u1 : ℝ) := by
    have h4ar : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4a
    linarith only [hu1_eq, h4ar]
  have hu1_48 : (48000 : ℝ) ≤ (u1 : ℝ) := by linarith only [hu1_ge, hm_r]
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith only [hu1_48]
  have hcr1_eq : (r1.choose 2 : ℝ) = ((a : ℝ) + 2) * ((a : ℝ) + 1) / 2 := by
    have h : r1.choose 2 * 2 = r1 * (r1 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self r1).two_dvd]
    have hR : (r1.choose 2 : ℝ) * 2 = (r1 : ℝ) * ((r1 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have hr1 : (r1 : ℝ) = (a : ℝ) + 2 := by change ((a + 2 : ℕ) : ℝ) = _; push_cast; rfl
    have hr1m : ((r1 - 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by change ((a + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hr1, hr1m] at hR; linarith only [hR]
  have hcr1_lb : (a : ℝ) ^ 2 / 2 ≤ (r1.choose 2 : ℝ) := by
    rw [hcr1_eq]
    have hx : ((a : ℝ) + 2) * ((a : ℝ) + 1) = (a : ℝ) ^ 2 + 3 * (a : ℝ) + 2 := by ring
    linarith only [hx, ha_r]
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by linarith only [hcr1_lb, sq_pos_of_pos ha_pos]
  have hs2_k2 : (s : ℝ) ^ 2 / (k2 : ℝ) ≤ 1 / 4000 := by
    rw [div_le_div_iff₀ hk2_pos (by norm_num)]
    have hs2_ge : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs_r]
    have hs4 : 4 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right hs2_ge (sq_nonneg (s : ℝ))
      linarith only [this, show (s : ℝ) ^ 2 * (s : ℝ) ^ 2 = (s : ℝ) ^ 4 by ring]
    linarith only [hs4, h1000s4_r]
  have hsmk_nn : 0 ≤ (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg hm_pos.le hk2_pos.le)
  have hp0 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (((m : ℝ) + 1) / (r1.choose 2 : ℝ)) ≤
      (2001 / 1000) * (729 / 20000) := by
    have hm1 : ((m : ℝ) + 1) / (r1.choose 2 : ℝ) ≤ (2001 / 1000) * ((m : ℝ) / (a : ℝ) ^ 2) := by
      rw [div_le_iff₀ hcr1_pos]
      have h1 : (m : ℝ) + 1 ≤ (2001 / 2000) * (m : ℝ) := by linarith only [hm_r]
      have h2 : (2001 / 2000) * (m : ℝ) = (2001 / 1000) * ((m : ℝ) / (a : ℝ) ^ 2) * ((a : ℝ) ^ 2 / 2) := by
        field_simp [ha_pos.ne']; ring
      exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left hcr1_lb
        (mul_nonneg (by norm_num) (div_nonneg hm_pos.le (sq_nonneg _))))
    calc _ ≤ (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * ((2001 / 1000) * ((m : ℝ) / (a : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hm1 hsmk_nn
      _ = (2001 / 1000) * ((s : ℝ) ^ 2 * (m : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (k2 : ℝ))) := by ring
      _ ≤ (2001 / 1000) * (729 / 20000) := mul_le_mul_of_nonneg_left hrat_t0 (by norm_num)
  have hp1 : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      ((2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
       (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) ≤
      6 / 4000 := by
    have hcoef : 2 * (a : ℝ) / (r1.choose 2 : ℝ) ≤ 4 / (a : ℝ) := by
      rw [div_le_div_iff₀ hcr1_pos ha_pos]
      have hx : 4 * ((a : ℝ) ^ 2 / 2) = 2 * (a : ℝ) * (a : ℝ) := by ring
      linarith only [hcr1_lb, hx]
    have hu1_rat : (u1 : ℝ) / ((u1 : ℝ) - 1) ≤ 1001 / 1000 :=
      (div_sub_anti' (by norm_num) hu1_48).trans (by norm_num)
    have hm1 : (m : ℝ) / ((m : ℝ) - 1) ≤ 1001 / 1000 :=
      (div_sub_anti' (by norm_num) hm_r).trans (by norm_num)
    have hmu1 : ((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ) ≤ (4 / 3) * ((a : ℝ) / (m : ℝ)) := by
      rw [show (4 / 3) * ((a : ℝ) / (m : ℝ)) = (4 * (a : ℝ)) / (3 * (m : ℝ)) by ring,
          div_le_div_iff₀ hu1_pos (by linarith only [hm_pos])]
      nlinarith only [hu1_eq, hu1_ge, hm_pos]
    have hez1 : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤
        (149 / 100 : ℝ) * ((a : ℝ) / (m : ℝ)) := by
      have h1 : ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) ≤
          (4 / 3) * (1001 / 1000) * ((a : ℝ) / (m : ℝ)) := by
        rw [show ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) =
            (((m : ℝ) - (u1 : ℝ)) / (u1 : ℝ)) * ((m : ℝ) / ((m : ℝ) - 1)) by rw [div_mul_div_comm]]
        exact (mul_le_mul hmu1 hm1 (div_nonneg hm_pos.le (by linarith only [hm_r]))
          (mul_nonneg (by norm_num) (div_nonneg ha_pos.le hm_pos.le))).trans_eq (by ring)
      have h2 : 1 / (m : ℝ) ≤ (1 / 16000) * ((a : ℝ) / (m : ℝ)) := by
        rw [show (1 / 16000 : ℝ) * ((a : ℝ) / (m : ℝ)) = ((a : ℝ) / 16000) / (m : ℝ) by ring]
        exact div_le_div_of_nonneg_right (by linarith only [ha_r]) hm_pos.le
      have hnn : 0 ≤ (a : ℝ) / (m : ℝ) := div_nonneg ha_pos.le hm_pos.le
      linarith only [h1, h2, hnn]
    have hez_nn : 0 ≤ ((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) :=
      add_nonneg (div_nonneg (mul_nonneg (by linarith only [hu1_eq, ha_r]) hm_pos.le)
        (mul_pos hu1_pos (by linarith only [hm_r])).le) (div_nonneg (by norm_num) hm_pos.le)
    have ht1_le : (2 * (a : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
        (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) ≤
        6 / (m : ℝ) := by
      calc _ ≤ (4 / (a : ℝ)) * ((1001 / 1000) * ((149 / 100) * ((a : ℝ) / (m : ℝ)))) := by
            rw [mul_assoc]
            exact mul_le_mul hcoef (mul_le_mul hu1_rat hez1 hez_nn (by norm_num))
              (mul_nonneg (div_nonneg hu1_pos.le (by linarith only [hu1_48])) hez_nn)
              (div_nonneg (by norm_num) ha_pos.le)
        _ = (4 * (1001 / 1000) * (149 / 100)) / (m : ℝ) := by
            field_simp [ha_pos.ne', hm_pos.ne']
        _ ≤ 6 / (m : ℝ) := div_le_div_of_nonneg_right (by norm_num) hm_pos.le
    exact (mul_le_mul_of_nonneg_left ht1_le hsmk_nn).trans (by
      rw [show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (6 / (m : ℝ)) =
          6 * ((s : ℝ) ^ 2 / (k2 : ℝ)) by field_simp [hm_pos.ne']]
      linarith only [hs2_k2])
  exact ⟨hp0, hp1⟩

private lemma s_sq_ubF2_t2 {s a k2 m : ℕ}
    (hs : 2 ≤ s) (ha_min : 16000 ≤ a) (hk2_min : 16000 ≤ k2) (hm_min : 64006 ≤ m)
    (h2sa : 2 * s * a ≤ m) (h1000s4 : 1000 * s ^ 4 ≤ k2) (hm_s3 : 8000 * s ^ 3 ≤ m)
    (hsqrt_m_k2 : Real.sqrt (m : ℝ) / (k2 : ℝ) ≤ 1 / 31) :
    let r1 : ℕ := a + 2
    let u2 : ℕ := m - a + 2
    let P : ℝ :=
      (17 / 16 : ℝ) * (17 / 16) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) *
        Real.sqrt ((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 3 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 3 * ((m : ℝ) - 1)) /
        (u2 : ℝ) ^ 4 +
        (17 / 16) * (17 / (m : ℝ)) *
        Real.sqrt (((u2 : ℝ) / (m : ℝ) * (m : ℝ) ^ 2 +
          3 * (((u2 : ℝ) * ((u2 : ℝ) - 1) * ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) /
            ((m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) * ((m : ℝ) - 3))) * (m : ℝ) ^ 2 * ((m : ℝ) - 1)) *
          (1 + 1 / (m : ℝ)) ^ 2) / (u2 : ℝ) ^ 2 +
        (17 / 16) * (17 / (m : ℝ) ^ 2) *
          (((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) +
        (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ))
    (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      (((a.choose 2 : ℝ) / (r1.choose 2 : ℝ)) *
        (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
         ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
         ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
          17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2))) ≤
      4 / 4000 + (1001 / 1000) * ((17 / 16) * (1001 / 1000) * (49 / 1000) + 31 / 4000) := by
  intro r1 u2 P
  have hs_r : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ha_r : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
  have hk2_r : (16000 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_min
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by linarith only [hk2_r]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_r]
  have h1000s4_r : 1000 * (s : ℝ) ^ 4 ≤ (k2 : ℝ) := by exact_mod_cast h1000s4
  have h4a : 4 * a ≤ m := by nlinarith only [hs, h2sa]
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (a : ℝ) + 2 := by
    change ((m - a + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub (by omega : a ≤ m)]; push_cast; rfl
  have hu2_ge : 3 * (m : ℝ) / 4 + 2 ≤ (u2 : ℝ) := by
    have h4ar : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4a
    linarith only [hu2_eq, h4ar]
  have hu2_48 : (48000 : ℝ) ≤ (u2 : ℝ) := by linarith only [hu2_ge, hm_r]
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith only [hu2_48]
  have hu2m1_pos : (0 : ℝ) < (u2 : ℝ) - 1 := by linarith only [hu2_48]
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (show 2 ≤ r1 by dsimp [r1]; omega)
  have hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2 := by
    have h : (u2 - 2).choose 2 * 2 = (u2 - 2) * (u2 - 2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (u2 - 2)).two_dvd]
    have hR : ((u2 - 2).choose 2 : ℝ) * 2 = ((u2 - 2 : ℕ) : ℝ) * ((u2 - 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast h
    have h1 : ((u2 - 2 : ℕ) : ℝ) = (u2 : ℝ) - 2 := by rw [Nat.cast_sub (by dsimp [u2]; omega : 2 ≤ u2)]; push_cast; rfl
    have h2 : ((u2 - 2 - 1 : ℕ) : ℝ) = (u2 : ℝ) - 3 := by
      rw [Nat.cast_sub (by dsimp [u2]; omega : 1 ≤ u2 - 2), Nat.cast_sub (by dsimp [u2]; omega : 2 ≤ u2)]; push_cast; ring
    rw [h1, h2] at hR; linarith only [hR]
  have hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 := by
    have h : u2.choose 2 * 2 = u2 * (u2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self u2).two_dvd]
    have hR : (u2.choose 2 : ℝ) * 2 = (u2 : ℝ) * ((u2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by dsimp [u2]; omega), Nat.cast_one] at hR; linarith only [hR]
  have hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ) := by
    rw [hcu2m2_eq]; exact div_pos (mul_pos (by linarith only [hu2_48]) (by linarith only [hu2_48])) (by norm_num)
  have hs2_k2 : (s : ℝ) ^ 2 / (k2 : ℝ) ≤ 1 / 4000 := by
    rw [div_le_div_iff₀ hk2_pos (by norm_num)]
    have hs2_ge : (4 : ℝ) ≤ (s : ℝ) ^ 2 := by nlinarith only [hs_r]
    have hs4 : 4 * (s : ℝ) ^ 2 ≤ (s : ℝ) ^ 4 := by
      have := mul_le_mul_of_nonneg_right hs2_ge (sq_nonneg (s : ℝ))
      linarith only [this, show (s : ℝ) ^ 2 * (s : ℝ) ^ 2 = (s : ℝ) ^ 4 by ring]
    linarith only [hs4, h1000s4_r]
  have hsmk_nn : 0 ≤ (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) :=
    mul_nonneg (sq_nonneg _) (div_nonneg hm_pos.le hk2_pos.le)
  have hp2a : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ)) ≤
      4 / 4000 := by
    have hcu_lb : (28 / 100 : ℝ) * (m : ℝ) ^ 2 ≤ ((u2 - 2).choose 2 : ℝ) := by
      rw [hcu2m2_eq]
      have h1 : (749 / 1000 : ℝ) * (m : ℝ) ≤ (u2 : ℝ) - 2 := by linarith only [hu2_ge, hm_r]
      have h2 : (749 / 1000 : ℝ) * (m : ℝ) ≤ (u2 : ℝ) - 3 := by linarith only [hu2_ge, hm_r]
      have hmul := mul_le_mul h1 h2 (by linarith only [hm_pos]) (by linarith only [hu2_48])
      nlinarith only [hmul, sq_nonneg (m : ℝ)]
    have ht20 : ((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) ≤ 4 / (m : ℝ) := by
      rw [div_le_div_iff₀ hcu2m2_pos hm_pos]
      have h1 : ((m : ℝ) + 1) * (m : ℝ) ≤ 4 * ((28 / 100 : ℝ) * (m : ℝ) ^ 2) := by
        nlinarith only [hm_r, sq_nonneg (m : ℝ)]
      linarith only [h1, mul_le_mul_of_nonneg_left hcu_lb (by norm_num : (0 : ℝ) ≤ 4)]
    exact (mul_le_mul_of_nonneg_left ht20 hsmk_nn).trans (by
      rw [show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (4 / (m : ℝ)) =
          4 * ((s : ℝ) ^ 2 / (k2 : ℝ)) by field_simp [hm_pos.ne']]
      linarith only [hs2_k2])
  have hprod := ubF2_2reg_prod_piece hs ha_min hk2_min hm_min h2sa h1000s4 hm_s3 hsqrt_m_k2
  have hck_le : (a.choose 2 : ℝ) / (r1.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one hcr1_pos]; exact_mod_cast Nat.choose_le_choose 2 (show a ≤ r1 by dsimp [r1]; omega)
  have hcu_rat : (u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ) ≤ 1001 / 1000 := by
    rw [hcu2_eq, hcu2m2_eq, div_le_iff₀ (div_pos (mul_pos (by linarith only [hu2_48])
      (by linarith only [hu2_48])) (by norm_num))]
    have hexp : (1001 / 1000 : ℝ) * (((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2) -
        (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 =
        (((u2 : ℝ) - 48000) ^ 2 + 91995 * ((u2 : ℝ) - 48000) + 2111766006) / 2000 := by ring
    nlinarith only [hexp, sq_nonneg ((u2 : ℝ) - 48000), hu2_48]
  have hur2 : ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 ≤ 1001 / 1000 :=
    (pow_le_pow_left₀ (div_nonneg hu2_pos.le hu2m1_pos.le)
      (div_sub_anti' (by norm_num) hu2_48) 2).trans (by norm_num)
  have hpb : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) ≤ 31 / 4000 := by
    have hu1_lb : 3 * (m : ℝ) / 4 ≤ (u2 : ℝ) - 1 := by linarith only [hu2_ge]
    have h1 : 17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 ≤ 31 / (m : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hu2m1_pos) hm_pos]
      have hsq : (3 * (m : ℝ) / 4) ^ 2 ≤ ((u2 : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by linarith only [hm_pos]) hu1_lb 2
      nlinarith only [hsq, sq_nonneg (m : ℝ)]
    exact (mul_le_mul_of_nonneg_left h1 hsmk_nn).trans (by
      rw [show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (31 / (m : ℝ)) =
          31 * ((s : ℝ) ^ 2 / (k2 : ℝ)) by field_simp [hm_pos.ne']]
      linarith only [hs2_k2])
  have hin_le : (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
      ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P + 17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) ≤
      (17 / 16) * (1001 / 1000) * (49 / 1000) + 31 / 4000 := by
    rw [mul_add, show (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
        ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P) =
        (17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 *
        ((s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * P) by ring]
    exact add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hur2 (by norm_num)) hprod.2
      (mul_nonneg hsmk_nn hprod.1) (by norm_num)) hpb
  have hin_nn : 0 ≤ (17 / 16 : ℝ) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
      17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hprod.1)
      (div_nonneg (mul_nonneg (by norm_num) hm_pos.le) (sq_nonneg _))
  have hbr_nn : 0 ≤ ((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
      ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
      ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
       17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2) :=
    add_nonneg (div_nonneg (by linarith only [hm_pos]) hcu2m2_pos.le)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg _) hcu2m2_pos.le) hin_nn)
  calc _ ≤ (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
            (1 * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ) +
              ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
              ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
               17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hck_le hbr_nn) hsmk_nn
    _ = (s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ)) +
          ((u2.choose 2 : ℝ) / ((u2 - 2).choose 2 : ℝ)) *
          ((s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ)) *
            ((17 / 16) * ((u2 : ℝ) / ((u2 : ℝ) - 1)) ^ 2 * P +
             17 * (m : ℝ) / ((u2 : ℝ) - 1) ^ 2)) := by ring
    _ ≤ _ := add_le_add hp2a (mul_le_mul hcu_rat hin_le (mul_nonneg hsmk_nn hin_nn) (by norm_num))

private lemma s_sq_ubF2_mul_mk2_lt {s a k2 m : ℕ}
    (hs : 2 ≤ s) (ha_min : 16000 ≤ a) (hk2_min : 16000 ≤ k2) (hm_min : 64006 ≤ m)
    (h2sa : 2 * s * a ≤ m) (h1000s4 : 1000 * s ^ 4 ≤ k2) (hm_s3 : 8000 * s ^ 3 ≤ m)
    (hrat_t0 : (s : ℝ) ^ 2 * (m : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (k2 : ℝ)) ≤ 729 / 20000)
    (hsqrt_m_k2 : Real.sqrt (m : ℝ) / (k2 : ℝ) ≤ 1 / 31) :
    (s : ℝ) ^ 2 * ((301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ))) * ubF2 m a < 1 / 4 := by
  have h01 := s_sq_ubF2_t0_t1 hs ha_min hk2_min hm_min h2sa h1000s4 hrat_t0
  have h2 := s_sq_ubF2_t2 hs ha_min hk2_min hm_min h2sa h1000s4 hm_s3 hsqrt_m_k2
  dsimp only [ubF2] at *
  rw [show (s : ℝ) ^ 2 * ((301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ))) =
      (301 / 200) * ((s : ℝ) ^ 2 * ((m : ℝ) / (k2 : ℝ))) by ring, mul_assoc, mul_add, mul_add]
  linarith only [h01.1, h01.2, h2]

private lemma ubF2_nonneg_of_ge4a {a m : ℕ}
    (ha_min : 16000 ≤ a) (hm_min : 64006 ≤ m) (h4a : 4 * a ≤ m) :
    0 ≤ ubF2 m a := by
  unfold ubF2
  set u1 := m - a + 1
  set u2 := m - a + 2
  have hu1_ge : (48000 : ℝ) ≤ (u1 : ℝ) := by
    change (48000 : ℝ) ≤ ((m - a + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
    have : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4a
    linarith
  have hu2_ge : (48000 : ℝ) ≤ (u2 : ℝ) := by
    change (48000 : ℝ) ≤ ((m - a + 2 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    have : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
    have : 4 * (a : ℝ) ≤ (m : ℝ) := by exact_mod_cast h4a
    push_cast; linarith
  have hu2_le : (u2 : ℝ) ≤ (m : ℝ) := by
    change ((m - a + 2 : ℕ) : ℝ) ≤ (m : ℝ)
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    have : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
    push_cast; linarith
  have hu1_le : (u1 : ℝ) ≤ (m : ℝ) := by
    change ((m - a + 1 : ℕ) : ℝ) ≤ (m : ℝ)
    rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
    have : (16000 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_min
    linarith
  have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
  have hsub1 : 0 ≤ (m : ℝ) - (u1 : ℝ) := by linarith
  have hsub2 : 0 ≤ (m : ℝ) - (u2 : ℝ) := by linarith
  have hu1m : 0 < (u1 : ℝ) - 1 := by linarith
  have hu2m : 0 < (u2 : ℝ) - 1 := by linarith
  have hmm : 0 < (m : ℝ) - 1 := by linarith
  positivity

/-- **Single-Shot Closed-Form Bound for 2-Regular Graphs (Pillar B):**
For ALL `s ≥ 2`, `3 ≤ ks i`, `2000 * s² * E² ≤ (ks i)³`, and `m ∈ [E + 3s, 3E]`,
`s² * ubF2 m (min k₁ (m / (2s))) * ubF1 m k₂ < 1 / 4`. -/
theorem s_sq_mul_ubF2_ubF1_lt_quarter {s m : ℕ} (ks : Fin s → ℕ)
    (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm_lo : (∑ j : Fin s, ks j) + 3 * s ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin s, ks j) :
    ∀ i : Fin s,
      let k1 := ks i / 2
      let k2 := ks i - k1
      let a := min k1 (m / (2 * s))
      (s : ℝ) ^ 2 * ubF2 m a * ubF1 m k2 < 1 / 4 := by
  set E := ∑ j : Fin s, ks j
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ ks hne with ⟨im, _, him⟩
  have hsk_le_E : s * ks im ≤ E := by
    calc s * ks im = ∑ _j : Fin s, ks im := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin s, ks j := Finset.sum_le_sum fun j _ => him j (mem_univ j)
  have h2000s4_im : 2000 * s ^ 4 ≤ ks im := by
    have h1 : (2000 * s ^ 4) * (ks im) ^ 2 ≤ ks im * (ks im) ^ 2 := by
      have h2 := hk_cub im
      have h3 : (s * ks im) ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hsk_le_E 2
      nlinarith
    exact Nat.le_of_mul_le_mul_right h1 (by have := hk_pos im; positivity)
  have h2000s5_E : 2000 * s ^ 5 ≤ E := by
    calc 2000 * s ^ 5 = s * (2000 * s ^ 4) := by ring
      _ ≤ s * ks im := Nat.mul_le_mul_left s h2000s4_im
      _ ≤ E := hsk_le_E
  have hE_le_2sdiv : E ≤ 2 * s * (m / (2 * s)) := by
    have hdm := Nat.div_add_mod m (2 * s)
    have hmod := Nat.mod_lt m (by omega : 0 < 2 * s)
    omega
  have hm_min : 64006 ≤ m := by
    have hs5 : 32 ≤ s ^ 5 := by
      calc 32 = 2 ^ 5 := by norm_num
        _ ≤ s ^ 5 := Nat.pow_le_pow_left hs 5
    nlinarith
  have hm_s3 : 8000 * s ^ 3 ≤ m := by
    have hs2 : 4 ≤ s ^ 2 := by nlinarith
    calc 8000 * s ^ 3 = (4 * s ^ 2) * (2000 * s) := by ring
      _ ≤ (s ^ 2 * s ^ 2) * (2000 * s) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs2)
      _ = 2000 * s ^ 5 := by ring
      _ ≤ m := by omega
  intro i
  dsimp only
  set k1 := ks i / 2
  set k2 := ks i - k1
  set a := min k1 (m / (2 * s))
  have hks_s4 : 2000 * s ^ 4 ≤ ks i := h2000s4_im.trans (him i (mem_univ i))
  have h1000s4_k1 : 1000 * s ^ 4 ≤ k1 := by omega
  have h1000s4_k2 : 1000 * s ^ 4 ≤ k2 := by omega
  have hs4_ge : 16 ≤ s ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have h1000s4_div : 1000 * s ^ 4 ≤ m / (2 * s) := by
    have : (2 * s) * (1000 * s ^ 4) ≤ (2 * s) * (m / (2 * s)) := by
      calc (2 * s) * (1000 * s ^ 4) = 2000 * s ^ 5 := by ring
        _ ≤ E := h2000s5_E
        _ ≤ (2 * s) * (m / (2 * s)) := hE_le_2sdiv
    exact Nat.le_of_mul_le_mul_left this (by omega)
  have h1000s4_a : 1000 * s ^ 4 ≤ a := le_min h1000s4_k1 h1000s4_div
  have ha_min : 16000 ≤ a := by nlinarith
  have hk2_min : 16000 ≤ k2 := by nlinarith
  have h2sa : 2 * s * a ≤ m :=
    (Nat.mul_le_mul_left (2 * s) (min_le_right _ _)).trans (Nat.mul_div_le m (2 * s))
  have hk2_hi : 2 * k2 ≤ m := by
    have hk_le_E : ks i ≤ E := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  have hsqrt_m_k2 : Real.sqrt (m : ℝ) / (k2 : ℝ) ≤ 1 / 31 := by
    have hE2_le : 1000 * E ^ 2 ≤ k2 ^ 3 := by
      have hc := hk_cub i
      have hs2 : 4 ≤ s ^ 2 := by
        calc 4 = 2 * 2 := by norm_num
          _ ≤ s * s := Nat.mul_le_mul hs hs
          _ = s ^ 2 := (sq s).symm
      have h8 : ks i ≤ 2 * k2 := by omega
      have h8c : (ks i) ^ 3 ≤ 8 * k2 ^ 3 := by
        calc (ks i) ^ 3 ≤ (2 * k2) ^ 3 := Nat.pow_le_pow_left h8 3
          _ = 8 * k2 ^ 3 := by ring
      have hstep : 8000 * E ^ 2 ≤ 8 * k2 ^ 3 := by
        calc 8000 * E ^ 2 = 2000 * 4 * E ^ 2 := by ring
          _ ≤ 2000 * s ^ 2 * E ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs2)
          _ ≤ (ks i) ^ 3 := hc
          _ ≤ 8 * k2 ^ 3 := h8c
      omega
    have h1000m_k22 : 1000 * m ≤ k2 ^ 2 := by
      have hm_sq : m ^ 2 ≤ 9 * E ^ 2 := by
        calc m ^ 2 ≤ (3 * E) ^ 2 := Nat.pow_le_pow_left hm_hi 2
          _ = 9 * E ^ 2 := by ring
      have h9k : 9000 * k2 ^ 3 ≤ k2 ^ 4 := by
        calc 9000 * k2 ^ 3 ≤ k2 * k2 ^ 3 := Nat.mul_le_mul_right _ (by omega : 9000 ≤ k2)
          _ = k2 ^ 4 := by ring
      have h1 : (1000 * m) ^ 2 ≤ (k2 ^ 2) ^ 2 := by
        calc (1000 * m) ^ 2 = 1000000 * m ^ 2 := by ring
          _ ≤ 1000000 * (9 * E ^ 2) := Nat.mul_le_mul_left _ hm_sq
          _ = 9000 * (1000 * E ^ 2) := by ring
          _ ≤ 9000 * k2 ^ 3 := Nat.mul_le_mul_left _ hE2_le
          _ ≤ k2 ^ 4 := h9k
          _ = (k2 ^ 2) ^ 2 := by ring
      exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k2 : ℝ))]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hr : 1000 * (m : ℝ) ≤ (k2 : ℝ) ^ 2 := by exact_mod_cast h1000m_k22
    have hk2_sq : 0 ≤ (k2 : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hr, hk2_sq]
  have hrat_t0 : (s : ℝ) ^ 2 * (m : ℝ) ^ 2 / ((a : ℝ) ^ 2 * (k2 : ℝ)) ≤ 729 / 20000 := by
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hk2_pos : (0 : ℝ) < (k2 : ℝ) := by exact_mod_cast (by omega : 0 < k2)
    have hE_r : (m : ℝ) ≤ 3 * (E : ℝ) := by exact_mod_cast hm_hi
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos ha_pos) hk2_pos)]
    by_cases hle : k1 ≤ m / (2 * s)
    · rw [show a = k1 from min_eq_left hle]
      have hks_k1 : (ks i : ℝ) ≤ (201 / 100 : ℝ) * (k1 : ℝ) := by
        have hk1_ge : 100 ≤ k1 := by
          have : 16000 ≤ k1 := by omega
          omega
        have : 100 * ks i ≤ 201 * k1 := by omega
        have h' : (100 * ks i : ℝ) ≤ (201 * k1 : ℝ) := by exact_mod_cast this
        linarith only [h']
      have hks_k2 : (ks i : ℝ) ≤ 2 * (k2 : ℝ) := by exact_mod_cast (by omega : ks i ≤ 2 * k2)
      have hcub_r : 2000 * (s : ℝ) ^ 2 * (E : ℝ) ^ 2 ≤ (ks i : ℝ) ^ 3 := by
        exact_mod_cast hk_cub i
      have h1 : (ks i : ℝ) ^ 3 ≤ (201 / 100) ^ 2 * 2 * ((k1 : ℝ) ^ 2 * (k2 : ℝ)) := by
        have hsq : (ks i : ℝ) ^ 2 ≤ ((201 / 100) * (k1 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hks_k1 2
        calc (ks i : ℝ) ^ 3 = (ks i : ℝ) ^ 2 * (ks i : ℝ) := by ring
          _ ≤ ((201 / 100) * (k1 : ℝ)) ^ 2 * (2 * (k2 : ℝ)) :=
              mul_le_mul hsq hks_k2 (Nat.cast_nonneg _) (by positivity)
          _ = _ := by ring
      have h2 : (s : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ 9 * (s : ℝ) ^ 2 * (E : ℝ) ^ 2 := by
        have hmsq : (m : ℝ) ^ 2 ≤ (3 * (E : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hE_r 2
        have hmul := mul_le_mul_of_nonneg_left hmsq (sq_nonneg (s : ℝ))
        linarith only [hmul, show (s : ℝ) ^ 2 * (3 * (E : ℝ)) ^ 2 = 9 * (s : ℝ) ^ 2 * (E : ℝ) ^ 2 by ring]
      calc (s : ℝ) ^ 2 * (m : ℝ) ^ 2
          ≤ 9 * (s : ℝ) ^ 2 * (E : ℝ) ^ 2 := h2
        _ = (9 / 2000 : ℝ) * (2000 * (s : ℝ) ^ 2 * (E : ℝ) ^ 2) := by ring
        _ ≤ (9 / 2000 : ℝ) * (ks i : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left hcub_r (by norm_num)
        _ ≤ (9 / 2000 : ℝ) * ((201 / 100) ^ 2 * 2 * ((k1 : ℝ) ^ 2 * (k2 : ℝ))) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ = ((9 / 2000 : ℝ) * ((201 / 100) ^ 2 * 2)) * ((k1 : ℝ) ^ 2 * (k2 : ℝ)) := by ring
        _ ≤ (729 / 20000 : ℝ) * ((k1 : ℝ) ^ 2 * (k2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg _) hk2_pos.le)
    · rw [show a = m / (2 * s) from min_eq_right (le_of_not_ge hle)]
      have hma : (m : ℝ) ≤ (2002 / 1000 : ℝ) * (s : ℝ) * (m / (2 * s) : ℕ) := by
        have hdm := Nat.div_add_mod m (2 * s)
        have hmod := Nat.mod_lt m (by omega : 0 < 2 * s)
        have h1 : m ≤ 2 * s * (m / (2 * s) + 1) := by rw [Nat.mul_add, mul_one]; omega
        have h2 : 1000 * (m / (2 * s) + 1) ≤ 1001 * (m / (2 * s)) := by
          have := h1000s4_div; omega
        have h3 : 1000 * m ≤ 2002 * s * (m / (2 * s)) := by
          calc 1000 * m ≤ 1000 * (2 * s * (m / (2 * s) + 1)) := Nat.mul_le_mul_left 1000 h1
            _ = 2 * s * (1000 * (m / (2 * s) + 1)) := by ring
            _ ≤ 2 * s * (1001 * (m / (2 * s))) := Nat.mul_le_mul_left (2 * s) h2
            _ = 2002 * s * (m / (2 * s)) := by ring
        have h4 : ((1000 * m : ℕ) : ℝ) ≤ ((2002 * s * (m / (2 * s)) : ℕ) : ℝ) :=
          Nat.cast_le.mpr h3
        simp only [Nat.cast_mul, Nat.cast_ofNat] at h4
        linarith only [h4]
      have hs4_a : (s : ℝ) ^ 4 ≤ ((m / (2 * s) : ℕ) : ℝ) / 1000 := by
        have h : 1000 * (s : ℝ) ^ 4 ≤ ((m / (2 * s) : ℕ) : ℝ) := by exact_mod_cast h1000s4_div
        linarith only [h]
      have ha_k2 : ((m / (2 * s) : ℕ) : ℝ) ≤ (k2 : ℝ) := by
        exact_mod_cast (le_trans (le_of_not_ge hle) (by omega : k1 ≤ k2))
      have hsq : (m : ℝ) ^ 2 ≤ ((2002 / 1000 : ℝ) * (s : ℝ) * (m / (2 * s) : ℕ)) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hma 2
      have h1 : (s : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤
          (2002 / 1000 : ℝ) ^ 2 * (s : ℝ) ^ 4 * ((m / (2 * s) : ℕ) : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hsq (sq_nonneg (s : ℝ))
        linarith only [this, show (s : ℝ) ^ 2 * ((2002 / 1000 : ℝ) * (s : ℝ) * (m / (2 * s) : ℕ)) ^ 2 =
          (2002 / 1000 : ℝ) ^ 2 * (s : ℝ) ^ 4 * ((m / (2 * s) : ℕ) : ℝ) ^ 2 by ring]
      have h2 : (s : ℝ) ^ 4 ≤ (k2 : ℝ) / 1000 := by linarith only [hs4_a, ha_k2]
      calc (s : ℝ) ^ 2 * (m : ℝ) ^ 2
          ≤ (2002 / 1000 : ℝ) ^ 2 * (s : ℝ) ^ 4 * ((m / (2 * s) : ℕ) : ℝ) ^ 2 := h1
        _ ≤ (2002 / 1000 : ℝ) ^ 2 * ((k2 : ℝ) / 1000) * ((m / (2 * s) : ℕ) : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 (by norm_num)) (sq_nonneg _)
        _ = ((2002 / 1000 : ℝ) ^ 2 / 1000) * (((m / (2 * s) : ℕ) : ℝ) ^ 2 * (k2 : ℝ)) := by ring
        _ ≤ (729 / 20000 : ℝ) * (((m / (2 * s) : ℕ) : ℝ) ^ 2 * (k2 : ℝ)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg _) hk2_pos.le)
  have hub1 := ubF1_le_301_200 hm_min hk2_min hk2_hi
  have hf2_nn : 0 ≤ ubF2 m a := ubF2_nonneg_of_ge4a ha_min hm_min (by
    calc 4 * a = 2 * 2 * a := by ring
      _ ≤ 2 * s * a := Nat.mul_le_mul_right a (Nat.mul_le_mul_left 2 hs)
      _ ≤ m := h2sa)
  have hf1_nn : 0 ≤ ubF1 m k2 := by
    unfold ubF1
    set u1 := m - k2 + 1
    have hu1_ge : (32004 : ℝ) ≤ (u1 : ℝ) := by
      change (32004 : ℝ) ≤ ((m - k2 + 1 : ℕ) : ℝ)
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
      have : 2 * (k2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hk2_hi
      linarith
    have hu1_le : (u1 : ℝ) ≤ (m : ℝ) := by
      change ((m - k2 + 1 : ℕ) : ℝ) ≤ (m : ℝ)
      rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one]
      have : (16000 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk2_min
      linarith
    have hm_r : (64006 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_min
    have hsub1 : 0 ≤ (m : ℝ) - (u1 : ℝ) := by linarith
    have hu1m : 0 < (u1 : ℝ) - 1 := by linarith
    have hmm : 0 < (m : ℝ) - 1 := by linarith
    positivity
  have hstep : (s : ℝ) ^ 2 * ubF2 m a * ubF1 m k2 ≤
      (s : ℝ) ^ 2 * ((301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ))) * ubF2 m a := by
    calc (s : ℝ) ^ 2 * ubF2 m a * ubF1 m k2
        ≤ (s : ℝ) ^ 2 * ubF2 m a * ((301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hub1 (mul_nonneg (sq_nonneg _) hf2_nn)
      _ = (s : ℝ) ^ 2 * ((301 / 200 : ℝ) * ((m : ℝ) / (k2 : ℝ))) * ubF2 m a := by ring
  exact lt_of_le_of_lt hstep
    (s_sq_ubF2_mul_mk2_lt hs ha_min hk2_min hm_min h2sa h1000s4_k2 hm_s3 hrat_t0 hsqrt_m_k2)

/-! #### Simultaneous 2-Regular Slices, Closed-Walk Bounds & Main Theorems -/

private lemma card_closedWalks_fixed_vertex_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (hk : 2 ≤ k) (h : Fin k → Fin m) (a : Fin k) (x : Fin n) :
    ((closedWalks c (by omega) h).filter (fun w => w a = x)).card ≤ t ^ (k - 1) := by
  have hk0 : 0 < k := by omega
  let W := (closedWalks c hk0 h).filter (fun w => w a = x)
  let idx : Fin k → Fin k := fun r => ⟨(a.val + r.val) % k, Nat.mod_lt _ hk0⟩
  have hidx_next : ∀ (r : ℕ) (hr : r + 1 < k),
      cycNext hk0 (idx ⟨r, by omega⟩) = idx ⟨r + 1, hr⟩ := fun r hr => Fin.ext (by
    dsimp [cycNext, idx]; rw [Nat.mod_add_mod, add_assoc])
  let pref : (r : ℕ) → (hr : r ≤ k) → Finset (Fin r → Fin n) :=
    fun r hr => W.image fun w (j : Fin r) => w (idx ⟨j.val, by omega⟩)
  have hpref : ∀ (r : ℕ) (h1 : 1 ≤ r) (hr : r ≤ k), (pref r hr).card ≤ t ^ (r - 1) := by
    intro r h1 hr
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases hr0 : r = 0
      · subst hr0
        simp only [Nat.sub_self, pow_zero]
        have hsub : pref 1 hr ⊆ {fun _ => x} := by
          intro p hp; rcases mem_image.mp hp with ⟨w, hw, rfl⟩
          rw [mem_singleton]; funext j
          have hj : j.val = 0 := by omega
          have hidx0 : idx ⟨j.val, by omega⟩ = a := Fin.ext (by
            dsimp [idx]; rw [hj, add_zero, Nat.mod_eq_of_lt a.isLt])
          rw [hidx0]; exact (mem_filter.mp hw).2
        exact (Finset.card_le_card hsub).trans (by simp)
      · have hr1 : 1 ≤ r := by omega
        have hrk : r ≤ k := by omega
        let drop : (Fin (r + 1) → Fin n) → (Fin r → Fin n) := fun p j => p j.castSucc
        have hdrop_mem : ∀ p ∈ pref (r + 1) hr, drop p ∈ pref r hrk := fun p hp => by
          rcases mem_image.mp hp with ⟨w, hw, rfl⟩; exact mem_image.mpr ⟨w, hw, rfl⟩
        have hfib : ∀ q ∈ pref r hrk,
            ((pref (r + 1) hr).filter (fun p => drop p = q)).card ≤ t := by
          intro q _
          let last : Fin r := ⟨r - 1, by omega⟩
          let col0 : Fin m := h (idx ⟨r - 1, by omega⟩)
          have hinj_v : Set.InjOn (fun p : Fin (r + 1) → Fin n => p ⟨r, by omega⟩)
              (((pref (r + 1) hr).filter (fun p => drop p = q)) : Set (Fin (r + 1) → Fin n)) := by
            intro p1 hp1 p2 hp2 hv
            have hd1 := (mem_filter.mp hp1).2; have hd2 := (mem_filter.mp hp2).2
            funext j
            by_cases hj : j.val < r
            · exact congrFun (hd1.trans hd2.symm) ⟨j.val, hj⟩
            · have : j = ⟨r, by omega⟩ := Fin.ext (by dsimp; omega); rw [this]; exact hv
          have hmaps : ∀ p ∈ (pref (r + 1) hr).filter (fun p => drop p = q),
              p ⟨r, by omega⟩ ∈ Finset.univ.filter
                (fun v : Fin n => q last ≠ v ∧ c.color (q last) v = col0) := by
            intro p hp
            have hp1 := (mem_filter.mp hp).1; have hd1 := (mem_filter.mp hp).2
            rcases mem_image.mp hp1 with ⟨w, hw, rfl⟩
            have hst := (mem_filter.mp (mem_filter.mp hw).1).2 (idx ⟨r - 1, by omega⟩)
            have hn_eq : cycNext hk0 (idx ⟨r - 1, by omega⟩) = idx ⟨r, by omega⟩ :=
              (hidx_next (r - 1) (by omega)).trans (congrArg idx (Fin.ext (by dsimp; omega)))
            rw [hn_eq] at hst
            have hq : q last = w (idx ⟨r - 1, by omega⟩) := by rw [← hd1]; rfl
            exact mem_filter.mpr ⟨mem_univ _, by rw [hq]; exact hst⟩
          refine (Finset.card_le_card_of_injOn _ hmaps hinj_v).trans (le_of_eq ?_)
          have heq : Finset.univ.filter (fun v : Fin n => q last ≠ v ∧ c.color (q last) v = col0) =
              Finset.univ.filter (fun v : Fin n => v ≠ q last ∧ c.color (q last) v = col0) := by
            ext v; simp [ne_comm]
          rw [heq]; exact c.deg_eq (q last) col0
        have htot : (pref (r + 1) hr).card ≤ (pref r hrk).card * t := by
          calc (pref (r + 1) hr).card
              = ∑ q ∈ pref r hrk, ((pref (r + 1) hr).filter (fun p => drop p = q)).card := by
                symm; rw [Finset.sum_card_fiberwise_eq_card_filter,
                  Finset.filter_true_of_mem hdrop_mem]
            _ ≤ ∑ _q ∈ pref r hrk, t := Finset.sum_le_sum hfib
            _ = (pref r hrk).card * t := by rw [Finset.sum_const, smul_eq_mul]
        rw [show r + 1 - 1 = (r - 1) + 1 by omega, pow_succ]
        exact htot.trans (Nat.mul_le_mul_right t (ih hr1 hrk))
  have hW_eq : W.card = (pref k le_rfl).card := by
    symm; refine Finset.card_image_of_injOn fun w1 _ w2 _ heq => ?_
    funext j
    let pre : Fin k := ⟨(j.val + k - a.val) % k, Nat.mod_lt _ hk0⟩
    have hinv : idx pre = j := Fin.ext (by
      dsimp [idx, pre]; rw [Nat.add_mod_mod, show a.val + (j.val + k - a.val) = j.val + k by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt])
    simpa [hinv] using congrFun heq pre
  rw [hW_eq]; exact hpref k (by omega) le_rfl

private lemma card_closedWalks_le {n m t k : ℕ} (c : BalancedColoring n m t)
    (hk : 2 ≤ k) (h : Fin k → Fin m) :
    (closedWalks c (by omega) h).card ≤ n * t ^ (k - 1) := by
  have hpart : (closedWalks c (by omega) h).card =
      ∑ x : Fin n, ((closedWalks c (by omega) h).filter (fun w => w ⟨0, by omega⟩ = x)).card := by
    symm; rw [Finset.sum_card_fiberwise_eq_card_filter]; simp
  rw [hpart]
  exact (Finset.sum_le_sum fun x _ =>
    card_closedWalks_fixed_vertex_le c hk h ⟨0, by omega⟩ x).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul])

/-- Find `3s` disjoint slices `(A'_i, A''_i, B_i)` such that `mTr (P_i * Q_i) > 1/2` for all `i`. -/
private lemma exists_disjoint_2reg_slices {n m t s : ℕ} (c : BalancedColoring n m t)
    (ks a k1 k2 : Fin s → ℕ) (hs : 2 ≤ s)
    (hsplit : ∀ i, k1 i + k2 i = ks i)
    (ha_ge : ∀ i, 4 ≤ a i) (ha_le : ∀ i, a i ≤ k1 i) (hk2_ge : ∀ i, 3 ≤ k2 i)
    (hm_lo : (∑ i : Fin s, ks i) + 3 * s ≤ m)
    (hbound : ∀ i : Fin s, (s : ℝ) ^ 2 * ubF2 m (a i) * ubF1 m (k2 i) < 1 / 4)
    (hn : n = m * t + 1) (ht : 0 < t) :
    ∃ (A1 A2 B : Fin s → Finset (Fin m)),
      (∀ i, (A1 i).card = a i + 2) ∧
      (∀ i, (A2 i).card = k1 i - a i) ∧
      (∀ i, (B i).card = k2 i + 1) ∧
      (∀ i, Disjoint (A1 i) (A2 i)) ∧
      (∀ i, Disjoint (A1 i) (B i)) ∧
      (∀ i, Disjoint (A2 i) (B i)) ∧
      (∀ i j, i ≠ j → Disjoint (A1 i ∪ A2 i ∪ B i) (A1 j ∪ A2 j ∪ B j)) ∧
      (∀ i, (1 / 2 : ℝ) < mTr (mMul
        (mMul (S_mat c (A1 i) (a i)) (S_mat c (A2 i) (k1 i - a i)))
        (S_mat c (B i) (k2 i)))) := by
  let sz : Fin (3 * s) → ℕ := fun idx =>
    if h1 : idx.val < s then a ⟨idx.val, h1⟩ + 2
    else if h2 : idx.val < 2 * s then k1 ⟨idx.val - s, by omega⟩ - a ⟨idx.val - s, by omega⟩
    else k2 ⟨idx.val - 2 * s, by omega⟩ + 1
  let idxA1 (i : Fin s) : Fin (3 * s) := ⟨i.val, by omega⟩
  let idxA2 (i : Fin s) : Fin (3 * s) := ⟨s + i.val, by omega⟩
  let idxB (i : Fin s) : Fin (3 * s) := ⟨2 * s + i.val, by omega⟩
  have hszA1 : ∀ i, sz (idxA1 i) = a i + 2 := fun i => by dsimp [sz, idxA1]; rw [dif_pos i.isLt]
  have hszA2 : ∀ i, sz (idxA2 i) = k1 i - a i := fun i => by
    dsimp [sz, idxA2]; rw [dif_neg (by omega), dif_pos (by omega)]
    have : (⟨s + i.val - s, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
    rw [this]
  have hszB : ∀ i, sz (idxB i) = k2 i + 1 := fun i => by
    dsimp [sz, idxB]; rw [dif_neg (by omega), dif_neg (by omega)]
    have : (⟨2 * s + i.val - 2 * s, by omega⟩ : Fin s) = i := Fin.ext (by dsimp; omega)
    rw [this]
  have hsum_sz : ∑ idx : Fin (3 * s), sz idx ≤ m := by
    have hsplit_s : ∑ idx : Fin (3 * s), sz idx =
        (∑ i : Fin s, (a i + 2)) + (∑ i : Fin s, (k1 i - a i)) + (∑ i : Fin s, (k2 i + 1)) := by
      let S1 := Finset.univ.filter fun idx : Fin (3 * s) => idx.val < s
      let S2 := Finset.univ.filter fun idx : Fin (3 * s) => s ≤ idx.val ∧ idx.val < 2 * s
      let S3 := Finset.univ.filter fun idx : Fin (3 * s) => 2 * s ≤ idx.val
      have hd12 : Disjoint S1 S2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
      have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun x h1 h3 => by
        have := (mem_filter.mp h3).2
        rcases mem_union.mp h1 with h | h <;> have := (mem_filter.mp h).2 <;> omega
      have hun : S1 ∪ S2 ∪ S3 = Finset.univ := by
        ext x; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, S1, S2, S3]; omega
      rw [← hun, Finset.sum_union hd123, Finset.sum_union hd12]
      congr 1; congr 1
      · exact Finset.sum_bij (fun idx h => ⟨idx.val, (mem_filter.mp h).2⟩)
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨idxA1 i, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)
          (fun idx h => by dsimp only [sz]; rw [dif_pos (mem_filter.mp h).2])
      · exact Finset.sum_bij (fun idx h => ⟨idx.val - s, by have := (mem_filter.mp h).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun x hx y hy h => Fin.ext (by
            have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun i _ => ⟨idxA2 i, mem_filter.mpr ⟨mem_univ _, by dsimp [idxA2]; omega⟩,
            Fin.ext (by dsimp [idxA2]; omega)⟩)
          (fun idx h => by
            have hh := (mem_filter.mp h).2
            dsimp only [sz]; rw [dif_neg (by omega), dif_pos hh.2])
      · exact Finset.sum_bij (fun idx h => ⟨idx.val - 2 * s, by have := (mem_filter.mp h).2; omega⟩)
          (fun _ _ => mem_univ _)
          (fun x hx y hy h => Fin.ext (by
            have := (mem_filter.mp hx).2; have := (mem_filter.mp hy).2
            have hv := congrArg Fin.val h; dsimp at hv; omega))
          (fun i _ => ⟨idxB i, mem_filter.mpr ⟨mem_univ _, by dsimp [idxB]; omega⟩,
            Fin.ext (by dsimp [idxB]; omega)⟩)
          (fun idx h => by
            have hh := (mem_filter.mp h).2
            dsimp only [sz]; rw [dif_neg (by omega), dif_neg (by omega)])
    rw [hsplit_s, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have heq : ∑ i : Fin s, (a i + 2 + (k1 i - a i) + (k2 i + 1)) =
        (∑ i : Fin s, ks i) + 3 * s := by
      have : ∀ i : Fin s, a i + 2 + (k1 i - a i) + (k2 i + 1) = ks i + 3 := fun i => by
        have := ha_le i; have := hsplit i; omega
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]; ring
    omega
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hsum_avg : ∑ π : Equiv.Perm (Fin m), ∑ i : Fin s,
        Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                   F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) <
      (m.factorial : ℝ) * (1 / 2) := by
    rw [Finset.sum_comm]
    have hper_i : ∀ i : Fin s,
        ∑ π : Equiv.Perm (Fin m),
          Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                     F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) <
        (m.factorial : ℝ) / (2 * (s : ℝ)) := by
      intro i
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Equiv.Perm (Fin m)))
        (fun π => Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)))
        (fun π => Real.sqrt (F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)))
      have hl : ∑ π : Equiv.Perm (Fin m),
          Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)) *
          Real.sqrt (F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) =
          ∑ π : Equiv.Perm (Fin m),
          Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                     F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) :=
        Finset.sum_congr rfl fun _ _ => (Real.sqrt_mul (mFrob2_nonneg _) _).symm
      have hr1 : ∑ π : Equiv.Perm (Fin m),
          (Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i))) ^ 2 =
          ∑ π : Equiv.Perm (Fin m), F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) :=
        Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (mFrob2_nonneg _)
      have hr2 : ∑ π : Equiv.Perm (Fin m),
          (Real.sqrt (F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) ^ 2 =
          ∑ π : Equiv.Perm (Fin m), F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i) :=
        Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (mFrob2_nonneg _)
      rw [hl, hr1, hr2] at hcs
      have hks_le : ks i ≤ ∑ j : Fin s, ks j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
      have havg1 : (∑ π : Equiv.Perm (Fin m),
            F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)) / (m.factorial : ℝ) ≤ ubF2 m (a i) := by
        rw [permSlice_avg_eq sz hsum_sz (idxA1 i) (fun S => F_val c S (a i)), hszA1 i]
        exact avg_F2_le c hn ht (ha_ge i) (by have := ha_le i; have := hsplit i; have := hk2_ge i; omega)
      have havg2 : (∑ π : Equiv.Perm (Fin m),
            F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) / (m.factorial : ℝ) ≤ ubF1 m (k2 i) := by
        rw [permSlice_avg_eq sz hsum_sz (idxB i) (fun S => F_val c S (k2 i)), hszB i]
        exact avg_F1_le c hn ht (hk2_ge i) (by have := hsplit i; have := ha_le i; have := ha_ge i; omega)
      have hS1_nn : 0 ≤ (∑ π : Equiv.Perm (Fin m),
            F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)) / (m.factorial : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => mFrob2_nonneg _) hfac_pos.le
      have hS2_nn : 0 ≤ (∑ π : Equiv.Perm (Fin m),
            F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) / (m.factorial : ℝ) :=
        div_nonneg (Finset.sum_nonneg fun _ _ => mFrob2_nonneg _) hfac_pos.le
      have hsq_lt : ((∑ π : Equiv.Perm (Fin m),
            Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                       F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) / (m.factorial : ℝ)) ^ 2 <
          (1 / (2 * (s : ℝ))) ^ 2 := by
        have h1 : ((∑ π : Equiv.Perm (Fin m),
              Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                         F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) / (m.factorial : ℝ)) ^ 2 ≤
            ubF2 m (a i) * ubF1 m (k2 i) := by
          calc _ ≤ ((∑ π, F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)) *
                    (∑ π, F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) /
                    (m.factorial : ℝ) ^ 2 := by rw [div_pow]; exact div_le_div_of_nonneg_right hcs (sq_nonneg _)
            _ = ((∑ π, F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i)) / (m.factorial : ℝ)) *
                ((∑ π, F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) / (m.factorial : ℝ)) := by ring
            _ ≤ ubF2 m (a i) * ubF1 m (k2 i) := mul_le_mul havg1 havg2 hS2_nn (hS1_nn.trans havg1)
        have h2 : ubF2 m (a i) * ubF1 m (k2 i) < (1 / (2 * (s : ℝ))) ^ 2 := by
          rw [div_pow, one_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
          rw [lt_div_iff₀ (by positivity)]
          linarith [hbound i]
        exact lt_of_le_of_lt h1 h2
      have hdiv_lt : (∑ π : Equiv.Perm (Fin m),
            Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                       F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) / (m.factorial : ℝ) <
          1 / (2 * (s : ℝ)) := by
        have hnn : 0 ≤ (∑ π : Equiv.Perm (Fin m),
              Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                         F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))) / (m.factorial : ℝ) :=
          div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) hfac_pos.le
        have hpos_rhs : (0 : ℝ) ≤ 1 / (2 * (s : ℝ)) := div_nonneg (by norm_num) (by linarith only [hs_pos])
        nlinarith only [hsq_lt, hnn, hpos_rhs]
      rw [div_lt_iff₀ hfac_pos] at hdiv_lt
      have : (1 / (2 * (s : ℝ))) * (m.factorial : ℝ) = (m.factorial : ℝ) / (2 * (s : ℝ)) := by ring
      linarith
    calc ∑ i : Fin s, ∑ π : Equiv.Perm (Fin m),
            Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                       F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i))
        < ∑ _i : Fin s, (m.factorial : ℝ) / (2 * (s : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, mem_univ _⟩ fun i _ => hper_i i
      _ = (m.factorial : ℝ) * (1 / 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hs_pos.ne']
  have hex : ∃ π : Equiv.Perm (Fin m), ∑ i : Fin s,
      Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                 F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) < 1 / 2 := by
    by_contra h; push Not at h
    have hlb : ∑ _π : Equiv.Perm (Fin m), (1 / 2 : ℝ) ≤
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin s,
          Real.sqrt (F_val c (permSlice sz hsum_sz (idxA1 i) π) (a i) *
                     F_val c (permSlice sz hsum_sz (idxB i) π) (k2 i)) :=
      Finset.sum_le_sum fun π _ => h π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hlb
    linarith
  rcases hex with ⟨π, hπ⟩
  let A1 i := permSlice sz hsum_sz (idxA1 i) π
  let A2 i := permSlice sz hsum_sz (idxA2 i) π
  let B i := permSlice sz hsum_sz (idxB i) π
  have htr : ∀ i : Fin s, (1 / 2 : ℝ) < mTr (mMul
      (mMul (S_mat c (A1 i) (a i)) (S_mat c (A2 i) (k1 i - a i)))
      (S_mat c (B i) (k2 i))) := fun i => by
    have hlt_i : Real.sqrt (F_val c (A1 i) (a i) * F_val c (B i) (k2 i)) < 1 / 2 :=
      lt_of_le_of_lt (Finset.single_le_sum
        (f := fun j : Fin s => Real.sqrt (F_val c (A1 j) (a j) * F_val c (B j) (k2 j)))
        (fun _ _ => Real.sqrt_nonneg _) (mem_univ i)) hπ
    have hn_pos : 0 < n := by omega
    have hS1 := isDoublyStoch_S_mat c ht (A1 i) (k := a i) (by rw [card_permSlice, hszA1 i]; omega)
    have hS2 := isDoublyStoch_S_mat c ht (A2 i) (k := k1 i - a i) (by rw [card_permSlice, hszA2 i])
    have hSB := isDoublyStoch_S_mat c ht (B i) (k := k2 i) (by rw [card_permSlice, hszB i]; omega)
    have hP_ds := isDoublyStoch_mMul hS1 hS2
    have hF_le := mFrob2_projPi_mMul_ds_le hn_pos hS1 hS2
    have htr_ge := mTr_mMul_ds_ge_local hn_pos hP_ds hSB
    have hsq_le : Real.sqrt (mFrob2 (mMul (projPi n) (mMul
          (mMul (S_mat c (A1 i) (a i)) (S_mat c (A2 i) (k1 i - a i))) (projPi n))) *
        F_val c (B i) (k2 i)) ≤
        Real.sqrt (F_val c (A1 i) (a i) * F_val c (B i) (k2 i)) :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hF_le (mFrob2_nonneg _))
    dsimp only [F_val] at hlt_i hsq_le
    linarith only [hlt_i, htr_ge, hsq_le]
  have hd_idx : ∀ {x y : Fin (3 * s)}, x ≠ y →
      Disjoint (permSlice sz hsum_sz x π) (permSlice sz hsum_sz y π) :=
    fun hne => disjoint_permSlice sz hsum_sz π hne
  refine ⟨A1, A2, B,
    fun i => by rw [card_permSlice, hszA1 i],
    fun i => by rw [card_permSlice, hszA2 i],
    fun i => by rw [card_permSlice, hszB i],
    fun i => hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA1, idxA2] at this; omega),
    fun i => hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA1, idxB] at this; omega),
    fun i => hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA2, idxB] at this; omega),
    fun i j hne => by
      have hne_val : i.val ≠ j.val := fun e => hne (Fin.ext e)
      refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA1] at this; omega),
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA1, idxA2] at this; omega)⟩,
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA1, idxB] at this; omega)⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA2, idxA1] at this; omega),
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA2] at this; omega)⟩,
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxA2, idxB] at this; omega)⟩
      · exact Finset.disjoint_union_right.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxB, idxA1] at this; omega),
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxB, idxA2] at this; omega)⟩,
           hd_idx (fun h => by have := congrArg Fin.val h; dsimp [idxB] at this; omega)⟩,
    htr⟩

/-- Exact lower bound on rainbow embeddings of `graphDisjointCycles ks` for `m ∈ [E + 3s, 3E]`. -/
theorem card_rainbowEmbeddings_disjointCycles_lb {n m t s : ℕ} (c : BalancedColoring n m t)
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm_lo : (∑ j : Fin s, ks j) + 3 * s ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin s, ks j)
    (hn : n = m * t + 1)
    (ht : 2 ^ (s + 2) * (∑ j : Fin s, ks j) ^ 2 * (m + 1) ^ s ≤ t) :
    ((1 : ℝ) / (2 ^ (s + 1) * ((m : ℝ) + 1) ^ (∑ j : Fin s, ks j))) *
      (n : ℝ) ^ (∑ j : Fin s, ks j) ≤
    ((rainbowEmbeddings c (graphDisjointCycles ks)).card : ℝ) := by
  set E := ∑ j : Fin s, ks j
  let k1 : Fin s → ℕ := fun i => ks i / 2
  let k2 : Fin s → ℕ := fun i => ks i - k1 i
  let a : Fin s → ℕ := fun i => min (k1 i) (m / (2 * s))
  have hsplit : ∀ i, k1 i + k2 i = ks i := fun i => by dsimp [k1, k2]; omega
  have ha_le : ∀ i, a i ≤ k1 i := fun i => min_le_left _ _
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  rcases Finset.exists_min_image Finset.univ ks hne with ⟨im, _, him⟩
  have hsk_le_E : s * ks im ≤ E := by
    calc s * ks im = ∑ _j : Fin s, ks im := by simp [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ j : Fin s, ks j := Finset.sum_le_sum fun j _ => him j (mem_univ j)
  have h2000s4_im : 2000 * s ^ 4 ≤ ks im := by
    have h1 : (2000 * s ^ 4) * (ks im) ^ 2 ≤ ks im * (ks im) ^ 2 := by
      have := hk_cub im; have := Nat.pow_le_pow_left hsk_le_E 2; nlinarith
    exact Nat.le_of_mul_le_mul_right h1 (by have := hk_pos im; positivity)
  have h2000s5_E : 2000 * s ^ 5 ≤ E := by
    calc 2000 * s ^ 5 = s * (2000 * s ^ 4) := by ring
      _ ≤ s * ks im := Nat.mul_le_mul_left s h2000s4_im
      _ ≤ E := hsk_le_E
  have hs4_ge : 16 ≤ s ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ s ^ 4 := Nat.pow_le_pow_left hs 4
  have ha_ge : ∀ i, 4 ≤ a i := fun i => by
    have hks_i := h2000s4_im.trans (him i (mem_univ i))
    have hE_le : E ≤ (2 * s) * (m / (2 * s)) := by
      have := Nat.div_add_mod m (2 * s); have := Nat.mod_lt m (by omega : 0 < 2 * s); omega
    have h4 : (2 * s) * 4 ≤ (2 * s) * (m / (2 * s)) := by
      have : (2 * s) * 4 ≤ 2000 * s ^ 5 := by nlinarith
      exact this.trans (h2000s5_E.trans hE_le)
    exact le_min (by dsimp [k1]; omega) (Nat.le_of_mul_le_mul_left h4 (by omega))
  have hk2_ge : ∀ i, 3 ≤ k2 i := fun i => by
    have hks_i : 32000 ≤ ks i := by nlinarith [h2000s4_im.trans (him i (mem_univ i))]
    dsimp [k1, k2]; omega
  have hE_pos : 0 < E := by have := hk_pos ⟨0, by omega⟩; omega
  have hm_pos : 0 < m := by omega
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hbound := s_sq_mul_ubF2_ubF1_lt_quarter ks hs hk_pos hk_cub hm_lo hm_hi
  rcases exists_disjoint_2reg_slices c ks a k1 k2 hs hsplit ha_ge ha_le hk2_ge hm_lo hbound hn ht_pos with
    ⟨A1, A2, B, hA1_c, hA2_c, hB_c, hd12, hd1B, hd2B, hd_cross, htr_gt⟩
  -- Build color tuple sets and factor matrices.
  let tripleSet (i : Fin s) :
      Finset (((Fin (a i) → Fin m) × (Fin (k1 i - a i) → Fin m)) × (Fin (k2 i) → Fin m)) :=
    (ordTuples (A1 i) (a i) ×ˢ ordTuples (A2 i) (k1 i - a i)) ×ˢ ordTuples (B i) (k2 i)
  let K_i (i : Fin s) : ℕ :=
    ((a i + 2).choose (a i) * (a i).factorial * (k1 i - a i).factorial) *
    ((k2 i + 1).choose (k2 i) * (k2 i).factorial)
  have hK_i_pos : ∀ i, 0 < K_i i := fun i =>
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos _))
  let K_tot : ℕ := ∏ i : Fin s, K_i i
  have hK_tot_pos : 0 < K_tot := Finset.prod_pos fun i _ => hK_i_pos i
  have hK_tot_r : (0 : ℝ) < (K_tot : ℝ) := by exact_mod_cast hK_tot_pos
  let ColFam := Fintype.piFinset tripleSet
  have hColFam_card : ColFam.card = K_tot := by
    rw [Fintype.card_piFinset]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Finset.card_product, Finset.card_product,
        card_ordTuples_eq (A1 i) (by rw [hA1_c i]; omega),
        card_ordTuples_eq (A2 i) (by rw [hA2_c i]),
        card_ordTuples_eq (B i) (by rw [hB_c i]; omega),
        hA1_c i, hA2_c i, hB_c i, Nat.choose_self, one_mul]
  let cycCol (i : Fin s)
      (p : ((Fin (a i) → Fin m) × (Fin (k1 i - a i) → Fin m)) × (Fin (k2 i) → Fin m)) :
      Fin (ks i) → Fin m :=
    catTuple (hsplit i) (catTuple (Nat.add_sub_of_le (ha_le i)) p.1.1 p.1.2) p.2
  have hcycCol_mem : ∀ i p, p ∈ tripleSet i → ∀ j : Fin (ks i),
      cycCol i p j ∈ A1 i ∪ A2 i ∪ B i := fun i p hp j => by
    have hp1 := mem_product.mp (mem_product.mp hp).1
    have hp2 := (mem_product.mp hp).2
    dsimp only [cycCol, catTuple]
    by_cases h1 : j.val < k1 i
    · rw [dif_pos h1]
      by_cases h2 : j.val < a i
      · rw [dif_pos h2]
        exact mem_union_left _ (mem_union_left _ ((mem_filter.mp hp1.1).2.2 _))
      · rw [dif_neg h2]
        exact mem_union_left _ (mem_union_right _ ((mem_filter.mp hp1.2).2.2 _))
    · rw [dif_neg h1]
      exact mem_union_right _ ((mem_filter.mp hp2).2.2 _)
  have hcycCol_inj : ∀ i p, p ∈ tripleSet i → Function.Injective (cycCol i p) := fun i p hp => by
    have hp1 := mem_product.mp (mem_product.mp hp).1
    have hp2 := (mem_product.mp hp).2
    have h12_inj := catTuple_inj_of_disjoint (Nat.add_sub_of_le (ha_le i)) (hd12 i) hp1.1 hp1.2
    have hd12B : Disjoint (A1 i ∪ A2 i) (B i) :=
      Finset.disjoint_union_left.mpr ⟨hd1B i, hd2B i⟩
    have hg12_ord : catTuple (Nat.add_sub_of_le (ha_le i)) p.1.1 p.1.2 ∈
        ordTuples (A1 i ∪ A2 i) (k1 i) :=
      mem_filter.mpr ⟨mem_univ _, h12_inj, fun r =>
        catTuple_mem_union (Nat.add_sub_of_le (ha_le i)) hp1.1 hp1.2 r⟩
    exact catTuple_inj_of_disjoint (hsplit i) hd12B hg12_ord hp2
  let HomsCol (h : (i : Fin s) →
      ((Fin (a i) → Fin m) × (Fin (k1 i - a i) → Fin m)) × (Fin (k2 i) → Fin m)) :=
    Fintype.piFinset fun i : Fin s =>
      closedWalks c (by have := hk_pos i; omega : 0 < ks i) (cycCol i (h i))
  let RainCol h := (HomsCol h).filter fun w =>
    ∀ i₁ i₂ (x₁ : Fin (ks i₁)) (x₂ : Fin (ks i₂)), w i₁ x₁ = w i₂ x₂ →
      i₁ = i₂ ∧ x₁.val = x₂.val
  have hHoms_eq : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) =
      (t : ℝ) ^ E * ∏ i : Fin s, mTr (walkProd c (cycCol i (h i))) := by
    intro h _
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hi : ∀ i : Fin s, mTr (walkProd c (cycCol i (h i))) =
        (1 / (t : ℝ) ^ (ks i)) *
          ((closedWalks c (by have := hk_pos i; omega : 0 < ks i) (cycCol i (h i))).card : ℝ) :=
      fun i => mTr_walkProd_eq_closedWalks c ht_pos (by have := hk_pos i; omega) _
    rw [Finset.prod_congr rfl fun i _ => hi i, Finset.prod_mul_distrib,
        Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow_eq_pow_sum]
    have hcancel : (t : ℝ) ^ E * (1 / (t : ℝ) ^ E) = 1 := by field_simp [(pow_pos ht_r E).ne']
    rw [← mul_assoc, hcancel, one_mul]
  let Pmat (i : Fin s) : Mat n := mMul (S_mat c (A1 i) (a i)) (S_mat c (A2 i) (k1 i - a i))
  let Qmat (i : Fin s) : Mat n := S_mat c (B i) (k2 i)
  have hsum_Homs : (K_tot : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) ≤
      ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) := by
    have hprod_eq : ∑ h ∈ ColFam, ∏ i : Fin s, mTr (walkProd c (cycCol i (h i))) =
        (K_tot : ℝ) * ∏ i : Fin s, mTr (mMul (Pmat i) (Qmat i)) := by
      rw [← Finset.prod_univ_sum (t := tripleSet)
        (f := fun i p => mTr (walkProd c (cycCol i p)))]
      have hi_eq : ∀ i : Fin s, ∑ p ∈ tripleSet i, mTr (walkProd c (cycCol i p)) =
          (K_i i : ℝ) * mTr (mMul (Pmat i) (Qmat i)) := fun i => by
        rw [← mTr_mSum]
        have hP := S_mat_mul_S_mat_eq_sum c (A1 i) (A2 i) (hA2_c i) (a := a i)
        have hQ := S_mat_eq_sum_ordTuples c (B i) (k := k2 i)
        have hPQ : mMul (Pmat i) (Qmat i) =
            mSmul (1 / (K_i i : ℝ)) (mSum (tripleSet i) fun p => walkProd c (cycCol i p)) := by
          dsimp only [Pmat, Qmat]; rw [hP, hQ, mSmul_mMul, mMul_mSmul]
          funext u v; simp only [mSmul, mMul, mSum]
          have hden : (1 / (((A1 i).card.choose (a i) * (a i).factorial * (k1 i - a i).factorial : ℕ) : ℝ)) *
              (1 / (((B i).card.choose (k2 i) : ℝ) * ((k2 i).factorial : ℝ))) = 1 / (K_i i : ℝ) := by
            rw [hA1_c i, hB_c i]; dsimp [K_i]; push_cast; ring
          have hsw : ∑ w : Fin n,
                (∑ p₁ ∈ ordTuples (A1 i) (a i) ×ˢ ordTuples (A2 i) (k1 i - a i),
                  mMul (walkProd c p₁.1) (walkProd c p₁.2) u w) *
                (∑ p₂ ∈ ordTuples (B i) (k2 i), walkProd c p₂ w v) =
              ∑ p ∈ tripleSet i, walkProd c (cycCol i p) u v := by
            rw [Finset.sum_product]
            calc _ = ∑ w : Fin n, ∑ p₁ ∈ ordTuples (A1 i) (a i) ×ˢ ordTuples (A2 i) (k1 i - a i),
                      ∑ p₂ ∈ ordTuples (B i) (k2 i),
                        mMul (walkProd c p₁.1) (walkProd c p₁.2) u w * walkProd c p₂ w v :=
                    Finset.sum_congr rfl fun w _ => by
                      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
              _ = ∑ p₁ ∈ ordTuples (A1 i) (a i) ×ˢ ordTuples (A2 i) (k1 i - a i),
                    ∑ w : Fin n, ∑ p₂ ∈ ordTuples (B i) (k2 i),
                      mMul (walkProd c p₁.1) (walkProd c p₁.2) u w * walkProd c p₂ w v :=
                    Finset.sum_comm
              _ = ∑ p₁ ∈ ordTuples (A1 i) (a i) ×ˢ ordTuples (A2 i) (k1 i - a i),
                    ∑ p₂ ∈ ordTuples (B i) (k2 i),
                      mMul (mMul (walkProd c p₁.1) (walkProd c p₁.2)) (walkProd c p₂) u v :=
                    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => by
                    rw [show cycCol i (p₁, p₂) = catTuple (hsplit i)
                          (catTuple (Nat.add_sub_of_le (ha_le i)) p₁.1 p₁.2) p₂ from rfl,
                        walkProd_catTuple, walkProd_catTuple]
          dsimp only [mMul] at hsw; rw [hsw, ← mul_assoc, hden]
        rw [hPQ, mTr_mSmul, ← mul_assoc, mul_one_div_cancel (by exact_mod_cast (hK_i_pos i).ne'),
            one_mul]
      rw [Finset.prod_congr rfl fun i _ => hi_eq i, Finset.prod_mul_distrib]
      congr 1; dsimp [K_tot]; push_cast; rfl
    have hprod_ge : (1 / (2 : ℝ) ^ s) ≤ ∏ i : Fin s, mTr (mMul (Pmat i) (Qmat i)) := by
      calc (1 / (2 : ℝ) ^ s) = ∏ _i : Fin s, (1 / 2 : ℝ) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, one_pow]
        _ ≤ ∏ i : Fin s, mTr (mMul (Pmat i) (Qmat i)) :=
            Finset.prod_le_prod (fun _ _ => by norm_num) fun i _ => (htr_gt i).le
    rw [Finset.sum_congr rfl hHoms_eq, ← Finset.mul_sum, hprod_eq]
    calc (K_tot : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s)
        = (t : ℝ) ^ E * ((K_tot : ℝ) * (1 / (2 : ℝ) ^ s)) := by ring
      _ ≤ (t : ℝ) ^ E * ((K_tot : ℝ) * ∏ i : Fin s, mTr (mMul (Pmat i) (Qmat i))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_ge hK_tot_r.le) (by positivity)
  -- Non-injective subtraction per `h ∈ ColFam`: `≤ 2 * E^2 * n^s * t^(E - 1)` (Wait: `t^(E - s - 1)`).
  have hNI_per : ∀ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤
      2 * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1) := by
    intro h _
    let badSame (i : Fin s) := (HomsCol h).filter fun w => ¬ Function.Injective (w i)
    let badCross (p : Fin s × Fin s) :=
      (HomsCol h).filter fun w => ∃ x₁ : Fin (ks p.1), ∃ x₂ : Fin (ks p.2), w p.1 x₁ = w p.2 x₂
    let pairsS := (Finset.univ : Finset (Fin s × Fin s)).filter fun p => p.1.val < p.2.val
    have hsub : HomsCol h \ RainCol h ⊆
        (Finset.univ.biUnion badSame) ∪ (pairsS.biUnion badCross) := by
      intro w hw
      rcases mem_sdiff.mp hw with ⟨hH, hNR⟩
      have hbad : ¬ ∀ i₁ i₂ (x₁ : Fin (ks i₁)) (x₂ : Fin (ks i₂)),
          w i₁ x₁ = w i₂ x₂ → i₁ = i₂ ∧ x₁.val = x₂.val :=
        fun hall => hNR (mem_filter.mpr ⟨hH, hall⟩)
      push Not at hbad
      rcases hbad with ⟨i₁, i₂, x₁, x₂, heq, hne⟩
      by_cases hi : i₁ = i₂
      · subst hi
        exact mem_union_left _ (mem_biUnion.mpr ⟨i₁, mem_univ _, mem_filter.mpr ⟨hH, fun hinj =>
          hne rfl (congrArg Fin.val (hinj heq))⟩⟩)
      · rcases lt_or_gt_of_ne (fun e => hi (Fin.ext e)) with hlt | hgt
        · exact mem_union_right _ (mem_biUnion.mpr ⟨(i₁, i₂),
            mem_filter.mpr ⟨mem_univ _, hlt⟩, mem_filter.mpr ⟨hH, x₁, x₂, heq⟩⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨(i₂, i₁),
            mem_filter.mpr ⟨mem_univ _, hgt⟩, mem_filter.mpr ⟨hH, x₂, x₁, heq.symm⟩⟩)
    have hprod_other_le : ∀ (i₀ : Fin s),
        ∏ i ∈ Finset.univ.erase i₀,
          (closedWalks c (by have := hk_pos i; omega : 0 < ks i) (cycCol i (h i))).card ≤
        n ^ (s - 1) * t ^ (E - ks i₀ - (s - 1)) := fun i₀ => by
      calc _ ≤ ∏ i ∈ Finset.univ.erase i₀, (n * t ^ (ks i - 1)) :=
              Finset.prod_le_prod' fun i _ =>
                card_closedWalks_le c (by have := hk_pos i; omega) (cycCol i (h i))
        _ = (∏ _i ∈ Finset.univ.erase i₀, n) *
              ∏ i ∈ Finset.univ.erase i₀, t ^ (ks i - 1) := Finset.prod_mul_distrib
        _ = n ^ (s - 1) * t ^ (∑ i ∈ Finset.univ.erase i₀, (ks i - 1)) := by
              rw [Finset.prod_const, Finset.card_erase_of_mem (mem_univ i₀),
                  Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum]
        _ = n ^ (s - 1) * t ^ (E - ks i₀ - (s - 1)) := by
              congr 2
              have h1 : (∑ i ∈ Finset.univ.erase i₀, (ks i - 1)) +
                  ∑ _i ∈ Finset.univ.erase i₀, 1 = ∑ i ∈ Finset.univ.erase i₀, ks i := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by have := hk_pos i; omega)
              have h2 : ks i₀ + ∑ i ∈ Finset.univ.erase i₀, ks i = E :=
                Finset.add_sum_erase Finset.univ ks (mem_univ i₀)
              simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₀),
                Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
              omega
    have hsame_i : ∀ i₀ : Fin s, (badSame i₀).card ≤ (ks i₀) ^ 2 * n ^ s * t ^ (E - s - 1) := by
      intro i₀
      let S_i0 := (closedWalks c (by have := hk_pos i₀; omega : 0 < ks i₀) (cycCol i₀ (h i₀))).filter
        (fun w => ¬ Function.Injective w)
      let Rest := Fintype.piFinset fun i : (Finset.univ.erase i₀) =>
        closedWalks c (by have := hk_pos i.1; omega : 0 < ks i.1) (cycCol i.1 (h i.1))
      have hle : (badSame i₀).card ≤ S_i0.card * Rest.card := by
        rw [← Finset.card_product]
        exact Finset.card_le_card_of_injOn (fun w => (w i₀, fun i => w i.1))
          (fun w hw => by
            have hH := Fintype.mem_piFinset.mp (mem_filter.mp hw).1
            exact mem_product.mpr ⟨mem_filter.mpr ⟨hH i₀, (mem_filter.mp hw).2⟩,
              Fintype.mem_piFinset.mpr fun i => hH i.1⟩)
          (fun w₁ _ w₂ _ heq => by
            funext i; by_cases hi : i = i₀
            · subst hi; exact congrArg Prod.fst heq
            · exact congrFun (congrArg Prod.snd heq) ⟨i, mem_erase.mpr ⟨hi, mem_univ i⟩⟩)
      have hRest : Rest.card ≤ n ^ (s - 1) * t ^ (E - ks i₀ - (s - 1)) := by
        rw [Fintype.card_piFinset, Finset.prod_coe_sort (Finset.univ.erase i₀)
          (fun i => (closedWalks c (by have := hk_pos i; omega : 0 < ks i) (cycCol i (h i))).card)]
        exact hprod_other_le i₀
      have hSi0 := card_nonSimple_closedWalks_le c (by have := hk_pos i₀; omega) (cycCol i₀ (h i₀))
      have hsum_le : ks i₀ + (s - 1) ≤ E := by
        have h1 : ∑ i ∈ Finset.univ.erase i₀, 1 ≤ ∑ i ∈ Finset.univ.erase i₀, ks i :=
          Finset.sum_le_sum fun i _ => by have := hk_pos i; omega
        have h2 : ks i₀ + ∑ i ∈ Finset.univ.erase i₀, ks i = E :=
          Finset.add_sum_erase Finset.univ ks (mem_univ i₀)
        simp only [Finset.sum_const, Finset.card_erase_of_mem (mem_univ i₀),
          Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
        omega
      calc (badSame i₀).card
          ≤ ((ks i₀) ^ 2 * n * t ^ (ks i₀ - 2)) * (n ^ (s - 1) * t ^ (E - ks i₀ - (s - 1))) :=
            hle.trans (Nat.mul_le_mul hSi0 hRest)
        _ = (ks i₀) ^ 2 * (n * n ^ (s - 1)) * (t ^ (ks i₀ - 2) * t ^ (E - ks i₀ - (s - 1))) := by ring
        _ = (ks i₀) ^ 2 * n ^ s * t ^ (E - s - 1) := by
            rw [← pow_succ', show s - 1 + 1 = s by omega, ← pow_add]
            congr 2; have := hk_pos i₀; omega
    have hcross_p : ∀ p ∈ pairsS,
        (badCross p).card ≤ ks p.1 * ks p.2 * n ^ s * t ^ (E - s - 1) := by
      intro p hp
      have hlt : p.1.val < p.2.val := (mem_filter.mp hp).2
      have hne_p : p.1 ≠ p.2 := fun e => by rw [e] at hlt; exact Nat.lt_irrefl _ hlt
      let pairFix (x : Fin (ks p.1) × Fin (ks p.2)) :=
        (HomsCol h).filter fun w => w p.1 x.1 = w p.2 x.2
      have hsub_p : badCross p ⊆ (Finset.univ : Finset (Fin (ks p.1) × Fin (ks p.2))).biUnion pairFix := by
        intro w hw; rcases (mem_filter.mp hw).2 with ⟨x₁, x₂, heq⟩
        exact mem_biUnion.mpr ⟨(x₁, x₂), mem_univ _, mem_filter.mpr ⟨(mem_filter.mp hw).1, heq⟩⟩
      have hfix_le : ∀ x : Fin (ks p.1) × Fin (ks p.2),
          (pairFix x).card ≤ n ^ (s - 1) * t ^ (E - s) := by
        intro x
        let W1 := closedWalks c (by have := hk_pos p.1; omega : 0 < ks p.1) (cycCol p.1 (h p.1))
        let W2_of (v : Fin n) :=
          (closedWalks c (by have := hk_pos p.2; omega : 0 < ks p.2) (cycCol p.2 (h p.2))).filter
            (fun w => w x.2 = v)
        let S_pair := W1.sigma fun w1 => W2_of (w1 x.1)
        let Rest := Fintype.piFinset fun i : ((Finset.univ.erase p.1).erase p.2) =>
          closedWalks c (by have := hk_pos i.1; omega : 0 < ks i.1) (cycCol i.1 (h i.1))
        have hle : (pairFix x).card ≤ S_pair.card * Rest.card := by
          rw [← Finset.card_product]
          exact Finset.card_le_card_of_injOn (fun w => (⟨w p.1, w p.2⟩, fun i => w i.1))
            (fun w hw => by
              have hH := Fintype.mem_piFinset.mp (mem_filter.mp hw).1
              have heq := (mem_filter.mp hw).2
              exact mem_product.mpr ⟨mem_sigma.mpr ⟨hH p.1, mem_filter.mpr ⟨hH p.2, heq.symm⟩⟩,
                Fintype.mem_piFinset.mpr fun i => hH i.1⟩)
            (fun w₁ _ w₂ _ heq => by
              have h1 := congrArg (fun q => q.1.1) heq
              have h2 := eq_of_heq (Sigma.mk.inj (congrArg Prod.fst heq)).2
              have h3 := congrArg Prod.snd heq
              funext i
              by_cases hi1 : i = p.1
              · subst hi1; exact h1
              · by_cases hi2 : i = p.2
                · subst hi2; exact h2
                · exact congrFun h3 ⟨i, mem_erase.mpr ⟨hi2, mem_erase.mpr ⟨hi1, mem_univ i⟩⟩⟩)
        have hSpair : S_pair.card ≤ n * t ^ (ks p.1 - 1) * t ^ (ks p.2 - 1) := by
          rw [Finset.card_sigma]
          refine (Finset.sum_le_sum fun w1 _ =>
            card_closedWalks_fixed_vertex_le c (by have := hk_pos p.2; omega)
              (cycCol p.2 (h p.2)) x.2 (w1 x.1)).trans ?_
          rw [Finset.sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ (card_closedWalks_le c (by have := hk_pos p.1; omega) _)
        have hRest : Rest.card ≤ n ^ (s - 2) * t ^ (E - ks p.1 - ks p.2 - (s - 2)) := by
          rw [Fintype.card_piFinset, Finset.prod_coe_sort ((Finset.univ.erase p.1).erase p.2)
            (fun i => (closedWalks c (by have := hk_pos i; omega : 0 < ks i) (cycCol i (h i))).card)]
          have hp2_mem : p.2 ∈ (Finset.univ : Finset (Fin s)).erase p.1 :=
            mem_erase.mpr ⟨hne_p.symm, mem_univ _⟩
          have hcR : ((Finset.univ.erase p.1).erase p.2).card = s - 2 := by
            rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (mem_univ p.1),
                Finset.card_univ, Fintype.card_fin]; omega
          calc _ ≤ ∏ i ∈ (Finset.univ.erase p.1).erase p.2, (n * t ^ (ks i - 1)) :=
                  Finset.prod_le_prod' fun i _ =>
                    card_closedWalks_le c (by have := hk_pos i; omega) (cycCol i (h i))
            _ = n ^ (s - 2) * t ^ (∑ i ∈ (Finset.univ.erase p.1).erase p.2, (ks i - 1)) := by
                  rw [Finset.prod_mul_distrib, Finset.prod_const, hcR, Finset.prod_pow_eq_pow_sum]
            _ = n ^ (s - 2) * t ^ (E - ks p.1 - ks p.2 - (s - 2)) := by
                  congr 2
                  have h1 : (∑ i ∈ (Finset.univ.erase p.1).erase p.2, (ks i - 1)) +
                      ∑ _i ∈ (Finset.univ.erase p.1).erase p.2, 1 =
                      ∑ i ∈ (Finset.univ.erase p.1).erase p.2, ks i := by
                    rw [← Finset.sum_add_distrib]
                    exact Finset.sum_congr rfl fun i _ =>
                      Nat.sub_add_cancel (by have := hk_pos i; omega)
                  have h2 := Finset.add_sum_erase Finset.univ ks (mem_univ p.1)
                  have h3 := Finset.add_sum_erase (Finset.univ.erase p.1) ks hp2_mem
                  simp only [Finset.sum_const, hcR, smul_eq_mul, mul_one] at h1
                  omega
        have hks_sum : ks p.1 + ks p.2 + (s - 2) ≤ E := by
          have hp2_mem : p.2 ∈ (Finset.univ : Finset (Fin s)).erase p.1 :=
            mem_erase.mpr ⟨hne_p.symm, mem_univ _⟩
          have hcR : ((Finset.univ.erase p.1).erase p.2).card = s - 2 := by
            rw [Finset.card_erase_of_mem hp2_mem, Finset.card_erase_of_mem (mem_univ p.1),
                Finset.card_univ, Fintype.card_fin]; omega
          have h1 : s - 2 ≤ ∑ i ∈ (Finset.univ.erase p.1).erase p.2, ks i := by
            calc s - 2 = ∑ _i ∈ (Finset.univ.erase p.1).erase p.2, 1 := by
                  rw [Finset.sum_const, hcR, smul_eq_mul, mul_one]
              _ ≤ _ := Finset.sum_le_sum fun i _ => by have := hk_pos i; omega
          have h2 := Finset.add_sum_erase Finset.univ ks (mem_univ p.1)
          have h3 := Finset.add_sum_erase (Finset.univ.erase p.1) ks hp2_mem
          omega
        calc (pairFix x).card
            ≤ (n * t ^ (ks p.1 - 1) * t ^ (ks p.2 - 1)) *
                (n ^ (s - 2) * t ^ (E - ks p.1 - ks p.2 - (s - 2))) := hle.trans (Nat.mul_le_mul hSpair hRest)
          _ = (n * n ^ (s - 2)) *
                (t ^ (ks p.1 - 1) * t ^ (ks p.2 - 1) * t ^ (E - ks p.1 - ks p.2 - (s - 2))) := by ring
          _ = n ^ (s - 1) * t ^ (E - s) := by
                rw [← pow_succ', show s - 2 + 1 = s - 1 by omega, ← pow_add, ← pow_add]
                congr 2; have := hk_pos p.1; have := hk_pos p.2; omega
      have ht_le_n : t ≤ n := by
        have : t = 1 * t := by ring
        calc t = 1 * t := by ring
          _ ≤ m * t := Nat.mul_le_mul_right t hm_pos
          _ ≤ n := by omega
      have hnt_step : n ^ (s - 1) * t ^ (E - s) ≤ n ^ s * t ^ (E - s - 1) := by
        have hEs : 1 ≤ E - s := by
          have : 3 * s ≤ E := by
            calc 3 * s = ∑ _i : Fin s, 3 := by simp [Finset.sum_const, smul_eq_mul]; ring
              _ ≤ E := Finset.sum_le_sum fun i _ => hk_pos i
          omega
        calc n ^ (s - 1) * t ^ (E - s)
            = n ^ (s - 1) * (t * t ^ (E - s - 1)) := by
                rw [← pow_succ', show E - s - 1 + 1 = E - s by omega]
          _ ≤ n ^ (s - 1) * (n * t ^ (E - s - 1)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht_le_n)
          _ = (n ^ (s - 1) * n) * t ^ (E - s - 1) := by ring
          _ = n ^ s * t ^ (E - s - 1) := by rw [← pow_succ, show s - 1 + 1 = s by omega]
      calc (badCross p).card
          ≤ ∑ x : Fin (ks p.1) × Fin (ks p.2), (pairFix x).card :=
              (Finset.card_le_card hsub_p).trans Finset.card_biUnion_le
        _ ≤ ∑ _x : Fin (ks p.1) × Fin (ks p.2), (n ^ s * t ^ (E - s - 1)) :=
              Finset.sum_le_sum fun x _ => (hfix_le x).trans hnt_step
        _ = ks p.1 * ks p.2 * n ^ s * t ^ (E - s - 1) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
                  Fintype.card_fin, smul_eq_mul]; ring
    have hsum1 : ∑ i : Fin s, (ks i) ^ 2 ≤ E ^ 2 := by
      rw [show E ^ 2 = (∑ i : Fin s, ks i) * (∑ j : Fin s, ks j) by ring, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    have hsum2 : ∑ p ∈ pairsS, ks p.1 * ks p.2 ≤ E ^ 2 := by
      rw [show E ^ 2 = ∑ p : Fin s × Fin s, ks p.1 * ks p.2 by
        rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, sq]]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hnat : (HomsCol h \ RainCol h).card ≤ 2 * E ^ 2 * n ^ s * t ^ (E - s - 1) := by
      calc (HomsCol h \ RainCol h).card
          ≤ (Finset.univ.biUnion badSame).card + (pairsS.biUnion badCross).card :=
              (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        _ ≤ (∑ i : Fin s, (badSame i).card) + (∑ p ∈ pairsS, (badCross p).card) :=
              Nat.add_le_add Finset.card_biUnion_le Finset.card_biUnion_le
        _ ≤ (∑ i : Fin s, (ks i) ^ 2 * n ^ s * t ^ (E - s - 1)) +
              (∑ p ∈ pairsS, ks p.1 * ks p.2 * n ^ s * t ^ (E - s - 1)) :=
              Nat.add_le_add (Finset.sum_le_sum fun i _ => hsame_i i)
                (Finset.sum_le_sum hcross_p)
        _ = ((∑ i : Fin s, (ks i) ^ 2) + ∑ p ∈ pairsS, ks p.1 * ks p.2) *
              (n ^ s * t ^ (E - s - 1)) := by
              rw [add_mul, Finset.sum_mul, Finset.sum_mul]
              congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ (E ^ 2 + E ^ 2) * (n ^ s * t ^ (E - s - 1)) :=
              Nat.mul_le_mul_right _ (Nat.add_le_add hsum1 hsum2)
        _ = 2 * E ^ 2 * n ^ s * t ^ (E - s - 1) := by ring
    exact_mod_cast hnat
  -- Embed `ColFam.biUnion RainCol` disjointly into `rainbowEmbeddings c (graphDisjointCycles ks)`.
  let toEmb (w : ∀ i : Fin s, Fin (ks i) → Fin n) : Fin E → Fin n := fun u =>
    let blk := (cycleOff_unique_block ks (by omega) u).exists
    w blk.choose ⟨u.val - cycleOff ks blk.choose, by have := blk.choose_spec; omega⟩
  have htoEmb_apply : ∀ w (i : Fin s) (x : Fin (ks i)),
      toEmb w ⟨cycleOff ks i + x.val,
        lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) (sliceOff_add_le ks i)⟩ = w i x := by
    intro w i x
    let u : Fin E := ⟨cycleOff ks i + x.val,
      lt_of_lt_of_le (Nat.add_lt_add_left x.isLt _) (sliceOff_add_le ks i)⟩
    have hu := cycleOff_unique_block ks (by omega) u
    have hspec : ∀ (j : Fin s) (hj : cycleOff ks j ≤ u.val ∧ u.val < cycleOff ks j + ks j),
        w j ⟨u.val - cycleOff ks j, Nat.sub_lt_left_of_lt_add hj.1 hj.2⟩ = w i x := by
      intro j hj
      have hji : j = i := hu.unique hj ⟨Nat.le_add_right _ _, Nat.add_lt_add_left x.isLt _⟩
      subst hji
      exact congrArg (w j) (Fin.ext (Nat.add_sub_cancel_left (cycleOff ks j) x.val))
    exact hspec (hu.exists.choose) hu.exists.choose_spec
  have htoEmb_inj : Function.Injective toEmb := by
    intro w₁ w₂ heq; funext i x
    rw [← htoEmb_apply w₁ i x, ← htoEmb_apply w₂ i x, heq]
  have hRain_disj : (ColFam : Set _).PairwiseDisjoint (fun h => (RainCol h).image toEmb) := by
    intro h₁ hh₁ h₂ hh₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro φ h1 h2
    rcases mem_image.mp h1 with ⟨w₁, hw₁, rfl⟩
    rcases mem_image.mp h2 with ⟨w₂, hw₂, hφeq⟩
    have hweq : w₁ = w₂ := htoEmb_inj hφeq.symm
    subst hweq
    apply hne; funext i
    have hce : cycCol i (h₁ i) = cycCol i (h₂ i) := funext fun j => by
      have h1' := (Fintype.mem_piFinset.mp (mem_filter.mp hw₁).1 i |> mem_filter.mp).2 j
      have h2' := (Fintype.mem_piFinset.mp (mem_filter.mp hw₂).1 i |> mem_filter.mp).2 j
      exact h1'.2.symm.trans h2'.2
    rcases catTuple_pair_inj (hsplit i) hce with ⟨h12, hp2⟩
    rcases catTuple_pair_inj (Nat.add_sub_of_le (ha_le i)) h12 with ⟨hp11, hp12⟩
    exact Prod.ext (Prod.ext hp11 hp12) hp2
  have hRain_sub : ColFam.biUnion (fun h => (RainCol h).image toEmb) ⊆
      rainbowEmbeddings c (graphDisjointCycles ks) := by
    intro φ hφ
    rcases mem_biUnion.mp hφ with ⟨h, hh, hφi⟩
    rcases mem_image.mp hφi with ⟨w, hw, rfl⟩
    rcases mem_filter.mp hw with ⟨hwH, hw_inj⟩
    have hmem_h := Fintype.mem_piFinset.mp hh
    have hmem_w := Fintype.mem_piFinset.mp hwH
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · intro u₁ u₂ heq
      have h1 := (cycleOff_unique_block ks (by omega) u₁).exists
      have h2 := (cycleOff_unique_block ks (by omega) u₂).exists
      have h1e : toEmb w u₁ = w h1.choose ⟨u₁.val - cycleOff ks h1.choose, by have := h1.choose_spec; omega⟩ := rfl
      have h2e : toEmb w u₂ = w h2.choose ⟨u₂.val - cycleOff ks h2.choose, by have := h2.choose_spec; omega⟩ := rfl
      rw [h1e, h2e] at heq
      rcases hw_inj _ _ _ _ heq with ⟨hi, hx⟩
      have h1s := h1.choose_spec
      have h2s := h2.choose_spec
      change u₁.val - cycleOff ks h1.choose = u₂.val - cycleOff ks h2.choose at hx
      rw [hi] at hx h1s
      exact Fin.ext (by omega)
    · intro u₁ v₁ u₂ v₂ ha1 ha2 hce
      rcases ha1 with ⟨i₁, ha11, ha12, hb11, hb12, hadj1⟩
      rcases ha2 with ⟨i₂, ha21, ha22, hb21, hb22, hadj2⟩
      let x1 : Fin (ks i₁) := ⟨u₁.val - cycleOff ks i₁, Nat.sub_lt_left_of_lt_add ha11 ha12⟩
      let y1 : Fin (ks i₁) := ⟨v₁.val - cycleOff ks i₁, Nat.sub_lt_left_of_lt_add hb11 hb12⟩
      let x2 : Fin (ks i₂) := ⟨u₂.val - cycleOff ks i₂, Nat.sub_lt_left_of_lt_add ha21 ha22⟩
      let y2 : Fin (ks i₂) := ⟨v₂.val - cycleOff ks i₂, Nat.sub_lt_left_of_lt_add hb21 hb22⟩
      have hu1e : u₁ = ⟨cycleOff ks i₁ + x1.val, by have := sliceOff_add_le ks i₁; have := x1.isLt; unfold cycleOff sliceOff at *; omega⟩ := Fin.ext (by dsimp [x1]; omega)
      have hv1e : v₁ = ⟨cycleOff ks i₁ + y1.val, by have := sliceOff_add_le ks i₁; have := y1.isLt; unfold cycleOff sliceOff at *; omega⟩ := Fin.ext (by dsimp [y1]; omega)
      have hu2e : u₂ = ⟨cycleOff ks i₂ + x2.val, by have := sliceOff_add_le ks i₂; have := x2.isLt; unfold cycleOff sliceOff at *; omega⟩ := Fin.ext (by dsimp [x2]; omega)
      have hv2e : v₂ = ⟨cycleOff ks i₂ + y2.val, by have := sliceOff_add_le ks i₂; have := y2.isLt; unfold cycleOff sliceOff at *; omega⟩ := Fin.ext (by dsimp [y2]; omega)
      rw [hu1e, hv1e, hu2e, hv2e, htoEmb_apply, htoEmb_apply, htoEmb_apply, htoEmb_apply] at hce
      have hedge_col : ∀ (i : Fin s) (x y : Fin (ks i)),
          (graphCycle (ks i)).Adj x y →
          ∃ j : Fin (ks i), s(x, y) = s(j, cycNext (by have := hk_pos i; omega) j) ∧
            c.color (w i x) (w i y) = cycCol i (h i) j := by
        intro i x y ⟨_, hxy⟩
        have hw_c := (mem_filter.mp (hmem_w i)).2
        rcases hxy with hfwd | hbwd
        · refine ⟨x, ?_, (hw_c x).2.symm ▸ by
            have hn : cycNext (by have := hk_pos i; omega) x = y := Fin.ext hfwd
            rw [hn]⟩
          have hn : cycNext (by have := hk_pos i; omega) x = y := Fin.ext hfwd
          rw [hn]
        · refine ⟨y, ?_, by
            rw [c.symm]
            have hn : cycNext (by have := hk_pos i; omega) y = x := Fin.ext hbwd
            rw [← hn]; exact (hw_c y).2⟩
          have hn : cycNext (by have := hk_pos i; omega) y = x := Fin.ext hbwd
          rw [hn, Sym2.eq_swap]
      rcases hedge_col i₁ x1 y1 hadj1 with ⟨j1, hs1, hc1⟩
      rcases hedge_col i₂ x2 y2 hadj2 with ⟨j2, hs2, hc2⟩
      have hjeq : cycCol i₁ (h i₁) j1 = cycCol i₂ (h i₂) j2 :=
        hc1.symm.trans (hce.trans hc2)
      have hi_eq : i₁ = i₂ := by
        by_contra hne
        have m1 := hcycCol_mem i₁ (h i₁) (hmem_h i₁) j1
        have m2 := hcycCol_mem i₂ (h i₂) (hmem_h i₂) j2
        rw [hjeq] at m1
        exact Finset.disjoint_left.mp (hd_cross i₁ i₂ hne) m1 m2
      subst hi_eq
      have hj_eq : j1 = j2 := hcycCol_inj i₁ (h i₁) (hmem_h i₁) hjeq
      rw [hj_eq] at hs1
      rcases Sym2.eq_iff.mp (hs1.trans hs2.symm) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · have hux : u₁ = u₂ := by rw [hu1e, hu2e]; exact Fin.ext (by simp [hx])
        have huy : v₁ = v₂ := by rw [hv1e, hv2e]; exact Fin.ext (by simp [hy])
        rw [hux, huy]
      · have hux : u₁ = v₂ := by rw [hu1e, hv2e]; exact Fin.ext (by simp [hx])
        have huy : v₁ = u₂ := by rw [hv1e, hu2e]; exact Fin.ext (by simp [hy])
        rw [hux, huy, Sym2.eq_swap]
  have hsum_Rain : ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) -
      (K_tot : ℝ) * (2 * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1)) ≤
      ((rainbowEmbeddings c (graphDisjointCycles ks)).card : ℝ) := by
    have h1 : ∑ h ∈ ColFam, ((RainCol h).card : ℝ) ≤
        ((rainbowEmbeddings c (graphDisjointCycles ks)).card : ℝ) := by
      have hcard_i : ∀ h, ((RainCol h).image toEmb).card = (RainCol h).card :=
        fun h => Finset.card_image_of_injective _ htoEmb_inj
      have hbi := (Finset.card_biUnion hRain_disj).symm.trans_le (Finset.card_le_card hRain_sub)
      simp_rw [hcard_i] at hbi; exact_mod_cast hbi
    have h2 : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) - ((HomsCol h \ RainCol h).card : ℝ) ≤
        ((RainCol h).card : ℝ) := fun h _ => by
      have hsd := Finset.card_sdiff_add_card_inter (HomsCol h) (RainCol h)
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _)] at hsd
      have : ((HomsCol h \ RainCol h).card : ℝ) + ((RainCol h).card : ℝ) =
          ((HomsCol h).card : ℝ) := by exact_mod_cast hsd
      linarith
    have h3 : ∑ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤
        (K_tot : ℝ) * (2 * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1)) :=
      (Finset.sum_le_sum hNI_per).trans_eq (by
        rw [Finset.sum_const, hColFam_card, nsmul_eq_mul])
    have h4 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib] at h4
    linarith
  have hNI_half : 2 * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1) ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) := by
    have hnt : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
      have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      linarith
    have hpow_n : (n : ℝ) ^ s ≤ ((m : ℝ) + 1) ^ s * (t : ℝ) ^ s := by
      calc _ ≤ (((m : ℝ) + 1) * (t : ℝ)) ^ s := pow_le_pow_left₀ hn_r.le hnt s
        _ = _ := mul_pow _ _ _
    have ht_r' : (2 : ℝ) ^ (s + 2) * (E : ℝ) ^ 2 * ((m : ℝ) + 1) ^ s ≤ (t : ℝ) := by
      exact_mod_cast ht
    have hEs : s + 1 ≤ E := by
      have : 3 * s ≤ E := by
        calc 3 * s = ∑ _i : Fin s, 3 := by simp [Finset.sum_const, smul_eq_mul]; ring
          _ ≤ E := Finset.sum_le_sum fun i _ => hk_pos i
      omega
    have h2s : (2 : ℝ) ^ (s + 2) = 2 * 2 * (2 : ℝ) ^ s := by rw [pow_add]; ring
    have hmul : 2 * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1) * (2 * (2 : ℝ) ^ s) ≤
        (t : ℝ) ^ E := by
      calc _ = (2 : ℝ) ^ (s + 2) * (E : ℝ) ^ 2 * (n : ℝ) ^ s * (t : ℝ) ^ (E - s - 1) := by
              rw [h2s]; ring
        _ ≤ (2 : ℝ) ^ (s + 2) * (E : ℝ) ^ 2 * (((m : ℝ) + 1) ^ s * (t : ℝ) ^ s) *
              (t : ℝ) ^ (E - s - 1) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hpow_n (by positivity)) (by positivity)
        _ = ((2 : ℝ) ^ (s + 2) * (E : ℝ) ^ 2 * ((m : ℝ) + 1) ^ s) *
              ((t : ℝ) ^ s * (t : ℝ) ^ (E - s - 1)) := by ring
        _ ≤ (t : ℝ) * ((t : ℝ) ^ s * (t : ℝ) ^ (E - s - 1)) :=
              mul_le_mul_of_nonneg_right ht_r' (by positivity)
        _ = (t : ℝ) ^ E := by
              rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [show (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) = (t : ℝ) ^ E / (2 * (2 : ℝ) ^ s) by ring]
    exact (le_div_iff₀ (by positivity)).mpr hmul
  have hK1 : (1 : ℝ) ≤ (K_tot : ℝ) := by exact_mod_cast hK_tot_pos
  have ht_lb : (n : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    linarith
  have hmain_lb : (1 / (2 ^ (s + 1) * ((m : ℝ) + 1) ^ E)) * (n : ℝ) ^ E ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) := by
    have htp : ((n : ℝ) / ((m : ℝ) + 1)) ^ E ≤ (t : ℝ) ^ E :=
      pow_le_pow_left₀ (by positivity) ht_lb E
    calc (1 / (2 ^ (s + 1) * ((m : ℝ) + 1) ^ E)) * (n : ℝ) ^ E
        = (1 / 2 : ℝ) * (((n : ℝ) / ((m : ℝ) + 1)) ^ E / (2 : ℝ) ^ s) := by
            rw [div_pow, pow_succ]; field_simp [(show (m : ℝ) + 1 ≠ 0 by linarith)]
      _ ≤ (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htp (by positivity)) (by norm_num)
  have hcomb : (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s) ≤
      ((rainbowEmbeddings c (graphDisjointCycles ks)).card : ℝ) := by
    have hK_mul := mul_le_mul_of_nonneg_right hNI_half hK_tot_r.le
    have h1 := mul_le_mul_of_nonneg_right hK1
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((t : ℝ) ^ E / (2 : ℝ) ^ s))
    linarith [hsum_Homs, hsum_Rain, hK_mul, h1]
  exact hmain_lb.trans hcomb

/-- **Positive Rainbow Density for 2-Regular Graphs on `[E + 3s, 3E]`:** -/
theorem hasPositiveRainbowDensityAt_disjointCycles_add_3s {s m : ℕ}
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm_lo : (∑ j : Fin s, ks j) + 3 * s ≤ m) (hm_hi : m ≤ 3 * ∑ j : Fin s, ks j) :
    HasPositiveRainbowDensityAt (graphDisjointCycles ks) m :=
  ⟨1 / (2 ^ (s + 1) * ((m : ℝ) + 1) ^ (∑ j : Fin s, ks j)), by positivity,
   2 ^ (s + 2) * (∑ j : Fin s, ks j) ^ 2 * (m + 1) ^ s,
   fun _ ht c => card_rainbowEmbeddings_disjointCycles_lb c ks hs hk_pos hk_cub hm_lo hm_hi rfl ht⟩

/-- **Constant-Per-Component Slack `+3s` for 2-Regular Graphs (ALL `m ≥ E + 3s`):** -/
theorem hasRainbow_disjointCycles_add_3s {n m t s : ℕ} (c : BalancedColoring n m t)
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm : (∑ j : Fin s, ks j) + 3 * s ≤ m) (hn : n = m * t + 1)
    (ht : 2 ^ (s + 2) * (∑ j : Fin s, ks j) ^ 2 * (m + 1) ^ s ≤ t) :
    HasRainbow c (graphDisjointCycles ks) := by
  by_cases h3 : m ≤ 3 * ∑ j : Fin s, ks j
  · have hlb := card_rainbowEmbeddings_disjointCycles_lb c ks hs hk_pos hk_cub hm h3 hn ht
    have hpos : (0 : ℝ) < ((rainbowEmbeddings c (graphDisjointCycles ks)).card : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by
        have := hk_pos ⟨0, by omega⟩; exact_mod_cast (by omega : 0 < n)
      exact lt_of_lt_of_le (by positivity) hlb
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hpos) with ⟨f, hf⟩
    have hf' := (mem_filter.mp hf).2
    exact ⟨⟨f, hf'.1⟩, fun u1 v1 u2 v2 ha1 ha2 hc => hf'.2 u1 v1 u2 v2 ha1 ha2 hc⟩
  · have he := graphDisjointCycles_edgeFinset_card ks hk_pos
    have ht1 : 1 ≤ t := by
      have := hk_pos ⟨0, by omega⟩
      have hE : 0 < ∑ j : Fin s, ks j :=
        lt_of_lt_of_le (by omega) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ ⟨0, by omega⟩))
      exact le_trans (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos hE 2))
        (pow_pos (Nat.succ_pos m) _)) ht
    exact Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3 c hn ht1
      (graphDisjointCycles ks) (by rw [he])
      (graphDisjointCycles_backDeg_le_two ks (by omega) hk_pos)
      (by rw [he]; omega)

theorem hasBalancedRainbowPropertyAt_disjointCycles_add_3s {s m : ℕ}
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm : (∑ j : Fin s, ks j) + 3 * s ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCycles ks) m :=
  ⟨2 ^ (s + 2) * (∑ j : Fin s, ks j) ^ 2 * (m + 1) ^ s,
   fun _ ht c => hasRainbow_disjointCycles_add_3s c ks hs hk_pos hk_cub hm rfl ht⟩

theorem fc_hasRainbow_disjointCycles_add_3s {s m : ℕ}
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (hm : (∑ j : Fin s, ks j) + 3 * s ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCycles ks).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_disjointCycles_add_3s ks hs hk_pos hk_cub hm with ⟨t₀, ht₀⟩
  have hm_pos : 0 < m := by
    have := hk_pos ⟨0, by omega⟩
    have : ks ⟨0, by omega⟩ ≤ ∑ j : Fin s, ks j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl C hbal))⟩

/-- **Exact Zero-Density vs Positive-Density Window for 2-Regular Graphs:**
When `∑ i, ks i = 2^d - 2`: zero density at `m = 2^d`, positive density on `[2^d - 2 + 3s, 3(2^d - 2)]`. -/
theorem disjointCycles_positive_density_window {s d : ℕ} (ks : Fin s → ℕ)
    (hs : 2 ≤ s) (hd : 3 ≤ d) (hE : ∑ j : Fin s, ks j = 2 ^ d - 2)
    (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3) :
    ¬ HasPositiveRainbowDensityAt (graphDisjointCycles ks) (2 ^ d) ∧
    ∀ m : ℕ, 2 ^ d - 2 + 3 * s ≤ m → m ≤ 3 * (2 ^ d - 2) →
      HasPositiveRainbowDensityAt (graphDisjointCycles ks) m := by
  refine ⟨?_, fun m hlo hhi =>
    hasPositiveRainbowDensityAt_disjointCycles_add_3s ks hs hk_pos hk_cub (by omega) (by omega)⟩
  let G' : SimpleGraph (Fin (2 ^ d - 2)) :=
    { Adj := fun u v => (graphDisjointCycles ks).Adj (u.cast hE.symm) (v.cast hE.symm)
      symm := ⟨fun _ _ h => (graphDisjointCycles ks).symm.symm _ _ h⟩
      loopless := ⟨fun _ h => (graphDisjointCycles ks).loopless.irrefl _ h⟩ }
  have hreg : ∀ u : Fin (2 ^ d - 2), G'.degree u = 2 := fun u => by
    have hbij : (G'.neighborFinset u).card =
        ((graphDisjointCycles ks).neighborFinset (u.cast hE.symm)).card :=
      Finset.card_bij (fun v _ => v.cast hE.symm)
        (fun v hv => (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (by simpa [G'] using (SimpleGraph.mem_neighborFinset _ _ _).mp hv))
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun w hw => ⟨w.cast hE, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          (by simpa [G'] using (SimpleGraph.mem_neighborFinset _ _ _).mp hw), Fin.ext rfl⟩)
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hbij,
        SimpleGraph.card_neighborFinset_eq_degree,
        graphDisjointCycles_degree_eq_two ks (by omega) hk_pos]
  have hno := not_hasPositiveRainbowDensityAt_2regular_slack2 hd G' hreg
  intro ⟨ε, hε, t₀, ht₀⟩
  apply hno
  refine ⟨ε, hε, t₀, fun t ht c => ?_⟩
  have hlb := ht₀ t ht c
  have hcard : (rainbowEmbeddings c (graphDisjointCycles ks)).card =
      (rainbowEmbeddings c G').card :=
    Finset.card_bij (fun f _ u => f (u.cast hE.symm))
      (fun f hf => mem_filter.mpr ⟨mem_univ _,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val ((mem_filter.mp hf).2.1 h)),
        fun u1 v1 u2 v2 h1 h2 hc => by
          have hs := (mem_filter.mp hf).2.2 _ _ _ _ h1 h2 hc
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val e1),
              Fin.ext (by simpa using congrArg Fin.val e2)⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val e1),
              Fin.ext (by simpa using congrArg Fin.val e2)⟩)⟩)
      (fun _ _ _ _ h => funext fun u => by simpa using congrFun h (u.cast hE))
      (fun g hg => ⟨fun u => g (u.cast hE), mem_filter.mpr ⟨mem_univ _,
        fun _ _ h => Fin.ext (by simpa using congrArg Fin.val ((mem_filter.mp hg).2.1 h)),
        fun u1 v1 u2 v2 h1 h2 hc => by
          have hs := (mem_filter.mp hg).2.2 (u1.cast hE) (v1.cast hE) (u2.cast hE) (v2.cast hE)
            (by simpa [G'] using h1) (by simpa [G'] using h2) hc
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val e1),
              Fin.ext (by simpa using congrArg Fin.val e2)⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val e1),
              Fin.ext (by simpa using congrArg Fin.val e2)⟩)⟩,
        funext fun u => by simp⟩)
  rw [hcard, hE] at hlb
  exact hlb

/-- **Spotlight Corollary (`s = 2`): `C_{k₀} ⊔ C_{k₁}` at `m ≥ k₀ + k₁ + 6`.** -/
theorem hasBalancedRainbowPropertyAt_twoCycles_add_6 {k0 k1 m : ℕ}
    (h0 : 3 ≤ k0) (h1 : 3 ≤ k1)
    (hc0 : 8000 * (k0 + k1) ^ 2 ≤ k0 ^ 3) (hc1 : 8000 * (k0 + k1) ^ 2 ≤ k1 ^ 3)
    (hm : k0 + k1 + 6 ≤ m) :
    HasBalancedRainbowPropertyAt (graphDisjointCycles ![k0, k1]) m := by
  have hsum : ∑ j : Fin 2, (![k0, k1] : Fin 2 → ℕ) j = k0 + k1 := by simp [Fin.sum_univ_two]
  exact hasBalancedRainbowPropertyAt_disjointCycles_add_3s ![k0, k1] (by decide)
    (fun i => by fin_cases i <;> simpa)
    (fun i => by rw [hsum]; fin_cases i <;> simpa)
    (by rw [hsum]; omega)

theorem fc_hasRainbow_twoCycles_add_6 {k0 k1 m : ℕ}
    (h0 : 3 ≤ k0) (h1 : 3 ≤ k1)
    (hc0 : 8000 * (k0 + k1) ^ 2 ≤ k0 ^ 3) (hc1 : 8000 * (k0 + k1) ^ 2 ≤ k1 ^ 3)
    (hm : k0 + k1 + 6 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphDisjointCycles ![k0, k1]).Copy ⊤, FCIsRainbow f.toHom C := by
  have hsum : ∑ j : Fin 2, (![k0, k1] : Fin 2 → ℕ) j = k0 + k1 := by simp [Fin.sum_univ_two]
  exact fc_hasRainbow_disjointCycles_add_3s ![k0, k1] (by decide)
    (fun i => by fin_cases i <;> simpa)
    (fun i => by rw [hsum]; fin_cases i <;> simpa)
    (by rw [hsum]; omega)

/-- **4-Integer Window for `C_{2^{d-1} - 1} ⊔ C_{2^{d-1} - 1}` (`d ≥ 16`):**
Zero density at `m = 2^d`, positive density for ALL `m ∈ [2^d + 4, 3(2^d - 2)]`. -/
theorem twoCycles_equal_positive_density_window {d : ℕ} (hd : 16 ≤ d) :
    let k := 2 ^ (d - 1) - 1
    ¬ HasPositiveRainbowDensityAt (graphDisjointCycles ![k, k]) (2 ^ d) ∧
    ∀ m : ℕ, 2 ^ d + 4 ≤ m → m ≤ 3 * (2 ^ d - 2) →
      HasPositiveRainbowDensityAt (graphDisjointCycles ![k, k]) m := by
  intro k
  have hpow : 32768 ≤ 2 ^ (d - 1) := by
    calc 32768 = 2 ^ 15 := by norm_num
      _ ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2d : 2 ^ d = 2 * 2 ^ (d - 1) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ']
  have hsum : ∑ j : Fin 2, (![k, k] : Fin 2 → ℕ) j = 2 ^ d - 2 := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have hcub : 8000 * (2 ^ d - 2) ^ 2 ≤ k ^ 3 := by
    have hk : 32000 ≤ k := by dsimp [k]; omega
    have : 2 ^ d - 2 = 2 * k := by omega
    rw [this]; nlinarith
  have hw := disjointCycles_positive_density_window ![k, k] (by decide) (by omega) hsum
    (fun i => by fin_cases i <;> dsimp [k] <;> omega)
    (fun i => by rw [hsum]; fin_cases i <;> simpa)
  exact ⟨hw.1, fun m hlo hhi => hw.2 m (by omega) hhi⟩

/-! ### Section 4 (Pillar C): Universal 2-Core Pendant-Tree Lifting -/

/-- **Lifting `HasBalancedRainbowPropertyAt` through `PeelsFrom` (pendant-tree attachment).** -/
theorem hasBalancedRainbowPropertyAt_of_peelsFrom {k k₀ m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (C : SimpleGraph (Fin k₀)) [DecidableRel C.Adj]
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin k₀ ≃ S) (hadj : ∀ a b : Fin k₀, C.Adj a b ↔ H.Adj (e a).1 (e b).1)
    (hm_ge : H.edgeFinset.card ≤ m) (hm_pos : 0 < m)
    (hC : HasBalancedRainbowPropertyAt C m) :
    HasBalancedRainbowPropertyAt H m := by
  rcases hC with ⟨t₀, ht₀⟩
  refine ⟨max t₀ (k - 1), fun t ht c => ?_⟩
  have hr := ht₀ t (le_trans (le_max_left _ _) ht) c
  have hOnU := hasRainbowOn_of_hasRainbow (Finset.univ : Finset (Fin k₀)) hr
  let e' : (Finset.univ : Finset (Fin k₀)) ≃ S :=
    { toFun := fun x => e x.1
      invFun := fun y => ⟨e.symm y, mem_univ _⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => e.apply_symm_apply y }
  have hOnS := hasRainbowOn_of_inducedEquiv e' (fun a b => hadj a.1 b.1) (by omega) hOnU
  exact hasRainbow_of_hasRainbowOn_univ
    (greedy_forest_extension c H rfl hm_ge hm_pos (le_trans (le_max_right _ _) ht) hpeel hOnS)

theorem fc_hasRainbow_of_peelsFrom {k k₀ m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (C : SimpleGraph (Fin k₀)) [DecidableRel C.Adj]
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin k₀ ≃ S) (hadj : ∀ a b : Fin k₀, C.Adj a b ↔ H.Adj (e a).1 (e b).1)
    (hm_ge : H.edgeFinset.card ≤ m) (hm_pos : 0 < m)
    (hC : HasBalancedRainbowPropertyAt C m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ col : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced col →
        ∃ f : H.Copy ⊤, FCIsRainbow f.toHom col := by
  rcases hasBalancedRainbowPropertyAt_of_peelsFrom H C S hpeel e hadj hm_ge hm_pos hC with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht col hbal =>
    (hasRainbow_iff_fc_copy hm_pos rfl col hbal H).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC hm_pos rfl col hbal))⟩

/-- Rainbow embeddings of the induced subgraph `H[T]` (functions `T → Fin n`). -/
private noncomputable def rainbowOnEmbeddings {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) (T : Finset (Fin k)) : Finset (T → Fin n) :=
  Finset.univ.filter fun f =>
    Function.Injective f ∧
    ∀ u₁ v₁ u₂ v₂ : T, H.Adj u₁.1 v₁.1 → H.Adj u₂.1 v₂.1 →
      c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁.1, v₁.1) = s(u₂.1, v₂.1)

private lemma mem_rainbowOnEmbeddings_iff {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) (T : Finset (Fin k)) (f : T → Fin n) :
    f ∈ rainbowOnEmbeddings c H T ↔
      Function.Injective f ∧
      ∀ u₁ v₁ u₂ v₂ : T, H.Adj u₁.1 v₁.1 → H.Adj u₂.1 v₂.1 →
        c.color (f u₁) (f v₁) = c.color (f u₂) (f v₂) → s(u₁.1, v₁.1) = s(u₂.1, v₂.1) := by
  simp [rainbowOnEmbeddings]

private lemma card_rainbowOnEmbeddings_step {n m t k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hn : n = m * t + 1) (hm_ge : H.edgeFinset.card ≤ m) (hm_pos : 0 < m)
    (ht : 2 * k ≤ t) {T : Finset (Fin k)} {v : Fin k} (hv : v ∉ T)
    (hdeg : (T.filter (H.Adj v)).card ≤ 1) :
    ((n : ℝ) / (4 * (m : ℝ))) * ((rainbowOnEmbeddings c H T).card : ℝ) ≤
    ((rainbowOnEmbeddings c H (insert v T)).card : ℝ) := by
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hn_le_2mt : (n : ℝ) ≤ 2 * (m : ℝ) * (t : ℝ) := by
    have : 1 ≤ m * t := by
      have : 1 ≤ t := by
        by_contra h0; have : t = 0 := by omega
        subst this; have := Fin.isLt v; omega
      exact Nat.mul_pos hm_pos this
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (m : ℝ) * (t : ℝ) := by exact_mod_cast ‹1 ≤ m * t›
    linarith
  have ht2_ge : (n : ℝ) / (4 * (m : ℝ)) ≤ (t : ℝ) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hT_lt : T.card < k := by
    have hcard := Finset.card_le_card (Finset.subset_univ (insert v T))
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin] at hcard; omega
  let extFn (f : T → Fin n) (x : Fin n) : (↥(insert v T)) → Fin n := fun y =>
    if hy : y.1 = v then x else f ⟨y.1, (mem_insert.mp y.2).resolve_left hy⟩
  have hbase_ext : ∀ f ∈ rainbowOnEmbeddings c H T,
      ∃ E : Finset (Fin n),
        (n : ℝ) / (4 * (m : ℝ)) ≤ (E.card : ℝ) ∧
        ∀ x ∈ E, extFn f x ∈ rainbowOnEmbeddings c H (insert v T) := by
    intro f hf
    rcases (mem_rainbowOnEmbeddings_iff c H T f).mp hf with ⟨hinj, hrain⟩
    by_cases h0 : (T.filter (H.Adj v)).card = 0
    · let E := Finset.univ \ (Finset.univ.image f)
      refine ⟨E, ?_, fun x hx => ?_⟩
      · have hEc : n - T.card ≤ E.card := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (Finset.univ.image f))
          have hi : (Finset.univ.image f).card ≤ T.card := Finset.card_image_le.trans (by simp)
          simp only [Finset.card_univ, Fintype.card_fin] at hs
          change n - T.card ≤ (Finset.univ \ Finset.univ.image f).card; omega
        have ht_le_n : t ≤ n := by
          have := Nat.mul_le_mul_right t hm_pos; omega
        have hnat : t ≤ 2 * E.card := by omega
        have hr : (t : ℝ) / 2 ≤ (E.card : ℝ) := by
          have : (t : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hnat
          linarith
        exact ht2_ge.trans hr
      · have hx_not : x ∉ Finset.univ.image f := (mem_sdiff.mp hx).2
        have hno_v : ∀ w ∈ T, ¬ H.Adj v w := fun w hw hvw => by
          have := Finset.card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, hvw⟩⟩; omega
        refine (mem_rainbowOnEmbeddings_iff c H (insert v T) (extFn f x)).mpr ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
          · exact Subtype.ext (ha.trans hb.symm)
          · simp only [extFn, dif_pos ha, dif_neg hb] at hab
            exact (hx_not (mem_image.mpr ⟨⟨b.1, (mem_insert.mp b.2).resolve_left hb⟩, mem_univ _, hab.symm⟩)).elim
          · simp only [extFn, dif_neg ha, dif_pos hb] at hab
            exact (hx_not (mem_image.mpr ⟨⟨a.1, (mem_insert.mp a.2).resolve_left ha⟩, mem_univ _, hab⟩)).elim
          · simp only [extFn, dif_neg ha, dif_neg hb] at hab
            exact Subtype.ext (congrArg (Subtype.val : T → Fin k) (hinj hab))
        · intro u₁ v₁ u₂ v₂ ha1 ha2 hc
          have hne1 : u₁.1 ≠ v := fun h => by
            rw [h] at ha1; rcases mem_insert.mp v₁.2 with hv1 | hv1
            · exact H.ne_of_adj ha1 hv1.symm
            · exact hno_v v₁.1 hv1 ha1
          have hne2 : v₁.1 ≠ v := fun h => by
            rw [h] at ha1; exact hno_v u₁.1 ((mem_insert.mp u₁.2).resolve_left hne1) ha1.symm
          have hne3 : u₂.1 ≠ v := fun h => by
            rw [h] at ha2; rcases mem_insert.mp v₂.2 with hv2 | hv2
            · exact H.ne_of_adj ha2 hv2.symm
            · exact hno_v v₂.1 hv2 ha2
          have hne4 : v₂.1 ≠ v := fun h => by
            rw [h] at ha2; exact hno_v u₂.1 ((mem_insert.mp u₂.2).resolve_left hne3) ha2.symm
          simp only [extFn, dif_neg hne1, dif_neg hne2, dif_neg hne3, dif_neg hne4] at hc
          exact hrain ⟨u₁.1, (mem_insert.mp u₁.2).resolve_left hne1⟩
            ⟨v₁.1, (mem_insert.mp v₁.2).resolve_left hne2⟩
            ⟨u₂.1, (mem_insert.mp u₂.2).resolve_left hne3⟩
            ⟨v₂.1, (mem_insert.mp v₂.2).resolve_left hne4⟩ ha1 ha2 hc
    · have h1 : (T.filter (H.Adj v)).card = 1 := by omega
      rcases Finset.card_eq_one.mp h1 with ⟨u, hu_eq⟩
      have hu_mem : u ∈ T ∧ H.Adj v u :=
        mem_filter.mp (by rw [hu_eq]; exact mem_singleton_self u)
      have huniq : ∀ w ∈ T, H.Adj v w → w = u := fun w hw hvw =>
        mem_singleton.mp (by rw [← hu_eq]; exact mem_filter.mpr ⟨hw, hvw⟩)
      let fTot : Fin k → Fin n := fun x => if hx : x ∈ T then f ⟨x, hx⟩ else ⟨0, by omega⟩
      let E_T := H.edgeFinset.filter fun ed => ∀ w ∈ ed, w ∈ T
      have hET_lt : E_T.card < m := by
        have hss : E_T ⊂ H.edgeFinset := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset _ _, fun heq => by
            have hm : s(v, u) ∈ E_T := heq.symm ▸ SimpleGraph.mem_edgeFinset.mpr hu_mem.2
            exact hv ((mem_filter.mp hm).2 v (Sym2.mem_mk_left v u))⟩
        exact lt_of_lt_of_le (Finset.card_lt_card hss) hm_ge
      let edgeCol : Sym2 (Fin k) → Fin m :=
        Sym2.lift ⟨fun a b => c.color (fTot a) (fTot b), fun a b => c.symm _ _⟩
      let usedCols := E_T.image edgeCol
      have hfresh_ne : (Finset.univ \ usedCols).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]; intro hemp
        have hle := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
        have huc : usedCols.card < m := lt_of_le_of_lt Finset.card_image_le hET_lt
        rw [Finset.card_univ, Fintype.card_fin] at hle; omega
      rcases hfresh_ne with ⟨col, hcol_m⟩
      have hcol_fresh : col ∉ usedCols := (mem_sdiff.mp hcol_m).2
      let fu := f ⟨u, hu_mem.1⟩
      let E := c.colorNeighbors fu col \ (Finset.univ.image f)
      refine ⟨E, ?_, fun x hx => ?_⟩
      · have hsub_f : c.colorNeighbors fu col ∩ Finset.univ.image f ⊆
            (Finset.univ.erase ⟨u, hu_mem.1⟩).image f := by
          intro y hy
          rcases mem_image.mp (mem_inter.mp hy).2 with ⟨w, _, rfl⟩
          refine mem_image.mpr ⟨w, mem_erase.mpr ⟨?_, mem_univ w⟩, rfl⟩
          intro hwu; subst hwu
          exact c.not_mem_colorNeighbors_self fu col (mem_inter.mp hy).1
        have hsd := Finset.card_sdiff_add_card_inter (c.colorNeighbors fu col) (Finset.univ.image f)
        have hi : (c.colorNeighbors fu col ∩ Finset.univ.image f).card ≤ T.card - 1 := by
          calc _ ≤ ((Finset.univ.erase ⟨u, hu_mem.1⟩).image f).card := Finset.card_le_card hsub_f
            _ ≤ (Finset.univ.erase (⟨u, hu_mem.1⟩ : T)).card := Finset.card_image_le
            _ = T.card - 1 := by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_coe]
        rw [c.card_colorNeighbors] at hsd
        have hE_eq : E.card = (c.colorNeighbors fu col \ Finset.univ.image f).card := rfl
        have hnat : t ≤ 2 * E.card := by omega
        have hr : (t : ℝ) / 2 ≤ (E.card : ℝ) := by
          have : (t : ℝ) ≤ 2 * (E.card : ℝ) := by exact_mod_cast hnat
          linarith
        exact ht2_ge.trans hr
      · rcases mem_sdiff.mp hx with ⟨hx_nbr, hx_not⟩
        have hx_col := (c.mem_colorNeighbors.mp hx_nbr).2
        have hne_col : ∀ (a b : T), H.Adj a.1 b.1 → c.color (f a) (f b) ≠ col := fun a b hab hEq => by
          apply hcol_fresh
          refine mem_image.mpr ⟨s(a.1, b.1), mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hab,
            fun w hw => by rcases Sym2.mem_iff.mp hw with rfl | rfl <;> exact Subtype.property _⟩, ?_⟩
          change c.color (fTot a.1) (fTot b.1) = col
          simpa [fTot, a.2, b.2] using hEq
        refine (mem_rainbowOnEmbeddings_iff c H (insert v T) (extFn f x)).mpr ⟨?_, ?_⟩
        · intro a b hab
          by_cases ha : a.1 = v <;> by_cases hb : b.1 = v
          · exact Subtype.ext (ha.trans hb.symm)
          · simp only [extFn, dif_pos ha, dif_neg hb] at hab
            exact (hx_not (mem_image.mpr ⟨⟨b.1, (mem_insert.mp b.2).resolve_left hb⟩, mem_univ _, hab.symm⟩)).elim
          · simp only [extFn, dif_neg ha, dif_pos hb] at hab
            exact (hx_not (mem_image.mpr ⟨⟨a.1, (mem_insert.mp a.2).resolve_left ha⟩, mem_univ _, hab⟩)).elim
          · simp only [extFn, dif_neg ha, dif_neg hb] at hab
            exact Subtype.ext (congrArg (Subtype.val : T → Fin k) (hinj hab))
        · intro u₁ v₁ u₂ v₂ ha1 ha2 hce
          have hcls : ∀ (a b : ↥(insert v T : Finset (Fin k))), H.Adj a.1 b.1 →
              (∃ (ha : a.1 ∈ T) (hb : b.1 ∈ T), c.color (extFn f x a) (extFn f x b) = c.color (f ⟨a.1, ha⟩) (f ⟨b.1, hb⟩)) ∨
              (s(a.1, b.1) = s(v, u) ∧ c.color (extFn f x a) (extFn f x b) = col) := fun a b hab => by
            by_cases ha : a.1 = v
            · have hb : b.1 ≠ v := fun h => H.ne_of_adj hab (ha.trans h.symm)
              have hbT : b.1 ∈ T := (mem_insert.mp b.2).resolve_left hb
              have hbu : b.1 = u := huniq b.1 hbT (by
                have h' : H.Adj a.1 b.1 := hab; rw [ha] at h'; exact h')
              right; refine ⟨by rw [ha, hbu], ?_⟩
              simp only [extFn, dif_pos ha, dif_neg hb]
              have : (⟨b.1, hbT⟩ : T) = ⟨u, hu_mem.1⟩ := Subtype.ext hbu
              rw [this, c.symm]; exact hx_col
            · have haT : a.1 ∈ T := (mem_insert.mp a.2).resolve_left ha
              by_cases hb : b.1 = v
              · have hau : a.1 = u := huniq a.1 haT (by
                  have h' : H.Adj a.1 b.1 := hab; rw [hb] at h'; exact h'.symm)
                right; refine ⟨by rw [hau, hb, Sym2.eq_swap], ?_⟩
                simp only [extFn, dif_neg ha, dif_pos hb]
                have : (⟨a.1, haT⟩ : T) = ⟨u, hu_mem.1⟩ := Subtype.ext hau
                rw [this]; exact hx_col
              · have hbT : b.1 ∈ T := (mem_insert.mp b.2).resolve_left hb
                left; exact ⟨haT, hbT, by simp only [extFn, dif_neg ha, dif_neg hb]⟩
          rcases hcls u₁ v₁ ha1 with ⟨ha₁, hb₁, he1⟩ | ⟨hs1, hc1⟩ <;>
          rcases hcls u₂ v₂ ha2 with ⟨ha₂, hb₂, he2⟩ | ⟨hs2, hc2⟩
          · rw [he1, he2] at hce; exact hrain ⟨u₁.1, ha₁⟩ ⟨v₁.1, hb₁⟩ ⟨u₂.1, ha₂⟩ ⟨v₂.1, hb₂⟩ ha1 ha2 hce
          · exfalso; rw [he1, hc2] at hce; exact hne_col ⟨u₁.1, ha₁⟩ ⟨v₁.1, hb₁⟩ ha1 hce
          · exfalso; rw [hc1, he2] at hce; exact hne_col ⟨u₂.1, ha₂⟩ ⟨v₂.1, hb₂⟩ ha2 hce.symm
          · exact hs1.trans hs2.symm
  choose extOf hExt_lb hExt_mem using hbase_ext
  let Sig := (rainbowOnEmbeddings c H T).sigma fun f =>
    if hf : f ∈ rainbowOnEmbeddings c H T then extOf f hf else ∅
  have hSig_le : Sig.card ≤ (rainbowOnEmbeddings c H (insert v T)).card :=
    Finset.card_le_card_of_injOn (fun p => extFn p.1 p.2)
      (fun p hp => by
        rcases mem_sigma.mp hp with ⟨hf, hx⟩
        rw [dif_pos hf] at hx; exact hExt_mem p.1 hf p.2 hx)
      (fun p₁ _ p₂ _ heq => by
        have h1 : p₁.1 = p₂.1 := funext fun y => by
          have := congrFun heq ⟨y.1, mem_insert_of_mem y.2⟩
          have hne : y.1 ≠ v := fun h => hv (h ▸ y.2)
          simpa [extFn, dif_neg hne] using this
        have h2 : p₁.2 = p₂.2 := by
          have := congrFun heq ⟨v, mem_insert_self v T⟩
          simpa [extFn] using this
        exact Sigma.ext h1 (by simpa [h1] using h2))
  calc ((n : ℝ) / (4 * (m : ℝ))) * ((rainbowOnEmbeddings c H T).card : ℝ)
      = ∑ _f ∈ rainbowOnEmbeddings c H T, ((n : ℝ) / (4 * (m : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ f ∈ rainbowOnEmbeddings c H T, ((if hf : f ∈ rainbowOnEmbeddings c H T then extOf f hf else ∅).card : ℝ) :=
          Finset.sum_le_sum fun f hf => by rw [dif_pos hf]; exact hExt_lb f hf
    _ = (Sig.card : ℝ) := by rw [Finset.card_sigma, Nat.cast_sum]
    _ ≤ ((rainbowOnEmbeddings c H (insert v T)).card : ℝ) := by exact_mod_cast hSig_le

/-- **Universal Positive-Density 2-Core Peeling Theorem:**
If `H` peels down to an induced 2-core `C`, `m ≥ e(H)`, and `C` has positive rainbow density
at palette size `m`, then `H` ALSO has positive rainbow density at palette size `m`! -/
theorem hasPositiveRainbowDensityAt_of_peelsFrom {k k₀ m : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (C : SimpleGraph (Fin k₀)) [DecidableRel C.Adj]
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin k₀ ≃ S) (hadj : ∀ a b : Fin k₀, C.Adj a b ↔ H.Adj (e a).1 (e b).1)
    (hm_ge : H.edgeFinset.card ≤ m) (hm_pos : 0 < m)
    (hC : HasPositiveRainbowDensityAt C m) :
    HasPositiveRainbowDensityAt H m := by
  have hS_card : S.card = k₀ := by
    have := Fintype.card_congr e; simpa [Fintype.card_coe, Fintype.card_fin] using this.symm
  have hS_le : k₀ ≤ k := by
    rw [← hS_card]; exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin k)
  rcases hC with ⟨ε, hε, t₀, ht₀⟩
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hpeel_lb : ∀ {T : Finset (Fin k)} (hp : PeelsFrom H S T) {t : ℕ}
      (ht : 2 * k ≤ t) (c : BalancedColoring (m * t + 1) m t),
      (((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) ^ (T.card - S.card) *
        ((rainbowOnEmbeddings c H S).card : ℝ) ≤
      ((rainbowOnEmbeddings c H T).card : ℝ) := by
    intro T hp t ht c
    induction hp with
    | refl => simp
    | @add_deg_le_one T v hv hdeg hp' ih =>
      have hsub : S ⊆ T := by
        clear ih hdeg hv
        induction hp' with
        | refl => exact Subset.rfl
        | add_deg_le_one v' _ _ _ ih' => exact ih'.trans (Finset.subset_insert v' _)
      have hST : S.card ≤ T.card := Finset.card_le_card hsub
      have hstep := card_rainbowOnEmbeddings_step c H rfl hm_ge hm_pos ht hv hdeg
      have hexp : (insert v T).card - S.card = (T.card - S.card) + 1 := by
        rw [Finset.card_insert_of_notMem hv]; omega
      rw [hexp, pow_succ']
      calc _ = (((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) *
                ((((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) ^ (T.card - S.card) *
                 ((rainbowOnEmbeddings c H S).card : ℝ)) := by ring
        _ ≤ (((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * ((rainbowOnEmbeddings c H T).card : ℝ) :=
              mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ ((rainbowOnEmbeddings c H (insert v T)).card : ℝ) := hstep
  refine ⟨ε / (4 * (m : ℝ)) ^ (k - k₀), by positivity, max t₀ (2 * k), fun t ht c => ?_⟩
  have hS_eq : (rainbowOnEmbeddings c H S).card = (rainbowEmbeddings c C).card :=
    Finset.card_bij (fun f _ a => f (e a))
      (fun f hf => by
        rcases (mem_rainbowOnEmbeddings_iff c H S f).mp hf with ⟨hinj, hrain⟩
        exact mem_filter.mpr ⟨mem_univ _,
          fun a b hab => e.injective (hinj hab),
          fun u1 v1 u2 v2 h1 h2 hc => by
            have hs := hrain (e u1) (e v1) (e u2) (e v2)
              ((hadj u1 v1).mp h1) ((hadj u2 v2).mp h2) hc
            rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective (Subtype.ext e1), e.injective (Subtype.ext e2)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective (Subtype.ext e1), e.injective (Subtype.ext e2)⟩)⟩)
      (fun _ _ _ _ h => funext fun y => by simpa using congrFun h (e.symm y))
      (fun g hg => ⟨fun y => g (e.symm y), (mem_rainbowOnEmbeddings_iff c H S _).mpr ⟨
        fun a b hab => e.symm.injective ((mem_filter.mp hg).2.1 hab),
        fun u1 v1 u2 v2 h1 h2 hc => by
          have hs := (mem_filter.mp hg).2.2 (e.symm u1) (e.symm v1) (e.symm u2) (e.symm v2)
            ((hadj _ _).mpr (by simpa using h1)) ((hadj _ _).mpr (by simpa using h2)) hc
          rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨congrArg Subtype.val (e.symm.injective (e1 ▸ rfl)),
              congrArg Subtype.val (e.symm.injective (e2 ▸ rfl))⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨congrArg Subtype.val (e.symm.injective (e1 ▸ rfl)),
              congrArg Subtype.val (e.symm.injective (e2 ▸ rfl))⟩)⟩,
        funext fun a => by simp⟩)
  have hU_eq : (rainbowOnEmbeddings c H Finset.univ).card = (rainbowEmbeddings c H).card :=
    Finset.card_bij (fun f _ x => f ⟨x, mem_univ x⟩)
      (fun f hf => by
        rcases (mem_rainbowOnEmbeddings_iff c H Finset.univ f).mp hf with ⟨hinj, hrain⟩
        exact mem_filter.mpr ⟨mem_univ _,
          fun a b hab => congrArg Subtype.val (hinj hab),
          fun u1 v1 u2 v2 h1 h2 hc =>
            hrain ⟨u1, mem_univ _⟩ ⟨v1, mem_univ _⟩ ⟨u2, mem_univ _⟩ ⟨v2, mem_univ _⟩
              h1 h2 hc⟩)
      (fun _ _ _ _ h => funext fun x => congrFun h x.1)
      (fun g hg => ⟨fun x => g x.1, (mem_rainbowOnEmbeddings_iff c H Finset.univ _).mpr ⟨
        fun a b hab => Subtype.ext ((mem_filter.mp hg).2.1 hab),
        fun u1 v1 u2 v2 h1 h2 hc => (mem_filter.mp hg).2.2 u1.1 v1.1 u2.1 v2.1 h1 h2 hc⟩, rfl⟩)
  have hC_lb := ht₀ t (le_trans (le_max_left _ _) ht) c
  have hp := hpeel_lb hpeel (le_trans (le_max_right _ _) ht) c
  rw [Finset.card_univ, Fintype.card_fin, hS_card, hS_eq, hU_eq] at hp
  have hn_pow : ((m * t + 1 : ℕ) : ℝ) ^ (k - k₀) * ((m * t + 1 : ℕ) : ℝ) ^ k₀ =
      ((m * t + 1 : ℕ) : ℝ) ^ k := by rw [← pow_add]; congr 1; omega
  calc ε / (4 * (m : ℝ)) ^ (k - k₀) * ((m * t + 1 : ℕ) : ℝ) ^ k
      = (((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) ^ (k - k₀) * (ε * ((m * t + 1 : ℕ) : ℝ) ^ k₀) := by
          rw [div_pow, ← hn_pow]; ring
    _ ≤ (((m * t + 1 : ℕ) : ℝ) / (4 * (m : ℝ))) ^ (k - k₀) * ((rainbowEmbeddings c C).card : ℝ) :=
          mul_le_mul_of_nonneg_left hC_lb (by positivity)
    _ ≤ ((rainbowEmbeddings c H).card : ℝ) := hp

/-! #### Zero-Slack 2-Core Corollaries -/

/-- **Zero-Slack Property for Any Graph Peeling to a Non-Uniform Subdivision** (`e(H) ≥ E_core + 2q`). -/
theorem hasBalancedRainbowProperty_of_core_subdivNonUnif {k v₀ q : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin (v₀ + intTot L) ≃ S)
    (hadj : ∀ a b, (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)).Adj a b ↔
      H.Adj (e a).1 (e b).1)
    (he_ge : (∑ j : Fin q, L j) + 2 * q ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H := by
  have hm_pos : 0 < H.edgeFinset.card := by omega
  exact hasBalancedRainbowPropertyAt_of_peelsFrom H _ S hpeel e hadj le_rfl hm_pos
    (hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L ep hv0 hvq hloopless
      hL_min hL_quad hconn he_ge)

theorem fc_hasRainbow_of_core_subdivNonUnif {k v₀ q : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (L : Fin q → ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL_min : ∀ i : Fin q, 12480 ≤ L i)
    (hL_quad : ∀ i : Fin q, 120 * q * (∑ j : Fin q, L j) ≤ (L i) ^ 2)
    (hconn : BaseConnected v₀ q ep)
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin (v₀ + intTot L) ≃ S)
    (hadj : ∀ a b, (graphSubdivNonUnif v₀ q L ep (fun i => by have := hL_min i; omega)).Adj a b ↔
      H.Adj (e a).1 (e b).1)
    (he_ge : (∑ j : Fin q, L j) + 2 * q ≤ H.edgeFinset.card) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ col : TopEdgeLabeling (Fin (H.edgeFinset.card * t + 1)) (Fin H.edgeFinset.card),
        FCIsBalanced col → ∃ f : H.Copy ⊤, FCIsRainbow f.toHom col := by
  have hm_pos : 0 < H.edgeFinset.card := by omega
  exact fc_hasRainbow_of_peelsFrom H _ S hpeel e hadj le_rfl hm_pos
    (hasBalancedRainbowPropertyAt_subdivNonUnif_constant_slack L ep hv0 hvq hloopless
      hL_min hL_quad hconn he_ge)

/-- **Zero-Slack Property for Any Graph Peeling to a 2-Regular Core** (`e(H) ≥ E_core + 3s`). -/
theorem hasBalancedRainbowProperty_of_core_disjointCycles {k s : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin (∑ j : Fin s, ks j) ≃ S)
    (hadj : ∀ a b, (graphDisjointCycles ks).Adj a b ↔ H.Adj (e a).1 (e b).1)
    (he_ge : (∑ j : Fin s, ks j) + 3 * s ≤ H.edgeFinset.card) :
    HasBalancedRainbowProperty H := by
  have hm_pos : 0 < H.edgeFinset.card := by omega
  exact hasBalancedRainbowPropertyAt_of_peelsFrom H _ S hpeel e hadj le_rfl hm_pos
    (hasBalancedRainbowPropertyAt_disjointCycles_add_3s ks hs hk_pos hk_cub he_ge)

theorem fc_hasRainbow_of_core_disjointCycles {k s : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (ks : Fin s → ℕ) (hs : 2 ≤ s) (hk_pos : ∀ i : Fin s, 3 ≤ ks i)
    (hk_cub : ∀ i : Fin s, 2000 * s ^ 2 * (∑ j : Fin s, ks j) ^ 2 ≤ (ks i) ^ 3)
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin (∑ j : Fin s, ks j) ≃ S)
    (hadj : ∀ a b, (graphDisjointCycles ks).Adj a b ↔ H.Adj (e a).1 (e b).1)
    (he_ge : (∑ j : Fin s, ks j) + 3 * s ≤ H.edgeFinset.card) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ col : TopEdgeLabeling (Fin (H.edgeFinset.card * t + 1)) (Fin H.edgeFinset.card),
        FCIsBalanced col → ∃ f : H.Copy ⊤, FCIsRainbow f.toHom col := by
  have hm_pos : 0 < H.edgeFinset.card := by omega
  exact fc_hasRainbow_of_peelsFrom H _ S hpeel e hadj le_rfl hm_pos
    (hasBalancedRainbowPropertyAt_disjointCycles_add_3s ks hs hk_pos hk_cub he_ge)

/-- **Exact Sharpness Counterpart to `SlackTwoZeroDensityBarriers.not_hasPositiveRainbowDensity_cycle_plus_two_pendants`:**
Every graph peeling to `C_k` (`k ≥ 4094`) with `≥ 3` spare edges has **zero-slack positive rainbow density**
at `m = e(H)`. -/
theorem hasPositiveRainbowDensity_of_core_cycle_ge_3_spare {k k₀ : ℕ}
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hk₀ : 4094 ≤ k₀)
    (S : Finset (Fin k)) (hpeel : PeelsFrom H S Finset.univ)
    (e : Fin k₀ ≃ S)
    (hadj : ∀ a b : Fin k₀, (graphCycle k₀).Adj a b ↔ H.Adj (e a).1 (e b).1)
    (he_ge : k₀ + 3 ≤ H.edgeFinset.card) :
    HasPositiveRainbowDensityAt H H.edgeFinset.card :=
  hasPositiveRainbowDensityAt_of_peelsFrom H (graphCycle k₀) S hpeel e hadj le_rfl (by omega)
    (hasPositiveRainbowDensityAt_Ck_ge_add_3 hk₀ he_ge)

end Erdos811.NonUniformSubdivisionsAnd2Regular
