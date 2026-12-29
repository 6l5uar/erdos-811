import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-!
# Complete Classification of the Commuting-Diagonal Spectral Barrier for Cycles `C_k`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

For any balanced spectrum witness `x : Fin m → ℝ` with `∑ i, x i = 0`, `∀ i, |x i| ≤ 1`,
and `∑ i, (x i)^2 > 0`, the commuting-diagonal spectral lower bound on the cycle `C_k`
trace ratio is
  `diagSpectralRatio k m x = -m*(m-1) * e_k(x) / (‖x‖₂² * C(m, k))`.

We establish:
1. `diagSpectralRatio_m_eq_k_le_twoVal`: At zero slack `m = k ≥ 3`, AM–GM + Cauchy–Schwarz
   collapse the global supremum over all `x ∈ [-1,1]^k` (`∑ x = 0`) to two-value profiles.
2. `diagSpectralRatio_C8_m8_le` & `diagSpectralRatio_C8_m8_attained`: For ALL admissible
   `x : Fin 8 → ℝ`, `diagSpectralRatio 8 8 x ≤ 567 / 625 < 1`, attained at `(1³, (-3/5)⁵)`.
3. `exists_diagSpectralRatio_ge_one_m_eq_k`: For ALL `k ≥ 3` with `k ≠ 4, k ≠ 8`, there
   exists an admissible `x` with `diagSpectralRatio k k x ≥ 1`. Hence **`C₈(8)` is the UNIQUE
   zero-slack cycle `k ≥ 5` escaping the commuting-diagonal spectral barrier!**
4. `exists_diagSpectralRatio_eq_one_m_eq_k_add_1`: **NEW stronger barrier** — for ALL
   `k = 4r + 2` (`r ≥ 1`), at `m = k + 1` the witness `(1^{2r+1}, (-1)^{2r+1}, 0)` yields
   exact `diagSpectralRatio k (k + 1) x = 1` (strictly stronger than `m = k + 2`).
5. `exists_diagSpectralRatio_eq_one_m_eq_k_add_2`: For ALL `k = 4r + 2` (`r ≥ 1`), at
   `m = k + 2` the witness `(1^{2r+2}, (-1)^{2r+2})` yields exact `diagSpectralRatio k (k + 2) x = 1`.
-/

namespace Erdos811.CycleSpectralBarriers

open Finset
open scoped BigOperators

/-- Elementary symmetric polynomial `e_k(x)` on `Fin m → ℝ`. -/
noncomputable def elemSym {m : ℕ} (k : ℕ) (x : Fin m → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, ∏ i ∈ S, x i

/-- Squared Euclidean norm `∑ i, (x i)^2`. -/
def sumSq {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, (x i) ^ 2

/-- Commuting-diagonal spectral barrier ratio `-m*(m-1) * e_k(x) / (‖x‖₂² * C(m, k))`. -/
noncomputable def diagSpectralRatio (k m : ℕ) (x : Fin m → ℝ) : ℝ :=
  -((m * (m - 1) : ℕ) : ℝ) * elemSym k x / (sumSq x * (Nat.choose m k : ℝ))

private lemma elemSym_self {m : ℕ} (x : Fin m → ℝ) :
    elemSym m x = ∏ i : Fin m, x i := by
  unfold elemSym
  have hpc : (Finset.univ : Finset (Fin m)).powersetCard m = {Finset.univ} := by
    ext S
    simp only [mem_powersetCard, subset_univ, true_and, mem_singleton]
    constructor
    · intro hcard
      exact eq_univ_of_card S (by simpa using hcard)
    · rintro rfl
      simp
  rw [hpc, sum_singleton]

private lemma card_fin_lt {m p : ℕ} (hpm : p ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p)).card = p := by
  have heq : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p)).card =
      (Finset.range p).card :=
    Finset.card_bij (fun (i : Fin m) _ => i.val)
      (fun i hi => mem_range.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun a ha => by
        have hlt : a < p := mem_range.mp ha
        exact ⟨⟨a, lt_of_lt_of_le hlt hpm⟩, mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩)
  simpa using heq

private lemma card_fin_Ico {m a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
    ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)).card = b - a := by
  have heq : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => a ≤ i.val ∧ i.val < b)).card =
      (Finset.range (b - a)).card :=
    Finset.card_bij (fun (i : Fin m) _ => i.val - a)
      (fun i hi => by
        have ⟨h1, h2⟩ := (mem_filter.mp hi).2
        exact mem_range.mpr (by omega))
      (fun i hi j hj h => by
        have ⟨h1, _⟩ := (mem_filter.mp hi).2
        have ⟨h2, _⟩ := (mem_filter.mp hj).2
        exact Fin.ext (by omega))
      (fun t ht => by
        have hlt : t < b - a := mem_range.mp ht
        refine ⟨⟨t + a, by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
        · dsimp; omega
        · dsimp; omega)
  simpa using heq

private lemma diagSpectralRatio_congr_eq {k₁ k₂ : ℕ} (h : k₁ = k₂)
    (x : Fin k₁ → ℝ) (y : Fin k₂ → ℝ)
    (hxy : ∀ i : Fin k₁, x i = y (finCongr h i)) :
    diagSpectralRatio k₁ k₁ x = diagSpectralRatio k₂ k₂ y := by
  subst h
  have : x = y := funext fun i => by simpa using hxy i
  rw [this]

private lemma pow_eq_mul_pred {x : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    x ^ n = x * x ^ (n - 1) := by
  have := pow_succ' x (n - 1)
  rwa [show n - 1 + 1 = n by omega] at this

/-- Product of nonneg reals bounded by `(sum / card)^card` (AM–GM). -/
lemma prod_le_div_card_pow {α : Type*} (s : Finset α) (f : α → ℝ)
    (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∏ i ∈ s, f i ≤ ((∑ i ∈ s, f i) / s.card) ^ s.card := by
  have hc_pos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (1 : ℝ) / s.card := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ s, (1 : ℝ) / s.card = 1 := by
    simp [Finset.sum_const, nsmul_eq_mul, ne_of_gt hc_pos]
  have ham := Real.geom_mean_le_arith_mean_weighted s (fun _ => (1 : ℝ) / s.card) f hw_nn hw_sum hf
  have hprod_nn : 0 ≤ ∏ i ∈ s, f i ^ ((1 : ℝ) / s.card) :=
    Finset.prod_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hpow := pow_le_pow_left₀ hprod_nn ham s.card
  have hL : (∏ i ∈ s, f i ^ ((1 : ℝ) / s.card)) ^ s.card = ∏ i ∈ s, f i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf i hi)]
    simp [ne_of_gt hc_pos]
  have hR : ∑ i ∈ s, ((1 : ℝ) / s.card) * f i = (∑ i ∈ s, f i) / s.card := by
    rw [← Finset.mul_sum]; ring
  rw [hL, hR] at hpow
  exact hpow

/-- **Theorem 1 (Global Two-Value Reduction at Zero Slack `m = k`):**
For every `k ≥ 3` and every admissible `x : Fin k → ℝ` with `elemSym k x < 0`,
splitting into positive/negative supports `P, Q` gives `p + q = k`, `Odd q`, `1 ≤ p, q`,
and `diagSpectralRatio k k x ≤ (k - 1) * (min (p/q) (q/p))^(max p q - 1)`. -/
theorem diagSpectralRatio_m_eq_k_le_twoVal {k : ℕ} (hk : 3 ≤ k) (x : Fin k → ℝ)
    (hsum : ∑ i : Fin k, x i = 0)
    (hbd : ∀ i : Fin k, |x i| ≤ 1)
    (_hsq : 0 < sumSq x)
    (hneg : elemSym k x < 0) :
    let P := (Finset.univ : Finset (Fin k)).filter (fun i => 0 < x i)
    let Q := (Finset.univ : Finset (Fin k)).filter (fun i => x i < 0)
    P.card + Q.card = k ∧ Odd Q.card ∧ 1 ≤ P.card ∧ 1 ≤ Q.card ∧
      diagSpectralRatio k k x ≤
        ((k - 1 : ℕ) : ℝ) *
          (min ((P.card : ℝ) / Q.card) ((Q.card : ℝ) / P.card)) ^ (max P.card Q.card - 1) := by
  intro P Q
  have hne : ∀ i : Fin k, x i ≠ 0 := by
    intro i hi
    rw [elemSym_self] at hneg
    have h0 : ∏ j : Fin k, x j = 0 := Finset.prod_eq_zero (mem_univ i) hi
    linarith
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro i hP hQ
    have h1 := (mem_filter.mp hP).2
    have h2 := (mem_filter.mp hQ).2
    linarith
  have hunion : P ∪ Q = Finset.univ := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and, iff_true, P, Q]
    rcases lt_or_gt_of_ne (hne i) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hpq : P.card + Q.card = k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hprod_split : elemSym k x = (-1 : ℝ) ^ Q.card * (∏ i ∈ P, x i) * (∏ i ∈ Q, (-x i)) := by
    rw [elemSym_self, ← hunion, Finset.prod_union hdisj]
    have hQeq : ∏ i ∈ Q, x i = (-1 : ℝ) ^ Q.card * ∏ i ∈ Q, (-x i) := by
      have : ∀ i ∈ Q, x i = (-1 : ℝ) * (-x i) := fun i _ => by ring
      rw [Finset.prod_congr rfl this, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hQeq]; ring
  have hPP_pos : 0 < ∏ i ∈ P, x i := Finset.prod_pos fun i hi => (mem_filter.mp hi).2
  have hQQ_pos : 0 < ∏ i ∈ Q, (-x i) := Finset.prod_pos fun i hi => neg_pos.mpr (mem_filter.mp hi).2
  have hodd : Odd Q.card := by
    by_contra heven
    rw [Nat.not_odd_iff_even] at heven
    have h1 : (-1 : ℝ) ^ Q.card = 1 := Even.neg_one_pow heven
    rw [hprod_split, h1, one_mul] at hneg
    linarith [mul_pos hPP_pos hQQ_pos]
  have hq_ge1 : 1 ≤ Q.card := by
    rcases hodd with ⟨r, hr⟩; omega
  have hS_eq : ∑ i ∈ P, x i = ∑ i ∈ Q, (-x i) := by
    have hs : ∑ i ∈ P, x i + ∑ i ∈ Q, x i = 0 := by
      rw [← Finset.sum_union hdisj, hunion, hsum]
    have hn : ∑ i ∈ Q, (-x i) = -∑ i ∈ Q, x i := Finset.sum_neg_distrib (s := Q) (f := x)
    linarith
  have hQ_ne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hS_pos : 0 < ∑ i ∈ P, x i := by
    rw [hS_eq]
    exact Finset.sum_pos (fun i hi => neg_pos.mpr (mem_filter.mp hi).2) hQ_ne
  have hP_ne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hS_pos
    linarith
  have hp_ge1 : 1 ≤ P.card := hP_ne.card_pos
  refine ⟨hpq, hodd, hp_ge1, hq_ge1, ?_⟩
  set p := P.card
  set q := Q.card
  set S := ∑ i ∈ P, x i
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp_ge1
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq_ge1
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  -- AM–GM bounds on P and Q
  have hP_am : ∏ i ∈ P, x i ≤ (S / p) ^ p :=
    prod_le_div_card_pow P x hP_ne (fun i hi => le_of_lt (mem_filter.mp hi).2)
  have hQ_am : ∏ i ∈ Q, (-x i) ≤ (S / q) ^ q := by
    have := prod_le_div_card_pow Q (fun i => -x i) hQ_ne
      (fun i hi => le_of_lt (neg_pos.mpr (mem_filter.mp hi).2))
    rwa [← hS_eq] at this
  have hneg_elem : -elemSym k x ≤ (S / p) ^ p * (S / q) ^ q := by
    rw [hprod_split, Odd.neg_one_pow hodd]
    have hmul : (∏ i ∈ P, x i) * (∏ i ∈ Q, (-x i)) ≤ (S / p) ^ p * (S / q) ^ q :=
      mul_le_mul hP_am hQ_am (le_of_lt hQQ_pos) (by positivity)
    linarith
  -- Upper bounds on S
  have hS_le_p : S ≤ p := by
    calc S = ∑ i ∈ P, x i := rfl
      _ ≤ ∑ _i ∈ P, (1 : ℝ) := Finset.sum_le_sum fun i _ => le_trans (le_abs_self _) (hbd i)
      _ = p := by simp [p]
  have hS_le_q : S ≤ q := by
    calc S = ∑ i ∈ Q, (-x i) := hS_eq
      _ ≤ ∑ _i ∈ Q, (1 : ℝ) := Finset.sum_le_sum fun i _ => le_trans (neg_le_abs _) (hbd i)
      _ = q := by simp [q]
  -- Cauchy–Schwarz lower bound on sumSq x
  have hcsP : S ^ 2 ≤ (p : ℝ) * ∑ i ∈ P, (x i) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ P, ∑ j ∈ P, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i ∈ P, ∑ j ∈ P, (x i - x j) ^ 2 =
        2 * (p : ℝ) * ∑ i ∈ P, (x i) ^ 2 - 2 * S ^ 2 := by
      have h1 : ∀ i j, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * (x i * x j) + (x j) ^ 2 := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      change (p : ℝ) * ∑ i ∈ P, (x i) ^ 2 - 2 * (S * S) + (p : ℝ) * ∑ i ∈ P, (x i) ^ 2 =
        2 * (p : ℝ) * ∑ i ∈ P, (x i) ^ 2 - 2 * S ^ 2
      ring
    linarith
  have hcsQ : S ^ 2 ≤ (q : ℝ) * ∑ i ∈ Q, (x i) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ Q, ∑ j ∈ Q, (x i - x j) ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hexp : ∑ i ∈ Q, ∑ j ∈ Q, (x i - x j) ^ 2 =
        2 * (q : ℝ) * ∑ i ∈ Q, (x i) ^ 2 - 2 * (∑ i ∈ Q, x i) ^ 2 := by
      have h1 : ∀ i j, (x i - x j) ^ 2 = (x i) ^ 2 - 2 * (x i * x j) + (x j) ^ 2 := fun _ _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul]
      change (q : ℝ) * ∑ i ∈ Q, (x i) ^ 2 - 2 * ((∑ i ∈ Q, x i) * (∑ i ∈ Q, x i)) +
          (q : ℝ) * ∑ i ∈ Q, (x i) ^ 2 =
        2 * (q : ℝ) * ∑ i ∈ Q, (x i) ^ 2 - 2 * (∑ i ∈ Q, x i) ^ 2
      ring
    have hsq_eq : (∑ i ∈ Q, x i) ^ 2 = S ^ 2 := by
      have : ∑ i ∈ Q, x i = -S := by rw [hS_eq, Finset.sum_neg_distrib]; ring
      rw [this, neg_sq]
    linarith
  have hsumSq_split : sumSq x = ∑ i ∈ P, (x i) ^ 2 + ∑ i ∈ Q, (x i) ^ 2 := by
    unfold sumSq
    rw [← hunion, Finset.sum_union hdisj]
  have hsumSq_lb : (k : ℝ) * S ^ 2 / ((p : ℝ) * q) ≤ sumSq x := by
    have h1 : S ^ 2 / p ≤ ∑ i ∈ P, (x i) ^ 2 := (div_le_iff₀ hp_pos).mpr (by linarith)
    have h2 : S ^ 2 / q ≤ ∑ i ∈ Q, (x i) ^ 2 := (div_le_iff₀ hq_pos).mpr (by linarith)
    have hsum_eq : (p : ℝ) + q = k := by exact_mod_cast hpq
    rw [hsumSq_split]
    have h3 : (k : ℝ) * S ^ 2 / ((p : ℝ) * q) = S ^ 2 / p + S ^ 2 / q := by
      field_simp; linarith
    linarith
  -- Combine into diagSpectralRatio bound
  have hratio_eq : diagSpectralRatio k k x =
      (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (-elemSym k x) / sumSq x := by
    unfold diagSpectralRatio
    simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_mul]
    ring
  rw [hratio_eq]
  have hbound1 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (-elemSym k x) / sumSq x ≤
      ((k - 1 : ℕ) : ℝ) * (S ^ (p - 1) * S ^ (q - 1)) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1)) := by
    have hdenom_pos : 0 < (k : ℝ) * S ^ 2 / ((p : ℝ) * q) := by positivity
    have hstep1 : (k : ℝ) * ((k - 1 : ℕ) : ℝ) * (-elemSym k x) / sumSq x ≤
        (k : ℝ) * ((k - 1 : ℕ) : ℝ) * ((S / p) ^ p * (S / q) ^ q) /
          ((k : ℝ) * S ^ 2 / ((p : ℝ) * q)) := by
      refine div_le_div₀ (by positivity) ?_ hdenom_pos hsumSq_lb
      exact mul_le_mul_of_nonneg_left hneg_elem (by positivity)
    refine le_trans hstep1 (le_of_eq ?_)
    rw [pow_eq_mul_pred hp_ge1, pow_eq_mul_pred hq_ge1, div_pow, div_pow]
    have hS_ne : S ≠ 0 := ne_of_gt hS_pos
    have hk_ne : (k : ℝ) ≠ 0 := ne_of_gt hk_pos
    have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp
  refine le_trans hbound1 ?_
  have hkm1_nn : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by positivity
  by_cases hple : p ≤ q
  · have hmin : min ((p : ℝ) / q) ((q : ℝ) / p) = (p : ℝ) / q := by
      apply min_eq_left
      rw [div_le_div_iff₀ hq_pos hp_pos]
      have : (p : ℝ) ≤ q := by exact_mod_cast hple
      nlinarith
    have hmax : max p q = q := max_eq_right hple
    rw [hmin, hmax, div_pow]
    have h1 : S ^ (p - 1) ≤ (p : ℝ) ^ (p - 1) := pow_le_pow_left₀ (le_of_lt hS_pos) hS_le_p _
    have h2 : S ^ (q - 1) ≤ (p : ℝ) ^ (q - 1) := pow_le_pow_left₀ (le_of_lt hS_pos) hS_le_p _
    have hmul : S ^ (p - 1) * S ^ (q - 1) ≤ (p : ℝ) ^ (p - 1) * (p : ℝ) ^ (q - 1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hdiv : S ^ (p - 1) * S ^ (q - 1) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1)) ≤
        (p : ℝ) ^ (q - 1) / (q : ℝ) ^ (q - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hq_pos (q - 1)]
    calc ((k - 1 : ℕ) : ℝ) * (S ^ (p - 1) * S ^ (q - 1)) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1))
        = ((k - 1 : ℕ) : ℝ) * (S ^ (p - 1) * S ^ (q - 1) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1))) := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) * ((p : ℝ) ^ (q - 1) / (q : ℝ) ^ (q - 1)) := mul_le_mul_of_nonneg_left hdiv hkm1_nn
  · have hqle : q ≤ p := by omega
    have hmin : min ((p : ℝ) / q) ((q : ℝ) / p) = (q : ℝ) / p := by
      apply min_eq_right
      rw [div_le_div_iff₀ hp_pos hq_pos]
      have : (q : ℝ) ≤ p := by exact_mod_cast hqle
      nlinarith
    have hmax : max p q = p := max_eq_left hqle
    rw [hmin, hmax, div_pow]
    have h1 : S ^ (p - 1) ≤ (q : ℝ) ^ (p - 1) := pow_le_pow_left₀ (le_of_lt hS_pos) hS_le_q _
    have h2 : S ^ (q - 1) ≤ (q : ℝ) ^ (q - 1) := pow_le_pow_left₀ (le_of_lt hS_pos) hS_le_q _
    have hmul : S ^ (p - 1) * S ^ (q - 1) ≤ (q : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1) :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have hdiv : S ^ (p - 1) * S ^ (q - 1) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1)) ≤
        (q : ℝ) ^ (p - 1) / (p : ℝ) ^ (p - 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hp_pos (p - 1)]
    calc ((k - 1 : ℕ) : ℝ) * (S ^ (p - 1) * S ^ (q - 1)) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1))
        = ((k - 1 : ℕ) : ℝ) * (S ^ (p - 1) * S ^ (q - 1) / ((p : ℝ) ^ (p - 1) * (q : ℝ) ^ (q - 1))) := by ring
      _ ≤ ((k - 1 : ℕ) : ℝ) * ((q : ℝ) ^ (p - 1) / (p : ℝ) ^ (p - 1)) := mul_le_mul_of_nonneg_left hdiv hkm1_nn

/-- Two-value balanced profile `(a^p, (-b)^q)` on `Fin (p + q)`. -/
noncomputable def twoValProfile (p q : ℕ) (i : Fin (p + q)) : ℝ :=
  if i.val < p then
    if p ≤ q then 1 else (q : ℝ) / p
  else
    if p ≤ q then -((p : ℝ) / q) else -1

lemma twoValProfile_sum_zero {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ∑ i : Fin (p + q), twoValProfile p q i = 0 := by
  have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hq_ne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hc1 : ((Finset.univ : Finset (Fin (p + q))).filter (fun i : Fin (p + q) => i.val < p)).card = p :=
    card_fin_lt (Nat.le_add_right p q)
  have hc2 : ((Finset.univ : Finset (Fin (p + q))).filter (fun i : Fin (p + q) => ¬ i.val < p)).card = q := by
    have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (p + q))))
      (p := fun i : Fin (p + q) => i.val < p)
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + q) => i.val < p)]
  have hP : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p), twoValProfile p q i =
      (p : ℝ) * (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) := by
    have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p),
        twoValProfile p q i = (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) := fun i hi => by
      simp [twoValProfile, (mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]
  have hQ : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p), twoValProfile p q i =
      (q : ℝ) * (if p ≤ q then -((p : ℝ) / q) else -1) := by
    have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p),
        twoValProfile p q i = (if p ≤ q then -((p : ℝ) / q) else -1) := fun i hi => by
      simp [twoValProfile, (mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]
  rw [hP, hQ]
  by_cases h : p ≤ q
  · simp only [h, ↓reduceIte]; field_simp; ring
  · simp only [h, ↓reduceIte]; field_simp; ring

lemma twoValProfile_abs_le_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (i : Fin (p + q)) :
    |twoValProfile p q i| ≤ 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold twoValProfile
  by_cases h1 : i.val < p <;> by_cases h2 : p ≤ q
  · simp [h1, h2]
  · simp only [h1, h2, ↓reduceIte]
    rw [abs_of_nonneg (by positivity), div_le_one hp_pos]
    exact_mod_cast (by omega : q ≤ p)
  · simp only [h1, h2, ↓reduceIte, abs_neg]
    rw [abs_of_nonneg (by positivity), div_le_one hq_pos]
    exact_mod_cast h2
  · simp [h1, h2]

lemma twoValProfile_ratio_eq {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hodd : Odd q) :
    diagSpectralRatio (p + q) (p + q) (twoValProfile p q) =
      ((p + q - 1 : ℕ) : ℝ) *
        (if p ≤ q then ((p : ℝ) / q) ^ (q - 1) else ((q : ℝ) / p) ^ (p - 1)) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hp_ne : (p : ℝ) ≠ 0 := ne_of_gt hp_pos
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hc1 : ((Finset.univ : Finset (Fin (p + q))).filter (fun i : Fin (p + q) => i.val < p)).card = p :=
    card_fin_lt (Nat.le_add_right p q)
  have hc2 : ((Finset.univ : Finset (Fin (p + q))).filter (fun i : Fin (p + q) => ¬ i.val < p)).card = q := by
    have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (p + q))))
      (p := fun i : Fin (p + q) => i.val < p)
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    omega
  have he : elemSym (p + q) (twoValProfile p q) =
      (if p ≤ q then -((p : ℝ) / q) ^ q else -((q : ℝ) / p) ^ p) := by
    rw [elemSym_self, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (p + q) => i.val < p)]
    have hP : ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p), twoValProfile p q i =
        (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) ^ p := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p),
          twoValProfile p q i = (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) := fun i hi => by
        simp [twoValProfile, (mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc1]
    have hQ : ∏ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p), twoValProfile p q i =
        (if p ≤ q then -((p : ℝ) / q) else -1) ^ q := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p),
          twoValProfile p q i = (if p ≤ q then -((p : ℝ) / q) else -1) := fun i hi => by
        simp [twoValProfile, (mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc2]
    rw [hP, hQ]
    by_cases h : p ≤ q
    · simp only [h, ↓reduceIte, one_pow, one_mul]
      rw [show -((p : ℝ) / q) = (-1) * ((p : ℝ) / q) by ring, mul_pow, Odd.neg_one_pow hodd]
      ring
    · simp only [h, ↓reduceIte]
      rw [Odd.neg_one_pow hodd]; ring
  have hsq : sumSq (twoValProfile p q) =
      (if p ≤ q then (p : ℝ) * (p + q) / q else (q : ℝ) * (p + q) / p) := by
    unfold sumSq
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin (p + q) => i.val < p)]
    have hP : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p), (twoValProfile p q i) ^ 2 =
        (p : ℝ) * (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) ^ 2 := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => i.val < p),
          (twoValProfile p q i) ^ 2 = (if p ≤ q then (1 : ℝ) else (q : ℝ) / p) ^ 2 := fun i hi => by
        simp [twoValProfile, (mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]
    have hQ : ∑ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p), (twoValProfile p q i) ^ 2 =
        (q : ℝ) * (if p ≤ q then -((p : ℝ) / q) else -1) ^ 2 := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin (p + q) => ¬ i.val < p),
          (twoValProfile p q i) ^ 2 = (if p ≤ q then -((p : ℝ) / q) else -1) ^ 2 := fun i hi => by
        simp [twoValProfile, (mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]
    rw [hP, hQ]
    by_cases h : p ≤ q
    · simp only [h, ↓reduceIte]; field_simp; ring
    · simp only [h, ↓reduceIte]; field_simp; ring
  unfold diagSpectralRatio
  rw [he, hsq]
  simp only [Nat.choose_self, Nat.cast_one, mul_one, Nat.cast_mul, Nat.cast_add]
  have hadd_ne : (p : ℝ) + q ≠ 0 := by positivity
  by_cases h : p ≤ q
  · simp only [h, ↓reduceIte]
    rw [pow_eq_mul_pred hq]
    field_simp
  · simp only [h, ↓reduceIte]
    rw [pow_eq_mul_pred hp]
    field_simp

lemma twoValProfile_sumSq_pos {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    0 < sumSq (twoValProfile p q) := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  unfold sumSq
  have hi : (⟨0, by omega⟩ : Fin (p + q)) ∈ Finset.univ := mem_univ _
  have hterm : 0 < (twoValProfile p q ⟨0, by omega⟩) ^ 2 := by
    unfold twoValProfile
    have h0lt : (0 : ℕ) < p := by omega
    simp only [h0lt, ↓reduceIte]
    by_cases h : p ≤ q
    · simp [h]
    · simp [h]; positivity
  exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => sq_nonneg _) hi)

/-- **Theorem 2a (`C₈(8)` Global Upper Bound):**
For ALL balanced `x : Fin 8 → ℝ` with `|x_i| ≤ 1` and `sumSq x > 0`,
`diagSpectralRatio 8 8 x ≤ 567 / 625 < 1`. -/
theorem diagSpectralRatio_C8_m8_le (x : Fin 8 → ℝ)
    (hsum : ∑ i : Fin 8, x i = 0)
    (hbd : ∀ i : Fin 8, |x i| ≤ 1)
    (hsq : 0 < sumSq x) :
    diagSpectralRatio 8 8 x ≤ 567 / 625 := by
  by_cases hneg : elemSym 8 x < 0
  · obtain ⟨hpq, hodd, hp1, hq1, hle⟩ :=
      diagSpectralRatio_m_eq_k_le_twoVal (k := 8) (by omega) x hsum hbd hsq hneg
    refine le_trans hle ?_
    set p := ((Finset.univ : Finset (Fin 8)).filter (fun i => 0 < x i)).card
    set q := ((Finset.univ : Finset (Fin 8)).filter (fun i => x i < 0)).card
    have hcases : (p = 7 ∧ q = 1) ∨ (p = 5 ∧ q = 3) ∨ (p = 3 ∧ q = 5) ∨ (p = 1 ∧ q = 7) := by
      rcases hodd with ⟨r, hr⟩
      have h1 : p + q = 8 := hpq
      have h2 : 1 ≤ p := hp1
      have h3 : 1 ≤ q := hq1
      have h4 : q = 2 * r + 1 := hr
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> omega
    rcases hcases with ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
    · rw [hp, hq]; norm_num
    · rw [hp, hq]; norm_num
    · rw [hp, hq]; norm_num
    · rw [hp, hq]; norm_num
  · have hnn : 0 ≤ elemSym 8 x := le_of_not_gt hneg
    unfold diagSpectralRatio
    have hden_pos : 0 < sumSq x * (Nat.choose 8 8 : ℝ) := by norm_num; exact hsq
    have hle0 : -((8 * (8 - 1) : ℕ) : ℝ) * elemSym 8 x / (sumSq x * (Nat.choose 8 8 : ℝ)) ≤ 0 := by
      rw [div_le_iff₀ hden_pos]; nlinarith
    linarith

/-- **Theorem 2b (`C₈(8)` Sharp Attainment):** `(1³, (-3/5)⁵)` achieves exactly `567 / 625`. -/
theorem diagSpectralRatio_C8_m8_attained :
    ∃ x : Fin 8 → ℝ, (∑ i, x i = 0) ∧ (∀ i, |x i| ≤ 1) ∧ 0 < sumSq x ∧
      diagSpectralRatio 8 8 x = 567 / 625 := by
  refine ⟨twoValProfile 3 5,
    twoValProfile_sum_zero (p := 3) (q := 5) (by decide) (by decide),
    twoValProfile_abs_le_one (p := 3) (q := 5) (by decide) (by decide),
    twoValProfile_sumSq_pos (p := 3) (q := 5) (by decide) (by decide), ?_⟩
  rw [twoValProfile_ratio_eq (p := 3) (q := 5) (by decide) (by decide) ⟨2, rfl⟩]
  norm_num

/-- **Bernoulli Monotonicity for `k = 4r` (`r ≥ 2`):**
`R₀(4r) = (4r - 1) * ((2r - 1)/(2r + 1))^(2r)` is strictly increasing for all `r ≥ 2`. -/
private lemma r0_four_mul_mono (r : ℕ) (hr : 2 ≤ r) :
    ((4 * r - 1 : ℕ) : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / (2 * r + 1 : ℕ)) ^ (2 * r) ≤
    ((4 * (r + 1) - 1 : ℕ) : ℝ) * (((2 * (r + 1) - 1 : ℕ) : ℝ) / (2 * (r + 1) + 1 : ℕ)) ^ (2 * (r + 1)) := by
  set x : ℝ := (r : ℝ)
  have hx : (2 : ℝ) ≤ x := Nat.ofNat_le_cast.mpr hr
  have hc1 : ((2 * r - 1 : ℕ) : ℝ) = 2 * x - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * r)]; push_cast; ring
  have hc2 : ((2 * r + 1 : ℕ) : ℝ) = 2 * x + 1 := by push_cast; ring
  have hc3 : ((2 * (r + 1) - 1 : ℕ) : ℝ) = 2 * x + 1 := by
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]; push_cast; ring
  have hc4 : ((2 * (r + 1) + 1 : ℕ) : ℝ) = 2 * x + 3 := by push_cast; ring
  have hf1 : ((4 * r - 1 : ℕ) : ℝ) = 4 * x - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * r)]; push_cast; ring
  have hf2 : ((4 * (r + 1) - 1 : ℕ) : ℝ) = 4 * x + 3 := by
    rw [show 4 * (r + 1) - 1 = 4 * r + 3 by omega]; push_cast; ring
  rw [hf1, hf2, hc1, hc2, hc3, hc4]
  have h1p : 0 < 2 * x - 1 := by linarith
  have h2p : 0 < 2 * x + 1 := by linarith
  have h3p : 0 < 2 * x + 3 := by linarith
  have hqpos : 0 < (2 * x - 1) * (2 * x + 3) := mul_pos h1p h3p
  have hu_ge : (-2 : ℝ) ≤ 4 / ((2 * x - 1) * (2 * x + 3)) := by
    have : (0 : ℝ) ≤ 4 / ((2 * x - 1) * (2 * x + 3)) := by positivity
    linarith
  have hbern : 1 + ((2 * r : ℕ) : ℝ) * (4 / ((2 * x - 1) * (2 * x + 3))) ≤
      (1 + 4 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) :=
    one_add_mul_le_pow hu_ge (2 * r)
  have hbase_eq : 1 + 4 / ((2 * x - 1) * (2 * x + 3)) = (2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3)) := by
    field_simp; ring
  rw [hbase_eq] at hbern
  have hkey : (4 * x - 1) * (2 * x + 3) ^ 2 ≤
      (4 * x + 3) * (2 * x + 1) ^ 2 * (1 + ((2 * r : ℕ) : ℝ) * (4 / ((2 * x - 1) * (2 * x + 3)))) := by
    have hcast : ((2 * r : ℕ) : ℝ) = 2 * x := by push_cast; ring
    rw [hcast]
    have hinner_eq : 1 + 2 * x * (4 / ((2 * x - 1) * (2 * x + 3))) =
        ((2 * x - 1) * (2 * x + 3) + 2 * x * 4) / ((2 * x - 1) * (2 * x + 3)) := by
      have hqne : (2 * x - 1) * (2 * x + 3) ≠ 0 := ne_of_gt hqpos
      rw [eq_div_iff hqne]
      field_simp
    have hrhs_eq : (4 * x + 3) * (2 * x + 1) ^ 2 * (1 + 2 * x * (4 / ((2 * x - 1) * (2 * x + 3)))) =
        (4 * x + 3) * (2 * x + 1) ^ 2 * ((2 * x - 1) * (2 * x + 3) + 2 * x * 4) /
          ((2 * x - 1) * (2 * x + 3)) := by
      rw [hinner_eq]; ring
    rw [hrhs_eq, le_div_iff₀ hqpos]
    have hdiff : (4 * x + 3) * (2 * x + 1) ^ 2 * ((2 * x - 1) * (2 * x + 3) + 2 * x * 4) -
        (4 * x - 1) * (2 * x + 3) ^ 2 * ((2 * x - 1) * (2 * x + 3)) =
        64 * x ^ 4 + 128 * x ^ 3 + 192 * x ^ 2 + 96 * x - 36 := by ring
    have hpos_poly : 0 ≤ 64 * x ^ 4 + 128 * x ^ 3 + 192 * x ^ 2 + 96 * x - 36 := by
      nlinarith [pow_nonneg (by linarith : 0 ≤ x) 3, pow_nonneg (by linarith : 0 ≤ x) 4]
    linarith
  have hcomb : (4 * x - 1) * (2 * x + 3) ^ 2 ≤
      (4 * x + 3) * (2 * x + 1) ^ 2 * ((2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) :=
    le_trans hkey (mul_le_mul_of_nonneg_left hbern (by positivity))
  have hmul := mul_le_mul_of_nonneg_right hcomb
    (by positivity : 0 ≤ ((2 * x - 1) / (2 * x + 1)) ^ (2 * r) / (2 * x + 3) ^ 2)
  have hL : (4 * x - 1) * (2 * x + 3) ^ 2 *
      (((2 * x - 1) / (2 * x + 1)) ^ (2 * r) / (2 * x + 3) ^ 2) =
      (4 * x - 1) * ((2 * x - 1) / (2 * x + 1)) ^ (2 * r) := by
    field_simp
  have hR : (4 * x + 3) * (2 * x + 1) ^ 2 *
      ((2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) *
      (((2 * x - 1) / (2 * x + 1)) ^ (2 * r) / (2 * x + 3) ^ 2) =
      (4 * x + 3) * ((2 * x + 1) / (2 * x + 3)) ^ (2 * (r + 1)) := by
    rw [show 2 * (r + 1) = 2 * r + 2 by omega, pow_add]
    have hinner : ((2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) *
        ((2 * x - 1) / (2 * x + 1)) ^ (2 * r) =
        ((2 * x + 1) / (2 * x + 3)) ^ (2 * r) := by
      rw [← mul_pow]; congr 1; field_simp
    calc (4 * x + 3) * (2 * x + 1) ^ 2 *
          ((2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) *
          (((2 * x - 1) / (2 * x + 1)) ^ (2 * r) / (2 * x + 3) ^ 2)
        = (4 * x + 3) * (((2 * x + 1) ^ 2 / ((2 * x - 1) * (2 * x + 3))) ^ (2 * r) *
           ((2 * x - 1) / (2 * x + 1)) ^ (2 * r)) * ((2 * x + 1) ^ 2 / (2 * x + 3) ^ 2) := by ring
      _ = (4 * x + 3) * ((2 * x + 1) / (2 * x + 3)) ^ (2 * r) * ((2 * x + 1) / (2 * x + 3)) ^ 2 := by
          rw [hinner, ← div_pow]
      _ = (4 * x + 3) * (((2 * x + 1) / (2 * x + 3)) ^ (2 * r) * ((2 * x + 1) / (2 * x + 3)) ^ 2) := by ring
  linarith [hmul, hL, hR]

private lemma r0_four_mul_ge_one (r : ℕ) (hr : 3 ≤ r) :
    (1 : ℝ) ≤ ((4 * r - 1 : ℕ) : ℝ) * (((2 * r - 1 : ℕ) : ℝ) / (2 * r + 1 : ℕ)) ^ (2 * r) := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 2
    · subst hn; norm_num
    · exact le_trans (ih (by omega)) (r0_four_mul_mono n (by omega))

/-- **Monotonicity for Odd `k = 2r + 1` (`r ≥ 2`):**
`2r * (r / (r + 1))^r ≥ 16/9 > 1`. -/
private lemma r0_odd_ge_one (r : ℕ) (hr : 2 ≤ r) :
    (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) * ((r : ℝ) / (r + 1 : ℕ)) ^ r := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 1
    · subst hn; norm_num
    · refine le_trans (ih (by omega)) ?_
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hn1_pos : (0 : ℝ) < n + 1 := by linarith
      have hn2_pos : (0 : ℝ) < n + 2 := by linarith
      have hbase_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 / ((n : ℝ) * (n + 2)) := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have hpow_ge1 : (1 : ℝ) ≤ (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * (n + 2))) ^ (n + 1) :=
        one_le_pow₀ hbase_ge1
      have hL_nn : (0 : ℝ) ≤ ((2 * n : ℕ) : ℝ) * ((n : ℝ) / (n + 1 : ℕ)) ^ n := by positivity
      have hmul := mul_le_mul_of_nonneg_left hpow_ge1 hL_nn
      have hEq : ((2 * n : ℕ) : ℝ) * ((n : ℝ) / (n + 1 : ℕ)) ^ n *
          (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * (n + 2))) ^ (n + 1) =
          ((2 * (n + 1) : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) / (n + 1 + 1 : ℕ)) ^ (n + 1) := by
        push_cast
        rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
        rw [pow_succ (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) n]
        rw [pow_succ (((n : ℝ) + 1) / ((n : ℝ) + 2)) n]
        have hcancel : ((n : ℝ) / ((n : ℝ) + 1)) ^ n *
            (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n =
            (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ n := by
          rw [← mul_pow]; congr 1; field_simp
        calc 2 * (n : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) ^ n *
              ((((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n *
               (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))))
            = (2 * (n : ℝ) * (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)))) *
              (((n : ℝ) / ((n : ℝ) + 1)) ^ n *
               (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2))) ^ n) := by ring
          _ = (2 * (n : ℝ) * (((n : ℝ) + 1) ^ 2 / ((n : ℝ) * ((n : ℝ) + 2)))) *
              (((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ n := by rw [hcancel]
          _ = 2 * ((n : ℝ) + 1) * ((((n : ℝ) + 1) / ((n : ℝ) + 2)) ^ n *
              (((n : ℝ) + 1) / ((n : ℝ) + 2))) := by field_simp
      linarith [hmul, hEq]

/-- **Theorem 3 (Uniqueness of `C₈(8)` at Zero Slack `m = k`):**
For EVERY `k ≥ 3` with `k ≠ 4` and `k ≠ 8`, the commuting-diagonal spectral barrier is `≥ 1`.
Combined with Theorem 2a, **`C₈(8)` is the UNIQUE zero-slack cycle `k ≥ 5` escaping the barrier!** -/
theorem exists_diagSpectralRatio_ge_one_m_eq_k {k : ℕ} (hk : 3 ≤ k) (h4 : k ≠ 4) (h8 : k ≠ 8) :
    ∃ x : Fin k → ℝ, (∑ i, x i = 0) ∧ (∀ i, |x i| ≤ 1) ∧ 0 < sumSq x ∧
      1 ≤ diagSpectralRatio k k x := by
  by_cases h3 : k = 3
  · subst h3
    refine ⟨twoValProfile 2 1,
      twoValProfile_sum_zero (p := 2) (q := 1) (by decide) (by decide),
      twoValProfile_abs_le_one (p := 2) (q := 1) (by decide) (by decide),
      twoValProfile_sumSq_pos (p := 2) (q := 1) (by decide) (by decide), ?_⟩
    rw [twoValProfile_ratio_eq (p := 2) (q := 1) (by decide) (by decide) ⟨0, rfl⟩]
    norm_num
  have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hmod with hm0 | hm1 | hm2 | hm3
  · set r := k / 4
    have hr3 : 3 ≤ r := by omega
    have hkeq : (2 * r - 1) + (2 * r + 1) = k := by omega
    let e : Fin k ≃ Fin ((2 * r - 1) + (2 * r + 1)) := finCongr hkeq.symm
    refine ⟨fun i => twoValProfile (2 * r - 1) (2 * r + 1) (e i), ?_, ?_, ?_, ?_⟩
    · rw [Equiv.sum_comp e]; exact twoValProfile_sum_zero (by omega) (by omega)
    · intro i; exact twoValProfile_abs_le_one (by omega) (by omega) (e i)
    · unfold sumSq; dsimp only
      rw [Equiv.sum_comp e (fun j => (twoValProfile (2 * r - 1) (2 * r + 1) j) ^ 2)]
      exact twoValProfile_sumSq_pos (by omega) (by omega)
    · rw [diagSpectralRatio_congr_eq hkeq.symm _ _ (fun _ => rfl),
        twoValProfile_ratio_eq (by omega) (by omega) ⟨r, by omega⟩]
      have hle : 2 * r - 1 ≤ 2 * r + 1 := by omega
      simp only [hle, ↓reduceIte, show (2 * r - 1) + (2 * r + 1) - 1 = 4 * r - 1 by omega,
        show (2 * r + 1) - 1 = 2 * r by omega]
      exact r0_four_mul_ge_one r hr3
  · set r := k / 2
    have hr2 : 2 ≤ r := by omega
    have hkeq : r + (r + 1) = k := by omega
    let e : Fin k ≃ Fin (r + (r + 1)) := finCongr hkeq.symm
    refine ⟨fun i => twoValProfile r (r + 1) (e i), ?_, ?_, ?_, ?_⟩
    · rw [Equiv.sum_comp e]; exact twoValProfile_sum_zero (by omega) (by omega)
    · intro i; exact twoValProfile_abs_le_one (by omega) (by omega) (e i)
    · unfold sumSq; dsimp only
      rw [Equiv.sum_comp e (fun j => (twoValProfile r (r + 1) j) ^ 2)]
      exact twoValProfile_sumSq_pos (by omega) (by omega)
    · rw [diagSpectralRatio_congr_eq hkeq.symm _ _ (fun _ => rfl),
        twoValProfile_ratio_eq (by omega) (by omega) ⟨k / 4, by omega⟩]
      simp only [Nat.le_succ, ↓reduceIte, show r + (r + 1) - 1 = 2 * r by omega,
        Nat.add_sub_cancel]
      exact r0_odd_ge_one r hr2
  · set p := k / 2
    have hkeq : p + p = k := by omega
    let e : Fin k ≃ Fin (p + p) := finCongr hkeq.symm
    refine ⟨fun i => twoValProfile p p (e i), ?_, ?_, ?_, ?_⟩
    · rw [Equiv.sum_comp e]; exact twoValProfile_sum_zero (by omega) (by omega)
    · intro i; exact twoValProfile_abs_le_one (by omega) (by omega) (e i)
    · unfold sumSq; dsimp only
      rw [Equiv.sum_comp e (fun j => (twoValProfile p p j) ^ 2)]
      exact twoValProfile_sumSq_pos (by omega) (by omega)
    · rw [diagSpectralRatio_congr_eq hkeq.symm _ _ (fun _ => rfl),
        twoValProfile_ratio_eq (by omega) (by omega) ⟨k / 4, by omega⟩]
      simp only [le_rfl, ↓reduceIte, div_self (by exact_mod_cast (by omega : p ≠ 0) : (p : ℝ) ≠ 0),
        one_pow, mul_one]
      exact_mod_cast (by omega : 1 ≤ p + p - 1)
  · set r := k / 2
    have hr2 : 2 ≤ r := by omega
    have hkeq : (r + 1) + r = k := by omega
    let e : Fin k ≃ Fin ((r + 1) + r) := finCongr hkeq.symm
    refine ⟨fun i => twoValProfile (r + 1) r (e i), ?_, ?_, ?_, ?_⟩
    · rw [Equiv.sum_comp e]; exact twoValProfile_sum_zero (by omega) (by omega)
    · intro i; exact twoValProfile_abs_le_one (by omega) (by omega) (e i)
    · unfold sumSq; dsimp only
      rw [Equiv.sum_comp e (fun j => (twoValProfile (r + 1) r j) ^ 2)]
      exact twoValProfile_sumSq_pos (by omega) (by omega)
    · rw [diagSpectralRatio_congr_eq hkeq.symm _ _ (fun _ => rfl),
        twoValProfile_ratio_eq (by omega) (by omega) ⟨k / 4, by omega⟩]
      have hnle : ¬ (r + 1 ≤ r) := by omega
      simp only [hnle, ↓reduceIte, show (r + 1) + r - 1 = 2 * r by omega,
        Nat.add_sub_cancel]
      exact r0_odd_ge_one r hr2

/-- **Theorem 4 (NEW Stronger Exact `m = k + 1` Barrier for `k ≡ 2 (mod 4)`):**
For EVERY `r ≥ 1`, at `k = 4r + 2` and `m = k + 1`, the 3-value balanced profile
`(1^{2r+1}, (-1)^{2r+1}, 0)` yields EXACT `diagSpectralRatio k (k + 1) x = 1`. -/
theorem exists_diagSpectralRatio_eq_one_m_eq_k_add_1 {r : ℕ} (hr : 1 ≤ r) :
    let k := 4 * r + 2
    let m := k + 1
    ∃ x : Fin m → ℝ, (∑ i, x i = 0) ∧ (∀ i, |x i| ≤ 1) ∧ 0 < sumSq x ∧
      diagSpectralRatio k m x = 1 := by
  intro k m
  let p := 2 * r + 1
  let x : Fin m → ℝ := fun i =>
    if i.val < p then 1 else if i.val < k then -1 else 0
  have hc1 : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p)).card = p :=
    card_fin_lt (by omega)
  have hc2 : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => p ≤ i.val ∧ i.val < k)).card = p := by
    have := card_fin_Ico (m := m) (a := p) (b := k) (by omega) (by omega)
    simpa [show k - p = p by omega] using this
  have hS0_card : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < k)).card = k :=
    card_fin_lt (by omega)
  refine ⟨x, ?_, ?_, ?_, ?_⟩
  · have hsum_eq : ∑ i : Fin m, x i =
        ∑ _i ∈ Finset.univ.filter (fun i : Fin m => i.val < p), (1 : ℝ) +
        ∑ _i ∈ Finset.univ.filter (fun i : Fin m => p ≤ i.val ∧ i.val < k), (-1 : ℝ) := by
      have hz : ∀ i : Fin m, x i =
          (if i.val < p then (1 : ℝ) else 0) +
          (if p ≤ i.val ∧ i.val < k then (-1 : ℝ) else 0) := by
        intro i; unfold x
        by_cases h1 : i.val < p
        · have h2 : ¬ (p ≤ i.val ∧ i.val < k) := by omega
          simp [h1, h2]
        · by_cases h2 : i.val < k
          · simp [h1, h2, Nat.le_of_not_lt h1]
          · simp [h1, h2]
      simp_rw [hz, Finset.sum_add_distrib, ← Finset.sum_filter]
    rw [hsum_eq, Finset.sum_const, Finset.sum_const, hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
    ring
  · intro i; unfold x; split_ifs <;> norm_num
  · unfold sumSq
    have hterm : 0 < (x ⟨0, by omega⟩) ^ 2 := by
      have h0p : (0 : ℕ) < p := by omega
      simp [x, h0p]
    exact lt_of_lt_of_le hterm (Finset.single_le_sum (fun i _ => sq_nonneg _) (mem_univ _))
  · let S0 : Finset (Fin m) := Finset.univ.filter (fun i => i.val < k)
    have hS0c : S0.card = k := hS0_card
    have he : elemSym k x = -1 := by
      unfold elemSym
      rw [Finset.sum_eq_single S0]
      · have hP : (S0.filter (fun i : Fin m => i.val < p)).card = p := by
          have : S0.filter (fun i : Fin m => i.val < p) =
              Finset.univ.filter (fun i : Fin m => i.val < p) := by
            ext i; simp only [mem_filter, mem_univ, true_and, S0]
            exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩
          rw [this, hc1]
        have hQ : (S0.filter (fun i : Fin m => ¬ i.val < p)).card = p := by
          have ht := Finset.card_filter_add_card_filter_not (s := S0) (p := fun i : Fin m => i.val < p)
          omega
        rw [← Finset.prod_filter_mul_prod_filter_not S0 (fun i : Fin m => i.val < p)]
        have hp1 : ∏ i ∈ S0.filter (fun i : Fin m => i.val < p), x i = 1 :=
          Finset.prod_eq_one fun i hi => by simp [x, (mem_filter.mp hi).2]
        have hp2 : ∏ i ∈ S0.filter (fun i : Fin m => ¬ i.val < p), x i = (-1 : ℝ) ^ p := by
          have : ∀ i ∈ S0.filter (fun i : Fin m => ¬ i.val < p), x i = -1 := fun i hi => by
            have h1 := (mem_filter.mp hi).2
            have h2 := (mem_filter.mp (mem_filter.mp hi).1).2
            simp [x, h1, h2]
          rw [Finset.prod_congr rfl this, Finset.prod_const, hQ]
        rw [hp1, hp2, one_mul, Odd.neg_one_pow ⟨r, by omega⟩]
      · intro S hS hne
        have hSc : S.card = k := (mem_powersetCard.mp hS).2
        have hnot : ¬ S ⊆ S0 := fun hsub =>
          hne (Finset.eq_of_subset_of_card_le hsub (by rw [hS0c, hSc]))
        rw [Finset.not_subset] at hnot
        rcases hnot with ⟨j, hjS, hjnot⟩
        refine Finset.prod_eq_zero hjS ?_
        have hjk : ¬ j.val < k := fun h => hjnot (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hjp : ¬ j.val < p := by omega
        simp [x, hjp, hjk]
      · intro hnot; exact absurd (mem_powersetCard.mpr ⟨subset_univ _, hS0c⟩) hnot
    have hsq : sumSq x = k := by
      unfold sumSq
      have : ∀ i : Fin m, (x i) ^ 2 = if i.val < k then (1 : ℝ) else 0 := by
        intro i; unfold x
        by_cases h1 : i.val < p
        · have h2 : i.val < k := by omega
          simp [h1, h2]
        · by_cases h2 : i.val < k <;> simp [h1, h2]
      simp_rw [this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast hS0_card
    have hch : Nat.choose m k = m := by
      rw [show m = k + 1 from rfl, Nat.choose_succ_self_right]
    unfold diagSpectralRatio
    rw [he, hsq, hch]
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    rw [show ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * (k : ℝ) by
      rw [show m - 1 = k by omega]; push_cast; ring]
    field_simp

/-- **Theorem 5 (Exact `m = k + 2` Barrier for `k ≡ 2 (mod 4)`):**
For EVERY `r ≥ 1`, at `k = 4r + 2` and `m = k + 2`, the balanced profile
`(1^{2r+2}, (-1)^{2r+2})` yields EXACT `diagSpectralRatio k (k + 2) x = 1`. -/
theorem exists_diagSpectralRatio_eq_one_m_eq_k_add_2 {r : ℕ} (hr : 1 ≤ r) :
    let k := 4 * r + 2
    let m := k + 2
    ∃ x : Fin m → ℝ, (∑ i, x i = 0) ∧ (∀ i, |x i| ≤ 1) ∧ 0 < sumSq x ∧
      diagSpectralRatio k m x = 1 := by
  intro k m
  let p := 2 * r + 2
  let x : Fin m → ℝ := fun i => if i.val < p then 1 else -1
  have hc1 : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => i.val < p)).card = p :=
    card_fin_lt (by omega)
  have hc2 : ((Finset.univ : Finset (Fin m)).filter (fun i : Fin m => ¬ i.val < p)).card = p := by
    have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i : Fin m => i.val < p)
    simp only [Finset.card_univ, Fintype.card_fin] at ht
    omega
  have hsum0 : ∑ i : Fin m, x i = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin m => i.val < p)]
    have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < p), x i = p := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin m => i.val < p), x i = 1 :=
        fun i hi => by simp [x, (mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul, mul_one]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < p), x i = -(p : ℝ) := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < p), x i = -1 :=
        fun i hi => by simp [x, (mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; ring
    rw [h1, h2]; ring
  have hsq : sumSq x = m := by
    unfold sumSq
    have : ∀ i : Fin m, (x i) ^ 2 = 1 := fun i => by unfold x; split_ifs <;> norm_num
    simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine ⟨x, hsum0, fun i => by unfold x; split_ifs <;> norm_num,
    by rw [hsq]; exact_mod_cast (by omega : 0 < m), ?_⟩
  have hprod_all : ∏ i : Fin m, x i = 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.val < p)]
    have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val < p), x i = 1 :=
      Finset.prod_eq_one fun i hi => by simp [x, (mem_filter.mp hi).2]
    have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < p), x i = (-1 : ℝ) ^ p := by
      have : ∀ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < p), x i = -1 :=
        fun i hi => by simp [x, (mem_filter.mp hi).2]
      rw [Finset.prod_congr rfl this, Finset.prod_const, hc2]
    rw [h1, h2, one_mul, Even.neg_one_pow ⟨r + 1, by omega⟩]
  have he_pair : elemSym k x = elemSym 2 x := by
    unfold elemSym
    refine Finset.sum_bij (fun S _ => Sᶜ) ?_ ?_ ?_ ?_
    · intro S hS
      have hSc : S.card = k := (mem_powersetCard.mp hS).2
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [Finset.card_compl, Fintype.card_fin, hSc]; omega
    · intro S₁ _ S₂ _ h; exact compl_injective h
    · intro T hT
      have hTc : T.card = 2 := (mem_powersetCard.mp hT).2
      refine ⟨Tᶜ, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, compl_compl T⟩
      rw [Finset.card_compl, Fintype.card_fin, hTc]; omega
    · intro S _
      have hinv : ∀ i : Fin m, x i * x i = 1 := fun i => by unfold x; split_ifs <;> norm_num
      have hprod_mul : (∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, x i) = 1 := by
        rw [Finset.prod_mul_prod_compl, hprod_all]
      have hsq_c : (∏ i ∈ Sᶜ, x i) * (∏ i ∈ Sᶜ, x i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => hinv i
      calc ∏ i ∈ S, x i = (∏ i ∈ S, x i) * ((∏ i ∈ Sᶜ, x i) * (∏ i ∈ Sᶜ, x i)) := by rw [hsq_c, mul_one]
        _ = ((∏ i ∈ S, x i) * (∏ i ∈ Sᶜ, x i)) * (∏ i ∈ Sᶜ, x i) := by ring
        _ = ∏ i ∈ Sᶜ, x i := by rw [hprod_mul, one_mul]
  -- Direct 3-line computation of elemSym 2 x = -p via (∑ x)^2 = ∑ x^2 + 2 * e_2(x)!
  have he2 : elemSym 2 x = -(p : ℝ) := by
    have hsq_sum : (∑ i : Fin m, x i) ^ 2 = sumSq x + 2 * elemSym 2 x := by
      have h1 : (∑ i : Fin m, x i) ^ 2 = ∑ q ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ, x q.1 * x q.2 := by
        rw [sq, Finset.sum_mul, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
      have hsplit : ∑ q ∈ (Finset.univ : Finset (Fin m)) ×ˢ Finset.univ, x q.1 * x q.2 =
          ∑ q ∈ (Finset.univ : Finset (Fin m)).diag, x q.1 * x q.2 +
          ∑ q ∈ (Finset.univ : Finset (Fin m)).offDiag, x q.1 * x q.2 := by
        rw [← Finset.sum_union (Finset.disjoint_diag_offDiag _), Finset.diag_union_offDiag]
      have hdiag : ∑ q ∈ (Finset.univ : Finset (Fin m)).diag, x q.1 * x q.2 = sumSq x := by
        unfold sumSq
        refine Finset.sum_bij (fun q _ => q.1)
          (fun _ _ => mem_univ _)
          (fun q₁ h₁ q₂ h₂ h => by
            have e1 := (mem_diag.mp h₁).2
            have e2 := (mem_diag.mp h₂).2
            exact Prod.ext h (e1.symm.trans (h.trans e2)))
          (fun i _ => ⟨(i, i), mem_diag.mpr ⟨mem_univ _, rfl⟩, rfl⟩)
          (fun q hq => by rw [(mem_diag.mp hq).2, sq])
      have hoff : ∑ q ∈ (Finset.univ : Finset (Fin m)).offDiag, x q.1 * x q.2 = 2 * elemSym 2 x := by
        unfold elemSym
        rw [Finset.mul_sum]
        have hbi : ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, 2 * ∏ i ∈ S, x i =
            ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard 2, ∑ q ∈ S.offDiag, x q.1 * x q.2 := by
          refine Finset.sum_congr rfl fun S hS => ?_
          rcases Finset.card_eq_two.mp (mem_powersetCard.mp hS).2 with ⟨a, b, hab, rfl⟩
          have hoff_ab : ({a, b} : Finset (Fin m)).offDiag = {(a, b), (b, a)} := by
            ext ⟨u, v⟩
            simp only [mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
            constructor
            · rintro ⟨hu, hv, huv⟩
              rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
              · exact absurd rfl huv
              · exact Or.inl ⟨rfl, rfl⟩
              · exact Or.inr ⟨rfl, rfl⟩
              · exact absurd rfl huv
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨Or.inl rfl, Or.inr rfl, hab⟩
              · exact ⟨Or.inr rfl, Or.inl rfl, hab.symm⟩
          rw [hoff_ab, Finset.sum_pair (fun h => hab (Prod.mk.inj h).1), Finset.prod_pair hab]
          ring
        rw [hbi, ← Finset.sum_biUnion]
        · congr 1; ext ⟨a, b⟩
          simp only [mem_offDiag, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ]
          constructor
          · intro hab
            exact ⟨{a, b}, Finset.card_pair hab, mem_insert_self _ _, mem_insert_of_mem (mem_singleton_self _), hab⟩
          · rintro ⟨_, _, _, _, hab⟩; exact hab
        · intro S₁ h₁ S₂ h₂ hne
          change Disjoint S₁.offDiag S₂.offDiag
          rw [Finset.disjoint_left]
          rintro ⟨a, b⟩ ha hb
          have h1 := mem_offDiag.mp ha
          have h2 := mem_offDiag.mp hb
          have hc1' : S₁.card = 2 := (mem_powersetCard.mp h₁).2
          have hc2' : S₂.card = 2 := (mem_powersetCard.mp h₂).2
          apply hne
          have hs1 : ({a, b} : Finset (Fin m)) = S₁ :=
            Finset.eq_of_subset_of_card_le
              (by intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact h1.1
                  · exact (mem_singleton.mp hz') ▸ h1.2.1)
              (by rw [hc1', Finset.card_pair h1.2.2])
          have hs2 : ({a, b} : Finset (Fin m)) = S₂ :=
            Finset.eq_of_subset_of_card_le
              (by intro z hz; rcases mem_insert.mp hz with rfl | hz'
                  · exact h2.1
                  · exact (mem_singleton.mp hz') ▸ h2.2.1)
              (by rw [hc2', Finset.card_pair h2.2.2])
          rw [← hs1, ← hs2]
      rw [h1, hsplit, hdiag, hoff]
    rw [hsum0, zero_pow (by omega), hsq] at hsq_sum
    have hm_eq : (m : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : m = 2 * p)
    linarith
  have hch : Nat.choose m k = m * (m - 1) / 2 := by
    have : Nat.choose m k = Nat.choose m 2 := by
      rw [← Nat.choose_symm (by omega : k ≤ m), show m - k = 2 by omega]
    rw [this, Nat.choose_two_right]
  have hch_r : (Nat.choose m k : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) / 2 := by
    rw [hch]
    have hdvd : 2 ∣ m * (m - 1) := (Nat.even_mul_pred_self m).two_dvd
    exact_mod_cast (Nat.cast_div hdvd (by norm_num : (2 : ℝ) ≠ 0))
  unfold diagSpectralRatio
  rw [he_pair, he2, hsq, hch_r]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
  have hm_eq : (m : ℝ) = 2 * (p : ℝ) := by exact_mod_cast (by omega : m = 2 * p)
  rw [Nat.cast_mul]
  field_simp
  linarith

end Erdos811.CycleSpectralBarriers
