import Erdos811.K5bAllIntegers
import Erdos811.DegeneracyTransition
import Erdos811.SlackEndToEnd
import Erdos811.TheoryOf811Extensions

/-!
# Polygon 1-Factorization Clique-Cover Occupancy (`v2.5-dev`, Wave 6b)

Pure-kernel Lean 4.33.1 formalization lowering the odd `K_{5,b}` disproof threshold
from `b ≥ 67` (`DegeneracyTransition.lean`) to **`b ≥ 59`**, with zero SNF
classification, zero Stirling approximation, and zero external citations:

1. **General balanced profile & Schur-concavity** (`balProfile`, `occR_le_balProfile`),
   reusing `occR_mono_coord` and `occR_robin_hood_transfer` from `K5bAllIntegers.lean`.
2. **Polygon conflict graph `polyConflictGraph M A`** (`Adj x y ↔ x ≠ y ∧ x - y ∈ diffSet M A`):
   - Exact regular degree `|diffSet M A|` (`polyConflictGraph_degree`).
   - Exact pairwise-disjoint `a`-clique cover of every neighborhood with **`V_bad = ∅`**
     (`polyConflictGraph_disjoint_clique_cover`).
   - Exact integral Clique-Cover Occupancy bound (`polyConflictGraph_indepPoly_le`).
3. **Elementary small-difference classification for `|A| ∈ {4, 5}` in odd `ZMod M`**
   (`small_diffSet_card_4`, `small_diffSet_card_5`, zero Kneser theorem!).
4. **Pure-kernel rational occupancy certificates (`checkPolyOcc5`, `checkPolyOcc4`) &
   exact `C(3m, m)` identity (`choose3m_exact`)** for `b ∈ {59, 61, 63, 65}`.
5. **Headline theorems**:
   - `not_hasBalancedRainbowProperty_K5_59`, `_61`, `_63`, `_65`,
   - `not_hasBalancedRainbowProperty_K5b_odd_ge_59` (all odd `b ≥ 59`),
   - `fc_not_hasBalancedRainbowProperty_K5b_odd_ge_59` (`FormalConjectures` bridge).

Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `admit`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.PolygonCC

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.K5bAllIntegers Erdos811.DegeneracyTransition Erdos811.TheoryOf811

private lemma mem_indepSets_iff' {V : Type*} [Fintype V] [DecidableEq V] {H : SimpleGraph V}
    [DecidableRel H.Adj] {I : Finset V} :
    I ∈ indepSets H ↔ ∀ u ∈ I, ∀ v ∈ I, ¬ H.Adj u v := by
  simp [indepSets]

private lemma sum_div_eq' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i / c) = (∑ i ∈ s, f i) / c := by
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]

/-! ### Section 1: General Balanced Profile & Schur-Concavity -/

/-- Balanced partition of `d` into `k` parts (`⌊d/k⌋ + 1` on the first `d % k` indices). -/
def balProfile (k d : ℕ) (i : Fin k) : ℕ :=
  d / k + if i.val < d % k then 1 else 0

lemma balProfile_sum {k d : ℕ} (hk : 1 ≤ k) : ∑ i : Fin k, balProfile k d i = d := by
  unfold balProfile
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hlt : d % k < k := Nat.mod_lt d (by omega)
  have hcnt : (∑ i : Fin k, if i.val < d % k then 1 else 0) = d % k := by
    rw [← Finset.card_filter]
    refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin (d % k))).card = d % k)
    refine Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
      (fun _ _ => mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
  rw [hcnt]
  have := Nat.div_add_mod d k
  linarith

lemma balProfile_pos {k d : ℕ} (hk : 1 ≤ k) (_hd : 1 ≤ d) :
    0 < balProfile k d ⟨0, by omega⟩ := by
  unfold balProfile
  by_cases hq : d / k = 0
  · have hmod : 0 < d % k := by
      have := Nat.div_add_mod d k
      rw [hq, mul_zero, zero_add] at this
      have := _hd; omega
    simp [hq, hmod]
  · simp [Nat.pos_of_ne_zero hq]

private lemma occR_comp_equiv {k : ℕ} (s : Fin k → ℝ) (e : Equiv.Perm (Fin k)) (t : ℝ) :
    occR (s ∘ e) t = occR s t := by
  unfold occR occL occQ
  congr 1
  · congr 1
    exact Equiv.sum_comp e (fun i => s i / (1 + s i * t))
  · congr 1
    exact congrArg (fun x => 1 / x) (Equiv.prod_comp e (fun i => 1 + s i * t))

/-- General Schur-concavity maximizer: for any `s : Fin k → ℕ` with `∑ s ≤ d` and at least
one positive entry, `occR s t ≤ occR (balProfile k d) t` for all `t > 0`. -/
theorem occR_le_balProfile {k d : ℕ} (hk : 1 ≤ k) (_hd : 1 ≤ d)
    (s : Fin k → ℕ) (hsum : ∑ i, s i ≤ d) (hs_pos : ∃ i, 0 < s i)
    {t : ℝ} (ht : 0 < t) :
    occR (fun i => (s i : ℝ)) t ≤ occR (fun i => (balProfile k d i : ℝ)) t := by
  let i0 : Fin k := ⟨0, by omega⟩
  let s' : Fin k → ℕ := Function.update s i0 (s i0 + (d - ∑ i, s i))
  have hs_le : ∀ i, (s i : ℝ) ≤ (s' i : ℝ) := fun i => by
    dsimp [s']
    by_cases hi : i = i0
    · subst hi; simp
    · simp [hi]
  have hs'_sum : ∑ i, s' i = d := by
    have h1 := Finset.add_sum_erase univ s (mem_univ i0)
    have h2 := Finset.add_sum_erase univ s' (mem_univ i0)
    have hrest : ∑ i ∈ univ.erase i0, s' i = ∑ i ∈ univ.erase i0, s i :=
      Finset.sum_congr rfl fun i hi => by simp [s', (mem_erase.mp hi).1]
    have h0 : s' i0 = s i0 + (d - ∑ i, s i) := by simp [s']
    omega
  have hmono : occR (fun i => (s i : ℝ)) t ≤ occR (fun i => (s' i : ℝ)) t :=
    occR_mono_coord (fun i => (s i : ℝ)) (fun i => (s' i : ℝ)) t
      (fun i => Nat.cast_nonneg _) hs_le (let ⟨i, hi⟩ := hs_pos; ⟨i, Nat.cast_pos.mpr hi⟩) ht
  refine hmono.trans ?_
  suffices hbal : ∀ (φ : ℕ) (a : Fin k → ℕ), ∑ i, a i = d → ∑ i, (a i) ^ 2 = φ →
      occR (fun i => (a i : ℝ)) t ≤ occR (fun i => (balProfile k d i : ℝ)) t by
    exact hbal _ s' hs'_sum rfl
  intro φ
  induction φ using Nat.strong_induction_on with
  | h φ ih =>
    intro a hasum hφ
    by_cases hex : ∃ i j : Fin k, a j + 2 ≤ a i
    · rcases hex with ⟨i, j, hgap⟩
      have hij : i ≠ j := by intro e; subst e; omega
      let a' : Fin k → ℕ := Function.update (Function.update a i (a i - 1)) j (a j + 1)
      have hstep : occR (fun l => (a l : ℝ)) t ≤ occR (fun l => (a' l : ℝ)) t := by
        have htr := occR_robin_hood_transfer (fun l => (a l : ℝ)) i j t hij
          (fun l => Nat.cast_nonneg _) (by exact_mod_cast hgap) ht
        have heq_fn : (fun l => (a' l : ℝ)) =
            Function.update (Function.update (fun l => (a l : ℝ)) i ((a i : ℝ) - 1))
              j ((a j : ℝ) + 1) := by
          ext l; dsimp [a']
          by_cases hlj : l = j
          · subst hlj; simp
          · simp only [Function.update_of_ne hlj]
            by_cases hli : l = i
            · subst hli; simp; rw [Nat.cast_sub (by omega)]; simp
            · simp [hli]
        rwa [heq_fn]
      have ha'_sum : ∑ l, a' l = d := by
        have h1 := Finset.add_sum_erase univ a (mem_univ i)
        have h2 := Finset.add_sum_erase univ a' (mem_univ i)
        have hjm : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
        have h1' := Finset.add_sum_erase (univ.erase i) a hjm
        have h2' := Finset.add_sum_erase (univ.erase i) a' hjm
        have hr : ∑ l ∈ (univ.erase i).erase j, a' l =
            ∑ l ∈ (univ.erase i).erase j, a l :=
          Finset.sum_congr rfl fun l hl => by
            simp [a', (mem_erase.mp hl).1, (mem_erase.mp (mem_erase.mp hl).2).1]
        have hai : a' i = a i - 1 := by simp [a', hij]
        have haj : a' j = a j + 1 := by simp [a']
        omega
      have hφ_lt : ∑ l, (a' l) ^ 2 < φ := by
        have h1 := Finset.add_sum_erase univ (fun l : Fin k => (a l) ^ 2) (mem_univ i)
        have h2 := Finset.add_sum_erase univ (fun l : Fin k => (a' l) ^ 2) (mem_univ i)
        have hjm : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
        have h1' := Finset.add_sum_erase (univ.erase i) (fun l : Fin k => (a l) ^ 2) hjm
        have h2' := Finset.add_sum_erase (univ.erase i) (fun l : Fin k => (a' l) ^ 2) hjm
        have hr : ∑ l ∈ (univ.erase i).erase j, (a' l) ^ 2 =
            ∑ l ∈ (univ.erase i).erase j, (a l) ^ 2 :=
          Finset.sum_congr rfl fun l hl => by
            simp [a', (mem_erase.mp hl).1, (mem_erase.mp (mem_erase.mp hl).2).1]
        have hai : a' i = a i - 1 := by simp [a', hij]
        have haj : a' j = a j + 1 := by simp [a']
        have hsq : (a i - 1) ^ 2 + (a j + 1) ^ 2 < (a i) ^ 2 + (a j) ^ 2 := by
          zify [show 1 ≤ a i by omega]; nlinarith
        have h2'' : a i ^ 2 + a j ^ 2 + ∑ l ∈ (univ.erase i).erase j, a l ^ 2 = φ := by omega
        have h2''' : (a i - 1) ^ 2 + (a j + 1) ^ 2 + ∑ l ∈ (univ.erase i).erase j, a l ^ 2 =
            ∑ l, (a' l) ^ 2 := by
          rw [hai] at h2; rw [haj] at h2'; rw [← h2, ← h2', hr]; ring
        omega
      exact hstep.trans (ih _ hφ_lt a' ha'_sum rfl)
    · push Not at hex
      let q := d / k
      let r := d % k
      have hr_lt : r < k := Nat.mod_lt d (by omega)
      have hqr : d = k * q + r := by
        have := Nat.div_add_mod d k; dsimp only [q, r]; linarith
      have hbounds : ∀ i : Fin k, a i = q ∨ a i = q + 1 := by
        intro i
        have hmn : ∀ j : Fin k, a j ≤ a i + 1 := fun j => by have := hex j i; omega
        have hmx : ∀ j : Fin k, a i ≤ a j + 1 := fun j => by have := hex i j; omega
        have hc : (univ.erase i).card = k - 1 := by
          rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_univ, Fintype.card_fin]
        have hsum_lb : k * a i ≤ d + (k - 1) := by
          have h1 := Finset.sum_le_sum (s := univ.erase i) fun j _ => hmx j
          have he1 := Finset.add_sum_erase univ a (mem_univ i)
          simp only [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, mul_one] at h1
          have : k * a i = a i + (k - 1) * a i := by
            calc k * a i = (1 + (k - 1)) * a i := by rw [show 1 + (k - 1) = k by omega]
              _ = a i + (k - 1) * a i := by ring
          omega
        have hsum_ub : d ≤ k * a i + (k - 1) := by
          have h1 := Finset.sum_le_sum (s := univ.erase i) fun j _ => hmn j
          have he1 := Finset.add_sum_erase univ a (mem_univ i)
          simp only [Finset.sum_add_distrib, Finset.sum_const, hc, smul_eq_mul, mul_one] at h1
          have : k * a i = a i + (k - 1) * a i := by
            calc k * a i = (1 + (k - 1)) * a i := by rw [show 1 + (k - 1) = k by omega]
              _ = a i + (k - 1) * a i := by ring
          omega
        by_cases hlt : a i < q
        · have : k * a i + k ≤ k * q := by nlinarith
          omega
        · by_cases hgt : q + 1 < a i
          · have : k * q + 2 * k ≤ k * a i := by nlinarith
            omega
          · omega
      let big := univ.filter (fun i : Fin k => a i = q + 1)
      let small := univ.filter (fun i : Fin k => a i = q)
      have hdisj_bs : Disjoint big small := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hunion_bs : big ∪ small = univ := by
        ext i; simp only [mem_union, big, small, mem_filter, mem_univ, true_and, iff_true]
        exact (hbounds i).symm
      have hcards : big.card + small.card = k := by
        rw [← Finset.card_union_of_disjoint hdisj_bs, hunion_bs, Finset.card_univ, Fintype.card_fin]
      have hbig_card : big.card = r := by
        have hs := (Finset.sum_union hdisj_bs (f := a)).symm
        rw [hunion_bs, hasum] at hs
        have h1 : ∑ i ∈ big, a i = big.card * (q + 1) := by
          rw [Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
        have h2 : ∑ i ∈ small, a i = small.card * q := by
          rw [Finset.sum_congr rfl fun i hi => (mem_filter.mp hi).2, Finset.sum_const, smul_eq_mul]
        nlinarith
      let bigT := univ.filter (fun i : Fin k => i.val < r)
      let smallT := univ.filter (fun i : Fin k => r ≤ i.val)
      have hbigT_card : bigT.card = r := by
        refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin r)).card = r)
        refine Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
          (fun _ _ => mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
      have hdisjT : Disjoint bigT smallT := Finset.disjoint_left.mpr fun i h1 h2 => by
        have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
      have hsmallT_card : smallT.card = small.card := by
        have hun : bigT ∪ smallT = univ := by
          ext i; simp only [mem_union, bigT, smallT, mem_filter, mem_univ, true_and, iff_true]; omega
        have hc := Finset.card_union_of_disjoint hdisjT
        rw [hun, Finset.card_univ, Fintype.card_fin, hbigT_card] at hc; omega
      let eBig : bigT ≃ big := Fintype.equivOfCardEq (by simp [hbigT_card, hbig_card])
      let eSmall : smallT ≃ small := Fintype.equivOfCardEq (by simp [hsmallT_card])
      let f : Fin k → Fin k := fun i =>
        if h : i.val < r then (eBig ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩).val
        else (eSmall ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt h⟩⟩).val
      have hf_inj : Function.Injective f := by
        intro i j hij
        dsimp [f] at hij
        by_cases hi : i.val < r <;> by_cases hj : j.val < r
        · simp only [dif_pos hi, dif_pos hj] at hij
          exact congrArg Subtype.val (eBig.injective (Subtype.ext hij))
        · simp only [dif_pos hi, dif_neg hj] at hij
          have h1 := (eBig ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).property
          have h2 := (eSmall ⟨j, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hj⟩⟩).property
          exact (Finset.disjoint_left.mp hdisj_bs h1 (hij ▸ h2)).elim
        · simp only [dif_neg hi, dif_pos hj] at hij
          have h1 := (eSmall ⟨i, mem_filter.mpr ⟨mem_univ _, Nat.le_of_not_lt hi⟩⟩).property
          have h2 := (eBig ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩).property
          exact (Finset.disjoint_left.mp hdisj_bs h2 (hij.symm ▸ h1)).elim
        · simp only [dif_neg hi, dif_neg hj] at hij
          exact congrArg Subtype.val (eSmall.injective (Subtype.ext hij))
      let e : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hcomp : (fun i => (a i : ℝ)) ∘ e = (fun i => (balProfile k d i : ℝ)) := by
        ext i
        dsimp only [Function.comp_apply, e, Equiv.ofBijective_apply, balProfile]
        by_cases hi : i.val < r
        · have hm : f i ∈ big := by dsimp [f]; rw [dif_pos hi]; exact (eBig _).property
          have hv : a (f i) = q + 1 := (mem_filter.mp hm).2
          have hi' : i.val < d % k := hi
          simp [hv, hi', q]
        · have hm : f i ∈ small := by dsimp [f]; rw [dif_neg hi]; exact (eSmall _).property
          have hv : a (f i) = q := (mem_filter.mp hm).2
          have hi' : ¬ i.val < d % k := hi
          simp [hv, hi', q]
      exact le_of_eq (by rw [← hcomp, occR_comp_equiv])

/-! ### Section 2: Polygon Conflict Graph `polyConflictGraph M A` (`V_bad = ∅`) -/

private lemma neg_mem_diffSet {M : ℕ} [NeZero M] {A : Finset (ZMod M)} {d : ZMod M}
    (hd : d ∈ diffSet M A) : -d ∈ diffSet M A := by
  unfold diffSet at hd ⊢
  rcases mem_image.mp hd with ⟨⟨a, b⟩, hab, rfl⟩
  rcases mem_filter.mp hab with ⟨hprod, hne⟩
  rcases mem_product.mp hprod with ⟨ha, hb⟩
  refine mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hne.symm⟩, ?_⟩
  ring

private lemma zero_not_mem_diffSet {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    (0 : ZMod M) ∉ diffSet M A := by
  intro h
  rcases mem_image.mp h with ⟨⟨a, b⟩, hab, hsub⟩
  exact (mem_filter.mp hab).2 (sub_eq_zero.mp hsub)

/-- Polygon conflict graph `Cay(Z_M, D(A) \ {0})` — zero sumset edges, so `V_bad = ∅`! -/
def polyConflictGraph (M : ℕ) [NeZero M] (A : Finset (ZMod M)) : SimpleGraph (ZMod M) where
  Adj x y := x ≠ y ∧ x - y ∈ diffSet M A
  symm := ⟨fun x y ⟨hne, hd⟩ => ⟨hne.symm, by
    have : y - x = -(x - y) := by ring
    rw [this]; exact neg_mem_diffSet hd⟩⟩
  loopless := ⟨fun _ hx => hx.1 rfl⟩

instance (M : ℕ) [NeZero M] (A : Finset (ZMod M)) :
    DecidableRel (polyConflictGraph M A).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧ x - y ∈ diffSet M A))

/-- `polyConflictGraph M A` is strictly `|diffSet M A|`-regular. -/
theorem polyConflictGraph_degree (M : ℕ) [NeZero M] (A : Finset (ZMod M)) (x : ZMod M) :
    (polyConflictGraph M A).degree x = (diffSet M A).card := by
  rw [SimpleGraph.degree]
  refine Finset.card_bij (fun y _ => x - y)
    (fun y hy => ((polyConflictGraph M A).mem_neighborFinset x y |>.mp hy).2)
    (fun y₁ _ y₂ _ h => by linear_combination -h)
    (fun d hd => ⟨x - d, (polyConflictGraph M A).mem_neighborFinset x (x - d) |>.mpr
      ⟨fun h => zero_not_mem_diffSet A (by
        have : d = 0 := by linear_combination h
        rwa [← this]),
       by rwa [show x - (x - d) = d by ring]⟩, by ring⟩)

/-- Every neighborhood `N(x)` in `polyConflictGraph M A` is partitioned into `|A|` pairwise-disjoint
cliques whose sizes sum to `|diffSet M A|`. -/
theorem polyConflictGraph_disjoint_clique_cover (M : ℕ) [NeZero M] (A : Finset (ZMod M))
    {a : ℕ} (hA : A.card = a) (x : ZMod M) :
    ∃ D : Fin a → Finset (ZMod M),
      (∀ i, D i ⊆ (polyConflictGraph M A).neighborFinset x) ∧
      (∀ i, ∀ u ∈ D i, ∀ w ∈ D i, u ≠ w → (polyConflictGraph M A).Adj u w) ∧
      Set.PairwiseDisjoint (univ : Finset (Fin a)) D ∧
      (polyConflictGraph M A).neighborFinset x = univ.biUnion D ∧
      ∑ i : Fin a, (D i).card = (diffSet M A).card := by
  let eA : Fin a ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let rawC : Fin a → Finset (ZMod M) := fun i =>
    (A.erase (eA i).val).image (fun v => x + (eA i).val - v)
  let D : Fin a → Finset (ZMod M) := fun i =>
    rawC i \ (univ.filter (fun j : Fin a => j.val < i.val)).biUnion rawC
  have hraw_sub : ∀ i, rawC i ⊆ (polyConflictGraph M A).neighborFinset x := by
    intro i y hy
    rcases mem_image.mp hy with ⟨v, hv, rfl⟩
    rcases mem_erase.mp hv with ⟨hve, hvA⟩
    rw [SimpleGraph.mem_neighborFinset]
    have hdiff : x - (x + (eA i).val - v) = v - (eA i).val := by ring
    have hd_mem : v - (eA i).val ∈ diffSet M A :=
      mem_image.mpr ⟨(v, (eA i).val), mem_filter.mpr ⟨mem_product.mpr ⟨hvA, (eA i).property⟩, hve⟩, rfl⟩
    refine ⟨fun h => zero_not_mem_diffSet A (by rwa [show (0 : ZMod M) = v - (eA i).val by linear_combination -h]),
      by rwa [hdiff]⟩
  have hraw_cl : ∀ i, ∀ u ∈ rawC i, ∀ w ∈ rawC i, u ≠ w → (polyConflictGraph M A).Adj u w := by
    intro i u hu w hw huw
    rcases mem_image.mp hu with ⟨v₁, hv₁, rfl⟩
    rcases mem_image.mp hw with ⟨v₂, hv₂, rfl⟩
    have hvne : v₂ ≠ v₁ := fun h => huw (by rw [h])
    refine ⟨huw, ?_⟩
    have hdiff : (x + (eA i).val - v₁) - (x + (eA i).val - v₂) = v₂ - v₁ := by ring
    rw [hdiff]
    exact mem_image.mpr ⟨(v₂, v₁),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase hv₂, mem_of_mem_erase hv₁⟩, hvne⟩, rfl⟩
  have hD_sub : ∀ i, D i ⊆ (polyConflictGraph M A).neighborFinset x :=
    fun i => (Finset.sdiff_subset).trans (hraw_sub i)
  have hD_cl : ∀ i, ∀ u ∈ D i, ∀ w ∈ D i, u ≠ w → (polyConflictGraph M A).Adj u w :=
    fun i u hu w hw huw => hraw_cl i u (mem_sdiff.mp hu).1 w (mem_sdiff.mp hw).1 huw
  have hD_disj : Set.PairwiseDisjoint (univ : Finset (Fin a)) D := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun y hyi hyj => ?_
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact (mem_sdiff.mp hyj).2 (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hlt⟩, (mem_sdiff.mp hyi).1⟩)
    · exact (mem_sdiff.mp hyi).2 (mem_biUnion.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hgt⟩, (mem_sdiff.mp hyj).1⟩)
  have hunion : (polyConflictGraph M A).neighborFinset x = univ.biUnion D := by
    ext y; constructor
    · intro hy
      have hdiff := ((polyConflictGraph M A).mem_neighborFinset x y |>.mp hy).2
      rcases mem_image.mp hdiff with ⟨⟨u, v⟩, huv, hsub⟩
      rcases mem_filter.mp huv with ⟨hprod, hne⟩
      rcases mem_product.mp hprod with ⟨huA, hvA⟩
      have hex_raw : ∃ i : Fin a, y ∈ rawC i := by
        refine ⟨eA.symm ⟨v, hvA⟩, ?_⟩
        refine mem_image.mpr ⟨u, mem_erase.mpr ⟨?_, huA⟩, ?_⟩
        · simp only [Equiv.apply_symm_apply]; exact hne
        · simp only [Equiv.apply_symm_apply]; linear_combination -hsub
      let S := univ.filter (fun i : Fin a => y ∈ rawC i)
      have hSne : S.Nonempty := by rcases hex_raw with ⟨i, hi⟩; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      let i_min := S.min' hSne
      refine mem_biUnion.mpr ⟨i_min, mem_univ _, mem_sdiff.mpr ⟨(mem_filter.mp (S.min'_mem hSne)).2, ?_⟩⟩
      intro hprev
      rcases mem_biUnion.mp hprev with ⟨j, hj, hyj⟩
      have hlt : j < i_min := (mem_filter.mp hj).2
      have hle : i_min ≤ j := S.min'_le j (mem_filter.mpr ⟨mem_univ _, hyj⟩)
      exact absurd hlt (not_lt.mpr hle)
    · intro hy
      rcases mem_biUnion.mp hy with ⟨i, _, hi⟩
      exact hD_sub i hi
  have hsum : ∑ i : Fin a, (D i).card = (diffSet M A).card := by
    rw [← Finset.card_biUnion hD_disj, ← hunion, ← SimpleGraph.degree, polyConflictGraph_degree]
  exact ⟨D, hD_sub, hD_cl, hD_disj, hunion, hsum⟩

/-- Exact `V_bad = ∅` Clique-Cover Occupancy integral upper bound for `polyConflictGraph M A`. -/
theorem polyConflictGraph_indepPoly_le {M a : ℕ} [NeZero M] (A : Finset (ZMod M))
    (ha : 1 ≤ a) (hA : A.card = a) (hd_pos : 1 ≤ (diffSet M A).card)
    {lam : ℝ} (hlam : 0 < lam) {steps : ℕ} (hsteps : 1 ≤ steps) :
    let d := (diffSet M A).card
    indepPoly (polyConflictGraph M A) lam ≤
    Real.exp ((M : ℝ) * (lam / (steps : ℝ)) *
      ∑ j ∈ range steps, occF (fun i => (balProfile a d i : ℝ)) (d : ℝ) ((j : ℝ) * (lam / (steps : ℝ)))) := by
  intro d
  let eV : Fin M ≃ ZMod M := (Fintype.equivFinOfCardEq (by simp)).symm
  let G : SimpleGraph (Fin M) := {
    Adj := fun u v => (polyConflictGraph M A).Adj (eV u) (eV v)
    symm := ⟨fun _ _ h => (polyConflictGraph M A).symm.symm _ _ h⟩
    loopless := ⟨fun _ h => (polyConflictGraph M A).loopless.irrefl _ h⟩
  }
  let _ : DecidableRel G.Adj := fun u v => inferInstanceAs (Decidable ((polyConflictGraph M A).Adj (eV u) (eV v)))
  have hG_deg : ∀ v : Fin M, G.degree v = d := fun v => by
    have hbij : (G.neighborFinset v).card = ((polyConflictGraph M A).neighborFinset (eV v)).card :=
      Finset.card_bij (fun w _ => eV w)
        (fun w hw => ((polyConflictGraph M A).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw))
        (fun _ _ _ _ h => eV.injective h)
        (fun y hy => ⟨eV.symm y, (G.mem_neighborFinset _ _).mpr (by
          simpa [G] using ((polyConflictGraph M A).mem_neighborFinset _ _).mp hy), eV.apply_symm_apply y⟩)
    exact hbij.trans (polyConflictGraph_degree M A (eV v))
  have hcc : ∀ v : Fin M, v ∉ (∅ : Finset (Fin M)) → ∀ U : Finset (Fin M), U ⊆ G.neighborFinset v →
      ∀ t : ℝ, 0 < t →
      t * indepPolyDeriv (G.induce (↑U : Set (Fin M))) t ≤
      occR (fun i => (balProfile a d i : ℝ)) t * (indepPoly (G.induce (↑U : Set (Fin M))) t - 1) := by
    intro v _ U hU t ht
    by_cases hUe : U = ∅
    · subst hUe
      have hI : indepPoly (G.induce (↑(∅ : Finset (Fin M)) : Set (Fin M))) t = 1 := by
        unfold indepPoly
        have : indepSets (G.induce (↑(∅ : Finset (Fin M)) : Set (Fin M))) = {∅} := by
          ext I; simp only [mem_indepSets_iff', mem_singleton]
          exact ⟨fun _ => Finset.eq_empty_of_forall_notMem (fun x _ => by simpa using x.property),
            fun h => by subst h; simp⟩
        rw [this]; simp
      have hI' : indepPolyDeriv (G.induce (↑(∅ : Finset (Fin M)) : Set (Fin M))) t = 0 := by
        unfold indepPolyDeriv
        have : indepSets (G.induce (↑(∅ : Finset (Fin M)) : Set (Fin M))) = {∅} := by
          ext I; simp only [mem_indepSets_iff', mem_singleton]
          exact ⟨fun _ => Finset.eq_empty_of_forall_notMem (fun x _ => by simpa using x.property),
            fun h => by subst h; simp⟩
        rw [this]; simp
      rw [hI, hI']; simp
    · obtain ⟨u0, hu0⟩ := Finset.nonempty_iff_ne_empty.mpr hUe
      rcases polyConflictGraph_disjoint_clique_cover M A hA (eV v) with ⟨D, _, hD_cl, hD_disj, hD_un, hD_sum⟩
      let CU : Fin a → Finset (↑U : Set (Fin M)) := fun i => univ.filter (fun u => eV u.val ∈ D i)
      let sU : Fin a → ℕ := fun i => (CU i).card
      have hCU_cov : ∀ u : (↑U : Set (Fin M)), ∃ i : Fin a, u ∈ CU i := by
        intro u
        have hmem : eV u.val ∈ (polyConflictGraph M A).neighborFinset (eV v) :=
          ((polyConflictGraph M A).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp (hU u.property))
        rw [hD_un] at hmem
        rcases mem_biUnion.mp hmem with ⟨i, _, hi⟩
        exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have hCU_cl : ∀ i : Fin a, ∀ u ∈ CU i, ∀ w ∈ CU i, u ≠ w →
          (G.induce (↑U : Set (Fin M))).Adj u w := fun i u hu w hw huw =>
        hD_cl i (eV u.val) (mem_filter.mp hu).2 (eV w.val) (mem_filter.mp hw).2
          (fun h => huw (Subtype.ext (eV.injective h)))
      have hsU_le : ∀ i, sU i ≤ (D i).card := fun i =>
        Finset.card_le_card_of_injOn (fun u => eV u.val)
          (fun u hu => (mem_filter.mp hu).2)
          (fun _ _ _ _ h => Subtype.ext (eV.injective h))
      have hsU_sum : ∑ i, sU i ≤ d := (Finset.sum_le_sum fun i _ => hsU_le i).trans_eq hD_sum
      have hsU_pos : ∃ i, 0 < sU i := by
        rcases hCU_cov ⟨u0, hu0⟩ with ⟨i, hi⟩
        exact ⟨i, Finset.card_pos.mpr ⟨⟨u0, hu0⟩, hi⟩⟩
      have h1 := downset_cond_avg_clique_cover (G.induce (↑U : Set (Fin M))) sU hsU_pos
        CU hCU_cov hCU_cl (fun _ => le_rfl) ht
      have h2 := occR_le_balProfile ha hd_pos sU hsU_sum hsU_pos ht
      have hInn : 0 ≤ indepPoly (G.induce (↑U : Set (Fin M))) t - 1 :=
        sub_nonneg.mpr (indepPoly_ge_one _ ht.le)
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hInn)
  have hI_eq : indepPoly (polyConflictGraph M A) lam = indepPoly G lam := by
    unfold indepPoly
    refine Finset.sum_bij (fun I _ => I.image eV.symm) ?_ ?_ ?_ ?_
    · intro I hI
      rw [mem_indepSets_iff'] at hI ⊢
      intro a ha b hb
      rcases mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      simpa [G] using hI a' ha' b' hb'
    · intro I1 _ I2 _ heq
      ext z; have := Finset.ext_iff.mp heq (eV.symm z)
      simpa [eV.symm.injective.eq_iff] using this
    · intro J hJ
      refine ⟨J.image eV, ?_, by ext i; simp [eV.symm_apply_apply]⟩
      rw [mem_indepSets_iff'] at hJ ⊢
      intro a ha b hb
      rcases mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      exact hJ a' ha' b' hb'
    · intro I _; rw [Finset.card_image_of_injective _ eV.symm.injective]
  have hmain := clique_cover_occupancy_integral_bound G ∅ d (balProfile a d)
    ⟨⟨0, by omega⟩, balProfile_pos ha hd_pos⟩
    (fun v _ => (hG_deg v).ge) (fun _ h => (Finset.notMem_empty _ h).elim) hcc hlam hsteps
  simp only [Finset.card_empty, mul_zero, pow_zero, one_mul] at hmain
  rwa [hI_eq]

/-- Extract `i_k(G) * lam^k ≤ indepPoly G lam` for any `lam > 0`. -/
lemma card_indepSets_mul_pow_le {α : Type*} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (((indepSets G).filter (fun I => I.card = k)).card : ℝ) * lam ^ k ≤ indepPoly G lam := by
  unfold indepPoly
  calc (((indepSets G).filter (fun I => I.card = k)).card : ℝ) * lam ^ k
      = ∑ I ∈ (indepSets G).filter (fun I => I.card = k), lam ^ I.card := by
          rw [Finset.sum_congr rfl fun I hI => by rw [(mem_filter.mp hI).2],
              Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ I ∈ indepSets G, lam ^ I.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => pow_nonneg hlam.le _)

/-! ### Section 3: Elementary Small-Difference Classification for `|A| ∈ {4, 5}` (Zero Kneser!) -/

private lemma card_diffSet_ge_pred {M : ℕ} [NeZero M] (A : Finset (ZMod M)) (hA : A.Nonempty) :
    A.card - 1 ≤ (diffSet M A).card := by
  rcases hA with ⟨a₀, ha₀⟩
  have hsub : (A.erase a₀).image (fun a => a - a₀) ⊆ diffSet M A := by
    intro d hd
    rcases mem_image.mp hd with ⟨a, ha, rfl⟩
    exact mem_image.mpr ⟨(a, a₀), mem_filter.mpr ⟨mem_product.mpr ⟨mem_of_mem_erase ha, ha₀⟩, (mem_erase.mp ha).1⟩, rfl⟩
  have hcard : ((A.erase a₀).image (fun a => a - a₀)).card = A.card - 1 := by
    rw [Finset.card_image_of_injective _ (fun x y h => by linear_combination h), Finset.card_erase_of_mem ha₀]
  exact hcard ▸ Finset.card_le_card hsub

private lemma card_diffSet_le_mul {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    (diffSet M A).card ≤ A.card * (A.card - 1) := by
  calc (diffSet M A).card
      ≤ ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := Finset.card_image_le
    _ = ((A ×ˢ A) \ A.diag).card := by
          congr 1; ext ⟨a, b⟩; simp only [mem_filter, mem_sdiff, mem_product, Finset.mem_diag]
          exact ⟨fun ⟨⟨ha, hb⟩, hne⟩ => ⟨⟨ha, hb⟩, fun ⟨_, he⟩ => hne he⟩,
                 fun ⟨⟨ha, hb⟩, hnd⟩ => ⟨⟨ha, hb⟩, fun he => hnd ⟨ha, he⟩⟩⟩
    _ = A.card * A.card - A.card := by
          have hdc : A.diag.card = A.card := by
            refine Finset.card_bij (fun p _ => p.1)
              (fun p hp => (Finset.mem_diag.mp hp).1)
              (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_diag.mp hp₁).2.symm.trans (h.trans (Finset.mem_diag.mp hp₂).2)))
              (fun a ha => ⟨(a, a), Finset.mem_diag.mpr ⟨ha, rfl⟩, rfl⟩)
          rw [Finset.card_sdiff_of_subset (fun p hp => by
            rcases Finset.mem_diag.mp hp with ⟨h1, h2⟩; exact mem_product.mpr ⟨h1, h2 ▸ h1⟩),
            Finset.card_product, hdc]
    _ = A.card * (A.card - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]

private lemma even_card_diffSet_of_odd {M : ℕ} [NeZero M] (hodd : Odd M) (A : Finset (ZMod M)) :
    Even (diffSet M A).card := by
  have hneg_ne : ∀ d : ZMod M, d ≠ 0 → -d ≠ d := by
    intro d hd h
    have h2 : d + d = 0 := by linear_combination -h
    have h2v : (2 * d.val) % M = 0 := by
      have := congrArg ZMod.val h2
      simp only [ZMod.val_add, ZMod.val_zero, two_mul] at this ⊢
      exact this
    rcases hodd with ⟨k, rfl⟩
    have hdlt : d.val < 2 * k + 1 := ZMod.val_lt d
    have hdv : d.val = 0 := by
      rcases Nat.dvd_of_mod_eq_zero h2v with ⟨q, hq⟩
      have hqlt : q < 2 := by nlinarith
      interval_cases q <;> omega
    exact hd ((ZMod.val_eq_zero d).mp hdv)
  let P := (diffSet M A).filter (fun d => d.val < (-d).val)
  let Q := (diffSet M A).filter (fun d => (-d).val < d.val)
  have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun d h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hunion : P ∪ Q = diffSet M A := by
    ext d; simp only [mem_union, P, Q, mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      have hd0 : d ≠ 0 := fun e => zero_not_mem_diffSet A (e ▸ h)
      have hvne : d.val ≠ (-d).val := fun e => hneg_ne d hd0 (ZMod.val_injective M e).symm
      rcases lt_or_gt_of_ne hvne with hlt | hgt
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, hgt⟩
  have hcard_eq : P.card = Q.card :=
    Finset.card_bij (fun d _ => -d)
      (fun d hd => mem_filter.mpr ⟨neg_mem_diffSet (mem_filter.mp hd).1, by
        simpa [neg_neg] using (mem_filter.mp hd).2⟩)
      (fun _ _ _ _ h => neg_injective h)
      (fun d hd => ⟨-d, mem_filter.mpr ⟨neg_mem_diffSet (mem_filter.mp hd).1, by
        simpa [neg_neg] using (mem_filter.mp hd).2⟩, neg_neg d⟩)
  exact ⟨P.card, by rw [← hunion, Finset.card_union_of_disjoint hdisj, hcard_eq]⟩

private lemma sum_repCount_diffSet {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    ∑ d ∈ diffSet M A, (A.filter (fun x => x + d ∈ A)).card = A.card * (A.card - 1) := by
  have hcard_off : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card = A.card * (A.card - 1) := by
    have : ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)) = (A ×ˢ A) \ A.diag := by
      ext ⟨a, b⟩; simp only [mem_filter, mem_sdiff, mem_product, Finset.mem_diag]
      exact ⟨fun ⟨⟨ha, hb⟩, hne⟩ => ⟨⟨ha, hb⟩, fun ⟨_, he⟩ => hne he⟩,
             fun ⟨⟨ha, hb⟩, hnd⟩ => ⟨⟨ha, hb⟩, fun he => hnd ⟨ha, he⟩⟩⟩
    have hdc : A.diag.card = A.card := by
      refine Finset.card_bij (fun p _ => p.1)
        (fun p hp => (Finset.mem_diag.mp hp).1)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_diag.mp hp₁).2.symm.trans (h.trans (Finset.mem_diag.mp hp₂).2)))
        (fun a ha => ⟨(a, a), Finset.mem_diag.mpr ⟨ha, rfl⟩, rfl⟩)
    rw [this, Finset.card_sdiff_of_subset (fun p hp => by
      rcases Finset.mem_diag.mp hp with ⟨h1, h2⟩; exact mem_product.mpr ⟨h1, h2 ▸ h1⟩),
      Finset.card_product, hdc, Nat.mul_sub_left_distrib, mul_one]
  rw [← hcard_off]
  calc ∑ d ∈ diffSet M A, (A.filter (fun x => x + d ∈ A)).card
      = ∑ d ∈ diffSet M A, ((A ×ˢ A).filter (fun p => p.1 ≠ p.2 ∧ p.2 - p.1 = d)).card := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd0 : d ≠ 0 := fun e => zero_not_mem_diffSet A (e ▸ hd)
          refine Finset.card_bij (fun x _ => (x, x + d))
            (fun x hx => mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2⟩,
              fun e => hd0 (by linear_combination -e), by ring⟩)
            (fun _ _ _ _ h => congrArg Prod.fst h)
            (fun ⟨a, b⟩ hab => ⟨a, mem_filter.mpr ⟨(mem_product.mp (mem_filter.mp hab).1).1, by
              have hb := (mem_product.mp (mem_filter.mp hab).1).2
              have heq := (mem_filter.mp hab).2.2
              have : a + d = b := by linear_combination -heq
              rwa [this]⟩, Prod.ext rfl (by linear_combination -(mem_filter.mp hab).2.2)⟩)
    _ = ((A ×ˢ A).filter (fun p => p.1 ≠ p.2)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext ⟨a, b⟩; simp only [mem_biUnion, mem_filter, mem_product]
            constructor
            · rintro ⟨_, _, hp, hne, _⟩; exact ⟨hp, hne⟩
            · rintro ⟨⟨ha, hb⟩, hne⟩
              exact ⟨b - a, mem_image.mpr ⟨(b, a), mem_filter.mpr ⟨mem_product.mpr ⟨hb, ha⟩, hne.symm⟩, rfl⟩,
                ⟨ha, hb⟩, hne, rfl⟩
          · intro d₁ _ d₂ _ hne
            exact Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2)

private lemma dvd_of_nsmul_eq_zero_odd {M : ℕ} [NeZero M] {k : ℕ} (_hk : 1 ≤ k) {d : ZMod M}
    (hd : d ≠ 0) (h0 : (k : ZMod M) * d = 0) :
    ∃ p : ℕ, 1 < p ∧ p ∣ k ∧ p ∣ M ∧ ∃ j : ℕ, d = ((j * (M / p) : ℕ) : ZMod M) := by
  let o := addOrderOf d
  have ho_pos : 0 < o := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite d)
  have ho_ne1 : 1 < o := by
    by_contra hle; have ho1 : o = 1 := by omega
    have h1 := addOrderOf_nsmul_eq_zero d
    rw [show addOrderOf d = 1 from ho1, one_nsmul] at h1
    exact hd h1
  have ho_dvd_k : o ∣ k := addOrderOf_dvd_of_nsmul_eq_zero (by rwa [nsmul_eq_mul])
  have ho_dvd_M : o ∣ M := by
    have : M • d = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
    exact addOrderOf_dvd_of_nsmul_eq_zero this
  have hmul_eq : (o * d.val) % M = 0 := by
    have h1 : (((o * d.val : ℕ) : ZMod M)) = 0 := by
      calc ((o * d.val : ℕ) : ZMod M)
          = (o : ZMod M) * (d.val : ZMod M) := by push_cast; rfl
        _ = o • d := by rw [ZMod.natCast_zmod_val, nsmul_eq_mul]
        _ = 0 := addOrderOf_nsmul_eq_zero d
    have h2 := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_zero] at h2
    exact h2
  rcases Nat.dvd_of_mod_eq_zero hmul_eq with ⟨j, hj⟩
  rcases ho_dvd_M with ⟨q, hq⟩
  have hj_eq : d.val = j * q := by nlinarith
  refine ⟨o, ho_ne1, ho_dvd_k, ⟨q, hq⟩, j, ?_⟩
  have hdiv : M / o = q := by rw [hq, Nat.mul_div_right q ho_pos]
  rw [hdiv, ← hj_eq, ZMod.natCast_zmod_val]

private lemma eq_zero_of_three_mul_odd_cancel {M : ℕ} [NeZero M] (hodd : Odd M)
    {z : ZMod M} (h : (2 : ZMod M) * z = 0) : z = 0 := by
  rcases hodd with ⟨k, rfl⟩
  have h1 : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * z) = 0 := by rw [h, mul_zero]
  have h2 : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = 1 := by
    rw [show ((k + 1 : ℕ) : ZMod (2 * k + 1)) * 2 = ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) by push_cast; ring]
    simp
  have h3 : ((k + 1 : ℕ) : ZMod (2 * k + 1)) * (2 * z) = z := by
    rw [← mul_assoc, h2, one_mul]
  exact h3.symm.trans h1

/-- If `d` has order 3 in odd `ZMod M`, and `A` contains a `d`-coset `{y, y+d, y+2d}` plus an
element `x₀` outside that coset, then `|diffSet M A| ≥ 8`. -/
private lemma order3_not_subset_small_diffSet {M : ℕ} [NeZero M] (hodd : Odd M)
    (A : Finset (ZMod M)) {x₀ y d : ZMod M}
    (hd : d ≠ 0) (h3d : (3 : ZMod M) * d = 0)
    (hx₀ : x₀ ∈ A) (hy0 : y ∈ A) (hy1 : y + d ∈ A) (hy2 : y + 2 * d ∈ A)
    (hout : x₀ ≠ y ∧ x₀ ≠ y + d ∧ x₀ ≠ y + 2 * d) :
    8 ≤ (diffSet M A).card := by
  -- Show any `z` with `3 * z = 0` belongs to `{0, d, 2 * d}`!
  have h3M : 3 ∣ M := by
    rcases dvd_of_nsmul_eq_zero_odd (k := 3) (by decide) hd h3d with ⟨p, hp, hpd3, hpM, _⟩
    have hp3 : p = 3 := by
      have : p ≤ 3 := Nat.le_of_dvd (by decide) hpd3
      interval_cases p
      · omega
      · exact rfl
    exact hp3 ▸ hpM
  have hker3 : ∀ z : ZMod M, (3 : ZMod M) * z = 0 → z = 0 ∨ z = d ∨ z = 2 * d := by
    let T : Finset (ZMod M) := {0, d, 2 * d}
    have hTcard : T.card = 3 := by
      have h01 : (0 : ZMod M) ≠ d := hd.symm
      have h02 : (0 : ZMod M) ≠ 2 * d := fun h => hd (eq_zero_of_three_mul_odd_cancel hodd h.symm)
      have h12 : d ≠ 2 * d := fun h => hd (by linear_combination -h)
      simp [T, h01, h02, h12]
    let K : Finset (ZMod M) := univ.filter (fun z : ZMod M => (3 : ZMod M) * z = 0)
    have hTK : T ⊆ K := by
      intro z hz; simp only [T, mem_insert, mem_singleton] at hz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rcases hz with rfl | rfl | rfl
      · simp
      · exact h3d
      · linear_combination 2 * h3d
    rcases h3M with ⟨q, hq⟩
    have hq_pos : 0 < q := by have := NeZero.pos M; nlinarith
    have hK_le : K.card ≤ 3 := by
      have hsub : K ⊆ (Finset.range 3).image (fun j : ℕ => ((j * q : ℕ) : ZMod M)) := by
        intro z hz
        have h3z : (3 * z.val) % M = 0 := by
          have h1 : ((3 * z.val : ℕ) : ZMod M) = 0 := by
            calc ((3 * z.val : ℕ) : ZMod M)
                = (3 : ZMod M) * (z.val : ZMod M) := by push_cast; rfl
              _ = 3 * z := by rw [ZMod.natCast_zmod_val]
              _ = 0 := (mem_filter.mp hz).2
          have h2 := congrArg ZMod.val h1
          rw [ZMod.val_natCast, ZMod.val_zero] at h2
          exact h2
        rcases Nat.dvd_of_mod_eq_zero h3z with ⟨j, hj⟩
        have hzv : z.val = j * q := by nlinarith
        have hjlt : j < 3 := by have := ZMod.val_lt z; nlinarith
        exact mem_image.mpr ⟨j, mem_range.mpr hjlt, by rw [← hzv, ZMod.natCast_zmod_val]⟩
      have hi : ((Finset.range 3).image (fun j : ℕ => ((j * q : ℕ) : ZMod M))).card ≤ 3 := (Finset.card_image_le).trans (by simp)
      exact (Finset.card_le_card hsub).trans hi
    have hKT : K = T := (Finset.eq_of_subset_of_card_le hTK (hK_le.trans_eq hTcard.symm)).symm
    intro z hz
    have : z ∈ T := hKT ▸ mem_filter.mpr ⟨mem_univ _, hz⟩
    simpa [T] using this
  let w := x₀ - y
  have h3w : (3 : ZMod M) * w ≠ 0 := fun h => by
    rcases hker3 w h with h0 | h1 | h2
    · exact hout.1 (by linear_combination h0)
    · exact hout.2.1 (by linear_combination h1)
    · exact hout.2.2 (by linear_combination h2)
  have h3_2w : (3 : ZMod M) * (2 * w) ≠ 0 := fun h =>
    h3w (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h))
  let S : Finset (ZMod M) := {d, 2 * d, w, w - d, w - 2 * d, -w, -w - d, -w - 2 * d}
  have hS_sub : S ⊆ diffSet M A := by
    intro z hz
    have memD : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → a - b ∈ diffSet M A := fun a ha b hb hne =>
      mem_image.mpr ⟨(a, b), mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hne⟩, rfl⟩
    simp only [S, mem_insert, mem_singleton] at hz
    rcases hz with h | h | h | h | h | h | h | h
    · rw [h]; exact (by ring : d = (y + d) - y) ▸ memD (y + d) hy1 y hy0 (fun e => hd (by linear_combination e))
    · rw [h]; exact (by ring : 2 * d = (y + 2 * d) - y) ▸ memD (y + 2 * d) hy2 y hy0 (fun e => hd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination e)))
    · rw [h]; exact memD x₀ hx₀ y hy0 hout.1
    · rw [h]; exact (by dsimp [w]; ring : w - d = x₀ - (y + d)) ▸ memD x₀ hx₀ (y + d) hy1 hout.2.1
    · rw [h]; exact (by dsimp [w]; ring : w - 2 * d = x₀ - (y + 2 * d)) ▸ memD x₀ hx₀ (y + 2 * d) hy2 hout.2.2
    · rw [h]; exact (by dsimp [w]; ring : -w = y - x₀) ▸ memD y hy0 x₀ hx₀ hout.1.symm
    · rw [h]; exact (by dsimp [w]; linear_combination -h3d : -w - d = (y + 2 * d) - x₀) ▸ memD (y + 2 * d) hy2 x₀ hx₀ hout.2.2.symm
    · rw [h]; exact (by dsimp [w]; linear_combination -h3d : -w - 2 * d = (y + d) - x₀) ▸ memD (y + d) hy1 x₀ hx₀ hout.2.1.symm
  have hS_card : S.card = 8 := by
    have nd : d ≠ 2 * d := fun h => hd (by linear_combination -h)
    have hwd : ∀ c : ℤ, (c : ZMod M) * d ≠ w := fun c h =>
      h3w (by rw [← h, mul_left_comm, h3d, mul_zero])
    have hwnd : ∀ c : ℤ, (c : ZMod M) * d ≠ -w := fun c h =>
      h3w (by
        have hw_eq : w = -((c : ZMod M) * d) := by linear_combination h
        rw [hw_eq, mul_neg, mul_left_comm, h3d, mul_zero, neg_zero])
    have hww : ∀ c : ℤ, w - (c : ZMod M) * d ≠ -w := fun c h =>
      h3_2w (by have : 2 * w = (c : ZMod M) * d := by linear_combination h
                rw [this]; linear_combination (c : ZMod M) * h3d)
    have h1 : d ∉ ({2 * d, w, w - d, w - 2 * d, -w, -w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      refine ⟨nd, by simpa using hwd 1, fun h => hwd 2 (by push_cast; linear_combination h),
        fun h => hwd 3 (by push_cast; linear_combination h), by simpa using hwnd 1,
        fun h => hwnd 2 (by push_cast; linear_combination h), fun h => hwnd 3 (by push_cast; linear_combination h)⟩
    have h2 : 2 * d ∉ ({w, w - d, w - 2 * d, -w, -w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      refine ⟨by simpa using hwd 2, fun h => hwd 3 (by push_cast; linear_combination h),
        fun h => hwd 4 (by push_cast; linear_combination h), by simpa using hwnd 2,
        fun h => hwnd 3 (by push_cast; linear_combination h), fun h => hwnd 4 (by push_cast; linear_combination h)⟩
    have h3 : w ∉ ({w - d, w - 2 * d, -w, -w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      refine ⟨fun h => hd (by linear_combination h),
        fun h => hd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h)),
        by simpa using hww 0, fun h => hww (-1) (by push_cast; linear_combination h),
        fun h => hww (-2) (by push_cast; linear_combination h)⟩
    have h4 : w - d ∉ ({w - 2 * d, -w, -w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      refine ⟨fun h => hd (by linear_combination h),
        fun h => hww 1 (by linear_combination h),
        fun h => hww 0 (by linear_combination h),
        fun h => hww (-1) (by linear_combination h)⟩
    have h5 : w - 2 * d ∉ ({-w, -w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      refine ⟨fun h => hww 2 (by linear_combination h),
        fun h => hww 1 (by linear_combination h),
        fun h => hww 0 (by linear_combination h)⟩
    have h6 : -w ∉ ({-w - d, -w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_insert, mem_singleton]; push Not
      exact ⟨fun h => hd (by linear_combination h),
        fun h => hd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h))⟩
    have h7 : -w - d ∉ ({-w - 2 * d} : Finset (ZMod M)) := by
      simp only [mem_singleton]; exact fun h => hd (by linear_combination h)
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
        Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6,
        Finset.card_insert_of_notMem h7, Finset.card_singleton]
  exact hS_card ▸ Finset.card_le_card hS_sub

/-- A nonempty finite subset `B ⊆ ZMod M` closed under `+ d` (`d ≠ 0`, `M` odd) has size `≥ 3`,
and if `|B| = 3` then `3 * d = 0` and `B = {y, y + d, y + 2d}` for any `y ∈ B`. -/
private lemma closed_add_orbit_ge3 {M : ℕ} [NeZero M] (hodd : Odd M)
    {B : Finset (ZMod M)} (hBne : B.Nonempty) {d : ZMod M} (hd : d ≠ 0)
    (hcl : ∀ x ∈ B, x + d ∈ B) :
    3 ≤ B.card ∧ (B.card = 3 → (3 : ZMod M) * d = 0 ∧ ∀ y ∈ B, y + d ∈ B ∧ y + 2 * d ∈ B) := by
  obtain ⟨y, hy⟩ := hBne
  have hy1 : y + d ∈ B := hcl y hy
  have hy2 : y + 2 * d ∈ B := by
    have := hcl (y + d) hy1; rwa [show y + d + d = y + 2 * d by ring] at this
  have h01 : y ≠ y + d := fun h => hd (by linear_combination -h)
  have h12 : y + d ≠ y + 2 * d := fun h => hd (by linear_combination -h)
  have h02 : y ≠ y + 2 * d := fun h =>
    hd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
  have hsub : ({y, y + d, y + 2 * d} : Finset (ZMod M)) ⊆ B := by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have hc3 : ({y, y + d, y + 2 * d} : Finset (ZMod M)).card = 3 := by
    simp [h01, h02, h12]
  refine ⟨hc3 ▸ Finset.card_le_card hsub, fun hB3 => ?_⟩
  have hBeq : B = {y, y + d, y + 2 * d} := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hy3 : y + 3 * d ∈ B := by
    have := hcl (y + 2 * d) hy2; rwa [show y + 2 * d + d = y + 3 * d by ring] at this
  rw [hBeq] at hy3; simp only [mem_insert, mem_singleton] at hy3
  have h3d : (3 : ZMod M) * d = 0 := by
    rcases hy3 with h | h | h
    · linear_combination h
    · exfalso; exact hd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h))
    · exfalso; exact hd (by linear_combination h)
  exact ⟨h3d, fun z hz => ⟨hcl z hz, by
    have := hcl (z + d) (hcl z hz); rwa [show z + d + d = z + 2 * d by ring] at this⟩⟩

/-- Auxiliary: if `A = {x₀ + j*d : j < k}` lies inside a single coset of `⟨M / p⟩` with `p ∣ M`. -/
private lemma ap_subset_coset {M p k : ℕ} [NeZero M] (hp : 0 < p) (hpM : p ∣ M)
    {x₀ d : ZMod M} (hd_eq : ∃ j : ℕ, d = ((j * (M / p) : ℕ) : ZMod M))
    (_hk_le : k ≤ p) :
    ∃ c < M / p, (Finset.range k).image (fun i : ℕ => x₀ + (i : ZMod M) * d) ⊆
      (range p).image (fun t => ((c + t * (M / p) : ℕ) : ZMod M)) := by
  rcases hpM with ⟨q, hq⟩
  have hq_pos : 0 < q := by have := NeZero.pos M; nlinarith
  have hdiv : M / p = q := by rw [hq, Nat.mul_div_right q hp]
  rcases hd_eq with ⟨j, rfl⟩
  rw [hdiv]
  let c := x₀.val % q
  refine ⟨c, Nat.mod_lt _ hq_pos, ?_⟩
  intro z hz
  rcases mem_image.mp hz with ⟨i, _, rfl⟩
  let t := (x₀.val / q + i * j) % p
  refine mem_image.mpr ⟨t, mem_range.mpr (Nat.mod_lt _ hp), ?_⟩
  have hx_eq : x₀ = ((c + (x₀.val / q) * q : ℕ) : ZMod M) := by
    have hdm : q * (x₀.val / q) + x₀.val % q = x₀.val := Nat.div_add_mod x₀.val q
    have : c + (x₀.val / q) * q = x₀.val := by dsimp [c]; linarith
    rw [this, ZMod.natCast_zmod_val]
  have hmod_p : ((t * q : ℕ) : ZMod M) = (((x₀.val / q + i * j) * q : ℕ) : ZMod M) := by
    have hdm := Nat.div_add_mod (x₀.val / q + i * j) p
    have h1 : x₀.val / q + i * j = t + p * ((x₀.val / q + i * j) / p) := by dsimp [t]; linarith
    have heq : (x₀.val / q + i * j) * q = t * q + ((x₀.val / q + i * j) / p) * M := by
      calc (x₀.val / q + i * j) * q
          = (t + p * ((x₀.val / q + i * j) / p)) * q := congrArg (· * q) h1
        _ = t * q + ((x₀.val / q + i * j) / p) * (p * q) := by ring
        _ = t * q + ((x₀.val / q + i * j) / p) * M := congrArg (fun x => t * q + ((x₀.val / q + i * j) / p) * x) hq.symm
    rw [heq]; push_cast; simp
  calc ((c + t * q : ℕ) : ZMod M)
      = (c : ZMod M) + ((t * q : ℕ) : ZMod M) := by push_cast; ring
    _ = (c : ZMod M) + (((x₀.val / q + i * j) * q : ℕ) : ZMod M) := by rw [hmod_p]
    _ = ((c + (x₀.val / q) * q : ℕ) : ZMod M) + (i : ZMod M) * ((j * q : ℕ) : ZMod M) := by
          rw [← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_add]; congr 1; ring
    _ = x₀ + (i : ZMod M) * ((j * q : ℕ) : ZMod M) := by rw [← hx_eq]

/-- **Elementary Classification (`|A| = 4`, odd `M`, zero Kneser!)**:
Every 4-subset `A ⊆ ZMod M` with `|D(A)| < 6` lies inside a coset of the order-5 subgroup. -/
theorem small_diffSet_card_4 {M : ℕ} [NeZero M] (hodd : Odd M)
    (A : Finset (ZMod M)) (hA : A.card = 4) (hd : (diffSet M A).card < 6) :
    5 ∣ M ∧ ∃ c < M / 5, A ⊆ (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M)) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hge3 : 3 ≤ (diffSet M A).card := by have := card_diffSet_ge_pred A hne; omega
  have hev := even_card_diffSet_of_odd hodd A
  have hd4 : (diffSet M A).card = 4 := by rcases hev with ⟨m, hm⟩; omega
  have hsum := sum_repCount_diffSet A
  rw [hA] at hsum
  have hex_r3 : ∃ d ∈ diffSet M A, 3 ≤ (A.filter (fun x => x + d ∈ A)).card := by
    by_contra hall; push Not at hall
    have : ∑ d ∈ diffSet M A, (A.filter (fun x => x + d ∈ A)).card ≤ (diffSet M A).card * 2 := by
      calc _ ≤ ∑ _d ∈ diffSet M A, 2 := Finset.sum_le_sum fun d hd' => by have := hall d hd'; omega
        _ = (diffSet M A).card * 2 := by simp
    omega
  rcases hex_r3 with ⟨d, hd_mem, hr3⟩
  have hd0 : d ≠ 0 := fun e => zero_not_mem_diffSet A (e ▸ hd_mem)
  let R := A.filter (fun x => x + d ∈ A)
  have hR_le : R.card ≤ 4 := (Finset.card_filter_le _ _).trans_eq hA
  have hr_ne4 : R.card ≠ 4 := by
    intro h4
    have hReq : R = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hcl : ∀ x ∈ A, x + d ∈ A := fun x hx => by have hm : x ∈ R := hReq.symm ▸ hx; exact (mem_filter.mp hm).2
    have h34 := closed_add_orbit_ge3 hodd hne hd0 hcl
    rcases Finset.card_pos.mp (by omega : 0 < A.card) with ⟨y, _⟩
    -- Orbit size is 4, so 4 * d = 0, impossible since M is odd and d ≠ 0!
    have h4d_orb : ∀ x ∈ A, x + d ∈ A := hcl
    have hbij_d : A.card = 4 := hA
    -- Pick y ∈ A; the orbit `{y, y+d, y+2d, y+3d}` is contained in A and has 4 distinct elements unless 3d=0
    obtain ⟨y₀, hy₀⟩ := hne
    have hy1 : y₀ + d ∈ A := hcl y₀ hy₀
    have hy2 : y₀ + 2 * d ∈ A := by have := hcl _ hy1; rwa [show y₀ + d + d = y₀ + 2 * d by ring] at this
    have hy3 : y₀ + 3 * d ∈ A := by have := hcl _ hy2; rwa [show y₀ + 2 * d + d = y₀ + 3 * d by ring] at this
    have h01 : y₀ ≠ y₀ + d := fun h => hd0 (by linear_combination -h)
    have h02 : y₀ ≠ y₀ + 2 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h12 : y₀ + d ≠ y₀ + 2 * d := fun h => hd0 (by linear_combination -h)
    have h23 : y₀ + 2 * d ≠ y₀ + 3 * d := fun h => hd0 (by linear_combination -h)
    have h13 : y₀ + d ≠ y₀ + 3 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    by_cases h03 : y₀ = y₀ + 3 * d
    · have h3d : (3 : ZMod M) * d = 0 := by linear_combination -h03
      let B3 : Finset (ZMod M) := {y₀, y₀ + d, y₀ + 2 * d}
      have hB3_sub : B3 ⊆ A := fun z hz => by
        simp only [B3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hB3_c : B3.card = 3 := by simp [B3, h01, h02, h12]
      have hrem_ne : (A \ B3).Nonempty := Finset.card_pos.mp (by
        have := Finset.card_sdiff_add_card_eq_card hB3_sub; omega)
      have hrem_c : (A \ B3).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hB3_sub; omega
      rcases hrem_ne with ⟨x₀, hx₀⟩
      have hx₀_add : x₀ + d ∈ A \ B3 := by
        refine mem_sdiff.mpr ⟨hcl x₀ (mem_sdiff.mp hx₀).1, fun hm => ?_⟩
        simp only [B3, mem_insert, mem_singleton] at hm
        have hx₀_in : x₀ ∈ B3 := by
          rcases hm with h | h | h
          · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr (by linear_combination h - h3d)))))
          · exact mem_insert.mpr (Or.inl (by linear_combination h))
          · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (by linear_combination h))))
        exact (mem_sdiff.mp hx₀).2 hx₀_in
      have heq_x : x₀ + d = x₀ := Finset.card_le_one.mp hrem_c.le _ hx₀_add _ hx₀
      exact hd0 (by linear_combination heq_x)
    · have h4_eq : A = {y₀, y₀ + d, y₀ + 2 * d, y₀ + 3 * d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · simp [h01, h02, h03, h12, h13, h23, hA]
      have hy4 : y₀ + 4 * d ∈ A := by have := hcl _ hy3; rwa [show y₀ + 3 * d + d = y₀ + 4 * d by ring] at this
      rw [h4_eq] at hy4; simp only [mem_insert, mem_singleton] at hy4
      rcases hy4 with h | h | h | h
      · exact hd0 (eq_zero_of_three_mul_odd_cancel hodd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h)))
      · exact h03 (by linear_combination -h)
      · exact hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h))
      · exact hd0 (by linear_combination h)
  have hR3 : R.card = 3 := by have hr3' : 3 ≤ R.card := hr3; omega
  have hsd_c : (A \ R).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x + d ∈ A) A)
    change (A \ R).card + R.card = A.card at h1; omega
  obtain ⟨x_end, hx_end⟩ := Finset.card_eq_one.mp hsd_c
  -- Equivalently, `x₀ ∈ A` with `x₀ - d ∉ A` is unique!
  let L := A.filter (fun x => x - d ∈ A)
  have hL_card : L.card = 3 := by
    have : L.card = R.card := Finset.card_bij (fun x _ => x - d)
      (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, by simpa using (mem_filter.mp hx).1⟩)
      (fun _ _ _ _ h => by linear_combination h)
      (fun x hx => ⟨x + d, mem_filter.mpr ⟨(mem_filter.mp hx).2, by simpa using (mem_filter.mp hx).1⟩, by ring⟩)
    omega
  have hsdL : (A \ L).card = 1 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x - d ∈ A) A)
    change (A \ L).card + L.card = A.card at h1; omega
  obtain ⟨x₀, hx₀_s⟩ := Finset.card_eq_one.mp hsdL
  have hx₀_mem : x₀ ∈ A \ L := hx₀_s.symm ▸ mem_singleton_self x₀
  have hx₀A : x₀ ∈ A := (mem_sdiff.mp hx₀_mem).1
  have hpred_not : ∀ x ∈ A, x ≠ x₀ → x - d ∈ A := fun x hx hne => by
    by_contra hn
    have : x ∈ A \ L := mem_sdiff.mpr ⟨hx, fun hl => hn (mem_filter.mp hl).2⟩
    rw [hx₀_s, mem_singleton] at this; exact hne this
  have hsucc_in : ∀ x ∈ A, x ≠ x_end → x + d ∈ A := fun x hx hne => by
    by_contra hn
    have : x ∈ A \ R := mem_sdiff.mpr ⟨hx, fun hr => hn (mem_filter.mp hr).2⟩
    rw [hx_end, mem_singleton] at this; exact hne this
  -- Walk forward from x₀: x₀, x₀+d, x₀+2d, x₀+3d must ALL be in A, else remaining elements form a `+d`-closed set of size ≤ 3!
  have hA_ap : A = (Finset.range 4).image (fun i : ℕ => x₀ + (i : ZMod M) * d) := by
    have hx₀_ne_end : x₀ ≠ x_end := by
      intro h; subst h
      let hB := A.erase x₀
      have hBc : hB.card = 3 := by rw [Finset.card_erase_of_mem hx₀A, hA]
      have hBcl : ∀ x ∈ hB, x + d ∈ hB := fun x hx => by
        refine mem_erase.mpr ⟨?_, hsucc_in x (mem_of_mem_erase hx) (mem_erase.mp hx).1⟩
        intro heq; exact (mem_sdiff.mp hx₀_mem).2 (mem_filter.mpr ⟨hx₀A, by
          have : x₀ - d = x := by linear_combination -heq
          rw [this]; exact mem_of_mem_erase hx⟩)
      have h3 := closed_add_orbit_ge3 hodd (Finset.card_pos.mp (by omega)) hd0 hBcl
      obtain ⟨h3d, _⟩ := h3.2 hBc
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < hB.card)
      have hy1 := hBcl y hy
      have hy2 : y + 2 * d ∈ hB := by have := hBcl _ hy1; rwa [show y + d + d = y + 2 * d by ring] at this
      have hx₀_not : x₀ ≠ y ∧ x₀ ≠ y + d ∧ x₀ ≠ y + 2 * d :=
        ⟨(mem_erase.mp hy).1.symm, (mem_erase.mp hy1).1.symm, (mem_erase.mp hy2).1.symm⟩
      have h8 := order3_not_subset_small_diffSet hodd A hd0 h3d hx₀A
        (mem_of_mem_erase hy) (mem_of_mem_erase hy1) (mem_of_mem_erase hy2) hx₀_not
      omega
    have hx1A : x₀ + d ∈ A := hsucc_in x₀ hx₀A hx₀_ne_end
    have h01 : x₀ ≠ x₀ + d := fun h => hd0 (by linear_combination -h)
    have hx1_ne_end : x₀ + d ≠ x_end := by
      intro h
      let P : Finset (ZMod M) := {x₀, x₀ + d}
      have hPsub : P ⊆ A := fun z hz => by simp only [P, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      have hPc : P.card = 2 := by simp [P, h01]
      have hBc : (A \ P).card = 2 := by have := Finset.card_sdiff_add_card_eq_card hPsub; omega
      have hBcl : ∀ x ∈ A \ P, x + d ∈ A \ P := fun x hx => by
        have hxA := (mem_sdiff.mp hx).1
        have hxnP := (mem_sdiff.mp hx).2
        have hne_end : x ≠ x_end := fun he => hxnP (he ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
        refine mem_sdiff.mpr ⟨hsucc_in x hxA hne_end, fun hm => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hm
        rcases hm with h' | h'
        · exact (mem_sdiff.mp hx₀_mem).2 (mem_filter.mpr ⟨hx₀A, by rwa [show x₀ - d = x by linear_combination -h']⟩)
        · exact hxnP (mem_insert.mpr (Or.inl (by linear_combination h')))
      have := (closed_add_orbit_ge3 hodd (Finset.card_pos.mp (by omega)) hd0 hBcl).1
      omega
    have hx2A : x₀ + 2 * d ∈ A := by have := hsucc_in _ hx1A hx1_ne_end; rwa [show x₀ + d + d = x₀ + 2 * d by ring] at this
    have h02 : x₀ ≠ x₀ + 2 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h12 : x₀ + d ≠ x₀ + 2 * d := fun h => hd0 (by linear_combination -h)
    have hx2_ne_end : x₀ + 2 * d ≠ x_end := by
      intro h
      let P : Finset (ZMod M) := {x₀, x₀ + d, x₀ + 2 * d}
      have hPsub : P ⊆ A := fun z hz => by simp only [P, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hPc : P.card = 3 := by simp [P, h01, h02, h12]
      have hBc : (A \ P).card = 1 := by have := Finset.card_sdiff_add_card_eq_card hPsub; omega
      have hBcl : ∀ x ∈ A \ P, x + d ∈ A \ P := fun x hx => by
        have hxA := (mem_sdiff.mp hx).1
        have hxnP := (mem_sdiff.mp hx).2
        have hne_end : x ≠ x_end := fun he => hxnP (he ▸ h ▸ by simp [P])
        refine mem_sdiff.mpr ⟨hsucc_in x hxA hne_end, fun hm => ?_⟩
        simp only [P, mem_insert, mem_singleton] at hm
        rcases hm with h' | h' | h'
        · exact (mem_sdiff.mp hx₀_mem).2 (mem_filter.mpr ⟨hx₀A, by rwa [show x₀ - d = x by linear_combination -h']⟩)
        · exact hxnP (by simp [P, show x = x₀ by linear_combination h'])
        · exact hxnP (by simp [P, show x = x₀ + d by linear_combination h'])
      have := (closed_add_orbit_ge3 hodd (Finset.card_pos.mp (by omega)) hd0 hBcl).1
      omega
    have hx3A : x₀ + 3 * d ∈ A := by have := hsucc_in _ hx2A hx2_ne_end; rwa [show x₀ + 2 * d + d = x₀ + 3 * d by ring] at this
    have h03 : x₀ ≠ x₀ + 3 * d := fun h => by
      have h3d : (3 : ZMod M) * d = 0 := by linear_combination -h
      have hPsub : ({x₀, x₀ + d, x₀ + 2 * d} : Finset (ZMod M)) ⊆ A := fun z hz => by
        simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hPc : ({x₀, x₀ + d, x₀ + 2 * d} : Finset (ZMod M)).card = 3 := by simp [h01, h02, h12]
      have hrem : (A \ {x₀, x₀ + d, x₀ + 2 * d}).card = 1 := by
        have := Finset.card_sdiff_add_card_eq_card hPsub; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (A \ {x₀, x₀ + d, x₀ + 2 * d}).card)
      have hw_not : w ≠ x₀ ∧ w ≠ x₀ + d ∧ w ≠ x₀ + 2 * d := by
        have := (mem_sdiff.mp hw).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
      have h8 := order3_not_subset_small_diffSet hodd A hd0 h3d (mem_sdiff.mp hw).1 hx₀A hx1A hx2A hw_not
      omega
    have h13 : x₀ + d ≠ x₀ + 3 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h23 : x₀ + 2 * d ≠ x₀ + 3 * d := fun h => hd0 (by linear_combination -h)
    have hsub : (Finset.range 4).image (fun i : ℕ => x₀ + (i : ZMod M) * d) ⊆ A := by
      intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩
      rw [mem_range] at hi; interval_cases i <;> simpa
    have hcard : ((Finset.range 4).image (fun i : ℕ => x₀ + (i : ZMod M) * d)).card = 4 := by
      have : (Finset.range 4).image (fun i : ℕ => x₀ + (i : ZMod M) * d) = {x₀, x₀ + d, x₀ + 2 * d, x₀ + 3 * d} := by
        ext z; simp [Finset.mem_range]; constructor
        · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨0, by decide, by simp⟩
          · exact ⟨1, by decide, by simp⟩
          · exact ⟨2, by decide, by simp⟩
          · exact ⟨3, by decide, by simp⟩
      rw [this]; simp [h01, h02, h03, h12, h13, h23]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  -- Since `|diffSet M A| = 4`, `{±d, ±2d, ±3d} ⊆ diffSet M A` forces `5 * d = 0`!
  have hmemA : ∀ i : ℕ, i < 4 → x₀ + (i : ZMod M) * d ∈ A := fun i hi =>
    hA_ap ▸ mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
  have hmemD : ∀ i j : ℕ, i < 4 → j < 4 → i ≠ j → ((i : ZMod M) - (j : ZMod M)) * d ∈ diffSet M A :=
    fun i j hi hj hne => mem_image.mpr ⟨(x₀ + (i : ZMod M) * d, x₀ + (j : ZMod M) * d),
      mem_filter.mpr ⟨mem_product.mpr ⟨hmemA i hi, hmemA j hj⟩, fun h => by
        have hsub : ((i : ZMod M) - (j : ZMod M)) * d = 0 := by linear_combination h
        have hi' : (i : ℕ) < 4 := hi; have hj' : (j : ℕ) < 4 := hj
        have h01 : d ≠ 0 := hd0
        have h02 : (2 : ZMod M) * d ≠ 0 := fun e => hd0 (eq_zero_of_three_mul_odd_cancel hodd e)
        have h03 : (3 : ZMod M) * d ≠ 0 := fun e => by
          have : x₀ + 3 * d = x₀ := by linear_combination e
          have hPsub : ({x₀, x₀ + d, x₀ + 2 * d} : Finset (ZMod M)) ⊆ A := fun z hz => by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
            · simpa using hmemA 0 (by decide)
            · simpa using hmemA 1 (by decide)
            · simpa using hmemA 2 (by decide)
          have h3_eq : ((Finset.range 4).image (fun k : ℕ => x₀ + (k : ZMod M) * d)) = {x₀, x₀ + d, x₀ + 2 * d} := by
            ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]; constructor
            · rintro ⟨k, hk, rfl⟩; interval_cases k <;> simp [this]
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, by decide, by simp⟩
              · exact ⟨1, by decide, by simp⟩
              · exact ⟨2, by decide, by simp⟩
          rw [hA_ap, h3_eq] at hA
          have hc_le : ({x₀, x₀ + d, x₀ + 2 * d} : Finset (ZMod M)).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by
              have := Finset.card_insert_le (x₀ + d) {x₀ + 2 * d}; simp at this; omega)
          omega
        interval_cases i <;> interval_cases j <;> first
          | omega
          | exact h01 (by linear_combination hsub)
          | exact h01 (by linear_combination -hsub)
          | exact h02 (by linear_combination hsub)
          | exact h02 (by linear_combination -hsub)
          | exact h03 (by linear_combination hsub)
          | exact h03 (by linear_combination -hsub)⟩,
      by ring⟩
  have h1d : d ∈ diffSet M A := by simpa using hmemD 1 0 (by decide) (by decide) (by decide)
  have h2d : 2 * d ∈ diffSet M A := by simpa using hmemD 2 0 (by decide) (by decide) (by decide)
  have h3d : 3 * d ∈ diffSet M A := by simpa using hmemD 3 0 (by decide) (by decide) (by decide)
  have hm1d : -d ∈ diffSet M A := neg_mem_diffSet h1d
  have hm2d : -(2 * d) ∈ diffSet M A := neg_mem_diffSet h2d
  have hm3d : -(3 * d) ∈ diffSet M A := neg_mem_diffSet h3d
  have h5d : (5 : ZMod M) * d = 0 := by
    have hnd : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → (k : ZMod M) * d ≠ 0 := fun k hk1 hk2 h => by
      interval_cases k
      · exact hd0 (by simpa using h)
      · exact hd0 (eq_zero_of_three_mul_odd_cancel hodd h)
    have h3ne : (3 : ZMod M) * d ≠ 0 := fun e => by
      have : ((Finset.range 4).image (fun k : ℕ => x₀ + (k : ZMod M) * d)) ⊆ {x₀, x₀ + d, x₀ + 2 * d} := by
        intro z hz; rcases mem_image.mp hz with ⟨k, hk, rfl⟩; rw [mem_range] at hk
        interval_cases k <;> simp [show x₀ + 3 * d = x₀ by linear_combination e]
      rw [hA_ap] at hA
      have hc := Finset.card_le_card this
      have hc3 : ({x₀, x₀ + d, x₀ + 2 * d} : Finset (ZMod M)).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by
          have := Finset.card_insert_le (x₀ + d) {x₀ + 2 * d}; simp at this; omega)
      omega
    have h4ne : (4 : ZMod M) * d ≠ 0 := fun e => hnd 2 (by decide) (by decide)
      (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination e))
    have hpair12 : d ≠ 2 * d := fun e => hd0 (by linear_combination -e)
    have hpair1m1 : d ≠ -d := fun e => hnd 2 (by decide) (by decide) (by linear_combination e)
    have hpair1m2 : d ≠ -(2 * d) := fun e => h3ne (by linear_combination e)
    have hpair2m1 : 2 * d ≠ -d := fun e => h3ne (by linear_combination e)
    have hpair2m2 : 2 * d ≠ -(2 * d) := fun e => h4ne (by linear_combination e)
    have hpairm1m2 : -d ≠ -(2 * d) := fun e => hd0 (by linear_combination e)
    let T4 : Finset (ZMod M) := {d, 2 * d, -d, -(2 * d)}
    have hT4_sub : T4 ⊆ diffSet M A := fun z hz => by
      simp only [T4, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    have hT4_c : T4.card = 4 := by
      simp [T4, hpair12, hpair1m1, hpair1m2, hpair2m1, hpair2m2, hpairm1m2]
    have hTeq : diffSet M A = T4 := (Finset.eq_of_subset_of_card_le hT4_sub (by omega)).symm
    have h3in : 3 * d ∈ T4 := hTeq ▸ h3d
    simp only [T4, mem_insert, mem_singleton] at h3in
    rcases h3in with h | h | h | h
    · exfalso; exact hnd 2 (by decide) (by decide) (by linear_combination h)
    · exfalso; exact hd0 (by linear_combination h)
    · exfalso; exact h4ne (by linear_combination h)
    · linear_combination h
  rcases dvd_of_nsmul_eq_zero_odd (k := 5) (by decide) hd0 h5d with ⟨p, hp, hpd5, hpM, hd_eq⟩
  have hp5 : p = 5 := by
    have : p ≤ 5 := Nat.le_of_dvd (by decide) hpd5
    interval_cases p <;> omega
  subst hp5
  obtain ⟨c, hc, hsub⟩ := ap_subset_coset (by decide : 0 < 5) hpM hd_eq (k := 4) (by decide)
  exact ⟨hpM, c, hc, hA_ap ▸ hsub⟩

/-- **Elementary Classification (`|A| = 5`, odd `M`, zero Kneser!)**:
Every 5-subset `A ⊆ ZMod M` with `|D(A)| < 8` lies inside a coset of the order-5 or order-7 subgroup. -/
theorem small_diffSet_card_5 {M : ℕ} [NeZero M] (hodd : Odd M)
    (A : Finset (ZMod M)) (hA : A.card = 5) (hd : (diffSet M A).card < 8) :
    (5 ∣ M ∧ ∃ c < M / 5, A ⊆ (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))) ∨
    (7 ∣ M ∧ ∃ c < M / 7, A ⊆ (Finset.range 7).image (fun j : ℕ => ((c + j * (M / 7) : ℕ) : ZMod M))) := by
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hge4 : 4 ≤ (diffSet M A).card := by have := card_diffSet_ge_pred A hne; omega
  have hev := even_card_diffSet_of_odd hodd A
  have hd_le6 : (diffSet M A).card ≤ 6 := by rcases hev with ⟨m, hm⟩; omega
  have hsum := sum_repCount_diffSet A
  rw [hA] at hsum
  have hex_r4 : ∃ d ∈ diffSet M A, 4 ≤ (A.filter (fun x => x + d ∈ A)).card := by
    by_contra hall; push Not at hall
    have : ∑ d ∈ diffSet M A, (A.filter (fun x => x + d ∈ A)).card ≤ (diffSet M A).card * 3 := by
      calc _ ≤ ∑ _d ∈ diffSet M A, 3 := Finset.sum_le_sum fun d hd' => by have := hall d hd'; omega
        _ = (diffSet M A).card * 3 := by simp
    omega
  rcases hex_r4 with ⟨d, hd_mem, hr4⟩
  have hd0 : d ≠ 0 := fun e => zero_not_mem_diffSet A (e ▸ hd_mem)
  let R := A.filter (fun x => x + d ∈ A)
  have hR_le : R.card ≤ 5 := (Finset.card_filter_le _ _).trans_eq hA
  -- Helper: from `A = {x₀ + j*d : j < 5}` and `|D(A)| ≤ 6`, conclude `5 ∣ M` or `7 ∣ M`!
  have finish_ap : ∀ x₀ : ZMod M, A = (Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d) →
      (5 ∣ M ∧ ∃ c < M / 5, A ⊆ (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))) ∨
      (7 ∣ M ∧ ∃ c < M / 7, A ⊆ (Finset.range 7).image (fun j : ℕ => ((c + j * (M / 7) : ℕ) : ZMod M))) := by
    intro x₀ hA_ap
    have hmemA : ∀ i : ℕ, i < 5 → x₀ + (i : ZMod M) * d ∈ A := fun i hi =>
      hA_ap ▸ mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩
    have hcard_ap5 : ((Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d)).card = 5 := hA_ap ▸ hA
    have hk_ne : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (k : ZMod M) * d ≠ 0 := fun k hk1 hk4 hk0 => by
      have hsub_lt : (Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d) ⊆
          (Finset.range k).image (fun i : ℕ => x₀ + (i : ZMod M) * d) := by
        intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩
        refine mem_image.mpr ⟨i % k, mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        have hdm := Nat.div_add_mod i k
        have : (i : ZMod M) * d = ((i % k : ℕ) : ZMod M) * d + ((i / k : ℕ) : ZMod M) * ((k : ZMod M) * d) := by
          have : i = i % k + (i / k) * k := by linarith
          conv_lhs => rw [this]
          push_cast; ring
        rw [this, hk0, mul_zero, add_zero]
      have hcle : ((Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d)).card ≤ k :=
        (Finset.card_le_card hsub_lt).trans ((Finset.card_image_le).trans (by simp))
      omega
    have hmemD : ∀ k : ℕ, 1 ≤ k → k ≤ 4 → (k : ZMod M) * d ∈ diffSet M A := fun k hk1 hk4 =>
      mem_image.mpr ⟨(x₀ + (k : ZMod M) * d, x₀),
        mem_filter.mpr ⟨mem_product.mpr ⟨hmemA k (by omega), by simpa using hmemA 0 (by decide)⟩,
          fun h => hk_ne k hk1 hk4 (by linear_combination h)⟩,
        by ring⟩
    let T6 : Finset (ZMod M) := {d, 2 * d, 3 * d, -d, -(2 * d), -(3 * d)}
    have hT6_sub : T6 ⊆ diffSet M A := fun z hz => by
      simp only [T6, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hmemD 1 (by decide) (by decide)
      · exact hmemD 2 (by decide) (by decide)
      · exact hmemD 3 (by decide) (by decide)
      · exact neg_mem_diffSet (by simpa using hmemD 1 (by decide) (by decide))
      · exact neg_mem_diffSet (hmemD 2 (by decide) (by decide))
      · exact neg_mem_diffSet (hmemD 3 (by decide) (by decide))
    have h567 : (5 : ZMod M) * d = 0 ∨ (6 : ZMod M) * d = 0 ∨ (7 : ZMod M) * d = 0 := by
      by_cases h5 : (5 : ZMod M) * d = 0
      · exact Or.inl h5
      · by_cases h6 : (6 : ZMod M) * d = 0
        · exact Or.inr (Or.inl h6)
        · have hT6_c : T6.card = 6 := by
            have h1 : d ∉ ({2 * d, 3 * d, -d, -(2 * d), -(3 * d)} : Finset (ZMod M)) := by
              simp only [mem_insert, mem_singleton]; push Not
              refine ⟨fun e => hk_ne 1 (by decide) (by decide) (by linear_combination -e),
                fun e => hk_ne 2 (by decide) (by decide) (by linear_combination -e),
                fun e => hk_ne 2 (by decide) (by decide) (by linear_combination e),
                fun e => hk_ne 3 (by decide) (by decide) (by linear_combination e),
                fun e => hk_ne 4 (by decide) (by decide) (by linear_combination e)⟩
            have h2 : 2 * d ∉ ({3 * d, -d, -(2 * d), -(3 * d)} : Finset (ZMod M)) := by
              simp only [mem_insert, mem_singleton]; push Not
              refine ⟨fun e => hk_ne 1 (by decide) (by decide) (by linear_combination -e),
                fun e => hk_ne 3 (by decide) (by decide) (by linear_combination e),
                fun e => hk_ne 4 (by decide) (by decide) (by linear_combination e),
                fun e => h5 (by linear_combination e)⟩
            have h3 : 3 * d ∉ ({-d, -(2 * d), -(3 * d)} : Finset (ZMod M)) := by
              simp only [mem_insert, mem_singleton]; push Not
              refine ⟨fun e => hk_ne 4 (by decide) (by decide) (by linear_combination e),
                fun e => h5 (by linear_combination e),
                fun e => h6 (by linear_combination e)⟩
            have h4 : -d ∉ ({-(2 * d), -(3 * d)} : Finset (ZMod M)) := by
              simp only [mem_insert, mem_singleton]; push Not
              exact ⟨fun e => hk_ne 1 (by decide) (by decide) (by linear_combination e),
                fun e => hk_ne 2 (by decide) (by decide) (by linear_combination e)⟩
            have h5' : -(2 * d) ∉ ({-(3 * d)} : Finset (ZMod M)) := by
              simp only [mem_singleton]; exact fun e => hk_ne 1 (by decide) (by decide) (by linear_combination e)
            rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
                Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
                Finset.card_insert_of_notMem h5', Finset.card_singleton]
          have hTeq : diffSet M A = T6 := (Finset.eq_of_subset_of_card_le hT6_sub (by omega)).symm
          have h4in : (4 : ZMod M) * d ∈ T6 := hTeq ▸ hmemD 4 (by decide) (by decide)
          simp only [T6, mem_insert, mem_singleton] at h4in
          rcases h4in with h | h | h | h | h | h
          · exfalso; exact hk_ne 3 (by decide) (by decide) (by linear_combination h)
          · exfalso; exact hk_ne 2 (by decide) (by decide) (by linear_combination h)
          · exfalso; exact hk_ne 1 (by decide) (by decide) (by linear_combination h)
          · exact Or.inl (by linear_combination h)
          · exact Or.inr (Or.inl (by linear_combination h))
          · exact Or.inr (Or.inr (by linear_combination h))
    rcases h567 with h5 | h6 | h7
    · left
      rcases dvd_of_nsmul_eq_zero_odd (k := 5) (by decide) hd0 h5 with ⟨p, hp, hpd5, hpM, hd_eq⟩
      have hp5 : p = 5 := by have := Nat.le_of_dvd (by decide) hpd5; interval_cases p <;> omega
      subst hp5
      exact ⟨hpM, by
        obtain ⟨c, hc, hsub⟩ := ap_subset_coset (by decide : 0 < 5) hpM hd_eq (k := 5) (by decide)
        exact ⟨c, hc, hA_ap ▸ hsub⟩⟩
    · exfalso; exact hk_ne 3 (by decide) (by decide) (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h6))
    · right
      rcases dvd_of_nsmul_eq_zero_odd (k := 7) (by decide) hd0 h7 with ⟨p, hp, hpd7, hpM, hd_eq⟩
      have hp7 : p = 7 := by have := Nat.le_of_dvd (by decide) hpd7; interval_cases p <;> omega
      subst hp7
      exact ⟨hpM, by
        obtain ⟨c, hc, hsub⟩ := ap_subset_coset (by decide : 0 < 7) hpM hd_eq (k := 5) (by decide)
        exact ⟨c, hc, hA_ap ▸ hsub⟩⟩
  by_cases hR5 : R.card = 5
  · have hReq : R = A := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hcl : ∀ x ∈ A, x + d ∈ A := fun x hx => by have hm : x ∈ R := hReq.symm ▸ hx; exact (mem_filter.mp hm).2
    obtain ⟨y₀, hy₀⟩ := hne
    have hiter : ∀ j : ℕ, y₀ + (j : ZMod M) * d ∈ A := fun j => by
      induction j with
      | zero => simpa
      | succ j ih =>
        have := hcl _ ih; push_cast; rwa [show y₀ + ((j : ZMod M) + 1) * d = y₀ + (j : ZMod M) * d + d by ring]
    have h01 : y₀ ≠ y₀ + d := fun h => hd0 (by linear_combination -h)
    have h02 : y₀ ≠ y₀ + 2 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h03 : y₀ ≠ y₀ + 3 * d := fun h => by
      have h3d : (3 : ZMod M) * d = 0 := by linear_combination -h
      let B3 : Finset (ZMod M) := {y₀, y₀ + d, y₀ + 2 * d}
      have hB3_sub : B3 ⊆ A := fun z hz => by
        simp only [B3, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hy₀
        · simpa using hiter 1
        · simpa using hiter 2
      have h12 : y₀ + d ≠ y₀ + 2 * d := fun h' => hd0 (by linear_combination -h')
      have hB3_c : B3.card = 3 := by simp [B3, h01, h02, h12]
      have hrem_c : (A \ B3).card = 2 := by have := Finset.card_sdiff_add_card_eq_card hB3_sub; omega
      have hrem_cl : ∀ x ∈ A \ B3, x + d ∈ A \ B3 := fun x hx => by
        refine mem_sdiff.mpr ⟨hcl x (mem_sdiff.mp hx).1, fun hm => ?_⟩
        simp only [B3, mem_insert, mem_singleton] at hm
        have hx_in : x ∈ B3 := by
          rcases hm with h' | h' | h'
          · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inr (mem_singleton.mpr (by linear_combination h' - h3d)))))
          · exact mem_insert.mpr (Or.inl (by linear_combination h'))
          · exact mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl (by linear_combination h'))))
        exact (mem_sdiff.mp hx).2 hx_in
      have := (closed_add_orbit_ge3 hodd (Finset.card_pos.mp (by omega)) hd0 hrem_cl).1
      omega
    have h04 : y₀ ≠ y₀ + 4 * d := fun h =>
      hd0 (eq_zero_of_three_mul_odd_cancel hodd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h)))
    have hsub : (Finset.range 5).image (fun i : ℕ => y₀ + (i : ZMod M) * d) ⊆ A := by
      intro z hz; rcases mem_image.mp hz with ⟨i, _, rfl⟩; exact hiter i
    have hcard : ((Finset.range 5).image (fun i : ℕ => y₀ + (i : ZMod M) * d)).card = 5 := by
      have hinj : Set.InjOn (fun i : ℕ => y₀ + (i : ZMod M) * d) (range 5 : Set ℕ) := by
        have hstep_ne : ∀ a b : ℕ, a < 5 → b < 5 → a < b →
            y₀ + (a : ZMod M) * d = y₀ + (b : ZMod M) * d → False := by
          intro a b ha hb hlt hab
          have hdiff0 : ((b - a : ℕ) : ZMod M) * d = 0 := by
            have : (b : ZMod M) = (a : ZMod M) + ((b - a : ℕ) : ZMod M) := by
              rw [← Nat.cast_add, show a + (b - a) = b by omega]
            rw [this] at hab; linear_combination -hab
          have heq0 : y₀ = y₀ + ((b - a : ℕ) : ZMod M) * d := by linear_combination -hdiff0
          set k := b - a
          have hk1 : 1 ≤ k := by omega
          have hk4 : k ≤ 4 := by omega
          interval_cases k
          · exact h01 (by simpa using heq0)
          · exact h02 (by simpa using heq0)
          · exact h03 (by simpa using heq0)
          · exact h04 (by simpa using heq0)
        intro i hi j hj hij
        have hlt_i : i < 5 := mem_range.mp hi
        have hlt_j : j < 5 := mem_range.mp hj
        by_contra hne_ij
        rcases lt_or_gt_of_ne hne_ij with hlt | hgt
        · exact hstep_ne i j hlt_i hlt_j hlt hij
        · exact hstep_ne j i hlt_j hlt_i hgt hij.symm
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    exact finish_ap y₀ (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  · have hR4 : R.card = 4 := by have hr4' : 4 ≤ R.card := hr4; omega
    have hsdR : (A \ R).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x + d ∈ A) A)
      change (A \ R).card + R.card = A.card at h1; omega
    obtain ⟨x_end, hx_end⟩ := Finset.card_eq_one.mp hsdR
    let L := A.filter (fun x => x - d ∈ A)
    have hL4 : L.card = 4 := by
      have : L.card = R.card := Finset.card_bij (fun x _ => x - d)
        (fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2, by simpa using (mem_filter.mp hx).1⟩)
        (fun _ _ _ _ h => by linear_combination h)
        (fun x hx => ⟨x + d, mem_filter.mpr ⟨(mem_filter.mp hx).2, by simpa using (mem_filter.mp hx).1⟩, by ring⟩)
      omega
    have hsdL : (A \ L).card = 1 := by
      have h1 := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun x => x - d ∈ A) A)
      change (A \ L).card + L.card = A.card at h1; omega
    obtain ⟨x₀, hx₀_s⟩ := Finset.card_eq_one.mp hsdL
    have hx₀_mem : x₀ ∈ A \ L := hx₀_s.symm ▸ mem_singleton_self x₀
    have hx₀A : x₀ ∈ A := (mem_sdiff.mp hx₀_mem).1
    have hsucc_in : ∀ x ∈ A, x ≠ x_end → x + d ∈ A := fun x hx hne' => by
      by_contra hn
      have : x ∈ A \ R := mem_sdiff.mpr ⟨hx, fun hr => hn (mem_filter.mp hr).2⟩
      rw [hx_end, mem_singleton] at this; exact hne' this
    -- Walk forward from x₀ up to x₀ + 4d; if chain closes at x_end early, remaining set has size 5-k ∈ {1,2,3,4} closed under `+d`!
    have hchain_closed : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 →
        let P := (Finset.range k).image (fun i : ℕ => x₀ + (i : ZMod M) * d)
        P ⊆ A → P.card = k → x₀ + ((k - 1 : ℕ) : ZMod M) * d = x_end → False := by
      intro k hk1 hk4 P hPsub hPc hend
      have hBc : (A \ P).card = 5 - k := by have := Finset.card_sdiff_add_card_eq_card hPsub; omega
      have hBcl : ∀ x ∈ A \ P, x + d ∈ A \ P := fun x hx => by
        have hxA := (mem_sdiff.mp hx).1
        have hxnP := (mem_sdiff.mp hx).2
        have hne_e : x ≠ x_end := fun he => hxnP (he ▸ hend ▸ mem_image.mpr ⟨k - 1, mem_range.mpr (by omega), rfl⟩)
        refine mem_sdiff.mpr ⟨hsucc_in x hxA hne_e, fun hm => ?_⟩
        rcases mem_image.mp hm with ⟨i, hi, heq⟩
        rw [mem_range] at hi
        by_cases hi0 : i = 0
        · subst hi0; simp at heq
          exact (mem_sdiff.mp hx₀_mem).2 (mem_filter.mpr ⟨hx₀A, by rwa [show x₀ - d = x by linear_combination heq]⟩)
        · exact hxnP (mem_image.mpr ⟨i - 1, mem_range.mpr (by omega), by
            have : (i : ZMod M) = ((i - 1 : ℕ) : ZMod M) + 1 := by
              have hi1 : i = (i - 1) + 1 := by omega
              conv_lhs => rw [hi1]
              push_cast; ring
            rw [this] at heq; linear_combination heq⟩)
      have hge3B := closed_add_orbit_ge3 hodd (Finset.card_pos.mp (by omega)) hd0 hBcl
      have hk_le2 : k ≤ 2 := by omega
      have hsub_ex : (A \ P).card = 3 ∨ (A \ P).card = 4 := by omega
      rcases hsub_ex with hB3 | hB4
      · obtain ⟨h3d, horb⟩ := hge3B.2 hB3
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (A \ P).card)
        obtain ⟨hy1, hy2⟩ := horb y hy
        have hx₀_in_P : x₀ ∈ P := mem_image.mpr ⟨0, mem_range.mpr (by omega), by simp⟩
        have h8 := order3_not_subset_small_diffSet hodd A hd0 h3d hx₀A
          (mem_sdiff.mp hy).1 (mem_sdiff.mp hy1).1 (mem_sdiff.mp hy2).1
          ⟨fun h => (mem_sdiff.mp hy).2 (h ▸ hx₀_in_P),
           fun h => (mem_sdiff.mp hy1).2 (h ▸ hx₀_in_P),
           fun h => (mem_sdiff.mp hy2).2 (h ▸ hx₀_in_P)⟩
        omega
      · -- k = 1, |A \ {x₀}| = 4 closed under `+ d` -> impossible for odd M!
        have hk1_eq : k = 1 := by omega
        subst hk1_eq
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (A \ P).card)
        have hy1 := hBcl y hy
        have hy2 : y + 2 * d ∈ A \ P := by have := hBcl _ hy1; rwa [show y + d + d = y + 2 * d by ring] at this
        have hy3 : y + 3 * d ∈ A \ P := by have := hBcl _ hy2; rwa [show y + 2 * d + d = y + 3 * d by ring] at this
        have hy4 : y + 4 * d ∈ A \ P := by have := hBcl _ hy3; rwa [show y + 3 * d + d = y + 4 * d by ring] at this
        have h01 : y ≠ y + d := fun h => hd0 (by linear_combination -h)
        have h02 : y ≠ y + 2 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
        have h12 : y + d ≠ y + 2 * d := fun h => hd0 (by linear_combination -h)
        have h13 : y + d ≠ y + 3 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
        have h23 : y + 2 * d ≠ y + 3 * d := fun h => hd0 (by linear_combination -h)
        by_cases h03 : y = y + 3 * d
        · have h3d : (3 : ZMod M) * d = 0 := by linear_combination -h03
          have hx₀_in_P : x₀ ∈ P := mem_image.mpr ⟨0, Finset.mem_range.mpr (by decide : 0 < 1), by simp⟩
          have h8 := order3_not_subset_small_diffSet hodd A hd0 h3d hx₀A
            (mem_sdiff.mp hy).1 (mem_sdiff.mp hy1).1 (mem_sdiff.mp hy2).1
            ⟨fun h => (mem_sdiff.mp hy).2 (h ▸ hx₀_in_P),
             fun h => (mem_sdiff.mp hy1).2 (h ▸ hx₀_in_P),
             fun h => (mem_sdiff.mp hy2).2 (h ▸ hx₀_in_P)⟩
          omega
        · have hB_eq : A \ P = {y, y + d, y + 2 * d, y + 3 * d} :=
            (Finset.eq_of_subset_of_card_le
              (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl | rfl <;> assumption)
              (by simp [h01, h02, h03, h12, h13, h23, hB4])).symm
          rw [hB_eq] at hy4; simp only [mem_insert, mem_singleton] at hy4
          rcases hy4 with h | h | h | h
          · exact hd0 (eq_zero_of_three_mul_odd_cancel hodd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h)))
          · exact h03 (by linear_combination -h)
          · exact hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination h))
          · exact hd0 (by linear_combination h)
    have hx1A : x₀ + d ∈ A := by
      refine hsucc_in x₀ hx₀A fun h => hchain_closed 1 (by decide) (by decide)
        (by intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; rw [Finset.mem_range] at hi; interval_cases i; simpa)
        (by simp) (by simpa using h)
    have h01 : x₀ ≠ x₀ + d := fun h => hd0 (by linear_combination -h)
    have hx2A : x₀ + 2 * d ∈ A := by
      have hne1 : x₀ + d ≠ x_end := fun h => hchain_closed 2 (by decide) (by decide)
        (by intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; rw [mem_range] at hi; interval_cases i <;> simpa)
        (by
          have : (Finset.range 2).image (fun i : ℕ => x₀ + (i : ZMod M) * d) = {x₀, x₀ + d} := by
            ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]; constructor
            · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
            · rintro (rfl | rfl); exact ⟨0, by decide, by simp⟩; exact ⟨1, by decide, by simp⟩
          rw [this]; simp [h01])
        (by simpa using h)
      have := hsucc_in _ hx1A hne1; rwa [show x₀ + d + d = x₀ + 2 * d by ring] at this
    have h02 : x₀ ≠ x₀ + 2 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h12 : x₀ + d ≠ x₀ + 2 * d := fun h => hd0 (by linear_combination -h)
    have hx3A : x₀ + 3 * d ∈ A := by
      have hne2 : x₀ + 2 * d ≠ x_end := fun h => hchain_closed 3 (by decide) (by decide)
        (by intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; rw [mem_range] at hi; interval_cases i <;> simpa)
        (by
          have : (Finset.range 3).image (fun i : ℕ => x₀ + (i : ZMod M) * d) = {x₀, x₀ + d, x₀ + 2 * d} := by
            ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]; constructor
            · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
            · rintro (rfl | rfl | rfl)
              · exact ⟨0, by decide, by simp⟩
              · exact ⟨1, by decide, by simp⟩
              · exact ⟨2, by decide, by simp⟩
          rw [this]; simp [h01, h02, h12])
        (by simpa using h)
      have := hsucc_in _ hx2A hne2; rwa [show x₀ + 2 * d + d = x₀ + 3 * d by ring] at this
    have h03 : x₀ ≠ x₀ + 3 * d := fun h => by
      have h3d : (3 : ZMod M) * d = 0 := by linear_combination -h
      let B3 : Finset (ZMod M) := {x₀, x₀ + d, x₀ + 2 * d}
      have hB3_sub : B3 ⊆ A := fun z hz => by simp only [B3, mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption
      have hB3_c : B3.card = 3 := by simp [B3, h01, h02, h12]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by have := Finset.card_sdiff_add_card_eq_card hB3_sub; omega : 0 < (A \ B3).card)
      have hwn : w ≠ x₀ ∧ w ≠ x₀ + d ∧ w ≠ x₀ + 2 * d := by
        have := (mem_sdiff.mp hw).2; simp only [B3, mem_insert, mem_singleton, not_or] at this; exact this
      have h8 := order3_not_subset_small_diffSet hodd A hd0 h3d (mem_sdiff.mp hw).1 hx₀A hx1A hx2A hwn
      omega
    have h13 : x₀ + d ≠ x₀ + 3 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h23 : x₀ + 2 * d ≠ x₀ + 3 * d := fun h => hd0 (by linear_combination -h)
    have hx4A : x₀ + 4 * d ∈ A := by
      have hne3 : x₀ + 3 * d ≠ x_end := fun h => hchain_closed 4 (by decide) (by decide)
        (by intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; rw [mem_range] at hi; interval_cases i <;> simpa)
        (by
          have : (Finset.range 4).image (fun i : ℕ => x₀ + (i : ZMod M) * d) = {x₀, x₀ + d, x₀ + 2 * d, x₀ + 3 * d} := by
            ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]; constructor
            · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
            · rintro (rfl | rfl | rfl | rfl)
              · exact ⟨0, by decide, by simp⟩
              · exact ⟨1, by decide, by simp⟩
              · exact ⟨2, by decide, by simp⟩
              · exact ⟨3, by decide, by simp⟩
          rw [this]; simp [h01, h02, h03, h12, h13, h23])
        (by simpa using h)
      have := hsucc_in _ hx3A hne3; rwa [show x₀ + 3 * d + d = x₀ + 4 * d by ring] at this
    have h04 : x₀ ≠ x₀ + 4 * d := fun h =>
      hd0 (eq_zero_of_three_mul_odd_cancel hodd (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h)))
    have h14 : x₀ + d ≠ x₀ + 4 * d := fun h => h03 (by linear_combination h)
    have h24 : x₀ + 2 * d ≠ x₀ + 4 * d := fun h => hd0 (eq_zero_of_three_mul_odd_cancel hodd (by linear_combination -h))
    have h34 : x₀ + 3 * d ≠ x₀ + 4 * d := fun h => hd0 (by linear_combination -h)
    have hsub : (Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d) ⊆ A := by
      intro z hz; rcases mem_image.mp hz with ⟨i, hi, rfl⟩; rw [mem_range] at hi; interval_cases i <;> simpa
    have hcard : ((Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d)).card = 5 := by
      have : (Finset.range 5).image (fun i : ℕ => x₀ + (i : ZMod M) * d) = {x₀, x₀ + d, x₀ + 2 * d, x₀ + 3 * d, x₀ + 4 * d} := by
        ext z; simp only [mem_image, mem_range, mem_insert, mem_singleton]; constructor
        · rintro ⟨i, hi, rfl⟩; interval_cases i <;> simp
        · rintro (rfl | rfl | rfl | rfl | rfl)
          · exact ⟨0, by decide, by simp⟩
          · exact ⟨1, by decide, by simp⟩
          · exact ⟨2, by decide, by simp⟩
          · exact ⟨3, by decide, by simp⟩
          · exact ⟨4, by decide, by simp⟩
      rw [this]; simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
    exact finish_ap x₀ (Finset.eq_of_subset_of_card_le hsub (by omega)).symm

private lemma card_badA4_le {M : ℕ} [NeZero M] (hodd : Odd M) (h5 : 5 ∣ M) :
    ((univ.powersetCard 4).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 6)).card ≤ M := by
  let coset (c : ℕ) : Finset (ZMod M) := (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))
  have hsub : (univ.powersetCard 4).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 6) ⊆
      (Finset.range (M / 5)).biUnion (fun c => (coset c).powersetCard 4) := by
    intro A hA
    have hAc : A.card = 4 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    obtain ⟨_, c, hc, hAs⟩ := small_diffSet_card_4 hodd A hAc (mem_filter.mp hA).2
    exact mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩
  calc _ ≤ ∑ c ∈ range (M / 5), ((coset c).powersetCard 4).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    _ ≤ ∑ _c ∈ range (M / 5), 5 := Finset.sum_le_sum fun c _ => by
          rw [Finset.card_powersetCard]
          have hc : (coset c).card ≤ 5 := (Finset.card_image_le).trans (by simp)
          exact (Nat.choose_le_choose 4 hc).trans (by decide)
    _ = (M / 5) * 5 := by simp
    _ = M := Nat.div_mul_cancel h5

private lemma card_badA5_le {M : ℕ} [NeZero M] (hodd : Odd M) (_h5 : 5 ∣ M) :
    ((univ.powersetCard 5).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 8)).card ≤
    M / 5 + if 7 ∣ M then (M / 7) * 21 else 0 := by
  let coset5 (c : ℕ) : Finset (ZMod M) := (Finset.range 5).image (fun j : ℕ => ((c + j * (M / 5) : ℕ) : ZMod M))
  let coset7 (c : ℕ) : Finset (ZMod M) := (Finset.range 7).image (fun j : ℕ => ((c + j * (M / 7) : ℕ) : ZMod M))
  let S5 := (Finset.range (M / 5)).biUnion (fun c => (coset5 c).powersetCard 5)
  let S7 := if 7 ∣ M then (Finset.range (M / 7)).biUnion (fun c => (coset7 c).powersetCard 5) else ∅
  have hsub : (univ.powersetCard 5).filter (fun A : Finset (ZMod M) => (diffSet M A).card < 8) ⊆
      S5 ∪ S7 := by
    intro A hA
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_filter.mp hA).1).2
    rcases small_diffSet_card_5 hodd A hAc (mem_filter.mp hA).2 with ⟨_, c, hc, hAs⟩ | ⟨h7, c, hc, hAs⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩)
    · exact mem_union_right _ (by simp only [S7, h7, ↓reduceIte]; exact mem_biUnion.mpr ⟨c, mem_range.mpr hc, mem_powersetCard.mpr ⟨hAs, hAc⟩⟩)
  have hS5_le : S5.card ≤ M / 5 := by
    calc S5.card ≤ ∑ c ∈ range (M / 5), ((coset5 c).powersetCard 5).card := Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ range (M / 5), 1 := Finset.sum_le_sum fun c _ => by
            rw [Finset.card_powersetCard]
            have hc : (coset5 c).card ≤ 5 := (Finset.card_image_le).trans (by simp)
            exact (Nat.choose_le_choose 5 hc).trans (by decide)
      _ = M / 5 := by simp
  have hS7_le : S7.card ≤ if 7 ∣ M then (M / 7) * 21 else 0 := by
    by_cases h7 : 7 ∣ M
    · simp only [S7, h7, ↓reduceIte]
      calc _ ≤ ∑ c ∈ range (M / 7), ((coset7 c).powersetCard 5).card := Finset.card_biUnion_le
        _ ≤ ∑ _c ∈ range (M / 7), 21 := Finset.sum_le_sum fun c _ => by
              rw [Finset.card_powersetCard]
              have hc : (coset7 c).card ≤ 7 := (Finset.card_image_le).trans (by simp)
              exact (Nat.choose_le_choose 5 hc).trans (by decide)
        _ = (M / 7) * 21 := by simp
    · simp [S7, h7]
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans (add_le_add hS5_le hS7_le)

/-! ### Section 4: Pure-Kernel Rational Occupancy & Exact `C(3m, m)` Checkers -/

/-- Pure `Nat` ceiling bound on `occF (balProfile 5 d) d (tNum / tDen)` with denominator `D`. -/
def occFCeilNumBal5 (d tNum tDen D : ℕ) : ℕ :=
  let s := balProfile 5 d
  if tNum = 0 then D
  else
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let p4 := tDen + s ⟨4, by decide⟩ * tNum
    let Qden := tDen ^ 5
    let Qnum := p0 * p1 * p2 * p3 * p4
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 * p4 + s ⟨1, by decide⟩ * p0 * p2 * p3 * p4 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 * p4 + s ⟨3, by decide⟩ * p0 * p1 * p2 * p4 + s ⟨4, by decide⟩ * p0 * p1 * p2 * p3)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    (D * gDen + gNum - 1) / gNum

/-- Pure `Nat` ceiling bound on `occF (balProfile 4 d) d (tNum / tDen)` with denominator `D`. -/
def occFCeilNumBal4 (d tNum tDen D : ℕ) : ℕ :=
  let s := balProfile 4 d
  if tNum = 0 then D
  else
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let Qden := tDen ^ 4
    let Qnum := p0 * p1 * p2 * p3
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 + s ⟨1, by decide⟩ * p0 * p2 * p3 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 + s ⟨3, by decide⟩ * p0 * p1 * p2)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    (D * gDen + gNum - 1) / gNum

private lemma occF_bal5_le_ceil {d tNum tDen D : ℕ} (hd : 1 ≤ d) (htd : 1 ≤ tDen) (hD : 1 ≤ D) :
    occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) ≤
    (occFCeilNumBal5 d tNum tDen D : ℝ) / (D : ℝ) := by
  have htD_pos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases h0 : tNum = 0
  · subst h0; simp [occFCeilNumBal5, occF, hD_pos.ne']
  · have ht_ne : (tNum : ℝ) / (tDen : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) htD_pos).ne'
    let s := balProfile 5 d
    have hs0_pos : 0 < s ⟨0, by decide⟩ := balProfile_pos (by decide) hd
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let p4 := tDen + s ⟨4, by decide⟩ * tNum
    let Qden := tDen ^ 5
    let Qnum := p0 * p1 * p2 * p3 * p4
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 * p4 + s ⟨1, by decide⟩ * p0 * p2 * p3 * p4 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 * p4 + s ⟨3, by decide⟩ * p0 * p1 * p2 * p4 + s ⟨4, by decide⟩ * p0 * p1 * p2 * p3)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    have hQden_le : Qden ≤ Qnum := by
      calc tDen ^ 5 = tDen * tDen * tDen * tDen * tDen := by ring
        _ ≤ p0 * p1 * p2 * p3 * p4 := by gcongr <;> exact Nat.le_add_right _ _
    have hLnum_pos : 0 < Lnum := by
      have hp1 : 0 < p1 := by omega
      have hp2 : 0 < p2 := by omega
      have hp3 : 0 < p3 := by omega
      have hp4 : 0 < p4 := by omega
      have : 0 < s ⟨0, by decide⟩ * p1 * p2 * p3 * p4 := by positivity
      positivity
    have hgNum_pos : 0 < gNum := by positivity
    have hQ_eq : occQ (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Qnum : ℝ) / (Qden : ℝ) := by
      unfold occQ; rw [Fin.prod_univ_five]
      have hfac : ∀ i : Fin 5, 1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) =
          ((tDen + s i * tNum : ℕ) : ℝ) / (tDen : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]; simp only [Qnum, Qden, p0, p1, p2, p3, p4]; push_cast; field_simp [htD_pos.ne']
    have hL_eq : occL (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Lnum : ℝ) / (Qnum : ℝ) := by
      unfold occL; rw [Fin.sum_univ_five]
      have hfac : ∀ i : Fin 5, (s i : ℝ) / (1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ))) =
          ((s i * tDen : ℕ) : ℝ) / ((tDen + s i * tNum : ℕ) : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      have hp_pos : ∀ i : Fin 5, (0 : ℝ) < ((tDen + s i * tNum : ℕ) : ℝ) := fun i => Nat.cast_pos.mpr (by omega)
      simp only [Lnum, Qnum, p0, p1, p2, p3, p4]; push_cast
      field_simp [(hp_pos 0).ne', (hp_pos 1).ne', (hp_pos 2).ne', (hp_pos 3).ne', (hp_pos 4).ne']
    have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) =
        (gDen : ℝ) / (gNum : ℝ) := by
      simp only [occF, ht_ne, ↓reduceIte, hQ_eq, hL_eq]
      have hQnum_p : (0 : ℝ) < (Qnum : ℝ) := Nat.cast_pos.mpr (by have : 0 < Qden := pow_pos htd 5; omega)
      have hQden_p : (0 : ℝ) < (Qden : ℝ) := Nat.cast_pos.mpr (pow_pos htd 5)
      have hLnum_p : (0 : ℝ) < (Lnum : ℝ) := Nat.cast_pos.mpr hLnum_pos
      have hgNum_p : (0 : ℝ) < (gNum : ℝ) := Nat.cast_pos.mpr hgNum_pos
      have hsub_cast : ((Qnum - Qden : ℕ) : ℝ) = (Qnum : ℝ) - (Qden : ℝ) := Nat.cast_sub hQden_le
      simp only [gDen, gNum, Nat.cast_add, Nat.cast_mul, hsub_cast]
      field_simp [hQnum_p.ne', hQden_p.ne', hLnum_p.ne', htD_pos.ne', hgNum_p.ne']
    rw [show balProfile 5 d = s from rfl, hoccF_eq]
    have hceil : D * gDen ≤ ((D * gDen + gNum - 1) / gNum) * gNum := by
      have hdm := Nat.div_add_mod (D * gDen + gNum - 1) gNum
      have hmod := Nat.mod_lt (D * gDen + gNum - 1) hgNum_pos
      have := mul_comm ((D * gDen + gNum - 1) / gNum) gNum
      omega
    have hceil_r : (D : ℝ) * (gDen : ℝ) ≤ ((occFCeilNumBal5 d tNum tDen D : ℕ) : ℝ) * (gNum : ℝ) := by
      simp only [occFCeilNumBal5, h0, ↓reduceIte]; exact_mod_cast hceil
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hgNum_pos) hD_pos]; linarith

private lemma occF_bal4_le_ceil {d tNum tDen D : ℕ} (hd : 1 ≤ d) (htd : 1 ≤ tDen) (hD : 1 ≤ D) :
    occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) ≤
    (occFCeilNumBal4 d tNum tDen D : ℝ) / (D : ℝ) := by
  have htD_pos : (0 : ℝ) < (tDen : ℝ) := Nat.cast_pos.mpr htd
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  by_cases h0 : tNum = 0
  · subst h0; simp [occFCeilNumBal4, occF, hD_pos.ne']
  · have ht_ne : (tNum : ℝ) / (tDen : ℝ) ≠ 0 := (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) htD_pos).ne'
    let s := balProfile 4 d
    have hs0_pos : 0 < s ⟨0, by decide⟩ := balProfile_pos (by decide) hd
    let p0 := tDen + s ⟨0, by decide⟩ * tNum
    let p1 := tDen + s ⟨1, by decide⟩ * tNum
    let p2 := tDen + s ⟨2, by decide⟩ * tNum
    let p3 := tDen + s ⟨3, by decide⟩ * tNum
    let Qden := tDen ^ 4
    let Qnum := p0 * p1 * p2 * p3
    let Lnum := tDen * (s ⟨0, by decide⟩ * p1 * p2 * p3 + s ⟨1, by decide⟩ * p0 * p2 * p3 +
      s ⟨2, by decide⟩ * p0 * p1 * p3 + s ⟨3, by decide⟩ * p0 * p1 * p2)
    let gDen := Lnum * tDen
    let gNum := d * (Qnum - Qden) * tDen + (tDen + tNum) * Lnum
    have hQden_le : Qden ≤ Qnum := by
      calc tDen ^ 4 = tDen * tDen * tDen * tDen := by ring
        _ ≤ p0 * p1 * p2 * p3 := by gcongr <;> exact Nat.le_add_right _ _
    have hLnum_pos : 0 < Lnum := by
      have hp1 : 0 < p1 := by omega
      have hp2 : 0 < p2 := by omega
      have hp3 : 0 < p3 := by omega
      have : 0 < s ⟨0, by decide⟩ * p1 * p2 * p3 := by positivity
      positivity
    have hgNum_pos : 0 < gNum := by positivity
    have hQ_eq : occQ (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Qnum : ℝ) / (Qden : ℝ) := by
      unfold occQ; rw [Fin.prod_univ_four]
      have hfac : ∀ i : Fin 4, 1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ)) =
          ((tDen + s i * tNum : ℕ) : ℝ) / (tDen : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]; simp only [Qnum, Qden, p0, p1, p2, p3]; push_cast; field_simp [htD_pos.ne']
    have hL_eq : occL (fun i => (s i : ℝ)) ((tNum : ℝ) / (tDen : ℝ)) = (Lnum : ℝ) / (Qnum : ℝ) := by
      unfold occL; rw [Fin.sum_univ_four]
      have hfac : ∀ i : Fin 4, (s i : ℝ) / (1 + (s i : ℝ) * ((tNum : ℝ) / (tDen : ℝ))) =
          ((s i * tDen : ℕ) : ℝ) / ((tDen + s i * tNum : ℕ) : ℝ) := fun i => by push_cast; field_simp [htD_pos.ne']
      simp_rw [hfac]
      have hp_pos : ∀ i : Fin 4, (0 : ℝ) < ((tDen + s i * tNum : ℕ) : ℝ) := fun i => Nat.cast_pos.mpr (by omega)
      simp only [Lnum, Qnum, p0, p1, p2, p3]; push_cast
      field_simp [(hp_pos 0).ne', (hp_pos 1).ne', (hp_pos 2).ne', (hp_pos 3).ne']
    have hoccF_eq : occF (fun i => (s i : ℝ)) (d : ℝ) ((tNum : ℝ) / (tDen : ℝ)) =
        (gDen : ℝ) / (gNum : ℝ) := by
      simp only [occF, ht_ne, ↓reduceIte, hQ_eq, hL_eq]
      have hQnum_p : (0 : ℝ) < (Qnum : ℝ) := Nat.cast_pos.mpr (by have : 0 < Qden := pow_pos htd 4; omega)
      have hQden_p : (0 : ℝ) < (Qden : ℝ) := Nat.cast_pos.mpr (pow_pos htd 4)
      have hLnum_p : (0 : ℝ) < (Lnum : ℝ) := Nat.cast_pos.mpr hLnum_pos
      have hgNum_p : (0 : ℝ) < (gNum : ℝ) := Nat.cast_pos.mpr hgNum_pos
      have hsub_cast : ((Qnum - Qden : ℕ) : ℝ) = (Qnum : ℝ) - (Qden : ℝ) := Nat.cast_sub hQden_le
      simp only [gDen, gNum, Nat.cast_add, Nat.cast_mul, hsub_cast]
      field_simp [hQnum_p.ne', hQden_p.ne', hLnum_p.ne', htD_pos.ne', hgNum_p.ne']
    rw [show balProfile 4 d = s from rfl, hoccF_eq]
    have hceil : D * gDen ≤ ((D * gDen + gNum - 1) / gNum) * gNum := by
      have hdm := Nat.div_add_mod (D * gDen + gNum - 1) gNum
      have hmod := Nat.mod_lt (D * gDen + gNum - 1) hgNum_pos
      have := mul_comm ((D * gDen + gNum - 1) / gNum) gNum
      omega
    have hceil_r : (D : ℝ) * (gDen : ℝ) ≤ ((occFCeilNumBal4 d tNum tDen D : ℕ) : ℝ) * (gNum : ℝ) := by
      simp only [occFCeilNumBal4, h0, ↓reduceIte]; exact_mod_cast hceil
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr hgNum_pos) hD_pos]; linarith

/-- Pure-kernel `Bool` checker for `exp(15 * left_riemann(bal5(d), 3/25, steps)) ≤ 3633/1000`. -/
def checkPolyOcc5 (d steps : ℕ) : Bool :=
  let D : ℕ := 1000000
  let acc : ℕ := (Finset.range steps).sum (fun j => occFCeilNumBal5 d (j * 3) (steps * 25) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (3 : ℚ) / ((D : ℚ) * (steps : ℚ) * (25 : ℚ))
  decide (uQ ≤ 2 ∧ expHalfUpperQ uQ 10 ≤ (3633 : ℚ) / 1000)

/-- Pure-kernel `Bool` checker for `exp(15 * left_riemann(bal4(d), 3/25, steps)) ≤ 3873/1000`. -/
def checkPolyOcc4 (d steps : ℕ) : Bool :=
  let D : ℕ := 1000000
  let acc : ℕ := (Finset.range steps).sum (fun j => occFCeilNumBal4 d (j * 3) (steps * 25) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (3 : ℚ) / ((D : ℚ) * (steps : ℚ) * (25 : ℚ))
  decide (uQ ≤ 2 ∧ expHalfUpperQ uQ 10 ≤ (3873 : ℚ) / 1000)

private lemma poly_occ5_check :
    checkPolyOcc5 8 40 = true ∧ checkPolyOcc5 9 20 = true ∧ checkPolyOcc5 10 20 = true ∧
    checkPolyOcc5 11 15 = true ∧ checkPolyOcc5 12 15 = true ∧ checkPolyOcc5 13 10 = true ∧
    checkPolyOcc5 14 10 = true ∧ checkPolyOcc5 15 10 = true ∧ checkPolyOcc5 16 10 = true ∧
    checkPolyOcc5 17 10 = true ∧ checkPolyOcc5 18 10 = true ∧ checkPolyOcc5 19 10 = true ∧
    checkPolyOcc5 20 10 = true := by
  decide +kernel

private lemma poly_occ4_check :
    checkPolyOcc4 6 40 = true ∧ checkPolyOcc4 7 20 = true ∧ checkPolyOcc4 8 15 = true ∧
    checkPolyOcc4 9 10 = true ∧ checkPolyOcc4 10 10 = true ∧ checkPolyOcc4 11 10 = true ∧
    checkPolyOcc4 12 10 = true := by
  decide +kernel

private lemma card_indep_bal5_nat {b k : ℕ} [NeZero (15 * b)] (_hb : 1 ≤ b) (A : Finset (ZMod (15 * b)))
    (hA : A.card = 5) (hd : 8 ≤ (diffSet (15 * b) A).card) :
    ((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card * (3 ^ k * 1000 ^ b) ≤
    25 ^ k * 3633 ^ b := by
  set d := (diffSet (15 * b) A).card with hd_def
  have hd_hi : d ≤ 20 := (card_diffSet_le_mul A).trans (by rw [hA])
  have hck : ∃ steps : ℕ, 1 ≤ steps ∧ checkPolyOcc5 d steps = true := by
    rcases poly_occ5_check with ⟨h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
    interval_cases d
    · exact ⟨40, by decide, h8⟩
    · exact ⟨20, by decide, h9⟩
    · exact ⟨20, by decide, h10⟩
    · exact ⟨15, by decide, h11⟩
    · exact ⟨15, by decide, h12⟩
    · exact ⟨10, by decide, h13⟩
    · exact ⟨10, by decide, h14⟩
    · exact ⟨10, by decide, h15⟩
    · exact ⟨10, by decide, h16⟩
    · exact ⟨10, by decide, h17⟩
    · exact ⟨10, by decide, h18⟩
    · exact ⟨10, by decide, h19⟩
    · exact ⟨10, by decide, h20⟩
  rcases hck with ⟨steps, hsteps, hchk⟩
  unfold checkPolyOcc5 at hchk; simp only [decide_eq_true_eq] at hchk
  let D : ℕ := 1000000
  let lam : ℝ := (3 : ℝ) / 25
  let h : ℝ := lam / (steps : ℝ)
  let acc : ℕ := (Finset.range steps).sum (fun j => occFCeilNumBal5 d (j * 3) (steps * 25) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (3 : ℚ) / ((D : ℚ) * (steps : ℚ) * (25 : ℚ))
  have hs_pos : (0 : ℝ) < (steps : ℝ) := Nat.cast_pos.mpr hsteps
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hsum_le : ∑ j ∈ range steps, occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (acc : ℝ) / (D : ℝ) := by
    calc _ ≤ ∑ j ∈ range steps, (occFCeilNumBal5 d (j * 3) (steps * 25) D : ℝ) / (D : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have harg : (j : ℝ) * h = ((j * 3 : ℕ) : ℝ) / ((steps * 25 : ℕ) : ℝ) := by
              simp only [h, lam, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hs_pos.ne']
            rw [harg]; exact occF_bal5_le_ceil (by omega) (Nat.mul_pos hsteps (by decide)) (by norm_num [D])
      _ = (acc : ℝ) / (D : ℝ) := by rw [sum_div_eq']; congr 1; simp [acc]
  have harg_le : (15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (uQ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (15 : ℝ) * h)
    refine this.trans_eq ?_
    simp only [uQ, h, lam]; push_cast; field_simp [hD_pos.ne', hs_pos.ne']
  have hexp1 : Real.exp ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) ≤
      (3633 : ℝ) / 1000 := by
    refine (Real.exp_le_exp.mpr harg_le).trans ?_
    refine (real_exp_le_expHalfUpperQ (by positivity) hchk.1 (n := 10) (by decide)).trans ?_
    have h2 : ((expHalfUpperQ uQ 10 : ℚ) : ℝ) ≤ (((3633 : ℚ) / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hchk.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h2
  have hI := polyConflictGraph_indepPoly_le A (by decide) hA (by omega) (by positivity : 0 < lam) hsteps
  have hM_eq : ((15 * b : ℕ) : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) =
      (b : ℝ) * ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 5 d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) := by
    push_cast; ring
  have hpow : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) * lam ^ k ≤
      ((3633 : ℝ) / 1000) ^ b := by
    refine (card_indepSets_mul_pow_le _ k (by positivity : 0 < lam)).trans (hI.trans ?_)
    rw [show lam / (steps : ℝ) = h from rfl, hM_eq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 b
  have hclear : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) *
      ((3 : ℝ) ^ k * (1000 : ℝ) ^ b) ≤ (25 : ℝ) ^ k * (3633 : ℝ) ^ b := by
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (25 : ℝ) ^ k * (1000 : ℝ) ^ b)
    have hL : lam ^ k * ((25 : ℝ) ^ k * (1000 : ℝ) ^ b) = (3 : ℝ) ^ k * (1000 : ℝ) ^ b := by
      simp only [lam, div_pow]; field_simp
    have hR : ((3633 : ℝ) / 1000) ^ b * ((25 : ℝ) ^ k * (1000 : ℝ) ^ b) = (25 : ℝ) ^ k * (3633 : ℝ) ^ b := by
      simp only [div_pow]; field_simp
    rw [mul_assoc, hL, hR] at hmul; exact hmul
  exact_mod_cast hclear

private lemma card_indep_bal4_nat {b k : ℕ} [NeZero (15 * b)] (_hb : 1 ≤ b) (A : Finset (ZMod (15 * b)))
    (hA : A.card = 4) (hd : 6 ≤ (diffSet (15 * b) A).card) :
    ((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card * (3 ^ k * 1000 ^ b) ≤
    25 ^ k * 3873 ^ b := by
  set d := (diffSet (15 * b) A).card with hd_def
  have hd_hi : d ≤ 12 := (card_diffSet_le_mul A).trans (by rw [hA])
  have hck : ∃ steps : ℕ, 1 ≤ steps ∧ checkPolyOcc4 d steps = true := by
    rcases poly_occ4_check with ⟨h6, h7, h8, h9, h10, h11, h12⟩
    interval_cases d
    · exact ⟨40, by decide, h6⟩
    · exact ⟨20, by decide, h7⟩
    · exact ⟨15, by decide, h8⟩
    · exact ⟨10, by decide, h9⟩
    · exact ⟨10, by decide, h10⟩
    · exact ⟨10, by decide, h11⟩
    · exact ⟨10, by decide, h12⟩
  rcases hck with ⟨steps, hsteps, hchk⟩
  unfold checkPolyOcc4 at hchk; simp only [decide_eq_true_eq] at hchk
  let D : ℕ := 1000000
  let lam : ℝ := (3 : ℝ) / 25
  let h : ℝ := lam / (steps : ℝ)
  let acc : ℕ := (Finset.range steps).sum (fun j => occFCeilNumBal4 d (j * 3) (steps * 25) D)
  let uQ : ℚ := (15 : ℚ) * (acc : ℚ) * (3 : ℚ) / ((D : ℚ) * (steps : ℚ) * (25 : ℚ))
  have hs_pos : (0 : ℝ) < (steps : ℝ) := Nat.cast_pos.mpr hsteps
  have hD_pos : (0 : ℝ) < (D : ℝ) := by norm_num [D]
  have hsum_le : ∑ j ∈ range steps, occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (acc : ℝ) / (D : ℝ) := by
    calc _ ≤ ∑ j ∈ range steps, (occFCeilNumBal4 d (j * 3) (steps * 25) D : ℝ) / (D : ℝ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have harg : (j : ℝ) * h = ((j * 3 : ℕ) : ℝ) / ((steps * 25 : ℕ) : ℝ) := by
              simp only [h, lam, Nat.cast_mul, Nat.cast_ofNat]; field_simp [hs_pos.ne']
            rw [harg]; exact occF_bal4_le_ceil (by omega) (Nat.mul_pos hsteps (by decide)) (by norm_num [D])
      _ = (acc : ℝ) / (D : ℝ) := by rw [sum_div_eq']; congr 1; simp [acc]
  have harg_le : (15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) ≤
      (uQ : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (15 : ℝ) * h)
    refine this.trans_eq ?_
    simp only [uQ, h, lam]; push_cast; field_simp [hD_pos.ne', hs_pos.ne']
  have hexp1 : Real.exp ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) ≤
      (3873 : ℝ) / 1000 := by
    refine (Real.exp_le_exp.mpr harg_le).trans ?_
    refine (real_exp_le_expHalfUpperQ (by positivity) hchk.1 (n := 10) (by decide)).trans ?_
    have h2 : ((expHalfUpperQ uQ 10 : ℚ) : ℝ) ≤ (((3873 : ℚ) / 1000 : ℚ) : ℝ) := Rat.cast_le.mpr hchk.2
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h2
  have hI := polyConflictGraph_indepPoly_le A (by decide) hA (by omega) (by positivity : 0 < lam) hsteps
  have hM_eq : ((15 * b : ℕ) : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((j : ℝ) * h) =
      (b : ℝ) * ((15 : ℝ) * h * ∑ j ∈ range steps, occF (fun i => (balProfile 4 d i : ℝ)) (d : ℝ) ((j : ℝ) * h)) := by
    push_cast; ring
  have hpow : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) * lam ^ k ≤
      ((3873 : ℝ) / 1000) ^ b := by
    refine (card_indepSets_mul_pow_le _ k (by positivity : 0 < lam)).trans (hI.trans ?_)
    rw [show lam / (steps : ℝ) = h from rfl, hM_eq, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hexp1 b
  have hclear : (((indepSets (polyConflictGraph (15 * b) A)).filter (fun I => I.card = k)).card : ℝ) *
      ((3 : ℝ) ^ k * (1000 : ℝ) ^ b) ≤ (25 : ℝ) ^ k * (3873 : ℝ) ^ b := by
    have hmul := mul_le_mul_of_nonneg_right hpow (by positivity : (0 : ℝ) ≤ (25 : ℝ) ^ k * (1000 : ℝ) ^ b)
    have hL : lam ^ k * ((25 : ℝ) ^ k * (1000 : ℝ) ^ b) = (3 : ℝ) ^ k * (1000 : ℝ) ^ b := by
      simp only [lam, div_pow]; field_simp
    have hR : ((3873 : ℝ) / 1000) ^ b * ((25 : ℝ) ^ k * (1000 : ℝ) ^ b) = (25 : ℝ) ^ k * (3873 : ℝ) ^ b := by
      simp only [div_pow]; field_simp
    rw [mul_assoc, hL, hR] at hmul; exact hmul
  exact_mod_cast hclear

/-- Exact numerator/denominator recursion for `C(3m, m) = choose3mNum m / choose3mDen m`. -/
def choose3mNum : ℕ → ℕ
  | 0 => 1
  | m + 1 => choose3mNum m * (3 * (3 * m + 2) * (3 * m + 1))

def choose3mDen : ℕ → ℕ
  | 0 => 1
  | m + 1 => choose3mDen m * (2 * (m + 1) * (2 * m + 1))

private lemma choose3m_exact (m : ℕ) : (3 * m).choose m * choose3mDen m = choose3mNum m := by
  induction m with
  | zero => simp [choose3mNum, choose3mDen]
  | succ m ih =>
    have hd_pos : 0 < 2 * (m + 1) * (2 * m + 1) := by positivity
    calc (3 * (m + 1)).choose (m + 1) * (choose3mDen m * (2 * (m + 1) * (2 * m + 1)))
        = ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) * choose3mDen m := by ring
      _ = ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) * choose3mDen m := by
            rw [choose_3m_step_eq m]
      _ = ((3 * m).choose m * choose3mDen m) * (3 * (3 * m + 2) * (3 * m + 1)) := by ring
      _ = choose3mNum m * (3 * (3 * m + 2) * (3 * m + 1)) := by rw [ih]

/-- Exact cleared-denominator `ℕ` checker for the Polygon CC-Occupancy union bound on `K_{5,b}`. -/
def pairBoundQ (b k : ℕ) : ℚ :=
  let M : ℕ := 15 * b
  let bad5 : ℕ := 3 * b + if 7 ∣ M then (M / 7) * 21 else 0
  let bad4 : ℕ := M
  let E5 : ℚ := (3633 : ℚ) / 1000
  let E4 : ℚ := (3873 : ℚ) / 1000
  let g1 : ℚ := (M.choose 5 : ℚ) * ((25 : ℚ) / 3) ^ k * E5 ^ b
  let b1 : ℚ := (bad5 : ℚ) * (M : ℚ) ^ k / (k.factorial : ℚ)
  let g2 : ℚ := (M.choose 4 : ℚ) * ((25 : ℚ) / 3) ^ k * E4 ^ b
  let b2 : ℚ := (bad4 : ℚ) * (M : ℚ) ^ k / (k.factorial : ℚ)
  let g3 : ℚ := (M.choose 5 : ℚ) * ((25 : ℚ) / 3) ^ (k - 1) * E5 ^ b
  let b3 : ℚ := (bad5 : ℚ) * (M : ℚ) ^ (k - 1) / ((k - 1).factorial : ℚ)
  g1 + b1 + g2 + b2 + g3 + b3

def checkK5bPolyExact (b : ℕ) : Bool :=
  let m : ℕ := 5 * b
  let lhs : ℚ := pairBoundQ b b * (3 : ℚ) ^ m + 5 * pairBoundQ b (b - 1) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1)
  let rhs : ℚ := (choose3mNum m : ℚ) / (choose3mDen m : ℚ)
  decide (lhs < rhs)

private lemma K5b_poly_check_59 : checkK5bPolyExact 59 = true := by decide +kernel
private lemma K5b_poly_check_61 : checkK5bPolyExact 61 = true := by decide +kernel
private lemma K5b_poly_check_63 : checkK5bPolyExact 63 = true := by decide +kernel
private lemma K5b_poly_check_65 : checkK5bPolyExact 65 = true := by decide +kernel

/-! ### Section 5: `IdistFac` → Independent-Set Bridge & Headline Theorems -/

private lemma polyFacIdx_eq_iff_zmod {M : ℕ} [NeZero M] (hM : 1 ≤ M) (hodd : M % 2 = 1)
    {u₁ u₂ v₁ v₂ : Fin (M + 1)} (hu₁ : u₁.val < M) (hu₂ : u₂.val < M)
    (hv₁ : v₁.val < M) (hv₂ : v₂.val < M) :
    polyFacIdx M hM u₁ v₁ = polyFacIdx M hM u₂ v₂ ↔
    (u₁.val : ZMod M) + (v₁.val : ZMod M) = (u₂.val : ZMod M) + (v₂.val : ZMod M) := by
  have h1 : (polyFacIdx M hM u₁ v₁).val = ((u₁.val + v₁.val) * ((M + 1) / 2)) % M := by
    unfold polyFacIdx; simp [Nat.ne_of_lt hu₁, Nat.ne_of_lt hv₁]
  have h2 : (polyFacIdx M hM u₂ v₂).val = ((u₂.val + v₂.val) * ((M + 1) / 2)) % M := by
    unfold polyFacIdx; simp [Nat.ne_of_lt hu₂, Nat.ne_of_lt hv₂]
  have h2inv : (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M) = 1 := by
    have : 2 * ((M + 1) / 2) = M + 1 := by omega
    rw [show (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M) = ((2 * ((M + 1) / 2) : ℕ) : ZMod M) by push_cast; ring, this]
    push_cast; simp
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [h1, h2] at hv
    have hz : (((u₁.val + v₁.val) * ((M + 1) / 2) : ℕ) : ZMod M) =
        (((u₂.val + v₂.val) * ((M + 1) / 2) : ℕ) : ZMod M) := by
      apply ZMod.val_injective M
      rw [ZMod.val_natCast, ZMod.val_natCast]
      exact hv
    push_cast at hz
    have hm := congrArg (fun x => (2 : ZMod M) * x) hz
    have hL : (2 : ZMod M) * (((u₁.val : ZMod M) + (v₁.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)) =
        (u₁.val : ZMod M) + (v₁.val : ZMod M) := by
      calc _ = ((u₁.val : ZMod M) + (v₁.val : ZMod M)) * ((2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)) := by ring
        _ = _ := by rw [h2inv, mul_one]
    have hR : (2 : ZMod M) * (((u₂.val : ZMod M) + (v₂.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)) =
        (u₂.val : ZMod M) + (v₂.val : ZMod M) := by
      calc _ = ((u₂.val : ZMod M) + (v₂.val : ZMod M)) * ((2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)) := by ring
        _ = _ := by rw [h2inv, mul_one]
    rw [← hL, ← hR, hm]
  · intro hz
    apply Fin.ext; rw [h1, h2]
    have hm : ((u₁.val : ZMod M) + (v₁.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) =
        ((u₂.val : ZMod M) + (v₂.val : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) := by rw [hz]
    have hv := congrArg ZMod.val hm
    have hc : ∀ (x y : ℕ), (((x : ZMod M) + (y : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M)).val =
        ((x + y) * ((M + 1) / 2)) % M := fun x y => by
      rw [show ((x : ZMod M) + (y : ZMod M)) * (((M + 1) / 2 : ℕ) : ZMod M) =
        (((x + y) * ((M + 1) / 2) : ℕ) : ZMod M) by push_cast; ring, ZMod.val_natCast]
    rwa [hc, hc] at hv

/-- Pairs `(A, B)` of disjoint subsets of `Fin (M + 1)` (`|A| = 5, |B| = k`) with all cross-edges
receiving distinct polygon 1-factor indices. -/
def validBipartitePairs (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    Finset (Finset (Fin (M + 1)) × Finset (Fin (M + 1))) :=
  ((univ.powersetCard 5) ×ˢ (univ.powersetCard k)).filter fun p =>
    Disjoint p.1 p.2 ∧
    ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2,
      polyFacIdx M hM u₁ v₁ = polyFacIdx M hM u₂ v₂ → u₁ = u₂ ∧ v₁ = v₂

private lemma card_zmod_pairs_le {b k a_eff badCount E_num : ℕ} [NeZero (15 * b)] (hb : 1 ≤ b)
    (hbad : ((univ.powersetCard a_eff).filter (fun A₀ : Finset (ZMod (15 * b)) => (diffSet (15 * b) A₀).card < 2 * (a_eff - 1))).card ≤ badCount)
    (hgood : ∀ A₀ : Finset (ZMod (15 * b)), A₀.card = a_eff → 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card →
      ((indepSets (polyConflictGraph (15 * b) A₀)).filter (fun I => I.card = k)).card * (3 ^ k * 1000 ^ b) ≤ 25 ^ k * E_num ^ b) :
    ((((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k)).filter
      fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
        ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂).card : ℚ) ≤
    ((15 * b).choose a_eff : ℚ) * ((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b +
    (badCount : ℚ) * ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
  have : NeZero (15 * b) := ⟨by omega⟩
  let P := ((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k)).filter
    fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
      ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂
  let fib (A₀ : Finset (ZMod (15 * b))) := P.filter (fun p => p.1 = A₀)
  have hsum : P.card = ∑ A₀ ∈ univ.powersetCard a_eff, (fib A₀).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext p; simp only [mem_biUnion, fib, mem_filter, mem_powersetCard]
      constructor
      · intro hp; exact ⟨p.1, (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hp).1).1), hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    · intro A₁ _ A₂ _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hgood_fib : ∀ A₀ ∈ univ.powersetCard a_eff, 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card →
      ((fib A₀).card : ℚ) ≤ ((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b := by
    intro A₀ hA₀ hd
    have hAc : A₀.card = a_eff := (mem_powersetCard.mp hA₀).2
    have hcard_le : (fib A₀).card ≤ ((indepSets (polyConflictGraph (15 * b) A₀)).filter (fun I => I.card = k)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro p hp
        rcases mem_filter.mp hp with ⟨hpP, hp1⟩
        rcases mem_filter.mp hpP with ⟨hprod, hdist⟩
        have hBc : p.2.card = k := (mem_powersetCard.mp (mem_product.mp hprod).2).2
        refine mem_filter.mpr ⟨(mem_indepSets_iff').mpr ?_, hBc⟩
        intro v₁ hv₁ v₂ hv₂ hadj
        rcases hadj with ⟨hvne, hdiff⟩
        rcases mem_image.mp hdiff with ⟨⟨u₂, u₁⟩, hu, hsub⟩
        rcases mem_filter.mp hu with ⟨huprod, hune⟩
        rcases mem_product.mp huprod with ⟨hu₂, hu₁⟩
        have heq_sum : u₁ + v₁ = u₂ + v₂ := by linear_combination -hsub
        have := hdist u₁ (hp1 ▸ hu₁) v₁ hv₁ u₂ (hp1 ▸ hu₂) v₂ hv₂ heq_sum
        exact hvne this.2
      · intro p₁ hp₁ p₂ hp₂ heq
        exact Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) heq
    have hnat := (Nat.mul_le_mul_right (3 ^ k * 1000 ^ b) hcard_le).trans (hgood A₀ hAc hd)
    have hq : ((fib A₀).card : ℚ) * ((3 : ℚ) ^ k * (1000 : ℚ) ^ b) ≤ (25 : ℚ) ^ k * (E_num : ℚ) ^ b := by
      exact_mod_cast hnat
    have hpos : (0 : ℚ) < (3 : ℚ) ^ k * (1000 : ℚ) ^ b := by positivity
    rw [show ((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b =
        ((25 : ℚ) ^ k * (E_num : ℚ) ^ b) / ((3 : ℚ) ^ k * (1000 : ℚ) ^ b) by simp only [div_pow]; field_simp]
    exact (le_div_iff₀ hpos).mpr hq
  have hbad_fib : ∀ A₀ ∈ univ.powersetCard a_eff,
      ((fib A₀).card : ℚ) ≤ ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
    intro A₀ _
    have hle : (fib A₀).card ≤ (15 * b).choose k := by
      calc (fib A₀).card
          ≤ (univ.powersetCard k : Finset (Finset (ZMod (15 * b)))).card :=
              Finset.card_le_card_of_injOn Prod.snd
                (fun p hp => (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).2)
                (fun p₁ hp₁ p₂ hp₂ h => Prod.ext ((mem_filter.mp hp₁).2.trans (mem_filter.mp hp₂).2.symm) h)
        _ = (15 * b).choose k := by rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card]
    have hfac_ch : k.factorial * (15 * b).choose k ≤ (15 * b) ^ k := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow (15 * b) k
    have hmul : (fib A₀).card * k.factorial ≤ (15 * b) ^ k := by
      calc (fib A₀).card * k.factorial ≤ (15 * b).choose k * k.factorial := Nat.mul_le_mul_right _ hle
        _ = k.factorial * (15 * b).choose k := mul_comm _ _
        _ ≤ (15 * b) ^ k := hfac_ch
    exact (le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mpr (by exact_mod_cast hmul)
  let G := (univ.powersetCard a_eff).filter (fun A₀ : Finset (ZMod (15 * b)) => 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card)
  let B := (univ.powersetCard a_eff).filter (fun A₀ : Finset (ZMod (15 * b)) => (diffSet (15 * b) A₀).card < 2 * (a_eff - 1))
  have hpart : ∑ A₀ ∈ univ.powersetCard a_eff, ((fib A₀).card : ℚ) =
      ∑ A₀ ∈ G, ((fib A₀).card : ℚ) + ∑ A₀ ∈ B, ((fib A₀).card : ℚ) := by
    have := (Finset.sum_filter_add_sum_filter_not (univ.powersetCard a_eff)
      (fun A₀ : Finset (ZMod (15 * b)) => 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card)
      (fun A₀ => ((fib A₀).card : ℚ))).symm
    have hBeq : (univ.powersetCard a_eff).filter (fun A₀ : Finset (ZMod (15 * b)) => ¬ 2 * (a_eff - 1) ≤ (diffSet (15 * b) A₀).card) = B := by
      ext A₀; simp only [B, mem_filter, not_le]
    rw [this, hBeq]
  have hG_card : G.card ≤ (15 * b).choose a_eff :=
    (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powersetCard, Finset.card_univ, ZMod.card])
  have hG_sum : ∑ A₀ ∈ G, ((fib A₀).card : ℚ) ≤
      ((15 * b).choose a_eff : ℚ) * (((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b) := by
    calc _ ≤ ∑ _A₀ ∈ G, (((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b) :=
            Finset.sum_le_sum fun A₀ hA₀ => hgood_fib A₀ (mem_filter.mp hA₀).1 (mem_filter.mp hA₀).2
      _ = (G.card : ℚ) * (((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b) := by simp
      _ ≤ ((15 * b).choose a_eff : ℚ) * (((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hG_card) (by positivity)
  have hB_sum : ∑ A₀ ∈ B, ((fib A₀).card : ℚ) ≤
      (badCount : ℚ) * (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) := by
    calc _ ≤ ∑ _A₀ ∈ B, (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) :=
            Finset.sum_le_sum fun A₀ hA₀ => hbad_fib A₀ (mem_filter.mp hA₀).1
      _ = (B.card : ℚ) * (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) := by simp
      _ ≤ (badCount : ℚ) * (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbad) (by positivity)
  change (P.card : ℚ) ≤ _
  rw [hsum, Nat.cast_sum, hpart]
  have hR : ((15 * b).choose a_eff : ℚ) * ((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b +
      (badCount : ℚ) * ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) =
      ((15 * b).choose a_eff : ℚ) * (((25 : ℚ) / 3) ^ k * ((E_num : ℚ) / 1000) ^ b) +
      (badCount : ℚ) * (((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ)) := by ring
  rw [hR]; exact add_le_add hG_sum hB_sum

private lemma card_validBipartitePairs_le {b k : ℕ} (hb : 1 ≤ b) (hb_odd : b % 2 = 1) (_hk : 1 ≤ k) :
    ((validBipartitePairs (15 * b) (by omega) k).card : ℚ) ≤ pairBoundQ b k := by
  have : NeZero (15 * b) := ⟨by omega⟩
  have hM : 1 ≤ 15 * b := by omega
  have hModd_mod : (15 * b) % 2 = 1 := by omega
  have hModd : Odd (15 * b) := ⟨(15 * b) / 2, by omega⟩
  let infV : Fin (15 * b + 1) := ⟨15 * b, by omega⟩
  let toZ (u : Fin (15 * b + 1)) : ZMod (15 * b) := (u.val : ZMod (15 * b))
  have htoZ_inj : ∀ u v : Fin (15 * b + 1), u ≠ infV → v ≠ infV → toZ u = toZ v → u = v := by
    intro u v hu hv heq
    have hu' : u.val < 15 * b := by have := u.isLt; have : u.val ≠ 15 * b := fun e => hu (Fin.ext e); omega
    have hv' : v.val < 15 * b := by have := v.isLt; have : v.val ≠ 15 * b := fun e => hv (Fin.ext e); omega
    have hval := congrArg ZMod.val heq
    simp only [toZ, ZMod.val_natCast, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hv'] at hval
    exact Fin.ext hval
  let VP := validBipartitePairs (15 * b) hM k
  let C1 := VP.filter (fun p => infV ∉ p.1 ∧ infV ∉ p.2)
  let C2 := VP.filter (fun p => infV ∈ p.1)
  let C3 := VP.filter (fun p => infV ∈ p.2)
  have hcov : VP ⊆ C1 ∪ C2 ∪ C3 := by
    intro p hp
    by_cases h1 : infV ∈ p.1
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp, h1⟩))
    · by_cases h2 : infV ∈ p.2
      · exact mem_union_right _ (mem_filter.mpr ⟨hp, h2⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h1, h2⟩))
  have hle_sum : VP.card ≤ C1.card + C2.card + C3.card :=
    (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  let zp (a_eff k_eff : ℕ) := ((univ.powersetCard a_eff) ×ˢ (univ.powersetCard k_eff)).filter
    fun p : Finset (ZMod (15 * b)) × Finset (ZMod (15 * b)) =>
      ∀ u₁ ∈ p.1, ∀ v₁ ∈ p.2, ∀ u₂ ∈ p.1, ∀ v₂ ∈ p.2, u₁ + v₁ = u₂ + v₂ → u₁ = u₂ ∧ v₁ = v₂
  have map_le : ∀ (S : Finset (Finset (Fin (15 * b + 1)) × Finset (Fin (15 * b + 1))))
      (a_eff k_eff : ℕ) (del1 del2 : Bool),
      S ⊆ VP →
      (∀ p ∈ S, (if del1 then infV ∈ p.1 else infV ∉ p.1)) →
      (∀ p ∈ S, (if del2 then infV ∈ p.2 else infV ∉ p.2)) →
      a_eff = (if del1 then 4 else 5) →
      k_eff = (if del2 then k - 1 else k) →
      S.card ≤ (zp a_eff k_eff).card := by
    intro S a_eff k_eff del1 del2 hS h1 h2 ha_eq hk_eq
    refine Finset.card_le_card_of_injOn (fun p => ((p.1.erase infV).image toZ, (p.2.erase infV).image toZ)) ?_ ?_
    · intro p hp
      have hpV := hS hp
      rcases mem_filter.mp hpV with ⟨hprod, _, hdist⟩
      have hAc : p.1.card = 5 := (mem_powersetCard.mp (mem_product.mp hprod).1).2
      have hBc : p.2.card = k := (mem_powersetCard.mp (mem_product.mp hprod).2).2
      have hcard1 : ((p.1.erase infV).image toZ).card = a_eff := by
        rw [Finset.card_image_of_injOn (fun u hu v hv => htoZ_inj u v (mem_erase.mp hu).1 (mem_erase.mp hv).1)]
        cases del1
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ha_eq
          rw [Finset.erase_eq_of_notMem (h1 p hp), hAc, ha_eq]
        · simp only [↓reduceIte] at h1 ha_eq
          rw [Finset.card_erase_of_mem (h1 p hp), hAc, ha_eq]
      have hcard2 : ((p.2.erase infV).image toZ).card = k_eff := by
        rw [Finset.card_image_of_injOn (fun u hu v hv => htoZ_inj u v (mem_erase.mp hu).1 (mem_erase.mp hv).1)]
        cases del2
        · simp only [Bool.false_eq_true, ↓reduceIte] at h2 hk_eq
          rw [Finset.erase_eq_of_notMem (h2 p hp), hBc, hk_eq]
        · simp only [↓reduceIte] at h2 hk_eq
          rw [Finset.card_erase_of_mem (h2 p hp), hBc, hk_eq]
      refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hcard1⟩,
        mem_powersetCard.mpr ⟨subset_univ _, hcard2⟩⟩, ?_⟩
      intro z₁ hz₁ w₁ hw₁ z₂ hz₂ w₂ hw₂ heq
      rcases mem_image.mp hz₁ with ⟨u₁, hu₁, rfl⟩
      rcases mem_image.mp hw₁ with ⟨v₁, hv₁, rfl⟩
      rcases mem_image.mp hz₂ with ⟨u₂, hu₂, rfl⟩
      rcases mem_image.mp hw₂ with ⟨v₂, hv₂, rfl⟩
      have hlt_of_ne : ∀ x : Fin (15 * b + 1), x ≠ infV → x.val < 15 * b := fun x hx => by
        have := x.isLt; have : x.val ≠ 15 * b := fun e => hx (Fin.ext e); omega
      have hfac := (polyFacIdx_eq_iff_zmod hM hModd_mod
        (hlt_of_ne u₁ (mem_erase.mp hu₁).1) (hlt_of_ne u₂ (mem_erase.mp hu₂).1)
        (hlt_of_ne v₁ (mem_erase.mp hv₁).1) (hlt_of_ne v₂ (mem_erase.mp hv₂).1)).mpr heq
      obtain ⟨hu_eq, hv_eq⟩ := hdist u₁ (mem_of_mem_erase hu₁) v₁ (mem_of_mem_erase hv₁)
        u₂ (mem_of_mem_erase hu₂) v₂ (mem_of_mem_erase hv₂) hfac
      exact ⟨congrArg toZ hu_eq, congrArg toZ hv_eq⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hf1 : (p₁.1.erase infV).image toZ = (p₂.1.erase infV).image toZ := congrArg Prod.fst heq
      have hf2 : (p₁.2.erase infV).image toZ = (p₂.2.erase infV).image toZ := congrArg Prod.snd heq
      have he_eq : ∀ (s₁ s₂ : Finset (Fin (15 * b + 1))),
          (s₁.erase infV).image toZ = (s₂.erase infV).image toZ →
          s₁.erase infV = s₂.erase infV := by
        intro s₁ s₂ h
        ext x; constructor
        · intro hx
          have : toZ x ∈ (s₂.erase infV).image toZ := h ▸ mem_image.mpr ⟨x, hx, rfl⟩
          rcases mem_image.mp this with ⟨y, hy, hyx⟩
          exact (htoZ_inj x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 hyx.symm) ▸ hy
        · intro hx
          have : toZ x ∈ (s₁.erase infV).image toZ := h.symm ▸ mem_image.mpr ⟨x, hx, rfl⟩
          rcases mem_image.mp this with ⟨y, hy, hyx⟩
          exact (htoZ_inj x y (mem_erase.mp hx).1 (mem_erase.mp hy).1 hyx.symm) ▸ hy
      have he1 := he_eq p₁.1 p₂.1 hf1
      have he2 := he_eq p₁.2 p₂.2 hf2
      have restore : ∀ (s₁ s₂ : Finset (Fin (15 * b + 1))) (del : Bool),
          (if del then infV ∈ s₁ else infV ∉ s₁) →
          (if del then infV ∈ s₂ else infV ∉ s₂) →
          s₁.erase infV = s₂.erase infV → s₁ = s₂ := by
        intro s₁ s₂ del hd1 hd2 h
        cases del
        · simp only [Bool.false_eq_true, ↓reduceIte] at hd1 hd2
          rwa [Finset.erase_eq_of_notMem hd1, Finset.erase_eq_of_notMem hd2] at h
        · simp only [↓reduceIte] at hd1 hd2
          rw [← Finset.insert_erase hd1, ← Finset.insert_erase hd2, h]
      exact Prod.ext (restore p₁.1 p₂.1 del1 (h1 p₁ hp₁) (h1 p₂ hp₂) he1)
        (restore p₁.2 p₂.2 del2 (h2 p₁ hp₁) (h2 p₂ hp₂) he2)
  have h5dvd : 5 ∣ 15 * b := ⟨3 * b, by ring⟩
  have hbad5_le : ((univ.powersetCard 5).filter (fun A₀ : Finset (ZMod (15 * b)) => (diffSet (15 * b) A₀).card < 2 * (5 - 1))).card ≤
      3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 := by
    have := card_badA5_le hModd h5dvd
    rwa [show 15 * b / 5 = 3 * b by omega] at this
  have hbad4_le : ((univ.powersetCard 4).filter (fun A₀ : Finset (ZMod (15 * b)) => (diffSet (15 * b) A₀).card < 2 * (4 - 1))).card ≤
      15 * b := card_badA4_le hModd h5dvd
  have hC1_le : (C1.card : ℚ) ≤
      ((15 * b).choose 5 : ℚ) * ((25 : ℚ) / 3) ^ k * ((3633 : ℚ) / 1000) ^ b +
      ((3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 : ℕ) : ℚ) * ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
    have hm := map_le C1 5 k false false (Finset.filter_subset _ _)
      (fun p hp => (mem_filter.mp hp).2.1) (fun p hp => (mem_filter.mp hp).2.2) rfl rfl
    exact (Nat.cast_le.mpr hm).trans (card_zmod_pairs_le hb hbad5_le (fun A₀ hA hd => card_indep_bal5_nat hb A₀ hA hd))
  have hC2_le : (C2.card : ℚ) ≤
      ((15 * b).choose 4 : ℚ) * ((25 : ℚ) / 3) ^ k * ((3873 : ℚ) / 1000) ^ b +
      ((15 * b : ℕ) : ℚ) * ((15 * b : ℕ) : ℚ) ^ k / (k.factorial : ℚ) := by
    have hm := map_le C2 4 k true false (Finset.filter_subset _ _)
      (fun p hp => (mem_filter.mp hp).2)
      (fun p hp => fun h => Finset.disjoint_left.mp (mem_filter.mp (mem_filter.mp hp).1).2.1 (mem_filter.mp hp).2 h)
      rfl rfl
    exact (Nat.cast_le.mpr hm).trans (card_zmod_pairs_le hb hbad4_le (fun A₀ hA hd => card_indep_bal4_nat hb A₀ hA hd))
  have hC3_le : (C3.card : ℚ) ≤
      ((15 * b).choose 5 : ℚ) * ((25 : ℚ) / 3) ^ (k - 1) * ((3633 : ℚ) / 1000) ^ b +
      ((3 * b + if 7 ∣ 15 * b then (15 * b / 7) * 21 else 0 : ℕ) : ℚ) * ((15 * b : ℕ) : ℚ) ^ (k - 1) / ((k - 1).factorial : ℚ) := by
    have hm := map_le C3 5 (k - 1) false true (Finset.filter_subset _ _)
      (fun p hp => fun h => Finset.disjoint_left.mp (mem_filter.mp (mem_filter.mp hp).1).2.1 h (mem_filter.mp hp).2)
      (fun p hp => (mem_filter.mp hp).2) rfl rfl
    exact (Nat.cast_le.mpr hm).trans (card_zmod_pairs_le hb hbad5_le (fun A₀ hA hd => card_indep_bal5_nat hb A₀ hA hd))
  have htot : (VP.card : ℚ) ≤ (C1.card : ℚ) + (C2.card : ℚ) + (C3.card : ℚ) := by exact_mod_cast hle_sum
  refine htot.trans ?_
  unfold pairBoundQ
  dsimp only
  linarith

open Classical in
private lemma card_IdistFac_graphKab_le {b : ℕ} (hb : 1 ≤ b) :
    (IdistFac (by omega : 1 ≤ 5 * b) (by decide : 1 ≤ 3) (graphKab 5 b)).card ≤
    Nat.factorial 5 * Nat.factorial b * (validBipartitePairs (3 * (5 * b)) (by omega) b).card := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hM : 1 ≤ 3 * (5 * b) := by omega
  let A_of (f : Fin (5 + b) → Fin (3 * (5 * b) + 1)) : Finset (Fin (3 * (5 * b) + 1)) :=
    (univ.filter (fun i : Fin (5 + b) => i.val < 5)).image f
  let B_of (f : Fin (5 + b) → Fin (3 * (5 * b) + 1)) : Finset (Fin (3 * (5 * b) + 1)) :=
    (univ.filter (fun i : Fin (5 + b) => 5 ≤ i.val)).image f
  let I := IdistFac hm hr (graphKab 5 b)
  let VP := validBipartitePairs (3 * (5 * b)) hM b
  have hmem_VP : ∀ f ∈ I, (A_of f, B_of f) ∈ VP := by
    intro f hf
    rcases (mem_filter.mp hf).2 with ⟨hinj, hdist⟩
    have hA_c : (A_of f).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj]
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
      exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    have hB_c : (B_of f).card = b := by
      rw [Finset.card_image_of_injective _ hinj]
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin b)).card = b)
      exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have := congrArg Fin.val h; dsimp at this
          exact Fin.ext (by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
        (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    have hdisj : Disjoint (A_of f) (B_of f) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases mem_image.mp hx2 with ⟨j, hj, hij⟩
      have := congrArg Fin.val (hinj hij)
      have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA_c⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hB_c⟩⟩, hdisj, ?_⟩
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hfac
    rcases mem_image.mp hu₁ with ⟨i₁, hi₁, rfl⟩
    rcases mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
    rcases mem_image.mp hu₂ with ⟨i₂, hi₂, rfl⟩
    rcases mem_image.mp hv₂ with ⟨j₂, hj₂, rfl⟩
    have hadj₁ : (graphKab 5 b).Adj i₁ j₁ := by
      change (i₁.val < 5) ≠ (j₁.val < 5)
      simp [(mem_filter.mp hi₁).2, show ¬ j₁.val < 5 by have := (mem_filter.mp hj₁).2; omega]
    have hadj₂ : (graphKab 5 b).Adj i₂ j₂ := by
      change (i₂.val < 5) ≠ (j₂.val < 5)
      simp [(mem_filter.mp hi₂).2, show ¬ j₂.val < 5 by have := (mem_filter.mp hj₂).2; omega]
    have he := hdist i₁ j₁ i₂ j₂ hadj₁ hadj₂ hfac
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exfalso; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₂).2; omega
  have hfib_le : ∀ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card ≤
      Nat.factorial 5 * Nat.factorial b := by
    intro ⟨A, B⟩ hAB
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).1).2
    have hBc : B.card = b := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).2).2
    let L5 := univ.filter (fun i : Fin (5 + b) => i.val < 5)
    let Rb := univ.filter (fun i : Fin (5 + b) => 5 ≤ i.val)
    have hL5_c : L5.card = 5 := by
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
      exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    have hRb_c : Rb.card = b := by
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin b)).card = b)
      exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have := congrArg Fin.val h; dsimp at this
          exact Fin.ext (by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
        (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    let eL : L5 ≃ A := Fintype.equivOfCardEq (by simp [hL5_c, hAc])
    let eR : Rb ≃ B := Fintype.equivOfCardEq (by simp [hRb_c, hBc])
    let mkF (pq : (L5 ≃ A) × (Rb ≃ B)) (i : Fin (5 + b)) : Fin (3 * (5 * b) + 1) :=
      if hi : i.val < 5 then (pq.1 ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).val
      else (pq.2 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩).val
    have hsub : I.filter (fun f => (A_of f, B_of f) = (A, B)) ⊆ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).image mkF := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfI, hfp⟩
      have hinj := (mem_filter.mp hfI).2.1
      have hAf : A_of f = A := congrArg Prod.fst hfp
      have hBf : B_of f = B := congrArg Prod.snd hfp
      let fL : L5 → A := fun i => ⟨f i.val, hAf ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      let fR : Rb → B := fun i => ⟨f i.val, hBf ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      have hfL_inj : Function.Injective fL := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
      have hfR_inj : Function.Injective fR := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
      let eLf : L5 ≃ A := Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
        ⟨hfL_inj, by simp [hL5_c, hAc]⟩)
      let eRf : Rb ≃ B := Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
        ⟨hfR_inj, by simp [hRb_c, hBc]⟩)
      refine mem_image.mpr ⟨(eLf, eRf), mem_univ _, ?_⟩
      funext i; dsimp [mkF, eLf, eRf, fL, fR]; split_ifs <;> rfl
    calc _ ≤ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = Fintype.card (L5 ≃ A) * Fintype.card (Rb ≃ B) := by rw [Finset.card_univ, Fintype.card_prod]
      _ = Nat.factorial 5 * Nat.factorial b := by
            rw [Fintype.card_equiv eL, Fintype.card_equiv eR]; simp [hL5_c, hRb_c]
  have hpart : I.card = ∑ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hf => ⟨(A_of f, B_of f), hmem_VP f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_left.mpr fun f h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  calc _ ≤ ∑ _p ∈ VP, (Nat.factorial 5 * Nat.factorial b) := Finset.sum_le_sum hfib_le
    _ = Nat.factorial 5 * Nat.factorial b * VP.card := by simp [mul_comm]

open Classical in
private lemma card_IdistFac_graphKabContract_le {b : ℕ} (hb : 2 ≤ b) :
    (IdistFac (by omega : 1 ≤ 5 * b) (by decide : 1 ≤ 3) (graphKabContract 5 b)).card ≤
    Nat.factorial 5 * Nat.factorial (b - 1) * (validBipartitePairs (3 * (5 * b)) (by omega) (b - 1)).card := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hM : 1 ≤ 3 * (5 * b) := by omega
  let A_of (f : Fin (5 + b - 1) → Fin (3 * (5 * b) + 1)) : Finset (Fin (3 * (5 * b) + 1)) :=
    (univ.filter (fun i : Fin (5 + b - 1) => i.val < 5)).image f
  let B_of (f : Fin (5 + b - 1) → Fin (3 * (5 * b) + 1)) : Finset (Fin (3 * (5 * b) + 1)) :=
    (univ.filter (fun i : Fin (5 + b - 1) => 5 ≤ i.val)).image f
  let I := IdistFac hm hr (graphKabContract 5 b)
  let VP := validBipartitePairs (3 * (5 * b)) hM (b - 1)
  have hmem_VP : ∀ f ∈ I, (A_of f, B_of f) ∈ VP := by
    intro f hf
    rcases (mem_filter.mp hf).2 with ⟨hinj, hdist⟩
    have hA_c : (A_of f).card = 5 := by
      rw [Finset.card_image_of_injective _ hinj]
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
      exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    have hB_c : (B_of f).card = b - 1 := by
      rw [Finset.card_image_of_injective _ hinj]
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin (b - 1))).card = b - 1)
      exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have := congrArg Fin.val h; dsimp at this
          exact Fin.ext (by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
        (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    have hdisj : Disjoint (A_of f) (B_of f) := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rcases mem_image.mp hx2 with ⟨j, hj, hij⟩
      have := congrArg Fin.val (hinj hij)
      have := (mem_filter.mp hi).2; have := (mem_filter.mp hj).2; omega
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hA_c⟩,
      mem_powersetCard.mpr ⟨subset_univ _, hB_c⟩⟩, hdisj, ?_⟩
    intro u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hfac
    rcases mem_image.mp hu₁ with ⟨i₁, hi₁, rfl⟩
    rcases mem_image.mp hv₁ with ⟨j₁, hj₁, rfl⟩
    rcases mem_image.mp hu₂ with ⟨i₂, hi₂, rfl⟩
    rcases mem_image.mp hv₂ with ⟨j₂, hj₂, rfl⟩
    have hadj₁ : (graphKabContract 5 b).Adj i₁ j₁ :=
      ⟨fun h => by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₁).2; have := congrArg Fin.val h; omega,
       Or.inr (Or.inr (by simp [(mem_filter.mp hi₁).2, show ¬ j₁.val < 5 by have := (mem_filter.mp hj₁).2; omega]))⟩
    have hadj₂ : (graphKabContract 5 b).Adj i₂ j₂ :=
      ⟨fun h => by have := (mem_filter.mp hi₂).2; have := (mem_filter.mp hj₂).2; have := congrArg Fin.val h; omega,
       Or.inr (Or.inr (by simp [(mem_filter.mp hi₂).2, show ¬ j₂.val < 5 by have := (mem_filter.mp hj₂).2; omega]))⟩
    have he := hdist i₁ j₁ i₂ j₂ hadj₁ hadj₂ hfac
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩
    · exfalso; have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hj₂).2; omega
  have hfib_le : ∀ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card ≤
      Nat.factorial 5 * Nat.factorial (b - 1) := by
    intro ⟨A, B⟩ hAB
    have hAc : A.card = 5 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).1).2
    have hBc : B.card = b - 1 := (mem_powersetCard.mp (mem_product.mp (mem_filter.mp hAB).1).2).2
    let L5 := univ.filter (fun i : Fin (5 + b - 1) => i.val < 5)
    let Rb := univ.filter (fun i : Fin (5 + b - 1) => 5 ≤ i.val)
    have hL5_c : L5.card = 5 := by
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin 5)).card = 5)
      exact Finset.card_bij (fun i hi => ⟨i.val, (mem_filter.mp hi).2⟩)
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, j.isLt⟩, Fin.ext rfl⟩)
    have hRb_c : Rb.card = b - 1 := by
      refine Eq.trans ?_ (by simp : (univ : Finset (Fin (b - 1))).card = b - 1)
      exact Finset.card_bij (fun i hi => ⟨i.val - 5, by have := (mem_filter.mp hi).2; have := i.isLt; omega⟩)
        (fun _ _ => mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h => by
          have := congrArg Fin.val h; dsimp at this
          exact Fin.ext (by have := (mem_filter.mp hi₁).2; have := (mem_filter.mp hi₂).2; omega))
        (fun j _ => ⟨⟨5 + j.val, by have := j.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
    let eL : L5 ≃ A := Fintype.equivOfCardEq (by simp [hL5_c, hAc])
    let eR : Rb ≃ B := Fintype.equivOfCardEq (by simp [hRb_c, hBc])
    let mkF (pq : (L5 ≃ A) × (Rb ≃ B)) (i : Fin (5 + b - 1)) : Fin (3 * (5 * b) + 1) :=
      if hi : i.val < 5 then (pq.1 ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩).val
      else (pq.2 ⟨i, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩).val
    have hsub : I.filter (fun f => (A_of f, B_of f) = (A, B)) ⊆ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).image mkF := by
      intro f hf
      rcases mem_filter.mp hf with ⟨hfI, hfp⟩
      have hinj := (mem_filter.mp hfI).2.1
      have hAf : A_of f = A := congrArg Prod.fst hfp
      have hBf : B_of f = B := congrArg Prod.snd hfp
      let fL : L5 → A := fun i => ⟨f i.val, hAf ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      let fR : Rb → B := fun i => ⟨f i.val, hBf ▸ mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
      have hfL_inj : Function.Injective fL := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
      have hfR_inj : Function.Injective fR := fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))
      let eLf : L5 ≃ A := Equiv.ofBijective fL ((Fintype.bijective_iff_injective_and_card fL).mpr
        ⟨hfL_inj, by simp [hL5_c, hAc]⟩)
      let eRf : Rb ≃ B := Equiv.ofBijective fR ((Fintype.bijective_iff_injective_and_card fR).mpr
        ⟨hfR_inj, by simp [hRb_c, hBc]⟩)
      refine mem_image.mpr ⟨(eLf, eRf), mem_univ _, ?_⟩
      funext i; dsimp [mkF, eLf, eRf, fL, fR]; split_ifs <;> rfl
    calc _ ≤ (univ : Finset ((L5 ≃ A) × (Rb ≃ B))).card := (Finset.card_le_card hsub).trans Finset.card_image_le
      _ = Fintype.card (L5 ≃ A) * Fintype.card (Rb ≃ B) := by rw [Finset.card_univ, Fintype.card_prod]
      _ = Nat.factorial 5 * Nat.factorial (b - 1) := by
            rw [Fintype.card_equiv eL, Fintype.card_equiv eR]; simp [hL5_c, hRb_c]
  have hpart : I.card = ∑ p ∈ VP, (I.filter (fun f => (A_of f, B_of f) = p)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext f; simp only [mem_biUnion, mem_filter]
      exact ⟨fun hf => ⟨(A_of f, B_of f), hmem_VP f hf, hf, rfl⟩, fun ⟨_, _, hf, _⟩ => hf⟩
    · intro p₁ _ p₂ _ hne
      exact Finset.disjoint_left.mpr fun f h1 h2 => hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart]
  calc _ ≤ ∑ _p ∈ VP, (Nat.factorial 5 * Nat.factorial (b - 1)) := Finset.sum_le_sum hfib_le
    _ = Nat.factorial 5 * Nat.factorial (b - 1) * VP.card := by simp [mul_comm]

private lemma choose_3m_prev_eq' {m : ℕ} (hm : 1 ≤ m) :
    (3 * m).choose (m - 1) * (2 * m + 1) = (3 * m).choose m * m := by
  have h := Nat.choose_succ_right_eq (3 * m) (m - 1)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : 3 * m - (m - 1) = 2 * m + 1 := by omega
  rw [h1, h2] at h; exact h.symm

private lemma exists_aut_K5b' (b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b))),
      AutSet.card = Nat.factorial 5 * Nat.factorial b ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b), (graphKab 5 b).Adj (σ u) (σ v) ↔ (graphKab 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 5) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (5 + b)) := {
    toFun := fun u =>
      if hu : u.val < 5 then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < 5 then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < 5
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < 5
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (5 + b), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < 5
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < 5) ≠ ((mkP p v).val < 5) ↔ (u.val < 5) ≠ (v.val < 5)
    simp only [hside]

private lemma exists_aut_K5bContract' (b : ℕ) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (5 + b - 1))),
      AutSet.card = Nat.factorial 4 * Nat.factorial (b - 1) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (5 + b - 1),
        (graphKabContract 5 b).Adj (σ u) (σ v) ↔ (graphKabContract 5 b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin 4) × Equiv.Perm (Fin (b - 1))) : Equiv.Perm (Fin (5 + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < 5 then ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val, by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - 5, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < 5 then ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨5 + (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - 5, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < 5
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu, dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
        · simp only [dif_neg h0, dif_neg hu, dif_neg (show 5 + (p.2 ⟨u.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2 ⟨u.val - 5, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < 5
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv, dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
        · simp only [dif_neg h0, dif_neg hv, dif_neg (show 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ 5 + (p.2.symm ⟨v.val - 5, by omega⟩).val < 5 by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (5 + b - 1)) => (f ⟨5 + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have h0 : ∀ x : Fin (5 + b - 1), (mkP p x).val = 0 ↔ x.val = 0 := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5 <;> simp [hx0, hx]
    have hside : ∀ x : Fin (5 + b - 1), ((mkP p x).val < 5) ↔ (x.val < 5) := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < 5
        · rw [dif_pos hx]; simp [hx, show 1 + (p.1 ⟨x.val - 1, by omega⟩).val < 5 by have := (p.1 ⟨x.val - 1, by omega⟩).isLt; omega]
        · rw [dif_neg hx]; simp [hx]
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < 5) ≠ ((mkP p v).val < 5))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < 5) ≠ (v.val < 5)))
    simp only [(mkP p).injective.ne_iff, h0, hside]

private lemma not_hasBalancedRainbowProperty_K5b_of_check {b : ℕ} (hb : 2 ≤ b) (hb_odd : b % 2 = 1)
    (hchk : checkK5bPolyExact b = true) :
    ¬ HasBalancedRainbowProperty (graphKab 5 b) := by
  have hm : 1 ≤ 5 * b := by omega
  have hr : 1 ≤ 3 := by decide
  have hModd : (3 * (5 * b)) % 2 = 1 := by omega
  have hE1 : (graphKab 5 b).edgeFinset.card = 5 * b := card_edges_graphKab 5 b
  have hE2 : (graphKabContract 5 b).edgeFinset.card = 5 * b - 1 :=
    card_edges_graphKabContract (by decide : 1 ≤ 5) (by omega)
  rcases exists_aut_K5b' b with ⟨Aut1, hAut1_card, hAut1⟩
  rcases exists_aut_K5bContract' b (by omega) with ⟨Aut2, hAut2_card, hAut2⟩
  have hId1 := card_IdistFac_graphKab_le (b := b) (by omega)
  have hId2 := card_IdistFac_graphKabContract_le hb
  have hV_cast : ∀ {M₁ M₂ : ℕ} (he : M₁ = M₂) (h1 : 1 ≤ M₁) (h2 : 1 ≤ M₂) (k : ℕ),
      (validBipartitePairs M₁ h1 k).card = (validBipartitePairs M₂ h2 k).card := by
    intro M₁ M₂ he h1 h2 k; subst he; rfl
  have hV1 : ((validBipartitePairs (3 * (5 * b)) (by omega) b).card : ℚ) ≤ pairBoundQ b b := by
    rw [hV_cast (show 3 * (5 * b) = 15 * b by ring) (by omega) (by omega) b]
    exact card_validBipartitePairs_le (b := b) (k := b) (by omega) hb_odd (by omega)
  have hV2 : ((validBipartitePairs (3 * (5 * b)) (by omega) (b - 1)).card : ℚ) ≤ pairBoundQ b (b - 1) := by
    rw [hV_cast (show 3 * (5 * b) = 15 * b by ring) (by omega) (by omega) (b - 1)]
    exact card_validBipartitePairs_le (b := b) (k := b - 1) (by omega) hb_odd (by omega)
  unfold checkK5bPolyExact at hchk; simp only [decide_eq_true_eq] at hchk
  have hC_eq : ((3 * (5 * b)).choose (5 * b) : ℚ) =
      (choose3mNum (5 * b) : ℚ) / (choose3mDen (5 * b) : ℚ) := by
    have hd_pos : (0 : ℚ) < (choose3mDen (5 * b) : ℚ) := by
      have : ∀ n : ℕ, 0 < choose3mDen n := fun n => by
        induction n with | zero => simp [choose3mDen] | succ n ih => unfold choose3mDen; positivity
      exact Nat.cast_pos.mpr (this (5 * b))
    rw [eq_div_iff hd_pos.ne']
    exact_mod_cast choose3m_exact (5 * b)
  have hbound :
      ((IdistFac hm hr (graphKab 5 b)).card * (5 * b).choose (5 * b) * 3 ^ (5 * b)) *
        (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) +
      ((IdistFac hm hr (graphKabContract 5 b)).card * (5 * b).choose (5 * b - 1) * 3 ^ (5 * b - 1)) *
        (Aut1.card * (3 * (5 * b)).choose (5 * b)) <
      (Aut1.card * (3 * (5 * b)).choose (5 * b)) * (Aut2.card * (3 * (5 * b)).choose (5 * b - 1)) := by
    rw [hAut1_card, hAut2_card, Nat.choose_self,
        show (5 * b).choose (5 * b - 1) = 5 * b by rw [Nat.choose_symm (by omega), Nat.choose_one_right]]
    set m := 5 * b
    set C1 := (3 * m).choose m
    set C2 := (3 * m).choose (m - 1)
    have hC2_rel : C2 * (2 * m + 1) = C1 * m := choose_3m_prev_eq' hm
    have hA1_pos : (0 : ℚ) < (Nat.factorial 5 * Nat.factorial b : ℚ) := by positivity
    have hA2_pos : (0 : ℚ) < (Nat.factorial 4 * Nat.factorial (b - 1) : ℚ) := by positivity
    have hC1_pos : (0 : ℚ) < (C1 : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hm_pos : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm
    have h2m_pos : (0 : ℚ) < (2 * m + 1 : ℚ) := by positivity
    have hId1_q : ((IdistFac hm hr (graphKab 5 b)).card : ℚ) ≤
        (Nat.factorial 5 * Nat.factorial b : ℚ) * pairBoundQ b b := by
      have h0 : ((IdistFac hm hr (graphKab 5 b)).card : ℚ) ≤
          (Nat.factorial 5 * Nat.factorial b : ℚ) *
            ((validBipartitePairs (3 * (5 * b)) (by omega) b).card : ℚ) := by exact_mod_cast hId1
      exact h0.trans (mul_le_mul_of_nonneg_left hV1 hA1_pos.le)
    have hId2_q : ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) ≤
        (5 : ℚ) * (Nat.factorial 4 * Nat.factorial (b - 1) : ℚ) * pairBoundQ b (b - 1) := by
      have hf : Nat.factorial 5 = 5 * Nat.factorial 4 := by decide
      have h0 : ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) ≤
          (5 : ℚ) * (Nat.factorial 4 * Nat.factorial (b - 1) : ℚ) *
            ((validBipartitePairs (3 * (5 * b)) (by omega) (b - 1)).card : ℚ) := by
        exact_mod_cast (hId2.trans_eq (by rw [hf]; ring))
      exact h0.trans (mul_le_mul_of_nonneg_left hV2 (by positivity))
    have hC2_q : (C2 : ℚ) * (2 * m + 1 : ℚ) = (C1 : ℚ) * (m : ℚ) := by exact_mod_cast hC2_rel
    have hq_lt :
        (((IdistFac hm hr (graphKab 5 b)).card * 1 * 3 ^ m * (Nat.factorial 4 * Nat.factorial (b - 1) * C2) +
          (IdistFac hm hr (graphKabContract 5 b)).card * m * 3 ^ (m - 1) * (Nat.factorial 5 * Nat.factorial b * C1) : ℕ) : ℚ) *
        (2 * m + 1 : ℚ) <
        ((Nat.factorial 5 * Nat.factorial b * C1 * (Nat.factorial 4 * Nat.factorial (b - 1) * C2) : ℕ) : ℚ) *
        (2 * m + 1 : ℚ) := by
      push_cast
      have hL_le :
          ((IdistFac hm hr (graphKab 5 b)).card : ℚ) * 1 * (3 : ℚ) ^ m *
            ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ)) * (2 * m + 1 : ℚ) +
          ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) * (m : ℚ) * (3 : ℚ) ^ (m - 1) *
            ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ) * (C1 : ℚ)) * (2 * m + 1 : ℚ) ≤
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
            (C1 : ℚ) * (m : ℚ) *
            (pairBoundQ b b * (3 : ℚ) ^ m + 5 * pairBoundQ b (b - 1) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1)) := by
        have ht1 :
            ((IdistFac hm hr (graphKab 5 b)).card : ℚ) * 1 * (3 : ℚ) ^ m *
              ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ)) * (2 * m + 1 : ℚ) ≤
            ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
              (C1 : ℚ) * (m : ℚ) * (pairBoundQ b b * (3 : ℚ) ^ m) := by
          have := mul_le_mul_of_nonneg_right hId1_q
            (by positivity : (0 : ℚ) ≤ ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) * (3 : ℚ) ^ m)
          have hL1 : ((IdistFac hm hr (graphKab 5 b)).card : ℚ) * 1 * (3 : ℚ) ^ m *
              ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ)) * (2 * m + 1 : ℚ) =
              ((IdistFac hm hr (graphKab 5 b)).card : ℚ) *
                (((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) * (3 : ℚ) ^ m) := by
            calc _ = ((IdistFac hm hr (graphKab 5 b)).card : ℚ) *
                    (((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * ((C2 : ℚ) * (2 * m + 1 : ℚ)) * (3 : ℚ) ^ m) := by ring
              _ = _ := by rw [hC2_q]; ring
          rw [hL1]; linarith
        have ht2 :
            ((IdistFac hm hr (graphKabContract 5 b)).card : ℚ) * (m : ℚ) * (3 : ℚ) ^ (m - 1) *
              ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ) * (C1 : ℚ)) * (2 * m + 1 : ℚ) ≤
            ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
              (C1 : ℚ) * (m : ℚ) * (5 * pairBoundQ b (b - 1) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1)) := by
          have := mul_le_mul_of_nonneg_right hId2_q
            (by positivity : (0 : ℚ) ≤ ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * (C1 : ℚ) * (m : ℚ) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1))
          linarith
        linarith
      have hR_eq :
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ) * (C1 : ℚ) *
            ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ) * (C2 : ℚ))) * (2 * m + 1 : ℚ) =
          ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
            (C1 : ℚ) * (m : ℚ) * (C1 : ℚ) := by
        calc _ = ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) * ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) *
                (C1 : ℚ) * ((C2 : ℚ) * (2 * m + 1 : ℚ)) := by ring
          _ = _ := by rw [hC2_q]; ring
      rw [hR_eq]
      have hmid : pairBoundQ b b * (3 : ℚ) ^ m + 5 * pairBoundQ b (b - 1) * (2 * m + 1 : ℚ) * (3 : ℚ) ^ (m - 1) < (C1 : ℚ) := by
        rw [show (C1 : ℚ) = ((3 * (5 * b)).choose (5 * b) : ℚ) from rfl, hC_eq]; exact hchk
      have hmult_pos : (0 : ℚ) < ((Nat.factorial 5 : ℚ) * (Nat.factorial b : ℚ)) *
          ((Nat.factorial 4 : ℚ) * (Nat.factorial (b - 1) : ℚ)) * (C1 : ℚ) * (m : ℚ) := by positivity
      calc _ ≤ _ := by linarith
        _ < _ := mul_lt_mul_of_pos_left hmid hmult_pos
    have hq_lt' := lt_of_mul_lt_mul_right hq_lt h2m_pos.le
    exact_mod_cast hq_lt'
  rcases exists_rainbow_free_oneFac_two_of_bound hm hr hModd (le_refl _) (by omega)
    (graphKab 5 b) (graphKabContract 5 b) hE1 hE2 Aut1 hAut1 Aut2 hAut2 hbound
    with ⟨c₀, hno1, hno2⟩
  have hcast : ∀ (n n' : ℕ) (he : n = n') (c : BalancedColoring n (5 * b) 3),
      ¬ HasRainbow c (graphKab 5 b) → ¬ HasRainbow c (graphKabContract 5 b) →
      ∃ c₁ : BalancedColoring n' (5 * b) 3, ¬ HasRainbow c₁ (graphKab 5 b) ∧ ¬ HasRainbow c₁ (graphKabContract 5 b) := by
    intro n n' he c h1 h2; subst he; exact ⟨c, h1, h2⟩
  rcases hcast (3 * (5 * b) + 1) (5 * b * 3 + 1) (by ring) c₀ hno1 hno2 with ⟨c₁, h1, h2⟩
  exact Erdos811.TheoryOf811Ext.not_hasBalancedRainbowProperty_of_Kab_base (by decide) hb (by decide) c₁ h1 h2

/-- **`K_{5,59}` fails the balanced rainbow property** (`M = 885, r = 3`, zero SNF / zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_59 : ¬ HasBalancedRainbowProperty (graphKab 5 59) :=
  not_hasBalancedRainbowProperty_K5b_of_check (by decide) (by decide) K5b_poly_check_59

/-- **`K_{5,61}` fails the balanced rainbow property** (`M = 915, r = 3`, zero SNF / zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_61 : ¬ HasBalancedRainbowProperty (graphKab 5 61) :=
  not_hasBalancedRainbowProperty_K5b_of_check (by decide) (by decide) K5b_poly_check_61

/-- **`K_{5,63}` fails the balanced rainbow property** (`M = 945, r = 3`, zero SNF / zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_63 : ¬ HasBalancedRainbowProperty (graphKab 5 63) :=
  not_hasBalancedRainbowProperty_K5b_of_check (by decide) (by decide) K5b_poly_check_63

/-- **`K_{5,65}` fails the balanced rainbow property** (`M = 975, r = 3`, zero SNF / zero citations). -/
theorem not_hasBalancedRainbowProperty_K5_65 : ¬ HasBalancedRainbowProperty (graphKab 5 65) :=
  not_hasBalancedRainbowProperty_K5b_of_check (by decide) (by decide) K5b_poly_check_65

/-- **Strengthened Odd `K_{5,b}` Disproof (ALL odd `b ≥ 59`, lowering `DegeneracyTransition`'s `b ≥ 67`!).** -/
theorem not_hasBalancedRainbowProperty_K5b_odd_ge_59 (b : ℕ) (hb : 59 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 5 b) := by
  by_cases h67 : 67 ≤ b
  · exact DegeneracyTransition.not_hasBalancedRainbowProperty_K5b_odd b h67 hodd
  · have : b = 59 ∨ b = 61 ∨ b = 63 ∨ b = 65 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact not_hasBalancedRainbowProperty_K5_59
    · exact not_hasBalancedRainbowProperty_K5_61
    · exact not_hasBalancedRainbowProperty_K5_63
    · exact not_hasBalancedRainbowProperty_K5_65

/-- Google DeepMind `FormalConjectures` `TopEdgeLabeling` bridge for odd `K_{5,b}` (`b ≥ 59`). -/
theorem fc_not_hasBalancedRainbowProperty_K5b_odd_ge_59 (b : ℕ) (hb : 59 ≤ b) (hodd : b % 2 = 1) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphKab 5 b) := fun h =>
  not_hasBalancedRainbowProperty_K5b_odd_ge_59 b hb hodd
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphKab 5 b)
      (by rw [card_edges_graphKab]; omega)).mpr h)

end Erdos811.PolygonCC


