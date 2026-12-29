import Erdos811.PolygonCC
import Erdos811.PolygonExtensions

/-!
# Wave 6b: Maximal-Sidon-Subset Lemma, Sound Polygon Bonferroni, and Tripartite Disproofs

Pure-kernel Lean 4.33.1 formalization of the Wave 6b theorems (`0 sorry`, `0 native_decide`,
`0 admit`, `0 maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Maximal-Sidon-Subset Theorem (`L_tight(s) = 3 * (s + 1).choose 3`)**
   - `IsSidon`, `card_diffSet_of_isSidon`, `card_diffSet_ge_of_sidon_subset`
   - `card_badSidonExt_le`: for odd `M` and any Sidon set `S ⊆ ZMod M`, at most
     `3 * (S.card + 1).choose 3` elements `y ∈ ZMod M \ S` destroy the Sidon property.
   - `card_maxSidon_stratum_le`: the number of `a`-subsets whose maximum Sidon subset has size `s`
     is at most `M.choose s * (3 * (s + 1).choose 3).choose (a - s)`.
2. **General Finset Bonferroni & Polygon Pair/Triple Bonferroni (`P2Poly`, 5-set `P3Poly`)**
   - `list_bonferroni_le`: finite-list inclusion–exclusion first-order upper bound.
   - `card_poly_pair_bonferroni_le`: exact Polygon pair bound `P2Poly M f0 d`.
   - `card_poly_triple_bonferroni_le`: sound 5-set Polygon triple bound `P3Poly M f0 d`.
3. **Complete Tripartite Disproofs (`r = 3` Polygon 1-Factorization) + `FormalConjectures` Bridges**
   - `not_hasBalancedRainbowProperty_K5_5_9`, `fc_not_hasBalancedRainbowProperty_K5_5_9`
   - `not_hasBalancedRainbowProperty_K5_7_7`, `fc_not_hasBalancedRainbowProperty_K5_7_7`
   - `not_hasBalancedRainbowProperty_K4_7_9`, `fc_not_hasBalancedRainbowProperty_K4_7_9`
-/

namespace Erdos811.PolygonWave6b

open Finset
open scoped BigOperators
open Erdos811 Erdos811.DegeneracyTransition Erdos811.K5bAllIntegers Erdos811.PolygonExtensions Erdos811.PolygonCC

/-! ### Section 1: Maximal-Sidon-Subset Theorem (`L_tight(s) = 3 * (s + 1).choose 3`) -/

/-- A subset `S ⊆ ZMod M` is Sidon (Golomb ruler) if all ordered differences `x - y`
for distinct `x, y ∈ S` are pairwise distinct. -/
def IsSidon (M : ℕ) (S : Finset (ZMod M)) : Prop :=
  Set.InjOn (fun p : ZMod M × ZMod M => p.1 - p.2) (S.offDiag : Set (ZMod M × ZMod M))

private lemma diffSet_eq_offDiag_image {M : ℕ} [NeZero M] (A : Finset (ZMod M)) :
    diffSet M A = A.offDiag.image (fun p => p.1 - p.2) := by
  unfold diffSet
  congr 1
  ext ⟨a, b⟩
  simp [Finset.mem_offDiag, and_assoc]

private lemma diffSet_mono {M : ℕ} [NeZero M] {S A : Finset (ZMod M)} (hSA : S ⊆ A) :
    diffSet M S ⊆ diffSet M A := by
  rw [diffSet_eq_offDiag_image, diffSet_eq_offDiag_image]
  exact Finset.image_subset_image fun p hp => by
    rcases Finset.mem_offDiag.mp hp with ⟨h1, h2, hne⟩
    exact Finset.mem_offDiag.mpr ⟨hSA h1, hSA h2, hne⟩

/-- Every Sidon set `S ⊆ ZMod M` has exactly `|S| * (|S| - 1)` nonzero differences. -/
theorem card_diffSet_of_isSidon {M : ℕ} [NeZero M] {S : Finset (ZMod M)} (hS : IsSidon M S) :
    (diffSet M S).card = S.card * (S.card - 1) := by
  rw [diffSet_eq_offDiag_image, Finset.card_image_of_injOn hS, Finset.offDiag_card]
  rw [Nat.mul_sub_left_distrib, mul_one]

/-- If `A` contains a Sidon subset `S`, then `|diffSet M A| ≥ |S| * (|S| - 1)`. -/
theorem card_diffSet_ge_of_sidon_subset {M : ℕ} [NeZero M] {S A : Finset (ZMod M)}
    (hSA : S ⊆ A) (hS : IsSidon M S) :
    S.card * (S.card - 1) ≤ (diffSet M A).card := by
  rw [← card_diffSet_of_isSidon hS]
  exact Finset.card_le_card (diffSet_mono hSA)

/-- Modular inverse of `2` in `ZMod M` for odd `M`. -/
def invTwoZ (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

private lemma two_mul_invTwoZ {M : ℕ} (hodd : Odd M) : (2 : ZMod M) * invTwoZ M = 1 := by
  rcases hodd with ⟨k, rfl⟩
  unfold invTwoZ
  have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hdiv]
  have h1 : (2 : ZMod (2 * k + 1)) * ((k + 1 : ℕ) : ZMod (2 * k + 1)) =
      ((2 * k + 1 + 1 : ℕ) : ZMod (2 * k + 1)) := by push_cast; ring
  rw [h1, show (2 * k + 1 + 1 : ℕ) = (2 * k + 1) + 1 by omega]
  push_cast
  have hz : (2 : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) + 1 = 0 := by
    have : (2 : ZMod (2 * k + 1)) * (k : ZMod (2 * k + 1)) + 1 = ((2 * k + 1 : ℕ) : ZMod (2 * k + 1)) := by
      push_cast; ring
    rw [this, ZMod.natCast_self]
  rw [hz, zero_add]

private lemma two_mul_cancel_odd {M : ℕ} (hodd : Odd M) {x y : ZMod M}
    (h : (2 : ZMod M) * x = (2 : ZMod M) * y) : x = y := by
  have hinv := two_mul_invTwoZ hodd
  calc x = 1 * x := (one_mul x).symm
    _ = ((2 : ZMod M) * invTwoZ M) * x := by rw [hinv]
    _ = invTwoZ M * ((2 : ZMod M) * x) := by ring
    _ = invTwoZ M * ((2 : ZMod M) * y) := by rw [h]
    _ = ((2 : ZMod M) * invTwoZ M) * y := by ring
    _ = 1 * y := by rw [hinv]
    _ = y := one_mul y

private lemma sum_pair_eq {α : Type*} [AddCommMonoid α] [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∑ x ∈ ({a, b} : Finset α), x = a + b := by
  rw [Finset.sum_insert (by simp [hab]), Finset.sum_singleton]

private lemma sum_triple_eq {α : Type*} [AddCommMonoid α] [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ x ∈ ({a, b, c} : Finset α), x = a + b + c := by
  rw [Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
  abel

private lemma L_tight_identity (s : ℕ) :
    s.choose 2 + s * (s - 1) + 3 * s.choose 3 = 3 * (s + 1).choose 3 := by
  have h2 : s * (s - 1) = 2 * s.choose 2 := by
    have := Nat.choose_two_right s
    have hmul : 2 * s.choose 2 = s * (s - 1) := by
      have hdvd : 2 ∣ s * (s - 1) := by
        cases Nat.even_or_odd s with
        | inl he => rcases he with ⟨k, rfl⟩; exact ⟨k * (k + k - 1), by ring⟩
        | inr ho =>
          rcases ho with ⟨k, rfl⟩
          exact ⟨(2 * k + 1) * k, by rw [show 2 * k + 1 - 1 = 2 * k by omega]; ring⟩
      rw [this, Nat.mul_div_cancel' hdvd]
    exact hmul.symm
  have hpasc : (s + 1).choose 3 = s.choose 2 + s.choose 3 := by
    simpa [add_comm] using Nat.choose_succ_succ s 2
  rw [h2, hpasc]; ring

/-- Elements `y ∈ ZMod M \ S` such that `S ∪ {y}` is no longer Sidon. -/
noncomputable def badSidonExt (M : ℕ) [NeZero M] (S : Finset (ZMod M)) : Finset (ZMod M) := by
  classical
  exact (univ \ S).filter (fun y => ¬ IsSidon M (insert y S))

/-- **Maximal-Sidon-Subset Lemma**: For odd `M` and any Sidon set `S ⊆ ZMod M` of size `s`,
`|{y ∈ ZMod M \ S : S ∪ {y} is not Sidon}| ≤ 3 * C(s + 1, 3)`. -/
theorem card_badSidonExt_le {M : ℕ} [NeZero M] (hodd : Odd M)
    (S : Finset (ZMod M)) (hS : IsSidon M S) :
    (badSidonExt M S).card ≤ 3 * (S.card + 1).choose 3 := by
  classical
  let E1 : Finset (ZMod M) := (S.powersetCard 2).image (fun T => invTwoZ M * ∑ x ∈ T, x)
  let E2 : Finset (ZMod M) := S.offDiag.image (fun p => 2 * p.1 - p.2)
  let E3 : Finset (ZMod M) := (S.powersetCard 3).biUnion (fun T => T.image (fun v => (∑ x ∈ T, x) - 2 * v))
  have hmem_E1 : ∀ {b c : ZMod M} {y : ZMod M}, b ∈ S → c ∈ S → b ≠ c →
      (2 : ZMod M) * y = b + c → y ∈ E1 := by
    intro b c y hb hc hbc h2y
    refine mem_image.mpr ⟨{b, c}, mem_powersetCard.mpr ⟨fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption,
      by simp [hbc]⟩, ?_⟩
    rw [sum_pair_eq hbc, ← h2y]
    calc invTwoZ M * ((2 : ZMod M) * y) = ((2 : ZMod M) * invTwoZ M) * y := by ring
      _ = 1 * y := by rw [two_mul_invTwoZ hodd]
      _ = y := one_mul y
  have hmem_E2 : ∀ {b d : ZMod M} {y : ZMod M}, b ∈ S → d ∈ S → b ≠ d →
      y = 2 * b - d → y ∈ E2 := fun {b d _} hb hd hbd hy =>
    mem_image.mpr ⟨(b, d), mem_offDiag.mpr ⟨hb, hd, hbd⟩, hy.symm⟩
  have hmem_E3 : ∀ {b c d : ZMod M} {y : ZMod M}, b ∈ S → c ∈ S → d ∈ S →
      b ≠ c → b ≠ d → c ≠ d → y = b + c - d → y ∈ E3 := by
    intro b c d y hb hc hd hbc hbd hcd hy
    refine mem_biUnion.mpr ⟨{b, c, d}, mem_powersetCard.mpr ⟨fun x hx => by
      simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption,
      by simp [hbc, hbd, hcd]⟩, mem_image.mpr ⟨d, by simp, ?_⟩⟩
    rw [sum_triple_eq hbc hbd hcd, hy]; ring
  have h1eq : ∀ {y b c d : ZMod M}, y ∉ S → b ∈ S → c ∈ S → d ∈ S → c ≠ d →
      y = b + c - d → y ∈ E2 ∪ E3 := by
    intro y b c d hy hb hc hd hcd heq
    by_cases hbd : b = d
    · exfalso; apply hy; rw [heq, hbd]; simpa using hc
    · by_cases hbc : b = c
      · exact mem_union_left _ (hmem_E2 hb hd hbd (by rw [heq, hbc]; ring))
      · exact mem_union_right _ (hmem_E3 hb hc hd hbc hbd hcd heq)
  have hsub : badSidonExt M S ⊆ E1 ∪ (E2 ∪ E3) := by
    intro y hy
    unfold badSidonExt at hy
    rcases mem_filter.mp hy with ⟨hy_sdiff, hnot⟩
    have hynS : y ∉ S := (mem_sdiff.mp hy_sdiff).2
    unfold IsSidon at hnot
    simp only [Set.InjOn, not_forall] at hnot
    rcases hnot with ⟨⟨a, b⟩, hab, ⟨c, d⟩, hcd, hdiff, hne_pair⟩
    have hab' := Finset.mem_offDiag.mp hab
    have hcd' := Finset.mem_offDiag.mp hcd
    have ha : a = y ∨ a ∈ S := mem_insert.mp hab'.1
    have hb : b = y ∨ b ∈ S := mem_insert.mp hab'.2.1
    have hc : c = y ∨ c ∈ S := mem_insert.mp hcd'.1
    have hd : d = y ∨ d ∈ S := mem_insert.mp hcd'.2.1
    have hab_ne : a ≠ b := hab'.2.2
    have hcd_ne : c ≠ d := hcd'.2.2
    rcases ha with rfl | haS <;> rcases hb with rfl | hbS <;>
    rcases hc with rfl | hcS <;> rcases hd with rfl | hdS
    · exact absurd rfl hab_ne
    · exact absurd rfl hab_ne
    · exact absurd rfl hab_ne
    · exact absurd rfl hab_ne
    · exact absurd rfl hcd_ne
    · exfalso; apply hne_pair; have : b = d := by linear_combination -hdiff
      exact Prod.ext rfl this
    · refine mem_union_left _ ?_
      have h2y : (2 : ZMod M) * d = b + c := by dsimp only at hdiff; linear_combination hdiff
      by_cases hbc : b = c
      · exfalso
        have heq : d = b := two_mul_cancel_odd hodd (by rw [h2y, hbc]; ring)
        exact hynS (heq ▸ hbS)
      · exact hmem_E1 hbS hcS hbc h2y
    · exact mem_union_right _ (h1eq hynS hbS hcS hdS hcd_ne (by linear_combination hdiff))
    · exact absurd rfl hcd_ne
    · refine mem_union_left _ ?_
      have h2y : (2 : ZMod M) * c = a + d := by dsimp only at hdiff; linear_combination -hdiff
      by_cases had : a = d
      · exfalso
        have heq : c = a := two_mul_cancel_odd hodd (by rw [h2y, had]; ring)
        exact hynS (heq ▸ haS)
      · exact hmem_E1 haS hdS had h2y
    · exfalso; apply hne_pair; have : a = c := by linear_combination hdiff
      exact Prod.ext this rfl
    · exact mem_union_right _ (h1eq hynS haS hdS hcS hcd_ne.symm (by linear_combination -hdiff))
    · exact absurd rfl hcd_ne
    · exact mem_union_right _ (h1eq hynS hdS haS hbS hab_ne (by linear_combination -hdiff))
    · exact mem_union_right _ (h1eq hynS hcS hbS haS hab_ne.symm (by linear_combination hdiff))
    · exfalso; apply hne_pair
      exact hS (Finset.mem_offDiag.mpr ⟨haS, hbS, hab_ne⟩) (Finset.mem_offDiag.mpr ⟨hcS, hdS, hcd_ne⟩) hdiff
  have hE1 : E1.card ≤ S.card.choose 2 :=
    (Finset.card_image_le).trans_eq (Finset.card_powersetCard 2 S)
  have hE2 : E2.card ≤ S.card * (S.card - 1) :=
    (Finset.card_image_le).trans_eq (by rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one])
  have hE3 : E3.card ≤ 3 * S.card.choose 3 :=
    calc E3.card
        ≤ ∑ T ∈ S.powersetCard 3, (T.image (fun v => (∑ x ∈ T, x) - 2 * v)).card := Finset.card_biUnion_le
      _ ≤ ∑ T ∈ S.powersetCard 3, T.card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ _T ∈ S.powersetCard 3, 3 := Finset.sum_congr rfl fun T hT => (mem_powersetCard.mp hT).2
      _ = (S.powersetCard 3).card * 3 := by simp
      _ = 3 * S.card.choose 3 := by rw [Finset.card_powersetCard, mul_comm]
  calc (badSidonExt M S).card
      ≤ (E1 ∪ (E2 ∪ E3)).card := Finset.card_le_card hsub
    _ ≤ E1.card + (E2 ∪ E3).card := Finset.card_union_le _ _
    _ ≤ E1.card + (E2.card + E3.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
    _ ≤ S.card.choose 2 + S.card * (S.card - 1) + 3 * S.card.choose 3 := by omega
    _ = 3 * (S.card + 1).choose 3 := L_tight_identity S.card

open Classical in
/-- **Maximal-Sidon Stratum Count Bound**: The number of `a`-subsets `A ⊆ ZMod M` admitting a
maximal Sidon subset `S ⊆ A` of size `s ≤ a` is at most `C(M, s) * C(3 * C(s + 1, 3), a - s)`. -/
theorem card_maxSidon_stratum_le {M s a : ℕ} [NeZero M] (hodd : Odd M) (hsa : s ≤ a) :
    ((univ.powersetCard a).filter (fun A : Finset (ZMod M) =>
      ∃ S ⊆ A, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A \ S, ¬ IsSidon M (insert y S))).card ≤
    M.choose s * (3 * (s + 1).choose 3).choose (a - s) := by
  let sidSets := (univ.powersetCard s).filter (IsSidon M)
  let cover := sidSets.biUnion (fun S => ((badSidonExt M S).powersetCard (a - s)).image (fun R => S ∪ R))
  have hsub : ((univ.powersetCard a).filter (fun A : Finset (ZMod M) =>
      ∃ S ⊆ A, S.card = s ∧ IsSidon M S ∧ ∀ y ∈ A \ S, ¬ IsSidon M (insert y S))) ⊆ cover := by
    intro A hA
    rcases mem_filter.mp hA with ⟨hAa, S, hSA, hSc, hSid, hmax⟩
    have hAcard : A.card = a := (mem_powersetCard.mp hAa).2
    refine mem_biUnion.mpr ⟨S, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hSc⟩, hSid⟩,
      mem_image.mpr ⟨A \ S, mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.union_sdiff_of_subset hSA⟩⟩
    · intro y hy
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hy).2⟩, hmax y hy⟩
    · have := Finset.card_sdiff_add_card_eq_card hSA
      omega
  calc _ ≤ cover.card := Finset.card_le_card hsub
    _ ≤ ∑ S ∈ sidSets, (((badSidonExt M S).powersetCard (a - s)).image (fun R => S ∪ R)).card :=
          Finset.card_biUnion_le
    _ ≤ ∑ S ∈ sidSets, ((badSidonExt M S).powersetCard (a - s)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ S ∈ sidSets, (badSidonExt M S).card.choose (a - s) :=
          Finset.sum_congr rfl fun _ _ => Finset.card_powersetCard _ _
    _ ≤ ∑ _S ∈ sidSets, (3 * (s + 1).choose 3).choose (a - s) :=
          Finset.sum_le_sum fun S hS => by
            have hSc : S.card = s := (mem_powersetCard.mp (mem_filter.mp hS).1).2
            have hle := card_badSidonExt_le hodd S (mem_filter.mp hS).2
            rw [hSc] at hle
            exact Nat.choose_le_choose (a - s) hle
    _ = sidSets.card * (3 * (s + 1).choose 3).choose (a - s) := by simp
    _ ≤ M.choose s * (3 * (s + 1).choose 3).choose (a - s) := by
          refine Nat.mul_le_mul_right _ ?_
          have h1 : sidSets.card ≤ ((univ : Finset (ZMod M)).powersetCard s).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
          simpa [Finset.card_powersetCard, ZMod.card] using h1

/-! ### Section 2: General Finset Bonferroni & Sound Polygon Pair/Triple Bounds -/

/-- Sum of pairwise intersection sizes over all unordered pairs in a list of finite sets. -/
def pairInterSum {α : Type*} [DecidableEq α] : List (Finset α) → ℕ
  | [] => 0
  | A :: rest => (rest.map (fun B => (A ∩ B).card)).sum + pairInterSum rest

private lemma card_inter_foldr_union_le {α : Type*} [DecidableEq α] (A : Finset α) (L : List (Finset α)) :
    (A ∩ L.foldr (· ∪ ·) ∅).card ≤ (L.map (fun B => (A ∩ B).card)).sum := by
  induction L with
  | nil => simp
  | cons B rest ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left ih _)

/-- **First-order Bonferroni inequality** on an arbitrary list of finite sets. -/
theorem list_bonferroni_le {α : Type*} [DecidableEq α] (L : List (Finset α)) :
    (L.map Finset.card).sum ≤ (L.foldr (· ∪ ·) ∅).card + pairInterSum L := by
  induction L with
  | nil => simp [pairInterSum]
  | cons A rest ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, pairInterSum]
    have hunion := Finset.card_union_add_card_inter A (rest.foldr (· ∪ ·) ∅)
    have hinter := card_inter_foldr_union_le A rest
    omega

/-- Exact Polygon 1-Factorization Pair Bonferroni upper bound. -/
def P2Poly (M f0 d : ℕ) : ℕ :=
  (M - f0) * (M - 2 * f0 - d) + (f0 * f0 - f0) + d * f0

/-- Sound exact 5-set Polygon 1-Factorization Triple Bonferroni upper bound
(using only the 5 real forbidden sets `A1, A2, A3, S3a, S3b`). -/
def P3Poly (M f0 d : ℕ) : ℕ :=
  P2Poly M f0 d * (M - 3 * f0 - 2 * d) +
  (f0 * f0 - f0) * (3 * (M - f0)) +
  d * f0 * (4 * (M - f0)) +
  d * d * (M - f0)

private lemma card_image_sub_const {M : ℕ} (S : Finset (ZMod M)) (c : ZMod M) :
    (S.image (fun u => u - c)).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h => by linear_combination h

private lemma card_image_add_const {M : ℕ} (S : Finset (ZMod M)) (c : ZMod M) :
    (S.image (fun b => b + c)).card = S.card :=
  Finset.card_image_of_injective _ fun _ _ h => by linear_combination h

private lemma card_valid_avoid_le {M f0 : ℕ} [NeZero M] (F0 : Finset (ZMod M)) (hF0 : F0.card = f0)
    (b0 : ZMod M) (S : Finset (ZMod M)) (hS : ∀ y ∈ S, y + b0 ∉ F0) :
    S.card ≤ M - f0 := by
  have hsub : S.image (fun y => y + b0) ⊆ univ \ F0 := fun z hz => by
    rcases mem_image.mp hz with ⟨y, hy, rfl⟩
    exact mem_sdiff.mpr ⟨mem_univ _, hS y hy⟩
  have hcard : (S.image (fun y => y + b0)).card = S.card := card_image_add_const S b0
  have hsd : (univ \ F0).card = M - f0 := by
    rw [Finset.card_sdiff_of_subset (subset_univ F0), Finset.card_univ, ZMod.card, hF0]
  rw [← hcard, ← hsd]
  exact Finset.card_le_card hsub

/-- General helper: count pairs `(w, u1, u2)` with `w ∈ W`, `u1, u2 ∈ F0`, `u1 - u2 = φ w`
where `φ` is injective and `u1 ≠ u2` for all matches. -/
private lemma sum_inter_shift_self_le {α : Type*} [DecidableEq α] {M f0 : ℕ} [NeZero M]
    (W : Finset α) (F0 : Finset (ZMod M)) (hF0 : F0.card = f0)
    (a b : α → ZMod M) (hinj : Set.InjOn (fun w => b w - a w) (W : Set α))
    (hne : ∀ w ∈ W, a w ≠ b w) :
    ∑ w ∈ W, ((F0.image (fun u => u - a w)) ∩ (F0.image (fun u => u - b w))).card ≤ f0 * f0 - f0 := by
  let pairs := W.biUnion fun w =>
    ((F0.image (fun u => u - a w)) ∩ (F0.image (fun u => u - b w))).image (fun z => (w, z))
  have hsum_eq : ∑ w ∈ W, ((F0.image (fun u => u - a w)) ∩ (F0.image (fun u => u - b w))).card =
      pairs.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w _ => (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
    · intro w1 _ w2 _ hne12
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne12 (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hcard_le : pairs.card ≤ F0.offDiag.card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (p.2 + b p.1, p.2 + a p.1))
      (fun p hp => ?_)
      (fun p1 hp1 p2 hp2 heq => ?_)
    · rcases mem_biUnion.mp hp with ⟨w, hw, hz⟩
      rcases mem_image.mp hz with ⟨z, hzi, rfl⟩
      rcases mem_inter.mp hzi with ⟨h1, h2⟩
      rcases mem_image.mp h1 with ⟨u1, hu1, hz1⟩
      rcases mem_image.mp h2 with ⟨u2, hu2, hz2⟩
      have he1 : z + a w = u1 := by linear_combination -hz1
      have he2 : z + b w = u2 := by linear_combination -hz2
      dsimp only
      exact Finset.mem_offDiag.mpr ⟨he2 ▸ hu2, he1 ▸ hu1, fun h => by
        dsimp only at h
        exact hne w hw (by linear_combination -h)⟩
    · rcases mem_biUnion.mp hp1 with ⟨w1, hw1, hz1⟩
      rcases mem_image.mp hz1 with ⟨z1, _, rfl⟩
      rcases mem_biUnion.mp hp2 with ⟨w2, hw2, hz2⟩
      rcases mem_image.mp hz2 with ⟨z2, _, rfl⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      have hw_eq : w1 = w2 := hinj hw1 hw2 (by linear_combination h1 - h2)
      subst hw_eq
      exact Prod.ext rfl (by linear_combination h2)
  rw [Finset.offDiag_card, hF0] at hcard_le
  exact hcard_le

/-- General helper: sum of `|(F0 - a(w)) ∩ (B + c(w))|` when `w ↦ c(w) + a(w)` is injective on `W`. -/
private lemma sum_inter_shift_cross_le {α : Type*} [DecidableEq α] {M f0 d : ℕ} [NeZero M]
    (W : Finset α) (F0 B : Finset (ZMod M)) (hF0 : F0.card = f0) (hB : B.card = d)
    (a c : α → ZMod M) (hinj : Set.InjOn (fun w => a w + c w) (W : Set α)) :
    ∑ w ∈ W, ((F0.image (fun u => u - a w)) ∩ (B.image (fun b => b + c w))).card ≤ d * f0 := by
  let pairs := W.biUnion fun w =>
    ((F0.image (fun u => u - a w)) ∩ (B.image (fun b => b + c w))).image (fun z => (w, z))
  have hsum_eq : ∑ w ∈ W, ((F0.image (fun u => u - a w)) ∩ (B.image (fun b => b + c w))).card =
      pairs.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w _ => (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
    · intro w1 _ w2 _ hne12
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne12 (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hcard_le : pairs.card ≤ (B ×ˢ F0).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (p.2 - c p.1, p.2 + a p.1))
      (fun p hp => ?_)
      (fun p1 hp1 p2 hp2 heq => ?_)
    · rcases mem_biUnion.mp hp with ⟨w, _, hz⟩
      rcases mem_image.mp hz with ⟨z, hzi, rfl⟩
      rcases mem_inter.mp hzi with ⟨h1, h2⟩
      rcases mem_image.mp h1 with ⟨u, hu, hz1⟩
      rcases mem_image.mp h2 with ⟨b, hb, hz2⟩
      dsimp only
      exact mem_product.mpr ⟨by rwa [show z - c w = b by linear_combination -hz2],
                             by rwa [show z + a w = u by linear_combination -hz1]⟩
    · rcases mem_biUnion.mp hp1 with ⟨w1, hw1, hz1⟩
      rcases mem_image.mp hz1 with ⟨z1, _, rfl⟩
      rcases mem_biUnion.mp hp2 with ⟨w2, hw2, hz2⟩
      rcases mem_image.mp hz2 with ⟨z2, _, rfl⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      have hw_eq : w1 = w2 := hinj hw1 hw2 (by linear_combination h2 - h1)
      subst hw_eq
      exact Prod.ext rfl (by linear_combination h1)
  rw [Finset.card_product, hB, hF0] at hcard_le
  exact hcard_le

/-- General helper: sum of `|(B1 + c1(w)) ∩ (B2 + c2(w))|` when `w ↦ c2(w) - c1(w)` is injective on `W`. -/
private lemma sum_inter_cross_cross_le {α : Type*} [DecidableEq α] {M d1 d2 : ℕ} [NeZero M]
    (W : Finset α) (B1 B2 : Finset (ZMod M)) (hB1 : B1.card = d1) (hB2 : B2.card = d2)
    (c1 c2 : α → ZMod M) (hinj : Set.InjOn (fun w => c2 w - c1 w) (W : Set α)) :
    ∑ w ∈ W, ((B1.image (fun b => b + c1 w)) ∩ (B2.image (fun b => b + c2 w))).card ≤ d1 * d2 := by
  let pairs := W.biUnion fun w =>
    ((B1.image (fun b => b + c1 w)) ∩ (B2.image (fun b => b + c2 w))).image (fun z => (w, z))
  have hsum_eq : ∑ w ∈ W, ((B1.image (fun b => b + c1 w)) ∩ (B2.image (fun b => b + c2 w))).card =
      pairs.card := by
    rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun w _ => (Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
    · intro w1 _ w2 _ hne12
      exact Finset.disjoint_left.mpr fun p h1 h2 => by
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, heq⟩
        exact hne12 (Prod.mk.inj heq).1.symm
  rw [hsum_eq]
  have hcard_le : pairs.card ≤ (B1 ×ˢ B2).card := by
    refine Finset.card_le_card_of_injOn
      (fun p => (p.2 - c1 p.1, p.2 - c2 p.1))
      (fun p hp => ?_)
      (fun p1 hp1 p2 hp2 heq => ?_)
    · rcases mem_biUnion.mp hp with ⟨w, _, hz⟩
      rcases mem_image.mp hz with ⟨z, hzi, rfl⟩
      rcases mem_inter.mp hzi with ⟨h1, h2⟩
      rcases mem_image.mp h1 with ⟨b1, hb1, hz1⟩
      rcases mem_image.mp h2 with ⟨b2, hb2, hz2⟩
      dsimp only
      exact mem_product.mpr ⟨by rwa [show z - c1 w = b1 by linear_combination -hz1],
                             by rwa [show z - c2 w = b2 by linear_combination -hz2]⟩
    · rcases mem_biUnion.mp hp1 with ⟨w1, hw1, hz1⟩
      rcases mem_image.mp hz1 with ⟨z1, _, rfl⟩
      rcases mem_biUnion.mp hp2 with ⟨w2, hw2, hz2⟩
      rcases mem_image.mp hz2 with ⟨z2, _, rfl⟩
      have h1 := (Prod.mk.inj heq).1
      have h2 := (Prod.mk.inj heq).2
      have hw_eq : w1 = w2 := hinj hw1 hw2 (by linear_combination h1 - h2)
      subst hw_eq
      exact Prod.ext rfl (by linear_combination h1)
  rw [Finset.card_product, hB1, hB2] at hcard_le
  exact hcard_le

/-- **Polygon 1-Factorization Pair Bonferroni Bound (`P2Poly`)** for odd `M`. -/
theorem card_poly_pair_bonferroni_le {M f0 d : ℕ} [NeZero M] (hodd : Odd M)
    (F0 By : Finset (ZMod M)) (hF0 : F0.card = f0) (hBy : By.card = d)
    (hsize : 2 * f0 + d ≤ M) (c1 : ZMod M) (hBy_ne : By.Nonempty) :
    let ValidY := univ.filter (fun y : ZMod M => y ≠ c1 ∧ ∀ b ∈ By, y + b ∉ F0)
    let S1 := F0.image (fun u => u - c1)
    let S2 := fun y : ZMod M => F0.image (fun u => u - y)
    let S3 := fun y : ZMod M => By.image (fun b => b + (y - c1))
    ∑ y ∈ ValidY, (M - (S1 ∪ S2 y ∪ S3 y).card) ≤ P2Poly M f0 d := by
  intro ValidY S1 S2 S3
  obtain ⟨b0, hb0⟩ := hBy_ne
  have hY_le : ValidY.card ≤ M - f0 :=
    card_valid_avoid_le F0 hF0 b0 ValidY fun y hy => (mem_filter.mp hy).2.2 b0 hb0
  have hstep : ∀ y ∈ ValidY, M - (S1 ∪ S2 y ∪ S3 y).card ≤
      (M - 2 * f0 - d) + (S1 ∩ S2 y).card + (S1 ∩ S3 y).card + (S2 y ∩ S3 y).card := by
    intro y _
    have hb := list_bonferroni_le [S1, S2 y, S3 y]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil,
      pairInterSum, Finset.union_empty, add_zero] at hb
    have h1 : S1.card = f0 := (card_image_sub_const F0 c1).trans hF0
    have h2 : (S2 y).card = f0 := (card_image_sub_const F0 y).trans hF0
    have h3 : (S3 y).card = d := (card_image_add_const By (y - c1)).trans hBy
    rw [h1, h2, h3, ← Finset.union_assoc] at hb
    omega
  have h12 : ∑ y ∈ ValidY, (S1 ∩ S2 y).card ≤ f0 * f0 - f0 :=
    sum_inter_shift_self_le ValidY F0 hF0 (fun _ => c1) (fun y => y)
      (fun _ _ _ _ h => by linear_combination h)
      (fun y hy => (mem_filter.mp hy).2.1.symm)
  have h13 : ∑ y ∈ ValidY, (S1 ∩ S3 y).card = 0 := by
    refine Finset.sum_eq_zero fun y hy => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_)
    intro z hz
    rcases mem_inter.mp hz with ⟨hz1, hz3⟩
    rcases mem_image.mp hz1 with ⟨u, hu, hu_eq⟩
    rcases mem_image.mp hz3 with ⟨b, hb, hb_eq⟩
    have : y + b = u := by linear_combination hb_eq - hu_eq
    exact (mem_filter.mp hy).2.2 b hb (this ▸ hu)
  have h23 : ∑ y ∈ ValidY, (S2 y ∩ S3 y).card ≤ d * f0 :=
    sum_inter_shift_cross_le ValidY F0 By hF0 hBy (fun y => y) (fun y => y - c1)
      (fun y1 _ y2 _ h => two_mul_cancel_odd hodd (by linear_combination h))
  calc ∑ y ∈ ValidY, (M - (S1 ∪ S2 y ∪ S3 y).card)
      ≤ ∑ y ∈ ValidY, ((M - 2 * f0 - d) + (S1 ∩ S2 y).card + (S1 ∩ S3 y).card + (S2 y ∩ S3 y).card) :=
          Finset.sum_le_sum hstep
    _ = ValidY.card * (M - 2 * f0 - d) + ∑ y ∈ ValidY, (S1 ∩ S2 y).card +
          ∑ y ∈ ValidY, (S1 ∩ S3 y).card + ∑ y ∈ ValidY, (S2 y ∩ S3 y).card := by
          simp [Finset.sum_add_distrib, Finset.sum_const]
    _ ≤ (M - f0) * (M - 2 * f0 - d) + (f0 * f0 - f0) + 0 + d * f0 := by
          rw [h13]
          have := Nat.mul_le_mul_right (M - 2 * f0 - d) hY_le
          omega
    _ = P2Poly M f0 d := by unfold P2Poly; omega

/-- Helper: sum over `ValidYZ` bounded by `(M - f0)` times a fiber bound depending only on `y`. -/
private lemma sum_over_validYZ_y {M f0 : ℕ} [NeZero M] (F0 : Finset (ZMod M)) (hF0 : F0.card = f0)
    (b0 : ZMod M) (ValidYZ : Finset (ZMod M × ZMod M))
    (hz_av : ∀ p ∈ ValidYZ, p.2 + b0 ∉ F0)
    (g : ZMod M → ℕ) :
    ∑ p ∈ ValidYZ, g p.1 ≤ (M - f0) * ∑ y ∈ ValidYZ.image Prod.fst, g y := by
  let Ys := ValidYZ.image Prod.fst
  have hfib : ∑ p ∈ ValidYZ, g p.1 = ∑ y ∈ Ys, (ValidYZ.filter (fun p => p.1 = y)).card * g y := by
    have hbij : ValidYZ = Ys.biUnion (fun y => ValidYZ.filter (fun p => p.1 = y)) := by
      ext p; simp only [mem_biUnion, mem_filter, Ys, mem_image]
      constructor
      · intro hp; exact ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    conv_lhs => rw [hbij]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], Finset.sum_const, smul_eq_mul]
    · intro y1 _ y2 _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => Nat.mul_le_mul_right (g y) ?_
  have hcard : (ValidYZ.filter (fun p => p.1 = y)).card = ((ValidYZ.filter (fun p => p.1 = y)).image Prod.snd).card :=
    (Finset.card_image_of_injOn fun p1 h1 p2 h2 hs =>
      Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) hs).symm
  rw [hcard]
  exact card_valid_avoid_le F0 hF0 b0 _ fun z hz => by
    rcases mem_image.mp hz with ⟨p, hp, rfl⟩
    exact hz_av p (mem_filter.mp hp).1

/-- Helper: sum over `ValidYZ` bounded by `(M - f0)` times a fiber bound depending only on `z`. -/
private lemma sum_over_validYZ_z {M f0 : ℕ} [NeZero M] (F0 : Finset (ZMod M)) (hF0 : F0.card = f0)
    (b0 : ZMod M) (ValidYZ : Finset (ZMod M × ZMod M))
    (hy_av : ∀ p ∈ ValidYZ, p.1 + b0 ∉ F0)
    (g : ZMod M → ℕ) :
    ∑ p ∈ ValidYZ, g p.2 ≤ (M - f0) * ∑ z ∈ ValidYZ.image Prod.snd, g z := by
  let Zs := ValidYZ.image Prod.snd
  have hfib : ∑ p ∈ ValidYZ, g p.2 = ∑ z ∈ Zs, (ValidYZ.filter (fun p => p.2 = z)).card * g z := by
    have hbij : ValidYZ = Zs.biUnion (fun z => ValidYZ.filter (fun p => p.2 = z)) := by
      ext p; simp only [mem_biUnion, mem_filter, Zs, mem_image]
      constructor
      · intro hp; exact ⟨p.2, ⟨p, hp, rfl⟩, hp, rfl⟩
      · rintro ⟨_, _, hp, _⟩; exact hp
    conv_lhs => rw [hbij]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2], Finset.sum_const, smul_eq_mul]
    · intro z1 _ z2 _ hne
      exact Finset.disjoint_left.mpr fun p h1 h2 =>
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hfib, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => Nat.mul_le_mul_right (g z) ?_
  have hcard : (ValidYZ.filter (fun p => p.2 = z)).card = ((ValidYZ.filter (fun p => p.2 = z)).image Prod.fst).card :=
    (Finset.card_image_of_injOn fun p1 h1 p2 h2 hf =>
      Prod.ext hf ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)).symm
  rw [hcard]
  exact card_valid_avoid_le F0 hF0 b0 _ fun y hy => by
    rcases mem_image.mp hy with ⟨p, hp, rfl⟩
    exact hy_av p (mem_filter.mp hp).1

/-- Helper: sum over `ValidYZ` fibered by `y` for a bound that holds on each fixed-`y` slice. -/
private lemma sum_over_validYZ_fibY_le {M f0 B : ℕ} [NeZero M] (F0 : Finset (ZMod M)) (hF0 : F0.card = f0)
    (b0 : ZMod M) (ValidYZ : Finset (ZMod M × ZMod M))
    (hy_av : ∀ p ∈ ValidYZ, p.1 + b0 ∉ F0)
    (h : ZMod M × ZMod M → ℕ)
    (hfib : ∀ y ∈ ValidYZ.image Prod.fst, ∑ p ∈ ValidYZ.filter (fun p => p.1 = y), h p ≤ B) :
    ∑ p ∈ ValidYZ, h p ≤ B * (M - f0) := by
  let Ys := ValidYZ.image Prod.fst
  have hY_le : Ys.card ≤ M - f0 :=
    card_valid_avoid_le F0 hF0 b0 Ys fun y hy => by
      rcases mem_image.mp hy with ⟨p, hp, rfl⟩; exact hy_av p hp
  have hbij : ValidYZ = Ys.biUnion (fun y => ValidYZ.filter (fun p => p.1 = y)) := by
    ext p; simp only [mem_biUnion, mem_filter, Ys, mem_image]
    constructor
    · intro hp; exact ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩
    · rintro ⟨_, _, hp, _⟩; exact hp
  calc ∑ p ∈ ValidYZ, h p
      = ∑ y ∈ Ys, ∑ p ∈ ValidYZ.filter (fun p => p.1 = y), h p := by
          conv_lhs => rw [hbij]
          exact Finset.sum_biUnion fun y1 _ y2 _ hne =>
            Finset.disjoint_left.mpr fun p h1 h2 =>
              hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    _ ≤ ∑ _y ∈ Ys, B := Finset.sum_le_sum hfib
    _ = Ys.card * B := by simp
    _ ≤ (M - f0) * B := Nat.mul_le_mul_right B hY_le
    _ = B * (M - f0) := mul_comm _ _

/-- Main-term cardinality bound for `card_poly_triple_bonferroni_aux`. -/
private lemma poly_triple_main_le {M f0 d : ℕ} [NeZero M] (hodd : Odd M)
    (F0 By Bz : Finset (ZMod M)) (hF0 : F0.card = f0) (hBy : By.card = d)
    (hsize : 3 * f0 + 2 * d ≤ M) (a1 c1 : ZMod M) (hc1y : c1 ∈ By) (hc1z : c1 ∈ Bz)
    (ValidYZ : Finset (ZMod M × ZMod M))
    (hV : ∀ p ∈ ValidYZ,
      p.1 ≠ c1 ∧ p.1 ≠ a1 ∧ p.2 ≠ a1 ∧ p.1 ≠ p.2 ∧
      (∀ b ∈ By, p.1 + b ∉ F0) ∧ (∀ b ∈ Bz, p.2 + b ∉ F0) ∧
      p.2 + p.1 ∉ F0 ∧ (∀ b ∈ By, p.2 + c1 ≠ p.1 + b)) :
    ValidYZ.card ≤ P2Poly M f0 d := by
  let ValidY := univ.filter (fun y : ZMod M => y ≠ c1 ∧ ∀ b ∈ By, y + b ∉ F0)
  let S1 := F0.image (fun u => u - c1)
  let S2 := fun y : ZMod M => F0.image (fun u => u - y)
  let S3 := fun y : ZMod M => By.image (fun b => b + (y - c1))
  have hsub : ValidYZ ⊆ ValidY.biUnion fun y => (univ \ (S1 ∪ S2 y ∪ S3 y)).image (fun z => (y, z)) := by
    intro p hp
    rcases hV p hp with ⟨h1, _, _, _, h5, h6, h7, h8⟩
    refine mem_biUnion.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, h1, h5⟩,
      mem_image.mpr ⟨p.2, mem_sdiff.mpr ⟨mem_univ _, ?_⟩, rfl⟩⟩
    intro hmem
    simp only [mem_union] at hmem
    rcases hmem with (h1' | h2') | h3'
    · rcases mem_image.mp h1' with ⟨u, hu, he⟩
      exact h6 c1 hc1z (by rwa [show p.2 + c1 = u by linear_combination -he])
    · rcases mem_image.mp h2' with ⟨u, hu, he⟩
      exact h7 (by rwa [show p.2 + p.1 = u by linear_combination -he])
    · rcases mem_image.mp h3' with ⟨b, hb, he⟩
      exact h8 b hb (by linear_combination -he)
  have hcard_le : ValidYZ.card ≤ ∑ y ∈ ValidY, (M - (S1 ∪ S2 y ∪ S3 y).card) := by
    calc ValidYZ.card
        ≤ (ValidY.biUnion fun y => (univ \ (S1 ∪ S2 y ∪ S3 y)).image (fun z => (y, z))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ y ∈ ValidY, ((univ \ (S1 ∪ S2 y ∪ S3 y)).image (fun z => (y, z))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ y ∈ ValidY, (univ \ (S1 ∪ S2 y ∪ S3 y)).card :=
            Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ = ∑ y ∈ ValidY, (M - (S1 ∪ S2 y ∪ S3 y).card) :=
            Finset.sum_congr rfl fun y _ => by
              rw [Finset.card_sdiff_of_subset (subset_univ _), Finset.card_univ, ZMod.card]
  exact hcard_le.trans (card_poly_pair_bonferroni_le hodd F0 By hF0 hBy (by omega) c1 ⟨c1, hc1y⟩)

/-- Pairwise-intersection sums for the 5-set Polygon triple Bonferroni bound (groups `A1..A3, S3a..S3b`). -/
private lemma poly_triple_pairs_AA_le {M f0 : ℕ} [NeZero M]
    (F0 By Bz : Finset (ZMod M)) (hF0 : F0.card = f0) (a1 c1 : ZMod M)
    (hc1y : c1 ∈ By) (hc1z : c1 ∈ Bz)
    (ValidYZ : Finset (ZMod M × ZMod M))
    (hV : ∀ p ∈ ValidYZ,
      p.1 ≠ c1 ∧ p.1 ≠ a1 ∧ p.2 ≠ a1 ∧ p.1 ≠ p.2 ∧
      (∀ b ∈ By, p.1 + b ∉ F0) ∧ (∀ b ∈ Bz, p.2 + b ∉ F0) ∧
      p.2 + p.1 ∉ F0 ∧ (∀ b ∈ By, p.2 + c1 ≠ p.1 + b)) :
    let A1 := F0.image (fun u => u - a1)
    let A2 := fun y : ZMod M => F0.image (fun u => u - y)
    let A3 := fun z : ZMod M => F0.image (fun u => u - z)
    (∑ p ∈ ValidYZ, (A1 ∩ A2 p.1).card) +
    (∑ p ∈ ValidYZ, (A1 ∩ A3 p.2).card) +
    (∑ p ∈ ValidYZ, (A2 p.1 ∩ A3 p.2).card) ≤ (f0 * f0 - f0) * (3 * (M - f0)) := by
  intro A1 A2 A3
  have hy_av : ∀ p ∈ ValidYZ, p.1 + c1 ∉ F0 := fun p hp => (hV p hp).2.2.2.2.1 c1 hc1y
  have hz_av : ∀ p ∈ ValidYZ, p.2 + c1 ∉ F0 := fun p hp => (hV p hp).2.2.2.2.2.1 c1 hc1z
  have s12 : ∑ p ∈ ValidYZ, (A1 ∩ A2 p.1).card ≤ (f0 * f0 - f0) * (M - f0) := by
    rw [mul_comm]
    refine (sum_over_validYZ_y F0 hF0 c1 ValidYZ hz_av (fun y => (A1 ∩ A2 y).card)).trans
      (Nat.mul_le_mul_left _ ?_)
    dsimp only [A1, A2]
    exact sum_inter_shift_self_le (ValidYZ.image Prod.fst) F0 hF0 (fun _ => a1) (fun y => y)
      (fun _ _ _ _ h => by linear_combination h)
      (fun y hy => by rcases mem_image.mp hy with ⟨p, hp, rfl⟩; exact (hV p hp).2.1.symm)
  have s13 : ∑ p ∈ ValidYZ, (A1 ∩ A3 p.2).card ≤ (f0 * f0 - f0) * (M - f0) := by
    rw [mul_comm]
    refine (sum_over_validYZ_z F0 hF0 c1 ValidYZ hy_av (fun z => (A1 ∩ A3 z).card)).trans
      (Nat.mul_le_mul_left _ ?_)
    dsimp only [A1, A3]
    exact sum_inter_shift_self_le (ValidYZ.image Prod.snd) F0 hF0 (fun _ => a1) (fun z => z)
      (fun _ _ _ _ h => by linear_combination h)
      (fun z hz => by rcases mem_image.mp hz with ⟨p, hp, rfl⟩; exact (hV p hp).2.2.1.symm)
  have s23 : ∑ p ∈ ValidYZ, (A2 p.1 ∩ A3 p.2).card ≤ (f0 * f0 - f0) * (M - f0) :=
    sum_over_validYZ_fibY_le F0 hF0 c1 ValidYZ hy_av (fun p => (A2 p.1 ∩ A3 p.2).card) fun y _ => by
      dsimp only [A2, A3]
      exact sum_inter_shift_self_le (ValidYZ.filter (fun p => p.1 = y)) F0 hF0 (fun p => p.1) (fun p => p.2)
        (fun p1 h1 p2 h2 h => Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          (by dsimp only at h; have he := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm; rw [he] at h; linear_combination h))
        (fun p hp => (hV p (mem_filter.mp hp).1).2.2.2.1)
  calc _ ≤ (f0 * f0 - f0) * (M - f0) + (f0 * f0 - f0) * (M - f0) + (f0 * f0 - f0) * (M - f0) :=
          Nat.add_le_add (Nat.add_le_add s12 s13) s23
    _ = (f0 * f0 - f0) * (3 * (M - f0)) := by ring

private lemma poly_triple_pairs_AS_le {M f0 d : ℕ} [NeZero M] (hodd : Odd M)
    (F0 By Bz : Finset (ZMod M)) (hF0 : F0.card = f0) (hBy : By.card = d) (hBz : Bz.card = d)
    (a1 c1 : ZMod M) (hc1y : c1 ∈ By) (hc1z : c1 ∈ Bz)
    (ValidYZ : Finset (ZMod M × ZMod M))
    (hV : ∀ p ∈ ValidYZ,
      p.1 ≠ c1 ∧ p.1 ≠ a1 ∧ p.2 ≠ a1 ∧ p.1 ≠ p.2 ∧
      (∀ b ∈ By, p.1 + b ∉ F0) ∧ (∀ b ∈ Bz, p.2 + b ∉ F0) ∧
      p.2 + p.1 ∉ F0 ∧ (∀ b ∈ By, p.2 + c1 ≠ p.1 + b)) :
    let A1 := F0.image (fun u => u - a1)
    let A2 := fun y : ZMod M => F0.image (fun u => u - y)
    let A3 := fun z : ZMod M => F0.image (fun u => u - z)
    let S3a := fun y : ZMod M => By.image (fun b => b + (y - a1))
    let S3b := fun z : ZMod M => Bz.image (fun b => b + (z - a1))
    (∑ p ∈ ValidYZ, (A1 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A1 ∩ S3b p.2).card) +
    (∑ p ∈ ValidYZ, (A2 p.1 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A2 p.1 ∩ S3b p.2).card) +
    (∑ p ∈ ValidYZ, (A3 p.2 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A3 p.2 ∩ S3b p.2).card) +
    (∑ p ∈ ValidYZ, (S3a p.1 ∩ S3b p.2).card) ≤ d * f0 * (4 * (M - f0)) + d * d * (M - f0) := by
  intro A1 A2 A3 S3a S3b
  have hy_av : ∀ p ∈ ValidYZ, p.1 + c1 ∉ F0 := fun p hp => (hV p hp).2.2.2.2.1 c1 hc1y
  have hz_av : ∀ p ∈ ValidYZ, p.2 + c1 ∉ F0 := fun p hp => (hV p hp).2.2.2.2.2.1 c1 hc1z
  have s14 : ∑ p ∈ ValidYZ, (A1 ∩ S3a p.1).card = 0 :=
    Finset.sum_eq_zero fun p hp => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
      rcases mem_inter.mp hz with ⟨h1, h4⟩
      rcases mem_image.mp h1 with ⟨u, hu, he1⟩
      rcases mem_image.mp h4 with ⟨b, hb, he4⟩
      exact (hV p hp).2.2.2.2.1 b hb (by rwa [show p.1 + b = u by linear_combination he4 - he1]))
  have s15 : ∑ p ∈ ValidYZ, (A1 ∩ S3b p.2).card = 0 :=
    Finset.sum_eq_zero fun p hp => Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => by
      rcases mem_inter.mp hz with ⟨h1, h5⟩
      rcases mem_image.mp h1 with ⟨u, hu, he1⟩
      rcases mem_image.mp h5 with ⟨b, hb, he5⟩
      exact (hV p hp).2.2.2.2.2.1 b hb (by rwa [show p.2 + b = u by linear_combination he5 - he1]))
  have s24 : ∑ p ∈ ValidYZ, (A2 p.1 ∩ S3a p.1).card ≤ d * f0 * (M - f0) := by
    rw [mul_comm]
    refine (sum_over_validYZ_y F0 hF0 c1 ValidYZ hz_av (fun y => (A2 y ∩ S3a y).card)).trans
      (Nat.mul_le_mul_left _ ?_)
    dsimp only [A2, S3a]
    exact sum_inter_shift_cross_le (ValidYZ.image Prod.fst) F0 By hF0 hBy (fun y => y) (fun y => y - a1)
      (fun _ _ _ _ h => two_mul_cancel_odd hodd (by linear_combination h))
  have s25 : ∑ p ∈ ValidYZ, (A2 p.1 ∩ S3b p.2).card ≤ d * f0 * (M - f0) :=
    sum_over_validYZ_fibY_le F0 hF0 c1 ValidYZ hy_av (fun p => (A2 p.1 ∩ S3b p.2).card) fun y _ => by
      dsimp only [A2, S3b]
      exact sum_inter_shift_cross_le (ValidYZ.filter (fun p => p.1 = y)) F0 Bz hF0 hBz (fun p => p.1) (fun p => p.2 - a1)
        (fun p1 h1 p2 h2 h => Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          (by dsimp only at h; have he := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm; rw [he] at h; linear_combination h))
  have s34 : ∑ p ∈ ValidYZ, (A3 p.2 ∩ S3a p.1).card ≤ d * f0 * (M - f0) :=
    sum_over_validYZ_fibY_le F0 hF0 c1 ValidYZ hy_av (fun p => (A3 p.2 ∩ S3a p.1).card) fun y _ => by
      dsimp only [A3, S3a]
      exact sum_inter_shift_cross_le (ValidYZ.filter (fun p => p.1 = y)) F0 By hF0 hBy (fun p => p.2) (fun p => p.1 - a1)
        (fun p1 h1 p2 h2 h => Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          (by dsimp only at h; have he := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm; rw [he] at h; linear_combination h))
  have s35 : ∑ p ∈ ValidYZ, (A3 p.2 ∩ S3b p.2).card ≤ d * f0 * (M - f0) := by
    rw [mul_comm]
    refine (sum_over_validYZ_z F0 hF0 c1 ValidYZ hy_av (fun z => (A3 z ∩ S3b z).card)).trans
      (Nat.mul_le_mul_left _ ?_)
    dsimp only [A3, S3b]
    exact sum_inter_shift_cross_le (ValidYZ.image Prod.snd) F0 Bz hF0 hBz (fun z => z) (fun z => z - a1)
      (fun _ _ _ _ h => two_mul_cancel_odd hodd (by linear_combination h))
  have s45 : ∑ p ∈ ValidYZ, (S3a p.1 ∩ S3b p.2).card ≤ d * d * (M - f0) :=
    sum_over_validYZ_fibY_le F0 hF0 c1 ValidYZ hy_av (fun p => (S3a p.1 ∩ S3b p.2).card) fun y _ => by
      dsimp only [S3a, S3b]
      exact sum_inter_cross_cross_le (ValidYZ.filter (fun p => p.1 = y)) By Bz hBy hBz (fun p => p.1 - a1) (fun p => p.2 - a1)
        (fun p1 h1 p2 h2 h => Prod.ext
          ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm)
          (by dsimp only at h; have he := (mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm; rw [he] at h; linear_combination h))
  rw [s14, s15, zero_add, zero_add]
  calc _ ≤ d * f0 * (M - f0) + d * f0 * (M - f0) + d * f0 * (M - f0) + d * f0 * (M - f0) + d * d * (M - f0) :=
          Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add s24 s25) s34) s35) s45
    _ = d * f0 * (4 * (M - f0)) + d * d * (M - f0) := by ring

/-- Opaque-`ValidYZ` worker for `card_poly_triple_bonferroni_le` (fast elaboration). -/
private lemma card_poly_triple_bonferroni_aux {M f0 d : ℕ} [NeZero M] (hodd : Odd M)
    (F0 By Bz : Finset (ZMod M)) (hF0 : F0.card = f0) (hBy : By.card = d) (hBz : Bz.card = d)
    (hsize : 3 * f0 + 2 * d ≤ M) (a1 c1 : ZMod M) (hc1y : c1 ∈ By) (hc1z : c1 ∈ Bz)
    (ValidYZ : Finset (ZMod M × ZMod M))
    (hV : ∀ p ∈ ValidYZ,
      p.1 ≠ c1 ∧ p.1 ≠ a1 ∧ p.2 ≠ a1 ∧ p.1 ≠ p.2 ∧
      (∀ b ∈ By, p.1 + b ∉ F0) ∧ (∀ b ∈ Bz, p.2 + b ∉ F0) ∧
      p.2 + p.1 ∉ F0 ∧ (∀ b ∈ By, p.2 + c1 ≠ p.1 + b)) :
    let A1 := F0.image (fun u => u - a1)
    let A2 := fun y : ZMod M => F0.image (fun u => u - y)
    let A3 := fun z : ZMod M => F0.image (fun u => u - z)
    let S3a := fun y : ZMod M => By.image (fun b => b + (y - a1))
    let S3b := fun z : ZMod M => Bz.image (fun b => b + (z - a1))
    ∑ p ∈ ValidYZ, (M - (A1 ∪ A2 p.1 ∪ A3 p.2 ∪ S3a p.1 ∪ S3b p.2).card) ≤ P3Poly M f0 d := by
  intro A1 A2 A3 S3a S3b
  have hmain : ValidYZ.card * (M - 3 * f0 - 2 * d) ≤ P2Poly M f0 d * (M - 3 * f0 - 2 * d) :=
    Nat.mul_le_mul_right _ (poly_triple_main_le hodd F0 By Bz hF0 hBy hsize a1 c1 hc1y hc1z ValidYZ hV)
  have hAA := poly_triple_pairs_AA_le F0 By Bz hF0 a1 c1 hc1y hc1z ValidYZ hV
  have hAS := poly_triple_pairs_AS_le hodd F0 By Bz hF0 hBy hBz a1 c1 hc1y hc1z ValidYZ hV
  have hstep : ∀ p ∈ ValidYZ, M - (A1 ∪ A2 p.1 ∪ A3 p.2 ∪ S3a p.1 ∪ S3b p.2).card ≤
      (M - 3 * f0 - 2 * d) +
      ((A1 ∩ A2 p.1).card + (A1 ∩ A3 p.2).card + (A2 p.1 ∩ A3 p.2).card) +
      ((A1 ∩ S3a p.1).card + (A1 ∩ S3b p.2).card + (A2 p.1 ∩ S3a p.1).card + (A2 p.1 ∩ S3b p.2).card +
       (A3 p.2 ∩ S3a p.1).card + (A3 p.2 ∩ S3b p.2).card + (S3a p.1 ∩ S3b p.2).card) := by
    intro p _
    have hb := list_bonferroni_le [A1, A2 p.1, A3 p.2, S3a p.1, S3b p.2]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldr_cons, List.foldr_nil,
      pairInterSum, Finset.union_empty, add_zero] at hb
    have h1 : A1.card = f0 := (card_image_sub_const F0 a1).trans hF0
    have h2 : (A2 p.1).card = f0 := (card_image_sub_const F0 p.1).trans hF0
    have h3 : (A3 p.2).card = f0 := (card_image_sub_const F0 p.2).trans hF0
    have h4 : (S3a p.1).card = d := (card_image_add_const By (p.1 - a1)).trans hBy
    have h5 : (S3b p.2).card = d := (card_image_add_const Bz (p.2 - a1)).trans hBz
    rw [h1, h2, h3, h4, h5] at hb
    simp only [Finset.union_assoc] at hb ⊢
    omega
  calc ∑ p ∈ ValidYZ, (M - (A1 ∪ A2 p.1 ∪ A3 p.2 ∪ S3a p.1 ∪ S3b p.2).card)
      ≤ ∑ p ∈ ValidYZ, ((M - 3 * f0 - 2 * d) +
          ((A1 ∩ A2 p.1).card + (A1 ∩ A3 p.2).card + (A2 p.1 ∩ A3 p.2).card) +
          ((A1 ∩ S3a p.1).card + (A1 ∩ S3b p.2).card + (A2 p.1 ∩ S3a p.1).card + (A2 p.1 ∩ S3b p.2).card +
           (A3 p.2 ∩ S3a p.1).card + (A3 p.2 ∩ S3b p.2).card + (S3a p.1 ∩ S3b p.2).card)) :=
          Finset.sum_le_sum hstep
    _ = ValidYZ.card * (M - 3 * f0 - 2 * d) +
          ((∑ p ∈ ValidYZ, (A1 ∩ A2 p.1).card) + (∑ p ∈ ValidYZ, (A1 ∩ A3 p.2).card) +
           (∑ p ∈ ValidYZ, (A2 p.1 ∩ A3 p.2).card)) +
          ((∑ p ∈ ValidYZ, (A1 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A1 ∩ S3b p.2).card) +
           (∑ p ∈ ValidYZ, (A2 p.1 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A2 p.1 ∩ S3b p.2).card) +
           (∑ p ∈ ValidYZ, (A3 p.2 ∩ S3a p.1).card) + (∑ p ∈ ValidYZ, (A3 p.2 ∩ S3b p.2).card) +
           (∑ p ∈ ValidYZ, (S3a p.1 ∩ S3b p.2).card)) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
    _ ≤ P3Poly M f0 d := by
          unfold P3Poly
          exact (Nat.add_le_add (Nat.add_le_add hmain hAA) hAS).trans_eq (by ring)

/-- **Sound 5-Set Polygon 1-Factorization Triple Bonferroni Bound (`P3Poly`)** for odd `M`. -/
theorem card_poly_triple_bonferroni_le {M f0 d : ℕ} [NeZero M] (hodd : Odd M)
    (F0 By Bz : Finset (ZMod M)) (hF0 : F0.card = f0) (hBy : By.card = d) (hBz : Bz.card = d)
    (hsize : 3 * f0 + 2 * d ≤ M) (a1 c1 : ZMod M) (hc1y : c1 ∈ By) (hc1z : c1 ∈ Bz) :
    let ValidYZ := (univ ×ˢ univ).filter (fun p : ZMod M × ZMod M =>
      p.1 ≠ c1 ∧ p.1 ≠ a1 ∧ p.2 ≠ a1 ∧ p.1 ≠ p.2 ∧
      (∀ b ∈ By, p.1 + b ∉ F0) ∧ (∀ b ∈ Bz, p.2 + b ∉ F0) ∧
      p.2 + p.1 ∉ F0 ∧ (∀ b ∈ By, p.2 + c1 ≠ p.1 + b))
    let A1 := F0.image (fun u => u - a1)
    let A2 := fun y : ZMod M => F0.image (fun u => u - y)
    let A3 := fun z : ZMod M => F0.image (fun u => u - z)
    let S3a := fun y : ZMod M => By.image (fun b => b + (y - a1))
    let S3b := fun z : ZMod M => Bz.image (fun b => b + (z - a1))
    ∑ p ∈ ValidYZ, (M - (A1 ∪ A2 p.1 ∪ A3 p.2 ∪ S3a p.1 ∪ S3b p.2).card) ≤ P3Poly M f0 d :=
  card_poly_triple_bonferroni_aux hodd F0 By Bz hF0 hBy hBz hsize a1 c1 hc1y hc1z _
    (fun _ hp => (mem_filter.mp hp).2)

/-! ### Section 3: Complete Tripartite Disproofs (`K_{5,5,9}`, `K_{5,7,7}`, `K_{4,7,9}`) -/

private lemma choose3m_exact (m : ℕ) : (3 * m).choose m * choose3mDen m = choose3mNum m := by
  induction m with
  | zero => simp [choose3mNum, choose3mDen]
  | succ m ih =>
    calc (3 * (m + 1)).choose (m + 1) * (choose3mDen m * (2 * (m + 1) * (2 * m + 1)))
        = ((3 * (m + 1)).choose (m + 1) * (2 * (m + 1) * (2 * m + 1))) * choose3mDen m := by ring
      _ = ((3 * m).choose m * (3 * (3 * m + 2) * (3 * m + 1))) * choose3mDen m := by
            rw [choose_3m_step_eq m]
      _ = ((3 * m).choose m * choose3mDen m) * (3 * (3 * m + 2) * (3 * m + 1)) := by ring
      _ = choose3mNum m * (3 * (3 * m + 2) * (3 * m + 1)) := by rw [ih]

private lemma choose3mDen_pos (m : ℕ) : 0 < choose3mDen m := by
  induction m with
  | zero => decide
  | succ m ih => exact Nat.mul_pos ih (by positivity)

private lemma lt_choose3m_of_exact {A B m : ℕ}
    (h : A * choose3mDen m < B * choose3mNum m) :
    A < B * (3 * m).choose m := by
  have hd := choose3mDen_pos m
  have hmul : A * choose3mDen m < (B * (3 * m).choose m) * choose3mDen m := by
    calc A * choose3mDen m < B * choose3mNum m := h
      _ = B * ((3 * m).choose m * choose3mDen m) := by rw [choose3m_exact m]
      _ = (B * (3 * m).choose m) * choose3mDen m := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma card_triPart_eq {a b c : ℕ} (p : Fin 3) :
    (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p)).card =
      match p with | 0 => a | 1 => b | 2 => c := by
  fin_cases p
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0)).card =
        (Finset.univ : Finset (Fin a)).card :=
      Finset.card_bij (fun u hu => ⟨u.val, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp [triPart]; simp [i.isLt]⟩,
          by apply Fin.ext; rfl⟩)
    simpa using hbij
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1)).card =
        (Finset.univ : Finset (Fin b)).card :=
      Finset.card_bij (fun u hu => ⟨u.val - a, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun u1 h1 u2 h2 h => by
          have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
          dsimp [triPart] at p1 p2
          have hv := congrArg Fin.val h; dsimp at hv
          apply Fin.ext; split_ifs at p1 p2 <;> omega)
        (fun i _ => ⟨⟨a + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
          dsimp [triPart]; simp [show a + i.val < a + b by omega]⟩,
          by apply Fin.ext; dsimp; omega⟩)
    simpa using hbij
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2)).card =
        (Finset.univ : Finset (Fin c)).card :=
      Finset.card_bij (fun u hu => ⟨u.val - (a + b), by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun u1 h1 u2 h2 h => by
          have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
          dsimp [triPart] at p1 p2
          have hv := congrArg Fin.val h; dsimp at hv
          apply Fin.ext; split_ifs at p1 p2 <;> omega)
        (fun i _ => ⟨⟨a + b + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
          dsimp [triPart]
          rw [if_neg (by omega), if_neg (by omega)]⟩,
          by apply Fin.ext; dsimp; omega⟩)
    simpa using hbij

private lemma card_edges_tripartite (a b c : ℕ) :
    (graphTripartite a b c).edgeFinset.card = a * b + b * c + c * a := by
  have hdeg : ∀ u : Fin (a + b + c), (graphTripartite a b c).degree u =
      match triPart a b c u with | 0 => b + c | 1 => a + c | 2 => a + b := by
    intro u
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
    have hcp := card_triPart_eq (a := a) (b := b) (c := c) (triPart a b c u)
    have hnf : ((graphTripartite a b c).neighborSet u).toFinset =
        Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v) := by
      ext v
      simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, mem_filter, mem_univ, true_and]
      rfl
    rw [hnf]
    have hfin : triPart a b c u = 0 ∨ triPart a b c u = 1 ∨ triPart a b c u = 2 := by
      rcases triPart a b c u with ⟨v, hv⟩
      interval_cases v
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    rcases hfin with hp | hp | hp <;> (rw [hp] at hsum hcp ⊢; dsimp only at hcp ⊢; rw [hcp] at hsum; linarith)
  have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (graphTripartite a b c)
  have hsum : ∑ u : Fin (a + b + c), (graphTripartite a b c).degree u =
      2 * (a * b + b * c + c * a) := by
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
      rw [Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2], Finset.sum_const, smul_eq_mul, card_triPart_eq]
    have s1 : ∑ u ∈ univ.filter (fun u => triPart a b c u = 1), (graphTripartite a b c).degree u = b * (a + c) := by
      rw [Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2], Finset.sum_const, smul_eq_mul, card_triPart_eq]
    have s2 : ∑ u ∈ univ.filter (fun u => triPart a b c u = 2), (graphTripartite a b c).degree u = c * (a + b) := by
      rw [Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2], Finset.sum_const, smul_eq_mul, card_triPart_eq]
    rw [s0, s1, s2]; ring
  omega

private lemma exists_aut_tripartite (a b c : ℕ) :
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

private lemma not_hasBalancedRainbowProperty_Kabc_of_order {a b c m : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hm_eq : m = a * b + b * c + c * a)
    (hm : 1 ≤ m) (hodd : (3 * m) % 2 = 1)
    (seq : List (Fin (a + b + c))) (ePrevs : List ℕ)
    (hnodup : seq.Nodup) (hfull : ∀ x : Fin (a + b + c), x ∈ seq)
    (hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite a b c).Adj p.1 p.2)).card / 2
      let bnd_i := if i = 0 then 3 * m + 1 else 3 * m - ePrevs.getD i 0
      (∀ x ∈ prev, ¬ (graphTripartite a b c).Adj u x) ∧ 3 * m + 1 ≤ bnd_i ∨
      (∃ x ∈ prev, (graphTripartite a b c).Adj u x) ∧ 3 * m ≤ bnd_i + prevE)
    (hnum : (List.range seq.length).foldl
        (fun acc i => acc * (if i = 0 then 3 * m + 1 else 3 * m - ePrevs.getD i 0)) 1 *
        3 ^ m * choose3mDen m <
      (Nat.factorial a * Nat.factorial b * Nat.factorial c) * choose3mNum m) :
    ¬ HasBalancedRainbowProperty (graphTripartite a b c) := by
  have hr : 1 ≤ 3 := by decide
  have hE : (graphTripartite a b c).edgeFinset.card = m :=
    (card_edges_tripartite a b c).trans hm_eq.symm
  let bnd (i : ℕ) : ℕ := if i = 0 then 3 * m + 1 else 3 * m - ePrevs.getD i 0
  have hId := card_IdistFac_le_of_order hm hr hodd (graphTripartite a b c) seq hnodup hfull bnd hstep
  rcases exists_aut_tripartite a b c with ⟨AutSet, hAutCard, hAutAdj⟩
  have hbound : (IdistFac hm hr (graphTripartite a b c)).card * 3 ^ m <
      AutSet.card * (3 * m).choose m := by
    rw [hAutCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId) (lt_choose3m_of_exact hnum)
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

/-- **`K_{5,5,9}` fails the balanced rainbow property** (`m = 115, r = 3, M = 345, N = 346`). -/
theorem not_hasBalancedRainbowProperty_K5_5_9 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 5 9) := by
  let seq : List (Fin (5 + 5 + 9)) :=
    [0, 5, 10, 1, 6, 11, 2, 7, 12, 3, 8, 13, 4, 9, 14, 15, 16, 17, 18]
  let ePrevs : List ℕ :=
    [0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48, 56, 65, 75, 85, 95, 105]
  have hall : (List.range seq.length).all (fun i =>
    if h : i < seq.length then
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 5 5 9).Adj p.1 p.2)).card / 2
      let bnd_i := if i = 0 then 346 else 345 - ePrevs.getD i 0
      decide ((∀ x ∈ prev, ¬ (graphTripartite 5 5 9).Adj u x) ∧ 346 ≤ bnd_i ∨
              (∃ x ∈ prev, (graphTripartite 5 5 9).Adj u x) ∧ 345 ≤ bnd_i + prevE)
    else true) = true := by decide +kernel
  have hnum : (List.range seq.length).foldl
      (fun acc i => acc * (if i = 0 then 3 * 115 + 1 else 3 * 115 - ePrevs.getD i 0)) 1 *
      3 ^ 115 * choose3mDen 115 <
    (Nat.factorial 5 * Nat.factorial 5 * Nat.factorial 9) * choose3mNum 115 := by decide +kernel
  refine not_hasBalancedRainbowProperty_Kabc_of_order (m := 115)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    seq ePrevs (by decide) (by decide) ?_ hnum
  intro i hi
  have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  rw [dif_pos hi, decide_eq_true_eq] at this
  exact this

/-- **`K_{5,7,7}` fails the balanced rainbow property** (`m = 119, r = 3, M = 357, N = 358`). -/
theorem not_hasBalancedRainbowProperty_K5_7_7 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 7 7) := by
  let seq : List (Fin (5 + 7 + 7)) :=
    [0, 5, 12, 1, 6, 13, 2, 7, 14, 3, 8, 15, 4, 9, 16, 10, 17, 11, 18]
  let ePrevs : List ℕ :=
    [0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48, 56, 65, 75, 85, 96, 107]
  have hall : (List.range seq.length).all (fun i =>
    if h : i < seq.length then
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 5 7 7).Adj p.1 p.2)).card / 2
      let bnd_i := if i = 0 then 358 else 357 - ePrevs.getD i 0
      decide ((∀ x ∈ prev, ¬ (graphTripartite 5 7 7).Adj u x) ∧ 358 ≤ bnd_i ∨
              (∃ x ∈ prev, (graphTripartite 5 7 7).Adj u x) ∧ 357 ≤ bnd_i + prevE)
    else true) = true := by decide +kernel
  have hnum : (List.range seq.length).foldl
      (fun acc i => acc * (if i = 0 then 3 * 119 + 1 else 3 * 119 - ePrevs.getD i 0)) 1 *
      3 ^ 119 * choose3mDen 119 <
    (Nat.factorial 5 * Nat.factorial 7 * Nat.factorial 7) * choose3mNum 119 := by decide +kernel
  refine not_hasBalancedRainbowProperty_Kabc_of_order (m := 119)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    seq ePrevs (by decide) (by decide) ?_ hnum
  intro i hi
  have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  rw [dif_pos hi, decide_eq_true_eq] at this
  exact this

/-- **`K_{4,7,9}` fails the balanced rainbow property** (`m = 127, r = 3, M = 381, N = 382`). -/
theorem not_hasBalancedRainbowProperty_K4_7_9 :
    ¬ HasBalancedRainbowProperty (graphTripartite 4 7 9) := by
  let seq : List (Fin (4 + 7 + 9)) :=
    [0, 4, 11, 1, 5, 12, 2, 6, 13, 3, 7, 14, 8, 15, 9, 16, 10, 17, 18, 19]
  let ePrevs : List ℕ :=
    [0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48, 56, 65, 74, 84, 94, 105, 116]
  have hall : (List.range seq.length).all (fun i =>
    if h : i < seq.length then
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 4 7 9).Adj p.1 p.2)).card / 2
      let bnd_i := if i = 0 then 382 else 381 - ePrevs.getD i 0
      decide ((∀ x ∈ prev, ¬ (graphTripartite 4 7 9).Adj u x) ∧ 382 ≤ bnd_i ∨
              (∃ x ∈ prev, (graphTripartite 4 7 9).Adj u x) ∧ 381 ≤ bnd_i + prevE)
    else true) = true := by decide +kernel
  have hnum : (List.range seq.length).foldl
      (fun acc i => acc * (if i = 0 then 3 * 127 + 1 else 3 * 127 - ePrevs.getD i 0)) 1 *
      3 ^ 127 * choose3mDen 127 <
    (Nat.factorial 4 * Nat.factorial 7 * Nat.factorial 9) * choose3mNum 127 := by decide +kernel
  refine not_hasBalancedRainbowProperty_Kabc_of_order (m := 127)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    seq ePrevs (by decide) (by decide) ?_ hnum
  intro i hi
  have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
  rw [dif_pos hi, decide_eq_true_eq] at this
  exact this

/-! ### Section 4: Google DeepMind `FormalConjectures` `TopEdgeLabeling` Bridges -/

theorem fc_not_hasBalancedRainbowProperty_K5_5_9 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 5 9) := fun h =>
  not_hasBalancedRainbowProperty_K5_5_9
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 5 9)
      (by rw [card_edges_tripartite]; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K5_7_7 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 7 7) := fun h =>
  not_hasBalancedRainbowProperty_K5_7_7
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 7 7)
      (by rw [card_edges_tripartite]; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K4_7_9 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 4 7 9) := fun h =>
  not_hasBalancedRainbowProperty_K4_7_9
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 4 7 9)
      (by rw [card_edges_tripartite]; decide)).mpr h)

end Erdos811.PolygonWave6b
