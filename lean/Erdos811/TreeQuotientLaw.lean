import Erdos811.TreeQuotientUniversal

/-!
# Universal Tree-Quotient Amplification & Density / Majority Disproofs (Wave 9 + Wave 10)

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`, `0 admit`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only), with **ZERO 2-percolation** and
**ZERO minimum-degree** assumptions:

1. **OEIS A000311 Trie Signature Space (`trieFinset`, `trieFinsetHalf`)** on `ZMod (2 * r * m + 1)`:
   - `card_trieFinset_le`: `|trieFinset N S| ≤ schroderT |S| * N ^ (|S| - 1)`,
   - `neg_mem_trieFinset`: sign-flip closure `(-δ, -ρ) ∈ trieFinset N S`,
   - `card_trieFinsetHalf_le`: `|trieFinsetHalf r m v| ≤ schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2)`.
2. **Lexicographic-Power Trie Decomposition (`trie_decompose_lexPow`)**:
   - Every injective embedding `f : Fin v ↪ Fin (lexPowOrd N k)` yields a signature `τ ∈ trieFinsetHalf r m v`
     reproducing every edge color of `lexPowC hn₀ (cyclicColoring hm π hπb) k` via `absDist r m (τ.1 u w) 0`.
3. **Master Universal Tree-Quotient Theorems**:
   - `exists_lexPow_noRainbow_of_treeQuotient_bound`,
   - `not_hasBalancedRainbowProperty_of_treeQuotient_bound`.
4. **Density & Majority Corollaries (`v ≥ 57`, `v ≥ 58`, `v ≥ 59`) + `FormalConjectures` Bridges**:
   - `not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4` (`v ≥ 57, e ≥ ⌈v²/4⌉`),
   - `fc_not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4`,
   - `not_hasBalancedRainbowProperty_of_density_half` (`v ≥ 58, e ≥ ⌈C(v,2)/2⌉`),
   - `fc_not_hasBalancedRainbowProperty_of_density_half`,
   - `not_hasBalancedRainbowProperty_of_majority_edges_ge_59` (`v ≥ 59, e ≥ ⌊C(v,2)/2⌋`),
   - `fc_not_hasBalancedRainbowProperty_of_majority_edges_ge_59`,
   - `card_failed_labeled_graphs_gt_half` (`v ≥ 59`, strictly `>50%` of all labeled graphs fail `#811`!).
-/

namespace Erdos811.TreeQuotientLaw

open Finset
open scoped BigOperators
open Erdos811 Erdos811.TheoryOf811Ext Erdos811.CantelliCyclicWave78 Erdos811.TreeQuotientUniversal

/-! ### 1. OEIS A000311 Trie Signature Space -/

/-- A trie signature `(δ, ρ)` on `Fin v` with values in `ZMod N`. -/
abbrev TrieSig (v N : ℕ) : Type := (Fin v → Fin v → ZMod N) × (Fin v → ZMod N)

/-- Negate a trie signature pointwise. -/
private def negSig {v N : ℕ} (τ : TrieSig v N) : TrieSig v N :=
  (fun u w => -(τ.1 u w), fun u => -(τ.2 u))

private lemma negSig_negSig {v N : ℕ} (τ : TrieSig v N) : negSig (negSig τ) = τ := by
  ext u w <;> simp [negSig]

/-- Combine two sub-signatures `(τ₁, τ₂)` on disjoint subsets `S₁, S₂` with shift `a` and `mode`.
- `mode = false`: same-level split (`ρ u = a + τ₂.2 u` on `S₂`),
- `mode = true`: single-fiber sub-block (`ρ u = a` on `S₂`). -/
private def combineSig {v N : ℕ} (S₁ S₂ : Finset (Fin v)) (mode : Bool)
    (a : ZMod N) (τ₁ τ₂ : TrieSig v N) : TrieSig v N :=
  let ρ : Fin v → ZMod N := fun u =>
    if u ∈ S₁ then 0
    else if u ∈ S₂ then (if mode then a else a + τ₂.2 u)
    else 0
  let δ : Fin v → Fin v → ZMod N := fun u w =>
    if u ∈ S₁ ∧ w ∈ S₁ then τ₁.1 u w
    else if u ∈ S₂ ∧ w ∈ S₂ then τ₂.1 u w
    else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then ρ u - ρ w
    else 0
  (δ, ρ)

private lemma negSig_combineSig {v N : ℕ} (S₁ S₂ : Finset (Fin v)) (mode : Bool)
    (a : ZMod N) (τ₁ τ₂ : TrieSig v N) :
    negSig (combineSig S₁ S₂ mode a τ₁ τ₂) =
    combineSig S₁ S₂ mode (-a) (negSig τ₁) (negSig τ₂) := by
  apply Prod.ext
  · funext u w; dsimp only [negSig, combineSig]
    by_cases h1 : u ∈ S₁ ∧ w ∈ S₁
    · simp only [if_pos h1]
    · simp only [if_neg h1]
      by_cases h2 : u ∈ S₂ ∧ w ∈ S₂
      · simp only [if_pos h2]
      · simp only [if_neg h2]
        by_cases h3 : u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂
        · simp only [if_pos h3]
          by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁ <;>
            by_cases hu2 : u ∈ S₂ <;> by_cases hw2 : w ∈ S₂ <;>
            cases mode <;> simp [hu1, hw1, hu2, hw2] <;> ring
        · simp only [if_neg h3, neg_zero]
  · funext u; dsimp only [negSig, combineSig]
    by_cases hu1 : u ∈ S₁
    · simp [hu1]
    · by_cases hu2 : u ∈ S₂
      · cases mode <;> (simp [hu1, hu2]; try ring)
      · simp [hu1, hu2]

/-- Valid proper splits `S₁ ⊂ S` containing `S.min'`. -/
private def validSplits {v : ℕ} (S : Finset (Fin v)) : Finset (Finset (Fin v)) :=
  if hS : S.Nonempty then
    S.powerset.filter (fun S₁ => S.min' hS ∈ S₁ ∧ S₁.card < S.card)
  else ∅

private lemma mem_validSplits_iff {v : ℕ} {S S₁ : Finset (Fin v)} (hS : S.Nonempty) :
    S₁ ∈ validSplits S ↔ S₁ ⊆ S ∧ S.min' hS ∈ S₁ ∧ S₁.card < S.card := by
  simp [validSplits, hS]

/-- One-step combination of `trieFinset` on a split `S₁` with shift set `As`. -/
private def combineStep {v N : ℕ} (S S₁ : Finset (Fin v))
    (As : Finset (ZMod N)) (T₁ T₂ : Finset (TrieSig v N)) : Finset (TrieSig v N) :=
  let S₂ := S \ S₁
  let modes : Finset Bool := if S₂.card ≤ 1 then {true} else {false, true}
  As.biUnion fun a =>
    T₁.biUnion fun τ₁ =>
      T₂.biUnion fun τ₂ =>
        modes.image fun mode => combineSig S₁ S₂ mode a τ₁ τ₂

private lemma card_combineStep_le {v N : ℕ} (S S₁ : Finset (Fin v))
    (As : Finset (ZMod N)) (T₁ T₂ : Finset (TrieSig v N)) :
    (combineStep S S₁ As T₁ T₂).card ≤
    As.card * T₁.card * T₂.card * (if (S \ S₁).card ≤ 1 then 1 else 2) := by
  unfold combineStep
  calc _ ≤ ∑ a ∈ As, ∑ τ₁ ∈ T₁, ∑ τ₂ ∈ T₂,
            ((if (S \ S₁).card ≤ 1 then ({true} : Finset Bool) else {false, true}).image
              (fun mode => combineSig S₁ (S \ S₁) mode a τ₁ τ₂)).card := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
    _ ≤ ∑ _a ∈ As, ∑ _τ₁ ∈ T₁, ∑ _τ₂ ∈ T₂, (if (S \ S₁).card ≤ 1 then 1 else 2) := by
          refine Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => ?_
          refine Finset.card_image_le.trans ?_
          split_ifs <;> decide
    _ = _ := by
          simp only [Finset.sum_const, smul_eq_mul]
          ring

/-- Recursive OEIS A000311 trie signature set on `S ⊆ Fin v`. -/
noncomputable def trieFinset {v : ℕ} (N : ℕ) [NeZero N] (S : Finset (Fin v)) : Finset (TrieSig v N) :=
  if h : S.card ≤ 1 then
    {(fun _ _ => 0, fun _ => 0)}
  else
    (validSplits S).attach.biUnion fun s1 =>
      have hs1 : s1.1 ∈ validSplits S := s1.2
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hmem := (mem_validSplits_iff hSne).mp hs1
      have hsub : s1.1 ⊆ S := hmem.1
      have hlt1 : s1.1.card < S.card := hmem.2.2
      have hpos1 : 0 < s1.1.card := Finset.card_pos.mpr ⟨S.min' hSne, hmem.2.1⟩
      have _hlt2 : (S \ s1.1).card < S.card := by
        have := Finset.card_sdiff_add_card_eq_card hsub; omega
      combineStep S s1.1 Finset.univ (trieFinset N s1.1) (trieFinset N (S \ s1.1))
termination_by S.card

private lemma trieFinset_eq_step {v N : ℕ} [NeZero N] (S : Finset (Fin v)) (h2 : 2 ≤ S.card) :
    trieFinset N S =
    (validSplits S).biUnion fun S₁ =>
      combineStep S S₁ Finset.univ (trieFinset N S₁) (trieFinset N (S \ S₁)) := by
  rw [trieFinset, dif_neg (by omega : ¬ S.card ≤ 1)]
  ext x; simp [Finset.mem_biUnion]

private lemma card_validSplits_size {v : ℕ} (S : Finset (Fin v)) (h2 : 2 ≤ S.card) (j : ℕ)
    (hj1 : 1 ≤ j) (hj2 : j < S.card) :
    ((validSplits S).filter (fun S₁ => S₁.card = j)).card = (S.card - 1).choose (j - 1) := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  let u₀ := S.min' hSne
  let rest := S.erase u₀
  have hrc : rest.card = S.card - 1 := Finset.card_erase_of_mem (Finset.min'_mem S hSne)
  have hbij : ((validSplits S).filter (fun S₁ => S₁.card = j)).card = (rest.powersetCard (j - 1)).card := by
    refine Finset.card_bij (fun S₁ _ => S₁.erase u₀) ?_ ?_ ?_
    · intro S₁ hS₁
      rcases mem_filter.mp hS₁ with ⟨hv, hcj⟩
      have hm := (mem_validSplits_iff hSne).mp hv
      refine mem_powersetCard.mpr ⟨fun x hx => ?_, ?_⟩
      · exact mem_erase.mpr ⟨(mem_erase.mp hx).1, hm.1 (mem_erase.mp hx).2⟩
      · rw [Finset.card_erase_of_mem hm.2.1, hcj]
    · intro S1 h1 S2 h2' heq
      have hm1 := ((mem_validSplits_iff hSne).mp (mem_filter.mp h1).1).2.1
      have hm2 := ((mem_validSplits_iff hSne).mp (mem_filter.mp h2').1).2.1
      rw [← Finset.insert_erase hm1, ← Finset.insert_erase hm2, heq]
    · intro T hT
      rcases mem_powersetCard.mp hT with ⟨hTsub, hTc⟩
      have hun : u₀ ∉ T := fun h => (mem_erase.mp (hTsub h)).1 rfl
      refine ⟨insert u₀ T, mem_filter.mpr ⟨?_, ?_⟩, Finset.erase_insert hun⟩
      · simp only [validSplits, hSne, ↓reduceDIte, mem_filter, mem_powerset]
        refine ⟨Finset.insert_subset (Finset.min'_mem S hSne) (hTsub.trans (Finset.erase_subset u₀ S)),
          mem_insert_self u₀ T, ?_⟩
        rw [Finset.card_insert_of_notMem hun, hTc]; omega
      · rw [Finset.card_insert_of_notMem hun, hTc]; omega
  rw [hbij, Finset.card_powersetCard, hrc]

/-- Cardinality bound matching OEIS A000311: `|trieFinset N S| ≤ schroderT |S| * N ^ (|S| - 1)`. -/
private lemma card_trieFinset_le {v N : ℕ} [NeZero N] (S : Finset (Fin v)) (hS : 1 ≤ S.card) :
    (trieFinset N S).card ≤ schroderT S.card * N ^ (S.card - 1) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    by_cases hk : k ≤ 1
    · have hk1 : k = 1 := by omega
      subst hk1
      rw [trieFinset, dif_pos (by omega : S.card ≤ 1)]
      simp [schroderT]
    · have h2 : 2 ≤ S.card := by omega
      rw [trieFinset_eq_step S h2]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      have hstep : ∀ S₁ ∈ validSplits S,
          (combineStep S S₁ Finset.univ (trieFinset N S₁) (trieFinset N (S \ S₁))).card ≤
          schroderT S₁.card * schroderH (k - S₁.card) * N ^ (k - 1) := by
        intro S₁ hS₁
        have hm := (mem_validSplits_iff hSne).mp hS₁
        have hsub : S₁ ⊆ S := hm.1
        have hlt1 : S₁.card < k := by rw [← hn]; exact hm.2.2
        have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨S.min' hSne, hm.2.1⟩
        have hsd := Finset.card_sdiff_add_card_eq_card hsub
        have hS2c : (S \ S₁).card = k - S₁.card := by omega
        have hpos2 : 1 ≤ (S \ S₁).card := by omega
        have hlt2 : (S \ S₁).card < k := by omega
        have hih1 := ih S₁.card hlt1 S₁ hpos1 rfl
        have hih2 := ih (S \ S₁).card hlt2 (S \ S₁) hpos2 rfl
        have hcb := card_combineStep_le S S₁ Finset.univ (trieFinset N S₁) (trieFinset N (S \ S₁))
        simp only [Finset.card_univ, ZMod.card] at hcb
        have hpow : N * N ^ (S₁.card - 1) * N ^ ((S \ S₁).card - 1) = N ^ (k - 1) := by
          rw [← pow_succ', ← pow_add]; congr 1; omega
        have hH_eq : (if (S \ S₁).card ≤ 1 then 1 else 2) * schroderT (S \ S₁).card = schroderH (k - S₁.card) := by
          rw [hS2c]; unfold schroderH
          by_cases h1 : k - S₁.card ≤ 1
          · have he1 : k - S₁.card = 1 := by omega
            simp [he1, schroderT]
          · simp [h1]
        calc _ ≤ N * (trieFinset N S₁).card * (trieFinset N (S \ S₁)).card * (if (S \ S₁).card ≤ 1 then 1 else 2) := hcb
          _ ≤ N * (schroderT S₁.card * N ^ (S₁.card - 1)) *
                (schroderT (S \ S₁).card * N ^ ((S \ S₁).card - 1)) *
                (if (S \ S₁).card ≤ 1 then 1 else 2) := by
                apply Nat.mul_le_mul_right
                exact Nat.mul_le_mul (Nat.mul_le_mul_left N hih1) hih2
          _ = schroderT S₁.card * ((if (S \ S₁).card ≤ 1 then 1 else 2) * schroderT (S \ S₁).card) *
                (N * N ^ (S₁.card - 1) * N ^ ((S \ S₁).card - 1)) := by ring
          _ = schroderT S₁.card * schroderH (k - S₁.card) * N ^ (k - 1) := by rw [hH_eq, hpow]
      calc ((validSplits S).biUnion fun S₁ => combineStep S S₁ Finset.univ (trieFinset N S₁) (trieFinset N (S \ S₁))).card
          ≤ ∑ S₁ ∈ validSplits S, (combineStep S S₁ Finset.univ (trieFinset N S₁) (trieFinset N (S \ S₁))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ S₁ ∈ validSplits S, schroderT S₁.card * schroderH (k - S₁.card) * N ^ (k - 1) :=
            Finset.sum_le_sum hstep
        _ = ∑ j ∈ Finset.Ico 1 k, ∑ S₁ ∈ (validSplits S).filter (fun S₁ => S₁.card = j),
              schroderT j * schroderH (k - j) * N ^ (k - 1) := by
            rw [← Finset.sum_fiberwise_of_maps_to (s := validSplits S) (t := Finset.Ico 1 k) (g := Finset.card)]
            · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S₁ hS₁ => by
                rw [(mem_filter.mp hS₁).2]
            · intro S₁ hS₁
              have hm := (mem_validSplits_iff hSne).mp hS₁
              exact mem_Ico.mpr ⟨Finset.card_pos.mpr ⟨S.min' hSne, hm.2.1⟩, by rw [← hn]; exact hm.2.2⟩
        _ = ∑ j ∈ Finset.Ico 1 k, (k - 1).choose (j - 1) * schroderT j * schroderH (k - j) * N ^ (k - 1) := by
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [Finset.sum_const, smul_eq_mul,
                card_validSplits_size S h2 j (mem_Ico.mp hj).1 (by have := (mem_Ico.mp hj).2; omega), hn]
            ring
        _ = (∑ j ∈ Finset.Ico 1 k, (k - 1).choose (j - 1) * schroderT j * schroderH (k - j)) * N ^ (k - 1) := by
            rw [Finset.sum_mul]
        _ = schroderT k * N ^ (k - 1) := by rw [← schroderT_succ_eq k (by omega)]

/-- Sign-flip closure of `trieFinset`: `(δ, ρ) ∈ trieFinset N S → (-δ, -ρ) ∈ trieFinset N S`. -/
private lemma negSig_mem_trieFinset {v N : ℕ} [NeZero N] (S : Finset (Fin v))
    {τ : TrieSig v N} (hτ : τ ∈ trieFinset N S) :
    negSig τ ∈ trieFinset N S := by
  induction hn : S.card using Nat.strong_induction_on generalizing S τ with
  | h k ih =>
    by_cases h1 : S.card ≤ 1
    · rw [trieFinset, dif_pos h1] at hτ ⊢
      rw [mem_singleton.mp hτ]
      have hz : negSig (v := v) (N := N) (fun _ _ => 0, fun _ => 0) = (fun _ _ => 0, fun _ => 0) := by
        apply Prod.ext <;> funext <;> simp [negSig]
      rw [hz]; exact mem_singleton_self _
    · have h2 : 2 ≤ S.card := by omega
      rw [trieFinset_eq_step S h2] at hτ ⊢
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      rcases mem_biUnion.mp hτ with ⟨S₁, hS₁, hmem⟩
      have hm := (mem_validSplits_iff hSne).mp hS₁
      have hsub : S₁ ⊆ S := hm.1
      have hlt1 : S₁.card < k := by rw [← hn]; exact hm.2.2
      have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨S.min' hSne, hm.2.1⟩
      have hsd := Finset.card_sdiff_add_card_eq_card hsub
      have hlt2 : (S \ S₁).card < k := by omega
      unfold combineStep at hmem
      rcases mem_biUnion.mp hmem with ⟨a, _, hmem⟩
      rcases mem_biUnion.mp hmem with ⟨τ₁, hτ₁, hmem⟩
      rcases mem_biUnion.mp hmem with ⟨τ₂, hτ₂, hmem⟩
      rcases mem_image.mp hmem with ⟨mode, hmode, rfl⟩
      rw [negSig_combineSig]
      refine mem_biUnion.mpr ⟨S₁, hS₁, ?_⟩
      unfold combineStep
      refine mem_biUnion.mpr ⟨-a, mem_univ _, ?_⟩
      refine mem_biUnion.mpr ⟨negSig τ₁, ih S₁.card hlt1 S₁ hτ₁ rfl, ?_⟩
      refine mem_biUnion.mpr ⟨negSig τ₂, ih (S \ S₁).card hlt2 (S \ S₁) hτ₂ rfl, ?_⟩
      exact mem_image.mpr ⟨mode, hmode, rfl⟩

/-- Half of the nonzero elements of `ZMod (2 * r * m + 1)`: `{1, ..., r * m}`. -/
private def halfA (r m : ℕ) : Finset (ZMod (2 * r * m + 1)) :=
  Finset.univ.filter (fun a => 1 ≤ a.val ∧ a.val ≤ r * m)

private lemma card_halfA (r m : ℕ) : (halfA r m).card = r * m := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  refine (Finset.card_bij (fun a ha => (⟨a.val - 1, by
      have := (mem_filter.mp ha).2; omega⟩ : Fin (r * m)))
    (fun _ _ => mem_univ _)
    (fun a1 ha1 a2 ha2 heq => by
      have h1 := (mem_filter.mp ha1).2; have h2 := (mem_filter.mp ha2).2
      have hv := congrArg Fin.val heq; dsimp at hv
      exact ZMod.val_injective _ (by omega))
    (fun i _ => ⟨((i.val + 1 : ℕ) : ZMod (2 * r * m + 1)),
      mem_filter.mpr ⟨mem_univ _, by
        have hi : i.val + 1 < 2 * r * m + 1 := by have := i.isLt; rw [mul_assoc]; omega
        rw [ZMod.val_natCast_of_lt hi]; have := i.isLt; omega⟩,
      Fin.ext (by
        have hi : i.val + 1 < 2 * r * m + 1 := by have := i.isLt; rw [mul_assoc]; omega
        dsimp; rw [ZMod.val_natCast_of_lt hi]; omega)⟩)).trans (by simp)

/-- Top-level sign-halved trie signature set on `Fin v` (`v ≥ 2`). -/
noncomputable def trieFinsetHalf (r m v : ℕ) : Finset (TrieSig v (2 * r * m + 1)) :=
  (validSplits (Finset.univ : Finset (Fin v))).biUnion fun S₁ =>
    combineStep Finset.univ S₁ (halfA r m)
      (trieFinset (2 * r * m + 1) S₁) (trieFinset (2 * r * m + 1) (Finset.univ \ S₁))

private lemma card_trieFinsetHalf_le {r m v : ℕ} (_hr : 1 ≤ r) (_hm : 1 ≤ m) (hv : 2 ≤ v) :
    (trieFinsetHalf r m v).card ≤ schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) := by
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  have hS : (Finset.univ : Finset (Fin v)).card = v := by simp
  have hSne : (Finset.univ : Finset (Fin v)).Nonempty := Finset.card_pos.mp (by omega)
  have hstep : ∀ S₁ ∈ validSplits (Finset.univ : Finset (Fin v)),
      (combineStep Finset.univ S₁ (halfA r m) (trieFinset N S₁) (trieFinset N (Finset.univ \ S₁))).card ≤
      schroderT S₁.card * schroderH (v - S₁.card) * (r * m) * N ^ (v - 2) := by
    intro S₁ hS₁
    have hm1 := (mem_validSplits_iff hSne).mp hS₁
    have hsub : S₁ ⊆ Finset.univ := Finset.subset_univ _
    have hpos1 : 1 ≤ S₁.card := Finset.card_pos.mpr ⟨_, hm1.2.1⟩
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    have hS2c : (Finset.univ \ S₁).card = v - S₁.card := by omega
    have hpos2 : 1 ≤ (Finset.univ \ S₁).card := by omega
    have h1 := card_trieFinset_le (N := N) S₁ hpos1
    have h2 := card_trieFinset_le (N := N) (Finset.univ \ S₁) hpos2
    have hcb := card_combineStep_le (Finset.univ : Finset (Fin v)) S₁ (halfA r m)
      (trieFinset N S₁) (trieFinset N (Finset.univ \ S₁))
    rw [card_halfA r m] at hcb
    have hpow : N ^ (S₁.card - 1) * N ^ ((Finset.univ \ S₁).card - 1) = N ^ (v - 2) := by
      rw [← pow_add]; congr 1; omega
    have hH_eq : (if (Finset.univ \ S₁).card ≤ 1 then 1 else 2) * schroderT (Finset.univ \ S₁).card =
        schroderH (v - S₁.card) := by
      rw [hS2c]; unfold schroderH
      by_cases h1' : v - S₁.card ≤ 1
      · have he1 : v - S₁.card = 1 := by omega
        simp [he1, schroderT]
      · simp [h1']
    calc _ ≤ r * m * (trieFinset N S₁).card * (trieFinset N (Finset.univ \ S₁)).card *
              (if (Finset.univ \ S₁).card ≤ 1 then 1 else 2) := hcb
      _ ≤ r * m * (schroderT S₁.card * N ^ (S₁.card - 1)) *
            (schroderT (Finset.univ \ S₁).card * N ^ ((Finset.univ \ S₁).card - 1)) *
            (if (Finset.univ \ S₁).card ≤ 1 then 1 else 2) := by
            apply Nat.mul_le_mul_right
            exact Nat.mul_le_mul (Nat.mul_le_mul_left (r * m) h1) h2
      _ = schroderT S₁.card * ((if (Finset.univ \ S₁).card ≤ 1 then 1 else 2) * schroderT (Finset.univ \ S₁).card) *
            (r * m) * (N ^ (S₁.card - 1) * N ^ ((Finset.univ \ S₁).card - 1)) := by ring
      _ = schroderT S₁.card * schroderH (v - S₁.card) * (r * m) * N ^ (v - 2) := by rw [hH_eq, hpow]
  calc (trieFinsetHalf r m v).card
      ≤ ∑ S₁ ∈ validSplits (Finset.univ : Finset (Fin v)),
          (combineStep Finset.univ S₁ (halfA r m) (trieFinset N S₁) (trieFinset N (Finset.univ \ S₁))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ S₁ ∈ validSplits (Finset.univ : Finset (Fin v)),
          schroderT S₁.card * schroderH (v - S₁.card) * (r * m) * N ^ (v - 2) :=
        Finset.sum_le_sum hstep
    _ = ∑ j ∈ Finset.Ico 1 v, ∑ S₁ ∈ (validSplits (Finset.univ : Finset (Fin v))).filter (fun S₁ => S₁.card = j),
          schroderT j * schroderH (v - j) * (r * m) * N ^ (v - 2) := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := validSplits (Finset.univ : Finset (Fin v)))
          (t := Finset.Ico 1 v) (g := Finset.card)]
        · refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun S₁ hS₁ => by
            rw [(mem_filter.mp hS₁).2]
        · intro S₁ hS₁
          have hm1 := (mem_validSplits_iff hSne).mp hS₁
          exact mem_Ico.mpr ⟨Finset.card_pos.mpr ⟨_, hm1.2.1⟩, by
            have := hm1.2.2; change S₁.card < (Finset.univ : Finset (Fin v)).card at this; rwa [hS] at this⟩
    _ = ∑ j ∈ Finset.Ico 1 v, (v - 1).choose (j - 1) * schroderT j * schroderH (v - j) * ((r * m) * N ^ (v - 2)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.sum_const, smul_eq_mul,
            card_validSplits_size (Finset.univ : Finset (Fin v)) (by omega) j (mem_Ico.mp hj).1 (by have := (mem_Ico.mp hj).2; omega),
            hS]
        ring
    _ = (∑ j ∈ Finset.Ico 1 v, (v - 1).choose (j - 1) * schroderT j * schroderH (v - j)) * ((r * m) * N ^ (v - 2)) := by
        rw [Finset.sum_mul]
    _ = schroderT v * (r * m) * N ^ (v - 2) := by rw [← schroderT_succ_eq v hv]; ring

/-! ### 2. Lexicographic-Power Trie Decomposition -/

/-- Distance index in `Fin (r * m)` corresponding to a cyclic distance `x : ZMod (2 * r * m + 1)`. -/
private def distIdx (r m : ℕ) (hrm : 0 < r * m) (x : ZMod (2 * r * m + 1)) : Fin (r * m) :=
  let d := absDist r m x 0
  if h : 0 < d ∧ d ≤ r * m then ⟨d - 1, by omega⟩ else ⟨0, hrm⟩

private lemma absDist_sub_zero {r m : ℕ} (u v : ZMod (2 * r * m + 1)) :
    absDist r m (u - v) 0 = absDist r m u v := by
  have h1 := absDist_dihedralAct (r := r) (m := m) (false, -v) u v
  simpa [dihedralAct, sub_eq_add_neg] using h1

private lemma absDist_neg_zero {r m : ℕ} (x : ZMod (2 * r * m + 1)) :
    absDist r m (-x) 0 = absDist r m x 0 := by
  have h1 := absDist_dihedralAct (r := r) (m := m) (true, 0) x 0
  simpa [dihedralAct] using h1

private lemma cyclicColor_eq_distIdx {r m : ℕ} (hm : 1 ≤ m) (hrm : 0 < r * m)
    (π : Fin (r * m) → Fin m) (hπ : IsBalancedCyclicPartition r m π)
    (u v : Fin (2 * r * m + 1)) (huv : u ≠ v) :
    (cyclicColoring hm π hπ).color u v =
    π (distIdx r m hrm ((u.val : ZMod (2 * r * m + 1)) - (v.val : ZMod (2 * r * m + 1)))) := by
  have : NeZero (2 * r * m + 1) := ⟨by omega⟩
  have hz : (u.val : ZMod (2 * r * m + 1)) ≠ (v.val : ZMod (2 * r * m + 1)) := fun h =>
    huv (Fin.ext (by
      have := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt u.isLt, ZMod.val_natCast_of_lt v.isLt] at this))
  have had_pos : 0 < absDist r m (u.val : ZMod (2 * r * m + 1)) (v.val : ZMod (2 * r * m + 1)) :=
    Nat.pos_of_ne_zero (mt (absDist_eq_zero_iff (r := r) (m := m) _ _).mp hz)
  have had_le := absDist_le_rm (r := r) (m := m) (u.val : ZMod (2 * r * m + 1)) (v.val : ZMod (2 * r * m + 1))
  simp only [cyclicColoring, distIdx, absDist_sub_zero, had_pos, had_le, and_self, ↓reduceDIte]

/-- Core trie decomposition on `lexPowC` (carrying exact `ρ` on non-constant `proj₁` subsets). -/
private lemma trie_decompose_lexPow {r m v : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (π : Fin (r * m) → Fin m) (hπ : IsBalancedCyclicPartition r m π) :
    let N := 2 * r * m + 1
    let hn₀ : 0 < N := by omega
    let c₀ := cyclicColoring hm π hπ
    let hrm : 0 < r * m := Nat.mul_pos hr hm
    ∀ (k : ℕ) (S : Finset (Fin v)) (hS : S.Nonempty) (f : Fin v → Fin (lexPowOrd N k)),
      Set.InjOn f S →
      ∃ τ ∈ trieFinset N S,
        (∀ u ∈ S, ∀ w ∈ S, u ≠ w →
          τ.1 u w ≠ 0 ∧ (lexPowC hn₀ c₀ k).color (f u) (f w) = π (distIdx r m hrm (τ.1 u w))) ∧
        (∀ (proj : Fin v → ZMod N),
          (∀ u ∈ S, proj u = ((if k = 0 then (f u).val else (f u).val / lexPowOrd N (k - 1)) : ℕ)) →
          (∃ u ∈ S, ∃ w ∈ S, proj u ≠ proj w) →
          ∀ u ∈ S, τ.2 u = proj u - proj (S.min' hS)) := by
  intro N hn₀ c₀ hrm k
  have : NeZero N := ⟨by omega⟩
  induction k with
  | zero =>
    intro S hS f hinj
    -- Base case: k = 0, so `f u : Fin N` is directly injective on `S`.
    let p : Fin v → ZMod N := fun u => ((f u).val : ZMod N)
    have hp_inj : Set.InjOn p S := fun u hu w hw heq => hinj hu hw (Fin.ext (by
      have hval := congrArg ZMod.val heq
      dsimp only [p] at hval
      have h1 : (((f u).val : ℕ) : ZMod N).val = (f u).val := ZMod.val_natCast_of_lt (f u).isLt
      have h2 : (((f w).val : ℕ) : ZMod N).val = (f w).val := ZMod.val_natCast_of_lt (f w).isLt
      rw [h1, h2] at hval; exact hval))
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h c ih =>
      by_cases h1 : S.card ≤ 1
      · refine ⟨(fun _ _ => 0, fun _ => 0), by rw [trieFinset, dif_pos h1]; exact mem_singleton_self _, ?_, ?_⟩
        · intro u hu w hw hne
          have := Finset.card_le_one.mp h1 u hu w hw; exact absurd this hne
        · intro _ _ ⟨u, hu, w, hw, hne⟩
          have := Finset.card_le_one.mp h1 u hu w hw; exact absurd this.symm (by intro e; subst e; exact hne rfl)
      · have h2 : 2 ≤ S.card := by omega
        let u₀ := S.min' hS
        have hu₀ : u₀ ∈ S := Finset.min'_mem S hS
        let S₁ : Finset (Fin v) := {u₀}
        let S₂ : Finset (Fin v) := S \ S₁
        have hS₁_sub : S₁ ⊆ S := Finset.singleton_subset_iff.mpr hu₀
        have hS₁_mem : S₁ ∈ validSplits S := by
          simp only [validSplits, hS, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨hS₁_sub, mem_singleton_self u₀, by rw [Finset.card_singleton]; omega⟩
        have hS₂_card : S₂.card = S.card - 1 := by
          have := Finset.card_sdiff_add_card_eq_card hS₁_sub
          change S₂.card + S₁.card = S.card at this
          rw [Finset.card_singleton] at this; omega
        have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by omega)
        have hτ₁ : ((fun _ _ => 0, fun _ => 0) : TrieSig v N) ∈ trieFinset N S₁ := by
          rw [trieFinset, dif_pos (by simp [S₁])]; exact mem_singleton_self _
        rcases ih S₂.card (by omega) S₂ hS₂_ne (fun u hu w hw => hinj (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1)
          (fun u hu w hw => hp_inj (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1) rfl with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
        let w₀ := S₂.min' hS₂_ne
        let a : ZMod N := p w₀ - p u₀
        let mode : Bool := if S₂.card ≤ 1 then true else false
        have hmode_mem : mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) := by
          dsimp [mode]; split_ifs <;> simp
        let τ := combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂
        have hτ_mem : τ ∈ trieFinset N S := by
          rw [trieFinset_eq_step S h2]
          refine mem_biUnion.mpr ⟨S₁, hS₁_mem, ?_⟩
          unfold combineStep
          refine mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩
          refine mem_biUnion.mpr ⟨(fun _ _ => 0, fun _ => 0), hτ₁, ?_⟩
          refine mem_biUnion.mpr ⟨τ₂, hτ₂, mem_image.mpr ⟨mode, hmode_mem, rfl⟩⟩
        have hrho_eq : ∀ u ∈ S, τ.2 u = p u - p u₀ := by
          intro u hu
          by_cases hu1 : u ∈ S₁
          · rw [mem_singleton.mp hu1]; simp [τ, combineSig, S₁]
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨hu, hu1⟩
            dsimp only [τ, combineSig]; rw [if_neg hu1, if_pos hu2]
            by_cases hle1 : S₂.card ≤ 1
            · have heq : u = w₀ := Finset.card_le_one.mp hle1 u hu2 w₀ (Finset.min'_mem S₂ hS₂_ne)
              simp only [mode, if_pos hle1, ↓reduceIte, a, heq]
            · simp only [mode, if_neg hle1, Bool.false_eq_true, ↓reduceIte, a]
              rcases Finset.one_lt_card.mp (by omega : 1 < S₂.card) with ⟨x1, hx1, x2, hx2, hx12⟩
              have hr2 := hτ₂_rho p (fun _ _ => by simp [p]) ⟨x1, hx1, x2, hx2, hp_inj.ne (mem_sdiff.mp hx1).1 (mem_sdiff.mp hx2).1 hx12⟩ u hu2
              rw [hr2]; ring
        refine ⟨τ, hτ_mem, ?_, ?_⟩
        · intro u hu w hw hne
          by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁
          · exact absurd ((mem_singleton.mp hu1).trans (mem_singleton.mp hw1).symm) hne
          · have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨hw, hw1⟩
            have hδ : τ.1 u w = p u - p w := by
              dsimp only [τ, combineSig]
              rw [if_neg (by tauto), if_neg (by intro ⟨h, _⟩; exact (mem_sdiff.mp h).2 hu1),
                  if_pos ⟨mem_union_left _ hu1, mem_union_right _ hw2⟩]
              have hr1 := hrho_eq u hu; have hr2 := hrho_eq w hw
              dsimp only [τ, combineSig] at hr1 hr2; rw [hr1, hr2]; ring
            rw [hδ]
            refine ⟨sub_ne_zero.mpr (hp_inj.ne hu hw hne), ?_⟩
            exact cyclicColor_eq_distIdx hm hrm π hπ (f u) (f w) (hinj.ne hu hw hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨hu, hu1⟩
            have hδ : τ.1 u w = p u - p w := by
              dsimp only [τ, combineSig]
              rw [if_neg (by tauto), if_neg (by intro ⟨_, h⟩; exact (mem_sdiff.mp h).2 hw1),
                  if_pos ⟨mem_union_right _ hu2, mem_union_left _ hw1⟩]
              have hr1 := hrho_eq u hu; have hr2 := hrho_eq w hw
              dsimp only [τ, combineSig] at hr1 hr2; rw [hr1, hr2]; ring
            rw [hδ]
            refine ⟨sub_ne_zero.mpr (hp_inj.ne hu hw hne), ?_⟩
            exact cyclicColor_eq_distIdx hm hrm π hπ (f u) (f w) (hinj.ne hu hw hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨hu, hu1⟩
            have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨hw, hw1⟩
            have hδ : τ.1 u w = τ₂.1 u w := by
              dsimp only [τ, combineSig]; rw [if_neg (by tauto), if_pos ⟨hu2, hw2⟩]
            rw [hδ]; exact hτ₂_col u hu2 w hw2 hne
        · intro proj hproj _ u hu
          have hpu : ∀ x ∈ S, proj x = p x := fun x hx => by simpa [p] using hproj x hx
          rw [hrho_eq u hu, hpu u hu, hpu u₀ hu₀]
  | succ k ihk =>
    intro S hS f hinj
    let n₂ := lexPowOrd N k
    have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k
    let proj₁ (u : Fin v) : Fin N := ⟨(f u).val / n₂, Nat.div_lt_of_lt_mul (mul_comm N n₂ ▸ (f u).isLt)⟩
    let proj₂ (u : Fin v) : Fin n₂ := ⟨(f u).val % n₂, Nat.mod_lt (f u).val hn₂⟩
    let p (u : Fin v) : ZMod N := ((proj₁ u).val : ZMod N)
    induction hcard : S.card using Nat.strong_induction_on generalizing S with
    | h c ih =>
      by_cases hconst : ∀ u ∈ S, ∀ w ∈ S, proj₁ u = proj₁ w
      · -- Constant top coordinate: drop directly to outer IH on `k` via `proj₂`.
        have hinj2 : Set.InjOn proj₂ S := fun u hu w hw heq => hinj hu hw (Fin.ext (by
          have hd : (f u).val / n₂ = (f w).val / n₂ := congrArg Fin.val (hconst u hu w hw)
          have hm' : (f u).val % n₂ = (f w).val % n₂ := congrArg Fin.val heq
          have h1 := Nat.div_add_mod (f u).val n₂; have h2 := Nat.div_add_mod (f w).val n₂
          rw [hd, hm'] at h1; omega))
        rcases ihk S hS proj₂ hinj2 with ⟨τ, hτ, hτ_col, _⟩
        refine ⟨τ, hτ, ?_, ?_⟩
        · intro u hu w hw hne
          rcases hτ_col u hu w hw hne with ⟨h0, hc⟩
          refine ⟨h0, ?_⟩
          change (if proj₁ u = proj₁ w then (lexPowC hn₀ c₀ k).color (proj₂ u) (proj₂ w) else _) = _
          rw [if_pos (hconst u hu w hw)]; exact hc
        · intro proj hproj ⟨u, hu, w, hw, hne⟩
          exfalso; apply hne
          rw [hproj u hu, hproj w hw]
          have : (f u).val / n₂ = (f w).val / n₂ := congrArg Fin.val (hconst u hu w hw)
          simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; exact congrArg Nat.cast this
      · -- Non-constant top coordinate: split `S` at `S₁ = {u ∈ S | proj₁ u = proj₁ (S.min')}`!
        push Not at hconst
        let u₀ := S.min' hS
        have hu₀ : u₀ ∈ S := Finset.min'_mem S hS
        let q₀ := proj₁ u₀
        let S₁ := S.filter (fun u => proj₁ u = q₀)
        let S₂ := S \ S₁
        have hS₁_sub : S₁ ⊆ S := Finset.filter_subset _ _
        have hS₁_ne : S₁.Nonempty := ⟨u₀, mem_filter.mpr ⟨hu₀, rfl⟩⟩
        have hS₂_ne : S₂.Nonempty := by
          rcases hconst with ⟨u, hu, w, hw, hne⟩
          by_cases huq : proj₁ u = q₀
          · exact ⟨w, mem_sdiff.mpr ⟨hw, fun h => hne (huq.trans (mem_filter.mp h).2.symm)⟩⟩
          · exact ⟨u, mem_sdiff.mpr ⟨hu, fun h => huq (mem_filter.mp h).2⟩⟩
        have hsd := Finset.card_sdiff_add_card_eq_card hS₁_sub
        change S₂.card + S₁.card = S.card at hsd
        have hpos1 : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
        have hpos2 : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
        have hlt1 : S₁.card < S.card := by omega
        have hlt2 : S₂.card < S.card := by omega
        have h2 : 2 ≤ S.card := by omega
        have hS₁_mem : S₁ ∈ validSplits S := by
          simp only [validSplits, hS, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨hS₁_sub, mem_filter.mpr ⟨hu₀, rfl⟩, hlt1⟩
        -- Inside S₁, `proj₁` is constant = q₀, so apply outer IH on `k` to `proj₂`.
        have hinj2_1 : Set.InjOn proj₂ S₁ := fun u hu w hw heq =>
          hinj (mem_filter.mp hu).1 (mem_filter.mp hw).1 (Fin.ext (by
            have hd : (f u).val / n₂ = (f w).val / n₂ := congrArg Fin.val ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
            have hm' : (f u).val % n₂ = (f w).val % n₂ := congrArg Fin.val heq
            have h1 := Nat.div_add_mod (f u).val n₂; have h2 := Nat.div_add_mod (f w).val n₂
            rw [hd, hm'] at h1; omega))
        rcases ihk S₁ hS₁_ne proj₂ hinj2_1 with ⟨τ₁, hτ₁, hτ₁_col, _⟩
        -- On S₂, apply inner IH on `S₂.card < S.card`!
        let w₀ := S₂.min' hS₂_ne
        have hw₀ : w₀ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
        let a : ZMod N := p w₀ - p u₀
        have hS₂_branch : ∃ (mode : Bool) (τ₂ : TrieSig v N),
            mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) ∧
            τ₂ ∈ trieFinset N S₂ ∧
            (∀ u ∈ S₂, ∀ w ∈ S₂, u ≠ w →
              τ₂.1 u w ≠ 0 ∧ (lexPowC hn₀ c₀ (k + 1)).color (f u) (f w) = π (distIdx r m hrm (τ₂.1 u w))) ∧
            (∀ u ∈ S₂, (if mode then a else a + τ₂.2 u) = p u - p u₀) := by
          by_cases hconst2 : ∀ u ∈ S₂, ∀ w ∈ S₂, proj₁ u = proj₁ w
          · have hinj2_2 : Set.InjOn proj₂ S₂ := fun u hu w hw heq =>
              hinj (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1 (Fin.ext (by
                have hd : (f u).val / n₂ = (f w).val / n₂ := congrArg Fin.val (hconst2 u hu w hw)
                have hm' : (f u).val % n₂ = (f w).val % n₂ := congrArg Fin.val heq
                have h1 := Nat.div_add_mod (f u).val n₂; have h2 := Nat.div_add_mod (f w).val n₂
                rw [hd, hm'] at h1; omega))
            rcases ihk S₂ hS₂_ne proj₂ hinj2_2 with ⟨τ₂, hτ₂, hτ₂_col, _⟩
            refine ⟨true, τ₂, by split_ifs <;> simp, hτ₂, ?_, ?_⟩
            · intro u hu w hw hne
              rcases hτ₂_col u hu w hw hne with ⟨h0, hc⟩
              refine ⟨h0, ?_⟩
              change (if proj₁ u = proj₁ w then (lexPowC hn₀ c₀ k).color (proj₂ u) (proj₂ w) else _) = _
              rw [if_pos (hconst2 u hu w hw)]; exact hc
            · intro u hu; simp only [↓reduceIte, a, p, hconst2 u hu w₀ hw₀]
          · have h2_le : ¬ S₂.card ≤ 1 := fun hle => hconst2 fun u hu w hw =>
              congrArg proj₁ (Finset.card_le_one.mp hle u hu w hw)
            push Not at hconst2
            rcases ih S₂.card (by omega) S₂ hS₂_ne (fun u hu w hw => hinj (mem_sdiff.mp hu).1 (mem_sdiff.mp hw).1) rfl
              with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
            have hne_z : ∃ u ∈ S₂, ∃ w ∈ S₂, p u ≠ p w := by
              rcases hconst2 with ⟨u, hu, w, hw, hne⟩
              exact ⟨u, hu, w, hw, fun he => hne (Fin.ext (by
                have := congrArg ZMod.val he
                rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))⟩
            refine ⟨false, τ₂, by simp [h2_le], hτ₂, hτ₂_col, ?_⟩
            intro u hu
            have hr2 := hτ₂_rho p (fun u _ => by dsimp [p, proj₁, n₂, N]) hne_z u hu
            simp only [Bool.false_eq_true, ↓reduceIte, a, hr2]; ring
        rcases hS₂_branch with ⟨mode, τ₂, hmode_mem, hτ₂, hτ₂_col, hS₂_rho⟩
        let τ := combineSig S₁ S₂ mode a τ₁ τ₂
        have hτ_mem : τ ∈ trieFinset N S := by
          rw [trieFinset_eq_step S h2]
          refine mem_biUnion.mpr ⟨S₁, hS₁_mem, ?_⟩
          unfold combineStep
          refine mem_biUnion.mpr ⟨a, mem_univ _, ?_⟩
          refine mem_biUnion.mpr ⟨τ₁, hτ₁, ?_⟩
          refine mem_biUnion.mpr ⟨τ₂, hτ₂, mem_image.mpr ⟨mode, hmode_mem, rfl⟩⟩
        have hrho_eq : ∀ u ∈ S, τ.2 u = p u - p u₀ := by
          intro u hu
          by_cases hu1 : u ∈ S₁
          · dsimp only [τ, combineSig]; rw [if_pos hu1]
            simp only [p, (mem_filter.mp hu1).2, q₀, sub_self]
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨hu, hu1⟩
            dsimp only [τ, combineSig]; rw [if_neg hu1, if_pos hu2]; exact hS₂_rho u hu2
        refine ⟨τ, hτ_mem, ?_, ?_⟩
        · intro u hu w hw hne
          by_cases h1 : u ∈ S₁ ∧ w ∈ S₁
          · have hδ : τ.1 u w = τ₁.1 u w := by dsimp only [τ, combineSig]; rw [if_pos h1]
            rw [hδ]; rcases hτ₁_col u h1.1 w h1.2 hne with ⟨h0, hc⟩
            refine ⟨h0, ?_⟩
            change (if proj₁ u = proj₁ w then (lexPowC hn₀ c₀ k).color (proj₂ u) (proj₂ w) else _) = _
            rw [if_pos ((mem_filter.mp h1.1).2.trans (mem_filter.mp h1.2).2.symm)]; exact hc
          · by_cases h2' : u ∈ S₂ ∧ w ∈ S₂
            · have hδ : τ.1 u w = τ₂.1 u w := by dsimp only [τ, combineSig]; rw [if_neg h1, if_pos h2']
              rw [hδ]; exact hτ₂_col u h2'.1 w h2'.2 hne
            · have hpair : (u ∈ S₁ ∧ w ∈ S₂) ∨ (u ∈ S₂ ∧ w ∈ S₁) := by
                by_cases hu1 : u ∈ S₁
                · exact Or.inl ⟨hu1, mem_sdiff.mpr ⟨hw, fun hw1 => h1 ⟨hu1, hw1⟩⟩⟩
                · exact Or.inr ⟨mem_sdiff.mpr ⟨hu, hu1⟩, by
                    by_contra hw1; exact h2' ⟨mem_sdiff.mpr ⟨hu, hu1⟩, mem_sdiff.mpr ⟨hw, hw1⟩⟩⟩
              have hpne : proj₁ u ≠ proj₁ w := by
                rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
                · intro e; exact (mem_sdiff.mp hw2).2 (mem_filter.mpr ⟨hw, e.symm.trans (mem_filter.mp hu1).2⟩)
                · intro e; exact (mem_sdiff.mp hu2).2 (mem_filter.mpr ⟨hu, e.trans (mem_filter.mp hw1).2⟩)
              have hδ : τ.1 u w = p u - p w := by
                dsimp only [τ, combineSig]
                have hun : u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ := by
                  rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
                  · exact ⟨mem_union_left _ hu1, mem_union_right _ hw2⟩
                  · exact ⟨mem_union_right _ hu2, mem_union_left _ hw1⟩
                rw [if_neg h1, if_neg h2', if_pos hun]
                have hr1 := hrho_eq u hu; have hr2 := hrho_eq w hw
                dsimp only [τ, combineSig] at hr1 hr2; rw [hr1, hr2]; ring
              rw [hδ]
              have hpz : p u ≠ p w := fun he => hpne (Fin.ext (by
                have := congrArg ZMod.val he
                rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))
              refine ⟨sub_ne_zero.mpr hpz, ?_⟩
              change (if proj₁ u = proj₁ w then _ else c₀.color (proj₁ u) (proj₁ w)) = _
              rw [if_neg hpne]; exact cyclicColor_eq_distIdx hm hrm π hπ (proj₁ u) (proj₁ w) hpne
        · intro proj hproj _ u hu
          have hpu : ∀ x ∈ S, proj x = p x := fun x hx => by
            simpa [p, proj₁, n₂] using hproj x hx
          rw [hrho_eq u hu, hpu u hu, hpu u₀ hu₀]

/-! ### 3. Master Universal Tree-Quotient Theorems (ZERO 2-Percolation, ZERO Min-Degree) -/

/-- Distance set of a graph `H` under a trie signature `τ`. -/
private noncomputable def sigDistSet {r m v : ℕ} (hrm : 0 < r * m)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (τ : TrieSig v (2 * r * m + 1)) : Finset (Fin (r * m)) :=
  H.edgeFinset.image (fun e => distIdx r m hrm (τ.1 e.out.1 e.out.2))

/-- **Existence of an Arbitrarily Large Rainbow-`H`-Free Balanced `m`-Coloring**
(ZERO 2-percolation, ZERO minimum-degree hypothesis!):
If `schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m`,
then there is a balanced cyclic `r`-partition `π` such that ALL lexicographic powers
of `cyclicColoring hm π hπ` are rainbow-`H`-free. -/
theorem exists_lexPow_noRainbow_of_treeQuotient_bound {r m v : ℕ}
    (hr : 1 ≤ r) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : H.edgeFinset.card = m) (hm : 1 ≤ m)
    (hbound : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m) :
    ∃ (π : Fin (r * m) → Fin m) (hπ : IsBalancedCyclicPartition r m π),
      ∀ k : ℕ, ¬ HasRainbow (lexPowC (by omega : 0 < 2 * r * m + 1) (cyclicColoring hm π hπ) k) H := by
  classical
  let N := 2 * r * m + 1
  have hn₀ : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hrm : 0 < r * m := Nat.mul_pos hr hm
  let Parts := @Finset.filter _ (IsBalancedCyclicPartition r m) (Classical.decPred _) Finset.univ
  have hPpos : 0 < Parts.card := card_balancedCyclicPartitions_pos hm hr
  let T := trieFinsetHalf r m v
  -- Good signatures: those with `|sigDistSet τ| = m` (so every edge has a distinct distance)
  let Tgood := T.filter (fun τ => (sigDistSet hrm H τ).card = m)
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    ∃ k : ℕ, HasRainbow (lexPowC hn₀ (cyclicColoring hm π hπ) k) H)
  -- Every bad `π` admits a `τ ∈ Tgood` on whose `m`-element distance set `π` is injective!
  have hBad_sub : Bad ⊆ Tgood.biUnion (fun τ =>
      Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))) := by
    intro π hπm
    rcases mem_filter.mp hπm with ⟨hπP, hπb, k, f, hrain⟩
    -- Descend `k` to the first level where `proj₁` is non-constant on `univ`!
    have hex_nonconst : ∃ (k' : ℕ) (f' : Fin v ↪ Fin (lexPowOrd N k')),
        IsRainbowEmbedding (lexPowC hn₀ (cyclicColoring hm π hπb) k') H f' ∧
        (k' = 0 ∨ ∃ u w : Fin v,
          (f' u).val / lexPowOrd N (k' - 1) ≠ (f' w).val / lexPowOrd N (k' - 1)) := by
      induction k with
      | zero => exact ⟨0, f, hrain, Or.inl rfl⟩
      | succ k ihk =>
        let n₂ := lexPowOrd N k
        have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k
        by_cases hconst : ∀ u w : Fin v, (f u).val / n₂ = (f w).val / n₂
        · let p2 (u : Fin v) : Fin n₂ := ⟨(f u).val % n₂, Nat.mod_lt (f u).val hn₂⟩
          have hp2_inj : Function.Injective p2 := fun u w heq => f.injective (Fin.ext (by
            have hd := hconst u w
            have hm' : (f u).val % n₂ = (f w).val % n₂ := congrArg Fin.val heq
            have h1 := Nat.div_add_mod (f u).val n₂; have h2 := Nat.div_add_mod (f w).val n₂
            rw [hd, hm'] at h1; omega))
          refine ihk ⟨p2, hp2_inj⟩ fun u1 w1 u2 w2 h1 h2 hc => hrain h1 h2 ?_
          change (if (⟨(f u1).val / n₂, _⟩ : Fin N) = ⟨(f w1).val / n₂, _⟩ then _ else _) =
                 (if (⟨(f u2).val / n₂, _⟩ : Fin N) = ⟨(f w2).val / n₂, _⟩ then _ else _)
          rw [if_pos (Fin.ext (hconst u1 w1)), if_pos (Fin.ext (hconst u2 w2))]; exact hc
        · push Not at hconst
          rcases hconst with ⟨u, w, hne⟩
          exact ⟨k + 1, f, hrain, Or.inr ⟨u, w, by simpa [n₂] using hne⟩⟩
    rcases hex_nonconst with ⟨k', f', hrain', hnc⟩
    have hSne : (Finset.univ : Finset (Fin v)).Nonempty := Finset.card_pos.mp (by simp; omega)
    -- Apply `trie_decompose_lexPow` to `univ` and extract the top-level split with `a ≠ 0`
    have hex_half : ∃ τ ∈ T, ∀ u w : Fin v, u ≠ w →
        τ.1 u w ≠ 0 ∧
        (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (f' u) (f' w) = π (distIdx r m hrm (τ.1 u w)) := by
      let u₀ := (Finset.univ : Finset (Fin v)).min' hSne
      -- Helper to flip a signature into `halfA r m` when its top shift `a` is nonzero
      have hflip : ∀ (S₁ : Finset (Fin v)) (mode : Bool) (a : ZMod N) (τ₁ τ₂ : TrieSig v N),
          S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) →
          a ≠ 0 →
          mode ∈ (if (Finset.univ \ S₁).card ≤ 1 then ({true} : Finset Bool) else {false, true}) →
          τ₁ ∈ trieFinset N S₁ →
          τ₂ ∈ trieFinset N (Finset.univ \ S₁) →
          ∃ τ ∈ T, (∀ u w : Fin v, absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂).1 u w) 0) ∧
                   (∀ u w : Fin v, τ.1 u w = 0 ↔ (combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂).1 u w = 0) := by
        intro S₁ mode a τ₁ τ₂ hS₁ ha hmode hτ₁ hτ₂
        by_cases hle : a.val ≤ r * m
        · have hpos : 1 ≤ a.val := by
            have := ZMod.val_ne_zero a |>.mpr ha; omega
          refine ⟨combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂,
            mem_biUnion.mpr ⟨S₁, hS₁, mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hpos, hle⟩,
              mem_biUnion.mpr ⟨τ₁, hτ₁, mem_biUnion.mpr ⟨τ₂, hτ₂, mem_image.mpr ⟨mode, hmode, rfl⟩⟩⟩⟩⟩,
            fun _ _ => rfl, fun _ _ => Iff.rfl⟩
        · have hna_mem : -a ∈ halfA r m := by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hlt : a.val < 2 * r * m + 1 := ZMod.val_lt a
            have hnv : (-a).val = 2 * r * m + 1 - a.val := by
              rw [ZMod.neg_val, if_neg ha]
            rw [hnv]; have : 2 * r * m = 2 * (r * m) := by ring
            omega
          refine ⟨combineSig S₁ (Finset.univ \ S₁) mode (-a) (negSig τ₁) (negSig τ₂),
            mem_biUnion.mpr ⟨S₁, hS₁, mem_biUnion.mpr ⟨-a, hna_mem,
              mem_biUnion.mpr ⟨negSig τ₁, negSig_mem_trieFinset S₁ hτ₁,
                mem_biUnion.mpr ⟨negSig τ₂, negSig_mem_trieFinset (Finset.univ \ S₁) hτ₂,
                  mem_image.mpr ⟨mode, hmode, rfl⟩⟩⟩⟩⟩,
            fun u w => by rw [← negSig_combineSig]; exact absDist_neg_zero _,
            fun u w => by rw [← negSig_combineSig]; exact neg_eq_zero⟩
      -- Now actually perform the single top-level split of `univ` for `(k', f')`!
      cases k' with
      | zero =>
        let p (u : Fin v) : ZMod N := ((f' u).val : ZMod N)
        have hp_inj : Function.Injective p := fun u w heq => f'.injective (Fin.ext (by
          have hval := congrArg ZMod.val heq
          dsimp only [p] at hval
          have h1 : (((f' u).val : ℕ) : ZMod N).val = (f' u).val := ZMod.val_natCast_of_lt (f' u).isLt
          have h2 : (((f' w).val : ℕ) : ZMod N).val = (f' w).val := ZMod.val_natCast_of_lt (f' w).isLt
          rw [h1, h2] at hval; exact hval))
        let S₁ : Finset (Fin v) := {u₀}
        let S₂ : Finset (Fin v) := Finset.univ \ S₁
        have hS₁_mem : S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) := by
          simp only [validSplits, hSne, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨Finset.subset_univ _, mem_singleton_self u₀, by simp [S₁]; omega⟩
        have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
          change S₂.card + S₁.card = (Finset.univ : Finset (Fin v)).card at this
          simp only [S₁, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this; omega)
        let w₀ := S₂.min' hS₂_ne
        have hw₀_ne : w₀ ≠ u₀ := fun e => (mem_sdiff.mp (Finset.min'_mem S₂ hS₂_ne)).2 (mem_singleton.mpr e)
        let a : ZMod N := p w₀ - p u₀
        have ha_ne : a ≠ 0 := sub_ne_zero.mpr (hp_inj.ne hw₀_ne)
        have hτ₁ : ((fun _ _ => 0, fun _ => 0) : TrieSig v N) ∈ trieFinset N S₁ := by
          rw [trieFinset, dif_pos (by simp [S₁])]; exact mem_singleton_self _
        rcases trie_decompose_lexPow hr hm π hπb 0 S₂ hS₂_ne f' (fun _ _ _ _ h => f'.injective h)
          with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
        let mode : Bool := if S₂.card ≤ 1 then true else false
        have hmode : mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) := by
          dsimp [mode]; split_ifs <;> simp
        rcases hflip S₁ mode a (fun _ _ => 0, fun _ => 0) τ₂ hS₁_mem ha_ne hmode hτ₁ hτ₂ with ⟨τ, hτT, hτ_ad, hτ_z⟩
        have hrho_eq : ∀ u : Fin v, (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u = p u - p u₀ := by
          intro u
          by_cases hu1 : u ∈ S₁
          · rw [mem_singleton.mp hu1]; simp [combineSig, S₁]
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            dsimp only [combineSig]; rw [if_neg hu1, if_pos hu2]
            by_cases hle1 : S₂.card ≤ 1
            · have heq : u = w₀ := Finset.card_le_one.mp hle1 u hu2 w₀ (Finset.min'_mem S₂ hS₂_ne)
              simp only [mode, if_pos hle1, ↓reduceIte, a, heq]
            · simp only [mode, if_neg hle1, Bool.false_eq_true, ↓reduceIte, a]
              rcases Finset.one_lt_card.mp (by omega : 1 < S₂.card) with ⟨x1, hx1, x2, hx2, hx12⟩
              rw [hτ₂_rho p (fun _ _ => by simp [p]) ⟨x1, hx1, x2, hx2, hp_inj.ne hx12⟩ u hu2]; ring
        refine ⟨τ, hτT, fun u w hne => ?_⟩
        have hdist_eq : distIdx r m hrm (τ.1 u w) =
            distIdx r m hrm ((combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w) := by
          have hae := hτ_ad u w
          change absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w) 0 at hae
          simp only [distIdx, hae]
        rw [hdist_eq]; refine ⟨mt (hτ_z u w).mp ?_, ?_⟩
        · by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁
          · exact absurd ((mem_singleton.mp hu1).trans (mem_singleton.mp hw1).symm) hne
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨h, _⟩; exact (mem_sdiff.mp h).2 hu1),
                  if_pos ⟨mem_union_left _ hu1, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hw1⟩)⟩,
                  hu', hw']; ring
            rw [hδ]; exact sub_ne_zero.mpr (hp_inj.ne hne)
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨_, h⟩; exact (mem_sdiff.mp h).2 hw1),
                  if_pos ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ u, hu1⟩), mem_union_left _ hw1⟩,
                  hu', hw']; ring
            rw [hδ]; exact sub_ne_zero.mpr (hp_inj.ne hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨mem_univ w, hw1⟩
            have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg (by tauto), if_pos ⟨hu2, hw2⟩]
            rw [hδ]; exact (hτ₂_col u hu2 w hw2 hne).1
        · by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁
          · exact absurd ((mem_singleton.mp hu1).trans (mem_singleton.mp hw1).symm) hne
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨h, _⟩; exact (mem_sdiff.mp h).2 hu1),
                  if_pos ⟨mem_union_left _ hu1, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hw1⟩)⟩,
                  hu', hw']; ring
            rw [hδ]; exact cyclicColor_eq_distIdx hm hrm π hπb (f' u) (f' w) (f'.injective.ne hne)
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨_, h⟩; exact (mem_sdiff.mp h).2 hw1),
                  if_pos ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ u, hu1⟩), mem_union_left _ hw1⟩,
                  hu', hw']; ring
            rw [hδ]; exact cyclicColor_eq_distIdx hm hrm π hπb (f' u) (f' w) (f'.injective.ne hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨mem_univ w, hw1⟩
            have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg (by tauto), if_pos ⟨hu2, hw2⟩]
            rw [hδ]; exact (hτ₂_col u hu2 w hw2 hne).2
      | succ k' =>
        let n₂ := lexPowOrd N k'
        have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k'
        let proj₁ (u : Fin v) : Fin N := ⟨(f' u).val / n₂, Nat.div_lt_of_lt_mul (mul_comm N n₂ ▸ (f' u).isLt)⟩
        let proj₂ (u : Fin v) : Fin n₂ := ⟨(f' u).val % n₂, Nat.mod_lt (f' u).val hn₂⟩
        let p (u : Fin v) : ZMod N := ((proj₁ u).val : ZMod N)
        let q₀ := proj₁ u₀
        let S₁ : Finset (Fin v) := Finset.univ.filter (fun u => proj₁ u = q₀)
        let S₂ : Finset (Fin v) := Finset.univ \ S₁
        have hnc1 : ∃ u w : Fin v, proj₁ u ≠ proj₁ w := by
          rcases hnc with h0 | ⟨u, w, hne⟩
          · exact absurd h0 (Nat.add_one_ne_zero _)
          · exact ⟨u, w, fun e => hne (by simpa [proj₁, n₂] using congrArg Fin.val e)⟩
        have hS₁_ne : S₁.Nonempty := ⟨u₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        have hS₂_ne : S₂.Nonempty := by
          rcases hnc1 with ⟨u, w, hne⟩
          by_cases huq : proj₁ u = q₀
          · exact ⟨w, mem_sdiff.mpr ⟨mem_univ _, fun h => hne (huq.trans (mem_filter.mp h).2.symm)⟩⟩
          · exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, fun h => huq (mem_filter.mp h).2⟩⟩
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
        have hpos1 : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
        have hpos2 : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
        have hS₁_mem : S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) := by
          simp only [validSplits, hSne, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨Finset.subset_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩, by
            have hcard_eq : (Finset.univ \ S₁).card + S₁.card = v := by
              simpa [Finset.card_univ, Fintype.card_fin] using hsd
            have hS2c : S₂.card = (Finset.univ \ S₁).card := rfl
            omega⟩
        have hinj2_1 : Set.InjOn proj₂ S₁ := fun u hu w hw heq => f'.injective (Fin.ext (by
          have hd : (f' u).val / n₂ = (f' w).val / n₂ := congrArg Fin.val ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
          have hm' : (f' u).val % n₂ = (f' w).val % n₂ := congrArg Fin.val heq
          have h1 := Nat.div_add_mod (f' u).val n₂; have h2 := Nat.div_add_mod (f' w).val n₂
          rw [hd, hm'] at h1; omega))
        rcases trie_decompose_lexPow hr hm π hπb k' S₁ hS₁_ne proj₂ hinj2_1 with ⟨τ₁, hτ₁, hτ₁_col, _⟩
        let w₀ := S₂.min' hS₂_ne
        have hw₀ : w₀ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
        have hpw₀_ne : proj₁ w₀ ≠ q₀ := fun e => (mem_sdiff.mp hw₀).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
        let a : ZMod N := p w₀ - p u₀
        have ha_ne : a ≠ 0 := sub_ne_zero.mpr fun he => hpw₀_ne (Fin.ext (by
          have := congrArg ZMod.val he
          dsimp only [p] at this
          rwa [ZMod.val_natCast_of_lt (proj₁ w₀).isLt, ZMod.val_natCast_of_lt (proj₁ u₀).isLt] at this))
        have hS₂_branch : ∃ (mode : Bool) (τ₂ : TrieSig v N),
            mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) ∧
            τ₂ ∈ trieFinset N S₂ ∧
            (∀ u ∈ S₂, ∀ w ∈ S₂, u ≠ w →
              τ₂.1 u w ≠ 0 ∧ (lexPowC hn₀ (cyclicColoring hm π hπb) (k' + 1)).color (f' u) (f' w) = π (distIdx r m hrm (τ₂.1 u w))) ∧
            (∀ u ∈ S₂, (if mode then a else a + τ₂.2 u) = p u - p u₀) := by
          by_cases hconst2 : ∀ u ∈ S₂, ∀ w ∈ S₂, proj₁ u = proj₁ w
          · have hinj2_2 : Set.InjOn proj₂ S₂ := fun u hu w hw heq => f'.injective (Fin.ext (by
              have hd : (f' u).val / n₂ = (f' w).val / n₂ := congrArg Fin.val (hconst2 u hu w hw)
              have hm' : (f' u).val % n₂ = (f' w).val % n₂ := congrArg Fin.val heq
              have h1 := Nat.div_add_mod (f' u).val n₂; have h2 := Nat.div_add_mod (f' w).val n₂
              rw [hd, hm'] at h1; omega))
            rcases trie_decompose_lexPow hr hm π hπb k' S₂ hS₂_ne proj₂ hinj2_2 with ⟨τ₂, hτ₂, hτ₂_col, _⟩
            refine ⟨true, τ₂, by split_ifs <;> simp, hτ₂, ?_, ?_⟩
            · intro u hu w hw hne
              rcases hτ₂_col u hu w hw hne with ⟨h0, hc⟩
              refine ⟨h0, ?_⟩
              change (if proj₁ u = proj₁ w then (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (proj₂ u) (proj₂ w) else _) = _
              rw [if_pos (hconst2 u hu w hw)]; exact hc
            · intro u hu; simp only [↓reduceIte, a, p, hconst2 u hu w₀ hw₀]
          · have h2_le : ¬ S₂.card ≤ 1 := fun hle => hconst2 fun u hu w hw =>
              congrArg proj₁ (Finset.card_le_one.mp hle u hu w hw)
            push Not at hconst2
            rcases trie_decompose_lexPow hr hm π hπb (k' + 1) S₂ hS₂_ne f' (fun _ _ _ _ h => f'.injective h)
              with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
            have hne_z : ∃ u ∈ S₂, ∃ w ∈ S₂, p u ≠ p w := by
              rcases hconst2 with ⟨u, hu, w, hw, hne⟩
              exact ⟨u, hu, w, hw, fun he => hne (Fin.ext (by
                have := congrArg ZMod.val he
                dsimp only [p] at this
                rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))⟩
            refine ⟨false, τ₂, by simp [h2_le], hτ₂, hτ₂_col, ?_⟩
            intro u hu
            have hr2 := hτ₂_rho p (fun u _ => by dsimp [p, proj₁, n₂, N]) hne_z u hu
            simp only [Bool.false_eq_true, ↓reduceIte, a, hr2]; ring
        rcases hS₂_branch with ⟨mode, τ₂, hmode, hτ₂, hτ₂_col, hS₂_rho⟩
        rcases hflip S₁ mode a τ₁ τ₂ hS₁_mem ha_ne hmode hτ₁ hτ₂ with ⟨τ, hτT, hτ_ad, hτ_z⟩
        have hrho_eq : ∀ u : Fin v, (combineSig S₁ S₂ mode a τ₁ τ₂).2 u = p u - p u₀ := by
          intro u
          by_cases hu1 : u ∈ S₁
          · dsimp only [combineSig]; rw [if_pos hu1]; simp [p, (mem_filter.mp hu1).2, q₀]
          · dsimp only [combineSig]; rw [if_neg hu1, if_pos (mem_sdiff.mpr ⟨mem_univ u, hu1⟩)]
            exact hS₂_rho u (mem_sdiff.mpr ⟨mem_univ u, hu1⟩)
        refine ⟨τ, hτT, fun u w hne => ?_⟩
        have hdist_eq : distIdx r m hrm (τ.1 u w) =
            distIdx r m hrm ((combineSig S₁ S₂ mode a τ₁ τ₂).1 u w) := by
          have hae := hτ_ad u w
          change absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ S₂ mode a τ₁ τ₂).1 u w) 0 at hae
          simp only [distIdx, hae]
        rw [hdist_eq]
        by_cases h1 : u ∈ S₁ ∧ w ∈ S₁
        · have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = τ₁.1 u w := by dsimp only [combineSig]; rw [if_pos h1]
          rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact (hτ₁_col u h1.1 w h1.2 hne).1), ?_⟩
          change (if proj₁ u = proj₁ w then (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (proj₂ u) (proj₂ w) else _) = _
          rw [if_pos ((mem_filter.mp h1.1).2.trans (mem_filter.mp h1.2).2.symm)]
          exact (hτ₁_col u h1.1 w h1.2 hne).2
        · by_cases h2' : u ∈ S₂ ∧ w ∈ S₂
          · have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg h1, if_pos h2']
            rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact (hτ₂_col u h2'.1 w h2'.2 hne).1), ?_⟩
            exact (hτ₂_col u h2'.1 w h2'.2 hne).2
          · have hpair : (u ∈ S₁ ∧ w ∈ S₂) ∨ (u ∈ S₂ ∧ w ∈ S₁) := by
              by_cases hu1 : u ∈ S₁
              · exact Or.inl ⟨hu1, mem_sdiff.mpr ⟨mem_univ w, fun hw1 => h1 ⟨hu1, hw1⟩⟩⟩
              · exact Or.inr ⟨mem_sdiff.mpr ⟨mem_univ u, hu1⟩, by
                  by_contra hw1; exact h2' ⟨mem_sdiff.mpr ⟨mem_univ u, hu1⟩, mem_sdiff.mpr ⟨mem_univ w, hw1⟩⟩⟩
            have hpne : proj₁ u ≠ proj₁ w := by
              rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
              · intro e; exact (mem_sdiff.mp hw2).2 (mem_filter.mpr ⟨mem_univ _, e.symm.trans (mem_filter.mp hu1).2⟩)
              · intro e; exact (mem_sdiff.mp hu2).2 (mem_filter.mpr ⟨mem_univ _, e.trans (mem_filter.mp hw1).2⟩)
            have hun : u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ := by
              rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
              · exact ⟨mem_union_left _ hu1, mem_union_right _ hw2⟩
              · exact ⟨mem_union_right _ hu2, mem_union_left _ hw1⟩
            have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a τ₁ τ₂).2 u - (combineSig S₁ S₂ mode a τ₁ τ₂).2 w else 0) = p u - p w
              rw [if_neg h1, if_neg h2', if_pos hun, hu', hw']; ring
            have hpz : p u ≠ p w := fun he => hpne (Fin.ext (by
              have := congrArg ZMod.val he
              dsimp only [p] at this
              rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))
            rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact sub_ne_zero.mpr hpz), ?_⟩
            change (if proj₁ u = proj₁ w then _ else (cyclicColoring hm π hπb).color (proj₁ u) (proj₁ w)) = _
            rw [if_neg hpne]; exact cyclicColor_eq_distIdx hm hrm π hπb (proj₁ u) (proj₁ w) hpne
    rcases hex_half with ⟨τ, hτT, hτ_col⟩
    have hτ_inj : Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))) := by
      intro d1 hd1 d2 hd2 hpeq
      rcases mem_image.mp hd1 with ⟨e1, he1, rfl⟩
      rcases mem_image.mp hd2 with ⟨e2, he2, rfl⟩
      have ha1 : H.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
      have ha2 : H.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
      have hcol1 := (hτ_col e1.out.1 e1.out.2 (H.ne_of_adj ha1)).2
      have hcol2 := (hτ_col e2.out.1 e2.out.2 (H.ne_of_adj ha2)).2
      have hs := hrain' ha1 ha2 (hcol1.trans (hpeq.trans hcol2.symm))
      have he_eq : e1 = e2 := by rw [← Quot.out_eq e1, ← Quot.out_eq e2]; exact hs
      rw [he_eq]
    have hτ_card : (sigDistSet hrm H τ).card = m := by
      have hds_inj : Set.InjOn (fun e : Sym2 (Fin v) => distIdx r m hrm (τ.1 e.out.1 e.out.2)) H.edgeFinset := by
        intro e1 he1 e2 he2 hdeq
        have ha1 : H.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
        have ha2 : H.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
        have hcol1 := (hτ_col e1.out.1 e1.out.2 (H.ne_of_adj ha1)).2
        have hcol2 := (hτ_col e2.out.1 e2.out.2 (H.ne_of_adj ha2)).2
        have hs := hrain' ha1 ha2 (hcol1.trans ((congrArg π hdeq).trans hcol2.symm))
        rw [← Quot.out_eq e1, ← Quot.out_eq e2]; exact hs
      rw [sigDistSet, Finset.card_image_of_injOn hds_inj, hE]
    exact mem_biUnion.mpr ⟨τ, mem_filter.mpr ⟨hτT, hτ_card⟩, mem_filter.mpr ⟨hπP, hτ_inj⟩⟩
  -- Apply union bound + `card_parts_inj_on_finset_le` + `card_trieFinsetHalf_le`
  have hmul : Bad.card * (r * m).choose m ≤ Parts.card * (T.card * r ^ m) := by
    calc Bad.card * (r * m).choose m
        ≤ (Tgood.biUnion (fun τ => Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))))).card *
            (r * m).choose m := Nat.mul_le_mul_right _ (Finset.card_le_card hBad_sub)
      _ ≤ (∑ τ ∈ Tgood, (Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))).card) *
            (r * m).choose m := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ τ ∈ Tgood, (Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))).card *
            (r * m).choose m := Finset.sum_mul _ _ _
      _ ≤ ∑ _τ ∈ Tgood, Parts.card * r ^ m := Finset.sum_le_sum fun τ hτ => by
            have hc := (mem_filter.mp hτ).2
            have hb := card_parts_inj_on_finset_le hr (sigDistSet hrm H τ) (by rw [hc])
            dsimp only at hb; rw [hc, Nat.choose_self, mul_one] at hb
            have hP_eq : Parts = Finset.univ.filter (IsBalancedCyclicPartition r m) := by
              ext x; simp [Parts]
            have hset_eq : Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))) =
                (Finset.univ.filter (IsBalancedCyclicPartition r m)).filter
                  (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))) := by
              ext x; simp [Parts]
            rw [hset_eq, hP_eq]
            convert hb
            exact congrArg LE.mk rfl
      _ = Tgood.card * (Parts.card * r ^ m) := by simp
      _ ≤ T.card * (Parts.card * r ^ m) := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = Parts.card * (T.card * r ^ m) := by ring
  have hT_le : T.card ≤ schroderT v * (r * m) * N ^ (v - 2) := card_trieFinsetHalf_le hr hm hv
  have hBad_lt : Bad.card < Parts.card := by
    have hch_pos : 0 < (r * m).choose m := Nat.choose_pos (Nat.le_mul_of_pos_left m hr)
    have hlt : Bad.card * (r * m).choose m < Parts.card * (r * m).choose m :=
      calc Bad.card * (r * m).choose m
          ≤ Parts.card * (T.card * r ^ m) := hmul
        _ ≤ Parts.card * (schroderT v * (r * m) * N ^ (v - 2) * r ^ m) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT_le)
        _ < Parts.card * (r * m).choose m := Nat.mul_lt_mul_of_pos_left hbound hPpos
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hsd : (Parts \ Bad).card + Bad.card = Parts.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ Bad).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb : IsBalancedCyclicPartition r m π := (mem_filter.mp hπP).2
  exact ⟨π, hπb, fun k hrain => hπnB (mem_filter.mpr ⟨hπP, hπb, k, hrain⟩)⟩

/-- **Master Universal Tree-Quotient Disproof** (ZERO 2-percolation, ZERO minimum-degree hypothesis!). -/
theorem not_hasBalancedRainbowProperty_of_treeQuotient_bound {r m v : ℕ}
    (hr : 1 ≤ r) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : H.edgeFinset.card = m) (hm : 1 ≤ m)
    (hbound : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m) :
    ¬ HasBalancedRainbowProperty H := by
  rcases exists_lexPow_noRainbow_of_treeQuotient_bound hr hv H hE hm hbound with ⟨π, hπ, hno⟩
  intro hbal
  rcases hbal with ⟨t₀, ht₀⟩
  have hn₀ : 0 < 2 * r * m + 1 := by omega
  have hord_pos : ∀ k : ℕ, 0 < lexPowOrd (2 * r * m + 1) k := fun k => lexPowOrd_pos hn₀ k
  have hdeg_ge : ∀ k : ℕ, k ≤ lexPowDeg (2 * r * m + 1) (2 * r) k := by
    intro k; induction k with
    | zero => simp [lexPowDeg]
    | succ k ih =>
      have hp : 1 ≤ lexPowOrd (2 * r * m + 1) k := hord_pos k
      have : 1 ≤ lexPowOrd (2 * r * m + 1) k * (2 * r) := by nlinarith
      simp only [lexPowDeg]; omega
  have hord_eq : ∀ k : ℕ, lexPowOrd (2 * r * m + 1) k = m * lexPowDeg (2 * r * m + 1) (2 * r) k + 1 := by
    intro k; induction k with
    | zero => simp [lexPowOrd, lexPowDeg]; ring
    | succ k ih => simp only [lexPowOrd, lexPowDeg]; rw [ih]; ring
  have h1 : ∀ (n m' m'' t : ℕ) (hm' : m' = m'') (hn : n = m'' * t + 1) (c : BalancedColoring n m' t),
      (∀ t', t₀ ≤ t' → ∀ c' : BalancedColoring (m'' * t' + 1) m'' t', HasRainbow c' H) →
      t₀ ≤ t → HasRainbow c H := by
    intro n m' m'' t hm' hn c hb ht; subst hm'; subst hn; exact hb t ht c
  exact hno t₀ (h1 _ m H.edgeFinset.card _ hE.symm (by rw [hE]; exact hord_eq t₀)
    (lexPowC hn₀ (cyclicColoring hm π hπ) t₀) ht₀ (hdeg_ge t₀))


/-- **General Slack-Color Universal Tree-Quotient Existence** (ZERO 2-percolation, ZERO min-degree!):
If e = e(H) ≤ m and schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * (m.choose e * r ^ e) < (r * m).choose e,
then there is a balanced cyclic 
-partition π such that ALL lexicographic powers of
cyclicColoring (by omega) π hπ are rainbow-H-free. -/
theorem exists_lexPow_noRainbow_of_treeQuotient_bound_slack {r m v : ℕ}
    (hr : 1 ≤ r) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : 1 ≤ H.edgeFinset.card) (hem : H.edgeFinset.card ≤ m)
    (hbound : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) *
      (m.choose H.edgeFinset.card * r ^ H.edgeFinset.card) < (r * m).choose H.edgeFinset.card) :
    ∃ (π : Fin (r * m) → Fin m) (hπ : IsBalancedCyclicPartition r m π),
      ∀ k : ℕ, ¬ HasRainbow (lexPowC (by omega : 0 < 2 * r * m + 1)
        (cyclicColoring (le_trans he hem) π hπ) k) H := by
  let e := H.edgeFinset.card
  have hm : 1 ≤ m := le_trans he hem
  classical
  let N := 2 * r * m + 1
  have hn₀ : 0 < N := by omega
  have : NeZero N := ⟨by omega⟩
  have hrm : 0 < r * m := Nat.mul_pos hr hm
  let Parts := @Finset.filter _ (IsBalancedCyclicPartition r m) (Classical.decPred _) Finset.univ
  have hPpos : 0 < Parts.card := card_balancedCyclicPartitions_pos hm hr
  let T := trieFinsetHalf r m v
  -- Good signatures: those with `|sigDistSet τ| = m` (so every edge has a distinct distance)
  let Tgood := T.filter (fun τ => (sigDistSet hrm H τ).card = e)
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    ∃ k : ℕ, HasRainbow (lexPowC hn₀ (cyclicColoring hm π hπ) k) H)
  -- Every bad `π` admits a `τ ∈ Tgood` on whose `m`-element distance set `π` is injective!
  have hBad_sub : Bad ⊆ Tgood.biUnion (fun τ =>
      Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))) := by
    intro π hπm
    rcases mem_filter.mp hπm with ⟨hπP, hπb, k, f, hrain⟩
    -- Descend `k` to the first level where `proj₁` is non-constant on `univ`!
    have hex_nonconst : ∃ (k' : ℕ) (f' : Fin v ↪ Fin (lexPowOrd N k')),
        IsRainbowEmbedding (lexPowC hn₀ (cyclicColoring hm π hπb) k') H f' ∧
        (k' = 0 ∨ ∃ u w : Fin v,
          (f' u).val / lexPowOrd N (k' - 1) ≠ (f' w).val / lexPowOrd N (k' - 1)) := by
      induction k with
      | zero => exact ⟨0, f, hrain, Or.inl rfl⟩
      | succ k ihk =>
        let n₂ := lexPowOrd N k
        have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k
        by_cases hconst : ∀ u w : Fin v, (f u).val / n₂ = (f w).val / n₂
        · let p2 (u : Fin v) : Fin n₂ := ⟨(f u).val % n₂, Nat.mod_lt (f u).val hn₂⟩
          have hp2_inj : Function.Injective p2 := fun u w heq => f.injective (Fin.ext (by
            have hd := hconst u w
            have hm' : (f u).val % n₂ = (f w).val % n₂ := congrArg Fin.val heq
            have h1 := Nat.div_add_mod (f u).val n₂; have h2 := Nat.div_add_mod (f w).val n₂
            rw [hd, hm'] at h1; omega))
          refine ihk ⟨p2, hp2_inj⟩ fun u1 w1 u2 w2 h1 h2 hc => hrain h1 h2 ?_
          change (if (⟨(f u1).val / n₂, _⟩ : Fin N) = ⟨(f w1).val / n₂, _⟩ then _ else _) =
                 (if (⟨(f u2).val / n₂, _⟩ : Fin N) = ⟨(f w2).val / n₂, _⟩ then _ else _)
          rw [if_pos (Fin.ext (hconst u1 w1)), if_pos (Fin.ext (hconst u2 w2))]; exact hc
        · push Not at hconst
          rcases hconst with ⟨u, w, hne⟩
          exact ⟨k + 1, f, hrain, Or.inr ⟨u, w, by simpa [n₂] using hne⟩⟩
    rcases hex_nonconst with ⟨k', f', hrain', hnc⟩
    have hSne : (Finset.univ : Finset (Fin v)).Nonempty := Finset.card_pos.mp (by simp; omega)
    -- Apply `trie_decompose_lexPow` to `univ` and extract the top-level split with `a ≠ 0`
    have hex_half : ∃ τ ∈ T, ∀ u w : Fin v, u ≠ w →
        τ.1 u w ≠ 0 ∧
        (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (f' u) (f' w) = π (distIdx r m hrm (τ.1 u w)) := by
      let u₀ := (Finset.univ : Finset (Fin v)).min' hSne
      -- Helper to flip a signature into `halfA r m` when its top shift `a` is nonzero
      have hflip : ∀ (S₁ : Finset (Fin v)) (mode : Bool) (a : ZMod N) (τ₁ τ₂ : TrieSig v N),
          S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) →
          a ≠ 0 →
          mode ∈ (if (Finset.univ \ S₁).card ≤ 1 then ({true} : Finset Bool) else {false, true}) →
          τ₁ ∈ trieFinset N S₁ →
          τ₂ ∈ trieFinset N (Finset.univ \ S₁) →
          ∃ τ ∈ T, (∀ u w : Fin v, absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂).1 u w) 0) ∧
                   (∀ u w : Fin v, τ.1 u w = 0 ↔ (combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂).1 u w = 0) := by
        intro S₁ mode a τ₁ τ₂ hS₁ ha hmode hτ₁ hτ₂
        by_cases hle : a.val ≤ r * m
        · have hpos : 1 ≤ a.val := by
            have := ZMod.val_ne_zero a |>.mpr ha; omega
          refine ⟨combineSig S₁ (Finset.univ \ S₁) mode a τ₁ τ₂,
            mem_biUnion.mpr ⟨S₁, hS₁, mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, hpos, hle⟩,
              mem_biUnion.mpr ⟨τ₁, hτ₁, mem_biUnion.mpr ⟨τ₂, hτ₂, mem_image.mpr ⟨mode, hmode, rfl⟩⟩⟩⟩⟩,
            fun _ _ => rfl, fun _ _ => Iff.rfl⟩
        · have hna_mem : -a ∈ halfA r m := by
            refine mem_filter.mpr ⟨mem_univ _, ?_⟩
            have hlt : a.val < 2 * r * m + 1 := ZMod.val_lt a
            have hnv : (-a).val = 2 * r * m + 1 - a.val := by
              rw [ZMod.neg_val, if_neg ha]
            rw [hnv]; have : 2 * r * m = 2 * (r * m) := by ring
            omega
          refine ⟨combineSig S₁ (Finset.univ \ S₁) mode (-a) (negSig τ₁) (negSig τ₂),
            mem_biUnion.mpr ⟨S₁, hS₁, mem_biUnion.mpr ⟨-a, hna_mem,
              mem_biUnion.mpr ⟨negSig τ₁, negSig_mem_trieFinset S₁ hτ₁,
                mem_biUnion.mpr ⟨negSig τ₂, negSig_mem_trieFinset (Finset.univ \ S₁) hτ₂,
                  mem_image.mpr ⟨mode, hmode, rfl⟩⟩⟩⟩⟩,
            fun u w => by rw [← negSig_combineSig]; exact absDist_neg_zero _,
            fun u w => by rw [← negSig_combineSig]; exact neg_eq_zero⟩
      -- Now actually perform the single top-level split of `univ` for `(k', f')`!
      cases k' with
      | zero =>
        let p (u : Fin v) : ZMod N := ((f' u).val : ZMod N)
        have hp_inj : Function.Injective p := fun u w heq => f'.injective (Fin.ext (by
          have hval := congrArg ZMod.val heq
          dsimp only [p] at hval
          have h1 : (((f' u).val : ℕ) : ZMod N).val = (f' u).val := ZMod.val_natCast_of_lt (f' u).isLt
          have h2 : (((f' w).val : ℕ) : ZMod N).val = (f' w).val := ZMod.val_natCast_of_lt (f' w).isLt
          rw [h1, h2] at hval; exact hval))
        let S₁ : Finset (Fin v) := {u₀}
        let S₂ : Finset (Fin v) := Finset.univ \ S₁
        have hS₁_mem : S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) := by
          simp only [validSplits, hSne, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨Finset.subset_univ _, mem_singleton_self u₀, by simp [S₁]; omega⟩
        have hS₂_ne : S₂.Nonempty := Finset.card_pos.mp (by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
          change S₂.card + S₁.card = (Finset.univ : Finset (Fin v)).card at this
          simp only [S₁, Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at this; omega)
        let w₀ := S₂.min' hS₂_ne
        have hw₀_ne : w₀ ≠ u₀ := fun e => (mem_sdiff.mp (Finset.min'_mem S₂ hS₂_ne)).2 (mem_singleton.mpr e)
        let a : ZMod N := p w₀ - p u₀
        have ha_ne : a ≠ 0 := sub_ne_zero.mpr (hp_inj.ne hw₀_ne)
        have hτ₁ : ((fun _ _ => 0, fun _ => 0) : TrieSig v N) ∈ trieFinset N S₁ := by
          rw [trieFinset, dif_pos (by simp [S₁])]; exact mem_singleton_self _
        rcases trie_decompose_lexPow hr hm π hπb 0 S₂ hS₂_ne f' (fun _ _ _ _ h => f'.injective h)
          with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
        let mode : Bool := if S₂.card ≤ 1 then true else false
        have hmode : mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) := by
          dsimp [mode]; split_ifs <;> simp
        rcases hflip S₁ mode a (fun _ _ => 0, fun _ => 0) τ₂ hS₁_mem ha_ne hmode hτ₁ hτ₂ with ⟨τ, hτT, hτ_ad, hτ_z⟩
        have hrho_eq : ∀ u : Fin v, (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u = p u - p u₀ := by
          intro u
          by_cases hu1 : u ∈ S₁
          · rw [mem_singleton.mp hu1]; simp [combineSig, S₁]
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            dsimp only [combineSig]; rw [if_neg hu1, if_pos hu2]
            by_cases hle1 : S₂.card ≤ 1
            · have heq : u = w₀ := Finset.card_le_one.mp hle1 u hu2 w₀ (Finset.min'_mem S₂ hS₂_ne)
              simp only [mode, if_pos hle1, ↓reduceIte, a, heq]
            · simp only [mode, if_neg hle1, Bool.false_eq_true, ↓reduceIte, a]
              rcases Finset.one_lt_card.mp (by omega : 1 < S₂.card) with ⟨x1, hx1, x2, hx2, hx12⟩
              rw [hτ₂_rho p (fun _ _ => by simp [p]) ⟨x1, hx1, x2, hx2, hp_inj.ne hx12⟩ u hu2]; ring
        refine ⟨τ, hτT, fun u w hne => ?_⟩
        have hdist_eq : distIdx r m hrm (τ.1 u w) =
            distIdx r m hrm ((combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w) := by
          have hae := hτ_ad u w
          change absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w) 0 at hae
          simp only [distIdx, hae]
        rw [hdist_eq]; refine ⟨mt (hτ_z u w).mp ?_, ?_⟩
        · by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁
          · exact absurd ((mem_singleton.mp hu1).trans (mem_singleton.mp hw1).symm) hne
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨h, _⟩; exact (mem_sdiff.mp h).2 hu1),
                  if_pos ⟨mem_union_left _ hu1, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hw1⟩)⟩,
                  hu', hw']; ring
            rw [hδ]; exact sub_ne_zero.mpr (hp_inj.ne hne)
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨_, h⟩; exact (mem_sdiff.mp h).2 hw1),
                  if_pos ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ u, hu1⟩), mem_union_left _ hw1⟩,
                  hu', hw']; ring
            rw [hδ]; exact sub_ne_zero.mpr (hp_inj.ne hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨mem_univ w, hw1⟩
            have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg (by tauto), if_pos ⟨hu2, hw2⟩]
            rw [hδ]; exact (hτ₂_col u hu2 w hw2 hne).1
        · by_cases hu1 : u ∈ S₁ <;> by_cases hw1 : w ∈ S₁
          · exact absurd ((mem_singleton.mp hu1).trans (mem_singleton.mp hw1).symm) hne
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨h, _⟩; exact (mem_sdiff.mp h).2 hu1),
                  if_pos ⟨mem_union_left _ hu1, mem_union_right _ (mem_sdiff.mpr ⟨mem_univ w, hw1⟩)⟩,
                  hu', hw']; ring
            rw [hδ]; exact cyclicColor_eq_distIdx hm hrm π hπb (f' u) (f' w) (f'.injective.ne hne)
          · have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 u -
                  (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).2 w else 0) = p u - p w
              rw [if_neg (by tauto), if_neg (by intro ⟨_, h⟩; exact (mem_sdiff.mp h).2 hw1),
                  if_pos ⟨mem_union_right _ (mem_sdiff.mpr ⟨mem_univ u, hu1⟩), mem_union_left _ hw1⟩,
                  hu', hw']; ring
            rw [hδ]; exact cyclicColor_eq_distIdx hm hrm π hπb (f' u) (f' w) (f'.injective.ne hne)
          · have hu2 : u ∈ S₂ := mem_sdiff.mpr ⟨mem_univ u, hu1⟩
            have hw2 : w ∈ S₂ := mem_sdiff.mpr ⟨mem_univ w, hw1⟩
            have hδ : (combineSig S₁ S₂ mode a (fun _ _ => 0, fun _ => 0) τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg (by tauto), if_pos ⟨hu2, hw2⟩]
            rw [hδ]; exact (hτ₂_col u hu2 w hw2 hne).2
      | succ k' =>
        let n₂ := lexPowOrd N k'
        have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k'
        let proj₁ (u : Fin v) : Fin N := ⟨(f' u).val / n₂, Nat.div_lt_of_lt_mul (mul_comm N n₂ ▸ (f' u).isLt)⟩
        let proj₂ (u : Fin v) : Fin n₂ := ⟨(f' u).val % n₂, Nat.mod_lt (f' u).val hn₂⟩
        let p (u : Fin v) : ZMod N := ((proj₁ u).val : ZMod N)
        let q₀ := proj₁ u₀
        let S₁ : Finset (Fin v) := Finset.univ.filter (fun u => proj₁ u = q₀)
        let S₂ : Finset (Fin v) := Finset.univ \ S₁
        have hnc1 : ∃ u w : Fin v, proj₁ u ≠ proj₁ w := by
          rcases hnc with h0 | ⟨u, w, hne⟩
          · exact absurd h0 (Nat.add_one_ne_zero _)
          · exact ⟨u, w, fun e => hne (by simpa [proj₁, n₂] using congrArg Fin.val e)⟩
        have hS₁_ne : S₁.Nonempty := ⟨u₀, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
        have hS₂_ne : S₂.Nonempty := by
          rcases hnc1 with ⟨u, w, hne⟩
          by_cases huq : proj₁ u = q₀
          · exact ⟨w, mem_sdiff.mpr ⟨mem_univ _, fun h => hne (huq.trans (mem_filter.mp h).2.symm)⟩⟩
          · exact ⟨u, mem_sdiff.mpr ⟨mem_univ _, fun h => huq (mem_filter.mp h).2⟩⟩
        have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
        have hpos1 : 0 < S₁.card := Finset.card_pos.mpr hS₁_ne
        have hpos2 : 0 < S₂.card := Finset.card_pos.mpr hS₂_ne
        have hS₁_mem : S₁ ∈ validSplits (Finset.univ : Finset (Fin v)) := by
          simp only [validSplits, hSne, ↓reduceDIte, mem_filter, mem_powerset]
          exact ⟨Finset.subset_univ _, mem_filter.mpr ⟨mem_univ _, rfl⟩, by
            have hcard_eq : (Finset.univ \ S₁).card + S₁.card = v := by
              simpa [Finset.card_univ, Fintype.card_fin] using hsd
            have hS2c : S₂.card = (Finset.univ \ S₁).card := rfl
            omega⟩
        have hinj2_1 : Set.InjOn proj₂ S₁ := fun u hu w hw heq => f'.injective (Fin.ext (by
          have hd : (f' u).val / n₂ = (f' w).val / n₂ := congrArg Fin.val ((mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm)
          have hm' : (f' u).val % n₂ = (f' w).val % n₂ := congrArg Fin.val heq
          have h1 := Nat.div_add_mod (f' u).val n₂; have h2 := Nat.div_add_mod (f' w).val n₂
          rw [hd, hm'] at h1; omega))
        rcases trie_decompose_lexPow hr hm π hπb k' S₁ hS₁_ne proj₂ hinj2_1 with ⟨τ₁, hτ₁, hτ₁_col, _⟩
        let w₀ := S₂.min' hS₂_ne
        have hw₀ : w₀ ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
        have hpw₀_ne : proj₁ w₀ ≠ q₀ := fun e => (mem_sdiff.mp hw₀).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
        let a : ZMod N := p w₀ - p u₀
        have ha_ne : a ≠ 0 := sub_ne_zero.mpr fun he => hpw₀_ne (Fin.ext (by
          have := congrArg ZMod.val he
          dsimp only [p] at this
          rwa [ZMod.val_natCast_of_lt (proj₁ w₀).isLt, ZMod.val_natCast_of_lt (proj₁ u₀).isLt] at this))
        have hS₂_branch : ∃ (mode : Bool) (τ₂ : TrieSig v N),
            mode ∈ (if S₂.card ≤ 1 then ({true} : Finset Bool) else {false, true}) ∧
            τ₂ ∈ trieFinset N S₂ ∧
            (∀ u ∈ S₂, ∀ w ∈ S₂, u ≠ w →
              τ₂.1 u w ≠ 0 ∧ (lexPowC hn₀ (cyclicColoring hm π hπb) (k' + 1)).color (f' u) (f' w) = π (distIdx r m hrm (τ₂.1 u w))) ∧
            (∀ u ∈ S₂, (if mode then a else a + τ₂.2 u) = p u - p u₀) := by
          by_cases hconst2 : ∀ u ∈ S₂, ∀ w ∈ S₂, proj₁ u = proj₁ w
          · have hinj2_2 : Set.InjOn proj₂ S₂ := fun u hu w hw heq => f'.injective (Fin.ext (by
              have hd : (f' u).val / n₂ = (f' w).val / n₂ := congrArg Fin.val (hconst2 u hu w hw)
              have hm' : (f' u).val % n₂ = (f' w).val % n₂ := congrArg Fin.val heq
              have h1 := Nat.div_add_mod (f' u).val n₂; have h2 := Nat.div_add_mod (f' w).val n₂
              rw [hd, hm'] at h1; omega))
            rcases trie_decompose_lexPow hr hm π hπb k' S₂ hS₂_ne proj₂ hinj2_2 with ⟨τ₂, hτ₂, hτ₂_col, _⟩
            refine ⟨true, τ₂, by split_ifs <;> simp, hτ₂, ?_, ?_⟩
            · intro u hu w hw hne
              rcases hτ₂_col u hu w hw hne with ⟨h0, hc⟩
              refine ⟨h0, ?_⟩
              change (if proj₁ u = proj₁ w then (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (proj₂ u) (proj₂ w) else _) = _
              rw [if_pos (hconst2 u hu w hw)]; exact hc
            · intro u hu; simp only [↓reduceIte, a, p, hconst2 u hu w₀ hw₀]
          · have h2_le : ¬ S₂.card ≤ 1 := fun hle => hconst2 fun u hu w hw =>
              congrArg proj₁ (Finset.card_le_one.mp hle u hu w hw)
            push Not at hconst2
            rcases trie_decompose_lexPow hr hm π hπb (k' + 1) S₂ hS₂_ne f' (fun _ _ _ _ h => f'.injective h)
              with ⟨τ₂, hτ₂, hτ₂_col, hτ₂_rho⟩
            have hne_z : ∃ u ∈ S₂, ∃ w ∈ S₂, p u ≠ p w := by
              rcases hconst2 with ⟨u, hu, w, hw, hne⟩
              exact ⟨u, hu, w, hw, fun he => hne (Fin.ext (by
                have := congrArg ZMod.val he
                dsimp only [p] at this
                rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))⟩
            refine ⟨false, τ₂, by simp [h2_le], hτ₂, hτ₂_col, ?_⟩
            intro u hu
            have hr2 := hτ₂_rho p (fun u _ => by dsimp [p, proj₁, n₂, N]) hne_z u hu
            simp only [Bool.false_eq_true, ↓reduceIte, a, hr2]; ring
        rcases hS₂_branch with ⟨mode, τ₂, hmode, hτ₂, hτ₂_col, hS₂_rho⟩
        rcases hflip S₁ mode a τ₁ τ₂ hS₁_mem ha_ne hmode hτ₁ hτ₂ with ⟨τ, hτT, hτ_ad, hτ_z⟩
        have hrho_eq : ∀ u : Fin v, (combineSig S₁ S₂ mode a τ₁ τ₂).2 u = p u - p u₀ := by
          intro u
          by_cases hu1 : u ∈ S₁
          · dsimp only [combineSig]; rw [if_pos hu1]; simp [p, (mem_filter.mp hu1).2, q₀]
          · dsimp only [combineSig]; rw [if_neg hu1, if_pos (mem_sdiff.mpr ⟨mem_univ u, hu1⟩)]
            exact hS₂_rho u (mem_sdiff.mpr ⟨mem_univ u, hu1⟩)
        refine ⟨τ, hτT, fun u w hne => ?_⟩
        have hdist_eq : distIdx r m hrm (τ.1 u w) =
            distIdx r m hrm ((combineSig S₁ S₂ mode a τ₁ τ₂).1 u w) := by
          have hae := hτ_ad u w
          change absDist r m (τ.1 u w) 0 = absDist r m ((combineSig S₁ S₂ mode a τ₁ τ₂).1 u w) 0 at hae
          simp only [distIdx, hae]
        rw [hdist_eq]
        by_cases h1 : u ∈ S₁ ∧ w ∈ S₁
        · have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = τ₁.1 u w := by dsimp only [combineSig]; rw [if_pos h1]
          rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact (hτ₁_col u h1.1 w h1.2 hne).1), ?_⟩
          change (if proj₁ u = proj₁ w then (lexPowC hn₀ (cyclicColoring hm π hπb) k').color (proj₂ u) (proj₂ w) else _) = _
          rw [if_pos ((mem_filter.mp h1.1).2.trans (mem_filter.mp h1.2).2.symm)]
          exact (hτ₁_col u h1.1 w h1.2 hne).2
        · by_cases h2' : u ∈ S₂ ∧ w ∈ S₂
          · have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = τ₂.1 u w := by
              dsimp only [combineSig]; rw [if_neg h1, if_pos h2']
            rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact (hτ₂_col u h2'.1 w h2'.2 hne).1), ?_⟩
            exact (hτ₂_col u h2'.1 w h2'.2 hne).2
          · have hpair : (u ∈ S₁ ∧ w ∈ S₂) ∨ (u ∈ S₂ ∧ w ∈ S₁) := by
              by_cases hu1 : u ∈ S₁
              · exact Or.inl ⟨hu1, mem_sdiff.mpr ⟨mem_univ w, fun hw1 => h1 ⟨hu1, hw1⟩⟩⟩
              · exact Or.inr ⟨mem_sdiff.mpr ⟨mem_univ u, hu1⟩, by
                  by_contra hw1; exact h2' ⟨mem_sdiff.mpr ⟨mem_univ u, hu1⟩, mem_sdiff.mpr ⟨mem_univ w, hw1⟩⟩⟩
            have hpne : proj₁ u ≠ proj₁ w := by
              rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
              · intro e; exact (mem_sdiff.mp hw2).2 (mem_filter.mpr ⟨mem_univ _, e.symm.trans (mem_filter.mp hu1).2⟩)
              · intro e; exact (mem_sdiff.mp hu2).2 (mem_filter.mpr ⟨mem_univ _, e.trans (mem_filter.mp hw1).2⟩)
            have hun : u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ := by
              rcases hpair with ⟨hu1, hw2⟩ | ⟨hu2, hw1⟩
              · exact ⟨mem_union_left _ hu1, mem_union_right _ hw2⟩
              · exact ⟨mem_union_right _ hu2, mem_union_left _ hw1⟩
            have hδ : (combineSig S₁ S₂ mode a τ₁ τ₂).1 u w = p u - p w := by
              have hu' := hrho_eq u; have hw' := hrho_eq w
              change (if u ∈ S₁ ∧ w ∈ S₁ then _ else if u ∈ S₂ ∧ w ∈ S₂ then _
                else if u ∈ S₁ ∪ S₂ ∧ w ∈ S₁ ∪ S₂ then
                  (combineSig S₁ S₂ mode a τ₁ τ₂).2 u - (combineSig S₁ S₂ mode a τ₁ τ₂).2 w else 0) = p u - p w
              rw [if_neg h1, if_neg h2', if_pos hun, hu', hw']; ring
            have hpz : p u ≠ p w := fun he => hpne (Fin.ext (by
              have := congrArg ZMod.val he
              dsimp only [p] at this
              rwa [ZMod.val_natCast_of_lt (proj₁ u).isLt, ZMod.val_natCast_of_lt (proj₁ w).isLt] at this))
            rw [hδ]; refine ⟨mt (hτ_z u w).mp (by rw [hδ]; exact sub_ne_zero.mpr hpz), ?_⟩
            change (if proj₁ u = proj₁ w then _ else (cyclicColoring hm π hπb).color (proj₁ u) (proj₁ w)) = _
            rw [if_neg hpne]; exact cyclicColor_eq_distIdx hm hrm π hπb (proj₁ u) (proj₁ w) hpne
    rcases hex_half with ⟨τ, hτT, hτ_col⟩
    have hτ_inj : Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))) := by
      intro d1 hd1 d2 hd2 hpeq
      rcases mem_image.mp hd1 with ⟨e1, he1, rfl⟩
      rcases mem_image.mp hd2 with ⟨e2, he2, rfl⟩
      have ha1 : H.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
      have ha2 : H.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
      have hcol1 := (hτ_col e1.out.1 e1.out.2 (H.ne_of_adj ha1)).2
      have hcol2 := (hτ_col e2.out.1 e2.out.2 (H.ne_of_adj ha2)).2
      have hs := hrain' ha1 ha2 (hcol1.trans (hpeq.trans hcol2.symm))
      have he_eq : e1 = e2 := by rw [← Quot.out_eq e1, ← Quot.out_eq e2]; exact hs
      rw [he_eq]
    have hτ_card : (sigDistSet hrm H τ).card = e := by
      have hds_inj : Set.InjOn (fun e : Sym2 (Fin v) => distIdx r m hrm (τ.1 e.out.1 e.out.2)) H.edgeFinset := by
        intro e1 he1 e2 he2 hdeq
        have ha1 : H.Adj e1.out.1 e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
        have ha2 : H.Adj e2.out.1 e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
        have hcol1 := (hτ_col e1.out.1 e1.out.2 (H.ne_of_adj ha1)).2
        have hcol2 := (hτ_col e2.out.1 e2.out.2 (H.ne_of_adj ha2)).2
        have hs := hrain' ha1 ha2 (hcol1.trans ((congrArg π hdeq).trans hcol2.symm))
        rw [← Quot.out_eq e1, ← Quot.out_eq e2]; exact hs
      rw [sigDistSet, Finset.card_image_of_injOn hds_inj]
    exact mem_biUnion.mpr ⟨τ, mem_filter.mpr ⟨hτT, hτ_card⟩, mem_filter.mpr ⟨hπP, hτ_inj⟩⟩
  -- Apply union bound + `card_parts_inj_on_finset_le` + `card_trieFinsetHalf_le`
  have hmul : Bad.card * (r * m).choose e ≤ Parts.card * (T.card * (m.choose e * r ^ e)) := by
    calc Bad.card * (r * m).choose e
        ≤ (Tgood.biUnion (fun τ => Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))))).card *
            (r * m).choose e := Nat.mul_le_mul_right _ (Finset.card_le_card hBad_sub)
      _ ≤ (∑ τ ∈ Tgood, (Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))).card) *
            (r * m).choose e := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ τ ∈ Tgood, (Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m))))).card *
            (r * m).choose e := Finset.sum_mul _ _ _
      _ ≤ ∑ _τ ∈ Tgood, Parts.card * (m.choose e * r ^ e) := Finset.sum_le_sum fun τ hτ => by
            have hc := (mem_filter.mp hτ).2
            have hb := card_parts_inj_on_finset_le hr (sigDistSet hrm H τ) (by rw [hc]; exact hem)
            dsimp only at hb; rw [hc] at hb
            have hP_eq : Parts = Finset.univ.filter (IsBalancedCyclicPartition r m) := by
              ext x; simp [Parts]
            have hset_eq : Parts.filter (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))) =
                (Finset.univ.filter (IsBalancedCyclicPartition r m)).filter
                  (fun π => Set.InjOn π (sigDistSet hrm H τ : Set (Fin (r * m)))) := by
              ext x; simp [Parts]
            rw [hset_eq, hP_eq]
            refine le_trans ?_ (le_of_eq (mul_assoc _ _ _))
            convert hb
            rfl
      _ = Tgood.card * (Parts.card * (m.choose e * r ^ e)) := by simp
      _ ≤ T.card * (Parts.card * (m.choose e * r ^ e)) := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
      _ = Parts.card * (T.card * (m.choose e * r ^ e)) := by ring
  have hT_le : T.card ≤ schroderT v * (r * m) * N ^ (v - 2) := card_trieFinsetHalf_le hr hm hv
  have hBad_lt : Bad.card < Parts.card := by
    have hch_pos : 0 < (r * m).choose e := Nat.choose_pos (le_trans hem (Nat.le_mul_of_pos_left m hr))
    have hlt : Bad.card * (r * m).choose e < Parts.card * (r * m).choose e :=
      calc Bad.card * (r * m).choose e
          ≤ Parts.card * (T.card * (m.choose e * r ^ e)) := hmul
        _ ≤ Parts.card * (schroderT v * (r * m) * N ^ (v - 2) * (m.choose e * r ^ e)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hT_le)
        _ < Parts.card * (r * m).choose e := Nat.mul_lt_mul_of_pos_left hbound hPpos
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hsd : (Parts \ Bad).card + Bad.card = Parts.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ Bad).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb : IsBalancedCyclicPartition r m π := (mem_filter.mp hπP).2
  exact ⟨π, hπb, fun k hrain => hπnB (mem_filter.mpr ⟨hπP, hπb, k, hrain⟩)⟩


/-- **General Slack-Color Universal Tree-Quotient Disproof at m Colors**
(ZERO 2-percolation, ZERO minimum-degree hypothesis!):
For every threshold 	₀, there exist 	 ≥ t₀ and a balanced m-coloring of K_{m*t+1}
containing NO rainbow copy of H. -/
theorem not_hasBalancedRainbowPropertyAt_of_treeQuotient_bound {r m v : ℕ}
    (hr : 1 ≤ r) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : 1 ≤ H.edgeFinset.card) (hem : H.edgeFinset.card ≤ m)
    (hbound : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) *
      (m.choose H.edgeFinset.card * r ^ H.edgeFinset.card) < (r * m).choose H.edgeFinset.card) :
    ∀ t₀ : ℕ, ∃ t : ℕ, t₀ ≤ t ∧ ∃ c : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c H := by
  rcases exists_lexPow_noRainbow_of_treeQuotient_bound_slack hr hv H he hem hbound with ⟨π, hπ, hno⟩
  intro t₀
  have hn₀ : 0 < 2 * r * m + 1 := by omega
  have hord_pos : ∀ k : ℕ, 0 < lexPowOrd (2 * r * m + 1) k := fun k => lexPowOrd_pos hn₀ k
  have hdeg_ge : ∀ k : ℕ, k ≤ lexPowDeg (2 * r * m + 1) (2 * r) k := by
    intro k; induction k with
    | zero => simp [lexPowDeg]
    | succ k ih =>
      have hp : 1 ≤ lexPowOrd (2 * r * m + 1) k := hord_pos k
      have : 1 ≤ lexPowOrd (2 * r * m + 1) k * (2 * r) := by nlinarith
      simp only [lexPowDeg]; omega
  have hord_eq : ∀ k : ℕ, lexPowOrd (2 * r * m + 1) k = m * lexPowDeg (2 * r * m + 1) (2 * r) k + 1 := by
    intro k; induction k with
    | zero => simp [lexPowOrd, lexPowDeg]; ring
    | succ k ih => simp only [lexPowOrd, lexPowDeg]; rw [ih]; ring
  refine ⟨lexPowDeg (2 * r * m + 1) (2 * r) t₀, hdeg_ge t₀, ?_⟩
  have h1 : ∀ (n t : ℕ) (hn : n = m * t + 1) (c : BalancedColoring n m t),
      ¬ HasRainbow c H → ∃ c' : BalancedColoring (m * t + 1) m t, ¬ HasRainbow c' H := by
    intro n t hn c hc; subst hn; exact ⟨c, hc⟩
  exact h1 _ _ (hord_eq t₀) (lexPowC hn₀ (cyclicColoring (le_trans he hem) π hπ) t₀) (hno t₀)

/-! ### 4. Reusable `m`-Step & `v → v + 1` Closed-Form Induction Helpers -/

private def phiQ (B : ℚ) (v m r : ℕ) : ℚ :=
  B * (r * m : ℚ) * (2 * r * m + 1 : ℚ) ^ (v - 2) * ((r : ℚ) ^ m / ((r * m).choose m : ℚ))

private def phiCF (v m r : ℕ) : ℚ :=
  phiQ (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) v m r

private lemma phiQ_of_schroderT_le {v m r : ℕ} (hv : 1 ≤ v) :
    phiQ (schroderT v : ℚ) v m r ≤ phiCF v m r := by
  unfold phiQ phiCF
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)) (by positivity)
  rw [le_div_iff₀ (by positivity : (0 : ℚ) < 100 * (77 : ℚ) ^ v)]
  have hmaj : (100 : ℚ) * 77 ^ v * schroderT v ≤ 69 * 200 ^ v * v.factorial := by
    exact_mod_cast schroderT_egf_majorant v hv
  linarith

private lemma treeQuotient_bound_of_phiQ_lt_one {v m r : ℕ} (hr : 1 ≤ r)
    (h : phiQ (schroderT v : ℚ) v m r < 1) :
    schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m := by
  have hp : (0 : ℚ) < ((r * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left m hr)
  unfold phiQ at h
  have hq : (schroderT v : ℚ) * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < ((r * m).choose m : ℚ) := by
    have hm := mul_lt_mul_of_pos_right h hp
    have hL : (schroderT v : ℚ) * (r * m) * (2 * r * m + 1) ^ (v - 2) * ((r : ℚ) ^ m / ((r * m).choose m : ℚ)) *
        ((r * m).choose m : ℚ) = (schroderT v : ℚ) * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m := by
      field_simp [hp.ne']
    linarith [hm, hL]
  exact_mod_cast hq

/-- **Universal `m`-Monotonicity Lemma:** for `B ≥ 0`, `r ≥ 2`, `v ≥ 2`, `4 * (v - 1) ≤ m₀`,
and `p_r(m₀) ≤ 1/2`, `phiQ B v m r ≤ phiQ B v m₀ r` for ALL `m ≥ m₀`! -/
private lemma phiQ_antitone_m {B : ℚ} (hB : 0 ≤ B) {r v m₀ m : ℕ}
    (hr : 2 ≤ r) (hv : 2 ≤ v) (hm₀ : 4 * (v - 1) ≤ m₀) (hle : m₀ ≤ m)
    (hp : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m₀ + j : ℚ) / (r * m₀ + j : ℚ)) ≤ 1 / 2) :
    phiQ B v m r ≤ phiQ B v m₀ r := by
  induction m, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have hk_pos : 1 ≤ k := by omega
    have hstep_ratio : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ)) ≤ 1 / 2 :=
      (prob_step_ratio_antitone hr hk).trans hp
    have hm_rat : ((k + 1 : ℚ) / k) ^ (v - 1) ≤ 2 := by
      have h4 : (((k + 1 : ℚ) / k) ^ (v - 1)) ^ 4 ≤ (2 : ℚ) ^ 4 := by
        rw [← pow_mul]
        calc ((k + 1 : ℚ) / k) ^ ((v - 1) * 4)
            ≤ ((k + 1 : ℚ) / k) ^ k := pow_le_pow_right₀ (by rw [le_div_iff₀ (by positivity)]; linarith) (by omega)
          _ ≤ 3 := by simpa using one_add_div_pow_le_three_pow k 1 hk_pos
          _ ≤ 2 ^ 4 := by norm_num
      by_contra hgt; push Not at hgt
      have : (2 : ℚ) ^ 4 < (((k + 1 : ℚ) / k) ^ (v - 1)) ^ 4 := pow_lt_pow_left₀ hgt (by norm_num) (by decide)
      linarith
    have hlin : (2 * r * (k + 1 : ℚ) + 1) ≤ ((k + 1 : ℚ) / k) * (2 * r * k + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < k)]; nlinarith
    have hpow_fac : (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) ≤
        2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2)) := by
      have h1 : (r * (k + 1 : ℚ)) = ((k + 1 : ℚ) / k) * (r * k) := by field_simp [(by positivity : (k : ℚ) ≠ 0)]
      have h2 : (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) ≤ ((k + 1 : ℚ) / k) ^ (v - 2) * (2 * r * k + 1) ^ (v - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin (v - 2)
      calc (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2)
          ≤ (((k + 1 : ℚ) / k) * (r * k)) * (((k + 1 : ℚ) / k) ^ (v - 2) * (2 * r * k + 1) ^ (v - 2)) := by
            rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((k + 1 : ℚ) / k) ^ (v - 1) * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2)) := by
            rw [show v - 1 = (v - 2) + 1 by omega, pow_succ']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hm_rat (by positivity)
    unfold phiQ
    push_cast
    rw [choose_prob_succ_eq hr]
    calc B * (r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2) *
            (((r : ℚ) ^ k / ((r * k).choose k : ℚ)) *
              ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ))
        = B * ((r * (k + 1 : ℚ)) * (2 * r * (k + 1 : ℚ) + 1) ^ (v - 2)) *
            ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) *
            ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ) := by ring
      _ ≤ B * (2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2))) *
            ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) * (1 / 2) := by
            have hA : 0 ≤ B * (2 * ((r * k : ℚ) * (2 * r * k + 1) ^ (v - 2))) * ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) := by positivity
            have hpr_nn : 0 ≤ ∏ j ∈ Finset.Ico 1 r, ((r - 1) * k + j : ℚ) / (r * k + j : ℚ) :=
              Finset.prod_nonneg fun j _ => div_nonneg (by
                have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
                nlinarith [Nat.cast_nonneg (α := ℚ) k, Nat.cast_nonneg (α := ℚ) j]) (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_fac hB) (by positivity))
              hstep_ratio hpr_nn hA
      _ = B * (r * k : ℚ) * (2 * r * k + 1 : ℚ) ^ (v - 2) * ((r : ℚ) ^ k / ((r * k).choose k : ℚ)) := by ring

/-- Clean `v → v + 1` closed-form induction with `((v₀ + 3)/(v₀ + 1))^3 * pcap ≤ 1` (covers all 3 laws!). -/
private lemma phiCF_lt_one_ge {v₀ r : ℕ} {M : ℕ → ℕ} {pcap : ℚ}
    (hr : 2 ≤ r) (hv₀ : 20 ≤ v₀) (hp_nn : 0 ≤ pcap) (hp_le1 : pcap ≤ 1)
    (hp_base : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * M v₀ + j : ℚ) / (r * M v₀ + j : ℚ)) ≤ pcap)
    (hM_mono : ∀ v ≥ v₀, M v ≤ M (v + 1))
    (hM_diff : ∀ v ≥ v₀, (v - 1) / 2 ≤ M (v + 1) - M v)
    (hM_ratio : ∀ v ≥ v₀, M (v + 1) * v ≤ M v * (v + 3))
    (hM_ub : ∀ v ≥ v₀, (2 * r * M (v + 1) + 1 : ℚ) ≤ (r : ℚ) * (v + 1 : ℚ) ^ 2)
    (hstep_base0 : (200 / 77 : ℚ) * (v₀ + 1 : ℚ) * ((r : ℚ) * (v₀ + 1 : ℚ) ^ 2) * 27 * pcap ^ ((v₀ - 1) / 2) ≤ 1)
    (hstep_base1 : (200 / 77 : ℚ) * (v₀ + 2 : ℚ) * ((r : ℚ) * (v₀ + 2 : ℚ) ^ 2) * 27 * pcap ^ (v₀ / 2) ≤ 1)
    (hstep_mono : ((v₀ + 3 : ℚ) / (v₀ + 1 : ℚ)) ^ 3 * pcap ≤ 1)
    (hbase0 : phiCF v₀ (M v₀) r < 1) :
    ∀ v ≥ v₀, phiCF v (M v) r < 1 := by
  have hM_ge : ∀ v ≥ v₀, M v₀ ≤ M v := by
    intro v hv; induction v, hv using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact ih.trans (hM_mono k hk)
  have hstep1 : ∀ v ≥ v₀,
      phiCF (v + 1) (M (v + 1)) r ≤
      phiCF v (M v) r * ((200 / 77 : ℚ) * (v + 1 : ℚ) * ((r : ℚ) * (v + 1 : ℚ) ^ 2) * 27 * pcap ^ ((v - 1) / 2)) := by
    intro v hv
    have hm_pos : 0 < M v := by
      have hdiff_pos : 0 < M (v + 1) - M v := lt_of_lt_of_le (by omega) (hM_diff v hv)
      by_contra h0; push Not at h0; have hv0 : M v = 0 := by omega
      have hrat := hM_ratio v hv; rw [hv0, zero_mul] at hrat
      have hM1_0 : M (v + 1) = 0 := by
        have hv_pos : 0 < v := by omega
        exact (Nat.mul_eq_zero.mp (Nat.le_zero.mp hrat)).resolve_right hv_pos.ne'
      rw [hM1_0] at hdiff_pos; omega
    have hpr_v : (∏ j ∈ Finset.Ico 1 r, ((r - 1) * M v + j : ℚ) / (r * M v + j : ℚ)) ≤ pcap :=
      (prob_step_ratio_antitone hr (hM_ge v hv)).trans hp_base
    have hprob_v : ((r : ℚ) ^ M (v + 1) / ((r * M (v + 1)).choose (M (v + 1)) : ℚ)) ≤
        ((r : ℚ) ^ M v / ((r * M v).choose (M v) : ℚ)) * pcap ^ ((v - 1) / 2) := by
      have heq : M (v + 1) = M v + (M (v + 1) - M v) := (Nat.add_sub_of_le (hM_mono v hv)).symm
      rw [heq]
      refine (choose_prob_add_le hr).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc (∏ j ∈ Finset.Ico 1 r, ((r - 1) * M v + j : ℚ) / (r * M v + j : ℚ)) ^ (M (v + 1) - M v)
          ≤ pcap ^ (M (v + 1) - M v) := pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => div_nonneg (by
              have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
              nlinarith [Nat.cast_nonneg (α := ℚ) (M v), Nat.cast_nonneg (α := ℚ) j]) (by positivity)) hpr_v _
        _ ≤ pcap ^ ((v - 1) / 2) := pow_le_pow_of_le_one hp_nn hp_le1 (hM_diff v hv)
    have hratio_pow : ((M (v + 1) : ℚ) / M v) ^ (v - 1) ≤ 27 := by
      have hm_pos_q : (0 : ℚ) < M v := Nat.cast_pos.mpr hm_pos
      have hv_pos_q : (0 : ℚ) < v := Nat.cast_pos.mpr (by omega)
      have h1 : (M (v + 1) : ℚ) / M v ≤ ((v + 3 : ℕ) : ℚ) / v := by
        rw [div_le_div_iff₀ hm_pos_q hv_pos_q, mul_comm ((v + 3 : ℕ) : ℚ)]
        exact_mod_cast hM_ratio v hv
      calc ((M (v + 1) : ℚ) / M v) ^ (v - 1)
          ≤ (((v + 3 : ℕ) : ℚ) / v) ^ (v - 1) := pow_le_pow_left₀ (by positivity) h1 _
        _ ≤ (((v + 3 : ℕ) : ℚ) / v) ^ v := pow_le_pow_right₀ (by
              rw [le_div_iff₀ hv_pos_q]; push_cast; linarith) (by omega)
        _ ≤ 3 ^ 3 := by simpa only [Nat.cast_add, Nat.cast_ofNat] using one_add_div_pow_le_three_pow v 3 (by omega)
        _ = 27 := by norm_num
    have hlin : (2 * r * (M (v + 1) : ℚ) + 1) ≤ ((M (v + 1) : ℚ) / M v) * (2 * r * M v + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : (0 : ℚ) < M v)]
      have hle_q : (M v : ℚ) ≤ M (v + 1) := by exact_mod_cast hM_mono v hv
      nlinarith
    have hmid : (r * M (v + 1) : ℚ) * (2 * r * M (v + 1) + 1 : ℚ) ^ (v - 2) ≤
        27 * ((r * M v : ℚ) * (2 * r * M v + 1 : ℚ) ^ (v - 2)) := by
      have h1 : (r * M (v + 1) : ℚ) = ((M (v + 1) : ℚ) / M v) * (r * M v) := by
        field_simp [(by positivity : (M v : ℚ) ≠ 0)]
      have h2 : (2 * r * M (v + 1) + 1 : ℚ) ^ (v - 2) ≤
          ((M (v + 1) : ℚ) / M v) ^ (v - 2) * (2 * r * M v + 1 : ℚ) ^ (v - 2) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hlin _
      calc (r * M (v + 1) : ℚ) * (2 * r * M (v + 1) + 1 : ℚ) ^ (v - 2)
          ≤ (((M (v + 1) : ℚ) / M v) * (r * M v)) *
              (((M (v + 1) : ℚ) / M v) ^ (v - 2) * (2 * r * M v + 1 : ℚ) ^ (v - 2)) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((M (v + 1) : ℚ) / M v) ^ (v - 1) * ((r * M v : ℚ) * (2 * r * M v + 1 : ℚ) ^ (v - 2)) := by
              rw [show v - 1 = (v - 2) + 1 by omega, pow_succ']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hratio_pow (by positivity)
    have hB_eq : (69 * (200 : ℚ) ^ (v + 1) * (v + 1).factorial / (100 * (77 : ℚ) ^ (v + 1))) =
        (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) * ((200 / 77 : ℚ) * (v + 1 : ℚ)) := by
      rw [pow_succ (200 : ℚ) v, pow_succ (77 : ℚ) v, Nat.factorial_succ]; push_cast
      field_simp [(by positivity : (77 : ℚ) ^ v ≠ 0)]
    unfold phiCF phiQ
    rw [show v + 1 - 2 = (v - 2) + 1 by omega, pow_succ (2 * (r : ℚ) * M (v + 1) + 1) (v - 2), hB_eq]
    have h1 := mul_le_mul_of_nonneg_left hmid (by positivity : (0 : ℚ) ≤ (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) * ((200 / 77 : ℚ) * (v + 1 : ℚ)))
    have h2 := mul_le_mul h1 (hM_ub v hv) (by positivity) (by positivity)
    have h3 := mul_le_mul h2 hprob_v (by positivity) (by positivity)
    calc (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) * ((200 / 77 : ℚ) * (v + 1 : ℚ)) *
            (r * (M (v + 1) : ℚ)) * ((2 * r * (M (v + 1) : ℚ) + 1) ^ (v - 2) * (2 * r * (M (v + 1) : ℚ) + 1)) *
            ((r : ℚ) ^ M (v + 1) / ((r * M (v + 1)).choose (M (v + 1)) : ℚ))
        = (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) * ((200 / 77 : ℚ) * (v + 1 : ℚ)) *
            ((r * (M (v + 1) : ℚ)) * (2 * r * (M (v + 1) : ℚ) + 1) ^ (v - 2)) *
            (2 * r * (M (v + 1) : ℚ) + 1) *
            ((r : ℚ) ^ M (v + 1) / ((r * M (v + 1)).choose (M (v + 1)) : ℚ)) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  let fac (v : ℕ) : ℚ := (200 / 77 : ℚ) * (v + 1 : ℚ) * ((r : ℚ) * (v + 1 : ℚ) ^ 2) * 27 * pcap ^ ((v - 1) / 2)
  have hfac_2 : ∀ k ≥ v₀, fac (k + 2) ≤ fac k := by
    intro k hk
    have hrat : ((k + 3 : ℚ) / (k + 1 : ℚ)) ^ 3 * pcap ≤ 1 := by
      have hle : (k + 3 : ℚ) / (k + 1 : ℚ) ≤ (v₀ + 3 : ℚ) / (v₀ + 1 : ℚ) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have : (v₀ : ℚ) ≤ k := by exact_mod_cast hk
        nlinarith
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 3) hp_nn).trans hstep_mono
    dsimp [fac]
    have hpk : ((k + 1 : ℕ) / 2) = (k - 1) / 2 + 1 := by omega
    change (200 / 77 : ℚ) * ((k + 2 : ℕ) + 1 : ℚ) * ((r : ℚ) * ((k + 2 : ℕ) + 1 : ℚ) ^ 2) * 27 * pcap ^ ((k + 1) / 2) ≤ _
    rw [hpk, pow_succ pcap]
    have heq : (200 / 77 : ℚ) * ((k + 2 : ℕ) + 1 : ℚ) * ((r : ℚ) * ((k + 2 : ℕ) + 1 : ℚ) ^ 2) * 27 *
          (pcap ^ ((k - 1) / 2) * pcap) =
        ((200 / 77 : ℚ) * (k + 1 : ℚ) * ((r : ℚ) * (k + 1 : ℚ) ^ 2) * 27 * pcap ^ ((k - 1) / 2)) *
          (((k + 3 : ℚ) / (k + 1 : ℚ)) ^ 3 * pcap) := by
      push_cast; field_simp [(by positivity : (k + 1 : ℚ) ≠ 0)]; ring
    rw [heq]; exact mul_le_of_le_one_right (by positivity) hrat
  have hfac_all : ∀ v ≥ v₀, fac v ≤ 1 := by
    intro v hv
    obtain ⟨d, hd⟩ : ∃ d, v = v₀ + d := ⟨v - v₀, by omega⟩
    subst hd
    induction d using Nat.strong_induction_on with
    | h d ih =>
      match d with
      | 0 => simpa [fac] using hstep_base0
      | 1 =>
        dsimp only [fac]
        rw [show v₀ + 1 - 1 = v₀ by omega, show ((v₀ + 1 : ℕ) : ℚ) + 1 = (v₀ : ℚ) + 2 by push_cast; ring]
        exact hstep_base1
      | d + 2 =>
        have : v₀ + (d + 2) = (v₀ + d) + 2 := by omega
        rw [this]; exact (hfac_2 (v₀ + d) (by omega)).trans (ih d (by omega) (by omega))
  intro v hv
  induction v, hv using Nat.le_induction with
  | base => exact hbase0
  | succ k hk ih =>
    exact (hstep1 k hk).trans_lt ((mul_le_of_le_one_right (by unfold phiCF phiQ; positivity) (hfac_all k hk)).trans_lt ih)

/-! ### 5. Base Kernel Certificates (`decide +kernel` via `schroderTListFast` & `prodRangeFast`) -/

/-- `O(n²)` Pascal row generator with ZERO `Nat.choose` calls in the kernel. -/
private def nextPascalRow (row : List ℕ) : List ℕ :=
  List.zipWith (· + ·) (0 :: row) (row ++ [0])

private def pascalRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nextPascalRow (pascalRow n)

private lemma nextPascalRow_length (row : List ℕ) :
    (nextPascalRow row).length = row.length + 1 := by
  simp [nextPascalRow, List.length_zipWith]

private lemma pascalRow_length (n : ℕ) : (pascalRow n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pascalRow, nextPascalRow_length, ih]

private lemma pascalRow_getD (n k : ℕ) : (pascalRow n).getD k 0 = n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [pascalRow]
    | succ k => simp [pascalRow]
  | succ n ih =>
    have hlen : (pascalRow n).length = n + 1 := pascalRow_length n
    rw [pascalRow, nextPascalRow, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero]
      have h0 : (pascalRow n ++ [0])[0]? = some ((pascalRow n).getD 0 0) := by
        rw [List.getElem?_append_left (by omega : 0 < (pascalRow n).length),
            List.getElem?_eq_getElem (by omega : 0 < (pascalRow n).length)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : 0 < (pascalRow n).length)]
      rw [h0]; simp only [Option.getD_some, zero_add, ih 0, Nat.choose_zero_right]
    | succ k =>
      simp only [List.getElem?_cons_succ]
      by_cases h1 : k < n + 1
      · have he1 : (pascalRow n)[k]? = some ((pascalRow n).getD k 0) := by
          rw [List.getElem?_eq_getElem (by omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < (pascalRow n).length)]
        by_cases h2 : k + 1 < n + 1
        · have he2 : (pascalRow n ++ [0])[k + 1]? = some ((pascalRow n).getD (k + 1) 0) := by
            rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k + 1 < (pascalRow n).length)]
          rw [he1, he2]; simp only [Option.getD_some, Nat.choose_succ_succ]
          rw [ih k, ih (k + 1)]
        · have heq : k + 1 = n + 1 := by omega
          have he2 : (pascalRow n ++ [0])[k + 1]? = some 0 := by
            rw [List.getElem?_append_right (by omega)]
            simp [show k + 1 - (pascalRow n).length = 0 by omega]
          rw [he1, he2]; simp only [Option.getD_some, add_zero, heq]
          have hk_eq : k = n := by omega
          subst hk_eq; rw [ih k, Nat.choose_self, Nat.choose_self]
      · have hnone : (pascalRow n)[k]? = none := List.getElem?_eq_none (by omega)
        rw [hnone]; simp [Nat.choose_eq_zero_of_lt (by omega : n + 1 < k + 1)]

/-- `O(k²)` DP returning `([schroderT 0, ..., schroderT k], pascalRow k)` with ZERO `Nat.choose` calls! -/
private def schroderTListFastAux : ℕ → List ℕ × List ℕ
  | 0 => ([0], [1])
  | 1 => ([0, 1], [1, 1])
  | v + 2 =>
    let st := schroderTListFastAux (v + 1)
    let prev := st.1
    let row := st.2
    let nextVal := (List.range (v + 1)).foldl (fun acc idx =>
      let j := idx + 1
      let tj := prev.getD j 0
      let r := v + 2 - j
      let hr := if r = 1 then 1 else 2 * prev.getD r 0
      acc + row.getD idx 0 * tj * hr) 0
    (prev ++ [nextVal], nextPascalRow row)

private def schroderTListFast (k : ℕ) : List ℕ := (schroderTListFastAux k).1

private lemma foldl_add_eq_sum_loc {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private lemma schroderTListFastAux_spec (k : ℕ) :
    (schroderTListFastAux k).2 = pascalRow k ∧
    (schroderTListFastAux k).1.length = k + 1 ∧
    ∀ n ≤ k, (schroderTListFastAux k).1.getD n 0 = schroderT n := by
  induction k with
  | zero =>
    refine ⟨rfl, rfl, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this; simp [schroderTListFastAux, schroderT]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨by decide, rfl, fun n hn => ?_⟩
      interval_cases n <;> simp [schroderTListFastAux, schroderT]
    | succ v =>
      rcases ih with ⟨hrow, hlen, hget⟩
      have hval : (List.range (v + 1)).foldl (fun acc idx =>
          acc + (schroderTListFastAux (v + 1)).2.getD idx 0 *
            (schroderTListFastAux (v + 1)).1.getD (idx + 1) 0 *
            (if v + 2 - (idx + 1) = 1 then 1 else 2 * (schroderTListFastAux (v + 1)).1.getD (v + 2 - (idx + 1)) 0)) 0 =
          schroderT (v + 2) := by
        rw [foldl_add_eq_sum_loc, zero_add]
        have hlist_sum : ∀ (m : ℕ) (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
          intro m f; induction m with
          | zero => simp
          | succ m ihm =>
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihm, Finset.sum_range_succ]
        rw [hlist_sum]
        have hsum_eq : ∑ idx ∈ Finset.range (v + 1),
            (schroderTListFastAux (v + 1)).2.getD idx 0 *
              (schroderTListFastAux (v + 1)).1.getD (idx + 1) 0 *
              (if v + 2 - (idx + 1) = 1 then 1 else 2 * (schroderTListFastAux (v + 1)).1.getD (v + 2 - (idx + 1)) 0) =
            ∑ idx ∈ Finset.range (v + 1),
              (v + 1).choose idx * schroderT (idx + 1) * schroderH (v + 2 - (idx + 1)) := by
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hlt := mem_range.mp hidx
          rw [hrow, pascalRow_getD (v + 1) idx, hget (idx + 1) (by omega)]
          have hsub : v + 2 - (idx + 1) = v + 1 - idx := by omega
          by_cases h1 : v + 1 - idx = 1
          · simp only [schroderH, hsub, h1, le_refl, ↓reduceIte]
          · simp only [schroderH, hsub, h1, show ¬ v + 1 - idx ≤ 1 by omega, ↓reduceIte,
              hget (v + 1 - idx) (by omega)]
        rw [hsum_eq, schroderT_succ_eq (v + 2) (by omega), show v + 2 - 1 = v + 1 by omega]
        exact Finset.sum_bij (fun idx _ => idx + 1)
          (fun idx h => mem_Ico.mpr ⟨by omega, by have := mem_range.mp h; omega⟩)
          (fun _ _ _ _ h => by omega)
          (fun j hj => ⟨j - 1, mem_range.mpr (by have := mem_Ico.mp hj; omega), by have := (mem_Ico.mp hj).1; omega⟩)
          (fun idx _ => by simp)
      refine ⟨by simp [schroderTListFastAux, hrow, pascalRow],
        by simp [schroderTListFastAux, hlen], fun n hn => ?_⟩
      simp only [schroderTListFastAux]
      by_cases hlt : n < v + 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : n < (schroderTListFastAux (v + 1)).1.length),
            ← List.getD_eq_getElem?_getD]
        exact hget n (by omega)
      · have heq : n = v + 2 := by omega
        subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (schroderTListFastAux (v + 1)).1.length ≤ v + 2)]
        have hidx : v + 2 - (schroderTListFastAux (v + 1)).1.length = 0 := by omega
        rw [hidx]; simp only [List.getElem?_cons_zero, Option.getD_some]
        exact hval

private lemma t_57_eq : schroderT 57 = (schroderTListFast 57).getD 57 0 :=
  ((schroderTListFastAux_spec 57).2.2 57 le_rfl).symm
private lemma t_58_eq : schroderT 58 = (schroderTListFast 58).getD 58 0 :=
  ((schroderTListFastAux_spec 58).2.2 58 le_rfl).symm
private lemma t_59_eq : schroderT 59 = (schroderTListFast 59).getD 59 0 :=
  ((schroderTListFastAux_spec 59).2.2 59 le_rfl).symm

/-- Exact kernel check: `v = 57, m = 813, r = 6` (`Φ ≈ 0.6451 < 1`). -/
private lemma cert_v57_m813_r6 :
    (schroderTListFast 57).getD 57 0 * (6 * 813) * (2 * 6 * 813 + 1) ^ 55 * 6 ^ 813 * prodRangeFast 1 813 <
    prodRangeFast (5 * 813 + 1) 813 := by
  decide +kernel

/-- Exact kernel check: `v = 58, m = 841, r = 6` closed-form `cf(58) ≈ 0.1112 < 1`. -/
private lemma cert_cf_v58_m841_r6 :
    69 * 200 ^ 58 * prodRangeFast 1 58 * (6 * 841) * (2 * 6 * 841 + 1) ^ 56 * 6 ^ 841 * prodRangeFast 1 841 <
    100 * 77 ^ 58 * prodRangeFast (5 * 841 + 1) 841 := by
  decide +kernel

/-- Exact kernel check: `v = 58, m = 827, r = 7` (`Φ ≈ 0.7833 < 1`). -/
private lemma cert_v58_m827_r7 :
    (schroderTListFast 58).getD 58 0 * (7 * 827) * (2 * 7 * 827 + 1) ^ 56 * 7 ^ 827 * prodRangeFast 1 827 <
    prodRangeFast (6 * 827 + 1) 827 := by
  decide +kernel

/-- Exact kernel check: `v = 59, m = 856, r = 7` closed-form `cf(59) ≈ 0.0492 < 1`. -/
private lemma cert_cf_v59_m856_r7 :
    69 * 200 ^ 59 * prodRangeFast 1 59 * (7 * 856) * (2 * 7 * 856 + 1) ^ 57 * 7 ^ 856 * prodRangeFast 1 856 <
    100 * 77 ^ 59 * prodRangeFast (6 * 856 + 1) 856 := by
  decide +kernel

/-- Exact kernel check: `v = 59, m = 855, r = 8` (`Φ ≈ 0.000028 < 1`). -/
private lemma cert_v59_m855_r8 :
    (schroderTListFast 59).getD 59 0 * (8 * 855) * (2 * 8 * 855 + 1) ^ 57 * 8 ^ 855 * prodRangeFast 1 855 <
    prodRangeFast (7 * 855 + 1) 855 := by
  decide +kernel

/-- Exact kernel check: `v = 60, m = 885, r = 8` closed-form `cf(60) ≈ 0.0000007 < 1`. -/
private lemma cert_cf_v60_m885_r8 :
    69 * 200 ^ 60 * prodRangeFast 1 60 * (8 * 885) * (2 * 8 * 885 + 1) ^ 58 * 8 ^ 885 * prodRangeFast 1 885 <
    100 * 77 ^ 60 * prodRangeFast (7 * 885 + 1) 885 := by
  decide +kernel

/-- Generic bridge: from integer `prodRangeFast` inequality to `phiQ (schroderT v) v m r < 1`. -/
private lemma phiQ_lt_one_of_int {v m r : ℕ} (hr : 2 ≤ r) (_hv : 2 ≤ v)
    (hint : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m * prodRangeFast 1 m <
            prodRangeFast ((r - 1) * m + 1) m) :
    phiQ (schroderT v : ℚ) v m r < 1 := by
  have hch : (r * m).choose m * m.factorial = prodRangeFast ((r - 1) * m + 1) m := by
    have hrm_le : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
    have hsub : r * m + 1 - m = (r - 1) * m + 1 := by
      have : r * m = (r - 1) * m + m := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1]; rw [add_mul, one_mul]
      omega
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← descProd_eq_descFactorial hrm_le,
        ← prodRangeFast_eq_descProd (r * m) m hrm_le, hsub]
  have hf : m.factorial = prodRangeFast 1 m := (prodRangeFast_one_eq_factorial m).symm
  have hlt_n : schroderT v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < (r * m).choose m := by
    rw [← hf, ← hch] at hint
    exact Nat.lt_of_mul_lt_mul_right hint
  have hp_ch : (0 : ℚ) < ((r * m).choose m : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left m (by omega))
  unfold phiQ
  have hq : (schroderT v : ℚ) * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m < ((r * m).choose m : ℚ) := by
    exact_mod_cast hlt_n
  have heq : (schroderT v : ℚ) * (r * m : ℚ) * (2 * r * m + 1 : ℚ) ^ (v - 2) * ((r : ℚ) ^ m / ((r * m).choose m : ℚ)) =
      ((schroderT v : ℚ) * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m) / ((r * m).choose m : ℚ) := by ring
  rw [heq]; exact (div_lt_one hp_ch).mpr hq

/-- Generic bridge: from integer `prodRangeFast` inequality to `phiCF v m r < 1`. -/
private lemma phiCF_lt_one_of_int {v m r : ℕ} (hr : 2 ≤ r)
    (hint : 69 * 200 ^ v * prodRangeFast 1 v * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m * prodRangeFast 1 m <
            100 * 77 ^ v * prodRangeFast ((r - 1) * m + 1) m) :
    phiCF v m r < 1 := by
  have hch : (r * m).choose m * m.factorial = prodRangeFast ((r - 1) * m + 1) m := by
    have hrm_le : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
    have hsub : r * m + 1 - m = (r - 1) * m + 1 := by
      have : r * m = (r - 1) * m + m := by
        have hr1 : r = (r - 1) + 1 := by omega
        conv_lhs => rw [hr1]; rw [add_mul, one_mul]
      omega
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← descProd_eq_descFactorial hrm_le,
        ← prodRangeFast_eq_descProd (r * m) m hrm_le, hsub]
  have hf_m : m.factorial = prodRangeFast 1 m := (prodRangeFast_one_eq_factorial m).symm
  have hf_v : v.factorial = prodRangeFast 1 v := (prodRangeFast_one_eq_factorial v).symm
  have hlt_n : 69 * 200 ^ v * v.factorial * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m <
      100 * 77 ^ v * (r * m).choose m := by
    rw [← hf_m, ← hf_v, ← hch] at hint
    have : 100 * 77 ^ v * ((r * m).choose m * m.factorial) = 100 * 77 ^ v * (r * m).choose m * m.factorial := by ring
    rw [this] at hint
    exact Nat.lt_of_mul_lt_mul_right hint
  have hp_ch : (0 : ℚ) < ((r * m).choose m : ℚ) := by
    exact_mod_cast Nat.choose_pos (Nat.le_mul_of_pos_left m (by omega))
  have hp_d : (0 : ℚ) < 100 * (77 : ℚ) ^ v := by positivity
  unfold phiCF phiQ
  have hq : (69 : ℚ) * 200 ^ v * v.factorial * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m <
      100 * 77 ^ v * ((r * m).choose m : ℚ) := by exact_mod_cast hlt_n
  have heq : (69 * (200 : ℚ) ^ v * v.factorial / (100 * (77 : ℚ) ^ v)) * (r * m : ℚ) * (2 * r * m + 1 : ℚ) ^ (v - 2) *
      ((r : ℚ) ^ m / ((r * m).choose m : ℚ)) =
      ((69 : ℚ) * 200 ^ v * v.factorial * (r * m) * (2 * r * m + 1) ^ (v - 2) * r ^ m) /
      (100 * 77 ^ v * ((r * m).choose m : ℚ)) := by ring
  rw [heq]; exact (div_lt_one (mul_pos hp_d hp_ch)).mpr hq

/-! ### 6. Headline Density & Majority Corollaries (`v ≥ 57`, `v ≥ 58`, `v ≥ 59`) -/

/-- **Quadratic-Quarter Universal Disproof (`e ≥ ⌈v²/4⌉`, ALL `v ≥ 57`)** — ZERO 2-percolation, ZERO min-degree! -/
theorem not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4 {v : ℕ} (hv : 57 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * v ≤ 4 * H.edgeFinset.card) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let M : ℕ → ℕ := fun u => (u * u + 3) / 4
  have hm_ge : M v ≤ m := by dsimp [M]; omega
  have hm_pos : 1 ≤ m := by
    have hv2 : 57 * 57 ≤ v * v := Nat.mul_le_mul hv hv
    have : 813 ≤ M v := by dsimp [M]; omega
    omega
  have hp6_813 : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * 813 + j) / (6 * 813 + j)) ≤ 41 / 100 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp6_841 : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * 841 + j) / (6 * 841 + j)) ≤ 41 / 100 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 6) (by decide : 813 ≤ 841)).trans hp6_813
  have hphi_lt : phiQ (schroderT v : ℚ) v m 6 < 1 := by
    by_cases hv57 : v = 57
    · subst hv57
      have hm813 : 813 ≤ m := by dsimp [M] at hm_ge; omega
      have h0 : phiQ (schroderT 57 : ℚ) 57 813 6 < 1 := by
        have hc := cert_v57_m813_r6
        rw [← t_57_eq] at hc
        refine phiQ_lt_one_of_int (by decide) (by decide) ?_
        rw [show (6 - 1 : ℕ) = 5 by decide, show (57 - 2 : ℕ) = 55 by decide]
        exact hc
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by decide) (by decide) hm813
        (hp6_813.trans (by norm_num))).trans_lt h0
    · have hv58 : 58 ≤ v := by omega
      have hcf : phiCF v (M v) 6 < 1 :=
        phiCF_lt_one_ge (v₀ := 58) (r := 6) (M := M) (pcap := 41 / 100)
          (by decide) (by decide) (by norm_num) (by norm_num)
          hp6_841
          (fun u hu => Nat.div_le_div_right (by nlinarith))
          (fun u hu => by
            dsimp [M]
            have hadd : (u + 1) * (u + 1) + 3 = (u * u + 3) + (2 * u + 1) := by ring
            rw [hadd]
            generalize u * u + 3 = a
            omega)
          (fun u hu => by
            dsimp [M]
            have hA : ((u + 1) * (u + 1) + 3) / 4 * 4 ≤ (u + 1) * (u + 1) + 3 := Nat.div_mul_le_self _ 4
            have hB : u * u ≤ (u * u + 3) / 4 * 4 := by omega
            have hC : ((u + 1) * (u + 1) + 3) * u ≤ u * u * (u + 3) := by nlinarith
            refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
            calc 4 * (((u + 1) * (u + 1) + 3) / 4 * u)
                = ((u + 1) * (u + 1) + 3) / 4 * 4 * u := by ring
              _ ≤ ((u + 1) * (u + 1) + 3) * u := Nat.mul_le_mul_right u hA
              _ ≤ u * u * (u + 3) := hC
              _ ≤ ((u * u + 3) / 4 * 4) * (u + 3) := Nat.mul_le_mul_right _ hB
              _ = 4 * ((u * u + 3) / 4 * (u + 3)) := by ring)
          (fun u hu => by
            have hle : M (u + 1) * 4 ≤ (u + 1) * (u + 1) + 3 := by dsimp [M]; omega
            have hq : (M (u + 1) : ℚ) * 4 ≤ (u + 1 : ℚ) ^ 2 + 3 := by exact_mod_cast (by nlinarith : M (u + 1) * 4 ≤ (u + 1) ^ 2 + 3)
            have huq : (58 : ℚ) ≤ u := by exact_mod_cast hu
            push_cast; nlinarith only [hq, huq])
          (by norm_num) (by norm_num) (by norm_num)
          (by
            change phiCF 58 841 6 < 1
            refine phiCF_lt_one_of_int (by decide) ?_
            rw [show (6 - 1 : ℕ) = 5 by decide, show (58 - 2 : ℕ) = 56 by decide]
            exact cert_cf_v58_m841_r6)
          v hv58
      have h4m : 4 * (v - 1) ≤ M v := by
        cases v with | zero => omega | succ w =>
          simp only [Nat.add_sub_cancel]
          have : 4 * (4 * w) ≤ (w + 1) * (w + 1) + 3 := by nlinarith
          dsimp [M]; omega
      have hpm : (∏ j ∈ Finset.Ico (1 : ℕ) 6, ((6 - 1 : ℚ) * M v + j) / (6 * M v + j)) ≤ 1 / 2 :=
        (prob_step_ratio_antitone (by decide : 2 ≤ 6) (by have : 58 * 58 ≤ v * v := Nat.mul_le_mul hv58 hv58; dsimp [M]; omega : 841 ≤ M v)).trans
          (hp6_841.trans (by norm_num))
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by omega) h4m hm_ge hpm).trans_lt
        ((phiQ_of_schroderT_le (by omega)).trans_lt hcf)
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos
    (treeQuotient_bound_of_phiQ_lt_one (by decide) hphi_lt)

theorem fc_not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4 {v : ℕ} (hv : 57 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * v ≤ 4 * H.edgeFinset.card) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_edges_ge_v_sq_div_4 hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by have : 57 * 57 ≤ v * v := Nat.mul_le_mul hv hv; omega)).mpr h)

/-- **Density-`1/2` Universal Disproof (`e ≥ ⌈C(v,2)/2⌉`, ALL `v ≥ 58`)** — ZERO 2-percolation, ZERO min-degree! -/
theorem not_hasBalancedRainbowProperty_of_density_half {v : ℕ} (hv : 58 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 4 * H.edgeFinset.card) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let M : ℕ → ℕ := fun u => (u * (u - 1) + 3) / 4
  have hm_ge : M v ≤ m := by dsimp [M]; omega
  have hm_pos : 1 ≤ m := by
    have hv2 : 58 * 57 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega)
    have : 827 ≤ M v := by dsimp [M]; omega
    omega
  have hp7_827 : (∏ j ∈ Finset.Ico (1 : ℕ) 7, ((7 - 1 : ℚ) * 827 + j) / (7 * 827 + j)) ≤ 40 / 100 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp7_856 : (∏ j ∈ Finset.Ico (1 : ℕ) 7, ((7 - 1 : ℚ) * 856 + j) / (7 * 856 + j)) ≤ 40 / 100 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 7) (by decide : 827 ≤ 856)).trans hp7_827
  have hphi_lt : phiQ (schroderT v : ℚ) v m 7 < 1 := by
    by_cases hv58 : v = 58
    · subst hv58
      have hm827 : 827 ≤ m := by dsimp [M] at hm_ge; omega
      have h0 : phiQ (schroderT 58 : ℚ) 58 827 7 < 1 := by
        have hc := cert_v58_m827_r7
        rw [← t_58_eq] at hc
        refine phiQ_lt_one_of_int (by decide) (by decide) ?_
        rw [show (7 - 1 : ℕ) = 6 by decide, show (58 - 2 : ℕ) = 56 by decide]
        exact hc
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by decide) (by decide) hm827
        (hp7_827.trans (by norm_num))).trans_lt h0
    · have hv59 : 59 ≤ v := by omega
      have hcf : phiCF v (M v) 7 < 1 :=
        phiCF_lt_one_ge (v₀ := 59) (r := 7) (M := M) (pcap := 40 / 100)
          (by decide) (by decide) (by norm_num) (by norm_num)
          hp7_856
          (fun u hu => Nat.div_le_div_right (by cases u with | zero => omega | succ w => simp only [Nat.add_sub_cancel]; nlinarith))
          (fun u hu => by
            dsimp [M]; cases u with | zero => omega | succ w =>
              simp only [Nat.add_sub_cancel]
              have hadd : (w + 2) * (w + 1) + 3 = ((w + 1) * w + 3) + (2 * w + 2) := by ring
              rw [hadd]
              generalize (w + 1) * w + 3 = a
              omega)
          (fun u hu => by
            dsimp [M]; cases u with | zero => omega | succ w =>
              simp only [Nat.add_sub_cancel]
              have hA : ((w + 2) * (w + 1) + 3) / 4 * 4 ≤ (w + 2) * (w + 1) + 3 := Nat.div_mul_le_self _ 4
              have hB : (w + 1) * w ≤ ((w + 1) * w + 3) / 4 * 4 := by omega
              have hC : ((w + 2) * (w + 1) + 3) * (w + 1) ≤ (w + 1) * w * (w + 4) := by nlinarith
              refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
              calc 4 * (((w + 2) * (w + 1) + 3) / 4 * (w + 1))
                  = ((w + 2) * (w + 1) + 3) / 4 * 4 * (w + 1) := by ring
                _ ≤ ((w + 2) * (w + 1) + 3) * (w + 1) := Nat.mul_le_mul_right _ hA
                _ ≤ (w + 1) * w * (w + 4) := hC
                _ ≤ (((w + 1) * w + 3) / 4 * 4) * (w + 4) := Nat.mul_le_mul_right _ hB
                _ = 4 * (((w + 1) * w + 3) / 4 * (w + 4)) := by ring)
          (fun u hu => by
            have hle : M (u + 1) * 4 ≤ (u + 1) * u + 3 := by dsimp [M]; omega
            have hq : (M (u + 1) : ℚ) * 4 ≤ (u + 1 : ℚ) * u + 3 := by exact_mod_cast hle
            have huq : (59 : ℚ) ≤ u := by exact_mod_cast hu
            push_cast; nlinarith only [hq, huq])
          (by norm_num) (by norm_num) (by norm_num)
          (by
            change phiCF 59 856 7 < 1
            refine phiCF_lt_one_of_int (by decide) ?_
            rw [show (7 - 1 : ℕ) = 6 by decide, show (59 - 2 : ℕ) = 57 by decide]
            exact cert_cf_v59_m856_r7)
          v hv59
      have h4m : 4 * (v - 1) ≤ M v := by
        cases v with | zero => omega | succ w =>
          simp only [Nat.add_sub_cancel]
          have : 4 * (4 * w) ≤ (w + 1) * w + 3 := by nlinarith
          dsimp [M]; omega
      have hpm : (∏ j ∈ Finset.Ico (1 : ℕ) 7, ((7 - 1 : ℚ) * M v + j) / (7 * M v + j)) ≤ 1 / 2 :=
        (prob_step_ratio_antitone (by decide : 2 ≤ 7) (by have : 59 * 58 ≤ v * (v - 1) := Nat.mul_le_mul hv59 (by omega); dsimp [M]; omega : 856 ≤ M v)).trans
          (hp7_856.trans (by norm_num))
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by omega) h4m hm_ge hpm).trans_lt
        ((phiQ_of_schroderT_le (by omega)).trans_lt hcf)
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos
    (treeQuotient_bound_of_phiQ_lt_one (by decide) hphi_lt)

theorem fc_not_hasBalancedRainbowProperty_of_density_half {v : ℕ} (hv : 58 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : v * (v - 1) ≤ 4 * H.edgeFinset.card) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_density_half hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by have : 58 * 57 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega); omega)).mpr h)

/-- **Majority-Edges Universal Disproof (`e ≥ ⌊C(v,2)/2⌋`, ALL `v ≥ 59`)** — strictly `>50%` of labeled graphs! -/
theorem not_hasBalancedRainbowProperty_of_majority_edges_ge_59 {v : ℕ} (hv : 59 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : (v * (v - 1) / 2) / 2 ≤ H.edgeFinset.card) :
    ¬ HasBalancedRainbowProperty H := by
  set m := H.edgeFinset.card with hm_def
  let M : ℕ → ℕ := fun u => u * (u - 1) / 4
  have hm_ge : M v ≤ m := by dsimp [M]; omega
  have hm_pos : 1 ≤ m := by
    have hv2 : 59 * 58 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega)
    have : 855 ≤ M v := by dsimp [M]; omega
    omega
  have hp8_855 : (∏ j ∈ Finset.Ico (1 : ℕ) 8, ((8 - 1 : ℚ) * 855 + j) / (8 * 855 + j)) ≤ 40 / 100 := by
    norm_num [Finset.prod_Ico_succ_top]
  have hp8_885 : (∏ j ∈ Finset.Ico (1 : ℕ) 8, ((8 - 1 : ℚ) * 885 + j) / (8 * 885 + j)) ≤ 40 / 100 :=
    (prob_step_ratio_antitone (by decide : 2 ≤ 8) (by decide : 855 ≤ 885)).trans hp8_855
  have hphi_lt : phiQ (schroderT v : ℚ) v m 8 < 1 := by
    by_cases hv59 : v = 59
    · subst hv59
      have hm855 : 855 ≤ m := by dsimp [M] at hm_ge; omega
      have h0 : phiQ (schroderT 59 : ℚ) 59 855 8 < 1 := by
        have hc := cert_v59_m855_r8
        rw [← t_59_eq] at hc
        refine phiQ_lt_one_of_int (by decide) (by decide) ?_
        rw [show (8 - 1 : ℕ) = 7 by decide, show (59 - 2 : ℕ) = 57 by decide]
        exact hc
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by decide) (by decide) hm855
        (hp8_855.trans (by norm_num))).trans_lt h0
    · have hv60 : 60 ≤ v := by omega
      have hcf : phiCF v (M v) 8 < 1 :=
        phiCF_lt_one_ge (v₀ := 60) (r := 8) (M := M) (pcap := 40 / 100)
          (by decide) (by decide) (by norm_num) (by norm_num)
          hp8_885
          (fun u hu => Nat.div_le_div_right (by cases u with | zero => omega | succ w => simp only [Nat.add_sub_cancel]; nlinarith))
          (fun u hu => by
            dsimp [M]; cases u with | zero => omega | succ w =>
              simp only [Nat.add_sub_cancel]
              have hadd : (w + 2) * (w + 1) = (w + 1) * w + (2 * w + 2) := by ring
              rw [hadd]
              generalize (w + 1) * w = a
              omega)
          (fun u hu => by
            dsimp [M]; cases u with | zero => omega | succ w =>
              simp only [Nat.add_sub_cancel]
              have hA : ((w + 2) * (w + 1)) / 4 * 4 ≤ (w + 2) * (w + 1) := Nat.div_mul_le_self _ 4
              have hB : (w + 1) * w ≤ ((w + 1) * w) / 4 * 4 + 3 := by omega
              have hC : (w + 2) * (w + 1) * (w + 1) + 3 * (w + 4) ≤ (w + 1) * w * (w + 4) := by nlinarith
              refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 4)
              calc 4 * (((w + 2) * (w + 1)) / 4 * (w + 1))
                  = ((w + 2) * (w + 1)) / 4 * 4 * (w + 1) := by ring
                _ ≤ (w + 2) * (w + 1) * (w + 1) := Nat.mul_le_mul_right _ hA
                _ ≤ (((w + 1) * w) / 4 * 4) * (w + 4) := by
                    have := Nat.mul_le_mul_right (w + 4) hB
                    nlinarith only [hC, this]
                _ = 4 * (((w + 1) * w) / 4 * (w + 4)) := by ring)
          (fun u hu => by
            have hle : M (u + 1) * 4 ≤ (u + 1) * u := by dsimp [M]; omega
            have hq : (M (u + 1) : ℚ) * 4 ≤ (u + 1 : ℚ) * u := by exact_mod_cast hle
            have huq : (60 : ℚ) ≤ u := by exact_mod_cast hu
            push_cast; nlinarith only [hq, huq])
          (by norm_num) (by norm_num) (by norm_num)
          (by
            change phiCF 60 885 8 < 1
            refine phiCF_lt_one_of_int (by decide) ?_
            rw [show (8 - 1 : ℕ) = 7 by decide, show (60 - 2 : ℕ) = 58 by decide]
            exact cert_cf_v60_m885_r8)
          v hv60
      have h4m : 4 * (v - 1) ≤ M v := by
        cases v with | zero => omega | succ w =>
          simp only [Nat.add_sub_cancel]
          have : 4 * (4 * w) ≤ (w + 1) * w := by nlinarith
          dsimp [M]; omega
      have hpm : (∏ j ∈ Finset.Ico (1 : ℕ) 8, ((8 - 1 : ℚ) * M v + j) / (8 * M v + j)) ≤ 1 / 2 :=
        (prob_step_ratio_antitone (by decide : 2 ≤ 8) (by have : 60 * 59 ≤ v * (v - 1) := Nat.mul_le_mul hv60 (by omega); dsimp [M]; omega : 885 ≤ M v)).trans
          (hp8_885.trans (by norm_num))
      exact (phiQ_antitone_m (Nat.cast_nonneg _) (by decide) (by omega) h4m hm_ge hpm).trans_lt
        ((phiQ_of_schroderT_le (by omega)).trans_lt hcf)
  exact not_hasBalancedRainbowProperty_of_treeQuotient_bound (by decide) (by omega) H hm_def.symm hm_pos
    (treeQuotient_bound_of_phiQ_lt_one (by decide) hphi_lt)

theorem fc_not_hasBalancedRainbowProperty_of_majority_edges_ge_59 {v : ℕ} (hv : 59 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hE : (v * (v - 1) / 2) / 2 ≤ H.edgeFinset.card) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  not_hasBalancedRainbowProperty_of_majority_edges_ge_59 hv H hE
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H (by have : 59 * 58 ≤ v * (v - 1) := Nat.mul_le_mul hv (by omega); omega)).mpr h)

open scoped Classical in
/-- **Strictly `>50%` of ALL Labeled Graphs Fail Erdős #811 for EVERY `v ≥ 59`!** -/
theorem card_failed_labeled_graphs_gt_half {v : ℕ} (hv : 59 ≤ v) :
    Fintype.card (SimpleGraph (Fin v)) <
    2 * (Finset.univ.filter (fun H : SimpleGraph (Fin v) => ¬ HasBalancedRainbowProperty H)).card := by
  let E : ℕ := v * (v - 1) / 2
  let Bad := Finset.univ.filter (fun H : SimpleGraph (Fin v) => ¬ HasBalancedRainbowProperty H)
  let Good := Finset.univ \ Bad
  -- Total edges of `K_v`
  have htop_card : (⊤ : SimpleGraph (Fin v)).edgeFinset.card = E := by
    have hh := (⊤ : SimpleGraph (Fin v)).sum_degrees_eq_twice_card_edges
    have hdg : ∀ u : Fin v, (⊤ : SimpleGraph (Fin v)).degree u = v - 1 := fun u => by
      rw [SimpleGraph.degree, show (⊤ : SimpleGraph (Fin v)).neighborFinset u = Finset.univ.erase u by ext w; simp,
          Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
    simp_rw [hdg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
    exact (Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by linarith [hh])).symm
  -- Complement involution `H ↦ Hᶜ` satisfies `|E(H)| + |E(Hᶜ)| = E`.
  have hcompl_card : ∀ H : SimpleGraph (Fin v), H.edgeFinset.card + Hᶜ.edgeFinset.card = E := fun H => by
    have hdisj : Disjoint H.edgeFinset Hᶜ.edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      have h1' := SimpleGraph.mem_edgeFinset.mp h1
      have h2' := SimpleGraph.mem_edgeFinset.mp h2
      cases e using Sym2.ind with
      | _ a b => exact h2'.2 h1'
    have hun : H.edgeFinset ∪ Hᶜ.edgeFinset = (⊤ : SimpleGraph (Fin v)).edgeFinset := by
      ext e; cases e using Sym2.ind with
      | _ a b =>
        simp only [mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.top_adj, SimpleGraph.compl_adj]
        by_cases h : H.Adj a b
        · simp [h, H.ne_of_adj h]
        · simp [h]
    rw [← Finset.card_union_of_disjoint hdisj, hun, htop_card]
  -- Every graph in `Good` has `< E / 2` edges, so `Hᶜ` has `> E / 2` edges, hence `Hᶜ ∈ Bad`.
  have hmap_bad : ∀ H ∈ Good, Hᶜ ∈ Bad := fun H hH => by
    have hnot : ¬ (E / 2 ≤ H.edgeFinset.card) := fun hge =>
      (mem_sdiff.mp hH).2 (mem_filter.mpr ⟨mem_univ _,
        by convert not_hasBalancedRainbowProperty_of_majority_edges_ge_59 hv H hge⟩)
    have hge_c : E / 2 ≤ Hᶜ.edgeFinset.card := by
      have := hcompl_card H; omega
    exact mem_filter.mpr ⟨mem_univ _,
      by convert not_hasBalancedRainbowProperty_of_majority_edges_ge_59 hv Hᶜ hge_c⟩
  -- Moreover, there exists a graph `W` with `|E(W)| = E / 2`, so `W ∈ Bad` and `W ≠ Hᶜ` for all `H ∈ Good`!
  rcases Finset.exists_subset_card_eq (s := (⊤ : SimpleGraph (Fin v)).edgeFinset)
      (by rw [htop_card]; exact Nat.div_le_self E 2 : E / 2 ≤ (⊤ : SimpleGraph (Fin v)).edgeFinset.card)
    with ⟨Es, hEs_sub, hEs_card⟩
  let W : SimpleGraph (Fin v) := SimpleGraph.fromEdgeSet (Es : Set (Sym2 (Fin v)))
  have hW_edges : W.edgeFinset = Es := by
    ext e; simp only [W, SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro he
      refine ⟨he, fun hd => ?_⟩
      have ht := SimpleGraph.mem_edgeFinset.mp (hEs_sub he)
      exact (⊤ : SimpleGraph (Fin v)).not_isDiag_of_mem_edgeSet ht hd
  have hW_bad : W ∈ Bad :=
    mem_filter.mpr ⟨mem_univ _,
      by convert not_hasBalancedRainbowProperty_of_majority_edges_ge_59 hv W
           (by
             have hwe : (@SimpleGraph.edgeFinset (Fin v) W W.fintypeEdgeSet).card = Es.card :=
               congrArg Finset.card (Finset.ext fun e => by
                 simp only [SimpleGraph.mem_edgeFinset]
                 have := Finset.ext_iff.mp hW_edges e
                 simpa only [SimpleGraph.mem_edgeFinset] using this)
             rw [hwe, hEs_card])⟩
  have hW_not_img : W ∉ Good.image (fun H : SimpleGraph (Fin v) => Hᶜ) := fun hmem => by
    rcases mem_image.mp hmem with ⟨H, hH, hHc⟩
    have hnot : ¬ (E / 2 ≤ H.edgeFinset.card) := fun hge =>
      (mem_sdiff.mp hH).2 (mem_filter.mpr ⟨mem_univ _,
        by convert not_hasBalancedRainbowProperty_of_majority_edges_ge_59 hv H hge⟩)
    have h1 := hcompl_card H
    have hW_eq : Hᶜ.edgeFinset.card = W.edgeFinset.card :=
      congrArg Finset.card (by ext e; simp only [SimpleGraph.mem_edgeFinset, hHc])
    rw [hW_eq, hW_edges, hEs_card] at h1
    omega
  have hgood_lt_bad : Good.card < Bad.card := by
    have hsub : insert W (Good.image (fun H : SimpleGraph (Fin v) => Hᶜ)) ⊆ Bad :=
      Finset.insert_subset hW_bad (fun x hx => by
        rcases mem_image.mp hx with ⟨H, hH, rfl⟩; exact hmap_bad H hH)
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hW_not_img,
        Finset.card_image_of_injective _ (fun _ _ h => by simpa using congrArg Compl.compl h)] at hc
    omega
  have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Bad)
  rw [Finset.card_univ] at hsd
  change Good.card + Bad.card = Fintype.card (SimpleGraph (Fin v)) at hsd
  change Fintype.card (SimpleGraph (Fin v)) < 2 * Bad.card
  omega

end Erdos811.TreeQuotientLaw
