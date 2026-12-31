import Erdos811.Core
import Erdos811.CkUniform
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.SlackTwoZeroDensityBarriers

/-!
# Repair-Edge Existence Separation on `Latin(ℤ₂ᵈ, k)` (`RepairEdgeSeparation.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Proves exact `m₀` vs `m₀⁺` witness separation on the characteristic-2 balanced
colorings `latinZ2dColoring d k` (`m = 2^d`, `n = 2^d * (2^d * k) + 1`):

1. **`latinZ2d_hasRainbow_cycle_sub_two` (`∀ d ≥ 3, ∀ k ≥ 1`):**
   Although `C_{2^d - 2}` has **ZERO non-repair (bulk) rainbow copies** and **ZERO
   positive rainbow density** at `m = 2^d` (`SlackTwoZeroDensityBarriers`), every
   `latinZ2dColoring d k` contains an explicit **1-repair-edge** rainbow copy of
   `graphCycle (2 ^ d - 2)`.
2. **`latinZ2d_cycle_zero_density_yet_exists` (`∀ d ≥ 3`):**
   Combines zero positive rainbow density with universal existence in `latinZ2dColoring`.
3. **`latinZ2d_hasRainbow_domino` (`∀ k ≥ 1`):**
   Explicit 1-repair-edge rainbow copy of `graphDomino` inside `latinZ2dColoring 3 k`.
4. **`latinZ2d_domino_m8_zero_density_yet_exists`:**
   Combines `SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Domino_m8`
   with universal existence of a 1-repair-edge rainbow `Domino` in `latinZ2dColoring 3 k`.
-/

namespace Erdos811.RepairEdgeSeparation

open Finset Erdos811 Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.SlackTwoZeroDensityBarriers
open scoped BigOperators

/-! ### 1. Transport Helper from `Z2Vert d k` to `latinZ2dColoring d k` -/

private lemma hasRainbow_latinZ2d_of_raw {d k v : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (H : SimpleGraph (Fin v)) (g : Fin v → Z2Vert d k)
    (hinj : Function.Injective g)
    (hrain : ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
      z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) :
    HasRainbow (latinZ2dColoring d k hd hk) H := by
  let eV : Z2Vert d k ≃ Fin (2 ^ d * (2 ^ d * k) + 1) :=
    Fintype.equivFinOfCardEq (card_Z2Vert d k)
  let eC : Z2Vec d ≃ Fin (2 ^ d) :=
    Fintype.equivFinOfCardEq (card_Z2Vec d)
  refine ⟨⟨fun i => eV (g i), eV.injective.comp hinj⟩, ?_⟩
  intro u₁ v₁ u₂ v₂ h1 h2 hc
  have hc' : eC (z2Col (g u₁) (g v₁)) = eC (z2Col (g u₂) (g v₂)) := by
    change eC (z2Col (eV.symm (eV (g u₁))) (eV.symm (eV (g v₁)))) =
           eC (z2Col (eV.symm (eV (g u₂))) (eV.symm (eV (g v₂)))) at hc
    simpa only [Equiv.symm_apply_apply] using hc
  exact hrain u₁ v₁ u₂ v₂ h1 h2 (eC.injective hc')

/-! ### 2. Explicit 1-Repair-Edge Rainbow `C_{2^d - 2}` in `Latin(ℤ₂ᵈ, k)` (`∀ d ≥ 3, k ≥ 1`) -/

private def basisVec (d j : ℕ) : Z2Vec d :=
  fun i => if i.val = j then 1 else 0

private lemma basisVec_ne_zero {d j : ℕ} (hj : j < d) : basisVec d j ≠ 0 := by
  intro h
  have := congrFun h ⟨j, hj⟩
  simp [basisVec] at this

private lemma basisVec_ne_of_ne {d j₁ j₂ : ℕ} (h1 : j₁ < d) (hne : j₁ ≠ j₂) :
    basisVec d j₁ ≠ basisVec d j₂ := by
  intro h
  have := congrFun h ⟨j₁, h1⟩
  simp [basisVec, hne] at this

private lemma z2_sum_prefix_step {d L : ℕ} (seq : Fin L → Z2Vec d) (a₀ : Z2Vec d) :
    (∀ r : ℕ, (hr : r < L) →
      (a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < r + 1), seq i) =
      (a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < r), seq i) + seq ⟨r, hr⟩) ∧
    (a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < 0), seq i) = a₀ ∧
    (a₀ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < L), seq i) =
      a₀ + ∑ i : Fin L, seq i := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    have hsplit : Finset.univ.filter (fun i : Fin L => i.val < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin L => i.val < r)) := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨r, hr⟩ : Fin L) ∉ Finset.univ.filter (fun i : Fin L => i.val < r) := by
      simp
    rw [hsplit, Finset.sum_insert hnot]
    abel
  · simp
  · congr 1
    have : Finset.univ.filter (fun i : Fin L => i.val < L) = Finset.univ := by
      ext i; simp
    rw [this]

/-- **Constructive 1-Repair-Edge Rainbow `C_{2^d - 2}` in `Latin(ℤ₂ᵈ, k)` (`∀ d ≥ 3, ∀ k ≥ 1`).** -/
theorem latinZ2d_hasRainbow_cycle_sub_two {d k : ℕ} (hd : 3 ≤ d) (hk : 1 ≤ k) :
    HasRainbow (latinZ2dColoring d k (by omega) hk) (graphCycle (2 ^ d - 2)) := by
  classical
  have hpow : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  set M := 2 ^ d with hM_def
  set L := M - 3 with hL_def
  set K := M - 2 with hK_def
  have hLK : L + 1 = K := by omega
  have hL_ge : 5 ≤ L := by omega
  -- Define a₁ = e₀, c₁ = e₁, c₂ = e₀ + e₁ (all distinct and nonzero)
  let a₁ : Z2Vec d := basisVec d 0
  let c₁ : Z2Vec d := basisVec d 1
  let c₂ : Z2Vec d := a₁ + c₁
  have ha1_ne0 : a₁ ≠ 0 := basisVec_ne_zero (by omega)
  have hc1_ne0 : c₁ ≠ 0 := basisVec_ne_zero (by omega)
  have ha1_ne_c1 : a₁ ≠ c₁ := basisVec_ne_of_ne (by omega) (by decide)
  have hc2_ne0 : c₂ ≠ 0 := by
    intro h; exact ha1_ne_c1 (z2_eq_of_add_eq_zero h)
  have hc2_ne_c1 : c₂ ≠ c₁ := by
    intro h
    have : a₁ + c₁ = 0 + c₁ := by simpa [c₂] using h
    exact ha1_ne0 (add_right_cancel this)
  let T : Finset (Z2Vec d) := {0, c₁, c₂}
  have hT_card : T.card = 3 := by
    have h01 : (0 : Z2Vec d) ≠ c₁ := hc1_ne0.symm
    have h02 : (0 : Z2Vec d) ≠ c₂ := hc2_ne0.symm
    have h12 : c₁ ≠ c₂ := hc2_ne_c1.symm
    simp only [T]
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
        Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  let S : Finset (Z2Vec d) := Finset.univ \ T
  have hS_card : S.card = L := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
    rw [hT_card, Finset.card_univ, card_Z2Vec d] at h
    exact Nat.eq_sub_of_add_eq h
  have hS_sum : ∑ x ∈ S, x = a₁ := by
    have hunion : S ∪ T = Finset.univ := Finset.sdiff_union_of_subset (Finset.subset_univ T)
    have hdisj : Disjoint S T := Finset.sdiff_disjoint
    have hall : (∑ x ∈ S, x) + (∑ x ∈ T, x) = 0 := by
      rw [← Finset.sum_union hdisj, hunion, z2_sum_univ_eq_zero (by omega)]
    have hT_sum : ∑ x ∈ T, x = a₁ := by
      simp only [T]
      rw [Finset.sum_insert (by simp [hc1_ne0.symm, hc2_ne0.symm]),
          Finset.sum_insert (by simp [hc2_ne_c1.symm]),
          Finset.sum_singleton, zero_add]
      dsimp [c₂]
      rw [add_comm c₁ (a₁ + c₁), add_assoc, z2_add_self, add_zero]
    rw [hT_sum] at hall
    exact z2_eq_of_add_eq_zero hall
  -- Enumerate S by eS : Fin L ≃ S and nonzero r-coords by eR : Fin (M - 1) ≃ univ \ {0}
  let eS : Fin L ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hS_card])).symm
  let seq : Fin L → Z2Vec d := fun i => (eS i).1
  have hseq_inj : Function.Injective seq := fun i j hij =>
    eS.injective (Subtype.ext hij)
  have hseq_ne0 : ∀ i : Fin L, seq i ≠ 0 := fun i h =>
    (Finset.mem_sdiff.mp (eS i).2).2 (by change seq i ∈ T; rw [h]; simp [T])
  have hseq_sum : ∑ i : Fin L, seq i = a₁ := by
    calc ∑ i : Fin L, seq i = ∑ s : S, s.1 := Equiv.sum_comp eS (fun s : S => s.1)
      _ = ∑ x ∈ S, x := Finset.sum_coe_sort S id
      _ = a₁ := hS_sum
  let Rset : Finset (Z2Vec d) := Finset.univ \ {0}
  have hR_card : Rset.card = M - 1 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({0} : Finset (Z2Vec d)))
    rw [Finset.card_singleton, Finset.card_univ, card_Z2Vec d] at h
    exact Nat.eq_sub_of_add_eq h
  let eR : Fin (M - 1) ≃ Rset :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR_card])).symm
  let pref : ℕ → Z2Vec d := fun r =>
    a₁ + ∑ i ∈ Finset.univ.filter (fun i : Fin L => i.val < r), seq i
  have ⟨hpref_step', hpref_0', hpref_L'⟩ := z2_sum_prefix_step seq a₁
  have hpref_step : ∀ r : ℕ, (hr : r < L) → pref (r + 1) = pref r + seq ⟨r, hr⟩ := hpref_step'
  have hpref_0 : pref 0 = a₁ := hpref_0'
  have hpref_L : pref L = a₁ + ∑ i : Fin L, seq i := hpref_L'
  have hpref_end : pref L = 0 := by rw [hpref_L, hseq_sum, z2_add_self]
  let q0 : Fin k := ⟨0, hk⟩
  let rCoord : Fin K → Z2Vec d := fun j =>
    if j.val = 0 then 0
    else if hj : j.val < L then (eR ⟨j.val, by omega⟩).1
    else 0
  let g : Fin K → Z2Vert d k := fun j => some (pref j.val, q0, rCoord j)
  -- Helper: rCoord values on 1..L-1 are nonzero and pairwise distinct
  have hr_ne0 : ∀ j : Fin K, 0 < j.val → j.val < L → rCoord j ≠ 0 := by
    intro j hj1 hj2
    have h1 : j.val ≠ 0 := by omega
    simp only [rCoord, if_neg h1, dif_pos hj2]
    intro h0
    have := (Finset.mem_sdiff.mp (eR ⟨j.val, by omega⟩).2).2
    simp [h0] at this
  have hr_inj_mid : ∀ i j : Fin K, 0 < i.val → i.val < L → 0 < j.val → j.val < L →
      rCoord i = rCoord j → i = j := by
    intro i j hi1 hi2 hj1 hj2 heq
    have hni : i.val ≠ 0 := by omega
    have hnj : j.val ≠ 0 := by omega
    simp only [rCoord, if_neg hni, dif_pos hi2, if_neg hnj, dif_pos hj2] at heq
    have hsub := eR.injective (Subtype.ext heq)
    exact Fin.ext (by simpa using congrArg Fin.val hsub)
  -- Injectivity of g
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hpair : pref i.val = pref j.val ∧ rCoord i = rCoord j := by
      injection hij with h'
      exact ⟨(Prod.mk.inj h').1, (Prod.mk.inj (Prod.mk.inj h').2).2⟩
    rcases hpair with ⟨hp, hr⟩
    by_cases hi0 : i.val = 0
    · by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · by_cases hjL : j.val < L
        · exfalso
          have hri : rCoord i = 0 := by simp [rCoord, hi0]
          exact hr_ne0 j (by omega) hjL (hr.symm.trans hri)
        · exfalso
          have hj_eq : j.val = L := by omega
          rw [hi0, hpref_0, hj_eq, hpref_end] at hp
          exact ha1_ne0 hp
    · by_cases hiL : i.val < L
      · by_cases hj0 : j.val = 0
        · exfalso
          have hrj : rCoord j = 0 := by simp [rCoord, hj0]
          exact hr_ne0 i (by omega) hiL (hr.trans hrj)
        · by_cases hjL : j.val < L
          · exact hr_inj_mid i j (by omega) hiL (by omega) hjL hr
          · exfalso
            have hrj : rCoord j = 0 := by simp [rCoord, hj0, hjL]
            exact hr_ne0 i (by omega) hiL (hr.trans hrj)
      · have hi_eq : i.val = L := by omega
        by_cases hj0 : j.val = 0
        · exfalso
          rw [hi_eq, hpref_end, hj0, hpref_0] at hp
          exact ha1_ne0 hp.symm
        · by_cases hjL : j.val < L
          · exfalso
            have hri : rCoord i = 0 := by simp [rCoord, hi0, hiL]
            exact hr_ne0 j (by omega) hjL (hr.symm.trans hri)
          · have hj_eq : j.val = L := by omega
            exact Fin.ext (by omega)
  -- Compute exact edge color of every consecutive step (j, (j+1) mod K)
  have hcol_step : ∀ j : Fin K,
      z2Col (g j) (g ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩) =
        if hj : j.val < L then seq ⟨j.val, hj⟩ else 0 := by
    intro j
    by_cases hj : j.val < L
    · have hmod : (j.val + 1) % K = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      let j1 : Fin K := ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
      have hj1v : j1.val = j.val + 1 := hmod
      have hp1 : pref j1.val = pref j.val + seq ⟨j.val, hj⟩ := by
        rw [hj1v]; exact hpref_step j.val hj
      have hne_lbl : pref j.val ≠ pref j1.val := by
        intro heq
        rw [hp1] at heq
        have : seq ⟨j.val, hj⟩ = 0 := by
          have : pref j.val + seq ⟨j.val, hj⟩ = pref j.val + 0 := by simpa using heq.symm
          exact add_left_cancel this
        exact hseq_ne0 ⟨j.val, hj⟩ this
      have hne_r : rCoord j ≠ rCoord j1 := by
        by_cases hj0 : j.val = 0
        · have h1 : rCoord j = 0 := by simp [rCoord, hj0]
          have h2 : rCoord j1 ≠ 0 := hr_ne0 j1 (by omega) (by omega)
          rw [h1]; exact h2.symm
        · by_cases hj1L : j1.val < L
          · intro heq
            have hidx := hr_inj_mid j j1 (by omega) hj (by omega) hj1L heq
            have := congrArg Fin.val hidx; omega
          · have h1 : rCoord j ≠ 0 := hr_ne0 j (by omega) hj
            have h2 : rCoord j1 = 0 := by simp [rCoord, (show j1.val ≠ 0 by omega), hj1L]
            rw [h2]; exact h1
      change z2Col (some (pref j.val, q0, rCoord j)) (some (pref j1.val, q0, rCoord j1)) = _
      rw [dif_pos hj]
      simp only [z2Col, if_neg hne_lbl, hne_r, and_false, ↓reduceIte]
      rw [hp1, ← add_assoc, z2_add_self, zero_add]
    · have hj_eq : j.val = L := by omega
      have hmod : (j.val + 1) % K = 0 := by
        rw [hj_eq, hLK, Nat.mod_self]
      let j1 : Fin K := ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩
      have hjp : pref j.val = 0 := by rw [hj_eq, hpref_end]
      have hj1p : pref j1.val = a₁ := by dsimp [j1]; rw [hmod, hpref_0]
      have hjr : rCoord j = 0 := by simp [rCoord, (show j.val ≠ 0 by omega), hj]
      have hj1r : rCoord j1 = 0 := by simp [rCoord, j1, hmod]
      change z2Col (some (pref j.val, q0, rCoord j)) (some (pref j1.val, q0, rCoord j1)) = _
      rw [dif_neg hj, hjp, hj1p, hjr, hj1r]
      simp [z2Col, ha1_ne0.symm]
  -- Rainbow check across all edges of graphCycle K
  refine hasRainbow_latinZ2d_of_raw (by omega) hk (graphCycle K) g hg_inj ?_
  have hcol_adj : ∀ u v : Fin K, (graphCycle K).Adj u v →
      ∃ j : Fin K, s(u, v) = s(j, ⟨(j.val + 1) % K, Nat.mod_lt _ (by omega)⟩) := by
    intro u v ⟨_, hor⟩
    rcases hor with h | h
    · refine ⟨u, ?_⟩
      have hv : v = ⟨(u.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hv]
    · refine ⟨v, ?_⟩
      have hu : u = ⟨(v.val + 1) % K, Nat.mod_lt _ (by omega)⟩ := Fin.ext h.symm
      rw [hu, Sym2.eq_swap]
  intro u₁ v₁ u₂ v₂ h1 h2 hcol
  rcases hcol_adj u₁ v₁ h1 with ⟨j₁, hj₁⟩
  rcases hcol_adj u₂ v₂ h2 with ⟨j₂, hj₂⟩
  have heq_col : ∀ a b c' d' : Fin K, s(a, b) = s(c', d') →
      z2Col (g a) (g b) = z2Col (g c') (g d') := by
    intro a b c' d' hs
    rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact z2Col_symm _ _
  rw [hj₁, hj₂]
  have hc1 := hcol_step j₁
  have hc2 := hcol_step j₂
  have hmid : (if hj : j₁.val < L then seq ⟨j₁.val, hj⟩ else 0) =
      (if hj : j₂.val < L then seq ⟨j₂.val, hj⟩ else 0) := by
    rw [← hc1, ← hc2]
    exact (heq_col _ _ _ _ hj₁).symm.trans (hcol.trans (heq_col _ _ _ _ hj₂))
  by_cases h1L : j₁.val < L <;> by_cases h2L : j₂.val < L
  · rw [dif_pos h1L, dif_pos h2L] at hmid
    have hidx := hseq_inj hmid
    have : j₁ = j₂ := Fin.ext (by simpa using congrArg Fin.val hidx)
    rw [this]
  · rw [dif_pos h1L, dif_neg h2L] at hmid
    exact (hseq_ne0 ⟨j₁.val, h1L⟩ hmid).elim
  · rw [dif_neg h1L, dif_pos h2L] at hmid
    exact (hseq_ne0 ⟨j₂.val, h2L⟩ hmid.symm).elim
  · have : j₁ = j₂ := Fin.ext (by omega)
    rw [this]

/-- **Exact `m₀` vs `m₀⁺` Separation on `C_{2^d - 2}` (`∀ d ≥ 3`):**
At `m = 2^d = k + 2`, `C_{2^d - 2}` has **ZERO** positive rainbow density, yet EVERY
`latinZ2dColoring d k` (`k ≥ 1`) contains a rainbow `C_{2^d - 2}` (via 1 repair edge). -/
theorem latinZ2d_cycle_zero_density_yet_exists {d : ℕ} (hd : 3 ≤ d) :
    ¬ HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) (2 ^ d) ∧
    ∀ k : ℕ, (hk : 1 ≤ k) →
      HasRainbow (latinZ2dColoring d k (by omega) hk) (graphCycle (2 ^ d - 2)) :=
  ⟨not_hasPositiveRainbowDensityAt_cycle_slack2 hd,
   fun _ hk => latinZ2d_hasRainbow_cycle_sub_two hd hk⟩

/-! ### 3. Explicit 1-Repair-Edge Rainbow `Domino` in `Latin(ℤ₂³, k)` (`∀ k ≥ 1`) -/

private def toZ2Vec3 (n : ℕ) : Z2Vec 3 :=
  fun i => (n / 2 ^ i.val : ℕ)

/-- `graphDomino` has shared edge `(0, 1)` and 4-cycles `(0,1,2,3)` and `(0,1,5,4)`:
`[(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,1)]`.
Placing the unique repair edge on `(2, 3)` (`L=0,1`, `r=0,0`, color `0`):
- `(0,1)`: `6^4 = 2` (bulk)
- `(1,2)`: `4^0 = 4` (bulk, `r=1≠0`)
- `(2,3)`: repair (`0`)
- `(3,0)`: `1^6 = 7` (bulk, `r=0≠2`)
- `(0,4)`: `6^5 = 3` (bulk)
- `(4,5)`: `5^0 = 5` (bulk) — wait: use `(4,5) = 5^3 = 6`, `(5,1) = 3^4 = 7`! Let's use exact:
  `v₀=(4,2), v₁=(6,1), v₂=(0,0), v₃=(1,0), v₄=(5,3), v₅=(1,4)`:
  - `(0,1)`: `4^6 = 2`
  - `(1,2)`: `6^0 = 6` (`r=1≠0`)
  - `(2,3)`: repair (`0`)
  - `(3,0)`: `1^4 = 5` (`r=0≠2`)
  - `(0,4)`: `4^5 = 1`
  - `(4,5)`: `5^1 = 4`
  - `(5,1)`: `1^6 = 7`
  All 7 colors `{0, 1, 2, 4, 5, 6, 7}` pairwise distinct! -/
private def domLbl : Fin 6 → ℕ
  | ⟨0, _⟩ => 4
  | ⟨1, _⟩ => 6
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 1

private def domR : Fin 6 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 0
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 3
  | ⟨5, _⟩ => 4

private def dominoWitness (k : ℕ) (hk : 1 ≤ k) : Fin 6 → Z2Vert 3 k :=
  fun i => some (toZ2Vec3 (domLbl i), ⟨0, hk⟩, toZ2Vec3 (domR i))

/-- **Constructive 1-Repair-Edge Rainbow `Domino` in `Latin(ℤ₂³, k)` (`∀ k ≥ 1`).** -/
theorem latinZ2d_hasRainbow_domino {k : ℕ} (hk : 1 ≤ k) :
    HasRainbow (latinZ2dColoring 3 k (by omega) hk) graphDomino := by
  have hcol_eq : ∀ u v : Fin 6,
      z2Col (dominoWitness k hk u) (dominoWitness k hk v) =
      if toZ2Vec3 (domLbl u) = toZ2Vec3 (domLbl v) then
        if toZ2Vec3 (domLbl u) = 0 then toZ2Vec3 (domR u) + toZ2Vec3 (domR v) else 0
      else if (toZ2Vec3 (domLbl u) = 0 ∨ toZ2Vec3 (domLbl v) = 0) ∧
              toZ2Vec3 (domR u) = toZ2Vec3 (domR v) then 0
      else toZ2Vec3 (domLbl u) + toZ2Vec3 (domLbl v) := by
    intro u v
    simp only [dominoWitness, z2Col, and_true, true_and]
  have hinj_aux : ∀ u v : Fin 6,
      toZ2Vec3 (domLbl u) = toZ2Vec3 (domLbl v) →
      toZ2Vec3 (domR u) = toZ2Vec3 (domR v) → u = v := by
    decide
  have hinj : Function.Injective (dominoWitness k hk) := by
    intro u v h
    have hp : toZ2Vec3 (domLbl u) = toZ2Vec3 (domLbl v) ∧
              toZ2Vec3 (domR u) = toZ2Vec3 (domR v) := by
      injection h with h'
      exact ⟨(Prod.mk.inj h').1, (Prod.mk.inj (Prod.mk.inj h').2).2⟩
    exact hinj_aux u v hp.1 hp.2
  refine hasRainbow_latinZ2d_of_raw (by omega) hk graphDomino (dominoWitness k hk) hinj ?_
  intro u₁ v₁ u₂ v₂ h1 h2 hc
  rw [hcol_eq u₁ v₁, hcol_eq u₂ v₂] at hc
  revert u₁ v₁ u₂ v₂ h1 h2 hc
  decide

/-- **Exact `m₀` vs `m₀⁺` Separation on `Domino` at `m = 8`:**
`Domino` has **ZERO** positive rainbow density at `m = 8` (`SlackOneZeroDensityBarriers`),
yet every `latinZ2dColoring 3 k` (`k ≥ 1`) contains a rainbow `Domino` (via 1 repair edge). -/
theorem latinZ2d_domino_m8_zero_density_yet_exists :
    ¬ HasPositiveRainbowDensityAt graphDomino 8 ∧
    ∀ k : ℕ, (hk : 1 ≤ k) →
      HasRainbow (latinZ2dColoring 3 k (by omega) hk) graphDomino :=
  ⟨not_hasPositiveRainbowDensityAt_Domino_m8,
   fun _ hk => latinZ2d_hasRainbow_domino hk⟩

end Erdos811.RepairEdgeSeparation
