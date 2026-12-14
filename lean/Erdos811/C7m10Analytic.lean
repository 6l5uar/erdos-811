import Erdos811.CkUniform
import Erdos811.C7m10Covers
import Mathlib.Tactic

namespace Erdos811.C7m10

/-!
# C7 at m = 10: Analytic & Vertex-Cover Reductions

Proves the pure-combinatorial components of Step 1B matching `verify_c7_m10_exact.py`:
1. Color-permutation equivariance `BalancedColoring.mapColors` & `hasRainbow_mapColors`.
2. Universal-color 4-path bound (`universal_color_4paths_le`): at most `288 * t^3`
   injective rainbow 4-paths between fixed `(u, v)` use any single color `c₀`.
3. Case A (`tau <= 1`) elimination for all `t >= 154` (`caseA_tau1_contra`).
4. Case B (`|Heavy| <= 20`) elimination for all `t >= 1266` (`caseB_size20_contra`).
5. Subcube vertex-cover bound `heavy_vc_sum_ge_18` for all `R ∈ Heavy` at `t >= 11`.
-/

/-! ## 1. Color Permutation Equivariance -/

/-- Permute the color palette of a balanced coloring by an equivalence `π : Fin m ≃ Fin m`. -/
def BalancedColoring.mapColors {n m t : ℕ} (c : BalancedColoring n m t) (π : Fin m ≃ Fin m) :
    BalancedColoring n m t where
  color u v := π (c.color u v)
  symm u v := by rw [c.symm]
  deg_eq u col := by
    have hset : Finset.univ.filter (fun v => v ≠ u ∧ π (c.color u v) = col) =
        Finset.univ.filter (fun v => v ≠ u ∧ c.color u v = π.symm col) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2, Equiv.symm_apply_apply]⟩,
        fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, Equiv.apply_symm_apply]⟩⟩
    rw [hset]
    exact c.deg_eq u (π.symm col)

lemma hasRainbow_mapColors {n m t k : ℕ} (c : BalancedColoring n m t) (π : Fin m ≃ Fin m)
    {H : SimpleGraph (Fin k)} :
    HasRainbow (BalancedColoring.mapColors c π) H → HasRainbow c H := by
  rintro ⟨f, hf⟩
  refine ⟨f, fun u₁ v₁ u₂ v₂ h1 h2 hcol => hf h1 h2 ?_⟩
  dsimp [BalancedColoring.mapColors]
  rw [hcol]

/-! ## 2. Universal-Color 4-Path Bound (`288 * t^3`) & Case A / Case B Eliminations -/

private lemma card_pair_ne_fin10 (c₀ : Fin 10) :
    (Finset.univ.filter (fun p : Fin 10 × Fin 10 => p.1 ≠ c₀ ∧ p.2 ≠ c₀ ∧ p.2 ≠ p.1)).card = 72 := by
  fin_cases c₀ <;> decide

private lemma paths4_with_col_at_pos_le {n t : ℕ} (c : BalancedColoring n 10 t)
    (u v : Fin n) (c₀ : Fin 10) (pos : Fin 4) :
    (Finset.univ.filter (fun p : Fin 5 → Fin n =>
      IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧
      c.color (p pos.castSucc) (p pos.succ) = c₀)).card ≤ 72 * t ^ 3 := by
  let Pset := Finset.univ.filter (fun p : Fin 5 → Fin n =>
    IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧
    c.color (p pos.castSucc) (p pos.succ) = c₀)
  let Pairs := Finset.univ.filter (fun ab : Fin 10 × Fin 10 => ab.1 ≠ c₀ ∧ ab.2 ≠ c₀ ∧ ab.2 ≠ ab.1)
  have hPairs_card : Pairs.card = 72 := card_pair_ne_fin10 c₀
  fin_cases pos
  · -- pos = 0: forward walk (p 0 = u, p 1, p 2, p 3) with colors (c₀, ab.1, ab.2)
    let csFn : Fin 10 × Fin 10 → Fin 3 → Fin 10 := fun ab i =>
      if i.val = 0 then c₀ else if i.val = 1 then ab.1 else ab.2
    let lift : (Fin 4 → Fin n) → (Fin 5 → Fin n) := fun q j =>
      if hj : j.val < 4 then q ⟨j.val, hj⟩ else v
    have hsub : Pset ⊆ Pairs.biUnion (fun ab => (walkSet c u 3 (csFn ab)).image lift) := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      rcases hpd with ⟨hp_rain, hpu, hpv, hpc0⟩
      let ab : Fin 10 × Fin 10 :=
        (c.color (p 1) (p 2), c.color (p 2) (p 3))
      have hne01 : ab.1 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 1 0 h
        simp at hi
      have hne02 : ab.2 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 2 0 h
        simp at hi
      have hne12 : ab.2 ≠ ab.1 := by
        intro h
        have hi := hp_rain.2 2 1 h
        simp at hi
      have hab : ab ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne01, hne02, hne12⟩
      let q : Fin 4 → Fin n := fun i => p i.castSucc
      have hq : q ∈ walkSet c u 3 (csFn ab) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu, fun i => ⟨?_, ?_⟩⟩
        · intro heq
          have hval := congrArg Fin.val (hp_rain.1 heq)
          simp at hval
        · fin_cases i
          · simpa [q, csFn] using hpc0
          · rfl
          · rfl
      refine Finset.mem_biUnion.mpr ⟨ab, hab, Finset.mem_image.mpr ⟨q, hq, ?_⟩⟩
      funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hpv.symm
    calc Pset.card
        ≤ (Pairs.biUnion (fun ab => (walkSet c u 3 (csFn ab)).image lift)).card := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ Pairs, ((walkSet c u 3 (csFn ab)).image lift).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ Pairs, t ^ 3 := Finset.sum_le_sum (fun ab _ =>
          (Finset.card_image_le).trans (card_walkSet_le c u 3 (csFn ab)))
      _ = 72 * t ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hPairs_card]
  · -- pos = 1: forward walk (p 0 = u, p 1, p 2, p 3) with colors (ab.1, c₀, ab.2)
    let csFn : Fin 10 × Fin 10 → Fin 3 → Fin 10 := fun ab i =>
      if i.val = 0 then ab.1 else if i.val = 1 then c₀ else ab.2
    let lift : (Fin 4 → Fin n) → (Fin 5 → Fin n) := fun q j =>
      if hj : j.val < 4 then q ⟨j.val, hj⟩ else v
    have hsub : Pset ⊆ Pairs.biUnion (fun ab => (walkSet c u 3 (csFn ab)).image lift) := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      rcases hpd with ⟨hp_rain, hpu, hpv, hpc0⟩
      let ab : Fin 10 × Fin 10 :=
        (c.color (p 0) (p 1), c.color (p 2) (p 3))
      have hne01 : ab.1 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 0 1 h
        simp at hi
      have hne02 : ab.2 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 2 1 h
        simp at hi
      have hne12 : ab.2 ≠ ab.1 := by
        intro h
        have hi := hp_rain.2 2 0 h
        simp at hi
      have hab : ab ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne01, hne02, hne12⟩
      let q : Fin 4 → Fin n := fun i => p i.castSucc
      have hq : q ∈ walkSet c u 3 (csFn ab) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpu, fun i => ⟨?_, ?_⟩⟩
        · intro heq
          have hval := congrArg Fin.val (hp_rain.1 heq)
          simp at hval
        · fin_cases i
          · rfl
          · simpa [q, csFn] using hpc0
          · rfl
      refine Finset.mem_biUnion.mpr ⟨ab, hab, Finset.mem_image.mpr ⟨q, hq, ?_⟩⟩
      funext j
      fin_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · exact hpv.symm
    calc Pset.card
        ≤ (Pairs.biUnion (fun ab => (walkSet c u 3 (csFn ab)).image lift)).card := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ Pairs, ((walkSet c u 3 (csFn ab)).image lift).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ Pairs, t ^ 3 := Finset.sum_le_sum (fun ab _ =>
          (Finset.card_image_le).trans (card_walkSet_le c u 3 (csFn ab)))
      _ = 72 * t ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hPairs_card]
  · -- pos = 2: backward walk from v: (p 4 = v, p 3, p 2, p 1) with colors (ab.1, c₀, ab.2)
    let csFn : Fin 10 × Fin 10 → Fin 3 → Fin 10 := fun ab i =>
      if i.val = 0 then ab.1 else if i.val = 1 then c₀ else ab.2
    let liftRev : (Fin 4 → Fin n) → (Fin 5 → Fin n) := fun q j =>
      if j.val = 0 then u
      else if j.val = 1 then q 3
      else if j.val = 2 then q 2
      else if j.val = 3 then q 1
      else q 0
    have hsub : Pset ⊆ Pairs.biUnion (fun ab => (walkSet c v 3 (csFn ab)).image liftRev) := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      rcases hpd with ⟨hp_rain, hpu, hpv, hpc0⟩
      let ab : Fin 10 × Fin 10 :=
        (c.color (p 3) (p 4), c.color (p 1) (p 2))
      have hne01 : ab.1 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 3 2 h
        simp at hi
      have hne02 : ab.2 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 1 2 h
        simp at hi
      have hne12 : ab.2 ≠ ab.1 := by
        intro h
        have hi := hp_rain.2 1 3 h
        simp at hi
      have hab : ab ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne01, hne02, hne12⟩
      let q : Fin 4 → Fin n := fun i => p ⟨4 - i.val, by omega⟩
      have hq : q ∈ walkSet c v 3 (csFn ab) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i => ⟨?_, ?_⟩⟩
        · simpa [q] using hpv
        · intro heq
          have hval := congrArg Fin.val (hp_rain.1 heq)
          fin_cases i <;> simp at hval
        · fin_cases i
          · simp [q, csFn, ab, c.symm]
          · simp [q, csFn, c.symm]; exact hpc0
          · simp [q, csFn, ab, c.symm]
      refine Finset.mem_biUnion.mpr ⟨ab, hab, Finset.mem_image.mpr ⟨q, hq, ?_⟩⟩
      funext j
      fin_cases j
      · exact hpu.symm
      · rfl
      · rfl
      · rfl
      · rfl
    calc Pset.card
        ≤ (Pairs.biUnion (fun ab => (walkSet c v 3 (csFn ab)).image liftRev)).card := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ Pairs, ((walkSet c v 3 (csFn ab)).image liftRev).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ Pairs, t ^ 3 := Finset.sum_le_sum (fun ab _ =>
          (Finset.card_image_le).trans (card_walkSet_le c v 3 (csFn ab)))
      _ = 72 * t ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hPairs_card]
  · -- pos = 3: backward walk from v: (p 4 = v, p 3, p 2, p 1) with colors (c₀, ab.1, ab.2)
    let csFn : Fin 10 × Fin 10 → Fin 3 → Fin 10 := fun ab i =>
      if i.val = 0 then c₀ else if i.val = 1 then ab.1 else ab.2
    let liftRev : (Fin 4 → Fin n) → (Fin 5 → Fin n) := fun q j =>
      if j.val = 0 then u
      else if j.val = 1 then q 3
      else if j.val = 2 then q 2
      else if j.val = 3 then q 1
      else q 0
    have hsub : Pset ⊆ Pairs.biUnion (fun ab => (walkSet c v 3 (csFn ab)).image liftRev) := by
      intro p hp
      have hpd := (Finset.mem_filter.mp hp).2
      rcases hpd with ⟨hp_rain, hpu, hpv, hpc0⟩
      let ab : Fin 10 × Fin 10 :=
        (c.color (p 2) (p 3), c.color (p 1) (p 2))
      have hne01 : ab.1 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 2 3 h
        simp at hi
      have hne02 : ab.2 ≠ c₀ := by
        intro h; rw [← hpc0] at h
        have hi := hp_rain.2 1 3 h
        simp at hi
      have hne12 : ab.2 ≠ ab.1 := by
        intro h
        have hi := hp_rain.2 1 2 h
        simp at hi
      have hab : ab ∈ Pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne01, hne02, hne12⟩
      let q : Fin 4 → Fin n := fun i => p ⟨4 - i.val, by omega⟩
      have hq : q ∈ walkSet c v 3 (csFn ab) := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun i => ⟨?_, ?_⟩⟩
        · simpa [q] using hpv
        · intro heq
          have hval := congrArg Fin.val (hp_rain.1 heq)
          fin_cases i <;> simp at hval
        · fin_cases i
          · simp [q, csFn, c.symm]; exact hpc0
          · simp [q, csFn, ab, c.symm]
          · simp [q, csFn, ab, c.symm]
      refine Finset.mem_biUnion.mpr ⟨ab, hab, Finset.mem_image.mpr ⟨q, hq, ?_⟩⟩
      funext j
      fin_cases j
      · exact hpu.symm
      · rfl
      · rfl
      · rfl
      · rfl
    calc Pset.card
        ≤ (Pairs.biUnion (fun ab => (walkSet c v 3 (csFn ab)).image liftRev)).card := Finset.card_le_card hsub
      _ ≤ ∑ ab ∈ Pairs, ((walkSet c v 3 (csFn ab)).image liftRev).card := Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ Pairs, t ^ 3 := Finset.sum_le_sum (fun ab _ =>
          (Finset.card_image_le).trans (card_walkSet_le c v 3 (csFn ab)))
      _ = 72 * t ^ 3 := by rw [Finset.sum_const, smul_eq_mul, hPairs_card]

theorem universal_color_4paths_le {n t : ℕ} (c : BalancedColoring n 10 t)
    (u v : Fin n) (c₀ : Fin 10) :
    (Finset.univ.filter (fun p : Fin 5 → Fin n =>
      IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧ c₀ ∈ pathCols c 4 p)).card ≤ 288 * t ^ 3 := by
  let All := Finset.univ.filter (fun p : Fin 5 → Fin n =>
    IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧ c₀ ∈ pathCols c 4 p)
  have hsub : All ⊆ (Finset.univ : Finset (Fin 4)).biUnion (fun pos =>
      Finset.univ.filter (fun p : Fin 5 → Fin n =>
        IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧
        c.color (p pos.castSucc) (p pos.succ) = c₀)) := by
    intro p hp
    have hpd := (Finset.mem_filter.mp hp).2
    rcases Finset.mem_image.mp hpd.2.2.2 with ⟨pos, _, hcol⟩
    exact Finset.mem_biUnion.mpr ⟨pos, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd.1, hpd.2.1, hpd.2.2.1, hcol⟩⟩
  calc All.card
      ≤ ((Finset.univ : Finset (Fin 4)).biUnion _).card := Finset.card_le_card hsub
    _ ≤ ∑ pos : Fin 4, (Finset.univ.filter (fun p : Fin 5 → Fin n =>
        IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧
        c.color (p pos.castSucc) (p pos.succ) = c₀)).card := Finset.card_biUnion_le
    _ ≤ ∑ _pos : Fin 4, (72 * t ^ 3) :=
        Finset.sum_le_sum (fun pos _ => paths4_with_col_at_pos_le c u v c₀ pos)
    _ = 288 * t ^ 3 := by simp; ring

theorem caseA_tau1_contra {n t : ℕ} (c : BalancedColoring n 10 t)
    (ht : 154 ≤ t) (u v : Fin n)
    (hsum : 504 * (t - 1) * (t - 2) * (t - 3) ≤
      ∑ R ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 10)), (pathsUVR c 4 u v R).card)
    (c₀ : Fin 10)
    (huni : ∀ R ∈ (Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))).filter
        (fun R => 144 * t ^ 2 < (pathsUVR c 4 u v R).card), c₀ ∈ R) : False := by
  let Rs := Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))
  let Heavy := Rs.filter (fun R => 144 * t ^ 2 < (pathsUVR c 4 u v R).card)
  have hRs_card : Rs.card = 210 := by
    simp only [Rs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hpart : ∑ R ∈ Rs, (pathsUVR c 4 u v R).card =
      (∑ R ∈ Heavy, (pathsUVR c 4 u v R).card) +
      (∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun R : Finset (Fin 10) =>
      144 * t ^ 2 < (pathsUVR c 4 u v R).card) Rs), add_comm]
  have hdisj : Set.PairwiseDisjoint (Heavy : Set (Finset (Fin 10))) (pathsUVR c 4 u v) := by
    intro R₁ _ R₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hc1 := (Finset.mem_filter.mp hp1).2.2.2.2
    have hc2 := (Finset.mem_filter.mp hp2).2.2.2.2
    exact hne (hc1.symm.trans hc2)
  have hbi_sub : Heavy.biUnion (pathsUVR c 4 u v) ⊆
      Finset.univ.filter (fun p : Fin 5 → Fin n =>
        IsRainbowPath c 4 p ∧ p 0 = u ∧ p (Fin.last 4) = v ∧ c₀ ∈ pathCols c 4 p) := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨R, hR, hpR⟩
    have hpd := (Finset.mem_filter.mp hpR).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpd.1, hpd.2.1, hpd.2.2.1, ?_⟩
    rw [hpd.2.2.2]
    exact huni R hR
  have hH_ub : ∑ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ 288 * t ^ 3 := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hbi_sub).trans (universal_color_4paths_le c u v c₀)
  have hL_ub : ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ 210 * (144 * t ^ 2) := by
    have hterm : ∀ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ 144 * t ^ 2 := fun R hR => by
      rw [Finset.mem_sdiff] at hR
      by_contra hgt
      exact hR.2 (Finset.mem_filter.mpr ⟨hR.1, by omega⟩)
    calc ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card
        ≤ ∑ _R ∈ Rs \ Heavy, (144 * t ^ 2) := Finset.sum_le_sum hterm
      _ = (Rs \ Heavy).card * (144 * t ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Rs.card * (144 * t ^ 2) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
      _ = 210 * (144 * t ^ 2) := by rw [hRs_card]
  have hpoly : 288 * t ^ 3 + 210 * (144 * t ^ 2) < 504 * (t - 1) * (t - 2) * (t - 3) := by
    zify [show 1 ≤ t by omega, show 2 ≤ t by omega, show 3 ≤ t by omega]
    have hid : 504 * ((t : ℤ) - 1) * ((t : ℤ) - 2) * ((t : ℤ) - 3) -
        (288 * (t : ℤ) ^ 3 + 210 * (144 * (t : ℤ) ^ 2)) =
        216 * (t : ℤ) ^ 2 * ((t : ℤ) - 154) + 5544 * ((t : ℤ) - 1) + 2520 := by ring
    have h1 : (0 : ℤ) ≤ 216 * (t : ℤ) ^ 2 * ((t : ℤ) - 154) := by nlinarith
    have h2 : (0 : ℤ) ≤ 5544 * ((t : ℤ) - 1) := by nlinarith
    linarith
  dsimp only [Rs, Heavy] at hpart hH_ub hL_ub
  linarith

theorem caseB_size20_contra {n t : ℕ} (c : BalancedColoring n 10 t)
    (ht : 1266 ≤ t) (u v : Fin n)
    (hsum : 504 * (t - 1) * (t - 2) * (t - 3) ≤
      ∑ R ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 10)), (pathsUVR c 4 u v R).card)
    (h20 : ((Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))).filter
        (fun R => 144 * t ^ 2 < (pathsUVR c 4 u v R).card)).card ≤ 20) : False := by
  let Rs := Finset.powersetCard 4 (Finset.univ : Finset (Fin 10))
  let Heavy := Rs.filter (fun R => 144 * t ^ 2 < (pathsUVR c 4 u v R).card)
  have hRs_card : Rs.card = 210 := by
    simp only [Rs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  have hpart : ∑ R ∈ Rs, (pathsUVR c 4 u v R).card =
      (∑ R ∈ Heavy, (pathsUVR c 4 u v R).card) +
      (∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun R : Finset (Fin 10) =>
      144 * t ^ 2 < (pathsUVR c 4 u v R).card) Rs), add_comm]
  have hH_ub : ∑ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ Heavy.card * (24 * t ^ 3) := by
    have hterm : ∀ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ 24 * t ^ 3 := fun R hR => by
      have hR4 : R.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      have hb := card_pathsUVR_le c (r₀ := 3) u v R hR4
      have hfac : (3 + 1).factorial = 24 := by decide
      simpa [hfac] using hb
    calc ∑ R ∈ Heavy, (pathsUVR c 4 u v R).card
        ≤ ∑ _R ∈ Heavy, (24 * t ^ 3) := Finset.sum_le_sum hterm
      _ = Heavy.card * (24 * t ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
  have hL_ub : ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ (210 - Heavy.card) * (144 * t ^ 2) := by
    have hterm : ∀ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ 144 * t ^ 2 := fun R hR => by
      rw [Finset.mem_sdiff] at hR
      by_contra hgt
      exact hR.2 (Finset.mem_filter.mpr ⟨hR.1, by omega⟩)
    have hsdiff : (Rs \ Heavy).card = 210 - Heavy.card := by
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hRs_card]
    calc ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card
        ≤ ∑ _R ∈ Rs \ Heavy, (144 * t ^ 2) := Finset.sum_le_sum hterm
      _ = (Rs \ Heavy).card * (144 * t ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (210 - Heavy.card) * (144 * t ^ 2) := by rw [hsdiff]
  have hmono : Heavy.card * (24 * t ^ 3) + (210 - Heavy.card) * (144 * t ^ 2) ≤
      480 * t ^ 3 + 190 * (144 * t ^ 2) := by
    have hle210 : Heavy.card ≤ 210 :=
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hRs_card
    zify [hle210]
    have hid : (480 * (t : ℤ) ^ 3 + 190 * (144 * (t : ℤ) ^ 2)) -
        ((Heavy.card : ℤ) * (24 * (t : ℤ) ^ 3) + (210 - (Heavy.card : ℤ)) * (144 * (t : ℤ) ^ 2)) =
        (20 - (Heavy.card : ℤ)) * (24 * (t : ℤ) - 144) * (t : ℤ) ^ 2 := by ring
    have hpos : (0 : ℤ) ≤ (20 - (Heavy.card : ℤ)) * (24 * (t : ℤ) - 144) * (t : ℤ) ^ 2 := by
      have h20z : (Heavy.card : ℤ) ≤ 20 := by exact_mod_cast h20
      have htz : (1266 : ℤ) ≤ t := by exact_mod_cast ht
      apply mul_nonneg
      · apply mul_nonneg <;> omega
      · positivity
    linarith
  have hpoly : 480 * t ^ 3 + 190 * (144 * t ^ 2) < 504 * (t - 1) * (t - 2) * (t - 3) := by
    zify [show 1 ≤ t by omega, show 2 ≤ t by omega, show 3 ≤ t by omega]
    have hid : 504 * ((t : ℤ) - 1) * ((t : ℤ) - 2) * ((t : ℤ) - 3) -
        (480 * (t : ℤ) ^ 3 + 190 * (144 * (t : ℤ) ^ 2)) =
        24 * (t : ℤ) ^ 2 * ((t : ℤ) - 1266) + 5544 * ((t : ℤ) - 1) + 2520 := by ring
    have h1 : (0 : ℤ) ≤ 24 * (t : ℤ) ^ 2 * ((t : ℤ) - 1266) := by nlinarith
    have h2 : (0 : ℤ) ≤ 5544 * ((t : ℤ) - 1) := by nlinarith
    linarith
  dsimp only [Rs, Heavy] at hpart hH_ub hL_ub hmono
  linarith

/-! ## 3. Explicit Vertex-Cover Edge Bound (`vc_sum >= 18` at `t >= 11`) -/

private lemma checkEdgeList_spec (es : List (Nat × Nat)) (gm : Nat) (a b : M6)
    (h : checkEdgeList gm a b es = true) :
    ∀ (e : Nat) (he : e < es.length), ((gm / 2 ^ e) % 2 == 1) = true →
      let p := es[e]
      ((a.get p.1 || b.get p.2) && (a.get p.2 || b.get p.1)) = true := by
  induction es generalizing gm with
  | nil => intro e he; simp at he
  | cons hd rest ih =>
    intro e he hbit
    unfold checkEdgeList at h
    simp only [Bool.and_eq_true] at h
    cases e with
    | zero =>
      simp only [pow_zero, Nat.div_one, List.getElem_cons_zero] at hbit ⊢
      rcases Bool.or_eq_true _ _ |>.mp h.1 with hfalse | hok
      · simp [hbit] at hfalse
      · exact hok
    | succ e' =>
      simp only [List.length_cons] at he
      simp only [pow_succ', ← Nat.div_div_eq_div_mul] at hbit
      exact ih (gm / 2) h.2 e' (by omega) hbit

private lemma card_coverFinset_toM6_all :
    ∀ m : Fin 64, (Finset.univ.filter (fun u : Fin 6 => (toM6 m.1).get u.1 = true)).card = pop6 m.1 := by
  decide

private lemma card_coverFinset_toM6 (m : Nat) (hm : m < 64) :
    (Finset.univ.filter (fun u : Fin 6 => (toM6 m).get u.1 = true)).card = pop6 m :=
  card_coverFinset_toM6_all ⟨m, hm⟩

private lemma pairs6_mem_min_max (u v : Fin 6) (hne : u ≠ v) :
    ∃ e : Fin 15, pairs6[e.1]! = (min u.1 v.1, max u.1 v.1) := by
  revert u v hne
  decide

private lemma pairs6_fst_lt (e : Fin 15) : pairs6[e.1]!.1 < 6 := by
  fin_cases e <;> decide

private lemma pairs6_snd_lt (e : Fin 15) : pairs6[e.1]!.2 < 6 := by
  fin_cases e <;> decide

/-- General subcube vertex-cover bound: if `R ∈ Heavy` (card 4), `bFun : Fin 6 ↪ Fin 10`
enumerates `univ \ R`, `rFun : Fin 4 ↪ Fin 10` enumerates `R`, and each `gm i < 32768` encodes
all 2-edge pairs `(bFun u', bFun v')` on `univ \ R` such that `{rFun i, bFun u', bFun v'}`
intersects every `R' ∈ Heavy`, then `18 ≤ ∑ i : Fin 4, covSize (gm i)`. -/
theorem heavy_vc_sum_ge_18_of_masks {n t : ℕ} (c : BalancedColoring n 10 t)
    (hn : n = 10 * t + 1) (ht : 11 ≤ t) (hno : ¬ HasRainbow c graphC7)
    {u v : Fin n} (huv : u ≠ v)
    (R : Finset (Fin 10)) (hR_heavy : 144 * t ^ 2 < (pathsUVR c 4 u v R).card)
    (hR_card : R.card = 4)
    (Heavy : Finset (Finset (Fin 10)))
    (hHeavy : ∀ R' ∈ Heavy, R'.card = 4 ∧ 144 * t ^ 2 < (pathsUVR c 4 u v R').card)
    (rFun : Fin 4 ↪ Fin 10) (hrFun : Finset.univ.image rFun = R)
    (bFun : Fin 6 ↪ Fin 10) (hbFun : Finset.univ.image bFun = Finset.univ \ R)
    (gm : Fin 4 → Nat) (hgm_lt : ∀ i : Fin 4, gm i < 32768)
    (hgm_spec : ∀ (i : Fin 4) (e : Fin 15),
      (∀ R' ∈ Heavy, rFun i ∈ R' ∨ bFun ⟨pairs6[e.1]!.1, pairs6_fst_lt e⟩ ∈ R' ∨
        bFun ⟨pairs6[e.1]!.2, pairs6_snd_lt e⟩ ∈ R') →
      bitAt (gm i) e.1 = true) :
    18 ≤ ∑ i : Fin 4, covSize (gm i) := by
  let B := Finset.univ \ R
  have hB_card : B.card = 6 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR_card]
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B ∧ c.color p.1 p.2 ∈ B ∧ c.color u p.1 ≠ c.color p.1 p.2)
  have hsub_bnd := subcube_S_bounds c hn huv R
  have hbad := subcube_bad_cards c u v R
  have hgood_zero : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨x₁, x₂⟩ hp
    have hpd := (Finset.mem_filter.mp hp).2
    have hS := (Finset.mem_filter.mp hpd.1).2
    have hsim := walk3_simple_of_distinct_colors c hpd.2.1 hpd.2.2.2.1
    have hno' : ¬ HasRainbow c (graphCycle (4 + 3)) := hno
    have hov := overlap_paths_le c (by omega) hno' hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R hR_card
      (Finset.mem_sdiff.mp hS.2.2.2.1).2
      (Finset.mem_sdiff.mp hS.2.2.2.2.1).2
      (Finset.mem_sdiff.mp hpd.2.2.2.2).2
      hpd.2.1 hpd.2.2.1 hpd.2.2.2.1
    exact lt_irrefl _ (Nat.lt_of_lt_of_le hR_heavy hov)
  let SR := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R)
  have hSR_split : SR.card ≤ ∑ i : Fin 4,
      (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = rFun i)).card := by
    have hcov : SR ⊆ (Finset.univ : Finset (Fin 4)).biUnion (fun i =>
        Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = rFun i)) := by
      intro p hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hmemR : c.color p.2 v ∈ Finset.univ.image rFun := hrFun.symm ▸ hpf.2
      rcases Finset.mem_image.mp hmemR with ⟨i, _, hi⟩
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf.1, hi.symm⟩⟩
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hSR_i_le : ∀ i : Fin 4,
      (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = rFun i)).card ≤
        covSize (gm i) * t ^ 2 := by
    intro i
    have hval := (covCode_valid (gm i) (hgm_lt i)).1
    unfold checkCoverOne at hval
    dsimp only at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    have hcode_lt : covCode (gm i) < 4096 := hval.1.1
    have hedge : checkEdgeList (gm i) (toM6 (covCode (gm i) / 64)) (toM6 (covCode (gm i) % 64)) pairs6 = true :=
      hval.2
    let aM := toM6 (covCode (gm i) / 64)
    let bM := toM6 (covCode (gm i) % 64)
    let Am : Finset (Fin 6) := Finset.univ.filter (fun w : Fin 6 => aM.get w.1 = true)
    let Bm : Finset (Fin 6) := Finset.univ.filter (fun w : Fin 6 => bM.get w.1 = true)
    have hAm : Am.card = pop6 (covCode (gm i) / 64) :=
      card_coverFinset_toM6 _ (by omega)
    have hBm : Bm.card = pop6 (covCode (gm i) % 64) :=
      card_coverFinset_toM6 _ (by omega)
    have hcov_sz : Am.card + Bm.card = covSize (gm i) := by
      rw [hAm, hBm]; rfl
    let Si := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = rFun i)
    let leftPart := Am.biUnion (fun w => (c.colorNeighbors u (bFun w)) ×ˢ (c.colorNeighbors v (rFun i)))
    let rightPart := Bm.biUnion (fun w =>
      (c.colorNeighbors v (rFun i)).biUnion (fun x₂ => (c.colorNeighbors x₂ (bFun w)).image (fun x₁ => (x₁, x₂))))
    have hSi_sub : Si ⊆ leftPart ∪ rightPart := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      have hmem1 : c.color u x₁ ∈ Finset.univ.image bFun := hbFun.symm ▸ hS.2.2.2.1
      have hmem2 : c.color x₁ x₂ ∈ Finset.univ.image bFun := hbFun.symm ▸ hS.2.2.2.2.1
      rcases Finset.mem_image.mp hmem1 with ⟨w₁, _, hw₁⟩
      rcases Finset.mem_image.mp hmem2 with ⟨w₂, _, hw₂⟩
      have hw12 : w₁ ≠ w₂ := fun heq => hS.2.2.2.2.2 (hw₁ ▸ hw₂ ▸ heq ▸ rfl)
      obtain ⟨e, he⟩ := pairs6_mem_min_max w₁ w₂ hw12
      have hhit : ∀ R' ∈ Heavy, rFun i ∈ R' ∨
          bFun ⟨pairs6[e.1]!.1, pairs6_fst_lt e⟩ ∈ R' ∨
          bFun ⟨pairs6[e.1]!.2, pairs6_snd_lt e⟩ ∈ R' := by
        intro R' hR'
        by_contra hnone
        push Not at hnone
        have hnot_i : c.color x₂ v ∉ R' := hpf.2 ▸ hnone.1
        have hp1_val : pairs6[e.1]!.1 = min w₁.1 w₂.1 := by rw [he]
        have hp2_val : pairs6[e.1]!.2 = max w₁.1 w₂.1 := by rw [he]
        have hw1_not : c.color u x₁ ∉ R' := by
          rw [← hw₁]
          by_cases hle : w₁.1 ≤ w₂.1
          · have : (⟨pairs6[e.1]!.1, pairs6_fst_lt e⟩ : Fin 6) = w₁ :=
              Fin.ext (by dsimp only; rw [hp1_val, min_eq_left hle])
            exact this ▸ hnone.2.1
          · have : (⟨pairs6[e.1]!.2, pairs6_snd_lt e⟩ : Fin 6) = w₁ :=
              Fin.ext (by dsimp only; rw [hp2_val, max_eq_left (by omega)])
            exact this ▸ hnone.2.2
        have hw2_not : c.color x₁ x₂ ∉ R' := by
          rw [← hw₂]
          by_cases hle : w₁.1 ≤ w₂.1
          · have : (⟨pairs6[e.1]!.2, pairs6_snd_lt e⟩ : Fin 6) = w₂ :=
              Fin.ext (by dsimp only; rw [hp2_val, max_eq_right hle])
            exact this ▸ hnone.2.2
          · have : (⟨pairs6[e.1]!.1, pairs6_fst_lt e⟩ : Fin 6) = w₂ :=
              Fin.ext (by dsimp only; rw [hp1_val, min_eq_right (by omega)])
            exact this ▸ hnone.2.1
        have hcol_r : rFun i ∈ R := hrFun ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have h13 : c.color u x₁ ≠ c.color x₂ v := by
          rw [hpf.2]
          intro h
          have hcr : c.color u x₁ ∈ R := h ▸ hcol_r
          exact (Finset.mem_sdiff.mp hS.2.2.2.1).2 hcr
        have h23 : c.color x₁ x₂ ≠ c.color x₂ v := by
          rw [hpf.2]
          intro h
          have hcr : c.color x₁ x₂ ∈ R := h ▸ hcol_r
          exact (Finset.mem_sdiff.mp hS.2.2.2.2.1).2 hcr
        have hsim := walk3_simple_of_distinct_colors c hS.2.2.2.2.2 h23
        have hno' : ¬ HasRainbow c (graphCycle (4 + 3)) := hno
        have hR'd := hHeavy R' hR'
        have hov := overlap_paths_le c (by omega) hno' hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2
          R' hR'd.1 hw1_not hw2_not hnot_i hS.2.2.2.2.2 h13 h23
        exact lt_irrefl _ (Nat.lt_of_lt_of_le hR'd.2 hov)
      have hbit := hgm_spec i e hhit
      simp only [bitAt, pow2_eq_two_pow e.2] at hbit
      have hel := checkEdgeList_spec pairs6 (gm i) aM bM hedge e.1 (Nat.lt_of_lt_of_eq e.2 rfl) hbit
      have hpe_get : pairs6[e.1] = pairs6[e.1]! := by
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq e.2 rfl)]; rfl
      rw [hpe_get, he] at hel
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hel
      have hpair_cov : aM.get w₁.1 = true ∨ bM.get w₂.1 = true := by
        by_cases hle : w₁.1 ≤ w₂.1
        · rw [min_eq_left hle, max_eq_right hle] at hel; exact hel.1
        · rw [min_eq_right (by omega), max_eq_left (by omega)] at hel; exact hel.2
      rcases hpair_cov with ha | hb
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩)
        · exact c.mem_colorNeighbors.mpr ⟨hS.1, hw₁.symm⟩
        · exact c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm, hpf.2]⟩
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨w₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩, Finset.mem_biUnion.mpr ⟨x₂, ?_,
            Finset.mem_image.mpr ⟨x₁, ?_, rfl⟩⟩⟩)
        · exact c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm, hpf.2]⟩
        · exact c.mem_colorNeighbors.mpr ⟨hS.2.1.symm, by rw [c.symm, hw₂.symm]⟩
    have hL_card : leftPart.card ≤ Am.card * t ^ 2 := by
      calc leftPart.card
          ≤ ∑ w ∈ Am, ((c.colorNeighbors u (bFun w)) ×ˢ (c.colorNeighbors v (rFun i))).card :=
            Finset.card_biUnion_le
        _ = ∑ _w ∈ Am, t ^ 2 := Finset.sum_congr rfl (fun _ _ => by
            rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq])
        _ = Am.card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    have hR_card : rightPart.card ≤ Bm.card * t ^ 2 := by
      have hterm : ∀ w ∈ Bm, ((c.colorNeighbors v (rFun i)).biUnion (fun x₂ =>
          (c.colorNeighbors x₂ (bFun w)).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 := fun w _ =>
        calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v (rFun i),
                ((c.colorNeighbors x₂ (bFun w)).image (fun x₁ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₂ ∈ c.colorNeighbors v (rFun i), t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by simp [c.card_colorNeighbors, sq]
      calc rightPart.card
          ≤ ∑ w ∈ Bm, ((c.colorNeighbors v (rFun i)).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _w ∈ Bm, t ^ 2 := Finset.sum_le_sum hterm
        _ = Bm.card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
    calc Si.card
        ≤ (leftPart ∪ rightPart).card := Finset.card_le_card hSi_sub
      _ ≤ leftPart.card + rightPart.card := Finset.card_union_le _ _
      _ ≤ Am.card * t ^ 2 + Bm.card * t ^ 2 := Nat.add_le_add hL_card hR_card
      _ = (Am.card + Bm.card) * t ^ 2 := by ring
      _ = covSize (gm i) * t ^ 2 := by rw [hcov_sz]
  have hSR_le : SR.card ≤ (∑ i : Fin 4, covSize (gm i)) * t ^ 2 := by
    calc SR.card
        ≤ ∑ i : Fin 4, (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = rFun i)).card :=
          hSR_split
      _ ≤ ∑ i : Fin 4, covSize (gm i) * t ^ 2 := Finset.sum_le_sum (fun i _ => hSR_i_le i)
      _ = (∑ i : Fin 4, covSize (gm i)) * t ^ 2 := by rw [← Finset.sum_mul]
  have h30 : 30 * t ^ 2 ≤ S.card + 10 * t := by
    have h1 := hsub_bnd.1
    rw [hB_card] at h1
    exact h1
  have hS_ub : S.card ≤ 12 * t ^ 2 + (∑ i : Fin 4, covSize (gm i)) * t ^ 2 := by
    have h1 := hsub_bnd.2
    have hb1 := hbad.1
    have hb2 := hbad.2.1
    rw [hB_card] at hb1 hb2
    rw [hgood_zero] at h1
    change S.card ≤ _ + _ + SR.card + 0 at h1
    omega
  by_contra hlt18
  have hle17 : ∑ i : Fin 4, covSize (gm i) ≤ 17 := by omega
  have h17_mul : (∑ i : Fin 4, covSize (gm i)) * t ^ 2 ≤ 17 * t ^ 2 :=
    Nat.mul_le_mul_right _ hle17
  have hgap : 30 * t ^ 2 ≤ 29 * t ^ 2 + 10 * t := by omega
  nlinarith

end Erdos811.C7m10
