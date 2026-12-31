import Erdos811.NibbleProb
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Nibble Concentration & Moment Bounds (`NibbleMoments.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Proves the three moment/concentration engines for a single wasteful nibble round:
1. `RoundData.cprob_Nprime_lower_tail`: McDiarmid lower tail for surviving part sizes `N'_w`.
2. `RoundData.expVal_Zw_le`: variance bound for `Z_w = ∑ (Term1(u) - μ_1(u))^2`.
3. `RoundData.expVal_T2_3_le`: 4-case 3rd-moment bound for `T2_3(w) = ∑ Term2_tilde(u)^3`.
-/

namespace Erdos811.LocallySparseNibble

open Finset SimpleGraph Erdos811.FiniteConcentration Erdos811.HaxellTransversal
open scoped BigOperators Classical

private lemma expVal_finset_sum {Ω ι : Type*} [Fintype Ω] (P : FinProb Ω) (s : Finset ι) (g : ι → Ω → ℝ) :
    expVal P (fun x => ∑ a ∈ s, g a x) = ∑ a ∈ s, expVal P (g a) := by
  unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm

namespace RoundData

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {b : ℕ}
variable {S : Finset (Fin b)} {P : Fin b → Finset V} {N D Δ Q_max : ℕ}
variable (rd : RoundData G S P N D Δ Q_max)

/-! ### 1. McDiarmid Lower Tail for Surviving Part Size `N'_w` -/

private lemma abs_indR_diff_le_coord (w : {w : Fin b // w ∈ S})
    (i : Fin rd.s) (x : rd.XSpace) (y : rd.WSpace)
    (a : Option {v : V // v ∈ P (rd.partEquiv i).1}) :
    |rd.Nprime (Function.update x i a, y) w - rd.Nprime (x, y) w| ≤
      if (rd.partEquiv i).1 = w.1 then 0 else (Δ : ℝ) := by
  by_cases hiw : (rd.partEquiv i).1 = w.1
  · rw [if_pos hiw]
    have heq : rd.Nprime (Function.update x i a, y) w = rd.Nprime (x, y) w := by
      unfold Nprime
      refine Finset.sum_congr rfl fun v hv => ?_
      have hvw : (rd.partOf v).1 = w.1 := (mem_filter.mp hv).2
      unfold indR
      refine ind_congr (and_congr_left fun _ => ?_)
      unfold survX
      constructor <;> intro h k hk u hu
      · by_cases hki : k = i
        · subst hki; exact absurd (hiw.trans hvw.symm) hk
        · exact h k hk u (by dsimp only at hu ⊢; rwa [Function.update_of_ne hki])
      · by_cases hki : k = i
        · subst hki; exact absurd (hiw.trans hvw.symm) hk
        · dsimp only at hu ⊢; rw [Function.update_of_ne hki] at hu; exact h k hk u hu
    simp [heq]
  · rw [if_neg hiw]
    let Pw := rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1)
    let badV : Option {v : V // v ∈ P (rd.partEquiv i).1} → Finset {v : V // v ∈ rd.VS} := fun oa =>
      match oa with
      | none => ∅
      | some u => Pw.filter (fun v => G.Adj v.1 u.1)
    have hcard_bad : ∀ oa, ((badV oa).card : ℝ) ≤ (Δ : ℝ) := by
      intro oa
      cases oa with
      | none => simp [badV]
      | some u =>
        have hle : (Pw.filter (fun v => G.Adj v.1 u.1)).card ≤ degIn G (P w.1) u.1 := by
          unfold degIn
          refine Finset.card_le_card_of_injOn (fun v => v.1) ?_ ?_
          · intro v hv
            rcases mem_filter.mp hv with ⟨hvP, hadj⟩
            have hvw : (rd.partOf v).1 = w.1 := (mem_filter.mp hvP).2
            exact mem_filter.mpr ⟨hvw ▸ rd.mem_partOf v, hadj.symm⟩
          · intro v₁ _ v₂ _ h; exact Subtype.ext h
        exact_mod_cast hle.trans (rd.hdeg_part _ (rd.partEquiv i).2 u.1 u.2 w.1 w.2)
    have hdiff_pt : ∀ v ∈ Pw,
        |rd.indR (Function.update x i a, y) v - rd.indR (x, y) v| ≤
          ind (v ∈ badV a ∨ v ∈ badV (x i)) := by
      intro v hv
      have hvw : (rd.partOf v).1 = w.1 := (mem_filter.mp hv).2
      have hine : (rd.partEquiv i).1 ≠ (rd.partOf v).1 := fun h => hiw (h.trans hvw)
      by_cases hmem : v ∈ badV a ∨ v ∈ badV (x i)
      · unfold ind; rw [if_pos hmem]
        have h1 : 0 ≤ rd.indR (Function.update x i a, y) v := ind_nonneg _
        have h2 : rd.indR (Function.update x i a, y) v ≤ 1 := ind_le_one _
        have h3 : 0 ≤ rd.indR (x, y) v := ind_nonneg _
        have h4 : rd.indR (x, y) v ≤ 1 := ind_le_one _
        rw [abs_le]; constructor <;> linarith
      · push Not at hmem
        have hna : ∀ u, a = some u → ¬ G.Adj v.1 u.1 := by
          intro u hu hadj
          exact hmem.1 (by subst hu; exact mem_filter.mpr ⟨hv, hadj⟩)
        have hnx : ∀ u, x i = some u → ¬ G.Adj v.1 u.1 := by
          intro u hu hadj
          exact hmem.2 (by rw [hu]; exact mem_filter.mpr ⟨hv, hadj⟩)
        have heq : rd.indR (Function.update x i a, y) v = rd.indR (x, y) v := by
          unfold indR; refine ind_congr (and_congr_left fun _ => ?_)
          unfold survX
          constructor <;> intro h k hk u hu
          · by_cases hki : k = i
            · subst hki; exact hnx u hu
            · exact h k hk u (by dsimp only at hu ⊢; rwa [Function.update_of_ne hki])
          · by_cases hki : k = i
            · subst hki; dsimp only at hu; rw [Function.update_self] at hu; exact hna u hu
            · dsimp only at hu; rw [Function.update_of_ne hki] at hu; exact h k hk u hu
        simp [heq, ind, hmem]
    -- One-sided bound: changing `x i` from `x i` to `a` can only decrease on `badV a` and increase on `badV (x i)`.
    have hsub_le : ∀ (z₁ z₂ : rd.XSpace),
        (∀ k, k ≠ i → z₁ k = z₂ k) →
        rd.Nprime (z₁, y) w - rd.Nprime (z₂, y) w ≤ ((badV (z₂ i)).card : ℝ) := by
      intro z₁ z₂ hagree
      unfold Nprime
      rw [← Finset.sum_sub_distrib]
      calc ∑ v ∈ Pw, (rd.indR (z₁, y) v - rd.indR (z₂, y) v)
          ≤ ∑ v ∈ Pw, ind (v ∈ badV (z₂ i)) := by
            refine Finset.sum_le_sum fun v hv => ?_
            by_cases hmb : v ∈ badV (z₂ i)
            · unfold ind; rw [if_pos hmb]
              have h1 : rd.indR (z₁, y) v ≤ 1 := ind_le_one _
              have h2 : 0 ≤ rd.indR (z₂, y) v := ind_nonneg _
              linarith
            · unfold ind; rw [if_neg hmb]
              have hnz2 : ∀ u, z₂ i = some u → ¬ G.Adj v.1 u.1 := by
                intro u hu hadj; exact hmb (by rw [hu]; exact mem_filter.mpr ⟨hv, hadj⟩)
              have hmono : (survX rd z₁ v ∧ y (rd.vtxEquiv.symm v) = true) →
                  (survX rd z₂ v ∧ y (rd.vtxEquiv.symm v) = true) := by
                rintro ⟨hs, hy⟩
                refine ⟨fun k hk u hu => ?_, hy⟩
                by_cases hki : k = i
                · subst hki; exact hnz2 u hu
                · exact hs k hk u (by rwa [hagree k hki])
              unfold indR ind
              by_cases h1 : survX rd z₁ v ∧ y (rd.vtxEquiv.symm v) = true
              · simp [h1, hmono h1]
              · by_cases h2 : survX rd z₂ v ∧ y (rd.vtxEquiv.symm v) = true
                · rw [if_neg h1, if_pos h2]; norm_num
                · rw [if_neg h1, if_neg h2]; norm_num
        _ = ((Pw.filter (fun v => v ∈ badV (z₂ i))).card : ℝ) := by
            unfold ind; convert Finset.sum_boole (s := Pw) (p := fun v => v ∈ badV (z₂ i))
        _ ≤ ((badV (z₂ i)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (fun v hv => (mem_filter.mp hv).2)
    rw [abs_le]
    have h1 := hsub_le (Function.update x i a) x (fun k hk => Function.update_of_ne hk a x)
    have h2 := hsub_le x (Function.update x i a) (fun k hk => (Function.update_of_ne hk a x).symm)
    rw [Function.update_self] at h2
    have _ := hdiff_pt
    exact ⟨by linarith [hcard_bad a], by linarith [hcard_bad (x i)]⟩

/-- McDiarmid lower tail for surviving part size `N'_w`. -/
theorem cprob_Nprime_lower_tail {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (w : {w : Fin b // w ∈ S}) {δ : ℝ} (hδ : 0 ≤ δ) :
    cprob (rd.PRound hc0 hΔ hε0 hε1)
      (fun p => rd.Nprime p w ≤ qTarget c_step * N - δ) ≤
      Real.exp (-2 * δ ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) := by
  let c₁ : Fin rd.s → ℝ := fun i => if (rd.partEquiv i).1 = w.1 then 0 else (Δ : ℝ)
  let c₂ : Fin rd.VS.card → ℝ := fun j => if (rd.partOf (rd.vtxEquiv j)).1 = w.1 then 1 else 0
  have hc₁ : ∀ i, 0 ≤ c₁ i := fun i => by dsimp [c₁]; split_ifs <;> positivity
  have hc₂ : ∀ j, 0 ≤ c₂ j := fun j => by dsimp [c₂]; split_ifs <;> positivity
  have hd₁ : ∀ i x y a, |rd.Nprime (Function.update x i a, y) w - rd.Nprime (x, y) w| ≤ c₁ i :=
    fun i x y a => rd.abs_indR_diff_le_coord w i x y a
  have hd₂ : ∀ j x y a, |rd.Nprime (x, Function.update y j a) w - rd.Nprime (x, y) w| ≤ c₂ j := by
    intro j x y a
    dsimp [c₂]
    set vj := rd.vtxEquiv j
    by_cases hvw : (rd.partOf vj).1 = w.1
    · rw [if_pos hvw]
      unfold Nprime
      rw [← Finset.sum_sub_distrib]
      have hne0 : ∀ v ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1), v ≠ vj →
          rd.indR (x, Function.update y j a) v - rd.indR (x, y) v = 0 := by
        intro v _ hne
        have hjne : rd.vtxEquiv.symm v ≠ j := fun h => hne (by
          rw [← rd.vtxEquiv.apply_symm_apply v, h])
        unfold indR; simp [Function.update_of_ne hjne]
      have hmem : vj ∈ rd.VS.attach.filter (fun v => (rd.partOf v).1 = w.1) :=
        mem_filter.mpr ⟨mem_attach _ _, hvw⟩
      rw [Finset.sum_eq_single vj (fun v hv hne => hne0 v hv hne) (fun h => absurd hmem h)]
      unfold indR
      rw [abs_le]
      constructor <;> linarith [ind_nonneg (survX rd x vj ∧ Function.update y j a (rd.vtxEquiv.symm vj) = true),
        ind_le_one (survX rd x vj ∧ Function.update y j a (rd.vtxEquiv.symm vj) = true),
        ind_nonneg (survX rd x vj ∧ y (rd.vtxEquiv.symm vj) = true),
        ind_le_one (survX rd x vj ∧ y (rd.vtxEquiv.symm vj) = true)]
    · rw [if_neg hvw]
      have heq : rd.Nprime (x, Function.update y j a) w = rd.Nprime (x, y) w := by
        unfold Nprime
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvv : (rd.partOf v).1 = w.1 := (mem_filter.mp hv).2
        have hjne : rd.vtxEquiv.symm v ≠ j := fun h => hvw (by
          have : vj = v := by rw [show vj = rd.vtxEquiv j from rfl, ← h, Equiv.apply_symm_apply]
          rw [this, hvv])
        unfold indR; simp [Function.update_of_ne hjne]
      simp [heq]
  have hV1 : ∑ i : Fin rd.s, (c₁ i) ^ 2 ≤ (S.card : ℝ) * (Δ : ℝ) ^ 2 := by
    calc ∑ i : Fin rd.s, (c₁ i) ^ 2
        ≤ ∑ _i : Fin rd.s, (Δ : ℝ) ^ 2 := Finset.sum_le_sum fun i _ => by
          dsimp [c₁]; split_ifs
          · simp
          · exact le_refl _
      _ = (S.card : ℝ) * (Δ : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; rfl
  have hV2 : ∑ j : Fin rd.VS.card, (c₂ j) ^ 2 = (N : ℝ) := by
    calc ∑ j : Fin rd.VS.card, (c₂ j) ^ 2
        = ∑ j : Fin rd.VS.card, if (rd.partOf (rd.vtxEquiv j)).1 = w.1 then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun j _ => by dsimp [c₂]; split_ifs <;> norm_num
      _ = ((Finset.univ.filter fun j : Fin rd.VS.card => (rd.partOf (rd.vtxEquiv j)).1 = w.1).card : ℝ) :=
          Finset.sum_boole _ _
      _ = (N : ℝ) := by
          have hc : (Finset.univ.filter fun j : Fin rd.VS.card => (rd.partOf (rd.vtxEquiv j)).1 = w.1).card =
              (P w.1).card := by
            refine Finset.card_nbij (fun j => (rd.vtxEquiv j).1) ?_ ?_ ?_
            · intro j hj
              have := (mem_filter.mp hj).2
              rw [← this]; exact rd.mem_partOf (rd.vtxEquiv j)
            · intro j₁ _ j₂ _ h; exact rd.vtxEquiv.injective (Subtype.ext h)
            · intro u hu
              have huV : u ∈ rd.VS := Finset.mem_biUnion.mpr ⟨w.1, w.2, hu⟩
              refine ⟨rd.vtxEquiv.symm ⟨u, huV⟩, ?_, by simp⟩
              exact mem_filter.mpr ⟨mem_univ _, by simpa using rd.partOf_eq_of_mem w.2 hu⟩
          exact_mod_cast hc.trans (rd.hcard w.1 w.2)
  set Vtot : ℝ := (∑ i : Fin rd.s, (c₁ i) ^ 2) + (∑ j : Fin rd.VS.card, (c₂ j) ^ 2)
  have hV_pos : 0 < Vtot := by
    have h1 : 0 ≤ ∑ i : Fin rd.s, (c₁ i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
    dsimp [Vtot]; linarith
  have hV_le : Vtot ≤ (S.card : ℝ) * (Δ : ℝ) ^ 2 + N := by
    rw [show Vtot = (∑ i : Fin rd.s, (c₁ i) ^ 2) + (∑ j : Fin rd.VS.card, (c₂ j) ^ 2) from rfl, hV2]
    linarith
  have hmc := mcdiarmid_lower_tail_prod2
    (fun i => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
    (fun j =>
      have hq_le := rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)
      have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) := lt_of_lt_of_le (qTarget_pos c_step) hq_le
      bernProb (div_nonneg (qTarget_pos c_step).le hps_pos.le) ((div_le_one hps_pos).mpr hq_le))
    (fun x y => rd.Nprime (x, y) w) c₁ c₂ hc₁ hc₂ hd₁ hd₂ hδ hV_pos
  have hE : expVal (rd.PRound hc0 hΔ hε0 hε1) (fun q => rd.Nprime q w) = qTarget c_step * N :=
    rd.expVal_Nprime hc0 hΔ hε0 hε1 w
  calc cprob (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.Nprime p w ≤ qTarget c_step * N - δ)
      = cprob (rd.PRound hc0 hΔ hε0 hε1)
          (fun p => rd.Nprime p w ≤ expVal (rd.PRound hc0 hΔ hε0 hε1) (fun q => rd.Nprime q w) - δ) := by
          rw [hE]
    _ ≤ Real.exp (-2 * δ ^ 2 / Vtot) := hmc
    _ ≤ Real.exp (-2 * δ ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) := by
        apply Real.exp_le_exp.mpr
        have hnum : 0 ≤ 2 * δ ^ 2 := by positivity
        have hdiv := div_le_div_of_nonneg_left hnum hV_pos hV_le
        have h1 : -2 * δ ^ 2 / Vtot = -(2 * δ ^ 2 / Vtot) := by ring
        have h2 : -2 * δ ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N) = -(2 * δ ^ 2 / ((S.card : ℝ) * (Δ : ℝ) ^ 2 + N)) := by ring
        rw [h1, h2]; linarith

/-! ### 2. Covariance Bound & Variance `Z_w` -/

private lemma expVal_PW_pair {c_step : ℝ} (hc0 : 0 ≤ c_step)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    {v₁ v₂ : {v : V // v ∈ rd.VS}} (hne : v₁ ≠ v₂) :
    expVal (rd.PW hc0 hΔ)
      (fun w => ind (w (rd.vtxEquiv.symm v₁) = true) * ind (w (rd.vtxEquiv.symm v₂) = true)) =
      (qTarget c_step / rd.pSurv (rd.epsOf c_step) v₁) *
      (qTarget c_step / rd.pSurv (rd.epsOf c_step) v₂) := by
  set j₁ := rd.vtxEquiv.symm v₁
  set j₂ := rd.vtxEquiv.symm v₂
  have hjne : j₁ ≠ j₂ := fun h => hne (rd.vtxEquiv.symm.injective h)
  have h1 : expVal (rd.PW hc0 hΔ) (fun w => ind (w j₁ = true) * ind (w j₂ = true)) =
      cprob (rd.PW hc0 hΔ) (fun w => ∀ j : Fin rd.VS.card, (j = j₁ ∨ j = j₂) → w j = true) := by
    unfold cprob
    exact congrArg (expVal _) (funext fun w => by
      rw [← ind_and]; exact ind_congr ⟨fun ⟨a, b⟩ j hj => by rcases hj with rfl | rfl <;> assumption,
        fun h => ⟨h j₁ (Or.inl rfl), h j₂ (Or.inr rfl)⟩⟩)
  rw [h1]; unfold PW
  have hpr := cprob_finProdProb_forall
    (fun j : Fin rd.VS.card =>
      have hq_le := rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)
      have hps_pos : 0 < rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) := lt_of_lt_of_le (qTarget_pos c_step) hq_le
      bernProb (div_nonneg (qTarget_pos c_step).le hps_pos.le) ((div_le_one hps_pos).mpr hq_le))
    (fun j b => (j = j₁ ∨ j = j₂) → b = true)
  rw [hpr]
  have hfac : ∀ j : Fin rd.VS.card,
      cprob (bernProb (div_nonneg (qTarget_pos c_step).le
          (lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j))).le)
          ((div_le_one (lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j)))).mpr
            (rd.qTarget_le_pSurv hc0 hΔ (rd.vtxEquiv j))))
        (fun b => (j = j₁ ∨ j = j₂) → b = true) =
      if j = j₁ ∨ j = j₂ then qTarget c_step / rd.pSurv (rd.epsOf c_step) (rd.vtxEquiv j) else 1 := by
    intro j
    by_cases hj : j = j₁ ∨ j = j₂
    · rw [if_pos hj]
      rw [cprob_congr _ (q := fun b => b = true) (fun b => ⟨fun h => h hj, fun h _ => h⟩)]
      exact cprob_bern_true _ _
    · rw [if_neg hj]; unfold cprob
      have heq : (fun b => ind ((j = j₁ ∨ j = j₂) → b = true)) = fun _ => (1 : ℝ) :=
        funext fun _ => by unfold ind; exact if_pos (fun h => absurd h hj)
      rw [heq, expVal_const]
  simp_rw [hfac]
  rw [← Finset.prod_filter]
  have hfilt : (Finset.univ.filter fun j : Fin rd.VS.card => j = j₁ ∨ j = j₂) = {j₁, j₂} := by
    ext j; simp
  rw [hfilt, Finset.prod_pair hjne]
  simp [j₁, j₂]

private lemma factor_notAdj2_le {c_step : ℝ}
    (hε0 : 0 ≤ rd.epsOf c_step) (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    (v₁ v₂ : {v : V // v ∈ rd.VS}) (w' : Fin b) (hw' : w' ∈ S) :
    1 - rd.epsOf c_step * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
        (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N ≤
      (1 - rd.epsOf c_step * (degIn G (P w') v₁.1 : ℝ) / N) *
      (1 - rd.epsOf c_step * (degIn G (P w') v₂.1 : ℝ) / N) *
      Real.exp (2 * rd.epsOf c_step * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N) := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  set a := rd.epsOf c_step * (degIn G (P w') v₁.1 : ℝ) / N
  set b := rd.epsOf c_step * (degIn G (P w') v₂.1 : ℝ) / N
  set c := rd.epsOf c_step * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N
  have hd1 : (degIn G (P w') v₁.1 : ℝ) ≤ Δ := by
    exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) w' hw'
  have hd2 : (degIn G (P w') v₂.1 : ℝ) ≤ Δ := by
    exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) w' hw'
  have ha1 : a ≤ 1 / 4 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hε0) hN_pos.le).trans hεΔ1
  have hb1 : b ≤ 1 / 4 := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 hε0) hN_pos.le).trans hεΔ1
  have h := one_sub_union_le_prod_exp (by positivity : 0 ≤ a) ha1 (by positivity : 0 ≤ b) hb1 (by positivity : 0 ≤ c)
  have heq1 : a + b - c = rd.epsOf c_step * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
      (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N := by dsimp [a, b, c]; ring
  have heq2 : 2 * c = 2 * rd.epsOf c_step * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N := by dsimp [c]; ring
  rwa [heq1, heq2] at h

private lemma cov_indY_same_part {c_step : ℝ} (hc0 : 0 ≤ c_step) (hc1 : c_step ≤ 1 / 3)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    {v₁ v₂ : {v : V // v ∈ rd.VS}} (hne : v₁ ≠ v₂)
    (hsame : (rd.partOf v₁).1 = (rd.partOf v₂).1) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indY p v₁ * rd.indY p v₂) -
      ((1 - rd.epsOf c_step) * qTarget c_step) ^ 2 ≤
      rd.epsOf c_step + (4 * rd.epsOf c_step / N) * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) := by
  set ε := rd.epsOf c_step
  set q := qTarget c_step
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast rd.hD
  have hεD : ε * (D : ℝ) / N = c_step := by dsimp [ε, epsOf]; field_simp [hN_pos.ne', hD_pos.ne']
  set i0 := rd.partEquiv.symm (rd.partOf v₁)
  have hi2 : rd.partEquiv.symm (rd.partOf v₂) = i0 := congrArg rd.partEquiv.symm (Subtype.ext hsame.symm)
  have hsplit : (fun p : rd.XSpace × rd.WSpace => rd.indY p v₁ * rd.indY p v₂) =
      fun p => ind (∀ i : Fin rd.s, if i = i0 then p.1 i = none
          else ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) *
        (ind (p.2 (rd.vtxEquiv.symm v₁) = true) * ind (p.2 (rd.vtxEquiv.symm v₂) = true)) := by
    funext p; unfold indY
    rw [hi2, ← ind_and, show ((p.1 i0 = none ∧ survX rd p.1 v₁ ∧ p.2 (rd.vtxEquiv.symm v₁) = true) ∧
        (p.1 i0 = none ∧ survX rd p.1 v₂ ∧ p.2 (rd.vtxEquiv.symm v₂) = true)) ↔
      ((∀ i : Fin rd.s, if i = i0 then p.1 i = none else ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) ∧
        (p.2 (rd.vtxEquiv.symm v₁) = true ∧ p.2 (rd.vtxEquiv.symm v₂) = true)) by
      constructor
      · rintro ⟨⟨h0, hs1, w1⟩, ⟨_, hs2, w2⟩⟩
        refine ⟨fun i => ?_, w1, w2⟩
        by_cases hi : i = i0
        · subst hi; simp [h0]
        · simp only [hi, ↓reduceIte]
          have hne1 : (rd.partEquiv i).1 ≠ (rd.partOf v₁).1 := fun h => hi (rd.partEquiv.injective (Subtype.ext (by simpa [i0] using h)))
          intro u hu; exact ⟨hs1 i hne1 u hu, hs2 i (hsame ▸ hne1) u hu⟩
      · rintro ⟨h, w1, w2⟩
        have h0 : p.1 i0 = none := by simpa using h i0
        refine ⟨⟨h0, fun i hi u hu => ?_, w1⟩, ⟨h0, fun i hi u hu => ?_, w2⟩⟩
        · have hne' : i ≠ i0 := fun h' => hi (by subst h'; simp [i0])
          have hhi := h i; rw [if_neg hne'] at hhi; exact (hhi u hu).1
        · have hne' : i ≠ i0 := fun h' => hi (by subst h'; simp [i0, hsame])
          have hhi := h i; rw [if_neg hne'] at hhi; exact (hhi u hu).2]
    rw [ind_and, ind_and]
  rw [hsplit, PRound, expVal_prodProb2_mul (rd.PX hε0 hε1) (rd.PW hc0 hΔ)
    (fun x => ind (∀ i : Fin rd.s, if i = i0 then x i = none else ∀ u, x i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1))
    (fun w => ind (w (rd.vtxEquiv.symm v₁) = true) * ind (w (rd.vtxEquiv.symm v₂) = true)),
    rd.expVal_PW_pair hc0 hΔ hne]
  show cprob (rd.PX hε0 hε1) _ * _ - _ ≤ _
  unfold PX
  have hpr := cprob_finProdProb_forall
    (fun i : Fin rd.s => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
    (fun i ox => if i = i0 then ox = none else ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1)
  rw [hpr]
  have hfac : ∀ i : Fin rd.s,
      cprob (partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
        (fun ox => if i = i0 then ox = none else ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) =
      if i = i0 then 1 - ε
      else 1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
        (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N := by
    intro i; by_cases hi : i = i0
    · simp [hi, cprob_partChoice_none]
    · rw [if_neg hi, cprob_congr _ (q := fun ox => ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1)
        (fun ox => by simp [hi]), cprob_partChoice_notAdj2, rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2]
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [↓reduceIte]
  have hprod_le : ∏ i ∈ Finset.univ.erase i0,
      (if i = i0 then 1 - ε else 1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) +
        (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) - (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) ≤
      rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) := by
    have hstep : ∏ i ∈ Finset.univ.erase i0,
        (1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
          (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) ≤
        ∏ w' ∈ S.erase (rd.partOf v₁).1,
          ((1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) * (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) *
            Real.exp (2 * ε * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N)) := by
      calc _ = ∏ w' ∈ S.erase (rd.partOf v₁).1,
              (1 - ε * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
                (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N) := by
              refine Finset.prod_nbij (fun i : Fin rd.s => (rd.partEquiv i).1) ?_ ?_ ?_ ?_
              · intro i hi
                refine Finset.mem_erase.mpr ⟨fun heq => (mem_erase.mp hi).1
                  (rd.partEquiv.injective (Subtype.ext (by simpa [i0] using heq))), (rd.partEquiv i).2⟩
              · intro i₁ _ i₂ _ h; exact rd.partEquiv.injective (Subtype.ext h)
              · intro w' hw'
                rcases Finset.mem_erase.mp hw' with ⟨hwn, hwS⟩
                refine ⟨rd.partEquiv.symm ⟨w', hwS⟩, Finset.mem_erase.mpr ⟨fun h => hwn (by
                  have := congrArg (fun j => (rd.partEquiv j).1) h; simpa [i0] using this), mem_univ _⟩, by simp⟩
              · intro _ _; rfl
        _ ≤ _ := Finset.prod_le_prod (fun w' hw' => by
              have hwS := Finset.mem_of_mem_erase hw'
              have hd1 : (degIn G (P w') v₁.1 : ℝ) ≤ Δ := by
                exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) w' hwS
              have hd2 : (degIn G (P w') v₂.1 : ℝ) ≤ Δ := by
                exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) w' hwS
              have : ε * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
                  (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N ≤ 2 * (ε * (Δ : ℝ) / N) := by
                have hc0' : (0 : ℝ) ≤ codegIn G (P w') v₁.1 v₂.1 := Nat.cast_nonneg _
                calc _ ≤ ε * ((Δ : ℝ) + (Δ : ℝ)) / N :=
                      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hε0) hN_pos.le
                  _ = 2 * (ε * (Δ : ℝ) / N) := by ring
              linarith)
            (fun w' hw' => rd.factor_notAdj2_le hε0 hεΔ1 v₁ v₂ w' (Finset.mem_of_mem_erase hw'))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum] at hstep
    have hcs : ∑ w' ∈ S.erase (rd.partOf v₁).1, (2 * ε * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N) =
        2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N := by
      have hc := rd.codeg_erase_eq v₁ v₂
      rw [hsame.symm, Finset.erase_eq_of_notMem (Finset.notMem_erase _ _)] at hc
      have hcR : ∑ w' ∈ S.erase (rd.partOf v₁).1, (codegIn G (P w') v₁.1 v₂.1 : ℝ) =
          (codegIn G rd.VS v₁.1 v₂.1 : ℝ) := by exact_mod_cast hc
      calc _ = (2 * ε / N) * ∑ w' ∈ S.erase (rd.partOf v₁).1, (codegIn G (P w') v₁.1 v₂.1 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N := by rw [hcR]; ring
    rw [hcs] at hstep
    have hp2 : ∏ w' ∈ S.erase (rd.partOf v₁).1, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) = rd.pSurv ε v₂ := by
      unfold pSurv; rw [hsame]
    rw [hp2] at hstep
    calc _ = ∏ i ∈ Finset.univ.erase i0,
              (1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) +
                (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
                (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) :=
              Finset.prod_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
      _ ≤ rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) := hstep
  have hps1 : 0 < rd.pSurv ε v₁ := lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v₁)
  have hps2 : 0 < rd.pSurv ε v₂ := lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v₂)
  have hmain : (1 - ε) * (∏ i ∈ Finset.univ.erase i0,
      (if i = i0 then 1 - ε else 1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) +
        (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) - (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N)) *
      ((q / rd.pSurv ε v₁) * (q / rd.pSurv ε v₂)) ≤
      (1 - ε) * q ^ 2 * Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) := by
    have hmul := mul_le_mul_of_nonneg_left hprod_le (show 0 ≤ 1 - ε by linarith)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (show 0 ≤ (q / rd.pSurv ε v₁) * (q / rd.pSurv ε v₂) by
      exact mul_nonneg (div_nonneg (qTarget_pos c_step).le hps1.le) (div_nonneg (qTarget_pos c_step).le hps2.le))
    calc _ ≤ (1 - ε) * (rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N)) *
            ((q / rd.pSurv ε v₁) * (q / rd.pSurv ε v₂)) := hmul2
      _ = (1 - ε) * q ^ 2 * Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) := by
            field_simp [hps1.ne', hps2.ne']
  set Aexp := 2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N
  have hcodeg_le : (codegIn G rd.VS v₁.1 v₂.1 : ℝ) ≤ D := by
    have h1 : codegIn G rd.VS v₁.1 v₂.1 ≤ degIn G rd.VS v₁.1 :=
      Finset.card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1⟩
    exact_mod_cast h1.trans (rd.hdeg _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁))
  have hA1 : Aexp ≤ 1 := by
    have : Aexp ≤ 2 * (ε * (D : ℝ) / N) := by
      calc Aexp ≤ 2 * ε * (D : ℝ) / N :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcodeg_le (by positivity)) hN_pos.le
        _ = 2 * (ε * (D : ℝ) / N) := by ring
    linarith
  have he1 : Real.exp Aexp - 1 ≤ 2 * Aexp := exp_sub_one_le_two_mul (by positivity) hA1
  have hq1 : q ≤ 1 := qTarget_le_one hc0
  have hcoef : (1 - ε) * q ^ 2 ≤ 1 := by nlinarith [qTarget_pos c_step]
  have hstep1 : (1 - ε) * q ^ 2 * Real.exp Aexp - ((1 - ε) * q) ^ 2 =
      ε * (1 - ε) * q ^ 2 + (1 - ε) * q ^ 2 * (Real.exp Aexp - 1) := by ring
  have hstep2 : ε * (1 - ε) * q ^ 2 ≤ ε := by nlinarith
  have hstep3 : (1 - ε) * q ^ 2 * (Real.exp Aexp - 1) ≤ 2 * Aexp := by
    calc _ ≤ (1 - ε) * q ^ 2 * (2 * Aexp) :=
          mul_le_mul_of_nonneg_left he1 (mul_nonneg (by linarith) (sq_nonneg q))
      _ ≤ 1 * (2 * Aexp) := mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 2 * Aexp := one_mul _
  have h2A : 2 * Aexp = (4 * ε / N) * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) := by dsimp [Aexp]; ring
  linarith

private lemma cov_indY_diff_part {c_step : ℝ} (hc0 : 0 ≤ c_step) (hc1 : c_step ≤ 1 / 3)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) (hΔD : 4 * Δ ≤ D)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    {v₁ v₂ : {v : V // v ∈ rd.VS}} (hne : v₁ ≠ v₂)
    (hdiff : (rd.partOf v₁).1 ≠ (rd.partOf v₂).1) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indY p v₁ * rd.indY p v₂) -
      ((1 - rd.epsOf c_step) * qTarget c_step) ^ 2 ≤
      (4 * rd.epsOf c_step / N) * (2 * (Δ : ℝ) + (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) := by
  set ε := rd.epsOf c_step
  set q := qTarget c_step
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast rd.hD
  have hεD : ε * (D : ℝ) / N = c_step := by dsimp [ε, epsOf]; field_simp [hN_pos.ne', hD_pos.ne']
  set i₁ := rd.partEquiv.symm (rd.partOf v₁)
  set i₂ := rd.partEquiv.symm (rd.partOf v₂)
  have hi_ne : i₁ ≠ i₂ := fun h => hdiff (congrArg (fun j => (rd.partEquiv j).1) h |> fun e => by simpa [i₁, i₂] using e)
  have hsplit : (fun p : rd.XSpace × rd.WSpace => rd.indY p v₁ * rd.indY p v₂) =
      fun p => ind (∀ i : Fin rd.s,
          if i = i₁ then p.1 i = none ∧ ∀ u, p.1 i = some u → ¬ G.Adj v₂.1 u.1
          else if i = i₂ then p.1 i = none ∧ ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1
          else ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) *
        (ind (p.2 (rd.vtxEquiv.symm v₁) = true) * ind (p.2 (rd.vtxEquiv.symm v₂) = true)) := by
    funext p; unfold indY
    rw [← ind_and, show ((p.1 i₁ = none ∧ survX rd p.1 v₁ ∧ p.2 (rd.vtxEquiv.symm v₁) = true) ∧
        (p.1 i₂ = none ∧ survX rd p.1 v₂ ∧ p.2 (rd.vtxEquiv.symm v₂) = true)) ↔
      ((∀ i : Fin rd.s,
          if i = i₁ then p.1 i = none ∧ ∀ u, p.1 i = some u → ¬ G.Adj v₂.1 u.1
          else if i = i₂ then p.1 i = none ∧ ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1
          else ∀ u, p.1 i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) ∧
        (p.2 (rd.vtxEquiv.symm v₁) = true ∧ p.2 (rd.vtxEquiv.symm v₂) = true)) by
      constructor
      · rintro ⟨⟨h1, hs1, w1⟩, ⟨h2, hs2, w2⟩⟩
        refine ⟨fun i => ?_, w1, w2⟩
        by_cases ha : i = i₁
        · subst ha; simp [h1]
        · by_cases hb : i = i₂
          · subst hb; simp [ha, h2]
          · simp only [ha, hb, ↓reduceIte]
            have hne1 : (rd.partEquiv i).1 ≠ (rd.partOf v₁).1 := fun h => ha (rd.partEquiv.injective (Subtype.ext (by simpa [i₁] using h)))
            have hne2 : (rd.partEquiv i).1 ≠ (rd.partOf v₂).1 := fun h => hb (rd.partEquiv.injective (Subtype.ext (by simpa [i₂] using h)))
            intro u hu; exact ⟨hs1 i hne1 u hu, hs2 i hne2 u hu⟩
      · rintro ⟨h, w1, w2⟩
        have h1 : p.1 i₁ = none := by have hh := h i₁; rw [if_pos rfl] at hh; exact hh.1
        have h2 : p.1 i₂ = none := by have hh := h i₂; rw [if_neg hi_ne.symm, if_pos rfl] at hh; exact hh.1
        refine ⟨⟨h1, fun i hi u hu => ?_, w1⟩, ⟨h2, fun i hi u hu => ?_, w2⟩⟩
        · have ha : i ≠ i₁ := fun he => hi (by subst he; simp [i₁])
          by_cases hb : i = i₂
          · subst hb; have hh := h i₂; rw [if_neg hi_ne.symm, if_pos rfl] at hh; exact hh.2 u hu
          · have hh := h i; rw [if_neg ha, if_neg hb] at hh; exact (hh u hu).1
        · have hb : i ≠ i₂ := fun he => hi (by subst he; simp [i₂])
          by_cases ha : i = i₁
          · subst ha; have hh := h i₁; rw [if_pos rfl] at hh; exact hh.2 u hu
          · have hh := h i; rw [if_neg ha, if_neg hb] at hh; exact (hh u hu).2]
    rw [ind_and, ind_and]
  rw [hsplit, PRound, expVal_prodProb2_mul (rd.PX hε0 hε1) (rd.PW hc0 hΔ)
    (fun x => ind (∀ i : Fin rd.s,
      if i = i₁ then x i = none ∧ ∀ u, x i = some u → ¬ G.Adj v₂.1 u.1
      else if i = i₂ then x i = none ∧ ∀ u, x i = some u → ¬ G.Adj v₁.1 u.1
      else ∀ u, x i = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1))
    (fun w => ind (w (rd.vtxEquiv.symm v₁) = true) * ind (w (rd.vtxEquiv.symm v₂) = true)),
    rd.expVal_PW_pair hc0 hΔ hne]
  show cprob (rd.PX hε0 hε1) _ * _ - _ ≤ _
  unfold PX
  have hpr := cprob_finProdProb_forall
    (fun i : Fin rd.s => partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
    (fun i ox => if i = i₁ then ox = none ∧ ∀ u, ox = some u → ¬ G.Adj v₂.1 u.1
      else if i = i₂ then ox = none ∧ ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1
      else ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1)
  rw [hpr]
  have hfac : ∀ i : Fin rd.s,
      cprob (partChoiceProb (P (rd.partEquiv i).1) (rd.part_card_pos _) hε0 hε1)
        (fun ox => if i = i₁ then ox = none ∧ ∀ u, ox = some u → ¬ G.Adj v₂.1 u.1
          else if i = i₂ then ox = none ∧ ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1
          else ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1) =
      if i = i₁ then 1 - ε
      else if i = i₂ then 1 - ε
      else 1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
        (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N := by
    intro i
    by_cases ha : i = i₁
    · simp only [ha, ↓reduceIte]
      rw [cprob_congr _ (q := fun ox => ox = none) (fun ox => ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩)]
      exact cprob_partChoice_none _ _ _ _
    · by_cases hb : i = i₂
      · subst hb
        rw [if_neg hi_ne.symm, if_pos rfl, cprob_congr _ (q := fun ox => ox = none)
          (fun ox => by simp only [hi_ne.symm, ↓reduceIte]; exact ⟨fun h => h.1, fun h => ⟨h, by simp [h]⟩⟩)]
        exact cprob_partChoice_none _ _ _ _
      · rw [if_neg ha, if_neg hb, cprob_congr _ (q := fun ox => ∀ u, ox = some u → ¬ G.Adj v₁.1 u.1 ∧ ¬ G.Adj v₂.1 u.1)
          (fun ox => by simp [ha, hb]), cprob_partChoice_notAdj2, rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2]
  simp_rw [hfac]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  simp only [↓reduceIte]
  rw [← Finset.mul_prod_erase (Finset.univ.erase i₁) _ (Finset.mem_erase.mpr ⟨hi_ne.symm, mem_univ i₂⟩)]
  simp only [hi_ne.symm, ↓reduceIte]
  set rest := (Finset.univ.erase i₁).erase i₂
  set Srest := (S.erase (rd.partOf v₁).1).erase (rd.partOf v₂).1
  have hrest_le : ∏ i ∈ rest,
      (if i = i₁ then 1 - ε else if i = i₂ then 1 - ε else
        1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
          (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) ≤
      (∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N)) *
      (∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N)) *
      Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) := by
    have hstep : ∏ i ∈ rest,
        (1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
          (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) ≤
        ∏ w' ∈ Srest,
          ((1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) * (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) *
            Real.exp (2 * ε * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N)) := by
      calc _ = ∏ w' ∈ Srest,
              (1 - ε * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
                (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N) := by
              refine Finset.prod_nbij (fun i : Fin rd.s => (rd.partEquiv i).1) ?_ ?_ ?_ ?_
              · intro i hi
                have h2 : i ≠ i₂ := (mem_erase.mp hi).1
                have h1 : i ≠ i₁ := (mem_erase.mp (mem_erase.mp hi).2).1
                refine Finset.mem_erase.mpr ⟨fun he => h2 (rd.partEquiv.injective (Subtype.ext (by simpa [i₂] using he))),
                  Finset.mem_erase.mpr ⟨fun he => h1 (rd.partEquiv.injective (Subtype.ext (by simpa [i₁] using he))),
                    (rd.partEquiv i).2⟩⟩
              · intro i₁' _ i₂' _ h; exact rd.partEquiv.injective (Subtype.ext h)
              · intro w' hw'
                have h2 : w' ≠ (rd.partOf v₂).1 := (mem_erase.mp hw').1
                have h1 : w' ≠ (rd.partOf v₁).1 := (mem_erase.mp (mem_erase.mp hw').2).1
                have hwS : w' ∈ S := (mem_erase.mp (mem_erase.mp hw').2).2
                refine ⟨rd.partEquiv.symm ⟨w', hwS⟩, Finset.mem_erase.mpr ⟨fun he => h2 (by
                  have := congrArg (fun j => (rd.partEquiv j).1) he; simpa [i₂] using this),
                  Finset.mem_erase.mpr ⟨fun he => h1 (by
                    have := congrArg (fun j => (rd.partEquiv j).1) he; simpa [i₁] using this), mem_univ _⟩⟩, by simp⟩
              · intro _ _; rfl
        _ ≤ _ := Finset.prod_le_prod (fun w' hw' => by
              have hwS := mem_of_mem_erase (mem_of_mem_erase hw')
              have hd1 : (degIn G (P w') v₁.1 : ℝ) ≤ Δ := by
                exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) w' hwS
              have hd2 : (degIn G (P w') v₂.1 : ℝ) ≤ Δ := by
                exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) w' hwS
              have hc0' : (0 : ℝ) ≤ codegIn G (P w') v₁.1 v₂.1 := Nat.cast_nonneg _
              have : ε * ((degIn G (P w') v₁.1 : ℝ) + (degIn G (P w') v₂.1 : ℝ) -
                  (codegIn G (P w') v₁.1 v₂.1 : ℝ)) / N ≤ 2 * (ε * (Δ : ℝ) / N) := by
                calc _ ≤ ε * ((Δ : ℝ) + (Δ : ℝ)) / N :=
                      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hε0) hN_pos.le
                  _ = 2 * (ε * (Δ : ℝ) / N) := by ring
              linarith)
            (fun w' hw' => rd.factor_notAdj2_le hε0 hεΔ1 v₁ v₂ w' (mem_of_mem_erase (mem_of_mem_erase hw')))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← Real.exp_sum] at hstep
    have hcs : ∑ w' ∈ Srest, (2 * ε * (codegIn G (P w') v₁.1 v₂.1 : ℝ) / N) =
        2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N := by
      have hcR : ∑ w' ∈ Srest, (codegIn G (P w') v₁.1 v₂.1 : ℝ) =
          (codegIn G rd.VS v₁.1 v₂.1 : ℝ) := by exact_mod_cast rd.codeg_erase_eq v₁ v₂
      calc _ = (2 * ε / N) * ∑ w' ∈ Srest, (codegIn G (P w') v₁.1 v₂.1 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        _ = 2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N := by rw [hcR]; ring
    rw [hcs] at hstep
    calc _ = ∏ i ∈ rest, (1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) +
              (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
              (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N) :=
            Finset.prod_congr rfl fun i hi => by
              rw [if_neg (mem_erase.mp (mem_erase.mp hi).2).1, if_neg (mem_erase.mp hi).1]
      _ ≤ _ := hstep
  have hm1 : ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) ≤
      rd.pSurv ε v₁ * Real.exp (2 * ε * (Δ : ℝ) / N) := by
    have hmem2 : (rd.partOf v₂).1 ∈ S.erase (rd.partOf v₁).1 :=
      Finset.mem_erase.mpr ⟨hdiff.symm, (rd.partOf v₂).2⟩
    have hp : rd.pSurv ε v₁ = (1 - ε * (degIn G (P (rd.partOf v₂).1) v₁.1 : ℝ) / N) *
        ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) := by
      unfold pSurv; exact (Finset.mul_prod_erase _ _ hmem2).symm
    have hd : (degIn G (P (rd.partOf v₂).1) v₁.1 : ℝ) ≤ Δ := by
      exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) _ (rd.partOf v₂).2
    have hlow : Real.exp (-(2 * ε * (Δ : ℝ) / N)) ≤ 1 - ε * (degIn G (P (rd.partOf v₂).1) v₁.1 : ℝ) / N := by
      have hx : ε * (degIn G (P (rd.partOf v₂).1) v₁.1 : ℝ) / N ≤ ε * (Δ : ℝ) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hε0) hN_pos.le
      exact (Real.exp_le_exp.mpr (by linarith [show -(2 * ε * (Δ : ℝ) / N) = -2 * (ε * (Δ : ℝ) / N) by ring])).trans
        (exp_neg_two_mul_le_one_sub (by positivity) (by linarith))
    have hpn : 0 ≤ ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) :=
      Finset.prod_nonneg fun w' hw' => by
        have hd' : (degIn G (P w') v₁.1 : ℝ) ≤ Δ := by
          exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) _ (mem_of_mem_erase (mem_of_mem_erase hw'))
        have : ε * (degIn G (P w') v₁.1 : ℝ) / N ≤ ε * (Δ : ℝ) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hε0) hN_pos.le
        linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hpn) (Real.exp_pos (2 * ε * (Δ : ℝ) / N)).le
    rw [← hp] at this
    calc ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N)
        = (Real.exp (-(2 * ε * (Δ : ℝ) / N)) * Real.exp (2 * ε * (Δ : ℝ) / N)) *
            ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) := by rw [← Real.exp_add]; simp
      _ ≤ rd.pSurv ε v₁ * Real.exp (2 * ε * (Δ : ℝ) / N) := by linarith
  have hm2 : ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) ≤
      rd.pSurv ε v₂ * Real.exp (2 * ε * (Δ : ℝ) / N) := by
    have hswap : Srest = (S.erase (rd.partOf v₂).1).erase (rd.partOf v₁).1 := Finset.erase_right_comm
    have hmem1 : (rd.partOf v₁).1 ∈ S.erase (rd.partOf v₂).1 :=
      Finset.mem_erase.mpr ⟨hdiff, (rd.partOf v₁).2⟩
    have hp : rd.pSurv ε v₂ = (1 - ε * (degIn G (P (rd.partOf v₁).1) v₂.1 : ℝ) / N) *
        ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) := by
      unfold pSurv; rw [hswap]; exact (Finset.mul_prod_erase _ _ hmem1).symm
    have hd : (degIn G (P (rd.partOf v₁).1) v₂.1 : ℝ) ≤ Δ := by
      exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) _ (rd.partOf v₁).2
    have hlow : Real.exp (-(2 * ε * (Δ : ℝ) / N)) ≤ 1 - ε * (degIn G (P (rd.partOf v₁).1) v₂.1 : ℝ) / N := by
      have hx : ε * (degIn G (P (rd.partOf v₁).1) v₂.1 : ℝ) / N ≤ ε * (Δ : ℝ) / N :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hε0) hN_pos.le
      exact (Real.exp_le_exp.mpr (by linarith [show -(2 * ε * (Δ : ℝ) / N) = -2 * (ε * (Δ : ℝ) / N) by ring])).trans
        (exp_neg_two_mul_le_one_sub (by positivity) (by linarith))
    have hpn : 0 ≤ ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) :=
      Finset.prod_nonneg fun w' hw' => by
        have hd' : (degIn G (P w') v₂.1 : ℝ) ≤ Δ := by
          exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) _ (mem_of_mem_erase (mem_of_mem_erase hw'))
        have : ε * (degIn G (P w') v₂.1 : ℝ) / N ≤ ε * (Δ : ℝ) / N :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hε0) hN_pos.le
        linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlow hpn) (Real.exp_pos (2 * ε * (Δ : ℝ) / N)).le
    rw [← hp] at this
    calc ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N)
        = (Real.exp (-(2 * ε * (Δ : ℝ) / N)) * Real.exp (2 * ε * (Δ : ℝ) / N)) *
            ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N) := by rw [← Real.exp_add]; simp
      _ ≤ rd.pSurv ε v₂ * Real.exp (2 * ε * (Δ : ℝ) / N) := by linarith
  set Aexp := (2 * ε / N) * (2 * (Δ : ℝ) + (codegIn G rd.VS v₁.1 v₂.1 : ℝ))
  have hps1 : 0 < rd.pSurv ε v₁ := lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v₁)
  have hps2 : 0 < rd.pSurv ε v₂ := lt_of_lt_of_le (qTarget_pos c_step) (rd.qTarget_le_pSurv hc0 hΔ v₂)
  have hprod_bound : (∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N)) *
      (∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₂.1 : ℝ) / N)) *
      Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) ≤
      rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp Aexp := by
    have hp1n : 0 ≤ ∏ w' ∈ Srest, (1 - ε * (degIn G (P w') v₁.1 : ℝ) / N) :=
      Finset.prod_nonneg fun w' hw' => by
        have hd' : (degIn G (P w') v₁.1 : ℝ) ≤ Δ := by
          exact_mod_cast rd.hdeg_part _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁) _ (mem_of_mem_erase (mem_of_mem_erase hw'))
        have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hε0) hN_pos.le
        linarith
    have h12 := mul_le_mul hm1 hm2 (Finset.prod_nonneg fun w' hw' => by
      have hd' : (degIn G (P w') v₂.1 : ℝ) ≤ Δ := by
        exact_mod_cast rd.hdeg_part _ (rd.partOf v₂).2 _ (rd.mem_partOf v₂) _ (mem_of_mem_erase (mem_of_mem_erase hw'))
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd' hε0) hN_pos.le
      linarith) (mul_nonneg hps1.le (Real.exp_pos _).le)
    have h3 := mul_le_mul_of_nonneg_right h12 (Real.exp_pos (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N)).le
    have hexp_eq : Real.exp (2 * ε * (Δ : ℝ) / N) * Real.exp (2 * ε * (Δ : ℝ) / N) *
        Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) = Real.exp Aexp := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp [Aexp]; ring
    linarith [h3, show rd.pSurv ε v₁ * Real.exp (2 * ε * (Δ : ℝ) / N) *
        (rd.pSurv ε v₂ * Real.exp (2 * ε * (Δ : ℝ) / N)) *
        Real.exp (2 * ε * (codegIn G rd.VS v₁.1 v₂.1 : ℝ) / N) =
        rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp Aexp by rw [← hexp_eq]; ring]
  have hmain : (1 - ε) * ((1 - ε) * (∏ i ∈ rest,
      (if i = i₁ then 1 - ε else if i = i₂ then 1 - ε else
        1 - ε * ((degIn G (P (rd.partEquiv i).1) v₁.1 : ℝ) + (degIn G (P (rd.partEquiv i).1) v₂.1 : ℝ) -
          (codegIn G (P (rd.partEquiv i).1) v₁.1 v₂.1 : ℝ)) / N))) *
      ((q / rd.pSurv ε v₁) * (q / rd.pSurv ε v₂)) ≤
      ((1 - ε) * q) ^ 2 * Real.exp Aexp := by
    have htot := hrest_le.trans hprod_bound
    have hm := mul_le_mul_of_nonneg_left htot (show 0 ≤ (1 - ε) * (1 - ε) by positivity)
    have hm' := mul_le_mul_of_nonneg_right hm (mul_nonneg (div_nonneg (qTarget_pos c_step).le hps1.le)
      (div_nonneg (qTarget_pos c_step).le hps2.le))
    calc _ ≤ (1 - ε) * (1 - ε) * (rd.pSurv ε v₁ * rd.pSurv ε v₂ * Real.exp Aexp) *
            ((q / rd.pSurv ε v₁) * (q / rd.pSurv ε v₂)) := by linarith
      _ = ((1 - ε) * q) ^ 2 * Real.exp Aexp := by field_simp [hps1.ne', hps2.ne']
  have hcodeg_le : (codegIn G rd.VS v₁.1 v₂.1 : ℝ) ≤ D := by
    have h1 : codegIn G rd.VS v₁.1 v₂.1 ≤ degIn G rd.VS v₁.1 :=
      Finset.card_le_card fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, (mem_filter.mp hz).2.1⟩
    exact_mod_cast h1.trans (rd.hdeg _ (rd.partOf v₁).2 _ (rd.mem_partOf v₁))
  have hΔD_R : 4 * (Δ : ℝ) ≤ D := by exact_mod_cast hΔD
  have hA1 : Aexp ≤ 1 := by
    have hsum : 2 * (Δ : ℝ) + (codegIn G rd.VS v₁.1 v₂.1 : ℝ) ≤ (3 / 2 : ℝ) * D := by linarith
    calc Aexp ≤ (2 * ε / N) * ((3 / 2 : ℝ) * D) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 3 * (ε * (D : ℝ) / N) := by ring
      _ = 3 * c_step := by rw [hεD]
      _ ≤ 1 := by linarith
  have he1 : Real.exp Aexp - 1 ≤ 2 * Aexp := exp_sub_one_le_two_mul (by positivity) hA1
  have hcoeff : ((1 - ε) * q) ^ 2 ≤ 1 := by
    have : 0 ≤ (1 - ε) * q := mul_nonneg (by linarith) (qTarget_pos c_step).le
    have : (1 - ε) * q ≤ 1 := by nlinarith [qTarget_le_one hc0]
    nlinarith
  have h2A : 2 * Aexp = (4 * ε / N) * (2 * (Δ : ℝ) + (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) := by
    dsimp [Aexp]; ring
  calc _ ≤ ((1 - ε) * q) ^ 2 * Real.exp Aexp - ((1 - ε) * q) ^ 2 := by linarith
    _ = ((1 - ε) * q) ^ 2 * (Real.exp Aexp - 1) := by ring
    _ ≤ ((1 - ε) * q) ^ 2 * (2 * Aexp) := mul_le_mul_of_nonneg_left he1 (sq_nonneg _)
    _ ≤ 1 * (2 * Aexp) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (4 * ε / N) * (2 * (Δ : ℝ) + (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) := by rw [one_mul, h2A]

lemma cov_indY_le {c_step : ℝ} (hc0 : 0 ≤ c_step) (hc1 : c_step ≤ 1 / 3)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) (hΔD : 4 * Δ ≤ D)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    (v₁ v₂ : {v : V // v ∈ rd.VS}) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.indY p v₁ * rd.indY p v₂) -
      ((1 - rd.epsOf c_step) * qTarget c_step) ^ 2 ≤
    if v₁ = v₂ then 1
    else (if (rd.partOf v₁).1 = (rd.partOf v₂).1 then rd.epsOf c_step else 0) +
      (4 * rd.epsOf c_step / N) *
        ((if (rd.partOf v₁).1 = (rd.partOf v₂).1 then (0 : ℝ) else 2 * Δ) +
          (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) := by
  by_cases heq : v₁ = v₂
  · subst heq; rw [if_pos rfl]
    have hsq : (fun p => rd.indY p v₁ * rd.indY p v₁) = fun p => rd.indY p v₁ :=
      funext fun p => ind_sq _
    rw [hsq, rd.expVal_indY hc0 hΔ hε0 hε1 v₁]
    nlinarith [sq_nonneg ((1 - rd.epsOf c_step) * qTarget c_step),
      qTarget_le_one hc0, qTarget_pos c_step]
  · rw [if_neg heq]
    by_cases hsame : (rd.partOf v₁).1 = (rd.partOf v₂).1
    · simp only [hsame, ↓reduceIte, zero_add]
      exact rd.cov_indY_same_part hc0 hc1 hΔ hε0 hε1 hεΔ1 heq hsame
    · simp only [hsame, ↓reduceIte, zero_add]
      exact rd.cov_indY_diff_part hc0 hc1 hΔ hΔD hε0 hε1 hεΔ1 heq hsame

/-- Variance bound for `Z_w = ∑_{u ∈ P w} (Term1(u) - μ_1(u))^2`. -/
theorem expVal_Zw_le {c_step : ℝ} (hc0 : 0 ≤ c_step) (hc1 : c_step ≤ 1 / 3)
    (hΔ : c_step * (Δ : ℝ) / D ≤ 1 / 1000000) (hΔD : 4 * Δ ≤ D)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (hεΔ1 : rd.epsOf c_step * (Δ : ℝ) / N ≤ 1 / 4)
    (w : {w : Fin b // w ∈ S}) :
    expVal (rd.PRound hc0 hΔ hε0 hε1) (fun p => rd.Zw p c_step w) ≤
      (N : ℝ) * ((D : ℝ) + rd.epsOf c_step * (Δ : ℝ) * (D : ℝ) +
        (4 * rd.epsOf c_step / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ))) := by
  set ε := rd.epsOf c_step
  set q := qTarget c_step
  set μ := (1 - ε) * q
  set PR := rd.PRound hc0 hΔ hε0 hε1
  have hvar_u : ∀ u ∈ P w.1,
      expVal PR (fun p => (rd.term1 p w u - μ * (degIn G rd.VS u : ℝ)) ^ 2) ≤
      (D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
        (4 * ε / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ)) := by
    intro u hu
    let Nu := rd.VS.attach.filter (fun v => (rd.partOf v).1 ≠ w.1 ∧ G.Adj u v.1)
    have hNu_card : Nu.card = degIn G rd.VS u := by
      unfold degIn
      refine Finset.card_nbij (fun v => v.1) ?_ ?_ ?_
      · intro v hv; exact mem_filter.mpr ⟨v.2, (mem_filter.mp hv).2.2⟩
      · intro v₁ _ v₂ _ h; exact Subtype.ext h
      · intro z hz
        rcases mem_filter.mp hz with ⟨hzV, hadj⟩
        refine ⟨⟨z, hzV⟩, mem_filter.mpr ⟨mem_attach _ _, ?_, hadj⟩, rfl⟩
        intro heq; exact rd.hindep w.1 w.2 u hu z (heq ▸ rd.mem_partOf ⟨z, hzV⟩) hadj
    have hdeg_u : (degIn G rd.VS u : ℝ) ≤ D := by exact_mod_cast rd.hdeg w.1 w.2 u hu
    have hexp_var : expVal PR (fun p => (rd.term1 p w u - μ * (degIn G rd.VS u : ℝ)) ^ 2) =
        ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (expVal PR (fun p => rd.indY p v₁ * rd.indY p v₂) - μ ^ 2) := by
      have hm_eq : expVal PR (fun p => rd.term1 p w u) = μ * (degIn G rd.VS u : ℝ) :=
        rd.expVal_term1 hc0 hΔ hε0 hε1 w hu
      have hsq : ∀ p, (rd.term1 p w u - μ * (degIn G rd.VS u : ℝ)) ^ 2 =
          (rd.term1 p w u) ^ 2 - 2 * (μ * (degIn G rd.VS u : ℝ)) * rd.term1 p w u +
            (μ * (degIn G rd.VS u : ℝ)) ^ 2 := fun p => by ring
      simp_rw [hsq]
      rw [expVal_add, expVal_sub, expVal_const_mul, expVal_const, hm_eq]
      have hT2 : expVal PR (fun p => (rd.term1 p w u) ^ 2) =
          ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, expVal PR (fun p => rd.indY p v₁ * rd.indY p v₂) := by
        have h1 : ∀ p, (rd.term1 p w u) ^ 2 = ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, rd.indY p v₁ * rd.indY p v₂ := by
          intro p; unfold term1; rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun v₁ _ => Finset.mul_sum _ _ _
        simp_rw [h1]; unfold expVal; simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v₁ _ => Finset.sum_comm
      rw [hT2]
      have hsub_eq : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (expVal PR (fun p => rd.indY p v₁ * rd.indY p v₂) - μ ^ 2) =
          (∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, expVal PR (fun p => rd.indY p v₁ * rd.indY p v₂)) -
          (Nu.card : ℝ) ^ 2 * μ ^ 2 := by
        simp_rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; ring
      rw [hsub_eq, hNu_card]; ring
    rw [hexp_var]
    have hcov := Finset.sum_le_sum fun v₁ (_ : v₁ ∈ Nu) =>
      Finset.sum_le_sum fun v₂ (_ : v₂ ∈ Nu) =>
        rd.cov_indY_le hc0 hc1 hΔ hΔD hε0 hε1 hεΔ1 v₁ v₂
    have hdiag : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (if v₁ = v₂ then (1 : ℝ) else 0) ≤ (D : ℝ) := by
      have : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (if v₁ = v₂ then (1 : ℝ) else 0) = (Nu.card : ℝ) := by
        calc _ = ∑ v₁ ∈ Nu, (1 : ℝ) := Finset.sum_congr rfl fun v₁ hv₁ => by
              rw [Finset.sum_ite_eq Nu v₁ (fun _ => (1 : ℝ)), if_pos hv₁]
          _ = (Nu.card : ℝ) := by simp
      rw [this, hNu_card]; exact hdeg_u
    have hsame_s : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
        (if v₁ = v₂ then (0 : ℝ) else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0) ≤
        ε * (Δ : ℝ) * (D : ℝ) := by
      have h1 : ∀ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
          (if v₁ = v₂ then (0 : ℝ) else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0) ≤
          ε * (Δ : ℝ) := by
        intro v₁ _
        calc ∑ v₂ ∈ Nu, (if v₁ = v₂ then (0 : ℝ) else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0)
              ≤ ∑ v₂ ∈ Nu, (if (rd.partOf v₂).1 = (rd.partOf v₁).1 then ε else 0) := by
              refine Finset.sum_le_sum fun v₂ _ => ?_
              by_cases he : v₁ = v₂
              · rw [if_pos he]
                have hs : (rd.partOf v₂).1 = (rd.partOf v₁).1 := by rw [he]
                rw [if_pos hs]; exact hε0
              · rw [if_neg he]
                by_cases hs : (rd.partOf v₁).1 = (rd.partOf v₂).1
                · rw [if_pos hs, if_pos hs.symm]
                · rw [if_neg hs, if_neg (Ne.symm hs)]
          _ = ∑ v₂ ∈ Nu.filter (fun v₂ => (rd.partOf v₂).1 = (rd.partOf v₁).1), ε :=
              (Finset.sum_filter _ _).symm
          _ = ((Nu.filter (fun v₂ => (rd.partOf v₂).1 = (rd.partOf v₁).1)).card : ℝ) * ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Δ : ℝ) * ε := by
              refine mul_le_mul_of_nonneg_right ?_ hε0
              have hc : (Nu.filter (fun v₂ => (rd.partOf v₂).1 = (rd.partOf v₁).1)).card ≤
                  degIn G (P (rd.partOf v₁).1) u := by
                unfold degIn
                refine Finset.card_le_card_of_injOn (fun v => v.1) ?_ ?_
                · intro v hv
                  rcases mem_filter.mp hv with ⟨hvN, hvp⟩
                  exact mem_filter.mpr ⟨hvp ▸ rd.mem_partOf v, (mem_filter.mp hvN).2.2⟩
                · intro v₁' _ v₂' _ h; exact Subtype.ext h
              exact_mod_cast hc.trans (rd.hdeg_part w.1 w.2 u hu _ (rd.partOf v₁).2)
          _ = ε * (Δ : ℝ) := by ring
      calc _ ≤ ∑ _v₁ ∈ Nu, (ε * (Δ : ℝ)) := Finset.sum_le_sum h1
        _ = (Nu.card : ℝ) * (ε * (Δ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (D : ℝ) * (ε * (Δ : ℝ)) := mul_le_mul_of_nonneg_right (hNu_card ▸ hdeg_u) (by positivity)
        _ = ε * (Δ : ℝ) * (D : ℝ) := by ring
    have hdiff_s : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
        (if v₁ = v₂ then (0 : ℝ) else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then (0 : ℝ) else 2 * (Δ : ℝ)) ≤
        2 * (Δ : ℝ) * (D : ℝ) ^ 2 := by
      calc _ ≤ ∑ _v₁ ∈ Nu, ∑ _v₂ ∈ Nu, (2 * (Δ : ℝ)) :=
            Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => by
              split_ifs
              · positivity
              · positivity
              · exact le_refl _
        _ = 2 * (Δ : ℝ) * (Nu.card : ℝ) ^ 2 := by
            simp_rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 2 * (Δ : ℝ) * (D : ℝ) ^ 2 := by
            rw [hNu_card]
            have hsq : (degIn G rd.VS u : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
              nlinarith [hdeg_u, Nat.cast_nonneg (α := ℝ) (degIn G rd.VS u)]
            exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hcodeg_s : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
        (if v₁ = v₂ then (0 : ℝ) else (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) ≤
        (D : ℝ) ^ 2 + (Q_max : ℝ) := by
      have hc_nat : ∑ v₁ ∈ rd.VS.filter (G.Adj u),
          ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase v₁, codegIn G rd.VS v₁ v₂ ≤
          D ^ 2 + Q_max := by
        have h1 := rd.sum_codeg_nbr_le u
        have h2 : (degIn G rd.VS u) ^ 2 ≤ D ^ 2 := Nat.pow_le_pow_left (rd.hdeg w.1 w.2 u hu) 2
        have h3 : c4Count G rd.VS u ≤ Q_max := rd.hc4 w.1 w.2 u hu
        exact h1.trans (Nat.add_le_add h2 h3)
      have hle_eq : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (if v₁ = v₂ then 0 else codegIn G rd.VS v₁.1 v₂.1) ≤
          ∑ v₁ ∈ rd.VS.filter (G.Adj u),
            ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase v₁, codegIn G rd.VS v₁ v₂ := by
        have hmap : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (if v₁ = v₂ then 0 else codegIn G rd.VS v₁.1 v₂.1) =
            ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu.erase v₁, codegIn G rd.VS v₁.1 v₂.1 := by
          refine Finset.sum_congr rfl fun v₁ hv₁ => ?_
          rw [← Finset.sum_erase_add Nu _ hv₁, if_pos rfl, add_zero]
          refine Finset.sum_congr rfl fun v₂ hv₂ => if_neg (mem_erase.mp hv₂).1.symm
        rw [hmap]
        calc _ ≤ ∑ v₁ ∈ Nu, ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase v₁.1, codegIn G rd.VS v₁.1 v₂ := by
              refine Finset.sum_le_sum fun v₁ _ => ?_
              have hinj : (Nu.erase v₁).image Subtype.val ⊆ (rd.VS.filter (G.Adj u)).erase v₁.1 := by
                intro z hz; rcases Finset.mem_image.mp hz with ⟨v₂, hv₂, rfl⟩
                exact mem_erase.mpr ⟨fun h => (mem_erase.mp hv₂).1 (Subtype.ext h),
                  mem_filter.mpr ⟨v₂.2, (mem_filter.mp (mem_erase.mp hv₂).2).2.2⟩⟩
              rw [← Finset.sum_image (f := fun z => codegIn G rd.VS v₁.1 z)
                (fun a _ b _ h => Subtype.ext h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => Nat.zero_le _
          _ ≤ ∑ v₁ ∈ rd.VS.filter (G.Adj u),
                ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase v₁, codegIn G rd.VS v₁ v₂ := by
              have hinj : Nu.image Subtype.val ⊆ rd.VS.filter (G.Adj u) := by
                intro z hz; rcases Finset.mem_image.mp hz with ⟨v₁, hv₁, rfl⟩
                exact mem_filter.mpr ⟨v₁.2, (mem_filter.mp hv₁).2.2⟩
              rw [← Finset.sum_image (f := fun z => ∑ v₂ ∈ (rd.VS.filter (G.Adj u)).erase z, codegIn G rd.VS z v₂)
                (fun a _ b _ h => Subtype.ext h)]
              exact Finset.sum_le_sum_of_subset_of_nonneg hinj fun _ _ _ => Nat.zero_le _
      have : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, (if v₁ = v₂ then (0 : ℝ) else (codegIn G rd.VS v₁.1 v₂.1 : ℝ)) =
          ((∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, if v₁ = v₂ then 0 else codegIn G rd.VS v₁.1 v₂.1) : ℝ) := by
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
      rw [this]; exact_mod_cast hle_eq.trans hc_nat
    have hsplit_rhs : ∀ v₁ v₂ : {v : V // v ∈ rd.VS},
        (if v₁ = v₂ then (1 : ℝ)
          else (if (rd.partOf v₁).1 = (rd.partOf v₂).1 then rd.epsOf c_step else 0) +
            (4 * rd.epsOf c_step / N) * ((if (rd.partOf v₁).1 = (rd.partOf v₂).1 then (0 : ℝ) else 2 * Δ) +
              (codegIn G rd.VS v₁.1 v₂.1 : ℝ))) =
        (if v₁ = v₂ then 1 else 0) +
        (if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then rd.epsOf c_step else 0) +
        (4 * rd.epsOf c_step / N) * ((if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then 0 else 2 * (Δ : ℝ)) +
          (if v₁ = v₂ then 0 else (codegIn G rd.VS v₁.1 v₂.1 : ℝ))) := fun v₁ v₂ => by
      by_cases h : v₁ = v₂ <;> simp [h]
    simp_rw [hsplit_rhs] at hcov
    change _ ≤ ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
        ((if v₁ = v₂ then (1 : ℝ) else 0) +
          (if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0) +
          (4 * ε / N) * ((if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then 0 else 2 * (Δ : ℝ)) +
            (if v₁ = v₂ then 0 else (codegIn G rd.VS v₁.1 v₂.1 : ℝ)))) at hcov
    have hsum_rhs : ∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu,
        ((if v₁ = v₂ then (1 : ℝ) else 0) +
          (if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0) +
          (4 * ε / N) * ((if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then 0 else 2 * (Δ : ℝ)) +
            (if v₁ = v₂ then 0 else (codegIn G rd.VS v₁.1 v₂.1 : ℝ)))) =
        (∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, if v₁ = v₂ then (1 : ℝ) else 0) +
        (∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then ε else 0) +
        (4 * ε / N) * ((∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, if v₁ = v₂ then 0 else if (rd.partOf v₁).1 = (rd.partOf v₂).1 then 0 else 2 * (Δ : ℝ)) +
          (∑ v₁ ∈ Nu, ∑ v₂ ∈ Nu, if v₁ = v₂ then 0 else (codegIn G rd.VS v₁.1 v₂.1 : ℝ))) := by
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
    rw [hsum_rhs] at hcov
    have hc4_nn : 0 ≤ 4 * ε / N := by positivity
    nlinarith
  unfold Zw
  have hswap : expVal PR (fun p => ∑ u ∈ P w.1, (rd.term1 p w u - μ * (degIn G rd.VS u : ℝ)) ^ 2) =
      ∑ u ∈ P w.1, expVal PR (fun p => (rd.term1 p w u - μ * (degIn G rd.VS u : ℝ)) ^ 2) := by
    unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  calc _ ≤ ∑ _u ∈ P w.1, ((D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
            (4 * ε / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ))) :=
          Finset.sum_le_sum hvar_u
    _ = (N : ℝ) * ((D : ℝ) + ε * (Δ : ℝ) * (D : ℝ) +
          (4 * ε / N) * (2 * (Δ : ℝ) * (D : ℝ) ^ 2 + (D : ℝ) ^ 2 + (Q_max : ℝ))) := by
        rw [Finset.sum_const, rd.hcard w.1 w.2, nsmul_eq_mul]

/-! ### 3. 4-Case 3rd-Moment Bound (`T2_3`) -/

private lemma cprob_eqOn_pair {c_step : ℝ}
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (Q : Finset (Fin rd.s)) (f : rd.XSpace)
    {i j : Fin rd.s} (hij : j ≠ i)
    (v : {a : V // a ∈ P (rd.partEquiv i).1})
    (z : {a : V // a ∈ P (rd.partEquiv j).1}) :
    cprob (rd.PX hε0 hε1) (fun x => (∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z) =
      cprob (rd.PX hε0 hε1) (fun x => ∀ p ∈ Q, x p = f p) *
      (if i ∈ Q then ind (f i = some v) else rd.epsOf c_step / N) *
      (if j ∈ Q then ind (f j = some z) else rd.epsOf c_step / N) := by
  set ε := rd.epsOf c_step
  have hQ_eq : cprob (rd.PX hε0 hε1) (fun x => ∀ p ∈ Q, x p = f p) =
      ∏ p ∈ Q, (partChoiceProb (P (rd.partEquiv p).1) (rd.part_card_pos _) hε0 hε1).w (f p) :=
    cprob_finProdProb_eqOn _ Q f
  by_cases hci : i ∈ Q ∧ f i ≠ some v
  · have hL : cprob (rd.PX hε0 hε1) (fun x => (∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z) = 0 := by
      unfold cprob
      have : (fun x : rd.XSpace => ind ((∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z)) = fun _ => 0 :=
        funext fun x => by
          unfold ind; refine if_neg fun ⟨hQ, hv, _⟩ => hci.2 ((hQ i hci.1).symm.trans hv)
      rw [this, expVal_const]
    rw [hL, if_pos hci.1]; unfold ind; rw [if_neg hci.2]; ring
  · by_cases hcj : j ∈ Q ∧ f j ≠ some z
    · have hL : cprob (rd.PX hε0 hε1) (fun x => (∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z) = 0 := by
        unfold cprob
        have : (fun x : rd.XSpace => ind ((∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z)) = fun _ => 0 :=
          funext fun x => by
            unfold ind; refine if_neg fun ⟨hQ, _, hz⟩ => hcj.2 ((hQ j hcj.1).symm.trans hz)
        rw [this, expVal_const]
      rw [hL, if_pos hcj.1]; unfold ind; rw [if_neg hcj.2]; ring
    · let f' : rd.XSpace := Function.update (Function.update f i (some v)) j (some z)
      have hiff : ∀ x : rd.XSpace,
          ((∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z) ↔
          (∀ p ∈ insert j (insert i Q), x p = f' p) := by
        intro x; constructor
        · rintro ⟨hQ, hv, hz⟩ p hp
          simp only [mem_insert] at hp
          rcases hp with rfl | rfl | hpQ
          · simp [f', hz]
          · simp [f', Function.update_of_ne hij.symm, hv]
          · by_cases hpj : p = j
            · subst hpj; simp [f', hz]
            · by_cases hpi : p = i
              · subst hpi; simp [f', Function.update_of_ne hij.symm, hv]
              · simp [f', Function.update_of_ne hpj, Function.update_of_ne hpi, hQ p hpQ]
        · intro h
          refine ⟨fun p hpQ => ?_, ?_, ?_⟩
          · have hp := h p (mem_insert_of_mem (mem_insert_of_mem hpQ))
            by_cases hpj : p = j
            · rw [hpj] at hp ⊢
              have hf : f j = some z := by by_contra hne; exact hcj ⟨hpj ▸ hpQ, hne⟩
              simpa [f', hf] using hp
            · by_cases hpi : p = i
              · rw [hpi] at hp ⊢
                have hf : f i = some v := by by_contra hne; exact hci ⟨hpi ▸ hpQ, hne⟩
                simpa [f', Function.update_of_ne hij.symm, hf] using hp
              · simpa [f', Function.update_of_ne hpj, Function.update_of_ne hpi] using hp
          · simpa [f', Function.update_of_ne hij.symm] using h i (mem_insert_of_mem (mem_insert_self i Q))
          · simpa [f'] using h j (mem_insert_self j (insert i Q))
      rw [cprob_congr _ hiff]; unfold PX
      rw [cprob_finProdProb_eqOn _ (insert j (insert i Q)) f', ← PX, hQ_eq]
      let wt (p : Fin rd.s) (o : Option {a : V // a ∈ P (rd.partEquiv p).1}) : ℝ :=
        (partChoiceProb (P (rd.partEquiv p).1) (rd.part_card_pos _) hε0 hε1).w o
      have hwt_same : ∀ p ∈ Q, wt p (f' p) = wt p (f p) := by
        intro p hpQ
        by_cases hpj : p = j
        · rw [hpj]; have hf : f j = some z := by by_contra h; exact hcj ⟨hpj ▸ hpQ, h⟩
          simp [f', hf]
        · by_cases hpi : p = i
          · rw [hpi]; have hf : f i = some v := by by_contra h; exact hci ⟨hpi ▸ hpQ, h⟩
            simp [f', Function.update_of_ne hij.symm, hf]
          · simp [f', Function.update_of_ne hpj, Function.update_of_ne hpi]
      have hwti : wt i (f' i) = ε / N := by
        simp [wt, f', Function.update_of_ne hij.symm, partChoiceProb, rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2]
      have hwtj : wt j (f' j) = ε / N := by
        simp [wt, f', partChoiceProb, rd.hcard (rd.partEquiv j).1 (rd.partEquiv j).2]
      show ∏ p ∈ insert j (insert i Q), wt p (f' p) =
        (∏ p ∈ Q, wt p (f p)) *
          (if i ∈ Q then ind (f i = some v) else ε / N) *
          (if j ∈ Q then ind (f j = some z) else ε / N)
      by_cases hiQ : i ∈ Q <;> by_cases hjQ : j ∈ Q
      · have hfi : f i = some v := by by_contra h; exact hci ⟨hiQ, h⟩
        have hfj : f j = some z := by by_contra h; exact hcj ⟨hjQ, h⟩
        rw [Finset.insert_eq_of_mem hiQ, Finset.insert_eq_of_mem hjQ, if_pos hiQ, if_pos hjQ]
        unfold ind; rw [if_pos hfi, if_pos hfj, mul_one, mul_one]
        exact Finset.prod_congr rfl hwt_same
      · have hfi : f i = some v := by by_contra h; exact hci ⟨hiQ, h⟩
        rw [Finset.insert_eq_of_mem hiQ, Finset.prod_insert hjQ, if_pos hiQ, if_neg hjQ]
        unfold ind; rw [if_pos hfi, mul_one, hwtj, Finset.prod_congr rfl hwt_same]; ring
      · have hfj : f j = some z := by by_contra h; exact hcj ⟨hjQ, h⟩
        have hswap_ins : insert j (insert i Q) = insert i Q :=
          Finset.insert_eq_of_mem (mem_insert_of_mem hjQ)
        rw [hswap_ins, Finset.prod_insert hiQ, if_neg hiQ, if_pos hjQ]
        unfold ind; rw [if_pos hfj, mul_one, hwti, Finset.prod_congr rfl hwt_same]; ring
      · have hj_not : j ∉ insert i Q := by simp [hij, hjQ]
        rw [Finset.prod_insert hj_not, Finset.prod_insert hiQ, if_neg hiQ, if_neg hjQ,
          hwtj, hwti, Finset.prod_congr rfl hwt_same]; ring

private lemma eval_t2_step_le {c_step : ℝ}
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (w : {w : Fin b // w ∈ S}) {u : V} (hu : u ∈ P w.1)
    (Q : Finset (Fin rd.s)) (f : rd.XSpace) :
    expVal (rd.PX hε0 hε1) (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) ≤
      cprob (rd.PX hε0 hε1) (fun x => ∀ p ∈ Q, x p = f p) *
        (rd.epsOf c_step * c_step * (D : ℝ) +
          2 * (Q.card : ℝ) * c_step * (Δ : ℝ) + (Q.card : ℝ) ^ 2 * (Δ : ℝ)) := by
  set ε := rd.epsOf c_step
  set PX' := rd.PX hε0 hε1
  set pQ := cprob PX' (fun x => ∀ p ∈ Q, x p = f p)
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast rd.hN
  have hD_pos : (0 : ℝ) < D := by exact_mod_cast rd.hD
  have hεD : ε * (D : ℝ) / N = c_step := by dsimp [ε, epsOf]; field_simp [hN_pos.ne', hD_pos.ne']
  have hlin : expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) =
      pQ * ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1),
        (degIn G (P (rd.partEquiv i).1) u : ℝ) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
            ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
              ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                if G.Adj v.1 z.1 then
                  (if i ∈ Q then ind (f i = some v) else ε / N) *
                  (if j ∈ Q then ind (f j = some z) else ε / N)
                else 0 := by
    unfold term2Tilde
    simp_rw [Finset.mul_sum]
    rw [expVal_finset_sum PX']
    simp_rw [expVal_finset_sum PX']
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : j ≠ i := (mem_filter.mp hj).2
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => ?_
    have hpull1 : expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) *
        ((degIn G (P (rd.partEquiv i).1) u : ℝ) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z))) =
        (degIn G (P (rd.partEquiv i).1) u : ℝ) *
        expVal PX' (fun x => ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * ind (∀ p ∈ Q, x p = f p)) := by
      rw [← expVal_const_mul]; exact congrArg (expVal PX') (funext fun x => by ring)
    rw [hpull1]
    by_cases hadj : G.Adj v.1 z.1
    · rw [if_pos hadj]
      have hpr := rd.cprob_eqOn_pair hε0 hε1 Q f hij v z
      have heq_f : expVal PX' (fun x => ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * ind (∀ p ∈ Q, x p = f p)) =
          cprob PX' (fun x => (∀ p ∈ Q, x p = f p) ∧ x i = some v ∧ x j = some z) := by
        unfold cprob; exact congrArg (expVal PX') (funext fun x => by
          rw [← ind_and]
          exact ind_congr ⟨fun ⟨⟨_, h2, h3⟩, h1⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨hadj, h2, h3⟩, h1⟩⟩)
      rw [heq_f, hpr]; ring
    · rw [if_neg hadj, mul_zero, mul_zero]
      have heq0 : (fun x : rd.XSpace => ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * ind (∀ p ∈ Q, x p = f p)) =
          fun _ => 0 := funext fun x => by unfold ind; simp [hadj]
      rw [heq0, expVal_const, mul_zero]
  rw [hlin]
  refine mul_le_mul_of_nonneg_left ?_ (cprob_nonneg _ _)
  let Iall := Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1)
  let g_det (i j : Fin rd.s) : ℝ :=
    ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
      ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
        if G.Adj v.1 z.1 then
          (if i ∈ Q then ind (f i = some v) else ε / N) *
          (if j ∈ Q then ind (f j = some z) else ε / N)
        else 0
  have hsum_deg_u : ∑ i ∈ Iall, (degIn G (P (rd.partEquiv i).1) u : ℝ) ≤ D := by
    have h1 : ∑ i ∈ Iall, degIn G (P (rd.partEquiv i).1) u ≤ degIn G rd.VS u := by
      rw [rd.deg_sum_eq u]
      have himg : Iall.image (fun i => (rd.partEquiv i).1) ⊆ S := fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (rd.partEquiv i).2
      rw [← Finset.sum_image (f := fun x => degIn G (P x) u) (fun a _ b _ h => rd.partEquiv.injective (Subtype.ext h))]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.zero_le _
    exact_mod_cast h1.trans (rd.hdeg w.1 w.2 u hu)
  have hdeg_i_le : ∀ i : Fin rd.s, (degIn G (P (rd.partEquiv i).1) u : ℝ) ≤ Δ := fun i => by
    exact_mod_cast rd.hdeg_part w.1 w.2 u hu _ (rd.partEquiv i).2
  have hg_adj_sum_v : ∀ (i j : Fin rd.s) (v : {a : V // a ∈ P (rd.partEquiv i).1}),
      ∑ z : {a : V // a ∈ P (rd.partEquiv j).1}, (if G.Adj v.1 z.1 then (1 : ℝ) else 0) =
        (degIn G (P (rd.partEquiv j).1) v.1 : ℝ) := by
    intro i j v
    rw [Finset.sum_coe_sort (P (rd.partEquiv j).1) (fun a => if G.Adj v.1 a then (1 : ℝ) else 0),
      Finset.sum_boole]
    rfl
  have hg_adj_sum_z : ∀ (i j : Fin rd.s) (z : {a : V // a ∈ P (rd.partEquiv j).1}),
      ∑ v : {a : V // a ∈ P (rd.partEquiv i).1}, (if G.Adj v.1 z.1 then (1 : ℝ) else 0) =
        (degIn G (P (rd.partEquiv i).1) z.1 : ℝ) := by
    intro i j z
    calc _ = ∑ v : {a : V // a ∈ P (rd.partEquiv i).1}, (if G.Adj z.1 v.1 then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun v _ => by by_cases h : G.Adj v.1 z.1 <;> simp [SimpleGraph.adj_comm]
      _ = (degIn G (P (rd.partEquiv i).1) z.1 : ℝ) := hg_adj_sum_v j i z
  have hsum_deg_any : ∀ (v : V) (hv : v ∈ rd.VS),
      ∑ j : Fin rd.s, (degIn G (P (rd.partEquiv j).1) v : ℝ) ≤ D := by
    intro v hv
    have heq : ∑ j : Fin rd.s, degIn G (P (rd.partEquiv j).1) v = degIn G rd.VS v := by
      rw [rd.deg_sum_eq v]
      refine Finset.sum_nbij (fun j : Fin rd.s => (rd.partEquiv j).1)
        (fun j _ => (rd.partEquiv j).2) (fun a _ b _ h => rd.partEquiv.injective (Subtype.ext h))
        (fun x hx => ⟨rd.partEquiv.symm ⟨x, hx⟩, mem_univ _, by simp⟩) (fun _ _ => rfl)
    exact_mod_cast heq.le.trans (rd.hdeg _ (rd.partOf ⟨v, hv⟩).2 v (rd.mem_partOf ⟨v, hv⟩))
  -- Split `i ∈ Iall, j ≠ i` into 4 cases according to `i ∈ Q`, `j ∈ Q`:
  let c1 : ℝ := ∑ i ∈ Iall.filter (fun i => i ∉ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ) *
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), g_det i j
  let c2 : ℝ := ∑ i ∈ Iall.filter (fun i => i ∈ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ) *
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), g_det i j
  let c3 : ℝ := ∑ i ∈ Iall.filter (fun i => i ∉ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ) *
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∈ Q), g_det i j
  let c4 : ℝ := ∑ i ∈ Iall.filter (fun i => i ∈ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ) *
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∈ Q), g_det i j
  have h4split : ∑ i ∈ Iall, (degIn G (P (rd.partEquiv i).1) u : ℝ) *
      ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i), g_det i j = c1 + c2 + c3 + c4 := by
    have hinner_sp : ∀ i : Fin rd.s,
        ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i), g_det i j =
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), g_det i j) +
        (∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∈ Q), g_det i j) := fun i => by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (fun j : Fin rd.s => j ≠ i))
        (fun j => j ∉ Q) (g_det i)
      simp only [Finset.filter_filter, not_not] at this
      exact this.symm
    have houter_sp := (Finset.sum_filter_add_sum_filter_not Iall (fun i => i ∉ Q)
      (fun i => (degIn G (P (rd.partEquiv i).1) u : ℝ) *
        ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i), g_det i j)).symm
    rw [houter_sp]; simp only [not_not, hinner_sp, mul_add, Finset.sum_add_distrib]
    dsimp [c1, c2, c3, c4]; ring
  rw [h4split]
  have hc1_le : c1 ≤ ε * c_step * (D : ℝ) := by
    have h1 : ∀ i ∈ Iall.filter (fun i => i ∉ Q),
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), g_det i j ≤ ε * c_step := by
      intro i hi
      have hiQ : i ∉ Q := (mem_filter.mp hi).2
      have hterm : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q),
          g_det i j = (ε / N) ^ 2 * ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
            (degIn G (P (rd.partEquiv j).1) v.1 : ℝ) := by
        intro j hj; have hjQ : j ∉ Q := (mem_filter.mp hj).2.2
        dsimp [g_det]; simp only [hiQ, hjQ, ↓reduceIte]
        calc _ = ∑ v, ∑ z, (ε / N) ^ 2 * (if G.Adj v.1 z.1 then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun z _ => by
                  by_cases ha : G.Adj v.1 z.1 <;> simp [ha, sq]
          _ = (ε / N) ^ 2 * ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                ∑ z : {a : V // a ∈ P (rd.partEquiv j).1}, (if G.Adj v.1 z.1 then (1 : ℝ) else 0) := by
                simp_rw [← Finset.mul_sum]
          _ = _ := by congr 1; exact Finset.sum_congr rfl fun v _ => hg_adj_sum_v i j v
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
      have hvs : ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
          ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), (degIn G (P (rd.partEquiv j).1) v.1 : ℝ) ≤
          (N : ℝ) * (D : ℝ) := by
        calc _ ≤ ∑ v : {a : V // a ∈ P (rd.partEquiv i).1}, (D : ℝ) :=
              Finset.sum_le_sum fun v _ =>
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans
                  (hsum_deg_any v.1 (Finset.mem_biUnion.mpr ⟨(rd.partEquiv i).1, (rd.partEquiv i).2, v.2⟩))
          _ = (N : ℝ) * (D : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe,
                rd.hcard (rd.partEquiv i).1 (rd.partEquiv i).2, nsmul_eq_mul]
      calc _ ≤ (ε / N) ^ 2 * ((N : ℝ) * (D : ℝ)) := mul_le_mul_of_nonneg_left hvs (sq_nonneg _)
        _ = ε * (ε * (D : ℝ) / N) := by field_simp [hN_pos.ne']
        _ = ε * c_step := by rw [hεD]
    calc c1 ≤ ∑ i ∈ Iall.filter (fun i => i ∉ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ) * (ε * c_step) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (h1 i hi) (Nat.cast_nonneg _)
      _ = (∑ i ∈ Iall.filter (fun i => i ∉ Q), (degIn G (P (rd.partEquiv i).1) u : ℝ)) * (ε * c_step) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (D : ℝ) * (ε * c_step) := mul_le_mul_of_nonneg_right
          ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _).trans hsum_deg_u)
          (mul_nonneg hε0 (by rw [← hεD]; positivity))
      _ = ε * c_step * (D : ℝ) := by ring
  have hc_nn : 0 ≤ c_step := by rw [← hεD]; positivity
  have hg_det_nn : ∀ i j : Fin rd.s, 0 ≤ g_det i j := fun i j =>
    Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun z _ => by
      by_cases hadj : G.Adj v.1 z.1
      · rw [if_pos hadj]
        refine mul_nonneg ?_ ?_
        · by_cases hi : i ∈ Q
          · rw [if_pos hi]; exact ind_nonneg _
          · rw [if_neg hi]; positivity
        · by_cases hj : j ∈ Q
          · rw [if_pos hj]; exact ind_nonneg _
          · rw [if_neg hj]; positivity
      · rw [if_neg hadj]
  have hc2_le : c2 ≤ (Q.card : ℝ) * c_step * (Δ : ℝ) := by
    have h1 : ∀ i ∈ Iall.filter (fun i => i ∈ Q),
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q), g_det i j ≤ c_step := by
      intro i hi; have hiQ : i ∈ Q := (mem_filter.mp hi).2
      cases hfi : f i with
      | none =>
        refine (Finset.sum_eq_zero fun j _ => ?_).le.trans hc_nn
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => ?_
        by_cases ha : G.Adj v.1 z.1
        · rw [if_pos ha, if_pos hiQ, hfi]; unfold ind; simp
        · rw [if_neg ha]
      | some v0 =>
        have hterm : ∀ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ j ∉ Q),
            g_det i j = (ε / N) * (degIn G (P (rd.partEquiv j).1) v0.1 : ℝ) := by
          intro j hj; have hjQ : j ∉ Q := (mem_filter.mp hj).2.2
          dsimp [g_det]; simp only [hiQ, hjQ, hfi, ↓reduceIte]
          rw [Finset.sum_eq_single v0 (fun v _ hv => Finset.sum_eq_zero fun z _ => by
            by_cases ha : G.Adj v.1 z.1
            · rw [if_pos ha]; unfold ind; simp [Ne.symm hv]
            · rw [if_neg ha]) (fun h => absurd (Finset.mem_attach _ v0) h)]
          calc _ = (ε / N) * ∑ z : {a : V // a ∈ P (rd.partEquiv j).1}, (if G.Adj v0.1 z.1 then (1 : ℝ) else 0) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by
                  by_cases ha : G.Adj v0.1 z.1 <;> simp [ha, ind]
            _ = _ := by rw [hg_adj_sum_v i j v0]
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
        have hs := (Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset (fun j : Fin rd.s => j ≠ i ∧ j ∉ Q) Finset.univ)
            fun _ _ _ => Nat.cast_nonneg _).trans
          (hsum_deg_any v0.1 (Finset.mem_biUnion.mpr ⟨(rd.partEquiv i).1, (rd.partEquiv i).2, v0.2⟩))
        calc _ ≤ (ε / N) * (D : ℝ) := mul_le_mul_of_nonneg_left hs (by positivity)
          _ = ε * (D : ℝ) / N := by ring
          _ = c_step := hεD
    calc c2 ≤ ∑ i ∈ Iall.filter (fun i => i ∈ Q), (Δ : ℝ) * c_step :=
          Finset.sum_le_sum fun i hi => mul_le_mul (hdeg_i_le i) (h1 i hi)
            (Finset.sum_nonneg fun j _ => hg_det_nn i j)
            (Nat.cast_nonneg _)
      _ = ((Iall.filter (fun i => i ∈ Q)).card : ℝ) * ((Δ : ℝ) * c_step) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q.card : ℝ) * ((Δ : ℝ) * c_step) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (fun i hi => (mem_filter.mp hi).2))
          (mul_nonneg (Nat.cast_nonneg _) hc_nn)
      _ = (Q.card : ℝ) * c_step * (Δ : ℝ) := by ring
  have hc3_le : c3 ≤ (Q.card : ℝ) * c_step * (Δ : ℝ) := by
    have hsw : c3 ≤ ∑ j ∈ Q, ∑ i ∈ Iall.filter (fun i => i ∉ Q),
        (degIn G (P (rd.partEquiv i).1) u : ℝ) * g_det i j := by
      calc c3 = ∑ i ∈ Iall.filter (fun i => i ∉ Q),
              ∑ j ∈ Q.filter (fun j => j ≠ i), (degIn G (P (rd.partEquiv i).1) u : ℝ) * g_det i j := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.mul_sum]; congr 1; ext j; simp [and_comm]
        _ ≤ ∑ i ∈ Iall.filter (fun i => i ∉ Q),
              ∑ j ∈ Q, (degIn G (P (rd.partEquiv i).1) u : ℝ) * g_det i j :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
                mul_nonneg (Nat.cast_nonneg _) (hg_det_nn i j)
        _ = _ := Finset.sum_comm
    have hj_le : ∀ j ∈ Q, ∑ i ∈ Iall.filter (fun i => i ∉ Q),
        (degIn G (P (rd.partEquiv i).1) u : ℝ) * g_det i j ≤ c_step * (Δ : ℝ) := by
      intro j hjQ
      cases hfj : f j with
      | none =>
        refine (Finset.sum_eq_zero fun i _ => ?_).le.trans (mul_nonneg hc_nn (Nat.cast_nonneg _))
        have : g_det i j = 0 := Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => by
          by_cases ha : G.Adj v.1 z.1
          · rw [if_pos ha, if_pos hjQ, hfj]; unfold ind; simp
          · rw [if_neg ha]
        rw [this, mul_zero]
      | some z0 =>
        have hterm : ∀ i ∈ Iall.filter (fun i => i ∉ Q),
            g_det i j = (ε / N) * (degIn G (P (rd.partEquiv i).1) z0.1 : ℝ) := by
          intro i hi; have hiQ : i ∉ Q := (mem_filter.mp hi).2
          dsimp [g_det]; simp only [hiQ, hjQ, hfj, ↓reduceIte]
          calc _ = ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                  (ε / N) * (if G.Adj v.1 z0.1 then (1 : ℝ) else 0) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [Finset.sum_eq_single z0 (fun z _ hz => by
                    by_cases ha : G.Adj v.1 z.1
                    · rw [if_pos ha]; unfold ind; simp [Ne.symm hz]
                    · rw [if_neg ha]) (fun h => absurd (Finset.mem_attach _ z0) h)]
                  by_cases ha : G.Adj v.1 z0.1 <;> simp [ha, ind]
            _ = _ := by rw [← Finset.mul_sum, hg_adj_sum_z i j z0]
        calc _ ≤ ∑ i ∈ Iall.filter (fun i => i ∉ Q), (Δ : ℝ) * ((ε / N) * (degIn G (P (rd.partEquiv i).1) z0.1 : ℝ)) :=
              Finset.sum_le_sum fun i hi => by
                rw [hterm i hi]; exact mul_le_mul_of_nonneg_right (hdeg_i_le i) (by positivity)
          _ = (Δ : ℝ) * (ε / N) * ∑ i ∈ Iall.filter (fun i => i ∉ Q), (degIn G (P (rd.partEquiv i).1) z0.1 : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ ≤ (Δ : ℝ) * (ε / N) * (D : ℝ) := mul_le_mul_of_nonneg_left
              ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.cast_nonneg _).trans
                (hsum_deg_any z0.1 (Finset.mem_biUnion.mpr ⟨(rd.partEquiv j).1, (rd.partEquiv j).2, z0.2⟩)))
              (by positivity)
          _ = (ε * (D : ℝ) / N) * (Δ : ℝ) := by ring
          _ = c_step * (Δ : ℝ) := by rw [hεD]
    calc c3 ≤ ∑ _j ∈ Q, (c_step * (Δ : ℝ)) := hsw.trans (Finset.sum_le_sum hj_le)
      _ = (Q.card : ℝ) * c_step * (Δ : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hc4_le : c4 ≤ (Q.card : ℝ) ^ 2 * (Δ : ℝ) := by
    have hg1 : ∀ i ∈ Q, ∀ j ∈ Q, g_det i j ≤ 1 := by
      intro i hiQ j hjQ
      cases hfi : f i with
      | none =>
        refine (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => ?_).le.trans (by norm_num)
        by_cases ha : G.Adj v.1 z.1
        · rw [if_pos ha, if_pos hiQ, hfi]; unfold ind; simp
        · rw [if_neg ha]
      | some v0 =>
        cases hfj : f j with
        | none =>
          refine (Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun z _ => ?_).le.trans (by norm_num)
          by_cases ha : G.Adj v.1 z.1
          · rw [if_pos ha, if_pos hjQ, hfj]; unfold ind; simp
          · rw [if_neg ha]
        | some z0 =>
          dsimp [g_det]; simp only [hiQ, hjQ, hfi, hfj, ↓reduceIte]
          rw [Finset.sum_eq_single v0 (fun v _ hv => Finset.sum_eq_zero fun z _ => by
              by_cases ha : G.Adj v.1 z.1
              · rw [if_pos ha]; unfold ind; simp [Ne.symm hv]
              · rw [if_neg ha]) (fun h => absurd (Finset.mem_attach _ v0) h),
            Finset.sum_eq_single z0 (fun z _ hz => by
              by_cases ha : G.Adj v0.1 z.1
              · rw [if_pos ha]; unfold ind; simp [Ne.symm hz]
              · rw [if_neg ha]) (fun h => absurd (Finset.mem_attach _ z0) h)]
          by_cases ha : G.Adj v0.1 z0.1 <;> simp [ha, ind]
    calc c4 ≤ ∑ i ∈ Iall.filter (fun i => i ∈ Q), (Δ : ℝ) * (Q.card : ℝ) := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul (hdeg_i_le i) ?_
            (Finset.sum_nonneg fun j _ => hg_det_nn i j)
            (Nat.cast_nonneg _)
          calc _ ≤ ∑ _j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i ∧ j ∈ Q), (1 : ℝ) :=
                Finset.sum_le_sum fun j hj => by
                  have hj' : j ≠ i ∧ j ∈ Q := (mem_filter.mp hj).2
                  exact hg1 i (mem_filter.mp hi).2 j hj'.2
            _ = ((Finset.univ.filter (fun j : Fin rd.s => j ≠ i ∧ j ∈ Q)).card : ℝ) := by simp
            _ ≤ (Q.card : ℝ) := by
                exact_mod_cast Finset.card_le_card (fun j hj => ((mem_filter.mp hj).2 : j ≠ i ∧ j ∈ Q).2)
      _ = ((Iall.filter (fun i => i ∈ Q)).card : ℝ) * ((Δ : ℝ) * (Q.card : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q.card : ℝ) * ((Δ : ℝ) * (Q.card : ℝ)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast Finset.card_le_card (fun i hi => (mem_filter.mp hi).2)) (by positivity)
      _ = (Q.card : ℝ) ^ 2 * (Δ : ℝ) := by ring
  linarith

/-- Iterated 4-case 3rd-moment bound: `E[T2_3(w)] ≤ 8 * N * (ε * c_step * D)^3`. -/
theorem expVal_T2_3_le {c_step : ℝ} (hc0 : 0 ≤ c_step) (hc1 : c_step ≤ 1)
    (hε0 : 0 ≤ rd.epsOf c_step) (hε1 : rd.epsOf c_step ≤ 1)
    (h24Δ : 24 * (Δ : ℝ) ≤ rd.epsOf c_step * c_step * (D : ℝ))
    (w : {w : Fin b // w ∈ S}) :
    expVal (rd.PX hε0 hε1) (fun x => rd.T2_3 x w) ≤
      8 * (N : ℝ) * (rd.epsOf c_step * c_step * (D : ℝ)) ^ 3 := by
  set ε := rd.epsOf c_step
  set PX' := rd.PX hε0 hε1
  set M := ε * c_step * (D : ℝ)
  have hM_nn : 0 ≤ M := by positivity
  have hstep_bd : ∀ (u : V) (hu : u ∈ P w.1) (Q : Finset (Fin rd.s)) (f : rd.XSpace),
      Q.card ≤ 4 →
      expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) ≤
      cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M) := by
    intro u hu Q f hQ
    have hq_r : (Q.card : ℝ) ≤ 4 := by exact_mod_cast hQ
    have h1 := rd.eval_t2_step_le hε0 hε1 w hu Q f
    have h2 : 2 * (Q.card : ℝ) * c_step * (Δ : ℝ) + (Q.card : ℝ) ^ 2 * (Δ : ℝ) ≤ M := by
      have hΔ_nn : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
      have hq_nn : (0 : ℝ) ≤ (Q.card : ℝ) := Nat.cast_nonneg _
      have hA : 2 * (Q.card : ℝ) * c_step * (Δ : ℝ) ≤ 8 * (Δ : ℝ) := by
        have h1 : (Q.card : ℝ) * c_step ≤ 4 := by nlinarith
        nlinarith
      have hB : (Q.card : ℝ) ^ 2 * (Δ : ℝ) ≤ 16 * (Δ : ℝ) := by
        have hq_sq : (Q.card : ℝ) ^ 2 ≤ 16 := by nlinarith
        nlinarith
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (cprob_nonneg _ _))
  have hmul_step : ∀ (u : V) (hu : u ∈ P w.1) (k : ℕ) (Q : Finset (Fin rd.s)) (f : rd.XSpace),
      Q.card ≤ 4 →
      (∀ (Q' : Finset (Fin rd.s)) (f' : rd.XSpace), Q'.card ≤ Q.card + 2 →
        expVal PX' (fun x => ind (∀ p ∈ Q', x p = f' p) * (rd.term2Tilde x w u) ^ k) ≤
        cprob PX' (fun x => ∀ p ∈ Q', x p = f' p) * (2 * M) ^ k) →
      expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u) ^ (k + 1)) ≤
      cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M) ^ (k + 1) := by
    intro u hu k Q f hQ hnext
    have hexp_eq : ∀ x : rd.XSpace,
        ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u) ^ (k + 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1),
          (degIn G (P (rd.partEquiv i).1) u : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
              ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                  ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
                    (ind (∀ p ∈ insert j (insert i Q), x p = Function.update (Function.update f i (some v)) j (some z) p) *
                      (rd.term2Tilde x w u) ^ k) := by
      intro x
      rw [pow_succ', show ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u * (rd.term2Tilde x w u) ^ k) =
          rd.term2Tilde x w u * (ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u) ^ k) by ring]
      unfold term2Tilde; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.sum_mul]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : j ≠ i := (mem_filter.mp hj).2
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_
      let f' := Function.update (Function.update f i (some v)) j (some z)
      have hprop : (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) ∧ (∀ p ∈ Q, x p = f p) ↔
          (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) ∧
          (∀ p ∈ insert j (insert i Q), x p = f' p) := by
        constructor
        · rintro ⟨⟨ha, hv, hz⟩, hQx⟩
          refine ⟨⟨ha, fun hi => (hQx i hi).symm.trans hv, fun hj => (hQx j hj).symm.trans hz⟩, fun p hp => ?_⟩
          simp only [mem_insert] at hp
          rcases hp with rfl | rfl | hpQ
          · simp [f', hz]
          · simp [f', Function.update_of_ne hij.symm, hv]
          · by_cases hpj : p = j
            · subst hpj; simp [f', hz]
            · by_cases hpi : p = i
              · subst hpi; simp [f', Function.update_of_ne hij.symm, hv]
              · simp [f', Function.update_of_ne hpj, Function.update_of_ne hpi, hQx p hpQ]
        · rintro ⟨⟨ha, hci, hcj⟩, hQ'⟩
          have hv : x i = some v := by
            simpa [f', Function.update_of_ne hij.symm] using hQ' i (mem_insert_of_mem (mem_insert_self i Q))
          have hz : x j = some z := by
            simpa [f'] using hQ' j (mem_insert_self j (insert i Q))
          refine ⟨⟨ha, hv, hz⟩, fun p hpQ => ?_⟩
          have hp := hQ' p (mem_insert_of_mem (mem_insert_of_mem hpQ))
          by_cases hpj : p = j
          · subst hpj; simpa [f', hcj hpQ] using hp
          · by_cases hpi : p = i
            · subst hpi; simpa [f', Function.update_of_ne hij.symm, hci hpQ] using hp
            · simpa [f', Function.update_of_ne hpj, Function.update_of_ne hpi] using hp
      calc ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * (ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u ^ k)
          = (ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * ind (∀ p ∈ Q, x p = f p)) * rd.term2Tilde x w u ^ k := by ring
        _ = (ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
              ind (∀ p ∈ insert j (insert i Q), x p = f' p)) * rd.term2Tilde x w u ^ k := by
              rw [show ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z) * ind (∀ p ∈ Q, x p = f p) =
                  ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
                    ind (∀ p ∈ insert j (insert i Q), x p = f' p) from by
                  rw [← ind_and, ← ind_and]; exact ind_congr hprop]
        _ = ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
              (ind (∀ p ∈ insert j (insert i Q), x p = f' p) * rd.term2Tilde x w u ^ k) := by ring
    simp_rw [hexp_eq]
    rw [expVal_finset_sum PX']
    simp_rw [expVal_const_mul, expVal_finset_sum PX']
    have hstep_le_inner :
        ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1),
          (degIn G (P (rd.partEquiv i).1) u : ℝ) *
            ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
              ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                  expVal PX' (fun x =>
                    ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
                      (ind (∀ p ∈ insert j (insert i Q), x p = Function.update (Function.update f i (some v)) j (some z) p) *
                        rd.term2Tilde x w u ^ k)) ≤
        expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) * (2 * M) ^ k := by
      have hterm_le : ∀ (i : Fin rd.s) (j : Fin rd.s) (hij : j ≠ i)
          (v : {a : V // a ∈ P (rd.partEquiv i).1}) (z : {a : V // a ∈ P (rd.partEquiv j).1}),
          expVal PX' (fun x =>
            ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
              (ind (∀ p ∈ insert j (insert i Q), x p = Function.update (Function.update f i (some v)) j (some z) p) *
                rd.term2Tilde x w u ^ k)) ≤
          expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z)) * (2 * M) ^ k := by
        intro i j hij v z
        rw [expVal_const_mul]
        have hcard_le : (insert j (insert i Q)).card ≤ Q.card + 2 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        have hih := hnext (insert j (insert i Q)) (Function.update (Function.update f i (some v)) j (some z)) hcard_le
        have hmul := mul_le_mul_of_nonneg_left hih (ind_nonneg (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)))
        refine hmul.trans (le_of_eq ?_)
        have heq_p : ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
            cprob PX' (fun x => ∀ p ∈ insert j (insert i Q), x p = Function.update (Function.update f i (some v)) j (some z) p) =
            expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z)) := by
          unfold cprob
          rw [← expVal_const_mul]
          refine congrArg (expVal PX') (funext fun x => ?_)
          rw [← ind_and, ← ind_and]
          refine ind_congr ?_
          let f' := Function.update (Function.update f i (some v)) j (some z)
          constructor
          · rintro ⟨⟨ha, hci, hcj⟩, hQ'⟩
            have hv : x i = some v := by
              simpa [f', Function.update_of_ne hij.symm] using hQ' i (mem_insert_of_mem (mem_insert_self i Q))
            have hz : x j = some z := by
              simpa [f'] using hQ' j (mem_insert_self j (insert i Q))
            refine ⟨fun p hpQ => ?_, ha, hv, hz⟩
            have hp := hQ' p (mem_insert_of_mem (mem_insert_of_mem hpQ))
            by_cases hpj : p = j
            · subst hpj; simpa [f', hcj hpQ] using hp
            · by_cases hpi : p = i
              · subst hpi; simpa [f', Function.update_of_ne hij.symm, hci hpQ] using hp
              · simpa [f', Function.update_of_ne hpj, Function.update_of_ne hpi] using hp
          · rintro ⟨hQx, ha, hv, hz⟩
            refine ⟨⟨ha, fun hi => (hQx i hi).symm.trans hv, fun hj => (hQx j hj).symm.trans hz⟩, fun p hp => ?_⟩
            simp only [mem_insert] at hp
            rcases hp with rfl | rfl | hpQ
            · simp [hz]
            · simp [Function.update_of_ne hij.symm, hv]
            · by_cases hpj : p = j
              · subst hpj; simp [hz]
              · by_cases hpi : p = i
                · subst hpi; simp [Function.update_of_ne hij.symm, hv]
                · simp [Function.update_of_ne hpj, Function.update_of_ne hpi, hQx p hpQ]
        calc _ = (ind (G.Adj v.1 z.1 ∧ (i ∈ Q → f i = some v) ∧ (j ∈ Q → f j = some z)) *
                cprob PX' (fun x => ∀ p ∈ insert j (insert i Q), x p = Function.update (Function.update f i (some v)) j (some z) p)) *
                (2 * M) ^ k := by ring
          _ = _ := by rw [heq_p]
      calc _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin rd.s => (rd.partEquiv i).1 ≠ w.1),
            (degIn G (P (rd.partEquiv i).1) u : ℝ) *
              ∑ j ∈ Finset.univ.filter (fun j : Fin rd.s => j ≠ i),
                ∑ v : {a : V // a ∈ P (rd.partEquiv i).1},
                  ∑ z : {a : V // a ∈ P (rd.partEquiv j).1},
                    expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z)) * (2 * M) ^ k :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun z _ =>
                hterm_le i j (mem_filter.mp hj).2 v z) (Nat.cast_nonneg _)
        _ = expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) * (2 * M) ^ k := by
            unfold term2Tilde
            simp_rw [Finset.mul_sum]
            rw [expVal_finset_sum PX']
            simp_rw [expVal_finset_sum PX']
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hpull : expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) *
                ((degIn G (P (rd.partEquiv i).1) u : ℝ) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z))) =
                (degIn G (P (rd.partEquiv i).1) u : ℝ) *
                expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * ind (G.Adj v.1 z.1 ∧ x i = some v ∧ x j = some z)) := by
              rw [← expVal_const_mul]; exact congrArg (expVal PX') (funext fun x => by ring)
            rw [hpull]; ring
    calc _ ≤ expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * rd.term2Tilde x w u) * (2 * M) ^ k := hstep_le_inner
      _ ≤ (cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M)) * (2 * M) ^ k :=
          mul_le_mul_of_nonneg_right (hstep_bd u hu Q f hQ) (pow_nonneg (by positivity) k)
      _ = cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M) ^ (k + 1) := by rw [pow_succ']; ring
  have h1 : ∀ (u : V) (hu : u ∈ P w.1) (Q : Finset (Fin rd.s)) (f : rd.XSpace), Q.card ≤ 4 →
      expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u) ^ 1) ≤
      cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M) ^ 1 := fun u hu Q f hQ => by
    simpa using hstep_bd u hu Q f hQ
  have h2 : ∀ (u : V) (hu : u ∈ P w.1) (Q : Finset (Fin rd.s)) (f : rd.XSpace), Q.card ≤ 2 →
      expVal PX' (fun x => ind (∀ p ∈ Q, x p = f p) * (rd.term2Tilde x w u) ^ 2) ≤
      cprob PX' (fun x => ∀ p ∈ Q, x p = f p) * (2 * M) ^ 2 := fun u hu Q f hQ =>
    hmul_step u hu 1 Q f (by omega) fun Q' f' hQ' => h1 u hu Q' f' (by omega)
  have h3 : ∀ (u : V) (hu : u ∈ P w.1),
      expVal PX' (fun x => (rd.term2Tilde x w u) ^ 3) ≤ (2 * M) ^ 3 := by
    intro u hu
    have h := hmul_step u hu 2 ∅ (fun _ => none) (by simp) fun Q' f' hQ' => h2 u hu Q' f' (by simpa using hQ')
    have hc : cprob PX' (fun x => ∀ p ∈ (∅ : Finset (Fin rd.s)), x p = none) = 1 := by
      unfold cprob; simp [ind, expVal_const]
    have hi : (fun x : rd.XSpace => ind (∀ p ∈ (∅ : Finset (Fin rd.s)), x p = none) * (rd.term2Tilde x w u) ^ 3) =
        fun x => (rd.term2Tilde x w u) ^ 3 := funext fun x => by simp [ind]
    rwa [hi, hc, one_mul] at h
  unfold T2_3
  have hswap : expVal PX' (fun x => ∑ u ∈ P w.1, (rd.term2Tilde x w u) ^ 3) =
      ∑ u ∈ P w.1, expVal PX' (fun x => (rd.term2Tilde x w u) ^ 3) := by
    unfold expVal; simp_rw [Finset.mul_sum]; exact Finset.sum_comm
  rw [hswap]
  calc _ ≤ ∑ _u ∈ P w.1, (2 * M) ^ 3 := Finset.sum_le_sum h3
    _ = (N : ℝ) * (2 * M) ^ 3 := by rw [Finset.sum_const, rd.hcard w.1 w.2, nsmul_eq_mul]
    _ = 8 * (N : ℝ) * M ^ 3 := by ring

end RoundData

end Erdos811.LocallySparseNibble
