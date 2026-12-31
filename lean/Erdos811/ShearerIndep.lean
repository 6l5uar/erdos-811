import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Self-Contained Shearer Independence Number Theorem (`ShearerIndep.lean`)

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 admit`, `0 native_decide`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

Uses the singularity-free convex decreasing Shearer function
`shearerF x = Real.log (x + 5) / (2 * (x + 5))` on `[0, ∞)`:
- `shearerF_ode_le_one`: `(x^2 - x) * shearerF' x + (x + 1) * shearerF x ≤ 1` for all `x ≥ 0`
- `shearer_triangle_free_indepSet_lb`: for every triangle-free induced subgraph `G[S]`,
  `∃ I ⊆ S, I independent ∧ ∑ v ∈ S, shearerF (deg_{G[S]} v) ≤ I.card`
- `shearer_linearized_indepSet_lb`: tangent-line linearization at any `D₀ ≥ 0` with triangle deletion
- `shearer_subsample_indepSet_lb`: exact Bernoulli subsampling at any `p ∈ [0, 1]`
-/

namespace Erdos811.ShearerIndep

open Finset
open scoped BigOperators

/-! ### 1. Singularity-Free Shearer Function and Its Analytic Properties -/

/-- Singularity-free convex decreasing Shearer potential `f(x) = ln(x + 5) / (2(x + 5))`. -/
noncomputable def shearerF (x : ℝ) : ℝ :=
  Real.log (x + 5) / (2 * (x + 5))

/-- First derivative `f'(x) = (1 - ln(x + 5)) / (2(x + 5)^2)`. -/
noncomputable def shearerF' (x : ℝ) : ℝ :=
  (1 - Real.log (x + 5)) / (2 * (x + 5) ^ 2)

/-- `3 / 2 ≤ ln 5` (since `e^3 < 2.7182818286^3 < 25 = 5^2`). -/
lemma log_five_ge_three_halves : (3 / 2 : ℝ) ≤ Real.log 5 := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hpow : Real.exp 3 < 25 := by
    have h1 : Real.exp 3 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    nlinarith [sq_nonneg (Real.exp 1)]
  have hlog : (3 : ℝ) < Real.log 25 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact hpow
  have h25 : Real.log (25 : ℝ) = 2 * Real.log 5 := by
    rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- `ln 10 ≤ 7 / 3` (since `10^3 = 1000 < 2.718281828^7 < e^7`). -/
lemma log_ten_le : Real.log 10 ≤ 7 / 3 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (1000 : ℝ) < Real.exp 7 := by
    have h1 : Real.exp 7 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h7 : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    norm_num at h7 ⊢
    linarith
  have hlog : Real.log 1000 < 7 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact hpow
  have h1000 : Real.log (1000 : ℝ) = 3 * Real.log 10 := by
    rw [show (1000 : ℝ) = (10 : ℝ) ^ 3 by norm_num, Real.log_pow]
    norm_num
  linarith

/-- `ln(x + 5) ≥ 3 / 2` for all `x ≥ 0`. -/
private lemma log_add_five_ge {x : ℝ} (hx : 0 ≤ x) : (3 / 2 : ℝ) ≤ Real.log (x + 5) :=
  log_five_ge_three_halves.trans (Real.log_le_log (by norm_num) (by linarith))

/-- `f(0) ≤ 1`. -/
lemma shearerF_zero_le_one : shearerF 0 ≤ 1 := by
  unfold shearerF
  have hlog : Real.log (5 : ℝ) ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    linarith
  norm_num
  linarith

/-- `f(x) ≥ 0` for all `x ≥ 0`. -/
lemma shearerF_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shearerF x := by
  unfold shearerF
  have hL : 0 ≤ Real.log (x + 5) := by linarith [log_add_five_ge hx]
  positivity

/-- `f'(x) ≤ 0` for all `x ≥ 0`. -/
lemma shearerF'_nonpos {x : ℝ} (hx : 0 ≤ x) : shearerF' x ≤ 0 := by
  unfold shearerF'
  have hnum : 1 - Real.log (x + 5) ≤ 0 := by linarith [log_add_five_ge hx]
  exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)

/-- Derivative of `shearerF` at any `x ≥ 0` is `shearerF' x`. -/
lemma hasDerivAt_shearerF {x : ℝ} (hx : 0 ≤ x) : HasDerivAt shearerF (shearerF' x) x := by
  have hpos : x + 5 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => t + 5) 1 x := (hasDerivAt_id x).add_const 5
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 5)) (1 / (x + 5)) x :=
    hlin.log hpos
  have hden : HasDerivAt (fun t : ℝ => 2 * (t + 5)) (2 * 1) x := hlin.const_mul 2
  have hq : HasDerivAt (fun t : ℝ => Real.log (t + 5) / (2 * (t + 5)))
      (((1 / (x + 5)) * (2 * (x + 5)) - Real.log (x + 5) * (2 * 1)) / (2 * (x + 5)) ^ 2) x :=
    hlog.div hden (by linarith)
  have hval : ((1 / (x + 5)) * (2 * (x + 5)) - Real.log (x + 5) * (2 * 1)) / (2 * (x + 5)) ^ 2 =
      shearerF' x := by
    unfold shearerF'
    field_simp [hpos]
  exact hval ▸ hq

/-- Derivative of `shearerF'` at any `x ≥ 0` is nonnegative (convexity of `shearerF`). -/
private lemma hasDerivAt_shearerF' {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt shearerF' ((2 * Real.log (x + 5) - 3) / (2 * (x + 5) ^ 3)) x := by
  have hpos : x + 5 ≠ 0 := by linarith
  have hlin : HasDerivAt (fun t : ℝ => t + 5) 1 x := (hasDerivAt_id x).add_const 5
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t + 5)) (1 / (x + 5)) x :=
    hlin.log hpos
  have hnum : HasDerivAt (fun t : ℝ => 1 - Real.log (t + 5)) (0 - 1 / (x + 5)) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hlog
  have hden : HasDerivAt (fun t : ℝ => 2 * (t + 5) ^ 2) (2 * (2 * (x + 5) ^ 1 * 1)) x :=
    (hlin.pow 2).const_mul 2
  have hq : HasDerivAt (fun t : ℝ => (1 - Real.log (t + 5)) / (2 * (t + 5) ^ 2))
      (((0 - 1 / (x + 5)) * (2 * (x + 5) ^ 2) -
          (1 - Real.log (x + 5)) * (2 * (2 * (x + 5) ^ 1 * 1))) /
        (2 * (x + 5) ^ 2) ^ 2) x :=
    hnum.div hden (by positivity)
  have hval : ((0 - 1 / (x + 5)) * (2 * (x + 5) ^ 2) -
          (1 - Real.log (x + 5)) * (2 * (2 * (x + 5) ^ 1 * 1))) /
        (2 * (x + 5) ^ 2) ^ 2 =
      (2 * Real.log (x + 5) - 3) / (2 * (x + 5) ^ 3) := by
    field_simp [hpos]
    ring
  exact hval ▸ hq

/-- `shearerF'` is monotone nondecreasing on `[0, ∞)`. -/
lemma shearerF'_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : shearerF' x ≤ shearerF' y := by
  have hmono : MonotoneOn shearerF' (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro t ht
      exact (hasDerivAt_shearerF' ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hasDerivAt_shearerF' (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hasDerivAt_shearerF' ht0).deriv]
      have hnum : 0 ≤ 2 * Real.log (t + 5) - 3 := by linarith [log_add_five_ge ht0]
      exact div_nonneg hnum (by positivity)
  exact hmono hx (hx.trans hxy) hxy

/-- Tangent-line lower bound from convexity of `shearerF`:
`f(x) + (y - x) * f'(x) ≤ f(y)` for all `x, y ≥ 0`. -/
lemma shearerF_tangent_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    shearerF x + (y - x) * shearerF' x ≤ shearerF y := by
  rcases le_or_gt x y with hxy | hyx
  · rcases eq_or_lt_of_le hxy with rfl | hlt
    · simp
    · have hmv : ∃ c ∈ Set.Ioo x y, deriv shearerF c = (shearerF y - shearerF x) / (y - x) :=
        exists_deriv_eq_slope shearerF hlt
          (fun t ht => (hasDerivAt_shearerF (hx.trans ht.1)).continuousAt.continuousWithinAt)
          (fun t ht => (hasDerivAt_shearerF (hx.trans ht.1.le)).differentiableAt.differentiableWithinAt)
      rcases hmv with ⟨c, ⟨hxc, _⟩, hc⟩
      rw [(hasDerivAt_shearerF (hx.trans hxc.le)).deriv] at hc
      have hle : shearerF' x ≤ (shearerF y - shearerF x) / (y - x) :=
        hc ▸ shearerF'_mono hx hxc.le
      have hpos : 0 < y - x := sub_pos.mpr hlt
      have := (le_div_iff₀ hpos).mp hle
      linarith
  · have hmv : ∃ c ∈ Set.Ioo y x, deriv shearerF c = (shearerF x - shearerF y) / (x - y) :=
      exists_deriv_eq_slope shearerF hyx
        (fun t ht => (hasDerivAt_shearerF (hy.trans ht.1)).continuousAt.continuousWithinAt)
        (fun t ht => (hasDerivAt_shearerF (hy.trans ht.1.le)).differentiableAt.differentiableWithinAt)
    rcases hmv with ⟨c, ⟨hyc, hcx⟩, hc⟩
    rw [(hasDerivAt_shearerF (hy.trans hyc.le)).deriv] at hc
    have hle : (shearerF x - shearerF y) / (x - y) ≤ shearerF' x :=
      hc ▸ shearerF'_mono (hy.trans hyc.le) hcx.le
    have hpos : 0 < x - y := sub_pos.mpr hyx
    have := (div_le_iff₀ hpos).mp hle
    linarith

/-- Key Shearer differential inequality:
`(x^2 - x) * f'(x) + (x + 1) * f(x) ≤ 1` for ALL `x ≥ 0`. -/
lemma shearerF_ode_le_one {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 2 - x) * shearerF' x + (x + 1) * shearerF x ≤ 1 := by
  unfold shearerF shearerF'
  have hpos : 0 < x + 5 := by linarith
  have hL_le : Real.log (x + 5) ≤ (3 * x + 55) / 30 := by
    have h1 : Real.log ((x + 5) / 10) ≤ (x + 5) / 10 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have h2 : Real.log ((x + 5) / 10) = Real.log (x + 5) - Real.log 10 :=
      Real.log_div hpos.ne' (by norm_num)
    linarith [log_ten_le]
  have hden_pos : 0 < 2 * (x + 5) ^ 2 := by positivity
  have hclear : (x ^ 2 - x) * (1 - Real.log (x + 5)) + (x + 1) * (x + 5) * Real.log (x + 5) ≤
      2 * (x + 5) ^ 2 := by
    have hcoeff : 0 ≤ 7 * x + 5 := by linarith
    have hmul : (7 * x + 5) * Real.log (x + 5) ≤ (7 * x + 5) * ((3 * x + 55) / 30) :=
      mul_le_mul_of_nonneg_left hL_le hcoeff
    nlinarith
  have heq : (x ^ 2 - x) * ((1 - Real.log (x + 5)) / (2 * (x + 5) ^ 2)) +
      (x + 1) * (Real.log (x + 5) / (2 * (x + 5))) =
      ((x ^ 2 - x) * (1 - Real.log (x + 5)) + (x + 1) * (x + 5) * Real.log (x + 5)) /
        (2 * (x + 5) ^ 2) := by
    field_simp [hpos.ne']
  rw [heq]
  exact (div_le_one hden_pos).mpr hclear

/-! ### 2. Induced Neighborhood, Edge-Pair, and Triangle Finsets -/

section GraphDefs

variable {V : Type*} [DecidableEq V]

/-- Neighbors of `u` inside `S`. -/
def nbrIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u : V) : Finset V :=
  S.filter (G.Adj u)

/-- Ordered adjacent pairs `(u, v) ∈ S × S`. Its cardinality is `2 * |E(G[S])|`. -/
def edgePairs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter (fun p => G.Adj p.1 p.2)

/-- Ordered triangles `(u, v, w) ∈ S × S × S`. -/
def triFinset (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (V × V × V) :=
  (S ×ˢ (S ×ˢ S)).filter (fun p => G.Adj p.1 p.2.1 ∧ G.Adj p.2.1 p.2.2 ∧ G.Adj p.1 p.2.2)

omit [DecidableEq V] in
lemma card_edgePairs_eq_sum_deg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    (edgePairs G S).card = ∑ u ∈ S, (nbrIn G S u).card := by
  simp only [edgePairs, nbrIn, Finset.card_filter, Finset.sum_product]

/-! ### 3. Shearer's Theorem for Triangle-Free Induced Subgraphs -/

/-- **Shearer's Independence Number Theorem (Triangle-Free Case)**:
For every induced subgraph `G[S]` containing no triangle, there exists an independent set `I ⊆ S`
with `∑ v ∈ S, shearerF (deg_{G[S]} v) ≤ I.card`. -/
theorem shearer_triangle_free_indepSet_lb (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj u w) →
      ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
        ∑ u ∈ S, shearerF ((nbrIn G S u).card : ℝ) ≤ (I.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hScard htf
    by_cases hne : S.Nonempty
    · have hSpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hne.card_pos
      -- For each v ∈ S, let S_v = S \ (insert v (nbrIn G S v)).
      let Sv (v : V) : Finset V := S.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)
      have hsub_indep : ∀ v ∈ S, ∃ Iv ⊆ Sv v,
          (∀ x ∈ Iv, ∀ y ∈ Iv, ¬ G.Adj x y) ∧
          ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ) ≤ (Iv.card : ℝ) := by
        intro v hv
        have hlt : (Sv v).card < n := by
          rw [← hScard]
          apply Finset.card_lt_card
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hvin : v ∈ Sv v := heq.symm ▸ hv
          exact (Finset.mem_filter.mp hvin).2.1 rfl
        have htf_v : ∀ x ∈ Sv v, ∀ y ∈ Sv v, ∀ z ∈ Sv v, G.Adj x y → G.Adj y z → ¬ G.Adj x z :=
          fun x hx y hy z hz => htf x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
            z (Finset.mem_filter.mp hz).1
        exact ih (Sv v).card hlt (Sv v) rfl htf_v
      -- Extract maximum-cardinality independent set I* ⊆ S.
      have hmax : ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
          ∀ v ∈ S, 1 + ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ) ≤ (I.card : ℝ) := by
        -- Pick v maximizing |insert v I_v| over the nonempty finite set S.
        choose Iv hIv_sub hIv_ind hIv_lb using hsub_indep
        let fval (v : V) : ℕ := if hv : v ∈ S then (insert v (Iv v hv)).card else 0
        rcases Finset.exists_max_image S fval hne with ⟨v0, hv0, hv0_max⟩
        refine ⟨insert v0 (Iv v0 hv0), ?_, ?_, ?_⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hv0
          · exact (Finset.mem_filter.mp (hIv_sub v0 hv0 hx')).1
        · intro x hx y hy hadj
          rcases Finset.mem_insert.mp hx with hx_eq | hx' <;>
            rcases Finset.mem_insert.mp hy with hy_eq | hy'
          · rw [hx_eq, hy_eq] at hadj; exact G.loopless.irrefl v0 hadj
          · rw [hx_eq] at hadj; exact (Finset.mem_filter.mp (hIv_sub v0 hv0 hy')).2.2 hadj
          · rw [hy_eq] at hadj; exact (Finset.mem_filter.mp (hIv_sub v0 hv0 hx')).2.2 hadj.symm
          · exact hIv_ind v0 hv0 x hx' y hy' hadj
        · intro v hv
          have hv_not : v ∉ Iv v hv := fun hmem =>
            (Finset.mem_filter.mp (hIv_sub v hv hmem)).2.1 rfl
          have hcard_ins : (insert v (Iv v hv)).card = (Iv v hv).card + 1 :=
            Finset.card_insert_of_notMem hv_not
          have hle_max : fval v ≤ fval v0 := hv0_max v hv
          simp only [fval, dif_pos hv, dif_pos hv0] at hle_max
          have hcast : ((Iv v hv).card : ℝ) + 1 ≤ ((insert v0 (Iv v0 hv0)).card : ℝ) := by
            exact_mod_cast (hcard_ins ▸ hle_max)
          linarith [hIv_lb v hv]
      rcases hmax with ⟨I, hI_sub, hI_ind, hI_ge⟩
      refine ⟨I, hI_sub, hI_ind, ?_⟩
      -- Average the lower bound over all v ∈ S.
      have hsum_ge : (S.card : ℝ) * (I.card : ℝ) ≥
          ∑ v ∈ S, (1 + ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ)) := by
        calc (S.card : ℝ) * (I.card : ℝ)
            = ∑ _v ∈ S, (I.card : ℝ) := by simp
          _ ≥ ∑ v ∈ S, (1 + ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ)) :=
              Finset.sum_le_sum hI_ge
      -- Swap double sum: u ∈ Sv v ↔ v ∈ Sv u.
      have hmem_symm : ∀ u v : V, (v ∈ S ∧ u ∈ Sv v) ↔ (u ∈ S ∧ v ∈ Sv u) := by
        intro u v
        simp only [Sv, Finset.mem_filter]
        exact ⟨fun ⟨hv, hu, hne', hna⟩ => ⟨hu, hv, hne'.symm, fun h => hna h.symm⟩,
               fun ⟨hu, hv, hne', hna⟩ => ⟨hv, hu, hne'.symm, fun h => hna h.symm⟩⟩
      have hswap : ∑ v ∈ S, ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ) =
          ∑ u ∈ S, ∑ v ∈ Sv u, shearerF ((nbrIn G (Sv v) u).card : ℝ) := by
        have h1 : ∀ v ∈ S, ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ) =
            ∑ u ∈ S, if u ∈ Sv v then shearerF ((nbrIn G (Sv v) u).card : ℝ) else 0 := by
          intro v _
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext u; simp only [Sv, Finset.mem_filter]
          tauto
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext v; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hv, huv⟩; exact ((hmem_symm u v).mp ⟨hv, huv⟩).2
        · intro hvu; exact ((hmem_symm u v).mpr ⟨hu, hvu⟩)
      -- Degree drop identity: d_{Sv v}(u) = d_u - |(nbrIn G S u) ∩ (nbrIn G S v)|.
      have hdeg_drop : ∀ u ∈ S, ∀ v ∈ Sv u,
          ((nbrIn G (Sv v) u).card : ℝ) =
          ((nbrIn G S u).card : ℝ) - ((nbrIn G S u ∩ nbrIn G S v).card : ℝ) := by
        intro u hu v hv
        have hvS : v ∈ S := (Finset.mem_filter.mp hv).1
        have hne_vu : v ≠ u := (Finset.mem_filter.mp hv).2.1
        have hna_uv : ¬ G.Adj u v := (Finset.mem_filter.mp hv).2.2
        have hdisj : nbrIn G (Sv v) u = nbrIn G S u \ (nbrIn G S u ∩ nbrIn G S v) := by
          ext w
          simp only [nbrIn, Sv, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter]
          constructor
          · rintro ⟨⟨hwS, _, hna_vw⟩, hadj_uw⟩
            exact ⟨⟨hwS, hadj_uw⟩, fun h => hna_vw h.2.2⟩
          · rintro ⟨⟨hwS, hadj_uw⟩, hnot⟩
            have hne_wv : w ≠ v := fun e => hna_uv (e ▸ hadj_uw)
            exact ⟨⟨hwS, hne_wv, fun h => hnot ⟨⟨hwS, hadj_uw⟩, ⟨hwS, h⟩⟩⟩, hadj_uw⟩
        rw [hdisj, Finset.card_sdiff_of_subset Finset.inter_subset_left]
        rw [Nat.cast_sub (Finset.card_le_card Finset.inter_subset_left)]
      -- Cardinality of Sv u: |Sv u| = |S| - 1 - d_u.
      have hcard_Sv : ∀ u ∈ S, ((Sv u).card : ℝ) = (S.card : ℝ) - 1 - ((nbrIn G S u).card : ℝ) := by
        intro u hu
        have hpart : S = Sv u ∪ insert u (nbrIn G S u) := by
          ext w; simp only [Sv, nbrIn, Finset.mem_union, Finset.mem_filter, Finset.mem_insert]
          constructor
          · intro hw
            by_cases hwu : w = u
            · exact Or.inr (Or.inl hwu)
            · by_cases ha : G.Adj u w
              · exact Or.inr (Or.inr ⟨hw, ha⟩)
              · exact Or.inl ⟨hw, hwu, ha⟩
          · rintro (⟨hw, _, _⟩ | rfl | ⟨hw, _⟩) <;> assumption
        have hd_j : Disjoint (Sv u) (insert u (nbrIn G S u)) := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          rcases Finset.mem_filter.mp hw1 with ⟨_, hne', hna⟩
          rcases Finset.mem_insert.mp hw2 with rfl | hw'
          · exact hne' rfl
          · exact hna (Finset.mem_filter.mp hw').2
        have hu_not : u ∉ nbrIn G S u := fun h => G.loopless.irrefl u (Finset.mem_filter.mp h).2
        have hc : S.card = (Sv u).card + (1 + (nbrIn G S u).card) := by
          have := congrArg Finset.card hpart
          rw [Finset.card_union_of_disjoint hd_j, Finset.card_insert_of_notMem hu_not] at this
          omega
        have hcr : (S.card : ℝ) = ((Sv u).card : ℝ) + (1 + ((nbrIn G S u).card : ℝ)) := by
          exact_mod_cast hc
        linarith
      -- Sum of common neighbors over v ∈ Sv u equals ∑_{w ∈ N_S(u)} (d_w - 1) (triangle-free!).
      have hcommon_sum : ∀ u ∈ S,
          ∑ v ∈ Sv u, ((nbrIn G S u ∩ nbrIn G S v).card : ℝ) =
          (∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) - ((nbrIn G S u).card : ℝ) := by
        intro u hu
        have hnat : ∑ v ∈ Sv u, (nbrIn G S u ∩ nbrIn G S v).card =
            ∑ w ∈ nbrIn G S u, ((nbrIn G S w).card - 1) := by
          have hL : ∑ v ∈ Sv u, (nbrIn G S u ∩ nbrIn G S v).card =
              ∑ v ∈ Sv u, ∑ w ∈ nbrIn G S u, if G.Adj v w then 1 else 0 := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.card_filter]
            congr 1; ext w
            simp only [nbrIn, Finset.mem_inter, Finset.mem_filter]
            tauto
          rw [hL, Finset.sum_comm]
          refine Finset.sum_congr rfl fun w hw => ?_
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj_uw⟩
          rw [← Finset.card_filter]
          have hset : (Sv u).filter (fun v => G.Adj v w) = (nbrIn G S w).erase u := by
            ext v
            simp only [Sv, nbrIn, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨⟨hvS, hne_vu, _⟩, hvw⟩
              exact ⟨hne_vu, hvS, hvw.symm⟩
            · rintro ⟨hne_vu, hvS, hwv⟩
              refine ⟨⟨hvS, hne_vu, ?_⟩, hwv.symm⟩
              intro huv
              exact htf u hu w hwS v hvS hadj_uw hwv huv
          have hcard_er : ((Sv u).filter (fun v => G.Adj v w)).card = (nbrIn G S w).card - 1 := by
            rw [hset]
            have hmem_u : u ∈ nbrIn G S w := Finset.mem_filter.mpr ⟨hu, hadj_uw.symm⟩
            have hc := Finset.card_erase_add_one hmem_u
            omega
          exact hcard_er
        have hcast : ∑ v ∈ Sv u, ((nbrIn G S u ∩ nbrIn G S v).card : ℝ) =
            ∑ w ∈ nbrIn G S u, (((nbrIn G S w).card - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        rw [hcast]
        have hsub_eq : ∀ w ∈ nbrIn G S u, (((nbrIn G S w).card - 1 : ℕ) : ℝ) =
            ((nbrIn G S w).card : ℝ) - 1 := by
          intro w hw
          have huw : u ∈ nbrIn G S w :=
            Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hw).2.symm⟩
          have hpos : 1 ≤ (nbrIn G S w).card := Finset.card_pos.mpr ⟨u, huw⟩
          rw [Nat.cast_sub hpos, Nat.cast_one]
        rw [Finset.sum_congr rfl hsub_eq, Finset.sum_sub_distrib]
        simp
      -- Apply tangent-line lower bound to every (u, v) pair.
      have htang : ∀ u ∈ S,
          ∑ v ∈ Sv u, shearerF ((nbrIn G (Sv v) u).card : ℝ) ≥
          ((S.card : ℝ) - 1 - ((nbrIn G S u).card : ℝ)) * shearerF ((nbrIn G S u).card : ℝ) -
          ((∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) - ((nbrIn G S u).card : ℝ)) *
            shearerF' ((nbrIn G S u).card : ℝ) := by
        intro u hu
        have hpt : ∀ v ∈ Sv u,
            shearerF ((nbrIn G (Sv v) u).card : ℝ) ≥
            shearerF ((nbrIn G S u).card : ℝ) -
              ((nbrIn G S u ∩ nbrIn G S v).card : ℝ) * shearerF' ((nbrIn G S u).card : ℝ) := by
          intro v hv
          have h := shearerF_tangent_le (x := ((nbrIn G S u).card : ℝ))
            (y := ((nbrIn G (Sv v) u).card : ℝ)) (by positivity) (by positivity)
          have hdd := hdeg_drop u hu v hv
          rw [hdd] at h
          have hsub_eq : shearerF (((nbrIn G S u).card : ℝ) - ((nbrIn G S u ∩ nbrIn G S v).card : ℝ)) =
              shearerF ((nbrIn G (Sv v) u).card : ℝ) := by rw [← hdd]
          rw [hsub_eq] at h
          linarith
        calc ∑ v ∈ Sv u, shearerF ((nbrIn G (Sv v) u).card : ℝ)
            ≥ ∑ v ∈ Sv u, (shearerF ((nbrIn G S u).card : ℝ) -
                ((nbrIn G S u ∩ nbrIn G S v).card : ℝ) * shearerF' ((nbrIn G S u).card : ℝ)) :=
              Finset.sum_le_sum hpt
          _ = ((Sv u).card : ℝ) * shearerF ((nbrIn G S u).card : ℝ) -
                (∑ v ∈ Sv u, ((nbrIn G S u ∩ nbrIn G S v).card : ℝ)) *
                  shearerF' ((nbrIn G S u).card : ℝ) := by
              rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
          _ = _ := by rw [hcard_Sv u hu, hcommon_sum u hu]
      -- Cross-term inequality via monotonicity of shearerF':
      -- - ∑_u ∑_{w ∈ N(u)} d_w * f'(d_u) ≥ - ∑_u d_u^2 * f'(d_u).
      have hcross : ∑ u ∈ S, (∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) *
            shearerF' ((nbrIn G S u).card : ℝ) ≤
          ∑ u ∈ S, ((nbrIn G S u).card : ℝ) ^ 2 * shearerF' ((nbrIn G S u).card : ℝ) := by
        let d (u : V) : ℝ := ((nbrIn G S u).card : ℝ)
        have hLHS : ∑ u ∈ S, (∑ w ∈ nbrIn G S u, d w) * shearerF' (d u) =
            ∑ p ∈ edgePairs G S, d p.2 * shearerF' (d p.1) := by
          simp only [edgePairs, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          simp only [nbrIn, Finset.sum_filter]
        have hRHS : ∑ u ∈ S, d u ^ 2 * shearerF' (d u) =
            ∑ p ∈ edgePairs G S, d p.1 * shearerF' (d p.1) := by
          simp only [edgePairs, Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hc : (∑ w ∈ S, if G.Adj u w then d u * shearerF' (d u) else 0) =
              ((nbrIn G S u).card : ℝ) * (d u * shearerF' (d u)) := by
            rw [← Finset.sum_filter]
            simp [nbrIn]
          rw [hc]; dsimp only [d]; ring
        rw [hLHS, hRHS]
        have hsym_swap : ∑ p ∈ edgePairs G S, d p.2 * shearerF' (d p.1) =
            ∑ p ∈ edgePairs G S, d p.1 * shearerF' (d p.2) := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by
              simp only [edgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
            (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), by
              simp only [edgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩)
            (fun _ _ => rfl)
        have hsym_rhs : ∑ p ∈ edgePairs G S, d p.1 * shearerF' (d p.1) =
            ∑ p ∈ edgePairs G S, d p.2 * shearerF' (d p.2) := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => by
              simp only [edgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩)
            (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun p hp => ⟨(p.2, p.1), by
              simp only [edgePairs, Finset.mem_filter, Finset.mem_product] at hp ⊢
              exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩, rfl⟩)
            (fun _ _ => rfl)
        have hpair : ∀ p ∈ edgePairs G S,
            d p.2 * shearerF' (d p.1) + d p.1 * shearerF' (d p.2) ≤
            d p.1 * shearerF' (d p.1) + d p.2 * shearerF' (d p.2) := by
          intro p _
          have hnonneg : 0 ≤ (d p.1 - d p.2) * (shearerF' (d p.1) - shearerF' (d p.2)) := by
            rcases le_or_gt (d p.1) (d p.2) with h12 | h21
            · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h12)
                (sub_nonpos.mpr (shearerF'_mono (by positivity) h12))
            · exact mul_nonneg (sub_nonneg.mpr h21.le)
                (sub_nonneg.mpr (shearerF'_mono (by positivity) h21.le))
          linarith
        have h2 := Finset.sum_le_sum hpair
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hsym_swap, ← hsym_rhs] at h2
        linarith
      -- Assemble and apply shearerF_ode_le_one at every vertex u ∈ S.
      have hfinal : (S.card : ℝ) * ∑ u ∈ S, shearerF ((nbrIn G S u).card : ℝ) ≤
          (S.card : ℝ) * (I.card : ℝ) := by
        have h1 : ∑ v ∈ S, (1 + ∑ u ∈ Sv v, shearerF ((nbrIn G (Sv v) u).card : ℝ)) =
            ∑ _u ∈ S, (1 : ℝ) + ∑ u ∈ S, ∑ v ∈ Sv u, shearerF ((nbrIn G (Sv v) u).card : ℝ) := by
          rw [Finset.sum_add_distrib, hswap]
        have h2 : ∑ u ∈ S, ∑ v ∈ Sv u, shearerF ((nbrIn G (Sv v) u).card : ℝ) ≥
            ∑ u ∈ S, (((S.card : ℝ) - 1 - ((nbrIn G S u).card : ℝ)) * shearerF ((nbrIn G S u).card : ℝ) -
              ((∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) - ((nbrIn G S u).card : ℝ)) *
                shearerF' ((nbrIn G S u).card : ℝ)) :=
          Finset.sum_le_sum htang
        have h3 : ∑ u ∈ S, (((S.card : ℝ) - 1 - ((nbrIn G S u).card : ℝ)) * shearerF ((nbrIn G S u).card : ℝ) -
              ((∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) - ((nbrIn G S u).card : ℝ)) *
                shearerF' ((nbrIn G S u).card : ℝ)) =
            (S.card : ℝ) * ∑ u ∈ S, shearerF ((nbrIn G S u).card : ℝ) -
            ∑ u ∈ S, (((nbrIn G S u).card : ℝ) + 1) * shearerF ((nbrIn G S u).card : ℝ) -
            ∑ u ∈ S, (∑ w ∈ nbrIn G S u, ((nbrIn G S w).card : ℝ)) * shearerF' ((nbrIn G S u).card : ℝ) +
            ∑ u ∈ S, ((nbrIn G S u).card : ℝ) * shearerF' ((nbrIn G S u).card : ℝ) := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
          ring_nf
          simp only [Finset.sum_add_distrib]
          ring
        have hode : ∑ u ∈ S, ((((nbrIn G S u).card : ℝ) ^ 2 - ((nbrIn G S u).card : ℝ)) *
              shearerF' ((nbrIn G S u).card : ℝ) +
              (((nbrIn G S u).card : ℝ) + 1) * shearerF ((nbrIn G S u).card : ℝ)) ≤
            ∑ _u ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun u _ => shearerF_ode_le_one (by positivity)
        have hode' : ∑ u ∈ S, ((nbrIn G S u).card : ℝ) ^ 2 * shearerF' ((nbrIn G S u).card : ℝ) -
            ∑ u ∈ S, ((nbrIn G S u).card : ℝ) * shearerF' ((nbrIn G S u).card : ℝ) +
            ∑ u ∈ S, (((nbrIn G S u).card : ℝ) + 1) * shearerF ((nbrIn G S u).card : ℝ) ≤
            ∑ _u ∈ S, (1 : ℝ) := by
          convert hode using 1
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => by ring
        linarith
      exact le_of_mul_le_mul_left hfinal hSpos
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩

/-! ### 4. Linearized Tangent-Line Shearer Bound (Arbitrary Graphs via Triangle Deletion) -/

/-- **Linearized Shearer Bound with Triangle Deletion**:
For ANY finite graph `G`, ANY vertex set `S`, and ANY tangent point `D₀ ≥ 0`, with
`cW = shearerF D₀ - D₀ * shearerF' D₀`, there exists an independent set `I ⊆ S` with
`cW * |S| + shearerF' D₀ * |edgePairs G S| - cW * |triFinset G S| ≤ |I|`. -/
theorem shearer_linearized_indepSet_lb (G : SimpleGraph V) [DecidableRel G.Adj]
    (D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∀ (tcnt : ℕ) (S : Finset V), (triFinset G S).card = tcnt →
      ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
        (shearerF D₀ - D₀ * shearerF' D₀) * (S.card : ℝ) +
          shearerF' D₀ * ((edgePairs G S).card : ℝ) -
          (shearerF D₀ - D₀ * shearerF' D₀) * ((triFinset G S).card : ℝ) ≤ (I.card : ℝ) := by
  set cW := shearerF D₀ - D₀ * shearerF' D₀
  have hcW_nn : 0 ≤ cW := by
    have h1 := shearerF_nonneg hD₀
    have h2 := shearerF'_nonpos hD₀
    nlinarith
  have hf'_np : shearerF' D₀ ≤ 0 := shearerF'_nonpos hD₀
  intro tcnt
  induction tcnt using Nat.strong_induction_on with
  | _ tcnt ih =>
    intro S hTcard
    by_cases hTne : (triFinset G S).Nonempty
    · rcases hTne with ⟨⟨u, v, w⟩, hmem⟩
      rcases Finset.mem_filter.mp hmem with ⟨hprod, hadj1, hadj2, hadj3⟩
      rcases Finset.mem_product.mp hprod with ⟨huS, hvw⟩
      have hsub : triFinset G (S.erase u) ⊆ (triFinset G S).erase (u, v, w) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hpa⟩
        rcases Finset.mem_product.mp hpP with ⟨hp1, hp23⟩
        rcases Finset.mem_product.mp hp23 with ⟨hp2, hp3⟩
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨(Finset.mem_erase.mp hp1).2,
            Finset.mem_product.mpr ⟨(Finset.mem_erase.mp hp2).2, (Finset.mem_erase.mp hp3).2⟩⟩, hpa⟩⟩
        intro heq
        exact (Finset.mem_erase.mp hp1).1 (congrArg Prod.fst heq)
      have hT_le : (triFinset G (S.erase u)).card + 1 ≤ (triFinset G S).card := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hmem] at h1
        have hpos : 1 ≤ (triFinset G S).card := Finset.card_pos.mpr ⟨(u, v, w), hmem⟩
        omega
      have hT_lt : (triFinset G (S.erase u)).card < tcnt := by omega
      rcases ih (triFinset G (S.erase u)).card hT_lt (S.erase u) rfl with ⟨I, hIsub, hIind, hIlb⟩
      refine ⟨I, hIsub.trans (Finset.erase_subset u S), hIind, ?_⟩
      have hS_eq : ((S.erase u).card : ℝ) = (S.card : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem huS, Nat.cast_sub (Finset.card_pos.mpr ⟨u, huS⟩), Nat.cast_one]
      have hE_le : ((edgePairs G (S.erase u)).card : ℝ) ≤ ((edgePairs G S).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
          (Finset.product_subset_product (Finset.erase_subset u S) (Finset.erase_subset u S)))
      have hT_le_r : ((triFinset G (S.erase u)).card : ℝ) + 1 ≤ ((triFinset G S).card : ℝ) := by
        exact_mod_cast hT_le
      nlinarith
    · have hTempty : triFinset G S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hTne
      have htf : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, G.Adj u v → G.Adj v w → ¬ G.Adj u w := by
        intro u hu v hv w hw h1 h2 h3
        have : (u, v, w) ∈ triFinset G S := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hu, Finset.mem_product.mpr ⟨hv, hw⟩⟩, h1, h2, h3⟩
        simp [hTempty] at this
      rcases shearer_triangle_free_indepSet_lb G S.card S rfl htf with ⟨I, hIsub, hIind, hIlb⟩
      refine ⟨I, hIsub, hIind, ?_⟩
      rw [hTempty, Finset.card_empty, Nat.cast_zero, mul_zero, sub_zero]
      have hsum_tang : cW * (S.card : ℝ) + shearerF' D₀ * ((edgePairs G S).card : ℝ) ≤
          ∑ u ∈ S, shearerF ((nbrIn G S u).card : ℝ) := by
        have heq : cW * (S.card : ℝ) + shearerF' D₀ * ((edgePairs G S).card : ℝ) =
            ∑ u ∈ S, (shearerF D₀ + (((nbrIn G S u).card : ℝ) - D₀) * shearerF' D₀) := by
          rw [card_edgePairs_eq_sum_deg, Nat.cast_sum, Finset.mul_sum]
          calc cW * (S.card : ℝ) + ∑ u ∈ S, shearerF' D₀ * ((nbrIn G S u).card : ℝ)
              = ∑ _u ∈ S, cW + ∑ u ∈ S, shearerF' D₀ * ((nbrIn G S u).card : ℝ) := by simp [mul_comm]
            _ = ∑ u ∈ S, (cW + shearerF' D₀ * ((nbrIn G S u).card : ℝ)) := by
                rw [← Finset.sum_add_distrib]
            _ = _ := Finset.sum_congr rfl fun u _ => by dsimp only [cW]; ring
        rw [heq]
        exact Finset.sum_le_sum fun u _ => shearerF_tangent_le hD₀ (by positivity)
      linarith

/-! ### 5. Exact Bernoulli Subsampling Lemma -/

/-- For any `A ⊆ S` and `p : ℝ`, the Bernoulli weight sum over `R ⊆ S` containing `A` is `p^|A|`. -/
private lemma sum_bernoulli_supset {α : Type*} [DecidableEq α]
    (S A : Finset α) (hAS : A ⊆ S) (p : ℝ) :
    ∑ R ∈ S.powerset.filter (fun R => A ⊆ R),
      p ^ R.card * (1 - p) ^ (S.card - R.card) = p ^ A.card := by
  let D := S \ A
  have hbij : ∑ R ∈ S.powerset.filter (fun R => A ⊆ R),
      p ^ R.card * (1 - p) ^ (S.card - R.card) =
      ∑ T ∈ D.powerset, p ^ A.card * (p ^ T.card * (1 - p) ^ (D.card - T.card)) := by
    refine Finset.sum_bij (fun R _ => R \ A) ?_ ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRp, _⟩
      exact Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hRp) (Finset.Subset.refl A))
    · intro R₁ h1 R₂ h2 heq
      have hA1 := (Finset.mem_filter.mp h1).2
      have hA2 := (Finset.mem_filter.mp h2).2
      ext x; by_cases hx : x ∈ A
      · simp [hA1 hx, hA2 hx]
      · have := Finset.ext_iff.mp heq x
        simpa [hx] using this
    · intro T hT
      have hTD : T ⊆ D := Finset.mem_powerset.mp hT
      refine ⟨A ∪ T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset hAS (hTD.trans Finset.sdiff_subset)), Finset.subset_union_left⟩, ?_⟩
      ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hxA | hxT, hnx⟩
        · exact absurd hxA hnx
        · exact hxT
      · intro hxT; exact ⟨Or.inr hxT, (Finset.mem_sdiff.mp (hTD hxT)).2⟩
    · intro R hR
      rcases Finset.mem_filter.mp hR with ⟨hRp, hAR⟩
      have hRS : R ⊆ S := Finset.mem_powerset.mp hRp
      have hcR : R.card = A.card + (R \ A).card := by
        have := Finset.card_sdiff_add_card_eq_card hAR
        omega
      have hcS : S.card = A.card + D.card := by
        have := Finset.card_sdiff_add_card_eq_card hAS
        dsimp only [D]
        omega
      have hdiff : S.card - (A.card + (R \ A).card) = D.card - (R \ A).card := by omega
      rw [hcR, hdiff, pow_add]; ring
  rw [hbij, ← Finset.mul_sum]
  have hsum1 : ∑ T ∈ D.powerset, p ^ T.card * (1 - p) ^ (D.card - T.card) = 1 := by
    have hbin : (1 : ℝ) = ∑ m ∈ Finset.range (D.card + 1),
        p ^ m * (1 - p) ^ (D.card - m) * (D.card.choose m : ℝ) := by
      have hb := add_pow p (1 - p) D.card
      rwa [show p + (1 - p) = (1 : ℝ) by ring, one_pow] at hb
    have hpart : ∑ T ∈ D.powerset, p ^ T.card * (1 - p) ^ (D.card - T.card) =
        ∑ k ∈ Finset.range (D.card + 1),
          ∑ T ∈ D.powersetCard k, p ^ k * (1 - p) ^ (D.card - k) := by
      have hdisj : Set.PairwiseDisjoint (Finset.range (D.card + 1) : Set ℕ)
          (fun k => D.powersetCard k) := by
        intro i _ j _ hij
        change Disjoint (D.powersetCard i) (D.powersetCard j)
        rw [Finset.disjoint_left]
        intro T hi hj
        exact hij ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
      have hunion : D.powerset = (Finset.range (D.card + 1)).biUnion (fun k => D.powersetCard k) := by
        ext T; simp only [Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨fun hT => ⟨T.card, Nat.lt_succ_of_le (Finset.card_le_card hT), hT, rfl⟩,
               fun ⟨_, _, hT, _⟩ => hT⟩
      rw [hunion, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun T hT => ?_
      rw [(Finset.mem_powersetCard.mp hT).2]
    calc ∑ T ∈ D.powerset, p ^ T.card * (1 - p) ^ (D.card - T.card)
        = ∑ k ∈ Finset.range (D.card + 1),
            ∑ T ∈ D.powersetCard k, p ^ k * (1 - p) ^ (D.card - k) := hpart
      _ = ∑ k ∈ Finset.range (D.card + 1),
            p ^ k * (1 - p) ^ (D.card - k) * (D.card.choose k : ℝ) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
            ring
      _ = 1 := hbin.symm
  rw [hsum1, mul_one]

/-- **Subsampled Linearized Shearer Independence Number Theorem**:
For ANY finite simple graph `G`, ANY vertex subset `S`, ANY `D₀ ≥ 0`, and ANY `p ∈ [0, 1]`,
with `cW = shearerF D₀ - D₀ * shearerF' D₀`, there exists an independent set `I ⊆ S` with
`cW * p * |S| + shearerF' D₀ * p^2 * |edgePairs G S| - cW * p^3 * |triFinset G S| ≤ |I|`. -/
theorem shearer_subsample_indepSet_lb (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (D₀ p : ℝ) (hD₀ : 0 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ I ⊆ S, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧
      (shearerF D₀ - D₀ * shearerF' D₀) * p * (S.card : ℝ) +
        shearerF' D₀ * p ^ 2 * ((edgePairs G S).card : ℝ) -
        (shearerF D₀ - D₀ * shearerF' D₀) * p ^ 3 * ((triFinset G S).card : ℝ) ≤ (I.card : ℝ) := by
  set cW := shearerF D₀ - D₀ * shearerF' D₀
  let w (R : Finset V) : ℝ := p ^ R.card * (1 - p) ^ (S.card - R.card)
  let score (R : Finset V) : ℝ :=
    cW * (R.card : ℝ) + shearerF' D₀ * ((edgePairs G R).card : ℝ) - cW * ((triFinset G R).card : ℝ)
  have hw_nn : ∀ R, 0 ≤ w R := fun R => by
    dsimp only [w]
    exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)
  have hw_sum : ∑ R ∈ S.powerset, w R = 1 := by
    have h := sum_bernoulli_supset S ∅ (Finset.empty_subset S) p
    have hfilt : S.powerset.filter (fun R => (∅ : Finset V) ⊆ R) = S.powerset :=
      Finset.filter_true_of_mem (fun _ _ => Finset.empty_subset _)
    rw [hfilt, Finset.card_empty, pow_zero] at h
    exact h
  have hexp_S : ∑ R ∈ S.powerset, w R * (R.card : ℝ) = p * (S.card : ℝ) := by
    calc ∑ R ∈ S.powerset, w R * (R.card : ℝ)
        = ∑ R ∈ S.powerset, ∑ x ∈ S, (if x ∈ R then w R else 0) := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hRS : R ⊆ S := Finset.mem_powerset.mp hR
            calc w R * (R.card : ℝ)
                = ∑ _x ∈ R, w R := by simp [mul_comm]
              _ = ∑ x ∈ S.filter (· ∈ R), w R := by
                    congr 1; ext x; simp only [Finset.mem_filter]
                    exact ⟨fun hx => ⟨hRS hx, hx⟩, fun hx => hx.2⟩
              _ = _ := Finset.sum_filter _ _
      _ = ∑ x ∈ S, ∑ R ∈ S.powerset.filter (fun R => {x} ⊆ R), w R := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [← Finset.sum_filter]
            congr 1; ext R; simp
      _ = ∑ x ∈ S, p := by
            refine Finset.sum_congr rfl fun x hx => ?_
            simpa using sum_bernoulli_supset S {x} (Finset.singleton_subset_iff.mpr hx) p
      _ = p * (S.card : ℝ) := by simp [mul_comm]
  have hexp_E : ∑ R ∈ S.powerset, w R * ((edgePairs G R).card : ℝ) =
      p ^ 2 * ((edgePairs G S).card : ℝ) := by
    calc ∑ R ∈ S.powerset, w R * ((edgePairs G R).card : ℝ)
        = ∑ R ∈ S.powerset, ∑ q ∈ edgePairs G S, (if ({q.1, q.2} : Finset V) ⊆ R then w R else 0) := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hRS : R ⊆ S := Finset.mem_powerset.mp hR
            calc w R * ((edgePairs G R).card : ℝ)
                = ∑ _q ∈ edgePairs G R, w R := by simp [mul_comm]
              _ = ∑ q ∈ (edgePairs G S).filter (fun q => ({q.1, q.2} : Finset V) ⊆ R), w R := by
                    congr 1; ext q
                    simp only [edgePairs, Finset.mem_filter, Finset.mem_product,
                      Finset.insert_subset_iff, Finset.singleton_subset_iff]
                    constructor
                    · rintro ⟨⟨h1, h2⟩, ha⟩; exact ⟨⟨⟨hRS h1, hRS h2⟩, ha⟩, h1, h2⟩
                    · rintro ⟨⟨_, ha⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, ha⟩
              _ = _ := Finset.sum_filter _ _
      _ = ∑ q ∈ edgePairs G S, ∑ R ∈ S.powerset.filter (fun R => ({q.1, q.2} : Finset V) ⊆ R), w R := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
      _ = ∑ _q ∈ edgePairs G S, p ^ 2 := by
            refine Finset.sum_congr rfl fun q hq => ?_
            rcases Finset.mem_filter.mp hq with ⟨hprod, hadj⟩
            rcases Finset.mem_product.mp hprod with ⟨h1, h2⟩
            have hsub : ({q.1, q.2} : Finset V) ⊆ S :=
              Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩
            have hc : ({q.1, q.2} : Finset V).card = 2 :=
              Finset.card_pair (G.ne_of_adj hadj)
            rw [sum_bernoulli_supset S {q.1, q.2} hsub p, hc]
      _ = p ^ 2 * ((edgePairs G S).card : ℝ) := by simp [mul_comm]
  have hexp_T : ∑ R ∈ S.powerset, w R * ((triFinset G R).card : ℝ) =
      p ^ 3 * ((triFinset G S).card : ℝ) := by
    calc ∑ R ∈ S.powerset, w R * ((triFinset G R).card : ℝ)
        = ∑ R ∈ S.powerset, ∑ q ∈ triFinset G S,
            (if ({q.1, q.2.1, q.2.2} : Finset V) ⊆ R then w R else 0) := by
            refine Finset.sum_congr rfl fun R hR => ?_
            have hRS : R ⊆ S := Finset.mem_powerset.mp hR
            calc w R * ((triFinset G R).card : ℝ)
                = ∑ _q ∈ triFinset G R, w R := by simp [mul_comm]
              _ = ∑ q ∈ (triFinset G S).filter (fun q => ({q.1, q.2.1, q.2.2} : Finset V) ⊆ R), w R := by
                    congr 1; ext q
                    simp only [triFinset, Finset.mem_filter, Finset.mem_product,
                      Finset.insert_subset_iff, Finset.singleton_subset_iff]
                    constructor
                    · rintro ⟨⟨h1, h2, h3⟩, ha⟩; exact ⟨⟨⟨hRS h1, hRS h2, hRS h3⟩, ha⟩, h1, h2, h3⟩
                    · rintro ⟨⟨_, ha⟩, h1, h2, h3⟩; exact ⟨⟨h1, h2, h3⟩, ha⟩
              _ = _ := Finset.sum_filter _ _
      _ = ∑ q ∈ triFinset G S,
            ∑ R ∈ S.powerset.filter (fun R => ({q.1, q.2.1, q.2.2} : Finset V) ⊆ R), w R := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => (Finset.sum_filter _ _).symm
      _ = ∑ _q ∈ triFinset G S, p ^ 3 := by
            refine Finset.sum_congr rfl fun q hq => ?_
            rcases Finset.mem_filter.mp hq with ⟨hprod, ha1, ha2, ha3⟩
            rcases Finset.mem_product.mp hprod with ⟨h1, h23⟩
            rcases Finset.mem_product.mp h23 with ⟨h2, h3⟩
            have hsub : ({q.1, q.2.1, q.2.2} : Finset V) ⊆ S :=
              Finset.insert_subset_iff.mpr ⟨h1,
                Finset.insert_subset_iff.mpr ⟨h2, Finset.singleton_subset_iff.mpr h3⟩⟩
            have h12 : q.1 ≠ q.2.1 := G.ne_of_adj ha1
            have h23' : q.2.1 ≠ q.2.2 := G.ne_of_adj ha2
            have h13 : q.1 ≠ q.2.2 := G.ne_of_adj ha3
            have hc : ({q.1, q.2.1, q.2.2} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [h12, h13]),
                  Finset.card_insert_of_notMem (by simp [h23']), Finset.card_singleton]
            rw [sum_bernoulli_supset S {q.1, q.2.1, q.2.2} hsub p, hc]
      _ = p ^ 3 * ((triFinset G S).card : ℝ) := by simp [mul_comm]
  set E := cW * p * (S.card : ℝ) + shearerF' D₀ * p ^ 2 * ((edgePairs G S).card : ℝ) -
    cW * p ^ 3 * ((triFinset G S).card : ℝ)
  have hexp_total : ∑ R ∈ S.powerset, w R * score R = E := by
    have hdist : ∀ R, w R * score R =
        cW * (w R * (R.card : ℝ)) + shearerF' D₀ * (w R * ((edgePairs G R).card : ℝ)) -
        cW * (w R * ((triFinset G R).card : ℝ)) := fun R => by dsimp only [score]; ring
    simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hexp_S, hexp_E, hexp_T]
    dsimp only [E]; ring
  -- Some R ∈ S.powerset satisfies E ≤ score R.
  have hex : ∃ R ∈ S.powerset, E ≤ score R := by
    by_contra hall
    push Not at hall
    have hlt : ∑ R ∈ S.powerset, w R * score R < ∑ R ∈ S.powerset, w R * E := by
      have hle : ∀ R ∈ S.powerset, w R * score R ≤ w R * E := fun R hR =>
        mul_le_mul_of_nonneg_left (hall R hR).le (hw_nn R)
      by_contra hge
      push Not at hge
      have heq_all : ∀ R ∈ S.powerset, w R * score R = w R * E :=
        (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hge)
      have hsum_pos : 0 < ∑ R ∈ S.powerset, w R := by rw [hw_sum]; norm_num
      have hex_pos : ∃ R0 ∈ S.powerset, 0 < w R0 := by
        by_contra hnp; push Not at hnp
        have : ∑ R ∈ S.powerset, w R ≤ 0 := Finset.sum_nonpos hnp
        linarith
      rcases hex_pos with ⟨R0, hR0, hwR0⟩
      have hEq := heq_all R0 hR0
      have hlt' := hall R0 hR0
      nlinarith
    rw [← Finset.sum_mul, hw_sum, one_mul, hexp_total] at hlt
    exact lt_irrefl E hlt
  rcases hex with ⟨R, hRp, hER⟩
  rcases shearer_linearized_indepSet_lb G D₀ hD₀ (triFinset G R).card R rfl with ⟨I, hIR, hIind, hIlb⟩
  exact ⟨I, hIR.trans (Finset.mem_powerset.mp hRp), hIind, hER.trans hIlb⟩

end GraphDefs

end Erdos811.ShearerIndep
