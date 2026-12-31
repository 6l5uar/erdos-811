import Erdos811.Core
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.ConstantSlackCycles
import Erdos811.ConsumptionSubtractedAbel
import Erdos811.SlackEndToEnd
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Universal Constant-Slack Subdivisions (`ConstantSlackSubdivisions.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Generalizes `ConstantSlackCycles.lean` (`m₀(C_k) ≤ k + 3`) from cycles to **EVERY**
connected finite multigraph `F` (`2 ≤ v₀ ≤ q` edges, loop-free) uniformly subdivided
to edge length `L ≥ 120 * q² + 12000`:

1. **`q_mul_ubF2_lt_eighth`:** Single-shot closed-form bound
   `q * ubF2 m L < 1 / 8` for ALL `q ≥ 2`, `L ≥ 120 * q² + 12000`, `m ∈ [qL + 2q, 3qL]`.
2. **`hasPositiveRainbowDensityAt_subdiv`:** Positive rainbow density across the entire
   interval `m ∈ [qL + 2q, 3qL]` (zero spectral theory, zero Janson, zero Stirling).
3. **`hasRainbow_subdiv_constant_slack` & `hasBalancedRainbowPropertyAt_subdiv_constant_slack`:**
   Constant slack `m₀(F(L)) ≤ E(F(L)) + 2 * q(F)` for **ALL `m ≥ qL + 2q`** (bridging
   `m > 3qL` via `ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3`).
4. **Concrete Corollaries (+ `FormalConjectures` bridges):**
   - Balanced `Θ_{L,L,L}` (`q = 3, L ≥ 13,080`): **`m₀(Θ_{L,L,L}) ≤ 3L + 6`**.
   - Balanced `K₄`-subdivision (`q = 6, L ≥ 16,320`): **`m₀(K₄(L)) ≤ 6L + 12`**.
-/

namespace Erdos811.ConstantSlackSubdivisions

open Finset SimpleGraph Erdos811 Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers
open Erdos811.ConstantSlackCycles Erdos811.EndToEnd
open scoped BigOperators Classical

/-! ### 1. Uniform `L`-Subdivision Graph `graphSubdiv` -/

/-- Vertex index along path `i : Fin q` at step `j : Fin (L + 1)` in the uniform `L`-subdivision
of a `v₀`-vertex, `q`-edge loopless multigraph `ep`. -/
def subdivVertex (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (i : Fin q) (j : Fin (L + 1)) : Fin (v₀ + q * (L - 1)) :=
  if h0 : j.val = 0 then ⟨(ep i).1.val, by omega⟩
  else if hL : j.val = L then ⟨(ep i).2.val, by omega⟩
  else ⟨v₀ + i.val * (L - 1) + (j.val - 1), by
    have hi : i.val + 1 ≤ q := i.isLt
    have hj : j.val - 1 < L - 1 := by omega
    have hm : (i.val + 1) * (L - 1) ≤ q * (L - 1) := Nat.mul_le_mul_right _ hi
    rw [add_mul, one_mul] at hm
    omega⟩

lemma subdivVertex_zero (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀) (i : Fin q) :
    (subdivVertex v₀ q L ep i ⟨0, by omega⟩).val = (ep i).1.val := by
  simp [subdivVertex]

lemma subdivVertex_last (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀) (i : Fin q) (hL : 1 ≤ L) :
    (subdivVertex v₀ q L ep i ⟨L, by omega⟩).val = (ep i).2.val := by
  simp [subdivVertex, show L ≠ 0 by omega]

lemma subdivVertex_internal_val (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀)
    (i : Fin q) (j : Fin (L + 1)) (h0 : 0 < j.val) (hL : j.val < L) :
    (subdivVertex v₀ q L ep i j).val = v₀ + i.val * (L - 1) + (j.val - 1) := by
  simp [subdivVertex, show j.val ≠ 0 by omega, show j.val ≠ L by omega]

lemma subdivVertex_step_ne {v₀ q L : ℕ} (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L)
    (i : Fin q) (s : Fin L) :
    subdivVertex v₀ q L ep i s.castSucc ≠ subdivVertex v₀ q L ep i s.succ := by
  intro heq
  have hv := congrArg Fin.val heq
  by_cases h0 : s.val = 0
  · have h1 := subdivVertex_zero v₀ q L ep i
    have h2 := subdivVertex_internal_val v₀ q L ep i s.succ (by simp) (by simp; omega)
    have hs : s.castSucc = ⟨0, by omega⟩ := Fin.ext h0
    rw [hs] at hv; rw [h1, h2] at hv; have := (ep i).1.isLt; omega
  · by_cases hlast : s.val + 1 = L
    · have h1 := subdivVertex_internal_val v₀ q L ep i s.castSucc (by simp; omega) (by simp)
      have h2 := subdivVertex_last v₀ q L ep i (by omega)
      have hs : s.succ = ⟨L, by omega⟩ := Fin.ext (by simp [hlast])
      rw [hs] at hv; rw [h1, h2] at hv; have := (ep i).2.isLt; omega
    · have h1 := subdivVertex_internal_val v₀ q L ep i s.castSucc (by simp; omega) (by simp)
      have h2 := subdivVertex_internal_val v₀ q L ep i s.succ (by simp) (by simp; omega)
      rw [h1, h2] at hv; simp at hv; omega

/-- Uniform `L`-subdivision graph on `Fin (v₀ + q * (L - 1))`. -/
def graphSubdiv (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L) :
    SimpleGraph (Fin (v₀ + q * (L - 1))) where
  Adj x y := ∃ (i : Fin q) (s : Fin L),
    s(x, y) = s(subdivVertex v₀ q L ep i s.castSucc, subdivVertex v₀ q L ep i s.succ)
  symm := ⟨fun _ _ ⟨i, s, h⟩ => ⟨i, s, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun x ⟨i, s, h⟩ => by
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact subdivVertex_step_ne ep hL i s (h1.symm.trans h2)
    · exact subdivVertex_step_ne ep hL i s (h2.symm.trans h1)⟩

instance instDecidableRelGraphSubdiv (v₀ q L : ℕ) (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L) :
    DecidableRel (graphSubdiv v₀ q L ep hL).Adj := fun x y =>
  inferInstanceAs (Decidable (∃ (i : Fin q) (s : Fin L),
    s(x, y) = s(subdivVertex v₀ q L ep i s.castSucc, subdivVertex v₀ q L ep i s.succ)))

/-- Every edge index `(i, s)` is uniquely determined by its undirected edge pair (for `L ≥ 2`, loopless `ep`). -/
private lemma subdiv_edge_inj {v₀ q L : ℕ} (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    {i₁ i₂ : Fin q} {s₁ s₂ : Fin L}
    (heq : s(subdivVertex v₀ q L ep i₁ s₁.castSucc, subdivVertex v₀ q L ep i₁ s₁.succ) =
           s(subdivVertex v₀ q L ep i₂ s₂.castSucc, subdivVertex v₀ q L ep i₂ s₂.succ)) :
    i₁ = i₂ ∧ s₁ = s₂ := by
  have hint_decode : ∀ (i : Fin q) (j : Fin (L + 1)), 0 < j.val → j.val < L →
      v₀ ≤ (subdivVertex v₀ q L ep i j).val ∧
      ((subdivVertex v₀ q L ep i j).val - v₀) / (L - 1) = i.val ∧
      ((subdivVertex v₀ q L ep i j).val - v₀) % (L - 1) = j.val - 1 := fun i j h0 hlt => by
    have hv := subdivVertex_internal_val v₀ q L ep i j h0 hlt
    have hL1 : 0 < L - 1 := by omega
    refine ⟨by omega, ?_, ?_⟩
    · rw [hv, add_assoc, Nat.add_sub_cancel_left, mul_comm i.val (L - 1),
          Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega : j.val - 1 < L - 1), add_zero]
    · rw [hv, add_assoc, Nat.add_sub_cancel_left, mul_comm i.val (L - 1),
          Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j.val - 1 < L - 1)]
  have hbr_lt : ∀ (i : Fin q) (j : Fin (L + 1)), j.val = 0 ∨ j.val = L →
      (subdivVertex v₀ q L ep i j).val < v₀ := fun i j hj => by
    rcases hj with h0 | hlast
    · have : j = ⟨0, by omega⟩ := Fin.ext h0; rw [this, subdivVertex_zero]; exact (ep i).1.isLt
    · have : j = ⟨L, by omega⟩ := Fin.ext hlast; rw [this, subdivVertex_last v₀ q L ep i (by omega)]; exact (ep i).2.isLt
  have hmatch_int : ∀ (i₁' i₂' : Fin q) (j₁ j₂ : Fin (L + 1)),
      0 < j₁.val → j₁.val < L →
      subdivVertex v₀ q L ep i₁' j₁ = subdivVertex v₀ q L ep i₂' j₂ →
      i₁' = i₂' ∧ j₁ = j₂ := fun i₁' i₂' j₁ j₂ h0 hlt he => by
    have hv := congrArg Fin.val he
    have hd1 := hint_decode i₁' j₁ h0 hlt
    by_cases h20 : j₂.val = 0
    · have := hbr_lt i₂' j₂ (Or.inl h20); omega
    · by_cases h2L : j₂.val = L
      · have := hbr_lt i₂' j₂ (Or.inr h2L); omega
      · have hd2 := hint_decode i₂' j₂ (by omega) (by omega)
        rw [hv] at hd1
        exact ⟨Fin.ext (hd1.2.1.symm.trans hd2.2.1), Fin.ext (by have := hd1.2.2.symm.trans hd2.2.2; omega)⟩
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · by_cases h0 : s₁.val = 0
    · have hm := hmatch_int i₁ i₂ s₁.succ s₂.succ (by simp) (by simp; omega) hb
      exact ⟨hm.1, Fin.ext (by have := congrArg Fin.val hm.2; simp at this; omega)⟩
    · have hm := hmatch_int i₁ i₂ s₁.castSucc s₂.castSucc (by simp; omega) (by simp) ha
      exact ⟨hm.1, Fin.ext (by have := congrArg Fin.val hm.2; simp at this; omega)⟩
  · by_cases h0 : s₁.val = 0
    · have hm := hmatch_int i₁ i₂ s₁.succ s₂.castSucc (by simp) (by simp; omega) hb
      have hv := congrArg Fin.val ha
      by_cases h2L : s₂.val + 1 = L
      · have h1z : s₁.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [h0])
        have h2l : s₂.succ = ⟨L, by omega⟩ := Fin.ext (by simp [h2L])
        rw [h1z, h2l, subdivVertex_zero, subdivVertex_last v₀ q L ep i₂ (by omega), ← hm.1] at hv
        exact (hloopless i₁ (Fin.ext hv)).elim
      · have hb1 := hbr_lt i₁ s₁.castSucc (Or.inl (by simp [h0]))
        have hd2 := hint_decode i₂ s₂.succ (by simp) (by simp; omega)
        have hlt2 := hd2.1; omega
    · by_cases h1L : s₁.val + 1 = L
      · have hm := hmatch_int i₁ i₂ s₁.castSucc s₂.succ (by simp; omega) (by simp) ha
        have hv := congrArg Fin.val hb
        by_cases h20 : s₂.val = 0
        · have h1l : s₁.succ = ⟨L, by omega⟩ := Fin.ext (by simp [h1L])
          have h2z : s₂.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp [h20])
          rw [h1l, h2z, subdivVertex_last v₀ q L ep i₁ (by omega), subdivVertex_zero, ← hm.1] at hv
          exact (hloopless i₁ (Fin.ext hv.symm)).elim
        · have hb1 := hbr_lt i₁ s₁.succ (Or.inr (by simp [h1L]))
          have hd2 := hint_decode i₂ s₂.castSucc (by simp; omega) (by simp)
          have hlt2 := hd2.1; omega
      · have hm1 := hmatch_int i₁ i₂ s₁.castSucc s₂.succ (by simp; omega) (by simp) ha
        have hm2 := hmatch_int i₁ i₂ s₁.succ s₂.castSucc (by simp) (by simp; omega) hb
        have hv1 := congrArg Fin.val hm1.2
        have hv2 := congrArg Fin.val hm2.2
        simp at hv1 hv2; omega

/-- Exact edge count: `e(graphSubdiv v₀ q L ep) = q * L`. -/
lemma graphSubdiv_edgeFinset_card {v₀ q L : ℕ} (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2) :
    (graphSubdiv v₀ q L ep hL).edgeFinset.card = q * L := by
  have heq : (graphSubdiv v₀ q L ep hL).edgeFinset =
      (Finset.univ : Finset (Fin q × Fin L)).image fun p =>
        s(subdivVertex v₀ q L ep p.1 p.2.castSucc, subdivVertex v₀ q L ep p.1 p.2.succ) := by
    ext ed; refine Sym2.ind (fun x y => ?_) ed
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
    exact ⟨fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩, fun ⟨i, s, h⟩ => ⟨i, s, h.symm⟩⟩
  rw [heq, Finset.card_image_of_injOn]
  · simp [Fintype.card_prod]
  · intro p₁ _ p₂ _ h
    rcases subdiv_edge_inj ep hL hloopless h with ⟨hi, hs⟩
    exact Prod.ext hi hs

/-- Every vertex of `graphSubdiv` has back-degree `≤ 2` (in the canonical branch-first order!). -/
lemma graphSubdiv_backDeg_le_two {v₀ q L : ℕ} (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L)
    (x : Fin (v₀ + q * (L - 1))) :
    Erdos811.LinearDegeneracy.backDeg (graphSubdiv v₀ q L ep hL) x ≤ 2 := by
  by_cases hbr : x.val < v₀
  · have hzero : Erdos811.LinearDegeneracy.backDeg (graphSubdiv v₀ q L ep hL) x = 0 := by
      unfold Erdos811.LinearDegeneracy.backDeg
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ ⟨hyx, i, s, hs⟩
      have h1_lt : y.val < v₀ := by omega
      have hbr_edge : ∀ (j : Fin (L + 1)), 0 < j.val → j.val < L →
          v₀ ≤ (subdivVertex v₀ q L ep i j).val := fun j h0 hlt => by
        rw [subdivVertex_internal_val v₀ q L ep i j h0 hlt]; omega
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · by_cases h0 : s.val = 0
        · have := hbr_edge s.succ (by simp) (by simp; omega); rw [← hb] at this; omega
        · have := hbr_edge s.castSucc (by simp; omega) (by simp); rw [← ha] at this; omega
      · by_cases h0 : s.val = 0
        · have := hbr_edge s.succ (by simp) (by simp; omega); rw [← ha] at this; omega
        · have := hbr_edge s.castSucc (by simp; omega) (by simp); rw [← hb] at this; omega
    omega
  · -- Internal vertex `x`: lies uniquely at `(i₀, j₀)` with `0 < j₀ < L`, so has at most 2 neighbors!
    let off := x.val - v₀
    have hL1 : 0 < L - 1 := by omega
    have hi_lt : off / (L - 1) < q :=
      Nat.div_lt_of_lt_mul (show off < (L - 1) * q by
        have hx := x.isLt; have hmc := mul_comm q (L - 1); dsimp only [off]; omega)
    let i₀ : Fin q := ⟨off / (L - 1), hi_lt⟩
    let j₀ : Fin (L + 1) := ⟨off % (L - 1) + 1, by have := Nat.mod_lt off hL1; omega⟩
    have hj0_pos : 0 < j₀.val := by dsimp [j₀]; omega
    have hj0_lt : j₀.val < L := by dsimp [j₀]; have := Nat.mod_lt off hL1; omega
    have hx_eq : subdivVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
      rw [subdivVertex_internal_val v₀ q L ep i₀ j₀ hj0_pos hj0_lt]
      dsimp [i₀, j₀, off]
      have hdm := Nat.div_add_mod (x.val - v₀) (L - 1)
      rw [mul_comm] at hdm
      omega)
    let p_prev : Fin (v₀ + q * (L - 1)) := subdivVertex v₀ q L ep i₀ ⟨j₀.val - 1, by omega⟩
    let p_next : Fin (v₀ + q * (L - 1)) := subdivVertex v₀ q L ep i₀ ⟨j₀.val + 1, by omega⟩
    have hsub : (graphSubdiv v₀ q L ep hL).neighborFinset x ⊆ {p_prev, p_next} := by
      intro y hy
      rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hy with ⟨i, s, hs⟩
      have hmatch : ∀ (j : Fin (L + 1)), 0 < j.val → j.val < L →
          subdivVertex v₀ q L ep i j = x → i = i₀ ∧ j = j₀ := fun j h0 hlt he => by
        rw [← hx_eq] at he
        have hv := congrArg Fin.val he
        rw [subdivVertex_internal_val v₀ q L ep i j h0 hlt,
            subdivVertex_internal_val v₀ q L ep i₀ j₀ hj0_pos hj0_lt] at hv
        have hdm1 : (i.val * (L - 1) + (j.val - 1)) = (i₀.val * (L - 1) + (j₀.val - 1)) := by omega
        have hi_eq : i.val = i₀.val := by
          have e1 : ((L - 1) * i.val + (j.val - 1)) / (L - 1) = i.val := by
            rw [Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega : j.val - 1 < L - 1), add_zero]
          have e2 : ((L - 1) * i₀.val + (j₀.val - 1)) / (L - 1) = i₀.val := by
            rw [Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega : j₀.val - 1 < L - 1), add_zero]
          rw [show (L - 1) * i.val = i.val * (L - 1) by ring] at e1
          rw [show (L - 1) * i₀.val = i₀.val * (L - 1) by ring] at e2
          rw [← e1, hdm1, e2]
        exact ⟨Fin.ext hi_eq, Fin.ext (by rw [hi_eq] at hdm1; omega)⟩
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have h0 : 0 < s.val := by
          by_contra hz; push Not at hz
          have hs0 : s.castSucc = ⟨0, by omega⟩ := Fin.ext (by simp; omega)
          have := subdivVertex_zero v₀ q L ep i
          rw [hs0] at ha; rw [← ha] at this; have := (ep i).1.isLt; omega
        rcases hmatch s.castSucc h0 (by simp) ha.symm with ⟨rfl, hj⟩
        refine Or.inr ?_; dsimp only [p_next]; rw [hb]; congr 1; apply Fin.ext
        have := congrArg Fin.val hj; simp at this ⊢; omega
      · have hlt : s.val + 1 < L := by
          by_contra hz; push Not at hz
          have hsL : s.succ = ⟨L, by omega⟩ := Fin.ext (by simp; omega)
          have := subdivVertex_last v₀ q L ep i (by omega)
          rw [hsL] at ha; rw [← ha] at this; have := (ep i).2.isLt; omega
        rcases hmatch s.succ (by simp) (by simp; omega) ha.symm with ⟨rfl, hj⟩
        refine Or.inl ?_; dsimp only [p_prev]; rw [hb]; congr 1; apply Fin.ext
        have := congrArg Fin.val hj; simp at this ⊢; omega
    calc Erdos811.LinearDegeneracy.backDeg (graphSubdiv v₀ q L ep hL) x
        ≤ ((graphSubdiv v₀ q L ep hL).neighborFinset x).card :=
          Finset.card_le_card fun y hy => (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (Finset.mem_filter.mp hy).2.2.symm
      _ ≤ ({p_prev, p_next} : Finset _).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two

/-- Connectedness predicate on the base multigraph `(Fin v₀, ep)`. -/
def BaseConnected (v₀ q : ℕ) (ep : Fin q → Fin v₀ × Fin v₀) : Prop :=
  ∀ a b : Fin v₀, Relation.ReflTransGen
    (fun x y => ∃ i : Fin q, ep i = (x, y) ∨ ep i = (y, x)) a b

lemma graphSubdiv_connected_of_base {v₀ q L : ℕ} (ep : Fin q → Fin v₀ × Fin v₀) (hL : 2 ≤ L)
    (hconn : BaseConnected v₀ q ep) :
    ∀ x y : Fin (v₀ + q * (L - 1)), Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj x y := by
  have hpath_fwd : ∀ (i : Fin q) (a b : Fin (L + 1)), a.val ≤ b.val →
      Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj
        (subdivVertex v₀ q L ep i a) (subdivVertex v₀ q L ep i b) := by
    intro i a b hab
    induction hdiff : b.val - a.val generalizing b with
    | zero =>
      have : a = b := Fin.ext (by omega)
      subst this; exact Relation.ReflTransGen.refl
    | succ d ih =>
      let prev : Fin (L + 1) := ⟨b.val - 1, by omega⟩
      have hstep : (graphSubdiv v₀ q L ep hL).Adj
          (subdivVertex v₀ q L ep i prev) (subdivVertex v₀ q L ep i b) :=
        ⟨i, ⟨b.val - 1, by omega⟩, by
          have h1 : (⟨b.val - 1, by omega⟩ : Fin L).castSucc = prev := Fin.ext rfl
          have h2 : (⟨b.val - 1, by omega⟩ : Fin L).succ = b := Fin.ext (by simp; omega)
          rw [h1, h2]⟩
      exact Relation.ReflTransGen.tail (ih prev (by dsimp [prev]; omega) (by dsimp [prev]; omega)) hstep
  have hsym_rtg : ∀ {u w}, Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj u w →
      Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj w u := fun h => by
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hadj ih => exact Relation.ReflTransGen.head hadj.symm ih
  have hto_base : ∀ x : Fin (v₀ + q * (L - 1)),
      ∃ a : Fin v₀, Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj x ⟨a.val, by omega⟩ := by
    intro x
    by_cases hbr : x.val < v₀
    · exact ⟨⟨x.val, hbr⟩, Relation.ReflTransGen.refl⟩
    · let off := x.val - v₀
      have hL1 : 0 < L - 1 := by omega
      let i₀ : Fin q := ⟨off / (L - 1), Nat.div_lt_of_lt_mul (show off < (L - 1) * q by
        have hx := x.isLt; have hmc := mul_comm q (L - 1); dsimp only [off]; omega)⟩
      let j₀ : Fin (L + 1) := ⟨off % (L - 1) + 1, by have := Nat.mod_lt off hL1; omega⟩
      have hx_eq : subdivVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
        rw [subdivVertex_internal_val v₀ q L ep i₀ j₀ (by dsimp [j₀]; omega)
          (by dsimp [j₀]; have := Nat.mod_lt off hL1; omega)]
        dsimp [i₀, j₀, off]
        have hdm := Nat.div_add_mod (x.val - v₀) (L - 1)
        rw [mul_comm] at hdm; omega)
      have hz_eq : subdivVertex v₀ q L ep i₀ ⟨0, by omega⟩ = ⟨(ep i₀).1.val, by omega⟩ :=
        Fin.ext (subdivVertex_zero v₀ q L ep i₀)
      refine ⟨(ep i₀).1, ?_⟩
      rw [← hx_eq, ← hz_eq]
      exact hsym_rtg (hpath_fwd i₀ ⟨0, by omega⟩ j₀ (by change 0 ≤ _; omega))
  have hbase_rtg : ∀ a b : Fin v₀,
      Relation.ReflTransGen (graphSubdiv v₀ q L ep hL).Adj ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
    intro a b
    induction hconn a b with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u w _ hedge ih =>
      rcases hedge with ⟨i, hi | hi⟩
      · have h0 : subdivVertex v₀ q L ep i ⟨0, by omega⟩ = ⟨u.val, by omega⟩ :=
          Fin.ext (by rw [subdivVertex_zero, hi])
        have h1 : subdivVertex v₀ q L ep i ⟨L, by omega⟩ = ⟨w.val, by omega⟩ :=
          Fin.ext (by rw [subdivVertex_last v₀ q L ep i (by omega), hi])
        exact ih.trans (by rw [← h0, ← h1]; exact hpath_fwd i ⟨0, by omega⟩ ⟨L, by omega⟩ (by change 0 ≤ L; omega))
      · have h0 : subdivVertex v₀ q L ep i ⟨0, by omega⟩ = ⟨w.val, by omega⟩ :=
          Fin.ext (by rw [subdivVertex_zero, hi])
        have h1 : subdivVertex v₀ q L ep i ⟨L, by omega⟩ = ⟨u.val, by omega⟩ :=
          Fin.ext (by rw [subdivVertex_last v₀ q L ep i (by omega), hi])
        exact ih.trans (by rw [← h0, ← h1]; exact hsym_rtg (hpath_fwd i ⟨0, by omega⟩ ⟨L, by omega⟩ (by change 0 ≤ L; omega)))
  intro x y
  rcases hto_base x with ⟨a, ha⟩
  rcases hto_base y with ⟨b, hb⟩
  exact (ha.trans (hbase_rtg a b)).trans (hsym_rtg hb)

/-! ### 2. Single-Shot Closed-Form Bound: `q * ubF2 m L < 1 / 8` -/

private lemma div_sub_anti {x y : ℝ} (h1 : 1 < y) (hyx : y ≤ x) :
    x / (x - 1) ≤ y / (y - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

private lemma ubF2_single_sqrt_le {q m u2 op2 et4 ef4 : ℝ}
    (hq_pos : 0 < q) (hm_r : 24964 ≤ m) (hu2_pos : 0 < u2)
    (hef4_nn : 0 ≤ ef4) (het4_eq : et4 = op2 / m * ef4)
    (hop2_ub : op2 ≤ 1001 / 1000) (hef4_ub : ef4 / u2 ^ 4 ≤ (121 / 10 : ℝ) / q ^ 2) :
    Real.sqrt et4 / u2 ^ 2 ≤ 4 / (q * 158) := by
  have hm_pos : 0 < m := by linarith
  have hc_nn : 0 ≤ 4 / (q * 158) := div_nonneg (by norm_num) (mul_nonneg hq_pos.le (by norm_num))
  have h1 : op2 / m ≤ (1001 / 1000 : ℝ) / 24964 :=
    (div_le_div_of_nonneg_right hop2_ub hm_pos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r)
  have h2 := mul_le_mul h1 hef4_ub (div_nonneg hef4_nn (pow_nonneg hu2_pos.le 4)) (by norm_num)
  have h3 : ((1001 / 1000 : ℝ) / 24964) * ((121 / 10 : ℝ) / q ^ 2) ≤ (4 / (q * 158)) ^ 2 := by
    have heqL : ((1001 / 1000 : ℝ) / 24964) * ((121 / 10 : ℝ) / q ^ 2) =
        (121121 / 10000 : ℝ) / (q ^ 2 * 24964) := by ring
    have heqR : (4 / (q * 158)) ^ 2 = (16 : ℝ) / (q ^ 2 * 24964) := by ring
    rw [heqL, heqR]
    exact div_le_div_of_nonneg_right (by norm_num) (mul_nonneg (sq_nonneg q) (by norm_num))
  have hdiv : et4 / u2 ^ 4 ≤ (4 / (q * 158)) ^ 2 := by
    have heq : et4 / u2 ^ 4 = op2 / m * (ef4 / u2 ^ 4) := by rw [het4_eq]; ring
    rw [heq]; exact h2.trans h3
  rw [div_le_iff₀ (pow_pos hu2_pos 2)]
  have hsq_u : et4 ≤ (4 / (q * 158) * u2 ^ 2) ^ 2 := by
    have h4 := (div_le_iff₀ (pow_pos hu2_pos 4)).mp hdiv
    have hr : (4 / (q * 158) * u2 ^ 2) ^ 2 = (4 / (q * 158)) ^ 2 * u2 ^ 4 := by ring
    rwa [hr]
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg hc_nn (sq_nonneg u2), hsq_u⟩

private lemma ubF2_t1_ub {q L m u1 cr1 : ℝ}
    (hq_r : 2 ≤ q) (hL_r : 12480 ≤ L) (hm_r : 24964 ≤ m) (h120q2 : 120 * q ^ 2 ≤ L)
    (hqL_le : q * L ≤ m) (hu1_eq : u1 = m - L + 1) (hu1_ge : 12482 ≤ u1)
    (hcr1_lb : L ^ 2 / 2 ≤ cr1) (hcr1_pos : 0 < cr1) :
    q * ((2 * L / cr1) * (u1 / (u1 - 1)) * ((m - u1) * m / (u1 * (m - 1)) + 1 / m)) ≤ 9 / 12480 := by
  have hu1_pos : 0 < u1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hm_pos : 0 < m := by linarith
  have hmu1 : (m - u1) / u1 ≤ 2 / q := by
    rw [div_le_div_iff₀ hu1_pos hq_pos]; nlinarith
  have hm1 : m / (m - 1) ≤ 1001 / 1000 :=
    (div_sub_anti (by norm_num) hm_r).trans (by norm_num)
  have h1 : (m - u1) * m / (u1 * (m - 1)) ≤ (2 / q) * (1001 / 1000) := by
    rw [show (m - u1) * m / (u1 * (m - 1)) = ((m - u1) / u1) * (m / (m - 1)) by rw [div_mul_div_comm]]
    exact mul_le_mul hmu1 hm1 (div_nonneg hm_pos.le (by linarith)) (by positivity)
  have h2 : 1 / m ≤ 1 / (100 * q) := by
    rw [div_le_div_iff₀ hm_pos (by linarith)]; nlinarith
  have h3 : (2 / q) * (1001 / 1000) + 1 / (100 * q) ≤ 21 / (10 * q) := by
    have hadd := mul_le_mul_of_nonneg_right (show (2012 / 1000 : ℝ) ≤ 21 / 10 by norm_num)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hq_pos.le)
    have heq_l : (2 / q) * (1001 / 1000) + 1 / (100 * q) = (2012 / 1000 : ℝ) * (1 / q) := by ring
    have heq_r : 21 / (10 * q) = (21 / 10 : ℝ) * (1 / q) := by ring
    rwa [heq_l, heq_r]
  have hez1 : (m - u1) * m / (u1 * (m - 1)) + 1 / m ≤ 21 / (10 * q) := (add_le_add h1 h2).trans h3
  have hrat1 : u1 / (u1 - 1) ≤ 1001 / 1000 :=
    (div_sub_anti (by norm_num) hu1_ge).trans (by norm_num)
  have hcoef : q * (2 * L / cr1) ≤ 4 * q / L := by
    rw [mul_div_assoc', div_le_div_iff₀ hcr1_pos (by linarith)]
    have := mul_le_mul_of_nonneg_left hcr1_lb (show (0 : ℝ) ≤ 4 * q by linarith)
    nlinarith
  have hez_nn : 0 ≤ (m - u1) * m / (u1 * (m - 1)) + 1 / m :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_pos.le) (mul_pos hu1_pos (by linarith)).le)
      (div_nonneg (by norm_num) hm_pos.le)
  have hprod1 := mul_le_mul hrat1 hez1 hez_nn (by norm_num)
  have hstep := mul_le_mul hcoef hprod1 (mul_nonneg (div_nonneg hu1_pos.le (by linarith)) hez_nn)
    (div_nonneg (by linarith) (by linarith))
  have hlhs : q * ((2 * L / cr1) * (u1 / (u1 - 1)) * ((m - u1) * m / (u1 * (m - 1)) + 1 / m)) =
      (q * (2 * L / cr1)) * ((u1 / (u1 - 1)) * ((m - u1) * m / (u1 * (m - 1)) + 1 / m)) := by ring
  have hrhs : (4 * q / L) * ((1001 / 1000) * (21 / (10 * q))) =
      (4 * (1001 / 1000) * (21 / 10)) / L := by field_simp [hq_pos.ne']
  rw [hlhs]; refine hstep.trans ?_; rw [hrhs]
  exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL_r).trans (by norm_num)

private lemma ubF2_et4_ef4_ratio {q L m : ℕ} (hq : 2 ≤ q) (hL : 120 * q ^ 2 + 12000 ≤ L)
    (hm_lo : q * L + 2 * q ≤ m) (hm_hi : m ≤ 3 * q * L) :
    let u2 : ℕ := m - L + 2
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
  have hL_ge : 12480 ≤ L := by nlinarith
  have hm_ge : 24964 ≤ m := by nlinarith
  have hL_r : (12480 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hm_r : (24964 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hL_le_m : L ≤ m := by nlinarith
  have hqL_le : (q : ℝ) * (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q * L ≤ m by omega)
  have hm_le3 : (m : ℝ) ≤ 3 * (q : ℝ) * (L : ℝ) := by exact_mod_cast hm_hi
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (L : ℝ) + 2 := by
    change ((m - L + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub hL_le_m]; push_cast; rfl
  have hu2_ge_q : ((q : ℝ) - 1) * (L : ℝ) ≤ (u2 : ℝ) := by nlinarith
  have hu2_ge_m2 : (m : ℝ) / 2 ≤ (u2 : ℝ) := by nlinarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hqm1_ge : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by linarith
  have hmu2_le : (m : ℝ) - (u2 : ℝ) ≤ (L : ℝ) := by linarith
  have hp1_nn : 0 ≤ p1 := div_nonneg hu2_pos.le (by linarith)
  have hp2_nn : 0 ≤ p2 := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hu2_pos.le (by linarith)) (by linarith)) (by linarith))
    (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by linarith))
  have het4_nn : 0 ≤ et4 := by
    dsimp [et4, op2]
    exact mul_nonneg (add_nonneg (mul_nonneg hp1_nn (sq_nonneg _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (sq_nonneg _)) (by linarith))) (sq_nonneg _)
  have hef4_nn : 0 ≤ ef4 := by
    dsimp [ef4]
    exact add_nonneg (mul_nonneg hp1_nn (pow_nonneg (by linarith) 3))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hp2_nn) (pow_nonneg (by linarith) 3)) (by linarith))
  -- Key ratio bounds: `m / u2 ≤ 2` and `(m - u2) / u2 ≤ 2 / q`.
  have hmu_ratio : (m : ℝ) / (u2 : ℝ) ≤ 2 := by rw [div_le_iff₀ hu2_pos]; linarith
  have hLu_ratio : (L : ℝ) / (u2 : ℝ) ≤ 2 / (q : ℝ) := by
    rw [div_le_div_iff₀ hu2_pos (by linarith)]
    nlinarith
  have h3p2_ub : 3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 ≤ (12012 / 1000 : ℝ) / (q : ℝ) ^ 2 := by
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
    have hf2 : (((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2 ≤ 4 / (q : ℝ) ^ 2 := by
      have hnum : ((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1) ≤ (L : ℝ) ^ 2 := by nlinarith
      calc _ ≤ (L : ℝ) ^ 2 / (u2 : ℝ) ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
        _ = ((L : ℝ) / (u2 : ℝ)) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ (2 / (q : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hLu_ratio 2
        _ = 4 / (q : ℝ) ^ 2 := by rw [div_pow]; norm_num
    have hf3 : ((u2 : ℝ) - 1) / (u2 : ℝ) ≤ 1 := by rw [div_le_one hu2_pos]; linarith
    have hf2_nn : 0 ≤ (((m : ℝ) - (u2 : ℝ)) * ((m : ℝ) - (u2 : ℝ) - 1)) / (u2 : ℝ) ^ 2 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have hf3_nn : 0 ≤ ((u2 : ℝ) - 1) / (u2 : ℝ) := div_nonneg (by linarith) hu2_pos.le
    calc _ ≤ 3 * (1001 / 1000) * (4 / (q : ℝ) ^ 2) * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hf1 (by norm_num))
            hf2 hf2_nn (by norm_num)) hf3 hf3_nn (by positivity)
      _ = (12012 / 1000 : ℝ) / (q : ℝ) ^ 2 := by ring
  have hp1_ub : p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 ≤ (8 / 100 : ℝ) / (q : ℝ) ^ 2 := by
    have hrew : p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 = ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) := by
      dsimp [p1]; field_simp [hu2_pos.ne', (show (m : ℝ) ≠ 0 by linarith)]
    rw [hrew]
    have h1 : ((m : ℝ) / (u2 : ℝ)) ^ 3 ≤ 8 := by
      calc _ ≤ (2 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hmu_ratio 3
        _ = 8 := by norm_num
    have hq2m : 100 * (q : ℝ) ^ 2 ≤ (m : ℝ) := by
      have : 120 * (q : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast (by omega : 120 * q ^ 2 ≤ L)
      nlinarith
    calc ((m : ℝ) / (u2 : ℝ)) ^ 3 / (m : ℝ) ≤ 8 / (m : ℝ) := div_le_div_of_nonneg_right h1 (by linarith)
      _ ≤ 8 / (100 * (q : ℝ) ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hq2m
      _ = (8 / 100 : ℝ) / (q : ℝ) ^ 2 := by ring
  have hef4_ub : ef4 / (u2 : ℝ) ^ 4 ≤ (121 / 10 : ℝ) / (q : ℝ) ^ 2 := by
    have hsum : ef4 / (u2 : ℝ) ^ 4 = p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 +
        3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 := by dsimp [ef4]; ring
    rw [hsum]
    have hadd := add_le_add hp1_ub h3p2_ub
    have hc : (8 / 100 : ℝ) / (q : ℝ) ^ 2 + (12012 / 1000 : ℝ) / (q : ℝ) ^ 2 ≤ (121 / 10 : ℝ) / (q : ℝ) ^ 2 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)
    exact hadd.trans hc
  have hop2_ub : op2 ≤ 1001 / 1000 := by
    dsimp [op2]
    have h1 : 1 / (m : ℝ) ≤ 1 / 24964 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
    have h2 : 0 ≤ 1 / (m : ℝ) := div_nonneg (by norm_num) (by linarith)
    nlinarith
  have het4_eq : et4 = op2 / (m : ℝ) * ef4 := by dsimp [et4, ef4]; field_simp [(show (m : ℝ) ≠ 0 by linarith)]
  have hprod_le : Real.sqrt et4 * Real.sqrt ef4 / (u2 : ℝ) ^ 4 ≤
      (121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158) := by
    have h1 : Real.sqrt et4 * Real.sqrt ef4 = Real.sqrt (op2 / (m : ℝ)) * ef4 := by
      rw [het4_eq, Real.sqrt_mul (by positivity), mul_assoc, Real.mul_self_sqrt hef4_nn]
    have h2' : Real.sqrt (op2 / (m : ℝ)) ≤ (10001 / 10000 : ℝ) / 158 := by
      rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩
      have h1m : 1 / (m : ℝ) ≤ 1 / 24964 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r
      have hbase_nn : (0 : ℝ) ≤ 1 + 1 / (m : ℝ) := add_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith))
      have hop2_tight : op2 ≤ (1 + 1 / 24964 : ℝ) ^ 2 :=
        pow_le_pow_left₀ hbase_nn (by linarith) 2
      have hdiv : op2 / (m : ℝ) ≤ (1 + 1 / 24964 : ℝ) ^ 2 / 24964 :=
        (div_le_div_of_nonneg_right hop2_tight (by linarith)).trans
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r)
      exact hdiv.trans (by norm_num)
    have hef4_tight : ef4 / (u2 : ℝ) ^ 4 ≤ (12092 / 1000 : ℝ) / (q : ℝ) ^ 2 := by
      have hsum : ef4 / (u2 : ℝ) ^ 4 = p1 * (m : ℝ) ^ 3 / (u2 : ℝ) ^ 4 +
          3 * p2 * (m : ℝ) ^ 3 * ((m : ℝ) - 1) / (u2 : ℝ) ^ 4 := by dsimp [ef4]; ring
      rw [hsum]
      exact (add_le_add hp1_ub h3p2_ub).trans (by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _))
    rw [h1, show Real.sqrt (op2 / (m : ℝ)) * ef4 / (u2 : ℝ) ^ 4 =
        Real.sqrt (op2 / (m : ℝ)) * (ef4 / (u2 : ℝ) ^ 4) by ring]
    calc Real.sqrt (op2 / (m : ℝ)) * (ef4 / (u2 : ℝ) ^ 4)
        ≤ ((10001 / 10000 : ℝ) / 158) * ((12092 / 1000 : ℝ) / (q : ℝ) ^ 2) :=
            mul_le_mul h2' hef4_tight (by positivity) (by norm_num)
      _ ≤ (121 / 10 : ℝ) / ((q : ℝ) ^ 2 * 158) := by
            rw [show ((10001 / 10000 : ℝ) / 158) * ((12092 / 1000 : ℝ) / (q : ℝ) ^ 2) =
                ((10001 / 10000) * (12092 / 1000)) / ((q : ℝ) ^ 2 * 158) by ring]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hsingle_le := ubF2_single_sqrt_le (by linarith) hm_r hu2_pos hef4_nn het4_eq hop2_ub hef4_ub
  exact ⟨het4_nn, hef4_nn, hprod_le, hsingle_le⟩

private lemma ubF2_t20_ub {q L m u2 cu2m2 : ℝ}
    (hq_r : 2 ≤ q) (hL_r : 12480 ≤ L) (hm_r : 24964 ≤ m) (hqL_le : q * L ≤ m)
    (hu2_ge_m2 : m / 2 ≤ u2) (hu2_ge : 12483 ≤ u2)
    (hcu2m2_eq : cu2m2 = (u2 - 2) * (u2 - 3) / 2) (hcu2m2_pos : 0 < cu2m2) :
    q * ((m + 1) / cu2m2) ≤ 26 / 12480 := by
  have hu2_nn : 0 ≤ u2 := by linarith
  have h1 : u2 ^ 2 / 3 ≤ cu2m2 := by
    rw [hcu2m2_eq]
    have hfac : 0 ≤ (u2 - 15) * u2 := mul_nonneg (by linarith) hu2_nn
    linarith
  have h2 : m ^ 2 / 4 ≤ u2 ^ 2 := by
    calc m ^ 2 / 4 = (m / 2) ^ 2 := by ring
      _ ≤ u2 ^ 2 := pow_le_pow_left₀ (by linarith) hu2_ge_m2 2
  have hcu_lb : m ^ 2 / 12 ≤ cu2m2 := by linarith
  have hqm_le : q * 12480 ≤ m :=
    (mul_le_mul_of_nonneg_left hL_r (by linarith)).trans hqL_le
  have hqm1 : q * m * 12480 ≤ m ^ 2 := by
    have := mul_le_mul_of_nonneg_right hqm_le (by linarith : 0 ≤ m)
    linarith
  have hqm2 : q * 12480 ≤ m ^ 2 := by
    have hm1 : (1 : ℝ) ≤ m := by linarith
    have := mul_le_mul_of_nonneg_left hm1 (by linarith : 0 ≤ m)
    linarith
  have hnum : q * (m + 1) ≤ (26 / 12480) * (m ^ 2 / 12) := by linarith
  rw [mul_div_assoc', div_le_iff₀ hcu2m2_pos]
  exact hnum.trans (mul_le_mul_of_nonneg_left hcu_lb (by norm_num))

private lemma ubF2_prod_ub {q m u2 s_t4 s_f4 : ℝ}
    (hq_r : 2 ≤ q) (hm_r : 24964 ≤ m) (hu2_pos : 0 < u2) (hu2_le_m : u2 ≤ m)
    (hs_t4_nn : 0 ≤ s_t4) (_hs_f4_nn : 0 ≤ s_f4)
    (hprod : s_t4 * s_f4 / u2 ^ 4 ≤ (121 / 10 : ℝ) / (q ^ 2 * 158))
    (hsing : s_t4 / u2 ^ 2 ≤ 4 / (q * 158))
    (hez2 : (m - u2) * m / (u2 * (m - 1)) + 1 / m ≤ 3)
    (hqm_le : q * 12480 ≤ m) :
    q * ((17 / 16) * (17 / 16) * s_t4 * s_f4 / u2 ^ 4 +
      (17 / 16) * (17 / m) * s_t4 / u2 ^ 2 +
      (17 / 16) * (17 / m ^ 2) * ((m - u2) * m / (u2 * (m - 1)) + 1 / m) +
      (17 / m ^ 2) * (17 / m)) ≤ 46 / 1000 := by
  have hm_pos : 0 < m := by linarith
  have hq_pos : 0 < q := by linarith
  have hez2_nn : 0 ≤ (m - u2) * m / (u2 * (m - 1)) + 1 / m :=
    add_nonneg (div_nonneg (mul_nonneg (by linarith) hm_pos.le) (mul_pos hu2_pos (by linarith)).le)
      (div_nonneg (by norm_num) hm_pos.le)
  have hp1 := mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ (17 / 16) * (17 / 16))
  have hp2 : (17 / 16 : ℝ) * (17 / m) * (s_t4 / u2 ^ 2) ≤
      (17 / 16) * (17 / 24964) * (4 / (q * 158)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm_r) (by norm_num))
      hsing (div_nonneg hs_t4_nn (sq_nonneg u2)) (by norm_num)
  have hm2q : 24964 * q ≤ m ^ 2 := by
    have h1 : 24964 * q ≤ 3 * m := by linarith
    have h2 : 3 * m ≤ m ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ m by linarith) hm_pos.le
      linarith
    exact h1.trans h2
  have hp3 : (17 / 16 : ℝ) * (17 / m ^ 2) * ((m - u2) * m / (u2 * (m - 1)) + 1 / m) ≤
      (17 / 16) * (17 / (24964 * q)) * 3 :=
    mul_le_mul (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hm2q) (by norm_num))
      hez2 hez2_nn (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (mul_nonneg (by norm_num) hq_pos.le)))
  have hm3q : (24964 : ℝ) ^ 2 * q ≤ m ^ 2 * m := by
    have h1 : (24964 : ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ (by norm_num) hm_r 2
    have h2 : q ≤ m := by linarith
    exact mul_le_mul h1 h2 hq_pos.le (sq_nonneg m)
  have hp4 : (17 / m ^ 2) * (17 / m) ≤ 289 / (24964 ^ 2 * q) := by
    rw [show (17 / m ^ 2) * (17 / m) = 289 / (m ^ 2 * m) by ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hm3q
  have hsum := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hp1 hp2) hp3) hp4) hq_pos.le
  have hq_inv : 1 / q ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hq_r
  have heq_l : q * (
      (17 / 16) * (17 / 16) * s_t4 * s_f4 / u2 ^ 4 +
      (17 / 16) * (17 / m) * s_t4 / u2 ^ 2 +
      (17 / 16) * (17 / m ^ 2) * ((m - u2) * m / (u2 * (m - 1)) + 1 / m) +
      (17 / m ^ 2) * (17 / m)) =
      q * ((17 / 16) * (17 / 16) * (s_t4 * s_f4 / u2 ^ 4) +
        (17 / 16) * (17 / m) * (s_t4 / u2 ^ 2) +
        (17 / 16) * (17 / m ^ 2) * ((m - u2) * m / (u2 * (m - 1)) + 1 / m) +
        (17 / m ^ 2) * (17 / m)) := by ring
  have heq_r : q * (
      (17 / 16) * (17 / 16) * ((121 / 10 : ℝ) / (q ^ 2 * 158)) +
      (17 / 16) * (17 / 24964) * (4 / (q * 158)) +
      (17 / 16) * (17 / (24964 * q)) * 3 +
      289 / (24964 ^ 2 * q)) =
      ((17 / 16) * (17 / 16) * (121 / 10) / 158) * (1 / q) +
      ((17 / 16) * (17 / 24964) * 4 / 158 + (17 / 16) * (17 / 24964) * 3 + 289 / 24964 ^ 2) := by
    field_simp [hq_pos.ne']; ring
  have hconst : ((17 / 16) * (17 / 16) * (121 / 10) / 158) * (1 / q) +
      ((17 / 16) * (17 / 24964) * 4 / 158 + (17 / 16) * (17 / 24964) * 3 + 289 / 24964 ^ 2) ≤
      46 / 1000 := by
    have ha : ((17 / 16) * (17 / 16) * (121 / 10) / 158) * (1 / q) ≤
        ((17 / 16) * (17 / 16) * (121 / 10) / 158) * (1 / 2) :=
      mul_le_mul_of_nonneg_left hq_inv (by norm_num)
    exact (add_le_add ha le_rfl).trans (by norm_num)
  rw [heq_l]; exact hsum.trans (by rw [heq_r]; exact hconst)

private lemma ubF2_t2_ub {q m u2 cu2 cu2m2 ck prod_term : ℝ}
    (hq_r : 2 ≤ q) (hm_r : 24964 ≤ m) (hu2_ge : 12483 ≤ u2) (hu2_ge_m2 : m / 2 ≤ u2)
    (hqm_le : q * 12480 ≤ m)
    (hcu2_eq : cu2 = u2 * (u2 - 1) / 2) (hcu2m2_eq : cu2m2 = (u2 - 2) * (u2 - 3) / 2)
    (hcu2_nn : 0 ≤ cu2) (hcu2m2_pos : 0 < cu2m2)
    (hck_le : ck ≤ 1) (ht20_ub : q * ((m + 1) / cu2m2) ≤ 26 / 12480)
    (hprod_nn : 0 ≤ prod_term) (hprod_ub_q : q * prod_term ≤ 46 / 1000) :
    q * (ck * ((m + 1) / cu2m2 + (cu2 / cu2m2) *
      ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2))) ≤
    (26 / 12480) * (1001 / 1000) + (1001 / 1000) * ((17 / 16) * (1001 / 1000) * (46 / 1000) + 69 / 12480) := by
  have hu2_pos : 0 < u2 := by linarith
  have hcu_rat : cu2 / cu2m2 ≤ 1001 / 1000 := by
    rw [hcu2_eq, hcu2m2_eq, div_le_iff₀ (div_pos (mul_pos (by linarith) (by linarith)) (by norm_num))]
    have hfac : 0 ≤ (u2 - 12483) ^ 2 := sq_nonneg (u2 - 12483)
    have hlin : 0 ≤ u2 - 12483 := by linarith
    have hexp : 1001 / 1000 * ((u2 - 2) * (u2 - 3) / 2) - u2 * (u2 - 1) / 2 =
        ((u2 - 12483) ^ 2 + 20961 * (u2 - 12483) + 105836880) / 2000 := by ring
    linarith
  have hur2 : (u2 / (u2 - 1)) ^ 2 ≤ 1001 / 1000 := by
    have h1 := pow_le_pow_left₀ (div_nonneg hu2_pos.le (by linarith)) (div_sub_anti (by norm_num) hu2_ge) 2
    exact h1.trans (by norm_num)
  have hpb_ub : q * (17 * m / (u2 - 1) ^ 2) ≤ 69 / 12480 := by
    have hm_u2 : m / (u2 - 1) ≤ 2001 / 1000 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hq_u2 : q / (u2 - 1) ≤ 2001 / (1000 * 12480) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have hrew : q * (17 * m / (u2 - 1) ^ 2) = 17 * (m / (u2 - 1)) * (q / (u2 - 1)) := by
      field_simp [(show u2 - 1 ≠ 0 by linarith)]
    rw [hrew]
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hm_u2 (by norm_num : (0 : ℝ) ≤ 17)) hq_u2
      (div_nonneg (show 0 ≤ q by linarith) (show 0 ≤ u2 - 1 by linarith)) (by norm_num)
    exact h1.trans (by norm_num)
  have hq_in : q * ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2) ≤
      (17 / 16) * (1001 / 1000) * (46 / 1000) + 69 / 12480 := by
    rw [mul_add]
    have hA := mul_le_mul (mul_le_mul_of_nonneg_left hur2 (by norm_num : (0 : ℝ) ≤ 17 / 16))
      hprod_ub_q (mul_nonneg (by linarith) hprod_nn) (by norm_num)
    have hA' : q * ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term) =
        (17 / 16) * (u2 / (u2 - 1)) ^ 2 * (q * prod_term) := by ring
    rw [hA']; exact add_le_add hA hpb_ub
  have hin_nn : 0 ≤ (17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2 :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hprod_nn)
      (div_nonneg (by linarith) (sq_nonneg _))
  have hcu_nn : 0 ≤ cu2 / cu2m2 := div_nonneg hcu2_nn hcu2m2_pos.le
  have hbr_nn : 0 ≤ (m + 1) / cu2m2 + (cu2 / cu2m2) *
      ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2) :=
    add_nonneg (div_nonneg (by linarith) hcu2m2_pos.le) (mul_nonneg hcu_nn hin_nn)
  calc _ ≤ q * (1 * ((m + 1) / cu2m2 + (cu2 / cu2m2) *
            ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hck_le hbr_nn) (by linarith)
    _ = q * ((m + 1) / cu2m2) + (cu2 / cu2m2) *
          (q * ((17 / 16) * (u2 / (u2 - 1)) ^ 2 * prod_term + 17 * m / (u2 - 1) ^ 2)) := by ring
    _ ≤ (26 / 12480) + (1001 / 1000) * ((17 / 16) * (1001 / 1000) * (46 / 1000) + 69 / 12480) :=
        add_le_add ht20_ub (mul_le_mul hcu_rat hq_in (mul_nonneg (by linarith) hin_nn) (by norm_num))
    _ ≤ _ := by norm_num

/-- **Single-Shot Closed-Form Constant-Slack Bound:**
For ALL `q ≥ 2`, `L ≥ 120 * q² + 12000`, and ALL `m ∈ [qL + 2q, 3qL]`,
`q * ubF2 m L < 1 / 8`. Zero subintervals, zero `rpow`! -/
theorem q_mul_ubF2_lt_eighth {q L m : ℕ} (hq : 2 ≤ q) (hL : 120 * q ^ 2 + 12000 ≤ L)
    (hm_lo : q * L + 2 * q ≤ m) (hm_hi : m ≤ 3 * q * L) :
    (q : ℝ) * ubF2 m L < 1 / 8 := by
  have hq_r : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hL_ge : 12480 ≤ L := by nlinarith
  have hm_ge : 24964 ≤ m := by nlinarith
  have hL_r : (12480 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL_ge
  have hm_r : (24964 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
  have hL_le_m : L ≤ m := by nlinarith
  have hqL_le : (q : ℝ) * (L : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show q * L ≤ m by omega)
  have hm_le3 : (m : ℝ) ≤ 3 * (q : ℝ) * (L : ℝ) := by exact_mod_cast hm_hi
  have h120q2 : 120 * (q : ℝ) ^ 2 ≤ (L : ℝ) := by exact_mod_cast (show 120 * q ^ 2 ≤ L by omega)
  set r1 : ℕ := L + 2
  set u1 : ℕ := m - L + 1
  set u2 : ℕ := m - L + 2
  have hu1_eq : (u1 : ℝ) = (m : ℝ) - (L : ℝ) + 1 := by
    change ((m - L + 1 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub hL_le_m, Nat.cast_one]
  have hu2_eq : (u2 : ℝ) = (m : ℝ) - (L : ℝ) + 2 := by
    change ((m - L + 2 : ℕ) : ℝ) = _; rw [Nat.cast_add, Nat.cast_sub hL_le_m]; push_cast; rfl
  have hu1_ge_m2 : (m : ℝ) / 2 ≤ (u1 : ℝ) := by nlinarith
  have hu1_ge : (12482 : ℝ) ≤ (u1 : ℝ) := by linarith
  have hu2_ge : (12483 : ℝ) ≤ (u2 : ℝ) := by linarith
  have hu1_pos : (0 : ℝ) < (u1 : ℝ) := by linarith
  have hu2_pos : (0 : ℝ) < (u2 : ℝ) := by linarith
  have hcr1_eq : (r1.choose 2 : ℝ) = ((L : ℝ) + 2) * ((L : ℝ) + 1) / 2 := by
    have h : r1.choose 2 * 2 = r1 * (r1 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self r1).two_dvd]
    have hR : (r1.choose 2 : ℝ) * 2 = (r1 : ℝ) * ((r1 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have hr1 : (r1 : ℝ) = (L : ℝ) + 2 := by change ((L + 2 : ℕ) : ℝ) = _; push_cast; rfl
    have hr1m : ((r1 - 1 : ℕ) : ℝ) = (L : ℝ) + 1 := by change ((L + 1 : ℕ) : ℝ) = _; push_cast; rfl
    rw [hr1, hr1m] at hR; linarith
  have hcr1_lb : (L : ℝ) ^ 2 / 2 ≤ (r1.choose 2 : ℝ) := by
    rw [hcr1_eq]; linarith [show ((L : ℝ) + 2) * ((L : ℝ) + 1) = (L : ℝ) ^ 2 + 3 * (L : ℝ) + 2 by ring]
  have hcr1_pos : (0 : ℝ) < (r1.choose 2 : ℝ) := by linarith [sq_pos_of_pos (by linarith : (0 : ℝ) < (L : ℝ))]
  have hu2_ge_3 : 3 ≤ u2 := by
    have h1 : 1 ≤ m - L := Nat.le_sub_of_add_le (by
      have : 2 * L ≤ q * L := Nat.mul_le_mul_right L hq
      omega)
    exact Nat.add_le_add_right h1 2
  have hcu2m2_eq : ((u2 - 2).choose 2 : ℝ) = ((u2 : ℝ) - 2) * ((u2 : ℝ) - 3) / 2 := by
    have h : (u2 - 2).choose 2 * 2 = (u2 - 2) * (u2 - 2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self (u2 - 2)).two_dvd]
    have hR : ((u2 - 2).choose 2 : ℝ) * 2 = ((u2 - 2 : ℕ) : ℝ) * ((u2 - 2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    have h1 : ((u2 - 2 : ℕ) : ℝ) = (u2 : ℝ) - 2 := by rw [Nat.cast_sub (by omega : 2 ≤ u2)]; push_cast; rfl
    have h2 : ((u2 - 2 - 1 : ℕ) : ℝ) = (u2 : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega : 1 ≤ u2 - 2), Nat.cast_sub (by omega : 2 ≤ u2)]; push_cast; ring
    rw [h1, h2] at hR; linarith
  have hcu2_eq : (u2.choose 2 : ℝ) = (u2 : ℝ) * ((u2 : ℝ) - 1) / 2 := by
    have h : u2.choose 2 * 2 = u2 * (u2 - 1) := by
      rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self u2).two_dvd]
    have hR : (u2.choose 2 : ℝ) * 2 = (u2 : ℝ) * ((u2 - 1 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_sub (by omega), Nat.cast_one] at hR; linarith
  have hcu2m2_pos : (0 : ℝ) < ((u2 - 2).choose 2 : ℝ) := by
    rw [hcu2m2_eq]; exact div_pos (mul_pos (by linarith) (by linarith)) (by norm_num)
  have hmom := ubF2_et4_ef4_ratio hq hL hm_lo hm_hi
  -- Term 0: `q * (m + 1) / C(L+2, 2) <= 6/120 + 1/12480`
  have ht0_ub : (q : ℝ) * (((m : ℝ) + 1) / (r1.choose 2 : ℝ)) ≤ 6 / 120 + 1 / 12480 := by
    have h1 : (q : ℝ) * ((m : ℝ) + 1) ≤ (6 / 120 + 1 / 12480) * ((L : ℝ) ^ 2 / 2) := by
      have ha : 3 * (q : ℝ) ^ 2 * (L : ℝ) ≤ (1 / 40) * (L : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right h120q2 (show (0 : ℝ) ≤ (L : ℝ) / 40 by linarith)
        linarith
      have hb : (q : ℝ) ≤ (1 / 24960) * (L : ℝ) ^ 2 := by
        have h240q : 240 * (q : ℝ) ≤ (L : ℝ) := by
          have := mul_le_mul_of_nonneg_left (show (2 : ℝ) ≤ (q : ℝ) by linarith) (show (0 : ℝ) ≤ (q : ℝ) by linarith)
          linarith
        have h2 := mul_le_mul_of_nonneg_left hL_r (show (0 : ℝ) ≤ (L : ℝ) by linarith)
        linarith
      have hm1 : (q : ℝ) * (m : ℝ) ≤ 3 * (q : ℝ) ^ 2 * (L : ℝ) := by
        have := mul_le_mul_of_nonneg_left hm_le3 (show (0 : ℝ) ≤ (q : ℝ) by linarith)
        linarith
      linarith
    rw [mul_div_assoc', div_le_iff₀ hcr1_pos]
    exact h1.trans (mul_le_mul_of_nonneg_left hcr1_lb (by norm_num))
  -- Common `ez2` bound for both `u1` and `u2`: `<= 3`
  have hez_ub : ∀ u : ℝ, (m : ℝ) / 2 ≤ u → u ≤ (m : ℝ) →
      ((m : ℝ) - u) * (m : ℝ) / (u * ((m : ℝ) - 1)) + 1 / (m : ℝ) ≤ 3 := fun u hlo hhi => by
    have hu_pos : 0 < u := by linarith
    have h1 : ((m : ℝ) - u) * (m : ℝ) / (u * ((m : ℝ) - 1)) ≤ 2 := by
      rw [div_le_iff₀ (mul_pos hu_pos (by linarith))]
      have ha : ((m : ℝ) - u) * (m : ℝ) ≤ ((m : ℝ) / 2) * (m : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have hb : ((m : ℝ) / 2) * (m : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left (show (m : ℝ) / 2 ≤ (m : ℝ) - 1 by linarith) (by linarith : (0 : ℝ) ≤ (m : ℝ))
        linarith
      have hc : (m : ℝ) * ((m : ℝ) - 1) ≤ 2 * (u * ((m : ℝ) - 1)) := by
        have := mul_le_mul_of_nonneg_right (show (m : ℝ) ≤ 2 * u by linarith) (show (0 : ℝ) ≤ (m : ℝ) - 1 by linarith)
        linarith
      linarith
    have h2 : 1 / (m : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have ht1_ub : (q : ℝ) * ((2 * (L : ℝ) / (r1.choose 2 : ℝ)) * ((u1 : ℝ) / ((u1 : ℝ) - 1)) *
      (((m : ℝ) - (u1 : ℝ)) * (m : ℝ) / ((u1 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ))) ≤ 9 / 12480 :=
    ubF2_t1_ub hq_r hL_r hm_r h120q2 hqL_le hu1_eq hu1_ge hcr1_lb hcr1_pos
  -- Term 2a: `q * (L.choose 2 / C(L+2, 2)) * ((m + 1) / C(u2 - 2, 2)) <= 26 / 12480`
  have hck_le : (L.choose 2 : ℝ) / (r1.choose 2 : ℝ) ≤ 1 := by
    rw [div_le_one hcr1_pos]; exact_mod_cast Nat.choose_le_choose 2 (by omega : L ≤ r1)
  have hqm_le : (q : ℝ) * 12480 ≤ (m : ℝ) :=
    (mul_le_mul_of_nonneg_left hL_r (by linarith : (0 : ℝ) ≤ (q : ℝ))).trans hqL_le
  have ht20_ub : (q : ℝ) * (((m : ℝ) + 1) / ((u2 - 2).choose 2 : ℝ)) ≤ 26 / 12480 :=
    ubF2_t20_ub hq_r hL_r hm_r hqL_le (by linarith) hu2_ge hcu2m2_eq hcu2m2_pos
  have hprod_ub_q := ubF2_prod_ub hq_r hm_r hu2_pos (by linarith)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hmom.2.2.1 hmom.2.2.2
    (hez_ub (u2 : ℝ) (by linarith) (by linarith)) hqm_le
  -- Assemble all terms of `q * ubF2 m L`.
  unfold ubF2
  dsimp only [r1, u1, u2] at *
  have hprod_nn : ∀ (s_t4 s_f4 : ℝ), 0 ≤ s_t4 → 0 ≤ s_f4 →
      0 ≤ (17 / 16 : ℝ) * (17 / 16) * s_t4 * s_f4 / (u2 : ℝ) ^ 4 +
      (17 / 16) * (17 / (m : ℝ)) * s_t4 / (u2 : ℝ) ^ 2 +
      (17 / 16) * (17 / (m : ℝ) ^ 2) * (((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ)) +
      (17 / (m : ℝ) ^ 2) * (17 / (m : ℝ)) := fun s_t4 s_f4 hs1 hs2 => by
    have h1 : 0 ≤ (m : ℝ) - (u2 : ℝ) := by linarith
    have h2 : 0 < (m : ℝ) - 1 := by linarith
    have h3 : 0 ≤ ((m : ℝ) - (u2 : ℝ)) * (m : ℝ) / ((u2 : ℝ) * ((m : ℝ) - 1)) + 1 / (m : ℝ) :=
      add_nonneg (div_nonneg (mul_nonneg h1 (by linarith)) (mul_pos hu2_pos h2).le)
        (div_nonneg (by norm_num) (by linarith))
    exact add_nonneg (add_nonneg (add_nonneg
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hs1) hs2) (pow_nonneg hu2_pos.le 4))
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (by linarith))) hs1) (sq_nonneg _)))
      (mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (sq_nonneg _))) h3))
      (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg (by norm_num) (by linarith)))
  have ht2_full := ubF2_t2_ub hq_r hm_r hu2_ge (by linarith) hqm_le hcu2_eq hcu2m2_eq
    (Nat.cast_nonneg _) hcu2m2_pos hck_le ht20_ub
    (hprod_nn _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hprod_ub_q
  rw [mul_add, mul_add]
  linarith [ht0_ub, ht1_ub, ht2_full]

/-! ### 3. Permutation-Averaged Disjoint Color Sets -/

/-- Exact double counting: for a fixed block `B` of size `k ≤ m`, the number of permutations
`π : Equiv.Perm (Fin m)` mapping `B` onto a fixed `A` of size `k` is independent of `A`. -/
private lemma exists_disjoint_sets_sum_F_lt_eighth {n m t q L : ℕ} (c : BalancedColoring n m t)
    (hq2 : 2 ≤ q) (hqL : q * (L + 2) ≤ m) (hL : 4 ≤ L) (hbound : (q : ℝ) * ubF2 m L < 1 / 8)
    (hn : n = m * t + 1) (ht : 0 < t) :
    ∃ A : Fin q → Finset (Fin m),
      (∀ i : Fin q, (A i).card = L + 2) ∧
      (∀ i j : Fin q, i ≠ j → Disjoint (A i) (A j)) ∧
      ∑ i : Fin q, F_val c (A i) L < 1 / 8 := by
  have hm_ge : L + 4 ≤ m := by
    have := (Nat.mul_le_mul_right (L + 2) hq2).trans hqL; omega
  let r := L + 2
  let block (i : Fin q) (π : Equiv.Perm (Fin m)) : Finset (Fin m) :=
    (Finset.univ : Finset (Fin r)).image fun j => π ⟨i.val * r + j.val, by
      have hi : i.val + 1 ≤ q := i.isLt
      have h1 : (i.val + 1) * r ≤ q * r := Nat.mul_le_mul_right r hi
      rw [add_mul, one_mul] at h1; dsimp [r] at h1 hqL ⊢; omega⟩
  have hcard_block : ∀ i π, (block i π).card = r := fun i π => by
    rw [Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ h; have h1 := congrArg Fin.val (π.injective h); dsimp only at h1; exact Fin.ext (by omega)
  have hdisj_block : ∀ π (i₁ i₂ : Fin q), i₁ ≠ i₂ → Disjoint (block i₁ π) (block i₂ π) := by
    intro π i₁ i₂ hne; rw [Finset.disjoint_left]; intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨j₁, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j₂, _, h2⟩
    have hv := congrArg Fin.val (π.injective h2); dsimp only at hv
    have hlt1 := j₁.isLt; have hlt2 := j₂.isLt
    by_cases hlt : i₁.val < i₂.val
    · have : (i₁.val + 1) * r ≤ i₂.val * r := Nat.mul_le_mul_right r hlt
      rw [add_mul, one_mul] at this; omega
    · have hgt : i₂.val < i₁.val := by have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h); omega
      have : (i₂.val + 1) * r ≤ i₁.val * r := Nat.mul_le_mul_right r hgt
      rw [add_mul, one_mul] at this; omega
  let powR := (Finset.univ : Finset (Fin m)).powersetCard r
  -- Symmetry: for each `i`, the fiber size `|{π | block i π = A}|` is equal for all `A ∈ powR`.
  have hfiber_eq : ∀ (i : Fin q) (A₁ A₂ : Finset (Fin m)), A₁ ∈ powR → A₂ ∈ powR →
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => block i π = A₁).card =
      (Finset.univ.filter fun π : Equiv.Perm (Fin m) => block i π = A₂).card := by
    intro i A₁ A₂ h1 h2
    have hc1 : A₁.card = r := (Finset.mem_powersetCard.mp h1).2
    have hc2 : A₂.card = r := (Finset.mem_powersetCard.mp h2).2
    have hcc : (Finset.univ \ A₁).card = (Finset.univ \ A₂).card := by
      have s1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₁)
      have s2 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A₂)
      omega
    let eIn := A₁.equivOfCardEq (hc1.trans hc2.symm)
    let eOut := (Finset.univ \ A₁).equivOfCardEq hcc
    let σ : Equiv.Perm (Fin m) := {
      toFun := fun x => if hx : x ∈ A₁ then (eIn ⟨x, hx⟩).1
                        else (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
      invFun := fun y => if hy : y ∈ A₂ then (eIn.symm ⟨y, hy⟩).1
                         else (eOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1
      left_inv := fun x => by
        by_cases hx : x ∈ A₁
        · simp only [dif_pos hx, dif_pos (eIn ⟨x, hx⟩).2]; exact congrArg Subtype.val (eIn.symm_apply_apply _)
        · have hy : (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ A₂ :=
            (Finset.mem_sdiff.mp (eOut ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).2).2
          simp only [dif_neg hx, dif_neg hy]; exact congrArg Subtype.val (eOut.symm_apply_apply _)
      right_inv := fun y => by
        by_cases hy : y ∈ A₂
        · simp only [dif_pos hy, dif_pos (eIn.symm ⟨y, hy⟩).2]; exact congrArg Subtype.val (eIn.apply_symm_apply _)
        · have hx : (eOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).1 ∉ A₁ :=
            (Finset.mem_sdiff.mp (eOut.symm ⟨y, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩⟩).2).2
          simp only [dif_neg hy, dif_neg hx]; exact congrArg Subtype.val (eOut.apply_symm_apply _)
    }
    have hσ_img : A₁.image σ = A₂ := by
      ext y; simp only [Finset.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩; simp only [σ, Equiv.coe_fn_mk, dif_pos hx]; exact (eIn ⟨x, hx⟩).2
      · intro hy; refine ⟨(eIn.symm ⟨y, hy⟩).1, (eIn.symm ⟨y, hy⟩).2, ?_⟩
        simp only [σ, Equiv.coe_fn_mk, dif_pos (eIn.symm ⟨y, hy⟩).2]
        exact congrArg Subtype.val (eIn.apply_symm_apply _)
    refine Finset.card_bij (fun π _ => π.trans σ) ?_ ?_ ?_
    · intro π hπ; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have he : block i (π.trans σ) = (block i π).image σ := by
        simp only [block, Finset.image_image]; rfl
      rw [he, (Finset.mem_filter.mp hπ).2, hσ_img]
    · intro π₁ _ π₂ _ heq; ext x; exact congrArg Fin.val (σ.injective (congrArg (fun p => p x) heq))
    · intro π' hπ'
      refine ⟨π'.trans σ.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ext x; simp⟩
      have he : block i (π'.trans σ.symm) = (block i π').image σ.symm := by
        simp only [block, Finset.image_image]; rfl
      rw [he, (Finset.mem_filter.mp hπ').2, ← hσ_img, Finset.image_image]
      simp
  have havg_i : ∀ i : Fin q,
      (∑ π : Equiv.Perm (Fin m), F_val c (block i π) L) / (m.factorial : ℝ) =
      (∑ A ∈ powR, F_val c A L) / (m.choose r : ℝ) := by
    intro i
    have hpow_ne : powR.Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      exact Nat.choose_pos (by omega))
    rcases hpow_ne with ⟨A0, hA0⟩
    let K := (Finset.univ.filter fun π : Equiv.Perm (Fin m) => block i π = A0).card
    have hpart : ∑ π : Equiv.Perm (Fin m), F_val c (block i π) L =
        ∑ A ∈ powR, (K : ℝ) * F_val c A L := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := block i) (t := powR)
        (fun π _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_block i π⟩)]
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.sum_congr rfl fun π hπ => by rw [(Finset.mem_filter.mp hπ).2]]
      rw [Finset.sum_const, nsmul_eq_mul, hfiber_eq i A A0 hA hA0]
    have hK_mul : (m.choose r : ℝ) * (K : ℝ) = (m.factorial : ℝ) := by
      have hcard : ∑ A ∈ powR, (Finset.univ.filter fun π : Equiv.Perm (Fin m) => block i π = A).card =
          m.factorial := by
        rw [← Finset.card_biUnion]
        · have : powR.biUnion (fun A => Finset.univ.filter fun π : Equiv.Perm (Fin m) => block i π = A) =
              Finset.univ := by
            ext π; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact ⟨block i π, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_block i π⟩, rfl⟩
          rw [this, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        · intro A₁ _ A₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro π h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      rw [Finset.sum_congr rfl fun A hA => hfiber_eq i A A0 hA hA0,
          Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcard
      exact_mod_cast hcard
    have hK_pos : (0 : ℝ) < (K : ℝ) := by
      have hc_pos : (0 : ℝ) < (m.choose r : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r ≤ m)
      have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      nlinarith
    rw [hpart, ← Finset.mul_sum, ← hK_mul]
    field_simp [hK_pos.ne', (show (0 : ℝ) < (m.choose r : ℝ) by exact_mod_cast Nat.choose_pos (by omega : r ≤ m)).ne']
  have hsum_avg : ∑ π : Equiv.Perm (Fin m), ∑ i : Fin q, F_val c (block i π) L <
      (m.factorial : ℝ) * (1 / 8) := by
    have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin q, ∑ π : Equiv.Perm (Fin m), F_val c (block i π) L ≤
        (m.factorial : ℝ) * ubF2 m L := fun i => by
      have h := (div_eq_iff hfac_pos.ne').mp (havg_i i)
      rw [h, mul_comm]
      exact mul_le_mul_of_nonneg_left (avg_F2_le c hn ht hL hm_ge) hfac_pos.le
    calc ∑ i : Fin q, ∑ π : Equiv.Perm (Fin m), F_val c (block i π) L
        ≤ ∑ _i : Fin q, (m.factorial : ℝ) * ubF2 m L := Finset.sum_le_sum fun i _ => h1 i
      _ = (m.factorial : ℝ) * ((q : ℝ) * ubF2 m L) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ < (m.factorial : ℝ) * (1 / 8) := mul_lt_mul_of_pos_left hbound hfac_pos
  have hex : ∃ π : Equiv.Perm (Fin m), ∑ i : Fin q, F_val c (block i π) L < 1 / 8 := by
    by_contra h; push Not at h
    have hlb : ∑ _π : Equiv.Perm (Fin m), (1 / 8 : ℝ) ≤
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin q, F_val c (block i π) L :=
      Finset.sum_le_sum fun π _ => h π
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hlb
    linarith
  rcases hex with ⟨π, hπ⟩
  exact ⟨fun i => block i π, fun i => hcard_block i π, fun i j h => hdisj_block π i j h, hπ⟩

/-! ### 4. Connected Non-Injective Collision Bound & Doubly-Stochastic `F_val` Identity -/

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
          (∑ k : Fin n, P x k * (if k = v then (1 : ℝ) else 0)) - (1 / (n : ℝ)) * ∑ k : Fin n, P x k := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [this, hP.row_sum x]; simp
    simp only [mMul, projPi]
    have h1 : ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) *
        ∑ k₁ : Fin n, P k k₁ * ((if k₁ = v then (1 : ℝ) else 0) - 1 / (n : ℝ)) =
        ∑ k : Fin n, ((if u = k then (1 : ℝ) else 0) - 1 / (n : ℝ)) * (P k v - 1 / (n : ℝ)) :=
      Finset.sum_congr rfl fun k _ => by rw [show ∑ k₁, P k k₁ * ((if k₁ = v then (1 : ℝ) else 0) - 1 / (n : ℝ)) = mMul P (projPi n) k v from rfl, hright k]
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
      (GoodSub (insert w S) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)).card ≤
      (GoodSub S ha hb).card * t := by
    intro S ha hb u w hu hw hadj
    let colNbr (x : Fin n) : Finset (Fin n) := Finset.univ.filter fun y => y ≠ x ∧ c.color x y = colE u w
    let Sig := (GoodSub S ha hb).sigma fun φ => colNbr (φ ⟨u, hu⟩)
    have hle : (GoodSub (insert w S) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb)).card ≤ Sig.card :=
      Finset.card_le_card_of_injOn
        (fun ψ => ⟨fun x => ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, ψ ⟨w, Finset.mem_insert_self w S⟩⟩)
        (fun ψ hψ => by
          rcases (Finset.mem_filter.mp hψ).2 with ⟨heqab, hcol⟩
          have hsub_ok : (fun x : S => ψ ⟨x.1, Finset.mem_insert_of_mem x.2⟩) ∈ GoodSub S ha hb :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqab, fun x y hxy =>
              hcol ⟨x.1, Finset.mem_insert_of_mem x.2⟩ ⟨y.1, Finset.mem_insert_of_mem y.2⟩ hxy⟩
          have huw := hcol ⟨u, Finset.mem_insert_of_mem hu⟩ ⟨w, Finset.mem_insert_self w S⟩ hadj
          exact Finset.mem_sigma.mpr ⟨hsub_ok, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw.1.symm, huw.2⟩⟩)
        (fun ψ₁ _ ψ₂ _ heq => by
          have h1 := congrArg Sigma.fst heq
          have h2 := eq_of_heq (Sigma.mk.inj heq).2
          funext ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxS
          · exact h2
          · exact congrFun h1 ⟨x, hxS⟩)
    refine hle.trans (le_of_eq ?_)
    rw [Finset.card_sigma]
    have hcn : ∀ φ : S → Fin n, (colNbr (φ ⟨u, hu⟩)).card = t := fun φ => c.deg_eq _ _
    simp_rw [hcn, Finset.sum_const, smul_eq_mul]
  have hrec : ∀ (rem : ℕ) (S : Finset (Fin V)) (ha : a ∈ S) (hb : b ∈ S),
      V - S.card = rem →
      (GoodSub Finset.univ (Finset.mem_univ a) (Finset.mem_univ b)).card ≤
      (GoodSub S ha hb).card * t ^ rem := by
    intro rem
    induction rem with
    | zero =>
      intro S ha hb hrem
      have hSU : S = Finset.univ := Finset.eq_univ_of_card S (by
        have hle := Finset.card_le_univ S
        have hab_le : 2 ≤ S.card := by
          have : ({a, b} : Finset (Fin V)) ⊆ S := fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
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
      have h1 := ih (insert w S) (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hcard'
      have h2 := hgrow_step S ha hb u w hu hw hadj
      calc _ ≤ (GoodSub (insert w S) _ _).card * t ^ d := h1
        _ ≤ ((GoodSub S ha hb).card * t) * t ^ d := Nat.mul_le_mul_right _ h2
        _ = (GoodSub S ha hb).card * t ^ (d + 1) := by ring
  let S0 : Finset (Fin V) := {a, b}
  have hS0_c : S0.card = 2 := Finset.card_pair hab
  have ha0 : a ∈ S0 := Finset.mem_insert_self _ _
  have hb0 : b ∈ S0 := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hS0_le : (GoodSub S0 ha0 hb0).card ≤ n := by
    refine (Finset.card_le_card_of_injOn (fun φ => φ ⟨a, ha0⟩) (fun _ _ => Finset.mem_univ _) ?_).trans_eq
      (by rw [Finset.card_univ, Fintype.card_fin])
    intro φ₁ h₁ φ₂ h₂ heq
    funext ⟨x, hx⟩
    simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact heq
    · exact (Finset.mem_filter.mp h₁).2.1.symm.trans (heq.trans (Finset.mem_filter.mp h₂).2.1)
  have hbij : (Finset.univ.filter fun φ : Fin V → Fin n =>
      φ a = φ b ∧ ∀ u w : Fin V, H.Adj u w → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colE u w).card =
      (GoodSub Finset.univ (Finset.mem_univ a) (Finset.mem_univ b)).card :=
    Finset.card_bij (fun φ _ x => φ x.1)
      (fun φ hφ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hφ).2.1,
        fun u w h => (Finset.mem_filter.mp hφ).2.2 u.1 w.1 h⟩)
      (fun _ _ _ _ h => funext fun x => congrFun h ⟨x, Finset.mem_univ x⟩)
      (fun ψ hψ => ⟨fun x => ψ ⟨x, Finset.mem_univ x⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.1,
         fun u w h => (Finset.mem_filter.mp hψ).2.2 ⟨u, Finset.mem_univ u⟩ ⟨w, Finset.mem_univ w⟩ h⟩,
        rfl⟩)
  rw [hbij]
  exact (hrec (V - 2) S0 ha0 hb0 (by omega)).trans (Nat.mul_le_mul_right _ hS0_le)

/-! ### 5. Headline Constant-Slack Subdivision Theorems -/

/-- Exact lower bound on rainbow embeddings of `graphSubdiv v₀ q L ep` for `m ∈ [qL + 2q, 3qL]`. -/
theorem card_rainbowEmbeddings_subdiv_lb {n m t v₀ q L : ℕ} (c : BalancedColoring n m t)
    (ep : Fin q → Fin v₀ × Fin v₀) (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL : 120 * q ^ 2 + 12000 ≤ L) (hconn : BaseConnected v₀ q ep)
    (hm_lo : q * L + 2 * q ≤ m) (hm_hi : m ≤ 3 * q * L)
    (hn : n = m * t + 1) (ht : 2 ^ (q + 2) * (v₀ + q * (L - 1)) ^ 2 * (m + 1) ^ (q + 1 - v₀) ≤ t) :
    ((1 : ℝ) / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (q * L))) * (n : ℝ) ^ (v₀ + q * (L - 1)) ≤
      ((rainbowEmbeddings c (graphSubdiv v₀ q L ep (by nlinarith))).card : ℝ) := by
  have hL2 : 2 ≤ L := by nlinarith
  have hq2 : 2 ≤ q := hv0.trans hvq
  let V := v₀ + q * (L - 1)
  let H := graphSubdiv v₀ q L ep hL2
  have hH_conn := graphSubdiv_connected_of_base ep hL2 hconn
  have hq_bound := q_mul_ubF2_lt_eighth hq2 hL hm_lo hm_hi
  have hm_pos : 0 < m := by nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le (by
    have hV : 0 < V := by omega
    positivity) ht
  have hn_pos : 0 < n := by omega
  have hn_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  rcases exists_disjoint_sets_sum_F_lt_eighth c hq2 (by linarith) (by nlinarith) hq_bound hn ht_pos with
    ⟨A, hA_card, hA_disj, hsumF⟩
  let BadPair (i : Fin q) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => S_mat c (A i) L p.1 p.2 ≤ 1 / (2 * (n : ℝ))
  have hBadPair_le : ∀ i : Fin q, ((BadPair i).card : ℝ) ≤ 4 * (n : ℝ) ^ 2 * F_val c (A i) L := by
    intro i
    have hds : IsDoublyStoch (S_mat c (A i) L) :=
      isDoublyStoch_S_mat (k := L) c ht_pos (A i) (by rw [hA_card i]; omega)
    have hF_eq : F_val c (A i) L = ∑ u : Fin n, ∑ v : Fin n, (S_mat c (A i) L u v - 1 / (n : ℝ)) ^ 2 :=
      mFrob2_projPi_ds_eq hn_pos hds
    have hlb : ((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2)) ≤ F_val c (A i) L := by
      rw [hF_eq, ← Fintype.sum_prod_type']
      calc ((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2))
          = ∑ _p ∈ BadPair i, (1 / (4 * (n : ℝ) ^ 2)) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ p ∈ BadPair i, (S_mat c (A i) L p.1 p.2 - 1 / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun p hp => by
              have hle := (Finset.mem_filter.mp hp).2
              have hdiff : 1 / (2 * (n : ℝ)) ≤ 1 / (n : ℝ) - S_mat c (A i) L p.1 p.2 := by
                have : 1 / (n : ℝ) = 1 / (2 * (n : ℝ)) + 1 / (2 * (n : ℝ)) := by ring
                linarith
              calc (1 / (4 * (n : ℝ) ^ 2)) = (1 / (2 * (n : ℝ))) ^ 2 := by ring
                _ ≤ (1 / (n : ℝ) - S_mat c (A i) L p.1 p.2) ^ 2 :=
                    pow_le_pow_left₀ (by positivity) hdiff 2
                _ = (S_mat c (A i) L p.1 p.2 - 1 / (n : ℝ)) ^ 2 := by ring
        _ ≤ ∑ p : Fin n × Fin n, (S_mat c (A i) L p.1 p.2 - 1 / (n : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
    have := mul_le_mul_of_nonneg_left hlb (by positivity : (0 : ℝ) ≤ 4 * (n : ℝ) ^ 2)
    have hcancel : (4 * (n : ℝ) ^ 2) * (((BadPair i).card : ℝ) * (1 / (4 * (n : ℝ) ^ 2))) =
        ((BadPair i).card : ℝ) := by field_simp [hn_r.ne']
    linarith
  let GoodX : Finset (Fin v₀ → Fin n) :=
    Finset.univ.filter fun x => ∀ i : Fin q, 1 / (2 * (n : ℝ)) < S_mat c (A i) L (x (ep i).1) (x (ep i).2)
  have hGoodX_lb : (n : ℝ) ^ v₀ / 2 ≤ (GoodX.card : ℝ) := by
    let BadX := (Finset.univ : Finset (Fin q)).biUnion fun i =>
      Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i
    have hBadX_i : ∀ i : Fin q,
        ((Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i).card : ℝ) ≤
        ((BadPair i).card : ℝ) * (n : ℝ) ^ (v₀ - 2) := fun i => by
      have hloop := hloopless i
      let R := (Finset.univ.erase (ep i).1).erase (ep i).2
      have hRc : R.card = v₀ - 2 := by
        have h1 : (ep i).1 ∈ (Finset.univ : Finset (Fin v₀)) := Finset.mem_univ _
        have h2 : (ep i).2 ∈ (Finset.univ : Finset (Fin v₀)).erase (ep i).1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hloop, Finset.mem_univ _⟩
        rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1, Finset.card_univ, Fintype.card_fin]
        omega
      have hle : (Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i).card ≤
          (BadPair i).card * n ^ (v₀ - 2) := by
        refine (Finset.card_le_card_of_injOn
          (fun (x : Fin v₀ → Fin n) => ((x (ep i).1, x (ep i).2), fun r : R => x r.1))
          (fun x hx => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hx).2, Finset.mem_univ _⟩)
          (fun x₁ _ x₂ _ heq => by
            have h1 := congrArg Prod.fst heq
            have h2 := congrArg Prod.snd heq
            funext j
            by_cases hj1 : j = (ep i).1
            · exact hj1 ▸ congrArg Prod.fst h1
            · by_cases hj2 : j = (ep i).2
              · exact hj2 ▸ congrArg Prod.snd h1
              · exact congrFun h2 ⟨j, Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ _⟩⟩⟩)).trans_eq ?_
        rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hRc]
      exact_mod_cast hle
    have hBadX_le : (BadX.card : ℝ) ≤ (n : ℝ) ^ v₀ / 2 := by
      have hbi : (BadX.card : ℝ) ≤ ∑ i : Fin q,
          ((Finset.univ.filter fun x : Fin v₀ → Fin n => (x (ep i).1, x (ep i).2) ∈ BadPair i).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
      calc (BadX.card : ℝ)
          ≤ ∑ i : Fin q, ((BadPair i).card : ℝ) * (n : ℝ) ^ (v₀ - 2) := hbi.trans (Finset.sum_le_sum fun i _ => hBadX_i i)
        _ ≤ ∑ i : Fin q, (4 * (n : ℝ) ^ 2 * F_val c (A i) L) * (n : ℝ) ^ (v₀ - 2) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hBadPair_le i) (by positivity)
        _ = 4 * (n : ℝ) ^ v₀ * ∑ i : Fin q, F_val c (A i) L := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
            have : (n : ℝ) ^ 2 * (n : ℝ) ^ (v₀ - 2) = (n : ℝ) ^ v₀ := by rw [← pow_add]; congr 1; omega
            rw [← this]; ring
        _ ≤ 4 * (n : ℝ) ^ v₀ * (1 / 8) := mul_le_mul_of_nonneg_left hsumF.le (by positivity)
        _ = (n : ℝ) ^ v₀ / 2 := by ring
    have hcov : (Finset.univ : Finset (Fin v₀ → Fin n)).card ≤ GoodX.card + BadX.card := by
      have hsub : Finset.univ ⊆ GoodX ∪ BadX := fun x _ => by
        by_cases hg : x ∈ GoodX
        · exact Finset.mem_union_left _ hg
        · simp only [GoodX, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_lt] at hg
          rcases hg with ⟨i, hi⟩
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩⟩)
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hcov_r : (n : ℝ) ^ v₀ ≤ (GoodX.card : ℝ) + (BadX.card : ℝ) := by
      have : n ^ v₀ ≤ GoodX.card + BadX.card := by simpa [Fintype.card_fun, Fintype.card_fin] using hcov
      exact_mod_cast this
    linarith
  -- Sum product of `S_mat` over `x : Fin v₀ → Fin n`: `≥ (n^v₀ / 2) * (1 / (2n))^q`.
  have hprod_S_lb : (n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q) ≤
      ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) := by
    have hnn : ∀ x : Fin v₀ → Fin n, 0 ≤ ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) := fun x =>
      Finset.prod_nonneg fun i _ => (isDoublyStoch_S_mat c ht_pos (A i) (by rw [hA_card i]; omega)).nonneg _ _
    calc (n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q)
        = ((n : ℝ) ^ v₀ / 2) * (1 / (2 * (n : ℝ))) ^ q := by rw [div_pow, mul_pow, pow_succ]; ring
      _ ≤ (GoodX.card : ℝ) * (1 / (2 * (n : ℝ))) ^ q :=
          mul_le_mul_of_nonneg_right hGoodX_lb (by positivity)
      _ = ∑ _x ∈ GoodX, ∏ _i : Fin q, (1 / (2 * (n : ℝ))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ GoodX, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) :=
          Finset.sum_le_sum fun x hx => Finset.prod_le_prod (fun _ _ => by positivity)
            fun i _ => ((Finset.mem_filter.mp hx).2 i).le
      _ ≤ ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hnn x
  -- Expand each `S_mat` via `S_mat_eq_sum_ordTuples` and `walkProd_eq_openWalks`.
  let ColFam : Finset (Fin q → (Fin L → Fin m)) :=
    Fintype.piFinset fun i : Fin q => ordTuples (A i) L
  let K_den : ℕ := (L + 2).choose L * L.factorial
  have hK_pos : 0 < K_den := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.factorial_pos L)
  have hK_r : (0 : ℝ) < (K_den : ℝ) := by exact_mod_cast hK_pos
  have hColFam_card' : ColFam.card = K_den ^ q := by
    have hcard_i : ∀ i : Fin q, (ordTuples (A i) L).card = K_den := fun i => by
      have hdisj : ((A i).powersetCard L : Set (Finset (Fin m))).PairwiseDisjoint (fun B => ordTuples B L) := by
        intro B1 h1 B2 h2 hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro f hf1 hf2
        have hi1 : Finset.univ.image f = B1 := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf1).2.2 x)
          (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf1).2.1, Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h1).2])
        have hi2 : Finset.univ.image f = B2 := Finset.eq_of_subset_of_card_le
          (Finset.image_subset_iff.mpr fun x _ => (Finset.mem_filter.mp hf2).2.2 x)
          (by rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hf2).2.1, Finset.card_univ, Fintype.card_fin, (Finset.mem_powersetCard.mp h2).2])
        exact hne (hi1.symm.trans hi2)
      have hun : ((A i).powersetCard L).biUnion (fun B => ordTuples B L) = ordTuples (A i) L := by
        ext f; simp only [Finset.mem_biUnion, Finset.mem_powersetCard, ordTuples, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, ⟨hBA, _⟩, hinj, hmem⟩ => ⟨hinj, fun x => hBA (hmem x)⟩,
          fun ⟨hinj, hmem⟩ => ⟨Finset.univ.image f, ⟨Finset.image_subset_iff.mpr fun x _ => hmem x,
            by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]⟩,
            hinj, fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)⟩⟩
      rw [← hun, Finset.card_biUnion hdisj,
          Finset.sum_congr rfl fun B hB => card_ordTuples B (Finset.mem_powersetCard.mp hB).2,
          Finset.sum_const, Finset.card_powersetCard, hA_card i, smul_eq_mul]
    rw [Fintype.card_piFinset, Finset.prod_congr rfl fun i _ => hcard_i i,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  -- Symmetric color map `colOf h` assigned to edges of `H` via `Sym2`.
  let colOfSym (h : Fin q → (Fin L → Fin m)) (ed : Sym2 (Fin V)) : Fin m :=
    if hex : ∃ (i : Fin q) (s : Fin L),
        ed = s(subdivVertex v₀ q L ep i s.castSucc, subdivVertex v₀ q L ep i s.succ)
    then h hex.choose hex.choose_spec.choose
    else ⟨0, hm_pos⟩
  let colOf (h : Fin q → (Fin L → Fin m)) (u w : Fin V) : Fin m := colOfSym h s(u, w)
  have hcolOf_symm : ∀ h u w, colOf h w u = colOf h u w := fun h u w => by
    dsimp only [colOf]; rw [Sym2.eq_swap]
  have hcolOf_step : ∀ h i s,
      colOf h (subdivVertex v₀ q L ep i s.castSucc) (subdivVertex v₀ q L ep i s.succ) = h i s := by
    intro h i s
    have hex : ∃ (i' : Fin q) (s' : Fin L),
        s(subdivVertex v₀ q L ep i s.castSucc, subdivVertex v₀ q L ep i s.succ) =
        s(subdivVertex v₀ q L ep i' s'.castSucc, subdivVertex v₀ q L ep i' s'.succ) := ⟨i, s, rfl⟩
    dsimp only [colOf, colOfSym]; rw [dif_pos hex]
    rcases subdiv_edge_inj ep hL2 hloopless hex.choose_spec.choose_spec with ⟨hi, hs⟩
    exact congrArg₂ h hi.symm hs.symm
  let HomsCol (h : Fin q → (Fin L → Fin m)) : Finset (Fin V → Fin n) :=
    Finset.univ.filter fun φ => ∀ u w : Fin V, H.Adj u w → φ u ≠ φ w ∧ c.color (φ u) (φ w) = colOf h u w
  let RainCol (h : Fin q → (Fin L → Fin m)) : Finset (Fin V → Fin n) :=
    (HomsCol h).filter Function.Injective
  -- Bijection between `HomsCol h` and `(x : Fin v₀ → Fin n) × ∏ i, openWalks c (h i) (x ep_i.1) (x ep_i.2)`.
  have hHoms_eq : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) =
      (t : ℝ) ^ (q * L) * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, walkProd c (h i) (x (ep i).1) (x (ep i).2) := by
    intro h _
    let Sig := (Finset.univ : Finset (Fin v₀ → Fin n)).sigma fun x =>
      Fintype.piFinset fun i : Fin q => openWalks c (h i) (x (ep i).1) (x (ep i).2)
    have hbij : (HomsCol h).card = Sig.card := by
      refine Finset.card_bij
        (fun φ _ => ⟨fun a => φ ⟨a.val, by omega⟩, fun i j => φ (subdivVertex v₀ q L ep i j)⟩)
        ?_ ?_ ?_
      · intro φ hφ
        have ha := (Finset.mem_filter.mp hφ).2
        refine Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, fun s => ?_⟩⟩
        · dsimp only; exact congrArg φ (Fin.ext (subdivVertex_zero v₀ q L ep i))
        · dsimp only; exact congrArg φ (Fin.ext (subdivVertex_last v₀ q L ep i (by omega)))
        · have hs := ha _ _ ⟨i, s, rfl⟩
          rw [hcolOf_step h i s] at hs; exact hs
      · intro φ₁ _ φ₂ _ heq
        have h1 : (fun a : Fin v₀ => φ₁ ⟨a.val, by omega⟩) = (fun a => φ₂ ⟨a.val, by omega⟩) :=
          congrArg Sigma.fst heq
        have h2 := eq_of_heq (Sigma.mk.inj heq).2
        funext x
        by_cases hbr : x.val < v₀
        · exact congrFun h1 ⟨x.val, hbr⟩
        · have hL1 : 0 < L - 1 := by omega
          let off := x.val - v₀
          let i₀ : Fin q := ⟨off / (L - 1), Nat.div_lt_of_lt_mul (show off < (L - 1) * q by
            have hx := x.isLt; have hmc := mul_comm q (L - 1); dsimp only [off]; omega)⟩
          let j₀ : Fin (L + 1) := ⟨off % (L - 1) + 1, by have := Nat.mod_lt off hL1; omega⟩
          have hx_eq : subdivVertex v₀ q L ep i₀ j₀ = x := Fin.ext (by
            rw [subdivVertex_internal_val v₀ q L ep i₀ j₀ (by dsimp [j₀]; omega)
              (by dsimp [j₀]; have := Nat.mod_lt off hL1; omega)]
            dsimp [i₀, j₀, off]
            have hdm := Nat.div_add_mod (x.val - v₀) (L - 1)
            rw [mul_comm] at hdm; omega)
          rw [← hx_eq]; exact congrFun (congrFun h2 i₀) j₀
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨_, hwp⟩
        have hwp' := Fintype.mem_piFinset.mp hwp
        let φ : Fin V → Fin n := fun x =>
          if hbr : x.val < v₀ then p.1 ⟨x.val, hbr⟩
          else
            let off := x.val - v₀
            have hL1 : 0 < L - 1 := by omega
            p.2 ⟨off / (L - 1), Nat.div_lt_of_lt_mul (show off < (L - 1) * q by
              have hx := x.isLt; have hmc := mul_comm q (L - 1); dsimp only [off]; omega)⟩
              ⟨off % (L - 1) + 1, by have := Nat.mod_lt off hL1; omega⟩
        have hφ_sub : ∀ i j, φ (subdivVertex v₀ q L ep i j) = p.2 i j := fun i j => by
          have hw := (Finset.mem_filter.mp (hwp' i)).2
          by_cases h0 : j.val = 0
          · have hj : j = 0 := Fin.ext h0
            rw [hj, hw.1]
            have hbr : (subdivVertex v₀ q L ep i 0).val < v₀ := by
              rw [show (0 : Fin (L + 1)) = ⟨0, by omega⟩ from rfl, subdivVertex_zero]; exact (ep i).1.isLt
            dsimp only [φ]; rw [dif_pos hbr]; exact congrArg p.1 (Fin.ext (subdivVertex_zero v₀ q L ep i))
          · by_cases hlast : j.val = L
            · have hj : j = Fin.last L := Fin.ext hlast
              rw [hj, hw.2.1]
              have hbr : (subdivVertex v₀ q L ep i (Fin.last L)).val < v₀ := by
                rw [show Fin.last L = ⟨L, by omega⟩ from rfl, subdivVertex_last v₀ q L ep i (by omega)]; exact (ep i).2.isLt
              dsimp only [φ]; rw [dif_pos hbr]; exact congrArg p.1 (Fin.ext (subdivVertex_last v₀ q L ep i (by omega)))
            · have hv := subdivVertex_internal_val v₀ q L ep i j (by omega) (by omega)
              have hnb : ¬ (subdivVertex v₀ q L ep i j).val < v₀ := by omega
              dsimp only [φ]; rw [dif_neg hnb]
              have hL1 : 0 < L - 1 := by omega
              have hsub_eq : (subdivVertex v₀ q L ep i j).val - v₀ = (L - 1) * i.val + (j.val - 1) := by
                rw [hv, add_assoc, Nat.add_sub_cancel_left, mul_comm i.val (L - 1)]
              have hdiv : ((subdivVertex v₀ q L ep i j).val - v₀) / (L - 1) = i.val := by
                rw [hsub_eq, Nat.mul_add_div hL1, Nat.div_eq_of_lt (by omega : j.val - 1 < L - 1), add_zero]
              have hmod : ((subdivVertex v₀ q L ep i j).val - v₀) % (L - 1) + 1 = j.val := by
                rw [hsub_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : j.val - 1 < L - 1)]; omega
              exact congrArg₂ (p.2) (Fin.ext hdiv) (Fin.ext hmod)
        refine ⟨φ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u w ⟨i, s, hs⟩ => ?_⟩, ?_⟩
        · have hw := (Finset.mem_filter.mp (hwp' i)).2.2.2 s
          rw [← hφ_sub i s.castSucc, ← hφ_sub i s.succ] at hw
          rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rw [hcolOf_step h i s]; exact hw
          · refine ⟨hw.1.symm, ?_⟩
            rw [c.symm, hw.2, hcolOf_symm h, hcolOf_step h i s]
        · refine Sigma.ext (funext fun a => by dsimp only [φ]; rw [dif_pos a.isLt]) (heq_of_eq ?_)
          funext i j; exact hφ_sub i j
    rw [hbij, Finset.card_sigma, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Fintype.card_piFinset, Nat.cast_prod]
    have hprod_eq : ∏ i : Fin q, walkProd c (h i) (x (ep i).1) (x (ep i).2) =
        ∏ i : Fin q, ((1 / (t : ℝ) ^ L) * ((openWalks c (h i) (x (ep i).1) (x (ep i).2)).card : ℝ)) :=
      Finset.prod_congr rfl fun i _ => walkProd_eq_openWalks c ht_pos (h i) _ _
    rw [hprod_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hcancel : (t : ℝ) ^ (q * L) * (1 / (t : ℝ) ^ L) ^ q = 1 := by
      rw [div_pow, one_pow, ← pow_mul, mul_comm L q]
      field_simp [(pow_pos ht_r (q * L)).ne']
    rw [← mul_assoc, hcancel, one_mul]
  -- Sum `HomsCol h` over all `h ∈ ColFam`.
  have hsum_Homs : (K_den : ℝ) ^ q * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) ≤
      ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) := by
    have hS_prod : ∑ h ∈ ColFam, ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, walkProd c (h i) (x (ep i).1) (x (ep i).2) =
        (K_den : ℝ) ^ q * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hi_eq : ∀ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) =
          (1 / (K_den : ℝ)) * ∑ g ∈ ordTuples (A i) L, walkProd c g (x (ep i).1) (x (ep i).2) := fun i => by
        have h := congrFun (congrFun (S_mat_eq_sum_ordTuples c (A i) (k := L)) (x (ep i).1)) (x (ep i).2)
        have hK_eq : (K_den : ℝ) = ((L + 2).choose L : ℝ) * (L.factorial : ℝ) := by
          dsimp [K_den]; push_cast; rfl
        simp only [mSmul, mSum, hA_card i] at h; rwa [hK_eq]
      have hprod_S : ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2) =
          (1 / (K_den : ℝ)) ^ q * ∏ i : Fin q, ∑ g ∈ ordTuples (A i) L, walkProd c g (x (ep i).1) (x (ep i).2) := by
        rw [Finset.prod_congr rfl fun i _ => hi_eq i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod_S, ← mul_assoc, show (K_den : ℝ) ^ q * (1 / (K_den : ℝ)) ^ q = 1 by
        rw [div_pow, one_pow, mul_one_div_cancel (pow_pos hK_r q).ne'], one_mul]
      rw [show ColFam = Fintype.piFinset (fun i : Fin q => ordTuples (A i) L) from rfl]
      exact (Finset.prod_univ_sum (t := fun i : Fin q => ordTuples (A i) L)
        (f := fun i g => walkProd c g (x (ep i).1) (x (ep i).2))).symm
    calc (K_den : ℝ) ^ q * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q)))
        ≤ (K_den : ℝ) ^ q * ((t : ℝ) ^ (q * L) * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod_S_lb (by positivity)) (by positivity)
      _ = (t : ℝ) ^ (q * L) * ((K_den : ℝ) ^ q * ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, S_mat c (A i) L (x (ep i).1) (x (ep i).2)) := by ring
      _ = (t : ℝ) ^ (q * L) * ∑ h ∈ ColFam, ∑ x : Fin v₀ → Fin n, ∏ i : Fin q, walkProd c (h i) (x (ep i).1) (x (ep i).2) := by
            rw [hS_prod]
      _ = ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun h hh => (hHoms_eq h hh).symm
  -- Non-injective subtraction per `h ∈ ColFam`: `≤ V.choose 2 * n * t^(V - 2)`.
  have hNI_per : ∀ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤ (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) := by
    intro h _
    let badPair (S : Finset (Fin V)) : Finset (Fin V → Fin n) :=
      (HomsCol h).filter fun φ => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ φ a = φ b
    have hsub : HomsCol h \ RainCol h ⊆ ((Finset.univ : Finset (Fin V)).powersetCard 2).biUnion badPair := by
      intro φ hφ
      rcases Finset.mem_sdiff.mp hφ with ⟨hH, hNR⟩
      have hni : ¬ Function.Injective φ := fun hinj => hNR (Finset.mem_filter.mpr ⟨hH, hinj⟩)
      unfold Function.Injective at hni; push Not at hni
      rcases hni with ⟨a, b, hab, hne⟩
      exact Finset.mem_biUnion.mpr ⟨{a, b},
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hne⟩,
        Finset.mem_filter.mpr ⟨hH, a, Finset.mem_insert_self _ _, b,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hne, hab⟩⟩
    have hpair_le : ∀ S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2, (badPair S).card ≤ n * t ^ (V - 2) := by
      intro S hS
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hS).2 with ⟨a, b, hne, rfl⟩
      refine (Finset.card_le_card fun φ hφ => ?_).trans
        (card_nonInjective_connected_pair_le c H hH_conn (colOf h) hne)
      rcases Finset.mem_filter.mp hφ with ⟨hH, x, hx, y, hy, hxy, hφxy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (Finset.mem_filter.mp hH).2⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hφxy
      · exact hφxy.symm
      · exact (hxy rfl).elim
    have hnat : (HomsCol h \ RainCol h).card ≤ V.choose 2 * (n * t ^ (V - 2)) :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (by
        calc ∑ S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2, (badPair S).card
            ≤ ∑ _S ∈ (Finset.univ : Finset (Fin V)).powersetCard 2, n * t ^ (V - 2) := Finset.sum_le_sum hpair_le
          _ = V.choose 2 * (n * t ^ (V - 2)) := by
              rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]))
    exact_mod_cast (by linarith : (HomsCol h \ RainCol h).card ≤ V.choose 2 * n * t ^ (V - 2))
  -- Distinct `h ∈ ColFam` give disjoint rainbow embedding sets inside `rainbowEmbeddings c H`!
  have hRain_disj : (ColFam : Set (Fin q → (Fin L → Fin m))).PairwiseDisjoint RainCol := by
    intro h₁ hh₁ h₂ hh₂ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro φ h1 h2
    apply hne; funext i s
    have h1' := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2 _ _ ⟨i, s, rfl⟩
    have h2' := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).2 _ _ ⟨i, s, rfl⟩
    rw [hcolOf_step h₁ i s] at h1'; rw [hcolOf_step h₂ i s] at h2'
    exact h1'.2.symm.trans h2'.2
  have hRain_sub : ColFam.biUnion RainCol ⊆ rainbowEmbeddings c H := by
    intro φ hφ
    rcases Finset.mem_biUnion.mp hφ with ⟨h, hh, hφR⟩
    rcases Finset.mem_filter.mp hφR with ⟨hφH, hinj⟩
    have hcol := (Finset.mem_filter.mp hφH).2
    have hmem_h := Fintype.mem_piFinset.mp hh
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj, fun u₁ v₁ u₂ v₂ ha1 ha2 hce => ?_⟩
    rcases ha1 with ⟨i₁, s₁, hs1⟩
    rcases ha2 with ⟨i₂, s₂, hs2⟩
    have hc1 : c.color (φ u₁) (φ v₁) = c.color (φ (subdivVertex v₀ q L ep i₁ s₁.castSucc))
        (φ (subdivVertex v₀ q L ep i₁ s₁.succ)) := by
      rcases Sym2.eq_iff.mp hs1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have hc2 : c.color (φ u₂) (φ v₂) = c.color (φ (subdivVertex v₀ q L ep i₂ s₂.castSucc))
        (φ (subdivVertex v₀ q L ep i₂ s₂.succ)) := by
      rcases Sym2.eq_iff.mp hs2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact c.symm _ _
    have he1 := (hcol _ _ ⟨i₁, s₁, rfl⟩).2
    have he2 := (hcol _ _ ⟨i₂, s₂, rfl⟩).2
    rw [hcolOf_step h i₁ s₁] at he1; rw [hcolOf_step h i₂ s₂] at he2
    have hhh : h i₁ s₁ = h i₂ s₂ := he1.symm.trans (hc1.symm.trans (hce.trans (hc2.trans he2)))
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      have m1 : h i₁ s₁ ∈ A i₁ := (Finset.mem_filter.mp (hmem_h i₁)).2.2 s₁
      have m2 : h i₂ s₂ ∈ A i₂ := (Finset.mem_filter.mp (hmem_h i₂)).2.2 s₂
      rw [hhh] at m1
      exact Finset.disjoint_left.mp (hA_disj i₁ i₂ hne) m1 m2
    subst hi_eq
    have hs_eq : s₁ = s₂ := (Finset.mem_filter.mp (hmem_h i₁)).2.1 hhh
    rw [hs1, hs2, hs_eq]
  have hsum_Rain : ∑ h ∈ ColFam, ((HomsCol h).card : ℝ) -
      (K_den : ℝ) ^ q * ((V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2)) ≤
      ((rainbowEmbeddings c H).card : ℝ) := by
    have h1 : ∑ h ∈ ColFam, ((RainCol h).card : ℝ) ≤ ((rainbowEmbeddings c H).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion hRain_disj).symm.trans_le (Finset.card_le_card hRain_sub)
    have h2 : ∀ h ∈ ColFam, ((HomsCol h).card : ℝ) - ((HomsCol h \ RainCol h).card : ℝ) ≤ ((RainCol h).card : ℝ) := fun h _ => by
      have hsd := Finset.card_sdiff_add_card_inter (HomsCol h) (RainCol h)
      have hsub' : RainCol h ⊆ HomsCol h := Finset.filter_subset _ _
      rw [Finset.inter_eq_right.mpr hsub'] at hsd
      have : ((HomsCol h \ RainCol h).card : ℝ) + ((RainCol h).card : ℝ) = ((HomsCol h).card : ℝ) := by exact_mod_cast hsd
      linarith
    have h3 : ∑ h ∈ ColFam, ((HomsCol h \ RainCol h).card : ℝ) ≤
        (K_den : ℝ) ^ q * ((V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2)) :=
      (Finset.sum_le_sum hNI_per).trans_eq (by
        rw [Finset.sum_const, hColFam_card', nsmul_eq_mul, Nat.cast_pow])
    have h4 := Finset.sum_le_sum h2
    rw [Finset.sum_sub_distrib] at h4
    linarith
  -- Show non-injective loss is at most half of the main term!
  have hNI_half : (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
    have hqL_sub : q * (L - 1) + q = q * L := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hexp_t : q * L = (V - 2) + (q + 2 - v₀) := by dsimp [V]; omega
    have hnt : (n : ℝ) ≤ ((m : ℝ) + 1) * (t : ℝ) := by
      have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
      have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
      linarith
    have hpow_n : (n : ℝ) ^ (q + 1 - v₀) ≤ ((m : ℝ) + 1) ^ (q + 1 - v₀) * (t : ℝ) ^ (q + 1 - v₀) := by
      calc _ ≤ (((m : ℝ) + 1) * (t : ℝ)) ^ (q + 1 - v₀) := pow_le_pow_left₀ hn_r.le hnt _
        _ = _ := mul_pow _ _ _
    have hV2 : (V.choose 2 : ℝ) ≤ (V : ℝ) ^ 2 := by
      have : V.choose 2 ≤ V * V := by
        rw [Nat.choose_two_right]; exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left V (Nat.sub_le V 1))
      exact_mod_cast (by simpa [sq] using this : V.choose 2 ≤ V ^ 2)
    have ht_r' : (2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ (q + 1 - v₀) ≤ (t : ℝ) := by
      exact_mod_cast ht
    have hmain : (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * (n : ℝ) ^ (q + 1 - v₀) ≤ (t : ℝ) ^ (q + 2 - v₀) := by
      calc _ ≤ (2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 * (((m : ℝ) + 1) ^ (q + 1 - v₀) * (t : ℝ) ^ (q + 1 - v₀)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hV2 (by positivity)) hpow_n (by positivity) (by positivity)
        _ = ((2 : ℝ) ^ (q + 2) * (V : ℝ) ^ 2 * ((m : ℝ) + 1) ^ (q + 1 - v₀)) * (t : ℝ) ^ (q + 1 - v₀) := by ring
        _ ≤ (t : ℝ) * (t : ℝ) ^ (q + 1 - v₀) := mul_le_mul_of_nonneg_right ht_r' (by positivity)
        _ = (t : ℝ) ^ (q + 2 - v₀) := by
              rw [show q + 2 - v₀ = (q + 1 - v₀) + 1 by omega, pow_succ']
    have hn_rel : (n : ℝ) ^ q = (n : ℝ) ^ (q - v₀) * (n : ℝ) ^ v₀ := by
      rw [← pow_add]; congr 1; omega
    have h1 := mul_le_mul_of_nonneg_right hmain (pow_nonneg ht_r.le (V - 2))
    rw [show (t : ℝ) ^ (q + 2 - v₀) * (t : ℝ) ^ (V - 2) = (t : ℝ) ^ (q * L) by
      rw [← pow_add, add_comm, ← hexp_t]] at h1
    rw [show (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) =
        (t : ℝ) ^ (q * L) / (2 ^ (q + 2) * (n : ℝ) ^ (q - v₀)) by
          rw [hn_rel, show (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) * 2 by rw [pow_succ]]
          field_simp [hn_r.ne']]
    rw [le_div_iff₀ (by positivity)]
    have h2 : (n : ℝ) * (n : ℝ) ^ (q - v₀) = (n : ℝ) ^ (q + 1 - v₀) := by
      rw [show q + 1 - v₀ = (q - v₀) + 1 by omega, pow_succ']
    calc (V.choose 2 : ℝ) * (n : ℝ) * (t : ℝ) ^ (V - 2) * ((2 : ℝ) ^ (q + 2) * (n : ℝ) ^ (q - v₀))
        = (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (q - v₀)) * (t : ℝ) ^ (V - 2) := by ring
      _ = (2 : ℝ) ^ (q + 2) * (V.choose 2 : ℝ) * (n : ℝ) ^ (q + 1 - v₀) * (t : ℝ) ^ (V - 2) := by rw [h2]
      _ ≤ (t : ℝ) ^ (q * L) := h1
  -- Final density comparison using `1 ≤ K_den^q` and `t ≥ n / (m + 1)`.
  have hK1 : (1 : ℝ) ≤ (K_den : ℝ) ^ q := one_le_pow₀ (by exact_mod_cast hK_pos)
  have ht_lb : (n : ℝ) / ((m : ℝ) + 1) ≤ (t : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_pos
    linarith
  have hmain_lb : (1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (q * L))) * (n : ℝ) ^ V ≤
      (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
    have htp : ((n : ℝ) / ((m : ℝ) + 1)) ^ (q * L) ≤ (t : ℝ) ^ (q * L) :=
      pow_le_pow_left₀ (by positivity) ht_lb _
    have hqL_sub : q * (L - 1) + q = q * L := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
    have hexp_n : (n : ℝ) ^ (q * L) * (n : ℝ) ^ v₀ = (n : ℝ) ^ V * (n : ℝ) ^ q := by
      rw [← pow_add, ← pow_add]; congr 1; dsimp [V]; omega
    calc (1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (q * L))) * (n : ℝ) ^ V
        = (1 / 2 : ℝ) * (((n : ℝ) / ((m : ℝ) + 1)) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) := by
            rw [div_pow, pow_succ]
            have : (1 / 2 : ℝ) * ((n : ℝ) ^ (q * L) / ((m : ℝ) + 1) ^ (q * L) *
                ((n : ℝ) ^ v₀ / ((2 : ℝ) ^ (q + 1) * (n : ℝ) ^ q))) =
                ((n : ℝ) ^ (q * L) * (n : ℝ) ^ v₀) /
                ((2 : ℝ) ^ (q + 1) * 2 * ((m : ℝ) + 1) ^ (q * L) * (n : ℝ) ^ q) := by ring
            rw [this, hexp_n]; field_simp [hn_r.ne', (show (m : ℝ) + 1 ≠ 0 by linarith)]
      _ ≤ (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htp (by positivity)) (by norm_num)
  have hcomb : (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))) ≤
      ((rainbowEmbeddings c H).card : ℝ) := by
    have hK_mul := mul_le_mul_of_nonneg_right hNI_half (pow_nonneg hK_r.le q)
    have h1 := mul_le_mul_of_nonneg_right hK1
      (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ((t : ℝ) ^ (q * L) * ((n : ℝ) ^ v₀ / (2 ^ (q + 1) * (n : ℝ) ^ q))))
    linarith [hsum_Homs, hsum_Rain, hK_mul, h1]
  exact hmain_lb.trans hcomb

/-- **Headline 1 (Positive Rainbow Density for Uniform Subdivisions across `[qL + 2q, 3qL]`):** -/
theorem hasPositiveRainbowDensityAt_subdiv {v₀ q L m : ℕ}
    (ep : Fin q → Fin v₀ × Fin v₀) (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL : 120 * q ^ 2 + 12000 ≤ L) (hconn : BaseConnected v₀ q ep)
    (hm_lo : q * L + 2 * q ≤ m) (hm_hi : m ≤ 3 * q * L) :
    HasPositiveRainbowDensityAt (graphSubdiv v₀ q L ep (by nlinarith)) m :=
  ⟨1 / (2 ^ (q + 2) * ((m : ℝ) + 1) ^ (q * L)), by positivity,
   2 ^ (q + 2) * (v₀ + q * (L - 1)) ^ 2 * (m + 1) ^ (q + 1 - v₀),
   fun _ ht c => card_rainbowEmbeddings_subdiv_lb c ep hv0 hvq hloopless hL hconn hm_lo hm_hi rfl ht⟩

/-- **Headline 2 (Constant-Slack Uniform Subdivisions for ALL `m ≥ qL + 2q`):**
Bridges `m > 3qL` via `ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3` (all `t ≥ 1`). -/
theorem hasRainbow_subdiv_constant_slack {n m t v₀ q L : ℕ} (c : BalancedColoring n m t)
    (ep : Fin q → Fin v₀ × Fin v₀) (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL : 120 * q ^ 2 + 12000 ≤ L) (hconn : BaseConnected v₀ q ep)
    (hm : q * L + 2 * q ≤ m) (hn : n = m * t + 1)
    (ht : 2 ^ (q + 2) * (v₀ + q * (L - 1)) ^ 2 * (m + 1) ^ (q + 1 - v₀) ≤ t) :
    HasRainbow c (graphSubdiv v₀ q L ep (by nlinarith)) := by
  have hL2 : 2 ≤ L := by nlinarith
  by_cases h3 : m ≤ 3 * q * L
  · have hlb := card_rainbowEmbeddings_subdiv_lb c ep hv0 hvq hloopless hL hconn hm h3 hn ht
    have hpos : (0 : ℝ) < ((rainbowEmbeddings c (graphSubdiv v₀ q L ep hL2)).card : ℝ) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by nlinarith : 0 < n)
      exact lt_of_lt_of_le (by positivity) hlb
    rcases Finset.card_pos.mp (Nat.cast_pos.mp hpos) with ⟨f, hf⟩
    have hf' := (Finset.mem_filter.mp hf).2
    exact ⟨⟨f, hf'.1⟩, fun u1 v1 u2 v2 ha1 ha2 hc => hf'.2 u1 v1 u2 v2 ha1 ha2 hc⟩
  · have he := graphSubdiv_edgeFinset_card ep hL2 hloopless
    have hV_le_E : v₀ + q * (L - 1) ≤ q * L := by
      have : q * (L - 1) + q = q * L := by
        rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
      omega
    have ht1 : 1 ≤ t := le_trans (Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) _) (pow_pos (by omega) 2))
      (pow_pos (Nat.succ_pos m) _)) ht
    exact Erdos811.ConsumptionSubtractedAbel.hasRainbow_consumption_2deg_3 c hn ht1
      (graphSubdiv v₀ q L ep hL2) (by rw [he]; exact hV_le_E)
      (graphSubdiv_backDeg_le_two ep hL2)
      (by rw [he]; exact le_of_lt (lt_of_eq_of_lt (by ring : 3 * (q * L) = 3 * q * L) (Nat.lt_of_not_ge h3)))

theorem hasBalancedRainbowPropertyAt_subdiv_constant_slack {v₀ q L m : ℕ}
    (ep : Fin q → Fin v₀ × Fin v₀) (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL : 120 * q ^ 2 + 12000 ≤ L) (hconn : BaseConnected v₀ q ep)
    (hm : q * L + 2 * q ≤ m) :
    HasBalancedRainbowPropertyAt (graphSubdiv v₀ q L ep (by nlinarith)) m :=
  ⟨2 ^ (q + 2) * (v₀ + q * (L - 1)) ^ 2 * (m + 1) ^ (q + 1 - v₀),
   fun _ ht c => hasRainbow_subdiv_constant_slack c ep hv0 hvq hloopless hL hconn hm rfl ht⟩

theorem fc_hasRainbow_subdiv_constant_slack {v₀ q L m : ℕ}
    (ep : Fin q → Fin v₀ × Fin v₀) (hv0 : 2 ≤ v₀) (hvq : v₀ ≤ q)
    (hloopless : ∀ i : Fin q, (ep i).1 ≠ (ep i).2)
    (hL : 120 * q ^ 2 + 12000 ≤ L) (hconn : BaseConnected v₀ q ep)
    (hm : q * L + 2 * q ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdiv v₀ q L ep (by nlinarith)).Copy ⊤, FCIsRainbow f.toHom C := by
  rcases hasBalancedRainbowPropertyAt_subdiv_constant_slack ep hv0 hvq hloopless hL hconn hm with ⟨t₀, ht₀⟩
  exact ⟨max t₀ 1, fun t ht C hbal =>
    (hasRainbow_iff_fc_copy (by nlinarith) rfl C hbal _).mp
      (ht₀ t (le_trans (le_max_left _ _) ht) (balancedColoringOfFC (by nlinarith) rfl C hbal))⟩

/-! ### 6. Concrete Corollaries: Balanced `Θ_{L,L,L}` (`E + 6`) & `K₄`-Subdivision (`E + 12`) -/

/-- Edge list of the 3-parallel-edge base multigraph for `Θ_{L,L,L}`. -/
def thetaEp : Fin 3 → Fin 2 × Fin 2 := fun _ => (0, 1)

lemma thetaEp_loopless : ∀ i : Fin 3, (thetaEp i).1 ≠ (thetaEp i).2 := by
  intro i; decide +revert

lemma thetaEp_connected : BaseConnected 2 3 thetaEp := by
  intro a b; fin_cases a <;> fin_cases b
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨0, Or.inl rfl⟩
  · exact Relation.ReflTransGen.single ⟨0, Or.inr rfl⟩
  · exact Relation.ReflTransGen.refl

/-- **Balanced Theta Graph `Θ_{L,L,L}` (`L ≥ 13,080`, `m ≥ 3L + 6`):** constant slack `+6`! -/
theorem hasBalancedRainbowPropertyAt_theta_add_6 {L m : ℕ} (hL : 13080 ≤ L) (hm : 3 * L + 6 ≤ m) :
    HasBalancedRainbowPropertyAt (graphSubdiv 2 3 L thetaEp (by omega)) m :=
  hasBalancedRainbowPropertyAt_subdiv_constant_slack thetaEp (by decide) (by decide)
    thetaEp_loopless (by omega) thetaEp_connected (by omega)

theorem fc_hasRainbow_theta_add_6 {L m : ℕ} (hL : 13080 ≤ L) (hm : 3 * L + 6 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdiv 2 3 L thetaEp (by omega)).Copy ⊤, FCIsRainbow f.toHom C :=
  fc_hasRainbow_subdiv_constant_slack thetaEp (by decide) (by decide)
    thetaEp_loopless (by omega) thetaEp_connected (by omega)

/-- Edge list of the `K₄` base graph for `K₄`-subdivisions. -/
def k4Ep : Fin 6 → Fin 4 × Fin 4
  | 0 => (0, 1)
  | 1 => (0, 2)
  | 2 => (0, 3)
  | 3 => (1, 2)
  | 4 => (1, 3)
  | 5 => (2, 3)

lemma k4Ep_loopless : ∀ i : Fin 6, (k4Ep i).1 ≠ (k4Ep i).2 := by
  intro i; fin_cases i <;> decide

lemma k4Ep_connected : BaseConnected 4 6 k4Ep := by
  have h0 : ∀ a : Fin 4, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 6, k4Ep i = (x, y) ∨ k4Ep i = (y, x)) 0 a := fun a => by
    fin_cases a
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨0, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨1, Or.inl rfl⟩
    · exact Relation.ReflTransGen.single ⟨2, Or.inl rfl⟩
  have hsym : ∀ {x y : Fin 4}, Relation.ReflTransGen
      (fun x y => ∃ i : Fin 6, k4Ep i = (x, y) ∨ k4Ep i = (y, x)) x y →
      Relation.ReflTransGen (fun x y => ∃ i : Fin 6, k4Ep i = (x, y) ∨ k4Ep i = (y, x)) y x := by
    intro x y h; induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ he ih =>
      have hstep : Relation.ReflTransGen
          (fun x y => ∃ i : Fin 6, k4Ep i = (x, y) ∨ k4Ep i = (y, x)) _ _ :=
        match he with
        | ⟨i, Or.inl hi⟩ => Relation.ReflTransGen.single ⟨i, Or.inr hi⟩
        | ⟨i, Or.inr hi⟩ => Relation.ReflTransGen.single ⟨i, Or.inl hi⟩
      exact hstep.trans ih
  intro a b; exact (hsym (h0 a)).trans (h0 b)

/-- **Balanced `K₄`-Subdivision (`L ≥ 16,320`, `m ≥ 6L + 12`):** constant slack `+12`! -/
theorem hasBalancedRainbowPropertyAt_K4Subdiv_add_12 {L m : ℕ} (hL : 16320 ≤ L) (hm : 6 * L + 12 ≤ m) :
    HasBalancedRainbowPropertyAt (graphSubdiv 4 6 L k4Ep (by omega)) m :=
  hasBalancedRainbowPropertyAt_subdiv_constant_slack k4Ep (by decide) (by decide)
    k4Ep_loopless (by omega) k4Ep_connected (by omega)

theorem fc_hasRainbow_K4Subdiv_add_12 {L m : ℕ} (hL : 16320 ≤ L) (hm : 6 * L + 12 ≤ m) :
    ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
      ∀ C : TopEdgeLabeling (Fin (m * t + 1)) (Fin m), FCIsBalanced C →
        ∃ f : (graphSubdiv 4 6 L k4Ep (by omega)).Copy ⊤, FCIsRainbow f.toHom C :=
  fc_hasRainbow_subdiv_constant_slack k4Ep (by decide) (by decide)
    k4Ep_loopless (by omega) k4Ep_connected (by omega)

end Erdos811.ConstantSlackSubdivisions
