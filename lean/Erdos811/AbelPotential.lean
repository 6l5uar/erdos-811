import Erdos811.LinearDegeneracy

/-!
# Abel-Summation Non-Uniform Potential Law (Wave 9 + Wave 10)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `native_decide`, 0 `admit`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Deduplicated Co-Parent Counts & Discrete Abel Summation:**
   - `hasCommonFuture`, `dedupBackDeg`, `abel_dedup_weighted_le`.
2. **Pure-`ℚ` Bin-Integral Cancellation Lemma:**
   - `bin_sum_cancel_le` (exact `K * x` subdivision; zero real integrals).
3. **General Zero-Exception (`t ≥ 1`) Non-Uniform Potential Embedding:**
   - `hasRainbow_of_nonuniform_potential` (exact 3-line linear combination in `t - 1`).
4. **Wave 9 Uniform-`α` Corollaries (all `t ≥ 1`, `k ≤ e`):**
   - `hasRainbow_degeneracy_4d_sub_2` (`m ≥ (4d - 2) e`),
   - `hasRainbow_degeneracy_37321` (`m ≥ 3.7321 d e`).
5. **Wave 10 `K = 200` Abel Bin Certificate & 5 Headline Zero-Exception Theorems (`t ≥ 1`):**
   - `hasRainbow_of_abelBinCert`,
   - `hasRainbow_abel_general_27275` (`m ≥ 2.7275 d e`) + `fc_` bridge,
   - `hasRainbow_abel_2deg_38052` (`d ≤ 2, m ≥ 3.8052 e`) + `fc_` bridge,
   - `hasRainbow_abel_3deg_64650` (`d ≤ 3, m ≥ 6.4650 e`),
   - `hasRainbow_abel_4deg_91852` (`d ≤ 4, m ≥ 9.1852 e`),
   - `hasRainbow_abel_planar_119085` (`d ≤ 5, m ≥ 11.9085 e`) + `fc_` bridge.
-/

namespace Erdos811.AbelPotential

open Finset Erdos811 Erdos811.LinearDegeneracy
open scoped BigOperators

/-! ### 1. Deduplicated Co-Parent Counts & Discrete Abel Summation -/

/-- Whether vertices `a` and `b` share a common future neighbor `l > max(a, b)` in `H`. -/
def hasCommonFuture {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (a b : Fin k) : Prop :=
  ∃ l : Fin k, max a.val b.val < l.val ∧ H.Adj a l ∧ H.Adj b l

instance {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (a b : Fin k) : Decidable (hasCommonFuture H a b) := by
  unfold hasCommonFuture; infer_instance

/-- Deduplicated co-parent back-degree of `j`: number of `a < j` sharing a future neighbor with `j`. -/
def dedupBackDeg {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (j : Fin k) : ℕ :=
  (Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ hasCommonFuture H a j)).card

private lemma sum_backDeg_eq_edges {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    ∑ i : Fin k, backDeg H i = H.edgeFinset.card := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ i : Fin k, H.degree i = 2 * ∑ i : Fin k, backDeg H i := by
    have hsplit : ∀ i : Fin k, H.degree i =
        (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i)).card +
        (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      intro i; rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hpart : H.neighborFinset i =
          Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i) ∪
          Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j) := by
        ext j; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_univ, true_and]
        exact ⟨fun h => (lt_or_gt_of_ne (H.ne_of_adj h)).elim (fun hlt => Or.inr ⟨hlt, h⟩) (fun hgt => Or.inl ⟨hgt, h.symm⟩),
          fun h => h.elim (fun ⟨_, ha⟩ => ha.symm) (fun ⟨_, ha⟩ => ha)⟩
      have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < i.val ∧ H.Adj j i))
          (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)) :=
        Finset.disjoint_left.mpr fun j h1 h2 => by
          have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
      rw [hpart, Finset.card_union_of_disjoint hdisj]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hswap : ∑ i : Fin k, (Finset.univ.filter (fun j : Fin k => i.val < j.val ∧ H.Adj i j)).card =
        ∑ j : Fin k, (Finset.univ.filter (fun i : Fin k => i.val < j.val ∧ H.Adj i j)).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    rw [hswap]; unfold backDeg; ring
  omega

private lemma prevEdges_lt_of_backDeg_pos {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    {i : Fin k} (hd : 1 ≤ backDeg H i) :
    prevEdges H i.val ≤ H.edgeFinset.card - 1 := by
  have hsub : prevEdges H i.val + backDeg H i ≤ ∑ j : Fin k, backDeg H j := by
    unfold prevEdges
    have hnot : i ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by simp
    have hle := Finset.sum_le_univ_sum_of_nonneg
      (s := insert i (Finset.univ.filter (fun j : Fin k => j.val < i.val)))
      (f := backDeg H) (fun _ => Nat.zero_le _)
    rw [Finset.sum_insert hnot] at hle; omega
  rw [sum_backDeg_eq_edges] at hsub; omega

private lemma card_back_pairs_le {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (l : Fin k) (S : Finset (Fin k × Fin k))
    (hS : ∀ p ∈ S, p.1.val < p.2.val ∧ p.2.val < l.val ∧ H.Adj p.1 l ∧ H.Adj p.2 l) :
    2 * S.card ≤ backDeg H l * (backDeg H l - 1) := by
  let Bl := Finset.univ.filter (fun a : Fin k => a.val < l.val ∧ H.Adj a l)
  have hsub : S ⊆ Bl.offDiag := by
    intro ⟨a, b⟩ hab
    rcases hS (a, b) hab with ⟨h1, h2, h3, h4⟩
    exact mem_offDiag.mpr ⟨mem_filter.mpr ⟨mem_univ _, lt_trans h1 h2, h3⟩,
      mem_filter.mpr ⟨mem_univ _, h2, h4⟩, fun heq => by have := congrArg Fin.val heq; omega⟩
  have hswap_disj : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    rcases mem_image.mp h2 with ⟨⟨c, d⟩, hcd, heq⟩
    simp only [Prod.swap, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    have hcd1 : c.val < d.val := (hS (c, d) hcd).1
    have h11 : d.val < c.val := (hS (d, c) h1).1
    omega
  have hun : S ∪ S.image Prod.swap ⊆ Bl.offDiag := by
    refine Finset.union_subset hsub ?_
    intro ⟨a, b⟩ hab
    rcases mem_image.mp hab with ⟨⟨c, d⟩, hcd, heq⟩
    simp only [Prod.swap, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    rcases mem_offDiag.mp (hsub hcd) with ⟨h1, h2, hne⟩
    exact mem_offDiag.mpr ⟨h2, h1, hne.symm⟩
  have hc := Finset.card_le_card hun
  rw [Finset.card_union_of_disjoint hswap_disj,
      Finset.card_image_of_injective _ Prod.swap_injective,
      Finset.offDiag_card] at hc
  have hmul : Bl.card * Bl.card - Bl.card = Bl.card * (Bl.card - 1) := by
    cases Bl.card with
    | zero => simp
    | succ c => simp [Nat.add_mul, Nat.mul_add]
  rw [hmul] at hc
  change 2 * S.card ≤ Bl.card * (Bl.card - 1)
  omega

/-- **Discrete Abel Summation Lemma** for deduplicated co-parent weights. -/
theorem abel_dedup_weighted_le {k d : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hd : ∀ i : Fin k, backDeg H i ≤ d) (g : ℕ → ℚ) (hg_nn : ∀ x, 0 ≤ g x) (hg_mono : Monotone g)
    {i : ℕ} (hi : 1 ≤ i) :
    2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (dedupBackDeg H j : ℚ) * g j.val ≤
    (d - 1 : ℚ) * (((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) * g (i - 1) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (backDeg H j : ℚ) * g j.val) := by
  classical
  let P_i : Finset (Fin k × Fin k) :=
    Finset.univ.filter (fun p : Fin k × Fin k =>
      p.1.val < p.2.val ∧ p.2.val < i ∧ hasCommonFuture H p.1 p.2)
  have hsum_P : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (dedupBackDeg H j : ℚ) * g j.val =
      ∑ p ∈ P_i, g p.2.val := by
    have h1 : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (dedupBackDeg H j : ℚ) * g j.val =
        ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ hasCommonFuture H a j), g j.val := by
      intro j _; simp [dedupBackDeg]
    rw [Finset.sum_congr rfl h1]
    have hbi : P_i = (Finset.univ.filter (fun j : Fin k => j.val < i)).biUnion
        (fun j => (Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ hasCommonFuture H a j)).image (·, j)) := by
      ext ⟨a, b⟩
      simp only [P_i, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨b, h2, a, ⟨h1, h3⟩, rfl, rfl⟩
      · rintro ⟨j, hj, a', ⟨h1, h3⟩, rfl, rfl⟩; exact ⟨h1, hj, h3⟩
    rw [hbi, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
    · intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      rcases mem_image.mp h1 with ⟨_, _, e1⟩
      rcases mem_image.mp h2 with ⟨_, _, e2⟩
      exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
  -- Assign each pair p ∈ P_i a witness common future neighbor witness p > p.2
  let wit (p : Fin k × Fin k) : Fin k :=
    if hp : hasCommonFuture H p.1 p.2 then Classical.choose hp else p.2
  have hwit_spec : ∀ p ∈ P_i, p.1.val < p.2.val ∧ p.2.val < (wit p).val ∧
      H.Adj p.1 (wit p) ∧ H.Adj p.2 (wit p) := by
    intro p hp
    rcases (mem_filter.mp hp).2 with ⟨h1, _, hcf⟩
    have hw : max p.1.val p.2.val < (wit p).val ∧ H.Adj p.1 (wit p) ∧ H.Adj p.2 (wit p) := by
      dsimp only [wit]; rw [dif_pos hcf]; exact Classical.choose_spec hcf
    exact ⟨h1, (Nat.max_lt.mp hw.1).2, hw.2.1, hw.2.2⟩
  -- Split P_i by whether (wit p).val < i or i ≤ (wit p).val
  let P_lo := P_i.filter (fun p => (wit p).val < i)
  let P_hi := P_i.filter (fun p => i ≤ (wit p).val)
  have hsplit : ∑ p ∈ P_i, g p.2.val = (∑ p ∈ P_lo, g p.2.val) + (∑ p ∈ P_hi, g p.2.val) := by
    have hd_s : Disjoint P_lo P_hi := Finset.disjoint_left.mpr fun p h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    have hu : P_lo ∪ P_hi = P_i := by
      ext p; simp only [P_lo, P_hi, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases hl : (wit p).val < i
        · left; exact ⟨h, hl⟩
        · right; exact ⟨h, by omega⟩
    rw [← hu, Finset.sum_union hd_s]
  have hlo : 2 * ∑ p ∈ P_lo, g p.2.val ≤
      (d - 1 : ℚ) * ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), (backDeg H l : ℚ) * g l.val := by
    have hstep1 : ∑ p ∈ P_lo, g p.2.val ≤
        ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i),
          ((P_lo.filter (fun p => wit p = l)).card : ℚ) * g l.val := by
      have hfib : ∑ p ∈ P_lo, g p.2.val =
          ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i),
            ∑ p ∈ P_lo.filter (fun p => wit p = l), g p.2.val := by
        symm
        refine Finset.sum_fiberwise_of_maps_to (fun (p : Fin k × Fin k) hp => ?_) (fun p => g p.2.val)
        exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
      rw [hfib]
      refine Finset.sum_le_sum fun l _ => ?_
      calc ∑ p ∈ P_lo.filter (fun p => wit p = l), g p.2.val
          ≤ ∑ _p ∈ P_lo.filter (fun p => wit p = l), g l.val :=
            Finset.sum_le_sum fun p hp => by
              rcases mem_filter.mp hp with ⟨hp', hwl⟩
              have hlt := (hwit_spec p (mem_filter.mp hp').1).2.1
              rw [hwl] at hlt
              exact hg_mono (le_of_lt hlt)
        _ = ((P_lo.filter (fun p => wit p = l)).card : ℚ) * g l.val := by simp
    calc 2 * ∑ p ∈ P_lo, g p.2.val
        ≤ 2 * ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i),
            ((P_lo.filter (fun p => wit p = l)).card : ℚ) * g l.val :=
          mul_le_mul_of_nonneg_left hstep1 (by norm_num)
      _ = ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i),
            (2 * (P_lo.filter (fun p => wit p = l)).card : ℚ) * g l.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i),
            (d - 1 : ℚ) * ((backDeg H l : ℚ) * g l.val) := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hpair : 2 * (P_lo.filter (fun p => wit p = l)).card ≤ backDeg H l * (backDeg H l - 1) :=
            card_back_pairs_le H l _ fun p hp => by
              rcases mem_filter.mp hp with ⟨hp', hwl⟩
              have hs := hwit_spec p (mem_filter.mp hp').1
              rw [hwl] at hs; exact hs
          have hbd : (2 * (P_lo.filter (fun p => wit p = l)).card : ℚ) ≤ (d - 1 : ℚ) * (backDeg H l : ℚ) := by
            by_cases h0 : backDeg H l = 0
            · have hp0 : (P_lo.filter (fun p => wit p = l)).card = 0 := by rw [h0] at hpair; omega
              simp [h0, hp0]
            · have hdl : backDeg H l - 1 ≤ d - 1 := by have := hd l; omega
              have hq : 2 * (P_lo.filter (fun p => wit p = l)).card ≤ (d - 1) * backDeg H l :=
                hpair.trans ((Nat.mul_le_mul_left _ hdl).trans_eq (mul_comm _ _))
              have h1d : 1 ≤ d := by have := hd l; omega
              exact_mod_cast (by zify [h1d] at hq; exact hq : (2 * (P_lo.filter (fun p => wit p = l)).card : ℤ) ≤ ((d : ℤ) - 1) * (backDeg H l : ℤ))
          calc (2 * (P_lo.filter (fun p => wit p = l)).card : ℚ) * g l.val
              ≤ ((d - 1 : ℚ) * (backDeg H l : ℚ)) * g l.val := mul_le_mul_of_nonneg_right hbd (hg_nn l.val)
            _ = (d - 1 : ℚ) * ((backDeg H l : ℚ) * g l.val) := by ring
      _ = (d - 1 : ℚ) * ∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), (backDeg H l : ℚ) * g l.val := by
          rw [Finset.mul_sum]
  have hhi : 2 * ∑ p ∈ P_hi, g p.2.val ≤
      (d - 1 : ℚ) * (((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) * g (i - 1)) := by
    have hstep1 : ∑ p ∈ P_hi, g p.2.val ≤ (P_hi.card : ℚ) * g (i - 1) := by
      calc ∑ p ∈ P_hi, g p.2.val
          ≤ ∑ _p ∈ P_hi, g (i - 1) :=
            Finset.sum_le_sum fun p hp => hg_mono (by
              have := (mem_filter.mp (mem_filter.mp hp).1).2.2.1; omega)
        _ = (P_hi.card : ℚ) * g (i - 1) := by simp
    have hcard_hi : 2 * P_hi.card ≤ (d - 1) * (H.edgeFinset.card - prevEdges H i) := by
      have hfib : P_hi.card = ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val),
          (P_hi.filter (fun p => wit p = l)).card :=
        Finset.card_eq_sum_card_fiberwise (fun (p : Fin k × Fin k) hp =>
          mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩)
      have htail : ∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val), backDeg H l =
          H.edgeFinset.card - prevEdges H i := by
        have htot := sum_backDeg_eq_edges H
        have hpart : (∑ l ∈ Finset.univ.filter (fun l : Fin k => l.val < i), backDeg H l) +
            (∑ l ∈ Finset.univ.filter (fun l : Fin k => i ≤ l.val), backDeg H l) =
            ∑ l : Fin k, backDeg H l := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun l h1 h2 => by
            have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega)]
          congr 1; ext l; simp only [mem_union, mem_filter, mem_univ, true_and]; exact iff_of_true (lt_or_ge l.val i) trivial
        change prevEdges H i + _ = _ at hpart
        omega
      rw [hfib, Finset.mul_sum, ← htail, Finset.mul_sum]
      refine Finset.sum_le_sum fun l _ => ?_
      have hpair := card_back_pairs_le H l (P_hi.filter (fun p => wit p = l)) fun p hp => by
        have hp' := mem_filter.mp hp
        have hs := hwit_spec p (mem_filter.mp hp'.1).1
        rw [hp'.2] at hs; exact hs
      have hdl : backDeg H l - 1 ≤ d - 1 := by have := hd l; omega
      exact hpair.trans ((Nat.mul_le_mul_left _ hdl).trans_eq (mul_comm _ _))
    have hq_hi : (2 * P_hi.card : ℚ) ≤ (d - 1 : ℚ) * ((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) := by
      by_cases hd0 : d = 0
      · have hP0 : P_hi.card = 0 := by rw [hd0] at hcard_hi; omega
        have he0 : H.edgeFinset.card = 0 := by
          rw [← sum_backDeg_eq_edges H]
          exact Finset.sum_eq_zero fun l _ => Nat.eq_zero_of_le_zero (hd0 ▸ hd l)
        simp [hd0, hP0, he0]
      · have hcast_z : (2 * P_hi.card : ℤ) ≤ ((d : ℤ) - 1) * ((H.edgeFinset.card - prevEdges H i : ℕ) : ℤ) := by
          have : (2 * P_hi.card : ℤ) ≤ ((d - 1 : ℕ) : ℤ) * ((H.edgeFinset.card - prevEdges H i : ℕ) : ℤ) := by exact_mod_cast hcard_hi
          rwa [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at this
        have hcast_q : ((2 * P_hi.card : ℤ) : ℚ) ≤ (((d : ℤ) - 1) * ((H.edgeFinset.card - prevEdges H i : ℕ) : ℤ) : ℚ) := by
          exact_mod_cast hcast_z
        push_cast at hcast_q; exact hcast_q
    calc 2 * ∑ p ∈ P_hi, g p.2.val
        ≤ (2 * P_hi.card : ℚ) * g (i - 1) := by linarith
      _ ≤ ((d - 1 : ℚ) * ((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ)) * g (i - 1) :=
          mul_le_mul_of_nonneg_right hq_hi (hg_nn (i - 1))
      _ = (d - 1 : ℚ) * (((H.edgeFinset.card - prevEdges H i : ℕ) : ℚ) * g (i - 1)) := by ring
  rw [hsum_P, hsplit]; linarith

/-! ### 2. Pure-`ℚ` Bin-Integral Cancellation Lemma -/

private lemma prevEdges_mono {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] :
    Monotone (prevEdges H) := by
  intro a b hab
  unfold prevEdges
  exact Finset.sum_le_sum_of_subset fun j hj =>
    mem_filter.mpr ⟨mem_univ _, lt_of_lt_of_le (mem_filter.mp hj).2 hab⟩

private lemma prevEdges_succ {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (j : Fin k) : prevEdges H (j.val + 1) = prevEdges H j.val + backDeg H j := by
  unfold prevEdges
  have hnot : j ∉ Finset.univ.filter (fun x : Fin k => x.val < j.val) := by simp
  have heq : Finset.univ.filter (fun x : Fin k => x.val < j.val + 1) =
      insert j (Finset.univ.filter (fun x : Fin k => x.val < j.val)) := by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  rw [heq, Finset.sum_insert hnot, add_comm]

private lemma prevEdges_le_edges {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj] (i : ℕ) :
    prevEdges H i ≤ H.edgeFinset.card := by
  rw [← sum_backDeg_eq_edges H]; unfold prevEdges
  exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Pure-`ℚ` bin-integral cancellation lemma (exact `K * x` subdivision, zero real integrals). -/
theorem bin_sum_cancel_le {k K : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hK : 1 ≤ K) (he : 1 ≤ H.edgeFinset.card)
    (Q : ℕ → ℚ) (hQ_pos : ∀ b, b < K → 0 < Q b)
    (hQ_anti : ∀ a b, a ≤ b → b < K → Q b ≤ Q a)
    {i : ℕ} (hx : prevEdges H i < H.edgeFinset.card) :
    let e := H.edgeFinset.card
    let x := prevEdges H i
    let bk := K * x / e
    ((e - x : ℕ) : ℚ) / Q bk +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e) ≤
    (e : ℚ) * ((∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) +
      ((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk)) := by
  intro e x bk
  have hbk_lt : bk < K := (Nat.div_lt_iff_lt_mul he).mpr (Nat.mul_lt_mul_of_pos_left hx hK)
  have hstep_mono : ∀ t1 t2, t1 ≤ t2 → t2 < e → (1 : ℚ) / Q (K * t1 / e) ≤ (1 : ℚ) / Q (K * t2 / e) := by
    intro t1 t2 h12 h2
    have hlt2 : K * t2 / e < K := (Nat.div_lt_iff_lt_mul he).mpr (Nat.mul_lt_mul_of_pos_left h2 hK)
    have hdiv : K * t1 / e ≤ K * t2 / e := Nat.div_le_div_right (Nat.mul_le_mul_left K h12)
    exact one_div_le_one_div_of_le (hQ_pos _ hlt2) (hQ_anti _ _ hdiv hlt2)
  -- Step 1: bound sum over j < i by ∑ t ∈ range x, 1 / Q (K * t / e)
  have hsum_range : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
      (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e) ≤
      ∑ t ∈ Finset.range x, (1 : ℚ) / Q (K * t / e) := by
    have hterm : ∀ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e) ≤
        ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), (1 : ℚ) / Q (K * t / e) := by
      intro j hj
      have hjlt : j.val + 1 ≤ i := (mem_filter.mp hj).2
      have he_j : prevEdges H (j.val + 1) ≤ x := prevEdges_mono H hjlt
      calc (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e)
          = ∑ _t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), (1 : ℚ) / Q (K * prevEdges H j.val / e) := by
            simp [prevEdges_succ H j, div_eq_mul_inv]
        _ ≤ ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), (1 : ℚ) / Q (K * t / e) :=
            Finset.sum_le_sum fun t ht => hstep_mono _ _ (mem_Ico.mp ht).1 (lt_of_lt_of_le (mem_Ico.mp ht).2 (he_j.trans hx.le))
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsub : ∀ n : ℕ, n ≤ i →
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < n),
          ∑ t ∈ Finset.Ico (prevEdges H j.val) (prevEdges H (j.val + 1)), (1 : ℚ) / Q (K * t / e) =
        ∑ t ∈ Finset.range (prevEdges H n), (1 : ℚ) / Q (K * t / e) := by
      intro n hn
      induction n with
      | zero => simp [prevEdges]
      | succ n ih =>
        have ih' := ih (by omega)
        by_cases hnk : n < k
        · let vn : Fin k := ⟨n, hnk⟩
          have hnot : vn ∉ Finset.univ.filter (fun j : Fin k => j.val < n) := by simp [vn]
          have heq : Finset.univ.filter (fun j : Fin k => j.val < n + 1) =
              insert vn (Finset.univ.filter (fun j : Fin k => j.val < n)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vn]; omega
          rw [heq, Finset.sum_insert hnot, ih', add_comm]
          have hico := Finset.sum_range_add_sum_Ico (fun t => (1 : ℚ) / Q (K * t / e))
            (prevEdges_mono H (Nat.le_succ n))
          simpa [vn] using hico
        · have hno : Finset.univ.filter (fun j : Fin k => j.val < n + 1) =
              Finset.univ.filter (fun j : Fin k => j.val < n) := by
            ext j; simp only [mem_filter, mem_univ, true_and]; have := j.isLt; omega
          have hp : prevEdges H (n + 1) = prevEdges H n := by unfold prevEdges; rw [hno]
          rw [hno, hp, ih']
    exact le_of_eq (hsub i le_rfl)
  -- Step 2: subdivide each t into K copies s ∈ range (K * x)
  have hsubdiv : (K : ℚ) * ∑ t ∈ Finset.range x, (1 : ℚ) / Q (K * t / e) ≤
      ∑ s ∈ Finset.range (K * x), (1 : ℚ) / Q (s / e) := by
    have hsplit_s : ∑ s ∈ Finset.range (K * x), (1 : ℚ) / Q (s / e) =
        ∑ t ∈ Finset.range x, ∑ r ∈ Finset.range K, (1 : ℚ) / Q ((K * t + r) / e) := by
      have hind : ∀ m : ℕ, ∑ s ∈ Finset.range (K * m), (1 : ℚ) / Q (s / e) =
          ∑ t ∈ Finset.range m, ∑ r ∈ Finset.range K, (1 : ℚ) / Q ((K * t + r) / e) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          rw [show K * (m + 1) = K * m + K by ring, Finset.sum_range_add, ih, Finset.sum_range_succ]
      exact hind x
    rw [hsplit_s, Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht => ?_
    have htl : t < x := mem_range.mp ht
    calc (K : ℚ) * ((1 : ℚ) / Q (K * t / e))
        = ∑ _r ∈ Finset.range K, (1 : ℚ) / Q (K * t / e) := by simp
      _ ≤ ∑ r ∈ Finset.range K, (1 : ℚ) / Q ((K * t + r) / e) :=
          Finset.sum_le_sum fun r hr => by
            have hlt : (K * t + r) / e < K := (Nat.div_lt_iff_lt_mul he).mpr (by
              have : K * t + r < K * (t + 1) := by have := mem_range.mp hr; nlinarith
              exact lt_of_lt_of_le this (Nat.mul_le_mul_left K (by omega)))
            exact one_div_le_one_div_of_le (hQ_pos _ hlt)
              (hQ_anti _ _ (Nat.div_le_div_right (Nat.le_add_right _ _)) hlt)
  -- Step 3: group range (K * x) into bk full blocks of size e plus remainder (K * x - bk * e)
  have hblocks : ∑ s ∈ Finset.range (K * x), (1 : ℚ) / Q (s / e) =
      (e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / Q b + ((K * x - bk * e : ℕ) : ℚ) / Q bk := by
    have hle_kx : bk * e ≤ K * x := by
      have := Nat.div_mul_le_self (K * x) e; simpa [bk] using this
    have hrem : K * x - bk * e < e := by
      have hdm : e * bk + (K * x) % e = K * x := Nat.div_add_mod (K * x) e
      have hsub_eq : K * x - bk * e = (K * x) % e := by
        have : bk * e = e * bk := Nat.mul_comm _ _
        omega
      rw [hsub_eq]; exact Nat.mod_lt (K * x) he
    have heq_kx : K * x = bk * e + (K * x - bk * e) := by omega
    conv_lhs => rw [heq_kx]
    rw [Finset.sum_range_add]
    have hfull : ∀ m : ℕ, ∑ s ∈ Finset.range (m * e), (1 : ℚ) / Q (s / e) =
        (e : ℚ) * ∑ b ∈ Finset.range m, (1 : ℚ) / Q b := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
        congr 1
        calc ∑ r ∈ Finset.range e, (1 : ℚ) / Q ((m * e + r) / e)
            = ∑ _r ∈ Finset.range e, (1 : ℚ) / Q m :=
              Finset.sum_congr rfl fun r hr => by
                congr 2
                have hdm : (m * e + r) / e = m := by
                  rw [Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt (mem_range.mp hr), add_zero]
                rw [hdm]
          _ = (e : ℚ) * ((1 : ℚ) / Q m) := by simp
    have htail : ∑ r ∈ Finset.range (K * x - bk * e), (1 : ℚ) / Q ((bk * e + r) / e) =
        ((K * x - bk * e : ℕ) : ℚ) / Q bk := by
      calc _ = ∑ _r ∈ Finset.range (K * x - bk * e), (1 : ℚ) / Q bk :=
            Finset.sum_congr rfl fun r hr => by
              congr 2
              rw [Nat.mul_comm, Nat.mul_add_div he, Nat.div_eq_of_lt (lt_trans (mem_range.mp hr) hrem), add_zero]
        _ = ((K * x - bk * e : ℕ) : ℚ) / Q bk := by simp [div_eq_mul_inv]
    rw [hfull bk, htail]
  have hK_pos : (0 : ℚ) < (K : ℚ) := by exact_mod_cast (by omega : 0 < K)
  have hQbk_pos : 0 < Q bk := hQ_pos bk hbk_lt
  have hcancel : (K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk) + ((K * x - bk * e : ℕ) : ℚ) / Q bk =
      (e : ℚ) * ((K - bk : ℕ) : ℚ) / Q bk := by
    have hle1 : x ≤ e := hx.le
    have hle2 : bk * e ≤ K * x := by have := Nat.div_mul_le_self (K * x) e; simpa [bk] using this
    have hle3 : bk ≤ K := hbk_lt.le
    have hnat : K * (e - x) + (K * x - bk * e) = e * (K - bk) := by
      zify [hle1, hle2, hle3]; ring
    have hq : (K : ℚ) * ((e - x : ℕ) : ℚ) + ((K * x - bk * e : ℕ) : ℚ) = (e : ℚ) * ((K - bk : ℕ) : ℚ) := by
      exact_mod_cast hnat
    calc _ = ((K : ℚ) * ((e - x : ℕ) : ℚ) + ((K * x - bk * e : ℕ) : ℚ)) / Q bk := by ring
      _ = (e : ℚ) * ((K - bk : ℕ) : ℚ) / Q bk := by rw [hq]
  have hmul : (K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk +
      ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e)) ≤
      (K : ℚ) * ((e : ℚ) * ((∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) +
        ((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk))) := by
    have h1 := (mul_le_mul_of_nonneg_left hsum_range hK_pos.le).trans (hsubdiv.trans_eq hblocks)
    have hsum_eq : (K : ℚ) * ((e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) =
        (e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / Q b := by
      rw [← mul_assoc, mul_comm (K : ℚ) (e : ℚ), mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun b hb => ?_
      have hbK : b < K := lt_trans (mem_range.mp hb) hbk_lt
      have hQb : Q b ≠ 0 := (hQ_pos b hbK).ne'
      field_simp [hK_pos.ne', hQb]
    have htail_eq : (K : ℚ) * ((e : ℚ) * (((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk))) =
        (e : ℚ) * ((K - bk : ℕ) : ℚ) / Q bk := by field_simp [hK_pos.ne', hQbk_pos.ne']
    let Ssum := ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
        (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e)
    have hstep_rng : (K : ℚ) * Ssum ≤
        (e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / Q b + ((K * x - bk * e : ℕ) : ℚ) / Q bk :=
      (mul_le_mul_of_nonneg_left hsum_range hK_pos.le).trans (hsubdiv.trans_eq hblocks)
    have hL1 : (K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk + Ssum) =
        (K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk) + (K : ℚ) * Ssum := mul_add _ _ _
    have hL2 : (K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk) +
          ((e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / Q b + ((K * x - bk * e : ℕ) : ℚ) / Q bk) =
        (e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / Q b +
          ((K : ℚ) * (((e - x : ℕ) : ℚ) / Q bk) + ((K * x - bk * e : ℕ) : ℚ) / Q bk) := by ring
    have hL3 : (K : ℚ) * ((e : ℚ) * ((∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) +
          ((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk))) =
        (K : ℚ) * ((e : ℚ) * ∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) +
        (K : ℚ) * ((e : ℚ) * (((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk))) := by ring
    rw [hL1, hL3, hsum_eq, htail_eq, ← hcancel]
    linarith only [hstep_rng]
  exact le_of_mul_le_mul_left hmul hK_pos

/-! ### 3. General Zero-Exception (`t ≥ 1`) Non-Uniform Potential Embedding -/

private lemma sum_dedup_lt_succ {k : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (i : ℕ) (hi : i < k) (f : Fin k → Fin k → ℚ) :
    (∑ a : Fin k, ∑ b : Fin k,
      if a.val < b.val ∧ b.val < i + 1 ∧ hasCommonFuture H a b then f a b else 0) =
    (∑ a : Fin k, ∑ b : Fin k,
      if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b then f a b else 0) +
    (∑ a : Fin k, if a.val < i ∧ hasCommonFuture H a ⟨i, hi⟩ then f a ⟨i, hi⟩ else 0) := by
  let vi : Fin k := ⟨i, hi⟩
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 := Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i + 1 ∧ hasCommonFuture H a b then f a b else 0)
    (Finset.mem_univ vi)
  have h2 := Finset.add_sum_erase Finset.univ
    (fun b : Fin k => if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b then f a b else 0)
    (Finset.mem_univ vi)
  rw [← h1, ← h2]
  have hvi0 : (if a.val < vi.val ∧ vi.val < i ∧ hasCommonFuture H a vi then f a vi else 0) = 0 := by simp [vi]
  have hrest : ∑ b ∈ Finset.univ.erase vi,
        (if a.val < b.val ∧ b.val < i + 1 ∧ hasCommonFuture H a b then f a b else 0) =
      ∑ b ∈ Finset.univ.erase vi,
        (if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b then f a b else 0) :=
    Finset.sum_congr rfl fun b hb => by
      have hne : b.val ≠ i := fun h => (mem_erase.mp hb).1 (Fin.ext h)
      have hiff : (a.val < b.val ∧ b.val < i + 1 ∧ hasCommonFuture H a b) ↔
          (a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b) := by
        constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by omega, h3⟩
      simp only [hiff]
  rw [hvi0, hrest]; simp [vi]; ring

/-- **General Zero-Exception (`t ≥ 1`) Non-Uniform Potential Embedding Theorem.**
Skips the `t=1`/`slope` check for completely isolated vertices (`backDeg = 0 ∧ dedupBackDeg = 0`),
requiring only `k ≤ n` for them. -/
theorem hasRainbow_of_nonuniform_potential {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hkn : k ≤ n) (q : Fin k → ℚ) (hq_pos : ∀ i : Fin k, 0 < q i)
    (ht1 : ∀ i : Fin k, backDeg H i ≠ 0 ∨ dedupBackDeg H i ≠ 0 →
      q i * (m + 1 : ℚ) + (i.val : ℚ) + (backDeg H i * prevEdges H i.val : ℚ) ≤ (m + 1 : ℚ))
    (hslope : ∀ i : Fin k, backDeg H i ≠ 0 ∨ dedupBackDeg H i ≠ 0 →
      q i * (m : ℚ) + (backDeg H i * prevEdges H i.val : ℚ) +
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / q j ≤ (m : ℚ)) :
    HasRainbow c H := by
  have hind : ∀ i ≤ k, ∃ φ : Fin k → Fin n,
      (∀ a b : Fin k, a.val < i → b.val < i → φ a = φ b → a = b) ∧
      (∀ a1 b1 a2 b2 : Fin k, a1.val < i → b1.val < i → a2.val < i → b2.val < i →
        H.Adj a1 b1 → H.Adj a2 b2 → c.color (φ a1) (φ b1) = c.color (φ a2) (φ b2) →
        s(a1, b1) = s(a2, b2)) ∧
      ((∑ a : Fin k, ∑ b : Fin k,
          if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
          then (Erdos811.Slack.same c (φ a) (φ b) : ℚ) else 0) ≤
        (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i),
          (dedupBackDeg H j : ℚ) / q j) := by
    intro i hi
    induction i with
    | zero =>
      have hn_pos : 0 < n := by omega
      exact ⟨fun _ => ⟨0, hn_pos⟩,
        fun _ _ ha => by omega, fun _ _ _ _ ha => by omega, by simp⟩
    | succ i ih =>
      rcases ih (by omega) with ⟨φ, hinj, hrain, hpot⟩
      have hi_lt : i < k := by omega
      let vi : Fin k := ⟨i, hi_lt⟩
      let prevV : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i)
      let usedV : Finset (Fin n) := prevV.image φ
      let prevE : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k => p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 p.2)
      let usedCols : Finset (Fin m) := prevE.image (fun p => c.color (φ p.1) (φ p.2))
      let bn : Finset (Fin k) := Finset.univ.filter (fun a : Fin k => a.val < i ∧ H.Adj a vi)
      let badUsed : Finset (Fin n) := bn.biUnion (fun a => usedCols.biUnion (fun col => c.colorNeighbors (φ a) col))
      let collPairs : Finset (Fin k × Fin k) :=
        Finset.univ.filter (fun p : Fin k × Fin k =>
          p.1.val < p.2.val ∧ p.2.val < i ∧ H.Adj p.1 vi ∧ H.Adj p.2 vi)
      let badColl : Finset (Fin n) :=
        collPairs.biUnion (fun p =>
          Finset.univ.filter (fun x => x ≠ φ p.1 ∧ x ≠ φ p.2 ∧ c.color (φ p.1) x = c.color (φ p.2) x))
      let good : Finset (Fin n) := ((Finset.univ \ usedV) \ badUsed) \ badColl
      have hcard_usedV : usedV.card ≤ i := by
        calc usedV.card ≤ prevV.card := Finset.card_image_le
          _ = i := by
              have hbij : prevV.card = (Finset.range i).card :=
                Finset.card_bij (fun a _ => a.val)
                  (fun a ha => mem_range.mpr (mem_filter.mp ha).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun r hr => ⟨⟨r, lt_trans (mem_range.mp hr) hi_lt⟩,
                    mem_filter.mpr ⟨mem_univ _, mem_range.mp hr⟩, rfl⟩)
              rw [hbij, Finset.card_range]
      have hcard_prevE : prevE.card ≤ prevEdges H i := by
        unfold prevEdges backDeg
        have hpart : prevE = prevV.biUnion (fun j =>
            (Finset.univ.filter (fun a : Fin k => a.val < j.val ∧ H.Adj a j)).image (·, j)) := by
          ext ⟨a, b⟩
          simp only [prevE, prevV, mem_filter, mem_univ, true_and, mem_biUnion, mem_image, Prod.mk.injEq]
          exact ⟨fun h => ⟨b, h.2.1, a, ⟨h.1, h.2.2⟩, rfl, rfl⟩,
            fun ⟨j, hj, a', ⟨ha', hadj⟩, h1, h2⟩ => by subst h1; subst h2; exact ⟨ha', hj, hadj⟩⟩
        refine le_of_eq ?_
        rw [hpart, Finset.card_biUnion]
        · exact Finset.sum_congr rfl fun j _ =>
            Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)
        · intro j1 _ j2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
          intro ⟨x, y⟩ h1 h2
          rcases mem_image.mp h1 with ⟨_, _, e1⟩; rcases mem_image.mp h2 with ⟨_, _, e2⟩
          exact hne ((Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm)
      have hcard_badUsed : badUsed.card ≤ backDeg H vi * prevEdges H i * t := by
        calc badUsed.card
            ≤ ∑ a ∈ bn, (usedCols.biUnion (fun col => c.colorNeighbors (φ a) col)).card := Finset.card_biUnion_le
          _ ≤ ∑ a ∈ bn, ∑ col ∈ usedCols, (c.colorNeighbors (φ a) col).card :=
              Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
          _ = bn.card * (usedCols.card * t) := by
              simp [BalancedColoring.card_colorNeighbors, Finset.sum_const, smul_eq_mul]
          _ = backDeg H vi * usedCols.card * t := by rw [← mul_assoc]; rfl
          _ ≤ backDeg H vi * prevEdges H i * t :=
              Nat.mul_le_mul_right t (Nat.mul_le_mul_left _ (Finset.card_image_le.trans hcard_prevE))
      have hcard_badColl_q : (badColl.card : ℚ) ≤
          ∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
            then (Erdos811.Slack.same c (φ a) (φ b) : ℚ) else 0 := by
        have hnat : badColl.card ≤ ∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
            then Erdos811.Slack.same c (φ a) (φ b) else 0 := by
          calc badColl.card
              ≤ ∑ p ∈ collPairs, Erdos811.Slack.same c (φ p.1) (φ p.2) :=
                Finset.card_biUnion_le
            _ = ∑ a : Fin k, ∑ b : Fin k,
                  if a.val < b.val ∧ b.val < i ∧ H.Adj a vi ∧ H.Adj b vi
                  then Erdos811.Slack.same c (φ a) (φ b) else 0 := by
                rw [Finset.sum_filter, Fintype.sum_prod_type]
            _ ≤ _ := Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
                split_ifs with h1 h2
                · exact le_rfl
                · exfalso; exact h2 ⟨h1.1, h1.2.1, ⟨vi, Nat.max_lt.mpr ⟨lt_trans h1.1 h1.2.1, h1.2.1⟩, h1.2.2.1, h1.2.2.2⟩⟩
                · exact Nat.zero_le _
                · exact le_rfl
        exact_mod_cast hnat
      have hgood_lb : n ≤ good.card + usedV.card + badUsed.card + badColl.card := by
        have h1 : n ≤ (Finset.univ \ usedV).card + usedV.card := by
          have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ usedV)
          rw [Finset.card_univ, Fintype.card_fin] at this; omega
        have h2 : (Finset.univ \ usedV).card ≤ ((Finset.univ \ usedV) \ badUsed).card + badUsed.card :=
          (Finset.card_le_card fun x hx => by
            by_cases hb : x ∈ badUsed
            · exact mem_union_right _ hb
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (Finset.card_union_le _ _)
        have h3 : ((Finset.univ \ usedV) \ badUsed).card ≤ good.card + badColl.card :=
          (Finset.card_le_card fun x hx => by
            by_cases hb : x ∈ badColl
            · exact mem_union_right _ hb
            · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hb⟩)).trans (Finset.card_union_le _ _)
        omega
      -- Helper to close the step given any x ∈ good
      have hfinish : ∀ x ∈ good,
          (∀ a b : Fin k, a.val < i + 1 → b.val < i + 1 → Function.update φ vi x a = Function.update φ vi x b → a = b) ∧
          (∀ a1 b1 a2 b2 : Fin k, a1.val < i + 1 → b1.val < i + 1 → a2.val < i + 1 → b2.val < i + 1 →
            H.Adj a1 b1 → H.Adj a2 b2 →
            c.color (Function.update φ vi x a1) (Function.update φ vi x b1) =
              c.color (Function.update φ vi x a2) (Function.update φ vi x b2) →
            s(a1, b1) = s(a2, b2)) := by
        intro x hxgood
        have hx_not_usedV : x ∉ usedV := (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hxgood).1).1).2
        have hx_not_badUsed : x ∉ badUsed := (mem_sdiff.mp (mem_sdiff.mp hxgood).1).2
        have hx_not_badColl : x ∉ badColl := (mem_sdiff.mp hxgood).2
        have hx_ne : ∀ a : Fin k, a.val < i → x ≠ φ a := fun a ha heq =>
          hx_not_usedV (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, heq.symm⟩)
        let φ' : Fin k → Fin n := Function.update φ vi x
        have hφ'_old : ∀ a : Fin k, a.val < i → φ' a = φ a := fun a ha =>
          Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ
        have hφ'_vi : φ' vi = x := Function.update_self vi x φ
        refine ⟨?_, ?_⟩
        · intro a b ha hb heq
          change φ' a = φ' b at heq
          by_cases ha' : a.val < i <;> by_cases hb' : b.val < i
          · rw [hφ'_old a ha', hφ'_old b hb'] at heq; exact hinj a b ha' hb' heq
          · have hbi : b = vi := Fin.ext (by dsimp [vi]; omega)
            rw [hφ'_old a ha', hbi, hφ'_vi] at heq; exact absurd heq.symm (hx_ne a ha')
          · have hai : a = vi := Fin.ext (by dsimp [vi]; omega)
            rw [hai, hφ'_vi, hφ'_old b hb'] at heq; exact absurd heq (hx_ne b hb')
          · exact Fin.ext (by omega)
        · have hnot_used_new : ∀ a : Fin k, a.val < i → H.Adj a vi →
              ∀ p ∈ prevE, c.color (φ a) x ≠ c.color (φ p.1) (φ p.2) := by
            intro a ha hadj p hp heq; apply hx_not_badUsed
            refine mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha, hadj⟩,
              mem_biUnion.mpr ⟨c.color (φ p.1) (φ p.2), mem_image.mpr ⟨p, hp, rfl⟩, ?_⟩⟩
            exact (BalancedColoring.mem_colorNeighbors (c := c) (u := φ a) (v := x) (col := c.color (φ p.1) (φ p.2))).mpr ⟨hx_ne a ha, heq⟩
          have hdist_new : ∀ a b : Fin k, a.val < i → b.val < i →
              H.Adj a vi → H.Adj b vi → c.color (φ a) x = c.color (φ b) x → a = b := by
            intro a b ha hb hadja hadjb heq
            by_contra hne
            have hlt_or : a.val < b.val ∨ b.val < a.val := by
              rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h <;> [left; right] <;> exact h
            rcases hlt_or with hlt | hlt
            · exact hx_not_badColl (mem_biUnion.mpr ⟨(a, b),
                mem_filter.mpr ⟨mem_univ _, hlt, hb, hadja, hadjb⟩,
                mem_filter.mpr ⟨mem_univ _, hx_ne a ha, hx_ne b hb, heq⟩⟩)
            · exact hx_not_badColl (mem_biUnion.mpr ⟨(b, a),
                mem_filter.mpr ⟨mem_univ _, hlt, ha, hadjb, hadja⟩,
                mem_filter.mpr ⟨mem_univ _, hx_ne b hb, hx_ne a ha, heq.symm⟩⟩)
          intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hadj1 hadj2 hcol
          have hnorm : ∀ u w : Fin k, u.val < i + 1 → w.val < i + 1 → H.Adj u w →
              (u.val < i ∧ w.val < i ∧ c.color (φ' u) (φ' w) = c.color (φ u) (φ w)) ∨
              (∃ a : Fin k, a.val < i ∧ H.Adj a vi ∧ s(u, w) = s(a, vi) ∧
                c.color (φ' u) (φ' w) = c.color (φ a) x) := by
            intro u w hu hw hadj
            by_cases hu' : u.val < i <;> by_cases hw' : w.val < i
            · left; exact ⟨hu', hw', by rw [hφ'_old u hu', hφ'_old w hw']⟩
            · right; have hwi : w = vi := Fin.ext (by dsimp [vi]; omega)
              refine ⟨u, hu', hwi ▸ hadj, by rw [hwi], by rw [hφ'_old u hu', hwi, hφ'_vi]⟩
            · right; have hui : u = vi := Fin.ext (by dsimp [vi]; omega)
              refine ⟨w, hw', (hui ▸ hadj).symm, by rw [hui, Sym2.eq_swap],
                by rw [hui, hφ'_vi, hφ'_old w hw', c.symm]⟩
            · exfalso; exact H.ne_of_adj hadj (Fin.ext (by omega))
          have hmem_prev : ∀ u w : Fin k, u.val < i → w.val < i → H.Adj u w →
              ∃ p ∈ prevE, c.color (φ u) (φ w) = c.color (φ p.1) (φ p.2) := by
            intro u w hu hw hadj
            rcases lt_or_gt_of_ne (fun h => H.ne_of_adj hadj (Fin.ext h)) with hlt | hlt
            · exact ⟨(u, w), mem_filter.mpr ⟨mem_univ _, hlt, hw, hadj⟩, rfl⟩
            · exact ⟨(w, u), mem_filter.mpr ⟨mem_univ _, hlt, hu, hadj.symm⟩, c.symm _ _⟩
          rcases hnorm a1 b1 ha1 hb1 hadj1 with ⟨hu1, hw1, hc1⟩ | ⟨a, ha, hadja, hs1, hc1⟩
          · rcases hnorm a2 b2 ha2 hb2 hadj2 with ⟨hu2, hw2, hc2⟩ | ⟨b, hb, hadjb, _, hc2⟩
            · rw [hc1, hc2] at hcol; exact hrain a1 b1 a2 b2 hu1 hw1 hu2 hw2 hadj1 hadj2 hcol
            · exfalso; rw [hc1, hc2] at hcol
              rcases hmem_prev a1 b1 hu1 hw1 hadj1 with ⟨p, hp, hpe⟩
              exact hnot_used_new b hb hadjb p hp (hcol.symm.trans hpe)
          · rcases hnorm a2 b2 ha2 hb2 hadj2 with ⟨hu2, hw2, hc2⟩ | ⟨b, hb, hadjb, hs2, hc2⟩
            · exfalso; rw [hc1, hc2] at hcol
              rcases hmem_prev a2 b2 hu2 hw2 hadj2 with ⟨p, hp, hpe⟩
              exact hnot_used_new a ha hadja p hp (hcol.trans hpe)
            · rw [hc1, hc2] at hcol; rw [hs1, hs2, hdist_new a b ha hb hadja hadjb hcol]
      -- Case split on whether vi is completely isolated (backDeg = 0 ∧ dedupBackDeg = 0)
      by_cases hiso : backDeg H vi = 0 ∧ dedupBackDeg H vi = 0
      · have hbu0 : badUsed.card = 0 := by rw [hiso.1] at hcard_badUsed; omega
        have hbc0 : badColl.card = 0 := by
          have : collPairs = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
            rcases (mem_filter.mp hp).2 with ⟨_, _, h1, _⟩
            have : 0 < backDeg H vi := Finset.card_pos.mpr ⟨p.1, mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2.1, h1⟩⟩
            omega
          simp [badColl, this]
        have hgood_ne : good.Nonempty := Finset.card_pos.mp (by omega)
        rcases hgood_ne with ⟨x, hxgood⟩
        refine ⟨Function.update φ vi x, (hfinish x hxgood).1, (hfinish x hxgood).2, ?_⟩
        have hzero : ∑ a : Fin k, (if a.val < i ∧ hasCommonFuture H a vi then
            (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x vi) : ℚ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun a _ => ?_
          split_ifs with ha
          · exfalso
            have : 0 < dedupBackDeg H vi := Finset.card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha.1, ha.2⟩⟩
            omega
          · rfl
        have hold : ∀ a b : Fin k, a.val < b.val → b.val < i →
            Function.update φ vi x a = φ a ∧ Function.update φ vi x b = φ b := fun a b hab hbi =>
          ⟨Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
           Function.update_of_ne (fun h : b = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ⟩
        rw [sum_dedup_lt_succ H i hi_lt (fun a b => (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x b) : ℚ))]
        have h1 : (∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
            then (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x b) : ℚ) else 0) =
            (∑ a : Fin k, ∑ b : Fin k,
              if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
              then (Erdos811.Slack.same c (φ a) (φ b) : ℚ) else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            split_ifs with h
            · rw [(hold a b h.1 h.2.1).1, (hold a b h.1 h.2.1).2]
            · rfl
        have hsum_j : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i + 1), (dedupBackDeg H j : ℚ) / q j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (dedupBackDeg H j : ℚ) / q j := by
          have hnot : vi ∉ Finset.univ.filter (fun j : Fin k => j.val < i) := by simp [vi]
          have heq : Finset.univ.filter (fun j : Fin k => j.val < i + 1) =
              insert vi (Finset.univ.filter (fun j : Fin k => j.val < i)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vi]; omega
          rw [heq, Finset.sum_insert hnot, hiso.2]; simp
        change _ + ∑ a : Fin k, (if a.val < i ∧ hasCommonFuture H a vi then _ else 0) ≤ _
        rw [h1, hzero, add_zero, hsum_j]; exact hpot
      · -- Non-isolated vertex: use q vi * n ≤ |good| via exact linear combination in u = t - 1
        have hact : backDeg H vi ≠ 0 ∨ dedupBackDeg H vi ≠ 0 := by tauto
        have hgood_q : q vi * (n : ℚ) ≤ (good.card : ℚ) := by
          have hlb_q : (n : ℚ) ≤ (good.card : ℚ) + (i : ℚ) + (backDeg H vi * prevEdges H i : ℚ) * (t : ℚ) + (badColl.card : ℚ) := by
            have : n ≤ good.card + i + backDeg H vi * prevEdges H i * t + badColl.card := by omega
            exact_mod_cast this
          have h1 := ht1 vi hact
          have h2 := hslope vi hact
          have hu_nn : (0 : ℚ) ≤ (t : ℚ) - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (t : ℤ) - 1)
          have hlin : q vi * (n : ℚ) + (i : ℚ) + (backDeg H vi * prevEdges H i : ℚ) * (t : ℚ) +
              (t - 1 : ℚ) * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (dedupBackDeg H j : ℚ) / q j ≤ (n : ℚ) := by
            have hn_q : (n : ℚ) = (m : ℚ) * (t : ℚ) + 1 := by exact_mod_cast hn
            rw [hn_q]; nlinarith
          have hbc_q := hcard_badColl_q.trans hpot
          linarith
        have hq_pos_n : (0 : ℚ) < q vi * (n : ℚ) := mul_pos (hq_pos vi) (by exact_mod_cast (by omega : 0 < n))
        have hgood_ne : good.Nonempty := Finset.card_pos.mp (by
          have : (0 : ℚ) < (good.card : ℚ) := lt_of_lt_of_le hq_pos_n hgood_q
          exact_mod_cast this)
        let potAdd : Fin n → ℕ := fun x =>
          ∑ a : Fin k, if a.val < i ∧ hasCommonFuture H a vi then Erdos811.Slack.same c (φ a) x else 0
        have hsum_potAdd : ∑ x ∈ good, potAdd x ≤ m * t * (t - 1) * dedupBackDeg H vi := by
          change ∑ x ∈ good, ∑ a : Fin k, (if a.val < i ∧ hasCommonFuture H a vi then Erdos811.Slack.same c (φ a) x else 0) ≤ _
          rw [Finset.sum_comm]
          have hd_eq : dedupBackDeg H vi = (Finset.univ.filter (fun a : Fin k => a.val < i ∧ hasCommonFuture H a vi)).card := rfl
          calc _ = ∑ a ∈ Finset.univ.filter (fun a : Fin k => a.val < i ∧ hasCommonFuture H a vi),
                  ∑ x ∈ good, Erdos811.Slack.same c (φ a) x := by
                rw [Finset.sum_filter]
                exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
            _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : Fin k => a.val < i ∧ hasCommonFuture H a vi),
                  (m * t * (t - 1)) :=
                Finset.sum_le_sum fun a ha => by
                  have hsub : good ⊆ Finset.univ.erase (φ a) := fun x hx =>
                    mem_erase.mpr ⟨fun heq =>
                      (mem_sdiff.mp (mem_sdiff.mp (mem_sdiff.mp hx).1).1).2
                        (mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.1⟩, heq.symm⟩),
                      mem_univ x⟩
                  exact (Finset.sum_le_sum_of_subset hsub).trans_eq (sum_same_ne_eq c hn (φ a))
            _ = m * t * (t - 1) * dedupBackDeg H vi := by simp [hd_eq, mul_comm]
        rcases Finset.exists_min_image good potAdd hgood_ne with ⟨x, hxgood, hxmin⟩
        have hx_avg : (good.card : ℚ) * (potAdd x : ℚ) ≤ (m * t * (t - 1) * dedupBackDeg H vi : ℚ) := by
          have : good.card * potAdd x ≤ m * t * (t - 1) * dedupBackDeg H vi :=
            (calc good.card * potAdd x = ∑ _y ∈ good, potAdd x := by simp [mul_comm]
              _ ≤ ∑ y ∈ good, potAdd y := Finset.sum_le_sum fun y hy => hxmin y hy).trans hsum_potAdd
          exact_mod_cast this
        have hmt_le_n : (m : ℚ) * (t : ℚ) ≤ (n : ℚ) := by
          have : m * t ≤ n := by omega
          exact_mod_cast this
        have hadd_le : (potAdd x : ℚ) ≤ (t - 1 : ℚ) * ((dedupBackDeg H vi : ℚ) / q vi) := by
          have hmul1 : q vi * (n : ℚ) * (potAdd x : ℚ) ≤ (n : ℚ) * ((t - 1 : ℚ) * (dedupBackDeg H vi : ℚ)) := by
            have ht1_q : ((t - 1 : ℕ) : ℚ) = (t : ℚ) - 1 := by exact_mod_cast (by omega : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1)
            have ht1_nn : (0 : ℚ) ≤ (t : ℚ) - 1 := by linarith [ht1_q, (Nat.cast_nonneg (t - 1) : (0 : ℚ) ≤ ((t - 1 : ℕ) : ℚ))]
            calc q vi * (n : ℚ) * (potAdd x : ℚ)
                ≤ (good.card : ℚ) * (potAdd x : ℚ) := mul_le_mul_of_nonneg_right hgood_q (Nat.cast_nonneg _)
              _ ≤ (m : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * (dedupBackDeg H vi : ℚ) := by
                  have h_cast : ((m * t * (t - 1) * dedupBackDeg H vi : ℕ) : ℚ) =
                      (m : ℚ) * (t : ℚ) * ((t : ℚ) - 1) * (dedupBackDeg H vi : ℚ) := by
                    push_cast; rw [ht1_q]
                  linarith only [hx_avg, h_cast]
              _ ≤ (n : ℚ) * ((t : ℚ) - 1) * (dedupBackDeg H vi : ℚ) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmt_le_n ht1_nn) (Nat.cast_nonneg _)
              _ = _ := by ring
          have hn_pos_q : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : 0 < n)
          have hq_le : q vi * (potAdd x : ℚ) ≤ (t - 1 : ℚ) * (dedupBackDeg H vi : ℚ) := by nlinarith
          have hqv := hq_pos vi
          calc (potAdd x : ℚ) = (q vi * (potAdd x : ℚ)) / q vi := by field_simp [hqv.ne']
            _ ≤ ((t - 1 : ℚ) * (dedupBackDeg H vi : ℚ)) / q vi := div_le_div_of_nonneg_right hq_le hqv.le
            _ = (t - 1 : ℚ) * ((dedupBackDeg H vi : ℚ) / q vi) := by ring
        refine ⟨Function.update φ vi x, (hfinish x hxgood).1, (hfinish x hxgood).2, ?_⟩
        rw [sum_dedup_lt_succ H i hi_lt (fun a b => (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x b) : ℚ))]
        have hold : ∀ a b : Fin k, a.val < b.val → b.val < i →
            Function.update φ vi x a = φ a ∧ Function.update φ vi x b = φ b := fun a b hab hbi =>
          ⟨Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
           Function.update_of_ne (fun h : b = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ⟩
        have h1 : (∑ a : Fin k, ∑ b : Fin k,
            if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
            then (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x b) : ℚ) else 0) =
            (∑ a : Fin k, ∑ b : Fin k,
              if a.val < b.val ∧ b.val < i ∧ hasCommonFuture H a b
              then (Erdos811.Slack.same c (φ a) (φ b) : ℚ) else 0) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by
            split_ifs with h
            · rw [(hold a b h.1 h.2.1).1, (hold a b h.1 h.2.1).2]
            · rfl
        have h2 : ∑ a : Fin k, (if a.val < i ∧ hasCommonFuture H a vi
            then (Erdos811.Slack.same c (Function.update φ vi x a) (Function.update φ vi x vi) : ℚ) else 0) =
            (potAdd x : ℚ) := by
          unfold potAdd; push_cast
          refine Finset.sum_congr rfl fun a _ => ?_
          split_ifs with ha
          · rw [Function.update_of_ne (fun h : a = vi => by have := congrArg Fin.val h; dsimp [vi] at this; omega) x φ,
                Function.update_self vi x φ]
          · rfl
        have hsum_j : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i + 1), (dedupBackDeg H j : ℚ) / q j =
            (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i), (dedupBackDeg H j : ℚ) / q j) +
              (dedupBackDeg H vi : ℚ) / q vi := by
          have hnot : vi ∉ Finset.univ.filter (fun j : Fin k => j.val < i) := by simp [vi]
          have heq : Finset.univ.filter (fun j : Fin k => j.val < i + 1) =
              insert vi (Finset.univ.filter (fun j : Fin k => j.val < i)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, vi]; omega
          rw [heq, Finset.sum_insert hnot, add_comm]
        change _ + ∑ a : Fin k, (if a.val < i ∧ hasCommonFuture H a vi then _ else 0) ≤ _
        rw [h1, h2, hsum_j, mul_add]; linarith
  rcases hind k le_rfl with ⟨φ, hinj, hrain, _⟩
  refine ⟨⟨φ, fun a b heq => hinj a b a.isLt b.isLt heq⟩, ?_⟩
  intro u1 v1 u2 v2 h1 h2 hc
  exact hrain u1 v1 u2 v2 u1.isLt v1.isLt u2.isLt v2.isLt h1 h2 hc

/-! ### 4. Wave 9 Uniform-`α` Corollaries (Zero Exceptions, ALL `t ≥ 1`) -/

/-- **Wave 9 Uniform-`α` Corollary (`α = 1/2`)**: every `d`-degenerate graph (`d ≥ 2, k ≤ e`)
satisfies the balanced rainbow property for `m ≥ (4d - 2) e` and **ALL `t ≥ 1`**. -/
theorem hasRainbow_degeneracy_4d_sub_2 {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : (4 * d - 2) * H.edgeFinset.card ≤ m) :
    HasRainbow c H := by
  have he_nn : (0 : ℚ) ≤ H.edgeFinset.card := Nat.cast_nonneg _
  have hd_q : (2 : ℚ) ≤ d := by exact_mod_cast hd2
  have hm_q : ((4 * (d : ℚ) - 2)) * H.edgeFinset.card ≤ m := by
    have : ((4 * d - 2 : ℕ) : ℚ) = 4 * (d : ℚ) - 2 := by exact_mod_cast (by omega : ((4 * d - 2 : ℕ) : ℤ) = 4 * d - 2)
    rw [← this]; exact_mod_cast hm
  have h1 : (H.edgeFinset.card : ℚ) ≤ (m : ℚ) := by nlinarith
  refine hasRainbow_of_nonuniform_potential c hn ht H (hke.trans (by exact_mod_cast h1) |>.trans (by nlinarith))
    (fun _ => (1 : ℚ) / 2) (fun _ => by norm_num) ?_ ?_
  · intro i _
    have hi_le : (i.val : ℚ) ≤ H.edgeFinset.card := by exact_mod_cast (by omega : i.val ≤ H.edgeFinset.card)
    have hdx : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * H.edgeFinset.card := by
      exact_mod_cast Nat.mul_le_mul (hd i) (prevEdges_le_edges H i.val)
    nlinarith
  · intro i _
    have hdx : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * H.edgeFinset.card := by
      exact_mod_cast Nat.mul_le_mul (hd i) (prevEdges_le_edges H i.val)
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / ((1 : ℚ) / 2) ≤
        (d - 1 : ℚ) * H.edgeFinset.card := by
      by_cases hi0 : i.val = 0
      · have hem : Finset.univ.filter (fun j : Fin k => j.val < i.val) = ∅ := by ext j; simp [hi0]
        rw [hem]; simp; exact mul_nonneg (by linarith) he_nn
      · have hab := abel_dedup_weighted_le H hd (fun _ => (1 : ℚ)) (fun _ => by norm_num) (fun _ _ _ => le_rfl) (by omega : 1 ≤ i.val)
        simp only [mul_one] at hab
        have htot : ((H.edgeFinset.card - prevEdges H i.val : ℕ) : ℚ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) = H.edgeFinset.card := by
          have := prevEdges_le_edges H i.val
          have hq : ((H.edgeFinset.card - prevEdges H i.val + prevEdges H i.val : ℕ) : ℚ) = H.edgeFinset.card := by
            exact_mod_cast Nat.sub_add_cancel this
          simpa [prevEdges] using hq
        have h2d : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / ((1 : ℚ) / 2) =
            2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [h2d]; rw [htot] at hab; linarith only [hab]
    nlinarith only [hdx, hsum_le, hm_q, he_nn, hd_q]

/-- **Wave 9 Uniform-`α` Corollary (`α = 366/1000`)**: every `d`-degenerate graph (`d ≥ 2, k ≤ e`)
satisfies the balanced rainbow property for `10000 * m ≥ 37321 * d * e` and **ALL `t ≥ 1`**. -/
theorem hasRainbow_degeneracy_37321 {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 37321 * d * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H := by
  have he_nn : (0 : ℚ) ≤ H.edgeFinset.card := Nat.cast_nonneg _
  have hd_q : (2 : ℚ) ≤ d := by exact_mod_cast hd2
  have hm_q : (37321 : ℚ) * d * H.edgeFinset.card ≤ 10000 * m := by exact_mod_cast hm
  have h1 : (H.edgeFinset.card : ℚ) ≤ (m : ℚ) := by nlinarith
  refine hasRainbow_of_nonuniform_potential c hn ht H (hke.trans (by exact_mod_cast h1) |>.trans (by nlinarith))
    (fun _ => (366 : ℚ) / 1000) (fun _ => by norm_num) ?_ ?_
  · intro i _
    have hi_le : (i.val : ℚ) ≤ H.edgeFinset.card := by exact_mod_cast (by omega : i.val ≤ H.edgeFinset.card)
    have hdx : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * H.edgeFinset.card := by
      exact_mod_cast Nat.mul_le_mul (hd i) (prevEdges_le_edges H i.val)
    nlinarith
  · intro i _
    have hdx : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * H.edgeFinset.card := by
      exact_mod_cast Nat.mul_le_mul (hd i) (prevEdges_le_edges H i.val)
    have hsum_le : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / ((366 : ℚ) / 1000) ≤
        ((d - 1 : ℚ) / (2 * ((366 : ℚ) / 1000))) * H.edgeFinset.card := by
      by_cases hi0 : i.val = 0
      · have hem : Finset.univ.filter (fun j : Fin k => j.val < i.val) = ∅ := by ext j; simp [hi0]
        rw [hem]; simp; exact mul_nonneg (div_nonneg (by linarith) (by norm_num)) he_nn
      · have hab := abel_dedup_weighted_le H hd (fun _ => (1 : ℚ)) (fun _ => by norm_num) (fun _ _ _ => le_rfl) (by omega : 1 ≤ i.val)
        simp only [mul_one] at hab
        have htot : ((H.edgeFinset.card - prevEdges H i.val : ℕ) : ℚ) +
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) = H.edgeFinset.card := by
          have := prevEdges_le_edges H i.val
          have hq : ((H.edgeFinset.card - prevEdges H i.val + prevEdges H i.val : ℕ) : ℚ) = H.edgeFinset.card := by
            exact_mod_cast Nat.sub_add_cancel this
          simpa [prevEdges] using hq
        have hrew : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / ((366 : ℚ) / 1000) =
            (1000 / 732 : ℚ) * (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hrew]; rw [htot] at hab
        have hmid : (1000 / 732 : ℚ) * (2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ)) ≤
            (1000 / 732 : ℚ) * ((d - 1 : ℚ) * H.edgeFinset.card) :=
          mul_le_mul_of_nonneg_left hab (by norm_num)
        have heq_r : (1000 / 732 : ℚ) * ((d - 1 : ℚ) * H.edgeFinset.card) =
            ((d - 1 : ℚ) / (2 * ((366 : ℚ) / 1000))) * H.edgeFinset.card := by ring
        linarith only [hmid, heq_r]
    have hcoeff : ((366 : ℚ) / 1000) * m + (d : ℚ) * H.edgeFinset.card +
        ((d - 1 : ℚ) / (2 * ((366 : ℚ) / 1000))) * H.edgeFinset.card ≤ m := by
      have h1 : (0 : ℚ) ≤ (d : ℚ) * H.edgeFinset.card := by positivity
      have h2 : (37321 : ℚ) * d * H.edgeFinset.card ≤ 10000 * m := hm_q
      have h3 : (6340 : ℚ) * (d * H.edgeFinset.card + (d - 1 : ℚ) / (2 * ((366 : ℚ) / 1000)) * H.edgeFinset.card) ≤
          6340 * (((37321 : ℚ) / 10000) * (1 - (366 : ℚ) / 1000) * d * H.edgeFinset.card) := by
        have hdiv : (d - 1 : ℚ) / (2 * ((366 : ℚ) / 1000)) = (1000 / 732 : ℚ) * (d - 1) := by ring
        rw [hdiv]; nlinarith only [he_nn, hd_q]
      linarith only [h2, h3]
    linarith only [hdx, hsum_le, hcoeff]

/-! ### 5. Wave 10 Abel `K = 200` Bin Certificate Checker & 5 Headline Theorems (`t ≥ 1`) -/

private def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Pure-`ℕ` checker for an antitone positive bin array `qs` of length `K` scaled by `D`,
verifying both the `t = 1` base inequality and the Abel slope inequality at every bin `0 ≤ k < K`. -/
def abelBinCheckLoop (K D cNum cDen dMin betaNum betaDen : ℕ) :
    ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | k, prevQ, I_k, qk :: rest =>
    let okPos := decide (0 < qk)
    let okMono := decide (k = 0 ∨ qk ≤ prevQ)
    -- t = 1: qk/D + (k+1)*cDen/(K*cNum) + cDen/(dMin*cNum) <= 1
    let okT1 := decide (
      qk * (K * cNum * dMin) + (k + 1) * cDen * dMin * D + cDen * K * D ≤
      D * K * cNum * dMin)
    -- slope: qk/D + (betaNum*cDen/(betaDen*cNum)) * ((K-k)*D/(K*qk) + I_k/D) + (k+1)*cDen/(K*cNum) <= 1
    let rhs := D * K * cNum * betaDen
    let okSlope := decide (
      (k + 1) * cDen * D * betaDen ≤ rhs ∧
      qk * (K * cNum * betaDen * betaDen) * 0 = 0 ∧
      (qk * K * cNum * betaDen + (k + 1) * cDen * D * betaDen) * qk +
        betaNum * cDen * ((K - k) * D * D + I_k * K * qk) ≤
      rhs * qk)
    let I_next := I_k + ceilDiv (D * D) (K * qk)
    okPos && okMono && okT1 && okSlope &&
      abelBinCheckLoop K D cNum cDen dMin betaNum betaDen (k + 1) qk I_next rest

def abelBinCheck (K D cNum cDen dMin betaNum betaDen : ℕ) (qs : List ℕ) : Bool :=
  decide (0 < K ∧ 0 < D ∧ 0 < cNum ∧ 0 < cDen ∧ 0 < dMin ∧ 0 < betaDen ∧ qs.length = K) &&
  abelBinCheckLoop K D cNum cDen dMin betaNum betaDen 0 0 0 qs

private lemma abelBinCheckLoop_sound (K D cNum cDen dMin betaNum betaDen : ℕ)
    (hK : 0 < K) (hD : 0 < D) (hcN : 0 < cNum) (hdM : 0 < dMin) (hbD : 0 < betaDen) :
    ∀ (qs : List ℕ) (k prevQ I_k : ℕ) (Iacc : ℚ),
      (Iacc ≤ (I_k : ℚ) / (D : ℚ)) →
      abelBinCheckLoop K D cNum cDen dMin betaNum betaDen k prevQ I_k qs = true →
      (∀ j : ℕ, (hj : j < qs.length) →
        0 < qs[j] ∧
        (∀ j2, (hj2 : j2 < qs.length) → j ≤ j2 → qs[j2] ≤ qs[j]) ∧
        ((qs[j] : ℚ) / D + ((k + j + 1 : ℕ) : ℚ) * cDen / (K * cNum) + (cDen : ℚ) / (dMin * cNum) ≤ 1) ∧
        ((qs[j] : ℚ) / D + ((k + j + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
          ((betaNum : ℚ) * cDen / (betaDen * cNum)) *
            (((K - (k + j) : ℕ) : ℚ) / ((K : ℚ) * ((qs[j] : ℚ) / D)) +
             Iacc + ∑ r ∈ Finset.range j, (1 : ℚ) / ((K : ℚ) * ((qs[k + r - k]! : ℚ) / D))) ≤ 1)) := by
  intro qs
  induction qs with
  | nil => intro _ _ _ _ _ _ j hj; simp at hj
  | cons qk rest ih =>
    intro k prevQ I_k Iacc hIacc hok
    simp only [abelBinCheckLoop, Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨hqpos, _⟩, ht1⟩, ⟨_, _, hsl⟩⟩, hrest⟩
    have hD_q : (0 : ℚ) < D := by exact_mod_cast hD
    have hK_q : (0 : ℚ) < K := by exact_mod_cast hK
    have hcN_q : (0 : ℚ) < cNum := by exact_mod_cast hcN
    have hdM_q : (0 : ℚ) < dMin := by exact_mod_cast hdM
    have hbD_q : (0 : ℚ) < betaDen := by exact_mod_cast hbD
    have hq_q : (0 : ℚ) < qk := by exact_mod_cast hqpos
    have hI_next_le : Iacc + (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) ≤
        ((I_k + ceilDiv (D * D) (K * qk) : ℕ) : ℚ) / (D : ℚ) := by
      have hceil : D * D ≤ (K * qk) * ceilDiv (D * D) (K * qk) := by
        unfold ceilDiv
        have hd1 := Nat.div_add_mod (D * D + K * qk - 1) (K * qk)
        have hd2 := Nat.mod_lt (D * D + K * qk - 1) (Nat.mul_pos hK hqpos)
        omega
      have hc_q : (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) ≤ (ceilDiv (D * D) (K * qk) : ℚ) / D := by
        have hcq : (D : ℚ) * D ≤ (K : ℚ) * qk * ceilDiv (D * D) (K * qk) := by exact_mod_cast hceil
        have h1 : (D : ℚ) / (K * qk) ≤ (ceilDiv (D * D) (K * qk) : ℚ) / D := by
          rw [div_le_div_iff₀ (mul_pos hK_q hq_q) hD_q]; linarith only [hcq]
        have heq : (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) = (D : ℚ) / (K * qk) := by
          field_simp [hD_q.ne', hK_q.ne', hq_q.ne']
        rw [heq]; exact h1
      rw [Nat.cast_add, add_div]; linarith only [hIacc, hc_q]
    have ih' := ih (k + 1) qk (I_k + ceilDiv (D * D) (K * qk)) (Iacc + (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D))) hI_next_le hrest
    intro j hj
    cases j with
    | zero =>
      refine ⟨hqpos, ?_, ?_, ?_⟩
      · intro j2 hj2 _
        cases j2 with
        | zero => exact le_rfl
        | succ r =>
          have hfirst : (qk :: rest)[1]! ≤ qk := by
            cases rest with
            | nil => simp at hj2
            | cons q1 r1 =>
              simp only [abelBinCheckLoop, Bool.and_eq_true, decide_eq_true_eq] at hrest
              exact hrest.1.1.1.2.resolve_left (by omega)
          cases rest with
          | nil => simp at hj2
          | cons q1 r1 =>
            have hr' : r < (q1 :: r1).length := Nat.lt_of_succ_lt_succ hj2
            have hstep := (ih' 0 (by simp)).2.1 r hr' (Nat.zero_le r)
            exact hstep.trans (by simpa using hfirst)
      · simp only [List.getElem_cons_zero, add_zero]
        have hq : (qk : ℚ) * (K * cNum * dMin) + (k + 1 : ℚ) * cDen * dMin * D + cDen * K * D ≤
            D * K * cNum * dMin := by exact_mod_cast ht1
        have hden : (0 : ℚ) < D * K * cNum * dMin := by positivity
        rw [show (qk : ℚ) / D + ((k + 1 : ℕ) : ℚ) * cDen / (K * cNum) + (cDen : ℚ) / (dMin * cNum) =
          ((qk : ℚ) * (K * cNum * dMin) + (k + 1 : ℚ) * cDen * dMin * D + cDen * K * D) / (D * K * cNum * dMin) by
          push_cast; field_simp [hD_q.ne', hK_q.ne', hcN_q.ne', hdM_q.ne']]
        exact (div_le_one hden).mpr hq
      · simp only [List.getElem_cons_zero, add_zero, Finset.range_zero, Finset.sum_empty]
        have hsl_q : ((qk : ℚ) * K * cNum * betaDen + (k + 1 : ℚ) * cDen * D * betaDen) * qk +
            betaNum * cDen * (((K - k : ℕ) : ℚ) * D * D + I_k * K * qk) ≤
            D * K * cNum * betaDen * qk := by exact_mod_cast hsl
        have hden : (0 : ℚ) < D * K * cNum * betaDen * qk := by positivity
        have hlhs_le : (qk : ℚ) / D + ((k + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
            ((betaNum : ℚ) * cDen / (betaDen * cNum)) * (((K - k : ℕ) : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) + Iacc) ≤
            (qk : ℚ) / D + ((k + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
            ((betaNum : ℚ) * cDen / (betaDen * cNum)) * (((K - k : ℕ) : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) + (I_k : ℚ) / D) := by
          gcongr
        refine hlhs_le.trans ?_
        have hrew : (qk : ℚ) / D + ((k + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
            ((betaNum : ℚ) * cDen / (betaDen * cNum)) * (((K - k : ℕ) : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) + (I_k : ℚ) / D) =
            (((qk : ℚ) * K * cNum * betaDen + (k + 1 : ℚ) * cDen * D * betaDen) * qk +
              betaNum * cDen * (((K - k : ℕ) : ℚ) * D * D + I_k * K * qk)) / (D * K * cNum * betaDen * qk) := by
          push_cast; field_simp [hD_q.ne', hK_q.ne', hcN_q.ne', hbD_q.ne', hq_q.ne']
        rw [hrew]; exact (div_le_one hden).mpr hsl_q
    | succ r =>
      have hr : r < rest.length := by simp at hj; omega
      rcases ih' r hr with ⟨hp, hm, ht, hs⟩
      refine ⟨hp, ?_, ?_, ?_⟩
      · intro j2 hj2 hle
        cases j2 with
        | zero => omega
        | succ r2 => exact hm r2 (by simp at hj2; omega) (by omega)
      · have hidx : k + 1 + r + 1 = k + (r + 1) + 1 := by omega
        simpa [List.getElem_cons_succ, hidx] using ht
      · simp only [List.getElem_cons_succ, Finset.sum_range_succ']
        have hidx : k + 1 + r = k + (r + 1) := by omega
        simp only [hidx] at hs
        have hsum_eq : ∑ x ∈ Finset.range r, (1 : ℚ) / ((K : ℚ) * (((qk :: rest)[k + (x + 1) - k]! : ℚ) / D)) =
            ∑ x ∈ Finset.range r, (1 : ℚ) / ((K : ℚ) * ((rest[k + 1 + x - (k + 1)]! : ℚ) / D)) :=
          Finset.sum_congr rfl fun x _ => by simp
        have h0_eq : (1 : ℚ) / ((K : ℚ) * (((qk :: rest)[k + 0 - k]! : ℚ) / D)) =
            (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D)) := by simp
        have hcast_eq :
            (rest[r] : ℚ) / D + ((k + (r + 1) + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
            ((betaNum : ℚ) * cDen / (betaDen * cNum)) *
              (((K - (k + (r + 1)) : ℕ) : ℚ) / ((K : ℚ) * ((rest[r] : ℚ) / D)) +
               Iacc + (∑ x ∈ Finset.range r, (1 : ℚ) / ((K : ℚ) * (((qk :: rest)[k + (x + 1) - k]! : ℚ) / D)) +
                       (1 : ℚ) / ((K : ℚ) * (((qk :: rest)[k + 0 - k]! : ℚ) / D)))) =
            (rest[r] : ℚ) / D + ((k + (r + 1) + 1 : ℕ) : ℚ) * cDen / (K * cNum) +
            ((betaNum : ℚ) * cDen / (betaDen * cNum)) *
              (((K - (k + (r + 1)) : ℕ) : ℚ) / ((K : ℚ) * ((rest[r] : ℚ) / D)) +
               (Iacc + (1 : ℚ) / ((K : ℚ) * ((qk : ℚ) / D))) +
               ∑ x ∈ Finset.range r, (1 : ℚ) / ((K : ℚ) * ((rest[k + 1 + x - (k + 1)]! : ℚ) / D))) := by
          rw [h0_eq, hsum_eq]; ring
        refine le_of_eq ?_ |>.trans hs
        simpa only [mul_div_assoc] using hcast_eq

/-- **Master Abel Bin Certificate Bridge**: turns any verified `K`-bin rational certificate
into a zero-exception (`ALL t ≥ 1`) balanced rainbow theorem for every `d`-degenerate graph (`k ≤ e`). -/
theorem hasRainbow_of_abelBinCert {n m t k d K D cNum cDen dMin betaNum betaDen : ℕ}
    (c : BalancedColoring n m t) (hn : n = m * t + 1) (ht : 1 ≤ t)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ d) (hdMin : dMin ≤ d)
    (hm : cNum * d * H.edgeFinset.card ≤ cDen * m)
    (hbeta : (d - 1) * betaDen ≤ 2 * d * betaNum)
    (qs : List ℕ) (hcert : abelBinCheck K D cNum cDen dMin betaNum betaDen qs = true) :
    HasRainbow c H := by
  simp only [abelBinCheck, Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hK, hD, hcN, hcD, hdM, hbD, hlen⟩, hloop⟩
  have hsound := abelBinCheckLoop_sound K D cNum cDen dMin betaNum betaDen hK hD hcN hdM hbD qs 0 0 0 0 (by simp) hloop
  let e := H.edgeFinset.card
  let Q (b : ℕ) : ℚ := ((qs[min b (K - 1)]!) : ℚ) / (D : ℚ)
  have hQ_eq_get : ∀ b, (hb : b < K) → Q b = ((qs[b]'(by omega)) : ℚ) / (D : ℚ) := fun b hb => by
    dsimp only [Q]; rw [min_eq_left (by omega), getElem!_pos qs b (by omega)]
  have hQ_pos : ∀ b, b < K → 0 < Q b := fun b hb => by
    rw [hQ_eq_get b hb]; exact div_pos (by exact_mod_cast (hsound b (by omega)).1) (by exact_mod_cast hD)
  have hQ_anti : ∀ a b, a ≤ b → b < K → Q b ≤ Q a := fun a b hab hb => by
    rw [hQ_eq_get a (by omega), hQ_eq_get b hb]
    exact div_le_div_of_nonneg_right (by exact_mod_cast (hsound a (by omega)).2.1 b (by omega) hab) (by positivity)
  have hc_pos : (0 : ℚ) < (cNum : ℚ) / cDen := div_pos (by exact_mod_cast hcN) (by exact_mod_cast hcD)
  have hd_pos : 0 < d := lt_of_lt_of_le hdM hdMin
  have hm_ge : ((cNum : ℚ) / cDen) * (d : ℚ) * (e : ℚ) ≤ (m : ℚ) := by
    have : (cNum : ℚ) * d * e ≤ cDen * m := by exact_mod_cast hm
    have hcDq : (0 : ℚ) < cDen := by exact_mod_cast hcD
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hcDq]; linarith
  have hm_ge_k : k ≤ m := by
    have hq0 := hsound 0 (by omega)
    have ht1_0 : (cDen : ℚ) / (dMin * cNum) ≤ 1 := by
      have h1 := hq0.2.2.1
      have hpos1 : (0 : ℚ) < (qs[0]'(by omega)) / D := div_pos (by exact_mod_cast hq0.1) (by exact_mod_cast hD)
      have hpos2 : (0 : ℚ) < ((0 + 0 + 1 : ℕ) : ℚ) * cDen / (K * cNum) := by positivity
      linarith
    have hcd : (cDen : ℚ) ≤ (dMin : ℚ) * cNum := by
      rwa [div_le_one (mul_pos (by exact_mod_cast hdM) (by exact_mod_cast hcN))] at ht1_0
    have he_m : (e : ℚ) ≤ (m : ℚ) := by
      have hd1 : (dMin : ℚ) ≤ d := by exact_mod_cast hdMin
      have hcDq : (0 : ℚ) < cDen := by exact_mod_cast hcD
      have hrat : (1 : ℚ) ≤ ((cNum : ℚ) / cDen) * d := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hcDq]; nlinarith
      nlinarith
    exact hke.trans (by exact_mod_cast he_m)
  have hkn : k ≤ n := by nlinarith
  let q (i : Fin k) : ℚ := Q (K * prevEdges H i.val / e)
  have hq_pos_i : ∀ i : Fin k, 0 < q i := fun i => by
    have hlt : min (K * prevEdges H i.val / e) (K - 1) < K := lt_of_le_of_lt (min_le_right _ _) (by omega)
    have hqeq : q i = Q (min (K * prevEdges H i.val / e) (K - 1)) := by
      dsimp only [q, Q]; simp
    rw [hqeq]; exact hQ_pos _ hlt
  have hbk_lt_of_act : ∀ i : Fin k, (backDeg H i ≠ 0 ∨ dedupBackDeg H i ≠ 0) → prevEdges H i.val < e := by
    intro i hact
    by_cases hbd : backDeg H i = 0
    · rcases hact with h | h
      · exact absurd hbd h
      · rcases Finset.card_pos.mp (by omega : 0 < dedupBackDeg H i) with ⟨a, ha⟩
        rcases (mem_filter.mp ha).2.2 with ⟨l, hl, _, hli⟩
        have hsub : prevEdges H i.val + backDeg H l ≤ ∑ j : Fin k, backDeg H j := by
          unfold prevEdges
          have hnot : l ∉ Finset.univ.filter (fun j : Fin k => j.val < i.val) := by
            simp; have := (Nat.max_lt.mp hl).2; omega
          have hle := Finset.sum_le_univ_sum_of_nonneg (s := insert l (Finset.univ.filter (fun j : Fin k => j.val < i.val)))
            (f := backDeg H) (fun _ => Nat.zero_le _)
          rw [Finset.sum_insert hnot] at hle; omega
        have hbl : 1 ≤ backDeg H l := Finset.card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, (Nat.max_lt.mp hl).2, hli⟩⟩
        rw [sum_backDeg_eq_edges] at hsub; omega
    · exact (prevEdges_lt_of_backDeg_pos H (by omega)).trans_lt (by omega)
  have hx_le_bk : ∀ (i : Fin k) (hx : prevEdges H i.val < e),
      (prevEdges H i.val : ℚ) / e ≤ ((K * prevEdges H i.val / e + 1 : ℕ) : ℚ) / K := fun i hx => by
    have hlt : K * prevEdges H i.val < (K * prevEdges H i.val / e + 1) * e := by
      have hd1 := Nat.div_add_mod (K * prevEdges H i.val) e
      have hd2 := Nat.mod_lt (K * prevEdges H i.val) he_pos
      nlinarith
    have hlt_q : (prevEdges H i.val : ℚ) * K ≤ ((K * prevEdges H i.val / e + 1 : ℕ) : ℚ) * e := by
      have : prevEdges H i.val * K ≤ (K * prevEdges H i.val / e + 1) * e := by linarith
      exact_mod_cast this
    exact (div_le_div_iff₀ (by exact_mod_cast he_pos) (by exact_mod_cast hK)).mpr hlt_q
  refine hasRainbow_of_nonuniform_potential c hn ht H hkn q hq_pos_i ?_ ?_
  · intro i hact
    have hx_lt := hbk_lt_of_act i hact
    set bk := K * prevEdges H i.val / e
    have hbk_lt : bk < K := (Nat.div_lt_iff_lt_mul he_pos).mpr (Nat.mul_lt_mul_of_pos_left hx_lt hK)
    have hqt1 := (hsound bk (by omega)).2.2.1
    simp only [zero_add] at hqt1
    have hq_eq : q i = (qs[bk]'(by omega) : ℚ) / D := by dsimp only [q]; exact hQ_eq_get bk hbk_lt
    rw [hq_eq]
    have hx_le := hx_le_bk i hx_lt
    have he_ne : (e : ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
    have hterm_x : (backDeg H i * prevEdges H i.val : ℚ) ≤
        ((bk + 1 : ℕ) : ℚ) * cDen / (K * cNum) * (m + 1 : ℚ) := by
      have h1 : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * prevEdges H i.val := by
        exact_mod_cast Nat.mul_le_mul_right _ (hd i)
      have h2 : (d : ℚ) * prevEdges H i.val = (d : ℚ) * e * ((prevEdges H i.val : ℚ) / e) := by
        field_simp [he_ne]
      have h3 : (d : ℚ) * e ≤ (cDen : ℚ) / cNum * (m + 1 : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hcN)]
        have : (cNum : ℚ) * d * e ≤ cDen * m := by exact_mod_cast hm
        have hcDq : (0 : ℚ) < cDen := by exact_mod_cast hcD
        linarith
      calc _ ≤ (d : ℚ) * e * ((prevEdges H i.val : ℚ) / e) := by rw [← h2]; exact h1
        _ ≤ ((cDen : ℚ) / cNum * (m + 1 : ℚ)) * (((bk + 1 : ℕ) : ℚ) / K) :=
            mul_le_mul h3 hx_le (by positivity) (by positivity)
        _ = _ := by ring
    have hterm_i : (i.val : ℚ) ≤ (cDen : ℚ) / (dMin * cNum) * (m + 1 : ℚ) := by
      have hi_e : (i.val : ℚ) ≤ e := by exact_mod_cast (by omega : i.val ≤ e)
      have he_m : (e : ℚ) ≤ (cDen : ℚ) / (dMin * cNum) * (m + 1 : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (by exact_mod_cast hdM) (by exact_mod_cast hcN))]
        have : (cNum : ℚ) * dMin * e ≤ cDen * m := by
          exact_mod_cast (Nat.mul_le_mul_right e (Nat.mul_le_mul_left cNum hdMin)).trans hm
        have hcDq : (0 : ℚ) < cDen := by exact_mod_cast hcD
        linarith
      exact hi_e.trans he_m
    have hmul_qt1 := mul_le_mul_of_nonneg_right hqt1 (by positivity : (0 : ℚ) ≤ m + 1)
    linarith
  · intro i hact
    have hx_lt := hbk_lt_of_act i hact
    set bk := K * prevEdges H i.val / e
    have hbk_lt : bk < K := (Nat.div_lt_iff_lt_mul he_pos).mpr (Nat.mul_lt_mul_of_pos_left hx_lt hK)
    have hqsl := (hsound bk (by omega)).2.2.2
    simp only [zero_add, Nat.sub_zero] at hqsl
    have hq_eq : q i = (qs[bk]'(by omega) : ℚ) / D := by dsimp only [q]; exact hQ_eq_get bk hbk_lt
    rw [hq_eq]
    have hx_le := hx_le_bk i hx_lt
    have he_ne : (e : ℚ) ≠ 0 := by exact_mod_cast (by omega : e ≠ 0)
    have hterm_x : (backDeg H i * prevEdges H i.val : ℚ) ≤
        ((bk + 1 : ℕ) : ℚ) * cDen / (K * cNum) * (m : ℚ) := by
      have h1 : (backDeg H i * prevEdges H i.val : ℚ) ≤ (d : ℚ) * prevEdges H i.val := by
        exact_mod_cast Nat.mul_le_mul_right _ (hd i)
      have h2 : (d : ℚ) * prevEdges H i.val = (d : ℚ) * e * ((prevEdges H i.val : ℚ) / e) := by
        field_simp [he_ne]
      have h3 : (d : ℚ) * e ≤ (cDen : ℚ) / cNum * (m : ℚ) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hcN)]
        have : (cNum : ℚ) * d * e ≤ cDen * m := by exact_mod_cast hm
        linarith
      calc _ ≤ (d : ℚ) * e * ((prevEdges H i.val : ℚ) / e) := by rw [← h2]; exact h1
        _ ≤ ((cDen : ℚ) / cNum * (m : ℚ)) * (((bk + 1 : ℕ) : ℚ) / K) :=
            mul_le_mul h3 hx_le (by positivity) (by positivity)
        _ = _ := by ring
    let S_bk : ℚ := ((K - bk : ℕ) : ℚ) / ((K : ℚ) * ((qs[bk]'(by omega) : ℚ) / D)) +
        ∑ r ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * ((qs[r]! : ℚ) / D))
    have hterm_sum : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / q j ≤
        ((betaNum : ℚ) * cDen / (betaDen * cNum)) * S_bk * (m : ℚ) := by
      by_cases hi0 : i.val = 0
      · have hem : Finset.univ.filter (fun j : Fin k => j.val < i.val) = ∅ := by ext j; simp [hi0]
        rw [hem]; simp only [Finset.sum_empty]
        have hS_nn : 0 ≤ S_bk := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        exact mul_nonneg (mul_nonneg (by positivity) hS_nn) (Nat.cast_nonneg _)
      · let Qcl (b : ℕ) : ℚ := Q (min b (K - 1))
        have hQcl_eq : ∀ b, b < K → Qcl b = Q b := fun b hb => by dsimp only [Qcl]; rw [min_eq_left (by omega)]
        let g (x : ℕ) : ℚ := (1 : ℚ) / Qcl (K * prevEdges H x / e)
        have hg_nn : ∀ x, 0 ≤ g x := fun x => by
          dsimp only [g, Qcl]
          exact one_div_nonneg.mpr (hQ_pos _ (lt_of_le_of_lt (min_le_right _ _) (by omega))).le
        have hg_mono : Monotone g := fun a b hab => by
          dsimp only [g, Qcl]
          have h1 : K * prevEdges H a / e ≤ K * prevEdges H b / e :=
            Nat.div_le_div_right (Nat.mul_le_mul_left K (prevEdges_mono H hab))
          have h2 : min (K * prevEdges H a / e) (K - 1) ≤ min (K * prevEdges H b / e) (K - 1) :=
            min_le_min_right _ h1
          have hb_lt : min (K * prevEdges H b / e) (K - 1) < K := lt_of_le_of_lt (min_le_right _ _) (by omega)
          exact one_div_le_one_div_of_le (hQ_pos _ hb_lt) (hQ_anti _ _ h2 hb_lt)
        have hab := abel_dedup_weighted_le H hd g hg_nn hg_mono (by omega : 1 ≤ i.val)
        have hbin := bin_sum_cancel_le H hK he_pos Q hQ_pos hQ_anti hx_lt
        have hsum_eq1 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / q j =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) * g j.val :=
          Finset.sum_congr rfl fun j _ => by
            dsimp only [q, g, Qcl, Q]; simp [div_eq_mul_inv]
        have hsum_eq2 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) * g j.val =
            ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e) :=
          Finset.sum_congr rfl fun j hj => by
            have hj_lt : prevEdges H j.val < e := lt_of_le_of_lt (prevEdges_mono H (mem_filter.mp hj).2.le) hx_lt
            have hjb : K * prevEdges H j.val / e < K := (Nat.div_lt_iff_lt_mul he_pos).mpr (Nat.mul_lt_mul_of_pos_left hj_lt hK)
            dsimp only [g]; rw [hQcl_eq _ hjb]; ring
        have hgi : g (i.val - 1) ≤ (1 : ℚ) / Q bk := by
          have hle1 : K * prevEdges H (i.val - 1) / e ≤ bk :=
            Nat.div_le_div_right (Nat.mul_le_mul_left K (prevEdges_mono H (by omega)))
          dsimp only [g]; rw [hQcl_eq _ (lt_of_le_of_lt hle1 hbk_lt)]
          exact one_div_le_one_div_of_le (hQ_pos bk hbk_lt) (hQ_anti _ _ hle1 hbk_lt)
        have hS_eq : (∑ b ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * Q b)) + ((K - bk : ℕ) : ℚ) / ((K : ℚ) * Q bk) = S_bk := by
          dsimp only [S_bk]; rw [add_comm]; congr 1
          · rw [hQ_eq_get bk hbk_lt]
          · refine Finset.sum_congr rfl fun r hr => ?_
            have hrl : r < bk := mem_range.mp hr
            rw [hQ_eq_get r (lt_trans hrl hbk_lt), getElem!_pos qs r (by omega)]
        have hlhs_2 : 2 * ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / q j ≤
            (d - 1 : ℚ) * (e : ℚ) * S_bk := by
          rw [hsum_eq1, ← hS_eq]
          refine hab.trans ?_
          have hd1_nn : (0 : ℚ) ≤ d - 1 := by exact_mod_cast (by omega : (0 : ℤ) ≤ (d : ℤ) - 1)
          have hmid : ((e - prevEdges H i.val : ℕ) : ℚ) * g (i.val - 1) +
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) * g j.val ≤
              ((e - prevEdges H i.val : ℕ) : ℚ) / Q bk +
              ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (backDeg H j : ℚ) / Q (K * prevEdges H j.val / e) := by
            rw [hsum_eq2]
            have h1 : ((e - prevEdges H i.val : ℕ) : ℚ) * g (i.val - 1) ≤ ((e - prevEdges H i.val : ℕ) : ℚ) / Q bk := by
              rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgi (Nat.cast_nonneg _)
            linarith
          exact (mul_le_mul_of_nonneg_left (hmid.trans hbin) hd1_nn).trans_eq (by ring)
        have hcoeff : ((d - 1 : ℚ) * (e : ℚ)) / 2 ≤ ((betaNum : ℚ) * cDen / (betaDen * cNum)) * (m : ℚ) := by
          have hb_q : (d - 1 : ℚ) * betaDen ≤ 2 * d * betaNum := by
            have hz : ((d - 1 : ℕ) : ℤ) * betaDen ≤ 2 * d * betaNum := by exact_mod_cast hbeta
            rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hz; exact_mod_cast hz
          have hm_q : (cNum : ℚ) * d * e ≤ cDen * m := by exact_mod_cast hm
          have hden_pos : (0 : ℚ) < betaDen * cNum := mul_pos (by exact_mod_cast hbD) (by exact_mod_cast hcN)
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hden_pos]
          have hmul1 : (d - 1 : ℚ) * e * (betaDen * cNum) ≤ (2 * d * betaNum) * (e * cNum) := by
            have h := mul_le_mul_of_nonneg_right hb_q (by positivity : (0 : ℚ) ≤ e * cNum)
            calc (d - 1 : ℚ) * e * (betaDen * cNum) = ((d - 1 : ℚ) * betaDen) * (e * cNum) := by ring
              _ ≤ (2 * d * betaNum) * (e * cNum) := h
          have hmul2 : (2 : ℚ) * d * betaNum * (e * cNum) ≤ (2 : ℚ) * betaNum * (cDen * m) := by
            have h := mul_le_mul_of_nonneg_left hm_q (by positivity : (0 : ℚ) ≤ 2 * betaNum)
            calc (2 : ℚ) * d * betaNum * (e * cNum) = (2 : ℚ) * betaNum * (cNum * d * e) := by ring
              _ ≤ (2 : ℚ) * betaNum * (cDen * m) := h
          calc (d - 1 : ℚ) * e * (betaDen * cNum) ≤ (2 * betaNum) * (cDen * m) := hmul1.trans hmul2
            _ = betaNum * cDen * m * 2 := by ring
        have hS_nn : 0 ≤ S_bk := add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
        have hlhs_1 : ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val), (dedupBackDeg H j : ℚ) / q j ≤
            ((d - 1 : ℚ) * (e : ℚ) / 2) * S_bk := by linarith only [hlhs_2]
        exact hlhs_1.trans ((mul_le_mul_of_nonneg_right hcoeff hS_nn).trans_eq (by ring))
    have hmul_sl := mul_le_mul_of_nonneg_right hqsl (Nat.cast_nonneg m)
    have hadd_eq : ((K - bk : ℕ) : ℚ) / ((K : ℚ) * ((qs[bk]'(by omega) : ℚ) / D)) + 0 +
        ∑ r ∈ Finset.range bk, (1 : ℚ) / ((K : ℚ) * ((qs[r]! : ℚ) / D)) = S_bk := by
      dsimp only [S_bk]; ring
    rw [hadd_eq] at hmul_sl
    linarith only [hmul_sl, hterm_x, hterm_sum]

private def qs_gen : List ℕ :=
  [755532, 752833, 750132, 747428, 744721, 742011, 739299, 736583, 733865, 731144,
   728420, 725692, 722963, 720230, 717494, 714755, 712014, 709268, 706520, 703769,
   701015, 698257, 695496, 692732, 689965, 687194, 684421, 681644, 678863, 676079,
   673291, 670500, 667706, 664908, 662106, 659301, 656493, 653680, 650864, 648044,
   645220, 642393, 639562, 636727, 633888, 631045, 628198, 625346, 622491, 619632,
   616768, 613901, 611029, 608153, 605273, 602388, 599498, 596605, 593706, 590804,
   587897, 584984, 582067, 579146, 576219, 573288, 570352, 567411, 564464, 561513,
   558557, 555595, 552628, 549656, 546678, 543694, 540706, 537711, 534711, 531706,
   528694, 525676, 522653, 519623, 516587, 513546, 510498, 507443, 504382, 501314,
   498240, 495159, 492071, 488977, 485875, 482766, 479650, 476526, 473396, 470258,
   467112, 463958, 460796, 457627, 454449, 451263, 448068, 444865, 441653, 438432,
   435203, 431964, 428716, 425459, 422192, 418915, 415629, 412332, 409025, 405707,
   402379, 399040, 395689, 392328, 388954, 385570, 382173, 378764, 375342, 371908,
   368460, 365000, 361526, 358037, 354535, 351018, 347486, 343938, 340376, 336797,
   333202, 329590, 325961, 322315, 318650, 314966, 311263, 307541, 303799, 300036,
   296251, 292445, 288615, 284762, 280885, 276984, 273056, 269102, 265120, 261109,
   257069, 252999, 248896, 244761, 240591, 236385, 232143, 227861, 223539, 219174,
   214765, 210310, 205807, 201252, 196644, 191979, 187255, 182469, 177616, 172694,
   167700, 162627, 157474, 152236, 146911, 141497, 135994, 130407, 124746, 119035,
   113314, 107651, 102148, 96941, 92173, 87956, 84331, 81269, 78699, 76536]

private def qs_d2 : List ℕ :=
  [734573, 731945, 729317, 726689, 724061, 721433, 718805, 716177, 713549, 710921,
   708293, 705665, 703037, 700409, 697781, 695153, 692526, 689898, 687270, 684642,
   682014, 679386, 676758, 674130, 671502, 668874, 666246, 663618, 660990, 658362,
   655734, 653106, 650478, 647850, 645222, 642594, 639966, 637338, 634710, 632082,
   629454, 626826, 624198, 621570, 618942, 616314, 613686, 611058, 608430, 605802,
   603174, 600546, 597918, 595290, 592662, 590034, 587406, 584778, 582150, 579522,
   576894, 574266, 571638, 569010, 566382, 563754, 561126, 558498, 555870, 553242,
   550614, 547986, 545358, 542730, 540103, 537475, 534847, 532219, 529591, 526963,
   524335, 521707, 519079, 516451, 513823, 511195, 508567, 505939, 503311, 500683,
   498055, 495427, 492799, 490171, 487543, 484915, 482287, 479659, 477031, 474403,
   471775, 469147, 466519, 463891, 461263, 458635, 456007, 453379, 450751, 448123,
   445495, 442867, 440239, 437611, 434983, 432355, 429727, 426909, 423165, 419411,
   415649, 411877, 408096, 404306, 400507, 396697, 392877, 389048, 385207, 381356,
   377495, 373622, 369737, 365841, 361934, 358014, 354082, 350137, 346178, 342206,
   338221, 334221, 330207, 326178, 322134, 318074, 313998, 309906, 305796, 301670,
   297524, 293360, 289178, 284975, 280751, 276506, 272240, 267951, 263638, 259301,
   254939, 250551, 246135, 241691, 237218, 232713, 228177, 223607, 219002, 214360,
   209679, 204958, 200194, 195386, 190529, 185622, 180662, 175645, 170567, 165424,
   160212, 154925, 149557, 144102, 138552, 132898, 127129, 121235, 115200, 109009,
   102644, 96080, 89297, 82270, 74991, 67506, 60029, 53154, 47698, 43867]

private def qs_d3 : List ℕ :=
  [805698, 802653, 799605, 796556, 793504, 790449, 787391, 784331, 781269, 778204,
   775137, 772067, 768994, 765918, 762840, 759759, 756675, 753589, 750500, 747408,
   744314, 741216, 738116, 735012, 731906, 728797, 725685, 722570, 719452, 716331,
   713206, 710079, 706948, 703814, 700677, 697537, 694394, 691247, 688097, 684944,
   681787, 678627, 675463, 672296, 669126, 665951, 662773, 659592, 656407, 653218,
   650025, 646829, 643629, 640425, 637217, 634006, 630789, 627570, 624346, 621118,
   617886, 614649, 611408, 608164, 604914, 601661, 598403, 595140, 591873, 588601,
   585325, 582044, 578758, 575467, 572172, 568871, 565565, 562255, 558939, 555618,
   552292, 548960, 545623, 542281, 538933, 535579, 532220, 528855, 525484, 522107,
   518724, 515335, 511940, 508538, 505130, 501716, 498295, 494867, 491433, 487992,
   484544, 481089, 477627, 474157, 470680, 467196, 463704, 460204, 456696, 453180,
   449656, 446124, 442583, 439034, 435476, 431908, 428333, 424747, 421153, 417548,
   413934, 410311, 406677, 403032, 399378, 395712, 392035, 388347, 384648, 380937,
   377214, 373479, 369732, 365971, 362198, 358411, 354611, 350797, 346969, 343125,
   339267, 335394, 331504, 327599, 323676, 319737, 315780, 311805, 307811, 303799,
   299766, 295713, 291639, 287544, 283426, 279285, 275120, 270931, 266716, 262475,
   258206, 253909, 249582, 245224, 240834, 236411, 231953, 227459, 222926, 218354,
   213740, 209082, 204378, 199625, 194821, 189962, 185046, 180068, 175026, 169913,
   164727, 159461, 154108, 148663, 143118, 137463, 131689, 125786, 119740, 113540,
   107173, 100630, 93910, 87039, 80101, 73305, 67043, 61766, 57664, 54588]

private def qs_d4 : List ℕ :=
  [791496, 788552, 785606, 782657, 779705, 776751, 773794, 770835, 767873, 764908,
   761941, 758970, 755998, 753022, 750044, 747063, 744079, 741092, 738102, 735109,
   732114, 729115, 726114, 723110, 720102, 717092, 714078, 711061, 708041, 705018,
   701991, 698962, 695929, 692893, 689854, 686811, 683765, 680716, 677663, 674606,
   671546, 668483, 665416, 662345, 659271, 656193, 653111, 650026, 646936, 643844,
   640746, 637646, 634541, 631432, 628319, 625202, 622081, 618956, 615827, 612692,
   609555, 606412, 603266, 600114, 596959, 593799, 590634, 587464, 584290, 581111,
   577927, 574738, 571544, 568346, 565142, 561934, 558719, 555500, 552276, 549046,
   545811, 542570, 539323, 536071, 532813, 529550, 526280, 523005, 519723, 516435,
   513142, 509841, 506535, 503222, 499903, 496576, 493243, 489903, 486556, 483202,
   479841, 476473, 473097, 469713, 466323, 462924, 459517, 456102, 452680, 449248,
   445809, 442361, 438904, 435438, 431963, 428479, 424986, 421483, 417971, 414449,
   410916, 407373, 403821, 400257, 396682, 393097, 389500, 385891, 382271, 378638,
   374994, 371336, 367666, 363983, 360287, 356576, 352852, 349113, 345360, 341591,
   337807, 334007, 330190, 326358, 322507, 318640, 314754, 310849, 306926, 302982,
   299019, 295034, 291028, 286999, 282948, 278873, 274773, 270648, 266497, 262318,
   258112, 253876, 249609, 245311, 240979, 236614, 232213, 227774, 223296, 218777,
   214215, 209608, 204953, 200248, 195490, 190677, 185804, 180868, 175865, 170791,
   165640, 160407, 155086, 149669, 144148, 138515, 132761, 126872, 120839, 114647,
   108285, 101745, 95034, 88186, 81312, 74664, 68663, 63715, 59909, 57048]

private def qs_d5 : List ℕ :=
  [783562, 780673, 777782, 774889, 771992, 769094, 766192, 763288, 760380, 757471,
   754559, 751643, 748726, 745805, 742881, 739954, 737025, 734092, 731157, 728219,
   725278, 722334, 719386, 716436, 713483, 710526, 707567, 704604, 701638, 698669,
   695696, 692720, 689742, 686759, 683774, 680784, 677792, 674796, 671796, 668793,
   665787, 662776, 659763, 656745, 653723, 650698, 647669, 644637, 641600, 638560,
   635515, 632467, 629415, 626358, 623298, 620233, 617164, 614091, 611014, 607932,
   604846, 601755, 598660, 595561, 592456, 589348, 586234, 583116, 579993, 576866,
   573733, 570595, 567452, 564305, 561152, 557994, 554830, 551662, 548488, 545308,
   542123, 538932, 535736, 532534, 529326, 526112, 522892, 519666, 516434, 513196,
   509951, 506700, 503442, 500179, 496908, 493630, 490346, 487054, 483756, 480450,
   477137, 473816, 470489, 467153, 463809, 460458, 457099, 453732, 450356, 446972,
   443579, 440178, 436768, 433349, 429920, 426482, 423035, 419578, 416112, 412635,
   409148, 405651, 402143, 398624, 395094, 391553, 388001, 384437, 380861, 377272,
   373671, 370058, 366431, 362791, 359137, 355470, 351788, 348092, 344380, 340654,
   336912, 333153, 329378, 325586, 321777, 317950, 314105, 310240, 306357, 302453,
   298528, 294583, 290616, 286626, 282613, 278575, 274513, 270426, 266311, 262169,
   257999, 253799, 249568, 245305, 241009, 236678, 232311, 227906, 223462, 218975,
   214446, 209872, 205249, 200576, 195850, 191067, 186225, 181320, 176348, 171304,
   166185, 160984, 155695, 150311, 144827, 139234, 133523, 127687, 121716, 115605,
   109352, 102966, 96482, 89981, 83627, 77692, 72491, 68210, 64825, 62172]

private lemma cert_gen_ok : abelBinCheck 200 1000000 27275 10000 2 1 2 qs_gen = true := by decide +kernel
private lemma cert_d2_ok  : abelBinCheck 200 1000000 19026 10000 2 1 4 qs_d2  = true := by decide +kernel
private lemma cert_d3_ok  : abelBinCheck 200 1000000 21550 10000 3 1 3 qs_d3  = true := by decide +kernel
private lemma cert_d4_ok  : abelBinCheck 200 1000000 22963 10000 4 3 8 qs_d4  = true := by decide +kernel
private lemma cert_d5_ok  : abelBinCheck 200 1000000 23817 10000 5 2 5 qs_d5  = true := by decide +kernel

/-- **Wave 10 Headline (General `d ≥ 2`, zero exceptions `t ≥ 1`)**: `m ≥ 2.7275 * d * e`. -/
theorem hasRainbow_abel_general_27275 {n m t k d : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 27275 * d * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H :=
  hasRainbow_of_abelBinCert c hn ht H hke he_pos hd hd2 hm (by omega) qs_gen cert_gen_ok

/-- **Wave 10 Headline (`d ≤ 2`, zero exceptions `t ≥ 1`)**: `m ≥ 3.8052 * e` (vs `v2.0` `68 e`!). -/
theorem hasRainbow_abel_2deg_38052 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 38052 * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H :=
  hasRainbow_of_abelBinCert c hn ht H hke he_pos hd le_rfl (by linarith) (by omega) qs_d2 cert_d2_ok

/-- **Wave 10 Headline (`d ≤ 3`, zero exceptions `t ≥ 1`)**: `m ≥ 6.4650 * e`. -/
theorem hasRainbow_abel_3deg_64650 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 3)
    (hm : 64650 * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H :=
  hasRainbow_of_abelBinCert c hn ht H hke he_pos hd le_rfl (by linarith) (by omega) qs_d3 cert_d3_ok

/-- **Wave 10 Headline (`d ≤ 4`, zero exceptions `t ≥ 1`)**: `m ≥ 9.1852 * e`. -/
theorem hasRainbow_abel_4deg_91852 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 4)
    (hm : 91852 * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H :=
  hasRainbow_of_abelBinCert c hn ht H hke he_pos hd le_rfl (by linarith) (by omega) qs_d4 cert_d4_ok

/-- **Wave 10 Headline (Planar `d ≤ 5`, zero exceptions `t ≥ 1`)**: `m ≥ 11.9085 * e` (vs `v2.0` `650 e`!). -/
theorem hasRainbow_abel_planar_119085 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 119085 * H.edgeFinset.card ≤ 10000 * m) :
    HasRainbow c H :=
  hasRainbow_of_abelBinCert c hn ht H hke he_pos hd le_rfl (by linarith) (by omega) qs_d5 cert_d5_ok

/-! ### 6. Direct `FormalConjectures` `TopEdgeLabeling` Bridges -/

theorem fc_hasRainbow_abel_general_27275 {n m t k d : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd2 : 2 ≤ d) (hd : ∀ i : Fin k, backDeg H i ≤ d)
    (hm : 27275 * d * H.edgeFinset.card ≤ 10000 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_abel_general_27275 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke he_pos hd2 hd hm)

theorem fc_hasRainbow_abel_2deg_38052 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 2)
    (hm : 38052 * H.edgeFinset.card ≤ 10000 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_abel_2deg_38052 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke he_pos hd hm)

theorem fc_hasRainbow_abel_planar_119085 {n m t k : ℕ}
    (hn : n = m * t + 1) (ht : 1 ≤ t) (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hke : k ≤ H.edgeFinset.card) (he_pos : 1 ≤ H.edgeFinset.card)
    (hd : ∀ i : Fin k, backDeg H i ≤ 5)
    (hm : 119085 * H.edgeFinset.card ≤ 10000 * m)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin m)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : H.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := by nlinarith
  exact (EndToEnd.hasRainbow_iff_fc_copy hm_pos hn C hbal H).mp
    (hasRainbow_abel_planar_119085 (EndToEnd.balancedColoringOfFC hm_pos hn C hbal)
      hn ht H hke he_pos hd hm)

end Erdos811.AbelPotential
