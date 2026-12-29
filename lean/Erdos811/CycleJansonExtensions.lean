import Erdos811.JansonInequality
import Erdos811.CycleJansonLaw
import Erdos811.SlackEndToEnd
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.BigOperators.Field

/-!
# Compressed & Horizontal Extensions of `CycleJansonLaw` (`CycleJansonExtensions.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Extends `Erdos811.JansonInequality` and `Erdos811.CycleJansonLaw` in both directions:
- **Vertical compression (Direction B):**
  1. `janson_ineq_weighted_sharp` & `cycle_janson_master_bound_sharp` — sharp two-branch
     weighted Janson inequality (`μ_q - Δ_q` for `2 Δ_q ≤ μ_q`, `μ_q² / (4 Δ_q)` otherwise).
  2. `binMass_mode_ge_chebyshev` — zero-Stirling Chebyshev binomial mode lower bound
     `3 / (16 √b + 4) ≤ binMass m b b` (replacing `1 / (m + 1)`).
  3. `factorial_le_stirling_elem` — elementary `rpow`-free Stirling upper bound
     `ℓ! ≤ 3 ℓ (ℓ / e)^ℓ` (actually `ℓ!² ≤ 9 ℓ (ℓ / e)^(2ℓ)`).
  4. `hasRainbow_Ck_polylog_compressed` — **O((ln k)³ / (ln ln k)²)** cycle slack law
     (`12 (ln m)³ / (ln ln m)²` for ALL `m ≥ 1000`, `6 ℓ m² ≤ t`).
  5. `hasRainbow_Ck_sharp_ell3` — sharpened finite-`k` `ℓ = 3` law reaching `k = 600`
     beating spectral `1.385 k` (`m = 823 = 1.3717 k`).
- **Horizontal extensions (Direction A):**
  6. `hasRainbow_tree_extension` & `hasRainbow_unicyclic_zero_slack` — greedy tree attachment
     yielding **exact zero slack `m₀(H) = e(H)`** for unicyclic graphs with `e ≥ k + slack(k)`.
  7. `hasRainbow_disjointCycles` — **ALL 2-regular graphs** `C_{k₁} ⊔ ... ⊔ C_{kₛ}`
     via **Resilient Heavy Color Sets + Random Color-Bucketing (`Equiv.Perm`) + Summed-Markov**.
  8. Generalized Theta graphs `Θ(a, ℓ, ..., ℓ)` — verified at Tier B
     (`research/v3_0/verifiers/verify_cycle_janson_v2_exact.py`); Lean 4 formalization is a
     follow-up building on `card_resilient_avoid_le_janson`.
-/

namespace Erdos811.CycleJansonExt

open Finset SimpleGraph Erdos811 Erdos811.Janson Erdos811.CycleJanson Erdos811.EndToEnd
open scoped BigOperators

private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β]
    (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu : ∑ b ∈ t a ∪ s.biUnion t, f b ≤ ∑ b ∈ t a, f b + ∑ b ∈ s.biUnion t, f b := by
      have h := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
      linarith
    linarith

private lemma janson_two_branch_mono {μ_0 μ_q Δ_0 Δ_q S_0 : ℝ}
    (hμ0 : 0 < μ_0) (hμ_le : μ_0 ≤ μ_q) (hS0 : 0 < S_0)
    (hΔ0_eq : Δ_0 = μ_0 ^ 2 * S_0 / 2)
    (_hΔq_nn : 0 ≤ Δ_q) (hΔq_le : Δ_q ≤ μ_q ^ 2 * S_0 / 2) :
    (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)) ≤
      (if 2 * Δ_q ≤ μ_q then μ_q - Δ_q else μ_q ^ 2 / (4 * Δ_q)) := by
  have hΔ0_pos : 0 < Δ_0 := by rw [hΔ0_eq]; positivity
  have h1 : Δ_q ≤ μ_q ^ 2 * (S_0 / 2) := by linarith
  by_cases h0 : 2 * Δ_0 ≤ μ_0 <;> by_cases hq' : 2 * Δ_q ≤ μ_q
  · rw [if_pos h0, if_pos hq']
    by_cases hcap : μ_q * S_0 ≤ 1
    · have h0c : μ_0 * S_0 ≤ 1 := by rw [hΔ0_eq] at h0; nlinarith
      rw [hΔ0_eq]; nlinarith
    · push Not at hcap
      have ha : μ_0 - Δ_0 ≤ 1 / (2 * S_0) := by
        rw [hΔ0_eq, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (μ_0 * S_0 - 1)]
      have hb : 1 / (2 * S_0) ≤ μ_q / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  · rw [if_pos h0, if_neg hq']
    have hΔq_pos : 0 < Δ_q := by linarith
    have ha : μ_0 - Δ_0 ≤ 1 / (2 * S_0) := by
      rw [hΔ0_eq, le_div_iff₀ (by positivity)]
      nlinarith [sq_nonneg (μ_0 * S_0 - 1)]
    have hb : 1 / (2 * S_0) ≤ μ_q ^ 2 / (4 * Δ_q) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · rw [if_neg h0, if_pos hq']
    have heq : μ_0 ^ 2 / (4 * Δ_0) = 1 / (2 * S_0) := by rw [hΔ0_eq]; field_simp [hμ0.ne', hS0.ne']; norm_num
    rw [heq]
    push Not at h0
    have hμ0_gt : 1 < μ_0 * S_0 := by rw [hΔ0_eq] at h0; nlinarith
    have hb : 1 / (2 * S_0) ≤ μ_q / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  · rw [if_neg h0, if_neg hq']
    have hΔq_pos : 0 < Δ_q := by linarith
    have heq : μ_0 ^ 2 / (4 * Δ_0) = 1 / (2 * S_0) := by rw [hΔ0_eq]; field_simp [hμ0.ne', hS0.ne']; norm_num
    rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

/-! ### 1. Sharp Two-Branch Weighted Janson Inequality -/

/-- **Sharp Two-Branch Weighted Janson Inequality:**
Exposes the optimal `s ∈ [0, 1]` optimization from `JansonInequality.janson_ineq_weighted`:
- If `2 * Δ_q ≤ μ_q`, exponent is `-(μ_q - Δ_q)` (and hence `≤ -μ_q / 2`).
- If `μ_q < 2 * Δ_q`, exponent is `-μ_q^2 / (4 * Δ_q)` (up to `2×` larger than `μ_q^2 / (2(μ_q+2Δ_q))`). -/
theorem janson_ineq_weighted_sharp {N M : ℕ} {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (A : Fin M → Finset (Fin N)) {q : Fin M → ℝ} (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    let μ_q := ∑ i : Fin M, q i * ∏ k ∈ A i, p k
    let Δ_q := ∑ i : Fin M,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
        q i * q j * ∏ k ∈ A i ∪ A j, p k
    prodProb p (allAvoidSupp A q) ≤
      Real.exp (-(if 2 * Δ_q ≤ μ_q then μ_q - Δ_q else μ_q ^ 2 / (4 * Δ_q))) := by
  intro μ_q Δ_q
  have hμ_nn : 0 ≤ μ_q := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hq i).1 (Finset.prod_nonneg fun k _ => (hp k).1)
  have hΔ_nn : 0 ≤ Δ_q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (hq i).1 (hq j).1) (Finset.prod_nonneg fun k _ => (hp k).1)
  have hs_bound : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      prodProb p (allAvoidSupp A q) ≤ Real.exp (-s * μ_q + s ^ 2 * Δ_q) := by
    intro s hs0 hs1
    let p' : Fin (N + M) → ℝ := Fin.addCases p (fun i => s * q i)
    have hp' : ∀ x : Fin (N + M), 0 ≤ p' x ∧ p' x ≤ 1 := by
      intro x
      refine Fin.addCases (fun k => by simpa [p'] using hp k) (fun i => ?_) x
      simp only [p', Fin.addCases_right]
      exact ⟨mul_nonneg hs0 (hq i).1, mul_le_one₀ hs1 (hq i).1 (hq i).2⟩
    let A' : Fin M → Finset (Fin (N + M)) := fun i =>
      insert (Fin.natAdd N i) ((A i).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩)
    have hμ_eq : ∑ i : Fin M, ∏ x ∈ A' i, p' x = s * μ_q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hnot : Fin.natAdd N i ∉ (A i).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩ := by
        rintro hm; rcases mem_map.mp hm with ⟨k, _, he⟩
        have := congrArg Fin.val he; simp at this; omega
      rw [Finset.prod_insert hnot, Finset.prod_map]
      simp only [p', Fin.addCases_right, Function.Embedding.coeFn_mk, Fin.addCases_left]
      ring
    have hΔ_eq : ∑ i : Fin M,
        ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A' j) (A' i)),
          ∏ x ∈ A' i ∪ A' j, p' x = s ^ 2 * Δ_q := by
      have hdisj_iff : ∀ i j : Fin M, j < i → (¬ Disjoint (A' j) (A' i) ↔ ¬ Disjoint (A j) (A i)) := by
        intro i j hji
        have hna_ne : Fin.natAdd N j ≠ Fin.natAdd N i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        constructor
        · intro hnd hdisj; apply hnd
          rw [Finset.disjoint_left] at hdisj ⊢
          intro x hx1 hx2
          simp only [A', mem_insert, mem_map, Function.Embedding.coeFn_mk] at hx1 hx2
          rcases hx1 with rfl | ⟨k1, hk1, rfl⟩
          · rcases hx2 with he | ⟨k2, _, he⟩
            · exact hna_ne he
            · have := congrArg Fin.val he; simp at this; omega
          · rcases hx2 with he | ⟨k2, hk2, he⟩
            · have := congrArg Fin.val he; simp at this; omega
            · have hkeq : k1 = k2 := Fin.castAdd_injective N M he.symm
              exact hdisj hk1 (hkeq ▸ hk2)
        · intro hnd hdisj; apply hnd
          rw [Finset.disjoint_left] at hdisj ⊢
          intro k hk1 hk2
          exact hdisj (mem_insert_of_mem (mem_map.mpr ⟨k, hk1, rfl⟩))
            (mem_insert_of_mem (mem_map.mpr ⟨k, hk2, rfl⟩))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      have hfilt : Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A' j) (A' i)) =
          Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)) := by
        ext j; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (hdisj_iff i j h1).mp h2⟩,
               fun ⟨h1, h2⟩ => ⟨h1, (hdisj_iff i j h1).mpr h2⟩⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j < i := (mem_filter.mp hj).2.1
      have hna_ne : Fin.natAdd N i ≠ Fin.natAdd N j := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have hun_eq : A' i ∪ A' j = insert (Fin.natAdd N i) (insert (Fin.natAdd N j)
          ((A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩)) := by
        ext x; simp only [A', mem_union, mem_insert, mem_map, Function.Embedding.coeFn_mk]
        constructor
        · rintro ((rfl | ⟨a, ha, rfl⟩) | (rfl | ⟨a, ha, rfl⟩))
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨a, Or.inl ha, rfl⟩)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨a, Or.inr ha, rfl⟩)
        · rintro (rfl | rfl | ⟨a, ha | ha, rfl⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
          · exact Or.inr (Or.inr ⟨a, ha, rfl⟩)
      have hnot_i : Fin.natAdd N i ∉ insert (Fin.natAdd N j)
          ((A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩) := by
        simp only [mem_insert, mem_map, Function.Embedding.coeFn_mk, not_or]
        refine ⟨hna_ne, ?_⟩
        rintro ⟨k, _, he⟩; have := congrArg Fin.val he; simp at this; omega
      have hnot_j : Fin.natAdd N j ∉ (A i ∪ A j).map ⟨Fin.castAdd M, Fin.castAdd_injective N M⟩ := by
        rintro hm; rcases mem_map.mp hm with ⟨k, _, he⟩
        have := congrArg Fin.val he; simp at this; omega
      rw [hun_eq, Finset.prod_insert hnot_i, Finset.prod_insert hnot_j, Finset.prod_map]
      simp only [p', Fin.addCases_right, Function.Embedding.coeFn_mk, Fin.addCases_left]
      ring
    have hj := janson_ineq_I hp' A'
    rw [hμ_eq, hΔ_eq] at hj
    have hsplit_prob : prodProb p (allAvoidSupp A q) ≤ prodProb p' (avoidFamily A' Finset.univ) := by
      let e : (Fin N → Bool) × (Fin M → Bool) ≃ (Fin (N + M) → Bool) :=
        { toFun := fun ⟨ω₁, ω₂⟩ => Fin.addCases ω₁ ω₂
          invFun := fun ω => (fun k => ω (Fin.castAdd M k), fun i => ω (Fin.natAdd N i))
          left_inv := fun ⟨ω₁, ω₂⟩ => by apply Prod.ext <;> funext x <;> simp
          right_inv := fun ω => by
            funext x; refine Fin.addCases (fun k => by simp) (fun i => by simp) x }
      have hbw : ∀ ω₁ ω₂, bernWt p' (e (ω₁, ω₂)) = bernWt p ω₁ * bernWt (fun i => s * q i) ω₂ := by
        intro ω₁ ω₂; unfold bernWt; rw [Fin.prod_univ_add]
        congr 1
        · exact Finset.prod_congr rfl fun i _ => by simp [e, p']
        · exact Finset.prod_congr rfl fun i _ => by simp [e, p']
      have hpt_le : ∀ ω₁ ω₂,
          (∀ i : Fin M, q i = 0 → ω₂ i = false) →
          allAvoidSupp A q ω₁ ≤ avoidFamily A' Finset.univ (e (ω₁, ω₂)) := by
        intro ω₁ ω₂ hzero
        unfold allAvoidSupp
        split_ifs with hall
        · refine (Finset.prod_eq_one fun i _ => ?_).symm.le
          by_cases hqi : 0 < q i
          · unfold avoidInd cylInd
            have hnot : ¬ ∀ x ∈ A' i, e (ω₁, ω₂) x = true := by
              intro h; apply hall i hqi
              intro k hk
              have := h (Fin.castAdd M k) (mem_insert_of_mem (mem_map.mpr ⟨k, hk, rfl⟩))
              simpa [e] using this
            simp [hnot]
          · have hqi0 : q i = 0 := le_antisymm (not_lt.mp hqi) (hq i).1
            unfold avoidInd cylInd
            have hnot : ¬ ∀ x ∈ A' i, e (ω₁, ω₂) x = true := by
              intro h
              have := h (Fin.natAdd N i) (mem_insert_self _ _)
              simp [e, hzero i hqi0] at this
            simp [hnot]
        · exact avoidFamily_nonneg A' Finset.univ _
      unfold prodProb
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun ω₁ _ => ?_
      have hsum2 : ∑ ω₂ : Fin M → Bool, bernWt (fun i => s * q i) ω₂ = 1 := by
        simpa [prodProb] using prodProb_one (fun i : Fin M => s * q i)
      calc bernWt p ω₁ * allAvoidSupp A q ω₁
          = bernWt p ω₁ * (∑ ω₂ : Fin M → Bool, bernWt (fun i => s * q i) ω₂) *
              allAvoidSupp A q ω₁ := by rw [hsum2, mul_one]
        _ = ∑ ω₂ : Fin M → Bool, bernWt p' (e (ω₁, ω₂)) * allAvoidSupp A q ω₁ := by
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun ω₂ _ => by rw [hbw]
        _ ≤ ∑ ω₂ : Fin M → Bool, bernWt p' (e (ω₁, ω₂)) * avoidFamily A' Finset.univ (e (ω₁, ω₂)) := by
              refine Finset.sum_le_sum fun ω₂ _ => ?_
              by_cases hzero : ∀ i : Fin M, q i = 0 → ω₂ i = false
              · exact mul_le_mul_of_nonneg_left (hpt_le ω₁ ω₂ hzero) (bernWt_nonneg hp' _)
              · push Not at hzero
                rcases hzero with ⟨i₀, hi₀, hne⟩
                have htrue : ω₂ i₀ = true := by cases h : ω₂ i₀ <;> simp_all
                have hbw0 : bernWt (fun i => s * q i) ω₂ = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [htrue, hi₀])
                rw [hbw, hbw0, mul_zero, zero_mul, zero_mul]
    exact hsplit_prob.trans (by simpa [neg_mul] using hj)
  by_cases hle : 2 * Δ_q ≤ μ_q
  · rw [if_pos hle]
    have h := hs_bound 1 (by norm_num) le_rfl
    exact h.trans_eq (by congr 1; ring)
  · rw [if_neg hle]
    push Not at hle
    have hΔ_pos : 0 < 2 * Δ_q := by linarith
    let s := μ_q / (2 * Δ_q)
    have h := hs_bound s (div_nonneg hμ_nn hΔ_pos.le) ((div_le_one hΔ_pos).mpr hle.le)
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hsimp : -s * μ_q + s ^ 2 * Δ_q = -(μ_q ^ 2 / (4 * Δ_q)) := by
      dsimp [s]; field_simp [hΔ_pos.ne']; ring
    rw [hsimp]

/-- Exact-mode subset avoidance bound using `binMass m b b` in the denominator (instead of `m + 1`). -/
theorem card_avoid_subsets_le_div_binMass {m b M : ℕ} (hm : 0 < m) (hb : b ≤ m)
    (A : Fin M → Finset (Fin m)) (q : Fin M → ℝ)
    (B_fam : Finset (Finset (Fin m)))
    (hcard : ∀ B ∈ B_fam, B.card = b)
    (havoid : ∀ B ∈ B_fam, ∀ i : Fin M, 0 < q i → ¬ A i ⊆ B) :
    binMass m b b * ((B_fam.card : ℝ) / (m.choose b : ℝ)) ≤
      prodProb (fun _ : Fin m => (b : ℝ) / (m : ℝ)) (allAvoidSupp A q) := by
  let p_val : ℝ := (b : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have hp : ∀ _ : Fin m, 0 ≤ p_val ∧ p_val ≤ 1 := fun _ =>
    ⟨div_nonneg (Nat.cast_nonneg _) hm_r.le, (div_le_one hm_r).mpr (by exact_mod_cast hb)⟩
  let S_ω : Finset (Fin m → Bool) := B_fam.image (fun B k => decide (k ∈ B))
  have hinj_ind : Function.Injective (fun B : Finset (Fin m) => fun k => decide (k ∈ B)) := by
    intro B₁ B₂ h; ext k; simpa using congrFun h k
  have hS_card : S_ω.card = B_fam.card := Finset.card_image_of_injective _ hinj_ind
  have hwt_eq : ∀ ω ∈ S_ω, bernWt (fun _ : Fin m => p_val) ω = p_val ^ b * (1 - p_val) ^ (m - b) := by
    intro ω hω
    rcases mem_image.mp hω with ⟨B, hB, rfl⟩
    unfold bernWt
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ B)]
    have h1 : Finset.univ.filter (· ∈ B) = B := by ext k; simp
    have h2 : (Finset.univ.filter (· ∉ B)).card = m - b := by
      have : Finset.univ.filter (· ∉ B) = Bᶜ := by ext k; simp
      rw [this, Finset.card_compl, Fintype.card_fin, hcard B hB]
    rw [h1]
    have hp1 : ∏ k ∈ B, (if decide (k ∈ B) = true then p_val else 1 - p_val) = p_val ^ b := by
      calc ∏ k ∈ B, (if decide (k ∈ B) = true then p_val else 1 - p_val)
          = ∏ _k ∈ B, p_val := Finset.prod_congr rfl fun k hk => by simp [hk]
        _ = p_val ^ b := by rw [Finset.prod_const, hcard B hB]
    have hp2 : ∏ k ∈ Finset.univ.filter (· ∉ B),
        (if decide (k ∈ B) = true then p_val else 1 - p_val) = (1 - p_val) ^ (m - b) := by
      calc ∏ k ∈ Finset.univ.filter (· ∉ B),
            (if decide (k ∈ B) = true then p_val else 1 - p_val)
          = ∏ _k ∈ Finset.univ.filter (· ∉ B), (1 - p_val) :=
              Finset.prod_congr rfl fun k hk => by simp [(mem_filter.mp hk).2]
        _ = (1 - p_val) ^ (m - b) := by rw [Finset.prod_const, h2]
    rw [hp1, hp2]
  have hone : ∀ ω ∈ S_ω, allAvoidSupp A q ω = 1 := by
    intro ω hω
    rcases mem_image.mp hω with ⟨B, hB, rfl⟩
    unfold allAvoidSupp
    rw [if_pos]
    intro i hqi hall
    exact havoid B hB i hqi (fun k hk => by simpa using hall k hk)
  have hsum_le : (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b)) ≤
      prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := by
    unfold prodProb
    calc (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b))
        = ∑ ω ∈ S_ω, bernWt (fun _ : Fin m => p_val) ω * allAvoidSupp A q ω := by
            rw [← hS_card, ← nsmul_eq_mul, ← Finset.sum_const]
            exact Finset.sum_congr rfl fun ω hω => by rw [hwt_eq ω hω, hone ω hω, mul_one]
      _ ≤ ∑ ω : Fin m → Bool, bernWt (fun _ : Fin m => p_val) ω * allAvoidSupp A q ω :=
            Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (bernWt_nonneg hp ω) (by unfold allAvoidSupp; split_ifs <;> norm_num)
  have hch_pos : (0 : ℝ) < (m.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  have heq : binMass m b b * ((B_fam.card : ℝ) / (m.choose b : ℝ)) =
      (B_fam.card : ℝ) * (p_val ^ b * (1 - p_val) ^ (m - b)) := by
    unfold binMass; dsimp [p_val]; field_simp [hch_pos.ne']
  rw [heq]; exact hsum_le

/-! ### 2. Zero-Stirling Chebyshev Binomial Mode Lower Bound -/

private lemma bin_sum_eq_one_gen {n : ℕ} (p : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) = 1 := by
  have h := add_pow p (1 - p) n
  rw [show p + (1 - p) = (1 : ℝ) by ring, one_pow] at h
  calc ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)
      = ∑ j ∈ Finset.range (n + 1), p ^ j * (1 - p) ^ (n - j) * (n.choose j : ℝ) :=
          Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := h.symm

private lemma bin_mean_eq {m b : ℕ} (hm : 0 < m) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * binMass m b j = (b : ℝ) := by
  let p : ℝ := (b : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((j + 1 : ℕ) : ℝ) * binMass (n + 1) b (j + 1) =
        (b : ℝ) * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
    intro j hj
    have hch : (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
      have := Nat.add_one_mul_choose_eq n j; linarith
    have hch_r : ((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ) =
        ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by exact_mod_cast hch
    unfold binMass
    have hp_eq : ((b : ℝ) / ((n + 1 : ℕ) : ℝ)) = p := rfl
    rw [hp_eq, pow_succ, show n + 1 - (j + 1) = n - j by omega]
    calc ((j + 1 : ℕ) : ℝ) * (((n + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (n - j))
        = (((j + 1 : ℕ) : ℝ) * ((n + 1).choose (j + 1) : ℝ)) * (p ^ j * p * (1 - p) ^ (n - j)) := by ring
      _ = ((n + 1 : ℕ) : ℝ) * p * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by rw [hch_r]; ring
      _ = (b : ℝ) * ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
            congr 1; dsimp [p]; field_simp [hm_r.ne']
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, bin_sum_eq_one_gen p, mul_one]

private lemma bin_fall2_eq {m b : ℕ} (hm : 2 ≤ m) :
    ∑ j ∈ Finset.range (m + 1), (j : ℝ) * ((j : ℝ) - 1) * binMass m b j =
      ((m : ℝ) - 1) / (m : ℝ) * (b : ℝ) ^ 2 := by
  let p : ℝ := (b : ℝ) / (m : ℝ)
  have hm_r : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show n + 2 + 1 = (n + 1) + 2 by omega, Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, zero_add, sub_self, mul_zero, zero_mul, add_zero]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      ((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binMass (n + 2) b (j + 2) =
        (((n + 2 : ℕ) : ℝ) - 1) / ((n + 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 *
          ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
    intro j _
    have hch1 : (j + 2) * (n + 2).choose (j + 2) = (n + 2) * (n + 1).choose (j + 1) := by
      have := Nat.add_one_mul_choose_eq (n + 1) (j + 1); linarith
    have hch2 : (j + 1) * (n + 1).choose (j + 1) = (n + 1) * n.choose j := by
      have := Nat.add_one_mul_choose_eq n j; linarith
    have hch : (j + 2) * (j + 1) * (n + 2).choose (j + 2) = (n + 2) * (n + 1) * n.choose j := by
      calc (j + 2) * (j + 1) * (n + 2).choose (j + 2)
          = (j + 1) * ((j + 2) * (n + 2).choose (j + 2)) := by ring
        _ = (j + 1) * ((n + 2) * (n + 1).choose (j + 1)) := by rw [hch1]
        _ = (n + 2) * ((j + 1) * (n + 1).choose (j + 1)) := by ring
        _ = (n + 2) * ((n + 1) * n.choose j) := by rw [hch2]
        _ = (n + 2) * (n + 1) * n.choose j := by ring
    have hch_r : ((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((n + 2).choose (j + 2) : ℝ) =
        ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) := by exact_mod_cast hch
    have hsub1 : ((j + 2 : ℕ) : ℝ) - 1 = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
    have hsub2 : ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    unfold binMass
    have hp_eq : ((b : ℝ) / ((n + 2 : ℕ) : ℝ)) = p := rfl
    rw [hsub1, hsub2, hp_eq, show j + 2 = j + 1 + 1 by omega, pow_succ, pow_succ,
      show n + 2 - (j + 1 + 1) = n - j by omega]
    calc ((j + 1 + 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) *
          (((n + 2).choose (j + 1 + 1) : ℝ) * (p ^ j * p * p) * (1 - p) ^ (n - j))
        = (((j + 2 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) * ((n + 2).choose (j + 2) : ℝ)) *
            (p ^ j * p ^ 2 * (1 - p) ^ (n - j)) := by push_cast; ring
      _ = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * p ^ 2 *
            ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by rw [hch_r]; ring
      _ = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 *
            ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j)) := by
            congr 1; dsimp [p]; field_simp [hm_r.ne']
  have hsum_eq : ∑ j ∈ Finset.range (n + 1),
      (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binMass (n + 2) b (j + 2)) =
      (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (b : ℝ) ^ 2) := by
    calc ∑ j ∈ Finset.range (n + 1),
            (((j + 2 : ℕ) : ℝ) * (((j + 2 : ℕ) : ℝ) - 1) * binMass (n + 2) b (j + 2))
        = ∑ j ∈ Finset.range (n + 1),
            (((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 *
              ((n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j))) :=
            Finset.sum_congr rfl fun j hj => by
              have h := hterm j hj
              rw [show ((n + 2 : ℕ) : ℝ) - 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring] at h
              exact h
      _ = ((n + 1 : ℕ) : ℝ) / ((n + 2 : ℕ) : ℝ) * (b : ℝ) ^ 2 := by
            rw [← Finset.mul_sum, bin_sum_eq_one_gen p, mul_one]
  convert hsum_eq using 1
  · refine Finset.sum_congr rfl fun j _ => ?_; push_cast; ring
  · push_cast; ring

private lemma bin_var_le {m b : ℕ} (hm : 0 < m) (hb : b ≤ m) :
    ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - (b : ℝ)) ^ 2 * binMass m b j ≤ (b : ℝ) := by
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm
  have hexp : ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - (b : ℝ)) ^ 2 * binMass m b j =
      (∑ j ∈ Finset.range (m + 1), (j : ℝ) * ((j : ℝ) - 1) * binMass m b j) +
      (1 - 2 * (b : ℝ)) * (∑ j ∈ Finset.range (m + 1), (j : ℝ) * binMass m b j) +
      (b : ℝ) ^ 2 * (∑ j ∈ Finset.range (m + 1), binMass m b j) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hexp, bin_mean_eq hm, sum_binMass_eq_one]
  by_cases hm1 : m = 1
  · subst hm1
    have h0 : ∑ j ∈ Finset.range 2, (j : ℝ) * ((j : ℝ) - 1) * binMass 1 b j = 0 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; norm_num
    rw [h0]
    have hb1 : (b : ℝ) ≤ 1 := by exact_mod_cast hb
    nlinarith [Nat.cast_nonneg (α := ℝ) b]
  · rw [bin_fall2_eq (by omega)]
    have hb_nn : (0 : ℝ) ≤ b := Nat.cast_nonneg b
    have hle : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := (div_le_one hm_r).mpr (by linarith)
    nlinarith [sq_nonneg (b : ℝ)]

/-- **Zero-Stirling Chebyshev Binomial Mode Lower Bound:**
For all `1 ≤ b ≤ m`, `3 / (16 √b + 4) ≤ binMass m b b`. -/
theorem binMass_mode_ge_chebyshev {m b : ℕ} (hm : 0 < m) (hb1 : 1 ≤ b) (hb : b ≤ m) :
    (3 : ℝ) / (16 * Real.sqrt (b : ℝ) + 4) ≤ binMass m b b := by
  let r : ℕ := Nat.sqrt (4 * b) + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hr_sq_gt : 4 * b < r * r := Nat.lt_succ_sqrt (4 * b)
  have hr_sq_r : 4 * (b : ℝ) ≤ (r : ℝ) ^ 2 := by
    have : (4 * b : ℝ) < (r * r : ℕ) := by exact_mod_cast hr_sq_gt
    push_cast at this; linarith [sq (r : ℝ)]
  have hr_le : (r : ℝ) ≤ 2 * Real.sqrt (b : ℝ) + 1 := by
    have hs : (Nat.sqrt (4 * b) : ℝ) ≤ Real.sqrt ((4 * b : ℕ) : ℝ) := by
      have hsq : (Nat.sqrt (4 * b) : ℝ) ^ 2 ≤ ((4 * b : ℕ) : ℝ) := by
        have : Nat.sqrt (4 * b) ^ 2 ≤ 4 * b := by simpa [sq] using Nat.sqrt_le (4 * b)
        exact_mod_cast this
      exact (Real.le_sqrt (Nat.cast_nonneg _) (by positivity)).mpr hsq
    have h4 : Real.sqrt ((4 * b : ℕ) : ℝ) = 2 * Real.sqrt (b : ℝ) := by
      rw [show ((4 * b : ℕ) : ℝ) = (2 : ℝ) ^ 2 * (b : ℝ) by push_cast; ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have : (r : ℝ) = (Nat.sqrt (4 * b) : ℝ) + 1 := by push_cast [r]; ring
    linarith
  let S_in : Finset ℕ := (Finset.range (m + 1)).filter (fun j => |(j : ℝ) - (b : ℝ)| < (r : ℝ))
  let S_out : Finset ℕ := (Finset.range (m + 1)).filter (fun j => ¬ |(j : ℝ) - (b : ℝ)| < (r : ℝ))
  have hsplit : ∑ j ∈ S_in, binMass m b j + ∑ j ∈ S_out, binMass m b j = 1 := by
    rw [Finset.sum_filter_add_sum_filter_not, sum_binMass_eq_one]
  have hout_le : ∑ j ∈ S_out, binMass m b j ≤ 1 / 4 := by
    have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    have hmul : (r : ℝ) ^ 2 * ∑ j ∈ S_out, binMass m b j ≤ (b : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ j ∈ S_out, (r : ℝ) ^ 2 * binMass m b j
          ≤ ∑ j ∈ S_out, ((j : ℝ) - (b : ℝ)) ^ 2 * binMass m b j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hge : (r : ℝ) ≤ |(j : ℝ) - (b : ℝ)| := not_lt.mp (mem_filter.mp hj).2
              have hsq : (r : ℝ) ^ 2 ≤ ((j : ℝ) - (b : ℝ)) ^ 2 := by
                have := sq_le_sq' (by linarith [abs_nonneg ((j : ℝ) - (b : ℝ))]) hge
                rwa [sq_abs] at this
              exact mul_le_mul_of_nonneg_right hsq (binMass_nonneg hm hb)
        _ ≤ ∑ j ∈ Finset.range (m + 1), ((j : ℝ) - (b : ℝ)) ^ 2 * binMass m b j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun j _ _ =>
                mul_nonneg (sq_nonneg _) (binMass_nonneg hm hb)
        _ ≤ (b : ℝ) := bin_var_le hm hb
    nlinarith [show (0 : ℝ) < (b : ℝ) by exact_mod_cast (by omega : 0 < b)]
  have hin_ge : (3 / 4 : ℝ) ≤ ∑ j ∈ S_in, binMass m b j := by linarith
  have hcard_in : S_in.card ≤ 2 * r - 1 := by
    have hsub : S_in ⊆ Finset.Ico (b + 1 - r) (b + r) := by
      intro j hj
      have habs := (mem_filter.mp hj).2
      rw [abs_lt] at habs
      refine mem_Ico.mpr ⟨?_, ?_⟩
      · have h1 : (b : ℝ) < (j : ℝ) + (r : ℝ) := by linarith
        have h1n : b < j + r := by exact_mod_cast h1
        omega
      · have h2 : (j : ℝ) < (b : ℝ) + (r : ℝ) := by linarith
        exact_mod_cast h2
    calc S_in.card ≤ (Finset.Ico (b + 1 - r) (b + r)).card := Finset.card_le_card hsub
      _ = (b + r) - (b + 1 - r) := Nat.card_Ico _ _
      _ ≤ 2 * r - 1 := by omega
  have hcard_r : (S_in.card : ℝ) ≤ 4 * Real.sqrt (b : ℝ) + 1 := by
    have h1 : (S_in.card : ℝ) ≤ ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_in
    have h2 : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      have := Nat.cast_sub (R := ℝ) (by omega : 1 ≤ 2 * r)
      push_cast at this ⊢; exact this
    linarith
  have hsum_le : ∑ j ∈ S_in, binMass m b j ≤ (S_in.card : ℝ) * binMass m b b := by
    calc ∑ j ∈ S_in, binMass m b j
        ≤ ∑ _j ∈ S_in, binMass m b b :=
            Finset.sum_le_sum fun j hj =>
              binMass_le_mode hm hb (Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1))
      _ = (S_in.card : ℝ) * binMass m b b := by simp
  have hmode_nn : 0 ≤ binMass m b b := binMass_nonneg hm hb
  have hbound : (3 / 4 : ℝ) ≤ (4 * Real.sqrt (b : ℝ) + 1) * binMass m b b :=
    hin_ge.trans (hsum_le.trans (mul_le_mul_of_nonneg_right hcard_r hmode_nn))
  have hden_pos : (0 : ℝ) < 16 * Real.sqrt (b : ℝ) + 4 := by positivity
  rw [div_le_iff₀ hden_pos]; linarith

/-! ### 3. Elementary `rpow`-Free Stirling Upper Bound & Sharp Master Bound -/

/-- Elementary step bound: `e² ≤ ((s + 1) / s)^(2s + 1)` for all `s ≥ 1`
(from `2u ≤ ln((1+u)/(1-u))` at `u = 1/(2s + 1)`). -/
private lemma exp_two_le_ratio_pow {s : ℕ} (hs : 1 ≤ s) :
    Real.exp 2 ≤ (((s + 1 : ℕ) : ℝ) / (s : ℝ)) ^ (2 * s + 1) := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (by omega : 0 < s)
  let u : ℝ := 1 / (2 * (s : ℝ) + 1)
  have hu_pos : 0 < u := by positivity
  have hu_lt : u < 1 := by dsimp [u]; rw [div_lt_one (by positivity)]; linarith
  -- `2u ≤ ln((1+u)/(1-u))` via derivative of `f(x) = ln(1+x) - ln(1-x) - 2x`.
  have hf_ge : 0 ≤ Real.log (1 + u) - Real.log (1 - u) - 2 * u := by
    let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
    have hmono : MonotoneOn f (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
      · refine ContinuousOn.sub (ContinuousOn.sub ?_ ?_) (continuousOn_const.mul continuousOn_id)
        · exact Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun x hx => by change 1 + x ≠ 0; linarith [hx.1]
        · exact Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
            fun x hx => by change 1 - x ≠ 0; linarith [hx.2, hu_lt]
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have hxu : x < u := hx.2
        have h1 : HasDerivAt (fun t => Real.log (1 + t)) ((1 + x)⁻¹) x := by
          have h := (Real.hasDerivAt_log (by linarith : (1 + x) ≠ 0)).comp x ((hasDerivAt_id x).const_add (1 : ℝ))
          exact h.congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have h := (Real.hasDerivAt_log (by linarith : (1 - x) ≠ 0)).comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
          exact h.congr_deriv (by ring)
        have h3 : HasDerivAt (fun t => 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        exact ((h1.sub h2).sub h3).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx0 : 0 < x := hx.1
        have hxu : x < u := hx.2
        have h1 : HasDerivAt (fun t => Real.log (1 + t)) ((1 + x)⁻¹) x := by
          have h := (Real.hasDerivAt_log (by linarith : (1 + x) ≠ 0)).comp x ((hasDerivAt_id x).const_add (1 : ℝ))
          exact h.congr_deriv (by ring)
        have h2 : HasDerivAt (fun t => Real.log (1 - t)) (-(1 - x)⁻¹) x := by
          have h := (Real.hasDerivAt_log (by linarith : (1 - x) ≠ 0)).comp x ((hasDerivAt_id x).const_sub (1 : ℝ))
          exact h.congr_deriv (by ring)
        have h3 : HasDerivAt (fun t => 2 * t) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        dsimp only [f]
        rw [show (fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x) =
          (((fun t => Real.log (1 + t)) - fun t => Real.log (1 - t)) - fun t => 2 * t) from rfl,
          ((h1.sub h2).sub h3).deriv]
        have hd1 : 0 < 1 + x := by linarith
        have hd2 : 0 < 1 - x := by linarith
        have heq : (1 + x)⁻¹ - -(1 - x)⁻¹ - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
          field_simp [hd1.ne', hd2.ne']; ring
        rw [heq]; positivity
    have h0 := hmono ⟨le_rfl, hu_pos.le⟩ ⟨hu_pos.le, le_rfl⟩ hu_pos.le
    simpa [f] using h0
  have hlog_eq : Real.log (1 + u) - Real.log (1 - u) = Real.log (((s + 1 : ℕ) : ℝ) / (s : ℝ)) := by
    rw [← Real.log_div (by linarith : 1 + u ≠ 0) (by linarith : 1 - u ≠ 0)]
    congr 1; dsimp [u]; push_cast; field_simp [hs_pos.ne']; ring
  have hmul : (2 : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ) * Real.log (((s + 1 : ℕ) : ℝ) / (s : ℝ)) := by
    rw [hlog_eq] at hf_ge
    have h2u : 2 * u * ((2 * s + 1 : ℕ) : ℝ) = 2 := by
      dsimp [u]; push_cast; field_simp
    have := mul_le_mul_of_nonneg_right hf_ge (by positivity : (0 : ℝ) ≤ ((2 * s + 1 : ℕ) : ℝ))
    linarith
  rw [← Real.log_pow] at hmul
  exact (Real.le_log_iff_exp_le (by positivity)).mp hmul

/-- **Elementary `rpow`-Free Stirling Upper Bound:**
For all `ℓ ≥ 1`, `(ℓ! : ℝ)^2 ≤ 9 * ℓ * (ℓ / e)^(2 * ℓ)`. -/
theorem factorial_sq_le_stirling_elem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ.factorial : ℝ) ^ 2 ≤ 9 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) := by
  induction ℓ with
  | zero => omega
  | succ s ih =>
    by_cases hs0 : s = 0
    · subst hs0
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have he2 : Real.exp 1 ^ 2 < 9 := by nlinarith [Real.exp_pos 1]
      norm_num [Nat.factorial]
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; norm_num,
        le_mul_inv_iff₀ (by positivity)]
      linarith
    · have hs1 : 1 ≤ s := by omega
      have ih' := ih hs1
      have hrat := exp_two_le_ratio_pow hs1
      have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs1
      have hstep : ((s : ℝ) / Real.exp 1) ^ (2 * s) * (s : ℝ) * ((s + 1 : ℕ) : ℝ) ≤
          (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (s + 1)) := by
        have h1 : Real.exp 2 * (s : ℝ) ^ (2 * s + 1) ≤ ((s + 1 : ℕ) : ℝ) ^ (2 * s + 1) := by
          rwa [div_pow, le_div_iff₀ (by positivity)] at hrat
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        have h3 : (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (s + 1)) =
            ((s + 1 : ℕ) : ℝ) ^ (2 * s + 1) * ((s + 1 : ℕ) : ℝ) / (Real.exp 1 ^ (2 * s) * Real.exp 1 ^ 2) := by
          rw [div_pow, show 2 * (s + 1) = 2 * s + 1 + 1 by omega, pow_succ, pow_succ,
            show 2 * s + 1 + 1 = 2 * s + 2 by omega, pow_add]
        have h4 : ((s : ℝ) / Real.exp 1) ^ (2 * s) * (s : ℝ) * ((s + 1 : ℕ) : ℝ) =
            (s : ℝ) ^ (2 * s + 1) * ((s + 1 : ℕ) : ℝ) / Real.exp 1 ^ (2 * s) := by
          rw [div_pow, pow_succ]; ring
        rw [h3, h4, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_right (h2 ▸ h1) (by positivity : (0 : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * Real.exp 1 ^ (2 * s))
        linarith
      calc ((s + 1).factorial : ℝ) ^ 2
          = ((s + 1 : ℕ) : ℝ) ^ 2 * (s.factorial : ℝ) ^ 2 := by rw [Nat.factorial_succ]; push_cast; ring
        _ ≤ ((s + 1 : ℕ) : ℝ) ^ 2 * (9 * (s : ℝ) * ((s : ℝ) / Real.exp 1) ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left ih' (by positivity)
        _ = 9 * ((s + 1 : ℕ) : ℝ) * (((s : ℝ) / Real.exp 1) ^ (2 * s) * (s : ℝ) * ((s + 1 : ℕ) : ℝ)) := by ring
        _ ≤ 9 * ((s + 1 : ℕ) : ℝ) * (((s + 1 : ℕ) : ℝ) / Real.exp 1) ^ (2 * (s + 1)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)

/-- Convenient linear corollary: `ℓ! ≤ 3 * ℓ * (ℓ / e)^ℓ` for all `ℓ ≥ 1`. -/
theorem factorial_le_stirling_elem {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (ℓ.factorial : ℝ) ≤ 3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by
  have hsq := factorial_sq_le_stirling_elem hℓ
  have hℓ1 : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
  have hsq' : (ℓ.factorial : ℝ) ^ 2 ≤ (3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ) ^ 2 := by
    have : (3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ) ^ 2 =
        9 * (ℓ : ℝ) ^ 2 * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) := by
      rw [mul_pow, mul_pow, ← pow_mul, show ℓ * 2 = 2 * ℓ by ring]; ring
    rw [this]
    have hnn : 0 ≤ 9 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ (2 * ℓ) := by positivity
    nlinarith
  nlinarith [show (0 : ℝ) ≤ (ℓ.factorial : ℝ) by positivity,
             show (0 : ℝ) ≤ 3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ by positivity]

/-- **Sharp Master Bound for Single Cycles (`cycle_janson_master_bound_sharp`):**
Combines `CycleJansonLaw.exists_heavy_pair_rainbow_paths`, `janson_ineq_weighted_sharp`,
and `binMass_mode_ge_chebyshev`! -/
private lemma path_janson_delta_le {n m t ℓ b M : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hℓ : 3 ≤ ℓ) (hm_pos : 0 < m) (hb1 : 1 ≤ b) (ht_pos : 0 < t)
    (u v : Fin n) (eT : Fin M ≃ (Finset.univ : Finset (Fin m)).powersetCard ℓ)
    (q : Fin M → ℝ) (hq_nn : ∀ i : Fin M, 0 ≤ q i)
    (hq_le : ∀ i : Fin M, q i ≤ (((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = (eT i).1)).card : ℝ) /
      ((ℓ.factorial : ℝ) * (t : ℝ) ^ (ℓ - 1)))
    {w μ_0 S_0 : ℝ} (hw_pos : 0 < w)
    (hμ0_eq : μ_0 = w * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ)))
    (hS0_eq : S_0 = (1 / w) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j)
    (hμ_ge : μ_0 ≤ (∑ i : Fin M, q i) * ((b : ℝ) / (m : ℝ)) ^ ℓ) :
    let A : Fin M → Finset (Fin m) := fun i => (eT i).1
    let p_val : ℝ := (b : ℝ) / (m : ℝ)
    let μ_q : ℝ := ∑ i : Fin M, q i * ∏ _k ∈ A i, p_val
    let Δ_q : ℝ := ∑ i : Fin M,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
        q i * q j * ∏ _k ∈ A i ∪ A j, p_val
    Δ_q ≤ μ_q ^ 2 * S_0 / 2 := by
  intro A p_val μ_q Δ_q
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb1
  have ht_r : (0 : ℝ) < t := by exact_mod_cast ht_pos
  have hp_nn : 0 ≤ p_val := div_nonneg hb_r.le hm_r.le
  let allT : Finset (Finset (Fin m)) := Finset.univ.powersetCard ℓ
  let cntT (i : Fin M) : ℕ := ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = A i)).card
  let den : ℝ := (ℓ.factorial : ℝ) * (t : ℝ) ^ (ℓ - 1)
  have hden_pos : 0 < den := by positivity
  have hA_card : ∀ i : Fin M, (A i).card = ℓ := fun i => (mem_powersetCard.mp (eT i).2).2
  have hμ_eq : μ_q = (∑ i : Fin M, q i) * p_val ^ ℓ := by
    dsimp [μ_q]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_const, hA_card i]
  have hμ_pos : 0 < μ_0 := by rw [hμ0_eq]; positivity
  have hμq_ge : μ_0 ≤ μ_q := by rwa [hμ_eq]
  have hcoeff_eq : ∑ sz ∈ Finset.Ico 1 ℓ,
      (ℓ.choose sz : ℝ) * ((m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ)) * p_val ^ (ℓ - sz) =
      μ_0 * S_0 := by
    rw [hμ0_eq, hS0_eq]
    rw [show w * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ)) *
        (1 / w * ∑ j ∈ Finset.Ico 1 ℓ,
          (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j) =
        ((b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))) *
          ∑ j ∈ Finset.Ico 1 ℓ,
            (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j by
      field_simp [hw_pos.ne']]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun sz hsz => ?_
    have hsz_lt : sz < ℓ := (mem_Ico.mp hsz).2
    dsimp [p_val]; rw [div_pow]
    have hm_sp : (m : ℝ) ^ (ℓ - sz) = (m : ℝ) ^ (ℓ - 1 - sz) * (m : ℝ) := by
      rw [← pow_succ, show ℓ - 1 - sz + 1 = ℓ - sz by omega]
    have hb_sp : (b : ℝ) ^ ℓ = (b : ℝ) ^ (ℓ - sz) * (b : ℝ) ^ sz := by
      rw [← pow_add, show ℓ - sz + sz = ℓ by omega]
    rw [hm_sp, hb_sp]
    field_simp [hm_r.ne', hb_r.ne', show (0 : ℝ) < (ℓ.factorial : ℝ) by exact_mod_cast Nat.factorial_pos ℓ,
      show (0 : ℝ) < ((ℓ - sz).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (ℓ - sz)]
  have hsym_eq : 2 * Δ_q = ∑ i : Fin M,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
        q i * q j * ∏ k ∈ A i ∪ A j, p_val := by
    dsimp [Δ_q]
    have h1 : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * ∏ k ∈ A i ∪ A j, p_val =
        ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * ∏ k ∈ A i ∪ A j, p_val := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hd : Disjoint (A i) (A j) ↔ Disjoint (A j) (A i) := disjoint_comm
      by_cases h : i < j ∧ ¬ Disjoint (A i) (A j)
      · rw [if_pos h, if_pos ⟨h.1, hd.not.mp h.2⟩, Finset.union_comm]; ring
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, hd.not.mpr h'.2⟩)]
    have h2 : ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * ∏ k ∈ A i ∪ A j, p_val =
        (∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * ∏ k ∈ A i ∪ A j, p_val) +
        (∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => i < j ∧ ¬ Disjoint (A j) (A i)),
          q i * q j * ∏ k ∈ A i ∪ A j, p_val) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_union]
      · congr 1; ext j; simp only [mem_filter, mem_univ, true_and, mem_union]
        exact ⟨fun ⟨hne, hnd⟩ => (lt_or_gt_of_ne hne).imp (fun h => ⟨h, hnd⟩) (fun h => ⟨h, hnd⟩),
               fun h => h.elim (fun ⟨h, hnd⟩ => ⟨ne_of_lt h, hnd⟩) (fun ⟨h, hnd⟩ => ⟨ne_of_gt h, hnd⟩)⟩
      · rw [Finset.disjoint_left]; intro j ha hb
        have := (mem_filter.mp ha).2.1; have := (mem_filter.mp hb).2.1; omega
    linarith
  have hrow_ne : ∀ i : Fin M,
      ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
        q j * ∏ k ∈ A i ∪ A j, p_val ≤
      p_val ^ ℓ * ∑ sz ∈ Finset.Ico 1 ℓ,
        (ℓ.choose sz : ℝ) * ((m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ)) * p_val ^ (ℓ - sz) := by
    intro i
    let K_i := Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i))
    have hsum1 : ∑ j ∈ K_i, q j * ∏ k ∈ A i ∪ A j, p_val ≤
        ∑ sz ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard sz,
          ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j),
            ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) := by
      calc ∑ j ∈ K_i, q j * ∏ k ∈ A i ∪ A j, p_val
          = ∑ sz ∈ Finset.Ico 1 ℓ, ∑ j ∈ K_i.filter (fun j => (A i ∩ A j).card = sz),
              q j * ∏ k ∈ A i ∪ A j, p_val := by
              symm
              refine Finset.sum_fiberwise_of_maps_to (g := fun j : Fin M => (A i ∩ A j).card) ?_ _
              intro j hj
              have hne := (mem_filter.mp hj).2.1
              have hnd := (mem_filter.mp hj).2.2
              have hpos : 1 ≤ (A i ∩ A j).card := by
                rcases Finset.not_disjoint_iff.mp hnd with ⟨x, hx1, hx2⟩
                exact Finset.card_pos.mpr ⟨x, mem_inter.mpr ⟨hx2, hx1⟩⟩
              have hlt : (A i ∩ A j).card < ℓ := by
                by_contra hge; push Not at hge
                have heq1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hA_card i]; omega)
                have heq2 := Finset.eq_of_subset_of_card_le (heq1 ▸ Finset.inter_subset_right)
                  (by rw [hA_card i, hA_card j])
                exact hne (eT.injective (Subtype.ext heq2.symm))
              exact mem_Ico.mpr ⟨hpos, hlt⟩
        _ ≤ ∑ sz ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard sz,
              ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j),
                ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) := by
              refine Finset.sum_le_sum fun sz _ => ?_
              have hsub_sz : K_i.filter (fun j => (A i ∩ A j).card = sz) ⊆
                  ((A i).powersetCard sz).biUnion
                    fun S => Finset.univ.filter (fun j : Fin M => S ⊆ A j) := fun j hj =>
                mem_biUnion.mpr ⟨A i ∩ A j,
                  mem_powersetCard.mpr ⟨Finset.inter_subset_left, (mem_filter.mp hj).2⟩,
                  mem_filter.mpr ⟨mem_univ _, Finset.inter_subset_right⟩⟩
              calc ∑ j ∈ K_i.filter (fun j => (A i ∩ A j).card = sz),
                      q j * ∏ k ∈ A i ∪ A j, p_val
                  ≤ ∑ j ∈ K_i.filter (fun j => (A i ∩ A j).card = sz),
                      ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) :=
                      Finset.sum_le_sum fun j hj => by
                        have hc := (mem_filter.mp hj).2
                        rw [Finset.prod_const]
                        have hcu : (A i ∪ A j).card = 2 * ℓ - sz := by
                          have := Finset.card_union_add_card_inter (A i) (A j)
                          rw [hA_card i, hA_card j, hc] at this; omega
                        rw [hcu]
                        exact mul_le_mul_of_nonneg_right (hq_le j) (by positivity)
                _ ≤ ∑ j ∈ ((A i).powersetCard sz).biUnion
                      (fun S => Finset.univ.filter (fun j : Fin M => S ⊆ A j)),
                      ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) :=
                      Finset.sum_le_sum_of_subset_of_nonneg hsub_sz fun _ _ _ => by positivity
                _ ≤ ∑ S ∈ (A i).powersetCard sz,
                      ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j),
                        ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) :=
                    sum_biUnion_le_nonneg _ _ _ (fun _ => by positivity)
    calc ∑ j ∈ K_i, q j * ∏ k ∈ A i ∪ A j, p_val
        ≤ ∑ sz ∈ Finset.Ico 1 ℓ, ∑ S ∈ (A i).powersetCard sz,
            ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j),
              ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) := hsum1
      _ ≤ ∑ sz ∈ Finset.Ico 1 ℓ, ∑ _S ∈ (A i).powersetCard sz,
            ((m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ)) * p_val ^ (2 * ℓ - sz) := by
            refine Finset.sum_le_sum fun sz hsz => Finset.sum_le_sum fun S hS => ?_
            have hsd : ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), ((cntT j : ℝ) / den) * p_val ^ (2 * ℓ - sz) =
                (((∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), cntT j : ℕ) : ℝ) / den) * p_val ^ (2 * ℓ - sz) := by
              rw [← Finset.sum_mul]; congr 1
              simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, Nat.cast_sum]
            rw [hsd]
            have hS_card : S.card = sz := (mem_powersetCard.mp hS).2
            have hsz_lt : sz < ℓ := (mem_Ico.mp hsz).2
            have hsum_cnt : ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), cntT j ≤
                (ℓ.factorial / (ℓ - sz).factorial) * m ^ (ℓ - 1 - sz) * t ^ (ℓ - 1) := by
              have heq : ∑ j ∈ Finset.univ.filter (fun j : Fin M => S ⊆ A j), cntT j =
                  ((rainbowPathsUV c ℓ u v).filter (fun qp => S ⊆ pathColors c qp)).card := by
                rw [← Finset.card_biUnion]
                · congr 1; ext qp
                  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
                  exact ⟨fun ⟨_, hSj, hqp, hc⟩ => ⟨hqp, hc ▸ hSj⟩,
                    fun ⟨hqp, hSp⟩ => by
                      have hc := card_pathColors_of_rainbow (mem_filter.mp hqp).2.2.2
                      exact ⟨eT.symm ⟨pathColors c qp, mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩,
                        by simpa [A] using hSp, hqp, by simp [A]⟩⟩
                · intro j₁ _ j₂ _ hne; show Disjoint _ _
                  rw [Finset.disjoint_left]; intro qp h1 h2
                  exact hne (eT.injective (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))
              rw [heq]
              have hS_pos : 1 ≤ S.card := by rw [hS_card]; exact (mem_Ico.mp hsz).1
              have hS_lt : S.card < ℓ := by rw [hS_card]; exact hsz_lt
              have hcd := codegree_ell_path_le c hn u v S hS_pos hS_lt
              rw [hS_card] at hcd
              simpa [Nat.descFactorial_eq_div (by omega : sz ≤ ℓ)] using hcd
            have hdiv_cast : (((ℓ.factorial / (ℓ - sz).factorial) * m ^ (ℓ - 1 - sz) * t ^ (ℓ - 1) : ℕ) : ℝ) / den =
                (m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ) := by
              have hdvd := Nat.factorial_dvd_factorial (by omega : ℓ - sz ≤ ℓ)
              push_cast; rw [Nat.cast_div hdvd (by positivity)]
              dsimp [den]; field_simp [show (0 : ℝ) < (ℓ.factorial : ℝ) by exact_mod_cast Nat.factorial_pos ℓ,
                show (0 : ℝ) < ((ℓ - sz).factorial : ℝ) by exact_mod_cast Nat.factorial_pos (ℓ - sz),
                show (0 : ℝ) < (t : ℝ) ^ (ℓ - 1) by positivity]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [← hdiv_cast]
            exact div_le_div_of_nonneg_right (by exact_mod_cast hsum_cnt) hden_pos.le
      _ = p_val ^ ℓ * ∑ sz ∈ Finset.Ico 1 ℓ,
            (ℓ.choose sz : ℝ) * ((m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ)) *
              p_val ^ (ℓ - sz) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun sz hsz => ?_
            have hsz_lt : sz < ℓ := (mem_Ico.mp hsz).2
            rw [Finset.sum_const, Finset.card_powersetCard, hA_card i, nsmul_eq_mul,
              show 2 * ℓ - sz = ℓ + (ℓ - sz) by omega, pow_add]; ring
  have h2Δ : 2 * Δ_q ≤ μ_q * (μ_0 * S_0) := by
    rw [hsym_eq]
    calc ∑ i : Fin M, ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
            q i * q j * ∏ k ∈ A i ∪ A j, p_val
        = ∑ i : Fin M, q i * ∑ j ∈ Finset.univ.filter (fun j : Fin M => j ≠ i ∧ ¬ Disjoint (A j) (A i)),
            q j * ∏ k ∈ A i ∪ A j, p_val :=
            Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ i : Fin M, q i * (p_val ^ ℓ * ∑ sz ∈ Finset.Ico 1 ℓ,
            (ℓ.choose sz : ℝ) * ((m : ℝ) ^ (ℓ - 1 - sz) / ((ℓ - sz).factorial : ℝ)) * p_val ^ (ℓ - sz)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow_ne i) (hq_nn i)
      _ = μ_q * (μ_0 * S_0) := by rw [← Finset.sum_mul, ← hcoeff_eq, hμ_eq]; ring
  have hS0_nn : 0 ≤ S_0 := by
    rw [hS0_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => by positivity)
  have hmul : μ_q * (μ_0 * S_0) ≤ μ_q ^ 2 * S_0 := by
    have : μ_0 * S_0 ≤ μ_q * S_0 := mul_le_mul_of_nonneg_right hμq_ge hS0_nn
    have : μ_q * (μ_0 * S_0) ≤ μ_q * (μ_q * S_0) := mul_le_mul_of_nonneg_left this (hμ_pos.le.trans hμq_ge)
    linarith [show μ_q * (μ_q * S_0) = μ_q ^ 2 * S_0 by ring]
  linarith

theorem cycle_janson_master_bound_sharp {n m t k ℓ : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hℓ : 3 ≤ ℓ) (hr : 2 ≤ k - ℓ) (_hkm : k ≤ m + ℓ)
    (hb1 : 1 ≤ m - (k - ℓ))
    (ht : 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m) ≤ t)
    (hno : ¬ HasRainbow c (graphCycle k)) :
    let b := m - (k - ℓ)
    let w_lb : ℝ := 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))
    0 < w_lb →
    let μ_0 : ℝ := w_lb * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))
    let S_0 : ℝ := (1 / w_lb) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j
    let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
    (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)) ≤
      Real.log (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4) / 3) := by
  intro b w_lb hw_pos μ_0 S_0 Δ_0
  let r := k - ℓ
  have hrm : r ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hb_le : b ≤ m := Nat.sub_le _ _
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hℓm : ℓ ≤ m := by
    have : (ℓ : ℝ) ^ 2 / (m : ℝ) < 1 := by
      have : 0 ≤ (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by positivity
      dsimp [w_lb] at hw_pos; linarith
    have hlt_r : (ℓ : ℝ) ^ 2 < (m : ℝ) := (div_lt_one hm_r).mp this
    have hlt_n : ℓ * ℓ < m := by
      exact_mod_cast (show ((ℓ * ℓ : ℕ) : ℝ) < (m : ℝ) by push_cast; linarith [sq (ℓ : ℝ)])
    nlinarith
  have ht_pos : 0 < t := by
    have h1 : 1 ≤ r ^ 2 := by nlinarith
    have h2 : r ^ 2 ≤ r ^ 2 + (ℓ - 1) * (r - 1) * m := Nat.le_add_right _ _
    have h3 : 2 * (r ^ 2 + (ℓ - 1) * (r - 1) * m) ≤ t := ht
    omega
  have ht_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
  have hno' : ¬ HasRainbow c (graphCycle (r + ℓ)) := by rwa [show r + ℓ = k by omega]
  rcases exists_heavy_pair_rainbow_paths c hn hr (by omega) hrm ht hno' with
    ⟨u, v, huv, B_fam, hB_card, hB_avoid, hB_lb⟩
  let allT : Finset (Finset (Fin m)) := Finset.univ.powersetCard ℓ
  let M := allT.card
  let eT : Fin M ≃ allT := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let A : Fin M → Finset (Fin m) := fun i => (eT i).1
  have hA_card : ∀ i : Fin M, (A i).card = ℓ := fun i => (mem_powersetCard.mp (eT i).2).2
  let cntT (i : Fin M) : ℕ := ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = A i)).card
  let den : ℝ := (ℓ.factorial : ℝ) * (t : ℝ) ^ (ℓ - 1)
  have hden_pos : 0 < den := by positivity
  let q : Fin M → ℝ := fun i => (cntT i : ℝ) / den
  have hq : ∀ i : Fin M, 0 ≤ q i ∧ q i ≤ 1 := fun i =>
    ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le,
     (div_le_one hden_pos).mpr (by
       have hnat := card_pathsUV_with_colorSet_le c hn (by omega) u v (A i) (hA_card i)
       have hr : (cntT i : ℝ) ≤ ((ℓ.factorial * t ^ (ℓ - 1) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
       simpa [den, Nat.cast_mul, Nat.cast_pow] using hr)⟩
  let p_val : ℝ := (b : ℝ) / (m : ℝ)
  have hp_pos : 0 < p_val := div_pos hb_r hm_r
  have hp : ∀ _ : Fin m, 0 ≤ p_val ∧ p_val ≤ 1 := fun _ =>
    ⟨hp_pos.le, (div_le_one hm_r).mpr (by exact_mod_cast hb_le)⟩
  have hmode_lb := binMass_mode_ge_chebyshev hm_pos hb1 hb_le
  have hmode_pos : 0 < binMass m b b := lt_of_lt_of_le (by positivity) hmode_lb
  have hratio_lb : (1 : ℝ) / (2 * (m : ℝ)) ≤ (B_fam.card : ℝ) / (m.choose b : ℝ) := by
    have hch_pos : (0 : ℝ) < (m.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb_le
    rw [div_le_div_iff₀ (by positivity) hch_pos]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (m : ℝ))).mp hB_lb
    linarith
  have havoid_q : ∀ B ∈ B_fam, ∀ i : Fin M, 0 < q i → ¬ A i ⊆ B := by
    intro B hB i hqi hsub
    have hcnt_pos : 0 < cntT i := by
      by_contra h0; push Not at h0
      have hc0 : cntT i = 0 := by omega
      simp [q, hc0] at hqi
    rcases Finset.card_pos.mp hcnt_pos with ⟨qp, hqp⟩
    have hqp_mem := mem_filter.mp hqp
    exact hB_avoid B hB qp hqp_mem.1 (by rw [hqp_mem.2]; exact hsub)
  have hprob_lb : (3 : ℝ) / (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4)) ≤
      prodProb (fun _ : Fin m => p_val) (allAvoidSupp A q) := by
    have hstep := card_avoid_subsets_le_div_binMass hm_pos hb_le A q B_fam hB_card havoid_q
    have hl : (3 : ℝ) / (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4)) =
        (3 / (16 * Real.sqrt (b : ℝ) + 4)) * (1 / (2 * (m : ℝ))) := by field_simp
    rw [hl]
    exact (mul_le_mul hmode_lb hratio_lb (by positivity) hmode_pos.le).trans hstep
  have hprob_ub := janson_ineq_weighted_sharp hp A hq
  -- Lower bound μ_q ≥ μ_0 and upper bound Δ_q ≤ μ_q^2 * S_0 / 2.
  let μ_q := ∑ i : Fin M, q i * ∏ k ∈ A i, p_val
  let Δ_q := ∑ i : Fin M,
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
      q i * q j * ∏ k ∈ A i ∪ A j, p_val
  have hsum_q : w_lb * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) ≤ ∑ i : Fin M, q i := by
    have htot_eq : ∑ i : Fin M, cntT i = (rainbowPathsUV c ℓ u v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext qp
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, hqp, _⟩; exact hqp
        · intro hqp
          have hc : (pathColors c qp).card = ℓ := card_pathColors_of_rainbow (mem_filter.mp hqp).2.2.2
          have hmem : pathColors c qp ∈ allT := mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩
          exact ⟨eT.symm ⟨pathColors c qp, hmem⟩, hqp, by simp [A]⟩
      · intro i₁ _ i₂ _ hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro qp h1 h2
        have heq : A i₁ = A i₂ := (mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2
        exact hne (eT.injective (Subtype.ext heq))
    have hlb := card_rainbowPathsUV_lb c hn hℓ hℓm huv
    have hlb_r : w_lb * (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) ≤ ((rainbowPathsUV c ℓ u v).card : ℝ) := by
      have hm_pow : (m : ℝ) ^ (ℓ - 1) = (m : ℝ) * (m : ℝ) ^ (ℓ - 2) := by
        conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
      have ht_pow : (t : ℝ) ^ (ℓ - 1) = (t : ℝ) * (t : ℝ) ^ (ℓ - 2) := by
        conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
      have hlb_cast : (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) ≤
          ((rainbowPathsUV c ℓ u v).card : ℝ) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by
        exact_mod_cast hlb
      have hw_eq : w_lb * (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) =
          (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) -
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) -
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by
        dsimp [w_lb]; rw [hm_pow, ht_pow]; field_simp [hm_r.ne', ht_r.ne']
      linarith
    have hsum_eq : ∑ i : Fin M, q i = ((rainbowPathsUV c ℓ u v).card : ℝ) / den := by
      dsimp [q]; rw [← Finset.sum_div, ← Nat.cast_sum, htot_eq]
    rw [hsum_eq]
    have h1 : w_lb * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) =
        (w_lb * (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1)) / den := by
      dsimp [den]; field_simp [hden_pos.ne']
    rw [h1]
    exact div_le_div_of_nonneg_right hlb_r hden_pos.le
  have hμ_eq : μ_q = (∑ i : Fin M, q i) * p_val ^ ℓ := by
    dsimp [μ_q]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_const, hA_card i]
  have hμ_ge : μ_0 ≤ μ_q := by
    rw [hμ_eq]
    have hpow : (w_lb * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ)) * p_val ^ ℓ = μ_0 := by
      dsimp [p_val, μ_0]
      have hm_p : (m : ℝ) ^ ℓ = (m : ℝ) * (m : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      rw [div_pow, hm_p]
      field_simp [hm_r.ne']
    rw [← hpow]
    exact mul_le_mul_of_nonneg_right hsum_q (by positivity)
  have hW_pos : 0 < ∑ i : Fin M, q i := lt_of_lt_of_le (by positivity) hsum_q
  have hμ_pos : 0 < μ_0 := by positivity
  have hμq_pos : 0 < μ_q := hμ_pos.trans_le hμ_ge
  -- Upper bound Δ_q via `path_janson_delta_le`.
  have hΔ_le : Δ_q ≤ μ_q ^ 2 * S_0 / 2 :=
    path_janson_delta_le c hn hℓ hm_pos hb1 ht_pos u v eT q
      (fun i => (hq i).1) (fun _ => le_rfl) hw_pos rfl rfl (by rw [← hμ_eq]; exact hμ_ge)
  have hS0_pos : 0 < S_0 := mul_pos (by positivity)
    (Finset.sum_pos (fun j hj => by
      have hjl : j < ℓ := (mem_Ico.mp hj).2
      have hc : (0 : ℝ) < (ℓ.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjl.le
      have hf1 : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      have hf2 : (0 : ℝ) < ((ℓ - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (ℓ - j)
      positivity) ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)
  have hE_mono := janson_two_branch_mono hμ_pos hμ_ge hS0_pos rfl
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq i).1 (hq j).1) (Finset.prod_nonneg fun k _ => (hp k).1))
    hΔ_le
  have hcomb : (3 : ℝ) / (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4)) ≤
      Real.exp (-(if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0))) :=
    hprob_lb.trans (hprob_ub.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlog := Real.log_le_log (by positivity) hcomb
  rw [Real.log_exp] at hlog
  have hinv : Real.log ((3 : ℝ) / (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4))) =
      -Real.log (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4) / 3) := by
    rw [show (3 : ℝ) / (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4)) =
        (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4) / 3)⁻¹ by field_simp, Real.log_inv]
  linarith

/-! ### 4. Headline 1: Compressed Polylog Law `O((ln k)³ / (ln ln k)²)` -/

private lemma exp_one_ge_27_10 : (27 / 10 : ℝ) ≤ Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma three_mul_le_exp {x : ℝ} (hx : 4 ≤ x) : 3 * x ≤ Real.exp x := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := exp_one_ge_27_10
  have h4 : (12 : ℝ) ≤ Real.exp 4 := by
    have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (12 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
      _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
  have hd : 1 + (x - 4) ≤ Real.exp (x - 4) := by
    have h := Real.add_one_le_exp (x - 4)
    linarith
  have hexp : Real.exp x = Real.exp 4 * Real.exp (x - 4) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]
  calc 3 * x ≤ 12 * (1 + (x - 4)) := by linarith
    _ ≤ Real.exp 4 * Real.exp (x - 4) := mul_le_mul h4 hd (by linarith) (Real.exp_pos 4).le

private lemma three_L_add_six_div_w {L w : ℝ} (hL : 69 / 10 ≤ L) (hw : 4 / 5 ≤ w) :
    (3 * L + 6) / w ≤ 5 * L := by
  have hw_pos : 0 < w := by linarith
  have hmul : 3 * L + 6 ≤ 5 * L * w := by
    calc 3 * L + 6 ≤ 4 * L := by linarith
      _ = 5 * L * (4 / 5) := by ring
      _ ≤ 5 * L * w := mul_le_mul_of_nonneg_left hw (by linarith)
  exact (div_le_iff₀ hw_pos).mpr hmul

private lemma five_L_le_exp {L : ℝ} (hL : 0 < L) : 5 * L ≤ Real.exp (L / 2 + 2) := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := exp_one_ge_27_10
  have h10 : (10 : ℝ) ≤ Real.exp 3 := by
    have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hpow]
    calc (10 : ℝ) ≤ (27 / 10 : ℝ) ^ 3 := by norm_num
      _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
  have hs := Real.log_le_sub_one_of_pos (div_pos hL (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hL.ne' (by norm_num)] at hs
  have hlog10 : Real.log (10 : ℝ) ≤ 3 :=
    (Real.log_le_iff_le_exp (by norm_num)).mpr h10
  have heq : Real.log (5 * L) = Real.log 10 + Real.log (L / 2) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; ring
  have hsub : Real.log (5 * L) ≤ L / 2 + 2 := by
    rw [heq, Real.log_div hL.ne' (by norm_num)]
    linarith [hlog10, hs]
  exact (Real.log_le_iff_le_exp (by positivity)).mp hsub

private lemma polylog_log_den_lt {mr L w : ℝ} {ℓ : ℕ}
    (hm_pos : 0 < mr) (hL_eq : L = Real.log mr) (hL_ge : 69 / 10 ≤ L)
    (hw_ge : 4 / 5 ≤ w) (hℓ4 : 4 ≤ ℓ) :
    Real.log (3 * (ℓ : ℝ) * mr * (3 * L + 6) / w) < (3 / 2 : ℝ) * L + 3 * (ℓ : ℝ) := by
  have hL_pos : 0 < L := by linarith
  have hw_pos : 0 < w := by linarith
  have hℓr : (4 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ4
  have h1 : 3 * (ℓ : ℝ) ≤ Real.exp (ℓ : ℝ) := three_mul_le_exp hℓr
  have h2 : (3 * L + 6) / w ≤ 5 * L := three_L_add_six_div_w hL_ge hw_ge
  have h3 : 5 * L ≤ Real.exp (L / 2 + 2) := five_L_le_exp hL_pos
  have h12 : 3 * (ℓ : ℝ) * mr ≤ Real.exp (ℓ : ℝ) * Real.exp L := by
    rw [hL_eq, Real.exp_log hm_pos]
    exact mul_le_mul_of_nonneg_right h1 hm_pos.le
  have harg : 3 * (ℓ : ℝ) * mr * (3 * L + 6) / w ≤ Real.exp ((3 / 2 : ℝ) * L + (ℓ : ℝ) + 2) := by
    calc 3 * (ℓ : ℝ) * mr * (3 * L + 6) / w
        = (3 * (ℓ : ℝ) * mr) * ((3 * L + 6) / w) := by ring
      _ ≤ (Real.exp (ℓ : ℝ) * Real.exp L) * Real.exp (L / 2 + 2) :=
          mul_le_mul h12 (h2.trans h3) (by positivity) (by positivity)
      _ = Real.exp ((3 / 2 : ℝ) * L + (ℓ : ℝ) + 2) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hl := (Real.log_le_log (by positivity) harg).trans_eq (Real.log_exp _)
  linarith

private lemma polylog_S0_le {br w S_0 : ℝ} {ℓ : ℕ}
    (hbr_pos : 0 < br) (hw_pos : 0 < w) (hℓ4 : 4 ≤ ℓ)
    (hℓ2_div_br : (ℓ : ℝ) ^ 2 / br ≤ 1 / 40)
    (hS_eq : S_0 = (1 / w) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j) :
    S_0 ≤ (1 / w) * ((40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 / br)) := by
  let qv : ℝ := (ℓ : ℝ) ^ 2 / br
  have hqv_nn : 0 ≤ qv := by positivity
  have hterm : ∀ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j ≤ qv ^ j := by
    intro j hj
    have hjl : j < ℓ := (mem_Ico.mp hj).2
    have hdesc : (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) ≤ (ℓ : ℝ) ^ j := by
      have hd_nat : ℓ.descFactorial j ≤ ℓ ^ j := Nat.descFactorial_le_pow ℓ j
      have hd_eq : ℓ.descFactorial j = ℓ.factorial / (ℓ - j).factorial :=
        Nat.descFactorial_eq_div (by omega)
      have hcast : ((ℓ.factorial / (ℓ - j).factorial : ℕ) : ℝ) =
          (ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ) :=
        Nat.cast_div (Nat.factorial_dvd_factorial (by omega)) (by positivity)
      rw [← hcast, ← hd_eq]; exact_mod_cast hd_nat
    have hch : (ℓ.choose j : ℝ) ≤ (ℓ : ℝ) ^ j := by
      have hch_nat : ℓ.choose j ≤ ℓ.descFactorial j := by
        have := Nat.descFactorial_eq_factorial_mul_choose ℓ j
        have := Nat.factorial_pos j; nlinarith
      exact_mod_cast hch_nat.trans (Nat.descFactorial_le_pow ℓ j)
    have hprod := mul_le_mul hch hdesc (by positivity) (by positivity)
    calc (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j
        ≤ ((ℓ : ℝ) ^ j * (ℓ : ℝ) ^ j) / br ^ j :=
          div_le_div_of_nonneg_right hprod (by positivity)
      _ = qv ^ j := by
          dsimp [qv]; rw [div_pow, show (ℓ : ℝ) ^ 2 = (ℓ : ℝ) * (ℓ : ℝ) by ring, mul_pow]
  have hgeom : ∑ j ∈ Finset.Ico 1 ℓ, qv ^ j ≤ (40 / 39 : ℝ) * qv := by
    have hsub : ∑ j ∈ Finset.Ico 1 ℓ, qv ^ j = qv * ∑ i ∈ Finset.range (ℓ - 1), qv ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ => j - 1)
        (fun j hj => mem_range.mpr (by have := mem_Ico.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h => by have := mem_Ico.mp hj₁; have := mem_Ico.mp hj₂; omega)
        (fun i hi => ⟨i + 1, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hi; omega⟩, by omega⟩)
        (fun j hj => by
          have hj1 : 1 ≤ j := (mem_Ico.mp hj).1
          change qv ^ j = qv * qv ^ (j - 1)
          conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ, mul_comm])
    rw [hsub]
    have hgs : ∑ i ∈ Finset.range (ℓ - 1), qv ^ i ≤ 40 / 39 := by
      have hsum_id : (1 - qv) * ∑ i ∈ Finset.range (ℓ - 1), qv ^ i = 1 - qv ^ (ℓ - 1) := by
        linarith [geom_sum_mul qv (ℓ - 1)]
      have : 0 ≤ qv ^ (ℓ - 1) := by positivity
      nlinarith [show qv ≤ 1 / 40 from hℓ2_div_br]
    nlinarith
  rw [hS_eq]
  exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hterm).trans hgeom) (by positivity)

private lemma polylog_log_ratio_gt {mr br L w : ℝ} {ℓ : ℕ}
    (hm_pos : 0 < mr) (hbr_pos : 0 < br) (hL_eq : L = Real.log mr) (hL_ge : 69 / 10 ≤ L)
    (hw_ge : 4 / 5 ≤ w) (hℓ4 : 4 ≤ ℓ)
    (hlog_num : (3 / 2 : ℝ) * L + 3 * (ℓ : ℝ) ≤ Real.log ((Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ)) :
    3 * L + 6 < w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr) := by
  have hw_pos : 0 < w := by linarith
  have hL_pos : 0 < L := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hlog_den : Real.log (3 * (ℓ : ℝ) * mr * (3 * L + 6) / w) < (3 / 2 : ℝ) * L + 3 * (ℓ : ℝ) :=
    polylog_log_den_lt hm_pos hL_eq hL_ge hw_ge hℓ4
  have h36 : (0 : ℝ) < 3 * L + 6 := by positivity
  have hratio_eq :
      (w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr)) / (3 * L + 6) =
      (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr * (3 * L + 6) / w) := by
    field_simp [hw_pos.ne', hℓ_pos.ne', hm_pos.ne', h36.ne']
  have hl1 : Real.log (w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr)) - Real.log (3 * L + 6) =
      Real.log ((Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ) - Real.log (3 * (ℓ : ℝ) * mr * (3 * L + 6) / w) := by
    rw [← Real.log_div (by positivity) h36.ne', hratio_eq,
      Real.log_div (by positivity) (by positivity)]
  have hlt_log : Real.log (3 * L + 6) < Real.log (w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr)) := by
    linarith
  exact (Real.log_lt_log_iff h36 (by positivity)).mp hlt_log

private lemma exp_four_ge_12 : (12 : ℝ) ≤ Real.exp 4 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := exp_one_ge_27_10
  have hpow : Real.exp 4 = (Real.exp 1) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (12 : ℝ) ≤ (27 / 10 : ℝ) ^ 4 := by norm_num
    _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4

private lemma exp_three_ge_10 : (10 : ℝ) ≤ Real.exp 3 := by
  have he : (27 / 10 : ℝ) ≤ Real.exp 1 := exp_one_ge_27_10
  have hpow : Real.exp 3 = (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [hpow]
  calc (10 : ℝ) ≤ (27 / 10 : ℝ) ^ 3 := by norm_num
    _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3

private lemma log_1000_ge : (69 / 10 : ℝ) ≤ Real.log (1000 : ℝ) := by
  rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 1000)]
  have he : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (69 / 10 : ℝ) ^ 10 = (Real.exp 1) ^ 69 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have hle : Real.exp (69 / 10 : ℝ) ^ 10 ≤ (1000 : ℝ) ^ 10 := by
    rw [hpow]
    have h23 : (2719 / 1000 : ℝ) ^ 23 ≤ 996 * 10 ^ 7 := by norm_num
    calc (Real.exp 1) ^ 69 ≤ (2719 / 1000 : ℝ) ^ 69 :=
          pow_le_pow_left₀ (Real.exp_pos 1).le he 69
      _ = ((2719 / 1000 : ℝ) ^ 23) ^ 3 := by rw [← pow_mul]
      _ ≤ (996 * 10 ^ 7 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h23 3
      _ ≤ (1000 : ℝ) ^ 10 := by norm_num
  by_contra hgt; push Not at hgt
  have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 1000) (by decide : 10 ≠ 0)
  linarith

private lemma log_rhs_le_compressed {mr br L : ℝ}
    (hm_r : (1000 : ℝ) ≤ mr) (hbr_le : br ≤ mr) (hL_eq : L = Real.log mr) :
    Real.log (2 * mr * (16 * Real.sqrt br + 4) / 3) ≤ (3 / 2 : ℝ) * L + 3 := by
  have hm_pos : 0 < mr := by linarith
  have hsq : Real.sqrt br ≤ Real.sqrt mr := Real.sqrt_le_sqrt hbr_le
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt mr := by
    rw [Real.le_sqrt (by norm_num) hm_pos.le]; linarith
  have harg : 2 * mr * (16 * Real.sqrt br + 4) / 3 ≤ Real.exp 3 * mr * Real.sqrt mr := by
    have he3 : (14 : ℝ) ≤ Real.exp 3 := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      calc (14 : ℝ) ≤ (27 / 10 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he 3
    have h1 : 2 * (16 * Real.sqrt br + 4) / 3 ≤ 14 * Real.sqrt mr := by linarith
    calc 2 * mr * (16 * Real.sqrt br + 4) / 3
        = mr * (2 * (16 * Real.sqrt br + 4) / 3) := by ring
      _ ≤ mr * (14 * Real.sqrt mr) := mul_le_mul_of_nonneg_left h1 hm_pos.le
      _ ≤ mr * (Real.exp 3 * Real.sqrt mr) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he3 (by positivity)) hm_pos.le
      _ = Real.exp 3 * mr * Real.sqrt mr := by ring
  calc Real.log (2 * mr * (16 * Real.sqrt br + 4) / 3)
      ≤ Real.log (Real.exp 3 * mr * Real.sqrt mr) := Real.log_le_log (by positivity) harg
    _ = Real.log (Real.exp 3 * mr) + Real.log (Real.sqrt mr) :=
        Real.log_mul (by positivity) (by positivity)
    _ = Real.log (Real.exp 3) + Real.log mr + Real.log mr / 2 := by
        rw [Real.log_mul (Real.exp_pos 3).ne' hm_pos.ne', Real.log_sqrt hm_pos.le]
    _ = (3 / 2 : ℝ) * L + 3 := by rw [Real.log_exp, ← hL_eq]; ring

private lemma polylog_compressed_real_contradiction {ℓ : ℕ} {mr br L ll w S_0 : ℝ}
    (hm_r : (1000 : ℝ) ≤ mr) (hL_eq : L = Real.log mr) (hll_eq : ll = Real.log L)
    (hbr_le : br ≤ mr) (hℓ4 : 4 ≤ ℓ)
    (hℓ_lb : L / ll ≤ (ℓ : ℝ))
    (hℓ_ub : (ℓ : ℝ) ≤ max 4 (L / ll + 1))
    (hb : 12 * L ^ 3 / ll ^ 2 ≤ br)
    (hw_ge : (4 / 5 : ℝ) ≤ w)
    (hS_eq : S_0 = (1 / w) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / br ^ j)
    (hmaster :
      let μ_0 : ℝ := w * br ^ ℓ / (mr * (ℓ.factorial : ℝ))
      let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
      (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)) ≤
        Real.log (2 * mr * (16 * Real.sqrt br + 4) / 3)) : False := by
  let μ_0 : ℝ := w * br ^ ℓ / (mr * (ℓ.factorial : ℝ))
  let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
  have hm_pos : 0 < mr := by linarith
  have hL_ge : (69 / 10 : ℝ) ≤ L := by
    rw [hL_eq]; exact log_1000_ge.trans (Real.log_le_log (by norm_num) hm_r)
  have hL_pos : 0 < L := by linarith
  have hll_ge : (19 / 10 : ℝ) ≤ ll := by
    rw [hll_eq]
    have h1 : Real.exp (19 / 10 : ℝ) ≤ 69 / 10 := by
      have he : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
      have hpow : Real.exp (19 / 10 : ℝ) ^ 10 = (Real.exp 1) ^ 19 := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
      have hle : Real.exp (19 / 10 : ℝ) ^ 10 ≤ (69 / 10 : ℝ) ^ 10 := by
        rw [hpow]
        calc (Real.exp 1) ^ 19 ≤ (2719 / 1000 : ℝ) ^ 19 :=
              pow_le_pow_left₀ (Real.exp_pos 1).le he 19
          _ ≤ (69 / 10 : ℝ) ^ 10 := by norm_num
      by_contra hgt; push Not at hgt
      have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 69 / 10) (by decide : 10 ≠ 0)
      linarith
    exact ((Real.le_log_iff_exp_le hL_pos).mpr (h1.trans hL_ge))
  have hll_pos : 0 < ll := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hbr_pos : 0 < br := lt_of_lt_of_le (by positivity) hb
  have hw_pos : 0 < w := by linarith
  have hrhs_le : Real.log (2 * mr * (16 * Real.sqrt br + 4) / 3) ≤ (3 / 2 : ℝ) * L + 3 :=
    log_rhs_le_compressed hm_r hbr_le hL_eq
  have hL_div_ll_ge3 : (3 : ℝ) ≤ L / ll := by
    rw [le_div_iff₀ hll_pos, hll_eq]
    have h1 : Real.log (L / (69 / 10)) ≤ L / (69 / 10) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
    have hlog69 : Real.log (69 / 10 : ℝ) ≤ 2 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
      nlinarith
    linarith
  have hℓ_tight : (ℓ : ℝ) ≤ (4 / 3 : ℝ) * (L / ll) :=
    hℓ_ub.trans (max_le (by linarith) (by linarith))
  have hℓ_sq : (ℓ : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * (L ^ 2 / ll ^ 2) := by
    have hp := pow_le_pow_left₀ hℓ_pos.le hℓ_tight 2
    rw [mul_pow, div_pow] at hp; exact hp.trans_eq (by ring)
  have hq_strict : (ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br < 30 / 100 := by
    have h1 : (ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br ≤
        (ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / (12 * L ^ 3 / ll ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hb
    refine lt_of_le_of_lt h1 ?_
    rw [div_lt_iff₀ (by positivity)]
    have hrhs_s : (3 / 2 : ℝ) * L + 3 ≤ 2 * L := by linarith
    have hm1 : (ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) ≤
        (16 / 9 : ℝ) * (L ^ 2 / ll ^ 2) * (2 * L) :=
      mul_le_mul hℓ_sq hrhs_s (by positivity) (by positivity)
    have hsimp : (16 / 9 : ℝ) * (L ^ 2 / ll ^ 2) * (2 * L) =
        (32 / 9 : ℝ) * (L ^ 3 / ll ^ 2) := by field_simp [hll_pos.ne']; ring
    rw [hsimp] at hm1
    have hpos_t : 0 < L ^ 3 / ll ^ 2 := by positivity
    have hcoeff : (32 / 9 : ℝ) < (30 / 100 : ℝ) * 12 := by norm_num
    have hlt := mul_lt_mul_of_pos_right hcoeff hpos_t
    linarith [show (30 / 100 : ℝ) * (12 * L ^ 3 / ll ^ 2) = (30 / 100 : ℝ) * 12 * (L ^ 3 / ll ^ 2) by ring]
  have hℓ2_div_br : (ℓ : ℝ) ^ 2 / br ≤ 1 / 40 := by
    have hrhs_ge : (13 : ℝ) ≤ (3 / 2 : ℝ) * L + 3 := by linarith
    have hle1 : (ℓ : ℝ) ^ 2 / br * 13 ≤ (ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br := by
      rw [show (ℓ : ℝ) ^ 2 / br * 13 = (ℓ : ℝ) ^ 2 * 13 / br by ring]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrhs_ge (by positivity)) hbr_pos.le
    have h13 : (ℓ : ℝ) ^ 2 / br * 13 < 30 / 100 := lt_of_le_of_lt hle1 hq_strict
    linarith
  have hS0_le : S_0 ≤ (1 / w) * ((40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 / br)) :=
    polylog_S0_le hbr_pos hw_pos hℓ4 hℓ2_div_br hS_eq
  have hμ0_pos : 0 < μ_0 := by
    dsimp [μ_0]; have : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    positivity
  have hS0_pos : 0 < S_0 := by
    rw [hS_eq]; apply mul_pos (by positivity)
    exact Finset.sum_pos (fun j hj => by
      have hjl : j < ℓ := (mem_Ico.mp hj).2
      have hc : (0 : ℝ) < (ℓ.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjl.le
      have hf1 : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      have hf2 : (0 : ℝ) < ((ℓ - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (ℓ - j)
      positivity) ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hquad_gt : (3 / 2 : ℝ) * L + 3 < μ_0 ^ 2 / (4 * Δ_0) := by
    have hsimp : μ_0 ^ 2 / (4 * Δ_0) = 1 / (2 * S_0) := by
      dsimp [Δ_0]; field_simp [hμ0_pos.ne', hS0_pos.ne']; norm_num
    rw [hsimp]
    have h2S : 2 * S_0 < 1 / ((3 / 2 : ℝ) * L + 3) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : 2 * S_0 * ((3 / 2 : ℝ) * L + 3) ≤
          2 * (1 / w) * (40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br) := by
        have := mul_le_mul_of_nonneg_right hS0_le (by positivity : (0 : ℝ) ≤ 2 * ((3 / 2 : ℝ) * L + 3))
        have hrew : (1 / w) * ((40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 / br)) * (2 * ((3 / 2 : ℝ) * L + 3)) =
            2 * (1 / w) * (40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br) := by ring
        linarith
      have hinvw : 1 / w ≤ 5 / 4 := (div_le_iff₀ hw_pos).mpr (by linarith)
      have h2 : 2 * (1 / w) * (40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br) ≤
          2 * (5 / 4 : ℝ) * (40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : 2 * (5 / 4 : ℝ) * (40 / 39 : ℝ) * ((ℓ : ℝ) ^ 2 * ((3 / 2 : ℝ) * L + 3) / br) < 1 := by
        have hmul := mul_lt_mul_of_pos_left hq_strict (by norm_num : (0 : ℝ) < 100 / 39)
        linarith
      linarith
    exact (lt_div_iff₀ (by positivity)).mpr (by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < (3 / 2 : ℝ) * L + 3)).mp h2S
      linarith)
  have hμ0_gt : 3 * L + 6 < μ_0 := by
    have hfl : (ℓ.factorial : ℝ) ≤ 3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ :=
      factorial_le_stirling_elem (by omega)
    have hμ_st : w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr) ≤ μ_0 := by
      dsimp [μ_0]
      have hrew : w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr) =
          w * br ^ ℓ / (mr * (3 * (ℓ : ℝ) * ((ℓ : ℝ) / Real.exp 1) ^ ℓ)) := by
        have h1 : (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ = br ^ ℓ / ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by
          rw [← div_pow]; congr 1
          field_simp [hℓ_pos.ne', (Real.exp_pos 1).ne']
        rw [h1]
        have hpos_div : (0 : ℝ) < ((ℓ : ℝ) / Real.exp 1) ^ ℓ := by positivity
        field_simp [hpos_div.ne', hℓ_pos.ne', hm_pos.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hfl hm_pos.le)
    have hbase_ge : 24 * L ^ 2 / ll ≤ Real.exp 1 * br / (ℓ : ℝ) := by
      have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h1 : 9 * L ^ 2 / ll ≤ br / (ℓ : ℝ) := by
        rw [div_le_div_iff₀ hll_pos hℓ_pos]
        have hm1 := mul_le_mul_of_nonneg_left hℓ_tight (by positivity : (0 : ℝ) ≤ 9 * L ^ 2)
        have hrew : 9 * L ^ 2 * ((4 / 3 : ℝ) * (L / ll)) = 12 * L ^ 3 / ll := by ring
        rw [hrew] at hm1
        calc 9 * L ^ 2 * (ℓ : ℝ) ≤ 12 * L ^ 3 / ll := hm1
          _ = (12 * L ^ 3 / ll ^ 2) * ll := by field_simp [hll_pos.ne']
          _ ≤ br * ll := mul_le_mul_of_nonneg_right hb hll_pos.le
      calc 24 * L ^ 2 / ll ≤ (27 / 10 : ℝ) * (9 * L ^ 2 / ll) := by
              have hnn : 0 ≤ L ^ 2 / ll := by positivity
              have heq : (27 / 10 : ℝ) * (9 * L ^ 2 / ll) = (243 / 10 : ℝ) * (L ^ 2 / ll) := by ring
              have heq2 : 24 * L ^ 2 / ll = 24 * (L ^ 2 / ll) := by ring
              linarith
        _ ≤ Real.exp 1 * (br / (ℓ : ℝ)) := mul_le_mul he h1 (by positivity) (Real.exp_pos 1).le
        _ = Real.exp 1 * br / (ℓ : ℝ) := by ring
    have hlog_base : (3 / 2 : ℝ) * ll + 3 ≤ Real.log (Real.exp 1 * br / (ℓ : ℝ)) := by
      have h1 : Real.log (24 * L ^ 2 / ll) ≤ Real.log (Real.exp 1 * br / (ℓ : ℝ)) :=
        Real.log_le_log (by positivity) hbase_ge
      have hsplit : Real.log (24 * L ^ 2 / ll) = Real.log 24 + 2 * ll - Real.log ll := by
        rw [Real.log_div (by positivity) hll_pos.ne', Real.log_mul (by norm_num) (by positivity),
          Real.log_pow, ← hll_eq]; push_cast; ring
      have hlog24 : (3 : ℝ) ≤ Real.log 24 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        have he : Real.exp 1 ≤ 2719 / 1000 := by linarith [Real.exp_one_lt_d9]
        rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
        calc (Real.exp 1) ^ 3 ≤ (2719 / 1000 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
          _ ≤ 24 := by norm_num
      have hlogll : Real.log ll ≤ ll / 2 := by
        have hsub := Real.log_le_sub_one_of_pos (div_pos hll_pos (by norm_num : (0 : ℝ) < 2))
        rw [Real.log_div hll_pos.ne' (by norm_num)] at hsub
        linarith [Real.log_two_lt_d9]
      linarith
    have hlog_num : (3 / 2 : ℝ) * L + 3 * (ℓ : ℝ) ≤
        Real.log ((Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ) := by
      rw [Real.log_pow]
      have h1 : (ℓ : ℝ) * ((3 / 2 : ℝ) * ll + 3) ≤ (ℓ : ℝ) * Real.log (Real.exp 1 * br / (ℓ : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_base hℓ_pos.le
      have h2 : L ≤ (ℓ : ℝ) * ll := by rwa [div_le_iff₀ hll_pos] at hℓ_lb
      calc (3 / 2 : ℝ) * L + 3 * (ℓ : ℝ)
          ≤ (3 / 2 : ℝ) * ((ℓ : ℝ) * ll) + 3 * (ℓ : ℝ) := by linarith
        _ = (ℓ : ℝ) * ((3 / 2 : ℝ) * ll + 3) := by ring
        _ ≤ (ℓ : ℝ) * Real.log (Real.exp 1 * br / (ℓ : ℝ)) := h1
    have hlt_r : 3 * L + 6 < w * (Real.exp 1 * br / (ℓ : ℝ)) ^ ℓ / (3 * (ℓ : ℝ) * mr) :=
      polylog_log_ratio_gt hm_pos hbr_pos hL_eq hL_ge hw_ge hℓ4 hlog_num
    exact hlt_r.trans_le hμ_st
  dsimp only at hmaster
  by_cases hbr2 : 2 * Δ_0 ≤ μ_0
  · rw [if_pos hbr2] at hmaster
    change μ_0 - Δ_0 ≤ _ at hmaster
    linarith only [hmaster, hrhs_le, hμ0_gt, hbr2]
  · rw [if_neg hbr2] at hmaster
    change μ_0 ^ 2 / (4 * Δ_0) ≤ _ at hmaster
    linarith only [hmaster, hrhs_le, hquad_gt]


/-- **Headline 1 — Compressed Polylogarithmic Cycle Slack Law (`O((ln k)³ / (ln ln k)²)`):**
For ALL `k, m, t : ℕ` with `1000 ≤ m`, `ℓ := max 4 ⌈ln m / ln ln m⌉`, `ℓ + 1 < k ≤ m + ℓ`,
`12 * (ln m)³ / (ln ln m)² ≤ m - (k - ℓ)`, and `6 * ℓ * m² ≤ t`, every balanced `m`-coloring
of `K_{mt+1}` contains a rainbow `C_k`! -/
theorem hasRainbow_Ck_polylog_compressed {k m t : ℕ} (hm : 1000 ≤ m)
    (hk_gt : max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) + 1 < k)
    (hkm : k ≤ m + max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))))
    (hb : 12 * (Real.log (m : ℝ)) ^ 3 / (Real.log (Real.log (m : ℝ))) ^ 2 ≤
      ((m - (k - max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))))) : ℕ) : ℝ))
    (ht : 6 * max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) * m ^ 2 ≤ t)
    (c : BalancedColoring (m * t + 1) m t) :
    HasRainbow c (graphCycle k) := by
  let L := Real.log (m : ℝ)
  let ll := Real.log L
  let ℓ := max 4 (Nat.ceil (L / ll))
  have hm_r : (1000 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hL_ge : (69 / 10 : ℝ) ≤ L := log_1000_ge.trans (Real.log_le_log (by norm_num) hm_r)
  have hL_pos : 0 < L := by linarith
  have hll_pos : 0 < ll := Real.log_pos (by linarith)
  have hℓ4 : 4 ≤ ℓ := le_max_left _ _
  have hℓ_lb : L / ll ≤ (ℓ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have hℓ_ub : (ℓ : ℝ) ≤ max 4 (L / ll + 1) := by
    have hc_le : (Nat.ceil (L / ll) : ℝ) ≤ L / ll + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : (ℓ : ℝ) = max (4 : ℝ) (Nat.ceil (L / ll) : ℝ) := by push_cast [ℓ]; rfl
    rw [hcast]
    exact max_le_max le_rfl hc_le
  have hb1 : 1 ≤ m - (k - ℓ) := by
    have hpos : (0 : ℝ) < ((m - (k - ℓ) : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hb
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < m - (k - ℓ))
  by_contra hno
  have ht' : 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m) ≤ t := by
    have h1 : k - ℓ ≤ m := by omega
    have h2 : k - ℓ - 1 ≤ m := by omega
    have h3 : (k - ℓ) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (ℓ - 1) * (k - ℓ - 1) * m ≤ (ℓ - 1) * m ^ 2 := by
      calc (ℓ - 1) * (k - ℓ - 1) * m
          ≤ (ℓ - 1) * m * m := Nat.mul_le_mul_right m (Nat.mul_le_mul_left (ℓ - 1) h2)
        _ = (ℓ - 1) * m ^ 2 := by ring
    calc 2 * ((k - ℓ) ^ 2 + (ℓ - 1) * (k - ℓ - 1) * m)
        ≤ 2 * (m ^ 2 + (ℓ - 1) * m ^ 2) := Nat.mul_le_mul_left 2 (Nat.add_le_add h3 h4)
      _ = 2 * ℓ * m ^ 2 := by
          have : 1 + (ℓ - 1) = ℓ := by omega
          calc 2 * (m ^ 2 + (ℓ - 1) * m ^ 2) = 2 * (1 + (ℓ - 1)) * m ^ 2 := by ring
            _ = 2 * ℓ * m ^ 2 := by rw [this]
      _ ≤ 6 * ℓ * m ^ 2 := by nlinarith
      _ ≤ t := ht
  have hbr_le_m : ((m - (k - ℓ) : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (Nat.sub_le m (k - ℓ))
  have hℓ2_le_m : (ℓ : ℝ) ^ 2 ≤ (1 / 40 : ℝ) * (m : ℝ) := by
    have hL_div_ll_ge3 : (3 : ℝ) ≤ L / ll := by
      rw [le_div_iff₀ hll_pos]
      have h1 : Real.log (L / (69 / 10)) ≤ L / (69 / 10) - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_div hL_pos.ne' (by norm_num)] at h1
      have hlog69 : Real.log (69 / 10 : ℝ) ≤ 2 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        have he : (27 / 10 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        rw [show Real.exp 2 = (Real.exp 1) ^ 2 by rw [← Real.exp_nat_mul]; norm_num]
        nlinarith
      linarith
    have hℓ_tight : (ℓ : ℝ) ≤ (4 / 3 : ℝ) * (L / ll) := hℓ_ub.trans (max_le (by linarith) (by linarith))
    have hℓ_sq : (ℓ : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * (L ^ 2 / ll ^ 2) := by
      have hp := pow_le_pow_left₀ (by positivity) hℓ_tight 2
      rw [mul_pow, div_pow] at hp; exact hp.trans_eq (by ring)
    have h1 : (ℓ : ℝ) ^ 2 ≤ (1 / 40 : ℝ) * (12 * L ^ 3 / ll ^ 2) := by
      have hnn : (0 : ℝ) ≤ L ^ 2 / ll ^ 2 := by positivity
      have hL_c : (16 / 9 : ℝ) ≤ (3 / 10 : ℝ) * L := by linarith
      calc (ℓ : ℝ) ^ 2 ≤ (16 / 9 : ℝ) * (L ^ 2 / ll ^ 2) := hℓ_sq
        _ ≤ ((3 / 10 : ℝ) * L) * (L ^ 2 / ll ^ 2) := mul_le_mul_of_nonneg_right hL_c hnn
        _ = (1 / 40 : ℝ) * (12 * L ^ 3 / ll ^ 2) := by ring
    have h2 : (1 / 40 : ℝ) * (12 * L ^ 3 / ll ^ 2) ≤ (1 / 40 : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_left (hb.trans hbr_le_m) (by norm_num)
    exact h1.trans h2
  have hw_ge : (4 / 5 : ℝ) ≤ 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by
    have ht_r : (1 : ℝ) ≤ (t : ℝ) := by
      have hpos : 0 < 6 * ℓ * m ^ 2 := by positivity
      have ht1 : 1 ≤ t := le_trans (Nat.succ_le_of_lt hpos) ht
      exact_mod_cast ht1
    have h1 : (ℓ : ℝ) ^ 2 / (m : ℝ) ≤ 1 / 10 := by
      rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 10)]
      have h40 : (ℓ : ℝ) ^ 2 * 40 ≤ (m : ℝ) := by linarith [hℓ2_le_m]
      linarith [h40, sq_nonneg (ℓ : ℝ)]
    have h2 : (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) ≤ 1 / 10 := by
      have hm_le_mt : (m : ℝ) ≤ (m : ℝ) * (t : ℝ) := le_mul_of_one_le_right hm_pos.le ht_r
      have hdiv : (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) ≤ (ℓ : ℝ) ^ 2 / (m : ℝ) :=
        div_le_div_of_nonneg_left (sq_nonneg _) hm_pos hm_le_mt
      exact hdiv.trans h1
    linarith
  have hw_pos : (0 : ℝ) < 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by linarith
  have hr2 : 2 ≤ k - ℓ := by
    have : ℓ + 1 < k := hk_gt
    omega
  have hmaster := cycle_janson_master_bound_sharp c rfl (by omega : 3 ≤ ℓ) hr2 hkm hb1 ht' hno hw_pos
  exact polylog_compressed_real_contradiction hm_r rfl rfl hbr_le_m hℓ4 hℓ_lb hℓ_ub hb hw_ge rfl hmaster

/-! ### 5. Headline 2: Sharpened `ℓ = 3` Cycle Theorem (`k = 600` beats `1.385 k`) -/

theorem hasRainbow_Ck_sharp_ell3 {k m t : ℕ} (hk : 5 ≤ k) (hkm : k ≤ m + 3)
    (hb1 : 1 ≤ m - (k - 3)) (ht : 18 * m ^ 2 ≤ t)
    (hw : 0 < 1 - (9 : ℝ) / (m : ℝ) - (9 : ℝ) / ((m : ℝ) * (t : ℝ)))
    (hexp :
      let b := m - (k - 3)
      let w := 1 - (9 : ℝ) / (m : ℝ) - (9 : ℝ) / ((m : ℝ) * (t : ℝ))
      let μ_0 : ℝ := w * (b : ℝ) ^ 3 / (6 * (m : ℝ))
      let S_0 : ℝ := (1 / w) * ((9 : ℝ) / (b : ℝ) + (18 : ℝ) / (b : ℝ) ^ 2)
      let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
      Real.log (2 * (m : ℝ) * (16 * Real.sqrt (b : ℝ) + 4) / 3) <
        (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)))
    (c : BalancedColoring (m * t + 1) m t) :
    HasRainbow c (graphCycle k) := by
  by_contra hno
  have ht' : 2 * ((k - 3) ^ 2 + (3 - 1) * (k - 3 - 1) * m) ≤ t := by
    have h1 : k - 3 ≤ m := by omega
    have h2 : k - 3 - 1 ≤ m := by omega
    have h3 : (k - 3) ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left h1 2
    have h4 : (3 - 1) * (k - 3 - 1) * m ≤ 2 * m ^ 2 := by
      have h2m : (3 - 1) * (k - 3 - 1) ≤ 2 * m := Nat.mul_le_mul_left 2 h2
      calc (3 - 1) * (k - 3 - 1) * m ≤ 2 * m * m := Nat.mul_le_mul_right m h2m
        _ = 2 * m ^ 2 := by ring
    nlinarith
  have hw' : 0 < 1 - ((3 : ℕ) : ℝ) ^ 2 / (m : ℝ) - ((3 : ℕ) : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by
    norm_num at hw ⊢; exact hw
  have hmaster := cycle_janson_master_bound_sharp c rfl (by omega : 3 ≤ 3) (by omega : 2 ≤ k - 3)
    hkm hb1 ht' hno hw'
  dsimp only at hmaster hexp
  have hico : Finset.Ico 1 3 = {1, 2} := by decide
  rw [hico, Finset.sum_pair (by decide)] at hmaster
  have hnorm : ((3 : ℕ) : ℝ) ^ 2 = 9 := by norm_num
  have hfact3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hnorm, hfact3] at hmaster
  have hrew_S : ((3 : ℕ).choose 1 : ℝ) * (6 / ((3 - 1).factorial : ℝ)) /
        ((m - (k - 3) : ℕ) : ℝ) ^ 1 +
      ((3 : ℕ).choose 2 : ℝ) * (6 / ((3 - 2).factorial : ℝ)) /
        ((m - (k - 3) : ℕ) : ℝ) ^ 2 =
      9 / ((m - (k - 3) : ℕ) : ℝ) + 18 / ((m - (k - 3) : ℕ) : ℝ) ^ 2 := by
    norm_num [Nat.choose, Nat.factorial]
  rw [hrew_S, show (m : ℝ) * 6 = 6 * (m : ℝ) by ring] at hmaster
  linarith

/-! ### 6. Horizontal Extension 1: Greedy Tree Attachment & Unicyclic Zero-Slack Law -/

theorem hasRainbow_tree_extension {n m t v k : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hkv : k ≤ v) (hdeg : ∀ i : Fin v, k ≤ i.val →
      (Finset.univ.filter (fun j : Fin v => j.val < i.val ∧ H.Adj i j)).card ≤ 1)
    (hm : H.edgeFinset.card ≤ m) (hm_pos : 1 ≤ m) (ht : v ≤ t) (hn : n = m * t + 1)
    (hbase : ∃ φ : Fin k → Fin n, Function.Injective φ ∧
      (∀ i j : Fin k, H.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ → φ i ≠ φ j) ∧
      (∀ i₁ j₁ i₂ j₂ : Fin k,
        H.Adj ⟨i₁.val, by omega⟩ ⟨j₁.val, by omega⟩ →
        H.Adj ⟨i₂.val, by omega⟩ ⟨j₂.val, by omega⟩ →
        c.color (φ i₁) (φ j₁) = c.color (φ i₂) (φ j₂) →
        s(i₁, j₁) = s(i₂, j₂))) :
    HasRainbow c H := by
  classical
  let edgesBefore (L : ℕ) : Finset (Sym2 (Fin v)) :=
    H.edgeFinset.filter (fun e => ∀ x ∈ e, x.val < L)
  have hstep : ∀ L : ℕ, k ≤ L → ∀ (hLv : L ≤ v),
      ∃ φ : Fin L → Fin n, Function.Injective φ ∧
        (∀ i j : Fin L, H.Adj ⟨i.val, lt_of_lt_of_le i.isLt hLv⟩ ⟨j.val, lt_of_lt_of_le j.isLt hLv⟩ →
          ∀ i' j' : Fin L, H.Adj ⟨i'.val, lt_of_lt_of_le i'.isLt hLv⟩ ⟨j'.val, lt_of_lt_of_le j'.isLt hLv⟩ →
          c.color (φ i) (φ j) = c.color (φ i') (φ j') → s(i, j) = s(i', j')) := by
    intro L hLk hLv
    induction L with
    | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ L ih =>
      by_cases hEq : L + 1 = k
      · subst hEq
        rcases hbase with ⟨φ, hinj, _, hrain⟩
        exact ⟨φ, hinj, fun i j hij i' j' hij' heq => hrain i j i' j' hij hij' heq⟩
      · have hLk' : k ≤ L := by omega
        rcases ih hLk' (by omega) with ⟨φ, hinj, hrain⟩
        let u : Fin v := ⟨L, by omega⟩
        let backN := Finset.univ.filter (fun j : Fin v => j.val < L ∧ H.Adj u j)
        have hback_le : backN.card ≤ 1 := hdeg u hLk'
        let usedV : Finset (Fin n) := Finset.univ.image φ
        have husedV_card : usedV.card ≤ L := Finset.card_image_le.trans (by simp)
        have hexw : ∃ w : Fin n, w ∉ usedV ∧
            (∀ (j₀ : Fin v) (hj₀ : j₀.val < L), H.Adj u j₀ →
              ∀ i₁ j₁ : Fin L, H.Adj ⟨i₁.val, by omega⟩ ⟨j₁.val, by omega⟩ →
                c.color w (φ ⟨j₀.val, hj₀⟩) ≠ c.color (φ i₁) (φ j₁)) := by
          by_cases hemp : backN = ∅
          · have hn_ge : v ≤ n := by
              have hmt : t ≤ m * t := Nat.le_mul_of_pos_left t hm_pos
              omega
            rcases Finset.exists_mem_notMem_of_card_lt_card
                (by rw [Finset.card_univ, Fintype.card_fin]; omega : usedV.card < (Finset.univ : Finset (Fin n)).card) with
              ⟨w, _, hw⟩
            exact ⟨w, hw, fun j₀ hj₀ hadj => by
              have : j₀ ∈ backN := mem_filter.mpr ⟨mem_univ _, hj₀, hadj⟩
              rw [hemp] at this; exact absurd this (Finset.notMem_empty _)⟩
          · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨j₀, hj₀_mem⟩
            have hj₀_lt : j₀.val < L := (mem_filter.mp hj₀_mem).2.1
            have hj₀_adj : H.Adj u j₀ := (mem_filter.mp hj₀_mem).2.2
            have hm_pos' : 0 < m := hm_pos
            have hj₀_uniq : ∀ j : Fin v, j.val < L → H.Adj u j → j = j₀ := fun j hj ha =>
              Finset.card_le_one.mp hback_le j (mem_filter.mpr ⟨mem_univ _, hj, ha⟩) j₀ hj₀_mem
            let usedC : Finset (Fin m) :=
              (edgesBefore L).image (fun e => Sym2.lift ⟨fun x y =>
                if hx : x.val < L then
                  if hy : y.val < L then c.color (φ ⟨x.val, hx⟩) (φ ⟨y.val, hy⟩)
                  else ⟨0, hm_pos'⟩
                else ⟨0, hm_pos'⟩, fun x y => by
                  by_cases hx : x.val < L <;> by_cases hy : y.val < L <;>
                    simp [hx, hy, c.symm]⟩ e)
            have husedC_lt : usedC.card < m := by
              have h1 : usedC.card ≤ (edgesBefore L).card := Finset.card_image_le
              have h2 : s(u, j₀) ∈ H.edgeFinset := by simp [SimpleGraph.mem_edgeFinset, hj₀_adj]
              have h3 : s(u, j₀) ∉ edgesBefore L := fun hmem =>
                lt_irrefl L ((mem_filter.mp hmem).2 u (Sym2.mem_mk_left u j₀))
              have h4 : (edgesBefore L).card < H.edgeFinset.card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.filter_subset _ _, fun he => h3 (he ▸ h2)⟩)
              omega
            rcases Finset.exists_mem_notMem_of_card_lt_card
                (by rw [Finset.card_univ, Fintype.card_fin]; exact husedC_lt :
                  usedC.card < (Finset.univ : Finset (Fin m)).card) with ⟨α, _, hα_not⟩
            let nbrs := Finset.univ.filter (fun w : Fin n => w ≠ φ ⟨j₀.val, hj₀_lt⟩ ∧ c.color w (φ ⟨j₀.val, hj₀_lt⟩) = α)
            have hnbrs_card : nbrs.card = t := by
              have heq : nbrs = Finset.univ.filter (fun w : Fin n => w ≠ φ ⟨j₀.val, hj₀_lt⟩ ∧ c.color (φ ⟨j₀.val, hj₀_lt⟩) w = α) := by
                ext w; simp [nbrs, c.symm]
              rw [heq]; exact c.deg_eq (φ ⟨j₀.val, hj₀_lt⟩) α
            rcases Finset.exists_mem_notMem_of_card_lt_card (by omega : usedV.card < nbrs.card) with
              ⟨w, hw_nbr, hw_not⟩
            have hcw : c.color w (φ ⟨j₀.val, hj₀_lt⟩) = α := (mem_filter.mp hw_nbr).2.2
            refine ⟨w, hw_not, fun j hj hadj i₁ j₁ hadj1 heq => ?_⟩
            have hjeq := hj₀_uniq j hj hadj; subst hjeq
            have hmem_e : s((⟨i₁.val, by omega⟩ : Fin v), ⟨j₁.val, by omega⟩) ∈ edgesBefore L := by
              refine mem_filter.mpr ⟨by simp [SimpleGraph.mem_edgeFinset, hadj1], fun x hx => ?_⟩
              rcases Sym2.mem_iff.mp hx with hx1 | hx1
              · rw [hx1]; exact i₁.isLt
              · rw [hx1]; exact j₁.isLt
            have hmem_c : c.color (φ i₁) (φ j₁) ∈ usedC :=
              mem_image.mpr ⟨s(⟨i₁.val, by omega⟩, ⟨j₁.val, by omega⟩), hmem_e, by simp [i₁.isLt, j₁.isLt]⟩
            rw [hcw] at heq; exact hα_not (by rwa [← heq] at hmem_c)
        rcases hexw with ⟨w, hw_not, hcw_fresh⟩
        let φ' : Fin (L + 1) → Fin n := fun i => if h : i.val < L then φ ⟨i.val, h⟩ else w
        refine ⟨φ', ?_, ?_⟩
        · intro i₁ i₂ h
          by_cases h1 : i₁.val < L <;> by_cases h2 : i₂.val < L
          · simp [φ', h1, h2] at h; exact Fin.ext (by simpa using congrArg Fin.val (hinj h))
          · simp [φ', h1, h2] at h
            exact (hw_not (h ▸ mem_image.mpr ⟨⟨i₁.val, h1⟩, mem_univ _, rfl⟩)).elim
          · simp [φ', h1, h2] at h
            exact (hw_not (h.symm ▸ mem_image.mpr ⟨⟨i₂.val, h2⟩, mem_univ _, rfl⟩)).elim
          · exact Fin.ext (by omega)
        · intro i₁ j₁ hadj1 i₂ j₂ hadj2 hceq
          have huniq_L : ∀ x y : Fin (L + 1), x.val < L → ¬ y.val < L →
              H.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ →
              ∀ z : Fin (L + 1), z.val < L → H.Adj u ⟨z.val, by omega⟩ → x.val = z.val := by
            intro x y hx hy ha z hz hza
            have hyL : (⟨y.val, by omega⟩ : Fin v) = u := Fin.ext (by dsimp [u]; have := y.isLt; omega)
            have ha' : H.Adj u ⟨x.val, by omega⟩ := H.symm.symm _ _ (by rwa [hyL] at ha)
            have heq : (⟨x.val, by omega⟩ : Fin v) = ⟨z.val, by omega⟩ :=
              Finset.card_le_one.mp hback_le _ (mem_filter.mpr ⟨mem_univ _, hx, ha'⟩)
                _ (mem_filter.mpr ⟨mem_univ _, hz, hza⟩)
            exact by simpa using congrArg Fin.val heq
          have hadj_u : ∀ x y : Fin (L + 1), x.val < L → ¬ y.val < L →
              H.Adj ⟨x.val, by omega⟩ ⟨y.val, by omega⟩ → H.Adj u ⟨x.val, by omega⟩ := by
            intro x y hx hy ha
            have hyL : (⟨y.val, by omega⟩ : Fin v) = u := Fin.ext (by dsimp [u]; have := y.isLt; omega)
            exact H.symm.symm _ _ (by rwa [hyL] at ha)
          by_cases h1i : i₁.val < L <;> by_cases h1j : j₁.val < L <;>
            by_cases h2i : i₂.val < L <;> by_cases h2j : j₂.val < L
          · simp only [φ', h1i, h1j, h2i, h2j, ↓reduceDIte] at hceq
            have hs := hrain ⟨i₁.val, h1i⟩ ⟨j₁.val, h1j⟩ hadj1 ⟨i₂.val, h2i⟩ ⟨j₂.val, h2j⟩ hadj2 hceq
            rcases Sym2.eq_iff.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by simpa using congrArg Fin.val ha), Fin.ext (by simpa using congrArg Fin.val hb)⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by simpa using congrArg Fin.val ha), Fin.ext (by simpa using congrArg Fin.val hb)⟩)
          · simp only [φ', h1i, h1j, h2i, h2j, ↓reduceDIte] at hceq
            have ha := hadj_u i₂ j₂ h2i h2j hadj2
            exact (hcw_fresh ⟨i₂.val, by omega⟩ h2i ha ⟨i₁.val, h1i⟩ ⟨j₁.val, h1j⟩ hadj1
              (by rw [c.symm w]; exact hceq.symm)).elim
          · simp only [φ', h1i, h1j, h2i, h2j, ↓reduceDIte] at hceq
            have ha := hadj_u j₂ i₂ h2j h2i (H.symm.symm _ _ hadj2)
            exact (hcw_fresh ⟨j₂.val, by omega⟩ h2j ha ⟨i₁.val, h1i⟩ ⟨j₁.val, h1j⟩ hadj1 hceq.symm).elim
          · exfalso; exact hadj2.ne (Fin.ext (by have : i₂.val < L + 1 := i₂.isLt; have : j₂.val < L + 1 := j₂.isLt; dsimp only; omega))
          · simp only [φ', h1i, h1j, h2i, h2j, ↓reduceDIte] at hceq
            have ha := hadj_u i₁ j₁ h1i h1j hadj1
            exact (hcw_fresh ⟨i₁.val, by omega⟩ h1i ha ⟨i₂.val, h2i⟩ ⟨j₂.val, h2j⟩ hadj2
              (by rw [c.symm w]; exact hceq)).elim
          · have hv := huniq_L i₁ j₁ h1i h1j hadj1 i₂ h2i (hadj_u i₂ j₂ h2i h2j hadj2)
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext hv, Fin.ext (by have := j₁.isLt; have := j₂.isLt; omega)⟩)
          · have hv := huniq_L i₁ j₁ h1i h1j hadj1 j₂ h2j (hadj_u j₂ i₂ h2j h2i (H.symm.symm _ _ hadj2))
            exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext hv, Fin.ext (by have := j₁.isLt; have := i₂.isLt; omega)⟩)
          · exfalso; exact hadj2.ne (Fin.ext (by have : i₂.val < L + 1 := i₂.isLt; have : j₂.val < L + 1 := j₂.isLt; dsimp only; omega))
          · simp only [φ', h1i, h1j, h2i, h2j, ↓reduceDIte] at hceq
            have ha := hadj_u j₁ i₁ h1j h1i (H.symm.symm _ _ hadj1)
            exact (hcw_fresh ⟨j₁.val, by omega⟩ h1j ha ⟨i₂.val, h2i⟩ ⟨j₂.val, h2j⟩ hadj2 hceq).elim
          · have hv := huniq_L j₁ i₁ h1j h1i (H.symm.symm _ _ hadj1) i₂ h2i (hadj_u i₂ j₂ h2i h2j hadj2)
            exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by have := i₁.isLt; have := j₂.isLt; omega), Fin.ext hv⟩)
          · have hv := huniq_L j₁ i₁ h1j h1i (H.symm.symm _ _ hadj1) j₂ h2j (hadj_u j₂ i₂ h2j h2i (H.symm.symm _ _ hadj2))
            exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega), Fin.ext hv⟩)
          · exfalso; exact hadj2.ne (Fin.ext (by have : i₂.val < L + 1 := i₂.isLt; have : j₂.val < L + 1 := j₂.isLt; dsimp only; omega))
          · exfalso; exact hadj1.ne (Fin.ext (by have : i₁.val < L + 1 := i₁.isLt; have : j₁.val < L + 1 := j₁.isLt; dsimp only; omega))
          · exfalso; exact hadj1.ne (Fin.ext (by have : i₁.val < L + 1 := i₁.isLt; have : j₁.val < L + 1 := j₁.isLt; dsimp only; omega))
          · exfalso; exact hadj1.ne (Fin.ext (by have : i₁.val < L + 1 := i₁.isLt; have : j₁.val < L + 1 := j₁.isLt; dsimp only; omega))
          · exfalso; exact hadj1.ne (Fin.ext (by have : i₁.val < L + 1 := i₁.isLt; have : j₁.val < L + 1 := j₁.isLt; dsimp only; omega))
  rcases hstep v hkv le_rfl with ⟨φ, hinj, hrain⟩
  exact ⟨⟨φ, hinj⟩, fun i j i' j' hadj hadj' hceq => hrain i j hadj i' j' hadj' hceq⟩

/-- **Unicyclic Zero-Slack Law (`hasRainbow_unicyclic_zero_slack`):**
Any unicyclic graph `H` (cycle `C_k` on `0..k-1` + attached forest on `k..v-1`)
with `m ≥ e(H)` and `m ≥ k + 12 (ln m)^3 / (ln ln m)^2` achieves **exact zero slack `m₀(H) = e(H)`**! -/
theorem hasRainbow_unicyclic_zero_slack {m t v k : ℕ}
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hkv : k ≤ v) (hcyc : ∀ i j : Fin k, H.Adj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ → (graphCycle k).Adj i j)
    (htree : ∀ i : Fin v, k ≤ i.val →
      (Finset.univ.filter (fun j : Fin v => j.val < i.val ∧ H.Adj i j)).card ≤ 1)
    (hm_e : H.edgeFinset.card ≤ m) (ht_v : v ≤ t)
    (hm : 1000 ≤ m)
    (hk_gt : max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) + 1 < k)
    (hkm : k ≤ m + max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))))
    (hb : 12 * (Real.log (m : ℝ)) ^ 3 / (Real.log (Real.log (m : ℝ))) ^ 2 ≤
      ((m - (k - max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))))) : ℕ) : ℝ))
    (ht : 6 * max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) * m ^ 2 ≤ t)
    (c : BalancedColoring (m * t + 1) m t) :
    HasRainbow c H := by
  rcases hasRainbow_Ck_polylog_compressed hm hk_gt hkm hb ht c with ⟨⟨φ, hinj⟩, hrain⟩
  refine hasRainbow_tree_extension c H hkv htree hm_e (by omega) ht_v rfl ⟨φ, hinj,
    fun i j ha => hinj.ne (hcyc i j ha).ne,
    fun i₁ j₁ i₂ j₂ ha1 ha2 hceq =>
      hrain (hcyc i₁ j₁ ha1) (hcyc i₂ j₂ ha2) hceq⟩

/-! ### 7. Horizontal Extension 2: Resilient Heavy Color Sets + Random Color-Bucketing -/

/-- Exact uniform marginal identity for random color bucketing via `Equiv.Perm (Fin m)`. -/
lemma sum_perm_image_eq {m r : ℕ} (_hr : r ≤ m) (S : Finset (Fin m)) (hS : S.card = r)
    (f : Finset (Fin m) → ℝ) :
    (∑ π : Equiv.Perm (Fin m), f (S.image π)) * (m.choose r : ℝ) =
      (m.factorial : ℝ) * ∑ C ∈ Finset.univ.powersetCard r, f C := by
  classical
  let P : Finset (Finset (Fin m)) := Finset.univ.powersetCard r
  have hP_card : P.card = m.choose r := by simp [P, Finset.card_powersetCard]
  have hmaps : ∀ π : Equiv.Perm (Fin m), S.image π ∈ P := fun π =>
    mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.card_image_of_injective S π.injective).trans hS⟩
  let fib (C : Finset (Fin m)) : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun π : Equiv.Perm (Fin m) => S.image π = C)
  have hfib_eq : ∀ C₁ ∈ P, ∀ C₂ ∈ P, (fib C₁).card = (fib C₂).card := by
    intro C₁ h1 C₂ h2
    have hc1 : C₁.card = r := (mem_powersetCard.mp h1).2
    have hc2 : C₂.card = r := (mem_powersetCard.mp h2).2
    have hcc1 : (C₁ᶜ : Finset (Fin m)).card = m - r := by
      rw [Finset.card_compl, Fintype.card_fin, hc1]
    have hcc2 : (C₂ᶜ : Finset (Fin m)).card = m - r := by
      rw [Finset.card_compl, Fintype.card_fin, hc2]
    let e1 : C₁ ≃ C₂ := Fintype.equivOfCardEq (by simp [hc1, hc2])
    let e2 : (C₁ᶜ : Finset (Fin m)) ≃ (C₂ᶜ : Finset (Fin m)) :=
      Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcc1, hcc2])
    let σ : Equiv.Perm (Fin m) :=
      { toFun := fun x => if hx : x ∈ C₁ then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1
        invFun := fun y => if hy : y ∈ C₂ then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ C₁
          · simp [hx, (e1 ⟨x, hx⟩).2]
          · have h2c : (e2 ⟨x, Finset.mem_compl.mpr hx⟩).1 ∉ C₂ :=
              Finset.mem_compl.mp (e2 ⟨x, Finset.mem_compl.mpr hx⟩).2
            simp only [hx, ↓reduceDIte, h2c, Subtype.coe_eta, Equiv.symm_apply_apply]
        right_inv := fun y => by
          by_cases hy : y ∈ C₂
          · simp [hy, (e1.symm ⟨y, hy⟩).2]
          · have h2c : (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).1 ∉ C₁ :=
              Finset.mem_compl.mp (e2.symm ⟨y, Finset.mem_compl.mpr hy⟩).2
            simp only [hy, ↓reduceDIte, h2c, Subtype.coe_eta, Equiv.apply_symm_apply] }
    have hσ_img : C₁.image σ = C₂ := by
      ext y; constructor
      · rintro hy; rcases mem_image.mp hy with ⟨x, hx, rfl⟩; simp [σ, hx, (e1 ⟨x, hx⟩).2]
      · intro hy; refine mem_image.mpr ⟨(e1.symm ⟨y, hy⟩).1, (e1.symm ⟨y, hy⟩).2, ?_⟩
        simp [σ, (e1.symm ⟨y, hy⟩).2]
    refine Finset.card_bij (fun π _ => π.trans σ) ?_ ?_ ?_
    · intro π hπ; refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [show S.image (π.trans σ) = (S.image π).image σ by ext y; simp [Finset.mem_image]]
      rw [(mem_filter.mp hπ).2, hσ_img]
    · intro π₁ _ π₂ _ h; ext x
      exact congrArg Fin.val (σ.injective (show σ (π₁ x) = σ (π₂ x) from Equiv.congr_fun h x))
    · intro τ hτ
      refine ⟨τ.trans σ.symm, mem_filter.mpr ⟨mem_univ _, ?_⟩, by ext x; simp⟩
      rw [show S.image (τ.trans σ.symm) = (S.image τ).image σ.symm by ext y; simp [Finset.mem_image]]
      rw [(mem_filter.mp hτ).2, ← hσ_img]
      ext x; simp [Finset.mem_image]
  have hS_mem : S ∈ P := mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
  let K : ℕ := (fib S).card
  have hK_all : ∀ C ∈ P, (fib C).card = K := fun C hC => hfib_eq C hC S hS_mem
  have hK_mul : K * m.choose r = m.factorial := by
    have htot : ∑ C ∈ P, (fib C).card = Fintype.card (Equiv.Perm (Fin m)) := by
      rw [← Finset.card_biUnion]
      · rw [show P.biUnion fib = Finset.univ by ext π; simp [fib, hmaps π], Finset.card_univ]
      · intro C₁ _ C₂ _ hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro π h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [Finset.sum_congr rfl fun C hC => hK_all C hC, Finset.sum_const, smul_eq_mul, hP_card,
      Fintype.card_perm, Fintype.card_fin] at htot
    linarith
  have hsum_split : ∑ π : Equiv.Perm (Fin m), f (S.image π) = (K : ℝ) * ∑ C ∈ P, f C := by
    rw [← Finset.sum_fiberwise_of_maps_to (fun π _ => hmaps π), Finset.mul_sum]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.sum_congr rfl fun π hπ => by rw [(mem_filter.mp hπ).2],
      Finset.sum_const, nsmul_eq_mul, hK_all C hC]
  rw [hsum_split]
  have hK_mul_r : (K : ℝ) * (m.choose r : ℝ) = (m.factorial : ℝ) := by exact_mod_cast hK_mul
  calc (K : ℝ) * (∑ C ∈ P, f C) * (m.choose r : ℝ)
      = ((K : ℝ) * (m.choose r : ℝ)) * ∑ C ∈ P, f C := by ring
    _ = (m.factorial : ℝ) * ∑ C ∈ P, f C := by rw [hK_mul_r]

/-- Any `B` containing a resilient heavy `ℓ`-color-set for `(u, v)` yields a rainbow `ℓ`-path
from `u` to `v` inside `B` simultaneously disjoint from any `V₀` of size `≤ Vmax`. -/
lemma exists_resilient_path_disjoint {n m t ℓ Vmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hℓ : 2 ≤ ℓ) (u v : Fin n)
    (T : Finset (Fin m)) (hT : T.card = ℓ)
    (hheavy : Vmax * (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2) <
      ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = T)).card)
    (V₀ : Finset (Fin n)) (hV₀ : V₀.card ≤ Vmax) :
    ∃ q ∈ rainbowPathsUV c ℓ u v, pathColors c q = T ∧
      ∀ s : Fin (ℓ + 1), 0 < s.val → s.val < ℓ → q s ∉ V₀ := by
  let hits := V₀.biUnion (fun w =>
    (rainbowPathsUV c ℓ u v).filter (fun p =>
      pathColors c p = T ∧ ∃ s : Fin (ℓ + 1), 0 < s.val ∧ s.val < ℓ ∧ p s = w))
  have hhits_le : hits.card ≤ Vmax * (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2) := by
    calc hits.card
        ≤ ∑ w ∈ V₀, ((rainbowPathsUV c ℓ u v).filter (fun p =>
            pathColors c p = T ∧ ∃ s : Fin (ℓ + 1), 0 < s.val ∧ s.val < ℓ ∧ p s = w)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ V₀, (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2) :=
            Finset.sum_le_sum fun w _ => card_pathsUV_through_vertex_le c hn hℓ u v w T hT
      _ = V₀.card * ((ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2)) := by simp
      _ ≤ Vmax * ((ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2)) := Nat.mul_le_mul_right _ hV₀
      _ = Vmax * (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2) := by ring
  rcases Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hhits_le hheavy) with ⟨q, hq_mem, hq_not⟩
  rcases mem_filter.mp hq_mem with ⟨hq_p, hq_c⟩
  refine ⟨q, hq_p, hq_c, fun s hs0 hsℓ hw => hq_not ?_⟩
  exact mem_biUnion.mpr ⟨q s, hw, mem_filter.mpr ⟨hq_p, hq_c, s, hs0, hsℓ, rfl⟩⟩

/-- **Resilient Avoidance Probability Bound (`card_resilient_avoid_le_janson`).** -/
theorem card_resilient_avoid_le_janson {n m t ℓ b Vmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hℓ : 3 ≤ ℓ) (hℓm : ℓ ≤ m) (hb1 : 1 ≤ b) (hb : b ≤ m)
    (u v : Fin n) (huv : u ≠ v)
    (hw : 0 < 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      (Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)) :
    let w_res : ℝ := 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      (Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)
    let μ_0 : ℝ := w_res * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))
    let S_0 : ℝ := (1 / w_res) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j
    let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
    let thresh : ℕ := Vmax * (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2)
    let Bad : Finset (Finset (Fin m)) := (Finset.univ.powersetCard b).filter (fun B =>
      ∀ T ∈ Finset.univ.powersetCard ℓ,
        thresh < ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = T)).card → ¬ T ⊆ B)
    binMass m b b * ((Bad.card : ℝ) / (m.choose b : ℝ)) ≤
      Real.exp (-(if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0))) := by
  intro w_res μ_0 S_0 Δ_0 thresh Bad
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hb_r : (0 : ℝ) < b := by exact_mod_cast hb1
  have ht_pos : 0 < t := by
    by_contra h0; push Not at h0
    have ht0 : t = 0 := by omega
    subst ht0
    exact huv (Fin.ext (by have := u.isLt; have := v.isLt; omega))
  have ht_r : (0 : ℝ) < t := by exact_mod_cast ht_pos
  let allT : Finset (Finset (Fin m)) := Finset.univ.powersetCard ℓ
  let M := allT.card
  let eT : Fin M ≃ allT := (Fintype.equivFinOfCardEq (by simp [M])).symm
  let A : Fin M → Finset (Fin m) := fun i => (eT i).1
  have hA_card : ∀ i : Fin M, (A i).card = ℓ := fun i => (mem_powersetCard.mp (eT i).2).2
  let cntT (i : Fin M) : ℕ := ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = A i)).card
  let den : ℝ := (ℓ.factorial : ℝ) * (t : ℝ) ^ (ℓ - 1)
  have hden_pos : 0 < den := by positivity
  let q : Fin M → ℝ := fun i => if thresh < cntT i then (cntT i : ℝ) / den else 0
  have hq : ∀ i : Fin M, 0 ≤ q i ∧ q i ≤ 1 := fun i => by
    dsimp [q]; split_ifs
    · refine ⟨div_nonneg (Nat.cast_nonneg _) hden_pos.le, (div_le_one hden_pos).mpr ?_⟩
      have hnat := card_pathsUV_with_colorSet_le c hn (by omega) u v (A i) (hA_card i)
      simpa [den, Nat.cast_mul, Nat.cast_pow] using (Nat.cast_le (α := ℝ).mpr hnat)
    · exact ⟨le_rfl, by norm_num⟩
  let p_val : ℝ := (b : ℝ) / (m : ℝ)
  have hp_pos : 0 < p_val := div_pos hb_r hm_r
  have hp : ∀ _ : Fin m, 0 ≤ p_val ∧ p_val ≤ 1 := fun _ =>
    ⟨hp_pos.le, (div_le_one hm_r).mpr (by exact_mod_cast hb)⟩
  have havoid : ∀ B ∈ Bad, ∀ i : Fin M, 0 < q i → ¬ A i ⊆ B := fun B hB i hqi =>
    (mem_filter.mp hB).2 (A i) (eT i).2 (by
      by_contra hle
      dsimp only [q] at hqi
      rw [if_neg hle] at hqi
      exact lt_irrefl _ hqi)
  have hstep1 := card_avoid_subsets_le_div_binMass hm_pos hb A q Bad
    (fun B hB => (mem_powersetCard.mp (mem_filter.mp hB).1).2) havoid
  have hstep2 := janson_ineq_weighted_sharp hp A hq
  have hdrop : ∑ i : Fin M, (if cntT i ≤ thresh then (cntT i : ℝ) / den else 0) ≤
      ((Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)) * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) := by
    have hM_le : (M : ℝ) ≤ (m : ℝ) ^ ℓ / (ℓ.factorial : ℝ) := by
      have hnat : M * ℓ.factorial ≤ m ^ ℓ := by
        rw [show M = m.choose ℓ by simp [M, allT, Finset.card_powersetCard], mul_comm,
          ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow m ℓ
      rw [le_div_iff₀ (by positivity)]; exact_mod_cast hnat
    calc ∑ i : Fin M, (if cntT i ≤ thresh then (cntT i : ℝ) / den else 0)
        ≤ ∑ _i : Fin M, (thresh : ℝ) / den := Finset.sum_le_sum fun i _ => by
            split_ifs with h
            · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) hden_pos.le
            · positivity
      _ = (M : ℝ) * ((thresh : ℝ) / den) := by simp
      _ ≤ ((m : ℝ) ^ ℓ / (ℓ.factorial : ℝ)) * ((thresh : ℝ) / den) :=
          mul_le_mul_of_nonneg_right hM_le (by positivity)
      _ = ((Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)) * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) := by
          dsimp [thresh, den]
          have hm_p : (m : ℝ) ^ ℓ = (m : ℝ) * (m : ℝ) ^ (ℓ - 1) := by
            conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
          have ht_p : (t : ℝ) ^ (ℓ - 1) = (t : ℝ) * (t : ℝ) ^ (ℓ - 2) := by
            conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
          rw [hm_p, ht_p]; push_cast
          field_simp [ht_r.ne', show (0 : ℝ) < (ℓ.factorial : ℝ) by positivity,
            show (0 : ℝ) < (t : ℝ) ^ (ℓ - 2) by positivity]
  have hsum_all : (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
      (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) ≤ ∑ i : Fin M, (cntT i : ℝ) / den := by
    have htot_eq : ∑ i : Fin M, cntT i = (rainbowPathsUV c ℓ u v).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext qp
        simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun ⟨_, hqp, _⟩ => hqp, fun hqp => by
          have hc := card_pathColors_of_rainbow (mem_filter.mp hqp).2.2.2
          exact ⟨eT.symm ⟨pathColors c qp, mem_powersetCard.mpr ⟨Finset.subset_univ _, hc⟩⟩, hqp, by simp [A]⟩⟩
      · intro i₁ _ i₂ _ hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro qp h1 h2
        exact hne (eT.injective (Subtype.ext ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)))
    have hlb := card_rainbowPathsUV_lb c hn hℓ hℓm huv
    have hℓ2m : ℓ ^ 2 ≤ m := by
      have : (ℓ : ℝ) ^ 2 / (m : ℝ) < 1 := by
        have : 0 ≤ (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) := by positivity
        have : 0 ≤ (Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ) := by positivity
        linarith
      exact_mod_cast ((div_lt_one hm_r).mp this).le
    have hlb_r : (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
        (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) ≤ ((rainbowPathsUV c ℓ u v).card : ℝ) := by
      have hm_pow : (m : ℝ) ^ (ℓ - 1) = (m : ℝ) * (m : ℝ) ^ (ℓ - 2) := by
        conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
      have ht_pow : (t : ℝ) ^ (ℓ - 1) = (t : ℝ) * (t : ℝ) ^ (ℓ - 2) := by
        conv_lhs => rw [show ℓ - 1 = (ℓ - 2) + 1 by omega, pow_succ, mul_comm]
      have hsub1 : (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
          (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) =
          (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) - (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) -
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by
        rw [hm_pow, ht_pow]; field_simp [hm_r.ne', ht_r.ne']
      rw [hsub1]
      have hlb_cast : (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) ≤
          ((rainbowPathsUV c ℓ u v).card : ℝ) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 1) +
          (ℓ : ℝ) ^ 2 * (m : ℝ) ^ (ℓ - 2) * (t : ℝ) ^ (ℓ - 2) := by
        exact_mod_cast hlb
      linarith
    rw [← Finset.sum_div, ← Nat.cast_sum, htot_eq]
    rw [show (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
          (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) =
        (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
          (m : ℝ) ^ (ℓ - 1) * (t : ℝ) ^ (ℓ - 1) / den by dsimp [den]; field_simp [hden_pos.ne']]
    exact div_le_div_of_nonneg_right hlb_r hden_pos.le
  have hsum_split : ∑ i : Fin M, q i + ∑ i : Fin M, (if cntT i ≤ thresh then (cntT i : ℝ) / den else 0) =
      ∑ i : Fin M, (cntT i : ℝ) / den := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [q]; by_cases h : thresh < cntT i
    · rw [if_pos h, if_neg (by omega), add_zero]
    · rw [if_neg h, if_pos (by omega), zero_add]
  have hsum_q : w_res * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) ≤ ∑ i : Fin M, q i := by
    have : w_res * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) =
        (1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ))) *
          (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) -
        ((Vmax : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)) * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ) := by
      dsimp [w_res]; ring
    linarith
  let μ_q := ∑ i : Fin M, q i * ∏ k ∈ A i, p_val
  let Δ_q := ∑ i : Fin M,
    ∑ j ∈ Finset.univ.filter (fun j : Fin M => j < i ∧ ¬ Disjoint (A j) (A i)),
      q i * q j * ∏ k ∈ A i ∪ A j, p_val
  have hμ_eq : μ_q = (∑ i : Fin M, q i) * p_val ^ ℓ := by
    dsimp [μ_q]; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.prod_const, hA_card i]
  have hμ_ge : μ_0 ≤ μ_q := by
    rw [hμ_eq]
    have hpow : (w_res * (m : ℝ) ^ (ℓ - 1) / (ℓ.factorial : ℝ)) * p_val ^ ℓ = μ_0 := by
      dsimp [p_val, μ_0]
      have hm_p : (m : ℝ) ^ ℓ = (m : ℝ) * (m : ℝ) ^ (ℓ - 1) := by
        conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ, mul_comm]
      rw [div_pow, hm_p]; field_simp [hm_r.ne']
    rw [← hpow]; exact mul_le_mul_of_nonneg_right hsum_q (by positivity)
  have hμ_pos : 0 < μ_0 := by positivity
  have hμq_pos : 0 < μ_q := hμ_pos.trans_le hμ_ge
  have hq_le_cnt : ∀ i : Fin M, q i ≤ (cntT i : ℝ) / den := fun i => by
    dsimp [q]; split_ifs
    · exact le_rfl
    · positivity
  have hΔ_le : Δ_q ≤ μ_q ^ 2 * S_0 / 2 :=
    path_janson_delta_le c hn hℓ hm_pos hb1 ht_pos u v eT q
      (fun i => (hq i).1) hq_le_cnt hw rfl rfl (by rw [← hμ_eq]; exact hμ_ge)
  have hS0_pos : 0 < S_0 := mul_pos (by positivity)
    (Finset.sum_pos (fun j hj => by
      have hjl : j < ℓ := (mem_Ico.mp hj).2
      have hc : (0 : ℝ) < (ℓ.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjl.le
      have hf1 : (0 : ℝ) < (ℓ.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
      have hf2 : (0 : ℝ) < ((ℓ - j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (ℓ - j)
      positivity) ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩)
  have hE_mono := janson_two_branch_mono hμ_pos hμ_ge hS0_pos rfl
    (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq i).1 (hq j).1) (Finset.prod_nonneg fun k _ => (hp k).1))
    hΔ_le
  exact hstep1.trans (hstep2.trans (Real.exp_le_exp.mpr (by linarith)))

/-! ### 8. Horizontal Extension 3: ALL 2-Regular Graphs & Generalized Theta Graphs -/

/-- Prefix offset for the `i`-th cycle inside `Fin (∑ i, ks i)`. -/
def cycleOff {s : ℕ} (ks : Fin s → ℕ) (i : Fin s) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin s => j < i), ks j

/-- Disjoint union of cycles `C_{k₀} ⊔ ... ⊔ C_{k_{s-1}}` on `Fin (∑ i, ks i)`. -/
def graphDisjointCycles {s : ℕ} (ks : Fin s → ℕ) : SimpleGraph (Fin (∑ i, ks i)) where
  Adj u v := ∃ (i : Fin s) (h1 : cycleOff ks i ≤ u.val) (h2 : u.val < cycleOff ks i + ks i)
    (h3 : cycleOff ks i ≤ v.val) (h4 : v.val < cycleOff ks i + ks i),
    (graphCycle (ks i)).Adj ⟨u.val - cycleOff ks i, Nat.sub_lt_left_of_lt_add h1 h2⟩
      ⟨v.val - cycleOff ks i, Nat.sub_lt_left_of_lt_add h3 h4⟩
  symm := ⟨by
    rintro u v ⟨i, h1, h2, h3, h4, ha⟩
    exact ⟨i, h3, h4, h1, h2, (graphCycle (ks i)).symm.symm _ _ ha⟩⟩
  loopless := ⟨by
    rintro u ⟨i, _, _, _, _, ha⟩
    exact (graphCycle (ks i)).loopless.irrefl _ ha⟩

/-- Counting pairs `(u, v)` connected by a rainbow `r`-path using color set `R` (`|R| = r`)
completely avoiding a forbidden vertex set `V₀` (`|V₀| ≤ Vmax`). -/
lemma card_posPairs_avoiding_lb {n m t r Vmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hr : 2 ≤ r) (ht_r : 4 * (Vmax * r + r ^ 2) ≤ t)
    (R : Finset (Fin m)) (hR_card : R.card = r)
    (V₀ : Finset (Fin n)) (hV₀ : V₀.card ≤ Vmax) :
    let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun uv => uv.1 ≠ uv.2)
    let P_R := (Finset.univ : Finset (Fin (r + 1) → Fin n)).filter (fun p =>
      IsRainbowPath c r p ∧ pathColors c p = R ∧ ∀ i : Fin (r + 1), p i ∉ V₀)
    n * t ≤ 2 * (pairs.filter (fun uv => ∃ p ∈ P_R, p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2)).card := by
  classical
  intro pairs P_R
  have ht_pos : 0 < t := by
    have : 4 ≤ 4 * (Vmax * r + r ^ 2) := by nlinarith
    omega
  have hrm : r ≤ m := by
    have := Finset.card_le_univ R; rw [Fintype.card_fin, hR_card] at this; exact this
  have hPR_lb : n * r.factorial * t ^ r ≤ 2 * P_R.card := by
    let eR : Fin r ≃ R := (Fintype.equivFinOfCardEq (by simp [hR_card])).symm
    let seqs : Finset (Fin r → Fin m) :=
      Finset.univ.filter (fun π => Function.Injective π ∧ Finset.univ.image π = R)
    have hseqs_card : seqs.card = r.factorial := by
      have hbij : seqs.card = Fintype.card (Equiv.Perm (Fin r)) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun π hπ => Equiv.ofBijective (fun i => eR.symm ⟨π i, by
          have hm := (mem_filter.mp hπ).2.2
          rw [← hm]; exact mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩) (by
            exact Finite.injective_iff_bijective.mp fun i j h =>
              (mem_filter.mp hπ).2.1 (congrArg Subtype.val (eR.symm.injective h)))) ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro π₁ _ π₂ _ h; funext i
          simpa using congrArg (fun σ => (eR (σ i)).1) h
        · intro σ _
          refine ⟨fun i => (eR (σ i)).1, mem_filter.mpr ⟨mem_univ _,
            fun i j h => σ.injective (eR.injective (Subtype.ext h)), ?_⟩, by ext i; simp⟩
          ext x; constructor
          · intro hx; rcases mem_image.mp hx with ⟨i, _, rfl⟩; exact (eR (σ i)).2
          · intro hx; exact mem_image.mpr ⟨σ.symm (eR.symm ⟨x, hx⟩), mem_univ _, by simp⟩
      rw [hbij, Fintype.card_perm, Fintype.card_fin]
    let walksOf (π : Fin r → Fin m) : Finset (Fin (r + 1) → Fin n) :=
      Finset.univ.filter (fun p => Function.Injective p ∧
        (∀ i : Fin r, c.color (p i.castSucc) (p i.succ) = π i) ∧
        (∀ i : Fin (r + 1), p i ∉ V₀))
    have hwalk_lb : ∀ π ∈ seqs, (n - Vmax) * (∏ i ∈ Finset.range r, (t - Vmax - i)) ≤ (walksOf π).card := by
      intro π _
      have hstep_w : ∀ L : ℕ, ∀ (hL : L ≤ r),
          (n - Vmax) * (∏ i ∈ Finset.range L, (t - Vmax - i)) ≤
            (Finset.univ.filter (fun p : Fin (L + 1) → Fin n =>
              Function.Injective p ∧
              (∀ i : Fin L, c.color (p i.castSucc) (p i.succ) = π ⟨i.val, lt_of_lt_of_le i.isLt hL⟩) ∧
              (∀ i : Fin (L + 1), p i ∉ V₀))).card := by
        intro L hL
        induction L with
        | zero =>
          have hcard0 : (Finset.univ.filter (fun p : Fin 1 → Fin n =>
              Function.Injective p ∧
              (∀ i : Fin 0, c.color (p i.castSucc) (p i.succ) = π ⟨i.val, by omega⟩) ∧
              (∀ i : Fin 1, p i ∉ V₀))).card = (Finset.univ \ V₀).card :=
            Finset.card_bij (fun p _ => p 0)
              (fun p hp => mem_sdiff.mpr ⟨mem_univ _, (mem_filter.mp hp).2.2.2 0⟩)
              (fun _ _ _ _ h => funext fun i => by fin_cases i; exact h)
              (fun x hx => ⟨fun _ => x, mem_filter.mpr ⟨mem_univ _,
                fun _ _ _ => Subsingleton.elim _ _, fun i => i.elim0,
                fun _ => (mem_sdiff.mp hx).2⟩, rfl⟩)
          rw [hcard0, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
          simp; omega
        | succ L ih =>
          rw [Finset.prod_range_succ, ← mul_assoc]
          let prev := Finset.univ.filter (fun p : Fin (L + 1) → Fin n =>
            Function.Injective p ∧
            (∀ i : Fin L, c.color (p i.castSucc) (p i.succ) = π ⟨i.val, by omega⟩) ∧
            (∀ i : Fin (L + 1), p i ∉ V₀))
          let cur := Finset.univ.filter (fun p : Fin (L + 2) → Fin n =>
            Function.Injective p ∧
            (∀ i : Fin (L + 1), c.color (p i.castSucc) (p i.succ) = π ⟨i.val, by omega⟩) ∧
            (∀ i : Fin (L + 2), p i ∉ V₀))
          let extOf (p : Fin (L + 1) → Fin n) : Finset (Fin n) :=
            ((Finset.univ.filter (fun w : Fin n => w ≠ p ⟨L, by omega⟩ ∧
              c.color (p ⟨L, by omega⟩) w = π ⟨L, by omega⟩)) \ V₀) \ (Finset.univ.image p)
          have hext_lb : ∀ p ∈ prev, t - Vmax - L ≤ (extOf p).card := by
            intro p _
            let nbr := Finset.univ.filter (fun w : Fin n => w ≠ p ⟨L, by omega⟩ ∧
              c.color (p ⟨L, by omega⟩) w = π ⟨L, by omega⟩)
            have h1 : nbr.card = t := c.deg_eq (p ⟨L, by omega⟩) (π ⟨L, by omega⟩)
            have h2 : t - Vmax ≤ (nbr \ V₀).card := by
              have := Finset.card_sdiff_add_card_inter nbr V₀
              have : (nbr ∩ V₀).card ≤ Vmax := (Finset.card_le_card Finset.inter_subset_right).trans hV₀
              omega
            have h3 : ((nbr \ V₀) ∩ Finset.univ.image p).card ≤ L := by
              have hsub : (nbr \ V₀) ∩ Finset.univ.image p ⊆ (Finset.univ.image p).erase (p ⟨L, by omega⟩) :=
                fun w hw => mem_erase.mpr ⟨(mem_filter.mp (mem_sdiff.mp (mem_inter.mp hw).1).1).2.1,
                  (mem_inter.mp hw).2⟩
              have her : ((Finset.univ.image p).erase (p ⟨L, by omega⟩)).card ≤ L := by
                have hmem_p : p ⟨L, by omega⟩ ∈ Finset.univ.image p := mem_image.mpr ⟨⟨L, by omega⟩, mem_univ _, rfl⟩
                rw [Finset.card_erase_of_mem hmem_p]
                have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (L + 1)))) (f := p)
                rw [Finset.card_univ, Fintype.card_fin] at this
                have hpos_i : 1 ≤ (Finset.univ.image p).card := Finset.card_pos.mpr ⟨_, hmem_p⟩
                omega
              exact (Finset.card_le_card hsub).trans her
            have hsd := Finset.card_sdiff_add_card_inter (nbr \ V₀) (Finset.univ.image p)
            change t - Vmax - L ≤ ((nbr \ V₀) \ Finset.univ.image p).card
            omega
          have hcard_sig : (prev.sigma extOf).card ≤ cur.card := by
            refine Finset.card_le_card_of_injOn
              (fun ⟨p, w⟩ => fun i : Fin (L + 2) => if h : i.val ≤ L then p ⟨i.val, by omega⟩ else w) ?_ ?_
            · rintro ⟨p, w⟩ hp_w
              rcases mem_sigma.mp hp_w with ⟨hp, hw⟩
              rcases (mem_filter.mp hp).2 with ⟨hpinj, hpcol, hpV⟩
              rcases mem_sdiff.mp hw with ⟨hw_nV, hw_not⟩
              rcases mem_sdiff.mp hw_nV with ⟨hw_n, hw_V⟩
              refine mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩
              · intro i₁ i₂ heq
                by_cases h1 : i₁.val ≤ L <;> by_cases h2 : i₂.val ≤ L
                · simp [h1, h2] at heq; exact Fin.ext (by simpa using congrArg Fin.val (hpinj heq))
                · simp [h1, h2] at heq
                  exact (hw_not (heq ▸ mem_image.mpr ⟨⟨i₁.val, by omega⟩, mem_univ _, rfl⟩)).elim
                · simp [h1, h2] at heq
                  exact (hw_not (heq.symm ▸ mem_image.mpr ⟨⟨i₂.val, by omega⟩, mem_univ _, rfl⟩)).elim
                · exact Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)
              · intro i
                by_cases hi : i.val < L
                · simp only [show i.castSucc.val ≤ L by simp; omega, show i.succ.val ≤ L by simp; omega, ↓reduceDIte]
                  exact hpcol ⟨i.val, hi⟩
                · simp only [show i.castSucc.val ≤ L by simp; omega, show ¬ i.succ.val ≤ L by simp; omega, ↓reduceDIte]
                  have hiL : (⟨i.val, by exact i.isLt⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
                  have hpi : (⟨i.val, lt_of_lt_of_le i.isLt hL⟩ : Fin r) = ⟨L, lt_of_lt_of_le (Nat.lt_succ_self L) hL⟩ :=
                    Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp i.isLt) (Nat.le_of_not_lt hi))
                  have hwL : c.color (p ⟨L, by omega⟩) w = π ⟨L, by omega⟩ := (mem_filter.mp hw_n).2.2
                  change c.color (p ⟨i.val, by omega⟩) w = π ⟨i.val, lt_of_lt_of_le i.isLt hL⟩
                  rw [hiL, hpi]; exact hwL
              · intro i; by_cases hi : i.val ≤ L
                · simp [hi]; exact hpV ⟨i.val, by omega⟩
                · simp [hi]; exact hw_V
            · rintro ⟨p₁, w₁⟩ _ ⟨p₂, w₂⟩ _ heq
              have hp_eq : p₁ = p₂ := funext fun i => by
                simpa [Nat.lt_succ_iff.mp i.isLt] using congrFun heq ⟨i.val, by omega⟩
              have hw_eq : w₁ = w₂ := by
                simpa [show ¬ (L + 1 ≤ L) by omega] using congrFun heq ⟨L + 1, by omega⟩
              subst hp_eq; subst hw_eq; rfl
          calc (n - Vmax) * (∏ i ∈ Finset.range L, (t - Vmax - i)) * (t - Vmax - L)
              ≤ prev.card * (t - Vmax - L) := Nat.mul_le_mul_right _ (ih (by omega))
            _ = ∑ _p ∈ prev, (t - Vmax - L) := by simp
            _ ≤ ∑ p ∈ prev, (extOf p).card := Finset.sum_le_sum hext_lb
            _ = (prev.sigma extOf).card := (Finset.card_sigma _ _).symm
            _ ≤ cur.card := hcard_sig
      exact hstep_w r le_rfl
    have hdisj : (seqs : Set (Fin r → Fin m)).PairwiseDisjoint walksOf := by
      intro π₁ _ π₂ _ hne; show Disjoint _ _
      rw [Finset.disjoint_left]; intro p h1 h2
      exact hne (funext fun i => ((mem_filter.mp h1).2.2.1 i).symm.trans ((mem_filter.mp h2).2.2.1 i))
    have hsub_P : seqs.biUnion walksOf ⊆ P_R := by
      intro p hp
      rcases mem_biUnion.mp hp with ⟨π, hπ, hpw⟩
      rcases (mem_filter.mp hπ).2 with ⟨hπinj, hπimg⟩
      rcases (mem_filter.mp hpw).2 with ⟨hpinj, hpcol, hpV⟩
      refine mem_filter.mpr ⟨mem_univ _, ⟨hpinj, fun i j heq => hπinj (by rw [← hpcol i, ← hpcol j, heq])⟩,
        by rw [← hπimg]; unfold pathColors; congr 1; funext i; exact hpcol i, hpV⟩
    have hprod_lb : n * t ^ r ≤ 2 * ((n - Vmax) * ∏ i ∈ Finset.range r, (t - Vmax - i)) := by
      have h1 : ∏ i ∈ Finset.range r, (t - (Vmax + i)) = ∏ i ∈ Finset.range r, (t - Vmax - i) :=
        Finset.prod_congr rfl fun _ _ => by omega
      have hsub_prod := prod_sub_ge_nat r (fun _ => t) (fun i => Vmax + i) (fun i hi => by
        have h1 : Vmax + i ≤ Vmax * r + r ^ 2 := by
          have : Vmax ≤ Vmax * r := Nat.le_mul_of_pos_right Vmax (by omega)
          have : i ≤ r ^ 2 := by nlinarith
          omega
        omega)
      rw [show ∏ _i ∈ Finset.range r, t = t ^ r by simp] at hsub_prod
      have hterm_eq : ∀ i ∈ Finset.range r,
          (Vmax + i) * ∏ _j ∈ (Finset.range r).erase i, t = (Vmax + i) * t ^ (r - 1) := by
        intro i hi; rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range]
      rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul, h1] at hsub_prod
      have hsum_ub : ∑ i ∈ Finset.range r, (Vmax + i) ≤ Vmax * r + r ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.card_range]
        rw [Finset.sum_range_id r]
        have hle1 : r * (r - 1) ≤ r ^ 2 := by
          calc r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
            _ = r ^ 2 := by ring
        have hle : r * (r - 1) / 2 ≤ r ^ 2 := (Nat.div_le_self _ 2).trans hle1
        have hc : r * Vmax = Vmax * r := mul_comm r Vmax
        omega
      have ht_pow : t ^ r = t * t ^ (r - 1) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
      have h34 : 3 * t ^ r ≤ 4 * ∏ i ∈ Finset.range r, (t - Vmax - i) := by
        have h1' : 4 * (∑ i ∈ Finset.range r, (Vmax + i)) * t ^ (r - 1) ≤ t * t ^ (r - 1) :=
          Nat.mul_le_mul_right (t ^ (r - 1)) (by omega : 4 * ∑ i ∈ Finset.range r, (Vmax + i) ≤ t)
        rw [← ht_pow] at h1'
        have h4s : 4 * t ^ r ≤ 4 * (∏ i ∈ Finset.range r, (t - Vmax - i)) +
            4 * ((∑ i ∈ Finset.range r, (Vmax + i)) * t ^ (r - 1)) := by
          have h4m := Nat.mul_le_mul_left 4 hsub_prod
          rw [mul_add] at h4m; exact h4m
        have h1'' : 4 * ((∑ i ∈ Finset.range r, (Vmax + i)) * t ^ (r - 1)) ≤ t ^ r := by
          rwa [← mul_assoc]
        omega
      have hn_34 : 2 * n ≤ 3 * (n - Vmax) := by
        have h4V : 4 * Vmax ≤ t := by
          have : 1 ≤ r := by omega
          calc 4 * Vmax ≤ 4 * (Vmax * r) := Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_right Vmax this)
            _ ≤ 4 * (Vmax * r + r ^ 2) := Nat.mul_le_mul_left 4 (Nat.le_add_right _ _)
            _ ≤ t := ht_r
        have hmt : t ≤ n := by
          have hm1 : 1 ≤ m := by omega
          have : t ≤ m * t := Nat.le_mul_of_pos_left t hm1
          omega
        omega
      have hmul := Nat.mul_le_mul hn_34 h34
      have : 6 * (n * t ^ r) ≤ 12 * ((n - Vmax) * ∏ i ∈ Finset.range r, (t - Vmax - i)) := by linarith
      omega
    calc n * r.factorial * t ^ r
        = r.factorial * (n * t ^ r) := by ring
      _ ≤ r.factorial * (2 * ((n - Vmax) * ∏ i ∈ Finset.range r, (t - Vmax - i))) :=
          Nat.mul_le_mul_left _ hprod_lb
      _ = 2 * (∑ _π ∈ seqs, ((n - Vmax) * ∏ i ∈ Finset.range r, (t - Vmax - i))) := by
          rw [Finset.sum_const, smul_eq_mul, hseqs_card]; ring
      _ ≤ 2 * ∑ π ∈ seqs, (walksOf π).card := Nat.mul_le_mul_left 2 (Finset.sum_le_sum hwalk_lb)
      _ = 2 * (seqs.biUnion walksOf).card := by rw [Finset.card_biUnion hdisj]
      _ ≤ 2 * P_R.card := Nat.mul_le_mul_left 2 (Finset.card_le_card hsub_P)
  let posPairs := pairs.filter (fun uv => ∃ p ∈ P_R, p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2)
  have hPR_ub : P_R.card ≤ posPairs.card * (r.factorial * t ^ (r - 1)) := by
    have hsum_eq : P_R.card = ∑ uv ∈ posPairs,
        (P_R.filter (fun p => p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp only [mem_biUnion, mem_filter]
        constructor
        · intro hp
          have hne : p 0 ≠ p ⟨r, by omega⟩ := (mem_filter.mp hp).2.1.1.ne (by
            intro h; have := congrArg Fin.val h; simp at this; omega)
          exact ⟨(p 0, p ⟨r, by omega⟩),
            mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hne⟩, p, hp, rfl, rfl⟩, hp, rfl, rfl⟩
        · rintro ⟨_, _, hp, _, _⟩; exact hp
      · intro uv₁ _ uv₂ _ hne; show Disjoint _ _
        rw [Finset.disjoint_left]; intro p h1 h2
        exact hne (Prod.ext ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
          ((mem_filter.mp h1).2.2.symm.trans (mem_filter.mp h2).2.2))
    refine (le_of_eq hsum_eq).trans ?_
    have hsum_ub : ∑ uv ∈ posPairs, (P_R.filter (fun p => p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2)).card ≤
        ∑ _uv ∈ posPairs, r.factorial * t ^ (r - 1) := Finset.sum_le_sum fun uv _ => by
      have hsub : P_R.filter (fun p => p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2) ⊆
          (rainbowPathsUV c r uv.1 uv.2).filter (fun p => pathColors c p = R) := fun p hp => by
        rcases mem_filter.mp hp with ⟨hpR, h0, hrp⟩
        rcases mem_filter.mp hpR with ⟨_, hrain, hcol, _⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, h0, hrp, hrain⟩, hcol⟩
      exact (Finset.card_le_card hsub).trans
        (card_pathsUV_with_colorSet_le c hn (by omega) uv.1 uv.2 R hR_card)
    simpa [Finset.sum_const, smul_eq_mul] using hsum_ub
  have ht_p : t ^ r = t * t ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ, mul_comm]
  have hpos_d : 0 < r.factorial * t ^ (r - 1) := by positivity
  have hmul_le : ∀ a b d : ℕ, 0 < d → a * d ≤ b * d → a ≤ b := fun _ _ _ hd h =>
    Nat.le_of_mul_le_mul_right h hd
  refine hmul_le (n * t) (2 * posPairs.card) (r.factorial * t ^ (r - 1)) hpos_d ?_
  rw [show n * t * (r.factorial * t ^ (r - 1)) = n * r.factorial * (t * t ^ (r - 1)) by ring,
    ← ht_p, show 2 * posPairs.card * (r.factorial * t ^ (r - 1)) = 2 * (posPairs.card * (r.factorial * t ^ (r - 1))) by ring]
  exact hPR_lb.trans (Nat.mul_le_mul_left 2 hPR_ub)

open Classical in
/-- **Random Color-Bucketing + Summed-Markov Lemma (`bad_bucket_frac_lt_inv_s`):**
Strictly less than `1 / s` fraction of `m_i`-subsets `C ⊆ Fin m` fail to contain a
`Vmax`-resilient rainbow `C_{r + ℓ}`! -/
lemma bad_bucket_frac_lt_inv_s {n m t s r ℓ b Vmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hs : 1 ≤ s) (hr : 2 ≤ r) (hℓ : 3 ≤ ℓ)
    (hℓm : ℓ ≤ m) (hb1 : 1 ≤ b) (hrbm : r + b ≤ m)
    (ht_r : 4 * (Vmax * r + r ^ 2) ≤ t)
    (hw : 0 < 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      ((Vmax + r - 1 : ℕ) : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ))
    (hexp :
      let w_res : ℝ := 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
        ((Vmax + r - 1 : ℕ) : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)
      let μ_0 : ℝ := w_res * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))
      let S_0 : ℝ := (1 / w_res) * ∑ j ∈ Finset.Ico 1 ℓ,
        (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j
      let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
      Real.log (2 * (s : ℝ) * (m : ℝ) / binMass m b b) <
        (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0))) :
    let m_i := r + b
    let badC := (Finset.univ.powersetCard m_i).filter (fun C : Finset (Fin m) =>
      ∃ V₀ : Finset (Fin n), V₀.card ≤ Vmax ∧
        ∀ φ : Fin (r + ℓ) → Fin n,
          (Function.Injective φ ∧
            (∀ a : Fin (r + ℓ), φ a ∉ V₀) ∧
            (∀ a₁ a₂ : Fin (r + ℓ), (graphCycle (r + ℓ)).Adj a₁ a₂ → c.color (φ a₁) (φ a₂) ∈ C) ∧
            (∀ a₁ a₂ b₁ b₂ : Fin (r + ℓ), (graphCycle (r + ℓ)).Adj a₁ a₂ →
              (graphCycle (r + ℓ)).Adj b₁ b₂ →
              c.color (φ a₁) (φ a₂) = c.color (φ b₁) (φ b₂) →
              (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁))) → False)
    (s : ℝ) * (badC.card : ℝ) < (m.choose m_i : ℝ) := by
  classical
  intro m_i badC
  have hm_pos : 0 < m := by omega
  have hm_r : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hb_le : b ≤ m := by omega
  have ht_pos : 0 < t := by
    have : 4 ≤ 4 * (Vmax * r + r ^ 2) := by nlinarith
    omega
  have hn_ge2 : 2 ≤ n := by nlinarith
  have hmode_pos : 0 < binMass m b b :=
    lt_of_lt_of_le (by positivity) (binMass_mode_ge_chebyshev hm_pos hb1 hb_le)
  let Vcap := Vmax + r - 1
  let thresh := Vcap * (ℓ - 1) * ℓ.factorial * t ^ (ℓ - 2)
  let Bad (u v : Fin n) : Finset (Finset (Fin m)) :=
    (Finset.univ.powersetCard b).filter (fun B =>
      ∀ T ∈ Finset.univ.powersetCard ℓ,
        thresh < ((rainbowPathsUV c ℓ u v).filter (fun p => pathColors c p = T)).card → ¬ T ⊆ B)
  have hpair_bad : ∀ u v : Fin n, u ≠ v →
      ((Bad u v).card : ℝ) / (m.choose b : ℝ) < 1 / (2 * (s : ℝ) * (m : ℝ)) := by
    intro u v huv
    have hjb := card_resilient_avoid_le_janson (Vmax := Vcap) c hn hℓ hℓm hb1 hb_le u v huv hw
    let w_res : ℝ := 1 - (ℓ : ℝ) ^ 2 / (m : ℝ) - (ℓ : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      (Vcap : ℝ) * ((ℓ - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)
    let μ_0 : ℝ := w_res * (b : ℝ) ^ ℓ / ((m : ℝ) * (ℓ.factorial : ℝ))
    let S_0 : ℝ := (1 / w_res) * ∑ j ∈ Finset.Ico 1 ℓ,
      (ℓ.choose j : ℝ) * ((ℓ.factorial : ℝ) / ((ℓ - j).factorial : ℝ)) / (b : ℝ) ^ j
    let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
    have hexp_lt : Real.exp (-(if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0))) <
        binMass m b b / (2 * (s : ℝ) * (m : ℝ)) := by
      have h1 := Real.exp_lt_exp.mpr (show -(if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)) <
          -Real.log (2 * (s : ℝ) * (m : ℝ) / binMass m b b) by linarith)
      rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity), inv_div] at h1
      exact h1
    have hcomb := lt_of_le_of_lt hjb hexp_lt
    rw [← show binMass m b b * (1 / (2 * (s : ℝ) * (m : ℝ))) = binMass m b b / (2 * (s : ℝ) * (m : ℝ)) by ring] at hcomb
    exact lt_of_mul_lt_mul_left hcomb hmode_pos.le
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter (fun uv => uv.1 ≠ uv.2)
  have hpairs_card : pairs.card = n * (n - 1) := by
    have : pairs = Finset.univ.offDiag := by ext ⟨u, v⟩; simp [pairs]
    rw [this, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin]
    cases n with
    | zero => simp
    | succ k => simp [Nat.mul_succ]
  have hbad_lb : ∀ C ∈ badC,
      ((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ) ≤
        ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) := by
    intro C hC
    rcases mem_filter.mp hC with ⟨hC_pow, V₀, hV₀, hno_cyc⟩
    have hC_card : C.card = m_i := (mem_powersetCard.mp hC_pow).2
    have hper_B : ∀ B ∈ C.powersetCard b,
        (n * t : ℝ) / 2 ≤ ((pairs.filter (fun uv => B ∈ Bad uv.1 uv.2)).card : ℝ) := by
      intro B hB
      have hB_sub : B ⊆ C := (mem_powersetCard.mp hB).1
      have hB_card : B.card = b := (mem_powersetCard.mp hB).2
      let R := C \ B
      have hR_card : R.card = r := by rw [Finset.card_sdiff_of_subset hB_sub, hC_card, hB_card]; omega
      let P_R := (Finset.univ : Finset (Fin (r + 1) → Fin n)).filter (fun p =>
        IsRainbowPath c r p ∧ pathColors c p = R ∧ ∀ i : Fin (r + 1), p i ∉ V₀)
      let posPairs := pairs.filter (fun uv => ∃ p ∈ P_R, p 0 = uv.1 ∧ p ⟨r, by omega⟩ = uv.2)
      have hpos_lb := card_posPairs_avoiding_lb c hn hr ht_r R hR_card V₀ hV₀
      have hpos_sub : posPairs ⊆ pairs.filter (fun uv => B ∈ Bad uv.1 uv.2) := by
        intro ⟨u, v⟩ huv
        rcases mem_filter.mp huv with ⟨huv_p, p, hpR, hp0, hpr⟩
        refine mem_filter.mpr ⟨huv_p, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _, hB_card⟩, ?_⟩⟩
        intro T hT hheavy hTB
        let intP : Finset (Fin n) :=
          (Finset.univ.filter (fun j : Fin (r + 1) => 0 < j.val ∧ j.val < r)).image p
        have hintP_card : intP.card ≤ r - 1 := by
          calc intP.card ≤ (Finset.univ.filter (fun j : Fin (r + 1) => 0 < j.val ∧ j.val < r)).card :=
                Finset.card_image_le
            _ = (Finset.Ioo 0 r).card := Finset.card_bij (fun j _ => j.val)
                (fun j hj => mem_Ioo.mpr (mem_filter.mp hj).2)
                (fun _ _ _ _ h => Fin.ext h)
                (fun x hx => ⟨⟨x, by have := (mem_Ioo.mp hx).2; omega⟩,
                  mem_filter.mpr ⟨mem_univ _, mem_Ioo.mp hx⟩, rfl⟩)
            _ = r - 1 := by simp [Nat.card_Ioo]
        have hVtot : (V₀ ∪ intP).card ≤ Vcap := (Finset.card_union_le V₀ intP).trans (by omega)
        rcases exists_resilient_path_disjoint c hn (by omega) u v T
            (mem_powersetCard.mp hT).2 hheavy (V₀ ∪ intP) hVtot with
          ⟨q, hq_p, hq_c, hq_disj⟩
        rcases mem_filter.mp hpR with ⟨_, hp_rain, hp_col, hp_notV⟩
        rcases mem_filter.mp hq_p with ⟨_, hq0, hql, hq_rain⟩
        let φ : Fin (r + ℓ) → Fin n := fun a =>
          if h : a.val ≤ r then p ⟨a.val, by omega⟩ else q ⟨r + ℓ - a.val, by omega⟩
        apply hno_cyc φ
        have hedge_idx : ∀ a₁ a₂ : Fin (r + ℓ), (graphCycle (r + ℓ)).Adj a₁ a₂ →
            (∃ i : Fin r, c.color (φ a₁) (φ a₂) = c.color (p i.castSucc) (p i.succ) ∧
              ((a₁.val = i.val ∧ a₂.val = i.val + 1) ∨ (a₂.val = i.val ∧ a₁.val = i.val + 1))) ∨
            (∃ j : Fin ℓ, c.color (φ a₁) (φ a₂) = c.color (q j.castSucc) (q j.succ) ∧
              ((a₁.val = (r + ℓ - (j.val + 1)) % (r + ℓ) ∧ a₂.val = (r + ℓ - j.val) % (r + ℓ)) ∨
               (a₂.val = (r + ℓ - (j.val + 1)) % (r + ℓ) ∧ a₁.val = (r + ℓ - j.val) % (r + ℓ)))) := by
          intro a₁ a₂ hadj
          dsimp only [graphCycle] at hadj
          have hfwd : ∀ x y : Fin (r + ℓ), (x.val + 1) % (r + ℓ) = y.val →
              (∃ i : Fin r, c.color (φ x) (φ y) = c.color (p i.castSucc) (p i.succ) ∧
                x.val = i.val ∧ y.val = i.val + 1) ∨
              (∃ j : Fin ℓ, c.color (φ x) (φ y) = c.color (q j.castSucc) (q j.succ) ∧
                x.val = (r + ℓ - (j.val + 1)) % (r + ℓ) ∧ y.val = (r + ℓ - j.val) % (r + ℓ)) := by
            intro x y hy
            by_cases hx : x.val < r
            · have hy_eq : y.val = x.val + 1 := by rw [← hy, Nat.mod_eq_of_lt (by omega)]
              left; exact ⟨⟨x.val, hx⟩, by simp [φ, show x.val ≤ r by omega, hy_eq, hx], rfl, hy_eq⟩
            · right; refine ⟨⟨r + ℓ - x.val - 1, by omega⟩, ?_, ?_, ?_⟩
              · by_cases hxr : x.val = r
                · have hy_eq : y.val = r + 1 := by rw [← hy, hxr, Nat.mod_eq_of_lt (by omega)]
                  simp only [φ, show x.val ≤ r by omega, show ¬ (y.val ≤ r) by omega, ↓reduceDIte]
                  have h1p : (⟨x.val, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := Fin.ext hxr
                  have h2q : (⟨r + ℓ - y.val, by omega⟩ : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).castSucc :=
                    Fin.ext (by change r + ℓ - y.val = r + ℓ - x.val - 1; omega)
                  have h3q : (⟨ℓ, by omega⟩ : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).succ :=
                    Fin.ext (by change ℓ = r + ℓ - x.val - 1 + 1; omega)
                  rw [h1p, hpr, ← hql, h2q, h3q, c.symm]
                · by_cases hxl : x.val = r + ℓ - 1
                  · have hy_eq : y.val = 0 := by rw [← hy, show x.val + 1 = r + ℓ by omega, Nat.mod_self]
                    simp only [φ, show ¬ (x.val ≤ r) by omega, show y.val ≤ r by omega, ↓reduceDIte]
                    have h1p : (⟨y.val, by omega⟩ : Fin (r + 1)) = 0 := Fin.ext hy_eq
                    have h2q : (⟨r + ℓ - x.val, by omega⟩ : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).succ :=
                      Fin.ext (by simp; omega)
                    have h3q : (0 : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).castSucc :=
                      Fin.ext (by simp; omega)
                    rw [h1p, hp0, ← hq0, h2q, h3q, c.symm]
                  · have hy_eq : y.val = x.val + 1 := by rw [← hy, Nat.mod_eq_of_lt (by omega)]
                    simp only [φ, show ¬ (x.val ≤ r) by omega, show ¬ (y.val ≤ r) by omega, ↓reduceDIte]
                    have h2q : (⟨r + ℓ - x.val, by omega⟩ : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).succ :=
                      Fin.ext (by simp; omega)
                    have h3q : (⟨r + ℓ - y.val, by omega⟩ : Fin ℓ.succ) = (⟨r + ℓ - x.val - 1, by omega⟩ : Fin ℓ).castSucc :=
                      Fin.ext (by simp; omega)
                    rw [h2q, h3q, c.symm]
              · dsimp only
                rw [show r + ℓ - (r + ℓ - x.val - 1 + 1) = x.val by omega, Nat.mod_eq_of_lt x.isLt]
              · by_cases hxl : x.val = r + ℓ - 1
                · have hy_eq : y.val = 0 := by rw [← hy, show x.val + 1 = r + ℓ by omega, Nat.mod_self]
                  dsimp only
                  rw [show r + ℓ - (r + ℓ - x.val - 1) = r + ℓ by omega, Nat.mod_self, hy_eq]
                · have hy_eq : y.val = x.val + 1 := by rw [← hy, Nat.mod_eq_of_lt (by omega)]
                  dsimp only
                  rw [show r + ℓ - (r + ℓ - x.val - 1) = x.val + 1 by omega,
                    Nat.mod_eq_of_lt (by omega), hy_eq]
          rcases hadj with ⟨_, h | h⟩
          · rcases hfwd a₁ a₂ h with ⟨i, hi, ha, hb⟩ | ⟨j, hj, ha, hb⟩
            · exact Or.inl ⟨i, hi, Or.inl ⟨ha, hb⟩⟩
            · exact Or.inr ⟨j, hj, Or.inl ⟨ha, hb⟩⟩
          · rcases hfwd a₂ a₁ h with ⟨i, hi, ha, hb⟩ | ⟨j, hj, ha, hb⟩
            · exact Or.inl ⟨i, by rw [c.symm]; exact hi, Or.inr ⟨ha, hb⟩⟩
            · exact Or.inr ⟨j, by rw [c.symm]; exact hj, Or.inr ⟨ha, hb⟩⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro a₁ a₂ heq
          by_cases h1 : a₁.val ≤ r <;> by_cases h2 : a₂.val ≤ r
          · simp only [φ, h1, h2, ↓reduceDIte] at heq; exact Fin.ext (by simpa using congrArg Fin.val (hp_rain.1 heq))
          · simp [φ, h1, h2] at heq
            by_cases ha0 : a₁.val = 0
            · have ha2lt := a₂.isLt
              have := congrArg Fin.val (hq_rain.1 (show q ⟨r + ℓ - a₂.val, by omega⟩ = q 0 by
                rw [hq0]; dsimp only at hp0; rw [← hp0]; exact heq.symm.trans (by congr 1; exact Fin.ext ha0)))
              simp at this; omega
            · by_cases har : a₁.val = r
              · have ha2lt := a₂.isLt
                have := congrArg Fin.val (hq_rain.1 (show q ⟨r + ℓ - a₂.val, by omega⟩ = q ⟨ℓ, by omega⟩ by
                  rw [hql]; dsimp only at hpr; rw [← hpr]; exact heq.symm.trans (by congr 1; exact Fin.ext har)))
                simp at this; omega
              · have ha2lt := a₂.isLt
                have ha1_pos : 0 < a₁.val := Nat.pos_of_ne_zero ha0
                have ha1_lt : a₁.val < r := lt_of_le_of_ne h1 har
                have hmem_int : p ⟨a₁.val, by omega⟩ ∈ intP :=
                  mem_image.mpr ⟨(⟨a₁.val, by omega⟩ : Fin (r + 1)), mem_filter.mpr ⟨mem_univ _, ha1_pos, ha1_lt⟩, rfl⟩
                exact (hq_disj ⟨r + ℓ - a₂.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                  (mem_union_right _ (by rw [← heq]; exact hmem_int))).elim
          · simp [φ, h1, h2] at heq
            by_cases ha0 : a₂.val = 0
            · have ha1lt := a₁.isLt
              have := congrArg Fin.val (hq_rain.1 (show q ⟨r + ℓ - a₁.val, by omega⟩ = q 0 by
                rw [hq0]; dsimp only at hp0; rw [← hp0]; exact heq.trans (by congr 1; exact Fin.ext ha0)))
              simp at this; omega
            · by_cases har : a₂.val = r
              · have ha1lt := a₁.isLt
                have := congrArg Fin.val (hq_rain.1 (show q ⟨r + ℓ - a₁.val, by omega⟩ = q ⟨ℓ, by omega⟩ by
                  rw [hql]; dsimp only at hpr; rw [← hpr]; exact heq.trans (by congr 1; exact Fin.ext har)))
                simp at this; omega
              · have ha1lt := a₁.isLt
                have ha2_pos : 0 < a₂.val := Nat.pos_of_ne_zero ha0
                have ha2_lt : a₂.val < r := lt_of_le_of_ne h2 har
                have hmem_int : p ⟨a₂.val, by omega⟩ ∈ intP :=
                  mem_image.mpr ⟨(⟨a₂.val, by omega⟩ : Fin (r + 1)), mem_filter.mpr ⟨mem_univ _, ha2_pos, ha2_lt⟩, rfl⟩
                exact (hq_disj ⟨r + ℓ - a₁.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
                  (mem_union_right _ (by rw [heq]; exact hmem_int))).elim
          · simp [φ, h1, h2] at heq
            have ha1lt := a₁.isLt; have ha2lt := a₂.isLt
            have := congrArg Fin.val (hq_rain.1 heq); simp at this; exact Fin.ext (by omega)
        · intro a; by_cases ha : a.val ≤ r
          · simp [φ, ha]; exact hp_notV ⟨a.val, by omega⟩
          · have halt := a.isLt
            simp [φ, ha]; exact fun hw =>
              hq_disj ⟨r + ℓ - a.val, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) (mem_union_left _ hw)
        · intro a₁ a₂ ha
          rcases hedge_idx a₁ a₂ ha with ⟨i, hi, _⟩ | ⟨j, hj, _⟩
          · rw [hi]; have hm : c.color (p i.castSucc) (p i.succ) ∈ pathColors c p :=
              mem_image.mpr ⟨i, mem_univ _, rfl⟩
            rw [hp_col] at hm; exact (mem_sdiff.mp hm).1
          · rw [hj]; have hm : c.color (q j.castSucc) (q j.succ) ∈ pathColors c q :=
              mem_image.mpr ⟨j, mem_univ _, rfl⟩
            rw [hq_c] at hm; exact hB_sub (hTB hm)
        · intro a₁ a₂ b₁ b₂ ha1 ha2 hceq
          rcases hedge_idx a₁ a₂ ha1 with ⟨i1, hi1, hp1⟩ | ⟨j1, hj1, hq1⟩ <;>
            rcases hedge_idx b₁ b₂ ha2 with ⟨i2, hi2, hp2⟩ | ⟨j2, hj2, hq2⟩
          · have heq : i1 = i2 := hp_rain.2 i1 i2 (by rw [← hi1, ← hi2, hceq])
            subst heq
            rcases hp1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hp2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
          · exfalso
            have hm1 : c.color (p i1.castSucc) (p i1.succ) ∈ R := by
              rw [← hp_col]; exact mem_image.mpr ⟨i1, mem_univ _, rfl⟩
            have hm2 : c.color (q j2.castSucc) (q j2.succ) ∈ T := by
              rw [← hq_c]; exact mem_image.mpr ⟨j2, mem_univ _, rfl⟩
            rw [hi1, hj2] at hceq; exact (mem_sdiff.mp hm1).2 (hTB (hceq ▸ hm2))
          · exfalso
            have hm1 : c.color (q j1.castSucc) (q j1.succ) ∈ T := by
              rw [← hq_c]; exact mem_image.mpr ⟨j1, mem_univ _, rfl⟩
            have hm2 : c.color (p i2.castSucc) (p i2.succ) ∈ R := by
              rw [← hp_col]; exact mem_image.mpr ⟨i2, mem_univ _, rfl⟩
            rw [hj1, hi2] at hceq; exact (mem_sdiff.mp hm2).2 (hTB (hceq.symm ▸ hm1))
          · have heq : j1 = j2 := hq_rain.2 (by dsimp only; rw [← hj1, ← hj2, hceq])
            subst heq
            rcases hq1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hq2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inr ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
            · exact Or.inl ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
      have : (n * t : ℝ) / 2 ≤ (posPairs.card : ℝ) := by
        have : (n * t : ℝ) ≤ 2 * (posPairs.card : ℝ) := by exact_mod_cast hpos_lb
        linarith
      exact this.trans (Nat.cast_le.mpr (Finset.card_le_card hpos_sub))
    have hsum_swap : ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) =
        ∑ B ∈ C.powersetCard b, ((pairs.filter (fun uv => B ∈ Bad uv.1 uv.2)).card : ℝ) := by
      norm_cast
      have h1 : ∀ uv : Fin n × Fin n,
          (Bad uv.1 uv.2 ∩ C.powersetCard b).card =
          ∑ B ∈ C.powersetCard b, if B ∈ Bad uv.1 uv.2 then 1 else 0 := fun uv => by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext B; simp [Finset.mem_inter, and_comm]
      simp_rw [h1]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun B _ => by rw [Finset.sum_boole, Nat.cast_id]
    rw [hsum_swap, show ((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) = (n * t : ℝ) / 2 by
      have : n - 1 = m * t := by omega
      rw [this]; push_cast; field_simp [hm_r.ne']]
    calc (n * t : ℝ) / 2 * (m_i.choose b : ℝ)
        = ∑ _B ∈ C.powersetCard b, (n * t : ℝ) / 2 := by
            rw [Finset.sum_const, Finset.card_powersetCard, hC_card, nsmul_eq_mul]; ring
      _ ≤ ∑ B ∈ C.powersetCard b, ((pairs.filter (fun uv => B ∈ Bad uv.1 uv.2)).card : ℝ) :=
            Finset.sum_le_sum hper_B
  have havg_le : ∑ C ∈ Finset.univ.powersetCard m_i,
        ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) <
      (m.choose m_i : ℝ) * ((n * (n - 1) : ℕ) : ℝ) / (2 * (s : ℝ) * (m : ℝ)) * (m_i.choose b : ℝ) := by
    rw [Finset.sum_comm]
    have hdc : ∀ uv ∈ pairs,
        ∑ C ∈ Finset.univ.powersetCard m_i, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) =
        ((Bad uv.1 uv.2).card : ℝ) * ((m - b).choose (m_i - b) : ℝ) := by
      intro uv _; norm_cast
      have h1 : ∀ C : Finset (Fin m), (Bad uv.1 uv.2 ∩ C.powersetCard b).card =
          ∑ B ∈ Bad uv.1 uv.2, if B ⊆ C then 1 else 0 := fun C => by
        rw [Finset.sum_boole, Nat.cast_id]; congr 1; ext B
        simp only [mem_inter, mem_powersetCard, mem_filter]
        exact ⟨fun ⟨hB, hBC, _⟩ => ⟨hB, hBC⟩,
               fun ⟨hB, hBC⟩ => ⟨hB, hBC, (mem_powersetCard.mp (mem_filter.mp hB).1).2⟩⟩
      simp_rw [h1]; rw [Finset.sum_comm]
      have hper : ∀ B ∈ Bad uv.1 uv.2,
          (∑ C ∈ Finset.univ.powersetCard m_i, if B ⊆ C then 1 else 0) = (m - b).choose (m_i - b) := by
        intro B hB
        have hB_card : B.card = b := (mem_powersetCard.mp (mem_filter.mp hB).1).2
        rw [Finset.sum_boole, Nat.cast_id]
        have hbij : ((Finset.univ.powersetCard m_i).filter (fun C => B ⊆ C)).card =
            ((Finset.univ \ B).powersetCard (m_i - b)).card :=
          Finset.card_bij (fun C _ => C \ B)
            (fun C hC => mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) subset_rfl,
              by rw [Finset.card_sdiff_of_subset (mem_filter.mp hC).2,
                  (mem_powersetCard.mp (mem_filter.mp hC).1).2, hB_card]⟩)
            (fun C₁ h1 C₂ h2 heq => by
              rw [← Finset.union_sdiff_of_subset (mem_filter.mp h1).2,
                ← Finset.union_sdiff_of_subset (mem_filter.mp h2).2, heq])
            (fun D hD => by
              have hdisj : Disjoint B D := Finset.disjoint_sdiff.mono_right (mem_powersetCard.mp hD).1
              exact ⟨B ∪ D, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _,
                by rw [Finset.card_union_of_disjoint hdisj, hB_card, (mem_powersetCard.mp hD).2]; omega⟩,
                Finset.subset_union_left⟩, Finset.union_sdiff_cancel_left hdisj⟩)
        rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_fin, hB_card]
      rw [Finset.sum_congr rfl hper, Finset.sum_const, smul_eq_mul]
    have hch_id : (m - b).choose (m_i - b) * m.choose b = m.choose m_i * m_i.choose b := by
      have h := Nat.choose_mul (n := m) (k := m_i) (s := b) (by omega)
      linarith
    have hstrict : ∑ uv ∈ pairs, ((Bad uv.1 uv.2).card : ℝ) * ((m - b).choose (m_i - b) : ℝ) <
        ∑ _uv ∈ pairs, ((m.choose b : ℝ) / (2 * (s : ℝ) * (m : ℝ))) * ((m - b).choose (m_i - b) : ℝ) := by
      refine Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by rw [hpairs_card]; exact Nat.mul_pos (by omega) (by omega))) fun uv huv => ?_
      have hch_pos : (0 : ℝ) < (m.choose b : ℝ) := by exact_mod_cast Nat.choose_pos hb_le
      have hmb_pos : (0 : ℝ) < ((m - b).choose (m_i - b) : ℝ) := by
        exact_mod_cast Nat.choose_pos (by omega)
      have hlt := hpair_bad uv.1 uv.2 (mem_filter.mp huv).2
      exact mul_lt_mul_of_pos_right (by
        rwa [div_lt_iff₀ hch_pos, show 1 / (2 * (s : ℝ) * (m : ℝ)) * (m.choose b : ℝ) =
          (m.choose b : ℝ) / (2 * (s : ℝ) * (m : ℝ)) by ring] at hlt) hmb_pos
    rw [Finset.sum_congr rfl hdc]
    refine lt_of_lt_of_eq hstrict ?_
    rw [Finset.sum_const, nsmul_eq_mul, hpairs_card]
    have hch_id_r : ((m - b).choose (m_i - b) : ℝ) * (m.choose b : ℝ) =
        (m.choose m_i : ℝ) * (m_i.choose b : ℝ) := by exact_mod_cast hch_id
    calc ((n * (n - 1) : ℕ) : ℝ) *
          ((m.choose b : ℝ) / (2 * (s : ℝ) * (m : ℝ)) * ((m - b).choose (m_i - b) : ℝ))
        = ((n * (n - 1) : ℕ) : ℝ) / (2 * (s : ℝ) * (m : ℝ)) *
            (((m - b).choose (m_i - b) : ℝ) * (m.choose b : ℝ)) := by ring
      _ = (m.choose m_i : ℝ) * ((n * (n - 1) : ℕ) : ℝ) / (2 * (s : ℝ) * (m : ℝ)) *
            (m_i.choose b : ℝ) := by rw [hch_id_r]; ring
  have hsum_bad_le : (badC.card : ℝ) * (((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ)) ≤
      ∑ C ∈ Finset.univ.powersetCard m_i,
        ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) := by
    calc (badC.card : ℝ) * (((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ))
        = ∑ _C ∈ badC, ((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ) := by simp
      _ ≤ ∑ C ∈ badC, ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) :=
            Finset.sum_le_sum hbad_lb
      _ ≤ ∑ C ∈ Finset.univ.powersetCard m_i,
            ∑ uv ∈ pairs, ((Bad uv.1 uv.2 ∩ C.powersetCard b).card : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hcomb := lt_of_le_of_lt hsum_bad_le havg_le
  have hfac_pos : (0 : ℝ) < ((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ) := by
    have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
    have : 0 < m_i.choose b := Nat.choose_pos (by omega)
    positivity
  rw [show (m.choose m_i : ℝ) * ((n * (n - 1) : ℕ) : ℝ) / (2 * (s : ℝ) * (m : ℝ)) * (m_i.choose b : ℝ) =
      ((m.choose m_i : ℝ) / (s : ℝ)) * (((n * (n - 1) : ℕ) : ℝ) / (2 * (m : ℝ)) * (m_i.choose b : ℝ)) by
    field_simp [show (0 : ℝ) < (s : ℝ) by exact_mod_cast hs, hm_r.ne']] at hcomb
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hlt1 : (badC.card : ℝ) < (m.choose m_i : ℝ) / (s : ℝ) := lt_of_mul_lt_mul_right hcomb hfac_pos.le
  rw [mul_comm]
  exact (lt_div_iff₀ hs_pos).mp hlt1

private lemma sum_ite_one_eq_card_real {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ s, (if p x then (1 : ℝ) else 0) = ((s.filter p).card : ℝ) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

private def badCycleBucket {n m t : ℕ} (c : BalancedColoring n m t) (Vtot k : ℕ)
    (C : Finset (Fin m)) : Prop :=
  ∃ V₀ : Finset (Fin n), V₀.card ≤ Vtot ∧
    ∀ φ : Fin k → Fin n,
      (Function.Injective φ ∧
        (∀ a : Fin k, φ a ∉ V₀) ∧
        (∀ a₁ a₂ : Fin k, (graphCycle k).Adj a₁ a₂ → c.color (φ a₁) (φ a₂) ∈ C) ∧
        (∀ a₁ a₂ b₁ b₂ : Fin k, (graphCycle k).Adj a₁ a₂ →
          (graphCycle k).Adj b₁ b₂ →
          c.color (φ a₁) (φ a₂) = c.color (φ b₁) (φ b₂) →
          (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁))) → False

/-- **Headline 4 — ALL 2-Regular Graphs `C_{k₀} ⊔ ... ⊔ C_{k_{s-1}}` (`hasRainbow_disjointCycles`):**
Via Resilient Heavy Color Sets + Random Color-Bucketing (`Equiv.Perm`) + Summed-Markov! -/
theorem hasRainbow_disjointCycles {n m t s : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hs : 1 ≤ s)
    (rs ℓs bs : Fin s → ℕ)
    (hsum_m : ∑ i : Fin s, (rs i + bs i) ≤ m)
    (hr : ∀ i : Fin s, 2 ≤ rs i)
    (hℓ : ∀ i : Fin s, 3 ≤ ℓs i)
    (hℓm : ∀ i : Fin s, ℓs i ≤ m)
    (hb1 : ∀ i : Fin s, 1 ≤ bs i)
    (ht_r : ∀ i : Fin s, 4 * ((∑ j : Fin s, (rs j + ℓs j)) * rs i + rs i ^ 2) ≤ t)
    (hw : ∀ i : Fin s, 0 < 1 - (ℓs i : ℝ) ^ 2 / (m : ℝ) - (ℓs i : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      (((∑ j : Fin s, (rs j + ℓs j)) + rs i - 1 : ℕ) : ℝ) * ((ℓs i - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ))
    (hexp : ∀ i : Fin s,
      let w_res : ℝ := 1 - (ℓs i : ℝ) ^ 2 / (m : ℝ) - (ℓs i : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
        (((∑ j : Fin s, (rs j + ℓs j)) + rs i - 1 : ℕ) : ℝ) * ((ℓs i - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)
      let μ_0 : ℝ := w_res * (bs i : ℝ) ^ ℓs i / ((m : ℝ) * ((ℓs i).factorial : ℝ))
      let S_0 : ℝ := (1 / w_res) * ∑ j ∈ Finset.Ico 1 (ℓs i),
        ((ℓs i).choose j : ℝ) * (((ℓs i).factorial : ℝ) / ((ℓs i - j).factorial : ℝ)) / (bs i : ℝ) ^ j
      let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
      Real.log (2 * (s : ℝ) * (m : ℝ) / binMass m (bs i) (bs i)) <
        (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0))) :
    HasRainbow c (graphDisjointCycles (fun i => rs i + ℓs i)) := by
  classical
  let ks : Fin s → ℕ := fun i => rs i + ℓs i
  let ms : Fin s → ℕ := fun i => rs i + bs i
  let Vtot : ℕ := ∑ j : Fin s, ks j
  -- Define standard disjoint buckets `stdB i ⊆ Fin m` of size `ms i`.
  let stdB (i : Fin s) : Finset (Fin m) :=
    Finset.univ.filter (fun x : Fin m => cycleOff ms i ≤ x.val ∧ x.val < cycleOff ms i + ms i)
  have hstd_end : ∀ i : Fin s, cycleOff ms i + ms i ≤ m := fun i => by
    have hsub : (Finset.univ.filter (fun j : Fin s => j < i)).biUnion (fun j => ({j} : Finset (Fin s))) ⊆
        Finset.univ.erase i := fun j hj => by
      rcases mem_biUnion.mp hj with ⟨j', hj', heq⟩
      rw [mem_singleton.mp heq]
      exact mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj').2, mem_univ _⟩
    have hsum_le : cycleOff ms i + ms i ≤ ∑ j : Fin s, ms j := by
      rw [← Finset.add_sum_erase Finset.univ ms (mem_univ i), add_comm (ms i)]
      exact Nat.add_le_add_right (Finset.sum_le_sum_of_subset fun j hj =>
        mem_erase.mpr ⟨ne_of_lt (mem_filter.mp hj).2, mem_univ _⟩) _
    exact hsum_le.trans hsum_m
  have hstd_card : ∀ i : Fin s, (stdB i).card = ms i := fun i => by
    have hbij : (stdB i).card = (Finset.Ico (cycleOff ms i) (cycleOff ms i + ms i)).card :=
      Finset.card_bij (fun x _ => x.val)
        (fun x hx => mem_Ico.mpr (mem_filter.mp hx).2)
        (fun _ _ _ _ h => Fin.ext h)
        (fun y hy => ⟨⟨y, lt_of_lt_of_le (mem_Ico.mp hy).2 (hstd_end i)⟩,
          mem_filter.mpr ⟨mem_univ _, mem_Ico.mp hy⟩, rfl⟩)
    rw [hbij, Nat.card_Ico]; omega
  have hstd_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (stdB i₁) (stdB i₂) := by
    intro i₁ i₂ hne
    have hord : ∀ a b : Fin s, a < b → cycleOff ms a + ms a ≤ cycleOff ms b := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter (fun j : Fin s => j < a)) ⊆
          Finset.univ.filter (fun j : Fin s => j < b) := fun j hj => by
        rcases mem_insert.mp hj with rfl | hja
        · exact mem_filter.mpr ⟨mem_univ _, hab⟩
        · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hja).2 hab⟩
      have hna : a ∉ Finset.univ.filter (fun j : Fin s => j < a) := by simp
      calc cycleOff ms a + ms a
          = ∑ j ∈ insert a (Finset.univ.filter (fun j : Fin s => j < a)), ms j := by
              dsimp only [cycleOff]; rw [Finset.sum_insert hna, add_comm]
        _ ≤ cycleOff ms b := Finset.sum_le_sum_of_subset hsub
    rw [Finset.disjoint_left]; intro x h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (mem_filter.mp h1).2.2; have := (mem_filter.mp h2).2.1; have := hord i₁ i₂ hlt; omega
    · have := (mem_filter.mp h2).2.2; have := (mem_filter.mp h1).2.1; have := hord i₂ i₁ hgt; omega
  let isBadBucket (i : Fin s) (C : Finset (Fin m)) : Prop := badCycleBucket c Vtot (ks i) C
  have hex_perm : ∃ π : Equiv.Perm (Fin m), ∀ i : Fin s, ¬ isBadBucket i ((stdB i).image π) := by
    by_contra hall; push Not at hall
    have hsum_ge : (m.factorial : ℝ) ≤
        ∑ π : Equiv.Perm (Fin m), ∑ i : Fin s, if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0 := by
      calc (m.factorial : ℝ) = ∑ _π : Equiv.Perm (Fin m), (1 : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
        _ ≤ ∑ π : Equiv.Perm (Fin m), ∑ i : Fin s, if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0 :=
              Finset.sum_le_sum fun π _ => by
                rcases hall π with ⟨i₀, hi₀⟩
                calc (1 : ℝ) = (if isBadBucket i₀ ((stdB i₀).image π) then (1 : ℝ) else 0) := by simp [hi₀]
                  _ ≤ _ := Finset.single_le_sum (f := fun i : Fin s => if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0)
                      (fun i _ => by split_ifs <;> norm_num) (mem_univ i₀)
    have hsum_lt : ∑ π : Equiv.Perm (Fin m), ∑ i : Fin s,
          (if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0) < (m.factorial : ℝ) := by
      rw [Finset.sum_comm]
      have hper_i : ∀ i : Fin s,
          ∑ π : Equiv.Perm (Fin m), (if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0) <
            (m.factorial : ℝ) / (s : ℝ) := by
        intro i
        have hmi_le : ms i ≤ m := by have := hstd_end i; omega
        have hmarg := sum_perm_image_eq hmi_le (stdB i) (hstd_card i)
          (fun C => if isBadBucket i C then (1 : ℝ) else 0)
        have hbad_lt := bad_bucket_frac_lt_inv_s (Vmax := Vtot) c hn hs (hr i) (hℓ i) (hℓm i)
          (hb1 i) hmi_le (ht_r i) (hw i) (hexp i)
        have hsum_eq : ∑ C ∈ Finset.univ.powersetCard (ms i), (if badCycleBucket c Vtot (ks i) C then (1 : ℝ) else 0) =
            (((Finset.univ.powersetCard (ms i)).filter (badCycleBucket c Vtot (ks i))).card : ℝ) :=
          sum_ite_one_eq_card_real _ (badCycleBucket c Vtot (ks i))
        rw [hsum_eq] at hmarg
        have hch_pos : (0 : ℝ) < (m.choose (ms i) : ℝ) := by exact_mod_cast Nat.choose_pos hmi_le
        have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
        have hf_pos : (0 : ℝ) < (m.factorial : ℝ) := by positivity
        rw [lt_div_iff₀ hs_pos]
        have hbad_lt' : (s : ℝ) * (((Finset.univ.powersetCard (ms i)).filter (isBadBucket i)).card : ℝ) <
            (m.choose (ms i) : ℝ) := by
          refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card fun C hC => ?_))
            (Nat.cast_nonneg s)).trans_lt hbad_lt
          rcases Finset.mem_filter.mp hC with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨h1, h2⟩
        have h1 : (∑ π : Equiv.Perm (Fin m), if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0) *
            (s : ℝ) * (m.choose (ms i) : ℝ) < (m.factorial : ℝ) * (m.choose (ms i) : ℝ) := by
          calc (∑ π : Equiv.Perm (Fin m), if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0) *
                  (s : ℝ) * (m.choose (ms i) : ℝ)
              = (s : ℝ) * ((∑ π : Equiv.Perm (Fin m), if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0) *
                  (m.choose (ms i) : ℝ)) := by ring
            _ = (s : ℝ) * ((m.factorial : ℝ) *
                  (((Finset.univ.powersetCard (ms i)).filter (isBadBucket i)).card : ℝ)) := by rw [hmarg]
            _ = (m.factorial : ℝ) *
                  ((s : ℝ) * (((Finset.univ.powersetCard (ms i)).filter (isBadBucket i)).card : ℝ)) := by ring
            _ < (m.factorial : ℝ) * (m.choose (ms i) : ℝ) := mul_lt_mul_of_pos_left hbad_lt' hf_pos
        exact lt_of_mul_lt_mul_right h1 hch_pos.le
      calc ∑ i : Fin s, ∑ π : Equiv.Perm (Fin m), (if isBadBucket i ((stdB i).image π) then (1 : ℝ) else 0)
          < ∑ _i : Fin s, (m.factorial : ℝ) / (s : ℝ) :=
              Finset.sum_lt_sum_of_nonempty ⟨⟨0, hs⟩, mem_univ _⟩ fun i _ => hper_i i
        _ = (m.factorial : ℝ) := by
              rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
              field_simp [show (0 : ℝ) < (s : ℝ) by exact_mod_cast hs]
    linarith
  rcases hex_perm with ⟨π, hgood⟩
  -- Sequentially embed cycle `0, 1, ..., s - 1` avoiding all previously placed vertices!
  let B (i : Fin s) : Finset (Fin m) := (stdB i).image π
  have hB_disj : ∀ i₁ i₂ : Fin s, i₁ ≠ i₂ → Disjoint (B i₁) (B i₂) := fun i₁ i₂ hne => by
    rw [Finset.disjoint_left]; intro y h1 h2
    rcases mem_image.mp h1 with ⟨x₁, hx₁, rfl⟩
    rcases mem_image.mp h2 with ⟨x₂, hx₂, heq⟩
    have := π.injective heq
    exact Finset.disjoint_left.mp (hstd_disj i₁ i₂ hne) hx₁ (this ▸ hx₂)
  have hseq : ∀ L : ℕ, L ≤ s →
      ∃ ψ : (i : Fin s) → i.val < L → Fin (ks i) → Fin n,
        (∀ i₁ h1 a₁ i₂ h2 a₂, ψ i₁ h1 a₁ = ψ i₂ h2 a₂ → i₁ = i₂ ∧ a₁.val = a₂.val) ∧
        (∀ i h a₁ a₂, (graphCycle (ks i)).Adj a₁ a₂ → c.color (ψ i h a₁) (ψ i h a₂) ∈ B i) ∧
        (∀ i h a₁ a₂ b₁ b₂, (graphCycle (ks i)).Adj a₁ a₂ → (graphCycle (ks i)).Adj b₁ b₂ →
          c.color (ψ i h a₁) (ψ i h a₂) = c.color (ψ i h b₁) (ψ i h b₂) →
          (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) := by
    intro L hL
    induction L with
    | zero => exact ⟨fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ L ih =>
      rcases ih (by omega) with ⟨ψ, hψ_inj, hψ_col, hψ_rain⟩
      let i₀ : Fin s := ⟨L, by omega⟩
      let V₀ : Finset (Fin n) :=
        (Finset.univ.filter (fun i : Fin s => i.val < L)).biUnion fun i =>
          if h : i.val < L then Finset.univ.image (ψ i h) else ∅
      have hV₀_le : V₀.card ≤ Vtot := by
        calc V₀.card
            ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < L),
                (if h : i.val < L then Finset.univ.image (ψ i h) else ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin s => i.val < L), ks i :=
                Finset.sum_le_sum fun i hi => by
                  simp only [(mem_filter.mp hi).2, ↓reduceDIte]
                  exact Finset.card_image_le.trans (by simp)
          _ ≤ ∑ i : Fin s, ks i := Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hex_φ : ∃ φ : Fin (ks i₀) → Fin n,
          Function.Injective φ ∧
          (∀ a : Fin (ks i₀), φ a ∉ V₀) ∧
          (∀ a₁ a₂ : Fin (ks i₀), (graphCycle (ks i₀)).Adj a₁ a₂ → c.color (φ a₁) (φ a₂) ∈ B i₀) ∧
          (∀ a₁ a₂ b₁ b₂ : Fin (ks i₀), (graphCycle (ks i₀)).Adj a₁ a₂ →
            (graphCycle (ks i₀)).Adj b₁ b₂ →
            c.color (φ a₁) (φ a₂) = c.color (φ b₁) (φ b₂) →
            (a₁ = b₁ ∧ a₂ = b₂) ∨ (a₁ = b₂ ∧ a₂ = b₁)) := by
        by_contra hno; exact hgood i₀ ⟨V₀, hV₀_le, fun φ hφ => hno ⟨φ, hφ⟩⟩
      rcases hex_φ with ⟨φ, hφ_inj, hφ_notV, hφ_col, hφ_rain⟩
      let ψ' : (i : Fin s) → i.val < L + 1 → Fin (ks i) → Fin n := fun i h =>
        if hi : i.val < L then ψ i hi else fun a => φ (a.cast (congrArg ks (Fin.ext (by have := h; dsimp [i₀]; omega))))
      have hψ'_i0 : ∀ {h : i₀.val < L + 1} (a : Fin (ks i₀)), ψ' i₀ h a = φ a := fun {_} a => by
        simp [ψ', i₀]
      refine ⟨ψ', ?_, ?_, ?_⟩
      · intro i₁ h1 a₁ i₂ h2 a₂ heq
        by_cases hi1 : i₁.val < L <;> by_cases hi2 : i₂.val < L
        · simp only [ψ', hi1, hi2, ↓reduceDIte] at heq
          exact hψ_inj i₁ hi1 a₁ i₂ hi2 a₂ heq
        · exfalso
          have hi2_eq : i₂ = i₀ := Fin.ext (by have := h2; dsimp [i₀]; omega)
          subst hi2_eq
          rw [hψ'_i0 (h := h2)] at heq
          simp only [ψ', hi1, ↓reduceDIte] at heq
          have hm : φ a₂ ∈ V₀ := by
            rw [← heq]
            exact mem_biUnion.mpr ⟨i₁, mem_filter.mpr ⟨mem_univ _, hi1⟩,
              by simp only [hi1, ↓reduceDIte]; exact mem_image.mpr ⟨a₁, mem_univ _, rfl⟩⟩
          exact hφ_notV a₂ hm
        · exfalso
          have hi1_eq : i₁ = i₀ := Fin.ext (by have := h1; dsimp [i₀]; omega)
          subst hi1_eq
          rw [hψ'_i0 (h := h1)] at heq
          simp only [ψ', hi2, ↓reduceDIte] at heq
          have hm : φ a₁ ∈ V₀ := by
            rw [heq]
            exact mem_biUnion.mpr ⟨i₂, mem_filter.mpr ⟨mem_univ _, hi2⟩,
              by simp only [hi2, ↓reduceDIte]; exact mem_image.mpr ⟨a₂, mem_univ _, rfl⟩⟩
          exact hφ_notV a₁ hm
        · have hi1_eq : i₁ = i₀ := Fin.ext (by have := h1; dsimp [i₀]; omega)
          have hi2_eq : i₂ = i₀ := Fin.ext (by have := h2; dsimp [i₀]; omega)
          subst hi1_eq; subst hi2_eq
          rw [hψ'_i0 (h := h1), hψ'_i0 (h := h2)] at heq; exact ⟨rfl, congrArg Fin.val (hφ_inj heq)⟩
      · intro i h a₁ a₂ ha
        by_cases hi : i.val < L
        · simp only [ψ', hi, ↓reduceDIte]; exact hψ_col i hi a₁ a₂ ha
        · have hi_eq : i = i₀ := Fin.ext (by have := h; dsimp [i₀]; omega); subst hi_eq
          rw [hψ'_i0 (h := h), hψ'_i0 (h := h)]; exact hφ_col a₁ a₂ ha
      · intro i h a₁ a₂ b₁ b₂ ha1 ha2 hceq
        by_cases hi : i.val < L
        · simp only [ψ', hi, ↓reduceDIte] at hceq; exact hψ_rain i hi a₁ a₂ b₁ b₂ ha1 ha2 hceq
        · have hi_eq : i = i₀ := Fin.ext (by have := h; dsimp [i₀]; omega); subst hi_eq
          rw [hψ'_i0 (h := h), hψ'_i0 (h := h), hψ'_i0 (h := h), hψ'_i0 (h := h)] at hceq
          exact hφ_rain a₁ a₂ b₁ b₂ ha1 ha2 hceq
  rcases hseq s le_rfl with ⟨ψ, hψ_inj, hψ_col, hψ_rain⟩
  -- Assemble the global embedding `Φ : Fin Vtot → Fin n` using prefix offsets `cycleOff ks`!
  have hblk_uniq : ∀ u : Fin Vtot, ∃! i : Fin s, cycleOff ks i ≤ u.val ∧ u.val < cycleOff ks i + ks i := by
    intro u
    have hex : ∃ i : Fin s, cycleOff ks i ≤ u.val ∧ u.val < cycleOff ks i + ks i := by
      let S := Finset.univ.filter (fun i : Fin s => cycleOff ks i ≤ u.val)
      have hSne : S.Nonempty := ⟨⟨0, hs⟩, mem_filter.mpr ⟨mem_univ _, by
        have h0 : cycleOff ks ⟨0, hs⟩ = 0 := by
          dsimp [cycleOff]
          have : Finset.univ.filter (fun j : Fin s => j < ⟨0, hs⟩) = ∅ := by
            ext j; simp [Fin.lt_def]
          rw [this, Finset.sum_empty]
        rw [h0]; exact Nat.zero_le _⟩⟩
      let i := S.max' hSne
      refine ⟨i, (mem_filter.mp (Finset.max'_mem S hSne)).2, ?_⟩
      by_contra hge; push Not at hge
      by_cases hlast : i.val + 1 = s
      · have htot_eq : cycleOff ks i + ks i = Vtot := by
          have hf : Finset.univ.filter (fun j : Fin s => j < i) = Finset.univ.erase i := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_erase]
            exact ⟨fun h => ⟨ne_of_lt h, trivial⟩, fun ⟨hne, _⟩ => Fin.lt_def.mpr (by
              have := j.isLt; have : j.val ≠ i.val := fun e => hne (Fin.ext e); omega)⟩
          dsimp [cycleOff, Vtot]; rw [hf, add_comm, Finset.add_sum_erase Finset.univ ks (mem_univ i)]
        have := u.isLt; omega
      · let i1 : Fin s := ⟨i.val + 1, by omega⟩
        have hstep : cycleOff ks i1 = cycleOff ks i + ks i := by
          have hf : Finset.univ.filter (fun j : Fin s => j < i1) =
              insert i (Finset.univ.filter (fun j : Fin s => j < i)) := by
            ext j; simp only [mem_filter, mem_univ, true_and, mem_insert]
            constructor
            · intro h; by_cases he : j = i
              · exact Or.inl he
              · exact Or.inr (Fin.lt_def.mpr (by have : j.val < i.val + 1 := h; have : j.val ≠ i.val := fun e => he (Fin.ext e); omega))
            · rintro (rfl | h)
              · exact Fin.lt_def.mpr (by dsimp [i1]; omega)
              · exact Fin.lt_def.mpr (by have : j.val < i.val := h; dsimp [i1]; omega)
          dsimp [cycleOff]; rw [hf, Finset.sum_insert (by simp), add_comm]
        have hi1_mem : i1 ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hle := Finset.le_max' S i1 hi1_mem
        have : i1.val ≤ i.val := hle; dsimp [i1] at this; omega
    rcases hex with ⟨i, h1, h2⟩
    refine ⟨i, ⟨h1, h2⟩, fun j ⟨hj1, hj2⟩ => ?_⟩
    by_contra hne
    have hord : ∀ a b : Fin s, a < b → cycleOff ks a + ks a ≤ cycleOff ks b := by
      intro a b hab
      have hsub : insert a (Finset.univ.filter (fun j : Fin s => j < a)) ⊆
          Finset.univ.filter (fun j : Fin s => j < b) := fun x hx => by
        rcases mem_insert.mp hx with rfl | hxa
        · exact mem_filter.mpr ⟨mem_univ _, hab⟩
        · exact mem_filter.mpr ⟨mem_univ _, lt_trans (mem_filter.mp hxa).2 hab⟩
      calc cycleOff ks a + ks a
          = ∑ x ∈ insert a (Finset.univ.filter (fun x : Fin s => x < a)), ks x := by
              dsimp only [cycleOff]; rw [Finset.sum_insert (by simp), add_comm]
        _ ≤ cycleOff ks b := Finset.sum_le_sum_of_subset hsub
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hord j i hlt; omega
    · have := hord i j hgt; omega
  let blkOf (u : Fin Vtot) : Fin s := (hblk_uniq u).choose
  have hblk_spec : ∀ u : Fin Vtot, cycleOff ks (blkOf u) ≤ u.val ∧ u.val < cycleOff ks (blkOf u) + ks (blkOf u) :=
    fun u => (hblk_uniq u).choose_spec.1
  have hblk_eq : ∀ u : Fin Vtot, ∀ i : Fin s,
      cycleOff ks i ≤ u.val → u.val < cycleOff ks i + ks i → blkOf u = i :=
    fun u i h1 h2 => ((hblk_uniq u).choose_spec.2 i ⟨h1, h2⟩).symm
  let Φ : Fin Vtot → Fin n := fun u =>
    let i := blkOf u
    ψ i i.isLt ⟨u.val - cycleOff ks i, by have hs' := hblk_spec u; dsimp only [i] at *; omega⟩
  have hΦ_inj : Function.Injective Φ := by
    intro u₁ u₂ heq
    rcases hψ_inj (blkOf u₁) (blkOf u₁).isLt _ (blkOf u₂) (blkOf u₂).isLt _ heq with ⟨hb, hv⟩
    have h1 := (hblk_spec u₁).1; have h2 := (hblk_spec u₂).1
    exact Fin.ext (by
      have h1' : cycleOff ks (blkOf u₁) ≤ u₁.val := h1
      have h2' : cycleOff ks (blkOf u₂) ≤ u₂.val := h2
      have hv' : u₁.val - cycleOff ks (blkOf u₁) = u₂.val - cycleOff ks (blkOf u₂) := hv
      rw [hb] at h1' hv'
      omega)
  have hΦ_eq : ∀ (u : Fin Vtot) (i : Fin s) (h1 : cycleOff ks i ≤ u.val) (h2 : u.val < cycleOff ks i + ks i),
      Φ u = ψ i i.isLt ⟨u.val - cycleOff ks i, by omega⟩ := by
    intro u i h1 h2
    have hb : blkOf u = i := hblk_eq u i h1 h2
    dsimp only [Φ]
    cases hb
    rfl
  refine ⟨⟨Φ, hΦ_inj⟩, ?_⟩
  rintro u₁ v₁ u₂ v₂ ⟨i, h1, h2, h3, h4, ha1⟩ ⟨j, g1, g2, g3, g4, ha2⟩ hceq
  change c.color (Φ u₁) (Φ v₁) = c.color (Φ u₂) (Φ v₂) at hceq
  have hu1 : Φ u₁ = ψ i i.isLt ⟨u₁.val - cycleOff ks i, by have : cycleOff ks i ≤ u₁.val := h1; have : u₁.val < cycleOff ks i + ks i := h2; omega⟩ := hΦ_eq u₁ i h1 h2
  have hv1 : Φ v₁ = ψ i i.isLt ⟨v₁.val - cycleOff ks i, by have : cycleOff ks i ≤ v₁.val := h3; have : v₁.val < cycleOff ks i + ks i := h4; omega⟩ := hΦ_eq v₁ i h3 h4
  have hu2 : Φ u₂ = ψ j j.isLt ⟨u₂.val - cycleOff ks j, by have : cycleOff ks j ≤ u₂.val := g1; have : u₂.val < cycleOff ks j + ks j := g2; omega⟩ := hΦ_eq u₂ j g1 g2
  have hv2 : Φ v₂ = ψ j j.isLt ⟨v₂.val - cycleOff ks j, by have : cycleOff ks j ≤ v₂.val := g3; have : v₂.val < cycleOff ks j + ks j := g4; omega⟩ := hΦ_eq v₂ j g3 g4
  have hc1 : c.color (Φ u₁) (Φ v₁) ∈ B i := by
    rw [hu1, hv1]; exact hψ_col i i.isLt _ _ ha1
  have hc2 : c.color (Φ u₂) (Φ v₂) ∈ B j := by
    rw [hu2, hv2]; exact hψ_col j j.isLt _ _ ha2
  have hij : i = j := by
    by_contra hne; exact Finset.disjoint_left.mp (hB_disj i j hne) hc1 (hceq ▸ hc2)
  subst hij
  rw [hu1, hv1, hu2, hv2] at hceq
  rcases hψ_rain i i.isLt _ _ _ _ ha1 ha2 hceq with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact Sym2.eq_iff.mpr (Or.inl ⟨Fin.ext (by have := congrArg Fin.val e1; dsimp only at this; omega),
      Fin.ext (by have := congrArg Fin.val e2; dsimp only at this; omega)⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨Fin.ext (by have := congrArg Fin.val e1; dsimp only at this; omega),
      Fin.ext (by have := congrArg Fin.val e2; dsimp only at this; omega)⟩)

/-- Direct `FormalConjectures` bridge for the Compressed Polylog Cycle Slack Law. -/
theorem fc_hasRainbow_Ck_polylog_compressed {k m t : ℕ} (hm : 1000 ≤ m)
    (hk_gt : max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) + 1 < k)
    (hkm : k ≤ m + max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))))
    (hb : 12 * (Real.log (m : ℝ)) ^ 3 / (Real.log (Real.log (m : ℝ))) ^ 2 ≤
      ((m - (k - max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))))) : ℕ) : ℝ))
    (ht : 6 * max 4 (Nat.ceil (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)))) * m ^ 2 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphCycle k).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) rfl C hbal (graphCycle k)).mp
    (hasRainbow_Ck_polylog_compressed hm hk_gt hkm hb ht (balancedColoringOfFC (by omega) rfl C hbal))

/-- Direct `FormalConjectures` bridge for ALL 2-Regular Graphs `C_{k₀} ⊔ ... ⊔ C_{k_{s-1}}`. -/
theorem fc_hasRainbow_disjointCycles {m t s : ℕ} (hs : 1 ≤ s)
    (rs ℓs bs : Fin s → ℕ)
    (hsum_m : ∑ i : Fin s, (rs i + bs i) ≤ m)
    (hr : ∀ i : Fin s, 2 ≤ rs i)
    (hℓ : ∀ i : Fin s, 3 ≤ ℓs i)
    (hℓm : ∀ i : Fin s, ℓs i ≤ m)
    (hb1 : ∀ i : Fin s, 1 ≤ bs i)
    (ht_r : ∀ i : Fin s, 4 * ((∑ j : Fin s, (rs j + ℓs j)) * rs i + rs i ^ 2) ≤ t)
    (hw : ∀ i : Fin s, 0 < 1 - (ℓs i : ℝ) ^ 2 / (m : ℝ) - (ℓs i : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
      (((∑ j : Fin s, (rs j + ℓs j)) + rs i - 1 : ℕ) : ℝ) * ((ℓs i - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ))
    (hexp : ∀ i : Fin s,
      let w_res : ℝ := 1 - (ℓs i : ℝ) ^ 2 / (m : ℝ) - (ℓs i : ℝ) ^ 2 / ((m : ℝ) * (t : ℝ)) -
        (((∑ j : Fin s, (rs j + ℓs j)) + rs i - 1 : ℕ) : ℝ) * ((ℓs i - 1 : ℕ) : ℝ) * (m : ℝ) / (t : ℝ)
      let μ_0 : ℝ := w_res * (bs i : ℝ) ^ ℓs i / ((m : ℝ) * ((ℓs i).factorial : ℝ))
      let S_0 : ℝ := (1 / w_res) * ∑ j ∈ Finset.Ico 1 (ℓs i),
        ((ℓs i).choose j : ℝ) * (((ℓs i).factorial : ℝ) / ((ℓs i - j).factorial : ℝ)) / (bs i : ℝ) ^ j
      let Δ_0 : ℝ := μ_0 ^ 2 * S_0 / 2
      Real.log (2 * (s : ℝ) * (m : ℝ) / binMass m (bs i) (bs i)) <
        (if 2 * Δ_0 ≤ μ_0 then μ_0 - Δ_0 else μ_0 ^ 2 / (4 * Δ_0)))
    (C : SimpleGraph.TopEdgeLabeling (Fin (m * t + 1)) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphDisjointCycles (fun i => rs i + ℓs i)).Copy ⊤, FCIsRainbow f.toHom C := by
  have hm_pos : 0 < m := lt_of_lt_of_le (by have := hℓ ⟨0, hs⟩; omega) (hℓm ⟨0, hs⟩)
  exact (hasRainbow_iff_fc_copy hm_pos rfl C hbal _).mp
    (hasRainbow_disjointCycles (balancedColoringOfFC hm_pos rfl C hbal) rfl hs rs ℓs bs
      hsum_m hr hℓ hℓm hb1 ht_r hw hexp)

end Erdos811.CycleJansonExt
