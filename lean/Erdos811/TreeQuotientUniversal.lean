import Erdos811.CantelliCyclicWave78
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Universal Tree-Quotient Amplification, Prism `K_a □ K_2` (`a ≥ 15`), and Unconditional Dirac Boundary (`v ≥ 35`)

Pure-kernel Lean 4.33.1 formalization (`0 sorry`, `0 native_decide`, `0 admit`, `0 maxHeartbeats`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):

1. **Part A — Coupled Tree-Quotient Prism `K_a □ K_2` (`a ≥ 15`) & Unconditional Dirac Boundary (`v ≥ 35`):**
   - `not_hasBalancedRainbowProperty_prism_15`,
   - `not_hasBalancedRainbowProperty_prism_ge_15`,
   - `fc_not_hasBalancedRainbowProperty_prism_ge_15`,
   - `not_hasBalancedRainbowProperty_dirac_boundary_ge_35` (71 vertices below `v2.0`'s `v ≥ 106`!),
   - `fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_35`.

2. **Part B helpers (OEIS A000311 `schroderT` & fast kernel arithmetic, consumed by `Erdos811.TreeQuotientLaw`):**
   - `schroderT` (OEIS A000311) & `schroderT_values_1_to_8` (`[1, 1, 4, 26, 236, 2752, 39208, 660032]`),
   - `schroderT_egf_majorant`: `100 * 77 ^ v * schroderT v ≤ 69 * 200 ^ v * v.factorial` (all `v ≥ 1`),
   - `prodRangeFast` and `schroderTList` for fast kernel evaluation.
-/

namespace Erdos811.TreeQuotientUniversal

open Finset
open scoped BigOperators
open Erdos811 Erdos811.TheoryOf811Ext Erdos811.CantelliCyclicWave78

/-! ### Common Arithmetic & Cyclic-Counting Helpers -/

lemma le_mul_ceilDiv' {a b : ℕ} (hb : 0 < b) : a ≤ b * ((a + b - 1) / b) := by
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

lemma prob_step_ratio_antitone {r m₁ m₂ : ℕ} (hr : 2 ≤ r) (hle : m₁ ≤ m₂) :
    (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m₂ + j : ℚ) / (r * m₂ + j : ℚ)) ≤
    (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m₁ + j : ℚ) / (r * m₁ + j : ℚ)) := by
  refine Finset.prod_le_prod (fun j _ => div_nonneg (by
    have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
    have hm2 : (0 : ℚ) ≤ (m₂ : ℚ) := Nat.cast_nonneg m₂
    have hjj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
    have hsub : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
    linarith [mul_nonneg hsub hm2]) (by positivity)) fun j hj => ?_
  have h1 : (0 : ℚ) < r * m₁ + j := by exact_mod_cast (by have := (mem_Ico.mp hj).1; omega : 0 < r * m₁ + j)
  have h2 : (0 : ℚ) < r * m₂ + j := by exact_mod_cast (by have := (mem_Ico.mp hj).1; omega : 0 < r * m₂ + j)
  rw [div_le_div_iff₀ h2 h1]
  have hm_q : (m₁ : ℚ) ≤ m₂ := by exact_mod_cast hle
  have hj_q : (0 : ℚ) ≤ j := Nat.cast_nonneg j
  have hr_q : (2 : ℚ) ≤ r := by exact_mod_cast hr
  nlinarith

lemma choose_prob_succ_eq {r m : ℕ} (hr : 2 ≤ r) :
    ((r : ℚ) ^ (m + 1) / ((r * (m + 1)).choose (m + 1) : ℚ)) =
    ((r : ℚ) ^ m / ((r * m).choose m : ℚ)) *
      ∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j : ℚ) / (r * m + j : ℚ) := by
  have hrm_le : m ≤ r * m := Nat.le_mul_of_pos_left m (by omega)
  have hrm1_le : m + 1 ≤ r * (m + 1) := Nat.le_mul_of_pos_left (m + 1) (by omega)
  have hfact_prod : ∀ a b : ℕ, a.factorial * ∏ j ∈ Finset.Ico 1 (b + 1), (a + j) = (a + b).factorial := by
    intro a b; induction b with
    | zero => simp
    | succ b ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ b + 1), ← mul_assoc, ih,
          show a + (b + 1) = (a + b) + 1 by omega, Nat.factorial_succ, mul_comm]
  have hchoose_rel : (r * (m + 1)).choose (m + 1) * (m + 1) * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) =
      (r * m).choose m * r * (m + 1) * (∏ j ∈ Finset.Ico 1 r, (r * m + j)) := by
    have h1 := Nat.choose_mul_factorial_mul_factorial hrm1_le
    have h2 := Nat.choose_mul_factorial_mul_factorial hrm_le
    have hsub1 : r * (m + 1) - (m + 1) = (r - 1) * m + (r - 1) := by
      have hr1 : r = (r - 1) + 1 := by omega
      have hmul : r * (m + 1) = (r - 1) * (m + 1) + (m + 1) := by conv_lhs => rw [hr1]; rw [add_mul, one_mul]
      rw [hmul, Nat.add_sub_cancel]; ring
    have hsub0 : r * m - m = (r - 1) * m := by
      have hr1 : r = (r - 1) + 1 := by omega
      have hmul : r * m = (r - 1) * m + m := by conv_lhs => rw [hr1]; rw [add_mul, one_mul]
      rw [hmul, Nat.add_sub_cancel]
    rw [hsub1] at h1; rw [hsub0] at h2
    have hf1 := hfact_prod (r * m) r
    rw [show r * m + r = r * (m + 1) by ring,
        Finset.prod_Ico_succ_top (by omega : 1 ≤ r)] at hf1
    have hf2 := hfact_prod ((r - 1) * m) (r - 1)
    rw [show r - 1 + 1 = r by omega] at hf2
    have hpos : 0 < m.factorial * ((r - 1) * m).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Finset.prod_pos fun j hj => by have := (mem_Ico.mp hj).1; omega)
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hL : (r * (m + 1)).choose (m + 1) * (m + 1) * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) *
        (m.factorial * ((r - 1) * m).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j))) =
        (r * (m + 1)).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by
      calc _ = (r * (m + 1)).choose (m + 1) * ((m + 1) * m.factorial) *
              (((r - 1) * m).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j))) *
              (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by ring
        _ = (r * (m + 1)).choose (m + 1) * (m + 1).factorial *
              ((r - 1) * m + (r - 1)).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by
              rw [← Nat.factorial_succ, hf2]
        _ = _ := by rw [h1]
    have hR : (r * m).choose m * r * (m + 1) * (∏ j ∈ Finset.Ico 1 r, (r * m + j)) *
        (m.factorial * ((r - 1) * m).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j))) =
        (r * (m + 1)).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by
      calc _ = ((r * m).choose m * m.factorial * ((r - 1) * m).factorial) *
              ((∏ j ∈ Finset.Ico 1 r, (r * m + j)) * (r * m + r)) *
              (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by ring
        _ = ((r * m).factorial * ((∏ j ∈ Finset.Ico 1 r, (r * m + j)) * (r * m + r))) *
              (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by rw [h2]
        _ = (r * (m + 1)).factorial * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j)) := by rw [hf1]
    exact hL.trans hR.symm
  have hrm_pos : (0 : ℚ) < ((r * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos hrm_le
  have hrm1_pos : (0 : ℚ) < ((r * (m + 1)).choose (m + 1) : ℚ) := by exact_mod_cast Nat.choose_pos hrm1_le
  have hprod_pos : (0 : ℚ) < ∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ) :=
    Finset.prod_pos fun j hj => by exact_mod_cast (by have := (mem_Ico.mp hj).1; omega : 0 < r * m + j)
  have hm1_pos : (0 : ℚ) < (m + 1 : ℚ) := by positivity
  have hrel_q : ((r * (m + 1)).choose (m + 1) : ℚ) * (m + 1) * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j : ℚ)) =
      ((r * m).choose m : ℚ) * r * (m + 1) * (∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ)) := by
    have hr1_q : ((r - 1 : ℕ) : ℚ) = (r : ℚ) - 1 := by exact_mod_cast (by omega : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1)
    have hcast : ((r * (m + 1)).choose (m + 1) : ℚ) * (m + 1) *
        (∏ j ∈ Finset.Ico 1 r, (((r - 1 : ℕ) : ℚ) * m + j)) =
      ((r * m).choose m : ℚ) * r * (m + 1) * (∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ)) := by
      exact_mod_cast hchoose_rel
    simpa only [hr1_q] using hcast
  rw [Finset.prod_div_distrib]
  field_simp [hrm_pos.ne', hrm1_pos.ne', hprod_pos.ne']
  have hmul : ((r * (m + 1)).choose (m + 1) : ℚ) * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j : ℚ)) =
      ((r * m).choose m : ℚ) * r * (∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ)) := by nlinarith
  calc (r : ℚ) ^ (m + 1) * ((r * m).choose m : ℚ) * (∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ))
      = (r : ℚ) ^ m * (((r * m).choose m : ℚ) * r * (∏ j ∈ Finset.Ico 1 r, (r * m + j : ℚ))) := by ring
    _ = (r : ℚ) ^ m * (((r * (m + 1)).choose (m + 1) : ℚ) * (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m + j : ℚ))) := by
        rw [← hmul]
    _ = _ := by ring

lemma choose_prob_add_le {r m₀ d : ℕ} (hr : 2 ≤ r) :
    ((r : ℚ) ^ (m₀ + d) / ((r * (m₀ + d)).choose (m₀ + d) : ℚ)) ≤
    ((r : ℚ) ^ m₀ / ((r * m₀).choose m₀ : ℚ)) *
      (∏ j ∈ Finset.Ico 1 r, ((r - 1) * m₀ + j : ℚ) / (r * m₀ + j : ℚ)) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show m₀ + (d + 1) = (m₀ + d) + 1 by omega, choose_prob_succ_eq hr, pow_succ, ← mul_assoc]
    have hstep := prob_step_ratio_antitone hr (Nat.le_add_right m₀ d)
    exact mul_le_mul ih hstep
      (Finset.prod_nonneg fun j _ => div_nonneg (by
        have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
        have hmd : (0 : ℚ) ≤ ((m₀ + d : ℕ) : ℚ) := Nat.cast_nonneg _
        have hjj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
        have hsub : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
        linarith [mul_nonneg hsub hmd]) (by positivity))
      (mul_nonneg (div_nonneg (pow_nonneg (Nat.cast_nonneg r) m₀) (Nat.cast_nonneg _))
        (pow_nonneg (Finset.prod_nonneg fun j _ => div_nonneg (by
          have : (1 : ℚ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
          have hm0' : (0 : ℚ) ≤ (m₀ : ℚ) := Nat.cast_nonneg _
          have hjj : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
          have hsub : (0 : ℚ) ≤ (r : ℚ) - 1 := by linarith
          linarith [mul_nonneg hsub hm0']) (by positivity)) d))

lemma one_add_div_pow_le_three_pow (a b : ℕ) (ha : 1 ≤ a) :
    ((a + b : ℚ) / a) ^ a ≤ (3 : ℚ) ^ b := by
  have hr : (((a + b : ℕ) : ℝ) / a) ^ a ≤ Real.exp b := by
    have ha_ne : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
    have h1 : ((a + b : ℕ) : ℝ) / a = 1 + (b : ℝ) / a := by push_cast; field_simp [ha_ne]
    rw [h1]
    calc (1 + (b : ℝ) / a) ^ a
        ≤ (Real.exp ((b : ℝ) / a)) ^ a :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((b : ℝ) / a)]) a
      _ = Real.exp ((a : ℝ) * ((b : ℝ) / a)) := (Real.exp_nat_mul _ a).symm
      _ = Real.exp b := by rw [mul_div_cancel₀ _ ha_ne]
  have hb : Real.exp b ≤ (3 : ℝ) ^ b := by
    calc Real.exp b = (Real.exp 1) ^ b := by rw [← Real.exp_nat_mul, mul_one]
      _ ≤ (3 : ℝ) ^ b := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) b
  have hr_q : ((((a + b : ℕ) : ℝ) / a) ^ a) ≤ (3 : ℝ) ^ b := hr.trans hb
  have hcast : (((a + b : ℚ) / a) ^ a : ℝ) = (((a + b : ℕ) : ℝ) / a) ^ a := by push_cast; rfl
  rw [← hcast] at hr_q
  exact_mod_cast hr_q

private lemma descProd_ratio_mono {N₁ N₂ k : ℕ} (h1 : k ≤ N₁) (h2 : N₁ ≤ N₂) :
    (descProd N₁ k : ℚ) * (N₂ : ℚ) ^ k ≤ (descProd N₂ k : ℚ) * (N₁ : ℚ) ^ k := by
  have hterm : ∀ j ∈ Finset.range k, ((N₁ + 1 - k + j : ℕ) : ℚ) * N₂ ≤ ((N₂ + 1 - k + j : ℕ) : ℚ) * N₁ := by
    intro j hj
    have hjl : j < k := mem_range.mp hj
    have : (N₁ + 1 - k + j) * N₂ ≤ (N₂ + 1 - k + j) * N₁ := by
      have h1' : ((N₁ + 1 - k + j : ℕ) : ℤ) = (N₁ : ℤ) + 1 - k + j := by omega
      have h2' : ((N₂ + 1 - k + j : ℕ) : ℤ) = (N₂ : ℤ) + 1 - k + j := by omega
      have hjk : (0 : ℤ) ≤ (k : ℤ) - 1 - (j : ℤ) := by omega
      have hdiff : (0 : ℤ) ≤ (N₂ : ℤ) - (N₁ : ℤ) := by omega
      have hprod_nn : (0 : ℤ) ≤ ((N₂ : ℤ) - (N₁ : ℤ)) * ((k : ℤ) - 1 - (j : ℤ)) :=
        mul_nonneg hdiff hjk
      exact_mod_cast (show ((N₁ + 1 - k + j : ℕ) : ℤ) * (N₂ : ℤ) ≤ ((N₂ + 1 - k + j : ℕ) : ℤ) * (N₁ : ℤ) by
        rw [h1', h2']
        have hkey : ((N₁ : ℤ) + 1 - k + j) * N₂ - ((N₂ : ℤ) + 1 - k + j) * N₁ =
            -(((N₂ : ℤ) - (N₁ : ℤ)) * ((k : ℤ) - 1 - (j : ℤ))) := by ring
        linarith [hkey, hprod_nn])
    exact_mod_cast this
  have hprod : (∏ j ∈ Finset.range k, ((N₁ + 1 - k + j : ℕ) : ℚ) * N₂) ≤
      (∏ j ∈ Finset.range k, ((N₂ + 1 - k + j : ℕ) : ℚ) * N₁) :=
    Finset.prod_le_prod (fun _ _ => by positivity) hterm
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [Finset.prod_const, Finset.card_range] at hprod
  have hp1 : (descProd N₁ k : ℚ) = ∏ j ∈ Finset.range k, ((N₁ + 1 - k + j : ℕ) : ℚ) := by
    unfold descProd; rw [prodInterval_eq_prod]; push_cast; rfl
  have hp2 : (descProd N₂ k : ℚ) = ∏ j ∈ Finset.range k, ((N₂ + 1 - k + j : ℕ) : ℚ) := by
    unfold descProd; rw [prodInterval_eq_prod]; push_cast; rfl
  rw [hp1, hp2]; exact hprod

private lemma castFin_ne_loc {p q : ℕ} (h : p = q) {x y : Fin p} (hne : x ≠ y) :
    (h ▸ x) ≠ (h ▸ y) := by subst h; exact hne

private lemma val_castFin_loc {p q : ℕ} (h : p = q) (x : Fin p) :
    (h ▸ x).val = x.val := by subst h; rfl

private lemma hasRainbow_congr_iso {n m t v₁ v₂ : ℕ} (c : BalancedColoring n m t)
    (G₁ : SimpleGraph (Fin v₁)) (G₂ : SimpleGraph (Fin v₂))
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (e : Fin v₁ ≃ Fin v₂) (hadj : ∀ u w, G₁.Adj u w ↔ G₂.Adj (e u) (e w))
    (hr : HasRainbow c G₂) : HasRainbow c G₁ := by
  rcases hr with ⟨f, hrf⟩
  refine ⟨e.toEmbedding.trans f, fun u1 v1 u2 v2 h1 h2 hc => ?_⟩
  have hs := hrf ((hadj u1 v1).mp h1) ((hadj u2 v2).mp h2) hc
  rcases Sym2.eq_iff.mp hs with ⟨p, q⟩ | ⟨p, q⟩
  · rw [e.injective p, e.injective q]
  · rw [e.injective p, e.injective q, Sym2.eq_swap]

private lemma card_Idist0_le_descProd {k r m : ℕ} (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (v₀ : Fin k) :
    (Idist0 (r := r) (m := m) H v₀).card ≤ descProd (2 * r * m) (k - 1) := by
  classical
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  by_cases hkrm : k - 1 ≤ 2 * r * m
  · by_cases hk : k = 0
    · subst hk; exact Fin.elim0 v₀
    · have hsub : Idist0 (r := r) (m := m) H v₀ ⊆
          Finset.univ.filter (fun f : Fin k → ZMod N => f v₀ = 0 ∧ Function.Injective f) :=
        fun f hf => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hf).2.1, (mem_filter.mp hf).2.2.1⟩
      refine (Finset.card_le_card hsub).trans ?_
      let rest := Finset.univ.erase v₀
      have hc_rest : rest.card = k - 1 := by rw [Finset.card_erase_of_mem (mem_univ v₀), Finset.card_univ, Fintype.card_fin]
      let rem : Finset (ZMod N) := Finset.univ.erase 0
      have hc_rem : rem.card = 2 * r * m := by rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, ZMod.card]; omega
      have hcard_emb : (Finset.univ.filter (fun f : Fin k → ZMod N => f v₀ = 0 ∧ Function.Injective f)).card ≤
          Fintype.card (↥rest ↪ ↥rem) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_le_of_injective (fun f =>
          ⟨fun x => ⟨f.1 x.1, mem_erase.mpr ⟨fun h => (mem_erase.mp x.2).1 ((mem_filter.mp f.2).2.2 (h.trans (mem_filter.mp f.2).2.1.symm)), mem_univ _⟩⟩,
           fun x1 x2 h => Subtype.ext ((mem_filter.mp f.2).2.2 (congrArg Subtype.val h))⟩) ?_
        intro f1 f2 heq; apply Subtype.ext; funext x
        by_cases hx : x = v₀
        · subst hx; exact (mem_filter.mp f1.2).2.1.trans (mem_filter.mp f2.2).2.1.symm
        · exact congrArg Subtype.val (DFunLike.congr_fun heq ⟨x, mem_erase.mpr ⟨hx, mem_univ x⟩⟩)
      have hfin_eq : Fintype.card (↥rest ↪ ↥rem) = descProd (2 * r * m) (k - 1) := by
        rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe, hc_rem, hc_rest,
            descProd_eq_descFactorial hkrm]
      exact hcard_emb.trans_eq hfin_eq
  · have hemp : Idist0 (r := r) (m := m) H v₀ = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
      have hinj := (mem_filter.mp hf).2.2.1
      have hcard := Fintype.card_le_of_injective f hinj
      rw [Fintype.card_fin, ZMod.card] at hcard
      omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _

/-- **Exact Balanced Cyclic `r`-Partition Sub-Subset Probability Bound**:
For ANY fixed injective `e`-element subset `D ⊆ Fin (r * m)` (`e ≤ m`), the number of
balanced cyclic `r`-partitions `π` injective on `D` satisfies:
`card(bad) * (r * m).choose e ≤ Parts.card * m.choose e * r ^ e`. -/
lemma card_parts_inj_on_finset_le {r m : ℕ} (_hr : 1 ≤ r) (D : Finset (Fin (r * m)))
    (_he : D.card ≤ m) :
    let Parts := @Finset.filter _ (IsBalancedCyclicPartition r m) (Classical.decPred _) Finset.univ
    (@Finset.filter _ (fun π => Set.InjOn π (D : Set (Fin (r * m)))) (Classical.decPred _) Parts).card * (r * m).choose D.card ≤
      Parts.card * m.choose D.card * r ^ D.card := by
  classical
  intro Parts
  set e := D.card
  let AllSub := Finset.univ.powersetCard e (α := Fin (r * m))
  have hcard_AllSub : AllSub.card = (r * m).choose e := by
    simp [AllSub, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  -- Double count pairs (π, S) with π ∈ Parts, S ∈ AllSub, Set.InjOn π S
  have hsym_eq : ∀ S ∈ AllSub,
      (Parts.filter (fun π => Set.InjOn π S)).card = (Parts.filter (fun π => Set.InjOn π D)).card := by
    intro S hS
    have hSc : S.card = D.card := (mem_powersetCard.mp hS).2
    have hc_compl : (Finset.univ \ S).card = (Finset.univ \ D).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_sdiff_of_subset (Finset.subset_univ D), hSc]
    obtain ⟨e1⟩ := Fintype.card_eq.mp (show Fintype.card S = Fintype.card D by simp [hSc])
    obtain ⟨e2⟩ := Fintype.card_eq.mp (show Fintype.card (↥(Finset.univ \ S)) = Fintype.card (↥(Finset.univ \ D)) by
      simpa only [Fintype.card_coe] using hc_compl)
    let σ : Equiv.Perm (Fin (r * m)) :=
      { toFun := fun x => if hx : x ∈ S then (e1 ⟨x, hx⟩).1 else (e2 ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1
        invFun := fun y => if hy : y ∈ D then (e1.symm ⟨y, hy⟩).1 else (e2.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1
        left_inv := fun x => by
          by_cases hx : x ∈ S
          · simp [hx, (e1 ⟨x, hx⟩).2]
          · have hnot : (e2 ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).1 ∉ D := (mem_sdiff.mp (e2 ⟨x, _⟩).2).2
            simp [hx, hnot]
        right_inv := fun y => by
          by_cases hy : y ∈ D
          · simp [hy, (e1.symm ⟨y, hy⟩).2]
          · have hnot : (e2.symm ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩⟩).1 ∉ S := (mem_sdiff.mp (e2.symm ⟨y, _⟩).2).2
            simp [hy, hnot] }
    have hσ_maps : ∀ x, x ∈ S ↔ σ x ∈ D := fun x => by
      dsimp only [σ]; by_cases hx : x ∈ S
      · simp [hx, (e1 ⟨x, hx⟩).2]
      · simp [hx, (mem_sdiff.mp (e2 ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩).2).2]
    refine Finset.card_bij (fun π _ => π ∘ σ.symm) ?_ ?_ ?_
    · intro π hπ; rcases mem_filter.mp hπ with ⟨hbp, hinj⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, ?_⟩
      · have h : (Finset.univ.filter (fun d => π d = col)).card = r := (mem_filter.mp hbp).2 col
        refine Eq.trans ?_ h
        refine Finset.card_bij (fun x _ => σ.symm x)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun _ _ _ _ heq => σ.symm.injective heq)
          (fun y hy => ⟨σ y, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hy).2⟩, by simp⟩)
      · intro y1 hy1 y2 hy2 heq
        have hs1 : σ.symm y1 ∈ S := (hσ_maps _).mpr (by simpa using hy1)
        have hs2 : σ.symm y2 ∈ S := (hσ_maps _).mpr (by simpa using hy2)
        exact σ.symm.injective (hinj hs1 hs2 heq)
    · intro π1 _ π2 _ heq; funext x; have := congrFun heq (σ x); simpa using this
    · intro π hπ; rcases mem_filter.mp hπ with ⟨hbp, hinj⟩
      refine ⟨π ∘ σ, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, fun col => ?_⟩, ?_⟩,
        by funext y; simp⟩
      · have h : (Finset.univ.filter (fun d => π d = col)).card = r := (mem_filter.mp hbp).2 col
        refine Eq.trans ?_ h
        refine Finset.card_bij (fun x _ => σ x)
          (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          (fun _ _ _ _ heq => σ.injective heq)
          (fun y hy => ⟨σ.symm y, mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hy).2⟩, by simp⟩)
      · intro x1 hx1 x2 hx2 heq
        exact σ.injective (hinj ((hσ_maps _).mp hx1) ((hσ_maps _).mp hx2) heq)
  have hper_pi : ∀ π ∈ Parts, (AllSub.filter (fun S : Finset (Fin (r * m)) => Set.InjOn π (S : Set (Fin (r * m))))).card = m.choose e * r ^ e := by
    intro π hπ
    have hbal := (mem_filter.mp hπ).2
    let cols := Finset.univ.powersetCard e (α := Fin m)
    have hfib := Finset.card_eq_sum_card_fiberwise
      (s := AllSub.filter (fun S : Finset (Fin (r * m)) => Set.InjOn π (S : Set (Fin (r * m))))) (t := cols) (f := fun S : Finset (Fin (r * m)) => S.image π)
      (fun S hS => by
        rcases mem_filter.mp hS with ⟨hSsub, hinj⟩
        exact mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.card_image_of_injOn hinj).trans (mem_powersetCard.mp hSsub).2⟩)
    have hcol_card : ∀ C ∈ cols, ((AllSub.filter (fun S : Finset (Fin (r * m)) => Set.InjOn π (S : Set (Fin (r * m))))).filter (fun S : Finset (Fin (r * m)) => S.image π = C)).card = r ^ e := by
      intro C hC
      have hCc : C.card = e := (mem_powersetCard.mp hC).2
      let fib (c : Fin m) := Finset.univ.filter (fun x : Fin (r * m) => π x = c)
      have hfib_c : ∀ c, (fib c).card = r := hbal
      have hbij : ((AllSub.filter (fun S : Finset (Fin (r * m)) => Set.InjOn π (S : Set (Fin (r * m))))).filter (fun S : Finset (Fin (r * m)) => S.image π = C)).card =
          (Fintype.piFinset (fun c : C => fib c.1)).card :=
        Finset.card_bij
          (fun S hS c => Classical.choose (mem_image.mp (show c.1 ∈ S.image π by rw [(mem_filter.mp hS).2]; exact c.2)))
          (fun S hS => Fintype.mem_piFinset.mpr fun c =>
            mem_filter.mpr ⟨mem_univ _, (Classical.choose_spec (mem_image.mp (show c.1 ∈ S.image π by rw [(mem_filter.mp hS).2]; exact c.2))).2⟩)
          (fun S1 h1 S2 h2 heq => by
            ext x; constructor
            · intro hx
              have hcx : π x ∈ C := by rw [← (mem_filter.mp h1).2]; exact mem_image_of_mem π hx
              have h1s := Classical.choose_spec (mem_image.mp (show π x ∈ S1.image π by rw [(mem_filter.mp h1).2]; exact hcx))
              have h2s := Classical.choose_spec (mem_image.mp (show π x ∈ S2.image π by rw [(mem_filter.mp h2).2]; exact hcx))
              have hx_eq := (mem_filter.mp (mem_filter.mp h1).1).2 h1s.1 hx h1s.2
              have hfun := congrFun heq ⟨π x, hcx⟩
              rw [← hx_eq, hfun]; exact h2s.1
            · intro hx
              have hcx : π x ∈ C := by rw [← (mem_filter.mp h2).2]; exact mem_image_of_mem π hx
              have h1s := Classical.choose_spec (mem_image.mp (show π x ∈ S1.image π by rw [(mem_filter.mp h1).2]; exact hcx))
              have h2s := Classical.choose_spec (mem_image.mp (show π x ∈ S2.image π by rw [(mem_filter.mp h2).2]; exact hcx))
              have hx_eq := (mem_filter.mp (mem_filter.mp h2).1).2 h2s.1 hx h2s.2
              have hfun := congrFun heq ⟨π x, hcx⟩
              rw [← hx_eq, ← hfun]; exact h1s.1)
          (fun g hg => by
            let S := Finset.univ.image (fun c : C => g c)
            have hg_col : ∀ c : C, π (g c) = c.1 := fun c => (mem_filter.mp (Fintype.mem_piFinset.mp hg c)).2
            have hg_inj : Function.Injective g := fun c1 c2 h => Subtype.ext (by rw [← hg_col c1, ← hg_col c2, h])
            have hSc : S.card = e := by rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_coe, hCc]
            have hS_inj : Set.InjOn π S := fun x1 hx1 x2 hx2 hcol => by
              rcases mem_image.mp hx1 with ⟨c1, _, rfl⟩; rcases mem_image.mp hx2 with ⟨c2, _, rfl⟩
              rw [hg_col, hg_col] at hcol; rw [Subtype.ext hcol]
            have hS_img : S.image π = C := by
              ext col; simp only [S, mem_image, mem_univ, true_and]
              exact ⟨fun ⟨_, ⟨c, rfl⟩, h⟩ => h ▸ hg_col c ▸ c.2, fun hc => ⟨g ⟨col, hc⟩, ⟨⟨col, hc⟩, rfl⟩, hg_col ⟨col, hc⟩⟩⟩
            refine ⟨S, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨Finset.subset_univ _, hSc⟩, hS_inj⟩, hS_img⟩, ?_⟩
            funext c
            have hspec := Classical.choose_spec (mem_image.mp (show c.1 ∈ S.image π by rw [hS_img]; exact c.2))
            exact hS_inj hspec.1 (mem_image_of_mem g (mem_univ c)) (hspec.2.trans (hg_col c).symm))
      rw [hbij, Fintype.card_piFinset]; simp [hfib_c, hCc]
    rw [hfib, Finset.sum_congr rfl hcol_card, Finset.sum_const, smul_eq_mul,
        show cols.card = m.choose e by simp [cols, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
  refine le_of_eq ?_
  have hmain : (Parts.filter (fun π => Set.InjOn π (D : Set (Fin (r * m))))).card * (r * m).choose e =
      Parts.card * m.choose e * r ^ e := calc
    (Parts.filter (fun π => Set.InjOn π (D : Set (Fin (r * m))))).card * (r * m).choose e
      = ∑ _S ∈ AllSub, (Parts.filter (fun π => Set.InjOn π (D : Set (Fin (r * m))))).card := by simp [hcard_AllSub, mul_comm]
    _ = ∑ S ∈ AllSub, (Parts.filter (fun π => Set.InjOn π (S : Set (Fin (r * m))))).card :=
        Finset.sum_congr rfl fun S hS => (hsym_eq S hS).symm
    _ = ∑ π ∈ Parts, (AllSub.filter (fun S : Finset (Fin (r * m)) => Set.InjOn π (S : Set (Fin (r * m))))).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
    _ = ∑ _π ∈ Parts, m.choose e * r ^ e := Finset.sum_congr rfl hper_pi
    _ = Parts.card * m.choose e * r ^ e := by simp [mul_assoc]
  convert hmain using 4

/-! ### Part B — OEIS A000311 (`schroderT`) & Pure-`ℚ` EGF Majorant -/

/-- OEIS A000311 (Schröder's fourth problem / total partitions of `v` labeled elements). -/
def schroderT : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | v + 2 =>
    ∑ j ∈ (Finset.Ico 1 (v + 2)).attach,
      (v + 1).choose (j.1 - 1) * schroderT j.1 *
        (if v + 2 - j.1 = 1 then 1 else 2 * schroderT (v + 2 - j.1))
termination_by v => v
decreasing_by
  · exact (mem_Ico.mp j.2).2
  · have := (mem_Ico.mp j.2).1; omega

/-- Helper `h(k) = if k ≤ 1 then 1 else 2 * schroderT k`. -/
def schroderH (k : ℕ) : ℕ :=
  if k ≤ 1 then 1 else 2 * schroderT k

lemma schroderT_succ_eq (v : ℕ) (hv : 2 ≤ v) :
    schroderT v = ∑ j ∈ Finset.Ico 1 v, (v - 1).choose (j - 1) * schroderT j * schroderH (v - j) := by
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 2 := ⟨v - 2, by omega⟩
  rw [schroderT]
  rw [← Finset.sum_attach (s := Finset.Ico 1 (u + 2))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := mem_Ico.mp j.2
  simp only [schroderH]
  have hiff : (u + 2 - j.1 ≤ 1) ↔ (u + 2 - j.1 = 1) := by omega
  simp only [hiff, show u + 2 - 1 = u + 1 by omega]

theorem schroderT_values_1_to_8 :
    [1, 2, 3, 4, 5, 6, 7, 8].map schroderT = [1, 1, 4, 26, 236, 2752, 39208, 660032] := by
  decide +kernel

private def egfG (n : ℕ) : ℚ := (schroderT n : ℚ) / n.factorial
private def egfH (n : ℕ) : ℚ := (schroderH n : ℚ) / n.factorial

private def egfE : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    (1 / (k + 1 : ℚ)) * ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * egfE (n + 1 - j) k

private lemma egfG_nn (n : ℕ) : 0 ≤ egfG n := by unfold egfG; positivity
private lemma egfH_nn (n : ℕ) : 0 ≤ egfH n := by unfold egfH; positivity

private lemma egfE_nn : ∀ n k : ℕ, 0 ≤ egfE n k
  | 0, 0 => by simp [egfE]
  | _ + 1, 0 => by simp [egfE]
  | 0, _ + 1 => by simp [egfE]
  | n + 1, k + 1 => by
    unfold egfE
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun j hj =>
      mul_nonneg (egfG_nn j) (egfE_nn (n + 1 - j) k))
termination_by n _ => n
decreasing_by have := (mem_Ico.mp hj).1; omega

private lemma egfE_eq_zero_of_lt : ∀ n k : ℕ, n < k → egfE n k = 0
  | 0, 0, h => by omega
  | _ + 1, 0, h => by omega
  | 0, _ + 1, _ => by simp [egfE]
  | n + 1, k + 1, h => by
    unfold egfE
    suffices hs : ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * egfE (n + 1 - j) k = 0 by rw [hs, mul_zero]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 := (mem_Ico.mp hj).1
    rw [egfE_eq_zero_of_lt (n + 1 - j) k (by omega), mul_zero]
termination_by n _ => n
decreasing_by have := (mem_Ico.mp hj).1; omega

private lemma egfE_one : ∀ n : ℕ, 1 ≤ n → egfE n 1 = egfG n
  | 0, h => by omega
  | n + 1, _ => by
    unfold egfE
    have hs : ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * egfE (n + 1 - j) 0 = egfG (n + 1) := by
      rw [← Finset.add_sum_erase _ _ (mem_Ico.mpr ⟨by omega, by omega⟩ : n + 1 ∈ Finset.Ico 1 (n + 2))]
      have h0 : egfG (n + 1) * egfE (n + 1 - (n + 1)) 0 = egfG (n + 1) := by simp [egfE]
      have hrest : ∑ j ∈ (Finset.Ico 1 (n + 2)).erase (n + 1), egfG j * egfE (n + 1 - j) 0 = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hne : j ≠ n + 1 := (mem_erase.mp hj).1
          have hlt := (mem_Ico.mp (mem_erase.mp hj).2).2
          cases hsub : n + 1 - j with
          | zero => omega
          | succ m => simp [egfE]
      rw [h0, hrest, add_zero]
    rw [hs]; norm_num

private lemma egfE_ode : ∀ n k : ℕ, 1 ≤ k →
    (n : ℚ) * egfE n k = ∑ j ∈ Finset.Ico 1 (n + 1), (j : ℚ) * egfG j * egfE (n - j) (k - 1)
  | 0, k, hk => by
    cases k with
    | zero => omega
    | succ k' => simp [egfE]
  | n + 1, 1, _ => by
    rw [egfE_one (n + 1) (by omega)]
    rw [← Finset.add_sum_erase _ _ (mem_Ico.mpr ⟨by omega, by omega⟩ : n + 1 ∈ Finset.Ico 1 (n + 2))]
    have h0 : ((n + 1 : ℕ) : ℚ) * egfG (n + 1) * egfE (n + 1 - (n + 1)) 0 = ((n + 1 : ℕ) : ℚ) * egfG (n + 1) := by
      simp [egfE]
    have hrest : ∑ j ∈ (Finset.Ico 1 (n + 2)).erase (n + 1), (j : ℚ) * egfG j * egfE (n + 1 - j) 0 = 0 :=
      Finset.sum_eq_zero fun j hj => by
        have hne : j ≠ n + 1 := (mem_erase.mp hj).1
        have hlt := (mem_Ico.mp (mem_erase.mp hj).2).2
        cases hsub : n + 1 - j with
        | zero => omega
        | succ m => simp [egfE]
    rw [h0, hrest, add_zero]
  | n + 1, k + 2, _ => by
    have hdef : egfE (n + 1) (k + 2) =
        (1 / (k + 2 : ℚ)) * ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * egfE (n + 1 - j) (k + 1) := by
      simp only [egfE, Nat.cast_add]; ring_nf
    have hsplit : ((n + 1 : ℕ) : ℚ) * ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * egfE (n + 1 - j) (k + 1) =
        (∑ j ∈ Finset.Ico 1 (n + 2), (j : ℚ) * egfG j * egfE (n + 1 - j) (k + 1)) +
        (∑ j ∈ Finset.Ico 1 (n + 2), egfG j * (((n + 1 - j : ℕ) : ℚ) * egfE (n + 1 - j) (k + 1))) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n + 1 := by have := (mem_Ico.mp hj).2; omega
      have hcast : ((n + 1 - j : ℕ) : ℚ) = ((n + 1 : ℕ) : ℚ) - (j : ℚ) := by
        exact_mod_cast (by omega : ((n + 1 - j : ℕ) : ℤ) = (n + 1 : ℤ) - j)
      rw [hcast]; ring
    have hsecond : ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * (((n + 1 - j : ℕ) : ℚ) * egfE (n + 1 - j) (k + 1)) =
        (k + 1 : ℚ) * ∑ a ∈ Finset.Ico 1 (n + 2), (a : ℚ) * egfG a * egfE (n + 1 - a) (k + 1) := by
      have hih : ∑ j ∈ Finset.Ico 1 (n + 2), egfG j * (((n + 1 - j : ℕ) : ℚ) * egfE (n + 1 - j) (k + 1)) =
          ∑ j ∈ Finset.Ico 1 (n + 2), egfG j *
            ∑ a ∈ Finset.Ico 1 (n + 1 - j + 1), (a : ℚ) * egfG a * egfE (n + 1 - j - a) k :=
        Finset.sum_congr rfl fun j hj => by
          congr 1; exact egfE_ode (n + 1 - j) (k + 1) (by omega)
      rw [hih]
      simp_rw [Finset.mul_sum]
      have hswap : ∑ j ∈ Finset.Ico 1 (n + 2), ∑ a ∈ Finset.Ico 1 (n + 1 - j + 1),
            egfG j * ((a : ℚ) * egfG a * egfE (n + 1 - j - a) k) =
          ∑ a ∈ Finset.Ico 1 (n + 2), ∑ j ∈ Finset.Ico 1 (n + 1 - a + 1),
            egfG j * ((a : ℚ) * egfG a * egfE (n + 1 - a - j) k) := by
        let T := (Finset.Ico 1 (n + 2) ×ˢ Finset.Ico 1 (n + 2)).filter (fun p => p.1 + p.2 ≤ n + 1)
        have hL : ∑ j ∈ Finset.Ico 1 (n + 2), ∑ a ∈ Finset.Ico 1 (n + 1 - j + 1),
              egfG j * ((a : ℚ) * egfG a * egfE (n + 1 - j - a) k) =
            ∑ p ∈ T, egfG p.1 * ((p.2 : ℚ) * egfG p.2 * egfE (n + 1 - p.1 - p.2) k) := by
          rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [← Finset.sum_filter]
          congr 1; ext a; simp only [mem_Ico, mem_filter]
          have := mem_Ico.mp hj; omega
        have hR : ∑ a ∈ Finset.Ico 1 (n + 2), ∑ j ∈ Finset.Ico 1 (n + 1 - a + 1),
              egfG j * ((a : ℚ) * egfG a * egfE (n + 1 - a - j) k) =
            ∑ p ∈ T, egfG p.1 * ((p.2 : ℚ) * egfG p.2 * egfE (n + 1 - p.2 - p.1) k) := by
          rw [Finset.sum_filter, Finset.sum_product_right]
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp only [mem_Ico, mem_filter]
          have := mem_Ico.mp ha; omega
        rw [hL, hR]
        refine Finset.sum_congr rfl fun p _ => by
          rw [show n + 1 - p.1 - p.2 = n + 1 - p.2 - p.1 by omega]
      rw [hswap]
      refine Finset.sum_congr rfl fun a ha => ?_
      have hpull : ∑ j ∈ Finset.Ico 1 (n + 1 - a + 1), egfG j * ((a : ℚ) * egfG a * egfE (n + 1 - a - j) k) =
          (a : ℚ) * egfG a * ∑ j ∈ Finset.Ico 1 (n + 1 - a + 1), egfG j * egfE (n + 1 - a - j) k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      rw [hpull]
      have hrec : (k + 1 : ℚ) * egfE (n + 1 - a) (k + 1) =
          ∑ j ∈ Finset.Ico 1 (n + 1 - a + 1), egfG j * egfE (n + 1 - a - j) k := by
        cases hm : n + 1 - a with
        | zero => simp [egfE]
        | succ m =>
          have : egfE (m + 1) (k + 1) = (1 / (k + 1 : ℚ)) * ∑ j ∈ Finset.Ico 1 (m + 2), egfG j * egfE (m + 1 - j) k := by
            simp only [egfE]
          rw [this]; field_simp [(by positivity : (k + 1 : ℚ) ≠ 0)]
      rw [← hrec]; ring
    rw [hdef, ← mul_assoc, mul_comm ((n + 1 : ℕ) : ℚ) _, mul_assoc, hsplit, hsecond]
    have hcomb : (∑ j ∈ Finset.Ico 1 (n + 2), (j : ℚ) * egfG j * egfE (n + 1 - j) (k + 1)) +
        (k + 1 : ℚ) * ∑ a ∈ Finset.Ico 1 (n + 2), (a : ℚ) * egfG a * egfE (n + 1 - a) (k + 1) =
        (k + 2 : ℚ) * ∑ j ∈ Finset.Ico 1 (n + 2), (j : ℚ) * egfG j * egfE (n + 1 - j) (k + 1) := by ring
    rw [hcomb]; field_simp [(by positivity : (k + 2 : ℚ) ≠ 0)]
    rfl
termination_by n _ => n
decreasing_by
  all_goals
    first
    | (have := (mem_Ico.mp hj).1; omega)

private lemma egfH_eq_sum_egfE : ∀ n : ℕ, egfH n = ∑ k ∈ Finset.range (n + 1), egfE n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [egfH, schroderH, egfE]
    | 1 => simp [egfH, schroderH, egfE, egfG, schroderT, Finset.sum_range_succ]
    | m + 2 =>
      have hG_rec : ((m + 2 : ℕ) : ℚ) * egfG (m + 2) =
          ∑ j ∈ Finset.Ico 1 (m + 2), (j : ℚ) * egfG j * egfH (m + 2 - j) := by
        unfold egfG egfH
        rw [schroderT_succ_eq (m + 2) (by omega), Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [← div_eq_mul_inv]
        have hjl := mem_Ico.mp hj
        have hch := Nat.choose_mul_factorial_mul_factorial (show j - 1 ≤ m + 1 by omega)
        have hf1 : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
        have hf2 : j.factorial = j * (j - 1).factorial := by
          cases j with | zero => omega | succ t => exact Nat.factorial_succ t
        have hsub : m + 1 - (j - 1) = m + 2 - j := by omega
        rw [hsub] at hch
        have hp1 : (0 : ℚ) < (m + 2).factorial := by exact_mod_cast Nat.factorial_pos _
        have hp2 : (0 : ℚ) < j.factorial := by exact_mod_cast Nat.factorial_pos _
        have hp3 : (0 : ℚ) < (m + 2 - j).factorial := by exact_mod_cast Nat.factorial_pos _
        have hch_q : ((m + 1).choose (j - 1) : ℚ) * (j - 1).factorial * (m + 2 - j).factorial =
            (m + 1).factorial := by exact_mod_cast hch
        have hf1_q : ((m + 2).factorial : ℚ) = (m + 2 : ℚ) * (m + 1).factorial := by exact_mod_cast hf1
        have hf2_q : (j.factorial : ℚ) = (j : ℚ) * (j - 1).factorial := by exact_mod_cast hf2
        push_cast
        field_simp [hp1.ne', hp2.ne', hp3.ne']
        rw [hf1_q, hf2_q, ← hch_q]; ring
      have hS_ode : ((m + 2 : ℕ) : ℚ) * ∑ k ∈ Finset.range (m + 3), egfE (m + 2) k =
          ∑ j ∈ Finset.Ico 1 (m + 3), (j : ℚ) * egfG j * egfH (m + 2 - j) := by
        rw [Finset.sum_range_succ', show egfE (m + 2) 0 = 0 by simp [egfE], add_zero, Finset.mul_sum]
        have h1 : ∑ k ∈ Finset.range (m + 2), ((m + 2 : ℕ) : ℚ) * egfE (m + 2) (k + 1) =
            ∑ k ∈ Finset.range (m + 2), ∑ j ∈ Finset.Ico 1 (m + 3), (j : ℚ) * egfG j * egfE (m + 2 - j) k :=
          Finset.sum_congr rfl fun k _ => by simpa using egfE_ode (m + 2) (k + 1) (by omega)
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj1 := (mem_Ico.mp hj).1
        rw [← Finset.mul_sum, ih (m + 2 - j) (by omega)]
        congr 1
        symm
        refine Finset.sum_subset (Finset.range_mono (by omega : m + 2 - j + 1 ≤ m + 2)) ?_
        intro k hk hkn
        exact egfE_eq_zero_of_lt (m + 2 - j) k (by have := mem_range.mp hk; have := mem_range.not.mp hkn; omega)
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 2)] at hS_ode
      have htop : ((m + 2 : ℕ) : ℚ) * egfG (m + 2) * egfH (m + 2 - (m + 2)) = ((m + 2 : ℕ) : ℚ) * egfG (m + 2) := by
        simp [egfH, schroderH]
      rw [htop, ← hG_rec] at hS_ode
      have hH_eq : egfH (m + 2) = 2 * egfG (m + 2) := by
        unfold egfH egfG schroderH; simp [show ¬ m + 2 ≤ 1 by omega]; ring
      have hpos : (0 : ℚ) < ((m + 2 : ℕ) : ℚ) := by positivity
      have hS_eq_tot : ((m + 2 : ℕ) : ℚ) * ∑ k ∈ Finset.range (m + 3), egfE (m + 2) k =
          ((m + 2 : ℕ) : ℚ) * egfH (m + 2) := by
        rw [hS_ode, hH_eq]; ring
      exact (mul_left_cancel₀ hpos.ne' hS_eq_tot).symm

private lemma sum_egfE_Ico2_le_pow_div_fact (k N : ℕ) (hk : 2 ≤ k) (r0 : ℚ) (hr0 : 0 ≤ r0) :
    ∑ n ∈ Finset.Ico 2 (N + 2), egfE n k * r0 ^ n ≤
      (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) ^ k / k.factorial := by
  induction k, hk using Nat.le_induction generalizing N with
  | base =>
    have hcase2 : ∀ n : ℕ, 1 ≤ n → egfE n 2 =
        (1 / 2 : ℚ) * ∑ j ∈ Finset.Ico 1 (n + 1), egfG j * egfE (n - j) 1 := by
      intro n hn; cases n with
      | zero => omega
      | succ m => simp only [egfE]; norm_num
    have hrew : 2 * ∑ n ∈ Finset.Ico 2 (N + 2), egfE n 2 * r0 ^ n =
        ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 n),
          (egfG p.2 * r0 ^ p.2) * (egfG (p.1 - p.2) * r0 ^ (p.1 - p.2)) := by
      rw [Finset.sum_sigma]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (mem_Ico.mp hn).1; omega
      rw [hcase2 n hn1, ← mul_assoc, ← mul_assoc, show (2 : ℚ) * (1 / 2) = 1 by norm_num, one_mul,
          Finset.sum_mul, Finset.sum_Ico_succ_top hn1,
          show egfG n * egfE (n - n) 1 * r0 ^ n = 0 by simp [egfE], add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl := mem_Ico.mp hj
      rw [egfE_one (n - j) (by omega),
          show r0 ^ n = r0 ^ j * r0 ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)]]
      ring
    have hinj : ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 n),
          (egfG p.2 * r0 ^ p.2) * (egfG (p.1 - p.2) * r0 ^ (p.1 - p.2)) ≤
        ∑ q ∈ Finset.Ico 1 (N + 1) ×ˢ Finset.Ico 1 (N + 1),
          (egfG q.1 * r0 ^ q.1) * (egfG q.2 * r0 ^ q.2) := by
      let T := (Finset.Ico 1 (N + 1) ×ˢ Finset.Ico 1 (N + 1)).filter (fun q => q.1 + q.2 ≤ N + 1)
      have heq : ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 n),
            (egfG p.2 * r0 ^ p.2) * (egfG (p.1 - p.2) * r0 ^ (p.1 - p.2)) =
          ∑ q ∈ T, (egfG q.1 * r0 ^ q.1) * (egfG q.2 * r0 ^ q.2) :=
        Finset.sum_bij (fun p _ => (p.2, p.1 - p.2))
          (fun p hp => by
            rcases mem_sigma.mp hp with ⟨hn, hj⟩
            have hnl := mem_Ico.mp hn; have hjl := mem_Ico.mp hj
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hjl.1, by omega⟩, mem_Ico.mpr ⟨by omega, by omega⟩⟩, by omega⟩)
          (fun p1 h1 p2 h2 heq => by
            rcases mem_sigma.mp h1 with ⟨_, hj1⟩; rcases mem_sigma.mp h2 with ⟨_, hj2⟩
            have h1' := mem_Ico.mp hj1; have h2' := mem_Ico.mp hj2
            have ha : p1.2 = p2.2 := congrArg Prod.fst heq
            have hb : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (by rw [ha]))
          (fun q hq => by
            rcases mem_filter.mp hq with ⟨hprod, hsum⟩
            rcases mem_product.mp hprod with ⟨hq1, hq2⟩
            have h1l := mem_Ico.mp hq1; have h2l := mem_Ico.mp hq2
            exact ⟨⟨q.1 + q.2, q.1⟩,
              mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩, mem_Ico.mpr ⟨h1l.1, by dsimp; omega⟩⟩,
              Prod.ext rfl (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [heq]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (mul_nonneg (egfG_nn _) (pow_nonneg hr0 _)) (mul_nonneg (egfG_nn _) (pow_nonneg hr0 _))
    have hsq : ∑ q ∈ Finset.Ico 1 (N + 1) ×ˢ Finset.Ico 1 (N + 1),
          (egfG q.1 * r0 ^ q.1) * (egfG q.2 * r0 ^ q.2) =
        (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) ^ 2 := by
      rw [pow_two, Finset.sum_mul_sum, Finset.sum_product]
    have hle : 2 * ∑ n ∈ Finset.Ico 2 (N + 2), egfE n 2 * r0 ^ n ≤
        (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) ^ 2 := hrew.le.trans (hinj.trans_eq hsq)
    have : ((2 : ℕ).factorial : ℚ) = 2 := by norm_num [Nat.factorial]
    rw [this]; linarith
  | succ k hk ih =>
    have hcase : ∀ n : ℕ, 1 ≤ n → egfE n (k + 1) =
        (1 / (k + 1 : ℚ)) * ∑ j ∈ Finset.Ico 1 (n + 1), egfG j * egfE (n - j) k := by
      intro n hn; cases n with
      | zero => omega
      | succ m => simp only [egfE]
    have hrew : (k + 1 : ℚ) * ∑ n ∈ Finset.Ico 2 (N + 2), egfE n (k + 1) * r0 ^ n =
        ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 (n + 1)),
          (egfG p.2 * r0 ^ p.2) * (egfE (p.1 - p.2) k * r0 ^ (p.1 - p.2)) := by
      rw [Finset.sum_sigma]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by have := (mem_Ico.mp hn).1; omega
      rw [hcase n hn1, ← mul_assoc, ← mul_assoc,
          mul_one_div_cancel (by positivity : (k + 1 : ℚ) ≠ 0), one_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjle : j ≤ n := by have := (mem_Ico.mp hj).2; omega
      rw [show r0 ^ n = r0 ^ j * r0 ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' hjle]]; ring
    have hle_prod : ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 (n + 1)),
          (egfG p.2 * r0 ^ p.2) * (egfE (p.1 - p.2) k * r0 ^ (p.1 - p.2)) ≤
        (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) *
          (∑ m ∈ Finset.Ico 2 (N + 1), egfE m k * r0 ^ m) := by
      rw [Finset.sum_mul_sum]
      let Ssig := ((Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 (n + 1))).filter (fun p => 2 ≤ p.1 - p.2)
      have hdrop : ∑ p ∈ (Finset.Ico 2 (N + 2)).sigma (fun n => Finset.Ico 1 (n + 1)),
            (egfG p.2 * r0 ^ p.2) * (egfE (p.1 - p.2) k * r0 ^ (p.1 - p.2)) =
          ∑ p ∈ Ssig, (egfG p.2 * r0 ^ p.2) * (egfE (p.1 - p.2) k * r0 ^ (p.1 - p.2)) := by
        symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpn => ?_
        have hlt : p.1 - p.2 < k := by
          have h2 : ¬ 2 ≤ p.1 - p.2 := fun h => hpn (mem_filter.mpr ⟨hp, h⟩)
          omega
        rw [egfE_eq_zero_of_lt (p.1 - p.2) k hlt, zero_mul, mul_zero]
      rw [hdrop]
      let T := (Finset.Ico 1 (N + 1) ×ˢ Finset.Ico 2 (N + 1)).filter (fun q => q.1 + q.2 ≤ N + 1)
      have heq : ∑ p ∈ Ssig, (egfG p.2 * r0 ^ p.2) * (egfE (p.1 - p.2) k * r0 ^ (p.1 - p.2)) =
          ∑ q ∈ T, (egfG q.1 * r0 ^ q.1) * (egfE q.2 k * r0 ^ q.2) :=
        Finset.sum_bij (fun p _ => (p.2, p.1 - p.2))
          (fun p hp => by
            rcases mem_filter.mp hp with ⟨hps, hge2⟩
            rcases mem_sigma.mp hps with ⟨hn, hj⟩
            have hnl := mem_Ico.mp hn; have hjl := mem_Ico.mp hj
            exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ico.mpr ⟨hjl.1, by omega⟩, mem_Ico.mpr ⟨hge2, by omega⟩⟩, by omega⟩)
          (fun p1 h1 p2 h2 heq => by
            have h1' := (mem_filter.mp h1).2; have h2' := (mem_filter.mp h2).2
            rcases mem_sigma.mp (mem_filter.mp h1).1 with ⟨_, hj1⟩
            rcases mem_sigma.mp (mem_filter.mp h2).1 with ⟨_, hj2⟩
            have := mem_Ico.mp hj1; have := mem_Ico.mp hj2
            have ha : p1.2 = p2.2 := congrArg Prod.fst heq
            have hb : p1.1 - p1.2 = p2.1 - p2.2 := congrArg Prod.snd heq
            exact Sigma.ext (by omega) (by rw [ha]))
          (fun q hq => by
            rcases mem_filter.mp hq with ⟨hprod, hsum⟩
            rcases mem_product.mp hprod with ⟨hq1, hq2⟩
            have h1l := mem_Ico.mp hq1; have h2l := mem_Ico.mp hq2
            exact ⟨⟨q.1 + q.2, q.1⟩,
              mem_filter.mpr ⟨mem_sigma.mpr ⟨mem_Ico.mpr ⟨by dsimp; omega, by dsimp; omega⟩, mem_Ico.mpr ⟨h1l.1, by dsimp; omega⟩⟩, by dsimp; omega⟩,
              Prod.ext rfl (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      rw [heq, ← Finset.sum_product']
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
        mul_nonneg (mul_nonneg (egfG_nn _) (pow_nonneg hr0 _)) (mul_nonneg (egfE_nn _ _) (pow_nonneg hr0 _))
    have hprev : ∑ m ∈ Finset.Ico 2 (N + 1), egfE m k * r0 ^ m ≤
        (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) ^ k / k.factorial := by
      cases N with
      | zero => simp; positivity
      | succ N' =>
        refine (ih N').trans (div_le_div_of_nonneg_right (pow_le_pow_left₀
          (Finset.sum_nonneg fun n _ => mul_nonneg (egfG_nn n) (pow_nonneg hr0 n)) ?_ k) (by positivity))
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega)) fun n _ _ =>
          mul_nonneg (egfG_nn n) (pow_nonneg hr0 n)
    have hmul := (hrew.le.trans hle_prod).trans
      (mul_le_mul_of_nonneg_left hprev (Finset.sum_nonneg fun n _ => mul_nonneg (egfG_nn n) (pow_nonneg hr0 n)))
    have hf : ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * k.factorial := by exact_mod_cast Nat.factorial_succ k
    rw [hf, ← div_div]
    have hmul' : (k + 1 : ℚ) * ∑ n ∈ Finset.Ico 2 (N + 2), egfE n (k + 1) * r0 ^ n ≤
        (∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n) ^ (k + 1) / k.factorial :=
      hmul.trans_eq (by rw [pow_succ']; ring)
    have hdiv := (le_div_iff₀' (by positivity : (0 : ℚ) < (k + 1 : ℚ))).mpr hmul'
    exact hdiv.trans_eq (by rw [div_div, mul_comm (k.factorial : ℚ) _, ← div_div])

/-- **3-Line Pure-`ℚ` EGF Majorant Theorem (OEIS A000311)**:
For ALL `v ≥ 1`, `100 * 77^v * schroderT v ≤ 69 * 200^v * v!`. -/
theorem schroderT_egf_majorant (v : ℕ) (hv : 1 ≤ v) :
    100 * 77 ^ v * schroderT v ≤ 69 * 200 ^ v * v.factorial := by
  let r0 : ℚ := 77 / 200
  let L : ℚ := 69 / 100
  have hS_le : ∀ N : ℕ, ∑ n ∈ Finset.Ico 1 (N + 1), egfG n * r0 ^ n ≤ L := by
    intro N; induction N with
    | zero => dsimp [L]; norm_num
    | succ N ih =>
      cases N with
      | zero =>
        simp [egfG, schroderT, r0, L]; norm_num
      | succ M =>
        let Sprev := ∑ n ∈ Finset.Ico 1 (M + 2), egfG n * r0 ^ n
        have hstep_g : ∀ n, 2 ≤ n → egfG n = ∑ k ∈ Finset.Ico 2 (n + 1), egfE n k := fun n hn => by
          have hh := egfH_eq_sum_egfE n
          have h2 : egfH n = 2 * egfG n := by unfold egfH egfG schroderH; simp [show ¬ n ≤ 1 by omega]; ring
          have hsp : ∑ k ∈ Finset.range (n + 1), egfE n k =
              egfE n 0 + egfE n 1 + ∑ k ∈ Finset.Ico 2 (n + 1), egfE n k := by
            have := Finset.sum_range_add_sum_Ico (fun k => egfE n k) (show 2 ≤ n + 1 by omega)
            rw [← this, Finset.sum_range_succ, Finset.sum_range_one]
          have h0 : egfE n 0 = 0 := by cases n with | zero => omega | succ t => simp [egfE]
          have h1 : egfE n 1 = egfG n := egfE_one n (by omega)
          rw [h2, hsp, h0, h1] at hh; linarith
        have hS_eq : ∑ n ∈ Finset.Ico 1 (M + 3), egfG n * r0 ^ n =
            r0 + ∑ k ∈ Finset.Ico 2 (M + 3), ∑ n ∈ Finset.Ico 2 (M + 3), egfE n k * r0 ^ n := by
          rw [← Finset.add_sum_erase _ _ (mem_Ico.mpr ⟨by omega, by omega⟩ : 1 ∈ Finset.Ico 1 (M + 3))]
          have h1 : egfG 1 * r0 ^ 1 = r0 := by simp [egfG, schroderT]
          have hrest : (Finset.Ico 1 (M + 3)).erase 1 = Finset.Ico 2 (M + 3) := by
            ext x; simp only [mem_erase, mem_Ico]; omega
          rw [h1, hrest]; congr 1
          calc ∑ n ∈ Finset.Ico 2 (M + 3), egfG n * r0 ^ n
              = ∑ n ∈ Finset.Ico 2 (M + 3), ∑ k ∈ Finset.Ico 2 (M + 3), egfE n k * r0 ^ n :=
                Finset.sum_congr rfl fun n hn => by
                  rw [hstep_g n (mem_Ico.mp hn).1, Finset.sum_mul]
                  refine Finset.sum_subset (Finset.Ico_subset_Ico_right (by have := (mem_Ico.mp hn).2; omega)) ?_
                  intro k hk hkn
                  rw [egfE_eq_zero_of_lt n k (by have := (mem_Ico.mp hk).2; have := mem_Ico.not.mp hkn; have := (mem_Ico.mp hn).2; have := (mem_Ico.mp hk).1; omega), zero_mul]
            _ = _ := Finset.sum_comm
        have hbound_k : ∀ k, 2 ≤ k → ∑ n ∈ Finset.Ico 2 (M + 3), egfE n k * r0 ^ n ≤ L ^ k / k.factorial := by
          intro k hk
          refine (sum_egfE_Ico2_le_pow_div_fact k (M + 1) hk r0 (by dsimp [r0]; positivity)).trans ?_
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀
            (Finset.sum_nonneg fun n _ => mul_nonneg (egfG_nn n) (by dsimp [r0]; positivity)) ih k) (by positivity)
        -- Tail bound: r0 + ∑_{k=2}^∞ L^k / k! <= r0 + L^2/2 + L^3/6 + L^4/24 + L^5/120 + (L^6/720)/(1-L/7) <= L
        have hsum_L : r0 + ∑ k ∈ Finset.Ico 2 (M + 3), L ^ k / k.factorial ≤ L := by
          have htail : ∀ K : ℕ, ∑ k ∈ Finset.Ico 6 (6 + K), L ^ k / k.factorial ≤
              (L ^ 6 / 720) * (1 / (1 - L / 7)) := by
            intro K
            have hgeom : ∀ j : ℕ, L ^ (6 + j) / (6 + j).factorial ≤ (L ^ 6 / 720) * (L / 7) ^ j := by
              intro j; induction j with
              | zero => norm_num [Nat.factorial]
              | succ j ihj =>
                have h6j : 6 + (j + 1) = (6 + j) + 1 := by omega
                have hf_ge : (7 : ℚ) ≤ (6 + j + 1 : ℕ) := by exact_mod_cast (by omega : 7 ≤ 6 + j + 1)
                have hd : L / ((6 + j + 1 : ℕ) : ℚ) ≤ L / 7 :=
                  div_le_div_of_nonneg_left (by dsimp [L]; norm_num) (by norm_num) hf_ge
                calc L ^ (6 + (j + 1)) / ((6 + (j + 1)).factorial : ℚ)
                    = (L ^ (6 + j) / (6 + j).factorial) * (L / ((6 + j + 1 : ℕ) : ℚ)) := by
                        rw [h6j, pow_succ, Nat.factorial_succ]; push_cast; field_simp
                  _ ≤ ((L ^ 6 / 720) * (L / 7) ^ j) * (L / 7) :=
                      mul_le_mul ihj hd (by dsimp [L]; positivity) (by dsimp [L]; positivity)
                  _ = (L ^ 6 / 720) * (L / 7) ^ (j + 1) := by rw [pow_succ]; ring
            calc ∑ k ∈ Finset.Ico 6 (6 + K), L ^ k / k.factorial
                = ∑ j ∈ Finset.range K, L ^ (6 + j) / (6 + j).factorial :=
                  Finset.sum_bij (fun k _ => k - 6)
                    (fun k hk => mem_range.mpr (by have := mem_Ico.mp hk; omega))
                    (fun k1 h1 k2 h2 h => by have := mem_Ico.mp h1; have := mem_Ico.mp h2; omega)
                    (fun j hj => ⟨6 + j, mem_Ico.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
                    (fun k hk => by rw [show 6 + (k - 6) = k by have := mem_Ico.mp hk; omega])
              _ ≤ ∑ j ∈ Finset.range K, (L ^ 6 / 720) * (L / 7) ^ j := Finset.sum_le_sum fun j _ => hgeom j
              _ = (L ^ 6 / 720) * ∑ j ∈ Finset.range K, (L / 7) ^ j := (Finset.mul_sum _ _ _).symm
              _ ≤ (L ^ 6 / 720) * (1 / (1 - L / 7)) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by dsimp [L]; positivity)
                  have hq := geom_sum_eq (show L / 7 ≠ 1 by dsimp [L]; norm_num) K
                  rw [hq]
                  have hlt : (L / 7) ^ K ≥ 0 := by dsimp [L]; positivity
                  have hden : 0 < 1 - L / 7 := by dsimp [L]; norm_num
                  rw [show ((L / 7) ^ K - 1) / (L / 7 - 1) = (1 - (L / 7) ^ K) / (1 - L / 7) by ring]
                  exact div_le_div_of_nonneg_right (by linarith) hden.le
          have hfin : ∑ k ∈ Finset.Ico 2 (M + 3), L ^ k / k.factorial ≤
              (∑ k ∈ Finset.Ico 2 6, L ^ k / k.factorial) + (L ^ 6 / 720) * (1 / (1 - L / 7)) := by
            by_cases h6 : M + 3 ≤ 6
            · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := Finset.Ico 2 (M + 3)) (t := Finset.Ico 2 6)
                (f := fun k => L ^ k / k.factorial) (Finset.Ico_subset_Ico_right h6)
                (fun _ _ _ => by dsimp [L]; positivity)
              linarith [show (0 : ℚ) ≤ (L ^ 6 / 720) * (1 / (1 - L / 7)) by dsimp [L]; positivity]
            · have hsp : ∑ k ∈ Finset.Ico 2 (M + 3), L ^ k / k.factorial =
                  (∑ k ∈ Finset.Ico 2 6, L ^ k / k.factorial) +
                  (∑ k ∈ Finset.Ico 6 (6 + (M + 3 - 6)), L ^ k / k.factorial) := by
                rw [show 6 + (M + 3 - 6) = M + 3 by omega]
                exact (Finset.sum_Ico_consecutive _ (by omega : 2 ≤ 6) (by omega : 6 ≤ M + 3)).symm
              rw [hsp]; linarith [htail (M + 3 - 6)]
          have hnum : r0 + ((∑ k ∈ Finset.Ico 2 6, L ^ k / k.factorial) + (L ^ 6 / 720) * (1 / (1 - L / 7))) ≤ L := by
            dsimp [r0, L]; norm_num [Finset.sum_Ico_succ_top, Nat.factorial]
          linarith
        rw [hS_eq]
        have hsle : ∑ k ∈ Finset.Ico 2 (M + 3), ∑ n ∈ Finset.Ico 2 (M + 3), egfE n k * r0 ^ n ≤
            ∑ k ∈ Finset.Ico 2 (M + 3), L ^ k / k.factorial :=
          Finset.sum_le_sum fun k hk => hbound_k k (mem_Ico.mp hk).1
        calc r0 + ∑ k ∈ Finset.Ico 2 (M + 3), ∑ n ∈ Finset.Ico 2 (M + 3), egfE n k * r0 ^ n
            ≤ r0 + ∑ k ∈ Finset.Ico 2 (M + 3), L ^ k / k.factorial := by linarith only [hsle]
          _ ≤ L := hsum_L
  have hterm : egfG v * r0 ^ v ≤ L :=
    (Finset.single_le_sum (s := Finset.Ico 1 (v + 1)) (f := fun n => egfG n * r0 ^ n)
      (fun n _ => mul_nonneg (egfG_nn n) (by dsimp [r0]; positivity)) (mem_Ico.mpr ⟨hv, by omega⟩)).trans (hS_le v)
  have hfact_pos : (0 : ℚ) < v.factorial := by exact_mod_cast Nat.factorial_pos v
  have h200_pos : (0 : ℚ) < (200 : ℚ) ^ v := by positivity
  have hq : (100 : ℚ) * 77 ^ v * schroderT v ≤ 69 * 200 ^ v * v.factorial := by
    dsimp only [egfG, r0, L] at hterm; rw [div_pow] at hterm
    have hmul := mul_le_mul_of_nonneg_right hterm (by positivity : (0 : ℚ) ≤ 100 * 200 ^ v * v.factorial)
    have hL_eq : (schroderT v : ℚ) / v.factorial * (77 ^ v / 200 ^ v) * (100 * 200 ^ v * v.factorial) =
        100 * 77 ^ v * schroderT v := by field_simp [hfact_pos.ne', h200_pos.ne']
    have hR_eq : (69 / 100 : ℚ) * (100 * 200 ^ v * v.factorial) = 69 * 200 ^ v * v.factorial := by ring
    linarith only [hmul, hL_eq, hR_eq]
  exact_mod_cast hq

/-! ### Fast Kernel Evaluation Helpers (Balanced Binary Product & `O(v²)` Schröder DP) -/

/-- Balanced binary product `∏_{i=0}^{len-1} (lo + i)` — evaluates in `O(log len)` depth in Lean's kernel! -/
def prodRangeFast (lo : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => lo
  | n + 2 =>
    let half := (n + 2) / 2
    prodRangeFast lo half * prodRangeFast (lo + half) (n + 2 - half)
termination_by len => len
decreasing_by all_goals omega

lemma prodRangeFast_eq_prod (lo len : ℕ) :
    prodRangeFast lo len = ∏ j ∈ Finset.range len, (lo + j) := by
  induction len using Nat.strong_induction_on generalizing lo with
  | h len ih =>
    match len with
    | 0 => simp [prodRangeFast]
    | 1 => simp [prodRangeFast]
    | n + 2 =>
      let half := (n + 2) / 2
      have h1 : half < n + 2 := by omega
      have h2 : n + 2 - half < n + 2 := by omega
      simp only [prodRangeFast]
      rw [ih half h1 lo, ih (n + 2 - half) h2 (lo + half)]
      have hsp := (Finset.prod_range_add (fun j => lo + j) half (n + 2 - half)).symm
      rw [show half + (n + 2 - half) = n + 2 by omega] at hsp
      rw [← hsp]
      congr 1; exact Finset.prod_congr rfl fun j _ => by ring

lemma prodRangeFast_eq_descProd (N k : ℕ) (_hk : k ≤ N) :
    prodRangeFast (N + 1 - k) k = descProd N k := by
  rw [prodRangeFast_eq_prod]; unfold descProd; rw [prodInterval_eq_prod]

lemma prodRangeFast_one_eq_factorial (k : ℕ) :
    prodRangeFast 1 k = k.factorial := by
  rw [prodRangeFast_eq_prod]
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; ring

/-- `O(v²)` DP table `[schroderT 0, schroderT 1, ..., schroderT k]`. -/
def schroderTList : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | v + 2 =>
    let prev := schroderTList (v + 1)
    let nextVal := (List.range (v + 1)).foldl (fun acc idx =>
      let j := idx + 1
      let tj := prev.getD j 0
      let r := v + 2 - j
      let hr := if r = 1 then 1 else 2 * prev.getD r 0
      acc + (v + 1).choose idx * tj * hr) 0
    prev ++ [nextVal]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

lemma schroderTList_spec (k : ℕ) :
    (schroderTList k).length = k + 1 ∧ ∀ n ≤ k, (schroderTList k).getD n 0 = schroderT n := by
  induction k with
  | zero =>
    refine ⟨rfl, fun n hn => ?_⟩
    have : n = 0 := by omega
    subst this; simp [schroderTList, schroderT]
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨rfl, fun n hn => ?_⟩
      interval_cases n <;> simp [schroderTList, schroderT]
    | succ v =>
      rcases ih with ⟨hlen, hget⟩
      have hval : (List.range (v + 1)).foldl (fun acc idx =>
          acc + (v + 1).choose idx * (schroderTList (v + 1)).getD (idx + 1) 0 *
            (if v + 2 - (idx + 1) = 1 then 1 else 2 * (schroderTList (v + 1)).getD (v + 2 - (idx + 1)) 0)) 0 =
          schroderT (v + 2) := by
        rw [foldl_add_eq_sum, zero_add]
        have hlist_sum : ∀ (m : ℕ) (f : ℕ → ℕ), ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
          intro m f; induction m with
          | zero => simp
          | succ m ihm => rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, ihm, Finset.sum_range_succ]
        have hsum_eq : ((List.range (v + 1)).map (fun idx =>
            (v + 1).choose idx * (schroderTList (v + 1)).getD (idx + 1) 0 *
              (if v + 2 - (idx + 1) = 1 then 1 else 2 * (schroderTList (v + 1)).getD (v + 2 - (idx + 1)) 0))).sum =
            ∑ idx ∈ Finset.range (v + 1),
              (v + 1).choose idx * schroderT (idx + 1) * schroderH (v + 2 - (idx + 1)) := by
          rw [hlist_sum]
          refine Finset.sum_congr rfl fun idx hidx => ?_
          have hlt := mem_range.mp hidx
          rw [hget (idx + 1) (by omega)]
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
      refine ⟨by simp [schroderTList, hlen], fun n hn => ?_⟩
      simp only [schroderTList]
      by_cases hlt : n < v + 2
      · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : n < (schroderTList (v + 1)).length),
            ← List.getD_eq_getElem?_getD]
        exact hget n (by omega)
      · have heq : n = v + 2 := by omega
        subst heq
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : (schroderTList (v + 1)).length ≤ v + 2)]
        have hidx : v + 2 - (schroderTList (v + 1)).length = 0 := by omega
        rw [hidx]; simpa using hval

/-! ### Part A — Coupled Prism `K_a □ K_2` (`a ≥ 15`, `r = 4`) & Unconditional Dirac Boundary (`v ≥ 35`) -/

/-- Canonical contracted prism `(K_a □ K_2) / e_M` on `Fin (2 * a - 1)`:
`0` is universal (merged rung), `1..a-1` and `a..2a-2` are two `(a-1)`-cliques with matching `x + a = y + 1`. -/
def graphPrismContract (a : ℕ) : SimpleGraph (Fin (2 * a - 1)) where
  Adj u v := u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨
    ((u.val < a) = (v.val < a)) ∨ u.val + a = v.val + 1 ∨ v.val + a = u.val + 1)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h1 | h2 | h3 | h4 | h5
    · exact Or.inr (Or.inl h1)
    · exact Or.inl h2
    · exact Or.inr (Or.inr (Or.inl h3.symm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h5)))⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (a : ℕ) : DecidableRel (graphPrismContract a).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨
    ((u.val < a) = (v.val < a)) ∨ u.val + a = v.val + 1 ∨ v.val + a = u.val + 1)))

lemma degree_graphPrismContract_ge (a : ℕ) (ha : 2 ≤ a) (u : Fin (2 * a - 1)) :
    a ≤ (graphPrismContract a).degree u := by
  rw [SimpleGraph.degree]
  by_cases h0 : u.val = 0
  · have hsub : Finset.univ.erase u ⊆ (graphPrismContract a).neighborFinset u := fun v hv =>
      (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨(mem_erase.mp hv).1.symm, Or.inl h0⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin] at this
    omega
  · by_cases hu : u.val < a
    · let mate : Fin (2 * a - 1) := ⟨u.val + a - 1, by omega⟩
      let clq := (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).erase u
      have hsub : insert mate clq ⊆ (graphPrismContract a).neighborFinset u := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hvc
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega,
             Or.inr (Or.inr (Or.inr (Or.inl (by dsimp [mate]; omega))))⟩
        · rcases mem_erase.mp hvc with ⟨hvu, hvf⟩
          have hvlt := (mem_filter.mp hvf).2
          exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvu.symm, Or.inr (Or.inr (Or.inl (by simp [hu, hvlt])))⟩
      have hnm : mate ∉ clq := fun h => by
        have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      have := Finset.card_le_card hsub
      have hclq_mem : u ∈ Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
      rw [Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hclq_mem, hcA] at this
      omega
    · let mate : Fin (2 * a - 1) := ⟨u.val + 1 - a, by omega⟩
      let w0 : Fin (2 * a - 1) := ⟨0, by omega⟩
      let clq := (Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a)).erase u
      have hsub : insert w0 (insert mate clq) ⊆ (graphPrismContract a).neighborFinset u := by
        intro v hv
        rcases mem_insert.mp hv with rfl | hv'
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
            ⟨fun e => h0 (congrArg Fin.val e), Or.inr (Or.inl rfl)⟩
        · rcases mem_insert.mp hv' with rfl | hvc
          · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
              ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega,
               Or.inr (Or.inr (Or.inr (Or.inr (by dsimp [mate]; omega))))⟩
          · rcases mem_erase.mp hvc with ⟨hvu, hvf⟩
            have hvge := (mem_filter.mp hvf).2
            exact (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨hvu.symm, Or.inr (Or.inr (Or.inl (by simp [hu, hvge])))⟩
      have hnm1 : mate ∉ clq := fun h => by
        have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hnm0 : w0 ∉ insert mate clq := by
        intro h; rcases mem_insert.mp h with he | h2
        · have := congrArg Fin.val he; dsimp [w0, mate] at this; omega
        · have := (mem_filter.mp (mem_erase.mp h2).2).2; dsimp [w0] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      have hcB : (Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a)).card = a - 1 := by
        have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a - 1)))) (p := fun v => v.val < a)
        rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
      have := Finset.card_le_card hsub
      have hclq_mem : u ∈ Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
      rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1,
          Finset.card_erase_of_mem hclq_mem, hcB] at this
      omega

lemma card_edges_graphPrismContract (a : ℕ) (ha : 2 ≤ a) :
    (graphPrismContract a).edgeFinset.card = a * a - 1 := by
  have hhand := (graphPrismContract a).sum_degrees_eq_twice_card_edges
  have hd0 : (graphPrismContract a).degree ⟨0, by omega⟩ = 2 * a - 2 := by
    rw [SimpleGraph.degree]
    have hs : (graphPrismContract a).neighborFinset ⟨0, by omega⟩ = Finset.univ.erase ⟨0, by omega⟩ := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun h => h.1.symm, fun h => ⟨h.symm, Or.inl rfl⟩⟩
    rw [hs, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hdo : ∀ u : Fin (2 * a - 1), u.val ≠ 0 → (graphPrismContract a).degree u = a := fun u h0 => by
    apply le_antisymm _ (degree_graphPrismContract_ge a ha u)
    rw [SimpleGraph.degree]
    by_cases hu : u.val < a
    · let mate : Fin (2 * a - 1) := ⟨u.val + a - 1, by omega⟩
      let clq := (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).erase u
      have hsub : (graphPrismContract a).neighborFinset u ⊆ insert mate clq := fun v hv => by
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨hne, h1 | h2 | h3 | h4 | h5⟩
        · exact absurd h1 h0
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, by omega⟩⟩)
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, by by_cases hv' : v.val < a <;> simp [hu, hv'] at h3 ⊢⟩⟩)
        · exact mem_insert.mpr (Or.inl (Fin.ext (by dsimp [mate]; omega)))
        · exact mem_insert_of_mem (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, by have := u.isLt; have := v.isLt; omega⟩⟩)
      have hnm : mate ∉ clq := fun h => by
        have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      have hclq_mem : u ∈ Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
      exact (Finset.card_le_card hsub).trans_eq (by
        rw [Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hclq_mem, hcA]; omega)
    · let mate : Fin (2 * a - 1) := ⟨u.val + 1 - a, by omega⟩
      let w0 : Fin (2 * a - 1) := ⟨0, by omega⟩
      let clq := (Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a)).erase u
      have hsub : (graphPrismContract a).neighborFinset u ⊆ insert w0 (insert mate clq) := fun v hv => by
        rcases (SimpleGraph.mem_neighborFinset _ _ _).mp hv with ⟨hne, h1 | h2 | h3 | h4 | h5⟩
        · exact absurd h1 h0
        · exact mem_insert.mpr (Or.inl (Fin.ext h2))
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne.symm, mem_filter.mpr ⟨mem_univ _, by by_cases hv' : v.val < a <;> simp [hu, hv'] at h3 ⊢⟩⟩))
        · have := v.isLt; omega
        · exact mem_insert_of_mem (mem_insert.mpr (Or.inl (Fin.ext (by dsimp [mate]; omega))))
      have hnm1 : mate ∉ clq := fun h => by
        have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
      have hnm0 : w0 ∉ insert mate clq := by
        intro h; rcases mem_insert.mp h with he | h2
        · have := congrArg Fin.val he; dsimp [w0, mate] at this; omega
        · have := (mem_filter.mp (mem_erase.mp h2).2).2; dsimp [w0] at this; omega
      have hcA : (Finset.univ.filter (fun v : Fin (2 * a - 1) => v.val < a)).card = a :=
        (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
          (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
      have hcB : (Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a)).card = a - 1 := by
        have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a - 1)))) (p := fun v => v.val < a)
        rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
      have hclq_mem : u ∈ Finset.univ.filter (fun v : Fin (2 * a - 1) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
      exact (Finset.card_le_card hsub).trans_eq (by
        rw [Finset.card_insert_of_notMem hnm0, Finset.card_insert_of_notMem hnm1,
            Finset.card_erase_of_mem hclq_mem, hcB]; omega)
  have hsum : ∑ u : Fin (2 * a - 1), (graphPrismContract a).degree u = (2 * a - 2) + (2 * a - 2) * a := by
    rw [← Finset.add_sum_erase _ _ (mem_univ (⟨0, by omega⟩ : Fin (2 * a - 1))), hd0]
    congr 1
    rw [Finset.sum_congr rfl fun u hu => hdo u (fun h => (mem_erase.mp hu).1 (Fin.ext h)),
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin,
        show 2 * a - 1 - 1 = 2 * a - 2 by omega]
  rw [hsum] at hhand
  zify [show 1 ≤ a * a by nlinarith, show 2 ≤ 2 * a by omega] at hhand ⊢
  nlinarith

/-- Any triangle-free edge `{u₀, v₀}` of `graphPrism a` (`a ≥ 3`) is a rung `{i, i + a}`,
so its contraction is isomorphic to `graphPrismContract a`. -/
private lemma hasRainbow_prismContract_of_contractEdge {n m t a : ℕ} (ha : 3 ≤ a)
    (c : BalancedColoring n m t) (u₀ v₀ : Fin (2 * a)) (hne : u₀ ≠ v₀)
    (hadj : (graphPrism a).Adj u₀ v₀)
    (htf : ∀ z : Fin (2 * a), ¬ ((graphPrism a).Adj u₀ z ∧ (graphPrism a).Adj v₀ z))
    (heq : 2 * a = (2 * a - 1) + 1)
    (hr : HasRainbow c (contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne_loc heq hne))) :
    HasRainbow c (graphPrismContract a) := by
  have hrung : u₀.val + a = v₀.val ∨ v₀.val + a = u₀.val := by
    rcases hadj.2 with hsame | h1 | h2
    · exfalso
      -- Both in the same clique of size a ≥ 3: pick a 3rd vertex z in that clique → triangle!
      have hcard_ex : ∃ z : Fin (2 * a), (z.val < a) = (u₀.val < a) ∧ z ≠ u₀ ∧ z ≠ v₀ := by
        let clq := Finset.univ.filter (fun z : Fin (2 * a) => (z.val < a) = (u₀.val < a))
        have hcc : clq.card = a := by
          by_cases hu : u₀.val < a
          · exact (Finset.card_bij (fun x hx => (⟨x.val, by have := (mem_filter.mp hx).2; rw [eq_iff_iff] at this; exact this.mpr hu⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by simp [i.isLt, hu]⟩, Fin.ext rfl⟩)).trans (by simp)
          · exact (Finset.card_bij (fun x hx => (⟨x.val - a, by have := (mem_filter.mp hx).2; have := x.isLt; simp at this; omega⟩ : Fin a))
              (fun _ _ => mem_univ _) (fun x1 hx1 x2 hx2 h => by
                have h1 := (mem_filter.mp hx1).2; have h2 := (mem_filter.mp hx2).2
                simp [hu] at h1 h2; have := congrArg Fin.val h; dsimp at this; exact Fin.ext (by omega))
              (fun i _ => ⟨⟨i.val + a, by have hi := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, by simp [hu]⟩, Fin.ext (by dsimp; omega)⟩)).trans (by simp)
        have hsub : ({u₀, v₀} : Finset _).card ≤ 2 := by
          by_cases h : u₀ = v₀ <;> simp [h]
        have hpos : 0 < (clq \ {u₀, v₀}).card := by
          have := Finset.card_sdiff_add_card_eq_card (s := ({u₀, v₀} : Finset _)) (t := clq)
          have hsin : ({u₀, v₀} : Finset _) ⊆ clq := by
            intro x hx; rcases mem_insert.mp hx with rfl | hx'
            · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
            · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
          have := hsin |> fun hs => Finset.card_sdiff_add_card_eq_card hs
          omega
        rcases Finset.card_pos.mp hpos with ⟨z, hz⟩
        rcases mem_sdiff.mp hz with ⟨hzC, hzn⟩
        simp only [mem_insert, mem_singleton, not_or] at hzn
        exact ⟨z, (mem_filter.mp hzC).2, hzn.1, hzn.2⟩
      rcases hcard_ex with ⟨z, hzsame, hzu, hzv⟩
      exact htf z ⟨⟨hzu.symm, Or.inl hzsame.symm⟩, ⟨hzv.symm, Or.inl (hsame.symm.trans hzsame.symm)⟩⟩
    · exact Or.inl h1
    · exact Or.inr h2
  -- Build isomorphism from graphPrismContract a to contractEdge (heq ▸ graphPrism a) (heq ▸ u₀) (heq ▸ v₀)
  let baseIdx : ℕ := if u₀.val < a then u₀.val else v₀.val
  have hbase_lt : baseIdx < a := by
    dsimp [baseIdx]; split_ifs with h
    · exact h
    · rcases hrung with h1 | h2 <;> omega
  let u1 : Fin (2 * a) := ⟨baseIdx, by omega⟩
  let v1 : Fin (2 * a) := ⟨baseIdx + a, by omega⟩
  have hpair : s(u₀, v₀) = s(u1, v1) := by
    apply Sym2.eq_iff.mpr
    dsimp [baseIdx, u1, v1]
    split_ifs with h
    · left; rcases hrung with h1 | h2
      · exact ⟨Fin.ext rfl, Fin.ext h1.symm⟩
      · omega
    · right; rcases hrung with h1 | h2
      · omega
      · exact ⟨Fin.ext h2.symm, Fin.ext rfl⟩
  -- Permute clique index 0 ↔ baseIdx inside graphPrism a (automorphism preserving rungs)
  let swapIdx : Equiv.Perm (Fin a) := Equiv.swap ⟨0, by omega⟩ ⟨baseIdx, hbase_lt⟩
  let σ : Fin (2 * a) ≃ Fin (2 * a) :=
    { toFun := fun x => if hx : x.val < a then ⟨(swapIdx ⟨x.val, hx⟩).val, by omega⟩
                       else ⟨(swapIdx ⟨x.val - a, by omega⟩).val + a, by omega⟩
      invFun := fun x => if hx : x.val < a then ⟨(swapIdx ⟨x.val, hx⟩).val, by omega⟩
                         else ⟨(swapIdx ⟨x.val - a, by omega⟩).val + a, by omega⟩
      left_inv := fun x => by
        by_cases hx : x.val < a
        · simp only [dif_pos hx, (swapIdx ⟨x.val, hx⟩).isLt, ↓reduceDIte]
          apply Fin.ext; dsimp [swapIdx]; simp
        · have hge : ¬ (swapIdx ⟨x.val - a, by omega⟩).val + a < a := by omega
          simp only [dif_neg hx, dif_neg hge]
          apply Fin.ext; dsimp [swapIdx]; simp; omega
      right_inv := fun x => by
        by_cases hx : x.val < a
        · simp only [dif_pos hx, (swapIdx ⟨x.val, hx⟩).isLt, ↓reduceDIte]
          apply Fin.ext; dsimp [swapIdx]; simp
        · have hge : ¬ (swapIdx ⟨x.val - a, by omega⟩).val + a < a := by omega
          simp only [dif_neg hx, dif_neg hge]
          apply Fin.ext; dsimp [swapIdx]; simp; omega }
  have hσ_adj : ∀ x y : Fin (2 * a), (graphPrism a).Adj x y ↔ (graphPrism a).Adj (σ x) (σ y) := by
    intro x y; constructor
    · rintro ⟨hxy, hcond⟩; refine ⟨σ.injective.ne hxy, ?_⟩
      by_cases hx : x.val < a <;> by_cases hy : y.val < a
      · left; simp [σ, hx, hy, (swapIdx ⟨x.val, hx⟩).isLt, (swapIdx ⟨y.val, hy⟩).isLt]
      · rcases hcond with h1 | h2 | h3
        · simp [hx, hy] at h1
        · right; left; simp only [σ, Equiv.coe_fn_mk, dif_pos hx, dif_neg hy]
          have : (⟨y.val - a, by omega⟩ : Fin a) = ⟨x.val, hx⟩ := Fin.ext (by dsimp; omega)
          rw [this]
        · omega
      · rcases hcond with h1 | h2 | h3
        · simp [hx, hy] at h1
        · omega
        · right; right; simp only [σ, Equiv.coe_fn_mk, dif_neg hx, dif_pos hy]
          have : (⟨x.val - a, by omega⟩ : Fin a) = ⟨y.val, hy⟩ := Fin.ext (by dsimp; omega)
          rw [this]
      · left; simp [σ, hx, hy]
    · rintro ⟨hxy, hcond⟩; refine ⟨fun e => hxy (congrArg σ e), ?_⟩
      by_cases hx : x.val < a <;> by_cases hy : y.val < a
      · left; simp [hx, hy]
      · rcases hcond with h1 | h2 | h3
        · simp only [σ, Equiv.coe_fn_mk, dif_pos hx, dif_neg hy] at h1
          have hlt := (swapIdx ⟨x.val, hx⟩).isLt
          have hge : ¬ (swapIdx ⟨y.val - a, by omega⟩).val + a < a := by omega
          simp [hlt, hge] at h1
        · right; left; simp only [σ, Equiv.coe_fn_mk, dif_pos hx, dif_neg hy] at h2
          have he : swapIdx ⟨x.val, hx⟩ = swapIdx ⟨y.val - a, by omega⟩ := Fin.ext (by omega)
          have := congrArg Fin.val (swapIdx.injective he); dsimp at this; omega
        · simp only [σ, Equiv.coe_fn_mk, dif_pos hx, dif_neg hy] at h3; have := (swapIdx ⟨x.val, hx⟩).isLt; omega
      · rcases hcond with h1 | h2 | h3
        · simp only [σ, Equiv.coe_fn_mk, dif_neg hx, dif_pos hy] at h1
          have hlt := (swapIdx ⟨y.val, hy⟩).isLt
          have hge : ¬ (swapIdx ⟨x.val - a, by omega⟩).val + a < a := by omega
          simp [hlt, hge] at h1
        · simp only [σ, Equiv.coe_fn_mk, dif_neg hx, dif_pos hy] at h2; have := (swapIdx ⟨y.val, hy⟩).isLt; omega
        · right; right; simp only [σ, Equiv.coe_fn_mk, dif_neg hx, dif_pos hy] at h3
          have he : swapIdx ⟨x.val - a, by omega⟩ = swapIdx ⟨y.val, hy⟩ := Fin.ext (by change (swapIdx ⟨x.val - a, by omega⟩).val = _; omega)
          have := congrArg Fin.val (swapIdx.injective he); dsimp at this; omega
      · left; simp [hx, hy]
  -- Map `x : Fin (2 * a - 1)` to `(σ ((⟨a, by omega⟩ : Fin (2 * a)).succAbove ⟨x.val, by omega⟩))`
  let vA : Fin (2 * a) := ⟨a, by omega⟩
  have hσ0 : σ ⟨0, by omega⟩ = u1 := by
    simp only [σ, Equiv.coe_fn_mk, show (0 : ℕ) < a by omega, ↓reduceDIte, swapIdx, Equiv.swap_apply_left, u1]
  have hσa : σ vA = v1 := by
    simp only [σ, Equiv.coe_fn_mk, vA, show ¬ a < a by omega, ↓reduceDIte, Nat.sub_self, swapIdx, Equiv.swap_apply_left, v1]
  -- Use `heq` to cast `graphPrism a` and lift rainbow embedding
  have hgen : ∀ (n : ℕ) (hn : 2 * a = n + 1) (w1 w2 : Fin (2 * a)) (hw : w1 ≠ w2),
      s(w1, w2) = s(u₀, v₀) →
      HasRainbow c (contractEdge (hn ▸ graphPrism a) (hn ▸ w1) (hn ▸ w2) (castFin_ne_loc hn hw)) →
      HasRainbow c (graphPrismContract a) := by
    intro n hn w1 w2 hw hs hrc
    have hsw : HasRainbow c (contractEdge (hn ▸ graphPrism a) (hn ▸ u1) (hn ▸ v1) (castFin_ne_loc hn (by
        intro e; have := congrArg Fin.val e; dsimp [u1, v1] at this; omega))) := by
      rcases Sym2.eq_iff.mp (hs.trans hpair) with ⟨a1, b1⟩ | ⟨a1, b1⟩
      · subst a1; subst b1; exact hrc
      · subst a1; subst b1
        have hswap_gen : ∀ (k : ℕ) (G : SimpleGraph (Fin (k + 1))) (x y : Fin (k + 1)) (hxy : x ≠ y),
            HasRainbow c (contractEdge G x y hxy) → HasRainbow c (contractEdge G y x hxy.symm) := by
          intro k G x y hxy ⟨f, hrf⟩
          let eFun : Fin k → Fin k := fun z =>
            if hz : x.succAbove z = y then Classical.choose (Fin.exists_succAbove_eq hxy)
            else Classical.choose (Fin.exists_succAbove_eq hz)
          have he_map : ∀ z, y.succAbove (eFun z) = if x.succAbove z = y then x else x.succAbove z := fun z => by
            dsimp [eFun]; split_ifs with hz
            · exact Classical.choose_spec (Fin.exists_succAbove_eq hxy)
            · exact Classical.choose_spec (Fin.exists_succAbove_eq hz)
          have he_inj : Function.Injective eFun := fun z1 z2 h => by
            have := congrArg y.succAbove h
            rw [he_map z1, he_map z2] at this
            by_cases h1 : x.succAbove z1 = y <;> by_cases h2 : x.succAbove z2 = y
            · exact Fin.succAbove_right_injective (h1.trans h2.symm)
            · rw [if_pos h1, if_neg h2] at this; exact absurd this.symm (Fin.succAbove_ne x z2)
            · rw [if_neg h1, if_pos h2] at this; exact absurd this (Fin.succAbove_ne x z1)
            · rw [if_neg h1, if_neg h2] at this; exact Fin.succAbove_right_injective this
          let e : Fin k ≃ Fin k := Equiv.ofBijective eFun ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨he_inj, rfl⟩)
          refine ⟨e.toEmbedding.trans f, fun z1 z2 w1 w2 h1 h2 hc => ?_⟩
          have hto : ∀ z1 z2, (contractEdge G y x hxy.symm).Adj z1 z2 → (contractEdge G x y hxy).Adj (e z1) (e z2) := by
            intro z1 z2 ⟨hnz, h⟩; refine ⟨e.injective.ne hnz, ?_⟩
            change ((y.succAbove (eFun z1) = x ∧ _) ∨ (y.succAbove (eFun z2) = x ∧ _) ∨ (y.succAbove (eFun z1) ≠ x ∧ y.succAbove (eFun z2) ≠ x ∧ _))
            rw [he_map z1, he_map z2]
            by_cases h1' : x.succAbove z1 = y <;> by_cases h2' : x.succAbove z2 = y
            · exact absurd (Fin.succAbove_right_injective (h1'.trans h2'.symm)) hnz
            · rw [if_pos h1', if_neg h2']; left; refine ⟨rfl, ?_⟩
              rcases h with ⟨_, b⟩ | ⟨a, _⟩ | ⟨a, _, _⟩
              · change G.Adj x (y.succAbove (eFun z2)) ∨ G.Adj y (y.succAbove (eFun z2))
                rw [he_map z2, if_neg h2']; exact b.symm
              · exact absurd a h2'
              · exact absurd h1' a
            · rw [if_neg h1', if_pos h2']; right; left; refine ⟨rfl, ?_⟩
              rcases h with ⟨a, _⟩ | ⟨_, b⟩ | ⟨_, b, _⟩
              · exact absurd a h1'
              · change G.Adj x (y.succAbove (eFun z1)) ∨ G.Adj y (y.succAbove (eFun z1))
                rw [he_map z1, if_neg h1']; exact b.symm
              · exact absurd h2' b
            · rw [if_neg h1', if_neg h2']; right; right
              rcases h with ⟨a, _⟩ | ⟨a, _⟩ | ⟨_, _, c⟩
              · exact absurd a h1'
              · exact absurd a h2'
              · refine ⟨Fin.succAbove_ne x z1, Fin.succAbove_ne x z2, ?_⟩
                change G.Adj (y.succAbove (eFun z1)) (y.succAbove (eFun z2))
                rw [he_map z1, he_map z2, if_neg h1', if_neg h2']; exact c
          have hs' := hrf (hto z1 z2 h1) (hto w1 w2 h2) hc
          rcases Sym2.eq_iff.mp hs' with ⟨p, q⟩ | ⟨p, q⟩
          · exact Sym2.eq_iff.mpr (Or.inl ⟨e.injective p, e.injective q⟩)
          · exact Sym2.eq_iff.mpr (Or.inr ⟨e.injective p, e.injective q⟩)
        exact hswap_gen n (hn ▸ graphPrism a) (hn ▸ v1) (hn ▸ u1) _ hrc
    -- Now prove graphPrismContract a ≅ contractEdge (hn ▸ graphPrism a) (hn ▸ u1) (hn ▸ v1)
    let vA' : Fin (n + 1) := hn ▸ vA
    let liftSA (x : Fin (2 * a - 1)) : Fin (2 * a) := hn.symm ▸ (vA'.succAbove ⟨x.val, by omega⟩)
    have hlift_ne : ∀ x : Fin (2 * a - 1), liftSA x ≠ vA := fun x h => by
      have h1 : (hn ▸ liftSA x) = hn ▸ vA := congrArg (fun z : Fin (2 * a) => hn ▸ z) h
      have hv : vA'.succAbove ⟨x.val, by omega⟩ = vA' := by
        apply Fin.ext; have := congrArg Fin.val h1
        simpa only [liftSA, vA', val_castFin_loc] using this
      exact Fin.succAbove_ne vA' ⟨x.val, by omega⟩ hv
    let toF : Fin (2 * a - 1) → Fin n := fun x =>
      let y := σ (liftSA x)
      have hy : y ≠ v1 := fun h => hlift_ne x (σ.injective (h.trans hσa.symm))
      Classical.choose (Fin.exists_succAbove_eq (castFin_ne_loc hn hy))
    have hto_spec : ∀ x : Fin (2 * a - 1), (hn ▸ v1).succAbove (toF x) = hn ▸ σ (liftSA x) :=
      fun x => Classical.choose_spec (Fin.exists_succAbove_eq
        (castFin_ne_loc hn (fun h => hlift_ne x (σ.injective (h.trans hσa.symm)))))
    have hto_inj : Function.Injective toF := fun x1 x2 h => by
      have := congrArg (hn ▸ v1).succAbove h
      rw [hto_spec, hto_spec] at this
      have hval := congrArg Fin.val this
      rw [val_castFin_loc, val_castFin_loc] at hval
      have h1 := σ.injective (Fin.ext hval)
      have h1' : vA'.succAbove ⟨x1.val, by omega⟩ = vA'.succAbove ⟨x2.val, by omega⟩ := by
        apply Fin.ext; have := congrArg Fin.val h1
        simpa only [liftSA, val_castFin_loc] using this
      have h2 := Fin.succAbove_right_injective h1'
      exact Fin.ext (by simpa using congrArg Fin.val h2)
    have hval_sa : ∀ x : Fin (2 * a - 1), (liftSA x).val = if x.val < a then x.val else x.val + 1 := fun x => by
      have h1 : (liftSA x).val = (vA'.succAbove ⟨x.val, by omega⟩).val := val_castFin_loc _ _
      have hvA' : vA'.val = a := val_castFin_loc hn vA
      rw [h1]
      by_cases hx : x.val < a
      · rw [if_pos hx, Fin.succAbove_of_castSucc_lt vA' ⟨x.val, by omega⟩ (by show x.val < vA'.val; omega)]
        rfl
      · rw [if_neg hx, Fin.succAbove_of_le_castSucc vA' ⟨x.val, by omega⟩ (by show vA'.val ≤ x.val; omega)]
        rfl
    have h_u_eq : ∀ x : Fin (2 * a - 1), ((hn ▸ v1).succAbove (toF x) = hn ▸ u1) ↔ x.val = 0 := fun x => by
      rw [hto_spec]
      constructor
      · intro h
        have hv : (σ (liftSA x)).val = u1.val := by
          have := congrArg Fin.val h; rwa [val_castFin_loc, val_castFin_loc] at this
        have h0 := σ.injective ((Fin.ext hv).trans hσ0.symm)
        have h0v : (liftSA x).val = 0 := congrArg Fin.val h0
        rw [hval_sa x] at h0v; (split_ifs at h0v; omega)
      · intro h0
        have h0e : liftSA x = ⟨0, by omega⟩ := Fin.ext (by rw [hval_sa x, if_pos (by omega)]; exact h0)
        rw [h0e, hσ0]
    have h_adj_map : ∀ x y : Fin (2 * a - 1),
        (graphPrismContract a).Adj x y →
        (contractEdge (hn ▸ graphPrism a) (hn ▸ u1) (hn ▸ v1)
          (castFin_ne_loc hn (by intro h; have := congrArg Fin.val h; dsimp [u1, v1] at this; omega))).Adj (toF x) (toF y) := by
      intro x y ⟨hxy, hcond⟩
      refine ⟨hto_inj.ne hxy, ?_⟩
      have hcast_adj : ∀ p q : Fin (2 * a), (graphPrism a).Adj p q ↔ (hn ▸ graphPrism a).Adj (hn ▸ p) (hn ▸ q) := by
        have hgen : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (G : SimpleGraph (Fin k₁)) (p q : Fin k₁),
            G.Adj p q ↔ (hk ▸ G).Adj (hk ▸ p) (hk ▸ q) := by
          rintro k₁ _ rfl G p q; rfl
        exact hgen (2 * a) (n + 1) hn (graphPrism a)
      have h0_adj : ∀ z : Fin (2 * a - 1), z.val ≠ 0 →
          (graphPrism a).Adj u1 (σ (liftSA z)) ∨ (graphPrism a).Adj v1 (σ (liftSA z)) := fun z hz => by
        rw [← hσ0, ← hσa, ← hσ_adj, ← hσ_adj]
        have hzv := hval_sa z
        by_cases hlt : z.val < a
        · left; refine ⟨fun e => hz (by have := congrArg Fin.val e; dsimp at this; rw [hzv, if_pos hlt] at this; exact this.symm),
            Or.inl (by show (0 < a) = ((liftSA z).val < a); rw [hzv, if_pos hlt]; simp [hlt, show 0 < a by omega])⟩
        · right; refine ⟨fun e => by have := congrArg Fin.val e; dsimp [vA] at this; rw [hzv, if_neg hlt] at this; omega,
            Or.inl (by show (a < a) = ((liftSA z).val < a); rw [hzv, if_neg hlt]; simp; omega)⟩
      by_cases hx0 : x.val = 0
      · left; refine ⟨(h_u_eq x).mpr hx0, ?_⟩
        rw [hto_spec y]
        rcases h0_adj y (fun hy0 => hxy (Fin.ext (hx0.trans hy0.symm))) with h1 | h2
        · left; exact (hcast_adj _ _).mp h1
        · right; exact (hcast_adj _ _).mp h2
      · by_cases hy0 : y.val = 0
        · right; left; refine ⟨(h_u_eq y).mpr hy0, ?_⟩
          rw [hto_spec x]
          rcases h0_adj x hx0 with h1 | h2
          · left; exact (hcast_adj _ _).mp h1
          · right; exact (hcast_adj _ _).mp h2
        · right; right; refine ⟨mt (h_u_eq x).mp hx0, mt (h_u_eq y).mp hy0, ?_⟩
          rw [hto_spec x, hto_spec y]; apply (hcast_adj _ _).mp; rw [← hσ_adj]
          refine ⟨fun e => hxy (by have := congrArg Fin.val e; rw [hval_sa x, hval_sa y] at this; split_ifs at this <;> exact Fin.ext (by omega)), ?_⟩
          rcases hcond with h | h | h | h | h
          · exact absurd h hx0
          · exact absurd h hy0
          · left; rw [hval_sa x, hval_sa y]; by_cases hx : x.val < a <;> by_cases hy : y.val < a <;> (simp [hx, hy] at h ⊢; try omega)
          · right; left; rw [hval_sa x, hval_sa y]; by_cases hx : x.val < a <;> by_cases hy : y.val < a <;> simp [hx, hy] <;> omega
          · right; right; rw [hval_sa x, hval_sa y]; by_cases hx : x.val < a <;> by_cases hy : y.val < a <;> simp [hx, hy] <;> omega
    rcases hsw with ⟨f, hrf⟩
    refine ⟨⟨f ∘ toF, f.injective.comp hto_inj⟩, fun x1 y1 x2 y2 h1 h2 hc => ?_⟩
    have hs' := hrf (h_adj_map x1 y1 h1) (h_adj_map x2 y2 h2) hc
    rcases Sym2.eq_iff.mp hs' with ⟨p, q⟩ | ⟨p, q⟩
    · exact Sym2.eq_iff.mpr (Or.inl ⟨hto_inj p, hto_inj q⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨hto_inj p, hto_inj q⟩)
  exact hgen (2 * a - 1) heq u₀ v₀ hne rfl hr

/-- Two graphs `G₁, G₂` embed simultaneously as rainbow copies with **disjoint edge-color sets** in `c`. -/
def HasRainbowDisjointPair {n m t v₁ v₂ : ℕ} (c : BalancedColoring n m t)
    (G₁ : SimpleGraph (Fin v₁)) (G₂ : SimpleGraph (Fin v₂)) : Prop :=
  ∃ (f₁ : Fin v₁ ↪ Fin n) (f₂ : Fin v₂ ↪ Fin n),
    (∀ ⦃u₁ v₁' u₂ v₂' : Fin v₁⦄, G₁.Adj u₁ v₁' → G₁.Adj u₂ v₂' →
      c.color (f₁ u₁) (f₁ v₁') = c.color (f₁ u₂) (f₁ v₂') → s(u₁, v₁') = s(u₂, v₂')) ∧
    (∀ ⦃u₁ v₁' u₂ v₂' : Fin v₂⦄, G₂.Adj u₁ v₁' → G₂.Adj u₂ v₂' →
      c.color (f₂ u₁) (f₂ v₁') = c.color (f₂ u₂) (f₂ v₂') → s(u₁, v₁') = s(u₂, v₂')) ∧
    (∀ ⦃u₁ v₁' : Fin v₁⦄ ⦃u₂ v₂' : Fin v₂⦄, G₁.Adj u₁ v₁' → G₂.Adj u₂ v₂' →
      c.color (f₁ u₁) (f₁ v₁') ≠ c.color (f₂ u₂) (f₂ v₂'))

/-- Helper: `c₀.lexPow k` on `n₀ ^ (k + 1)` vertices. -/
def lexPowOrd (n₀ : ℕ) : ℕ → ℕ
  | 0 => n₀
  | k + 1 => n₀ * lexPowOrd n₀ k

def lexPowDeg (n₀ t₀ : ℕ) : ℕ → ℕ
  | 0 => t₀
  | k + 1 => lexPowOrd n₀ k * t₀ + lexPowDeg n₀ t₀ k

lemma lexPowOrd_pos {n₀ : ℕ} (hn₀ : 0 < n₀) : ∀ k : ℕ, 0 < lexPowOrd n₀ k
  | 0 => hn₀
  | k + 1 => Nat.mul_pos hn₀ (lexPowOrd_pos hn₀ k)

def lexPowC {n₀ m t₀ : ℕ} (hn₀ : 0 < n₀) (c₀ : BalancedColoring n₀ m t₀) :
    (k : ℕ) → BalancedColoring (lexPowOrd n₀ k) m (lexPowDeg n₀ t₀ k)
  | 0 => c₀
  | k + 1 => c₀.lexProd (lexPowC hn₀ c₀ k) hn₀ (lexPowOrd_pos hn₀ k)

/-- Any rainbow clique `K_q` inside `lexPowC hn₀ c₀ k` lifts to a rainbow `K_q` in `c₀`
preserving the **exact set of edge colors**! -/
private lemma rainbow_clique_in_lexPow_same_colors {n₀ m t₀ q : ℕ} (hn₀ : 0 < n₀)
    (c₀ : BalancedColoring n₀ m t₀) (k : ℕ)
    (S : Finset (Fin m))
    (f : Fin q ↪ Fin (lexPowOrd n₀ k))
    (hf : ∀ ⦃u₁ v₁ u₂ v₂ : Fin q⦄, u₁ ≠ v₁ → u₂ ≠ v₂ →
      (lexPowC hn₀ c₀ k).color (f u₁) (f v₁) = (lexPowC hn₀ c₀ k).color (f u₂) (f v₂) → s(u₁, v₁) = s(u₂, v₂))
    (hS : ∀ ⦃u v : Fin q⦄, u ≠ v → (lexPowC hn₀ c₀ k).color (f u) (f v) ∈ S) :
    ∃ g : Fin q ↪ Fin n₀,
      (∀ ⦃u₁ v₁ u₂ v₂ : Fin q⦄, u₁ ≠ v₁ → u₂ ≠ v₂ →
        c₀.color (g u₁) (g v₁) = c₀.color (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) ∧
      (∀ ⦃u v : Fin q⦄, u ≠ v → c₀.color (g u) (g v) ∈ S) := by
  induction k with
  | zero => exact ⟨f, hf, hS⟩
  | succ k ih =>
    let n₂ := lexPowOrd n₀ k
    have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k
    let proj₁ (i : Fin q) : Fin n₀ := ⟨(f i).val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₀ n₂ ▸ (f i).isLt)⟩
    let proj₂ (i : Fin q) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
    by_cases hinj : Function.Injective proj₁
    · refine ⟨⟨proj₁, hinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => ?_, fun u v h => ?_⟩
      · exact hf h1 h2 (by
          change (if proj₁ u₁ = proj₁ v₁ then _ else c₀.color (proj₁ u₁) (proj₁ v₁)) =
                 (if proj₁ u₂ = proj₁ v₂ then _ else c₀.color (proj₁ u₂) (proj₁ v₂))
          rw [if_neg (hinj.ne h1), if_neg (hinj.ne h2)]; exact hc)
      · have := hS h
        change (if proj₁ u = proj₁ v then _ else c₀.color (proj₁ u) (proj₁ v)) ∈ S at this
        rwa [if_neg (hinj.ne h)] at this
    · unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
      have hall : ∀ z : Fin q, proj₁ z = proj₁ i₁ := fun z => by
        by_contra hne
        have h1 : z ≠ i₁ := fun e => hne (e ▸ rfl)
        have h2 : z ≠ i₂ := fun e => hne (by rw [e, hsame])
        have hs := hf h1 h2 (by
          change (if proj₁ z = proj₁ i₁ then _ else c₀.color (proj₁ z) (proj₁ i₁)) =
                 (if proj₁ z = proj₁ i₂ then _ else c₀.color (proj₁ z) (proj₁ i₂))
          rw [if_neg hne, if_neg (by rw [← hsame]; exact hne), hsame])
        rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩
        · exact hi12 e
        · exact h2 e
      have hinj2 : Function.Injective proj₂ := fun x y hxy => by
        apply f.injective; apply Fin.ext
        have hd : (f x).val / n₂ = (f y).val / n₂ := congrArg Fin.val ((hall x).trans (hall y).symm)
        have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
        have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
        rw [hd, hm] at h1; omega
      exact ih ⟨proj₂, hinj2⟩
        (fun u₁ v₁ u₂ v₂ h1 h2 hc => hf h1 h2 (by
          change (if proj₁ u₁ = proj₁ v₁ then (lexPowC hn₀ c₀ k).color (proj₂ u₁) (proj₂ v₁) else _) =
                 (if proj₁ u₂ = proj₁ v₂ then (lexPowC hn₀ c₀ k).color (proj₂ u₂) (proj₂ v₂) else _)
          rw [if_pos ((hall u₁).trans (hall v₁).symm), if_pos ((hall u₂).trans (hall v₂).symm)]; exact hc))
        (fun u v h => by
          have := hS h
          change (if proj₁ u = proj₁ v then (lexPowC hn₀ c₀ k).color (proj₂ u) (proj₂ v) else _) ∈ S at this
          rwa [if_pos ((hall u).trans (hall v).symm)] at this)

private lemma degree_graphPrism_loc (a : ℕ) (u : Fin (2 * a)) : (graphPrism a).degree u = a := by
  rw [SimpleGraph.degree]
  by_cases hu : u.val < a
  · let mate : Fin (2 * a) := ⟨u.val + a, by omega⟩
    let clq := (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).erase u
    have hset : (graphPrism a).neighborFinset u = insert mate clq := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ, clq]
      dsimp only [graphPrism]
      constructor
      · intro h; rcases h with ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · left; exact Fin.ext (by dsimp [mate]; omega)
        · omega
      · intro h; rcases h with rfl | ⟨hvu, hv⟩
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inl rfl)⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ clq := fun h => by have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
      (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
    have hum : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hum, hcA]; omega
  · let mate : Fin (2 * a) := ⟨u.val - a, by have := u.isLt; omega⟩
    let clq := (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).erase u
    have hset : (graphPrism a).neighborFinset u = insert mate clq := by
      ext v; simp only [SimpleGraph.mem_neighborFinset, mem_insert, mem_erase, mem_filter, mem_univ, clq]
      dsimp only [graphPrism]
      constructor
      · intro h; rcases h with ⟨hne, h1 | h2 | h3⟩
        · right; exact ⟨hne.symm, by by_cases hv : v.val < a <;> simp [hu, hv] at h1 ⊢⟩
        · have := v.isLt; omega
        · left; exact Fin.ext (by dsimp [mate]; omega)
      · intro h; rcases h with rfl | ⟨hvu, hv⟩
        · exact ⟨fun e => by have := congrArg Fin.val e; dsimp [mate] at this; omega, Or.inr (Or.inr (by dsimp [mate]; omega))⟩
        · exact ⟨hvu.symm, Or.inl (by simp [hu, hv])⟩
    have hnm : mate ∉ clq := fun h => by have := (mem_filter.mp (mem_erase.mp h).2).2; dsimp [mate] at this; omega
    have hcA : (Finset.univ.filter (fun v : Fin (2 * a) => v.val < a)).card = a :=
      (Finset.card_bij (fun x hx => (⟨x.val, (mem_filter.mp hx).2⟩ : Fin a))
        (fun _ _ => mem_univ _) (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by have := i.isLt; omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, Fin.ext rfl⟩)).trans (by simp)
    have hcB : (Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a)).card = a := by
      have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * a)))) (p := fun v => v.val < a)
      rw [hcA, Finset.card_univ, Fintype.card_fin] at hp; omega
    have hum : u ∈ Finset.univ.filter (fun v : Fin (2 * a) => ¬ v.val < a) := mem_filter.mpr ⟨mem_univ _, hu⟩
    rw [hset, Finset.card_insert_of_notMem hnm, Finset.card_erase_of_mem hum, hcB]; omega

/-- **Coupled Prism Lexicographic Amplification (`K_a □ K_2`, `a ≥ 3`)**:
If `c₀` forbids `graphPrism a`, `graphPrismContract a`, AND color-disjoint `(K_{a+1}, K_a)`,
then `c₀` cannot satisfy `HasBalancedRainbowProperty (graphPrism a)`! -/
private theorem noRainbow_prism_lexPow_coupled {n₀ m t₀ a : ℕ} (ha : 3 ≤ a) (hn₀ : 0 < n₀)
    (c₀ : BalancedColoring n₀ m t₀)
    (hnoH : ¬ HasRainbow c₀ (graphPrism a))
    (hnoC : ¬ HasRainbow c₀ (graphPrismContract a))
    (hnoPair : ¬ HasRainbowDisjointPair c₀ (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin a))) :
    ∀ k : ℕ, ¬ HasRainbow (lexPowC hn₀ c₀ k) (graphPrism a) := by
  intro k; induction k with
  | zero => exact hnoH
  | succ k ih =>
    rintro ⟨f, hrain⟩
    let H := graphPrism a
    let n₂ := lexPowOrd n₀ k
    have hn₂ : 0 < n₂ := lexPowOrd_pos hn₀ k
    let c₂ := lexPowC hn₀ c₀ k
    let proj₁ (i : Fin (2 * a)) : Fin n₀ := ⟨(f i).val / n₂, Nat.div_lt_of_lt_mul (mul_comm n₀ n₂ ▸ (f i).isLt)⟩
    let proj₂ (i : Fin (2 * a)) : Fin n₂ := ⟨(f i).val % n₂, Nat.mod_lt (f i).val hn₂⟩
    have hcross_le1 : ∀ u₁ v₁ u₂ v₂ : Fin (2 * a), H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        proj₁ u₁ = proj₁ u₂ → proj₁ v₁ = proj₁ v₂ → proj₁ u₁ ≠ proj₁ v₁ → s(u₁, v₁) = s(u₂, v₂) :=
      fun u₁ v₁ u₂ v₂ h1 h2 hq1 hq2 hne => by
        apply hrain h1 h2
        change (if proj₁ u₁ = proj₁ v₁ then _ else c₀.color (proj₁ u₁) (proj₁ v₁)) =
               (if proj₁ u₂ = proj₁ v₂ then _ else c₀.color (proj₁ u₂) (proj₁ v₂))
        rw [if_neg hne, if_neg (by rw [← hq1, ← hq2]; exact hne), hq1, hq2]
    by_cases hinj : Function.Injective proj₁
    · exact hnoH ⟨⟨proj₁, hinj⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain h1 h2 (by
        change (if proj₁ u₁ = proj₁ v₁ then _ else c₀.color (proj₁ u₁) (proj₁ v₁)) =
               (if proj₁ u₂ = proj₁ v₂ then _ else c₀.color (proj₁ u₂) (proj₁ v₂))
        rw [if_neg (hinj.ne (H.ne_of_adj h1)), if_neg (hinj.ne (H.ne_of_adj h2))]; exact hc)⟩
    · unfold Function.Injective at hinj; push Not at hinj
      rcases hinj with ⟨i₁, i₂, hsame, hi12⟩
      let fiber (q : Fin n₀) : Finset (Fin (2 * a)) := Finset.univ.filter (fun x => proj₁ x = q)
      let q₀ : Fin n₀ := proj₁ i₁
      let F : Finset (Fin (2 * a)) := fiber q₀
      have hF_ge2 : 2 ≤ F.card := by
        have hsub : ({i₁, i₂} : Finset _) ⊆ F := fun x hx => by
          rcases mem_insert.mp hx with rfl | hx'
          · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
          · rw [mem_singleton.mp hx']; exact mem_filter.mpr ⟨mem_univ _, hsame.symm⟩
        exact (show ({i₁, i₂} : Finset _).card = 2 by simp [hi12]).symm.trans_le (Finset.card_le_card hsub)
      by_cases hAll : F = Finset.univ
      · have hall : ∀ x : Fin (2 * a), proj₁ x = q₀ := fun x =>
          (mem_filter.mp (show x ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hAll]; exact mem_univ x)).2
        have hinj2 : Function.Injective proj₂ := fun x y hxy => by
          apply f.injective; apply Fin.ext
          have hd : (f x).val / n₂ = (f y).val / n₂ := congrArg Fin.val ((hall x).trans (hall y).symm)
          have hm : (f x).val % n₂ = (f y).val % n₂ := congrArg Fin.val hxy
          have h1 := Nat.div_add_mod (f x).val n₂; have h2 := Nat.div_add_mod (f y).val n₂
          rw [hd, hm] at h1; omega
        exact ih ⟨⟨proj₂, hinj2⟩, fun u₁ v₁ u₂ v₂ h1 h2 hc => hrain h1 h2 (by
          change (if proj₁ u₁ = proj₁ v₁ then c₂.color (proj₂ u₁) (proj₂ v₁) else _) =
                 (if proj₁ u₂ = proj₁ v₂ then c₂.color (proj₂ u₂) (proj₂ v₂) else _)
          rw [if_pos ((hall u₁).trans (hall v₁).symm), if_pos ((hall u₂).trans (hall v₂).symm)]; exact hc)⟩
      · have hdeg : ∀ u : Fin (2 * a), a ≤ H.degree u := fun u => le_of_eq (degree_graphPrism_loc a u).symm
        have hG_closed : ∀ (q : Fin n₀) (w : Fin (2 * a)), w ∉ fiber q →
            ((fiber q).filter (H.Adj w)).card ≤ 1 := fun q w hw => by
          by_contra hgt; push Not at hgt
          rcases Finset.one_lt_card.mp hgt with ⟨u1, h1, u2, h2, hu12⟩
          rcases mem_filter.mp h1 with ⟨hu1F, ha1⟩; rcases mem_filter.mp h2 with ⟨hu2F, ha2⟩
          have hpw : proj₁ w ≠ q := fun e => hw (mem_filter.mpr ⟨mem_univ _, e⟩)
          have hs := hcross_le1 w u1 w u2 ha1 ha2 rfl ((mem_filter.mp hu1F).2.trans (mem_filter.mp hu2F).2.symm)
            (by rw [(mem_filter.mp hu1F).2]; exact hpw)
          rcases Sym2.eq_iff.mp hs with ⟨_, e⟩ | ⟨e, _⟩ <;> [exact hu12 e; exact H.ne_of_adj ha2 e]
        have hne_any_univ : ∀ q : Fin n₀, fiber q ≠ Finset.univ := fun q hq => by
          have hqeq : q = q₀ := by
            have := (mem_filter.mp (show i₁ ∈ fiber q by rw [hq]; exact mem_univ i₁)).2; exact this.symm
          exact hAll (by change fiber q₀ = Finset.univ; rwa [← hqeq])
        have hG_size : ∀ q : Fin n₀, 2 ≤ (fiber q).card → (fiber q).card = 2 ∨ (fiber q).card = a := fun q hge2 => by
          set G := fiber q; set s := G.card
          have hneU := hne_any_univ q
          have hs_le : s ≤ a := by
            have hex : ∃ w : Fin (2 * a), w ∉ G := by
              by_contra hall; push Not at hall; exact hneU (Finset.eq_univ_iff_forall.mpr hall)
            rcases hex with ⟨w, hw⟩
            have h1 : (G.filter (H.Adj w)).card ≤ 1 := hG_closed q w hw
            have h2 : ((Finset.univ \ G).filter (H.Adj w)).card ≤ (Finset.univ \ G).card - 1 :=
              (Finset.card_le_card fun x hx => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hx).2).symm, (mem_filter.mp hx).1⟩).trans_eq
                (Finset.card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ w, hw⟩))
            have hsp : H.degree w = (G.filter (H.Adj w)).card + ((Finset.univ \ G).filter (H.Adj w)).card := by
              rw [SimpleGraph.degree]
              have hp : H.neighborFinset w = G.filter (H.Adj w) ∪ (Finset.univ \ G).filter (H.Adj w) := by
                ext x; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
                by_cases hx : x ∈ G <;> simp [hx]
              have hd_j : Disjoint (G.filter (H.Adj w)) ((Finset.univ \ G).filter (H.Adj w)) := by
                rw [Finset.disjoint_left]; intro x hx1 hx2; exact (mem_sdiff.mp (mem_filter.mp hx2).1).2 (mem_filter.mp hx1).1
              rw [hp, Finset.card_union_of_disjoint hd_j]
            have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
            rw [Finset.card_univ, Fintype.card_fin] at hsd
            have := hdeg w; omega
          let cross := (G ×ˢ (Finset.univ \ G)).filter (fun p : Fin (2 * a) × Fin (2 * a) => H.Adj p.1 p.2)
          have hcr_le : cross.card ≤ 2 * a - s := by
            have : cross.card = ∑ y ∈ Finset.univ \ G, (G.filter (H.Adj y)).card := by
              simp only [cross, Finset.card_filter, Finset.sum_product_right]
              exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by simp [H.adj_comm]
            rw [this]
            calc _ ≤ ∑ _y ∈ Finset.univ \ G, 1 := Finset.sum_le_sum fun y hy => hG_closed q y (mem_sdiff.mp hy).2
              _ = 2 * a - s := by
                    simp; have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
                    rw [Finset.card_univ, Fintype.card_fin] at hsd; omega
          have hcr_ge : s * (a + 1 - s) ≤ cross.card := by
            have : cross.card = ∑ x ∈ G, ((Finset.univ \ G).filter (H.Adj x)).card := by
              simp only [cross, Finset.card_filter, Finset.sum_product]
            rw [this]
            calc s * (a + 1 - s) = ∑ _x ∈ G, (a + 1 - s) := by simp [s]
              _ ≤ _ := Finset.sum_le_sum fun x hx => by
                    have hsp : H.degree x = (G.filter (H.Adj x)).card + ((Finset.univ \ G).filter (H.Adj x)).card := by
                      rw [SimpleGraph.degree]
                      have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ (Finset.univ \ G).filter (H.Adj x) := by
                        ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
                        by_cases hy : y ∈ G <;> simp [hy]
                      have hd_j : Disjoint (G.filter (H.Adj x)) ((Finset.univ \ G).filter (H.Adj x)) := by
                        rw [Finset.disjoint_left]; intro y hy1 hy2; exact (mem_sdiff.mp (mem_filter.mp hy2).1).2 (mem_filter.mp hy1).1
                      rw [hp, Finset.card_union_of_disjoint hd_j]
                    have h1 : (G.filter (H.Adj x)).card ≤ s - 1 :=
                      (Finset.card_le_card fun y hy => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hy).2).symm, (mem_filter.mp hy).1⟩).trans_eq
                        (Finset.card_erase_of_mem hx)
                    have := hdeg x; omega
          have hprod : s * (a + 2 - s) ≤ 2 * a := by
            have h1 := hcr_ge.trans hcr_le
            have h2 : s * (a + 2 - s) = s * (a + 1 - s) + s := by
              rw [show a + 2 - s = (a + 1 - s) + 1 by omega, mul_add, mul_one]
            omega
          zify [show s ≤ a + 2 by omega] at hprod
          have : ((s : ℤ) - 2) * ((a : ℤ) - (s : ℤ)) ≤ 0 := by nlinarith
          have hcases : (s : ℤ) ≤ 2 ∨ (a : ℤ) ≤ (s : ℤ) := by
            by_contra h; push Not at h; linarith [mul_pos (show (0 : ℤ) < s - 2 by omega) (show (0 : ℤ) < a - s by omega)]
          omega
        by_cases hex_a : ∃ q : Fin n₀, (fiber q).card = a
        · -- Case 4: A fiber G of size `a` is one of the two cliques → color-disjoint `(K_{a+1}, K_a)` in `c₀`!
          rcases hex_a with ⟨q, hqa⟩
          set G := fiber q; set Gc := Finset.univ \ G
          have hGc_card : Gc.card = a := by
            have hsd := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ G)
            rw [Finset.card_univ, Fintype.card_fin, hqa] at hsd
            change Gc.card + a = 2 * a at hsd; omega
          have hdeg_in_G : ∀ x ∈ G, (G.filter (H.Adj x)).card = a - 1 := fun x hx => by
            have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
              rw [SimpleGraph.degree]
              have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
                ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                by_cases hy : y ∈ G <;> simp [hy]
              have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
                rw [Finset.disjoint_left]; intro y h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
              rw [hp, Finset.card_union_of_disjoint hd_j]
            have hle : (G.filter (H.Adj x)).card ≤ a - 1 :=
              (Finset.card_le_card fun y hy => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hy).2).symm, (mem_filter.mp hy).1⟩).trans_eq
                (by rw [Finset.card_erase_of_mem hx, hqa])
            have hge : 1 ≤ (Gc.filter (H.Adj x)).card := by have := hdeg x; omega
            -- Total cross edges ≤ |Gc| = a, and every x ∈ G has ≥ 1 cross edge → every x ∈ G has EXACTLY 1!
            have htot_le : ∑ z ∈ G, (Gc.filter (H.Adj z)).card ≤ a := by
              have : ∑ z ∈ G, (Gc.filter (H.Adj z)).card = ∑ y ∈ Gc, (G.filter (H.Adj y)).card := by
                simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by simp [H.adj_comm]
              rw [this]; calc _ ≤ ∑ _y ∈ Gc, 1 := Finset.sum_le_sum fun y hy => hG_closed q y (mem_sdiff.mp hy).2
                _ = a := by simp [hGc_card]
            have hge_all : ∀ z ∈ G, 1 ≤ (Gc.filter (H.Adj z)).card := fun z hz => by
              have hspz : H.degree z = (G.filter (H.Adj z)).card + (Gc.filter (H.Adj z)).card := by
                rw [SimpleGraph.degree]
                have hp : H.neighborFinset z = G.filter (H.Adj z) ∪ Gc.filter (H.Adj z) := by
                  ext y; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                  by_cases hy : y ∈ G <;> simp [hy]
                have hd_j : Disjoint (G.filter (H.Adj z)) (Gc.filter (H.Adj z)) := by
                  rw [Finset.disjoint_left]; intro y h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
                rw [hp, Finset.card_union_of_disjoint hd_j]
              have hlez : (G.filter (H.Adj z)).card ≤ a - 1 :=
                (Finset.card_le_card fun y hy => mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hy).2).symm, (mem_filter.mp hy).1⟩).trans_eq
                  (by rw [Finset.card_erase_of_mem hz, hqa])
              have := hdeg z; omega
            have hsum_eq : ∑ z ∈ G, (Gc.filter (H.Adj z)).card = a := by
              have hlo : a ≤ ∑ z ∈ G, (Gc.filter (H.Adj z)).card := by
                calc a = ∑ _z ∈ G, 1 := by simp [hqa]
                  _ ≤ _ := Finset.sum_le_sum hge_all
              omega
            have h1x : (Gc.filter (H.Adj x)).card = 1 := by
              by_contra hne1
              have hgt2 : 2 ≤ (Gc.filter (H.Adj x)).card := by omega
              have hrem : a - 1 ≤ ∑ z ∈ G.erase x, (Gc.filter (H.Adj z)).card := by
                calc a - 1 = ∑ _z ∈ G.erase x, 1 := by simp [Finset.card_erase_of_mem hx, hqa]
                  _ ≤ _ := Finset.sum_le_sum fun z hz => hge_all z (mem_erase.mp hz).2
              rw [← Finset.add_sum_erase _ _ hx] at hsum_eq; omega
            have := hdeg x; omega
          have hG_clique : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
            have hsub : G.filter (H.Adj x) ⊆ G.erase x := fun z hz =>
              mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩
            have heq_s := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hqa, hdeg_in_G x hx])
            exact (mem_filter.mp (heq_s ▸ mem_erase.mpr ⟨hxy.symm, hy⟩)).2
          have hGc_cross1 : ∀ y ∈ Gc, (G.filter (H.Adj y)).card = 1 := fun y hy => by
            have htot_ge : a ≤ ∑ z ∈ Gc, (G.filter (H.Adj z)).card := by
              have : ∑ z ∈ Gc, (G.filter (H.Adj z)).card = ∑ x ∈ G, (Gc.filter (H.Adj x)).card := by
                simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => by simp [H.adj_comm]
              rw [this]; calc a = ∑ _x ∈ G, 1 := by simp [hqa]
                _ ≤ _ := Finset.sum_le_sum fun x hx => by
                      have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
                        rw [SimpleGraph.degree]
                        have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
                          ext w; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                          by_cases hw : w ∈ G <;> simp [hw]
                        have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
                          rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
                        rw [hp, Finset.card_union_of_disjoint hd_j]
                      have := hdeg x; have := hdeg_in_G x hx; omega
            have hle_all : ∀ z ∈ Gc, (G.filter (H.Adj z)).card ≤ 1 := fun z hz => hG_closed q z (mem_sdiff.mp hz).2
            have hsum_eq : ∑ z ∈ Gc, (G.filter (H.Adj z)).card = a :=
              le_antisymm ((Finset.sum_le_sum hle_all).trans_eq (by simp [hGc_card])) htot_ge
            by_contra hne1
            have h0 : (G.filter (H.Adj y)).card = 0 := by have := hle_all y hy; omega
            have hrem : ∑ z ∈ Gc.erase y, (G.filter (H.Adj z)).card ≤ a - 1 :=
              (Finset.sum_le_sum fun z hz => hle_all z (mem_erase.mp hz).2).trans_eq
                (by simp [Finset.card_erase_of_mem hy, hGc_card])
            rw [← Finset.add_sum_erase _ _ hy, h0, zero_add] at hsum_eq; omega
          have hGc_clique : ∀ x ∈ Gc, ∀ y ∈ Gc, x ≠ y → H.Adj x y := fun x hx y hy hxy => by
            have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
              rw [SimpleGraph.degree]
              have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
                ext w; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                by_cases hw : w ∈ G <;> simp [hw]
              have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
                rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
              rw [hp, Finset.card_union_of_disjoint hd_j]
            have hge : a - 1 ≤ (Gc.filter (H.Adj x)).card := by have := hdeg x; have := hGc_cross1 x hx; omega
            have hsub : Gc.filter (H.Adj x) ⊆ Gc.erase x := fun z hz =>
              mem_erase.mpr ⟨(H.ne_of_adj (mem_filter.mp hz).2).symm, (mem_filter.mp hz).1⟩
            have heq_s := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hx, hGc_card]; exact hge)
            exact (mem_filter.mp (heq_s ▸ mem_erase.mpr ⟨hxy.symm, hy⟩)).2
          -- Matching bijection mate : G → Gc
          have huniq_mate : ∀ x ∈ G, ∃! y, y ∈ Gc ∧ H.Adj x y := fun x hx => by
            have hc1 : (Gc.filter (H.Adj x)).card = 1 := by
              have hsp : H.degree x = (G.filter (H.Adj x)).card + (Gc.filter (H.Adj x)).card := by
                rw [SimpleGraph.degree]
                have hp : H.neighborFinset x = G.filter (H.Adj x) ∪ Gc.filter (H.Adj x) := by
                  ext w; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                  by_cases hw : w ∈ G <;> simp [hw]
                have hd_j : Disjoint (G.filter (H.Adj x)) (Gc.filter (H.Adj x)) := by
                  rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
                rw [hp, Finset.card_union_of_disjoint hd_j]
              have htot : ∑ z ∈ G, (Gc.filter (H.Adj z)).card = a := by
                have : ∑ z ∈ G, (Gc.filter (H.Adj z)).card = ∑ y ∈ Gc, (G.filter (H.Adj y)).card := by
                  simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by simp [H.adj_comm]
                rw [this, Finset.sum_congr rfl fun y hy => hGc_cross1 y hy]; simp [hGc_card]
              have hge_all : ∀ z ∈ G, 1 ≤ (Gc.filter (H.Adj z)).card := fun z hz => by
                have hspz : H.degree z = (G.filter (H.Adj z)).card + (Gc.filter (H.Adj z)).card := by
                  rw [SimpleGraph.degree]
                  have hp : H.neighborFinset z = G.filter (H.Adj z) ∪ Gc.filter (H.Adj z) := by
                    ext w; simp only [SimpleGraph.mem_neighborFinset, mem_union, mem_filter, Gc, mem_sdiff, mem_univ, true_and]
                    by_cases hw : w ∈ G <;> simp [hw]
                  have hd_j : Disjoint (G.filter (H.Adj z)) (Gc.filter (H.Adj z)) := by
                    rw [Finset.disjoint_left]; intro w h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
                  rw [hp, Finset.card_union_of_disjoint hd_j]
                have := hdeg z; have := hdeg_in_G z hz; omega
              by_contra hne1
              have hge2 : 2 ≤ (Gc.filter (H.Adj x)).card := by have := hge_all x hx; omega
              have hrem : a - 1 ≤ ∑ z ∈ G.erase x, (Gc.filter (H.Adj z)).card :=
                (by simp [Finset.card_erase_of_mem hx, hqa] : a - 1 = ∑ _z ∈ G.erase x, 1).trans_le
                  (Finset.sum_le_sum fun z hz => hge_all z (mem_erase.mp hz).2)
              rw [← Finset.add_sum_erase _ _ hx] at htot; omega
            rcases Finset.card_eq_one.mp hc1 with ⟨y, hy⟩
            refine ⟨y, mem_filter.mp (hy.symm ▸ mem_singleton_self y), fun z hz => ?_⟩
            have : z ∈ ({y} : Finset _) := hy ▸ mem_filter.mpr hz
            exact mem_singleton.mp this
          let mate (x : G) : Gc := ⟨Classical.choose (huniq_mate x.1 x.2), (Classical.choose_spec (huniq_mate x.1 x.2)).1.1⟩
          have hmate_adj : ∀ x : G, H.Adj x.1 (mate x).1 := fun x => (Classical.choose_spec (huniq_mate x.1 x.2)).1.2
          have hmate_inj : Function.Injective mate := fun x1 x2 h => by
            apply Subtype.ext
            have hc1 := hGc_cross1 (mate x1).1 (mate x1).2
            rcases Finset.card_eq_one.mp hc1 with ⟨w, hw⟩
            have hm1 : x1.1 ∈ ({w} : Finset _) := hw ▸ mem_filter.mpr ⟨x1.2, (hmate_adj x1).symm⟩
            have hm2 : x2.1 ∈ ({w} : Finset _) := hw ▸ mem_filter.mpr ⟨x2.2, by rw [h]; exact (hmate_adj x2).symm⟩
            exact (mem_singleton.mp hm1).trans (mem_singleton.mp hm2).symm
          obtain ⟨eG⟩ := Fintype.card_eq.mp (show Fintype.card (Fin a) = Fintype.card G by simp [hqa])
          let eGc : Fin a ≃ Gc := eG.trans (Equiv.ofBijective mate
            ((Fintype.bijective_iff_injective_and_card mate).mpr ⟨hmate_inj, by simp [hqa, hGc_card]⟩))
          have hproj_Gc_inj : Set.InjOn proj₁ (Gc : Set (Fin (2 * a))) := fun y1 hy1 y2 hy2 hpy => by
            by_contra hne
            set q' := proj₁ y1
            have hge2 : 2 ≤ (fiber q').card := by
              have hsub : ({y1, y2} : Finset _) ⊆ fiber q' := fun z hz => by
                rcases mem_insert.mp hz with rfl | hz'
                · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
                · rw [mem_singleton.mp hz']; exact mem_filter.mpr ⟨mem_univ _, hpy.symm⟩
              exact (show ({y1, y2} : Finset _).card = 2 by simp [hne]).symm.trans_le (Finset.card_le_card hsub)
            have hq'_ne : q' ≠ q := fun e => (mem_sdiff.mp hy1).2 (mem_filter.mpr ⟨mem_univ _, e⟩)
            have hsub_Gc : fiber q' ⊆ Gc := fun z hz => mem_sdiff.mpr ⟨mem_univ _, fun hG =>
              hq'_ne ((mem_filter.mp hz).2.symm.trans (mem_filter.mp hG).2)⟩
            rcases hG_size q' hge2 with h2 | hqa'
            · have hex3 : ∃ y3 ∈ Gc, y3 ∉ fiber q' := by
                by_contra hall; push Not at hall; have := Finset.card_le_card hall; omega
              rcases hex3 with ⟨y3, hy3Gc, hy3n⟩
              have hsub2 : ({y1, y2} : Finset _) ⊆ (fiber q').filter (H.Adj y3) := fun z hz => by
                rcases mem_insert.mp hz with hzy1 | hz'
                · rw [hzy1]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, rfl⟩,
                    hGc_clique y3 hy3Gc y1 hy1 (fun e => hy3n (e ▸ mem_filter.mpr ⟨mem_univ _, rfl⟩))⟩
                · rw [mem_singleton.mp hz']
                  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hpy.symm⟩,
                    hGc_clique y3 hy3Gc y2 hy2 (fun e => hy3n (e ▸ mem_filter.mpr ⟨mem_univ _, hpy.symm⟩))⟩
              have := (show ({y1, y2} : Finset _).card = 2 by simp [hne]).symm.trans_le
                ((Finset.card_le_card hsub2).trans (hG_closed q' y3 hy3n)); omega
            · have hGq' : fiber q' = Gc := Finset.eq_of_subset_of_card_le hsub_Gc (by rw [hGc_card, hqa'])
              let x1 := eG ⟨0, by omega⟩; let x2 := eG ⟨1, by omega⟩
              have hne12 : x1 ≠ x2 := fun e => by have := congrArg Fin.val (eG.injective e); dsimp at this; omega
              have h1p : proj₁ x1.1 = q := (mem_filter.mp x1.2).2
              have h2p : proj₁ x2.1 = q := (mem_filter.mp x2.2).2
              have hm1p : proj₁ (mate x1).1 = q' := (mem_filter.mp (show (mate x1).1 ∈ fiber q' by rw [hGq']; exact (mate x1).2)).2
              have hm2p : proj₁ (mate x2).1 = q' := (mem_filter.mp (show (mate x2).1 ∈ fiber q' by rw [hGq']; exact (mate x2).2)).2
              have hs := hcross_le1 x1.1 (mate x1).1 x2.1 (mate x2).1 (hmate_adj x1) (hmate_adj x2)
                (h1p.trans h2p.symm) (hm1p.trans hm2p.symm) (by rw [h1p, hm1p]; exact hq'_ne.symm)
              rcases Sym2.eq_iff.mp hs with ⟨e, _⟩ | ⟨e, _⟩
              · exact hne12 (Subtype.ext e)
              · exact (mem_sdiff.mp (mate x2).2).2 (e ▸ x1.2)
          let kMap : Fin (a + 1) → Fin n₀ := fun i =>
            if hi : i.val < a then proj₁ (eGc ⟨i.val, hi⟩).1 else q
          have hkInj : Function.Injective kMap := fun i j heq => by
            by_cases hi : i.val < a <;> by_cases hj : j.val < a
            · dsimp [kMap] at heq; rw [dif_pos hi, dif_pos hj] at heq
              have := eGc.injective (Subtype.ext (hproj_Gc_inj (eGc ⟨i.val, hi⟩).2 (eGc ⟨j.val, hj⟩).2 heq))
              exact Fin.ext (by simpa using congrArg Fin.val this)
            · exfalso; dsimp [kMap] at heq; rw [dif_pos hi, dif_neg hj] at heq
              exact (mem_sdiff.mp (eGc ⟨i.val, hi⟩).2).2 (mem_filter.mpr ⟨mem_univ _, heq⟩)
            · exfalso; dsimp [kMap] at heq; rw [dif_neg hi, dif_pos hj] at heq
              exact (mem_sdiff.mp (eGc ⟨j.val, hj⟩).2).2 (mem_filter.mpr ⟨mem_univ _, heq.symm⟩)
            · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
          let liftV (i j : Fin (a + 1)) : Fin (2 * a) :=
            if hi : i.val < a then (eGc ⟨i.val, hi⟩).1
            else (eG ⟨if hj : j.val < a then j.val else 0, by split_ifs <;> omega⟩).1
          have hproj_lift : ∀ i j : Fin (a + 1), proj₁ (liftV i j) = kMap i := fun i j => by
            by_cases hi : i.val < a
            · dsimp [liftV, kMap]; rw [dif_pos hi, dif_pos hi]
            · dsimp [liftV, kMap]; simp only [dif_neg hi]
              exact (mem_filter.mp (eG ⟨if hj : j.val < a then j.val else 0, by split_ifs <;> omega⟩).2).2
          have hadj_lift : ∀ i j : Fin (a + 1), i ≠ j → H.Adj (liftV i j) (liftV j i) := fun i j hij => by
            by_cases hi : i.val < a <;> by_cases hj : j.val < a
            · dsimp [liftV]; rw [dif_pos hi, dif_pos hj]
              exact hGc_clique _ (eGc ⟨i.val, hi⟩).2 _ (eGc ⟨j.val, hj⟩).2
                (fun e => hij (Fin.ext (by simpa using congrArg Fin.val (eGc.injective (Subtype.ext e)))))
            · dsimp [liftV]; simp only [dif_pos hi, dif_neg hj]
              have h1 : (eG ⟨if i.val < a then i.val else 0, by rw [if_pos hi]; exact hi⟩).1 = (eG ⟨i.val, hi⟩).1 :=
                congrArg Subtype.val (congrArg eG (Fin.ext (by simp [hi])))
              rw [h1]; exact (hmate_adj (eG ⟨i.val, hi⟩)).symm
            · dsimp [liftV]; simp only [dif_neg hi, dif_pos hj]
              have h1 : (eG ⟨if j.val < a then j.val else 0, by rw [if_pos hj]; exact hj⟩).1 = (eG ⟨j.val, hj⟩).1 :=
                congrArg Subtype.val (congrArg eG (Fin.ext (by simp [hj])))
              rw [h1]; exact hmate_adj (eG ⟨j.val, hj⟩)
            · exact absurd (Fin.ext (by have := i.isLt; have := j.isLt; omega)) hij
          -- Now extract rainbow K_a in c₂ from G, and lift its EXACT color set S₂ to c₀!
          have hG_inj2 : Function.Injective (fun i : Fin a => proj₂ (eG i).1) := fun i j hxy => by
            apply eG.injective; apply Subtype.ext; apply f.injective; apply Fin.ext
            have hd := congrArg Fin.val ((mem_filter.mp (eG i).2).2.trans (mem_filter.mp (eG j).2).2.symm)
            have hm := congrArg Fin.val hxy
            change (f (eG i).1).val / n₂ = (f (eG j).1).val / n₂ at hd
            change (f (eG i).1).val % n₂ = (f (eG j).1).val % n₂ at hm
            have h1 := Nat.div_add_mod (f (eG i).1).val n₂; have h2 := Nat.div_add_mod (f (eG j).1).val n₂
            rw [hd, hm] at h1; omega
          let gG : Fin a ↪ Fin n₂ := ⟨fun i => proj₂ (eG i).1, hG_inj2⟩
          let S₁ : Finset (Fin m) := (Finset.univ.filter (fun p : Fin (a + 1) × Fin (a + 1) => p.1 ≠ p.2)).image
            (fun p => c₀.color (kMap p.1) (kMap p.2))
          let S₂ : Finset (Fin m) := Finset.univ \ S₁
          have hG_in_S₂ : ∀ ⦃u v : Fin a⦄, u ≠ v → c₂.color (gG u) (gG v) ∈ S₂ := fun u v huv => by
            refine mem_sdiff.mpr ⟨mem_univ _, fun hmem => ?_⟩
            rcases mem_image.mp hmem with ⟨p, hp, hcol⟩
            have hpne : p.1 ≠ p.2 := (mem_filter.mp hp).2
            have hs := hrain (hadj_lift p.1 p.2 hpne)
              (hG_clique (eG u).1 (eG u).2 (eG v).1 (eG v).2 (fun e => huv (eG.injective (Subtype.ext e)))) (by
              change (if proj₁ (liftV p.1 p.2) = proj₁ (liftV p.2 p.1) then _ else c₀.color (proj₁ (liftV p.1 p.2)) (proj₁ (liftV p.2 p.1))) =
                     (if proj₁ (eG u).1 = proj₁ (eG v).1 then c₂.color (gG u) (gG v) else _)
              rw [hproj_lift p.1 p.2, hproj_lift p.2 p.1, if_neg (hkInj.ne hpne),
                  if_pos ((mem_filter.mp (eG u).2).2.trans (mem_filter.mp (eG v).2).2.symm)]
              exact hcol)
            rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · have hk1 : kMap p.1 = q := by rw [← hproj_lift p.1 p.2, e1]; exact (mem_filter.mp (eG u).2).2
              have hk2 : kMap p.2 = q := by rw [← hproj_lift p.2 p.1, e2]; exact (mem_filter.mp (eG v).2).2
              exact hpne (hkInj (hk1.trans hk2.symm))
            · have hk1 : kMap p.1 = q := by rw [← hproj_lift p.1 p.2, e1]; exact (mem_filter.mp (eG v).2).2
              have hk2 : kMap p.2 = q := by rw [← hproj_lift p.2 p.1, e2]; exact (mem_filter.mp (eG u).2).2
              exact hpne (hkInj (hk1.trans hk2.symm))
          have hG_rain : ∀ ⦃u₁ v₁ u₂ v₂ : Fin a⦄, u₁ ≠ v₁ → u₂ ≠ v₂ →
              c₂.color (gG u₁) (gG v₁) = c₂.color (gG u₂) (gG v₂) → s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h1 h2 hc => by
            have hs := hrain
              (hG_clique (eG u₁).1 (eG u₁).2 (eG v₁).1 (eG v₁).2 (fun e => h1 (eG.injective (Subtype.ext e))))
              (hG_clique (eG u₂).1 (eG u₂).2 (eG v₂).1 (eG v₂).2 (fun e => h2 (eG.injective (Subtype.ext e)))) (by
              change (if proj₁ (eG u₁).1 = proj₁ (eG v₁).1 then c₂.color (gG u₁) (gG v₁) else _) =
                     (if proj₁ (eG u₂).1 = proj₁ (eG v₂).1 then c₂.color (gG u₂) (gG v₂) else _)
              rw [if_pos ((mem_filter.mp (eG u₁).2).2.trans (mem_filter.mp (eG v₁).2).2.symm),
                  if_pos ((mem_filter.mp (eG u₂).2).2.trans (mem_filter.mp (eG v₂).2).2.symm)]
              exact hc)
            rcases Sym2.eq_iff.mp hs with ⟨p, q'⟩ | ⟨p, q'⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨eG.injective (Subtype.ext p), eG.injective (Subtype.ext q')⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨eG.injective (Subtype.ext p), eG.injective (Subtype.ext q')⟩)
          rcases rainbow_clique_in_lexPow_same_colors hn₀ c₀ k S₂ gG hG_rain hG_in_S₂ with ⟨g2, hg2_rain, hg2_in⟩
          exact hnoPair ⟨⟨kMap, hkInj⟩, g2, fun u₁ v₁ u₂ v₂ h1 h2 hc => by
            have hs := hrain (hadj_lift u₁ v₁ h1) (hadj_lift u₂ v₂ h2) (by
              change (if proj₁ (liftV u₁ v₁) = proj₁ (liftV v₁ u₁) then _ else c₀.color (proj₁ (liftV u₁ v₁)) (proj₁ (liftV v₁ u₁))) =
                     (if proj₁ (liftV u₂ v₂) = proj₁ (liftV v₂ u₂) then _ else c₀.color (proj₁ (liftV u₂ v₂)) (proj₁ (liftV v₂ u₂)))
              rw [hproj_lift u₁ v₁, hproj_lift v₁ u₁, hproj_lift u₂ v₂, hproj_lift v₂ u₂,
                  if_neg (hkInj.ne h1), if_neg (hkInj.ne h2)]; exact hc)
            rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨hkInj (by rw [← hproj_lift u₁ v₁, ← hproj_lift u₂ v₂, e1]),
                                              hkInj (by rw [← hproj_lift v₁ u₁, ← hproj_lift v₂ u₂, e2])⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨hkInj (by rw [← hproj_lift u₁ v₁, ← hproj_lift v₂ u₂, e1]),
                                              hkInj (by rw [← hproj_lift v₁ u₁, ← hproj_lift u₂ v₂, e2])⟩),
            hg2_rain, fun u₁ v₁ u₂ v₂ h1 h2 hcol =>
              (mem_sdiff.mp (hg2_in h2)).2 (hcol ▸ mem_image.mpr ⟨(u₁, v₁), mem_filter.mpr ⟨mem_univ _, h1⟩, rfl⟩)⟩
        · -- Case 3: Every nontrivial fiber has size 2 → unique triangle-free rung → H/e_M in c₀!
          have hall_le2 : ∀ q : Fin n₀, (fiber q).card ≤ 2 := fun q => by
            by_cases h2 : 2 ≤ (fiber q).card
            · rcases hG_size q h2 with h | ha_eq
              · omega
              · exact absurd ⟨q, ha_eq⟩ hex_a
            · omega
          have hF_eq2 : F.card = 2 := le_antisymm (hall_le2 q₀) hF_ge2
          rcases Finset.card_eq_two.mp hF_eq2 with ⟨u₀, v₀, huv_ne, hF_pair⟩
          have hpu0 : proj₁ u₀ = q₀ := (mem_filter.mp (show u₀ ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hF_pair]; exact mem_insert_self u₀ {v₀})).2
          have hpv0 : proj₁ v₀ = q₀ := (mem_filter.mp (show v₀ ∈ fiber q₀ by rw [show fiber q₀ = F from rfl, hF_pair]; exact mem_insert_of_mem (mem_singleton_self v₀))).2
          have htf : ∀ z : Fin (2 * a), ¬ (H.Adj u₀ z ∧ H.Adj v₀ z) := fun z ⟨huz, hvz⟩ => by
            have hz_nF : z ∉ F := fun hzF => by
              rw [hF_pair] at hzF; rcases mem_insert.mp hzF with rfl | hz'
              · exact H.loopless.irrefl z huz
              · exact H.loopless.irrefl z ((mem_singleton.mp hz') ▸ hvz)
            have hsub : ({u₀, v₀} : Finset _) ⊆ F.filter (H.Adj z) := fun w hw => by
              rcases mem_insert.mp hw with rfl | hw'
              · exact mem_filter.mpr ⟨hF_pair.symm ▸ mem_insert_self _ _, huz.symm⟩
              · rw [mem_singleton.mp hw']; exact mem_filter.mpr ⟨hF_pair.symm ▸ mem_insert_of_mem (mem_singleton_self _), hvz.symm⟩
            have := (show ({u₀, v₀} : Finset _).card = 2 by simp [huv_ne]).symm.trans_le ((Finset.card_le_card hsub).trans (hG_closed q₀ z hz_nF)); omega
          have huv_adj : H.Adj u₀ v₀ := by
            by_contra hnadj
            have hdisj : Disjoint (H.neighborFinset u₀) (H.neighborFinset v₀) := by
              rw [Finset.disjoint_left]; intro z h1 h2
              exact htf z ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp h1, (SimpleGraph.mem_neighborFinset _ _ _).mp h2⟩
            have hsub : H.neighborFinset u₀ ∪ H.neighborFinset v₀ ⊆ (Finset.univ.erase u₀).erase v₀ := fun z hz => by
              rcases mem_union.mp hz with h1 | h2
              · have ha1 := (SimpleGraph.mem_neighborFinset _ _ _).mp h1
                exact mem_erase.mpr ⟨fun e => hnadj (e ▸ ha1), mem_erase.mpr ⟨(H.ne_of_adj ha1).symm, mem_univ z⟩⟩
              · have ha2 := (SimpleGraph.mem_neighborFinset _ _ _).mp h2
                exact mem_erase.mpr ⟨(H.ne_of_adj ha2).symm, mem_erase.mpr ⟨fun e => hnadj (e ▸ ha2.symm), mem_univ z⟩⟩
            have hcard := (Finset.card_union_of_disjoint hdisj).symm ▸ Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, mem_univ v₀⟩),
                Finset.card_erase_of_mem (mem_univ u₀), Finset.card_univ, Fintype.card_fin] at hcard
            have hdu := hdeg u₀; have hdv := hdeg v₀; rw [SimpleGraph.degree] at hdu hdv; omega
          have hpart_uv : ∀ z : Fin (2 * a), z ≠ u₀ → z ≠ v₀ → (H.Adj u₀ z ∨ H.Adj v₀ z) := fun z hzu hzv => by
            have hdisj : Disjoint ((H.neighborFinset u₀).erase v₀) ((H.neighborFinset v₀).erase u₀) := by
              rw [Finset.disjoint_left]; intro w h1 h2
              exact htf w ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2, (SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2⟩
            have hsub : (H.neighborFinset u₀).erase v₀ ∪ (H.neighborFinset v₀).erase u₀ ⊆ (Finset.univ.erase u₀).erase v₀ := fun w hw => by
              rcases mem_union.mp hw with h1 | h2
              · exact mem_erase.mpr ⟨(mem_erase.mp h1).1, mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)).symm, mem_univ w⟩⟩
              · exact mem_erase.mpr ⟨(H.ne_of_adj ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)).symm, mem_erase.mpr ⟨(mem_erase.mp h2).1, mem_univ w⟩⟩
            have hge : 2 * a - 2 ≤ ((H.neighborFinset u₀).erase v₀ ∪ (H.neighborFinset v₀).erase u₀).card := by
              rw [Finset.card_union_of_disjoint hdisj,
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv_adj),
                  Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv_adj.symm)]
              have hdu := hdeg u₀; have hdv := hdeg v₀; rw [SimpleGraph.degree] at hdu hdv; omega
            have heq_s := Finset.eq_of_subset_of_card_le hsub (by
              rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨huv_ne.symm, mem_univ v₀⟩),
                  Finset.card_erase_of_mem (mem_univ u₀), Finset.card_univ, Fintype.card_fin]; exact hge)
            have hzm := heq_s.symm ▸ mem_erase.mpr ⟨hzv, mem_erase.mpr ⟨hzu, mem_univ z⟩⟩
            rcases mem_union.mp hzm with h1 | h2
            · exact Or.inl ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h1).2)
            · exact Or.inr ((SimpleGraph.mem_neighborFinset _ _ _).mp (mem_erase.mp h2).2)
          have huniq : ∀ x y : Fin (2 * a), x ≠ y → proj₁ x = proj₁ y → s(x, y) = s(u₀, v₀) := fun x y hxy hpxy => by
            by_cases hx0 : proj₁ x = q₀
            · have hxf : x ∈ F := mem_filter.mpr ⟨mem_univ _, hx0⟩
              have hyf : y ∈ F := mem_filter.mpr ⟨mem_univ _, hpxy.symm.trans hx0⟩
              rw [hF_pair] at hxf hyf
              rcases mem_insert.mp hxf with rfl | hx' <;> rcases mem_insert.mp hyf with rfl | hy'
              · exact absurd rfl hxy
              · rw [mem_singleton.mp hy']
              · rw [mem_singleton.mp hx', Sym2.eq_swap]
              · exact absurd ((mem_singleton.mp hx').trans (mem_singleton.mp hy').symm) hxy
            · exfalso
              have hxu : x ≠ u₀ := fun e => hx0 (e ▸ hpu0)
              have hxv : x ≠ v₀ := fun e => hx0 (e ▸ hpv0)
              have hyu : y ≠ u₀ := fun e => hx0 (hpxy.trans (e ▸ hpu0))
              have hyv : y ≠ v₀ := fun e => hx0 (hpxy.trans (e ▸ hpv0))
              rcases hpart_uv x hxu hxv with hux | hvx <;> rcases hpart_uv y hyu hyv with huy | hvy
              · rcases Sym2.eq_iff.mp (hcross_le1 u₀ x u₀ y hux huy rfl hpxy (by rw [hpu0]; exact Ne.symm hx0)) with ⟨_, e⟩ | ⟨e, _⟩ <;> [exact hxy e; exact hyu e.symm]
              · rcases Sym2.eq_iff.mp (hcross_le1 u₀ x v₀ y hux hvy (hpu0.trans hpv0.symm) hpxy (by rw [hpu0]; exact Ne.symm hx0)) with ⟨e, _⟩ | ⟨e, _⟩ <;> [exact huv_ne e; exact hyu e.symm]
              · rcases Sym2.eq_iff.mp (hcross_le1 v₀ x u₀ y hvx huy (hpv0.trans hpu0.symm) hpxy (by rw [hpv0]; exact Ne.symm hx0)) with ⟨e, _⟩ | ⟨e, _⟩ <;> [exact huv_ne e.symm; exact hyv e.symm]
              · rcases Sym2.eq_iff.mp (hcross_le1 v₀ x v₀ y hvx hvy rfl hpxy (by rw [hpv0]; exact Ne.symm hx0)) with ⟨_, e⟩ | ⟨e, _⟩ <;> [exact hxy e; exact hyv e.symm]
          have hgen_c : ∀ (n' : ℕ) (heq : 2 * a = n' + 1),
              HasRainbow c₀ (contractEdge (heq ▸ H) (heq ▸ u₀) (heq ▸ v₀) (castFin_ne_loc heq huv_ne)) := by
            intro n' heq
            have hcast : ∀ (k0 : ℕ) (hk : k0 = n' + 1) (G : SimpleGraph (Fin k0))
                (u v : Fin k0) (huv : u ≠ v) (p : Fin k0 → Fin n₀)
                (hcross : ∀ x1 y1 x2 y2, G.Adj x1 y1 → G.Adj x2 y2 → p x1 ≠ p y1 → p x2 ≠ p y2 →
                  c₀.color (p x1) (p y1) = c₀.color (p x2) (p y2) → s(x1, y1) = s(x2, y2))
                (huniq0 : ∀ x y, x ≠ y → p x = p y → s(x, y) = s(u, v)) (hpuv : p u = p v),
                HasRainbow c₀ (contractEdge (hk ▸ G) (hk ▸ u) (hk ▸ v) (castFin_ne_loc hk huv)) := by
              intro k0 hk G u v huv p hcross huniq0 hpuv; subst hk
              have hpinj : Function.Injective (p ∘ v.succAbove) := fun x y heq' => by
                by_contra hxy
                rcases Sym2.eq_iff.mp (huniq0 _ _ (Fin.succAbove_right_injective.ne hxy) heq') with ⟨_, e⟩ | ⟨e, _⟩
                · exact Fin.succAbove_ne v y e
                · exact Fin.succAbove_ne v x e
              refine ⟨⟨p ∘ v.succAbove, hpinj⟩, fun x1 y1 x2 y2 h1 h2 hc => ?_⟩
              have hlift : ∀ x y : Fin n', (contractEdge G u v huv).Adj x y →
                  ∃ w1 w2 : Fin (n' + 1), G.Adj w1 w2 ∧ p w1 = p (v.succAbove x) ∧ p w2 = p (v.succAbove y) := fun x y ⟨_, h⟩ => by
                rcases h with ⟨hx, hxy | hxy⟩ | ⟨hy, hxy | hxy⟩ | ⟨_, _, hxy⟩
                · exact ⟨u, v.succAbove y, hxy, by rw [hx], rfl⟩
                · exact ⟨v, v.succAbove y, hxy, by rw [hx, hpuv], rfl⟩
                · exact ⟨v.succAbove x, u, hxy.symm, rfl, by rw [hy]⟩
                · exact ⟨v.succAbove x, v, hxy.symm, rfl, by rw [hy, hpuv]⟩
                · exact ⟨v.succAbove x, v.succAbove y, hxy, rfl, rfl⟩
              rcases hlift x1 y1 h1 with ⟨a1, b1, ha1, hpa1, hpb1⟩
              rcases hlift x2 y2 h2 with ⟨a2, b2, ha2, hpa2, hpb2⟩
              have hs := hcross a1 b1 a2 b2 ha1 ha2 (by rw [hpa1, hpb1]; exact hpinj.ne h1.1)
                (by rw [hpa2, hpb2]; exact hpinj.ne h2.1) (by rw [hpa1, hpb1, hpa2, hpb2]; exact hc)
              rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩
              · exact Sym2.eq_iff.mpr (Or.inl ⟨hpinj (show p (v.succAbove x1) = p (v.succAbove x2) by rw [← hpa1, ← hpa2, e1]),
                                                hpinj (show p (v.succAbove y1) = p (v.succAbove y2) by rw [← hpb1, ← hpb2, e2])⟩)
              · exact Sym2.eq_iff.mpr (Or.inr ⟨hpinj (show p (v.succAbove x1) = p (v.succAbove y2) by rw [← hpa1, ← hpb2, e1]),
                                                hpinj (show p (v.succAbove y1) = p (v.succAbove x2) by rw [← hpb1, ← hpa2, e2])⟩)
            exact hcast (2 * a) heq H u₀ v₀ huv_ne proj₁
              (fun x1 y1 x2 y2 h1 h2 hn1 hn2 hc => hrain h1 h2 (by
                change (if proj₁ x1 = proj₁ y1 then _ else c₀.color (proj₁ x1) (proj₁ y1)) =
                       (if proj₁ x2 = proj₁ y2 then _ else c₀.color (proj₁ x2) (proj₁ y2))
                rw [if_neg hn1, if_neg hn2]; exact hc))
              huniq (hpu0.trans hpv0.symm)
          exact hnoC (hasRainbow_prismContract_of_contractEdge ha c₀ u₀ v₀ huv_ne huv_adj htf (by omega) (hgen_c (2 * a - 1) (by omega)))

/-! #### Automorphisms, Coupled Pair Bound, `a = 15` Base Certificate & `a ≥ 15` Step Induction -/

private def autPrismMap (a : ℕ) (p : Bool × Equiv.Perm (Fin a)) : Equiv.Perm (Fin (2 * a)) :=
  { toFun := fun x =>
      let top := p.1.xor (decide (x.val < a))
      let idx := if hx : x.val < a then p.2 ⟨x.val, hx⟩ else p.2 ⟨x.val - a, by omega⟩
      if top then ⟨idx.val, idx.isLt.trans_le (by omega)⟩ else ⟨idx.val + a, by have := idx.isLt; omega⟩
    invFun := fun x =>
      let top := p.1.xor (decide (x.val < a))
      let idx := if hx : x.val < a then p.2.symm ⟨x.val, hx⟩ else p.2.symm ⟨x.val - a, by omega⟩
      if top then ⟨idx.val, idx.isLt.trans_le (by omega)⟩ else ⟨idx.val + a, by have := idx.isLt; omega⟩
    left_inv := fun x => by
      cases hp : p.1 <;> by_cases hx : x.val < a <;>
        simp only [hx, Bool.false_xor, Bool.true_xor, decide_true, decide_false, Bool.not_true, Bool.not_false,
          ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      · simp only [(p.2 ⟨x.val, hx⟩).isLt, ↓reduceDIte]; apply Fin.ext; simp
      · have hge : ¬ (p.2 ⟨x.val - a, by omega⟩).val + a < a := by omega
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
      · have hge : ¬ (p.2 ⟨x.val, hx⟩).val + a < a := by omega
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp
      · simp only [(p.2 ⟨x.val - a, by omega⟩).isLt, ↓reduceDIte]; apply Fin.ext; simp; omega
    right_inv := fun x => by
      cases hp : p.1 <;> by_cases hx : x.val < a <;>
        simp only [hx, Bool.false_xor, Bool.true_xor, decide_true, decide_false, Bool.not_true, Bool.not_false,
          ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
      · simp only [(p.2.symm ⟨x.val, hx⟩).isLt, ↓reduceDIte]; apply Fin.ext; simp
      · have hge : ¬ (p.2.symm ⟨x.val - a, by omega⟩).val + a < a := by omega
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
      · have hge : ¬ (p.2.symm ⟨x.val, hx⟩).val + a < a := by omega
        simp only [hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp
      · simp only [(p.2.symm ⟨x.val - a, by omega⟩).isLt, ↓reduceDIte]; apply Fin.ext; simp; omega }

private lemma autPrismMap_inj (a : ℕ) (ha : 1 ≤ a) : Function.Injective (autPrismMap a) := by
  rintro ⟨b1, σ1⟩ ⟨b2, σ2⟩ h
  have hnm : (0 : ℕ) < a := by omega
  have hb : b1 = b2 := by
    have h0 := congrArg Fin.val (Equiv.congr_fun h ⟨0, by omega⟩)
    cases b1 <;> cases b2 <;>
      simp only [autPrismMap, Equiv.coe_fn_mk, hnm, Bool.false_xor, Bool.true_xor, decide_true,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at h0 ⊢
    · have := (σ1 ⟨0, hnm⟩).isLt; omega
    · have := (σ2 ⟨0, hnm⟩).isLt; omega
  subst hb; congr 1; ext i
  have hi := congrArg Fin.val (Equiv.congr_fun h ⟨i.val, by omega⟩)
  cases b1 <;>
    simp only [autPrismMap, Equiv.coe_fn_mk, i.isLt, Fin.eta, Bool.false_xor, Bool.true_xor, decide_true,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hi <;> omega

private lemma autPrismMap_adj (a : ℕ) (p : Bool × Equiv.Perm (Fin a)) (u v : Fin (2 * a)) :
    (graphPrism a).Adj (autPrismMap a p u) (autPrismMap a p v) ↔ (graphPrism a).Adj u v := by
  rcases p with ⟨b, σ⟩
  have hval : ∀ x : Fin (2 * a),
      ((autPrismMap a (b, σ) x).val < a) = b.xor (decide (x.val < a)) ∧
      ((autPrismMap a (b, σ) x).val % a) = (σ ⟨x.val % a, Nat.mod_lt _ (by have := x.isLt; omega)⟩).val := fun x => by
    have hxl : x.val < 2 * a := x.isLt
    cases b <;> by_cases hx : x.val < a
    · have hs := (σ ⟨x.val, hx⟩).isLt
      exact ⟨by simp only [autPrismMap, Equiv.coe_fn_mk, Bool.false_xor, hx, decide_true, ↓reduceDIte, ↓reduceIte, hs],
             by simp only [autPrismMap, Equiv.coe_fn_mk, Bool.false_xor, hx, decide_true, ↓reduceDIte, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hs]⟩
    · have ha_pos : 0 < a := by omega
      have hm : x.val % a = x.val - a := by
        have := Nat.div_add_mod x.val a
        have hd : x.val / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, mul_one] at this; omega
      have hs := (σ ⟨x.val - a, by omega⟩).isLt
      have hidx : (⟨x.val % a, Nat.mod_lt _ ha_pos⟩ : Fin a) = ⟨x.val - a, by omega⟩ := Fin.ext hm
      refine ⟨?_, ?_⟩
      · simp only [autPrismMap, Equiv.coe_fn_mk, Bool.false_xor, hx, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        exact eq_iff_iff.mpr ⟨by omega, False.elim⟩
      · simp only [autPrismMap, Equiv.coe_fn_mk, Bool.false_xor, hx, decide_false, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs, hidx]
    · have hs := (σ ⟨x.val, hx⟩).isLt
      have hidx : (⟨x.val % a, Nat.mod_lt _ (by omega)⟩ : Fin a) = ⟨x.val, hx⟩ := Fin.ext (Nat.mod_eq_of_lt hx)
      refine ⟨?_, ?_⟩
      · simp only [autPrismMap, Equiv.coe_fn_mk, Bool.true_xor, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]
        exact eq_iff_iff.mpr ⟨by omega, False.elim⟩
      · simp only [autPrismMap, Equiv.coe_fn_mk, Bool.true_xor, hx, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte,
          Nat.add_mod_right, Nat.mod_eq_of_lt hs, hidx]
    · have ha_pos : 0 < a := by omega
      have hm : x.val % a = x.val - a := by
        have := Nat.div_add_mod x.val a
        have hd : x.val / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, mul_one] at this; omega
      have hs := (σ ⟨x.val - a, by omega⟩).isLt
      have hidx : (⟨x.val % a, Nat.mod_lt _ ha_pos⟩ : Fin a) = ⟨x.val - a, by omega⟩ := Fin.ext hm
      exact ⟨by simp only [autPrismMap, Equiv.coe_fn_mk, Bool.true_xor, hx, decide_false, Bool.not_false, ↓reduceDIte, ↓reduceIte, hs],
             by simp only [autPrismMap, Equiv.coe_fn_mk, Bool.true_xor, hx, decide_false, Bool.not_false, ↓reduceDIte, ↓reduceIte, Nat.mod_eq_of_lt hs, hidx]⟩
  have hsame : ((autPrismMap a (b, σ) u).val < a) = ((autPrismMap a (b, σ) v).val < a) ↔ (u.val < a) = (v.val < a) := by
    have hu := (hval u).1; have hv := (hval v).1
    have hiff : ∀ (p q : Prop) (bp bq : Bool) [Decidable p] [Decidable q],
        (p = (bp = true)) → (q = (bq = true)) → ((p = q) ↔ (bp = bq)) := fun _ _ _ _ _ _ hp hq => by
      rw [hp, hq]; simp
    have h1 := hiff _ _ _ _ hu hv
    rw [h1]
    cases b <;> by_cases h1' : u.val < a <;> by_cases h2' : v.val < a <;> simp [h1', h2']
  have hmod_eq : ∀ x y : Fin (2 * a),
      (x.val + a = y.val ∨ y.val + a = x.val) ↔ ((x.val < a) ≠ (y.val < a) ∧ x.val % a = y.val % a) := fun x y => by
    have hxl := x.isLt; have hyl := y.isLt
    by_cases h1 : x.val < a <;> by_cases h2 : y.val < a
    · simp [h1, h2]; omega
    · have hm2 : y.val % a = y.val - a := by
        have := Nat.div_add_mod y.val a
        have hd : y.val / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, mul_one] at this; omega
      simp [h1, h2, Nat.mod_eq_of_lt h1, hm2]; omega
    · have hm1 : x.val % a = x.val - a := by
        have := Nat.div_add_mod x.val a
        have hd : x.val / a = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        rw [hd, mul_one] at this; omega
      simp [h1, h2, Nat.mod_eq_of_lt h2, hm1]; omega
    · simp [h1, h2]; omega
  have hrung : ((autPrismMap a (b, σ) u).val + a = (autPrismMap a (b, σ) v).val ∨
                (autPrismMap a (b, σ) v).val + a = (autPrismMap a (b, σ) u).val) ↔
               (u.val + a = v.val ∨ v.val + a = u.val) := by
    rw [hmod_eq (autPrismMap a (b, σ) u) (autPrismMap a (b, σ) v), hmod_eq u v, (hval u).2, (hval v).2]
    refine and_congr (not_congr hsame) ?_
    constructor
    · intro he; have := σ.injective (Fin.ext he); exact congrArg Fin.val this
    · intro he; congr 1; exact σ.congr_arg (Fin.ext he)
  simp only [graphPrism, ne_eq, (autPrismMap a (b, σ)).injective.eq_iff, hsame, hrung]

private def autPrismContractMap (a : ℕ) (ha : 2 ≤ a) (p : Bool × Equiv.Perm (Fin (a - 1))) :
    Equiv.Perm (Fin (2 * a - 1)) :=
  { toFun := fun x =>
      if hx0 : x.val = 0 then ⟨0, by omega⟩
      else
        let top := p.1.xor (decide (x.val < a))
        let idx := if hx : x.val < a then p.2 ⟨x.val - 1, by omega⟩ else p.2 ⟨x.val - a, by omega⟩
        if top then ⟨idx.val + 1, by omega⟩ else ⟨idx.val + a, by omega⟩
    invFun := fun x =>
      if hx0 : x.val = 0 then ⟨0, by omega⟩
      else
        let top := p.1.xor (decide (x.val < a))
        let idx := if hx : x.val < a then p.2.symm ⟨x.val - 1, by omega⟩ else p.2.symm ⟨x.val - a, by omega⟩
        if top then ⟨idx.val + 1, by omega⟩ else ⟨idx.val + a, by omega⟩
    left_inv := fun x => by
      by_cases hx0 : x.val = 0
      · simp [hx0]; exact Fin.ext hx0.symm
      · cases hp : p.1 <;> by_cases hx : x.val < a <;>
          simp only [hx0, hx, Bool.false_xor, Bool.true_xor, decide_true, decide_false, Bool.not_true, Bool.not_false,
            ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
        · have hne0 : (p.2 ⟨x.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
          have hlt : (p.2 ⟨x.val - 1, by omega⟩).val + 1 < a := by omega
          simp only [hne0, hlt, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2 ⟨x.val - a, by omega⟩).val + a ≠ 0 := by omega
          have hge : ¬ (p.2 ⟨x.val - a, by omega⟩).val + a < a := by omega
          simp only [hne0, hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2 ⟨x.val - 1, by omega⟩).val + a ≠ 0 := by omega
          have hge : ¬ (p.2 ⟨x.val - 1, by omega⟩).val + a < a := by omega
          simp only [hne0, hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2 ⟨x.val - a, by omega⟩).val + 1 ≠ 0 := by omega
          have hlt : (p.2 ⟨x.val - a, by omega⟩).val + 1 < a := by omega
          simp only [hne0, hlt, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
    right_inv := fun x => by
      by_cases hx0 : x.val = 0
      · simp [hx0]; exact Fin.ext hx0.symm
      · cases hp : p.1 <;> by_cases hx : x.val < a <;>
          simp only [hx0, hx, Bool.false_xor, Bool.true_xor, decide_true, decide_false, Bool.not_true, Bool.not_false,
            ↓reduceIte, ↓reduceDIte, Bool.false_eq_true]
        · have hne0 : (p.2.symm ⟨x.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
          have hlt : (p.2.symm ⟨x.val - 1, by omega⟩).val + 1 < a := by omega
          simp only [hne0, hlt, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2.symm ⟨x.val - a, by omega⟩).val + a ≠ 0 := by omega
          have hge : ¬ (p.2.symm ⟨x.val - a, by omega⟩).val + a < a := by omega
          simp only [hne0, hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2.symm ⟨x.val - 1, by omega⟩).val + a ≠ 0 := by omega
          have hge : ¬ (p.2.symm ⟨x.val - 1, by omega⟩).val + a < a := by omega
          simp only [hne0, hge, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega
        · have hne0 : (p.2.symm ⟨x.val - a, by omega⟩).val + 1 ≠ 0 := by omega
          have hlt : (p.2.symm ⟨x.val - a, by omega⟩).val + 1 < a := by omega
          simp only [hne0, hlt, ↓reduceDIte, Nat.add_sub_cancel]; apply Fin.ext; simp; omega }

private lemma autPrismContractMap_inj (a : ℕ) (ha : 2 ≤ a) : Function.Injective (autPrismContractMap a ha) := by
  rintro ⟨b1, σ1⟩ ⟨b2, σ2⟩ h
  have hb : b1 = b2 := by
    have h1 := congrArg Fin.val (Equiv.congr_fun h ⟨1, by omega⟩)
    cases b1 <;> cases b2 <;>
      simp only [autPrismContractMap, Equiv.coe_fn_mk, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) < a by omega,
        Bool.false_xor, Bool.true_xor, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at h1 ⊢
    · have := (σ1 ⟨0, by omega⟩).isLt; omega
    · have := (σ2 ⟨0, by omega⟩).isLt; omega
  subst hb; congr 1; ext i
  have hi := congrArg Fin.val (Equiv.congr_fun h ⟨i.val + 1, by omega⟩)
  cases b1 <;>
    simp only [autPrismContractMap, Equiv.coe_fn_mk, show i.val + 1 ≠ 0 by omega, show i.val + 1 < a by omega,
      Bool.false_xor, Bool.true_xor, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ↓reduceDIte] at hi <;>
    (have hidx : (⟨i.val + 1 - 1, by omega⟩ : Fin (a - 1)) = i := Fin.ext (by dsimp)
     rw [hidx] at hi)
  · omega
  · omega

private lemma autPrismContractMap_adj (a : ℕ) (ha : 2 ≤ a) (p : Bool × Equiv.Perm (Fin (a - 1)))
    (u v : Fin (2 * a - 1)) :
    (graphPrismContract a).Adj (autPrismContractMap a ha p u) (autPrismContractMap a ha p v) ↔
    (graphPrismContract a).Adj u v := by
  rcases p with ⟨b, σ⟩
  have hzero : ∀ x : Fin (2 * a - 1), (autPrismContractMap a ha (b, σ) x).val = 0 ↔ x.val = 0 := fun x => by
    by_cases hx0 : x.val = 0
    · simp [autPrismContractMap, hx0]
    · cases b <;> by_cases hx : x.val < a <;>
        simp only [autPrismContractMap, Equiv.coe_fn_mk, hx0, hx, Bool.false_xor, Bool.true_xor,
          decide_true, decide_false, Bool.not_true, Bool.not_false, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] <;>
        exact iff_of_false (by omega) id
  have hne : (autPrismContractMap a ha (b, σ) u ≠ autPrismContractMap a ha (b, σ) v) ↔ u ≠ v :=
    (autPrismContractMap a ha (b, σ)).injective.ne_iff
  simp only [graphPrismContract, hne, hzero]
  refine and_congr_right fun huv => ?_
  by_cases hu0 : u.val = 0
  · simp [hu0]
  · by_cases hv0 : v.val = 0
    · simp [hv0]
    · simp only [hu0, hv0, false_or]
      have htop : ∀ x : Fin (2 * a - 1), x.val ≠ 0 →
          (((autPrismContractMap a ha (b, σ) x).val < a) ↔ b.xor (decide (x.val < a)) = true) := by
        intro x hx0
        cases b <;> by_cases hx : x.val < a <;>
          simp only [autPrismContractMap, Equiv.coe_fn_mk, hx0, hx, Bool.false_xor, Bool.true_xor,
            decide_true, decide_false, Bool.not_true, Bool.not_false, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        · exact iff_of_true (by have := (σ ⟨x.val - 1, by omega⟩).isLt; omega) trivial
        · exact iff_of_false (by omega) False.elim
        · exact iff_of_false (by omega) False.elim
        · exact iff_of_true (by have := (σ ⟨x.val - a, by omega⟩).isLt; omega) trivial
      have hidx : ∀ x : Fin (2 * a - 1), x.val ≠ 0 →
          (if (autPrismContractMap a ha (b, σ) x).val < a then (autPrismContractMap a ha (b, σ) x).val - 1
           else (autPrismContractMap a ha (b, σ) x).val - a) =
          (σ ⟨if x.val < a then x.val - 1 else x.val - a, by split_ifs <;> omega⟩).val := fun x hx0 => by
        have hxl := x.isLt
        cases b <;> by_cases hx : x.val < a <;> simp only [autPrismContractMap, Equiv.coe_fn_mk, hx0, hx,
          Bool.false_xor, Bool.true_xor, decide_true, decide_false, Bool.not_true, Bool.not_false,
          ↓reduceDIte, ↓reduceIte, Bool.false_eq_true]
        · rw [if_pos (by have := (σ ⟨x.val - 1, by omega⟩).isLt; omega)]; simp
        · rw [if_neg (by omega)]; simp
        · rw [if_neg (by omega)]; simp
        · rw [if_pos (by have := (σ ⟨x.val - a, by omega⟩).isLt; omega)]; simp
      have hsame : ((autPrismContractMap a ha (b, σ) u).val < a) = ((autPrismContractMap a ha (b, σ) v).val < a) ↔
          (u.val < a) = (v.val < a) := by
        simp only [eq_iff_iff, htop u hu0, htop v hv0]
        cases b <;> by_cases h1 : u.val < a <;> by_cases h2 : v.val < a <;> simp [h1, h2]
      have hmate : ∀ x y : Fin (2 * a - 1), x.val ≠ 0 → y.val ≠ 0 →
          ((x.val + a = y.val + 1 ∨ y.val + a = x.val + 1) ↔
           ((x.val < a) ≠ (y.val < a) ∧
            (if x.val < a then x.val - 1 else x.val - a) = (if y.val < a then y.val - 1 else y.val - a))) := by
        intro x y hx0 hy0
        have hxl := x.isLt; have hyl := y.isLt
        by_cases hx : x.val < a <;> by_cases hy : y.val < a <;> simp [hx, hy] <;> omega
      rw [hmate _ _ (mt (hzero u).mp hu0) (mt (hzero v).mp hv0), hmate u v hu0 hv0, hsame,
          hidx u hu0, hidx v hv0]
      constructor
      · rintro (h | ⟨hn, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨(not_congr hsame).mp hn, congrArg Fin.val (σ.injective (Fin.ext he))⟩
      · rintro (h | ⟨hn, he⟩)
        · exact Or.inl h
        · exact Or.inr ⟨(not_congr hsame).mpr hn, by congr 1; exact σ.congr_arg (Fin.ext he)⟩

open scoped Classical in
/-- Cyclic distance-set bound for color-disjoint clique pairs `(K_{a+1}, K_a)` (`a ≥ 3`):
`BadPair.card * (4 * (a+1)! * a!) * C(r*m, m) ≤ Parts.card * descProd(2rm, a) * descProd(2rm, a-1) * r^m`. -/
private lemma card_badParts_disjointPair_le {r m a : ℕ} (hm : 1 ≤ m) (hr : 1 ≤ r) (ha : 3 ≤ a)
    (hm_eq : m = a * a) :
    let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
    (Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
      HasRainbowDisjointPair (cyclicColoring hm π hπ) (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin a)))).card *
      (4 * (a + 1).factorial * a.factorial * (r * m).choose m) ≤
    Parts.card * (descProd (2 * r * m) a * descProd (2 * r * m) (a - 1) * r ^ m) := by
  intro Parts
  have hrm_pos : 0 < r * m := Nat.mul_pos hr hm
  let N := 2 * r * m + 1
  have : NeZero N := ⟨by omega⟩
  let K1 := (⊤ : SimpleGraph (Fin (a + 1)))
  let K2 := (⊤ : SimpleGraph (Fin a))
  let v01 : Fin (a + 1) := ⟨0, by omega⟩
  let v02 : Fin a := ⟨0, by omega⟩
  let I1 := Idist0 (r := r) (m := m) K1 v01
  let I2 := Idist0 (r := r) (m := m) K2 v02
  let dOf (q : ℕ) (f : Fin q → ZMod N) : Finset (Fin (r * m)) :=
    (Finset.univ.filter (fun p : Fin q × Fin q => p.1 ≠ p.2)).image (fun p =>
      let ad := absDist r m (f p.1) (f p.2)
      if h : 0 < ad ∧ ad ≤ r * m then ⟨ad - 1, by omega⟩ else ⟨0, hrm_pos⟩)
  let GoodPairs := (I1 ×ˢ I2).filter (fun g => Disjoint (dOf (a + 1) g.1) (dOf a g.2))
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    HasRainbowDisjointPair (cyclicColoring hm π hπ) K1 K2)
  have hdcard_K : ∀ {q : ℕ} (hq : 1 ≤ q) (f : Fin q → ZMod N), f ∈ Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin q)) ⟨0, by omega⟩ →
      (dOf q f).card = q * (q - 1) / 2 := by
    intro q hq f hf
    rcases (mem_filter.mp hf).2 with ⟨_, hinj, hdist⟩
    let edgeSet : Finset (Sym2 (Fin q)) := (⊤ : SimpleGraph (Fin q)).edgeFinset
    have himg : dOf q f = edgeSet.image (fun e =>
        let ad := absDist r m (f e.out.1) (f e.out.2)
        if h : 0 < ad ∧ ad ≤ r * m then ⟨ad - 1, by omega⟩ else ⟨0, hrm_pos⟩) := by
      ext d; simp only [dOf, mem_image, mem_filter, mem_univ, true_and, edgeSet]
      constructor
      · rintro ⟨⟨u, v⟩, huv, rfl⟩
        refine ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr huv, ?_⟩
        have hq := Quot.out_eq s(u, v)
        change s((Quot.out s(u, v)).1, (Quot.out s(u, v)).2) = s(u, v) at hq
        rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, h2]
        · simp only [h1, h2, absDist_symm]
      · rintro ⟨e, he, rfl⟩
        exact ⟨(e.out.1, e.out.2), SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e ▸ he), rfl⟩
    rw [himg, Finset.card_image_of_injOn]
    · have hh := (⊤ : SimpleGraph (Fin q)).sum_degrees_eq_twice_card_edges
      have hdg : ∀ u : Fin q, (⊤ : SimpleGraph (Fin q)).degree u = q - 1 := fun u => by
        rw [SimpleGraph.degree, show (⊤ : SimpleGraph (Fin q)).neighborFinset u = Finset.univ.erase u by ext w; simp,
            Finset.card_erase_of_mem (mem_univ u), Finset.card_univ, Fintype.card_fin]
      simp_rw [hdg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hh
      exact (Nat.div_eq_of_eq_mul_left (by decide : 0 < 2) (by linarith [hh])).symm
    · intro e1 he1 e2 he2 hdeq
      have h1 : e1.out.1 ≠ e1.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e1 ▸ he1)
      have h2 : e2.out.1 ≠ e2.out.2 := SimpleGraph.mem_edgeFinset.mp (Quot.out_eq e2 ▸ he2)
      have hp1 : 0 < absDist r m (f e1.out.1) (f e1.out.2) :=
        Nat.pos_of_ne_zero (mt (absDist_eq_zero_iff (f e1.out.1) (f e1.out.2)).mp (hinj.ne h1))
      have hp2 : 0 < absDist r m (f e2.out.1) (f e2.out.2) :=
        Nat.pos_of_ne_zero (mt (absDist_eq_zero_iff (f e2.out.1) (f e2.out.2)).mp (hinj.ne h2))
      have hl1 : absDist r m (f e1.out.1) (f e1.out.2) ≤ r * m := absDist_le_rm _ _
      have hl2 : absDist r m (f e2.out.1) (f e2.out.2) ≤ r * m := absDist_le_rm _ _
      simp only [hp1, hl1, hp2, hl2, and_self, ↓reduceDIte, Fin.mk.injEq] at hdeq
      have had_eq : absDist r m (f e1.out.1) (f e1.out.2) = absDist r m (f e2.out.1) (f e2.out.2) := by omega
      have hs := hdist _ _ _ _ h1 h2 had_eq
      rw [← Quot.out_eq e1, ← Quot.out_eq e2]; exact hs
  -- Key helper: D_N × Sym(q) acts freely on rainbow embeddings of K_q (`q ≥ 3`) into `ZMod N`, mapping into `Idist0`
  have hnorm_card : ∀ {q : ℕ} (hq : 3 ≤ q) (g : Fin q → ZMod N)
      (hginj : Function.Injective g)
      (hgdist : ∀ ⦃u1 v1 u2 v2 : Fin q⦄, u1 ≠ v1 → u2 ≠ v2 → absDist r m (g u1) (g v1) = absDist r m (g u2) (g v2) → s(u1, v1) = s(u2, v2)),
      (Finset.univ.filter (fun p : Bool × Equiv.Perm (Fin q) => True)).card ≤
      ((Idist0 (r := r) (m := m) (⊤ : SimpleGraph (Fin q)) ⟨0, by omega⟩).filter (fun h => dOf q h = dOf q g)).card := by
    intro q hq g hginj hgdist
    let act (p : Bool × Equiv.Perm (Fin q)) : Fin q → ZMod N := fun i =>
      let w := if p.1 then -(g (p.2 i)) else g (p.2 i)
      let w0 := if p.1 then -(g (p.2 ⟨0, by omega⟩)) else g (p.2 ⟨0, by omega⟩)
      w - w0
    have hact_ad : ∀ p u v, absDist r m (act p u) (act p v) = absDist r m (g (p.2 u)) (g (p.2 v)) := fun p u v => by
      have h1 := absDist_dihedralAct (r := r) (m := m) (p.1, -(if p.1 then -(g (p.2 ⟨0, by omega⟩)) else g (p.2 ⟨0, by omega⟩)))
        (g (p.2 u)) (g (p.2 v))
      cases hp : p.1 <;> simpa [act, dihedralAct, sub_eq_add_neg, hp, add_comm] using h1
    refine Finset.card_le_card_of_injOn act ?_ ?_
    · intro p _
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, ?_⟩
      · dsimp [act]; simp
      · intro i j heq; apply p.2.injective; apply hginj
        have h0 : (if p.1 then -(g (p.2 i)) else g (p.2 i)) = (if p.1 then -(g (p.2 j)) else g (p.2 j)) :=
          sub_left_inj.mp heq
        cases hp : p.1 <;> simp only [hp, Bool.false_eq_true, ↓reduceIte, neg_inj] at h0 <;> exact h0
      · intro u1 v1 u2 v2 h1 h2 had
        rw [hact_ad, hact_ad] at had
        rcases Sym2.eq_iff.mp (hgdist (p.2.injective.ne h1) (p.2.injective.ne h2) had) with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · exact Sym2.eq_iff.mpr (Or.inl ⟨p.2.injective e1, p.2.injective e2⟩)
        · exact Sym2.eq_iff.mpr (Or.inr ⟨p.2.injective e1, p.2.injective e2⟩)
      · ext d; simp only [dOf, mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨u, v⟩, huv, rfl⟩; exact ⟨(p.2 u, p.2 v), p.2.injective.ne huv, by simp only [hact_ad]⟩
        · rintro ⟨⟨u, v⟩, huv, rfl⟩; exact ⟨(p.2.symm u, p.2.symm v), p.2.symm.injective.ne huv, by simp only [hact_ad, Equiv.apply_symm_apply]⟩
    · intro p1 _ p2 _ heq
      -- Since q ≥ 3, K_q has max degree ≥ 2 so p1 = p2 by D_N trivial stabilizer!
      have h0_eq : p1.2 ⟨0, by omega⟩ = p2.2 ⟨0, by omega⟩ := by
        by_contra hne
        -- Consider images of any pair (u, v)
        have hsame_d : ∀ u v, absDist r m (g (p1.2 u)) (g (p1.2 v)) = absDist r m (g (p2.2 u)) (g (p2.2 v)) := fun u v => by
          rw [← hact_ad p1 u v, ← hact_ad p2 u v, heq]
        -- Pick two distinct indices u1, u2 ≠ 0; both edges {0, u1} and {0, u2} share vertex p1.2 0 → p1.2 0 = p2.2 0!
        have hs1 := hgdist (p1.2.injective.ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1) : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩))
          (p2.2.injective.ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1) : (⟨0, by omega⟩ : Fin q) ≠ ⟨1, by omega⟩)) (hsame_d ⟨0, by omega⟩ ⟨1, by omega⟩)
        have hs2 := hgdist (p1.2.injective.ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) : (⟨0, by omega⟩ : Fin q) ≠ ⟨2, by omega⟩))
          (p2.2.injective.ne (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2) : (⟨0, by omega⟩ : Fin q) ≠ ⟨2, by omega⟩)) (hsame_d ⟨0, by omega⟩ ⟨2, by omega⟩)
        rcases Sym2.eq_iff.mp hs1 with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact hne e1
        · rcases Sym2.eq_iff.mp hs2 with ⟨f1, _⟩ | ⟨f1, _⟩
          · exact hne f1
          · exact (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2) : (⟨1, by omega⟩ : Fin q) ≠ ⟨2, by omega⟩) (p2.2.injective (e1.symm.trans f1))
      have hperm_eq : p1.2 = p2.2 := by
        ext u; by_cases hu : u = ⟨0, by omega⟩
        · subst hu; exact congrArg Fin.val h0_eq
        · have hsame_d : ∀ x y, absDist r m (g (p1.2 x)) (g (p1.2 y)) = absDist r m (g (p2.2 x)) (g (p2.2 y)) := fun x y => by
            rw [← hact_ad p1 x y, ← hact_ad p2 x y, heq]
          have hs := hgdist (p1.2.injective.ne hu) (p2.2.injective.ne hu) (hsame_d u ⟨0, by omega⟩)
          rcases Sym2.eq_iff.mp hs with ⟨e1, _⟩ | ⟨e1, e2⟩
          · exact congrArg Fin.val e1
          · exact absurd (p1.2.injective (e1.trans h0_eq.symm)) hu
      have hb_eq : p1.1 = p2.1 := by
        by_contra hne
        have h1 := congrFun heq ⟨1, by omega⟩
        dsimp [act] at h1; rw [hperm_eq] at h1
        have hdiff : g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩) ≠ 0 :=
          sub_ne_zero.mpr (hginj.ne (p2.2.injective.ne (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0))))
        cases hb1 : p1.1 <;> cases hb2 : p2.1 <;> simp [hb1, hb2] at hne h1
        · have h2 : (2 : ZMod N) * (g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩)) = 0 := by
            have : g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩) = -(g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩)) := by
              linear_combination h1
            linear_combination this
          have h2_inv : IsUnit (((2 : ℕ) : ZMod N)) := by
            rw [ZMod.isUnit_iff_coprime]
            have : N = 2 * (r * m) + 1 := by ring
            rw [this]; simp [Nat.coprime_comm]
          exact hdiff (h2_inv.mul_left_cancel (by simpa using h2))
        · have h2 : (2 : ZMod N) * (g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩)) = 0 := by
            have : g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩) = -(g (p2.2 ⟨1, by omega⟩) - g (p2.2 ⟨0, by omega⟩)) := by
              linear_combination -h1
            linear_combination this
          have h2_inv : IsUnit (((2 : ℕ) : ZMod N)) := by
            rw [ZMod.isUnit_iff_coprime]
            have : N = 2 * (r * m) + 1 := by ring
            rw [this]; simp [Nat.coprime_comm]
          exact hdiff (h2_inv.mul_left_cancel (by simpa using h2))
      exact Prod.ext hb_eq hperm_eq
  -- Double count (π, (g₁, g₂)) ∈ Bad × GoodPairs with π injective on dOf g₁ ∪ dOf g₂
  let Triples := (Parts ×ˢ GoodPairs).filter (fun x => Set.InjOn x.1 ((dOf (a + 1) x.2.1 ∪ dOf a x.2.2 : Finset _) : Set (Fin (r * m))))
  have hlo : Bad.card * (4 * (a + 1).factorial * a.factorial) ≤ Triples.card := by
    have hfib : Triples.card ≥ ∑ π ∈ Bad, (GoodPairs.filter (fun g => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m))))).card := by
      rw [show ∑ π ∈ Bad, _ = ((Bad ×ˢ GoodPairs).filter (fun x => Set.InjOn x.1 ((dOf (a + 1) x.2.1 ∪ dOf a x.2.2 : Finset _) : Set (Fin (r * m))))).card by
        simp_rw [Finset.card_filter, Finset.sum_product]]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product (Finset.filter_subset _ _) Subset.rfl))
    refine le_trans ?_ hfib
    calc Bad.card * (4 * (a + 1).factorial * a.factorial)
        = ∑ _π ∈ Bad, (4 * (a + 1).factorial * a.factorial) := by simp
      _ ≤ _ := Finset.sum_le_sum fun π hπ => ?_
    rcases mem_filter.mp hπ with ⟨hπP, hπb, f₁, f₂, h1r, h2r, hdisj⟩
    let z₁ (i : Fin (a + 1)) : ZMod N := ((f₁ i).val : ZMod N)
    let z₂ (i : Fin a) : ZMod N := ((f₂ i).val : ZMod N)
    have hz1_inj : Function.Injective z₁ := fun i j h => f₁.injective (Fin.ext (by
      have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f₁ i).isLt, ZMod.val_natCast_of_lt (f₁ j).isLt] at this))
    have hz2_inj : Function.Injective z₂ := fun i j h => f₂.injective (Fin.ext (by
      have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt (f₂ i).isLt, ZMod.val_natCast_of_lt (f₂ j).isLt] at this))
    have hcc : ∀ x y : Fin N, x ≠ y →
        (cyclicColoring hm π hπb).color x y =
        π (if h : 0 < absDist r m (x.val : ZMod N) (y.val : ZMod N) ∧ absDist r m (x.val : ZMod N) (y.val : ZMod N) ≤ r * m
           then ⟨absDist r m (x.val : ZMod N) (y.val : ZMod N) - 1, by omega⟩ else ⟨0, hrm_pos⟩) := fun x y hxy => by
      have hz : (x.val : ZMod N) ≠ (y.val : ZMod N) := fun h => hxy (Fin.ext (by
        have := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt x.isLt, ZMod.val_natCast_of_lt y.isLt] at this))
      have hp : 0 < absDist r m (x.val : ZMod N) (y.val : ZMod N) :=
        Nat.pos_of_ne_zero (mt (absDist_eq_zero_iff (x.val : ZMod N) (y.val : ZMod N)).mp hz)
      have hl : absDist r m (x.val : ZMod N) (y.val : ZMod N) ≤ r * m := absDist_le_rm _ _
      simp only [cyclicColoring, hp, hl, and_self, ↓reduceDIte]
    have hz1_dist : ∀ ⦃u1 v1 u2 v2 : Fin (a + 1)⦄, u1 ≠ v1 → u2 ≠ v2 →
        absDist r m (z₁ u1) (z₁ v1) = absDist r m (z₁ u2) (z₁ v2) → s(u1, v1) = s(u2, v2) := fun u1 v1 u2 v2 h1 h2 had =>
      h1r h1 h2 (by
        rw [hcc (f₁ u1) (f₁ v1) (f₁.injective.ne h1), hcc (f₁ u2) (f₁ v2) (f₁.injective.ne h2)]
        congr 1; simp only [z₁] at had; simp only [had])
    have hz2_dist : ∀ ⦃u1 v1 u2 v2 : Fin a⦄, u1 ≠ v1 → u2 ≠ v2 →
        absDist r m (z₂ u1) (z₂ v1) = absDist r m (z₂ u2) (z₂ v2) → s(u1, v1) = s(u2, v2) := fun u1 v1 u2 v2 h1 h2 had =>
      h2r h1 h2 (by
        rw [hcc (f₂ u1) (f₂ v1) (f₂.injective.ne h1), hcc (f₂ u2) (f₂ v2) (f₂.injective.ne h2)]
        congr 1; simp only [z₂] at had; simp only [had])
    have hd_disj : Disjoint (dOf (a + 1) z₁) (dOf a z₂) := by
      rw [Finset.disjoint_left]; intro d h1 h2
      rcases mem_image.mp h1 with ⟨⟨u1, v1⟩, hne1, rfl⟩
      rcases mem_image.mp h2 with ⟨⟨u2, v2⟩, hne2, hdeq⟩
      have hc := congrArg π hdeq.symm
      exact hdisj (mem_filter.mp hne1).2 (mem_filter.mp hne2).2 (by
        rw [hcc (f₁ u1) (f₁ v1) (f₁.injective.ne (mem_filter.mp hne1).2),
            hcc (f₂ u2) (f₂ v2) (f₂.injective.ne (mem_filter.mp hne2).2)]; exact hc)
    let F1 := I1.filter (fun h => dOf (a + 1) h = dOf (a + 1) z₁)
    let F2 := I2.filter (fun h => dOf a h = dOf a z₂)
    have hF1 : 2 * (a + 1).factorial ≤ F1.card := by
      have := hnorm_card (by omega) z₁ hz1_inj hz1_dist
      simpa [F1, I1, K1, v01, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm] using this
    have hF2 : 2 * a.factorial ≤ F2.card := by
      have := hnorm_card ha z₂ hz2_inj hz2_dist
      simpa [F2, I2, K2, v02, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm] using this
    have hsub : F1 ×ˢ F2 ⊆ GoodPairs.filter (fun g => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m)))) := by
      intro ⟨g1, g2⟩ hg
      rcases mem_product.mp hg with ⟨hg1, hg2⟩
      have hd1 : dOf (a + 1) g1 = dOf (a + 1) z₁ := (mem_filter.mp hg1).2
      have hd2 : dOf a g2 = dOf a z₂ := (mem_filter.mp hg2).2
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hg1).1, (mem_filter.mp hg2).1⟩, by rw [hd1, hd2]; exact hd_disj⟩, ?_⟩
      rw [hd1, hd2]
      intro d1 hd1m d2 hd2m hpeq
      have hinj_z1 : ∀ x1 ∈ dOf (a + 1) z₁, ∀ x2 ∈ dOf (a + 1) z₁, π x1 = π x2 → x1 = x2 := fun x1 hx1 x2 hx2 hp => by
        rcases mem_image.mp hx1 with ⟨⟨u1, v1⟩, hne1, rfl⟩
        rcases mem_image.mp hx2 with ⟨⟨u2, v2⟩, hne2, rfl⟩
        have hs := h1r (mem_filter.mp hne1).2 (mem_filter.mp hne2).2 (by
          rw [hcc (f₁ u1) (f₁ v1) (f₁.injective.ne (mem_filter.mp hne1).2),
              hcc (f₁ u2) (f₁ v2) (f₁.injective.ne (mem_filter.mp hne2).2)]; exact hp)
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> dsimp only at e1 e2 <;> simp only [e1, e2, absDist_symm]
      have hinj_z2 : ∀ x1 ∈ dOf a z₂, ∀ x2 ∈ dOf a z₂, π x1 = π x2 → x1 = x2 := fun x1 hx1 x2 hx2 hp => by
        rcases mem_image.mp hx1 with ⟨⟨u1, v1⟩, hne1, rfl⟩
        rcases mem_image.mp hx2 with ⟨⟨u2, v2⟩, hne2, rfl⟩
        have hs := h2r (mem_filter.mp hne1).2 (mem_filter.mp hne2).2 (by
          rw [hcc (f₂ u1) (f₂ v1) (f₂.injective.ne (mem_filter.mp hne1).2),
              hcc (f₂ u2) (f₂ v2) (f₂.injective.ne (mem_filter.mp hne2).2)]; exact hp)
        rcases Sym2.eq_iff.mp hs with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> dsimp only at e1 e2 <;> simp only [e1, e2, absDist_symm]
      rcases mem_union.mp hd1m with h1' | h1' <;> rcases mem_union.mp hd2m with h2' | h2'
      · exact hinj_z1 d1 h1' d2 h2' hpeq
      · exfalso
        rcases mem_image.mp h1' with ⟨⟨u1, v1⟩, hne1, rfl⟩
        rcases mem_image.mp h2' with ⟨⟨u2, v2⟩, hne2, rfl⟩
        exact hdisj (mem_filter.mp hne1).2 (mem_filter.mp hne2).2 (by
          rw [hcc (f₁ u1) (f₁ v1) (f₁.injective.ne (mem_filter.mp hne1).2),
              hcc (f₂ u2) (f₂ v2) (f₂.injective.ne (mem_filter.mp hne2).2)]; exact hpeq)
      · exfalso
        rcases mem_image.mp h1' with ⟨⟨u1, v1⟩, hne1, rfl⟩
        rcases mem_image.mp h2' with ⟨⟨u2, v2⟩, hne2, rfl⟩
        exact hdisj (mem_filter.mp hne2).2 (mem_filter.mp hne1).2 (by
          rw [hcc (f₁ u2) (f₁ v2) (f₁.injective.ne (mem_filter.mp hne2).2),
              hcc (f₂ u1) (f₂ v1) (f₂.injective.ne (mem_filter.mp hne1).2)]; exact hpeq.symm)
      · exact hinj_z2 d1 h1' d2 h2' hpeq
    calc 4 * (a + 1).factorial * a.factorial = (2 * (a + 1).factorial) * (2 * a.factorial) := by ring
      _ ≤ F1.card * F2.card := Nat.mul_le_mul hF1 hF2
      _ = (F1 ×ˢ F2).card := (Finset.card_product F1 F2).symm
      _ ≤ _ := Finset.card_le_card hsub
  have hhi : Triples.card * (r * m).choose m ≤
      Parts.card * (I1.card * I2.card * r ^ m) := by
    have hfib : Triples.card = ∑ g ∈ GoodPairs, (Parts.filter (fun π => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m))))).card := by
      simp only [Triples, Finset.card_filter, Finset.sum_product_right]
    rw [hfib, Finset.sum_mul]
    calc ∑ g ∈ GoodPairs, (Parts.filter (fun π => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m))))).card * (r * m).choose m
        ≤ ∑ _g ∈ GoodPairs, Parts.card * r ^ m := Finset.sum_le_sum fun g hg => by
            rcases mem_filter.mp hg with ⟨hgp, hdisj⟩
            rcases mem_product.mp hgp with ⟨hg1, hg2⟩
            have hcD : (dOf (a + 1) g.1 ∪ dOf a g.2).card = m := by
              rw [Finset.card_union_of_disjoint hdisj, hdcard_K (by omega) g.1 hg1, hdcard_K (by omega) g.2 hg2]
              have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self (a + 1)).two_dvd
              have h2 := Nat.mul_div_cancel' (Nat.even_mul_pred_self a).two_dvd
              simp only [Nat.add_sub_cancel] at h1 ⊢
              have hsum : (a + 1) * a + a * (a - 1) = 2 * (a * a) := by
                cases a with | zero => simp | succ b => simp; ring
              rw [hm_eq]; omega
            have hbound := card_parts_inj_on_finset_le hr (dOf (a + 1) g.1 ∪ dOf a g.2) (by rw [hcD])
            dsimp only at hbound; rw [hcD, Nat.choose_self, mul_one] at hbound
            have heqP : Parts = @Finset.filter _ (IsBalancedCyclicPartition r m) (Classical.decPred _) Finset.univ := by
              ext x; simp [Parts]
            have heqF : (Parts.filter (fun π => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m))))) =
                @Finset.filter _ (fun π => Set.InjOn π ((dOf (a + 1) g.1 ∪ dOf a g.2 : Finset _) : Set (Fin (r * m))))
                  (Classical.decPred _) (@Finset.filter _ (IsBalancedCyclicPartition r m) (Classical.decPred _) Finset.univ) := by
              ext x; simp [Parts]
            rw [heqF, heqP]; exact hbound
      _ = GoodPairs.card * (Parts.card * r ^ m) := by simp
      _ ≤ (I1.card * I2.card) * (Parts.card * r ^ m) :=
          Nat.mul_le_mul_right _ ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_product I1 I2))
      _ = Parts.card * (I1.card * I2.card * r ^ m) := by ring
  calc Bad.card * (4 * (a + 1).factorial * a.factorial * (r * m).choose m)
      = (Bad.card * (4 * (a + 1).factorial * a.factorial)) * (r * m).choose m := by ring
    _ ≤ Triples.card * (r * m).choose m := Nat.mul_le_mul_right _ hlo
    _ ≤ Parts.card * (I1.card * I2.card * r ^ m) := hhi
    _ ≤ Parts.card * (descProd (2 * r * m) a * descProd (2 * r * m) (a - 1) * r ^ m) := by
        apply Nat.mul_le_mul_left; apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul (by simpa using card_Idist0_le_descProd (r := r) (m := m) K1 v01)
          (by simpa using card_Idist0_le_descProd (r := r) (m := m) K2 v02)

/-- Exact `decide +kernel` check for Prism `K_15 □ K_2` (`a = 15, m = 225, r = 4, N = 1801`).
Uses `prodRangeFast` exclusively — ZERO `Nat.choose` evaluation in kernel! -/
private lemma prism15_int_ok :
    prodRangeFast 1772 29 * prodRangeFast 1 16 * 4 ^ 225 * prodRangeFast 1 225 +
    prodRangeFast 1773 28 * 15 * prodRangeFast 1 16 * 676 * 4 ^ 224 * prodRangeFast 1 225 +
    prodRangeFast 1786 15 * prodRangeFast 1787 14 * 4 ^ 225 * prodRangeFast 1 225 <
    4 * prodRangeFast 1 16 * prodRangeFast 1 15 * prodRangeFast 676 225 := by
  decide +kernel

private lemma p4_225_le :
    (∏ j ∈ Finset.Ico (1 : ℕ) 4, ((4 - 1 : ℚ) * 225 + j) / ((4 : ℚ) * 225 + j)) ≤ 43 / 100 := by
  norm_num [Finset.prod_Ico_succ_top]

/-- Rational prism bound helper: `t1(a) + t2(a) + t3(a) < 1` for all `a ≥ 15` (`r = 4`). -/
private lemma prism_terms_lt_one_ge_15 (a : ℕ) (ha : 15 ≤ a) :
    let m := a * a
    let t1 := (descProd (8 * m) (2 * a - 1) : ℚ) / (4 * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))
    let t2 := (descProd (8 * m) (2 * a - 2) : ℚ) / (4 * (a - 1).factorial) * (m * (4 : ℚ) ^ (m - 1) / ((4 * m).choose (m - 1) : ℚ))
    let t3 := (descProd (8 * m) a : ℚ) * (descProd (8 * m) (a - 1) : ℚ) / (4 * (a + 1).factorial * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))
    t1 + t2 + t3 < 1 := by
  have hm_choose_rel : ∀ m : ℕ, 1 ≤ m →
      (m : ℚ) * (4 : ℚ) ^ (m - 1) / ((4 * m).choose (m - 1) : ℚ) =
      ((3 * m + 1 : ℚ) / 4) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) := fun m hm => by
    have hnat : (4 * m).choose (m - 1) * (3 * m + 1) = (4 * m).choose m * m := by
      have h1 := Nat.choose_succ_right_eq (4 * m) (m - 1)
      rw [show m - 1 + 1 = m by omega, show 4 * m - (m - 1) = 3 * m + 1 by omega] at h1
      exact h1.symm
    have hq : ((4 * m).choose (m - 1) : ℚ) * (3 * m + 1) = ((4 * m).choose m : ℚ) * m := by exact_mod_cast hnat
    have hp1 : (0 : ℚ) < ((4 * m).choose (m - 1) : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m - 1 ≤ 4 * m)
    have hp2 : (0 : ℚ) < ((4 * m).choose m : ℚ) := by exact_mod_cast Nat.choose_pos (by omega : m ≤ 4 * m)
    have h4 : (4 : ℚ) ^ m = 4 * (4 : ℚ) ^ (m - 1) := by
      cases m with | zero => omega | succ m' => rw [pow_succ']; simp
    field_simp [hp1.ne', hp2.ne']
    rw [h4]; linear_combination -4 * (4 : ℚ) ^ (m - 1) * hq
  -- Universal step bound: for each term i ∈ {1, 2, 3}, term(a+1) ≤ term(a) for all a ≥ 15!
  have hcap_lt : ∀ k : ℕ, 15 ≤ k →
      (256 : ℚ) * 729 * ((k + 1 : ℚ) ^ 3) * (43 / 100 : ℚ) ^ (2 * k + 1) < 1 := by
    intro k hk; induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hratio : ((k + 2 : ℚ) / (k + 1 : ℚ)) ^ 3 * (43 / 100 : ℚ) ^ 2 ≤ 1 := by
        have hle : (k + 2 : ℚ) / (k + 1 : ℚ) ≤ 17 / 16 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (15 : ℚ) ≤ k := by exact_mod_cast hk
          linarith
        calc ((k + 2 : ℚ) / (k + 1 : ℚ)) ^ 3 * (43 / 100 : ℚ) ^ 2
            ≤ (17 / 16 : ℚ) ^ 3 * (43 / 100 : ℚ) ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 3) (by norm_num)
          _ ≤ 1 := by norm_num
      have heq : (256 : ℚ) * 729 * ((k + 2 : ℚ) ^ 3) * (43 / 100 : ℚ) ^ (2 * (k + 1) + 1) =
          ((256 : ℚ) * 729 * ((k + 1 : ℚ) ^ 3) * (43 / 100 : ℚ) ^ (2 * k + 1)) *
          (((k + 2 : ℚ) / (k + 1 : ℚ)) ^ 3 * (43 / 100 : ℚ) ^ 2) := by
        have hne : (k + 1 : ℚ) ≠ 0 := by positivity
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]; field_simp [hne]
      rw [show ((k + 1 : ℕ) : ℚ) + 1 = (k : ℚ) + 2 by push_cast; ring, heq]
      exact (mul_le_of_le_one_right (by positivity) hratio).trans_lt ih
  -- Base a = 15
  have hbase :
      (descProd (8 * (15 * 15)) (2 * 15 - 1) : ℚ) / (4 * (15 : ℕ).factorial) * ((4 : ℚ) ^ (15 * 15) / ((4 * (15 * 15)).choose (15 * 15) : ℚ)) +
      (descProd (8 * (15 * 15)) (2 * 15 - 2) : ℚ) / (4 * (15 - 1).factorial) * ((15 * 15 : ℕ) * (4 : ℚ) ^ (15 * 15 - 1) / ((4 * (15 * 15)).choose (15 * 15 - 1) : ℚ)) +
      (descProd (8 * (15 * 15)) 15 : ℚ) * (descProd (8 * (15 * 15)) (15 - 1) : ℚ) / (4 * (15 + 1).factorial * (15 : ℕ).factorial) * ((4 : ℚ) ^ (15 * 15) / ((4 * (15 * 15)).choose (15 * 15) : ℚ)) < 1 := by
    have hch : (900 : ℕ).choose 225 * (225 : ℕ).factorial = prodRangeFast 676 225 := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose, ← descProd_eq_descFactorial (by decide),
          ← prodRangeFast_eq_descProd 900 225 (by decide)]
    have h29 : descProd 1800 29 = prodRangeFast 1772 29 := (prodRangeFast_eq_descProd 1800 29 (by decide)).symm
    have h28 : descProd 1800 28 = prodRangeFast 1773 28 := (prodRangeFast_eq_descProd 1800 28 (by decide)).symm
    have h15 : descProd 1800 15 = prodRangeFast 1786 15 := (prodRangeFast_eq_descProd 1800 15 (by decide)).symm
    have h14 : descProd 1800 14 = prodRangeFast 1787 14 := (prodRangeFast_eq_descProd 1800 14 (by decide)).symm
    have hf16 : (16 : ℕ).factorial = prodRangeFast 1 16 := (prodRangeFast_one_eq_factorial 16).symm
    have hf15 : (15 : ℕ).factorial = prodRangeFast 1 15 := (prodRangeFast_one_eq_factorial 15).symm
    have hf225 : (225 : ℕ).factorial = prodRangeFast 1 225 := (prodRangeFast_one_eq_factorial 225).symm
    rw [hm_choose_rel 225 (by decide)]
    have hnat_eq := prism15_int_ok
    set N1772 : ℕ := prodRangeFast 1772 29
    set N1773 : ℕ := prodRangeFast 1773 28
    set N1786 : ℕ := prodRangeFast 1786 15
    set N1787 : ℕ := prodRangeFast 1787 14
    set NF14 : ℕ := (14 : ℕ).factorial
    set NF15 : ℕ := prodRangeFast 1 15
    set NF16 : ℕ := prodRangeFast 1 16
    set NF225 : ℕ := prodRangeFast 1 225
    set N676 : ℕ := prodRangeFast 676 225
    set NC900 : ℕ := (900 : ℕ).choose 225
    have hq_ok : (N1772 : ℚ) * NF16 * 4 ^ 225 * NF225 +
        (N1773 : ℚ) * 15 * NF16 * 676 * 4 ^ 224 * NF225 +
        (N1786 : ℚ) * N1787 * 4 ^ 225 * NF225 <
        4 * (NF16 : ℚ) * NF15 * N676 := by
      have hlt : ((N1772 * NF16 * 4 ^ 225 * NF225 +
        N1773 * 15 * NF16 * 676 * 4 ^ 224 * NF225 +
        N1786 * N1787 * 4 ^ 225 * NF225 : ℕ) : ℚ) < ((4 * NF16 * NF15 * N676 : ℕ) : ℚ) :=
        Nat.cast_lt.mpr hnat_eq
      push_cast at hlt
      exact hlt
    have hf15_eq : (15 : ℕ).factorial = 15 * (14 : ℕ).factorial := Nat.factorial_succ 14
    have hch_q' : (NC900 : ℚ) * (NF225 : ℚ) = (N676 : ℚ) := by
      have h := congrArg (Nat.cast (R := ℚ)) (show NC900 * NF225 = N676 by
        rw [← hf225]; exact hch)
      simpa only [Nat.cast_mul] using h
    have hf15_q' : ((15 : ℕ).factorial : ℚ) = (NF15 : ℚ) := congrArg (Nat.cast (R := ℚ)) hf15
    have hf16_q' : ((16 : ℕ).factorial : ℚ) = (NF16 : ℚ) := congrArg (Nat.cast (R := ℚ)) hf16
    have hp_ch : (0 : ℚ) < (NC900 : ℚ) := Nat.cast_pos.mpr (Nat.choose_pos (by decide : 225 ≤ 900))
    have hp_f14 : (0 : ℚ) < (NF14 : ℚ) := Nat.cast_pos.mpr (Nat.factorial_pos 14)
    have hp_f15 : (0 : ℚ) < (NF15 : ℚ) := by rw [← hf15_q']; exact Nat.cast_pos.mpr (Nat.factorial_pos 15)
    have hp_f16 : (0 : ℚ) < (NF16 : ℚ) := by rw [← hf16_q']; exact Nat.cast_pos.mpr (Nat.factorial_pos 16)
    have hp_p225 : (0 : ℚ) < (NF225 : ℚ) := by
      have h : (NF225 : ℚ) = ((225 : ℕ).factorial : ℚ) := congrArg (Nat.cast (R := ℚ)) hf225.symm
      rw [h]; exact Nat.cast_pos.mpr (Nat.factorial_pos 225)
    simp only [show 15 * 15 = 225 by decide, show 8 * 225 = 1800 by decide,
      show 2 * 15 - 1 = 29 by decide, show 2 * 15 - 2 = 28 by decide, show 15 - 1 = 14 by decide,
      show 15 + 1 = 16 by decide, h29, h28, h15, h14]
    rw [show (3 * ((225 : ℕ) : ℚ) + 1) / 4 = (676 : ℚ) / 4 by norm_num]
    change (N1772 : ℚ) / (4 * ((15 : ℕ).factorial : ℚ)) * (4 ^ 225 / (NC900 : ℚ)) +
        (N1773 : ℚ) / (4 * (NF14 : ℚ)) * (676 / 4 * (4 ^ 225 / (NC900 : ℚ))) +
        (N1786 : ℚ) * (N1787 : ℚ) / (4 * ((16 : ℕ).factorial : ℚ) * ((15 : ℕ).factorial : ℚ)) * (4 ^ 225 / (NC900 : ℚ)) < 1
    rw [hf15_q', hf16_q']
    have hf14_q : (NF15 : ℚ) = 15 * (NF14 : ℚ) := by
      rw [← hf15_q']
      have h := congrArg (Nat.cast (R := ℚ)) hf15_eq
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using h
    have h4_eq : (4 : ℚ) ^ 225 = 4 * (4 : ℚ) ^ 224 := by
      rw [show (225 : ℕ) = 224 + 1 by decide, pow_succ]; ring
    have hD_pos : (0 : ℚ) < 4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ) :=
      mul_pos (mul_pos (mul_pos (mul_pos (by norm_num) hp_f16) hp_f15) hp_ch) hp_p225
    have hmul_lhs : ((N1772 : ℚ) / (4 * (NF15 : ℚ)) * (4 ^ 225 / (NC900 : ℚ)) +
        (N1773 : ℚ) / (4 * (NF14 : ℚ)) * (676 / 4 * (4 ^ 225 / (NC900 : ℚ))) +
        (N1786 : ℚ) * (N1787 : ℚ) / (4 * (NF16 : ℚ) * (NF15 : ℚ)) * (4 ^ 225 / (NC900 : ℚ))) *
        (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) <
        1 * (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) := by
      have ht1 : (N1772 : ℚ) / (4 * (NF15 : ℚ)) * (4 ^ 225 / (NC900 : ℚ)) *
          (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) =
          (N1772 : ℚ) * (NF16 : ℚ) * 4 ^ 225 * (NF225 : ℚ) := by
        field_simp [hp_ch.ne', hp_f15.ne']
      have ht2 : (N1773 : ℚ) / (4 * (NF14 : ℚ)) * (676 / 4 * (4 ^ 225 / (NC900 : ℚ))) *
          (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) =
          (N1773 : ℚ) * 15 * (NF16 : ℚ) * 676 * 4 ^ 224 * (NF225 : ℚ) := by
        rw [hf14_q, h4_eq]; field_simp [hp_ch.ne', hp_f14.ne']
      have ht3 : (N1786 : ℚ) * (N1787 : ℚ) / (4 * (NF16 : ℚ) * (NF15 : ℚ)) * (4 ^ 225 / (NC900 : ℚ)) *
          (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) =
          (N1786 : ℚ) * (N1787 : ℚ) * 4 ^ 225 * (NF225 : ℚ) := by
        field_simp [hp_ch.ne', hp_f15.ne', hp_f16.ne']
      have hR : 1 * (4 * (NF16 : ℚ) * (NF15 : ℚ) * (NC900 : ℚ) * (NF225 : ℚ)) =
          4 * (NF16 : ℚ) * (NF15 : ℚ) * (N676 : ℚ) := by
        rw [one_mul, mul_assoc (4 * (NF16 : ℚ) * (NF15 : ℚ)), hch_q']
      rw [add_mul, add_mul, ht1, ht2, ht3, hR]; exact hq_ok
    exact lt_of_mul_lt_mul_right hmul_lhs hD_pos.le
  -- Induction on a ≥ 15: each of t1, t2, t3 is strictly non-increasing!
  have hdesc_ratio : ∀ (k d : ℕ), 15 ≤ k → d ≤ 2 * k →
      (descProd (8 * (k + 1) * (k + 1)) d : ℚ) ≤ 729 * (descProd (8 * k * k) d : ℚ) := by
    intro k d hk hd
    have hprod_le : (descProd (8 * (k + 1) * (k + 1)) d : ℚ) ≤
        ((k + 3 : ℚ) / k) ^ d * (descProd (8 * k * k) d : ℚ) := by
      unfold descProd; rw [prodInterval_eq_prod, prodInterval_eq_prod]; push_cast
      have : ((k + 3 : ℚ) / k) ^ d = ∏ _j ∈ Finset.range d, ((k + 3 : ℚ) / k) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [this, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
      have hjl := mem_range.mp hj
      have hkq : (0 : ℚ) < k := by positivity
      have hk_lin : (8 * (k + 1) * (k + 1) + 1 - d + j : ℕ) * k ≤
          (k + 3) * (8 * k * k + 1 - d + j) := by
        have hdj_le : d - 1 - j ≤ d := by omega
        have hd_le1 : d - 1 - j ≤ 8 * (k + 1) * (k + 1) := by have := Nat.le_mul_self (k + 1); nlinarith only [hk, hd, hdj_le, this]
        have hd_le2 : d - 1 - j ≤ 8 * k * k := by have := Nat.le_mul_self k; nlinarith only [hk, hd, hdj_le, this]
        have h1 : 8 * (k + 1) * (k + 1) + 1 - d + j = 8 * (k + 1) * (k + 1) - (d - 1 - j) := by
          have : d ≤ 8 * (k + 1) * (k + 1) := by have := Nat.le_mul_self (k + 1); nlinarith only [hk, hd, this]
          have : 1 + j ≤ d := by omega
          omega
        have h2 : 8 * k * k + 1 - d + j = 8 * k * k - (d - 1 - j) := by
          have : d ≤ 8 * k * k := by have := Nat.le_mul_self k; nlinarith only [hk, hd, this]
          have : 1 + j ≤ d := by omega
          omega
        rw [h1, h2]
        zify [hd_le1, hd_le2]
        have hk_z : (15 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
        have hc_z : ((d - 1 - j : ℕ) : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast (by omega : d - 1 - j ≤ 2 * k)
        have hdiff : ((k : ℤ) + 3) * (8 * (k : ℤ) * (k : ℤ) - ↑(d - 1 - j)) -
            (8 * ((k : ℤ) + 1) * ((k : ℤ) + 1) - ↑(d - 1 - j)) * (k : ℤ) =
            8 * (k : ℤ) * (k : ℤ) - 8 * (k : ℤ) - 3 * ↑(d - 1 - j) := by ring
        nlinarith only [hdiff, hk_z, hc_z]
      have hq : ((8 * (k + 1) * (k + 1) + 1 - d + j : ℕ) : ℚ) * (k : ℚ) ≤
          (k + 3 : ℚ) * ((8 * k * k + 1 - d + j : ℕ) : ℚ) := by
        have h := Nat.cast_le (α := ℚ).mpr hk_lin
        simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
      rw [div_mul_eq_mul_div, le_div_iff₀ hkq]
      simpa only [Nat.cast_add] using hq
    have hpow729 : ((k + 3 : ℚ) / k) ^ d ≤ 729 := by
      have h1 : ((k + 3 : ℚ) / k) ^ d ≤ ((k + 3 : ℚ) / k) ^ (2 * k) :=
        pow_le_pow_right₀ (by rw [le_div_iff₀ (by positivity)]; linarith) hd
      have h2 : ((k + 3 : ℚ) / k) ^ (2 * k) = (((k + 3 : ℚ) / k) ^ k) ^ 2 := by rw [← pow_mul]; congr 1; ring
      have h3 : ((k + 3 : ℚ) / k) ^ k ≤ 27 := by
        have := one_add_div_pow_le_three_pow k 3 (by omega)
        norm_num at this; simpa only [Nat.cast_add, Nat.cast_ofNat] using this
      calc _ ≤ (((k + 3 : ℚ) / k) ^ k) ^ 2 := h1.trans_eq h2
        _ ≤ 27 ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
        _ = 729 := by norm_num
    exact hprod_le.trans (mul_le_mul_of_nonneg_right hpow729 (Nat.cast_nonneg _))
  have hdesc_add : ∀ (N d r : ℕ), d + r ≤ N →
      (descProd N (d + r) : ℚ) ≤ (N : ℚ) ^ r * (descProd N d : ℚ) := by
    intro N d r hle; induction r with
    | zero => simp
    | succ r ihr =>
      rw [show d + (r + 1) = (d + r) + 1 by omega, pow_succ', mul_assoc]
      have hmul : descProd N ((d + r) + 1) = (N - (d + r)) * descProd N (d + r) := by
        rw [descProd_eq_descFactorial (by omega), descProd_eq_descFactorial (by omega), Nat.descFactorial_succ]
      rw [hmul]; push_cast
      exact mul_le_mul (by exact_mod_cast Nat.sub_le N (d + r)) (ihr (by omega)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hprob_step : ∀ k : ℕ, 15 ≤ k →
      ((4 : ℚ) ^ ((k + 1) * (k + 1)) / ((4 * ((k + 1) * (k + 1))).choose ((k + 1) * (k + 1)) : ℚ)) ≤
      ((4 : ℚ) ^ (k * k) / ((4 * (k * k)).choose (k * k) : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1) := fun k hk => by
    have heq : (k + 1) * (k + 1) = k * k + (2 * k + 1) := by ring
    rw [heq]
    refine (choose_prob_add_le (by decide : 2 ≤ 4)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact pow_le_pow_left₀ (Finset.prod_nonneg fun j _ => div_nonneg (by positivity) (by positivity))
      ((prob_step_ratio_antitone (by decide : 2 ≤ 4) (by nlinarith : 225 ≤ k * k)).trans (by simpa using p4_225_le)) _
  -- Monotonicity of each individual term for k ≥ 15
  have ht_mono : ∀ k : ℕ, 15 ≤ k →
      let m := k * k; let m' := (k + 1) * (k + 1)
      (descProd (8 * m') (2 * (k + 1) - 1) : ℚ) / (4 * (k + 1).factorial) * ((4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ)) ≤
        (descProd (8 * m) (2 * k - 1) : ℚ) / (4 * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) ∧
      (descProd (8 * m') (2 * (k + 1) - 2) : ℚ) / (4 * ((k + 1) - 1).factorial) * (m' * (4 : ℚ) ^ (m' - 1) / ((4 * m').choose (m' - 1) : ℚ)) ≤
        (descProd (8 * m) (2 * k - 2) : ℚ) / (4 * (k - 1).factorial) * (m * (4 : ℚ) ^ (m - 1) / ((4 * m).choose (m - 1) : ℚ)) ∧
      (descProd (8 * m') (k + 1) : ℚ) * (descProd (8 * m') ((k + 1) - 1) : ℚ) / (4 * (k + 2).factorial * (k + 1).factorial) * ((4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ)) ≤
        (descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ) / (4 * (k + 1).factorial * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) := by
    intro k hk m m'
    have hdp_pos : ∀ N d : ℕ, d ≤ N → (0 : ℚ) < (descProd N d : ℚ) := fun N d h => by
      exact_mod_cast (by rw [descProd_eq_descFactorial h]; exact Nat.descFactorial_pos.mpr h)
    have hp := hprob_step k hk
    have hc := hcap_lt k hk
    have hprob_nn : (0 : ℚ) ≤ (4 : ℚ) ^ m / ((4 * m).choose m : ℚ) := by positivity
    refine ⟨?_, ?_, ?_⟩
    · -- t1
      have hdp_nn : ∀ N d : ℕ, (0 : ℚ) ≤ (descProd N d : ℚ) := fun _ _ => Nat.cast_nonneg _
      have hd : (descProd (8 * (k + 1) * (k + 1)) (2 * k + 1) : ℚ) ≤
          (8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 * (descProd (8 * k * k) (2 * k - 1) : ℚ) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega]
        exact (hdesc_add (8 * (k + 1) * (k + 1)) (2 * k - 1) 2 (by rw [mul_assoc]; have hsq := Nat.le_mul_self (k + 1); omega)).trans
          (mul_le_mul_of_nonneg_left (hdesc_ratio k (2 * k - 1) hk (by omega)) (sq_nonneg _)) |>.trans_eq (by push_cast; ring)
      have hf : ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * k.factorial := by exact_mod_cast Nat.factorial_succ k
      rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 8 * m' = 8 * (k + 1) * (k + 1) by dsimp [m']; ring,
          show 8 * m = 8 * k * k by dsimp [m]; ring]
      have hfac : (8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 / (k + 1 : ℚ) * (43 / 100 : ℚ) ^ (2 * k + 1) ≤ 1 := by
        have : (8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 / (k + 1 : ℚ) * (43 / 100 : ℚ) ^ (2 * k + 1) ≤
            (256 : ℚ) * 729 * (k + 1 : ℚ) ^ 3 * (43 / 100 : ℚ) ^ (2 * k + 1) := by
          have : (8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 / (k + 1 : ℚ) = 64 * 729 * (k + 1 : ℚ) ^ 3 := by
            field_simp [(by positivity : (k + 1 : ℚ) ≠ 0)]; ring
          rw [this]
          have hnn : (0 : ℚ) ≤ (k + 1 : ℚ) ^ 3 * (43 / 100 : ℚ) ^ (2 * k + 1) := by positivity
          linarith only [hnn]
        exact this.trans hc.le
      have hprob_nn : (0 : ℚ) ≤ (4 : ℚ) ^ m / ((4 * m).choose m : ℚ) :=
        div_nonneg (by positivity) (Nat.cast_nonneg _)
      have hdp_nn : ∀ N d : ℕ, (0 : ℚ) ≤ (descProd N d : ℚ) := fun _ _ => Nat.cast_nonneg _
      have hfac_t1_nn : (0 : ℚ) ≤ (descProd (8 * k * k) (2 * k - 1) : ℚ) / (4 * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) :=
        mul_nonneg (div_nonneg (hdp_nn _ _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) hprob_nn
      have hfac_t1_pos : (0 : ℚ) ≤ (8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 * descProd (8 * k * k) (2 * k - 1) / (4 * ((k + 1 : ℚ) * k.factorial)) :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (hdp_nn _ _))
          (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
      calc (descProd (8 * (k + 1) * (k + 1)) (2 * k + 1) : ℚ) / (4 * (k + 1).factorial) * ((4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ))
          ≤ ((8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 * descProd (8 * k * k) (2 * k - 1)) / (4 * ((k + 1 : ℚ) * k.factorial)) *
            (((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1)) := by
              rw [hf]
              exact mul_le_mul (div_le_div_of_nonneg_right hd (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Nat.cast_nonneg _))))
                hp (div_nonneg (by positivity) (Nat.cast_nonneg _)) hfac_t1_pos
        _ = ((descProd (8 * k * k) (2 * k - 1) : ℚ) / (4 * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) *
            ((8 * (k + 1) * (k + 1) : ℚ) ^ 2 * 729 / (k + 1 : ℚ) * (43 / 100 : ℚ) ^ (2 * k + 1)) := by
              have hne1 : (k + 1 : ℚ) ≠ 0 := by positivity
              have hne2 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hne3 : ((4 * m).choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [m]; omega)).ne'
              field_simp [hne1, hne2, hne3]
        _ ≤ _ := mul_le_of_le_one_right hfac_t1_nn hfac
    · -- t2
      rw [hm_choose_rel m' (by dsimp [m']; nlinarith), hm_choose_rel m (by dsimp [m]; nlinarith)]
      have hdp_nn : ∀ N d : ℕ, (0 : ℚ) ≤ (descProd N d : ℚ) := fun _ _ => Nat.cast_nonneg _
      have hprob_m'_nn : (0 : ℚ) ≤ (4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ) := div_nonneg (by positivity) (Nat.cast_nonneg _)
      have h43_nn : (0 : ℚ) ≤ (43 / 100 : ℚ) ^ (2 * k + 1) := by positivity
      have hd : (descProd (8 * m') (2 * k) : ℚ) ≤ (8 * m' : ℚ) ^ 2 * 729 * (descProd (8 * m) (2 * k - 2) : ℚ) := by
        have hm'_eq : 8 * m' = 8 * (k + 1) * (k + 1) := by dsimp [m']; ring
        have hm_eq : 8 * m = 8 * k * k := by dsimp [m]; ring
        have hm'_q : (8 * m' : ℚ) = (8 * (k + 1) * (k + 1) : ℚ) := by dsimp [m']; push_cast; ring
        rw [hm'_eq, hm_eq, hm'_q, show 2 * k = (2 * k - 2) + 2 by omega]
        exact (hdesc_add (8 * (k + 1) * (k + 1)) (2 * k - 2) 2 (by rw [mul_assoc]; have hsq := Nat.le_mul_self (k + 1); omega)).trans
          (mul_le_mul_of_nonneg_left (hdesc_ratio k (2 * k - 2) hk (by omega)) (sq_nonneg _)) |>.trans_eq (by push_cast; ring)
      have hf : (k.factorial : ℚ) = (k : ℚ) * (k - 1).factorial := by
        cases k with | zero => omega | succ t => exact_mod_cast Nat.factorial_succ t
      have hm_rat : ((3 * m' + 1 : ℚ) / (3 * m + 1 : ℚ)) ≤ 2 := by
        have hk_q : (15 : ℚ) ≤ k := by exact_mod_cast hk
        rw [div_le_iff₀ (by positivity)]; dsimp [m, m']; push_cast; nlinarith only [hk_q]
      have hfac : 2 * ((8 * m' : ℚ) ^ 2 * 729 / (k : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1) ≤ 1 := by
        have hk_ge : (15 : ℚ) ≤ k := by exact_mod_cast hk
        have h1 : 2 * ((8 * m' : ℚ) ^ 2 * 729 / (k : ℚ)) ≤ 256 * 729 * (k + 1 : ℚ) ^ 3 := by
          dsimp [m']; push_cast; rw [show 2 * ((8 * ((k + 1) * (k + 1))) ^ 2 * 729 / (k : ℚ)) =
            128 * 729 * ((k + 1 : ℚ) ^ 4 / k) by ring]
          have hp3 : (0 : ℚ) ≤ (k + 1 : ℚ) ^ 3 := by positivity
          have : (k + 1 : ℚ) ^ 4 / k ≤ 2 * (k + 1 : ℚ) ^ 3 := by
            rw [div_le_iff₀ (by linarith only [hk_ge])]; nlinarith only [hp3, hk_ge]
          linarith only [this]
        exact (mul_le_mul_of_nonneg_right h1 h43_nn).trans hc.le
      rw [show 2 * (k + 1) - 2 = 2 * k by omega, show (k + 1) - 1 = k by omega]
      have h3m_nn : (0 : ℚ) ≤ (3 * m + 1 : ℚ) / 4 := div_nonneg (by positivity) (by norm_num)
      have h3m'_nn : (0 : ℚ) ≤ (3 * m' + 1 : ℚ) / 4 := div_nonneg (by positivity) (by norm_num)
      have hdenom_k : (0 : ℚ) ≤ 4 * ((k : ℚ) * (k - 1).factorial) :=
        mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      have hlhs_t2_nn : (0 : ℚ) ≤ (descProd (8 * m) (2 * k - 2) : ℚ) / (4 * (k - 1).factorial) *
          ((3 * m + 1 : ℚ) / 4 * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) :=
        mul_nonneg (div_nonneg (hdp_nn _ _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))) (mul_nonneg h3m_nn hprob_nn)
      have hmid_t2_nn : (0 : ℚ) ≤ (8 * m' : ℚ) ^ 2 * 729 * descProd (8 * m) (2 * k - 2) / (4 * ((k : ℚ) * (k - 1).factorial)) :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (hdp_nn _ _)) hdenom_k
      calc (descProd (8 * m') (2 * k) : ℚ) / (4 * k.factorial) * ((3 * m' + 1 : ℚ) / 4 * ((4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ)))
          ≤ ((8 * m' : ℚ) ^ 2 * 729 * descProd (8 * m) (2 * k - 2)) / (4 * ((k : ℚ) * (k - 1).factorial)) *
            ((2 * ((3 * m + 1 : ℚ) / 4)) * (((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1))) := by
              rw [hf]
              refine mul_le_mul (div_le_div_of_nonneg_right hd hdenom_k)
                (mul_le_mul (by
                  have := (div_le_iff₀ (by positivity : (0 : ℚ) < 3 * m + 1)).mp hm_rat; linarith)
                  hp hprob_m'_nn (mul_nonneg (by norm_num) h3m_nn)) (mul_nonneg h3m'_nn hprob_m'_nn) hmid_t2_nn
        _ = ((descProd (8 * m) (2 * k - 2) : ℚ) / (4 * (k - 1).factorial) *
              ((3 * m + 1 : ℚ) / 4 * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)))) *
            (2 * ((8 * m' : ℚ) ^ 2 * 729 / (k : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1)) := by
              have hne1 : (k : ℚ) ≠ 0 := by positivity
              have hne2 : ((k - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
              have hne3 : ((4 * m).choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [m]; omega)).ne'
              field_simp [hne1, hne2, hne3]
        _ ≤ _ := mul_le_of_le_one_right hlhs_t2_nn hfac
    · -- t3
      have hd12 : (descProd (8 * m') (k + 1) : ℚ) * (descProd (8 * m') k : ℚ) ≤
          (8 * m' : ℚ) ^ 2 * 729 * ((descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ)) := by
        have h9 : ∀ d : ℕ, d ≤ k → (descProd (8 * m') d : ℚ) ≤ 27 * (descProd (8 * m) d : ℚ) := fun d hdk => by
          have hpl : (descProd (8 * m') d : ℚ) ≤ ((k + 3 : ℚ) / k) ^ d * (descProd (8 * m) d : ℚ) := by
            unfold descProd; rw [prodInterval_eq_prod, prodInterval_eq_prod]; push_cast
            rw [show ((k + 3 : ℚ) / k) ^ d = ∏ _j ∈ Finset.range d, ((k + 3 : ℚ) / k) by
                  rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
            refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
            have hjl := mem_range.mp hj
            have hlin : (8 * m' + 1 - d + j : ℕ) * k ≤
                (k + 3) * (8 * m + 1 - d + j) := by
              have hdj_le : d - 1 - j ≤ d := by omega
              have hd_le1 : d - 1 - j ≤ 8 * m' := by dsimp [m']; have := Nat.le_mul_self (k + 1); nlinarith only [hk, hdk, hdj_le, this]
              have hd_le2 : d - 1 - j ≤ 8 * m := by dsimp [m]; have := Nat.le_mul_self k; nlinarith only [hk, hdk, hdj_le, this]
              have h1 : 8 * m' + 1 - d + j = 8 * m' - (d - 1 - j) := by
                have : d ≤ 8 * m' := by dsimp [m']; have := Nat.le_mul_self (k + 1); nlinarith only [hk, hdk, this]
                have : 1 + j ≤ d := by omega
                omega
              have h2 : 8 * m + 1 - d + j = 8 * m - (d - 1 - j) := by
                have : d ≤ 8 * m := by dsimp [m]; have := Nat.le_mul_self k; nlinarith only [hk, hdk, this]
                have : 1 + j ≤ d := by omega
                omega
              rw [h1, h2]
              zify [hd_le1, hd_le2]
              dsimp [m, m']
              have hk_z : (15 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
              have hc_z : ((d - 1 - j : ℕ) : ℤ) ≤ 2 * (k : ℤ) := by exact_mod_cast (by omega : d - 1 - j ≤ 2 * k)
              have hdiff : ((k : ℤ) + 3) * (8 * ((k : ℤ) * (k : ℤ)) - ↑(d - 1 - j)) -
                  (8 * (((k : ℤ) + 1) * ((k : ℤ) + 1)) - ↑(d - 1 - j)) * (k : ℤ) =
                  8 * (k : ℤ) * (k : ℤ) - 8 * (k : ℤ) - 3 * ↑(d - 1 - j) := by ring
              nlinarith only [hdiff, hk_z, hc_z]
            have hk_pos_q : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
            rw [div_mul_eq_mul_div, le_div_iff₀ hk_pos_q]
            have h := Nat.cast_le (α := ℚ).mpr hlin
            simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using h
          have hp27 : ((k + 3 : ℚ) / k) ^ d ≤ 27 := by
            have hk_pos_q : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
            have h3 : ((k + 3 : ℚ) / k) ^ k ≤ 27 := by
              have := one_add_div_pow_le_three_pow k 3 (by omega)
              norm_num at this; simpa only [Nat.cast_add, Nat.cast_ofNat] using this
            exact (pow_le_pow_right₀ (by rw [le_div_iff₀ hk_pos_q]; linarith only []) hdk).trans h3
          exact hpl.trans (mul_le_mul_of_nonneg_right hp27 (Nat.cast_nonneg _))
        have h1' : (descProd (8 * m') (k + 1) : ℚ) ≤ (8 * m' : ℚ) * (27 * (descProd (8 * m) k : ℚ)) :=
          (hdesc_add (8 * m') k 1 (by dsimp [m']; have := Nat.le_mul_self (k + 1); omega)).trans
            (by simpa [pow_one] using mul_le_mul_of_nonneg_left (h9 k le_rfl) (mul_nonneg (by norm_num) (Nat.cast_nonneg m')))
        have h2' : (descProd (8 * m') k : ℚ) ≤ (8 * m' : ℚ) * (27 * (descProd (8 * m) (k - 1) : ℚ)) := by
          rw [show k = (k - 1) + 1 by omega]
          exact (hdesc_add (8 * m') (k - 1) 1 (by dsimp [m']; have := Nat.le_mul_self (k + 1); omega)).trans
            (by simpa [pow_one] using mul_le_mul_of_nonneg_left (h9 (k - 1) (by omega)) (mul_nonneg (by norm_num) (Nat.cast_nonneg m')))
        exact (mul_le_mul h1' h2' (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg m')) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))).trans_eq (by ring)
      have hf1 : ((k + 2).factorial : ℚ) = (k + 2 : ℚ) * (k + 1).factorial := by exact_mod_cast Nat.factorial_succ (k + 1)
      have hf2 : ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * k.factorial := by exact_mod_cast Nat.factorial_succ k
      have hdp_nn : ∀ N d : ℕ, (0 : ℚ) ≤ (descProd N d : ℚ) := fun _ _ => Nat.cast_nonneg _
      have hprob_m'_nn : (0 : ℚ) ≤ (4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ) := div_nonneg (by positivity) (Nat.cast_nonneg _)
      have h43_nn : (0 : ℚ) ≤ (43 / 100 : ℚ) ^ (2 * k + 1) := by positivity
      have hfac : (8 * m' : ℚ) ^ 2 * 729 / ((k + 2 : ℚ) * (k + 1 : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1) ≤ 1 := by
        have hk_ge : (15 : ℚ) ≤ k := by exact_mod_cast hk
        have : (8 * m' : ℚ) ^ 2 * 729 / ((k + 2 : ℚ) * (k + 1 : ℚ)) ≤ 256 * 729 * (k + 1 : ℚ) ^ 3 := by
          have hl : (8 * m' : ℚ) ^ 2 * 729 = 64 * 729 * (k + 1 : ℚ) ^ 4 := by dsimp [m']; push_cast; ring
          rw [hl, div_le_iff₀ (mul_pos (by linarith only [hk_ge]) (by linarith only [hk_ge]))]
          have hp4 : (0 : ℚ) ≤ (k + 1 : ℚ) ^ 4 := by positivity
          calc (64 : ℚ) * 729 * (k + 1 : ℚ) ^ 4
              ≤ 256 * 729 * (k + 1 : ℚ) ^ 4 := by linarith only [hp4]
            _ = 256 * 729 * (k + 1 : ℚ) ^ 3 * (k + 1 : ℚ) := by ring
            _ ≤ 256 * 729 * (k + 1 : ℚ) ^ 3 * ((k + 2 : ℚ) * (k + 1 : ℚ)) := by
                have hkp : (0 : ℚ) ≤ 256 * 729 * (k + 1 : ℚ) ^ 3 := by positivity
                have hle : (k + 1 : ℚ) ≤ (k + 2 : ℚ) * (k + 1 : ℚ) := by nlinarith only [hk_ge]
                exact mul_le_mul_of_nonneg_left hle hkp
        exact (mul_le_mul_of_nonneg_right this h43_nn).trans hc.le
      rw [show (k + 1) - 1 = k by omega]
      have hdenom_t3 : (0 : ℚ) ≤ 4 * ((k + 2 : ℚ) * (k + 1).factorial) * ((k + 1 : ℚ) * k.factorial) :=
        mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
          (mul_nonneg (by positivity) (Nat.cast_nonneg _))
      have hmid_t3_nn : (0 : ℚ) ≤ (8 * m' : ℚ) ^ 2 * 729 * ((descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ)) /
          (4 * ((k + 2 : ℚ) * (k + 1).factorial) * ((k + 1 : ℚ) * k.factorial)) :=
        div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by norm_num)) (mul_nonneg (hdp_nn _ _) (hdp_nn _ _))) hdenom_t3
      have hlhs_t3_nn : (0 : ℚ) ≤ (descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ) /
          (4 * (k + 1).factorial * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) :=
        mul_nonneg (div_nonneg (mul_nonneg (hdp_nn _ _) (hdp_nn _ _))
          (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) hprob_nn
      calc (descProd (8 * m') (k + 1) : ℚ) * (descProd (8 * m') k : ℚ) / (4 * (k + 2).factorial * (k + 1).factorial) * ((4 : ℚ) ^ m' / ((4 * m').choose m' : ℚ))
          ≤ ((8 * m' : ℚ) ^ 2 * 729 * ((descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ))) /
              (4 * ((k + 2 : ℚ) * (k + 1).factorial) * ((k + 1 : ℚ) * k.factorial)) *
            (((4 : ℚ) ^ m / ((4 * m).choose m : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1)) := by
              rw [hf1, hf2]; rw [hf2] at hdenom_t3 hmid_t3_nn
              exact mul_le_mul (div_le_div_of_nonneg_right hd12 hdenom_t3) hp hprob_m'_nn hmid_t3_nn
        _ = ((descProd (8 * m) k : ℚ) * (descProd (8 * m) (k - 1) : ℚ) / (4 * (k + 1).factorial * k.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) *
            ((8 * m' : ℚ) ^ 2 * 729 / ((k + 2 : ℚ) * (k + 1 : ℚ)) * (43 / 100 : ℚ) ^ (2 * k + 1)) := by
              have hne1 : (k + 2 : ℚ) ≠ 0 := by positivity
              have hne2 : (k + 1 : ℚ) ≠ 0 := by positivity
              have hne3 : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))
              have hne4 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              have hne5 : ((4 * m).choose m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by dsimp [m]; omega)).ne'
              field_simp [hne1, hne2, hne3, hne4, hne5]
        _ ≤ _ := mul_le_of_le_one_right hlhs_t3_nn hfac
  -- Run induction using hbase and ht_mono!
  induction a, ha using Nat.le_induction with
  | base => exact hbase
  | succ k hk ih =>
    rcases ht_mono k hk with ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ih ⊢
    linarith only [h1, h2, h3, ih]

/-- **Universal Prism Disproof (`K_a □ K_2`, ALL `a ≥ 15`, `v ≥ 30`)** via coupled tree-quotient `(H, H/e_M, (K_{a+1}, K_a))`! -/
theorem not_hasBalancedRainbowProperty_prism_ge_15 (a : ℕ) (ha : 15 ≤ a) :
    ¬ HasBalancedRainbowProperty (graphPrism a) := by
  classical
  let H := graphPrism a
  let Hc := graphPrismContract a
  set m := a * a with hm_def
  have hE : H.edgeFinset.card = m := card_edges_graphPrism a
  have hEc : Hc.edgeFinset.card = m - 1 := card_edges_graphPrismContract a (by omega)
  have hm_pos : 1 ≤ m := by dsimp [m]; nlinarith
  have hm1_pos : 1 ≤ m - 1 := by
    have : 225 ≤ m := by dsimp [m]; nlinarith
    omega
  let r := 4
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos : 0 < Parts.card := card_balancedCyclicPartitions_pos hm_pos (by decide : 1 ≤ r)
  let Bad1 := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) H)
  let Bad2 := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π, HasRainbow (cyclicColoring hm_pos π hπ) Hc)
  let Bad3 := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    HasRainbowDisjointPair (cyclicColoring hm_pos π hπ) (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin a)))
  -- Bound 1: Bad1
  let Aut1 := Finset.univ.image (autPrismMap a)
  have hAut1 : Aut1.card = 2 * a.factorial := by
    rw [Finset.card_image_of_injective _ (autPrismMap_inj a (by omega)), Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
  have hb1 := card_badParts_cyclic_le' hm_pos (by decide : 1 ≤ r) hm_pos le_rfl H ⟨0, by omega⟩ hE
    ⟨⟨0, by omega⟩, by rw [← SimpleGraph.degree, degree_graphPrism_loc]; omega⟩ Aut1
    (fun σ hσ u v => by rcases mem_image.mp hσ with ⟨p, _, rfl⟩; exact autPrismMap_adj a p u v)
  rw [hAut1, Nat.choose_self, mul_one] at hb1
  have hb1_q : (Bad1.card : ℚ) ≤ (Parts.card : ℚ) * ((descProd (8 * m) (2 * a - 1) : ℚ) / (4 * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) := by
    have hId : (Idist0 (r := r) (m := m) H ⟨0, by omega⟩).card ≤ descProd (8 * m) (2 * a - 1) := by
      simpa [r, show 2 * 4 * m = 8 * m by ring] using card_Idist0_le_descProd (r := r) (m := m) H ⟨0, by omega⟩
    have hnat : Bad1.card * (4 * a.factorial * (4 * m).choose m) ≤ Parts.card * (descProd (8 * m) (2 * a - 1) * 4 ^ m) := by
      rw [show 4 * a.factorial = 2 * (2 * a.factorial) by ring]
      exact hb1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hId))
    have hden_pos : (0 : ℚ) < 4 * a.factorial * ((4 * m).choose m : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.factorial_pos a)) (Nat.choose_pos (by omega : m ≤ 4 * m))
    rw [show (Parts.card : ℚ) * ((descProd (8 * m) (2 * a - 1) : ℚ) / (4 * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) =
      (Parts.card : ℚ) * (descProd (8 * m) (2 * a - 1) * 4 ^ m) / (4 * a.factorial * (4 * m).choose m) by ring]
    exact (le_div_iff₀ hden_pos).mpr (by exact_mod_cast hnat)
  -- Bound 2: Bad2
  let Aut2 := Finset.univ.image (autPrismContractMap a (by omega))
  have hAut2 : Aut2.card = 2 * (a - 1).factorial := by
    rw [Finset.card_image_of_injective _ (autPrismContractMap_inj a (by omega)), Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_perm, Fintype.card_fin]
  have hb2 := card_badParts_cyclic_le' hm_pos (by decide : 1 ≤ r) hm1_pos (by omega : m - 1 ≤ m) Hc ⟨0, by omega⟩ hEc
    ⟨⟨0, by omega⟩, by rw [← SimpleGraph.degree]; have hd := degree_graphPrismContract_ge a (by omega) ⟨0, by omega⟩; change a ≤ Hc.degree ⟨0, by omega⟩ at hd; omega⟩ Aut2
    (fun σ hσ u v => by rcases mem_image.mp hσ with ⟨p, _, rfl⟩; exact autPrismContractMap_adj a (by omega) p u v)
  rw [hAut2, show m.choose (m - 1) = m by
    have h := Nat.choose_succ_self_right (m - 1)
    rwa [Nat.sub_add_cancel hm_pos] at h] at hb2
  have hb2_q : (Bad2.card : ℚ) ≤ (Parts.card : ℚ) * ((descProd (8 * m) (2 * a - 2) : ℚ) / (4 * (a - 1).factorial) * (m * (4 : ℚ) ^ (m - 1) / ((4 * m).choose (m - 1) : ℚ))) := by
    have hId : (Idist0 (r := r) (m := m) Hc ⟨0, by omega⟩).card ≤ descProd (8 * m) (2 * a - 2) := by
      simpa [r, show 2 * 4 * m = 8 * m by ring, show 2 * a - 1 - 1 = 2 * a - 2 by omega] using
        card_Idist0_le_descProd (r := r) (m := m) Hc ⟨0, by omega⟩
    have hnat : Bad2.card * (4 * (a - 1).factorial * (4 * m).choose (m - 1)) ≤ Parts.card * (descProd (8 * m) (2 * a - 2) * m * 4 ^ (m - 1)) := by
      rw [show 4 * (a - 1).factorial = 2 * (2 * (a - 1).factorial) by ring]
      exact hb2.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hId)))
    have hden_pos : (0 : ℚ) < 4 * (a - 1).factorial * ((4 * m).choose (m - 1) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.factorial_pos (a - 1))) (Nat.choose_pos (by omega : m - 1 ≤ 4 * m))
    rw [show (Parts.card : ℚ) * ((descProd (8 * m) (2 * a - 2) : ℚ) / (4 * (a - 1).factorial) * (m * (4 : ℚ) ^ (m - 1) / ((4 * m).choose (m - 1) : ℚ))) =
      (Parts.card : ℚ) * (descProd (8 * m) (2 * a - 2) * m * 4 ^ (m - 1)) / (4 * (a - 1).factorial * (4 * m).choose (m - 1)) by ring]
    exact (le_div_iff₀ hden_pos).mpr (by exact_mod_cast hnat)
  -- Bound 3: Bad3
  have hb3 := card_badParts_disjointPair_le hm_pos (by decide : 1 ≤ r) (by omega : 3 ≤ a) hm_def
  have hb3_q : (Bad3.card : ℚ) ≤ (Parts.card : ℚ) * ((descProd (8 * m) a : ℚ) * (descProd (8 * m) (a - 1) : ℚ) / (4 * (a + 1).factorial * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) := by
    have hden_pos : (0 : ℚ) < 4 * (a + 1).factorial * a.factorial * ((4 * m).choose m : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) (Nat.factorial_pos (a + 1))) (Nat.factorial_pos a)) (Nat.choose_pos (by omega : m ≤ 4 * m))
    rw [show (Parts.card : ℚ) * ((descProd (8 * m) a : ℚ) * (descProd (8 * m) (a - 1) : ℚ) / (4 * (a + 1).factorial * a.factorial) * ((4 : ℚ) ^ m / ((4 * m).choose m : ℚ))) =
      (Parts.card : ℚ) * (descProd (8 * m) a * descProd (8 * m) (a - 1) * 4 ^ m) / (4 * (a + 1).factorial * a.factorial * (4 * m).choose m) by ring]
    exact (le_div_iff₀ hden_pos).mpr (by exact_mod_cast (by simpa [r, show 2 * 4 * m = 8 * m by ring] using hb3))
  -- Combine: |Bad1 ∪ Bad2 ∪ Bad3| < |Parts|
  have hsum_lt := prism_terms_lt_one_ge_15 a ha
  have hPpos_q : (0 : ℚ) < (Parts.card : ℚ) := by exact_mod_cast hPpos
  have hall_lt : (Bad1 ∪ Bad2 ∪ Bad3).card < Parts.card := by
    have hu : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℚ) ≤ (Bad1.card : ℚ) + (Bad2.card : ℚ) + (Bad3.card : ℚ) := by
      have h1 := Finset.card_union_le (Bad1 ∪ Bad2) Bad3
      have h2 := Finset.card_union_le Bad1 Bad2
      exact_mod_cast (by omega : (Bad1 ∪ Bad2 ∪ Bad3).card ≤ Bad1.card + Bad2.card + Bad3.card)
    have hlt_q : ((Bad1 ∪ Bad2 ∪ Bad3).card : ℚ) < (Parts.card : ℚ) := by
      calc ((Bad1 ∪ Bad2 ∪ Bad3).card : ℚ) ≤ (Bad1.card : ℚ) + Bad2.card + Bad3.card := hu
        _ ≤ (Parts.card : ℚ) * (_ + _ + _) := by linarith only [hb1_q, hb2_q, hb3_q]
        _ < (Parts.card : ℚ) * 1 := mul_lt_mul_of_pos_left hsum_lt hPpos_q
        _ = (Parts.card : ℚ) := mul_one _
    exact_mod_cast hlt_q
  have hsub : Bad1 ∪ Bad2 ∪ Bad3 ⊆ Parts := Finset.union_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (Finset.filter_subset _ _)
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ (Bad1 ∪ Bad2 ∪ Bad3)).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  let c₀ := cyclicColoring hm_pos π hπb
  have hnoH : ¬ HasRainbow c₀ H := fun hr => hπnB (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hπP, hπb, hr⟩)))
  have hnoC : ¬ HasRainbow c₀ Hc := fun hr => hπnB (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hπP, hπb, hr⟩)))
  have hnoP : ¬ HasRainbowDisjointPair c₀ (⊤ : SimpleGraph (Fin (a + 1))) (⊤ : SimpleGraph (Fin a)) :=
    fun hr => hπnB (mem_union_right _ (mem_filter.mpr ⟨hπP, hπb, hr⟩))
  -- Apply coupled lexPow amplification!
  intro hbal
  rcases hbal with ⟨t₀, ht₀⟩
  have hn₀ : 0 < 2 * r * m + 1 := by omega
  have hord_pos : ∀ k : ℕ, 0 < lexPowOrd (2 * r * m + 1) k := by
    intro k; induction k with
    | zero => exact hn₀
    | succ k ih => exact Nat.mul_pos hn₀ ih
  have hdeg_grow : ∀ k : ℕ, 2 * r ≤ lexPowDeg (2 * r * m + 1) (2 * r) k ∧ k ≤ lexPowDeg (2 * r * m + 1) (2 * r) k := by
    intro k; induction k with
    | zero => simp [lexPowDeg]
    | succ k ih =>
      have hp : 1 ≤ lexPowOrd (2 * r * m + 1) k := hord_pos k
      have hmul : 2 * r ≤ lexPowOrd (2 * r * m + 1) k * (2 * r) := by
        simpa using Nat.mul_le_mul_right (2 * r) hp
      have hr1 : 1 ≤ 2 * r := by omega
      simp only [lexPowDeg]; constructor <;> omega
  have hord_eq : ∀ k : ℕ, lexPowOrd (2 * r * m + 1) k = m * lexPowDeg (2 * r * m + 1) (2 * r) k + 1 := by
    intro k; induction k with
    | zero => simp [lexPowOrd, lexPowDeg]; ring
    | succ k ih =>
      simp only [lexPowOrd, lexPowDeg]
      rw [ih]; ring
  let cK := lexPowC hn₀ c₀ t₀
  have hdeg_ge : t₀ ≤ lexPowDeg (2 * r * m + 1) (2 * r) t₀ := (hdeg_grow t₀).2
  have hord_k : lexPowOrd (2 * r * m + 1) t₀ = H.edgeFinset.card * lexPowDeg (2 * r * m + 1) (2 * r) t₀ + 1 := by
    rw [hE]; exact hord_eq t₀
  have hcast : ∀ (n m' t : ℕ) (hn : n = m' * t + 1) (c : BalancedColoring n m' t),
      (t₀ ≤ t → HasRainbow (hn ▸ c) H) → (t₀ ≤ t → HasRainbow c H) := by
    intro n m' t hn c h ht; subst hn; exact h ht
  have hr_k : HasRainbow cK H := by
    have h1 : ∀ (n m' m'' t : ℕ) (hm' : m' = m'') (hn : n = m'' * t + 1) (c : BalancedColoring n m' t),
        (∀ t', t₀ ≤ t' → ∀ c' : BalancedColoring (m'' * t' + 1) m'' t', HasRainbow c' H) →
        t₀ ≤ t → HasRainbow c H := by
      intro n m' m'' t hm' hn c hb ht; subst hm'; subst hn; exact hb t ht c
    exact h1 _ m H.edgeFinset.card _ hE.symm hord_k cK ht₀ hdeg_ge
  exact noRainbow_prism_lexPow_coupled (by omega) hn₀ c₀ hnoH hnoC hnoP t₀ hr_k

theorem not_hasBalancedRainbowProperty_prism_15 :
    ¬ HasBalancedRainbowProperty (graphPrism 15) :=
  not_hasBalancedRainbowProperty_prism_ge_15 15 (by decide)

theorem fc_not_hasBalancedRainbowProperty_prism_ge_15 (a : ℕ) (ha : 15 ≤ a) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphPrism a) := fun h =>
  not_hasBalancedRainbowProperty_prism_ge_15 a ha
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphPrism a) (by rw [card_edges_graphPrism]; nlinarith)).mpr h)

/-- **Unconditional Dirac-Boundary Disproof (`v ≥ 35`, ZERO exceptions — 71 vertices below `v2.0`'s `v ≥ 106`!)**. -/
theorem not_hasBalancedRainbowProperty_dirac_boundary_ge_35 {v : ℕ} (hv : 35 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin v, v ≤ 2 * H.degree u) :
    ¬ HasBalancedRainbowProperty H := by
  by_cases hp : IsPrism H
  · rcases hp with ⟨a, e, hiso⟩
    have hv_eq : v = 2 * a := by
      have := Fintype.card_congr e; simp only [Fintype.card_fin] at this; exact this
    have ha : 15 ≤ a := by omega
    intro hbal
    rcases hbal with ⟨t₀, ht₀⟩
    have hE : H.edgeFinset.card = (graphPrism a).edgeFinset.card := by
      have hh1 := H.sum_degrees_eq_twice_card_edges
      have hh2 := (graphPrism a).sum_degrees_eq_twice_card_edges
      have hs : ∑ u : Fin v, H.degree u = ∑ w : Fin (2 * a), (graphPrism a).degree w :=
        Fintype.sum_equiv e _ _ fun u => by
          rw [SimpleGraph.degree, SimpleGraph.degree]
          exact Finset.card_bij (fun x _ => e x)
            (fun x hx => (SimpleGraph.mem_neighborFinset _ _ _).mpr ((hiso u x).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hx)))
            (fun _ _ _ _ h => e.injective h)
            (fun y hy => ⟨e.symm y, (SimpleGraph.mem_neighborFinset _ _ _).mpr ((hiso u (e.symm y)).mpr (by simpa using (SimpleGraph.mem_neighborFinset _ _ _).mp hy)), by simp⟩)
      omega
    refine not_hasBalancedRainbowProperty_prism_ge_15 a ha ⟨t₀, fun t ht c => ?_⟩
    have hr := ht₀ t ht (hE.symm ▸ c)
    exact hasRainbow_congr_iso c (graphPrism a) H e.symm (fun u w => by
      have hh := (hiso (e.symm u) (e.symm w)).symm
      rw [e.apply_symm_apply, e.apply_symm_apply] at hh; exact hh) (by
      have hcast : ∀ (m1 m2 : ℕ) (hm : m1 = m2) (c' : BalancedColoring (m1 * t + 1) m1 t),
          HasRainbow (hm ▸ c') H → HasRainbow c' H := by intro m1 m2 hm c' h; subst hm; exact h
      exact hcast _ _ hE.symm c hr)
  · exact not_hasBalancedRainbowProperty_dirac_boundary_nonprism_ge_35 hv H hdeg hp

theorem fc_not_hasBalancedRainbowProperty_dirac_boundary_ge_35 {v : ℕ} (hv : 35 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (hdeg : ∀ u : Fin v, v ≤ 2 * H.degree u) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty H := fun h =>
  have hm : 1 ≤ H.edgeFinset.card := by
    have hd := hdeg ⟨0, by omega⟩
    have hs := H.sum_degrees_eq_twice_card_edges
    have hge : H.degree ⟨0, by omega⟩ ≤ ∑ u : Fin v, H.degree u :=
      Finset.single_le_sum (f := fun u => H.degree u) (fun _ _ => Nat.zero_le _) (mem_univ _)
    omega
  not_hasBalancedRainbowProperty_dirac_boundary_ge_35 hv H hdeg
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc H hm).mpr h)

end Erdos811.TreeQuotientUniversal
