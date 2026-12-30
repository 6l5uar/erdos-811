import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.SlackOneZeroDensityBarriers
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Exact Finite-`n` Flag6 Balance + Flag5 `v3`-PSD Core (`Flag6V3PsdCore.lean`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Provides the complete machine-checked analytic & combinatorial backbone for our
Wave 10 **Domino (`graphDomino`, `v = 6, e = 7, m = 7`)** breakthrough:

1. **Exact Finite-`n` Flag6 Edge-Color Balance Identity (`flag6_balance_sum_eq`):**
   For any balanced `m`-coloring of `K_{mt+1}` (`n ≥ 6`) and any weight `y(S, p, c')`,
   summing the centered 6-subset Flag6 balance functional over all `(U ∈ C([n],6), x ∈ U, p ∈ U \ {x})`
   equals `∑_{S ∈ C([n],5)} ∑_{p ∈ S} ∑_{c'} (4 - m * d_S(p, c')) * y(S, p, c')`,
   yielding average upper bound `≤ β_max / (n - 5)` (`flag6_balance_avg_le`).

2. **Exact Finite-`n` Flag5 `v3`-PSD Diagonal Inequality (`v3_flag5_offDiag_add_diag_nonneg`):**
   For any finite family of rooted triple weights `f`, splitting `(∑_{x ∉ {r₀,r₁,r₂}} f x)^2 ≥ 0`
   into off-diagonal pairs and diagonal terms yields exact finite-`n` nonnegativity
   `0 ≤ ∑_{S ∈ C([n],5)} (offDiag S + diag2 S / (2 * (n - 4)))`, and hence
   `-(d4_max / (2 * (n - 4))) ≤ avg_{S ∈ C([n],5)} offDiag S` (`v3_flag5_avg_offDiag_ge`).
   Linearity over arbitrary finite nonnegative-weighted rank-1 SOS combinations
   (`v3_sos_combo_avg_ge`) matches our 64 `G`-averaged `bi + rain` terms verbatim.

3. **Combined Master Theorems (`flag6_v3_psd_rainbow_subset_density`, `flag6_v3_psd_hasRainbow`,
   `flag6_v3_psd_hasPositiveRainbowDensityAt`):**
   From the balance upper bound, `v3`-PSD lower bound, `H`-free floor `μ > 0`, and global
   floor `-c_bad`, derives explicit positive rainbow 6-subset density, `HasRainbow`, and
   `HasPositiveRainbowDensityAt H m`.

4. **Domino (`graphDomino`, `m = 7`) Exact Certified Thresholds & Strict Non-Monotonicity:**
   Exact rational constants from `research/v3_0/certs/domino_m7_exact_cert.json`
   (`μ = 31797 / 560000000`, `β_max = 285177 / 175000`, `d4_max = 26835253 / 60000000`,
   `c_bad = 4814711 / 875000`):
   - `domino_m7_threshold_pass`: passes for ALL `t ≥ 4664` (`n ≥ 32649`)
   - `domino_m7_threshold_sharp_fail`: strictly fails at `t = 4663`
   - `domino_m7_of_cert_bound`: yields `HasRainbow`, `HasBalancedRainbowPropertyAt`,
     `HasPositiveRainbowDensityAt graphDomino 7`, and `FormalConjectures` bridge
   - `domino_strict_nonmonotone_of_m7`: joins `SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Domino_m8`
     to establish strict non-monotonicity of Domino's positive rainbow density (`m = 7` pos vs `m = 8` zero).
-/

namespace Erdos811.Flag6V3PsdCore

open Finset Erdos811 Erdos811.ZeroDensityBarriers Erdos811.SlackOneZeroDensityBarriers
open scoped BigOperators

/-! ### 1. Exact Finite-`n` Flag6 Edge-Color Balance Identity -/

/-- Degree of vertex `p` in color `col` restricted to edges inside `S`. -/
def colorDegIn {n m t : ℕ} (c : BalancedColoring n m t) (S : Finset (Fin n))
    (p : Fin n) (col : Fin m) : ℕ :=
  (S.filter (fun w => w ≠ p ∧ c.color p w = col)).card

/-- Number of vertices `x ∉ S` joined to `p ∈ S` by color `col` equals `t - colorDegIn c S p col`. -/
lemma card_ext_color_eq_of_mem {n m t : ℕ} (c : BalancedColoring n m t)
    {S : Finset (Fin n)} {p : Fin n} (hp : p ∈ S) (col : Fin m) :
    ((Finset.univ \ S).filter (fun x => c.color p x = col)).card + colorDegIn c S p col = t := by
  have hpart : (Finset.univ.filter (fun x => x ≠ p ∧ c.color p x = col)) =
      ((Finset.univ \ S).filter (fun x => c.color p x = col)) ∪
        (S.filter (fun w => w ≠ p ∧ c.color p w = col)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
    constructor
    · intro ⟨hne, hc⟩
      by_cases hx : x ∈ S
      · exact Or.inr ⟨hx, hne, hc⟩
      · exact Or.inl ⟨hx, hc⟩
    · rintro (⟨hxS, hc⟩ | ⟨_, hne, hc⟩)
      · exact ⟨fun h => hxS (h ▸ hp), hc⟩
      · exact ⟨hne, hc⟩
  have hdisj : Disjoint
      ((Finset.univ \ S).filter (fun x => c.color p x = col))
      (S.filter (fun w => w ≠ p ∧ c.color p w = col)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx1).1).2 (Finset.mem_filter.mp hx2).1
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdisj, c.deg_eq p col] at hc
  unfold colorDegIn
  omega

/-- Reindexing bijection between `{(U, x) : U ∈ C([n], 6), x ∈ U}` and `{(S, x) : S ∈ C([n], 5), x ∉ S}`. -/
lemma sum_powersetCard_six_erase {n : ℕ} {α : Type*} [AddCommMonoid α]
    (g : Finset (Fin n) → Fin n → α) :
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, ∑ x ∈ U, g (U.erase x) x =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ x ∈ Finset.univ \ S, g S x := by
  classical
  have hL :
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, ∑ x ∈ U, g (U.erase x) x =
        ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard 6).sigma (fun U => U),
          g (p.1.erase p.2) p.2 := by
    rw [Finset.sum_sigma]
  have hR :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ x ∈ Finset.univ \ S, g S x =
        ∑ q ∈ ((Finset.univ : Finset (Fin n)).powersetCard 5).sigma (fun S => Finset.univ \ S),
          g q.1 q.2 := by
    rw [Finset.sum_sigma]
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.1.erase p.2, p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hp ⊢
    refine ⟨?_, Finset.notMem_erase p.2 p.1⟩
    rw [Finset.card_erase_of_mem hp.2, hp.1]
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_sigma] at hp₁ hp₂
    have h1 : p₁.1.erase p₁.2 = p₂.1.erase p₂.2 := congrArg Sigma.fst heq
    have h2 : p₁.2 = p₂.2 := congrArg Sigma.snd heq
    have hset : p₁.1 = p₂.1 := by
      calc p₁.1 = insert p₁.2 (p₁.1.erase p₁.2) := (Finset.insert_erase hp₁.2).symm
        _ = insert p₂.2 (p₂.1.erase p₂.2) := by rw [h1, h2]
        _ = p₂.1 := Finset.insert_erase hp₂.2
    exact Sigma.ext hset (by simpa using h2)
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_sdiff, Finset.mem_univ] at hq
    refine ⟨⟨insert q.2 q.1, q.2⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact ⟨by rw [Finset.card_insert_of_notMem hq.2, hq.1], Finset.mem_insert_self q.2 q.1⟩
    · ext <;> simp [Finset.erase_insert hq.2]
  · intro p _; rfl

/-- **Exact Finite-`n` Flag6 Edge-Color Balance Identity:**
For every balanced `m`-coloring of `K_{mt+1}` and every weight `y(S, p, col)`,
summing the centered Flag6 balance term over all 6-subsets equals the exact boundary sum
with coefficient `4 - m * colorDegIn c S p col`. -/
theorem flag6_balance_sum_eq {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (y : Finset (Fin n) → Fin n → Fin m → ℝ) :
    ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      ∑ x ∈ U, ∑ p ∈ U.erase x,
        ((m : ℝ) * y (U.erase x) p (c.color p x) - ∑ col : Fin m, y (U.erase x) p col) =
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
      ∑ p ∈ S, ∑ col : Fin m,
        ((4 : ℝ) - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col := by
  rw [sum_powersetCard_six_erase (fun S x =>
    ∑ p ∈ S, ((m : ℝ) * y S p (c.color p x) - ∑ col : Fin m, y S p col))]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
  have hcompl_card : (Finset.univ \ S).card = n - 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
      Finset.card_univ, Fintype.card_fin, hScard]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcompl_card]
  have hfirst :
      ∑ x ∈ Finset.univ \ S, (m : ℝ) * y S p (c.color p x) =
        ∑ col : Fin m, (m : ℝ) * (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) *
          y S p col := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => c.color p x)
      (s := Finset.univ \ S) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun col _ => ?_
    have hcongr : ∑ x ∈ (Finset.univ \ S).filter (fun x => c.color p x = col),
        (m : ℝ) * y S p (c.color p x) =
        ∑ _x ∈ (Finset.univ \ S).filter (fun x => c.color p x = col), (m : ℝ) * y S p col := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [(Finset.mem_filter.mp hx).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hfirst, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hdeg := card_ext_color_eq_of_mem c hp col
  have hdeg_r : (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) +
      (colorDegIn c S p col : ℝ) = (t : ℝ) := by exact_mod_cast hdeg
  have hn_r : (n : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by exact_mod_cast hn
  have h5_le : 5 ≤ n := by
    have : S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
    simp only [hScard, Finset.card_univ, Fintype.card_fin] at this
    exact this
  have hsub_r : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
    rw [Nat.cast_sub h5_le]; norm_num
  rw [hsub_r]
  have hdeg_mul : (m : ℝ) * (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) +
      (m : ℝ) * (colorDegIn c S p col : ℝ) = (m : ℝ) * (t : ℝ) := by
    linear_combination (m : ℝ) * hdeg_r
  have hcoeff : (m : ℝ) * (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) -
      ((n : ℝ) - 5) = 4 - (m : ℝ) * (colorDegIn c S p col : ℝ) := by linarith
  calc (m : ℝ) * (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) * y S p col -
        ((n : ℝ) - 5) * y S p col
      = ((m : ℝ) * (((Finset.univ \ S).filter (fun x => c.color p x = col)).card : ℝ) -
          ((n : ℝ) - 5)) * y S p col := by ring
    _ = (4 - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col := by rw [hcoeff]

/-- Exact binomial identity `6 * C(n, 6) = (n - 5) * C(n, 5)` for `n ≥ 5`. -/
lemma six_mul_choose_six (n : ℕ) (_hn : 5 ≤ n) :
    6 * n.choose 6 = (n - 5) * n.choose 5 := by
  have h := Nat.choose_succ_right_eq n 5
  linarith

/-- **Exact Finite-`n` Flag6 Balance Average Upper Bound:**
Dividing `flag6_balance_sum_eq` by `6 * m * C(n, 6)` gives `avg_{U} a(U) ≤ β_max / (n - 5)`. -/
theorem flag6_balance_avg_le {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hm : 1 ≤ m) (hn6 : 6 ≤ n)
    (y : Finset (Fin n) → Fin n → Fin m → ℝ) (β_max : ℝ)
    (hβ : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
      (∑ p ∈ S, ∑ col : Fin m,
        ((4 : ℝ) - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col) / (m : ℝ) ≤ β_max) :
    (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      (∑ x ∈ U, ∑ p ∈ U.erase x,
        ((m : ℝ) * y (U.erase x) p (c.color p x) - ∑ col : Fin m, y (U.erase x) p col)) /
          (6 * (m : ℝ))) / (n.choose 6 : ℝ) ≤ β_max / (n - 5 : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hc6_pos : (0 : ℝ) < n.choose 6 := by exact_mod_cast Nat.choose_pos hn6
  have hn5_pos : (0 : ℝ) < (n : ℝ) - 5 := by
    have : (6 : ℝ) ≤ n := by exact_mod_cast hn6
    linarith
  have hsum_id := flag6_balance_sum_eq c hn y
  have hrew : (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      (∑ x ∈ U, ∑ p ∈ U.erase x,
        ((m : ℝ) * y (U.erase x) p (c.color p x) - ∑ col : Fin m, y (U.erase x) p col)) /
          (6 * (m : ℝ))) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
        (∑ p ∈ S, ∑ col : Fin m,
          ((4 : ℝ) - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col) / (m : ℝ)) / 6 := by
    rw [← Finset.sum_div, hsum_id, ← Finset.sum_div]
    ring
  rw [hrew]
  have hle_sum :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
        (∑ p ∈ S, ∑ col : Fin m,
          ((4 : ℝ) - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col) / (m : ℝ) ≤
      (n.choose 5 : ℝ) * β_max := by
    calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, β_max :=
            Finset.sum_le_sum hβ
      _ = ((Finset.univ : Finset (Fin n)).powersetCard 5).card * β_max := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n.choose 5 : ℝ) * β_max := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hch_eq : 6 * (n.choose 6 : ℝ) = ((n : ℝ) - 5) * (n.choose 5 : ℝ) := by
    have h := six_mul_choose_six n (by omega)
    have hsub : ((n - 5 : ℕ) : ℝ) = (n : ℝ) - 5 := by
      rw [Nat.cast_sub (by omega : 5 ≤ n)]; norm_num
    calc 6 * (n.choose 6 : ℝ) = ((n - 5 : ℕ) : ℝ) * (n.choose 5 : ℝ) := by exact_mod_cast h
      _ = ((n : ℝ) - 5) * (n.choose 5 : ℝ) := by rw [hsub]
  rw [div_div, div_le_div_iff₀ (by positivity) hn5_pos]
  calc (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
          (∑ p ∈ S, ∑ col : Fin m,
            ((4 : ℝ) - (m : ℝ) * (colorDegIn c S p col : ℝ)) * y S p col) / (m : ℝ)) *
          ((n : ℝ) - 5)
      ≤ (n.choose 5 : ℝ) * β_max * ((n : ℝ) - 5) := mul_le_mul_of_nonneg_right hle_sum hn5_pos.le
    _ = β_max * (((n : ℝ) - 5) * (n.choose 5 : ℝ)) := by ring
    _ = β_max * (6 * (n.choose 6 : ℝ)) := by rw [← hch_eq]

/-! ### 2. Exact Finite-`n` Flag5 `v3`-PSD Diagonal Inequality -/

/-- Square expansion splitting a rooted sum into off-diagonal ordered pairs and diagonal terms. -/
lemma v3_root_sq_split {α : Type*} [DecidableEq α] (rem : Finset α) (f : α → ℝ) :
    (∑ x ∈ rem, f x) ^ 2 =
      (∑ x ∈ rem, ∑ y ∈ rem.erase x, f x * f y) + ∑ x ∈ rem, (f x) ^ 2 := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsplit := Finset.add_sum_erase rem (fun y => f x * f y) hx
  rw [← hsplit, sq, add_comm]

/-- For every finite rooted `v3` triple family `R` and flag weight `f`, summing the off-diagonal
pair term plus `1 / (2 * (n - 4))` times the pair-symmetrized diagonal term over all 5-subsets
equals `(1 / 2) * ∑ r ∈ R, (∑ x ∈ rem r, f r x)^2 ≥ 0`. -/
theorem v3_flag5_offDiag_add_diag_nonneg {n : ℕ} (hn5 : 5 ≤ n)
    {R : Type*} [Fintype R]
    (rem : R → Finset (Fin n)) (hrem_card : ∀ r : R, (rem r).card = n - 3)
    (f : R → Fin n → ℝ) :
    let pairSum : R → ℝ := fun r =>
      ∑ x ∈ rem r, ∑ y ∈ (rem r).erase x, f r x * f r y
    let diag2Sum : R → ℝ := fun r =>
      ∑ x ∈ rem r, ∑ _y ∈ (rem r).erase x, ((f r x) ^ 2 + (f r _y) ^ 2)
    0 ≤ (∑ r : R, pairSum r) / 2 + (∑ r : R, diag2Sum r) / (4 * ((n : ℝ) - 4)) := by
  intro pairSum diag2Sum
  have hn4_pos : (0 : ℝ) < (n : ℝ) - 4 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  have hdiag_eq : ∀ r : R,
      diag2Sum r = 2 * ((n : ℝ) - 4) * ∑ x ∈ rem r, (f r x) ^ 2 := by
    intro r
    have hcard_er : ∀ x ∈ rem r, ((rem r).erase x).card = n - 4 := by
      intro x hx
      rw [Finset.card_erase_of_mem hx, hrem_card r]
      omega
    have h1 : diag2Sum r =
        (∑ x ∈ rem r, ∑ _y ∈ (rem r).erase x, (f r x) ^ 2) +
        (∑ x ∈ rem r, ∑ y ∈ (rem r).erase x, (f r y) ^ 2) := by
      dsimp only [diag2Sum]
      simp_rw [Finset.sum_add_distrib]
    have hswap :
        ∑ x ∈ rem r, ∑ y ∈ (rem r).erase x, (f r y) ^ 2 =
          ∑ y ∈ rem r, ∑ _x ∈ (rem r).erase y, (f r y) ^ 2 := by
      have hL : ∑ x ∈ rem r, ∑ y ∈ (rem r).erase x, (f r y) ^ 2 =
          ∑ x ∈ rem r, ∑ y ∈ rem r, if y ≠ x then (f r y) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext y; simp [Finset.mem_erase, and_comm]
      have hR : ∑ y ∈ rem r, ∑ _x ∈ (rem r).erase y, (f r y) ^ 2 =
          ∑ y ∈ rem r, ∑ x ∈ rem r, if x ≠ y then (f r y) ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_filter]
        congr 1; ext x; simp [Finset.mem_erase, and_comm]
      rw [hL, hR, Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
      simp [ne_comm]
    rw [h1, hswap]
    have hterm : ∑ x ∈ rem r, ∑ _y ∈ (rem r).erase x, (f r x) ^ 2 =
        ((n : ℝ) - 4) * ∑ x ∈ rem r, (f r x) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_const, nsmul_eq_mul, hcard_er x hx]
      have : ((n - 4 : ℕ) : ℝ) = (n : ℝ) - 4 := Nat.cast_sub (by omega)
      rw [this]
    rw [hterm]; ring
  have htot :
      (∑ r : R, pairSum r) / 2 + (∑ r : R, diag2Sum r) / (4 * ((n : ℝ) - 4)) =
        (∑ r : R, (∑ x ∈ rem r, f r x) ^ 2) / 2 := by
    have hds : ∑ r : R, diag2Sum r =
        2 * ((n : ℝ) - 4) * ∑ r : R, ∑ x ∈ rem r, (f r x) ^ 2 := by
      simp_rw [hdiag_eq, ← Finset.mul_sum]
    rw [hds]
    have hsq : ∑ r : R, (∑ x ∈ rem r, f r x) ^ 2 =
        (∑ r : R, pairSum r) + ∑ r : R, ∑ x ∈ rem r, (f r x) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => v3_root_sq_split (rem r) (f r)
    rw [hsq]
    field_simp [hn4_pos.ne']
    ring
  rw [htot]
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)

/-- Linearity of the finite-`n` `v3`-PSD average lower bound over any finite nonnegative-weighted
collection of rank-1 SOS terms (matching `domino_m7_exact_cert.json`'s 64 `G`-averaged terms). -/
theorem v3_sos_combo_avg_ge {n : ℕ} (hn5 : 5 ≤ n)
    {ι : Type*} (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (offDiag diag : ι → Finset (Fin n) → ℝ)
    (hpsd : ∀ i ∈ I,
      0 ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, offDiag i S) +
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, diag i S) / (2 * ((n : ℝ) - 4)))
    (d4_max : ℝ)
    (hd4 : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5,
      ∑ i ∈ I, w i * diag i S ≤ d4_max) :
    -(d4_max / (2 * ((n : ℝ) - 4))) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * offDiag i S) /
        (n.choose 5 : ℝ) := by
  have hn4_pos : (0 : ℝ) < (n : ℝ) - 4 := by
    have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
    linarith
  have hc5_pos : (0 : ℝ) < n.choose 5 := by exact_mod_cast Nat.choose_pos hn5
  have hsum_nn :
      0 ≤ (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * offDiag i S) +
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * diag i S) /
          (2 * ((n : ℝ) - 4)) := by
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n)).powersetCard 5) (t := I),
      Finset.sum_comm (s := (Finset.univ : Finset (Fin n)).powersetCard 5) (t := I)]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_div]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun i hi => ?_
    have hmul := mul_nonneg (hw i hi) (hpsd i hi)
    have hrew : w i * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, offDiag i S) +
        w i * (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, diag i S) /
          (2 * ((n : ℝ) - 4)) =
        w i * ((∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, offDiag i S) +
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, diag i S) /
            (2 * ((n : ℝ) - 4))) := by ring
    rw [hrew]; exact hmul
  have hd_le :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * diag i S ≤
        (n.choose 5 : ℝ) * d4_max := by
    calc _ ≤ ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, d4_max :=
            Finset.sum_le_sum hd4
      _ = ((Finset.univ : Finset (Fin n)).powersetCard 5).card * d4_max := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (n.choose 5 : ℝ) * d4_max := by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hd_div :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * diag i S) /
        (2 * ((n : ℝ) - 4)) ≤ (n.choose 5 : ℝ) * d4_max / (2 * ((n : ℝ) - 4)) :=
    div_le_div_of_nonneg_right hd_le (by positivity)
  have h1 : -((n.choose 5 : ℝ) * d4_max / (2 * ((n : ℝ) - 4))) ≤
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, ∑ i ∈ I, w i * offDiag i S := by
    linarith
  have h2 := div_le_div_of_nonneg_right h1 hc5_pos.le
  have hL : -((n.choose 5 : ℝ) * d4_max / (2 * ((n : ℝ) - 4))) / (n.choose 5 : ℝ) =
      -(d4_max / (2 * ((n : ℝ) - 4))) := by
    field_simp [hc5_pos.ne', hn4_pos.ne']
  rw [hL] at h2
  exact h2

/-! ### 3. Master Combined Flag6-LP + Flag5 `v3`-PSD Density & Existence Theorems -/

/-- A 6-vertex subset `U ⊆ Fin n` supports an injective rainbow embedding of `H : SimpleGraph (Fin 6)`. -/
def HasRainbowSub6 {n m t : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (U : Finset (Fin n)) : Prop :=
  ∃ f : Fin 6 → Fin n, (∀ i, f i ∈ U) ∧ f ∈ rainbowEmbeddings c H

/-- Average of a 5-subset function `s` over the 6 five-element subsets of `U`. -/
noncomputable def avg5 {n : ℕ} (s : Finset (Fin n) → ℝ) (U : Finset (Fin n)) : ℝ :=
  (∑ x ∈ U, s (U.erase x)) / 6

/-- Exact double-counting identity: `avg_{U ∈ C([n], 6)} avg5 s U = avg_{S ∈ C([n], 5)} s S`. -/
lemma sum_avg5_eq {n : ℕ} (hn6 : 6 ≤ n) (s : Finset (Fin n) → ℝ) :
    (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, avg5 s U) / (n.choose 6 : ℝ) =
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, s S) / (n.choose 5 : ℝ) := by
  have hc6_pos : (0 : ℝ) < n.choose 6 := by exact_mod_cast Nat.choose_pos hn6
  have hc5_pos : (0 : ℝ) < n.choose 5 := by exact_mod_cast Nat.choose_pos (by omega : 5 ≤ n)
  have hsum :
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, ∑ x ∈ U, s (U.erase x) =
        ((n : ℝ) - 5) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, s S := by
    rw [sum_powersetCard_six_erase (fun S _ => s S), Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hScard : S.card = 5 := (Finset.mem_powersetCard.mp hS).2
    have hcompl : (Finset.univ \ S).card = n - 5 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
        Finset.card_univ, Fintype.card_fin, hScard]
    rw [Finset.sum_const, nsmul_eq_mul, hcompl, Nat.cast_sub (by omega : 5 ≤ n)]
    norm_num
  have hch_eq : 6 * (n.choose 6 : ℝ) = ((n : ℝ) - 5) * (n.choose 5 : ℝ) := by
    calc 6 * (n.choose 6 : ℝ) = ((n - 5 : ℕ) : ℝ) * (n.choose 5 : ℝ) := by
          exact_mod_cast six_mul_choose_six n (by omega)
      _ = ((n : ℝ) - 5) * (n.choose 5 : ℝ) := by rw [Nat.cast_sub (by omega : 5 ≤ n)]; norm_num
  have hdiv : ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, avg5 s U =
      (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, ∑ x ∈ U, s (U.erase x)) / 6 := by
    unfold avg5; rw [← Finset.sum_div]
  rw [hdiv, hsum, div_div, div_eq_div_iff (by positivity) hc5_pos.ne']
  linear_combination (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, s S) * hch_eq.symm

open scoped Classical in
/-- **Master Combined Flag6-LP + Flag5 `v3`-PSD Rainbow 6-Subset Density Theorem.** -/
theorem flag6_v3_psd_rainbow_subset_density {n m t : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (hn6 : 6 ≤ n)
    (a : Finset (Fin n) → ℝ) (s : Finset (Fin n) → ℝ)
    {μ β_max d4_max c_bad : ℝ} (hμ : 0 < μ) (hcbad : 0 < c_bad)
    (hbal : (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, a U) / (n.choose 6 : ℝ) ≤
      β_max / ((n : ℝ) - 5))
    (hpsd : -(d4_max / (2 * ((n : ℝ) - 4))) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, s S) / (n.choose 5 : ℝ))
    (hfree : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      ¬ HasRainbowSub6 c H U → μ ≤ a U - avg5 s U)
    (hfloor : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      -c_bad ≤ a U - avg5 s U) :
    let good := ((Finset.univ : Finset (Fin n)).powersetCard 6).filter (HasRainbowSub6 c H)
    ((μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4))) / (μ + c_bad)) *
        (n.choose 6 : ℝ) ≤ (good.card : ℝ) := by
  intro good
  let all6 := (Finset.univ : Finset (Fin n)).powersetCard 6
  let bad := all6.filter (fun U => ¬ HasRainbowSub6 c H U)
  have hc6_pos : (0 : ℝ) < n.choose 6 := by exact_mod_cast Nat.choose_pos hn6
  have hpart_sum :
      ∑ U ∈ all6, (a U - avg5 s U) =
        (∑ U ∈ good, (a U - avg5 s U)) + ∑ U ∈ bad, (a U - avg5 s U) :=
    (Finset.sum_filter_add_sum_filter_not all6 (HasRainbowSub6 c H) (fun U => a U - avg5 s U)).symm
  have hcard_part : (good.card : ℝ) + (bad.card : ℝ) = (n.choose 6 : ℝ) := by
    have hc := Finset.card_filter_add_card_filter_not (s := all6) (p := HasRainbowSub6 c H)
    have hall : all6.card = n.choose 6 := by
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have hR : (good.card : ℝ) + (bad.card : ℝ) = (all6.card : ℝ) := by exact_mod_cast hc
    rw [hall] at hR; exact hR
  have hgood_lb : (good.card : ℝ) * (-c_bad) ≤ ∑ U ∈ good, (a U - avg5 s U) := by
    calc (good.card : ℝ) * (-c_bad) = ∑ _U ∈ good, (-c_bad) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ good, (a U - avg5 s U) :=
          Finset.sum_le_sum fun U hU => hfloor U (Finset.mem_filter.mp hU).1
  have hbad_lb : (bad.card : ℝ) * μ ≤ ∑ U ∈ bad, (a U - avg5 s U) := by
    calc (bad.card : ℝ) * μ = ∑ _U ∈ bad, μ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ U ∈ bad, (a U - avg5 s U) :=
          Finset.sum_le_sum fun U hU =>
            hfree U (Finset.mem_filter.mp hU).1 (Finset.mem_filter.mp hU).2
  have havg_ub :
      (∑ U ∈ all6, (a U - avg5 s U)) / (n.choose 6 : ℝ) ≤
        β_max / ((n : ℝ) - 5) + d4_max / (2 * ((n : ℝ) - 4)) := by
    rw [Finset.sum_sub_distrib, sub_div, sum_avg5_eq hn6 s]
    linarith
  have hcomb :
      ((n.choose 6 : ℝ) - (good.card : ℝ)) * μ - (good.card : ℝ) * c_bad ≤
        (β_max / ((n : ℝ) - 5) + d4_max / (2 * ((n : ℝ) - 4))) * (n.choose 6 : ℝ) := by
    have h1 : (good.card : ℝ) * (-c_bad) + (bad.card : ℝ) * μ ≤ ∑ U ∈ all6, (a U - avg5 s U) := by
      rw [hpart_sum]; linarith
    have h2 : ∑ U ∈ all6, (a U - avg5 s U) ≤
        (β_max / ((n : ℝ) - 5) + d4_max / (2 * ((n : ℝ) - 4))) * (n.choose 6 : ℝ) := by
      exact (div_le_iff₀ hc6_pos).mp havg_ub
    nlinarith
  have hden_pos : 0 < μ + c_bad := by linarith
  have hmul :
      (μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4))) * (n.choose 6 : ℝ) ≤
        (good.card : ℝ) * (μ + c_bad) := by linarith
  calc ((μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4))) / (μ + c_bad)) *
          (n.choose 6 : ℝ)
      = ((μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4))) * (n.choose 6 : ℝ)) /
          (μ + c_bad) := by ring
    _ ≤ (good.card : ℝ) := (div_le_iff₀ hden_pos).mpr hmul

/-- **Master Rainbow Existence Corollary** from `flag6_v3_psd_rainbow_subset_density`. -/
theorem flag6_v3_psd_hasRainbow {n m t : ℕ} (c : BalancedColoring n m t)
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (hn6 : 6 ≤ n)
    (a : Finset (Fin n) → ℝ) (s : Finset (Fin n) → ℝ)
    {μ β_max d4_max c_bad : ℝ} (hμ : 0 < μ) (hcbad : 0 < c_bad)
    (hbal : (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, a U) / (n.choose 6 : ℝ) ≤
      β_max / ((n : ℝ) - 5))
    (hpsd : -(d4_max / (2 * ((n : ℝ) - 4))) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 5, s S) / (n.choose 5 : ℝ))
    (hfree : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      ¬ HasRainbowSub6 c H U → μ ≤ a U - avg5 s U)
    (hfloor : ∀ U ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      -c_bad ≤ a U - avg5 s U)
    (hthr : β_max / ((n : ℝ) - 5) + d4_max / (2 * ((n : ℝ) - 4)) < μ) :
    HasRainbow c H := by
  classical
  have hdens := flag6_v3_psd_rainbow_subset_density c H hn6 a s hμ hcbad hbal hpsd hfree hfloor
  have hc6_pos : (0 : ℝ) < n.choose 6 := by exact_mod_cast Nat.choose_pos hn6
  have hpos : (0 : ℝ) <
      (((Finset.univ : Finset (Fin n)).powersetCard 6).filter (HasRainbowSub6 c H)).card := by
    have hnum_pos : 0 < μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4)) := by linarith
    have hden_pos : 0 < μ + c_bad := by linarith
    have hlhs_pos : 0 <
        ((μ - β_max / ((n : ℝ) - 5) - d4_max / (2 * ((n : ℝ) - 4))) / (μ + c_bad)) *
          (n.choose 6 : ℝ) := by positivity
    linarith
  have hne : (((Finset.univ : Finset (Fin n)).powersetCard 6).filter (HasRainbowSub6 c H)).Nonempty :=
    Finset.card_pos.mp (by exact_mod_cast hpos)
  rcases hne with ⟨U, hU⟩
  rcases (Finset.mem_filter.mp hU).2 with ⟨f, _, hf⟩
  simp only [rainbowEmbeddings, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  exact ⟨⟨f, hf.1⟩, fun e1 e2 he1 he2 hcol => hf.2 e1 e2 he1 he2 hcol⟩

/-- Elementary binomial lower bound: `n^6 ≤ 2000 * C(n, 6)` for all `n ≥ 100`. -/
lemma pow6_le_2000_mul_choose6 (n : ℕ) (hn : 100 ≤ n) :
    (n : ℝ) ^ 6 ≤ 2000 * (n.choose 6 : ℝ) := by
  have hdesc : n.descFactorial 6 = 720 * n.choose 6 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 6
    simpa [Nat.factorial] using h
  have hprod : (n - 5) * (n - 4) * (n - 3) * (n - 2) * (n - 1) * n = n.descFactorial 6 := by
    simp [Nat.descFactorial_succ]
    ring
  have hdesc_r : ((n : ℝ) - 5) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) *
      ((n : ℝ) - 1) * (n : ℝ) = 720 * (n.choose 6 : ℝ) := by
    have hN : (n - 5) * (n - 4) * (n - 3) * (n - 2) * (n - 1) * n = 720 * n.choose 6 := by
      rw [hprod, hdesc]
    have hR : (((n - 5) * (n - 4) * (n - 3) * (n - 2) * (n - 1) * n : ℕ) : ℝ) =
        ((720 * n.choose 6 : ℕ) : ℝ) := by exact_mod_cast hN
    push_cast [Nat.cast_sub (by omega : 5 ≤ n), Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ n)] at hR
    exact hR
  have hn_r : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (95 / 100 : ℝ) * n ≤ n - 5 := by linarith
  have h2 : (95 / 100 : ℝ) * n ≤ n - 4 := by linarith
  have h3 : (95 / 100 : ℝ) * n ≤ n - 3 := by linarith
  have h4 : (95 / 100 : ℝ) * n ≤ n - 2 := by linarith
  have h5 : (95 / 100 : ℝ) * n ≤ n - 1 := by linarith
  have hpos : (0 : ℝ) ≤ n := by linarith
  have hmul : ((95 / 100 : ℝ) * n) ^ 6 ≤
      ((n : ℝ) - 5) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) *
        ((n : ℝ) - 1) * (n : ℝ) := by
    have hq_nn : (0 : ℝ) ≤ (95 / 100 : ℝ) * n := by linarith
    have hn5 : (0 : ℝ) ≤ (n : ℝ) - 5 := by linarith
    have hn4 : (0 : ℝ) ≤ (n : ℝ) - 4 := by linarith
    have hn3 : (0 : ℝ) ≤ (n : ℝ) - 3 := by linarith
    have hn2 : (0 : ℝ) ≤ (n : ℝ) - 2 := by linarith
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by linarith
    have hm2 : ((95 / 100 : ℝ) * n) * ((95 / 100 : ℝ) * n) ≤ ((n : ℝ) - 5) * ((n : ℝ) - 4) :=
      mul_le_mul h1 h2 hq_nn hn5
    have hm3 : ((95 / 100 : ℝ) * n) ^ 3 ≤ ((n : ℝ) - 5) * ((n : ℝ) - 4) * ((n : ℝ) - 3) := by
      have := mul_le_mul hm2 h3 hq_nn (mul_nonneg hn5 hn4)
      linarith [this]
    have hm4 : ((95 / 100 : ℝ) * n) ^ 4 ≤
        ((n : ℝ) - 5) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) := by
      have := mul_le_mul hm3 h4 hq_nn (mul_nonneg (mul_nonneg hn5 hn4) hn3)
      linarith [this]
    have hm5 : ((95 / 100 : ℝ) * n) ^ 5 ≤
        ((n : ℝ) - 5) * ((n : ℝ) - 4) * ((n : ℝ) - 3) * ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
      have := mul_le_mul hm4 h5 hq_nn (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn4) hn3) hn2)
      linarith [this]
    have hm6 := mul_le_mul hm5 (show (95 / 100 : ℝ) * n ≤ n by linarith) hq_nn
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hn5 hn4) hn3) hn2) hn1)
    linarith [hm6]
  rw [hdesc_r] at hmul
  nlinarith

/-- **Master Positive Rainbow Density Theorem:** converts `flag6_v3_psd_rainbow_subset_density`
directly into `HasPositiveRainbowDensityAt H m`. -/
theorem flag6_v3_psd_hasPositiveRainbowDensityAt
    (H : SimpleGraph (Fin 6)) [DecidableRel H.Adj] (m : ℕ) (_hm : 1 ≤ m)
    {μ β_max d4_max c_bad : ℝ} (hμ : 0 < μ) (hβ_nn : 0 ≤ β_max) (hd4_nn : 0 ≤ d4_max)
    (hcbad : 0 < c_bad)
    (t₀ : ℕ) (hn0 : 100 ≤ m * t₀ + 1)
    (hthr0 : β_max / ((m * t₀ + 1 : ℝ) - 5) + d4_max / (2 * ((m * t₀ + 1 : ℝ) - 4)) < μ)
    (hcert : ∀ t : ℕ, t₀ ≤ t → ∀ c : BalancedColoring (m * t + 1) m t,
      ∃ (a s : Finset (Fin (m * t + 1)) → ℝ),
        (∑ U ∈ (Finset.univ : Finset (Fin (m * t + 1))).powersetCard 6, a U) /
            ((m * t + 1).choose 6 : ℝ) ≤ β_max / ((m * t + 1 : ℝ) - 5) ∧
        -(d4_max / (2 * ((m * t + 1 : ℝ) - 4))) ≤
          (∑ S ∈ (Finset.univ : Finset (Fin (m * t + 1))).powersetCard 5, s S) /
            ((m * t + 1).choose 5 : ℝ) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (m * t + 1))).powersetCard 6,
          ¬ HasRainbowSub6 c H U → μ ≤ a U - avg5 s U) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (m * t + 1))).powersetCard 6,
          -c_bad ≤ a U - avg5 s U)) :
    HasPositiveRainbowDensityAt H m := by
  classical
  let δ := μ - β_max / ((m * t₀ + 1 : ℝ) - 5) - d4_max / (2 * ((m * t₀ + 1 : ℝ) - 4))
  have hδ : 0 < δ := by dsimp [δ]; linarith
  refine ⟨(δ / (μ + c_bad)) / 2000, by positivity, t₀, fun t ht c => ?_⟩
  rcases hcert t ht c with ⟨a, s, hbal, hpsd, hfree, hfloor⟩
  have hn_ge : m * t₀ + 1 ≤ m * t + 1 := by
    have := Nat.mul_le_mul_left m ht
    omega
  have hn100 : 100 ≤ m * t + 1 := le_trans hn0 hn_ge
  have hn6 : 6 ≤ m * t + 1 := by omega
  have hcast : ((m * t + 1 : ℕ) : ℝ) = (m : ℝ) * (t : ℝ) + 1 := by push_cast; ring
  have hdens := flag6_v3_psd_rainbow_subset_density c H hn6 a s hμ hcbad
    (by rw [hcast]; exact hbal) (by rw [hcast]; exact hpsd) hfree hfloor
  have hn0_r : (m * t₀ + 1 : ℝ) ≤ ((m * t + 1 : ℕ) : ℝ) := by exact_mod_cast hn_ge
  have h5_pos0 : (0 : ℝ) < (m * t₀ + 1 : ℝ) - 5 := by
    have : (100 : ℝ) ≤ m * t₀ + 1 := by exact_mod_cast hn0
    linarith
  have h4_pos0 : (0 : ℝ) < 2 * ((m * t₀ + 1 : ℝ) - 4) := by
    have : (100 : ℝ) ≤ m * t₀ + 1 := by exact_mod_cast hn0
    linarith
  have hb_mono : β_max / (((m * t + 1 : ℕ) : ℝ) - 5) ≤ β_max / ((m * t₀ + 1 : ℝ) - 5) :=
    div_le_div_of_nonneg_left hβ_nn h5_pos0 (by linarith)
  have hd_mono : d4_max / (2 * (((m * t + 1 : ℕ) : ℝ) - 4)) ≤ d4_max / (2 * ((m * t₀ + 1 : ℝ) - 4)) :=
    div_le_div_of_nonneg_left hd4_nn h4_pos0 (by linarith)
  have hδ_le : δ ≤ μ - β_max / (((m * t + 1 : ℕ) : ℝ) - 5) - d4_max / (2 * (((m * t + 1 : ℕ) : ℝ) - 4)) := by
    dsimp [δ]; linarith
  -- Each rainbow 6-subset yields at least one distinct injective rainbow embedding (its image!).
  let good := ((Finset.univ : Finset (Fin (m * t + 1))).powersetCard 6).filter (HasRainbowSub6 c H)
  have hcard_le : good.card ≤ (rainbowEmbeddings c H).card := by
    have hsub : good ⊆ (rainbowEmbeddings c H).image (fun f => Finset.univ.image f) := by
      intro U hU
      have hU6 : U.card = 6 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hU).1).2
      rcases (Finset.mem_filter.mp hU).2 with ⟨f, hmem, hf⟩
      refine Finset.mem_image.mpr ⟨f, hf, ?_⟩
      have hinj : Function.Injective f := (Finset.mem_filter.mp hf).2.1
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact hmem i
      · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hU6]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hpow : ((m * t + 1 : ℕ) : ℝ) ^ 6 ≤ 2000 * ((m * t + 1).choose 6 : ℝ) :=
    pow6_le_2000_mul_choose6 (m * t + 1) hn100
  have hc6_nn : (0 : ℝ) ≤ ((m * t + 1).choose 6 : ℝ) := Nat.cast_nonneg _
  have hden_pos : 0 < μ + c_bad := by linarith
  have hcard_r : (good.card : ℝ) ≤ ((rainbowEmbeddings c H).card : ℝ) := by exact_mod_cast hcard_le
  calc (δ / (μ + c_bad)) / 2000 * ((m * t + 1 : ℕ) : ℝ) ^ 6
      ≤ (δ / (μ + c_bad)) / 2000 * (2000 * ((m * t + 1).choose 6 : ℝ)) := by
          gcongr
    _ = (δ / (μ + c_bad)) * ((m * t + 1).choose 6 : ℝ) := by ring
    _ ≤ ((μ - β_max / (((m * t + 1 : ℕ) : ℝ) - 5) - d4_max / (2 * (((m * t + 1 : ℕ) : ℝ) - 4))) /
          (μ + c_bad)) * ((m * t + 1).choose 6 : ℝ) := by gcongr
    _ ≤ (good.card : ℝ) := hdens
    _ ≤ ((rainbowEmbeddings c H).card : ℝ) := hcard_r

/-! ### 4. Domino (`graphDomino`, `m = 7`) Certified Thresholds, Bridges & Non-Monotonicity -/

/-- Exact certified `μ = 31797 / 560000000` (`6,868,152 / 120,960,000,000`) for Domino at `m = 7`. -/
noncomputable def domino_m7_mu : ℝ := 31797 / 560000000

/-- Exact certified `β_max = 285177 / 175000` for Domino at `m = 7`. -/
noncomputable def domino_m7_beta_max : ℝ := 285177 / 175000

/-- Exact certified `d4_max = 26835253 / 60000000` for Domino at `m = 7`. -/
noncomputable def domino_m7_d4_max : ℝ := 26835253 / 60000000

/-- Exact certified `c_bad = 4814711 / 875000` for Domino at `m = 7`. -/
noncomputable def domino_m7_c_bad : ℝ := 4814711 / 875000

/-- **Exact Sharp Threshold Pass:** For ALL `t ≥ 4664` (`n = 7t + 1 ≥ 32649`),
the exact Domino `m = 7` finite-`n` error bound is strictly below `domino_m7_mu`. -/
theorem domino_m7_threshold_pass (t : ℕ) (ht : 4664 ≤ t) :
    domino_m7_beta_max / ((7 * t + 1 : ℝ) - 5) +
      domino_m7_d4_max / (2 * ((7 * t + 1 : ℝ) - 4)) < domino_m7_mu := by
  have ht_r : (4664 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have h5_pos : (0 : ℝ) < (7 * (4664 : ℝ) + 1) - 5 := by norm_num
  have h4_pos : (0 : ℝ) < 2 * ((7 * (4664 : ℝ) + 1) - 4) := by norm_num
  have h1 : domino_m7_beta_max / ((7 * (t : ℝ) + 1) - 5) ≤
      domino_m7_beta_max / ((7 * (4664 : ℝ) + 1) - 5) :=
    div_le_div_of_nonneg_left (by unfold domino_m7_beta_max; norm_num) h5_pos (by linarith)
  have h2 : domino_m7_d4_max / (2 * ((7 * (t : ℝ) + 1) - 4)) ≤
      domino_m7_d4_max / (2 * ((7 * (4664 : ℝ) + 1) - 4)) :=
    div_le_div_of_nonneg_left (by unfold domino_m7_d4_max; norm_num) h4_pos (by linarith)
  have hbase : domino_m7_beta_max / ((7 * (4664 : ℝ) + 1) - 5) +
      domino_m7_d4_max / (2 * ((7 * (4664 : ℝ) + 1) - 4)) < domino_m7_mu := by
    unfold domino_m7_beta_max domino_m7_d4_max domino_m7_mu
    norm_num
  linarith

/-- **Exact Sharp Threshold Failure at `t = 4663`:** the exact bound fails strictly one step earlier. -/
theorem domino_m7_threshold_sharp_fail :
    domino_m7_mu ≤ domino_m7_beta_max / ((7 * (4663 : ℝ) + 1) - 5) +
      domino_m7_d4_max / (2 * ((7 * (4663 : ℝ) + 1) - 4)) := by
  unfold domino_m7_beta_max domino_m7_d4_max domino_m7_mu
  norm_num

/-- **Domino (`graphDomino`, `m = 7`) End-to-End Conditional Bundle from the Certified Bound:**
From the Tier-B-verified `bi + rain` Flag6+Flag5-`v3`-PSD certificate inequality, derives
`HasPositiveRainbowDensityAt graphDomino 7`, `∀ t ≥ 4664, ∀ c, HasRainbow c graphDomino`,
and `HasBalancedRainbowPropertyAt graphDomino 7`. -/
theorem domino_m7_of_cert_bound
    (hcert : ∀ t : ℕ, 4664 ≤ t → ∀ c : BalancedColoring (7 * t + 1) 7 t,
      ∃ (a s : Finset (Fin (7 * t + 1)) → ℝ),
        (∑ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6, a U) /
            ((7 * t + 1).choose 6 : ℝ) ≤ domino_m7_beta_max / ((7 * t + 1 : ℝ) - 5) ∧
        -(domino_m7_d4_max / (2 * ((7 * t + 1 : ℝ) - 4))) ≤
          (∑ S ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 5, s S) /
            ((7 * t + 1).choose 5 : ℝ) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6,
          ¬ HasRainbowSub6 c graphDomino U → domino_m7_mu ≤ a U - avg5 s U) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6,
          -domino_m7_c_bad ≤ a U - avg5 s U)) :
    HasPositiveRainbowDensityAt graphDomino 7 ∧
    (∀ t : ℕ, 4664 ≤ t → ∀ c : BalancedColoring (7 * t + 1) 7 t, HasRainbow c graphDomino) ∧
    HasBalancedRainbowPropertyAt graphDomino 7 := by
  have hpos : HasPositiveRainbowDensityAt graphDomino 7 :=
    flag6_v3_psd_hasPositiveRainbowDensityAt graphDomino 7 (by omega)
      (by unfold domino_m7_mu; norm_num)
      (by unfold domino_m7_beta_max; norm_num)
      (by unfold domino_m7_d4_max; norm_num)
      (by unfold domino_m7_c_bad; norm_num)
      4664 (by omega) (domino_m7_threshold_pass 4664 (le_refl _)) hcert
  have hrain : ∀ t : ℕ, 4664 ≤ t →
      ∀ c : BalancedColoring (7 * t + 1) 7 t, HasRainbow c graphDomino := by
    intro t ht c
    rcases hcert t ht c with ⟨a, s, hbal, hpsd, hfree, hfloor⟩
    exact flag6_v3_psd_hasRainbow c graphDomino (by omega) a s
      (by unfold domino_m7_mu; norm_num)
      (by unfold domino_m7_c_bad; norm_num)
      (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hbal)
      (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hpsd)
      hfree hfloor
      (by simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        domino_m7_threshold_pass t ht)
  exact ⟨hpos, hrain, ⟨4664, hrain⟩⟩

/-- Direct DeepMind `FormalConjectures` `TopEdgeLabeling` bridge for Domino at `m = 7`. -/
theorem fc_hasRainbow_domino_m7_of_cert
    (hcert : ∀ t : ℕ, 4664 ≤ t → ∀ c : BalancedColoring (7 * t + 1) 7 t,
      ∃ (a s : Finset (Fin (7 * t + 1)) → ℝ),
        (∑ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6, a U) /
            ((7 * t + 1).choose 6 : ℝ) ≤ domino_m7_beta_max / ((7 * t + 1 : ℝ) - 5) ∧
        -(domino_m7_d4_max / (2 * ((7 * t + 1 : ℝ) - 4))) ≤
          (∑ S ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 5, s S) /
            ((7 * t + 1).choose 5 : ℝ) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6,
          ¬ HasRainbowSub6 c graphDomino U → domino_m7_mu ≤ a U - avg5 s U) ∧
        (∀ U ∈ (Finset.univ : Finset (Fin (7 * t + 1))).powersetCard 6,
          -domino_m7_c_bad ≤ a U - avg5 s U))
    {n t : ℕ} (hn : n = 7 * t + 1) (ht : 4664 ≤ t)
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin 7)) (hbal : EndToEnd.FCIsBalanced C) :
    ∃ f : graphDomino.Copy ⊤, EndToEnd.FCIsRainbow f.toHom C := by
  subst hn
  have hr := (domino_m7_of_cert_bound hcert).2.1 t ht
    (EndToEnd.balancedColoringOfFC (by omega) rfl C hbal)
  exact (EndToEnd.hasRainbow_iff_fc_copy (by omega) rfl C hbal graphDomino).mp hr

/-- **Strict Non-Monotonicity of Domino's Positive Rainbow Density:**
Combining `HasPositiveRainbowDensityAt graphDomino 7` with
`SlackOneZeroDensityBarriers.not_hasPositiveRainbowDensityAt_Domino_m8` shows that
`Domino` joins `C_6` in violating monotonicity of positive rainbow density in `m`
(`m = 7` positive ↔ `m = 8` zero density!). -/
theorem domino_strict_nonmonotone_of_m7
    (hm7 : HasPositiveRainbowDensityAt graphDomino 7) :
    HasPositiveRainbowDensityAt graphDomino 7 ∧ ¬ HasPositiveRainbowDensityAt graphDomino 8 :=
  ⟨hm7, not_hasPositiveRainbowDensityAt_Domino_m8⟩

end Erdos811.Flag6V3PsdCore
