import Erdos811.Core
import Erdos811.CkUniform
import Erdos811.TwoK3Bowtie
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers

/-!
# Universal Slack-`+2` Eulerian Zero-Density Barriers & Exact Sharpness of `m ≥ k + 3`

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, standard axioms `[propext, Classical.choice, Quot.sound]` only).

Proves that in the exactly balanced characteristic-2 coloring `latinZ2dColoring`
(`m = 2^d`, `d ≥ 2`), the identity `∑ x : Z2Vec d, x = 0` forbids omitting ANY two
distinct colors from a zero-sum edge set:

1. **`two_omitted_sum_ne_zero_Z2Vec`**: For all `d ≥ 2` and `S : Finset (Z2Vec d)` with
   `S.card + 2 = Fintype.card (Z2Vec d)`, we have `∑ x ∈ S, x ≠ 0`.
2. **`not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian`**: For ALL `d ≥ 2`, `v ≥ 2`,
   and ANY Eulerian graph `H` on `Fin v` with `e(H) = 2^d - 2`,
   `¬ HasPositiveRainbowDensityAt H (2^d)`.
3. **`not_hasPositiveRainbowDensityAt_2regular_slack2`** &
   **`not_hasPositiveRainbowDensityAt_cycle_slack2`**: For ALL `d ≥ 3`, EVERY 2-regular
   graph on `2^d - 2` vertices — in particular the cycle `C_{2^d - 2}` (e.g., `C_6(8)`,
   `C_{14}(16)`, `C_{30}(32)`, ...) — has **zero rainbow density at `m = k + 2`**.
   This proves **`m ≥ k + 3` is sharp for all positive-density cycle proofs**
   (Flag Algebra, SDP, Janson, random-walk closing).
4. **Strict positive-slack separation at `m = 8` (`e = 6`, slack `+2`)**:
   - `not_hasPositiveRainbowDensityAt_C6_m8`, `_2K3_m8`, `_Bowtie_m8`
   - `bowtie_m8_property_without_positive_density` (`HasBalancedRainbowPropertyAt graphBowtie 8 ∧ ¬ HasPositiveRainbowDensityAt graphBowtie 8`)
   - `twoK3_m8_property_without_positive_density` (`HasBalancedRainbowPropertyAt graph2K3 8 ∧ ¬ HasPositiveRainbowDensityAt graph2K3 8`)
   - `bowtie_strict_m0_lt_m0plus` (`¬ HasBalancedRainbowPropertyAt graphBowtie 7 ∧ (∀ m ≥ 8, HasBalancedRainbowPropertyAt graphBowtie m) ∧ ¬ HasPositiveRainbowDensityAt graphBowtie 8`)
   - `twoK3_strict_m0_lt_m0plus` (`¬ HasBalancedRainbowPropertyAt graph2K3 7 ∧ (∀ m ≥ 8, HasBalancedRainbowPropertyAt graph2K3 m) ∧ ¬ HasPositiveRainbowDensityAt graph2K3 8`)
5. **Exact 2-pendant sharpness of `≥ 3` spare edges outside an Eulerian 2-core**:
   - `not_hasPositiveRainbowDensity_eulerian_plus_two_pendants`
   - `not_hasPositiveRainbowDensity_cycle_plus_two_pendants` (`∀ d ≥ 3`, `C_{2^d - 2} + 2 pendants` at `m = e(H) = 2^d`)
   - `not_hasPositiveRainbowDensity_C6_plus_two_pendants` (`C_6 + 2 pendants` at `m = 8`).
-/

namespace Erdos811.SlackTwoZeroDensityBarriers

open Finset Erdos811 Erdos811.ZeroDensityBarriers Erdos811.SlackOneZeroDensityBarriers
open scoped BigOperators

/-! ### 1. Core Algebraic Lemma: Two Omitted Colors in `Z_2^d` Never Sum to Zero -/

/-- For all `d ≥ 2`, removing any two distinct elements from `Z2Vec d` leaves a subset
whose sum is nonzero (since `∑ x : Z2Vec d, x = 0` and `c₁ + c₂ = 0 → c₁ = c₂`). -/
lemma two_omitted_sum_ne_zero_Z2Vec {d : ℕ} (hd : 2 ≤ d)
    (S : Finset (Z2Vec d)) (hcard : S.card + 2 = Fintype.card (Z2Vec d)) :
    ∑ x ∈ S, x ≠ 0 := by
  have hcompl_card : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S), Finset.card_univ]
    omega
  rcases Finset.card_eq_two.mp hcompl_card with ⟨c₁, c₂, hne, hcs⟩
  have hc1_not : c₁ ∉ S :=
    (Finset.mem_sdiff.mp (by rw [hcs]; simp)).2
  have hc2_not : c₂ ∉ S :=
    (Finset.mem_sdiff.mp (by rw [hcs]; simp)).2
  have huniv : insert c₁ (insert c₂ S) = Finset.univ := by
    ext x
    simp only [mem_insert, mem_univ, iff_true]
    by_cases hx : x ∈ S
    · exact Or.inr (Or.inr hx)
    · have : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨mem_univ x, hx⟩
      rw [hcs] at this
      simp only [mem_insert, mem_singleton] at this
      exact this.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hc1_not_ins : c₁ ∉ insert c₂ S := by
    simp [hne, hc1_not]
  have hsum_all : c₁ + (c₂ + ∑ x ∈ S, x) = 0 := by
    have h0 := z2_sum_univ_eq_zero hd
    rw [← huniv, Finset.sum_insert hc1_not_ins, Finset.sum_insert hc2_not] at h0
    exact h0
  intro hsum0
  rw [hsum0, add_zero] at hsum_all
  exact hne (z2_eq_of_add_eq_zero hsum_all)

/-! ### 2. Repair-Edge Counting Bound for `latinZ2dColoring` -/

private lemma card_rainbowEmbeddings_le_Z2d_aux {d k v e_cnt : ℕ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (he : H.edgeFinset.card = e_cnt)
    (he_le : e_cnt ≤ 2 ^ d)
    (hhits : ∀ g : Fin v → Z2Vert d k,
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ u w : Fin v, H.Adj u w ∧ isZ2Repair (g u) (g w)) :
    (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      6 * 2 ^ d * (2 ^ d * (2 ^ d * k) + 1) ^ (v - 1) := by
  let n := 2 ^ d * (2 ^ d * k) + 1
  let m := 2 ^ d
  let s := 2 ^ d * k
  let eV : Z2Vert d k ≃ Fin n := Fintype.equivFinOfCardEq (card_Z2Vert d k)
  let eC : Z2Vec d ≃ Fin m := Fintype.equivFinOfCardEq (card_Z2Vec d)
  let R : Finset (Z2Vert d k × Z2Vert d k) :=
    Finset.univ.filter (fun p => isZ2Repair p.1 p.2)
  let E_ord : Finset (Fin v × Fin v) :=
    Finset.univ.filter (fun p => H.Adj p.1 p.2)
  have hcov : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card ≤
      ∑ uw ∈ E_ord, ∑ p ∈ R,
        (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card := by
    have hmap : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card =
        ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card := by
      symm
      refine Finset.card_image_of_injective _ (fun f₁ f₂ h => ?_)
      funext u; exact eV.symm.injective (congrFun h u)
    rw [hmap]
    let bigU : Finset (Fin v → Z2Vert d k) :=
      E_ord.biUnion (fun uw => R.biUnion (fun p =>
        Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)))
    have hsub : (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u)) ⊆ bigU := by
      intro g hg
      rcases Finset.mem_image.mp hg with ⟨f, hf, rfl⟩
      have hrain := (mem_filter.mp hf).2.2
      have hrain_g : ∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
          z2Col (eV.symm (f u₁)) (eV.symm (f v₁)) = z2Col (eV.symm (f u₂)) (eV.symm (f v₂)) →
          s(u₁, v₁) = s(u₂, v₂) := fun u₁ v₁ u₂ v₂ h₁ h₂ hc =>
        hrain u₁ v₁ u₂ v₂ h₁ h₂ (congrArg eC hc)
      rcases hhits (fun u => eV.symm (f u)) hrain_g with ⟨u, w, huw, hrep⟩
      refine mem_biUnion.mpr ⟨(u, w), mem_filter.mpr ⟨mem_univ _, huw⟩, ?_⟩
      refine mem_biUnion.mpr ⟨(eV.symm (f u), eV.symm (f w)), mem_filter.mpr ⟨mem_univ _, hrep⟩, ?_⟩
      simp
    calc ((rainbowEmbeddings (latinZ2dColoring d k hd hk) H).image (fun f u => eV.symm (f u))).card
        ≤ bigU.card := Finset.card_le_card hsub
      _ ≤ ∑ uw ∈ E_ord, (R.biUnion (fun p =>
            Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ uw ∈ E_ord, ∑ p ∈ R,
            (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card :=
          Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le
  have hfib : ∀ uw ∈ E_ord, ∀ p ∈ R,
      (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        n ^ (v - 2) := by
    intro uw huw p _
    have hne : uw.1 ≠ uw.2 := H.ne_of_adj (mem_filter.mp huw).2
    let rem : Finset (Fin v) := (Finset.univ.erase uw.1).erase uw.2
    have hrem_card : rem.card = v - 2 := by
      have h2 : uw.2 ∈ Finset.univ.erase uw.1 := Finset.mem_erase.mpr ⟨hne.symm, mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    have hcard_eq : (Finset.univ.filter (fun g : Fin v → Z2Vert d k => g uw.1 = p.1 ∧ g uw.2 = p.2)).card ≤
        Fintype.card ({x : Fin v // x ∈ rem} → Z2Vert d k) := by
      refine Finset.card_le_card_of_injOn (fun g x => g x.1) (fun _ _ => mem_univ _) ?_
      intro g₁ hg₁ g₂ hg₂ heq
      have h₁ := (mem_filter.mp hg₁).2
      have h₂ := (mem_filter.mp hg₂).2
      funext u
      by_cases h_u1 : u = uw.1
      · subst h_u1; exact h₁.1.trans h₂.1.symm
      · by_cases h_u2 : u = uw.2
        · subst h_u2; exact h₁.2.trans h₂.2.symm
        · have hmem : u ∈ rem := Finset.mem_erase.mpr ⟨h_u2, Finset.mem_erase.mpr ⟨h_u1, mem_univ _⟩⟩
          exact congrFun heq ⟨u, hmem⟩
    refine le_trans hcard_eq (le_of_eq ?_)
    rw [Fintype.card_fun, Fintype.card_coe, hrem_card, card_Z2Vert d k]
  have hEord_le : E_ord.card ≤ 2 * m := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have : E_ord.card = ∑ u : Fin v, H.degree u := by
      simp_rw [← SimpleGraph.card_neighborFinset_eq_degree]
      change (Finset.univ.filter (fun p : Fin v × Fin v => H.Adj p.1 p.2)).card = _
      rw [Finset.card_filter, Fintype.sum_prod_type]
      congr 1; funext u
      rw [← Finset.card_filter]
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    rw [this, hhand, he]
    exact Nat.mul_le_mul_left 2 he_le
  have hR_card : R.card ≤ 3 * s * (m - 1) := card_z2Repair_le d k
  have hsm_le : s * (m - 1) ≤ n := by
    calc s * (m - 1) ≤ s * m := Nat.mul_le_mul_left s (Nat.sub_le _ _)
      _ = m * s := mul_comm _ _
      _ ≤ m * s + 1 := Nat.le_succ _
  calc (rainbowEmbeddings (latinZ2dColoring d k hd hk) H).card
      ≤ ∑ uw ∈ E_ord, ∑ _p ∈ R, n ^ (v - 2) :=
        le_trans hcov (Finset.sum_le_sum fun uw huw => Finset.sum_le_sum fun p hp => hfib uw huw p hp)
    _ = E_ord.card * (R.card * n ^ (v - 2)) := by simp [Finset.sum_const, smul_eq_mul]
    _ = E_ord.card * R.card * n ^ (v - 2) := by ring
    _ ≤ (2 * m) * (3 * n) * n ^ (v - 2) := by
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul hEord_le ?_)
        calc R.card ≤ 3 * (s * (m - 1)) := by linarith
          _ ≤ 3 * n := Nat.mul_le_mul_left 3 hsm_le
    _ = 6 * m * (n * n ^ (v - 2)) := by ring
    _ = 6 * m * n ^ (v - 1) := by
        congr 1
        have hv_eq : v - 1 = (v - 2) + 1 := by omega
        rw [hv_eq, pow_succ']

/-! ### 3. Master Slack-`+2` Eulerian Zero-Density Barrier Theorem -/

/-- **Universal Characteristic-2 Slack-`+2` Eulerian Zero-Density Barrier (`∀ d ≥ 2`)**:
Every Eulerian graph `H` (`∀ u, Even (H.degree u)`) on `v ≥ 2` vertices with
`e(H) = 2^d - 2` edges has **zero rainbow density at palette size `m = 2^d`** (slack `+2`!). -/
theorem not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian {d v : ℕ} (hd : 2 ≤ d) (hv : 2 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = 2 ^ d - 2)
    (heven : ∀ u : Fin v, Even (H.degree u)) :
    ¬ HasPositiveRainbowDensityAt H (2 ^ d) := by
  have hodd_empty : oddVerts H = ∅ := by
    ext u
    simp only [oddVerts, mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact (Nat.not_odd_iff_even).mpr (heven u)
  have hhits : ∀ (k : ℕ) (g : Fin v → Z2Vert d k),
      (∀ u₁ v₁ u₂ v₂ : Fin v, H.Adj u₁ v₁ → H.Adj u₂ v₂ →
        z2Col (g u₁) (g v₁) = z2Col (g u₂) (g v₂) → s(u₁, v₁) = s(u₂, v₂)) →
      ∃ a b : Fin v, H.Adj a b ∧ isZ2Repair (g a) (g b) := by
    intro k g hrain
    by_contra hno
    push Not at hno
    let colEdge : Sym2 (Fin v) → Z2Vec d :=
      Sym2.lift ⟨fun a b => z2Col (g a) (g b), fun a b => z2Col_symm (g a) (g b)⟩
    have hinj : Set.InjOn colEdge (H.edgeFinset : Set (Sym2 (Fin v))) := by
      intro e₁ he₁ e₂ he₂ hc
      refine Sym2.ind (fun a₁ b₁ h₁ => Sym2.ind (fun a₂ b₂ h₂ hcol => ?_) e₂ he₂) e₁ he₁ hc
      exact hrain a₁ b₁ a₂ b₂ (SimpleGraph.mem_edgeFinset.mp h₁) (SimpleGraph.mem_edgeFinset.mp h₂)
        (by simpa [colEdge] using hcol)
    have hpow_ge : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have himg_card : (H.edgeFinset.image colEdge).card + 2 = Fintype.card (Z2Vec d) := by
      rw [Finset.card_image_of_injOn hinj, he, card_Z2Vec]
      omega
    have hsum_img : ∑ z ∈ H.edgeFinset.image colEdge, z = 0 := by
      rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      have hcongr : ∑ e ∈ H.edgeFinset, colEdge e =
          ∑ e ∈ H.edgeFinset, edgeZ2Sum (fun x => z2Label (g x)) e := by
        refine Finset.sum_congr rfl fun e he_mem => ?_
        refine Sym2.ind (fun a b h => ?_) e he_mem
        exact z2Col_eq_add_of_not_repair (hno a b (SimpleGraph.mem_edgeFinset.mp h))
      rw [hcongr, sum_edges_z2Vec_eq_sum_oddVerts H (fun x => z2Label (g x)),
        hodd_empty, Finset.sum_empty]
    exact two_omitted_sum_ne_zero_Z2Vec hd (H.edgeFinset.image colEdge) himg_card hsum_img
  rintro ⟨ε, hε, t₀, ht₀⟩
  let m := 2 ^ d
  have hm_pos : 0 < m := by positivity
  obtain ⟨k0, hk0⟩ := exists_nat_gt ((6 : ℝ) / ε)
  let k := max 1 (max t₀ k0)
  have hk1 : 1 ≤ k := le_max_left _ _
  have ht_ge : t₀ ≤ m * k := by
    calc t₀ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
      _ = 1 * k := by ring
      _ ≤ m * k := Nat.mul_le_mul_right k hm_pos
  have hk_ge_k0 : k0 ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
  let n := m * (m * k) + 1
  have hlb : ε * (n : ℝ) ^ v ≤
      ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) := by
    simpa [n, m] using ht₀ (m * k) ht_ge (latinZ2dColoring d k (by omega) hk1)
  have hub_nat := card_rainbowEmbeddings_le_Z2d_aux (by omega : 1 ≤ d) hk1 hv H he
    (Nat.sub_le _ _) (hhits k)
  have hub : ((rainbowEmbeddings (latinZ2dColoring d k (by omega) hk1) H).card : ℝ) ≤
      (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := by
    exact_mod_cast hub_nat
  have hcomb : ε * (n : ℝ) ^ v ≤ (6 * m : ℝ) * (n : ℝ) ^ (v - 1) := le_trans hlb hub
  have hpow : (n : ℝ) ^ v = (n : ℝ) * (n : ℝ) ^ (v - 1) := by
    have : v = (v - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow, ← mul_assoc] at hcomb
  have hlin : ε * (n : ℝ) ≤ (6 * m : ℝ) := le_of_mul_le_mul_right hcomb (by positivity)
  have hgt : (6 * m : ℝ) < ε * (n : ℝ) := by
    have h1 : (6 : ℝ) < ε * (k : ℝ) := by
      have : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_k0
      have : (6 : ℝ) / ε < (k : ℝ) := lt_of_lt_of_le hk0 this
      have := (div_lt_iff₀ hε).mp this
      linarith
    have h2 : (m : ℝ) * (k : ℝ) < (n : ℝ) := by
      have : m * k < n := by
        calc m * k = 1 * (m * k) := by ring
          _ ≤ m * (m * k) := Nat.mul_le_mul_right _ hm_pos
          _ < m * (m * k) + 1 := Nat.lt_succ_self _
      exact_mod_cast this
    nlinarith
  linarith

/-! ### 4. Infinite 2-Regular & Cycle Slack-`+2` Barriers (Sharpness of `m ≥ k + 3`) -/

/-- Every 2-regular graph on `2^d - 2` vertices (`d ≥ 3`) has zero rainbow density at `m = 2^d`. -/
theorem not_hasPositiveRainbowDensityAt_2regular_slack2 {d : ℕ} (hd : 3 ≤ d)
    (H : SimpleGraph (Fin (2 ^ d - 2))) [DecidableRel H.Adj]
    (hreg : ∀ u : Fin (2 ^ d - 2), H.degree u = 2) :
    ¬ HasPositiveRainbowDensityAt H (2 ^ d) := by
  have hpow_ge : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  have hv : 2 ≤ 2 ^ d - 2 := by omega
  have he : H.edgeFinset.card = 2 ^ d - 2 := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ u : Fin (2 ^ d - 2), H.degree u = 2 * (2 ^ d - 2) := by
      simp [hreg, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  have heven : ∀ u : Fin (2 ^ d - 2), Even (H.degree u) := fun u => by
    rw [hreg u]; exact ⟨1, rfl⟩
  exact not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian (by omega) hv H he heven

private lemma graphCycle_degree_eq_two {k : ℕ} (hk : 3 ≤ k) (i : Fin k) :
    (graphCycle k).degree i = 2 := by
  let nxt : Fin k := ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  let prv : Fin k := ⟨(i.val + k - 1) % k, Nat.mod_lt _ (by omega)⟩
  have hne_np : nxt ≠ prv := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [nxt, prv] at hv
    by_cases h1 : i.val + 1 < k
    · by_cases h0 : i.val = 0
      · rw [h0] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 < k), show 0 + k - 1 = k - 1 by omega,
          Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv
        omega
      · rw [Nat.mod_eq_of_lt h1, show i.val + k - 1 = (i.val - 1) + k by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv
        omega
    · have hi : i.val = k - 1 := by omega
      rw [hi, show k - 1 + 1 = k by omega, Nat.mod_self,
        show k - 1 + k - 1 = (k - 2) + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : k - 2 < k)] at hv
      omega
  have hn_eq : (graphCycle k).neighborFinset i = {nxt, prv} := by
    ext j
    rw [SimpleGraph.mem_neighborFinset, mem_insert, mem_singleton]
    change (i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)) ↔ j = nxt ∨ j = prv
    constructor
    · rintro ⟨hne, h | h⟩
      · left; exact Fin.ext h.symm
      · right
        refine Fin.ext ?_
        dsimp [prv]
        by_cases hj : j.val + 1 < k
        · rw [Nat.mod_eq_of_lt hj] at h
          rw [show i.val + k - 1 = j.val + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt j.isLt]
        · have hjk : j.val = k - 1 := by omega
          rw [hjk, show k - 1 + 1 = k by omega, Nat.mod_self] at h
          rw [← h, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k), hjk]
    · rintro (rfl | rfl)
      · refine ⟨?_, Or.inl rfl⟩
        intro h
        have hv := congrArg Fin.val h
        dsimp [nxt] at hv
        by_cases h1 : i.val + 1 < k
        · rw [Nat.mod_eq_of_lt h1] at hv; omega
        · have hi : i.val = k - 1 := by omega
          rw [hi, show k - 1 + 1 = k by omega, Nat.mod_self] at hv; omega
      · refine ⟨?_, Or.inr ?_⟩
        · intro h
          have hv := congrArg Fin.val h
          dsimp [prv] at hv
          by_cases h0 : i.val = 0
          · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k)] at hv
            omega
          · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.val - 1 < k)] at hv
            omega
        · dsimp [prv]
          by_cases h0 : i.val = 0
          · rw [h0, show 0 + k - 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega : k - 1 < k),
              show k - 1 + 1 = k by omega, Nat.mod_self]
          · rw [show i.val + k - 1 = (i.val - 1) + k by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.val - 1 < k),
              show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, hn_eq, Finset.card_pair hne_np]

/-- **Sharpness of `m ≥ k + 3` for All Positive-Density Cycle Proofs (`∀ d ≥ 3`)**:
For every `d ≥ 3`, the cycle `C_{2^d - 2}` has **zero rainbow density at `m = 2^d = k + 2`**.
Hence no Flag Algebra, SDP, Janson, or positive-density random-walk proof can lower
`m ≥ k + 3` to `m ≥ k + 2` across all large `k`. -/
theorem not_hasPositiveRainbowDensityAt_cycle_slack2 {d : ℕ} (hd : 3 ≤ d) :
    ¬ HasPositiveRainbowDensityAt (graphCycle (2 ^ d - 2)) (2 ^ d) := by
  have hpow_ge : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  exact not_hasPositiveRainbowDensityAt_2regular_slack2 hd (graphCycle (2 ^ d - 2))
    (graphCycle_degree_eq_two (by omega))

/-- Concrete `d = 4` (`k = 14, m = 16`, slack `+2`) cycle zero-density barrier. -/
theorem not_hasPositiveRainbowDensityAt_C14_m16 :
    ¬ HasPositiveRainbowDensityAt (graphCycle 14) 16 := by
  simpa using not_hasPositiveRainbowDensityAt_cycle_slack2 (d := 4) (by decide)

/-! ### 5. Concrete `d = 3` (`e = 6, m = 8`) Corollaries & Strict Positive-Slack Separation -/

private lemma deg_eq_filter_card {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj] (u : Fin v) :
    H.degree u = (Finset.univ.filter (fun w : Fin v => H.Adj u w)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

private lemma card_edges_eq_half_sum_deg {v : ℕ} (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (e_cnt : ℕ) (h : ∑ u : Fin v, H.degree u = 2 * e_cnt) :
    H.edgeFinset.card = e_cnt := by
  have hhand := H.sum_degrees_eq_twice_card_edges
  omega

/-- `C_6` (`e = 6`) has zero rainbow density at `m = 8` (slack `+2`). -/
theorem not_hasPositiveRainbowDensityAt_C6_m8 :
    ¬ HasPositiveRainbowDensityAt graphC6 8 := by
  have he : graphC6.edgeFinset.card = 2 ^ 3 - 2 :=
    card_edges_eq_half_sum_deg graphC6 6 (by simp_rw [deg_eq_filter_card]; decide)
  have heven : ∀ u : Fin 6, Even (graphC6.degree u) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian (d := 3) (by decide) (by decide)
    graphC6 he heven

/-- `2K_3` (`e = 6`) has zero rainbow density at `m = 8` (slack `+2`). -/
theorem not_hasPositiveRainbowDensityAt_2K3_m8 :
    ¬ HasPositiveRainbowDensityAt graph2K3 8 := by
  have he : graph2K3.edgeFinset.card = 2 ^ 3 - 2 :=
    card_edges_eq_half_sum_deg graph2K3 6 (by simp_rw [deg_eq_filter_card]; decide)
  have heven : ∀ u : Fin 6, Even (graph2K3.degree u) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian (d := 3) (by decide) (by decide)
    graph2K3 he heven

/-- `Bowtie` (`e = 6`) has zero rainbow density at `m = 8` (slack `+2`). -/
theorem not_hasPositiveRainbowDensityAt_Bowtie_m8 :
    ¬ HasPositiveRainbowDensityAt graphBowtie 8 := by
  have he : graphBowtie.edgeFinset.card = 2 ^ 3 - 2 :=
    card_edges_eq_half_sum_deg graphBowtie 6 (by simp_rw [deg_eq_filter_card]; decide)
  have heven : ∀ u : Fin 5, Even (graphBowtie.degree u) := by
    intro u; rw [deg_eq_filter_card]; fin_cases u <;> decide
  exact not_hasPositiveRainbowDensityAt_Z2d_slack2_eulerian (d := 3) (by decide) (by decide)
    graphBowtie he heven

/-- **Strict Positive-Slack Separation (`Bowtie` at `m = 8`)**:
`Bowtie` satisfies the balanced rainbow property at `m = 8` (for ALL `t ≥ 1`, zero exceptions!),
yet has **zero rainbow density at `m = 8`**, ruling out all positive-density proofs even at
strict slack `+2`. -/
theorem bowtie_m8_property_without_positive_density :
    HasBalancedRainbowPropertyAt graphBowtie 8 ∧ ¬ HasPositiveRainbowDensityAt graphBowtie 8 :=
  ⟨⟨1, fun _ ht c => hasRainbow_Bowtie_ge8 c rfl (by decide) ht⟩,
    not_hasPositiveRainbowDensityAt_Bowtie_m8⟩

/-- **Strict Positive-Slack Separation (`2K_3` at `m = 8`)**:
`2K_3` satisfies the balanced rainbow property at `m = 8` (for all `t ≥ 28`),
yet has **zero rainbow density at `m = 8`**, ruling out all positive-density proofs even at
strict slack `+2`. -/
theorem twoK3_m8_property_without_positive_density :
    HasBalancedRainbowPropertyAt graph2K3 8 ∧ ¬ HasPositiveRainbowDensityAt graph2K3 8 :=
  ⟨⟨28, fun _ ht c => hasRainbow_2K3_ge8 c rfl (by decide) (by simpa [t0_2K3] using ht)⟩,
    not_hasPositiveRainbowDensityAt_2K3_m8⟩

/-- **Universal Strict `m₀ < m₀⁺` Separation (`Bowtie`: `m₀ = 8 < 9 ≤ m₀⁺`)**:
Across ALL balanced colorings and ALL `m`: `Bowtie` fails at `m = 7` (Fano powers),
succeeds for every `m ≥ 8` (all `t ≥ 1`), yet has zero positive rainbow density at `m = 8`. -/
theorem bowtie_strict_m0_lt_m0plus :
    ¬ HasBalancedRainbowPropertyAt graphBowtie 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt graphBowtie m) ∧
    ¬ HasPositiveRainbowDensityAt graphBowtie 8 := by
  refine ⟨?_, fun m hm => ⟨1, fun _ ht c => hasRainbow_Bowtie_ge8 c rfl hm ht⟩,
    not_hasPositiveRainbowDensityAt_Bowtie_m8⟩
  rintro ⟨t₀, hall⟩
  have hlt := t_f23_ge_succ t₀
  have hord := pow8_eq_f23 t₀
  have hgen : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (c : BalancedColoring n1 7 (t_f23 t₀)),
      ¬ HasRainbow c graphBowtie →
      ¬ HasRainbow (hn ▸ c : BalancedColoring n2 7 (t_f23 t₀)) graphBowtie := by
    intro n1 n2 hn c hc
    subst hn
    exact hc
  exact hgen hord (f2_3_lexPow t₀) (f2_3_lexPow_no_Bowtie t₀)
    (hall (t_f23 t₀) (by omega) (hord ▸ f2_3_lexPow t₀))

/-- **Universal Strict `m₀ < m₀⁺` Separation (`2K_3`: `m₀ = 8 < 9 ≤ m₀⁺`)**:
Across ALL balanced colorings and ALL `m`: `2K_3` fails at `m = 7` (Fano powers),
succeeds for every `m ≥ 8`, yet has zero positive rainbow density at `m = 8`. -/
theorem twoK3_strict_m0_lt_m0plus :
    ¬ HasBalancedRainbowPropertyAt graph2K3 7 ∧
    (∀ m : ℕ, 8 ≤ m → HasBalancedRainbowPropertyAt graph2K3 m) ∧
    ¬ HasPositiveRainbowDensityAt graph2K3 8 := by
  refine ⟨?_, fun m hm => ⟨t0_2K3 m, fun _ ht c => hasRainbow_2K3_ge8 c rfl hm ht⟩,
    not_hasPositiveRainbowDensityAt_2K3_m8⟩
  rintro ⟨t₀, hall⟩
  have hlt := t_f23_ge_succ t₀
  have hord := pow8_eq_f23 t₀
  have hgen : ∀ {n1 n2 : ℕ} (hn : n1 = n2) (c : BalancedColoring n1 7 (t_f23 t₀)),
      ¬ HasRainbow c graph2K3 →
      ¬ HasRainbow (hn ▸ c : BalancedColoring n2 7 (t_f23 t₀)) graph2K3 := by
    intro n1 n2 hn c hc
    subst hn
    exact hc
  exact hgen hord (f2_3_lexPow t₀) (f2_3_lexPow_no_2K3 t₀)
    (hall (t_f23 t₀) (by omega) (hord ▸ f2_3_lexPow t₀))

/-! ### 6. Exact 2-Pendant Sharpness of `≥ 3` Spare Edges Outside an Eulerian 2-Core -/

/-- Any `2^d`-edge graph (`d ≥ 3`, `v ≥ 4`) whose odd-degree vertices are four pairwise distinct
vertices `o₁, o₂, o₃, o₄` spanning two disjoint edges `(o₁, o₂)` and `(o₃, o₄)` — for instance,
any Eulerian `(2^d - 2)`-edge 2-core plus two pendant edges attached at distinct vertices —
has **zero rainbow density at zero slack `m = 2^d`**. -/
theorem not_hasPositiveRainbowDensity_eulerian_plus_two_pendants {d v : ℕ}
    (hd : 3 ≤ d) (hv : 4 ≤ v)
    (H : SimpleGraph (Fin v)) [DecidableRel H.Adj]
    (he : H.edgeFinset.card = 2 ^ d)
    (o₁ o₂ o₃ o₄ : Fin v)
    (h12 : o₁ ≠ o₂) (h13 : o₁ ≠ o₃) (h14 : o₁ ≠ o₄)
    (h23 : o₂ ≠ o₃) (h24 : o₂ ≠ o₄) (h34 : o₃ ≠ o₄)
    (hodd : oddVerts H = {o₁, o₂, o₃, o₄})
    (he1 : H.Adj o₁ o₂) (he2 : H.Adj o₃ o₄) :
    ¬ HasPositiveRainbowDensity H :=
  not_hasPositiveRainbowDensity_of_four_odd (by omega) (by omega) H he
    o₁ o₂ o₃ o₄ h12 h13 h14 h23 h24 h34 hodd he1 he2

/-- The `k`-cycle (`k ≥ 3`) with two pendant edges attached to vertices `0` and `1`:
vertices `0..k-1` form `graphCycle k`, vertex `k` is a leaf adjacent to `0`, and
vertex `k + 1` is a leaf adjacent to `1`. Total vertices `k + 2`, total edges `k + 2`. -/
def graphCyclePlusTwoPendants (k : ℕ) : SimpleGraph (Fin (k + 2)) where
  Adj u v :=
    (u.val < k ∧ v.val < k ∧ u ≠ v ∧ ((u.val + 1) % k = v.val ∨ (v.val + 1) % k = u.val)) ∨
    (1 ≤ k ∧ ((u.val = 0 ∧ v.val = k) ∨ (u.val = k ∧ v.val = 0) ∨
              (u.val = 1 ∧ v.val = k + 1) ∨ (u.val = k + 1 ∧ v.val = 1)))
  symm := ⟨fun _ _ h => by
    rcases h with ⟨h1, h2, hne, hor⟩ | ⟨hk, h | h | h | h⟩
    · exact Or.inl ⟨h2, h1, hne.symm, hor.symm⟩
    · exact Or.inr ⟨hk, Or.inr (Or.inl h.symm)⟩
    · exact Or.inr ⟨hk, Or.inl h.symm⟩
    · exact Or.inr ⟨hk, Or.inr (Or.inr (Or.inr h.symm))⟩
    · exact Or.inr ⟨hk, Or.inr (Or.inr (Or.inl h.symm))⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨_, _, hne, _⟩ | ⟨hk, ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact hne rfl
    · omega
    · omega
    · omega
    · omega⟩

instance (k : ℕ) : DecidableRel (graphCyclePlusTwoPendants k).Adj :=
  fun u v => by dsimp [graphCyclePlusTwoPendants]; infer_instance

private lemma graphCyclePlusTwoPendants_degree {k : ℕ} (hk : 3 ≤ k) (u : Fin (k + 2)) :
    (graphCyclePlusTwoPendants k).degree u =
      if u.val = 0 ∨ u.val = 1 then 3
      else if u.val < k then 2
      else 1 := by
  let H := graphCyclePlusTwoPendants k
  let emb : Fin k → Fin (k + 2) := fun i => ⟨i.val, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (k + 2) → ℕ) h)
  let leaf0 : Fin (k + 2) := ⟨k, by omega⟩
  let leaf1 : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hdeg_cyc : ∀ i : Fin k,
      (H.neighborFinset (emb i) ∩ (Finset.univ.image emb)).card = 2 := by
    intro i
    have hbij : (H.neighborFinset (emb i) ∩ (Finset.univ.image emb)).card =
        ((graphCycle k).neighborFinset i).card := by
      refine Finset.card_bij (fun x hx => ⟨x.val, by
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨j, _, rfl⟩
          exact j.isLt⟩)
        (fun x hx => by
          have hadj : H.Adj (emb i) x := (SimpleGraph.mem_neighborFinset ..).mp (Finset.mem_inter.mp hx).1
          rcases Finset.mem_image.mp (Finset.mem_inter.mp hx).2 with ⟨j, _, rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          change i ≠ ⟨(emb j).val, _⟩ ∧
            ((i.val + 1) % k = (emb j).val ∨ ((emb j).val + 1) % k = i.val)
          rcases hadj with ⟨_, _, hne, hor⟩ | ⟨_, ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩⟩
          · exact ⟨fun h => hne (by simpa [emb] using congrArg emb h), hor⟩
          · dsimp [emb] at h2; omega
          · dsimp [emb] at h1; omega
          · dsimp [emb] at h2; omega
          · dsimp [emb] at h1; omega)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h))
        (fun j hj => by
          rw [SimpleGraph.mem_neighborFinset] at hj
          change i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val) at hj
          refine ⟨emb j, Finset.mem_inter.mpr ⟨?_, Finset.mem_image_of_mem emb (mem_univ j)⟩, by ext; rfl⟩
          rw [SimpleGraph.mem_neighborFinset]
          exact Or.inl ⟨i.isLt, j.isLt, fun h => hj.1 (hemb_inj h), hj.2⟩)
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, graphCycle_degree_eq_two hk i]
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : u.val = 0
  · rw [if_pos (Or.inl h0)]
    have hu : u = emb ⟨0, by omega⟩ := Fin.ext h0
    rw [hu]
    have hsplit : H.neighborFinset (emb ⟨0, by omega⟩) =
        insert leaf0 (H.neighborFinset (emb ⟨0, by omega⟩) ∩ Finset.univ.image emb) := by
      ext x
      simp only [mem_insert, mem_inter, mem_image, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
      constructor
      · intro hadj
        rcases hadj with ⟨h0', hxv, hne', hor'⟩ | ⟨_, ⟨_, hxv⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩
        · exact Or.inr ⟨Or.inl ⟨h0', hxv, hne', hor'⟩, ⟨x.val, hxv⟩, rfl⟩
        · exact Or.inl (Fin.ext hxv)
        · change 0 = k at h1; omega
        · change 0 = 1 at h1; omega
        · change 0 = k + 1 at h1; omega
      · rintro (rfl | ⟨hadj, _⟩)
        · exact Or.inr ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩
        · exact hadj
    have hnot : leaf0 ∉ H.neighborFinset (emb ⟨0, by omega⟩) ∩ Finset.univ.image emb := by
      intro hm
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hm).2 with ⟨j, _, hj⟩
      have := congrArg Fin.val hj; dsimp [emb, leaf0] at this; omega
    rw [hsplit, Finset.card_insert_of_notMem hnot, hdeg_cyc]
  · by_cases h1 : u.val = 1
    · rw [if_pos (Or.inr h1)]
      have hu : u = emb ⟨1, by omega⟩ := Fin.ext h1
      rw [hu]
      have hsplit : H.neighborFinset (emb ⟨1, by omega⟩) =
          insert leaf1 (H.neighborFinset (emb ⟨1, by omega⟩) ∩ Finset.univ.image emb) := by
        ext x
        simp only [mem_insert, mem_inter, mem_image, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
        constructor
        · intro hadj
          rcases hadj with ⟨h0', hxv, hne', hor'⟩ | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, hxv⟩ | ⟨h1', _⟩⟩
          · exact Or.inr ⟨Or.inl ⟨h0', hxv, hne', hor'⟩, ⟨x.val, hxv⟩, rfl⟩
          · change 1 = 0 at h1'; omega
          · change 1 = k at h1'; omega
          · exact Or.inl (Fin.ext hxv)
          · change 1 = k + 1 at h1'; omega
        · rintro (rfl | ⟨hadj, _⟩)
          · exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
          · exact hadj
      have hnot : leaf1 ∉ H.neighborFinset (emb ⟨1, by omega⟩) ∩ Finset.univ.image emb := by
        intro hm
        rcases Finset.mem_image.mp (Finset.mem_inter.mp hm).2 with ⟨j, _, hj⟩
        have := congrArg Fin.val hj; dsimp [emb, leaf1] at this; omega
      rw [hsplit, Finset.card_insert_of_notMem hnot, hdeg_cyc]
    · rw [if_neg (by omega)]
      by_cases hlk : u.val < k
      · rw [if_pos hlk]
        have hu : u = emb ⟨u.val, hlk⟩ := Fin.ext rfl
        rw [hu]
        have hsub : H.neighborFinset (emb ⟨u.val, hlk⟩) =
            H.neighborFinset (emb ⟨u.val, hlk⟩) ∩ Finset.univ.image emb := by
          ext x
          simp only [mem_inter, mem_image, mem_univ, true_and, SimpleGraph.mem_neighborFinset]
          refine ⟨fun hadj => ⟨hadj, ?_⟩, fun h => h.1⟩
          rcases hadj with ⟨_, hxv, _, _⟩ | ⟨_, ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨ha, _⟩⟩
          · exact ⟨⟨x.val, hxv⟩, rfl⟩
          · exact (h0 ha).elim
          · dsimp [emb] at ha; omega
          · exact (h1 ha).elim
          · dsimp [emb] at ha; omega
        rw [hsub, hdeg_cyc]
      · rw [if_neg hlk]
        by_cases huk : u.val = k
        · have heq : H.neighborFinset u = {⟨0, by omega⟩} := by
            ext x
            simp only [SimpleGraph.mem_neighborFinset, mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨h1', _, _, _⟩ | ⟨_, ⟨h1', _⟩ | ⟨_, h2'⟩ | ⟨h1', _⟩ | ⟨h1', _⟩⟩
              · omega
              · omega
              · exact Fin.ext h2'
              · omega
              · omega
            · rintro rfl; exact Or.inr ⟨by omega, Or.inr (Or.inl ⟨huk, rfl⟩)⟩
          rw [heq, Finset.card_singleton]
        · have huk1 : u.val = k + 1 := by omega
          have heq : H.neighborFinset u = {⟨1, by omega⟩} := by
            ext x
            simp only [SimpleGraph.mem_neighborFinset, mem_singleton]
            constructor
            · intro hadj
              rcases hadj with ⟨h1', _, _, _⟩ | ⟨_, ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨h1', _⟩ | ⟨_, h2'⟩⟩
              · omega
              · omega
              · omega
              · omega
              · exact Fin.ext h2'
            · rintro rfl; exact Or.inr ⟨by omega, Or.inr (Or.inr (Or.inr ⟨huk1, rfl⟩))⟩
          rw [heq, Finset.card_singleton]

/-- **Sharpness of `≥ 3` Spare Edges Outside an Eulerian 2-Core (`∀ d ≥ 3`)**:
For every `d ≥ 3`, the unicyclic graph `C_{2^d - 2} + 2 pendants` (with `2` edges outside its
2-core and `e = m = 2^d` edges) has **zero rainbow density at zero slack**. -/
theorem not_hasPositiveRainbowDensity_cycle_plus_two_pendants {d : ℕ} (hd : 3 ≤ d) :
    ¬ HasPositiveRainbowDensity (graphCyclePlusTwoPendants (2 ^ d - 2)) := by
  have hpow_ge : 8 ≤ 2 ^ d := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  let k := 2 ^ d - 2
  have hk : 3 ≤ k := by omega
  let H := graphCyclePlusTwoPendants k
  let o₁ : Fin (k + 2) := ⟨0, by omega⟩
  let o₂ : Fin (k + 2) := ⟨k, by omega⟩
  let o₃ : Fin (k + 2) := ⟨1, by omega⟩
  let o₄ : Fin (k + 2) := ⟨k + 1, by omega⟩
  have hodd : oddVerts H = {o₁, o₂, o₃, o₄} := by
    ext u
    simp only [oddVerts, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    rw [graphCyclePlusTwoPendants_degree hk u]
    by_cases h0 : u.val = 0
    · rw [if_pos (Or.inl h0)]
      exact ⟨fun _ => Or.inl (Fin.ext h0), fun _ => ⟨1, rfl⟩⟩
    · by_cases h1 : u.val = 1
      · rw [if_pos (Or.inr h1)]
        exact ⟨fun _ => Or.inr (Or.inr (Or.inl (Fin.ext h1))), fun _ => ⟨1, rfl⟩⟩
      · rw [if_neg (by omega)]
        by_cases hlk : u.val < k
        · rw [if_pos hlk]
          constructor
          · intro ho; rcases ho with ⟨q, hq⟩; omega
          · rintro (h | h | h | h) <;>
              (have hv := congrArg (Fin.val : Fin (k + 2) → ℕ) h
               simp only [o₁, o₂, o₃, o₄] at hv; omega)
        · rw [if_neg hlk]
          constructor
          · intro _
            by_cases huk : u.val = k
            · exact Or.inr (Or.inl (Fin.ext huk))
            · have := u.isLt; exact Or.inr (Or.inr (Or.inr (Fin.ext (by change u.val = k + 1; omega))))
          · intro _; exact ⟨0, rfl⟩
  have he : H.edgeFinset.card = 2 ^ d := by
    have hhand := H.sum_degrees_eq_twice_card_edges
    have ho13 : o₁ ≠ o₃ := fun h => by
      have hv := congrArg Fin.val h; change 0 = 1 at hv; omega
    have ho24 : o₂ ≠ o₄ := fun h => by
      have hv := congrArg Fin.val h; change k = k + 1 at hv; omega
    have hsum : ∑ u : Fin (k + 2), H.degree u = 2 * (k + 2) := by
      have hsum_add : ∑ u : Fin (k + 2), (H.degree u + (if u = o₂ ∨ u = o₄ then 1 else 0)) =
          ∑ u : Fin (k + 2), (2 + (if u = o₁ ∨ u = o₃ then 1 else 0)) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [graphCyclePlusTwoPendants_degree hk u]
        by_cases h0 : u.val = 0
        · have he1 : u = o₁ := Fin.ext h0
          have hn2 : u ≠ o₂ := fun h => by have := congrArg Fin.val h; change u.val = k at this; omega
          have hn4 : u ≠ o₄ := fun h => by have := congrArg Fin.val h; change u.val = k + 1 at this; omega
          rw [if_pos (Or.inl h0), if_neg (by tauto), if_pos (Or.inl he1)]
        · by_cases h1 : u.val = 1
          · have he3 : u = o₃ := Fin.ext h1
            have hn2 : u ≠ o₂ := fun h => by have := congrArg Fin.val h; change u.val = k at this; omega
            have hn4 : u ≠ o₄ := fun h => by have := congrArg Fin.val h; change u.val = k + 1 at this; omega
            rw [if_pos (Or.inr h1), if_neg (by tauto), if_pos (Or.inr he3)]
          · rw [if_neg (by omega)]
            by_cases hlk : u.val < k
            · have hn1 : u ≠ o₁ := fun h => h0 (congrArg Fin.val h)
              have hn2 : u ≠ o₂ := fun h => by have := congrArg Fin.val h; change u.val = k at this; omega
              have hn3 : u ≠ o₃ := fun h => h1 (congrArg Fin.val h)
              have hn4 : u ≠ o₄ := fun h => by have := congrArg Fin.val h; change u.val = k + 1 at this; omega
              rw [if_pos hlk, if_neg (by tauto), if_neg (by tauto)]
            · rw [if_neg hlk]
              by_cases huk : u.val = k
              · have he2 : u = o₂ := Fin.ext huk
                have hn1 : u ≠ o₁ := fun h => h0 (congrArg Fin.val h)
                have hn3 : u ≠ o₃ := fun h => h1 (congrArg Fin.val h)
                rw [if_pos (Or.inl he2), if_neg (by tauto)]
              · have := u.isLt; have he4 : u = o₄ := Fin.ext (by change u.val = k + 1; omega)
                have hn1 : u ≠ o₁ := fun h => h0 (congrArg Fin.val h)
                have hn3 : u ≠ o₃ := fun h => h1 (congrArg Fin.val h)
                rw [if_pos (Or.inr he4), if_neg (by tauto)]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_add
      have hc13 : ∑ u : Fin (k + 2), (if u = o₁ ∨ u = o₃ then (1 : ℕ) else 0) = 2 := by
        have hs : Finset.univ.filter (fun u : Fin (k + 2) => u = o₁ ∨ u = o₃) = {o₁, o₃} := by
          ext x; simp
        rw [← Finset.card_filter, hs, Finset.card_pair ho13]
      have hc24 : ∑ u : Fin (k + 2), (if u = o₂ ∨ u = o₄ then (1 : ℕ) else 0) = 2 := by
        have hs : Finset.univ.filter (fun u : Fin (k + 2) => u = o₂ ∨ u = o₄) = {o₂, o₄} := by
          ext x; simp
        rw [← Finset.card_filter, hs, Finset.card_pair ho24]
      have hc2 : ∑ _u : Fin (k + 2), (2 : ℕ) = 2 * (k + 2) := by
        simp [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hc13, hc24, hc2] at hsum_add
      omega
    omega
  exact not_hasPositiveRainbowDensity_eulerian_plus_two_pendants hd (by omega) H he
    o₁ o₂ o₃ o₄
    (fun h => by have hv := congrArg Fin.val h; change 0 = k at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; change 0 = 1 at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; change 0 = k + 1 at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; change k = 1 at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; change k = k + 1 at hv; omega)
    (fun h => by have hv := congrArg Fin.val h; change 1 = k + 1 at hv; omega)
    hodd
    (Or.inr ⟨by omega, Or.inl ⟨rfl, rfl⟩⟩)
    (Or.inr ⟨by omega, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩)

/-- Concrete `d = 3` (`e = 8, m = 8`) corollary: `C_6 + 2 pendants` has zero rainbow density. -/
theorem not_hasPositiveRainbowDensity_C6_plus_two_pendants :
    ¬ HasPositiveRainbowDensity (graphCyclePlusTwoPendants 6) := by
  simpa using not_hasPositiveRainbowDensity_cycle_plus_two_pendants (d := 3) (by decide)

end Erdos811.SlackTwoZeroDensityBarriers
