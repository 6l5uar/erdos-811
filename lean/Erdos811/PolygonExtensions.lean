import Erdos811.DegeneracyTransition
import Erdos811.SlackEndToEnd

/-!
# Polygon 1-Factorization Extensions (`v2.5-dev`, Wave 2)

Reuses the polygon 1-factorization engine (`polyFacIdx`, `oneFacColoring`,
`card_badParts_oneFac_le`, `exists_rainbow_free_oneFac_two_of_bound`,
`card_IdistFac_le_of_order`) from `Erdos811.DegeneracyTransition` together with
`not_hasBalancedRainbowProperty_of_base` (`Erdos811.Negative`),
`not_hasBalancedRainbowProperty_of_Kab_base` (`Erdos811.TheoryOf811Ext`), and the
`FormalConjectures` equivalence bridge (`Erdos811.EndToEnd`):

1. **General complete tripartite 2-bootstrap percolation** (`isTwoPercolating_graphTripartite`)
   for every `K_{a,b,c}` with `a, b, c ≥ 2`.
2. **Single-step `K_{10}` sharpening** (`not_hasBalancedRainbowProperty_K10_N136`):
   base order `N = 136` (`M = 135, r = 3, m = 45`, ratio `0.4081 < 1`), halving `v2.0`'s `N = 271`.
3. **Complete tripartite disproofs** at `r = 3`:
   - `K_{4,7,7}` (`m = 105, M = 315, N = 316`, ratio `0.2121 < 1`),
   - `K_{5,6,7}` (`m = 107, M = 321, N = 322`, ratio `0.1707 < 1`).
4. **General uniform odd bipartite induction** (`not_hasBalancedRainbowProperty_Kab_odd_of_base`)
   instantiated for three infinite odd families:
   - `K_{7,b}` for all odd `b ≥ 23` (`not_hasBalancedRainbowProperty_K7b_odd`),
   - `K_{9,b}` for all odd `b ≥ 15` (`not_hasBalancedRainbowProperty_K9b_odd`),
   - `K_{11,b}` for all odd `b ≥ 11` (`not_hasBalancedRainbowProperty_K11b_odd`, dispatching `b = 11` to `DegeneracyTransition.not_hasBalancedRainbowProperty_K11_11`).
5. **Google DeepMind `FormalConjectures` `TopEdgeLabeling` bridges** for all headline results.

Pure kernel: 0 `sorry`, 0 `native_decide`, 0 `maxHeartbeats`, standard axioms only.
-/

namespace Erdos811.PolygonExtensions

open Finset
open scoped BigOperators
open Erdos811 Erdos811.DegeneracyTransition Erdos811.TheoryOf811

/-! ### Section 1: General Helpers (Single-Graph 1-Factorization & Telescoping Blocks) -/

private lemma chain2_mul_le {a1 a2 b1 b2 c0 c1 c2 : ℕ}
    (h1 : a1 * c0 ≤ b1 * c1) (h2 : a2 * c1 ≤ b2 * c2) :
    (a1 * a2) * c0 ≤ (b1 * b2) * c2 :=
  calc (a1 * a2) * c0 = a2 * (a1 * c0) := by ring
    _ ≤ a2 * (b1 * c1) := Nat.mul_le_mul_left _ h1
    _ = b1 * (a2 * c1) := by ring
    _ ≤ b1 * (b2 * c2) := Nat.mul_le_mul_left _ h2
    _ = (b1 * b2) * c2 := by ring

private lemma chain3_mul_le {a1 a2 a3 b1 b2 b3 c0 c1 c2 c3 : ℕ}
    (h1 : a1 * c0 ≤ b1 * c1) (h2 : a2 * c1 ≤ b2 * c2) (h3 : a3 * c2 ≤ b3 * c3) :
    (a1 * a2 * a3) * c0 ≤ (b1 * b2 * b3) * c3 := by
  have h12 := chain2_mul_le h1 h2
  have h123 := chain2_mul_le h12 h3
  simpa [mul_assoc] using h123

private lemma choose_3m_block_lb (a b q e : ℕ) (hab : a ≤ b)
    (hineq : q * 10 ^ e * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) ≤
      1000 * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1)))) :
    q * 10 ^ e * (3 * a).choose a ≤ 1000 * (3 * b).choose b := by
  have ht := choose_3m_telescope a b hab
  have hpos : 0 < ∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1)) :=
    Finset.prod_pos fun m _ => Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos m)) (Nat.succ_pos _)
  have hmul : (q * 10 ^ e * (3 * a).choose a) * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) ≤
      (1000 * (3 * b).choose b) * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) := by
    calc (q * 10 ^ e * (3 * a).choose a) * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1)))
        = (q * 10 ^ e * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1)))) * (3 * a).choose a := by ring
      _ ≤ (1000 * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1)))) * (3 * a).choose a :=
          Nat.mul_le_mul_right _ hineq
      _ = 1000 * ((3 * a).choose a * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1)))) := by ring
      _ = 1000 * ((3 * b).choose b * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1)))) := by rw [ht]
      _ = (1000 * (3 * b).choose b) * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) := by ring
  exact Nat.le_of_mul_le_mul_right hmul hpos

private lemma C30_eq : (3 * 10).choose 10 = 30045015 := by
  have h := choose_3m_telescope 0 10 (by decide)
  have h0 : (3 * 0).choose 0 = 1 := rfl
  rw [h0, one_mul] at h
  have hpos : 0 < ∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1)) :=
    Finset.prod_pos fun m _ => Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos m)) (Nat.succ_pos _)
  have heq : (3 * 10).choose 10 * (∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1))) =
      30045015 * (∏ m ∈ Finset.Ico 0 10, (2 * (m + 1) * (2 * m + 1))) := by
    rw [h]; norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

private lemma blk_10_40 :
    (1395 * 1605 * 1701) * 10 ^ 15 * (3 * 10).choose 10 ≤ (3 * 40).choose 40 := by
  have b1 : 1395 * 10 ^ 8 * (3 * 10).choose 10 ≤ 1000 * (3 * 20).choose 20 :=
    choose_3m_block_lb 10 20 1395 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b2 : 1605 * 10 ^ 8 * (3 * 20).choose 20 ≤ 1000 * (3 * 30).choose 30 :=
    choose_3m_block_lb 20 30 1605 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b3 : 1701 * 10 ^ 8 * (3 * 30).choose 30 ≤ 1000 * (3 * 40).choose 40 :=
    choose_3m_block_lb 30 40 1701 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain3_mul_le b1 b2 b3
  set c10 := (3 * 10).choose 10
  set c40 := (3 * 40).choose 40
  have hL : (1395 * 1605 * 1701) * 10 ^ 15 * 10 ^ 9 = 1395 * 10 ^ 8 * (1605 * 10 ^ 8) * (1701 * 10 ^ 8) :=
    (fun t : ℕ => by ring) 10
  have hR : (1000 * 1000 * 1000 : ℕ) = 10 ^ 9 := by norm_num
  have hmul : ((1395 * 1605 * 1701) * 10 ^ 15 * c10) * 10 ^ 9 ≤ c40 * 10 ^ 9 := by
    calc ((1395 * 1605 * 1701) * 10 ^ 15 * c10) * 10 ^ 9
        = ((1395 * 1605 * 1701) * 10 ^ 15 * 10 ^ 9) * c10 := mul_right_comm _ _ _
      _ = (1395 * 10 ^ 8 * (1605 * 10 ^ 8) * (1701 * 10 ^ 8)) * c10 := by rw [hL]
      _ ≤ (1000 * 1000 * 1000) * c40 := hc
      _ = c40 * 10 ^ 9 := by rw [hR, mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 9)

private lemma blk_40_70 :
    (1757 * 1793 * 1818) * 10 ^ 15 * (3 * 40).choose 40 ≤ (3 * 70).choose 70 := by
  have b4 : 1757 * 10 ^ 8 * (3 * 40).choose 40 ≤ 1000 * (3 * 50).choose 50 :=
    choose_3m_block_lb 40 50 1757 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b5 : 1793 * 10 ^ 8 * (3 * 50).choose 50 ≤ 1000 * (3 * 60).choose 60 :=
    choose_3m_block_lb 50 60 1793 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b6 : 1818 * 10 ^ 8 * (3 * 60).choose 60 ≤ 1000 * (3 * 70).choose 70 :=
    choose_3m_block_lb 60 70 1818 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain3_mul_le b4 b5 b6
  set c40 := (3 * 40).choose 40
  set c70 := (3 * 70).choose 70
  have hL : (1757 * 1793 * 1818) * 10 ^ 15 * 10 ^ 9 = 1757 * 10 ^ 8 * (1793 * 10 ^ 8) * (1818 * 10 ^ 8) :=
    (fun t : ℕ => by ring) 10
  have hR : (1000 * 1000 * 1000 : ℕ) = 10 ^ 9 := by norm_num
  have hmul : ((1757 * 1793 * 1818) * 10 ^ 15 * c40) * 10 ^ 9 ≤ c70 * 10 ^ 9 := by
    calc ((1757 * 1793 * 1818) * 10 ^ 15 * c40) * 10 ^ 9
        = ((1757 * 1793 * 1818) * 10 ^ 15 * 10 ^ 9) * c40 := mul_right_comm _ _ _
      _ = (1757 * 10 ^ 8 * (1793 * 10 ^ 8) * (1818 * 10 ^ 8)) * c40 := by rw [hL]
      _ ≤ (1000 * 1000 * 1000) * c70 := hc
      _ = c70 * 10 ^ 9 := by rw [hR, mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 9)

private lemma blk_70_100 :
    (1837 * 1851 * 1862) * 10 ^ 15 * (3 * 70).choose 70 ≤ (3 * 100).choose 100 := by
  have b7 : 1837 * 10 ^ 8 * (3 * 70).choose 70 ≤ 1000 * (3 * 80).choose 80 :=
    choose_3m_block_lb 70 80 1837 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b8 : 1851 * 10 ^ 8 * (3 * 80).choose 80 ≤ 1000 * (3 * 90).choose 90 :=
    choose_3m_block_lb 80 90 1851 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b9 : 1862 * 10 ^ 8 * (3 * 90).choose 90 ≤ 1000 * (3 * 100).choose 100 :=
    choose_3m_block_lb 90 100 1862 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain3_mul_le b7 b8 b9
  set c70 := (3 * 70).choose 70
  set c100 := (3 * 100).choose 100
  have hL : (1837 * 1851 * 1862) * 10 ^ 15 * 10 ^ 9 = 1837 * 10 ^ 8 * (1851 * 10 ^ 8) * (1862 * 10 ^ 8) :=
    (fun t : ℕ => by ring) 10
  have hR : (1000 * 1000 * 1000 : ℕ) = 10 ^ 9 := by norm_num
  have hmul : ((1837 * 1851 * 1862) * 10 ^ 15 * c70) * 10 ^ 9 ≤ c100 * 10 ^ 9 := by
    calc ((1837 * 1851 * 1862) * 10 ^ 15 * c70) * 10 ^ 9
        = ((1837 * 1851 * 1862) * 10 ^ 15 * 10 ^ 9) * c70 := mul_right_comm _ _ _
      _ = (1837 * 10 ^ 8 * (1851 * 10 ^ 8) * (1862 * 10 ^ 8)) * c70 := by rw [hL]
      _ ≤ (1000 * 1000 * 1000) * c100 := hc
      _ = c100 * 10 ^ 9 := by rw [hR, mul_comm]
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 9)

private lemma blk_10_100 :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015 ≤
    (3 * 100).choose 100 := by
  set c10 := (3 * 10).choose 10
  set c40 := (3 * 40).choose 40
  set c70 := (3 * 70).choose 70
  set c100 := (3 * 100).choose 100
  have hb1 : (1395 * 1605 * 1701 * 10 ^ 15) * c10 ≤ 1 * c40 := by
    rw [one_mul]; exact blk_10_40
  have hb2 : (1757 * 1793 * 1818 * 10 ^ 15) * c40 ≤ 1 * c70 := by
    rw [one_mul]; exact blk_40_70
  have hb3 : (1837 * 1851 * 1862 * 10 ^ 15) * c70 ≤ 1 * c100 := by
    rw [one_mul]; exact blk_70_100
  have hc := chain3_mul_le hb1 hb2 hb3
  have hc10 : c10 = 30045015 := C30_eq
  rw [hc10, one_mul, one_mul, one_mul] at hc
  calc (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015
      = (1395 * 1605 * 1701 * 10 ^ 15 * (1757 * 1793 * 1818 * 10 ^ 15) *
          (1837 * 1851 * 1862 * 10 ^ 15)) * 30045015 := by
        exact congrArg (· * 30045015) ((fun t : ℕ => by ring) 10)
    _ ≤ c100 := hc

private lemma step_one_block {a b q e : ℕ} (hab : a ≤ b)
    (hineq : q * 10 ^ e * (∏ m ∈ Finset.Ico a b, (2 * (m + 1) * (2 * m + 1))) ≤
      1000 * (∏ m ∈ Finset.Ico a b, (3 * (3 * m + 2) * (3 * m + 1)))) :
    q * 10 ^ e * (3 * a).choose a ≤ 1000 * (3 * b).choose b :=
  choose_3m_block_lb a b q e hab hineq

private lemma mul_choose_lt_of_bound {A B C0 C1 P Q : ℕ}
    (hC0 : 0 < C0) (hnum : A * P < B * Q) (hC : Q * C0 ≤ P * C1) :
    A * C0 < B * C1 := by
  have hmul : (A * C0) * P < (B * C1) * P :=
    calc (A * C0) * P = (A * P) * C0 := by ring
      _ < (B * Q) * C0 := Nat.mul_lt_mul_of_pos_right hnum hC0
      _ = B * (Q * C0) := by ring
      _ ≤ B * (P * C1) := Nat.mul_le_mul_left _ hC
      _ = (B * C1) * P := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

open Classical in
/-- Single-graph corollary of `card_badParts_oneFac_le`. -/
theorem exists_rainbow_free_oneFac_of_bound {k r m : ℕ}
    (hm : 1 ≤ m) (hr : 1 ≤ r) (hodd : (r * m) % 2 = 1)
    (H : SimpleGraph (Fin k)) [DecidableRel H.Adj]
    (hE : H.edgeFinset.card = m)
    (AutSet : Finset (Equiv.Perm (Fin k)))
    (hAut : ∀ σ ∈ AutSet, ∀ u v : Fin k, H.Adj (σ u) (σ v) ↔ H.Adj u v)
    (hbound : (IdistFac hm hr H).card * r ^ m < AutSet.card * (r * m).choose m) :
    ∃ c : BalancedColoring (r * m + 1) m r, ¬ HasRainbow c H := by
  let Parts := Finset.univ.filter (IsBalancedCyclicPartition r m)
  have hPpos := card_balancedCyclicPartitions_pos hm hr
  have hb := card_badParts_oneFac_le hm hr hodd le_rfl H hE AutSet hAut
  rw [Nat.choose_self, mul_one] at hb
  let Bad := Parts.filter (fun π => ∃ hπ : IsBalancedCyclicPartition r m π,
    HasRainbow (oneFacColoring hm hr hodd π hπ) H)
  have hlt : Bad.card < Parts.card := by
    by_contra hge; push Not at hge
    have hcomb : Parts.card * (AutSet.card * (r * m).choose m) ≤
        Parts.card * ((IdistFac hm hr H).card * r ^ m) :=
      calc Parts.card * (AutSet.card * (r * m).choose m)
          ≤ Bad.card * (AutSet.card * (r * m).choose m) := Nat.mul_le_mul_right _ hge
        _ ≤ Parts.card * ((IdistFac hm hr H).card * r ^ m) := hb
    have := Nat.le_of_mul_le_mul_left hcomb hPpos
    omega
  have hsub : Bad ⊆ Parts := Finset.filter_subset _ _
  have hsd := Finset.card_sdiff_add_card_eq_card hsub
  rcases Finset.card_pos.mp (by omega : 0 < (Parts \ Bad).card) with ⟨π, hπ⟩
  rcases mem_sdiff.mp hπ with ⟨hπP, hπnB⟩
  have hπb := (mem_filter.mp hπP).2
  exact ⟨oneFacColoring hm hr hodd π hπb, fun h => hπnB (mem_filter.mpr ⟨hπP, hπb, h⟩)⟩

/-! ### Section 2: General Complete Tripartite Graph `K_{a,b,c}` & 2-Bootstrap Percolation -/

/-- Complete tripartite graph `K_{a,b,c}` on `Fin (a + b + c)`. -/
def triPart (a b c : ℕ) (u : Fin (a + b + c)) : Fin 3 :=
  if u.val < a then 0 else if u.val < a + b then 1 else 2

def graphTripartite (a b c : ℕ) : SimpleGraph (Fin (a + b + c)) where
  Adj u v := triPart a b c u ≠ triPart a b c v
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

instance (a b c : ℕ) : DecidableRel (graphTripartite a b c).Adj :=
  fun u v => inferInstanceAs (Decidable (triPart a b c u ≠ triPart a b c v))

private lemma card_triPart_eq {a b c : ℕ} (p : Fin 3) :
    (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p)).card =
      match p with | 0 => a | 1 => b | 2 => c := by
  fin_cases p
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0)).card =
        (Finset.univ : Finset (Fin a)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun i _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp [triPart]; simp [i.isLt]⟩, by apply Fin.ext; rfl⟩)
    simpa using hbij
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1)).card =
        (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val - a, by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun u1 h1 u2 h2 h => by
          have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
          dsimp [triPart] at p1 p2
          have hv := congrArg Fin.val h; dsimp at hv
          apply Fin.ext; split_ifs at p1 p2 <;> omega)
        (fun i _ => ⟨⟨a + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
          dsimp [triPart]; simp [show ¬ a + i.val < a by omega, show a + i.val < a + b by omega]⟩,
          by apply Fin.ext; dsimp; omega⟩)
    simpa using hbij
  · have hbij : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2)).card =
        (Finset.univ : Finset (Fin c)).card := by
      refine Finset.card_bij (fun u hu => ⟨u.val - (a + b), by
        have hp := (mem_filter.mp hu).2; dsimp [triPart] at hp; split_ifs at hp <;> omega⟩)
        (fun _ _ => mem_univ _)
        (fun u1 h1 u2 h2 h => by
          have p1 := (mem_filter.mp h1).2; have p2 := (mem_filter.mp h2).2
          dsimp [triPart] at p1 p2
          have hv := congrArg Fin.val h; dsimp at hv
          apply Fin.ext; split_ifs at p1 p2 <;> omega)
        (fun i _ => ⟨⟨a + b + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by
          dsimp [triPart]; simp [show ¬ a + b + i.val < a by omega, show ¬ a + b + i.val < a + b by omega]⟩,
          by apply Fin.ext; dsimp; omega⟩)
    simpa using hbij

/-- **Every complete tripartite graph `K_{a,b,c}` (`a, b, c ≥ 2`) is 2-bootstrap percolating!** -/
theorem isTwoPercolating_graphTripartite {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) :
    IsTwoPercolating (graphTripartite a b c) := by
  intro S hS hclosed
  by_contra hne
  have hex : ∃ w : Fin (a + b + c), w ∉ S := by
    by_contra hall; push Not at hall
    exact hne (Finset.eq_univ_iff_forall.mpr hall)
  rcases hex with ⟨w, hw⟩
  have hout : (S.filter (fun u => triPart a b c u ≠ triPart a b c w)).card ≤ 1 := by
    have heq : S.filter (fun u => triPart a b c u ≠ triPart a b c w) =
        S.filter ((graphTripartite a b c).Adj w) :=
      Finset.filter_congr fun u _ => by simp [graphTripartite, ne_comm]
    rw [heq]; exact hclosed w hw
  have hpart_ge2 : ∀ p : Fin 3, 2 ≤ (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p)).card := by
    intro p; rw [card_triPart_eq]; fin_cases p <;> omega
  have hsame : S.filter (fun u => triPart a b c u = triPart a b c w) ∪
      S.filter (fun u => triPart a b c u ≠ triPart a b c w) = S := by
    ext u; simp only [mem_union, mem_filter]; tauto
  have hdisj : Disjoint (S.filter (fun u => triPart a b c u = triPart a b c w))
      (S.filter (fun u => triPart a b c u ≠ triPart a b c w)) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    exact (mem_filter.mp h2).2 (mem_filter.mp h1).2
  have hsum : (S.filter (fun u => triPart a b c u = triPart a b c w)).card +
      (S.filter (fun u => triPart a b c u ≠ triPart a b c w)).card = S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hsame]
  -- Pick a part q ≠ triPart w; every vertex u in q is outside S (Wait: could 1 vertex of q be in S!)
  let q : Fin 3 := if triPart a b c w = 0 then 1 else 0
  have hqw : q ≠ triPart a b c w := by
    dsimp [q]; split_ifs with h
    · rw [h]; decide
    · exact Ne.symm h
  have hq_ge2 : 2 ≤ (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = q)).card := hpart_ge2 q
  -- Either some vertex of q is NOT in S, OR all of q (≥2 vertices) are in S (contradicting hout ≤ 1!)
  have hq_not_sub : ¬ (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = q)) ⊆ S := by
    intro hsub
    have hle : (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = q)).card ≤
        (S.filter (fun u => triPart a b c u ≠ triPart a b c w)).card :=
      Finset.card_le_card fun u hu => mem_filter.mpr ⟨hsub hu, by rw [(mem_filter.mp hu).2]; exact hqw⟩
    omega
  rw [Finset.not_subset] at hq_not_sub
  rcases hq_not_sub with ⟨w', hw'q, hw'nS⟩
  have hw'p : triPart a b c w' = q := (mem_filter.mp hw'q).2
  -- Every vertex in S with part = triPart w is adjacent to w'! So there are ≤ 1 such vertices!
  have hsame_le1 : (S.filter (fun u => triPart a b c u = triPart a b c w)).card ≤ 1 := by
    have hle : (S.filter (fun u => triPart a b c u = triPart a b c w)).card ≤
        (S.filter ((graphTripartite a b c).Adj w')).card :=
      Finset.card_le_card fun u hu => mem_filter.mpr ⟨(mem_filter.mp hu).1, by
        simp [graphTripartite, hw'p, (mem_filter.mp hu).2, hqw]⟩
    exact le_trans hle (hclosed w' hw'nS)
  -- Therefore S has size 2: exactly 1 vertex in triPart w and 1 vertex in some other part p1 ≠ triPart w!
  have hS_eq2 : S.card = 2 := by omega
  have hout_eq1 : (S.filter (fun u => triPart a b c u ≠ triPart a b c w)).card = 1 := by omega
  have hsame_eq1 : (S.filter (fun u => triPart a b c u = triPart a b c w)).card = 1 := by omega
  rcases Finset.card_pos.mp (by omega : 0 < (S.filter (fun u => triPart a b c u ≠ triPart a b c w)).card) with ⟨u1, hu1⟩
  have hu1_ne : triPart a b c u1 ≠ triPart a b c w := (mem_filter.mp hu1).2
  -- Pick the 3rd part r distinct from both triPart w and triPart u1!
  let r : Fin 3 :=
    if triPart a b c w ≠ 0 ∧ triPart a b c u1 ≠ 0 then 0
    else if triPart a b c w ≠ 1 ∧ triPart a b c u1 ≠ 1 then 1
    else 2
  have hrz_w : r ≠ triPart a b c w := by
    dsimp [r]; split_ifs with h1 h2
    · exact Ne.symm h1.1
    · exact Ne.symm h2.1
    · intro h2w
      have hw2 : triPart a b c w = 2 := h2w.symm
      have h0 : ¬ triPart a b c w = 0 := by rw [hw2]; decide
      have h1' : ¬ triPart a b c w = 1 := by rw [hw2]; decide
      have hu0 : triPart a b c u1 = 0 := by
        by_contra hc; exact h1 ⟨h0, hc⟩
      have hu1' : triPart a b c u1 = 1 := by
        by_contra hc; exact h2 ⟨h1', hc⟩
      rw [hu0] at hu1'; exact (by decide : (0 : Fin 3) ≠ 1) hu1'
  have hrz_u1 : r ≠ triPart a b c u1 := by
    dsimp [r]; split_ifs with h1 h2
    · exact Ne.symm h1.2
    · exact Ne.symm h2.2
    · intro h2u
      have hu2 : triPart a b c u1 = 2 := h2u.symm
      have h0 : ¬ triPart a b c u1 = 0 := by rw [hu2]; decide
      have h1' : ¬ triPart a b c u1 = 1 := by rw [hu2]; decide
      have hw0 : triPart a b c w = 0 := by
        by_contra hc; exact h1 ⟨hc, h0⟩
      have hw1' : triPart a b c w = 1 := by
        by_contra hc; exact h2 ⟨hc, h1'⟩
      rw [hw0] at hw1'; exact (by decide : (0 : Fin 3) ≠ 1) hw1'
  rcases Finset.card_pos.mp (by have := hpart_ge2 r; omega :
      0 < (Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = r)).card) with ⟨z, hz⟩
  have hzp : triPart a b c z = r := (mem_filter.mp hz).2
  -- z is NOT in S (since every vertex of S has part = triPart w or = triPart u1)!
  have hznS : z ∉ S := by
    intro hzS
    have hz_out : z ∈ S.filter (fun u => triPart a b c u ≠ triPart a b c w) :=
      mem_filter.mpr ⟨hzS, by rw [hzp]; exact hrz_w⟩
    have hzu1 : z = u1 := Finset.card_le_one.mp (le_of_eq hout_eq1) z hz_out u1 hu1
    exact hrz_u1 (by rw [← hzp, hzu1])
  -- Yet z is adjacent to ALL of S (since |S| = 2 and every u ∈ S has part ∈ {triPart w, triPart u1})!
  have hall_adj : S ⊆ S.filter ((graphTripartite a b c).Adj z) := by
    intro u hu
    refine mem_filter.mpr ⟨hu, ?_⟩
    simp only [graphTripartite, hzp]
    by_cases h : triPart a b c u = triPart a b c w
    · rw [h]; exact hrz_w
    · have hu_out : u ∈ S.filter (fun v => triPart a b c v ≠ triPart a b c w) :=
        mem_filter.mpr ⟨hu, h⟩
      have hu_eq : u = u1 := Finset.card_le_one.mp (le_of_eq hout_eq1) u hu_out u1 hu1
      rw [hu_eq]; exact hrz_u1
  have : 2 ≤ (S.filter ((graphTripartite a b c).Adj z)).card := by
    have := Finset.card_le_card hall_adj; omega
  have := hclosed z hznS
  omega

private lemma card_edges_graphTripartite (a b c : ℕ) :
    (graphTripartite a b c).edgeFinset.card = a * b + b * c + c * a := by
  have hdeg : ∀ u : Fin (a + b + c), (graphTripartite a b c).degree u =
      match triPart a b c u with | 0 => b + c | 1 => a + c | 2 => a + b := by
    intro u
    rw [SimpleGraph.degree, SimpleGraph.neighborFinset]
    have hne_eq : (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v)).card +
        (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u)).card =
        a + b + c := by
      have hdisj : Disjoint (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v))
          (Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u)) := by
        rw [Finset.disjoint_left]; intro v h1 h2
        exact (mem_filter.mp h1).2 (mem_filter.mp h2).2.symm
      have hun : Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v) ∪
          Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c v = triPart a b c u) = Finset.univ := by
        ext v; simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
        exact (ne_or_eq (triPart a b c u) (triPart a b c v)).imp id Eq.symm
      rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_univ, Fintype.card_fin]
    have hc := card_triPart_eq (a := a) (b := b) (c := c) (triPart a b c u)
    have hnf : ((graphTripartite a b c).neighborSet u).toFinset =
        Finset.univ.filter (fun v : Fin (a + b + c) => triPart a b c u ≠ triPart a b c v) := by
      ext v; simp only [Set.mem_toFinset, SimpleGraph.mem_neighborSet, mem_filter, mem_univ, true_and]; rfl
    rw [hnf]
    cases hp : triPart a b c u using Fin.cases with
    | zero => rw [hp] at hne_eq hc; change _ = b + c; change #{u_1 | triPart a b c u_1 = 0} = a at hc; omega
    | succ i =>
      cases hi : i using Fin.cases with
      | zero =>
        rw [hi] at hp
        rw [hp] at hne_eq hc
        have h1 : (Fin.succ (0 : Fin 2) : Fin 3) = 1 := rfl
        rw [h1] at hne_eq hc ⊢
        change _ = a + c; change #{u_1 | triPart a b c u_1 = 1} = b at hc; omega
      | succ j =>
        have hj : j = 0 := Fin.eq_zero j
        subst hj; rw [hi] at hp
        rw [hp] at hne_eq hc
        have h2 : (Fin.succ (Fin.succ (0 : Fin 1)) : Fin 3) = 2 := rfl
        rw [h2] at hne_eq hc ⊢
        change _ = a + b; change #{u_1 | triPart a b c u_1 = 2} = c at hc; omega
  have hsum : ∑ u : Fin (a + b + c), (graphTripartite a b c).degree u = 2 * (a * b + b * c + c * a) := by
    have hsplit : ∑ u : Fin (a + b + c), (graphTripartite a b c).degree u =
        ∑ p : Fin 3, ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = p),
          (graphTripartite a b c).degree u := by
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp only [mem_biUnion, mem_filter, mem_univ, true_and]
        exact ⟨fun _ => ⟨triPart a b c u, rfl⟩, fun _ => trivial⟩
      · intro p1 _ p2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]; intro u h1 h2
        exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hsplit, Fin.sum_univ_three]
    have s0 : ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0),
        (graphTripartite a b c).degree u = a * (b + c) := by
      trans ∑ _u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 0), (b + c)
      · exact Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2]
      · rw [Finset.sum_const, smul_eq_mul, card_triPart_eq]
    have s1 : ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1),
        (graphTripartite a b c).degree u = b * (a + c) := by
      trans ∑ _u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 1), (a + c)
      · exact Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2]
      · rw [Finset.sum_const, smul_eq_mul, card_triPart_eq]
    have s2 : ∑ u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2),
        (graphTripartite a b c).degree u = c * (a + b) := by
      trans ∑ _u ∈ Finset.univ.filter (fun u : Fin (a + b + c) => triPart a b c u = 2), (a + b)
      · exact Finset.sum_congr rfl fun u hu => by rw [hdeg u, (mem_filter.mp hu).2]
      · rw [Finset.sum_const, smul_eq_mul, card_triPart_eq]
    rw [s0, s1, s2]; ring
  have hhs := (graphTripartite a b c).sum_degrees_eq_twice_card_edges
  omega

/-- Automorphism subgroup of `K_{a,b,c}` of exact size `a! * b! * c!`. -/
private lemma exists_aut_tripartite_distinct_pres (a b c : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b + c))),
      AutSet.card = Nat.factorial a * Nat.factorial b * Nat.factorial c ∧
      (∀ σ ∈ AutSet, ∀ x : Fin (a + b + c), triPart a b c (σ x) = triPart a b c x) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b + c),
        (graphTripartite a b c).Adj (σ u) (σ v) ↔ (graphTripartite a b c).Adj u v := by
  classical
  let mkP (p : (Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) × Equiv.Perm (Fin c)) :
      Equiv.Perm (Fin (a + b + c)) := {
    toFun := fun u =>
      if h1 : u.val < a then ⟨(p.1.1 ⟨u.val, h1⟩).val, by have := (p.1.1 ⟨u.val, h1⟩).isLt; omega⟩
      else if h2 : u.val < a + b then ⟨a + (p.1.2 ⟨u.val - a, by omega⟩).val, by have := (p.1.2 ⟨u.val - a, by omega⟩).isLt; omega⟩
      else ⟨a + b + (p.2 ⟨u.val - (a + b), by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - (a + b), by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h1 : v.val < a then ⟨(p.1.1.symm ⟨v.val, h1⟩).val, by have := (p.1.1.symm ⟨v.val, h1⟩).isLt; omega⟩
      else if h2 : v.val < a + b then ⟨a + (p.1.2.symm ⟨v.val - a, by omega⟩).val, by have := (p.1.2.symm ⟨v.val - a, by omega⟩).isLt; omega⟩
      else ⟨a + b + (p.2.symm ⟨v.val - (a + b), by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - (a + b), by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h1 : u.val < a
      · simp only [dif_pos h1, dif_pos (p.1.1 ⟨u.val, h1⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · by_cases h2 : u.val < a + b
        · have hlt := (p.1.2 ⟨u.val - a, by omega⟩).isLt
          simp only [dif_neg h1, dif_pos h2,
            dif_neg (show ¬ a + (p.1.2 ⟨u.val - a, by omega⟩).val < a by omega),
            dif_pos (show a + (p.1.2 ⟨u.val - a, by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
        · simp only [dif_neg h1, dif_neg h2,
            dif_neg (show ¬ a + b + (p.2 ⟨u.val - (a + b), by omega⟩).val < a by omega),
            dif_neg (show ¬ a + b + (p.2 ⟨u.val - (a + b), by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
          omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h1 : v.val < a
      · simp only [dif_pos h1, dif_pos (p.1.1.symm ⟨v.val, h1⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · by_cases h2 : v.val < a + b
        · have hlt := (p.1.2.symm ⟨v.val - a, by omega⟩).isLt
          simp only [dif_neg h1, dif_pos h2,
            dif_neg (show ¬ a + (p.1.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
            dif_pos (show a + (p.1.2.symm ⟨v.val - a, by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
        · simp only [dif_neg h1, dif_neg h2,
            dif_neg (show ¬ a + b + (p.2.symm ⟨v.val - (a + b), by omega⟩).val < a by omega),
            dif_neg (show ¬ a + b + (p.2.symm ⟨v.val - (a + b), by omega⟩).val < a + b by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]
          omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext; apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := j.isLt; omega),
          dif_neg (by omega), dif_pos (by have := j.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext l
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b + c)) => (f ⟨a + b + l.val, by have := l.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ x; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    dsimp [triPart, mkP]; by_cases h1 : x.val < a
    · rw [dif_pos h1]; simp [h1, (p.1.1 ⟨x.val, h1⟩).isLt]
    · by_cases h2 : x.val < a + b
      · rw [dif_neg h1, dif_pos h2]; have := (p.1.2 ⟨x.val - a, by omega⟩).isLt
        simp [h1, h2, show ¬ a + (p.1.2 ⟨x.val - a, by omega⟩).val < a by omega,
          show a + (p.1.2 ⟨x.val - a, by omega⟩).val < a + b by omega]
      · rw [dif_neg h1, dif_neg h2]
        simp [h1, h2, show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a by omega,
          show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a + b by omega]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hp : ∀ x : Fin (a + b + c), triPart a b c (mkP p x) = triPart a b c x := fun x => by
      dsimp [triPart, mkP]; by_cases h1 : x.val < a
      · rw [dif_pos h1]; simp [h1, (p.1.1 ⟨x.val, h1⟩).isLt]
      · by_cases h2 : x.val < a + b
        · rw [dif_neg h1, dif_pos h2]; have := (p.1.2 ⟨x.val - a, by omega⟩).isLt
          simp [h1, h2, show ¬ a + (p.1.2 ⟨x.val - a, by omega⟩).val < a by omega,
            show a + (p.1.2 ⟨x.val - a, by omega⟩).val < a + b by omega]
        · rw [dif_neg h1, dif_neg h2]
          simp [h1, h2, show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a by omega,
            show ¬ a + b + (p.2 ⟨x.val - (a + b), by omega⟩).val < a + b by omega]
    simp only [graphTripartite, hp]

private lemma exists_aut_tripartite_distinct (a b c : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b + c))),
      AutSet.card = Nat.factorial a * Nat.factorial b * Nat.factorial c ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b + c),
        (graphTripartite a b c).Adj (σ u) (σ v) ↔ (graphTripartite a b c).Adj u v := by
  rcases exists_aut_tripartite_distinct_pres a b c with ⟨S, hc, _, ha⟩
  exact ⟨S, hc, ha⟩

/-- Automorphism subgroup of `K_{a,b,b}` (`1 ≤ b`) of exact size `2 * a! * b! * b!`. -/
private lemma exists_aut_tripartite_eq23 (a b : ℕ) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b + b))),
      AutSet.card = 2 * (Nat.factorial a * Nat.factorial b * Nat.factorial b) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b + b),
        (graphTripartite a b b).Adj (σ u) (σ v) ↔ (graphTripartite a b b).Adj u v := by
  classical
  rcases exists_aut_tripartite_distinct_pres a b b with ⟨S0, hS0_card, hS0_pres, hS0_adj⟩
  let swapBC : Equiv.Perm (Fin (a + b + b)) := {
    toFun := fun u =>
      if h1 : u.val < a then u
      else if h2 : u.val < a + b then ⟨u.val + b, by omega⟩
      else ⟨u.val - b, by omega⟩
    invFun := fun v =>
      if h1 : v.val < a then v
      else if h2 : v.val < a + b then ⟨v.val + b, by omega⟩
      else ⟨v.val - b, by omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h1 : u.val < a
      · simp [h1]
      · by_cases h2 : u.val < a + b
        · simp only [dif_neg h1, dif_pos h2, dif_neg (show ¬ u.val + b < a by omega),
            dif_neg (show ¬ u.val + b < a + b by omega)]; omega
        · simp only [dif_neg h1, dif_neg h2, dif_neg (show ¬ u.val - b < a by omega),
            dif_pos (show u.val - b < a + b by omega)]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h1 : v.val < a
      · simp [h1]
      · by_cases h2 : v.val < a + b
        · simp only [dif_neg h1, dif_pos h2, dif_neg (show ¬ v.val + b < a by omega),
            dif_neg (show ¬ v.val + b < a + b by omega)]; omega
        · simp only [dif_neg h1, dif_neg h2, dif_neg (show ¬ v.val - b < a by omega),
            dif_pos (show v.val - b < a + b by omega)]; omega
  }
  have hswap_tp : ∀ x : Fin (a + b + b),
      triPart a b b (swapBC x) = match triPart a b b x with | 0 => 0 | 1 => 2 | 2 => 1 := fun x => by
    dsimp [triPart, swapBC]; by_cases h1 : x.val < a
    · simp [h1]
    · by_cases h2 : x.val < a + b
      · simp [h1, h2, show ¬ x.val + b < a by omega, show ¬ x.val + b < a + b by omega]
      · simp [h1, h2, show ¬ x.val - b < a by omega, show x.val - b < a + b by omega]
  have hswap_adj : ∀ u v : Fin (a + b + b),
      (graphTripartite a b b).Adj (swapBC u) (swapBC v) ↔ (graphTripartite a b b).Adj u v := by
    intro u v; simp only [graphTripartite, hswap_tp]
    cases triPart a b b u using Fin.cases with
    | zero => cases triPart a b b v using Fin.cases with | zero => simp | succ j => fin_cases j <;> simp
    | succ i => fin_cases i <;> cases triPart a b b v using Fin.cases with | zero => simp | succ j => fin_cases j <;> simp
  let S1 := S0.image (fun σ => swapBC.trans σ)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro σ hσ0 hσ1
    rcases mem_image.mp hσ1 with ⟨τ, hτ0, hτeq⟩
    have h1 := hS0_pres σ hσ0 ⟨a, by omega⟩
    rw [← hτeq, Equiv.trans_apply, hS0_pres τ hτ0, hswap_tp] at h1
    dsimp [triPart] at h1
    simp only [show ¬ a < a by omega, show a < a + b by omega, ↓reduceIte] at h1
    exact (by decide : (2 : Fin 3) ≠ 1) h1
  have hS1_card : S1.card = S0.card :=
    Finset.card_image_of_injective _ fun τ1 τ2 h => by
      ext x; have := congrArg (fun ρ => ρ (swapBC.symm x)) h; exact congrArg Fin.val (by simpa using this)
  refine ⟨S0 ∪ S1, by rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS0_card]; ring, ?_⟩
  intro σ hσ u v
  rcases mem_union.mp hσ with h0 | h1
  · exact hS0_adj σ h0 u v
  · rcases mem_image.mp h1 with ⟨τ, hτ, rfl⟩
    simp only [Equiv.trans_apply]
    rw [hS0_adj τ hτ, hswap_adj]

/-! ### Section 3: `K_{10}` Base Order Halved (`N = 136`, `M = 135`, `r = 3`) -/

private lemma K10_C135_lb :
    (1395 * 1605 * 1701 * 1321) * 10 ^ 16 * 30045015 ≤ (3 * 45).choose 45 := by
  set c10 := (3 * 10).choose 10
  set c40 := (3 * 40).choose 40
  set c45 := (3 * 45).choose 45
  have b4 : 1321 * 10 ^ 4 * c40 ≤ 1000 * c45 :=
    choose_3m_block_lb 40 45 1321 4 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hb1 : (1395 * 1605 * 1701 * 10 ^ 15) * c10 ≤ 1 * c40 := by
    rw [one_mul]; exact blk_10_40
  have hc := chain2_mul_le hb1 b4
  have hc10 : c10 = 30045015 := C30_eq
  rw [hc10] at hc
  have hmul : ((1395 * 1605 * 1701 * 1321) * 10 ^ 16 * 30045015) * 10 ^ 3 ≤ c45 * 10 ^ 3 := by
    calc ((1395 * 1605 * 1701 * 1321) * 10 ^ 16 * 30045015) * 10 ^ 3
        = (1395 * 1605 * 1701 * 10 ^ 15 * (1321 * 10 ^ 4)) * 30045015 := by ring
      _ ≤ (1 * 1000) * c45 := hc
      _ = c45 * 10 ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 3)

theorem exists_rainbow_free_K10_N136 :
    ∃ c : BalancedColoring 136 45 3, ¬ HasRainbow c (⊤ : SimpleGraph (Fin 10)) := by
  have hm : 1 ≤ 45 := by decide
  have hr : 1 ≤ 3 := by decide
  have hodd : (3 * 45) % 2 = 1 := by decide
  have hE : (⊤ : SimpleGraph (Fin 10)).edgeFinset.card = 45 := by decide +kernel
  let bnd (i : ℕ) : ℕ := if i = 0 then 136 else 135 - i * (i - 1) / 2
  have hId : (IdistFac hm hr (⊤ : SimpleGraph (Fin 10))).card ≤
      (List.range 10).foldl (fun acc i => acc * bnd i) 1 := by
    let seq := List.finRange 10
    have hstep : ∀ i (hi : i < seq.length),
        let u := seq[i]
        let prev := (seq.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (⊤ : SimpleGraph (Fin 10)).Adj p.1 p.2)).card / 2
        (∀ x ∈ prev, ¬ (⊤ : SimpleGraph (Fin 10)).Adj u x) ∧ 3 * 45 + 1 ≤ bnd i ∨
        (∃ x ∈ prev, (⊤ : SimpleGraph (Fin 10)).Adj u x) ∧ 3 * 45 ≤ bnd i + prevE := by
      intro i hi
      have hilen : i < 10 := by simpa [seq] using hi
      by_cases h0 : i = 0
      · left; subst h0; exact ⟨fun x hx => by simp [seq] at hx, by decide⟩
      · right
        have hmem0 : (⟨0, by decide⟩ : Fin 10) ∈ (seq.take i).toFinset := by
          rw [List.mem_toFinset, List.mem_iff_getElem]
          exact ⟨0, by rw [List.length_take]; simp [seq]; omega, by simp [seq]⟩
        refine ⟨⟨⟨0, by decide⟩, hmem0, by simp; exact Fin.ne_of_val_ne (by dsimp [seq]; simp; omega)⟩, ?_⟩
        have hprev_card : ((seq.take i).toFinset).card = i := by
          rw [List.toFinset_card_of_nodup ((List.nodup_finRange 10).take), List.length_take]; simp; omega
        have hoff : (((seq.take i).toFinset ×ˢ (seq.take i).toFinset).filter
            (fun p => (⊤ : SimpleGraph (Fin 10)).Adj p.1 p.2)) = (seq.take i).toFinset.offDiag := by
          ext ⟨x, y⟩; simp [Finset.mem_offDiag, and_assoc]
        have hcard_e : (((seq.take i).toFinset ×ˢ (seq.take i).toFinset).filter
            (fun p => (⊤ : SimpleGraph (Fin 10)).Adj p.1 p.2)).card / 2 = i * (i - 1) / 2 := by
          rw [hoff, Finset.offDiag_card, hprev_card]
          have : i * i - i = i * (i - 1) := by
            cases i with
            | zero => simp
            | succ k => rw [Nat.add_sub_cancel, Nat.mul_succ, Nat.add_sub_cancel]
          rw [this]
        rw [hcard_e]; dsimp [bnd]; simp only [h0, ↓reduceIte]
        have : i * (i - 1) / 2 ≤ 135 := Nat.div_le_of_le_mul (by
          have : i * (i - 1) ≤ 10 * 9 := Nat.mul_le_mul (by omega) (by omega)
          omega)
        omega
    simpa [seq] using card_IdistFac_le_of_order hm hr hodd (⊤ : SimpleGraph (Fin 10))
      seq (List.nodup_finRange 10) (List.mem_finRange) bnd hstep
  have hnum : (List.range 10).foldl (fun acc i => acc * bnd i) 1 * 3 ^ 45 <
      Nat.factorial 10 * ((1395 * 1605 * 1701 * 1321) * 10 ^ 16 * 30045015) := by
    norm_num [bnd, List.range_succ, Nat.factorial]
  have hbound : (IdistFac hm hr (⊤ : SimpleGraph (Fin 10))).card * 3 ^ 45 <
      (Finset.univ : Finset (Equiv.Perm (Fin 10))).card * (3 * 45).choose 45 := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId)
      (lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K10_C135_lb))
  exact exists_rainbow_free_oneFac_of_bound hm hr hodd (⊤ : SimpleGraph (Fin 10)) hE
    Finset.univ (fun _ _ _ _ => by simp) hbound

/-- **Single-Step `K_{10}` Disproof at Base `N = 136`** (halves `v2.0` base `N = 271`!). -/
theorem not_hasBalancedRainbowProperty_K10_N136 :
    ¬ HasBalancedRainbowProperty (⊤ : SimpleGraph (Fin 10)) := by
  rcases exists_rainbow_free_K10_N136 with ⟨c₀, hno₀⟩
  have hE : (⊤ : SimpleGraph (Fin 10)).edgeFinset.card = 45 := by decide +kernel
  have hperc : IsTwoPercolating (⊤ : SimpleGraph (Fin 10)) := fun S hS hcl => by
    by_contra hne
    have : ∃ w : Fin 10, w ∉ S := by by_contra h; push Not at h; exact hne (Finset.eq_univ_iff_forall.mpr h)
    rcases this with ⟨w, hw⟩
    have heq : S.filter ((⊤ : SimpleGraph (Fin 10)).Adj w) = S :=
      Finset.filter_eq_self.mpr fun u hu => by intro h; exact hw (h ▸ hu)
    have := hcl w hw; rw [heq] at this; omega
  exact not_hasBalancedRainbowProperty_of_base (⊤ : SimpleGraph (Fin 10)) hperc
    (by omega) (by decide : 1 ≤ 3) (by rwa [hE]) hno₀

/-! ### Section 4: Complete Tripartite Disproofs (`K_{4,7,7}` and `K_{5,6,7}`) -/

private lemma K477_C315_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1367) * 10 ^ 46 * 30045015 ≤
    (3 * 105).choose 105 := by
  set c100 := (3 * 100).choose 100
  set c105 := (3 * 105).choose 105
  have hb100 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * 1 ≤ 1 * c100 := by
    rw [mul_one, one_mul]; exact blk_10_100
  have b10 : 1367 * 10 ^ 4 * c100 ≤ 1000 * c105 :=
    choose_3m_block_lb 100 105 1367 4 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain2_mul_le hb100 b10
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1367) * 10 ^ 46 * 30045015) * 10 ^ 3 ≤
      c105 * 10 ^ 3 := by
    calc _ = (((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * (1367 * 10 ^ 4)) * 1 := by
          rw [mul_one]; exact (fun t : ℕ => by ring) 10
      _ ≤ (1 * 1000) * c105 := hc
      _ = c105 * 10 ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 3)

theorem not_hasBalancedRainbowProperty_K4_7_7 :
    ¬ HasBalancedRainbowProperty (graphTripartite 4 7 7) := by
  have hm : 1 ≤ 105 := by decide
  have hr : 1 ≤ 3 := by decide
  have hodd : (3 * 105) % 2 = 1 := by decide
  have hE : (graphTripartite 4 7 7).edgeFinset.card = 105 := card_edges_graphTripartite 4 7 7
  -- Order: [4, 11, 0, 5, 12, 1, 6, 13, 2, 7, 14, 3, 8, 15, 9, 16, 10, 17]
  let seq : List (Fin (4 + 7 + 7)) := [4, 11, 0, 5, 12, 1, 6, 13, 2, 7, 14, 3, 8, 15, 9, 16, 10, 17]
  let ePrevs : List ℕ := [0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48, 56, 65, 74, 84, 94]
  let bnd (i : ℕ) : ℕ := if i = 0 then 316 else 315 - ePrevs.getD i 0
  have hnodup : seq.Nodup := by decide
  have hfull : ∀ x : Fin (4 + 7 + 7), x ∈ seq := by decide
  have hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 4 7 7).Adj p.1 p.2)).card / 2
      (∀ x ∈ prev, ¬ (graphTripartite 4 7 7).Adj u x) ∧ 3 * 105 + 1 ≤ bnd i ∨
      (∃ x ∈ prev, (graphTripartite 4 7 7).Adj u x) ∧ 3 * 105 ≤ bnd i + prevE := by
    have hall : (List.range seq.length).all (fun i =>
      if h : i < seq.length then
        let u := seq[i]
        let prev := (seq.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 4 7 7).Adj p.1 p.2)).card / 2
        decide ((∀ x ∈ prev, ¬ (graphTripartite 4 7 7).Adj u x) ∧ 316 ≤ bnd i ∨
                (∃ x ∈ prev, (graphTripartite 4 7 7).Adj u x) ∧ 315 ≤ bnd i + prevE)
      else true) = true := by decide +kernel
    intro i hi
    have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [dif_pos hi, decide_eq_true_eq] at this
    exact this
  have hId := card_IdistFac_le_of_order hm hr hodd (graphTripartite 4 7 7) seq hnodup hfull bnd hstep
  rcases exists_aut_tripartite_eq23 4 7 (by decide) with ⟨AutSet, hAutCard, hAutAdj⟩
  have hnum : (List.range seq.length).foldl (fun acc i => acc * bnd i) 1 * 3 ^ 105 <
      (2 * (Nat.factorial 4 * Nat.factorial 7 * Nat.factorial 7)) *
      ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1367) * 10 ^ 46 * 30045015) := by
    norm_num [seq, ePrevs, bnd, List.range_succ, Nat.factorial]
  have hbound : (IdistFac hm hr (graphTripartite 4 7 7)).card * 3 ^ 105 <
      AutSet.card * (3 * 105).choose 105 := by
    rw [hAutCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId)
      (lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K477_C315_lb))
  rcases exists_rainbow_free_oneFac_of_bound hm hr hodd (graphTripartite 4 7 7) hE AutSet hAutAdj hbound with ⟨c₀, hno₀⟩
  exact not_hasBalancedRainbowProperty_of_base (graphTripartite 4 7 7)
    (isTwoPercolating_graphTripartite (by decide) (by decide) (by decide))
    (by omega) (by decide : 1 ≤ 3) (by rwa [hE]) hno₀

private lemma K567_C321_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 6172) * 10 ^ 47 * 30045015 ≤
    (3 * 107).choose 107 := by
  set c100 := (3 * 100).choose 100
  set c107 := (3 * 107).choose 107
  have hb100 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * 1 ≤ 1 * c100 := by
    rw [mul_one, one_mul]; exact blk_10_100
  have b10 : 6172 * 10 ^ 5 * c100 ≤ 1000 * c107 :=
    choose_3m_block_lb 100 107 6172 5 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain2_mul_le hb100 b10
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 6172) * 10 ^ 47 * 30045015) * 10 ^ 3 ≤
      c107 * 10 ^ 3 := by
    calc _ = (((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * (6172 * 10 ^ 5)) * 1 := by
          rw [mul_one]; exact (fun t : ℕ => by ring) 10
      _ ≤ (1 * 1000) * c107 := hc
      _ = c107 * 10 ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 3)

theorem not_hasBalancedRainbowProperty_K5_6_7 :
    ¬ HasBalancedRainbowProperty (graphTripartite 5 6 7) := by
  have hm : 1 ≤ 107 := by decide
  have hr : 1 ≤ 3 := by decide
  have hodd : (3 * 107) % 2 = 1 := by decide
  have hE : (graphTripartite 5 6 7).edgeFinset.card = 107 := card_edges_graphTripartite 5 6 7
  -- Order matching part order [2,1,0,2,1,0,2,1,0,2,1,0,2,1,0,2,1,2]
  let seq : List (Fin (5 + 6 + 7)) := [11, 5, 0, 12, 6, 1, 13, 7, 2, 14, 8, 3, 15, 9, 4, 16, 10, 17]
  let ePrevs : List ℕ := [0, 0, 1, 3, 5, 8, 12, 16, 21, 27, 33, 40, 48, 56, 65, 75, 85, 96]
  let bnd (i : ℕ) : ℕ := if i = 0 then 322 else 321 - ePrevs.getD i 0
  have hnodup : seq.Nodup := by decide
  have hfull : ∀ x : Fin (5 + 6 + 7), x ∈ seq := by decide
  have hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 5 6 7).Adj p.1 p.2)).card / 2
      (∀ x ∈ prev, ¬ (graphTripartite 5 6 7).Adj u x) ∧ 3 * 107 + 1 ≤ bnd i ∨
      (∃ x ∈ prev, (graphTripartite 5 6 7).Adj u x) ∧ 3 * 107 ≤ bnd i + prevE := by
    have hall : (List.range seq.length).all (fun i =>
      if h : i < seq.length then
        let u := seq[i]
        let prev := (seq.take i).toFinset
        let prevE := ((prev ×ˢ prev).filter (fun p => (graphTripartite 5 6 7).Adj p.1 p.2)).card / 2
        decide ((∀ x ∈ prev, ¬ (graphTripartite 5 6 7).Adj u x) ∧ 322 ≤ bnd i ∨
                (∃ x ∈ prev, (graphTripartite 5 6 7).Adj u x) ∧ 321 ≤ bnd i + prevE)
      else true) = true := by decide +kernel
    intro i hi
    have := List.all_eq_true.mp hall i (List.mem_range.mpr hi)
    rw [dif_pos hi, decide_eq_true_eq] at this
    exact this
  have hId := card_IdistFac_le_of_order hm hr hodd (graphTripartite 5 6 7) seq hnodup hfull bnd hstep
  rcases exists_aut_tripartite_distinct 5 6 7 with ⟨AutSet, hAutCard, hAutAdj⟩
  have hnum : (List.range seq.length).foldl (fun acc i => acc * bnd i) 1 * 3 ^ 107 <
      (Nat.factorial 5 * Nat.factorial 6 * Nat.factorial 7) *
      ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 6172) * 10 ^ 47 * 30045015) := by
    norm_num [seq, ePrevs, bnd, List.range_succ, Nat.factorial]
  have hbound : (IdistFac hm hr (graphTripartite 5 6 7)).card * 3 ^ 107 <
      AutSet.card * (3 * 107).choose 107 := by
    rw [hAutCard]
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hId)
      (lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K567_C321_lb))
  rcases exists_rainbow_free_oneFac_of_bound hm hr hodd (graphTripartite 5 6 7) hE AutSet hAutAdj hbound with ⟨c₀, hno₀⟩
  exact not_hasBalancedRainbowProperty_of_base (graphTripartite 5 6 7)
    (isTwoPercolating_graphTripartite (by decide) (by decide) (by decide))
    (by omega) (by decide : 1 ≤ 3) (by rwa [hE]) hno₀

/-! ### Section 5: General Odd Bipartite Families `K_{a,b}` (`K_{7,b}`, `K_{9,b}`, `K_{11,b}`) -/

private lemma exists_aut_Kab (a b : ℕ) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b))),
      AutSet.card = Nat.factorial a * Nat.factorial b ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b), (graphKab a b).Adj (σ u) (σ v) ↔ (graphKab a b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin a) × Equiv.Perm (Fin b)) : Equiv.Perm (Fin (a + b)) := {
    toFun := fun u =>
      if hu : u.val < a then ⟨(p.1 ⟨u.val, hu⟩).val, by have := (p.1 ⟨u.val, hu⟩).isLt; omega⟩
      else ⟨a + (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if hv : v.val < a then ⟨(p.1.symm ⟨v.val, hv⟩).val, by have := (p.1.symm ⟨v.val, hv⟩).isLt; omega⟩
      else ⟨a + (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases hu : u.val < a
      · simp only [dif_pos hu, dif_pos (p.1 ⟨u.val, hu⟩).isLt, Fin.eta, Equiv.symm_apply_apply]
      · simp only [dif_neg hu, dif_neg (show ¬ a + (p.2 ⟨u.val - a, by omega⟩).val < a by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases hv : v.val < a
      · simp only [dif_pos hv, dif_pos (p.1.symm ⟨v.val, hv⟩).isLt, Fin.eta, Equiv.apply_symm_apply]
      · simp only [dif_neg hv, dif_neg (show ¬ a + (p.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
          Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b)) => (f ⟨i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_pos i.isLt, dif_pos i.isLt] at h; exact h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b)) => (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have hside : ∀ x : Fin (a + b), ((mkP p x).val < a) ↔ (x.val < a) := fun x => by
      dsimp [mkP]; by_cases hx : x.val < a
      · rw [dif_pos hx]; simp [hx, (p.1 ⟨x.val, hx⟩).isLt]
      · rw [dif_neg hx]; simp [hx]
    change ((mkP p u).val < a) ≠ ((mkP p v).val < a) ↔ (u.val < a) ≠ (v.val < a)
    simp only [hside]

private lemma exists_aut_KabContract {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ AutSet : Finset (Equiv.Perm (Fin (a + b - 1))),
      AutSet.card = Nat.factorial (a - 1) * Nat.factorial (b - 1) ∧
      ∀ σ ∈ AutSet, ∀ u v : Fin (a + b - 1),
        (graphKabContract a b).Adj (σ u) (σ v) ↔ (graphKabContract a b).Adj u v := by
  classical
  let mkP (p : Equiv.Perm (Fin (a - 1)) × Equiv.Perm (Fin (b - 1))) : Equiv.Perm (Fin (a + b - 1)) := {
    toFun := fun u =>
      if h0 : u.val = 0 then ⟨0, by omega⟩
      else if hu : u.val < a then ⟨1 + (p.1 ⟨u.val - 1, by omega⟩).val, by have := (p.1 ⟨u.val - 1, by omega⟩).isLt; omega⟩
      else ⟨a + (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).val, by have := (p.2 ⟨u.val - a, by have := u.isLt; omega⟩).isLt; omega⟩
    invFun := fun v =>
      if h0 : v.val = 0 then ⟨0, by omega⟩
      else if hv : v.val < a then ⟨1 + (p.1.symm ⟨v.val - 1, by omega⟩).val, by have := (p.1.symm ⟨v.val - 1, by omega⟩).isLt; omega⟩
      else ⟨a + (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).val, by have := (p.2.symm ⟨v.val - a, by have := v.isLt; omega⟩).isLt; omega⟩
    left_inv := fun u => by
      apply Fin.ext; by_cases h0 : u.val = 0
      · simp [h0]
      · by_cases hu : u.val < a
        · have hlt := (p.1 ⟨u.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hu, dif_neg (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1 ⟨u.val - 1, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
        · simp only [dif_neg h0, dif_neg hu, dif_neg (show a + (p.2 ⟨u.val - a, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ a + (p.2 ⟨u.val - a, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]; omega
    right_inv := fun v => by
      apply Fin.ext; by_cases h0 : v.val = 0
      · simp [h0]
      · by_cases hv : v.val < a
        · have hlt := (p.1.symm ⟨v.val - 1, by omega⟩).isLt
          simp only [dif_neg h0, dif_pos hv, dif_neg (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val ≠ 0 by omega),
            dif_pos (show 1 + (p.1.symm ⟨v.val - 1, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
        · simp only [dif_neg h0, dif_neg hv, dif_neg (show a + (p.2.symm ⟨v.val - a, by omega⟩).val ≠ 0 by omega),
            dif_neg (show ¬ a + (p.2.symm ⟨v.val - a, by omega⟩).val < a by omega),
            Nat.add_sub_cancel_left, Fin.eta, Equiv.apply_symm_apply]; omega
  }
  have hinj : Function.Injective mkP := fun p1 p2 heq => by
    apply Prod.ext
    · ext i
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b - 1)) => (f ⟨1 + i.val, by have := i.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_pos (by have := i.isLt; omega), dif_neg (by omega), dif_pos (by have := i.isLt; omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
    · ext j
      have h := congrArg (fun f : Equiv.Perm (Fin (a + b - 1)) => (f ⟨a + j.val, by have := j.isLt; omega⟩).val) heq
      dsimp only [mkP, Equiv.coe_fn_mk] at h
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
      simp only [Nat.add_sub_cancel_left] at h; exact Nat.add_left_cancel h
  refine ⟨Finset.univ.image mkP, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  · intro σ hσ u v; rcases mem_image.mp hσ with ⟨p, _, rfl⟩
    have h0 : ∀ x : Fin (a + b - 1), (mkP p x).val = 0 ↔ x.val = 0 := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < a
        · rw [dif_pos hx]; simp [hx0]
        · rw [dif_neg hx]; simp only [hx0, iff_false]; omega
    have hside : ∀ x : Fin (a + b - 1), ((mkP p x).val < a) ↔ (x.val < a) := fun x => by
      dsimp [mkP]; by_cases hx0 : x.val = 0
      · rw [dif_pos hx0]; simp [hx0]
      · rw [dif_neg hx0]; by_cases hx : x.val < a
        · rw [dif_pos hx]; have := (p.1 ⟨x.val - 1, by omega⟩).isLt; simp [hx]; omega
        · rw [dif_neg hx]; simp [hx]
    change (mkP p u ≠ mkP p v ∧ ((mkP p u).val = 0 ∨ (mkP p v).val = 0 ∨ ((mkP p u).val < a) ≠ ((mkP p v).val < a))) ↔
           (u ≠ v ∧ (u.val = 0 ∨ v.val = 0 ∨ (u.val < a) ≠ (v.val < a)))
    simp only [(mkP p).injective.ne_iff, h0, hside]

private lemma choose_3m_prev_eq {m : ℕ} (hm : 1 ≤ m) :
    (3 * m).choose (m - 1) * (2 * m + 1) = (3 * m).choose m * m := by
  have h := Nat.choose_succ_right_eq (3 * m) (m - 1)
  have h1 : m - 1 + 1 = m := by omega
  have h2 : 3 * m - (m - 1) = 2 * m + 1 := by omega
  rw [h1, h2] at h
  exact h.symm

/-- Edge count inside a bipartite prefix `{0..l-1} ∪ {a..a+r-1}` of `graphKab a b`. -/
private lemma card_edges_bipartite_prefix {a b : ℕ} (prev : Finset (Fin (a + b)))
    (l r : ℕ) (hl : l ≤ a) (hr : r ≤ b)
    (hmem : ∀ v : Fin (a + b), v ∈ prev ↔ v.val < l ∨ (a ≤ v.val ∧ v.val < a + r)) :
    l * r ≤ ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2 := by
  let L : Finset (Fin (a + b)) := Finset.univ.filter (fun v => v.val < l)
  let R : Finset (Fin (a + b)) := Finset.univ.filter (fun v => a ≤ v.val ∧ v.val < a + r)
  have hsub : (L ×ˢ R) ∪ (R ×ˢ L) ⊆ (prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [mem_union, mem_product, L, R, mem_filter, mem_univ, true_and] at hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hmem x).mpr (by tauto)
    · rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hmem y).mpr (by tauto)
    · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [graphKab] <;> omega
  have hdisj : Disjoint (L ×ˢ R) (R ×ˢ L) := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [mem_product, L, R, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hcL : L.card = l := by
    refine (Finset.card_bij (fun (u : Fin (a + b)) hu => (⟨u.val, (mem_filter.mp hu).2⟩ : Fin l))
      (fun _ _ => mem_univ _) (fun u1 _ u2 _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun (i : Fin l) _ => ⟨⟨i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, i.isLt⟩, by apply Fin.ext; rfl⟩)).trans
      (by simp)
  have hcR : R.card = r := by
    refine (Finset.card_bij (fun (u : Fin (a + b)) hu => (⟨u.val - a, by have := (mem_filter.mp hu).2; omega⟩ : Fin r))
      (fun _ _ => mem_univ _)
      (fun u1 h1 u2 h2 h => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun (i : Fin r) _ => ⟨⟨a + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by apply Fin.ext; dsimp; omega⟩)).trans
      (by simp)
  have hcard : 2 * (l * r) ≤ ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card := by
    calc 2 * (l * r) = (L ×ˢ R).card + (R ×ˢ L).card := by simp [hcL, hcR]; ring
      _ = ((L ×ˢ R) ∪ (R ×ˢ L)).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ _ := Finset.card_le_card hsub
  omega

/-- Edge count inside prefix `{0} ∪ {1..l-1} ∪ {a..a+r-1}` of `graphKabContract a b`. -/
private lemma card_edges_bipartite_contract_prefix {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (prev : Finset (Fin (a + b - 1))) (l r : ℕ) (hl : 1 ≤ l) (hla : l ≤ a) (hr : r ≤ b - 1)
    (hmem : ∀ v : Fin (a + b - 1), v ∈ prev ↔ v.val < l ∨ (a ≤ v.val ∧ v.val < a + r)) :
    (l - 1) + r + (l - 1) * r ≤ ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2 := by
  let L : Finset (Fin (a + b - 1)) := Finset.univ.filter (fun v => 1 ≤ v.val ∧ v.val < l)
  let R : Finset (Fin (a + b - 1)) := Finset.univ.filter (fun v => a ≤ v.val ∧ v.val < a + r)
  let E0 := Finset.univ.filter (fun p : Fin (a + b - 1) × Fin (a + b - 1) =>
    (p.1.val = 0 ∧ (1 ≤ p.2.val ∧ p.2.val < l ∨ a ≤ p.2.val ∧ p.2.val < a + r)) ∨
    (p.2.val = 0 ∧ (1 ≤ p.1.val ∧ p.1.val < l ∨ a ≤ p.1.val ∧ p.1.val < a + r)))
  let LR := (L ×ˢ R) ∪ (R ×ˢ L)
  have hsub_LR : LR ⊆ (prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [LR, mem_union, mem_product, L, R, mem_filter, mem_univ, true_and] at hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases hxy with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact (hmem x).mpr (by omega)
    · rcases hxy with ⟨_, h2⟩ | ⟨_, h2⟩ <;> exact (hmem y).mpr (by omega)
    · rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (Or.inr (fun hh => by dsimp only at hh; have : y.val < a := (iff_of_eq hh).mp (by omega); omega))⟩
      · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega,
          Or.inr (Or.inr (fun hh => by dsimp only at hh; have : x.val < a := (iff_of_eq hh).mpr (by omega); omega))⟩
  have hsub_E0 : E0 ⊆ (prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2) := by
    rintro ⟨x, y⟩ hxy
    simp only [E0, mem_filter, mem_univ, true_and] at hxy
    refine mem_filter.mpr ⟨mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rcases hxy with ⟨h0, _⟩ | ⟨_, h1⟩ <;> exact (hmem x).mpr (by omega)
    · rcases hxy with ⟨_, h1⟩ | ⟨h0, _⟩ <;> exact (hmem y).mpr (by omega)
    · rcases hxy with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inl h0⟩
      · exact ⟨fun h => by have := congrArg Fin.val h; dsimp at this; omega, Or.inr (Or.inl h0)⟩
  have hdisj_EL : Disjoint E0 LR := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [E0, LR, mem_union, mem_product, L, R, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hdisj_LR : Disjoint (L ×ˢ R) (R ×ˢ L) := by
    rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
    simp only [mem_product, L, R, mem_filter, mem_univ, true_and] at h1 h2; omega
  have hcL : L.card = l - 1 := by
    refine (Finset.card_bij (fun (u : Fin (a + b - 1)) hu => (⟨u.val - 1, by have := (mem_filter.mp hu).2; omega⟩ : Fin (l - 1)))
      (fun _ _ => mem_univ _)
      (fun u1 h1 u2 h2 h => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun (i : Fin (l - 1)) _ => ⟨⟨1 + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by apply Fin.ext; dsimp; omega⟩)).trans
      (by simp)
  have hcR : R.card = r := by
    refine (Finset.card_bij (fun (u : Fin (a + b - 1)) hu => (⟨u.val - a, by have := (mem_filter.mp hu).2; omega⟩ : Fin r))
      (fun _ _ => mem_univ _)
      (fun u1 h1 u2 h2 h => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))
      (fun (i : Fin r) _ => ⟨⟨a + i.val, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp only; omega, by dsimp only; omega⟩, by apply Fin.ext; dsimp; omega⟩)).trans
      (by simp)
  have hcE0 : E0.card = 2 * ((l - 1) + r) := by
    let E0a := ({⟨0, by omega⟩} : Finset (Fin (a + b - 1))) ×ˢ (L ∪ R)
    let E0b := (L ∪ R) ×ˢ ({⟨0, by omega⟩} : Finset (Fin (a + b - 1)))
    have hE0_eq : E0 = E0a ∪ E0b := by
      ext ⟨x, y⟩; simp only [E0, E0a, E0b, mem_union, mem_filter, mem_univ, true_and, mem_product, mem_singleton, L, R, Fin.ext_iff, and_comm]
    have hdisj_0 : Disjoint E0a E0b := by
      rw [Finset.disjoint_left]; rintro ⟨x, y⟩ h1 h2
      simp only [E0a, E0b, mem_product, mem_singleton, mem_union, L, R, mem_filter, mem_univ, true_and, Fin.ext_iff] at h1 h2; omega
    have hdisj_LU : Disjoint L R := by
      rw [Finset.disjoint_left]; intro x h1 h2; simp only [L, R, mem_filter, mem_univ, true_and] at h1 h2; omega
    rw [hE0_eq, Finset.card_union_of_disjoint hdisj_0]
    simp only [E0a, E0b, Finset.card_product, Finset.card_singleton, Finset.card_union_of_disjoint hdisj_LU, hcL, hcR]
    ring
  have hcard : 2 * ((l - 1) + r + (l - 1) * r) ≤
      ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card := by
    calc 2 * ((l - 1) + r + (l - 1) * r) = E0.card + ((L ×ˢ R).card + (R ×ˢ L).card) := by
          rw [hcE0]; simp [hcL, hcR]; ring
      _ = E0.card + LR.card := by rw [Finset.card_union_of_disjoint hdisj_LR]
      _ = (E0 ∪ LR).card := (Finset.card_union_of_disjoint hdisj_EL).symm
      _ ≤ _ := Finset.card_le_card (Finset.union_subset hsub_E0 hsub_LR)
  omega

/-- Alternating-then-tail vertex ordering bound for `graphKab a b` (`1 ≤ a ≤ b`). -/
private def kabHeadBnd (_a M i : ℕ) : ℕ :=
  if i = 0 then M + 1
  else if i % 2 = 1 then M - (i / 2) * (i / 2 + 1)
  else M - (i / 2) * (i / 2)

private def kabCHeadBnd (_a M i : ℕ) : ℕ :=
  if i = 0 then M + 1
  else if i % 2 = 1 then M - ((i + 1) / 2 * ((i + 1) / 2) - 1)
  else M - (i / 2 * (i / 2 + 1) - 1)

private lemma foldl_split_add (f : ℕ → ℕ) (m n : ℕ) (acc : ℕ) :
    (List.range (m + n)).foldl (fun s i => s * f i) acc =
      (List.range n).foldl (fun s j => s * f (m + j)) ((List.range m).foldl (fun s i => s * f i) acc) := by
  have hr : List.range (m + n) = List.range m ++ (List.range n).map (m + ·) := by
    rw [List.range_add]
  rw [hr, List.foldl_append, List.foldl_map]

private lemma foldl_a_desc (a b : ℕ) :
    ∀ k ≤ b - a,
      (List.range k).foldl (fun acc j => acc * (a * (3 * b - (a + j)))) 1 =
        a ^ k * (3 * b - a).descFactorial k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (by omega), Nat.descFactorial_succ, pow_succ]
    have : 3 * b - (a + k) = 3 * b - a - k := by omega
    rw [this]; ring

private lemma foldl_mul_le (f g : ℕ → ℕ) (xs : List ℕ) (hfg : ∀ x ∈ xs, f x ≤ g x) (acc : ℕ) :
    xs.foldl (fun s x => s * f x) acc ≤ xs.foldl (fun s x => s * g x) acc := by
  have hmono : ∀ (ls : List ℕ) (u v : ℕ), u ≤ v →
      ls.foldl (fun s y => s * g y) u ≤ ls.foldl (fun s y => s * g y) v := by
    intro ls; induction ls with
    | nil => intro u v h; exact h
    | cons w ws ihw => intro u v h; exact ihw _ _ (Nat.mul_le_mul_right _ h)
  induction xs generalizing acc with
  | nil => exact le_rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hx : acc * f x ≤ acc * g x := Nat.mul_le_mul_left acc (hfg x (List.mem_cons_self))
    have hrest : ∀ y ∈ xs, f y ≤ g y := fun y hy => hfg y (List.mem_cons_of_mem x hy)
    exact le_trans (ih hrest (acc * f x)) (hmono xs _ _ hx)

private lemma foldl_pull_mul (h : ℕ → ℕ) (xs : List ℕ) (a : ℕ) :
    xs.foldl (fun s y => s * h y) a = a * xs.foldl (fun s y => s * h y) 1 := by
  induction xs generalizing a with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons]
    rw [ih (a * h y), ih (1 * h y), one_mul]
    ring

private lemma foldl_ratio_one (f g : ℕ → ℕ) (p q : ℕ) (xs : List ℕ)
    (hstep : ∀ x ∈ xs, q * f x ≤ p * g x) :
    q ^ xs.length * xs.foldl (fun s x => s * f x) 1 ≤
    p ^ xs.length * xs.foldl (fun s x => s * g x) 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.foldl_cons, pow_succ, one_mul]
    rw [foldl_pull_mul f xs (f x), foldl_pull_mul g xs (g x)]
    have hx := hstep x (List.mem_cons_self)
    have hrest := ih (fun y hy => hstep y (List.mem_cons_of_mem x hy))
    calc q ^ xs.length * q * (f x * xs.foldl (fun s y => s * f y) 1)
        = (q * f x) * (q ^ xs.length * xs.foldl (fun s y => s * f y) 1) := by ring
      _ ≤ (p * g x) * (p ^ xs.length * xs.foldl (fun s y => s * g y) 1) :=
          Nat.mul_le_mul hx hrest
      _ = p ^ xs.length * p * (g x * xs.foldl (fun s y => s * g y) 1) := by ring

private lemma foldl_mul_le_prod (f g : ℕ → ℕ) (xs : List ℕ)
    (hstep : ∀ x ∈ xs, f x ≤ g x) :
    xs.foldl (fun s x => s * f x) 1 ≤ xs.foldl (fun s x => s * g x) 1 := by
  simpa using foldl_ratio_one f g 1 1 xs (fun x hx => by simpa using hstep x hx)

private lemma kabHeadBnd_mono_M (a M₁ M₂ : ℕ) (hM : M₁ ≤ M₂) (i : ℕ) :
    kabHeadBnd a M₁ i ≤ kabHeadBnd a M₂ i := by
  dsimp [kabHeadBnd]; split_ifs <;> omega

private lemma kabCHeadBnd_mono_M (a M₁ M₂ : ℕ) (hM : M₁ ≤ M₂) (i : ℕ) :
    kabCHeadBnd a M₁ i ≤ kabCHeadBnd a M₂ i := by
  dsimp [kabCHeadBnd]; split_ifs <;> omega

private lemma kabHeadBnd_step_ratio {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {i : ℕ} (hi : i < 2 * a) :
    (3 * b - a) * kabHeadBnd a (3 * a * (b + 2)) i ≤
    (3 * b + 6 - a) * kabHeadBnd a (3 * a * b) i := by
  dsimp [kabHeadBnd]
  split_ifs with h0 hodd
  · zify [show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith
  · have hq_le : i / 2 ≤ a - 1 := by omega
    have hc_le : (i / 2) * (i / 2 + 1) ≤ a * a :=
      Nat.mul_le_mul (by omega) (by omega)
    have hM1 : (i / 2) * (i / 2 + 1) ≤ 3 * a * b := le_trans hc_le (by nlinarith)
    have hM2 : (i / 2) * (i / 2 + 1) ≤ 3 * a * (b + 2) := le_trans hM1 (by nlinarith)
    zify [hM1, hM2, show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith
  · have hq_le : i / 2 ≤ a - 1 := by omega
    have hc_le : (i / 2) * (i / 2) ≤ a * a :=
      Nat.mul_le_mul (by omega) (by omega)
    have hM1 : (i / 2) * (i / 2) ≤ 3 * a * b := le_trans hc_le (by nlinarith)
    have hM2 : (i / 2) * (i / 2) ≤ 3 * a * (b + 2) := le_trans hM1 (by nlinarith)
    zify [hM1, hM2, show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith

private lemma kabCHeadBnd_step_ratio {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) {i : ℕ} (hi : i < 2 * a - 1) :
    (3 * b - a) * kabCHeadBnd a (3 * a * (b + 2)) i ≤
    (3 * b + 6 - a) * kabCHeadBnd a (3 * a * b) i := by
  dsimp [kabCHeadBnd]
  split_ifs with h0 hodd
  · zify [show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith
  · have hq_le : (i + 1) / 2 ≤ a - 1 := by omega
    have hc_le : (i + 1) / 2 * ((i + 1) / 2) - 1 ≤ a * a :=
      le_trans (Nat.sub_le _ _) (Nat.mul_le_mul (by omega) (by omega))
    have hM1 : (i + 1) / 2 * ((i + 1) / 2) - 1 ≤ 3 * a * b := le_trans hc_le (by nlinarith)
    have hM2 : (i + 1) / 2 * ((i + 1) / 2) - 1 ≤ 3 * a * (b + 2) := le_trans hM1 (by nlinarith)
    zify [hM1, hM2, show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith
  · have hq_le : i / 2 ≤ a - 1 := by omega
    have hc_le : i / 2 * (i / 2 + 1) - 1 ≤ a * a :=
      le_trans (Nat.sub_le _ _) (Nat.mul_le_mul (by omega) (by omega))
    have hM1 : i / 2 * (i / 2 + 1) - 1 ≤ 3 * a * b := le_trans hc_le (by nlinarith)
    have hM2 : i / 2 * (i / 2 + 1) - 1 ≤ 3 * a * (b + 2) := le_trans hM1 (by nlinarith)
    zify [hM1, hM2, show a ≤ 3 * b by omega, show a ≤ 3 * b + 6 by omega]
    nlinarith

/-- Exact head+tail 1-neighbor bound on `|IdistFac(K_{a,b})|` at `M = 3ab` (odd `a, b`, `2 ≤ a ≤ b`). -/
private lemma card_IdistFac_Kab_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hodd : (3 * (a * b)) % 2 = 1) :
    (IdistFac (r := 3) (m := a * b) (by nlinarith) (by decide) (graphKab a b)).card ≤
      (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * a * b) i) 1 *
      (a ^ (b - a) * (3 * b - a).descFactorial (b - a)) := by
  have hm : 1 ≤ a * b := by nlinarith
  have hr : 1 ≤ 3 := by decide
  -- Vertex order: [0, a, 1, a+1, ..., a-1, 2a-1, 2a, 2a+1, ..., a+b-1]
  let f1 (i : Fin (a + b)) : Fin (a + b) :=
    if i.val < 2 * a then
      if i.val % 2 = 0 then ⟨i.val / 2, by omega⟩ else ⟨a + i.val / 2, by omega⟩
    else i
  have hf1_inj : Function.Injective f1 := by
    intro x y hxy; have hv := congrArg Fin.val hxy
    dsimp only [f1] at hv
    split_ifs at hv <;> exact Fin.ext (by first | exact hv | (dsimp only at hv; omega))
  let seq : List (Fin (a + b)) := (List.finRange (a + b)).map f1
  have hlen : seq.length = a + b := by simp [seq]
  have hnodup : seq.Nodup := (List.nodup_finRange (a + b)).map hf1_inj
  have hfull : ∀ x : Fin (a + b), x ∈ seq := fun x => by
    rcases Finite.surjective_of_injective hf1_inj x with ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  let bnd (i : ℕ) : ℕ :=
    if i < 2 * a then kabHeadBnd a (3 * a * b) i else a * (3 * b - (i - a))
  have hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2
      (∀ x ∈ prev, ¬ (graphKab a b).Adj u x) ∧ 3 * (a * b) + 1 ≤ bnd i ∨
      (∃ x ∈ prev, (graphKab a b).Adj u x) ∧ 3 * (a * b) ≤ bnd i + prevE := by
    intro i hi
    have hilen : i < a + b := by rwa [hlen] at hi
    have hsi : seq[i]'hi = f1 ⟨i, hilen⟩ := by dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
    by_cases h0 : i = 0
    · left; subst h0; refine ⟨fun x hx => by simp at hx, ?_⟩
      dsimp [bnd, kabHeadBnd]; rw [if_pos (by omega)]; nlinarith
    · right
      let prev := (seq.take i).toFinset
      have hmem0 : (⟨0, by omega⟩ : Fin (a + b)) ∈ prev := by
        simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
        exact ⟨0, by omega, by simp [seq, f1, show 0 < 2 * a by omega]⟩
      have hmema : (⟨a, by omega⟩ : Fin (a + b)) ∈ prev ∨ i = 1 := by
        by_cases h1 : i = 1
        · exact Or.inr h1
        · left; simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          exact ⟨1, by omega, by simp [seq, f1, show 1 < 2 * a by omega]⟩
      have hex_adj : ∃ x ∈ prev, (graphKab a b).Adj (seq[i]'hi) x := by
        by_cases hlt2a : i < 2 * a
        · by_cases hev : i % 2 = 0
          · rcases hmema with hma | h1
            · exact ⟨⟨a, by omega⟩, hma, by rw [hsi]; simp [f1, hlt2a, hev, graphKab]; omega⟩
            · omega
          · exact ⟨⟨0, by omega⟩, hmem0, by rw [hsi]; simp [f1, hlt2a, hev, graphKab]; omega⟩
        · exact ⟨⟨0, by omega⟩, hmem0, by rw [hsi]; simp [f1, hlt2a, graphKab]; omega⟩
      refine ⟨hex_adj, ?_⟩
      by_cases hlt2a : i < 2 * a
      · let l := (i + 1) / 2
        let r := i / 2
        have hmem_p : ∀ v : Fin (a + b), v ∈ prev ↔ v.val < l ∨ (a ≤ v.val ∧ v.val < a + r) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have ht_lt : t < i := by omega
            have ht_len : t < a + b := by omega
            have hst : seq[t]'(by omega) = f1 ⟨t, ht_len⟩ := by
              dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
            rw [hst]; dsimp [f1]; rw [if_pos (by omega)]
            by_cases hte : t % 2 = 0
            · rw [if_pos hte]; left; dsimp; omega
            · rw [if_neg hte]; right; dsimp; omega
          · intro hv
            rcases hv with hlv | ⟨ha_v, hrv⟩
            · refine ⟨2 * v.val, by omega, ?_⟩
              have hst : seq[2 * v.val]'(by omega) = f1 ⟨2 * v.val, by omega⟩ := by
                dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
              rw [hst]; dsimp only [f1]; rw [if_pos (by omega), if_pos (by omega)]
              apply Fin.ext; dsimp only; omega
            · refine ⟨2 * (v.val - a) + 1, by omega, ?_⟩
              have hst : seq[2 * (v.val - a) + 1]'(by omega) = f1 ⟨2 * (v.val - a) + 1, by omega⟩ := by
                dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
              rw [hst]; dsimp only [f1]; rw [if_pos (by omega), if_neg (by omega)]
              apply Fin.ext; dsimp only; omega
        have hpe : l * r ≤ ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2 :=
          card_edges_bipartite_prefix prev l r (by omega) (by omega) hmem_p
        change 3 * (a * b) ≤ bnd i + ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2
        dsimp only [bnd, kabHeadBnd]; simp only [hlt2a, h0, ↓reduceIte]
        by_cases hodd_i : i % 2 = 1
        · simp only [hodd_i, ↓reduceIte]
          have hlr : l * r = (i / 2) * (i / 2 + 1) := by
            have h1 : l = i / 2 + 1 := by dsimp [l]; omega
            rw [h1, mul_comm]
          rw [hlr] at hpe
          have hle : (i / 2) * (i / 2 + 1) ≤ 3 * a * b := by
            have := Nat.mul_le_mul (show i / 2 ≤ a by omega) (show i / 2 + 1 ≤ a by omega)
            nlinarith
          have : 3 * (a * b) = 3 * a * b := by ring
          omega
        · simp only [hodd_i, ↓reduceIte]
          have hlr : l * r = (i / 2) * (i / 2) := by
            have h1 : l = i / 2 := by dsimp [l]; omega
            rw [h1]
          rw [hlr] at hpe
          have hle : (i / 2) * (i / 2) ≤ 3 * a * b := by
            have := Nat.mul_le_mul (show i / 2 ≤ a by omega) (show i / 2 ≤ a by omega)
            nlinarith
          have : 3 * (a * b) = 3 * a * b := by ring
          omega
      · have hmem_p : ∀ v : Fin (a + b), v ∈ prev ↔ v.val < a ∨ (a ≤ v.val ∧ v.val < a + (i - a)) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have ht_lt : t < i := by omega
            have hst : seq[t]'(by omega) = f1 ⟨t, by omega⟩ := by
              dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
            rw [hst]; dsimp [f1]
            by_cases ht2a : t < 2 * a
            · rw [if_pos ht2a]; split_ifs <;> (dsimp; omega)
            · rw [if_neg ht2a]; dsimp; omega
          · intro hv
            rcases hv with hlv | ⟨ha_v, hrv⟩
            · refine ⟨2 * v.val, by omega, ?_⟩
              have hst : seq[2 * v.val]'(by omega) = f1 ⟨2 * v.val, by omega⟩ := by
                dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
              rw [hst]; dsimp only [f1]; rw [if_pos (by omega), if_pos (by omega)]
              apply Fin.ext; dsimp only; omega
            · by_cases hlt2a_v : v.val < 2 * a
              · refine ⟨2 * (v.val - a) + 1, by omega, ?_⟩
                have hst : seq[2 * (v.val - a) + 1]'(by omega) = f1 ⟨2 * (v.val - a) + 1, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f1]; rw [if_pos (by omega), if_neg (by omega)]
                apply Fin.ext; dsimp only; omega
              · refine ⟨v.val, by omega, ?_⟩
                have hst : seq[v.val]'(by omega) = f1 ⟨v.val, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f1]; rw [if_neg hlt2a_v]
        have hpe : a * (i - a) ≤ ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2 :=
          card_edges_bipartite_prefix prev a (i - a) le_rfl (by omega) hmem_p
        change 3 * (a * b) ≤ bnd i + ((prev ×ˢ prev).filter (fun p => (graphKab a b).Adj p.1 p.2)).card / 2
        dsimp only [bnd]; rw [if_neg hlt2a]
        have hmul_eq : a * (3 * b - (i - a)) + a * (i - a) = 3 * (a * b) := by
          have : i - a ≤ 3 * b := by omega
          calc a * (3 * b - (i - a)) + a * (i - a) = a * ((3 * b - (i - a)) + (i - a)) := by ring
            _ = a * (3 * b) := by rw [Nat.sub_add_cancel this]
            _ = 3 * (a * b) := by ring
        omega
  have hId := card_IdistFac_le_of_order hm hr hodd (graphKab a b) seq hnodup hfull bnd hstep
  have hsplit : (List.range seq.length).foldl (fun acc i => acc * bnd i) 1 =
      (List.range (2 * a)).foldl (fun acc i => acc * bnd i) 1 *
      (List.range (b - a)).foldl (fun s j => s * bnd (2 * a + j)) 1 := by
    rw [hlen, show a + b = 2 * a + (b - a) by omega, foldl_split_add, foldl_pull_mul]
  rw [hsplit] at hId
  have foldl_congr_mem : ∀ (xs : List ℕ) (f g : ℕ → ℕ) (acc : ℕ),
      (∀ x ∈ xs, f x = g x) → xs.foldl (fun s x => s * f x) acc = xs.foldl (fun s x => s * g x) acc := by
    intro xs f g; induction xs with
    | nil => intro acc _; rfl
    | cons x xs ih => intro acc h; simp only [List.foldl_cons, h x List.mem_cons_self]; exact ih _ (fun y hy => h y (List.mem_cons_of_mem x hy))
  have hhead_eq : (List.range (2 * a)).foldl (fun s i => s * bnd i) 1 =
      (List.range (2 * a)).foldl (fun s i => s * kabHeadBnd a (3 * a * b) i) 1 :=
    foldl_congr_mem _ _ _ 1 fun i hi => by
      have hlt : i < 2 * a := List.mem_range.mp hi
      dsimp [bnd]; rw [if_pos hlt]
  rw [hhead_eq] at hId
  have hpull : (List.range (b - a)).foldl (fun s j => s * bnd (2 * a + j)) 1 =
      (List.range (b - a)).foldl (fun s j => s * (a * (3 * b - (a + j)))) 1 :=
    foldl_congr_mem _ _ _ 1 fun j _ => by
      dsimp [bnd]; rw [if_neg (by omega), show 2 * a + j - a = a + j by omega]
  rw [hpull, foldl_a_desc a b (b - a) le_rfl] at hId
  exact hId

/-- Exact head+tail 1-neighbor bound on `|IdistFac(K_{a,b}/e)|` at `M = 3ab` (odd `a, b`, `2 ≤ a ≤ b`). -/
private lemma card_IdistFac_KabContract_le {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b)
    (hodd : (3 * (a * b)) % 2 = 1) :
    (IdistFac (r := 3) (m := a * b) (by nlinarith) (by decide) (graphKabContract a b)).card ≤
      (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * a * b) i) 1 *
      (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) := by
  have hm : 1 ≤ a * b := by nlinarith
  have hr : 1 ≤ 3 := by decide
  -- Vertex order: [0, 1, a, 2, a+1, ..., a-1, 2a-2, 2a-1, ..., a+b-2]
  let f2 (i : Fin (a + b - 1)) : Fin (a + b - 1) :=
    if i.val = 0 then ⟨0, by omega⟩
    else if i.val < 2 * a - 1 then
      if i.val % 2 = 1 then ⟨(i.val + 1) / 2, by omega⟩ else ⟨a + i.val / 2 - 1, by omega⟩
    else i
  have hf2_inj : Function.Injective f2 := by
    intro x y hxy; have hv := congrArg Fin.val hxy
    dsimp only [f2] at hv
    split_ifs at hv <;> exact Fin.ext (by first | exact hv | (dsimp only at hv; omega))
  let seq : List (Fin (a + b - 1)) := (List.finRange (a + b - 1)).map f2
  have hlen : seq.length = a + b - 1 := by simp [seq]
  have hnodup : seq.Nodup := (List.nodup_finRange (a + b - 1)).map hf2_inj
  have hfull : ∀ x : Fin (a + b - 1), x ∈ seq := fun x => by
    rcases Finite.surjective_of_injective hf2_inj x with ⟨i, rfl⟩
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  let bnd (i : ℕ) : ℕ :=
    if i < 2 * a - 1 then kabCHeadBnd a (3 * a * b) i else a * (3 * b - (i - a))
  have hstep : ∀ i (hi : i < seq.length),
      let u := seq[i]
      let prev := (seq.take i).toFinset
      let prevE := ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2
      (∀ x ∈ prev, ¬ (graphKabContract a b).Adj u x) ∧ 3 * (a * b) + 1 ≤ bnd i ∨
      (∃ x ∈ prev, (graphKabContract a b).Adj u x) ∧ 3 * (a * b) ≤ bnd i + prevE := by
    intro i hi
    have hilen : i < a + b - 1 := by rwa [hlen] at hi
    have hsi : seq[i]'hi = f2 ⟨i, hilen⟩ := by dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
    by_cases h0 : i = 0
    · left; subst h0; refine ⟨fun x hx => by simp at hx, ?_⟩
      dsimp [bnd, kabCHeadBnd]; rw [if_pos (by omega)]; nlinarith
    · right
      let prev := (seq.take i).toFinset
      have hmem0 : (⟨0, by omega⟩ : Fin (a + b - 1)) ∈ prev := by
        simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
        exact ⟨0, by omega, by simp [seq, f2]⟩
      have hne0 : seq[i]'hi ≠ ⟨0, by omega⟩ := by
        rw [hsi]; dsimp [f2]; intro heq; have hv := congrArg Fin.val heq
        split_ifs at hv <;> dsimp at hv <;> omega
      refine ⟨⟨⟨0, by omega⟩, hmem0, ⟨hne0, Or.inr (Or.inl rfl)⟩⟩, ?_⟩
      by_cases hlt : i < 2 * a - 1
      · let l := i / 2 + 1
        let r := (i - 1) / 2
        have hmem_p : ∀ v : Fin (a + b - 1), v ∈ prev ↔ v.val < l ∨ (a ≤ v.val ∧ v.val < a + r) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hst : seq[t]'(by omega) = f2 ⟨t, by omega⟩ := by
              dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
            rw [hst]; dsimp [f2]
            by_cases ht0 : t = 0
            · rw [if_pos ht0]; left; dsimp; omega
            · rw [if_neg ht0, if_pos (by omega)]
              by_cases hto : t % 2 = 1
              · rw [if_pos hto]; left; dsimp; omega
              · rw [if_neg hto]; right; dsimp; omega
          · intro hv
            rcases hv with hlv | ⟨ha_v, hrv⟩
            · by_cases hv0 : v.val = 0
              · refine ⟨0, by omega, ?_⟩
                have hst : seq[0]'(by omega) = f2 ⟨0, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; exact Fin.ext (by simp [f2, hv0])
              · refine ⟨2 * v.val - 1, by omega, ?_⟩
                have hst : seq[2 * v.val - 1]'(by omega) = f2 ⟨2 * v.val - 1, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f2]; rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
                apply Fin.ext; dsimp only; omega
            · refine ⟨2 * (v.val - a + 1), by omega, ?_⟩
              have hst : seq[2 * (v.val - a + 1)]'(by omega) = f2 ⟨2 * (v.val - a + 1), by omega⟩ := by
                dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
              rw [hst]; dsimp only [f2]
              rw [if_neg (show 2 * (v.val - a + 1) ≠ 0 by omega),
                  if_pos (show 2 * (v.val - a + 1) < 2 * a - 1 by omega),
                  if_neg (show 2 * (v.val - a + 1) % 2 ≠ 1 by omega)]
              apply Fin.ext; dsimp only; omega
        have hpe : (l - 1) + r + (l - 1) * r ≤ ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2 :=
          card_edges_bipartite_contract_prefix (by omega) (by omega) prev l r (by omega) (by omega) (by omega) hmem_p
        change 3 * (a * b) ≤ bnd i + ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2
        dsimp only [bnd, kabCHeadBnd]; simp only [hlt, h0, ↓reduceIte]
        by_cases hodd_i : i % 2 = 1
        · simp only [hodd_i, ↓reduceIte]
          have hlr : l = (i + 1) / 2 ∧ r = (i + 1) / 2 - 1 := by dsimp [l, r]; omega
          have hid : (l - 1) + r + (l - 1) * r = (i + 1) / 2 * ((i + 1) / 2) - 1 := by
            rw [hlr.1, hlr.2]
            cases hq : (i + 1) / 2 with
            | zero => omega
            | succ q => simp only [Nat.add_sub_cancel]; rw [show (q + 1) * (q + 1) = (q + q + q * q) + 1 by ring, Nat.add_sub_cancel]
          rw [hid] at hpe
          have hle : (i + 1) / 2 * ((i + 1) / 2) - 1 ≤ 3 * a * b := by
            have := Nat.mul_le_mul (show (i + 1) / 2 ≤ a by omega) (show (i + 1) / 2 ≤ a by omega)
            have : a * a ≤ 3 * a * b := by nlinarith
            omega
          have : 3 * (a * b) = 3 * a * b := by ring
          omega
        · simp only [hodd_i, ↓reduceIte]
          have hlr : l = i / 2 + 1 ∧ r = i / 2 - 1 := by dsimp [l, r]; omega
          have hid : (l - 1) + r + (l - 1) * r = i / 2 * (i / 2 + 1) - 1 := by
            rw [hlr.1, hlr.2]
            cases hq : i / 2 with
            | zero => omega
            | succ q => simp only [Nat.add_sub_cancel]; rw [show (q + 1) * (q + 1 + 1) = ((q + 1) + q + (q + 1) * q) + 1 by ring, Nat.add_sub_cancel]
          rw [hid] at hpe
          have hle : i / 2 * (i / 2 + 1) - 1 ≤ 3 * a * b := by
            have := Nat.mul_le_mul (show i / 2 ≤ a by omega) (show i / 2 + 1 ≤ a by omega)
            have : a * a ≤ 3 * a * b := by nlinarith
            omega
          have : 3 * (a * b) = 3 * a * b := by ring
          omega
      · have hmem_p : ∀ v : Fin (a + b - 1), v ∈ prev ↔ v.val < a ∨ (a ≤ v.val ∧ v.val < a + (i - a)) := fun v => by
          simp only [prev, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have hst : seq[t]'(by omega) = f2 ⟨t, by omega⟩ := by
              dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
            rw [hst]; dsimp [f2]
            by_cases ht0 : t = 0
            · rw [if_pos ht0]; left; dsimp; omega
            · rw [if_neg ht0]
              by_cases ht2a : t < 2 * a - 1
              · rw [if_pos ht2a]; split_ifs <;> (dsimp; omega)
              · rw [if_neg ht2a]; dsimp; omega
          · intro hv
            rcases hv with hlv | ⟨ha_v, hrv⟩
            · by_cases hv0 : v.val = 0
              · refine ⟨0, by omega, ?_⟩
                have hst : seq[0]'(by omega) = f2 ⟨0, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; exact Fin.ext (by simp [f2, hv0])
              · refine ⟨2 * v.val - 1, by omega, ?_⟩
                have hst : seq[2 * v.val - 1]'(by omega) = f2 ⟨2 * v.val - 1, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f2]
                rw [if_neg (show 2 * v.val - 1 ≠ 0 by omega),
                    if_pos (show 2 * v.val - 1 < 2 * a - 1 by omega),
                    if_pos (show (2 * v.val - 1) % 2 = 1 by omega)]
                apply Fin.ext; dsimp only; omega
            · by_cases hlt_v : v.val < 2 * a - 1
              · refine ⟨2 * (v.val - a + 1), by
                  exact Nat.lt_min.mpr ⟨by omega, by rw [hlen]; omega⟩, ?_⟩
                have hst : seq[2 * (v.val - a + 1)]'(by omega) = f2 ⟨2 * (v.val - a + 1), by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f2]
                rw [if_neg (show 2 * (v.val - a + 1) ≠ 0 by omega),
                    if_pos (show 2 * (v.val - a + 1) < 2 * a - 1 by omega),
                    if_neg (show 2 * (v.val - a + 1) % 2 ≠ 1 by omega)]
                apply Fin.ext; dsimp only; omega
              · refine ⟨v.val, Nat.lt_min.mpr ⟨by omega, by rw [hlen]; exact v.isLt⟩, ?_⟩
                have hst : seq[v.val]'(by omega) = f2 ⟨v.val, by omega⟩ := by
                  dsimp [seq]; rw [List.getElem_map, List.getElem_finRange]; rfl
                rw [hst]; dsimp only [f2]
                rw [if_neg (show v.val ≠ 0 by omega), if_neg hlt_v]
        have hpe : (a - 1) + (i - a) + (a - 1) * (i - a) ≤
            ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2 :=
          card_edges_bipartite_contract_prefix (by omega) (by omega) prev a (i - a) (by omega) le_rfl (by omega) hmem_p
        change 3 * (a * b) ≤ bnd i + ((prev ×ˢ prev).filter (fun p => (graphKabContract a b).Adj p.1 p.2)).card / 2
        dsimp only [bnd]; rw [if_neg hlt]
        have hmul_eq : a * (3 * b - (i - a)) + a * (i - a) = 3 * (a * b) := by
          have : i - a ≤ 3 * b := by omega
          calc a * (3 * b - (i - a)) + a * (i - a) = a * ((3 * b - (i - a)) + (i - a)) := by ring
            _ = a * (3 * b) := by rw [Nat.sub_add_cancel this]
            _ = 3 * (a * b) := by ring
        have hge : a * (i - a) ≤ (a - 1) + (i - a) + (a - 1) * (i - a) := by
          have : 1 + (a - 1) = a := by omega
          nlinarith
        omega
  have hId := card_IdistFac_le_of_order hm hr hodd (graphKabContract a b) seq hnodup hfull bnd hstep
  have hsplit : (List.range seq.length).foldl (fun acc i => acc * bnd i) 1 =
      (List.range (2 * a - 1)).foldl (fun acc i => acc * bnd i) 1 *
      (List.range (b - a)).foldl (fun s j => s * bnd ((2 * a - 1) + j)) 1 := by
    rw [hlen, show a + b - 1 = (2 * a - 1) + (b - a) by omega, foldl_split_add, foldl_pull_mul]
  rw [hsplit] at hId
  have foldl_congr_mem : ∀ (xs : List ℕ) (f g : ℕ → ℕ) (acc : ℕ),
      (∀ x ∈ xs, f x = g x) → xs.foldl (fun s x => s * f x) acc = xs.foldl (fun s x => s * g x) acc := by
    intro xs f g; induction xs with
    | nil => intro acc _; rfl
    | cons x xs ih => intro acc h; simp only [List.foldl_cons, h x List.mem_cons_self]; exact ih _ (fun y hy => h y (List.mem_cons_of_mem x hy))
  have hhead_eq : (List.range (2 * a - 1)).foldl (fun s i => s * bnd i) 1 =
      (List.range (2 * a - 1)).foldl (fun s i => s * kabCHeadBnd a (3 * a * b) i) 1 :=
    foldl_congr_mem _ _ _ 1 fun i hi => by
      have hlt : i < 2 * a - 1 := List.mem_range.mp hi
      dsimp [bnd]; rw [if_pos hlt]
  rw [hhead_eq] at hId
  have hpull : (List.range (b - a)).foldl (fun s j => s * bnd ((2 * a - 1) + j)) 1 =
      (List.range (b - a)).foldl (fun s j => s * (a * (3 * b - (a - 1 + j)))) 1 :=
    foldl_congr_mem _ _ _ 1 fun j _ => by
      dsimp [bnd]; rw [if_neg (by omega), show (2 * a - 1) + j - a = a - 1 + j by omega]
  have hdesc1 : ∀ k ≤ b - a,
      (List.range k).foldl (fun acc j => acc * (a * (3 * b - (a - 1 + j)))) 1 =
        a ^ k * (3 * b - a + 1).descFactorial k := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), Nat.descFactorial_succ, pow_succ]
      have : 3 * b - (a - 1 + k) = 3 * b - a + 1 - k := by omega
      rw [this]; ring
  rw [hpull, hdesc1 (b - a) le_rfl] at hId
  exact hId

/-- Tail ratio for `b ↦ b + 2`: `16 * b^6 * T(a, b+2) ≤ 729 * a^2 * b^6 * (b+1) * (b+2) * T(a, b)` for `a ≥ 7, b ≥ a`. -/
private lemma tail_step_desc_le {a b : ℕ} (ha : 7 ≤ a) (hab : a ≤ b) :
    16 * b ^ 6 * (a ^ (b + 2 - a) * (3 * (b + 2) - a + 1).descFactorial (b + 2 - a)) ≤
    a ^ 2 * 729 * b ^ 6 * (b + 1) * (b + 2) * (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) := by
  have hba : b + 2 - a = (b - a) + 2 := by omega
  rw [hba, pow_add]
  have hdesc_eq : ∀ (n k : ℕ), k ≤ n → n.descFactorial k * (n - k).factorial = n.factorial :=
    fun n k h => by rw [Nat.descFactorial_eq_factorial_mul_choose]; rw [mul_comm, ← Nat.choose_mul_factorial_mul_factorial h]; ring
  have h1 : (3 * (b + 2) - a + 1).descFactorial ((b - a) + 2) * (2 * b + 5).factorial = (3 * b + 7 - a).factorial := by
    have := hdesc_eq (3 * (b + 2) - a + 1) ((b - a) + 2) (by omega)
    rw [show (3 * (b + 2) - a + 1) - ((b - a) + 2) = 2 * b + 5 by omega,
        show 3 * (b + 2) - a + 1 = 3 * b + 7 - a by omega] at this
    rwa [show 3 * (b + 2) - a + 1 = 3 * b + 7 - a by omega]
  have h2 : (3 * b - a + 1).descFactorial (b - a) * (2 * b + 1).factorial = (3 * b + 1 - a).factorial := by
    have := hdesc_eq (3 * b - a + 1) (b - a) (by omega)
    rw [show (3 * b - a + 1) - (b - a) = 2 * b + 1 by omega,
        show 3 * b - a + 1 = 3 * b + 1 - a by omega] at this
    rwa [show 3 * b - a + 1 = 3 * b + 1 - a by omega]
  have htop : (3 * b + 7 - a).factorial =
      (3 * b + 1 - a).factorial * ((3 * b + 1 - a + 1) * (3 * b + 1 - a + 2) * (3 * b + 1 - a + 3) *
        (3 * b + 1 - a + 4) * (3 * b + 1 - a + 5) * (3 * b + 1 - a + 6)) := by
    have hstep : ∀ n, (n + 1).factorial = (n + 1) * n.factorial := fun n => Nat.factorial_succ n
    have : 3 * b + 7 - a = 3 * b + 1 - a + 6 := by omega
    rw [this]; iterate 6 rw [hstep]
    ring
  have hbot : (2 * b + 5).factorial =
      (2 * b + 1).factorial * ((2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5)) := by
    have hstep : ∀ n, (n + 1).factorial = (n + 1) * n.factorial := fun n => Nat.factorial_succ n
    iterate 4 rw [hstep]
    ring
  have htop_le : (3 * b + 1 - a + 1) * (3 * b + 1 - a + 2) * (3 * b + 1 - a + 3) *
      (3 * b + 1 - a + 4) * (3 * b + 1 - a + 5) * (3 * b + 1 - a + 6) ≤ (3 * b) ^ 6 := by
    have hs : 3 * b + 1 - a + 6 ≤ 3 * b := by omega
    rw [show (3 * b) ^ 6 = (3 * b) * (3 * b) * (3 * b) * (3 * b) * (3 * b) * (3 * b) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hbot_ge : 16 * b ^ 4 ≤ (2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5) := by
    rw [show 16 * b ^ 4 = (2 * b) * (2 * b) * (2 * b) * (2 * b) by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)) (by omega)
  have hbb_ge : b ^ 2 ≤ (b + 1) * (b + 2) := by nlinarith
  have hfact_pos : 0 < (2 * b + 5).factorial := Nat.factorial_pos _
  have hmul : (16 * b ^ 6 * (a ^ (b - a) * a ^ 2 * (3 * (b + 2) - a + 1).descFactorial ((b - a) + 2))) * (2 * b + 5).factorial ≤
      (a ^ 2 * 729 * b ^ 6 * (b + 1) * (b + 2) * (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a))) * (2 * b + 5).factorial := by
    have h12 : (16 * b ^ 4) * b ^ 2 ≤ ((2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5)) * ((b + 1) * (b + 2)) :=
      Nat.mul_le_mul hbot_ge hbb_ge
    have hstep1 : ((16 * b ^ 4) * b ^ 2) * (a ^ (b - a) * a ^ 2 * (3 * b + 1 - a).factorial) *
        ((3 * b + 1 - a + 1) * (3 * b + 1 - a + 2) * (3 * b + 1 - a + 3) * (3 * b + 1 - a + 4) * (3 * b + 1 - a + 5) * (3 * b + 1 - a + 6)) ≤
      (((2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5)) * ((b + 1) * (b + 2))) *
        (a ^ (b - a) * a ^ 2 * (3 * b + 1 - a).factorial) * (3 * b) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ h12) htop_le
    calc _ = 16 * b ^ 6 * a ^ (b - a) * a ^ 2 * ((3 * (b + 2) - a + 1).descFactorial ((b - a) + 2) * (2 * b + 5).factorial) := by ring
      _ = 16 * b ^ 6 * a ^ (b - a) * a ^ 2 * (3 * b + 7 - a).factorial := by rw [h1]
      _ = ((16 * b ^ 4) * b ^ 2) * (a ^ (b - a) * a ^ 2 * (3 * b + 1 - a).factorial) *
            ((3 * b + 1 - a + 1) * (3 * b + 1 - a + 2) * (3 * b + 1 - a + 3) * (3 * b + 1 - a + 4) * (3 * b + 1 - a + 5) * (3 * b + 1 - a + 6)) := by
            rw [htop]; ring
      _ ≤ (((2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5)) * ((b + 1) * (b + 2))) *
            (a ^ (b - a) * a ^ 2 * (3 * b + 1 - a).factorial) * (3 * b) ^ 6 := hstep1
      _ = a ^ 2 * 729 * b ^ 6 * (b + 1) * (b + 2) * (a ^ (b - a) * ((3 * b - a + 1).descFactorial (b - a) * (2 * b + 1).factorial)) *
            ((2 * b + 2) * (2 * b + 3) * (2 * b + 4) * (2 * b + 5)) := by
            rw [h2, show 3 * b + 1 - a = 3 * b - a + 1 by omega]; ring
      _ = _ := by rw [hbot]; ring
  exact Nat.le_of_mul_le_mul_right hmul hfact_pos

private lemma kab_odd_ind_of_base {a b₀ : ℕ}
    (ha : 7 ≤ a) (hb0 : a ≤ b₀)
    (hbin67 : 132 * (a * b₀) + 74 ≤ 2 * (a * b₀) ^ 2)
    (hstep_ineq :
      (3 * b₀ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₀ + 2) ^ 2 * 30 ^ (2 * a) ≤
      (3 * b₀ - a) ^ (2 * a) * 16 * b₀ ^ 2 * 67 ^ (2 * a))
    (hbase :
      let m₀ := a * b₀
      let T₀ := a ^ (b₀ - a) * (3 * b₀ - a + 1).descFactorial (b₀ - a)
      let H₀ := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m₀) i) 1 * T₀ * 3 ^ m₀
      let C₀ := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₀) i) 1 * T₀ *
                (2 * m₀ + 1) * 3 ^ (m₀ - 1) * m₀
      H₀ + C₀ < Nat.factorial a * Nat.factorial b₀ * (3 * m₀).choose m₀) :
    ∀ k : ℕ,
      let b := b₀ + 2 * k
      let m := a * b
      let T := a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)
      let H := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1 * T * 3 ^ m
      let C := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1 * T *
               (2 * m + 1) * 3 ^ (m - 1) * m
      H + C < Nat.factorial a * Nat.factorial b * (3 * m).choose m := by
    intro k
    induction k with
    | zero => simpa using hbase
    | succ k ih =>
      intro b m T H C
      set b₁ := b₀ + 2 * k
      set m₁ := a * b₁
      set T₁ := a ^ (b₁ - a) * (3 * b₁ - a + 1).descFactorial (b₁ - a)
      set H₁ := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m₁) i) 1 * T₁ * 3 ^ m₁
      set C₁ := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₁) i) 1 * T₁ *
                (2 * m₁ + 1) * 3 ^ (m₁ - 1) * m₁
      have hb_eq : b = b₁ + 2 := by dsimp [b, b₁]; omega
      have hm_eq : m = m₁ + 2 * a := by dsimp [m, m₁]; rw [hb_eq]; ring
      have hb1_ge : b₀ ≤ b₁ := by omega
      have hm1_ge : a * b₀ ≤ m₁ := Nat.mul_le_mul_left a hb1_ge
      have hhead_mono : (3 * b₁ + 6 - a) * (3 * b₀ - a) ≤ (3 * b₀ + 6 - a) * (3 * b₁ - a) := by
        zify [show a ≤ 3 * b₁ by omega, show a ≤ 3 * b₀ by omega,
              show a ≤ 3 * b₁ + 6 by omega, show a ≤ 3 * b₀ + 6 by omega]
        nlinarith
      have hhead_b_mono : (b₁ + 2) ^ 2 * b₀ ^ 2 ≤ (b₀ + 2) ^ 2 * b₁ ^ 2 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith) 2
      have hstep_b1 :
          (3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 2) ^ 2 * 30 ^ (2 * a) ≤
          (3 * b₁ - a) ^ (2 * a) * 16 * b₁ ^ 2 * 67 ^ (2 * a) := by
        have hp : (3 * b₁ + 6 - a) ^ (2 * a) * (3 * b₀ - a) ^ (2 * a) ≤
            (3 * b₀ + 6 - a) ^ (2 * a) * (3 * b₁ - a) ^ (2 * a) := by
          rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left hhead_mono _
        have hpos : 0 < (3 * b₀ - a) ^ (2 * a) * b₀ ^ 2 :=
          Nat.mul_pos (pow_pos (by omega) _) (pow_pos (by omega) 2)
        have hmul : ((3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 2) ^ 2 * 30 ^ (2 * a)) *
              ((3 * b₀ - a) ^ (2 * a) * b₀ ^ 2) ≤
            ((3 * b₁ - a) ^ (2 * a) * 16 * b₁ ^ 2 * 67 ^ (2 * a)) *
              ((3 * b₀ - a) ^ (2 * a) * b₀ ^ 2) := by
          calc _ = ((3 * b₁ + 6 - a) ^ (2 * a) * (3 * b₀ - a) ^ (2 * a)) *
                   ((b₁ + 2) ^ 2 * b₀ ^ 2) * ((a * a * 729) * 30 ^ (2 * a)) := by ring
            _ ≤ ((3 * b₀ + 6 - a) ^ (2 * a) * (3 * b₁ - a) ^ (2 * a)) *
                   ((b₀ + 2) ^ 2 * b₁ ^ 2) * ((a * a * 729) * 30 ^ (2 * a)) :=
                   Nat.mul_le_mul_right _ (Nat.mul_le_mul hp hhead_b_mono)
            _ = (3 * b₁ - a) ^ (2 * a) * b₁ ^ 2 *
                   ((3 * b₀ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₀ + 2) ^ 2 * 30 ^ (2 * a)) := by ring
            _ ≤ (3 * b₁ - a) ^ (2 * a) * b₁ ^ 2 *
                   ((3 * b₀ - a) ^ (2 * a) * 16 * b₀ ^ 2 * 67 ^ (2 * a)) := Nat.mul_le_mul_left _ hstep_ineq
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_right hmul hpos
      -- Head bounds at b₁ ↦ b₁ + 2
      have hH_hd : (3 * b₁ - a) ^ (2 * a) * (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1 ≤
          (3 * b₁ + 6 - a) ^ (2 * a) * (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m₁) i) 1 := by
        have h := foldl_ratio_one (fun i => kabHeadBnd a (3 * a * (b₁ + 2)) i) (fun i => kabHeadBnd a (3 * a * b₁) i)
          (3 * b₁ + 6 - a) (3 * b₁ - a) (List.range (2 * a))
          (fun i hi => kabHeadBnd_step_ratio (by omega) (by omega) (List.mem_range.mp hi))
        rw [List.length_range] at h
        simpa [m, m₁, hb_eq, mul_assoc] using h
      have hC_hd : (3 * b₁ - a) ^ (2 * a) * (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1 ≤
          (3 * b₁ + 6 - a) ^ (2 * a) * (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₁) i) 1 := by
        set cf := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1
        set cg := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₁) i) 1
        have h : (3 * b₁ - a) ^ (2 * a - 1) * cf ≤ (3 * b₁ + 6 - a) ^ (2 * a - 1) * cg := by
          have hr := foldl_ratio_one (fun i => kabCHeadBnd a (3 * a * (b₁ + 2)) i) (fun i => kabCHeadBnd a (3 * a * b₁) i)
            (3 * b₁ + 6 - a) (3 * b₁ - a) (List.range (2 * a - 1))
            (fun i hi => kabCHeadBnd_step_ratio (by omega) (by omega) (List.mem_range.mp hi))
          rw [List.length_range] at hr
          have heqm : 3 * a * (b₁ + 2) = 3 * m := by dsimp [m]; rw [hb_eq]; ring
          have heqm1 : 3 * a * b₁ = 3 * m₁ := by dsimp [m₁]; ring
          rwa [heqm, heqm1] at hr
        have hpow_l : (3 * b₁ - a) ^ (2 * a) = (3 * b₁ - a) * (3 * b₁ - a) ^ (2 * a - 1) := by
          conv_lhs => rw [show 2 * a = (2 * a - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        have hpow_r : (3 * b₁ + 6 - a) ^ (2 * a) = (3 * b₁ + 6 - a) * (3 * b₁ + 6 - a) ^ (2 * a - 1) := by
          conv_lhs => rw [show 2 * a = (2 * a - 1) + 1 by omega]
          rw [pow_succ, mul_comm]
        rw [hpow_l, hpow_r, mul_assoc, mul_assoc]
        exact Nat.mul_le_mul (by omega) h
      -- Tail bound
      have hT_step := tail_step_desc_le ha (by omega : a ≤ b₁)
      have hT_clean : 16 * T ≤ a ^ 2 * 729 * (b₁ + 1) * (b₁ + 2) * T₁ := by
        have hb6_pos : 0 < b₁ ^ 6 := pow_pos (by omega) 6
        have : (16 * T) * b₁ ^ 6 ≤ (a ^ 2 * 729 * (b₁ + 1) * (b₁ + 2) * T₁) * b₁ ^ 6 := by
          calc (16 * T) * b₁ ^ 6 = 16 * b₁ ^ 6 * T := by ring
            _ ≤ a ^ 2 * 729 * b₁ ^ 6 * (b₁ + 1) * (b₁ + 2) * T₁ := by
                dsimp only [T, T₁]; rw [hb_eq]; exact hT_step
            _ = (a ^ 2 * 729 * (b₁ + 1) * (b₁ + 2) * T₁) * b₁ ^ 6 := by ring
        exact Nat.le_of_mul_le_mul_right this hb6_pos
      -- Factorials & binomial step
      have hfac_b : Nat.factorial b = (b₁ + 1) * (b₁ + 2) * Nat.factorial b₁ := by
        rw [hb_eq, Nat.factorial_succ, Nat.factorial_succ]; ring
      have hClb : 67 ^ (2 * a) * (3 * m₁).choose m₁ ≤ 10 ^ (2 * a) * (3 * m).choose m := by
        have hstep_rat : ∀ x ≥ m₁, 67 * (2 * (x + 1) * (2 * x + 1)) ≤ 10 * (3 * (3 * x + 2) * (3 * x + 1)) := by
          intro x hx
          have hxm : a * b₀ ≤ x := le_trans hm1_ge hx
          have h1 : 132 * x + 74 ≤ 2 * x ^ 2 := by
            have hxx : (a * b₀) ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left hxm 2
            have hd : 132 * (x - a * b₀) ≤ 2 * (x - a * b₀) * (x + a * b₀) := by
              have : 66 ≤ x + a * b₀ := by
                have : 49 ≤ a * b₀ := Nat.mul_le_mul ha (le_trans ha hb0)
                omega
              calc 132 * (x - a * b₀) = 2 * (x - a * b₀) * 66 := by ring
                _ ≤ 2 * (x - a * b₀) * (x + a * b₀) := Nat.mul_le_mul_left _ this
            have hdiff : 2 * x ^ 2 - 2 * (a * b₀) ^ 2 = 2 * (x - a * b₀) * (x + a * b₀) := by
              zify [hxm, Nat.mul_le_mul_left 2 hxx]; ring
            omega
          zify at h1 ⊢
          linarith
        have h := choose_3m_step_rat_iter (m0 := m₁) (num := 67) (den := 10) (by decide) hstep_rat (2 * a)
        rwa [← hm_eq] at h
      -- Ratio multiplier K := (3b₁ - a)^(2a) * 16 * b₁^2 * 10^(2a)
      set K := (3 * b₁ - a) ^ (2 * a) * 16 * b₁ ^ 2 * 10 ^ (2 * a)
      set P := (3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 2) ^ 2 * 30 ^ (2 * a)
      have hP_le : P * 10 ^ (2 * a) ≤ K * 67 ^ (2 * a) := by
        calc P * 10 ^ (2 * a) ≤ ((3 * b₁ - a) ^ (2 * a) * 16 * b₁ ^ 2 * 67 ^ (2 * a)) * 10 ^ (2 * a) :=
              Nat.mul_le_mul_right _ hstep_b1
          _ = K * 67 ^ (2 * a) := by dsimp [K]; ring
      have hH_step : K * H ≤ P * (b₁ + 1) * (b₁ + 2) * H₁ := by
        have h3pow : 3 ^ m = 3 ^ (2 * a) * 3 ^ m₁ := by rw [hm_eq, pow_add]; ring
        have h30 : (30 : ℕ) ^ (2 * a) = 10 ^ (2 * a) * 3 ^ (2 * a) := by
          rw [show (30 : ℕ) = 10 * 3 by decide, mul_pow]
        set hd := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1
        set hd₁ := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m₁) i) 1
        have hH_mul : (3 * b₁ - a) ^ (2 * a) * 16 * (hd * T) ≤
            (3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 1) * (b₁ + 2) * (hd₁ * T₁) := by
          calc _ = ((3 * b₁ - a) ^ (2 * a) * hd) * (16 * T) := by ring
            _ ≤ ((3 * b₁ + 6 - a) ^ (2 * a) * hd₁) * (a ^ 2 * 729 * (b₁ + 1) * (b₁ + 2) * T₁) :=
                Nat.mul_le_mul hH_hd hT_clean
            _ = _ := by ring
        have hb_le : b₁ ^ 2 * (10 ^ (2 * a) * 3 ^ (2 * a)) ≤ (b₁ + 2) ^ 2 * 30 ^ (2 * a) := by
          rw [h30]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
        calc K * H
            = (b₁ ^ 2 * (10 ^ (2 * a) * 3 ^ (2 * a))) * 3 ^ m₁ * ((3 * b₁ - a) ^ (2 * a) * 16 * (hd * T)) := by
                dsimp only [K, H]; rw [h3pow]; ring
          _ ≤ ((b₁ + 2) ^ 2 * 30 ^ (2 * a)) * 3 ^ m₁ *
                ((3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 1) * (b₁ + 2) * (hd₁ * T₁)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_right _ hb_le) hH_mul
          _ = P * (b₁ + 1) * (b₁ + 2) * H₁ := by dsimp only [P, H₁]; ring
      have hC_step : K * C ≤ P * (b₁ + 1) * (b₁ + 2) * C₁ := by
        have h3pow : 3 ^ (m - 1) = 3 ^ (2 * a) * 3 ^ (m₁ - 1) := by
          have hm1_pos : 1 ≤ m₁ := Nat.mul_pos (by omega) (by omega)
          rw [show m - 1 = (2 * a) + (m₁ - 1) by omega, pow_add]
        have h30 : (30 : ℕ) ^ (2 * a) = 10 ^ (2 * a) * 3 ^ (2 * a) := by
          rw [show (30 : ℕ) = 10 * 3 by decide, mul_pow]
        set chd := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1
        set chd₁ := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₁) i) 1
        have hratio_m : b₁ ^ 2 * ((2 * m + 1) * m) ≤ (b₁ + 2) ^ 2 * ((2 * m₁ + 1) * m₁) := by
          have h1 : b₁ * m = (b₁ + 2) * m₁ := by dsimp only [m, m₁]; rw [hb_eq]; ring
          have h2 : b₁ * (2 * m + 1) ≤ (b₁ + 2) * (2 * m₁ + 1) := by
            have he : b₁ * (2 * m) = (b₁ + 2) * (2 * m₁) := by dsimp only [m, m₁]; rw [hb_eq]; ring
            calc b₁ * (2 * m + 1) = b₁ * (2 * m) + b₁ := by ring
              _ = (b₁ + 2) * (2 * m₁) + b₁ := by rw [he]
              _ ≤ (b₁ + 2) * (2 * m₁) + (b₁ + 2) := Nat.add_le_add_left (by omega) _
              _ = (b₁ + 2) * (2 * m₁ + 1) := by ring
          calc b₁ ^ 2 * ((2 * m + 1) * m) = (b₁ * (2 * m + 1)) * (b₁ * m) := by ring
            _ ≤ ((b₁ + 2) * (2 * m₁ + 1)) * ((b₁ + 2) * m₁) := by rw [h1]; exact Nat.mul_le_mul_right _ h2
            _ = (b₁ + 2) ^ 2 * ((2 * m₁ + 1) * m₁) := by ring
        have hC_mul : (3 * b₁ - a) ^ (2 * a) * 16 * (chd * T) ≤
            (3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 1) * (b₁ + 2) * (chd₁ * T₁) := by
          calc _ = ((3 * b₁ - a) ^ (2 * a) * chd) * (16 * T) := by ring
            _ ≤ ((3 * b₁ + 6 - a) ^ (2 * a) * chd₁) * (a ^ 2 * 729 * (b₁ + 1) * (b₁ + 2) * T₁) :=
                Nat.mul_le_mul hC_hd hT_clean
            _ = _ := by ring
        calc K * C
            = (b₁ ^ 2 * ((2 * m + 1) * m)) * (10 ^ (2 * a) * 3 ^ (2 * a) * 3 ^ (m₁ - 1)) *
                ((3 * b₁ - a) ^ (2 * a) * 16 * (chd * T)) := by
                dsimp only [K, C]; rw [h3pow]; ring
          _ ≤ ((b₁ + 2) ^ 2 * ((2 * m₁ + 1) * m₁)) * ((10 ^ (2 * a) * 3 ^ (2 * a)) * 3 ^ (m₁ - 1)) *
                ((3 * b₁ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₁ + 1) * (b₁ + 2) * (chd₁ * T₁)) :=
                Nat.mul_le_mul (Nat.mul_le_mul hratio_m le_rfl) hC_mul
          _ = P * (b₁ + 1) * (b₁ + 2) * C₁ := by dsimp only [P, C₁]; rw [h30]; ring
      have hK_pos : 0 < K * 10 ^ (2 * a) := by
        dsimp only [K]
        have hb1_pos : 0 < b₁ := by omega
        have h3ba_pos : 0 < 3 * b₁ - a := by omega
        positivity
      have hmul_tot : (K * 10 ^ (2 * a)) * (H + C) <
          (K * 10 ^ (2 * a)) * (Nat.factorial a * Nat.factorial b * (3 * m).choose m) := by
        have hPpos : 0 < (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) := by
          dsimp only [P]
          have h3ba6_pos : 0 < 3 * b₁ + 6 - a := by omega
          positivity
        have h1 : (K * 10 ^ (2 * a)) * (H + C) ≤ (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (H₁ + C₁) := by
          calc (K * 10 ^ (2 * a)) * (H + C)
              = 10 ^ (2 * a) * (K * H + K * C) := by ring
            _ ≤ 10 ^ (2 * a) * (P * (b₁ + 1) * (b₁ + 2) * (H₁ + C₁)) :=
                Nat.mul_le_mul_left _ (by rw [mul_add]; exact Nat.add_le_add hH_step hC_step)
            _ = (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (H₁ + C₁) := by ring
        have h2 : (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (H₁ + C₁) <
            (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (Nat.factorial a * Nat.factorial b₁ * (3 * m₁).choose m₁) :=
          Nat.mul_lt_mul_of_pos_left ih hPpos
        have h3 : (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (Nat.factorial a * Nat.factorial b₁ * (3 * m₁).choose m₁) ≤
            (K * 10 ^ (2 * a)) * (Nat.factorial a * Nat.factorial b * (3 * m).choose m) := by
          calc (P * 10 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (Nat.factorial a * Nat.factorial b₁ * (3 * m₁).choose m₁)
              ≤ (K * 67 ^ (2 * a)) * (b₁ + 1) * (b₁ + 2) * (Nat.factorial a * Nat.factorial b₁ * (3 * m₁).choose m₁) :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hP_le))
            _ = K * (Nat.factorial a * ((b₁ + 1) * (b₁ + 2) * Nat.factorial b₁)) * (67 ^ (2 * a) * (3 * m₁).choose m₁) := by ring
            _ ≤ K * (Nat.factorial a * Nat.factorial b) * (10 ^ (2 * a) * (3 * m).choose m) := by
                rw [hfac_b]; exact Nat.mul_le_mul_left _ hClb
            _ = (K * 10 ^ (2 * a)) * (Nat.factorial a * Nat.factorial b * (3 * m).choose m) := by ring
        exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
      exact Nat.lt_of_mul_lt_mul_left hmul_tot

/-- **Unified `b ↦ b + 2` Combined Induction Theorem for `K_{a, b}` (odd `a ≥ 7`, odd `b ≥ b₀ ≥ a`)**. -/
theorem not_hasBalancedRainbowProperty_Kab_odd_of_base {a b₀ : ℕ}
    (ha : 7 ≤ a) (ha_odd : a % 2 = 1) (hb0 : a ≤ b₀) (_hb0_odd : b₀ % 2 = 1)
    (hbin67 : 132 * (a * b₀) + 74 ≤ 2 * (a * b₀) ^ 2)
    (hstep_ineq :
      (3 * b₀ + 6 - a) ^ (2 * a) * (a * a * 729) * (b₀ + 2) ^ 2 * 30 ^ (2 * a) ≤
      (3 * b₀ - a) ^ (2 * a) * 16 * b₀ ^ 2 * 67 ^ (2 * a))
    (hbase :
      let m₀ := a * b₀
      let T₀ := a ^ (b₀ - a) * (3 * b₀ - a + 1).descFactorial (b₀ - a)
      let H₀ := (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m₀) i) 1 * T₀ * 3 ^ m₀
      let C₀ := (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m₀) i) 1 * T₀ *
                (2 * m₀ + 1) * 3 ^ (m₀ - 1) * m₀
      H₀ + C₀ < Nat.factorial a * Nat.factorial b₀ * (3 * m₀).choose m₀) :
    ∀ b, b₀ ≤ b → b % 2 = 1 → ¬ HasBalancedRainbowProperty (graphKab a b) := by
  intro b hb hodd
  have hk_eq : b = b₀ + 2 * ((b - b₀) / 2) := by omega
  have hcomb := kab_odd_ind_of_base ha hb0 hbin67 hstep_ineq hbase ((b - b₀) / 2)
  rw [← hk_eq] at hcomb
  set m := a * b
  have hm_ge : 1 ≤ m := Nat.mul_pos (by omega) (by omega)
  have hr_ge : 1 ≤ 3 := by decide
  have hModd : (3 * m) % 2 = 1 := by
    have : (a * b) % 2 = 1 := by rw [Nat.mul_mod, ha_odd, hodd]
    omega
  have hE1 : (graphKab a b).edgeFinset.card = m := card_edges_graphKab a b
  have hE2 : (graphKabContract a b).edgeFinset.card = m - 1 :=
    card_edges_graphKabContract (by omega) (by omega)
  have hId1 : (IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKab a b)).card ≤
      (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1 *
      (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) := by
    have hdesc_le : ∀ (k n : ℕ), n.descFactorial k ≤ (n + 1).descFactorial k := by
      intro k; induction k with
      | zero => intro n; simp
      | succ k ih =>
        intro n; rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
        exact Nat.mul_le_mul (by omega) (ih n)
    have hraw := card_IdistFac_Kab_le (a := a) (b := b) (by omega) (by omega) hModd
    have h3m : kabHeadBnd a (3 * m) = kabHeadBnd a (3 * a * b) := by
      rw [show 3 * m = 3 * a * b by dsimp only [m]; ring]
    have hraw' : (IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKab a b)).card ≤
        (List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1 *
        (a ^ (b - a) * (3 * b - a).descFactorial (b - a)) := by
      rw [h3m]; exact hraw
    exact le_trans hraw'
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hdesc_le (b - a) (3 * b - a))))
  have hId2 : (IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKabContract a b)).card ≤
      (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1 *
      (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) := by
    have h3mC : kabCHeadBnd a (3 * m) = kabCHeadBnd a (3 * a * b) := by
      rw [show 3 * m = 3 * a * b by dsimp only [m]; ring]
    rw [h3mC]
    exact card_IdistFac_KabContract_le (a := a) (b := b) (by omega) (by omega) hModd
  rcases exists_aut_Kab a b with ⟨Aut1, hAut1_card, hAut1⟩
  rcases exists_aut_KabContract (a := a) (b := b) (by omega) (by omega) with ⟨Aut2, hAut2_card, hAut2⟩
  have hbound :
      ((IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKab a b)).card * m.choose m * 3 ^ m) *
        (Aut2.card * (3 * m).choose (m - 1)) +
      ((IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKabContract a b)).card * m.choose (m - 1) * 3 ^ (m - 1)) *
        (Aut1.card * (3 * m).choose m) <
      (Aut1.card * (3 * m).choose m) * (Aut2.card * (3 * m).choose (m - 1)) := by
    rw [hAut1_card, hAut2_card, Nat.choose_self,
        show m.choose (m - 1) = m by
          rw [← Nat.choose_symm (by omega : m - 1 ≤ m), show m - (m - 1) = 1 by omega, Nat.choose_one_right]]
    set C1 := (3 * m).choose m
    set C2 := (3 * m).choose (m - 1)
    set N1 := (IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKab a b)).card
    set N2 := (IdistFac (r := 3) (m := m) hm_ge hr_ge (graphKabContract a b)).card
    have hC2_rel : C2 * (2 * m + 1) = C1 * m := choose_3m_prev_eq hm_ge
    have hfac_a : Nat.factorial a = a * Nat.factorial (a - 1) := by
      cases ha' : a with | zero => omega | succ n => simp [Nat.factorial_succ]
    have hfac_b : Nat.factorial b = b * Nat.factorial (b - 1) := by
      cases hb' : b with | zero => omega | succ n => simp [Nat.factorial_succ]
    have hK_pos : 0 < Nat.factorial (a - 1) * Nat.factorial (b - 1) * C1 * m :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
        (Nat.choose_pos (by omega))) hm_ge
    have hmul :
        (N1 * 1 * 3 ^ m * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C2) +
         N2 * m * 3 ^ (m - 1) * (Nat.factorial a * Nat.factorial b * C1)) * (2 * m + 1) <
        ((Nat.factorial a * Nat.factorial b * C1) * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C2)) * (2 * m + 1) := by
      calc _ = N1 * 3 ^ m * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * (C2 * (2 * m + 1))) +
               N2 * (2 * m + 1) * 3 ^ (m - 1) * m * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C1 * m) := by
               rw [hfac_a, hfac_b]; dsimp [m]; ring
        _ = (N1 * 3 ^ m + N2 * (2 * m + 1) * 3 ^ (m - 1) * m) *
              (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C1 * m) := by rw [hC2_rel]; ring
        _ ≤ ((List.range (2 * a)).foldl (fun acc i => acc * kabHeadBnd a (3 * m) i) 1 *
                (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) * 3 ^ m +
             (List.range (2 * a - 1)).foldl (fun acc i => acc * kabCHeadBnd a (3 * m) i) 1 *
                (a ^ (b - a) * (3 * b - a + 1).descFactorial (b - a)) * (2 * m + 1) * 3 ^ (m - 1) * m) *
              (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C1 * m) :=
            Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_right _ hId1)
              (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hId2))))
        _ < (Nat.factorial a * Nat.factorial b * C1) * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * C1 * m) :=
            Nat.mul_lt_mul_of_pos_right hcomb hK_pos
        _ = (Nat.factorial a * Nat.factorial b * C1) * (Nat.factorial (a - 1) * Nat.factorial (b - 1) * (C1 * m)) := by ring
        _ = _ := by rw [← hC2_rel]; ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  rcases exists_rainbow_free_oneFac_two_of_bound hm_ge hr_ge hModd le_rfl (by omega)
    (graphKab a b) (graphKabContract a b) hE1 hE2 Aut1 hAut1 Aut2 hAut2 hbound with ⟨c₀, hno1, hno2⟩
  have hdis : ∀ {N : ℕ} (hN : N = a * b * 3 + 1) (c : BalancedColoring N (a * b) 3),
      ¬ HasRainbow c (graphKab a b) → ¬ HasRainbow c (graphKabContract a b) →
      ¬ HasBalancedRainbowProperty (graphKab a b) := by
    intro N hN c h1 h2; subst hN
    exact not_hasBalancedRainbowProperty_of_Kab_base (a := a) (b := b) (t := 3)
      (by omega) (by omega) (by decide) c h1 h2
  exact hdis (by dsimp only [m]; ring) c₀ hno1 hno2

/-! ### Section 6: Concrete Odd Bipartite Families (`K_{7,b}`, `K_{9,b}`, `K_{11,b}`) -/

private lemma blk_100_110 :
    1872 * 10 ^ 8 * (3 * 100).choose 100 ≤ 1000 * (3 * 110).choose 110 :=
  choose_3m_block_lb 100 110 1872 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])

private lemma blk_110_120 :
    1880 * 10 ^ 8 * (3 * 110).choose 110 ≤ 1000 * (3 * 120).choose 120 :=
  choose_3m_block_lb 110 120 1880 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])

private lemma blk_120_130 :
    1886 * 10 ^ 8 * (3 * 120).choose 120 ≤ 1000 * (3 * 130).choose 130 :=
  choose_3m_block_lb 120 130 1886 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])

private lemma blk_130_140 :
    1892 * 10 ^ 8 * (3 * 130).choose 130 ≤ 1000 * (3 * 140).choose 140 :=
  choose_3m_block_lb 130 140 1892 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])

private lemma blk_10_130 :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015 ≤
    (3 * 130).choose 130 := by
  set c100 := (3 * 100).choose 100
  set c110 := (3 * 110).choose 110
  set c120 := (3 * 120).choose 120
  set c130 := (3 * 130).choose 130
  have hb0 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * 1 ≤ 1 * c100 := by
    rw [mul_one, one_mul]; exact blk_10_100
  have hc1 := chain2_mul_le hb0 blk_100_110
  have hc2 := chain2_mul_le blk_110_120 blk_120_130
  have hc := chain2_mul_le hc1 hc2
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) * 10 ^ 9 ≤
      c130 * 10 ^ 9 := by
    calc _ = (((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862) * 10 ^ 45 * 30045015) * (1872 * 10 ^ 8) *
              (1880 * 10 ^ 8 * (1886 * 10 ^ 8))) * 1 := by rw [mul_one]; ring
      _ ≤ (1 * 1000 * (1000 * 1000)) * c130 := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hc
      _ = c130 * 10 ^ 9 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 9)

private lemma K9_C405_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1375) * 10 ^ 61 * 30045015 ≤
    (3 * 135).choose 135 := by
  set c130 := (3 * 130).choose 130
  set c135 := (3 * 135).choose 135
  have hb130 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) * 1 ≤ 1 * c130 := by
    rw [mul_one, one_mul]; exact blk_10_130
  have b13 : 1375 * 10 ^ 4 * c130 ≤ 1000 * c135 :=
    choose_3m_block_lb 130 135 1375 4 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain2_mul_le hb130 b13
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1375) * 10 ^ 61 * 30045015) * 10 ^ 3 ≤
      c135 * 10 ^ 3 := by
    calc _ = (((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) *
              (1375 * 10 ^ 4)) * 1 := by rw [mul_one]; exact (fun t : ℕ => by ring) 10
      _ ≤ (1 * 1000) * c135 := hc
      _ = c135 * 10 ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 3)

private lemma K11_C429_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 3043) * 10 ^ 64 * 30045015 ≤
    (3 * 143).choose 143 := by
  set c130 := (3 * 130).choose 130
  set c140 := (3 * 140).choose 140
  set c143 := (3 * 143).choose 143
  have hb130 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) * 1 ≤ 1 * c130 := by
    rw [mul_one, one_mul]; exact blk_10_130
  have b14 : 3043 * 10 ^ 2 * c140 ≤ 1000 * c143 :=
    choose_3m_block_lb 140 143 3043 2 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc := chain3_mul_le hb130 blk_130_140 b14
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 3043) * 10 ^ 64 * 30045015) * 10 ^ 6 ≤
      c143 * 10 ^ 6 := by
    calc _ = (((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) *
              (1892 * 10 ^ 8) * (3043 * 10 ^ 2)) * 1 := by rw [mul_one]; exact (fun t : ℕ => by ring) 10
      _ ≤ (1 * 1000 * 1000) * c143 := hc
      _ = c143 * 10 ^ 6 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 6)

private lemma K7_C483_lb :
    (1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 1897 * 1901 * 6729) * 10 ^ 72 * 30045015 ≤
    (3 * 161).choose 161 := by
  set c130 := (3 * 130).choose 130
  set c140 := (3 * 140).choose 140
  set c150 := (3 * 150).choose 150
  set c160 := (3 * 160).choose 160
  set c161 := (3 * 161).choose 161
  have hb130 : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) * 1 ≤ 1 * c130 := by
    rw [mul_one, one_mul]; exact blk_10_130
  have b14 : 1897 * 10 ^ 8 * c140 ≤ 1000 * c150 :=
    choose_3m_block_lb 140 150 1897 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b15 : 1901 * 10 ^ 8 * c150 ≤ 1000 * c160 :=
    choose_3m_block_lb 150 160 1901 8 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have b16 : 6729 * 10 ^ 0 * c160 ≤ 1000 * c161 :=
    choose_3m_block_lb 160 161 6729 0 (by decide) (by norm_num [Finset.prod_Ico_eq_prod_range, Finset.prod_range_succ])
  have hc1 := chain2_mul_le hb130 blk_130_140
  have hc2 := chain3_mul_le b14 b15 b16
  have hc := chain2_mul_le hc1 hc2
  have hmul : ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 1897 * 1901 * 6729) * 10 ^ 72 * 30045015) * 10 ^ 12 ≤
      c161 * 10 ^ 12 := by
    calc _ = ((((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886) * 10 ^ 60 * 30045015) *
              (1892 * 10 ^ 8)) * (1897 * 10 ^ 8 * (1901 * 10 ^ 8) * (6729 * 10 ^ 0))) * 1 := by rw [mul_one]; exact (fun t : ℕ => by ring) 10
      _ ≤ ((1 * 1000) * (1000 * 1000 * 1000)) * c161 := hc
      _ = c161 * 10 ^ 12 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos (by decide : 0 < 10) 12)

/-- **Infinite Odd Family 1: `K_{7, b}` for ALL odd `b ≥ 23`** (base `N = 484`). -/
theorem not_hasBalancedRainbowProperty_K7b_odd (b : ℕ) (hb : 23 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 7 b) :=
  not_hasBalancedRainbowProperty_Kab_odd_of_base (a := 7) (b₀ := 23)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      have hnum :
          (List.range 14).foldl (fun acc i => acc * kabHeadBnd 7 (3 * 161) i) 1 *
            (7 ^ 16 * (3 * 23 - 7 + 1).descFactorial 16) * 3 ^ 161 +
          (List.range 13).foldl (fun acc i => acc * kabCHeadBnd 7 (3 * 161) i) 1 *
            (7 ^ 16 * (3 * 23 - 7 + 1).descFactorial 16) * (2 * 161 + 1) * 3 ^ 160 * 161 <
          Nat.factorial 7 * Nat.factorial 23 *
            ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 1897 * 1901 * 6729) * 10 ^ 72 * 30045015) := by
        norm_num [kabHeadBnd, kabCHeadBnd, List.range_succ, Nat.factorial, Nat.descFactorial_succ]
      exact lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K7_C483_lb))
    b hb hodd

/-- **Infinite Odd Family 2: `K_{9, b}` for ALL odd `b ≥ 15`** (base `N = 406`). -/
theorem not_hasBalancedRainbowProperty_K9b_odd (b : ℕ) (hb : 15 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 9 b) :=
  not_hasBalancedRainbowProperty_Kab_odd_of_base (a := 9) (b₀ := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by
      have hnum :
          (List.range 18).foldl (fun acc i => acc * kabHeadBnd 9 (3 * 135) i) 1 *
            (9 ^ 6 * (3 * 15 - 9 + 1).descFactorial 6) * 3 ^ 135 +
          (List.range 17).foldl (fun acc i => acc * kabCHeadBnd 9 (3 * 135) i) 1 *
            (9 ^ 6 * (3 * 15 - 9 + 1).descFactorial 6) * (2 * 135 + 1) * 3 ^ 134 * 135 <
          Nat.factorial 9 * Nat.factorial 15 *
            ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1375) * 10 ^ 61 * 30045015) := by
        norm_num [kabHeadBnd, kabCHeadBnd, List.range_succ, Nat.factorial, Nat.descFactorial_succ]
      exact lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K9_C405_lb))
    b hb hodd

/-- **Infinite Odd Family 3: `K_{11, b}` for ALL odd `b ≥ 11`** (base `N = 430` for `b ≥ 13`, `b = 11` from `DegeneracyTransition`). -/
theorem not_hasBalancedRainbowProperty_K11b_odd (b : ℕ) (hb : 11 ≤ b) (hodd : b % 2 = 1) :
    ¬ HasBalancedRainbowProperty (graphKab 11 b) := by
  by_cases h11 : b = 11
  · subst h11; exact DegeneracyTransition.not_hasBalancedRainbowProperty_K11_11
  · have hb13 : 13 ≤ b := by omega
    exact not_hasBalancedRainbowProperty_Kab_odd_of_base (a := 11) (b₀ := 13)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by
        have hnum :
            (List.range 22).foldl (fun acc i => acc * kabHeadBnd 11 (3 * 143) i) 1 *
              (11 ^ 2 * (3 * 13 - 11 + 1).descFactorial 2) * 3 ^ 143 +
            (List.range 21).foldl (fun acc i => acc * kabCHeadBnd 11 (3 * 143) i) 1 *
              (11 ^ 2 * (3 * 13 - 11 + 1).descFactorial 2) * (2 * 143 + 1) * 3 ^ 142 * 143 <
            Nat.factorial 11 * Nat.factorial 13 *
              ((1395 * 1605 * 1701 * 1757 * 1793 * 1818 * 1837 * 1851 * 1862 * 1872 * 1880 * 1886 * 1892 * 3043) * 10 ^ 64 * 30045015) := by
          norm_num [kabHeadBnd, kabCHeadBnd, List.range_succ, Nat.factorial, Nat.descFactorial_succ]
        exact lt_of_lt_of_le hnum (Nat.mul_le_mul_left _ K11_C429_lb))
      b hb13 hodd

/-! ### Section 7: Google DeepMind `FormalConjectures` `TopEdgeLabeling` Bridges -/

theorem fc_not_hasBalancedRainbowProperty_K4_7_7 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 4 7 7) := fun h =>
  not_hasBalancedRainbowProperty_K4_7_7
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 4 7 7)
      (by rw [card_edges_graphTripartite]; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K5_6_7 :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphTripartite 5 6 7) := fun h =>
  not_hasBalancedRainbowProperty_K5_6_7
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphTripartite 5 6 7)
      (by rw [card_edges_graphTripartite]; decide)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K7b_odd (b : ℕ) (hb : 23 ≤ b) (hodd : b % 2 = 1) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphKab 7 b) := fun h =>
  not_hasBalancedRainbowProperty_K7b_odd b hb hodd
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphKab 7 b)
      (by rw [card_edges_graphKab]; omega)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K9b_odd (b : ℕ) (hb : 15 ≤ b) (hodd : b % 2 = 1) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphKab 9 b) := fun h =>
  not_hasBalancedRainbowProperty_K9b_odd b hb hodd
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphKab 9 b)
      (by rw [card_edges_graphKab]; omega)).mpr h)

theorem fc_not_hasBalancedRainbowProperty_K11b_odd (b : ℕ) (hb : 11 ≤ b) (hodd : b % 2 = 1) :
    ¬ Erdos811.EndToEnd.FCHasRainbowProperty (graphKab 11 b) := fun h =>
  not_hasBalancedRainbowProperty_K11b_odd b hb hodd
    ((Erdos811.EndToEnd.hasBalancedRainbowProperty_iff_fc (graphKab 11 b)
      (by rw [card_edges_graphKab]; omega)).mpr h)

end Erdos811.PolygonExtensions
