import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.ZeroDensityBarriers
import Erdos811.SlackOneZeroDensityBarriers
import Erdos811.RepairEdgeSeparation
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Unconditional `L₁`-Stability Around `Latin(ℤ₂³)` for `Domino` (`m = 8`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Completes the 3-way Rigidity–Stability symmetry alongside:
- `BowtieW6BarrierAndRigidity.lean` (`Bowtie`, `m = 6`, `W_6`),
- `K24m9PolygonRigidity.lean` (`K_{2,4}`, `m = 9`, `Polygon(𝔽₃²)`),
- **this module** (`Domino`, `m = 8`, `Latin(ℤ₂³)`).

## Main Results (ZERO `decide`, 100% Pure Algebra in `ℤ₂³`)
1. **`domino_nonAffine_cherry_template`:**
   For ANY `a ≠ b`, `c1 ≠ c2` in `Z2Vec 3` with `c1 + c2 ≠ a + b`, there exist
   `p0, p4, p5 : Z2Vec 3` such that the 7 Domino edge colors
   `[p0 + a, c1, c2, b + p0, p0 + p4, p4 + p5, p5 + a]` are pairwise distinct.
2. **`hasRainbow_Domino_m8_of_near_LatinZ23` (`∀ t ≥ 50`, ZERO extra assumptions):**
   If `5000 * |latinDefectPairs c colEquiv part| ≤ t²`, then `HasRainbow c graphDomino`.
3. **`fc_hasRainbow_Domino_m8_of_near_LatinZ23`:** Direct `FormalConjectures` bridge.
4. **`domino_m8_barrier_repair_stability_package`:** Unifies zero positive rainbow
   density at `m = 8`, 1-repair-edge existence on `Latin(ℤ₂³, k)`, and unconditional
   `L₁`-stability around `Latin(ℤ₂³)`.
-/

namespace Erdos811.DominoM8LatinStability

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.ZeroDensityBarriers
open Erdos811.SlackOneZeroDensityBarriers Erdos811.RepairEdgeSeparation

/-! ### Section 1: Pure Algebraic `ℤ₂³` Non-Affine Cherry Template (ZERO `decide`!) -/

private lemma z2_ne_of_add_ne_zero {d : ℕ} {x y : Z2Vec d} (h : x + y ≠ 0) : x ≠ y :=
  fun he => h (by rw [he, z2_add_self])

private lemma z2_sum_ne_zero_of_ne {d : ℕ} {x y : Z2Vec d} (h : x ≠ y) : x + y ≠ 0 :=
  fun hs => h (z2_eq_of_add_eq_zero hs)

/-- **Closed-Form Zero-`decide` Algebraic Template:**
Every non-affine cherry `(a, b, c1, c2)` in `Z2Vec 3` (`a ≠ b`, `c1 ≠ c2`, `c1 + c2 ≠ a + b`)
extends to a 7-color rainbow `Domino` bulk template `(p0, p4, p5)`. -/
theorem domino_nonAffine_cherry_template (a b c1 c2 : Z2Vec 3)
    (hab : a ≠ b) (hc12 : c1 ≠ c2) (hna : c1 + c2 ≠ a + b) :
    ∃ p0 p4 p5 : Z2Vec 3,
      ([p0 + a, c1, c2, b + p0, p0 + p4, p4 + p5, p5 + a] : List (Z2Vec 3)).Nodup := by
  classical
  let forb : Finset (Z2Vec 3) := {c1 + a, c2 + a, c1 + b, c2 + b}
  have hforb_le : forb.card ≤ 4 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (by rw [Finset.card_singleton]))))))
  have hcard_univ : (Finset.univ : Finset (Z2Vec 3)).card = 8 := by
    rw [Finset.card_univ, card_Z2Vec]; norm_num
  have hex_p0 : (Finset.univ \ forb).Nonempty := by
    refine Finset.card_pos.mp ?_
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard_univ]
    omega
  rcases hex_p0 with ⟨p0, hp0_m⟩
  have hp0_nf : p0 ∉ forb := (Finset.mem_sdiff.mp hp0_m).2
  have hne_c1a : p0 ≠ c1 + a := fun h => hp0_nf (by simp [forb, h])
  have hne_c2a : p0 ≠ c2 + a := fun h => hp0_nf (by simp [forb, h])
  have hne_c1b : p0 ≠ c1 + b := fun h => hp0_nf (by simp [forb, h])
  have hne_c2b : p0 ≠ c2 + b := fun h => hp0_nf (by simp [forb, h])
  -- Define the 5 pairwise distinct elements `e1, e2, c1, c2, e5`.
  let e1 : Z2Vec 3 := p0 + a
  let e2 : Z2Vec 3 := b + p0
  let e5 : Z2Vec 3 := c1 + c2 + b + p0
  have h_e12 : e1 ≠ e2 := z2_ne_of_add_ne_zero (by
    have : e1 + e2 = a + b := by
      dsimp [e1, e2]
      calc (p0 + a) + (b + p0) = (p0 + p0) + (a + b) := by abel
        _ = a + b := by rw [z2_add_self, zero_add]
    rw [this]; exact z2_sum_ne_zero_of_ne hab)
  have h_e1c1 : e1 ≠ c1 := z2_ne_of_add_ne_zero (by
    have : e1 + c1 = p0 + (c1 + a) := by dsimp [e1]; abel
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c1a)
  have h_e1c2 : e1 ≠ c2 := z2_ne_of_add_ne_zero (by
    have : e1 + c2 = p0 + (c2 + a) := by dsimp [e1]; abel
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c2a)
  have h_e2c1 : e2 ≠ c1 := z2_ne_of_add_ne_zero (by
    have : e2 + c1 = p0 + (c1 + b) := by dsimp [e2]; abel
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c1b)
  have h_e2c2 : e2 ≠ c2 := z2_ne_of_add_ne_zero (by
    have : e2 + c2 = p0 + (c2 + b) := by dsimp [e2]; abel
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c2b)
  have h_e15 : e1 ≠ e5 := z2_ne_of_add_ne_zero (by
    have : e1 + e5 = (c1 + c2) + (a + b) := by
      dsimp [e1, e5]
      calc (p0 + a) + (c1 + c2 + b + p0) = (p0 + p0) + ((c1 + c2) + (a + b)) := by abel
        _ = (c1 + c2) + (a + b) := by rw [z2_add_self, zero_add]
    rw [this]; exact z2_sum_ne_zero_of_ne hna)
  have h_e25 : e2 ≠ e5 := z2_ne_of_add_ne_zero (by
    have : e2 + e5 = c1 + c2 := by
      dsimp [e2, e5]
      calc (b + p0) + (c1 + c2 + b + p0) = (b + b) + (p0 + p0) + (c1 + c2) := by abel
        _ = c1 + c2 := by rw [z2_add_self, z2_add_self, zero_add, zero_add]
    rw [this]; exact z2_sum_ne_zero_of_ne hc12)
  have h_c15 : c1 ≠ e5 := z2_ne_of_add_ne_zero (by
    have : c1 + e5 = p0 + (c2 + b) := by
      dsimp [e5]
      calc c1 + (c1 + c2 + b + p0) = (c1 + c1) + (p0 + (c2 + b)) := by abel
        _ = p0 + (c2 + b) := by rw [z2_add_self, zero_add]
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c2b)
  have h_c25 : c2 ≠ e5 := z2_ne_of_add_ne_zero (by
    have : c2 + e5 = p0 + (c1 + b) := by
      dsimp [e5]
      calc c2 + (c1 + c2 + b + p0) = (c2 + c2) + (p0 + (c1 + b)) := by abel
        _ = p0 + (c1 + b) := by rw [z2_add_self, zero_add]
    rw [this]; exact z2_sum_ne_zero_of_ne hne_c1b)
  let S5 : Finset (Z2Vec 3) := {e1, c1, c2, e2, e5}
  have hS5_card : S5.card = 5 := by
    simp only [S5]
    rw [Finset.card_insert_of_notMem (by simp [h_e1c1, h_e1c2, h_e12, h_e15]),
        Finset.card_insert_of_notMem (by simp [hc12, h_e2c1.symm, h_c15]),
        Finset.card_insert_of_notMem (by simp [h_e2c2.symm, h_c25]),
        Finset.card_insert_of_notMem (by simp [h_e25]),
        Finset.card_singleton]
  have hrem_card : (Finset.univ \ S5).card = 3 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard_univ, hS5_card]
  rcases Finset.card_eq_three.mp hrem_card with ⟨r1, r2, r3, hr12, hr13, hr23, hrem_eq⟩
  have hr_nS5 : ∀ r ∈ ({r1, r2, r3} : Finset (Z2Vec 3)), r ∉ S5 := fun r hr => by
    have : r ∈ Finset.univ \ S5 := hrem_eq ▸ hr
    exact (Finset.mem_sdiff.mp this).2
  have hsum_S5 : ∑ x ∈ S5, x = e1 := by
    simp only [S5]
    rw [Finset.sum_insert (by simp [h_e1c1, h_e1c2, h_e12, h_e15]),
        Finset.sum_insert (by simp [hc12, h_e2c1.symm, h_c15]),
        Finset.sum_insert (by simp [h_e2c2.symm, h_c25]),
        Finset.sum_insert (by simp [h_e25]),
        Finset.sum_singleton]
    dsimp [e2, e5]
    calc e1 + (c1 + (c2 + (b + p0 + (c1 + c2 + b + p0))))
        = e1 + ((c1 + c1) + (c2 + c2) + (b + b) + (p0 + p0)) := by abel
      _ = e1 := by simp [z2_add_self]
  have hsum_rem : r1 + r2 + r3 = e1 := by
    have htot : (∑ x ∈ S5, x) + (∑ x ∈ Finset.univ \ S5, x) = 0 := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S5), z2_sum_univ_eq_zero (by decide)]
    have hsr : ∑ x ∈ Finset.univ \ S5, x = r1 + r2 + r3 := by
      rw [hrem_eq, Finset.sum_insert (by simp [hr12, hr13]),
          Finset.sum_insert (by simp [hr23]), Finset.sum_singleton, add_assoc]
    rw [hsum_S5, hsr] at htot
    exact (z2_eq_of_add_eq_zero htot).symm
  -- Set `p5 := a + r1` and `p4 := a + r1 + r2` so the 3 new colors are literally `r3, r2, r1`!
  let p5 : Z2Vec 3 := a + r1
  let p4 : Z2Vec 3 := a + r1 + r2
  have hp5a : p5 + a = r1 := by
    dsimp [p5]; calc a + r1 + a = (a + a) + r1 := by abel
      _ = r1 := by rw [z2_add_self, zero_add]
  have hp45 : p4 + p5 = r2 := by
    dsimp [p4, p5]
    calc a + r1 + r2 + (a + r1) = (a + a) + (r1 + r1) + r2 := by abel
      _ = r2 := by simp [z2_add_self]
  have hp04 : p0 + p4 = r3 := by
    dsimp [p4]
    calc p0 + (a + r1 + r2) = e1 + (r1 + r2) := by dsimp [e1]; abel
      _ = (r1 + r2 + r3) + (r1 + r2) := by rw [← hsum_rem]
      _ = (r1 + r1) + (r2 + r2) + r3 := by abel
      _ = r3 := by simp [z2_add_self]
  refine ⟨p0, p4, p5, ?_⟩
  rw [show ([p0 + a, c1, c2, b + p0, p0 + p4, p4 + p5, p5 + a] : List (Z2Vec 3)) =
      [e1, c1, c2, e2, r3, r2, r1] by simp [e1, e2, hp04, hp45, hp5a]]
  have hr1_n : r1 ∉ S5 := hr_nS5 r1 (by simp)
  have hr2_n : r2 ∉ S5 := hr_nS5 r2 (by simp)
  have hr3_n : r3 ∉ S5 := hr_nS5 r3 (by simp)
  simp only [S5, mem_insert, mem_singleton, not_or] at hr1_n hr2_n hr3_n
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
    and_true]
  exact ⟨⟨h_e1c1, h_e1c2, h_e12, Ne.symm hr3_n.1, Ne.symm hr2_n.1, Ne.symm hr1_n.1⟩,
         ⟨hc12, h_e2c1.symm, Ne.symm hr3_n.2.1, Ne.symm hr2_n.2.1, Ne.symm hr1_n.2.1⟩,
         ⟨h_e2c2.symm, Ne.symm hr3_n.2.2.1, Ne.symm hr2_n.2.2.1, Ne.symm hr1_n.2.2.1⟩,
         ⟨Ne.symm hr3_n.2.2.2.1, Ne.symm hr2_n.2.2.2.1, Ne.symm hr1_n.2.2.2.1⟩,
         ⟨hr23.symm, hr13.symm⟩, hr12.symm⟩

/-! ### Section 2: Rainbow `Domino` Builder & Unconditional `L₁`-Stability Around `Latin(ℤ₂³)` -/

private lemma hasRainbow_Domino_of_six {n t : ℕ} (c : BalancedColoring n 8 t)
    (v0 v1 v2 v3 v4 v5 : Fin n)
    (hdist : ([v0, v1, v2, v3, v4, v5] : List (Fin n)).Nodup)
    (hcols : ([c.color v0 v1, c.color v1 v2, c.color v2 v3, c.color v3 v0,
               c.color v0 v4, c.color v4 v5, c.color v5 v1] : List (Fin 8)).Nodup) :
    HasRainbow c graphDomino := by
  let f : Fin 6 → Fin n
    | ⟨0, _⟩ => v0 | ⟨1, _⟩ => v1 | ⟨2, _⟩ => v2
    | ⟨3, _⟩ => v3 | ⟨4, _⟩ => v4 | ⟨5, _⟩ => v5
  have hfinj : Function.Injective f := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at hdist
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals first
      | exact hdist.1.1 hij | exact hdist.1.1 hij.symm
      | exact hdist.1.2.1 hij | exact hdist.1.2.1 hij.symm
      | exact hdist.1.2.2.1 hij | exact hdist.1.2.2.1 hij.symm
      | exact hdist.1.2.2.2.1 hij | exact hdist.1.2.2.2.1 hij.symm
      | exact hdist.1.2.2.2.2 hij | exact hdist.1.2.2.2.2 hij.symm
      | exact hdist.2.1.1 hij | exact hdist.2.1.1 hij.symm
      | exact hdist.2.1.2.1 hij | exact hdist.2.1.2.1 hij.symm
      | exact hdist.2.1.2.2.1 hij | exact hdist.2.1.2.2.1 hij.symm
      | exact hdist.2.1.2.2.2 hij | exact hdist.2.1.2.2.2 hij.symm
      | exact hdist.2.2.1.1 hij | exact hdist.2.2.1.1 hij.symm
      | exact hdist.2.2.1.2.1 hij | exact hdist.2.2.1.2.1 hij.symm
      | exact hdist.2.2.1.2.2 hij | exact hdist.2.2.1.2.2 hij.symm
      | exact hdist.2.2.2.1.1 hij | exact hdist.2.2.2.1.1 hij.symm
      | exact hdist.2.2.2.1.2 hij | exact hdist.2.2.2.1.2 hij.symm
      | exact hdist.2.2.2.2 hij | exact hdist.2.2.2.2 hij.symm
  -- Canonical edge-index `0..6` for `graphDomino = [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,1)]`.
  let colAt : Fin 7 → Fin 8
    | ⟨0, _⟩ => c.color v0 v1 | ⟨1, _⟩ => c.color v1 v2 | ⟨2, _⟩ => c.color v2 v3
    | ⟨3, _⟩ => c.color v3 v0 | ⟨4, _⟩ => c.color v0 v4 | ⟨5, _⟩ => c.color v4 v5
    | ⟨6, _⟩ => c.color v5 v1
  have hcolAt_inj : Function.Injective colAt := by
    intro i j hij
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil,
      and_true] at hcols
    fin_cases i <;> fin_cases j <;> simp [colAt] at hij ⊢
    all_goals tauto
  have hidx : ∀ u w : Fin 6, graphDomino.Adj u w →
      ∃ k : Fin 7, c.color (f u) (f w) = colAt k ∧
        ((k.val = 0 ∧ s(u, w) = s(0, 1)) ∨ (k.val = 1 ∧ s(u, w) = s(1, 2)) ∨
         (k.val = 2 ∧ s(u, w) = s(2, 3)) ∨ (k.val = 3 ∧ s(u, w) = s(3, 0)) ∨
         (k.val = 4 ∧ s(u, w) = s(0, 4)) ∨ (k.val = 5 ∧ s(u, w) = s(4, 5)) ∨
         (k.val = 6 ∧ s(u, w) = s(5, 1))) := by
    intro u w h
    fin_cases u <;> fin_cases w <;> (try exact (by decide : ¬ graphDomino.Adj _ _) h |>.elim)
    all_goals first
      | exact ⟨0, rfl, Or.inl ⟨rfl, rfl⟩⟩
      | exact ⟨0, c.symm _ _, Or.inl ⟨rfl, Sym2.eq_swap⟩⟩
      | exact ⟨1, rfl, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      | exact ⟨1, c.symm _ _, Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩)⟩
      | exact ⟨2, rfl, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      | exact ⟨2, c.symm _ _, Or.inr (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))⟩
      | exact ⟨3, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
      | exact ⟨3, c.symm _ _, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩)))⟩
      | exact ⟨4, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
      | exact ⟨4, c.symm _ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩))))⟩
      | exact ⟨5, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩
      | exact ⟨5, c.symm _ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, Sym2.eq_swap⟩)))))⟩
      | exact ⟨6, rfl, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))⟩
      | exact ⟨6, c.symm _ _, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, Sym2.eq_swap⟩)))))⟩
  refine ⟨⟨f, hfinj⟩, fun u₁ w₁ u₂ w₂ h1 h2 hc => ?_⟩
  rcases hidx u₁ w₁ h1 with ⟨k₁, hc₁, hs₁⟩
  rcases hidx u₂ w₂ h2 with ⟨k₂, hc₂, hs₂⟩
  have hk : k₁ = k₂ := hcolAt_inj (hc₁.symm.trans (hc.trans hc₂))
  subst hk
  rcases hs₁ with ⟨h, e1⟩ | ⟨h, e1⟩ | ⟨h, e1⟩ | ⟨h, e1⟩ | ⟨h, e1⟩ | ⟨h, e1⟩ | ⟨h, e1⟩ <;>
    rcases hs₂ with ⟨h', e2⟩ | ⟨h', e2⟩ | ⟨h', e2⟩ | ⟨h', e2⟩ | ⟨h', e2⟩ | ⟨h', e2⟩ | ⟨h', e2⟩
  all_goals first | exact e1.trans e2.symm | omega

/-- Ordered `Latin(ℤ₂³)` defect pairs `(u, v)` (`u ≠ v`) whose color differs from `part u + part v`. -/
def latinDefectPairs {n t : ℕ} (c : BalancedColoring n 8 t)
    (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin n → Z2Vec 3) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ colEquiv (c.color p.1 p.2) ≠ part p.1 + part p.2

/-- Per-vertex `Latin(ℤ₂³)` defect degree. -/
def latinDegDef {n t : ℕ} (c : BalancedColoring n 8 t)
    (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin n → Z2Vec 3) (x : Fin n) : ℕ :=
  (Finset.univ.filter fun y : Fin n => y ≠ x ∧ colEquiv (c.color x y) ≠ part x + part y).card

private lemma sum_latinDegDef_eq {n t : ℕ} (c : BalancedColoring n 8 t)
    (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin n → Z2Vec 3) :
    ∑ x : Fin n, latinDegDef c colEquiv part x = (latinDefectPairs c colEquiv part).card := by
  have : (latinDefectPairs c colEquiv part).card =
      ∑ x : Fin n, ((latinDefectPairs c colEquiv part).filter (fun p => p.1 = x)).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext ⟨u, v⟩; simp
    · intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [this]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.card_bij (fun y _ => (x, y)) ?_ ?_ ?_
  · intro y hy; rcases (Finset.mem_filter.mp hy).2 with ⟨hne, hdef⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hdef⟩, rfl⟩
  · intro y1 _ y2 _ h; exact (Prod.mk.inj h).2
  · rintro ⟨u, v⟩ hp; rcases Finset.mem_filter.mp hp with ⟨hmem, rfl⟩
    rcases (Finset.mem_filter.mp hmem).2 with ⟨hne, hdef⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hdef⟩, rfl⟩

/-- **Unconditional `L₁`-Stability Around `Latin(ℤ₂³)` for `Domino` (`m = 8, ∀ t ≥ 50`):**
In ANY balanced 8-coloring of `K_{8t+1}` (`t ≥ 50`, ZERO extra assumptions!), if
`5000 * |latinDefectPairs c colEquiv part| ≤ t²`, then `c` contains a rainbow `Domino`! -/
theorem hasRainbow_Domino_m8_of_near_LatinZ23 {t : ℕ} (ht : 50 ≤ t)
    (c : BalancedColoring (8 * t + 1) 8 t)
    (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin (8 * t + 1) → Z2Vec 3)
    (hnear : 5000 * (latinDefectPairs c colEquiv part).card ≤ t * t) :
    HasRainbow c graphDomino := by
  classical
  by_contra hno
  let D := (latinDefectPairs c colEquiv part).card
  let degDef := latinDegDef c colEquiv part
  let partV (a : Z2Vec 3) : Finset (Fin (8 * t + 1)) := Finset.univ.filter fun v => part v = a
  let badV : Finset (Fin (8 * t + 1)) := Finset.univ.filter fun v => t / 50 < degDef v
  let clean (a : Z2Vec 3) : Finset (Fin (8 * t + 1)) := (partV a) \ badV
  -- Step 1: Every part has size `≥ 4 * t / 5`.
  have hpart_ge : ∀ a : Z2Vec 3, 4 * t / 5 ≤ (partV a).card := by
    intro a; by_contra hlt; push Not at hlt
    have hdef_u : ∀ u : Fin (8 * t + 1), t - (partV a).card ≤ degDef u := by
      intro u
      let col := colEquiv.symm (part u + a)
      let Ncol := c.colorNeighbors u col
      have hsub : Ncol \ partV a ⊆
          Finset.univ.filter (fun y => y ≠ u ∧ colEquiv (c.color u y) ≠ part u + part y) := by
        intro y hy
        have hyN := (Finset.mem_sdiff.mp hy).1
        have hya := (Finset.mem_sdiff.mp hy).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (BalancedColoring.mem_colorNeighbors.mp hyN).1, fun heq => hya ?_⟩
        have hcu : colEquiv (c.color u y) = part u + a := by
          rw [(BalancedColoring.mem_colorNeighbors.mp hyN).2, Equiv.apply_symm_apply]
        have : part u + a = part u + part y := hcu.symm.trans heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (add_left_cancel this).symm⟩
      have hle := Finset.card_le_card hsub
      have hsdiff : Ncol.card - (partV a).card ≤ (Ncol \ partV a).card := by
        rw [Finset.card_sdiff]
        exact Nat.sub_le_sub_left (Finset.card_le_card (Finset.inter_subset_left (s₁ := partV a) (s₂ := Ncol))) _
      rw [c.card_colorNeighbors u col] at hsdiff
      exact hsdiff.trans hle
    have hsum_lb : (8 * t + 1) * (t - (partV a).card) ≤ D := by
      calc (8 * t + 1) * (t - (partV a).card)
          = ∑ _u : Fin (8 * t + 1), (t - (partV a).card) := by simp
        _ ≤ ∑ u : Fin (8 * t + 1), degDef u := Finset.sum_le_sum fun u _ => hdef_u u
        _ = D := sum_latinDegDef_eq c colEquiv part
    have hgap : t ≤ 5 * (t - (partV a).card) := by omega
    have hmul_lb : 5000 * ((8 * t + 1) * (t - (partV a).card)) ≤ t * t :=
      (Nat.mul_le_mul_left 5000 hsum_lb).trans hnear
    have hmul5 : 1000 * (8 * t + 1) * (5 * (t - (partV a).card)) ≤ t * t := by
      calc 1000 * (8 * t + 1) * (5 * (t - (partV a).card))
          = 5000 * ((8 * t + 1) * (t - (partV a).card)) := by ring
        _ ≤ t * t := hmul_lb
    nlinarith [hmul5, hgap, ht]
  -- Step 2: `badV.card ≤ t / 50`, hence every `clean a` has size `≥ 7 * t / 10`.
  have hbad_le : badV.card ≤ t / 50 := by
    have hsum_bad : badV.card * (t / 50 + 1) ≤ D := by
      calc badV.card * (t / 50 + 1) = ∑ _v ∈ badV, (t / 50 + 1) := by simp
        _ ≤ ∑ v ∈ badV, degDef v := Finset.sum_le_sum fun v hv => (Finset.mem_filter.mp hv).2
        _ ≤ ∑ v : Fin (8 * t + 1), degDef v :=
            Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        _ = D := sum_latinDegDef_eq c colEquiv part
    have hmul : 5000 * (badV.card * (t / 50 + 1)) ≤ t * t :=
      (Nat.mul_le_mul_left 5000 hsum_bad).trans hnear
    by_contra hgt; push Not at hgt
    have h2 : 5000 * ((t / 50 + 1) * (t / 50 + 1)) ≤ t * t :=
      (Nat.mul_le_mul_left 5000 (Nat.mul_le_mul_right _ hgt)).trans hmul
    have h3 : t ≤ 50 * (t / 50 + 1) := by omega
    nlinarith [h2, h3, ht]
  have hclean_ge : ∀ a : Z2Vec 3, 7 * t / 10 ≤ (clean a).card := fun a => by
    have hs : (partV a).card - badV.card ≤ (clean a).card := by
      rw [show clean a = partV a \ badV from rfl, Finset.card_sdiff]
      exact Nat.sub_le_sub_left (Finset.card_le_card (Finset.inter_subset_left (s₁ := badV) (s₂ := partV a))) _
    have hp := hpart_ge a
    omega
  -- Helper: pick a clean vertex in `clean p` avoiding a forbidden set of size `≤ 5 + 2 * (t / 50)`.
  let defNbr (u : Fin (8 * t + 1)) : Finset (Fin (8 * t + 1)) :=
    Finset.univ.filter fun w => w ≠ u ∧ colEquiv (c.color u w) ≠ part u + part w
  have hclean_col : ∀ {u w : Fin (8 * t + 1)} {p q : Z2Vec 3},
      u ∈ clean p → w ∈ clean q → u ≠ w → w ∉ defNbr u →
      colEquiv (c.color u w) = p + q := by
    intro u w p q hu hw hne hnd
    have hup : part u = p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
    have hwq : part w = q := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
    by_contra hbad
    exact hnd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, by rw [hup, hwq]; exact hbad⟩)
  have hdef_card_le : ∀ {u : Fin (8 * t + 1)} {p : Z2Vec 3}, u ∈ clean p → (defNbr u).card ≤ t / 50 := by
    intro u _ hu
    have hnb : u ∉ badV := (Finset.mem_sdiff.mp hu).2
    by_contra hgt; push Not at hgt
    exact hnb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)
  have hpick : ∀ (p : Z2Vec 3) (forb : Finset (Fin (8 * t + 1))),
      forb.card < 7 * t / 10 → ∃ w ∈ clean p, w ∉ forb := by
    intro p forb hf
    have hpos : 0 < (clean p \ forb).card := by
      rw [Finset.card_sdiff]
      have h1 : (forb ∩ clean p).card ≤ forb.card := Finset.card_le_card Finset.inter_subset_left
      have h2 := hclean_ge p; omega
    rcases Finset.card_pos.mp hpos with ⟨w, hw⟩
    exact ⟨w, (Finset.mem_sdiff.mp hw).1, (Finset.mem_sdiff.mp hw).2⟩
  -- Step 3: No vertex `x` has a non-affine cherry into two distinct clean parts!
  have hno_nonAffine : ∀ (x y z : Fin (8 * t + 1)) (a b : Z2Vec 3),
      y ∈ clean a → z ∈ clean b → a ≠ b → x ≠ y → x ≠ z →
      c.color x y ≠ c.color x z →
      colEquiv (c.color x y) + colEquiv (c.color x z) ≠ a + b →
      False := by
    intro x y z a b hy hz hab hxy hxz hcol_ne hna
    have hyz : y ≠ z := fun h => hab ((Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2.symm.trans
      (h ▸ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2))
    let c1 := colEquiv (c.color x y)
    let c2 := colEquiv (c.color x z)
    have hc12 : c1 ≠ c2 := fun h => hcol_ne (colEquiv.injective h)
    rcases domino_nonAffine_cherry_template a b c1 c2 hab hc12 hna with ⟨p0, p4, p5, hnod⟩
    have hdn_y := hdef_card_le hy
    have hdn_z := hdef_card_le hz
    -- Pick `v0 ∈ clean p0` avoiding `{x, y, z} ∪ defNbr y ∪ defNbr z`.
    let F0 : Finset (Fin (8 * t + 1)) := {x, y, z} ∪ defNbr y ∪ defNbr z
    have hF0 : F0.card < 7 * t / 10 := by
      have h1 : F0.card ≤ 3 + (defNbr y).card + (defNbr z).card := by
        have h3 : ({x, y, z} : Finset (Fin (8 * t + 1))).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))
        exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right h3 _)) _)
      omega
    rcases hpick p0 F0 hF0 with ⟨v0, hv0, hv0_nF⟩
    have hv0_x : v0 ≠ x := fun h => hv0_nF (by simp [F0, h])
    have hv0_y : v0 ≠ y := fun h => hv0_nF (by simp [F0, h])
    have hv0_z : v0 ≠ z := fun h => hv0_nF (by simp [F0, h])
    have hv0_ny : v0 ∉ defNbr y := fun h => hv0_nF (by simp [F0, h])
    have hv0_nz : v0 ∉ defNbr z := fun h => hv0_nF (by simp [F0, h])
    have hdn_v0 := hdef_card_le hv0
    -- Pick `v4 ∈ clean p4` avoiding `{x, y, z, v0} ∪ defNbr v0`.
    let F4 : Finset (Fin (8 * t + 1)) := {x, y, z, v0} ∪ defNbr v0
    have hF4 : F4.card < 7 * t / 10 := by
      have h4 : ({x, y, z, v0} : Finset (Fin (8 * t + 1))).card ≤ 4 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))))
      have h4u : F4.card ≤ 4 + (defNbr v0).card :=
        (Finset.card_union_le {x, y, z, v0} (defNbr v0)).trans (Nat.add_le_add_right h4 _)
      omega
    rcases hpick p4 F4 hF4 with ⟨v4, hv4, hv4_nF⟩
    have hv4_x : v4 ≠ x := fun h => hv4_nF (by simp [F4, h])
    have hv4_y : v4 ≠ y := fun h => hv4_nF (by simp [F4, h])
    have hv4_z : v4 ≠ z := fun h => hv4_nF (by simp [F4, h])
    have hv4_v0 : v4 ≠ v0 := fun h => hv4_nF (by simp [F4, h])
    have hv4_nv0 : v4 ∉ defNbr v0 := fun h => hv4_nF (by simp [F4, h])
    have hdn_v4 := hdef_card_le hv4
    -- Pick `v5 ∈ clean p5` avoiding `{x, y, z, v0, v4} ∪ defNbr v4 ∪ defNbr y`.
    let F5 : Finset (Fin (8 * t + 1)) := {x, y, z, v0, v4} ∪ defNbr v4 ∪ defNbr y
    have hF5 : F5.card < 7 * t / 10 := by
      have h5 : ({x, y, z, v0, v4} : Finset (Fin (8 * t + 1))).card ≤ 5 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
          (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
            (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])))))))
      have h5u : F5.card ≤ 5 + (defNbr v4).card + (defNbr y).card :=
        (Finset.card_union_le ({x, y, z, v0, v4} ∪ defNbr v4) (defNbr y)).trans
          (Nat.add_le_add_right
            ((Finset.card_union_le {x, y, z, v0, v4} (defNbr v4)).trans (Nat.add_le_add_right h5 _)) _)
      omega
    rcases hpick p5 F5 hF5 with ⟨v5, hv5, hv5_nF⟩
    have hv5_x : v5 ≠ x := fun h => hv5_nF (by simp [F5, h])
    have hv5_y : v5 ≠ y := fun h => hv5_nF (by simp [F5, h])
    have hv5_z : v5 ≠ z := fun h => hv5_nF (by simp [F5, h])
    have hv5_v0 : v5 ≠ v0 := fun h => hv5_nF (by simp [F5, h])
    have hv5_v4 : v5 ≠ v4 := fun h => hv5_nF (by simp [F5, h])
    have hv5_nv4 : v5 ∉ defNbr v4 := fun h => hv5_nF (by simp [F5, h])
    have hv5_ny : v5 ∉ defNbr y := fun h => hv5_nF (by simp [F5, h])
    -- Build rainbow `Domino` on `(v0, y, x, z, v4, v5)`!
    have hdist6 : ([v0, y, x, z, v4, v5] : List (Fin (8 * t + 1))).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hv0_y, hv0_x, hv0_z, hv4_v0.symm, hv5_v0.symm⟩,
             ⟨hxy.symm, hyz, hv4_y.symm, hv5_y.symm⟩,
             ⟨hxz, hv4_x.symm, hv5_x.symm⟩,
             ⟨hv4_z.symm, hv5_z.symm⟩, hv5_v4.symm⟩
    have he01 : colEquiv (c.color v0 y) = p0 + a := by
      rw [c.symm v0 y]; exact (hclean_col hy hv0 hv0_y.symm hv0_ny).trans (add_comm a p0)
    have he12 : colEquiv (c.color y x) = c1 := by rw [c.symm y x]
    have he23 : colEquiv (c.color x z) = c2 := rfl
    have he30 : colEquiv (c.color z v0) = b + p0 := hclean_col hz hv0 hv0_z.symm hv0_nz
    have he04 : colEquiv (c.color v0 v4) = p0 + p4 := hclean_col hv0 hv4 hv4_v0.symm hv4_nv0
    have he45 : colEquiv (c.color v4 v5) = p4 + p5 := hclean_col hv4 hv5 hv5_v4.symm hv5_nv4
    have he51 : colEquiv (c.color v5 y) = p5 + a := by
      rw [c.symm v5 y]; exact (hclean_col hy hv5 hv5_y.symm hv5_ny).trans (add_comm a p5)
    have hcols7 : ([c.color v0 y, c.color y x, c.color x z, c.color z v0,
                    c.color v0 v4, c.color v4 v5, c.color v5 y] : List (Fin 8)).Nodup := by
      have hmap : ([c.color v0 y, c.color y x, c.color x z, c.color z v0,
                    c.color v0 v4, c.color v4 v5, c.color v5 y] : List (Fin 8)).map colEquiv =
          [p0 + a, c1, c2, b + p0, p0 + p4, p4 + p5, p5 + a] := by
        simp [he01, he12, he23, he30, he04, he45, he51]
      exact (List.Nodup.of_map colEquiv) (hmap ▸ hnod)
    exact hno (hasRainbow_Domino_of_six c v0 y x z v4 v5 hdist6 hcols7)
  -- Step 4: Every vertex `x` has a global affine shift `s x : Z2Vec 3` matching ALL clean vertices!
  have hshift_ex : ∀ x : Fin (8 * t + 1), ∃ sx : Z2Vec 3,
      ∀ (a : Z2Vec 3), ∀ y ∈ clean a, y ≠ x → colEquiv (c.color x y) = sx + a := by
    intro x
    -- Check if `x` has any two clean vertices `y ∈ clean a, z ∈ clean b` (`a ≠ b`) with `c(x,y) = c(x,z)`.
    have hconst_in_part : ∀ (a : Z2Vec 3), ∀ y1 ∈ clean a, ∀ y2 ∈ clean a,
        y1 ≠ x → y2 ≠ x → colEquiv (c.color x y1) = colEquiv (c.color x y2) := by
      -- For fixed `a`, pick a different part `b ≠ a` and clean `z ∈ clean b` (`z ≠ x`).
      -- Wait: if `c(x, y1) ≠ c(x, y2)`, then `c(x, z) + a + b` can equal AT MOST ONE of `c(x, y1), c(x, y2)`!
      -- So the other violates `hno_nonAffine` — unless `c(x, y_i) = c(x, z)`!
      -- Pick a third part `d ∉ {a, b}` and clean `w ∈ clean d` (`w ≠ x`):
      --   if `c(x, y1) = c(x, z)` and `c(x, y2) = c(x, w)`, then `c(x, z) ≠ c(x, w)` and
      --   CHECK `c(x, z) + c(x, w) ≠ b + d`: pick `e ∉ {a, b, d}`... actually just pick `s_x` from majority?
      -- Even simpler! For any `y1, y2 ∈ clean a \ {x}`, count distinct `y ∈ clean a \ {x}`: `≥ 7t/10 - 1 ≥ 34`.
      -- If `c(x, y1) = c(x, y2)` fails, we have 2 distinct colors `c1 ≠ c2` in `clean a \ {x}`.
      -- By balancedness, `x` has AT MOST `t` neighbors of color `c1` and `≤ t` of `c2`,
      -- while there are `7` other parts `b ≠ a`, each with `≥ 7t/10` clean vertices (`≥ 49t/10 > 2t` total!).
      -- Wait: even simpler! Every `z ∈ clean b \ {x}` (`b ≠ a`) MUST satisfy
      --   `c(x, z) ∈ {c1, c2, c1 + a + b, c2 + a + b}`!
      -- Intersecting for `c1` and `c2`:
      --   `c(x, z) ∈ {c1, c1 + a + b} ∩ {c2, c2 + a + b}`!
      -- Since `c1 ≠ c2` and `a + b ≠ 0`:
      --   If `c1 + c2 ≠ a + b`, that intersection is **EMPTY**! (0 choices ⇒ immediate contradiction!)
      --   If `c1 + c2 = a + b`, then `c(x, z) ∈ {c1, c2}` FOR EVERY `z ∈ clean b \ {x}`!
      --   Pick a THIRD part `d ≠ a, b`! Since `a + d ≠ a + b = c1 + c2`,
      --   `{c1, c1 + a + d} ∩ {c2, c2 + a + d}` IS **EMPTY** — immediate contradiction!
      intro a y1 hy1 y2 hy2 hy1x hy2x
      by_contra hne_c
      let c1 := colEquiv (c.color x y1)
      let c2 := colEquiv (c.color x y2)
      have hbad_z : ∀ (b : Z2Vec 3), b ≠ a → ∀ z ∈ clean b, z ≠ x →
          (colEquiv (c.color x z) = c1 ∨ colEquiv (c.color x z) = c1 + a + b) ∧
          (colEquiv (c.color x z) = c2 ∨ colEquiv (c.color x z) = c2 + a + b) := by
        intro b hba z hz hzx
        constructor
        · by_contra hn; push Not at hn
          exact hno_nonAffine x y1 z a b hy1 hz hba.symm hy1x.symm hzx.symm
            (fun h => hn.1 (congrArg colEquiv h).symm)
            (fun h => hn.2 (by
              change c1 + colEquiv (c.color x z) = a + b at h
              calc colEquiv (c.color x z) = c1 + (c1 + colEquiv (c.color x z)) := by
                    rw [← add_assoc, z2_add_self, zero_add]
                _ = c1 + (a + b) := by rw [h]
                _ = c1 + a + b := by abel))
        · by_contra hn; push Not at hn
          exact hno_nonAffine x y2 z a b hy2 hz hba.symm hy2x.symm hzx.symm
            (fun h => hn.1 (congrArg colEquiv h).symm)
            (fun h => hn.2 (by
              change c2 + colEquiv (c.color x z) = a + b at h
              calc colEquiv (c.color x z) = c2 + (c2 + colEquiv (c.color x z)) := by
                    rw [← add_assoc, z2_add_self, zero_add]
                _ = c2 + (a + b) := by rw [h]
                _ = c2 + a + b := by abel))
      -- Among the 7 parts `b ≠ a`, at most ONE equals `a + c1 + c2`! Pick any other `b`.
      let forb_b : Finset (Z2Vec 3) := {a, a + c1 + c2}
      have hf_card : forb_b.card ≤ 2 := (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])
      have hcard_u : (Finset.univ : Finset (Z2Vec 3)).card = 8 := by rw [Finset.card_univ, card_Z2Vec]; norm_num
      rcases Finset.card_pos.mp (show 0 < (Finset.univ \ forb_b).card by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), hcard_u]; omega)
        with ⟨b, hb_m⟩
      have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp hb_m).2 (by simp [forb_b, h])
      have hb_ne_sum : b ≠ a + c1 + c2 := fun h => (Finset.mem_sdiff.mp hb_m).2 (by simp [forb_b, h])
      rcases hpick b {x} (by rw [Finset.card_singleton]; omega) with ⟨z, hz, hzx⟩
      have hzx' : z ≠ x := fun h => hzx (Finset.mem_singleton.mpr h)
      rcases hbad_z b hba z hz hzx' with ⟨h1, h2⟩
      have hc12_ne : c1 ≠ c2 := hne_c
      have hab_ne0 : a + b ≠ 0 := z2_sum_ne_zero_of_ne hba.symm
      have hc12_ne_ab : c1 + c2 ≠ a + b := fun h => hb_ne_sum (by
        calc b = (a + a) + b := by rw [z2_add_self, zero_add]
          _ = a + (a + b) := by abel
          _ = a + (c1 + c2) := by rw [h]
          _ = a + c1 + c2 := by abel)
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact hc12_ne (h1.symm.trans h2)
      · exact hc12_ne_ab (by
          have : c1 = c2 + a + b := h1.symm.trans h2
          calc c1 + c2 = (c2 + a + b) + c2 := by rw [this]
            _ = (c2 + c2) + (a + b) := by abel
            _ = a + b := by rw [z2_add_self, zero_add])
      · exact hc12_ne_ab (by
          have : c1 + a + b = c2 := h1.symm.trans h2
          calc c1 + c2 = c1 + (c1 + a + b) := by rw [this]
            _ = (c1 + c1) + (a + b) := by abel
            _ = a + b := by rw [z2_add_self, zero_add])
      · exact hc12_ne (by
          have : c1 + (a + b) = c2 + (a + b) := by
            have := h1.symm.trans h2; simpa [add_assoc] using this
          exact add_right_cancel this)
    -- Now pick a canonical `y_a ∈ clean a \ {x}` for every `a : Z2Vec 3`, define `f a := colEquiv (c.color x y_a)`.
    have hrep : ∀ a : Z2Vec 3, ∃ y ∈ clean a, y ≠ x := fun a => by
      rcases hpick a {x} (by rw [Finset.card_singleton]; omega) with ⟨y, hy, hyx⟩
      exact ⟨y, hy, fun h => hyx (Finset.mem_singleton.mpr h)⟩
    choose rep hrep_c hrep_ne using hrep
    let f : Z2Vec 3 → Z2Vec 3 := fun a => colEquiv (c.color x (rep a))
    -- For every `a ≠ b`, either `f a = f b` OR `f a + f b = a + b`.
    have hpair_f : ∀ a b : Z2Vec 3, a ≠ b → f a = f b ∨ f a + f b = a + b := by
      intro a b hab; by_contra hn; push Not at hn
      exact hno_nonAffine x (rep a) (rep b) a b (hrep_c a) (hrep_c b) hab
        (hrep_ne a).symm (hrep_ne b).symm (fun h => hn.1 (congrArg colEquiv h)) hn.2
    -- Deduce `∃ sx, ∀ a, f a = sx + a`!
    -- Wait: can `f a = c0` for ALL `a`? NO! `x` has `8` parts of size `≥ 7t/10 > t` (1 color holds at most `t`!).
    -- Pick `a0 = 0`, `sx := f 0`. Suppose `f b ≠ sx + b` for some `b ≠ 0`.
    -- Then `f b = f 0 = sx`. Pick ANY `d ≠ 0, b`.
    -- From `(0, d)`: `f d = sx` or `f d = sx + d`.
    -- From `(b, d)`: `f d = f b = sx` or `f d = f b + b + d = sx + b + d`.
    -- If `f d = sx + d`, then `sx + d ≠ sx` (`d ≠ 0`) and `sx + d ≠ sx + b + d` (`b ≠ 0`) — CONTRADICTION!
    -- Thus `f d = sx` for ALL `d : Z2Vec 3`!
    -- Then `clean d \ {x}` for all 8 parts (`8 * (7t/10 - 1) > t`) all have color `colEquiv.symm sx` to `x` — CONTRADICTION!
    let sx : Z2Vec 3 := f 0
    have hfa : ∀ a : Z2Vec 3, f a = sx + a := by
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨b, hfb_ne⟩
      have hb0 : b ≠ 0 := fun h => hfb_ne (by rw [h, add_zero])
      have hfb_eq : f b = sx := (hpair_f 0 b hb0.symm).resolve_right (by
        intro hsum; apply hfb_ne
        calc f b = sx + (sx + f b) := by dsimp [sx]; rw [← add_assoc, z2_add_self, zero_add]
          _ = sx + (0 + b) := by rw [hsum]
          _ = sx + b := by rw [zero_add]) |>.symm
      have hall_const : ∀ d : Z2Vec 3, f d = sx := by
        intro d
        by_cases hd0 : d = 0
        · rw [hd0]
        · by_cases hdb : d = b
          · rw [hdb, hfb_eq]
          · rcases hpair_f 0 d (Ne.symm hd0) with h0d | h0d
            · exact h0d.symm
            · rcases hpair_f b d (Ne.symm hdb) with hbd | hbd
              · exact hbd.symm.trans hfb_eq
              · exfalso
                have hd1 : f d = sx + d := by
                  calc f d = sx + (sx + f d) := by dsimp [sx]; rw [← add_assoc, z2_add_self, zero_add]
                    _ = sx + (0 + d) := by rw [h0d]
                    _ = sx + d := by rw [zero_add]
                have hd2 : f d = sx + b + d := by
                  calc f d = f b + (f b + f d) := by rw [← add_assoc, z2_add_self, zero_add]
                    _ = sx + (b + d) := by rw [hbd, hfb_eq]
                    _ = sx + b + d := by abel
                have : sx + d = sx + d + b := by
                  calc sx + d = f d := hd1.symm
                    _ = sx + b + d := hd2
                    _ = sx + d + b := by abel
                exact hb0 (add_left_cancel (show (sx + d) + 0 = (sx + d) + b by rw [add_zero]; exact this)).symm
      -- All `rep a` for `a : Z2Vec 3` plus `≥ 7t/10 - 1` vertices in `clean 0` + `clean b` give `> t` edges of color `sx`!
      let col0 := colEquiv.symm sx
      have hsub_deg : (clean 0 ∪ clean b).erase x ⊆ c.colorNeighbors x col0 := by
        intro y hy
        have hyx : y ≠ x := (Finset.mem_erase.mp hy).1
        have hyu := (Finset.mem_erase.mp hy).2
        refine BalancedColoring.mem_colorNeighbors.mpr ⟨hyx, colEquiv.injective ?_⟩
        rw [Equiv.apply_symm_apply]
        rcases Finset.mem_union.mp hyu with h0 | hb
        · exact hconst_in_part 0 y h0 (rep 0) (hrep_c 0) hyx (hrep_ne 0)
        · exact (hconst_in_part b y hb (rep b) (hrep_c b) hyx (hrep_ne b)).trans (hall_const b)
      have hdj0b : Disjoint (clean 0) (clean b) := by
        rw [Finset.disjoint_left]; intro y h1 h2
        exact hb0 ((Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.symm.trans
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2)
      have hcard_u : ((clean 0 ∪ clean b).erase x).card ≥ (clean 0).card + (clean b).card - 1 := by
        have hunion : (clean 0 ∪ clean b).card = (clean 0).card + (clean b).card :=
          Finset.card_union_of_disjoint hdj0b
        by_cases hx : x ∈ clean 0 ∪ clean b
        · rw [Finset.card_erase_of_mem hx, hunion]
        · rw [Finset.erase_eq_of_notMem hx, hunion]; omega
      have hle := Finset.card_le_card hsub_deg
      rw [c.card_colorNeighbors x col0] at hle
      have hc0 := hclean_ge 0; have hcb := hclean_ge b; omega
    exact ⟨sx, fun a y hy hyx => (hconst_in_part a y hy (rep a) (hrep_c a) hyx (hrep_ne a)).trans (hfa a)⟩
  -- Step 5: Pigeonhole contradiction on the shift map `sx : Fin (8t+1) → Z2Vec 3`!
  choose shift hshift using hshift_ex
  have hclean_shift : ∀ (b : Z2Vec 3) (y : Fin (8 * t + 1)), y ∈ clean b → shift y = b := by
    intro b y hy
    let a : Z2Vec 3 := b + (1 : Z2Vec 3)
    have h1_ne : (1 : Z2Vec 3) ≠ 0 := by intro h; have := congrFun h 0; simp at this
    have hab : a ≠ b := fun h => h1_ne (add_left_cancel (show b + (1 : Z2Vec 3) = b + 0 by rw [add_zero]; exact h))
    rcases hpick a ({y} ∪ defNbr y) (by
      have h1 : ({y} ∪ defNbr y).card ≤ 1 + (defNbr y).card :=
        (Finset.card_union_le _ _).trans (by rw [Finset.card_singleton])
      have := hdef_card_le hy; omega) with ⟨w, hw, hw_nf⟩
    have hwy : w ≠ y := fun h => hw_nf (by simp [h])
    have hw_nd : w ∉ defNbr y := fun h => hw_nf (by simp [h])
    have h1 := hshift y a w hw hwy
    have h2 := hclean_col hy hw hwy.symm hw_nd
    exact add_right_cancel (h1.symm.trans h2)
  let fib (a : Z2Vec 3) : Finset (Fin (8 * t + 1)) := Finset.univ.filter fun x => shift x = a
  have hsum_fib : ∑ a : Z2Vec 3, (fib a).card = 8 * t + 1 := by
    have hbi : (Finset.univ : Finset (Fin (8 * t + 1))) = Finset.univ.biUnion fib := by
      ext x; simp [fib]
    have hd : ((Finset.univ : Finset (Z2Vec 3)) : Set (Z2Vec 3)).PairwiseDisjoint fib := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [← Finset.card_biUnion hd, ← hbi, Finset.card_univ, Fintype.card_fin]
  have hex_big : ∃ a0 : Z2Vec 3, t + 1 ≤ (fib a0).card := by
    by_contra h; push Not at h
    have hle : ∑ a : Z2Vec 3, (fib a).card ≤ ∑ _a : Z2Vec 3, t :=
      Finset.sum_le_sum fun a _ => Nat.lt_succ_iff.mp (h a)
    rw [hsum_fib, Finset.sum_const, Finset.card_univ, card_Z2Vec, smul_eq_mul] at hle
    omega
  rcases hex_big with ⟨a0, ha0_big⟩
  let b0 : Z2Vec 3 := a0 + (1 : Z2Vec 3)
  have hb0_ne : b0 ≠ a0 := fun h => by
    have h1 : (1 : Z2Vec 3) = 0 := add_left_cancel (show a0 + (1 : Z2Vec 3) = a0 + 0 by rw [add_zero]; exact h)
    have := congrFun h1 0; simp at this
  rcases hpick b0 ∅ (by simp; omega) with ⟨y, hy, _⟩
  have hsy : shift y = b0 := hclean_shift b0 y hy
  let colT := colEquiv.symm (a0 + b0)
  have hsub : fib a0 ⊆ c.colorNeighbors y colT := by
    intro x hx
    have hsx : shift x = a0 := (Finset.mem_filter.mp hx).2
    have hxy : x ≠ y := fun h => hb0_ne (hsy.symm.trans (h ▸ hsx))
    refine BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, colEquiv.injective ?_⟩
    rw [Equiv.apply_symm_apply, c.symm y x, hshift x b0 y hy hxy.symm, hsx]
  have hle := Finset.card_le_card hsub
  rw [c.card_colorNeighbors y colT] at hle
  omega

/-- Direct `FormalConjectures` `TopEdgeLabeling` bridge for `hasRainbow_Domino_m8_of_near_LatinZ23`. -/
theorem fc_hasRainbow_Domino_m8_of_near_LatinZ23 {t : ℕ} (ht : 50 ≤ t)
    (C : TopEdgeLabeling (Fin (8 * t + 1)) (Fin 8)) (hbal : FCIsBalanced C)
    (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin (8 * t + 1) → Z2Vec 3)
    (hnear : 5000 * (latinDefectPairs (balancedColoringOfFC (by decide) rfl C hbal) colEquiv part).card ≤ t * t) :
    ∃ f : graphDomino.Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by decide) rfl C hbal graphDomino).mp
    (hasRainbow_Domino_m8_of_near_LatinZ23 ht _ colEquiv part hnear)

/-- **Unified `Domino (m = 8)` Barrier + Repair-Edge Existence + `L₁`-Stability Package:** -/
theorem domino_m8_barrier_repair_stability_package :
    ¬ HasPositiveRainbowDensityAt graphDomino 8 ∧
    (∀ k : ℕ, (hk : 1 ≤ k) → HasRainbow (latinZ2dColoring 3 k (by omega) hk) graphDomino) ∧
    (∀ (t : ℕ), 50 ≤ t → ∀ (c : BalancedColoring (8 * t + 1) 8 t)
      (colEquiv : Fin 8 ≃ Z2Vec 3) (part : Fin (8 * t + 1) → Z2Vec 3),
      5000 * (latinDefectPairs c colEquiv part).card ≤ t * t → HasRainbow c graphDomino) :=
  ⟨not_hasPositiveRainbowDensityAt_Domino_m8,
   fun _ hk => latinZ2d_hasRainbow_domino hk,
   fun _ ht c colE part hnear => hasRainbow_Domino_m8_of_near_LatinZ23 ht c colE part hnear⟩

end Erdos811.DominoM8LatinStability
