import Erdos811.Core
import Erdos811.SlackEndToEnd
import Erdos811.BookSharpRigidity
import Erdos811.SharpRigidityReinforcement
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Complete Unconditional Resolution of `Book B_r` at `m = 3r - 1, t = 2` (ALL `r >= 2`)

Pure-kernel Lean 4.33.1 formalization (0 `sorry`, 0 `admit`, 0 `native_decide`,
0 `maxHeartbeats`, 0 `maxRecDepth`, standard axioms
`[propext, Classical.choice, Quot.sound]` only).

Eliminates the final remaining residue class `r % 10 = 1` (including `r = 11` /
`S(2, 5, 65)`, `r = 21` / `K_{125}`, `r = 31` / `K_{185}`, and all higher `r`) left open
by `BookSharpRigidity.hasRainbow_Book_3r_minus_1_t2`.

## Proof Overview (100% Pure Combinatorics)
Assume a `B_r`-free balanced `(3r - 1)`-coloring of `K_{6r - 1}` (`r >= 2, t = 2`).
1. **Exact `K_5 = C_5(c0) ⊔ C_5(a0)` Rigidity (`t2_K5_block`, `t2_color_triangle_free`):**
   Every pair `u ≠ v` has `monoCount = 1` and lies in a unique 5-vertex block `B`
   forming two complementary 5-cycles in colors `{c0, a0}`, closed under both colors.
   Every color class is triangle-free and every `c0`-connected component has card `5`.
2. **Pair Triple-Partition Bijection (`t2_pair_triples`):**
   For every `u ≠ v` with block `B` (colors `{c0, a0}`), `Rem = Fin m \ {c0, a0}`
   is partitioned into `r - 1` disjoint triples `𝒯(u, v)` such that every `a ≠ b`
   in a triple `T ∈ 𝒯(u, v)` is realized by a vertex `w ∉ B`.
3. **Three-Vertex Closure on `b1, b2, b3 ∈ B` (`c(b1, b2) = c(b1, b3) = c0`):**
   - **Lemma A (`t2_no_overlap_two`):** `∀ T ∈ 𝒯12, ∀ T' ∈ 𝒯13, (T ∩ T').card ≠ 2`.
   - **Zero-Overlap Theorem (`t2_no_same_triple`):** `∀ T ∈ 𝒯12, T ∉ 𝒯13`.
   - **Lemma B (`t2_ag23_closed_nine`):** Any triple `T0 ∈ 𝒯12` forces a closed
     9-color `AG(2, 3)` subset `Q ⊆ Rem` invariant under `𝒯12, 𝒯13, 𝒯23`.
4. **`5 ∣ 18` Contradiction (`t2_WQ_closed_c0`):**
   For every vertex `w` in the 18-vertex fiber `W_Q = {w : c(b1, w) ∈ Q}`, both
   `c0`-neighbors of `w` lie inside `W_Q` (since `𝒯(b1, w)(c0) = {c0, c(w, b2), c(w, b3)}`).
   Thus `W_Q` is a union of 5-vertex `C_5(c0)` components, forcing `5 ∣ 18` — contradiction!
-/

namespace Erdos811.BookSharpRigidityT2Complete

open Finset SimpleGraph
open scoped BigOperators
open Erdos811 Erdos811.EndToEnd Erdos811.BookSharpRigidity
open Erdos811.K24m9Rigidity Erdos811.BowtieOneVertexRigidity Erdos811.SharpRigidityReinforcement

/-! ### Section 1: `t = 2` `monoCount = 1`, `K_5`-Block Package & Triangle-Freeness -/

private lemma monoCount_sum_eq_local {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) :
    ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, monoCount c p.1 p.2 =
      ((Finset.univ : Finset (Fin n)).offDiag).card * (t - 1) := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have h1 : ∑ p ∈ pairs, monoCount c p.1 p.2 =
      ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) := by
    have hL : ∑ p ∈ pairs, monoCount c p.1 p.2 =
        ∑ p ∈ pairs, ∑ w : Fin n,
          if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      dsimp [monoCount]; rw [Finset.card_filter]
    rw [hL, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinner :
        ∑ p ∈ pairs, (if w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w then 1 else 0) =
        ∑ a : Fin m, ((c.colorNeighbors w a).offDiag).card := by
      have hpart : pairs.filter (fun p => w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w) =
          Finset.univ.biUnion (fun a : Fin m => (c.colorNeighbors w a).offDiag) := by
        ext ⟨u, v⟩
        simp only [pairs, mem_filter, mem_offDiag, mem_univ, true_and, mem_biUnion,
          BalancedColoring.mem_colorNeighbors]
        constructor
        · rintro ⟨huv, hwu, hwv, heq⟩
          exact ⟨c.color u w, ⟨hwu.symm, c.symm w u⟩, ⟨hwv.symm, (c.symm w v).trans heq.symm⟩, huv⟩
        · rintro ⟨a, ⟨huw, hcu⟩, ⟨hvw, hcv⟩, huv⟩
          exact ⟨huv, huw.symm, hvw.symm,
            (c.symm u w).trans (hcu.trans (hcv.symm.trans (c.symm w v)))⟩
      have hdisj_a : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
          (fun a : Fin m => (c.colorNeighbors w a).offDiag) := by
        intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro ⟨u, v⟩ h1 h2
        have c1 := (BalancedColoring.mem_colorNeighbors.mp (mem_offDiag.mp h1).1).2
        have c2 := (BalancedColoring.mem_colorNeighbors.mp (mem_offDiag.mp h2).1).2
        exact hne (c1.symm.trans c2)
      rw [← Finset.card_filter, hpart, Finset.card_biUnion hdisj_a]
    rw [hinner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.offDiag_card, Nat.mul_sub, Nat.mul_one]
  rw [h1]
  have h2 : ∑ w : Fin n, ∑ a : Fin m, (c.colorNeighbors w a).card * ((c.colorNeighbors w a).card - 1) =
      n * (m * (t * (t - 1))) := by
    simp_rw [c.card_colorNeighbors, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [h2, show pairs.card = n * (n - 1) by simp [pairs, Finset.offDiag_card, Nat.mul_sub]]
  have hnm : n - 1 = m * t := by omega
  rw [hnm]; ring

private lemma t2_two_nbrs {n m : ℕ} (c : BalancedColoring n m 2)
    (x : Fin n) (col : Fin m) (y1 y2 z : Fin n)
    (h1 : y1 ∈ c.colorNeighbors x col) (h2 : y2 ∈ c.colorNeighbors x col)
    (hz : z ∈ c.colorNeighbors x col) (hne : y1 ≠ y2) :
    z = y1 ∨ z = y2 := by
  by_contra hbad; push Not at hbad
  have hsub : ({y1, y2, z} : Finset (Fin n)) ⊆ c.colorNeighbors x col := by
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hc3 : ({y1, y2, z} : Finset (Fin n)).card = 3 := by
    simp [hne, Ne.symm hbad.1, Ne.symm hbad.2]
  have := Finset.card_le_card hsub
  rw [hc3, c.card_colorNeighbors] at this; omega

/-- Every pair `u ≠ v` in a `B_r`-free balanced `(3r - 1)`-coloring at `t = 2` has `monoCount = 1`. -/
lemma t2_mono_eq_one {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) {u v : Fin n} (huv : u ≠ v) :
    monoCount c u v = 1 := by
  classical
  let pairs := (Finset.univ : Finset (Fin n)).offDiag
  have hge : ∀ p ∈ pairs, 1 ≤ monoCount c p.1 p.2 := by
    intro p hp
    rcases book_3r_minus_1_tutte_dichotomy c hr hm (by decide) hno (mem_offDiag.mp hp).2.2 with
      ⟨_, I, _, _, _, _, hmI, _⟩
    have hsub : (Finset.univ.filter fun w : Fin n =>
        w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w ∧ c.color p.1 w ∈ I) ⊆
        Finset.univ.filter fun w : Fin n => w ≠ p.1 ∧ w ≠ p.2 ∧ c.color p.1 w = c.color p.2 w := by
      intro w hw; rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
    exact le_trans (by omega) (Finset.card_le_card hsub)
  have hsum_eq : ∑ p ∈ pairs, 1 = ∑ p ∈ pairs, monoCount c p.1 p.2 := by
    rw [Finset.sum_const, smul_eq_mul, mul_one, monoCount_sum_eq_local c hn]
    change pairs.card = pairs.card * (2 - 1); omega
  have hpt := (Finset.sum_eq_sum_iff_of_le hge).mp hsum_eq
  exact (hpt (u, v) (mem_offDiag.mpr ⟨mem_univ _, mem_univ _, huv⟩)).symm

private lemma t2_pair_rule {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) {u v : Fin n} (huv : u ≠ v) :
    ∃ (a0 : Fin m) (w0 y2 x2 : Fin n),
      a0 ≠ c.color u v ∧
      w0 ≠ u ∧ w0 ≠ v ∧ y2 ≠ u ∧ y2 ≠ v ∧ x2 ≠ u ∧ x2 ≠ v ∧
      c.color u w0 = a0 ∧ c.color v w0 = a0 ∧
      c.color u y2 = c.color u v ∧ c.color v x2 = c.color u v ∧
      c.color v y2 = a0 ∧ c.color u x2 = a0 ∧
      (∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → w = w0) := by
  classical
  let c0 := c.color u v
  rcases book_3r_minus_1_tutte_dichotomy c hr hm (by decide) hno huv with
    ⟨S, I, _, hc0I, _, h2s1, hmI, hiso⟩
  have hm1 := t2_mono_eq_one c hr hm hn hno huv
  have hMsub : (Finset.univ.filter fun w : Fin n =>
      w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card ≤ monoCount c u v :=
    Finset.card_le_card fun w hw => by
      rcases (Finset.mem_filter.mp hw).2 with ⟨h1, h2, h3, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩
  have hS0 : S.card = 0 := by omega
  have hS_emp : S = ∅ := Finset.card_eq_zero.mp hS0
  have hmI1 : (Finset.univ.filter fun w : Fin n =>
      w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I).card = 1 := by omega
  rcases Finset.card_eq_one.mp hmI1 with ⟨w0, hw0_set⟩
  have hw0_mem : w0 ∈ Finset.univ.filter fun w : Fin n =>
      w ≠ u ∧ w ≠ v ∧ c.color u w = c.color v w ∧ c.color u w ∈ I := by
    rw [hw0_set]; exact Finset.mem_singleton_self w0
  rcases (Finset.mem_filter.mp hw0_mem).2 with ⟨hw0u, hw0v, hw0_eq, hw0_I⟩
  let a0 := c.color u w0
  have ha0_ne : a0 ≠ c0 := fun h => hc0I (by change c0 ∈ I; rw [← h]; exact hw0_I)
  have huniq_w0 : ∀ w : Fin n, w ≠ u → w ≠ v → c.color u w = c.color v w → w = w0 := by
    intro w hwu hwv hweq
    rcases Finset.card_eq_one.mp hm1 with ⟨z, hz⟩
    have hw_z : w = z := Finset.mem_singleton.mp
      (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwu, hwv, hweq⟩)
    have hw0_z : w0 = z := Finset.mem_singleton.mp
      (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0u, hw0v, hw0_eq⟩)
    exact hw_z.trans hw0_z.symm
  have hux : ((c.colorNeighbors u a0).erase w0).card = 1 := by
    rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, rfl⟩),
      c.card_colorNeighbors]
  have hvy : ((c.colorNeighbors v a0).erase w0).card = 1 := by
    rw [Finset.card_erase_of_mem (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hw0_eq.symm⟩),
      c.card_colorNeighbors]
  rcases Finset.card_eq_one.mp hux with ⟨x2, hx2_set⟩
  rcases Finset.card_eq_one.mp hvy with ⟨y2, hy2_set⟩
  have hx2_m : x2 ∈ (c.colorNeighbors u a0).erase w0 := by
    rw [hx2_set]; exact Finset.mem_singleton_self _
  have hy2_m : y2 ∈ (c.colorNeighbors v a0).erase w0 := by
    rw [hy2_set]; exact Finset.mem_singleton_self _
  have hx2_w0 : x2 ≠ w0 := (Finset.mem_erase.mp hx2_m).1
  have hy2_w0 : y2 ≠ w0 := (Finset.mem_erase.mp hy2_m).1
  have hx2_u : x2 ≠ u := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hx2_m).2).1
  have hx2_col : c.color u x2 = a0 :=
    (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hx2_m).2).2
  have hy2_v : y2 ≠ v := (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hy2_m).2).1
  have hy2_col : c.color v y2 = a0 :=
    (BalancedColoring.mem_colorNeighbors.mp (Finset.mem_erase.mp hy2_m).2).2
  have hx2_v : x2 ≠ v := fun h => ha0_ne (hx2_col.symm.trans (h ▸ rfl))
  have hy2_u : y2 ≠ u := fun h => ha0_ne (hy2_col.symm.trans (h ▸ c.symm v u))
  have hcx2v : c.color v x2 = c0 := by
    rcases (hiso x2 hx2_u hx2_v).1 (hx2_col ▸ hw0_I) with h1 | h2 | h3
    · exact (hx2_w0 (huniq_w0 x2 hx2_u hx2_v h1.symm)).elim
    · exact h2
    · rw [hS_emp] at h3; simp at h3
  have hcy2u : c.color u y2 = c0 := by
    rcases (hiso y2 hy2_u hy2_v).2 (hy2_col ▸ hw0_I) with h1 | h2 | h3
    · exact (hy2_w0 (huniq_w0 y2 hy2_u hy2_v h1)).elim
    · exact h2
    · rw [hS_emp] at h3; simp at h3
  exact ⟨a0, w0, y2, x2, ha0_ne, hw0u, hw0v, hy2_u, hy2_v, hx2_u, hx2_v,
    rfl, hw0_eq.symm, hcy2u, hcx2v, hy2_col, hx2_col, huniq_w0⟩

/-- Every color class is triangle-free in a `B_r`-free balanced `(3r - 1)`-coloring at `t = 2`. -/
lemma t2_color_triangle_free {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) {x y z : Fin n} {col : Fin m}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (hcxy : c.color x y = col) (hcyz : c.color y z = col) :
    c.color x z ≠ col := by
  rcases t2_pair_rule c hr hm hn hno hxy.symm with
    ⟨a0, _, y2, _, ha0_ne, _, _, hy2y, hy2x, _, _, _, _, hc_yy2, _, hc_xy2, _, _⟩
  rw [c.symm y x, hcxy] at ha0_ne hc_yy2
  have hy2_eq : y2 = z := by
    rcases t2_two_nbrs c y col x y2 z
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hxy, (c.symm y x).trans hcxy⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2y, hc_yy2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hyz.symm, hcyz⟩) hy2x.symm with h | h
    · exact (hxz h.symm).elim
    · exact h.symm
  rw [← hy2_eq, hc_xy2]
  exact ha0_ne

/-- Complete `K_5 = C_5(c0) ⊔ C_5(a0)` block package around any pair `u ≠ v` with `c0 = c(u, v)`. -/
private lemma t2_K5_block {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) {u v : Fin n} (huv : u ≠ v) :
    ∃ (a0 : Fin m) (B : Finset (Fin n)),
      a0 ≠ c.color u v ∧ B.card = 5 ∧ u ∈ B ∧ v ∈ B ∧
      (∀ x ∈ B, ∀ y : Fin n, y ≠ x → (c.color x y = c.color u v ∨ c.color x y = a0) → y ∈ B) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y = c.color u v ∨ c.color x y = a0) ∧
      (∀ x ∈ B, ∀ w : Fin n, w ∉ B → c.color x w ≠ c.color u v ∧ c.color x w ≠ a0) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ w : Fin n, w ∉ B → c.color x w ≠ c.color y w) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y = c.color u v →
        ∃ w0 ∈ B, w0 ≠ x ∧ w0 ≠ y ∧ c.color x w0 = a0 ∧ c.color y w0 = a0) ∧
      (∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y = a0 →
        ∃ w0 ∈ B, w0 ≠ x ∧ w0 ≠ y ∧ c.color x w0 = c.color u v ∧ c.color y w0 = c.color u v) := by
  classical
  let c0 := c.color u v
  rcases t2_pair_rule c hr hm hn hno huv with
    ⟨a0, w0, y2, x2, ha0_ne, hw0u, hw0v, hy2u, hy2v, hx2u, hx2v,
     hc_uw0, hc_vw0, hc_uy2, hc_vx2, hc_vy2, hc_ux2, _⟩
  have hxy_ne : x2 ≠ y2 := fun h => by subst h; exact ha0_ne (hc_ux2.symm.trans hc_uy2)
  have hxw_ne : x2 ≠ w0 := fun h => by subst h; exact ha0_ne (hc_vw0.symm.trans hc_vx2)
  have hyw_ne : y2 ≠ w0 := fun h => by subst h; exact ha0_ne (hc_uw0.symm.trans hc_uy2)
  rcases t2_pair_rule c hr hm hn hno hx2v.symm with
    ⟨a1, w1, y2', z, ha1_ne, hw1v, hw1x, hy2'v, hy2'x, hzv, hzx,
     hc_vw1, hc_xw1, hc_vy2', hc_xz, hc_xy2', hc_vz, _⟩
  rw [hc_vx2] at ha1_ne hc_vy2' hc_xz
  have hy2'_eq_u : y2' = u := by
    rcases t2_two_nbrs c v c0 u x2 y2'
      (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v, hc_vx2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2'v, hc_vy2'⟩) hx2u.symm with h | h
    · exact h
    · exact (hy2'x h).elim
  have ha1_eq : a1 = a0 := by
    have : c.color x2 u = a1 := by rwa [hy2'_eq_u] at hc_xy2'
    rw [← this, c.symm x2 u, hc_ux2]
  have hc_vw1_a : c.color v w1 = a0 := hc_vw1.trans ha1_eq
  have hc_xw1_a : c.color x2 w1 = a0 := hc_xw1.trans ha1_eq
  have hc_vz_a : c.color v z = a0 := hc_vz.trans ha1_eq
  have hw1_eq_y2 : w1 = y2 := by
    rcases t2_two_nbrs c v a0 w0 y2 w1
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hc_vw0⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v, hc_vy2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw1v, hc_vw1_a⟩) hyw_ne.symm with h | h
    · exfalso
      rcases t2_two_nbrs c w0 a0 u v x2
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u ▸ hc_uw0⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v ▸ hc_vw0⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne, c.symm w0 x2 ▸ (h ▸ hc_xw1_a)⟩) huv with h' | h'
      · exact hx2u h'
      · exact hx2v h'
    · exact h
  have hc_x2y2 : c.color x2 y2 = a0 := by rwa [hw1_eq_y2] at hc_xw1_a
  have hz_eq_w0 : z = w0 := by
    rcases t2_two_nbrs c v a0 w0 y2 z
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hc_vw0⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v, hc_vy2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hzv, hc_vz_a⟩) hyw_ne.symm with h | h
    · exact h
    · exfalso; exact ha0_ne (hc_x2y2.symm.trans (h ▸ hc_xz))
  have hc_x2w0 : c.color x2 w0 = c0 := by rwa [hz_eq_w0] at hc_xz
  rcases t2_pair_rule c hr hm hn hno hy2u.symm with
    ⟨a2, w2, x2', z', ha2_ne, hw2u, hw2y, hx2'u, hx2'y, hz'u, hz'y,
     hc_uw2, hc_yw2, hc_ux2', hc_yz', hc_yx2', hc_uz', _⟩
  rw [hc_uy2] at ha2_ne hc_ux2' hc_yz'
  have hx2'_eq_v : x2' = v := by
    rcases t2_two_nbrs c u c0 v y2 x2'
      (BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2'u, hc_ux2'⟩) hy2v.symm with h | h
    · exact h
    · exact (hx2'y h).elim
  have ha2_eq : a2 = a0 := by
    have : c.color y2 v = a2 := by rwa [hx2'_eq_v] at hc_yx2'
    rw [← this, c.symm y2 v, hc_vy2]
  have hc_uw2_a : c.color u w2 = a0 := hc_uw2.trans ha2_eq
  have hc_yw2_a : c.color y2 w2 = a0 := hc_yw2.trans ha2_eq
  have hc_uz'_a : c.color u z' = a0 := hc_uz'.trans ha2_eq
  have hw2_eq_x2 : w2 = x2 := by
    rcases t2_two_nbrs c u a0 w0 x2 w2
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw2u, hc_uw2_a⟩) hxw_ne.symm with h | h
    · exfalso
      rcases t2_two_nbrs c w0 a0 u v y2
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u ▸ hc_uw0⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v ▸ hc_vw0⟩)
        (BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne, c.symm w0 y2 ▸ (h ▸ hc_yw2_a)⟩) huv with h' | h'
      · exact hy2u h'
      · exact hy2v h'
    · exact h
  have hc_y2x2 : c.color y2 x2 = a0 := by rwa [hw2_eq_x2] at hc_yw2_a
  have hz'_eq_w0 : z' = w0 := by
    rcases t2_two_nbrs c u a0 w0 x2 z'
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩)
      (BalancedColoring.mem_colorNeighbors.mpr ⟨hz'u, hc_uz'_a⟩) hxw_ne.symm with h | h
    · exact h
    · exfalso; exact ha0_ne (hc_y2x2.symm.trans (h ▸ hc_yz'))
  have hc_y2w0 : c.color y2 w0 = c0 := by rwa [hz'_eq_w0] at hc_yz'
  let B : Finset (Fin n) := {u, v, x2, y2, w0}
  have hB_card : B.card = 5 := by
    simp [B, huv, hx2u.symm, hy2u.symm, hw0u.symm, hx2v.symm, hy2v.symm, hw0v.symm,
      hxy_ne, hxw_ne, hyw_ne]
  have hclosed : ∀ x ∈ B, ∀ y : Fin n, y ≠ x → (c.color x y = c0 ∨ c.color x y = a0) → y ∈ B := by
    intro x hx y hyx hcol
    simp only [B, mem_insert, mem_singleton] at hx ⊢
    rcases hcol with hc | ha
    · have hy_n : y ∈ c.colorNeighbors x c0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hyx, hc⟩
      rcases hx with hx | hx | hx | hx | hx
      · rw [hx] at hy_n
        rcases t2_two_nbrs c u c0 v y2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨huv.symm, rfl⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u, hc_uy2⟩) hy_n hy2v.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c v c0 u x2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨huv, c.symm v u⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v, hc_vx2⟩) hy_n hx2u.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c x2 c0 v w0 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2v.symm, c.symm x2 v ▸ hc_vx2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne.symm, hc_x2w0⟩) hy_n hw0v.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c y2 c0 u w0 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2u.symm, c.symm y2 u ▸ hc_uy2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne.symm, hc_y2w0⟩) hy_n hw0u.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c w0 c0 x2 y2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hxw_ne, c.symm w0 x2 ▸ hc_x2w0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hyw_ne, c.symm w0 y2 ▸ hc_y2w0⟩) hy_n hxy_ne with rfl | rfl <;> simp
    · have hy_n : y ∈ c.colorNeighbors x a0 := BalancedColoring.mem_colorNeighbors.mpr ⟨hyx, ha⟩
      rcases hx with hx | hx | hx | hx | hx
      · rw [hx] at hy_n
        rcases t2_two_nbrs c u a0 w0 x2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u, hc_uw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u, hc_ux2⟩) hy_n hxw_ne.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c v a0 w0 y2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v, hc_vw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v, hc_vy2⟩) hy_n hyw_ne.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c x2 a0 u y2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hx2u.symm, c.symm x2 u ▸ hc_ux2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hxy_ne.symm, hc_x2y2⟩) hy_n hy2u.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c y2 a0 v x2 y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hy2v.symm, c.symm y2 v ▸ hc_vy2⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hxy_ne, hc_y2x2⟩) hy_n hx2v.symm with rfl | rfl <;> simp
      · rw [hx] at hy_n
        rcases t2_two_nbrs c w0 a0 u v y
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0u.symm, c.symm w0 u ▸ hc_uw0⟩)
          (BalancedColoring.mem_colorNeighbors.mpr ⟨hw0v.symm, c.symm w0 v ▸ hc_vw0⟩) hy_n huv with rfl | rfl <;> simp
  have hmem_col : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y = c0 ∨ c.color x y = a0 := by
    intro x hx y hy hxy
    simp only [B, mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx | hx <;>
      rcases hy with hy | hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢
    all_goals first
      | exact (hxy rfl).elim
      | (left; first | exact rfl | exact c.symm _ _ | exact hc_uy2 | exact hc_vx2 | exact hc_x2w0 | exact hc_y2w0
                     | exact (c.symm _ _).trans hc_uy2 | exact (c.symm _ _).trans hc_vx2
                     | exact (c.symm _ _).trans hc_x2w0 | exact (c.symm _ _).trans hc_y2w0)
      | (right; first | exact hc_uw0 | exact hc_vw0 | exact hc_ux2 | exact hc_vy2 | exact hc_x2y2 | exact hc_y2x2
                      | exact (c.symm _ _).trans hc_uw0 | exact (c.symm _ _).trans hc_vw0
                      | exact (c.symm _ _).trans hc_ux2 | exact (c.symm _ _).trans hc_vy2)
  have hout_ne : ∀ x ∈ B, ∀ w : Fin n, w ∉ B → c.color x w ≠ c0 ∧ c.color x w ≠ a0 := by
    intro x hx w hw
    have hwx : w ≠ x := fun h => hw (h ▸ hx)
    exact ⟨fun hc => hw (hclosed x hx w hwx (Or.inl hc)),
           fun ha => hw (hclosed x hx w hwx (Or.inr ha))⟩
  have hcherry_in_B : ∀ x ∈ B, ∀ y ∈ B, x ≠ y →
      ∃ z ∈ B, z ≠ x ∧ z ≠ y ∧ c.color x z = c.color y z ∧
        (c.color x y = c0 → c.color x z = a0) ∧ (c.color x y = a0 → c.color x z = c0) := by
    have hmk_c0 : ∀ {x y z : Fin n}, z ∈ B → z ≠ x → z ≠ y →
        c.color x y = c0 → c.color x z = a0 → c.color y z = a0 →
        ∃ z' ∈ B, z' ≠ x ∧ z' ≠ y ∧ c.color x z' = c.color y z' ∧
          (c.color x y = c0 → c.color x z' = a0) ∧ (c.color x y = a0 → c.color x z' = c0) :=
      fun hzB hzx hzy hxy hx hz => ⟨_, hzB, hzx, hzy, hx.trans hz.symm, fun _ => hx,
        fun h => (ha0_ne (h.symm.trans hxy)).elim⟩
    have hmk_a0 : ∀ {x y z : Fin n}, z ∈ B → z ≠ x → z ≠ y →
        c.color x y = a0 → c.color x z = c0 → c.color y z = c0 →
        ∃ z' ∈ B, z' ≠ x ∧ z' ≠ y ∧ c.color x z' = c.color y z' ∧
          (c.color x y = c0 → c.color x z' = a0) ∧ (c.color x y = a0 → c.color x z' = c0) :=
      fun hzB hzx hzy hxy hx hz => ⟨_, hzB, hzx, hzy, hx.trans hz.symm,
        fun h => (ha0_ne (hxy.symm.trans h)).elim, fun _ => hx⟩
    have h_uv : c.color u v = c0 := rfl
    have h_vu : c.color v u = c0 := c.symm v u
    have h_uy2 : c.color u y2 = c0 := hc_uy2
    have h_y2u : c.color y2 u = c0 := (c.symm y2 u).trans hc_uy2
    have h_vx2 : c.color v x2 = c0 := hc_vx2
    have h_x2v : c.color x2 v = c0 := (c.symm x2 v).trans hc_vx2
    have h_x2w : c.color x2 w0 = c0 := hc_x2w0
    have h_wx2 : c.color w0 x2 = c0 := (c.symm w0 x2).trans hc_x2w0
    have h_y2w : c.color y2 w0 = c0 := hc_y2w0
    have h_wy2 : c.color w0 y2 = c0 := (c.symm w0 y2).trans hc_y2w0
    have h_uw : c.color u w0 = a0 := hc_uw0
    have h_wu : c.color w0 u = a0 := (c.symm w0 u).trans hc_uw0
    have h_vw : c.color v w0 = a0 := hc_vw0
    have h_wv : c.color w0 v = a0 := (c.symm w0 v).trans hc_vw0
    have h_ux2 : c.color u x2 = a0 := hc_ux2
    have h_x2u : c.color x2 u = a0 := (c.symm x2 u).trans hc_ux2
    have h_vy2 : c.color v y2 = a0 := hc_vy2
    have h_y2v : c.color y2 v = a0 := (c.symm y2 v).trans hc_vy2
    have h_x2y2 : c.color x2 y2 = a0 := hc_x2y2
    have h_y2x2 : c.color y2 x2 = a0 := hc_y2x2
    intro x hx y hy hxy
    simp only [B, mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx | hx | hx | hx <;>
      rcases hy with hy | hy | hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢
    · exact (hxy rfl).elim
    · exact hmk_c0 (by simp [B]) hw0u hw0v h_uv h_uw h_vw
    · exact hmk_a0 (by simp [B]) huv.symm hx2v.symm h_ux2 h_uv h_x2v
    · exact hmk_c0 (by simp [B]) hx2u hxy_ne h_uy2 h_ux2 h_y2x2
    · exact hmk_a0 (by simp [B]) hy2u hyw_ne h_uw h_uy2 h_wy2
    · exact hmk_c0 (by simp [B]) hw0v hw0u h_vu h_vw h_uw
    · exact (hxy rfl).elim
    · exact hmk_c0 (by simp [B]) hy2v hxy_ne.symm h_vx2 h_vy2 h_x2y2
    · exact hmk_a0 (by simp [B]) huv hy2u.symm h_vy2 h_vu h_y2u
    · exact hmk_a0 (by simp [B]) hx2v hxw_ne h_vw h_vx2 h_wx2
    · exact hmk_a0 (by simp [B]) huv.symm hx2v.symm h_ux2 h_uv h_x2v |> fun _ =>
        hmk_a0 (by simp [B]) hx2v.symm huv.symm h_x2u h_x2v h_uv
    · exact hmk_c0 (by simp [B]) hxy_ne.symm hy2v h_x2v h_x2y2 h_vy2
    · exact (hxy rfl).elim
    · exact hmk_a0 (by simp [B]) hxw_ne.symm hyw_ne.symm h_x2y2 h_x2w h_y2w
    · exact hmk_c0 (by simp [B]) hx2u.symm hw0u.symm h_x2w h_x2u h_wu
    · exact hmk_c0 (by simp [B]) hxy_ne hx2u h_y2u h_y2x2 h_ux2
    · exact hmk_a0 (by simp [B]) hy2u.symm huv h_y2v h_y2u h_vu
    · exact hmk_a0 (by simp [B]) hyw_ne.symm hxw_ne.symm h_y2x2 h_y2w h_x2w
    · exact (hxy rfl).elim
    · exact hmk_c0 (by simp [B]) hy2v.symm hw0v.symm h_y2w h_y2v h_wv
    · exact hmk_a0 (by simp [B]) hyw_ne hy2u h_wu h_wy2 h_uy2
    · exact hmk_a0 (by simp [B]) hxw_ne hx2v h_wv h_wx2 h_vx2
    · exact hmk_c0 (by simp [B]) hw0u.symm hx2u.symm h_wx2 h_wu h_x2u
    · exact hmk_c0 (by simp [B]) hw0v.symm hy2v.symm h_wy2 h_wv h_y2v
    · exact (hxy rfl).elim
  have hdiff_out : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ∀ w : Fin n, w ∉ B → c.color x w ≠ c.color y w := by
    intro x hx y hy hxy w hw heq
    rcases hcherry_in_B x hx y hy hxy with ⟨z, hzB, hzx, hzy, hzeq, _, _⟩
    have hm1 := t2_mono_eq_one c hr hm hn hno hxy
    rcases Finset.card_eq_one.mp hm1 with ⟨q, hq⟩
    have hw_q : w = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun h => hw (h ▸ hx), fun h => hw (h ▸ hy), heq⟩)
    have hz_q : z = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hzx, hzy, hzeq⟩)
    exact hw (hw_q.trans hz_q.symm ▸ hzB)
  refine ⟨a0, B, ha0_ne, hB_card, by simp [B], by simp [B], hclosed, hmem_col, hout_ne, hdiff_out, ?_, ?_⟩
  · intro x hx y hy hxy hc
    rcases hcherry_in_B x hx y hy hxy with ⟨z, hzB, hzx, hzy, hzeq, hc0_imp, _⟩
    exact ⟨z, hzB, hzx, hzy, hc0_imp hc, hzeq.symm.trans (hc0_imp hc)⟩
  · intro x hx y hy hxy ha
    rcases hcherry_in_B x hx y hy hxy with ⟨z, hzB, hzx, hzy, hzeq, _, ha0_imp⟩
    exact ⟨z, hzB, hzx, hzy, ha0_imp ha, hzeq.symm.trans (ha0_imp ha)⟩

/-- Every connected component of the color-`c0` graph has exact cardinality `5`. -/
lemma t2_Gcol_cc_card_five {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) (c0 : Fin m)
    (C : (SimpleGraph.mk (fun x y : Fin n => x ≠ y ∧ c.color x y = c0)
      ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rw [c.symm]; exact h2⟩⟩
      ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩).ConnectedComponent) :
    C.supp.toFinset.card = 5 := by
  classical
  let G0 : SimpleGraph (Fin n) := {
    Adj := fun x y => x ≠ y ∧ c.color x y = c0
    symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rw [c.symm]; exact h2⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩
  }
  rcases C.exists_rep with ⟨u, hu⟩
  rcases Finset.card_pos.mp (by rw [c.card_colorNeighbors u c0]; decide) with ⟨v, hv⟩
  have huv : u ≠ v := (BalancedColoring.mem_colorNeighbors.mp hv).1.symm
  have hcol : c.color u v = c0 := (BalancedColoring.mem_colorNeighbors.mp hv).2
  rcases t2_K5_block c hr hm hn hno huv with ⟨a0, B, _, hB5, huB, _, hcl, _, _, _, _, _⟩
  rw [hcol] at hcl
  have hsub1 : C.supp.toFinset ⊆ B := by
    intro x hx
    have hreach : G0.Reachable u x := by
      have hx' : G0.connectedComponentMk x = C :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp (Set.mem_toFinset.mp hx)
      exact SimpleGraph.ConnectedComponent.exact (hu.trans hx'.symm)
    rcases hreach with ⟨p⟩
    have hwalk : ∀ {a b : Fin n}, G0.Walk a b → a ∈ B → b ∈ B := by
      intro a b q
      induction q with
      | nil => exact id
      | @cons a b d hab _ ih => exact fun ha => ih (hcl a ha b hab.1.symm (Or.inl hab.2))
    exact hwalk p huB
  have hcl_C : ∀ a ∈ C.supp.toFinset, ∀ b : Fin n, b ≠ a → c.color a b = c0 → b ∈ C.supp.toFinset := by
    intro a ha b hba hcb
    have hCa : G0.connectedComponentMk a = C :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C a).mp (Set.mem_toFinset.mp ha)
    refine Set.mem_toFinset.mpr ((SimpleGraph.ConnectedComponent.mem_supp_iff C b).mpr ?_)
    rw [← hCa]
    exact SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons ⟨hba, c.symm b a ▸ hcb⟩ .nil⟩
  have hC_ge3 : 3 ≤ C.supp.toFinset.card := by
    rcases Finset.card_eq_two.mp (c.card_colorNeighbors u c0) with ⟨y1, y2, hy12, hy_eq⟩
    have hm1 : y1 ∈ c.colorNeighbors u c0 := by rw [hy_eq]; simp
    have hm2 : y2 ∈ c.colorNeighbors u c0 := by rw [hy_eq]; simp
    have hsub3 : ({u, y1, y2} : Finset (Fin n)) ⊆ C.supp.toFinset := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact Set.mem_toFinset.mpr hu
      · rw [hx]; exact hcl_C u (Set.mem_toFinset.mpr hu) y1
          (BalancedColoring.mem_colorNeighbors.mp hm1).1
          (BalancedColoring.mem_colorNeighbors.mp hm1).2
      · rw [hx]; exact hcl_C u (Set.mem_toFinset.mpr hu) y2
          (BalancedColoring.mem_colorNeighbors.mp hm2).1
          (BalancedColoring.mem_colorNeighbors.mp hm2).2
    have hc3 : ({u, y1, y2} : Finset (Fin n)).card = 3 := by
      simp [hy12, (BalancedColoring.mem_colorNeighbors.mp hm1).1.symm,
        (BalancedColoring.mem_colorNeighbors.mp hm2).1.symm]
    exact hc3 ▸ Finset.card_le_card hsub3
  have hC_le5 : C.supp.toFinset.card ≤ 5 := hB5 ▸ Finset.card_le_card hsub1
  have hC_ge5 : 5 ≤ C.supp.toFinset.card := by
    by_contra hlt5
    have hrem_pos : 1 ≤ (B \ C.supp.toFinset).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; omega
    have hrem_le2 : (B \ C.supp.toFinset).card ≤ 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1]; omega
    rcases Finset.card_pos.mp hrem_pos with ⟨z, hz⟩
    have hzB : z ∈ B := (Finset.mem_sdiff.mp hz).1
    have hzC : z ∉ C.supp.toFinset := (Finset.mem_sdiff.mp hz).2
    have hz_sub : c.colorNeighbors z c0 ⊆ B \ C.supp.toFinset := by
      intro y hy
      exact Finset.mem_sdiff.mpr
        ⟨hcl z hzB y (BalancedColoring.mem_colorNeighbors.mp hy).1 (Or.inl (BalancedColoring.mem_colorNeighbors.mp hy).2),
         fun hyC => hzC (hcl_C y hyC z (BalancedColoring.mem_colorNeighbors.mp hy).1.symm
           (c.symm y z ▸ (BalancedColoring.mem_colorNeighbors.mp hy).2))⟩
    have hrem2 : (B \ C.supp.toFinset).card = 2 := by
      have := Finset.card_le_card hz_sub; rw [c.card_colorNeighbors] at this; omega
    rcases Finset.card_eq_two.mp hrem2 with ⟨z1, z2, _, hz_pair⟩
    have hz1B : z1 ∈ B := (Finset.mem_sdiff.mp (by rw [hz_pair]; simp)).1
    have hz1C : z1 ∉ C.supp.toFinset := (Finset.mem_sdiff.mp (by rw [hz_pair]; simp)).2
    have hz1_sub : c.colorNeighbors z1 c0 ⊆ ({z2} : Finset (Fin n)) := by
      intro y hy
      have hne1 : y ≠ z1 := (BalancedColoring.mem_colorNeighbors.mp hy).1
      have hcol1 : c.color z1 y = c0 := (BalancedColoring.mem_colorNeighbors.mp hy).2
      have hy_rem : y ∈ B \ C.supp.toFinset := Finset.mem_sdiff.mpr
        ⟨hcl z1 hz1B y hne1 (Or.inl hcol1),
         fun hyC => hz1C (hcl_C y hyC z1 hne1.symm ((c.symm y z1).trans hcol1))⟩
      rw [hz_pair] at hy_rem
      simp only [mem_insert, mem_singleton] at hy_rem ⊢
      exact hy_rem.resolve_left hne1
    have := Finset.card_le_card hz1_sub
    rw [c.card_colorNeighbors, Finset.card_singleton] at this; omega
  exact le_antisymm hC_le5 hC_ge5

/-! ### Section 2: Pair Triple-Partition Bijection API -/

private lemma triple_eq_of_mem {m : ℕ} {𝒯 : Finset (Finset (Fin m))}
    (hdisj : (𝒯 : Set (Finset (Fin m))).PairwiseDisjoint id)
    {T1 T2 : Finset (Fin m)} {a : Fin m}
    (h1 : T1 ∈ 𝒯) (h2 : T2 ∈ 𝒯) (ha1 : a ∈ T1) (ha2 : a ∈ T2) :
    T1 = T2 := by
  by_contra hne
  exact Finset.disjoint_left.mp (hdisj h1 h2 hne) ha1 ha2

/-- Exact `K_1({a0}) ⊔ (r - 1) K_3` triple-partition API anchored to a `K_5`-block `B`. -/
private lemma t2_pair_triples {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r))
    {u v : Fin n} (huv : u ≠ v) {c0 a0 : Fin m} {B : Finset (Fin n)}
    (hcuv : c.color u v = c0) (_ha0_ne : a0 ≠ c0) (huB : u ∈ B) (hvB : v ∈ B)
    (hmem_col : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → c.color x y = c0 ∨ c.color x y = a0)
    (hout_ne : ∀ x ∈ B, ∀ w : Fin n, w ∉ B → c.color x w ≠ c0 ∧ c.color x w ≠ a0)
    (hcherry_a0 : ∃ w0 ∈ B, w0 ≠ u ∧ w0 ≠ v ∧ c.color u w0 = a0 ∧ c.color v w0 = a0) :
    ∃ 𝒯 : Finset (Finset (Fin m)),
      (𝒯 : Set (Finset (Fin m))).PairwiseDisjoint id ∧
      𝒯.card = r - 1 ∧
      (∀ T ∈ 𝒯, T.card = 3 ∧ c0 ∉ T ∧ a0 ∉ T) ∧
      𝒯.biUnion id = (Finset.univ.erase c0).erase a0 ∧
      (∀ w : Fin n, w ∉ B → ∃ T ∈ 𝒯, c.color u w ∈ T ∧ c.color v w ∈ T) ∧
      (∀ T ∈ 𝒯, ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
        ∃ w : Fin n, w ∉ B ∧ c.color u w = a ∧ c.color v w = b) := by
  classical
  have hm1 := t2_mono_eq_one c hr hm hn hno huv
  rcases book_3r_minus_1_low_mono_K1_triples c hr hm (by decide) hno huv (by omega) with
    ⟨a0', 𝒯, ha0'_ne, hdisj, hcard, hTprop, hcov, hmono_ge1, _, hpair_T⟩
  rcases hcherry_a0 with ⟨w0, _, hw0u, hw0v, hcuw0, hcvw0⟩
  rcases Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 1) hmono_ge1) with ⟨w0', hw0'⟩
  rcases (Finset.mem_filter.mp hw0').2 with ⟨hw0'u, hw0'v, hcuw0', hcvw0'⟩
  have hw_eq : w0' = w0 := by
    rcases Finset.card_eq_one.mp hm1 with ⟨z, hz⟩
    have h1 : w0' = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw0'u, hw0'v, hcuw0'.trans hcvw0'.symm⟩)
    have h2 : w0 = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hw0u, hw0v, hcuw0.trans hcvw0.symm⟩)
    exact h1.trans h2.symm
  have ha0'_eq : a0' = a0 := by rw [← hcuw0', hw_eq, hcuw0]
  rw [hcuv] at hTprop hcov hpair_T
  rw [ha0'_eq] at hTprop hcov hpair_T
  have hw_in_T : ∀ w : Fin n, w ∉ B → ∃ T ∈ 𝒯, c.color u w ∈ T ∧ c.color v w ∈ T := by
    intro w hwB
    have hwu : w ≠ u := fun h => hwB (h ▸ huB)
    have hwv : w ≠ v := fun h => hwB (h ▸ hvB)
    exact hpair_T w hwu hwv (hout_ne u huB w hwB).1 (hout_ne v hvB w hwB).1
      (hout_ne u huB w hwB).2 (hout_ne v hvB w hwB).2
  have hex_w : ∀ T ∈ 𝒯, ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      ∃ w : Fin n, w ∉ B ∧ c.color u w = a ∧ c.color v w = b := by
    intro T hT a haT b hbT hab
    rcases Finset.card_eq_two.mp (c.card_colorNeighbors u a) with ⟨w1, w2, hw12, hw_eq_set⟩
    have hm1' : w1 ∈ c.colorNeighbors u a := by rw [hw_eq_set]; simp
    have hm2' : w2 ∈ c.colorNeighbors u a := by rw [hw_eq_set]; simp
    have hw1u := (BalancedColoring.mem_colorNeighbors.mp hm1').1
    have hw2u := (BalancedColoring.mem_colorNeighbors.mp hm2').1
    have hcu1 := (BalancedColoring.mem_colorNeighbors.mp hm1').2
    have hcu2 := (BalancedColoring.mem_colorNeighbors.mp hm2').2
    have ha_ne_c0 : a ≠ c0 := fun h => (hTprop T hT).2.1 (h ▸ haT)
    have ha_ne_a0 : a ≠ a0 := fun h => (hTprop T hT).2.2 (h ▸ haT)
    have hw1_nB : w1 ∉ B := fun hB => by
      rcases hmem_col u huB w1 hB hw1u.symm with hc | ha
      · exact ha_ne_c0 (hcu1.symm.trans hc)
      · exact ha_ne_a0 (hcu1.symm.trans ha)
    have hw2_nB : w2 ∉ B := fun hB => by
      rcases hmem_col u huB w2 hB hw2u.symm with hc | ha
      · exact ha_ne_c0 (hcu2.symm.trans hc)
      · exact ha_ne_a0 (hcu2.symm.trans ha)
    have hcv_mem : ∀ w : Fin n, w ∉ B → c.color u w = a → c.color v w ∈ T.erase a := by
      intro w hwB hcw
      rcases hw_in_T w hwB with ⟨T', hT', huT', hvT'⟩
      have hTeq : T' = T := triple_eq_of_mem hdisj hT' hT (hcw ▸ huT') haT
      subst hTeq
      have hne_va : c.color v w ≠ a := by
        intro heq
        have hw0_eq : w = w0 := by
          rcases Finset.card_eq_one.mp hm1 with ⟨z, hz⟩
          have h1 : w = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, fun h => hwB (h ▸ huB), fun h => hwB (h ▸ hvB), hcw.trans heq.symm⟩)
          have h2 : w0 = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hw0u, hw0v, hcuw0.trans hcvw0.symm⟩)
          exact h1.trans h2.symm
        exact ha_ne_a0 (hcw.symm.trans (hw0_eq ▸ hcuw0))
      exact Finset.mem_erase.mpr ⟨hne_va, hvT'⟩
    have hv1_mem := hcv_mem w1 hw1_nB hcu1
    have hv2_mem := hcv_mem w2 hw2_nB hcu2
    have hcv_ne : c.color v w1 ≠ c.color v w2 := by
      intro heq
      have hm1_w := t2_mono_eq_one c hr hm hn hno hw12
      rcases Finset.card_eq_one.mp hm1_w with ⟨z, hz⟩
      have h1 : u = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hw1u.symm, hw2u.symm, (c.symm w1 u).trans (hcu1.trans (hcu2.symm.trans (c.symm u w2)))⟩)
      have h2 : v = z := Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun h => hw1_nB (h ▸ hvB), fun h => hw2_nB (h ▸ hvB),
          (c.symm w1 v).trans (heq.trans (c.symm v w2))⟩)
      exact huv (h1.trans h2.symm)
    have hpair_eq : ({c.color v w1, c.color v w2} : Finset (Fin m)) = T.erase a :=
      Finset.eq_of_subset_of_card_le
        (fun x hx => by simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        (by rw [Finset.card_pair hcv_ne, Finset.card_erase_of_mem haT, (hTprop T hT).1])
    have hb_in : b ∈ ({c.color v w1, c.color v w2} : Finset (Fin m)) := by
      rw [hpair_eq]; exact Finset.mem_erase.mpr ⟨hab.symm, hbT⟩
    simp only [mem_insert, mem_singleton] at hb_in
    rcases hb_in with hb1 | hb2
    · exact ⟨w1, hw1_nB, hcu1, hb1.symm⟩
    · exact ⟨w2, hw2_nB, hcu2, hb2.symm⟩
  exact ⟨𝒯, hdisj, hcard, hTprop, hcov, hw_in_T, hex_w⟩

/-! ### Section 3: Main Refutation (`5 ∣ 18`) via Overlap-2 Killer, Zero-Overlap & `AG(2,3)` Closure -/

/-- **Main Theorem (`book_3r_minus_1_t2_impossible`):**
NO `B_r`-free balanced `(3r - 1)`-coloring of `K_{6r - 1}` (`t = 2`) exists for ANY `r >= 2`! -/
private theorem book_3r_minus_1_t2_impossible {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (hno : ¬ HasRainbow c (graphBook r)) :
    False := by
  classical
  have hm_pos : 0 < m := by omega
  have hn_pos : 0 < n := by omega
  let c0 : Fin m := ⟨0, hm_pos⟩
  let b1 : Fin n := ⟨0, hn_pos⟩
  -- Pick the two distinct `c0`-neighbors `b2, b3` of `b1`.
  rcases Finset.card_eq_two.mp (c.card_colorNeighbors b1 c0) with ⟨b2, b3, hb23, hN_b1⟩
  have hb2_m : b2 ∈ c.colorNeighbors b1 c0 := by rw [hN_b1]; simp
  have hb3_m : b3 ∈ c.colorNeighbors b1 c0 := by rw [hN_b1]; simp
  have hb12 : b1 ≠ b2 := (BalancedColoring.mem_colorNeighbors.mp hb2_m).1.symm
  have hb13 : b1 ≠ b3 := (BalancedColoring.mem_colorNeighbors.mp hb3_m).1.symm
  have hcb12 : c.color b1 b2 = c0 := (BalancedColoring.mem_colorNeighbors.mp hb2_m).2
  have hcb13 : c.color b1 b3 = c0 := (BalancedColoring.mem_colorNeighbors.mp hb3_m).2
  -- Build the exact `K_5`-block `B` around `(b1, b2)` containing `b1, b2, b3`.
  rcases t2_K5_block c hr hm hn hno hb12 with
    ⟨a0, B, ha0_ne, _, hb1B, hb2B, hB_cl, hB_col, hB_out_ne, hB_diff, hB_ch_c0, hB_ch_a0⟩
  rw [hcb12] at ha0_ne hB_cl hB_col hB_out_ne hB_ch_c0 hB_ch_a0
  have hb3B : b3 ∈ B := hB_cl b1 hb1B b3 hb13.symm (Or.inl hcb13)
  have hcb23 : c.color b2 b3 = a0 := by
    rcases hB_col b2 hb2B b3 hb3B hb23 with hc | ha
    · exact (t2_color_triangle_free c hr hm hn hno hb12 hb23 hb13 hcb12 hc hcb13).elim
    · exact ha
  let Rem : Finset (Fin m) := (Finset.univ.erase c0).erase a0
  -- Triple partitions for `(b1, b2)`, `(b1, b3)`, and `(b2, b3)`.
  rcases t2_pair_triples c hr hm hn hno hb12 hcb12 ha0_ne hb1B hb2B hB_col hB_out_ne
      (hB_ch_c0 b1 hb1B b2 hb2B hb12 hcb12) with
    ⟨𝒯12, hdj12, hcard12, hTp12, hcov12, hw12, hex12⟩
  rcases t2_pair_triples c hr hm hn hno hb13 hcb13 ha0_ne hb1B hb3B hB_col hB_out_ne
      (hB_ch_c0 b1 hb1B b3 hb3B hb13 hcb13) with
    ⟨𝒯13, hdj13, _, hTp13, hcov13, hw13, hex13⟩
  rcases t2_pair_triples c hr hm hn hno hb23 hcb23 ha0_ne.symm hb2B hb3B
      (fun x hx y hy hxy => (hB_col x hx y hy hxy).symm)
      (fun x hx w hw => (hB_out_ne x hx w hw).symm)
      (hB_ch_a0 b2 hb2B b3 hb3B hb23 hcb23) with
    ⟨𝒯23, hdj23, _, hTp23, hcov23, hw23, hex23⟩
  -- Helper: any vertex `w ∉ B₀` has `c(u,w) ∈ T ⇒ c(v,w) ∈ T`.
  have htri_in : ∀ (𝒯 : Finset (Finset (Fin m))) (B₀ : Finset (Fin n)) (u v : Fin n),
      (𝒯 : Set (Finset (Fin m))).PairwiseDisjoint id →
      (∀ w : Fin n, w ∉ B₀ → ∃ T ∈ 𝒯, c.color u w ∈ T ∧ c.color v w ∈ T) →
      ∀ {T : Finset (Fin m)} {w : Fin n}, T ∈ 𝒯 → w ∉ B₀ → c.color u w ∈ T → c.color v w ∈ T := by
    intro 𝒯 B₀ u v hdj hw T w hT hwB huT
    rcases hw w hwB with ⟨T', hT', huT', hvT'⟩
    rwa [triple_eq_of_mem hdj hT' hT huT' huT] at hvT'
  have hshare23 : ∀ {x y : Fin m}, (∃ w : Fin n, w ∉ B ∧ c.color b2 w = x ∧ c.color b3 w = y) →
      ∃ D ∈ 𝒯23, x ∈ D ∧ y ∈ D := by
    rintro x y ⟨w, hwB, h2, h3⟩
    rcases hw23 w hwB with ⟨D, hD, hxD, hyD⟩
    exact ⟨D, hD, h2 ▸ hxD, h3 ▸ hyD⟩
  have hcard_eq3_ins : ∀ {a b d : Fin m}, a ≠ b → a ≠ d → b ≠ d →
      ({a, b, d} : Finset (Fin m)).card = 3 := fun hab had hbd => by
    rw [Finset.card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨hab, had⟩),
        Finset.card_insert_of_notMem (by simp only [mem_singleton]; exact hbd),
        Finset.card_singleton]
  -- **Lemma A (Overlap-2 Killer):** No `T ∈ 𝒯12` and `T' ∈ 𝒯13` share exactly 2 elements.
  have hno_ov2 : ∀ T ∈ 𝒯12, ∀ T' ∈ 𝒯13, (T ∩ T').card ≠ 2 := by
    intro T hT T' hT' hov2
    rcases Finset.card_eq_two.mp hov2 with ⟨x, y, hxy, hI_eq⟩
    have hxI : x ∈ T ∩ T' := by rw [hI_eq]; simp
    have hyI : y ∈ T ∩ T' := by rw [hI_eq]; simp
    have hxT := (Finset.mem_inter.mp hxI).1; have hxT' := (Finset.mem_inter.mp hxI).2
    have hyT := (Finset.mem_inter.mp hyI).1; have hyT' := (Finset.mem_inter.mp hyI).2
    have hc1 : (T \ {x, y}).card = 1 := by
      have hsub : ({x, y} : Finset (Fin m)) ⊆ T := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, (hTp12 T hT).1, Finset.card_pair hxy]
    have hc1' : (T' \ {x, y}).card = 1 := by
      have hsub : ({x, y} : Finset (Fin m)) ⊆ T' := by
        intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, (hTp13 T' hT').1, Finset.card_pair hxy]
    rcases Finset.card_eq_one.mp hc1 with ⟨z1, hz1_eq⟩
    rcases Finset.card_eq_one.mp hc1' with ⟨z2, hz2_eq⟩
    have hz1_m : z1 ∈ T \ {x, y} := by rw [hz1_eq]; simp
    have hz2_m : z2 ∈ T' \ {x, y} := by rw [hz2_eq]; simp
    have hz1T : z1 ∈ T := (Finset.mem_sdiff.mp hz1_m).1
    have hz2T' : z2 ∈ T' := (Finset.mem_sdiff.mp hz2_m).1
    have hz1_ne : z1 ≠ x ∧ z1 ≠ y := by
      have := (Finset.mem_sdiff.mp hz1_m).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hz2_ne : z2 ≠ x ∧ z2 ≠ y := by
      have := (Finset.mem_sdiff.mp hz2_m).2; simp only [mem_insert, mem_singleton, not_or] at this; exact this
    have hz12 : z1 ≠ z2 := fun h => by
      have : z1 ∈ T ∩ T' := Finset.mem_inter.mpr ⟨hz1T, h ▸ hz2T'⟩
      rw [hI_eq] at this; simp only [mem_insert, mem_singleton] at this
      exact this.elim hz1_ne.1 hz1_ne.2
    have hT_eq : T = {x, y, z1} := (Finset.eq_of_subset_of_card_le
      (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
      (by rw [(hTp12 T hT).1, hcard_eq3_ins hxy hz1_ne.1.symm hz1_ne.2.symm])).symm
    have hT'_eq : T' = {x, y, z2} := (Finset.eq_of_subset_of_card_le
      (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
      (by rw [(hTp13 T' hT').1, hcard_eq3_ins hxy hz2_ne.1.symm hz2_ne.2.symm])).symm
    -- Realize `(x, y, z2)`, `(x, z1, y)`, and `(y, x, z2)`!
    rcases hex12 T hT x hxT y hyT hxy with ⟨w1, hw1B, h1_1, h1_2⟩
    rcases hex12 T hT x hxT z1 hz1T hz1_ne.1.symm with ⟨w2, hw2B, h2_1, h2_2⟩
    rcases hex12 T hT y hyT x hxT hxy.symm with ⟨w3, hw3B, h3_1, h3_2⟩
    have h1_3 : c.color b3 w1 = z2 := by
      have hm' : c.color b3 w1 ∈ T' := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hw1B (h1_1 ▸ hxT')
      rw [hT'_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      have hne_x : c.color b3 w1 ≠ x := h1_1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm w1 hw1B
      have hne_y : c.color b3 w1 ≠ y := h1_2 ▸ hB_diff b3 hb3B b2 hb2B hb23.symm w1 hw1B
      rcases hm' with h | h | h
      · exact (hne_x h).elim
      · exact (hne_y h).elim
      · exact h
    have h2_3 : c.color b3 w2 = y := by
      have hm' : c.color b3 w2 ∈ T' := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hw2B (h2_1 ▸ hxT')
      rw [hT'_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      have hne_x : c.color b3 w2 ≠ x := h2_1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm w2 hw2B
      have hw12_ne : w1 ≠ w2 := fun h => hz1_ne.2.symm (by rw [← h1_2, h, h2_2])
      have hne_z2 : c.color b3 w2 ≠ z2 := fun h => by
        have hm1 := t2_mono_eq_one c hr hm hn hno hw12_ne
        rcases Finset.card_eq_one.mp hm1 with ⟨q, hq⟩
        have hb1_q : b1 = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun he => hw1B (he ▸ hb1B), fun he => hw2B (he ▸ hb1B),
            (c.symm w1 b1).trans (h1_1.trans (h2_1.symm.trans (c.symm b1 w2)))⟩)
        have hb3_q : b3 = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun he => hw1B (he ▸ hb3B), fun he => hw2B (he ▸ hb3B),
            (c.symm w1 b3).trans (h1_3.trans (h.symm.trans (c.symm b3 w2)))⟩)
        exact hb13 (hb1_q.trans hb3_q.symm)
      rcases hm' with h | h | h
      · exact (hne_x h).elim
      · exact h
      · exact (hne_z2 h).elim
    have h3_3 : c.color b3 w3 = z2 := by
      have hm' : c.color b3 w3 ∈ T' := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hw3B (h3_1 ▸ hyT')
      rw [hT'_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      have hne_y : c.color b3 w3 ≠ y := h3_1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm w3 hw3B
      have hne_x : c.color b3 w3 ≠ x := h3_2 ▸ hB_diff b3 hb3B b2 hb2B hb23.symm w3 hw3B
      rcases hm' with h | h | h
      · exact (hne_x h).elim
      · exact (hne_y h).elim
      · exact h
    rcases hshare23 ⟨w1, hw1B, h1_2, h1_3⟩ with ⟨D1, hD1, hyD1, hz2D1⟩
    rcases hshare23 ⟨w2, hw2B, h2_2, h2_3⟩ with ⟨D2, hD2, hz1D2, hyD2⟩
    rcases hshare23 ⟨w3, hw3B, h3_2, h3_3⟩ with ⟨D3, hD3, hxD3, hz2D3⟩
    have hD21 : D2 = D1 := triple_eq_of_mem hdj23 hD2 hD1 hyD2 hyD1
    have hD31 : D3 = D1 := triple_eq_of_mem hdj23 hD3 hD1 hz2D3 hz2D1
    have h4sub : ({x, y, z1, z2} : Finset (Fin m)) ⊆ D1 := by
      intro a ha; simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl | rfl
      · exact hD31 ▸ hxD3
      · exact hyD1
      · exact hD21 ▸ hz1D2
      · exact hz2D1
    have h4card : ({x, y, z1, z2} : Finset (Fin m)).card = 4 := by
      simp [hxy, hz1_ne.1.symm, hz1_ne.2.symm, hz2_ne.1.symm, hz2_ne.2.symm, hz12]
    have hle := Finset.card_le_card h4sub
    rw [h4card, (hTp23 D1 hD1).1] at hle; omega
  -- **Zero-Overlap Theorem:** No triple belongs to both `𝒯12` and `𝒯13`.
  have hno_same : ∀ T ∈ 𝒯12, T ∉ 𝒯13 := by
    intro T hT hT'
    have hT_card := (hTp12 T hT).1
    rcases Finset.card_eq_three.mp hT_card with ⟨z, x, y, hzx, hzy, hxy, hT_eq⟩
    have hzT : z ∈ T := by rw [hT_eq]; simp
    have hxT : x ∈ T := by rw [hT_eq]; simp
    have hyT : y ∈ T := by rw [hT_eq]; simp
    have hz_ne_c0 : z ≠ c0 := fun h => (hTp12 T hT).2.1 (h ▸ hzT)
    have hz_ne_a0 : z ≠ a0 := fun h => (hTp12 T hT).2.2 (h ▸ hzT)
    have hx_ne_c0 : x ≠ c0 := fun h => (hTp12 T hT).2.1 (h ▸ hxT)
    have hy_ne_c0 : y ≠ c0 := fun h => (hTp12 T hT).2.1 (h ▸ hyT)
    rcases hex12 T hT z hzT x hxT hzx with ⟨w1, hw1B, hcw1_1, hcw1_2⟩
    rcases hex12 T hT z hzT y hyT hzy with ⟨w2, hw2B, hcw2_1, hcw2_2⟩
    have hw12_ne : w1 ≠ w2 := fun h => hxy (by rw [← hcw1_2, h, hcw2_2])
    have hw1_b1 : w1 ≠ b1 := fun h => hw1B (h ▸ hb1B)
    have hw2_b1 : w2 ≠ b1 := fun h => hw2B (h ▸ hb1B)
    have hcw1_3 : c.color b3 w1 = y := by
      have hm' : c.color b3 w1 ∈ T := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hw1B (hcw1_1 ▸ hzT)
      rw [hT_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      rcases hm' with h | h | h
      · exact (hB_diff b3 hb3B b1 hb1B hb13.symm w1 hw1B (h.trans hcw1_1.symm)).elim
      · exact (hB_diff b3 hb3B b2 hb2B hb23.symm w1 hw1B (h.trans hcw1_2.symm)).elim
      · exact h
    have hcw2_3 : c.color b3 w2 = x := by
      have hm' : c.color b3 w2 ∈ T := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hw2B (hcw2_1 ▸ hzT)
      rw [hT_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      rcases hm' with h | h | h
      · exact (hB_diff b3 hb3B b1 hb1B hb13.symm w2 hw2B (h.trans hcw2_1.symm)).elim
      · exact h
      · exact (hB_diff b3 hb3B b2 hb2B hb23.symm w2 hw2B (h.trans hcw2_2.symm)).elim
    -- Build `K_5`-block `B'` around `(b1, w1)` (colors `{z, z'}`), containing `w2`.
    rcases t2_K5_block c hr hm hn hno hw1_b1.symm with
      ⟨z', B', hz'_ne, _, hb1B', hw1B', hB'_cl, hB'_col, hB'_out_ne, hB'_diff, hB'_ch_z, _⟩
    rw [hcw1_1] at hz'_ne hB'_cl hB'_col hB'_out_ne hB'_ch_z
    have hw2B' : w2 ∈ B' := hB'_cl b1 hb1B' w2 hw2_b1 (Or.inl hcw2_1)
    have hz'_ne_c0' : z' ≠ c0 := fun hz_eq => by
      have hb2B' : b2 ∈ B' := hB'_cl b1 hb1B' b2 hb12.symm (Or.inr (hcb12.trans hz_eq.symm))
      have hb3B' : b3 ∈ B' := hB'_cl b1 hb1B' b3 hb13.symm (Or.inr (hcb13.trans hz_eq.symm))
      rcases hB'_col b2 hb2B' b3 hb3B' hb23 with hc23 | ha23
      · exact hz_ne_a0 (hc23.symm.trans hcb23)
      · exact ha0_ne (hcb23.symm.trans (ha23.trans hz_eq))
    have hb2_nB' : b2 ∉ B' := fun h2B' => by
      rcases hB'_col b1 hb1B' b2 h2B' hb12 with hc | ha
      · exact hz_ne_c0 (hc.symm.trans hcb12)
      · exact hz'_ne_c0' (ha.symm.trans hcb12)
    have hb3_nB' : b3 ∉ B' := fun h3B' => by
      rcases hB'_col b1 hb1B' b3 h3B' hb13 with hc | ha
      · exact hz_ne_c0 (hc.symm.trans hcb13)
      · exact hz'_ne_c0' (ha.symm.trans hcb13)
    -- Triple partitions for `(b1, w1)` and `(b1, w2)` (sharing block `B'` and colors `{z, z'}`).
    have hch_b1w1 := hB'_ch_z b1 hb1B' w1 hw1B' hw1_b1.symm hcw1_1
    rcases t2_pair_triples c hr hm hn hno hw1_b1.symm hcw1_1 hz'_ne hb1B' hw1B' hB'_col hB'_out_ne hch_b1w1 with
      ⟨𝒯w1, hdj_w1, _, hTp_w1, _, hw_w1, hex_w1⟩
    rcases t2_pair_triples c hr hm hn hno hw2_b1.symm hcw2_1 hz'_ne hb1B' hw2B' hB'_col hB'_out_ne
        (hB'_ch_z b1 hb1B' w2 hw2B' hw2_b1.symm hcw2_1) with
      ⟨𝒯w2, hdj_w2, _, hTp_w2, _, hw_w2, _⟩
    -- Both `𝒯w1` and `𝒯w2` contain the triple `S = {c0, x, y}`!
    rcases hw_w1 b2 hb2_nB' with ⟨S1, hS1, hc0_S1, hx_S1⟩
    rw [hcb12] at hc0_S1
    have hy_S1 : y ∈ S1 := by
      rcases hw_w1 b3 hb3_nB' with ⟨S1', hS1', hc0_S1', hy_S1'⟩
      rw [hcb13] at hc0_S1'
      rw [c.symm w1 b3, hcw1_3] at hy_S1'
      rwa [triple_eq_of_mem hdj_w1 hS1' hS1 hc0_S1' hc0_S1] at hy_S1'
    have hS1_eq : S1 = {c0, x, y} := by
      rw [c.symm w1 b2, hcw1_2] at hx_S1
      exact (Finset.eq_of_subset_of_card_le
        (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
        (by rw [(hTp_w1 S1 hS1).1, hcard_eq3_ins hx_ne_c0.symm hy_ne_c0.symm hxy])).symm
    rcases hw_w2 b2 hb2_nB' with ⟨S2, hS2, hc0_S2, hy_S2⟩
    rw [hcb12] at hc0_S2
    have hx_S2 : x ∈ S2 := by
      rcases hw_w2 b3 hb3_nB' with ⟨S2', hS2', hc0_S2', hx_S2'⟩
      rw [hcb13] at hc0_S2'
      rw [c.symm w2 b3, hcw2_3] at hx_S2'
      rwa [triple_eq_of_mem hdj_w2 hS2' hS2 hc0_S2' hc0_S2] at hx_S2'
    have hS2_eq : S2 = {c0, x, y} := by
      rw [c.symm w2 b2, hcw2_2] at hy_S2
      exact (Finset.eq_of_subset_of_card_le
        (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
        (by rw [(hTp_w2 S2 hS2).1, hcard_eq3_ins hx_ne_c0.symm hy_ne_c0.symm hxy])).symm
    -- Pick `q1 ∉ B'` with `c(b1, q1) = x` and `c(w1, q1) = c0`!
    have hx_S1' : x ∈ S1 := by rw [hS1_eq]; simp
    have hc0_S1' : c0 ∈ S1 := by rw [hS1_eq]; simp
    rcases hex_w1 S1 hS1 x hx_S1' c0 hc0_S1' hx_ne_c0 with ⟨q1, hq1_nB', hc_b1q1, hc_w1q1⟩
    have hq1_nB : q1 ∉ B := fun hB => by
      rcases hB_col b1 hb1B q1 hB (fun h => hq1_nB' (h ▸ hb1B')) with hc | ha
      · exact hx_ne_c0 (hc_b1q1.symm.trans hc)
      · exact (hTp12 T hT).2.2 (by rw [← hc_b1q1, ha] at hxT; exact hxT)
    -- `c(w2, q1) = y` (from `S2 = {c0, x, y}` and `w1, w2 ∈ B'`).
    have hc_w2q1 : c.color w2 q1 = y := by
      have hm' : c.color w2 q1 ∈ S2 := htri_in 𝒯w2 B' b1 w2 hdj_w2 hw_w2 hS2 hq1_nB'
        (by rw [hS2_eq, hc_b1q1]; simp)
      rw [hS2_eq] at hm'; simp only [mem_insert, mem_singleton] at hm'
      rcases hm' with h | h | h
      · exact (hB'_diff w2 hw2B' w1 hw1B' hw12_ne.symm q1 hq1_nB' (h.trans hc_w1q1.symm)).elim
      · exact (hB'_diff w2 hw2B' b1 hb1B' hw2_b1 q1 hq1_nB' (h.trans hc_b1q1.symm)).elim
      · exact h
    -- `{c(b2, q1), c(b3, q1)}` inside `T = {z, x, y}` forces either `c(b2, q1) = y` or `c(b3, q1) = y`!
    have hcb2q1_T : c.color b2 q1 ∈ T := htri_in 𝒯12 B b1 b2 hdj12 hw12 hT hq1_nB (hc_b1q1 ▸ hxT)
    have hcb3q1_T : c.color b3 q1 ∈ T := htri_in 𝒯13 B b1 b3 hdj13 hw13 hT' hq1_nB (hc_b1q1 ▸ hxT)
    have hcb2q1_ne_x : c.color b2 q1 ≠ x := hc_b1q1 ▸ hB_diff b2 hb2B b1 hb1B hb12.symm q1 hq1_nB
    have hcb3q1_ne_x : c.color b3 q1 ≠ x := hc_b1q1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm q1 hq1_nB
    have hcb23_q1_ne : c.color b2 q1 ≠ c.color b3 q1 := hB_diff b2 hb2B b3 hb3B hb23 q1 hq1_nB
    have h_or_y : c.color b2 q1 = y ∨ c.color b3 q1 = y := by
      rw [hT_eq] at hcb2q1_T hcb3q1_T; simp only [mem_insert, mem_singleton] at hcb2q1_T hcb3q1_T
      rcases hcb2q1_T with h2 | h2 | h2
      · rcases hcb3q1_T with h3 | h3 | h3
        · exact (hcb23_q1_ne (h2.trans h3.symm)).elim
        · exact (hcb3q1_ne_x h3).elim
        · exact Or.inr h3
      · exact (hcb2q1_ne_x h2).elim
      · exact Or.inl h2
    rcases h_or_y with h2y | h3y
    · -- Case A: `(b2, w2, q1)` is a monochromatic `y`-triangle!
      have hw2_q1 : w2 ≠ q1 := fun h => hq1_nB' (h ▸ hw2B')
      have hb2_w2 : b2 ≠ w2 := fun h => hw2B (h ▸ hb2B)
      have hb2_q1 : b2 ≠ q1 := fun h => hq1_nB (h ▸ hb2B)
      exact t2_color_triangle_free c hr hm hn hno hb2_w2 hw2_q1 hb2_q1 hcw2_2 hc_w2q1 h2y
    · -- Case B: `b3` is the mono cherry of `(w1, q1)` (color `c0`), forcing `w1 ∈ B` via 2 `c0`-steps!
      have hw1_q1 : w1 ≠ q1 := fun h => hq1_nB' (h ▸ hw1B')
      rcases t2_K5_block c hr hm hn hno hw1_q1 with
        ⟨a'', B'', _, _, hw1B'', hq1B'', _, _, _, _, hB''_ch_c0, hB''_ch_a''⟩
      rw [hc_w1q1] at hB''_ch_c0 hB''_ch_a''
      rcases hB''_ch_c0 w1 hw1B'' q1 hq1B'' hw1_q1 hc_w1q1 with ⟨z'', hz''B'', hz''w1, hz''q1, hcw1z'', hcq1z''⟩
      have hb3_eq_z'' : b3 = z'' := by
        have hm1 := t2_mono_eq_one c hr hm hn hno hw1_q1
        rcases Finset.card_eq_one.mp hm1 with ⟨q, hq⟩
        have h1 : b3 = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun h => hw1B (h ▸ hb3B), fun h => hq1_nB (h ▸ hb3B),
            (c.symm w1 b3).trans (hcw1_3.trans (h3y.symm.trans (c.symm b3 q1)))⟩)
        have h2 : z'' = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hz''w1, hz''q1, hcw1z''.trans hcq1z''.symm⟩)
        exact h1.trans h2.symm
      have hb3B'' : b3 ∈ B'' := hb3_eq_z'' ▸ hz''B''
      have hc_w1b3_a'' : c.color w1 b3 = a'' := hb3_eq_z'' ▸ hcw1z''
      rcases hB''_ch_a'' w1 hw1B'' b3 hb3B'' (fun h => hw1B (h ▸ hb3B)) hc_w1b3_a'' with
        ⟨u, _, huw1, hub3, hcw1u, hcb3u⟩
      have huB : u ∈ B := hB_cl b3 hb3B u hub3 (Or.inl hcb3u)
      have hw1_in_B : w1 ∈ B := hB_cl u huB w1 huw1.symm (Or.inl (c.symm u w1 ▸ hcw1u))
      exact hw1B hw1_in_B
  -- **Lemma B (9-Color `AG(2, 3)` Closure):** Pick any `T0 ∈ 𝒯12`, construct closed `Q` of card `9`.
  have hT0_ex : 𝒯12.Nonempty := Finset.card_pos.mp (by omega)
  rcases hT0_ex with ⟨T0, hT0⟩
  rcases Finset.card_eq_three.mp (hTp12 T0 hT0).1 with ⟨x0, x1, x2, hx01, hx02, hx12, hT0_eq⟩
  have hx0_T0 : x0 ∈ T0 := by rw [hT0_eq]; simp
  have hx1_T0 : x1 ∈ T0 := by rw [hT0_eq]; simp
  have hx2_T0 : x2 ∈ T0 := by rw [hT0_eq]; simp
  have hx_rem : ∀ z ∈ T0, z ∈ 𝒯13.biUnion id := fun z hz => by
    rw [hcov13, ← hcov12]; exact Finset.mem_biUnion.mpr ⟨T0, hT0, hz⟩
  rcases Finset.mem_biUnion.mp (hx_rem x0 hx0_T0) with ⟨A0, hA0, hx0_A0⟩
  rcases Finset.mem_biUnion.mp (hx_rem x1 hx1_T0) with ⟨A1, hA1, hx1_A1⟩
  rcases Finset.mem_biUnion.mp (hx_rem x2 hx2_T0) with ⟨A2, hA2, hx2_A2⟩
  have hinter_eq1 : ∀ {z : Fin m} {A : Finset (Fin m)}, z ∈ T0 → A ∈ 𝒯13 → z ∈ A → T0 ∩ A = {z} := by
    intro z A hzT hA hzA
    have hcard_pos : 1 ≤ (T0 ∩ A).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzT, hzA⟩⟩
    have hcard_le3 : (T0 ∩ A).card ≤ 3 := (Finset.card_le_card Finset.inter_subset_left).trans_eq (hTp12 T0 hT0).1
    have hne2 : (T0 ∩ A).card ≠ 2 := hno_ov2 T0 hT0 A hA
    have hne3 : (T0 ∩ A).card ≠ 3 := fun h3 => by
      have heq1 : T0 ∩ A = T0 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, (hTp12 T0 hT0).1])
      have heq2 : T0 ∩ A = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, (hTp13 A hA).1])
      exact hno_same T0 hT0 ((heq1.symm.trans heq2) ▸ hA)
    have hc1 : (T0 ∩ A).card = 1 := by omega
    rcases Finset.card_eq_one.mp hc1 with ⟨z', hz'⟩
    have : z = z' := Finset.mem_singleton.mp (hz' ▸ Finset.mem_inter.mpr ⟨hzT, hzA⟩)
    exact this ▸ hz'
  have hA0_ne_A1 : A0 ≠ A1 := fun h => by
    have : x1 ∈ T0 ∩ A0 := Finset.mem_inter.mpr ⟨hx1_T0, h ▸ hx1_A1⟩
    rw [hinter_eq1 hx0_T0 hA0 hx0_A0] at this; exact hx01 (Finset.mem_singleton.mp this).symm
  have hA0_ne_A2 : A0 ≠ A2 := fun h => by
    have : x2 ∈ T0 ∩ A0 := Finset.mem_inter.mpr ⟨hx2_T0, h ▸ hx2_A2⟩
    rw [hinter_eq1 hx0_T0 hA0 hx0_A0] at this; exact hx02 (Finset.mem_singleton.mp this).symm
  have hA1_ne_A2 : A1 ≠ A2 := fun h => by
    have : x2 ∈ T0 ∩ A1 := Finset.mem_inter.mpr ⟨hx2_T0, h ▸ hx2_A2⟩
    rw [hinter_eq1 hx1_T0 hA1 hx1_A1] at this; exact hx12 (Finset.mem_singleton.mp this).symm
  have hpair_erase : ∀ {x : Fin m} {A : Finset (Fin m)}, A ∈ 𝒯13 → x ∈ A →
      ∃ p q : Fin m, p ≠ q ∧ x ≠ p ∧ x ≠ q ∧ A = {x, p, q} := by
    intro x A hA hxA
    have hc2 : (A.erase x).card = 2 := by rw [Finset.card_erase_of_mem hxA, (hTp13 A hA).1]
    rcases Finset.card_eq_two.mp hc2 with ⟨p, q, hpq, hpq_eq⟩
    have hp : p ∈ A.erase x := by rw [hpq_eq]; simp
    have hq : q ∈ A.erase x := by rw [hpq_eq]; simp
    refine ⟨p, q, hpq, (Finset.mem_erase.mp hp).1.symm, (Finset.mem_erase.mp hq).1.symm, ?_⟩
    ext a; simp only [mem_insert, mem_singleton]
    by_cases hax : a = x
    · simp [hax, hxA]
    · have : a ∈ A ↔ a ∈ A.erase x := ⟨fun ha => Finset.mem_erase.mpr ⟨hax, ha⟩, Finset.mem_of_mem_erase⟩
      rw [this, hpq_eq]; simp [hax]
  -- Pick vertices `u01, u02` (for `x0`), `u10, u12` (for `x1`), `u20, u21` (for `x2`) to orient `a1,a2, b1',b2', c1',c2'`!
  have horient : ∀ (x y z : Fin m) (A : Finset (Fin m)),
      x ∈ T0 → y ∈ T0 → z ∈ T0 → x ≠ y → x ≠ z → y ≠ z → A ∈ 𝒯13 → x ∈ A →
      ∃ (p q : Fin m) (w1 w2 : Fin n),
        p ≠ q ∧ x ≠ p ∧ x ≠ q ∧ A = {x, p, q} ∧
        w1 ∉ B ∧ w2 ∉ B ∧
        c.color b1 w1 = x ∧ c.color b2 w1 = y ∧ c.color b3 w1 = p ∧
        c.color b1 w2 = x ∧ c.color b2 w2 = z ∧ c.color b3 w2 = q := by
    intro x y z A hxT hyT hzT hxy hxz hyz hA hxA
    rcases hpair_erase hA hxA with ⟨p0, q0, hpq0, hxp0, hxq0, hA_eq⟩
    rcases hex12 T0 hT0 x hxT y hyT hxy with ⟨w1, hw1B, h1_1, h1_2⟩
    rcases hex12 T0 hT0 x hxT z hzT hxz with ⟨w2, hw2B, h2_1, h2_2⟩
    have hw12 : w1 ≠ w2 := fun h => hyz (by rw [← h1_2, h, h2_2])
    have h1_3_m : c.color b3 w1 ∈ A := htri_in 𝒯13 B b1 b3 hdj13 hw13 hA hw1B (h1_1 ▸ hxA)
    have h2_3_m : c.color b3 w2 ∈ A := htri_in 𝒯13 B b1 b3 hdj13 hw13 hA hw2B (h2_1 ▸ hxA)
    have h1_3_ne_x : c.color b3 w1 ≠ x := h1_1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm w1 hw1B
    have h2_3_ne_x : c.color b3 w2 ≠ x := h2_1 ▸ hB_diff b3 hb3B b1 hb1B hb13.symm w2 hw2B
    have h3_ne : c.color b3 w1 ≠ c.color b3 w2 := fun h => by
      have hm1 := t2_mono_eq_one c hr hm hn hno hw12
      rcases Finset.card_eq_one.mp hm1 with ⟨q, hq⟩
      have hb1_q : b1 = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun he => hw1B (he ▸ hb1B), fun he => hw2B (he ▸ hb1B),
          (c.symm w1 b1).trans (h1_1.trans (h2_1.symm.trans (c.symm b1 w2)))⟩)
      have hb3_q : b3 = q := Finset.mem_singleton.mp (hq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun he => hw1B (he ▸ hb3B), fun he => hw2B (he ▸ hb3B),
          (c.symm w1 b3).trans (h.trans (c.symm b3 w2))⟩)
      exact hb13 (hb1_q.trans hb3_q.symm)
    rw [hA_eq] at h1_3_m h2_3_m; simp only [mem_insert, mem_singleton] at h1_3_m h2_3_m
    rcases h1_3_m with h | h | h
    · exact (h1_3_ne_x h).elim
    · rcases h2_3_m with h' | h' | h'
      · exact (h2_3_ne_x h').elim
      · exact (h3_ne (h.trans h'.symm)).elim
      · exact ⟨p0, q0, w1, w2, hpq0, hxp0, hxq0, hA_eq, hw1B, hw2B, h1_1, h1_2, h, h2_1, h2_2, h'⟩
    · rcases h2_3_m with h' | h' | h'
      · exact (h2_3_ne_x h').elim
      · exact ⟨q0, p0, w1, w2, hpq0.symm, hxq0, hxp0, by rw [hA_eq]; ext t; simp; tauto,
          hw1B, hw2B, h1_1, h1_2, h, h2_1, h2_2, h'⟩
      · exact (h3_ne (h.trans h'.symm)).elim
  rcases horient x0 x1 x2 A0 hx0_T0 hx1_T0 hx2_T0 hx01 hx02 hx12 hA0 hx0_A0 with
    ⟨a1, a2, u01, u02, ha12, hx0a1, hx0a2, hA0_eq, hu01B, hu02B, h01_1, h01_2, h01_3, h02_1, h02_2, h02_3⟩
  rcases horient x1 x0 x2 A1 hx1_T0 hx0_T0 hx2_T0 hx01.symm hx12 hx02 hA1 hx1_A1 with
    ⟨bp1, bp2, u10, u12, hbp12, hx1bp1, hx1bp2, hA1_eq, hu10B, hu12B, h10_1, h10_2, h10_3, h12_1, h12_2, h12_3⟩
  rcases horient x2 x0 x1 A2 hx2_T0 hx0_T0 hx1_T0 hx02.symm hx12.symm hx01 hA2 hx2_A2 with
    ⟨cp1, cp2, u20, u21, hcp12, hx2cp1, hx2cp2, hA2_eq, hu20B, hu21B, h20_1, h20_2, h20_3, h21_1, h21_2, h21_3⟩
  -- Pairwise distinctness of the 3 disjoint triples `A0, A1, A2`.
  have hdj_A01 : Disjoint A0 A1 := hdj13 hA0 hA1 hA0_ne_A1
  have hdj_A02 : Disjoint A0 A2 := hdj13 hA0 hA2 hA0_ne_A2
  have hdj_A12 : Disjoint A1 A2 := hdj13 hA1 hA2 hA1_ne_A2
  have hne_01 : ∀ u ∈ A0, ∀ v ∈ A1, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hdj_A01 hu (h ▸ hv)
  have hne_02 : ∀ u ∈ A0, ∀ v ∈ A2, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hdj_A02 hu (h ▸ hv)
  have hne_12 : ∀ u ∈ A1, ∀ v ∈ A2, u ≠ v := fun u hu v hv h => Finset.disjoint_left.mp hdj_A12 hu (h ▸ hv)
  have ma1 : a1 ∈ A0 := by rw [hA0_eq]; simp
  have ma2 : a2 ∈ A0 := by rw [hA0_eq]; simp
  have mb1 : bp1 ∈ A1 := by rw [hA1_eq]; simp
  have mb2 : bp2 ∈ A1 := by rw [hA1_eq]; simp
  have mc1 : cp1 ∈ A2 := by rw [hA2_eq]; simp
  have mc2 : cp2 ∈ A2 := by rw [hA2_eq]; simp
  -- Identify the 3 `𝒯23`-triples `D0 = {x0, bp1, cp1}`, `D1 = {x1, a1, cp2}`, `D2 = {x2, a2, bp2}`!
  rcases hshare23 ⟨u10, hu10B, h10_2, h10_3⟩ with ⟨D0, hD0, hx0_D0, hbp1_D0⟩
  have hcp1_D0 : cp1 ∈ D0 := by
    rcases hshare23 ⟨u20, hu20B, h20_2, h20_3⟩ with ⟨D0', hD0', hx0_D0', hcp1_D0'⟩
    rwa [triple_eq_of_mem hdj23 hD0' hD0 hx0_D0' hx0_D0] at hcp1_D0'
  have hD0_eq : D0 = {x0, bp1, cp1} := (Finset.eq_of_subset_of_card_le
    (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
    (by rw [(hTp23 D0 hD0).1, hcard_eq3_ins (hne_01 x0 hx0_A0 bp1 mb1) (hne_02 x0 hx0_A0 cp1 mc1) (hne_12 bp1 mb1 cp1 mc1)])).symm
  rcases hshare23 ⟨u01, hu01B, h01_2, h01_3⟩ with ⟨D1, hD1, hx1_D1, ha1_D1⟩
  have hcp2_D1 : cp2 ∈ D1 := by
    rcases hshare23 ⟨u21, hu21B, h21_2, h21_3⟩ with ⟨D1', hD1', hx1_D1', hcp2_D1'⟩
    rwa [triple_eq_of_mem hdj23 hD1' hD1 hx1_D1' hx1_D1] at hcp2_D1'
  have hD1_eq : D1 = {x1, a1, cp2} := (Finset.eq_of_subset_of_card_le
    (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
    (by rw [(hTp23 D1 hD1).1, hcard_eq3_ins (hne_01 a1 ma1 x1 hx1_A1).symm (hne_12 x1 hx1_A1 cp2 mc2) (hne_02 a1 ma1 cp2 mc2)])).symm
  -- Helper: realize `(c2, c3)` inside `D ∈ 𝒯23` to force `c1 ∈ A_i` into the `𝒯12`-triple!
  have hforce12 : ∀ {D A : Finset (Fin m)} {u v x : Fin m},
      D ∈ 𝒯23 → u ∈ D → v ∈ D → u ≠ v → A ∈ 𝒯13 → v ∈ A → x ∈ A →
      (∀ z ∈ A, z ≠ v → z ≠ x → True) →
      ∃ z ∈ A, z ≠ v ∧ ∃ T ∈ 𝒯12, z ∈ T ∧ u ∈ T := by
    intro D A u v x hD huD hvD huv hA hvA _ _
    rcases hex23 D hD u huD v hvD huv with ⟨w, hwB, hw2, hw3⟩
    have hc1_A : c.color b1 w ∈ A := by
      rcases hw13 w hwB with ⟨A', hA', hc1', hc3'⟩
      rwa [triple_eq_of_mem hdj13 hA' hA (hw3 ▸ hc3') hvA] at hc1'
    have hne_v : c.color b1 w ≠ v := hw3 ▸ hB_diff b1 hb1B b3 hb3B hb13 w hwB
    rcases hw12 w hwB with ⟨T, hT, hc1T, hc2T⟩
    exact ⟨c.color b1 w, hc1_A, hne_v, T, hT, hc1T, hw2 ▸ hc2T⟩
  have hnot_in_T0 : ∀ {z : Fin m}, z ∉ T0 → ∀ {T : Finset (Fin m)}, T ∈ 𝒯12 → z ∈ T → ∀ x ∈ T0, x ∉ T := by
    intro z hzT0 T hT hzT x hxT0 hxT
    exact hzT0 (triple_eq_of_mem hdj12 hT hT0 hxT hxT0 ▸ hzT)
  have hbp1_nT0 : bp1 ∉ T0 := by rw [hT0_eq]; simp [hne_01 x0 hx0_A0 bp1 mb1 |>.symm, hx1bp1.symm, hne_12 bp1 mb1 x2 hx2_A2]
  have hcp1_nT0 : cp1 ∉ T0 := by rw [hT0_eq]; simp [hne_02 x0 hx0_A0 cp1 mc1 |>.symm, hne_12 x1 hx1_A1 cp1 mc1 |>.symm, hx2cp1.symm]
  have ha1_nT0 : a1 ∉ T0 := by rw [hT0_eq]; simp [hx0a1.symm, hne_01 a1 ma1 x1 hx1_A1, hne_02 a1 ma1 x2 hx2_A2]
  have hcp2_nT0 : cp2 ∉ T0 := by rw [hT0_eq]; simp [hne_02 x0 hx0_A0 cp2 mc2 |>.symm, hne_12 x1 hx1_A1 cp2 mc2 |>.symm, hx2cp2.symm]
  -- 1) `(bp1, cp1) ∈ D0` forces `cp2` and `bp1` in same `T_A ∈ 𝒯12`.
  rcases hforce12 hD0 hbp1_D0 hcp1_D0 (hne_12 bp1 mb1 cp1 mc1) hA2 mc1 hx2_A2 (fun _ _ _ _ => trivial) with
    ⟨z1, hz1_A2, hz1_ne_cp1, TA, hTA, hz1_TA, hbp1_TA⟩
  have hz1_eq : z1 = cp2 := by
    rw [hA2_eq] at hz1_A2; simp only [mem_insert, mem_singleton] at hz1_A2
    rcases hz1_A2 with h | h | h
    · exact (hnot_in_T0 hbp1_nT0 hTA hbp1_TA x2 hx2_T0 (h ▸ hz1_TA)).elim
    · exact (hz1_ne_cp1 h).elim
    · exact h
  have hcp2_TA : cp2 ∈ TA := hz1_eq ▸ hz1_TA
  -- 2) `(cp2, a1) ∈ D1` forces `a2` and `cp2` in same `T_A ∈ 𝒯12`.
  rcases hforce12 hD1 hcp2_D1 ha1_D1 (hne_02 a1 ma1 cp2 mc2).symm hA0 ma1 hx0_A0 (fun _ _ _ _ => trivial) with
    ⟨z2, hz2_A0, hz2_ne_a1, TA', hTA', hz2_TA', hcp2_TA'⟩
  have hz2_eq : z2 = a2 := by
    rw [hA0_eq] at hz2_A0; simp only [mem_insert, mem_singleton] at hz2_A0
    rcases hz2_A0 with h | h | h
    · exact (hnot_in_T0 hcp2_nT0 hTA' hcp2_TA' x0 hx0_T0 (h ▸ hz2_TA')).elim
    · exact (hz2_ne_a1 h).elim
    · exact h
  have ha2_TA : a2 ∈ TA := triple_eq_of_mem hdj12 hTA' hTA hcp2_TA' hcp2_TA ▸ (hz2_eq ▸ hz2_TA')
  have hTA_eq : TA = {a2, bp1, cp2} := (Finset.eq_of_subset_of_card_le
    (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
    (by rw [(hTp12 TA hTA).1, hcard_eq3_ins (hne_01 a2 ma2 bp1 mb1) (hne_02 a2 ma2 cp2 mc2) (hne_12 bp1 mb1 cp2 mc2)])).symm
  -- 3) `(cp1, bp1) ∈ D0` forces `bp2` and `cp1` in same `T_B ∈ 𝒯12`.
  rcases hforce12 hD0 hcp1_D0 hbp1_D0 (hne_12 bp1 mb1 cp1 mc1).symm hA1 mb1 hx1_A1 (fun _ _ _ _ => trivial) with
    ⟨z3, hz3_A1, hz3_ne_bp1, TB, hTB, hz3_TB, hcp1_TB⟩
  have hz3_eq : z3 = bp2 := by
    rw [hA1_eq] at hz3_A1; simp only [mem_insert, mem_singleton] at hz3_A1
    rcases hz3_A1 with h | h | h
    · exact (hnot_in_T0 hcp1_nT0 hTB hcp1_TB x1 hx1_T0 (h ▸ hz3_TB)).elim
    · exact (hz3_ne_bp1 h).elim
    · exact h
  have hbp2_TB : bp2 ∈ TB := hz3_eq ▸ hz3_TB
  -- 4) `(a1, cp2) ∈ D1` forces `cp1` and `a1` in same `T_B ∈ 𝒯12`.
  rcases hforce12 hD1 ha1_D1 hcp2_D1 (hne_02 a1 ma1 cp2 mc2) hA2 mc2 hx2_A2 (fun _ _ _ _ => trivial) with
    ⟨z4, hz4_A2, hz4_ne_cp2, TB', hTB', hz4_TB', ha1_TB'⟩
  have hz4_eq : z4 = cp1 := by
    rw [hA2_eq] at hz4_A2; simp only [mem_insert, mem_singleton] at hz4_A2
    rcases hz4_A2 with h | h | h
    · exact (hnot_in_T0 ha1_nT0 hTB' ha1_TB' x2 hx2_T0 (h ▸ hz4_TB')).elim
    · exact h
    · exact (hz4_ne_cp2 h).elim
  have ha1_TB : a1 ∈ TB := triple_eq_of_mem hdj12 hTB' hTB (hz4_eq ▸ hz4_TB') hcp1_TB ▸ ha1_TB'
  have hTB_eq : TB = {a1, bp2, cp1} := (Finset.eq_of_subset_of_card_le
    (fun a ha => by simp only [mem_insert, mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> assumption)
    (by rw [(hTp12 TB hTB).1, hcard_eq3_ins (hne_01 a1 ma1 bp2 mb2) (hne_02 a1 ma1 cp1 mc1) (hne_12 bp2 mb2 cp1 mc1)])).symm
  -- Assemble the closed 9-element subset `Q = A0 ∪ A1 ∪ A2 ⊆ Rem`!
  let Q : Finset (Fin m) := A0 ∪ A1 ∪ A2
  have hQ_card : Q.card = 9 := by
    have hd012 : Disjoint (A0 ∪ A1) A2 := Finset.disjoint_union_left.mpr ⟨hdj_A02, hdj_A12⟩
    rw [show Q = (A0 ∪ A1) ∪ A2 from rfl, Finset.card_union_of_disjoint hd012,
      Finset.card_union_of_disjoint hdj_A01, (hTp13 A0 hA0).1, (hTp13 A1 hA1).1, (hTp13 A2 hA2).1]
  have hQ_sub_Rem : Q ⊆ Rem := fun a ha => by
    have hm_u : a ∈ 𝒯13.biUnion id := by
      simp only [Q, mem_union] at ha; rcases ha with (h | h) | h
      · exact Finset.mem_biUnion.mpr ⟨A0, hA0, h⟩
      · exact Finset.mem_biUnion.mpr ⟨A1, hA1, h⟩
      · exact Finset.mem_biUnion.mpr ⟨A2, hA2, h⟩
    rwa [hcov13] at hm_u
  have hQ_closed_12 : ∀ w : Fin n, w ∉ B → c.color b1 w ∈ Q → c.color b2 w ∈ Q := by
    intro w hwB h1Q
    have hmem : ∀ {T : Finset (Fin m)}, T ∈ 𝒯12 → T ⊆ Q → c.color b1 w ∈ T → c.color b2 w ∈ Q :=
      fun hT hTQ h1T => hTQ (htri_in 𝒯12 B b1 b2 hdj12 hw12 hT hwB h1T)
    have hT0_sub : T0 ⊆ Q := fun z hz => by
      rw [hT0_eq] at hz; simp only [Q, mem_union, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (Or.inl hx0_A0)
      · exact Or.inl (Or.inr hx1_A1)
      · exact Or.inr hx2_A2
    have hTA_sub : TA ⊆ Q := fun z hz => by
      rw [hTA_eq] at hz; simp only [Q, mem_union, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (Or.inl ma2)
      · exact Or.inl (Or.inr mb1)
      · exact Or.inr mc2
    have hTB_sub : TB ⊆ Q := fun z hz => by
      rw [hTB_eq] at hz; simp only [Q, mem_union, mem_insert, mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl
      · exact Or.inl (Or.inl ma1)
      · exact Or.inl (Or.inr mb2)
      · exact Or.inr mc1
    simp only [Q, mem_union] at h1Q
    rcases h1Q with (h0 | h1) | h2
    · rw [hA0_eq] at h0; simp only [mem_insert, mem_singleton] at h0
      rcases h0 with h | h | h
      · exact hmem hT0 hT0_sub (h ▸ hx0_T0)
      · exact hmem hTB hTB_sub (by rw [hTB_eq, h]; simp)
      · exact hmem hTA hTA_sub (by rw [hTA_eq, h]; simp)
    · rw [hA1_eq] at h1; simp only [mem_insert, mem_singleton] at h1
      rcases h1 with h | h | h
      · exact hmem hT0 hT0_sub (h ▸ hx1_T0)
      · exact hmem hTA hTA_sub (by rw [hTA_eq, h]; simp)
      · exact hmem hTB hTB_sub (by rw [hTB_eq, h]; simp)
    · rw [hA2_eq] at h2; simp only [mem_insert, mem_singleton] at h2
      rcases h2 with h | h | h
      · exact hmem hT0 hT0_sub (h ▸ hx2_T0)
      · exact hmem hTB hTB_sub (by rw [hTB_eq, h]; simp)
      · exact hmem hTA hTA_sub (by rw [hTA_eq, h]; simp)
  have hQ_closed_13 : ∀ w : Fin n, w ∉ B → c.color b1 w ∈ Q → c.color b3 w ∈ Q := by
    intro w hwB h1Q
    simp only [Q, mem_union] at h1Q
    rcases h1Q with (h0 | h1) | h2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (htri_in 𝒯13 B b1 b3 hdj13 hw13 hA0 hwB h0))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (htri_in 𝒯13 B b1 b3 hdj13 hw13 hA1 hwB h1))
    · exact Finset.mem_union_right _ (htri_in 𝒯13 B b1 b3 hdj13 hw13 hA2 hwB h2)
  -- **Section 4 — The 18-Vertex Fiber `W_Q` Is Closed Under `c0`-Neighbors ⇒ `5 ∣ 18`!**
  let WQ : Finset (Fin n) := Q.biUnion (fun a => c.colorNeighbors b1 a)
  have hWQ_card : WQ.card = 18 := by
    have hd : (Q : Set (Fin m)).PairwiseDisjoint (fun a => c.colorNeighbors b1 a) := by
      intro a _ b _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro w h1 h2
      exact hne ((BalancedColoring.mem_colorNeighbors.mp h1).2.symm.trans
        (BalancedColoring.mem_colorNeighbors.mp h2).2)
    rw [Finset.card_biUnion hd, Finset.sum_congr rfl fun a _ => c.card_colorNeighbors b1 a,
      Finset.sum_const, smul_eq_mul, hQ_card]
  have hWQ_disj_B : ∀ w ∈ WQ, w ∉ B := by
    intro w hw hwB
    rcases Finset.mem_biUnion.mp hw with ⟨a, haQ, haw⟩
    have ha_rem := hQ_sub_Rem haQ
    have hwa_ne := (BalancedColoring.mem_colorNeighbors.mp haw).1
    have hca := (BalancedColoring.mem_colorNeighbors.mp haw).2
    rcases hB_col b1 hb1B w hwB hwa_ne.symm with hc | ha'
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp ha_rem).2).1 (hca.symm.trans hc)
    · exact (Finset.mem_erase.mp ha_rem).1 (hca.symm.trans ha')
  have hWQ_closed_c0 : ∀ w ∈ WQ, ∀ q : Fin n, q ≠ w → c.color w q = c0 → q ∈ WQ := by
    intro w hw q hqw hc_wq
    rcases Finset.mem_biUnion.mp hw with ⟨a, haQ, haw⟩
    have hwa_ne : w ≠ b1 := (BalancedColoring.mem_colorNeighbors.mp haw).1
    have hca : c.color b1 w = a := (BalancedColoring.mem_colorNeighbors.mp haw).2
    have hw_nB : w ∉ B := hWQ_disj_B w hw
    have ha_rem := hQ_sub_Rem haQ
    have ha_ne_c0 : a ≠ c0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ha_rem).2).1
    have ha_ne_a0 : a ≠ a0 := (Finset.mem_erase.mp ha_rem).1
    rcases t2_K5_block c hr hm hn hno hwa_ne.symm with
      ⟨z', B', hz'_ne, _, hb1B', hwB', hB'_cl, hB'_col, hB'_out_ne, _, hB'_ch_a, _⟩
    rw [hca] at hz'_ne hB'_cl hB'_col hB'_out_ne hB'_ch_a
    have hz'_ne_c0 : z' ≠ c0 := fun hz_eq => by
      have hb2B' : b2 ∈ B' := hB'_cl b1 hb1B' b2 hb12.symm (Or.inr (hcb12.trans hz_eq.symm))
      have hb3B' : b3 ∈ B' := hB'_cl b1 hb1B' b3 hb13.symm (Or.inr (hcb13.trans hz_eq.symm))
      rcases hB'_col b2 hb2B' b3 hb3B' hb23 with hc23 | hz23
      · exact ha_ne_a0 (hc23.symm.trans hcb23)
      · exact ha0_ne (hcb23.symm.trans (hz23.trans hz_eq))
    have hb2_nB' : b2 ∉ B' := fun h2B' => by
      rcases hB'_col b1 hb1B' b2 h2B' hb12 with hc | hz
      · exact ha_ne_c0 (hc.symm.trans hcb12)
      · exact hz'_ne_c0 (hz.symm.trans hcb12)
    have hb3_nB' : b3 ∉ B' := fun h3B' => by
      rcases hB'_col b1 hb1B' b3 h3B' hb13 with hc | hz
      · exact ha_ne_c0 (hc.symm.trans hcb13)
      · exact hz'_ne_c0 (hz.symm.trans hcb13)
    have hq_nB' : q ∉ B' := fun hqB' => by
      rcases hB'_col w hwB' q hqB' hqw.symm with hc | hz
      · exact ha_ne_c0 (hc.symm.trans hc_wq)
      · exact hz'_ne_c0 (hz.symm.trans hc_wq)
    rcases t2_pair_triples c hr hm hn hno hwa_ne.symm hca hz'_ne hb1B' hwB' hB'_col hB'_out_ne
        (hB'_ch_a b1 hb1B' w hwB' hwa_ne.symm hca) with
      ⟨𝒯w, hdj_w, _, hTp_w, _, hw_w, _⟩
    rcases hw_w b2 hb2_nB' with ⟨S, hS, hc0_S, hc2_S⟩
    have hc3_S : c.color w b3 ∈ S := by
      rcases hw_w b3 hb3_nB' with ⟨S', hS', hc0_S', hc3_S'⟩
      rw [hcb13] at hc0_S'; rw [hcb12] at hc0_S
      rwa [triple_eq_of_mem hdj_w hS' hS hc0_S' hc0_S] at hc3_S'
    rw [hcb12] at hc0_S
    have hc2_ne_c0 : c.color w b2 ≠ c0 := by rw [c.symm w b2]; exact (hB_out_ne b2 hb2B w hw_nB).1
    have hc3_ne_c0 : c.color w b3 ≠ c0 := by rw [c.symm w b3]; exact (hB_out_ne b3 hb3B w hw_nB).1
    have hc2_ne_c3 : c.color w b2 ≠ c.color w b3 := by
      rw [c.symm w b2, c.symm w b3]; exact hB_diff b2 hb2B b3 hb3B hb23 w hw_nB
    have hS_eq : S = {c0, c.color w b2, c.color w b3} := (Finset.eq_of_subset_of_card_le
      (fun z hz => by simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      (by rw [(hTp_w S hS).1, hcard_eq3_ins hc2_ne_c0.symm hc3_ne_c0.symm hc2_ne_c3])).symm
    have hq_in_S : c.color b1 q ∈ S := by
      rcases hw_w q hq_nB' with ⟨S', hS', h1S', h2S'⟩
      rw [hc_wq] at h2S'
      rwa [triple_eq_of_mem hdj_w hS' hS h2S' hc0_S] at h1S'
    rw [hS_eq] at hq_in_S; simp only [mem_insert, mem_singleton] at hq_in_S
    have hq_ne_b1 : q ≠ b1 := fun h => ha_ne_c0 (by rw [← hca, c.symm b1 w, ← h, hc_wq])
    rcases hq_in_S with hqc0 | hqc2 | hqc3
    · have hqB : q ∈ B := hB_cl b1 hb1B q hq_ne_b1 (Or.inl hqc0)
      exact (hw_nB (hB_cl q hqB w hqw.symm (Or.inl ((c.symm q w).trans hc_wq)))).elim
    · have h2Q : c.color b2 w ∈ Q := hQ_closed_12 w hw_nB (hca ▸ haQ)
      exact Finset.mem_biUnion.mpr ⟨c.color b2 w, h2Q,
        BalancedColoring.mem_colorNeighbors.mpr ⟨hq_ne_b1, hqc2.trans (c.symm w b2)⟩⟩
    · have h3Q : c.color b3 w ∈ Q := hQ_closed_13 w hw_nB (hca ▸ haQ)
      exact Finset.mem_biUnion.mpr ⟨c.color b3 w, h3Q,
        BalancedColoring.mem_colorNeighbors.mpr ⟨hq_ne_b1, hqc3.trans (c.symm w b3)⟩⟩
  -- Every `c0`-connected component either lies inside `WQ` or is disjoint from `WQ` ⇒ `5 ∣ 18`!
  let G0 : SimpleGraph (Fin n) := {
    Adj := fun x y => x ≠ y ∧ c.color x y = c0
    symm := ⟨fun x y ⟨h1, h2⟩ => ⟨h1.symm, by rw [c.symm]; exact h2⟩⟩
    loopless := ⟨fun _ ⟨h1, _⟩ => h1 rfl⟩
  }
  let compsIn := (Finset.univ : Finset G0.ConnectedComponent).filter (fun C => C.supp.toFinset ⊆ WQ)
  have hWQ_eq : WQ = compsIn.biUnion (fun C => C.supp.toFinset) := by
    ext x; simp only [compsIn, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · intro hx
      refine ⟨G0.connectedComponentMk x, ?_, Set.mem_toFinset.mpr rfl⟩
      intro y hy
      have hreach : G0.Reachable x y :=
        SimpleGraph.ConnectedComponent.exact
          ((SimpleGraph.ConnectedComponent.mem_supp_iff _ y).mp (Set.mem_toFinset.mp hy)).symm
      rcases hreach with ⟨p⟩
      have hwalk : ∀ {a b : Fin n}, G0.Walk a b → a ∈ WQ → b ∈ WQ := by
        intro a b q
        induction q with
        | nil => exact id
        | @cons a b d hab _ ih => exact fun ha => ih (hWQ_closed_c0 a ha b hab.1.symm hab.2)
      exact hwalk p hx
    · rintro ⟨C, hsub, hxC⟩; exact hsub hxC
  have hdisj_cc : (compsIn : Set G0.ConnectedComponent).PairwiseDisjoint (fun C => C.supp.toFinset) := by
    intro C1 _ C2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
    have h1' : G0.connectedComponentMk x = C1 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C1 x).mp (Set.mem_toFinset.mp h1)
    have h2' : G0.connectedComponentMk x = C2 :=
      (SimpleGraph.ConnectedComponent.mem_supp_iff C2 x).mp (Set.mem_toFinset.mp h2)
    exact hne (h1'.symm.trans h2')
  have h18_eq : 18 = compsIn.card * 5 := by
    rw [← hWQ_card, hWQ_eq, Finset.card_biUnion hdisj_cc,
      Finset.sum_congr rfl fun C _ => t2_Gcol_cc_card_five c hr hm hn hno c0 C,
      Finset.sum_const, smul_eq_mul]
  omega

/-! ### Section 4: Unconditional Headline Theorems & `FormalConjectures` Bridges -/

/-- **Complete `Book B_r` Theorem at `m = 3r - 1, t = 2` (ALL `r >= 2`, ZERO exceptions!):**
Every balanced `(3r - 1)`-coloring of `K_{6r - 1}` contains a rainbow Book `B_r`,
unconditionally eliminating `r % 10 = 1` (including `r = 11` / `S(2, 5, 65)`). -/
theorem hasRainbow_Book_3r_minus_1_t2_all_r {n m r : ℕ} (c : BalancedColoring n m 2)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1) :
    HasRainbow c (graphBook r) := by
  by_contra hno
  exact book_3r_minus_1_t2_impossible c hr hm hn hno

/-- **Combined `t ∈ {1, 2}` Sharp `Book B_r` Theorem (`∀ r >= 2`, ZERO exceptions):**
Every balanced `(3r - 1)`-coloring of `K_{(3r-1)t + 1}` with `t = 1` or `t = 2`
contains a rainbow Book `B_r`. -/
theorem hasRainbow_Book_3r_minus_1_t1_or_t2 {n m t r : ℕ} (c : BalancedColoring n m t)
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (ht : t = 1 ∨ t = 2) (hn : n = m * t + 1) :
    HasRainbow c (graphBook r) := by
  rcases ht with rfl | rfl
  · exact hasRainbow_Book_3r_minus_1_t1 c hr hm hn
  · exact hasRainbow_Book_3r_minus_1_t2_all_r c hr hm hn

/-- **Explicit Closure of `B_{11}` (`m = 32, t = 2, K_{65}`, former `S(2, 5, 65)` barrier).** -/
theorem hasRainbow_Book_B11_m32_t2 (c : BalancedColoring 65 32 2) :
    HasRainbow c (graphBook 11) :=
  hasRainbow_Book_3r_minus_1_t2_all_r c (by decide) (by decide) (by decide)

/-- **Explicit Closure of `B_{21}` (`m = 62, t = 2, K_{125}`).** -/
theorem hasRainbow_Book_B21_m62_t2 (c : BalancedColoring 125 62 2) :
    HasRainbow c (graphBook 21) :=
  hasRainbow_Book_3r_minus_1_t2_all_r c (by decide) (by decide) (by decide)

/-- **Explicit Closure of `B_{31}` (`m = 92, t = 2, K_{185}`).** -/
theorem hasRainbow_Book_B31_m92_t2 (c : BalancedColoring 185 92 2) :
    HasRainbow c (graphBook 31) :=
  hasRainbow_Book_3r_minus_1_t2_all_r c (by decide) (by decide) (by decide)

/-- Direct `FormalConjectures` `TopEdgeLabeling` bridge for ALL `r >= 2` at `m = 3r - 1, t = 2`. -/
theorem fc_hasRainbow_Book_3r_minus_1_t2_all_r {n m r : ℕ}
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (hn : n = m * 2 + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphBook r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphBook r)).mp
    (hasRainbow_Book_3r_minus_1_t2_all_r (balancedColoringOfFC (by omega) hn C hbal) hr hm hn)

/-- Direct `FormalConjectures` `TopEdgeLabeling` bridge for ALL `r >= 2` at `m = 3r - 1, t ∈ {1, 2}`. -/
theorem fc_hasRainbow_Book_3r_minus_1_t1_or_t2 {n m t r : ℕ}
    (hr : 2 ≤ r) (hm : m = 3 * r - 1) (ht : t = 1 ∨ t = 2) (hn : n = m * t + 1)
    (C : TopEdgeLabeling (Fin n) (Fin m)) (hbal : FCIsBalanced C) :
    ∃ f : (graphBook r).Copy ⊤, FCIsRainbow f.toHom C :=
  (hasRainbow_iff_fc_copy (by omega) hn C hbal (graphBook r)).mp
    (hasRainbow_Book_3r_minus_1_t1_or_t2 (balancedColoringOfFC (by omega) hn C hbal) hr hm ht hn)

end Erdos811.BookSharpRigidityT2Complete
