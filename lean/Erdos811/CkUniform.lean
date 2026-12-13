import Erdos811.Core
import Mathlib.Data.Fintype.Perm

namespace Erdos811

open Finset

/-!
# Uniform Cycle Theorem ($C_k$ for all $k \ge 6, m \ge 2k - 2$, all $k \ge 7, m \ge 2k - 3$, all $k \ge 14, m \ge 2k - 4$) and Sharpened $C_7$ ($m = 11$)

This file establishes purely in the Lean 4.33.1 kernel (0 `sorry`, 0 `native_decide`, 0 custom axioms):
1. `graphCycle k` on `Fin k` (`graphC7 := graphCycle 7`, matching `graphC6` at `k = 6`).
2. `walk3_simple_of_distinct_colors` & `hasRainbow_graphCycle_of_disjoint_paths`.
3. `rainbow_path_count_lb`, `card_walkSet_le`, `card_pathsUVR_le`, and `overlap_paths_le`.
4. `subcube_W_bound`: exact `Finset` double-counting bound on missing rainbow 3-paths in `B = univ \ R`.
5. `hasRainbow_Ck_ge_2k_sub_2`: $k \ge 6, m \ge 2k - 2, t \ge 2(k - 4)m + (k - 4)(k - 3) / 2$.
6. `hasRainbow_C7_m11`: $C_7$ at $m = 11, t \ge 77$ ($n_0 = 848$).
7. `johnson_ball_card_le`, `two_set_saving_contra`, `hasRainbow_Ck_johnson_ball`: Johnson $t_*$-packing + Hamming-ball framework.
8. `hasRainbow_Ck_ge_2k_sub_3`: ALL $k \ge 7, m \ge 2k - 3, t \ge 3(k - 4)m + (k - 4)(k - 3)$.
9. `hasRainbow_Ck_ge_2k_sub_4`: ALL $k \ge 14, m \ge 2k - 4, t \ge 4(k - 4)m + (k - 4)(k - 3)$.
-/

/-- The cycle graph $C_k$ on `Fin k` (`0 - 1 - ... - (k-1) - 0`). -/
def graphCycle (k : ℕ) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance (k : ℕ) : DecidableRel (graphCycle k).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ ((i.val + 1) % k = j.val ∨ (j.val + 1) % k = i.val)))

/-- 7-cycle `C_7` on `Fin 7`. -/
abbrev graphC7 : SimpleGraph (Fin 7) := graphCycle 7

/-- Every edge of `graphC6` is an edge of `graphCycle 6` (and conversely). -/
lemma graphCycle6_iff_graphC6 (u v : Fin 6) : (graphCycle 6).Adj u v ↔ graphC6.Adj u v := by
  fin_cases u <;> fin_cases v <;> decide

/-- `HasRainbow c (graphCycle 6)` is equivalent to `HasRainbow c graphC6`. -/
theorem hasRainbow_graphCycle6_iff {n m t : ℕ} (c : BalancedColoring n m t) :
    HasRainbow c (graphCycle 6) ↔ HasRainbow c graphC6 := by
  constructor <;> rintro ⟨f, hf⟩ <;> refine ⟨f, fun u₁ v₁ u₂ v₂ h1 h2 hcol => ?_⟩
  · exact hf ((graphCycle6_iff_graphC6 u₁ v₁).mpr h1) ((graphCycle6_iff_graphC6 u₂ v₂).mpr h2) hcol
  · exact hf ((graphCycle6_iff_graphC6 u₁ v₁).mp h1) ((graphCycle6_iff_graphC6 u₂ v₂).mp h2) hcol

/-! ### Simple Append Helper (`snocF`) without Dependent Motive Overhead -/

def snocF {α : Type*} {d : ℕ} (p : Fin (d + 1) → α) (x : α) : Fin (d + 2) → α :=
  fun i => if h : i.val < d + 1 then p ⟨i.val, h⟩ else x

lemma snocF_lt {α : Type*} {d : ℕ} (p : Fin (d + 1) → α) (x : α) (i : Fin (d + 2)) (h : i.val < d + 1) :
    snocF p x i = p ⟨i.val, h⟩ := dif_pos h

lemma snocF_last {α : Type*} {d : ℕ} (p : Fin (d + 1) → α) (x : α) :
    snocF p x (Fin.last (d + 1)) = x := dif_neg (by simp)

lemma snocF_castSucc {α : Type*} {d : ℕ} (p : Fin (d + 1) → α) (x : α) (i : Fin (d + 1)) :
    snocF p x i.castSucc = p i := dif_pos i.isLt

lemma init_snocF {α : Type*} {d : ℕ} (p : Fin (d + 1) → α) (x : α) :
    (fun i : Fin (d + 1) => snocF p x i.castSucc) = p := by
  ext i; exact snocF_castSucc p x i

/-! ### Simple Rainbow 3-Walks and Cycle Stitching -/

/-- Any 3-walk `u - x₁ - x₂ - v` whose 3 edge colors are pairwise distinct has `x₁ ≠ v` and `x₂ ≠ u`. -/
lemma walk3_simple_of_distinct_colors {n m t : ℕ} (c : BalancedColoring n m t)
    {u v x₁ x₂ : Fin n}
    (h12 : c.color u x₁ ≠ c.color x₁ x₂)
    (h23 : c.color x₁ x₂ ≠ c.color x₂ v) :
    x₁ ≠ v ∧ x₂ ≠ u := by
  refine ⟨?_, ?_⟩
  · intro h; subst h; apply h23; rw [c.symm x₂ x₁]
  · intro h; subst h; apply h12; rw [c.symm x₁ x₂]

/-- Stitch an injective rainbow `r`-path `p : Fin (r + 1) → Fin n` from `u = p 0`
to `v = p (Fin.last r)` (using colors in `R`) with a disjoint rainbow 3-path `u - x₁ - x₂ - v`
(using distinct colors not in `R`) into an injective rainbow `C_{r + 3}`. -/
lemma hasRainbow_graphCycle_of_disjoint_paths {n m t r : ℕ} (c : BalancedColoring n m t)
    (hr : 3 ≤ r) (R : Finset (Fin m)) (p : Fin (r + 1) → Fin n)
    (hp_inj : Function.Injective p)
    (hp_col : ∀ i j : Fin r,
      c.color (p i.castSucc) (p i.succ) = c.color (p j.castSucc) (p j.succ) → i = j)
    (hp_mem : ∀ i : Fin r, c.color (p i.castSucc) (p i.succ) ∈ R)
    {x₁ x₂ : Fin n} (hx₁₂ : x₂ ≠ x₁)
    (hc₁ : c.color (p 0) x₁ ∉ R) (hc₂ : c.color x₁ x₂ ∉ R) (hc₃ : c.color x₂ (p (Fin.last r)) ∉ R)
    (h12 : c.color (p 0) x₁ ≠ c.color x₁ x₂)
    (h13 : c.color (p 0) x₁ ≠ c.color x₂ (p (Fin.last r)))
    (h23 : c.color x₁ x₂ ≠ c.color x₂ (p (Fin.last r)))
    (hx₁_disj : ∀ j : Fin (r + 1), p j ≠ x₁)
    (hx₂_disj : ∀ j : Fin (r + 1), p j ≠ x₂) :
    HasRainbow c (graphCycle (r + 3)) := by
  let g : Fin (r + 3) → Fin n := fun i =>
    if hi : i.val < r + 1 then p ⟨i.val, hi⟩
    else if i.val = r + 1 then x₂
    else x₁
  have hg_lt : ∀ (i : Fin (r + 3)) (hi : i.val < r + 1), g i = p ⟨i.val, hi⟩ :=
    fun i hi => dif_pos hi
  have hg_eq1 : ∀ (i : Fin (r + 3)), i.val = r + 1 → g i = x₂ := fun i hi => by
    have hnot : ¬ (i.val < r + 1) := by omega
    dsimp [g]; rw [dif_neg hnot, if_pos hi]
  have hg_eq2 : ∀ (i : Fin (r + 3)), i.val = r + 2 → g i = x₁ := fun i hi => by
    have hnot1 : ¬ (i.val < r + 1) := by omega
    have hnot2 : i.val ≠ r + 1 := by omega
    dsimp [g]; rw [dif_neg hnot1, if_neg hnot2]
  have hg_inj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < r + 1 <;> by_cases hb : b.val < r + 1
    · rw [hg_lt a ha, hg_lt b hb] at hab
      exact Fin.ext (by simpa using congrArg Fin.val (hp_inj hab))
    · rw [hg_lt a ha] at hab
      by_cases hb1 : b.val = r + 1
      · rw [hg_eq1 b hb1] at hab; exact (hx₂_disj ⟨a.val, ha⟩ hab).elim
      · rw [hg_eq2 b (by omega)] at hab; exact (hx₁_disj ⟨a.val, ha⟩ hab).elim
    · rw [hg_lt b hb] at hab
      by_cases ha1 : a.val = r + 1
      · rw [hg_eq1 a ha1] at hab; exact (hx₂_disj ⟨b.val, hb⟩ hab.symm).elim
      · rw [hg_eq2 a (by omega)] at hab; exact (hx₁_disj ⟨b.val, hb⟩ hab.symm).elim
    · by_cases ha1 : a.val = r + 1 <;> by_cases hb1 : b.val = r + 1
      · exact Fin.ext (by omega)
      · rw [hg_eq1 a ha1, hg_eq2 b (by omega)] at hab; exact (hx₁₂ hab).elim
      · rw [hg_eq2 a (by omega), hg_eq1 b hb1] at hab; exact (hx₁₂ hab.symm).elim
      · exact Fin.ext (by omega)
  refine ⟨⟨g, hg_inj⟩, ?_⟩
  have hstep_eq : ∀ s t' : Fin (r + 3), (s.val + 1) % (r + 3) = t'.val →
      (∃ idx : Fin r, s.val = idx.val ∧ g s = p idx.castSucc ∧ g t' = p idx.succ) ∨
      (s.val = r ∧ g s = p (Fin.last r) ∧ g t' = x₂) ∨
      (s.val = r + 1 ∧ g s = x₂ ∧ g t' = x₁) ∨
      (s.val = r + 2 ∧ g s = x₁ ∧ g t' = p 0) := by
    intro s t' hst
    by_cases hs1 : s.val < r
    · have ht : t'.val = s.val + 1 := by rw [← hst]; exact Nat.mod_eq_of_lt (by omega)
      let idx : Fin r := ⟨s.val, hs1⟩
      left; refine ⟨idx, rfl, hg_lt s (by omega), ?_⟩
      rw [hg_lt t' (by omega)]; congr 1; ext; exact ht
    · by_cases hs2 : s.val = r
      · have ht : t'.val = r + 1 := by rw [← hst, hs2]; exact Nat.mod_eq_of_lt (by omega)
        right; left; refine ⟨hs2, ?_, hg_eq1 t' ht⟩
        rw [hg_lt s (by omega)]; congr 1; ext; exact hs2
      · by_cases hs3 : s.val = r + 1
        · have ht : t'.val = r + 2 := by rw [← hst, hs3]; exact Nat.mod_eq_of_lt (by omega)
          right; right; left; exact ⟨hs3, hg_eq1 s hs3, hg_eq2 t' ht⟩
        · have hs4 : s.val = r + 2 := by omega
          have ht : t'.val = 0 := by
            rw [← hst, hs4, show r + 2 + 1 = r + 3 by omega, Nat.mod_self]
          right; right; right; refine ⟨hs4, hg_eq2 s hs4, ?_⟩
          rw [hg_lt t' (by omega)]; congr 1; ext; exact ht
  have hstep : ∀ a₁ a₂ b₁ b₂ : Fin (r + 3),
      (a₁.val + 1) % (r + 3) = a₂.val → (b₁.val + 1) % (r + 3) = b₂.val →
      c.color (g a₁) (g a₂) = c.color (g b₁) (g b₂) → a₁ = b₁ ∧ a₂ = b₂ := by
    intro a₁ a₂ b₁ b₂ ha hb hcol
    rcases hstep_eq a₁ a₂ ha with ⟨ia, ha_eq, hga1, hga2⟩ | ⟨ha2, hga1, hga2⟩ | ⟨ha3, hga1, hga2⟩ | ⟨ha4, hga1, hga2⟩ <;>
      rcases hstep_eq b₁ b₂ hb with ⟨ib, hb_eq, hgb1, hgb2⟩ | ⟨hb2, hgb1, hgb2⟩ | ⟨hb3, hgb1, hgb2⟩ | ⟨hb4, hgb1, hgb2⟩ <;>
      rw [hga1, hga2, hgb1, hgb2] at hcol
    · have hij := hp_col ia ib hcol
      have hab_val : a₁.val = b₁.val := by rw [ha_eq, hb_eq, hij]
      have ha2v : a₂.val = a₁.val + 1 := by rw [← ha, ha_eq]; exact Nat.mod_eq_of_lt (by omega)
      have hb2v : b₂.val = b₁.val + 1 := by rw [← hb, hb_eq]; exact Nat.mod_eq_of_lt (by omega)
      exact ⟨Fin.ext hab_val, Fin.ext (by omega)⟩
    · exfalso; rw [c.symm (p (Fin.last r)) x₂] at hcol; exact hc₃ (hcol ▸ hp_mem ia)
    · exfalso; rw [c.symm x₂ x₁] at hcol; exact hc₂ (hcol ▸ hp_mem ia)
    · exfalso; rw [c.symm x₁ (p 0)] at hcol; exact hc₁ (hcol ▸ hp_mem ia)
    · exfalso; rw [c.symm (p (Fin.last r)) x₂] at hcol; exact hc₃ (hcol.symm ▸ hp_mem ib)
    · refine ⟨Fin.ext (by omega), Fin.ext ?_⟩; rw [← ha, ← hb, ha2, hb2]
    · exfalso; rw [c.symm (p (Fin.last r)) x₂, c.symm x₂ x₁] at hcol; exact h23 hcol.symm
    · exfalso; rw [c.symm (p (Fin.last r)) x₂, c.symm x₁ (p 0)] at hcol; exact h13 hcol.symm
    · exfalso; rw [c.symm x₂ x₁] at hcol; exact hc₂ (hcol.symm ▸ hp_mem ib)
    · exfalso; rw [c.symm (p (Fin.last r)) x₂, c.symm x₂ x₁] at hcol; exact h23 hcol
    · refine ⟨Fin.ext (by omega), Fin.ext ?_⟩; rw [← ha, ← hb, ha3, hb3]
    · exfalso; rw [c.symm x₂ x₁, c.symm x₁ (p 0)] at hcol; exact h12 hcol.symm
    · exfalso; rw [c.symm x₁ (p 0)] at hcol; exact hc₁ (hcol.symm ▸ hp_mem ib)
    · exfalso; rw [c.symm (p (Fin.last r)) x₂, c.symm x₁ (p 0)] at hcol; exact h13 hcol
    · exfalso; rw [c.symm x₂ x₁, c.symm x₁ (p 0)] at hcol; exact h12 hcol
    · refine ⟨Fin.ext (by omega), Fin.ext ?_⟩; rw [← ha, ← hb, ha4, hb4]
  intro u₁ v₁ u₂ v₂ hu₁₂ hu₂₂ hcol
  dsimp only [RelEmbedding.coe_mk, Function.Embedding.coeFn_mk] at hcol
  change c.color (g u₁) (g v₁) = c.color (g u₂) (g v₂) at hcol
  rcases hu₁₂ with ⟨_, ha | ha⟩ <;> rcases hu₂₂ with ⟨_, hb | hb⟩
  · rcases hstep u₁ v₁ u₂ v₂ ha hb hcol with ⟨rfl, rfl⟩; rfl
  · rw [c.symm (g u₂) (g v₂)] at hcol
    rcases hstep u₁ v₁ v₂ u₂ ha hb hcol with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · rw [c.symm (g u₁) (g v₁)] at hcol
    rcases hstep v₁ u₁ u₂ v₂ ha hb hcol with ⟨rfl, rfl⟩; exact Sym2.eq_swap
  · rw [c.symm (g u₁) (g v₁), c.symm (g u₂) (g v₂)] at hcol
    rcases hstep v₁ u₁ v₂ u₂ ha hb hcol with ⟨rfl, rfl⟩; rfl

/-! ### Inductive Lower Bound on Injective Rainbow Paths -/

/-- Predicate for an ordered simple rainbow path of length `r` (`r` edges, `r + 1` vertices). -/
def IsRainbowPath {n m t : ℕ} (c : BalancedColoring n m t) (r : ℕ) (p : Fin (r + 1) → Fin n) : Prop :=
  Function.Injective p ∧
  ∀ i j : Fin r, c.color (p i.castSucc) (p i.succ) = c.color (p j.castSucc) (p j.succ) → i = j

instance {n m t : ℕ} (c : BalancedColoring n m t) (r : ℕ) :
    DecidablePred (IsRainbowPath c r) :=
  fun p => inferInstanceAs (Decidable (Function.Injective p ∧
    ∀ i j : Fin r, c.color (p i.castSucc) (p i.succ) = c.color (p j.castSucc) (p j.succ) → i = j))

/-- Set of colors used along an `r`-path `p`. -/
def pathCols {n m t : ℕ} (c : BalancedColoring n m t) (r : ℕ) (p : Fin (r + 1) → Fin n) : Finset (Fin m) :=
  Finset.univ.image (fun i : Fin r => c.color (p i.castSucc) (p i.succ))

lemma card_pathCols_of_isRainbowPath {n m t r : ℕ} (c : BalancedColoring n m t)
    {p : Fin (r + 1) → Fin n} (hp : IsRainbowPath c r p) :
    (pathCols c r p).card = r := by
  unfold pathCols
  rw [Finset.card_image_of_injective _ (fun i j hij => hp.2 i j hij), Finset.card_univ, Fintype.card_fin]

/-- Number of ordered injective rainbow `r`-paths is at least `n * ∏ j < r, (m - j) * (t - j)`. -/
theorem rainbow_path_count_lb {n m t : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) (hrt : r ≤ t) :
    n * ∏ j ∈ Finset.range r, ((m - j) * (t - j)) ≤
      (Finset.univ.filter (IsRainbowPath c r)).card := by
  induction r with
  | zero => omega
  | succ r ih =>
    by_cases hr0 : r = 0
    · subst hr0
      rw [Finset.prod_range_one, Nat.sub_zero]
      let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p => p.1 ≠ p.2)
      let embed : Fin n × Fin n → (Fin 2 → Fin n) := fun uv i => if i.val = 0 then uv.1 else uv.2
      have hinj_e : Function.Injective embed := by
        intro a b hab
        exact Prod.ext (congrFun hab 0) (congrFun hab 1)
      have hsub : S.image embed ⊆ Finset.univ.filter (IsRainbowPath c 1) := by
        intro q hq
        rcases Finset.mem_image.mp hq with ⟨⟨u, v⟩, huv, rfl⟩
        have hne : u ≠ v := (Finset.mem_filter.mp huv).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j
          · rfl
          · dsimp [embed] at hij
            exact (hne hij).elim
          · dsimp [embed] at hij
            exact (hne hij.symm).elim
          · rfl
        · intro i j _
          fin_cases i; fin_cases j; rfl
      have hS_card : S.card = n * (m * t) := by
        have hpart : S = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
          ext ⟨u, v⟩
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
            Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
          constructor
          · intro hne; exact ⟨u, v, hne.symm, rfl, rfl⟩
          · rintro ⟨u', v', hne, rfl, rfl⟩; exact hne.symm
        rw [hpart, Finset.card_biUnion]
        · have hterm : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = m * t := by
            intro u
            rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
            rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]
            omega
          simp [hterm]
        · intro u₁ _ u₂ _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨v1, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨v2, _, heq⟩
          exact hne (Prod.mk.inj heq).1.symm
      calc n * (m * t) = S.card := hS_card.symm
        _ = (S.image embed).card := (Finset.card_image_of_injective S hinj_e).symm
        _ ≤ (Finset.univ.filter (IsRainbowPath c 1)).card := Finset.card_le_card hsub
    · have hr1' : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
      have ih_r := ih hr1' (by omega) (by omega)
      rw [Finset.prod_range_succ, ← mul_assoc]
      let Pr := Finset.univ.filter (IsRainbowPath c r)
      let extSet : (Fin (r + 1) → Fin n) → Finset (Fin (r + 2) → Fin n) := fun p =>
        let usedC := pathCols c r p
        let usedV := Finset.univ.image p
        ((Finset.univ \ usedC).biUnion fun col =>
          c.colorNeighbors (p (Fin.last r)) col \ usedV).image (fun x => snocF p x)
      have hdisj : Set.PairwiseDisjoint (Pr : Set (Fin (r + 1) → Fin n)) extSet := by
        intro p1 _ p2 _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        rcases Finset.mem_image.mp hq1 with ⟨x1, _, rfl⟩
        rcases Finset.mem_image.mp hq2 with ⟨x2, _, heq⟩
        apply hne
        ext i
        have := congrFun heq i.castSucc
        rw [snocF_castSucc, snocF_castSucc] at this
        exact congrArg Fin.val this.symm
      have hsub : Pr.biUnion extSet ⊆ Finset.univ.filter (IsRainbowPath c (r + 1)) := by
        intro q hq
        rcases Finset.mem_biUnion.mp hq with ⟨p, hpPr, hq_ext⟩
        have hp := (Finset.mem_filter.mp hpPr).2
        rcases Finset.mem_image.mp hq_ext with ⟨x, hx_u, rfl⟩
        rcases Finset.mem_biUnion.mp hx_u with ⟨col, hcol_mem, hx_sdiff⟩
        have hcol_fresh : col ∉ pathCols c r p := (Finset.mem_sdiff.mp hcol_mem).2
        have hx_nb : x ∈ c.colorNeighbors (p (Fin.last r)) col := (Finset.mem_sdiff.mp hx_sdiff).1
        have hx_new : x ∉ Finset.univ.image p := (Finset.mem_sdiff.mp hx_sdiff).2
        have hx_col : c.color (p (Fin.last r)) x = col := (c.mem_colorNeighbors.mp hx_nb).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · intro a b hab
          by_cases ha : a.val < r + 1 <;> by_cases hb : b.val < r + 1
          · rw [snocF_lt _ _ a ha, snocF_lt _ _ b hb] at hab
            have := congrArg Fin.val (hp.1 hab)
            ext; exact this
          · exfalso
            have hbl : b = Fin.last (r + 1) := Fin.ext (by simp; omega)
            subst hbl
            rw [snocF_lt _ _ a ha, snocF_last] at hab
            exact hx_new (Finset.mem_image.mpr ⟨⟨a.val, ha⟩, Finset.mem_univ _, hab⟩)
          · exfalso
            have hal : a = Fin.last (r + 1) := Fin.ext (by simp; omega)
            subst hal
            rw [snocF_last, snocF_lt _ _ b hb] at hab
            exact hx_new (Finset.mem_image.mpr ⟨⟨b.val, hb⟩, Finset.mem_univ _, hab.symm⟩)
          · ext; omega
        · intro i j hij
          by_cases hi : i.val < r <;> by_cases hj : j.val < r
          · have hci1 : snocF p x i.castSucc = p ⟨i.val, by omega⟩ := snocF_lt p x i.castSucc (by simp; omega)
            have hci2 : snocF p x i.succ = p ⟨i.val + 1, by omega⟩ := snocF_lt p x i.succ (by simp; omega)
            have hcj1 : snocF p x j.castSucc = p ⟨j.val, by omega⟩ := snocF_lt p x j.castSucc (by simp; omega)
            have hcj2 : snocF p x j.succ = p ⟨j.val + 1, by omega⟩ := snocF_lt p x j.succ (by simp; omega)
            rw [hci1, hci2, hcj1, hcj2] at hij
            have := hp.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij
            exact Fin.ext (by simpa using congrArg Fin.val this)
          · exfalso
            have hci1 : snocF p x i.castSucc = p ⟨i.val, by omega⟩ := snocF_lt p x i.castSucc (by simp; omega)
            have hci2 : snocF p x i.succ = p ⟨i.val + 1, by omega⟩ := snocF_lt p x i.succ (by simp; omega)
            have hjr : j = Fin.last r := Fin.ext (by simp; omega)
            subst hjr
            have hcj1 : snocF p x (Fin.last r).castSucc = p (Fin.last r) := by
              rw [snocF_castSucc]
            have hcj2 : snocF p x (Fin.last r).succ = x := by
              rw [Fin.succ_last, snocF_last]
            rw [hci1, hci2, hcj1, hcj2, hx_col] at hij
            exact hcol_fresh (Finset.mem_image.mpr ⟨⟨i.val, hi⟩, Finset.mem_univ _, hij⟩)
          · exfalso
            have hir : i = Fin.last r := Fin.ext (by simp; omega)
            subst hir
            have hci1 : snocF p x (Fin.last r).castSucc = p (Fin.last r) := by rw [snocF_castSucc]
            have hci2 : snocF p x (Fin.last r).succ = x := by rw [Fin.succ_last, snocF_last]
            have hcj1 : snocF p x j.castSucc = p ⟨j.val, by omega⟩ := snocF_lt p x j.castSucc (by simp; omega)
            have hcj2 : snocF p x j.succ = p ⟨j.val + 1, by omega⟩ := snocF_lt p x j.succ (by simp; omega)
            rw [hci1, hci2, hx_col, hcj1, hcj2] at hij
            exact hcol_fresh (Finset.mem_image.mpr ⟨⟨j.val, hj⟩, Finset.mem_univ _, hij.symm⟩)
          · ext; omega
      have hext_lb : ∀ p ∈ Pr, (m - r) * (t - r) ≤ (extSet p).card := by
        intro p hpPr
        have hp := (Finset.mem_filter.mp hpPr).2
        dsimp [extSet]
        rw [Finset.card_image_of_injective _ (fun a b hab => by
          have hlast := congrFun hab (Fin.last (r + 1))
          rw [snocF_last, snocF_last] at hlast
          exact hlast)]
        rw [Finset.card_biUnion]
        · have hC : (Finset.univ \ pathCols c r p).card = m - r := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
              card_pathCols_of_isRainbowPath c hp]
          have hterm : ∀ col : Fin m, t - r ≤
              (c.colorNeighbors (p (Fin.last r)) col \ Finset.univ.image p).card := by
            intro col
            have hsubV : c.colorNeighbors (p (Fin.last r)) col ∩ Finset.univ.image p ⊆
                (Finset.univ.image p).erase (p (Fin.last r)) := by
              intro y hy
              rcases Finset.mem_inter.mp hy with ⟨hynb, hyimg⟩
              refine Finset.mem_erase.mpr ⟨?_, hyimg⟩
              intro heq
              subst heq
              exact c.not_mem_colorNeighbors_self (p (Fin.last r)) col hynb
            have hinter_le : (c.colorNeighbors (p (Fin.last r)) col ∩ Finset.univ.image p).card ≤ r := by
              have hc1 := Finset.card_le_card hsubV
              have hc2 : ((Finset.univ.image p).erase (p (Fin.last r))).card =
                  (Finset.univ.image p).card - 1 :=
                Finset.card_erase_of_mem (Finset.mem_image_of_mem p (Finset.mem_univ _))
              have hc3 : (Finset.univ.image p).card ≤ r + 1 :=
                (Finset.card_image_le).trans (by simp)
              omega
            have hsd := Finset.card_sdiff_add_card_inter (c.colorNeighbors (p (Fin.last r)) col) (Finset.univ.image p)
            rw [c.card_colorNeighbors] at hsd
            omega
          calc (m - r) * (t - r) = (Finset.univ \ pathCols c r p).card * (t - r) := by rw [hC]
            _ = ∑ _col ∈ Finset.univ \ pathCols c r p, (t - r) := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ∑ col ∈ Finset.univ \ pathCols c r p,
                (c.colorNeighbors (p (Fin.last r)) col \ Finset.univ.image p).card :=
              Finset.sum_le_sum (fun col _ => hterm col)
        · intro c1 _ c2 _ hne
          dsimp [Function.onFun]
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have hc1 := (c.mem_colorNeighbors.mp (Finset.mem_sdiff.mp hx1).1).2
          have hc2 := (c.mem_colorNeighbors.mp (Finset.mem_sdiff.mp hx2).1).2
          exact hne (hc1.symm.trans hc2)
      calc n * (∏ j ∈ Finset.range r, (m - j) * (t - j)) * ((m - r) * (t - r))
          ≤ Pr.card * ((m - r) * (t - r)) := Nat.mul_le_mul_right _ ih_r
        _ = ∑ _p ∈ Pr, ((m - r) * (t - r)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ p ∈ Pr, (extSet p).card := Finset.sum_le_sum (fun p hp => hext_lb p hp)
        _ = (Pr.biUnion extSet).card := (Finset.card_biUnion hdisj).symm
        _ ≤ (Finset.univ.filter (IsRainbowPath c (r + 1))).card := Finset.card_le_card hsub

/-! ### Walk Prefix Upper Bounds, Overlap Lemma, and Pigeonhole -/

/-- Set of `d`-step non-backtracking walks starting at `v₀` with fixed step colors `cs`. -/
def walkSet {n m t : ℕ} (c : BalancedColoring n m t) (v₀ : Fin n) (d : ℕ) (cs : Fin d → Fin m) :
    Finset (Fin (d + 1) → Fin n) :=
  Finset.univ.filter (fun q => q 0 = v₀ ∧ ∀ i : Fin d, q i.succ ≠ q i.castSucc ∧ c.color (q i.castSucc) (q i.succ) = cs i)

lemma card_walkSet_le {n m t : ℕ} (c : BalancedColoring n m t) (v₀ : Fin n) (d : ℕ) (cs : Fin d → Fin m) :
    (walkSet c v₀ d cs).card ≤ t ^ d := by
  induction d with
  | zero =>
    have hsub : walkSet c v₀ 0 cs ⊆ {fun _ => v₀} := by
      intro q hq
      rw [Finset.mem_singleton]
      have h0 := (Finset.mem_filter.mp hq).2.1
      ext i; fin_cases i; exact congrArg Fin.val h0
    exact (Finset.card_le_card hsub).trans (by simp)
  | succ d ih =>
    let cs0 : Fin d → Fin m := fun i => cs i.castSucc
    let qinit : (Fin (d + 2) → Fin n) → (Fin (d + 1) → Fin n) := fun q i => q i.castSucc
    have hsub : walkSet c v₀ (d + 1) cs ⊆
        (walkSet c v₀ d cs0).biUnion (fun q' =>
          (c.colorNeighbors (q' (Fin.last d)) (cs (Fin.last d))).image (fun x => snocF q' x)) := by
      intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hinit : qinit q ∈ walkSet c v₀ d cs0 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
        · exact hq'.1
        · intro i
          have hi := hq'.2 i.castSucc
          simpa [qinit, Fin.castSucc_succ, cs0] using hi
      have hlast : q (Fin.last (d + 1)) ∈ c.colorNeighbors ((qinit q) (Fin.last d)) (cs (Fin.last d)) := by
        have hstep := hq'.2 (Fin.last d)
        rw [Fin.succ_last] at hstep
        exact c.mem_colorNeighbors.mpr hstep
      refine Finset.mem_biUnion.mpr ⟨qinit q, hinit, Finset.mem_image.mpr ⟨q (Fin.last (d + 1)), hlast, ?_⟩⟩
      ext i
      by_cases hi : i.val < d + 1
      · rw [snocF_lt _ _ i hi]; rfl
      · have hil : i = Fin.last (d + 1) := Fin.ext (by simp; omega)
        subst hil; rw [snocF_last]
    have hcard := Finset.card_le_card hsub
    have hbi : ((walkSet c v₀ d cs0).biUnion (fun q' =>
        (c.colorNeighbors (q' (Fin.last d)) (cs (Fin.last d))).image (fun x => snocF q' x))).card ≤
        ∑ q' ∈ walkSet c v₀ d cs0,
          ((c.colorNeighbors (q' (Fin.last d)) (cs (Fin.last d))).image (fun x => snocF q' x)).card :=
      Finset.card_biUnion_le
    have hstep : ∀ q' : Fin (d + 1) → Fin n,
        ((c.colorNeighbors (q' (Fin.last d)) (cs (Fin.last d))).image (fun x => snocF q' x)).card ≤ t := fun q' =>
      (Finset.card_image_le).trans (by rw [c.card_colorNeighbors])
    calc (walkSet c v₀ (d + 1) cs).card
        ≤ ∑ q' ∈ walkSet c v₀ d cs0, ((c.colorNeighbors (q' (Fin.last d)) (cs (Fin.last d))).image (fun x => snocF q' x)).card :=
          hcard.trans hbi
      _ ≤ ∑ _q' ∈ walkSet c v₀ d cs0, t := Finset.sum_le_sum (fun q' _ => hstep q')
      _ = (walkSet c v₀ d cs0).card * t := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ t ^ d * t := Nat.mul_le_mul_right t (ih cs0)
      _ = t ^ (d + 1) := by rw [pow_succ]

/-- All injective rainbow `r`-paths from `u` to `v` using color set `R`. -/
def pathsUVR {n m t : ℕ} (c : BalancedColoring n m t) (r : ℕ) (u v : Fin n) (R : Finset (Fin m)) :
    Finset (Fin (r + 1) → Fin n) :=
  Finset.univ.filter (fun p => IsRainbowPath c r p ∧ p 0 = u ∧ p (Fin.last r) = v ∧ pathCols c r p = R)

/-- For fixed `u, v` and color set `R` (`R.card = r₀ + 1`), `(pathsUVR c (r₀+1) u v R).card ≤ (r₀+1)! * t ^ r₀`. -/
lemma card_pathsUVR_le {n m t r₀ : ℕ} (c : BalancedColoring n m t)
    (u v : Fin n) (R : Finset (Fin m)) (hR : R.card = r₀ + 1) :
    (pathsUVR c (r₀ + 1) u v R).card ≤ (r₀ + 1).factorial * t ^ r₀ := by
  let eR : Fin (r₀ + 1) ≃ {x : Fin m // x ∈ R} := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let S_perm : Finset (Equiv.Perm (Fin (r₀ + 1))) := Finset.univ
  have hsub : pathsUVR c (r₀ + 1) u v R ⊆
      S_perm.biUnion (fun σ =>
        (walkSet c u r₀ (fun i => (eR (σ i.castSucc)).1)).image (fun q =>
          fun j : Fin (r₀ + 2) => if hj : j.val < r₀ + 1 then q ⟨j.val, hj⟩ else v)) := by
    intro p hp
    have hpd := (Finset.mem_filter.mp hp).2
    rcases hpd with ⟨hp_rain, hpu, hpv, hpR⟩
    have hinj_c : Function.Injective (fun i : Fin (r₀ + 1) => eR.symm ⟨c.color (p i.castSucc) (p i.succ), by
        rw [← hpR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) := by
      intro i j hij
      have h1 := congrArg (fun x => (eR x).1) hij
      simp only [Equiv.apply_symm_apply] at h1
      exact hp_rain.2 i j h1
    let σ : Equiv.Perm (Fin (r₀ + 1)) :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_c, rfl⟩)
    let q : Fin (r₀ + 1) → Fin n := fun i => p i.castSucc
    have hq_mem : q ∈ walkSet c u r₀ (fun i => (eR (σ i.castSucc)).1) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa [q] using hpu
      · intro i
        constructor
        · intro heq
          have := congrArg Fin.val (hp_rain.1 heq)
          simp at this
        · simp only [q, σ, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
          rfl
    refine Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_image.mpr ⟨q, hq_mem, ?_⟩⟩
    ext j
    by_cases hj : j.val < r₀ + 1
    · rw [dif_pos hj]; rfl
    · have hj_last : j = Fin.last (r₀ + 1) := Fin.ext (by simp; omega)
      rw [dif_neg hj, hj_last, hpv]
  have hle := Finset.card_le_card hsub
  have hbi : (S_perm.biUnion (fun σ : Equiv.Perm (Fin (r₀ + 1)) =>
      (walkSet c u r₀ (fun i => (eR (σ i.castSucc)).1)).image (fun q =>
        fun j : Fin (r₀ + 2) => if hj : j.val < r₀ + 1 then q ⟨j.val, hj⟩ else v))).card ≤
      ∑ σ ∈ S_perm, ((walkSet c u r₀ (fun i => (eR (σ i.castSucc)).1)).image (fun q =>
        fun j : Fin (r₀ + 2) => if hj : j.val < r₀ + 1 then q ⟨j.val, hj⟩ else v)).card :=
    Finset.card_biUnion_le
  have hperm_card : S_perm.card = (r₀ + 1).factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hterm : ∀ σ : Equiv.Perm (Fin (r₀ + 1)),
      ((walkSet c u r₀ (fun i => (eR (σ i.castSucc)).1)).image (fun q =>
        fun j : Fin (r₀ + 2) => if hj : j.val < r₀ + 1 then q ⟨j.val, hj⟩ else v)).card ≤ t ^ r₀ := fun σ =>
    (Finset.card_image_le).trans (card_walkSet_le c u r₀ _)
  calc (pathsUVR c (r₀ + 1) u v R).card
      ≤ ∑ σ ∈ S_perm, ((walkSet c u r₀ _).image _).card := hle.trans hbi
    _ ≤ ∑ _σ ∈ S_perm, t ^ r₀ := Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = S_perm.card * t ^ r₀ := by rw [Finset.sum_const, smul_eq_mul]
    _ = (r₀ + 1).factorial * t ^ r₀ := by rw [hperm_card]

/-- Overlap lemma: if `¬ HasRainbow c (graphCycle (r + 3))` (`3 ≤ r`) and `(u, x₁, x₂, v)` is a
simple rainbow 3-path using colors outside `R`, then `(pathsUVR c r u v R).card ≤ 2 * (r - 1) * r! * t ^ (r - 2)`. -/
lemma overlap_paths_le {n m t r : ℕ} (c : BalancedColoring n m t) (hr : 3 ≤ r)
    (hno : ¬ HasRainbow c (graphCycle (r + 3)))
    {u v x₁ x₂ : Fin n} (hux₁ : x₁ ≠ u) (hx₂v : x₂ ≠ v) (hx₁₂ : x₂ ≠ x₁)
    (hx₁v : x₁ ≠ v) (hx₂u : x₂ ≠ u)
    (R : Finset (Fin m)) (hR : R.card = r)
    (hc₁ : c.color u x₁ ∉ R) (hc₂ : c.color x₁ x₂ ∉ R) (hc₃ : c.color x₂ v ∉ R)
    (h12 : c.color u x₁ ≠ c.color x₁ x₂)
    (h13 : c.color u x₁ ≠ c.color x₂ v)
    (h23 : c.color x₁ x₂ ≠ c.color x₂ v) :
    (pathsUVR c r u v R).card ≤ 2 * (r - 1) * r.factorial * t ^ (r - 2) := by
  let eR : Fin r ≃ {x : Fin m // x ∈ R} := (Fintype.equivFinOfCardEq (by simp [hR])).symm
  let Wset : Finset (Fin n) := {x₁, x₂}
  let PosSet : Finset (Fin (r - 1)) := Finset.univ
  let S_perm : Finset (Equiv.Perm (Fin r)) := Finset.univ
  let triples := (Wset ×ˢ PosSet) ×ˢ S_perm
  let bucket : (Fin n × Fin (r - 1)) × Equiv.Perm (Fin r) → Finset (Fin (r + 1) → Fin n) :=
    fun ⟨⟨w, pos⟩, σ⟩ =>
      let d₁ := pos.val
      let d₂ := r - 2 - pos.val
      let cs₁ : Fin d₁ → Fin m := fun i => (eR (σ ⟨i.val, by omega⟩)).1
      let cs₂ : Fin d₂ → Fin m := fun i => (eR (σ ⟨r - 1 - i.val, by omega⟩)).1
      ((walkSet c u d₁ cs₁) ×ˢ (walkSet c v d₂ cs₂)).image (fun qq =>
        fun j : Fin (r + 1) =>
          if hj1 : j.val ≤ d₁ then qq.1 ⟨j.val, by omega⟩
          else if hj2 : j.val = d₁ + 1 then w
          else qq.2 ⟨r - j.val, by omega⟩)
  have hsub : pathsUVR c r u v R ⊆ triples.biUnion bucket := by
    intro p hp
    have hpd := (Finset.mem_filter.mp hp).2
    rcases hpd with ⟨hp_rain, hpu, hpv, hpR⟩
    have hhit : ∃ j : Fin (r + 1), p j = x₁ ∨ p j = x₂ := by
      by_contra hnone
      push Not at hnone
      apply hno
      apply hasRainbow_graphCycle_of_disjoint_paths c hr R p hp_rain.1 hp_rain.2
      · intro i; rw [← hpR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      · exact hx₁₂
      · simpa [hpu] using hc₁
      · exact hc₂
      · simpa [hpv] using hc₃
      · simpa [hpu] using h12
      · simpa [hpu, hpv] using h13
      · simpa [hpv] using h23
      · exact fun j => (hnone j).1
      · exact fun j => (hnone j).2
    rcases hhit with ⟨j0, hj0⟩
    have hj0_gt0 : 0 < j0.val := by
      by_contra h0
      have hjz : j0 = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.not_lt.mp h0))
      subst hjz; rw [hpu] at hj0
      rcases hj0 with h | h
      · exact hux₁ h.symm
      · exact hx₂u h.symm
    have hj0_ltr : j0.val < r := by
      by_contra hge
      have hjl : j0 = Fin.last r := Fin.ext (by simp; omega)
      subst hjl; rw [hpv] at hj0
      rcases hj0 with h | h
      · exact hx₁v h.symm
      · exact hx₂v h.symm
    let w : Fin n := p j0
    have hw_mem : w ∈ Wset := by
      rcases hj0 with h | h <;> simp [Wset, w, h]
    let pos : Fin (r - 1) := ⟨j0.val - 1, by omega⟩
    have hinj_c : Function.Injective (fun i : Fin r => eR.symm ⟨c.color (p i.castSucc) (p i.succ), by
        rw [← hpR]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩) := by
      intro i j hij
      have h1 := congrArg (fun x => (eR x).1) hij
      simp only [Equiv.apply_symm_apply] at h1
      exact hp_rain.2 i j h1
    let σ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective _ ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj_c, rfl⟩)
    let d₁ := pos.val
    let d₂ := r - 2 - pos.val
    let cs₁ : Fin d₁ → Fin m := fun i => (eR (σ ⟨i.val, by omega⟩)).1
    let cs₂ : Fin d₂ → Fin m := fun i => (eR (σ ⟨r - 1 - i.val, by omega⟩)).1
    let q₁ : Fin (d₁ + 1) → Fin n := fun i => p ⟨i.val, by omega⟩
    let q₂ : Fin (d₂ + 1) → Fin n := fun i => p ⟨r - i.val, by omega⟩
    have hq₁_mem : q₁ ∈ walkSet c u d₁ cs₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · simpa [q₁] using hpu
      · intro i
        constructor
        · intro heq
          have := congrArg Fin.val (hp_rain.1 heq)
          simp at this
        · dsimp [q₁, cs₁, σ]
          simp only [Equiv.apply_symm_apply]
    have hq₂_mem : q₂ ∈ walkSet c v d₂ cs₂ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · change p ⟨r - 0, by omega⟩ = v
        have hlr : (⟨r - 0, by omega⟩ : Fin (r + 1)) = Fin.last r := by ext; simp
        rw [hlr, hpv]
      · intro i
        constructor
        · intro heq
          have := congrArg Fin.val (hp_rain.1 heq)
          simp at this
          omega
        · dsimp [q₂, cs₂, σ]
          simp only [Equiv.apply_symm_apply]
          rw [c.symm]
          let idx : Fin r := ⟨r - 1 - i.val, by omega⟩
          have he1 : (⟨r - (i.val + 1), by omega⟩ : Fin (r + 1)) = idx.castSucc := by ext; dsimp [idx]; omega
          have he2 : (⟨r - i.val, by omega⟩ : Fin (r + 1)) = idx.succ := by ext; dsimp [idx]; omega
          change c.color (p ⟨r - (i.val + 1), by omega⟩) (p ⟨r - i.val, by omega⟩) =
            c.color (p idx.castSucc) (p idx.succ)
          rw [he1, he2]
    refine Finset.mem_biUnion.mpr ⟨⟨⟨w, pos⟩, σ⟩, ?_, Finset.mem_image.mpr ⟨(q₁, q₂), Finset.mem_product.mpr ⟨hq₁_mem, hq₂_mem⟩, ?_⟩⟩
    · exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hw_mem, Finset.mem_univ _⟩, Finset.mem_univ _⟩
    · ext j
      by_cases hj1 : j.val ≤ d₁
      · rw [dif_pos hj1]
      · by_cases hj2 : j.val = d₁ + 1
        · rw [dif_neg hj1, dif_pos hj2]
          have hjj0 : j0 = j := Fin.ext (by dsimp [d₁, pos] at hj2; omega)
          exact congrArg Fin.val (congrArg p hjj0)
        · rw [dif_neg hj1, dif_neg hj2]
          dsimp [q₂]
          exact congrArg Fin.val (congrArg p (Fin.ext (by have := j.isLt; dsimp; omega)))
  have hle := Finset.card_le_card hsub
  have hbi : (triples.biUnion bucket).card ≤ ∑ x ∈ triples, (bucket x).card := Finset.card_biUnion_le
  have hterm : ∀ x ∈ triples, (bucket x).card ≤ t ^ (r - 2) := by
    rintro ⟨⟨w, pos⟩, σ⟩ _
    have hc1 : (bucket ((w, pos), σ)).card ≤
        (walkSet c u pos.val (fun i => (eR (σ ⟨i.val, by omega⟩)).1)).card *
        (walkSet c v (r - 2 - pos.val) (fun i => (eR (σ ⟨r - 1 - i.val, by omega⟩)).1)).card :=
      (Finset.card_image_le).trans (Finset.card_product _ _).le
    have hc2 := Nat.mul_le_mul
      (card_walkSet_le c u pos.val (fun i => (eR (σ ⟨i.val, by omega⟩)).1))
      (card_walkSet_le c v (r - 2 - pos.val) (fun i => (eR (σ ⟨r - 1 - i.val, by omega⟩)).1))
    rw [← pow_add, show pos.val + (r - 2 - pos.val) = r - 2 by omega] at hc2
    exact hc1.trans hc2
  have htri_card : triples.card ≤ 2 * (r - 1) * r.factorial := by
    rw [Finset.card_product, Finset.card_product]
    have hw : Wset.card ≤ 2 := Finset.card_le_two
    have hp : PosSet.card = r - 1 := by simp [PosSet]
    have hs : S_perm.card = r.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [hp, hs]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hw)
  calc (pathsUVR c r u v R).card
      ≤ ∑ x ∈ triples, (bucket x).card := hle.trans hbi
    _ ≤ ∑ _x ∈ triples, t ^ (r - 2) := Finset.sum_le_sum hterm
    _ = triples.card * t ^ (r - 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * (r - 1) * r.factorial * t ^ (r - 2) := Nat.mul_le_mul_right _ htri_card

/-! ### Subcube Double-Counting Bound on Rainbow 3-Walks (`B = univ \ R`) -/

/-- Exact `Finset` counting bound on `S = {(x₁, x₂) : x₁ ≠ u, x₂ ≠ x₁, x₂ ≠ v, c(u,x₁) ∈ B, c(x₁,x₂) ∈ B, c(u,x₁) ≠ c(x₁,x₂)}`. -/
lemma subcube_S_bounds {n m t : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    {u v : Fin n} (huv : u ≠ v) (R : Finset (Fin m)) :
    let B := Finset.univ \ R
    let S := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B ∧ c.color p.1 p.2 ∈ B ∧ c.color u p.1 ≠ c.color p.1 p.2)
    B.card * (B.card - 1) * t ^ 2 ≤ S.card + m * t ∧
    S.card ≤ (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1)).card +
             (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2)).card +
             (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R)).card +
             (Finset.univ.filter (fun p : Fin n × Fin n =>
               p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
               c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B)).card := by
  intro B S
  constructor
  · -- Lower bound on S.card: enumerate (a ∈ B, b ∈ B \ {a}, x₁ ∈ N_a(u), x₂ ∈ N_b(x₁))
    let AllPairs : Finset (Fin n × Fin n) :=
      B.biUnion (fun a => (B.erase a).biUnion (fun b => (c.colorNeighbors u a) ×ˢ (Finset.univ)))
    -- Better: inject ((a, x₁), (b, x₂)) -> (x₁, x₂)!
    let Raw := ((B.biUnion (fun a => c.colorNeighbors u a)).biUnion (fun x₁ =>
      ((B.erase (c.color u x₁)).biUnion (fun b => c.colorNeighbors x₁ b)).image (fun x₂ => (x₁, x₂))))
    have hRaw_card : Raw.card = B.card * (B.card - 1) * t ^ 2 := by
      have hX_disj : Set.PairwiseDisjoint (B : Set (Fin m)) (fun a => c.colorNeighbors u a) := by
        intro a1 _ a2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro x h1 h2; exact hne ((c.mem_colorNeighbors.mp h1).2.symm.trans (c.mem_colorNeighbors.mp h2).2)
      have hX_card : (B.biUnion (fun a => c.colorNeighbors u a)).card = B.card * t := by
        rw [Finset.card_biUnion hX_disj]
        simp [c.card_colorNeighbors]
      rw [Finset.card_biUnion]
      · have hterm : ∀ x₁ ∈ B.biUnion (fun a => c.colorNeighbors u a),
            (((B.erase (c.color u x₁)).biUnion (fun b => c.colorNeighbors x₁ b)).image (fun x₂ => (x₁, x₂))).card =
              (B.card - 1) * t := by
          intro x₁ hx₁
          rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2)]
          rw [Finset.card_biUnion]
          · rcases Finset.mem_biUnion.mp hx₁ with ⟨a, haB, hxa⟩
            have hcua : c.color u x₁ = a := (c.mem_colorNeighbors.mp hxa).2
            rw [hcua]
            calc ∑ b ∈ B.erase a, (c.colorNeighbors x₁ b).card
                = ∑ _b ∈ B.erase a, t := Finset.sum_congr rfl (fun b _ => c.card_colorNeighbors x₁ b)
              _ = (B.erase a).card * t := by rw [Finset.sum_const, smul_eq_mul]
              _ = (B.card - 1) * t := by rw [Finset.card_erase_of_mem haB]
          · intro b1 _ b2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
            intro x h1 h2; exact hne ((c.mem_colorNeighbors.mp h1).2.symm.trans (c.mem_colorNeighbors.mp h2).2)
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hX_card, smul_eq_mul]
        ring
      · intro x1 _ x2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    have hRaw_sub : Raw ⊆ S ∪ (Finset.univ.image (fun x₁ : Fin n => (x₁, v))) := by
      intro ⟨x₁, x₂⟩ hp
      by_cases hv : x₂ = v
      · subst hv; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · refine Finset.mem_union_left _ ?_
        rcases Finset.mem_biUnion.mp hp with ⟨x₁', hx₁', hi⟩
        rcases Finset.mem_image.mp hi with ⟨x₂', hx₂', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases Finset.mem_biUnion.mp hx₁' with ⟨a, haB, hxa⟩
        rcases Finset.mem_biUnion.mp hx₂' with ⟨b, hbB, hxb⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        have hxb' := c.mem_colorNeighbors.mp hxb
        have hne_ab : c.color u x₁' ≠ c.color x₁' x₂' := by
          rw [hxa'.2, hxb'.2]
          intro heq
          have hb_ne : b ≠ c.color u x₁' := (Finset.mem_erase.mp hbB).1
          rw [hxa'.2] at hb_ne
          exact hb_ne heq.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa'.1, hxb'.1, hv, ?_, ?_, hne_ab⟩
        · rwa [hxa'.2]
        · rw [hxb'.2]; exact (Finset.mem_erase.mp hbB).2
    have hRaw_v_sub : Raw.filter (fun p => p.2 = v) ⊆ (Finset.univ.erase u).image (fun x₁ => (x₁, v)) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := Finset.mem_filter.mp hp
      rcases Finset.mem_biUnion.mp hpf.1 with ⟨x₁', hx₁', hi⟩
      rcases Finset.mem_image.mp hi with ⟨x₂', _, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rcases Finset.mem_biUnion.mp hx₁' with ⟨a, _, hxa⟩
      have hv_eq : x₂' = v := hpf.2
      subst hv_eq
      exact Finset.mem_image.mpr ⟨x₁', Finset.mem_erase.mpr ⟨(c.mem_colorNeighbors.mp hxa).1, Finset.mem_univ _⟩, rfl⟩
    have hRaw_sub2 : Raw ⊆ S ∪ Raw.filter (fun p => p.2 = v) := by
      intro ⟨x₁, x₂⟩ hp
      by_cases hv : x₂ = v
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, hv⟩)
      · refine Finset.mem_union_left _ ?_
        rcases Finset.mem_biUnion.mp hp with ⟨x₁', hx₁', hi⟩
        rcases Finset.mem_image.mp hi with ⟨x₂', hx₂', heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases Finset.mem_biUnion.mp hx₁' with ⟨a, haB, hxa⟩
        rcases Finset.mem_biUnion.mp hx₂' with ⟨b, hbB, hxb⟩
        have hxa' := c.mem_colorNeighbors.mp hxa
        have hxb' := c.mem_colorNeighbors.mp hxb
        have hne_ab : c.color u x₁' ≠ c.color x₁' x₂' := by
          rw [hxa'.2, hxb'.2]
          intro heq
          have hb_ne : b ≠ c.color u x₁' := (Finset.mem_erase.mp hbB).1
          rw [hxa'.2] at hb_ne
          exact hb_ne heq.symm
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxa'.1, hxb'.1, hv, ?_, ?_, hne_ab⟩
        · rwa [hxa'.2]
        · rw [hxb'.2]; exact (Finset.mem_erase.mp hbB).2
    have h1 := (Finset.card_le_card hRaw_sub2).trans (Finset.card_union_le _ _)
    have h2 : (Raw.filter (fun p => p.2 = v)).card ≤ m * t := by
      have h3 := (Finset.card_le_card hRaw_v_sub).trans Finset.card_image_le
      have hc_er : ((Finset.univ : Finset (Fin n)).erase u).card = m * t := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hn]; omega
      exact h3.trans hc_er.le
    omega
  · -- Upper bound partition of S by c(x₂, v)
    have hcov : S ⊆
        Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color u p.1) ∪
        Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2) ∪
        Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v ∈ R) ∪
        Finset.univ.filter (fun p => p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧
          c.color u p.1 ≠ c.color p.2 v ∧ c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B) := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).2
      by_cases h1 : c.color p.2 v = c.color u p.1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h1⟩)))
      · by_cases h2 : c.color p.2 v = c.color p.1 p.2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h2⟩)))
        · by_cases h3 : c.color p.2 v ∈ R
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp, h3⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp,
              hpS.2.2.2.2.2, Ne.symm h1, Ne.symm h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h3⟩⟩)
    have hle := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color u p.1) ∪
       Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2) ∪
       Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v ∈ R))
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧
          c.color u p.1 ≠ c.color p.2 v ∧ c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B))
    have hu2 := Finset.card_union_le
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color u p.1) ∪
       Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2))
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v ∈ R))
    have hu3 := Finset.card_union_le
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color u p.1))
      (Finset.univ.filter (fun p => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2))
    omega

/-- Upper bounds for the three bad subsets `S₁`, `S₂`, `S_R` of `S`. -/
lemma subcube_bad_cards {n m t : ℕ} (c : BalancedColoring n m t) (u v : Fin n) (R : Finset (Fin m)) :
    let B := Finset.univ \ R
    let S := Finset.univ.filter (fun p : Fin n × Fin n =>
      p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B ∧ c.color p.1 p.2 ∈ B ∧ c.color u p.1 ≠ c.color p.1 p.2)
    (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1)).card ≤ B.card * t ^ 2 ∧
    (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2)).card ≤ B.card * t ^ 2 ∧
    (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R)).card ≤ R.card * B.card * t ^ 2 := by
  intro B S
  refine ⟨?_, ?_, ?_⟩
  · -- S₁ ⊆ B.biUnion (fun a => (N_a(u)) ×ˢ (N_a(v)))
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1) ⊆
        B.biUnion (fun a => (c.colorNeighbors u a) ×ˢ (c.colorNeighbors v a)) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      refine Finset.mem_biUnion.mpr ⟨c.color u x₁, hS.2.2.2.1, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]; exact hpf.2⟩
    calc _ ≤ (B.biUnion (fun a => (c.colorNeighbors u a) ×ˢ (c.colorNeighbors v a))).card := Finset.card_le_card hsub
      _ ≤ ∑ a ∈ B, ((c.colorNeighbors u a) ×ˢ (c.colorNeighbors v a)).card := Finset.card_biUnion_le
      _ = ∑ _a ∈ B, t ^ 2 := Finset.sum_congr rfl (fun a _ => by
          rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq])
      _ = B.card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  · -- S₂ ⊆ B.biUnion (fun b => (N_b(v)).biUnion (fun x₂ => (N_b(x₂)).image (fun x₁ => (x₁, x₂))))
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2) ⊆
        B.biUnion (fun b => (c.colorNeighbors v b).biUnion (fun x₂ => (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      refine Finset.mem_biUnion.mpr ⟨c.color x₁ x₂, hS.2.2.2.2.1, Finset.mem_biUnion.mpr ⟨x₂, ?_,
        Finset.mem_image.mpr ⟨x₁, ?_, rfl⟩⟩⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]; exact hpf.2⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.2.1.symm, by rw [c.symm]⟩
    have hterm : ∀ b ∈ B,
        ((c.colorNeighbors v b).biUnion (fun x₂ => (c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 := by
      intro b _
      calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v b, ((c.colorNeighbors x₂ b).image (fun x₁ => (x₁, x₂))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _x₂ ∈ c.colorNeighbors v b, t := Finset.sum_le_sum (fun x₂ _ =>
            (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
        _ = t ^ 2 := by simp [c.card_colorNeighbors]; ring
    calc _ ≤ (B.biUnion (fun b => (c.colorNeighbors v b).biUnion _)).card := Finset.card_le_card hsub
      _ ≤ ∑ b ∈ B, ((c.colorNeighbors v b).biUnion _).card := Finset.card_biUnion_le
      _ ≤ ∑ _b ∈ B, t ^ 2 := Finset.sum_le_sum hterm
      _ = B.card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul]
  · -- S_R ⊆ (R ×ˢ B).biUnion (fun cr => (N_{cr.2}(u)) ×ˢ (N_{cr.1}(v)))
    have hsub : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R) ⊆
        (R ×ˢ B).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      refine Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color u x₁),
        Finset.mem_product.mpr ⟨hpf.2, hS.2.2.2.1⟩, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩
      · exact c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩
    calc _ ≤ ((R ×ˢ B).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ cr ∈ R ×ˢ B, ((c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)).card :=
          Finset.card_biUnion_le
      _ = ∑ _cr ∈ R ×ˢ B, t ^ 2 := Finset.sum_congr rfl (fun cr _ => by
          rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors, sq])
      _ = R.card * B.card * t ^ 2 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_product, mul_assoc]

/-! ### Theorem 1: Uniform $C_k$ Theorem ($k \ge 6, m \ge 2k - 2$) -/

/-- Strict Bernoulli lower bound for the tail product `∏_{j=1}^d (t - j)` when `d ≥ 2`:
`t ^ (d - 1) * (t - d * (d + 1) / 2) < ∏ j ∈ Finset.Ico 1 (d + 1), (t - j)` whenever `t ≥ d * (d + 1) / 2`. -/
lemma prod_Ico_strict_gt {d t : ℕ} (hd : 2 ≤ d) (ht : d * (d + 1) / 2 ≤ t) :
    t ^ (d - 1) * (t - d * (d + 1) / 2) < ∏ j ∈ Finset.Ico 1 (d + 1), (t - j) := by
  induction d with
  | zero => omega
  | succ d ih =>
    by_cases hd2 : d = 1
    · subst hd2
      have hIco : Finset.Ico 1 3 = {1, 2} := by decide
      rw [hIco, Finset.prod_pair (by decide)]
      have hsum : (1 + 1) * (1 + 1 + 1) / 2 = 3 := by decide
      rw [hsum]
      have hpow1 : t ^ (1 + 1 - 1) = t := by simp
      rw [hpow1]
      have h3 : 3 ≤ t := by omega
      zify [show 1 ≤ t by omega, show 2 ≤ t by omega, h3]
      nlinarith
    · have hd2' : 2 ≤ d := by omega
      have hht : (d + 1) * (d + 2) / 2 ≤ t := by simpa [show d + 1 + 1 = d + 2 by omega] using ht
      have htri : d * (d + 1) / 2 + (d + 1) = (d + 1) * (d + 2) / 2 := by
        have h1 : d * (d + 1) + 2 * (d + 1) = (d + 1) * (d + 2) := by ring
        omega
      have ht' : d * (d + 1) / 2 ≤ t := by
        have hle : d * (d + 1) ≤ (d + 1) * (d + 2) := by nlinarith
        exact (Nat.div_le_div_right hle).trans hht
      have ih_d := ih hd2' ht'
      have hIco : Finset.Ico 1 (d + 2) = insert (d + 1) (Finset.Ico 1 (d + 1)) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hIco, Finset.prod_insert (by simp), mul_comm (t - (d + 1))]
      have hpos : 0 < t - (d + 1) := by
        have hlt : (d + 2) * 2 ≤ (d + 1) * (d + 2) := by nlinarith
        have hdiv : d + 2 ≤ (d + 1) * (d + 2) / 2 := (Nat.le_div_iff_mul_le (by norm_num)).mpr hlt
        omega
      have hmul : t ^ (d - 1) * (t - d * (d + 1) / 2) * (t - (d + 1)) <
          (∏ j ∈ Finset.Ico 1 (d + 1), (t - j)) * (t - (d + 1)) :=
        Nat.mul_lt_mul_of_pos_right ih_d hpos
      have halg : t ^ d * (t - (d + 1) * (d + 2) / 2) ≤
          t ^ (d - 1) * (t - d * (d + 1) / 2) * (t - (d + 1)) := by
        have hpow : t ^ d = t ^ (d - 1) * t := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
        rw [hpow, mul_assoc, mul_assoc]
        apply Nat.mul_le_mul_left
        set S := d * (d + 1) / 2
        have hSt : S + (d + 1) ≤ t := by rw [htri]; exact hht
        have halg_nat : t * (t - (S + (d + 1))) ≤ (t - S) * (t - (d + 1)) := by
          zify [show S + (d + 1) ≤ t by omega, show S ≤ t by omega, show d + 1 ≤ t by omega]
          have hS0 : (0 : ℤ) ≤ S := by positivity
          nlinarith
        rw [← htri]
        exact halg_nat
      exact lt_of_le_of_lt halg hmul

private lemma prod_range_sub_eq_choose_mul_factorial (m r : ℕ) :
    ∏ j ∈ Finset.range r, (m - j) = Nat.choose m r * r.factorial := by
  have hdesc : ∏ j ∈ Finset.range r, (m - j) = m.descFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ]
      ring
  rw [hdesc, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- **Uniform Cycle Theorem ($C_k$ for all $k \ge 6, m \ge 2k - 2$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $k \ge 6$, $m \ge 2k - 2$, and
$t \ge 2(k - 4)m + (k - 4)(k - 3)/2$ contains a rainbow copy of $C_k$. -/
theorem hasRainbow_Ck_ge_2k_sub_2 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 6 ≤ k) (hm : 2 * k - 2 ≤ m)
    (ht : 2 * (k - 4) * m + (k - 4) * (k - 3) / 2 ≤ t) :
    HasRainbow c (graphCycle k) := by
  let r := k - 3
  have hr : 3 ≤ r := by omega
  have hkr : r + 3 = k := by omega
  rw [← hkr]
  by_contra hno
  have hrm : r ≤ m := by omega
  have hrt : r ≤ t := by
    have hprod6 : 2 * 3 ≤ (k - 4) * (k - 3) := Nat.mul_le_mul (by omega) (by omega)
    have hdiv3 : 3 ≤ (k - 4) * (k - 3) / 2 := by omega
    have h4k : 4 ≤ 2 * (k - 4) := by omega
    have hrkm : r ≤ 2 * (k - 4) * m := by
      calc r ≤ m := hrm
        _ ≤ 4 * m := by omega
        _ ≤ 2 * (k - 4) * m := Nat.mul_le_mul_right m h4k
    omega
  have hlb_all := rainbow_path_count_lb c hn r (by omega) hrm hrt
  -- Partition univ.filter (IsRainbowPath c r) by (p 0, p (Fin.last r), pathCols c r p)
  let UV := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Rs := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  let keys := UV ×ˢ Rs
  have hsub : Finset.univ.filter (IsRainbowPath c r) ⊆
      keys.biUnion (fun uvR => pathsUVR c r uvR.1.1 uvR.1.2 uvR.2) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨((p 0, p (Fin.last r)), pathCols c r p), ?_, ?_⟩
    · refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_pathCols_of_isRainbowPath c hpr⟩⟩
      intro heq
      have := congrArg Fin.val (hpr.1 heq)
      simp at this
      omega
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, rfl, rfl, rfl⟩
  have hUV_card : UV.card = n * (m * t) := by
    have hpart : UV = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h.symm, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h.symm
    rw [hpart, Finset.card_biUnion]
    · have ht1 : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = m * t := fun u => by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]; omega
      simp [ht1]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hRs_card : Rs.card = Nat.choose m r := by simp [Rs]
  have hkeys_card : keys.card = n * m * t * Nat.choose m r := by
    rw [Finset.card_product, hUV_card, hRs_card]; ring
  -- Assume for contradiction that every (u, v, R) in keys has pathsUVR.card <= 2 * (r - 1) * r! * t ^ (r - 2)
  have hex_heavy : ∃ uvR ∈ keys, 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r uvR.1.1 uvR.1.2 uvR.2).card := by
    by_contra hall
    push Not at hall
    have hle_tot : (Finset.univ.filter (IsRainbowPath c r)).card ≤
        keys.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by
      calc (Finset.univ.filter (IsRainbowPath c r)).card
          ≤ (keys.biUnion (fun uvR => pathsUVR c r uvR.1.1 uvR.1.2 uvR.2)).card := Finset.card_le_card hsub
        _ ≤ ∑ uvR ∈ keys, (pathsUVR c r uvR.1.1 uvR.1.2 uvR.2).card := Finset.card_biUnion_le
        _ ≤ ∑ _uvR ∈ keys, (2 * (r - 1) * r.factorial * t ^ (r - 2)) := Finset.sum_le_sum hall
        _ = keys.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by rw [Finset.sum_const, smul_eq_mul]
    have hcomb := hlb_all.trans hle_tot
    -- Split ∏ range r into (∏ range r (m - j)) * (t * ∏ Ico 1 r (t - j))
    have hprod_split : ∏ j ∈ Finset.range r, ((m - j) * (t - j)) =
        (∏ j ∈ Finset.range r, (m - j)) * (t * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      have hrng : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrng, Finset.prod_insert (by simp)]
      simp
    have hdesc : ∏ j ∈ Finset.range r, (m - j) = Nat.choose m r * r.factorial :=
      prod_range_sub_eq_choose_mul_factorial m r
    rw [hprod_split, hdesc, hkeys_card] at hcomb
    have hpos_f : 0 < n * t * Nat.choose m r * r.factorial := by
      have hn0 : 0 < n := by omega
      have ht0 : 0 < t := by omega
      have hc0 : 0 < Nat.choose m r := Nat.choose_pos hrm
      have hf0 : 0 < r.factorial := Nat.factorial_pos r
      positivity
    have hcomb2 : (n * t * Nat.choose m r * r.factorial) * (∏ j ∈ Finset.Ico 1 r, (t - j)) ≤
        (n * t * Nat.choose m r * r.factorial) * (2 * (r - 1) * m * t ^ (r - 2)) := by
      calc (n * t * Nat.choose m r * r.factorial) * (∏ j ∈ Finset.Ico 1 r, (t - j))
          = n * (Nat.choose m r * r.factorial * (t * ∏ j ∈ Finset.Ico 1 r, (t - j))) := by ring
        _ ≤ n * m * t * Nat.choose m r * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := hcomb
        _ = (n * t * Nat.choose m r * r.factorial) * (2 * (r - 1) * m * t ^ (r - 2)) := by ring
    have hsimp := Nat.le_of_mul_le_mul_left hcomb2 hpos_f
    have hstrict : 2 * (r - 1) * m * t ^ (r - 2) < ∏ j ∈ Finset.Ico 1 r, (t - j) := by
      have hr1 : r - 1 = k - 4 := by omega
      have hr2 : r = k - 3 := by omega
      have hber := prod_Ico_strict_gt (d := r - 1) (t := t) (by omega) (by
        rw [hr1, show k - 4 + 1 = k - 3 by omega]
        omega)
      rw [show r - 1 + 1 = r by omega, show r - 1 - 1 = r - 2 by omega] at hber
      have hlin : 2 * (r - 1) * m ≤ t - (r - 1) * r / 2 := by
        rw [hr1, hr2]
        omega
      have hstep : 2 * (r - 1) * m * t ^ (r - 2) ≤ t ^ (r - 2) * (t - (r - 1) * r / 2) := by
        calc 2 * (r - 1) * m * t ^ (r - 2) = t ^ (r - 2) * (2 * (r - 1) * m) := by ring
          _ ≤ t ^ (r - 2) * (t - (r - 1) * r / 2) := Nat.mul_le_mul_left _ hlin
      exact lt_of_le_of_lt hstep hber
    omega
  -- Now we have (u, v, R) with pathsUVR.card > 2*(r-1)*r!*t^(r-2), so NO good rainbow 3-path exists in B = univ \ R!
  rcases hex_heavy with ⟨⟨⟨u, v⟩, R⟩, hmem, hheavy⟩
  rw [Finset.mem_product] at hmem
  have huv : u ≠ v := (Finset.mem_filter.mp hmem.1).2
  have hR_card : R.card = r := (Finset.mem_powersetCard.mp hmem.2).2
  let B := Finset.univ \ R
  have hB_card : B.card = m - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR_card]
  have hsub_bnd := subcube_S_bounds c hn huv R
  have hbad := subcube_bad_cards c u v R
  -- The good rainbow-B subset of S MUST be empty, otherwise overlap_paths_le contradicts hheavy!
  have hgood_zero : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B ∧ c.color p.1 p.2 ∈ B ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
      c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨x₁, x₂⟩ hp
    have hpd := (Finset.mem_filter.mp hp).2
    have hS := (Finset.mem_filter.mp hpd.1).2
    have hsim := walk3_simple_of_distinct_colors c hpd.2.1 hpd.2.2.2.1
    have hov := overlap_paths_le c hr hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R hR_card
      (Finset.mem_sdiff.mp hS.2.2.2.1).2
      (Finset.mem_sdiff.mp hS.2.2.2.2.1).2
      (Finset.mem_sdiff.mp hpd.2.2.2.2).2
      hpd.2.1 hpd.2.2.1 hpd.2.2.2.1
    exact absurd hov (not_le_of_gt (by simpa using hheavy))
  -- Combine subcube inequalities: |B|*(|B|-1)*t^2 ≤ (|R|+2)*|B|*t^2 + m*t
  have hcontra : B.card * (B.card - 1) * t ^ 2 ≤ (R.card + 2) * B.card * t ^ 2 + m * t := by
    have h1 := hsub_bnd.1
    have h2 := hsub_bnd.2
    have hb1 := hbad.1
    have hb2 := hbad.2.1
    have hbr := hbad.2.2
    have hgood0 : (Finset.univ.filter (fun p : Fin n × Fin n =>
        p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
          p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R ∧
          c.color p.1 p.2 ∈ Finset.univ \ R ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
        c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
        c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ Finset.univ \ R)).card = 0 := by
      dsimp only [B] at hgood_zero
      exact hgood_zero
    rw [hgood0] at h2
    have hbad_sum :
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R ∧
            c.color p.1 p.2 ∈ Finset.univ \ R ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
          c.color p.2 v = c.color u p.1)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R ∧
            c.color p.1 p.2 ∈ Finset.univ \ R ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
          c.color p.2 v = c.color p.1 p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n =>
          p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
            p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R ∧
            c.color p.1 p.2 ∈ Finset.univ \ R ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
          c.color p.2 v ∈ R)).card ≤
        (Finset.univ \ R).card * t ^ 2 + (Finset.univ \ R).card * t ^ 2 +
        R.card * (Finset.univ \ R).card * t ^ 2 :=
      Nat.add_le_add (Nat.add_le_add hb1 hb2) hbr
    have hS_le : (Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R ∧
        c.color p.1 p.2 ∈ Finset.univ \ R ∧ c.color u p.1 ≠ c.color p.1 p.2)).card ≤
        (R.card + 2) * (Finset.univ \ R).card * t ^ 2 := by
      calc _ ≤ _ + 0 := h2
        _ ≤ (Finset.univ \ R).card * t ^ 2 + (Finset.univ \ R).card * t ^ 2 +
            R.card * (Finset.univ \ R).card * t ^ 2 := hbad_sum
        _ = (R.card + 2) * (Finset.univ \ R).card * t ^ 2 := by ring
    exact h1.trans (Nat.add_le_add_right hS_le (m * t))
  rw [hB_card, hR_card] at hcontra
  -- Since m >= 2*r + 4, (m - r - 1) - (r + 2) = m - 2*r - 3 >= 1, and B = m - r >= k - 3 >= 3!
  -- Thus (m - r) * (m - 2*r - 3) * t^2 <= m * t, contradicting t >= 2*(r-1)*m >= m!
  have hm_ge : 2 * r + 4 ≤ m := by omega
  have ht0 : 0 < t := by omega
  have ht_gt : m < (m - r) * (m - 2 * r - 3) * t := by
    have h1 : 3 ≤ m - r := by omega
    have h2 : 1 ≤ m - 2 * r - 3 := by omega
    have h4k : 4 ≤ 2 * (k - 4) := by omega
    have hkm : m < 2 * (k - 4) * m := by
      calc m < 4 * m := by omega
        _ ≤ 2 * (k - 4) * m := Nat.mul_le_mul_right m h4k
    have h3 : m < t := by omega
    calc m < t := h3
      _ = 1 * t := (one_mul t).symm
      _ ≤ (m - r) * (m - 2 * r - 3) * t := Nat.mul_le_mul_right t (by nlinarith)
  have hcontra2 : (m - r) * (m - 2 * r - 3) * t * t ≤ m * t := by
    have hB_gt0 : 1 ≤ m - r := by omega
    have h2r : 2 * r ≤ m := by omega
    have h2r3 : 3 ≤ m - 2 * r := by omega
    zify [show r ≤ m by omega, h2r, hB_gt0, h2r3] at hcontra ⊢
    have hid : ((m : ℤ) - r) * ((m : ℤ) - 2 * r - 3) * (t : ℤ) * t =
        ((m : ℤ) - r) * ((m : ℤ) - r - 1) * (t : ℤ) ^ 2 - (r + 2) * ((m : ℤ) - r) * (t : ℤ) ^ 2 := by ring
    linarith
  have hle := Nat.le_of_mul_le_mul_right hcontra2 ht0
  exact absurd ht_gt (not_lt_of_ge hle)

/-- **Sharpened $C_7$ at $m = 11$**: Every balanced `11`-coloring of $K_{11t+1}$ with $t \ge 77$
contains a rainbow copy of $C_7$. -/
theorem hasRainbow_C7_m11 {n t : ℕ} (c : BalancedColoring n 11 t)
    (hn : n = 11 * t + 1) (ht : 77 ≤ t) :
    HasRainbow c graphC7 := by
  change HasRainbow c (graphCycle (4 + 3))
  by_contra hno
  have hlb_all := rainbow_path_count_lb c hn 4 (by omega) (by omega) (by omega)
  let UV := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Rs := Finset.powersetCard 4 (Finset.univ : Finset (Fin 11))
  have hsub : Finset.univ.filter (IsRainbowPath c 4) ⊆
      UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨(p 0, p (Fin.last 4)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_biUnion.mpr ⟨pathCols c 4 p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_pathCols_of_isRainbowPath c hpr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, rfl, rfl, rfl⟩⟩⟩
    intro heq
    have := congrArg Fin.val (hpr.1 heq)
    simp at this
  have hUV_card : UV.card = n * (11 * t) := by
    have hpart : UV = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h.symm, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h.symm
    rw [hpart, Finset.card_biUnion]
    · have ht1 : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = 11 * t := fun u => by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]; omega
      simp [ht1]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Find (u, v) in UV with sum_{R in Rs} (pathsUVR c 4 u v R).card >= 720 * (t - 1) * (t - 2) * (t - 3)
  have hex_uv : ∃ uv ∈ UV, 720 * (t - 1) * (t - 2) * (t - 3) ≤
      ∑ R ∈ Rs, (pathsUVR c 4 uv.1 uv.2 R).card := by
    by_contra hall
    push Not at hall
    have hlt_tot : (Finset.univ.filter (IsRainbowPath c 4)).card <
        UV.card * (720 * (t - 1) * (t - 2) * (t - 3)) := by
      have hUV_ne : UV.Nonempty := by
        have hn0 : 0 < n := by omega
        have ht0 : 0 < t := by omega
        rw [← Finset.card_pos, hUV_card]; positivity
      calc (Finset.univ.filter (IsRainbowPath c 4)).card
          ≤ (UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ uv ∈ UV, (Rs.biUnion (fun R => pathsUVR c 4 uv.1 uv.2 R)).card := Finset.card_biUnion_le
        _ ≤ ∑ uv ∈ UV, ∑ R ∈ Rs, (pathsUVR c 4 uv.1 uv.2 R).card :=
            Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
        _ < ∑ _uv ∈ UV, (720 * (t - 1) * (t - 2) * (t - 3)) :=
            Finset.sum_lt_sum_of_nonempty hUV_ne (fun uv huv => hall uv huv)
        _ = UV.card * (720 * (t - 1) * (t - 2) * (t - 3)) := by rw [Finset.sum_const, smul_eq_mul]
    rw [hUV_card] at hlt_tot
    have hval : ∏ j ∈ Finset.range 4, ((11 - j) * (t - j)) = 7920 * t * (t - 1) * (t - 2) * (t - 3) := by
      simp only [Finset.prod_range_succ, Finset.prod_range_zero, Nat.sub_zero]
      ring
    rw [hval] at hlb_all
    have heq_side : n * (11 * t) * (720 * (t - 1) * (t - 2) * (t - 3)) =
        n * (7920 * t * (t - 1) * (t - 2) * (t - 3)) := by ring
    omega
  rcases hex_uv with ⟨⟨u, v⟩, huv_mem, huv_sum⟩
  have huv : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  -- Heavy 4-sets H = {R in Rs : 144 * t^2 < (pathsUVR c 4 u v R).card}
  -- Note 2 * (4 - 1) * 4! * t^(4 - 2) = 144 * t^2
  let Heavy := Rs.filter (fun R => 144 * t ^ 2 < (pathsUVR c 4 u v R).card)
  have hRs_card : Rs.card = 330 := by
    simp only [Rs, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    decide
  -- Show Heavy.card >= 3! If Heavy.card <= 2, sum <= 2 * 24 * t^3 + 328 * 144 * t^2 < 720*(t-1)*(t-2)*(t-3) for t >= 77!
  have hHeavy_ge3 : 3 ≤ Heavy.card := by
    by_contra hlt3
    have hH2 : Heavy.card ≤ 2 := by omega
    have hpart_sum : ∑ R ∈ Rs, (pathsUVR c 4 u v R).card =
        (∑ R ∈ Heavy, (pathsUVR c 4 u v R).card) + (∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card) := by
      rw [← Finset.sum_sdiff (Finset.filter_subset (fun R : Finset (Fin 11) => 144 * t ^ 2 < (pathsUVR c 4 u v R).card) Rs), add_comm]
    have h1 : ∑ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ Heavy.card * (24 * t ^ 3) := by
      have hterm : ∀ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ 24 * t ^ 3 := fun R hR => by
        have hR4 : R.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
        have hb := card_pathsUVR_le c (r₀ := 3) u v R hR4
        have hfac : (3 + 1).factorial = 24 := by decide
        simpa [hfac] using hb
      calc ∑ R ∈ Heavy, (pathsUVR c 4 u v R).card ≤ ∑ _R ∈ Heavy, (24 * t ^ 3) := Finset.sum_le_sum hterm
        _ = Heavy.card * (24 * t ^ 3) := by rw [Finset.sum_const, smul_eq_mul]
    have h2 : ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ Rs.card * (144 * t ^ 2) := by
      have hterm : ∀ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ 144 * t ^ 2 := fun R hR => by
        rw [Finset.mem_sdiff] at hR
        by_contra hgt
        exact hR.2 (Finset.mem_filter.mpr ⟨hR.1, by omega⟩)
      calc ∑ R ∈ Rs \ Heavy, (pathsUVR c 4 u v R).card ≤ ∑ _R ∈ Rs \ Heavy, (144 * t ^ 2) := Finset.sum_le_sum hterm
        _ = (Rs \ Heavy).card * (144 * t ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ Rs.card * (144 * t ^ 2) := Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
    rw [hRs_card] at h2
    have hsum_ub : ∑ R ∈ Rs, (pathsUVR c 4 u v R).card ≤ 2 * (24 * t ^ 3) + 330 * (144 * t ^ 2) := by
      have hH_mul : Heavy.card * (24 * t ^ 3) ≤ 2 * (24 * t ^ 3) := Nat.mul_le_mul_right _ hH2
      omega
    have h77 : 2 * (24 * t ^ 3) + 330 * (144 * t ^ 2) < 720 * (t - 1) * (t - 2) * (t - 3) := by
      zify [show 1 ≤ t by omega, show 2 ≤ t by omega, show 3 ≤ t by omega]
      have hid : 720 * ((t : ℤ) - 1) * ((t : ℤ) - 2) * ((t : ℤ) - 3) -
          (2 * (24 * (t : ℤ) ^ 3) + 330 * (144 * (t : ℤ) ^ 2)) =
          (672 * (t : ℤ) * (t - 1) + 576 * t + 528) * (t - 77) + 36336 := by ring
      have hsq_pos : (0 : ℤ) ≤ (672 * (t : ℤ) * (t - 1) + 576 * t + 528) * (t - 77) :=
        mul_nonneg (by nlinarith) (by omega)
      linarith
    exact lt_irrefl _ (lt_of_le_of_lt (huv_sum.trans hsum_ub) h77)
  -- Pick 3 distinct heavy 4-sets in Fin 11; two must intersect!
  have hpair_inter : ∃ R₁ ∈ Heavy, ∃ R₂ ∈ Heavy, R₁ ≠ R₂ ∧ (R₁ ∩ R₂).Nonempty := by
    have h_three := Finset.two_lt_card.mp hHeavy_ge3
    rcases h_three with ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
    by_cases h12 : (A ∩ B).Nonempty
    · exact ⟨A, hA, B, hB, hAB, h12⟩
    · by_cases h13 : (A ∩ C).Nonempty
      · exact ⟨A, hA, C, hC, hAC, h13⟩
      · by_cases h23 : (B ∩ C).Nonempty
        · exact ⟨B, hB, C, hC, hBC, h23⟩
        · exfalso
          have d12 : Disjoint A B := Finset.not_nonempty_iff_eq_empty.mp h12 |> Finset.disjoint_iff_inter_eq_empty.mpr
          have d13 : Disjoint A C := Finset.not_nonempty_iff_eq_empty.mp h13 |> Finset.disjoint_iff_inter_eq_empty.mpr
          have d23 : Disjoint B C := Finset.not_nonempty_iff_eq_empty.mp h23 |> Finset.disjoint_iff_inter_eq_empty.mpr
          have hA4 : A.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1).2
          have hB4 : B.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hB).1).2
          have hC4 : C.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hC).1).2
          have hdisj_union : (A ∪ B ∪ C).card = 12 := by
            rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨d13, d23⟩),
              Finset.card_union_of_disjoint d12, hA4, hB4, hC4]
          have hle11 : (A ∪ B ∪ C).card ≤ 11 :=
            (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
          omega
  rcases hpair_inter with ⟨R₁, hR₁, R₂, hR₂, hne12, hI_ne⟩
  have hR1_card : R₁.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR₁).1).2
  have hR2_card : R₂.card = 4 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR₂).1).2
  have hR1_heavy : 144 * t ^ 2 < (pathsUVR c 4 u v R₁).card := (Finset.mem_filter.mp hR₁).2
  have hR2_heavy : 144 * t ^ 2 < (pathsUVR c 4 u v R₂).card := (Finset.mem_filter.mp hR₂).2
  let B₁ := Finset.univ \ R₁
  let B₂ := Finset.univ \ R₂
  have hB1_card : B₁.card = 7 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR1_card]
  -- Exact 2-set saving on B₁:
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B₁ ∧ c.color p.1 p.2 ∈ B₁ ∧ c.color u p.1 ≠ c.color p.1 p.2)
  have hsub_bnd := subcube_S_bounds c hn huv R₁
  have hbad := subcube_bad_cards c u v R₁
  have hgood_zero : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B₁)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨x₁, x₂⟩ hp
    have hpd := (Finset.mem_filter.mp hp).2
    have hS := (Finset.mem_filter.mp hpd.1).2
    have hsim := walk3_simple_of_distinct_colors c hpd.2.1 hpd.2.2.2.1
    have hov := overlap_paths_le c (by omega) hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R₁ hR1_card
      (Finset.mem_sdiff.mp hS.2.2.2.1).2
      (Finset.mem_sdiff.mp hS.2.2.2.2.1).2
      (Finset.mem_sdiff.mp hpd.2.2.2.2).2
      hpd.2.1 hpd.2.2.1 hpd.2.2.2.1
    exact lt_irrefl _ (Nat.lt_of_lt_of_le hR1_heavy hov)
  -- Partition S_R = {p in S : c(p.2, v) in R1} into (R1 ∩ R2) vs (R1 \ R2)!
  let SR := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)
  let D12 := R₁ \ R₂
  let D21 := R₂ \ R₁
  let kd := D12.card
  have hD21_card : D21.card = kd := by
    have h1 := Finset.card_sdiff_add_card_inter R₁ R₂
    have h2 := Finset.card_sdiff_add_card_inter R₂ R₁
    rw [hR1_card] at h1
    rw [hR2_card, Finset.inter_comm R₂ R₁] at h2
    dsimp only [kd, D12, D21] at *
    omega
  have hkd_bounds : 1 ≤ kd ∧ kd ≤ 3 := by
    have hIpos : 1 ≤ (R₁ ∩ R₂).card := Finset.card_pos.mpr hI_ne
    have h1 := Finset.card_sdiff_add_card_inter R₁ R₂
    rw [hR1_card] at h1
    have hkd0 : kd ≠ 0 := by
      intro h0
      have hsub : R₁ ⊆ R₂ := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      exact hne12 (Finset.eq_of_subset_of_card_le hsub (by omega))
    dsimp only [kd, D12] at *
    omega
  -- Split SR into c(p.2, v) ∈ R1 ∩ R2 vs c(p.2, v) ∈ R1 \ R2
  have hSR_split : SR.card ≤
      (R₁ ∩ R₂).card * B₁.card * t ^ 2 +
      (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)).card := by
    have hcov : SR ⊆
        (((R₁ ∩ R₂) ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      by_cases hR2m : c.color x₂ v ∈ R₂
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨(c.color x₂ v, c.color u x₁), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hpf.2, hR2m⟩, hS.2.2.2.1⟩,
           Finset.mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩,
             c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hpf.1, Finset.mem_sdiff.mpr ⟨hpf.2, hR2m⟩⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : (((R₁ ∩ R₂) ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))).card ≤
        (R₁ ∩ R₂).card * B₁.card * t ^ 2 := by
      calc _ ≤ ∑ cr ∈ (R₁ ∩ R₂) ×ˢ B₁, ((c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)).card :=
            Finset.card_biUnion_le
        _ = (R₁ ∩ R₂).card * B₁.card * t ^ 2 := by
            rw [Finset.sum_congr rfl (fun cr _ => by
                rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]),
              Finset.sum_const, smul_eq_mul, Finset.card_product]
            ring
    omega
  -- Every p ∈ S with c(p.2, v) ∈ D12 MUST have c(u, p.1) ∈ D21 or c(p.1, p.2) ∈ D21 (else rainbow 3-path in B₂!)
  have hSD12_ub : (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)).card ≤
      2 * kd * kd * t ^ 2 := by
    let SD := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)
    have hcov : SD ⊆
        (D12 ×ˢ D21).biUnion (fun ca => (c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1)) ∪
        (D12 ×ˢ D21).biUnion (fun cb =>
          (c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂)))) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      have hc_notR2 : c.color x₂ v ∉ R₂ := (Finset.mem_sdiff.mp hpf.2).2
      by_cases haR2 : c.color u x₁ ∈ R₂
      · have haD21 : c.color u x₁ ∈ D21 := Finset.mem_sdiff.mpr ⟨haR2, (Finset.mem_sdiff.mp hS.2.2.2.1).2⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color u x₁),
          Finset.mem_product.mpr ⟨hpf.2, haD21⟩, Finset.mem_product.mpr ⟨
            c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩,
            c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩⟩⟩)
      · by_cases hbR2 : c.color x₁ x₂ ∈ R₂
        · have hbD21 : c.color x₁ x₂ ∈ D21 := Finset.mem_sdiff.mpr ⟨hbR2, (Finset.mem_sdiff.mp hS.2.2.2.2.1).2⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color x₁ x₂),
            Finset.mem_product.mpr ⟨hpf.2, hbD21⟩, Finset.mem_biUnion.mpr ⟨x₂,
              c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩,
              Finset.mem_image.mpr ⟨x₁, c.mem_colorNeighbors.mpr ⟨hS.2.1.symm, by rw [c.symm]⟩, rfl⟩⟩⟩)
        · --Wait: can c(x₂, v) = c(u, x₁) or c(x₁, x₂)? Wait: since c(x₂, v) ∈ D12 ⊆ R₁, while c(u, x₁), c(x₁, x₂) ∈ B₁ = univ \ R₁, NO!
          exfalso
          have h12 : c.color u x₁ ≠ c.color x₁ x₂ := hS.2.2.2.2.2
          have hcR1 : c.color x₂ v ∈ R₁ := (Finset.mem_sdiff.mp hpf.2).1
          have h13 : c.color u x₁ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.1).2 (h ▸ hcR1)
          have h23 : c.color x₁ x₂ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.2.1).2 (h ▸ hcR1)
          have hsim := walk3_simple_of_distinct_colors c h12 h23
          have hov := overlap_paths_le c (by omega) hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R₂ hR2_card
            haR2 hbR2 hc_notR2 h12 h13 h23
          exact lt_irrefl _ (Nat.lt_of_lt_of_le hR2_heavy hov)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hL : ((D12 ×ˢ D21).biUnion (fun ca => (c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1))).card ≤
        kd * kd * t ^ 2 := by
      calc _ ≤ ∑ ca ∈ D12 ×ˢ D21, ((c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1)).card := Finset.card_biUnion_le
        _ = kd * kd * t ^ 2 := by
            rw [Finset.sum_congr rfl (fun ca _ => by
                rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]),
              Finset.sum_const, smul_eq_mul, Finset.card_product]
            rw [hD21_card]; ring
    have hR_b : ((D12 ×ˢ D21).biUnion (fun cb =>
        (c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂))))).card ≤
        kd * kd * t ^ 2 := by
      have hterm : ∀ cb ∈ D12 ×ˢ D21,
          ((c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 :=
        fun cb _ => calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v cb.1, ((c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₂ ∈ c.colorNeighbors v cb.1, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by simp [c.card_colorNeighbors]; ring
      calc _ ≤ ∑ cb ∈ D12 ×ˢ D21, ((c.colorNeighbors v cb.1).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _cb ∈ D12 ×ˢ D21, t ^ 2 := Finset.sum_le_sum hterm
        _ = kd * kd * t ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_product]
            rw [hD21_card]
    have hmul2 : kd * kd * t ^ 2 + kd * kd * t ^ 2 = 2 * kd * kd * t ^ 2 := by ring
    exact (h1.trans (Nat.add_le_add hL hR_b)).trans_eq hmul2
  -- Final arithmetic: SR.card <= (28 - 7*kd + 2*kd^2)*t^2 <= 25*t^2, so S.card <= 39*t^2, vs 42*t^2 <= S.card + 11*t!
  have hI_eq : (R₁ ∩ R₂).card = 4 - kd := by
    have hsd := Finset.card_sdiff_add_card_inter R₁ R₂
    rw [hR1_card] at hsd
    dsimp only [kd, D12] at *
    omega
  have hSR_25 : SR.card ≤ 25 * t ^ 2 := by
    have hkd_alg : (4 - kd) * 7 + 2 * kd * kd ≤ 25 := by
      rcases hkd_bounds with ⟨hlo, hhi⟩
      rcases (show kd = 1 ∨ kd = 2 ∨ kd = 3 by omega) with hkd | hkd | hkd <;> simp [hkd]
    rw [hI_eq, hB1_card] at hSR_split
    have hstep := Nat.add_le_add_left hSD12_ub ((4 - kd) * 7 * t ^ 2)
    have htot := hSR_split.trans hstep
    calc SR.card ≤ (4 - kd) * 7 * t ^ 2 + 2 * kd * kd * t ^ 2 := htot
      _ = ((4 - kd) * 7 + 2 * kd * kd) * t ^ 2 := by ring
      _ ≤ 25 * t ^ 2 := Nat.mul_le_mul_right _ hkd_alg
  have hS_42 : 42 * t ^ 2 ≤ S.card + 11 * t := by
    have h := hsub_bnd.1
    rw [show (Finset.univ \ R₁).card = 7 by rw [← hB1_card]] at h
    exact h
  have hS_39 : S.card ≤ 39 * t ^ 2 := by
    have h2 := hsub_bnd.2
    have hb1 := hbad.1
    have hb2 := hbad.2.1
    rw [show (Finset.univ \ R₁).card = 7 by rw [← hB1_card]] at hb1 hb2
    rw [show (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R₁ ∧
        c.color p.1 p.2 ∈ Finset.univ \ R₁ ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
      c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ Finset.univ \ R₁)).card = 0 from hgood_zero] at h2
    have hsum3 :
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)).card ≤
        7 * t ^ 2 + 7 * t ^ 2 + 25 * t ^ 2 :=
      Nat.add_le_add (Nat.add_le_add hb1 hb2) hSR_25
    calc S.card ≤ _ + 0 := h2
      _ ≤ 7 * t ^ 2 + 7 * t ^ 2 + 25 * t ^ 2 := by simpa only [Nat.add_zero] using hsum3
      _ = 39 * t ^ 2 := by ring
  have h3t : 3 * t ^ 2 ≤ 11 * t := by omega
  nlinarith

/-! ### Johnson $t_*$-Packing + Hamming-Ball Framework ($m \ge 2k - 3$ and $m \ge 2k - 4$) -/

/-- If no two `r`-sets in `Heavy` satisfy `kmin ≤ (R₁ \ R₂).card ≤ kmax`, then setting
`t_star := r - kmax`, every set in `Heavy` lies within `kmin - 1` swaps of a maximal
`< t_star`-intersecting packing `I`. -/
lemma johnson_ball_card_le {m r kmin kmax : ℕ}
    (Heavy : Finset (Finset (Fin m)))
    (hH : Heavy ⊆ Finset.powersetCard r (Finset.univ : Finset (Fin m)))
    (hkmin : 1 ≤ kmin) (_hkmm : kmin ≤ kmax) (hkmax : kmax < r) (_hrm : r ≤ m)
    (hgap : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ¬ (kmin ≤ (R₁ \ R₂).card ∧ (R₁ \ R₂).card ≤ kmax)) :
    Heavy.card ≤ (Nat.choose m (r - kmax) / Nat.choose r (r - kmax)) *
      ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j := by
  let t_star := r - kmax
  let Valid := Heavy.powerset.filter (fun I => ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card < t_star)
  have h0 : (∅ : Finset (Finset (Fin m))) ∈ Valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro _ hA
    exact absurd hA (Finset.notMem_empty _)
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, h0⟩
  have hI_pow := Finset.mem_filter.mp hI_mem
  have hIH : I ⊆ Heavy := Finset.mem_powerset.mp hI_pow.1
  have hIp : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card < t_star := hI_pow.2
  have hI_card : I.card ≤ Nat.choose m t_star / Nat.choose r t_star := by
    have hch_pos : 0 < Nat.choose r t_star := Nat.choose_pos (by omega)
    rw [Nat.le_div_iff_mul_le hch_pos]
    have hsub : I.biUnion (Finset.powersetCard t_star) ⊆
        Finset.powersetCard t_star (Finset.univ : Finset (Fin m)) := by
      intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨A, _, hTA⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hTA).2⟩
    have hdisj : (I : Set (Finset (Fin m))).PairwiseDisjoint (Finset.powersetCard t_star) := by
      intro A hAI B hBI hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTA hTB
      have hsubAB : T ⊆ A ∩ B := Finset.subset_inter
        (Finset.mem_powersetCard.mp hTA).1 (Finset.mem_powersetCard.mp hTB).1
      have hcardT : T.card = t_star := (Finset.mem_powersetCard.mp hTA).2
      have hle := Finset.card_le_card hsubAB
      have hlt := hIp A hAI B hBI hne
      omega
    have hcard_bi : (I.biUnion (Finset.powersetCard t_star)).card = I.card * Nat.choose r t_star := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ A ∈ I, (Finset.powersetCard t_star A).card = Nat.choose r t_star := fun A hAI => by
        have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
        rw [Finset.card_powersetCard, hAr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hle_univ := Finset.card_le_card hsub
    rw [hcard_bi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle_univ
    exact hle_univ
  let Ball : Finset (Fin m) → Finset (Finset (Fin m)) := fun A =>
    (Finset.range kmin).biUnion (fun j =>
      (Finset.powersetCard j A ×ˢ Finset.powersetCard j (Finset.univ \ A)).image
        (fun D => (A \ D.1) ∪ D.2))
  have hcov : Heavy ⊆ I.biUnion Ball := by
    intro R hRH
    have hRr : R.card = r := (Finset.mem_powersetCard.mp (hH hRH)).2
    have hnear : ∃ A ∈ I, (A \ R).card < kmin := by
      by_cases hRI : R ∈ I
      · exact ⟨R, hRI, by rw [Finset.sdiff_self, Finset.card_empty]; omega⟩
      · have hnotV : insert R I ∉ Valid := by
          intro hV
          have hle := hI_max (insert R I) hV
          rw [Finset.card_insert_of_notMem hRI] at hle
          omega
        have hnotP : ¬ ∀ X ∈ insert R I, ∀ Y ∈ insert R I, X ≠ Y → (X ∩ Y).card < t_star := by
          intro hp
          exact hnotV (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hRH, hIH⟩), hp⟩)
        push Not at hnotP
        rcases hnotP with ⟨X, hXI, Y, hYI, hXY, hge⟩
        have hA_ex : ∃ A ∈ I, t_star ≤ (A ∩ R).card := by
          rcases Finset.mem_insert.mp hXI with rfl | hXI'
          · rcases Finset.mem_insert.mp hYI with rfl | hYI'
            · exact (hXY rfl).elim
            · exact ⟨Y, hYI', by rwa [Finset.inter_comm] at hge⟩
          · rcases Finset.mem_insert.mp hYI with rfl | hYI'
            · exact ⟨X, hXI', hge⟩
            · exact absurd (hIp X hXI' Y hYI' hXY) (by omega)
        rcases hA_ex with ⟨A, hAI, hAR_ge⟩
        have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
        have hsd := Finset.card_sdiff_add_card_inter A R
        rw [hAr] at hsd
        have hle_kmax : (A \ R).card ≤ kmax := by omega
        have hnot_kmin : ¬ kmin ≤ (A \ R).card := fun hkm => hgap A (hIH hAI) R hRH ⟨hkm, hle_kmax⟩
        exact ⟨A, hAI, by omega⟩
    rcases hnear with ⟨A, hAI, hlt_kmin⟩
    have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
    have hsd1 := Finset.card_sdiff_add_card_inter A R
    have hsd2 := Finset.card_sdiff_add_card_inter R A
    rw [hAr] at hsd1
    rw [hRr, Finset.inter_comm R A] at hsd2
    have hcard_eq : (R \ A).card = (A \ R).card := by omega
    refine Finset.mem_biUnion.mpr ⟨A, hAI, Finset.mem_biUnion.mpr
      ⟨(A \ R).card, Finset.mem_range.mpr hlt_kmin, Finset.mem_image.mpr
        ⟨(A \ R, R \ A), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩⟩⟩
    · exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, rfl⟩
    · exact Finset.mem_powersetCard.mpr
        ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx).2⟩, hcard_eq⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
  have hBall_card : ∀ A ∈ I, (Ball A).card ≤
      ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j := fun A hAI => by
    have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
    have hAc : (Finset.univ \ A).card = m - r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAr]
    calc (Ball A).card
        ≤ ∑ j ∈ Finset.range kmin,
            ((Finset.powersetCard j A ×ˢ Finset.powersetCard j (Finset.univ \ A)).image
              (fun D => (A \ D.1) ∪ D.2)).card := Finset.card_biUnion_le
      _ ≤ ∑ j ∈ Finset.range kmin,
            (Finset.powersetCard j A ×ˢ Finset.powersetCard j (Finset.univ \ A)).card :=
          Finset.sum_le_sum (fun _ _ => Finset.card_image_le)
      _ = ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j :=
          Finset.sum_congr rfl (fun j _ => by
            rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, hAr, hAc])
  calc Heavy.card
      ≤ (I.biUnion Ball).card := Finset.card_le_card hcov
    _ ≤ ∑ A ∈ I, (Ball A).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ I, ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j :=
        Finset.sum_le_sum hBall_card
    _ = I.card * ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Nat.choose m t_star / Nat.choose r t_star) *
          ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j :=
        Nat.mul_le_mul_right _ hI_card

/-- Generalized 2-set saving contradiction for arbitrary `(m, r, t)` (`3 ≤ r < m`, `m < t`). -/
lemma two_set_saving_contra {n m t r : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 3 ≤ r) (_hrm : r < m) (hno : ¬ HasRainbow c (graphCycle (r + 3)))
    {u v : Fin n} (huv : u ≠ v)
    {R₁ R₂ : Finset (Fin m)} (hR1 : R₁.card = r) (hR2 : R₂.card = r)
    (hR1_heavy : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₁).card)
    (hR2_heavy : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₂).card)
    (ht_m : m < t)
    (hsave : (2 + (r - (R₁ \ R₂).card)) * (m - r) + 2 * (R₁ \ R₂).card * (R₁ \ R₂).card <
      (m - r) * (m - r - 1)) :
    False := by
  let B₁ := Finset.univ \ R₁
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B₁ ∧ c.color p.1 p.2 ∈ B₁ ∧ c.color u p.1 ≠ c.color p.1 p.2)
  have hB1_card : B₁.card = m - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR1]
  have hsub_bnd := subcube_S_bounds c hn huv R₁
  have hbad := subcube_bad_cards c u v R₁
  have hgood_zero : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B₁)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨x₁, x₂⟩ hp
    have hpd := (Finset.mem_filter.mp hp).2
    have hS := (Finset.mem_filter.mp hpd.1).2
    have hsim := walk3_simple_of_distinct_colors c hpd.2.1 hpd.2.2.2.1
    have hov := overlap_paths_le c hr hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R₁ hR1
      (Finset.mem_sdiff.mp hS.2.2.2.1).2
      (Finset.mem_sdiff.mp hS.2.2.2.2.1).2
      (Finset.mem_sdiff.mp hpd.2.2.2.2).2
      hpd.2.1 hpd.2.2.1 hpd.2.2.2.1
    exact lt_irrefl _ (Nat.lt_of_lt_of_le hR1_heavy hov)
  let SR := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)
  let D12 := R₁ \ R₂
  let D21 := R₂ \ R₁
  let kd := D12.card
  have hD21_card : D21.card = kd := by
    have h1 := Finset.card_sdiff_add_card_inter R₁ R₂
    have h2 := Finset.card_sdiff_add_card_inter R₂ R₁
    rw [hR1] at h1
    rw [hR2, Finset.inter_comm R₂ R₁] at h2
    dsimp only [kd, D12, D21] at *
    omega
  have hkd_le : kd ≤ r := by
    have h1 := Finset.card_sdiff_add_card_inter R₁ R₂
    rw [hR1] at h1
    dsimp only [kd, D12] at *
    omega
  have hI_eq : (R₁ ∩ R₂).card = r - kd := by
    have hsd := Finset.card_sdiff_add_card_inter R₁ R₂
    rw [hR1] at hsd
    dsimp only [kd, D12] at *
    omega
  have hSR_split : SR.card ≤
      (R₁ ∩ R₂).card * B₁.card * t ^ 2 +
      (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)).card := by
    have hcov : SR ⊆
        (((R₁ ∩ R₂) ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))) ∪
        Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      by_cases hR2m : c.color x₂ v ∈ R₂
      · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨(c.color x₂ v, c.color u x₁), Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ⟨hpf.2, hR2m⟩, hS.2.2.2.1⟩,
           Finset.mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩,
             c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hpf.1, Finset.mem_sdiff.mpr ⟨hpf.2, hR2m⟩⟩)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have h2 : (((R₁ ∩ R₂) ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))).card ≤
        (R₁ ∩ R₂).card * B₁.card * t ^ 2 := by
      calc _ ≤ ∑ cr ∈ (R₁ ∩ R₂) ×ˢ B₁, ((c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)).card :=
            Finset.card_biUnion_le
        _ = (R₁ ∩ R₂).card * B₁.card * t ^ 2 := by
            rw [Finset.sum_congr rfl (fun cr _ => by
                rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]),
              Finset.sum_const, smul_eq_mul, Finset.card_product]
            ring
    omega
  have hSD12_ub : (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)).card ≤
      2 * kd * kd * t ^ 2 := by
    let SD := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ D12)
    have hcov : SD ⊆
        (D12 ×ˢ D21).biUnion (fun ca => (c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1)) ∪
        (D12 ×ˢ D21).biUnion (fun cb =>
          (c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂)))) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      have hc_notR2 : c.color x₂ v ∉ R₂ := (Finset.mem_sdiff.mp hpf.2).2
      by_cases haR2 : c.color u x₁ ∈ R₂
      · have haD21 : c.color u x₁ ∈ D21 := Finset.mem_sdiff.mpr ⟨haR2, (Finset.mem_sdiff.mp hS.2.2.2.1).2⟩
        refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color u x₁),
          Finset.mem_product.mpr ⟨hpf.2, haD21⟩, Finset.mem_product.mpr ⟨
            c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩,
            c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩⟩⟩)
      · by_cases hbR2 : c.color x₁ x₂ ∈ R₂
        · have hbD21 : c.color x₁ x₂ ∈ D21 := Finset.mem_sdiff.mpr ⟨hbR2, (Finset.mem_sdiff.mp hS.2.2.2.2.1).2⟩
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color x₁ x₂),
            Finset.mem_product.mpr ⟨hpf.2, hbD21⟩, Finset.mem_biUnion.mpr ⟨x₂,
              c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩,
              Finset.mem_image.mpr ⟨x₁, c.mem_colorNeighbors.mpr ⟨hS.2.1.symm, by rw [c.symm]⟩, rfl⟩⟩⟩)
        · exfalso
          have h12 : c.color u x₁ ≠ c.color x₁ x₂ := hS.2.2.2.2.2
          have hcR1 : c.color x₂ v ∈ R₁ := (Finset.mem_sdiff.mp hpf.2).1
          have h13 : c.color u x₁ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.1).2 (h ▸ hcR1)
          have h23 : c.color x₁ x₂ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.2.1).2 (h ▸ hcR1)
          have hsim := walk3_simple_of_distinct_colors c h12 h23
          have hov := overlap_paths_le c hr hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R₂ hR2
            haR2 hbR2 hc_notR2 h12 h13 h23
          exact lt_irrefl _ (Nat.lt_of_lt_of_le hR2_heavy hov)
    have h1 := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    have hL : ((D12 ×ˢ D21).biUnion (fun ca => (c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1))).card ≤
        kd * kd * t ^ 2 := by
      calc _ ≤ ∑ ca ∈ D12 ×ˢ D21, ((c.colorNeighbors u ca.2) ×ˢ (c.colorNeighbors v ca.1)).card := Finset.card_biUnion_le
        _ = kd * kd * t ^ 2 := by
            rw [Finset.sum_congr rfl (fun ca _ => by
                rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]),
              Finset.sum_const, smul_eq_mul, Finset.card_product]
            rw [hD21_card]; ring
    have hR_b : ((D12 ×ˢ D21).biUnion (fun cb =>
        (c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂))))).card ≤
        kd * kd * t ^ 2 := by
      have hterm : ∀ cb ∈ D12 ×ˢ D21,
          ((c.colorNeighbors v cb.1).biUnion (fun x₂ => (c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 :=
        fun cb _ => calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v cb.1, ((c.colorNeighbors x₂ cb.2).image (fun x₁ => (x₁, x₂))).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x₂ ∈ c.colorNeighbors v cb.1, t := Finset.sum_le_sum (fun _ _ =>
              (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
          _ = t ^ 2 := by simp [c.card_colorNeighbors]; ring
      calc _ ≤ ∑ cb ∈ D12 ×ˢ D21, ((c.colorNeighbors v cb.1).biUnion _).card := Finset.card_biUnion_le
        _ ≤ ∑ _cb ∈ D12 ×ˢ D21, t ^ 2 := Finset.sum_le_sum hterm
        _ = kd * kd * t ^ 2 := by
            rw [Finset.sum_const, smul_eq_mul, Finset.card_product]
            rw [hD21_card]
    have hmul2 : kd * kd * t ^ 2 + kd * kd * t ^ 2 = 2 * kd * kd * t ^ 2 := by ring
    exact (h1.trans (Nat.add_le_add hL hR_b)).trans_eq hmul2
  have hSR_ub : SR.card ≤ ((r - kd) * (m - r) + 2 * kd * kd) * t ^ 2 := by
    rw [hI_eq, hB1_card] at hSR_split
    calc SR.card ≤ (r - kd) * (m - r) * t ^ 2 + 2 * kd * kd * t ^ 2 := hSR_split.trans (Nat.add_le_add_left hSD12_ub _)
      _ = ((r - kd) * (m - r) + 2 * kd * kd) * t ^ 2 := by ring
  have hS_lb : (m - r) * (m - r - 1) * t ^ 2 ≤ S.card + m * t := by
    have h := hsub_bnd.1
    rw [show (Finset.univ \ R₁).card = m - r by rw [← hB1_card]] at h
    exact h
  have hS_ub : S.card ≤ ((2 + (r - kd)) * (m - r) + 2 * kd * kd) * t ^ 2 := by
    have h2 := hsub_bnd.2
    have hb1 := hbad.1
    have hb2 := hbad.2.1
    rw [show (Finset.univ \ R₁).card = m - r by rw [← hB1_card]] at hb1 hb2
    rw [show (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R₁ ∧
        c.color p.1 p.2 ∈ Finset.univ \ R₁ ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
      c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ Finset.univ \ R₁)).card = 0 from hgood_zero] at h2
    have hsum3 :
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)).card ≤
        (m - r) * t ^ 2 + (m - r) * t ^ 2 + ((r - kd) * (m - r) + 2 * kd * kd) * t ^ 2 :=
      Nat.add_le_add (Nat.add_le_add hb1 hb2) hSR_ub
    calc S.card ≤ _ + 0 := h2
      _ ≤ (m - r) * t ^ 2 + (m - r) * t ^ 2 + ((r - kd) * (m - r) + 2 * kd * kd) * t ^ 2 := by
          simpa only [Nat.add_zero] using hsum3
      _ = ((2 + (r - kd)) * (m - r) + 2 * kd * kd) * t ^ 2 := by ring
  have h1_gap : ((2 + (r - kd)) * (m - r) + 2 * kd * kd) + 1 ≤ (m - r) * (m - r - 1) := by
    change ((2 + (r - (R₁ \ R₂).card)) * (m - r) + 2 * (R₁ \ R₂).card * (R₁ \ R₂).card) + 1 ≤ _
    omega
  have hgap_t2 : ((2 + (r - kd)) * (m - r) + 2 * kd * kd) * t ^ 2 + t ^ 2 ≤ (m - r) * (m - r - 1) * t ^ 2 := by
    calc ((2 + (r - kd)) * (m - r) + 2 * kd * kd) * t ^ 2 + t ^ 2
        = (((2 + (r - kd)) * (m - r) + 2 * kd * kd) + 1) * t ^ 2 := by ring
      _ ≤ (m - r) * (m - r - 1) * t ^ 2 := Nat.mul_le_mul_right _ h1_gap
  have ht2_mt : t ^ 2 ≤ m * t := by omega
  nlinarith only [ht2_mt, ht_m]

/-- Master Johnson-Ball cycle theorem for arbitrary `(k, m, t, kmin, kmax)`. -/
theorem hasRainbow_Ck_johnson_ball {n m t k kmin kmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 6 ≤ k) (hrm : k - 3 < m)
    (hkmin : 1 ≤ kmin) (hkmm : kmin ≤ kmax) (hkmax : kmax < k - 3)
    (ht_m : m < t) (ht_r : k - 3 ≤ t)
    (hsave : ∀ kd, kmin ≤ kd → kd ≤ kmax →
      (2 + ((k - 3) - kd)) * (m - (k - 3)) + 2 * kd * kd < (m - (k - 3)) * (m - (k - 3) - 1))
    (hpig : m * ((Nat.choose m ((k - 3) - kmax) / Nat.choose (k - 3) ((k - 3) - kmax)) *
        (∑ j ∈ Finset.range kmin, Nat.choose (k - 3) j * Nat.choose (m - (k - 3)) j) * t ^ (k - 4) +
        Nat.choose m (k - 3) * (2 * (k - 4) * t ^ (k - 5))) <
      Nat.choose m (k - 3) * ∏ j ∈ Finset.Ico 1 (k - 3), (t - j)) :
    HasRainbow c (graphCycle k) := by
  let r := k - 3
  have hr : 3 ≤ r := by omega
  have hkr : r + 3 = k := by omega
  rw [← hkr]
  by_contra hno
  have hlb_all := rainbow_path_count_lb c hn r (by omega) hrm.le ht_r
  let UV := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Rs := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  have hsub : Finset.univ.filter (IsRainbowPath c r) ⊆
      UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨(p 0, p (Fin.last r)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_biUnion.mpr ⟨pathCols c r p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_pathCols_of_isRainbowPath c hpr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, rfl, rfl, rfl⟩⟩⟩
    intro heq
    have := congrArg Fin.val (hpr.1 heq)
    simp at this
    omega
  have hUV_card : UV.card = n * (m * t) := by
    have hpart : UV = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h.symm, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h.symm
    rw [hpart, Finset.card_biUnion]
    · have ht1 : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = m * t := fun u => by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]; omega
      simp [ht1]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hex_uv : ∃ uv ∈ UV, Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) ≤
      m * ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card := by
    by_contra hall
    push Not at hall
    have hUV_ne : UV.Nonempty := by
      have hn0 : 0 < n := by omega
      have ht0 : 0 < t := by omega
      have hm0 : 0 < m := by omega
      rw [← Finset.card_pos, hUV_card]; positivity
    have hlt_tot : m * (Finset.univ.filter (IsRainbowPath c r)).card <
        UV.card * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
      calc m * (Finset.univ.filter (IsRainbowPath c r)).card
          ≤ m * (UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R))).card :=
            Nat.mul_le_mul_left m (Finset.card_le_card hsub)
        _ ≤ m * ∑ uv ∈ UV, (Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R)).card :=
            Nat.mul_le_mul_left m Finset.card_biUnion_le
        _ ≤ m * ∑ uv ∈ UV, ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card :=
            Nat.mul_le_mul_left m (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
        _ = ∑ uv ∈ UV, m * ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card := by rw [Finset.mul_sum]
        _ < ∑ _uv ∈ UV, (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) :=
            Finset.sum_lt_sum_of_nonempty hUV_ne hall
        _ = UV.card * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hprod_split : ∏ j ∈ Finset.range r, ((m - j) * (t - j)) =
        (Nat.choose m r * r.factorial) * (t * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
      rw [Finset.prod_mul_distrib, prod_range_sub_eq_choose_mul_factorial]
      congr 1
      have hrng : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrng, Finset.prod_insert (by simp)]
      simp
    have hcomb := (Nat.mul_le_mul_left m hlb_all).trans_lt hlt_tot
    rw [hprod_split, hUV_card] at hcomb
    have heq_side : m * (n * (Nat.choose m r * r.factorial * (t * ∏ j ∈ Finset.Ico 1 r, (t - j)))) =
        n * (m * t) * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by ring
    omega
  rcases hex_uv with ⟨⟨u, v⟩, huv_mem, huv_sum⟩
  have huv : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  let Heavy := Rs.filter (fun R => 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R).card)
  have hHeavy_gap : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ¬ (kmin ≤ (R₁ \ R₂).card ∧ (R₁ \ R₂).card ≤ kmax) := by
    intro R₁ hR1 R₂ hR2 ⟨hk1, hk2⟩
    have hR1c : R₁.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR1).1).2
    have hR2c : R₂.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR2).1).2
    have hR1h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₁).card :=
      (Finset.mem_filter.mp hR1).2
    have hR2h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₂).card :=
      (Finset.mem_filter.mp hR2).2
    exact two_set_saving_contra c hn hr hrm hno huv hR1c hR2c hR1h hR2h ht_m (hsave _ hk1 hk2)
  have hHeavy_ub := johnson_ball_card_le Heavy (Finset.filter_subset _ _) hkmin hkmm hkmax hrm.le hHeavy_gap
  have hRs_card : Rs.card = Nat.choose m r := by simp [Rs]
  have hpart_sum : ∑ R ∈ Rs, (pathsUVR c r u v R).card =
      (∑ R ∈ Heavy, (pathsUVR c r u v R).card) + (∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun R => 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R).card) Rs), add_comm]
  have h1 : ∑ R ∈ Heavy, (pathsUVR c r u v R).card ≤ Heavy.card * (r.factorial * t ^ (r - 1)) := by
    have hterm : ∀ R ∈ Heavy, (pathsUVR c r u v R).card ≤ r.factorial * t ^ (r - 1) := fun R hR => by
      have hRc : R.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      have hb := card_pathsUVR_le c (r₀ := r - 1) u v R (by omega)
      rwa [show r - 1 + 1 = r by omega] at hb
    calc ∑ R ∈ Heavy, (pathsUVR c r u v R).card ≤ ∑ _R ∈ Heavy, (r.factorial * t ^ (r - 1)) := Finset.sum_le_sum hterm
      _ = Heavy.card * (r.factorial * t ^ (r - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : ∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card ≤ Rs.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by
    have hterm : ∀ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card ≤ 2 * (r - 1) * r.factorial * t ^ (r - 2) := fun R hR => by
      rw [Finset.mem_sdiff] at hR
      by_contra hgt
      exact hR.2 (Finset.mem_filter.mpr ⟨hR.1, by omega⟩)
    calc ∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card
        ≤ ∑ _R ∈ Rs \ Heavy, (2 * (r - 1) * r.factorial * t ^ (r - 2)) := Finset.sum_le_sum hterm
      _ = (Rs \ Heavy).card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Rs.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  let Fmax := (Nat.choose m (r - kmax) / Nat.choose r (r - kmax)) *
    ∑ j ∈ Finset.range kmin, Nat.choose r j * Nat.choose (m - r) j
  have hH_mul : Heavy.card * (r.factorial * t ^ (r - 1)) ≤ Fmax * (r.factorial * t ^ (r - 1)) :=
    Nat.mul_le_mul_right _ hHeavy_ub
  rw [hRs_card] at h2
  have hsum_ub : m * ∑ R ∈ Rs, (pathsUVR c r u v R).card ≤
      r.factorial * (m * (Fmax * t ^ (r - 1) + Nat.choose m r * (2 * (r - 1) * t ^ (r - 2)))) := by
    have hstep1 : ∑ R ∈ Rs, (pathsUVR c r u v R).card ≤
        Fmax * (r.factorial * t ^ (r - 1)) + Nat.choose m r * (2 * (r - 1) * r.factorial * t ^ (r - 2)) :=
      hpart_sum ▸ Nat.add_le_add (h1.trans hH_mul) h2
    calc m * ∑ R ∈ Rs, (pathsUVR c r u v R).card
        ≤ m * (Fmax * (r.factorial * t ^ (r - 1)) + Nat.choose m r * (2 * (r - 1) * r.factorial * t ^ (r - 2))) :=
          Nat.mul_le_mul_left m hstep1
      _ = r.factorial * (m * (Fmax * t ^ (r - 1) + Nat.choose m r * (2 * (r - 1) * t ^ (r - 2)))) := by ring
  have hpig' : r.factorial * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) <
      r.factorial * (Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j)) :=
    Nat.mul_lt_mul_of_pos_left hpig (Nat.factorial_pos r)
  have hlt_final : m * ∑ R ∈ Rs, (pathsUVR c r u v R).card <
      Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
    rw [show k - 4 = r - 1 by omega, show k - 5 = r - 2 by omega] at hpig'
    have hlt := lt_of_le_of_lt hsum_ub hpig'
    calc m * ∑ R ∈ Rs, (pathsUVR c r u v R).card
        < r.factorial * (Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j)) := hlt
      _ = Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) := by ring
  exact lt_irrefl _ (lt_of_le_of_lt huv_sum hlt_final)

/-- **Uniform Cycle Theorem ($C_k$ for all $k \ge 7, m \ge 2k - 3$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $k \ge 7$, $m \ge 2k - 3$, and
$t \ge 3(k - 4)m + (k - 4)(k - 3)$ contains a rainbow copy of $C_k$. -/
theorem hasRainbow_Ck_ge_2k_sub_3 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 7 ≤ k) (hm : 2 * k - 3 ≤ m)
    (ht : 3 * (k - 4) * m + (k - 4) * (k - 3) ≤ t) :
    HasRainbow c (graphCycle k) := by
  by_cases hm2 : 2 * k - 2 ≤ m
  · have ht2 : 2 * (k - 4) * m + (k - 4) * (k - 3) / 2 ≤ t := by
      have hkm : 2 * (k - 4) * m ≤ 3 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      have hdiv : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
      omega
    exact hasRainbow_Ck_ge_2k_sub_2 c hn (by omega) hm2 ht2
  · have hm_eq : m = 2 * k - 3 := by omega
    let r := k - 3
    let kmax := (k - 1) / 2
    let t_star := r - kmax
    have hkmax3 : 3 ≤ kmax := by dsimp [kmax]; omega
    have hkmax_lt : kmax < r := by dsimp [kmax, r]; omega
    have h4m_t : m < t := by
      have hm_pos : 1 ≤ m := by omega
      have h3k4 : 3 ≤ k - 4 := by omega
      have h9m : 9 * m ≤ 3 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have ht_r : r ≤ t := by omega
    have hsave : ∀ kd, 1 ≤ kd → kd ≤ kmax →
        (2 + (r - kd)) * (m - r) + 2 * kd * kd < (m - r) * (m - r - 1) := by
      intro kd h1 h2
      have hbm : m - r = k := by dsimp [r]; omega
      rw [hbm]
      have h2kd : 2 * kd ≤ k - 1 := by dsimp [kmax] at h2; omega
      have hpos : 1 ≤ kd * (k - 2 * kd) := Nat.mul_pos h1 (by omega)
      have hrz : (r : ℤ) = k - 3 := by dsimp [r]; omega
      zify [show kd ≤ r by dsimp [r] at *; omega, show r ≤ m by dsimp [r]; omega, h1, show 2 * kd ≤ k by omega, show 1 ≤ k by omega] at hpos ⊢
      nlinarith [hrz]
    have hpack : 4 * m * ((Nat.choose m t_star / Nat.choose r t_star) *
        ∑ j ∈ Finset.range 1, Nat.choose r j * Nat.choose (m - r) j) ≤ Nat.choose m r := by
      simp only [Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right, mul_one]
      have hmul_ch : Nat.choose m r * Nat.choose r t_star = Nat.choose m t_star * Nat.choose (m - t_star) (r - t_star) :=
        Nat.choose_mul (by dsimp [t_star]; omega)
      have hrt : r - t_star = kmax := by dsimp [t_star, r, kmax]; omega
      have hmt : m - t_star = k + kmax := by dsimp [t_star, r, kmax]; omega
      rw [hrt, hmt] at hmul_ch
      have hch_mono : Nat.choose (k + 3) 3 ≤ Nat.choose (k + kmax) kmax := by
        have hs1 : Nat.choose (k + 3) 3 = Nat.choose (k + 3) k := by
          rw [← Nat.choose_symm (by omega : k ≤ k + 3), show k + 3 - k = 3 by omega]
        have hs2 : Nat.choose (k + kmax) kmax = Nat.choose (k + kmax) k := by
          rw [← Nat.choose_symm (by omega : k ≤ k + kmax), show k + kmax - k = kmax by omega]
        rw [hs1, hs2]
        exact Nat.choose_le_choose k (by omega)
      have hpoly3 : 4 * m ≤ Nat.choose (k + 3) 3 := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
        have h3f : Nat.factorial 3 = 6 := by decide
        have h3d : (k + 3).descFactorial 3 = (k + 3) * (k + 2) * (k + 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
            Nat.descFactorial_zero, Nat.sub_zero]
          simp only [show k + 3 - 2 = k + 1 by omega, show k + 3 - 1 = k + 2 by omega]
          ring
        rw [h3f, h3d] at hdesc
        have h89 : 24 * (2 * k - 3) ≤ (k + 3) * (k + 2) * (k + 1) := by
          have hmul_k : 8 * 9 ≤ (k + 1) * (k + 2) := Nat.mul_le_mul (by omega) (by omega)
          have h1 : 48 * k ≤ (k + 3) * (k + 2) * (k + 1) := by
            calc 48 * k ≤ 72 * (k + 3) := by omega
              _ = (8 * 9) * (k + 3) := by ring
              _ ≤ ((k + 1) * (k + 2)) * (k + 3) := Nat.mul_le_mul_right _ hmul_k
              _ = (k + 3) * (k + 2) * (k + 1) := by ring
          omega
        have hm24 : 24 * m = 24 * (2 * k - 3) := by rw [hm_eq]
        omega
      have hF_le : Nat.choose m t_star / Nat.choose r t_star * (4 * m) ≤ Nat.choose m r := by
        have hmul1 : (Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star ≤ Nat.choose m t_star :=
          Nat.div_mul_le_self _ _
        have hpos_r : 0 < Nat.choose r t_star := Nat.choose_pos (by dsimp [t_star]; omega)
        have h4mr : 4 * m ≤ Nat.choose (k + kmax) kmax := hpoly3.trans hch_mono
        have hcomb_eq : (Nat.choose m t_star / Nat.choose r t_star * (4 * m)) * Nat.choose r t_star ≤
            Nat.choose m r * Nat.choose r t_star := by
          calc (Nat.choose m t_star / Nat.choose r t_star * (4 * m)) * Nat.choose r t_star
              = ((Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star) * (4 * m) := by ring
            _ ≤ Nat.choose m t_star * Nat.choose (k + kmax) kmax := Nat.mul_le_mul hmul1 h4mr
            _ = Nat.choose m r * Nat.choose r t_star := hmul_ch.symm
        exact Nat.le_of_mul_le_mul_right hcomb_eq hpos_r
      nlinarith only [hF_le]
    let Fmax := (Nat.choose m t_star / Nat.choose r t_star) *
      ∑ j ∈ Finset.range 1, Nat.choose r j * Nat.choose (m - r) j
    have hpig : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) <
        Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
      have hber := prod_Ico_strict_gt (d := r - 1) (t := t) (by dsimp [r]; omega) (by
        have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
        rw [hr1, show k - 4 + 1 = k - 3 by omega]
        have hdiv : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
        omega)
      rw [show r - 1 + 1 = r by dsimp [r]; omega, show r - 1 - 1 = k - 5 by dsimp [r]; omega] at hber
      have hpow : t ^ (k - 4) = t ^ (k - 5) * t := by
        conv_lhs => rw [show k - 4 = (k - 5) + 1 by omega, pow_succ]
      have h4_bound : 4 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) ≤
          4 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by
        have hlin_t : t + 8 * (k - 4) * m ≤ 4 * (t - (r - 1) * r / 2) := by
          have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
          have hr2 : r = k - 3 := rfl
          rw [hr1, hr2]
          have h2div : 2 * ((k - 4) * (k - 3) / 2) ≤ (k - 4) * (k - 3) := Nat.mul_div_le _ 2
          have hdiv_le : (k - 4) * (k - 3) / 2 ≤ t := by
            have h1 : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
            omega
          have h83 : 8 * (k - 4) * m ≤ 3 * (3 * (k - 4) * m) := by
            calc 8 * (k - 4) * m = 8 * ((k - 4) * m) := by ring
              _ ≤ 9 * ((k - 4) * m) := Nat.mul_le_mul_right _ (by omega)
              _ = 3 * (3 * (k - 4) * m) := by ring
          omega
        calc 4 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))))
            = (4 * m * Fmax) * t * t ^ (k - 5) + Nat.choose m r * (8 * (k - 4) * m) * t ^ (k - 5) := by
              rw [hpow]; ring
          _ ≤ Nat.choose m r * t * t ^ (k - 5) + Nat.choose m r * (8 * (k - 4) * m) * t ^ (k - 5) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t hpack)) _
          _ = Nat.choose m r * t ^ (k - 5) * (t + 8 * (k - 4) * m) := by ring
          _ ≤ Nat.choose m r * t ^ (k - 5) * (4 * (t - (r - 1) * r / 2)) :=
              Nat.mul_le_mul_left _ hlin_t
          _ = 4 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by ring
      have hcomb_pos : 0 < Nat.choose m r := Nat.choose_pos (by dsimp [r]; omega)
      have hmul_ber := Nat.mul_lt_mul_of_pos_left hber hcomb_pos
      have h4_le : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) ≤
          Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2)) := by omega
      exact lt_of_le_of_lt h4_le hmul_ber
    exact hasRainbow_Ck_johnson_ball c hn (by omega) (by omega) (by omega)
      (by omega : 1 ≤ kmax) hkmax_lt h4m_t ht_r hsave hpig

/-- **Uniform Cycle Theorem ($C_k$ for all $k \ge 14, m \ge 2k - 4$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $k \ge 14$, $m \ge 2k - 4$, and
$t \ge 4(k - 4)m + (k - 4)(k - 3)$ contains a rainbow copy of $C_k$. -/
theorem hasRainbow_Ck_ge_2k_sub_4 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 14 ≤ k) (hm : 2 * k - 4 ≤ m)
    (ht : 4 * (k - 4) * m + (k - 4) * (k - 3) ≤ t) :
    HasRainbow c (graphCycle k) := by
  by_cases hm3 : 2 * k - 3 ≤ m
  · have ht3 : 3 * (k - 4) * m + (k - 4) * (k - 3) ≤ t := by
      have hkm : 3 * (k - 4) * m ≤ 4 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
    exact hasRainbow_Ck_ge_2k_sub_3 c hn (by omega) hm3 ht3
  · have hm_eq : m = 2 * k - 4 := by omega
    let r := k - 3
    let kmax := (k - 4) / 2
    let t_star := r - kmax
    have hkmax5 : 5 ≤ kmax := by dsimp [kmax]; omega
    have hkmax_lt : kmax < r := by dsimp [kmax, r]; omega
    have h4m_t : m < t := by
      have h40m : 40 * m ≤ 4 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have ht_r : r ≤ t := by omega
    have hsave : ∀ kd, 2 ≤ kd → kd ≤ kmax →
        (2 + (r - kd)) * (m - r) + 2 * kd * kd < (m - r) * (m - r - 1) := by
      intro kd h1 h2
      have hbm : m - r = k - 1 := by dsimp [r]; omega
      rw [hbm]
      let b := k - 1
      have hb13 : 13 ≤ b := by dsimp [b]; omega
      have h2kd : 2 * kd ≤ b - 3 := by dsimp [b, kmax] at h2 ⊢; omega
      have hkd_quad : b + 1 ≤ kd * (b - 2 * kd) := by
        by_cases hkd2 : kd = 2
        · subst hkd2; dsimp [b]; omega
        · by_cases hrem : 2 * kd = b - 3
          · have hkd5 : 5 ≤ kd := by omega
            have : 3 ≤ b - 2 * kd := by omega
            have h3k : b + 1 ≤ 3 * kd := by omega
            calc b + 1 ≤ 3 * kd := h3k
              _ = kd * 3 := by ring
              _ ≤ kd * (b - 2 * kd) := Nat.mul_le_mul_left kd this
          · have h2kd4 : 2 * kd ≤ b - 4 := by omega
            have hkd3 : 3 ≤ kd := by omega
            have hge3 : (3 : ℤ) ≤ kd := by omega
            have hge4 : (0 : ℤ) ≤ (b : ℤ) - 2 * kd - 4 := by omega
            have hrem_pos : (0 : ℤ) ≤ ((kd : ℤ) - 3) * ((b : ℤ) - 2 * kd - 4) := mul_nonneg (by omega) hge4
            have hid : ((kd : ℤ) * ((b : ℤ) - 2 * kd)) =
                ((kd : ℤ) - 3) * ((b : ℤ) - 2 * kd - 4) + (3 * (b : ℤ) - 2 * kd - 12) := by ring
            zify [show 2 * kd ≤ b by omega]
            linarith only [hid, hrem_pos, show (2 : ℤ) * kd ≤ b - 4 by omega, show (13 : ℤ) ≤ b by omega]
      have hrz : (r : ℤ) = k - 3 := by dsimp [r]; omega
      have hbz : (b : ℤ) = k - 1 := by dsimp [b]; omega
      have hkd_quad_z : (b : ℤ) + 1 ≤ (kd : ℤ) * ((b : ℤ) - 2 * kd) := by
        zify [show 2 * kd ≤ b by omega] at hkd_quad
        exact hkd_quad
      zify [show kd ≤ r by dsimp [r] at *; omega, show 1 ≤ k by omega, show 1 ≤ k - 1 by omega] at ⊢
      have hid : ((k : ℤ) - 1) * ((k : ℤ) - 1 - 1) -
          ((2 + ((r : ℤ) - kd)) * ((k : ℤ) - 1) + 2 * (kd : ℤ) * kd) =
          (kd : ℤ) * ((b : ℤ) - 2 * kd) - b := by
        rw [hrz, hbz]; ring
      linarith only [hid, hkd_quad_z]
    have hpack : 2 * m * ((Nat.choose m t_star / Nat.choose r t_star) *
        ∑ j ∈ Finset.range 2, Nat.choose r j * Nat.choose (m - r) j) ≤ Nat.choose m r := by
      have hsum2 : ∑ j ∈ Finset.range 2, Nat.choose r j * Nat.choose (m - r) j = 1 + r * (m - r) := by
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        simp
      rw [hsum2]
      have hmul_ch : Nat.choose m r * Nat.choose r t_star = Nat.choose m t_star * Nat.choose (m - t_star) (r - t_star) :=
        Nat.choose_mul (by dsimp [t_star]; omega)
      let b := k - 1
      have hbm : m - r = b := by dsimp [r, b]; omega
      have hrt : r - t_star = kmax := by dsimp [t_star, r, kmax]; omega
      have hmt : m - t_star = b + kmax := by dsimp [t_star, r, kmax, b]; omega
      rw [hrt, hmt] at hmul_ch
      have hch_mono : Nat.choose (b + 5) 5 ≤ Nat.choose (b + kmax) kmax := by
        have hs1 : Nat.choose (b + 5) 5 = Nat.choose (b + 5) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + 5), show b + 5 - b = 5 by omega]
        have hs2 : Nat.choose (b + kmax) kmax = Nat.choose (b + kmax) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + kmax), show b + kmax - b = kmax by omega]
        rw [hs1, hs2]
        exact Nat.choose_le_choose b (by omega)
      have hpoly5 : 2 * m * (1 + r * b) ≤ Nat.choose (b + 5) 5 := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (b + 5) 5
        have h5f : Nat.factorial 5 = 120 := by decide
        have h5d : (b + 5).descFactorial 5 = (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
            Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
          simp only [show b + 5 - 4 = b + 1 by omega, show b + 5 - 3 = b + 2 by omega,
            show b + 5 - 2 = b + 3 by omega, show b + 5 - 1 = b + 4 by omega]
          ring
        rw [h5f, h5d] at hdesc
        have hb13 : 13 ≤ b := by dsimp [b]; omega
        let u := b - 13
        have hbu : b = u + 13 := by omega
        have hm_u : m = 2 * u + 24 := by dsimp [b] at hbu; omega
        have hr_u : r = u + 11 := by dsimp [r, b] at hbu ⊢; omega
        have h120_le : 120 * (2 * m * (1 + r * b)) ≤ (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1) := by
          rw [hm_u, hr_u, hbu]
          have hdiff : ((u + 13 + 5) * (u + 13 + 4) * (u + 13 + 3) * (u + 13 + 2) * (u + 13 + 1)) =
              120 * (2 * (2 * u + 24) * (1 + (u + 11) * (u + 13))) +
              (u ^ 5 + 80 * u ^ 4 + 2075 * u ^ 3 + 23440 * u ^ 2 + 116484 * u + 198720) := by ring
          omega
        omega
      have hF_le : Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * (m - r))) ≤ Nat.choose m r := by
        rw [hbm]
        have hmul1 : (Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star ≤ Nat.choose m t_star :=
          Nat.div_mul_le_self _ _
        have hpos_r : 0 < Nat.choose r t_star := Nat.choose_pos (by dsimp [t_star]; omega)
        have h2mr : 2 * m * (1 + r * b) ≤ Nat.choose (b + kmax) kmax := hpoly5.trans hch_mono
        have hcomb_eq : (Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b))) * Nat.choose r t_star ≤
            Nat.choose m r * Nat.choose r t_star := by
          calc (Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b))) * Nat.choose r t_star
              = ((Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star) * (2 * m * (1 + r * b)) := by ring
            _ ≤ Nat.choose m t_star * Nat.choose (b + kmax) kmax := Nat.mul_le_mul hmul1 h2mr
            _ = Nat.choose m r * Nat.choose r t_star := hmul_ch.symm
        exact Nat.le_of_mul_le_mul_right hcomb_eq hpos_r
      calc 2 * m * (Nat.choose m t_star / Nat.choose r t_star * (1 + r * (m - r)))
          = Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * (m - r))) := by ring
        _ ≤ Nat.choose m r := hF_le
    let Fmax := (Nat.choose m t_star / Nat.choose r t_star) *
      ∑ j ∈ Finset.range 2, Nat.choose r j * Nat.choose (m - r) j
    have hpig : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) <
        Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
      have hber := prod_Ico_strict_gt (d := r - 1) (t := t) (by dsimp [r]; omega) (by
        have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
        rw [hr1, show k - 4 + 1 = k - 3 by omega]
        have hdiv : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
        omega)
      rw [show r - 1 + 1 = r by dsimp [r]; omega, show r - 1 - 1 = k - 5 by dsimp [r]; omega] at hber
      have hpow : t ^ (k - 4) = t ^ (k - 5) * t := by
        conv_lhs => rw [show k - 4 = (k - 5) + 1 by omega, pow_succ]
      have h2_bound : 2 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) ≤
          2 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by
        have hlin_t : t + 4 * (k - 4) * m ≤ 2 * (t - (r - 1) * r / 2) := by
          have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
          have hr2 : r = k - 3 := rfl
          rw [hr1, hr2]
          have h2div : 2 * ((k - 4) * (k - 3) / 2) ≤ (k - 4) * (k - 3) := Nat.mul_div_le _ 2
          have hdiv_le : (k - 4) * (k - 3) / 2 ≤ t := by
            have h1 : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
            omega
          have h41 : 4 * (k - 4) * m = 1 * (4 * (k - 4) * m) := by ring
          omega
        calc 2 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))))
            = (2 * m * Fmax) * t * t ^ (k - 5) + Nat.choose m r * (4 * (k - 4) * m) * t ^ (k - 5) := by
              rw [hpow]; ring
          _ ≤ Nat.choose m r * t * t ^ (k - 5) + Nat.choose m r * (4 * (k - 4) * m) * t ^ (k - 5) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t hpack)) _
          _ = Nat.choose m r * t ^ (k - 5) * (t + 4 * (k - 4) * m) := by ring
          _ ≤ Nat.choose m r * t ^ (k - 5) * (2 * (t - (r - 1) * r / 2)) :=
              Nat.mul_le_mul_left _ hlin_t
          _ = 2 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by ring
      have hcomb_pos : 0 < Nat.choose m r := Nat.choose_pos (by dsimp [r]; omega)
      have hmul_ber := Nat.mul_lt_mul_of_pos_left hber hcomb_pos
      have h2_le : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) ≤
          Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2)) := by omega
      exact lt_of_le_of_lt h2_le hmul_ber
    exact hasRainbow_Ck_johnson_ball c hn (by omega) (by omega) (by omega)
      (by omega : 2 ≤ kmax) hkmax_lt h4m_t ht_r hsave hpig

/-- **Uniform Cycle Theorem ($C_k$ for all $k \ge 25, m \ge 2k - 5$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $k \ge 25$, $m \ge 2k - 5$, and
$t \ge 4(k - 4)m + (k - 4)(k - 3)$ contains a rainbow copy of $C_k$. -/
theorem hasRainbow_Ck_ge_2k_sub_5 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 25 ≤ k) (hm : 2 * k - 5 ≤ m)
    (ht : 4 * (k - 4) * m + (k - 4) * (k - 3) ≤ t) :
    HasRainbow c (graphCycle k) := by
  by_cases hm4 : 2 * k - 4 ≤ m
  · exact hasRainbow_Ck_ge_2k_sub_4 c hn (by omega) hm4 ht
  · have hm_eq : m = 2 * k - 5 := by omega
    let r := k - 3
    let b := k - 2
    let kmax := (k - 9) / 2
    let t_star := r - kmax
    have hbm : m - r = b := by dsimp [r, b]; omega
    have hkmax8 : 8 ≤ kmax := by dsimp [kmax]; omega
    have hkmax_lt : kmax < r := by dsimp [kmax, r]; omega
    have h4m_t : m < t := by
      have h84m : 84 * m ≤ 4 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have ht_r : r ≤ t := by omega
    have hsave : ∀ kd, 3 ≤ kd → kd ≤ kmax →
        (2 + (r - kd)) * (m - r) + 2 * kd * kd < (m - r) * (m - r - 1) := by
      intro kd h1 h2
      rw [hbm]
      have hb23 : 23 ≤ b := by dsimp [b]; omega
      have h2kd : 2 * kd ≤ b - 7 := by dsimp [b, kmax] at h2 ⊢; omega
      have hkd_quad : 2 * b + 1 ≤ kd * (b - 2 * kd) := by
        by_cases hkd3 : kd = 3
        · subst hkd3; dsimp [b]; omega
        · by_cases hkd4 : kd = 4
          · subst hkd4; dsimp [b]; omega
          · have hkd5 : 5 ≤ kd := by omega
            have hge5 : (5 : ℤ) ≤ kd := by omega
            have hge7 : (0 : ℤ) ≤ (b : ℤ) - 2 * kd - 7 := by omega
            have hrem_pos : (0 : ℤ) ≤ ((kd : ℤ) - 5) * ((b : ℤ) - 2 * kd - 7) := mul_nonneg (by omega) hge7
            have hid : ((kd : ℤ) * ((b : ℤ) - 2 * kd)) =
                ((kd : ℤ) - 5) * ((b : ℤ) - 2 * kd - 7) + (5 * (b : ℤ) - 3 * kd - 35) := by ring
            zify [show 2 * kd ≤ b by omega]
            linarith only [hid, hrem_pos, show (2 : ℤ) * kd ≤ b - 7 by omega, show (23 : ℤ) ≤ b by omega]
      have hrz : (r : ℤ) = k - 3 := by dsimp [r]; omega
      have hbz : (b : ℤ) = k - 2 := by dsimp [b]; omega
      have hkd_quad_z : 2 * (b : ℤ) + 1 ≤ (kd : ℤ) * ((b : ℤ) - 2 * kd) := by
        zify [show 2 * kd ≤ b by omega] at hkd_quad
        exact hkd_quad
      zify [show kd ≤ r by dsimp [r] at *; omega, show 1 ≤ k by omega, show 1 ≤ b by dsimp [b]; omega] at ⊢
      have hid : (b : ℤ) * ((b : ℤ) - 1) -
          ((2 + ((r : ℤ) - kd)) * (b : ℤ) + 2 * (kd : ℤ) * kd) =
          (kd : ℤ) * ((b : ℤ) - 2 * kd) - 2 * (b : ℤ) := by
        rw [hrz, hbz]; ring
      linarith only [hid, hkd_quad_z]
    have hpack : 2 * m * ((Nat.choose m t_star / Nat.choose r t_star) *
        ∑ j ∈ Finset.range 3, Nat.choose r j * Nat.choose (m - r) j) ≤ Nat.choose m r := by
      rw [hbm]
      have hsum3 : ∑ j ∈ Finset.range 3, Nat.choose r j * Nat.choose b j =
          1 + r * b + Nat.choose r 2 * Nat.choose b 2 := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
        simp
      rw [hsum3]
      have hmul_ch : Nat.choose m r * Nat.choose r t_star = Nat.choose m t_star * Nat.choose (m - t_star) (r - t_star) :=
        Nat.choose_mul (by dsimp [t_star]; omega)
      have hrt : r - t_star = kmax := by dsimp [t_star, r, kmax]; omega
      have hmt : m - t_star = b + kmax := by dsimp [t_star, r, kmax, b]; omega
      rw [hrt, hmt] at hmul_ch
      have hch_mono : Nat.choose (b + 8) 8 ≤ Nat.choose (b + kmax) kmax := by
        have hs1 : Nat.choose (b + 8) 8 = Nat.choose (b + 8) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + 8), show b + 8 - b = 8 by omega]
        have hs2 : Nat.choose (b + kmax) kmax = Nat.choose (b + kmax) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + kmax), show b + kmax - b = kmax by omega]
        rw [hs1, hs2]
        exact Nat.choose_le_choose b (by omega)
      have hpoly8 : 2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2) ≤ Nat.choose (b + 8) 8 := by
        have hr2 : 2 * Nat.choose r 2 = r * (r - 1) := by
          have h := Nat.descFactorial_eq_factorial_mul_choose r 2
          have hf2 : Nat.factorial 2 = 2 := by decide
          have hd2 : r.descFactorial 2 = r * (r - 1) := by
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
            ring
          rw [hf2, hd2] at h; exact h.symm
        have hb2 : 2 * Nat.choose b 2 = b * (b - 1) := by
          have h := Nat.descFactorial_eq_factorial_mul_choose b 2
          have hf2 : Nat.factorial 2 = 2 := by decide
          have hd2 : b.descFactorial 2 = b * (b - 1) := by
            rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
            ring
          rw [hf2, hd2] at h; exact h.symm
        have h4sum : 4 * (1 + r * b + Nat.choose r 2 * Nat.choose b 2) =
            4 + 4 * r * b + (r * (r - 1)) * (b * (b - 1)) := by
          calc 4 * (1 + r * b + Nat.choose r 2 * Nat.choose b 2)
              = 4 + 4 * r * b + (2 * Nat.choose r 2) * (2 * Nat.choose b 2) := by ring
            _ = 4 + 4 * r * b + (r * (r - 1)) * (b * (b - 1)) := by rw [hr2, hb2]
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (b + 8) 8
        have h8f : Nat.factorial 8 = 40320 := by decide
        have h8d : (b + 8).descFactorial 8 =
            (b + 8) * (b + 7) * (b + 6) * (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1) := by
          iterate 8 rw [Nat.descFactorial_succ]
          rw [Nat.descFactorial_zero]
          simp only [Nat.sub_zero, show b + 8 - 7 = b + 1 by omega, show b + 8 - 6 = b + 2 by omega,
            show b + 8 - 5 = b + 3 by omega, show b + 8 - 4 = b + 4 by omega,
            show b + 8 - 3 = b + 5 by omega, show b + 8 - 2 = b + 6 by omega,
            show b + 8 - 1 = b + 7 by omega]
          ring
        rw [h8f, h8d] at hdesc
        have hb23 : 23 ≤ b := by dsimp [b]; omega
        let u := b - 23
        have hbu : b = u + 23 := by omega
        have hm_u : m = 2 * u + 45 := by dsimp [b] at hbu; omega
        have hr_u : r = u + 22 := by dsimp [r, b] at hbu ⊢; omega
        have h40320_le : 40320 * (2 * m * (4 + 4 * r * b + r * (r - 1) * (b * (b - 1)))) ≤
            4 * ((b + 8) * (b + 7) * (b + 6) * (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1)) := by
          have hbm1 : b - 1 = u + 22 := by omega
          have hrm1 : r - 1 = u + 21 := by omega
          rw [hbm1, hrm1, hm_u, hr_u, hbu]
          have hdiff : 4 * ((u + 23 + 8) * (u + 23 + 7) * (u + 23 + 6) * (u + 23 + 5) *
              (u + 23 + 4) * (u + 23 + 3) * (u + 23 + 2) * (u + 23 + 1)) =
              40320 * (2 * (2 * u + 45) * (4 + 4 * (u + 22) * (u + 23) + (u + 22) * (u + 21) * ((u + 23) * (u + 22)))) +
              (416622528000 + 179641897920 * u + 30282654384 * u ^ 2 + 2699930800 * u ^ 3 +
               141362116 * u ^ 4 + 4483360 * u ^ 5 + 84616 * u ^ 6 + 880 * u ^ 7 + 4 * u ^ 8) := by ring
          omega
        have hlhs : 4 * (40320 * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2))) =
            40320 * (2 * m * (4 + 4 * r * b + r * (r - 1) * (b * (b - 1)))) := by
          calc 4 * (40320 * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2)))
              = 40320 * (2 * m * (4 * (1 + r * b + Nat.choose r 2 * Nat.choose b 2))) := by ring
            _ = 40320 * (2 * m * (4 + 4 * r * b + r * (r - 1) * (b * (b - 1)))) := by rw [h4sum]
        have hrhs : 4 * (40320 * Nat.choose (b + 8) 8) =
            4 * ((b + 8) * (b + 7) * (b + 6) * (b + 5) * (b + 4) * (b + 3) * (b + 2) * (b + 1)) := by
          rw [← hdesc]
        omega
      have hF_le : Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2)) ≤ Nat.choose m r := by
        have hmul1 : (Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star ≤ Nat.choose m t_star :=
          Nat.div_mul_le_self _ _
        have hpos_r : 0 < Nat.choose r t_star := Nat.choose_pos (by dsimp [t_star]; omega)
        have h2mr : 2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2) ≤ Nat.choose (b + kmax) kmax :=
          hpoly8.trans hch_mono
        have hcomb_eq : (Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2))) * Nat.choose r t_star ≤
            Nat.choose m r * Nat.choose r t_star := by
          calc (Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2))) * Nat.choose r t_star
              = ((Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star) * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2)) := by ring
            _ ≤ Nat.choose m t_star * Nat.choose (b + kmax) kmax := Nat.mul_le_mul hmul1 h2mr
            _ = Nat.choose m r * Nat.choose r t_star := hmul_ch.symm
        exact Nat.le_of_mul_le_mul_right hcomb_eq hpos_r
      calc 2 * m * (Nat.choose m t_star / Nat.choose r t_star * (1 + r * b + Nat.choose r 2 * Nat.choose b 2))
          = Nat.choose m t_star / Nat.choose r t_star * (2 * m * (1 + r * b + Nat.choose r 2 * Nat.choose b 2)) := by ring
        _ ≤ Nat.choose m r := hF_le
    let Fmax := (Nat.choose m t_star / Nat.choose r t_star) *
      ∑ j ∈ Finset.range 3, Nat.choose r j * Nat.choose (m - r) j
    have hpig : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) <
        Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
      have hber := prod_Ico_strict_gt (d := r - 1) (t := t) (by dsimp [r]; omega) (by
        have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
        rw [hr1, show k - 4 + 1 = k - 3 by omega]
        have hdiv : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
        omega)
      rw [show r - 1 + 1 = r by dsimp [r]; omega, show r - 1 - 1 = k - 5 by dsimp [r]; omega] at hber
      have hpow : t ^ (k - 4) = t ^ (k - 5) * t := by
        conv_lhs => rw [show k - 4 = (k - 5) + 1 by omega, pow_succ]
      have h2_bound : 2 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) ≤
          2 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by
        have hlin_t : t + 4 * (k - 4) * m ≤ 2 * (t - (r - 1) * r / 2) := by
          have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
          have hr2 : r = k - 3 := rfl
          rw [hr1, hr2]
          have h2div : 2 * ((k - 4) * (k - 3) / 2) ≤ (k - 4) * (k - 3) := Nat.mul_div_le _ 2
          have hdiv_le : (k - 4) * (k - 3) / 2 ≤ t := by
            have h1 : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
            omega
          have h41 : 4 * (k - 4) * m = 1 * (4 * (k - 4) * m) := by ring
          omega
        calc 2 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))))
            = (2 * m * Fmax) * t * t ^ (k - 5) + Nat.choose m r * (4 * (k - 4) * m) * t ^ (k - 5) := by
              rw [hpow]; ring
          _ ≤ Nat.choose m r * t * t ^ (k - 5) + Nat.choose m r * (4 * (k - 4) * m) * t ^ (k - 5) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t hpack)) _
          _ = Nat.choose m r * t ^ (k - 5) * (t + 4 * (k - 4) * m) := by ring
          _ ≤ Nat.choose m r * t ^ (k - 5) * (2 * (t - (r - 1) * r / 2)) :=
              Nat.mul_le_mul_left _ hlin_t
          _ = 2 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by ring
      have hcomb_pos : 0 < Nat.choose m r := Nat.choose_pos (by dsimp [r]; omega)
      have hmul_ber := Nat.mul_lt_mul_of_pos_left hber hcomb_pos
      have h2_le : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) ≤
          Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2)) := by omega
      exact lt_of_le_of_lt h2_le hmul_ber
    exact hasRainbow_Ck_johnson_ball c hn (by omega) (by omega) (by omega : 1 ≤ 3)
      (by omega : 3 ≤ kmax) hkmax_lt h4m_t ht_r hsave hpig

/-! ### Sharpened Star-Ball Framework ($k \ge 11, m \ge 2k - 4$) -/

/-- Three heavy `r`-sets `R₁, R₂, R₃` cannot have `|R₁ \ R₂| = |R₁ \ R₃| = 1` with distinct
removed colors when `r * (m - r) + 4 < (m - r) * (m - r - 1)` and `m < t`. -/
lemma three_set_dist1_contra {n m t r : ℕ} (c : BalancedColoring n m t) (hn : n = m * t + 1)
    (hr : 3 ≤ r) (_hrm : r < m) (hno : ¬ HasRainbow c (graphCycle (r + 3)))
    {u v : Fin n} (huv : u ≠ v)
    {R₁ R₂ R₃ : Finset (Fin m)} (hR1 : R₁.card = r) (hR2 : R₂.card = r) (hR3 : R₃.card = r)
    (hR1_heavy : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₁).card)
    (hR2_heavy : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₂).card)
    (hR3_heavy : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₃).card)
    (h12 : (R₁ \ R₂).card = 1) (h13 : (R₁ \ R₃).card = 1) (hne23 : R₁ \ R₂ ≠ R₁ \ R₃)
    (ht_m : m < t)
    (hstar_gap : r * (m - r) + 4 < (m - r) * (m - r - 1)) :
    False := by
  let B₁ := Finset.univ \ R₁
  let S := Finset.univ.filter (fun p : Fin n × Fin n =>
    p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ B₁ ∧ c.color p.1 p.2 ∈ B₁ ∧ c.color u p.1 ≠ c.color p.1 p.2)
  have hB1_card : B₁.card = m - r := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hR1]
  have hsub_bnd := subcube_S_bounds c hn huv R₁
  have hbad := subcube_bad_cards c u v R₁
  have hgood_zero : (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ S ∧ c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ B₁)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro ⟨x₁, x₂⟩ hp
    have hpd := (Finset.mem_filter.mp hp).2
    have hS := (Finset.mem_filter.mp hpd.1).2
    have hsim := walk3_simple_of_distinct_colors c hpd.2.1 hpd.2.2.2.1
    have hov := overlap_paths_le c hr hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R₁ hR1
      (Finset.mem_sdiff.mp hS.2.2.2.1).2
      (Finset.mem_sdiff.mp hS.2.2.2.2.1).2
      (Finset.mem_sdiff.mp hpd.2.2.2.2).2
      hpd.2.1 hpd.2.2.1 hpd.2.2.2.1
    exact lt_irrefl _ (Nat.lt_of_lt_of_le hR1_heavy hov)
  rcases Finset.card_eq_one.mp h12 with ⟨c₂, hc2_eq⟩
  rcases Finset.card_eq_one.mp h13 with ⟨c₃, hc3_eq⟩
  have hc2_mem : c₂ ∈ R₁ \ R₂ := hc2_eq ▸ Finset.mem_singleton_self c₂
  have hc3_mem : c₃ ∈ R₁ \ R₃ := hc3_eq ▸ Finset.mem_singleton_self c₃
  have hc2_R1 : c₂ ∈ R₁ := (Finset.mem_sdiff.mp hc2_mem).1
  have hc3_R1 : c₃ ∈ R₁ := (Finset.mem_sdiff.mp hc3_mem).1
  have hc2_nR2 : c₂ ∉ R₂ := (Finset.mem_sdiff.mp hc2_mem).2
  have hc3_nR3 : c₃ ∉ R₃ := (Finset.mem_sdiff.mp hc3_mem).2
  have hc23 : c₂ ≠ c₃ := fun h => hne23 (by rw [hc2_eq, hc3_eq, h])
  have h21 : (R₂ \ R₁).card = 1 := by
    have ha := Finset.card_sdiff_add_card_inter R₁ R₂
    have hb := Finset.card_sdiff_add_card_inter R₂ R₁
    rw [hR1, h12] at ha
    rw [hR2, Finset.inter_comm R₂ R₁] at hb
    omega
  have h31 : (R₃ \ R₁).card = 1 := by
    have ha := Finset.card_sdiff_add_card_inter R₁ R₃
    have hb := Finset.card_sdiff_add_card_inter R₃ R₁
    rw [hR1, h13] at ha
    rw [hR3, Finset.inter_comm R₃ R₁] at hb
    omega
  rcases Finset.card_eq_one.mp h21 with ⟨d₂, hd2_eq⟩
  rcases Finset.card_eq_one.mp h31 with ⟨d₃, hd3_eq⟩
  have hSD_single : ∀ (R' : Finset (Fin m)) (c' d' : Fin m),
      R'.card = r → 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R').card →
      c' ∈ R₁ → c' ∉ R' → R' \ R₁ = {d'} →
      (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c')).card ≤ 2 * t ^ 2 := by
    intro R' c' d' hR' hR'_h hc'R1 hc'nR' hd'_eq
    let SD := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c')
    have hcov : SD ⊆
        ((c.colorNeighbors u d') ×ˢ (c.colorNeighbors v c')) ∪
        ((c.colorNeighbors v c').biUnion (fun x₂ => (c.colorNeighbors x₂ d').image (fun x₁ => (x₁, x₂)))) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      have hc_eq : c.color x₂ v = c' := hpf.2
      by_cases haR' : c.color u x₁ ∈ R'
      · have haD : c.color u x₁ ∈ R' \ R₁ := Finset.mem_sdiff.mpr ⟨haR', (Finset.mem_sdiff.mp hS.2.2.2.1).2⟩
        rw [hd'_eq, Finset.mem_singleton] at haD
        refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨
          c.mem_colorNeighbors.mpr ⟨hS.1, haD⟩,
          c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm, hc_eq]⟩⟩)
      · by_cases hbR' : c.color x₁ x₂ ∈ R'
        · have hbD : c.color x₁ x₂ ∈ R' \ R₁ := Finset.mem_sdiff.mpr ⟨hbR', (Finset.mem_sdiff.mp hS.2.2.2.2.1).2⟩
          rw [hd'_eq, Finset.mem_singleton] at hbD
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x₂,
            c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm, hc_eq]⟩,
            Finset.mem_image.mpr ⟨x₁, c.mem_colorNeighbors.mpr ⟨hS.2.1.symm, by rw [c.symm, hbD]⟩, rfl⟩⟩)
        · exfalso
          have h12' : c.color u x₁ ≠ c.color x₁ x₂ := hS.2.2.2.2.2
          have h13' : c.color u x₁ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.1).2 (h ▸ hc_eq ▸ hc'R1)
          have h23' : c.color x₁ x₂ ≠ c.color x₂ v := fun h => (Finset.mem_sdiff.mp hS.2.2.2.2.1).2 (h ▸ hc_eq ▸ hc'R1)
          have hc_nR' : c.color x₂ v ∉ R' := hc_eq ▸ hc'nR'
          have hsim := walk3_simple_of_distinct_colors c h12' h23'
          have hov := overlap_paths_le c hr hno hS.1 hS.2.2.1 hS.2.1 hsim.1 hsim.2 R' hR'
            haR' hbR' hc_nR' h12' h13' h23'
          exact lt_irrefl _ (Nat.lt_of_lt_of_le hR'_h hov)
    have hL : ((c.colorNeighbors u d') ×ˢ (c.colorNeighbors v c')).card ≤ t ^ 2 := by
      rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]; ring_nf; exact le_rfl
    have hR_b : ((c.colorNeighbors v c').biUnion (fun x₂ => (c.colorNeighbors x₂ d').image (fun x₁ => (x₁, x₂)))).card ≤ t ^ 2 := by
      calc _ ≤ ∑ x₂ ∈ c.colorNeighbors v c', ((c.colorNeighbors x₂ d').image (fun x₁ => (x₁, x₂))).card := Finset.card_biUnion_le
        _ ≤ ∑ _x₂ ∈ c.colorNeighbors v c', t := Finset.sum_le_sum (fun _ _ =>
            (Finset.card_image_le).trans (by rw [c.card_colorNeighbors]))
        _ = t ^ 2 := by simp [c.card_colorNeighbors]; ring
    have hmul2 : t ^ 2 + t ^ 2 = 2 * t ^ 2 := by ring
    exact ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans ((Nat.add_le_add hL hR_b).trans_eq hmul2)
  have hSD2 : (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c₂)).card ≤ 2 * t ^ 2 :=
    hSD_single R₂ c₂ d₂ hR2 hR2_heavy hc2_R1 hc2_nR2 hd2_eq
  have hSD3 : (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c₃)).card ≤ 2 * t ^ 2 :=
    hSD_single R₃ c₃ d₃ hR3 hR3_heavy hc3_R1 hc3_nR3 hd3_eq
  let R1_rem := R₁ \ {c₂, c₃}
  have hR1_rem_card : R1_rem.card = r - 2 := by
    have hsub2 : ({c₂, c₃} : Finset (Fin m)) ⊆ R₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hc2_R1
      · rcases Finset.mem_singleton.mp hx' with rfl
        exact hc3_R1
    rw [Finset.card_sdiff_of_subset hsub2, hR1, Finset.card_pair hc23]
  have hSR_rest : (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R1_rem)).card ≤
      (r - 2) * (m - r) * t ^ 2 := by
    have hcov : Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R1_rem) ⊆
        (R1_rem ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      have hS := (Finset.mem_filter.mp hpf.1).2
      exact Finset.mem_biUnion.mpr ⟨(c.color x₂ v, c.color u x₁),
        Finset.mem_product.mpr ⟨hpf.2, hS.2.2.2.1⟩,
        Finset.mem_product.mpr ⟨c.mem_colorNeighbors.mpr ⟨hS.1, rfl⟩,
          c.mem_colorNeighbors.mpr ⟨hS.2.2.1, by rw [c.symm]⟩⟩⟩
    calc _ ≤ ((R1_rem ×ˢ B₁).biUnion (fun cr => (c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1))).card :=
          Finset.card_le_card hcov
      _ ≤ ∑ cr ∈ R1_rem ×ˢ B₁, ((c.colorNeighbors u cr.2) ×ˢ (c.colorNeighbors v cr.1)).card := Finset.card_biUnion_le
      _ = (r - 2) * (m - r) * t ^ 2 := by
          rw [Finset.sum_congr rfl (fun cr _ => by
              rw [Finset.card_product, c.card_colorNeighbors, c.card_colorNeighbors]),
            Finset.sum_const, smul_eq_mul, Finset.card_product, hR1_rem_card, hB1_card]; ring
  let SR := Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)
  have hSR_ub : SR.card ≤ ((r - 2) * (m - r) + 4) * t ^ 2 := by
    have hcov : SR ⊆
        Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c₂) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c₃) ∪
         Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R1_rem)) := by
      intro ⟨x₁, x₂⟩ hp
      have hpf := (Finset.mem_filter.mp hp).2
      by_cases h2 : c.color x₂ v = c₂
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf.1, h2⟩)
      · by_cases h3 : c.color x₂ v = c₃
        · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpf.1, h3⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hpf.1, Finset.mem_sdiff.mpr ⟨hpf.2, by simp [h2, h3]⟩⟩))
    have h1 := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_left (Finset.card_union_le _ _) _))
    calc SR.card ≤ 2 * t ^ 2 + (2 * t ^ 2 + (r - 2) * (m - r) * t ^ 2) :=
          h1.trans (Nat.add_le_add hSD2 (Nat.add_le_add hSD3 hSR_rest))
      _ = ((r - 2) * (m - r) + 4) * t ^ 2 := by ring
  have hS_lb : (m - r) * (m - r - 1) * t ^ 2 ≤ S.card + m * t := by
    have h := hsub_bnd.1
    rw [show (Finset.univ \ R₁).card = m - r by rw [← hB1_card]] at h
    exact h
  have hS_ub : S.card ≤ (r * (m - r) + 4) * t ^ 2 := by
    have h2 := hsub_bnd.2
    have hb1 := hbad.1
    have hb2 := hbad.2.1
    rw [show (Finset.univ \ R₁).card = m - r by rw [← hB1_card]] at hb1 hb2
    rw [show (Finset.univ.filter (fun p : Fin n × Fin n =>
      p ∈ Finset.univ.filter (fun p : Fin n × Fin n =>
        p.1 ≠ u ∧ p.2 ≠ p.1 ∧ p.2 ≠ v ∧ c.color u p.1 ∈ Finset.univ \ R₁ ∧
        c.color p.1 p.2 ∈ Finset.univ \ R₁ ∧ c.color u p.1 ≠ c.color p.1 p.2) ∧
      c.color u p.1 ≠ c.color p.1 p.2 ∧ c.color u p.1 ≠ c.color p.2 v ∧
      c.color p.1 p.2 ≠ c.color p.2 v ∧ c.color p.2 v ∈ Finset.univ \ R₁)).card = 0 from hgood_zero] at h2
    have hsum3 :
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color u p.1)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v = c.color p.1 p.2)).card +
        (Finset.univ.filter (fun p : Fin n × Fin n => p ∈ S ∧ c.color p.2 v ∈ R₁)).card ≤
        (m - r) * t ^ 2 + (m - r) * t ^ 2 + ((r - 2) * (m - r) + 4) * t ^ 2 :=
      Nat.add_le_add (Nat.add_le_add hb1 hb2) hSR_ub
    calc S.card ≤ _ + 0 := h2
      _ ≤ (m - r) * t ^ 2 + (m - r) * t ^ 2 + ((r - 2) * (m - r) + 4) * t ^ 2 := by
          simpa only [Nat.add_zero] using hsum3
      _ = (2 * (m - r) + (r - 2) * (m - r) + 4) * t ^ 2 := by ring
      _ = (r * (m - r) + 4) * t ^ 2 := by
          have h2r : 2 + (r - 2) = r := by omega
          calc (2 * (m - r) + (r - 2) * (m - r) + 4) * t ^ 2
              = ((2 + (r - 2)) * (m - r) + 4) * t ^ 2 := by ring
            _ = (r * (m - r) + 4) * t ^ 2 := by rw [h2r]
  have h1_gap : (r * (m - r) + 4) + 1 ≤ (m - r) * (m - r - 1) := hstar_gap
  have hgap_t2 : (r * (m - r) + 4) * t ^ 2 + t ^ 2 ≤ (m - r) * (m - r - 1) * t ^ 2 := by
    calc (r * (m - r) + 4) * t ^ 2 + t ^ 2
        = ((r * (m - r) + 4) + 1) * t ^ 2 := by ring
      _ ≤ (m - r) * (m - r - 1) * t ^ 2 := Nat.mul_le_mul_right _ h1_gap
  have ht2_mt : t ^ 2 ≤ m * t := by omega
  nlinarith only [ht2_mt, ht_m]

/-- Star-ball Johnson packing bound: when distances `2..kmax` are forbidden and all distance-1
neighbors of any center remove the exact same element, every ball has size `≤ 1 + (m - r)`. -/
lemma johnson_star_ball_card_le {m r kmax : ℕ}
    (Heavy : Finset (Finset (Fin m)))
    (hH : Heavy ⊆ Finset.powersetCard r (Finset.univ : Finset (Fin m)))
    (_hkmin : 2 ≤ kmax) (hkmax : kmax < r) (_hrm : r ≤ m)
    (hgap : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ¬ (2 ≤ (R₁ \ R₂).card ∧ (R₁ \ R₂).card ≤ kmax))
    (hstar : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ∀ R₃ ∈ Heavy,
      (R₁ \ R₂).card = 1 → (R₁ \ R₃).card = 1 → R₁ \ R₂ = R₁ \ R₃) :
    Heavy.card ≤ (Nat.choose m (r - kmax) / Nat.choose r (r - kmax)) * (1 + (m - r)) := by
  let t_star := r - kmax
  let Valid := Heavy.powerset.filter (fun I => ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card < t_star)
  have h0 : (∅ : Finset (Finset (Fin m))) ∈ Valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), ?_⟩
    intro _ hA
    exact absurd hA (Finset.notMem_empty _)
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image Valid Finset.card ⟨∅, h0⟩
  have hI_pow := Finset.mem_filter.mp hI_mem
  have hIH : I ⊆ Heavy := Finset.mem_powerset.mp hI_pow.1
  have hIp : ∀ A ∈ I, ∀ B ∈ I, A ≠ B → (A ∩ B).card < t_star := hI_pow.2
  have hI_card : I.card ≤ Nat.choose m t_star / Nat.choose r t_star := by
    have hch_pos : 0 < Nat.choose r t_star := Nat.choose_pos (by omega)
    rw [Nat.le_div_iff_mul_le hch_pos]
    have hsub : I.biUnion (Finset.powersetCard t_star) ⊆
        Finset.powersetCard t_star (Finset.univ : Finset (Fin m)) := by
      intro T hT
      rcases Finset.mem_biUnion.mp hT with ⟨A, _, hTA⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hTA).2⟩
    have hdisj : (I : Set (Finset (Fin m))).PairwiseDisjoint (Finset.powersetCard t_star) := by
      intro A hAI B hBI hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro T hTA hTB
      have hsubAB : T ⊆ A ∩ B := Finset.subset_inter
        (Finset.mem_powersetCard.mp hTA).1 (Finset.mem_powersetCard.mp hTB).1
      have hcardT : T.card = t_star := (Finset.mem_powersetCard.mp hTA).2
      have hle := Finset.card_le_card hsubAB
      have hlt := hIp A hAI B hBI hne
      omega
    have hcard_bi : (I.biUnion (Finset.powersetCard t_star)).card = I.card * Nat.choose r t_star := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ A ∈ I, (Finset.powersetCard t_star A).card = Nat.choose r t_star := fun A hAI => by
        have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
        rw [Finset.card_powersetCard, hAr]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hle_univ := Finset.card_le_card hsub
    rw [hcard_bi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle_univ
    exact hle_univ
  let Ball : Finset (Fin m) → Finset (Finset (Fin m)) := fun A =>
    Heavy.filter (fun R => (A \ R).card ≤ 1)
  have hcov : Heavy ⊆ I.biUnion Ball := by
    intro R hRH
    have hnear : ∃ A ∈ I, (A \ R).card ≤ 1 := by
      by_cases hRI : R ∈ I
      · exact ⟨R, hRI, by rw [Finset.sdiff_self, Finset.card_empty]; omega⟩
      · have hnotV : insert R I ∉ Valid := by
          intro hV
          have hle := hI_max (insert R I) hV
          rw [Finset.card_insert_of_notMem hRI] at hle
          omega
        have hnotP : ¬ ∀ X ∈ insert R I, ∀ Y ∈ insert R I, X ≠ Y → (X ∩ Y).card < t_star := by
          intro hp
          exact hnotV (Finset.mem_filter.mpr
            ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hRH, hIH⟩), hp⟩)
        push Not at hnotP
        rcases hnotP with ⟨X, hXI, Y, hYI, hXY, hge⟩
        have hA_ex : ∃ A ∈ I, t_star ≤ (A ∩ R).card := by
          rcases Finset.mem_insert.mp hXI with rfl | hXI'
          · rcases Finset.mem_insert.mp hYI with rfl | hYI'
            · exact (hXY rfl).elim
            · exact ⟨Y, hYI', by rwa [Finset.inter_comm] at hge⟩
          · rcases Finset.mem_insert.mp hYI with rfl | hYI'
            · exact ⟨X, hXI', hge⟩
            · exact absurd (hIp X hXI' Y hYI' hXY) (by omega)
        rcases hA_ex with ⟨A, hAI, hAR_ge⟩
        have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
        have hsd := Finset.card_sdiff_add_card_inter A R
        rw [hAr] at hsd
        have hle_kmax : (A \ R).card ≤ kmax := by omega
        have hnot2 : ¬ 2 ≤ (A \ R).card := fun h2 => hgap A (hIH hAI) R hRH ⟨h2, hle_kmax⟩
        exact ⟨A, hAI, by omega⟩
    rcases hnear with ⟨A, hAI, hle1⟩
    exact Finset.mem_biUnion.mpr ⟨A, hAI, Finset.mem_filter.mpr ⟨hRH, hle1⟩⟩
  have hBall_card : ∀ A ∈ I, (Ball A).card ≤ 1 + (m - r) := fun A hAI => by
    have hAr : A.card = r := (Finset.mem_powersetCard.mp (hH (hIH hAI))).2
    let D1 := Heavy.filter (fun R => (A \ R).card = 1)
    have hsub_ins : Ball A ⊆ insert A D1 := by
      intro R hRB
      have hRH : R ∈ Heavy := (Finset.mem_filter.mp hRB).1
      have hle1 : (A \ R).card ≤ 1 := (Finset.mem_filter.mp hRB).2
      have hRr : R.card = r := (Finset.mem_powersetCard.mp (hH hRH)).2
      by_cases h0 : (A \ R).card = 0
      · have hAR : A ⊆ R := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
        have heq : R = A := (Finset.eq_of_subset_of_card_le hAR (by rw [hAr, hRr])).symm
        rw [heq]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hRH, by omega⟩)
    have hD1_le : D1.card ≤ m - r := by
      by_cases hD1_ne : D1.Nonempty
      · rcases hD1_ne with ⟨R₀, hR0_mem⟩
        have hR0_H : R₀ ∈ Heavy := (Finset.mem_filter.mp hR0_mem).1
        have hAR0 : (A \ R₀).card = 1 := (Finset.mem_filter.mp hR0_mem).2
        rcases Finset.card_eq_one.mp hAR0 with ⟨c₀, hc0_eq⟩
        have hsub_img : D1 ⊆ (Finset.univ \ A).image (fun x => insert x (A.erase c₀)) := by
          intro R hRD
          have hRH : R ∈ Heavy := (Finset.mem_filter.mp hRD).1
          have hRr : R.card = r := (Finset.mem_powersetCard.mp (hH hRH)).2
          have hAR1 : (A \ R).card = 1 := (Finset.mem_filter.mp hRD).2
          have hAR_eq : A \ R = {c₀} := (hstar A (hIH hAI) R₀ hR0_H R hRH hAR0 hAR1).symm.trans hc0_eq
          have hRA1 : (R \ A).card = 1 := by
            have ha := Finset.card_sdiff_add_card_inter A R
            have hb := Finset.card_sdiff_add_card_inter R A
            rw [hAr, hAR1] at ha
            rw [hRr, Finset.inter_comm R A] at hb
            omega
          rcases Finset.card_eq_one.mp hRA1 with ⟨x, hx_eq⟩
          have hx_mem : x ∈ R \ A := hx_eq ▸ Finset.mem_singleton_self x
          refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hx_mem).2⟩, ?_⟩
          ext y
          simp only [Finset.mem_insert, Finset.mem_erase]
          have hc0_sdiff : c₀ ∈ A \ R := hAR_eq ▸ Finset.mem_singleton_self c₀
          constructor
          · rintro (rfl | ⟨hyc0, hyA⟩)
            · exact (Finset.mem_sdiff.mp hx_mem).1
            · by_contra hyR
              have hmem : y ∈ A \ R := Finset.mem_sdiff.mpr ⟨hyA, hyR⟩
              rw [hAR_eq, Finset.mem_singleton] at hmem
              exact hyc0 hmem
          · intro hyR
            by_cases hyA : y ∈ A
            · right
              refine ⟨?_, hyA⟩
              rintro rfl
              exact (Finset.mem_sdiff.mp hc0_sdiff).2 hyR
            · left
              have hmem : y ∈ R \ A := Finset.mem_sdiff.mpr ⟨hyR, hyA⟩
              rwa [hx_eq, Finset.mem_singleton] at hmem
        have hAc : (Finset.univ \ A).card = m - r := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hAr]
        exact ((Finset.card_le_card hsub_img).trans Finset.card_image_le).trans_eq hAc
      · rw [Finset.not_nonempty_iff_eq_empty.mp hD1_ne, Finset.card_empty]
        exact Nat.zero_le _
    exact (Finset.card_le_card hsub_ins).trans ((Finset.card_insert_le _ _).trans (by omega))
  calc Heavy.card
      ≤ (I.biUnion Ball).card := Finset.card_le_card hcov
    _ ≤ ∑ A ∈ I, (Ball A).card := Finset.card_biUnion_le
    _ ≤ ∑ _A ∈ I, (1 + (m - r)) := Finset.sum_le_sum hBall_card
    _ = I.card * (1 + (m - r)) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (Nat.choose m t_star / Nat.choose r t_star) * (1 + (m - r)) :=
        Nat.mul_le_mul_right _ hI_card

/-- Master Star-Ball cycle theorem (`kmin = 2` with star center consistency). -/
theorem hasRainbow_Ck_star_ball {n m t k kmax : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 6 ≤ k) (hrm : k - 3 < m)
    (hkmax2 : 2 ≤ kmax) (hkmax : kmax < k - 3)
    (ht_m : m < t) (ht_r : k - 3 ≤ t)
    (hsave : ∀ kd, 2 ≤ kd → kd ≤ kmax →
      (2 + ((k - 3) - kd)) * (m - (k - 3)) + 2 * kd * kd < (m - (k - 3)) * (m - (k - 3) - 1))
    (hstar_gap : (k - 3) * (m - (k - 3)) + 4 < (m - (k - 3)) * (m - (k - 3) - 1))
    (hpig : m * ((Nat.choose m ((k - 3) - kmax) / Nat.choose (k - 3) ((k - 3) - kmax)) *
        (1 + (m - (k - 3))) * t ^ (k - 4) +
        Nat.choose m (k - 3) * (2 * (k - 4) * t ^ (k - 5))) <
      Nat.choose m (k - 3) * ∏ j ∈ Finset.Ico 1 (k - 3), (t - j)) :
    HasRainbow c (graphCycle k) := by
  let r := k - 3
  have hr : 3 ≤ r := by omega
  have hkr : r + 3 = k := by omega
  rw [← hkr]
  by_contra hno
  have hlb_all := rainbow_path_count_lb c hn r (by omega) hrm.le ht_r
  let UV := Finset.univ.filter (fun uv : Fin n × Fin n => uv.1 ≠ uv.2)
  let Rs := Finset.powersetCard r (Finset.univ : Finset (Fin m))
  have hsub : Finset.univ.filter (IsRainbowPath c r) ⊆
      UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    refine Finset.mem_biUnion.mpr ⟨(p 0, p (Fin.last r)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      Finset.mem_biUnion.mpr ⟨pathCols c r p, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        card_pathCols_of_isRainbowPath c hpr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpr, rfl, rfl, rfl⟩⟩⟩
    intro heq
    have := congrArg Fin.val (hpr.1 heq)
    simp at this
    omega
  have hUV_card : UV.card = n * (m * t) := by
    have hpart : UV = Finset.univ.biUnion (fun u : Fin n => (Finset.univ.erase u).image (fun v => (u, v))) := by
      ext ⟨u, v⟩; simp only [UV, Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_erase, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨u, v, h.symm, rfl, rfl⟩
      · rintro ⟨u', v', h, rfl, rfl⟩; exact h.symm
    rw [hpart, Finset.card_biUnion]
    · have ht1 : ∀ u : Fin n, ((Finset.univ.erase u).image (fun v => (u, v))).card = m * t := fun u => by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hn]; omega
      simp [ht1]
    · intro u1 _ u2 _ hne; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hex_uv : ∃ uv ∈ UV, Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) ≤
      m * ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card := by
    by_contra hall
    push Not at hall
    have hUV_ne : UV.Nonempty := by
      have hn0 : 0 < n := by omega
      have ht0 : 0 < t := by omega
      have hm0 : 0 < m := by omega
      rw [← Finset.card_pos, hUV_card]; positivity
    have hlt_tot : m * (Finset.univ.filter (IsRainbowPath c r)).card <
        UV.card * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
      calc m * (Finset.univ.filter (IsRainbowPath c r)).card
          ≤ m * (UV.biUnion (fun uv => Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R))).card :=
            Nat.mul_le_mul_left m (Finset.card_le_card hsub)
        _ ≤ m * ∑ uv ∈ UV, (Rs.biUnion (fun R => pathsUVR c r uv.1 uv.2 R)).card :=
            Nat.mul_le_mul_left m Finset.card_biUnion_le
        _ ≤ m * ∑ uv ∈ UV, ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card :=
            Nat.mul_le_mul_left m (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
        _ = ∑ uv ∈ UV, m * ∑ R ∈ Rs, (pathsUVR c r uv.1 uv.2 R).card := by rw [Finset.mul_sum]
        _ < ∑ _uv ∈ UV, (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) :=
            Finset.sum_lt_sum_of_nonempty hUV_ne hall
        _ = UV.card * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
            rw [Finset.sum_const, smul_eq_mul]
    have hprod_split : ∏ j ∈ Finset.range r, ((m - j) * (t - j)) =
        (Nat.choose m r * r.factorial) * (t * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by
      rw [Finset.prod_mul_distrib, prod_range_sub_eq_choose_mul_factorial]
      congr 1
      have hrng : Finset.range r = insert 0 (Finset.Ico 1 r) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrng, Finset.prod_insert (by simp)]
      simp
    have hcomb := (Nat.mul_le_mul_left m hlb_all).trans_lt hlt_tot
    rw [hprod_split, hUV_card] at hcomb
    have heq_side : m * (n * (Nat.choose m r * r.factorial * (t * ∏ j ∈ Finset.Ico 1 r, (t - j)))) =
        n * (m * t) * (Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j)) := by ring
    omega
  rcases hex_uv with ⟨⟨u, v⟩, huv_mem, huv_sum⟩
  have huv : u ≠ v := (Finset.mem_filter.mp huv_mem).2
  let Heavy := Rs.filter (fun R => 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R).card)
  have hHeavy_gap : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ¬ (2 ≤ (R₁ \ R₂).card ∧ (R₁ \ R₂).card ≤ kmax) := by
    intro R₁ hR1 R₂ hR2 ⟨hk1, hk2⟩
    have hR1c : R₁.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR1).1).2
    have hR2c : R₂.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR2).1).2
    have hR1h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₁).card :=
      (Finset.mem_filter.mp hR1).2
    have hR2h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₂).card :=
      (Finset.mem_filter.mp hR2).2
    exact two_set_saving_contra c hn hr hrm hno huv hR1c hR2c hR1h hR2h ht_m (hsave _ hk1 hk2)
  have hHeavy_star : ∀ R₁ ∈ Heavy, ∀ R₂ ∈ Heavy, ∀ R₃ ∈ Heavy,
      (R₁ \ R₂).card = 1 → (R₁ \ R₃).card = 1 → R₁ \ R₂ = R₁ \ R₃ := by
    intro R₁ hR1 R₂ hR2 R₃ hR3 h12 h13
    by_contra hne
    have hR1c : R₁.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR1).1).2
    have hR2c : R₂.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR2).1).2
    have hR3c : R₃.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR3).1).2
    have hR1h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₁).card :=
      (Finset.mem_filter.mp hR1).2
    have hR2h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₂).card :=
      (Finset.mem_filter.mp hR2).2
    have hR3h : 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R₃).card :=
      (Finset.mem_filter.mp hR3).2
    exact three_set_dist1_contra c hn hr hrm hno huv hR1c hR2c hR3c hR1h hR2h hR3h h12 h13 hne ht_m hstar_gap
  have hHeavy_ub := johnson_star_ball_card_le Heavy (Finset.filter_subset _ _) hkmax2 hkmax hrm.le hHeavy_gap hHeavy_star
  have hRs_card : Rs.card = Nat.choose m r := by simp [Rs]
  have hpart_sum : ∑ R ∈ Rs, (pathsUVR c r u v R).card =
      (∑ R ∈ Heavy, (pathsUVR c r u v R).card) + (∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card) := by
    rw [← Finset.sum_sdiff (Finset.filter_subset (fun R => 2 * (r - 1) * r.factorial * t ^ (r - 2) < (pathsUVR c r u v R).card) Rs), add_comm]
  have h1 : ∑ R ∈ Heavy, (pathsUVR c r u v R).card ≤ Heavy.card * (r.factorial * t ^ (r - 1)) := by
    have hterm : ∀ R ∈ Heavy, (pathsUVR c r u v R).card ≤ r.factorial * t ^ (r - 1) := fun R hR => by
      have hRc : R.card = r := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hR).1).2
      have hb := card_pathsUVR_le c (r₀ := r - 1) u v R (by omega)
      rwa [show r - 1 + 1 = r by omega] at hb
    calc ∑ R ∈ Heavy, (pathsUVR c r u v R).card ≤ ∑ _R ∈ Heavy, (r.factorial * t ^ (r - 1)) := Finset.sum_le_sum hterm
      _ = Heavy.card * (r.factorial * t ^ (r - 1)) := by rw [Finset.sum_const, smul_eq_mul]
  have h2 : ∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card ≤ Rs.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by
    have hterm : ∀ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card ≤ 2 * (r - 1) * r.factorial * t ^ (r - 2) := fun R hR => by
      rw [Finset.mem_sdiff] at hR
      by_contra hgt
      exact hR.2 (Finset.mem_filter.mpr ⟨hR.1, by omega⟩)
    calc ∑ R ∈ Rs \ Heavy, (pathsUVR c r u v R).card
        ≤ ∑ _R ∈ Rs \ Heavy, (2 * (r - 1) * r.factorial * t ^ (r - 2)) := Finset.sum_le_sum hterm
      _ = (Rs \ Heavy).card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ Rs.card * (2 * (r - 1) * r.factorial * t ^ (r - 2)) :=
          Nat.mul_le_mul_right _ (Finset.card_le_card Finset.sdiff_subset)
  let Fmax := (Nat.choose m (r - kmax) / Nat.choose r (r - kmax)) * (1 + (m - r))
  have hH_mul : Heavy.card * (r.factorial * t ^ (r - 1)) ≤ Fmax * (r.factorial * t ^ (r - 1)) :=
    Nat.mul_le_mul_right _ hHeavy_ub
  rw [hRs_card] at h2
  have hsum_ub : m * ∑ R ∈ Rs, (pathsUVR c r u v R).card ≤
      r.factorial * (m * (Fmax * t ^ (r - 1) + Nat.choose m r * (2 * (r - 1) * t ^ (r - 2)))) := by
    have hstep1 : ∑ R ∈ Rs, (pathsUVR c r u v R).card ≤
        Fmax * (r.factorial * t ^ (r - 1)) + Nat.choose m r * (2 * (r - 1) * r.factorial * t ^ (r - 2)) :=
      hpart_sum ▸ Nat.add_le_add (h1.trans hH_mul) h2
    calc m * ∑ R ∈ Rs, (pathsUVR c r u v R).card
        ≤ m * (Fmax * (r.factorial * t ^ (r - 1)) + Nat.choose m r * (2 * (r - 1) * r.factorial * t ^ (r - 2))) :=
          Nat.mul_le_mul_left m hstep1
      _ = r.factorial * (m * (Fmax * t ^ (r - 1) + Nat.choose m r * (2 * (r - 1) * t ^ (r - 2)))) := by ring
  have hpig' : r.factorial * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) <
      r.factorial * (Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j)) :=
    Nat.mul_lt_mul_of_pos_left hpig (Nat.factorial_pos r)
  have hlt_final : m * ∑ R ∈ Rs, (pathsUVR c r u v R).card <
      Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
    rw [show k - 4 = r - 1 by omega, show k - 5 = r - 2 by omega] at hpig'
    have hlt := lt_of_le_of_lt hsum_ub hpig'
    calc m * ∑ R ∈ Rs, (pathsUVR c r u v R).card
        < r.factorial * (Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j)) := hlt
      _ = Nat.choose m r * r.factorial * ∏ j ∈ Finset.Ico 1 r, (t - j) := by ring
  exact lt_irrefl _ (lt_of_le_of_lt huv_sum hlt_final)

/-- **Uniform Cycle Theorem ($C_k$ for all $k \ge 11, m \ge 2k - 4$)**:
Every balanced $m$-coloring of $K_{mt+1}$ with $k \ge 11$, $m \ge 2k - 4$, and
$t \ge 8(k - 4)m + 2(k - 4)(k - 3)$ contains a rainbow copy of $C_k$. -/
theorem hasRainbow_Ck_ge_2k_sub_4_ge11 {n m t k : ℕ} (c : BalancedColoring n m t)
    (hn : n = m * t + 1) (hk : 11 ≤ k) (hm : 2 * k - 4 ≤ m)
    (ht : 8 * (k - 4) * m + 2 * (k - 4) * (k - 3) ≤ t) :
    HasRainbow c (graphCycle k) := by
  by_cases hm3 : 2 * k - 3 ≤ m
  · have ht3 : 3 * (k - 4) * m + (k - 4) * (k - 3) ≤ t := by
      have hkm : 3 * (k - 4) * m ≤ 8 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      have hkk : (k - 4) * (k - 3) ≤ 2 * (k - 4) * (k - 3) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact hasRainbow_Ck_ge_2k_sub_3 c hn (by omega) hm3 ht3
  · have hm_eq : m = 2 * k - 4 := by omega
    let r := k - 3
    let b := k - 1
    let kmax := (k - 4) / 2
    let t_star := r - kmax
    have hbm : m - r = b := by dsimp [r, b]; omega
    have hkmax3 : 3 ≤ kmax := by dsimp [kmax]; omega
    have hkmax_lt : kmax < r := by dsimp [kmax, r]; omega
    have h4m_t : m < t := by
      have h56m : 56 * m ≤ 8 * (k - 4) * m := Nat.mul_le_mul_right m (by omega)
      omega
    have ht_r : r ≤ t := by omega
    have hstar_gap : r * (m - r) + 4 < (m - r) * (m - r - 1) := by
      rw [hbm]
      have hrz : (r : ℤ) = k - 3 := by dsimp [r]; omega
      have hbz : (b : ℤ) = k - 1 := by dsimp [b]; omega
      zify [show 1 ≤ b by dsimp [b]; omega]
      rw [hrz, hbz]
      nlinarith [show (11 : ℤ) ≤ k by omega]
    have hsave : ∀ kd, 2 ≤ kd → kd ≤ kmax →
        (2 + (r - kd)) * (m - r) + 2 * kd * kd < (m - r) * (m - r - 1) := by
      intro kd h1 h2
      rw [hbm]
      have hb10 : 10 ≤ b := by dsimp [b]; omega
      have h2kd : 2 * kd ≤ b - 3 := by dsimp [b, kmax] at h2 ⊢; omega
      have hkd_quad : b + 1 ≤ kd * (b - 2 * kd) := by
        by_cases hkd2 : kd = 2
        · subst hkd2; dsimp [b]; omega
        · by_cases hkd3 : kd = 3
          · subst hkd3; dsimp [b]; omega
          · have hkd4 : 4 ≤ kd := by omega
            have hb11 : 11 ≤ b := by
              have : 8 ≤ k - 4 := by dsimp [kmax] at h2; omega
              dsimp [b]; omega
            have hge4 : (4 : ℤ) ≤ kd := by omega
            have hge3 : (0 : ℤ) ≤ (b : ℤ) - 2 * kd - 3 := by omega
            have hrem_pos : (0 : ℤ) ≤ ((kd : ℤ) - 4) * ((b : ℤ) - 2 * kd - 3) := mul_nonneg (by omega) hge3
            have hid : 2 * ((kd : ℤ) * ((b : ℤ) - 2 * kd)) =
                2 * ((kd : ℤ) - 4) * ((b : ℤ) - 2 * kd - 3) + (8 * (b : ℤ) - 10 * kd - 24) := by ring
            zify [show 2 * kd ≤ b by omega]
            linarith only [hid, hrem_pos, show (2 : ℤ) * kd ≤ b - 3 by omega, show (11 : ℤ) ≤ b by omega]
      have hrz : (r : ℤ) = k - 3 := by dsimp [r]; omega
      have hbz : (b : ℤ) = k - 1 := by dsimp [b]; omega
      have hkd_quad_z : (b : ℤ) + 1 ≤ (kd : ℤ) * ((b : ℤ) - 2 * kd) := by
        zify [show 2 * kd ≤ b by omega] at hkd_quad
        exact hkd_quad
      zify [show kd ≤ r by dsimp [r] at *; omega, show 1 ≤ k by omega, show 1 ≤ b by dsimp [b]; omega] at ⊢
      have hid : (b : ℤ) * ((b : ℤ) - 1) -
          ((2 + ((r : ℤ) - kd)) * (b : ℤ) + 2 * (kd : ℤ) * kd) =
          (kd : ℤ) * ((b : ℤ) - 2 * kd) - b := by
        rw [hrz, hbz]; ring
      linarith only [hid, hkd_quad_z]
    have hpack : 4 * m * ((Nat.choose m t_star / Nat.choose r t_star) * (1 + (m - r))) ≤ 3 * Nat.choose m r := by
      rw [hbm]
      have hmul_ch : Nat.choose m r * Nat.choose r t_star = Nat.choose m t_star * Nat.choose (m - t_star) (r - t_star) :=
        Nat.choose_mul (by dsimp [t_star]; omega)
      have hrt : r - t_star = kmax := by dsimp [t_star, r, kmax]; omega
      have hmt : m - t_star = b + kmax := by dsimp [t_star, r, kmax, b]; omega
      rw [hrt, hmt] at hmul_ch
      have hch_mono : Nat.choose (b + 3) 3 ≤ Nat.choose (b + kmax) kmax := by
        have hs1 : Nat.choose (b + 3) 3 = Nat.choose (b + 3) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + 3), show b + 3 - b = 3 by omega]
        have hs2 : Nat.choose (b + kmax) kmax = Nat.choose (b + kmax) b := by
          rw [← Nat.choose_symm (by omega : b ≤ b + kmax), show b + kmax - b = kmax by omega]
        rw [hs1, hs2]
        exact Nat.choose_le_choose b (by omega)
      have hpoly3 : 4 * m * (1 + b) ≤ 3 * Nat.choose (b + 3) 3 := by
        have hdesc := Nat.descFactorial_eq_factorial_mul_choose (b + 3) 3
        have h3f : Nat.factorial 3 = 6 := by decide
        have h3d : (b + 3).descFactorial 3 = (b + 3) * (b + 2) * (b + 1) := by
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_succ,
            Nat.descFactorial_zero, Nat.sub_zero]
          simp only [show b + 3 - 2 = b + 1 by omega, show b + 3 - 1 = b + 2 by omega]
          ring
        rw [h3f, h3d] at hdesc
        let u := k - 11
        have hbu : b = u + 10 := by dsimp [b]; omega
        have hm_u : m = 2 * u + 18 := by omega
        have h8m : 8 * m ≤ (b + 3) * (b + 2) := by
          rw [hm_u, hbu]
          have hdiff : (u + 10 + 3) * (u + 10 + 2) = 8 * (2 * u + 18) + (12 + 9 * u + u ^ 2) := by ring
          omega
        have hmul_b : 8 * m * (b + 1) ≤ ((b + 3) * (b + 2)) * (b + 1) := Nat.mul_le_mul_right _ h8m
        have h24 : 6 * (4 * m * (1 + b)) = 3 * (8 * m * (b + 1)) := by ring
        have h18 : 6 * (3 * Nat.choose (b + 3) 3) = 3 * ((b + 3) * (b + 2) * (b + 1)) := by
          calc 6 * (3 * Nat.choose (b + 3) 3) = 3 * (6 * Nat.choose (b + 3) 3) := by ring
            _ = 3 * ((b + 3) * (b + 2) * (b + 1)) := by rw [hdesc]
        omega
      have h4m_le : 4 * m * (1 + b) ≤ 3 * Nat.choose (b + kmax) kmax :=
        hpoly3.trans (Nat.mul_le_mul_left 3 hch_mono)
      have hmul1 : (Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star ≤ Nat.choose m t_star :=
        Nat.div_mul_le_self _ _
      have hpos_r : 0 < Nat.choose r t_star := Nat.choose_pos (by dsimp [t_star]; omega)
      have hcomb_eq : (4 * m * ((Nat.choose m t_star / Nat.choose r t_star) * (1 + b))) * Nat.choose r t_star ≤
          (3 * Nat.choose m r) * Nat.choose r t_star := by
        calc (4 * m * ((Nat.choose m t_star / Nat.choose r t_star) * (1 + b))) * Nat.choose r t_star
            = ((Nat.choose m t_star / Nat.choose r t_star) * Nat.choose r t_star) * (4 * m * (1 + b)) := by ring
          _ ≤ Nat.choose m t_star * (3 * Nat.choose (b + kmax) kmax) := Nat.mul_le_mul hmul1 h4m_le
          _ = 3 * (Nat.choose m t_star * Nat.choose (b + kmax) kmax) := by ring
          _ = 3 * (Nat.choose m r * Nat.choose r t_star) := by rw [hmul_ch]
          _ = (3 * Nat.choose m r) * Nat.choose r t_star := by ring
      exact Nat.le_of_mul_le_mul_right hcomb_eq hpos_r
    let Fmax := (Nat.choose m t_star / Nat.choose r t_star) * (1 + (m - r))
    have hpig : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) <
        Nat.choose m r * ∏ j ∈ Finset.Ico 1 r, (t - j) := by
      have h2kk : 2 * ((k - 4) * (k - 3)) = 2 * (k - 4) * (k - 3) := by ring
      have h1_kk : 1 ≤ (k - 4) * (k - 3) := Nat.mul_pos (by omega) (by omega)
      have hber := prod_Ico_strict_gt (d := r - 1) (t := t) (by dsimp [r]; omega) (by
        have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
        rw [hr1, show k - 4 + 1 = k - 3 by omega]
        have hdiv : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
        omega)
      rw [show r - 1 + 1 = r by dsimp [r]; omega, show r - 1 - 1 = k - 5 by dsimp [r]; omega] at hber
      have hpow : t ^ (k - 4) = t ^ (k - 5) * t := by
        conv_lhs => rw [show k - 4 = (k - 5) + 1 by omega, pow_succ]
      have h4_bound : 4 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5)))) ≤
          4 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by
        have hlin_t : 3 * t + 8 * (k - 4) * m ≤ 4 * (t - (r - 1) * r / 2) := by
          have hr1 : r - 1 = k - 4 := by dsimp [r]; omega
          have hr2 : r = k - 3 := rfl
          rw [hr1, hr2]
          have h2div : 2 * ((k - 4) * (k - 3) / 2) ≤ (k - 4) * (k - 3) := Nat.mul_div_le _ 2
          have hdiv_le : (k - 4) * (k - 3) / 2 ≤ t := by
            have h1 : (k - 4) * (k - 3) / 2 ≤ (k - 4) * (k - 3) := Nat.div_le_self _ _
            omega
          omega
        calc 4 * (m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))))
            = (4 * m * Fmax) * t * t ^ (k - 5) + Nat.choose m r * (8 * (k - 4) * m) * t ^ (k - 5) := by
              rw [hpow]; ring
          _ ≤ (3 * Nat.choose m r) * t * t ^ (k - 5) + Nat.choose m r * (8 * (k - 4) * m) * t ^ (k - 5) :=
              Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right t hpack)) _
          _ = Nat.choose m r * t ^ (k - 5) * (3 * t + 8 * (k - 4) * m) := by ring
          _ ≤ Nat.choose m r * t ^ (k - 5) * (4 * (t - (r - 1) * r / 2)) :=
              Nat.mul_le_mul_left _ hlin_t
          _ = 4 * (Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2))) := by ring
      have hcomb_pos : 0 < Nat.choose m r := Nat.choose_pos (by dsimp [r]; omega)
      have hmul_ber := Nat.mul_lt_mul_of_pos_left hber hcomb_pos
      have h4_le : m * (Fmax * t ^ (k - 4) + Nat.choose m r * (2 * (k - 4) * t ^ (k - 5))) ≤
          Nat.choose m r * (t ^ (k - 5) * (t - (r - 1) * r / 2)) := by omega
      exact lt_of_le_of_lt h4_le hmul_ber
    exact hasRainbow_Ck_star_ball c hn (by omega) (by omega) (by omega : 2 ≤ kmax) hkmax_lt
      h4m_t ht_r hsave hstar_gap hpig

end Erdos811
