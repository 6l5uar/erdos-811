import Erdos811.Core
import Mathlib.Data.Fintype.Perm

namespace Erdos811

open Finset

/-!
# Uniform Cycle Theorem ($C_k$ for all $k \ge 6, m \ge 2k - 2$) and Sharpened $C_7$ ($m = 11$)

This file establishes purely in the Lean 4.33.1 kernel (0 `sorry`, 0 `native_decide`, 0 custom axioms):
1. `graphCycle k` on `Fin k` (`graphC7 := graphCycle 7`, matching `graphC6` at `k = 6`).
2. `walk3_simple_of_distinct_colors` & `hasRainbow_graphCycle_of_disjoint_paths`.
3. `rainbow_path_count_lb`: inductive `Finset` lower bound on injective rainbow `r`-paths.
4. `card_walkSet_le`, `card_pathsUVR_le`, and `overlap_paths_le`.
5. `subcube_W_bound`: exact `Finset` double-counting bound on missing rainbow 3-paths in `B = univ \ R`.
6. `hasRainbow_Ck_ge_2k_sub_2`: for EVERY `k ≥ 6`, `m ≥ 2 * k - 2`,
   `t ≥ 2 * (k - 4) * m + (k - 4) * (k - 3) / 2`, every balanced `m`-coloring of `K_{mt+1}`
   contains a rainbow `C_k`.
7. `hasRainbow_C7_m11`: for EVERY `t ≥ 77`, every balanced `11`-coloring of `K_{11t+1}`
   contains a rainbow `C_7`.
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

end Erdos811
